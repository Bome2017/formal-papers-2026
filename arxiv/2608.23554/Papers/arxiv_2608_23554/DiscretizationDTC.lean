module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.DiscretizationError

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dual Total Correlation Discretization Bounds for Uniform and Remasking Diffusion

This module formalizes Proposition 3 and dual total correlation
monotonicity along the uniform and remasking forward processes from Section 4 (`results.tex`,
lines 74–83) and Appendices C.1 and C.3.2 (`appendix/proofs_main.tex`, lines 14–19 and 229–254) of
`arXiv:2608.23554v1`:

1. **Proposition 3, general CTMC form (`\label{prop:main-discr}`,
   `integral_integral_triangle_swap`, `prop_main_discr`)**:
   exchanging the triangular double integral via Fubini's theorem and combining
   `thm_main_discr`, `cor_second_der_ub`, and `hasDerivAt_dualTotalCorrelation` yields
   $\mathcal{L}_{\mathrm{discr}}^{(k)} \le C_1 \kappa (\mathrm{DTC}(X_u) - \mathrm{DTC}(X_\ell))$
   under $\ell - u \le \kappa \min(1, u)$.
2. **Dual total correlation monotonicity (`dualTotalCorrelation_remaskLiftDist`,
   `dualTotalCorrelation_uniform_antitone`, `dualTotalCorrelation_uniform_le`,
   `dualTotalCorrelation_remask_antitone`, `dualTotalCorrelation_remask_le`)**:
   invariance of $\mathrm{DTC}$ under `remaskLiftDist` and antotonicity of $t \mapsto
   \mathrm{DTC}(X_t)$ on $[0, \infty)$ for both uniform and remasking processes.
3. **Callback-free concrete specializations of Proposition 3 (`prop_main_discr_uniform`,
   `prop_main_discr_remask`)**:
   concrete bounds with $C_1 = 14$ for uniform diffusion and $C_1 = 74$ for remasking diffusion
   ($0 < p_M < 1$), discharging all Kolmogorov, continuity, and positivity obligations directly
   from $q_0 \ge 0$, $\sum q_0 = 1$.

## Main declarations

- `Papers.arxiv_2608_23554.integral_integral_triangle_swap`,
  `Papers.arxiv_2608_23554.prop_main_discr`.
- `Papers.arxiv_2608_23554.dualTotalCorrelation_remaskLiftDist`,
  `Papers.arxiv_2608_23554.dualTotalCorrelation_uniform_antitone`,
  `Papers.arxiv_2608_23554.dualTotalCorrelation_uniform_le`,
  `Papers.arxiv_2608_23554.dualTotalCorrelation_remask_antitone`,
  `Papers.arxiv_2608_23554.dualTotalCorrelation_remask_le`.
- `Papers.arxiv_2608_23554.prop_main_discr_uniform`,
  `Papers.arxiv_2608_23554.prop_main_discr_remask`.

## Source correspondence

- `results.tex`:
  - `\label{prop:main-discr}` (lines 74–80): `prop_main_discr`, `prop_main_discr_uniform`,
    `prop_main_discr_remask`.
- `appendix/proofs_main.tex`:
  - Lines 14–19: `dualTotalCorrelation_remaskLiftDist`,
    `dualTotalCorrelation_uniform_antitone`, `dualTotalCorrelation_uniform_le`,
    `dualTotalCorrelation_remask_antitone`, `dualTotalCorrelation_remask_le`.
  - Section C.3.2 (`\label{eq:discr-fubini}`, lines 229–254):
    `integral_integral_triangle_swap`, `prop_main_discr`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Proposition 3: Dual Total Correlation Discretization Bound -/

section PropMainDiscr

variable {V : Type*} {d : ℕ}

private lemma continuousOn_slice_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y → Z} {s : Set X} {t t' : Set Y}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ t)) {x : X} (hx : x ∈ s) (ht : t' ⊆ t) :
    ContinuousOn (f x) t' :=
  hf.comp (continuous_const.prodMk continuous_id').continuousOn fun _y hy ↦ ⟨hx, ht hy⟩

private lemma continuousOn_slice_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y → Z} {s s' : Set X} {t : Set Y}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ t)) (hs : s' ⊆ s) {y : Y} (hy : y ∈ t) :
    ContinuousOn (fun x ↦ f x y) s' :=
  hf.comp (continuous_id'.prodMk continuous_const).continuousOn fun _x hx ↦ ⟨hs hx, hy⟩

private lemma triangle_fubini_aux {u ℓ : ℝ} (huℓ : u ≤ ℓ)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Set.Icc u ℓ ×ˢ Set.Icc u ℓ)) :
    ((∫ t in u..ℓ, ∫ v in t..ℓ, f t v) = ∫ v in u..ℓ, ∫ t in u..v, f t v) ∧
      IntervalIntegrable (fun t ↦ ∫ v in t..ℓ, f t v) MeasureTheory.volume u ℓ ∧
      IntervalIntegrable (fun v ↦ ∫ t in u..v, f t v) MeasureTheory.volume u ℓ := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc u ℓ)
  have hfin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS_meas : MeasurableSet S := isClosed_le continuous_fst continuous_snd |>.measurableSet
  let g : ℝ × ℝ → ℝ := S.indicator (Function.uncurry f)
  have hsub : Set.Ioc u ℓ ×ˢ Set.Ioc u ℓ ⊆ Set.Icc u ℓ ×ˢ Set.Icc u ℓ :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hg_int : MeasureTheory.Integrable g (μ.prod μ) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.prod isCompact_Icc |>.exists_bound_of_continuousOn hf
    refine MeasureTheory.Integrable.indicator ?_ hS_meas
    refine MeasureTheory.Integrable.of_bound ?_ C ?_
    · rw [MeasureTheory.Measure.prod_restrict]
      exact (hf.mono hsub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    · rw [MeasureTheory.Measure.prod_restrict]
      filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)]
        with p hp
      exact hC p (hsub hp)
  have hlhs_pt : ∀ t ∈ Set.Ioc u ℓ, (∫ v in t..ℓ, f t v) = ∫ v, g (t, v) ∂μ := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.2]
    have hind : (fun v ↦ g (t, v)) = (Set.Ici t).indicator (f t) := by
      ext v
      by_cases htv : t ≤ v <;> simp [g, S, htv]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
    have hinter : Set.Ici t ∩ Set.Ioc u ℓ = Set.Icc t ℓ := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩⟩
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hrhs_pt : ∀ v ∈ Set.Ioc u ℓ, (∫ t in u..v, f t v) = ∫ t, g (t, v) ∂μ := by
    intro v hv
    rw [intervalIntegral.integral_of_le hv.1.le]
    have hind : (fun t ↦ g (t, v)) = (Set.Iic v).indicator (fun t ↦ f t v) := by
      ext t
      by_cases htv : t ≤ v <;> simp [g, S, htv]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Iic,
      MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic v ∩ Set.Ioc u ℓ = Set.Ioc u v := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, le_trans h2 hv.2⟩⟩
    rw [hinter]
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le huℓ, intervalIntegral.integral_of_le huℓ,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hlhs_pt,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hrhs_pt]
    exact MeasureTheory.integral_integral_swap hg_int
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huℓ]
    refine hg_int.integral_prod_left.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hlhs_pt t ht).symm
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huℓ]
    refine hg_int.integral_prod_right.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with v hv
    exact (hrhs_pt v hv).symm

/-- **Fubini triangular exchange (`\label{eq:discr-fubini}`, `appendix/proofs_main.tex`,
lines 234–236)**: for $u \le \ell$ and any function $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
continuous on $[u, \ell]^2$,
$$\int_u^\ell \int_t^\ell f(t, v) \, \mathrm{d}v \, \mathrm{d}t =
  \int_u^\ell \int_u^v f(t, v) \, \mathrm{d}t \, \mathrm{d}v.$$ -/
theorem integral_integral_triangle_swap {u ℓ : ℝ} (huℓ : u ≤ ℓ)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Set.Icc u ℓ ×ˢ Set.Icc u ℓ)) :
    (∫ t in u..ℓ, ∫ v in t..ℓ, f t v) = ∫ v in u..ℓ, ∫ t in u..v, f t v :=
  (triangle_fubini_aux huℓ hf).1

/-- **Proposition 3 (`\label{prop:main-discr}`, `results.tex`, lines 74–80, proved in
`appendix/proofs_main.tex`, lines 229–254)**:
under the adaptive step-size condition $\ell - u \le \kappa \min(1, u)$ ($0 < u \le \ell$,
$0 \le \kappa \le 1$), the one-step discretization error satisfies
$$\mathcal{L}_{\mathrm{discr}}^{(k)} \le
  C_1 \kappa \bigl(\mathrm{DTC}(X_u) - \mathrm{DTC}(X_\ell)\bigr)$$
where $C_1 = (1 + 2\kappa)(1 + 4\kappa)^k - 1$ ($C_1 \le 14\kappa$ for uniform diffusion $k = 1$,
and $C_1 \le 74\kappa$ for remasking diffusion $k = 2$). -/
theorem prop_main_discr [Fintype V] [DecidableEq V] [Nonempty V]
    (qtok : Matrix V V ℝ)
    (q0 : (Fin d → V) → ℝ) (P : ℝ → Fin d → Matrix V V ℝ)
    {u ℓ κ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ℓ - u ≤ κ * min 1 u) (k : ℕ)
    (hq_off : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (hP0 : ∀ i, P 0 i = 1)
    (hP_stoch : ∀ r ≥ 0, ∀ i a, ∑ b : V, P r i a b = 1)
    (hP_mul : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc t ℓ, ∀ j, P t j * P (v - t) j = P v j)
    (hqt_nonneg : ∀ t ∈ Set.Icc u ℓ, ∀ x : Fin d → V, 0 ≤ forwardMarginal q0 (P t) x)
    (hqt_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x : Fin d → V, 0 < forwardMarginal q0 (P t) x)
    (hjoint_pos : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc t ℓ,
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
        0 < twoTimeLooJoint q0 (P t) (P (v - t)) i xMinus a)
    (hkolm_q : ∀ v ∈ Set.Ioo u ℓ, ∀ x : Fin d → V,
      HasDerivAt (fun v' ↦ forwardMarginal q0 (P v') x)
        (∑ y : Fin d → V, forwardMarginal q0 (P v) y * productRateMatrix d qtok y x) v)
    (hkolm_v : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Ioo t ℓ, ∀ (i : Fin d)
      (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
      HasDerivAt
        (fun v' ↦ looMarginal (forwardMarginal q0 (P v')) i xMinus *
          twoTimeLooCondProb q0 (P t) (P (v' - t)) i xMinus a)
        (∑ yMinus : {j : Fin d // j ≠ i} → V,
          looMarginal (forwardMarginal q0 (P v)) i yMinus *
            twoTimeLooCondProb q0 (P t) (P (v - t)) i yMinus a *
            looProductRateMatrix i qtok yMinus xMinus) v)
    (hkolm_t : ∀ v ∈ Set.Ioc u ℓ, ∀ t ∈ Set.Ioo u v, ∀ (i : Fin d)
      (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
      HasDerivAt
        (fun t' ↦ twoTimeLooCondProb q0 (P t') (P (v - t')) i xMinus a)
        (∑ c : V,
          twoTimeLooCondProb q0 (P t) (P (v - t)) i xMinus c * coordRateMatrix qtok c a) t)
    (hcont_v : ∀ t ∈ Set.Icc u ℓ, ∀ i : Fin d,
      ContinuousOn
        (fun v ↦ miPartialDerivT qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        (Set.Icc t ℓ))
    (hcont_t : ∀ v ∈ Set.Ioc u ℓ, ∀ i : Fin d,
      ContinuousOn
        (fun t ↦ -miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        (Set.Icc u v))
    (hcont_mix : ∀ i : Fin d,
      ContinuousOn
        (Function.uncurry fun t v ↦
          miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        (Set.Icc u ℓ ×ˢ Set.Icc u ℓ))
    (hcont_dtc : ContinuousOn (fun v ↦ dualTotalCorrelation (forwardMarginal q0 (P v)))
      (Set.Icc u ℓ))
    (hcont_ddtc : ContinuousOn
      (fun v ↦ ∑ i : Fin d,
        miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (looCondProb (forwardMarginal q0 (P v)) i))
      (Set.Icc u ℓ))
    (hbound : ∀ v ∈ Set.Ioc u ℓ, ∀ t ∈ Set.Ioo u v, ∀ i : Fin d,
      miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
        (twoTimeLooCondProb q0 (P t) (P (v - t)) i) ≤
        -(1 + (k : ℝ) / (1 - Real.exp (-t))) *
          miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i)) :
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal q0 (P t)) (P (ℓ - t))
    let sTrue := fun t ↦ concreteScore (forwardMarginal q0 (P t))
    let sTilde := fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    discrErrStep (fun _ ↦ qtok) qJoint sTrue sTilde u ℓ ≤
      ((1 + 2 * κ) * (1 + 4 * κ) ^ k - 1) *
        (dualTotalCorrelation (forwardMarginal q0 (P u)) -
          dualTotalCorrelation (forwardMarginal q0 (P ℓ))) := by
  intro qJoint sTrue sTilde
  have hint_v : ∀ t ∈ Set.Icc u ℓ, ∀ i : Fin d,
      IntervalIntegrable
        (fun v ↦ miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        MeasureTheory.volume t ℓ := fun t ht i ↦
    continuousOn_slice_right (hcont_mix i) ht (Set.Icc_subset_Icc_left ht.1)
      |>.intervalIntegrable_of_Icc ht.2
  have hint_t : ∀ i : Fin d,
      IntervalIntegrable
        (fun t ↦ ∫ v in t..ℓ,
          miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        MeasureTheory.volume u ℓ := fun i ↦ (triangle_fubini_aux huℓ (hcont_mix i)).2.1
  rw [thm_main_discr qtok q0 P u ℓ hu.le huℓ hP0 hP_stoch hP_mul hqt_pos hjoint_pos
    hkolm_v hcont_v hint_v hint_t]
  have hinner_t : ∀ i : Fin d, ∀ v ∈ Set.Ioc u ℓ,
      (∫ t in u..v,
        miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i)) =
      (-miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
        (twoTimeLooCondProb q0 (P u) (P (v - u)) i)) -
      (-miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
        (looCondProb (forwardMarginal q0 (P v)) i)) := by
    intro i v hv
    have hv_icc : v ∈ Set.Icc u ℓ := Set.Ioc_subset_Icc_self hv
    have huv : u ≤ v := hv.1.le
    have hct := continuousOn_slice_left (hcont_mix i) (Set.Icc_subset_Icc_right hv.2) hv_icc
    have hcont_pos : ContinuousOn
        (fun t ↦ miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        (Set.Icc u v) := by
      have hc := hcont_t v hv i
      have hnn : ContinuousOn
          (fun t ↦ - -miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
          (Set.Icc u v) := by fun_prop
      simpa only [neg_neg] using hnn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      hcont_pos ?_ (hct.intervalIntegrable_of_Icc huv)
    · have hzero :
          miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P v) (P (v - v)) i) =
          miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (looCondProb (forwardMarginal q0 (P v)) i) := by
        congr 1
        ext xMinus a
        rw [sub_self]
        have hP0_fn : P 0 = fun _ ↦ (1 : Matrix V V ℝ) := funext hP0
        rw [hP0_fn, twoTimeLooCondProb_one_eq_looCondProb q0 i
          (hP_stoch v (by linarith [hu, hv.1]) i)]
      linarith
    · intro t ht
      have ht_icc : t ∈ Set.Icc u ℓ :=
        Set.Icc_subset_Icc_right hv.2 (Set.Ioo_subset_Icc_self ht)
      have hv_t_icc : v ∈ Set.Icc t ℓ := ⟨ht.2.le, hv.2⟩
      have hP_mul_v_fn : (fun j ↦ P t j * P (v - t) j) = P v :=
        funext (hP_mul t ht_icc v hv_t_icc)
      have hlooV_pos : ∀ xMinus : {j : Fin d // j ≠ i} → V,
          0 < looMarginal (forwardMarginal q0 (P v)) i xMinus := by
        intro xMinus
        obtain ⟨a0⟩ : Nonempty V := inferInstance
        have heq := sum_twoTimeLooJoint q0 i
          (hP_stoch t (by linarith [ht_icc.1]) i)
          (hP_stoch (v - t) (by linarith [ht.2]) i) xMinus
        rw [hP_mul_v_fn] at heq
        rw [← heq]
        exact lt_of_lt_of_le (hjoint_pos t ht_icc v hv_t_icc i xMinus a0)
          (single_le_sum (fun b _ ↦ (hjoint_pos t ht_icc v hv_t_icc i xMinus b).le)
            (mem_univ a0))
      have hcondT_pos : ∀ xMinus a,
          0 < twoTimeLooCondProb q0 (P t) (P (v - t)) i xMinus a := by
        intro xMinus a
        rw [twoTimeLooCondProb_eq_div_looMarginal q0 i
          (hP_stoch t (by linarith [ht_icc.1]) i)
          (hP_stoch (v - t) (by linarith [ht.2]) i), hP_mul_v_fn]
        exact div_pos (hjoint_pos t ht_icc v hv_t_icc i xMinus a) (hlooV_pos xMinus)
      exact hasDerivAt_miPartialDerivV_eq_miMixedPartialDeriv qtok qtok
        (looMarginal (forwardMarginal q0 (P v)) i) hcondT_pos (hkolm_t v hv t ht i)
  have hsum_le :
      (∑ i : Fin d, ∫ t in u..ℓ, ∫ v in t..ℓ,
        miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i)) ≤
      ((1 + 2 * κ) * (1 + 4 * κ) ^ k - 1) *
        ∫ v in u..ℓ, (-∑ i : Fin d,
          miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (looCondProb (forwardMarginal q0 (P v)) i)) := by
    have hswap : ∀ i : Fin d,
        (∫ t in u..ℓ, ∫ v in t..ℓ,
          miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i)) =
        ∫ v in u..ℓ, ∫ t in u..v,
          miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i) :=
      fun i ↦ integral_integral_triangle_swap huℓ (hcont_mix i)
    simp_rw [hswap]
    have hint_outer : ∀ i : Fin d,
        IntervalIntegrable
          (fun v ↦ ∫ t in u..v,
            miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
              (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
          MeasureTheory.volume u ℓ := fun i ↦ (triangle_fubini_aux huℓ (hcont_mix i)).2.2
    have hint_outer_s : ∀ s : Finset (Fin d),
        IntervalIntegrable
          (fun v ↦ ∑ i ∈ s, ∫ t in u..v,
            miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
              (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
          MeasureTheory.volume u ℓ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | @insert a s ha ih =>
        simp_rw [sum_insert ha]
        exact (hint_outer a).add ih
    have hsum_outer : ∀ s : Finset (Fin d),
        (∑ i ∈ s, ∫ v in u..ℓ, ∫ t in u..v,
          miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i)) =
        ∫ v in u..ℓ, ∑ i ∈ s, ∫ t in u..v,
          miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
            (twoTimeLooCondProb q0 (P t) (P (v - t)) i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [sum_insert ha]
        rw [ih, intervalIntegral.integral_add (hint_outer a) (hint_outer_s s)]
    rw [hsum_outer univ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on huℓ (hint_outer_s univ)
      (hcont_ddtc.neg.intervalIntegrable_of_Icc huℓ |>.const_mul _) ?_
    intro v hv_icc
    rcases eq_or_lt_of_le hv_icc.1 with rfl | huv_lt
    · simp only [intervalIntegral.integral_same, sum_const_zero]
      have hconst_nn : 0 ≤ (1 + 2 * κ) * (1 + 4 * κ) ^ k - 1 := by
        have h1 : 1 ≤ (1 + 4 * κ) ^ k := one_le_pow₀ (by linarith)
        nlinarith
      refine mul_nonneg hconst_nn (neg_nonneg.mpr (sum_nonpos fun i _ ↦ ?_))
      obtain ⟨a0⟩ : Nonempty V := inferInstance
      have hloo_pos_u : ∀ xMinus : {j : Fin d // j ≠ i} → V,
          0 < looMarginal (forwardMarginal q0 (P u)) i xMinus := fun xMinus ↦ by
        have hle := le_looMarginal (hqt_nonneg u hv_icc) (insertCoord i xMinus a0) i
        rw [eraseCoord_insertCoord] at hle
        exact lt_of_lt_of_le (hqt_pos u hv_icc (insertCoord i xMinus a0)) hle
      exact miPartialDerivV_nonpos hq_off
        (fun xMinus ↦ looMarginal_nonneg (hqt_nonneg u hv_icc) i xMinus)
        (fun xMinus a ↦ by
          rw [looCondProb_def]
          exact div_pos (hqt_pos u hv_icc (insertCoord i xMinus a)) (hloo_pos_u xMinus))
        (fun xMinus ↦ sum_looCondProb (hloo_pos_u xMinus).ne')
    · have hv : v ∈ Set.Ioc u ℓ := ⟨huv_lt, hv_icc.2⟩
      have hv_step : v - u ≤ κ * min 1 u := by linarith [hv.2]
      have hterm_le : ∀ i : Fin d,
          (∫ t in u..v,
            miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
              (twoTimeLooCondProb q0 (P t) (P (v - t)) i)) ≤
          ((1 + 2 * κ) * (1 + 4 * κ) ^ k - 1) *
            (-miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
              (looCondProb (forwardMarginal q0 (P v)) i)) := by
        intro i
        rw [hinner_t i v hv]
        have hloo_pos_v : ∀ xMinus : {j : Fin d // j ≠ i} → V,
            0 < looMarginal (forwardMarginal q0 (P v)) i xMinus := by
          intro xMinus
          obtain ⟨a0⟩ : Nonempty V := inferInstance
          have hx := hqt_pos v hv_icc (insertCoord i xMinus a0)
          have hle := le_looMarginal (hqt_nonneg v hv_icc) (insertCoord i xMinus a0) i
          rw [eraseCoord_insertCoord] at hle
          exact lt_of_lt_of_le hx hle
        have hcor := cor_second_der_ub qtok qtok
          (looMarginal (forwardMarginal q0 (P v)) i)
          (fun t ↦ twoTimeLooCondProb q0 (P t) (P (v - t)) i)
          hu hv.1.le hκ0 hκ1 hv_step k hq_off
          (fun xMinus ↦ looMarginal_nonneg (hqt_nonneg v hv_icc) i xMinus)
          (fun t ht xMinus a ↦ by
            have ht_icc : t ∈ Set.Icc u ℓ := Set.Icc_subset_Icc_right hv.2 ht
            have hv_t_icc : v ∈ Set.Icc t ℓ := ⟨ht.2, hv.2⟩
            have hP_mul_v_fn : (fun j ↦ P t j * P (v - t) j) = P v :=
              funext (hP_mul t ht_icc v hv_t_icc)
            rw [twoTimeLooCondProb_eq_div_looMarginal q0 i
              (hP_stoch t (by linarith [ht_icc.1]) i)
              (hP_stoch (v - t) (by linarith [ht.2]) i), hP_mul_v_fn]
            exact div_pos (hjoint_pos t ht_icc v hv_t_icc i xMinus a) (hloo_pos_v xMinus))
          (fun t ht xMinus ↦ by
            have ht_icc : t ∈ Set.Icc u ℓ := Set.Icc_subset_Icc_right hv.2 ht
            have hv_t_icc : v ∈ Set.Icc t ℓ := ⟨ht.2, hv.2⟩
            have hP_mul_v_fn : (fun j ↦ P t j * P (v - t) j) = P v :=
              funext (hP_mul t ht_icc v hv_t_icc)
            have hne :
                looMarginal (forwardMarginal q0 (fun j ↦ P t j * P (v - t) j)) i xMinus ≠ 0 := by
              rw [hP_mul_v_fn]; exact (hloo_pos_v xMinus).ne'
            exact sum_twoTimeLooCondProb q0 i
              (hP_stoch t (by linarith [ht_icc.1]) i)
              (hP_stoch (v - t) (by linarith [ht.2]) i)
              xMinus hne)
          (hcont_t v hv i) (fun t ht ↦ hkolm_t v hv t ht i) (fun t ht ↦ hbound v hv t ht i)
        have hP0_fn : P 0 = fun _ ↦ (1 : Matrix V V ℝ) := funext hP0
        have heq_v : twoTimeLooCondProb q0 (P v) (P (v - v)) i =
            looCondProb (forwardMarginal q0 (P v)) i := by
          ext xMinus a
          rw [sub_self, hP0_fn, twoTimeLooCondProb_one_eq_looCondProb q0 i
            (hP_stoch v (by linarith [hu, hv.1]) i)]
        rw [heq_v] at hcor
        linarith
      calc ∑ i : Fin d, ∫ t in u..v,
            miMixedPartialDeriv qtok qtok (looMarginal (forwardMarginal q0 (P v)) i)
              (twoTimeLooCondProb q0 (P t) (P (v - t)) i)
          ≤ ∑ i : Fin d, ((1 + 2 * κ) * (1 + 4 * κ) ^ k - 1) *
              (-miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
                (looCondProb (forwardMarginal q0 (P v)) i)) :=
            sum_le_sum fun i _ ↦ hterm_le i
        _ = ((1 + 2 * κ) * (1 + 4 * κ) ^ k - 1) *
              (-∑ i : Fin d,
                miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
                  (looCondProb (forwardMarginal q0 (P v)) i)) := by
            rw [← mul_sum, sum_neg_distrib]
  have hdtc_ftc :
      (∫ v in u..ℓ, (-∑ i : Fin d,
        miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (looCondProb (forwardMarginal q0 (P v)) i))) =
      dualTotalCorrelation (forwardMarginal q0 (P u)) -
        dualTotalCorrelation (forwardMarginal q0 (P ℓ)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huℓ
      hcont_dtc
      (fun v hv ↦ hasDerivAt_dualTotalCorrelation qtok
        (hqt_pos v (Set.Ioo_subset_Icc_self hv)) (hkolm_q v hv))
      (hcont_ddtc.intervalIntegrable_of_Icc huℓ)
    rw [intervalIntegral.integral_neg, hftc]
    ring
  rw [hdtc_ftc] at hsum_le
  exact hsum_le

end PropMainDiscr

/-! ### 2. Semigroup Regularity, DTC Monotonicity, and Concrete Specializations -/

section ConcreteDiscretizationDTC

private lemma exists_pos_of_sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) : ∃ x, 0 < p x := by
  by_contra! hle
  have h0 : ∀ x : α, p x = 0 := fun x ↦ le_antisymm (hle x) (hp x)
  have hsum0 : ∑ x : α, p x = 0 := sum_eq_zero fun x _ ↦ h0 x
  linarith

private lemma forwardMarginal_one {I V : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (q0 : (I → V) → ℝ) :
    forwardMarginal q0 (fun _ ↦ (1 : Matrix V V ℝ)) = q0 := by
  ext x
  rw [forwardMarginal_def, productTransition_one]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single x]
  · simp
  · intro x0 _ hne
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  · simp

private lemma continuous_shannonEntropy {X α : Type*} [TopologicalSpace X] [Fintype α]
    {p : X → α → ℝ} (hp : ∀ a, Continuous (fun x ↦ p x a)) :
    Continuous (fun x ↦ shannonEntropy (p x)) := by
  have hfun : (fun x ↦ shannonEntropy (p x)) =
      fun x ↦ -∑ a : α, (fun z : ℝ ↦ z * Real.log z) (p x a) :=
    funext fun x ↦ shannonEntropy_def (p x)
  rw [hfun]
  have hterm : ∀ a : α, Continuous (fun x ↦ (fun z : ℝ ↦ z * Real.log z) (p x a)) :=
    fun a ↦ Real.continuous_mul_log.comp (hp a)
  fun_prop

private lemma continuous_dualTotalCorrelation {X V : Type*} [TopologicalSpace X] [Fintype V]
    {d : ℕ} {p : X → (Fin d → V) → ℝ} (hp : ∀ z, Continuous (fun x ↦ p x z)) :
    Continuous (fun x ↦ dualTotalCorrelation (p x)) := by
  have hfun : (fun x ↦ dualTotalCorrelation (p x)) =
      fun x ↦ shannonEntropy (p x) -
        ∑ i : Fin d, (shannonEntropy (p x) - shannonEntropy (looMarginal (p x) i)) := by
    ext x
    simp only [dualTotalCorrelation_def, condCoordEntropy_def, looEntropy_def]
  rw [hfun]
  have hsh : Continuous (fun x ↦ shannonEntropy (p x)) := continuous_shannonEntropy hp
  have hloo : ∀ i : Fin d, Continuous (fun x ↦ shannonEntropy (looMarginal (p x) i)) := by
    intro i
    refine continuous_shannonEntropy fun xMinus ↦ ?_
    have hl_eq : (fun x ↦ looMarginal (p x) i xMinus) =
        fun x ↦ ∑ c : V, p x (insertCoord i xMinus c) :=
      funext fun x ↦ looMarginal_def (p x) i xMinus
    rw [hl_eq]
    fun_prop
  fun_prop

private lemma continuousOn_miPartialDerivV {X V : Type*} [TopologicalSpace X] [Fintype V]
    {d : ℕ} {i : Fin d} (qtok : Matrix V V ℝ) {s : Set X}
    {pV : X → ({j : Fin d // j ≠ i} → V) → ℝ}
    {pCond : X → ({j : Fin d // j ≠ i} → V) → V → ℝ}
    (hpV : ∀ xMinus, ContinuousOn (fun x ↦ pV x xMinus) s)
    (hpCond : ∀ xMinus a, ContinuousOn (fun x ↦ pCond x xMinus a) s)
    (hpos : ∀ x ∈ s, ∀ xMinus a, 0 < pCond x xMinus a) :
    ContinuousOn (fun x ↦ miPartialDerivV qtok (pV x) (pCond x)) s := by
  have hlog : ∀ (xMinus : {j : Fin d // j ≠ i} → V) (j : {j : Fin d // j ≠ i}) (a b : V),
      ContinuousOn (fun x ↦ Real.log (pCond x (updateEraseCoord xMinus j b) a / pCond x xMinus a))
        s := fun xMinus j a b ↦
    ((hpCond (updateEraseCoord xMinus j b) a).div (hpCond xMinus a)
      fun x hx ↦ (hpos x hx xMinus a).ne').log
      fun x hx ↦ (div_pos (hpos x hx (updateEraseCoord xMinus j b) a) (hpos x hx xMinus a)).ne'
  have hfun : (fun x ↦ miPartialDerivV qtok (pV x) (pCond x)) =
      fun x ↦ ∑ xMinus : {j : Fin d // j ≠ i} → V, pV x xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V,
          qtok (xMinus j) b * pCond x xMinus a *
            Real.log (pCond x (updateEraseCoord xMinus j b) a / pCond x xMinus a) :=
    funext fun x ↦ miPartialDerivV_def qtok (pV x) (pCond x)
  rw [hfun]
  fun_prop

private lemma continuousOn_miPartialDerivT {X V : Type*} [TopologicalSpace X] [Fintype V]
    [Nonempty V] {d : ℕ} {i : Fin d} (qtok : Matrix V V ℝ) {s : Set X}
    {pV : X → ({j : Fin d // j ≠ i} → V) → ℝ}
    {pCond : X → ({j : Fin d // j ≠ i} → V) → V → ℝ}
    (hpV : ∀ xMinus, ContinuousOn (fun x ↦ pV x xMinus) s)
    (hpCond : ∀ xMinus a, ContinuousOn (fun x ↦ pCond x xMinus a) s)
    (hposV : ∀ x ∈ s, ∀ xMinus, 0 < pV x xMinus)
    (hposC : ∀ x ∈ s, ∀ xMinus a, 0 < pCond x xMinus a) :
    ContinuousOn (fun x ↦ miPartialDerivT qtok (pV x) (pCond x)) s := by
  have hc_marg : ∀ a : V, ContinuousOn (fun x ↦ twoTimeCoordMarginal (pV x) (pCond x) a) s := by
    intro a
    have hfun : (fun x ↦ twoTimeCoordMarginal (pV x) (pCond x) a) =
        fun x ↦ ∑ xMinus : {j : Fin d // j ≠ i} → V, pV x xMinus * pCond x xMinus a :=
      funext fun x ↦ twoTimeCoordMarginal_def (pV x) (pCond x) a
    rw [hfun]
    fun_prop
  have hpos_marg : ∀ x ∈ s, ∀ a : V, 0 < twoTimeCoordMarginal (pV x) (pCond x) a := by
    intro x hx a
    rw [twoTimeCoordMarginal_def]
    obtain ⟨x0⟩ : Nonempty ({j : Fin d // j ≠ i} → V) := inferInstance
    exact lt_of_lt_of_le (mul_pos (hposV x hx x0) (hposC x hx x0 a))
      (single_le_sum (fun y _ ↦ (mul_pos (hposV x hx y) (hposC x hx y a)).le) (mem_univ x0))
  have hlog1 : ∀ a b : V, ContinuousOn
      (fun x ↦ Real.log
        (twoTimeCoordMarginal (pV x) (pCond x) b / twoTimeCoordMarginal (pV x) (pCond x) a)) s :=
    fun a b ↦ ((hc_marg b).div (hc_marg a) fun x hx ↦ (hpos_marg x hx a).ne').log
      fun x hx ↦ (div_pos (hpos_marg x hx b) (hpos_marg x hx a)).ne'
  have hlog2 : ∀ (xMinus : {j : Fin d // j ≠ i} → V) (a b : V),
      ContinuousOn (fun x ↦ Real.log (pCond x xMinus b / pCond x xMinus a)) s :=
    fun xMinus a b ↦ ((hpCond xMinus b).div (hpCond xMinus a)
      fun x hx ↦ (hposC x hx xMinus a).ne').log
      fun x hx ↦ (div_pos (hposC x hx xMinus b) (hposC x hx xMinus a)).ne'
  have hfun : (fun x ↦ miPartialDerivT qtok (pV x) (pCond x)) =
      fun x ↦
        (-∑ a : V, twoTimeCoordMarginal (pV x) (pCond x) a *
          ∑ b : V, qtok a b *
            Real.log
              (twoTimeCoordMarginal (pV x) (pCond x) b /
               twoTimeCoordMarginal (pV x) (pCond x) a)) +
        ∑ xMinus : {j : Fin d // j ≠ i} → V, pV x xMinus *
          ∑ a : V, pCond x xMinus a *
            ∑ b : V, qtok a b * Real.log (pCond x xMinus b / pCond x xMinus a) := by
    ext x; rw [miPartialDerivT_def, coordEntropyDeriv_def]
  rw [hfun]
  fun_prop

private lemma continuousOn_miMixedPartialDeriv {X V : Type*} [TopologicalSpace X] [Fintype V]
    {d : ℕ} {i : Fin d} (qtokT qtokV : Matrix V V ℝ) {s : Set X}
    {pV : X → ({j : Fin d // j ≠ i} → V) → ℝ}
    {pCond : X → ({j : Fin d // j ≠ i} → V) → V → ℝ}
    (hpV : ∀ xMinus, ContinuousOn (fun x ↦ pV x xMinus) s)
    (hpCond : ∀ xMinus a, ContinuousOn (fun x ↦ pCond x xMinus a) s)
    (hpos : ∀ x ∈ s, ∀ xMinus a, 0 < pCond x xMinus a) :
    ContinuousOn (fun x ↦ miMixedPartialDeriv qtokT qtokV (pV x) (pCond x)) s := by
  have hratio : ∀ (xMinus : {j : Fin d // j ≠ i} → V) (j : {j : Fin d // j ≠ i}) (a b : V),
      ContinuousOn (fun x ↦ pCond x xMinus a / pCond x (updateEraseCoord xMinus j b) a) s :=
    fun xMinus j a b ↦ (hpCond xMinus a).div (hpCond (updateEraseCoord xMinus j b) a)
      fun x hx ↦ (hpos x hx (updateEraseCoord xMinus j b) a).ne'
  have hratio_pos : ∀ x ∈ s,
      ∀ (xMinus : {j : Fin d // j ≠ i} → V) (j : {j : Fin d // j ≠ i}) (a b : V),
        0 < pCond x xMinus a / pCond x (updateEraseCoord xMinus j b) a :=
    fun x hx xMinus j a b ↦ div_pos (hpos x hx xMinus a) (hpos x hx (updateEraseCoord xMinus j b) a)
  have hlog : ∀ (xMinus : {j : Fin d // j ≠ i} → V) (j : {j : Fin d // j ≠ i}) (a b c : V),
      ContinuousOn (fun x ↦ Real.log
        ((pCond x xMinus a / pCond x (updateEraseCoord xMinus j b) a) /
         (pCond x xMinus c / pCond x (updateEraseCoord xMinus j b) c))) s :=
    fun xMinus j a b c ↦
      ((hratio xMinus j a b).div (hratio xMinus j c b)
        fun x hx ↦ (hratio_pos x hx xMinus j c b).ne').log
        fun x hx ↦ (div_pos (hratio_pos x hx xMinus j a b) (hratio_pos x hx xMinus j c b)).ne'
  have hc_upd : ∀ (xMinus : {j : Fin d // j ≠ i} → V) (j : {j : Fin d // j ≠ i}) (a b : V),
      ContinuousOn (fun x ↦ pCond x (updateEraseCoord xMinus j b) a) s :=
    fun xMinus j a b ↦ hpCond (updateEraseCoord xMinus j b) a
  have hfun : (fun x ↦ miMixedPartialDeriv qtokT qtokV (pV x) (pCond x)) =
      fun x ↦ ∑ xMinus : {j : Fin d // j ≠ i} → V, pV x xMinus *
        ∑ j : {j : Fin d // j ≠ i}, ∑ a : V, ∑ b : V, ∑ c : V,
          qtokV (xMinus j) b * qtokT a c * pCond x (updateEraseCoord xMinus j b) a *
            ((pCond x xMinus a / pCond x (updateEraseCoord xMinus j b) a) *
              Real.log
                ((pCond x xMinus a / pCond x (updateEraseCoord xMinus j b) a) /
                 (pCond x xMinus c / pCond x (updateEraseCoord xMinus j b) c)) +
              (pCond x xMinus c / pCond x (updateEraseCoord xMinus j b) c) -
              (pCond x xMinus a / pCond x (updateEraseCoord xMinus j b) a)) :=
    funext fun x ↦ miMixedPartialDeriv_def qtokT qtokV (pV x) (pCond x)
  rw [hfun]
  fun_prop

private lemma hasDerivAt_forwardMarginal_semigroup {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (qtok : Matrix V V ℝ) (P₀ : ℝ → Matrix V V ℝ)
    (hP_deriv : ∀ (r : ℝ) (a b : V),
      HasDerivAt (fun s ↦ P₀ s a b) ((P₀ r * coordRateMatrix qtok) a b) r)
    (q0 : (Fin d → V) → ℝ) (v : ℝ) (x : Fin d → V) :
    HasDerivAt (fun v' ↦ forwardMarginal q0 (fun _ ↦ P₀ v') x)
      (∑ y : Fin d → V,
        forwardMarginal q0 (fun _ ↦ P₀ v) y * productRateMatrix d qtok y x) v := by
  have hfun : (fun v' ↦ forwardMarginal q0 (fun _ ↦ P₀ v') x) =
      fun v' ↦ ∑ x0 : Fin d → V, q0 x0 * ∏ i : Fin d, P₀ v' (x0 i) (x i) := by
    ext v'
    rw [forwardMarginal_def]
    simp only [productTransition_apply]
  rw [hfun]
  have hterm : ∀ x0 ∈ (univ : Finset (Fin d → V)),
      HasDerivAt (fun v' ↦ q0 x0 * ∏ i : Fin d, P₀ v' (x0 i) (x i))
        (q0 x0 * ∑ y : Fin d → V,
          (∏ i : Fin d, P₀ v (x0 i) (y i)) * productRateMatrix d qtok y x) v := by
    intro x0 _
    have hprod := hasDerivAt_product_kolmogorov
      (fun s i b ↦ P₀ s (x0 i) b)
      (fun _ _ ↦ coordRateMatrix qtok) v
      (fun i b ↦ by
        have hd := hP_deriv v (x0 i) b
        rwa [Matrix.mul_apply] at hd) x
    rw [indepRateMatrix_const] at hprod
    exact hprod.const_mul (q0 x0)
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  simp_rw [forwardMarginal_def, productTransition_apply, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

private lemma twoTimeLooJoint_eq_looMarginal_weighted {V : Type*} [Fintype V]
    {d : ℕ} (P₀ : ℝ → Matrix V V ℝ)
    (hP_row : ∀ (r : ℝ) (a : V), ∑ b : V, P₀ r a b = 1)
    (hP_mul : ∀ r₁ r₂ : ℝ, P₀ r₁ * P₀ r₂ = P₀ (r₁ + r₂))
    (q0 : (Fin d → V) → ℝ) (t v' : ℝ) (i : Fin d)
    (xMinus : {j : Fin d // j ≠ i} → V) (a : V) :
    twoTimeLooJoint q0 (fun _ ↦ P₀ t) (fun _ ↦ P₀ (v' - t)) i xMinus a =
      looMarginal
        (forwardMarginal (fun x0 ↦ q0 x0 * P₀ t (x0 i) a) (fun _ ↦ P₀ v')) i xMinus := by
  have htv : P₀ t * P₀ (v' - t) = P₀ v' := by
    rw [hP_mul, add_sub_cancel]
  rw [twoTimeLooJoint_def, looMarginal_def]
  simp_rw [htv, forwardMarginal_def]
  rw [sum_comm]
  refine sum_congr rfl fun x0 _ ↦ ?_
  have hsplit : ∀ c : V,
      q0 x0 * P₀ t (x0 i) a * productTransition (fun _ ↦ P₀ v') x0 (insertCoord i xMinus c) =
        P₀ v' (x0 i) c *
          (q0 x0 * P₀ t (x0 i) a * ∏ j : {j : Fin d // j ≠ i}, P₀ v' (x0 j.1) (xMinus j)) := by
    intro c
    rw [productTransition_eq_mul_erase _ x0 (insertCoord i xMinus c) i, insertCoord_same]
    have hprod : (∏ j : {j : Fin d // j ≠ i}, P₀ v' (x0 j.1) (insertCoord i xMinus c j.1)) =
        ∏ j : {j : Fin d // j ≠ i}, P₀ v' (x0 j.1) (xMinus j) :=
      prod_congr rfl fun j _ ↦ by rw [insertCoord_other i xMinus c j.2]
    rw [hprod]
    ring
  simp_rw [hsplit, ← sum_mul, hP_row v' (x0 i), one_mul]

private lemma hasDerivAt_twoTimeLooCondProb_semigroup_t {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (qtok : Matrix V V ℝ) (P₀ : ℝ → Matrix V V ℝ)
    (hP_mul : ∀ r₁ r₂ : ℝ, P₀ r₁ * P₀ r₂ = P₀ (r₁ + r₂))
    (hP_deriv : ∀ (r : ℝ) (a b : V),
      HasDerivAt (fun s ↦ P₀ s a b) ((P₀ r * coordRateMatrix qtok) a b) r)
    (q0 : (Fin d → V) → ℝ) (v t : ℝ) (i : Fin d)
    (xMinus : {j : Fin d // j ≠ i} → V) (a : V) :
    HasDerivAt
      (fun t' ↦ twoTimeLooCondProb q0 (fun _ ↦ P₀ t') (fun _ ↦ P₀ (v - t')) i xMinus a)
      (∑ c : V,
        twoTimeLooCondProb q0 (fun _ ↦ P₀ t) (fun _ ↦ P₀ (v - t)) i xMinus c *
          coordRateMatrix qtok c a) t := by
  have hmul_eq : ∀ r : ℝ, (fun _ : Fin d ↦ P₀ r * P₀ (v - r)) = fun _ ↦ P₀ v :=
    fun r ↦ funext fun _ ↦ by rw [hP_mul, add_sub_cancel]
  let w : V → ℝ :=
    looCondProb (forwardMarginal q0 (Function.update (fun _ : Fin d ↦ P₀ v) i 1)) i xMinus
  have hfun :
      (fun t' ↦ twoTimeLooCondProb q0 (fun _ ↦ P₀ t') (fun _ ↦ P₀ (v - t')) i xMinus a) =
      fun t' ↦ ∑ c : V, w c * P₀ t' c a := by
    ext t'
    rw [twoTimeLooCondProb_def, hmul_eq t']
  rw [hfun]
  have hterm : ∀ c ∈ (univ : Finset V),
      HasDerivAt (fun t' ↦ w c * P₀ t' c a)
        (w c * ∑ b : V, P₀ t c b * coordRateMatrix qtok b a) t := by
    intro c _
    have hd := hP_deriv t c a
    rw [Matrix.mul_apply] at hd
    exact hd.const_mul (w c)
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  have hw_t : ∀ b : V,
      twoTimeLooCondProb q0 (fun _ ↦ P₀ t) (fun _ ↦ P₀ (v - t)) i xMinus b =
        ∑ c : V, w c * P₀ t c b := by
    intro b
    rw [twoTimeLooCondProb_def, hmul_eq t]
  simp_rw [hw_t, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

/-- Helper packaging the regularity and Kolmogorov hypotheses of `prop_main_discr` for any
time-homogeneous single-coordinate semigroup `P₀`. -/
private lemma prop_main_discr_of_semigroup {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (qtok : Matrix V V ℝ) (P₀ : ℝ → Matrix V V ℝ)
    (q0 : (Fin d → V) → ℝ)
    {u ℓ κ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ℓ - u ≤ κ * min 1 u) (k : ℕ)
    (hq_off : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (hP0 : P₀ 0 = 1)
    (hP_row : ∀ (r : ℝ) (a : V), ∑ b : V, P₀ r a b = 1)
    (hP_mul : ∀ r₁ r₂ : ℝ, P₀ r₁ * P₀ r₂ = P₀ (r₁ + r₂))
    (hP_deriv : ∀ (r : ℝ) (a b : V),
      HasDerivAt (fun s ↦ P₀ s a b) ((P₀ r * coordRateMatrix qtok) a b) r)
    (hqt_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x : Fin d → V,
      0 < forwardMarginal q0 (fun _ ↦ P₀ t) x)
    (hjoint_sq_pos : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc u ℓ,
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
        0 < twoTimeLooJoint q0 (fun _ ↦ P₀ t) (fun _ ↦ P₀ (v - t)) i xMinus a)
    (hbound : ∀ v ∈ Set.Ioc u ℓ, ∀ t ∈ Set.Ioo u v, ∀ i : Fin d,
      miMixedPartialDeriv qtok qtok
        (looMarginal (forwardMarginal q0 (fun _ ↦ P₀ v)) i)
        (twoTimeLooCondProb q0 (fun _ ↦ P₀ t) (fun _ ↦ P₀ (v - t)) i) ≤
        -(1 + (k : ℝ) / (1 - Real.exp (-t))) *
          miPartialDerivV qtok
            (looMarginal (forwardMarginal q0 (fun _ ↦ P₀ v)) i)
            (twoTimeLooCondProb q0 (fun _ ↦ P₀ t) (fun _ ↦ P₀ (v - t)) i)) :
    let P := fun r (_ : Fin d) ↦ P₀ r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal q0 (P t)) (P (ℓ - t))
    let sTrue := fun t ↦ concreteScore (forwardMarginal q0 (P t))
    let sTilde := fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    discrErrStep (fun _ ↦ qtok) qJoint sTrue sTilde u ℓ ≤
      ((1 + 2 * κ) * (1 + 4 * κ) ^ k - 1) *
        (dualTotalCorrelation (forwardMarginal q0 (P u)) -
          dualTotalCorrelation (forwardMarginal q0 (P ℓ))) := by
  let P : ℝ → Fin d → Matrix V V ℝ := fun r _ ↦ P₀ r
  have hP_cont : ∀ a b : V, Continuous (fun r ↦ P₀ r a b) :=
    fun a b ↦ continuous_iff_continuousAt.mpr fun r ↦ (hP_deriv r a b).continuousAt
  have hfm_cont : ∀ (w : (Fin d → V) → ℝ) (x : Fin d → V),
      Continuous (fun r ↦ forwardMarginal w (P r) x) := by
    intro w x
    have hfun : (fun r ↦ forwardMarginal w (P r) x) =
        fun r ↦ ∑ x0 : Fin d → V, w x0 * ∏ i : Fin d, P₀ r (x0 i) (x i) := by
      ext r; rw [forwardMarginal_def]; simp only [productTransition_apply, P]
    rw [hfun]
    fun_prop
  have hloo_cont : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V),
      Continuous (fun r ↦ looMarginal (forwardMarginal q0 (P r)) i xMinus) := by
    intro i xMinus
    have hfun : (fun r ↦ looMarginal (forwardMarginal q0 (P r)) i xMinus) =
        fun r ↦ ∑ c : V, forwardMarginal q0 (P r) (insertCoord i xMinus c) :=
      funext fun r ↦ looMarginal_def _ i xMinus
    rw [hfun]
    fun_prop
  have hP_mul_all : ∀ t v : ℝ, (fun j : Fin d ↦ P t j * P (v - t) j) = P v :=
    fun t v ↦ funext fun _ ↦ by
      have htv : P₀ t * P₀ (v - t) = P₀ v := by rw [hP_mul, add_sub_cancel]
      exact htv
  have hloo_pos_icc : ∀ v ∈ Set.Icc u ℓ, ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V),
      0 < looMarginal (forwardMarginal q0 (P v)) i xMinus := by
    intro v hv i xMinus
    obtain ⟨a0⟩ : Nonempty V := inferInstance
    have hx := hqt_pos v hv (insertCoord i xMinus a0)
    have hle := le_looMarginal (fun z ↦ (hqt_pos v hv z).le) (insertCoord i xMinus a0) i
    rw [eraseCoord_insertCoord] at hle
    exact lt_of_lt_of_le hx hle
  have hjoint_cont : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
      Continuous
        (Function.uncurry fun t v ↦ twoTimeLooJoint q0 (P t) (P (v - t)) i xMinus a) := by
    intro i xMinus a
    have hfun :
        (Function.uncurry fun t v ↦ twoTimeLooJoint q0 (P t) (P (v - t)) i xMinus a) =
        fun p : ℝ × ℝ ↦ ∑ x0 : Fin d → V, q0 x0 * P₀ p.1 (x0 i) a *
          ∏ j : {j : Fin d // j ≠ i}, P₀ p.2 (x0 j.1) (xMinus j) := by
      ext ⟨t, v⟩
      rw [Function.uncurry_apply_pair, twoTimeLooJoint_def]
      refine sum_congr rfl fun x0 _ ↦ ?_
      congr 1
      refine prod_congr rfl fun j _ ↦ ?_
      change (P₀ t * P₀ (v - t)) (x0 j.1) (xMinus j) = P₀ v (x0 j.1) (xMinus j)
      rw [hP_mul, add_sub_cancel]
    rw [hfun]
    have hc1 : ∀ (c b : V), Continuous (fun p : ℝ × ℝ ↦ P₀ p.1 c b) :=
      fun c b ↦ (hP_cont c b).comp continuous_fst
    have hc2 : ∀ (c b : V), Continuous (fun p : ℝ × ℝ ↦ P₀ p.2 c b) :=
      fun c b ↦ (hP_cont c b).comp continuous_snd
    fun_prop
  have hcond_cont : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
      ContinuousOn
        (Function.uncurry fun t v ↦ twoTimeLooCondProb q0 (P t) (P (v - t)) i xMinus a)
        (Set.Icc u ℓ ×ˢ Set.Icc u ℓ) := by
    intro i xMinus a
    have hfun :
        (Function.uncurry fun t v ↦ twoTimeLooCondProb q0 (P t) (P (v - t)) i xMinus a) =
        fun p : ℝ × ℝ ↦
          Function.uncurry (fun t v ↦ twoTimeLooJoint q0 (P t) (P (v - t)) i xMinus a) p /
            looMarginal (forwardMarginal q0 (P p.2)) i xMinus := by
      ext ⟨t, v⟩
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        twoTimeLooCondProb_eq_div_looMarginal q0 i (hP_row t) (hP_row (v - t)), hP_mul_all t v]
    rw [hfun]
    exact (hjoint_cont i xMinus a).continuousOn.div
      ((hloo_cont i xMinus).comp continuous_snd).continuousOn
      (fun p hp ↦ (hloo_pos_icc p.2 hp.2 i xMinus).ne')
  have hcond_pos_sq : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc u ℓ,
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (a : V),
        0 < twoTimeLooCondProb q0 (P t) (P (v - t)) i xMinus a := by
    intro t ht v hv i xMinus a
    rw [twoTimeLooCondProb_eq_div_looMarginal q0 i (hP_row t) (hP_row (v - t)),
      hP_mul_all t v]
    exact div_pos (hjoint_sq_pos t ht v hv i xMinus a) (hloo_pos_icc v hv i xMinus)
  refine prop_main_discr qtok q0 P hu huℓ hκ0 hκ1 hstep k hq_off
    (fun _ ↦ hP0)
    (fun r _ _ a ↦ hP_row r a)
    (fun t _ v _ _ ↦ by change P₀ t * P₀ (v - t) = P₀ v; rw [hP_mul, add_sub_cancel])
    (fun t ht x ↦ (hqt_pos t ht x).le)
    hqt_pos
    (fun t ht v hv ↦ hjoint_sq_pos t ht v ⟨le_trans ht.1 hv.1, hv.2⟩)
    (fun v _ x ↦ hasDerivAt_forwardMarginal_semigroup qtok P₀ hP_deriv q0 v x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hbound
  · intro t ht v hv i xMinus a
    have hv_icc : v ∈ Set.Icc u ℓ := ⟨le_trans ht.1 hv.1.le, hv.2.le⟩
    have hloo_pos_v : 0 < looMarginal (forwardMarginal q0 (P v)) i xMinus :=
      hloo_pos_icc v hv_icc i xMinus
    have hd_joint : HasDerivAt
        (fun v' ↦ twoTimeLooJoint q0 (P t) (P (v' - t)) i xMinus a)
        (∑ yMinus : {j : Fin d // j ≠ i} → V,
          twoTimeLooJoint q0 (P t) (P (v - t)) i yMinus a *
            looProductRateMatrix i qtok yMinus xMinus) v := by
      have heq : (fun v' ↦ twoTimeLooJoint q0 (P t) (P (v' - t)) i xMinus a) =
          fun v' ↦ looMarginal
            (forwardMarginal (fun x0 ↦ q0 x0 * P₀ t (x0 i) a) (P v')) i xMinus :=
        funext fun v' ↦
          twoTimeLooJoint_eq_looMarginal_weighted P₀ hP_row hP_mul q0 t v' i xMinus a
      rw [heq]
      have hd := hasDerivAt_looMarginal_product qtok i
        (hasDerivAt_forwardMarginal_semigroup qtok P₀ hP_deriv
          (fun x0 ↦ q0 x0 * P₀ t (x0 i) a) v) xMinus
      refine hd.congr_deriv ?_
      refine sum_congr rfl fun yMinus _ ↦ ?_
      rw [← twoTimeLooJoint_eq_looMarginal_weighted P₀ hP_row hP_mul q0 t v i yMinus a]
    have hd_eq : HasDerivAt
        (fun v' ↦ looMarginal (forwardMarginal q0 (P v')) i xMinus *
          twoTimeLooCondProb q0 (P t) (P (v' - t)) i xMinus a)
        (∑ yMinus : {j : Fin d // j ≠ i} → V,
          twoTimeLooJoint q0 (P t) (P (v - t)) i yMinus a *
            looProductRateMatrix i qtok yMinus xMinus) v := by
      refine hd_joint.congr_of_eventuallyEq ?_
      filter_upwards [(hloo_cont i xMinus).continuousAt.eventually_ne hloo_pos_v.ne']
        with v' hne
      rw [twoTimeLooCondProb_eq_div_looMarginal q0 i (hP_row t) (hP_row (v' - t)),
        hP_mul_all t v', mul_div_cancel₀ _ hne]
    refine hd_eq.congr_deriv ?_
    refine sum_congr rfl fun yMinus _ ↦ ?_
    rw [twoTimeLooCondProb_eq_div_looMarginal q0 i (hP_row t) (hP_row (v - t)),
      hP_mul_all t v, mul_div_cancel₀ _ (hloo_pos_icc v hv_icc i yMinus).ne']
  · intro v _ t _ i xMinus a
    exact hasDerivAt_twoTimeLooCondProb_semigroup_t qtok P₀ hP_mul hP_deriv q0 v t i xMinus a
  · intro t ht i
    have hsub : Set.Icc t ℓ ⊆ Set.Icc u ℓ := Set.Icc_subset_Icc_left ht.1
    exact continuousOn_miPartialDerivT qtok
      (fun xMinus ↦ (hloo_cont i xMinus).continuousOn)
      (fun xMinus a ↦ continuousOn_slice_right (hcond_cont i xMinus a) ht hsub)
      (fun v hv xMinus ↦ hloo_pos_icc v (hsub hv) i xMinus)
      (fun v hv xMinus a ↦ hcond_pos_sq t ht v (hsub hv) i xMinus a)
  · intro v hv i
    have hv_icc : v ∈ Set.Icc u ℓ := Set.Ioc_subset_Icc_self hv
    have hsub : Set.Icc u v ⊆ Set.Icc u ℓ := Set.Icc_subset_Icc_right hv.2
    have hc : ContinuousOn
        (fun t ↦ miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (twoTimeLooCondProb q0 (P t) (P (v - t)) i))
        (Set.Icc u v) :=
      continuousOn_miPartialDerivV qtok
        (fun xMinus ↦ continuousOn_const (c := looMarginal (forwardMarginal q0 (P v)) i xMinus))
        (fun xMinus a ↦ continuousOn_slice_left (hcond_cont i xMinus a) hsub hv_icc)
        (fun t ht xMinus a ↦ hcond_pos_sq t (hsub ht) v hv_icc i xMinus a)
    fun_prop
  · intro i
    exact continuousOn_miMixedPartialDeriv qtok qtok
      (fun xMinus ↦ ((hloo_cont i xMinus).comp continuous_snd).continuousOn)
      (fun xMinus a ↦ hcond_cont i xMinus a)
      (fun p hp xMinus a ↦ hcond_pos_sq p.1 hp.1 p.2 hp.2 i xMinus a)
  · exact (continuous_dualTotalCorrelation (hfm_cont q0)).continuousOn
  · have hc : ∀ i : Fin d, ContinuousOn
        (fun v ↦ miPartialDerivV qtok (looMarginal (forwardMarginal q0 (P v)) i)
          (looCondProb (forwardMarginal q0 (P v)) i))
        (Set.Icc u ℓ) := by
      intro i
      refine continuousOn_miPartialDerivV qtok
        (fun xMinus ↦ (hloo_cont i xMinus).continuousOn)
        (fun xMinus a ↦ ?_)
        (fun v hv xMinus a ↦ by
          rw [looCondProb_def]
          exact div_pos (hqt_pos v hv (insertCoord i xMinus a)) (hloo_pos_icc v hv i xMinus))
      have hfun : (fun v ↦ looCondProb (forwardMarginal q0 (P v)) i xMinus a) =
          fun v ↦ forwardMarginal q0 (P v) (insertCoord i xMinus a) /
            looMarginal (forwardMarginal q0 (P v)) i xMinus :=
        funext fun v ↦ looCondProb_def _ i xMinus a
      rw [hfun]
      exact (hfm_cont q0 (insertCoord i xMinus a)).continuousOn.div
        (hloo_cont i xMinus).continuousOn
        fun v hv ↦ (hloo_pos_icc v hv i xMinus).ne'
    fun_prop

/-- Antotonicity of `dualTotalCorrelation` along any single-coordinate CTMC semigroup whose
marginals are strictly positive at positive times (`appendix/proofs_main.tex`, line 17). -/
private lemma dualTotalCorrelation_semigroup_antitone {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {d : ℕ} (qtok : Matrix V V ℝ) (P₀ : ℝ → Matrix V V ℝ)
    (hq_off : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (hP_deriv : ∀ (r : ℝ) (a b : V),
      HasDerivAt (fun s ↦ P₀ s a b) ((P₀ r * coordRateMatrix qtok) a b) r)
    (q0 : (Fin d → V) → ℝ)
    (hqt_pos : ∀ r > (0 : ℝ), ∀ x : Fin d → V, 0 < forwardMarginal q0 (fun _ ↦ P₀ r) x)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    dualTotalCorrelation (forwardMarginal q0 (fun _ ↦ P₀ v)) ≤
      dualTotalCorrelation (forwardMarginal q0 (fun _ ↦ P₀ u)) := by
  have hP_cont : ∀ a b : V, Continuous (fun r ↦ P₀ r a b) :=
    fun a b ↦ continuous_iff_continuousAt.mpr fun r ↦ (hP_deriv r a b).continuousAt
  have hfm_cont : ∀ x : Fin d → V, Continuous (fun r ↦ forwardMarginal q0 (fun _ ↦ P₀ r) x) := by
    intro x
    have hfun : (fun r ↦ forwardMarginal q0 (fun _ ↦ P₀ r) x) =
        fun r ↦ ∑ x0 : Fin d → V, q0 x0 * ∏ i : Fin d, P₀ r (x0 i) (x i) := by
      ext r; rw [forwardMarginal_def]; simp only [productTransition_apply]
    rw [hfun]
    fun_prop
  have hcont : ContinuousOn
      (fun r ↦ dualTotalCorrelation (forwardMarginal q0 (fun _ ↦ P₀ r))) (Set.Icc u v) :=
    (continuous_dualTotalCorrelation hfm_cont).continuousOn
  have hderiv : ∀ r ∈ interior (Set.Icc u v),
      HasDerivAt (fun s ↦ dualTotalCorrelation (forwardMarginal q0 (fun _ ↦ P₀ s)))
        (∑ i : Fin d,
          miPartialDerivV qtok
            (looMarginal (forwardMarginal q0 (fun _ ↦ P₀ r)) i)
            (looCondProb (forwardMarginal q0 (fun _ ↦ P₀ r)) i)) r := by
    intro r hr
    rw [interior_Icc] at hr
    have hr_pos : 0 < r := lt_of_le_of_lt hu hr.1
    exact hasDerivAt_dualTotalCorrelation qtok (hqt_pos r hr_pos)
      (hasDerivAt_forwardMarginal_semigroup qtok P₀ hP_deriv q0 r)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc u v) hcont
    (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hderiv r hr).deriv]
      rw [interior_Icc] at hr
      have hr_pos : 0 < r := lt_of_le_of_lt hu hr.1
      refine sum_nonpos fun i _ ↦ ?_
      obtain ⟨a0⟩ : Nonempty V := inferInstance
      have hloo_pos : ∀ xMinus : {j : Fin d // j ≠ i} → V,
          0 < looMarginal (forwardMarginal q0 (fun _ ↦ P₀ r)) i xMinus := by
        intro xMinus
        have hx := hqt_pos r hr_pos (insertCoord i xMinus a0)
        have hle := le_looMarginal (fun z ↦ (hqt_pos r hr_pos z).le) (insertCoord i xMinus a0) i
        rw [eraseCoord_insertCoord] at hle
        exact lt_of_lt_of_le hx hle
      exact miPartialDerivV_nonpos hq_off
        (fun xMinus ↦ looMarginal_nonneg (fun z ↦ (hqt_pos r hr_pos z).le) i xMinus)
        (fun xMinus a ↦ by
          rw [looCondProb_def]
          exact div_pos (hqt_pos r hr_pos (insertCoord i xMinus a)) (hloo_pos xMinus))
        (fun xMinus ↦ sum_looCondProb (hloo_pos xMinus).ne'))
  exact hanti (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv

/-- Strict positivity of `remaskTransition S pM r (.token c) b` for $0 < p_M < 1$ and $r > 0$. -/
private lemma remaskTransition_token_pos (S : ℕ) [NeZero S] {pM r : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1) (hr : 0 < r) (c : Fin S) (b : RemaskState S) :
    0 < remaskTransition S pM r (.token c) b := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
  set ρ := Real.sqrt (1 - pM)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_lt_one : ρ < 1 := by
    have h1 : Real.sqrt (1 - pM) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    simpa using h1
  have hrρ_pos : 0 < r * ρ := mul_pos hr hρ_pos
  have hsinh_pos : 0 < Real.sinh (r * ρ) := by
    rw [Real.sinh_eq]
    have h1 : 1 < Real.exp (r * ρ) := Real.one_lt_exp_iff.mpr hrρ_pos
    have h2 : Real.exp (-(r * ρ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  cases b with
  | token c' =>
    rw [remaskTransition_token_token]
    have h1 : 0 ≤ Real.exp (-r) * (if c = c' then 1 else 0) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      split_ifs <;> norm_num
    have hcosh_gt : 1 < Real.cosh (r * ρ) := by
      rw [Real.cosh_eq]
      have hexp_gt : 1 < Real.exp (r * ρ) := Real.one_lt_exp_iff.mpr hrρ_pos
      have hinv : Real.exp (r * ρ) * Real.exp (-(r * ρ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsq : 0 < (Real.exp (r * ρ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith [Real.exp_pos (-(r * ρ))]
    have h2 : 0 < Real.exp (-r) / (S : ℝ) * (Real.cosh (r * ρ) - 1) :=
      mul_pos (div_pos (Real.exp_pos _) hS_pos) (sub_pos.mpr hcosh_gt)
    linarith
  | remask =>
    rw [remaskTransition_token_remask]
    exact mul_pos (mul_pos (Real.exp_pos _) hρ_pos) hsinh_pos
  | mask =>
    rw [remaskTransition_token_mask]
    have hcs : Real.cosh (r * ρ) + Real.sinh (r * ρ) = Real.exp (r * ρ) :=
      Real.cosh_add_sinh (r * ρ)
    have hlt_exp_rρ : Real.cosh (r * ρ) + ρ * Real.sinh (r * ρ) < Real.exp (r * ρ) := by
      nlinarith
    have hlt_exp_r : Real.exp (r * ρ) < Real.exp r :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hprod_lt : Real.exp (-r) * (Real.cosh (r * ρ) + ρ * Real.sinh (r * ρ)) <
        Real.exp (-r) * Real.exp r :=
      mul_lt_mul_of_pos_left (hlt_exp_rρ.trans hlt_exp_r) (Real.exp_pos _)
    have hexp_cancel : Real.exp (-r) * Real.exp r = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith

/-- **Invariance of dual total correlation under `remaskLiftDist`
(`appendix/proofs_main.tex`, line 17)**:
embedding an initial data distribution $q_0$ on $[S]^d$ into $(\mathrm{RemaskState}\, S)^d$
supported on token configurations preserves $\mathrm{DTC}$. -/
theorem dualTotalCorrelation_remaskLiftDist {d S : ℕ} (q0 : (Fin d → Fin S) → ℝ) :
    dualTotalCorrelation (remaskLiftDist q0) = dualTotalCorrelation q0 := by
  let emb : (Fin d → Fin S) → (Fin d → RemaskState S) := fun x0 k ↦ .token (x0 k)
  have hemb_inj : Function.Injective emb := fun x0 y0 h ↦
    funext fun k ↦ RemaskState.token.inj (congrFun h k)
  have hsh : shannonEntropy (remaskLiftDist q0) = shannonEntropy q0 := by
    rw [shannonEntropy_def, shannonEntropy_def]
    congr 1
    have hsub : (∑ x0 : Fin d → Fin S, q0 x0 * Real.log (q0 x0)) =
        ∑ x ∈ univ.image emb, remaskLiftDist q0 x * Real.log (remaskLiftDist q0 x) := by
      rw [sum_image (fun x0 _ y0 _ h ↦ hemb_inj h)]
      refine sum_congr rfl fun x0 _ ↦ ?_
      dsimp [emb]
      rw [remaskLiftDist_token]
    rw [hsub]
    refine (sum_subset (subset_univ _) fun x _ hnot ↦ ?_).symm
    have hex : ∃ k : Fin d, ∀ c : Fin S, x k ≠ .token c := by
      by_contra! hall
      apply hnot
      rw [mem_image]
      refine ⟨fun k ↦ (hall k).choose, mem_univ _, funext fun k ↦ ((hall k).choose_spec).symm⟩
    obtain ⟨k, hk⟩ := hex
    rw [remaskLiftDist_of_exists_nonToken q0 k hk, zero_mul]
  have hloo : ∀ i : Fin d, looEntropy (remaskLiftDist q0) i = looEntropy q0 i := by
    intro i
    rw [looEntropy_def, looEntropy_def, shannonEntropy_def, shannonEntropy_def]
    congr 1
    let embM : ({j : Fin d // j ≠ i} → Fin S) → ({j : Fin d // j ≠ i} → RemaskState S) :=
      fun x0M j ↦ .token (x0M j)
    have hembM_inj : Function.Injective embM := fun x0M y0M h ↦
      funext fun j ↦ RemaskState.token.inj (congrFun h j)
    have hloo_tok : ∀ x0M : {j : Fin d // j ≠ i} → Fin S,
        looMarginal (remaskLiftDist q0) i (embM x0M) = looMarginal q0 i x0M := by
      intro x0M
      rw [looMarginal_def, looMarginal_def, sum_remaskState]
      have hrem : remaskLiftDist q0 (insertCoord i (embM x0M) .remask) = 0 :=
        remaskLiftDist_of_exists_nonToken q0 i fun c ↦ by simp [insertCoord_same]
      have hmsk : remaskLiftDist q0 (insertCoord i (embM x0M) .mask) = 0 :=
        remaskLiftDist_of_exists_nonToken q0 i fun c ↦ by simp [insertCoord_same]
      rw [hrem, hmsk, add_zero, add_zero]
      refine sum_congr rfl fun c _ ↦ ?_
      have hins : insertCoord i (embM x0M) (.token c) =
          fun k ↦ .token (insertCoord i x0M c k) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [embM, hk]
      rw [hins, remaskLiftDist_token]
    have hsub : (∑ x0M : {j : Fin d // j ≠ i} → Fin S,
          looMarginal q0 i x0M * Real.log (looMarginal q0 i x0M)) =
        ∑ xM ∈ univ.image embM,
          looMarginal (remaskLiftDist q0) i xM *
            Real.log (looMarginal (remaskLiftDist q0) i xM) := by
      rw [sum_image (fun a _ b _ h ↦ hembM_inj h)]
      exact sum_congr rfl fun x0M _ ↦ by rw [hloo_tok x0M]
    rw [hsub]
    refine (sum_subset (subset_univ _) fun xM _ hnot ↦ ?_).symm
    have hex : ∃ j : {j : Fin d // j ≠ i}, ∀ c : Fin S, xM j ≠ .token c := by
      by_contra! hall
      apply hnot
      rw [mem_image]
      refine ⟨fun j ↦ (hall j).choose, mem_univ _, funext fun j ↦ ((hall j).choose_spec).symm⟩
    obtain ⟨j, hj⟩ := hex
    have hzero : looMarginal (remaskLiftDist q0) i xM = 0 := by
      rw [looMarginal_def]
      refine sum_eq_zero fun b _ ↦
        remaskLiftDist_of_exists_nonToken q0 j.1 fun c ↦ ?_
      rw [insertCoord_other i xM b j.2]
      exact hj c
    rw [hzero, zero_mul]
  simp only [dualTotalCorrelation_def, condCoordEntropy_def, hsh, hloo]

/-- **Monotonicity of dual total correlation along the uniform forward process
(`appendix/proofs_main.tex`, line 17)**:
for any probability distribution $q_0$ on $[S]^d$ and $0 \le u \le v$,
$\mathrm{DTC}(X_v) \le \mathrm{DTC}(X_u)$. -/
theorem dualTotalCorrelation_uniform_antitone (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    dualTotalCorrelation (forwardMarginal q0 (fun _ ↦ uniformTransition S v)) ≤
      dualTotalCorrelation (forwardMarginal q0 (fun _ ↦ uniformTransition S u)) := by
  obtain ⟨x0Star, hx0Star⟩ := exists_pos_of_sum_eq_one hq0_nn hq0_sum
  refine dualTotalCorrelation_semigroup_antitone (uniformQtok S) (uniformTransition S)
    (fun a b _ ↦ uniformQtok_nonneg S a b)
    (hasDerivAt_uniformTransition S) q0 ?_ hu huv
  intro r hr x
  simp only [forwardMarginal_def, productTransition_apply]
  exact lt_of_lt_of_le
    (mul_pos hx0Star (prod_pos fun i _ ↦ uniformTransition_pos S hr (x0Star i) (x i)))
    (single_le_sum
      (fun x0 _ ↦ mul_nonneg (hq0_nn x0)
        (prod_nonneg fun i _ ↦ uniformTransition_nonneg S hr.le (x0 i) (x i)))
      (mem_univ x0Star))

/-- **Initial bound for dual total correlation under the uniform forward process
(`appendix/proofs_main.tex`, line 17)**:
$\mathrm{DTC}(X_u) \le \mathrm{DTC}(X_0)$ for all $u \ge 0$. -/
theorem dualTotalCorrelation_uniform_le (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {u : ℝ} (hu : 0 ≤ u) :
    dualTotalCorrelation (forwardMarginal q0 (fun _ ↦ uniformTransition S u)) ≤
      dualTotalCorrelation q0 := by
  have h := dualTotalCorrelation_uniform_antitone S hq0_nn hq0_sum le_rfl hu
  simpa [uniformTransition_zero, forwardMarginal_one] using h

/-- **Monotonicity of dual total correlation along the remasking forward process
(`appendix/proofs_main.tex`, line 17)**:
for any probability distribution $q_0$ on $[S]^d$, $0 < p_M < 1$, and $0 \le u \le v$,
$\mathrm{DTC}(X_v) \le \mathrm{DTC}(X_u)$. -/
theorem dualTotalCorrelation_remask_antitone (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {pM u v : ℝ} (hp0 : 0 < pM) (hp1 : pM < 1) (hu : 0 ≤ u) (huv : u ≤ v) :
    dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM v)) ≤
      dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM u)) := by
  have : Nonempty (RemaskState S) := ⟨.mask⟩
  obtain ⟨x0Star, hx0Star⟩ := exists_pos_of_sum_eq_one hq0_nn hq0_sum
  refine dualTotalCorrelation_semigroup_antitone (remaskQtok S pM) (remaskTransition S pM)
    (fun a b _ ↦ remaskQtok_nonneg S hp0.le hp1.le a b)
    (hasDerivAt_remaskTransition S hp1.le) (remaskLiftDist q0) ?_ hu huv
  intro r hr x
  rw [forwardMarginal_remaskLiftDist]
  exact lt_of_lt_of_le
    (mul_pos hx0Star
      (prod_pos fun i _ ↦ remaskTransition_token_pos S hp0 hp1 hr (x0Star i) (x i)))
    (single_le_sum
      (fun x0 _ ↦ mul_nonneg (hq0_nn x0)
        (prod_nonneg fun i _ ↦ (remaskTransition_token_pos S hp0 hp1 hr (x0 i) (x i)).le))
      (mem_univ x0Star))

/-- **Initial bound for dual total correlation under the remasking forward process
(`appendix/proofs_main.tex`, line 17)**:
$\mathrm{DTC}(X_u) \le \mathrm{DTC}(X_0)$ for all $u \ge 0$ and $0 < p_M < 1$. -/
theorem dualTotalCorrelation_remask_le (S : ℕ) [NeZero S] {d : ℕ}
    {q0 : (Fin d → Fin S) → ℝ} (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {pM u : ℝ} (hp0 : 0 < pM) (hp1 : pM < 1) (hu : 0 ≤ u) :
    dualTotalCorrelation
        (forwardMarginal (remaskLiftDist q0) (fun _ ↦ remaskTransition S pM u)) ≤
      dualTotalCorrelation q0 := by
  have h := dualTotalCorrelation_remask_antitone S hq0_nn hq0_sum hp0 hp1 le_rfl hu
  simpa [remaskTransition_zero, forwardMarginal_one, dualTotalCorrelation_remaskLiftDist] using h

private lemma looMarginal_forwardMarginal_update_one {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (q0 : (Fin d → V) → ℝ) (R : Fin d → Matrix V V ℝ) (i : Fin d)
    (hR : ∀ a : V, ∑ b : V, R i a b = 1) (xMinus : {j : Fin d // j ≠ i} → V) :
    looMarginal (forwardMarginal q0 (Function.update R i 1)) i xMinus =
      looMarginal (forwardMarginal q0 R) i xMinus := by
  have h1 : ∀ a : V, ∑ b : V, (1 : Matrix V V ℝ) a b = 1 := fun a ↦ by simp [Matrix.one_apply]
  have heq := sum_twoTimeLooJoint q0 (Pt := fun _ ↦ 1) (PΔ := R) i h1 hR xMinus
  simp only [one_mul] at heq
  rw [← heq, looMarginal_def]
  refine sum_congr rfl fun b _ ↦ ?_
  have hj := twoTimeLooJoint_eq_forwardMarginal q0 (fun _ ↦ (1 : Matrix V V ℝ)) R i xMinus b
  simp only [one_mul] at hj
  exact hj.symm

/-- **Proposition 3 for uniform diffusion (`\label{prop:main-discr}`, `results.tex`, lines 74–80)**:
for any data distribution $q_0$ on $[S]^d$ ($q_0 \ge 0$, $\sum q_0 = 1$) and interval $[u, \ell]$
($0 < u \le \ell$) satisfying $\ell - u \le \kappa \min(1, u)$ ($0 \le \kappa \le 1$),
$$\mathcal{L}_{\mathrm{discr}}^{(k)} \le 14 \kappa
  \bigl(\mathrm{DTC}(X_u) - \mathrm{DTC}(X_\ell)\bigr).$$ -/
theorem prop_main_discr_uniform (S : ℕ) [NeZero S] {d : ℕ}
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {u ℓ κ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ℓ - u ≤ κ * min 1 u) :
    let P := fun r (_ : Fin d) ↦ uniformTransition S r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal q0 (P t)) (P (ℓ - t))
    let sTrue := fun t ↦ concreteScore (forwardMarginal q0 (P t))
    let sTilde := fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    discrErrStep (fun _ ↦ uniformQtok S) qJoint sTrue sTilde u ℓ ≤
      14 * κ * (dualTotalCorrelation (forwardMarginal q0 (P u)) -
        dualTotalCorrelation (forwardMarginal q0 (P ℓ))) := by
  intro P qJoint sTrue sTilde
  obtain ⟨x0Star, hx0Star⟩ := exists_pos_of_sum_eq_one hq0_nn hq0_sum
  have hqt_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x : Fin d → Fin S, 0 < forwardMarginal q0 (P t) x := by
    intro t ht x
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    simp only [forwardMarginal_def, productTransition_apply, P]
    exact lt_of_lt_of_le
      (mul_pos hx0Star (prod_pos fun i _ ↦ uniformTransition_pos S ht_pos (x0Star i) (x i)))
      (single_le_sum
        (fun x0 _ ↦ mul_nonneg (hq0_nn x0)
          (prod_nonneg fun i _ ↦ uniformTransition_nonneg S ht_pos.le (x0 i) (x i)))
        (mem_univ x0Star))
  have hjoint_sq_pos : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc u ℓ,
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → Fin S) (a : Fin S),
        0 < twoTimeLooJoint q0 (P t) (P (v - t)) i xMinus a := by
    intro t ht v hv i xMinus a
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have hv_pos : 0 < v := lt_of_lt_of_le hu hv.1
    have htv : uniformTransition S t * uniformTransition S (v - t) = uniformTransition S v := by
      rw [uniformTransition_mul, add_sub_cancel]
    rw [twoTimeLooJoint_def]
    simp_rw [P, htv]
    exact lt_of_lt_of_le
      (mul_pos (mul_pos hx0Star (uniformTransition_pos S ht_pos (x0Star i) a))
        (prod_pos fun j _ ↦ uniformTransition_pos S hv_pos (x0Star j.1) (xMinus j)))
      (single_le_sum
        (fun x0 _ ↦ mul_nonneg
          (mul_nonneg (hq0_nn x0) (uniformTransition_nonneg S ht_pos.le (x0 i) a))
          (prod_nonneg fun j _ ↦ uniformTransition_nonneg S hv_pos.le (x0 j.1) (xMinus j)))
        (mem_univ x0Star))
  have hmain := prop_main_discr_of_semigroup (uniformQtok S) (uniformTransition S) q0
    hu huℓ hκ0 hκ1 hstep 1
    (fun a b _ ↦ uniformQtok_nonneg S a b) (uniformTransition_zero S)
    (sum_uniformTransition_row S) (uniformTransition_mul S) (hasDerivAt_uniformTransition S)
    hqt_pos hjoint_sq_pos (fun v hv t ht i ↦ ?_)
  · have hdtc_nn : 0 ≤ dualTotalCorrelation (forwardMarginal q0 (P u)) -
        dualTotalCorrelation (forwardMarginal q0 (P ℓ)) :=
      sub_nonneg.mpr (dualTotalCorrelation_uniform_antitone S hq0_nn hq0_sum hu.le huℓ)
    have hconst : (1 + 2 * κ) * (1 + 4 * κ) ^ 1 - 1 ≤ 14 * κ := by nlinarith
    exact hmain.trans (mul_le_mul_of_nonneg_right hconst hdtc_nn)
  · have ht_pos : 0 < t := lt_trans hu ht.1
    have hv_pos : 0 < v := lt_trans hu hv.1
    have ht_icc : t ∈ Set.Icc u ℓ := ⟨ht.1.le, le_trans ht.2.le hv.2⟩
    have hv_icc : v ∈ Set.Icc u ℓ := Set.Ioc_subset_Icc_self hv
    have hP_mul_tv : (fun j : Fin d ↦ P t j * P (v - t) j) = P v :=
      funext fun _ ↦ by
        change uniformTransition S t * uniformTransition S (v - t) = uniformTransition S v
        rw [uniformTransition_mul, add_sub_cancel]
    have hloo_pos : ∀ xMinus : {j : Fin d // j ≠ i} → Fin S,
        0 < looMarginal (forwardMarginal q0 (P v)) i xMinus := fun xMinus ↦ by
      have a0 : Fin S := ⟨0, NeZero.pos S⟩
      have hle := le_looMarginal (fun z ↦ (hqt_pos v hv_icc z).le) (insertCoord i xMinus a0) i
      rw [eraseCoord_insertCoord] at hle
      exact lt_of_lt_of_le (hqt_pos v hv_icc (insertCoord i xMinus a0)) hle
    rw [Nat.cast_one]
    refine uniform_miMixedPartialDeriv_le S
      (looMarginal (forwardMarginal q0 (P v)) i)
      (fun xMinus ↦ looMarginal_nonneg (fun z ↦ (hqt_pos v hv_icc z).le) i xMinus)
      (fun xMinus a ↦ by
        rw [twoTimeLooCondProb_eq_div_looMarginal q0 (Pt := P t) (PΔ := P (v - t)) i
          (sum_uniformTransition_row S t) (sum_uniformTransition_row S (v - t)), hP_mul_tv]
        exact div_pos (hjoint_sq_pos t ht_icc v hv_icc i xMinus a) (hloo_pos xMinus))
      (fun xMinus ↦ by
        have hne : looMarginal (forwardMarginal q0 (fun j ↦ P t j * P (v - t) j)) i xMinus ≠ 0 := by
          rw [hP_mul_tv]; exact (hloo_pos xMinus).ne'
        exact sum_twoTimeLooCondProb q0 (Pt := P t) (PΔ := P (v - t)) i
          (sum_uniformTransition_row S t) (sum_uniformTransition_row S (v - t)) xMinus hne)
      ht_pos (fun xMinus a ↦ ?_)
    let qUpd := forwardMarginal q0 (Function.update (P v) i 1)
    have hloo_upd := looMarginal_forwardMarginal_update_one q0 (P v) i
      (sum_uniformTransition_row S v) xMinus
    have hqUpd_nn : ∀ z : Fin d → Fin S, 0 ≤ qUpd z :=
      forwardMarginal_nonneg hq0_nn fun j c b ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Matrix.one_apply]; split_ifs <;> norm_num
        · rw [Function.update_of_ne hji]; exact uniformTransition_nonneg S hv_pos.le c b
    have hp0_nn : 0 ≤ looCondProb qUpd i xMinus a := by
      rw [looCondProb_def, hloo_upd]
      exact div_nonneg (hqUpd_nn _) (hloo_pos xMinus).le
    have hp0_sum : ∑ c : Fin S, looCondProb qUpd i xMinus c = 1 :=
      sum_looCondProb (by rw [hloo_upd]; exact (hloo_pos xMinus).ne')
    rw [twoTimeLooCondProb_def, hP_mul_tv]
    change (1 - Real.exp (-t)) * uniformNu S t a ≤
      ∑ c : Fin S, looCondProb qUpd i xMinus c * uniformTransition S t c a
    rw [uniformCondProb_eq_from_zero S t hp0_sum a, uniformNu_apply]
    linarith [mul_nonneg hp0_nn (Real.exp_pos (-t)).le]

/-- **Proposition 3 for remasking diffusion (`\label{prop:main-discr}`, `results.tex`,
lines 74–80)**:
for any data distribution $q_0$ on $[S]^d$ ($q_0 \ge 0$, $\sum q_0 = 1$), remasking parameter
$0 < p_M < 1$, and interval $[u, \ell]$ ($0 < u \le \ell$) satisfying
$\ell - u \le \kappa \min(1, u)$ ($0 \le \kappa \le 1$),
$$\mathcal{L}_{\mathrm{discr}}^{(k)} \le 74 \kappa
  \bigl(\mathrm{DTC}(X_u) - \mathrm{DTC}(X_\ell)\bigr).$$ -/
theorem prop_main_discr_remask (S : ℕ) [NeZero S] {d : ℕ}
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x, 0 ≤ q0 x) (hq0_sum : ∑ x, q0 x = 1)
    {pM u ℓ κ : ℝ} (hp0 : 0 < pM) (hp1 : pM < 1)
    (hu : 0 < u) (huℓ : u ≤ ℓ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hstep : ℓ - u ≤ κ * min 1 u) :
    let qLift := remaskLiftDist q0
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let qJoint := fun t ↦ twoTimeJoint (forwardMarginal qLift (P t)) (P (ℓ - t))
    let sTrue := fun t ↦ concreteScore (forwardMarginal qLift (P t))
    let sTilde := fun t xEll y x ↦ bayesOptScore qLift (P t) (P (ℓ - t)) xEll y x
    discrErrStep (fun _ ↦ remaskQtok S pM) qJoint sTrue sTilde u ℓ ≤
      74 * κ * (dualTotalCorrelation (forwardMarginal qLift (P u)) -
        dualTotalCorrelation (forwardMarginal qLift (P ℓ))) := by
  intro qLift P qJoint sTrue sTilde
  have : Nonempty (RemaskState S) := ⟨.mask⟩
  obtain ⟨x0Star, hx0Star⟩ := exists_pos_of_sum_eq_one hq0_nn hq0_sum
  have hqt_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x : Fin d → RemaskState S,
      0 < forwardMarginal qLift (P t) x := by
    intro t ht x
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    rw [forwardMarginal_remaskLiftDist]
    exact lt_of_lt_of_le
      (mul_pos hx0Star
        (prod_pos fun i _ ↦ remaskTransition_token_pos S hp0 hp1 ht_pos (x0Star i) (x i)))
      (single_le_sum
        (fun x0 _ ↦ mul_nonneg (hq0_nn x0)
          (prod_nonneg fun i _ ↦ (remaskTransition_token_pos S hp0 hp1 ht_pos (x0 i) (x i)).le))
        (mem_univ x0Star))
  have hjoint_lift : ∀ (t v : ℝ) (i : Fin d)
      (xMinus : {j : Fin d // j ≠ i} → RemaskState S) (a : RemaskState S),
      twoTimeLooJoint qLift (P t) (P (v - t)) i xMinus a =
        ∑ x0 : Fin d → Fin S,
          q0 x0 * remaskTransition S pM t (.token (x0 i)) a *
            ∏ j : {j : Fin d // j ≠ i}, remaskTransition S pM v (.token (x0 j.1)) (xMinus j) := by
    intro t v i xMinus a
    have htv : remaskTransition S pM t * remaskTransition S pM (v - t) =
        remaskTransition S pM v := by
      rw [remaskTransition_mul S hp1.le, add_sub_cancel]
    rw [twoTimeLooJoint_def]
    simp_rw [qLift, remaskLiftDist_def, P, htv, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ ?_
    rw [sum_eq_single (fun k ↦ RemaskState.token (x0 k))]
    · simp
    · intro z _ hne; simp [hne]
    · simp
  have hjoint_sq_pos : ∀ t ∈ Set.Icc u ℓ, ∀ v ∈ Set.Icc u ℓ,
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → RemaskState S) (a : RemaskState S),
        0 < twoTimeLooJoint qLift (P t) (P (v - t)) i xMinus a := by
    intro t ht v hv i xMinus a
    have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
    have hv_pos : 0 < v := lt_of_lt_of_le hu hv.1
    rw [hjoint_lift]
    exact lt_of_lt_of_le
      (mul_pos (mul_pos hx0Star (remaskTransition_token_pos S hp0 hp1 ht_pos (x0Star i) a))
        (prod_pos fun j _ ↦ remaskTransition_token_pos S hp0 hp1 hv_pos (x0Star j.1) (xMinus j)))
      (single_le_sum
        (fun x0 _ ↦ mul_nonneg
          (mul_nonneg (hq0_nn x0) (remaskTransition_token_pos S hp0 hp1 ht_pos (x0 i) a).le)
          (prod_nonneg fun j _ ↦
            (remaskTransition_token_pos S hp0 hp1 hv_pos (x0 j.1) (xMinus j)).le))
        (mem_univ x0Star))
  have hmain := prop_main_discr_of_semigroup (remaskQtok S pM) (remaskTransition S pM) qLift
    hu huℓ hκ0 hκ1 hstep 2
    (fun a b _ ↦ remaskQtok_nonneg S hp0.le hp1.le a b) (remaskTransition_zero S pM)
    (sum_remaskTransition_row S pM) (remaskTransition_mul S hp1.le)
    (hasDerivAt_remaskTransition S hp1.le) hqt_pos hjoint_sq_pos (fun v hv t ht i ↦ ?_)
  · have hdtc_nn : 0 ≤ dualTotalCorrelation (forwardMarginal qLift (P u)) -
        dualTotalCorrelation (forwardMarginal qLift (P ℓ)) :=
      sub_nonneg.mpr (dualTotalCorrelation_remask_antitone S hq0_nn hq0_sum hp0 hp1 hu.le huℓ)
    have hconst : (1 + 2 * κ) * (1 + 4 * κ) ^ 2 - 1 ≤ 74 * κ := by
      have hκ_sq : κ ^ 2 ≤ κ := by nlinarith
      have hκ_cu : κ ^ 3 ≤ κ ^ 2 := by nlinarith [sq_nonneg κ]
      nlinarith
    exact hmain.trans (mul_le_mul_of_nonneg_right hconst hdtc_nn)
  · have ht_pos : 0 < t := lt_trans hu ht.1
    have hv_pos : 0 < v := lt_trans hu hv.1
    have ht_icc : t ∈ Set.Icc u ℓ := ⟨ht.1.le, le_trans ht.2.le hv.2⟩
    have hv_icc : v ∈ Set.Icc u ℓ := Set.Ioc_subset_Icc_self hv
    have hP_mul_tv : (fun j : Fin d ↦ P t j * P (v - t) j) = P v :=
      funext fun _ ↦ by
        change remaskTransition S pM t * remaskTransition S pM (v - t) = remaskTransition S pM v
        rw [remaskTransition_mul S hp1.le, add_sub_cancel]
    have hloo_pos : ∀ xMinus : {j : Fin d // j ≠ i} → RemaskState S,
        0 < looMarginal (forwardMarginal qLift (P v)) i xMinus := fun xMinus ↦ by
      have hle := le_looMarginal (fun z ↦ (hqt_pos v hv_icc z).le) (insertCoord i xMinus .mask) i
      rw [eraseCoord_insertCoord] at hle
      exact lt_of_lt_of_le (hqt_pos v hv_icc (insertCoord i xMinus .mask)) hle
    let qUpd := forwardMarginal qLift (Function.update (P v) i 1)
    have hloo_upd := looMarginal_forwardMarginal_update_one qLift (P v) i
      (sum_remaskTransition_row S pM v)
    have hqUpd_nonTok : ∀ (xMinus : {j : Fin d // j ≠ i} → RemaskState S) (b : RemaskState S),
        (∀ c : Fin S, b ≠ .token c) → looCondProb qUpd i xMinus b = 0 := by
      intro xMinus b hb
      rw [looCondProb_def]
      have h0 : qUpd (insertCoord i xMinus b) = 0 := by
        change forwardMarginal (remaskLiftDist q0) (Function.update (P v) i 1)
          (insertCoord i xMinus b) = 0
        rw [forwardMarginal_remaskLiftDist]
        refine sum_eq_zero fun x0 _ ↦ ?_
        rw [mul_eq_zero]
        right
        refine prod_eq_zero (mem_univ i) ?_
        rw [Function.update_self, insertCoord_same, Matrix.one_apply_ne fun h ↦ hb (x0 i) h.symm]
      rw [h0, zero_div]
    let p0Cond : ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ :=
      fun xMinus c ↦ looCondProb qUpd i xMinus (.token c)
    have hp0_nn : ∀ xMinus c, 0 ≤ p0Cond xMinus c := by
      intro xMinus c
      change 0 ≤ looCondProb qUpd i xMinus (.token c)
      rw [looCondProb_def, hloo_upd]
      refine div_nonneg ?_ (hloo_pos xMinus).le
      change 0 ≤ forwardMarginal (remaskLiftDist q0) (Function.update (P v) i 1) _
      rw [forwardMarginal_remaskLiftDist]
      refine sum_nonneg fun x0 _ ↦ mul_nonneg (hq0_nn x0) (prod_nonneg fun j _ ↦ ?_)
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Matrix.one_apply]; split_ifs <;> norm_num
      · rw [Function.update_of_ne hji]
        exact (remaskTransition_token_pos S hp0 hp1 hv_pos (x0 j) _).le
    have hp0_sum : ∀ xMinus, ∑ c : Fin S, p0Cond xMinus c = 1 := by
      intro xMinus
      have htot : ∑ b : RemaskState S, looCondProb qUpd i xMinus b = 1 :=
        sum_looCondProb (by rw [hloo_upd]; exact (hloo_pos xMinus).ne')
      rw [sum_remaskState, hqUpd_nonTok xMinus .remask (by simp),
        hqUpd_nonTok xMinus .mask (by simp), add_zero, add_zero] at htot
      exact htot
    rw [Nat.cast_ofNat]
    refine remask_miMixedPartialDeriv_le S hp0.le hp1.le ht_pos
      (looMarginal (forwardMarginal qLift (P v)) i) p0Cond
      (fun xMinus ↦ looMarginal_nonneg (fun z ↦ (hqt_pos v hv_icc z).le) i xMinus)
      (fun xMinus a ↦ by
        rw [twoTimeLooCondProb_eq_div_looMarginal qLift (Pt := P t) (PΔ := P (v - t)) i
          (sum_remaskTransition_row S pM t) (sum_remaskTransition_row S pM (v - t)), hP_mul_tv]
        exact div_pos (hjoint_sq_pos t ht_icc v hv_icc i xMinus a) (hloo_pos xMinus))
      (fun xMinus ↦ by
        have hne :
            looMarginal (forwardMarginal qLift (fun j ↦ P t j * P (v - t) j)) i xMinus ≠ 0 := by
          rw [hP_mul_tv]; exact (hloo_pos xMinus).ne'
        exact sum_twoTimeLooCondProb qLift (Pt := P t) (PΔ := P (v - t)) i
          (sum_remaskTransition_row S pM t) (sum_remaskTransition_row S pM (v - t)) xMinus hne)
      hp0_nn hp0_sum (fun xMinus a ↦ ?_)
    have hcond_eq : twoTimeLooCondProb qLift (P t) (P (v - t)) i xMinus a =
        ∑ c : Fin S, p0Cond xMinus c * remaskTransition S pM t (.token c) a := by
      rw [twoTimeLooCondProb_def, hP_mul_tv]
      change ∑ b : RemaskState S, looCondProb qUpd i xMinus b * remaskTransition S pM t b a = _
      rw [sum_remaskState, hqUpd_nonTok xMinus .remask (by simp),
        hqUpd_nonTok xMinus .mask (by simp), zero_mul, zero_mul, add_zero, add_zero]
    rw [hcond_eq, remaskCondProb_eq_from_zero S pM ht_pos.ne' (hp0_sum xMinus) a]
    cases a <;> rfl

end ConcreteDiscretizationDTC

end Papers.arxiv_2608_23554
