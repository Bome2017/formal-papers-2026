module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23944.Concentration
public import Papers.arxiv_2605_23944.Decomposition
public import Papers.arxiv_2605_23944.PosteriorUtilityApprox
public import Papers.arxiv_2605_23944.RateFunction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-Dimensional Posterior Menu Utility Limit and Orthogonal Maxima Asymptotics

This module completes Proposition 2 (`prop: utility_approx`) and the asymptotic orthogonal maximum
limit in Dong, Jhunjhunwala, and Kanoria, *Right-Sizing Communication and Recommendation Set Size
in AI-Assisted Search* (`arXiv:2605.23944v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23944.exists_expectedMenuUtility_approx_uniform`: uniform compact-box
  approximation of expected menu utility by $f(\rho, \alpha)$ at rate $O(\sqrt{(\log d)/d})$
  for $\rho \in [0, \rho_{\max}]$ and $\alpha \in [0, \alpha_{\max}]$.
* `Papers.arxiv_2605_23944.exists_expectedMenuUtility_approx`,
  `Papers.arxiv_2605_23944.proposition_utility_approx`: pointwise high-dimensional
  approximation $\mathbb{E}[U(n, \kappa)] = f(\rho, \alpha) + O(\sqrt{(\log d)/d})$
  for $d \ge d_0$ and all $d \ge 4$ (Proposition 2).
* `Papers.arxiv_2605_23944.tendsto_integral_orthMax`: convergence of the expected maximum
  $\mathbb{E}[M_n]$ of $n = \lfloor e^{d \alpha} \rfloor$ independent equatorial projections in
  $\mathbb{R}^{d - 1}$ to $\sqrt{1 - e^{-2\alpha}}$ as $d \to \infty$.

## Source correspondence

* Section 3.2, Proposition 2 (`prop: utility_approx`) and Appendix B.1
  (`sec:proof_prop_util_approx`): `exists_expectedMenuUtility_approx_uniform`,
  `exists_expectedMenuUtility_approx`, `proposition_utility_approx`.
* Section 4, Theorem 7 (`thm:tilt_opt`) auxiliary limit $\lim_{d \to \infty} \mathbb{E}[M_n] =
  \sqrt{1 - e^{-2\alpha}}$: `tendsto_integral_orthMax`.

## Formalization notes

None (uses the repaired constant bounds from `PosteriorUtilityApprox`).
-/

public section
noncomputable section
namespace Papers.arxiv_2605_23944

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Elementary floor, exponential, truncation, and product-measure helpers -/

private lemma half_le_natFloor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  rcases lt_or_ge x 2 with hlt | hge
  · have h1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by
      exact_mod_cast (Nat.le_floor (by exact_mod_cast hx) : 1 ≤ Nat.floor x)
    linarith
  · linarith [Nat.sub_one_lt_floor x]

private lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

private lemma sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sub_nonneg.mpr hab)]
  have hprod : 0 ≤ 2 * Real.sqrt a * (Real.sqrt b - Real.sqrt a) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma integral_le_add_two_mul_measureReal_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_bd : ∀ᵐ ω ∂μ, |Z ω| ≤ 1) {t : ℝ} (ht : -1 ≤ t) :
    ∫ ω, Z ω ∂μ ≤ t + 2 * μ.real {ω | t ≤ Z ω} := by
  let S : Set Ω := {ω | t ≤ Z ω}
  have hS : MeasurableSet S := measurableSet_Ici.preimage hZ
  have hint_Z : Integrable Z μ :=
    Integrable.of_bound hZ.aestronglyMeasurable 1
      (by filter_upwards [hZ_bd] with ω hω; rwa [Real.norm_eq_abs])
  have hint_ind : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrableOn_const (measure_ne_top μ S)).integrable_indicator hS
  have hpt : ∀ᵐ ω ∂μ, Z ω ≤ t + 2 * S.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [hZ_bd] with ω hω
    by_cases hmem : ω ∈ S
    · rw [indicator_of_mem hmem, Pi.one_apply]; linarith [(abs_le.mp hω).2]
    · rw [indicator_of_notMem hmem]; simp only [S, mem_ofPred_eq, not_le] at hmem; linarith
  calc ∫ ω, Z ω ∂μ ≤ ∫ ω, (t + 2 * S.indicator (1 : Ω → ℝ) ω) ∂μ :=
        integral_mono_ae hint_Z ((integrable_const t).add (hint_ind.const_mul 2)) hpt
    _ = t + 2 * μ.real S := by
        rw [integral_add (integrable_const t) (hint_ind.const_mul 2), integral_const,
          probReal_univ, one_smul, integral_const_mul, integral_indicator_one hS]

private lemma sub_two_mul_measureReal_lt_le_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_bd : ∀ᵐ ω ∂μ, |Z ω| ≤ 1) {t : ℝ} (ht : t ≤ 1) :
    t - 2 * μ.real {ω | Z ω < t} ≤ ∫ ω, Z ω ∂μ := by
  let S : Set Ω := {ω | Z ω < t}
  have hS : MeasurableSet S := measurableSet_Iio.preimage hZ
  have hint_Z : Integrable Z μ :=
    Integrable.of_bound hZ.aestronglyMeasurable 1
      (by filter_upwards [hZ_bd] with ω hω; rwa [Real.norm_eq_abs])
  have hint_ind : Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    (integrableOn_const (measure_ne_top μ S)).integrable_indicator hS
  have hpt : ∀ᵐ ω ∂μ, t - 2 * S.indicator (1 : Ω → ℝ) ω ≤ Z ω := by
    filter_upwards [hZ_bd] with ω hω
    by_cases hmem : ω ∈ S
    · rw [indicator_of_mem hmem, Pi.one_apply]; linarith [(abs_le.mp hω).1]
    · rw [indicator_of_notMem hmem]; simp only [S, mem_ofPred_eq, not_lt] at hmem; linarith
  calc t - 2 * μ.real S = ∫ ω, (t - 2 * S.indicator (1 : Ω → ℝ) ω) ∂μ := by
        rw [integral_sub (integrable_const t) (hint_ind.const_mul 2), integral_const,
          probReal_univ, one_smul, integral_const_mul, integral_indicator_one hS]
    _ ≤ ∫ ω, Z ω ∂μ :=
        integral_mono_ae ((integrable_const t).sub (hint_ind.const_mul 2)) hint_Z hpt

private lemma ae_mem_Ioo_fidelity' (d : ℕ) (κ : ℝ) :
    ∀ᵐ w ∂fidelityMeasure d κ, w ∈ Ioo (-1 : ℝ) 1 := by
  rw [ae_iff, fidelityMeasure_def, show {w : ℝ | w ∉ Ioo (-1) 1} = (Ioo (-1) 1)ᶜ from rfl,
    withDensity_apply _ measurableSet_Ioo.compl, setLIntegral_congr_fun measurableSet_Ioo.compl
      (fun w hw ↦ by rw [fidelityPDF_of_notMem_Ioo hw, ENNReal.ofReal_zero])]; simp

private lemma integral_fidelity_zero_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∫ x, x ∂fidelityMeasure d 0 = 0 := by
  rw [fidelityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_fidelityPDF d 0).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (fidelityPDF d 0 x)).toReal • x) =
      fun x : ℝ ↦ x * fidelityPDF d 0 x := by
    ext x; rw [ENNReal.toReal_ofReal (fidelityPDF_nonneg d 0 x), smul_eq_mul, mul_comm]
  rw [heq]
  obtain ⟨_, hpdf⟩ := fidelityPDF_eq_normConst_mul hd (κ := 0) le_rfl
  have hodd : (fun x : ℝ ↦ (0 - x) * fidelityPDF d 0 (0 - x)) =
      fun x : ℝ ↦ -(x * fidelityPDF d 0 x) := by
    ext x; simp only [zero_sub]
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · have hnx : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hpdf (-x) hnx, hpdf x hx]; simp
    · have hnx : -x ∉ Ioo (-1 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [fidelityPDF_of_notMem_Ioo hnx, fidelityPDF_of_notMem_Ioo hx]; ring
  have hneg : ∫ x : ℝ, (0 - x) * fidelityPDF d 0 (0 - x) = ∫ x : ℝ, x * fidelityPDF d 0 x :=
    integral_sub_left_eq_self (fun x : ℝ ↦ x * fidelityPDF d 0 x) volume 0
  rw [hodd, integral_neg] at hneg
  linarith

private abbrev pairProdMeasure (d : ℕ) (ρ : ℝ) (n : ℕ) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n ↦ fidelityMeasure d (kappaOfRho d ρ)).prod
    (Measure.pi fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)

private lemma isProbabilityMeasure_pairProdMeasure {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Ico 0 1) (n : ℕ) : IsProbabilityMeasure (pairProdMeasure d ρ n) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) (kappaOfRho_nonneg hd hρ)
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  rw [pairProdMeasure]; infer_instance

private lemma measurePreserving_pairCoord {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1)
    {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 i, p.2 i))
      (pairProdMeasure d ρ n) (samplePairMeasure d ρ) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) (kappaOfRho_nonneg hd hρ)
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  rw [samplePairMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ fidelityMeasure d (kappaOfRho d ρ)) i).prod
    (measurePreserving_eval (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) i)

private lemma ae_forall_abs_le_one_pairProdMeasure {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Ico 0 1) (n : ℕ) :
    ∀ᵐ p : (Fin n → ℝ) × (Fin n → ℝ) ∂pairProdMeasure d ρ n,
      (∀ i, |p.1 i| ≤ 1) ∧ (∀ i, |p.2 i| ≤ 1) := by
  rw [eventually_and, eventually_all, eventually_all]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hmp := measurePreserving_pairCoord hd hρ i
    rw [samplePairMeasure_def] at hmp
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp
      hmp.quasiMeasurePreserving).tendsto_ae.eventually
      (ae_mem_Ioo_fidelity' d (kappaOfRho d ρ))] with p hp using le_of_lt (abs_lt.mpr hp)
  · have hmp := measurePreserving_pairCoord hd hρ i
    rw [samplePairMeasure_def] at hmp
    filter_upwards [(Measure.quasiMeasurePreserving_snd.comp
      hmp.quasiMeasurePreserving).tendsto_ae.eventually
      (ae_mem_Ioo_fidelity' (d - 1) 0)] with p hp using le_of_lt (abs_lt.mpr hp)

private lemma pairProdMeasure_real_exists_le {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1)
    (n : ℕ) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (pairProdMeasure d ρ n).real {p | ∃ i : Fin n, (p.1 i, p.2 i) ∈ E} ≤
      (n : ℝ) * (samplePairMeasure d ρ).real E := by
  have := isProbabilityMeasure_pairProdMeasure hd hρ n
  have hsub : {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ i : Fin n, (p.1 i, p.2 i) ∈ E} =
      ⋃ i : Fin n, (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 i, p.2 i)) ⁻¹' E := by
    ext p; simp
  rw [hsub]
  calc (pairProdMeasure d ρ n).real
          (⋃ i : Fin n, (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 i, p.2 i)) ⁻¹' E)
      ≤ ∑ i : Fin n, (pairProdMeasure d ρ n).real
          ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 i, p.2 i)) ⁻¹' E) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _i : Fin n, (samplePairMeasure d ρ).real E := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(measurePreserving_pairCoord hd hρ i).measureReal_preimage hE.nullMeasurableSet]
    _ = (n : ℝ) * (samplePairMeasure d ρ).real E := by simp

private lemma pairProdMeasure_real_forall_eq {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1)
    (n : ℕ) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (pairProdMeasure d ρ n).real {p | ∀ i : Fin n, (p.1 i, p.2 i) ∈ E} =
      ((samplePairMeasure d ρ).real E) ^ n := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) (kappaOfRho_nonneg hd hρ)
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  induction n with
  | zero =>
    have := isProbabilityMeasure_pairProdMeasure hd hρ 0
    have huniv : {p : (Fin 0 → ℝ) × (Fin 0 → ℝ) | ∀ i : Fin 0, (p.1 i, p.2 i) ∈ E} = univ := by
      ext p; simp
    rw [huniv, probReal_univ, pow_zero]
  | succ m ih =>
    have := isProbabilityMeasure_pairProdMeasure hd hρ (m + 1)
    have := isProbabilityMeasure_pairProdMeasure hd hρ m
    have := isProbabilityMeasure_samplePairMeasure hd hρ
    let μW := fidelityMeasure d (kappaOfRho d ρ)
    let μX := fidelityMeasure (d - 1) 0
    let e₁ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmMid : Measurable (Equiv.prodProdProdComm ℝ (Fin m → ℝ) ℝ (Fin m → ℝ)) := by
      change Measurable fun q : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ↦
        ((q.1.1, q.2.1), (q.1.2, q.2.2))
      fun_prop
    have hmMidSymm : Measurable (Equiv.prodProdProdComm ℝ (Fin m → ℝ) ℝ (Fin m → ℝ)).symm := by
      change Measurable fun q : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
        ((q.1.1, q.2.1), (q.1.2, q.2.2))
      fun_prop
    let eMid : (ℝ × (Fin m → ℝ)) × (ℝ × (Fin m → ℝ)) ≃ᵐ
        (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) :=
      { toEquiv := Equiv.prodProdProdComm ℝ (Fin m → ℝ) ℝ (Fin m → ℝ)
        measurable_toFun := hmMid
        measurable_invFun := hmMidSymm }
    let e := (e₁.prodCongr e₁).trans eMid
    have hmp₁ : MeasurePreserving e₁ (Measure.pi fun _ : Fin (m + 1) ↦ μW)
        (μW.prod (Measure.pi fun _ : Fin m ↦ μW)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μW) 0
    have hmp₂ : MeasurePreserving e₁ (Measure.pi fun _ : Fin (m + 1) ↦ μX)
        (μX.prod (Measure.pi fun _ : Fin m ↦ μX)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μX) 0
    have hmpMid : MeasurePreserving eMid
        ((μW.prod (Measure.pi fun _ : Fin m ↦ μW)).prod (μX.prod (Measure.pi fun _ : Fin m ↦ μX)))
        ((samplePairMeasure d ρ).prod (pairProdMeasure d ρ m)) := by
      refine ⟨hmMid, ?_⟩
      symm
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [Measure.map_apply eMid.measurable (hs.prod ht), Measure.prod_apply
        (eMid.measurable (hs.prod ht))]
      let νW := Measure.pi fun _ : Fin m ↦ μW
      let νX := Measure.pi fun _ : Fin m ↦ μX
      have hslice : (fun a : ℝ × (Fin m → ℝ) ↦
          (μX.prod νX) (Prod.mk a ⁻¹' (eMid ⁻¹' (s ×ˢ t)))) =
          fun a : ℝ × (Fin m → ℝ) ↦ μX (Prod.mk a.1 ⁻¹' s) * νX (Prod.mk a.2 ⁻¹' t) := by
        ext ⟨w0, ws⟩
        have hpre : Prod.mk (w0, ws) ⁻¹' (eMid ⁻¹' (s ×ˢ t)) =
            (Prod.mk w0 ⁻¹' s) ×ˢ (Prod.mk ws ⁻¹' t) := by
          ext ⟨x0, xs⟩; simp [eMid]
        rw [hpre, Measure.prod_prod]
      rw [hslice, lintegral_prod_mul (measurable_measure_prodMk_left hs).aemeasurable
        (measurable_measure_prodMk_left ht).aemeasurable, ← Measure.prod_apply hs,
        ← Measure.prod_apply ht, samplePairMeasure_def]
    have hmp : MeasurePreserving e (pairProdMeasure d ρ (m + 1))
        ((samplePairMeasure d ρ).prod (pairProdMeasure d ρ m)) :=
      (hmp₁.prod hmp₂).trans hmpMid
    let Sm : Set ((Fin m → ℝ) × (Fin m → ℝ)) := {p' | ∀ j : Fin m, (p'.1 j, p'.2 j) ∈ E}
    have hSm_meas : MeasurableSet Sm := by
      have heq : Sm = ⋂ j : Fin m,
          (fun p' : (Fin m → ℝ) × (Fin m → ℝ) ↦ (p'.1 j, p'.2 j)) ⁻¹' E := by
        ext p'; simp [Sm]
      rw [heq]; exact MeasurableSet.iInter fun j ↦ hE.preimage (by fun_prop)
    have hpre_all : {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
        ∀ i : Fin (m + 1), (p.1 i, p.2 i) ∈ E} = e ⁻¹' (E ×ˢ Sm) := by
      ext ⟨ws, xs⟩
      change (∀ i : Fin (m + 1), (ws i, xs i) ∈ E) ↔
        (ws 0, xs 0) ∈ E ∧ (Fin.tail ws, Fin.tail xs) ∈ Sm
      simp only [Sm, mem_ofPred_eq]
      exact Fin.forall_fin_succ
    rw [hpre_all, measureReal_def, hmp.measure_preimage_emb e.measurableEmbedding,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih, pow_succ']

/-! ### Proposition 2: High-dimensional product utility approximation -/

private lemma integral_simplifiedMenuMax_ge_base {d : ℕ} (hd : 4 ≤ d) {ρ_max ρ : ℝ}
    (hρ_max : ρ_max ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Icc 0 ρ_max) {n : ℕ} (hn : 0 < n) :
    ρ ^ 2 - wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2)) ≤
      ∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n := by
  have hρ_ico : ρ ∈ Ico 0 1 := ⟨hρ.1, hρ.2.trans_lt hρ_max.2⟩
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ_ico.1, hρ_ico.2]
  have hcρ : 0 < 1 - ρ_max ^ 2 := by nlinarith [hρ_max.1, hρ_max.2]
  have hcρ_le : 1 - ρ_max ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hd_pos : (0 : ℝ) < (d : ℝ) - 3 := by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  let μP := pairProdMeasure d ρ n
  have := isProbabilityMeasure_pairProdMeasure (by omega : 3 ≤ d) hρ_ico n
  have := isProbabilityMeasure_samplePairMeasure (by omega : 3 ≤ d) hρ_ico
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d)
    (kappaOfRho_nonneg (by omega : 3 ≤ d) hρ_ico)
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  let i₀ : Fin n := ⟨0, hn⟩
  have hint_max : Integrable (simplifiedMenuMax ρ n) μP :=
    Integrable.of_bound (measurable_simplifiedMenuMax ρ n).aestronglyMeasurable 1
      (by filter_upwards [ae_forall_abs_le_one_pairProdMeasure (by omega) hρ_ico n] with p hp
          rw [Real.norm_eq_abs]; exact abs_simplifiedMenuMax_le_one hρ_ico hp.1 hp.2)
  have hmV : Measurable (fun q : ℝ × ℝ ↦ simplifiedUtil ρ q.1 q.2) := by
    simp only [simplifiedUtil_apply]; fun_prop
  have hint_V : Integrable (fun q : ℝ × ℝ ↦ simplifiedUtil ρ q.1 q.2) (samplePairMeasure d ρ) := by
    rw [samplePairMeasure_def]
    refine Integrable.of_bound hmV.aestronglyMeasurable 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
        (ae_mem_Ioo_fidelity' d (kappaOfRho d ρ)),
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (ae_mem_Ioo_fidelity' (d - 1) 0)] with q hq1 hq2
    rw [Real.norm_eq_abs]
    exact le_of_lt (simplifiedUtil_abs_lt_one hρ_ico hq1 hq2)
  have hmp0 := measurePreserving_pairCoord (by omega : 3 ≤ d) hρ_ico i₀
  have hle_int : ∫ q, simplifiedUtil ρ q.1 q.2 ∂samplePairMeasure d ρ ≤
      ∫ p, simplifiedMenuMax ρ n p ∂μP := by
    rw [← hmp0.map_eq, integral_map (by fun_prop) hmV.aestronglyMeasurable]
    refine integral_mono (hmp0.integrable_comp_of_integrable hint_V) hint_max fun p ↦ ?_
    rw [simplifiedMenuMax_of_pos hn]
    exact Finset.le_sup' (fun i : Fin n ↦ simplifiedUtil ρ (p.1 i) (p.2 i)) (Finset.mem_univ i₀)
  have hpair_eq : ∫ q, simplifiedUtil ρ q.1 q.2 ∂samplePairMeasure d ρ =
      ρ * ∫ w, w ∂fidelityMeasure d (kappaOfRho d ρ) := by
    rw [samplePairMeasure_def] at hint_V ⊢
    rw [integral_prod _ hint_V]
    simp only [simplifiedUtil_apply]
    have hinner : ∀ w : ℝ,
        ∫ x, (ρ * w + √(1 - ρ ^ 2) * √(1 - w ^ 2) * x) ∂fidelityMeasure (d - 1) 0 = ρ * w := by
      intro w
      have hint_x : Integrable (fun x : ℝ ↦ x) (fidelityMeasure (d - 1) 0) := by
        refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
        filter_upwards [ae_mem_Ioo_fidelity' (d - 1) 0] with x hx
        rw [Real.norm_eq_abs]; exact le_of_lt (abs_lt.mpr hx)
      rw [integral_add (integrable_const _) (hint_x.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_fidelity_zero_eq_zero (by omega : 2 ≤ d - 1),
        mul_zero, add_zero]
    simp_rw [hinner]
    rw [integral_const_mul]
  have hint_w : Integrable (fun w : ℝ ↦ w) (fidelityMeasure d (kappaOfRho d ρ)) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Ioo_fidelity' d (kappaOfRho d ρ)] with w hw
    rw [Real.norm_eq_abs]; exact le_of_lt (abs_lt.mpr hw)
  have hw_dev : |∫ w, w ∂fidelityMeasure d (kappaOfRho d ρ) - ρ| ≤
      wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2)) := by
    have hsub : ∫ w, w ∂fidelityMeasure d (kappaOfRho d ρ) - ρ =
        ∫ w, (w - ρ) ∂fidelityMeasure d (kappaOfRho d ρ) := by
      rw [integral_sub hint_w (integrable_const ρ), integral_const, probReal_univ, one_smul]
    rw [hsub]
    refine (abs_integral_le_integral_abs.trans (fidelity_abs_sub_rho_le hd hρ_ico)).trans ?_
    exact div_le_div_of_nonneg_left wDevConst_pos.le (by positivity)
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcρ_le hd_pos.le))
  have hmul_ge : ρ ^ 2 - wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2)) ≤
      ρ * ∫ w, w ∂fidelityMeasure d (kappaOfRho d ρ) := by
    have h1 : ρ - wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2)) ≤
        ∫ w, w ∂fidelityMeasure d (kappaOfRho d ρ) := by linarith [(abs_le.mp hw_dev).1]
    have h2 : ρ * (ρ - wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2))) ≤
        ρ * ∫ w, w ∂fidelityMeasure d (kappaOfRho d ρ) :=
      mul_le_mul_of_nonneg_left h1 hρ.1
    have h3 : ρ * (wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2))) ≤
        wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2)) :=
      mul_le_of_le_one_left (by have := wDevConst_pos; positivity) hρ_ico.2.le
    linarith [show ρ * (ρ - wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2))) =
      ρ ^ 2 - ρ * (wDevConst / √(((d : ℝ) - 3) * (1 - ρ_max ^ 2))) by ring]
  linarith

private lemma integral_simplifiedMenuMax_le_asymp {d : ℕ} (hd : 5 ≤ d) {ρ α_max α : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (_hα_max : 0 ≤ α_max) (hα : α ∈ Icc 0 α_max) :
    let dStar : ℝ := (d : ℝ) - 3
    let n : ℕ := Nat.floor (Real.exp ((d : ℝ) * α))
    ∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n ≤
      asympUtility ρ α + Real.sqrt (4 * Real.log dStar / dStar) +
        2 * tailUpperConst * Real.exp (3 * α_max) / dStar := by
  intro dStar n
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdStar_ge2 : 2 ≤ dStar := by dsimp only [dStar]; linarith
  have hdStar_pos : 0 < dStar := by linarith
  have hlog_pos : 0 < Real.log dStar := Real.log_pos (by linarith)
  have h1_le_exp : 1 ≤ Real.exp ((d : ℝ) * α) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg d) hα.1)
  have hn : 0 < n := Nat.floor_pos.mpr h1_le_exp
  let α_hi : ℝ := α + 2 * Real.log dStar / dStar
  have hα_hi_pos : 0 < α_hi := by
    have : 0 < 2 * Real.log dStar / dStar := div_pos (mul_pos zero_lt_two hlog_pos) hdStar_pos
    dsimp only [α_hi]; linarith [hα.1]
  let t_hi : ℝ := asympUtility ρ α_hi
  have ht_hi_ico : t_hi ∈ Ico (ρ ^ 2) 1 := asympUtility_mem_Ico hρ hα_hi_pos.le
  have ht_hi_ge_m1 : -1 ≤ t_hi := by linarith [sq_nonneg ρ, ht_hi_ico.1]
  let μP := pairProdMeasure d ρ n
  have := isProbabilityMeasure_pairProdMeasure (by omega : 3 ≤ d) hρ n
  have hae_bd : ∀ᵐ p ∂μP, |simplifiedMenuMax ρ n p| ≤ 1 := by
    filter_upwards [ae_forall_abs_le_one_pairProdMeasure (by omega) hρ n] with p hp
    exact abs_simplifiedMenuMax_le_one hρ hp.1 hp.2
  have htrunc := integral_le_add_two_mul_measureReal_ge (measurable_simplifiedMenuMax ρ n)
    hae_bd ht_hi_ge_m1
  let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | t_hi ≤ simplifiedUtil ρ q.1 q.2}
  have hmV : Measurable (fun q : ℝ × ℝ ↦ simplifiedUtil ρ q.1 q.2) := by
    simp only [simplifiedUtil_apply]; fun_prop
  have hE_meas : MeasurableSet E := measurableSet_Ici.preimage hmV
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hset_eq : {p : (Fin n → ℝ) × (Fin n → ℝ) | t_hi ≤ simplifiedMenuMax ρ n p} =
      {p | ∃ i : Fin n, (p.1 i, p.2 i) ∈ E} := by
    ext p; simp only [mem_ofPred_eq, simplifiedMenuMax_of_pos hn, E]
    exact (Finset.le_sup'_iff hne_univ).trans (by simp)
  have hunion := pairProdMeasure_real_exists_le (by omega : 3 ≤ d) hρ n hE_meas
  rw [← hset_eq, ← tailProbG_eq_measureReal_ge d ρ t_hi] at hunion
  have hG_le := tailProbG_le (by omega : 4 ≤ d) hρ t_hi
  rw [minRate_asympUtility hρ hα_hi_pos.le] at hG_le
  have hn_le : (n : ℝ) ≤ Real.exp ((d : ℝ) * α) := Nat.floor_le (Real.exp_pos _).le
  have hexp_prod : Real.exp ((d : ℝ) * α) * Real.exp (-(dStar * α_hi)) =
      Real.exp (3 * α) / dStar ^ 2 := by
    rw [← Real.exp_add]
    have hd_eq : (d : ℝ) = dStar + 3 := by dsimp only [dStar]; ring
    have harg : (d : ℝ) * α + -(dStar * α_hi) = 3 * α - 2 * Real.log dStar := by
      rw [hd_eq]; dsimp only [α_hi]; field_simp [hdStar_pos.ne']; ring
    rw [harg, Real.exp_sub, show 2 * Real.log dStar = Real.log (dStar ^ 2) by
      rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos hdStar_pos)]
  have htail_bound : (n : ℝ) * tailProbG d ρ t_hi ≤
      tailUpperConst * Real.exp (3 * α_max) / dStar := by
    calc (n : ℝ) * tailProbG d ρ t_hi
        ≤ Real.exp ((d : ℝ) * α) * (tailUpperConst * dStar * Real.exp (-(dStar * α_hi))) :=
          mul_le_mul hn_le hG_le (by rw [tailProbG_def]; exact measureReal_nonneg)
            (Real.exp_pos _).le
      _ = tailUpperConst * dStar * (Real.exp ((d : ℝ) * α) * Real.exp (-(dStar * α_hi))) := by
          ring
      _ = tailUpperConst * Real.exp (3 * α) / dStar := by
          rw [hexp_prod]; field_simp [hdStar_pos.ne']
      _ ≤ tailUpperConst * Real.exp (3 * α_max) / dStar := by
          have := tailUpperConst_pos
          have := hα.2
          gcongr
  have hholder := (asympUtility_holder (α := α) (β := α_hi) hρ hα.1
    (by dsimp only [α_hi]; linarith [div_pos (mul_pos zero_lt_two hlog_pos) hdStar_pos])).2
  have hdiff : 2 * (α_hi - α) = 4 * Real.log dStar / dStar := by ring
  rw [hdiff] at hholder
  have h2tail : 2 * μP.real {ω | t_hi ≤ simplifiedMenuMax ρ n ω} ≤
      2 * tailUpperConst * Real.exp (3 * α_max) / dStar := by
    calc 2 * μP.real {ω | t_hi ≤ simplifiedMenuMax ρ n ω}
        ≤ 2 * ((n : ℝ) * tailProbG d ρ t_hi) :=
          mul_le_mul_of_nonneg_left hunion zero_le_two
      _ ≤ 2 * (tailUpperConst * Real.exp (3 * α_max) / dStar) := by linarith [htail_bound]
      _ = 2 * tailUpperConst * Real.exp (3 * α_max) / dStar := by ring
  have htrunc' : ∫ p, simplifiedMenuMax ρ n p ∂μP ≤
      asympUtility ρ α_hi + 2 * μP.real {ω | t_hi ≤ simplifiedMenuMax ρ n ω} := htrunc
  change ∫ p, simplifiedMenuMax ρ n p ∂μP ≤
    asympUtility ρ α + Real.sqrt (4 * Real.log dStar / dStar) +
      2 * tailUpperConst * Real.exp (3 * α_max) / dStar
  linarith

private lemma integral_simplifiedMenuMax_ge_asymp {d : ℕ} (hd : 5 ≤ d) {ρ_max α_max ρ α K₂ : ℝ}
    (hρ_max : ρ_max ∈ Ico (0 : ℝ) 1) (hK₂_pos : 0 < K₂)
    (hK₂ : ∀ (d' : ℕ), 5 ≤ d' → ∀ ρ' ∈ Icc 0 ρ_max, ∀ t ≤
      Real.sqrt (1 - (1 - ρ_max ^ 2) * Real.exp (-2 * α_max)),
      K₂ / √((d' : ℝ) - 3) * Real.exp (-(((d' : ℝ) - 3) * minRate ρ' t)) ≤ tailProbG d' ρ' t)
    (hρ : ρ ∈ Icc 0 ρ_max) (hα : α ∈ Icc 0 α_max)
    (hα_gt : 2 * Real.log ((d : ℝ) - 3) / ((d : ℝ) - 3) < α) :
    let dStar : ℝ := (d : ℝ) - 3
    let n : ℕ := Nat.floor (Real.exp ((d : ℝ) * α))
    asympUtility ρ α - Real.sqrt (2 * Real.log dStar / dStar) - 4 / (K₂ * √dStar) ≤
      ∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n := by
  intro dStar n
  have hρ_ico : ρ ∈ Ico 0 1 := ⟨hρ.1, hρ.2.trans_lt hρ_max.2⟩
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdStar_ge2 : 2 ≤ dStar := by dsimp only [dStar]; linarith
  have hdStar_pos : 0 < dStar := by linarith
  have hlog_pos : 0 < Real.log dStar := Real.log_pos (by linarith)
  have h1_le_exp : 1 ≤ Real.exp ((d : ℝ) * α) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg d) hα.1)
  have hn : 0 < n := Nat.floor_pos.mpr h1_le_exp
  let α_lo : ℝ := α - Real.log dStar / dStar
  have hα_lo_pos : 0 < α_lo := by
    have h1 : 0 < Real.log dStar / dStar := div_pos hlog_pos hdStar_pos
    have h2 : 2 * (Real.log dStar / dStar) < α := by
      linarith [hα_gt, show 2 * Real.log dStar / dStar = 2 * (Real.log dStar / dStar) by ring]
    dsimp only [α_lo]; linarith
  let t_lo : ℝ := asympUtility ρ α_lo
  have ht_lo_ico : t_lo ∈ Ico (ρ ^ 2) 1 := asympUtility_mem_Ico hρ_ico hα_lo_pos.le
  have ht_lo_le_tmax : t_lo ≤ Real.sqrt (1 - (1 - ρ_max ^ 2) * Real.exp (-2 * α_max)) := by
    refine (asympUtility_le_tilted_bound hρ_ico hα_lo_pos.le).trans (Real.sqrt_le_sqrt ?_)
    have hcρ_le : 1 - ρ_max ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hexp_le : Real.exp (-2 * α_max) ≤ Real.exp (-2 * α_lo) :=
      Real.exp_le_exp.mpr (by dsimp only [α_lo]; linarith [hα.2, div_pos hlog_pos hdStar_pos])
    nlinarith [show 0 < 1 - ρ_max ^ 2 by nlinarith [hρ_max.1, hρ_max.2], Real.exp_pos (-2 * α_max)]
  have hG_ge := hK₂ d hd ρ hρ t_lo ht_lo_le_tmax
  rw [minRate_asympUtility hρ_ico hα_lo_pos.le] at hG_ge
  have hexp_lo : Real.exp (-(dStar * α_lo)) = Real.exp (-(dStar * α)) * dStar := by
    have harg : -(dStar * α_lo) = -(dStar * α) + Real.log dStar := by
      dsimp only [α_lo]; field_simp [hdStar_pos.ne']; ring
    rw [harg, Real.exp_add, Real.exp_log hdStar_pos]
  have hG_ge' : K₂ * √dStar * Real.exp (-(dStar * α)) ≤ tailProbG d ρ t_lo := by
    refine le_trans ?_ hG_ge
    change K₂ * √dStar * Real.exp (-(dStar * α)) ≤ K₂ / √dStar * Real.exp (-(dStar * α_lo))
    rw [hexp_lo]
    have hsq2 : √dStar * √dStar = dStar := Real.mul_self_sqrt hdStar_pos.le
    field_simp [(sqrt_pos.mpr hdStar_pos).ne']
    nlinarith [hK₂_pos, Real.exp_pos (-(dStar * α))]
  have hn_ge : Real.exp ((d : ℝ) * α) / 2 ≤ (n : ℝ) := half_le_natFloor h1_le_exp
  have hnG_ge : (K₂ / 2) * √dStar ≤ (n : ℝ) * tailProbG d ρ t_lo := by
    have hexp_3α : Real.exp ((d : ℝ) * α) * Real.exp (-(dStar * α)) = Real.exp (3 * α) := by
      rw [← Real.exp_add]; congr 1; dsimp only [dStar]; ring
    have h1_le_3α : 1 ≤ Real.exp (3 * α) := Real.one_le_exp (by linarith [hα.1])
    calc (K₂ / 2) * √dStar
        ≤ (K₂ / 2) * √dStar * Real.exp (3 * α) := le_mul_of_one_le_right (by positivity) h1_le_3α
      _ = (Real.exp ((d : ℝ) * α) / 2) * (K₂ * √dStar * Real.exp (-(dStar * α))) := by
          rw [← hexp_3α]; ring
      _ ≤ (n : ℝ) * tailProbG d ρ t_lo :=
          mul_le_mul hn_ge hG_ge' (by positivity) (Nat.cast_nonneg n)
  let μP := pairProdMeasure d ρ n
  have := isProbabilityMeasure_pairProdMeasure (by omega : 3 ≤ d) hρ_ico n
  have := isProbabilityMeasure_samplePairMeasure (by omega : 3 ≤ d) hρ_ico
  have hae_bd : ∀ᵐ p ∂μP, |simplifiedMenuMax ρ n p| ≤ 1 := by
    filter_upwards [ae_forall_abs_le_one_pairProdMeasure (by omega) hρ_ico n] with p hp
    exact abs_simplifiedMenuMax_le_one hρ_ico hp.1 hp.2
  have htrunc := sub_two_mul_measureReal_lt_le_integral (measurable_simplifiedMenuMax ρ n)
    hae_bd ht_lo_ico.2.le
  let Elt : Set (ℝ × ℝ) := {q : ℝ × ℝ | simplifiedUtil ρ q.1 q.2 < t_lo}
  have hmV : Measurable (fun q : ℝ × ℝ ↦ simplifiedUtil ρ q.1 q.2) := by
    simp only [simplifiedUtil_apply]; fun_prop
  have hElt_meas : MeasurableSet Elt := measurableSet_Iio.preimage hmV
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hset_eq : {p : (Fin n → ℝ) × (Fin n → ℝ) | simplifiedMenuMax ρ n p < t_lo} =
      {p | ∀ i : Fin n, (p.1 i, p.2 i) ∈ Elt} := by
    ext p; simp only [mem_ofPred_eq, simplifiedMenuMax_of_pos hn, Elt]
    exact (Finset.sup'_lt_iff hne_univ).trans (by simp)
  have hprod_prob := pairProdMeasure_real_forall_eq (by omega : 3 ≤ d) hρ_ico n hElt_meas
  rw [← hset_eq] at hprod_prob
  have hcomp_prob : (samplePairMeasure d ρ).real Elt = 1 - tailProbG d ρ t_lo := by
    rw [tailProbG_eq_measureReal_ge]
    have hcompl : Eltᶜ = {q : ℝ × ℝ | t_lo ≤ simplifiedUtil ρ q.1 q.2} :=
      Set.ext fun ⟨w, x⟩ ↦ by simp [Elt]
    have hsum := measureReal_compl (μ := samplePairMeasure d ρ) hElt_meas
    rw [probReal_univ] at hsum
    change (samplePairMeasure d ρ).real Eltᶜ = 1 - (samplePairMeasure d ρ).real Elt at hsum
    rw [hcompl] at hsum
    linarith
  have h1_sub_nn : 0 ≤ 1 - tailProbG d ρ t_lo := by
    rw [← hcomp_prob]; exact measureReal_nonneg
  have h1e : 1 - tailProbG d ρ t_lo ≤ Real.exp (-tailProbG d ρ t_lo) := by
    linarith [Real.add_one_le_exp (-tailProbG d ρ t_lo)]
  have hfail_le : μP.real {p | simplifiedMenuMax ρ n p < t_lo} ≤ 2 / (K₂ * √dStar) := by
    rw [hprod_prob, hcomp_prob]
    calc (1 - tailProbG d ρ t_lo) ^ n
        ≤ (Real.exp (-tailProbG d ρ t_lo)) ^ n := pow_le_pow_left₀ h1_sub_nn h1e n
      _ = Real.exp (-((n : ℝ) * tailProbG d ρ t_lo)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-((K₂ / 2) * √dStar)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / ((K₂ / 2) * √dStar) := exp_neg_le_inv (by positivity)
      _ = 2 / (K₂ * √dStar) := by ring
  have hholder := (asympUtility_holder (α := α_lo) (β := α) hρ_ico hα_lo_pos.le
    (by dsimp only [α_lo]; linarith [div_pos hlog_pos hdStar_pos])).2
  have hdiff : 2 * (α - α_lo) = 2 * Real.log dStar / dStar := by dsimp only [α_lo]; ring
  rw [hdiff] at hholder
  have h2fail : 2 * μP.real {ω | simplifiedMenuMax ρ n ω < t_lo} ≤ 4 / (K₂ * √dStar) := by
    calc 2 * μP.real {ω | simplifiedMenuMax ρ n ω < t_lo}
        ≤ 2 * (2 / (K₂ * √dStar)) := mul_le_mul_of_nonneg_left hfail_le zero_le_two
      _ = 4 / (K₂ * √dStar) := by ring
  change asympUtility ρ α - Real.sqrt (2 * Real.log dStar / dStar) - 4 / (K₂ * √dStar) ≤
    ∫ p, simplifiedMenuMax ρ n p ∂μP
  change asympUtility ρ α - t_lo ≤ Real.sqrt (2 * Real.log dStar / dStar) at hholder
  linarith

/-- Uniform compact-box product utility approximation: for any $\rho_{\max} \in [0, 1)$ and
$\alpha_{\max} \ge 0$, there exist $d_0 \ge 5$ and $K > 0$ such that for all $d \ge d_0$,
$\rho \in [0, \rho_{\max}]$, and $\alpha \in [0, \alpha_{\max}]$,
$|\mathbb{E}[U(n, \kappa)] - f(\rho, \alpha)| \le K \sqrt{(\log d)/d}$ where
$\kappa = \frac{\rho}{1 - \rho^2}(d - 3)$ and $n = \lfloor e^{d \alpha} \rfloor$. -/
theorem exists_expectedMenuUtility_approx_uniform {ρ_max α_max : ℝ}
    (hρ_max : ρ_max ∈ Ico (0 : ℝ) 1) (hα_max : 0 ≤ α_max) :
    ∃ d₀ ≥ 5, ∃ K > 0, ∀ (d : ℕ), d₀ ≤ d → ∀ ρ ∈ Icc 0 ρ_max, ∀ α ∈ Icc 0 α_max,
      let κ := kappaOfRho d ρ
      let n := Nat.floor (Real.exp ((d : ℝ) * α))
      |expectedMenuUtility d κ n - asympUtility ρ α| ≤
        K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  let cρ : ℝ := 1 - ρ_max ^ 2
  have hcρ : 0 < cρ := by dsimp only [cρ]; nlinarith [hρ_max.1, hρ_max.2]
  let t_max : ℝ := Real.sqrt (1 - cρ * Real.exp (-2 * α_max))
  have ht_max : t_max ∈ Ico 0 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by
      have : cρ ≤ 1 := by dsimp only [cρ]; nlinarith [sq_nonneg ρ_max]
      have : Real.exp (-2 * α_max) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_pos (-2 * α_max)]) (by
      have : 0 < cρ * Real.exp (-2 * α_max) := mul_pos hcρ (Real.exp_pos _)
      linarith)
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := exists_tailProbG_lower_bound_uniform hρ_max ht_max
  let C_mode : ℝ := 3 * wDevConst / cρ
  let C_mean : ℝ := wDevConst / √cρ
  let C_up : ℝ := 2 * tailUpperConst * Real.exp (3 * α_max)
  let C_lo : ℝ := 8 / K₂
  let K : ℝ := Real.sqrt (5 / 2) * (C_mode + C_mean + 2 + C_up + C_lo)
  refine ⟨5, le_rfl, K, by
    have := wDevConst_pos; have := tailUpperConst_pos
    dsimp only [K, C_mode, C_mean, C_up, C_lo]; positivity, ?_⟩
  intro d hd ρ hρ α hα κ n
  have hρ_ico : ρ ∈ Ico 0 1 := ⟨hρ.1, hρ.2.trans_lt hρ_max.2⟩
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let dStar : ℝ := (d : ℝ) - 3
  have hdStar_ge2 : 2 ≤ dStar := by dsimp only [dStar]; linarith
  have hdStar_pos : 0 < dStar := by linarith
  have hdStar_ge_frac : (2 / 5 : ℝ) * (d : ℝ) ≤ dStar := by dsimp only [dStar]; linarith
  have hlogd_ge1 : 1 ≤ Real.log (d : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  let S : ℝ := Real.sqrt (Real.log (d : ℝ) / (d : ℝ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hinv_sqrt_dStar : 1 / √dStar ≤ Real.sqrt (5 / 2) * S := by
    have h1 : 1 / dStar ≤ (5 / 2 : ℝ) * (Real.log (d : ℝ) / (d : ℝ)) := by
      calc 1 / dStar ≤ 1 / ((2 / 5 : ℝ) * (d : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hdStar_ge_frac
        _ = (5 / 2 : ℝ) * (1 / (d : ℝ)) := by ring
        _ ≤ (5 / 2 : ℝ) * (Real.log (d : ℝ) / (d : ℝ)) := by gcongr
    calc 1 / √dStar = Real.sqrt (1 / dStar) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ Real.sqrt ((5 / 2 : ℝ) * (Real.log (d : ℝ) / (d : ℝ))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (5 / 2) * S := Real.sqrt_mul (by positivity) _
  have hinv_dStar : 1 / dStar ≤ Real.sqrt (5 / 2) * S := by
    have h1 : 1 ≤ √dStar := Real.one_le_sqrt.mpr (by linarith)
    have h2 : 1 / dStar ≤ 1 / √dStar :=
      div_le_div_of_nonneg_left zero_le_one (sqrt_pos.mpr hdStar_pos)
        (by nlinarith [Real.sq_sqrt hdStar_pos.le])
    exact h2.trans hinv_sqrt_dStar
  have hsqrt_log_dStar : Real.sqrt (Real.log dStar / dStar) ≤ Real.sqrt (5 / 2) * S := by
    have hlog_le : Real.log dStar ≤ Real.log (d : ℝ) :=
      Real.log_le_log hdStar_pos (by dsimp only [dStar]; linarith)
    have h1 : Real.log dStar / dStar ≤ (5 / 2 : ℝ) * (Real.log (d : ℝ) / (d : ℝ)) := by
      calc Real.log dStar / dStar
          ≤ Real.log (d : ℝ) / ((2 / 5 : ℝ) * (d : ℝ)) :=
            div_le_div₀ (by linarith) hlog_le (by positivity) hdStar_ge_frac
        _ = (5 / 2 : ℝ) * (Real.log (d : ℝ) / (d : ℝ)) := by ring
    calc Real.sqrt (Real.log dStar / dStar)
        ≤ Real.sqrt ((5 / 2 : ℝ) * (Real.log (d : ℝ) / (d : ℝ))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (5 / 2) * S := Real.sqrt_mul (by positivity) _
  have hmode_err : |expectedMenuUtility d κ n -
      ∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n| ≤ C_mode / √dStar := by
    refine (expectedMenuUtility_sub_simplified_max_le (by omega : 4 ≤ d) hρ_ico n).trans ?_
    have hcρ_le : cρ ≤ 1 - ρ ^ 2 := by dsimp only [cρ]; nlinarith [hρ.1, hρ.2]
    calc 3 * wDevConst / (√dStar * (1 - ρ ^ 2))
        ≤ 3 * wDevConst / (√dStar * cρ) :=
          div_le_div_of_nonneg_left (by have := wDevConst_pos; positivity)
            (mul_pos (sqrt_pos.mpr hdStar_pos) hcρ)
            (mul_le_mul_of_nonneg_left hcρ_le (sqrt_nonneg _))
      _ = C_mode / √dStar := by dsimp only [C_mode]; rw [div_div, mul_comm cρ]
  have hup_err : ∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n - asympUtility ρ α ≤
      2 * Real.sqrt (Real.log dStar / dStar) + C_up / dStar := by
    have h := integral_simplifiedMenuMax_le_asymp hd hρ_ico hα_max hα
    change ∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n ≤
      asympUtility ρ α + Real.sqrt (4 * Real.log dStar / dStar) + C_up / dStar at h
    have h4 : Real.sqrt (4 * Real.log dStar / dStar) = 2 * Real.sqrt (Real.log dStar / dStar) := by
      rw [show 4 * Real.log dStar / dStar = 2 ^ 2 * (Real.log dStar / dStar) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    linarith
  have hlo_err : asympUtility ρ α - ∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n ≤
      C_mean / √dStar + 2 * Real.sqrt (Real.log dStar / dStar) + C_lo / √dStar := by
    rcases le_or_gt α (2 * Real.log dStar / dStar) with hα_sm | hα_lg
    · have hn_pos : 0 < n :=
      Nat.floor_pos.mpr (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg d) hα.1))
      have hbase := integral_simplifiedMenuMax_ge_base (by omega : 4 ≤ d) hρ_max hρ hn_pos
      rw [Real.sqrt_mul hdStar_pos.le] at hbase
      have hholder := (asympUtility_holder hρ_ico le_rfl hα.1).2
      rw [asympUtility_zero_right hρ_ico, sub_zero] at hholder
      have h2α : Real.sqrt (2 * α) ≤ 2 * Real.sqrt (Real.log dStar / dStar) := by
        calc Real.sqrt (2 * α) ≤ Real.sqrt (4 * Real.log dStar / dStar) :=
              Real.sqrt_le_sqrt (by
                linarith [show 4 * Real.log dStar / dStar =
                  2 * (2 * Real.log dStar / dStar) by ring])
          _ = 2 * Real.sqrt (Real.log dStar / dStar) := by
              rw [show 4 * Real.log dStar / dStar = 2 ^ 2 * (Real.log dStar / dStar) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      have hcm : wDevConst / (√dStar * √cρ) = C_mean / √dStar := by dsimp only [C_mean]; ring
      have hnn : 0 ≤ C_lo / √dStar := by dsimp only [C_lo]; positivity
      linarith
    · have hge := integral_simplifiedMenuMax_ge_asymp hd hρ_max hK₂_pos hK₂ hρ hα hα_lg
      change asympUtility ρ α - Real.sqrt (2 * Real.log dStar / dStar) - 4 / (K₂ * √dStar) ≤
        ∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n at hge
      have hlog_nn : 0 ≤ Real.log dStar := Real.log_nonneg (by linarith)
      have h2 : Real.sqrt (2 * Real.log dStar / dStar) ≤
        2 * Real.sqrt (Real.log dStar / dStar) := by
        calc Real.sqrt (2 * Real.log dStar / dStar)
            ≤ Real.sqrt (4 * Real.log dStar / dStar) :=
              Real.sqrt_le_sqrt (by
                have := div_nonneg hlog_nn hdStar_pos.le
                linarith [show 4 * Real.log dStar / dStar = 4 * (Real.log dStar / dStar) by ring,
                  show 2 * Real.log dStar / dStar = 2 * (Real.log dStar / dStar) by ring])
          _ = 2 * Real.sqrt (Real.log dStar / dStar) := by
              rw [show 4 * Real.log dStar / dStar = 2 ^ 2 * (Real.log dStar / dStar) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      have hcl : 4 / (K₂ * √dStar) ≤ C_lo / √dStar := by
        dsimp only [C_lo]; rw [div_mul_eq_div_div]; gcongr; norm_num
      have hcm_nn : 0 ≤ C_mean := by have := wDevConst_pos; dsimp only [C_mean]; positivity
      have hnn : 0 ≤ C_mean / √dStar := div_nonneg hcm_nn (sqrt_nonneg _)
      linarith
  have hmax_err : |∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n - asympUtility ρ α| ≤
      C_mean / √dStar + 2 * Real.sqrt (Real.log dStar / dStar) + C_up / dStar + C_lo / √dStar := by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hcm_nn : 0 ≤ C_mean := by have := wDevConst_pos; dsimp only [C_mean]; positivity
      have hcl_nn : 0 ≤ C_lo := by dsimp only [C_lo]; positivity
      have : 0 ≤ C_mean / √dStar := div_nonneg hcm_nn (sqrt_nonneg _)
      have : 0 ≤ C_lo / √dStar := div_nonneg hcl_nn (sqrt_nonneg _)
      linarith
    · have : 0 ≤ C_up / dStar := by
        have := tailUpperConst_pos; dsimp only [C_up]; positivity
      linarith
  have htot : |expectedMenuUtility d κ n - asympUtility ρ α| ≤
      (C_mode + C_mean + C_lo) * (1 / √dStar) +
        2 * Real.sqrt (Real.log dStar / dStar) + C_up * (1 / dStar) := by
    have htri := abs_sub_le (expectedMenuUtility d κ n)
      (∫ p, simplifiedMenuMax ρ n p ∂pairProdMeasure d ρ n) (asympUtility ρ α)
    linarith [show C_mode / √dStar + (C_mean / √dStar + 2 * Real.sqrt (Real.log dStar / dStar) +
      C_up / dStar + C_lo / √dStar) = (C_mode + C_mean + C_lo) * (1 / √dStar) +
      2 * Real.sqrt (Real.log dStar / dStar) + C_up * (1 / dStar) by ring]
  refine htot.trans ?_
  have hcm_nn : 0 ≤ C_mode + C_mean + C_lo := by
    dsimp only [C_mode, C_mean, C_lo]; have := wDevConst_pos; positivity
  have hcup_nn : 0 ≤ C_up := by dsimp only [C_up]; have := tailUpperConst_pos; positivity
  calc (C_mode + C_mean + C_lo) * (1 / √dStar) +
        2 * Real.sqrt (Real.log dStar / dStar) + C_up * (1 / dStar)
      ≤ (C_mode + C_mean + C_lo) * (Real.sqrt (5 / 2) * S) +
          2 * (Real.sqrt (5 / 2) * S) + C_up * (Real.sqrt (5 / 2) * S) := by gcongr
    _ = K * S := by dsimp only [K]; ring

/-- Pointwise high-dimensional product utility approximation (Proposition 2,
`prop: utility_approx`): for any $\rho \in [0, 1)$ and $\alpha \ge 0$, there exist $d_0 \ge 5$ and
$K > 0$ such that for all $d \ge d_0$,
$|\mathbb{E}[U(n, \kappa)] - f(\rho, \alpha)| \le K \sqrt{(\log d)/d}$ where
$\kappa = \frac{\rho}{1 - \rho^2}(d - 3)$ and $n = \lfloor e^{d \alpha} \rfloor$. -/
theorem exists_expectedMenuUtility_approx {ρ α : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (hα : 0 ≤ α) :
    ∃ d₀ ≥ 5, ∃ K > 0, ∀ (d : ℕ), d₀ ≤ d →
      let κ := kappaOfRho d ρ
      let n := Nat.floor (Real.exp ((d : ℝ) * α))
      |expectedMenuUtility d κ n - asympUtility ρ α| ≤
        K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  obtain ⟨d₀, hd₀, K, hK, hmain⟩ := exists_expectedMenuUtility_approx_uniform hρ hα
  exact ⟨d₀, hd₀, K, hK, fun d hd ↦ hmain d hd ρ ⟨hρ.1, le_rfl⟩ α ⟨hα, le_rfl⟩⟩

/-- Full Proposition 2 (`prop: utility_approx`) for all dimensions `d ≥ 4`:
for any $\rho \in [0, 1)$ and $\alpha \ge 0$, there exists $K > 0$ such that for all $d \ge 4$,
$|\mathbb{E}[U(n, \kappa)] - f(\rho, \alpha)| \le K \sqrt{(\log d)/d}$ where
$\kappa = \frac{\rho}{1 - \rho^2}(d - 3)$ and $n = \lfloor e^{d \alpha} \rfloor$. -/
theorem proposition_utility_approx {ρ α : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) (hα : 0 ≤ α) :
    ∃ K > 0, ∀ (d : ℕ), 4 ≤ d →
      let κ := kappaOfRho d ρ
      let n := Nat.floor (Real.exp ((d : ℝ) * α))
      |expectedMenuUtility d κ n - asympUtility ρ α| ≤
        K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
  obtain ⟨d₀, hd₀, K₀, hK₀, hmain⟩ := exists_expectedMenuUtility_approx hρ hα
  let s₀ : ℝ := Real.sqrt (Real.log 4 / (d₀ : ℝ))
  have hs₀ : 0 < s₀ := by
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    exact Real.sqrt_pos.mpr (div_pos hlog4 hd₀_pos)
  let K : ℝ := max K₀ (2 / s₀)
  refine ⟨K, lt_of_lt_of_le hK₀ (le_max_left _ _), ?_⟩
  intro d hd κ n
  rcases le_or_gt d₀ d with hd_ge | hd_lt
  · exact (hmain d hd_ge).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · have hκ : 0 ≤ κ := kappaOfRho_nonneg (by omega) hρ
    have := isProbabilityMeasure_interactionMeasure (by omega : 1 ≤ d) hκ n
    have hm_meas : Measurable (fun ω : FeatureSphere d × FeatureSphere d ×
        (Fin n → FeatureSphere d) ↦ menuMaxUtility ω.1 ω.2.2) :=
      measurable_menuMaxUtility_of_measurable measurable_fst (measurable_snd.comp measurable_snd)
    have hm_int : Integrable (fun ω : FeatureSphere d × FeatureSphere d ×
        (Fin n → FeatureSphere d) ↦ |menuMaxUtility ω.1 ω.2.2|) (interactionMeasure d κ n) :=
      Integrable.of_bound (continuous_abs.measurable.comp hm_meas).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_menuMaxUtility_le_one ω.1 ω.2.2)
    have hE_le : |expectedMenuUtility d κ n| ≤ 1 := by
      rw [expectedMenuUtility_def]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono hm_int (integrable_const 1)
          fun ω ↦ abs_menuMaxUtility_le_one ω.1 ω.2.2).trans_eq (by simp))
    have hf_ico := asympUtility_mem_Ico hρ hα
    have hf_le : |asympUtility ρ α| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg ρ, hf_ico.1], hf_ico.2.le⟩
    have hdiff_le : |expectedMenuUtility d κ n - asympUtility ρ α| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    have hs_ge : s₀ ≤ Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd_le_d0 : (d : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd_lt.le
      have hlog_ge : Real.log 4 ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hd)
      have hlog4_nn : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
      exact div_le_div₀ (hlog4_nn.trans hlog_ge) hlog_ge hd_pos hd_le_d0
    calc |expectedMenuUtility d κ n - asympUtility ρ α|
        ≤ 2 := hdiff_le
      _ = (2 / s₀) * s₀ := by field_simp [hs₀.ne']
      _ ≤ K * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) :=
          mul_le_mul (le_max_right _ _) hs_ge hs₀.le
            (lt_of_lt_of_le hK₀ (le_max_left _ _)).le

/-! ### Asymptotic expectation of orthogonal maxima -/

private lemma fidelityNormConst_zero_bounds {m : ℕ} (hm : 4 ≤ m) :
    let dStar : ℝ := (m : ℝ) - 3
    √(dStar / (2 * Real.pi)) ≤ fidelityNormConst m 0 ∧
      fidelityNormConst m 0 ≤ √dStar / laplaceLowerConst := by
  intro dStar
  have hdStar1 : 1 ≤ dStar := by
    dsimp only [dStar]; linarith [show (4 : ℝ) ≤ m by exact_mod_cast hm]
  have hdStar_pos : 0 < dStar := by linarith
  have hlap := laplace_integral_bounds hdStar1 (ρ := (0 : ℝ)) ⟨le_rfl, zero_lt_one⟩
  simp only [mul_zero, zero_mul, zero_pow two_ne_zero, sub_zero, div_one, Real.log_one,
    add_zero, zero_add, Real.exp_zero, mul_one] at hlap
  have hinv : (fidelityNormConst m 0)⁻¹ =
      ∫ w in Ioo (-1 : ℝ) 1, Real.exp ((dStar / 2) * Real.log (1 - w ^ 2)) := by
    rw [fidelityNormConst_def, inv_inv]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    rw [zero_mul, Real.exp_zero, one_mul, Real.rpow_def_of_pos (by nlinarith [hw.1, hw.2]),
      mul_comm]
  rw [← hinv] at hlap
  obtain ⟨hC_pos, _⟩ := fidelityPDF_eq_normConst_mul (by omega : 2 ≤ m) (κ := 0) le_rfl
  refine ⟨?_, ?_⟩
  · have h := inv_anti₀ (inv_pos.mpr hC_pos) hlap.2
    rw [inv_inv] at h
    refine h.trans_eq' ?_
    rw [Real.sqrt_div (by positivity), inv_div, Real.sqrt_div hdStar_pos.le]
  · have h := inv_anti₀ (div_pos laplaceLowerConst_pos (sqrt_pos.mpr hdStar_pos)) hlap.1
    rw [inv_inv, inv_div] at h
    exact h

private lemma orthTailProb_le {d : ℕ} (hd : 5 ≤ d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    let d4 : ℝ := (d : ℝ) - 4
    (fidelityMeasure (d - 1) 0).real {x | t ≤ x} ≤
      (1 / laplaceLowerConst) * √d4 * Real.exp (-(d4 * orthRateFun t)) := by
  intro d4
  let m := d - 1
  have hm4 : 4 ≤ m := by omega
  have hd4_eq : (m : ℝ) - 3 = d4 := by
    dsimp only [m, d4]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  have hd4_pos : 0 < d4 := by dsimp only [d4]; linarith [show (5 : ℝ) ≤ d by exact_mod_cast hd]
  obtain ⟨hC_pos, hpdf⟩ := fidelityPDF_eq_normConst_mul (by omega : 2 ≤ m) (κ := 0) le_rfl
  have hC_le : fidelityNormConst m 0 ≤ √d4 / laplaceLowerConst := by
    simpa only [hd4_eq] using (fidelityNormConst_zero_bounds hm4).2
  have hmeas_eq : (fidelityMeasure m 0).real {x | t ≤ x} =
      ∫ x in Ico t 1, fidelityPDF m 0 x := by
    change (fidelityMeasure m 0).real (Ici t) = _
    rw [measureReal_def, fidelityMeasure_def, withDensity_apply _ measurableSet_Ici,
      ← integral_toReal ((measurable_fidelityPDF m 0).ennreal_ofReal.aemeasurable)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦ (ENNReal.ofReal (fidelityPDF m 0 x)).toReal) = fidelityPDF m 0 := by
      ext x; exact ENNReal.toReal_ofReal (fidelityPDF_nonneg m 0 x)
    rw [hcongr]
    have hint_pdf : Integrable (fidelityPDF m 0) volume :=
      integrable_of_integral_eq_one (integral_fidelityPDF_eq_one (by omega : 2 ≤ m) le_rfl)
    have hsplit : Ici t = Ico t 1 ∪ Ici 1 := Set.ext fun x ↦
      ⟨fun hx ↦ (lt_or_ge x 1).imp (fun hlt ↦ ⟨hx, hlt⟩) id,
       fun hx ↦ hx.elim (fun h ↦ h.1) (fun h ↦ ht.2.le.trans h)⟩
    have hdisj : Disjoint (Ico t 1) (Ici (1 : ℝ)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ici hint_pdf.integrableOn
      hint_pdf.integrableOn]
    have hzero : ∫ x in Ici (1 : ℝ), fidelityPDF m 0 x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      exact fidelityPDF_of_notMem_Ioo fun h ↦ not_lt_of_ge hx h.2
    rw [hzero, add_zero]
  rw [hmeas_eq]
  have hK_pos := laplaceLowerConst_pos
  let c : ℝ := (√d4 / laplaceLowerConst) * Real.exp (-(d4 * orthRateFun t))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hpt : ∀ x ∈ Ico t 1, fidelityPDF m 0 x ≤ c := by
    intro x hx
    have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hx.1], hx.2⟩
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx_ioo.1, hx_ioo.2]
    rw [hpdf x hx_ioo, zero_mul, Real.exp_zero, mul_one, hd4_eq]
    have hrpow : (1 - x ^ 2) ^ (d4 / 2) ≤ Real.exp (-(d4 * orthRateFun t)) := by
      rw [Real.rpow_def_of_pos h1x, orthRateFun_apply,
        show -(d4 * (-(1 / 2 : ℝ) * Real.log (1 - t ^ 2))) = Real.log (1 - t ^ 2) * (d4 / 2) by
          ring]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (Real.log_le_log h1x (by nlinarith [ht.1, hx.1])) (by positivity))
    exact mul_le_mul hC_le hrpow (Real.rpow_nonneg h1x.le _) (by positivity)
  calc ∫ x in Ico t 1, fidelityPDF m 0 x
      ≤ ∫ _x in Ico t 1, c :=
        setIntegral_mono_on
          (Integrable.integrableOn (integrable_of_integral_eq_one
            (integral_fidelityPDF_eq_one (by omega : 2 ≤ m) le_rfl)))
          (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico hpt
    _ = c * (1 - t) := by
        rw [setIntegral_const, Real.volume_real_Ico_of_le ht.2.le, smul_eq_mul]; ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hc_pos.le
    _ = (1 / laplaceLowerConst) * √d4 * Real.exp (-(d4 * orthRateFun t)) := by
        dsimp only [c]; ring

private lemma orthTailProb_ge {d : ℕ} (hd : 5 ≤ d) {T t : ℝ} (hT : T ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc 0 T) :
    let d4 : ℝ := (d : ℝ) - 4
    let K_orth : ℝ := (1 - T ^ 2) / (4 * √(2 * Real.pi) * Real.exp 1)
    K_orth / √d4 * Real.exp (-(d4 * orthRateFun t)) ≤
      (fidelityMeasure (d - 1) 0).real {x | t ≤ x} := by
  intro d4 K_orth
  let m := d - 1
  have hm4 : 4 ≤ m := by omega
  have hd4_eq : (m : ℝ) - 3 = d4 := by
    dsimp only [m, d4]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
  have hd4_ge1 : 1 ≤ d4 := by dsimp only [d4]; linarith [show (5 : ℝ) ≤ d by exact_mod_cast hd]
  have hd4_pos : 0 < d4 := by linarith
  have h1T : 0 < 1 - T ^ 2 := by nlinarith [hT.1, hT.2]
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, h1T]
  have h1T_le_1t : 1 - T ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  let δ : ℝ := (1 - T ^ 2) / (4 * d4)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_half : δ ≤ (1 - T) / 2 := by
    have hfac : 1 - T ^ 2 = (1 - T) * (1 + T) := by ring
    have h2 : 1 + T ≤ 2 := by linarith [hT.2]
    have h4 : 4 ≤ 4 * d4 := by linarith
    dsimp only [δ]
    calc (1 - T ^ 2) / (4 * d4) ≤ ((1 - T) * 2) / 4 :=
          div_le_div₀ (by nlinarith [hT.2]) (by nlinarith [hT.2]) (by norm_num) h4
      _ = (1 - T) / 2 := by ring
  have hsub_ioo : Icc t (t + δ) ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [ht.1, hx.1], by linarith [hx.2, ht.2, hδ_le_half, hT.2]⟩
  have hsub_ge : Icc t (t + δ) ⊆ Ici t := fun _ hx ↦ hx.1
  obtain ⟨hC_pos, hpdf⟩ := fidelityPDF_eq_normConst_mul (by omega : 2 ≤ m) (κ := 0) le_rfl
  have hC_ge : √(d4 / (2 * Real.pi)) ≤ fidelityNormConst m 0 := by
    simpa only [hd4_eq] using (fidelityNormConst_zero_bounds hm4).1
  let cLow : ℝ := √(d4 / (2 * Real.pi)) * ((Real.exp 1)⁻¹ * Real.exp (-(d4 * orthRateFun t)))
  have hpt : ∀ x ∈ Icc t (t + δ), cLow ≤ fidelityPDF m 0 x := by
    intro x hx
    have hx_ioo := hsub_ioo hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx_ioo.1, hx_ioo.2]
    have hx_sub_t : x - t ≤ δ := by linarith [hx.2]
    have hx_add_t : x + t ≤ 2 := by linarith [hx_ioo.2, ht.2, hT.2]
    have hsq_diff : (1 - t ^ 2) - (1 - x ^ 2) ≤ (1 - t ^ 2) / (2 * d4) := by
      have hid : (1 - t ^ 2) - (1 - x ^ 2) = (x - t) * (x + t) := by ring
      have hmul : (x - t) * (x + t) ≤ δ * 2 :=
        mul_le_mul hx_sub_t hx_add_t (by linarith [ht.1, hx.1]) hδ_pos.le
      have hδ2 : δ * 2 = (1 - T ^ 2) / (2 * d4) := by
        dsimp only [δ]; field_simp [hd4_pos.ne']; ring
      linarith [div_le_div_of_nonneg_right h1T_le_1t (by positivity : 0 ≤ 2 * d4)]
    have h1x_ge : (1 / 2 : ℝ) * (1 - t ^ 2) ≤ 1 - x ^ 2 := by
      have hdiv : (1 - t ^ 2) / (2 * d4) ≤ (1 / 2 : ℝ) * (1 - t ^ 2) := by
        rw [show (1 / 2 : ℝ) * (1 - t ^ 2) = (1 - t ^ 2) / 2 by ring]
        exact div_le_div_of_nonneg_left h1t.le zero_lt_two (by linarith)
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1t h1x)
    rw [Real.log_div h1t.ne' h1x.ne'] at hlog
    have hrate_diff : d4 * (orthRateFun x - orthRateFun t) ≤ 1 := by
      have h1 : orthRateFun x - orthRateFun t =
          (1 / 2 : ℝ) * (Real.log (1 - t ^ 2) - Real.log (1 - x ^ 2)) := by
        rw [orthRateFun_apply, orthRateFun_apply]; ring
      rw [h1]
      have h2 : (1 - t ^ 2) / (1 - x ^ 2) - 1 ≤ 1 / d4 := by
        rw [show (1 - t ^ 2) / (1 - x ^ 2) - 1 =
          ((1 - t ^ 2) - (1 - x ^ 2)) / (1 - x ^ 2) by field_simp [h1x.ne']]
        calc ((1 - t ^ 2) - (1 - x ^ 2)) / (1 - x ^ 2)
            ≤ ((1 - t ^ 2) / (2 * d4)) / ((1 / 2 : ℝ) * (1 - t ^ 2)) :=
              div_le_div₀ (by positivity) hsq_diff (by positivity) h1x_ge
          _ = 1 / d4 := by field_simp [h1t.ne', hd4_pos.ne']
      calc d4 * ((1 / 2 : ℝ) * (Real.log (1 - t ^ 2) - Real.log (1 - x ^ 2)))
          ≤ d4 * ((1 / 2 : ℝ) * (1 / d4)) := by nlinarith
        _ = 1 / 2 := by field_simp [hd4_pos.ne']
        _ ≤ 1 := by norm_num
    rw [hpdf x hx_ioo, zero_mul, Real.exp_zero, mul_one, hd4_eq, Real.rpow_def_of_pos h1x]
    have hexp_ge : (Real.exp 1)⁻¹ * Real.exp (-(d4 * orthRateFun t)) ≤
        Real.exp (Real.log (1 - x ^ 2) * (d4 / 2)) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : Real.log (1 - x ^ 2) * (d4 / 2) = -(d4 * orthRateFun x) := by
        rw [orthRateFun_apply]; ring
      linarith
    exact mul_le_mul hC_ge hexp_ge (by positivity) hC_pos.le
  have hint_pdf : Integrable (fidelityPDF m 0) volume :=
    integrable_of_integral_eq_one (integral_fidelityPDF_eq_one (by omega : 2 ≤ m) le_rfl)
  have hmeas_ge : ∫ x in Icc t (t + δ), fidelityPDF m 0 x ≤
      (fidelityMeasure m 0).real {x | t ≤ x} := by
    change _ ≤ (fidelityMeasure m 0).real (Ici t)
    rw [measureReal_def, fidelityMeasure_def, withDensity_apply _ measurableSet_Ici,
      ← integral_toReal ((measurable_fidelityPDF m 0).ennreal_ofReal.aemeasurable)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦ (ENNReal.ofReal (fidelityPDF m 0 x)).toReal) = fidelityPDF m 0 := by
      ext x; exact ENNReal.toReal_ofReal (fidelityPDF_nonneg m 0 x)
    rw [hcongr]
    exact setIntegral_mono_set hint_pdf.integrableOn
      (.of_forall fun x ↦ fidelityPDF_nonneg m 0 x) (.of_forall hsub_ge)
  calc K_orth / √d4 * Real.exp (-(d4 * orthRateFun t))
      = cLow * δ := by
        dsimp only [K_orth, cLow, δ]
        rw [Real.sqrt_div hd4_pos.le]
        have hsq : √d4 * √d4 = d4 := Real.mul_self_sqrt hd4_pos.le
        field_simp [(sqrt_pos.mpr hd4_pos).ne',
          (sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
          (Real.exp_pos 1).ne']
        nlinarith [hsq]
    _ = ∫ _x in Icc t (t + δ), cLow := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    _ ≤ ∫ x in Icc t (t + δ), fidelityPDF m 0 x :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
          hint_pdf.integrableOn measurableSet_Icc hpt
    _ ≤ (fidelityMeasure m 0).real {x | t ≤ x} := hmeas_ge

private lemma orthTupleMeasure_real_exists_le {d : ℕ} (hd : 3 ≤ d) (n : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (orthTupleMeasure d n).real {xs | ∃ i : Fin n, xs i ∈ E} ≤
      (n : ℝ) * (fidelityMeasure (d - 1) 0).real E := by
  have := isProbabilityMeasure_orthTupleMeasure hd n
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  have hsub : {xs : Fin n → ℝ | ∃ i : Fin n, xs i ∈ E} =
      ⋃ i : Fin n, (fun xs : Fin n → ℝ ↦ xs i) ⁻¹' E := by ext xs; simp
  rw [hsub]
  calc (orthTupleMeasure d n).real (⋃ i : Fin n, (fun xs : Fin n → ℝ ↦ xs i) ⁻¹' E)
      ≤ ∑ i : Fin n, (orthTupleMeasure d n).real ((fun xs : Fin n → ℝ ↦ xs i) ⁻¹' E) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _i : Fin n, (fidelityMeasure (d - 1) 0).real E := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [orthTupleMeasure_def]
        exact (measurePreserving_eval (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)
          i).measureReal_preimage hE.nullMeasurableSet
    _ = (n : ℝ) * (fidelityMeasure (d - 1) 0).real E := by simp

private lemma orthTupleMeasure_real_forall_eq {d : ℕ} (hd : 3 ≤ d) (n : ℕ) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (orthTupleMeasure d n).real {xs | ∀ i : Fin n, xs i ∈ E} =
      ((fidelityMeasure (d - 1) 0).real E) ^ n := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  induction n with
  | zero =>
    have := isProbabilityMeasure_orthTupleMeasure hd 0
    have huniv : {xs : Fin 0 → ℝ | ∀ i : Fin 0, xs i ∈ E} = univ := by ext xs; simp
    rw [huniv, probReal_univ, pow_zero]
  | succ m ih =>
    have := isProbabilityMeasure_orthTupleMeasure hd (m + 1)
    have := isProbabilityMeasure_orthTupleMeasure hd m
    let μX := fidelityMeasure (d - 1) 0
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (orthTupleMeasure d (m + 1))
        (μX.prod (orthTupleMeasure d m)) := by
      simp only [orthTupleMeasure_def]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μX) 0
    let Sm : Set (Fin m → ℝ) := {xs' | ∀ j : Fin m, xs' j ∈ E}
    have hSm_meas : MeasurableSet Sm := by
      have heq : Sm = ⋂ j : Fin m, (fun xs' : Fin m → ℝ ↦ xs' j) ⁻¹' E := by ext xs'; simp [Sm]
      rw [heq]; exact MeasurableSet.iInter fun j ↦ hE.preimage (measurable_pi_apply j)
    have hpre : {xs : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), xs i ∈ E} = e ⁻¹' (E ×ˢ Sm) := by
      ext xs
      simp only [mem_ofPred_eq, mem_preimage, mem_prod, Sm, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      exact Fin.forall_fin_succ
    rw [hpre, measureReal_def, hmp.measure_preimage_emb e.measurableEmbedding,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih, pow_succ']

private lemma orthRateFun_sqrt_one_sub_exp {β : ℝ} (hβ : 0 ≤ β) :
    orthRateFun (Real.sqrt (1 - Real.exp (-2 * β))) = β := by
  have hexp_le : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [orthRateFun_apply, Real.sq_sqrt (by linarith),
    show 1 - (1 - Real.exp (-2 * β)) = Real.exp (-2 * β) by ring, Real.log_exp]
  ring

private lemma sqrt_one_sub_exp_sub_le {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) :
    Real.sqrt (1 - Real.exp (-2 * β₂)) - Real.sqrt (1 - Real.exp (-2 * β₁)) ≤
      Real.sqrt (2 * (β₂ - β₁)) := by
  have he1 : Real.exp (-2 * β₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : Real.exp (-2 * β₂) ≤ Real.exp (-2 * β₁) := Real.exp_le_exp.mpr (by linarith)
  refine (sqrt_sub_sqrt_le (by linarith) (by linarith)).trans (Real.sqrt_le_sqrt ?_)
  have hdiff : (1 - Real.exp (-2 * β₂)) - (1 - Real.exp (-2 * β₁)) =
      Real.exp (-2 * β₁) * (1 - Real.exp (-2 * (β₂ - β₁))) := by
    rw [show -2 * β₂ = -2 * β₁ + -2 * (β₂ - β₁) by ring, Real.exp_add]; ring
  rw [hdiff]
  have h1_sub : 1 - Real.exp (-2 * (β₂ - β₁)) ≤ 2 * (β₂ - β₁) := by
    linarith [Real.add_one_le_exp (-2 * (β₂ - β₁))]
  nlinarith [Real.exp_pos (-2 * β₁)]

/-- Convergence of expected orthogonal maxima: for any $\alpha \ge 0$, as $d \to \infty$ with
$n = \lfloor e^{d \alpha} \rfloor$,
$\mathbb{E}\left[\max_{i \in [n]} X_i\right] \to \sqrt{1 - e^{-2\alpha}}$, where
$(X_i)_{i \in [n]}$ are i.i.d. equatorial projections in $\mathbb{R}^{d - 1}$. -/
theorem tendsto_integral_orthMax {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun d : ℕ ↦
      ∫ xs, orthMax (Nat.floor (Real.exp ((d : ℝ) * α))) xs
        ∂orthTupleMeasure d (Nat.floor (Real.exp ((d : ℝ) * α))))
      atTop (𝓝 (Real.sqrt (1 - Real.exp (-2 * α)))) := by
  let T : ℝ := Real.sqrt (1 - Real.exp (-2 * α))
  have hT : T ∈ Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * α ≤ 0)])
      (by linarith [Real.exp_pos (-2 * α)])
  let K_orth : ℝ := (1 - T ^ 2) / (4 * √(2 * Real.pi) * Real.exp 1)
  have hK_orth_pos : 0 < K_orth := by
    have : 0 < 1 - T ^ 2 := by nlinarith [hT.1, hT.2]
    dsimp only [K_orth]; positivity
  let C_up : ℝ := 2 * (1 / laplaceLowerConst) * Real.exp (4 * α)
  let C_lo : ℝ := 4 / K_orth
  let lo : ℕ → ℝ := fun d ↦ T - 2 * Real.sqrt (Real.log ((d : ℝ) - 4) / ((d : ℝ) - 4)) -
    C_lo / √((d : ℝ) - 4)
  let hi : ℕ → ℝ := fun d ↦ T + 2 * Real.sqrt (Real.log ((d : ℝ) - 4) / ((d : ℝ) - 4)) +
    C_up / ((d : ℝ) - 4)
  have hd4_atTop : Tendsto (fun d : ℕ ↦ (d : ℝ) - 4) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-4) tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun d : ℕ ↦ Real.log ((d : ℝ) - 4) / ((d : ℝ) - 4)) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hd4_atTop
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h0
  have hsqrt_log : Tendsto (fun d : ℕ ↦ Real.sqrt (Real.log ((d : ℝ) - 4) / ((d : ℝ) - 4)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hlog_div
  have hinv_d4 : Tendsto (fun d : ℕ ↦ 1 / ((d : ℝ) - 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd4_atTop
  have hinv_sqrt_d4 : Tendsto (fun d : ℕ ↦ 1 / √((d : ℝ) - 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
      hd4_atTop |>.congr fun d ↦ (Real.sqrt_eq_rpow _).symm)
  have hlo_lim : Tendsto lo atTop (𝓝 T) := by
    have h1 : Tendsto (fun d : ℕ ↦ T - 2 * Real.sqrt (Real.log ((d : ℝ) - 4) / ((d : ℝ) - 4)) -
        C_lo * (1 / √((d : ℝ) - 4))) atTop (𝓝 (T - 2 * 0 - C_lo * 0)) :=
      (tendsto_const_nhds.sub (hsqrt_log.const_mul 2)).sub (hinv_sqrt_d4.const_mul C_lo)
    simp only [mul_zero, sub_zero, mul_one_div] at h1
    exact h1
  have hhi_lim : Tendsto hi atTop (𝓝 T) := by
    have h1 : Tendsto (fun d : ℕ ↦ T + 2 * Real.sqrt (Real.log ((d : ℝ) - 4) / ((d : ℝ) - 4)) +
        C_up * (1 / ((d : ℝ) - 4))) atTop (𝓝 (T + 2 * 0 + C_up * 0)) :=
      (tendsto_const_nhds.add (hsqrt_log.const_mul 2)).add (hinv_d4.const_mul C_up)
    simp only [mul_zero, add_zero, mul_one_div] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · refine eventually_atTop.mpr ⟨7, fun d hd ↦ ?_⟩
    let d4 : ℝ := (d : ℝ) - 4
    have hd4_ge3 : 3 ≤ d4 := by dsimp only [d4]; linarith [show (7 : ℝ) ≤ d by exact_mod_cast hd]
    have hd4_pos : 0 < d4 := by linarith
    have hlog_pos : 0 < Real.log d4 := Real.log_pos (by linarith)
    let n : ℕ := Nat.floor (Real.exp ((d : ℝ) * α))
    have h1_le_exp : 1 ≤ Real.exp ((d : ℝ) * α) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg d) hα)
    have hn : 0 < n := Nat.floor_pos.mpr h1_le_exp
    let μ := orthTupleMeasure d n
    have := isProbabilityMeasure_orthTupleMeasure (by omega : 3 ≤ d) n
    have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
    have hae_bd : ∀ᵐ xs ∂μ, |orthMax n xs| ≤ 1 := by
      have hae_ioo : ∀ᵐ xs ∂μ, ∀ i, xs i ∈ Ioo (-1 : ℝ) 1 := by
        rw [show μ = orthTupleMeasure d n from rfl, orthTupleMeasure_def, eventually_all]
        exact fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)
          i).quasiMeasurePreserving.tendsto_ae.eventually (ae_mem_Ioo_fidelity' (d - 1) 0)
      filter_upwards [hae_ioo] with xs hxs
      exact abs_orthMax_le_one fun i ↦ le_of_lt (abs_lt.mpr (hxs i))
    rcases le_or_gt α (2 * Real.log d4 / d4) with hα_sm | hα_lg
    · let i₀ : Fin n := ⟨0, hn⟩
      have hint_max : Integrable (orthMax n) μ :=
        Integrable.of_bound (measurable_orthMax n).aestronglyMeasurable 1
          (by filter_upwards [hae_bd] with xs hxs; rwa [Real.norm_eq_abs])
      have hint_x : Integrable (fun x : ℝ ↦ x) (fidelityMeasure (d - 1) 0) := by
        refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
        filter_upwards [ae_mem_Ioo_fidelity' (d - 1) 0] with x hx
        rw [Real.norm_eq_abs]; exact le_of_lt (abs_lt.mpr hx)
      have hmp0 := measurePreserving_eval (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0) i₀
      have hge0 : 0 ≤ ∫ xs, orthMax n xs ∂μ := by
        rw [← integral_fidelity_zero_eq_zero (by omega : 2 ≤ d - 1), ← hmp0.map_eq,
          integral_map hmp0.measurable.aemeasurable measurable_id'.aestronglyMeasurable]
        dsimp only [μ] at hint_max ⊢; simp only [orthTupleMeasure_def] at hint_max ⊢
        refine integral_mono (hmp0.integrable_comp_of_integrable hint_x) hint_max fun xs ↦ ?_
        rw [orthMax_of_pos hn]
        exact Finset.le_sup' xs (Finset.mem_univ i₀)
      have hT_le : T ≤ 2 * Real.sqrt (Real.log d4 / d4) := by
        have h1 : T ≤ Real.sqrt (2 * α) := by
          have h0 := sqrt_one_sub_exp_sub_le le_rfl hα
          simp only [mul_zero, Real.exp_zero, sub_self, Real.sqrt_zero, sub_zero] at h0
          exact h0
        calc T ≤ Real.sqrt (2 * α) := h1
          _ ≤ Real.sqrt (4 * Real.log d4 / d4) := Real.sqrt_le_sqrt (by
                linarith [show 4 * Real.log d4 / d4 = 2 * (2 * Real.log d4 / d4) by ring])
          _ = 2 * Real.sqrt (Real.log d4 / d4) := by
              rw [show 4 * Real.log d4 / d4 = 2 ^ 2 * (Real.log d4 / d4) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      have hnn : 0 ≤ C_lo / √d4 := by dsimp only [C_lo]; positivity
      change lo d ≤ ∫ xs, orthMax n xs ∂μ
      dsimp only [lo, d4] at hT_le ⊢; linarith
    · let α_lo : ℝ := α - Real.log d4 / d4
      have hα_lo_pos : 0 < α_lo := by
        have h1 : 0 < Real.log d4 / d4 := div_pos hlog_pos hd4_pos
        have h2 : 2 * (Real.log d4 / d4) < α := by
          linarith [hα_lg, show 2 * Real.log d4 / d4 = 2 * (Real.log d4 / d4) by ring]
        dsimp only [α_lo]; linarith
      let t_lo : ℝ := Real.sqrt (1 - Real.exp (-2 * α_lo))
      have ht_lo_mem : t_lo ∈ Icc 0 T := ⟨Real.sqrt_nonneg _,
        Real.sqrt_le_sqrt (by
          have : Real.exp (-2 * α) ≤ Real.exp (-2 * α_lo) :=
            Real.exp_le_exp.mpr (by dsimp only [α_lo]; linarith [div_pos hlog_pos hd4_pos])
          linarith)⟩
      have hG_ge := orthTailProb_ge (by omega : 5 ≤ d) hT ht_lo_mem
      change K_orth / √d4 * Real.exp (-(d4 * orthRateFun t_lo)) ≤
        (fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x} at hG_ge
      rw [orthRateFun_sqrt_one_sub_exp hα_lo_pos.le] at hG_ge
      have hexp_lo : Real.exp (-(d4 * α_lo)) = Real.exp (-(d4 * α)) * d4 := by
        have harg : -(d4 * α_lo) = -(d4 * α) + Real.log d4 := by
          dsimp only [α_lo]; field_simp [hd4_pos.ne']; ring
        rw [harg, Real.exp_add, Real.exp_log hd4_pos]
      have hG_ge' : K_orth * √d4 * Real.exp (-(d4 * α)) ≤
          (fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x} := by
        refine le_trans ?_ hG_ge
        change K_orth * √d4 * Real.exp (-(d4 * α)) ≤ K_orth / √d4 * Real.exp (-(d4 * α_lo))
        rw [hexp_lo]
        have hsq2 : √d4 * √d4 = d4 := Real.mul_self_sqrt hd4_pos.le
        field_simp [(sqrt_pos.mpr hd4_pos).ne']
        nlinarith [hK_orth_pos, Real.exp_pos (-(d4 * α))]
      have hn_ge : Real.exp ((d : ℝ) * α) / 2 ≤ (n : ℝ) := half_le_natFloor h1_le_exp
      have hnG_ge : (K_orth / 2) * √d4 ≤
          (n : ℝ) * (fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x} := by
        have hexp_4α : Real.exp ((d : ℝ) * α) * Real.exp (-(d4 * α)) = Real.exp (4 * α) := by
          rw [← Real.exp_add]; congr 1; dsimp only [d4]; ring
        calc (K_orth / 2) * √d4
            ≤ (K_orth / 2) * √d4 * Real.exp (4 * α) :=
              le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
          _ = (Real.exp ((d : ℝ) * α) / 2) * (K_orth * √d4 * Real.exp (-(d4 * α))) := by
              rw [← hexp_4α]; ring
          _ ≤ (n : ℝ) * (fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x} :=
              mul_le_mul hn_ge hG_ge' (by positivity) (Nat.cast_nonneg n)
      have htrunc := sub_two_mul_measureReal_lt_le_integral (measurable_orthMax n) hae_bd
        (ht_lo_mem.2.trans_lt hT.2).le
      let Elt : Set ℝ := Iio t_lo
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hset_eq : {xs : Fin n → ℝ | orthMax n xs < t_lo} =
          {xs | ∀ i : Fin n, xs i ∈ Elt} := by
        ext xs; simp only [mem_ofPred_eq, orthMax_of_pos hn, Elt, mem_Iio]
        simp only [Finset.sup'_lt_iff hne_univ, Finset.mem_univ, forall_true_left]
      have hprod_prob := orthTupleMeasure_real_forall_eq (by omega : 3 ≤ d) n
        (measurableSet_Iio (a := t_lo))
      change (orthTupleMeasure d n).real {xs | ∀ i : Fin n, xs i ∈ Elt} =
        ((fidelityMeasure (d - 1) 0).real Elt) ^ n at hprod_prob
      rw [← hset_eq] at hprod_prob
      have hcomp_prob : (fidelityMeasure (d - 1) 0).real Elt =
          1 - (fidelityMeasure (d - 1) 0).real {x : ℝ | t_lo ≤ x} := by
        have hcompl : Eltᶜ = {x : ℝ | t_lo ≤ x} := Set.ext fun x ↦ by simp [Elt]
        have hsum := measureReal_compl (μ := fidelityMeasure (d - 1) 0)
          (measurableSet_Iio (a := t_lo))
        rw [probReal_univ] at hsum
        change (fidelityMeasure (d - 1) 0).real Eltᶜ = 1 - (fidelityMeasure (d - 1) 0).real Elt
          at hsum
        rw [hcompl] at hsum
        linarith
      have h1_sub_nn : 0 ≤ 1 - (fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x} := by
        rw [← hcomp_prob]; exact measureReal_nonneg
      have h1e : 1 - (fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x} ≤
          Real.exp (-(fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x}) := by
        linarith [Real.add_one_le_exp (-(fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x})]
      have hfail_le : μ.real {xs | orthMax n xs < t_lo} ≤ 2 / (K_orth * √d4) := by
        rw [hprod_prob, hcomp_prob]
        calc (1 - (fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x}) ^ n
            ≤ (Real.exp (-(fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x})) ^ n :=
              pow_le_pow_left₀ h1_sub_nn h1e n
          _ = Real.exp (-((n : ℝ) * (fidelityMeasure (d - 1) 0).real {x | t_lo ≤ x})) := by
              rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-((K_orth / 2) * √d4)) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / ((K_orth / 2) * √d4) := exp_neg_le_inv (by positivity)
          _ = 2 / (K_orth * √d4) := by
              have := hK_orth_pos; have := hd4_pos; field_simp
      have hdiff_T := sqrt_one_sub_exp_sub_le (β₁ := α_lo) (β₂ := α) hα_lo_pos.le
        (by dsimp only [α_lo]; linarith [div_pos hlog_pos hd4_pos])
      have hdiff_eq : 2 * (α - α_lo) = 2 * Real.log d4 / d4 := by dsimp only [α_lo]; ring
      rw [hdiff_eq] at hdiff_T
      have h2 : Real.sqrt (2 * Real.log d4 / d4) ≤ 2 * Real.sqrt (Real.log d4 / d4) := by
        calc Real.sqrt (2 * Real.log d4 / d4)
            ≤ Real.sqrt (4 * Real.log d4 / d4) :=
              Real.sqrt_le_sqrt (by
                have := div_nonneg hlog_pos.le hd4_pos.le
                linarith [show 4 * Real.log d4 / d4 = 4 * (Real.log d4 / d4) by ring,
                  show 2 * Real.log d4 / d4 = 2 * (Real.log d4 / d4) by ring])
          _ = 2 * Real.sqrt (Real.log d4 / d4) := by
              rw [show 4 * Real.log d4 / d4 = 2 ^ 2 * (Real.log d4 / d4) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      have hcl : 4 / (K_orth * √d4) = C_lo / √d4 := by dsimp only [C_lo]; rw [div_div]
      have h2fail : 2 * μ.real {ω | orthMax n ω < t_lo} ≤ C_lo / √d4 := by
        calc 2 * μ.real {ω | orthMax n ω < t_lo}
            ≤ 2 * (2 / (K_orth * √d4)) := mul_le_mul_of_nonneg_left hfail_le zero_le_two
          _ = 4 / (K_orth * √d4) := by ring
          _ = C_lo / √d4 := hcl
      have htrunc' : Real.sqrt (1 - Real.exp (-2 * α_lo)) -
          2 * μ.real {ω | orthMax n ω < t_lo} ≤ ∫ xs, orthMax n xs ∂μ := htrunc
      change Real.sqrt (1 - Real.exp (-2 * α)) - 2 * Real.sqrt (Real.log d4 / d4) - C_lo / √d4 ≤
        ∫ xs, orthMax n xs ∂μ
      linarith
  · refine eventually_atTop.mpr ⟨7, fun d hd ↦ ?_⟩
    let d4 : ℝ := (d : ℝ) - 4
    have hd4_ge3 : 3 ≤ d4 := by dsimp only [d4]; linarith [show (7 : ℝ) ≤ d by exact_mod_cast hd]
    have hd4_pos : 0 < d4 := by linarith
    have hlog_pos : 0 < Real.log d4 := Real.log_pos (by linarith)
    let n : ℕ := Nat.floor (Real.exp ((d : ℝ) * α))
    have h1_le_exp : 1 ≤ Real.exp ((d : ℝ) * α) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg d) hα)
    have hn : 0 < n := Nat.floor_pos.mpr h1_le_exp
    let μ := orthTupleMeasure d n
    have := isProbabilityMeasure_orthTupleMeasure (by omega : 3 ≤ d) n
    have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
    have hae_bd : ∀ᵐ xs ∂μ, |orthMax n xs| ≤ 1 := by
      have hae_ioo : ∀ᵐ xs ∂μ, ∀ i, xs i ∈ Ioo (-1 : ℝ) 1 := by
        rw [show μ = orthTupleMeasure d n from rfl, orthTupleMeasure_def, eventually_all]
        exact fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)
          i).quasiMeasurePreserving.tendsto_ae.eventually (ae_mem_Ioo_fidelity' (d - 1) 0)
      filter_upwards [hae_ioo] with xs hxs
      exact abs_orthMax_le_one fun i ↦ le_of_lt (abs_lt.mpr (hxs i))
    let α_hi : ℝ := α + 2 * Real.log d4 / d4
    have hα_hi_pos : 0 < α_hi := by
      have : 0 < 2 * Real.log d4 / d4 := div_pos (mul_pos zero_lt_two hlog_pos) hd4_pos
      dsimp only [α_hi]; linarith
    let t_hi : ℝ := Real.sqrt (1 - Real.exp (-2 * α_hi))
    have ht_hi_ico : t_hi ∈ Ico (0 : ℝ) 1 := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * α_hi ≤ 0)])
        (by linarith [Real.exp_pos (-2 * α_hi)])
    have htrunc := integral_le_add_two_mul_measureReal_ge (measurable_orthMax n) hae_bd
      (t := t_hi) (by linarith [ht_hi_ico.1])
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hset_eq : {xs : Fin n → ℝ | t_hi ≤ orthMax n xs} =
        {xs | ∃ i : Fin n, xs i ∈ Ici t_hi} := by
      ext xs; simp only [mem_ofPred_eq, orthMax_of_pos hn, mem_Ici]
      simp only [Finset.le_sup'_iff hne_univ, Finset.mem_univ, true_and]
    have hunion := orthTupleMeasure_real_exists_le (by omega : 3 ≤ d) n
      (measurableSet_Ici (a := t_hi))
    rw [← hset_eq] at hunion
    have hG_le := orthTailProb_le (by omega : 5 ≤ d) ht_hi_ico
    change (fidelityMeasure (d - 1) 0).real {x | t_hi ≤ x} ≤
      (1 / laplaceLowerConst) * √d4 * Real.exp (-(d4 * orthRateFun t_hi)) at hG_le
    rw [orthRateFun_sqrt_one_sub_exp hα_hi_pos.le] at hG_le
    have hn_le : (n : ℝ) ≤ Real.exp ((d : ℝ) * α) := Nat.floor_le (Real.exp_pos _).le
    have hexp_prod : Real.exp ((d : ℝ) * α) * Real.exp (-(d4 * α_hi)) =
        Real.exp (4 * α) / d4 ^ 2 := by
      rw [← Real.exp_add]
      have hd_eq : (d : ℝ) = d4 + 4 := by dsimp only [d4]; ring
      have harg : (d : ℝ) * α + -(d4 * α_hi) = 4 * α - 2 * Real.log d4 := by
        rw [hd_eq]; dsimp only [α_hi]; field_simp [hd4_pos.ne']; ring
      rw [harg, Real.exp_sub, show 2 * Real.log d4 = Real.log (d4 ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos hd4_pos)]
    have hsq_le : √d4 ≤ d4 := by nlinarith [Real.sq_sqrt hd4_pos.le]
    have htail_bound : (n : ℝ) * (fidelityMeasure (d - 1) 0).real {x | t_hi ≤ x} ≤
        (1 / laplaceLowerConst) * Real.exp (4 * α) / d4 := by
      calc (n : ℝ) * (fidelityMeasure (d - 1) 0).real {x | t_hi ≤ x}
          ≤ Real.exp ((d : ℝ) * α) *
              ((1 / laplaceLowerConst) * √d4 * Real.exp (-(d4 * α_hi))) :=
            mul_le_mul hn_le hG_le measureReal_nonneg (Real.exp_pos _).le
        _ = (1 / laplaceLowerConst) * √d4 *
              (Real.exp ((d : ℝ) * α) * Real.exp (-(d4 * α_hi))) := by ring
        _ ≤ (1 / laplaceLowerConst) * d4 * (Real.exp (4 * α) / d4 ^ 2) := by
            rw [hexp_prod]; have := laplaceLowerConst_pos; gcongr
        _ = (1 / laplaceLowerConst) * Real.exp (4 * α) / d4 := by
            field_simp [hd4_pos.ne']
    have hdiff_T := sqrt_one_sub_exp_sub_le (β₁ := α) (β₂ := α_hi) hα
      (by dsimp only [α_hi]; linarith [div_pos (mul_pos zero_lt_two hlog_pos) hd4_pos])
    have hdiff_eq : 2 * (α_hi - α) = 4 * Real.log d4 / d4 := by ring
    rw [hdiff_eq, show 4 * Real.log d4 / d4 = 2 ^ 2 * (Real.log d4 / d4) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two] at hdiff_T
    have h2tail : 2 * μ.real {ω | t_hi ≤ orthMax n ω} ≤ C_up / d4 := by
      calc 2 * μ.real {ω | t_hi ≤ orthMax n ω}
          ≤ 2 * ((n : ℝ) * (fidelityMeasure (d - 1) 0).real {x | t_hi ≤ x}) := by
            rw [← show Ici t_hi = {x : ℝ | t_hi ≤ x} from rfl]
            exact mul_le_mul_of_nonneg_left hunion zero_le_two
        _ ≤ 2 * ((1 / laplaceLowerConst) * Real.exp (4 * α) / d4) := by linarith [htail_bound]
        _ = C_up / d4 := by dsimp only [C_up]; ring
    have htrunc' : ∫ xs, orthMax n xs ∂μ ≤
        Real.sqrt (1 - Real.exp (-2 * α_hi)) + 2 * μ.real {ω | t_hi ≤ orthMax n ω} := htrunc
    change ∫ xs, orthMax n xs ∂μ ≤
      Real.sqrt (1 - Real.exp (-2 * α)) + 2 * Real.sqrt (Real.log d4 / d4) + C_up / d4
    linarith

end Papers.arxiv_2605_23944
end
end
