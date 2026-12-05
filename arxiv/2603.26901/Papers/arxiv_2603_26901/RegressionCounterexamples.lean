module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26901.ConditionalQuantile
public import Papers.arxiv_2603_26901.LinearRegression
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Regression Counterexamples (Example 4.1 Q.A, Corollary 4.2, and Corollary 4.4)

This module formalizes three explicit counterexamples to unguarded regression statements in
Section 4 of Malandii and Uryasev (`arXiv:2603.26901v1`):

* `Papers.arxiv_2603_26901.newsvendor_nonrealizable_conditional_quantile_counterexample`:
  Counterexample to Example 4.1 Question A (`main.tex:971`), showing that over `Lin(ℝ¹)` an
  optimal affine newsvendor policy `(c₀*, c*)` need not satisfy `c*ᵀ X + c₀* ∈ q_α(Y | X)` a.s.
  when the conditional quantile is nonlinear.
* `Papers.arxiv_2603_26901.bmr_zero_nonrealizable_conditional_quantile_counterexample`:
  Counterexample to Corollary 4.2 Part 2 (`main.tex:1014-1018`), showing that even when every
  conditional distribution `Y | X = x` is continuous (`NullSingletonClass`), an SE minimizer `f*`
  over `Lin(ℝ¹)` can violate both `f*(X) ∈ q_α(Y | X)` a.s. and `VaR_α(Z_{f*}) = {0}` when
  `q_α(Y | X)` is not realizable in `Lin(ℝ¹)` and the marginal residual CDF has a flat plateau
  around `0`.
* `Papers.arxiv_2603_26901.three_regressions_flat_cdf_counterexample`:
  Counterexample to Corollary 4.4 (`main.tex:1124`), showing that even when `(Y, X)` has an
  absolutely continuous joint distribution wrt Lebesgue measure (`≪ volume.prod volume`, hence
  continuous joint distribution and continuous `Z_{f*}` with `0` density near `0`),
  `VaR_{1/2}(Z_{f*})` is `[-1, 1] ≠ {0}` because the residual CDF is flat on `(-1, 1)`.

## Source correspondence

* Example 4.1 Question A (`\label{ex:newsvendor}`, `main.tex:971`):
  `newsvendor_nonrealizable_conditional_quantile_counterexample`.
* Corollary 4.2 Part 2 (`\label{cor: unbiased l1}`, `main.tex:1014-1018`):
  `bmr_zero_nonrealizable_conditional_quantile_counterexample`.
* Corollary 4.4 (`\label{cor:three regressions}`, `main.tex:1124`):
  `three_regressions_flat_cdf_counterexample`.

## Formalization notes

5. Example 4.1 Question A (`main.tex:971`): without realizability of the conditional quantile in
   `Lin(ℝ^d)`, an optimal affine policy `(c₀*, c*) = (0, 2)` on `X ∈ {0, 1, 2}`, `Y = X²` violates
   `c*ᵀ X + c₀* ∈ q_{1/2}(Y | X)` a.s.
6. Corollary 4.2 Part 2 (`main.tex:1014`): even with continuous (`NullSingletonClass`) conditional
   distributions `Y | X = x`, an SE minimizer over `Lin(ℝ¹)` on `X ∈ {0, 1, 2}`, `Y = X² + U`
   (`U ~ Unif[-1/4, 1/4]`) fails conditional quantile recovery at every `α ∈ (0, 1)` and has
   non-singleton `VaR_{1/3}(Z_{f*}) ≠ {0}`.
7. Corollary 4.4 (`main.tex:1124`): continuous joint distribution of `(Y, X)` (`≪ volume.prod
   volume`) does not imply `VaR_{α*}(Z_{f*}) = {0}` when `ε ~ Unif([-2, -1] ∪ [1, 2])`, since
   `F_ε` has a flat plateau at `1 / 2` across `[-1, 1]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2603_26901

/-! ### Erratum 5: Example 4.1 Question A Without Conditional Quantile Realizability -/

section NewsvendorNonrealizable

private lemma uniformOn_fin3_singleton_real (i : Fin 3) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).real {i} = 1 / 3 := by
  rw [Measure.real, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  norm_num

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Fin.ext rfl))
  · omega

/-- **Counterexample to Example 4.1 Question A (`main.tex:971`)**:
On `Ω = Fin 3` with uniform probability measure, `X(ω) = ![ω]`, `Y = (0, 1, 4)` (`Y = X²`), and
prices `γ = 1, δ = 2` (`α = 1 - γ / δ = 1 / 2`), `(c₀*, c*) = (0, ![2])` minimizes the newsvendor
loss (4.9) over `Lin(ℝ¹)` (`isQROptimal` at level `1 / 2`), yet `condDistrib Y X P ![1] = dirac 1`
gives `q_{1/2}(Y | X = 1) = {1}` while `2 X + 0 = 2` at `ω = 1` (`P({1}) = 1 / 3 > 0`), refuting
`c*ᵀ X + c₀* ∈ q_α(Y | X)` a.s. when `q_α(Y | X) ∉ Lin(ℝ¹)`. -/
theorem newsvendor_nonrealizable_conditional_quantile_counterexample :
    let _ : MeasurableSpace (Fin 3) := ⊤
    let P : Measure (Fin 3) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))
    have _ : IsProbabilityMeasure P :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let Xvec : Fin 3 → (Fin 1 → ℝ) := fun ω _ ↦ (ω : ℝ)
    let Y : Lp ℝ 1 P := MemLp.toLp ![0, 1, 4] MemLp.of_discrete
    let c₀Star : ℝ := 0
    let cStar : Fin 1 → ℝ := ![2]
    let hfStar : MemLp (fun ω ↦ affineFn c₀Star cStar (Xvec ω)) 1 P := MemLp.of_discrete
    isQROptimal P Y Xvec (linClass 1) (1 - 1 / 2) (affineFn c₀Star cStar) ∧
    (∀ (c₀ : ℝ) (c : Fin 1 → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      ∫ ω, ((1 - 1 / 2) * posPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω) +
          (1 / 2) * negPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω)) ∂P ≤
        ∫ ω, ((1 - 1 / 2) * posPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω) +
            (1 / 2) * negPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω)) ∂P) ∧
    ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec 1) = Measure.dirac 1 ∧
    ¬ (∀ᵐ ω ∂P,
      affineFn c₀Star cStar (Xvec ω) ∈ Set.Icc
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile (1 - 1 / 2))
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).upperQuantile
          (1 - 1 / 2))) := by
  intro mFin P hProb Xvec Y c₀Star cStar hfStar
  have hP_ae_iff : ∀ f g : Fin 3 → ℝ, f =ᵐ[P] g ↔ ∀ ω, f ω = g ω := fun f g ↦ by
    refine ⟨fun hae ω ↦ ?_, fun h ↦ ae_of_all _ h⟩
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < P {ω} := by
      have hreal : 0 < P.real {ω} := by rw [uniformOn_fin3_singleton_real]; norm_num
      exact (ENNReal.toReal_pos_iff.mp hreal).1
    exact hpos.ne' (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans
      (ae_iff.mp hae).le) bot_le)
  have hY_val : ∀ ω : Fin 3, Y ω = ![0, 1, 4] ω := fun ω ↦
    (hP_ae_iff _ _).mp (MemLp.coeFn_toLp MemLp.of_discrete) ω
  have hint_fn : ∀ f : Fin 3 → ℝ, ∫ ω, f ω ∂P = (f 0 + f 1 + f 2) / 3 := fun f ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    simp only [P, uniformOn_fin3_singleton_real, smul_eq_mul]
    ring
  have hpin_half : ∀ r : ℝ, (1 - 1 / 2 : ℝ) * posPart r + (1 / 2 : ℝ) * negPart r = |r| / 2 := by
    intro r
    rw [posPart_apply, negPart_apply]
    rcases le_total r 0 with hr | hr
    · rw [max_eq_left hr, max_eq_right (neg_nonneg.mpr hr), abs_of_nonpos hr]; ring
    · rw [max_eq_right hr, max_eq_left (neg_nonpos.mpr hr), abs_of_nonneg hr]; ring
  have hmin : ∀ (c₀ : ℝ) (c : Fin 1 → ℝ)
      (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      ∫ ω, ((1 - 1 / 2) * posPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω) +
          (1 / 2) * negPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω)) ∂P ≤
        ∫ ω, ((1 - 1 / 2) * posPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω) +
            (1 / 2) * negPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω)) ∂P := by
    intro c₀ c hf
    have hZ_eval : ∀ (b₀ : ℝ) (b : Fin 1 → ℝ) (hb : MemLp (fun ω ↦ affineFn b₀ b (Xvec ω)) 1 P),
        ∫ ω, ((1 - 1 / 2) * posPart ((regResidual P Y Xvec (affineFn b₀ b) hb) ω) +
            (1 / 2) * negPart ((regResidual P Y Xvec (affineFn b₀ b) hb) ω)) ∂P =
          (|0 - b₀| + |1 - (b₀ + b 0)| + |4 - (b₀ + 2 * b 0)|) / 6 := by
      intro b₀ b hb
      have hres_ae : ∀ ω : Fin 3,
          (regResidual P Y Xvec (affineFn b₀ b) hb) ω = ![0, 1, 4] ω - affineFn b₀ b (Xvec ω) :=
        fun ω ↦ by
          have h := (hP_ae_iff _ _).mp (regResidual_coeFn P Y Xvec (affineFn b₀ b) hb) ω
          rw [h, hY_val]
      simp_rw [hpin_half, hint_fn, hres_ae]
      simp [Xvec, affineFn_apply]
      ring_nf
    rw [hZ_eval c₀Star cStar hfStar, hZ_eval c₀ c hf]
    have hstar : |0 - c₀Star| + |1 - (c₀Star + cStar 0)| + |4 - (c₀Star + 2 * cStar 0)| = 1 := by
      simp [c₀Star, cStar]; norm_num
    rw [hstar]
    let r0 := 0 - c₀
    let r1 := 1 - (c₀ + c 0)
    let r2 := 4 - (c₀ + 2 * c 0)
    have hcomb : r0 - 2 * r1 + r2 = 2 := by dsimp only [r0, r1, r2]; ring
    have habs : (2 : ℝ) ≤ |r0| + 2 * |r1| + |r2| := by
      calc (2 : ℝ) = |r0 - 2 * r1 + r2| := by rw [hcomb]; norm_num
        _ ≤ |r0 - 2 * r1| + |r2| := abs_add_le _ _
        _ ≤ |r0| + |2 * r1| + |r2| := by linarith [abs_sub r0 (2 * r1)]
        _ = |r0| + 2 * |r1| + |r2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : 1 ≤ |r0| + |r1| + |r2| := by
      have h1 : |r0| + 2 * |r1| + |r2| ≤ 2 * (|r0| + |r1| + |r2|) := by
        linarith [abs_nonneg r0, abs_nonneg r2]
      linarith
    change 1 / 6 ≤ (|r0| + |r1| + |r2|) / 6
    linarith
  have hqr := (newsvendor_order_policy_iff_isQROptimal P Y Xvec (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) cStar hfStar).2.mp hmin
  have hXvec_meas : Measurable Xvec := measurable_from_top
  have hY_meas : Measurable (fun a ↦ Y a) := L1.measurable_coeFn Y
  have hXvec_inj : ∀ ω : Fin 3, Xvec ω = Xvec 1 ↔ ω = 1 := fun ω ↦ by
    fin_cases ω <;> simp [Xvec, funext_iff]
  have hmap1 : (P.map Xvec) {Xvec 1} ≠ 0 := by
    rw [Measure.map_apply hXvec_meas (measurableSet_singleton _)]
    have hpre : Xvec ⁻¹' {Xvec 1} = ({1} : Set (Fin 3)) := by ext ω; exact hXvec_inj ω
    rw [hpre]
    intro h0
    have hreal : P.real {1} = 0 := by simp [Measure.real, h0]
    rw [uniformOn_fin3_singleton_real] at hreal
    norm_num at hreal
  have hcond1 : ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec 1) = Measure.dirac 1 := by
    ext s hs
    rw [ProbabilityTheory.condDistrib_apply_of_ne_zero hXvec_meas hY_meas (Xvec 1) hmap1 s,
      Measure.map_apply hXvec_meas (measurableSet_singleton _),
      Measure.map_apply (hXvec_meas.prodMk hY_meas) ((measurableSet_singleton _).prod hs)]
    have hpre1 : Xvec ⁻¹' {Xvec 1} = ({1} : Set (Fin 3)) := by ext ω; exact hXvec_inj ω
    rw [hpre1]
    by_cases h1s : (1 : ℝ) ∈ s
    · have hpre2 : (fun a ↦ (Xvec a, Y a)) ⁻¹' ({Xvec 1} ×ˢ s) = ({1} : Set (Fin 3)) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hXvec_inj ω]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by rw [h, hY_val 1]; simpa using h1s⟩⟩
      have hP1_ne0 : P {1} ≠ 0 := by
        intro h0
        have hreal : P.real {1} = 0 := by simp [Measure.real, h0]
        rw [uniformOn_fin3_singleton_real] at hreal
        norm_num at hreal
      rw [hpre2, ENNReal.inv_mul_cancel hP1_ne0 (measure_ne_top P {1}),
        Measure.dirac_apply' _ hs, Set.indicator_of_mem h1s]
      rfl
    · have hpre2 : (fun a ↦ (Xvec a, Y a)) ⁻¹' ({Xvec 1} ×ˢ s) = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hXvec_inj ω,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, hy⟩
        rw [hY_val 1] at hy
        exact h1s (by simpa using hy)
      rw [hpre2, measure_empty, mul_zero, Measure.dirac_apply' _ hs,
        Set.indicator_of_notMem h1s]
  refine ⟨hqr, ?_, hcond1, fun hae ↦ ?_⟩
  · simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hmin
  · have hmem : affineFn c₀Star cStar (Xvec 1) ∈
        Set.Icc ((Measure.dirac (1 : ℝ)).quantile (1 - 1 / 2))
          ((Measure.dirac (1 : ℝ)).upperQuantile (1 - 1 / 2)) := by
      rw [← hcond1]
      by_contra hnot
      have hnull : P {1} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
        rw [Set.mem_singleton_iff] at hω
        rwa [hω]
      have hreal : P.real {1} = 0 := by simp [Measure.real, hnull]
      rw [uniformOn_fin3_singleton_real] at hreal
      norm_num at hreal
    have h2 : (2 : ℝ) ≤ (Measure.dirac (1 : ℝ)).upperQuantile (1 - 1 / 2) := by
      calc (2 : ℝ) = affineFn c₀Star cStar (Xvec 1) := by
            simp [c₀Star, cStar, Xvec, affineFn_apply]
        _ ≤ (Measure.dirac (1 : ℝ)).upperQuantile (1 - 1 / 2) := hmem.2
    rw [(Measure.dirac (1 : ℝ)).le_upperQuantile_iff (by norm_num) (by norm_num)] at h2
    have hdir : (Measure.dirac (1 : ℝ)).real (Set.Iio 2) = 1 := by
      rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Iio 2)]
      simp
    rw [hdir] at h2
    norm_num at h2

end NewsvendorNonrealizable

/-! ### Formalization Note 6: Corollary 4.2 Part 2 With Continuous Conditional Laws -/

section Corollary41Counterexample

private noncomputable def unifIccQuarter : Measure ℝ :=
  (2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))

private lemma unifIccQuarter_univ : unifIccQuarter Set.univ = 1 := by
  rw [unifIccQuarter, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    show (1 / 4 : ℝ) - (-1 / 4 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private noncomputable instance instIsProbabilityMeasureUnifIccQuarter :
    IsProbabilityMeasure unifIccQuarter :=
  ⟨unifIccQuarter_univ⟩

private lemma unifIccQuarter_integral_id : ∫ r : ℝ, r ∂unifIccQuarter = 0 := by
  rw [unifIccQuarter, integral_smul_measure, ENNReal.toReal_ofNat,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

private lemma unifIccQuarter_nullSingleton : NullSingletonClass unifIccQuarter := by
  refine ⟨fun x ↦ ?_⟩
  rw [unifIccQuarter, smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)

private lemma unifIccQuarter_ae_mem :
    ∀ᵐ r ∂unifIccQuarter, r ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
  rw [ae_iff, unifIccQuarter, smul_apply, smul_eq_mul,
    show {r : ℝ | ¬ r ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)} = (Set.Icc (-1 / 4 : ℝ) (1 / 4))ᶜ from rfl,
    Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty, mul_zero]

/-- **Counterexample to Corollary 4.2 Part 2 (`main.tex:1014-1018`)**:
On `Ω = Fin 3 × ℝ` with `P = uniformOn univ × unif([-1/4, 1/4])`, `X(ω) = ![ω.1]`, and
`Y(ω) = (ω.1)² + ω.2`:
1. Every conditional distribution `condDistrib Y X P x` is atomless (`NullSingletonClass`) for
   `P.map X`-a.e. `x`;
2. `f*(u) = -1 / 3 + 2 u₀` minimizes the SE regression error `bmqError P 0 Z_f` over `Lin(ℝ¹)`;
3. Yet `(P.map Z_{f*}) {0} = 0`, `l1Mean P Z_{f*} = 0`,
   `(1 / 24 : ℝ) ∈ varInterval P (1 / 3) Z_{f*}`, for every `α ∈ (0, 1)` with
   `0 ∈ varInterval P α Z_{f*}`, `varInterval P α Z_{f*} ≠ {0}`, and for *every* `α ∈ (0, 1)`,
   `f*(X)` fails to lie in `[q_α^-(Y | X), q_α^+(Y | X)]` a.s. (since
   `f*(![1]) = 5 / 3 > 5 / 4 ≥ q_α^+(Y | X = 1)` on `{1} × ℝ` of measure `1 / 3`). -/
theorem bmr_zero_nonrealizable_conditional_quantile_counterexample :
    let _ : MeasurableSpace (Fin 3 × ℝ) := Prod.instMeasurableSpace
    let P₁ : Measure (Fin 3) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))
    have _ : IsProbabilityMeasure P₁ :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let P₂ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 / 4 : ℝ) (1 / 4))
    have _ : IsProbabilityMeasure P₂ := ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
        show (1 / 4 : ℝ) - (-1 / 4 : ℝ) = 2⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
    let P : Measure (Fin 3 × ℝ) := P₁.prod P₂
    let Xvec : Fin 3 × ℝ → (Fin 1 → ℝ) := fun ω _ ↦ (ω.1 : ℝ)
    let fStar : (Fin 1 → ℝ) → ℝ := affineFn (-1 / 3) ![2]
    let Yfn : Fin 3 × ℝ → ℝ := fun ω ↦ (ω.1 : ℝ) ^ 2 + ω.2
    ∃ (hY : MemLp Yfn 1 P) (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P),
      let Y := hY.toLp Yfn
      let ZStar := regResidual P Y Xvec fStar hfStar
      isBMROptimal P Y Xvec (linClass 1) 0 fStar ∧
      (∀ᵐ x ∂(P.map Xvec),
        NullSingletonClass (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x)) ∧
      (P.map ZStar) {0} = 0 ∧
      l1Mean P ZStar = 0 ∧
      (1 / 24 : ℝ) ∈ varInterval P (1 / 3) ZStar ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, (0 : ℝ) ∈ varInterval P α ZStar →
        varInterval P α ZStar ≠ {0}) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, ¬ (∀ᵐ ω ∂P,
        fStar (Xvec ω) ∈ Set.Icc
          ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile α)
          ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).upperQuantile α))) := by
  intro mProd P₁ hProb1 P₂ hProb2 P Xvec fStar Yfn
  have hP₂_eq : P₂ = unifIccQuarter := rfl
  have hXvec_meas : Measurable Xvec := measurable_pi_iff.mpr fun _ ↦
    (measurable_from_top : Measurable (fun a : Fin 3 ↦ (a : ℝ))).comp measurable_fst
  have hX_bdd : ∀ j : Fin 1, ∀ᵐ ω ∂P, ‖Xvec ω j‖ ≤ (2 : ℝ) := fun j ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Xvec]
      have hlt : (ω.1 : ℕ) < 3 := ω.1.isLt
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.le_of_lt_succ (by omega : (ω.1 : ℕ) < 3))
  have hX_meas : ∀ j : Fin 1, AEStronglyMeasurable (fun ω ↦ Xvec ω j) P := fun j ↦
    ((measurable_pi_iff.mp hXvec_meas) j).aestronglyMeasurable
  have hX : ∀ j : Fin 1, MemLp (fun ω ↦ Xvec ω j) 1 P := fun j ↦
    MemLp.of_bound (hX_meas j) 2 (hX_bdd j)
  have hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P := memLp_affineFn P hX (-1 / 3) ![2]
  have hε_ae_mem : ∀ᵐ ω ∂P, ω.2 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
    rw [ae_iff]
    have hpre : {ω : Fin 3 × ℝ | ¬ ω.2 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)} =
        Set.univ ×ˢ {r : ℝ | ¬ r ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)} := by
      ext ω; simp
    rw [hpre, Measure.prod_prod, hP₂_eq, ae_iff.mp unifIccQuarter_ae_mem, mul_zero]
  have hε_bdd : ∀ᵐ ω ∂P, ‖ω.2‖ ≤ (1 / 4 : ℝ) :=
    hε_ae_mem.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hε_mem1 : MemLp (fun ω : Fin 3 × ℝ ↦ ω.2) 1 P :=
    MemLp.of_bound measurable_snd.aestronglyMeasurable (1 / 4) hε_bdd
  have hsq_bdd : ∀ᵐ ω ∂P, ‖(ω.1 : ℝ) ^ 2‖ ≤ (4 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hlt : (ω.1 : ℕ) < 3 := ω.1.isLt
      have hle2 : (ω.1 : ℝ) ≤ 2 := by exact_mod_cast (by omega : (ω.1 : ℕ) ≤ 2)
      have hge0 : (0 : ℝ) ≤ (ω.1 : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hsq_mem1 : MemLp (fun ω : Fin 3 × ℝ ↦ (ω.1 : ℝ) ^ 2) 1 P :=
    MemLp.of_bound ((measurable_from_top :
      Measurable (fun a : Fin 3 ↦ (a : ℝ) ^ 2)).comp measurable_fst).aestronglyMeasurable 4 hsq_bdd
  have hYfn_mem : MemLp Yfn 1 P := hsq_mem1.add hε_mem1
  let Y : Lp ℝ 1 P := hYfn_mem.toLp Yfn
  let ZStar := regResidual P Y Xvec fStar hfStar
  have hY_ae : (fun a ↦ Y a) =ᵐ[P] Yfn := hYfn_mem.coeFn_toLp
  have hg_eval : ∀ (c₀ : ℝ) (c : Fin 1 → ℝ)
      (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      let g : Fin 3 → ℝ := fun i ↦ (i : ℝ) ^ 2 - (c₀ + c 0 * (i : ℝ))
      (regResidual P Y Xvec (affineFn c₀ c) hf : Fin 3 × ℝ → ℝ) =ᵐ[P]
        fun ω ↦ g ω.1 + ω.2 := fun c₀ c hf ↦ by
    filter_upwards [regResidual_coeFn P Y Xvec (affineFn c₀ c) hf, hY_ae] with ω hr hy
    rw [hr, hy]
    simp only [Yfn, Xvec, affineFn_apply, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton]
    ring
  have hint_prod_eval : ∀ (φ : Fin 3 × ℝ → ℝ), Integrable φ P →
      ∫ ω, φ ω ∂P = (∑ i : Fin 3, ∫ r : ℝ, φ (i, r) ∂unifIccQuarter) / 3 := fun φ hφ ↦ by
    rw [integral_prod φ hφ, integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    simp only [P₁, uniformOn_fin3_singleton_real, smul_eq_mul, Fin.sum_univ_three, hP₂_eq]
    ring
  have hid_int : Integrable (fun r : ℝ ↦ r) unifIccQuarter :=
    memLp_one_iff_integrable.mp (MemLp.of_bound measurable_id.aestronglyMeasurable (1 / 4)
      (unifIccQuarter_ae_mem.mono fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩))
  have hmean_eval : ∀ (c₀ : ℝ) (c : Fin 1 → ℝ)
      (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      let g : Fin 3 → ℝ := fun i ↦ (i : ℝ) ^ 2 - (c₀ + c 0 * (i : ℝ))
      l1Mean P (regResidual P Y Xvec (affineFn c₀ c) hf) = (g 0 + g 1 + g 2) / 3 := by
    intro c₀ c hf g
    have hae := hg_eval c₀ c hf
    have hint_g : Integrable (fun ω : Fin 3 × ℝ ↦ g ω.1 + ω.2) P :=
      (L1.integrable_coeFn (regResidual P Y Xvec (affineFn c₀ c) hf)).congr hae
    rw [l1Mean_apply, integral_congr_ae hae, hint_prod_eval _ hint_g]
    have hfib : ∀ i : Fin 3, ∫ r : ℝ, (g i + r) ∂unifIccQuarter = g i := fun i ↦ by
      rw [integral_add (integrable_const (g i)) hid_int, integral_const, probReal_univ, one_smul,
        unifIccQuarter_integral_id, add_zero]
    rw [Fin.sum_univ_three, hfib 0, hfib 1, hfib 2]
  have hnorm_eq_abs : ∀ Z : Lp ℝ 1 P, ‖Z‖ = ∫ ω, |Z ω| ∂P := fun Z ↦ by
    have hpt : ∀ ω : Fin 3 × ℝ, posPart (Z ω) + negPart (Z ω) = |Z ω| := fun ω ↦ by
      rw [posPart_apply, negPart_apply]
      rcases le_total (Z ω) 0 with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h]; ring
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h]; ring
    rw [l1Norm_eq_posPart_add_negPart, l1PosPartMean_apply, l1NegPartMean_apply,
      ← integral_add (integrable_posPart_coeFn P Z) (integrable_negPart_coeFn P Z)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hpt ω)
  have hZStar_ae : (ZStar : Fin 3 × ℝ → ℝ) =ᵐ[P]
      fun ω ↦ (if ω.1 = 1 then (-2 / 3 : ℝ) else 1 / 3) + ω.2 := by
    filter_upwards [hg_eval (-1 / 3) ![2] hfStar] with ω hω
    rw [hω]
    rcases fin3_eq ω.1 with h | h | h <;> simp [h] <;> norm_num
  have hmeanStar : l1Mean P ZStar = 0 := by
    rw [hmean_eval (-1 / 3) ![2] hfStar]
    simp; norm_num
  have hnormStar : ‖ZStar‖ = 4 / 9 := by
    rw [hnorm_eq_abs, integral_congr_ae (hZStar_ae.mono fun ω hω ↦ by rw [hω])]
    have hint_a : Integrable (fun ω : Fin 3 × ℝ ↦
        |(if ω.1 = 1 then (-2 / 3 : ℝ) else 1 / 3) + ω.2|) P :=
      (L1.integrable_coeFn ZStar).norm.congr (hZStar_ae.mono fun ω hω ↦ by
        dsimp only; rw [Real.norm_eq_abs, hω])
    rw [hint_prod_eval _ hint_a, Fin.sum_univ_three]
    have hi0 : ∫ r : ℝ, |((if (0 : Fin 3) = 1 then (-2 / 3 : ℝ) else 1 / 3) + r)|
        ∂unifIccQuarter = 1 / 3 := by
      have hae : (fun r : ℝ ↦
          |((if (0 : Fin 3) = 1 then (-2 / 3 : ℝ) else 1 / 3) + r)|) =ᵐ[unifIccQuarter]
          fun r ↦ 1 / 3 + r :=
        unifIccQuarter_ae_mem.mono fun r hr ↦ by
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          exact abs_of_nonneg (by linarith [hr.1])
      rw [integral_congr_ae hae, integral_add (integrable_const _) hid_int, integral_const,
        probReal_univ, one_smul, unifIccQuarter_integral_id, add_zero]
    have hi1 : ∫ r : ℝ, |((if (1 : Fin 3) = 1 then (-2 / 3 : ℝ) else 1 / 3) + r)|
        ∂unifIccQuarter = 2 / 3 := by
      have hae : (fun r : ℝ ↦
          |((if (1 : Fin 3) = 1 then (-2 / 3 : ℝ) else 1 / 3) + r)|) =ᵐ[unifIccQuarter]
          fun r ↦ 2 / 3 - r :=
        unifIccQuarter_ae_mem.mono fun r hr ↦ by
          simp only [Fin.isValue, ↓reduceIte]
          rw [abs_of_nonpos (by linarith [hr.2])]
          ring
      rw [integral_congr_ae hae, integral_sub (integrable_const _) hid_int, integral_const,
        probReal_univ, one_smul, unifIccQuarter_integral_id, sub_zero]
    have hi2 : ∫ r : ℝ, |((if (2 : Fin 3) = 1 then (-2 / 3 : ℝ) else 1 / 3) + r)|
        ∂unifIccQuarter = 1 / 3 := by
      have hae : (fun r : ℝ ↦
          |((if (2 : Fin 3) = 1 then (-2 / 3 : ℝ) else 1 / 3) + r)|) =ᵐ[unifIccQuarter]
          fun r ↦ 1 / 3 + r :=
        unifIccQuarter_ae_mem.mono fun r hr ↦ by
          simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          exact abs_of_nonneg (by linarith [hr.1])
      rw [integral_congr_ae hae, integral_add (integrable_const _) hid_int, integral_const,
        probReal_univ, one_smul, unifIccQuarter_integral_id, add_zero]
    rw [hi0, hi1, hi2]
    norm_num
  have hbmr : isBMROptimal P Y Xvec (linClass 1) 0 fStar := by
    refine (bmr_zero_iff_unbiased_l1 P Y Xvec (linClass 1)
      (linClass_closed_add_const 1) fStar).mpr
      ⟨affineFn_mem_linClass (-1 / 3) ![2], hfStar, hmeanStar, fun f hfMem hf hmean_f ↦ ?_⟩
    obtain ⟨c₀, c, rfl⟩ := mem_linClass_iff.mp hfMem
    let g : Fin 3 → ℝ := fun i ↦ (i : ℝ) ^ 2 - (c₀ + c 0 * (i : ℝ))
    have hmean_0 : (g 0 + g 1 + g 2) / 3 = 0 := by
      rw [← hmean_eval c₀ c hf, hmean_f]
    have hquad : g 0 - 2 * g 1 + g 2 = 2 := by
      dsimp only [g]; simp; ring
    have hg1 : g 1 = -2 / 3 := by linarith
    have hg02 : g 0 + g 2 = 2 / 3 := by linarith
    have hnorm_f : ‖regResidual P Y Xvec (affineFn c₀ c) hf‖ =
        (∑ i : Fin 3, ∫ r : ℝ, |g i + r| ∂unifIccQuarter) / 3 := by
      rw [hnorm_eq_abs]
      have hae := hg_eval c₀ c hf
      have hint_a : Integrable (fun ω : Fin 3 × ℝ ↦ |g ω.1 + ω.2|) P :=
        (L1.integrable_coeFn (regResidual P Y Xvec (affineFn c₀ c) hf)).norm.congr
          (hae.mono fun ω hω ↦ by dsimp only; rw [Real.norm_eq_abs, hω])
      rw [integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω]), hint_prod_eval _ hint_a]
    have hlb : ∀ i : Fin 3, |g i| ≤ ∫ r : ℝ, |g i + r| ∂unifIccQuarter := fun i ↦ by
      have hint_i : ∫ r : ℝ, (g i + r) ∂unifIccQuarter = g i := by
        rw [integral_add (integrable_const (g i)) hid_int, integral_const, probReal_univ, one_smul,
          unifIccQuarter_integral_id, add_zero]
      calc |g i| = |∫ r : ℝ, (g i + r) ∂unifIccQuarter| := by rw [hint_i]
        _ ≤ ∫ r : ℝ, |g i + r| ∂unifIccQuarter := abs_integral_le_integral_abs
    rw [hnormStar, hnorm_f, Fin.sum_univ_three]
    have h02 : 2 / 3 ≤ |g 0| + |g 2| := by
      calc (2 / 3 : ℝ) = |g 0 + g 2| := by rw [hg02]; norm_num
        _ ≤ |g 0| + |g 2| := abs_add_le _ _
    have h1 : |g 1| = 2 / 3 := by rw [hg1]; norm_num
    linarith [hlb 0, hlb 1, hlb 2]
  have hYfn_meas : Measurable Yfn :=
    ((measurable_from_top : Measurable (fun a : Fin 3 ↦ (a : ℝ) ^ 2)).comp
      measurable_fst).add measurable_snd
  have hcond_congr : ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P =
      ProbabilityTheory.condDistrib Yfn Xvec P :=
    ProbabilityTheory.condDistrib_congr_left hY_ae
  have hfin3 : ∀ i : Fin 3, P₁ {i} = (1 / 3 : ℝ≥0∞) := fun i ↦ by
    have hr : P₁.real {i} = 1 / 3 := uniformOn_fin3_singleton_real i
    rw [Measure.real] at hr
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by norm_num : (1 / 3 : ℝ≥0∞) ≠ ⊤),
      hr]
    norm_num
  have hXvec_eq_iff : ∀ (i : Fin 3) (ω : Fin 3 × ℝ), Xvec ω = ![(i : ℝ)] ↔ ω.1 = i := fun i ω ↦ by
    simp only [Xvec, funext_iff, Fin.forall_fin_one, Matrix.cons_val_fin_one]
    exact ⟨fun h ↦ Fin.ext (Nat.cast_injective (R := ℝ) h), fun h ↦ by rw [h]⟩
  have hmap_i : ∀ i : Fin 3, (P.map Xvec) {![(i : ℝ)]} = 1 / 3 := fun i ↦ by
    rw [Measure.map_apply hXvec_meas (measurableSet_singleton _)]
    have hpre : Xvec ⁻¹' {![(i : ℝ)]} = ({i} : Set (Fin 3)) ×ˢ Set.univ := by
      ext ω; simp [hXvec_eq_iff i ω]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one, hfin3 i]
  have hcond_i : ∀ i : Fin 3,
      ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P ![(i : ℝ)] =
        unifIccQuarter.map (fun r : ℝ ↦ (i : ℝ) ^ 2 + r) := fun i ↦ by
    rw [hcond_congr]
    ext s hs
    rw [ProbabilityTheory.condDistrib_apply_of_ne_zero hXvec_meas hYfn_meas ![(i : ℝ)]
        (by rw [hmap_i i]; norm_num) s,
      hmap_i i, Measure.map_apply (hXvec_meas.prodMk hYfn_meas)
        ((measurableSet_singleton _).prod hs),
      Measure.map_apply (measurable_const_add ((i : ℝ) ^ 2)) hs]
    have hpre : (fun a ↦ (Xvec a, Yfn a)) ⁻¹' ({![(i : ℝ)]} ×ˢ s) =
        ({i} : Set (Fin 3)) ×ˢ ((fun r : ℝ ↦ (i : ℝ) ^ 2 + r) ⁻¹' s) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hXvec_eq_iff i ω, Yfn]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [h1] at h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [h1]⟩⟩
    rw [hpre, Measure.prod_prod, hfin3 i, hP₂_eq, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hsupp : ∀ᵐ x ∂(P.map Xvec), x = ![0] ∨ x = ![1] ∨ x = ![2] := by
    rw [ae_iff, Measure.map_apply hXvec_meas (by
      exact ((measurableSet_singleton ![0]).union
        ((measurableSet_singleton ![1]).union (measurableSet_singleton ![2]))).compl)]
    have hpre : Xvec ⁻¹' {x | ¬ (x = ![0] ∨ x = ![1] ∨ x = ![2])} = ∅ := by
      ext ω
      rcases fin3_eq ω.1 with h | h | h <;> simp [Xvec, h, funext_iff]
    rw [hpre, measure_empty]
  have hnoAtoms_cond : ∀ᵐ x ∂(P.map Xvec),
      NullSingletonClass (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x) := by
    filter_upwards [hsupp] with x hx
    have hno_shift : ∀ c : ℝ,
        NullSingletonClass (unifIccQuarter.map (fun r : ℝ ↦ c + r)) := fun c ↦ ⟨fun y ↦ by
      rw [Measure.map_apply (measurable_const_add c) (measurableSet_singleton y)]
      have hpre : (fun r : ℝ ↦ c + r) ⁻¹' {y} = {y - c} := by
        ext r; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hpre]
      exact unifIccQuarter_nullSingleton.measure_singleton (y - c)⟩
    rcases hx with rfl | rfl | rfl
    · rw [show ![(0 : ℝ)] = ![((0 : Fin 3) : ℝ)] by simp, hcond_i 0]; exact hno_shift _
    · rw [show ![(1 : ℝ)] = ![((1 : Fin 3) : ℝ)] by simp, hcond_i 1]; exact hno_shift _
    · rw [show ![(2 : ℝ)] = ![((2 : Fin 3) : ℝ)] by simp, hcond_i 2]; exact hno_shift _
  have hZStar_split : ∀ t : ℝ, t ∈ Set.Ioo (-5 / 12 : ℝ) (1 / 12) →
      (P.real {ω | ZStar ω < t} = 1 / 3 ∧ P.real {ω | ZStar ω ≤ t} = 1 / 3) := by
    intro t ht
    have hlt_ae : ({ω : Fin 3 × ℝ | ZStar ω < t} : Set (Fin 3 × ℝ)) =ᵐ[P]
        (({1} : Set (Fin 3)) ×ˢ Set.univ) := by
      filter_upwards [hZStar_ae, hε_ae_mem] with ω hZ hε
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, hZ]
      rcases fin3_eq ω.1 with h | h | h <;> simp [h] <;>
        [linarith [hε.1, ht.2]; linarith [hε.2, ht.1]; linarith [hε.1, ht.2]]
    have hle_ae : ({ω : Fin 3 × ℝ | ZStar ω ≤ t} : Set (Fin 3 × ℝ)) =ᵐ[P]
        (({1} : Set (Fin 3)) ×ˢ Set.univ) := by
      filter_upwards [hZStar_ae, hε_ae_mem] with ω hZ hε
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, hZ]
      rcases fin3_eq ω.1 with h | h | h <;> simp [h] <;>
        [linarith [hε.1, ht.2]; linarith [hε.2, ht.1]; linarith [hε.1, ht.2]]
    have hprod_real : P.real (({1} : Set (Fin 3)) ×ˢ Set.univ) = 1 / 3 := by
      rw [Measure.real, Measure.prod_prod, measure_univ, mul_one, hfin3 1]
      norm_num
    exact ⟨(measureReal_congr hlt_ae).trans hprod_real, (measureReal_congr hle_ae).trans hprod_real⟩
  have hnoAtom0 : (P.map ZStar) {0} = 0 := by
    rw [Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn ZStar) (measurableSet_singleton 0)]
    have hae_ne : ∀ᵐ ω ∂P, ZStar ω ≠ 0 := by
      filter_upwards [hZStar_ae, hε_ae_mem] with ω hZ hε
      rw [hZ]
      split_ifs <;> linarith [hε.1, hε.2]
    convert ae_iff.mp hae_ne using 2
    ext ω; simp
  have h124_mem : (1 / 24 : ℝ) ∈ varInterval P (1 / 3) ZStar := by
    rw [mem_varInterval_iff_mem_Icc_real P ⟨by norm_num, by norm_num⟩ ZStar (1 / 24)]
    have hs := hZStar_split (1 / 24) ⟨by norm_num, by norm_num⟩
    rw [hs.1, hs.2]
    exact ⟨le_rfl, le_rfl⟩
  have hne_sing : ∀ α ∈ Set.Ioo (0 : ℝ) 1, (0 : ℝ) ∈ varInterval P α ZStar →
      varInterval P α ZStar ≠ {0} := by
    intro α hα h0 hsing
    have hIcc := (mem_varInterval_iff_mem_Icc_real P hα ZStar 0).mp h0
    have hs := hZStar_split 0 ⟨by norm_num, by norm_num⟩
    rw [hs.1, hs.2] at hIcc
    have hα_eq : α = 1 / 3 := le_antisymm hIcc.2 hIcc.1
    rw [← hα_eq, hsing, Set.mem_singleton_iff] at h124_mem
    norm_num at h124_mem
  refine ⟨hYfn_mem, hfStar, hbmr, hnoAtoms_cond, hnoAtom0, hmeanStar, h124_mem, hne_sing,
    fun α hα hae ↦ ?_⟩
  have hmem0 : fStar ![(1 : ℝ)] ∉ Set.Icc
      ((unifIccQuarter.map (fun r : ℝ ↦ (1 : ℝ) ^ 2 + r)).quantile α)
      ((unifIccQuarter.map (fun r : ℝ ↦ (1 : ℝ) ^ 2 + r)).upperQuantile α) := by
    intro hmem
    have h43 : (4 / 3 : ℝ) ≤
        (unifIccQuarter.map (fun r : ℝ ↦ (1 : ℝ) ^ 2 + r)).upperQuantile α := by
      have hf1 : fStar ![(1 : ℝ)] = 5 / 3 := by simp [fStar, affineFn_apply]; norm_num
      calc (4 / 3 : ℝ) ≤ fStar ![(1 : ℝ)] := by rw [hf1]; norm_num
        _ ≤ (unifIccQuarter.map (fun r : ℝ ↦ (1 : ℝ) ^ 2 + r)).upperQuantile α := hmem.2
    rw [(unifIccQuarter.map (fun r : ℝ ↦ (1 : ℝ) ^ 2 + r)).le_upperQuantile_iff hα.1 hα.2,
      Measure.real, Measure.map_apply (measurable_const_add ((1 : ℝ) ^ 2)) measurableSet_Iio] at h43
    have hsub : Set.Icc (-1 / 4 : ℝ) (1 / 4) ⊆
        (fun r : ℝ ↦ (1 : ℝ) ^ 2 + r) ⁻¹' Set.Iio (4 / 3) := fun r hr ↦ by
      simp only [Set.mem_preimage, Set.mem_Iio]; linarith [hr.2]
    have hmeas1 :
        unifIccQuarter ((fun r : ℝ ↦ (1 : ℝ) ^ 2 + r) ⁻¹' Set.Iio (4 / 3)) = 1 := by
      refine le_antisymm prob_le_one ?_
      have hIcc : unifIccQuarter (Set.Icc (-1 / 4 : ℝ) (1 / 4)) = 1 := by
        rw [unifIccQuarter, smul_apply, smul_eq_mul, Measure.restrict_apply_self, Real.volume_Icc,
          show (1 / 4 : ℝ) - (-1 / 4 : ℝ) = 2⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      exact hIcc.symm.trans_le (measure_mono hsub)
    rw [hmeas1, ENNReal.toReal_one] at h43
    linarith [hα.2]
  have hsub_bad : (({1} : Set (Fin 3)) ×ˢ Set.univ : Set (Fin 3 × ℝ)) ⊆
      {ω : Fin 3 × ℝ | ¬ (fStar (Xvec ω) ∈ Set.Icc
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile α)
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).upperQuantile α))} := by
    rintro ⟨a, r⟩ ⟨ha, _⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have hX1 : Xvec (1, r) = ![(1 : ℝ)] := by
      ext j; fin_cases j; simp [Xvec]
    have hcond1' : ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P ![(1 : ℝ)] =
        unifIccQuarter.map (fun r : ℝ ↦ (1 : ℝ) ^ 2 + r) := by
      simpa using hcond_i 1
    change fStar (Xvec (1, r)) ∉ _
    rw [hX1, hcond1']
    exact hmem0
  have hnull : P (({1} : Set (Fin 3)) ×ˢ Set.univ) = 0 :=
    measure_mono_null hsub_bad (ae_iff.mp hae)
  rw [Measure.prod_prod, measure_univ, mul_one, hfin3 1] at hnull
  norm_num at hnull

end Corollary41Counterexample

/-! ### Note 7: Corollary 4.4 Under Continuous Joint Distribution With Flat Residual CDF -/

section Corollary42Counterexample

private noncomputable def unifIcc01 : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma unifIcc01_univ : unifIcc01 Set.univ = 1 := by
  rw [unifIcc01, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private noncomputable instance instIsProbabilityMeasureUnifIcc01 :
    IsProbabilityMeasure unifIcc01 :=
  ⟨unifIcc01_univ⟩

private noncomputable def bimodalUnif : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2)

private lemma bimodalUnif_univ : bimodalUnif Set.univ = 1 := by
  have hdisj : Disjoint (Set.Icc (-2 : ℝ) (-1)) (Set.Icc (1 : ℝ) 2) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [bimodalUnif, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable instance instIsProbabilityMeasureBimodalUnif :
    IsProbabilityMeasure bimodalUnif :=
  ⟨bimodalUnif_univ⟩

private lemma bimodalUnif_integral_id : ∫ r : ℝ, r ∂bimodalUnif = 0 := by
  have hdisj : Disjoint (Set.Icc (-2 : ℝ) (-1)) (Set.Icc (1 : ℝ) 2) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hi1 : IntegrableOn (fun r : ℝ ↦ r) (Set.Icc (-2 : ℝ) (-1)) volume :=
    continuous_id.continuousOn.integrableOn_Icc
  have hi2 : IntegrableOn (fun r : ℝ ↦ r) (Set.Icc (1 : ℝ) 2) volume :=
    continuous_id.continuousOn.integrableOn_Icc
  have h12 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [bimodalUnif, integral_smul_measure, h12,
    setIntegral_union hdisj measurableSet_Icc hi1 hi2,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num), integral_id, integral_id]
  norm_num

private lemma bimodalUnif_ae_mem :
    ∀ᵐ r ∂bimodalUnif, r ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2 := by
  rw [ae_iff, bimodalUnif, smul_apply, smul_eq_mul,
    show {r : ℝ | ¬ r ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2} =
      (Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2)ᶜ from rfl,
    Measure.restrict_apply (measurableSet_Icc.union measurableSet_Icc).compl,
    Set.compl_inter_self, measure_empty, mul_zero]

/-- **Counterexample to Corollary 4.4 (`main.tex:1124`)**:
On `Ω = ℝ × ℝ` with `P = unif([0, 1]) × unif([-2, -1] ∪ [1, 2])`, `X(ω) = ![ω.1]`,
`ε(ω) = ω.2`, `f*(u) = u₀`, and `Y = X₁ + ε`:
1. All hypotheses of `three_regressions_chain` and `three_regressions_chain_of_noAtoms` hold:
   `f* ∈ Lin(ℝ¹)`, `ε ⟂ᵢ X`, `𝔼[ε] = 0`, `Z_{f*} ∈ L²`, and `(P.map Z_{f*}) {0} = 0`;
2. The joint distribution `P.map (fun ω ↦ (Y ω, Xvec ω 0))` is absolutely continuous wrt
   Lebesgue measure `volume.prod volume` (hence `(Y, X)` has a genuine continuous joint density,
   and both `P.map (fun ω ↦ (Y ω, Xvec ω))` and `P.map Z_{f*}` have `NullSingletonClass`, with
   `P.map Z_{f*} ≪ volume`);
3. Yet `α* = ℙ(Z_{f*} ≤ 0) = 1 / 2` satisfies `1 / 2 ∈ varInterval P (1 / 2) Z_{f*}`, so
   `varInterval P (1 / 2) Z_{f*} ≠ {0}` (in fact `VaR_{1/2}(Z_{f*}) = [-1, 1]`), refuting the claim
   in `main.tex:1124` that continuous joint distribution alone forces `VaR_{α*}(Z_{f*}) = {0}`. -/
theorem three_regressions_flat_cdf_counterexample :
    let _ : MeasurableSpace (ℝ × ℝ) := Prod.instMeasurableSpace
    let P₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P₂ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2)
    have _ : IsProbabilityMeasure P₁ := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
    have _ : IsProbabilityMeasure P₂ := ⟨by
      have hdisj : Disjoint (Set.Icc (-2 : ℝ) (-1)) (Set.Icc (1 : ℝ) 2) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
      norm_num
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
    let P : Measure (ℝ × ℝ) := P₁.prod P₂
    let Xvec : ℝ × ℝ → (Fin 1 → ℝ) := fun ω _ ↦ ω.1
    let fStar : (Fin 1 → ℝ) → ℝ := affineFn 0 ![1]
    ∃ (hε : MemLp (fun ω : ℝ × ℝ ↦ ω.2) 1 P)
      (hY : MemLp (fun ω : ℝ × ℝ ↦ fStar (Xvec ω) + ω.2) 1 P)
      (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P),
      let ε := hε.toLp (fun ω : ℝ × ℝ ↦ ω.2)
      let Y := hY.toLp (fun ω : ℝ × ℝ ↦ fStar (Xvec ω) + ω.2)
      let ZStar := regResidual P Y Xvec fStar hfStar
      fStar ∈ linClass 1 ∧
      (∀ j : Fin 1, MemLp (fun ω ↦ Xvec ω j) 1 P) ∧
      ProbabilityTheory.IndepFun ε Xvec P ∧
      l1Mean P ε = 0 ∧
      MemLp ZStar 2 P ∧
      (P.map (fun ω ↦ (Y ω, Xvec ω 0))) ≪ volume.prod volume ∧
      NullSingletonClass (P.map (fun ω ↦ (Y ω, Xvec ω))) ∧
      (P.map ZStar) ≪ volume ∧
      NullSingletonClass (P.map ZStar) ∧
      P.real {ω | ZStar ω ≤ 0} = 1 / 2 ∧
      (1 / 2 : ℝ) ∈ varInterval P (1 / 2) ZStar ∧
      varInterval P (1 / 2) ZStar ≠ {0} := by
  intro mProd P₁ P₂ hProb1 hProb2 P Xvec fStar
  have hP₁_eq : P₁ = unifIcc01 := rfl
  have hP₂_eq : P₂ = bimodalUnif := rfl
  have hXvec_meas : Measurable Xvec := measurable_pi_iff.mpr fun _ ↦ measurable_fst
  have hX_ae_mem : ∀ᵐ ω ∂P, ω.1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : ∀ᵐ x ∂unifIcc01, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff, unifIcc01,
        show {x : ℝ | ¬ x ∈ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
        Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
    rw [ae_iff]
    have hpre : {ω : ℝ × ℝ | ¬ ω.1 ∈ Set.Icc (0 : ℝ) 1} =
        {x : ℝ | ¬ x ∈ Set.Icc (0 : ℝ) 1} ×ˢ Set.univ := by
      ext ω; simp
    rw [hpre, Measure.prod_prod, hP₁_eq, ae_iff.mp h1, zero_mul]
  have hX : ∀ j : Fin 1, MemLp (fun ω ↦ Xvec ω j) 1 P := fun j ↦
    MemLp.of_bound measurable_fst.aestronglyMeasurable 1 (hX_ae_mem.mono fun ω hω ↦ by
      dsimp only [Xvec]; rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hε_ae_mem : ∀ᵐ ω ∂P, ω.2 ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2 := by
    rw [ae_iff]
    have hpre : {ω : ℝ × ℝ | ¬ ω.2 ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2} =
        Set.univ ×ˢ {r : ℝ | ¬ r ∈ Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2} := by
      ext ω; simp
    rw [hpre, Measure.prod_prod, hP₂_eq, ae_iff.mp bimodalUnif_ae_mem, mul_zero]
  have hε_bdd : ∀ᵐ ω ∂P, ‖ω.2‖ ≤ (2 : ℝ) :=
    hε_ae_mem.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      rcases hω with h | h <;> constructor <;> linarith [h.1, h.2]
  have hε_mem1 : MemLp (fun ω : ℝ × ℝ ↦ ω.2) 1 P :=
    MemLp.of_bound measurable_snd.aestronglyMeasurable 2 hε_bdd
  have hε_mem2 : MemLp (fun ω : ℝ × ℝ ↦ ω.2) 2 P :=
    MemLp.of_bound measurable_snd.aestronglyMeasurable 2 hε_bdd
  have hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P := memLp_affineFn P hX 0 ![1]
  have hYfn_mem : MemLp (fun ω : ℝ × ℝ ↦ fStar (Xvec ω) + ω.2) 1 P := hfStar.add hε_mem1
  let ε := hε_mem1.toLp (fun ω : ℝ × ℝ ↦ ω.2)
  let Y := hYfn_mem.toLp (fun ω : ℝ × ℝ ↦ fStar (Xvec ω) + ω.2)
  let ZStar := regResidual P Y Xvec fStar hfStar
  have hε_ae : (ε : ℝ × ℝ → ℝ) =ᵐ[P] fun ω ↦ ω.2 := hε_mem1.coeFn_toLp
  have hY_ae : (Y : ℝ × ℝ → ℝ) =ᵐ[P] fun ω ↦ fStar (Xvec ω) + ω.2 := hYfn_mem.coeFn_toLp
  have hY_ae' : (Y : ℝ × ℝ → ℝ) =ᵐ[P] fun ω ↦ ω.1 + ω.2 :=
    hY_ae.mono fun ω hω ↦ by simpa [fStar, affineFn_apply, Xvec] using hω
  have hres_eq_ε : ZStar = ε := by
    rw [Lp.ext_iff]
    filter_upwards [regResidual_coeFn P Y Xvec fStar hfStar, hY_ae, hε_ae] with ω h1 h2 h3
    rw [h1, h2, h3]; ring
  have hindep : ProbabilityTheory.IndepFun ε Xvec P := by
    have hm1 : Measurable (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hid : ProbabilityTheory.IndepFun (fun ω : ℝ × ℝ ↦ ω.2) Xvec P :=
      (ProbabilityTheory.indepFun_prod hm1 measurable_id).symm
    exact hid.congr hε_ae.symm Filter.EventuallyEq.rfl
  have hmean : l1Mean P ε = 0 := by
    rw [l1Mean_apply, integral_congr_ae hε_ae,
      integral_prod _ (memLp_one_iff_integrable.mp hε_mem1)]
    simp_rw [hP₂_eq, bimodalUnif_integral_id, integral_zero]
  have h2Star : MemLp ZStar 2 P := by
    refine hε_mem2.ae_eq ?_
    filter_upwards [regResidual_coeFn P Y Xvec fStar hfStar, hY_ae] with ω h1 h2
    rw [h1, h2]; ring
  have hmap_ZStar : P.map ZStar = bimodalUnif := by
    rw [hres_eq_ε, Measure.map_congr hε_ae]
    dsimp only [P]
    rw [hP₂_eq]
    exact Measure.map_snd_prod (μ := unifIcc01) (ν := bimodalUnif) |>.trans (by
      rw [measure_univ, one_smul])
  have hZStar_ac : (P.map ZStar) ≪ volume := by
    rw [hmap_ZStar]
    intro s hs0
    rw [bimodalUnif, smul_apply, smul_eq_mul]
    have hrest : volume.restrict (Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2) s = 0 :=
      le_antisymm ((Measure.restrict_le_self s).trans hs0.le) bot_le
    rw [hrest, mul_zero]
  have hZStar_noAtoms : NullSingletonClass (P.map ZStar) :=
    ⟨fun x ↦ hZStar_ac Real.volume_singleton⟩
  have hjoint_ac : (P.map (fun ω ↦ (Y ω, Xvec ω 0))) ≪ volume.prod volume := by
    have hmap_eq : P.map (fun ω ↦ (Y ω, Xvec ω 0)) =
        P.map (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1)) := by
      refine Measure.map_congr ?_
      filter_upwards [hY_ae'] with ω hω
      simp only [hω, Xvec]
    rw [hmap_eq]
    intro s hs0
    obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null hs0
    have hsymm : ∫⁻ x : ℝ, volume ((fun y : ℝ ↦ (y, x)) ⁻¹' t) ∂volume = 0 := by
      rw [← Measure.prod_apply_symm ht_meas, ht0]
    have hmeas_sec : Measurable fun x : ℝ ↦ volume ((fun y : ℝ ↦ (y, x)) ⁻¹' t) :=
      measurable_measure_prodMk_right ht_meas
    have hae_vol : ∀ᵐ x ∂volume, volume ((fun y : ℝ ↦ (y, x)) ⁻¹' t) = 0 :=
      (lintegral_eq_zero_iff hmeas_sec).mp hsymm
    have hae_P1 : ∀ᵐ x ∂P₁, volume ((fun y : ℝ ↦ (y, x)) ⁻¹' t) = 0 := by
      rw [hP₁_eq, unifIcc01]
      exact ae_restrict_of_ae hae_vol
    have ht_zero : (P.map (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1))) t = 0 := by
      have hm_shear : Measurable (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1)) :=
        (measurable_fst.add measurable_snd).prodMk measurable_fst
      rw [Measure.map_apply hm_shear ht_meas, Measure.prod_apply (hm_shear ht_meas)]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left (hm_shear ht_meas)) |>.mpr ?_
      filter_upwards [hae_P1] with x hx
      have hpre : Prod.mk x ⁻¹' ((fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1)) ⁻¹' t) =
          (fun y : ℝ ↦ x + y) ⁻¹' ((fun y : ℝ ↦ (y, x)) ⁻¹' t) := rfl
      rw [hpre]
      have hvol_shift :
          volume ((fun y : ℝ ↦ x + y) ⁻¹' ((fun y : ℝ ↦ (y, x)) ⁻¹' t)) = 0 := by
        rw [measure_preimage_add volume x _, hx]
      rw [hP₂_eq, bimodalUnif, smul_apply, smul_eq_mul]
      have hrest : volume.restrict (Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2)
          ((fun y : ℝ ↦ x + y) ⁻¹' ((fun y : ℝ ↦ (y, x)) ⁻¹' t)) = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans hvol_shift.le) bot_le
      rw [hrest, mul_zero]; rfl
    exact le_antisymm ((measure_mono hst).trans ht_zero.le) bot_le
  have hjoint_noAtoms : NullSingletonClass (P.map (fun ω ↦ (Y ω, Xvec ω))) := by
    refine ⟨fun ⟨y₀, x₀⟩ ↦ ?_⟩
    rw [Measure.map_apply_of_aemeasurable
        ((L1.measurable_coeFn Y).prodMk hXvec_meas).aemeasurable
        (measurableSet_singleton (y₀, x₀))]
    have hsub : (fun ω : ℝ × ℝ ↦ (Y ω, Xvec ω)) ⁻¹' {(y₀, x₀)} ⊆
        ({x₀ 0} : Set ℝ) ×ˢ Set.univ := by
      rintro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω
      refine ⟨?_, Set.mem_univ _⟩
      exact congrArg (fun u : Fin 1 → ℝ ↦ u 0) hω.2
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, measure_univ, mul_one, hP₁_eq, unifIcc01]
    exact le_antisymm ((Measure.restrict_le_self _).trans Real.volume_singleton.le) bot_le
  have hZStar_split : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      P.real {ω | ZStar ω < t} = 1 / 2 ∧ P.real {ω | ZStar ω ≤ t} = 1 / 2 := by
    intro t ht
    have hlt_ae : ({ω : ℝ × ℝ | ZStar ω < t} : Set (ℝ × ℝ)) =ᵐ[P]
        (Set.univ ×ˢ Set.Icc (-2 : ℝ) (-1)) := by
      filter_upwards [regResidual_coeFn P Y Xvec fStar hfStar, hY_ae, hε_ae_mem] with ω h1 h2 hmem
      have hZw : ZStar ω = ω.2 := by
        rw [h1, h2]; simp [fStar, affineFn_apply, Xvec]
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_Icc, true_and, hZw]
      rcases hmem with hneg | hpos
      · exact ⟨fun _ ↦ hneg, fun h ↦ lt_of_le_of_lt h.2 (by linarith [ht.1])⟩
      · exact ⟨fun hlt ↦ False.elim (by linarith [hpos.1, ht.2]), fun h ↦ by linarith [h.2, hpos.1]⟩
    have hle_ae : ({ω : ℝ × ℝ | ZStar ω ≤ t} : Set (ℝ × ℝ)) =ᵐ[P]
        (Set.univ ×ˢ Set.Icc (-2 : ℝ) (-1)) := by
      filter_upwards [regResidual_coeFn P Y Xvec fStar hfStar, hY_ae, hε_ae_mem] with ω h1 h2 hmem
      have hZw : ZStar ω = ω.2 := by
        rw [h1, h2]; simp [fStar, affineFn_apply, Xvec]
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_Icc, true_and, hZw]
      rcases hmem with hneg | hpos
      · exact ⟨fun _ ↦ hneg, fun h ↦ h.2.trans (by linarith [ht.1])⟩
      · exact ⟨fun hle ↦ False.elim (by linarith [hpos.1, ht.2]), fun h ↦ by linarith [h.2, hpos.1]⟩
    have hprod_real : P.real (Set.univ ×ˢ Set.Icc (-2 : ℝ) (-1)) = 1 / 2 := by
      rw [Measure.real, Measure.prod_prod, measure_univ, one_mul, hP₂_eq, bimodalUnif,
        smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr Set.subset_union_left, Real.volume_Icc, ENNReal.toReal_mul,
        ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    exact ⟨(measureReal_congr hlt_ae).trans hprod_real, (measureReal_congr hle_ae).trans hprod_real⟩
  have hle0 : P.real {ω | ZStar ω ≤ 0} = 1 / 2 :=
    (hZStar_split 0 ⟨by norm_num, by norm_num⟩).2
  have hmem_half : (1 / 2 : ℝ) ∈ varInterval P (1 / 2) ZStar := by
    rw [mem_varInterval_iff_mem_Icc_real P ⟨by norm_num, by norm_num⟩ ZStar (1 / 2)]
    have hs := hZStar_split (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hs.1, hs.2]
    exact ⟨le_rfl, le_rfl⟩
  have hne_sing : varInterval P (1 / 2) ZStar ≠ {0} := by
    intro hsing
    rw [hsing, Set.mem_singleton_iff] at hmem_half
    norm_num at hmem_half
  exact ⟨hε_mem1, hYfn_mem, hfStar, affineFn_mem_linClass 0 ![1], hX, hindep, hmean, h2Star,
    hjoint_ac, hjoint_noAtoms, hZStar_ac, hZStar_noAtoms, hle0, hmem_half, hne_sing⟩

end Corollary42Counterexample

end Papers.arxiv_2603_26901
