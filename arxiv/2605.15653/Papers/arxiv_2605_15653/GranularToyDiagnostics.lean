module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15653.GranularParityAndModel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Toy Model Sign-Error Diagnostic and Case-2 Refutations

Formalizes the Remark 2 sign-error diagnostic (`main.tex:175`, SM S10 Remark 2), and two Case-2
refutations of Supplemental Material claims on the toy granular entropy surface (`main.tex:192,
198-206`, SM S8--S13, `anc/mcte_toymodel.py`):
1. SM S8.3 lines 282--283: $\det(g) < 0$ at the benchmark points of `main.tex:198-200` and
   Tables S1--S2, so the Ruppeiner metric is not positive definite there.
2. SM S12.1 Eq. (S24): the weak-coupling derivative $\frac{d\zeta_1}{dc}\big|_{c=0} = 0$
   identically along any smooth level-set family.

All results hold under standard Lean axioms only.

## Main declarations
- `Papers.arxiv_2605_15653.wrongSignOmegaPullback`,
  `Papers.arxiv_2605_15653.wrongSignZetaAlongPath`,
  `Papers.arxiv_2605_15653.wrongSignZeta_not_invariant_on_levelSet`,
  `Papers.arxiv_2605_15653.exists_toy_levelSet_arc_wrongSign_drifts`: Sign-error drift
  diagnostic and concrete smooth level-set arc through $(0.78, 0.05)$ at $c = 0.3$.
- `Papers.arxiv_2605_15653.refute_toy_det_pos_at_benchmarks`: Case-2 refutation of SM S8.3
  positive-definiteness at all benchmark points.
- `Papers.arxiv_2605_15653.deriv_toyZeta_at_zero_coupling_eq_zero`,
  `Papers.arxiv_2605_15653.exists_smooth_toy_levelSet_family`,
  `Papers.arxiv_2605_15653.exists_toy_levelSet_family_deriv_zero`: Vanishing $O(c)$ derivative
  of $\zeta_1$ at $c = 0$, implicit-function existence, and benchmark witness.

## Source correspondence
- `main.tex:175`, SM S10 Remark 2: sign-error diagnostic for $g_{12}$.
- `main.tex:192, 198-206`, SM S8.3: benchmark $\det(g) < 0$ refutation.
- SM S12.1 Eq. (S24): weak-coupling expansion discrepancy.

## Formalization notes
Logs two Supplemental Material discrepancies under Case 2 (`refute_toy_det_pos_at_benchmarks` for
SM S8.3 lines 282--283 and `deriv_toyZeta_at_zero_coupling_eq_zero` for SM S12.1 Eq. (S24)); see
`Papers/arxiv_2605_15653/README.md`.
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Filter Matrix MeasureTheory Topology
open scoped RealInnerProductSpace

/-! ### Part 4: Remark 2 Sign-Error Diagnostic and Concrete Level-Set Witness -/

/-- Pullback of the wrong-sign connection 1-form obtained by flipping `- g_{01}` to `+ g_{01}` in
channel 0's connection coefficient. -/
def wrongSignOmegaPullback (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ((ruppeinerMetric S (γ t) 0 0 * beta S 1 (γ t) +
      ruppeinerMetric S (γ t) 0 1 * beta S 0 (γ t)) / (beta S 0 (γ t)) ^ 2) *
    (deriv γ t 1)

theorem wrongSignOmegaPullback_def (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    wrongSignOmegaPullback S γ t =
      ((ruppeinerMetric S (γ t) 0 0 * beta S 1 (γ t) +
          ruppeinerMetric S (γ t) 0 1 * beta S 0 (γ t)) / (beta S 0 (γ t)) ^ 2) *
        (deriv γ t 1) := by
  rw [wrongSignOmegaPullback]

/-- Wrong-sign path-ordered exponential $\zeta_0^{\mathrm{wrong}}(t) =
\lambda \exp(\int_{t_0}^t \gamma^* \omega_0^{\mathrm{wrong}})$. -/
def wrongSignZetaAlongPath (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t : ℝ) : ℝ :=
  lam * Real.exp (∫ s in t₀..t, wrongSignOmegaPullback S γ s)

theorem wrongSignZetaAlongPath_def (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t : ℝ) :
    wrongSignZetaAlongPath S lam γ t₀ t =
      lam * Real.exp (∫ s in t₀..t, wrongSignOmegaPullback S γ s) := by
  rw [wrongSignZetaAlongPath]

/-- Difference between the wrong-sign and true connection 1-form pullbacks in channel 0 equals
`(2 * g_{01} / β₀) * γ_1'(t)`. -/
theorem wrongSignOmegaPullback_sub_omegaPullback (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (hβ : beta S 0 (γ t) ≠ 0) :
    wrongSignOmegaPullback S γ t - omegaPullback S 0 γ t =
      (2 * ruppeinerMetric S (γ t) 0 1 / beta S 0 (γ t)) * (deriv γ t 1) := by
  rw [wrongSignOmegaPullback_def, omegaPullback_def, omegaOneForm_apply, Fin.sum_univ_two,
    omegaCoeff_self, zero_mul, zero_add, omegaCoeff_of_ne _ _ (by decide)]
  field_simp; ring

private lemma continuousOn_beta_and_metric_two {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω) :
    (∀ i : Fin 2, ContinuousOn (beta S i) Ω) ∧
      (∀ i j : Fin 2, ContinuousOn (fun q ↦ ruppeinerMetric S q i j) Ω) := by
  have hf1 : ContinuousOn (fderiv ℝ S) Ω := hS.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ S)) Ω :=
    (hS.fderiv_of_isOpen hΩ (by norm_num)).continuousOn_fderiv_of_isOpen hΩ le_rfl
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn hf1).congr
      fun q _ ↦ by dsimp; rw [beta_def]
  · have hev1 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hf2
    exact ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn hev1).neg.congr
      fun q _ ↦ by dsimp; rw [ruppeinerMetric_apply]

private lemma continuousOn_wrongSignOmegaPullback {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ}
    (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hβ0 : ∀ s ∈ U, beta S 0 (γ s) ≠ 0) (hγΩ : ∀ s ∈ U, γ s ∈ Ω)
    (hγ_diff : ∀ s ∈ U, DifferentiableAt ℝ γ s) (hγ_cont : ContinuousOn (deriv γ) U) :
    ContinuousOn (wrongSignOmegaPullback S γ) U := by
  have ⟨hβ_cont, hg_cont⟩ := continuousOn_beta_and_metric_two hΩ hS
  have hγ_c : ContinuousOn γ U := fun s hs ↦ (hγ_diff s hs).continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo γ U Ω := fun s hs ↦ hγΩ s hs
  have hc_num : ContinuousOn (fun s ↦
      ruppeinerMetric S (γ s) 0 0 * beta S 1 (γ s) +
        ruppeinerMetric S (γ s) 0 1 * beta S 0 (γ s)) U :=
    (((hg_cont 0 0).comp hγ_c hmaps).mul ((hβ_cont 1).comp hγ_c hmaps)).add
      (((hg_cont 0 1).comp hγ_c hmaps).mul ((hβ_cont 0).comp hγ_c hmaps))
  have hc_den : ContinuousOn (fun s ↦ (beta S 0 (γ s)) ^ 2) U :=
    ((hβ_cont 0).comp hγ_c hmaps).pow 2
  have hc_deriv1 : ContinuousOn (fun s ↦ (deriv γ s) 1) U :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn hγ_cont
  exact ((hc_num.div hc_den fun s hs ↦ pow_ne_zero 2 (hβ0 s hs)).mul hc_deriv1).congr
    fun s _ ↦ (wrongSignOmegaPullback_def S γ s).symm

/-- Exact derivative of the wrong-sign product
`wrongSignZetaAlongPath S lam γ t₀ u * temp S 0 (γ u)` along an entropy level-set curve inside an
open `C^2` domain `Ω`. -/
theorem hasDerivAt_wrongSignZeta_mul_temp_of_levelSet {S : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ}
    {lam t₀ t : ℝ} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω) (hU : IsOpen U)
    (ht₀t : Set.uIcc t₀ t ⊆ U) (ht : t ∈ U)
    (hβ0 : ∀ s ∈ U, 0 < beta S 0 (γ s)) (hγΩ : ∀ s ∈ U, γ s ∈ Ω)
    (hγ_diff : ∀ s ∈ U, DifferentiableAt ℝ γ s) (hγ_cont : ContinuousOn (deriv γ) U)
    (hlevel : ∀ s ∈ U, HasDerivAt (fun u ↦ S (γ u)) 0 s) :
    HasDerivAt
      (fun u ↦ wrongSignZetaAlongPath S lam γ t₀ u * temp S 0 (γ u))
      ((wrongSignZetaAlongPath S lam γ t₀ t * temp S 0 (γ t)) *
        ((2 * ruppeinerMetric S (γ t) 0 1 / beta S 0 (γ t)) * (deriv γ t 1))) t := by
  have hcontU : ContinuousOn (wrongSignOmegaPullback S γ) U :=
    continuousOn_wrongSignOmegaPullback hΩ hS (fun s hs ↦ (hβ0 s hs).ne') hγΩ hγ_diff hγ_cont
  have hI : HasDerivAt (fun u ↦ ∫ s in t₀..u, wrongSignOmegaPullback S γ s)
      (wrongSignOmegaPullback S γ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcontU.mono ht₀t).intervalIntegrable
      (hcontU.stronglyMeasurableAtFilter hU t ht) (hcontU.continuousAt (hU.mem_nhds ht))
  have hζ : HasDerivAt (fun u ↦ wrongSignZetaAlongPath S lam γ t₀ u)
      (wrongSignZetaAlongPath S lam γ t₀ t * wrongSignOmegaPullback S γ t) t := by
    refine ((hI.exp.const_mul lam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦
        wrongSignZetaAlongPath_def S lam γ t₀ u)).congr_deriv ?_
    rw [wrongSignZetaAlongPath_def]; ring
  have hS_at : ContDiffAt ℝ 2 S (γ t) := hS.contDiffAt (hΩ.mem_nhds (hγΩ t ht))
  have hβt : beta S 0 (γ t) ≠ 0 := (hβ0 t ht).ne'
  have hlog : HasDerivAt (fun u ↦ Real.log (beta S 0 (γ u))) (omegaPullback S 0 γ t) t :=
    hasDerivAt_log_beta_of_levelSet hS_at hβt (hγ_diff t ht) (hlevel t ht)
  have hβ_deriv : HasDerivAt (fun u ↦ beta S 0 (γ u))
      (beta S 0 (γ t) * omegaPullback S 0 γ t) t := by
    have hev : (fun u ↦ Real.exp (Real.log (beta S 0 (γ u)))) =ᶠ[𝓝 t]
        fun u ↦ beta S 0 (γ u) := by
      have hcont_β : ContinuousAt (fun u ↦ beta S 0 (γ u)) t :=
        ((continuousOn_beta_and_metric_two hΩ hS).1 0).continuousAt
          (hΩ.mem_nhds (hγΩ t ht)) |>.comp (hγ_diff t ht).continuousAt
      filter_upwards [hcont_β.eventually (lt_mem_nhds (hβ0 t ht))] with u hu
      exact Real.exp_log hu
    refine (hlog.exp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [Real.exp_log (hβ0 t ht), mul_comm]
  have hT : HasDerivAt (fun u ↦ temp S 0 (γ u)) (-temp S 0 (γ t) * omegaPullback S 0 γ t) t := by
    refine ((hβ_deriv.inv hβt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ temp_def S 0 (γ u))).congr_deriv ?_
    rw [temp_def]; field_simp
  refine (hζ.fun_mul hT).congr_deriv ?_
  rw [← wrongSignOmegaPullback_sub_omegaPullback S γ t hβt]; ring

/-- On `toyAccessibleDomain` with positive coupling `0 < c`, `0 < a`, `lam ≠ 0`, and
`deriv γ t 1 ≠ 0`, the wrong-sign product `wrongSignZetaAlongPath * temp` has a strictly nonzero
derivative at `t` and fails to stay constant on `U`. -/
theorem wrongSignZeta_not_invariant_on_levelSet {a b VJ sigmaMax c : ℝ}
    (ha : 0 < a) (hc : 0 < c) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ} {lam t₀ t : ℝ}
    (hlam : lam ≠ 0) (hU : IsOpen U) (ht₀t : Set.uIcc t₀ t ⊆ U) (ht : t ∈ U)
    (hγ : ∀ s ∈ U, γ s ∈ toyAccessibleDomain VJ sigmaMax)
    (hγ_diff : ∀ s ∈ U, DifferentiableAt ℝ γ s) (hγ_cont : ContinuousOn (deriv γ) U)
    (hlevel : ∀ s ∈ U, HasDerivAt (fun u ↦ toyEntropy a b VJ sigmaMax c (γ u)) 0 s)
    (hderiv1 : deriv γ t 1 ≠ 0) :
    deriv (fun u ↦ wrongSignZetaAlongPath (toyEntropy a b VJ sigmaMax c) lam γ t₀ u *
        temp (toyEntropy a b VJ sigmaMax c) 0 (γ u)) t ≠ 0 ∧
      ∃ t₁ ∈ U, wrongSignZetaAlongPath (toyEntropy a b VJ sigmaMax c) lam γ t₀ t₁ *
          temp (toyEntropy a b VJ sigmaMax c) 0 (γ t₁) ≠
        lam * temp (toyEntropy a b VJ sigmaMax c) 0 (γ t₀) := by
  let S := toyEntropy a b VJ sigmaMax c
  have hderiv := hasDerivAt_wrongSignZeta_mul_temp_of_levelSet (lam := lam)
    (isOpen_toyDomain VJ sigmaMax) (contDiffOn_toyEntropy a b VJ sigmaMax c) hU ht₀t ht
    (fun s hs ↦ beta_toyEntropy_zero_pos ha hc.le (hγ s hs))
    (fun s hs ↦ toyAccessibleDomain_subset_toyDomain VJ sigmaMax (hγ s hs))
    hγ_diff hγ_cont hlevel
  have hζ_ne : wrongSignZetaAlongPath S lam γ t₀ t ≠ 0 := by
    rw [wrongSignZetaAlongPath_def]; exact mul_ne_zero hlam (Real.exp_pos _).ne'
  have hβ_pos : 0 < beta S 0 (γ t) := beta_toyEntropy_zero_pos ha hc.le (hγ t ht)
  have hT_ne : temp S 0 (γ t) ≠ 0 := by rw [temp_def]; exact inv_ne_zero hβ_pos.ne'
  have hg12_neg : ruppeinerMetric S (γ t) 0 1 < 0 :=
    toyEntropy_g12_neg hc (toyAccessibleDomain_subset_toyDomain VJ sigmaMax (hγ t ht))
  have hslope_ne : (wrongSignZetaAlongPath S lam γ t₀ t * temp S 0 (γ t)) *
      (2 * ruppeinerMetric S (γ t) 0 1 / beta S 0 (γ t) * deriv γ t 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hζ_ne hT_ne)
      (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hg12_neg.ne) hβ_pos.ne') hderiv1)
  refine ⟨by rw [hderiv.deriv]; exact hslope_ne, ?_⟩
  by_cases hnow : wrongSignZetaAlongPath S lam γ t₀ t * temp S 0 (γ t) ≠
      lam * temp S 0 (γ t₀)
  · exact ⟨t, ht, hnow⟩
  · push Not at hnow
    have hnear : ∀ᶠ u in 𝓝[≠] t,
        wrongSignZetaAlongPath S lam γ t₀ u * temp S 0 (γ u) ≠
          wrongSignZetaAlongPath S lam γ t₀ t * temp S 0 (γ t) :=
      hderiv.eventually_ne hslope_ne
    have hU' : ∀ᶠ u in 𝓝[≠] t, u ∈ U := nhdsWithin_le_nhds (hU.mem_nhds ht)
    obtain ⟨t₁, ht₁U, ht₁ne⟩ := (hU'.and hnear).exists
    exact ⟨t₁, ht₁U, fun hbad ↦ ht₁ne (hbad.trans hnow.symm)⟩

private noncomputable def toyInvDerivEquiv (β₀ β₁ : ℝ) (hβ₀ : β₀ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun p ↦ (β₀ * p.1 + β₁ * p.2, p.2)
    invFun := fun q ↦ ((q.1 - β₁ * q.2) / β₀, q.2)
    map_add' := fun _ _ ↦ Prod.ext (by simp; ring) rfl
    map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) rfl
    left_inv := fun _ ↦ Prod.ext (by dsimp; field_simp; ring) rfl
    right_inv := fun _ ↦ Prod.ext (by dsimp; field_simp; ring) rfl
    continuous_toFun := ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)).prodMk continuous_snd
    continuous_invFun := ((continuous_fst.sub
      (continuous_const.mul continuous_snd)).div_const β₀).prodMk continuous_snd }

/-- Concrete non-vacuity witness for `toyEntropy_mcte_invariant_on_levelSet` and
`wrongSignZeta_not_invariant_on_levelSet`: at the benchmark parameters
$(a, b, V_J, \sigma_{\max}, c) = (1, 4/5, 16/25, 1, 3/10)$, there exists a $C^1$ level-set arc
$\gamma$ passing through $q_0 = (39/50, 1/20)$ inside `toyAccessibleDomain (16/25) 1` on
$[1/20, 1/20 + \delta]$ ($\delta > 0$) along which `zetaAlongPath * temp` is constant while
`wrongSignZetaAlongPath * temp` strictly drifts. -/
theorem exists_toy_levelSet_arc_wrongSign_drifts :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (δ : ℝ), 0 < δ ∧
      γ (1 / 20) = WithLp.toLp 2 ![39 / 50, 1 / 20] ∧
      (∀ s ∈ Set.uIcc (1 / 20) (1 / 20 + δ), γ s ∈ toyAccessibleDomain (16 / 25) 1) ∧
      (∀ s ∈ Set.uIcc (1 / 20) (1 / 20 + δ), DifferentiableAt ℝ γ s) ∧
      ContinuousOn (deriv γ) (Set.uIcc (1 / 20) (1 / 20 + δ)) ∧
      (∀ s ∈ Set.uIcc (1 / 20) (1 / 20 + δ),
        HasDerivAt (fun u ↦ toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10) (γ u)) 0 s) ∧
      (∀ t ∈ Set.uIcc (1 / 20) (1 / 20 + δ),
        zetaAlongPath (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) 0 1 γ (1 / 20) t *
            temp (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) 0 (γ t) =
          temp (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) 0
            (WithLp.toLp 2 ![39 / 50, 1 / 20])) ∧
      wrongSignZetaAlongPath (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) 1 γ (1 / 20)
            (1 / 20 + δ) *
          temp (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) 0 (γ (1 / 20 + δ)) ≠
        temp (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) 0
          (WithLp.toLp 2 ![39 / 50, 1 / 20]) := by
  let S := toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let toEuc : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e0 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e1
  have htoEuc_apply : ∀ p : ℝ × ℝ, toEuc p = WithLp.toLp 2 ![p.1, p.2] := by
    intro p; ext i; fin_cases i <;> simp [toEuc, e0, e1]
  let p₀ : ℝ × ℝ := (39 / 50, 1 / 20)
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![39 / 50, 1 / 20]
  have hq₀_eq : toEuc p₀ = q₀ := htoEuc_apply p₀
  have hq₀_acc : q₀ ∈ toyAccessibleDomain (16 / 25) 1 := by
    rw [mem_toyAccessibleDomain_iff]; norm_num [q₀]
  have hq₀_dom : q₀ ∈ toyDomain (16 / 25) 1 :=
    toyAccessibleDomain_subset_toyDomain (16 / 25) 1 hq₀_acc
  have hβ₀_pos : 0 < beta S 0 q₀ :=
    beta_toyEntropy_zero_pos (by norm_num) (by norm_num) hq₀_acc
  let β₀ := beta S 0 q₀
  let β₁ := beta S 1 q₀
  let L := toyInvDerivEquiv β₀ β₁ hβ₀_pos.ne'
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (S (toEuc p), p.2)
  have hS_cd : ContDiffAt ℝ 2 S (toEuc p₀) := by
    rw [hq₀_eq]
    exact (contDiffOn_toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)).contDiffAt
      ((isOpen_toyDomain (16 / 25) 1).mem_nhds hq₀_dom)
  have hF_cd : ContDiffAt ℝ 1 F p₀ :=
    ((hS_cd.of_le (by norm_num)).comp p₀ toEuc.contDiff.contDiffAt).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt
  have hF_deriv : HasFDerivAt F (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p₀ := by
    have hS_fd : HasFDerivAt S (fderiv ℝ S (toEuc p₀)) (toEuc p₀) :=
      (hS_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasFDerivAt (fun p : ℝ × ℝ ↦ S (toEuc p))
        ((fderiv ℝ S (toEuc p₀)).comp toEuc) p₀ := hS_fd.comp p₀ toEuc.hasFDerivAt
    have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ S (toEuc p))
        (β₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + β₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, ContinuousLinearMap.comp_apply, toEuc,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, e0, e1, hq₀_eq, ← beta_def]
      dsimp [β₀, β₁]; ring
    refine (hfst.prodMk hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    exact Prod.ext (by simp [L, toyInvDerivEquiv, β₀, β₁]) (by simp [L, toyInvDerivEquiv])
  let G : ℝ × ℝ → ℝ × ℝ := hF_cd.localInverse hF_deriv (by simp)
  have hG_cd : ContDiffAt ℝ 1 G (F p₀) := hF_cd.to_localInverse hF_deriv (by simp)
  have hG_at : G (F p₀) = p₀ := hF_cd.localInverse_apply_image hF_deriv (by simp)
  have hG_rinv : ∀ᶠ y in 𝓝 (F p₀), F (G y) = y :=
    (hF_cd.hasStrictFDerivAt hF_deriv (by simp)).eventually_right_inverse
  obtain ⟨uG, huG_nhds, huG_cd⟩ := hG_cd.contDiffOn (m := 1) le_rfl (by simp)
  have hG_cont : ContinuousAt G (F p₀) :=
    (hF_cd.hasStrictFDerivAt hF_deriv (by simp)).localInverse_continuousAt
  let openAcc : Set (ℝ × ℝ) := {p | 16 / 25 < p.1 ∧ 0 < p.2 ∧ p.2 < 1}
  have hopenAcc : IsOpen openAcc :=
    (isOpen_Ioi.preimage continuous_fst).inter
      ((isOpen_Ioi.preimage continuous_snd).inter (isOpen_Iio.preimage continuous_snd))
  have hG_acc : ∀ᶠ y in 𝓝 (F p₀), G y ∈ openAcc :=
    hG_cont (by rw [hG_at]; exact hopenAcc.mem_nhds (by norm_num [openAcc, p₀]))
  let S₀ : ℝ := S q₀
  have hFp₀ : F p₀ = (S₀, 1 / 20) := by dsimp [F, S₀]; rw [hq₀_eq]
  let slice : ℝ → ℝ × ℝ := fun s ↦ (S₀, s)
  have hslice_cont : Continuous slice := continuous_const.prodMk continuous_id
  have hslice_at : slice (1 / 20) = F p₀ := hFp₀.symm
  have hsc : ContinuousAt slice (1 / 20) := hslice_cont.continuousAt
  have hs1 : ∀ᶠ s in 𝓝 (1 / 20 : ℝ), slice s ∈ uG :=
    hsc (by rw [hslice_at]; exact huG_nhds)
  have hs2 : ∀ᶠ s in 𝓝 (1 / 20 : ℝ), F (G (slice s)) = slice s :=
    hsc (by rw [hslice_at]; exact hG_rinv)
  have hs3 : ∀ᶠ s in 𝓝 (1 / 20 : ℝ), G (slice s) ∈ openAcc :=
    hsc (by rw [hslice_at]; exact hG_acc)
  have hslice_mem : ∀ᶠ s in 𝓝 (1 / 20 : ℝ),
      slice s ∈ uG ∧ F (G (slice s)) = slice s ∧ G (slice s) ∈ openAcc :=
    hs1.and (hs2.and hs3)
  rcases Metric.mem_nhds_iff.mp hslice_mem with ⟨ε, hε_pos, hε_sub⟩
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hδ_eq : δ = ε / 2 := rfl
  let U : Set ℝ := Metric.ball (1 / 20) ε
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ toEuc (G (slice s))
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hIcc_sub : Set.uIcc (1 / 20) (1 / 20 + δ) ⊆ U := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith [hδ_pos])] at hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hδ_pos, hδ_eq]
  have hγ_acc : ∀ s ∈ U, γ s ∈ toyAccessibleDomain (16 / 25) 1 := by
    intro s hs
    have hGs := (hε_sub hs).2.2
    rw [mem_toyAccessibleDomain_iff]; dsimp [γ]; rw [htoEuc_apply]
    simpa [openAcc] using ⟨hGs.1, hGs.2.1.le, hGs.2.2⟩
  have hγ_cd : ContDiffOn ℝ 1 γ U :=
    (toEuc.contDiff.contDiffOn (s := Set.univ)).comp
      (huG_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ (hε_sub hs).1)
      (Set.mapsTo_univ _ _)
  have hγ_diff : ∀ s ∈ U, DifferentiableAt ℝ γ s := fun s hs ↦
    (hγ_cd.contDiffAt (hU_open.mem_nhds hs)).differentiableAt one_ne_zero
  have hγ_cont : ContinuousOn (deriv γ) U :=
    hγ_cd.continuousOn_deriv_of_isOpen hU_open le_rfl
  have hlevel : ∀ s ∈ U, HasDerivAt (fun u ↦ S (γ u)) 0 s := by
    intro s hs
    refine (hasDerivAt_const s S₀).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hs] with u hu
    simpa [F, γ, slice] using congr_arg Prod.fst (hε_sub hu).2.1
  have hderiv1 : ∀ s ∈ U, deriv γ s 1 = 1 := by
    intro s hs
    have h1 : HasDerivAt (fun u ↦ γ u 1) 1 s := by
      refine (hasDerivAt_id s).congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hs] with u hu
      have hsnd : (G (slice u)).2 = u := by
        simpa [F, slice] using congr_arg Prod.snd (hε_sub hu).2.1
      dsimp [γ]; rw [htoEuc_apply]; simpa using hsnd
    exact ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt s
      (hγ_diff s hs).hasDerivAt).unique h1
  have hγ0 : γ (1 / 20) = q₀ := by dsimp [γ]; rw [hslice_at, hG_at, hq₀_eq]
  have hmcte : ∀ t ∈ Set.uIcc (1 / 20) (1 / 20 + δ),
      zetaAlongPath S 0 1 γ (1 / 20) t * temp S 0 (γ t) = temp S 0 q₀ := by
    intro t ht
    have hht := toyEntropy_mcte_invariant_on_levelSet (a := 1) (b := 4 / 5)
      (VJ := 16 / 25) (sigmaMax := 1) (c := 3 / 10) (lam := 1) (by norm_num) (by norm_num)
      (fun s hs ↦ hγ_acc s (hIcc_sub (Set.uIcc_subset_uIcc_left ht hs)))
      (fun s hs ↦ hγ_diff s (hIcc_sub (Set.uIcc_subset_uIcc_left ht hs)))
      (hγ_cont.mono (fun s hs ↦ hIcc_sub (Set.uIcc_subset_uIcc_left ht hs)))
      (fun s hs ↦ hlevel s (hIcc_sub (Set.uIcc_subset_uIcc_left ht hs)))
    dsimp only [S]
    rw [one_mul, hγ0] at hht
    exact hht
  have hderiv_u : ∀ u ∈ Set.Icc (1 / 20) (1 / 20 + δ),
      HasDerivAt (fun r ↦ wrongSignZetaAlongPath S 1 γ (1 / 20) r * temp S 0 (γ r))
        ((wrongSignZetaAlongPath S 1 γ (1 / 20) u * temp S 0 (γ u)) *
          ((2 * ruppeinerMetric S (γ u) 0 1 / beta S 0 (γ u)) * deriv γ u 1)) u := by
    intro u hu
    have hu_uIcc : u ∈ Set.uIcc (1 / 20) (1 / 20 + δ) := by
      rw [Set.uIcc_of_le (by linarith)]; exact hu
    exact hasDerivAt_wrongSignZeta_mul_temp_of_levelSet (isOpen_toyDomain (16 / 25) 1)
      (contDiffOn_toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) hU_open
      (fun s hs ↦ hIcc_sub (Set.uIcc_subset_uIcc_left hu_uIcc hs)) (hIcc_sub hu_uIcc)
      (fun s hs ↦ beta_toyEntropy_zero_pos (by norm_num) (by norm_num) (hγ_acc s hs))
      (fun s hs ↦ toyAccessibleDomain_subset_toyDomain (16 / 25) 1 (hγ_acc s hs))
      hγ_diff hγ_cont hlevel
  have hstrict_anti : StrictAntiOn
      (fun u ↦ wrongSignZetaAlongPath S 1 γ (1 / 20) u * temp S 0 (γ u))
      (Set.Icc (1 / 20) (1 / 20 + δ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu ↦ (hderiv_u u hu).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu_Icc : u ∈ Set.Icc (1 / 20) (1 / 20 + δ) := Set.Ioo_subset_Icc_self hu
    have huU : u ∈ U := hIcc_sub (by rw [Set.uIcc_of_le (by linarith)]; exact hu_Icc)
    rw [(hderiv_u u hu_Icc).deriv, hderiv1 u huU, mul_one]
    have hζ_pos : 0 < wrongSignZetaAlongPath S 1 γ (1 / 20) u := by
      rw [wrongSignZetaAlongPath_def, one_mul]; exact Real.exp_pos _
    have hβ_pos : 0 < beta S 0 (γ u) :=
      beta_toyEntropy_zero_pos (by norm_num) (by norm_num) (hγ_acc u huU)
    have hT_pos : 0 < temp S 0 (γ u) := by rw [temp_def]; exact inv_pos.mpr hβ_pos
    have hg12_neg : ruppeinerMetric S (γ u) 0 1 < 0 :=
      toyEntropy_g12_neg (by norm_num)
        (toyAccessibleDomain_subset_toyDomain (16 / 25) 1 (hγ_acc u huU))
    exact mul_neg_of_pos_of_neg (mul_pos hζ_pos hT_pos)
      (div_neg_of_neg_of_pos (by linarith) hβ_pos)
  have hlt : wrongSignZetaAlongPath S 1 γ (1 / 20) (1 / 20 + δ) * temp S 0 (γ (1 / 20 + δ)) <
      wrongSignZetaAlongPath S 1 γ (1 / 20) (1 / 20) * temp S 0 (γ (1 / 20)) :=
    hstrict_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hinit : wrongSignZetaAlongPath S 1 γ (1 / 20) (1 / 20) * temp S 0 (γ (1 / 20)) =
      temp S 0 q₀ := by
    rw [wrongSignZetaAlongPath_def, intervalIntegral.integral_same, Real.exp_zero,
      mul_one, one_mul, hγ0]
  exact ⟨γ, δ, hδ_pos, hγ0, fun s hs ↦ hγ_acc s (hIcc_sub hs),
    fun s hs ↦ hγ_diff s (hIcc_sub hs), hγ_cont.mono hIcc_sub,
    fun s hs ↦ hlevel s (hIcc_sub hs), hmcte, ne_of_lt (hlt.trans_eq hinit)⟩

/-! ### Part 5: Case-2 Refutation of SM S8.3 Stability ($\det g > 0$) -/

private lemma toy_det_neg_at_point {V₀ : ℝ} (hV : 16 / 25 < V₀)
    (hdet : (4 / 5 / (1 - (1 / 20 : ℝ)) ^ 2) *
        (1 / (V₀ - 16 / 25) ^ 2 + 2 * (3 / 10) * (1 / 20) / (V₀ - 16 / 25) ^ 3) -
      (3 / 10 : ℝ) ^ 2 / (V₀ - 16 / 25) ^ 4 < 0) :
    let q := WithLp.toLp 2 ![V₀, (1 / 20 : ℝ)]
    q ∈ toyAccessibleDomain (16 / 25) 1 ∧
      (ruppeinerMetric (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) q).det < 0 ∧
        ¬ (ruppeinerMetric (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) q).PosDef := by
  intro q
  have hacc : q ∈ toyAccessibleDomain (16 / 25) 1 := by
    rw [mem_toyAccessibleDomain_iff]
    exact ⟨by simpa [q] using hV, by norm_num [q], by norm_num [q]⟩
  have hdet' : (ruppeinerMetric (toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)) q).det < 0 := by
    rw [det_ruppeinerMetric_toyEntropy (toyAccessibleDomain_subset_toyDomain (16 / 25) 1 hacc)]
    simpa [q] using hdet
  refine ⟨hacc, hdet', fun hpd ↦ absurd hpd.det_pos (not_lt.mpr hdet'.le)⟩

/-- Case-2 refutation of SM S8.3 lines 282--283: at the benchmark parameters $(a, b, V_J,
\sigma_{\max}, c) = (1, 4/5, 16/25, 1, 3/10)$, the Ruppeiner metric determinant is strictly
negative (hence not positive definite) at $q = (0.78, 0.05)$ (`main.tex:198-200`, Fig. 2) and at
the Table S1--S2 benchmark points $(0.80, 0.05)$ and $(0.68, 0.05)$. -/
theorem refute_toy_det_pos_at_benchmarks :
    let S := toyEntropy 1 (4 / 5) (16 / 25) 1 (3 / 10)
    (WithLp.toLp 2 ![39 / 50, 1 / 20] ∈ toyAccessibleDomain (16 / 25) 1 ∧
      (ruppeinerMetric S (WithLp.toLp 2 ![39 / 50, 1 / 20])).det < 0 ∧
      ¬ (ruppeinerMetric S (WithLp.toLp 2 ![39 / 50, 1 / 20])).PosDef) ∧
    (WithLp.toLp 2 ![4 / 5, 1 / 20] ∈ toyAccessibleDomain (16 / 25) 1 ∧
      (ruppeinerMetric S (WithLp.toLp 2 ![4 / 5, 1 / 20])).det < 0 ∧
      ¬ (ruppeinerMetric S (WithLp.toLp 2 ![4 / 5, 1 / 20])).PosDef) ∧
    (WithLp.toLp 2 ![17 / 25, 1 / 20] ∈ toyAccessibleDomain (16 / 25) 1 ∧
      (ruppeinerMetric S (WithLp.toLp 2 ![17 / 25, 1 / 20])).det < 0 ∧
      ¬ (ruppeinerMetric S (WithLp.toLp 2 ![17 / 25, 1 / 20])).PosDef) := by
  refine ⟨toy_det_neg_at_point (by norm_num) (by norm_num),
    toy_det_neg_at_point (by norm_num) (by norm_num),
    toy_det_neg_at_point (by norm_num) (by norm_num)⟩

/-! ### Part 6: Case-2 Discrepancy of SM S12.1 Weak-Coupling Expansion (Eq. S24) -/

/-- Along any differentiable level-set family `c ↦ V(c)` tracking `S_c(V(c), σ) = S_c(V₀, σ₀)`
near `c = 0`, the derivative at `c = 0` of `ζ₁(c) = β₀(V(c), σ; c) / β₀(V₀, σ₀; c)` vanishes
identically. -/
theorem deriv_toyZeta_at_zero_coupling_eq_zero
    {a b VJ sigmaMax V₀ σ₀ σ : ℝ}
    (ha : 0 < a) (hV₀ : VJ < V₀) (hσ₀ : σ₀ < sigmaMax) (hσ : σ < sigmaMax)
    {V : ℝ → ℝ} (hV_diff : DifferentiableAt ℝ V 0) (hV_gt : VJ < V 0)
    (hlevel : ∀ᶠ c in 𝓝 (0 : ℝ),
      toyEntropy a b VJ sigmaMax c (WithLp.toLp 2 ![V c, σ]) =
        toyEntropy a b VJ sigmaMax c (WithLp.toLp 2 ![V₀, σ₀])) :
    deriv (fun c ↦
      beta (toyEntropy a b VJ sigmaMax c) 0 (WithLp.toLp 2 ![V c, σ]) /
        beta (toyEntropy a b VJ sigmaMax c) 0 (WithLp.toLp 2 ![V₀, σ₀])) 0 = 0 := by
  let u₀ : ℝ := V₀ - VJ
  have hu₀_ne : u₀ ≠ 0 := (sub_pos.mpr hV₀).ne'
  let u : ℝ → ℝ := fun c ↦ V c - VJ
  have hu_pos0 : 0 < u 0 := sub_pos.mpr hV_gt
  have hu_ne0 : u 0 ≠ 0 := hu_pos0.ne'
  have hu_ev : ∀ᶠ c in 𝓝 (0 : ℝ), 0 < u c :=
    (hV_diff.sub_const VJ).continuousAt.eventually (lt_mem_nhds hu_pos0)
  have hdom_V : ∀ᶠ c in 𝓝 (0 : ℝ), WithLp.toLp 2 ![V c, σ] ∈ toyDomain VJ sigmaMax := by
    filter_upwards [hu_ev] with c hc
    rw [mem_toyDomain_iff]; exact ⟨sub_pos.mp hc, hσ⟩
  have hdom_V₀ : WithLp.toLp 2 ![V₀, σ₀] ∈ toyDomain VJ sigmaMax := by
    rw [mem_toyDomain_iff]; exact ⟨hV₀, hσ₀⟩
  have hu_deriv : HasDerivAt u (deriv V 0) 0 := by simpa [u] using hV_diff.hasDerivAt.sub_const VJ
  have hL_deriv : HasDerivAt
      (fun c ↦ toyEntropy a b VJ sigmaMax c (WithLp.toLp 2 ![V c, σ]))
      (a * (deriv V 0 / u 0) - σ / u 0) 0 := by
    have hlog := (hu_deriv.log hu_ne0).const_mul a
    have hcs := ((hasDerivAt_id (0 : ℝ)).mul_const σ).fun_div hu_deriv hu_ne0
    have hsum := (hlog.fun_add (hasDerivAt_const 0 (b * Real.log (sigmaMax - σ)))).fun_sub hcs
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ ?_)).congr_deriv ?_
    · simp [toyEntropy_def, u]
    · simp only [id_eq]; field_simp; ring
  have hR_deriv : HasDerivAt
      (fun c ↦ toyEntropy a b VJ sigmaMax c (WithLp.toLp 2 ![V₀, σ₀])) (-σ₀ / u₀) 0 := by
    have hc := ((hasDerivAt_id (0 : ℝ)).mul_const σ₀).div_const u₀
    have hsub := (hasDerivAt_const 0 (a * Real.log u₀ + b * Real.log (sigmaMax - σ₀))).fun_sub hc
    refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ ?_)).congr_deriv ?_
    · simp [toyEntropy_def, u₀]
    · ring
  have hL_eq_R : a * (deriv V 0 / u 0) - σ / u 0 = -σ₀ / u₀ :=
    (hL_deriv.congr_of_eventuallyEq (hlevel.mono fun _ h ↦ h.symm)).unique hR_deriv
  have hV_slope : a * deriv V 0 = σ - u 0 * σ₀ / u₀ := by
    have hmul := congrArg (· * u 0) hL_eq_R
    field_simp at hmul ⊢; linarith
  have hnum_deriv : HasDerivAt
      (fun c ↦ beta (toyEntropy a b VJ sigmaMax c) 0 (WithLp.toLp 2 ![V c, σ]))
      (σ₀ / (u 0 * u₀)) 0 := by
    have h1 := (hasDerivAt_const 0 a).fun_div hu_deriv hu_ne0
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const σ).fun_div
      (hu_deriv.fun_pow 2) (pow_ne_zero 2 hu_ne0)
    have heq : (fun c ↦ a / u c + c * σ / (u c) ^ 2) =ᶠ[𝓝 (0 : ℝ)]
        fun c ↦ beta (toyEntropy a b VJ sigmaMax c) 0 (WithLp.toLp 2 ![V c, σ]) := by
      filter_upwards [hdom_V] with c hc
      rw [beta_toyEntropy_zero hc]; simp [u]
    refine ((h1.fun_add h2).congr_of_eventuallyEq heq.symm).congr_deriv ?_
    simp only [id_eq]; field_simp; rw [hV_slope]; field_simp; ring
  have hden_deriv : HasDerivAt
      (fun c ↦ beta (toyEntropy a b VJ sigmaMax c) 0 (WithLp.toLp 2 ![V₀, σ₀]))
      (σ₀ / u₀ ^ 2) 0 := by
    have hc := ((hasDerivAt_id (0 : ℝ)).mul_const σ₀).div_const (u₀ ^ 2)
    have hadd := (hasDerivAt_const 0 (a / u₀)).fun_add hc
    refine (hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c ↦ ?_)).congr_deriv ?_
    · rw [beta_toyEntropy_zero hdom_V₀]; simp [u₀]
    · ring
  have hden0 : beta (toyEntropy a b VJ sigmaMax 0) 0 (WithLp.toLp 2 ![V₀, σ₀]) = a / u₀ := by
    rw [beta_toyEntropy_zero hdom_V₀]; simp [u₀]
  have hden0_ne : beta (toyEntropy a b VJ sigmaMax 0) 0 (WithLp.toLp 2 ![V₀, σ₀]) ≠ 0 := by
    rw [hden0]; exact div_ne_zero ha.ne' hu₀_ne
  have hnum0 : beta (toyEntropy a b VJ sigmaMax 0) 0 (WithLp.toLp 2 ![V 0, σ]) = a / u 0 := by
    have hc0 : WithLp.toLp 2 ![V 0, σ] ∈ toyDomain VJ sigmaMax := by
      rw [mem_toyDomain_iff]; exact ⟨hV_gt, hσ⟩
    rw [beta_toyEntropy_zero hc0]; simp [u]
  refine (hnum_deriv.fun_div hden_deriv hden0_ne).congr_deriv ?_ |>.deriv
  rw [hden0, hnum0]; field_simp; ring

private noncomputable def toyCouplingEquiv (a u₁ σ : ℝ) (ha : a ≠ 0) (hu₁ : u₁ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun p ↦ (p.1, (-σ / u₁) * p.1 + (a / u₁) * p.2)
    invFun := fun q ↦ (q.1, (u₁ / a) * q.2 + (σ / a) * q.1)
    map_add' := fun _ _ ↦ Prod.ext rfl (by simp; ring)
    map_smul' := fun _ _ ↦ Prod.ext rfl (by simp; ring)
    left_inv := fun _ ↦ Prod.ext rfl (by dsimp; field_simp; ring)
    right_inv := fun _ ↦ Prod.ext rfl (by dsimp; field_simp; ring)
    continuous_toFun := continuous_fst.prodMk
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    continuous_invFun := continuous_fst.prodMk
      ((continuous_const.mul continuous_snd).add (continuous_const.mul continuous_fst)) }

/-- Non-vacuity witness for `deriv_toyZeta_at_zero_coupling_eq_zero`: by the 2D inverse function
theorem applied to $(c, u) \mapsto (c, a\ln u + b\ln(\sigma_{\max} - \sigma) - c\sigma/u)$, a
differentiable level-set family $c \mapsto V(c)$ inside `toyDomain VJ sigmaMax` exists near
$c = 0$. -/
theorem exists_smooth_toy_levelSet_family
    {a b VJ sigmaMax V₀ σ₀ σ : ℝ}
    (ha : 0 < a) (hV₀ : VJ < V₀) (hσ₀ : σ₀ < sigmaMax) (hσ : σ < sigmaMax) :
    ∃ V : ℝ → ℝ, DifferentiableAt ℝ V 0 ∧ VJ < V 0 ∧
      WithLp.toLp 2 ![V₀, σ₀] ∈ toyDomain VJ sigmaMax ∧
      (∀ᶠ c in 𝓝 (0 : ℝ),
        WithLp.toLp 2 ![V c, σ] ∈ toyDomain VJ sigmaMax ∧
        toyEntropy a b VJ sigmaMax c (WithLp.toLp 2 ![V c, σ]) =
          toyEntropy a b VJ sigmaMax c (WithLp.toLp 2 ![V₀, σ₀])) := by
  let u₀ : ℝ := V₀ - VJ
  have hu₀_pos : 0 < u₀ := sub_pos.mpr hV₀
  let u₁ : ℝ := u₀ * Real.exp ((b / a) * (Real.log (sigmaMax - σ₀) - Real.log (sigmaMax - σ)))
  have hu₁_pos : 0 < u₁ := mul_pos hu₀_pos (Real.exp_pos _)
  have hu₁_ne : u₁ ≠ 0 := hu₁_pos.ne'
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.1, a * Real.log p.2 + b * Real.log (sigmaMax - σ) - p.1 * σ / p.2)
  let L := toyCouplingEquiv a u₁ σ ha.ne' hu₁_ne
  have hΦ_strict : HasStrictFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, u₁) := by
    have hsnd := hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, u₁))
    have hfst := hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, u₁))
    have hlog := hsnd.log hu₁_ne
    have hinv := (hasStrictFDerivAt_inv hu₁_ne).comp (0, u₁) hsnd
    have hdiv := (hfst.mul_const σ).fun_mul hinv
    have h2 : HasStrictFDerivAt
        (fun p : ℝ × ℝ ↦ a * Real.log p.2 + b * Real.log (sigmaMax - σ) - p.1 * σ / p.2)
        ((-σ / u₁) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a / u₁) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (0, u₁) := by
      have hs :=
        ((hlog.const_mul a).fun_add (hasStrictFDerivAt_const (b * Real.log (sigmaMax - σ))
          (0, u₁))).fun_sub hdiv
      refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
      · simp only [div_eq_mul_inv]
      · refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', zero_apply, smul_eq_mul, zero_mul]
        field_simp; ring
    refine (hfst.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    exact Prod.ext rfl (by simp [L, toyCouplingEquiv])
  let Ψ : ℝ × ℝ → ℝ × ℝ := hΦ_strict.localInverse Φ L (0, u₁)
  let rhs : ℝ → ℝ := fun c ↦
    a * Real.log u₀ + b * Real.log (sigmaMax - σ₀) - c * σ₀ / u₀
  have hΦ_at : Φ (0, u₁) = (0, rhs 0) := by
    refine Prod.ext rfl ?_
    dsimp [Φ, rhs, u₁]
    rw [Real.log_mul hu₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp; ring
  let V : ℝ → ℝ := fun c ↦ VJ + (Ψ (c, rhs c)).2
  have hV_diff : DifferentiableAt ℝ V 0 := by
    have hrhs_diff : DifferentiableAt ℝ rhs 0 :=
      (differentiableAt_const _).sub (((differentiableAt_id).mul_const σ₀).div_const u₀)
    have hΨ_diff : DifferentiableAt ℝ Ψ (0, rhs 0) := by
      rw [← hΦ_at]; exact hΦ_strict.to_localInverse.differentiableAt
    exact (differentiableAt_const VJ).add
      ((hΨ_diff.comp 0 (differentiableAt_id.prodMk hrhs_diff)).snd)
  have hV_gt : VJ < V 0 := by
    have hΨ_at : Ψ (0, rhs 0) = (0, u₁) := by
      rw [← hΦ_at]; exact hΦ_strict.localInverse_apply_image
    dsimp [V]; rw [hΨ_at]; linarith
  have hdom0 : WithLp.toLp 2 ![V₀, σ₀] ∈ toyDomain VJ sigmaMax := by
    rw [mem_toyDomain_iff]; exact ⟨hV₀, hσ₀⟩
  have hV_ev : ∀ᶠ c in 𝓝 (0 : ℝ), VJ < V c :=
    hV_diff.continuousAt.eventually (lt_mem_nhds hV_gt)
  have hpair_cont : Continuous (fun c : ℝ ↦ (c, rhs c)) :=
    continuous_id.prodMk
      (continuous_const.sub ((continuous_id.mul continuous_const).div_const u₀))
  have hpair_at : (fun c : ℝ ↦ (c, rhs c)) 0 = Φ (0, u₁) := hΦ_at.symm
  have hpc : ContinuousAt (fun c : ℝ ↦ (c, rhs c)) 0 := hpair_cont.continuousAt
  have hev_rinv : ∀ᶠ c in 𝓝 (0 : ℝ), Φ (Ψ (c, rhs c)) = (c, rhs c) :=
    hpc (by rw [hpair_at]; exact hΦ_strict.eventually_right_inverse)
  refine ⟨V, hV_diff, hV_gt, hdom0, ?_⟩
  filter_upwards [hV_ev, hev_rinv] with c hVc hc
  refine ⟨(mem_toyDomain_iff VJ sigmaMax _).mpr ⟨by simpa using hVc, by simpa using hσ⟩, ?_⟩
  have h1 := congr_arg Prod.fst hc
  have h2 := congr_arg Prod.snd hc
  dsimp [Φ] at h1 h2
  rw [h1] at h2
  rw [toyEntropy_def, toyEntropy_def]
  dsimp only [V, rhs] at *
  simpa [u₀] using h2

/-- Benchmark joint-hypothesis witness combining `exists_smooth_toy_levelSet_family` and
`deriv_toyZeta_at_zero_coupling_eq_zero` at $(a, b, V_J, \sigma_{\max}, V_0, \sigma_0, \sigma) =
(1, 4/5, 16/25, 1, 39/50, 1/20, 1/10)$. -/
theorem exists_toy_levelSet_family_deriv_zero :
    ∃ V : ℝ → ℝ, DifferentiableAt ℝ V 0 ∧ 16 / 25 < V 0 ∧
      (∀ᶠ c in 𝓝 (0 : ℝ),
        toyEntropy 1 (4 / 5) (16 / 25) 1 c (WithLp.toLp 2 ![V c, 1 / 10]) =
          toyEntropy 1 (4 / 5) (16 / 25) 1 c (WithLp.toLp 2 ![39 / 50, 1 / 20])) ∧
      deriv (fun c ↦
        beta (toyEntropy 1 (4 / 5) (16 / 25) 1 c) 0 (WithLp.toLp 2 ![V c, 1 / 10]) /
          beta (toyEntropy 1 (4 / 5) (16 / 25) 1 c) 0 (WithLp.toLp 2 ![39 / 50, 1 / 20])) 0 =
        0 := by
  obtain ⟨V, hV_diff, hV_gt, _, hlev⟩ :=
    exists_smooth_toy_levelSet_family (a := 1) (b := 4 / 5) (VJ := 16 / 25) (sigmaMax := 1)
      (V₀ := 39 / 50) (σ₀ := 1 / 20) (σ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlev' := hlev.mono fun c hc ↦ hc.2
  exact ⟨V, hV_diff, hV_gt, hlev',
    deriv_toyZeta_at_zero_coupling_eq_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hV_diff hV_gt hlev'⟩

/-- Refutation of the universal non-zero linear-in-`c` weak-coupling expansion for `ζ₁(c)`
(SM S12.1 Eq. (S24), `main.tex:198`, `arXiv:2605.15653v1`): on the benchmark level-set family
through `(39/50, 1/20)` to `σ = 1/10`, `dζ₁/dc|_{c=0} = 0` rather than a nonzero linear slope. -/
theorem refute_toy_linear_coupling_expansion :
    ¬ (∃ k : ℝ, k ≠ 0 ∧
      ∃ V : ℝ → ℝ, DifferentiableAt ℝ V 0 ∧ 16 / 25 < V 0 ∧
        (∀ᶠ c in 𝓝 (0 : ℝ),
          toyEntropy 1 (4 / 5) (16 / 25) 1 c (WithLp.toLp 2 ![V c, 1 / 10]) =
            toyEntropy 1 (4 / 5) (16 / 25) 1 c (WithLp.toLp 2 ![39 / 50, 1 / 20])) ∧
        HasDerivAt (fun c ↦
          beta (toyEntropy 1 (4 / 5) (16 / 25) 1 c) 0 (WithLp.toLp 2 ![V c, 1 / 10]) /
            beta (toyEntropy 1 (4 / 5) (16 / 25) 1 c) 0 (WithLp.toLp 2 ![39 / 50, 1 / 20]))
          k 0) := by
  rintro ⟨k, hk_ne, V, hV_diff, hV_gt, hlev, hderiv⟩
  have hzero := deriv_toyZeta_at_zero_coupling_eq_zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hV_diff hV_gt hlev
  exact hk_ne (hderiv.deriv.symm.trans hzero)

end

end

end Papers.arxiv_2605_15653
