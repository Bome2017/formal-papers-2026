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

public import Papers.arxiv_2605_15653.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Level-Set Flow and MCTE Invariance

Sound geometric and analytical theorems for the entropy level-set flow ODEs, pullback of the
connection one-form $\omega_i$, closed-loop integral identity $\oint_\gamma \omega_i =
\oint_\gamma (g_{ii}/\beta_i^2)\, dS$, and Many-Channel Tolman--Ehrenfest invariance
$\zeta_i(t) T_i(\gamma(t)) = \lambda_i T_i(\gamma(a))$.

## Main declarations
- `Papers.arxiv_2605_15653.omegaPullback_eq_deriv_log_beta_add_deriv_entropy`: Exact decomposition
  $\gamma^*\omega_i = \frac{d}{dt}\log\beta_i(\gamma(t)) + (g_{ii}/\beta_i^2)(S \circ \gamma)'$.
- `Papers.arxiv_2605_15653.hasDerivAt_log_beta_of_levelSet`,
  `Papers.arxiv_2605_15653.omegaPullback_eq_deriv_log_beta_of_levelSet`: Level-set
  specialization $(S \circ \gamma)'(t) = 0$.
- `Papers.arxiv_2605_15653.hasDerivAt_beta_slice_levelSet`,
  `Papers.arxiv_2605_15653.hasDerivAt_beta_twoDim_levelSet`: Level-set flow slope ODEs
  (Eq. (1), `main.tex:48-53`).
- `Papers.arxiv_2605_15653.levelSet_coord_slope_twoDim`,
  `Papers.arxiv_2605_15653.hasDerivAt_coord_twoDim_levelSet`: Two-channel level-set tangent ODE
  $dq^i / dq^j = -\beta_j / \beta_i$ (SM Eq. (S17)).
- `Papers.arxiv_2605_15653.zetaAlongPath_eq_ratio_of_pos`,
  `Papers.arxiv_2605_15653.mcte_invariant_on_levelSet_of_pos`,
  `Papers.arxiv_2605_15653.zetaAlongPath_eq_ratio`,
  `Papers.arxiv_2605_15653.mcte_invariant_on_levelSet`: Explicit ratio and MCTE invariance
  (Eqs. (3)--(4), `main.tex:62-66, 72-76`, SM S9.3).
- `Papers.arxiv_2605_15653.omegaPullback_closedLoop_eq`: Closed-loop integral decomposition.

## Source correspondence
- `main.tex:48-53`: level-set flow slope ODEs.
- `main.tex:62-66, 72-76`, SM S9.1--S9.3:
  MCTE invariance and level-set parameterization.
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Matrix MeasureTheory
open scoped RealInnerProductSpace

private lemma continuousOn_beta_and_metric {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω) :
    (∀ i : Fin n, ContinuousOn (beta S i) Ω) ∧
      (∀ i j : Fin n, ContinuousOn (fun q ↦ ruppeinerMetric S q i j) Ω) := by
  have hf1 : ContinuousOn (fderiv ℝ S) Ω := hS.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ S)) Ω :=
    (hS.fderiv_of_isOpen hΩ (by norm_num)).continuousOn_fderiv_of_isOpen hΩ le_rfl
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hev : ContinuousOn (fun q ↦ fderiv ℝ S q (EuclideanSpace.single i 1)) Ω :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
        hf1
    refine hev.congr fun q _ ↦ ?_
    rw [beta_def]
  · have hev1 : ContinuousOn
        (fun q ↦ fderiv ℝ (fderiv ℝ S) q (EuclideanSpace.single j 1)) Ω :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hf2
    have hev2 : ContinuousOn
        (fun q ↦ -fderiv ℝ (fderiv ℝ S) q (EuclideanSpace.single j 1)
          (EuclideanSpace.single i 1)) Ω :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn hev1).neg
    refine hev2.congr fun q _ ↦ ?_
    rw [ruppeinerMetric_apply]

private lemma continuousOn_omegaPullback {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω) {i : Fin n}
    (hβi : ∀ s ∈ Set.uIcc a b, beta S i (γ s) ≠ 0)
    (hγΩ : ∀ s ∈ Set.uIcc a b, γ s ∈ Ω)
    (hγ_diff : ∀ s ∈ Set.uIcc a b, DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) (Set.uIcc a b)) :
    ContinuousOn (omegaPullback S i γ) (Set.uIcc a b) := by
  have ⟨hβ_cont, hg_cont⟩ := continuousOn_beta_and_metric hΩ hS
  have hγ_c : ContinuousOn γ (Set.uIcc a b) :=
    fun s hs ↦ (hγ_diff s hs).continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo γ (Set.uIcc a b) Ω := fun s hs ↦ hγΩ s hs
  have hcoeff : ∀ j : Fin n, ContinuousOn (fun s ↦ omegaCoeff S (γ s) i j) (Set.uIcc a b) := by
    intro j
    by_cases hji : j = i
    · subst hji
      exact (continuousOn_const (c := (0 : ℝ))).congr fun s _ ↦ omegaCoeff_self S (γ s) j
    · have hc1 : ContinuousOn (fun s ↦ ruppeinerMetric S (γ s) i i * beta S j (γ s) -
          ruppeinerMetric S (γ s) i j * beta S i (γ s)) (Set.uIcc a b) :=
        (((hg_cont i i).comp hγ_c hmaps).mul ((hβ_cont j).comp hγ_c hmaps)).sub
          (((hg_cont i j).comp hγ_c hmaps).mul ((hβ_cont i).comp hγ_c hmaps))
      have hc2 : ContinuousOn (fun s ↦ (beta S i (γ s)) ^ 2) (Set.uIcc a b) :=
        ((hβ_cont i).comp hγ_c hmaps).pow 2
      have hdiv : ContinuousOn (fun s ↦ (ruppeinerMetric S (γ s) i i * beta S j (γ s) -
          ruppeinerMetric S (γ s) i j * beta S i (γ s)) / (beta S i (γ s)) ^ 2)
          (Set.uIcc a b) :=
        hc1.div hc2 fun s hs ↦ pow_ne_zero 2 (hβi s hs)
      refine hdiv.congr fun s _ ↦ ?_
      rw [omegaCoeff_of_ne S (γ s) hji]
  have hsum : ContinuousOn
      (fun s ↦ ∑ j : Fin n, omegaCoeff S (γ s) i j * (deriv γ s) j) (Set.uIcc a b) := by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    have hdj : ContinuousOn (fun s ↦ (deriv γ s) j) (Set.uIcc a b) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp_continuousOn hγ_cont
    exact (hcoeff j).mul hdj
  refine hsum.congr fun s _ ↦ ?_
  rw [omegaPullback_def, omegaOneForm_apply]

/-- Exact pullback decomposition of the connection one-form along an arbitrary differentiable
curve $\gamma$:
$(\gamma^* \omega_i)(t) = \frac{d}{dt}\log\beta_i(\gamma(t))
  + \frac{g_{ii}(\gamma(t))}{\beta_i(\gamma(t))^2} \frac{d}{dt} S(\gamma(t))$. -/
theorem omegaPullback_eq_deriv_log_beta_add_deriv_entropy {n : ℕ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {t : ℝ} (hS : ContDiffAt ℝ 2 S (γ t)) (hβ : beta S i (γ t) ≠ 0)
    (hγ : DifferentiableAt ℝ γ t) :
    omegaPullback S i γ t =
      deriv (fun s ↦ Real.log (beta S i (γ s))) t +
        (ruppeinerMetric S (γ t) i i / (beta S i (γ t)) ^ 2) *
          deriv (fun s ↦ S (γ s)) t := by
  have hb : HasDerivAt (fun s ↦ beta S i (γ s))
      (-∑ j : Fin n, ruppeinerMetric S (γ t) i j * (deriv γ t) j) t :=
    hasDerivAt_beta_comp hS hγ.hasDerivAt i
  have hlog : HasDerivAt (fun s ↦ Real.log (beta S i (γ s)))
      ((-∑ j : Fin n, ruppeinerMetric S (γ t) i j * (deriv γ t) j) / beta S i (γ t)) t :=
    hb.log hβ
  have hSdiff : DifferentiableAt ℝ S (γ t) := hS.differentiableAt (by norm_num)
  have he : HasDerivAt (fun s ↦ S (γ s))
      (∑ j : Fin n, beta S j (γ t) * (deriv γ t) j) t :=
    hasDerivAt_entropy_comp hSdiff hγ.hasDerivAt
  rw [omegaPullback_def, omegaOneForm_apply, hlog.deriv, he.deriv]
  have hcoeff : ∀ j : Fin n, omegaCoeff S (γ t) i j =
      (ruppeinerMetric S (γ t) i i * beta S j (γ t) -
        ruppeinerMetric S (γ t) i j * beta S i (γ t)) / (beta S i (γ t)) ^ 2 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · rw [omegaCoeff_of_ne S (γ t) hji]
  simp_rw [hcoeff]
  have h1 : ∑ j : Fin n,
      (ruppeinerMetric S (γ t) i i * beta S j (γ t) -
        ruppeinerMetric S (γ t) i j * beta S i (γ t)) / (beta S i (γ t)) ^ 2 *
        (deriv γ t) j =
      (ruppeinerMetric S (γ t) i i / (beta S i (γ t)) ^ 2) *
          (∑ j : Fin n, beta S j (γ t) * (deriv γ t) j) -
        (∑ j : Fin n, ruppeinerMetric S (γ t) i j * (deriv γ t) j) / beta S i (γ t) := by
    simp only [sub_div, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
  rw [h1]
  ring

/-- Along a level-set direction where $(S \circ \gamma)'(t) = 0$, the logarithmic derivative
of $\beta_i \circ \gamma$ equals the pullback $(\gamma^* \omega_i)(t)$. -/
theorem hasDerivAt_log_beta_of_levelSet {n : ℕ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {t : ℝ} (hS : ContDiffAt ℝ 2 S (γ t)) (hβ : beta S i (γ t) ≠ 0)
    (hγ : DifferentiableAt ℝ γ t) (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t) :
    HasDerivAt (fun s ↦ Real.log (beta S i (γ s))) (omegaPullback S i γ t) t := by
  have hb : HasDerivAt (fun s ↦ beta S i (γ s))
      (-∑ j : Fin n, ruppeinerMetric S (γ t) i j * (deriv γ t) j) t :=
    hasDerivAt_beta_comp hS hγ.hasDerivAt i
  have hlog : HasDerivAt (fun s ↦ Real.log (beta S i (γ s)))
      ((-∑ j : Fin n, ruppeinerMetric S (γ t) i j * (deriv γ t) j) / beta S i (γ t)) t :=
    hb.log hβ
  have hdecomp := omegaPullback_eq_deriv_log_beta_add_deriv_entropy hS hβ hγ
  rw [hlevel.deriv, mul_zero, add_zero, hlog.deriv] at hdecomp
  rwa [← hdecomp] at hlog

/-- Along a level-set direction where $(S \circ \gamma)'(t) = 0$, the pullback equals
$\frac{d}{dt}\log\beta_i(\gamma(t))$. -/
theorem omegaPullback_eq_deriv_log_beta_of_levelSet {n : ℕ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {t : ℝ} (hS : ContDiffAt ℝ 2 S (γ t)) (hβ : beta S i (γ t) ≠ 0)
    (hγ : DifferentiableAt ℝ γ t) (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t) :
    omegaPullback S i γ t = deriv (fun s ↦ Real.log (beta S i (γ s))) t :=
  (hasDerivAt_log_beta_of_levelSet hS hβ hγ hlevel).deriv.symm

/-- Level-set flow slope ODE in the $(i, j)$ coordinate slice (Eq. (1), `main.tex:48-53`). -/
theorem hasDerivAt_beta_slice_levelSet {n : ℕ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} {i j : Fin n}
    (hS : ContDiffAt ℝ 2 S (γ t)) (hβ : beta S i (γ t) ≠ 0) (hij : i ≠ j)
    (hγ : HasDerivAt γ v t) (hslice : ∀ k : Fin n, k ≠ i → k ≠ j → v k = 0)
    (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t) :
    HasDerivAt (fun s ↦ beta S i (γ s)) (levelSetFlowSlope S (γ t) i j * v j) t := by
  have he : HasDerivAt (fun s ↦ S (γ s)) (∑ k : Fin n, beta S k (γ t) * v k) t :=
    hasDerivAt_entropy_comp (hS.differentiableAt (by norm_num)) hγ
  have hsum_zero : ∑ k : Fin n, beta S k (γ t) * v k = 0 := he.unique hlevel
  have hS_two : ∑ k : Fin n, beta S k (γ t) * v k =
      beta S i (γ t) * v i + beta S j (γ t) * v j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k = i ∨ k = j)]
    have hrest : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬(k = i ∨ k = j)),
        beta S k (γ t) * v k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
      rw [hslice k hk.1 hk.2, mul_zero]
    rw [hrest, add_zero]
    have hpair : Finset.univ.filter (fun k : Fin n ↦ k = i ∨ k = j) = {i, j} := by
      ext k; simp
    rw [hpair, Finset.sum_pair hij]
  have hvi : beta S i (γ t) * v i + beta S j (γ t) * v j = 0 := by
    rw [← hS_two, hsum_zero]
  have hb := hasDerivAt_beta_comp hS hγ i
  have hB_two : ∑ k : Fin n, ruppeinerMetric S (γ t) i k * v k =
      ruppeinerMetric S (γ t) i i * v i + ruppeinerMetric S (γ t) i j * v j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k = i ∨ k = j)]
    have hrest : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬(k = i ∨ k = j)),
        ruppeinerMetric S (γ t) i k * v k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk
      rw [hslice k hk.1 hk.2, mul_zero]
    rw [hrest, add_zero]
    have hpair : Finset.univ.filter (fun k : Fin n ↦ k = i ∨ k = j) = {i, j} := by
      ext k; simp
    rw [hpair, Finset.sum_pair hij]
  have hval : -∑ k : Fin n, ruppeinerMetric S (γ t) i k * v k =
      levelSetFlowSlope S (γ t) i j * v j := by
    rw [hB_two, levelSetFlowSlope_def]
    have hvi' : v i = -(beta S j (γ t) * v j) / beta S i (γ t) := by
      apply eq_div_of_mul_eq hβ
      linarith
    rw [hvi']
    field_simp
    ring
  rwa [hval] at hb

/-- Two-channel specialization of the level-set flow slope ODE (Eq. (1), `main.tex:48-53`). -/
theorem hasDerivAt_beta_twoDim_levelSet
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} {i j : Fin 2}
    (hS : ContDiffAt ℝ 2 S (γ t)) (hβ : beta S i (γ t) ≠ 0) (hij : i ≠ j)
    (hγ : HasDerivAt γ v t) (hvj : v j = 1)
    (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t) :
    HasDerivAt (fun s ↦ beta S i (γ s)) (levelSetFlowSlope S (γ t) i j) t := by
  have hslice : ∀ k : Fin 2, k ≠ i → k ≠ j → v k = 0 := by
    intro k hki hkj
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  simpa [hvj] using hasDerivAt_beta_slice_levelSet hS hβ hij hγ hslice hlevel

/-- Tangent slope identity on a two-channel entropy level set: along $dS = 0$ with $v_j = 1$,
$v_i = -\beta_j / \beta_i$ (SM S9.1 Eq. (S17)). -/
theorem levelSet_coord_slope_twoDim
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} {i j : Fin 2}
    (hS : DifferentiableAt ℝ S (γ t)) (hβ : beta S i (γ t) ≠ 0) (hij : i ≠ j)
    (hγ : HasDerivAt γ v t) (hvj : v j = 1)
    (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t) :
    v i = -(beta S j (γ t) / beta S i (γ t)) := by
  have he : HasDerivAt (fun s ↦ S (γ s)) (∑ k : Fin 2, beta S k (γ t) * v k) t :=
    hasDerivAt_entropy_comp hS hγ
  have hsum : ∑ k : Fin 2, beta S k (γ t) * v k = 0 := he.unique hlevel
  have htwo : ∑ k : Fin 2, beta S k (γ t) * v k =
      beta S i (γ t) * v i + beta S j (γ t) * v j := by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, add_comm]
  rw [htwo, hvj, mul_one] at hsum
  apply eq_neg_of_add_eq_zero_left
  field_simp
  linarith

/-- Coordinate derivative along a two-channel entropy level set parameterized by channel `j`
(SM S9.1 Eq. (S17)): $\frac{dq^i}{dq^j} = -\frac{\beta_j}{\beta_i}$. -/
theorem hasDerivAt_coord_twoDim_levelSet
    {S : EuclideanSpace ℝ (Fin 2) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} {i j : Fin 2}
    (hS : DifferentiableAt ℝ S (γ t)) (hβ : beta S i (γ t) ≠ 0) (hij : i ≠ j)
    (hγ : DifferentiableAt ℝ γ t) (hcoord : HasDerivAt (fun s ↦ γ s j) 1 t)
    (hlevel : HasDerivAt (fun s ↦ S (γ s)) 0 t) :
    HasDerivAt (fun s ↦ γ s i) (-(beta S j (γ t) / beta S i (γ t))) t := by
  have hj : HasDerivAt (fun s ↦ γ s j) (deriv γ t j) t :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hvj : deriv γ t j = 1 := hj.unique hcoord
  have hvi := levelSet_coord_slope_twoDim hS hβ hij hγ.hasDerivAt hvj hlevel
  rw [← hvi]
  exact (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt

/-- Explicit ratio formula for the coupling coefficient $\zeta_i$ along an entropy level set
assuming only positivity of channel `i`'s intensity $\beta_i$ along the curve
(Eq. (4), `main.tex:72-76`, SM S9.3). -/
theorem zetaAlongPath_eq_ratio_of_pos {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {lam a t : ℝ} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hβi : ∀ s ∈ Set.uIcc a t, 0 < beta S i (γ s))
    (hγΩ : ∀ s ∈ Set.uIcc a t, γ s ∈ Ω)
    (hγ_diff : ∀ s ∈ Set.uIcc a t, DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) (Set.uIcc a t))
    (hlevel : ∀ s ∈ Set.uIcc a t, HasDerivAt (fun u ↦ S (γ u)) 0 s) :
    zetaAlongPath S i lam γ a t = lam * (beta S i (γ t) / beta S i (γ a)) := by
  have hderiv : ∀ s ∈ Set.uIcc a t,
      HasDerivAt (fun u ↦ Real.log (beta S i (γ u))) (omegaPullback S i γ s) s :=
    fun s hs ↦ hasDerivAt_log_beta_of_levelSet (hS.contDiffAt (hΩ.mem_nhds (hγΩ s hs)))
      (hβi s hs).ne' (hγ_diff s hs) (hlevel s hs)
  have hint : IntervalIntegrable (omegaPullback S i γ) volume a t :=
    (continuousOn_omegaPullback hΩ hS (fun s hs ↦ (hβi s hs).ne')
      hγΩ hγ_diff hγ_cont).intervalIntegrable
  have hftc : ∫ s in a..t, omegaPullback S i γ s =
      Real.log (beta S i (γ t)) - Real.log (beta S i (γ a)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hbt : 0 < beta S i (γ t) := hβi t Set.right_mem_uIcc
  have hba : 0 < beta S i (γ a) := hβi a Set.left_mem_uIcc
  rw [zetaAlongPath_def, hftc, Real.exp_sub, Real.exp_log hbt, Real.exp_log hba]

/-- Single-channel MCTE invariance along an entropy level set requiring only $0 < \beta_i$ along
the curve (Eq. (3), `main.tex:62-66`, SM Eq. (S22)). -/
theorem mcte_invariant_on_levelSet_of_pos {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {lam a t : ℝ} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hβi : ∀ s ∈ Set.uIcc a t, 0 < beta S i (γ s))
    (hγΩ : ∀ s ∈ Set.uIcc a t, γ s ∈ Ω)
    (hγ_diff : ∀ s ∈ Set.uIcc a t, DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) (Set.uIcc a t))
    (hlevel : ∀ s ∈ Set.uIcc a t, HasDerivAt (fun u ↦ S (γ u)) 0 s) :
    zetaAlongPath S i lam γ a t * temp S i (γ t) = lam * temp S i (γ a) := by
  have hbt : beta S i (γ t) ≠ 0 := (hβi t Set.right_mem_uIcc).ne'
  rw [zetaAlongPath_eq_ratio_of_pos hΩ hS hβi hγΩ hγ_diff hγ_cont hlevel, temp_def, temp_def]
  field_simp

/-- Explicit ratio formula for the coupling coefficient $\zeta_i$ along an entropy level set
under `IsConcaveEntropyOn` (Eq. (4), `main.tex:72-76`, SM S9.3). -/
theorem zetaAlongPath_eq_ratio {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {lam a t : ℝ} (hS : IsConcaveEntropyOn S Ω)
    (hγΩ : ∀ s ∈ Set.uIcc a t, γ s ∈ Ω)
    (hγ_diff : ∀ s ∈ Set.uIcc a t, DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) (Set.uIcc a t))
    (hlevel : ∀ s ∈ Set.uIcc a t, HasDerivAt (fun u ↦ S (γ u)) 0 s) :
    zetaAlongPath S i lam γ a t = lam * (beta S i (γ t) / beta S i (γ a)) :=
  zetaAlongPath_eq_ratio_of_pos hS.isOpen hS.contDiffOn
    (fun s hs ↦ hS.beta_pos (hγΩ s hs) i) hγΩ hγ_diff hγ_cont hlevel

/-- General $n$-channel Many-Channel Tolman--Ehrenfest invariance along an entropy level set:
$\zeta_i(t) T_i(\gamma(t)) = \lambda_i T_i(\gamma(a))$ (Eq. (3), `main.tex:62-66`). -/
theorem mcte_invariant_on_levelSet {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {lam a t : ℝ} (hS : IsConcaveEntropyOn S Ω)
    (hγΩ : ∀ s ∈ Set.uIcc a t, γ s ∈ Ω)
    (hγ_diff : ∀ s ∈ Set.uIcc a t, DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) (Set.uIcc a t))
    (hlevel : ∀ s ∈ Set.uIcc a t, HasDerivAt (fun u ↦ S (γ u)) 0 s) :
    zetaAlongPath S i lam γ a t * temp S i (γ t) = lam * temp S i (γ a) :=
  mcte_invariant_on_levelSet_of_pos hS.isOpen hS.contDiffOn
    (fun s hs ↦ hS.beta_pos (hγΩ s hs) i) hγΩ hγ_diff hγ_cont hlevel

/-- Closed-loop integral decomposition of the connection one-form $\omega_i$:
$\oint_\gamma \omega_i = \oint_\gamma \frac{g_{ii}}{\beta_i^2} \frac{d}{ds} S(\gamma(s))\, ds$.
In particular, $\oint_\gamma \omega_i = 0$ on every closed entropy level-set loop. -/
theorem omegaPullback_closedLoop_eq {n : ℕ} {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {i : Fin n} {a b : ℝ} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hβi : ∀ s ∈ Set.uIcc a b, beta S i (γ s) ≠ 0)
    (hγΩ : ∀ s ∈ Set.uIcc a b, γ s ∈ Ω)
    (hγ_diff : ∀ s ∈ Set.uIcc a b, DifferentiableAt ℝ γ s)
    (hγ_cont : ContinuousOn (deriv γ) (Set.uIcc a b)) (hloop : γ a = γ b) :
    ∫ s in a..b, omegaPullback S i γ s =
      ∫ s in a..b,
        (ruppeinerMetric S (γ s) i i / (beta S i (γ s)) ^ 2) *
          deriv (fun u ↦ S (γ u)) s := by
  have ⟨hβ_cont, hg_cont⟩ := continuousOn_beta_and_metric hΩ hS
  have hγ_c : ContinuousOn γ (Set.uIcc a b) :=
    fun s hs ↦ (hγ_diff s hs).continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo γ (Set.uIcc a b) Ω := fun s hs ↦ hγΩ s hs
  let f1 : ℝ → ℝ := fun s ↦ deriv (fun u ↦ Real.log (beta S i (γ u))) s
  let f2 : ℝ → ℝ := fun s ↦
    (ruppeinerMetric S (γ s) i i / (beta S i (γ s)) ^ 2) * deriv (fun u ↦ S (γ u)) s
  have hlog_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun u ↦ Real.log (beta S i (γ u))) (f1 s) s := by
    intro s hs
    have hb := hasDerivAt_beta_comp (hS.contDiffAt (hΩ.mem_nhds (hγΩ s hs)))
      (hγ_diff s hs).hasDerivAt i
    have hlog := hb.log (hβi s hs)
    have heq : f1 s = (-∑ j : Fin n, ruppeinerMetric S (γ s) i j * (deriv γ s) j) /
        beta S i (γ s) := hlog.deriv
    rwa [heq]
  have hf1_eq : ∀ s ∈ Set.uIcc a b,
      f1 s = (-∑ j : Fin n, ruppeinerMetric S (γ s) i j * (deriv γ s) j) /
        beta S i (γ s) := by
    intro s hs
    have hb := hasDerivAt_beta_comp (hS.contDiffAt (hΩ.mem_nhds (hγΩ s hs)))
      (hγ_diff s hs).hasDerivAt i
    exact (hb.log (hβi s hs)).deriv
  have hf1_cont : ContinuousOn f1 (Set.uIcc a b) := by
    have hc : ContinuousOn (fun s ↦
        (-∑ j : Fin n, ruppeinerMetric S (γ s) i j * (deriv γ s) j) / beta S i (γ s))
        (Set.uIcc a b) := by
      refine ContinuousOn.div ?_ ((hβ_cont i).comp hγ_c hmaps) hβi
      refine ContinuousOn.neg (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
      exact ((hg_cont i j).comp hγ_c hmaps).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp_continuousOn hγ_cont)
    exact hc.congr fun s hs ↦ hf1_eq s hs
  have hf2_eq : ∀ s ∈ Set.uIcc a b,
      f2 s = (ruppeinerMetric S (γ s) i i / (beta S i (γ s)) ^ 2) *
        (∑ j : Fin n, beta S j (γ s) * (deriv γ s) j) := by
    intro s hs
    have he := hasDerivAt_entropy_comp
      ((hS.contDiffAt (hΩ.mem_nhds (hγΩ s hs))).differentiableAt (by norm_num))
      (hγ_diff s hs).hasDerivAt
    dsimp only [f2]
    rw [he.deriv]
  have hf2_cont : ContinuousOn f2 (Set.uIcc a b) := by
    have hc : ContinuousOn (fun s ↦
        (ruppeinerMetric S (γ s) i i / (beta S i (γ s)) ^ 2) *
          (∑ j : Fin n, beta S j (γ s) * (deriv γ s) j)) (Set.uIcc a b) := by
      refine ContinuousOn.mul ?_ (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
      · exact ((hg_cont i i).comp hγ_c hmaps).div (((hβ_cont i).comp hγ_c hmaps).pow 2)
          fun s hs ↦ pow_ne_zero 2 (hβi s hs)
      · exact ((hβ_cont j).comp hγ_c hmaps).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp_continuousOn hγ_cont)
    exact hc.congr fun s hs ↦ hf2_eq s hs
  have hcongr : ∫ s in a..b, omegaPullback S i γ s = ∫ s in a..b, (f1 s + f2 s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    exact omegaPullback_eq_deriv_log_beta_add_deriv_entropy
      (hS.contDiffAt (hΩ.mem_nhds (hγΩ s hs))) (hβi s hs) (hγ_diff s hs)
  have hadd : ∫ s in a..b, (f1 s + f2 s) =
      (∫ s in a..b, f1 s) + (∫ s in a..b, f2 s) :=
    intervalIntegral.integral_add hf1_cont.intervalIntegrable hf2_cont.intervalIntegrable
  have hftc : ∫ s in a..b, f1 s =
      Real.log (beta S i (γ b)) - Real.log (beta S i (γ a)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hf1_cont.intervalIntegrable
  rw [hcongr, hadd, hftc, hloop, sub_self, zero_add]

end

end

end Papers.arxiv_2605_15653
