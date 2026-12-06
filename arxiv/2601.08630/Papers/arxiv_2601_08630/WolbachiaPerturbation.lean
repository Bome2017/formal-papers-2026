module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630v1, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.AsymptoticOCP
public import Papers.arxiv_2601_08630.SeparatedOCP
public import Papers.arxiv_2601_08630.UniquenessRegimes
public import Papers.arxiv_2601_08630.WolbachiaModel

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-Death Reduction and Small-`η` Perturbation for the *Wolbachia* Model

Formalizes Section 4.2 (`proposition_death_rates_equal`, `application_wolbachia.tex:185-205`)
and Section 4.3 (`lemma_ecart_solper_thetabar`, `application_wolbachia.tex:213-324`) under
standard Lean axioms:

* Equal death rates `d₁ = d₂` reduce `wolbachiaF params K` to a separated-variables bistable ODE,
  yielding uniqueness and non-attractivity of `p^T ≡ θ̄` and equivalence between Problem `(𝒫_eq)`
  (`main_results.tex:230`) and minimizing `K` (`proposition_death_rates_equal`).
* Small positive mortality differences `η = d₂ - d₁ > 0` yield a unique, non-attractive
  `T`-periodic solution `p^T_η` strictly in `(0, 1)` together with the uniform `O(η)` bound
  `|p^T_η(t) - θ̄_d| ≤ C₄ * η` (`lemma_ecart_solper_thetabar`).

## Main declarations

* `Papers.arxiv_2601_08630.equalDeathParams`, `perturbedWolbachiaParams`,
  `wolbachiaF_perturbed_decomp`.
* `Papers.arxiv_2601_08630.proposition_death_rates_equal`.
* `Papers.arxiv_2601_08630.lemma_ecart_solper_thetabar`.

## Source correspondence

* `application_wolbachia.tex`: Proposition
  `death_rates_equal` (`application_wolbachia.tex:185-205`) and Lemma `ecart_solper_thetabar`
  (`application_wolbachia.tex:213-324`).

## Formalization Notes

None (regularity hypotheses use sharp `(H12)` (`hyp_Kreg`) / `(H1')` from `WolbachiaModel`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

/-! ### Parameter reductions and separated-variables equal-death regime -/

/-- Equal-death parameter choice obtained from `params` by setting `d₁ := params.d2`. -/
noncomputable def equalDeathParams (params : WolbachiaParams) : WolbachiaParams where
  b1 := params.b1
  b2 := params.b2
  d1 := params.d2
  d2 := params.d2
  sh := params.sh
  d1_pos := params.d2_pos
  d1_le_d2 := le_rfl
  d1_lt_b1 := params.d2_lt_b2.trans params.b2_lt_b1
  d2_lt_b2 := params.d2_lt_b2
  b2_lt_b1 := params.b2_lt_b1
  sh_pos := params.sh_pos
  sh_le_one := params.sh_le_one
  ci_cond := by
    refine params.ci_cond.trans_le ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right params.d1_le_d2 params.b2_pos.le)
      params.d2_mul_b1_pos.le

@[simp]
theorem equalDeathParams_b1 (params : WolbachiaParams) :
    (equalDeathParams params).b1 = params.b1 := by rfl

@[simp]
theorem equalDeathParams_b2 (params : WolbachiaParams) :
    (equalDeathParams params).b2 = params.b2 := by rfl

@[simp]
theorem equalDeathParams_d2 (params : WolbachiaParams) :
    (equalDeathParams params).d2 = params.d2 := by rfl

@[simp]
theorem equalDeathParams_sh (params : WolbachiaParams) :
    (equalDeathParams params).sh = params.sh := by rfl

theorem equalDeathParams_d1_eq_d2 (params : WolbachiaParams) :
    (equalDeathParams params).d1 = (equalDeathParams params).d2 := by rfl

theorem equalDeathParams_denom (params : WolbachiaParams) (p : ℝ) :
    wolbachiaDenom (equalDeathParams params) p = wolbachiaDenom params p := by
  simp only [wolbachiaDenom_apply, equalDeathParams_b1, equalDeathParams_b2, equalDeathParams_sh]

theorem equalDeathParams_g (params : WolbachiaParams) (p : ℝ) :
    wolbachiaG (equalDeathParams params) p = wolbachiaG params p := by
  simp only [wolbachiaG_apply, equalDeathParams_b1, equalDeathParams_sh, equalDeathParams_denom]

/-- Perturbed *Wolbachia* parameters with `d₁ := base.d2 - η` for small `η > 0`. -/
noncomputable def perturbedWolbachiaParams (base : WolbachiaParams) {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < base.d2)
    (hη_ci : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)) :
    WolbachiaParams where
  b1 := base.b1
  b2 := base.b2
  d1 := base.d2 - η
  d2 := base.d2
  sh := base.sh
  d1_pos := sub_pos.mpr hη_lt
  d1_le_d2 := sub_le_self _ hη_pos.le
  d1_lt_b1 := (sub_le_self _ hη_pos.le).trans_lt (base.d2_lt_b2.trans base.b2_lt_b1)
  d2_lt_b2 := base.d2_lt_b2
  b2_lt_b1 := base.b2_lt_b1
  sh_pos := base.sh_pos
  sh_le_one := base.sh_le_one
  ci_cond := hη_ci

@[simp]
theorem perturbedWolbachiaParams_b1 (base : WolbachiaParams) {η : ℝ}
    (h1 : 0 < η) (h2 : η < base.d2)
    (h3 : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)) :
    (perturbedWolbachiaParams base h1 h2 h3).b1 = base.b1 := by rfl

@[simp]
theorem perturbedWolbachiaParams_b2 (base : WolbachiaParams) {η : ℝ}
    (h1 : 0 < η) (h2 : η < base.d2)
    (h3 : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)) :
    (perturbedWolbachiaParams base h1 h2 h3).b2 = base.b2 := by rfl

@[simp]
theorem perturbedWolbachiaParams_d2 (base : WolbachiaParams) {η : ℝ}
    (h1 : 0 < η) (h2 : η < base.d2)
    (h3 : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)) :
    (perturbedWolbachiaParams base h1 h2 h3).d2 = base.d2 := by rfl

@[simp]
theorem perturbedWolbachiaParams_sh (base : WolbachiaParams) {η : ℝ}
    (h1 : 0 < η) (h2 : η < base.d2)
    (h3 : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)) :
    (perturbedWolbachiaParams base h1 h2 h3).sh = base.sh := by rfl

theorem perturbedWolbachiaParams_denom (base : WolbachiaParams) {η : ℝ}
    (h1 : 0 < η) (h2 : η < base.d2)
    (h3 : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)) (p : ℝ) :
    wolbachiaDenom (perturbedWolbachiaParams base h1 h2 h3) p = wolbachiaDenom base p := by
  simp only [wolbachiaDenom_apply, perturbedWolbachiaParams_b1, perturbedWolbachiaParams_b2,
    perturbedWolbachiaParams_sh]

theorem perturbedWolbachiaParams_alpha (base : WolbachiaParams) {η : ℝ}
    (h1 : 0 < η) (h2 : η < base.d2)
    (h3 : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)) (K : ℝ → ℝ) (t : ℝ) :
    wolbachiaAlpha (perturbedWolbachiaParams base h1 h2 h3) K t = wolbachiaAlpha base K t := by
  simp only [wolbachiaAlpha_apply, perturbedWolbachiaParams_b1, perturbedWolbachiaParams_d2,
    perturbedWolbachiaParams_sh]

theorem perturbedWolbachiaParams_g (base : WolbachiaParams) {η : ℝ}
    (h1 : 0 < η) (h2 : η < base.d2)
    (h3 : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)) (p : ℝ) :
    wolbachiaG (perturbedWolbachiaParams base h1 h2 h3) p = wolbachiaG base p := by
  simp only [wolbachiaG_apply, perturbedWolbachiaParams_b1, perturbedWolbachiaParams_sh,
    perturbedWolbachiaParams_denom]

/-- Exact linear perturbation identity `f_η(t, p) = f₀(t, p) - η * b₂⁰ * kernel(p)`. -/
theorem wolbachiaF_perturbed_decomp (base : WolbachiaParams) (hbase : base.d1 = base.d2)
    {η : ℝ} (h1 : 0 < η) (h2 : η < base.d2)
    (h3 : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1))
    (K : ℝ → ℝ) (t p : ℝ) :
    wolbachiaF (perturbedWolbachiaParams base h1 h2 h3) K t p =
      wolbachiaF base K t p - η * base.b2 * (p * (1 - p) / wolbachiaDenom base p) := by
  have hβ1 := wolbachiaBeta_decomp (perturbedWolbachiaParams base h1 h2 h3) K t
  have hβ0 := wolbachiaBeta_decomp base K t
  have hsub : (perturbedWolbachiaParams base h1 h2 h3).d2 -
      (perturbedWolbachiaParams base h1 h2 h3).d1 = η := by
    dsimp [perturbedWolbachiaParams]; ring
  rw [wolbachiaF_apply, wolbachiaF_apply, hβ1, hβ0, hsub, hbase, sub_self, zero_mul, add_zero]
  simp only [perturbedWolbachiaParams_denom, perturbedWolbachiaParams_alpha]
  dsimp [perturbedWolbachiaParams]
  ring

private noncomputable def wolbachiaEqualProfile (params : WolbachiaParams) (p : ℝ) : ℝ :=
  (p * (1 - p) / wolbachiaDenom params p) * (p - wolbachiaThetaBar params)

private lemma wolbachiaEqualProfile_contDiff (params : WolbachiaParams) :
    ContDiffOn ℝ 2 (wolbachiaEqualProfile params) (Icc (0 : ℝ) 1) := by
  have hden : ContDiffOn ℝ 2 (wolbachiaDenom params) (Icc (0 : ℝ) 1) := by
    have heq : wolbachiaDenom params = fun p ↦
        params.b1 * (1 - p) * (1 - params.sh * p) + params.b2 * p := wolbachiaDenom_def params
    rw [heq]
    exact (((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).mul
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))).add
      (contDiffOn_const.mul contDiffOn_id))
  have hnum : ContDiffOn ℝ 2 (fun p : ℝ ↦ p * (1 - p)) (Icc (0 : ℝ) 1) :=
    contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  exact (hnum.div hden fun _ hp ↦ wolbachiaDenom_ne_zero params hp).mul
    (contDiffOn_id.sub contDiffOn_const)

private lemma wolbachiaEqualProfile_hyps (params : WolbachiaParams) :
    wolbachiaEqualProfile params 0 = 0 ∧
    wolbachiaEqualProfile params 1 = 0 ∧
    wolbachiaEqualProfile params (wolbachiaThetaBar params) = 0 ∧
    derivWithin (wolbachiaEqualProfile params) (Icc (0 : ℝ) 1) 0 < 0 ∧
    derivWithin (wolbachiaEqualProfile params) (Icc (0 : ℝ) 1) 1 < 0 ∧
    0 < derivWithin (wolbachiaEqualProfile params) (Icc (0 : ℝ) 1) (wolbachiaThetaBar params) ∧
    (∀ p ∈ Ioo (0 : ℝ) (wolbachiaThetaBar params), wolbachiaEqualProfile params p < 0) ∧
    (∀ p ∈ Ioo (wolbachiaThetaBar params) 1, 0 < wolbachiaEqualProfile params p) := by
  set θ := wolbachiaThetaBar params
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := wolbachiaThetaBar_mem_Ioo params
  have hden_cd : ContDiff ℝ 2 (wolbachiaDenom params) := by
    have heq : wolbachiaDenom params = fun p ↦
        params.b1 * (1 - p) * (1 - params.sh * p) + params.b2 * p := wolbachiaDenom_def params
    rw [heq]
    exact (((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul contDiff_id))
  have hd_den : ∀ p : ℝ, DifferentiableAt ℝ (wolbachiaDenom params) p :=
    fun p ↦ (hden_cd.differentiable (by norm_num)) p
  have hd_at_0 : HasDerivWithinAt (wolbachiaEqualProfile params)
      ((1 / params.b1) * (-θ)) (Icc (0 : ℝ) 1) 0 := by
    let Q0 : ℝ → ℝ := fun p ↦ ((1 - p) / wolbachiaDenom params p) * (p - θ)
    have hd_Q0 : DifferentiableAt ℝ Q0 0 :=
      (((differentiableAt_const (1 : ℝ) |>.sub differentiableAt_id).div (hd_den 0)
        (by rw [wolbachiaDenom_zero]; exact params.b1_pos.ne')).mul
        (differentiableAt_id.sub (differentiableAt_const θ)))
    have hmul := ((hasDerivAt_id (0 : ℝ)).mul hd_Q0.hasDerivAt).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    have hcongr : EqOn (fun p ↦ p * Q0 p) (wolbachiaEqualProfile params) (Icc (0 : ℝ) 1) := by
      intro p _; dsimp only [Q0, wolbachiaEqualProfile]; ring
    refine (hmul.congr hcongr.symm (hcongr (left_mem_Icc.mpr zero_le_one)).symm).congr_deriv ?_
    simp [Q0]
  have hd_at_1 : HasDerivWithinAt (wolbachiaEqualProfile params)
      (-(1 / params.b2) * (1 - θ)) (Icc (0 : ℝ) 1) 1 := by
    let Q1 : ℝ → ℝ := fun p ↦ (p / wolbachiaDenom params p) * (p - θ)
    have hd_Q1 : DifferentiableAt ℝ Q1 1 :=
      ((differentiableAt_id.div (hd_den 1)
        (by rw [wolbachiaDenom_one]; exact params.b2_pos.ne')).mul
        (differentiableAt_id.sub (differentiableAt_const θ)))
    have h1mp : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) 1 :=
      (hasDerivAt_id (1 : ℝ)).const_sub 1
    have hmul := (h1mp.mul hd_Q1.hasDerivAt).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hcongr : EqOn (fun p ↦ (1 - p) * Q1 p) (wolbachiaEqualProfile params) (Icc (0 : ℝ) 1) := by
      intro p _; dsimp only [Q1, wolbachiaEqualProfile]; ring
    refine (hmul.congr hcongr.symm (hcongr (right_mem_Icc.mpr zero_le_one)).symm).congr_deriv ?_
    simp [Q1]
  have hd_at_θ : HasDerivWithinAt (wolbachiaEqualProfile params)
      (θ * (1 - θ) / wolbachiaDenom params θ) (Icc (0 : ℝ) 1) θ := by
    let Qθ : ℝ → ℝ := fun p ↦ p * (1 - p) / wolbachiaDenom params p
    have hd_Qθ : DifferentiableAt ℝ Qθ θ :=
      ((differentiableAt_id.mul (differentiableAt_const (1 : ℝ) |>.sub differentiableAt_id)).div
        (hd_den θ) (wolbachiaDenom_ne_zero params (Ioo_subset_Icc_self hθ)))
    have hlin : HasDerivAt (fun p : ℝ ↦ p - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
    have hmul := (hd_Qθ.hasDerivAt.mul hlin).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    have hcongr : EqOn (fun p ↦ Qθ p * (p - θ)) (wolbachiaEqualProfile params) (Icc (0 : ℝ) 1) :=
      fun _ _ ↦ rfl
    refine (hmul.congr hcongr.symm (hcongr (Ioo_subset_Icc_self hθ)).symm).congr_deriv ?_
    simp [Qθ]
  refine ⟨by simp [wolbachiaEqualProfile], by simp [wolbachiaEqualProfile],
    by simp [wolbachiaEqualProfile, θ], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_at_0.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one))]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr params.b1_pos) (neg_neg_of_pos hθ.1)
  · rw [hd_at_1.derivWithin (uniqueDiffOn_Icc_zero_one 1 (right_mem_Icc.mpr zero_le_one))]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr params.b2_pos)) (sub_pos.mpr hθ.2)
  · rw [hd_at_θ.derivWithin (uniqueDiffOn_Icc_zero_one θ (Ioo_subset_Icc_self hθ))]
    exact div_pos (mul_pos hθ.1 (sub_pos.mpr hθ.2))
      (wolbachiaDenom_pos params (Ioo_subset_Icc_self hθ))
  · intro p hp
    have hpIcc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, (hp.2.trans hθ.2).le⟩
    have hfac : 0 < p * (1 - p) / wolbachiaDenom params p :=
      div_pos (mul_pos hp.1 (sub_pos.mpr (hp.2.trans hθ.2))) (wolbachiaDenom_pos params hpIcc)
    exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr hp.2)
  · intro p hp
    have hpIcc : p ∈ Icc (0 : ℝ) 1 := ⟨(hθ.1.trans hp.1).le, hp.2.le⟩
    have hfac : 0 < p * (1 - p) / wolbachiaDenom params p :=
      div_pos (mul_pos (hθ.1.trans hp.1) (sub_pos.mpr hp.2)) (wolbachiaDenom_pos params hpIcc)
    exact mul_pos hfac (sub_pos.mpr hp.1)

/-- **Proposition `death_rates_equal`** (`application_wolbachia.tex:185-205`):
when `d₁ = d₂`, `wolbachiaF params K` reduces to separated variables, has the unique
(non-attractive) `T`-periodic solution `p^T ≡ θ̄` in `(0, 1)`, and minimizing `K · G ∘ p^T_M` on
`[0, T]` is equivalent to minimizing `K` on `[0, T]`. -/
theorem proposition_death_rates_equal (params : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hd : params.d1 = params.d2) (hK : HasC2CarryingCapacity K T) :
    IsPeriodicOdefSol (wolbachiaF params K) T (fun _ ↦ wolbachiaThetaBar params) ∧
    ¬ IsAttractivePeriodicSol (wolbachiaF params K) T (fun _ ↦ wolbachiaThetaBar params) ∧
    (∀ q : ℝ → ℝ, IsPeriodicOdefSol (wolbachiaF params K) T q →
      (∀ t ∈ Ici (0 : ℝ), q t ∈ Ioo (0 : ℝ) 1) →
      ∀ t ∈ Ici (0 : ℝ), q t = wolbachiaThetaBar params) ∧
    (∀ t ∈ Ici (0 : ℝ), maximalPeriodicSol (wolbachiaF params K) T t = wolbachiaThetaBar params) ∧
    (∀ t₀ ∈ Icc (0 : ℝ) T,
      IsMinOn (eqObjective (wolbachiaF params K) (wolbachiaG params) K T) (Icc (0 : ℝ) T) t₀ ↔
        IsMinOn K (Icc (0 : ℝ) T) t₀) := by
  obtain ⟨hKc, _⟩ := hasC2CarryingCapacity_iff.mp hK
  obtain ⟨hT, _, hKper, _⟩ := hasCarryingCapacityHyp_iff.mp hKc
  have hm_cd : ContDiffOn ℝ 1 (wolbachiaAlpha params K) (Ici (0 : ℝ)) := by
    have heq : wolbachiaAlpha params K = fun t ↦
        params.sh * (params.d2 * params.b1 + (derivWithin K (Ici (0 : ℝ)) t / K t) * params.b1) :=
      wolbachiaAlpha_def params K
    rw [heq]
    exact contDiffOn_const.mul (contDiffOn_const.add (hK.contDiffOn_logDeriv.mul contDiffOn_const))
  have hm_per : ∀ t ∈ Ici (0 : ℝ), wolbachiaAlpha params K (t + T) = wolbachiaAlpha params K t :=
    fun t ht ↦ by
      simp only [wolbachiaAlpha_apply, hK.derivWithin_periodic t ht, hKper t ht]
  have hm_int : 0 < ∫ t in (0 : ℝ)..T, wolbachiaAlpha params K t := by
    rw [integral_wolbachiaAlpha params hK]
    exact mul_pos (mul_pos (mul_pos params.sh_pos params.d2_pos) params.b1_pos) hT
  have hθ := wolbachiaThetaBar_mem_Ioo params
  obtain ⟨hf0, hf1, hfθ, hfd0, hfd1, hfdθ, hf_neg, hf_pos⟩ := wolbachiaEqualProfile_hyps params
  have hsep : wolbachiaF params K = fun t p ↦
      wolbachiaAlpha params K t * wolbachiaEqualProfile params p := by
    ext t p; exact wolbachiaF_eq_separated_of_d1_eq_d2 params hd K t p
  have hres := proposition_separation_var_unicite hm_cd hT hm_per hm_int
    (wolbachiaEqualProfile_contDiff params) hf0 hf1 hfd0 hfd1 hθ hfθ hf_neg hf_pos hfdθ
  have hmax := maximalPeriodicSol_separated hm_cd hT hm_per hm_int
    (wolbachiaEqualProfile_contDiff params) hf0 hf1 hfd0 hfd1 hθ hfθ hf_neg hf_pos hfdθ
  rw [← hsep] at hres hmax
  refine ⟨hres.1, hres.2.1, hres.2.2, hmax, fun t₀ ht₀ ↦ ?_⟩
  have hiff := isMinOn_separated_iff (K := K) hm_cd hT hm_per hm_int
    (wolbachiaEqualProfile_contDiff params) hf0 hf1 hfd0 hfd1 hθ hfθ hf_neg hf_pos hfdθ
    (hasControlWeightHyp_wolbachiaG params) ht₀
  have heq_fn : eqObjective (wolbachiaF params K) (wolbachiaG params) K T = fun t ↦
      K t * controlAntideriv (wolbachiaG params)
        (maximalPeriodicSol (fun s p ↦ wolbachiaAlpha params K s *
          wolbachiaEqualProfile params p) T t) := by
    ext t; simp [eqObjective_apply, hsep]
  rw [heq_fn]
  exact hiff

/-! ### Perturbed regime `η = d₂ - d₁ > 0` (`Lemma ecart_solper_thetabar`) -/

private lemma taylor_second_bound_Icc {Φ : ℝ → ℝ} {M a b : ℝ}
    (hΦ : ContDiffOn ℝ 2 Φ (Icc (0 : ℝ) 1)) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1,
      |derivWithin (derivWithin Φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x| ≤ M) :
    |Φ b - Φ a - (b - a) * derivWithin Φ (Icc (0 : ℝ) 1) a| ≤ M * (b - a) ^ 2 := by
  set dΦ := derivWithin Φ (Icc (0 : ℝ) 1)
  have hd_cd : ContDiffOn ℝ 1 dΦ (Icc (0 : ℝ) 1) :=
    hΦ.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hbound_ordered : ∀ u v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u < v →
      ∀ f' : ℝ → ℝ,
        ContDiffOn ℝ 1 f' (Icc (0 : ℝ) 1) →
        (∀ x ∈ Icc (0 : ℝ) 1, |derivWithin f' (Icc (0 : ℝ) 1) x| ≤ M) →
        ∃ c ∈ Ioo u v, derivWithin f' (Icc (0 : ℝ) 1) c = (f' v - f' u) / (v - u) :=
    fun u v hu hv huv f' hf' _ ↦ by
      have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f'
        (fun x ↦ derivWithin f' (Icc (0 : ℝ) 1) x) huv (hf'.continuousOn.mono hsub)
        fun x hx ↦ by
          have hd := ((hf'.differentiableOn (by norm_num)) x
            (hsub (Ioo_subset_Icc_self hx))).hasDerivWithinAt
          exact hd.hasDerivAt (Icc_mem_nhds (hu.1.trans_lt hx.1) (hx.2.trans_le hv.2))
      exact ⟨c, hc, hslope⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    obtain ⟨c, hc, hc_sl⟩ := exists_hasDerivAt_eq_slope Φ dΦ hab
      (hΦ.continuousOn.mono hsub) fun x hx ↦ by
        have hd := ((hΦ.differentiableOn (by norm_num)) x
          (hsub (Ioo_subset_Icc_self hx))).hasDerivWithinAt
        exact hd.hasDerivAt (Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2))
    have hcIcc : c ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hc)
    obtain ⟨d, hd, hd_sl⟩ := hbound_ordered a c ha hcIcc hc.1 dΦ hd_cd hM
    have hdIcc : d ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hcIcc.2 (Ioo_subset_Icc_self hd)
    have h1 : Φ b - Φ a = (b - a) * dΦ c := by
      have h := (eq_div_iff (sub_pos.mpr hab).ne').mp hc_sl
      linarith [mul_comm (b - a) (dΦ c)]
    have h2 : dΦ c - dΦ a = (c - a) * derivWithin dΦ (Icc (0 : ℝ) 1) d := by
      have h := (eq_div_iff (sub_pos.mpr hc.1).ne').mp hd_sl
      linarith [mul_comm (c - a) (derivWithin dΦ (Icc (0 : ℝ) 1) d)]
    have hrew : Φ b - Φ a - (b - a) * dΦ a =
        (b - a) * (c - a) * derivWithin dΦ (Icc (0 : ℝ) 1) d := by
      calc Φ b - Φ a - (b - a) * dΦ a = (b - a) * dΦ c - (b - a) * dΦ a := by rw [h1]
        _ = (b - a) * (dΦ c - dΦ a) := by ring
        _ = (b - a) * (c - a) * derivWithin dΦ (Icc (0 : ℝ) 1) d := by rw [h2]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hab), abs_of_pos (sub_pos.mpr hc.1)]
    have hca : c - a ≤ b - a := by linarith [hc.2]
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM d hdIcc)
    calc (b - a) * (c - a) * |derivWithin dΦ (Icc (0 : ℝ) 1) d|
        ≤ (b - a) * (b - a) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hca (sub_pos.mpr hab).le) (hM d hdIcc)
            (abs_nonneg _) (by positivity)
      _ = M * (b - a) ^ 2 := by ring
  · simp
  · have hsub : Icc b a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hb.1 ha.2
    obtain ⟨c, hc, hc_sl⟩ := exists_hasDerivAt_eq_slope Φ dΦ hba
      (hΦ.continuousOn.mono hsub) fun x hx ↦ by
        have hd := ((hΦ.differentiableOn (by norm_num)) x
          (hsub (Ioo_subset_Icc_self hx))).hasDerivWithinAt
        exact hd.hasDerivAt (Icc_mem_nhds (hb.1.trans_lt hx.1) (hx.2.trans_le ha.2))
    have hcIcc : c ∈ Icc (0 : ℝ) 1 := hsub (Ioo_subset_Icc_self hc)
    obtain ⟨d, hd, hd_sl⟩ := hbound_ordered c a hcIcc ha hc.2 dΦ hd_cd hM
    have hdIcc : d ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hcIcc.1 ha.2 (Ioo_subset_Icc_self hd)
    have h1 : Φ b - Φ a = (b - a) * dΦ c := by
      have h := (eq_div_iff (sub_pos.mpr hba).ne').mp hc_sl
      linarith
    have h2 : dΦ c - dΦ a = (c - a) * derivWithin dΦ (Icc (0 : ℝ) 1) d := by
      have h := (eq_div_iff (sub_pos.mpr hc.2).ne').mp hd_sl
      linarith
    have hrew : Φ b - Φ a - (b - a) * dΦ a =
        (b - a) * (c - a) * derivWithin dΦ (Icc (0 : ℝ) 1) d := by
      calc Φ b - Φ a - (b - a) * dΦ a = (b - a) * (dΦ c - dΦ a) := by rw [h1]; ring
        _ = (b - a) * (c - a) * derivWithin dΦ (Icc (0 : ℝ) 1) d := by rw [h2]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_neg (sub_neg.mpr hba), abs_of_neg (sub_neg.mpr hc.2)]
    have hca : -(c - a) ≤ -(b - a) := by linarith [hc.1]
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM d hdIcc)
    have hneg_nn : 0 ≤ -(b - a) := by linarith
    calc (-(b - a)) * (-(c - a)) * |derivWithin dΦ (Icc (0 : ℝ) 1) d|
        ≤ (-(b - a)) * (-(b - a)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hca hneg_nn) (hM d hdIcc)
            (abs_nonneg _) (mul_nonneg hneg_nn hneg_nn)
      _ = M * (b - a) ^ 2 := by ring

/-- **Lemma `ecart_solper_thetabar`** (`application_wolbachia.tex:213-324`):
for equal-death base parameters `base` (`d₁ = d₂`) and `K` satisfying `(H12)`, there exist
`η₀ > 0` and `C₄ > 0` such that for every `η ∈ (0, η₀)`, the perturbed *Wolbachia* ODE with
`d₁ = base.d2 - η` is well-posed, has a unique (non-attractive) `T`-periodic solution `p^T_η`
in `(0, 1)`, and satisfies `|p^T_η(t) - θ̄_d| ≤ C₄ * η` for all `t ≥ 0`. -/
theorem lemma_ecart_solper_thetabar (base : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hbase : base.d1 = base.d2) (hK : HasC2CarryingCapacity K T) :
    ∃ η₀ > 0, ∃ C₄ > 0, ∀ (η : ℝ), ∀ (hη : η ∈ Ioo (0 : ℝ) η₀),
      ∃ (hη_lt : η < base.d2)
        (hη_ci : 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1)),
        let params_η := perturbedWolbachiaParams base hη.1 hη_lt hη_ci
        let f_η := wolbachiaF params_η K
        ∃ pT : ℝ → ℝ, IsPeriodicOdefSol f_η T pT ∧
          (∀ t ∈ Ici (0 : ℝ), pT t ∈ Ioo (0 : ℝ) 1) ∧
          ¬ IsAttractivePeriodicSol f_η T pT ∧
          (∀ q : ℝ → ℝ, IsPeriodicOdefSol f_η T q →
            (∀ t ∈ Ici (0 : ℝ), q t ∈ Ioo (0 : ℝ) 1) → ∀ t ∈ Ici (0 : ℝ), q t = pT t) ∧
          (∀ t ∈ Ici (0 : ℝ), maximalPeriodicSol f_η T t = pT t) ∧
          (∀ t ∈ Ici (0 : ℝ), |pT t - wolbachiaThetaBar base| ≤ C₄ * η) := by
  have hf₀ : HasBistableODEHyps (wolbachiaF base K) T := hasBistableODEHyps_wolbachiaF base hK
  have hT := (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf₀).2.1).1
  set f₀ := wolbachiaF base K
  set θbar := wolbachiaThetaBar base
  have hθ : θbar ∈ Ioo (0 : ℝ) 1 := wolbachiaThetaBar_mem_Ioo base
  have hθ_Icc : θbar ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hθ
  set gap : ℝ := base.b2 / base.b1 - (1 - base.sh)
  have hgap_pos : 0 < gap := by
    have h := base.ci_cond
    rw [hbase, mul_div_mul_left _ _ base.d2_pos.ne'] at h
    dsimp only [gap]
    linarith
  set η_param : ℝ := min base.d2 (gap * base.d2 * base.b1 / base.b2)
  have hη_param_pos : 0 < η_param :=
    lt_min base.d2_pos (div_pos (mul_pos (mul_pos hgap_pos base.d2_pos) base.b1_pos) base.b2_pos)
  have hη_valid_of : ∀ {η : ℝ}, 0 < η → η < η_param →
      η < base.d2 ∧ 1 - base.sh < ((base.d2 - η) * base.b2) / (base.d2 * base.b1) := by
    intro η hη0 hηp
    refine ⟨hηp.trans_le (min_le_left _ _), ?_⟩
    have hlt2 : η < gap * base.d2 * base.b1 / base.b2 := hηp.trans_le (min_le_right _ _)
    have hmul := (lt_div_iff₀ base.b2_pos).mp hlt2
    have hdiv : η * base.b2 / (base.d2 * base.b1) < gap :=
      (div_lt_iff₀ base.d2_mul_b1_pos).mpr (by linarith)
    have hid : ((base.d2 - η) * base.b2) / (base.d2 * base.b1) =
        base.b2 / base.b1 - η * base.b2 / (base.d2 * base.b1) := by
      field_simp [base.d2_pos.ne', base.b1_pos.ne']
    rw [hid]
    dsimp only [gap] at hdiv
    linarith
  let f1_kern : ℝ → ℝ := fun p ↦ base.b2 * (p * (1 - p) / wolbachiaDenom base p)
  have hf1_cd : ContDiffOn ℝ 2 f1_kern (Icc (0 : ℝ) 1) := by
    have hden : ContDiffOn ℝ 2 (wolbachiaDenom base) (Icc (0 : ℝ) 1) := by
      have h : wolbachiaDenom base = fun p ↦
          base.b1 * (1 - p) * (1 - base.sh * p) + base.b2 * p := wolbachiaDenom_def base
      rw [h]
      exact (((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).mul
        (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))).add
        (contDiffOn_const.mul contDiffOn_id))
    exact contDiffOn_const.mul
      ((contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).div hden
        fun _ hp ↦ wolbachiaDenom_ne_zero base hp)
  have hdf1_cd : ContDiffOn ℝ 1 (derivWithin f1_kern (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hf1_cd.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hdf1_cont : ContinuousOn (derivWithin f1_kern (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hdf1_cd.continuousOn
  obtain ⟨pM, hpM, hmax_df1⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hdf1_cont.abs
  set Δ : ℝ := |derivWithin f1_kern (Icc (0 : ℝ) 1) pM| + 1
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_bd : ∀ p ∈ Icc (0 : ℝ) 1, |derivWithin f1_kern (Icc (0 : ℝ) 1) p| ≤ Δ := fun p hp ↦
    (hmax_df1 hp).trans (le_add_of_nonneg_right zero_le_one)
  let f_fam : ℝ → ℝ → ℝ → ℝ := fun ε ↦
    if h : 0 < ε ∧ ε < η_param then
      have hv := hη_valid_of h.1 h.2
      wolbachiaF (perturbedWolbachiaParams base h.1 hv.1 hv.2) K
    else f₀
  have hf_fam_hyps : ∀ ε > 0, HasBistableODEHyps (f_fam ε) T := fun ε hε ↦ by
    dsimp only [f_fam]
    split_ifs with h
    · exact hasBistableODEHyps_wolbachiaF _ hK
    · exact hf₀
  have hf_fam_bd : ∀ ε > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ p ∈ Icc (0 : ℝ) 1,
      |partialP f₀ t p - partialP (f_fam ε) t p| ≤ Δ * ε := fun ε hε t ht p hp ↦ by
    dsimp only [f_fam]
    split_ifs with h
    · set hv := hη_valid_of h.1 h.2
      set p_ε := perturbedWolbachiaParams base h.1 hv.1 hv.2
      have hfε : HasBistableODEHyps (wolbachiaF p_ε K) T :=
        hasBistableODEHyps_wolbachiaF p_ε hK
      have hslice0 :=
        (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf₀).1).2.1 t ht.1
      have hsliceε :=
        (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hfε).1).2.1 t ht.1
      have hd0 : HasDerivWithinAt (f₀ t) (partialP f₀ t p) (Icc (0 : ℝ) 1) p := by
        rw [partialP_def]
        exact ((hslice0.differentiableOn (by norm_num)) p hp).hasDerivWithinAt
      have hdε : HasDerivWithinAt (wolbachiaF p_ε K t)
          (partialP (wolbachiaF p_ε K) t p) (Icc (0 : ℝ) 1) p := by
        rw [partialP_def]
        exact ((hsliceε.differentiableOn (by norm_num)) p hp).hasDerivWithinAt
      have hsub_d := hd0.sub hdε
      have hkern_d : HasDerivWithinAt (fun q ↦ ε * f1_kern q)
          (ε * derivWithin f1_kern (Icc (0 : ℝ) 1) p) (Icc (0 : ℝ) 1) p :=
        ((hf1_cd.differentiableOn (by norm_num)) p hp).hasDerivWithinAt.const_mul ε
      have hcongr : EqOn (fun q ↦ f₀ t q - wolbachiaF p_ε K t q) (fun q ↦ ε * f1_kern q)
          (Icc (0 : ℝ) 1) := fun q _ ↦ by
        have hdec := wolbachiaF_perturbed_decomp base hbase h.1 hv.1 hv.2 K t q
        dsimp only [f₀, f1_kern]
        linarith
      have hderiv_eq := (uniqueDiffOn_Icc_zero_one p hp).eq_deriv _
        (hsub_d.congr hcongr.symm (hcongr hp).symm) hkern_d
      rw [hderiv_eq, abs_mul, abs_of_pos hε, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΔ_bd p hp) hε.le
    · rw [sub_self, abs_zero]
      exact mul_nonneg hΔ_pos.le hε.le
  obtain ⟨hp0_per, _, hp0_uniq, _, _⟩ := proposition_death_rates_equal base hbase hK
  have hneg_eig : 0 < (1 / T) * ∫ t in (0 : ℝ)..T, partialP f₀ t θbar := by
    have heq : principalEigenvalue f₀ T (fun _ ↦ θbar) < 0 := by
      have := (proposition_death_rates_equal base hbase hK).2.1
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with he0 | hpos
      · have hint0 : ∫ t in (0 : ℝ)..T, partialP f₀ t θbar = 0 := by
          rw [principalEigenvalue_def] at he0
          have hmul0 : -(1 / T) * ∫ t in (0 : ℝ)..T, partialP f₀ t θbar = 0 := by linarith
          exact (mul_eq_zero.mp hmul0).resolve_left (neg_ne_zero.mpr (one_div_pos.mpr hT).ne')
        have hsol_const : IsPeriodicOdefSol f₀ T (fun _ ↦ θbar) := hp0_per
        have hd_zero : derivWithin (poincareDisp f₀ T) (Icc (0 : ℝ) 1) θbar = 0 := by
          have hd := (hasDerivWithinAt_poincareMap hf₀ hθ_Icc).sub
            (hasDerivWithinAt_id θbar (Icc (0 : ℝ) 1))
          have hd' := hd.congr (fun x _ ↦ poincareDisp_def f₀ T x) (poincareDisp_def f₀ T θbar)
          rw [hd'.derivWithin (uniqueDiffOn_Icc_zero_one θbar hθ_Icc)]
          have hflow : ∀ t ∈ Ici (0 : ℝ), odefFlow f₀ 0 θbar t = θbar := fun t ht ↦
            (isOdefSolFrom_eq_odefFlow hf₀ le_rfl
              (isOdefSolFrom_iff.mpr ⟨(isPeriodicOdefSol_iff.mp hsol_const).1, rfl⟩) t ht).symm
          have hint1 : ∫ s in (0 : ℝ)..T, partialP f₀ s (odefFlow f₀ 0 θbar s) = 0 :=
            calc ∫ s in (0 : ℝ)..T, partialP f₀ s (odefFlow f₀ 0 θbar s)
                = ∫ s in (0 : ℝ)..T, partialP f₀ s θbar :=
                  intervalIntegral.integral_congr fun s hs ↦ by
                    rw [uIcc_of_le hT.le] at hs
                    rw [hflow s hs.1]
              _ = 0 := hint0
          rw [hint1, Real.exp_zero, sub_self]
        have hf_sep := wolbachiaF_eq_separated_of_d1_eq_d2 base hbase K
        have hd_pos_θ := (wolbachiaEqualProfile_hyps base).2.2.2.2.2.1
        have hpos_eig : 0 < ∫ t in (0 : ℝ)..T, partialP f₀ t θbar := by
          have hint_α := integral_wolbachiaAlpha base hK
          have hpar : ∀ t : ℝ, partialP f₀ t θbar = wolbachiaAlpha base K t *
              derivWithin (wolbachiaEqualProfile base) (Icc (0 : ℝ) 1) θbar := fun t ↦ by
            have hd_eq : f₀ t = fun p ↦ wolbachiaAlpha base K t * wolbachiaEqualProfile base p :=
              funext fun p ↦ hf_sep t p
            have hdw := ((wolbachiaEqualProfile_contDiff base).differentiableOn
              (by norm_num) θbar hθ_Icc).hasDerivWithinAt.const_mul (wolbachiaAlpha base K t)
            rw [partialP_def, hd_eq]
            exact hdw.derivWithin (uniqueDiffOn_Icc_zero_one θbar hθ_Icc)
          simp_rw [hpar, intervalIntegral.integral_mul_const, hint_α]
          exact mul_pos
            (mul_pos (mul_pos (mul_pos base.sh_pos base.d2_pos) base.b1_pos) hT) hd_pos_θ
        linarith [hint0]
      · exact this (isAttractivePeriodicSol_of_principalEigenvalue_pos hf₀ hp0_per hpos)
    rw [principalEigenvalue_def] at heq
    linarith
  have hp0_Ioo : ∀ t ∈ Ici (0 : ℝ), (fun _ : ℝ ↦ θbar) t ∈ Ioo (0 : ℝ) 1 := fun _ _ ↦ hθ
  have hω_tend : Tendsto (fun ε : ℝ ↦ Δ * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    simpa only [mul_zero] using hid.const_mul Δ
  obtain ⟨η_p, hη_p_pos, hpert⟩ := proposition_perturbed hf₀ hf_fam_hyps hω_tend
    hf_fam_bd hp0_per hp0_Ioo hp0_uniq hneg_eig
  obtain ⟨Lf₀, hLf₀⟩ := hf₀.exists_lipschitzOn
  set C₁ : ℝ := T * Real.exp ((Lf₀ : ℝ) * T)
  have hC₁_pos : 0 < C₁ := mul_pos hT (Real.exp_pos _)
  set dΦ₀ : ℝ := Real.exp (∫ t in (0 : ℝ)..T, partialP f₀ t θbar) - 1
  have hdΦ₀_pos : 0 < dΦ₀ := by
    have hint_pos : 0 < ∫ t in (0 : ℝ)..T, partialP f₀ t θbar :=
      (mul_pos_iff_of_pos_left (one_div_pos.mpr hT)).mp hneg_eig
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hint_pos)
  have hΦ₀_deriv : derivWithin (poincareDisp f₀ T) (Icc (0 : ℝ) 1) θbar = dΦ₀ := by
    have hd := (hasDerivWithinAt_poincareMap hf₀ hθ_Icc).sub
      (hasDerivWithinAt_id θbar (Icc (0 : ℝ) 1))
    have hd' := hd.congr (fun x _ ↦ poincareDisp_def f₀ T x) (poincareDisp_def f₀ T θbar)
    rw [hd'.derivWithin (uniqueDiffOn_Icc_zero_one θbar hθ_Icc)]
    have hflow : ∀ t ∈ Ici (0 : ℝ), odefFlow f₀ 0 θbar t = θbar := fun t ht ↦
      (isOdefSolFrom_eq_odefFlow hf₀ le_rfl
        (isOdefSolFrom_iff.mpr ⟨(isPeriodicOdefSol_iff.mp hp0_per).1, rfl⟩) t ht).symm
    have hint_eq : ∫ s in (0 : ℝ)..T, partialP f₀ s (odefFlow f₀ 0 θbar s) =
        ∫ s in (0 : ℝ)..T, partialP f₀ s θbar :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs; rw [hflow s hs.1]
    rw [hint_eq]
  have hΦ₀_d1 : ContDiffOn ℝ 1 (derivWithin (poincareDisp f₀ T) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) :=
    (contDiffOn_two_poincareDisp hf₀).derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hΦ₀_d2 : ContDiffOn ℝ 0
      (derivWithin (derivWithin (poincareDisp f₀ T) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) :=
    hΦ₀_d1.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hΦ₀_dd_cont : ContinuousOn
      (derivWithin (derivWithin (poincareDisp f₀ T) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) :=
    hΦ₀_d2.continuousOn
  obtain ⟨xM, hxM, hmax_ddΦ⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hΦ₀_dd_cont.abs
  set M_Φ : ℝ := |derivWithin (derivWithin (poincareDisp f₀ T) (Icc (0 : ℝ) 1))
    (Icc (0 : ℝ) 1) xM| + 1
  have hM_Φ_pos : 0 < M_Φ := by positivity
  have hM_Φ_bd : ∀ x ∈ Icc (0 : ℝ) 1,
      |derivWithin (derivWithin (poincareDisp f₀ T) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x| ≤ M_Φ :=
    fun x hx ↦ (hmax_ddΦ hx).trans (le_add_of_nonneg_right zero_le_one)
  set γ : ℝ := 2 * C₁ * Δ / dΦ₀ + 1
  have hγ_pos : 0 < γ := by positivity
  have hγ_gt : C₁ * Δ < γ * dΦ₀ := by
    have h1 : 2 * C₁ * Δ / dΦ₀ < γ := lt_add_one _
    calc C₁ * Δ < 2 * C₁ * Δ := by linarith [mul_pos hC₁_pos hΔ_pos]
      _ = (2 * C₁ * Δ / dΦ₀) * dΦ₀ := by field_simp [hdΦ₀_pos.ne']
      _ < γ * dΦ₀ := mul_lt_mul_of_pos_right h1 hdΦ₀_pos
  set η_gap : ℝ := γ * dΦ₀ - C₁ * Δ
  have hη_gap_pos : 0 < η_gap := sub_pos.mpr hγ_gt
  set η₀ : ℝ := min (min η_param η_p)
    (min (min (θbar / (2 * γ)) ((1 - θbar) / (2 * γ))) (η_gap / (M_Φ * γ ^ 2)))
  have hη₀_pos : 0 < η₀ := by
    refine lt_min (lt_min hη_param_pos hη_p_pos)
      (lt_min (lt_min (div_pos hθ.1 (by positivity)) (div_pos (sub_pos.mpr hθ.2) (by positivity)))
        (div_pos hη_gap_pos (by positivity)))
  set C₄ : ℝ := C₁ * Δ + γ * Real.exp ((Lf₀ : ℝ) * T)
  have hC₄_pos : 0 < C₄ := by positivity
  refine ⟨η₀, hη₀_pos, C₄, hC₄_pos, fun η hη ↦ ?_⟩
  have hη_lt_param : η < η_param := hη.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_lt_p : η < η_p := hη.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hη_d2, hη_ci⟩ := hη_valid_of hη.1 hη_lt_param
  refine ⟨hη_d2, hη_ci, ?_⟩
  set params_η := perturbedWolbachiaParams base hη.1 hη_d2 hη_ci
  set f_η := wolbachiaF params_η K
  have hf_η : HasBistableODEHyps f_η T := hasBistableODEHyps_wolbachiaF params_η hK
  have hf_fam_eq : f_fam η = f_η := by
    dsimp only [f_fam]
    split_ifs with h
    · rfl
    · exact absurd ⟨hη.1, hη_lt_param⟩ h
  obtain ⟨pT, hpT_per, hpT_Ioo, hpT_nattr, hpT_uniq⟩ := hpert η ⟨hη.1, hη_lt_p⟩
  rw [hf_fam_eq] at hpT_per hpT_nattr hpT_uniq
  have hmax_eq : ∀ t ∈ Ici (0 : ℝ), maximalPeriodicSol f_η T t = pT t := fun t ht ↦ by
    obtain ⟨hm_per, hm_Ioo, _⟩ := maximalPeriodicSol_spec hf_η
    exact hpT_uniq _ hm_per hm_Ioo t ht
  refine ⟨pT, hpT_per, hpT_Ioo, hpT_nattr, hpT_uniq, hmax_eq, ?_⟩
  have hγ_lo : 0 < θbar - γ * η := by
    have h1 : η < θbar / (2 * γ) :=
      hη.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : 2 * γ * η < θbar := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * γ)).mp h1; linarith
    linarith [mul_pos hγ_pos hη.1]
  have hγ_hi : θbar + γ * η < 1 := by
    have h1 : η < (1 - θbar) / (2 * γ) :=
      hη.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : 2 * γ * η < 1 - θbar := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * γ)).mp h1; linarith
    linarith [mul_pos hγ_pos hη.1]
  have hlo_Icc : θbar - γ * η ∈ Icc (0 : ℝ) 1 :=
    ⟨hγ_lo.le, (by linarith [mul_pos hγ_pos hη.1, hγ_hi] : θbar - γ * η ≤ 1)⟩
  have hhi_Icc : θbar + γ * η ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hθ.1, mul_pos hγ_pos hη.1], hγ_hi.le⟩
  have hMγ_lt : M_Φ * γ ^ 2 * η < η_gap := by
    have h1 : η < η_gap / (M_Φ * γ ^ 2) :=
      hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have := (lt_div_iff₀ (by positivity : 0 < M_Φ * γ ^ 2)).mp h1
    linarith
  have hΦ₀_zero : poincareDisp f₀ T θbar = 0 := by
    rw [poincareDisp_def, hp0_per.poincareMap_fixed hf₀, sub_self]
  have hdisp_bd : ∀ α ∈ Icc (0 : ℝ) 1,
      |poincareDisp f₀ T α - poincareDisp f_η T α| ≤ C₁ * Δ * η := fun α hα ↦ by
    rw [poincareDisp_def, poincareDisp_def,
      show poincareMap f₀ T α - α - (poincareMap f_η T α - α) =
        poincareMap f₀ T α - poincareMap f_η T α by ring]
    have hbd := poincareMap_sub_le_of_partialP_sub_le hf₀ hf_η hLf₀
      (fun t ht q hq ↦ by rw [← hf_fam_eq]; exact hf_fam_bd η hη.1 t ht q hq) hα
    exact hbd.trans_eq (by dsimp only [C₁]; ring)
  have hΦ_hi_pos : 0 < poincareDisp f_η T (θbar + γ * η) := by
    have htay := taylor_second_bound_Icc (contDiffOn_two_poincareDisp hf₀)
      hθ_Icc hhi_Icc hM_Φ_bd
    rw [hΦ₀_zero, sub_zero, add_sub_cancel_left, hΦ₀_deriv] at htay
    have hΦ₀_lo : poincareDisp f₀ T (θbar + γ * η) ≥ γ * η * dΦ₀ - M_Φ * (γ * η) ^ 2 := by
      linarith [(abs_le.mp htay).1]
    have hdiff := (abs_le.mp (hdisp_bd (θbar + γ * η) hhi_Icc)).2
    have halg : γ * η * dΦ₀ - M_Φ * (γ * η) ^ 2 - C₁ * Δ * η =
        η * (η_gap - M_Φ * γ ^ 2 * η) := by dsimp only [η_gap]; ring
    have hpos : 0 < η * (η_gap - M_Φ * γ ^ 2 * η) := mul_pos hη.1 (sub_pos.mpr hMγ_lt)
    linarith
  have hΦ_lo_neg : poincareDisp f_η T (θbar - γ * η) < 0 := by
    have htay := taylor_second_bound_Icc (contDiffOn_two_poincareDisp hf₀)
      hθ_Icc hlo_Icc hM_Φ_bd
    rw [hΦ₀_zero, sub_zero, sub_sub_cancel_left, hΦ₀_deriv] at htay
    have hΦ₀_hi : poincareDisp f₀ T (θbar - γ * η) ≤ -(γ * η) * dΦ₀ + M_Φ * (-(γ * η)) ^ 2 := by
      linarith [(abs_le.mp htay).2]
    have hdiff := (abs_le.mp (hdisp_bd (θbar - γ * η) hlo_Icc)).1
    have halg : C₁ * Δ * η - γ * η * dΦ₀ + M_Φ * (-(γ * η)) ^ 2 =
        -(η * (η_gap - M_Φ * γ ^ 2 * η)) := by dsimp only [η_gap]; ring
    have hpos : 0 < η * (η_gap - M_Φ * γ ^ 2 * η) := mul_pos hη.1 (sub_pos.mpr hMγ_lt)
    linarith
  have hlo_lt_hi : θbar - γ * η < θbar + γ * η := by linarith [mul_pos hγ_pos hη.1]
  have hsub_ivt : Icc (θbar - γ * η) (θbar + γ * η) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hlo_Icc.1 hhi_Icc.2
  obtain ⟨θ_η, hθ_η_mem, hθ_η_zero⟩ := intermediate_value_Icc hlo_lt_hi.le
    ((poincareDisp_continuousOn hf_η).mono hsub_ivt) ⟨hΦ_lo_neg.le, hΦ_hi_pos.le⟩
  have hθ_η_Ioo : θ_η ∈ Ioo (0 : ℝ) 1 :=
    ⟨hγ_lo.trans_le hθ_η_mem.1, hθ_η_mem.2.trans_lt hγ_hi⟩
  have hθ_η_fix : poincareMap f_η T θ_η = θ_η := by
    have h := poincareDisp_def f_η T θ_η; linarith
  have hflow_per : IsPeriodicOdefSol f_η T (odefFlow f_η 0 θ_η) :=
    (isPeriodicOdefSol_iff_poincareMap_fixed hf_η (Ioo_subset_Icc_self hθ_η_Ioo)).mp hθ_η_fix
  have hflow_init : odefFlow f_η 0 θ_η 0 = θ_η :=
    (isOdefSolFrom_iff.mp (odefFlow_spec hf_η le_rfl (Ioo_subset_Icc_self hθ_η_Ioo))).2
  have hflow_Ioo : ∀ t ∈ Ici (0 : ℝ), odefFlow f_η 0 θ_η t ∈ Ioo (0 : ℝ) 1 :=
    isOdefSol_mem_Ioo hf_η le_rfl (isPeriodicOdefSol_iff.mp hflow_per).1
      (hflow_init.symm ▸ hθ_η_Ioo)
  have hpT_eq_flow : ∀ t ∈ Ici (0 : ℝ), pT t = odefFlow f_η 0 θ_η t := fun t ht ↦
    (hpT_uniq _ hflow_per hflow_Ioo t ht).symm
  have h_Icc_T : ∀ t ∈ Icc (0 : ℝ) T, |pT t - θbar| ≤ C₄ * η := fun t ht ↦ by
    rw [hpT_eq_flow t ht.1]
    have hdiff1 : |odefFlow f₀ 0 θ_η t - odefFlow f_η 0 θ_η t| ≤ C₁ * Δ * η := by
      have h := odefFlow_sub_le_of_partialP_sub_le hf₀ hf_η hLf₀
        (fun s hs q hq ↦ by rw [← hf_fam_eq]; exact hf_fam_bd η hη.1 s hs q hq)
        (Ioo_subset_Icc_self hθ_η_Ioo) ht
      exact h.trans_eq (by dsimp only [C₁]; ring)
    have hflow0_θ : odefFlow f₀ 0 θbar t = θbar :=
      (isOdefSolFrom_eq_odefFlow hf₀ le_rfl
        (isOdefSolFrom_iff.mpr ⟨(isPeriodicOdefSol_iff.mp hp0_per).1, rfl⟩) t ht.1).symm
    have hdiff2 : |odefFlow f₀ 0 θ_η t - θbar| ≤ (γ * Real.exp ((Lf₀ : ℝ) * T)) * η := by
      obtain ⟨hs1, hi1⟩ := isOdefSolFrom_iff.mp
        (odefFlow_spec hf₀ le_rfl (Ioo_subset_Icc_self hθ_η_Ioo))
      obtain ⟨hs2, hi2⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf₀ le_rfl hθ_Icc)
      have hlip := odefFlow_Lipschitz hf₀ hLf₀ le_rfl hs1 hs2 t ht.1
      rw [hi1, hi2, sub_zero, hflow0_θ] at hlip
      have hθ_dist : |θ_η - θbar| ≤ γ * η := abs_le.mpr
        ⟨by linarith [hθ_η_mem.1], by linarith [hθ_η_mem.2]⟩
      have hexp_le : Real.exp ((Lf₀ : ℝ) * t) ≤ Real.exp ((Lf₀ : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 Lf₀.coe_nonneg)
      calc |odefFlow f₀ 0 θ_η t - θbar| ≤ |θ_η - θbar| * Real.exp ((Lf₀ : ℝ) * t) := hlip
        _ ≤ (γ * η) * Real.exp ((Lf₀ : ℝ) * T) :=
          mul_le_mul hθ_dist hexp_le (Real.exp_pos _).le (mul_pos hγ_pos hη.1).le
        _ = (γ * Real.exp ((Lf₀ : ℝ) * T)) * η := by ring
    have htri : |odefFlow f_η 0 θ_η t - θbar| ≤
        |odefFlow f₀ 0 θ_η t - odefFlow f_η 0 θ_η t| + |odefFlow f₀ 0 θ_η t - θbar| := by
      have hid : odefFlow f_η 0 θ_η t - θbar =
          -(odefFlow f₀ 0 θ_η t - odefFlow f_η 0 θ_η t) + (odefFlow f₀ 0 θ_η t - θbar) := by ring
      rw [hid]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    have halg : C₁ * Δ * η + γ * Real.exp ((Lf₀ : ℝ) * T) * η = C₄ * η := by
      dsimp only [C₄]; ring
    linarith
  intro t ht
  let k : ℕ := Nat.floor (t / T)
  have hk_le : (k : ℝ) * T ≤ t := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))]
  have ht_lt : t - (k : ℝ) * T < T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have hpT_nat : ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), pT (s + (n : ℝ) * T) = pT s := fun n ↦ by
    have hper := (isPeriodicOdefSol_iff.mp hpT_per).2
    induction n with
    | zero => intro _ _; simp
    | succ n ihn =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hper _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)), ihn s hs]
  have heq_t := hpT_nat k (t - (k : ℝ) * T) (sub_nonneg.mpr hk_le)
  rw [sub_add_cancel] at heq_t
  rw [heq_t]
  exact h_Icc_T _ ⟨sub_nonneg.mpr hk_le, ht_lt.le⟩

end Papers.arxiv_2601_08630
