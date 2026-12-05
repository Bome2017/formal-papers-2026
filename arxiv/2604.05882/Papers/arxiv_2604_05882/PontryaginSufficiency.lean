module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Shuo Wang, "Lecture Note for Bounded
   Controls in Continuous-Time and Control of Several Variables", arXiv:2604.05882,
   https://arxiv.org/abs/2604.05882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05882.PontryaginPrinciple

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mangasarian–Pontryagin Sufficiency Bridges, Endpoint Variants, and Witnesses

Concave-Hamiltonian Mangasarian sufficiency bridges for maximization problems under piecewise and
Carathéodory admissible processes, conic/free/fixed/mixed-coordinate endpoint variants, and
joint non-vacuity witnesses instantiating Theorems 1 and 2 of Louis Shuo Wang's lecture note
*Lecture Note for Bounded Controls in Continuous-Time and Control of Several Variables*
(`arXiv:2604.05882`, `ch8.tex`).

## Main declarations

- `Papers.arxiv_2604_05882.bolzaCost_le_of_pontryagin_conic_max`,
  `Papers.arxiv_2604_05882.bolzaCost_le_of_pontryagin_free_endpoint_max`,
  `Papers.arxiv_2604_05882.bolzaCost_le_of_pontryagin_fixed_endpoint_max`:
  piecewise-admissible maximization sufficiency theorems.
- `Papers.arxiv_2604_05882.bolzaCost_le_of_pontryagin_conic_admissible_max`,
  `Papers.arxiv_2604_05882.bolzaCost_le_of_pontryagin_free_endpoint_admissible_max`,
  `Papers.arxiv_2604_05882.bolzaCost_le_of_pontryagin_fixed_endpoint_admissible_max`,
  `Papers.arxiv_2604_05882.bolzaCost_le_of_pontryagin_mixed_endpoint_admissible_max`:
  Carathéodory admissibility sufficiency bridges and mixed-coordinate endpoint variants.
- `Papers.arxiv_2604_05882.scalar_box_control_witness`,
  `Papers.arxiv_2604_05882.multistate_box_control_witness`: concrete non-vacuity witnesses.

## Source correspondence

- `ch8.tex:593-595`, `ch8.tex:629-637` (Endpoint Variants and maximization duality):
  `bolzaCost_le_of_pontryagin_conic_admissible_max`,
  `bolzaCost_le_of_pontryagin_free_endpoint_admissible_max`,
  `bolzaCost_le_of_pontryagin_fixed_endpoint_admissible_max`,
  `bolzaCost_le_of_pontryagin_mixed_endpoint_admissible_max`.
- `ch8.tex:502-591` (Non-vacuity witnesses for Theorems 1 and 2):
  `scalar_box_control_witness`, `multistate_box_control_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2604_05882

/-! ### Concave-Hamiltonian sufficiency bridges and endpoint variants -/

section SufficiencyAndEndpoints

/-- **Mangasarian–Pontryagin sufficiency for maximization**
(`Dynamics.IsPiecewiseAdmissibleProcess`, conic terminal constraint `x b - x_ref ∈ K`). -/
theorem bolzaCost_le_of_pontryagin_conic_max {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ}
    {Φ : H → ℝ} {Ω : Set U} {a b : ℝ} (hab : a ≤ b) {x₀ x_ref : H} {K : ProperCone ℝ H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hterm_star : x_star b - x_ref ∈ K) {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b)) (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmax : ∀ t ∈ Ioo a b, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u ≤
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t))
    (hadj : ∀ t ∈ Ioo a b, ∀ y : H, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t y (p t) u -
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u ≤ -inner ℝ (p' t) (y - x_star t))
    {ξ : H} (hΦ_sup : ∀ y : H, y - x_ref ∈ K → Φ y - Φ (x_star b) ≤ inner ℝ ξ (y - x_star b))
    (hpolar : ξ - p b ∈ K.polar) (hcomp : inner ℝ (ξ - p b) (x_star b - x_ref) = 0)
    {x : ℝ → H} {u : ℝ → U} (hadm : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hterm : x b - x_ref ∈ K) :
    Dynamics.bolzaCost L Φ a b x u ≤ Dynamics.bolzaCost L Φ a b x_star u_star := by
  let L_neg : ℝ → H → U → ℝ := fun t y v ↦ -L t y v
  let Φ_neg : H → ℝ := fun y ↦ -Φ y
  have flip_adm : ∀ x₁ u₁, Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x₁ u₁ →
      Dynamics.IsPiecewiseAdmissibleProcess f L_neg Ω a b x₀ x₁ u₁ := by
    rintro x₁ u₁ ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5.neg, h6⟩
  have hle := Dynamics.bolzaCost_le_of_pontryagin_conic_transversality (Φ := Φ_neg) hab
    (flip_adm x_star u_star hadm_star) hterm_star (p := -p) (p' := -p') (F_p := F_p)
    hp_cont.neg hp'_int.neg (fun t ht ↦ (hp_deriv t ht).neg)
    (fun t ht u hu ↦ by
      have h1 := hmax t ht u hu
      simp only [L_neg, Pi.neg_apply, pontryagin_hamiltonian_neg_eq]; linarith)
    (fun t ht y u hu ↦ by
      have h1 := hadj t ht y u hu
      simp only [L_neg, Pi.neg_apply, pontryagin_hamiltonian_neg_eq, inner_neg_left]; linarith)
    (ξ := -ξ)
    (fun y hy ↦ by have h1 := hΦ_sup y hy; simp only [Φ_neg, inner_neg_left]; linarith)
    (by rwa [show (-p) b - -ξ = ξ - p b by simp only [Pi.neg_apply]; abel])
    (by simpa only [Pi.neg_apply, neg_sub_neg] using hcomp) (flip_adm x u hadm) hterm
  simp only [Dynamics.bolzaCost_apply, L_neg, Φ_neg, intervalIntegral.integral_neg] at hle ⊢
  linarith

/-- Free-endpoint specialization of `bolzaCost_le_of_pontryagin_conic_max` (`K = ⊤`). -/
theorem bolzaCost_le_of_pontryagin_free_endpoint_max {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ}
    {Φ : H → ℝ} {Ω : Set U} {a b : ℝ} (hab : a ≤ b) {x₀ : H} {x_star : ℝ → H}
    {u_star : ℝ → U}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    {p p' : ℝ → H} {F_p : Finset ℝ} (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmax : ∀ t ∈ Ioo a b, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u ≤
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t))
    (hadj : ∀ t ∈ Ioo a b, ∀ y : H, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t y (p t) u -
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u ≤ -inner ℝ (p' t) (y - x_star t))
    (hΦ_sup : ∀ y : H, Φ y - Φ (x_star b) ≤ inner ℝ (p b) (y - x_star b))
    {x : ℝ → H} {u : ℝ → U} (hadm : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u) :
    Dynamics.bolzaCost L Φ a b x u ≤ Dynamics.bolzaCost L Φ a b x_star u_star :=
  bolzaCost_le_of_pontryagin_conic_max (K := ⊤) (x_ref := 0) (ξ := p b) hab hadm_star trivial
    hp_cont hp'_int hp_deriv hmax hadj (fun y _ ↦ hΦ_sup y) (by simp) (by simp) hadm trivial

/-- Fixed-endpoint specialization of `bolzaCost_le_of_pontryagin_conic_max` (`K = ⊥`). -/
theorem bolzaCost_le_of_pontryagin_fixed_endpoint_max {H U : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ}
    {Φ : H → ℝ} {Ω : Set U} {a b : ℝ} (hab : a ≤ b) {x₀ x_ref : H} {x_star : ℝ → H}
    {u_star : ℝ → U}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hterm_star : x_star b = x_ref) {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b)) (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmax : ∀ t ∈ Ioo a b, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u ≤
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t))
    (hadj : ∀ t ∈ Ioo a b, ∀ y : H, ∀ u ∈ Ω, Dynamics.pontryaginHamiltonian f L t y (p t) u -
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u ≤ -inner ℝ (p' t) (y - x_star t))
    {x : ℝ → H} {u : ℝ → U} (hadm : Dynamics.IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hterm : x b = x_ref) :
    Dynamics.bolzaCost L Φ a b x u ≤ Dynamics.bolzaCost L Φ a b x_star u_star :=
  bolzaCost_le_of_pontryagin_conic_max (K := ⊥) (x_ref := x_ref) (ξ := 0) hab hadm_star
    (by simp [hterm_star]) hp_cont hp'_int hp_deriv hmax hadj
    (fun y hy ↦ by
      have hy_eq : y = x_ref := sub_eq_zero.mp (ClosedSubmodule.mem_bot.mp hy)
      simp [hy_eq, hterm_star])
    (by simp) (by simp [hterm_star]) hadm (by simp [hterm])

/-- **Carathéodory Mangasarian–Pontryagin sufficiency (maximization with conic transversality)**
for `IsAdmissibleProcess` and an absolutely continuous costate `p` with a.e. `HasDerivAt p p'`.
-/
theorem bolzaCost_le_of_pontryagin_conic_admissible_max {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace V] {g : ℝ → H → V → H}
    {f : ℝ → H → V → ℝ} {φ : H → ℝ} {U : Set V} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x₀ x_ref : H}
    {K : ProperCone ℝ H} {x_star : ℝ → H} {u_star : ℝ → V}
    (hadm_star : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hterm_star : x_star t₁ - x_ref ∈ K) {p p' : ℝ → H}
    (hp_ac : AbsolutelyContinuousOnInterval p t₀ t₁)
    (hp'_int : IntervalIntegrable p' volume t₀ t₁)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt p (p' t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ u ∈ U,
      Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) u ≤
        Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) (u_star t))
    (hadj : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ y : H, ∀ u ∈ U,
      Dynamics.pontryaginHamiltonian g f t y (p t) u -
        Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) u ≤ -inner ℝ (p' t) (y - x_star t))
    {ξ : H} (hφ_sup : ∀ y : H, y - x_ref ∈ K → φ y - φ (x_star t₁) ≤ inner ℝ ξ (y - x_star t₁))
    (hpolar : ξ - p t₁ ∈ K.polar) (hcomp : inner ℝ (ξ - p t₁) (x_star t₁ - x_ref) = 0)
    {x : ℝ → H} {u : ℝ → V} (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x u)
    (hterm : x t₁ - x_ref ∈ K) :
    Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star := by
  rcases isAdmissibleProcess_iff.mp hadm_star with
    ⟨hx_star0, hx_star_cont, -, -, hg_star_int, hf_star_int, hsol_star⟩
  rcases isAdmissibleProcess_iff.mp hadm with ⟨hx0, hx_cont, hu_mem, -, hg_int, hf_int, hsol⟩
  have hp_cont : ContinuousOn p (Icc t₀ t₁) := hp_ac.continuousOn.mono (by rw [uIcc_of_le ht])
  have hp'_on : IntegrableOn p' (Icc t₀ t₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hp'_int
  have hp_int_eq : ∀ t ∈ Icc t₀ t₁,
      p t = p t₁ + ∫ s in t..t₁, ((0 : H →L[ℝ] H).adjoint (p s) + (-p' s)) := fun t ht_m ↦ by
    have h_sub :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        ht hp'_on).mp ⟨hp_ac, hp_deriv⟩
    rw [h_sub t ht_m, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    simp only [map_zero, zero_apply, zero_add]
  have hy_int_eq : ∀ t ∈ Icc t₀ t₁, (x t - x_star t) = (x t₀ - x_star t₀) +
      ∫ s in t₀..t, ((0 : H →L[ℝ] H) (x s - x_star s) +
        (g s (x s) (u s) - g s (x_star s) (u_star s))) := fun t ht_m ↦ by
    have hsub : uIcc t₀ t ⊆ Icc t₀ t₁ := by
      rw [uIcc_of_le ht_m.1]; exact Icc_subset_Icc_right ht_m.2
    simp only [zero_apply, zero_add]
    rw [intervalIntegral.integral_sub (hg_int.mono_set (by rw [uIcc_of_le ht]; exact hsub))
      (hg_star_int.mono_set (by rw [uIcc_of_le ht]; exact hsub)),
      hsol t ht_m, hsol_star t ht_m, hx0, hx_star0]
    abel
  have hv_on : IntegrableOn (fun s ↦ g s (x s) (u s) - g s (x_star s) (u_star s)) (Icc t₀ t₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hg_int.sub hg_star_int)
  have hibp := ODE.inner_adjoint_sub_eq_integral (A := fun _ ↦ (0 : H →L[ℝ] H)) ht
    aestronglyMeasurable_const (by simpa only [norm_zero] using integrableOn_zero)
    hv_on hp'_on.neg (hx_cont.sub hx_star_cont) hp_cont hy_int_eq hp_int_eq
  simp only [Pi.sub_apply, Pi.neg_apply, hx0, hx_star0, sub_self, inner_zero_right,
    sub_zero] at hibp
  have hint_raw := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn ht
    (hx_cont.sub hx_star_cont) hp_cont (hg_int.sub hg_star_int) hp'_int
  have hint_lhs : IntervalIntegrable (fun t ↦ inner ℝ (p t) (g t (x t) (u t) -
      g t (x_star t) (u_star t)) - inner ℝ (-p' t) (x t - x_star t)) volume t₀ t₁ :=
    ⟨hint_raw.1.congr_fun (fun t _ ↦ by simp only [Pi.sub_apply, inner_neg_left]; ring)
      measurableSet_Ioc,
      hint_raw.2.congr_fun (fun t _ ↦ by simp only [Pi.sub_apply, inner_neg_left]; ring)
      measurableSet_Ioc⟩
  have hrun_le : (∫ t in t₀..t₁, f t (x t) (u t)) - ∫ t in t₀..t₁, f t (x_star t) (u_star t) ≤
      -inner ℝ (p t₁) (x t₁ - x_star t₁) := by
    rw [← intervalIntegral.integral_sub hf_int hf_star_int]
    have h_ae : (fun t ↦ f t (x t) (u t) - f t (x_star t) (u_star t)) ≤ᵐ[volume.restrict
        (Icc t₀ t₁)] fun t ↦ -(inner ℝ (p t) (g t (x t) (u t) - g t (x_star t) (u_star t)) -
          inner ℝ (-p' t) (x t - x_star t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hmax, hadj] with t ht_m hmax_t hadj_t
      have h1 := hmax_t (u t) (hu_mem t ht_m); have h2 := hadj_t (x t) (u t) (hu_mem t ht_m)
      simp only [Dynamics.pontryaginHamiltonian_apply, inner_sub_right, inner_neg_left] at h1 h2 ⊢
      linarith
    calc (∫ t in t₀..t₁, (f t (x t) (u t) - f t (x_star t) (u_star t)))
      _ ≤ ∫ t in t₀..t₁, -(inner ℝ (p t) (g t (x t) (u t) - g t (x_star t) (u_star t)) -
            inner ℝ (-p' t) (x t - x_star t)) :=
          intervalIntegral.integral_mono_ae_restrict ht (hf_int.sub hf_star_int) hint_lhs.neg h_ae
      _ = -inner ℝ (p t₁) (x t₁ - x_star t₁) := by rw [intervalIntegral.integral_neg, ← hibp]
  have hproj_eq : x_star t₁ - x_ref = K.proj ((x_star t₁ - x_ref) + (ξ - p t₁)) := by
    rw [ProperCone.eq_proj_iff, add_sub_cancel_left]; exact ⟨hterm_star, hcomp, hpolar⟩
  have hdiff : inner ℝ (ξ - p t₁) (x t₁ - x_star t₁) ≤ 0 := by
    have hobt := ProperCone.inner_sub_proj_le_zero (z := (x_star t₁ - x_ref) + (ξ - p t₁)) hterm
    rwa [← hproj_eq, add_sub_cancel_left, sub_sub_sub_cancel_right] at hobt
  have hterm_ineq : φ (x t₁) - φ (x_star t₁) ≤ inner ℝ (p t₁) (x t₁ - x_star t₁) := by
    rw [inner_sub_left] at hdiff; linarith [hφ_sup (x t₁) hterm]
  simp only [Dynamics.bolzaCost_apply]; linarith

/-- Free-endpoint specialization of `bolzaCost_le_of_pontryagin_conic_admissible_max`
(`K = ⊤`). -/
theorem bolzaCost_le_of_pontryagin_free_endpoint_admissible_max {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace V]
    {g : ℝ → H → V → H} {f : ℝ → H → V → ℝ} {φ : H → ℝ} {U : Set V} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {x₀ : H} {x_star : ℝ → H} {u_star : ℝ → V}
    (hadm_star : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star) {p p' : ℝ → H}
    (hp_ac : AbsolutelyContinuousOnInterval p t₀ t₁)
    (hp'_int : IntervalIntegrable p' volume t₀ t₁)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt p (p' t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ u ∈ U,
      Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) u ≤
        Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) (u_star t))
    (hadj : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ y : H, ∀ u ∈ U,
      Dynamics.pontryaginHamiltonian g f t y (p t) u -
        Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) u ≤ -inner ℝ (p' t) (y - x_star t))
    (hφ_sup : ∀ y : H, φ y - φ (x_star t₁) ≤ inner ℝ (p t₁) (y - x_star t₁))
    {x : ℝ → H} {u : ℝ → V} (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x u) :
    Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star :=
  bolzaCost_le_of_pontryagin_conic_admissible_max (K := ⊤) (x_ref := 0) (ξ := p t₁) ht hadm_star
    trivial hp_ac hp'_int hp_deriv hmax hadj (fun y _ ↦ hφ_sup y) (by simp) (by simp) hadm trivial

/-- Fixed-endpoint specialization of `bolzaCost_le_of_pontryagin_conic_admissible_max`
(`K = ⊥`, `ch8.tex:635`). -/
theorem bolzaCost_le_of_pontryagin_fixed_endpoint_admissible_max {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace V]
    {g : ℝ → H → V → H} {f : ℝ → H → V → ℝ} {φ : H → ℝ} {U : Set V} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {x₀ x_ref : H} {x_star : ℝ → H} {u_star : ℝ → V}
    (hadm_star : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hterm_star : x_star t₁ = x_ref) {p p' : ℝ → H}
    (hp_ac : AbsolutelyContinuousOnInterval p t₀ t₁)
    (hp'_int : IntervalIntegrable p' volume t₀ t₁)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt p (p' t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ u ∈ U,
      Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) u ≤
        Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) (u_star t))
    (hadj : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ y : H, ∀ u ∈ U,
      Dynamics.pontryaginHamiltonian g f t y (p t) u -
        Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) u ≤ -inner ℝ (p' t) (y - x_star t))
    {x : ℝ → H} {u : ℝ → V} (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x u)
    (hterm : x t₁ = x_ref) :
    Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star :=
  bolzaCost_le_of_pontryagin_conic_admissible_max (K := ⊥) (x_ref := x_ref) (ξ := 0) ht hadm_star
    (by simp [hterm_star]) hp_ac hp'_int hp_deriv hmax hadj
    (fun y hy ↦ by
      have hy_eq : y = x_ref := sub_eq_zero.mp (ClosedSubmodule.mem_bot.mp hy)
      simp [hy_eq, hterm_star])
    (by simp) (by simp [hterm_star]) hadm (by simp [hterm])

private def coordZeroCone {n : ℕ} (I_fix : Finset (Fin n)) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {y | ∀ i ∈ I_fix, y i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' _ x hx i hi := by simp [hx i hi]
  isClosed' := by
    rw [show {y : EuclideanSpace ℝ (Fin n) | ∀ i ∈ I_fix, y i = 0} =
        ⋂ i, ⋂ (_ : i ∈ I_fix), {y | EuclideanSpace.proj (𝕜 := ℝ) i y = 0} by ext y; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const

/-- **Mixed fixed/free-coordinate endpoint sufficiency** (`ch8.tex:633-637`) on
`EuclideanSpace ℝ (Fin n)`: coordinates in `I_fix` are pinned to `x_ref i`, while free coordinates
`i ∉ I_fix` satisfy `p t₁ i = ξ i` (typically `∂φ/∂x_i`). -/
theorem bolzaCost_le_of_pontryagin_mixed_endpoint_admissible_max {n : ℕ} {V : Type*}
    [TopologicalSpace V] {g : ℝ → EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → V → ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set V}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {x₀ x_ref : EuclideanSpace ℝ (Fin n)} (I_fix : Finset (Fin n))
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → V}
    (hadm_star : IsAdmissibleProcess g f U t₀ t₁ x₀ x_star u_star)
    (hterm_star : ∀ i ∈ I_fix, x_star t₁ i = x_ref i)
    {p p' : ℝ → EuclideanSpace ℝ (Fin n)} (hp_ac : AbsolutelyContinuousOnInterval p t₀ t₁)
    (hp'_int : IntervalIntegrable p' volume t₀ t₁)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt p (p' t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ u ∈ U,
      Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) u ≤
        Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) (u_star t))
    (hadj : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ y : EuclideanSpace ℝ (Fin n), ∀ u ∈ U,
      Dynamics.pontryaginHamiltonian g f t y (p t) u -
        Dynamics.pontryaginHamiltonian g f t (x_star t) (p t) u ≤ -inner ℝ (p' t) (y - x_star t))
    {ξ : EuclideanSpace ℝ (Fin n)}
    (hφ_sup : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i ∈ I_fix, y i = x_ref i) →
      φ y - φ (x_star t₁) ≤ inner ℝ ξ (y - x_star t₁))
    (hfree : ∀ i : Fin n, i ∉ I_fix → p t₁ i = ξ i) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → V} (hadm : IsAdmissibleProcess g f U t₀ t₁ x₀ x u)
    (hterm : ∀ i ∈ I_fix, x t₁ i = x_ref i) :
    Dynamics.bolzaCost f φ t₀ t₁ x u ≤ Dynamics.bolzaCost f φ t₀ t₁ x_star u_star := by
  have hmem_cone : ∀ y : EuclideanSpace ℝ (Fin n),
      y - x_ref ∈ coordZeroCone I_fix ↔ ∀ i ∈ I_fix, y i = x_ref i := fun y ↦ by
    change (∀ i ∈ I_fix, (y - x_ref).ofLp i = 0) ↔ ∀ i ∈ I_fix, y.ofLp i = x_ref.ofLp i
    simp only [PiLp.sub_apply, sub_eq_zero]
  have h_orth : ∀ y ∈ coordZeroCone I_fix, inner ℝ y (ξ - p t₁) = 0 := fun y hy ↦ by
    have hy' : ∀ i ∈ I_fix, y i = 0 := hy
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ I_fix <;> simp [hy', hi, PiLp.sub_apply, hfree]
  refine bolzaCost_le_of_pontryagin_conic_admissible_max (K := coordZeroCone I_fix)
    (x_ref := x_ref) (ξ := ξ) ht hadm_star ((hmem_cone _).mpr hterm_star) hp_ac hp'_int hp_deriv
    hmax hadj (fun y hy ↦ hφ_sup y ((hmem_cone y).mp hy))
    (ProperCone.mem_polar_iff.mpr fun y hy ↦ (h_orth y hy).le)
    (by rw [real_inner_comm]; exact h_orth _ ((hmem_cone _).mpr hterm_star))
    hadm ((hmem_cone _).mpr hterm)

end SufficiencyAndEndpoints

/-! ### Joint non-vacuity and Theorem 1/2 instantiation witnesses -/

section Witnesses

/-- **Joint non-vacuity witness for Theorem 1 (`pontryagin_box_scalar_real`):**
On `[0, 2]` with `U = [0, 1]`, dynamics `ẋ = u`, running payoff `x - u^2 / 2`, zero terminal
payoff, and `x₀ = 0`, the clamped control `u*(t) = clampInterval 0 1 (2 - t)` is globally optimal,
instantiates Theorem 1 (`lam*(t) = 2 - t`), saturates on `[0, 1]` (`u* = 1`, `H_u = 1 - t ≥ 0`),
and lies strictly in the interior `(0, 1)` on `(1, 2)` (`u* = 2 - t`, `H_u = 0`). -/
theorem scalar_box_control_witness :
    let g : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ x - u ^ 2 / 2
    let φ : ℝ → ℝ := fun _ ↦ 0
    let u_star : ℝ → ℝ := fun t ↦ clampInterval 0 1 (2 - t)
    let x_star : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u_star s
    let lam : ℝ → ℝ := fun t ↦ 2 - t
    IsAdmissibleProcess g f (Icc (0 : ℝ) 1) 0 2 0 x_star u_star ∧
    (∀ x u : ℝ → ℝ, IsAdmissibleProcess g f (Icc (0 : ℝ) 1) 0 2 0 x u →
      Dynamics.bolzaCost f φ 0 2 x u ≤ Dynamics.bolzaCost f φ 0 2 x_star u_star) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, u_star t = 1 ∧
      0 ≤ deriv (fun v : ℝ ↦ f t (x_star t) v + lam t * g t (x_star t) v) (u_star t)) ∧
    (∀ t ∈ Ioo (1 : ℝ) 2, u_star t = 2 - t ∧
      deriv (fun v : ℝ ↦ f t (x_star t) v + lam t * g t (x_star t) v) (u_star t) = 0) ∧
    ∃ lam₁ : ℝ → ℝ, AbsolutelyContinuousOnInterval lam₁ 0 2 ∧
      lam₁ 2 = deriv φ (x_star 2) := by
  intro g f φ u_star x_star lam
  have hu_cont : Continuous u_star :=
    continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))
  have hx_cont : Continuous x_star :=
    intervalIntegral.continuous_primitive (fun a b ↦ hu_cont.intervalIntegrable a b) 0
  have hadm_star : IsAdmissibleProcess g f (Icc (0 : ℝ) 1) 0 2 0 x_star u_star :=
    ⟨by simp [x_star], hx_cont.continuousOn, fun t _ ↦ clampInterval_mem_Icc zero_le_one _,
      hu_cont.aestronglyMeasurable, hu_cont.intervalIntegrable 0 2,
      (hx_cont.sub ((hu_cont.pow 2).div_const 2)).intervalIntegrable 0 2,
      fun t _ ↦ by simp [x_star, g]⟩
  have hlam_ac : AbsolutelyContinuousOnInterval lam 0 2 :=
    (LipschitzWith.const (2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hlam_deriv : ∀ t : ℝ, HasDerivAt lam (-1) t := fun t ↦
    (((hasDerivAt_id t).fun_neg.const_add (2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (sub_eq_add_neg 2 s).symm)).congr_deriv (by ring)
  have hmax : ∀ t : ℝ, ∀ v ∈ Icc (0 : ℝ) 1,
      Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t) := fun t v hv ↦ by
    simp only [pontryaginHamiltonian_real, f, g, lam]
    have hdiff : (x_star t - v ^ 2 / 2 + (2 - t) * v) -
        (x_star t - u_star t ^ 2 / 2 + (2 - t) * u_star t) =
        (2 - t - u_star t) * (v - u_star t) - (v - u_star t) ^ 2 / 2 := by ring
    have hprod_le : (2 - t - u_star t) * (v - u_star t) ≤ 0 := by
      dsimp only [u_star]
      rcases le_total (2 - t) 0 with hle | hge
      · rw [clampInterval_of_le_left zero_le_one hle]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hv.1])
      · rcases le_total (2 - t) 1 with hle1 | hge1
        · rw [clampInterval_of_mem zero_le_one ⟨hge, hle1⟩]; simp
        · rw [clampInterval_of_right_le zero_le_one hge1]
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hv.2])
    linarith [sq_nonneg (v - u_star t)]
  have hopt : ∀ x u : ℝ → ℝ, IsAdmissibleProcess g f (Icc (0 : ℝ) 1) 0 2 0 x u →
      Dynamics.bolzaCost f φ 0 2 x u ≤ Dynamics.bolzaCost f φ 0 2 x_star u_star := fun x u h ↦
    bolzaCost_le_of_pontryagin_free_endpoint_admissible_max (p := lam) (p' := fun _ ↦ -1)
      (by norm_num) hadm_star hlam_ac intervalIntegrable_const (Eventually.of_forall hlam_deriv)
      (Eventually.of_forall hmax) (Eventually.of_forall fun t y v _ ↦ by
        simp only [pontryaginHamiltonian_real, f, g, RCLike.inner_apply, conj_trivial]; linarith)
      (fun y ↦ by simp only [φ, lam, sub_self, inner_zero_left, le_refl]) h
  obtain ⟨lam₁, hl₁_ac, hl₁_end, -⟩ := pontryagin_box_scalar_real zero_le_one (by norm_num)
    (contDiff_snd.comp contDiff_snd)
    ((contDiff_fst.comp contDiff_snd).sub (((contDiff_snd.comp contDiff_snd).pow 2).div_const 2))
    contDiff_const hadm_star hopt
  have hder_u : ∀ t : ℝ,
      deriv (fun v : ℝ ↦ f t (x_star t) v + lam t * g t (x_star t) v) (u_star t) =
        lam t - u_star t := fun t ↦
    ((((((hasDerivAt_pow 2 (u_star t)).div_const 2).fun_neg.fun_add
      ((hasDerivAt_id (u_star t)).const_mul (lam t))).const_add (x_star t)).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by dsimp only [f, g, id]; ring)).congr_deriv
      (by ring)).deriv
  refine ⟨hadm_star, hopt, fun t ht ↦ ?_, fun t ht ↦ ?_, lam₁, hl₁_ac, hl₁_end⟩
  · rw [hder_u]; dsimp only [u_star]
    rw [clampInterval_of_right_le zero_le_one (by linarith [ht.2])]
    exact ⟨rfl, by dsimp [lam]; linarith [ht.2]⟩
  · rw [hder_u]; dsimp only [u_star]
    rw [clampInterval_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    exact ⟨rfl, by dsimp [lam]; ring⟩

/-- **Joint non-vacuity witness for Theorem 2 (`pontryagin_smooth_finite_horizon`):**
On `[0, 2]` with 2D state `x = (x₀, x₁)`, 2D box control `u ∈ [0, 1] × [0, 2]`, dynamics
`ẋ₀ = x₁ + u₀`, `ẋ₁ = u₁`, running payoff `x₀ - (u₀^2 + u₁^2) / 2`, zero terminal payoff, and
initial state `0`, `u*(t) = (clamp [0,1] (2 - t), clamp [0,2] ((2 - t)^2 / 2))` with costate
`λ*(t) = (2 - t, (2 - t)^2 / 2)` is globally optimal and instantiates
`pontryagin_smooth_finite_horizon`. -/
theorem multistate_box_control_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let g : ℝ → E2 → E2 → E2 := fun _ x u ↦ WithLp.toLp 2 ![x 1 + u 0, u 1]
    let f : ℝ → E2 → E2 → ℝ := fun _ x u ↦ x 0 - (u 0 ^ 2 + u 1 ^ 2) / 2
    let φ : E2 → ℝ := fun _ ↦ 0
    let U : Set E2 := {v | v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 ∈ Icc (0 : ℝ) 2}
    let u_star : ℝ → E2 := fun t ↦
      WithLp.toLp 2 ![clampInterval 0 1 (2 - t), clampInterval 0 2 ((2 - t) ^ 2 / 2)]
    let x1_star : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u_star s 1
    let x0_star : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (x1_star s + u_star s 0)
    let x_star : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![x0_star t, x1_star t]
    IsAdmissibleProcess g f U 0 2 0 x_star u_star ∧
    (∀ x u : ℝ → E2, IsAdmissibleProcess g f U 0 2 0 x u →
      Dynamics.bolzaCost f φ 0 2 x u ≤ Dynamics.bolzaCost f φ 0 2 x_star u_star) ∧
    ∃ lam : ℝ → E2, AbsolutelyContinuousOnInterval lam 0 2 ∧
      lam 2 = gradient φ (x_star 2) := by
  intro E2 g f φ U u_star x1_star x0_star x_star
  have mk2_c : ∀ {a b : ℝ → ℝ}, Continuous a → Continuous b →
      Continuous (fun t ↦ (WithLp.toLp 2 ![a t, b t] : E2)) := fun ha hb ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact ha; exact hb])
  have hu_cont : Continuous u_star := mk2_c
    (continuous_const.min (continuous_const.max (continuous_const.sub continuous_id)))
    (continuous_const.min
      (continuous_const.max (((continuous_const.sub continuous_id).pow 2).div_const 2)))
  have hx1_cont : Continuous x1_star := intervalIntegral.continuous_primitive (fun a b ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hu_cont).intervalIntegrable a b) 0
  have hx0_cont : Continuous x0_star := intervalIntegral.continuous_primitive (fun a b ↦
    (hx1_cont.add ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      hu_cont)).intervalIntegrable a b) 0
  have hx_cont : Continuous x_star := mk2_c hx0_cont hx1_cont
  have hg_cont : Continuous (fun s ↦ g s (x_star s) (u_star s)) := mk2_c
    (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hx_cont).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hu_cont))
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hu_cont)
  have hf_cont : Continuous (fun s ↦ f s (x_star s) (u_star s)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hx_cont).sub
      (((((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hu_cont).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hu_cont).pow 2)).div_const 2)
  have hx_sol : ∀ t ∈ Icc (0 : ℝ) 2,
      x_star t = 0 + ∫ s in (0 : ℝ)..t, g s (x_star s) (u_star s) := fun t _ ↦ by
    rw [zero_add]; apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := volume) 0 t)
    change x_star t i =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ s in (0 : ℝ)..t, g s (x_star s) (u_star s))
    rw [← hcomm]; fin_cases i <;> [simp [x_star, x0_star, x1_star, g]; simp [x_star, x1_star, g]]
  have hadm_star : IsAdmissibleProcess g f U 0 2 0 x_star u_star :=
    ⟨by apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i
        fin_cases i <;> simp [x_star, x0_star, x1_star],
      hx_cont.continuousOn,
      fun t _ ↦ ⟨clampInterval_mem_Icc zero_le_one _, clampInterval_mem_Icc (by norm_num) _⟩,
      hu_cont.aestronglyMeasurable, hg_cont.intervalIntegrable 0 2,
      hf_cont.intervalIntegrable 0 2, hx_sol⟩
  let lam : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![2 - t, (2 - t) ^ 2 / 2]
  let lam' : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![-1, -(2 - t)]
  let e0 : E2 := EuclideanSpace.single 0 1; let e1 : E2 := EuclideanSpace.single 1 1
  have hlam_deriv : ∀ t : ℝ, HasDerivAt lam (lam' t) t := fun t ↦ by
    have d0 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t :=
      (((hasDerivAt_id t).fun_neg.const_add (2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (sub_eq_add_neg 2 s).symm)).congr_deriv (by ring)
    have d1 : HasDerivAt (fun s : ℝ ↦ (2 - s) ^ 2 / 2) (-(2 - t)) t :=
      ((d0.pow 2).div_const 2).congr_deriv (by ring)
    refine (((d0.smul_const e0).fun_add (d1.smul_const e1)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; dsimp only [E2]
      fin_cases i <;> simp [lam, e0, e1, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
    · apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; dsimp only [E2]
      fin_cases i <;> simp [lam', e0, e1, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
  have hl0 : Continuous lam := mk2_c (continuous_const.sub continuous_id)
    (((continuous_const.sub continuous_id).pow 2).div_const 2)
  have hl'_cont : Continuous lam' :=
    mk2_c continuous_const (continuous_const.sub continuous_id).neg
  have hlam_ac : AbsolutelyContinuousOnInterval lam 0 2 := by
    have h_sol : ∀ t ∈ Icc (0 : ℝ) 2, lam t = lam 0 + ∫ s in (0 : ℝ)..t, lam' s := fun t _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅) hl0.continuousOn
        (fun s _ ↦ hlam_deriv s) (hl'_cont.intervalIntegrable 0 t)]; abel
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (by norm_num) ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
        (hl'_cont.intervalIntegrable 0 2))).mpr h_sol).1
  have hmax : ∀ t : ℝ, ∀ v ∈ U,
      Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) (u_star t) := fun t v hv ↦ by
    dsimp only [E2] at *
    simp only [pontryaginHamiltonian_euclidean, f, g, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, lam, u_star]
    have hquad (a_u b_u : ℝ) (hab_u : a_u ≤ b_u) (c r : ℝ) (hr : r ∈ Icc a_u b_u) :
        c * r - r ^ 2 / 2 ≤ c * clampInterval a_u b_u c - (clampInterval a_u b_u c) ^ 2 / 2 := by
      rcases le_total c a_u with hle | hge
      · rw [clampInterval_of_le_left hab_u hle]; nlinarith [hr.1, sq_nonneg (r - a_u)]
      · rcases le_total c b_u with hle1 | hge1
        · rw [clampInterval_of_mem hab_u ⟨hge, hle1⟩]; nlinarith [sq_nonneg (r - c)]
        · rw [clampInterval_of_right_le hab_u hge1]; nlinarith [hr.2, sq_nonneg (r - b_u)]
    linarith [hquad 0 1 zero_le_one (2 - t) (v 0) hv.1,
      hquad 0 2 (by norm_num) ((2 - t) ^ 2 / 2) (v 1) hv.2]
  have hadj : ∀ t : ℝ, ∀ y v : E2,
      Dynamics.pontryaginHamiltonian g f t y (lam t) v -
        Dynamics.pontryaginHamiltonian g f t (x_star t) (lam t) v ≤
        -inner ℝ (lam' t) (y - x_star t) := fun t y v ↦ by
    dsimp only [E2] at *
    simp only [pontryaginHamiltonian_euclidean, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, f, g, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, lam, lam', PiLp.sub_apply]; linarith
  have hopt : ∀ x u : ℝ → E2, IsAdmissibleProcess g f U 0 2 0 x u →
      Dynamics.bolzaCost f φ 0 2 x u ≤ Dynamics.bolzaCost f φ 0 2 x_star u_star := fun x u h ↦
    bolzaCost_le_of_pontryagin_free_endpoint_admissible_max (p := lam) (p' := lam') (by norm_num)
      hadm_star hlam_ac (hl'_cont.intervalIntegrable 0 2) (Eventually.of_forall hlam_deriv)
      (Eventually.of_forall hmax) (Eventually.of_forall fun t y v _ ↦ hadj t y v)
      (fun y ↦ by rw [PiLp.inner_apply]; simp [φ, lam]) h
  let pX (i : Fin 2) : ℝ × E2 × E2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ E2 E2).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × E2)))
  let pU (i : Fin 2) : ℝ × E2 × E2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ E2 E2).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × E2)))
  have hg_cd : ContDiff ℝ 1 (fun p : ℝ × E2 × E2 ↦ g p.1 p.2.1 p.2.2) := by
    rw [show (fun p : ℝ × E2 × E2 ↦ g p.1 p.2.1 p.2.2) =
        ⇑((pX 1 + pU 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          (pU 1).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) by
      ext p i; dsimp only [g, pX, pU]
      fin_cases i <;> simp [EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]]
    exact ContinuousLinearMap.contDiff _
  have hf_cd : ContDiff ℝ 1 (fun p : ℝ × E2 × E2 ↦ f p.1 p.2.1 p.2.2) :=
    (pX 0).contDiff.sub ((((pU 0).contDiff.pow 2).add ((pU 1).contDiff.pow 2)).div_const 2)
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E2)]; refine ⟨3, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hv0 : ‖v.ofLp 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hv.1.1, hv.1.2]
    have hv1 : ‖v.ofLp 1‖ ^ 2 ≤ 4 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hv.2.1, hv.2.2]
    calc √(‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) ≤ √9 := Real.sqrt_le_sqrt (by linarith)
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨lam₁, hl₁_ac, hl₁_end, -⟩ :=
    pontryagin_smooth_finite_horizon_of_bounded (by norm_num) ⟨0, by simp [U]⟩ hU_bdd
      hg_cd hf_cd contDiff_const hadm_star hopt
  exact ⟨hadm_star, hopt, lam₁, hl₁_ac, hl₁_end⟩

end Witnesses

end Papers.arxiv_2604_05882
