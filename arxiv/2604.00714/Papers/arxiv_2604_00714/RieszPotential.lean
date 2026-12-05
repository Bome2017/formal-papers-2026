module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00714.RieszKernel

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2604_00714.CauchyFunctional
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Axiomatic Characterization of the Riesz Potential (Section 6)

This module formalizes the main Riesz potential characterization results in Section 6 of
Daniel Cao Labora and Marc Jornet, *Characterizations of fractional operators via integral
transforms* (`arXiv:2604.00714v2`), in Lean with standard axioms.

Building on `Papers.arxiv_2604_00714.RieszKernel`, we prove intended-domain non-vacuity of the
characterization hypotheses on the Riesz kernel family `rieszKernel n`, Theorem 6.1
(`rieszPotential_characterization` and `rieszKernel_ae_eq_of_rieszPotential_characterization`),
Remark 6.2 (`rieszPotential_characterization_limit` replacing the interior identity at `α₀` by the
boundary limit as `α → n⁻`), Remark 6.3 (1D integer-order obstruction `natCast_notMem_Ioo_one`
together with the explicit rotation-twisted non-convolution counterexample
`exists_nonconvolution_riesz_semigroup` in dimension `n ≥ 2`), and Remark 3.3 (extension to
complex-valued Schwartz functions via real and imaginary splitting, moved to Section 3 in `v2`).

## Main declarations

* `Papers.arxiv_2604_00714.rieszKernel_satisfies_characterization_hypotheses`
* `Papers.arxiv_2604_00714.rieszPotential_characterization`
* `Papers.arxiv_2604_00714.rieszKernel_ae_eq_of_rieszPotential_characterization`
* `Papers.arxiv_2604_00714.continuousWithinAt_symbol_iff_continuousWithinAt_potential_fourier`
* `Papers.arxiv_2604_00714.rieszPotential_characterization_limit`
* `Papers.arxiv_2604_00714.natCast_notMem_Ioo_one`,
  `Papers.arxiv_2604_00714.exists_nonconvolution_riesz_semigroup`
* `Papers.arxiv_2604_00714.reSchwartz`, `Papers.arxiv_2604_00714.imSchwartz`,
  `Papers.arxiv_2604_00714.ofRealSchwartz`,
  `Papers.arxiv_2604_00714.rieszPotentialComplex_eq_re_add_im`,
  `Papers.arxiv_2604_00714.rieszPotential_characterization_complex`,
  `Papers.arxiv_2604_00714.rieszPotential_characterization_limit_complex`,
  `Papers.arxiv_2604_00714.complexLinear_realPreserving_decomp`

## Source correspondence

* `formato_plano_sin_color.tex`, Section 6 (lines 528–552) and
  Section 3, Remark 3.3 (lines 282–284):
  - Theorem 6.1 (lines 532–543): `rieszPotential_characterization`,
    `rieszKernel_ae_eq_of_rieszPotential_characterization`.
  - Remark 6.2 (lines 545–547): `rieszPotential_characterization_limit`.
  - Remark 6.3 (lines 550–552): `natCast_notMem_Ioo_one`,
    `exists_nonconvolution_riesz_semigroup`.
  - Remark 3.3 (lines 282–284, moved from Section 6 in `v2`):
    `rieszPotential_characterization_complex`,
    `rieszPotential_characterization_limit_complex`, `complexLinear_realPreserving_decomp`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ComplexOrder ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2604_00714

/-! ### 1. Intended-Domain Non-Vacuity -/

/-- Intended-domain non-vacuity: `(rieszKernel n, fun α x ↦ 1 / ‖x‖ ^ α)` satisfies all
hypotheses of `rieszPotential_characterization` and `rieszPotential_characterization_limit`. -/
theorem rieszKernel_satisfies_characterization_hypotheses {n : ℕ} (hn : 1 ≤ n) :
    (∀ α ∈ Set.Ioo (0 : ℝ) n,
      HasDistributionalAngularFourier (rieszKernel n α) (fun x ↦ 1 / ‖x‖ ^ α)) ∧
    (∃ α₀ ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      (1 / ‖x‖ ^ α₀ : ℝ) = 1 / ‖x‖ ^ α₀) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      Tendsto (fun α : ℝ ↦ (1 / ‖x‖ ^ α : ℝ)) (𝓝[<] (n : ℝ)) (𝓝 (1 / ‖x‖ ^ n))) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n, α + β ∈ Set.Ioo (0 : ℝ) n →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
        Integrable (fun y ↦ rieszKernel n α (x - y) *
          ∫ z, rieszKernel n β (y - z) * f z) volume) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n, α + β ∈ Set.Ioo (0 : ℝ) n →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        (fun x ↦ ∫ y, rieszKernel n (α + β) (x - y) * f y) =ᵐ[volume]
          fun x ↦ ∫ y, rieszKernel n α (x - y) * ∫ z, rieszKernel n β (y - z) * f z) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n, α + β ∈ Set.Ioo (0 : ℝ) n →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (g_hat : EuclideanSpace ℝ (Fin n) → ℂ),
        HasAngularFourier (fun y ↦ ((∫ z, rieszKernel n β (y - z) * f z : ℝ) : ℂ)) g_hat →
        HasAngularFourier
          (fun x ↦ ((∫ y, rieszKernel n α (x - y) *
            ∫ z, rieszKernel n β (y - z) * f z : ℝ) : ℂ))
          (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) * g_hat x)) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ α₀ ∈ Set.Ioo (0 : ℝ) n,
        ContinuousWithinAt (fun α : ℝ ↦ (1 / ‖x‖ ^ α : ℝ)) (Set.Ioo (0 : ℝ) n) α₀) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfour : ∀ α ∈ Set.Ioo (0 : ℝ) n,
      HasDistributionalAngularFourier (rieszKernel n α) (fun x ↦ 1 / ‖x‖ ^ α) :=
    fun α hα ↦ rieszKernel_hasDistributionalAngularFourier hα.1 hα.2
  refine ⟨hfour, ⟨(n : ℝ) / 2, ⟨half_pos hn_pos, half_lt_self hn_pos⟩, fun _ _ ↦ rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcont : Continuous (fun α : ℝ ↦ (1 / ‖x‖ ^ α : ℝ)) :=
      continuous_const.div (continuous_const.rpow continuous_id fun _ ↦ Or.inl hxpos.ne')
        fun α ↦ (Real.rpow_pos_of_pos hxpos α).ne'
    simpa [Real.rpow_natCast] using (hcont.tendsto (n : ℝ)).mono_left nhdsWithin_le_nhds
  · exact fun α hα β hβ hαβ f x ↦
      (rieszPotential_comp_rieszPotential hα.1 hβ.1 hαβ.2 f x).1
  · intro α hα β hβ hαβ f
    filter_upwards with x
    exact ((rieszPotential_comp_rieszPotential hα.1 hβ.1 hαβ.2 f x).2).symm
  · intro α hα β hβ hαβ f g_hat hg_hat
    have hβ_pair := (hfour β hβ).2.2.2.2.2 f
    have hg_eq := hg_hat.ae_eq_right hβ_pair
    have hmul_eq : (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) * g_hat x) =ᵐ[volume]
        fun x ↦ ((1 / ‖x‖ ^ (α + β) : ℝ) : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) x := by
      filter_upwards [hg_eq, ae_ne_zero_euclidean hn] with x hx hxz
      rw [hx, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [one_div_mul_one_div, ← Real.rpow_add (norm_pos_iff.mpr hxz)]
    have hcomp_eq : (fun x ↦ ((∫ y, rieszKernel n α (x - y) *
          ∫ z, rieszKernel n β (y - z) * f z : ℝ) : ℂ)) =
        fun x ↦ ((rieszPotential n (α + β) f x : ℝ) : ℂ) := by
      ext x; congr 1; exact (rieszPotential_comp_rieszPotential hα.1 hβ.1 hαβ.2 f x).2
    rw [hcomp_eq]
    intro φ
    have hαβ_pair := (hfour (α + β) hαβ).2.2.2.2.2 f φ
    have hsym_ae : (fun x ↦ ((1 / ‖x‖ ^ (α + β) : ℝ) : ℂ) *
          angularFourier (fun y ↦ (f y : ℂ)) x * φ x) =ᵐ[volume]
        fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) * g_hat x * φ x :=
      hmul_eq.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
    refine ⟨hαβ_pair.1, hαβ_pair.2.1.congr hsym_ae, ?_⟩
    simp_rw [rieszPotential_apply]
    rw [hαβ_pair.2.2, integral_congr_ae hsym_ae]
  · intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨(n : ℝ) / 2, ⟨half_pos hn_pos, half_lt_self hn_pos⟩, ?_⟩
    exact (continuous_const.div (continuous_const.rpow continuous_id fun _ ↦ Or.inl hxpos.ne')
      fun α ↦ (Real.rpow_pos_of_pos hxpos α).ne').continuousWithinAt

/-! ### 2. Axiomatic Characterization of the Riesz Potential (Theorem 6.1 & Remark 6.2) -/

private theorem symbol_mul_eq_of_hypotheses {n : ℕ}
    {K K_hat : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, HasDistributionalAngularFourier (K α) (K_hat α))
    (h_index : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n → ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        (fun x ↦ ∫ y, K (α + β) (x - y) * f y) =ᵐ[volume]
          fun x ↦ ∫ y, K α (x - y) * ∫ z, K β (y - z) * f z)
    (h_comp_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n →
        ∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (g_hat : EuclideanSpace ℝ (Fin n) → ℂ),
          HasAngularFourier (fun y ↦ ((∫ z, K β (y - z) * f z : ℝ) : ℂ)) g_hat →
          HasAngularFourier
            (fun x ↦ ((∫ y, K α (x - y) * ∫ z, K β (y - z) * f z : ℝ) : ℂ))
            (fun x ↦ (K_hat α x : ℂ) * g_hat x))
    {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) n) (hβ : β ∈ Set.Ioo (0 : ℝ) n)
    (hαβ : α + β ∈ Set.Ioo (0 : ℝ) n) :
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → K_hat (α + β) x = K_hat α x * K_hat β x := by
  let g := realGaussianSchwartz n
  have hβ_pair := (h_four β hβ).2.2.2.2.2 g
  have hcomp_pair := h_comp_four α hα β hβ hαβ g _ hβ_pair
  have hindex_c : (fun x ↦ ((∫ y, K α (x - y) * ∫ z, K β (y - z) * g z : ℝ) : ℂ)) =ᵐ[volume]
      fun x ↦ ((∫ y, K (α + β) (x - y) * g y : ℝ) : ℂ) :=
    (h_index α hα β hβ hαβ g).symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hαβ_pair1 := hcomp_pair.congr_left hindex_c
  have hαβ_pair2 := (h_four (α + β) hαβ).2.2.2.2.2 g
  have hae : (fun x ↦ (K_hat (α + β) x : ℂ) * angularFourier (fun y ↦ (g y : ℂ)) x) =ᵐ[volume]
      fun x ↦ (K_hat α x : ℂ) * ((K_hat β x : ℂ) * angularFourier (fun y ↦ (g y : ℂ)) x) :=
    hαβ_pair2.ae_eq_right hαβ_pair1
  have hg_cont : Continuous (angularFourier (fun y ↦ (g y : ℂ))) := by
    have hsch : (fun y ↦ (g y : ℂ)) = ⇑(g.postcompCLM Complex.ofRealCLM) := rfl
    rw [hsch]
    exact (angularFourierCLM n _).continuous.congr fun x ↦ angularFourierCLM_apply _ x
  have hcontL : ContinuousOn
      (fun x ↦ (K_hat (α + β) x : ℂ) * angularFourier (fun y ↦ (g y : ℂ)) x)
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} :=
    (Complex.continuous_ofReal.comp_continuousOn (h_four (α + β) hαβ).2.2.1).mul
      hg_cont.continuousOn
  have hcontR : ContinuousOn
      (fun x ↦ (K_hat α x : ℂ) * ((K_hat β x : ℂ) * angularFourier (fun y ↦ (g y : ℂ)) x))
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} :=
    (Complex.continuous_ofReal.comp_continuousOn (h_four α hα).2.2.1).mul
      ((Complex.continuous_ofReal.comp_continuousOn (h_four β hβ).2.2.1).mul
        hg_cont.continuousOn)
  have heq_on := Measure.eqOn_open_of_ae_eq (hae.filter_mono ae_restrict_le)
    isOpen_ne hcontL hcontR
  intro x hx
  have hpt := heq_on hx
  dsimp only at hpt
  rw [← mul_assoc, ← Complex.ofReal_mul] at hpt
  exact Complex.ofReal_injective
    (mul_right_cancel₀ (angularFourier_realGaussianSchwartz_ne_zero n x) hpt)

private theorem symbol_pos_of_mul_and_pos {n : ℕ} {R : ℝ → ℝ}
    (hmul : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n → R (α + β) = R α * R β)
    (hpos₀ : ∃ α₀ ∈ Set.Ioo (0 : ℝ) n, 0 < R α₀) :
    ∀ γ ∈ Set.Ioo (0 : ℝ) n, 0 < R γ := by
  have hnonneg : ∀ γ ∈ Set.Ioo (0 : ℝ) n, 0 ≤ R γ := fun γ hγ ↦ by
    have hhalf : γ / 2 ∈ Set.Ioo (0 : ℝ) n := ⟨half_pos hγ.1, by linarith [hγ.2]⟩
    have hsum : γ / 2 + γ / 2 ∈ Set.Ioo (0 : ℝ) n := by simpa [add_halves] using hγ
    have heq := hmul (γ / 2) hhalf (γ / 2) hhalf hsum
    rw [add_halves] at heq
    rw [heq]; exact mul_self_nonneg _
  intro γ hγ
  refine lt_of_le_of_ne (hnonneg γ hγ) (Ne.symm fun hzero ↦ ?_)
  obtain ⟨α₀, hα₀, hα₀_pos⟩ := hpos₀
  have hpow_zero : ∀ k : ℕ, R (γ / (2 : ℝ) ^ k) = 0 := fun k ↦ by
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      have hk1 : γ / (2 : ℝ) ^ (k + 1) ∈ Set.Ioo (0 : ℝ) n :=
        ⟨div_pos hγ.1 (by positivity), by
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
          exact (div_le_self hγ.1.le hpow1).trans_lt hγ.2⟩
      have hsum : γ / (2 : ℝ) ^ (k + 1) + γ / (2 : ℝ) ^ (k + 1) = γ / (2 : ℝ) ^ k := by
        rw [pow_succ]; ring
      have heq := hmul _ hk1 _ hk1 (by rw [hsum]; exact ⟨div_pos hγ.1 (by positivity), by
        have hpowk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact (div_le_self hγ.1.le hpowk).trans_lt hγ.2⟩)
      rw [hsum, ih] at heq
      exact sq_eq_zero_iff.mp (by simpa [sq] using heq.symm)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hα₀.1 hγ.1) (by norm_num : (1 / 2 : ℝ) < 1)
  have hu_lt : γ / (2 : ℝ) ^ k < α₀ := by
    have hk' : 1 / (2 : ℝ) ^ k < α₀ / γ := by simpa [one_div] using hk
    have hmul' := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hγ.1).mp hk'
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hu_mem : γ / (2 : ℝ) ^ k ∈ Set.Ioo (0 : ℝ) n :=
    ⟨div_pos hγ.1 (by positivity), hu_lt.trans hα₀.2⟩
  have hδ_mem : α₀ - γ / (2 : ℝ) ^ k ∈ Set.Ioo (0 : ℝ) n :=
    ⟨sub_pos.mpr hu_lt, by linarith [hu_mem.1, hα₀.2]⟩
  have hsum_α₀ : γ / (2 : ℝ) ^ k + (α₀ - γ / (2 : ℝ) ^ k) = α₀ := add_sub_cancel _ _
  have heq := hmul _ hu_mem _ hδ_mem (by rw [hsum_α₀]; exact hα₀)
  rw [hsum_α₀, hpow_zero k, zero_mul] at heq
  exact hα₀_pos.ne' heq

private theorem symbol_eq_exp_of_hypotheses {n : ℕ} {R : ℝ → ℝ}
    (hmul : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n → R (α + β) = R α * R β)
    (hpos₀ : ∃ α₀ ∈ Set.Ioo (0 : ℝ) n, 0 < R α₀)
    (hcont : ∃ α₁ ∈ Set.Ioo (0 : ℝ) n, ContinuousWithinAt R (Set.Ioo (0 : ℝ) n) α₁) :
    ∃ d : ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) n, R α = Real.exp (d * α) := by
  have hpos := symbol_pos_of_mul_and_pos hmul hpos₀
  obtain ⟨α₁, hα₁, hα₁_cont⟩ := hcont
  let L : ℝ → ℝ := fun α ↦ Real.log (R α)
  have hadd : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n → L (α + β) = L α + L β := fun α hα β hβ hαβ ↦ by
    dsimp [L]; rw [hmul α hα β hβ hαβ, Real.log_mul (hpos α hα).ne' (hpos β hβ).ne']
  have hL_cont : ContinuousWithinAt L (Set.Ioo (0 : ℝ) n) α₁ :=
    (Real.continuousAt_log (hpos α₁ hα₁).ne').continuousWithinAt.comp hα₁_cont (mapsTo_univ _ _)
  obtain ⟨d, hd⟩ := exists_eq_mul_of_cauchy_Ioo_nat hadd ⟨α₁, hα₁, hL_cont⟩
  refine ⟨d, fun α hα ↦ ?_⟩
  rw [← Real.exp_log (hpos α hα)]
  exact congrArg Real.exp (hd α hα)

private theorem characterization_conclude_from_symbol {n : ℕ} (hn : 1 ≤ n)
    {K K_hat : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, HasDistributionalAngularFourier (K α) (K_hat α))
    (h_sym : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      K_hat α x = 1 / ‖x‖ ^ α) :
    ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      (fun x ↦ ∫ y, K α (x - y) * f y) =ᵐ[volume] rieszPotential n α f := by
  intro α hα f
  have hK := (h_four α hα).2.2.2.2.2 f
  have hR := (rieszKernel_hasDistributionalAngularFourier hα.1 hα.2).2.2.2.2.2 f
  have hae : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      Integrable (fun z ↦ ((∫ y, K α (z - y) * f y : ℝ) : ℂ) * ψ z) volume ∧
      Integrable (fun z ↦ ((rieszPotential n α f z : ℝ) : ℂ) * ψ z) volume ∧
      ∫ z, ((∫ y, K α (z - y) * f y : ℝ) : ℂ) * ψ z =
        ∫ z, ((rieszPotential n α f z : ℝ) : ℂ) * ψ z := by
    intro ψ
    obtain ⟨φ, rfl⟩ := surjective_angularFourier_schwartz n ψ
    have hKφ := hK φ
    have hRφ := hR φ
    simp only [angularFourierCLM_apply] at hKφ hRφ ⊢
    refine ⟨hKφ.1, ?_, ?_⟩
    · simpa [rieszPotential_apply] using hRφ.1
    · simp_rw [rieszPotential_apply]
      rw [hKφ.2.2, hRφ.2.2]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclidean hn] with x hx
      rw [h_sym α hα x hx]
  exact ae_eq_of_forall_schwartz_mul_real_eq (fun ψ ↦ (hae ψ).1) (fun ψ ↦ (hae ψ).2.1)
    (fun ψ ↦ (hae ψ).2.2)

/-- **Theorem 6.1 (Characterization of the Riesz potential)**: any locally integrable kernel family
`(K α, K_hat α)` on `(0, n)` (`1 ≤ n`) satisfying distributional angular Fourier transform,
identity `K_hat α₀ x = 1 / ‖x‖ ^ α₀` at one order `α₀ ∈ (0, n)`, the restricted semigroup index
law with Fourier compatibility, and one-point continuity of `α ↦ K_hat α x`, coincides with the
Riesz symbol and Riesz potential on Schwartz space. -/
theorem rieszPotential_characterization {n : ℕ} (hn : 1 ≤ n)
    (K K_hat : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, HasDistributionalAngularFourier (K α) (K_hat α))
    (h_id : ∃ α₀ ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      K_hat α₀ x = 1 / ‖x‖ ^ α₀)
    (h_index : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n, α + β ∈ Set.Ioo (0 : ℝ) n →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        (fun x ↦ ∫ y, K (α + β) (x - y) * f y) =ᵐ[volume]
          fun x ↦ ∫ y, K α (x - y) * ∫ z, K β (y - z) * f z)
    (h_comp_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n →
        ∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (g_hat : EuclideanSpace ℝ (Fin n) → ℂ),
          HasAngularFourier (fun y ↦ ((∫ z, K β (y - z) * f z : ℝ) : ℂ)) g_hat →
          HasAngularFourier
            (fun x ↦ ((∫ y, K α (x - y) * ∫ z, K β (y - z) * f z : ℝ) : ℂ))
            (fun x ↦ (K_hat α x : ℂ) * g_hat x))
    (h_cont : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ α₀ ∈ Set.Ioo (0 : ℝ) n,
        ContinuousWithinAt (fun α ↦ K_hat α x) (Set.Ioo (0 : ℝ) n) α₀) :
    (∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      K_hat α x = 1 / ‖x‖ ^ α) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        (fun x ↦ ∫ y, K α (x - y) * f y) =ᵐ[volume] rieszPotential n α f := by
  obtain ⟨α₀, hα₀, hα₀_eq⟩ := h_id
  have hmul : ∀ x ≠ 0, ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n → K_hat (α + β) x = K_hat α x * K_hat β x :=
    fun x hx α hα β hβ hαβ ↦ symbol_mul_eq_of_hypotheses h_four h_index h_comp_four hα hβ hαβ x hx
  have hsym : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      K_hat α x = 1 / ‖x‖ ^ α := by
    intro α hα x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpos₀ : ∃ γ ∈ Set.Ioo (0 : ℝ) n, 0 < K_hat γ x :=
      ⟨α₀, hα₀, by rw [hα₀_eq x hx]; positivity⟩
    obtain ⟨d, hd⟩ := symbol_eq_exp_of_hypotheses (hmul x hx) hpos₀ (h_cont x hx)
    have hlog : Real.log (1 / ‖x‖) = -Real.log ‖x‖ := by
      rw [Real.log_div one_ne_zero hxpos.ne', Real.log_one, zero_sub]
    have hα₀_exp : Real.exp (d * α₀) = Real.exp (Real.log (1 / ‖x‖) * α₀) := by
      rw [← hd α₀ hα₀, hα₀_eq x hx, one_div, ← Real.rpow_neg hxpos.le,
        Real.rpow_def_of_pos hxpos, hlog]
      ring_nf
    have hd_eq : d = Real.log (1 / ‖x‖) :=
      mul_right_cancel₀ hα₀.1.ne' (Real.exp_injective hα₀_exp)
    rw [hd α hα, hd_eq, hlog, neg_mul, Real.exp_neg, ← Real.rpow_def_of_pos hxpos, one_div]
  exact ⟨hsym, characterization_conclude_from_symbol hn h_four hsym⟩

/-- Corollary of Theorem 6.1: under the same hypotheses, `K α =ᵐ[volume] rieszKernel n α` for
every `α ∈ (0, n)`. -/
theorem rieszKernel_ae_eq_of_rieszPotential_characterization {n : ℕ} (hn : 1 ≤ n)
    (K K_hat : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, HasDistributionalAngularFourier (K α) (K_hat α))
    (h_sym : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      K_hat α x = 1 / ‖x‖ ^ α) :
    ∀ α ∈ Set.Ioo (0 : ℝ) n, K α =ᵐ[volume] rieszKernel n α := by
  intro α hα
  have hK := (h_four α hα).2.2.2.2.1
  have hR := (rieszKernel_hasDistributionalAngularFourier hα.1 hα.2).2.2.2.2.1
  refine ae_eq_of_forall_schwartz_mul_real_eq
    (fun ψ ↦ by obtain ⟨φ, rfl⟩ := surjective_angularFourier_schwartz n ψ; exact (hK φ).1)
    (fun ψ ↦ by obtain ⟨φ, rfl⟩ := surjective_angularFourier_schwartz n ψ; exact (hR φ).1)
    fun ψ ↦ ?_
  obtain ⟨φ, rfl⟩ := surjective_angularFourier_schwartz n ψ
  simp only [angularFourierCLM_apply]
  rw [(hK φ).2.2, (hR φ).2.2]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_euclidean hn] with x hx
  rw [h_sym α hα x hx]

/-- Equivalence between continuity of `α ↦ K_hat α x` at one point and continuity of
`α ↦ (K_hat α x : ℂ) * angularFourier f x` at one point for every real Schwartz function `f`. -/
theorem continuousWithinAt_symbol_iff_continuousWithinAt_potential_fourier {n : ℕ}
    (K_hat : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ α₀ ∈ Set.Ioo (0 : ℝ) n,
        ContinuousWithinAt (fun α ↦ K_hat α x) (Set.Ioo (0 : ℝ) n) α₀) ↔
    (∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (x : EuclideanSpace ℝ (Fin n)), x ≠ 0 →
      ∃ α₀ ∈ Set.Ioo (0 : ℝ) n,
        ContinuousWithinAt (fun α ↦ (K_hat α x : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) x)
          (Set.Ioo (0 : ℝ) n) α₀) := by
  constructor
  · intro h f x hx
    obtain ⟨α₀, hα₀, hc⟩ := h x hx
    exact ⟨α₀, hα₀, (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hc).mul_const _⟩
  · intro h x hx
    obtain ⟨α₀, hα₀, hc⟩ := h (realGaussianSchwartz n) x hx
    have hnz := angularFourier_realGaussianSchwartz_ne_zero n x
    have hC : ContinuousWithinAt (fun α ↦ (K_hat α x : ℂ)) (Set.Ioo (0 : ℝ) n) α₀ := by
      have heq : (fun α ↦ (K_hat α x : ℂ)) = fun α ↦ ((K_hat α x : ℂ) *
          angularFourier (fun y ↦ (realGaussianSchwartz n y : ℂ)) x) /
          angularFourier (fun y ↦ (realGaussianSchwartz n y : ℂ)) x :=
        funext fun α ↦ (mul_div_cancel_right₀ _ hnz).symm
      rw [heq]; exact hc.div_const _
    exact ⟨α₀, hα₀, Complex.continuous_re.continuousAt.comp_continuousWithinAt hC⟩

/-- **Remark 6.2**: replacing the identity hypothesis at `α₀` in Theorem 6.1 by the left-hand
boundary limit `lim_{α → n^-} K_hat α x = 1 / ‖x‖ ^ n` for `x ≠ 0` yields the same result. -/
theorem rieszPotential_characterization_limit {n : ℕ} (hn : 1 ≤ n)
    (K K_hat : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, HasDistributionalAngularFourier (K α) (K_hat α))
    (h_lim : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      Tendsto (fun α ↦ K_hat α x) (𝓝[<] (n : ℝ)) (𝓝 (1 / ‖x‖ ^ n)))
    (h_index : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n, α + β ∈ Set.Ioo (0 : ℝ) n →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        (fun x ↦ ∫ y, K (α + β) (x - y) * f y) =ᵐ[volume]
          fun x ↦ ∫ y, K α (x - y) * ∫ z, K β (y - z) * f z)
    (h_comp_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n →
        ∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (g_hat : EuclideanSpace ℝ (Fin n) → ℂ),
          HasAngularFourier (fun y ↦ ((∫ z, K β (y - z) * f z : ℝ) : ℂ)) g_hat →
          HasAngularFourier
            (fun x ↦ ((∫ y, K α (x - y) * ∫ z, K β (y - z) * f z : ℝ) : ℂ))
            (fun x ↦ (K_hat α x : ℂ) * g_hat x))
    (h_cont : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ α₀ ∈ Set.Ioo (0 : ℝ) n,
        ContinuousWithinAt (fun α ↦ K_hat α x) (Set.Ioo (0 : ℝ) n) α₀) :
    (∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      K_hat α x = 1 / ‖x‖ ^ α) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        (fun x ↦ ∫ y, K α (x - y) * f y) =ᵐ[volume] rieszPotential n α f := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : ∀ x ≠ 0, ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n → K_hat (α + β) x = K_hat α x * K_hat β x :=
    fun x hx α hα β hβ hαβ ↦ symbol_mul_eq_of_hypotheses h_four h_index h_comp_four hα hβ hαβ x hx
  have hsym : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      K_hat α x = 1 / ‖x‖ ^ α := by
    intro α hα x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hev_pos : ∀ᶠ γ in 𝓝[<] (n : ℝ), 0 < K_hat γ x :=
      (h_lim x hx).eventually (lt_mem_nhds (by positivity : 0 < 1 / ‖x‖ ^ n))
    obtain ⟨α₀, hα₀_pos, hα₀⟩ := (hev_pos.and (Ioo_mem_nhdsLT hn_pos)).exists
    obtain ⟨d, hd⟩ := symbol_eq_exp_of_hypotheses (hmul x hx) ⟨α₀, hα₀, hα₀_pos⟩ (h_cont x hx)
    have hlim_exp : Tendsto (fun γ ↦ K_hat γ x) (𝓝[<] (n : ℝ)) (𝓝 (Real.exp (d * n))) := by
      have hc : Tendsto (fun γ : ℝ ↦ Real.exp (d * γ)) (𝓝[<] (n : ℝ)) (𝓝 (Real.exp (d * n))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt.tendsto
      refine hc.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hn_pos] with γ hγ
      exact (hd γ hγ).symm
    have hlog : Real.log (1 / ‖x‖) = -Real.log ‖x‖ := by
      rw [Real.log_div one_ne_zero hxpos.ne', Real.log_one, zero_sub]
    have heq_n : Real.exp (d * n) = Real.exp (Real.log (1 / ‖x‖) * n) := by
      rw [tendsto_nhds_unique hlim_exp (h_lim x hx), one_div, ← Real.rpow_natCast ‖x‖ n,
        ← Real.rpow_neg hxpos.le, Real.rpow_def_of_pos hxpos, hlog]
      ring_nf
    have hd_eq : d = Real.log (1 / ‖x‖) := mul_right_cancel₀ hn_pos.ne' (Real.exp_injective heq_n)
    rw [hd α hα, hd_eq, hlog, neg_mul, Real.exp_neg, ← Real.rpow_def_of_pos hxpos, one_div]
  exact ⟨hsym, characterization_conclude_from_symbol hn h_four hsym⟩

/-! ### 3. Remark 6.3 and Remark 3.3 (Restricted-Order Obstruction & Complex-Valued Functions) -/

/-- **Remark 6.3 (1D integer-order obstruction)**: for `n = 1`, no positive integer order lies
in `(0, 1)`. -/
theorem natCast_notMem_Ioo_one (m : ℕ) : (m : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by
  rintro ⟨hm0, hm1⟩
  have h1 : 0 < m := by exact_mod_cast hm0
  have h2 : m < 1 := by exact_mod_cast hm1
  omega

private noncomputable def planarRotationFun {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if i.1 = 0 then Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
    else if i.1 = 1 then Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
    else x i

private lemma planarRotationFun_norm {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖planarRotationFun hn θ x‖ = ‖x‖ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by cases congrArg Fin.val h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hsum : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, f i = f i₀ + f i₁ + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, f i := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) f
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩), add_assoc]
  rw [hsum, hsum]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ‖planarRotationFun hn θ x i‖ ^ 2 =
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ‖x i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h1' : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
    have h0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    simp [planarRotationFun, h0', h1']
  have h01 : ‖planarRotationFun hn θ x i₀‖ ^ 2 + ‖planarRotationFun hn θ x i₁‖ ^ 2 =
      ‖x i₀‖ ^ 2 + ‖x i₁‖ ^ 2 := by
    simp only [planarRotationFun, i₀, i₁, ite_true, one_ne_zero, ite_false,
      Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [mul_self_nonneg (x ⟨0, by omega⟩), mul_self_nonneg (x ⟨1, by omega⟩)]
  linarith

private lemma planarRotationFun_add {n : ℕ} (hn : 2 ≤ n) (θ₁ θ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    planarRotationFun hn (θ₁ + θ₂) x =
      planarRotationFun hn θ₁ (planarRotationFun hn θ₂ x) := by
  ext i
  dsimp only [planarRotationFun]
  by_cases h0 : i.1 = 0
  · simp [h0, Real.cos_add, Real.sin_add]; ring
  · by_cases h1 : i.1 = 1
    · simp [h1, Real.cos_add, Real.sin_add]; ring
    · simp [h0, h1]

private lemma planarRotationFun_zero {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : planarRotationFun hn 0 x = x := by
  ext i
  by_cases h0 : i.1 = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; simp [planarRotationFun, hi]
  · by_cases h1 : i.1 = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; simp [planarRotationFun, hi]
    · simp [planarRotationFun, h0, h1]

private noncomputable def planarRotationLIE {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := planarRotationFun hn θ
  invFun := planarRotationFun hn (-θ)
  map_add' x y := by ext i; dsimp only [planarRotationFun, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; dsimp only [planarRotationFun, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv x := by rw [← planarRotationFun_add, neg_add_cancel, planarRotationFun_zero]
  right_inv x := by rw [← planarRotationFun_add, add_neg_cancel, planarRotationFun_zero]
  norm_map' := planarRotationFun_norm hn θ

private lemma rieszPotential_comp_lie {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin n)) (α : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α (fun y ↦ g (L y)) x = rieszPotential n α g (L x) := by
  simp only [rieszPotential_apply]
  conv_rhs => rw [← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_def]
  rw [rieszKernel_apply, rieszKernel_apply, ← L.map_sub, L.norm_map]

private lemma rieszPotential_continuousOn_comp {n : ℕ} (hn : 1 ≤ n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {z : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hz_cont : ContinuousOn z (Set.Ioo (0 : ℝ) n)) (hz_norm : ∀ α, ‖z α‖ = C) :
    ContinuousOn (fun α : ℝ ↦ rieszPotential n α f (z α)) (Set.Ioo (0 : ℝ) n) := by
  have hC : 0 ≤ C := (hz_norm 0) ▸ norm_nonneg _
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro α₀
  have ha0 : 0 < α₀.1 := α₀.2.1
  have hb0 : α₀.1 < n := α₀.2.2
  let a : ℝ := α₀.1 / 2
  let b : ℝ := (α₀.1 + n) / 2
  have ha : 0 < a := half_pos ha0
  have hb : b < n := by dsimp [b]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hsub : ∀ α : Set.Ioo (0 : ℝ) n,
      rieszPotential n α.1 f (z α.1) = ∫ u, rieszKernel n α.1 u * f (z α.1 - u) := fun α ↦ by
    have hpres := Measure.measurePreserving_sub_left
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (z α.1)
    have hemb := (MeasurableEquiv.subLeft (z α.1) :
      EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
    rw [rieszPotential_apply, ← hpres.integral_comp hemb]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_def]; rw [sub_sub_cancel]
  change ContinuousAt (fun α : Set.Ioo (0 : ℝ) n ↦ rieszPotential n α.1 f (z α.1)) α₀
  simp_rw [hsub]
  have hrc_cont : ContinuousOn (fun α : ℝ ↦ (rieszConst n α)⁻¹) (Set.Icc a b) := by
    refine ContinuousOn.inv₀ (s := Set.Icc a b) ?_ fun α (hα : α ∈ Set.Icc a b) ↦
      rieszConst_ne_zero (ha.trans_le hα.1) (hα.2.trans_lt hb)
    rw [show rieszConst n = fun α ↦ (2 : ℝ) ^ α * Real.pi ^ ((n : ℝ) / 2) *
      Real.Gamma (α / 2) / Real.Gamma (((n : ℝ) - α) / 2) from funext (rieszConst_def n)]
    have hpow2 : ContinuousOn (fun α : ℝ ↦ (2 : ℝ) ^ α) (Set.Icc a b) :=
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero).continuousOn
    have hΓ1 : ContinuousOn (fun α : ℝ ↦ Real.Gamma (α / 2)) (Set.Icc a b) := fun α hα ↦
      (Real.differentiableAt_Gamma (fun m hm ↦ by
        change α / 2 = -↑m at hm
        linarith [ha.trans_le hα.1, Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
          (continuousAt_id.div_const 2) |>.continuousWithinAt
    have hΓ2 : ContinuousOn (fun α : ℝ ↦ Real.Gamma (((n : ℝ) - α) / 2)) (Set.Icc a b) :=
      fun α hα ↦ (Real.differentiableAt_Gamma (fun m hm ↦ by
        change ((n : ℝ) - α) / 2 = -↑m at hm
        linarith [hα.2.trans_lt hb, Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
          ((continuousAt_const.sub continuousAt_id).div_const 2) |>.continuousWithinAt
    exact ((hpow2.mul continuousOn_const).mul hΓ1).div hΓ2 fun α hα ↦
      (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr (hα.2.trans_lt hb)))).ne'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hrc_cont
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ a ⟨le_rfl, hab.le⟩)
  let R₀ : ℝ := max 1 (2 * C)
  have hR₀ : 1 ≤ R₀ := le_max_left 1 (2 * C)
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  let SN : ℝ := (2 : ℝ) ^ (n + 1) * SchwartzMap.seminorm ℝ (n + 1) 0 f
  have hS₀ : 0 ≤ S₀ := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) f
  have hSN : 0 ≤ SN :=
    mul_nonneg (by positivity) (apply_nonneg (SchwartzMap.seminorm ℝ (n + 1) 0) f)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
    M₀ * (if ‖u‖ ≤ R₀ then (if ‖u‖ < 1 then ‖u‖ ^ (a - (n : ℝ)) else 1) * S₀
      else SN * ‖u‖ ^ (-((n : ℝ) + 1)))
  have hbound_int : Integrable bound volume := by
    have hm : AEStronglyMeasurable bound volume := by
      refine Measurable.aestronglyMeasurable ?_
      unfold bound
      exact Measurable.const_mul (Measurable.ite (measurableSet_le measurable_norm measurable_const)
        ((Measurable.ite (measurableSet_lt measurable_norm measurable_const) (by fun_prop)
          measurable_const).mul_const _) (measurable_const.mul (by fun_prop))) _
    have h1 : IntegrableOn bound (Metric.closedBall 0 R₀) volume := by
      have hba : IntegrableOn (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ (a - (n : ℝ)))
          (Metric.ball 0 1) volume := by
        have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < a - (n : ℝ) := by
          rw [finrank_euclideanSpace_fin]; linarith
        exact TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs
      let g1 : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
        M₀ * (S₀ * (if ‖u‖ < 1 then ‖u‖ ^ (a - (n : ℝ)) else 1))
      have hg1_int : IntegrableOn g1 (Metric.closedBall 0 R₀) volume := by
        have h1_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
            (Metric.closedBall 0 R₀) volume :=
          integrableOn_const (hs := measure_closedBall_lt_top.ne)
        have hball_ind : IntegrableOn
            (Set.indicator (Metric.ball 0 1)
              (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ (a - (n : ℝ))))
            (Metric.closedBall 0 R₀) volume :=
          (IntegrableOn.integrable_indicator hba measurableSet_ball).integrableOn
        have h_ite : IntegrableOn
            (fun u : EuclideanSpace ℝ (Fin n) ↦ if ‖u‖ < 1 then ‖u‖ ^ (a - (n : ℝ)) else 1)
            (Metric.closedBall 0 R₀) volume := by
          have hc_ind : IntegrableOn
              (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ (fun _ ↦ (1 : ℝ)))
              (Metric.closedBall 0 R₀) volume :=
            h1_const.indicator measurableSet_ball.compl
          refine (hball_ind.add hc_ind).congr_fun
            (fun u _ ↦ ?_) measurableSet_closedBall
          by_cases hu : ‖u‖ < 1 <;> simp [Metric.mem_ball, dist_zero_right, hu]
        exact (h_ite.const_mul S₀).const_mul M₀
      refine hg1_int.mono' hm.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with u hu
      have huR : ‖u‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hnn : 0 ≤ bound u := by dsimp [bound]; split_ifs <;> positivity
      rw [Real.norm_of_nonneg hnn]
      dsimp [bound, g1]; simp only [huR, ↓reduceIte]; ring_nf; exact le_rfl
    have h2 : IntegrableOn bound (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ volume := by
      have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
      have htail : IntegrableOn (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u‖ ^ (-((n : ℝ) + 1)))
          (Metric.closedBall 0 R₀)ᶜ volume := by
        rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (lt_of_lt_of_le zero_lt_one hR₀),
          finrank_euclideanSpace_fin]
        linarith
      refine ((htail.const_mul SN).const_mul M₀).mono' hm.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with u hu
      have huR : ¬ ‖u‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hnn : 0 ≤ bound u := by dsimp [bound]; split_ifs; positivity
      rw [Real.norm_of_nonneg hnn]
      dsimp [bound]; simp only [huR, ↓reduceIte]; exact le_rfl
    rw [← integrableOn_univ,
      ← Set.union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)]
    exact h1.union h2
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · exact .of_forall fun α ↦ by
      have hpres := Measure.measurePreserving_sub_left
        (volume : Measure (EuclideanSpace ℝ (Fin n))) (z α.1)
      have hemb := (MeasurableEquiv.subLeft (z α.1) :
        EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
      have hint := rieszKernel_smul_schwartz_integrable α.2.1 α.2.2 f (z α.1)
      rw [← hpres.integrable_comp_emb hemb] at hint
      exact hint.1.congr (.of_forall fun u ↦ by dsimp [Function.comp_def]; rw [sub_sub_cancel])
  · have hnhds : {α : Set.Ioo (0 : ℝ) n | α.1 ∈ Set.Ioo a b} ∈ 𝓝 α₀ :=
      isOpen_Ioo.preimage continuous_subtype_val |>.mem_nhds ⟨by dsimp [a]; linarith,
        by dsimp [b]; linarith⟩
    filter_upwards [hnhds] with α hα
    filter_upwards with u
    have hα_mem : α.1 ∈ Set.Icc a b := ⟨hα.1.le, hα.2.le⟩
    have hM := (le_abs_self _).trans (hM₀ α.1 hα_mem)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rieszKernel_nonneg α.2.1 α.2.2 u),
      rieszKernel_apply, div_eq_mul_inv, mul_comm _ (rieszConst n α.1)⁻¹, mul_assoc]
    by_cases huR : ‖u‖ ≤ R₀
    · have hf_le : ‖f (z α.1 - u)‖ ≤ S₀ := f.norm_le_seminorm ℝ _
      have hrpow : ‖u‖ ^ (α.1 - (n : ℝ)) ≤ if ‖u‖ < 1 then ‖u‖ ^ (a - (n : ℝ)) else 1 := by
        split_ifs with hu1
        · by_cases hu0 : ‖u‖ = 0
          · have ha_n : a - (n : ℝ) ≠ 0 := by linarith
            have hα_n : α.1 - (n : ℝ) ≠ 0 := by linarith [hα.2]
            rw [hu0, Real.zero_rpow hα_n, Real.zero_rpow ha_n]
          · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0))
              hu1.le (by linarith [hα.1])
        · exact Real.rpow_le_one_of_one_le_of_nonpos (not_lt.mp hu1) (by linarith [α.2.2])
      rw [Real.norm_eq_abs] at hf_le
      simp only [bound, huR, ↓reduceIte]
      exact mul_le_mul hM (mul_le_mul hrpow hf_le (abs_nonneg _)
        (by split_ifs <;> positivity)) (by positivity) hM₀_nn
    · have huR' : R₀ < ‖u‖ := not_le.mp huR
      have hu1 : 1 ≤ ‖u‖ := (hR₀.trans huR'.le)
      have hpow : ‖u‖ ^ (α.1 - (n : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hu1 (by linarith [α.2.2])
      have hu_half : ‖u‖ / 2 ≤ ‖z α.1 - u‖ := by
        have htri := norm_sub_norm_le u (z α.1)
        rw [norm_sub_rev, hz_norm α.1] at htri
        have h2C : 2 * C < ‖u‖ := lt_of_le_of_lt (le_max_right 1 (2 * C)) huR'
        linarith
      have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu1
      have hdecay := SchwartzMap.le_seminorm ℝ (n + 1) 0 f (z α.1 - u)
      rw [norm_iteratedFDeriv_zero] at hdecay
      have hnorm_decay : ‖u‖ ^ (n + 1) * ‖f (z α.1 - u)‖ ≤ SN := by
        calc ‖u‖ ^ (n + 1) * ‖f (z α.1 - u)‖
            = (2 ^ (n + 1) * (‖u‖ / 2) ^ (n + 1)) * ‖f (z α.1 - u)‖ := by
              rw [← mul_pow, mul_div_cancel₀ _ two_ne_zero]
          _ = (2 : ℝ) ^ (n + 1) * ((‖u‖ / 2) ^ (n + 1) * ‖f (z α.1 - u)‖) := by ring
          _ ≤ (2 : ℝ) ^ (n + 1) * (‖z α.1 - u‖ ^ (n + 1) * ‖f (z α.1 - u)‖) := by gcongr
          _ ≤ (2 : ℝ) ^ (n + 1) * SchwartzMap.seminorm ℝ (n + 1) 0 f := by gcongr
      have hf_tail : |f (z α.1 - u)| ≤ SN * ‖u‖ ^ (-((n : ℝ) + 1)) := by
        rw [← Real.norm_eq_abs]
        calc ‖f (z α.1 - u)‖ ≤ SN / ‖u‖ ^ (n + 1) :=
              (le_div_iff₀' (pow_pos hu_pos (n + 1))).mpr hnorm_decay
          _ = SN * ‖u‖ ^ (-((n : ℝ) + 1)) := by
              rw [div_eq_mul_inv, Real.rpow_neg hu_pos.le, ← Real.rpow_natCast ‖u‖ (n + 1)]
              push_cast; rfl
      simp only [bound, huR, ↓reduceIte]
      refine mul_le_mul hM ?_ (by positivity) hM₀_nn
      calc ‖u‖ ^ (α.1 - (n : ℝ)) * |f (z α.1 - u)| ≤ 1 * (SN * ‖u‖ ^ (-((n : ℝ) + 1))) :=
            mul_le_mul hpow hf_tail (abs_nonneg _) zero_le_one
        _ = SN * ‖u‖ ^ (-((n : ℝ) + 1)) := one_mul _
  · filter_upwards [ae_ne_zero_euclidean hn] with u hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hc_ker : ContinuousAt (fun α : ℝ ↦ rieszKernel n α u) α₀.1 := by
      simp_rw [rieszKernel_apply]
      refine (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const)
        (Or.inl hu_pos.ne')).div ?_ (rieszConst_ne_zero ha0 hb0)
      rw [show rieszConst n = fun α ↦ (2 : ℝ) ^ α * Real.pi ^ ((n : ℝ) / 2) *
        Real.Gamma (α / 2) / Real.Gamma (((n : ℝ) - α) / 2) from funext (rieszConst_def n)]
      have hΓ1 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (α / 2)) α₀.1 :=
        (Real.differentiableAt_Gamma (fun m ↦ by
          linarith [ha0, Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
            (continuousAt_id.div_const 2)
      have hΓ2 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (((n : ℝ) - α) / 2)) α₀.1 :=
        (Real.differentiableAt_Gamma (fun m ↦ by
          linarith [hb0, Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
            ((continuousAt_const.sub continuousAt_id).div_const 2)
      refine (((continuousAt_const.rpow continuousAt_id (Or.inl two_ne_zero)).mul
        continuousAt_const).mul hΓ1).div hΓ2
          (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hb0))).ne'
    have hz_at : ContinuousAt (fun α : Set.Ioo (0 : ℝ) n ↦ z α.1) α₀ :=
      (continuousOn_iff_continuous_domRestrict.mp hz_cont).continuousAt
    exact (hc_ker.comp continuous_subtype_val.continuousAt).mul
      (f.continuous.continuousAt.comp (hz_at.sub continuousAt_const))

/-- **Remark 6.3 (Non-convolution counterexample in dimension `n ≥ 2`)**: rotating the evaluation
point by `2π α / α₀` yields a non-convolution family `J α` on `(0, n)` satisfying `J α₀ = I^{α₀}`,
the restricted index law `J (α + β) = J α ∘ J β`, and continuity in `α`, yet `J (α₀ / 2) ≠
I^{α₀ / 2}` and `J (α₀ / 2)` does not commute with translations. -/
theorem exists_nonconvolution_riesz_semigroup {n : ℕ} (hn : 2 ≤ n) {α₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) n) :
    ∃ J : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), J α₀ f = rieszPotential n α₀ f) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n, α + β ∈ Set.Ioo (0 : ℝ) n →
        ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), J (α + β) f = J α (J β f)) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
        ContinuousOn (fun α ↦ J α f x) (Set.Ioo (0 : ℝ) n)) ∧
      (∃ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), J (α₀ / 2) f ≠ rieszPotential n (α₀ / 2) f) ∧
      (∃ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (v : EuclideanSpace ℝ (Fin n)),
        J (α₀ / 2) (f.compSubConstCLM ℝ v) ≠ fun x ↦ J (α₀ / 2) f (x - v)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let R := planarRotationLIE hn
  let J : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ) :=
    fun α g x ↦ rieszPotential n α g (R (2 * Real.pi * α / α₀) x)
  have hγ : α₀ / 2 ∈ Set.Ioo (0 : ℝ) n := ⟨half_pos hα₀.1, by linarith [hα₀.2]⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
  let f₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := (realGaussianSchwartz n).compSubConstCLM ℝ e₀
  have hRpi : ∀ x : EuclideanSpace ℝ (Fin n), R (2 * Real.pi * (α₀ / 2) / α₀) x = R Real.pi x := by
    intro x; congr 1; field_simp [hα₀.1.ne']
  have hRpi_e₀ : R Real.pi e₀ = -e₀ := by
    ext i
    dsimp only [R, planarRotationLIE, e₀, PiLp.neg_apply]
    unfold planarRotationFun
    have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by cases congrArg Fin.val h
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp [hne]
    · by_cases h1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; simp [hne]
      · have hne' : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
        simp [h0, h1, hne']
  have hRpi_zero : R Real.pi 0 = 0 := map_zero _
  have hasym : rieszPotential n (α₀ / 2) f₀ (-e₀) < rieszPotential n (α₀ / 2) f₀ e₀ := by
    let γ := α₀ / 2
    have hγpos : 0 < γ := hγ.1
    have hγn : γ < n := hγ.2
    have hint1 := rieszKernel_smul_schwartz_integrable hγpos hγn f₀ e₀
    have hint2 := rieszKernel_smul_schwartz_integrable hγpos hγn f₀ (-e₀)
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      rieszKernel n γ (e₀ - y) * f₀ y - rieszKernel n γ (-e₀ - y) * f₀ y
    have hg_int : Integrable g volume := hint1.sub hint2
    have hneg_int : Integrable (fun y ↦ g y + g (-y)) volume := hg_int.add hg_int.comp_neg
    have h2 : ∫ y, (g y + g (-y)) =
        2 * (rieszPotential n γ f₀ e₀ - rieszPotential n γ f₀ (-e₀)) := by
      rw [integral_add hg_int hg_int.comp_neg, integral_neg_eq_self]
      have hg_eq : ∫ y, g y = rieszPotential n γ f₀ e₀ - rieszPotential n γ f₀ (-e₀) := by
        simp only [g, rieszPotential_apply, integral_sub hint1 hint2]
      rw [hg_eq]; ring
    have hformula : ∀ y, g y + g (-y) =
        (rieszKernel n γ (e₀ - y) - rieszKernel n γ (-e₀ - y)) *
          (Real.exp (-Real.pi * ‖y - e₀‖ ^ 2) - Real.exp (-Real.pi * ‖y + e₀‖ ^ 2)) := fun y ↦ by
      have hk1 : rieszKernel n γ (-e₀ - (-y)) = rieszKernel n γ (e₀ - y) := by
        rw [show -e₀ - -y = -(e₀ - y) by abel, rieszKernel_neg]
      have hk2 : rieszKernel n γ (e₀ - (-y)) = rieszKernel n γ (-e₀ - y) := by
        rw [show e₀ - -y = -(-e₀ - y) by abel, rieszKernel_neg]
      have hf1 : f₀ y = Real.exp (-Real.pi * ‖y - e₀‖ ^ 2) := by
        simp [f₀, SchwartzMap.compSubConstCLM_apply]
      have hf2 : f₀ (-y) = Real.exp (-Real.pi * ‖y + e₀‖ ^ 2) := by
        simp only [f₀, SchwartzMap.compSubConstCLM_apply, realGaussianSchwartz_apply]
        rw [show -y - e₀ = -(y + e₀) by abel, norm_neg]
      dsimp only [g]
      rw [hk1, hk2, hf1, hf2]; ring
    have hsq_diff : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖y + e₀‖ ^ 2 - ‖y - e₀‖ ^ 2 = 4 * y ⟨0, by omega⟩ := fun y ↦ by
      rw [norm_add_sq_real, norm_sub_sq_real]
      have hin : ⟪y, e₀⟫ = y ⟨0, by omega⟩ := by
        rw [PiLp.inner_apply]; simp [e₀, Pi.single_apply]
      linarith
    have hnn_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, 0 ≤ g y + g (-y) := by
      have hae1 := Measure.ae_ne volume e₀
      have hae2 := Measure.ae_ne volume (-e₀)
      filter_upwards [hae1, hae2] with y hy1 hy2
      rw [hformula]
      have hne1 : 0 < ‖e₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy1.symm)
      have hne2 : 0 < ‖-e₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy2.symm)
      have hnorm1 : ‖e₀ - y‖ = ‖y - e₀‖ := norm_sub_rev _ _
      have hnorm2 : ‖-e₀ - y‖ = ‖y + e₀‖ := by rw [show -e₀ - y = -(y + e₀) by abel, norm_neg]
      have hsq := hsq_diff y
      rcases le_total 0 (y ⟨0, by omega⟩) with hy0 | hy0
      · have hle_sq : ‖y - e₀‖ ^ 2 ≤ ‖y + e₀‖ ^ 2 := by linarith
        have hle_n : ‖e₀ - y‖ ≤ ‖-e₀ - y‖ := by
          rw [hnorm1, hnorm2]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq
        have hK : rieszKernel n γ (-e₀ - y) ≤ rieszKernel n γ (e₀ - y) := by
          simp only [rieszKernel_apply, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (rieszConst_pos hγpos hγn).le)
          exact Real.rpow_le_rpow_of_nonpos hne1 hle_n (by linarith)
        have hE : Real.exp (-Real.pi * ‖y + e₀‖ ^ 2) ≤ Real.exp (-Real.pi * ‖y - e₀‖ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        exact mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hE)
      · have hle_sq : ‖y + e₀‖ ^ 2 ≤ ‖y - e₀‖ ^ 2 := by linarith
        have hle_n : ‖-e₀ - y‖ ≤ ‖e₀ - y‖ := by
          rw [hnorm1, hnorm2]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq
        have hK : rieszKernel n γ (e₀ - y) ≤ rieszKernel n γ (-e₀ - y) := by
          simp only [rieszKernel_apply, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (rieszConst_pos hγpos hγn).le)
          exact Real.rpow_le_rpow_of_nonpos hne2 hle_n (by linarith)
        have hE : Real.exp (-Real.pi * ‖y - e₀‖ ^ 2) ≤ Real.exp (-Real.pi * ‖y + e₀‖ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hK) (sub_nonpos.mpr hE)
    have hpos_int : 0 < ∫ y, (g y + g (-y)) := by
      rw [integral_pos_iff_support_of_nonneg_ae hnn_ae hneg_int]
      let U : Set (EuclideanSpace ℝ (Fin n)) :=
        {y | 0 < y (⟨0, by omega⟩ : Fin n)} \ {e₀}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (⟨0, by omega⟩ : Fin n))).sdiff
          isClosed_singleton
      have hU_ne : U.Nonempty := by
        refine ⟨(2 : ℝ) • e₀, ?_, ?_⟩
        · simp [e₀]
        · intro h
          have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩) h
          simp [e₀] at h0
      have hU_sub : U ⊆ Function.support (fun y ↦ g y + g (-y)) := by
        intro y ⟨hy0, hye⟩
        have hne1 : 0 < ‖e₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hye h.symm)
        have hlt_sq : ‖y - e₀‖ ^ 2 < ‖y + e₀‖ ^ 2 := by
          linarith [hsq_diff y, show 0 < y ⟨0, by omega⟩ from hy0]
        have hlt_n : ‖e₀ - y‖ < ‖-e₀ - y‖ := by
          rw [norm_sub_rev, show -e₀ - y = -(y + e₀) by abel, norm_neg]
          exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq
        have hK : rieszKernel n γ (-e₀ - y) < rieszKernel n γ (e₀ - y) := by
          simp only [rieszKernel_apply, div_eq_mul_inv]
          refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr (rieszConst_pos hγpos hγn))
          exact Real.rpow_lt_rpow_of_neg hne1 hlt_n (by linarith)
        have hE : Real.exp (-Real.pi * ‖y + e₀‖ ^ 2) < Real.exp (-Real.pi * ‖y - e₀‖ ^ 2) :=
          Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
        rw [Function.mem_support, hformula]
        exact (mul_pos (sub_pos.mpr hK) (sub_pos.mpr hE)).ne'
      exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)
    linarith
  refine ⟨J, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; ext x; dsimp [J]
    rw [mul_div_cancel_right₀ _ hα₀.1.ne']
    refine congrArg (rieszPotential n α₀ f) ?_; ext i
    dsimp only [R, planarRotationLIE]
    unfold planarRotationFun
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp
    · by_cases h1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; simp
      · simp [h0, h1]
  · intro α hα β hβ hαβ f; ext x; dsimp [J]
    change rieszPotential n (α + β) f (R (2 * Real.pi * (α + β) / α₀) x) =
      rieszPotential n α (fun y ↦ rieszPotential n β f (R (2 * Real.pi * β / α₀) y))
        (R (2 * Real.pi * α / α₀) x)
    rw [rieszPotential_comp_lie (R (2 * Real.pi * β / α₀)) α (rieszPotential n β f)]
    have hrot : R (2 * Real.pi * β / α₀) (R (2 * Real.pi * α / α₀) x) =
        R (2 * Real.pi * (α + β) / α₀) x := by
      dsimp [R, planarRotationLIE]; rw [← planarRotationFun_add]; congr 1; ring
    rw [hrot]
    simp_rw [rieszPotential_apply]
    exact ((rieszPotential_comp_rieszPotential hα.1 hβ.1 hαβ.2 f _).2).symm
  · intro f x
    have hn1 : 1 ≤ n := by omega
    have hz_cont : Continuous (fun α : ℝ ↦ R (2 * Real.pi * α / α₀) x) := by
      refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      dsimp only [R, planarRotationLIE, planarRotationFun]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceIte]; fun_prop
      · by_cases h1 : i.1 = 1
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte]; fun_prop
        · simp only [h0, h1, ↓reduceIte]; fun_prop
    exact rieszPotential_continuousOn_comp hn1 f hz_cont.continuousOn
      fun α ↦ (R (2 * Real.pi * α / α₀)).norm_map x
  · refine ⟨f₀, fun heq ↦ ?_⟩
    have hpt := congrFun heq e₀
    dsimp [J] at hpt
    rw [hRpi, hRpi_e₀] at hpt
    change rieszPotential n (α₀ / 2) f₀ (-e₀) = rieszPotential n (α₀ / 2) f₀ e₀ at hpt
    linarith
  · refine ⟨realGaussianSchwartz n, e₀, fun heq ↦ ?_⟩
    have hpt := congrFun heq e₀
    dsimp [J] at hpt
    simp_rw [hRpi] at hpt
    rw [hRpi_e₀, sub_self, hRpi_zero] at hpt
    have hshift : rieszPotential n (α₀ / 2) (realGaussianSchwartz n) 0 =
        rieszPotential n (α₀ / 2) f₀ e₀ := by
      simp only [rieszPotential_apply]
      have hpres := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) e₀
      have hemb := (MeasurableEquiv.subRight e₀ :
        EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
      rw [← hpres.integral_comp hemb]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_def, f₀]
      rw [zero_sub, show -(y - e₀) = e₀ - y by abel, SchwartzMap.compSubConstCLM_apply]
    change rieszPotential n (α₀ / 2) f₀ (-e₀) =
      rieszPotential n (α₀ / 2) (realGaussianSchwartz n) 0 at hpt
    rw [hshift] at hpt
    linarith

/-! ### Complex-Valued Schwartz Functions (Remark 3.3) -/

/-- Real part of a complex-valued Schwartz function as a real Schwartz function. -/
noncomputable def reSchwartz {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  f.postcompCLM Complex.reCLM

/-- Imaginary part of a complex-valued Schwartz function as a real Schwartz function. -/
noncomputable def imSchwartz {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  f.postcompCLM Complex.imCLM

/-- Complexification of a real-valued Schwartz function. -/
noncomputable def ofRealSchwartz {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  f.postcompCLM Complex.ofRealCLM

@[simp] theorem reSchwartz_apply {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : reSchwartz f x = (f x).re := rfl

@[simp] theorem imSchwartz_apply {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : imSchwartz f x = (f x).im := rfl

@[simp] theorem ofRealSchwartz_apply {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : ofRealSchwartz f x = (f x : ℂ) := rfl

/-- Splitting a real-kernel convolution of a complex Schwartz function into real and imaginary
parts. -/
theorem integral_ofReal_kernel_mul_schwartz {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_re : ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ K (x - y) * g y) volume)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, (K (x - y) : ℂ) * f y =
      ((∫ y, K (x - y) * reSchwartz f y : ℝ) : ℂ) +
        ((∫ y, K (x - y) * imSchwartz f y : ℝ) : ℂ) * Complex.I := by
  have h1 : Integrable (fun y ↦ ((K (x - y) * reSchwartz f y : ℝ) : ℂ)) volume :=
    (hK_re (reSchwartz f) x).ofReal
  have h2 : Integrable (fun y ↦ ((K (x - y) * imSchwartz f y : ℝ) : ℂ) * Complex.I) volume :=
    (hK_re (imSchwartz f) x).ofReal.mul_const Complex.I
  have heq : (fun y ↦ (K (x - y) : ℂ) * f y) = fun y ↦
      ((K (x - y) * reSchwartz f y : ℝ) : ℂ) +
        ((K (x - y) * imSchwartz f y : ℝ) : ℂ) * Complex.I := by
    ext y; simp only [reSchwartz_apply, imSchwartz_apply]
    conv_lhs => rw [← Complex.re_add_im (f y)]
    push_cast; ring
  rw [heq, integral_add h1 h2, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]

/-- Splitting the complex Riesz potential into real and imaginary parts. -/
theorem rieszPotentialComplex_eq_re_add_im {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialComplex n α f x =
      (rieszPotential n α (reSchwartz f) x : ℂ) +
        (rieszPotential n α (imSchwartz f) x : ℂ) * Complex.I :=
  integral_ofReal_kernel_mul_schwartz (rieszKernel_smul_schwartz_integrable hα hαn) f x

/-- **Remark 3.3 (Complex extension of Theorem 6.1)**: under the hypotheses of Theorem 6.1,
`J^α f` agrees almost everywhere with `rieszPotentialComplex n α f` for every complex-valued
Schwartz function `f` and every `α ∈ (0, n)`. -/
theorem rieszPotential_characterization_complex {n : ℕ} (hn : 1 ≤ n)
    (K K_hat : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, HasDistributionalAngularFourier (K α) (K_hat α))
    (h_id : ∃ α₀ ∈ Set.Ioo (0 : ℝ) n, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      K_hat α₀ x = 1 / ‖x‖ ^ α₀)
    (h_index : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n, α + β ∈ Set.Ioo (0 : ℝ) n →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        (fun x ↦ ∫ y, K (α + β) (x - y) * f y) =ᵐ[volume]
          fun x ↦ ∫ y, K α (x - y) * ∫ z, K β (y - z) * f z)
    (h_comp_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n →
        ∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (g_hat : EuclideanSpace ℝ (Fin n) → ℂ),
          HasAngularFourier (fun y ↦ ((∫ z, K β (y - z) * f z : ℝ) : ℂ)) g_hat →
          HasAngularFourier
            (fun x ↦ ((∫ y, K α (x - y) * ∫ z, K β (y - z) * f z : ℝ) : ℂ))
            (fun x ↦ (K_hat α x : ℂ) * g_hat x))
    (h_cont : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ α₀ ∈ Set.Ioo (0 : ℝ) n,
        ContinuousWithinAt (fun α ↦ K_hat α x) (Set.Ioo (0 : ℝ) n) α₀) :
    ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (fun x ↦ ∫ y, (K α (x - y) : ℂ) * f y) =ᵐ[volume] rieszPotentialComplex n α f := by
  have hreal := (rieszPotential_characterization hn K K_hat h_four h_id h_index h_comp_four
    h_cont).2
  intro α hα f
  filter_upwards [hreal α hα (reSchwartz f), hreal α hα (imSchwartz f)] with x hre him
  rw [integral_ofReal_kernel_mul_schwartz (h_four α hα).2.2.2.1 f x, hre, him,
    rieszPotentialComplex_eq_re_add_im hα.1 hα.2 f x]

/-- **Remark 3.3 (Complex extension of Remark 6.2)**: under the boundary-limit hypotheses of
Remark 6.2, `J^α f` agrees almost everywhere with `rieszPotentialComplex n α f` for every
complex-valued Schwartz function `f` and every `α ∈ (0, n)`. -/
theorem rieszPotential_characterization_limit_complex {n : ℕ} (hn : 1 ≤ n)
    (K K_hat : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, HasDistributionalAngularFourier (K α) (K_hat α))
    (h_lim : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      Tendsto (fun α ↦ K_hat α x) (𝓝[<] (n : ℝ)) (𝓝 (1 / ‖x‖ ^ n)))
    (h_index : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n, α + β ∈ Set.Ioo (0 : ℝ) n →
      ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        (fun x ↦ ∫ y, K (α + β) (x - y) * f y) =ᵐ[volume]
          fun x ↦ ∫ y, K α (x - y) * ∫ z, K β (y - z) * f z)
    (h_comp_four : ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ β ∈ Set.Ioo (0 : ℝ) n,
      α + β ∈ Set.Ioo (0 : ℝ) n →
        ∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (g_hat : EuclideanSpace ℝ (Fin n) → ℂ),
          HasAngularFourier (fun y ↦ ((∫ z, K β (y - z) * f z : ℝ) : ℂ)) g_hat →
          HasAngularFourier
            (fun x ↦ ((∫ y, K α (x - y) * ∫ z, K β (y - z) * f z : ℝ) : ℂ))
            (fun x ↦ (K_hat α x : ℂ) * g_hat x))
    (h_cont : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ α₀ ∈ Set.Ioo (0 : ℝ) n,
        ContinuousWithinAt (fun α ↦ K_hat α x) (Set.Ioo (0 : ℝ) n) α₀) :
    ∀ α ∈ Set.Ioo (0 : ℝ) n, ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (fun x ↦ ∫ y, (K α (x - y) : ℂ) * f y) =ᵐ[volume] rieszPotentialComplex n α f := by
  have hreal := (rieszPotential_characterization_limit hn K K_hat h_four h_lim h_index
    h_comp_four h_cont).2
  intro α hα f
  filter_upwards [hreal α hα (reSchwartz f), hreal α hα (imSchwartz f)] with x hre him
  rw [integral_ofReal_kernel_mul_schwartz (h_four α hα).2.2.2.1 f x, hre, him,
    rieszPotentialComplex_eq_re_add_im hα.1 hα.2 f x]

/-- **Remark 3.3 (Real-preserving `ℂ`-linear operators)**: if a `ℂ`-linear operator
`J : 𝓢(V, ℂ) → (V → ℂ)` maps real-valued Schwartz functions to real-valued functions, then
`J f` splits into `J (ofRealSchwartz (reSchwartz f))` and `J (ofRealSchwartz (imSchwartz f))`. -/
theorem complexLinear_realPreserving_decomp {n : ℕ}
    (J : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] (EuclideanSpace ℝ (Fin n) → ℂ))
    (hreal : ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x, (J (ofRealSchwartz g) x).im = 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    (J f x).re = (J (ofRealSchwartz (reSchwartz f)) x).re ∧
      (J f x).im = (J (ofRealSchwartz (imSchwartz f)) x).re ∧
      J f x = J (ofRealSchwartz (reSchwartz f)) x +
        Complex.I * J (ofRealSchwartz (imSchwartz f)) x := by
  have hdecomp : f = ofRealSchwartz (reSchwartz f) + Complex.I • ofRealSchwartz (imSchwartz f) := by
    ext y
    simp only [add_apply, smul_apply, ofRealSchwartz_apply, reSchwartz_apply, imSchwartz_apply,
      smul_eq_mul]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hJ : J f x = J (ofRealSchwartz (reSchwartz f)) x +
      Complex.I * J (ofRealSchwartz (imSchwartz f)) x := by
    conv_lhs => rw [hdecomp, map_add, map_smul]
    simp [smul_eq_mul]
  refine ⟨?_, ?_, hJ⟩
  · rw [hJ, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      hreal (imSchwartz f) x, sub_zero, add_zero]
  · rw [hJ, Complex.add_im, hreal (reSchwartz f) x, zero_add, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add]

end Papers.arxiv_2604_00714
