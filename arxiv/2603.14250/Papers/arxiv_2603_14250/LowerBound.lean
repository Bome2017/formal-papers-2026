module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250 (v2), https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14250.Constants

/-!
# Berezin–Li–Yau Lower Bounds for Eigenvalue Sums of $(-\Delta)^{s+\ln}$

This module formalizes Lemma 2.4, Theorem 2.5, Remark 2.6, and Corollary 2.7 of
`arXiv:2603.14250v2`:

1. **Lemma 2.4** (`lemma_2_4_global`, `lemma_2_4_lower`, `lemma_2_4_asymptotic`): global and
   quantitative Berezin–Li–Yau lower bounds for $\int_E |\xi|^{2s}\ln(|\xi|^2) f(\xi)\,d\xi$
   over measurable densities $0 \le f \le M_1$, including the large-$A$ asymptotic bound
   $M_2 \ge \frac{2}{n+2s}(M_1\omega_n)^{-2s/n} A^{1+2s/n}\ln A - C A^{1+2s/n}$.
2. **Theorem 2.5** (`theorem_2_5_global`, `theorem_2_5`): unconditional lower bound
   $\sum_{j=0}^{k-1} \lambda_j \ge -(2\pi)^{-n} \frac{2n\omega_n}{(n+2s)^2}|\Omega|$ for all
   $k \ge 1$, and sharp quantitative Berezin–Li–Yau lower bound for all
   $k \ge (2\pi)^{-n}\omega_n|\Omega|$.
3. **Remark 2.6** (`remark_2_6_decomp`, `remark_2_6_asymptotic`): separation of the principal
   Weyl term $\frac{2}{n+2s}(2\pi)^{2s}(\omega_n|\Omega|)^{-2s/n} k^{1+2s/n}\ln k$ and the
   $O(k^{1+2s/n})$ lower-order correction.
4. **Corollary 2.7** (`corollary_2_7_i`, `corollary_2_7_ii`): strict positivity of
   $\sum_{j=0}^{k-1}\lambda_j$ and $\lambda_{k-1}$ when
   $k > \frac{\omega_n|\Omega|}{(2\pi)^n}\exp\bigl(\frac{n}{n+2s}\bigr)$, and strict positivity of
   the principal eigenvalue $\lambda_0$ when
   $|\Omega| < \frac{(2\pi)^n}{\omega_n}\exp\bigl(-\frac{n}{n+2s}\bigr)$.

## Main declarations

- `Papers.arxiv_2603_14250.lemma_2_4_global`, `Papers.arxiv_2603_14250.lemma_2_4_lower`,
  `Papers.arxiv_2603_14250.lemma_2_4_asymptotic`: Lemma 2.4.
- `Papers.arxiv_2603_14250.theorem_2_5_global`, `Papers.arxiv_2603_14250.theorem_2_5`:
  Theorem 2.5.
- `Papers.arxiv_2603_14250.remark_2_6_decomp`, `Papers.arxiv_2603_14250.remark_2_6_asymptotic`:
  Remark 2.6.
- `Papers.arxiv_2603_14250.corollary_2_7_i`, `Papers.arxiv_2603_14250.corollary_2_7_ii`:
  Corollary 2.7.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`):
- `\label{Lemma 2.4}` (`lines 367–552`): `lemma_2_4_global`, `lemma_2_4_lower`,
  `lemma_2_4_asymptotic`.
- `\label{Theorem 2.5}` (`lines 554–683`): `theorem_2_5_global`, `theorem_2_5`.
- `\label{ Remark 2.6}` (`lines 685–712`): `remark_2_6_decomp`, `remark_2_6_asymptotic`.
- `\label{Corollary 2.7}` (`lines 714–811`): `corollary_2_7_i`, `corollary_2_7_ii`.
-/

public section
noncomputable section

open Asymptotics Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped Asymptotics ENNReal FourierTransform Real Topology

namespace Papers.arxiv_2603_14250

section Lemma24

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lemma 2.4(i): global lower bound
`∫ z, fracLogSymbol s z * f z ≥ -(2 * n * ω_n / (n + 2s)^2) * M₁` for any measurable density
`0 ≤ f ≤ M₁`. -/
theorem lemma_2_4_global (hd : 1 ≤ Module.finrank ℝ E) {s M₁ : ℝ} (hs : 0 < s)
    {f : E → ℝ} (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ M₁)
    (hf_sym_int : Integrable (fun z ↦ fracLogSymbol s z * f z) volume) :
    -(2 * (Module.finrank ℝ E : ℝ) * unitBallVolume E /
        ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) * M₁ ≤
      ∫ z, fracLogSymbol s z * f z :=
  berezin_li_yau_fracLog_lower_global hd hs hf_range hf_sym_int

/-- Lemma 2.4(ii): quantitative Berezin–Li–Yau lower bound when `A = ∫ z, f z ≥ M₁ * ω_n`. -/
theorem lemma_2_4_lower (hd : 1 ≤ Module.finrank ℝ E) {s M₁ : ℝ} (hs : 0 < s) (hM₁ : 0 < M₁)
    {f : E → ℝ} (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ M₁)
    (hf_int : Integrable f volume)
    (hf_sym_int : Integrable (fun z ↦ fracLogSymbol s z * f z) volume)
    (hA_ge : M₁ * unitBallVolume E ≤ ∫ z, f z) :
    (2 / ((Module.finrank ℝ E : ℝ) + 2 * s)) *
        (M₁ * unitBallVolume E) ^ (-2 * s / (Module.finrank ℝ E : ℝ)) *
        (∫ z, f z) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
        (Real.log ((∫ z, f z) / (M₁ * unitBallVolume E)) -
          (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) ≤
      ∫ z, fracLogSymbol s z * f z :=
  berezin_li_yau_fracLog_lower hd hs hM₁ hf_range hf_int hf_sym_int hA_ge

/-- Lemma 2.4(iii): separating the `A^(1 + 2s/n) ln A` principal term gives an explicit
`O(A^(1 + 2s/n))` remainder bound for all `A ≥ M₁ * ω_n`. -/
theorem lemma_2_4_asymptotic (hd : 1 ≤ Module.finrank ℝ E) {s M₁ : ℝ} (hs : 0 < s) (hM₁ : 0 < M₁) :
    ∃ C > 0, ∀ {f : E → ℝ},
      (∀ z, 0 ≤ f z ∧ f z ≤ M₁) →
      Integrable f volume →
      Integrable (fun z ↦ fracLogSymbol s z * f z) volume →
      M₁ * unitBallVolume E ≤ ∫ z, f z →
      (2 / ((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (M₁ * unitBallVolume E) ^ (-2 * s / (Module.finrank ℝ E : ℝ)) *
          (∫ z, f z) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) * Real.log (∫ z, f z) -
        C * (∫ z, f z) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) ≤
        ∫ z, fracLogSymbol s z * f z := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  have hMω_pos : 0 < M₁ * unitBallVolume E := mul_pos hM₁ hω_pos
  let pre : ℝ := (2 / (d + 2 * s)) * (M₁ * unitBallVolume E) ^ (-2 * s / d)
  have hpre_pos : 0 < pre := by dsimp [pre]; positivity
  let C : ℝ := pre * (|Real.log (M₁ * unitBallVolume E)| + d / (d + 2 * s)) + 1
  refine ⟨C, by positivity, fun {f} hf_range hf_int hf_sym_int hA_ge ↦ ?_⟩
  let A : ℝ := ∫ z, f z
  have hA_pos : 0 < A := hMω_pos.trans_le hA_ge
  have hlow := lemma_2_4_lower hd hs hM₁ hf_range hf_int hf_sym_int hA_ge
  have hlog : Real.log (A / (M₁ * unitBallVolume E)) =
      Real.log A - Real.log (M₁ * unitBallVolume E) :=
    Real.log_div hA_pos.ne' hMω_pos.ne'
  have hApow_nonneg : 0 ≤ A ^ (1 + 2 * s / d) := Real.rpow_nonneg hA_pos.le _
  have h_id : pre * A ^ (1 + 2 * s / d) *
      (Real.log (A / (M₁ * unitBallVolume E)) - d / (d + 2 * s)) =
      pre * A ^ (1 + 2 * s / d) * Real.log A -
        pre * (Real.log (M₁ * unitBallVolume E) + d / (d + 2 * s)) *
          A ^ (1 + 2 * s / d) := by
    rw [hlog]
    ring
  have hcoeff_le : pre * (Real.log (M₁ * unitBallVolume E) + d / (d + 2 * s)) ≤ C := by
    dsimp [C]
    have h1 : Real.log (M₁ * unitBallVolume E) ≤ |Real.log (M₁ * unitBallVolume E)| :=
      le_abs_self _
    nlinarith
  have hterm_le : pre * (Real.log (M₁ * unitBallVolume E) + d / (d + 2 * s)) *
      A ^ (1 + 2 * s / d) ≤ C * A ^ (1 + 2 * s / d) :=
    mul_le_mul_of_nonneg_right hcoeff_le hApow_nonneg
  change pre * A ^ (1 + 2 * s / d) * Real.log A - C * A ^ (1 + 2 * s / d) ≤
    ∫ z, fracLogSymbol s z * f z
  linarith [hlow, h_id]

end Lemma24

section Theorem25AndCorollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma spectralDensity_props {s : ℝ} {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (k : ℕ) :
    let f : E → ℝ := fun ξ ↦ ∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2
    (∀ ξ, 0 ≤ f ξ ∧ f ξ ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω) ∧
      Integrable f volume ∧
      Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ) volume ∧
      ∫ ξ, f ξ = (k : ℝ) ∧
      ∫ ξ, fracLogSymbol s ξ * f ξ = ∑ j ∈ Finset.range k, lam j := by
  intro f
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  have hφ_int : ∀ j, Integrable (φ j) volume := by
    intro j
    have hmem_res : MemLp (φ j) 2 (volume.restrict Ω) :=
      (hspec.mem_energy j).1.restrict Ω
    have hint_res : IntegrableOn (φ j) Ω volume :=
      hmem_res.integrable one_le_two
    rw [← integrable_indicator_iff hΩ_meas] at hint_res
    refine hint_res.congr ?_
    filter_upwards [hspec.supp_ae j] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp [indicator_of_mem hxΩ]
    · simp [indicator_of_notMem hxΩ, hx hxΩ]
  have hφ_orth : Orthonormal ℂ fun j : ℕ ↦ ((hspec.mem_energy j).1).toLp (φ j) := by
    obtain ⟨b, hb⟩ := hspec.hilbertBasis
    rw [orthonormal_iff_ite]
    intro i j
    have h_inner : inner ℂ (((hspec.mem_energy i).1).toLp (φ i))
        (((hspec.mem_energy j).1).toLp (φ j)) = inner ℂ (b i) (b j) := by
      rw [L2.inner_def, L2.inner_def, ← setIntegral_univ, Measure.restrict_univ,
        ← integral_add_compl hΩ_meas]
      · have hcompl : ∫ x in Ωᶜ, inner ℂ (((hspec.mem_energy i).1).toLp (φ i) x)
            (((hspec.mem_energy j).1).toLp (φ j) x) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_mem hΩ_meas.compl,
            ae_restrict_of_ae ((hspec.mem_energy i).1).coeFn_toLp,
            ae_restrict_of_ae ((hspec.mem_energy j).1).coeFn_toLp,
            ae_restrict_of_ae (hspec.supp_ae i),
            ae_restrict_of_ae (hspec.supp_ae j)]
            with x hxΩ hxi hxj hsi hsj
          simp only [mem_compl_iff] at hxΩ
          simp [hxi, hxj, hsi hxΩ, hsj hxΩ]
        rw [hcompl, add_zero]
        refine setIntegral_congr_ae hΩ_meas ?_
        filter_upwards [((hspec.mem_energy i).1).coeFn_toLp, ((hspec.mem_energy j).1).coeFn_toLp,
          ae_imp_of_ae_restrict (hb i), ae_imp_of_ae_restrict (hb j)] with x hxi hxj hbi hbj hxΩ
        rw [hxi, hxj, ← hbi hxΩ, ← hbj hxΩ]
      · exact L2.integrable_inner (((hspec.mem_energy i).1).toLp (φ i))
          (((hspec.mem_energy j).1).toLp (φ j))
    rw [h_inner, orthonormal_iff_ite.mp b.orthonormal i j]
  have hf_range : ∀ ξ, 0 ≤ f ξ ∧
      f ξ ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω := by
    intro ξ
    refine ⟨Finset.sum_nonneg fun j _ ↦ sq_nonneg _, ?_⟩
    exact sum_norm_sq_bochnerFourier_le_of_orthonormal hΩ_meas hΩ_fin hspec.supp_ae
      (fun j ↦ (hspec.mem_energy j).1) hφ_orth k ξ
  have hsum_int : ∀ (g : ℕ → E → ℝ), (∀ j, Integrable (g j) volume) →
      ∀ S : Finset ℕ, Integrable (fun ξ ↦ ∑ j ∈ S, g j ξ) volume := by
    intro g hg S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have h_eq : (fun ξ ↦ ∑ j ∈ insert a S, g j ξ) = fun ξ ↦ g a ξ + ∑ j ∈ S, g j ξ := by
        ext ξ; exact Finset.sum_insert ha
      rw [h_eq]
      exact (hg a).add ih
  have hsum_integral : ∀ (g : ℕ → E → ℝ), (∀ j, Integrable (g j) volume) →
      ∀ S : Finset ℕ, ∫ ξ, ∑ j ∈ S, g j ξ = ∑ j ∈ S, ∫ ξ, g j ξ := by
    intro g hg S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have h_eq : (fun ξ ↦ ∑ j ∈ insert a S, g j ξ) = fun ξ ↦ g a ξ + ∑ j ∈ S, g j ξ := by
        ext ξ; exact Finset.sum_insert ha
      rw [h_eq, integral_add (hg a) (hsum_int g hg S), Finset.sum_insert ha, ih]
  have hf_int : Integrable f volume := by
    change Integrable (fun ξ ↦ ∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2) volume
    exact hsum_int (fun j ξ ↦ ‖bochnerFourier (φ j) ξ‖ ^ 2)
      (fun j ↦ by
        simpa using ((hφ_int j).memLp_bochnerFourier_two
          (hspec.mem_energy j).1).integrable_norm_rpow (by norm_num) (by norm_num))
      (Finset.range k)
  have hfsym_int : Integrable (fun ξ ↦ fracLogSymbol s ξ * f ξ) volume := by
    have heq : (fun ξ ↦ fracLogSymbol s ξ * f ξ) =
        fun ξ ↦ ∑ j ∈ Finset.range k, fracLogSymbol s ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2 := by
      ext ξ
      dsimp [f]
      rw [Finset.mul_sum]
    rw [heq]
    exact hsum_int (fun j ξ ↦ fracLogSymbol s ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2)
      (fun j ↦ (hspec.mem_energy j).2) (Finset.range k)
  have hA : ∫ ξ, f ξ = (k : ℝ) := by
    obtain ⟨b, hb⟩ := hspec.hilbertBasis
    have hterm : ∀ j : ℕ, ∫ ξ, ‖bochnerFourier (φ j) ξ‖ ^ 2 = 1 := by
      intro j
      rw [(hφ_int j).integral_norm_sq_bochnerFourier_eq (hspec.mem_energy j).1,
        ← setIntegral_univ, Measure.restrict_univ, ← integral_add_compl hΩ_meas]
      · have hcompl : ∫ x in Ωᶜ, ‖φ j x‖ ^ 2 = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_mem hΩ_meas.compl,
            ae_restrict_of_ae (hspec.supp_ae j)] with x hxΩ hsj
          simp only [mem_compl_iff] at hxΩ
          simp [hsj hxΩ]
        have hdom : ∫ x in Ω, ‖φ j x‖ ^ 2 = 1 := by
          have h1 : ∫ x in Ω, ‖φ j x‖ ^ 2 = (inner ℂ (b j) (b j)).re := by
            rw [L2.inner_def, ← Complex.reCLM_apply,
              ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (b j) (b j))]
            refine setIntegral_congr_ae hΩ_meas ?_
            filter_upwards [ae_imp_of_ae_restrict (hb j)] with x hbx hxΩ
            rw [← hbx hxΩ]
            simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
            norm_cast
          rw [h1, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
          simp
        rw [hcompl, add_zero, hdom]
      · simpa using ((hspec.mem_energy j).1).integrable_norm_rpow (by norm_num) (by norm_num)
    change ∫ ξ, ∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2 = (k : ℝ)
    rw [hsum_integral (fun j ξ ↦ ‖bochnerFourier (φ j) ξ‖ ^ 2)
      (fun j ↦ by
        simpa using ((hφ_int j).memLp_bochnerFourier_two
          (hspec.mem_energy j).1).integrable_norm_rpow (by norm_num) (by norm_num))
      (Finset.range k)]
    simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hM2 : ∫ ξ, fracLogSymbol s ξ * f ξ = ∑ j ∈ Finset.range k, lam j := by
    have heq : (fun ξ ↦ fracLogSymbol s ξ * f ξ) =
        fun ξ ↦ ∑ j ∈ Finset.range k, fracLogSymbol s ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2 := by
      ext ξ
      dsimp [f]
      rw [Finset.mul_sum]
    rw [heq, hsum_integral (fun j ξ ↦ fracLogSymbol s ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2)
      (fun j ↦ (hspec.mem_energy j).2) (Finset.range k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (hspec.eigenvalue_eq_integral j).symm
  exact ⟨hf_range, hf_int, hfsym_int, hA, hM2⟩

/-- Theorem 2.5 (first inequality): for every bounded domain `Ω`, `s > 0`, and `k : ℕ`,
`∑ j ∈ Finset.range k, lam j ≥ -(2π)^{-n} * (2 n ω_n / (n + 2s)^2) * |Ω|`. -/
theorem theorem_2_5_global (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs : 0 < s) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) (k : ℕ) :
    -((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
        (2 * (Module.finrank ℝ E : ℝ) * unitBallVolume E /
          ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) * volume.real Ω) ≤
      ∑ j ∈ Finset.range k, lam j := by
  have hΩ_pos : 0 < volume.real Ω := volume_real_domain_pos hΩ_open hΩ_ne hΩ_bdd
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let M₁ : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real Ω
  obtain ⟨hf_range, _, hfsym_int, _, hM2⟩ :=
    spectralDensity_props hΩ_open.measurableSet hΩ_bdd.measure_lt_top.ne hspec k
  have hlow := lemma_2_4_global hd hs hf_range hfsym_int
  rw [hM2] at hlow
  have heq : -((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
      (2 * (Module.finrank ℝ E : ℝ) * unitBallVolume E /
        ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) * volume.real Ω) =
      -(2 * (Module.finrank ℝ E : ℝ) * unitBallVolume E /
        ((Module.finrank ℝ E : ℝ) + 2 * s) ^ 2) * M₁ := by
    dsimp [M₁]
    ring
  rw [heq]
  exact hlow

/-- Theorem 2.5 (main Berezin–Li–Yau lower bound): whenever
`(k : ℝ) ≥ (2π)^{-n} * ω_n * |Ω|`,
`∑ j ∈ Finset.range k, lam j ≥
  (2 / (n + 2s)) * (2π)^{2s} * (ω_n |Ω|)^{-2s/n} * k^(1 + 2s/n) *
    (ln ((2π)^n k / (ω_n |Ω|)) - n / (n + 2s))`. -/
theorem theorem_2_5 (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs : 0 < s) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) {k : ℕ}
    (hk : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * unitBallVolume E * volume.real Ω ≤
      (k : ℝ)) :
    (2 / ((Module.finrank ℝ E : ℝ) + 2 * s)) * (2 * Real.pi) ^ (2 * s) *
        (unitBallVolume E * volume.real Ω) ^ (-2 * s / (Module.finrank ℝ E : ℝ)) *
        (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) *
        (Real.log ((2 * Real.pi) ^ (Module.finrank ℝ E) * (k : ℝ) /
            (unitBallVolume E * volume.real Ω)) -
          (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) ≤
      ∑ j ∈ Finset.range k, lam j := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hΩ_pos : 0 < volume.real Ω := volume_real_domain_pos hΩ_open hΩ_ne hΩ_bdd
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let M₁ : ℝ := (2 * Real.pi) ^ (-d) * volume.real Ω
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; positivity
  obtain ⟨hf_range, hf_int, hfsym_int, hA, hM2⟩ :=
    spectralDensity_props hΩ_open.measurableSet hΩ_bdd.measure_lt_top.ne hspec k
  have hA_ge : M₁ * unitBallVolume E ≤ ∫ ξ, ∑ j ∈ Finset.range k, ‖bochnerFourier (φ j) ξ‖ ^ 2 := by
    rw [hA]
    dsimp [M₁, d]
    linarith
  have hlow := lemma_2_4_lower hd hs hM₁_pos hf_range hf_int hfsym_int hA_ge
  rw [hA, hM2] at hlow
  have hM₁ω_eq : M₁ * unitBallVolume E =
      (2 * Real.pi) ^ (-d) * (unitBallVolume E * volume.real Ω) := by
    dsimp [M₁]; ring
  have hpow_eq : (M₁ * unitBallVolume E) ^ (-2 * s / d) =
      (2 * Real.pi) ^ (2 * s) * (unitBallVolume E * volume.real Ω) ^ (-2 * s / d) := by
    rw [hM₁ω_eq, Real.mul_rpow (Real.rpow_nonneg hpi_pos.le _) (by positivity),
      ← Real.rpow_mul hpi_pos.le]
    congr 2
    field_simp [hd_pos.ne']
  have hdiv_eq : (k : ℝ) / (M₁ * unitBallVolume E) =
      (2 * Real.pi) ^ (Module.finrank ℝ E) * (k : ℝ) / (unitBallVolume E * volume.real Ω) := by
    rw [hM₁ω_eq, ← Real.rpow_natCast (2 * Real.pi) (Module.finrank ℝ E), Real.rpow_neg hpi_pos.le]
    dsimp [d]
    field_simp [(Real.rpow_pos_of_pos hpi_pos _).ne', hω_pos.ne', hΩ_pos.ne']
  rw [hpow_eq, hdiv_eq] at hlow
  convert hlow using 1
  dsimp [d]
  ring

/-- Remark 2.6 (exact algebraic separation of the principal `k^(1 + 2s/n) ln k` term in
Theorem 2.5). -/
theorem remark_2_6_decomp (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs : 0 < s) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) {k : ℕ}
    (hk : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * unitBallVolume E * volume.real Ω ≤
      (k : ℝ)) :
    weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) * Real.log k +
        weylSumLeadingCoeff E Ω s *
          (Real.log ((2 * Real.pi) ^ (Module.finrank ℝ E) / (unitBallVolume E * volume.real Ω)) -
            (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) *
          (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) ≤
      ∑ j ∈ Finset.range k, lam j := by
  have hΩ_pos : 0 < volume.real Ω := volume_real_domain_pos hΩ_open hΩ_ne hΩ_bdd
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hlow := theorem_2_5 hd hΩ_open hΩ_ne hΩ_bdd hs hspec hk
  have hlog : Real.log ((2 * Real.pi) ^ (Module.finrank ℝ E) * (k : ℝ) /
      (unitBallVolume E * volume.real Ω)) =
      Real.log ((2 * Real.pi) ^ (Module.finrank ℝ E) / (unitBallVolume E * volume.real Ω)) +
        Real.log k := by
    have h1 : (2 * Real.pi) ^ (Module.finrank ℝ E) * (k : ℝ) /
        (unitBallVolume E * volume.real Ω) =
        ((2 * Real.pi) ^ (Module.finrank ℝ E) / (unitBallVolume E * volume.real Ω)) * (k : ℝ) := by
      ring
    rw [h1, Real.log_mul (by positivity) hk_pos.ne']
  rw [hlog] at hlow
  convert hlow using 1
  rw [weylSumLeadingCoeff_eq_factorized hd Ω s]
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdp_ne : (Module.finrank ℝ E : ℝ) + 2 * s ≠ 0 := by positivity
  field_simp [hd_ne, hdp_ne]
  ring

/-- Remark 2.6 (asymptotic `O(k^(1 + 2s/n))` lower bound form). -/
theorem remark_2_6_asymptotic (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs : 0 < s) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) :
    ∃ C > 0, ∀ {k : ℕ},
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * unitBallVolume E * volume.real Ω ≤ (k : ℝ) →
      weylSumLeadingCoeff E Ω s * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) * Real.log k -
          C * (k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) ≤
        ∑ j ∈ Finset.range k, lam j := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hΩ_pos : 0 < volume.real Ω := volume_real_domain_pos hΩ_open hΩ_ne hΩ_bdd
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  let L₀ : ℝ := Real.log ((2 * Real.pi) ^ (Module.finrank ℝ E) /
    (unitBallVolume E * volume.real Ω))
  let C : ℝ := weylSumLeadingCoeff E Ω s * (|L₀| + d / (d + 2 * s)) + 1
  refine ⟨C, by have := weylSumLeadingCoeff_pos hd hΩ_pos hs; positivity, fun {k} hk ↦ ?_⟩
  have hk_nonneg : 0 ≤ (k : ℝ) ^ (1 + 2 * s / d) := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hdecomp := remark_2_6_decomp hd hΩ_open hΩ_ne hΩ_bdd hs hspec hk
  have hcoeff : weylSumLeadingCoeff E Ω s * (L₀ - d / (d + 2 * s)) ≥ -C := by
    have hpre_pos := weylSumLeadingCoeff_pos hd hΩ_pos hs
    have h1 : -|L₀| ≤ L₀ := neg_abs_le L₀
    dsimp [C, L₀, d] at *
    nlinarith
  have hterm : -C * (k : ℝ) ^ (1 + 2 * s / d) ≤
      weylSumLeadingCoeff E Ω s * (L₀ - d / (d + 2 * s)) * (k : ℝ) ^ (1 + 2 * s / d) :=
    mul_le_mul_of_nonneg_right hcoeff hk_nonneg
  dsimp [d, L₀] at hterm
  linarith [hdecomp]

/-- Corollary 2.7(i): if `k ≥ 1` and `k > (ω_n |Ω| / (2π)^n) * exp (n / (n + 2s))`, then
`∑ j ∈ Finset.range k, lam j > 0` and `lam (k - 1) > 0`. -/
theorem corollary_2_7_i (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs : 0 < s) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) {k : ℕ} (hk_pos : 1 ≤ k)
    (hk : (unitBallVolume E * volume.real Ω / (2 * Real.pi) ^ (Module.finrank ℝ E)) *
        Real.exp ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) < (k : ℝ)) :
    0 < ∑ j ∈ Finset.range k, lam j ∧ 0 < lam (k - 1) := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hΩ_pos : 0 < volume.real Ω := volume_real_domain_pos hΩ_open hΩ_ne hΩ_bdd
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hexp_ge_one : 1 ≤ Real.exp (d / (d + 2 * s)) := Real.one_le_exp (by positivity)
  have hk_ge : (2 * Real.pi) ^ (-d) * unitBallVolume E * volume.real Ω ≤ (k : ℝ) := by
    have h1 : (2 * Real.pi) ^ (-d) * unitBallVolume E * volume.real Ω =
        unitBallVolume E * volume.real Ω / (2 * Real.pi) ^ (Module.finrank ℝ E) := by
      rw [← Real.rpow_natCast (2 * Real.pi) (Module.finrank ℝ E), Real.rpow_neg hpi_pos.le]
      dsimp [d]
      ring
    rw [h1]
    nlinarith [show 0 < unitBallVolume E * volume.real Ω / (2 * Real.pi) ^ (Module.finrank ℝ E) by
      positivity]
  have hlow := theorem_2_5 hd hΩ_open hΩ_ne hΩ_bdd hs hspec hk_ge
  have harg_gt : Real.exp (d / (d + 2 * s)) <
      (2 * Real.pi) ^ (Module.finrank ℝ E) * (k : ℝ) / (unitBallVolume E * volume.real Ω) := by
    rw [lt_div_iff₀ (mul_pos hω_pos hΩ_pos)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hpi_pos (Module.finrank ℝ E))] at hk
    linarith
  have hlog_gt : d / (d + 2 * s) <
      Real.log ((2 * Real.pi) ^ (Module.finrank ℝ E) * (k : ℝ) /
        (unitBallVolume E * volume.real Ω)) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) harg_gt
    rwa [Real.log_exp] at h1
  have hk_rpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpre_pos : 0 < (2 / (d + 2 * s)) * (2 * Real.pi) ^ (2 * s) *
      (unitBallVolume E * volume.real Ω) ^ (-2 * s / d) * (k : ℝ) ^ (1 + 2 * s / d) := by
    positivity
  have hsum_pos : 0 < ∑ j ∈ Finset.range k, lam j := by
    have hprod := mul_pos hpre_pos (sub_pos.mpr hlog_gt)
    dsimp [d] at hprod
    linarith [hlow]
  refine ⟨hsum_pos, ?_⟩
  by_contra hle
  push Not at hle
  have hall : ∀ j ∈ Finset.range k, lam j ≤ 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact (hspec.monotone (by omega : j ≤ k - 1)).trans hle
  have hsum_le : ∑ j ∈ Finset.range k, lam j ≤ 0 := Finset.sum_nonpos hall
  linarith

/-- Corollary 2.7(ii): if `|Ω| < ((2π)^n / ω_n) * exp (-n / (n + 2s))`, then the principal
Dirichlet eigenvalue satisfies `lam 0 > 0`. -/
theorem corollary_2_7_ii (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {s : ℝ} (hs : 0 < s) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ)
    (hΩ_small : volume.real Ω <
      ((2 * Real.pi) ^ (Module.finrank ℝ E) / unitBallVolume E) *
        Real.exp (-((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)))) :
    0 < lam 0 := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hk1 : (unitBallVolume E * volume.real Ω / (2 * Real.pi) ^ (Module.finrank ℝ E)) *
      Real.exp (d / (d + 2 * s)) < ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one, div_mul_eq_mul_div, div_lt_one (pow_pos hpi_pos _)]
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos (d / (d + 2 * s))),
      lt_div_iff₀' hω_pos] at hΩ_small
    linarith
  exact (corollary_2_7_i hd hΩ_open hΩ_ne hΩ_bdd hs hspec le_rfl hk1).2

end Theorem25AndCorollaries

end Papers.arxiv_2603_14250
