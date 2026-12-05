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

public import Papers.arxiv_2603_14250.RemainderEstimates

/-!
# Rayleigh–Ritz Variational Principle and Projected Plane-Wave Identities

This module formalizes Step 1 of the upper bound proof in Section 3 of `arXiv:2603.14250v2`
(`eq:rayleigh-upper`): for any function $u \in \mathcal{H}_0^{s+\ln}(\Omega)$ orthogonal in
$L^2(\Omega)$ to the first $k$ Dirichlet eigenfunctions $\phi_0, \ldots, \phi_{k-1}$,
$$\lambda_k \int_\Omega |u(x)|^2\,dx \le \mathrm{Re}\mathcal{E}_{s,\ln}(u, u).$$
The projected plane-wave norms, energies, and ball-integrated Rayleigh–Ritz inequality are
established downstream in `PlaneWaveProjection`, `PlaneWaveEnergy`, and `BallRayleighRitz`.

## Main declarations

- `Papers.arxiv_2603_14250.integrable_of_supp_ae`: integrability of compactly supported $L^2$
  functions.
- `Papers.arxiv_2603_14250.bochnerFourier_sub_sum`: linearity of `bochnerFourier` under finite
  eigenfunction projections.
- `Papers.arxiv_2603_14250.rayleigh_ritz_orth`: Rayleigh–Ritz lower bound on the orthogonal
  complement of the first $k$ eigenfunctions.

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`):
- Proof Step 1 and `\label{eq:rayleigh-upper}` (`lines 1340–1375`): `rayleigh_ritz_orth`.
- Proof Step 2 (`lines 1379–1407`), Step 3 (`lines 1411–1500`).
-/

public section
noncomputable section

open Filter FractionalLogLaplacian MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_14250

section RayleighRitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An $L^2(\mathbb{R}^d)$ function vanishing a.e. outside a finite-measure measurable set `Ω`
is Bochner integrable on `ℝ^d`. -/
theorem integrable_of_supp_ae {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {u : E → ℂ} (hsupp : ∀ᵐ x ∂volume, x ∉ Ω → u x = 0)
    (hmem : MemLp u 2 volume) : Integrable u volume := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  have hint_on : IntegrableOn u Ω volume := (hmem.restrict Ω).integrable one_le_two
  rw [← integrable_indicator_iff hΩ_meas] at hint_on
  refine hint_on.congr ?_
  filter_upwards [hsupp] with x hx
  by_cases hxΩ : x ∈ Ω
  · simp [indicator_of_mem hxΩ]
  · simp [indicator_of_notMem hxΩ, hx hxΩ]

/-- Linearity of `bochnerFourier` under subtracting a finite linear combination of integrable
functions. -/
theorem bochnerFourier_sub_sum {N : ℕ} (a : ℕ → ℂ) (u : E → ℂ) (φ : ℕ → E → ℂ)
    (hu : Integrable u volume) (hφ : ∀ j, Integrable (φ j) volume) (ξ : E) :
    bochnerFourier (fun x : E ↦ u x - ∑ j ∈ Finset.range N, a j * φ j x) ξ =
      bochnerFourier u ξ - ∑ j ∈ Finset.range N, a j * bochnerFourier (φ j) ξ := by
  have hsum_int : ∀ s : Finset ℕ, Integrable (fun x : E ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • ∑ j ∈ s, a j * φ j x) volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      have h_eq : (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
          ∑ j ∈ insert m s, a j * φ j x) =
          fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (a m * φ m x) +
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • ∑ j ∈ s, a j * φ j x := by
        ext x
        rw [Finset.sum_insert hm, smul_add]
      rw [h_eq]
      have hm_int : Integrable (fun x : E ↦
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (a m * φ m x)) volume := by
        refine ((hφ m).norm.const_mul ‖a m‖).mono' ?_ ?_
        · exact ((by fun_prop : Continuous fun x : E ↦
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.smul
            ((hφ m).aestronglyMeasurable.const_mul (a m)))
        · filter_upwards with x
          rw [norm_smul, Complex.norm_exp, norm_mul]
          simp [mul_comm]
      exact hm_int.add ih
  have hu_ker : Integrable (fun x : E ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • u x) volume := by
    refine hu.norm.mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun x : E ↦
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.smul
        hu.aestronglyMeasurable)
    · filter_upwards with x
      rw [norm_smul, Complex.norm_exp]
      simp
  have hsum_eq : ∀ s : Finset ℕ,
      bochnerFourier (fun x : E ↦ ∑ j ∈ s, a j * φ j x) ξ =
        ∑ j ∈ s, a j * bochnerFourier (φ j) ξ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [bochnerFourier_def]
      simp
    | @insert m s hm ih =>
      have h_eq : (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
          ∑ j ∈ insert m s, a j * φ j x) =
          fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (a m * φ m x) +
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • ∑ j ∈ s, a j * φ j x := by
        ext x
        rw [Finset.sum_insert hm, smul_add]
      have hm_int : Integrable (fun x : E ↦
          Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (a m * φ m x)) volume := by
        refine ((hφ m).norm.const_mul ‖a m‖).mono' ?_ ?_
        · exact ((by fun_prop : Continuous fun x : E ↦
            Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.smul
            ((hφ m).aestronglyMeasurable.const_mul (a m)))
        · filter_upwards with x
          rw [norm_smul, Complex.norm_exp, norm_mul]
          simp [mul_comm]
      rw [bochnerFourier_def, h_eq, integral_add hm_int (hsum_int s), smul_add,
        Finset.sum_insert hm, ← ih, bochnerFourier_def]
      congr 1
      simp only [Complex.real_smul, smul_eq_mul]
      have h_pull : (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * (a m * φ m x)) =
          fun x : E ↦ a m * (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * φ m x) := by
        ext x; ring
      rw [h_pull, integral_const_mul]
      ring
  rw [bochnerFourier_def]
  have hsub_fn : (fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
      (u x - ∑ j ∈ Finset.range N, a j * φ j x)) =
      fun x : E ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • u x -
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • ∑ j ∈ Finset.range N, a j * φ j x := by
    ext x; rw [smul_sub]
  rw [hsub_fn, integral_sub hu_ker (hsum_int (Finset.range N)), smul_sub, ← bochnerFourier_def,
    ← bochnerFourier_def, hsum_eq]

private lemma norm_sq_sum_smul_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} {b : ι → H}
    (hb : Orthonormal ℂ b) (a : ι → ℂ) (s : Finset ι) :
    ‖∑ j ∈ s, a j • b j‖ ^ 2 = ∑ j ∈ s, ‖a j‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    have horth : ⟪a m • b m, ∑ j ∈ s, a j • b j⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [inner_smul_left, inner_smul_right, hb.2 (ne_of_mem_of_not_mem hj hm).symm]
      simp
    have hre : (⟪a m • b m + ∑ j ∈ s, a j • b j,
        a m • b m + ∑ j ∈ s, a j • b j⟫_ℂ).re =
        ‖a m • b m + ∑ j ∈ s, a j • b j‖ ^ 2 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hre, inner_add_left, inner_add_right, inner_add_right, horth,
      ← inner_conj_symm (∑ j ∈ s, a j • b j) (a m • b m), horth, map_zero, add_zero, zero_add,
      Complex.add_re, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    norm_cast
    rw [norm_smul, hb.1 m, mul_one, ih]

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} (s : Finset ι) (f : ι → H) :
    ‖∑ j ∈ s, f j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
    push_cast
    have htri : ‖f m + ∑ j ∈ s, f j‖ ^ 2 ≤ (‖f m‖ + ‖∑ j ∈ s, f j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    rw [add_sq] at htri
    rcases eq_or_ne s.card 0 with h0 | hne
    · simp [Finset.card_eq_zero.mp h0]
    · have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have hsq : 0 ≤ ((s.card : ℝ) * ‖f m‖ - ‖∑ j ∈ s, f j‖) ^ 2 := sq_nonneg _
      have hcs_mul : (s.card : ℝ) * (2 * ‖f m‖ * ‖∑ j ∈ s, f j‖) ≤
          (s.card : ℝ) * ((s.card : ℝ) * ‖f m‖ ^ 2) + ‖∑ j ∈ s, f j‖ ^ 2 := by
        nlinarith [sq_nonneg (s.card : ℝ), sq_nonneg ‖f m‖]
      have h_step : (s.card : ℝ) * ‖f m + ∑ j ∈ s, f j‖ ^ 2 ≤
          (s.card : ℝ) * (((s.card : ℝ) + 1) * (‖f m‖ ^ 2 + ∑ j ∈ s, ‖f j‖ ^ 2)) := by
        have h_ih_mul : ((s.card : ℝ) + 1) * ‖∑ j ∈ s, f j‖ ^ 2 ≤
            ((s.card : ℝ) + 1) * ((s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        have h_expand : (s.card : ℝ) * (((s.card : ℝ) + 1) * (‖f m‖ ^ 2 + ∑ j ∈ s, ‖f j‖ ^ 2)) =
            (s.card : ℝ) * ((s.card : ℝ) + 1) * ‖f m‖ ^ 2 +
              ((s.card : ℝ) + 1) * ((s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2) := by ring
        rw [h_expand]
        nlinarith
      exact le_of_mul_le_mul_left h_step hc_pos

private lemma integrable_finset_sum_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun x : α ↦ ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    have heq : (fun x : α ↦ ∑ j ∈ insert m s, f j x) = fun x : α ↦ f m x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hm
    rw [heq]
    exact (hf m (Finset.mem_insert_self m s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Rayleigh–Ritz variational lower bound on the orthogonal complement of the first `k`
Dirichlet eigenfunctions (Step 1 of Theorem 3.2 in `arXiv:2603.14250v2`): if
`u ∈ H_0^{s + ln}(Ω)` satisfies `∫ x in Ω, starRingEnd ℂ (φ j x) * u x = 0` for all `j < k`,
then `lam k * ∫ x in Ω, ‖u x‖ ^ 2 ≤ (fracLogEnergyForm s u u).re`. -/
theorem rayleigh_ritz_orth {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {s : ℝ} (hs : 0 < s) {lam : ℕ → ℝ} {φ : ℕ → E → ℂ}
    (hspec : IsFracLogDirichletSpectrum s Ω lam φ) {k : ℕ} {u : E → ℂ}
    (hsupp : ∀ᵐ x ∂volume, x ∉ Ω → u x = 0) (hmem : MemFracLogEnergy s u)
    (horth : ∀ j < k, ∫ x in Ω, starRingEnd ℂ (φ j x) * u x = 0) :
    lam k * ∫ x in Ω, ‖u x‖ ^ 2 ≤ (fracLogEnergyForm s u u).re := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  let c₀ : ℝ := 1 / (s * Real.exp 1)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let w : E → ℝ := fun ξ ↦ fracLogSymbol s ξ + c₀
  have hw_nonneg : ∀ ξ : E, 0 ≤ w ξ := fun ξ ↦ by
    dsimp [w, c₀]
    linarith [neg_inv_mul_exp_le_fracLogSymbol hs ξ]
  have h_meas_sym : Measurable (fracLogSymbol s : E → ℝ) :=
    (measurable_norm.pow_const (2 * s)).mul
      ((Real.measurable_log.comp (measurable_id.pow_const 2)).comp measurable_norm)
  have hu_int : Integrable u volume := integrable_of_supp_ae hΩ_meas hΩ_fin hsupp hmem.1
  have hφ_int : ∀ j, Integrable (φ j) volume := fun j ↦
    integrable_of_supp_ae hΩ_meas hΩ_fin (hspec.supp_ae j) (hspec.mem_energy j).1
  have hu_hat_mem : MemLp (bochnerFourier u) 2 volume := hu_int.memLp_bochnerFourier_two hmem.1
  have hφ_hat_mem : ∀ j, MemLp (bochnerFourier (φ j)) 2 volume := fun j ↦
    (hφ_int j).memLp_bochnerFourier_two (hspec.mem_energy j).1
  obtain ⟨b, hb⟩ := hspec.hilbertBasis
  let uL2 : Lp ℂ 2 (volume.restrict Ω) := (hmem.1.restrict Ω).toLp u
  let a : ℕ → ℂ := fun j ↦ b.repr uL2 j
  have ha_eq : ∀ j : ℕ, a j = ∫ x in Ω, starRingEnd ℂ (φ j x) * u x := by
    intro j
    change b.repr uL2 j = _
    rw [b.repr_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hb j, (hmem.1.restrict Ω).coeFn_toLp] with x hbx hux
    rw [hbx, hux, RCLike.inner_apply, mul_comm]
  have ha_zero : ∀ j < k, a j = 0 := fun j hj ↦ by rw [ha_eq j]; exact horth j hj
  have hu_l2_eq : ‖uL2‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 := by
    have hre : ‖uL2‖ ^ 2 = (⟪uL2, uL2⟫_ℂ).re := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner uL2 uL2)]
    refine integral_congr_ae ?_
    filter_upwards [(hmem.1.restrict Ω).coeFn_toLp] with x hx
    rw [hx, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hu_sq_int : Integrable (fun x : E ↦ ‖u x‖ ^ 2) volume :=
    (hmem.1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (by filter_upwards with x; simp)
  have hu_planch : ∫ ξ : E, ‖bochnerFourier u ξ‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 := by
    rw [hu_int.integral_norm_sq_bochnerFourier_eq hmem.1, ← setIntegral_univ,
      Measure.restrict_univ, ← integral_add_compl hΩ_meas hu_sq_int]
    have hcompl : ∫ x in Ωᶜ, ‖u x‖ ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem hΩ_meas.compl, ae_restrict_of_ae hsupp] with x hxΩ hsu
      simp only [mem_compl_iff] at hxΩ
      simp [hsu hxΩ]
    rw [hcompl, add_zero]
  have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, ‖a j‖ ^ 2)
      atTop (𝓝 (∫ x in Ω, ‖u x‖ ^ 2)) := by
    have hrepr := b.hasSum_repr uL2
    have hlim : Tendsto (fun N : ℕ ↦ ‖∑ j ∈ Finset.range N, b.repr uL2 j • b j‖ ^ 2)
        atTop (𝓝 (‖uL2‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hrepr.tendsto_sum_nat
    rw [hu_l2_eq] at hlim
    refine hlim.congr fun N ↦ ?_
    exact norm_sq_sum_smul_of_orthonormal b.orthonormal a (Finset.range N)
  have h_quad_bound : ∀ N : ℕ, k ≤ N →
      (lam k + c₀) * ∑ j ∈ Finset.range N, ‖a j‖ ^ 2 ≤
        (fracLogEnergyForm s u u).re + c₀ * ∫ x in Ω, ‖u x‖ ^ 2 := by
    intro N hkN
    let v : E → ℂ := fun x ↦ u x - ∑ j ∈ Finset.range N, a j * φ j x
    have hv_hat : ∀ ξ : E, bochnerFourier v ξ =
        bochnerFourier u ξ - ∑ j ∈ Finset.range N, a j * bochnerFourier (φ j) ξ :=
      bochnerFourier_sub_sum a u φ hu_int hφ_int
    have h_abs_sym : ∀ ξ : E, |fracLogSymbol s ξ| ≤ w ξ + c₀ := fun ξ ↦ by
      have h1 := hw_nonneg ξ
      dsimp [w] at h1 ⊢
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hw_uu : Integrable (fun ξ : E ↦ w ξ * ‖bochnerFourier u ξ‖ ^ 2) volume := by
      have hu2 : Integrable (fun ξ : E ↦ ‖bochnerFourier u ξ‖ ^ 2) volume := by
        simpa using hu_hat_mem.integrable_norm_rpow (by norm_num) (by norm_num)
      have h_eq : (fun ξ : E ↦ w ξ * ‖bochnerFourier u ξ‖ ^ 2) =
          fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier u ξ‖ ^ 2 +
            c₀ * ‖bochnerFourier u ξ‖ ^ 2 := by ext ξ; dsimp [w]; ring
      rw [h_eq]; exact hmem.2.add (hu2.const_mul c₀)
    have hw_φφ : ∀ j : ℕ, Integrable (fun ξ : E ↦ w ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2) volume := by
      intro j
      have hφ2 : Integrable (fun ξ : E ↦ ‖bochnerFourier (φ j) ξ‖ ^ 2) volume := by
        simpa using (hφ_hat_mem j).integrable_norm_rpow (by norm_num) (by norm_num)
      have h_eq : (fun ξ : E ↦ w ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2) =
          fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2 +
            c₀ * ‖bochnerFourier (φ j) ξ‖ ^ 2 := by ext ξ; dsimp [w]; ring
      rw [h_eq]; exact (hspec.mem_energy j).2.add (hφ2.const_mul c₀)
    have hw_cross_int : ∀ (f g : E → ℂ),
        Integrable (fun ξ : E ↦ w ξ * ‖f ξ‖ ^ 2) volume →
        Integrable (fun ξ : E ↦ w ξ * ‖g ξ‖ ^ 2) volume →
        AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
        Integrable (fun ξ : E ↦ (w ξ : ℂ) * starRingEnd ℂ (f ξ) * g ξ) volume := by
      intro f g hwf hwg hf_meas hg_meas
      refine ((hwf.add hwg).const_mul 1).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          (h_meas_sym.add measurable_const)).aestronglyMeasurable.mul hf_meas.star).mul hg_meas
      · filter_upwards with ξ
        dsimp only [Pi.add_apply]
        rw [one_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hw_nonneg ξ), RCLike.norm_conj]
        have h1 : ‖f ξ‖ * ‖g ξ‖ ≤ ‖f ξ‖ ^ 2 + ‖g ξ‖ ^ 2 := by
          nlinarith [sq_nonneg (‖f ξ‖ - ‖g ξ‖)]
        have hw0 : 0 ≤ w ξ := hw_nonneg ξ
        calc w ξ * ‖f ξ‖ * ‖g ξ‖ = w ξ * (‖f ξ‖ * ‖g ξ‖) := by ring
          _ ≤ w ξ * (‖f ξ‖ ^ 2 + ‖g ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hw0
          _ = w ξ * ‖f ξ‖ ^ 2 + w ξ * ‖g ξ‖ ^ 2 := by ring
    have hw_cross_eval : ∀ j : ℕ,
        ∫ ξ : E, ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ) =
          ((lam j + c₀ : ℝ) : ℂ) * a j := by
      intro j
      have h_eq : (fun ξ : E ↦
          (w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ) =
          fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
            bochnerFourier u ξ +
            (c₀ : ℂ) * ⟪bochnerFourier (φ j) ξ, bochnerFourier u ξ⟫_ℂ := by
        ext ξ
        simp [w, RCLike.inner_apply, Complex.ofReal_add]
        ring
      have hint_in : Integrable (fun ξ : E ↦
          ⟪bochnerFourier (φ j) ξ, bochnerFourier u ξ⟫_ℂ) volume := by
        have h_ae : (fun ξ : E ↦ ⟪bochnerFourier (φ j) ξ, bochnerFourier u ξ⟫_ℂ) =ᵐ[volume]
            fun ξ : E ↦ ⟪((hφ_hat_mem j).toLp (bochnerFourier (φ j))) ξ,
              (hu_hat_mem.toLp (bochnerFourier u)) ξ⟫_ℂ := by
          filter_upwards [(hφ_hat_mem j).coeFn_toLp, hu_hat_mem.coeFn_toLp] with ξ h1 h2
          rw [h1, h2]
        exact (L2.integrable_inner ((hφ_hat_mem j).toLp (bochnerFourier (φ j)))
          (hu_hat_mem.toLp (bochnerFourier u))).congr h_ae.symm
      have h1 : Integrable (fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) *
          starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ) volume := by
        refine ((hw_cross_int _ _ (hw_φφ j) hw_uu (hφ_hat_mem j).aestronglyMeasurable
          hu_hat_mem.aestronglyMeasurable).norm.add (hint_in.norm.const_mul c₀)).mono' ?_ ?_
        · exact ((Complex.continuous_ofReal.measurable.comp h_meas_sym).aestronglyMeasurable.mul
            (hφ_hat_mem j).aestronglyMeasurable.star).mul hu_hat_mem.aestronglyMeasurable
        · filter_upwards with ξ
          rw [Pi.add_apply, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg (hw_nonneg ξ), Real.norm_eq_abs,
            RCLike.inner_apply, norm_mul, mul_comm (‖bochnerFourier u ξ‖)]
          have hsym := h_abs_sym ξ
          have hnn : 0 ≤ ‖starRingEnd ℂ (bochnerFourier (φ j) ξ)‖ * ‖bochnerFourier u ξ‖ :=
            by positivity
          nlinarith
      have h2 : Integrable (fun ξ : E ↦
          (c₀ : ℂ) * ⟪bochnerFourier (φ j) ξ, bochnerFourier u ξ⟫_ℂ) volume :=
        hint_in.const_mul (c₀ : ℂ)
      rw [h_eq, integral_add h1 h2, integral_const_mul,
        (hφ_int j).integral_inner_bochnerFourier_eq (hspec.mem_energy j).1 hu_int hmem.1]
      have h_form : ∫ ξ : E, (fracLogSymbol s ξ : ℂ) *
          starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ =
          (lam j : ℂ) * a j := by
        rw [← fracLogEnergyForm_def, hspec.weak_eigen j u hsupp hmem, ha_eq j]
      have h_in_int : Integrable (fun x : E ↦ ⟪φ j x, u x⟫_ℂ) volume := by
        have h_ae : (fun x : E ↦ ⟪φ j x, u x⟫_ℂ) =ᵐ[volume]
            fun x : E ↦ ⟪((hspec.mem_energy j).1.toLp (φ j)) x,
              (hmem.1.toLp u) x⟫_ℂ := by
          filter_upwards [(hspec.mem_energy j).1.coeFn_toLp, hmem.1.coeFn_toLp] with x h1 h2
          rw [h1, h2]
        exact (L2.integrable_inner ((hspec.mem_energy j).1.toLp (φ j))
          (hmem.1.toLp u)).congr h_ae.symm
      have h_planch_inner : ∫ x : E, ⟪φ j x, u x⟫_ℂ = a j := by
        rw [← setIntegral_univ, Measure.restrict_univ, ← integral_add_compl hΩ_meas h_in_int]
        have hcompl : ∫ x in Ωᶜ, ⟪φ j x, u x⟫_ℂ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_mem hΩ_meas.compl, ae_restrict_of_ae hsupp] with x hxΩ hsu
          simp only [mem_compl_iff] at hxΩ
          simp [hsu hxΩ]
        rw [hcompl, add_zero, ha_eq j]
        refine setIntegral_congr_fun hΩ_meas fun x _ ↦ ?_
        rw [RCLike.inner_apply, mul_comm]
      rw [h_form, h_planch_inner, Complex.ofReal_add]
      ring
    have hw_orth_eval : ∀ i j : ℕ,
        ∫ ξ : E, ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
          bochnerFourier (φ j) ξ) = if i = j then ((lam i + c₀ : ℝ) : ℂ) else 0 := by
      intro i j
      have h_eq : (fun ξ : E ↦
          (w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ) =
          fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
            bochnerFourier (φ j) ξ +
            (c₀ : ℂ) * ⟪bochnerFourier (φ i) ξ, bochnerFourier (φ j) ξ⟫_ℂ := by
        ext ξ
        simp [w, RCLike.inner_apply, Complex.ofReal_add]
        ring
      have hint_in : Integrable (fun ξ : E ↦
          ⟪bochnerFourier (φ i) ξ, bochnerFourier (φ j) ξ⟫_ℂ) volume := by
        have h_ae : (fun ξ : E ↦ ⟪bochnerFourier (φ i) ξ, bochnerFourier (φ j) ξ⟫_ℂ) =ᵐ[volume]
            fun ξ : E ↦ ⟪((hφ_hat_mem i).toLp (bochnerFourier (φ i))) ξ,
              ((hφ_hat_mem j).toLp (bochnerFourier (φ j))) ξ⟫_ℂ := by
          filter_upwards [(hφ_hat_mem i).coeFn_toLp, (hφ_hat_mem j).coeFn_toLp] with ξ h1 h2
          rw [h1, h2]
        exact (L2.integrable_inner ((hφ_hat_mem i).toLp (bochnerFourier (φ i)))
          ((hφ_hat_mem j).toLp (bochnerFourier (φ j)))).congr h_ae.symm
      have h1 : Integrable (fun ξ : E ↦ (fracLogSymbol s ξ : ℂ) *
          starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ) volume := by
        refine ((hw_cross_int _ _ (hw_φφ i) (hw_φφ j) (hφ_hat_mem i).aestronglyMeasurable
          (hφ_hat_mem j).aestronglyMeasurable).norm.add (hint_in.norm.const_mul c₀)).mono' ?_ ?_
        · exact ((Complex.continuous_ofReal.measurable.comp h_meas_sym).aestronglyMeasurable.mul
            (hφ_hat_mem i).aestronglyMeasurable.star).mul (hφ_hat_mem j).aestronglyMeasurable
        · filter_upwards with ξ
          rw [Pi.add_apply, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg (hw_nonneg ξ), Real.norm_eq_abs,
            RCLike.inner_apply, norm_mul, mul_comm (‖bochnerFourier (φ j) ξ‖)]
          have hsym := h_abs_sym ξ
          have hnn : 0 ≤ ‖starRingEnd ℂ (bochnerFourier (φ i) ξ)‖ * ‖bochnerFourier (φ j) ξ‖ :=
            by positivity
          nlinarith
      have h2 : Integrable (fun ξ : E ↦
          (c₀ : ℂ) * ⟪bochnerFourier (φ i) ξ, bochnerFourier (φ j) ξ⟫_ℂ) volume :=
        hint_in.const_mul (c₀ : ℂ)
      have h_pair_Ω : ∫ x in Ω, starRingEnd ℂ (φ i x) * φ j x = if i = j then 1 else 0 := by
        have h_in : ∫ x in Ω, starRingEnd ℂ (φ i x) * φ j x = ⟪b i, b j⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hb i, hb j] with x hbi hbj
          rw [hbi, hbj, RCLike.inner_apply, mul_comm]
        rw [h_in, orthonormal_iff_ite.mp b.orthonormal i j]
      have h_form : ∫ ξ : E, (fracLogSymbol s ξ : ℂ) *
          starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ =
          if i = j then (lam i : ℂ) else 0 := by
        rw [← fracLogEnergyForm_def, hspec.weak_eigen i (φ j) (hspec.supp_ae j)
          (hspec.mem_energy j), h_pair_Ω]
        split_ifs <;> simp
      have h_in_ij : Integrable (fun x : E ↦ ⟪φ i x, φ j x⟫_ℂ) volume := by
        have h_ae : (fun x : E ↦ ⟪φ i x, φ j x⟫_ℂ) =ᵐ[volume]
            fun x : E ↦ ⟪((hspec.mem_energy i).1.toLp (φ i)) x,
              ((hspec.mem_energy j).1.toLp (φ j)) x⟫_ℂ := by
          filter_upwards [(hspec.mem_energy i).1.coeFn_toLp,
            (hspec.mem_energy j).1.coeFn_toLp] with x h1 h2
          rw [h1, h2]
        exact (L2.integrable_inner ((hspec.mem_energy i).1.toLp (φ i))
          ((hspec.mem_energy j).1.toLp (φ j))).congr h_ae.symm
      have h_planch_inner : ∫ x : E, ⟪φ i x, φ j x⟫_ℂ = if i = j then 1 else 0 := by
        rw [← setIntegral_univ, Measure.restrict_univ, ← integral_add_compl hΩ_meas h_in_ij]
        have hcompl : ∫ x in Ωᶜ, ⟪φ i x, φ j x⟫_ℂ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_mem hΩ_meas.compl,
            ae_restrict_of_ae (hspec.supp_ae j)] with x hxΩ hsj
          simp only [mem_compl_iff] at hxΩ
          simp [hsj hxΩ]
        rw [hcompl, add_zero, ← h_pair_Ω]
        refine setIntegral_congr_fun hΩ_meas fun x _ ↦ ?_
        rw [RCLike.inner_apply, mul_comm]
      rw [h_eq, integral_add h1 h2, integral_const_mul,
        (hφ_int i).integral_inner_bochnerFourier_eq (hspec.mem_energy i).1
          (hφ_int j) (hspec.mem_energy j).1, h_form, h_planch_inner]
      split_ifs with hij
      · subst hij; simp [Complex.ofReal_add]
      · simp
    let S : E → ℂ := fun ξ ↦ ∑ j ∈ Finset.range N, a j * bochnerFourier (φ j) ξ
    have hS_aemeas : AEStronglyMeasurable S volume := by
      unfold S
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun j _ ↦ ?_
      exact aestronglyMeasurable_const.mul (hφ_hat_mem j).aestronglyMeasurable
    have hw_S : Integrable (fun ξ : E ↦ w ξ * ‖S ξ‖ ^ 2) volume := by
      have h_bound : ∀ ξ : E, w ξ * ‖S ξ‖ ^ 2 ≤
          (N : ℝ) * ∑ j ∈ Finset.range N, ‖a j‖ ^ 2 * (w ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2) := by
        intro ξ
        have h1 : ‖S ξ‖ ^ 2 ≤ (N : ℝ) * ∑ j ∈ Finset.range N,
            ‖a j * bochnerFourier (φ j) ξ‖ ^ 2 := by
          have := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range N)
            (fun j ↦ a j * bochnerFourier (φ j) ξ)
          rw [Finset.card_range] at this
          exact this
        have hw0 : 0 ≤ w ξ := hw_nonneg ξ
        calc w ξ * ‖S ξ‖ ^ 2
            ≤ w ξ * ((N : ℝ) * ∑ j ∈ Finset.range N, ‖a j * bochnerFourier (φ j) ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hw0
          _ = (N : ℝ) * ∑ j ∈ Finset.range N,
                ‖a j‖ ^ 2 * (w ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2) := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_mul, mul_pow]
              ring
      have hsum_int : Integrable (fun ξ : E ↦
          (N : ℝ) * ∑ j ∈ Finset.range N, ‖a j‖ ^ 2 * (w ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2))
          volume := by
        refine Integrable.const_mul ?_ (N : ℝ)
        induction Finset.range N using Finset.induction_on with
        | empty => simp
        | @insert m s hm ih =>
          have h_eq : (fun ξ : E ↦ ∑ j ∈ insert m s,
              ‖a j‖ ^ 2 * (w ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2)) =
              fun ξ : E ↦ ‖a m‖ ^ 2 * (w ξ * ‖bochnerFourier (φ m) ξ‖ ^ 2) +
                ∑ j ∈ s, ‖a j‖ ^ 2 * (w ξ * ‖bochnerFourier (φ j) ξ‖ ^ 2) := by
            ext ξ; exact Finset.sum_insert hm
          rw [h_eq]
          exact ((hw_φφ m).const_mul _).add ih
      refine hsum_int.mono' ?_ ?_
      · exact ((h_meas_sym.add measurable_const).aestronglyMeasurable.mul
          (hS_aemeas.norm.pow 2))
      · filter_upwards with ξ
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg ξ) (sq_nonneg _))]
        exact h_bound ξ
    have hw_v : Integrable (fun ξ : E ↦ w ξ * ‖bochnerFourier v ξ‖ ^ 2) volume := by
      have h_bound : ∀ ξ : E, w ξ * ‖bochnerFourier v ξ‖ ^ 2 ≤
          2 * (w ξ * ‖bochnerFourier u ξ‖ ^ 2) + 2 * (w ξ * ‖S ξ‖ ^ 2) := by
        intro ξ
        rw [hv_hat ξ]
        have h1 : ‖bochnerFourier u ξ - S ξ‖ ^ 2 ≤
            2 * ‖bochnerFourier u ξ‖ ^ 2 + 2 * ‖S ξ‖ ^ 2 := by
          have := norm_sub_le (bochnerFourier u ξ) (S ξ)
          nlinarith [norm_nonneg (bochnerFourier u ξ), norm_nonneg (S ξ),
            norm_nonneg (bochnerFourier u ξ - S ξ),
            sq_nonneg (‖bochnerFourier u ξ‖ - ‖S ξ‖)]
        have hw0 : 0 ≤ w ξ := hw_nonneg ξ
        calc w ξ * ‖bochnerFourier u ξ - S ξ‖ ^ 2
            ≤ w ξ * (2 * ‖bochnerFourier u ξ‖ ^ 2 + 2 * ‖S ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hw0
          _ = 2 * (w ξ * ‖bochnerFourier u ξ‖ ^ 2) + 2 * (w ξ * ‖S ξ‖ ^ 2) := by ring
      refine ((hw_uu.const_mul 2).add (hw_S.const_mul 2)).mono' ?_ ?_
      · have hv_aemeas : AEStronglyMeasurable (bochnerFourier v) volume := by
          have h1 : bochnerFourier v = fun ξ ↦ bochnerFourier u ξ - S ξ := funext hv_hat
          rw [h1]
          exact hu_hat_mem.aestronglyMeasurable.sub hS_aemeas
        exact ((h_meas_sym.add measurable_const).aestronglyMeasurable.mul
          (hv_aemeas.norm.pow 2))
      · filter_upwards with ξ
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg ξ) (sq_nonneg _))]
        exact h_bound ξ
    have h_v_nonneg : 0 ≤ ∫ ξ : E, w ξ * ‖bochnerFourier v ξ‖ ^ 2 :=
      integral_nonneg fun ξ ↦ mul_nonneg (hw_nonneg ξ) (sq_nonneg _)
    have h_cross_S : (∫ ξ : E, (w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ) =
        ∑ j ∈ Finset.range N, ((lam j + c₀ : ℝ) : ℂ) * ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
      have h_eq : (fun ξ : E ↦ (w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ) =
          fun ξ : E ↦ ∑ j ∈ Finset.range N,
            starRingEnd ℂ (a j) * ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) *
              bochnerFourier u ξ) := by
        ext ξ
        dsimp [S]
        rw [map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        ring
      have h_int_sum : ∀ s : Finset ℕ,
          ∫ ξ : E, ∑ j ∈ s, starRingEnd ℂ (a j) *
            ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ) =
          ∑ j ∈ s, starRingEnd ℂ (a j) *
            ∫ ξ : E, (w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert m s hm ih =>
          have h1 : (fun ξ : E ↦ ∑ j ∈ insert m s, starRingEnd ℂ (a j) *
              ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ)) =
              fun ξ : E ↦ starRingEnd ℂ (a m) *
                ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ m) ξ) * bochnerFourier u ξ) +
                ∑ j ∈ s, starRingEnd ℂ (a j) *
                  ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ) := by
            ext ξ; exact Finset.sum_insert hm
          have hm_int := (hw_cross_int _ _ (hw_φφ m) hw_uu (hφ_hat_mem m).aestronglyMeasurable
            hu_hat_mem.aestronglyMeasurable).const_mul (starRingEnd ℂ (a m))
          have hs_int := integrable_finset_sum_fun s
            (fun j ξ ↦ starRingEnd ℂ (a j) *
              ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ j) ξ) * bochnerFourier u ξ))
            fun j _ ↦ (hw_cross_int _ _ (hw_φφ j) hw_uu (hφ_hat_mem j).aestronglyMeasurable
              hu_hat_mem.aestronglyMeasurable).const_mul _
          rw [h1, integral_add hm_int hs_int, integral_const_mul, ih, Finset.sum_insert hm]
      rw [h_eq, h_int_sum (Finset.range N)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw_cross_eval j, ← mul_assoc, mul_comm (starRingEnd ℂ (a j)), mul_assoc,
        mul_comm (starRingEnd ℂ (a j)), Complex.mul_conj']
      push_cast
      ring
    have h_diag_S : ∫ ξ : E, w ξ * ‖S ξ‖ ^ 2 =
        ∑ j ∈ Finset.range N, (lam j + c₀) * ‖a j‖ ^ 2 := by
      have hC : (((∫ ξ : E, w ξ * ‖S ξ‖ ^ 2) : ℝ) : ℂ) =
          ∫ ξ : E, ((w ξ * ‖S ξ‖ ^ 2 : ℝ) : ℂ) := (integral_ofReal).symm
      have h_eq : (fun ξ : E ↦ ((w ξ * ‖S ξ‖ ^ 2 : ℝ) : ℂ)) =
          fun ξ : E ↦ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            starRingEnd ℂ (a i) * a j *
              ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ) := by
        ext ξ
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (S ξ)]
        dsimp [S]
        rw [map_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        ring
      have h_int_pair : ∀ (i j : ℕ), Integrable (fun ξ : E ↦ starRingEnd ℂ (a i) * a j *
          ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ))
          volume := fun i j ↦
        (hw_cross_int _ _ (hw_φφ i) (hw_φφ j) (hφ_hat_mem i).aestronglyMeasurable
          (hφ_hat_mem j).aestronglyMeasurable).const_mul _
      have h_int_inner : ∀ (i : ℕ) (s : Finset ℕ),
          Integrable (fun ξ : E ↦ ∑ j ∈ s, starRingEnd ℂ (a i) * a j *
            ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ))
            volume := fun i s ↦
        integrable_finset_sum_fun s _ fun j _ ↦ h_int_pair i j
      have h_swap_outer : ∀ s : Finset ℕ,
          ∫ ξ : E, ∑ i ∈ s, ∑ j ∈ Finset.range N, starRingEnd ℂ (a i) * a j *
            ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ) =
          ∑ i ∈ s, ∫ ξ : E, ∑ j ∈ Finset.range N, starRingEnd ℂ (a i) * a j *
            ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert m s hm ih =>
          have h1 : (fun ξ : E ↦ ∑ i ∈ insert m s, ∑ j ∈ Finset.range N, starRingEnd ℂ (a i) * a j *
              ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ)) =
              fun ξ : E ↦ (∑ j ∈ Finset.range N, starRingEnd ℂ (a m) * a j *
                ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ m) ξ) * bochnerFourier (φ j) ξ)) +
                ∑ i ∈ s, ∑ j ∈ Finset.range N, starRingEnd ℂ (a i) * a j *
                  ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                    bochnerFourier (φ j) ξ) := by
            ext ξ; exact Finset.sum_insert hm
          have hs_outer := integrable_finset_sum_fun s
            (fun i ξ ↦ ∑ j ∈ Finset.range N, starRingEnd ℂ (a i) * a j *
              ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ))
            fun i _ ↦ h_int_inner i (Finset.range N)
          rw [h1, integral_add (h_int_inner m (Finset.range N)) hs_outer, ih, Finset.sum_insert hm]
      have h_swap_inner : ∀ (i : ℕ) (s : Finset ℕ),
          ∫ ξ : E, ∑ j ∈ s, starRingEnd ℂ (a i) * a j *
            ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ) =
          ∑ j ∈ s, starRingEnd ℂ (a i) * a j *
            ∫ ξ : E, (w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
              bochnerFourier (φ j) ξ := by
        intro i s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert m s hm ih =>
          have h1 : (fun ξ : E ↦ ∑ j ∈ insert m s, starRingEnd ℂ (a i) * a j *
              ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ j) ξ)) =
              fun ξ : E ↦ starRingEnd ℂ (a i) * a m *
                ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) * bochnerFourier (φ m) ξ) +
                ∑ j ∈ s, starRingEnd ℂ (a i) * a j *
                  ((w ξ : ℂ) * starRingEnd ℂ (bochnerFourier (φ i) ξ) *
                    bochnerFourier (φ j) ξ) := by
            ext ξ; exact Finset.sum_insert hm
          rw [h1, integral_add (h_int_pair i m) (h_int_inner i s), integral_const_mul, ih,
            Finset.sum_insert hm]
      have h_eval_C : (((∫ ξ : E, w ξ * ‖S ξ‖ ^ 2) : ℝ) : ℂ) =
          ∑ j ∈ Finset.range N, (((lam j + c₀) * ‖a j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hC, h_eq, h_swap_outer (Finset.range N)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [h_swap_inner i (Finset.range N)]
        simp only [hw_orth_eval, mul_ite, mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte]
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (a i)]
        ring
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h_eval_C)
    have h_expand_v : ∫ ξ : E, w ξ * ‖bochnerFourier v ξ‖ ^ 2 =
        (∫ ξ : E, w ξ * ‖bochnerFourier u ξ‖ ^ 2) -
          2 * (∫ ξ : E, (w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ).re +
          ∫ ξ : E, w ξ * ‖S ξ‖ ^ 2 := by
      have h_pt : ∀ ξ : E, w ξ * ‖bochnerFourier v ξ‖ ^ 2 =
          w ξ * ‖bochnerFourier u ξ‖ ^ 2 -
            2 * ((w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ).re +
            w ξ * ‖S ξ‖ ^ 2 := by
        intro ξ
        rw [hv_hat ξ, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
        have hre_id : ((w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ).re =
            w ξ * (bochnerFourier u ξ * starRingEnd ℂ (S ξ)).re := by
          have : (w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ =
              (w ξ : ℂ) * (bochnerFourier u ξ * starRingEnd ℂ (S ξ)) := by ring
          rw [this, Complex.re_ofReal_mul]
        rw [hre_id]
        ring
      have h_cross_int_S : Integrable (fun ξ : E ↦
          (w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ) volume :=
        hw_cross_int _ _ hw_S hw_uu hS_aemeas hu_hat_mem.aestronglyMeasurable
      have h_eq_fn : (fun ξ : E ↦ w ξ * ‖bochnerFourier v ξ‖ ^ 2) =
          ((fun ξ : E ↦ w ξ * ‖bochnerFourier u ξ‖ ^ 2) -
            fun ξ : E ↦ 2 * Complex.reCLM ((w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ)) +
            fun ξ : E ↦ w ξ * ‖S ξ‖ ^ 2 := by
        ext ξ; exact h_pt ξ
      rw [h_eq_fn]
      exact (integral_add (hw_uu.sub ((Complex.reCLM.integrable_comp h_cross_int_S).const_mul 2))
        hw_S).trans (by
          dsimp only [Pi.sub_apply]
          rw [integral_sub hw_uu ((Complex.reCLM.integrable_comp h_cross_int_S).const_mul 2),
            integral_const_mul, Complex.reCLM.integral_comp_comm h_cross_int_S]
          rfl)
    have h_uu_eval : ∫ ξ : E, w ξ * ‖bochnerFourier u ξ‖ ^ 2 =
        (fracLogEnergyForm s u u).re + c₀ * ∫ x in Ω, ‖u x‖ ^ 2 := by
      have hu2 : Integrable (fun ξ : E ↦ ‖bochnerFourier u ξ‖ ^ 2) volume := by
        simpa using hu_hat_mem.integrable_norm_rpow (by norm_num) (by norm_num)
      have h_eq : (fun ξ : E ↦ w ξ * ‖bochnerFourier u ξ‖ ^ 2) =
          fun ξ : E ↦ fracLogSymbol s ξ * ‖bochnerFourier u ξ‖ ^ 2 +
            c₀ * ‖bochnerFourier u ξ‖ ^ 2 := by
        ext ξ; dsimp [w]; ring
      rw [h_eq, integral_add hmem.2 (hu2.const_mul c₀), integral_const_mul,
        re_fracLogEnergyForm_self, hu_planch]
    have h_cross_re : (∫ ξ : E, (w ξ : ℂ) * starRingEnd ℂ (S ξ) * bochnerFourier u ξ).re =
        ∑ j ∈ Finset.range N, (lam j + c₀) * ‖a j‖ ^ 2 := by
      rw [h_cross_S]
      have : (∑ j ∈ Finset.range N, ((lam j + c₀ : ℝ) : ℂ) * ((‖a j‖ ^ 2 : ℝ) : ℂ)) =
          ((∑ j ∈ Finset.range N, (lam j + c₀) * ‖a j‖ ^ 2 : ℝ) : ℂ) := by
        simp [Complex.ofReal_sum, Complex.ofReal_mul]
      rw [this, Complex.ofReal_re]
    rw [h_expand_v, h_uu_eval, h_cross_re, h_diag_S] at h_v_nonneg
    have h_sum_split : ∑ j ∈ Finset.range N, (lam j + c₀) * ‖a j‖ ^ 2 =
        ∑ j ∈ Finset.range N, (lam k + c₀) * ‖a j‖ ^ 2 +
          ∑ j ∈ Finset.range N, (lam j - lam k) * ‖a j‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h_diff_nonneg : 0 ≤ ∑ j ∈ Finset.range N, (lam j - lam k) * ‖a j‖ ^ 2 := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hjk : j < k
      · simp [ha_zero j hjk]
      · push Not at hjk
        exact mul_nonneg (sub_nonneg.mpr (hspec.monotone hjk)) (sq_nonneg _)
    rw [← Finset.mul_sum] at h_sum_split
    linarith
  have hlim_lhs : Tendsto (fun N : ℕ ↦ (lam k + c₀) * ∑ j ∈ Finset.range N, ‖a j‖ ^ 2)
      atTop (𝓝 ((lam k + c₀) * ∫ x in Ω, ‖u x‖ ^ 2)) :=
    tendsto_const_nhds.mul hsum_tendsto
  have hlim_le : (lam k + c₀) * ∫ x in Ω, ‖u x‖ ^ 2 ≤
      (fracLogEnergyForm s u u).re + c₀ * ∫ x in Ω, ‖u x‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto hlim_lhs tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    exact h_quad_bound N hN
  linarith

end RayleighRitz

end Papers.arxiv_2603_14250
