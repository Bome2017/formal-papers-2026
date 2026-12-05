module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Zhou, "Spectrality of convolution and
   product measures: a block decomposition approach", arXiv:2610.33987,
   https://arxiv.org/abs/2610.33987. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_33987/README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2610_33987.Convolution

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One-Dimensional Unit-Interval Convolutions and Higher-Dimensional Counterexample

Formalizes Corollary 2.7 and the subsequent higher-dimensional remark
(lines 661–692) of Ting Zhou, *Spectrality of convolution and product measures: a block
decomposition approach* (`arXiv:2610.33987`).

## Main declarations

* `Papers.arxiv_2610_33987.cor2_7`: complete characterization of spectrality for
  $L_{[0,1]} * \nu$ on $\mathbb{R}$, showing that $\nu$ must be spectral and supported in a
  shifted integer lattice $a + \mathbb{Z}$, in which case $\nu$ is the uniform probability measure
  on a nonempty finite subset $a + B \subset a + \mathbb{Z}$, and $\Gamma + \mathbb{Z}$ is a
  spectrum of $L_{[0,1]} * \nu$ whenever $\Gamma$ is a spectrum of $\nu$.
* `Papers.arxiv_2610_33987.rem_cor2_7_higher_dim`: for every $d \ge 2$, the two-point measure
  $\nu = \frac{1}{2}(\delta_0 + \delta_v)$ with $v = (1, 1/2, 0, \dots, 0)$ yields a spectral
  convolution $L_{[0,1]^d} * \nu$ with spectrum $(\frac{1}{2}\mathbb{Z}) \times \mathbb{Z}^{d-1}$
  even though $\mathrm{supp}\,\nu$ is not contained in any translate of $\mathbb{Z}^d$.

## Source correspondence

* Source: `Spectrality_of_convolution_and_product_measures_a_block_decomposition_approach.tex`
  * Corollary 2.7: `cor2_7`.
  * Remark after Corollary 2.7 (lines 683–692): `rem_cor2_7_higher_dim`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Convolution ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate Pointwise

namespace Papers.arxiv_2610_33987

/-! ### Unit-interval Fourier zero set and Corollary 2.7 -/

section Corollary27

private def unitBoxInt (a b u : ℝ) : ℂ :=
  ∫ t in a..b, Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)

private lemma unitBoxInt_eq_div (a b : ℝ) {u : ℝ} (hu : u ≠ 0) :
    unitBoxInt a b u = (Complex.exp (-(2 * Real.pi * u * b : ℝ) * Complex.I) -
      Complex.exp (-(2 * Real.pi * u * a : ℝ) * Complex.I)) /
      (-(2 * Real.pi * u : ℝ) * Complex.I) := by
  let c : ℂ := -(2 * Real.pi * u : ℝ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu))) Complex.I_ne_zero
  have harg : ∀ t : ℝ, c * (t : ℂ) = -(2 * Real.pi * u * t : ℝ) * Complex.I := fun t ↦ by
    dsimp only [c]; push_cast; ring
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
      (Complex.exp (-(2 * Real.pi * u * x : ℝ) * Complex.I)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [mul_one, mul_div_cancel_right₀ _ hc, harg x] using h1.cexp.div_const c
  rw [unitBoxInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b), sub_div, harg b, harg a]

private lemma unitBoxInt_zero_one_eq_zero_iff {u : ℝ} (hu : u ≠ 0) :
    unitBoxInt 0 1 u = 0 ↔ ∃ k : ℤ, u = (k : ℝ) := by
  have hc : -(2 * Real.pi * u : ℝ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu))) Complex.I_ne_zero
  rw [unitBoxInt_eq_div 0 1 hu, div_eq_zero_iff]
  simp only [hc, or_false, mul_one, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, sub_eq_zero, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    push_cast at hm
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hre := congrArg Complex.re (mul_right_cancel₀ hpi
      (by linear_combination hm :
        (-(u : ℂ)) * ((2 * Real.pi : ℂ) * Complex.I) = (m : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)))
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.intCast_re] at hre
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by push_cast; ring⟩

private lemma isCompact_support_restrict_unitCube (d : ℕ) :
    IsCompact ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d)).support := by
  refine (isCompact_unitCubeIcc d).of_isClosed_subset Measure.isClosed_support fun x hx ↦ ?_
  by_contra hnx
  have h0 : ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d))
      (unitCubeIcc d)ᶜ = 0 := by
    rw [Measure.restrict_apply ((isClosed_unitCubeIcc d).isOpen_compl.measurableSet)]
    simp
  have hpos := (Measure.mem_support_iff_forall x).mp hx (unitCubeIcc d)ᶜ
    ((isClosed_unitCubeIcc d).isOpen_compl.mem_nhds hnx)
  exact hpos.ne' h0

private lemma fourierZeroSet_restrict_unitCube_one :
    fourierZeroSet ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1)) ∪ {0} =
      (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  ext ξ
  simp only [Set.mem_union, mem_fourierZeroSet_iff, Set.mem_singleton_iff, SetLike.mem_coe,
    mem_zLattice_iff, ← volume_restrict_unitCubeIco_eq 1, unitCubeIco_def,
    fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ zero_le_one),
    Fin.prod_univ_one]
  change unitBoxInt 0 1 (ξ 0) = 0 ∨ ξ = 0 ↔ ∃ k : Fin 1 → ℤ, zLatticeVec k = ξ
  by_cases h0 : ξ 0 = 0
  · have hξ0 : ξ = 0 := by ext i; fin_cases i; exact h0
    subst hξ0
    simp only [or_true, true_iff]
    exact ⟨0, zLatticeVec_zero 1⟩
  · have hξ_ne : ξ ≠ 0 := fun h ↦ h0 (by simp [h])
    simp only [hξ_ne, or_false, unitBoxInt_zero_one_eq_zero_iff h0]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ k, by ext i; fin_cases i; exact hk.symm⟩,
      fun ⟨k, hk⟩ ↦ ⟨k 0, by rw [← hk]; rfl⟩⟩

private lemma uniformOn_finset_eq_smul_sum_dirac_of_finset
    (A : Finset (EuclideanSpace ℝ (Fin 1))) :
    ProbabilityTheory.uniformOn (A : Set (EuclideanSpace ℝ (Fin 1))) =
      ((A.card : ℝ≥0∞)⁻¹) • ∑ a ∈ A, Measure.dirac a := by
  classical
  ext s hs
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply A.measurableSet,
    Measure.count_apply_finset, smul_apply, smul_eq_mul]
  have hsum_dirac : (∑ a ∈ A, Measure.dirac a) s = ∑ a ∈ A, Measure.dirac a s := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a B ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_dirac]
  congr 1
  have hf : ((A.filter (· ∈ s) : Finset (EuclideanSpace ℝ (Fin 1))) :
      Set (EuclideanSpace ℝ (Fin 1))) = (A : Set (EuclideanSpace ℝ (Fin 1))) ∩ s := by
    ext x; simp
  rw [← hf, Measure.count_apply_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    by_cases ha : a ∈ s <;> simp [Measure.dirac_apply' _ hs, ha]

private lemma uniform_discrete_vadd_zLattice_one (a : EuclideanSpace ℝ (Fin 1)) :
    ∀ x ∈ a +ᵥ (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))),
    ∀ y ∈ a +ᵥ (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))),
      x ≠ y → 1 ≤ dist x y := by
  rintro x ⟨_, ⟨kx, rfl⟩, rfl⟩ y ⟨_, ⟨ky, rfl⟩, rfl⟩ hne
  change 1 ≤ dist (a + zLatticeVec kx) (a + zLatticeVec ky)
  rw [dist_add_left, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [PiLp.sub_apply, zLatticeVec_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hk_ne : kx 0 ≠ ky 0 := fun h ↦ hne (by
    congr 1; ext i; fin_cases i; simp [zLatticeVec_apply, h])
  have habs : (1 : ℤ) ≤ |kx 0 - ky 0| := Int.one_le_abs (sub_ne_zero.mpr hk_ne)
  exact_mod_cast habs

private lemma exists_finset_uniform_of_isSpectralPair_of_subset_vadd_zLattice_one
    {ν : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure ν]
    {Γ : Set (EuclideanSpace ℝ (Fin 1))} (hΓ : IsSpectralPair ν Γ)
    {a : EuclideanSpace ℝ (Fin 1)}
    (ha : ν.support ⊆ a +ᵥ (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1)))) :
    ∃ B : Finset (Fin 1 → ℤ), B.Nonempty ∧
      ν = ((B.card : ℝ≥0∞)⁻¹) • ∑ b ∈ B, Measure.dirac (a + zLatticeVec b) ∧
      ν = ProbabilityTheory.uniformOn
        (B.image (fun b ↦ a + zLatticeVec b) : Set (EuclideanSpace ℝ (Fin 1))) := by
  classical
  obtain ⟨hb, hb_eq⟩ := (isSpectralPair_iff_exists_hilbertBasis ν Γ).mp hΓ
  have hball_eq : ∀ x ∈ ν.support, Metric.ball x 1 ∩ ν.support = {x} := by
    intro x hx
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun ⟨hdist, hy⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by simp, hx⟩⟩
    by_contra hne
    linarith [uniform_discrete_vadd_zLattice_one a y (ha hy) x (ha hx) hne]
  have hpoint_pos : ∀ x ∈ ν.support, 0 < ν.real {x} := by
    intro x hx
    have hball_pos : 0 < ν (Metric.ball x 1) :=
      (Measure.mem_support_iff_forall x).mp hx _ (Metric.isOpen_ball.mem_nhds (by simp))
    have hball_meas : ν (Metric.ball x 1) = ν {x} := by
      rw [← measure_inter_add_sdiff (Metric.ball x 1)
          (Measure.isClosed_support (μ := ν)).measurableSet,
        hball_eq x hx,
        measure_mono_null (Set.sdiff_subset_compl _ _)
          (Measure.measure_compl_support (μ := ν)), add_zero]
    rw [hball_meas] at hball_pos
    exact ENNReal.toReal_pos hball_pos.ne' (measure_ne_top ν {x})
  have hpoint_val : ∀ x ∈ ν.support, ν.real {x} = (Nat.card Γ : ℝ)⁻¹ := by
    intro x hx
    set p : ℝ := ν.real {x}
    have hp_pos : 0 < p := hpoint_pos x hx
    let f : EuclideanSpace ℝ (Fin 1) → ℂ := Set.indicator {x} (fun _ ↦ (1 : ℂ))
    have hf_mem : MemLp f 2 ν := MemLp.of_bound
      ((measurable_const.indicator (measurableSet_singleton x)).aestronglyMeasurable) 1
      (ae_of_all ν fun y ↦ by by_cases hyx : y = x <;> simp [f, hyx])
    let F : Lp ℂ 2 ν := hf_mem.toLp f
    have hF_norm : ‖F‖ ^ 2 = p := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      have hcongr : (fun y ↦ ⟪(F : EuclideanSpace ℝ (Fin 1) → ℂ) y,
          (F : EuclideanSpace ℝ (Fin 1) → ℂ) y⟫_ℂ) =ᵐ[ν] f := by
        filter_upwards [MemLp.coeFn_toLp hf_mem] with y hy
        rw [hy, RCLike.inner_apply]
        by_cases hyx : y = x <;> simp [f, hyx]
      rw [integral_congr_ae hcongr, integral_indicator_const (1 : ℂ) (measurableSet_singleton x)]
      simp [p]
    have hF_coeff : ∀ γ : Γ, ‖⟪hb γ, F⟫_ℂ‖ ^ 2 = p ^ 2 := by
      intro γ
      rw [hb_eq γ, L2.inner_def]
      have hcongr : (fun y ↦ ⟪(expCharLp ν γ.1 : EuclideanSpace ℝ (Fin 1) → ℂ) y,
          (F : EuclideanSpace ℝ (Fin 1) → ℂ) y⟫_ℂ) =ᵐ[ν]
          Set.indicator {x} (fun y ↦ star (expChar γ.1 y)) := by
        filter_upwards [expCharLp_ae_eq ν γ.1, MemLp.coeFn_toLp hf_mem] with y h1 h2
        rw [h1, h2, RCLike.inner_apply, mul_comm, ← Complex.star_def]
        by_cases hyx : y = x <;> simp [f, hyx]
      rw [integral_congr_ae hcongr, integral_indicator (measurableSet_singleton x),
        integral_singleton, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hp_pos.le, norm_star, norm_expChar, mul_one]
    have hparseval := Complex.reCLM.hasSum (hb.hasSum_inner_mul_inner F F)
    have hterm : ∀ γ : Γ, (⟪F, hb γ⟫_ℂ * ⟪hb γ, F⟫_ℂ).re = p ^ 2 := fun γ ↦ by
      rw [← inner_conj_symm F (hb γ), mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, hF_coeff γ]
    have hself : (⟪F, F⟫_ℂ).re = p := by
      rwa [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hF_norm
    simp only [Complex.reCLM_apply, hterm, hself] at hparseval
    have hfin_Γ : Finite Γ := by
      by_contra hinf
      have : Infinite Γ := not_finite_iff_infinite.mp hinf
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Γ (Nat.ceil (p / p ^ 2) + 1)
      have hle := sum_le_hasSum s (fun _ _ ↦ sq_nonneg p) hparseval
      rw [Finset.sum_const, hs, nsmul_eq_mul] at hle
      have hceil : p / p ^ 2 ≤ (Nat.ceil (p / p ^ 2) : ℝ) := Nat.le_ceil _
      have hpos2 : 0 < p ^ 2 := sq_pos_of_pos hp_pos
      have hgt : p < ((Nat.ceil (p / p ^ 2) + 1 : ℕ) : ℝ) * p ^ 2 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        nlinarith [(div_le_iff₀ hpos2).mp hceil]
      linarith
    have : Fintype Γ := Fintype.ofFinite Γ
    have hsum_eq := hparseval.tsum_eq
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      nsmul_eq_mul] at hsum_eq
    have h1 : (Nat.card Γ : ℝ) * p = 1 := by
      apply mul_right_cancel₀ hp_pos.ne'
      linarith [show (Nat.card Γ : ℝ) * p * p = (Nat.card Γ : ℝ) * p ^ 2 by ring]
    exact eq_inv_of_mul_eq_one_right h1
  have hsupp_ne : ν.support.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have h0 := Measure.measure_compl_support (μ := ν)
    rw [hemp, compl_empty, measure_univ] at h0
    exact zero_ne_one h0.symm
  obtain ⟨x₀, hx₀⟩ := hsupp_ne
  have hN_pos : 0 < (Nat.card Γ : ℝ) := by
    have hp0 := hpoint_pos x₀ hx₀
    rw [hpoint_val x₀ hx₀] at hp0
    exact inv_pos.mp hp0
  have hsupp_fin : ν.support.Finite := by
    by_contra hinf
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.card Γ + 1)
    have hT₀_meas : ν.real (T₀ : Set (EuclideanSpace ℝ (Fin 1))) =
        ∑ x ∈ T₀, ν.real {x} := by
      have hbi : (T₀ : Set (EuclideanSpace ℝ (Fin 1))) = ⋃ x ∈ T₀, ({x} : Set _) := by
        ext y; simp
      rw [hbi, measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _)]
    have hsum_T₀ : (∑ x ∈ T₀, ν.real {x}) = ((Nat.card Γ + 1 : ℕ) : ℝ) * (Nat.card Γ : ℝ)⁻¹ := by
      rw [Finset.sum_congr rfl fun x hx ↦ hpoint_val x (hT₀_sub hx), Finset.sum_const,
        hT₀_card, nsmul_eq_mul]
    have hle1 : ν.real (T₀ : Set (EuclideanSpace ℝ (Fin 1))) ≤ 1 := by
      have hsub := measureReal_mono (μ := ν) (Set.subset_univ (T₀ : Set (EuclideanSpace ℝ (Fin 1))))
      simpa [measureReal_def] using hsub
    have hgt1 : (1 : ℝ) < ((Nat.card Γ + 1 : ℕ) : ℝ) * (Nat.card Γ : ℝ)⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, mul_inv_cancel₀ hN_pos.ne']
      linarith [inv_pos.mpr hN_pos]
    linarith
  let S : Finset (EuclideanSpace ℝ (Fin 1)) := hsupp_fin.toFinset
  have hinj_shift : Set.InjOn (fun k : Fin 1 → ℤ ↦ a + zLatticeVec k)
      ↑(Set.univ : Set (Fin 1 → ℤ)) := fun _ _ _ _ h ↦
    zLatticeVec_injective 1 (add_left_cancel h)
  let B : Finset (Fin 1 → ℤ) :=
    S.preimage (fun k ↦ a + zLatticeVec k) (hinj_shift.mono (Set.subset_univ _))
  have hB_img : B.image (fun b ↦ a + zLatticeVec b) = S := by
    ext x
    simp only [B, S, Finset.mem_image, Finset.mem_preimage, Set.Finite.mem_toFinset]
    refine ⟨by rintro ⟨b, hb, rfl⟩; exact hb, fun hx ↦ ?_⟩
    obtain ⟨_, ⟨k, rfl⟩, hkx⟩ := ha hx
    dsimp only at hkx
    rw [vadd_eq_add] at hkx
    exact ⟨k, hkx ▸ hx, hkx⟩
  have hB_ne : B.Nonempty := by
    have hS_ne : S.Nonempty := ⟨x₀, hsupp_fin.mem_toFinset.mpr hx₀⟩
    rwa [← hB_img, Finset.image_nonempty] at hS_ne
  have hB_card_eq : (B.card : ℝ) = (Nat.card Γ : ℝ) := by
    have huniv : ν.real (S : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
      have hS_eq : (S : Set (EuclideanSpace ℝ (Fin 1))) = ν.support := hsupp_fin.coe_toFinset
      have h1 : ν ν.support + ν ν.supportᶜ = ν Set.univ :=
        measure_add_measure_compl Measure.isClosed_support.measurableSet
      rw [Measure.measure_compl_support (μ := ν), add_zero, measure_univ] at h1
      rw [hS_eq, measureReal_def, h1, ENNReal.toReal_one]
    have hbi : (S : Set (EuclideanSpace ℝ (Fin 1))) = ⋃ x ∈ S, ({x} : Set _) := by
      ext y; simp
    rw [hbi, measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)] at huniv
    rw [Finset.sum_congr rfl fun x hx ↦
      hpoint_val x (hsupp_fin.mem_toFinset.mp hx), Finset.sum_const, nsmul_eq_mul] at huniv
    change (S.card : ℝ) * (Nat.card Γ : ℝ)⁻¹ = 1 at huniv
    rw [← hB_img, Finset.card_image_of_injective _ (fun _ _ h ↦
      zLatticeVec_injective 1 (add_left_cancel h))] at huniv
    exact (mul_inv_eq_iff_eq_mul₀ hN_pos.ne').mp huniv |>.trans (one_mul _)
  have hν_eq : ν = ((B.card : ℝ≥0∞)⁻¹) • ∑ b ∈ B, Measure.dirac (a + zLatticeVec b) := by
    ext E hE
    have hE_split : ν E = ν (E ∩ ν.support) := by
      rw [← measure_inter_add_sdiff E (Measure.isClosed_support (μ := ν)).measurableSet,
        measure_mono_null (Set.sdiff_subset_compl _ _)
          (Measure.measure_compl_support (μ := ν)), add_zero]
    have hS_eq : (S : Set (EuclideanSpace ℝ (Fin 1))) = ν.support := hsupp_fin.coe_toFinset
    have hES_eq : E ∩ ν.support =
        ((S.filter (· ∈ E) : Finset (EuclideanSpace ℝ (Fin 1))) :
          Set (EuclideanSpace ℝ (Fin 1))) := by
      ext y; simp [← hS_eq, and_comm]
    have hbi : ((S.filter (· ∈ E) : Finset _) : Set (EuclideanSpace ℝ (Fin 1))) =
        ⋃ x ∈ S.filter (· ∈ E), ({x} : Set _) := by
      ext y; simp
    have hreal_E : ν.real E = ((S.filter (· ∈ E)).card : ℝ) * (B.card : ℝ)⁻¹ := by
      rw [measureReal_def, hE_split, hES_eq, ← measureReal_def, hbi,
        measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun _ _ ↦ measurableSet_singleton _),
        Finset.sum_congr rfl fun x hx ↦
          hpoint_val x (hsupp_fin.mem_toFinset.mp (Finset.mem_of_mem_filter x hx)),
        Finset.sum_const, nsmul_eq_mul, hB_card_eq]
    have hdirac_sum : (∑ b ∈ B, Measure.dirac (a + zLatticeVec b)) E =
        ((S.filter (· ∈ E)).card : ℝ≥0∞) := by
      have hsum_apply : (∑ b ∈ B, Measure.dirac (a + zLatticeVec b)) E =
          ∑ b ∈ B, Measure.dirac (a + zLatticeVec b) E := by
        induction B using Finset.induction_on with
        | empty => simp
        | @insert b B' hb ih => simp [Finset.sum_insert hb, ih]
      rw [hsum_apply, ← hB_img, Finset.filter_image,
        Finset.card_image_of_injective _ (fun _ _ h ↦ zLatticeVec_injective 1 (add_left_cancel h)),
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by
        by_cases hbE : a + zLatticeVec b ∈ E <;> simp [Measure.dirac_apply' _ hE, hbE]
    rw [measureReal_def] at hreal_E
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν E), hreal_E,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hB_ne.card_pos), ENNReal.ofReal_natCast,
      smul_apply, smul_eq_mul, hdirac_sum, mul_comm]
  refine ⟨B, hB_ne, hν_eq, ?_⟩
  rw [uniformOn_finset_eq_smul_sum_dirac_of_finset,
    Finset.card_image_of_injective _ (fun _ _ h ↦ zLatticeVec_injective 1 (add_left_cancel h)),
    Finset.sum_image (fun _ _ _ _ h ↦ zLatticeVec_injective 1 (add_left_cancel h)), hν_eq]

/-- **Corollary 2.7**: On $\mathbb{R}$, $L_{[0,1]} * \nu$ is spectral if and
only if $\nu$ is spectral and $\mathrm{supp}\,\nu \subset a + \mathbb{Z}$ for some
$a \in \mathbb{R}$; in this case $\nu$ is the uniform probability measure on a nonempty finite
subset $a + B \subset a + \mathbb{Z}$, and $\Gamma + \mathbb{Z}$ is a spectrum of
$L_{[0,1]} * \nu$ whenever $\Gamma$ is a spectrum of $\nu$. -/
theorem cor2_7 (ν : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure ν] :
    (IsSpectralMeasure
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1) ∗ ν) ↔
      IsSpectralMeasure ν ∧
      ∃ a : EuclideanSpace ℝ (Fin 1),
        ν.support ⊆ a +ᵥ (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1)))) ∧
    (IsSpectralMeasure
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1) ∗ ν) →
      ∃ (a : EuclideanSpace ℝ (Fin 1)) (B : Finset (Fin 1 → ℤ)),
        B.Nonempty ∧
        ν = ((B.card : ℝ≥0∞)⁻¹) • ∑ b ∈ B, Measure.dirac (a + zLatticeVec b) ∧
        ν = ProbabilityTheory.uniformOn
          (B.image (fun b ↦ a + zLatticeVec b) : Set (EuclideanSpace ℝ (Fin 1)))) ∧
    (IsSpectralMeasure
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1) ∗ ν) →
      ∀ Γ : Set (EuclideanSpace ℝ (Fin 1)), IsSpectralPair ν Γ →
        IsSpectralPair ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1) ∗ ν)
          (Set.image2 (· + ·) Γ (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (unitCubeIcc 1)
  have hμ_comp : IsCompact μ.support := isCompact_support_restrict_unitCube 1
  have hμ_Z : fourierZeroSet μ ∪ {0} = (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    fourierZeroSet_restrict_unitCube_one
  have hμ_spec : IsSpectralPair μ (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [zLattice_def 1]; exact isSpectralPair_restrict_unitCube 1
  have hiff : IsSpectralMeasure (μ ∗ ν) ↔
      IsSpectralMeasure ν ∧
      ∃ a : EuclideanSpace ℝ (Fin 1),
        ν.support ⊆ a +ᵥ (zLattice 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [thm2_4_iff μ hμ_comp ν (zLattice 1) hμ_Z, annihilatorSubgroup_zLattice 1]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hμ_spec, h⟩⟩
  refine ⟨hiff, fun hspec ↦ ?_, fun hspec Γ hΓ ↦ ?_⟩
  · obtain ⟨⟨Γ, hΓ⟩, a, ha⟩ := hiff.mp hspec
    obtain ⟨B, hB_ne, hν1, hν2⟩ :=
      exists_finset_uniform_of_isSpectralPair_of_subset_vadd_zLattice_one hΓ ha
    exact ⟨a, B, hB_ne, hν1, hν2⟩
  · obtain ⟨_, a, ha⟩ := hiff.mp hspec
    exact thm2_4_add_spectrum μ ν (zLattice 1) hμ_spec
      (by rw [annihilatorSubgroup_zLattice 1]; exact ⟨a, ha⟩) hΓ

end Corollary27

/-! ### Higher-dimensional remark after Corollary 2.7 -/

section RemarkHigherDim

private lemma ennreal_tsum_unitBoxInt_sq (r : ℝ) :
    (∑' n : ℤ, ENNReal.ofReal (‖unitBoxInt 0 1 (r + (n : ℝ))‖ ^ 2)) = 1 := by
  let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have hspec1_orig :=
    ((lem2_2_ii ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))
      (Set.range (zLatticeVec (d := 1)))).mp (isSpectralPair_restrict_unitCube 1)) ξ
  have hspec1 := hspec1_orig
  let e := Equiv.ofInjective _ (zLatticeVec_injective 1)
  rw [spectralSum_def, ← Equiv.tsum_eq e
    (fun x : Set.range (zLatticeVec (d := 1)) ↦
      ‖fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))
        (ξ + x.1)‖ ^ 2)] at hspec1
  let e1 : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun n _ ↦ n
      invFun := fun k ↦ k 0
      left_inv := fun _ ↦ rfl
      right_inv := fun k ↦ by ext i; fin_cases i; rfl }
  rw [← Equiv.tsum_eq e1
    (fun k : Fin 1 → ℤ ↦
      ‖fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))
        (ξ + (e k).1)‖ ^ 2)] at hspec1
  have hcongr : (fun n : ℤ ↦ ‖unitBoxInt 0 1 (r + (n : ℝ))‖ ^ 2) =
      fun n : ℤ ↦
        ‖fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))
          (ξ + (e (e1 n)).1)‖ ^ 2 := by
    ext n
    change ‖unitBoxInt 0 1 (r + (n : ℝ))‖ ^ 2 =
      ‖fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIcc 1))
        (ξ + zLatticeVec (e1 n))‖ ^ 2
    rw [← volume_restrict_unitCubeIco_eq 1, unitCubeIco_def,
      fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ zero_le_one),
      Fin.prod_univ_one]
    rfl
  have hsumm : Summable (fun n : ℤ ↦ ‖unitBoxInt 0 1 (r + (n : ℝ))‖ ^ 2) := by
    rw [hcongr]
    exact ((summable_of_spectralSum_eq_one hspec1_orig).comp_injective e.injective).comp_injective
      e1.injective
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm, hcongr, hspec1,
    ENNReal.ofReal_one]

private lemma ennreal_tsum_fin_prod {n : ℕ} (f : Fin n → ℤ → ℝ≥0∞) :
    (∑' k : Fin n → ℤ, ∏ i : Fin n, f i (k i)) = ∏ i : Fin n, ∑' m : ℤ, f i m := by
  induction n with
  | zero => rw [tsum_fintype]; simp
  | succ n ih =>
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    rw [← Equiv.tsum_eq e (fun k : Fin (n + 1) → ℤ ↦ ∏ i : Fin (n + 1), f i (k i))]
    have hsplit : (fun p : ℤ × (Fin n → ℤ) ↦ ∏ i : Fin (n + 1), f i (e p i)) =
        fun p : ℤ × (Fin n → ℤ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      ext ⟨m, k⟩
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [hsplit, tsum_prod', Fin.prod_univ_succ, ← ih (fun i ↦ f i.succ)]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]

private lemma ennreal_tsum_fintype_prod {α : Type*} [Fintype α] (f : α → ℤ → ℝ≥0∞) :
    (∑' k : α → ℤ, ∏ i : α, f i (k i)) = ∏ i : α, ∑' m : ℤ, f i m := by
  let eqv := (Fintype.equivFin α).symm
  let e : (Fin (Fintype.card α) → ℤ) ≃ (α → ℤ) := Equiv.arrowCongr eqv (Equiv.refl ℤ)
  rw [← Equiv.tsum_eq e (fun k : α → ℤ ↦ ∏ i : α, f i (k i))]
  have hcongr : (fun k : Fin (Fintype.card α) → ℤ ↦ ∏ i : α, f i (e k i)) =
      fun k : Fin (Fintype.card α) → ℤ ↦ ∏ j : Fin (Fintype.card α), f (eqv j) (k j) := by
    ext k
    refine (Fintype.prod_equiv eqv _ _ fun j ↦ ?_).symm
    simp [e]
  rw [hcongr, ennreal_tsum_fin_prod]
  exact Fintype.prod_equiv eqv _ _ fun _ ↦ rfl

private def intParityEquiv : Bool × ℤ ≃ ℤ where
  toFun p := if p.1 then 2 * p.2 + 1 else 2 * p.2
  invFun n := (decide (n % 2 ≠ 0), n / 2)
  left_inv := by rintro ⟨b, m⟩; cases b <;> simp; omega
  right_inv n := by
    dsimp only
    split_ifs with h <;> simp only [decide_eq_true_eq] at h
    all_goals omega

private def splitCoordEquiv {d : ℕ} (j₀ : Fin d) :
    (Bool × ℤ) × ({j : Fin d // j ≠ j₀} → ℤ) ≃ (Fin d → ℤ) where
  toFun p j := if h : j = j₀ then intParityEquiv p.1 else p.2 ⟨j, h⟩
  invFun k := (intParityEquiv.symm (k j₀), fun j ↦ k j.1)
  left_inv := by
    rintro ⟨p, k'⟩
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp
    · simp [j.2]
  right_inv k := by
    ext j
    by_cases h : j = j₀
    · subst h; simp
    · simp [h]

/-- **Remark after Corollary 2.7 (lines 683–692)**: For every $d \ge 2$, taking
$v = (1, 1/2, 0, \dots, 0)$ and $\nu = \frac{1}{2}(\delta_0 + \delta_v)$ gives a Borel
probability measure $\nu$ such that $L_{[0,1]^d} * \nu$ has spectrum
$(\frac{1}{2}\mathbb{Z}) \times \mathbb{Z}^{d-1}$, while $\mathrm{supp}\,\nu$ is not contained in
any translate of $\mathbb{Z}^d$. -/
theorem rem_cor2_7_higher_dim {d : ℕ} (hd : 2 ≤ d) :
    let v : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦
        if j.1 = 0 then (1 : ℝ) else if j.1 = 1 then (1 / 2 : ℝ) else 0)
    let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac v
    IsProbabilityMeasure ν ∧
    IsSpectralPair ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d) ∗ ν)
      (Set.range fun k : Fin d → ℤ ↦
        WithLp.toLp 2 (fun j : Fin d ↦ if j.1 = 0 then (k j : ℝ) / 2 else (k j : ℝ))) ∧
    ¬ ∃ a : EuclideanSpace ℝ (Fin d),
      ν.support ⊆ a +ᵥ (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  intro v ν
  have hprob : IsProbabilityMeasure ν :=
    ⟨by simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) :=
    ⟨by simp⟩
  have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac v) := ⟨by simp⟩
  let j₀ : Fin d := ⟨0, by omega⟩
  let j₁ : Fin d := ⟨1, hd⟩
  have hj₁₀ : j₁ ≠ j₀ := by intro h; have := congrArg Fin.val h; simp [j₁, j₀] at this
  have hν_fourier : ∀ η : EuclideanSpace ℝ (Fin d),
      fourierMeasure ν η = (1 / 2 : ℂ) * (1 + expChar η v) := by
    intro η
    simp only [ν, fourierMeasure_add, fourierMeasure_smul, fourierMeasure_dirac,
      expChar_zero_right]
    rw [show ((1 / 2 : ℝ≥0∞).toReal : ℂ) = 1 / 2 by rw [ENNReal.toReal_div]; norm_num]
    ring
  have hinner_v : ∀ η : EuclideanSpace ℝ (Fin d),
      ⟪η, v⟫_ℝ = η j₀ + η j₁ / 2 := by
    intro η
    rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ.erase j₀) _
        (Finset.mem_erase.mpr ⟨hj₁₀, Finset.mem_univ j₁⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase j₀).erase j₁, ⟪η x, v x⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      have hx0 : x.1 ≠ 0 := fun h ↦ hx.2.1 (Fin.ext h)
      have hx1 : x.1 ≠ 1 := fun h ↦ hx.1 (Fin.ext h)
      simp [v, hx0, hx1]
    rw [hrest, add_zero]
    simp [v, j₀, j₁, RCLike.inner_apply]
    ring
  let g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun k ↦
    WithLp.toLp 2 (fun j : Fin d ↦ if j.1 = 0 then (k j : ℝ) / 2 else (k j : ℝ))
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    ext j
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) h
    dsimp only [g] at hj
    split_ifs at hj with h0
    · have hk : (k₁ j : ℝ) = (k₂ j : ℝ) := by linarith
      exact Int.cast_injective hk
    · exact Int.cast_injective hj
  have hspec : IsSpectralPair
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d) ∗ ν)
      (Set.range g) := by
    rw [lem2_2_ii]
    intro ξ
    let e_range : (Fin d → ℤ) ≃ Set.range g := Equiv.ofInjective g hg_inj
    rw [spectralSum_def, ← Equiv.tsum_eq e_range
      (fun x : Set.range g ↦
        ‖fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d) ∗ ν)
          (ξ + x.1)‖ ^ 2)]
    let e_all := splitCoordEquiv j₀
    let term : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal
        (‖fourierMeasure
            ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d) ∗ ν)
          (ξ + g k)‖ ^ 2)
    have hterm_factor : ∀ (b : Bool) (m : ℤ) (k' : {j : Fin d // j ≠ j₀} → ℤ),
        term (e_all ((b, m), k')) =
          ENNReal.ofReal (‖unitBoxInt 0 1 ((if b then ξ j₀ + 1 / 2 else ξ j₀) + (m : ℝ))‖ ^ 2) *
          (∏ j : {j : Fin d // j ≠ j₀},
            ENNReal.ofReal (‖unitBoxInt 0 1 (ξ j.1 + (k' j : ℝ))‖ ^ 2)) *
          ENNReal.ofReal
            (‖((1 : ℂ) + (if b then -1 else 1) *
              Complex.exp (-(2 * Real.pi * (ξ j₀ + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) *
                Complex.I)) / 2‖ ^ 2) := by
      intro b m k'
      dsimp only [term]
      rw [fourierMeasure_conv, norm_mul, mul_pow, ← volume_restrict_unitCubeIco_eq d,
        unitCubeIco_def,
        fourierMeasure_restrict_pi_Ico (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ zero_le_one),
        Complex.norm_prod, ← Finset.prod_pow,
        Fintype.prod_eq_mul_prod_compl j₀, hν_fourier]
      have hcoord0 : ((ξ + g (e_all ((b, m), k'))) j₀) =
          (if b then ξ j₀ + 1 / 2 else ξ j₀) + (m : ℝ) := by
        simp only [PiLp.add_apply, g, e_all, splitCoordEquiv, Equiv.coe_fn_mk, ↓reduceDIte,
          intParityEquiv, j₀]
        cases b <;> simp; ring
      have hprod_rest : (∏ j ∈ ({j₀}ᶜ : Finset (Fin d)),
          ‖unitBoxInt 0 1 ((ξ + g (e_all ((b, m), k'))) j)‖ ^ 2) =
          ∏ j : {j : Fin d // j ≠ j₀}, ‖unitBoxInt 0 1 (ξ j.1 + (k' j : ℝ))‖ ^ 2 := by
        rw [Finset.prod_subtype ({j₀}ᶜ : Finset (Fin d)) (p := fun j ↦ j ≠ j₀)
          (fun j ↦ by simp)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj0 : j.1.1 ≠ 0 := fun h ↦ j.2 (Fin.ext h)
        have hcoordj : (ξ + g (e_all ((b, m), k'))) j.1 = ξ j.1 + (k' j : ℝ) := by
          simp [g, e_all, splitCoordEquiv, j.2, hj0]
        rw [hcoordj]
      have hexp_v : expChar (ξ + g (e_all ((b, m), k'))) v =
          (if b then (-1 : ℂ) else 1) *
            Complex.exp (-(2 * Real.pi * (ξ j₀ + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) *
              Complex.I) := by
        rw [expChar_def, hinner_v]
        have hcoord1 : (ξ + g (e_all ((b, m), k'))) j₁ = ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ) := by
          have hj1_0 : j₁.1 ≠ 0 := by simp [j₁]
          simp [g, e_all, splitCoordEquiv, hj₁₀, hj1_0]
        rw [hcoord0, hcoord1]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          have harg : -(2 * (Real.pi : ℂ) * Complex.I) *
              (((ξ j₀ + (m : ℝ) + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) : ℂ) =
              (-(2 * Real.pi * (ξ j₀ + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) * Complex.I) +
              ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · simp only [↓reduceIte]
          have harg : -(2 * (Real.pi : ℂ) * Complex.I) *
              (((ξ j₀ + 1 / 2 + (m : ℝ) + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) : ℂ) =
              (-(2 * Real.pi * (ξ j₀ + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) * Complex.I) +
              (-(Real.pi * Complex.I)) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
            Complex.exp_neg, Complex.exp_pi_mul_I]
          ring
      change ENNReal.ofReal
        ((‖unitBoxInt 0 1 ((ξ + g (e_all ((b, m), k'))) j₀)‖ ^ 2 *
          ∏ j ∈ ({j₀}ᶜ : Finset (Fin d)),
            ‖unitBoxInt 0 1 ((ξ + g (e_all ((b, m), k'))) j)‖ ^ 2) *
          ‖(1 / 2 : ℂ) * (1 + expChar (ξ + g (e_all ((b, m), k'))) v)‖ ^ 2) = _
      rw [hcoord0, hprod_rest, hexp_v,
        show (1 / 2 : ℂ) * (1 + (if b then (-1 : ℂ) else 1) *
          Complex.exp (-(2 * Real.pi * (ξ j₀ + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) *
            Complex.I)) =
          ((1 : ℂ) + (if b then -1 else 1) *
            Complex.exp (-(2 * Real.pi * (ξ j₀ + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) *
              Complex.I)) / 2 by ring,
        ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)),
        ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ sq_nonneg _]
    have henn_one : (∑' k : Fin d → ℤ, term k) = 1 := by
      rw [← Equiv.tsum_eq e_all term, tsum_prod', tsum_comm]
      have hinner_k' : ∀ k' : {j : Fin d // j ≠ j₀} → ℤ,
          (∑' p : Bool × ℤ, term (e_all (p, k'))) =
            ∏ j : {j : Fin d // j ≠ j₀},
              ENNReal.ofReal (‖unitBoxInt 0 1 (ξ j.1 + (k' j : ℝ))‖ ^ 2) := by
        intro k'
        rw [tsum_prod', tsum_fintype, Fintype.sum_bool]
        let P : ℝ≥0∞ := ∏ j : {j : Fin d // j ≠ j₀},
          ENNReal.ofReal (‖unitBoxInt 0 1 (ξ j.1 + (k' j : ℝ))‖ ^ 2)
        let z : ℂ := Complex.exp
          (-(2 * Real.pi * (ξ j₀ + (ξ j₁ + (k' ⟨j₁, hj₁₀⟩ : ℝ)) / 2) : ℝ) * Complex.I)
        have htrue : (∑' m : ℤ, term (e_all ((true, m), k'))) =
            P * ENNReal.ofReal (‖((1 : ℂ) - z) / 2‖ ^ 2) := by
          simp_rw [hterm_factor true, ite_true, neg_one_mul, ← sub_eq_add_neg,
            ENNReal.tsum_mul_right, ennreal_tsum_unitBoxInt_sq, one_mul]
          rfl
        have hfalse : (∑' m : ℤ, term (e_all ((false, m), k'))) =
            P * ENNReal.ofReal (‖((1 : ℂ) + z) / 2‖ ^ 2) := by
          simp only [hterm_factor false, Bool.false_eq_true, ↓reduceIte, one_mul,
            ENNReal.tsum_mul_right, ennreal_tsum_unitBoxInt_sq]
          rfl
        rw [htrue, hfalse, ← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        have hz_norm : ‖z‖ = 1 := by
          dsimp only [z]
          rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
        have hp := parallelogram_law_with_norm (𝕜 := ℝ) (1 : ℂ) z
        rw [norm_one, hz_norm] at hp
        have hsum1 : ‖((1 : ℂ) - z) / 2‖ ^ 2 + ‖((1 : ℂ) + z) / 2‖ ^ 2 = 1 := by
          rw [norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
          linarith [div_pow ‖(1 : ℂ) - z‖ 2 2, div_pow ‖(1 : ℂ) + z‖ 2 2]
        rw [hsum1, ENNReal.ofReal_one, mul_one]
      simp_rw [hinner_k']
      rw [ennreal_tsum_fintype_prod
        (f := fun j : {j : Fin d // j ≠ j₀} ↦ fun m : ℤ ↦
          ENNReal.ofReal (‖unitBoxInt 0 1 (ξ j.1 + (m : ℝ))‖ ^ 2))]
      exact Finset.prod_eq_one fun j _ ↦ ennreal_tsum_unitBoxInt_sq (ξ j.1)
    have hsumm : Summable (fun k : Fin d → ℤ ↦
        ‖fourierMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d) ∗ ν)
          (ξ + g k)‖ ^ 2) :=
      summable_of_sum_le (c := 1) (fun _ ↦ sq_nonneg _) fun u ↦ ENNReal.ofReal_le_one.mp <| by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ← henn_one]
        exact sum_le_tsum u
    have htr := congrArg ENNReal.toReal
      (henn_one ▸ ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm)
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _), ENNReal.toReal_one] at htr
  have hnot_lat : ¬ ∃ a : EuclideanSpace ℝ (Fin d),
      ν.support ⊆ a +ᵥ (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
    have hmem_supp : ∀ x : EuclideanSpace ℝ (Fin d),
        ((1 / 2 : ℝ≥0∞) • Measure.dirac x) ≤ ν → x ∈ ν.support := by
      intro x hx
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨V, hVU, hVopen, hVx⟩ := mem_nhds_iff.mp hU
      have hpos : (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0∞) • Measure.dirac x) V := by
        rw [smul_apply, Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hVx]
        norm_num
      exact hpos.trans_le ((hx V).trans (measure_mono hVU))
    have h0_supp : (0 : EuclideanSpace ℝ (Fin d)) ∈ ν.support :=
      hmem_supp 0 (Measure.le_add_right le_rfl)
    have hv_supp : v ∈ ν.support :=
      hmem_supp v (Measure.le_add_left le_rfl)
    rintro ⟨a, ha⟩
    have h0a : -a + (0 : EuclideanSpace ℝ (Fin d)) ∈ zLattice d :=
      Set.mem_vadd_set_iff_neg_vadd_mem.mp (ha h0_supp)
    have hva : -a + v ∈ zLattice d :=
      Set.mem_vadd_set_iff_neg_vadd_mem.mp (ha hv_supp)
    have hv_lat : v ∈ zLattice d := by
      have heq : v = (-a + v) - (-a + 0) := by abel
      rw [heq]
      exact (zLattice d).sub_mem hva h0a
    obtain ⟨k, hk⟩ := hv_lat
    have hk1 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j₁) hk
    simp only [zLatticeVec_apply, v, j₁, ↓reduceIte, one_ne_zero] at hk1
    have hcontra : (2 * k j₁ : ℤ) = 1 := by
      exact_mod_cast (by linarith : (2 * (k j₁ : ℝ)) = 1)
    omega
  exact ⟨hprob, hspec, hnot_lat⟩

end RemarkHigherDim

end Papers.arxiv_2610_33987
