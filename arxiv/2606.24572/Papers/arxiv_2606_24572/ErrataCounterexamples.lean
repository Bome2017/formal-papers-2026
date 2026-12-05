module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Shikakhwa, "The Vector and Canonical
   Components of the Momentum Operator in 3D Euclidean Space Spanned by General Curvilinear
   Coordinates", arXiv:2606.24572 (v1), https://arxiv.org/abs/2606.24572, DOI:
   https://doi.org/10.1088/1361-6404/ae68c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24572.PolarCoordinates
public import Papers.arxiv_2606_24572.GeneralCurvilinear
public import Papers.arxiv_2606_24572.SphericalCoordinates

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Standing-Hypothesis Non-Vacuity Witnesses and Compiled Source Discrepancy Counterexamples

Formalization under standard Lean axioms of standing-hypothesis non-vacuity witnesses (in 2D polar
and 3D spherical coordinates) and explicit counterexamples refuting every compiled source erratum
in `arXiv:2606.24572v1`.

## Main declarations

* Standing-hypothesis non-vacuity and 3D non-Hermiticity witnesses:
  `sphericalDomain`, `isOpen_sphericalDomain`, `contDiffOn_sphericalMap_sphericalDomain`,
  `jacobianDet_sphericalMap_ne_zero_on`, `sphericalWitnessPt`, `sphericalBumpWavefn`,
  `spherical_standing_nonvacuity`, `polarWavefn₁`, `polar_standing_nonvacuity`,
  `naiveMomVecComp_spherical_r_not_hermitian`, `naiveScalarMom_spherical_r_not_hermitian`.
* Compiled source discrepancy counterexamples:
  - `erratum_leaf_definition_contravariant_false`: Eq. (`Leaf definition`), lines 50–52
  - `erratum_christoffel_diag_nonzero` on `cubicWarpMap`: Section 3.1, line 386
  - `erratum_heisenberg_missing_mass_false`: Eq. (`eq:motion`), line 394
  - `erratum_canonMom_missing_neg_i_hbar`: Section 3.3 display, line 436
  - `erratum_appendixA2_unsummed_false`: Eq. (`appendix result`) / Appendix A.2, lines 463, 577–599
  - `erratum_p_on_psi_missing_half_false`: Eq. (`p on psi`), line 472
  - `erratum_unsymmetrized_dot_false`: Section 3.3 display, line 477
  - `erratum_cr2_missing_christoffel_deriv_false`: Eq. (`non-vanishing CR2`), lines 493–495
  - `erratum_appendixA1_extra_inv_r_false`: Appendix A.1, line 566

## Source correspondence

* `pedagogical_momentum_GCC_arxiv.tex` (`arXiv:2606.24572v1`): lines 50–56, 380–498, 560–600.
-/

public section

open scoped Matrix InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2606_24572

open MeasureTheory PaperLib.Curvilinear TauCeti

/-! ### Private calculus, bump-function, and integral helpers -/

section Helpers

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma cNe {x : ℝ} (hx : x ≠ 0) : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx

private lemma ihbarNe {hbar : ℝ} (hh : hbar ≠ 0) : -Complex.I * (hbar : ℂ) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (cNe hh)

private lemma coord_proj_contDiff {D : ℕ} (i : Fin D) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : EuclideanSpace ℝ (Fin D) ↦ q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma coord_proj_diff {D : ℕ} (i : Fin D) (q : EuclideanSpace ℝ (Fin D)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y i) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt

private lemma pd_comp_coord {D : ℕ} {g : ℝ → ℝ} {g' : ℝ} {i j : Fin D}
    {q : EuclideanSpace ℝ (Fin D)} (hg : HasDerivAt g g' (q j)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin D) ↦ g (y j)) q = if j = i then g' else 0 := by
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ g (y j)) q =
      (ContinuousLinearMap.toSpanSingleton ℝ g').comp (EuclideanSpace.proj (𝕜 := ℝ) j) :=
    (hg.hasFDerivAt.comp q (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).fderiv
  rw [partialDeriv_eq_fderiv, hfd]; simp [eq_comm]

private lemma cd_smul {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {q : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f q) (hv : DifferentiableAt ℝ v q) (i : Fin D) :
    coordinateDeriv [i] (fun y ↦ f y • v y) q =
      partialDeriv i f q • v q + f q • coordinateDeriv [i] v q := by
  simp only [coordinateDeriv_cons, coordinateDeriv_nil, partialDeriv_eq_fderiv]
  have h : fderiv ℝ (fun y ↦ f y • v y) q = _ := (hf.hasFDerivAt.smul hv.hasFDerivAt).fderiv
  simpa [add_comm] using congrArg
    (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) ↦
      L (EuclideanSpace.single i 1)) h

private lemma cd_vecC_apply {D : ℕ} {v : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {q : EuclideanSpace ℝ (Fin D)} (hv : DifferentiableAt ℝ v q) (i m : Fin D) :
    coordinateDeriv [i] (fun y ↦ (v y m : ℂ)) q = (coordinateDeriv [i] v q m : ℂ) := by
  have h := congrArg (fun z : EuclideanSpace ℂ (Fin D) ↦ z m) (coordinateDeriv_toComplexVec hv i)
  rw [coordinateDeriv_vecC_apply (differentiableAt_toComplexVec hv) i m] at h
  simpa only [toComplexVec_apply] using h

private lemma cd_vec_apply3 {v : R3 → R3} {q : R3} (hv : DifferentiableAt ℝ v q) (i m : Fin 3) :
    partialDeriv i (fun y ↦ v y m) q = coordinateDeriv [i] v q m := by
  have h := cd_vecC_apply hv i m
  have hd : DifferentiableAt ℝ (fun y ↦ v y m) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q hv
  rw [coordinateDeriv_ofReal hd i] at h
  exact Complex.ofReal_injective h

private lemma diffAt_sin_coord1 (q : R3) :
    DifferentiableAt ℝ (fun y : R3 ↦ Real.sin (y 1)) q := by
  rw [show (fun y : R3 ↦ Real.sin (y 1)) = fun y ↦ -sphericalEtheta y 2 from
    funext fun y ↦ by simp [sphericalEtheta_apply_two]]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp q
    (contDiff_sphericalEtheta.contDiffAt.differentiableAt (by norm_num))).neg

private lemma diffAt_cos_coord1 (q : R3) :
    DifferentiableAt ℝ (fun y : R3 ↦ Real.cos (y 1)) q := by
  rw [show (fun y : R3 ↦ Real.cos (y 1)) = fun y ↦ sphericalEr y 2 from
    funext fun y ↦ by simp [sphericalEr_apply_two]]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp q
    (contDiff_sphericalEr.contDiffAt.differentiableAt (by norm_num))

private lemma pd_sin_coord1 (i : Fin 3) (q : R3) :
    partialDeriv i (fun y : R3 ↦ Real.sin (y 1)) q =
      if (1 : Fin 3) = i then Real.cos (q 1) else 0 := by
  rw [show (fun y : R3 ↦ Real.sin (y 1)) = fun y ↦ -sphericalEtheta y 2 from
      funext fun y ↦ by simp [sphericalEtheta_apply_two],
    partialDeriv_neg,
    cd_vec_apply3 (contDiff_sphericalEtheta.contDiffAt.differentiableAt (by norm_num)) i 2]
  fin_cases i <;> simp [coordinateDeriv_zero_sphericalEtheta, coordinateDeriv_one_sphericalEtheta,
    coordinateDeriv_two_sphericalEtheta, sphericalEr_apply_two, sphericalEphi_apply_two]

private lemma pd_cos_coord1 (i : Fin 3) (q : R3) :
    partialDeriv i (fun y : R3 ↦ Real.cos (y 1)) q =
      if (1 : Fin 3) = i then -Real.sin (q 1) else 0 := by
  rw [show (fun y : R3 ↦ Real.cos (y 1)) = fun y ↦ sphericalEr y 2 from
      funext fun y ↦ by simp [sphericalEr_apply_two],
    cd_vec_apply3 (contDiff_sphericalEr.contDiffAt.differentiableAt (by norm_num)) i 2]
  fin_cases i <;> simp [coordinateDeriv_zero_sphericalEr, coordinateDeriv_one_sphericalEr,
    coordinateDeriv_two_sphericalEr, sphericalEtheta_apply_two, sphericalEphi_apply_two]

private noncomputable def bump1D (c : ℝ) : ContDiffBump c :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma bump1D_zero_of_le {c x : ℝ} (hx : 1 / 2 ≤ |x - c|) : bump1D c x = 0 :=
  (bump1D c).zero_of_le_dist (by simpa [bump1D, Real.dist_eq] using hx)

private lemma bump1D_one_of_le {c x : ℝ} (hx : |x - c| ≤ 1 / 4) : bump1D c x = 1 :=
  (bump1D c).one_of_mem_closedBall (by simpa [bump1D, Real.dist_eq] using hx)

private lemma clm_integral_comp_comm {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {φ : α → E} (hφ : Integrable φ μ) :
    ∫ x, L (φ x) ∂μ = L (∫ x, φ x ∂μ) := by
  refine hφ.induction (P := fun f ↦ ∫ x, L (f x) ∂μ = L (∫ x, f x ∂μ)) ?_ ?_ ?_ ?_
  · intro e s hs hμs
    have heq : (fun x ↦ L (s.indicator (fun _ ↦ e) x)) = s.indicator (fun _ ↦ L e) := by
      ext x; by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
    rw [heq, integral_eq_setToFun,
      setToFun_indicator_const (dominatedFinMeasAdditive_weightedSMul μ) hs hμs.ne (L e),
      integral_eq_setToFun,
      setToFun_indicator_const (dominatedFinMeasAdditive_weightedSMul μ) hs hμs.ne e,
      weightedSMul_apply, weightedSMul_apply, L.map_smul]
  · intro f g _ hf hg h1 h2
    simp only [Pi.add_apply, map_add, integral_add hf hg,
      integral_add (L.integrable_comp hf) (L.integrable_comp hg), h1, h2]
  · have hc1 : Continuous fun f : α →₁[μ] E ↦ ∫ x, L (f x) ∂μ := by
      rw [show (fun f : α →₁[μ] E ↦ ∫ x, L (f x) ∂μ) = fun f ↦ ∫ x, (L.compLpL 1 μ f) x ∂μ from
        funext fun f ↦ integral_congr_ae (L.coeFn_compLpL f).symm]
      exact continuous_integral.comp (L.compLpL 1 μ).continuous
    exact isClosed_eq hc1 (L.continuous.comp continuous_integral)
  · intro f g hfg _ hf
    have hLfg : (fun x ↦ L (f x)) =ᵐ[μ] (fun x ↦ L (g x)) := hfg.mono fun _ h ↦ congrArg L h
    rw [← integral_congr_ae hLfg, hf, integral_congr_ae hfg]

end Helpers

/-! ### Standing-hypothesis non-vacuity witnesses -/

section NonVacuity

/-- Open spherical coordinate domain `(0, ∞) × (0, π) × (0, 2π)`. -/
def sphericalDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | 0 < q 0 ∧ 0 < q 1 ∧ q 1 < Real.pi ∧ 0 < q 2 ∧ q 2 < 2 * Real.pi}

theorem sphericalDomain_def :
    sphericalDomain = {q : EuclideanSpace ℝ (Fin 3) |
      0 < q 0 ∧ 0 < q 1 ∧ q 1 < Real.pi ∧ 0 < q 2 ∧ q 2 < 2 * Real.pi} := (rfl)

@[simp]
theorem mem_sphericalDomain_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ sphericalDomain ↔ 0 < q 0 ∧ 0 < q 1 ∧ q 1 < Real.pi ∧ 0 < q 2 ∧ q 2 < 2 * Real.pi :=
  Iff.rfl

/-- `sphericalDomain` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_sphericalDomain : IsOpen sphericalDomain := by
  have hp : ∀ i : Fin 3, Continuous (fun q : R3 ↦ q i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  rw [sphericalDomain_def]
  have hset : {q : R3 | 0 < q 0 ∧ 0 < q 1 ∧ q 1 < Real.pi ∧ 0 < q 2 ∧ q 2 < 2 * Real.pi} =
      (fun q : R3 ↦ q 0) ⁻¹' Set.Ioi 0 ∩
        (((fun q : R3 ↦ q 1) ⁻¹' Set.Ioi 0 ∩ (fun q : R3 ↦ q 1) ⁻¹' Set.Iio Real.pi) ∩
         ((fun q : R3 ↦ q 2) ⁻¹' Set.Ioi 0 ∩ (fun q : R3 ↦ q 2) ⁻¹' Set.Iio (2 * Real.pi))) := by
    ext q; simp [and_assoc]
  rw [hset]
  exact (isOpen_Ioi.preimage (hp 0)).inter
    (((isOpen_Ioi.preimage (hp 1)).inter (isOpen_Iio.preimage (hp 1))).inter
      ((isOpen_Ioi.preimage (hp 2)).inter (isOpen_Iio.preimage (hp 2))))

/-- `sphericalMap` is `C³` on `sphericalDomain`. -/
theorem contDiffOn_sphericalMap_sphericalDomain : ContDiffOn ℝ 3 sphericalMap sphericalDomain :=
  (contDiff_sphericalMap.contDiffOn).of_le (by norm_num)

/-- The Jacobian determinant of `sphericalMap` is nonvanishing on `sphericalDomain`. -/
theorem jacobianDet_sphericalMap_ne_zero_on :
    ∀ y ∈ sphericalDomain, jacobianDet sphericalMap y ≠ 0 := by
  intro y hy
  have hy' := (mem_sphericalDomain_iff y).mp hy
  exact jacobianDet_sphericalMap_ne_zero hy'.1.ne'
    (Real.sin_pos_of_pos_of_lt_pi hy'.2.1 hy'.2.2.1).ne'

/-- Interior witness point `(1, π / 2, π)` in `sphericalDomain`. -/
noncomputable def sphericalWitnessPt : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, Real.pi / 2, Real.pi]

theorem sphericalWitnessPt_def :
    sphericalWitnessPt = WithLp.toLp 2 ![1, Real.pi / 2, Real.pi] := (rfl)

theorem sphericalWitnessPt_apply_zero : sphericalWitnessPt 0 = 1 := (rfl)
theorem sphericalWitnessPt_apply_one : sphericalWitnessPt 1 = Real.pi / 2 := (rfl)
theorem sphericalWitnessPt_apply_two : sphericalWitnessPt 2 = Real.pi := (rfl)

/-- Membership of `sphericalWitnessPt` in `sphericalDomain`. -/
theorem sphericalWitnessPt_mem_sphericalDomain : sphericalWitnessPt ∈ sphericalDomain := by
  rw [mem_sphericalDomain_iff, sphericalWitnessPt_apply_zero, sphericalWitnessPt_apply_one,
    sphericalWitnessPt_apply_two]
  exact ⟨one_pos, half_pos Real.pi_pos, half_lt_self Real.pi_pos, Real.pi_pos,
    by linarith [Real.pi_pos]⟩

/-- Compactly supported `C^∞` bump wavefunction centered at `sphericalWitnessPt`,
taking value `1` and radial derivative `1` at `sphericalWitnessPt`. -/
noncomputable def sphericalBumpWavefn (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump sphericalWitnessPt) q * q 0 : ℝ) : ℂ)

private noncomputable def sphericalBump : ContDiffBump sphericalWitnessPt :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma sphericalBumpWavefn_eq_bump (q : R3) :
    sphericalBumpWavefn q = ((sphericalBump q * q 0 : ℝ) : ℂ) := rfl

private lemma closedBall_witness_bounds {y : R3}
    (hy : y ∈ Metric.closedBall sphericalWitnessPt (1 / 2)) :
    0 < y 0 ∧ 0 < y 1 ∧ y 1 < Real.pi ∧
      Real.pi / 2 < y 2 ∧ y 2 < 3 * Real.pi / 2 ∧ y 2 < 2 * Real.pi := by
  have hdist : dist y sphericalWitnessPt ≤ 1 / 2 := Metric.mem_closedBall.mp hy
  have hcoord : ∀ i : Fin 3, |y i - sphericalWitnessPt i| ≤ 1 / 2 := fun i ↦
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - sphericalWitnessPt) i)
      (by simpa [dist_eq_norm] using hdist)
  have h0 := abs_le.mp (hcoord 0)
  have h1 := abs_le.mp (hcoord 1)
  have h2 := abs_le.mp (hcoord 2)
  rw [sphericalWitnessPt_apply_zero] at h0
  rw [sphericalWitnessPt_apply_one] at h1
  rw [sphericalWitnessPt_apply_two] at h2
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma sphericalBumpWavefn_eq_zero_of_notMem {y : R3}
    (hy : y ∉ Metric.closedBall sphericalWitnessPt (1 / 2)) : sphericalBumpWavefn y = 0 := by
  rw [sphericalBumpWavefn_eq_bump, sphericalBump.zero_of_le_dist
    (not_le.mp (mt Metric.mem_closedBall.mpr hy)).le]
  simp

/-- Smoothness (`C^∞`) of `sphericalBumpWavefn`. -/
theorem contDiff_sphericalBumpWavefn : ContDiff ℝ ∞ sphericalBumpWavefn := by
  rw [show sphericalBumpWavefn = fun q ↦ ((sphericalBump q * q 0 : ℝ) : ℂ) from
    funext sphericalBumpWavefn_eq_bump]
  exact Complex.ofRealCLM.contDiff.comp (sphericalBump.contDiff.mul (coord_proj_contDiff 0))

/-- Compact support of `sphericalBumpWavefn`. -/
theorem hasCompactSupport_sphericalBumpWavefn : HasCompactSupport sphericalBumpWavefn :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall sphericalWitnessPt (1 / 2))
    fun _ hy ↦ by_contra fun hnot ↦ hy (sphericalBumpWavefn_eq_zero_of_notMem hnot)

/-- The topological support of `sphericalBumpWavefn` lies inside `sphericalDomain`. -/
theorem tsupport_sphericalBumpWavefn_subset : tsupport sphericalBumpWavefn ⊆ sphericalDomain := by
  refine Set.Subset.trans (closure_minimal (fun _ hy ↦ by_contra fun hnot ↦
    hy (sphericalBumpWavefn_eq_zero_of_notMem hnot)) Metric.isClosed_closedBall) fun y hy ↦ ?_
  rcases closedBall_witness_bounds hy with ⟨h0, h1a, h1b, _, _, h2c⟩
  exact ⟨h0, h1a, h1b, by linarith [Real.pi_pos], h2c⟩

private lemma sphericalBumpWavefn_eq_of_mem_ball {y : R3}
    (hy : y ∈ Metric.ball sphericalWitnessPt (1 / 4)) : sphericalBumpWavefn y = (y 0 : ℂ) := by
  rw [sphericalBumpWavefn_eq_bump,
    sphericalBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]

private lemma sphericalBumpWavefn_ev_ball {y : R3}
    (hy : y ∈ Metric.ball sphericalWitnessPt (1 / 4)) :
    sphericalBumpWavefn =ᶠ[nhds y] fun z : R3 ↦ (z 0 : ℂ) :=
  Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun _ hz ↦
    sphericalBumpWavefn_eq_of_mem_ball hz

private lemma cd_sphericalBumpWavefn_ball {y : R3}
    (hy : y ∈ Metric.ball sphericalWitnessPt (1 / 4)) (i : Fin 3) :
    coordinateDeriv [i] sphericalBumpWavefn y = if i = 0 then 1 else 0 := by
  rw [coordinateDeriv_congr_eventuallyEq (sphericalBumpWavefn_ev_ball hy) i,
    coordinateDeriv_ofReal (coord_proj_diff 0 y) i, partialDeriv_coord]
  fin_cases i <;> simp

/-- Normalization `sphericalBumpWavefn sphericalWitnessPt = 1`. -/
theorem sphericalBumpWavefn_at_witness : sphericalBumpWavefn sphericalWitnessPt = 1 := by
  rw [sphericalBumpWavefn_eq_of_mem_ball (Metric.mem_ball_self (by norm_num)),
    sphericalWitnessPt_apply_zero, Complex.ofReal_one]

/-- Standing-hypothesis non-vacuity witness for spherical coordinates on `sphericalDomain`:
openness, `C³` regularity, nonvanishing Jacobian, compactly supported smooth bump wavefunction
`sphericalBumpWavefn` supported in `sphericalDomain`, Hermiticity of `hermitianMomVecComp`,
`canonMom`, and `momVec`, and non-trivial CCR `[r, p_r^H] ψ(q₀) = i ħ ≠ 0`. -/
theorem spherical_standing_nonvacuity {hbar : ℝ} (hh : hbar ≠ 0) :
    IsOpen sphericalDomain ∧
      ContDiffOn ℝ 3 sphericalMap sphericalDomain ∧
      (∀ y ∈ sphericalDomain, jacobianDet sphericalMap y ≠ 0) ∧
      ContDiffOn ℝ 2 sphericalBumpWavefn sphericalDomain ∧
      HasCompactSupport sphericalBumpWavefn ∧
      tsupport sphericalBumpWavefn ⊆ sphericalDomain ∧
      sphericalWitnessPt ∈ sphericalDomain ∧
      sphericalBumpWavefn sphericalWitnessPt = 1 ∧
      coordinateDeriv [0] sphericalBumpWavefn sphericalWitnessPt = 1 ∧
      (∀ a : Fin 3,
        curvilinearVecInnerLeft sphericalMap sphericalDomain sphericalBumpWavefn
          (hermitianMomVecComp hbar sphericalMap a sphericalBumpWavefn) =
        curvilinearVecInnerRight sphericalMap sphericalDomain
          (hermitianMomVecComp hbar sphericalMap a sphericalBumpWavefn) sphericalBumpWavefn) ∧
      (∀ a : Fin 3,
        curvilinearInner sphericalMap sphericalDomain sphericalBumpWavefn
          (canonMom hbar sphericalMap a sphericalBumpWavefn) =
        curvilinearInner sphericalMap sphericalDomain
          (canonMom hbar sphericalMap a sphericalBumpWavefn) sphericalBumpWavefn) ∧
      curvilinearVecInnerLeft sphericalMap sphericalDomain sphericalBumpWavefn
        (momVec hbar sphericalMap sphericalBumpWavefn) =
      curvilinearVecInnerRight sphericalMap sphericalDomain
        (momVec hbar sphericalMap sphericalBumpWavefn) sphericalBumpWavefn ∧
      (scalarComm (coordMul 0) (canonMom hbar sphericalMap 0)
        sphericalBumpWavefn sphericalWitnessPt = Complex.I * (hbar : ℂ) ∧
        Complex.I * (hbar : ℂ) ≠ 0) := by
  have hΦ2 : ContDiffOn ℝ 2 sphericalMap sphericalDomain :=
    contDiffOn_sphericalMap_sphericalDomain.of_le (by norm_num)
  have hψ2 : ContDiffOn ℝ 2 sphericalBumpWavefn sphericalDomain :=
    (contDiff_sphericalBumpWavefn.contDiffOn).of_le (by norm_num)
  have hψ1 : ContDiffOn ℝ 1 sphericalBumpWavefn sphericalDomain := hψ2.of_le (by norm_num)
  have hsupp := hasCompactSupport_sphericalBumpWavefn
  have hsub := tsupport_sphericalBumpWavefn_subset
  have hd0w : coordinateDeriv [0] sphericalBumpWavefn sphericalWitnessPt = 1 := by
    simpa using cd_sphericalBumpWavefn_ball (Metric.mem_ball_self (by norm_num)) 0
  refine ⟨isOpen_sphericalDomain, contDiffOn_sphericalMap_sphericalDomain,
    jacobianDet_sphericalMap_ne_zero_on, hψ2, hsupp, hsub, sphericalWitnessPt_mem_sphericalDomain,
    sphericalBumpWavefn_at_witness, hd0w,
    fun a ↦ hermitianMomVecComp_hermitian hbar isOpen_sphericalDomain hΦ2
      jacobianDet_sphericalMap_ne_zero_on a hψ1 hsupp hsub hψ1 hsupp hsub,
    fun a ↦ canonMom_hermitian hbar isOpen_sphericalDomain hΦ2
      jacobianDet_sphericalMap_ne_zero_on a hψ1 hsupp hsub hψ1 hsupp hsub,
    momVec_hermitian hbar isOpen_sphericalDomain hΦ2 jacobianDet_sphericalMap_ne_zero_on
      hψ1 hsupp hsub hψ1 hsupp hsub, ?_⟩
  have hw := (mem_sphericalDomain_iff _).mp sphericalWitnessPt_mem_sphericalDomain
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hw.2.1 hw.2.2.1).ne'
  have hψd : DifferentiableAt ℝ sphericalBumpWavefn sphericalWitnessPt :=
    (contDiff_sphericalBumpWavefn.contDiffAt).differentiableAt (by norm_num)
  have hcd : DifferentiableAt ℝ (fun y : R3 ↦ (y 0 : ℂ)) sphericalWitnessPt :=
    Complex.ofRealCLM.differentiableAt.comp sphericalWitnessPt
      (coord_proj_diff 0 sphericalWitnessPt)
  have hderiv : coordinateDeriv [0] (fun y : R3 ↦ (y 0 : ℂ) * sphericalBumpWavefn y)
      sphericalWitnessPt = 1 * sphericalBumpWavefn sphericalWitnessPt +
      (sphericalWitnessPt 0 : ℂ) *
        coordinateDeriv [0] sphericalBumpWavefn sphericalWitnessPt := by
    rw [coordinateDeriv_mul_complex hcd hψd 0,
      coordinateDeriv_ofReal (coord_proj_diff 0 sphericalWitnessPt) 0, partialDeriv_coord]
    simp
  have hccr : scalarComm (coordMul 0) (canonMom hbar sphericalMap 0)
      sphericalBumpWavefn sphericalWitnessPt = Complex.I * (hbar : ℂ) := by
    rw [scalarComm_def, coordMul_def,
      show coordMul 0 sphericalBumpWavefn = fun y : R3 ↦ (y 0 : ℂ) * sphericalBumpWavefn y from
        funext (coordMul_def 0 sphericalBumpWavefn),
      canonMom_spherical_r hbar hw.1.ne' hsin, canonMom_spherical_r hbar hw.1.ne' hsin,
      hderiv, sphericalWitnessPt_apply_zero, sphericalBumpWavefn_at_witness, hd0w]
    ring
  exact ⟨hccr, mul_ne_zero Complex.I_ne_zero (cNe hh)⟩

private noncomputable def polarBumpProd (r₀ : ℝ) (f : R2 → ℝ) (q : R2) : ℂ :=
  ((bump1D r₀ (q 0) * bump1D (Real.pi / 2) (q 1) * f q : ℝ) : ℂ)

private lemma polarBumpProd_contDiff (r₀ : ℝ) {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (polarBumpProd r₀ f) := by
  rw [show polarBumpProd r₀ f =
    fun q ↦ ((bump1D r₀ (q 0) * bump1D (Real.pi / 2) (q 1) * f q : ℝ) : ℂ) from rfl]
  exact Complex.ofRealCLM.contDiff.comp
    ((((bump1D r₀).contDiff.comp (coord_proj_contDiff 0)).mul
      ((bump1D (Real.pi / 2)).contDiff.comp (coord_proj_contDiff 1))).mul hf)

private lemma polarBumpProd_adm {r₀ : ℝ} (hr : 1 / 2 < r₀) {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsPolarAdmissible (polarBumpProd r₀ f) := by
  rw [IsPolarAdmissible_def]
  refine ⟨(polarBumpProd_contDiff r₀ hf).of_le (by norm_num), fun r ↦ ?_,
    r₀ - 1 / 2, r₀ + 1 / 2, by linarith, by linarith, fun q hq ↦ ?_⟩
  · have hpi := Real.two_le_pi
    have h0 := bump1D_zero_of_le (c := Real.pi / 2) (x := 0)
      (le_trans (by linarith) (neg_le_abs _))
    have h2pi := bump1D_zero_of_le (c := Real.pi / 2) (x := 2 * Real.pi)
      (le_trans (by linarith) (le_abs_self _))
    simp [polarBumpProd, h0, h2pi]
  · have hb : bump1D r₀ (q 0) = 0 := by
      refine bump1D_zero_of_le ?_
      rcases not_and_or.mp hq with h | h
      · exact le_trans (by linarith [not_lt.mp h]) (neg_le_abs _)
      · exact le_trans (by linarith [not_lt.mp h]) (le_abs_self _)
    simp [polarBumpProd, hb]

private lemma polarBumpProd_ev (r₀ : ℝ) (f : R2 → ℝ) :
    polarBumpProd r₀ f =ᶠ[nhds (polarCoord r₀ (Real.pi / 2))] fun y : R2 ↦ (f y : ℂ) := by
  let S : Set R2 := {y | |y 0 - r₀| < 1 / 4 ∧ |y 1 - Real.pi / 2| < 1 / 4}
  have ho : IsOpen S := (isOpen_Iio.preimage (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).sub
    continuous_const).abs).inter (isOpen_Iio.preimage
      (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).sub continuous_const).abs)
  refine Filter.Eventually.mono (ho.mem_nhds (by simp [S])) fun y hy ↦ ?_
  simp [polarBumpProd, bump1D_one_of_le hy.1.le, bump1D_one_of_le hy.2.le]

/-- Polar admissible `C^∞` wavefunction supported in `(1, 2) × (π/2 - 1/2, π/2 + 1/2)` with
nonvanishing `r`- and `φ`-derivatives at `polarCoord (3 / 2) (Real.pi / 2) ∈ polarDomain`. -/
noncomputable def polarWavefn₁ (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  polarBumpProd (3 / 2) (fun y ↦ y 0 * y 1) q

/-- Smoothness (`C²`) of `polarWavefn₁`. -/
theorem contDiff_polarWavefn₁ : ContDiff ℝ 2 polarWavefn₁ :=
  (polarBumpProd_contDiff (3 / 2) ((coord_proj_contDiff 0).mul (coord_proj_contDiff 1))).of_le
    (by norm_num)

/-- Admissibility of `polarWavefn₁` on `polarDomain`. -/
theorem isPolarAdmissible_polarWavefn₁ : IsPolarAdmissible polarWavefn₁ :=
  polarBumpProd_adm (by norm_num) ((coord_proj_contDiff 0).mul (coord_proj_contDiff 1))

private lemma polarWitness_mem_polarDomain (r₀ : ℝ) (hr : 0 < r₀) :
    polarCoord r₀ (Real.pi / 2) ∈ polarDomain := by
  rw [mem_polarDomain_iff, polarCoord_apply_zero, polarCoord_apply_one]
  exact ⟨hr, half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩

private lemma polarWavefn₁_derivs :
    coordinateDeriv [0] polarWavefn₁ (polarCoord (3 / 2) (Real.pi / 2)) =
        ((Real.pi / 2 : ℝ) : ℂ) ∧
      coordinateDeriv [1] polarWavefn₁ (polarCoord (3 / 2) (Real.pi / 2)) = (3 / 2 : ℂ) := by
  set q₀ := polarCoord (3 / 2) (Real.pi / 2)
  have hd0 := coord_proj_diff 0 q₀
  have hd1 := coord_proj_diff 1 q₀
  have hev := polarBumpProd_ev (3 / 2) (fun y : R2 ↦ y 0 * y 1)
  have hprod : ∀ i : Fin 2, coordinateDeriv [i] (fun y : R2 ↦ ((y 0 * y 1 : ℝ) : ℂ)) q₀ =
      ((partialDeriv i (fun y : R2 ↦ y 0 * y 1) q₀ : ℝ) : ℂ) := fun i ↦
    coordinateDeriv_ofReal (hd0.fun_mul hd1) i
  refine ⟨?_, ?_⟩ <;>
    · rw [show polarWavefn₁ = polarBumpProd (3 / 2) (fun y ↦ y 0 * y 1) from rfl,
        coordinateDeriv_congr_eventuallyEq hev _, hprod _, partialDeriv_mul hd0 hd1 _,
        partialDeriv_coord, partialDeriv_coord]
      simp [q₀]

/-- Standing-hypothesis non-vacuity witness for polar coordinates on `polarDomain`: exhibits
`polarWavefn₁` (`IsPolarAdmissible` and `C²`) at `polarCoord (3 / 2) (Real.pi / 2) ∈ polarDomain`
with nonvanishing radial and azimuthal derivatives, Hermiticity, and CCR `[φ, p_φ^H] ψ(q) ≠ 0`. -/
theorem polar_standing_nonvacuity {hbar : ℝ} (hh : hbar ≠ 0) :
    IsPolarAdmissible polarWavefn₁ ∧
      ContDiff ℝ 2 polarWavefn₁ ∧
      polarCoord (3 / 2) (Real.pi / 2) ∈ polarDomain ∧
      polarWavefn₁ (polarCoord (3 / 2) (Real.pi / 2)) ≠ 0 ∧
      coordinateDeriv [0] polarWavefn₁ (polarCoord (3 / 2) (Real.pi / 2)) ≠ 0 ∧
      coordinateDeriv [1] polarWavefn₁ (polarCoord (3 / 2) (Real.pi / 2)) ≠ 0 ∧
      curvilinearInner polarMap polarDomain polarWavefn₁ (canonMom hbar polarMap 0 polarWavefn₁) =
        curvilinearInner polarMap polarDomain (canonMom hbar polarMap 0 polarWavefn₁)
          polarWavefn₁ ∧
      curvilinearVecInnerLeft polarMap polarDomain polarWavefn₁
          (hermitianMomVecComp hbar polarMap 1 polarWavefn₁) =
        curvilinearVecInnerRight polarMap polarDomain
          (hermitianMomVecComp hbar polarMap 1 polarWavefn₁) polarWavefn₁ ∧
      scalarComm (coordMul 1) (canonMom hbar polarMap 1) polarWavefn₁
        (polarCoord (3 / 2) (Real.pi / 2)) =
          Complex.I * (hbar : ℂ) * polarWavefn₁ (polarCoord (3 / 2) (Real.pi / 2)) ∧
      scalarComm (coordMul 1) (canonMom hbar polarMap 1) polarWavefn₁
        (polarCoord (3 / 2) (Real.pi / 2)) ≠ 0 := by
  have hadm := isPolarAdmissible_polarWavefn₁
  have hmem := polarWitness_mem_polarDomain (3 / 2) (by norm_num)
  have hmem' := (mem_polarDomain_iff _).mp hmem
  have hval : polarWavefn₁ (polarCoord (3 / 2) (Real.pi / 2)) =
      ((3 / 2 * (Real.pi / 2) : ℝ) : ℂ) := by
    rw [show polarWavefn₁ = polarBumpProd (3 / 2) (fun y ↦ y 0 * y 1) from rfl,
      (polarBumpProd_ev (3 / 2) (fun y : R2 ↦ y 0 * y 1)).eq_of_nhds,
      polarCoord_apply_zero, polarCoord_apply_one]
  have hval_ne : polarWavefn₁ (polarCoord (3 / 2) (Real.pi / 2)) ≠ 0 := by
    rw [hval]; exact cNe (mul_ne_zero (by norm_num) (half_pos Real.pi_pos).ne')
  have hccr := polar_ccr_phi_phi hbar hmem'.1
    ((contDiff_polarWavefn₁.contDiffAt).differentiableAt (by norm_num))
  refine ⟨hadm, contDiff_polarWavefn₁, hmem, hval_ne, ?_, ?_,
    canonMom_polar_r_hermitian hbar hadm hadm,
    hermitianMomVecComp_polar_phi_hermitian hbar hadm hadm, hccr, ?_⟩
  · rw [polarWavefn₁_derivs.1]; exact cNe (half_pos Real.pi_pos).ne'
  · rw [polarWavefn₁_derivs.2]; norm_num
  · rw [hccr]; exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (cNe hh)) hval_ne

private lemma integrableOn_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    {F : R3 → E} (hFc : Continuous F)
    (hF0 : ∀ y, y ∉ Metric.closedBall sphericalWitnessPt (1 / 2) → F y = 0) :
    IntegrableOn F sphericalDomain volume := by
  let K : Set R3 := Metric.closedBall sphericalWitnessPt (1 / 2)
  have hKc := isCompact_closedBall sphericalWitnessPt (1 / 2)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y ∈ K, ‖F y‖ ≤ C := by
    rcases (hKc.image hFc).isBounded.subset_closedBall 0 with ⟨R, hR⟩
    exact ⟨R, fun y hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨y, hy, rfl⟩⟩
  have hfin1 : IntegrableOn F (sphericalDomain ∩ K) volume :=
    ⟨(hFc.continuousOn.aestronglyMeasurable isOpen_sphericalDomain.measurableSet).mono_set
      Set.inter_subset_left, HasFiniteIntegral.restrict_of_bounded C
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hKc.measure_lt_top)
        ((ae_restrict_mem (isOpen_sphericalDomain.measurableSet.inter
          Metric.isClosed_closedBall.measurableSet)).mono fun y hy ↦ hC y hy.2)⟩
  have hfin2 : IntegrableOn F (sphericalDomain \ K) volume :=
    (integrableOn_zero : IntegrableOn (fun _ : R3 ↦ (0 : E))
        (sphericalDomain \ K) volume).congr_fun (fun y hy ↦ (hF0 y hy.2).symm)
      (isOpen_sphericalDomain.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
  rw [show sphericalDomain = (sphericalDomain ∩ K) ∪ (sphericalDomain \ K) by ext y; simp]
  exact hfin1.union hfin2

private lemma spherical_bump_int_ne_zero {c : ℂ} (hc : c ≠ 0) (w : R3 → ℝ) (hwc : Continuous w)
    (hwnn : ∀ y ∈ Metric.closedBall sphericalWitnessPt (1 / 2), 0 ≤ w y)
    (hwpos : 0 < w sphericalWitnessPt) :
    c * ∫ y in sphericalDomain, ((w y * (sphericalBump y * y 0) ^ 2 : ℝ) : ℂ) ≠ 0 := by
  let g : R3 → ℝ := fun y ↦ w y * (sphericalBump y * y 0) ^ 2
  have hg_cont : Continuous g := hwc.mul
    ((sphericalBump.continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).pow 2)
  have hg_int : IntegrableOn g sphericalDomain volume :=
    integrableOn_closedBall_zero hg_cont fun y hy ↦ by
      simp [g, sphericalBump.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr hy)).le]
  have hg_pos : 0 < ∫ y in sphericalDomain, g y := by
    rw [integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem isOpen_sphericalDomain.measurableSet).mono fun y _ ↦ by
        by_cases hyb : y ∈ Metric.closedBall sphericalWitnessPt (1 / 2)
        · exact mul_nonneg (hwnn y hyb) (sq_nonneg _)
        · simp [g, sphericalBump.zero_of_le_dist
            (not_le.mp (mt Metric.mem_closedBall.mpr hyb)).le]) hg_int]
    have hV := hg_cont.isOpen_support
    rw [Measure.restrict_apply hV.measurableSet]
    refine (hV.inter isOpen_sphericalDomain).measure_pos volume
      ⟨sphericalWitnessPt, ?_, sphericalWitnessPt_mem_sphericalDomain⟩
    have hb : sphericalBump sphericalWitnessPt = 1 := sphericalBump.one_of_mem_closedBall
      (Metric.mem_closedBall_self (by dsimp [sphericalBump]; norm_num))
    simp [g, hb, sphericalWitnessPt_apply_zero, hwpos.ne']
  rw [show (∫ y in sphericalDomain, (g y : ℂ)) =
      Complex.ofRealCLM (∫ y in sphericalDomain, g y) from
    clm_integral_comp_comm Complex.ofRealCLM hg_int, Complex.ofRealCLM_apply]
  exact mul_ne_zero hc (cNe hg_pos.ne')

private lemma pd_vol_spherical_r {y : R3} (hy : y ∈ sphericalDomain) :
    partialDeriv 0 (volumeFactor sphericalMap) y = 2 * y 0 * Real.sin (y 1) := by
  have hev : volumeFactor sphericalMap =ᶠ[nhds y] fun z : R3 ↦ z 0 ^ 2 * Real.sin (z 1) :=
    Filter.Eventually.mono (isOpen_sphericalDomain.mem_nhds hy) fun z hz ↦
      volumeFactor_sphericalMap
        (Real.sin_pos_of_pos_of_lt_pi ((mem_sphericalDomain_iff z).mp hz).2.1
          ((mem_sphericalDomain_iff z).mp hz).2.2.1).le
  rw [partialDeriv_congr_eventuallyEq hev 0]
  have hd0 := coord_proj_diff 0 y
  have hdsq : DifferentiableAt ℝ (fun z : R3 ↦ z 0 ^ 2) y := by
    simpa only [sq] using hd0.fun_mul hd0
  have hsq : partialDeriv 0 (fun z : R3 ↦ z 0 ^ 2) y = 2 * y 0 := by
    rw [show (fun z : R3 ↦ z 0 ^ 2) = fun z : R3 ↦ z 0 * z 0 from funext fun _ ↦ sq _,
      partialDeriv_mul hd0 hd0 0, partialDeriv_coord]
    simp; ring
  rw [partialDeriv_mul hdsq (diffAt_sin_coord1 y) 0, hsq, pd_sin_coord1 0 y]; simp

/-- 3D non-Hermiticity witness for the naive scalar radial momentum `-i ħ ∂_r` on
`sphericalDomain` when `hbar ≠ 0`. -/
theorem naiveScalarMom_spherical_r_not_hermitian {hbar : ℝ} (hh : hbar ≠ 0) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffOn ℝ 1 ψ sphericalDomain ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ sphericalDomain ∧
      curvilinearInner sphericalMap sphericalDomain ψ (naiveScalarMom hbar 0 ψ) ≠
        curvilinearInner sphericalMap sphericalDomain (naiveScalarMom hbar 0 ψ) ψ := by
  have hΦ2 : ContDiffOn ℝ 2 sphericalMap sphericalDomain :=
    contDiffOn_sphericalMap_sphericalDomain.of_le (by norm_num)
  have hψ1 : ContDiffOn ℝ 1 sphericalBumpWavefn sphericalDomain :=
    (contDiff_sphericalBumpWavefn.contDiffOn).of_le (by norm_num)
  refine ⟨sphericalBumpWavefn, hψ1, hasCompactSupport_sphericalBumpWavefn,
    tsupport_sphericalBumpWavefn_subset, fun heq ↦ ?_⟩
  have hibp := curvilinearInner_naiveScalarMom_ibp hbar isOpen_sphericalDomain hΦ2
    jacobianDet_sphericalMap_ne_zero_on 0 hψ1 hasCompactSupport_sphericalBumpWavefn
    tsupport_sphericalBumpWavefn_subset hψ1 hasCompactSupport_sphericalBumpWavefn
    tsupport_sphericalBumpWavefn_subset
  rw [heq, left_eq_add, curvilinearInner_def] at hibp
  let w : R3 → ℝ := fun y ↦ y 0 * Real.sin (y 1)
  have hcongr : ∫ q in sphericalDomain, (volumeFactor sphericalMap q : ℂ) *
      (star ((-Complex.I * (hbar : ℂ) * (((volumeFactor sphericalMap q)⁻¹ *
        partialDeriv 0 (volumeFactor sphericalMap) q : ℝ) : ℂ)) * sphericalBumpWavefn q) *
        sphericalBumpWavefn q) =
      (Complex.I * (hbar : ℂ) * 2) *
        ∫ y in sphericalDomain, ((w y * (sphericalBump y * y 0) ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_restrict_mem isOpen_sphericalDomain.measurableSet).mono
      fun y hy ↦ ?_)
    have hy' := (mem_sphericalDomain_iff y).mp hy
    have hsin := Real.sin_pos_of_pos_of_lt_pi hy'.2.1 hy'.2.2.1
    have hvol := volumeFactor_sphericalMap hsin.le
    dsimp only
    rw [pd_vol_spherical_r hy, sphericalBumpWavefn_eq_bump]
    simp only [w, star_mul', Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
    rw [hvol]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [cNe hy'.1.ne', cNe hsin.ne']
  rw [hcongr] at hibp
  refine spherical_bump_int_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (cNe hh))
    two_ne_zero) w ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul
      (Real.continuous_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
    (fun y hy ↦ by
      rcases closedBall_witness_bounds hy with ⟨hr, hθ1, hθ2, _, _, _⟩
      exact mul_nonneg hr.le (Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2).le)
    (by simp [w, sphericalWitnessPt_apply_zero, sphericalWitnessPt_apply_one,
      Real.sin_pi_div_two]) hibp

/-- 3D non-Hermiticity witness for the naive radial vector momentum `vec_p_r` on
`sphericalDomain` when `hbar ≠ 0`. -/
theorem naiveMomVecComp_spherical_r_not_hermitian {hbar : ℝ} (hh : hbar ≠ 0) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffOn ℝ 1 ψ sphericalDomain ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ sphericalDomain ∧
      curvilinearVecInnerLeft sphericalMap sphericalDomain ψ
          (naiveMomVecComp hbar sphericalMap 0 ψ) ≠
        curvilinearVecInnerRight sphericalMap sphericalDomain
          (naiveMomVecComp hbar sphericalMap 0 ψ) ψ := by
  have hΦ2 : ContDiffOn ℝ 2 sphericalMap sphericalDomain :=
    contDiffOn_sphericalMap_sphericalDomain.of_le (by norm_num)
  have hψ1 : ContDiffOn ℝ 1 sphericalBumpWavefn sphericalDomain :=
    (contDiff_sphericalBumpWavefn.contDiffOn).of_le (by norm_num)
  refine ⟨sphericalBumpWavefn, hψ1, hasCompactSupport_sphericalBumpWavefn,
    tsupport_sphericalBumpWavefn_subset, fun heq ↦ ?_⟩
  have hibp := curvilinearVecInnerLeft_naiveMomVecComp_diag hbar isOpen_sphericalDomain hΦ2
    jacobianDet_sphericalMap_ne_zero_on 0 hψ1 hasCompactSupport_sphericalBumpWavefn
    tsupport_sphericalBumpWavefn_subset
  rw [heq, left_eq_add] at hibp
  have hcd_vol : ∀ y ∈ sphericalDomain, coordinateDeriv [0] (fun z ↦ volumeFactor sphericalMap z •
      contravariantBasis sphericalMap 0 z) y = (2 * y 0 * Real.sin (y 1)) • sphericalEr y := by
    intro y hy
    have hev : (fun z ↦ volumeFactor sphericalMap z • contravariantBasis sphericalMap 0 z)
        =ᶠ[nhds y] fun z ↦ (z 0 ^ 2 * Real.sin (z 1)) • sphericalEr z :=
      Filter.Eventually.mono (isOpen_sphericalDomain.mem_nhds hy) fun z hz ↦ by
        have hz' := (mem_sphericalDomain_iff z).mp hz
        have hs := Real.sin_pos_of_pos_of_lt_pi hz'.2.1 hz'.2.2.1
        dsimp only
        rw [volumeFactor_sphericalMap hs.le,
          contravariantBasis_sphericalMap_zero hz'.1.ne' hs.ne']
    rw [coordinateDeriv_congr_eventuallyEq hev 0]
    have hd0 := coord_proj_diff 0 y
    have hdsq : DifferentiableAt ℝ (fun z : R3 ↦ z 0 ^ 2) y := by
      simpa only [sq] using hd0.fun_mul hd0
    have hev2 : volumeFactor sphericalMap =ᶠ[nhds y] fun z : R3 ↦ z 0 ^ 2 * Real.sin (z 1) :=
      Filter.Eventually.mono (isOpen_sphericalDomain.mem_nhds hy) fun z hz ↦
        volumeFactor_sphericalMap
          (Real.sin_pos_of_pos_of_lt_pi ((mem_sphericalDomain_iff z).mp hz).2.1
            ((mem_sphericalDomain_iff z).mp hz).2.2.1).le
    have hpd := pd_vol_spherical_r hy
    rw [partialDeriv_congr_eventuallyEq hev2 0] at hpd
    rw [cd_smul (hdsq.fun_mul (diffAt_sin_coord1 y))
      (contDiff_sphericalEr.contDiffAt.differentiableAt (by norm_num)) 0,
      coordinateDeriv_zero_sphericalEr, smul_zero, add_zero, hpd]
  let w : R3 → ℝ := fun y ↦ y 0 * Real.sin (y 1) * (-sphericalEr y 0)
  let F : R3 → EuclideanSpace ℂ (Fin 3) := fun y ↦
    ((Complex.I * (hbar : ℂ) * 2) *
      ((y 0 * Real.sin (y 1) * (sphericalBump y * y 0) ^ 2 : ℝ) : ℂ)) •
        toComplexVec (sphericalEr y)
  have hF_cont : Continuous F := (continuous_const.mul (Complex.continuous_ofReal.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul
      (Real.continuous_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).mul
      ((sphericalBump.continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).pow 2)))).smul
    ((toComplexVecCLM 3).continuous.comp contDiff_sphericalEr.continuous |> fun hc ↦ by
      simpa only [Function.comp_def, toComplexVecCLM_apply] using hc)
  have hF_int : IntegrableOn F sphericalDomain volume :=
    integrableOn_closedBall_zero hF_cont fun y hy ↦ by
      simp [F, sphericalBump.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr hy)).le]
  have hInt : IntegrableOn (fun y ↦ ((volumeFactor sphericalMap y : ℂ) * sphericalBumpWavefn y) •
      conjVec (((-Complex.I * (hbar : ℂ) * (((volumeFactor sphericalMap y)⁻¹ : ℝ) : ℂ)) *
        sphericalBumpWavefn y) • toComplexVec (coordinateDeriv [0] (fun z ↦
          volumeFactor sphericalMap z • contravariantBasis sphericalMap 0 z) y)))
      sphericalDomain volume := hF_int.congr_fun (fun y hy ↦ by
    have hy' := (mem_sphericalDomain_iff y).mp hy
    have hsin := Real.sin_pos_of_pos_of_lt_pi hy'.2.1 hy'.2.2.1
    have hvol := volumeFactor_sphericalMap hsin.le
    dsimp only [F]
    rw [hcd_vol y hy, toComplexVec_smul, smul_smul, conjVec_smul, conjVec_toComplexVec,
      smul_smul, sphericalBumpWavefn_eq_bump]; congr 1
    simp only [star_mul', Complex.star_def, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [hvol]; simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    field_simp [cNe hy'.1.ne', cNe hsin.ne']) isOpen_sphericalDomain.measurableSet
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hibp
  rw [curvilinearVecInnerRight_apply hInt 0, PiLp.zero_apply] at h0
  have hcongr : ∫ q in sphericalDomain, (volumeFactor sphericalMap q : ℂ) *
      star ((((-Complex.I * (hbar : ℂ) * (((volumeFactor sphericalMap q)⁻¹ : ℝ) : ℂ)) *
        sphericalBumpWavefn q) • toComplexVec (coordinateDeriv [0] (fun z ↦
          volumeFactor sphericalMap z • contravariantBasis sphericalMap 0 z) q)) 0) *
        sphericalBumpWavefn q =
      (-Complex.I * (hbar : ℂ) * 2) *
        ∫ y in sphericalDomain, ((w y * (sphericalBump y * y 0) ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_restrict_mem isOpen_sphericalDomain.measurableSet).mono
      fun y hy ↦ ?_)
    have hy' := (mem_sphericalDomain_iff y).mp hy
    have hsin := Real.sin_pos_of_pos_of_lt_pi hy'.2.1 hy'.2.2.1
    have hvol := volumeFactor_sphericalMap hsin.le
    dsimp only; rw [hcd_vol y hy, sphericalBumpWavefn_eq_bump]
    simp only [w, PiLp.smul_apply, smul_eq_mul, toComplexVec_apply, star_mul', Complex.star_def,
      map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [hvol]; simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [cNe hy'.1.ne', cNe hsin.ne']
  rw [hcongr] at h0
  refine spherical_bump_int_ne_zero (mul_ne_zero (ihbarNe hh) two_ne_zero) w
    ((((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul
      (Real.continuous_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp contDiff_sphericalEr.continuous).neg))
    (fun y hy ↦ by
      rcases closedBall_witness_bounds hy with ⟨hr, hθ1, hθ2, hφ1, hφ2, _⟩
      have hcos : Real.cos (y 2) < 0 := by
        have hs : 0 < Real.sin (y 2 - Real.pi / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hce : Real.cos (y 2) = -Real.sin (y 2 - Real.pi / 2) := by
          rw [show y 2 = Real.pi / 2 + (y 2 - Real.pi / 2) by ring, Real.cos_add,
            Real.cos_pi_div_two, Real.sin_pi_div_two]
          ring
        linarith
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ1 hθ2
      have her : 0 < -sphericalEr y 0 := by rw [sphericalEr_apply_zero]; nlinarith
      exact mul_nonneg (mul_nonneg hr.le hsin.le) her.le)
    (by simp [w, sphericalWitnessPt_apply_zero, sphericalWitnessPt_apply_one,
      sphericalWitnessPt_apply_two, Real.sin_pi_div_two, Real.cos_pi]) h0

end NonVacuity

/-! ### Compiled source discrepancy counterexamples -/

section ErrataCounterexamples

/-- Using contravariant basis vectors `u^a` instead of covariant basis vectors `u_a` in `symDotProj`
fails to recover `canonMom` in polar coordinates on `polarDomain` for `polarWavefn₁` (both with
`hermitianMomVecComp` and with `naiveMomVecComp`). -/
theorem erratum_leaf_definition_contravariant_false {hbar : ℝ} (hh : hbar ≠ 0) :
    let q := polarCoord (3 / 2) (Real.pi / 2)
    q ∈ polarDomain ∧
      IsPolarAdmissible polarWavefn₁ ∧
      ContDiff ℝ 2 polarWavefn₁ ∧
      canonMom hbar polarMap 1 polarWavefn₁ q ≠
        symDotProj (fun y ↦ toComplexVec (contravariantBasis polarMap 1 y))
          (hermitianMomVecComp hbar polarMap 1) polarWavefn₁ q ∧
      canonMom hbar polarMap 1 polarWavefn₁ q ≠
        symDotProj (fun y ↦ toComplexVec (contravariantBasis polarMap 1 y))
          (naiveMomVecComp hbar polarMap 1) polarWavefn₁ q := by
  intro q
  have hmem := polarWitness_mem_polarDomain (3 / 2) (by norm_num)
  have hr : (0 : ℝ) < q 0 := ((mem_polarDomain_iff _).mp hmem).1
  have hr_ne := hr.ne'
  have hrc := cNe hr_ne
  have hev_y0 : ∀ᶠ y in nhds q, 0 < y 0 :=
    Filter.Eventually.mono (isOpen_polarDomain.mem_nhds hmem) fun y hy ↦
      ((mem_polarDomain_iff y).mp hy).1
  have hderiv : coordinateDeriv [1] polarWavefn₁ q = (3 / 2 : ℂ) := polarWavefn₁_derivs.2
  have hcanon : canonMom hbar polarMap 1 polarWavefn₁ q =
      (-Complex.I * (hbar : ℂ)) * (3 / 2 : ℂ) := by
    rw [canonMom_polar_phi hbar polarWavefn₁ hr, hderiv]
  have hdot_prod (m : Fin 2) :
      coordinateDeriv [1] (fun y ↦ toComplexVec (contravariantBasis polarMap 1 y) m *
        polarWavefn₁ y) q =
        ((q 0)⁻¹ : ℂ) * (-(polarEr q m : ℂ) * polarWavefn₁ q +
          (polarEphi q m : ℂ) * coordinateDeriv [1] polarWavefn₁ q) := by
    have hev : (fun y ↦ toComplexVec (contravariantBasis polarMap 1 y) m * polarWavefn₁ y)
        =ᶠ[nhds q] fun y ↦ ((y 0 : ℂ)⁻¹ * (polarEphi y m : ℂ)) * polarWavefn₁ y := by
      filter_upwards [hev_y0] with y hy
      simp [contravariantBasis_polarMap_phi hy.ne']
    rw [coordinateDeriv_congr_eventuallyEq hev 1]
    have hd_r : DifferentiableAt ℝ (fun y : R2 ↦ (y 0 : ℂ)⁻¹) q :=
      (Complex.ofRealCLM.differentiableAt.comp q (coord_proj_diff 0 q)).inv hrc
    have hd_ep_r : DifferentiableAt ℝ polarEphi q :=
      (contDiff_polarEphi (n := 1)).differentiable (by norm_num) q
    have hd_ep : DifferentiableAt ℝ (fun y : R2 ↦ (polarEphi y m : ℂ)) q :=
      Complex.ofRealCLM.differentiableAt.comp q
        ((EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp q hd_ep_r)
    have hd_ψ : DifferentiableAt ℝ polarWavefn₁ q :=
      (contDiff_polarWavefn₁.contDiffAt).differentiableAt (by norm_num)
    have hd_inv : coordinateDeriv [1] (fun y : R2 ↦ (y 0 : ℂ)⁻¹) q = 0 := by
      have hreal : DifferentiableAt ℝ (fun y : R2 ↦ (y 0)⁻¹) q :=
        (coord_proj_diff 0 q).inv hr_ne
      rw [show (fun y : R2 ↦ (y 0 : ℂ)⁻¹) = fun y : R2 ↦ (((y 0)⁻¹ : ℝ) : ℂ) from
          funext fun _ ↦ (Complex.ofReal_inv _).symm,
        coordinateDeriv_ofReal hreal 1,
        partialDeriv_inv (coord_proj_diff 0 q) hr_ne 1, partialDeriv_coord]
      simp
    have hd_ep1 : coordinateDeriv [1] (fun y : R2 ↦ (polarEphi y m : ℂ)) q =
        -(polarEr q m : ℂ) := by
      rw [cd_vecC_apply hd_ep_r 1 m, coordinateDeriv_polarEphi_phi]; simp
    rw [coordinateDeriv_mul_complex (hd_r.fun_mul hd_ep) hd_ψ 1,
      coordinateDeriv_mul_complex hd_r hd_ep 1, hd_inv, hd_ep1]
    simp; ring
  have hprojH : symDotProj (fun y ↦ toComplexVec (contravariantBasis polarMap 1 y))
      (hermitianMomVecComp hbar polarMap 1) polarWavefn₁ q =
      (-Complex.I * (hbar : ℂ)) * (((q 0)⁻¹ : ℂ) ^ 2 * (3 / 2 : ℂ)) := by
    rw [symDotProj_def, complexDot_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [hermitianMomVecComp_polar_phi hbar _ hr, hdot_prod,
      contravariantBasis_polarMap_phi hr_ne, hderiv]
    simp only [q, polarCoord_apply_zero, polarCoord_apply_one, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, toComplexVec_apply, polarEr_apply_zero, polarEr_apply_one,
      polarEphi_apply_zero, polarEphi_apply_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num; ring
  have hprojN : symDotProj (fun y ↦ toComplexVec (contravariantBasis polarMap 1 y))
      (naiveMomVecComp hbar polarMap 1) polarWavefn₁ q =
      (-Complex.I * (hbar : ℂ)) * (((q 0)⁻¹ : ℂ) ^ 2 * (3 / 2 : ℂ)) := by
    rw [symDotProj_def, complexDot_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [naiveMomVecComp_apply, hdot_prod, contravariantBasis_polarMap_phi hr_ne, hderiv]
    simp only [q, polarCoord_apply_zero, polarCoord_apply_one, PiLp.smul_apply, smul_eq_mul,
      toComplexVec_apply, polarEr_apply_zero, polarEr_apply_one, polarEphi_apply_zero,
      polarEphi_apply_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num; ring
  have hne : (-Complex.I * (hbar : ℂ)) * (3 / 2 : ℂ) ≠
      (-Complex.I * (hbar : ℂ)) * (((q 0)⁻¹ : ℂ) ^ 2 * (3 / 2 : ℂ)) := by
    rw [show q 0 = 3 / 2 from polarCoord_apply_zero _ _]
    intro h
    have h1 := mul_left_cancel₀ (ihbarNe hh) h
    norm_num at h1
  refine ⟨hmem, isPolarAdmissible_polarWavefn₁, contDiff_polarWavefn₁, ?_, ?_⟩
  · rw [hcanon, hprojH]; exact hne
  · rw [hcanon, hprojN]; exact hne

/-- Global `C^∞` diffeomorphism `cubicWarpMap(q₀, q₁, q₂) = (q₀ + q₀³, q₁, q₂)` with strictly
positive Jacobian determinant `1 + 3 q₀² ≥ 1` and nonzero diagonal Christoffel symbol `Γ⁰₀₀`. -/
noncomputable def cubicWarpMap (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q 0 + q 0 ^ 3, q 1, q 2]

theorem cubicWarpMap_def (q : EuclideanSpace ℝ (Fin 3)) :
    cubicWarpMap q = WithLp.toLp 2 ![q 0 + q 0 ^ 3, q 1, q 2] := (rfl)

@[simp]
theorem cubicWarpMap_apply_zero (q : EuclideanSpace ℝ (Fin 3)) :
    cubicWarpMap q 0 = q 0 + q 0 ^ 3 := (rfl)

@[simp]
theorem cubicWarpMap_apply_one (q : EuclideanSpace ℝ (Fin 3)) : cubicWarpMap q 1 = q 1 := (rfl)

@[simp]
theorem cubicWarpMap_apply_two (q : EuclideanSpace ℝ (Fin 3)) : cubicWarpMap q 2 = q 2 := (rfl)

private lemma cubic1D_strictMono : StrictMono (fun t : ℝ ↦ t + t ^ 3) := fun a b hab ↦ by
  have hpos : 0 < 1 + a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
  have hfac : b + b ^ 3 - (a + a ^ 3) = (b - a) * (1 + a ^ 2 + a * b + b ^ 2) := by ring
  linarith [mul_pos (sub_pos.mpr hab) hpos]

private lemma cubic1D_surjective : Function.Surjective (fun t : ℝ ↦ t + t ^ 3) := fun c ↦ by
  set M : ℝ := |c| + 1
  have hM : 0 < M := by positivity
  have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM.le 3
  have hlo : -M + (-M) ^ 3 ≤ c := by
    have h1 : -M ≤ c := by linarith [neg_abs_le c]
    linarith [show (-M) ^ 3 = -M ^ 3 from by ring]
  have hhi : c ≤ M + M ^ 3 := by linarith [le_abs_self c]
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
    (by fun_prop : Continuous fun t : ℝ ↦ t + t ^ 3).continuousOn ⟨hlo, hhi⟩
  exact ⟨a, ha⟩

private lemma jacobianMatrix_cubicWarpMap (y : R3) :
    jacobianMatrix cubicWarpMap y = Matrix.diagonal ![1 + 3 * y 0 ^ 2, 1, 1] := by
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * y 0 ^ 2) (y 0) := by
    simpa [Nat.cast_ofNat] using hasDerivAt_pow 3 (y 0)
  have hd : HasDerivAt (fun t : ℝ ↦ t + t ^ 3) (1 + 3 * y 0 ^ 2) (y 0) :=
    (hasDerivAt_id (y 0)).fun_add h3
  have h0 (j : Fin 3) : jacobianMatrix cubicWarpMap y 0 j =
      if (0 : Fin 3) = j then 1 + 3 * y 0 ^ 2 else 0 := by
    rw [jacobianMatrix_apply, show (fun z : R3 ↦ cubicWarpMap z 0) = fun z ↦ z 0 + z 0 ^ 3 from
      funext cubicWarpMap_apply_zero, pd_comp_coord (i := j) (j := (0 : Fin 3)) hd]
  have h1 (j : Fin 3) : jacobianMatrix cubicWarpMap y 1 j = if (1 : Fin 3) = j then 1 else 0 := by
    rw [jacobianMatrix_apply, show (fun z : R3 ↦ cubicWarpMap z 1) = fun z ↦ z 1 from
      funext cubicWarpMap_apply_one, partialDeriv_coord, eq_comm]
  have h2 (j : Fin 3) : jacobianMatrix cubicWarpMap y 2 j = if (2 : Fin 3) = j then 1 else 0 := by
    rw [jacobianMatrix_apply, show (fun z : R3 ↦ cubicWarpMap z 2) = fun z ↦ z 2 from
      funext cubicWarpMap_apply_two, partialDeriv_coord, eq_comm]
  ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [h0]; fin_cases j <;> simp
  · rw [h1]; fin_cases j <;> simp
  · rw [h2]; fin_cases j <;> simp

/-- Christoffel symbols with all three indices equal need not vanish in general curvilinear
coordinates: the global `C^∞` diffeomorphism `cubicWarpMap` satisfies `det J(q) = 1 + 3 q₀² ≥ 1`
everywhere, yet `Γ⁰₀₀(1, 0, 0) = 3 / 2 ≠ 0`. -/
theorem erratum_christoffel_diag_nonzero :
    ContDiff ℝ ∞ cubicWarpMap ∧
      Function.Bijective cubicWarpMap ∧
      (∀ q : EuclideanSpace ℝ (Fin 3),
        jacobianDet cubicWarpMap q = 1 + 3 * q 0 ^ 2 ∧ 1 ≤ jacobianDet cubicWarpMap q) ∧
      christoffelSecond cubicWarpMap 0 0 0 (WithLp.toLp 2 ![1, 0, 0]) = 3 / 2 ∧
      christoffelSecond cubicWarpMap 0 0 0 (WithLp.toLp 2 ![1, 0, 0]) ≠ 0 := by
  have hcontDiff : ContDiff ℝ ∞ cubicWarpMap := by
    rw [show cubicWarpMap = fun q : R3 ↦ (q 0 + q 0 ^ 3) • EuclideanSpace.single 0 1 +
        q 1 • EuclideanSpace.single 1 1 + q 2 • EuclideanSpace.single 2 1 from by
      funext q; ext m; fin_cases m <;> simp]
    exact ((((coord_proj_contDiff 0).add ((coord_proj_contDiff 0).pow 3)).smul contDiff_const).add
      ((coord_proj_contDiff 1).smul contDiff_const)).add
      ((coord_proj_contDiff 2).smul contDiff_const)
  have hbij : Function.Bijective cubicWarpMap := by
    refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
    · have h0 := congrArg (fun v : R3 ↦ v 0) hxy
      have h1 := congrArg (fun v : R3 ↦ v 1) hxy
      have h2 := congrArg (fun v : R3 ↦ v 2) hxy
      simp only [cubicWarpMap_apply_zero, cubicWarpMap_apply_one, cubicWarpMap_apply_two]
        at h0 h1 h2
      ext m; fin_cases m <;> [exact cubic1D_strictMono.injective h0; exact h1; exact h2]
    · obtain ⟨t, ht⟩ := cubic1D_surjective (w 0)
      exact ⟨WithLp.toLp 2 ![t, w 1, w 2], by ext m; fin_cases m <;> simp [ht]⟩
  have hdet : ∀ q : R3,
      jacobianDet cubicWarpMap q = 1 + 3 * q 0 ^ 2 ∧ 1 ≤ jacobianDet cubicWarpMap q := fun q ↦ by
    have hd : jacobianDet cubicWarpMap q = 1 + 3 * q 0 ^ 2 := by
      rw [jacobianDet_eq_det, jacobianMatrix_cubicWarpMap]
      simp [Matrix.det_diagonal, Fin.prod_univ_three]
    exact ⟨hd, by rw [hd]; linarith [sq_nonneg (q 0)]⟩
  set q₀ : R3 := WithLp.toLp 2 ![1, 0, 0]
  have hΦ1 := hcontDiff.contDiffAt.differentiableAt (by norm_num) (x := q₀)
  have hJ0 : jacobianDet cubicWarpMap q₀ ≠ 0 := by linarith [(hdet q₀).2]
  have hcontra0 : contravariantBasis cubicWarpMap 0 q₀ 0 = 1 / 4 := by
    rw [contravariantBasis_apply_eq_invJacobian hΦ1 hJ0 0 0, jacobianMatrix_cubicWarpMap]
    have hdiag : (Matrix.diagonal ![1 + 3 * q₀ 0 ^ 2, 1, 1])⁻¹ =
        Matrix.diagonal ![(1 + 3 * q₀ 0 ^ 2)⁻¹, 1, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      field_simp [show (1 + 3 * q₀ 0 ^ 2 : ℝ) ≠ 0 by linarith [sq_nonneg (q₀ 0)]]
    rw [hdiag]; simp [q₀]; norm_num
  have hcov_deriv : coordinateDeriv [0] (covariantBasis cubicWarpMap 0) q₀ =
      (6 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    have hcov_fun : covariantBasis cubicWarpMap 0 =
        fun y : R3 ↦ (1 + 3 * y 0 ^ 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      funext y; ext m
      rw [covariantBasis_apply (hcontDiff.contDiffAt.differentiableAt (by norm_num)) 0 m,
        jacobianMatrix_cubicWarpMap]
      fin_cases m <;> simp
    rw [hcov_fun]
    have hp : HasFDerivAt (fun y : R3 ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ) q₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have hsq : HasFDerivAt (fun y : R3 ↦ y 0 ^ 2)
        ((2 * q₀ 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ)) q₀ := by
      convert hp.fun_mul hp using 1
      · ext y; ring
      · ext v; simp; ring
    have hfd0 : HasFDerivAt (fun y : R3 ↦ 1 + 3 * y 0 ^ 2)
        ((6 * q₀ 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ)) q₀ := by
      convert (hasFDerivAt_const (1 : ℝ) q₀).fun_add (hsq.const_mul 3) using 1
      ext v; simp; ring
    have hfd := hfd0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    rw [coordinateDeriv_cons, coordinateDeriv_nil, hfd.fderiv]; simp [q₀]
  have hG : christoffelSecond cubicWarpMap 0 0 0 q₀ = 3 / 2 := by
    rw [christoffelSecond_def, hcov_deriv, real_inner_smul_right, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp [hcontra0]; norm_num
  exact ⟨hcontDiff, hbij, hdet, hG, by rw [hG]; norm_num⟩

/-- Omitting the mass factor `m` on the right-hand side `(i ħ)⁻¹ [r, H]` fails for any
`mass ≠ 1` (`hbar ≠ 0`, `mass ≠ 0`) on `sphericalMap` at `sphericalWitnessPt` with
`sphericalBumpWavefn`. -/
theorem erratum_heisenberg_missing_mass_false {hbar mass : ℝ} (hh : hbar ≠ 0) (hm : mass ≠ 0)
    (hm1 : mass ≠ 1) (V : EuclideanSpace ℝ (Fin 3) → ℂ) :
    ((Complex.I * (hbar : ℂ))⁻¹ •
        vecScalarComm (posVecMul sphericalMap) (hamiltonian hbar mass V sphericalMap)
          sphericalBumpWavefn sphericalWitnessPt ≠
      momVec hbar sphericalMap sphericalBumpWavefn sphericalWitnessPt) := by
  have hmem := (mem_sphericalDomain_iff _).mp sphericalWitnessPt_mem_sphericalDomain
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hmem.2.1 hmem.2.2.1).ne'
  have hHeis := heisenberg_spherical hbar mass V hh hm hmem.1.ne' hsin
    (contDiff_sphericalBumpWavefn.contDiffAt.of_le (by norm_num))
  have hinv : (Complex.I * (hbar : ℂ))⁻¹ •
      vecScalarComm (posVecMul sphericalMap) (hamiltonian hbar mass V sphericalMap)
        sphericalBumpWavefn sphericalWitnessPt =
      ((mass : ℂ)⁻¹) • momVec hbar sphericalMap sphericalBumpWavefn sphericalWitnessPt := by
    rw [← hHeis.1.trans hHeis.2, smul_smul]; congr 1; field_simp [cNe hm]
  have hd (i : Fin 3) := cd_sphericalBumpWavefn_ball (Metric.mem_ball_self (by norm_num)) i
  have hmom0 : momVec hbar sphericalMap sphericalBumpWavefn sphericalWitnessPt 0 =
      Complex.I * (hbar : ℂ) := by
    rw [momVec_apply, Fin.sum_univ_three, hd 0, hd 1, hd 2,
      contravariantBasis_sphericalMap_zero hmem.1.ne' hsin, sphericalEr_apply_zero,
      sphericalWitnessPt_apply_one, sphericalWitnessPt_apply_two,
      Real.sin_pi_div_two, Real.cos_pi]
    simp
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) heq
  rw [hinv, PiLp.smul_apply, smul_eq_mul, hmom0] at h0
  have hmc : ((mass : ℂ)⁻¹) = 1 :=
    mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero (cNe hh)) (by simpa [one_mul] using h0)
  exact hm1 (Complex.ofReal_injective (by
    calc (mass : ℂ) = 1 * (mass : ℂ) := (one_mul _).symm
      _ = (mass : ℂ)⁻¹ * (mass : ℂ) := by rw [hmc]
      _ = 1 := inv_mul_cancel₀ (cNe hm)))

private lemma sphericalWitness_r_ne : sphericalWitnessPt 0 ≠ 0 := by
  rw [sphericalWitnessPt_apply_zero]; exact one_ne_zero

private lemma sphericalWitness_sin_ne : Real.sin (sphericalWitnessPt 1) ≠ 0 := by
  have hmem := (mem_sphericalDomain_iff _).mp sphericalWitnessPt_mem_sphericalDomain
  exact (Real.sin_pos_of_pos_of_lt_pi hmem.2.1 hmem.2.2.1).ne'

private lemma sphericalWitness_contDiffAt2 : ContDiffAt ℝ 2 sphericalMap sphericalWitnessPt :=
  contDiff_sphericalMap.contDiffAt.of_le (by norm_num)

private lemma sphericalWitness_jacobianDet_ne : jacobianDet sphericalMap sphericalWitnessPt ≠ 0 :=
  jacobianDet_sphericalMap_ne_zero sphericalWitness_r_ne sphericalWitness_sin_ne

private lemma sphericalBumpWavefn_deriv0_witness :
    coordinateDeriv [0] sphericalBumpWavefn sphericalWitnessPt = 1 := by
  simpa using cd_sphericalBumpWavefn_ball (Metric.mem_ball_self (by norm_num)) 0

private lemma canonMom_sphericalWitness_r (hbar : ℝ) :
    canonMom hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt =
      (-Complex.I * (hbar : ℂ)) * 2 := by
  rw [canonMom_spherical_r hbar sphericalWitness_r_ne sphericalWitness_sin_ne,
    sphericalBumpWavefn_deriv0_witness, sphericalWitnessPt_apply_zero,
    sphericalBumpWavefn_at_witness]
  norm_num

/-- Writing `p_1^H = ∂_1 + (1 / 2) Γ^k_{1k}` without the `-i ħ` factor fails for every
`hbar ≠ 0` on `sphericalMap` at `sphericalWitnessPt` with `sphericalBumpWavefn`. -/
theorem erratum_canonMom_missing_neg_i_hbar {hbar : ℝ} (hh : hbar ≠ 0) :
    canonMom hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt ≠
      symDeriv sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt ∧
    canonMom hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt ≠
      coordinateDeriv [0] sphericalBumpWavefn sphericalWitnessPt +
        (((2⁻¹ * ∑ k : Fin 3, christoffelSecond sphericalMap k 0 k sphericalWitnessPt : ℝ) : ℂ) *
          sphericalBumpWavefn sphericalWitnessPt) := by
  have hcan := canonMom_sphericalWitness_r hbar
  have hsym : symDeriv sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt = 2 := by
    have hc := hcan
    rw [canonMom_def] at hc
    exact mul_left_cancel₀ (ihbarNe hh) hc
  have hchr : coordinateDeriv [0] sphericalBumpWavefn sphericalWitnessPt +
      (((2⁻¹ * ∑ k : Fin 3, christoffelSecond sphericalMap k 0 k sphericalWitnessPt : ℝ) : ℂ) *
        sphericalBumpWavefn sphericalWitnessPt) = 2 := by
    have hc := canonMom_eq_christoffel hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt
      sphericalWitness_contDiffAt2 sphericalWitness_jacobianDet_ne
    rw [canonMom_def, hsym] at hc
    exact (mul_left_cancel₀ (ihbarNe hh) hc).symm
  have hne : (-Complex.I * (hbar : ℂ)) * 2 ≠ 2 := fun h ↦ by
    have h1 : -Complex.I * (hbar : ℂ) = 1 :=
      mul_right_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (h.trans (one_mul (2 : ℂ)).symm)
    have h2 : (hbar : ℂ) = Complex.I := by
      calc (hbar : ℂ) = -(Complex.I * Complex.I) * (hbar : ℂ) := by rw [Complex.I_mul_I]; ring
        _ = Complex.I * (-Complex.I * (hbar : ℂ)) := by ring
        _ = Complex.I := by rw [h1, mul_one]
    have him := congrArg Complex.im h2
    rw [Complex.ofReal_im, Complex.I_im] at him
    exact one_ne_zero him.symm
  exact ⟨by rw [hcan, hsym]; exact hne, by rw [hcan, hchr]; exact hne⟩

private lemma spherical_G110 : christoffelSecond sphericalMap 1 1 0 sphericalWitnessPt = 1 := by
  rw [christoffelSecond_def,
    contravariantBasis_sphericalMap_one sphericalWitness_r_ne sphericalWitness_sin_ne,
    (funext covariantBasis_sphericalMap_zero : covariantBasis sphericalMap 0 = sphericalEr),
    coordinateDeriv_one_sphericalEr, sphericalWitnessPt_apply_zero, real_inner_smul_left,
    inner_sphericalEtheta_self]
  norm_num

/-- The unsummed symmetrized contraction `(1 / 2) (u_a · p_b + p_b · u_a)` for `a ≠ b` does not
equal `p_a^H` (witnessed here at `a = 0, b = 1` on `sphericalMap` at `sphericalWitnessPt` with
`sphericalBumpWavefn`, both for `hermitianMomVecComp` and `naiveMomVecComp`). -/
theorem erratum_appendixA2_unsummed_false {hbar : ℝ} (hh : hbar ≠ 0) :
    canonMom hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt ≠
      symDotProj (fun y ↦ toComplexVec (covariantBasis sphericalMap 0 y))
        (hermitianMomVecComp hbar sphericalMap 1) sphericalBumpWavefn sphericalWitnessPt ∧
    canonMom hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt ≠
      symDotProj (fun y ↦ toComplexVec (covariantBasis sphericalMap 0 y))
        (naiveMomVecComp hbar sphericalMap 1) sphericalBumpWavefn sphericalWitnessPt := by
  have hψd : DifferentiableAt ℝ sphericalBumpWavefn sphericalWitnessPt :=
    contDiff_sphericalBumpWavefn.contDiffAt.differentiableAt (by norm_num)
  have hcan := canonMom_sphericalWitness_r hbar
  have hH : symDotProj (fun y ↦ toComplexVec (covariantBasis sphericalMap 0 y))
      (hermitianMomVecComp hbar sphericalMap 1) sphericalBumpWavefn sphericalWitnessPt = 0 := by
    rw [symDotProj_covariant_hermitianMomVecComp hbar sphericalMap 0 1 sphericalBumpWavefn
      sphericalWitnessPt sphericalWitness_contDiffAt2 sphericalWitness_jacobianDet_ne hψd]
    simp
  have hN : symDotProj (fun y ↦ toComplexVec (covariantBasis sphericalMap 0 y))
      (naiveMomVecComp hbar sphericalMap 1) sphericalBumpWavefn sphericalWitnessPt =
      (-Complex.I * (hbar : ℂ)) * (2⁻¹ : ℂ) := by
    rw [symDotProj_covariant_naiveMomVecComp hbar sphericalMap 0 1 sphericalBumpWavefn
      sphericalWitnessPt sphericalWitness_contDiffAt2 sphericalWitness_jacobianDet_ne hψd,
      spherical_G110, sphericalBumpWavefn_at_witness]
    simp
  refine ⟨?_, ?_⟩
  · rw [hcan, hH]; exact mul_ne_zero (ihbarNe hh) (two_ne_zero : (2 : ℂ) ≠ 0)
  · rw [hcan, hN]; intro h; have h1 := mul_left_cancel₀ (ihbarNe hh) h; norm_num at h1

/-- Dropping the `1 / 2` factor on `(∂_b u^b) Ψ` in the expanded action of `vec_p_b^H Ψ` fails
for `b = 1` on `sphericalMap` at `sphericalWitnessPt` with `sphericalBumpWavefn` and `hbar ≠ 0`. -/
theorem erratum_p_on_psi_missing_half_false {hbar : ℝ} (hh : hbar ≠ 0) :
    hermitianMomVecComp hbar sphericalMap 1 sphericalBumpWavefn sphericalWitnessPt ≠
      (-Complex.I * (hbar : ℂ)) •
        (coordinateDeriv [1] sphericalBumpWavefn sphericalWitnessPt •
            toComplexVec (contravariantBasis sphericalMap 1 sphericalWitnessPt) +
          ((((2 * volumeFactor sphericalMap sphericalWitnessPt)⁻¹ *
            partialDeriv 1 (volumeFactor sphericalMap) sphericalWitnessPt : ℝ) : ℂ) *
            sphericalBumpWavefn sphericalWitnessPt) •
            toComplexVec (contravariantBasis sphericalMap 1 sphericalWitnessPt) +
          sphericalBumpWavefn sphericalWitnessPt •
            toComplexVec (coordinateDeriv [1] (contravariantBasis sphericalMap 1)
              sphericalWitnessPt)) := by
  have hcdu1 : coordinateDeriv [1] (contravariantBasis sphericalMap 1) sphericalWitnessPt =
      -sphericalEr sphericalWitnessPt := by
    have hev : contravariantBasis sphericalMap 1 =ᶠ[nhds sphericalWitnessPt]
        fun y : R3 ↦ (y 0)⁻¹ • sphericalEtheta y :=
      Filter.Eventually.mono
        (isOpen_sphericalDomain.mem_nhds sphericalWitnessPt_mem_sphericalDomain)
        fun y hy ↦ by
          have hy' := (mem_sphericalDomain_iff y).mp hy
          exact contravariantBasis_sphericalMap_one hy'.1.ne'
            (Real.sin_pos_of_pos_of_lt_pi hy'.2.1 hy'.2.2.1).ne'
    have hd_inv : DifferentiableAt ℝ (fun y : R3 ↦ (y 0)⁻¹) sphericalWitnessPt :=
      (coord_proj_diff 0 sphericalWitnessPt).inv sphericalWitness_r_ne
    have hpd0 : partialDeriv 1 (fun y : R3 ↦ (y 0)⁻¹) sphericalWitnessPt = 0 := by
      rw [partialDeriv_inv (coord_proj_diff 0 sphericalWitnessPt) sphericalWitness_r_ne 1,
        partialDeriv_coord]
      simp
    rw [coordinateDeriv_congr_eventuallyEq hev 1,
      cd_smul hd_inv (contDiff_sphericalEtheta.contDiffAt.differentiableAt (by norm_num)) 1,
      hpd0, coordinateDeriv_one_sphericalEtheta, sphericalWitnessPt_apply_zero]
    simp
  intro heq
  rw [hermitianMomVecComp_expanded_action hbar sphericalMap 1 sphericalBumpWavefn
    sphericalWitnessPt sphericalWitness_contDiffAt2 sphericalWitness_jacobianDet_ne] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) heq
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, toComplexVec_apply, hcdu1,
    PiLp.neg_apply, sphericalEr_apply_zero, sphericalWitnessPt_apply_one,
    sphericalWitnessPt_apply_two, Real.sin_pi_div_two, Real.cos_pi,
    sphericalBumpWavefn_at_witness] at h0
  have h1 := mul_left_cancel₀ (ihbarNe hh) h0
  norm_num at h1

/-- Contracting `u_a · p_b^H Ψ` or `u_a · p Ψ` without symmetrization fails to recover `p_a^H Ψ`
on `sphericalMap` at `sphericalWitnessPt` with `sphericalBumpWavefn` (`hbar ≠ 0`), both for fixed
`a ≠ b` (`a = 0, b = 1`) and when summed over `b` (`∑ b, p_b^H Ψ = p Ψ`). -/
theorem erratum_unsymmetrized_dot_false {hbar : ℝ} (hh : hbar ≠ 0) :
    complexDot (toComplexVec (covariantBasis sphericalMap 0 sphericalWitnessPt))
        (hermitianMomVecComp hbar sphericalMap 1 sphericalBumpWavefn sphericalWitnessPt) ≠
      canonMom hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt ∧
    complexDot (toComplexVec (covariantBasis sphericalMap 0 sphericalWitnessPt))
        (∑ b : Fin 3,
          hermitianMomVecComp hbar sphericalMap b sphericalBumpWavefn sphericalWitnessPt) ≠
      canonMom hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt ∧
    complexDot (toComplexVec (covariantBasis sphericalMap 0 sphericalWitnessPt))
        (momVec hbar sphericalMap sphericalBumpWavefn sphericalWitnessPt) ≠
      canonMom hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt := by
  have hΦ1 := sphericalWitness_contDiffAt2.differentiableAt (by norm_num)
  have hcan := canonMom_sphericalWitness_r hbar
  have hdot01 : complexDot (toComplexVec (covariantBasis sphericalMap 0 sphericalWitnessPt))
      (hermitianMomVecComp hbar sphericalMap 1 sphericalBumpWavefn sphericalWitnessPt) =
      (-Complex.I * (hbar : ℂ)) * (-(2⁻¹ : ℂ)) := by
    rw [(complexDot_covariant_hermitianMomVecComp hbar sphericalMap 0 1 sphericalBumpWavefn
      sphericalWitnessPt sphericalWitness_contDiffAt2 sphericalWitness_jacobianDet_ne).2,
      spherical_G110, sphericalBumpWavefn_at_witness]
    simp
  have hdot_full : complexDot (toComplexVec (covariantBasis sphericalMap 0 sphericalWitnessPt))
      (momVec hbar sphericalMap sphericalBumpWavefn sphericalWitnessPt) =
      (-Complex.I * (hbar : ℂ)) * 1 := by
    rw [complexDot_covariant_momVec hbar sphericalMap 0 sphericalBumpWavefn sphericalWitnessPt
      hΦ1 sphericalWitness_jacobianDet_ne, sphericalBumpWavefn_deriv0_witness]
  have hsum_eq : (∑ b : Fin 3,
      hermitianMomVecComp hbar sphericalMap b sphericalBumpWavefn sphericalWitnessPt) =
      momVec hbar sphericalMap sphericalBumpWavefn sphericalWitnessPt := by
    rw [Fin.sum_univ_three,
      hermitianMomVecComp_spherical_sum hbar sphericalWitness_r_ne sphericalWitness_sin_ne]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdot01, hcan]; intro h; have h1 := mul_left_cancel₀ (ihbarNe hh) h; norm_num at h1
  · rw [hsum_eq, hdot_full, hcan]
    intro h; have h1 := mul_left_cancel₀ (ihbarNe hh) h; norm_num at h1
  · rw [hdot_full, hcan]; intro h; have h1 := mul_left_cancel₀ (ihbarNe hh) h; norm_num at h1

/-- Pulling `Γ^b_{ak}` outside the anticommutator `(u^k p_b^H + p_b^H u^k)` drops
`∂_b Γ^b_{ak}`, witnessed directly on `sphericalMap` at `sphericalWitnessPt = (1, π/2, π)` for
`a = 1 (θ)`, `b = 0 (r)`, and `sphericalBumpWavefn`. -/
theorem erratum_cr2_missing_christoffel_deriv_false {hbar : ℝ} (hh : hbar ≠ 0) :
    scalarVecComm (canonMom hbar sphericalMap 1) (hermitianMomVecComp hbar sphericalMap 0)
        sphericalBumpWavefn sphericalWitnessPt ≠
      (Complex.I * (hbar : ℂ)) • ∑ k : Fin 3,
        (christoffelSecond sphericalMap 0 1 k sphericalWitnessPt : ℂ) •
          symVecScalarOp (fun y ↦ toComplexVec (contravariantBasis sphericalMap k y))
            (canonMom hbar sphericalMap 0) sphericalBumpWavefn sphericalWitnessPt := by
  have hmem := (mem_sphericalDomain_iff _).mp sphericalWitnessPt_mem_sphericalDomain
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hmem.2.1 hmem.2.2.1).ne'
  have hdom : ∀ᶠ y in nhds sphericalWitnessPt, y ∈ sphericalDomain :=
    isOpen_sphericalDomain.mem_nhds sphericalWitnessPt_mem_sphericalDomain
  have hθ_ball : ∀ᶠ y in nhds sphericalWitnessPt, y ∈ Metric.ball sphericalWitnessPt (1 / 4) :=
    Metric.ball_mem_nhds sphericalWitnessPt (by norm_num)
  have hG0 : christoffelSecond sphericalMap 0 1 0 sphericalWitnessPt = 0 := by
    rw [christoffelSecond_def, contravariantBasis_sphericalMap_zero hmem.1.ne' hsin,
      (funext covariantBasis_sphericalMap_zero : covariantBasis sphericalMap 0 = sphericalEr),
      coordinateDeriv_one_sphericalEr, inner_sphericalEr_sphericalEtheta]
  have hG1 : christoffelSecond sphericalMap 0 1 1 sphericalWitnessPt = -1 := by
    rw [christoffelSecond_def, contravariantBasis_sphericalMap_zero hmem.1.ne' hsin,
      (funext covariantBasis_sphericalMap_one :
        covariantBasis sphericalMap 1 = fun y ↦ y 0 • sphericalEtheta y),
      cd_smul (coord_proj_diff 0 sphericalWitnessPt)
        (contDiff_sphericalEtheta.contDiffAt.differentiableAt (by norm_num)) 1,
      partialDeriv_coord, coordinateDeriv_one_sphericalEtheta, sphericalWitnessPt_apply_zero]
    simp only [Fin.zero_ne_one, ↓reduceIte, zero_smul, zero_add, one_smul, inner_neg_right,
      inner_sphericalEr_self]
  have hG2 : christoffelSecond sphericalMap 0 1 2 sphericalWitnessPt = 0 := by
    rw [christoffelSecond_def, contravariantBasis_sphericalMap_zero hmem.1.ne' hsin,
      (funext covariantBasis_sphericalMap_two :
        covariantBasis sphericalMap 2 = fun y ↦ (y 0 * Real.sin (y 1)) • sphericalEphi y),
      cd_smul ((coord_proj_diff 0 sphericalWitnessPt).fun_mul
          (diffAt_sin_coord1 sphericalWitnessPt))
        (contDiff_sphericalEphi.contDiffAt.differentiableAt (by norm_num)) 1,
      coordinateDeriv_one_sphericalEphi, smul_zero, add_zero, real_inner_smul_right,
      inner_sphericalEr_sphericalEphi, mul_zero]
  have hL1 : canonMom hbar sphericalMap 1 (fun y ↦ hermitianMomVecComp hbar sphericalMap 0
      sphericalBumpWavefn y 2) sphericalWitnessPt =
      (-2 * (hbar : ℂ) ^ 2) * (sphericalEtheta sphericalWitnessPt 2 : ℂ) := by
    have hev : (fun y ↦ hermitianMomVecComp hbar sphericalMap 0 sphericalBumpWavefn y 2) =ᶠ[nhds
        sphericalWitnessPt] fun y ↦ (-2 * Complex.I * (hbar : ℂ)) * (sphericalEr y 2 : ℂ) := by
      filter_upwards [hdom, hθ_ball] with y hy hyb
      have hy' := (mem_sphericalDomain_iff y).mp hy
      have hd0y : coordinateDeriv [0] sphericalBumpWavefn y = 1 := by
        simpa using cd_sphericalBumpWavefn_ball hyb 0
      rw [hermitianMomVecComp_spherical_r hbar hy'.1.ne'
        (Real.sin_pos_of_pos_of_lt_pi hy'.2.1 hy'.2.2.1).ne',
        sphericalBumpWavefn_eq_of_mem_ball hyb, hd0y]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, toComplexVec_apply,
        Complex.ofReal_inv]
      field_simp [cNe hy'.1.ne']; ring
    have hEr := contDiff_sphericalEr.contDiffAt.differentiableAt (by norm_num)
      (x := sphericalWitnessPt)
    have hd_er : DifferentiableAt ℝ (fun y : R3 ↦ (sphericalEr y 2 : ℂ)) sphericalWitnessPt :=
      Complex.ofRealCLM.differentiableAt.comp sphericalWitnessPt
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp sphericalWitnessPt hEr)
    rw [canonMom_spherical_theta hbar hmem.1.ne' hsin, coordinateDeriv_congr_eventuallyEq hev 1,
      hev.eq_of_nhds,
      show (fun y : R3 ↦ (-2 * Complex.I * (hbar : ℂ)) * (sphericalEr y 2 : ℂ)) =
        fun y ↦ (-2 * Complex.I * (hbar : ℂ)) • (sphericalEr y 2 : ℂ) from rfl,
      coordinateDeriv_const_smul_complex (-2 * Complex.I * (hbar : ℂ)) hd_er 1,
      cd_vecC_apply hEr 1 2, coordinateDeriv_one_sphericalEr,
      sphericalWitnessPt_apply_one, Real.cos_pi_div_two]
    simp only [smul_eq_mul, zero_div, mul_zero, Complex.ofReal_zero]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 2 * (hbar : ℂ) ^ 2 * (sphericalEtheta sphericalWitnessPt 2 : ℂ) * hI2
  have hL2 : hermitianMomVecComp hbar sphericalMap 0
      (canonMom hbar sphericalMap 1 sphericalBumpWavefn) sphericalWitnessPt 2 = 0 := by
    have hev : canonMom hbar sphericalMap 1 sphericalBumpWavefn =ᶠ[nhds sphericalWitnessPt]
        fun y ↦ (-Complex.I * (hbar : ℂ)) •
          (((2⁻¹ * (Real.cos (y 1) / Real.sin (y 1)) : ℝ) : ℂ) * (y 0 : ℂ)) := by
      filter_upwards [hdom, hθ_ball] with y hy hyb
      have hy' := (mem_sphericalDomain_iff y).mp hy
      have hd1y : coordinateDeriv [1] sphericalBumpWavefn y = 0 := by
        simpa using cd_sphericalBumpWavefn_ball hyb 1
      rw [canonMom_spherical_theta hbar hy'.1.ne'
        (Real.sin_pos_of_pos_of_lt_pi hy'.2.1 hy'.2.2.1).ne', hd1y,
        sphericalBumpWavefn_eq_of_mem_ball hyb, zero_add]
      simp only [smul_eq_mul]
    have hval0 : canonMom hbar sphericalMap 1 sphericalBumpWavefn sphericalWitnessPt = 0 := by
      rw [hev.eq_of_nhds, sphericalWitnessPt_apply_one, Real.cos_pi_div_two]; simp
    have hq : DifferentiableAt ℝ (fun y : R3 ↦ Real.cos (y 1) / Real.sin (y 1))
        sphericalWitnessPt := by
      have hq0 : DifferentiableAt ℝ (fun y : R3 ↦ Real.cos (y 1) * (Real.sin (y 1))⁻¹)
          sphericalWitnessPt :=
        (diffAt_cos_coord1 sphericalWitnessPt).fun_mul
          ((diffAt_sin_coord1 sphericalWitnessPt).inv hsin)
      simpa only [div_eq_mul_inv] using hq0
    have hd_cot : DifferentiableAt ℝ
        (fun y : R3 ↦ ((2⁻¹ * (Real.cos (y 1) / Real.sin (y 1)) : ℝ) : ℂ))
        sphericalWitnessPt :=
      Complex.ofRealCLM.differentiableAt.comp sphericalWitnessPt (hq.const_mul 2⁻¹)
    have hd_cot0 : coordinateDeriv [0] (fun y : R3 ↦
        ((2⁻¹ * (Real.cos (y 1) / Real.sin (y 1)) : ℝ) : ℂ)) sphericalWitnessPt = 0 := by
      rw [coordinateDeriv_ofReal (hq.const_mul 2⁻¹) 0, partialDeriv_const_mul,
        partialDeriv_div (diffAt_cos_coord1 sphericalWitnessPt)
          (diffAt_sin_coord1 sphericalWitnessPt) hsin 0,
        pd_cos_coord1 0 sphericalWitnessPt, pd_sin_coord1 0 sphericalWitnessPt]
      simp
    have hd_y0 : DifferentiableAt ℝ (fun y : R3 ↦ (y 0 : ℂ)) sphericalWitnessPt :=
      Complex.ofRealCLM.differentiableAt.comp sphericalWitnessPt
        (coord_proj_diff 0 sphericalWitnessPt)
    have hcd0 : coordinateDeriv [0] (canonMom hbar sphericalMap 1 sphericalBumpWavefn)
        sphericalWitnessPt = 0 := by
      rw [coordinateDeriv_congr_eventuallyEq hev 0,
        coordinateDeriv_const_smul_complex (-Complex.I * (hbar : ℂ)) (hd_cot.fun_mul hd_y0) 0,
        coordinateDeriv_mul_complex hd_cot hd_y0 0, hd_cot0, sphericalWitnessPt_apply_one,
        Real.cos_pi_div_two]
      simp
    rw [hermitianMomVecComp_spherical_r hbar hmem.1.ne' hsin, hval0, hcd0]; simp
  have hR_eval : symVecScalarOp (fun y ↦ toComplexVec (contravariantBasis sphericalMap 1 y))
      (canonMom hbar sphericalMap 0) sphericalBumpWavefn sphericalWitnessPt 2 =
      (-Complex.I * (hbar : ℂ)) * (3 / 2 : ℂ) * (sphericalEtheta sphericalWitnessPt 2 : ℂ) := by
    have hev_prod : (fun y : R3 ↦ sphericalBumpWavefn y *
        toComplexVec (contravariantBasis sphericalMap 1 y) 2) =ᶠ[nhds sphericalWitnessPt]
        fun y : R3 ↦ (sphericalEtheta y 2 : ℂ) := by
      filter_upwards [hdom, hθ_ball] with y hy hyb
      have hy' := (mem_sphericalDomain_iff y).mp hy
      rw [contravariantBasis_sphericalMap_one hy'.1.ne'
        (Real.sin_pos_of_pos_of_lt_pi hy'.2.1 hy'.2.2.1).ne',
        sphericalBumpWavefn_eq_of_mem_ball hyb]
      simp only [toComplexVec_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_inv]
      field_simp [cNe hy'.1.ne']
    have hcd_et0 : coordinateDeriv [0] (fun y : R3 ↦ (sphericalEtheta y 2 : ℂ))
        sphericalWitnessPt = 0 := by
      rw [cd_vecC_apply (contDiff_sphericalEtheta.contDiffAt.differentiableAt (by norm_num)) 0 2,
        coordinateDeriv_zero_sphericalEtheta]; simp
    have hd0 : coordinateDeriv [0] sphericalBumpWavefn sphericalWitnessPt = 1 := by
      simpa using cd_sphericalBumpWavefn_ball (Metric.mem_ball_self (by norm_num)) 0
    rw [symVecScalarOp_apply, canonMom_spherical_r hbar hmem.1.ne' hsin,
      canonMom_spherical_r hbar hmem.1.ne' hsin, coordinateDeriv_congr_eventuallyEq hev_prod 0,
      hev_prod.eq_of_nhds, hcd_et0, hd0, contravariantBasis_sphericalMap_one hmem.1.ne' hsin,
      sphericalWitnessPt_apply_zero, sphericalBumpWavefn_at_witness]
    simp only [toComplexVec_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one, inv_one,
      one_mul, zero_add]; ring
  intro heq
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) heq
  rw [scalarVecComm_apply, hL1, hL2, sub_zero, PiLp.smul_apply, smul_eq_mul,
    euclideanSpaceC_sum_apply, Fin.sum_univ_three, hG0, hG1, hG2] at h2
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_zero, zero_mul, zero_add, add_zero,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h2
  rw [hR_eval, sphericalEtheta_apply_two, sphericalWitnessPt_apply_one, Real.sin_pi_div_two] at h2
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at h2
  have hh2 : (hbar : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (cNe hh)
  have hsimp : (2 : ℂ) * (hbar : ℂ) ^ 2 = (3 / 2 : ℂ) * (hbar : ℂ) ^ 2 := by
    calc (2 : ℂ) * (hbar : ℂ) ^ 2 = (-2 * (hbar : ℂ) ^ 2) * (-1 : ℂ) := by ring
      _ = (Complex.I * (hbar : ℂ)) * -((-Complex.I * (hbar : ℂ)) * (3 / 2 : ℂ) * (-1 : ℂ)) := h2
      _ = -(Complex.I * Complex.I) * (hbar : ℂ) ^ 2 * (3 / 2 : ℂ) := by ring
      _ = (3 / 2 : ℂ) * (hbar : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
  have hc := mul_right_cancel₀ hh2 hsimp
  norm_num at hc

/-- Including an extra `1 / r` factor in front of `u^φ ∂_φ` in the polar Heisenberg velocity
expansion fails on `polarMap` at `polarCoord 2 (Real.pi / 2) ∈ polarDomain` for `hbar ≠ 0`,
`mass ≠ 0`. -/
theorem erratum_appendixA1_extra_inv_r_false {hbar mass : ℝ} (hh : hbar ≠ 0) (hm : mass ≠ 0)
    (V : EuclideanSpace ℝ (Fin 2) → ℂ) :
    let q := polarCoord 2 (Real.pi / 2)
    q ∈ polarDomain ∧
      ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℂ, IsPolarAdmissible ψ ∧ ContDiff ℝ 2 ψ ∧
        ((mass : ℂ) / (Complex.I * (hbar : ℂ))) •
            vecScalarComm (posVecMul polarMap) (hamiltonian hbar mass V polarMap) ψ q ≠
          (-Complex.I * (hbar : ℂ)) •
            (coordinateDeriv [0] ψ q • toComplexVec (contravariantBasis polarMap 0 q) +
              ((q 0 : ℂ)⁻¹) • (coordinateDeriv [1] ψ q •
                toComplexVec (contravariantBasis polarMap 1 q)) +
              (((2 * q 0 : ℝ)⁻¹ : ℝ) : ℂ) • (ψ q • toComplexVec
                (coordinateDeriv [0] (fun y ↦ y 0 • contravariantBasis polarMap 0 y) q +
                  coordinateDeriv [1] (fun y ↦ y 0 • contravariantBasis polarMap 1 y) q))) := by
  set q := polarCoord 2 (Real.pi / 2)
  let ψ : R2 → ℂ := polarBumpProd 2 (fun y ↦ y 1)
  have hmem := polarWitness_mem_polarDomain 2 (by norm_num)
  have hmem' := (mem_polarDomain_iff _).mp hmem
  have hcd := polarBumpProd_contDiff 2 (coord_proj_contDiff 1)
  have hev_ψ := polarBumpProd_ev 2 (fun y : R2 ↦ y 1)
  have hd0 : coordinateDeriv [0] ψ q = 0 := by
    rw [coordinateDeriv_congr_eventuallyEq hev_ψ 0,
      coordinateDeriv_ofReal (coord_proj_diff 1 q) 0, partialDeriv_coord]
    simp
  have hd1 : coordinateDeriv [1] ψ q = 1 := by
    rw [coordinateDeriv_congr_eventuallyEq hev_ψ 1,
      coordinateDeriv_ofReal (coord_proj_diff 1 q) 1, partialDeriv_coord]
    simp
  have hev_pos : ∀ᶠ y in nhds q, 0 < y 0 :=
    Filter.Eventually.mono (isOpen_polarDomain.mem_nhds hmem)
      fun y hy ↦ ((mem_polarDomain_iff y).mp hy).1
  have hvan : coordinateDeriv [0] (fun y ↦ y 0 • contravariantBasis polarMap 0 y) q +
      coordinateDeriv [1] (fun y ↦ y 0 • contravariantBasis polarMap 1 y) q = 0 := by
    have h0 : (fun y ↦ y 0 • contravariantBasis polarMap 0 y) =ᶠ[nhds q]
        fun y ↦ volumeFactor polarMap y • contravariantBasis polarMap 0 y :=
      hev_pos.mono fun y hy ↦ by dsimp only; rw [volumeFactor_polarMap hy.le]
    have h1 : (fun y ↦ y 0 • contravariantBasis polarMap 1 y) =ᶠ[nhds q]
        fun y ↦ volumeFactor polarMap y • contravariantBasis polarMap 1 y :=
      hev_pos.mono fun y hy ↦ by dsimp only; rw [volumeFactor_polarMap hy.le]
    rw [coordinateDeriv_congr_eventuallyEq h0 0, coordinateDeriv_congr_eventuallyEq h1 1,
      coordinateDeriv_volumeFactor_smul_contravariantBasis_r hmem'.1,
      coordinateDeriv_volumeFactor_smul_contravariantBasis_phi hmem'.1, add_neg_cancel]
  refine ⟨hmem, ψ, polarBumpProd_adm (by norm_num) (coord_proj_contDiff 1),
    hcd.of_le (by norm_num), fun heq ↦ ?_⟩
  rw [heisenberg_comm_polar_eq_momVec hh hm V hmem'.1 (hcd.contDiffAt.of_le (by norm_num)),
    hvan, toComplexVec_zero, smul_zero, smul_zero, add_zero, momVec_polarMap hbar _ hmem'.1.ne',
    hd0, hd1, contravariantBasis_polarMap_phi hmem'.1.ne', zero_smul, zero_add] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heq
  simp only [PiLp.smul_apply, smul_eq_mul, toComplexVec_apply, zero_smul, zero_add,
    polarEphi_apply_zero, polarCoord_apply_zero, polarCoord_apply_one, Real.sin_pi_div_two,
    q] at h0
  have h1 := mul_left_cancel₀ (ihbarNe hh) h0
  norm_num at h1

end ErrataCounterexamples

end Papers.arxiv_2606_24572

end
