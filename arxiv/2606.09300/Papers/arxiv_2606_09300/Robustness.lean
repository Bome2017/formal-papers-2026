module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo De Leonardis, Alessandro
   Mazzoccoli, Pierluigi Vellucci, "Chirp-Induced Non-Separable Gabor Windows on
   $\mathbb{R}^d$", arXiv:2606.09300, https://arxiv.org/abs/2606.09300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09300.ChirpTransport

/-!
# Robust Reconstruction Under Coefficient Noise and Chirp Transport

Formalization of Section 8.3 of De Leonardis–Mazzoccoli–Vellucci (`arXiv:2606.09300`):
- `prop:deterministic_robustness`: deterministic reconstruction error bounds for Bessel systems,
  approximately dual pairs, exact dual pairs, and canonical dual frames over additive subgroups
  via Weyl commutation (`eq:canonical_dual_noise_bound`).
- `prop:mse_finite`: exact bias–variance MSE decomposition for finite noisy Gabor measurements.
- `prop:robustness_transport`: invariance of approximate-dual errors and optimal Bessel bounds,
  together with equivariance of finite-section MSE under chirp transport.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2606_09300

/-! ### Deterministic robustness bounds and canonical dual bound (`prop:deterministic_robustness`)
-/

section DeterministicRobustness

variable {d : ℕ}

/-- **Deterministic robustness bound (`eq:deterministic_bound`)**: for Bessel Gabor systems
`G(g, Λ)` and `G(γ, Λ)` with `γ` having Bessel bound `Bγ`,
`‖f - D_{γ, Λ}(C_{g, Λ} f + η)‖ ≤ ‖(I - Θ_{g, γ, Λ}) f‖ + √Bγ * ‖η‖`. -/
theorem deterministic_reconstruction_bound
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : lp (fun _ : ↥Λ ↦ ℂ) 2) :
    ‖f - hγ.synthesisCLM (hg.analysisCLM f + η)‖ ≤
      ‖(ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
        mixedReconstructionCLM hg hγ) f‖ + √Bγ * ‖η‖ := by
  have hsub : f - hγ.synthesisCLM (hg.analysisCLM f + η) =
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
        mixedReconstructionCLM hg hγ) f - hγ.synthesisCLM η := by
    rw [map_add, ← mixedReconstructionCLM_apply hg hγ f, sub_apply, ContinuousLinearMap.id_apply]
    abel
  rw [hsub]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  exact (hγ.synthesisCLM.le_opNorm η).trans
    (mul_le_mul_of_nonneg_right hγ.norm_synthesisCLM_le (norm_nonneg η))

/-- **Approximate-dual deterministic bound (`eq:approx_dual_det_bound`)**:
`‖f - D_{γ, Λ}(C_{g, Λ} f + η)‖ ≤ approxDualError hg hγ * ‖f‖ + √Bγ * ‖η‖`. -/
theorem approx_dual_deterministic_bound
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : lp (fun _ : ↥Λ ↦ ℂ) 2) :
    ‖f - hγ.synthesisCLM (hg.analysisCLM f + η)‖ ≤
      approxDualError hg hγ * ‖f‖ + √Bγ * ‖η‖ := by
  refine (deterministic_reconstruction_bound hg hγ f η).trans ?_
  gcongr
  rw [approxDualError_def]
  exact (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
    mixedReconstructionCLM hg hγ).le_opNorm f

/-- **Exact-dual deterministic bound (`prop:deterministic_robustness`)**:
when `γ` is an exact dual window of `g` on `Λ`, the bias term vanishes. -/
theorem exact_dual_deterministic_bound
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ)
    (hd : IsDualGaborLp g γ Λ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : lp (fun _ : ↥Λ ↦ ℂ) 2) :
    ‖f - hγ.synthesisCLM (hg.analysisCLM f + η)‖ ≤ √Bγ * ‖η‖ := by
  have hid : mixedReconstructionCLM hg hγ = ContinuousLinearMap.id ℂ _ :=
    (isDualGaborLp_iff_mixedReconstructionCLM hg hγ).mp hd
  have hbd := deterministic_reconstruction_bound hg hγ f η
  rw [hid, sub_self] at hbd
  simpa only [zero_add, norm_zero, _root_.zero_apply] using hbd

/-- **Weyl commutation of the mixed Gabor reconstruction operator** on any additive subgroup
`L ≤ ℝᵈ × ℝᵈ`: `Θ_{g, γ, L} (π(p) f) = π(p) (Θ_{g, γ, L} f)` for all `p ∈ L`. -/
theorem mixedReconstructionCLM_timeFreqShiftLp_of_addSubgroup
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) Bg)
    (hγ : IsGaborBesselLp γ (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) Bγ)
    (p : ↥(L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    mixedReconstructionCLM hg hγ (Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 f) =
      Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 (mixedReconstructionCLM hg hγ f) := by
  let Lset : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := L
  let π := Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2
  let σ : ↥Lset ≃ ↥Lset := Equiv.addRight (p : ↥L)
  have hs1 : HasSum (fun q : ↥Lset ↦
        ⟪gaborSystemLp g Lset (σ q), π f⟫_ℂ • gaborSystemLp γ Lset (σ q))
      (mixedReconstructionCLM hg hγ (π f)) := by
    change HasSum ((fun r : ↥Lset ↦
        ⟪gaborSystemLp g Lset r, π f⟫_ℂ • gaborSystemLp γ Lset r) ∘ σ) _
    rw [σ.hasSum_iff (f := fun r : ↥Lset ↦
        ⟪gaborSystemLp g Lset r, π f⟫_ℂ • gaborSystemLp γ Lset r)]
    simpa only [mixedReconstructionCLM_apply, IsGaborBesselLp.analysisCLM_apply] using
      hγ.hasSum_synthesisCLM (hg.analysisCLM (π f))
  have hs2 : HasSum (fun q : ↥Lset ↦
        π (⟪gaborSystemLp g Lset q, f⟫_ℂ • gaborSystemLp γ Lset q))
      (π (mixedReconstructionCLM hg hγ f)) :=
    (by
      simpa only [mixedReconstructionCLM_apply, IsGaborBesselLp.analysisCLM_apply] using
        hγ.hasSum_synthesisCLM (hg.analysisCLM f) :
        HasSum _ (mixedReconstructionCLM hg hγ f)).map
      π.toLinearEquiv.toAddMonoidHom π.continuous
  have hterm : ∀ q : ↥Lset,
      ⟪gaborSystemLp g Lset (σ q), π f⟫_ℂ • gaborSystemLp γ Lset (σ q) =
        π (⟪gaborSystemLp g Lset q, f⟫_ℂ • gaborSystemLp γ Lset q) := fun q ↦ by
    have hσ1 : (σ q).1.1 = q.1.1 + p.1.1 := rfl
    have hσ2 : (σ q).1.2 = q.1.2 + p.1.2 := rfl
    have hleft : π.symm (gaborSystemLp g Lset (σ q)) =
        Complex.exp (2 * Real.pi * Complex.I * (⟪p.1.1, q.1.2⟫_ℝ : ℂ)) •
          gaborSystemLp g Lset q := by
      simp only [gaborSystemLp_apply, π, hσ1, hσ2, Gabor.Euclidean.timeFreqShiftLp_symm_apply,
        Gabor.Euclidean.timeFreqShiftLp_comp, smul_smul, ← Complex.exp_add]
      rw [show -p.1.1 + (q.1.1 + p.1.1) = q.1.1 by abel,
        show -p.1.2 + (q.1.2 + p.1.2) = q.1.2 by abel]
      congr 2
      rw [inner_neg_left, inner_add_right]
      push_cast
      ring
    have hright : π (gaborSystemLp γ Lset q) =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪p.1.1, q.1.2⟫_ℝ : ℂ)) •
          gaborSystemLp γ Lset (σ q) := by
      simp only [π, gaborSystemLp_apply, hσ1, hσ2, Gabor.Euclidean.timeFreqShiftLp_comp]
      rw [add_comm p.1.1 q.1.1, add_comm p.1.2 q.1.2]
    have hinner : ⟪gaborSystemLp g Lset (σ q), π f⟫_ℂ =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪p.1.1, q.1.2⟫_ℝ : ℂ)) *
          ⟪gaborSystemLp g Lset q, f⟫_ℂ := by
      rw [← π.symm.inner_map_map, π.symm_apply_apply, hleft, inner_smul_left]
      congr 1
      rw [← Complex.exp_conj]
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      ring
    rw [map_smul, hright, hinner, smul_smul, mul_comm]
  simp_rw [hterm] at hs1
  exact hs1.unique hs2

/-- Weyl commutation of the Gabor frame operator `hg.frameCLM` on any additive subgroup
`L ≤ ℝᵈ × ℝᵈ`. -/
theorem frameCLM_timeFreqShiftLp_of_addSubgroup
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hg : IsGaborBesselLp g (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) B)
    (p : ↥(L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    hg.frameCLM (Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 f) =
      Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 (hg.frameCLM f) := by
  rw [hg.frameCLM_eq_comp, ← mixedReconstructionCLM_def hg hg]
  exact mixedReconstructionCLM_timeFreqShiftLp_of_addSubgroup hg hg p f

/-- Weyl commutation of `hf.frameEquiv.symm` on any additive subgroup `L ≤ ℝᵈ × ℝᵈ`. -/
theorem frameEquiv_symm_timeFreqShiftLp_of_addSubgroup
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) A B)
    (p : ↥(L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    hf.frameEquiv.symm (Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 f) =
      Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 (hf.frameEquiv.symm f) := by
  apply hf.frameEquiv.injective
  rw [hf.frameEquiv.apply_symm_apply, hf.frameEquiv_apply,
    frameCLM_timeFreqShiftLp_of_addSubgroup hf.isGaborBesselLp p, ← hf.frameEquiv_apply,
    hf.frameEquiv.apply_symm_apply]

/-- Over any additive subgroup `L ≤ ℝᵈ × ℝᵈ`, the Gabor system generated by the canonical dual
window `canonicalDualLp hf` agrees with the Hilbert-frame canonical dual family `hf.dualFamily`. -/
theorem gaborSystemLp_canonicalDualLp_eq_dualFamily
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) A B) :
    gaborSystemLp (canonicalDualLp hf)
        (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      hf.toHilbertFrame.dualFamily := by
  funext p
  rw [gaborSystemLp_apply, canonicalDualLp_def,
    ← frameEquiv_symm_timeFreqShiftLp_of_addSubgroup hf p g, IsGaborFrameLp.frameEquiv_def,
    ← gaborSystemLp_apply g (L : Set _) p, InnerProductSpace.IsHilbertFrame.dualFamily_apply]

/-- Over an additive subgroup `L ≤ ℝᵈ × ℝᵈ`, the canonical dual window `canonicalDualLp hf` of
an `(A, B)`-Gabor frame generates an `A⁻¹`-Bessel Gabor system. -/
theorem isGaborBesselLp_canonicalDualLp_of_addSubgroup
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) A B) :
    IsGaborBesselLp (canonicalDualLp hf)
      (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) A⁻¹ := by
  rw [isGaborBesselLp_iff, gaborSystemLp_canonicalDualLp_eq_dualFamily hf]
  exact hf.toHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily

/-- Over an additive subgroup `L ≤ ℝᵈ × ℝᵈ`, the canonical dual window `canonicalDualLp hf` forms
a dual Gabor pair with `g`. -/
theorem isDualGaborLp_canonicalDualLp_of_addSubgroup
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) A B) :
    IsDualGaborLp g (canonicalDualLp hf)
      (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) := by
  rw [isDualGaborLp_iff, gaborSystemLp_canonicalDualLp_eq_dualFamily hf]
  exact hf.toHilbertFrame.isDualFrame_dualFamily

/-- **Canonical-dual deterministic noise bound (`eq:canonical_dual_noise_bound`)**:
for any additive subgroup `L ≤ ℝᵈ × ℝᵈ` and `(A, B)`-Gabor frame `G(g, L)`, reconstruction with the
canonical dual window `g̃ = S⁻¹ g` satisfies `‖f - D_{g̃, L}(C_{g, L} f + η)‖ ≤ (√A)⁻¹ * ‖η‖`. -/
theorem canonical_dual_deterministic_bound
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {A B : ℝ}
    (hf : IsGaborFrameLp g (L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) A B)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : lp (fun _ : ↥(L : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ↦ ℂ) 2) :
    ‖f - (isGaborBesselLp_canonicalDualLp_of_addSubgroup hf).synthesisCLM
        (hf.isGaborBesselLp.analysisCLM f + η)‖ ≤ (√A)⁻¹ * ‖η‖ := by
  have hbd := exact_dual_deterministic_bound hf.isGaborBesselLp
    (isGaborBesselLp_canonicalDualLp_of_addSubgroup hf)
    (isDualGaborLp_canonicalDualLp_of_addSubgroup hf) f η
  rwa [Real.sqrt_inv] at hbd

end DeterministicRobustness

/-! ### Mean-square error decomposition under finite noisy measurements (`prop:mse_finite`) -/

section FiniteMSE

variable {d : ℕ} {Ω : Type*}

/-- Finite-measurement noisy Gabor reconstruction estimator
`f̂_N(ω) := D_{γ, Λ_N}(C_{g, Λ_N} f + η(·, ω)) = ∑_{p ∈ Λ_N} (⟨f, π(p)g⟩ + η_p(ω)) π(p)γ`. -/
def noisyFiniteEstimator
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : ↥Λ_N → Ω → ℂ) (ω : Ω) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  finiteSynthesis γ Λ_N (fun p ↦ finiteAnalysis g Λ_N f p + η p ω)

theorem noisyFiniteEstimator_def
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : ↥Λ_N → Ω → ℂ) (ω : Ω) :
    noisyFiniteEstimator g γ Λ_N f η ω =
      finiteSynthesis γ Λ_N (fun p ↦ finiteAnalysis g Λ_N f p + η p ω) := by
  rfl

/-- Signal-plus-noise decomposition of `noisyFiniteEstimator`. -/
theorem noisyFiniteEstimator_eq_add
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : ↥Λ_N → Ω → ℂ) (ω : Ω) :
    noisyFiniteEstimator g γ Λ_N f η ω =
      finiteMixedOp g γ Λ_N f +
        ∑ p : ↥Λ_N, η p ω • Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 γ := by
  rw [noisyFiniteEstimator_def, finiteSynthesis_apply, finiteMixedOp_apply, finiteSynthesis_apply]
  simp_rw [add_smul, Finset.sum_add_distrib]

/-- **Exact MSE decomposition (`prop:mse_finite`)**: for zero-mean, uncorrelated `L²` noise
`{η_p}_{p ∈ Λ_N}` with variance `σ²`,
`𝔼‖f - f̂_N‖² = ‖(I - Θ_{g, γ, Λ_N}) f‖² + σ² * |Λ_N| * ‖γ‖²`. -/
theorem mse_finite_decomposition [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : ↥Λ_N → Ω → ℂ) (σ : ℝ)
    (hη_mem : ∀ p, MemLp (η p) 2 (volume : Measure Ω))
    (hη_mean : ∀ p, (∫ ω, η p ω) = 0)
    (hη_cov : ∀ p q, (∫ ω, η p ω * star (η q ω)) = if p = q then (σ ^ 2 : ℂ) else 0) :
    Integrable (fun ω ↦ ‖f - noisyFiniteEstimator g γ Λ_N f η ω‖ ^ 2) volume ∧
      (∫ ω, ‖f - noisyFiniteEstimator g γ Λ_N f η ω‖ ^ 2) =
        ‖(ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
            finiteMixedOp g γ Λ_N) f‖ ^ 2 +
          σ ^ 2 * (Λ_N.card : ℝ) * ‖γ‖ ^ 2 := by
  let H := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let b : H := (ContinuousLinearMap.id ℂ H - finiteMixedOp g γ Λ_N) f
  let v : ↥Λ_N → H := fun p ↦ Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 γ
  let n : Ω → H := fun ω ↦ ∑ p : ↥Λ_N, η p ω • v p
  have herr : ∀ ω : Ω, f - noisyFiniteEstimator g γ Λ_N f η ω = b - n ω := fun ω ↦ by
    rw [noisyFiniteEstimator_eq_add]
    dsimp only [b, n, v]
    rw [sub_apply, ContinuousLinearMap.id_apply]
    abel
  have hnorm_sq : ∀ ω : Ω,
      ‖b - n ω‖ ^ 2 = ‖b‖ ^ 2 - 2 * RCLike.re ⟪b, n ω⟫_ℂ + ‖n ω‖ ^ 2 := fun ω ↦
    norm_sub_sq (𝕜 := ℂ) b (n ω)
  have hcross_eq : ∀ ω : Ω, ⟪b, n ω⟫_ℂ = ∑ p : ↥Λ_N, η p ω * ⟪b, v p⟫_ℂ := fun ω ↦ by
    simp only [n, inner_sum, inner_smul_right]
  have hnsq_eq : ∀ ω : Ω,
      ‖n ω‖ ^ 2 =
        RCLike.re (∑ q : ↥Λ_N, ∑ p : ↥Λ_N, (η p ω * star (η q ω)) * ⟪v q, v p⟫_ℂ) :=
    fun ω ↦ by
      have hinner : ⟪n ω, n ω⟫_ℂ =
          ∑ q : ↥Λ_N, ∑ p : ↥Λ_N, (η p ω * star (η q ω)) * ⟪v q, v p⟫_ℂ := by
        dsimp only [n]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
        ring
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (n ω), hinner]
  have hη_int : ∀ p : ↥Λ_N, Integrable (η p) volume := fun p ↦
    (hη_mem p).integrable one_le_two
  have hη_star_mem : ∀ p : ↥Λ_N, MemLp (fun ω ↦ star (η p ω)) 2 (volume : Measure Ω) := fun p ↦
    (hη_mem p).norm.mono'
      (continuous_star.comp_aestronglyMeasurable (hη_mem p).aestronglyMeasurable)
      (.of_forall fun ω ↦ by simp)
  have hη_mul_int : ∀ p q : ↥Λ_N, Integrable (fun ω ↦ η p ω * star (η q ω)) volume := fun p q ↦
    (hη_mem p).integrable_mul (hη_star_mem q)
  have hcrossC_int : Integrable (fun ω ↦ ⟪b, n ω⟫_ℂ) volume := by
    simp_rw [hcross_eq]
    exact integrable_finsetSum Finset.univ fun p _ ↦ (hη_int p).mul_const _
  have hcross_int : Integrable (fun ω ↦ 2 * RCLike.re ⟪b, n ω⟫_ℂ) volume :=
    hcrossC_int.re.const_mul 2
  have hnsqC_int : Integrable
      (fun ω ↦ ∑ q : ↥Λ_N, ∑ p : ↥Λ_N, (η p ω * star (η q ω)) * ⟪v q, v p⟫_ℂ) volume :=
    integrable_finsetSum Finset.univ fun q _ ↦
      integrable_finsetSum Finset.univ fun p _ ↦ (hη_mul_int p q).mul_const _
  have hnsq_int : Integrable (fun ω ↦ ‖n ω‖ ^ 2) volume := by
    simp_rw [hnsq_eq]
    exact hnsqC_int.re
  have hb_int : Integrable (fun _ : Ω ↦ ‖b‖ ^ 2) volume := integrable_const _
  have hint : Integrable (fun ω ↦ ‖f - noisyFiniteEstimator g γ Λ_N f η ω‖ ^ 2) volume := by
    simp_rw [herr, hnorm_sq]
    exact (hb_int.sub hcross_int).add hnsq_int
  refine ⟨hint, ?_⟩
  have hE_b : (∫ _ : Ω, ‖b‖ ^ 2) = ‖b‖ ^ 2 := by
    simp [integral_const]
  have hE_cross : (∫ ω : Ω, 2 * RCLike.re ⟪b, n ω⟫_ℂ) = 0 := by
    rw [integral_const_mul, integral_re hcrossC_int]
    simp_rw [hcross_eq]
    rw [integral_finsetSum Finset.univ fun p _ ↦ (hη_int p).mul_const _]
    have hzero : (∑ p : ↥Λ_N, ∫ ω, η p ω * ⟪b, v p⟫_ℂ) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_mul_const, hη_mean p, zero_mul]
    rw [hzero, map_zero, mul_zero]
  have hE_nsq : (∫ ω : Ω, ‖n ω‖ ^ 2) = σ ^ 2 * (Λ_N.card : ℝ) * ‖γ‖ ^ 2 := by
    simp_rw [hnsq_eq]
    rw [integral_re hnsqC_int,
      integral_finsetSum Finset.univ fun q _ ↦
        integrable_finsetSum Finset.univ fun p _ ↦ (hη_mul_int p q).mul_const _]
    have hinner_sum :
        (∑ q : ↥Λ_N, ∫ ω, ∑ p : ↥Λ_N, (η p ω * star (η q ω)) * ⟪v q, v p⟫_ℂ) =
          ((σ ^ 2 * (Λ_N.card : ℝ) * ‖γ‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ q : ↥Λ_N,
          (∫ ω, ∑ p : ↥Λ_N, (η p ω * star (η q ω)) * ⟪v q, v p⟫_ℂ) =
            (σ ^ 2 : ℂ) * ⟪v q, v q⟫_ℂ := fun q ↦ by
        rw [integral_finsetSum Finset.univ fun p _ ↦ (hη_mul_int p q).mul_const _]
        simp_rw [integral_mul_const, hη_cov]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hvp : ∀ q : ↥Λ_N, ⟪v q, v q⟫_ℂ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := fun q ↦ by
        rw [inner_self_eq_norm_sq_to_K]
        dsimp only [v]
        rw [(Gabor.Euclidean.timeFreqShiftLp q.1.1 q.1.2).norm_map]
        norm_cast
      simp_rw [hterm, hvp, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    rw [hinner_sum, RCLike.re_to_complex, Complex.ofReal_re]
  simp_rw [herr, hnorm_sq]
  rw [integral_add (f := fun ω ↦ ‖b‖ ^ 2 - 2 * RCLike.re ⟪b, n ω⟫_ℂ)
      (hb_int.sub hcross_int) hnsq_int,
    integral_sub (f := fun _ ↦ ‖b‖ ^ 2) hb_int hcross_int,
    hE_b, hE_cross, sub_zero, hE_nsq]

/-- **Exact-dual finite-section MSE (`prop:mse_finite`)**: when `(I - Θ_{g, γ, Λ_N}) f = 0`, the
mean-square error reduces to the variance term `σ² * |Λ_N| * ‖γ‖²`. -/
theorem mse_finite_exact_dual [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : ↥Λ_N → Ω → ℂ) (σ : ℝ)
    (hη_mem : ∀ p, MemLp (η p) 2 (volume : Measure Ω))
    (hη_mean : ∀ p, (∫ ω, η p ω) = 0)
    (hη_cov : ∀ p q, (∫ ω, η p ω * star (η q ω)) = if p = q then (σ ^ 2 : ℂ) else 0)
    (hexact : (ContinuousLinearMap.id ℂ
        (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) - finiteMixedOp g γ Λ_N) f = 0) :
    (∫ ω, ‖f - noisyFiniteEstimator g γ Λ_N f η ω‖ ^ 2) =
      σ ^ 2 * (Λ_N.card : ℝ) * ‖γ‖ ^ 2 := by
  have hm := (mse_finite_decomposition g γ Λ_N f η σ hη_mem hη_mean hη_cov).2
  rwa [hexact, norm_zero, zero_pow two_ne_zero, zero_add] at hm

end FiniteMSE

/-! ### Robustness bounds under chirp transport (`prop:robustness_transport`) -/

section RobustnessTransport

variable {d : ℕ}

/-- Finite-section MSE functional
`MSE_{g, γ, Λ_N}(f) := ‖(I - Θ_{g, γ, Λ_N}) f‖² + σ² * |Λ_N| * ‖γ‖²`. -/
def finiteSectionMSE
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  ‖(ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
      finiteMixedOp g γ Λ_N) f‖ ^ 2 +
    σ ^ 2 * (Λ_N.card : ℝ) * ‖γ‖ ^ 2

theorem finiteSectionMSE_def
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    finiteSectionMSE g γ Λ_N σ f =
      ‖(ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
          finiteMixedOp g γ Λ_N) f‖ ^ 2 +
        σ ^ 2 * (Λ_N.card : ℝ) * ‖γ‖ ^ 2 := by
  rfl

/-- Reformulation of `mse_finite_decomposition` in terms of `finiteSectionMSE`. -/
theorem mse_finite_decomposition_eq_finiteSectionMSE {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η : ↥Λ_N → Ω → ℂ) (σ : ℝ)
    (hη_mem : ∀ p, MemLp (η p) 2 (volume : Measure Ω))
    (hη_mean : ∀ p, (∫ ω, η p ω) = 0)
    (hη_cov : ∀ p q, (∫ ω, η p ω * star (η q ω)) = if p = q then (σ ^ 2 : ℂ) else 0) :
    (∫ ω, ‖f - noisyFiniteEstimator g γ Λ_N f η ω‖ ^ 2) =
      finiteSectionMSE g γ Λ_N σ f := by
  rw [finiteSectionMSE_def]
  exact (mse_finite_decomposition g γ Λ_N f η σ hη_mem hη_mean hη_cov).2

/-- **Proposition (`prop:robustness_transport`, part (i))**:
the approximate-dual error `‖I - Θ‖` is invariant under chirp transport for symmetric `C`. -/
theorem approxDualError_robustness_transport {C : Matrix (Fin d) (Fin d) ℝ}
    {g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {Bg Bγ : ℝ}
    (hg : IsGaborBesselLp g Λ Bg) (hγ : IsGaborBesselLp γ Λ Bγ) (hC : C.IsSymm) :
    approxDualError (hg.chirpTransport hC) (hγ.chirpTransport hC) = approxDualError hg hγ :=
  approxDualError_chirpTransport hg hγ hC

/-- **Proposition (`prop:robustness_transport`, part (ii))**:
the optimal Bessel bound is invariant under chirp transport for symmetric `C`. -/
theorem optimalBesselBound_robustness_transport {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsSymm) (γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    optimalGaborBesselBound (Metaplectic.chirpLp C γ) (shearMap C '' Λ) =
      optimalGaborBesselBound γ Λ := by
  rw [optimalGaborBesselBound_def, optimalGaborBesselBound_def]
  congr 1
  ext B
  exact isGaborBesselLp_chirpLp_image_iff hC

private def finsetShearEquiv
    [DecidableEq (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    (C : Matrix (Fin d) (Fin d) ℝ)
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ↥Λ_N ≃ ↥(Λ_N.image (shearEquiv C)) where
  toFun p := ⟨shearEquiv C p.1, Finset.mem_image_of_mem (shearEquiv C) p.2⟩
  invFun q := ⟨(shearEquiv C).symm q.1, by
    obtain ⟨a, ha, haq⟩ := Finset.mem_image.mp q.2
    rwa [← haq, (shearEquiv C).symm_apply_apply]⟩
  left_inv p := Subtype.ext ((shearEquiv C).symm_apply_apply p.1)
  right_inv q := Subtype.ext ((shearEquiv C).apply_symm_apply q.1)

private lemma finsetShearEquiv_val
    [DecidableEq (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    (C : Matrix (Fin d) (Fin d) ℝ)
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (p : ↥Λ_N) :
    (finsetShearEquiv C Λ_N p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =
      shearMap C p.1 :=
  congrArg (fun f ↦ f p.1) (coe_shearEquiv C)

/-- **Unitary conjugacy of finite-section mixed operators**:
`Θ_{U_C g, U_C γ, S_C Λ_N} = U_C ∘ Θ_{g, γ, Λ_N} ∘ U_C⁻¹` for symmetric `C`. -/
theorem finiteMixedOp_chirpTransport
    [DecidableEq (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    finiteMixedOp (Metaplectic.chirpLp C g) (Metaplectic.chirpLp C γ)
        (Λ_N.image (shearEquiv C)) =
      ((Metaplectic.chirpLp C).toContinuousLinearEquiv :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
        ((finiteMixedOp g γ Λ_N).comp
          ((Metaplectic.chirpLp C).symm.toContinuousLinearEquiv :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  ext1 f
  simp only [finiteMixedOp_apply, finiteSynthesis_apply, finiteAnalysis_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← Fintype.sum_equiv (finsetShearEquiv C Λ_N)
    (fun p : ↥Λ_N ↦
      ⟪Gabor.Euclidean.timeFreqShiftLp (shearMap C p.1).1 (shearMap C p.1).2
          (Metaplectic.chirpLp C g), f⟫_ℂ •
        Gabor.Euclidean.timeFreqShiftLp (shearMap C p.1).1 (shearMap C p.1).2
          (Metaplectic.chirpLp C γ))
    _ fun p ↦ by rw [finsetShearEquiv_val]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hu :
      Metaplectic.quadraticChirpFun (-C) p.1.1 * Metaplectic.quadraticChirpFun C p.1.1 = 1 := by
    rw [Metaplectic.quadraticChirpFun_neg,
      inv_mul_cancel₀ (Metaplectic.quadraticChirpFun_ne_zero C _)]
  rw [inner_timeFreqShiftLp_shearMap_chirpLp hC p.1 g f,
    timeFreqShiftLp_shearMap_chirpLp hC p.1.1 p.1.2 γ, map_smul, smul_smul]
  congr 1
  calc Metaplectic.quadraticChirpFun (-C) p.1.1 *
        ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g, (Metaplectic.chirpLp C).symm f⟫_ℂ *
        Metaplectic.quadraticChirpFun C p.1.1
      = (Metaplectic.quadraticChirpFun (-C) p.1.1 * Metaplectic.quadraticChirpFun C p.1.1) *
        ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g,
          (Metaplectic.chirpLp C).symm f⟫_ℂ := by ring
    _ = ⟪Gabor.Euclidean.timeFreqShiftLp p.1.1 p.1.2 g, (Metaplectic.chirpLp C).symm f⟫_ℂ := by
        rw [hu, one_mul]

/-- **Proposition (`prop:robustness_transport`, part (iii), equivariance)**:
`MSE_{U_C g, U_C γ, S_C Λ_N}(U_C f) = MSE_{g, γ, Λ_N}(f)`. -/
theorem finiteSectionMSE_chirpTransport
    [DecidableEq (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    finiteSectionMSE (Metaplectic.chirpLp C g) (Metaplectic.chirpLp C γ)
        (Λ_N.image (shearEquiv C)) σ (Metaplectic.chirpLp C f) =
      finiteSectionMSE g γ Λ_N σ f := by
  rw [finiteSectionMSE_def, finiteSectionMSE_def,
    Finset.card_image_of_injective Λ_N (shearEquiv C).injective,
    (Metaplectic.chirpLp C).norm_map γ]
  congr 1
  have hdiff :
      (ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) -
          finiteMixedOp (Metaplectic.chirpLp C g) (Metaplectic.chirpLp C γ)
            (Λ_N.image (shearEquiv C))) (Metaplectic.chirpLp C f) =
        Metaplectic.chirpLp C ((ContinuousLinearMap.id ℂ
            (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) - finiteMixedOp g γ Λ_N) f) := by
    rw [sub_apply, ContinuousLinearMap.id_apply,
      finiteMixedOp_chirpTransport hC g γ Λ_N, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, (Metaplectic.chirpLp C).symm_apply_apply,
      ← map_sub, sub_apply, ContinuousLinearMap.id_apply]
  rw [hdiff, (Metaplectic.chirpLp C).norm_map]

/-- **Proposition (`prop:robustness_transport`, part (iii), inverse form)**:
`MSE_{U_C g, U_C γ, S_C Λ_N}(h) = MSE_{g, γ, Λ_N}(U_C⁻¹ h)` for any `h ∈ L²(ℝᵈ, ℂ)`. -/
theorem finiteSectionMSE_chirpTransport_symm
    [DecidableEq (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm)
    (g γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ_N : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    finiteSectionMSE (Metaplectic.chirpLp C g) (Metaplectic.chirpLp C γ)
        (Λ_N.image (shearEquiv C)) σ h =
      finiteSectionMSE g γ Λ_N σ ((Metaplectic.chirpLp C).symm h) := by
  have hcomp := finiteSectionMSE_chirpTransport hC g γ Λ_N σ ((Metaplectic.chirpLp C).symm h)
  rwa [(Metaplectic.chirpLp C).apply_symm_apply] at hcomp

end RobustnessTransport

end Papers.arxiv_2606_09300
