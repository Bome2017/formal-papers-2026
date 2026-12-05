module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Solvability of a class of integro-differential equations with Laplace and bi-Laplace
   operators", arXiv:2603.07804, https://arxiv.org/abs/2603.07804v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07804/README.md.
-/

public import Papers.arxiv_2603_07804.SobolevH4
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp

/-!
# Sobolev Embedding $H^4(\mathbb{R}^d) \hookrightarrow L^\infty(\mathbb{R}^d)$ and
  $l = -\Delta + \Delta^2$

This module formalizes the Sobolev embedding and the non-Fredholm linear differential operator
$l = -\Delta + \Delta^2$ from Vitali Vougalter and Vitaly Volpert,
*Solvability of a class of integro-differential equations with Laplace and bi-Laplace operators*
(`arXiv:2603.07804v1`):

1. **Sobolev embedding**:
   For $d \le 7$, `SobolevH4.memSobolev` embeds `SobolevH4 d` into
   `TemperedDistribution.MemSobolev 4 2`, yielding the constructive positive embedding constant
   `sobolevEmbeddingConst d`, the almost everywhere bound `sobolev_embedding_ae_norm_le`, and
   the everywhere-bounded continuous representative `exists_continuous_rep`.
2. **Differential operator $l := -\Delta + \Delta^2 : H^4(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$**:
   `negLaplacianAddBiharmonicCLM` realizes $l$ via the Fourier multiplier $|p|^2 + |p|^4$, proves
   injectivity `negLaplacianAddBiharmonicCLM_injective` for $d \ge 1$ (`[NeZero d]`), and shows
   that every $\lambda \in [0, +\infty)$ is an approximate eigenvalue
   (`negLaplacianAddBiharmonicCLM_approx_zero_eigenvalue`), so $l$ is non-Fredholm.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_07804

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform InnerProductSpace Convolution Laplacian TemperedDistribution
  Topology ZeroAtInfty

/-! ### Helper lemmas for $L^2(\mathbb{R}^d)$ norms, conjugation, and reflection -/

section L2Aux

private lemma norm_toLp_norm_eq {E H : Type*} [MeasureSpace E]
    [NormedAddCommGroup H] (f : Lp H 2 (volume : Measure E)) :
    ‖(Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  calc eLpNorm (⇑((Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖))) 2 volume
      = eLpNorm (fun x ↦ ‖f x‖) 2 volume := eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp
    _ = eLpNorm (⇑f) 2 volume := eLpNorm_norm (⇑f) (Lp.aestronglyMeasurable f)

private lemma fourierStd_ofReal_neg_ae (d : ℕ)
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (fun p : EuclideanSpace ℝ (Fin d) ↦
        (fourierStdL2Equiv d (Complex.ofRealCLM.compLp v)) (-p)) =ᵐ[volume]
      fun p ↦ star ((fourierStdL2Equiv d (Complex.ofRealCLM.compLp v)) p) := by
  let reflL2 :=
    MeasureTheory.Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ (-1) (by norm_num)
  let conjL2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume
  let F_real : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((fourierStdL2Equiv d).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 volume)
  let L₁ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (reflL2.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp F_real
  let L₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    conjL2.comp F_real
  have hL : L₁ v = L₂ v := by
    refine DenseRange.induction_on (p := fun w ↦ L₁ w = L₂ w)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v
      (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
    rw [SchwartzMap.toLpCLM_apply]
    apply Lp.ext_iff.mpr
    have hφc_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp φ.integrable
    have hφc₂ : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x : ℂ)) 2 volume :=
      Complex.ofRealCLM.comp_memLp' (φ.memLp 2 volume)
    have htoLp : Complex.ofRealCLM.compLp (φ.toLp 2 volume) =
        hφc₂.toLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (φ x : ℂ)) := by
      apply Lp.ext_iff.mpr
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (φ.toLp 2 volume),
        φ.coeFn_toLp 2 volume, hφc₂.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Complex.ofRealCLM_apply, hx2, hx3]
    have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
        volume volume :=
      Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
    have hf_ae : (⇑(F_real (φ.toLp 2 volume)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fourierStdReal (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      change (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp (φ.toLp 2 volume))) : _) =ᵐ[volume] _
      rw [htoLp]
      exact ae_eq_fourierStd_of_integrable hφc_int hφc₂
    filter_upwards [MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
        (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (-1) (by norm_num) (F_real (φ.toLp 2 volume)),
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (F_real (φ.toLp 2 volume)),
      hqmp.ae_eq_comp hf_ae, hf_ae] with p hp1 hp2 hp3 hp4
    change (⇑(reflL2 (F_real (φ.toLp 2 volume)))) p =
      (⇑(conjL2 (F_real (φ.toLp 2 volume)))) p
    have hp1' : (reflL2 (F_real (φ.toLp 2 volume))) p = (F_real (φ.toLp 2 volume)) (-p) := by
      simpa [reflL2] using hp1
    have hp2' : (conjL2 (F_real (φ.toLp 2 volume))) p = star ((F_real (φ.toLp 2 volume)) p) :=
      hp2
    have hp3' : (F_real (φ.toLp 2 volume)) (-p) =
        fourierStdReal (φ : EuclideanSpace ℝ (Fin d) → ℝ) (-p) := by
      simpa [Function.comp_apply] using hp3
    rw [hp1', hp2', hp4, hp3', fourierStdReal_neg]
  filter_upwards [MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
      (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (-1) (by norm_num) (F_real v),
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (F_real v),
    Lp.ext_iff.mp hL] with p hp1 hp2 hp3
  have hp1' : (reflL2 (F_real v)) p = (F_real v) (-p) := by simpa [reflL2] using hp1
  have hp2' : (conjL2 (F_real v)) p = star ((F_real v) p) := hp2
  exact hp1'.symm.trans (hp3.trans hp2')

end L2Aux

/-! ### 1. Bridge to `TauCeti` Bessel-potential Sobolev space and Sobolev embedding -/

section SobolevEmbedding

private lemma fourier_biharmonic_mathlib_ae {d : ℕ} (u : SobolevH4 d) :
    (⇑(𝓕 (Complex.ofRealCLM.compLp u.biharmonicL2) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((((2 * Real.pi) ^ (4 : ℕ) * ‖ξ‖ ^ 4 : ℝ)) : ℂ) *
        (𝓕 (Complex.ofRealCLM.compLp u.toLp) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ := by
  let U := Complex.ofRealCLM.compLp u.toLp
  let W := Complex.ofRealCLM.compLp u.biharmonicL2
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hc2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) • ξ)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc2
  have hW_eq : (⇑(fourierStdL2Equiv d W) : _) =ᵐ[volume]
      fun p ↦ (|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 W) ((2 * Real.pi)⁻¹ • p) := by
    have h := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
      (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (2 * Real.pi)⁻¹ hc (𝓕 W)
    rw [finrank_euclideanSpace_fin] at h
    rw [fourierStdL2Equiv_def, Lp.bochnerPlancherelEquivEuclideanSpace_def,
      Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    exact h
  have hU_eq : (⇑(fourierStdL2Equiv d U) : _) =ᵐ[volume]
      fun p ↦ (|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 U) ((2 * Real.pi)⁻¹ • p) := by
    have h := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
      (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (2 * Real.pi)⁻¹ hc (𝓕 U)
    rw [finrank_euclideanSpace_fin] at h
    rw [fourierStdL2Equiv_def, Lp.bochnerPlancherelEquivEuclideanSpace_def,
      Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    exact h
  have hcompat := u.fourier_biharmonic_ae
  have hcomb : ∀ᵐ p ∂volume,
      (|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 W) ((2 * Real.pi)⁻¹ • p) =
        ((‖p‖ ^ 4 : ℝ) : ℂ) *
          ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 U) ((2 * Real.pi)⁻¹ • p)) := by
    filter_upwards [hcompat, hW_eq, hU_eq] with p hp1 hp2 hp3
    rw [← hp2, ← hp3, hp1]
  filter_upwards [hqmp.ae_eq_comp hcomb] with ξ hξ
  dsimp only [Function.comp_apply] at hξ
  have hsmul_inv : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ) = ξ := by
    rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
  rw [hsmul_inv] at hξ
  have hscale_ne : ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  rw [Complex.real_smul, Complex.real_smul] at hξ
  have hξ' : ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (𝓕 W) ξ =
      ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (((‖(2 * Real.pi) • ξ‖ ^ 4 : ℝ) : ℂ) * (𝓕 U) ξ) := by
    linear_combination hξ
  have hcancel := mul_left_cancel₀ hscale_ne hξ'
  rw [hcancel, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]

private lemma besselWeight_memLp_and_norm_le {d : ℕ} (u : SobolevH4 d) :
    ∃ f' : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (⇑f' : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) : ℂ) *
            (𝓕 (Complex.ofRealCLM.compLp u.toLp) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ) ∧
      ‖f'‖ ≤ (2 + 2 / (2 * Real.pi) ^ (4 : ℕ)) * ‖u‖ := by
  let U := Complex.ofRealCLM.compLp u.toLp
  let W := Complex.ofRealCLM.compLp u.biharmonicL2
  let c : ℝ := (2 * Real.pi) ^ (4 : ℕ)
  have hc : 0 < c := by positivity
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) : ℂ) * (𝓕 U) ξ
  let dom : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    2 * ‖(𝓕 U) ξ‖ + (2 / c) * ‖(𝓕 W) ξ‖
  have hdom_mem : MemLp dom 2 volume :=
    ((Lp.memLp (𝓕 U)).norm.const_mul 2).add ((Lp.memLp (𝓕 W)).norm.const_mul (2 / c))
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) : ℂ) := by
      refine Complex.continuous_ofReal.comp ?_
      exact (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖ξ‖ ^ 2).rpow_const
        fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 U))
  have hpt : ∀ᵐ ξ ∂volume, ‖ψ ξ‖ ≤ dom ξ := by
    filter_upwards [fourier_biharmonic_mathlib_ae u] with ξ hξ
    have hexp : ((4 : ℝ) / 2) = (2 : ℕ) := by norm_num
    have hψ_norm : ‖ψ ξ‖ = (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(𝓕 U) ξ‖ := by
      dsimp only [ψ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hexp, Real.rpow_natCast]
    have hW_norm : ‖(𝓕 W) ξ‖ = c * ‖ξ‖ ^ 4 * ‖(𝓕 U) ξ‖ := by
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpoly : (1 + ‖ξ‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 4) := by
      nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1)]
    rw [hψ_norm]
    dsimp only [dom]
    rw [hW_norm]
    have hcancel : (2 / c) * (c * ‖ξ‖ ^ 4 * ‖(𝓕 U) ξ‖) = 2 * ‖ξ‖ ^ 4 * ‖(𝓕 U) ξ‖ := by
      field_simp [hc.ne']
    rw [hcancel]
    calc (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(𝓕 U) ξ‖
        ≤ (2 * (1 + ‖ξ‖ ^ 4)) * ‖(𝓕 U) ξ‖ := by gcongr
      _ = 2 * ‖(𝓕 U) ξ‖ + 2 * ‖ξ‖ ^ 4 * ‖(𝓕 U) ξ‖ := by ring
  have hψ_mem : MemLp ψ 2 volume := hdom_mem.mono' hψ_meas hpt
  refine ⟨hψ_mem.toLp ψ, hψ_mem.coeFn_toLp, ?_⟩
  let nU : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Lp.memLp (𝓕 U)).norm.toLp (fun ξ ↦ ‖(𝓕 U) ξ‖)
  let nW : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Lp.memLp (𝓕 W)).norm.toLp (fun ξ ↦ ‖(𝓕 W) ξ‖)
  let domLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (2 : ℝ) • nU + (2 / c) • nW
  have hnorm_le : ‖hψ_mem.toLp ψ‖ ≤ ‖domLp‖ := by
    rw [Lp.norm_def, Lp.norm_def,
      ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hψ_mem.coeFn_toLp, hpt, Lp.coeFn_add ((2 : ℝ) • nU) ((2 / c) • nW),
      Lp.coeFn_smul (2 : ℝ) nU, Lp.coeFn_smul (2 / c) nW,
      (Lp.memLp (𝓕 U)).norm.coeFn_toLp, (Lp.memLp (𝓕 W)).norm.coeFn_toLp]
      with ξ h1 h2 h3 h4 h5 h6 h7
    have hdom_val : domLp ξ = dom ξ := by
      dsimp only [domLp, nU, nW, dom]
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, h5, Pi.smul_apply, h6, h7, smul_eq_mul, smul_eq_mul]
    rw [h1, hdom_val, Real.norm_of_nonneg (by dsimp only [dom]; positivity)]
    exact h2
  have hdomLp_norm : ‖domLp‖ ≤ 2 * ‖u.toLp‖ + (2 / c) * ‖u.biharmonicL2‖ := by
    calc ‖(2 : ℝ) • nU + (2 / c) • nW‖
        ≤ ‖(2 : ℝ) • nU‖ + ‖(2 / c) • nW‖ := norm_add_le _ _
      _ = 2 * ‖nU‖ + (2 / c) * ‖nW‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
      _ = 2 * ‖u.toLp‖ + (2 / c) * ‖u.biharmonicL2‖ := by
          rw [norm_toLp_norm_eq (𝓕 U), norm_toLp_norm_eq (𝓕 W),
            Lp.norm_fourier_eq, Lp.norm_fourier_eq, norm_ofReal_compLp,
            norm_ofReal_compLp]
  calc ‖hψ_mem.toLp ψ‖ ≤ ‖domLp‖ := hnorm_le
    _ ≤ 2 * ‖u.toLp‖ + (2 / c) * ‖u.biharmonicL2‖ := hdomLp_norm
    _ ≤ 2 * ‖u‖ + (2 / c) * ‖u‖ := by
        gcongr
        · exact u.norm_toLp_le
        · exact u.norm_biharmonicL2_le
    _ = (2 + 2 / c) * ‖u‖ := by ring

/-- Every function in `SobolevH4 d` belongs to `TauCeti`'s Bessel-potential Sobolev space
`TemperedDistribution.MemSobolev 4 2`. -/
theorem SobolevH4.memSobolev {d : ℕ} (u : SobolevH4 d) :
    TemperedDistribution.MemSobolev 4 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) := by
  obtain ⟨f', hf'_ae, -⟩ := besselWeight_memLp_and_norm_le u
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  refine ⟨f', ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := by fun_prop
  rw [Lp.fourier_toTemperedDistribution_eq (Complex.ofRealCLM.compLp u.toLp)]
  ext φ
  rw [Lp.smulLeftCLM_toTemperedDistribution_apply hg
    (𝓕 (Complex.ofRealCLM.compLp u.toLp)) φ, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hf'_ae.mono fun ξ hξ ↦ ?_)
  dsimp only [g]
  rw [hξ, smul_eq_mul, smul_eq_mul]
  ring

private lemma norm_toBesselPotentialSpace_le {d : ℕ} (u : SobolevH4 d) :
    ‖u.memSobolev.toBesselPotentialSpace‖ ≤ (2 + 2 / (2 * Real.pi) ^ (4 : ℕ)) * ‖u‖ := by
  obtain ⟨f', hf'_ae, hf'_norm⟩ := besselWeight_memLp_and_norm_le u
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := by fun_prop
  have hsmul_eq : TemperedDistribution.smulLeftCLM ℂ g
      (𝓕 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp))) =
      Lp.toTemperedDistribution f' := by
    rw [Lp.fourier_toTemperedDistribution_eq (Complex.ofRealCLM.compLp u.toLp)]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hg
      (𝓕 (Complex.ofRealCLM.compLp u.toLp)) φ, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hf'_ae.mono fun ξ hξ ↦ ?_)
    dsimp only [g]
    rw [hξ, smul_eq_mul, smul_eq_mul]
    ring
  have hfourier_eq : (𝓕 u.memSobolev.toBesselPotentialSpace.toLp :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = f' := by
    apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
    change Lp.toTemperedDistribution (𝓕 u.memSobolev.toBesselPotentialSpace.toLp) =
      Lp.toTemperedDistribution f'
    rw [← Lp.fourier_toTemperedDistribution_eq,
      ← u.memSobolev.toBesselPotentialSpace.bessel_toDistr_eq_toLp,
      TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      u.memSobolev.toBesselPotentialSpace_toDistr]
    exact hsmul_eq
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq, hfourier_eq]
  exact hf'_norm

private lemma finrank_lt_two_mul_four {d : ℕ} (hd : d ≤ 7) :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * (4 : ℝ) := by
  rw [finrank_euclideanSpace_fin]
  have hd_real : (d : ℝ) ≤ 7 := Nat.cast_le.mpr hd
  linarith

/-- Constructive positive Sobolev embedding constant $c_e > 0$ for
$H^4(\mathbb{R}^d) \hookrightarrow L^\infty(\mathbb{R}^d)$ when $d \le 7$. -/
def sobolevEmbeddingConst (d : ℕ) : ℝ :=
  if hd : d ≤ 7 then
    (TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
      (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (s := 4) (finrank_lt_two_mul_four hd)).choose *
      (2 + 2 / (2 * Real.pi) ^ (4 : ℕ)) + 1
  else 1

/-- Positivity of `sobolevEmbeddingConst d` for $d \le 7$. -/
theorem sobolevEmbeddingConst_pos {d : ℕ} (hd : d ≤ 7) : 0 < sobolevEmbeddingConst d := by
  simp only [sobolevEmbeddingConst, hd, ↓reduceDIte]
  have hC := (TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
    (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (s := 4) (finrank_lt_two_mul_four hd)).choose_spec.1
  positivity

/-- Almost-everywhere $L^\infty$ Sobolev embedding bound: for $d \le 7$,
$|u(x)| \le c_e \|u\|_{H^4(\mathbb{R}^d)}$ for almost every $x \in \mathbb{R}^d$. -/
theorem sobolev_embedding_ae_norm_le {d : ℕ} (hd : d ≤ 7) (u : SobolevH4 d) :
    ∀ᵐ x ∂volume, |u.toLp x| ≤ sobolevEmbeddingConst d * ‖u‖ := by
  have hex := TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
    (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (s := 4) (finrank_lt_two_mul_four hd)
  have hC₀ : 0 ≤ hex.choose := hex.choose_spec.1
  have hbound := hex.choose_spec.2 u.memSobolev
  have hB := norm_toBesselPotentialSpace_le u
  have hconst : hex.choose * (2 + 2 / (2 * Real.pi) ^ (4 : ℕ)) ≤ sobolevEmbeddingConst d := by
    simp only [sobolevEmbeddingConst, hd, ↓reduceDIte]
    linarith
  filter_upwards [hbound, Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx1 hx2
  rw [hx2, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs] at hx1
  calc |u.toLp x| ≤ hex.choose * ‖u.memSobolev.toBesselPotentialSpace‖ := hx1
    _ ≤ hex.choose * ((2 + 2 / (2 * Real.pi) ^ (4 : ℕ)) * ‖u‖) := by gcongr
    _ = (hex.choose * (2 + 2 / (2 * Real.pi) ^ (4 : ℕ))) * ‖u‖ := by ring
    _ ≤ sobolevEmbeddingConst d * ‖u‖ := by gcongr

/-- Every $u \in H^4(\mathbb{R}^d)$ with $d \le 7$ admits a continuous representative $u_c$
satisfying $|u_c(x)| \le c_e \|u\|_{H^4(\mathbb{R}^d)}$ everywhere on $\mathbb{R}^d$. -/
theorem exists_continuous_rep {d : ℕ} (hd : d ≤ 7) (u : SobolevH4 d) :
    ∃ u_c : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous u_c ∧ (⇑u.toLp =ᵐ[volume] u_c) ∧
        ∀ x, |u_c x| ≤ sobolevEmbeddingConst d * ‖u‖ := by
  obtain ⟨g, hg⟩ := u.memSobolev.exists_zeroAtInftyContinuousMap_ae_eq (finrank_lt_two_mul_four hd)
  let u_c : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (g x).re
  have hu_c_cont : Continuous u_c := Complex.continuous_re.comp g.continuous
  have hae : (⇑u.toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] u_c := by
    filter_upwards [hg, Complex.ofRealCLM.coeFn_compLp u.toLp] with x hgx hx
    have hre := congrArg Complex.re (hx.symm.trans hgx)
    simpa [u_c] using hre
  have hae_bound : ∀ᵐ x ∂volume, |u_c x| ≤ sobolevEmbeddingConst d * ‖u‖ := by
    filter_upwards [hae, sobolev_embedding_ae_norm_le hd u] with x hx1 hx2
    rwa [← hx1]
  refine ⟨u_c, hu_c_cont, hae, fun x ↦ ?_⟩
  by_contra! hgt
  let S_gt := {y : EuclideanSpace ℝ (Fin d) | sobolevEmbeddingConst d * ‖u‖ < |u_c y|}
  have hopen : IsOpen S_gt :=
    isOpen_lt continuous_const (continuous_abs.comp hu_c_cont)
  have hpos : 0 < volume S_gt :=
    hopen.measure_pos volume ⟨x, hgt⟩
  have hzero : volume S_gt = 0 := by
    simpa only [S_gt, ae_iff, not_le] using hae_bound
  exact hpos.ne' hzero

/-- Every $u \in H^4(\mathbb{R}^d)$ with $d \le 7$ admits a continuous representative vanishing at
infinity $u_c \in C_0(\mathbb{R}^d, \mathbb{R})$ satisfying $|u_c(x)| \le c_e
\|u\|_{H^4(\mathbb{R}^d)}$
everywhere on $\mathbb{R}^d$. -/
theorem exists_zeroAtInftyContinuousMap_rep {d : ℕ} (hd : d ≤ 7) (u : SobolevH4 d) :
    ∃ u_c : C₀(EuclideanSpace ℝ (Fin d), ℝ),
      (⇑u.toLp =ᵐ[volume] u_c) ∧ ∀ x, |u_c x| ≤ sobolevEmbeddingConst d * ‖u‖ := by
  obtain ⟨g, hg⟩ := u.memSobolev.exists_zeroAtInftyContinuousMap_ae_eq (finrank_lt_two_mul_four hd)
  let u_c : C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
    { toContinuousMap :=
        { toFun := fun x ↦ (g x).re
          continuous_toFun := Complex.continuous_re.comp g.continuous }
      zero_at_infty' :=
        (Complex.continuous_re.tendsto 0).comp g.zero_at_infty' }
  have hae : (⇑u.toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] u_c := by
    filter_upwards [hg, Complex.ofRealCLM.coeFn_compLp u.toLp] with x hgx hx
    have hre := congrArg Complex.re (hx.symm.trans hgx)
    simpa [u_c] using hre
  have hae_bound : ∀ᵐ x ∂volume, |u_c x| ≤ sobolevEmbeddingConst d * ‖u‖ := by
    filter_upwards [hae, sobolev_embedding_ae_norm_le hd u] with x hx1 hx2
    rwa [← hx1]
  refine ⟨u_c, hae, fun x ↦ ?_⟩
  by_contra! hgt
  let S_gt := {y : EuclideanSpace ℝ (Fin d) | sobolevEmbeddingConst d * ‖u‖ < |u_c y|}
  have hopen : IsOpen S_gt :=
    isOpen_lt continuous_const (continuous_abs.comp u_c.continuous)
  have hpos : 0 < volume S_gt :=
    hopen.measure_pos volume ⟨x, hgt⟩
  have hzero : volume S_gt = 0 := by
    simpa only [S_gt, ae_iff, not_le] using hae_bound
  exact hpos.ne' hzero

/-- Canonical continuous $\mathbb{R}$-linear embedding of $H^4(\mathbb{R}^d)$ into
`TauCeti`'s Bessel-potential Sobolev space $H^{4,2}(\mathbb{R}^d; \mathbb{C})$. -/
def SobolevH4.toBesselPotentialSpaceCLM (d : ℕ) :
    SobolevH4 d →L[ℝ] BesselPotentialSpace (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) 4 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.memSobolev.toBesselPotentialSpace
      map_add' := fun u v ↦ by
        apply BesselPotentialSpace.ext
        rw [BesselPotentialSpace.toDistr_add,
          (u + v).memSobolev.toBesselPotentialSpace_toDistr,
          u.memSobolev.toBesselPotentialSpace_toDistr,
          v.memSobolev.toBesselPotentialSpace_toDistr,
          SobolevH4.toLp_add]
        have hcomp : Complex.ofRealCLM.compLp (u.toLp + v.toLp) =
            Complex.ofRealCLM.compLp u.toLp + Complex.ofRealCLM.compLp v.toLp :=
          map_add (Complex.ofRealCLM.compLpL 2 volume) u.toLp v.toLp
        rw [hcomp, Lp.toTemperedDistribution_add]
      map_smul' := fun c u ↦ by
        apply BesselPotentialSpace.ext
        dsimp only [RingHom.id_apply]
        rw [(c • u).memSobolev.toBesselPotentialSpace_toDistr,
          ← algebraMap_smul ℂ c u.memSobolev.toBesselPotentialSpace,
          BesselPotentialSpace.toDistr_smul (algebraMap ℝ ℂ c) u.memSobolev.toBesselPotentialSpace,
          u.memSobolev.toBesselPotentialSpace_toDistr,
          SobolevH4.toLp_smul]
        have hcomp : Complex.ofRealCLM.compLp (c • u.toLp) =
            (c : ℂ) • Complex.ofRealCLM.compLp u.toLp :=
          (map_smul (Complex.ofRealCLM.compLpL 2 volume) c u.toLp).trans
            (ofReal_smul_Lp c _)
        rw [hcomp, Lp.toTemperedDistribution_smul]
        rfl }
    (2 + 2 / (2 * Real.pi) ^ (4 : ℕ))
    (fun u ↦ norm_toBesselPotentialSpace_le u)

/-- The underlying tempered distribution of `SobolevH4.toBesselPotentialSpaceCLM d u` is the
complexification of `u.toLp`. -/
theorem SobolevH4.toBesselPotentialSpaceCLM_toDistr {d : ℕ} (u : SobolevH4 d) :
    (SobolevH4.toBesselPotentialSpaceCLM d u).toDistr =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp) :=
  u.memSobolev.toBesselPotentialSpace_toDistr

/-- The embedding `SobolevH4.toBesselPotentialSpaceCLM d` is injective. -/
theorem SobolevH4.toBesselPotentialSpaceCLM_injective (d : ℕ) :
    Function.Injective (SobolevH4.toBesselPotentialSpaceCLM d) := by
  intro u v h
  apply SobolevH4.ext_toLp
  apply ofReal_compLp_injective
  apply LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
  change Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp) =
    Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v.toLp)
  rw [← SobolevH4.toBesselPotentialSpaceCLM_toDistr u,
    ← SobolevH4.toBesselPotentialSpaceCLM_toDistr v, h]

/-- A real $L^2(\mathbb{R}^d)$ function belongs to `SobolevH4 d` if and only if its
complexification lies in `TemperedDistribution.MemSobolev 4 2`. -/
theorem memSobolev_four_two_iff {d : ℕ}
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    TemperedDistribution.MemSobolev 4 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) ↔
      ∃ u : SobolevH4 d, u.toLp = v := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · let V := Complex.ofRealCLM.compLp v
    rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier] at hv
    obtain ⟨f', hf'⟩ := hv
    let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
      (((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) : ℂ)
    have hg : g.HasTemperateGrowth := by fun_prop
    rw [Lp.fourier_toTemperedDistribution_eq V] at hf'
    have hf'_ae : (⇑f' : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun ξ ↦ g ξ * (𝓕 V : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ := by
      refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq f'
        (((Lp.memLp (𝓕 V)).locallyIntegrable (by norm_num)).continuous_mul hg.1.continuous)
        fun φ ↦ ?_
      have hφ := congrFun (congrArg DFunLike.coe hf'.symm) φ
      rw [hφ, Lp.smulLeftCLM_toTemperedDistribution_apply hg (𝓕 V) φ]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp [smul_eq_mul]
    let c : ℝ := (2 * Real.pi) ^ (4 : ℕ)
    let ψ_mathlib : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
      ((c * ‖ξ‖ ^ 4 : ℝ) : ℂ) *
        (𝓕 V : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ
    have hψ_meas : AEStronglyMeasurable ψ_mathlib volume := by
      have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((c * ‖ξ‖ ^ 4 : ℝ) : ℂ) := by
        fun_prop
      exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 V))
    have hψ_pt : ∀ᵐ ξ ∂volume, ‖ψ_mathlib ξ‖ ≤ c * ‖f' ξ‖ := by
      filter_upwards [hf'_ae] with ξ hξ
      have hexp : ((4 : ℝ) / 2) = (2 : ℕ) := by norm_num
      have hf'_norm : ‖f' ξ‖ = (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(𝓕 V) ξ‖ := by
        rw [hξ]
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hexp,
          Real.rpow_natCast]
      have hpoly : ‖ξ‖ ^ 4 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (‖ξ‖ ^ 2), sq_nonneg ‖ξ‖]
      dsimp only [ψ_mathlib]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hf'_norm]
      calc c * ‖ξ‖ ^ 4 * ‖(𝓕 V) ξ‖
          ≤ c * (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(𝓕 V) ξ‖ := by gcongr
        _ = c * ((1 + ‖ξ‖ ^ 2) ^ 2 * ‖(𝓕 V) ξ‖) := by ring
    have hψ_mem : MemLp ψ_mathlib 2 volume :=
      ((Lp.memLp f').norm.const_mul c).mono' hψ_meas hψ_pt
    let W_hat_mathlib : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      hψ_mem.toLp ψ_mathlib
    let Z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕⁻ W_hat_mathlib
    have hFZ : (𝓕 Z : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = W_hat_mathlib :=
      FourierTransform.fourier_fourierInv_eq W_hat_mathlib
    let Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fourierStdL2Equiv d Z
    have hc_inv : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
    have hqmp_inv : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • p)
        volume volume :=
      Measure.quasiMeasurePreserving_smul volume hc_inv
    have hΦ_eq : (⇑Φ : _) =ᵐ[volume]
        fun p ↦ (|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 Z) ((2 * Real.pi)⁻¹ • p) := by
      have h := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
        (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (2 * Real.pi)⁻¹ hc_inv (𝓕 Z)
      rw [finrank_euclideanSpace_fin] at h
      dsimp only [Φ]
      rw [fourierStdL2Equiv_def, Lp.bochnerPlancherelEquivEuclideanSpace_def,
        Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
      exact h
    have hV_eq : (⇑(fourierStdL2Equiv d V) : _) =ᵐ[volume]
        fun p ↦ (|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 V) ((2 * Real.pi)⁻¹ • p) := by
      have h := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
        (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (2 * Real.pi)⁻¹ hc_inv (𝓕 V)
      rw [finrank_euclideanSpace_fin] at h
      rw [fourierStdL2Equiv_def, Lp.bochnerPlancherelEquivEuclideanSpace_def,
        Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
      exact h
    have hΦ_ae : (⇑Φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun p ↦ ((‖p‖ ^ 4 : ℝ) : ℂ) * (fourierStdL2Equiv d V) p := by
      filter_upwards [hΦ_eq, hV_eq, hqmp_inv.ae_eq_comp hψ_mem.coeFn_toLp] with p hp1 hp2 hp3
      have hp3' : W_hat_mathlib ((2 * Real.pi)⁻¹ • p) = ψ_mathlib ((2 * Real.pi)⁻¹ • p) := by
        simpa [Function.comp_apply, W_hat_mathlib] using hp3
      rw [hp1, hp2, hFZ, hp3']
      dsimp only [ψ_mathlib, c]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hfour : (2 * Real.pi) ^ (4 : ℕ) * ((2 * Real.pi)⁻¹ * ‖p‖) ^ 4 = ‖p‖ ^ 4 := by
        calc (2 * Real.pi) ^ (4 : ℕ) * ((2 * Real.pi)⁻¹ * ‖p‖) ^ 4
            = ((2 * Real.pi) * (2 * Real.pi)⁻¹) ^ 4 * ‖p‖ ^ 4 := by ring
          _ = ‖p‖ ^ 4 := by rw [mul_inv_cancel₀ hpi, one_pow, one_mul]
      rw [Complex.real_smul, Complex.real_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), hfour]
      push_cast
      ring
    have hΦ_symm : (⇑Φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Φ (-p)) := by
      have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
          volume volume :=
        Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
      filter_upwards [hqmp.ae_eq_comp hΦ_ae, hΦ_ae, fourierStd_ofReal_neg_ae d v]
        with p hp1 hp2 hp3
      have hp1' : Φ (-p) = ((‖-p‖ ^ 4 : ℝ) : ℂ) * (fourierStdL2Equiv d V) (-p) := by
        simpa [Function.comp_apply] using hp1
      have hp3' : (fourierStdL2Equiv d V) (-p) = star ((fourierStdL2Equiv d V) p) := hp3
      rw [hp2, hp1', norm_neg, hp3', star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj]
    obtain ⟨w, hw⟩ := SobolevH4.exists_real_of_fourier_symm hΦ_symm
    refine ⟨{ toLp := v, biharmonicL2 := w, fourier_biharmonic_ae := ?_ }, rfl⟩
    rw [hw]
    exact hΦ_ae
  · rintro ⟨u, rfl⟩
    exact u.memSobolev

/-- Essential supremum $L^\infty(\mathbb{R}^d)$ Sobolev embedding bound: for
$d \le 7$, $\|u\|_{L^\infty(\mathbb{R}^d)} \le c_e \|u\|_{H^4(\mathbb{R}^d)}$. -/
theorem sobolev_embedding_eLpNorm_top_le {d : ℕ} (hd : d ≤ 7) (u : SobolevH4 d) :
    eLpNorm u.toLp ⊤ volume ≤ ENNReal.ofReal (sobolevEmbeddingConst d * ‖u‖) := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u.toLp)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [sobolev_embedding_ae_norm_le hd u] with x hx
  rwa [Real.norm_eq_abs]

private lemma memSobolev_four_two_of_fourierMultiplierCLM_eq {d : ℕ}
    (v w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : g.HasTemperateGrowth)
    (hdist : TemperedDistribution.fourierMultiplierCLM ℂ g
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w))
    (C : ℝ)
    (hpoly : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (1 + ‖ξ‖ ^ 2) ^ 2 ≤ 2 + C * ‖g ξ‖) :
    TemperedDistribution.MemSobolev 4 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) := by
  let V := Complex.ofRealCLM.compLp v
  let W := Complex.ofRealCLM.compLp w
  have hf_dist : TemperedDistribution.smulLeftCLM ℂ g (Lp.toTemperedDistribution (𝓕 V)) =
      Lp.toTemperedDistribution (𝓕 W) := by
    rw [← Lp.fourier_toTemperedDistribution_eq V, ← Lp.fourier_toTemperedDistribution_eq W]
    have hinv := congrArg 𝓕 hdist
    rwa [TemperedDistribution.fourierMultiplierCLM_apply,
      FourierTransform.fourier_fourierInv_eq] at hinv
  have hae : (⇑(𝓕 W : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ g ξ * (𝓕 V : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ := by
    refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 W)
      (((Lp.memLp (𝓕 V)).locallyIntegrable (by norm_num)).continuous_mul hg.1.continuous)
      fun φ ↦ ?_
    have hφ := congrFun (congrArg DFunLike.coe hf_dist.symm) φ
    rw [hφ, Lp.smulLeftCLM_toTemperedDistribution_apply hg (𝓕 V) φ]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [smul_eq_mul])
  let b : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ ((4 : ℝ) / 2) : ℝ) : ℂ)
  have hb : b.HasTemperateGrowth := by fun_prop
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ b ξ * (𝓕 V) ξ
  let dom : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ 2 * ‖(𝓕 V) ξ‖ + C * ‖(𝓕 W) ξ‖
  have hdom_mem : MemLp dom 2 volume :=
    ((Lp.memLp (𝓕 V)).norm.const_mul 2).add ((Lp.memLp (𝓕 W)).norm.const_mul C)
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    hb.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 V))
  have hψ_pt : ∀ᵐ ξ ∂volume, ‖ψ ξ‖ ≤ dom ξ := by
    filter_upwards [hae] with ξ hξ
    have hexp : ((4 : ℝ) / 2) = (2 : ℕ) := by norm_num
    have hψ_norm : ‖ψ ξ‖ = (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(𝓕 V) ξ‖ := by
      dsimp only [ψ, b]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hexp,
        Real.rpow_natCast]
    rw [hψ_norm]
    dsimp only [dom]
    rw [hξ, norm_mul]
    calc (1 + ‖ξ‖ ^ 2) ^ 2 * ‖(𝓕 V) ξ‖
        ≤ (2 + C * ‖g ξ‖) * ‖(𝓕 V) ξ‖ := by gcongr; exact hpoly ξ
      _ = 2 * ‖(𝓕 V) ξ‖ + C * (‖g ξ‖ * ‖(𝓕 V) ξ‖) := by ring
  have hψ_mem : MemLp ψ 2 volume := hdom_mem.mono' hψ_meas hψ_pt
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  refine ⟨hψ_mem.toLp ψ, ?_⟩
  rw [Lp.fourier_toTemperedDistribution_eq V]
  ext φ
  rw [Lp.smulLeftCLM_toTemperedDistribution_apply hb (𝓕 V) φ, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hψ_mem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ]
  dsimp only [ψ]
  rw [smul_eq_mul, smul_eq_mul]
  ring

end SobolevEmbedding

/-! ### 2. Differential operator $l := -\Delta + \Delta^2 : H^4(\mathbb{R}^d) \to
L^2(\mathbb{R}^d)$ -/

section OperatorL

private lemma fourierStdL2Equiv_ofReal_add (d : ℕ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    fourierStdL2Equiv d (Complex.ofRealCLM.compLp (u + v)) =
      fourierStdL2Equiv d (Complex.ofRealCLM.compLp u) +
        fourierStdL2Equiv d (Complex.ofRealCLM.compLp v) := by
  have hc := map_add (Complex.ofRealCLM.compLpL 2 volume) u v
  change fourierStdL2Equiv d ((Complex.ofRealCLM.compLpL 2 volume) (u + v)) = _
  rw [hc, map_add]; rfl

private lemma fourierStdL2Equiv_ofReal_sub (d : ℕ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    fourierStdL2Equiv d (Complex.ofRealCLM.compLp (u - v)) =
      fourierStdL2Equiv d (Complex.ofRealCLM.compLp u) -
        fourierStdL2Equiv d (Complex.ofRealCLM.compLp v) := by
  have hc := map_sub (Complex.ofRealCLM.compLpL 2 volume) u v
  change fourierStdL2Equiv d ((Complex.ofRealCLM.compLpL 2 volume) (u - v)) = _
  rw [hc, map_sub]; rfl

private lemma fourierStdL2Equiv_ofReal_smul (d : ℕ) (c : ℝ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    fourierStdL2Equiv d (Complex.ofRealCLM.compLp (c • u)) =
      (c : ℂ) • fourierStdL2Equiv d (Complex.ofRealCLM.compLp u) := by
  have hc := map_smul (Complex.ofRealCLM.compLpL 2 volume) c u
  change fourierStdL2Equiv d ((Complex.ofRealCLM.compLpL 2 volume) (c • u)) = _
  rw [hc, ofReal_smul_Lp, map_smul]; rfl

private lemma symbol_l_memLp_and_norm_le {d : ℕ} (u : SobolevH4 d) :
    ∃ Φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (⇑Φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) *
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)) p) ∧
      ‖Φ‖ ≤ 3 * ‖u‖ := by
  let Uhat := fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)
  let What := fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.biharmonicL2)
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) * Uhat p
  let dom : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖Uhat p‖ + 2 * ‖What p‖
  have hdom_mem : MemLp dom 2 volume :=
    (Lp.memLp Uhat).norm.add ((Lp.memLp What).norm.const_mul 2)
  have hψ_meas : AEStronglyMeasurable ψ volume := by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
        ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) := by fun_prop
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Uhat)
  have hpt : ∀ᵐ p ∂volume, ‖ψ p‖ ≤ dom p := by
    filter_upwards [u.fourier_biharmonic_ae] with p hp
    have hψ_norm : ‖ψ p‖ = (‖p‖ ^ 2 + ‖p‖ ^ 4) * ‖Uhat p‖ := by
      dsimp only [ψ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hW_norm : ‖What p‖ = ‖p‖ ^ 4 * ‖Uhat p‖ := by
      dsimp only [What, Uhat]
      rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpoly : ‖p‖ ^ 2 + ‖p‖ ^ 4 ≤ 1 + 2 * ‖p‖ ^ 4 := by
      nlinarith [sq_nonneg (‖p‖ ^ 2 - 1)]
    rw [hψ_norm]
    dsimp only [dom]
    rw [hW_norm]
    calc (‖p‖ ^ 2 + ‖p‖ ^ 4) * ‖Uhat p‖
        ≤ (1 + 2 * ‖p‖ ^ 4) * ‖Uhat p‖ := by gcongr
      _ = ‖Uhat p‖ + 2 * (‖p‖ ^ 4 * ‖Uhat p‖) := by ring
  have hψ_mem : MemLp ψ 2 volume := hdom_mem.mono' hψ_meas hpt
  refine ⟨hψ_mem.toLp ψ, hψ_mem.coeFn_toLp, ?_⟩
  let nU : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Lp.memLp Uhat).norm.toLp (fun p ↦ ‖Uhat p‖)
  let nW : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Lp.memLp What).norm.toLp (fun p ↦ ‖What p‖)
  let domLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    nU + (2 : ℝ) • nW
  have hnorm_le : ‖hψ_mem.toLp ψ‖ ≤ ‖domLp‖ := by
    rw [Lp.norm_def, Lp.norm_def,
      ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hψ_mem.coeFn_toLp, hpt, Lp.coeFn_add nU ((2 : ℝ) • nW),
      Lp.coeFn_smul (2 : ℝ) nW,
      (Lp.memLp Uhat).norm.coeFn_toLp, (Lp.memLp What).norm.coeFn_toLp]
      with p h1 h2 h3 h4 h5 h6
    have hdom_val : domLp p = dom p := by
      dsimp only [domLp, nU, nW, dom]
      rw [h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, smul_eq_mul]
    rw [h1, hdom_val, Real.norm_of_nonneg (by dsimp only [dom]; positivity)]
    exact h2
  have hdomLp_norm : ‖domLp‖ ≤ ‖u.toLp‖ + 2 * ‖u.biharmonicL2‖ := by
    calc ‖nU + (2 : ℝ) • nW‖
        ≤ ‖nU‖ + ‖(2 : ℝ) • nW‖ := norm_add_le _ _
      _ = ‖nU‖ + 2 * ‖nW‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = ‖u.toLp‖ + 2 * ‖u.biharmonicL2‖ := by
          rw [norm_toLp_norm_eq Uhat, norm_toLp_norm_eq What]
          dsimp only [Uhat, What]
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
            norm_ofReal_compLp, norm_ofReal_compLp]
  calc ‖hψ_mem.toLp ψ‖ ≤ ‖domLp‖ := hnorm_le
    _ ≤ ‖u.toLp‖ + 2 * ‖u.biharmonicL2‖ := hdomLp_norm
    _ ≤ ‖u‖ + 2 * ‖u‖ := by
        gcongr
        · exact u.norm_toLp_le
        · exact u.norm_biharmonicL2_le
    _ = 3 * ‖u‖ := by ring

private lemma exists_negLaplacianAddBiharmonic_real {d : ℕ} (u : SobolevH4 d) :
    ∃ w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp w)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        (fun p : EuclideanSpace ℝ (Fin d) ↦
          ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) *
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)) p) ∧
      ‖w‖ ≤ 3 * ‖u‖ := by
  obtain ⟨Φ, hΦ_ae, hΦ_norm⟩ := symbol_l_memLp_and_norm_le u
  have hsymm : (⇑Φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Φ (-p)) := by
    have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
        volume volume :=
      Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
    filter_upwards [hqmp.ae_eq_comp hΦ_ae, hΦ_ae, fourierStd_ofReal_neg_ae d u.toLp]
      with p hp1 hp2 hp3
    have hp1' : Φ (-p) = ((‖-p‖ ^ 2 + ‖-p‖ ^ 4 : ℝ) : ℂ) *
        (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)) (-p) := by
      simpa [Function.comp_apply] using hp1
    have hp3' : (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)) (-p) =
        star ((fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)) p) := hp3
    rw [hp2, hp1', norm_neg, hp3', star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
  obtain ⟨w, hw⟩ := SobolevH4.exists_real_of_fourier_symm hsymm
  refine ⟨w, hw ▸ hΦ_ae, ?_⟩
  rw [← norm_ofReal_compLp w, ← (fourierStdL2Equiv d).norm_map, hw]
  exact hΦ_norm

/-- The differential operator $l := -\Delta + \Delta^2 : H^4(\mathbb{R}^d) \to
L^2(\mathbb{R}^d)$ realized via the Fourier multiplier $|p|^2 + |p|^4$. -/
def negLaplacianAddBiharmonicCLM (d : ℕ) :
    SobolevH4 d →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (exists_negLaplacianAddBiharmonic_real u).choose
      map_add' := fun u v ↦ by
        apply ofReal_compLp_injective
        apply (fourierStdL2Equiv d).injective
        change fourierStdL2Equiv d (Complex.ofRealCLM.compLp
            (exists_negLaplacianAddBiharmonic_real (u + v)).choose) =
          fourierStdL2Equiv d (Complex.ofRealCLM.compLp
            ((exists_negLaplacianAddBiharmonic_real u).choose +
              (exists_negLaplacianAddBiharmonic_real v).choose))
        rw [fourierStdL2Equiv_ofReal_add]
        apply Lp.ext_iff.mpr
        have huv := (exists_negLaplacianAddBiharmonic_real (u + v)).choose_spec.1
        have hu := (exists_negLaplacianAddBiharmonic_real u).choose_spec.1
        have hv := (exists_negLaplacianAddBiharmonic_real v).choose_spec.1
        filter_upwards [huv, hu, hv,
          Lp.coeFn_add (fourierStdL2Equiv d (Complex.ofRealCLM.compLp
              (exists_negLaplacianAddBiharmonic_real u).choose))
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp
              (exists_negLaplacianAddBiharmonic_real v).choose)),
          Lp.coeFn_add (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp))
            (fourierStdL2Equiv d (Complex.ofRealCLM.compLp v.toLp))]
          with p hpuv hpu hpv hp1 hp2
        rw [hpuv, SobolevH4.toLp_add, fourierStdL2Equiv_ofReal_add, hp2, Pi.add_apply,
          hp1, Pi.add_apply, hpu, hpv]
        ring
      map_smul' := fun c u ↦ by
        apply ofReal_compLp_injective
        apply (fourierStdL2Equiv d).injective
        dsimp only [RingHom.id_apply]
        change fourierStdL2Equiv d (Complex.ofRealCLM.compLp
            (exists_negLaplacianAddBiharmonic_real (c • u)).choose) =
          fourierStdL2Equiv d (Complex.ofRealCLM.compLp
            (c • (exists_negLaplacianAddBiharmonic_real u).choose))
        rw [fourierStdL2Equiv_ofReal_smul]
        apply Lp.ext_iff.mpr
        have hcu := (exists_negLaplacianAddBiharmonic_real (c • u)).choose_spec.1
        have hu := (exists_negLaplacianAddBiharmonic_real u).choose_spec.1
        filter_upwards [hcu, hu,
          Lp.coeFn_smul (c : ℂ) (fourierStdL2Equiv d (Complex.ofRealCLM.compLp
            (exists_negLaplacianAddBiharmonic_real u).choose)),
          Lp.coeFn_smul (c : ℂ) (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp))]
          with p hpcu hpu hp1 hp2
        rw [hpcu, SobolevH4.toLp_smul, fourierStdL2Equiv_ofReal_smul, hp2, Pi.smul_apply,
          hp1, Pi.smul_apply, hpu, smul_eq_mul, smul_eq_mul]
        ring }
    3 (fun u ↦ (exists_negLaplacianAddBiharmonic_real u).choose_spec.2)

/-- Fourier symbol identity for $l = -\Delta + \Delta^2$:
$\widehat{lu}(p) = (|p|^2 + |p|^4)\widehat{u}(p)$ almost everywhere. -/
theorem fourier_negLaplacianAddBiharmonicCLM_ae {d : ℕ} (u : SobolevH4 d) :
    (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp (negLaplacianAddBiharmonicCLM d u))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun p ↦ ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) *
        (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)) p :=
  (exists_negLaplacianAddBiharmonic_real u).choose_spec.1

/-- For $d \ge 1$ (`[NeZero d]`), the operator $l = -\Delta + \Delta^2$ has trivial kernel and is
therefore injective. -/
theorem negLaplacianAddBiharmonicCLM_injective (d : ℕ) [NeZero d] :
    Function.Injective (negLaplacianAddBiharmonicCLM d) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩
      simp at h0⟩⟩
  have hzero_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) ∂volume, p ≠ 0 := by
    simp only [ae_iff, not_not]
    exact measure_singleton (0 : EuclideanSpace ℝ (Fin d))
  have hU_zero : fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp) = 0 := by
    apply Lp.ext_iff.mpr
    have h0_comp : Complex.ofRealCLM.compLp
        (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 :=
      map_zero (Complex.ofRealCLM.compLpL 2 volume)
    filter_upwards [fourier_negLaplacianAddBiharmonicCLM_ae u, hzero_ae,
      Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with p hp hp0 h0
    rw [hu, h0_comp, map_zero] at hp
    rw [h0] at hp ⊢
    dsimp only [Pi.zero_apply] at hp ⊢
    have hpos : 0 < ‖p‖ ^ 2 + ‖p‖ ^ 4 := by
      have hpnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      positivity
    have hsym_ne : ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    exact (mul_eq_zero.mp hp.symm).resolve_left hsym_ne
  apply SobolevH4.ext_toLp
  apply ofReal_compLp_injective
  apply (fourierStdL2Equiv d).injective
  have h0_comp : Complex.ofRealCLM.compLp
      (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 :=
    map_zero (Complex.ofRealCLM.compLpL 2 volume)
  change fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp) =
    fourierStdL2Equiv d (Complex.ofRealCLM.compLp (0 : SobolevH4 d).toLp)
  rw [hU_zero, SobolevH4.toLp_zero, h0_comp, map_zero]

/-- Every $\lambda \in [0, +\infty)$ is an approximate eigenvalue of $l = -\Delta + \Delta^2$ on
$H^4(\mathbb{R}^d)$ for $d \ge 1$, showing that the essential spectrum fills
$[0, +\infty)$ and $l$ is non-Fredholm. -/
theorem negLaplacianAddBiharmonicCLM_approx_zero_eigenvalue (d : ℕ) [NeZero d]
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ ε > 0, ∃ u : SobolevH4 d, u ≠ 0 ∧
      ‖negLaplacianAddBiharmonicCLM d u - lam • u.toLp‖ ≤ ε * ‖u‖ := by
  intro ε hε
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let t₀ : ℝ := (-1 + Real.sqrt (1 + 4 * lam)) / 2
  have ht₀_nonneg : 0 ≤ t₀ := by
    have hsqrt : 1 ≤ Real.sqrt (1 + 4 * lam) :=
      Real.one_le_sqrt.mpr (by linarith)
    dsimp only [t₀]
    linarith
  let r₀ : ℝ := Real.sqrt t₀
  have hr₀_nonneg : 0 ≤ r₀ := Real.sqrt_nonneg t₀
  have hr₀_eq : r₀ ^ 2 + r₀ ^ 4 = lam := by
    have hsq : r₀ ^ 2 = t₀ := Real.sq_sqrt ht₀_nonneg
    have h4 : r₀ ^ 4 = t₀ ^ 2 := by
      calc r₀ ^ 4 = (r₀ ^ 2) ^ 2 := by ring
        _ = t₀ ^ 2 := by rw [hsq]
    rw [hsq, h4]
    have hdisc : Real.sqrt (1 + 4 * lam) ^ 2 = 1 + 4 * lam :=
      Real.sq_sqrt (by linarith)
    dsimp only [t₀]
    nlinarith
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  let p₀ : EuclideanSpace ℝ (Fin d) := r₀ • e₀
  have hp₀_norm : ‖p₀‖ = r₀ := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr₀_nonneg]
  have hp₀_sym : ‖p₀‖ ^ 2 + ‖p₀‖ ^ 4 = lam := by
    rw [hp₀_norm, hr₀_eq]
  let symFn : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ‖p‖ ^ 2 + ‖p‖ ^ 4
  have hsym_cont : Continuous symFn := by fun_prop
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hsym_cont.continuousAt (x := p₀)) ε hε
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball p₀ δ ∪ Metric.ball (-p₀) δ
  have hS_open : IsOpen S := Metric.isOpen_ball.union Metric.isOpen_ball
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hS_nonempty : S.Nonempty := ⟨p₀, Or.inl (Metric.mem_ball_self hδ_pos)⟩
  have hS_sub : S ⊆ Metric.closedBall 0 (r₀ + δ) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hp with hp | hp
    · rw [Metric.mem_ball, dist_eq_norm] at hp
      calc ‖p‖ = ‖(p - p₀) + p₀‖ := by abel_nf
        _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
        _ ≤ δ + r₀ := by linarith [hp.le, hp₀_norm]
        _ = r₀ + δ := add_comm _ _
    · rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hp
      calc ‖p‖ = ‖(p + p₀) + (-p₀)‖ := by abel_nf
        _ ≤ ‖p + p₀‖ + ‖-p₀‖ := norm_add_le _ _
        _ ≤ δ + r₀ := by rw [norm_neg]; linarith [hp.le, hp₀_norm]
        _ = r₀ + δ := add_comm _ _
  have hS_fin : volume S ≠ ∞ :=
    ((measure_mono hS_sub).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r₀ + δ)).measure_lt_top).ne
  have hS_pos : 0 < volume S := hS_open.measure_pos volume hS_nonempty
  have hS_sym : ∀ p, -p ∈ S ↔ p ∈ S := by
    intro p
    simp only [S, Set.mem_union, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro (h | h)
      · right
        rwa [sub_neg_eq_add, show p + p₀ = -(-p - p₀) by abel, norm_neg]
      · left
        rwa [show p - p₀ = -(-p - -p₀) by abel, norm_neg]
    · rintro (h | h)
      · right
        rwa [sub_neg_eq_add, show -p + p₀ = -(p - p₀) by abel, norm_neg]
      · left
        rwa [show -p - p₀ = -(p - -p₀) by abel, norm_neg]
  have hS_close : ∀ p ∈ S, |symFn p - lam| ≤ ε := by
    intro p hp
    rcases hp with hp | hp
    · have h := hδ_ball hp
      dsimp only [symFn] at h ⊢
      rw [Real.dist_eq, hp₀_sym] at h
      exact h.le
    · have hneg : -p ∈ Metric.ball p₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
        rwa [show -p - p₀ = -(p - -p₀) by abel, norm_neg]
      have h := hδ_ball hneg
      dsimp only [symFn] at h ⊢
      rw [Real.dist_eq, hp₀_sym, norm_neg] at h
      exact h.le
  let Ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.indicatorConstLp 2 hS_meas hS_fin (1 : ℂ)
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    have hnorm : ‖Ψ‖ = ‖(1 : ℂ)‖ * volume.real S ^ (1 / (2 : ℝ≥0∞).toReal) :=
      MeasureTheory.norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top
    rw [h0, norm_zero, norm_one, one_mul, ENNReal.toReal_ofNat] at hnorm
    have hreal_pos : 0 < volume.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin
    have hrpow_pos : 0 < volume.real S ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos hreal_pos _
    linarith
  have hqmp : QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ) • p)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have hΨ_coe :=
    indicatorConstLp_coeFn (p := 2) (hs := hS_meas) (hμs := hS_fin) (c := (1 : ℂ))
  have hΨ_symm : (⇑Ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Ψ (-p)) := by
    filter_upwards [hΨ_coe, hqmp.ae_eq_comp hΨ_coe] with p hp1 hp2
    have hp2' : Ψ (-p) = S.indicator (fun _ ↦ (1 : ℂ)) (-p) := by
      simpa [Function.comp_apply] using hp2
    rw [hp1, hp2']
    by_cases hp : p ∈ S
    · have hnp : -p ∈ S := (hS_sym p).mpr hp
      simp [Set.indicator_of_mem hp, Set.indicator_of_mem hnp]
    · have hnp : -p ∉ S := fun h ↦ hp ((hS_sym p).mp h)
      simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hnp]
  obtain ⟨u₀, hu₀⟩ := SobolevH4.exists_real_of_fourier_symm hΨ_symm
  let ψ4 : EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦ ((‖p‖ ^ 4 : ℝ) : ℂ) * Ψ p
  have hψ4_mem : MemLp ψ4 2 volume := by
    refine ((Lp.memLp Ψ).norm.const_mul ((r₀ + δ) ^ 4)).mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) ↦
        ((‖p‖ ^ 4 : ℝ) : ℂ)).aestronglyMeasurable).mul (Lp.aestronglyMeasurable Ψ)
    · filter_upwards [hΨ_coe] with p hp
      dsimp only [ψ4]
      rw [hp]
      by_cases hmem : p ∈ S
      · simp only [Set.indicator_of_mem hmem, norm_one, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_pow, abs_norm]
        exact pow_le_pow_left₀ (norm_nonneg p) (by
          have hb := hS_sub hmem
          rwa [Metric.mem_closedBall, dist_zero_right] at hb) 4
      · simp [Set.indicator_of_notMem hmem]
  let Φ4 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hψ4_mem.toLp ψ4
  have hΦ4_symm : (⇑Φ4 : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun p ↦ star (Φ4 (-p)) := by
    filter_upwards [hψ4_mem.coeFn_toLp, hqmp.ae_eq_comp hψ4_mem.coeFn_toLp, hΨ_symm]
      with p hp1 hp2 hp3
    have hp2' : Φ4 (-p) = ψ4 (-p) := by simpa [Function.comp_apply] using hp2
    have hΨ_star : Ψ (-p) = star (Ψ p) :=
      (star_star (Ψ (-p))).symm.trans (congrArg star hp3.symm)
    rw [hp1, hp2']
    dsimp only [ψ4]
    rw [norm_neg, hΨ_star, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  obtain ⟨w₀, hw₀⟩ := SobolevH4.exists_real_of_fourier_symm hΦ4_symm
  let u : SobolevH4 d :=
    { toLp := u₀
      biharmonicL2 := w₀
      fourier_biharmonic_ae := by
        rw [hw₀, hu₀]
        exact hψ4_mem.coeFn_toLp }
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hΨ_ne
    have h0_comp : Complex.ofRealCLM.compLp
        (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) = 0 :=
      map_zero (Complex.ofRealCLM.compLpL 2 volume)
    rw [← hu₀, show u₀ = u.toLp from rfl, h0, SobolevH4.toLp_zero, h0_comp, map_zero]
  refine ⟨u, hu_ne, ?_⟩
  let diff := negLaplacianAddBiharmonicCLM d u - lam • u.toLp
  have hdiff_norm : ‖diff‖ =
      ‖fourierStdL2Equiv d (Complex.ofRealCLM.compLp diff)‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_ofReal_compLp]
  have hdiff_ae :
      (⇑(fourierStdL2Equiv d (Complex.ofRealCLM.compLp diff)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun p ↦ ((symFn p - lam : ℝ) : ℂ) * Ψ p := by
    have hlin : fourierStdL2Equiv d (Complex.ofRealCLM.compLp diff) =
        fourierStdL2Equiv d (Complex.ofRealCLM.compLp (negLaplacianAddBiharmonicCLM d u)) -
          (lam : ℂ) • fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp) := by
      dsimp only [diff]
      rw [fourierStdL2Equiv_ofReal_sub, fourierStdL2Equiv_ofReal_smul]
    rw [hlin]
    filter_upwards [
      Lp.coeFn_sub
        (fourierStdL2Equiv d (Complex.ofRealCLM.compLp (negLaplacianAddBiharmonicCLM d u)))
        ((lam : ℂ) • fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)),
      Lp.coeFn_smul (lam : ℂ) (fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp)),
      fourier_negLaplacianAddBiharmonicCLM_ae u] with p hp1 hp2 hp3
    rw [hp1, Pi.sub_apply, hp2, Pi.smul_apply, hp3, smul_eq_mul]
    have hu_eq : fourierStdL2Equiv d (Complex.ofRealCLM.compLp u.toLp) = Ψ := hu₀
    rw [hu_eq]
    dsimp only [symFn]
    simp only [Complex.ofReal_sub]
    ring
  have hle_Psi : ‖fourierStdL2Equiv d (Complex.ofRealCLM.compLp diff)‖ ≤ ε * ‖Ψ‖ := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hε.le,
      ← ENNReal.toReal_mul,
      ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)),
      ← Real.eNorm_of_nonneg hε.le, ← eLpNorm_const_smul ε]
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hdiff_ae, hΨ_coe] with p hp1 hp2
    rw [hp1, Pi.smul_apply, hp2]
    by_cases hmem : p ∈ S
    · simp only [Set.indicator_of_mem hmem, norm_smul, norm_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact hS_close p hmem
    · simp [Set.indicator_of_notMem hmem]
  have hPsi_norm_le : ‖Ψ‖ ≤ ‖u‖ := by
    rw [← hu₀, LinearIsometryEquiv.norm_map, norm_ofReal_compLp]
    exact u.norm_toLp_le
  calc ‖negLaplacianAddBiharmonicCLM d u - lam • u.toLp‖
      = ‖fourierStdL2Equiv d (Complex.ofRealCLM.compLp diff)‖ := hdiff_norm
    _ ≤ ε * ‖Ψ‖ := hle_Psi
    _ ≤ ε * ‖u‖ := by gcongr

private lemma fourier_negLaplacianAddBiharmonic_mathlib_ae {d : ℕ} (u : SobolevH4 d) :
    (⇑(𝓕 (Complex.ofRealCLM.compLp (negLaplacianAddBiharmonicCLM d u)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((2 * Real.pi) ^ (2 : ℕ) * ‖ξ‖ ^ 2 +
        (2 * Real.pi) ^ (4 : ℕ) * ‖ξ‖ ^ 4 : ℝ) : ℂ) *
        (𝓕 (Complex.ofRealCLM.compLp u.toLp) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ := by
  let U := Complex.ofRealCLM.compLp u.toLp
  let L := Complex.ofRealCLM.compLp (negLaplacianAddBiharmonicCLM d u)
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hc2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) • ξ)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc2
  have hL_eq : (⇑(fourierStdL2Equiv d L) : _) =ᵐ[volume]
      fun p ↦ (|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 L) ((2 * Real.pi)⁻¹ • p) := by
    have h := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
      (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (2 * Real.pi)⁻¹ hc (𝓕 L)
    rw [finrank_euclideanSpace_fin] at h
    rw [fourierStdL2Equiv_def, Lp.bochnerPlancherelEquivEuclideanSpace_def,
      Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    exact h
  have hU_eq : (⇑(fourierStdL2Equiv d U) : _) =ᵐ[volume]
      fun p ↦ (|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 U) ((2 * Real.pi)⁻¹ • p) := by
    have h := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv
      (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (2 * Real.pi)⁻¹ hc (𝓕 U)
    rw [finrank_euclideanSpace_fin] at h
    rw [fourierStdL2Equiv_def, Lp.bochnerPlancherelEquivEuclideanSpace_def,
      Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    exact h
  have hcompat := fourier_negLaplacianAddBiharmonicCLM_ae u
  have hcomb : ∀ᵐ p ∂volume,
      (|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 L) ((2 * Real.pi)⁻¹ • p) =
        ((‖p‖ ^ 2 + ‖p‖ ^ 4 : ℝ) : ℂ) *
          ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) • (𝓕 U) ((2 * Real.pi)⁻¹ • p)) := by
    filter_upwards [hcompat, hL_eq, hU_eq] with p hp1 hp2 hp3
    rw [← hp2, ← hp3, hp1]
  filter_upwards [hqmp.ae_eq_comp hcomb] with ξ hξ
  dsimp only [Function.comp_apply] at hξ
  have hsmul_inv : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ) = ξ := by
    rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
  rw [hsmul_inv] at hξ
  have hscale_ne : ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  rw [Complex.real_smul, Complex.real_smul] at hξ
  have hξ' : ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (𝓕 L) ξ =
      ((|(2 * Real.pi)⁻¹| ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (((‖(2 * Real.pi) • ξ‖ ^ 2 + ‖(2 * Real.pi) • ξ‖ ^ 4 : ℝ) : ℂ) * (𝓕 U) ξ) := by
    linear_combination hξ
  have hcancel := mul_left_cancel₀ hscale_ne hξ'
  rw [hcancel, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
  push_cast
  ring

private lemma toTemperedDistribution_eq_fourierMultiplierCLM_of_ae {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : g.HasTemperateGrowth)
    (U V : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hae : (⇑(𝓕 V : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ g ξ * (𝓕 U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ) :
    Lp.toTemperedDistribution V =
      TemperedDistribution.fourierMultiplierCLM ℂ g (Lp.toTemperedDistribution U) := by
  have hinv : 𝓕⁻ (𝓕 (Lp.toTemperedDistribution V)) = Lp.toTemperedDistribution V :=
    FourierTransform.fourierInv_fourier_eq (Lp.toTemperedDistribution V)
  rw [TemperedDistribution.fourierMultiplierCLM_apply, ← hinv]
  congr 1
  rw [Lp.fourier_toTemperedDistribution_eq V, Lp.fourier_toTemperedDistribution_eq U]
  ext φ
  rw [Lp.toTemperedDistribution_apply,
    Lp.smulLeftCLM_toTemperedDistribution_apply hg (𝓕 U) φ]
  refine integral_congr_ae (hae.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, smul_eq_mul, smul_eq_mul]
  ring

private lemma distributional_biharmonic_eq_fourierMultiplierCLM {d : ℕ}
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Δ (Δ (Lp.toTemperedDistribution U)) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (((2 * Real.pi) ^ (4 : ℕ) : ℝ) : ℂ) * (↑(‖ξ‖ ^ 2) * ↑(‖ξ‖ ^ 2)))
        (Lp.toTemperedDistribution U) := by
  let g₂ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ ↑(‖ξ‖ ^ 2)
  have hg₂ : g₂.HasTemperateGrowth := by fun_prop
  have hΔU : Δ (Lp.toTemperedDistribution U) =
      -(2 * Real.pi) ^ 2 •
        TemperedDistribution.fourierMultiplierCLM ℂ g₂ (Lp.toTemperedDistribution U) :=
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM (Lp.toTemperedDistribution U)
  rw [hΔU, TemperedDistribution.laplacian_eq_fourierMultiplierCLM]
  simp only [← algebraMap_smul ℂ (-(2 * Real.pi) ^ 2)]
  rw [map_smul, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg₂ hg₂,
    smul_smul, ← smul_apply,
    ← TemperedDistribution.fourierMultiplierCLM_smul (hg₂.mul hg₂)]
  congr 2; ext ξ; dsimp only [g₂, Pi.smul_apply, Pi.mul_apply]; simp only [smul_eq_mul]
  change (((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ)) *
      ((‖ξ‖ ^ 2 : ℝ) * (‖ξ‖ ^ 2 : ℝ)) = _
  push_cast; ring

private lemma distributional_negLaplacianAddBiharmonic_eq_fourierMultiplierCLM {d : ℕ}
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    -Δ (Lp.toTemperedDistribution U) + Δ (Δ (Lp.toTemperedDistribution U)) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (((2 * Real.pi) ^ (2 : ℕ) : ℝ) : ℂ) * ↑(‖ξ‖ ^ 2) +
            (((2 * Real.pi) ^ (4 : ℕ) : ℝ) : ℂ) * (↑(‖ξ‖ ^ 2) * ↑(‖ξ‖ ^ 2)))
        (Lp.toTemperedDistribution U) := by
  let g₂ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ ↑(‖ξ‖ ^ 2)
  have hg₂ : g₂.HasTemperateGrowth := by fun_prop
  let g_l : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    (((2 * Real.pi) ^ (2 : ℕ) : ℝ) : ℂ) * g₂ ξ +
      (((2 * Real.pi) ^ (4 : ℕ) : ℝ) : ℂ) * (g₂ ξ * g₂ ξ)
  have hg_l : g_l.HasTemperateGrowth := by fun_prop
  have hΔU : Δ (Lp.toTemperedDistribution U) =
      -(2 * Real.pi) ^ 2 •
        TemperedDistribution.fourierMultiplierCLM ℂ g₂ (Lp.toTemperedDistribution U) :=
    TemperedDistribution.laplacian_eq_fourierMultiplierCLM (Lp.toTemperedDistribution U)
  change _ = TemperedDistribution.fourierMultiplierCLM ℂ g_l (Lp.toTemperedDistribution U)
  rw [hΔU, TemperedDistribution.laplacian_eq_fourierMultiplierCLM]
  simp only [← algebraMap_smul ℂ (-(2 * Real.pi) ^ 2)]
  rw [map_smul, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg₂ hg₂,
    smul_smul, ← neg_smul, ← smul_apply, ← smul_apply,
    ← TemperedDistribution.fourierMultiplierCLM_smul hg₂,
    ← TemperedDistribution.fourierMultiplierCLM_smul (hg₂.mul hg₂),
    TemperedDistribution.fourierMultiplierCLM_apply,
    TemperedDistribution.fourierMultiplierCLM_apply,
    TemperedDistribution.fourierMultiplierCLM_apply]
  have hfunc :
      (-(algebraMap ℝ ℂ (-(2 * Real.pi) ^ 2)) • g₂) +
        ((algebraMap ℝ ℂ (-(2 * Real.pi) ^ 2) *
          algebraMap ℝ ℂ (-(2 * Real.pi) ^ 2)) • (g₂ * g₂)) = g_l := by
    ext ξ; dsimp only [g_l, g₂]; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    have hpi : (algebraMap ℝ ℂ (-(2 * Real.pi) ^ 2)) = ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) := rfl
    rw [hpi]; push_cast; ring
  ext φ
  rw [show ∀ (A B : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ),
      (A + B) φ = A φ + B φ from fun _ _ ↦ rfl,
    TemperedDistribution.fourierInv_apply, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    ← map_add]
  congr 1; ext ξ; simp only [add_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply hg_l, ← add_smul]
  exact congrArg (· • (𝓕⁻ φ) ξ) (congrFun hfunc ξ)

/-- The tempered distribution associated with `u.biharmonicL2` coincides with the iterated
distributional bi-Laplacian $\Delta(\Delta u)$. -/
theorem toTemperedDistribution_biharmonicL2_eq {d : ℕ} (u : SobolevH4 d) :
    Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.biharmonicL2) =
      Δ (Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp))) := by
  let U := Complex.ofRealCLM.compLp u.toLp
  rw [distributional_biharmonic_eq_fourierMultiplierCLM U]
  refine toTemperedDistribution_eq_fourierMultiplierCLM_of_ae (by fun_prop) U
    (Complex.ofRealCLM.compLp u.biharmonicL2) ?_
  filter_upwards [fourier_biharmonic_mathlib_ae u] with ξ hξ
  rw [hξ]; push_cast; ring

/-- Characterization of $H^4(\mathbb{R}^d)$ via distributional bi-Laplacian: a real
$L^2(\mathbb{R}^d)$ function $v$ lies in `SobolevH4 d` if and only if its distributional
bi-Laplacian $\Delta^2 v$ is represented by a real $L^2(\mathbb{R}^d)$ function. -/
theorem mem_sobolevH4_iff_exists_biharmonicL2_distributional {d : ℕ}
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∃ u : SobolevH4 d, u.toLp = v) ↔
      ∃ w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        Δ (Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v))) =
          Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.biharmonicL2, (toTemperedDistribution_biharmonicL2_eq u).symm⟩
  · rintro ⟨w, hw⟩
    rw [← memSobolev_four_two_iff]
    let V := Complex.ofRealCLM.compLp v
    let g₄ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
      (((2 * Real.pi) ^ (4 : ℕ) : ℝ) : ℂ) * (↑(‖ξ‖ ^ 2) * ↑(‖ξ‖ ^ 2))
    refine memSobolev_four_two_of_fourierMultiplierCLM_eq v w (by fun_prop)
      ((distributional_biharmonic_eq_fourierMultiplierCLM V).symm.trans hw)
      (2 / (2 * Real.pi) ^ (4 : ℕ)) fun ξ ↦ ?_
    have hg₄_norm : ‖g₄ ξ‖ = (2 * Real.pi) ^ (4 : ℕ) * ‖ξ‖ ^ 4 := by
      dsimp only [g₄]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      ring
    have hpi_ne : (2 * Real.pi) ^ (4 : ℕ) ≠ 0 := by positivity
    rw [hg₄_norm, show (2 / (2 * Real.pi) ^ (4 : ℕ)) * ((2 * Real.pi) ^ (4 : ℕ) * ‖ξ‖ ^ 4) =
      2 * ‖ξ‖ ^ 4 by field_simp [hpi_ne]]
    nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1)]

/-- The tempered distribution associated with `negLaplacianAddBiharmonicCLM d u` coincides with
the distributional operator $-\Delta u + \Delta^2 u$. -/
theorem toTemperedDistribution_negLaplacianAddBiharmonicCLM_eq {d : ℕ} (u : SobolevH4 d) :
    Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (negLaplacianAddBiharmonicCLM d u)) =
      -Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) +
        Δ (Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp))) := by
  let U := Complex.ofRealCLM.compLp u.toLp
  rw [distributional_negLaplacianAddBiharmonic_eq_fourierMultiplierCLM U]
  refine toTemperedDistribution_eq_fourierMultiplierCLM_of_ae (by fun_prop) U
    (Complex.ofRealCLM.compLp (negLaplacianAddBiharmonicCLM d u)) ?_
  filter_upwards [fourier_negLaplacianAddBiharmonic_mathlib_ae u] with ξ hξ
  rw [hξ]; push_cast; ring

/-- Strong $L^2(\mathbb{R}^d)$ equality $l u = f$ holds if and only if
$-\Delta u + \Delta^2 u = f$ in the sense of tempered distributions. -/
theorem negLaplacianAddBiharmonicCLM_eq_iff_distributional {d : ℕ} (u : SobolevH4 d)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    negLaplacianAddBiharmonicCLM d u = f ↔
      -Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp)) +
        Δ (Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp))) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f) := by
  rw [← toTemperedDistribution_negLaplacianAddBiharmonicCLM_eq u]
  constructor
  · rintro rfl; rfl
  · intro h
    apply ofReal_compLp_injective
    exact LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot h

/-- Elliptic $L^2 \to H^4$ regularity bootstrap (`Lemma 4.1`, `valnbi.tex:1026-1046`): if
$v \in L^2(\mathbb{R}^d)$ satisfies $-\Delta v + \Delta^2 v = f$ in the sense of tempered
distributions with $f \in L^2(\mathbb{R}^d)$, then $v$ belongs to `SobolevH4 d` and satisfies
`negLaplacianAddBiharmonicCLM d u = f`. -/
theorem sobolevH4_of_distributional_negLaplacianAddBiharmonic_eq {d : ℕ}
    (v f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf : -Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) +
        Δ (Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v))) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) :
    ∃ u : SobolevH4 d, u.toLp = v ∧ negLaplacianAddBiharmonicCLM d u = f := by
  let V := Complex.ofRealCLM.compLp v
  let g_l : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    (((2 * Real.pi) ^ (2 : ℕ) : ℝ) : ℂ) * ↑(‖ξ‖ ^ 2) +
      (((2 * Real.pi) ^ (4 : ℕ) : ℝ) : ℂ) * (↑(‖ξ‖ ^ 2) * ↑(‖ξ‖ ^ 2))
  have hv_memSobolev : TemperedDistribution.MemSobolev 4 2 (Lp.toTemperedDistribution V) := by
    refine memSobolev_four_two_of_fourierMultiplierCLM_eq v f (by fun_prop)
      ((distributional_negLaplacianAddBiharmonic_eq_fourierMultiplierCLM V).symm.trans hf)
      (2 / (2 * Real.pi) ^ (4 : ℕ)) fun ξ ↦ ?_
    have hgl_norm : ‖g_l ξ‖ =
        (2 * Real.pi) ^ (2 : ℕ) * ‖ξ‖ ^ 2 + (2 * Real.pi) ^ (4 : ℕ) * ‖ξ‖ ^ 4 := by
      have hmul : g_l ξ = ((((2 * Real.pi) ^ (2 : ℕ) * ‖ξ‖ ^ 2 +
          (2 * Real.pi) ^ (4 : ℕ) * ‖ξ‖ ^ 4 : ℝ)) : ℂ) := by
        dsimp only [g_l]; push_cast; ring
      rw [hmul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpi_ne : (2 * Real.pi) ^ (4 : ℕ) ≠ 0 := by positivity
    have hnonneg : 0 ≤ (2 / (2 * Real.pi) ^ (4 : ℕ)) * ((2 * Real.pi) ^ (2 : ℕ) * ‖ξ‖ ^ 2) := by
      positivity
    rw [hgl_norm, show (2 / (2 * Real.pi) ^ (4 : ℕ)) *
        ((2 * Real.pi) ^ (2 : ℕ) * ‖ξ‖ ^ 2 + (2 * Real.pi) ^ (4 : ℕ) * ‖ξ‖ ^ 4) =
      (2 / (2 * Real.pi) ^ (4 : ℕ)) * ((2 * Real.pi) ^ (2 : ℕ) * ‖ξ‖ ^ 2) + 2 * ‖ξ‖ ^ 4 by
        field_simp [hpi_ne]]
    nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1)]
  obtain ⟨u, rfl⟩ := (memSobolev_four_two_iff v).mp hv_memSobolev
  exact ⟨u, rfl, (negLaplacianAddBiharmonicCLM_eq_iff_distributional u f).mpr hf⟩

/-- For $d \ge 1$ (`[NeZero d]`), $l = -\Delta + \Delta^2 : H^4(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$
does not admit a bounded left inverse, i.e., there is no constant $C$ such that
$\|u\|_{H^4} \le C \|lu\|_{L^2}$ for all $u \in H^4(\mathbb{R}^d)$. -/
theorem not_exists_bounded_left_inverse_negLaplacianAddBiharmonicCLM (d : ℕ) [NeZero d] :
    ¬ ∃ C : ℝ, ∀ u : SobolevH4 d, ‖u‖ ≤ C * ‖negLaplacianAddBiharmonicCLM d u‖ := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hε : 0 < (2 * C')⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨u, hu_ne, hu_bound⟩ :=
    negLaplacianAddBiharmonicCLM_approx_zero_eigenvalue d 0 le_rfl (2 * C')⁻¹ hε
  rw [zero_smul, sub_zero] at hu_bound
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hle1 : ‖u‖ ≤ C' * ‖negLaplacianAddBiharmonicCLM d u‖ := by
    calc ‖u‖ ≤ C * ‖negLaplacianAddBiharmonicCLM d u‖ := hC u
      _ ≤ C' * ‖negLaplacianAddBiharmonicCLM d u‖ := by
          gcongr
          exact le_max_left C 1
  have hle2 : C' * ‖negLaplacianAddBiharmonicCLM d u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
    calc C' * ‖negLaplacianAddBiharmonicCLM d u‖
        ≤ C' * ((2 * C')⁻¹ * ‖u‖) := by gcongr
      _ = (1 / 2 : ℝ) * ‖u‖ := by field_simp [hC'_pos.ne']
  linarith

/-- For $d \ge 1$ (`[NeZero d]`), the operator $l = -\Delta + \Delta^2 : H^4(\mathbb{R}^d) \to
L^2(\mathbb{R}^d)$ has no bounded inverse. -/
theorem not_exists_bounded_inverse_negLaplacianAddBiharmonicCLM (d : ℕ) [NeZero d] :
    ¬ ∃ S : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ] SobolevH4 d,
      ∀ u : SobolevH4 d, S (negLaplacianAddBiharmonicCLM d u) = u := by
  rintro ⟨S, hS⟩
  apply not_exists_bounded_left_inverse_negLaplacianAddBiharmonicCLM d
  refine ⟨‖S‖, fun u ↦ ?_⟩
  calc ‖u‖ = ‖S (negLaplacianAddBiharmonicCLM d u)‖ := by rw [hS u]
    _ ≤ ‖S‖ * ‖negLaplacianAddBiharmonicCLM d u‖ := S.le_opNorm _

/-- For $d \ge 1$ (`[NeZero d]`), the image of $l = -\Delta + \Delta^2 : H^4(\mathbb{R}^d) \to
L^2(\mathbb{R}^d)$ is not closed in $L^2(\mathbb{R}^d)$, so $l$ fails to satisfy the Fredholm
property. -/
theorem not_isClosed_range_negLaplacianAddBiharmonicCLM (d : ℕ) [NeZero d] :
    ¬ IsClosed (Set.range (negLaplacianAddBiharmonicCLM d)) := by
  intro hclosed
  let R : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    LinearMap.range (negLaplacianAddBiharmonicCLM d).toLinearMap
  have hR_closed : IsClosed (R : Set (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
    simpa [R, LinearMap.coe_range] using hclosed
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let L : SobolevH4 d →L[ℝ] R :=
    (negLaplacianAddBiharmonicCLM d).codRestrict R fun u ↦ ⟨u, rfl⟩
  have hker : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u v huv
    exact negLaplacianAddBiharmonicCLM_injective d (congrArg Subtype.val huv)
  have hrange : LinearMap.range L.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, u, rfl⟩
    exact ⟨u, rfl⟩
  let e : SobolevH4 d ≃L[ℝ] R := ContinuousLinearEquiv.ofBijective L hker hrange
  apply not_exists_bounded_left_inverse_negLaplacianAddBiharmonicCLM d
  refine ⟨‖(e.symm : R →L[ℝ] SobolevH4 d)‖, fun u ↦ ?_⟩
  have hu : (e.symm : R →L[ℝ] SobolevH4 d) (L u) = u := e.symm_apply_apply u
  calc ‖u‖ = ‖(e.symm : R →L[ℝ] SobolevH4 d) (L u)‖ := by rw [hu]
    _ ≤ ‖(e.symm : R →L[ℝ] SobolevH4 d)‖ * ‖L u‖ := (e.symm : R →L[ℝ] SobolevH4 d).le_opNorm _
    _ = ‖(e.symm : R →L[ℝ] SobolevH4 d)‖ * ‖negLaplacianAddBiharmonicCLM d u‖ := rfl

end OperatorL

end Papers.arxiv_2603_07804
