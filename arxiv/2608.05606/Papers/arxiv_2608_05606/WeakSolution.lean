module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05606.FiniteDissipation
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic
public import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Weak Solutions, Energy Balance, Torque Operator, and Maxwell Constraints

Formalizes Section 2.3 (`def:weak_solution`, `prop:energy_balance_weak_solution`, the space-time
Faraday identity, and `rem:maxwell_constraints`) and the port-Hamiltonian torque operator and its
adjoint from Section 2.4 (`subsec:pH_modeling`) of
`paper_weak.tex` (`arXiv:2608.05606`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Source
discrepancies:
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Coupling Operators: Winding, Motional Cross Product, Torque, and Adjoint -/
section CouplingOperators
private lemma ae_norm_le_essSup {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {f : Euclid3 → E} (hf : MemLp f ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNormEssSup f μ).toReal := by
  have hne : eLpNormEssSup f μ ≠ ∞ := (eLpNormEssSup_le_eLpNorm_top.trans_lt hf.eLpNorm_lt_top).ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  simpa using ENNReal.toReal_mono hne hx

private lemma lp_norm_le_mul_of_ae_le {D : Set Euclid3} {u v : L2On D} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂volume.restrict D, ‖v x‖ ≤ C * ‖u x‖) : ‖v‖ ≤ C * ‖u‖ := by
  have hle : eLpNorm (v : Euclid3 → Euclid3) 2 (volume.restrict D) ≤
      ENNReal.ofReal C * eLpNorm (u : Euclid3 → Euclid3) 2 (volume.restrict D) := by
    calc eLpNorm (v : Euclid3 → Euclid3) 2 (volume.restrict D)
        ≤ eLpNorm (C • (u : Euclid3 → Euclid3)) 2 (volume.restrict D) :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable v) <| h.mono fun _ hx ↦ by
            simpa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC] using hx
      _ = ENNReal.ofReal C * eLpNorm (u : Euclid3 → Euclid3) 2 (volume.restrict D) := by
          simpa [Real.eNorm_eq_ofReal hC] using
            eLpNorm_const_smul C (u : Euclid3 → Euclid3) 2 (volume.restrict D)
  rw [Lp.norm_def, Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
    hle).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

private lemma memLp_windingApply {m : ℕ} (b : EddyCurrentBrake m) (ι : EuclideanSpace ℝ (Fin m)) :
    MemLp (fun ξ ↦ matActRect (b.winding ξ) ι) 2 (volume.restrict b.geom.electromagnet) := by
  have : IsFiniteMeasure (volume.restrict b.geom.electromagnet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact b.geom.isBounded_electromagnet.measure_lt_top⟩
  have hW : MemLp b.winding ∞ (volume.restrict b.geom.electromagnet) :=
    b.winding_memLp.mono_measure (Measure.restrict_mono b.geom.electromagnet_subset_domain le_rfl)
  have hcont : Continuous (fun M : Matrix (Fin 3) (Fin m) ℝ ↦ matActRect M ι) := by
    rw [show (fun M : Matrix (Fin 3) (Fin m) ℝ ↦ matActRect M ι) =
        fun M ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, M i j * ι j) from
      funext fun M ↦ by ext i; simp]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)
  let C : ℝ := (eLpNormEssSup b.winding (volume.restrict b.geom.electromagnet)).toReal
  exact MemLp.of_bound (hcont.comp_aestronglyMeasurable hW.aestronglyMeasurable) (C * ‖ι‖) <|
    (ae_norm_le_essSup hW).mono fun ξ hξ ↦
      (norm_matActRect_le (b.winding ξ) ι).trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg ι))

/-- Bounded linear winding current-injection map
$\chi : \mathbb{R}^m \toL L^2(\Omega_{\mathrm{em}}; \mathbb{R}^3)$. -/
def windingApplyL {m : ℕ} (b : EddyCurrentBrake m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] L2On b.geom.electromagnet := by
  have : IsFiniteMeasure (volume.restrict b.geom.electromagnet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact b.geom.isBounded_electromagnet.measure_lt_top⟩
  have hW : MemLp b.winding ∞ (volume.restrict b.geom.electromagnet) :=
    b.winding_memLp.mono_measure (Measure.restrict_mono b.geom.electromagnet_subset_domain le_rfl)
  let C : ℝ := (eLpNormEssSup b.winding (volume.restrict b.geom.electromagnet)).toReal
  let K : ℝ := C * Real.sqrt (volume b.geom.electromagnet).toReal
  refine LinearMap.mkContinuous
    { toFun := fun ι ↦ (memLp_windingApply b ι).toLp _
      map_add' := fun ι₁ ι₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_windingApply b (ι₁ + ι₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_windingApply b ι₁).toLp _) ((memLp_windingApply b ι₂).toLp _),
          (memLp_windingApply b ι₁).coeFn_toLp, (memLp_windingApply b ι₂).coeFn_toLp]
          with _ h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r ι ↦ Lp.ext <| by
        filter_upwards [(memLp_windingApply b (r • ι)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_windingApply b ι).toLp _),
          (memLp_windingApply b ι).coeFn_toLp] with _ h1 h2 h3
        simp only [RingHom.id_apply] at h2 ⊢; rw [h1, h2, Pi.smul_apply, h3]
        ext i; simp only [matActRect_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring } K fun ι ↦ ?_
  change ‖(memLp_windingApply b ι).toLp _‖ ≤ K * ‖ι‖
  have hK : 0 ≤ K * ‖ι‖ := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
    (norm_nonneg ι)
  rw [← sq_le_sq₀ (norm_nonneg _) hK, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hmono : ∫ ξ in b.geom.electromagnet,
        ⟪((memLp_windingApply b ι).toLp _ : Euclid3 → Euclid3) ξ,
          ((memLp_windingApply b ι).toLp _ : Euclid3 → Euclid3) ξ⟫_ℝ ≤
      ∫ _ in b.geom.electromagnet, (C * ‖ι‖) ^ 2 := by
    refine integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) ?_
    filter_upwards [(memLp_windingApply b ι).coeFn_toLp, ae_norm_le_essSup hW] with ξ hξ hbd
    rw [real_inner_self_eq_norm_sq, hξ]
    have hCnn : 0 ≤ C := ENNReal.toReal_nonneg
    have hnn1 := norm_nonneg (matActRect (b.winding ξ) ι)
    have hnn2 := mul_nonneg hCnn (norm_nonneg ι)
    exact sq_le_sq' (by linarith)
      ((norm_matActRect_le (b.winding ξ) ι).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg ι)))
  refine hmono.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  simp only [K, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; ring

/-- Almost-everywhere evaluation formula for `windingApplyL`. -/
theorem windingApplyL_apply_ae {m : ℕ} (b : EddyCurrentBrake m) (ι : EuclideanSpace ℝ (Fin m)) :
    (windingApplyL b ι : Euclid3 → Euclid3) =ᵐ[volume.restrict b.geom.electromagnet]
      fun ξ ↦ matActRect (b.winding ξ) ι := by
  simp only [windingApplyL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_windingApply b ι).coeFn_toLp

private lemma memLp_axisCross_mul {m : ℕ} (b : EddyCurrentBrake m) (u : L2On b.geom.disk) :
    MemLp (fun ξ ↦ vecCross (b.geom.axisCrossPosition ξ) (u ξ)) 2 (volume.restrict b.geom.disk) :=
  ((Lp.memLp u).norm.const_mul
    (eLpNormEssSup b.geom.axisCrossPosition (volume.restrict b.geom.disk)).toReal).mono'
    (continuous_vecCross.comp_aestronglyMeasurable
      (b.geom.continuous_axisCrossPosition.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u)))
    ((ae_norm_le_essSup b.geom.memLp_axisCrossPosition_disk).mono fun _ hξ ↦
      (norm_vecCross_le _ _).trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg _)))

private def axisCrossOnDiskL {m : ℕ} (b : EddyCurrentBrake m) :
    L2On b.geom.disk →L[ℝ] L2On b.geom.disk := by
  let C : ℝ := (eLpNormEssSup b.geom.axisCrossPosition (volume.restrict b.geom.disk)).toReal
  refine LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_axisCross_mul b u).toLp _
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_axisCross_mul b (u + v)).coeFn_toLp, Lp.coeFn_add u v,
          Lp.coeFn_add ((memLp_axisCross_mul b u).toLp _) ((memLp_axisCross_mul b v).toLp _),
          (memLp_axisCross_mul b u).coeFn_toLp, (memLp_axisCross_mul b v).coeFn_toLp]
          with _ h1 h2 h3 h4 h5
        rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, vecCross_add_right]
      map_smul' := fun r u ↦ Lp.ext <| by
        filter_upwards [(memLp_axisCross_mul b (r • u)).coeFn_toLp, Lp.coeFn_smul r u,
          Lp.coeFn_smul r ((memLp_axisCross_mul b u).toLp _), (memLp_axisCross_mul b u).coeFn_toLp]
          with _ h1 h2 h3 h4
        simp only [RingHom.id_apply] at h3 ⊢
        rw [h1, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, vecCross_smul_right] } C fun u ↦ ?_
  change ‖(memLp_axisCross_mul b u).toLp _‖ ≤ C * ‖u‖
  refine lp_norm_le_mul_of_ae_le ENNReal.toReal_nonneg ?_
  filter_upwards [(memLp_axisCross_mul b u).coeFn_toLp,
    ae_norm_le_essSup b.geom.memLp_axisCrossPosition_disk] with _ hξ hbd
  rw [hξ]; exact (norm_vecCross_le _ _).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))

private def axisCrossCrossL {m : ℕ} (b : EddyCurrentBrake m) :
    MagneticEnergySpace b →L[ℝ] L2On b.geom.disk :=
  (axisCrossOnDiskL b).comp
    ((lpRestrictL b.geom.disk_subset_domain).comp (MagneticEnergySpace.toL2DomL b))

private lemma axisCrossCrossL_apply_ae {m : ℕ} (b : EddyCurrentBrake m)
    (B : MagneticEnergySpace b) :
    ∀ᵐ ξ ∂volume.restrict b.geom.disk,
      axisCrossCrossL b B ξ = vecCross (b.geom.axisCrossPosition ξ) (B.val ξ) := by
  filter_upwards [(memLp_axisCross_mul b (lpRestrictL b.geom.disk_subset_domain B.val)).coeFn_toLp,
    lpRestrictL_apply_ae b.geom.disk_subset_domain B.val] with _ h1 h2
  simp only [axisCrossCrossL, ContinuousLinearMap.comp_apply, MagneticEnergySpace.toL2DomL_apply,
    axisCrossOnDiskL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2]

/-- Continuous bilinear motional velocity cross-product operator
$(L, B) \mapsto \bm v_L \times B|_{\Omega_{\mathrm d}}$. -/
def diskVelocityCrossL {m : ℕ} (b : EddyCurrentBrake m) :
    ℝ →L[ℝ] MagneticEnergySpace b →L[ℝ] L2On b.geom.disk :=
  ((b.inertia⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight (axisCrossCrossL b)

/-- Almost-everywhere evaluation formula for `diskVelocityCrossL`. -/
theorem diskVelocityCrossL_apply_ae {m : ℕ} (b : EddyCurrentBrake m) (L : ℝ)
    (B : MagneticEnergySpace b) :
    ∀ᵐ ξ ∂volume.restrict b.geom.disk,
      diskVelocityCrossL b L B ξ = vecCross (b.diskVelocity L ξ) (B.val ξ) := by
  rw [show diskVelocityCrossL b L B = (b.inertia⁻¹ * L) • axisCrossCrossL b B by
    simp [diskVelocityCrossL]]
  filter_upwards [Lp.coeFn_smul (b.inertia⁻¹ * L) (axisCrossCrossL b B),
    axisCrossCrossL_apply_ae b B] with _ h1 h2
  rw [h1, Pi.smul_apply, h2, b.diskVelocity_apply, vecCross_smul_left,
    BrakeGeometry.axisCrossPosition_apply]

/-- Uniform bilinear norm bound
$\| \bm v_L \times B|_{\Omega_{\mathrm d}} \|_{L^2(\Omega_{\mathrm d})} \le c_v |L| \|B\|_{X_B}$.
-/
theorem exists_diskVelocityCrossL_bound {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c_v > 0, ∀ L B, ‖diskVelocityCrossL b L B‖ ≤ c_v * |L| * ‖B‖ := by
  refine ⟨b.inertia⁻¹ * (‖axisCrossCrossL b‖ + 1),
    mul_pos (inv_pos.mpr b.inertia_pos) (by positivity), fun L B ↦ ?_⟩
  rw [show diskVelocityCrossL b L B = (b.inertia⁻¹ * L) • axisCrossCrossL b B by
    simp [diskVelocityCrossL], norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr b.inertia_pos)]
  have hfac : 0 ≤ b.inertia⁻¹ * |L| := mul_nonneg (inv_pos.mpr b.inertia_pos).le (abs_nonneg L)
  calc b.inertia⁻¹ * |L| * ‖axisCrossCrossL b B‖
      ≤ b.inertia⁻¹ * |L| * (‖axisCrossCrossL b‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left ((axisCrossCrossL b).le_opNorm B) hfac
    _ ≤ b.inertia⁻¹ * |L| * ((‖axisCrossCrossL b‖ + 1) * ‖B‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg B)) hfac
    _ = b.inertia⁻¹ * (‖axisCrossCrossL b‖ + 1) * |L| * ‖B‖ := by ring

/-- Continuous bilinear Lorentz torque functional
$\mathcal T(B, J) = \langle \bm e_x, \int_{\Omega_{\mathrm d}} \bm r \times (J \times B)\,d\xi
\rangle$. -/
def torqueMap {m : ℕ} (b : EddyCurrentBrake m) :
    MagneticEnergySpace b →L[ℝ] L2On b.geom.disk →L[ℝ] ℝ :=
  -((innerSL ℝ).comp (axisCrossCrossL b))

/-- Integral formula for the Lorentz torque functional `torqueMap`. -/
theorem torqueMap_apply {m : ℕ} (b : EddyCurrentBrake m) (B : MagneticEnergySpace b)
    (J : L2On b.geom.disk) :
    torqueMap b B J =
      ⟪unitAxisX, ∫ ξ in b.geom.disk,
        vecCross (b.geom.diskPosition ξ) (vecCross (J ξ) (B.val ξ))⟫_ℝ := by
  obtain ⟨R, hR⟩ := b.geom.isBounded_disk.subset_closedBall b.geom.axisPoint
  have hB_memLp : MemLp (B.val : Euclid3 → Euclid3) 2 (volume.restrict b.geom.disk) :=
    (Lp.memLp B.val).mono_measure (Measure.restrict_mono b.geom.disk_subset_domain le_rfl)
  have hpos_cont : Continuous b.geom.diskPosition := by
    rw [show b.geom.diskPosition = fun ξ ↦ ξ - b.geom.axisPoint from funext b.geom.diskPosition_def]
    exact continuous_id.sub continuous_const
  have hf_int : Integrable (fun ξ ↦ vecCross (b.geom.diskPosition ξ) (vecCross (J ξ) (B.val ξ)))
      (volume.restrict b.geom.disk) := by
    refine (((Lp.memLp J).norm.integrable_mul hB_memLp.norm).const_mul (max R 0)).mono'
      (continuous_vecCross.comp_aestronglyMeasurable (hpos_cont.aestronglyMeasurable.prodMk
        (continuous_vecCross.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable J).prodMk hB_memLp.aestronglyMeasurable)))) ?_
    filter_upwards [ae_restrict_mem b.geom.measurableSet_disk] with ξ hξ
    have hdist : ‖b.geom.diskPosition ξ‖ ≤ max R 0 :=
      (by simpa [BrakeGeometry.diskPosition_def, dist_eq_norm] using hR hξ :
        ‖b.geom.diskPosition ξ‖ ≤ R).trans (le_max_left _ _)
    exact (norm_vecCross_le _ _).trans
      (mul_le_mul hdist (norm_vecCross_le _ _) (norm_nonneg _) (le_max_right _ _))
  have hcomm := (innerSL ℝ unitAxisX).integral_comp_comm hf_int
  change ∫ ξ in b.geom.disk, ⟪unitAxisX,
      vecCross (b.geom.diskPosition ξ) (vecCross (J ξ) (B.val ξ))⟫_ℝ =
    ⟪unitAxisX, ∫ ξ in b.geom.disk,
      vecCross (b.geom.diskPosition ξ) (vecCross (J ξ) (B.val ξ))⟫_ℝ at hcomm
  rw [← hcomm]; change -⟪axisCrossCrossL b B, J⟫_ℝ = _; rw [L2.inner_def, ← integral_neg]
  exact integral_congr_ae <| (axisCrossCrossL_apply_ae b B).mono fun _ hξ ↦ by
    dsimp only; rw [hξ, BrakeGeometry.axisCrossPosition_apply, vecCross_triple_inner]

/-- Uniform bilinear bound $|\mathcal T(B, J)| \le c_T \|B\|_{X_B} \|J\|_{L^2(\Omega_{\mathrm d})}$.
-/
theorem exists_torqueMap_bound {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ c_T > 0, ∀ B J, |torqueMap b B J| ≤ c_T * ‖B‖ * ‖J‖ := by
  refine ⟨‖torqueMap b‖ + 1, by positivity, fun B J ↦ ?_⟩
  have h1 : |torqueMap b B J| ≤ ‖torqueMap b B‖ * ‖J‖ := (torqueMap b B).le_opNorm J
  have h2 : ‖torqueMap b B‖ ≤ ‖torqueMap b‖ * ‖B‖ := (torqueMap b).le_opNorm B
  nlinarith [norm_nonneg B, norm_nonneg J]

/-- Port-Hamiltonian torque operator $\mathcal T_B : L^2(\Omega_{\mathrm d}; \mathbb{R}^3) \toL
\mathbb{R}$ for a given magnetic flux density $B \in X_B$ (Section 2.4). -/
def torqueOp {m : ℕ} (b : EddyCurrentBrake m) (B : MagneticEnergySpace b) :
    L2On b.geom.disk →L[ℝ] ℝ := torqueMap b B

/-- Adjoint torque operator
$\mathcal T_B^* : \mathbb{R} \toL L^2(\Omega_{\mathrm d}; \mathbb{R}^3)$,
$\mathcal T_B^* \omega = -\omega (\bm e_x \times \bm r) \times B|_{\Omega_{\mathrm d}}$
(Section 2.4). -/
def torqueOpAdjoint {m : ℕ} (b : EddyCurrentBrake m) (B : MagneticEnergySpace b) :
    ℝ →L[ℝ] L2On b.geom.disk :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (-axisCrossCrossL b B)

/-- Almost-everywhere evaluation formula for `torqueOpAdjoint`. -/
theorem torqueOpAdjoint_apply_ae {m : ℕ} (b : EddyCurrentBrake m) (B : MagneticEnergySpace b)
    (ω : ℝ) :
    ∀ᵐ ξ ∂volume.restrict b.geom.disk,
      torqueOpAdjoint b B ω ξ = -(ω • vecCross (b.geom.axisCrossPosition ξ) (B.val ξ)) := by
  rw [show torqueOpAdjoint b B ω = -(ω • axisCrossCrossL b B) by simp [torqueOpAdjoint, smul_neg]]
  filter_upwards [Lp.coeFn_neg (ω • axisCrossCrossL b B), Lp.coeFn_smul ω (axisCrossCrossL b B),
    axisCrossCrossL_apply_ae b B] with _ h1 h2 h3
  rw [h1, Pi.neg_apply, h2, Pi.smul_apply, h3]

/-- Adjointness relation $\langle \mathcal T_B^* \omega, J \rangle_{L^2(\Omega_{\mathrm d})} =
\omega \, \mathcal T_B J$ (Section 2.4). -/
theorem torqueOpAdjoint_inner {m : ℕ} (b : EddyCurrentBrake m) (B : MagneticEnergySpace b)
    (ω : ℝ) (J : L2On b.geom.disk) :
    ⟪torqueOpAdjoint b B ω, J⟫_ℝ = ω * torqueOp b B J := by
  change ⟪ω • (-axisCrossCrossL b B), J⟫_ℝ = ω * (-⟪axisCrossCrossL b B, J⟫_ℝ)
  rw [real_inner_smul_left, inner_neg_left]

/-- Evaluation of $\mathcal T_B^*$ at the angular velocity $\omega = I_{\mathrm d}^{-1} L$:
$\mathcal T_B^*(I_{\mathrm d}^{-1} L) = -\bm v_L \times B|_{\Omega_{\mathrm d}}$ (Section 2.4). -/
theorem torqueOpAdjoint_angularVelocity {m : ℕ} (b : EddyCurrentBrake m)
    (B : MagneticEnergySpace b) (L : ℝ) :
    torqueOpAdjoint b B (b.inertia⁻¹ * L) = -diskVelocityCrossL b L B := by
  simp [torqueOpAdjoint, diskVelocityCrossL, smul_neg]

/-- Exact cancellation of mechanical Lorentz torque power and electromagnetic motional power:
$I_{\mathrm d}^{-1} L \, \mathcal T(B, J) + \langle \bm v_L \times B|_{\Omega_{\mathrm d}}, J
\rangle_{L^2(\Omega_{\mathrm d})} = 0$ (Section 2.4). -/
theorem lorentz_power_cancellation {m : ℕ} (b : EddyCurrentBrake m) (B : MagneticEnergySpace b)
    (L : ℝ) (J : L2On b.geom.disk) :
    b.inertia⁻¹ * L * torqueMap b B J + ⟪diskVelocityCrossL b L B, J⟫_ℝ = 0 := by
  have h1 := torqueOpAdjoint_inner b B (b.inertia⁻¹ * L) J
  rw [torqueOpAdjoint_angularVelocity b B L, inner_neg_left] at h1
  change b.inertia⁻¹ * L * torqueOp b B J + ⟪diskVelocityCrossL b L B, J⟫_ℝ = 0; linarith
end CouplingOperators

/-! ### 2. Weak Solution Concept (`def:weak_solution`) -/
section WeakSolutionDefs
/-- **Definition `def:weak_solution`** (`paper_weak.tex`, lines 819–890):
a weak solution $(\mathfrak B, L, E, J_{\mathrm d})$ of the coupled eddy current brake on $[0, T]$
with initial data $(B_0, L_0) \in X_B \times \mathbb{R}$. -/
structure WeakSolution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {T : ℝ} (hT : 0 < T) (B₀ : MagneticEnergySpace b) (L₀ : ℝ) where
  /-- Magnetic evolution trajectory $\mathfrak B \in L^2(0, T; V_B) \cap H^1(0, T; V_B')$. -/
  mag : TauCeti.EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T
  /-- Continuous disk angular momentum trajectory $L \in C([0, T]; \mathbb{R})$. -/
  angMom : C(Set.Icc 0 T, ℝ)
  /-- Weak time derivative $\dot L \in L^1(0, T)$ of the angular momentum. -/
  angMomDeriv : ℝ → ℝ
  angMomDeriv_integrable : IntegrableOn angMomDeriv (Set.Ioo 0 T) volume
  angMom_eq_integral : ∀ t : Set.Icc 0 T, angMom t = L₀ + ∫ τ in (0 : ℝ)..(t : ℝ), angMomDeriv τ
  /-- Electric field $E \in L^2(0, T; L^2(\Omega_{\mathrm c}; \mathbb{R}^3))$. -/
  elec : Lp (L2On b.geom.conducting) 2 (volume.restrict (Set.Ioo 0 T))
  /-- Disk current density $J_{\mathrm d} \in L^2(0, T; L^2(\Omega_{\mathrm d}; \mathbb{R}^3))$. -/
  diskCurr : Lp (L2On b.geom.disk) 2 (volume.restrict (Set.Ioo 0 T))
  mag_init : TauCeti.EvolutionSpace.toContinuousMap hT mag ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀
  faraday_law :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ C : FiniteDissipationSpace b,
      TauCeti.EvolutionSpace.timeDeriv mag t C +
        ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp (elec t),
          FiniteDissipationSpace.currentL b C⟫_ℝ +
        ⟪FiniteDissipationSpace.bdryFieldL b (TauCeti.EvolutionSpace.value mag t),
          FiniteDissipationSpace.bdryFieldL b C⟫_ℝ = 0
  em_constraint :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.memLp
        (lpRestrictL b.geom.electromagnet_subset_conducting
          (FiniteDissipationSpace.currentL b (TauCeti.EvolutionSpace.value mag t))) =
      lpMulMatrixL b.emConductivity_posDef.memLp
        (lpRestrictL b.geom.electromagnet_subset_conducting (elec t)) +
        windingApplyL b (inp.coilCurrent t)
  disk_current_eq :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      diskCurr t =
        lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp
          (lpRestrictL b.geom.disk_subset_conducting
            (FiniteDissipationSpace.currentL b (TauCeti.EvolutionSpace.value mag t)))
  disk_constraint :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      diskCurr t =
        lpMulMatrixL b.diskConductivity_posDef.memLp
          (lpRestrictL b.geom.disk_subset_conducting (elec t) +
            diskVelocityCrossL b (angMom (Set.projIcc 0 T hT.le t))
              (FiniteDissipationSpace.fieldL b (TauCeti.EvolutionSpace.value mag t)))
  angMom_balance :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      angMomDeriv t =
        torqueMap b (FiniteDissipationSpace.fieldL b (TauCeti.EvolutionSpace.value mag t))
          (diskCurr t) + inp.externalTorque t

namespace WeakSolution
/-- Canonical continuous magnetic trajectory $B \in C([0, T]; X_B)$. -/
def magCont {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m} {T : ℝ} {hT : 0 < T}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ} (sol : WeakSolution b inp hT B₀ L₀) :
    C(Set.Icc 0 T, MagneticEnergySpace b) :=
  TauCeti.EvolutionSpace.toContinuousMap hT sol.mag

/-- Definitional unfolding lemma for `WeakSolution.magCont`. -/
lemma magCont_def {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m} {T : ℝ} {hT : 0 < T}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ} (sol : WeakSolution b inp hT B₀ L₀) :
    sol.magCont = TauCeti.EvolutionSpace.toContinuousMap hT sol.mag := by rfl

/-- Angular momentum initial condition $L(0) = L_0$. -/
theorem angMom_init {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m} {T : ℝ} {hT : 0 < T}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ} (sol : WeakSolution b inp hT B₀ L₀) :
    sol.angMom ⟨0, left_mem_Icc.mpr hT.le⟩ = L₀ := by
  simpa using sol.angMom_eq_integral ⟨0, left_mem_Icc.mpr hT.le⟩

/-- Separability equivalence: testing Faraday's law for a.e. $t$ and all $C \in V_B$ is equivalent
to testing for each $C \in V_B$ and a.e. $t \in (0, T)$. -/
theorem faraday_ae_forall_iff_forall_ae {m : ℕ} (b : EddyCurrentBrake m) {T : ℝ}
    (mag : TauCeti.EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T)
    (elec : Lp (L2On b.geom.conducting) 2 (volume.restrict (Set.Ioo 0 T))) :
    (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ C : FiniteDissipationSpace b,
      TauCeti.EvolutionSpace.timeDeriv mag t C +
        ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp (elec t),
          FiniteDissipationSpace.currentL b C⟫_ℝ +
        ⟪FiniteDissipationSpace.bdryFieldL b (TauCeti.EvolutionSpace.value mag t),
          FiniteDissipationSpace.bdryFieldL b C⟫_ℝ = 0) ↔
    (∀ C : FiniteDissipationSpace b, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      TauCeti.EvolutionSpace.timeDeriv mag t C +
        ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp (elec t),
          FiniteDissipationSpace.currentL b C⟫_ℝ +
        ⟪FiniteDissipationSpace.bdryFieldL b (TauCeti.EvolutionSpace.value mag t),
          FiniteDissipationSpace.bdryFieldL b C⟫_ℝ = 0) := by
  refine ⟨fun h C ↦ h.mono fun t ht ↦ ht C, fun h ↦ ?_⟩
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (FiniteDissipationSpace b)
  filter_upwards [(ae_ball_iff hD_count).mpr fun C _ ↦ h C] with t ht C
  let f : FiniteDissipationSpace b → ℝ := fun C' ↦
    TauCeti.EvolutionSpace.timeDeriv mag t C' +
      ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp (elec t),
        FiniteDissipationSpace.currentL b C'⟫_ℝ +
      ⟪FiniteDissipationSpace.bdryFieldL b (TauCeti.EvolutionSpace.value mag t),
        FiniteDissipationSpace.bdryFieldL b C'⟫_ℝ
  have hf_cont : Continuous f :=
    ((TauCeti.EvolutionSpace.timeDeriv mag t).continuous.add
      ((innerSL ℝ (lpMulMatrixL b.conductivitySqrt_posDef.memLp (elec t))).continuous.comp
        (FiniteDissipationSpace.currentL b).continuous)).add
      ((innerSL ℝ (FiniteDissipationSpace.bdryFieldL b
        (TauCeti.EvolutionSpace.value mag t))).continuous.comp
        (FiniteDissipationSpace.bdryFieldL b).continuous)
  have hcl : closure D ⊆ f ⁻¹' {0} :=
    closure_minimal (fun C' hC' ↦ ht C' hC') (isClosed_singleton.preimage hf_cont)
  rw [hD_dense.closure_eq] at hcl; exact hcl (Set.mem_univ C)
end WeakSolution

/-- Global weak solution on $\mathbb{R}_{\ge 0}$ (`def:weak_solution`, lines 891–895): a coherent
family of finite-horizon weak solutions on $[0, T]$ for every $T > 0$. -/
structure GlobalWeakSolution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ) where
  /-- Restriction of the global weak solution to any finite time horizon $[0, T]$ ($T > 0$). -/
  restrict : ∀ (T : ℝ) (hT : 0 < T), WeakSolution b inp hT B₀ L₀
  magCont_agree : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hle : T₁ ≤ T₂) (t : Set.Icc 0 T₁),
    (restrict T₂ hT₂).magCont ⟨t.1, t.2.1, t.2.2.trans hle⟩ = (restrict T₁ hT₁).magCont t
  angMom_agree : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hle : T₁ ≤ T₂) (t : Set.Icc 0 T₁),
    (restrict T₂ hT₂).angMom ⟨t.1, t.2.1, t.2.2.trans hle⟩ = (restrict T₁ hT₁).angMom t
  angMomDeriv_agree : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂), T₁ ≤ T₂ →
    (restrict T₂ hT₂).angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
      (restrict T₁ hT₁).angMomDeriv
  elec_agree : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂), T₁ ≤ T₂ →
    ((restrict T₂ hT₂).elec : ℝ → L2On b.geom.conducting) =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
      (restrict T₁ hT₁).elec
  diskCurr_agree : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂), T₁ ≤ T₂ →
    ((restrict T₂ hT₂).diskCurr : ℝ → L2On b.geom.disk) =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
      (restrict T₁ hT₁).diskCurr

/-- Coherence of the finite-dissipation representative $\mathfrak B$ across nested horizons. -/
theorem GlobalWeakSolution.mag_value_agree {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ} (g : GlobalWeakSolution b inp B₀ L₀)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hle : T₁ ≤ T₂) :
    (TauCeti.EvolutionSpace.value (g.restrict T₂ hT₂).mag : ℝ → FiniteDissipationSpace b)
      =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
      TauCeti.EvolutionSpace.value (g.restrict T₁ hT₁).mag := by
  let f₁ := TauCeti.EvolutionSpace.toContinuousMap hT₁ (g.restrict T₁ hT₁).mag
  let f₂ := TauCeti.EvolutionSpace.toContinuousMap hT₂ (g.restrict T₂ hT₂).mag
  have h1 : (fun t ↦ FiniteDissipationSpace.fieldL b
      (TauCeti.EvolutionSpace.value (g.restrict T₁ hT₁).mag t)) =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
      fun t ↦ f₁ (Set.projIcc 0 T₁ hT₁.le t) :=
    TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT₁ (g.restrict T₁ hT₁).mag
  have h2 : (fun t ↦ FiniteDissipationSpace.fieldL b
      (TauCeti.EvolutionSpace.value (g.restrict T₂ hT₂).mag t)) =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
      fun t ↦ f₂ (Set.projIcc 0 T₂ hT₂.le t) :=
    ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hle) le_rfl)
      (TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT₂ (g.restrict T₂ hT₂).mag)
  filter_upwards [h2, h1, ae_restrict_mem measurableSet_Ioo] with t ht2 ht1 htIoo
  apply FiniteDissipationSpace.fieldL_injective b
  have htIcc1 : t ∈ Set.Icc 0 T₁ := ⟨htIoo.1.le, htIoo.2.le⟩
  have htIcc2 : t ∈ Set.Icc 0 T₂ := ⟨htIoo.1.le, htIoo.2.le.trans hle⟩
  rw [ht2, ht1, Set.projIcc_of_mem hT₁.le htIcc1, Set.projIcc_of_mem hT₂.le htIcc2]
  exact g.magCont_agree hT₁ hT₂ hle ⟨t, htIcc1⟩
end WeakSolutionDefs

/-! ### 3. Energy Balance for Weak Solutions (`prop:energy_balance_weak_solution`) -/
section EnergyBalance
/-- Total electromagnetic and mechanical energy
$\mathcal E(B, L) := \frac{1}{2}\|B\|_{X_B}^2 + \frac{1}{2 I_{\mathrm d}} L^2$. -/
def totalEnergy {m : ℕ} (b : EddyCurrentBrake m) (B : MagneticEnergySpace b) (L : ℝ) : ℝ :=
  (1 / 2) * ‖B‖ ^ 2 + (1 / (2 * b.inertia)) * L ^ 2

lemma totalEnergy_def {m : ℕ} (b : EddyCurrentBrake m) (B : MagneticEnergySpace b) (L : ℝ) :
    totalEnergy b B L = (1 / 2) * ‖B‖ ^ 2 + (1 / (2 * b.inertia)) * L ^ 2 := by rfl

private lemma lpRestrictL_conductivitySqrt_disk {m : ℕ} (b : EddyCurrentBrake m)
    (u : L2On b.geom.conducting) :
    lpRestrictL b.geom.disk_subset_conducting (lpMulMatrixL b.conductivitySqrt_posDef.memLp u) =
      lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp
        (lpRestrictL b.geom.disk_subset_conducting u) := Lp.ext <| by
  filter_upwards [lpRestrictL_apply_ae b.geom.disk_subset_conducting _,
    ae_mono (Measure.restrict_mono b.geom.disk_subset_conducting le_rfl)
      (lpMulMatrixL_apply_ae b.conductivitySqrt_posDef.memLp u),
    lpMulMatrixL_apply_ae b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp _,
    lpRestrictL_apply_ae b.geom.disk_subset_conducting u,
    ae_restrict_mem b.geom.measurableSet_disk] with _ h1 h2 h3 h4 hmem
  rw [h1, h2, h3, h4, b.conductivitySqrt_apply_of_mem_disk hmem]

private lemma lpRestrictL_conductivitySqrt_electromagnet {m : ℕ} (b : EddyCurrentBrake m)
    (u : L2On b.geom.conducting) :
    lpRestrictL b.geom.electromagnet_subset_conducting
        (lpMulMatrixL b.conductivitySqrt_posDef.memLp u) =
      lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.memLp
        (lpRestrictL b.geom.electromagnet_subset_conducting u) := Lp.ext <| by
  filter_upwards [lpRestrictL_apply_ae b.geom.electromagnet_subset_conducting _,
    ae_mono (Measure.restrict_mono b.geom.electromagnet_subset_conducting le_rfl)
      (lpMulMatrixL_apply_ae b.conductivitySqrt_posDef.memLp u),
    lpMulMatrixL_apply_ae b.emConductivity_posDef.uniformPosDefField_sqrt.memLp _,
    lpRestrictL_apply_ae b.geom.electromagnet_subset_conducting u,
    ae_restrict_mem b.geom.measurableSet_electromagnet] with _ h1 h2 h3 h4 hmem
  rw [h1, h2, h3, h4, b.conductivitySqrt_apply_of_mem_electromagnet hmem]

private lemma lpMulMatrixL_invSqrt_mul_sqrt {D : Set Euclid3}
    {M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hM : UniformPosDefField D M) (u : L2On D) :
    lpMulMatrixL hM.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
      (lpMulMatrixL hM.uniformPosDefField_sqrt.memLp u) = u := by
  rw [← lpMulMatrixEquiv_apply hM.uniformPosDefField_sqrt,
    ← lpMulMatrixEquiv_symm_apply hM.uniformPosDefField_sqrt]
  exact (lpMulMatrixEquiv hM.uniformPosDefField_sqrt).symm_apply_apply u

private lemma lpMulMatrixL_invSqrt_mul_self {D : Set Euclid3}
    {M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hM : UniformPosDefField D M) (u : L2On D) :
    lpMulMatrixL hM.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
      (lpMulMatrixL hM.memLp u) = lpMulMatrixL hM.uniformPosDefField_sqrt.memLp u := Lp.ext <| by
  filter_upwards [lpMulMatrixL_apply_ae hM.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp _,
    lpMulMatrixL_apply_ae hM.memLp u, lpMulMatrixL_apply_ae hM.uniformPosDefField_sqrt.memLp u,
    hM.matrixPosDef_ae, hM.sqrt_mul_sqrt_ae] with ξ h1 h2 h3 hpd hsq
  set S : Matrix (Fin 3) (Fin 3) ℝ := symmPosDefSqrt (M ξ)
  have hS_inv : S⁻¹ * M ξ = S := by
    rw [← hsq, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (symmPosDefSqrt_posDef hpd).isUnit),
      Matrix.one_mul]
  rw [h1, h2, h3, ← matAct_mul, hS_inv]

private lemma intervalIntegral_sq_eq_two_mul {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    (∫ τ in (0 : ℝ)..t, f τ) ^ 2 =
      2 * ∫ τ in (0 : ℝ)..t, (∫ s in (0 : ℝ)..τ, f s) * f τ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f p.2) (μ.prod μ) := hf.mul_prod hf
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hsq : (∫ τ in (0 : ℝ)..t, f τ) ^ 2 = ∫ p : ℝ × ℝ, f p.1 * f p.2 ∂(μ.prod μ) := by
    rw [sq, intervalIntegral.integral_of_le ht, integral_prod_mul]
  have h1 : ∫ p in S, f p.1 * f p.2 ∂(μ.prod μ) =
      ∫ τ in (0 : ℝ)..t, (∫ s in (0 : ℝ)..τ, f s) * f τ := by
    rw [← integral_indicator hS, integral_prod _ (hprod.indicator hS),
      intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hset : Set.Ioc 0 t ∩ Set.Iic τ = Set.Ioc 0 τ := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h0, _⟩, h⟩ ↦ ⟨h0, h⟩, fun ⟨h0, h⟩ ↦ ⟨⟨h0, h.trans hτ.2⟩, h⟩⟩
    have hinner : ∫ s, S.indicator (fun p : ℝ × ℝ ↦ f p.1 * f p.2) (τ, s) ∂μ =
        ∫ s in Set.Iic τ, f τ * f s ∂μ := by
      rw [← integral_indicator measurableSet_Iic]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by by_cases hs : s ≤ τ <;> simp [S, hs])
    rw [hinner, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, hset,
      integral_const_mul, intervalIntegral.integral_of_le hτ.1.le, mul_comm]
  have h2 : ∫ p in Sᶜ, f p.1 * f p.2 ∂(μ.prod μ) =
      ∫ τ in (0 : ℝ)..t, (∫ s in (0 : ℝ)..τ, f s) * f τ := by
    rw [← integral_indicator hS.compl, integral_prod_symm _ (hprod.indicator hS.compl),
      intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hset : Set.Ioc 0 t ∩ Set.Iio s = Set.Ioo 0 s := by
      ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨⟨h0, _⟩, h⟩ ↦ ⟨h0, h⟩, fun ⟨h0, h⟩ ↦ ⟨⟨h0, h.le.trans hs.2⟩, h⟩⟩
    have hinner : ∫ τ, Sᶜ.indicator (fun p : ℝ × ℝ ↦ f p.1 * f p.2) (τ, s) ∂μ =
        ∫ τ in Set.Iio s, f τ * f s ∂μ := by
      rw [← integral_indicator measurableSet_Iio]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
        by_cases hτ : τ < s <;> simp [S, hτ, not_le])
    rw [hinner, Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, hset,
      integral_mul_const, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hs.1.le]
  rw [hsq, ← integral_add_compl hS hprod, h1, h2]; ring

private lemma angMom_sq_sub_sq {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {T : ℝ} {hT : 0 < T} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : WeakSolution b inp hT B₀ L₀) (t : Set.Icc 0 T) :
    sol.angMom t ^ 2 - L₀ ^ 2 =
      2 * ∫ τ in (0 : ℝ)..(t : ℝ), sol.angMom (Set.projIcc 0 T hT.le τ) * sol.angMomDeriv τ := by
  have hint_t : IntegrableOn sol.angMomDeriv (Set.Ioc 0 t.1) volume :=
    (sol.angMomDeriv_integrable.mono_set (Set.Ioo_subset_Ioo_right t.2.2)).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have hI_int : IntervalIntegrable (fun τ ↦ (∫ s in (0 : ℝ)..τ, sol.angMomDeriv s) *
      sol.angMomDeriv τ) volume 0 t.1 := by
    let g : ℝ → ℝ := fun τ ↦ sol.angMom (Set.projIcc 0 T hT.le τ) - L₀
    have hg_cont : Continuous g :=
      (sol.angMom.continuous.comp continuous_projIcc).sub continuous_const
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).mpr <|
      (hint_t.bdd_mul hg_cont.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦
          hM τ ⟨hτ.1.le, hτ.2.trans t.2.2⟩)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτIcc : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
    dsimp only [g]
    rw [Set.projIcc_of_mem hT.le hτIcc, sol.angMom_eq_integral ⟨τ, hτIcc⟩, add_sub_cancel_left]
  have hL0_int : IntervalIntegrable (fun τ ↦ L₀ * sol.angMomDeriv τ) volume 0 t.1 :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).mpr hint_t).const_mul L₀
  have hcongr : ∫ τ in (0 : ℝ)..(t : ℝ),
        sol.angMom (Set.projIcc 0 T hT.le τ) * sol.angMomDeriv τ =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (L₀ * sol.angMomDeriv τ + (∫ s in (0 : ℝ)..τ, sol.angMomDeriv s) * sol.angMomDeriv τ) := by
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hτIcc : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
    rw [Set.projIcc_of_mem hT.le hτIcc, sol.angMom_eq_integral ⟨τ, hτIcc⟩, add_mul]
  rw [hcongr, intervalIntegral.integral_add hL0_int hI_int, intervalIntegral.integral_const_mul,
    sol.angMom_eq_integral t]
  linarith [intervalIntegral_sq_eq_two_mul t.2.1 hint_t]

private lemma integrable_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure ℝ} {f g : ℝ → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun τ ↦ ⟪f τ, g τ⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun τ ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f τ) (g τ))

private lemma pointwise_mag_dissipation {m : ℕ} (b : EddyCurrentBrake m)
    (td : ℝ) (q E : L2On b.geom.conducting) (h : b.WeightedTangentialL2)
    (wEmRaw : L2On b.geom.electromagnet) (vD Jd : L2On b.geom.disk)
    (hfar : td + ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp E, q⟫_ℝ + ⟪h, h⟫_ℝ = 0)
    (hem : lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.memLp
        (lpRestrictL b.geom.electromagnet_subset_conducting q) =
      lpMulMatrixL b.emConductivity_posDef.memLp
        (lpRestrictL b.geom.electromagnet_subset_conducting E) + wEmRaw)
    (hjd : Jd = lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp
        (lpRestrictL b.geom.disk_subset_conducting q))
    (hdisk : Jd = lpMulMatrixL b.diskConductivity_posDef.memLp
        (lpRestrictL b.geom.disk_subset_conducting E + vD)) :
    td + (‖q‖ ^ 2 + ‖h‖ ^ 2) =
      ⟪lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
          wEmRaw,
        lpRestrictL b.geom.electromagnet_subset_conducting q⟫_ℝ +
      ⟪vD, Jd⟫_ℝ := by
  let qEm := lpRestrictL b.geom.electromagnet_subset_conducting q
  let qD := lpRestrictL b.geom.disk_subset_conducting q
  let eEm := lpRestrictL b.geom.electromagnet_subset_conducting E
  let eD := lpRestrictL b.geom.disk_subset_conducting E
  let wEm :=
    lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp wEmRaw
  have hhh : ⟪h, h⟫_ℝ = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
  have hcond_split :
      ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp E, q⟫_ℝ =
        ⟪lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp eD, qD⟫_ℝ +
        ⟪lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.memLp eEm, qEm⟫_ℝ := by
    rw [inner_conducting_eq_add b.geom, lpRestrictL_conductivitySqrt_disk,
      lpRestrictL_conductivitySqrt_electromagnet]
  have hem' := congrArg
    (lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp) hem
  rw [lpMulMatrixL_invSqrt_mul_sqrt b.emConductivity_posDef, map_add,
    lpMulMatrixL_invSqrt_mul_self b.emConductivity_posDef] at hem'
  have hem_inner :
      ⟪lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.memLp eEm, qEm⟫_ℝ =
        ‖qEm‖ ^ 2 - ⟪wEm, qEm⟫_ℝ := by
    rw [eq_sub_of_add_eq hem'.symm, inner_sub_left, real_inner_self_eq_norm_sq]
  have hdisk' := congrArg
    (lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp)
    (hjd.symm.trans hdisk)
  rw [lpMulMatrixL_invSqrt_mul_sqrt b.diskConductivity_posDef,
    lpMulMatrixL_invSqrt_mul_self b.diskConductivity_posDef, map_add] at hdisk'
  have hdisk_inner :
      ⟪lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp eD, qD⟫_ℝ =
        ‖qD‖ ^ 2 - ⟪vD, Jd⟫_ℝ := by
    rw [eq_sub_of_add_eq hdisk'.symm, inner_sub_left, real_inner_self_eq_norm_sq]
    congr 1
    rw [lpMulMatrixL_symm_inner b.diskConductivity_posDef.uniformPosDefField_sqrt.memLp
      b.diskConductivity_posDef.sqrt_isSymm_ae, ← hjd]
  have hq_norm : ‖q‖ ^ 2 = ‖qD‖ ^ 2 + ‖qEm‖ ^ 2 := norm_sq_conducting_eq_add b.geom q
  linarith

/-- **Proposition `prop:energy_balance_weak_solution`** (`paper_weak.tex`, lines 897–1062):
every weak solution satisfies the exact electromagnetic--mechanical energy balance on $[0, t]$ for
all $t \in [0, T]$. -/
theorem energy_balance_weak_solution {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {T : ℝ} {hT : 0 < T} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : WeakSolution b inp hT B₀ L₀) (t : Set.Icc 0 T) :
    totalEnergy b (sol.magCont t) (sol.angMom t) +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        (‖FiniteDissipationSpace.currentL b (TauCeti.EvolutionSpace.value sol.mag τ)‖ ^ 2 +
         ‖FiniteDissipationSpace.bdryFieldL b (TauCeti.EvolutionSpace.value sol.mag τ)‖ ^ 2)) =
    totalEnergy b B₀ L₀ +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        ⟪lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
            (windingApplyL b (inp.coilCurrent τ)),
          lpRestrictL b.geom.electromagnet_subset_conducting
            (FiniteDissipationSpace.currentL b (TauCeti.EvolutionSpace.value sol.mag τ))⟫_ℝ) +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        b.inertia⁻¹ * sol.angMom (Set.projIcc 0 T hT.le τ) * inp.externalTorque τ) := by
  let t0 : Set.Icc 0 T := ⟨0, left_mem_Icc.mpr hT.le⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let q := fun τ ↦ FiniteDissipationSpace.currentL b (TauCeti.EvolutionSpace.value sol.mag τ)
  let h := fun τ ↦ FiniteDissipationSpace.bdryFieldL b (TauCeti.EvolutionSpace.value sol.mag τ)
  let B := fun τ ↦ FiniteDissipationSpace.fieldL b (TauCeti.EvolutionSpace.value sol.mag τ)
  let wEm := fun τ ↦
    lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
      (windingApplyL b (inp.coilCurrent τ))
  let qEm := fun τ ↦ lpRestrictL b.geom.electromagnet_subset_conducting (q τ)
  let vB := fun τ ↦ diskVelocityCrossL b (sol.angMom (Set.projIcc 0 T hT.le τ)) (B τ)
  have hmag_ae : ∀ᵐ τ ∂μ,
      TauCeti.EvolutionSpace.timeDeriv sol.mag τ (TauCeti.EvolutionSpace.value sol.mag τ) +
        (‖q τ‖ ^ 2 + ‖h τ‖ ^ 2) = ⟪wEm τ, qEm τ⟫_ℝ + ⟪vB τ, sol.diskCurr τ⟫_ℝ := by
    filter_upwards [sol.faraday_law, sol.em_constraint, sol.disk_current_eq, sol.disk_constraint]
      with τ hfar hem hjd hdisk
    exact pointwise_mag_dissipation b _ (q τ) (sol.elec τ) (h τ)
      (windingApplyL b (inp.coilCurrent τ)) (vB τ) (sol.diskCurr τ)
      (hfar (TauCeti.EvolutionSpace.value sol.mag τ)) hem hjd hdisk
  have hval_memLp : MemLp (TauCeti.EvolutionSpace.value sol.mag : ℝ → FiniteDissipationSpace b)
      2 μ := Lp.memLp _
  have hq_memLp : MemLp q 2 μ := (FiniteDissipationSpace.currentL b).comp_memLp' hval_memLp
  have hh_memLp : MemLp h 2 μ := (FiniteDissipationSpace.bdryFieldL b).comp_memLp' hval_memLp
  have hB_memLp : MemLp B 2 μ := (FiniteDissipationSpace.fieldL b).comp_memLp' hval_memLp
  have hqEm_memLp : MemLp qEm 2 μ :=
    (lpRestrictL b.geom.electromagnet_subset_conducting).comp_memLp' hq_memLp
  have hwEm_memLp : MemLp wEm 2 μ :=
    ((lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
      ).comp (windingApplyL b)).comp_memLp' (inp.coilCurrent_locL2 T hT)
  have hvB_memLp : MemLp vB 2 μ := by
    obtain ⟨c_v, hc_v, hbd_v⟩ := exists_diskVelocityCrossL_bound b
    obtain ⟨ML, hML⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((sol.angMom.continuous.comp
        (continuous_projIcc (a := 0) (b := T) (h := hT.le))).continuousOn (s := Set.Icc 0 T))
    refine (hB_memLp.norm.const_mul (c_v * max ML 0)).mono'
      (((continuous_const (y := b.inertia⁻¹)).mul (sol.angMom.continuous.comp
          (continuous_projIcc (a := 0) (b := T) (h := hT.le)))).aestronglyMeasurable.smul
        ((axisCrossCrossL b).comp_memLp' hB_memLp).aestronglyMeasurable |>.congr
        (Eventually.of_forall fun _ ↦ by simp [vB, diskVelocityCrossL])) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hL : |sol.angMom (Set.projIcc 0 T hT.le τ)| ≤ max ML 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hML τ ⟨hτ.1.le, hτ.2.le⟩) (le_max_left ML 0)
    exact (hbd_v _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hc_v.le) (norm_nonneg _))
  have toInt : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioo 0 T) volume →
      IntervalIntegrable f volume 0 t.1 := fun hf ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).mpr
      (hf.mono_set (Set.Ioo_subset_Ioo_right t.2.2))
  have hint_td := TauCeti.EvolutionSpace.intervalIntegrable_timeDeriv_value sol.mag sol.mag t0 t
  have hint_diss := toInt (show Integrable (fun τ ↦ ‖q τ‖ ^ 2 + ‖h τ‖ ^ 2) μ from
    hq_memLp.norm.integrable_sq.add hh_memLp.norm.integrable_sq)
  have hint_em := toInt (integrable_inner_of_memLp_two hwEm_memLp hqEm_memLp)
  have hint_vB := toInt (integrable_inner_of_memLp_two hvB_memLp (Lp.memLp sol.diskCurr))
  let I_td : ℝ := ∫ τ in (0 : ℝ)..(t : ℝ),
    TauCeti.EvolutionSpace.timeDeriv sol.mag τ (TauCeti.EvolutionSpace.value sol.mag τ)
  let I_diss : ℝ := ∫ τ in (0 : ℝ)..(t : ℝ), (‖q τ‖ ^ 2 + ‖h τ‖ ^ 2)
  let I_em : ℝ := ∫ τ in (0 : ℝ)..(t : ℝ), ⟪wEm τ, qEm τ⟫_ℝ
  let I_vB : ℝ := ∫ τ in (0 : ℝ)..(t : ℝ), ⟪vB τ, sol.diskCurr τ⟫_ℝ
  let I_ext : ℝ := ∫ τ in (0 : ℝ)..(t : ℝ),
    b.inertia⁻¹ * sol.angMom (Set.projIcc 0 T hT.le τ) * inp.externalTorque τ
  have hmag_int : I_td + I_diss = I_em + I_vB := by
    change (∫ τ in (0 : ℝ)..(t : ℝ),
        TauCeti.EvolutionSpace.timeDeriv sol.mag τ (TauCeti.EvolutionSpace.value sol.mag τ)) +
      (∫ τ in (0 : ℝ)..(t : ℝ), (‖q τ‖ ^ 2 + ‖h τ‖ ^ 2)) =
      (∫ τ in (0 : ℝ)..(t : ℝ), ⟪wEm τ, qEm τ⟫_ℝ) +
      (∫ τ in (0 : ℝ)..(t : ℝ), ⟪vB τ, sol.diskCurr τ⟫_ℝ)
    rw [← intervalIntegral.integral_add hint_td hint_diss,
      ← intervalIntegral.integral_add hint_em hint_vB,
      intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right t.2.2) le_rfl) hmag_ae)
  let gMag : C(Set.Icc 0 T, MagneticEnergySpace b) := sol.magCont
  have hnorm_mag : ‖gMag t‖ ^ 2 - ‖gMag t0‖ ^ 2 = 2 * I_td :=
    TauCeti.EvolutionSpace.norm_sq_sub_norm_sq_eq_integral hT sol.mag t0 t
  have hmag0 : gMag t0 = B₀ := sol.mag_init
  rw [hmag0] at hnorm_mag
  have hmech_ae : ∀ᵐ τ ∂μ,
      b.inertia⁻¹ * sol.angMom (Set.projIcc 0 T hT.le τ) * sol.angMomDeriv τ =
        -⟪vB τ, sol.diskCurr τ⟫_ℝ +
          b.inertia⁻¹ * sol.angMom (Set.projIcc 0 T hT.le τ) * inp.externalTorque τ := by
    filter_upwards [sol.angMom_balance] with τ hbal
    have hcancel := lorentz_power_cancellation b (B τ)
      (sol.angMom (Set.projIcc 0 T hT.le τ)) (sol.diskCurr τ)
    dsimp only [B, vB] at hcancel ⊢
    rw [hbal, mul_add]; linarith
  have hL_cont : Continuous (fun τ : ℝ ↦ b.inertia⁻¹ * sol.angMom (Set.projIcc 0 T hT.le τ)) :=
    continuous_const.mul (sol.angMom.continuous.comp continuous_projIcc)
  obtain ⟨ML', hML'⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont.continuousOn
  have hint_ext : IntervalIntegrable
      (fun τ ↦ b.inertia⁻¹ * sol.angMom (Set.projIcc 0 T hT.le τ) * inp.externalTorque τ)
      volume 0 t.1 :=
    toInt <| (inp.externalTorque_locL1 T hT).bdd_mul hL_cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ hML' τ ⟨hτ.1.le, hτ.2.le⟩)
  have hmech_int :
      (1 / (2 * b.inertia)) * (sol.angMom t ^ 2 - L₀ ^ 2) = -I_vB + I_ext := by
    have hfac : (1 / (2 * b.inertia)) *
        (2 * ∫ τ in (0 : ℝ)..(t : ℝ),
          sol.angMom (Set.projIcc 0 T hT.le τ) * sol.angMomDeriv τ) =
        ∫ τ in (0 : ℝ)..(t : ℝ),
          b.inertia⁻¹ * sol.angMom (Set.projIcc 0 T hT.le τ) * sol.angMomDeriv τ := by
      rw [← mul_assoc, show (1 / (2 * b.inertia)) * 2 = b.inertia⁻¹ by
        field_simp [b.inertia_pos.ne'], ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    change (1 / (2 * b.inertia)) * (sol.angMom t ^ 2 - L₀ ^ 2) =
      -(∫ τ in (0 : ℝ)..(t : ℝ), ⟪vB τ, sol.diskCurr τ⟫_ℝ) +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        b.inertia⁻¹ * sol.angMom (Set.projIcc 0 T hT.le τ) * inp.externalTorque τ)
    have hint_vB_neg :
        IntervalIntegrable (fun τ ↦ -⟪vB τ, sol.diskCurr τ⟫_ℝ) volume 0 t.1 := hint_vB.neg
    rw [angMom_sq_sub_sq sol t, hfac, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add hint_vB_neg hint_ext,
      intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right t.2.2) le_rfl) hmech_ae)
  change totalEnergy b (gMag t) (sol.angMom t) + I_diss = totalEnergy b B₀ L₀ + I_em + I_ext
  rw [totalEnergy_def, totalEnergy_def]; linarith
end EnergyBalance

/-! ### 4. Space-Time Faraday Identity and Maxwell Constraints (`rem:maxwell_constraints`) -/
section SpaceTimeFaradayAndConstraints
open scoped ContDiff

private lemma memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 T)) :
    MemLp f 2 (volume.restrict (Set.Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hC t ⟨ht.1.le, ht.2.le⟩)

private lemma exists_evolutionSpace_of_hasDerivAt {m : ℕ} (b : EddyCurrentBrake m) {T : ℝ}
    (hT : 0 < T) (Ψ Ψ' : ℝ → FiniteDissipationSpace b)
    (hΨ : ContinuousOn Ψ (Set.Icc 0 T)) (hΨ' : ContinuousOn Ψ' (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Ψ (Ψ' t) t) :
    ∃ v : TauCeti.EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T,
      ((TauCeti.EvolutionSpace.value v : ℝ → FiniteDissipationSpace b)
        =ᵐ[volume.restrict (Set.Ioo 0 T)] Ψ) ∧
      ((TauCeti.EvolutionSpace.timeDeriv v : ℝ → StrongDual ℝ (FiniteDissipationSpace b))
        =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ (FiniteDissipationSpace.fieldL b).gelfandDual
          (FiniteDissipationSpace.fieldL b (Ψ' t))) ∧
      (∀ t : Set.Icc 0 T,
        TauCeti.EvolutionSpace.toContinuousMap hT v t =
          FiniteDissipationSpace.fieldL b (Ψ t.1)) := by
  let ι := FiniteDissipationSpace.fieldL b
  let J : FiniteDissipationSpace b →L[ℝ] StrongDual ℝ (FiniteDissipationSpace b) :=
    ι.gelfandDual.comp ι
  have hΨ_lp : MemLp Ψ 2 (volume.restrict (Set.Ioo 0 T)) := memLp_of_continuousOn_Icc hΨ
  have hJΨ'_lp : MemLp (fun t ↦ J (Ψ' t)) 2 (volume.restrict (Set.Ioo 0 T)) :=
    J.comp_memLp' (memLp_of_continuousOn_Icc hΨ')
  let uLp := hΨ_lp.toLp Ψ; let dLp := hJΨ'_lp.toLp (fun t ↦ J (Ψ' t))
  have hwld_raw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ J (Ψ t)) (fun t ↦ J (Ψ' t)) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((J.continuous.comp_continuousOn hΨ).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).locallyIntegrableOn
      ((J.continuous.comp_continuousOn hΨ').integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).locallyIntegrableOn fun t ht ↦
      (HasFDerivAt.hasLineDerivAt (J.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)).hasFDerivAt
        1).congr_deriv (by simp)
  have hwld : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (uLp t))) dLp 1 :=
    (hwld_raw.congr_ae (hΨ_lp.coeFn_toLp.mono fun t ht ↦ by
      change J (Ψ t) = J (uLp t); rw [ht])).congr_ae_deriv hJΨ'_lp.coeFn_toLp.symm
  let v := TauCeti.EvolutionSpace.mk uLp dLp hwld
  have hval : (TauCeti.EvolutionSpace.value v : ℝ → FiniteDissipationSpace b)
      =ᵐ[volume.restrict (Set.Ioo 0 T)] Ψ := by
    rw [TauCeti.EvolutionSpace.value_mk]; exact hΨ_lp.coeFn_toLp
  have htd : (TauCeti.EvolutionSpace.timeDeriv v : ℝ → StrongDual ℝ (FiniteDissipationSpace b))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ ι.gelfandDual (ι (Ψ' t)) := by
    rw [TauCeti.EvolutionSpace.timeDeriv_mk]
    exact hJΨ'_lp.coeFn_toLp.trans (Eventually.of_forall fun _ ↦ rfl)
  let w : C(Set.Icc 0 T, MagneticEnergySpace b) :=
    ⟨fun s ↦ ι (Ψ s.1), (ι.continuous.comp_continuousOn hΨ).comp_continuous
      continuous_subtype_val fun s ↦ s.2⟩
  have hcont : TauCeti.EvolutionSpace.toContinuousMap hT v = w := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    have hsIcc : s ∈ Set.Icc 0 T := ⟨hsIoo.1.le, hsIoo.2.le⟩
    change ι _ = ι (Ψ (Set.projIcc 0 T hT.le s : ℝ))
    rw [hs, Set.projIcc_of_mem hT.le hsIcc]
  exact ⟨v, hval, htd, fun t ↦ congrFun (congrArg DFunLike.coe hcont) t⟩

private lemma conductivitySqrt_mul_invSqrt {m : ℕ} (b : EddyCurrentBrake m)
    (u : L2On b.geom.conducting) :
    lpMulMatrixL b.conductivitySqrt_posDef.memLp
      (lpMulMatrixL b.conductivityInvSqrt_posDef.memLp u) = u := by
  have hinv : lpMulMatrixL b.conductivityInvSqrt_posDef.memLp u =
      (lpMulMatrixEquiv b.conductivitySqrt_posDef).symm u := by
    rw [lpMulMatrixEquiv_symm_apply]
    exact congrFun (congrArg DFunLike.coe <|
      lpMulMatrixL_congr_ae b.conductivityInvSqrt_posDef.memLp b.conductivitySqrt_posDef.memLp_inv
        (Eventually.of_forall fun _ ↦ b.conductivityInvSqrt_def _)) u
  rw [hinv, ← lpMulMatrixEquiv_apply b.conductivitySqrt_posDef]
  exact (lpMulMatrixEquiv b.conductivitySqrt_posDef).apply_symm_apply u

private lemma inner_fieldL_faradayTest {m : ℕ} (b : EddyCurrentBrake m)
    (B : MagneticEnergySpace b) (φ : FaradayTestSpace b) :
    ⟪B, FiniteDissipationSpace.fieldL b (faradayTestToFiniteDissipationL b φ)⟫_ℝ =
      ∫ ξ in b.geom.domain, ⟪B.val ξ, (b.geom.h1ValueDomL φ.1) ξ⟫_ℝ := by
  rw [MagneticEnergySpace.inner_eq, faradayTestToFiniteDissipationL_field_val,
    lpMulMatrixL_symm_inner b.reluctivity_posDef.memLp b.reluctivity_posDef.isSymm_ae]
  have hcomp : lpMulMatrixL b.reluctivity_posDef.memLp
      (lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp (b.geom.h1ValueDomL φ.1)) =
      b.geom.h1ValueDomL φ.1 := by
    rw [← lpMulMatrixEquiv_symm_apply b.reluctivity_posDef, ← lpMulMatrixEquiv_apply]
    exact (lpMulMatrixEquiv b.reluctivity_posDef).apply_symm_apply _
  rw [hcomp, L2.inner_def]

private lemma inner_conductivitySqrt_faradayTest {m : ℕ} (b : EddyCurrentBrake m)
    (E : L2On b.geom.conducting) (φ : FaradayTestSpace b) :
    ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp E,
      FiniteDissipationSpace.currentL b (faradayTestToFiniteDissipationL b φ)⟫_ℝ =
    ∫ ξ in b.geom.conducting,
      ⟪E ξ, (lpRestrictL b.geom.conducting_subset_domain (b.geom.h1CurlDomL φ.1)) ξ⟫_ℝ := by
  rw [faradayTestToFiniteDissipationL_current,
    lpMulMatrixL_symm_inner b.conductivitySqrt_posDef.memLp b.conductivitySqrt_posDef.isSymm_ae,
    conductivitySqrt_mul_invSqrt, L2.inner_def]

private lemma gelfandDual_faradayTest_apply {m : ℕ} (b : EddyCurrentBrake m)
    (d : StrongDual ℝ (FiniteDissipationSpace b)) (w : FiniteDissipationSpace b)
    (B : MagneticEnergySpace b) (φ' : FaradayTestSpace b)
    (hd : d = (FiniteDissipationSpace.fieldL b).gelfandDual
      (FiniteDissipationSpace.fieldL b (faradayTestToFiniteDissipationL b φ')))
    (hw : FiniteDissipationSpace.fieldL b w = B) :
    d w = ∫ ξ in b.geom.domain, ⟪B.val ξ, (b.geom.h1ValueDomL φ'.1) ξ⟫_ℝ := by
  rw [hd, ContinuousLinearMap.gelfandDual_apply, real_inner_comm, hw]
  exact inner_fieldL_faradayTest b B φ'

private lemma faraday_pointwise_zero {m : ℕ} (b : EddyCurrentBrake m)
    (d : StrongDual ℝ (FiniteDissipationSpace b)) (u vt : FiniteDissipationSpace b)
    (E : L2On b.geom.conducting) (φ : FaradayTestSpace b)
    (hv : vt = faradayTestToFiniteDissipationL b φ)
    (hfar : d vt + ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp E,
        FiniteDissipationSpace.currentL b vt⟫_ℝ +
      ⟪FiniteDissipationSpace.bdryFieldL b u, FiniteDissipationSpace.bdryFieldL b vt⟫_ℝ = 0) :
    d vt +
      (∫ ξ in b.geom.conducting,
        ⟪E ξ, (lpRestrictL b.geom.conducting_subset_domain (b.geom.h1CurlDomL φ.1)) ξ⟫_ℝ) +
      (∫ y, b.absorption y *
        ⟪((FiniteDissipationSpace.bdryFieldL b u : Lp Euclid3 2 b.absorptionMeasure) y),
         ((b.tangentialToWeightedL (b.tangentialProjL (b.geom.h1TraceSurfL φ.1)) :
            Lp Euclid3 2 b.absorptionMeasure) y)⟫_ℝ ∂b.surfaceMeasure) = 0 := by
  subst hv
  have h1 := inner_conductivitySqrt_faradayTest b E φ
  have h2 := faradayTestToFiniteDissipationL_bdryField b φ
  have h3 := b.weightedTangentialL2_inner_eq_integral (FiniteDissipationSpace.bdryFieldL b u)
    (b.tangentialToWeightedL (b.tangentialProjL (b.geom.h1TraceSurfL φ.1)))
  rw [h2] at hfar
  linarith

private lemma integral_sum_three_eq_zero {f g h : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hh : IntervalIntegrable h volume 0 T)
    (h0 : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), f t + g t + h t = 0) :
    (∫ t in (0 : ℝ)..T, f t) + (∫ t in (0 : ℝ)..T, g t) + (∫ t in (0 : ℝ)..T, h t) = 0 := by
  rw [← intervalIntegral.integral_add hf hg, ← intervalIntegral.integral_add (hf.add hg) hh,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  exact (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) h0).trans (integral_zero _ _)

/-- **Space-time Faraday identity** (`paper_weak.tex`, lines 1092–1127):
for every weak solution and every $C^1_0((0, T); \mathcal W)$ test function $\varphi$,
integrating the finite-dissipation form of Faraday's law in time yields the space-time variational
Faraday identity. -/
theorem spacetime_faraday_identity {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {T : ℝ} {hT : 0 < T} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : WeakSolution b inp hT B₀ L₀)
    (φ φ' : ℝ → FaradayTestSpace b)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) (hφ'_cont : ContinuousOn φ' (Set.Icc 0 T))
    (hφ_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (φ' t) t)
    (hφ_zero : φ 0 = 0) (hφ_T : φ T = 0) :
    -(∫ t in (0 : ℝ)..T, ∫ ξ in b.geom.domain,
        ⟪(sol.magCont (Set.projIcc 0 T hT.le t)).val ξ, (b.geom.h1ValueDomL (φ' t).1) ξ⟫_ℝ) +
    (∫ t in (0 : ℝ)..T, ∫ ξ in b.geom.conducting,
        ⟪(sol.elec t) ξ,
          (lpRestrictL b.geom.conducting_subset_domain (b.geom.h1CurlDomL (φ t).1)) ξ⟫_ℝ) +
    (∫ t in (0 : ℝ)..T, ∫ y, b.absorption y *
        ⟪((FiniteDissipationSpace.bdryFieldL b (TauCeti.EvolutionSpace.value sol.mag t) :
            Lp Euclid3 2 b.absorptionMeasure) y),
         ((b.tangentialToWeightedL (b.tangentialProjL (b.geom.h1TraceSurfL (φ t).1)) :
            Lp Euclid3 2 b.absorptionMeasure) y)⟫_ℝ ∂b.surfaceMeasure) = 0 := by
  let emb := faradayTestToFiniteDissipationL b
  let Ψ := fun t ↦ emb (φ t); let Ψ' := fun t ↦ emb (φ' t)
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 T) := emb.continuous.comp_continuousOn hφ_cont
  obtain ⟨v, hv_val, hv_td, hv_cont⟩ := exists_evolutionSpace_of_hasDerivAt b hT Ψ Ψ' hΨ_cont
    (emb.continuous.comp_continuousOn hφ'_cont) fun t ht ↦
      emb.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t ht)
  let t0 : Set.Icc 0 T := ⟨0, left_mem_Icc.mpr hT.le⟩
  let tT : Set.Icc 0 T := ⟨T, right_mem_Icc.mpr hT.le⟩
  let gMag : C(Set.Icc 0 T, MagneticEnergySpace b) := sol.magCont
  let gV : C(Set.Icc 0 T, MagneticEnergySpace b) := TauCeti.EvolutionSpace.toContinuousMap hT v
  have hibp : ∫ τ in (0 : ℝ)..T,
      TauCeti.EvolutionSpace.timeDeriv sol.mag τ (TauCeti.EvolutionSpace.value v τ) =
      (⟪gMag tT, gV tT⟫_ℝ - ⟪gMag t0, gV t0⟫_ℝ) -
        ∫ τ in (0 : ℝ)..T,
          TauCeti.EvolutionSpace.timeDeriv v τ (TauCeti.EvolutionSpace.value sol.mag τ) :=
    TauCeti.EvolutionSpace.integral_timeDeriv_value_eq_sub hT sol.mag v t0 tT
  have hv0 : gV t0 = 0 := by rw [hv_cont t0]; simp [Ψ, t0, hφ_zero]
  have hvT : gV tT = 0 := by rw [hv_cont tT]; simp [Ψ, tT, hφ_T]
  rw [hv0, hvT, inner_zero_right, inner_zero_right, sub_self, zero_sub] at hibp
  have hval_mag : (fun t ↦ FiniteDissipationSpace.fieldL b (TauCeti.EvolutionSpace.value sol.mag t))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ gMag (Set.projIcc 0 T hT.le t) :=
    TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT sol.mag
  have hfirst :
      ∫ t in (0 : ℝ)..T, TauCeti.EvolutionSpace.timeDeriv sol.mag t
          (TauCeti.EvolutionSpace.value v t) =
      -(∫ t in (0 : ℝ)..T, ∫ ξ in b.geom.domain,
        ⟪(gMag (Set.projIcc 0 T hT.le t)).val ξ, (b.geom.h1ValueDomL (φ' t).1) ξ⟫_ℝ) := by
    rw [hibp]; congr 1
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hv_td, hval_mag] with t htd hv
    exact gelfandDual_faradayTest_apply b _ _ _ _ htd hv
  have hint1 : IntervalIntegrable
      (fun t ↦ TauCeti.EvolutionSpace.timeDeriv sol.mag t (TauCeti.EvolutionSpace.value v t))
      volume 0 T :=
    TauCeti.EvolutionSpace.intervalIntegrable_timeDeriv_value sol.mag v t0 tT
  have hint2 : IntervalIntegrable
      (fun t ↦ ∫ ξ in b.geom.conducting,
        ⟪(sol.elec t) ξ,
          (lpRestrictL b.geom.conducting_subset_domain (b.geom.h1CurlDomL (φ t).1)) ξ⟫_ℝ)
      volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr <|
      (integrable_inner_of_memLp_two (Lp.memLp sol.elec)
        (((lpRestrictL b.geom.conducting_subset_domain).comp
          (b.geom.h1CurlDomL.comp (FaradayTestSpace b).subtypeL)).comp_memLp'
          (memLp_of_continuousOn_Icc hφ_cont))).congr
            (Eventually.of_forall fun _ ↦ L2.inner_def _ _)
  have hint3 : IntervalIntegrable
      (fun t ↦ ∫ y, b.absorption y *
        ⟪((FiniteDissipationSpace.bdryFieldL b (TauCeti.EvolutionSpace.value sol.mag t) :
            Lp Euclid3 2 b.absorptionMeasure) y),
         ((b.tangentialToWeightedL (b.tangentialProjL (b.geom.h1TraceSurfL (φ t).1)) :
            Lp Euclid3 2 b.absorptionMeasure) y)⟫_ℝ ∂b.surfaceMeasure)
      volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr <|
      (integrable_inner_of_memLp_two
        ((FiniteDissipationSpace.bdryFieldL b).comp_memLp'
          (Lp.memLp (TauCeti.EvolutionSpace.value sol.mag)))
        ((FiniteDissipationSpace.bdryFieldL b).comp_memLp'
          (memLp_of_continuousOn_Icc hΨ_cont))).congr (Eventually.of_forall fun t ↦ by
            dsimp only [Function.comp_apply, Ψ, emb]
            rw [faradayTestToFiniteDissipationL_bdryField]
            exact b.weightedTangentialL2_inner_eq_integral _ _)
  have hsum := integral_sum_three_eq_zero hT hint1 hint2 hint3 <| by
    filter_upwards [sol.faraday_law, hv_val] with t hfar hv
    exact faraday_pointwise_zero b _ _ _ _ _ hv (hfar (TauCeti.EvolutionSpace.value v t))
  change -(∫ t in (0 : ℝ)..T, ∫ ξ in b.geom.domain,
        ⟪(gMag (Set.projIcc 0 T hT.le t)).val ξ,
          (b.geom.h1ValueDomL (φ' t).1) ξ⟫_ℝ) + _ + _ = 0
  linarith

private lemma classicalCurlReal_classicalGradReal_eq_zero {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (x : Euclid3) : classicalCurlReal (classicalGradReal ψ) x = 0 := by
  have hcomm (i j : Fin 3) :
      partialDerivReal i (partialDerivReal j ψ) x =
        partialDerivReal j (partialDerivReal i ψ) x := by
    have h1 := congrFun (multiIndexPartialDeriv_add (unitMultiIndex i) (unitMultiIndex j) hψ) x
    have h2 := congrFun (multiIndexPartialDeriv_add (unitMultiIndex j) (unitMultiIndex i) hψ) x
    rw [add_comm (unitMultiIndex j) (unitMultiIndex i)] at h2
    simpa only [multiIndexPartialDeriv_unitMultiIndex] using h1.symm.trans h2
  ext k; match k with
  | 0 => change classicalCurlReal _ x 0 = 0
         rw [classicalCurlReal_apply_zero]; exact sub_eq_zero.mpr (hcomm 1 2)
  | 1 => change classicalCurlReal _ x 1 = 0
         rw [classicalCurlReal_apply_one]; exact sub_eq_zero.mpr (hcomm 2 0)
  | 2 => change classicalCurlReal _ x 2 = 0
         rw [classicalCurlReal_apply_two]; exact sub_eq_zero.mpr (hcomm 0 1)

private lemma isSmoothCompactRealVec3TestOn_grad {U : Set Euclid3} {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ U) :
    IsSmoothCompactRealVec3TestOn U (classicalGradReal ψ) := fun j ↦
  ⟨hasCompactSupport_partialDerivReal j hψ_cs, contDiff_partialDerivReal j hψ_cd,
    (tsupport_partialDerivReal_subset j ψ).trans hψ_supp⟩

private lemma exists_sobolevH1Vec_grad (Ω : Opens Euclid3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3)) {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ (Ω : Set Euclid3)) :
    ∃ u : TauCeti.PDE.SobolevH1Vec Ω,
      ((sobolevH1VecValueEuclidL Ω u : Euclid3 → Euclid3)
        =ᵐ[volume.restrict (Ω : Set Euclid3)] classicalGradReal ψ) ∧
      sobolevH1VecCurlL Ω u = 0 ∧
      vecEuclidFrontierTraceL (by omega) hΩ u = 0 := by
  have hΦ := isSmoothCompactRealVec3TestOn_grad hψ_cd hψ_cs hψ_supp
  let φc (i : Fin 3) : 𝓓((⊤ : Opens Euclid3), ℝ) :=
    TestFunction.mk (fun x ↦ classicalGradReal ψ x i) (hΦ i).2.1 (hΦ i).1 (subset_univ _)
  let u : TauCeti.PDE.SobolevH1Vec Ω :=
    WithLp.toLp 2 fun i ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φc i))
  refine ⟨u, ?_, ?_, ?_⟩
  · filter_upwards [sobolevH1VecValueEuclidL_apply_ae Ω u,
      ae_all_iff.mpr fun i ↦ TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : Ω ≤ ⊤) (φc i)] with _ hx hi; rw [hx]; ext i; exact hi i
  · have hpd (i j : Fin 3) : TauCeti.PDE.w1pPartialDerivL j (u i)
        =ᵐ[volume.restrict (Ω : Set Euclid3)]
        partialDerivReal j (fun y ↦ classicalGradReal ψ y i) := by
      filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (u i),
        TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φc i)),
        ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2)
          (φc i))] with x h1 h2 h3
      rw [h1]; change ⟪(TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φc i)))) x, EuclideanSpace.single j 1⟫_ℝ = _
      rw [h2, h3, inner_gradient_left, partialDerivReal_apply]; rfl
    apply Lp.ext
    filter_upwards [sobolevH1VecCurlL_apply_zero_ae Ω u, sobolevH1VecCurlL_apply_one_ae Ω u,
      sobolevH1VecCurlL_apply_two_ae Ω u, hpd 2 1, hpd 1 2, hpd 0 2, hpd 2 0, hpd 1 0, hpd 0 1,
      Lp.coeFn_zero Euclid3 2 (volume.restrict (Ω : Set Euclid3))]
      with x hc0 hc1 hc2 h21 h12 h02 h20 h10 h01 hz
    rw [hz, Pi.zero_apply]
    have hcg0 := classicalCurlReal_classicalGradReal_eq_zero hψ_cd x
    ext k; match k with
    | 0 => change sobolevH1VecCurlL Ω u x 0 = 0
           rw [hc0, h21, h12, ← classicalCurlReal_apply_zero, hcg0]; rfl
    | 1 => change sobolevH1VecCurlL Ω u x 1 = 0
           rw [hc1, h02, h20, ← classicalCurlReal_apply_one, hcg0]; rfl
    | 2 => change sobolevH1VecCurlL Ω u x 2 = 0
           rw [hc2, h10, h01, ← classicalCurlReal_apply_two, hcg0]; rfl
  · apply Lp.ext
    have htrΦ := vecEuclidFrontierTraceL_ae_eq_of_continuousOn (by omega) hΩ
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hΦ i).2.1.continuous)).continuousOn
      (u := u) fun i ↦ TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : Ω ≤ ⊤) (φc i)
    have hfr : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3),
        y ∈ frontier (Ω : Set Euclid3) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [htrΦ, hfr, Lp.coeFn_zero Euclid3 2 _] with _ hy hyF hz
    rw [hy, hz, Pi.zero_apply]; ext i
    exact image_eq_zero_of_notMem_tsupport (f := fun z ↦ classicalGradReal ψ z i) fun hm ↦
      hyF.2 (by rw [Ω.isOpen.interior_eq]; exact (hΦ i).2.2 hm)

/-- **Remark `rem:maxwell_constraints` (magnetic Gauss law)** (`paper_weak.tex`, lines 1129–1151):
the distributional divergence of $B(t)$ is preserved in time for every weak solution, i.e.
$\int_\Omega \langle B(t), \nabla\psi \rangle = \int_\Omega \langle B_0, \nabla\psi \rangle$
for every $\psi \in C_c^\infty(\Omega)$ and $t \in [0, T]$. -/
theorem magnetic_gauss_constraint_propagation {m : ℕ} {b : EddyCurrentBrake m}
    {inp : BrakeInputs m} {T : ℝ} {hT : 0 < T} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : WeakSolution b inp hT B₀ L₀)
    (ψ : Euclid3 → ℝ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ b.geom.domain) (t : Set.Icc 0 T) :
    ∫ ξ in b.geom.domain, ⟪(sol.magCont t).val ξ, classicalGradReal ψ ξ⟫_ℝ =
    ∫ ξ in b.geom.domain, ⟪B₀.val ξ, classicalGradReal ψ ξ⟫_ℝ := by
  obtain ⟨u, hu_val, hu_curl, hu_tr⟩ := exists_sobolevH1Vec_grad b.geom.domainOpens
    b.geom.isBoundedLipschitz_domainOpens hψ_cd hψ_cs (b.geom.coe_domainOpens.symm ▸ hψ_supp)
  have hcurl_dom : b.geom.h1CurlDomL u = 0 := by rw [b.geom.h1CurlDomL_apply, hu_curl, map_zero]
  have htr_dom : b.geom.h1TraceSurfL u = 0 := by rw [b.geom.h1TraceSurfL_apply, hu_tr, map_zero]
  have hval_dom : (b.geom.h1ValueDomL u : Euclid3 → Euclid3) =ᵐ[volume.restrict b.geom.domain]
      classicalGradReal ψ := by
    rw [b.geom.h1ValueDomL_apply, b.geom.l2DomainToOpensL_symm_coe_eq]
    simpa only [b.geom.coe_domainOpens] using hu_val
  let φ : FaradayTestSpace b := ⟨u, by rw [mem_faradayTestSpace_iff, hcurl_dom, map_zero]⟩
  let C : FiniteDissipationSpace b := faradayTestToFiniteDissipationL b φ
  have hC_curr : FiniteDissipationSpace.currentL b C = 0 := by
    rw [faradayTestToFiniteDissipationL_current, show φ.1 = u from rfl, hcurl_dom, map_zero,
      map_zero]
  have hC_bdry : FiniteDissipationSpace.bdryFieldL b C = 0 := by
    rw [faradayTestToFiniteDissipationL_bdryField, show φ.1 = u from rfl, htr_dom, map_zero,
      map_zero]
  obtain ⟨v, hv_val, hv_td, hv_cont⟩ := exists_evolutionSpace_of_hasDerivAt b hT (fun _ ↦ C)
    (fun _ ↦ 0) continuousOn_const continuousOn_const fun _ _ ↦ hasDerivAt_const _ C
  let t0 : Set.Icc 0 T := ⟨0, left_mem_Icc.mpr hT.le⟩
  let gMag : C(Set.Icc 0 T, MagneticEnergySpace b) := sol.magCont
  let gV : C(Set.Icc 0 T, MagneticEnergySpace b) := TauCeti.EvolutionSpace.toContinuousMap hT v
  have hibp : ∫ τ in (0 : ℝ)..(t : ℝ),
      TauCeti.EvolutionSpace.timeDeriv sol.mag τ (TauCeti.EvolutionSpace.value v τ) =
      (⟪gMag t, gV t⟫_ℝ - ⟪gMag t0, gV t0⟫_ℝ) -
        ∫ τ in (0 : ℝ)..(t : ℝ),
          TauCeti.EvolutionSpace.timeDeriv v τ (TauCeti.EvolutionSpace.value sol.mag τ) :=
    TauCeti.EvolutionSpace.integral_timeDeriv_value_eq_sub hT sol.mag v t0 t
  have htd_sol_zero :
      ∫ τ in (0 : ℝ)..(t : ℝ),
        TauCeti.EvolutionSpace.timeDeriv sol.mag τ (TauCeti.EvolutionSpace.value v τ) = 0 := by
    rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right t.2.2) le_rfl)
        sol.faraday_law,
      ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right t.2.2) le_rfl) hv_val]
      with _ hfar hv
    have h0 := hfar C
    rw [hC_curr, hC_bdry, inner_zero_right, inner_zero_right, add_zero, add_zero] at h0
    rw [hv]; exact h0
  have htd_v_zero :
      ∫ τ in (0 : ℝ)..(t : ℝ),
        TauCeti.EvolutionSpace.timeDeriv v τ (TauCeti.EvolutionSpace.value sol.mag τ) = 0 := by
    rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right t.2.2) le_rfl) hv_td]
      with _ htd
    rw [htd, map_zero, map_zero, zero_apply]
  have hgv_t : gV t = FiniteDissipationSpace.fieldL b C := hv_cont t
  have hgv_0 : gV t0 = FiniteDissipationSpace.fieldL b C := hv_cont t0
  have hmag0 : gMag t0 = B₀ := sol.mag_init
  rw [htd_sol_zero, htd_v_zero, hgv_t, hgv_0, hmag0, sub_zero] at hibp
  have hinner_eq : ⟪sol.magCont t, FiniteDissipationSpace.fieldL b C⟫_ℝ =
      ⟪B₀, FiniteDissipationSpace.fieldL b C⟫_ℝ := by linarith
  have hrew (B : MagneticEnergySpace b) :
      ⟪B, FiniteDissipationSpace.fieldL b C⟫_ℝ =
        ∫ ξ in b.geom.domain, ⟪B.val ξ, classicalGradReal ψ ξ⟫_ℝ := by
    rw [inner_fieldL_faradayTest b B φ]
    exact integral_congr_ae (hval_dom.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [← hrew (sol.magCont t), ← hrew B₀]; exact hinner_eq

/-- Total current density $\bm J_{\mathrm{tot}}(t) :=
\mathbb{1}_{\Omega_{\mathrm{em}}} (\sigma_{\mathrm{em}} E(t) + \chi i(t)) +
\mathbb{1}_{\Omega_{\mathrm d}} J_{\mathrm d}(t) \in L^2(\Omega; \mathbb{R}^3)$
(Remark `rem:maxwell_constraints`, lines 1153–1165). -/
def totalCurrentDensity {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {T : ℝ} {hT : 0 < T} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : WeakSolution b inp hT B₀ L₀) (t : ℝ) : L2On b.geom.domain :=
  lpExtendZeroL b.geom.measurableSet_electromagnet b.geom.electromagnet_subset_domain
      (lpMulMatrixL b.emConductivity_posDef.memLp
          (lpRestrictL b.geom.electromagnet_subset_conducting (sol.elec t)) +
        windingApplyL b (inp.coilCurrent t)) +
    lpExtendZeroL b.geom.measurableSet_disk b.geom.disk_subset_domain (sol.diskCurr t)

private lemma integral_currentL_grad_eq_zero {m : ℕ} (b : EddyCurrentBrake m)
    (v : FiniteDissipationSpace b) (ψ : Euclid3 → ℝ) (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ b.geom.domain) :
    ∫ ξ in b.geom.conducting,
      ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp (FiniteDissipationSpace.currentL b v) ξ,
        classicalGradReal ψ ξ⟫_ℝ = 0 := by
  have hg_memLp : MemLp (classicalGradReal ψ) 2 (volume.restrict b.geom.domain) :=
    memLp_of_isSmoothCompactRealVec3TestOn (isSmoothCompactRealVec3TestOn_grad hψ_cd hψ_cs hψ_supp)
  have hg_cond : MemLp (classicalGradReal ψ) 2 (volume.restrict b.geom.conducting) :=
    hg_memLp.mono_measure (Measure.restrict_mono b.geom.conducting_subset_domain le_rfl)
  let gL2 : L2On b.geom.conducting := hg_cond.toLp (classicalGradReal ψ)
  let projCurr : FiniteDissipationAmbient b →L[ℝ] L2On b.geom.conducting :=
    (ContinuousLinearMap.fst ℝ (L2On b.geom.conducting) b.WeightedTangentialL2).comp <|
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2On b.geom.conducting)
        b.WeightedTangentialL2).toContinuousLinearMap.comp <|
      (ContinuousLinearMap.snd ℝ (MagneticEnergySpace b) (DissipationOutputSpace b)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (MagneticEnergySpace b)
          (DissipationOutputSpace b)).toContinuousLinearMap
  let L : FiniteDissipationAmbient b →L[ℝ] ℝ :=
    (innerSL ℝ gL2).comp ((lpMulMatrixL b.conductivitySqrt_posDef.memLp).comp projCurr)
  have hL_eval (w : FiniteDissipationSpace b) :
      L w.val = ∫ ξ in b.geom.conducting,
        ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp (FiniteDissipationSpace.currentL b w) ξ,
          classicalGradReal ψ ξ⟫_ℝ := by
    have hproj : projCurr w.val = FiniteDissipationSpace.currentL b w := by
      have h1 := congrArg Prod.snd (FiniteDissipationSpace.ofLp_val b w)
      have h2 := congrArg Prod.fst (FiniteDissipationSpace.outputL_ofLp b w)
      change ((w.val.ofLp).2.ofLp).1 = _; rw [h1, h2]
    change ⟪gL2, lpMulMatrixL b.conductivitySqrt_posDef.memLp (projCurr w.val)⟫_ℝ = _
    rw [hproj, real_inner_comm, L2.inner_def]
    exact integral_congr_ae (hg_cond.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hL_pre : (b.finiteDissipationPreSpace : Set (FiniteDissipationAmbient b)) ⊆ L ⁻¹' {0} := by
    intro x hx; rw [SetLike.mem_coe, b.finiteDissipationPreSpace_def] at hx; rcases hx with ⟨B, rfl⟩
    change ⟪gL2, lpMulMatrixL b.conductivitySqrt_posDef.memLp
      ((b.finiteDissipationTripleMap B).ofLp.2.ofLp.1)⟫_ℝ = 0
    rw [b.finiteDissipationTripleMap_current B, conductivitySqrt_mul_invSqrt, real_inner_comm,
      L2.inner_def]
    have h1 : ∫ ξ in b.geom.conducting,
        ⟪lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl B) ξ, gL2 ξ⟫_ℝ =
        ∫ ξ in b.geom.conducting, ⟪b.finiteDissipationCurl B ξ, classicalGradReal ψ ξ⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [lpRestrictL_apply_ae b.geom.conducting_subset_domain _, hg_cond.coeFn_toLp]
        with _ ha hb; rw [ha, hb]
    have h0 : ∫ ξ in b.geom.nonconducting,
        ⟪b.finiteDissipationCurl B ξ, classicalGradReal ψ ξ⟫_ℝ = 0 :=
      (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ((b.finiteDissipationCurl_zero_nonconducting B).mono
        fun _ hx ↦ by dsimp only; rw [hx, inner_zero_left])).trans (integral_zero _ _)
    have hint_dom : Integrable (fun ξ ↦ ⟪b.finiteDissipationCurl B ξ, classicalGradReal ψ ξ⟫_ℝ)
        (volume.restrict b.geom.domain) :=
      ((Lp.memLp (b.finiteDissipationCurl B)).norm.integrable_mul hg_memLp.norm).mono'
        (continuous_inner.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable _).prodMk hg_memLp.aestronglyMeasurable))
        (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
    have hdom_split : ∫ ξ in b.geom.domain,
        ⟪b.finiteDissipationCurl B ξ, classicalGradReal ψ ξ⟫_ℝ =
        (∫ ξ in b.geom.conducting, ⟪b.finiteDissipationCurl B ξ, classicalGradReal ψ ξ⟫_ℝ) +
        ∫ ξ in b.geom.nonconducting, ⟪b.finiteDissipationCurl B ξ, classicalGradReal ψ ξ⟫_ℝ := by
      let f : Euclid3 → ℝ := fun ξ ↦ ⟪b.finiteDissipationCurl B ξ, classicalGradReal ψ ξ⟫_ℝ
      change ∫ ξ, f ξ ∂(volume.restrict b.geom.domain) =
        (∫ ξ, f ξ ∂(volume.restrict b.geom.conducting)) +
        ∫ ξ, f ξ ∂(volume.restrict b.geom.nonconducting)
      rw [b.geom.volume_restrict_domain_eq_add]
      exact integral_add_measure
        (hint_dom.mono_measure (Measure.restrict_mono b.geom.conducting_subset_domain le_rfl))
        (hint_dom.mono_measure (Measure.restrict_mono b.geom.nonconducting_subset_domain le_rfl))
    have hwc := (b.finiteDissipation_hasWeakTangentialTrace B).hasRealWeakCurlOn.2.2
      (classicalGradReal ψ)
      (b.geom.coe_domainOpens.symm ▸ isSmoothCompactRealVec3TestOn_grad hψ_cd hψ_cs hψ_supp)
    rw [b.geom.l2DomainToOpensL_coe_eq, b.geom.l2DomainToOpensL_coe_eq,
      b.geom.coe_domainOpens] at hwc
    have hwc0 : ∫ ξ in b.geom.domain, ⟪b.finiteDissipationCurl B ξ, classicalGradReal ψ ξ⟫_ℝ = 0 :=
      hwc.symm.trans <| (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (Eventually.of_forall fun ξ ↦ by
        rw [classicalCurlReal_classicalGradReal_eq_zero hψ_cd ξ, inner_zero_right])).trans
        (integral_zero _ _)
    rw [h1]; linarith
  rw [← hL_eval v]
  exact closure_minimal hL_pre (isClosed_singleton.preimage L.continuous)
    (b.finiteDissipationPreSpace.topologicalClosure_coe ▸ v.mem)

/-- **Remark `rem:maxwell_constraints` (divergence-free total current)**
(`paper_weak.tex`, lines 1153–1165): for a.e. $t \in (0, T)$, the total current density
$\bm J_{\mathrm{tot}}(t)$ is distributionally divergence-free on $\Omega$. -/
theorem total_current_div_free {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {T : ℝ} {hT : 0 < T} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : WeakSolution b inp hT B₀ L₀)
    (ψ : Euclid3 → ℝ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ b.geom.domain) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∫ ξ in b.geom.domain, ⟪(totalCurrentDensity sol t) ξ, classicalGradReal ψ ξ⟫_ℝ = 0 := by
  have hg_memLp : MemLp (classicalGradReal ψ) 2 (volume.restrict b.geom.domain) :=
    memLp_of_isSmoothCompactRealVec3TestOn (isSmoothCompactRealVec3TestOn_grad hψ_cd hψ_cs hψ_supp)
  let gDom : L2On b.geom.domain := hg_memLp.toLp (classicalGradReal ψ)
  have hgEm : lpRestrictL b.geom.electromagnet_subset_domain gDom =
      lpRestrictL b.geom.electromagnet_subset_conducting
        (lpRestrictL b.geom.conducting_subset_domain gDom) := Lp.ext <| by
    filter_upwards [lpRestrictL_apply_ae b.geom.electromagnet_subset_domain gDom,
      lpRestrictL_apply_ae b.geom.electromagnet_subset_conducting _,
      ae_mono (Measure.restrict_mono b.geom.electromagnet_subset_conducting le_rfl)
        (lpRestrictL_apply_ae b.geom.conducting_subset_domain gDom)] with _ h1 h2 h3
    rw [h1, h2, h3]
  have hgD : lpRestrictL b.geom.disk_subset_domain gDom =
      lpRestrictL b.geom.disk_subset_conducting
        (lpRestrictL b.geom.conducting_subset_domain gDom) := Lp.ext <| by
    filter_upwards [lpRestrictL_apply_ae b.geom.disk_subset_domain gDom,
      lpRestrictL_apply_ae b.geom.disk_subset_conducting _,
      ae_mono (Measure.restrict_mono b.geom.disk_subset_conducting le_rfl)
        (lpRestrictL_apply_ae b.geom.conducting_subset_domain gDom)] with _ h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [sol.em_constraint, sol.disk_current_eq] with t hem hjd
  have hrew : ∫ ξ in b.geom.domain, ⟪(totalCurrentDensity sol t) ξ, classicalGradReal ψ ξ⟫_ℝ =
      ⟪totalCurrentDensity sol t, gDom⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hg_memLp.coeFn_toLp.symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [hrew, totalCurrentDensity, inner_add_left,
    inner_lpExtendZeroL_left b.geom.measurableSet_electromagnet b.geom.electromagnet_subset_domain,
    inner_lpExtendZeroL_left b.geom.measurableSet_disk b.geom.disk_subset_domain,
    ← hem, hjd, hgEm, hgD, ← lpRestrictL_conductivitySqrt_electromagnet,
    ← lpRestrictL_conductivitySqrt_disk, add_comm, ← inner_conducting_eq_add b.geom, L2.inner_def]
  have hcond_congr : ∫ ξ in b.geom.conducting,
      ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp
          (FiniteDissipationSpace.currentL b (TauCeti.EvolutionSpace.value sol.mag t)) ξ,
        (lpRestrictL b.geom.conducting_subset_domain gDom) ξ⟫_ℝ =
      ∫ ξ in b.geom.conducting,
        ⟪lpMulMatrixL b.conductivitySqrt_posDef.memLp
            (FiniteDissipationSpace.currentL b (TauCeti.EvolutionSpace.value sol.mag t)) ξ,
          classicalGradReal ψ ξ⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [lpRestrictL_apply_ae b.geom.conducting_subset_domain gDom,
      ae_mono (Measure.restrict_mono b.geom.conducting_subset_domain le_rfl)
        hg_memLp.coeFn_toLp] with _ h1 h2; rw [h1, h2]
  rw [hcond_congr]
  exact integral_currentL_grad_eq_zero b (TauCeti.EvolutionSpace.value sol.mag t) ψ
    hψ_cd hψ_cs hψ_supp
end SpaceTimeFaradayAndConstraints

end Papers.arxiv_2608_05606
end
