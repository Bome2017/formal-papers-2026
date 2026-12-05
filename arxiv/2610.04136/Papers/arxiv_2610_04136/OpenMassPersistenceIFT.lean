module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.FourierMomentsMap

import Papers.arxiv_2610_04136.EvenPowerDesign
import Papers.arxiv_2610_04136.OpenMassPersistenceGauge
import Mathlib.Analysis.Complex.Isometry

/-!
# Parameterized IFT Persistence and Exhaustiveness for Circle Designs (`Theorem 1.11`)

Formalization of the open neighborhood persistence, strict convexity, and local uniqueness /
exhaustiveness parts of Theorem 1.11 from
`arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski), building on `Papers.arxiv_2610_04136.OpenMassPersistenceGauge`:

* `openMassPersistence_ift`: existence of an open equal-mass neighborhood $\mathcal{U}$, angle
  radius $\delta \in (0, \pi/2]$, open configuration neighborhood $W_{\mathrm{cfg}}$, and smooth
  family $\theta : \mathcal{U} \times (\phi_0 - \delta, \phi_0 + \delta) \to \mathbb{R}^{2(k+1)}$
  yielding collision-free, strictly convex central configurations for $\sigma = 2k$ and exhausting
  all weighted spherical $k$-designs in $W_{\mathrm{cfg}}$ up to unique $(t, u) \in I \times S^1$.

## Main declarations

* `Papers.arxiv_2610_04136.openMassPersistence_ift`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{thm:open-mass-persistence}`, `\label{sec:open-mass-persistence}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1, Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped Topology

/-! ### 1. Angular lift neighborhoods -/

section OpenMassPersistenceIFT

private def gAngle (k : ℕ) (φ₀ : ℝ) (j : Fin (2 * (k + 1)))
    (z : Fin (2 * (k + 1)) → ℂ) : ℂ :=
  z j * Complex.exp (-((baseTwoNgonAngles k φ₀ j : ℂ) * Complex.I))

private def liftAngle (k : ℕ) (φ₀ : ℝ) (j : Fin (2 * (k + 1)))
    (z : Fin (2 * (k + 1)) → ℂ) : ℝ :=
  Complex.arg (gAngle k φ₀ j z)

private def goodCircleSet (k : ℕ) (φ₀ ε : ℝ) : Set (Fin (2 * (k + 1)) → ℂ) :=
  ⋂ j : Fin (2 * (k + 1)), gAngle k φ₀ j ⁻¹' {w : ℂ | 0 < w.re ∧ |Complex.arg w| < ε}

private def tOfConfig (k : ℕ) (φ₀ : ℝ) (z : Fin (2 * (k + 1)) → ℂ) : ℝ :=
  φ₀ + liftAngle k φ₀ ⟨k + 1, by omega⟩ z - liftAngle k φ₀ ⟨0, by omega⟩ z

private lemma isOpen_goodCircleSet (k : ℕ) (φ₀ ε : ℝ) : IsOpen (goodCircleSet k φ₀ ε) := by
  have hSj : IsOpen {w : ℂ | 0 < w.re ∧ |Complex.arg w| < ε} := by
    rw [isOpen_iff_mem_nhds]; intro w hw
    exact Filter.inter_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw.1)
      ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hw.1))).preimage_mem_nhds
        ((isOpen_lt continuous_abs continuous_const).mem_nhds hw.2))
  exact isOpen_iInter_of_finite fun j ↦
    hSj.preimage ((continuous_apply j).mul continuous_const)

private lemma gAngle_base (k : ℕ) (φ₀ : ℝ) (j : Fin (2 * (k + 1))) :
    gAngle k φ₀ j (circleAngleConfig (baseTwoNgonAngles k φ₀)) = 1 := by
  dsimp only [gAngle]
  rw [circleAngleConfig_apply, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma mem_goodCircleSet_base (k : ℕ) (φ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    circleAngleConfig (baseTwoNgonAngles k φ₀) ∈ goodCircleSet k φ₀ ε :=
  Set.mem_iInter.mpr fun j ↦ by
    rw [Set.mem_preimage, gAngle_base]; exact ⟨by simp, by simpa using hε⟩

private lemma continuousOn_tOfConfig (k : ℕ) (φ₀ ε : ℝ) :
    ContinuousOn (tOfConfig k φ₀) (goodCircleSet k φ₀ ε) := fun z hz ↦ by
  have hcont (j : Fin (2 * (k + 1))) : ContinuousAt (liftAngle k φ₀ j) z :=
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
      (Or.inl (Set.mem_iInter.mp hz j).1))).comp
      ((continuous_apply j).mul continuous_const).continuousAt
  exact ((continuousAt_const.add (hcont ⟨k + 1, by omega⟩)).sub
    (hcont ⟨0, by omega⟩)).continuousWithinAt

private lemma tOfConfig_base (k : ℕ) (φ₀ : ℝ) :
    tOfConfig k φ₀ (circleAngleConfig (baseTwoNgonAngles k φ₀)) = φ₀ := by
  dsimp only [tOfConfig, liftAngle]
  rw [gAngle_base k φ₀ ⟨k + 1, by omega⟩, gAngle_base k φ₀ ⟨0, by omega⟩, Complex.arg_one]; ring

/-! ### 3. Pointwise centrality, exhaustiveness, and main IFT theorem -/

private lemma openMassPersistence_pointwise_aux {k : ℕ} (hk : 2 ≤ k) {φ₀ δ ε : ℝ}
    {U : Set (Fin (2 * (k + 1)) → ℝ)}
    {W_cfg : Set (Fin (2 * (k + 1)) → ℂ)}
    {θSol : (Fin (2 * (k + 1)) → ℝ) → ℝ → (Fin (2 * (k + 1)) → ℝ)}
    (hm_pos : ∀ m ∈ U, ∀ i : Fin (2 * (k + 1)), 0 < m i)
    (hθ_rel : ∀ m t, θSol m t ⟨k + 1, by omega⟩ = t)
    (hW_cfg_def : W_cfg = goodCircleSet k φ₀ ε ∩ tOfConfig k φ₀ ⁻¹' Set.Ioo (φ₀ - δ) (φ₀ + δ))
    (hG0_sub : ∀ m ∈ U, ∀ t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
      gaugedMomentMap k φ₀ m (θSol m t) = (0, 0) ∧
      IsCollisionFree (circleAngleConfig (θSol m t)) ∧
      circleAngleConfig (θSol m t) ∈ goodCircleSet k φ₀ ε ∧
      ∀ j, |θSol m t j - baseTwoNgonAngles k φ₀ j| < Real.pi / 2) :
    ∀ m ∈ U, ∀ t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
      θSol m t ⟨0, by omega⟩ = baseTwoNgonAngles k φ₀ ⟨0, by omega⟩ ∧
      θSol m t ⟨k + 1, by omega⟩ = t ∧
      circleAngleConfig (θSol m t) ∈ W_cfg ∧
      IsCollisionFree (circleAngleConfig (θSol m t)) ∧
      IsStrictlyConvexConfig (circleAngleConfig (θSol m t)) ∧
      IsWeightedSphericalDesign 1 k m (circleAngleConfig (θSol m t)) ∧
      IsHomogeneousCentralConfig (2 * k) m (circleAngleConfig (θSol m t)) := by
  intro m hm t ht
  obtain ⟨hG0, hcol, hB_mem, hang_lt⟩ := hG0_sub m hm t ht
  rw [gaugedMomentMap_apply, Prod.mk.injEq] at hG0
  have hgauge : θSol m t ⟨0, by omega⟩ = baseTwoNgonAngles k φ₀ ⟨0, by omega⟩ :=
    sub_eq_zero.mp hG0.2
  have hrel : θSol m t ⟨k + 1, by omega⟩ = t := hθ_rel m t
  have harg_eq (j : Fin (2 * (k + 1))) :
      liftAngle k φ₀ j (circleAngleConfig (θSol m t)) =
        θSol m t j - baseTwoNgonAngles k φ₀ j := by
    dsimp only [liftAngle, gAngle]
    rw [circleAngleConfig_apply, ← Complex.exp_add,
      show (θSol m t j : ℂ) * Complex.I + -((baseTwoNgonAngles k φ₀ j : ℂ) * Complex.I) =
        (((θSol m t j - baseTwoNgonAngles k φ₀ j : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hlt := abs_lt.mp (hang_lt j)
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hlt.1, Real.pi_pos],
      by linarith [hlt.2, Real.pi_pos]⟩
  have ht_eq : tOfConfig k φ₀ (circleAngleConfig (θSol m t)) = t := by
    dsimp only [tOfConfig]
    have hbase_rel : baseTwoNgonAngles k φ₀ ⟨k + 1, by omega⟩ = φ₀ := by
      simpa using baseTwoNgonAngles_apply_right k φ₀ ⟨0, by omega⟩
    rw [harg_eq ⟨k + 1, by omega⟩, harg_eq ⟨0, by omega⟩, hrel, hgauge, hbase_rel]; ring
  have hW_mem : circleAngleConfig (θSol m t) ∈ W_cfg := by
    rw [hW_cfg_def]; exact ⟨hB_mem, by rwa [Set.mem_preimage, ht_eq]⟩
  have hM_pos : 0 < totalMass m := by
    rw [totalMass_def]; exact Finset.sum_pos (fun i _ ↦ hm_pos m hm i) Finset.univ_nonempty
  have hdes : IsWeightedSphericalDesign 1 k m (circleAngleConfig (θSol m t)) :=
    (fourierMomentMap_eq_zero_iff k hM_pos (hm_pos m hm) (θSol m t)).mp hG0.1
  exact ⟨hgauge, hrel, hW_mem, hcol,
    isStrictlyConvexConfig_of_norm_eq_of_isCollisionFree Complex.finrank_real_complex
      (by omega : 3 ≤ 2 * (k + 1)) zero_lt_one (norm_circleAngleConfig _) hcol,
    hdes, isHomogeneousCentralConfig_iff.mpr
      ⟨-(1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ) * totalMass m,
        isHomogeneousCentralConfigWith_of_isWeightedSphericalDesign_circle
          (by omega : 1 ≤ k) hcol
          (weightedDesign_barycenter_eq_zero (by omega : 1 ≤ k) hdes) hdes⟩⟩

private lemma openMassPersistence_exhaust_aux {k : ℕ} (hk : 2 ≤ k) {φ₀ δ η : ℝ}
    (hη_pos : 0 < η) (hδ_le_pi : δ ≤ Real.pi)
    {U : Set (Fin (2 * (k + 1)) → ℝ)}
    {W_cfg : Set (Fin (2 * (k + 1)) → ℂ)}
    {θSol : (Fin (2 * (k + 1)) → ℝ) → ℝ → (Fin (2 * (k + 1)) → ℝ)}
    (hm_pos : ∀ m ∈ U, ∀ i : Fin (2 * (k + 1)), 0 < m i)
    (hW_cfg_def :
      W_cfg = goodCircleSet k φ₀ (min η (Real.pi / 2) / 3) ∩
        tOfConfig k φ₀ ⁻¹' Set.Ioo (φ₀ - δ) (φ₀ + δ))
    (huniq : ∀ m ∈ U, ∀ θ ∈ Metric.ball (baseTwoNgonAngles k φ₀) η,
      gaugedMomentMap k φ₀ m θ = (0, 0) → θSol m (θ ⟨k + 1, by omega⟩) = θ)
    (hpointwise : ∀ m ∈ U, ∀ t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
      θSol m t ⟨0, by omega⟩ = baseTwoNgonAngles k φ₀ ⟨0, by omega⟩ ∧
      θSol m t ⟨k + 1, by omega⟩ = t ∧
      circleAngleConfig (θSol m t) ∈ W_cfg ∧
      IsCollisionFree (circleAngleConfig (θSol m t)) ∧
      IsStrictlyConvexConfig (circleAngleConfig (θSol m t)) ∧
      IsWeightedSphericalDesign 1 k m (circleAngleConfig (θSol m t)) ∧
      IsHomogeneousCentralConfig (2 * k) m (circleAngleConfig (θSol m t))) :
    ∀ m ∈ U, ∀ z ∈ W_cfg, IsWeightedSphericalDesign 1 k m z →
      (∃ t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∃ u : Circle,
        ∀ j : Fin (2 * (k + 1)), z j = (u : ℂ) * circleAngleConfig (θSol m t) j) ∧
      (∀ t₁ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∀ u₁ : Circle,
        (∀ j, z j = (u₁ : ℂ) * circleAngleConfig (θSol m t₁) j) →
        ∀ t₂ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∀ u₂ : Circle,
          (∀ j, z j = (u₂ : ℂ) * circleAngleConfig (θSol m t₂) j) →
          t₁ = t₂ ∧ u₁ = u₂) ∧
      IsCollisionFree z ∧ IsStrictlyConvexConfig z ∧ IsHomogeneousCentralConfig (2 * k) m z := by
  intro m hm z hzW hdes_z
  rw [hW_cfg_def] at hzW
  rcases hzW with ⟨hz_B, htOf_Ioo⟩
  rcases isWeightedSphericalDesign_iff.mp hdes_z with ⟨_, hM_pos, _, hz_norm, _⟩
  let θ₀ := baseTwoNgonAngles k φ₀
  let δθ : Fin (2 * (k + 1)) → ℝ := fun j ↦ liftAngle k φ₀ j z
  let τ : ℝ := δθ ⟨0, by omega⟩
  let θ' : Fin (2 * (k + 1)) → ℝ := fun j ↦ θ₀ j + δθ j - τ
  have hθ'_0 : θ' ⟨0, by omega⟩ = θ₀ ⟨0, by omega⟩ := by dsimp only [θ', τ]; ring
  have hθ'_rel : θ' ⟨k + 1, by omega⟩ = tOfConfig k φ₀ z := by
    dsimp only [θ', δθ, τ, tOfConfig, θ₀]
    have hbase_rel : baseTwoNgonAngles k φ₀ ⟨k + 1, by omega⟩ = φ₀ := by
      simpa using baseTwoNgonAngles_apply_right k φ₀ ⟨0, by omega⟩
    rw [hbase_rel]
  have hθ'_ball : θ' ∈ Metric.ball θ₀ η := by
    rw [Metric.mem_ball, dist_pi_lt_iff hη_pos]; intro j
    have hj : |δθ j| < min η (Real.pi / 2) / 3 := (Set.mem_iInter.mp hz_B j).2
    have h0 : |τ| < min η (Real.pi / 2) / 3 := (Set.mem_iInter.mp hz_B ⟨0, by omega⟩).2
    rw [Real.dist_eq, show θ' j - θ₀ j = δθ j - τ by dsimp only [θ']; ring]
    calc |δθ j - τ| ≤ |δθ j| + |τ| := abs_sub _ _
      _ < min η (Real.pi / 2) / 3 + min η (Real.pi / 2) / 3 := add_lt_add hj h0
      _ ≤ η := by linarith [min_le_left η (Real.pi / 2)]
  let u : Circle :=
    ⟨Complex.exp ((τ : ℂ) * Complex.I),
      mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I τ)⟩
  have hz_eq_rot (j : Fin (2 * (k + 1))) : z j = (u : ℂ) * circleAngleConfig θ' j := by
    have hgn : ‖gAngle k φ₀ j z‖ = 1 := by
      dsimp only [gAngle]
      rw [norm_mul, hz_norm j,
        show -((θ₀ j : ℂ) * Complex.I) = (((-θ₀ j : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hg_exp : Complex.exp ((δθ j : ℂ) * Complex.I) = gAngle k φ₀ j z := by
      simpa [hgn, δθ, liftAngle] using Complex.norm_mul_exp_arg_mul_I (gAngle k φ₀ j z)
    have hz_mul : z j = gAngle k φ₀ j z * Complex.exp ((θ₀ j : ℂ) * Complex.I) := by
      dsimp only [gAngle]
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [hz_mul, ← hg_exp, circleAngleConfig_apply]
    change _ = Complex.exp ((τ : ℂ) * Complex.I) * Complex.exp ((θ' j : ℂ) * Complex.I)
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [θ']; push_cast; ring
  have hrot_cfg : circleAngleConfig θ' = (rotation u⁻¹) ∘ z := by
    ext j; change circleAngleConfig θ' j = (u⁻¹ : Circle) * z j
    rw [hz_eq_rot j, ← mul_assoc, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero u), one_mul]
  have hdes' : IsWeightedSphericalDesign 1 k m (circleAngleConfig θ') := by
    rw [hrot_cfg]; exact IsWeightedSphericalDesign.linearIsometryEquiv hdes_z (rotation u⁻¹)
  have hG0' : gaugedMomentMap k φ₀ m θ' = (0, 0) := by
    rw [gaugedMomentMap_apply,
      (fourierMomentMap_eq_zero_iff k hM_pos (hm_pos m hm) θ').mpr hdes', hθ'_0, sub_self]
  have hθ'_sol : θSol m (tOfConfig k φ₀ z) = θ' := by
    have heq := huniq m hm θ' hθ'_ball hG0'; rwa [hθ'_rel] at heq
  have hex_t : ∃ t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∃ u : Circle,
      ∀ j : Fin (2 * (k + 1)), z j = (u : ℂ) * circleAngleConfig (θSol m t) j :=
    ⟨tOfConfig k φ₀ z, htOf_Ioo, u, fun j ↦ by rw [hθ'_sol]; exact hz_eq_rot j⟩
  have huniq_tu : ∀ t₁ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∀ u₁ : Circle,
      (∀ j, z j = (u₁ : ℂ) * circleAngleConfig (θSol m t₁) j) →
      ∀ t₂ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∀ u₂ : Circle,
        (∀ j, z j = (u₂ : ℂ) * circleAngleConfig (θSol m t₂) j) →
        t₁ = t₂ ∧ u₁ = u₂ := by
    intro t₁ ht₁ u₁ h₁ t₂ ht₂ u₂ h₂
    have hg₁ := (hpointwise m hm t₁ ht₁).1
    have hg₂ := (hpointwise m hm t₂ ht₂).1
    have hr₁ := (hpointwise m hm t₁ ht₁).2.1
    have hr₂ := (hpointwise m hm t₂ ht₂).2.1
    have h0eq : (u₁ : ℂ) * circleAngleConfig (θSol m t₁) ⟨0, by omega⟩ =
        (u₂ : ℂ) * circleAngleConfig (θSol m t₂) ⟨0, by omega⟩ := (h₁ _).symm.trans (h₂ _)
    rw [circleAngleConfig_apply, circleAngleConfig_apply, hg₁, hg₂] at h0eq
    have hu_eq : u₁ = u₂ := Subtype.ext (mul_right_cancel₀ (Complex.exp_ne_zero _) h0eq)
    have hk1 : (u₁ : ℂ) * circleAngleConfig (θSol m t₁) ⟨k + 1, by omega⟩ =
        (u₂ : ℂ) * circleAngleConfig (θSol m t₂) ⟨k + 1, by omega⟩ := (h₁ _).symm.trans (h₂ _)
    rw [hu_eq, circleAngleConfig_apply, circleAngleConfig_apply, hr₁, hr₂] at hk1
    exact ⟨exp_imag_injOn_Ioo hδ_le_pi ht₁ ht₂ (mul_left_cancel₀ (Circle.coe_ne_zero u₂) hk1),
      hu_eq⟩
  obtain ⟨t, ht, u₀, hzu⟩ := hex_t
  have hcol_t := (hpointwise m hm t ht).2.2.2.1
  have hcol_z : IsCollisionFree z := isCollisionFree_iff.mpr fun i j hij heq ↦ by
    rw [hzu i, hzu j] at heq
    exact (isCollisionFree_iff.mp hcol_t) i j hij (mul_left_cancel₀ (Circle.coe_ne_zero u₀) heq)
  exact ⟨⟨t, ht, u₀, hzu⟩, huniq_tu, hcol_z,
    isStrictlyConvexConfig_of_norm_eq_of_isCollisionFree Complex.finrank_real_complex
      (by omega : 3 ≤ 2 * (k + 1)) zero_lt_one hz_norm hcol_z,
    isHomogeneousCentralConfig_iff.mpr
      ⟨-(1 / 2 : ℝ) * (Nat.choose (2 * k) k : ℝ) * totalMass m,
        isHomogeneousCentralConfigWith_of_isWeightedSphericalDesign_circle
          (by omega : 1 ≤ k) hcol_z
          (weightedDesign_barycenter_eq_zero (by omega : 1 ≤ k) hdes_z) hdes_z⟩⟩

/-- **Theorem 1.11 (`\label{thm:open-mass-persistence}`, IFT persistence and exhaustiveness)**:
fix $k \ge 2$ and $\phi_0 \in \mathbb{R}$ such that $X_{\phi_0}^{(k)}$ is collision-free
($e^{i(k+1)\phi_0} \ne 1$). Then there exist an open neighborhood $\mathcal{U}$ of $m^0 =
(1,\dots,1)$,
a radius $\delta \in (0, \pi/2]$, an open configuration neighborhood $W_{\mathrm{cfg}}$ of
$X_{\phi_0}^{(k)}$, and a smooth family $\theta : \mathcal{U} \times (\phi_0 - \delta, \phi_0 +
\delta) \to \mathbb{R}^{2(k+1)}$ anchored at $\theta(m^0, \phi_0) = \theta^0$ yielding
collision-free, strictly convex weighted $k$-design central configurations for $\sigma = 2k$ and
exhausting all weighted $k$-designs in $W_{\mathrm{cfg}}$ up to unique $(t, u) \in (\phi_0 - \delta,
\phi_0 + \delta) \times S^1$. -/
theorem openMassPersistence_ift {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    ∃ (U : Set (Fin (2 * (k + 1)) → ℝ)) (δ : ℝ)
      (W_cfg : Set (Fin (2 * (k + 1)) → ℂ))
      (θSol : (Fin (2 * (k + 1)) → ℝ) → ℝ → (Fin (2 * (k + 1)) → ℝ)),
      IsOpen U ∧ equalMassVec k ∈ U ∧ 0 < δ ∧ δ ≤ Real.pi / 2 ∧
      IsOpen W_cfg ∧ circleAngleConfig (baseTwoNgonAngles k φ₀) ∈ W_cfg ∧
      ContDiffOn ℝ ⊤ (fun p : (Fin (2 * (k + 1)) → ℝ) × ℝ ↦ θSol p.1 p.2)
        (U ×ˢ Set.Ioo (φ₀ - δ) (φ₀ + δ)) ∧
      (∀ m ∈ U, ∀ i : Fin (2 * (k + 1)), 0 < m i) ∧
      θSol (equalMassVec k) φ₀ = baseTwoNgonAngles k φ₀ ∧
      (∀ m ∈ U, ∀ t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
        θSol m t ⟨0, by omega⟩ = baseTwoNgonAngles k φ₀ ⟨0, by omega⟩ ∧
        θSol m t ⟨k + 1, by omega⟩ = t ∧
        circleAngleConfig (θSol m t) ∈ W_cfg ∧
        IsCollisionFree (circleAngleConfig (θSol m t)) ∧
        IsStrictlyConvexConfig (circleAngleConfig (θSol m t)) ∧
        IsWeightedSphericalDesign 1 k m (circleAngleConfig (θSol m t)) ∧
        IsHomogeneousCentralConfig (2 * k) m (circleAngleConfig (θSol m t))) ∧
      (∀ m ∈ U, ∀ z ∈ W_cfg, IsWeightedSphericalDesign 1 k m z →
        (∃ t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∃ u : Circle,
          ∀ j : Fin (2 * (k + 1)), z j = (u : ℂ) * circleAngleConfig (θSol m t) j) ∧
        (∀ t₁ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∀ u₁ : Circle,
          (∀ j, z j = (u₁ : ℂ) * circleAngleConfig (θSol m t₁) j) →
          ∀ t₂ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∀ u₂ : Circle,
            (∀ j, z j = (u₂ : ℂ) * circleAngleConfig (θSol m t₂) j) →
            t₁ = t₂ ∧ u₁ = u₂) ∧
        IsCollisionFree z ∧
        IsStrictlyConvexConfig z ∧
        IsHomogeneousCentralConfig (2 * k) m z) := by
  let m₀ := equalMassVec k
  let θ₀ := baseTwoNgonAngles k φ₀
  obtain ⟨W₀, θSol, hW₀_open, hm₀φ₀_W₀, hθ_cd_W₀, hθ_self, hθ_rel, heq_nhds, huniq_prod⟩ :=
    gaugedMomentMap_local_sol hk hexp
  obtain ⟨U_u, hU_u_nhds, W_θ, hW_θ_nhds, hUW_u⟩ := mem_nhds_prod_iff.mp huniq_prod
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp hW_θ_nhds
  let ε_θ : ℝ := min η (Real.pi / 2) / 3
  have hε_pos : 0 < ε_θ := by positivity
  let S_free : Set (Fin (2 * (k + 1)) → ℂ) :=
    ⋂ (i : Fin (2 * (k + 1))) (j : Fin (2 * (k + 1))) (_ : i ≠ j),
      {q : Fin (2 * (k + 1)) → ℂ | q i ≠ q j}
  have hS_free_open : IsOpen S_free :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have hS_free_mem : circleAngleConfig (θSol m₀ φ₀) ∈ S_free := by
    rw [hθ_self]
    have hcol0 := isCollisionFree_iff.mp
      ((isCollisionFree_circleAngleConfig_baseTwoNgonAngles_iff k φ₀).mpr hexp)
    simp only [S_free, Set.mem_iInter, Set.mem_ofPred_eq]; exact fun i j hij ↦ @hcol0 i j hij
  have hcfg_cont : Continuous (circleAngleConfig (N := 2 * (k + 1))) :=
    continuous_pi fun j ↦ Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)
  have hθ_cont_at : ContinuousAt (fun p : (Fin (2 * (k + 1)) → ℝ) × ℝ ↦ θSol p.1 p.2) (m₀, φ₀) :=
    hθ_cd_W₀.continuousOn.continuousAt (hW₀_open.mem_nhds hm₀φ₀_W₀)
  have hcol_nhds :
      {p : (Fin (2 * (k + 1)) → ℝ) × ℝ | IsCollisionFree (circleAngleConfig (θSol p.1 p.2))} ∈
        𝓝 (m₀, φ₀) := by
    have hpre := (hcfg_cont.continuousAt.comp hθ_cont_at).preimage_mem_nhds
      (hS_free_open.mem_nhds hS_free_mem)
    refine Filter.mem_of_superset hpre fun p hp ↦ ?_
    rw [Set.mem_ofPred_eq, isCollisionFree_iff]
    simp only [S_free, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq] at hp
    exact fun i j hij ↦ hp i j hij
  have hB_nhds :
      {p : (Fin (2 * (k + 1)) → ℝ) × ℝ |
          circleAngleConfig (θSol p.1 p.2) ∈ goodCircleSet k φ₀ ε_θ} ∈ 𝓝 (m₀, φ₀) :=
    (hcfg_cont.continuousAt.comp hθ_cont_at).preimage_mem_nhds
      (by dsimp only [Function.comp_apply]; rw [hθ_self]
          exact (isOpen_goodCircleSet k φ₀ ε_θ).mem_nhds (mem_goodCircleSet_base k φ₀ hε_pos))
  have hang_nhds :
      {p : (Fin (2 * (k + 1)) → ℝ) × ℝ | ∀ j, |θSol p.1 p.2 j - θ₀ j| < Real.pi / 2} ∈
        𝓝 (m₀, φ₀) := by
    have hpre := hθ_cont_at.preimage_mem_nhds
      ((Metric.isOpen_ball (x := θ₀) (ε := Real.pi / 2)).mem_nhds
        (by rw [hθ_self]; exact Metric.mem_ball_self (by positivity)))
    refine Filter.mem_of_superset hpre fun p hp j ↦ ?_
    have hlt := (dist_pi_lt_iff (by positivity : 0 < Real.pi / 2)).mp hp j
    rwa [Real.dist_eq] at hlt
  obtain ⟨U₁, hU₁_nhds, V₁, hV₁_nhds, hUV₁⟩ := mem_nhds_prod_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hW₀_open.mem_nhds hm₀φ₀_W₀) heq_nhds)
      (Filter.inter_mem hcol_nhds (Filter.inter_mem hB_nhds hang_nhds)))
  let U_pos : Set (Fin (2 * (k + 1)) → ℝ) :=
    ⋂ i : Fin (2 * (k + 1)), (fun m : Fin (2 * (k + 1)) → ℝ ↦ m i) ⁻¹' Set.Ioi 0
  let U : Set (Fin (2 * (k + 1)) → ℝ) := interior U₁ ∩ interior U_u ∩ U_pos
  have hU_open : IsOpen U := (isOpen_interior.inter isOpen_interior).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i))
  have hm₀U : m₀ ∈ U :=
    ⟨⟨mem_interior_iff_mem_nhds.mpr hU₁_nhds, mem_interior_iff_mem_nhds.mpr hU_u_nhds⟩, by
      simp only [U_pos, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, m₀, equalMassVec_apply]
      exact fun _ ↦ zero_lt_one⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior φ₀ (mem_interior_iff_mem_nhds.mpr hV₁_nhds)
  let δ : ℝ := min δ₁ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hδ_le_half_pi : δ ≤ Real.pi / 2 := min_le_right _ _
  have hδ_le_pi : δ ≤ Real.pi := hδ_le_half_pi.trans (by linarith [Real.pi_pos])
  let W_cfg : Set (Fin (2 * (k + 1)) → ℂ) :=
    goodCircleSet k φ₀ ε_θ ∩ tOfConfig k φ₀ ⁻¹' Set.Ioo (φ₀ - δ) (φ₀ + δ)
  have hW_cfg_open : IsOpen W_cfg := by
    rw [isOpen_iff_mem_nhds]; intro z hz
    exact Filter.inter_mem ((isOpen_goodCircleSet k φ₀ ε_θ).mem_nhds hz.1)
      (((continuousOn_tOfConfig k φ₀ ε_θ z hz.1).continuousAt
        ((isOpen_goodCircleSet k φ₀ ε_θ).mem_nhds hz.1)).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hz.2))
  have hz₀_W_cfg : circleAngleConfig θ₀ ∈ W_cfg :=
    ⟨mem_goodCircleSet_base k φ₀ hε_pos, by
      rw [Set.mem_preimage, tOfConfig_base]; exact ⟨by linarith, by linarith⟩⟩
  have hprod_sub : U ×ˢ Set.Ioo (φ₀ - δ) (φ₀ + δ) ⊆
      W₀ ∩ {p | gaugedMomentMap k φ₀ p.1 (θSol p.1 p.2) = (0, 0)} ∩
        ({p | IsCollisionFree (circleAngleConfig (θSol p.1 p.2))} ∩
          ({p | circleAngleConfig (θSol p.1 p.2) ∈ goodCircleSet k φ₀ ε_θ} ∩
            {p | ∀ j, |θSol p.1 p.2 j - θ₀ j| < Real.pi / 2})) := by
    rintro ⟨m, t⟩ ⟨hm, ht⟩; rw [← Real.ball_eq_Ioo] at ht
    exact hUV₁ (Set.mk_mem_prod (interior_subset hm.1.1)
      (interior_subset (hδ₁_ball (Metric.ball_subset_ball (min_le_left _ _) ht))))
  have hm_pos : ∀ m ∈ U, ∀ i : Fin (2 * (k + 1)), 0 < m i := fun m hm i ↦ by
    have hi := hm.2; simp only [U_pos, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi] at hi
    exact hi i
  have hpointwise := openMassPersistence_pointwise_aux hk hm_pos hθ_rel rfl
    (fun m hm t ht ↦ by
      have hmem := hprod_sub (Set.mk_mem_prod hm ht)
      exact ⟨hmem.1.2, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩)
  have hexhaust := openMassPersistence_exhaust_aux hk hη_pos hδ_le_pi hm_pos rfl
    (fun m hm θ hθ hG0 ↦ (hUW_u (Set.mk_mem_prod (interior_subset hm.1.2) (hη_ball hθ))).mp hG0)
    hpointwise
  exact ⟨U, δ, W_cfg, θSol, hU_open, hm₀U, hδ_pos, hδ_le_half_pi, hW_cfg_open, hz₀_W_cfg,
    hθ_cd_W₀.mono (fun p hp ↦ (hprod_sub hp).1.1), hm_pos, hθ_self, hpointwise, hexhaust⟩

end OpenMassPersistenceIFT

end Papers.arxiv_2610_04136
