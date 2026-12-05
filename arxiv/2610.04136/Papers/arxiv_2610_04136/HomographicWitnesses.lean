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

public import Papers.arxiv_2610_04136.HomographicReduction
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Radial ODE Existence and Non-Vacuity Witnesses for Proposition 2.1

Intended-domain non-vacuity witnesses for Section 2 of `arXiv:2610.04136v1` (*Continuous
Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski):

1. **Local radial ODE existence (`Dynamics.exists_local_radial_ode_solution`)**: via
   Picard-Lindelöf (`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`),
   any initial data $(t_0, \rho_0, v_0)$ with $\rho_0 > 0$ and any parameters
   $\kappa, \sigma, \lambda, h \in \mathbb{R}$ admit a positive $C^2$ solution $\rho$ of
   $\ddot\rho - h^2/\rho^3 = \kappa\lambda\rho^{\sigma - 1}$ on an open interval
   $(t_0 - \varepsilon, t_0 + \varepsilon)$.
2. **Attractive odd-dimensional homothetic witness
   (`Dynamics.exists_attractive_oddDim_homothetic_witness`)**: for every $\sigma \in \mathbb{R}$
   and $\kappa > 0$, the unit-mass regular tetrahedron in $\mathbb{R}^3$ ($\dim = 3$ odd,
   $\lambda < 0$, $\kappa\lambda < 0$) admits a positive $C^2$ local homothetic homographic
   solution on $(-\varepsilon, \varepsilon)$ jointly satisfying all hypotheses of
   `central_homographic_reduction`, `homothetic_branch_of_h_eq_zero`, `homothetic_of_odd_finrank`,
   `reducedEnergy_const` ($\sigma \ne 0$), and `reducedEnergy_log_const` ($\sigma = 0$).

## Main declarations

* `Papers.arxiv_2610_04136.Dynamics.exists_local_radial_ode_solution`,
  `Papers.arxiv_2610_04136.Dynamics.exists_attractive_oddDim_homothetic_witness`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset Set EuclideanGeometry
open _root_.Dynamics
open scoped RealInnerProductSpace Topology

namespace Dynamics

section NonVacuityWitnesses

/-- Local existence of positive $C^2$ solutions to the reduced radial ODE
$\ddot\rho - h^2/\rho^3 = \kappa\lambda \rho^{\sigma - 1}$ on an open interval
$(t_0 - \varepsilon, t_0 + \varepsilon)$ around any initial time $t_0 \in \mathbb{R}$, positive
radius $\rho_0 > 0$, and initial radial velocity $v_0 \in \mathbb{R}$, via Picard-Lindelöf. -/
theorem exists_local_radial_ode_solution (κ σ lam h t₀ ρ₀ v₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ (ε : ℝ) (ρ : ℝ → ℝ),
      0 < ε ∧ ρ t₀ = ρ₀ ∧ deriv ρ t₀ = v₀ ∧
      ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
        0 < ρ t ∧
        HasDerivAt ρ (deriv ρ t) t ∧
        HasDerivAt (fun s ↦ deriv ρ s) (deriv (deriv ρ) t) t ∧
        deriv (deriv ρ) t - h ^ 2 / ρ t ^ 3 = κ * lam * ρ t ^ (σ - 1) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, h ^ 2 / p.1 ^ 3 + κ * lam * p.1 ^ (σ - 1))
  have hf : ContDiffAt ℝ 1 f (ρ₀, v₀) :=
    contDiffAt_snd.prodMk
      (((contDiffAt_const (c := h ^ 2)).div (contDiffAt_fst.pow 3) (pow_ne_zero 3 hρ₀.ne')).add
        ((contDiffAt_const (c := κ * lam)).mul (contDiffAt_fst.rpow_const_of_ne hρ₀.ne')))
  obtain ⟨α, hα0, ε₁, hε₁, hα⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hcont : ContinuousAt (fun t ↦ (α t).1) t₀ :=
    continuous_fst.continuousAt.comp (hα t₀ ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Ioi_mem_nhds (by simpa [hα0] using hρ₀)))
  let ε : ℝ := min ε₁ δ
  have hε : 0 < ε := lt_min hε₁ hδ
  let ρ : ℝ → ℝ := fun t ↦ (α t).1
  let v : ℝ → ℝ := fun t ↦ (α t).2
  have hsub : ∀ {t : ℝ}, t ∈ Set.Ioo (t₀ - ε) (t₀ + ε) → t ∈ Set.Ioo (t₀ - ε₁) (t₀ + ε₁) :=
    fun ht ↦ ⟨by linarith [ht.1, min_le_left ε₁ δ], by linarith [ht.2, min_le_left ε₁ δ]⟩
  have hρ_d : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasDerivAt ρ (v t) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα t (hsub ht))
  have hv_d : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
      HasDerivAt v (h ^ 2 / ρ t ^ 3 + κ * lam * ρ t ^ (σ - 1)) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα t (hsub ht))
  have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, ρ, hε, congr_arg Prod.fst hα0,
    by rw [(hρ_d t₀ ht₀_mem).deriv]; exact congr_arg Prod.snd hα0, fun t ht ↦ ?_⟩
  have hρ_pos : 0 < ρ t := hpos (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_right ε₁ δ])
  have hρ2_raw : HasDerivAt (fun s ↦ deriv ρ s)
      (h ^ 2 / ρ t ^ 3 + κ * lam * ρ t ^ (σ - 1)) t :=
    (hv_d t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hρ_d s hs).deriv)
  exact ⟨hρ_pos, (hρ_d t ht).congr_deriv (hρ_d t ht).deriv.symm,
    hρ2_raw.congr_deriv hρ2_raw.deriv.symm, by rw [hρ2_raw.deriv]; ring⟩

private def regularTetrahedron : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 1, 1]
  | 1 => WithLp.toLp 2 ![1, -1, -1]
  | 2 => WithLp.toLp 2 ![-1, 1, -1]
  | 3 => WithLp.toLp 2 ![-1, -1, 1]

private theorem regularTetrahedron_sum : ∑ i : Fin 4, regularTetrahedron i = 0 := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_four, regularTetrahedron]

private theorem regularTetrahedron_barycenter :
    barycenter (fun _ : Fin 4 ↦ (1 : ℝ)) regularTetrahedron = 0 := by
  rw [barycenter_def]; simp [regularTetrahedron_sum]

private theorem regularTetrahedron_norm_sub {i j : Fin 4} (hij : i ≠ j) :
    ‖regularTetrahedron i - regularTetrahedron j‖ = Real.sqrt 8 := by
  rw [EuclideanSpace.norm_eq]; congr 1
  fin_cases i <;> fin_cases j <;>
    first | contradiction | (simp [regularTetrahedron, Fin.sum_univ_three]; norm_num)

private theorem regularTetrahedron_centralConfig (σ : ℝ) :
    IsHomogeneousCentralConfigWith σ (fun _ : Fin 4 ↦ (1 : ℝ)) regularTetrahedron
      (-4 * Real.sqrt 8 ^ (σ - 2)) := by
  rw [isHomogeneousCentralConfigWith_iff, isCollisionFree_iff]
  refine ⟨fun i j hij hEq ↦ ?_, fun i ↦ ?_⟩
  · have h := regularTetrahedron_norm_sub hij
    rw [hEq, sub_self, norm_zero] at h
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne h
  · rw [regularTetrahedron_barycenter, sub_zero, homogeneousAccel_apply]
    have hsum : ∑ j ∈ Finset.univ.erase i,
        ((1 : ℝ) * ‖regularTetrahedron j - regularTetrahedron i‖ ^ (σ - 2)) •
          (regularTetrahedron j - regularTetrahedron i) =
        (Real.sqrt 8 ^ (σ - 2)) • ∑ j ∈ Finset.univ.erase i,
          (regularTetrahedron j - regularTetrahedron i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [one_mul, regularTetrahedron_norm_sub (Finset.mem_erase.mp hj).1]
    have hdiff : ∑ j ∈ Finset.univ.erase i, (regularTetrahedron j - regularTetrahedron i) =
        (-4 : ℝ) • regularTetrahedron i := by
      have h1 : ∑ j ∈ Finset.univ.erase i, (regularTetrahedron j - regularTetrahedron i) =
          ∑ j : Fin 4, (regularTetrahedron j - regularTetrahedron i) := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), sub_self, add_zero]
      rw [h1, Finset.sum_sub_distrib, regularTetrahedron_sum, zero_sub, Fin.sum_univ_four]
      module
    rw [hsum, hdiff, smul_smul]; ring_nf

private theorem regularTetrahedron_span :
    Submodule.span ℝ (Set.range regularTetrahedron) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro v
  have hm : ∀ i : Fin 4, regularTetrahedron i ∈ Submodule.span ℝ (Set.range regularTetrahedron) :=
    fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  have hv : v = ((v 0 + v 1 + v 2) / 2) • regularTetrahedron 0 +
      (v 0 / 2) • regularTetrahedron 1 + (v 1 / 2) • regularTetrahedron 2 +
      (v 2 / 2) • regularTetrahedron 3 := by
    ext k; fin_cases k <;> simp [regularTetrahedron] <;> ring
  rw [hv]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
    (Submodule.smul_mem _ _ (hm 2))) (Submodule.smul_mem _ _ (hm 3))

/-- Intended-domain non-vacuity witness for Proposition 2.1 in the attractive odd-dimensional
homothetic regime: for any exponent $\sigma \in \mathbb{R}$ and attractive coupling $\kappa > 0$,
the unit-mass regular tetrahedron in $\mathbb{R}^3$ ($\dim = 3$ odd) has central multiplier
$\lambda < 0$ ($\kappa\lambda < 0$) and admits a local positive $C^2$ homothetic homographic
solution on an open convex interval $I = (-\varepsilon, \varepsilon)$ jointly satisfying all
hypotheses of `central_homographic_reduction`, `homothetic_branch_of_h_eq_zero`,
`homothetic_of_odd_finrank`, `reducedEnergy_const` ($\sigma \ne 0$), and
`reducedEnergy_log_const` ($\sigma = 0$). -/
theorem exists_attractive_oddDim_homothetic_witness (σ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (I : Set ℝ) (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
      (ρ : ℝ → ℝ) (R : ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))),
      IsOpen I ∧ Convex ℝ I ∧ (0 : ℝ) ∈ I ∧
      Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i, 0 < m i) ∧ barycenter m q = 0 ∧ lam < 0 ∧ κ * lam < 0 ∧
      IsHomogeneousCentralConfigWith σ m q lam ∧
      Submodule.span ℝ (Set.range q) = ⊤ ∧
      (∀ t ∈ I, 0 < ρ t) ∧
      (∀ t ∈ I, HasDerivAt ρ (deriv ρ t) t) ∧
      (∀ t ∈ I, HasDerivAt (fun s ↦ deriv ρ s) (deriv (deriv ρ) t) t) ∧
      (∀ t ∈ I, IsOrthogonalOp (R t : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3))) ∧
      (∀ t ∈ I, HasDerivAt R (deriv R t) t) ∧
      (∀ t ∈ I, HasDerivAt (fun s ↦ deriv R s) (deriv (deriv R) t) t) ∧
      IsHomogeneousSolution I κ σ m (fun i t ↦ ρ t • R t (q i)) ∧
      (∀ t ∈ I, deriv (deriv ρ) t - (0 : ℝ) ^ 2 / ρ t ^ 3 = κ * lam * ρ t ^ (σ - 1)) := by
  let m : Fin 4 → ℝ := fun _ ↦ 1
  let lam : ℝ := -4 * Real.sqrt 8 ^ (σ - 2)
  have hlam : lam < 0 := by
    have hpos : 0 < Real.sqrt 8 ^ (σ - 2) :=
      Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by norm_num)) _
    dsimp only [lam]; linarith
  obtain ⟨ε, ρ, hε, _, _, hρ⟩ := exists_local_radial_ode_solution κ σ lam 0 0 1 0 one_pos
  let I : Set ℝ := Set.Ioo (-ε) ε
  have hI_eq : I = Set.Ioo (0 - ε) (0 + ε) := by simp [I]
  have hρI : ∀ t ∈ I, 0 < ρ t ∧ HasDerivAt ρ (deriv ρ t) t ∧
      HasDerivAt (fun s ↦ deriv ρ s) (deriv (deriv ρ) t) t ∧
      deriv (deriv ρ) t - (0 : ℝ) ^ 2 / ρ t ^ 3 = κ * lam * ρ t ^ (σ - 1) :=
    fun t ht ↦ hρ t (hI_eq ▸ ht)
  let R : ℝ → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  have hR_d0 : ∀ t : ℝ, HasDerivAt R 0 t := fun t ↦ hasDerivAt_const t _
  have hR_deriv : deriv R = fun _ ↦ 0 := funext fun t ↦ (hR_d0 t).deriv
  have hR1 : ∀ t ∈ I, HasDerivAt R (deriv R t) t := fun t _ ↦ by rw [hR_deriv]; exact hR_d0 t
  have hR2 : ∀ t ∈ I, HasDerivAt (fun s ↦ deriv R s) (deriv (deriv R) t) t := fun t _ ↦ by
    rw [hR_deriv]; simpa [deriv_const] using hasDerivAt_const t (0 : _ →L[ℝ] _)
  have hR_orth : ∀ t ∈ I,
      IsOrthogonalOp (R t : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun _ _ ↦ isOrthogonalOp_iff.mpr fun _ _ ↦ rfl
  have hsol_raw := (central_homographic_reduction (I := I) (by norm_num : 2 ≤ 4) isOpen_Ioo
    (convex_Ioo (-ε) ε) regularTetrahedron_barycenter (regularTetrahedron_centralConfig σ)
    regularTetrahedron_span 0 0 (fun t ht ↦ (hρI t ht).1) (fun t ht ↦ (hρI t ht).2.1)
    (fun t ht ↦ (hρI t ht).2.2.1) hR_orth hR1 hR2).mpr
    ⟨0, 0, by simp [isSkewSymmetricLinearMap_iff], le_rfl, by simp,
      fun t _ ↦ by simp [hR_deriv], fun t ht ↦ (hρI t ht).2.2.2⟩
  have hsol : IsHomogeneousSolution I κ σ m (fun i t ↦ ρ t • R t (regularTetrahedron i)) := by
    simpa only [smul_zero, zero_add] using hsol_raw
  exact ⟨I, m, regularTetrahedron, lam, ρ, R, isOpen_Ioo, convex_Ioo (-ε) ε,
    ⟨by linarith, hε⟩, by rw [finrank_euclideanSpace_fin]; exact ⟨1, rfl⟩,
    fun _ ↦ one_pos, regularTetrahedron_barycenter, hlam, mul_neg_of_pos_of_neg hκ hlam,
    regularTetrahedron_centralConfig σ, regularTetrahedron_span,
    fun t ht ↦ (hρI t ht).1, fun t ht ↦ (hρI t ht).2.1, fun t ht ↦ (hρI t ht).2.2.1,
    hR_orth, hR1, hR2, hsol, fun t ht ↦ (hρI t ht).2.2.2⟩

end NonVacuityWitnesses

end Dynamics

end Papers.arxiv_2610_04136
