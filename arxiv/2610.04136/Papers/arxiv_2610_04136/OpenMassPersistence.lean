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

public import Papers.arxiv_2610_04136.OpenMassPersistenceIFT

import Papers.arxiv_2610_04136.EvenPowerDesign

/-!
# Open-Set Persistence of Continuous Central Configuration Families under Mass Perturbations

Formalization of Theorem 1.11 and the refutation of
Problem 1.1 from `arXiv:2610.04136v1` (*Continuous
Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski),
building on `Papers.arxiv_2610_04136.OpenMassPersistenceIFT`:

* `openMassPersistence_main`: on an open neighborhood $\mathcal{U}$ of $(1,\ldots,1)$, every mass
  vector admits a smooth $1$-parameter family of collision-free, strictly convex weighted
  $k$-design central configurations for $\sigma = 2k$, exhausting all local $k$-designs up to
  $S^1$ rotation, with finite similarity fibers and an infinite pairwise non-similar sequence.
* `exists_open_neighborhood_infinite_planar_similar_centralConfig` and
  `not_genericHomogeneousFinitenessProblem`: refutation of Problem 1.1 at $(N, d, \sigma) =
  (2(k+1), 2, 2k)$ for every $k \ge 2$.

## Main declarations

* `Papers.arxiv_2610_04136.openMassPersistence_main`,
  `Papers.arxiv_2610_04136.exists_open_neighborhood_infinite_planar_similar_centralConfig`,
  `Papers.arxiv_2610_04136.not_genericHomogeneousFinitenessProblem`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{prob:generic-homogeneous-finiteness}`,
  `\label{sec:open-mass-persistence}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1, Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset
open _root_.Dynamics
open PaperLib.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature

/-! ### 1. Finite similarity fibers and open-set mass persistence (`Theorem 1.11`) -/

section OpenMassPersistence

private lemma openMassPersistence_finite_fiber_aux {k : ℕ} (hk : 2 ≤ k) {φ₀ δ : ℝ}
    (hδ_le_half_pi : δ ≤ Real.pi / 2)
    {U : Set (Fin (2 * (k + 1)) → ℝ)}
    {W_cfg : Set (Fin (2 * (k + 1)) → ℂ)}
    {θSol : (Fin (2 * (k + 1)) → ℝ) → ℝ → (Fin (2 * (k + 1)) → ℝ)}
    (hm_pos : ∀ m ∈ U, ∀ i : Fin (2 * (k + 1)), 0 < m i)
    (hpointwise : ∀ m ∈ U, ∀ t ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
      θSol m t ⟨0, by omega⟩ = baseTwoNgonAngles k φ₀ ⟨0, by omega⟩ ∧
      θSol m t ⟨k + 1, by omega⟩ = t ∧
      circleAngleConfig (θSol m t) ∈ W_cfg ∧
      IsCollisionFree (circleAngleConfig (θSol m t)) ∧
      IsStrictlyConvexConfig (circleAngleConfig (θSol m t)) ∧
      IsWeightedSphericalDesign 1 k m (circleAngleConfig (θSol m t)) ∧
      IsHomogeneousCentralConfig (2 * k) m (circleAngleConfig (θSol m t))) :
    ∀ m ∈ U, ∀ t₁ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
      Set.Finite {t₂ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ) |
        IsWeightedSimilar m (circleAngleConfig (θSol m t₁)) (circleAngleConfig (θSol m t₂))} := by
  intro m hm t₁ ht₁
  have hδ_le_pi : δ ≤ Real.pi := hδ_le_half_pi.trans (by linarith [Real.pi_pos])
  have hM_pos : 0 < totalMass m := by
    rw [totalMass_def]; exact Finset.sum_pos (fun i _ ↦ hm_pos m hm i) Finset.univ_nonempty
  obtain ⟨hgauge₁, _, _, _, _, hdes₁, _⟩ := hpointwise m hm t₁ ht₁
  let z : ℝ → Fin (2 * (k + 1)) → ℂ := fun t ↦ circleAngleConfig (θSol m t)
  let T_cand : Finset ℂ := Finset.univ.image fun bp : Bool × Equiv.Perm (Fin (2 * (k + 1))) ↦
    if bp.1 then
      z t₁ ⟨0, by omega⟩ * (z t₁ (bp.2 ⟨0, by omega⟩))⁻¹ * z t₁ (bp.2 ⟨k + 1, by omega⟩)
    else
      z t₁ ⟨0, by omega⟩ * (star (z t₁ (bp.2 ⟨0, by omega⟩)))⁻¹ *
        star (z t₁ (bp.2 ⟨k + 1, by omega⟩))
  have hsub :
      {t₂ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ) | IsWeightedSimilar m (z t₁) (z t₂)} ⊆
        Set.Ioo (φ₀ - δ) (φ₀ + δ) ∩
          (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ⁻¹' (T_cand : Set ℂ) := by
    intro t₂ ⟨ht₂, hsim⟩
    refine ⟨ht₂, ?_⟩
    obtain ⟨hgauge₂, hrel₂, _, _, _, hdes₂, _⟩ := hpointwise m hm t₂ ht₂
    have hz0_eq : z t₂ ⟨0, by omega⟩ = z t₁ ⟨0, by omega⟩ := by
      dsimp only [z]; rw [circleAngleConfig_apply, circleAngleConfig_apply, hgauge₂, hgauge₁]
    have hz_rel₂ : Complex.exp ((t₂ : ℂ) * Complex.I) = z t₂ ⟨k + 1, by omega⟩ := by
      dsimp only [z]; rw [circleAngleConfig_apply, hrel₂]
    obtain ⟨u, π, _, hcase⟩ := isWeightedSimilar_circle_imp_unit_or_conj hM_pos
      (weightedDesign_barycenter_eq_zero (by omega : 1 ≤ k) hdes₁)
      (weightedDesign_barycenter_eq_zero (by omega : 1 ≤ k) hdes₂)
      (norm_circleAngleConfig _) (norm_circleAngleConfig _) ⟨⟨0, by omega⟩⟩ hsim
    rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_image]
    rcases hcase with hrot | hrefl
    · refine ⟨(true, π), Finset.mem_univ _, ?_⟩
      dsimp only; rw [ite_eq_left_iff.mpr (by simp)]
      have h0 : z t₂ ⟨0, by omega⟩ = (u : ℂ) * z t₁ (π ⟨0, by omega⟩) := hrot ⟨0, by omega⟩
      rw [hz0_eq] at h0
      have hne : z t₁ (π ⟨0, by omega⟩) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_circleAngleConfig]; exact one_ne_zero
      have hu_eq : z t₁ ⟨0, by omega⟩ * (z t₁ (π ⟨0, by omega⟩))⁻¹ = (u : ℂ) := by
        rw [h0, mul_inv_cancel_right₀ hne]
      have hk1 : z t₂ ⟨k + 1, by omega⟩ = (u : ℂ) * z t₁ (π ⟨k + 1, by omega⟩) :=
        hrot ⟨k + 1, by omega⟩
      rw [hz_rel₂, hk1, ← hu_eq]
    · refine ⟨(false, π), Finset.mem_univ _, ?_⟩
      dsimp only; rw [ite_eq_right_iff.mpr (by simp)]
      have h0 : z t₂ ⟨0, by omega⟩ = (u : ℂ) * star (z t₁ (π ⟨0, by omega⟩)) :=
        hrefl ⟨0, by omega⟩
      rw [hz0_eq] at h0
      have hne : star (z t₁ (π ⟨0, by omega⟩)) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_star, norm_circleAngleConfig]; exact one_ne_zero
      have hu_eq : z t₁ ⟨0, by omega⟩ * (star (z t₁ (π ⟨0, by omega⟩)))⁻¹ = (u : ℂ) := by
        rw [h0, mul_inv_cancel_right₀ hne]
      have hk1 : z t₂ ⟨k + 1, by omega⟩ = (u : ℂ) * star (z t₁ (π ⟨k + 1, by omega⟩)) :=
        hrefl ⟨k + 1, by omega⟩
      rw [hz_rel₂, hk1, ← hu_eq]
  have hfin_img : ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ''
      {t₂ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ) | IsWeightedSimilar m (z t₁) (z t₂)}).Finite :=
    T_cand.finite_toSet.subset (Set.image_subset_iff.mpr fun t₂ ht₂ ↦ (hsub ht₂).2)
  exact hfin_img.of_finite_image ((exp_imag_injOn_Ioo hδ_le_pi).mono fun t₂ ht₂ ↦ ht₂.1)

/-- **Theorem 1.11 (`\label{thm:open-mass-persistence}`, open-set persistence under mass
perturbations)**: fix $k \ge 2$ and $\phi_0 \in \mathbb{R}$ such that $X_{\phi_0}^{(k)}$ is
collision-free ($e^{i(k+1)\phi_0} \ne 1$). Then there exist an open neighborhood $\mathcal{U}$ of
the equal-mass vector $(1,\ldots,1) \in \mathbb{R}^{2(k+1)}$, a radius $\delta \in (0, \pi/2]$, an
open configuration neighborhood $W_{\mathrm{cfg}} \subset \mathbb{C}^{2(k+1)}$ of
$X_{\phi_0}^{(k)}$, and a smooth ($C^\infty$) family
$\theta : \mathcal{U} \times (\phi_0 - \delta, \phi_0 + \delta) \to \mathbb{R}^{2(k+1)}$
anchored at $\theta(m^0, \phi_0) = \theta^0$ such that:
1. Every $m \in \mathcal{U}$ has strictly positive masses $m_i > 0$.
2. For every $(m, t) \in \mathcal{U} \times (\phi_0 - \delta, \phi_0 + \delta)$, the circle
   configuration $z_j = e^{i\theta_j(m, t)} \in W_{\mathrm{cfg}}$ satisfies the rotation gauge
   $\theta_0(m, t) = \theta_0^0$ and relative-angle coordinate $\theta_{k+1}(m, t) = t$, is
   collision-free, strictly convex (`IsStrictlyConvexConfig`), a weighted spherical $k$-design,
   and a central configuration for $\sigma = 2k$.
3. Conversely (local uniqueness and exhaustiveness), every weighted spherical $k$-design $z \in
   W_{\mathrm{cfg}}$ for $m \in \mathcal{U}$ is obtained from a unique $(t, u) \in (\phi_0 -
   \delta, \phi_0 + \delta) \times S^1$ via $z_j = u e^{i\theta_j(m, t)}$, and is itself
   collision-free, strictly convex, and central for $\sigma = 2k$.
4. For every fixed $m \in \mathcal{U}$ and $t_1 \in (\phi_0 - \delta, \phi_0 + \delta)$, only
   finitely many $t_2 \in (\phi_0 - \delta, \phi_0 + \delta)$ yield `IsWeightedSimilar`-equivalent
   configurations; consequently, $(\phi_0 - \delta, \phi_0 + \delta)$ contains an infinite sequence
   of parameters with pairwise non-`IsWeightedSimilar` configurations. -/
theorem openMassPersistence_main {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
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
        IsHomogeneousCentralConfig (2 * k) m z) ∧
      (∀ m ∈ U, ∀ t₁ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
        Set.Finite {t₂ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ) |
          IsWeightedSimilar m (circleAngleConfig (θSol m t₁))
            (circleAngleConfig (θSol m t₂))}) ∧
      (∀ m ∈ U, ∃ tSeq : ℕ → Set.Ioo (φ₀ - δ) (φ₀ + δ),
        ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ →
          ¬ IsWeightedSimilar m (circleAngleConfig (θSol m (tSeq r₁).1))
            (circleAngleConfig (θSol m (tSeq r₂).1))) := by
  obtain ⟨U, δ, W_cfg, θSol, hU_open, hm₀U, hδ_pos, hδ_le_half_pi, hW_cfg_open, hz₀_W_cfg,
    hθ_cd, hm_pos, hθ_self, hpointwise, hexhaust⟩ := openMassPersistence_ift hk hexp
  have hfin_fiber := openMassPersistence_finite_fiber_aux hk hδ_le_half_pi hm_pos hpointwise
  refine ⟨U, δ, W_cfg, θSol, hU_open, hm₀U, hδ_pos, hδ_le_half_pi, hW_cfg_open, hz₀_W_cfg,
    hθ_cd, hm_pos, hθ_self, hpointwise, hexhaust, hfin_fiber, ?_⟩
  intro m hm
  have hI_inf : (Set.Ioo (φ₀ - δ) (φ₀ + δ)).Infinite := Set.Ioo_infinite (by linarith)
  have hstep (s : Finset (Set.Ioo (φ₀ - δ) (φ₀ + δ))) :
      ∃ y : Set.Ioo (φ₀ - δ) (φ₀ + δ),
        ∀ x ∈ s, ¬ IsWeightedSimilar m (circleAngleConfig (θSol m x.1))
          (circleAngleConfig (θSol m y.1)) := by
    obtain ⟨y, hyI, hy_not⟩ := (hI_inf.sdiff
      (s.finite_toSet.biUnion fun x _ ↦ hfin_fiber m hm x.1 x.2)).nonempty
    exact ⟨⟨y, hyI⟩, fun x hx hsim ↦ hy_not (Set.mem_biUnion hx ⟨hyI, hsim⟩)⟩
  let F_step : ∀ r : ℕ, (∀ i < r, Set.Ioo (φ₀ - δ) (φ₀ + δ)) → Set.Ioo (φ₀ - δ) (φ₀ + δ) :=
    fun r prev ↦ Classical.choose (hstep ((Finset.range r).attach.image
      fun i ↦ prev i.1 (Finset.mem_range.mp i.2)))
  let tSeq : ℕ → Set.Ioo (φ₀ - δ) (φ₀ + δ) := WellFounded.fix Nat.lt_wfRel.wf F_step
  have htSeq_spec (r : ℕ) :
      ∀ x ∈ (Finset.range r).attach.image (fun i ↦ tSeq i.1),
        ¬ IsWeightedSimilar m (circleAngleConfig (θSol m x.1))
          (circleAngleConfig (θSol m (tSeq r).1)) := by
    have hfix : tSeq r = F_step r (fun i _ ↦ tSeq i) := WellFounded.fix_eq Nat.lt_wfRel.wf F_step r
    rw [hfix]
    exact Classical.choose_spec (hstep ((Finset.range r).attach.image fun i ↦ tSeq i.1))
  refine ⟨tSeq, fun r₁ r₂ hne hsim ↦ ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact htSeq_spec r₂ (tSeq r₁)
      (Finset.mem_image.mpr ⟨⟨r₁, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, rfl⟩) hsim
  · exact htSeq_spec r₁ (tSeq r₂)
      (Finset.mem_image.mpr ⟨⟨r₂, Finset.mem_range.mpr hgt⟩, Finset.mem_attach _ _, rfl⟩) hsim.symm

/-- Open-neighborhood failure of generic finiteness in $\mathbb{R}^2$ for even-power potentials
$\sigma = 2k$ (`Problem 1.1`): there is an open
neighborhood $\mathcal{U}$ of the equal-mass vector $(1,\ldots,1) \in \mathbb{R}_{>0}^{2(k+1)}$
such that for **every** mass vector $m \in \mathcal{U}$, there exists an infinite sequence of
two-dimensional central configurations in $\mathbb{R}^2$ for $\sigma = 2k$ that are pairwise
non-similar under `NBodyGeometry.IsSimilarConfig`. -/
theorem exists_open_neighborhood_infinite_planar_similar_centralConfig {k : ℕ} (hk : 2 ≤ k) :
    ∃ U : Set (Fin (2 * (k + 1)) → ℝ), IsOpen U ∧ equalMassVec k ∈ U ∧
      ∀ m ∈ U, (∀ i, 0 < m i) ∧
        ∃ fam : ℕ → Fin (2 * (k + 1)) → EuclideanSpace ℝ (Fin 2),
          (∀ r : ℕ, configDim (fam r) = 2 ∧
            IsHomogeneousCentralConfig (2 * k) m (fam r)) ∧
          (∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → ¬ NBodyGeometry.IsSimilarConfig (fam r₁) (fam r₂)) := by
  let φ₀ : ℝ := Real.pi / (2 * ((k + 1 : ℕ) : ℝ))
  have hφ₀_mem : φ₀ ∈ Set.Ioo 0 (Real.pi / ((k + 1 : ℕ) : ℝ)) := by
    have hn_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    refine ⟨div_pos Real.pi_pos (by positivity), ?_⟩
    dsimp only [φ₀]; rw [div_lt_div_iff₀ (by positivity) hn_pos]; nlinarith [Real.pi_pos]
  have hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1 :=
    (isCollisionFree_twoRegularPolygons_iff k φ₀).mp
      (isCollisionFree_twoRegularPolygons_of_mem_Ioo k hφ₀_mem)
  obtain ⟨U, δ, _, θSol, hU_open, hm₀U, _, _, _, _, _, hm_pos, _, hpointwise, _, _, hseq⟩ :=
    openMassPersistence_main hk hexp
  refine ⟨U, hU_open, hm₀U, fun m hmU ↦ ⟨hm_pos m hmU, ?_⟩⟩
  let eC : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  obtain ⟨tSeq, htSeq_nonSim⟩ := hseq m hmU
  let fam : ℕ → Fin (2 * (k + 1)) → EuclideanSpace ℝ (Fin 2) :=
    fun r i ↦ eC (circleAngleConfig (θSol m (tSeq r).1) i)
  refine ⟨fam, fun r ↦ ?_, fun r₁ r₂ hne hsimE ↦ ?_⟩
  · obtain ⟨_, _, _, _, hconv, _, hcc⟩ := hpointwise m hmU (tSeq r).1 (tSeq r).2
    refine ⟨?_, ?_⟩
    · rw [show fam r = eC.toLinearIsometry ∘ circleAngleConfig (θSol m (tSeq r).1) from rfl,
        configDim_comp_linearIsometry]
      exact (isStrictlyConvexConfig_iff.mp hconv).2.1
    · rcases isHomogeneousCentralConfig_iff.mp hcc with ⟨lam, hccW⟩
      obtain ⟨hcol, hacc_eq⟩ := isHomogeneousCentralConfigWith_iff.mp hccW
      refine isHomogeneousCentralConfig_iff.mpr ⟨lam, isHomogeneousCentralConfigWith_iff.mpr
        ⟨isCollisionFree_iff.mpr fun i j hij heq ↦
          (isCollisionFree_iff.mp hcol) i j hij (eC.injective heq), fun i ↦ ?_⟩⟩
      have hacc : homogeneousAccel (2 * k) m (fam r) i =
          eC (homogeneousAccel (2 * k) m (circleAngleConfig (θSol m (tSeq r).1)) i) := by
        rw [homogeneousAccel_apply, homogeneousAccel_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [fam, ← map_sub, eC.norm_map, map_smul]
      have hbar : barycenter m (fam r) =
          eC (barycenter m (circleAngleConfig (θSol m (tSeq r).1))) := by
        rw [show fam r = eC.toLinearMap ∘ circleAngleConfig (θSol m (tSeq r).1) from rfl]
        exact barycenter_comp_linearMap eC.toLinearMap m _
      rw [hacc, hbar, ← map_sub, ← map_smul]; exact congrArg eC (hacc_eq i)
  · rcases NBodyGeometry.isSimilarConfig_iff.mp hsimE with ⟨s, Q, a, hs, hrel⟩
    exact htSeq_nonSim r₁ r₂ hne (isWeightedSimilar_iff.mpr
      ⟨eC.symm a, s, (eC.trans Q).trans eC.symm, Equiv.refl _, hs, fun _ ↦ rfl, fun i ↦ by
        have hi : fam r₂ i = a + s • Q (fam r₁ i) := by rw [add_comm]; exact hrel i
        simpa [fam, map_add, map_smul] using congrArg eC.symm hi⟩)

/-- Refutation of Problem 1.1: for every $k \ge 2$, even-power potential $\sigma = 2k$, and
$2(k + 1)$ bodies in the plane $d = 2$, generic finiteness fails
(`¬ Dynamics.GenericHomogeneousFinitenessProblem (2 * (k + 1)) 2 (2 * k)`). -/
theorem not_genericHomogeneousFinitenessProblem {k : ℕ} (hk : 2 ≤ k) :
    ¬ Dynamics.GenericHomogeneousFinitenessProblem (2 * (k + 1)) 2 (2 * k) := by
  intro hprob
  rw [genericHomogeneousFinitenessProblem_iff] at hprob
  rcases hprob with ⟨V, hV_open, hV_dense, hV_fin⟩
  obtain ⟨U, hU_open, hm₀U, hU_prop⟩ :=
    exists_open_neighborhood_infinite_planar_similar_centralConfig hk
  obtain ⟨m, hmU, hmV⟩ := hV_dense.inter_open_nonempty U hU_open ⟨equalMassVec k, hm₀U⟩
  obtain ⟨hm_pos, fam, hfam_cc, hfam_nonSim⟩ := hU_prop m hmU
  let QType :=
    {c : Quotient (configSimilarSetoid (2 * (k + 1)) (EuclideanSpace ℝ (Fin 2))) //
      ∃ q : Fin (2 * (k + 1)) → EuclideanSpace ℝ (Fin 2),
        Quotient.mk (configSimilarSetoid (2 * (k + 1)) (EuclideanSpace ℝ (Fin 2))) q = c ∧
        configDim q = 2 ∧ IsHomogeneousCentralConfig (2 * k) m q}
  let toQ : ℕ → QType := fun r ↦
    ⟨Quotient.mk _ (fam r), fam r, rfl, (hfam_cc r).1, (hfam_cc r).2⟩
  have hinj : Function.Injective toQ := by
    intro r₁ r₂ heq
    by_contra hne
    have hq : Quotient.mk (configSimilarSetoid (2 * (k + 1)) (EuclideanSpace ℝ (Fin 2)))
        (fam r₁) =
        Quotient.mk (configSimilarSetoid (2 * (k + 1)) (EuclideanSpace ℝ (Fin 2)))
          (fam r₂) :=
      congrArg Subtype.val heq
    exact hfam_nonSim r₁ r₂ hne (Quotient.exact hq)
  exact False.elim (@_root_.not_finite ℕ inferInstance
    (@Finite.of_injective ℕ QType (hV_fin m hmV hm_pos) toQ hinj))

end OpenMassPersistence

end Papers.arxiv_2610_04136
