module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tahani Mtar, Radhouane Fekih-Salem, "Global
   dynamics and bifurcation analysis of a chemostat model with obligate mutualism and
   mortality", arXiv:2603.11002, https://arxiv.org/abs/2603.11002. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2603_11002.Defs

/-!
# Well-Posedness, Simplex Attractivity, and Equilibria of the Mutualistic Chemostat

Foundational analytical properties of the three-dimensional chemostat model with obligate mutualism
and distinct species removal rates:

1. **Yield-coefficient rescaling equivalence**: for positive yield coefficients `y₁ > 0` and
   `y₂ > 0`, `chemostatRescaleCLE` preserves `ODE.nonnegOrthant (Fin 3)` and induces a
   bijection between global forward trajectories of `chemostatUnscaledField` and
   `chemostatField`.
2. **Global forward well-posedness, positivity, and boundedness**: under `P.HasPosRates` and
   `IsObligateMutualismGrowth` for `f₁` and `f₂`, `chemostatField P f₁ f₂` is `C¹` and
   locally Lipschitz on an open neighborhood of `ODE.nonnegOrthant (Fin 3)` and points inward on
   its boundary. Every initial state in `ODE.nonnegOrthant (Fin 3)` admits a unique global forward
   trajectory on `[0, ∞)`, `ODE.nonnegOrthant (Fin 3)` is positively invariant, total mass decays
   exponentially toward `D * S_in / D_min`, and forward trajectories are norm-bounded.
3. **Compactness, positive invariance, and global attractivity of `Ω`**: the simplex
   `chemostatAttractorSet P` is compact, contains `washoutEquilibrium P`, is forward
   invariant on `ODE.nonnegOrthant (Fin 3)` and positively invariant on `Set.univ`, and attracts
   every nonnegative trajectory exponentially in `Metric.infDist`.
4. **Equilibrium classification and reduced coexistence system**: `washoutEquilibrium P` is a
   nonnegative (non-positive) equilibrium, no single-species equilibria exist (`u 1 = 0 ↔ u 2 = 0`),
   every nonnegative equilibrium is either washout or a positive coexistence equilibrium, and
   positive equilibria correspond to solutions `(x₁, x₂) ∈ interior (chemostatSimplexM P)` of
   the reduced system with `S = equilibriumSubstrate P x₁ x₂ ∈ (0, S_in)` and `u ∈ Ω`.

## Main declarations

- **Rescaling equivalence**: `chemostatRescaleCLE_mem_nonnegOrthant_iff`,
  `chemostatRescaleCLE_symm_mem_nonnegOrthant_iff`,
  `isGlobalForwardODESol_chemostatRescaleCLE_iff`.
- **Smoothness & global well-posedness**: `exists_isOpen_contDiffOn_chemostatField`,
  `contDiffAt_chemostatField`, `chemostatField_inward_nonnegOrthant`,
  `exists_isGlobalForwardODESol_chemostatField`,
  `eqOn_Ici_of_isGlobalForwardODESol_chemostatField`,
  `isPositivelyInvariant_nonnegOrthant_chemostatField`,
  `isGlobalForwardODESol_chemostatField_nonnegOrthant_iff_univ`.
- **Total-mass dissipation & absorbing simplex `Ω`**: `norm_le_totalMass_of_mem_nonnegOrthant`,
  `totalMass_chemostatField_le`, `totalMass_sub_le_exp_of_isGlobalForwardODESol`,
  `totalMass_le_max_of_isGlobalForwardODESol`, `bddAbove_norm_of_isGlobalForwardODESol`,
  `isClosed_chemostatAttractorSet`, `isCompact_chemostatAttractorSet`,
  `washoutEquilibrium_mem_chemostatAttractorSet`,
  `isForwardInvariantOn_chemostatAttractorSet`,
  `isPositivelyInvariant_chemostatAttractorSet`,
  `infDist_chemostatAttractorSet_le_max_sub`, `infDist_chemostatAttractorSet_le_exp`,
  `tendsto_infDist_chemostatAttractorSet_zero`,
  `isSetExpStableOn_chemostatAttractorSet`,
  `isSetAsympStableOn_chemostatAttractorSet`.
- **Equilibrium classification & reduced system**: `chemostatField_eq_zero_iff`,
  `chemostatField_washoutEquilibrium`, `isChemostatEquilibrium_washoutEquilibrium`,
  `not_isPositiveEquilibrium_washoutEquilibrium`,
  `IsPositiveEquilibrium.isChemostatEquilibrium`,
  `IsChemostatEquilibrium.mem_chemostatAttractorSet`,
  `IsPositiveEquilibrium.mem_chemostatAttractorSet`,
  `apply_one_eq_zero_iff_apply_two_eq_zero_of_isChemostatEquilibrium`,
  `isChemostatEquilibrium_iff_eq_washout_or_isPositiveEquilibrium`,
  `isPositiveEquilibrium_iff_reduced`, `IsPositiveEquilibrium.apply_zero_pos`,
  `IsPositiveEquilibrium.apply_zero_lt_feedConc`,
  `isPositiveEquilibrium_chemostatVec_iff`, `exists_isPositiveEquilibrium_iff`.

## Source correspondence

- Source preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`, lines 65–207).
- `\label{ModelYi}`, `\label{ModelMutualism}`: `chemostatRescaleCLE_mem_nonnegOrthant_iff`,
  `isGlobalForwardODESol_chemostatRescaleCLE_iff`.
- `\label{Sec-AnalMod}` (lines 136–145): `exists_isGlobalForwardODESol_chemostatField`,
  `eqOn_Ici_of_isGlobalForwardODESol_chemostatField`,
  `isPositivelyInvariant_nonnegOrthant_chemostatField`,
  `totalMass_sub_le_exp_of_isGlobalForwardODESol`,
  `bddAbove_norm_of_isGlobalForwardODESol`, `isCompact_chemostatAttractorSet`,
  `isForwardInvariantOn_chemostatAttractorSet`,
  `isPositivelyInvariant_chemostatAttractorSet`, `infDist_chemostatAttractorSet_le_exp`,
  `tendsto_infDist_chemostatAttractorSet_zero`.
- `\label{ModelSS}`, `\label{EquSolSet}`, `\label{Equf1=D1}`, `\label{Equf2=D2}`,
  `\label{ExpSetoil}`, `\label{EqsExiEet}`, `\label{SetM}`:
  `isChemostatEquilibrium_washoutEquilibrium`,
  `not_isPositiveEquilibrium_washoutEquilibrium`,
  `apply_one_eq_zero_iff_apply_two_eq_zero_of_isChemostatEquilibrium`,
  `isChemostatEquilibrium_iff_eq_washout_or_isPositiveEquilibrium`,
  `isPositiveEquilibrium_iff_reduced`, `exists_isPositiveEquilibrium_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_11002

open Filter Function Metric ODE Real Set Topology

private lemma mem_nonnegOrthant_fin_three_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ nonnegOrthant (Fin 3) ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 := by
  nth_rw 1 [← chemostatVec_eta u]; rw [mem_nonnegOrthant_chemostatVec_iff]

/-! ### 1. Yield-Coefficient Rescaling Equivalence -/

/-- For positive yield coefficients `y₁ > 0` and `y₂ > 0`, the species-density rescaling
`chemostatRescaleCLE` preserves `ODE.nonnegOrthant (Fin 3)`. -/
@[grind =]
theorem chemostatRescaleCLE_mem_nonnegOrthant_iff {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    {u : EuclideanSpace ℝ (Fin 3)} :
    chemostatRescaleCLE hy₁.ne' hy₂.ne' u ∈ nonnegOrthant (Fin 3) ↔
      u ∈ nonnegOrthant (Fin 3) := by
  rw [chemostatRescaleCLE_apply, mem_nonnegOrthant_chemostatVec_iff,
    mem_nonnegOrthant_fin_three_iff, le_div_iff₀ hy₁, le_div_iff₀ hy₂, zero_mul, zero_mul]

/-- For positive yield coefficients `y₁ > 0` and `y₂ > 0`, the inverse species-density rescaling
`(chemostatRescaleCLE _ _).symm` preserves `ODE.nonnegOrthant (Fin 3)`. -/
@[grind =]
theorem chemostatRescaleCLE_symm_mem_nonnegOrthant_iff {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    {v : EuclideanSpace ℝ (Fin 3)} :
    (chemostatRescaleCLE hy₁.ne' hy₂.ne').symm v ∈ nonnegOrthant (Fin 3) ↔
      v ∈ nonnegOrthant (Fin 3) := by
  let e := chemostatRescaleCLE hy₁.ne' hy₂.ne'
  rw [← chemostatRescaleCLE_mem_nonnegOrthant_iff hy₁ hy₂, e.apply_symm_apply]

/-- Linear species rescaling `xᵢ = Xᵢ / yᵢ` (`y₁ > 0`, `y₂ > 0`) induces an equivalence between
global forward trajectories of `chemostatUnscaledField` in `ODE.nonnegOrthant (Fin 3)` and
global forward trajectories of `chemostatField` with rescaled growth rates. -/
theorem isGlobalForwardODESol_chemostatRescaleCLE_iff {P : ChemostatParams} {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) {μ₁ μ₂ : ℝ × ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsGlobalForwardODESol
      (chemostatField P (rescaledGrowthOne y₁ y₂ μ₁) (rescaledGrowthTwo y₁ y₂ μ₂))
      (nonnegOrthant (Fin 3)) (chemostatRescaleCLE hy₁.ne' hy₂.ne' u₀)
      (chemostatRescaleCLE hy₁.ne' hy₂.ne' ∘ u) ↔
    IsGlobalForwardODESol (chemostatUnscaledField P y₁ y₂ μ₁ μ₂)
      (nonnegOrthant (Fin 3)) u₀ u := by
  let e := chemostatRescaleCLE hy₁.ne' hy₂.ne'
  change IsGlobalForwardODESol _ _ (e u₀) (e ∘ u) ↔ _
  rw [isGlobalForwardODESol_iff, isGlobalForwardODESol_iff]
  refine ⟨fun ⟨h0, hmem, hderiv⟩ ↦ ⟨e.injective h0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    fun ⟨h0, hmem, hderiv⟩ ↦ ⟨congrArg e h0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · exact (chemostatRescaleCLE_mem_nonnegOrthant_iff hy₁ hy₂).mp (hmem t ht)
  · have hd := e.symm.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hvec : e.symm (chemostatField P (rescaledGrowthOne y₁ y₂ μ₁)
        (rescaledGrowthTwo y₁ y₂ μ₂) (e (u t))) =
        chemostatUnscaledField P y₁ y₂ μ₁ μ₂ (u t) := by
      dsimp only [e]
      rw [← chemostatRescaleCLE_chemostatUnscaledField hy₁.ne' hy₂.ne',
        ContinuousLinearEquiv.symm_apply_apply]
    have hfun : (e.symm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘ (e ∘ u) = u :=
      funext fun s ↦ e.symm_apply_apply (u s)
    simpa only [ContinuousLinearEquiv.coe_coe, hfun, Function.comp_apply, hvec] using hd
  · exact (chemostatRescaleCLE_mem_nonnegOrthant_iff hy₁ hy₂).mpr (hmem t ht)
  · have hd := e.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hvec := chemostatRescaleCLE_chemostatUnscaledField hy₁.ne' hy₂.ne' P μ₁ μ₂ (u t)
    simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_apply, e, hvec] using hd

/-! ### 2. Regularity, Boundary Inwardness, and Open-Domain Uniqueness -/

/-- Under `IsObligateMutualismGrowth` for `f₁` and `f₂`, there exists an open neighborhood
`U ⊆ EuclideanSpace ℝ (Fin 3)` of `ODE.nonnegOrthant (Fin 3)` on which
`chemostatField P f₁ f₂` is `C¹` and locally Lipschitz. -/
theorem exists_isOpen_contDiffOn_chemostatField (P : ChemostatParams) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ nonnegOrthant (Fin 3) ⊆ U ∧
      ContDiffOn ℝ 1 (chemostatField P f₁ f₂) U ∧
      LocallyLipschitzOn U (chemostatField P f₁ f₂) := by
  obtain ⟨U₁, hU₁_open, hU₁_sub, hf₁_cd⟩ := hf₁.exists_isOpen_contDiffOn
  obtain ⟨U₂, hU₂_open, hU₂_sub, hf₂_cd⟩ := hf₂.exists_isOpen_contDiffOn
  let π₁₃ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 2)
  let π₁₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)
  let U : Set (EuclideanSpace ℝ (Fin 3)) := π₁₃ ⁻¹' U₁ ∩ π₁₂ ⁻¹' U₂
  have hU_open : IsOpen U :=
    (hU₁_open.preimage π₁₃.continuous).inter (hU₂_open.preimage π₁₂.continuous)
  have hU_sub : nonnegOrthant (Fin 3) ⊆ U := fun u hu ↦ by
    obtain ⟨hu0, hu1, hu2⟩ := mem_nonnegOrthant_fin_three_iff.mp hu
    exact ⟨hU₁_sub ⟨hu0, hu2⟩, hU₂_sub ⟨hu0, hu1⟩⟩
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hg₁ : ContDiffOn ℝ 1 (fun u : EuclideanSpace ℝ (Fin 3) ↦ f₁ (u 0, u 2)) U :=
    hf₁_cd.comp π₁₃.contDiff.contDiffOn (fun _ hu ↦ hu.1)
  have hg₂ : ContDiffOn ℝ 1 (fun u : EuclideanSpace ℝ (Fin 3) ↦ f₂ (u 0, u 1)) U :=
    hf₂_cd.comp π₁₂.contDiff.contDiffOn (fun _ hu ↦ hu.2)
  have hc0 : ContDiffOn ℝ 1 (fun u ↦ chemostatField P f₁ f₂ u 0) U := by
    simp only [chemostatField_apply_zero]
    exact ((contDiffOn_const.mul (contDiffOn_const.sub p₀.contDiff.contDiffOn)).sub
      (hg₁.mul p₁.contDiff.contDiffOn)).sub (hg₂.mul p₂.contDiff.contDiffOn)
  have hc1 : ContDiffOn ℝ 1 (fun u ↦ chemostatField P f₁ f₂ u 1) U := by
    simp only [chemostatField_apply_one]
    exact (hg₁.sub contDiffOn_const).mul p₁.contDiff.contDiffOn
  have hc2 : ContDiffOn ℝ 1 (fun u ↦ chemostatField P f₁ f₂ u 2) U := by
    simp only [chemostatField_apply_two]
    exact (hg₂.sub contDiffOn_const).mul p₂.contDiff.contDiffOn
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hpi : ContDiffOn ℝ 1 (fun u (i : Fin 3) ↦ chemostatField P f₁ f₂ u i) U :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exacts [hc0, hc1, hc2]
  have hcd : ContDiffOn ℝ 1 (chemostatField P f₁ f₂) U := by
    have heq : (e ∘ fun u (i : Fin 3) ↦ chemostatField P f₁ f₂ u i) =
        chemostatField P f₁ f₂ := by ext u i; simp [e]
    rw [← heq]; exact e.contDiff.comp_contDiffOn hpi
  have hlip : LocallyLipschitzOn U (chemostatField P f₁ f₂) := fun u hu ↦ by
    obtain ⟨K, V, hV, hK⟩ := ((hcd u hu).contDiffAt (hU_open.mem_nhds hu)).exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hK⟩
  exact ⟨U, hU_open, hU_sub, hcd, hlip⟩

/-- At every state `u ∈ ODE.nonnegOrthant (Fin 3)`, `chemostatField P f₁ f₂` is `C¹`. -/
theorem contDiffAt_chemostatField (P : ChemostatParams) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ nonnegOrthant (Fin 3)) :
    ContDiffAt ℝ 1 (chemostatField P f₁ f₂) u := by
  obtain ⟨U, hU_open, hU_sub, hcd, -⟩ := exists_isOpen_contDiffOn_chemostatField P hf₁ hf₂
  exact (hcd u (hU_sub hu)).contDiffAt (hU_open.mem_nhds (hU_sub hu))

/-- On the boundary of `ODE.nonnegOrthant (Fin 3)`, `chemostatField P f₁ f₂` points inward
under `P.HasPosRates` and `IsObligateMutualismGrowth` for `f₁` and `f₂`. -/
theorem chemostatField_inward_nonnegOrthant {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ nonnegOrthant (Fin 3)) {i : Fin 3} (hui : u i = 0) :
    0 ≤ chemostatField P f₁ f₂ u i := by
  obtain ⟨hu0, hu1, hu2⟩ := mem_nonnegOrthant_fin_three_iff.mp hu
  fin_cases i
  · simp only [Fin.zero_eta] at hui ⊢
    rw [chemostatField_apply_zero, hui, hf₁.zero_left hu2, hf₂.zero_left hu1]
    linarith [mul_pos hP.dilutionRate_pos hP.feedConc_pos]
  · simp only [Fin.mk_one] at hui ⊢
    rw [chemostatField_apply_one, hui, mul_zero]
  · simp only [Fin.reduceFinMk] at hui ⊢
    rw [chemostatField_apply_two, hui, mul_zero]

private lemma eqOn_Ici_of_isGlobalForwardODESol_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {U : Set E} (hU : IsOpen U) (hv : LocallyLipschitzOn U v)
    {u₀ : E} {u₁ u₂ : ℝ → E} (hu₁ : IsGlobalForwardODESol v U u₀ u₁)
    (hu₂ : IsGlobalForwardODESol v univ u₀ u₂) : EqOn u₁ u₂ (Ici 0) := by
  intro T hT
  let G : Set ℝ := {t ∈ Icc 0 T | EqOn u₁ u₂ (Icc 0 t)}
  have h0G : (0 : ℝ) ∈ G := ⟨⟨le_rfl, hT⟩, fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    exact hu₁.apply_zero.trans hu₂.apply_zero.symm⟩
  have hbdd : BddAbove G := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tstar := sSup G
  have htstar_mem : tstar ∈ Icc 0 T :=
    ⟨le_csSup hbdd h0G, csSup_le ⟨0, h0G⟩ fun _ ht ↦ ht.1.2⟩
  have heq_Ico : EqOn u₁ u₂ (Ico 0 tstar) := fun s hs ↦ by
    obtain ⟨t₁, ht₁G, hst₁⟩ := exists_lt_of_lt_csSup ⟨0, h0G⟩ hs.2
    exact ht₁G.2 ⟨hs.1, hst₁.le⟩
  have heq_tstar : u₁ tstar = u₂ tstar := by
    rcases htstar_mem.1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact hu₁.apply_zero.trans hu₂.apply_zero.symm
    · have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      have hc1 : Tendsto u₁ (𝓝[Ico 0 tstar] tstar) (𝓝 (u₁ tstar)) :=
        (hu₁.continuousOn tstar htstar_mem.1).mono Ico_subset_Ici_self
      have hc2 : Tendsto u₂ (𝓝[Ico 0 tstar] tstar) (𝓝 (u₂ tstar)) :=
        (hu₂.continuousOn tstar htstar_mem.1).mono Ico_subset_Ici_self
      exact tendsto_nhds_unique hc1
        (hc2.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (heq_Ico hs).symm))
  have htstarG : tstar ∈ G := ⟨htstar_mem, fun s hs ↦
    hs.2.eq_or_lt.elim (fun h ↦ h ▸ heq_tstar) fun hlt ↦ heq_Ico ⟨hs.1, hlt⟩⟩
  rcases htstar_mem.2.eq_or_lt with hEq | hlt_T
  · exact htstarG.2 ⟨hT, hEq.symm.le⟩
  · exfalso
    have hu₂_mem : u₂ tstar ∈ U := heq_tstar ▸ hu₁.mem_domain htstar_mem.1
    have hnhds : u₂ ⁻¹' U ∈ 𝓝[Ici 0] tstar :=
      (hu₂.continuousOn tstar htstar_mem.1).preimage_mem_nhdsWithin (hU.mem_nhds hu₂_mem)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    let t₁ := min T (tstar + δ / 2)
    have htstar_lt_t₁ : tstar < t₁ := lt_min hlt_T (by linarith)
    have ht₁0 : 0 ≤ t₁ := htstar_mem.1.trans htstar_lt_t₁.le
    have hu₂_loc : IsLocalForwardODESol v U u₀ t₁ u₂ := by
      refine isLocalForwardODESol_iff.mpr ⟨ht₁0, hu₂.apply_zero, fun s hs ↦ ?_,
        fun s hs ↦ (hu₂.restrict_Icc ht₁0).hasDerivWithinAt hs⟩
      rcases le_or_gt s tstar with hle | hgt
      · exact htstarG.2 ⟨hs.1, hle⟩ ▸ hu₁.mem_domain hs.1
      · refine hball ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith [hs.2.trans (min_le_right _ _)]
    have heq_t₁ := eqOn_Icc_of_locallyLipschitzOn hv (hu₁.restrict_Icc ht₁0) hu₂_loc
    exact not_le_of_gt htstar_lt_t₁ (le_csSup hbdd ⟨⟨ht₁0, min_le_left _ _⟩, heq_t₁⟩)

/-! ### 3. Global Well-Posedness, Total-Mass Dissipation, and Absorbing Simplex `Ω` -/

/-- For every `u ∈ ODE.nonnegOrthant (Fin 3)`, the Euclidean norm is bounded above by
`totalMass u`. -/
theorem norm_le_totalMass_of_mem_nonnegOrthant {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ nonnegOrthant (Fin 3)) : ‖u‖ ≤ totalMass u := by
  obtain ⟨hu0, hu1, hu2⟩ := mem_nonnegOrthant_fin_three_iff.mp hu
  have htm : 0 ≤ totalMass u := by rw [totalMass_def]; linarith
  rw [← sq_le_sq₀ (norm_nonneg u) htm, ← chemostatVec_eta u, norm_sq_chemostatVec,
    totalMass_chemostatVec]
  nlinarith

/-- On `ODE.nonnegOrthant (Fin 3)`, `totalMass (chemostatField P f₁ f₂ u)` is at most
`P.dilutionRate * P.feedConc - P.minRemovalRate * totalMass u`. -/
theorem totalMass_chemostatField_le (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ nonnegOrthant (Fin 3)) :
    totalMass (chemostatField P f₁ f₂ u) ≤
      P.dilutionRate * P.feedConc - P.minRemovalRate * totalMass u := by
  obtain ⟨hu0, hu1, hu2⟩ := mem_nonnegOrthant_fin_three_iff.mp hu
  rw [totalMass_chemostatField, totalMass_def]
  linarith [mul_le_mul_of_nonneg_right P.minRemovalRate_le_dilutionRate hu0,
    mul_le_mul_of_nonneg_right P.minRemovalRate_le_removalRateOne hu1,
    mul_le_mul_of_nonneg_right P.minRemovalRate_le_removalRateTwo hu2]

private lemma totalMass_sub_le_exp_of_isLocalForwardODESol {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsLocalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalMass (u t) - P.dilutionRate * P.feedConc / P.minRemovalRate ≤
      (totalMass u₀ - P.dilutionRate * P.feedConc / P.minRemovalRate) *
        Real.exp (-P.minRemovalRate * t) := by
  let C := P.dilutionRate * P.feedConc / P.minRemovalRate
  let V : ℝ → ℝ := fun s ↦ totalMass (u s) - C
  let V' : ℝ → ℝ := fun s ↦ totalMass (chemostatField P f₁ f₂ (u s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    (totalMassCLM.continuous.comp_continuousOn hu.continuousOn).sub continuousOn_const
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hd : HasDerivWithinAt (fun r ↦ totalMass (u r)) (V' s) (Ici s) s := by
      simpa only [Function.comp_def, totalMassCLM_apply] using
        totalMassCLM.hasFDerivAt.comp_hasDerivWithinAt s (hu.hasDerivWithinAt_Ici hs)
    exact hd.sub_const C
  have hV_le : ∀ s ∈ Ico 0 T, V' s ≤ -P.minRemovalRate * V s := fun s hs ↦ by
    have h1 := totalMass_chemostatField_le P f₁ f₂ (hu.mem_domain (Ico_subset_Icc_self hs))
    have h2 : P.dilutionRate * P.feedConc - P.minRemovalRate * totalMass (u s) =
        -P.minRemovalRate * (totalMass (u s) - C) := by
      dsimp only [C]; field_simp [hP.minRemovalRate_pos.ne']; ring
    exact h1.trans_eq h2
  have hbound := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le ht
  simpa only [V, hu.apply_zero, sub_zero, neg_mul] using hbound

private lemma isCompact_boxCube_fin_three (B : ℝ) : IsCompact (boxCube (Fin 3) 0 B) := by
  by_cases hB : 0 ≤ B
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_boxCube (Fin 3) 0 B) ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨3 * B, fun x hx ↦ ?_⟩
    have hx' := mem_boxCube_iff.mp hx
    have hnn : x ∈ nonnegOrthant (Fin 3) := mem_nonnegOrthant_iff.mpr fun i ↦ (hx' i).1
    refine (norm_le_totalMass_of_mem_nonnegOrthant hnn).trans ?_
    rw [totalMass_def]; linarith [(hx' 0).2, (hx' 1).2, (hx' 2).2]
  · have hempty : boxCube (Fin 3) 0 B = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hB (((mem_boxCube_iff.mp hx) 0).1.trans ((mem_boxCube_iff.mp hx) 0).2)
    exact hempty ▸ isCompact_empty

/-- Under `P.HasPosRates` and `IsObligateMutualismGrowth` for `f₁` and `f₂`, every initial
state `u₀ ∈ ODE.nonnegOrthant (Fin 3)` admits a global forward ODE solution on `[0, ∞)` remaining
in `ODE.nonnegOrthant (Fin 3)`. -/
theorem exists_isGlobalForwardODESol_chemostatField {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u₀ : EuclideanSpace ℝ (Fin 3)} (hu₀ : u₀ ∈ nonnegOrthant (Fin 3)) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ u := by
  let C := P.dilutionRate * P.feedConc / P.minRemovalRate
  have hC_pos : 0 < C := div_pos (mul_pos hP.dilutionRate_pos hP.feedConc_pos) hP.minRemovalRate_pos
  let M₀ := max (totalMass u₀) C
  let B := M₀ + 1
  have hB : 0 ≤ B := by linarith [le_max_right (totalMass u₀) C]
  obtain ⟨U, _, hU_sub, _, hU_lip⟩ := exists_isOpen_contDiffOn_chemostatField P hf₁ hf₂
  have hbox_sub : boxCube (Fin 3) 0 B ⊆ nonnegOrthant (Fin 3) :=
    fun _ hx ↦ mem_nonnegOrthant_iff.mpr fun i ↦ (mem_boxCube_iff.mp hx i).1
  obtain ⟨L, hL⟩ :=
    (hU_lip.mono (hbox_sub.trans hU_sub)).exists_lipschitzOnWith_of_compact
      (isCompact_boxCube_fin_three B)
  let vClamp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ chemostatField P f₁ f₂ (clampCube hB y)
  have hvClamp_lip : LipschitzWith L vClamp :=
    LipschitzWith.of_dist_le_mul fun y z ↦
      (hL.dist_le_mul _ (clampCube_mem_boxCube hB y) _ (clampCube_mem_boxCube hB z)).trans <|
        mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one, one_mul] using
            (lipschitzWith_one_clampCube hB).dist_le_mul y z) L.2
  obtain ⟨u, hu_ray⟩ := exists_isGlobalODESolutionIci (f := fun _ ↦ vClamp)
    (L := fun _ ↦ (L : ℝ)) continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ y z ↦ hvClamp_lip.norm_sub_le y z) u₀
  have hu_univ : IsGlobalForwardODESol vClamp univ u₀ u :=
    isGlobalForwardODESol_univ_iff.mpr hu_ray
  have hu_nn : ∀ t ≥ 0, u t ∈ nonnegOrthant (Fin 3) := fun t ht ↦
    mem_nonnegOrthant_of_inward (v := fun _ ↦ vClamp) (L := (L : ℝ)) (a := 0) (b := t + 1)
      (hu_univ.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hu_univ.hasDerivAt hs.1)
      (hu_univ.apply_zero ▸ hu₀) (fun _ _ y z ↦ hvClamp_lip.norm_sub_le y z)
      (fun _ _ y _ _ hyi ↦ chemostatField_inward_nonnegOrthant hP hf₁ hf₂
        (hbox_sub (clampCube_mem_boxCube hB y)) (clampCube_apply_eq_left_of_le hB hyi.le))
      t ⟨ht, by linarith⟩
  have hu_mass_lt : ∀ t ≥ 0, totalMass (u t) < B := by
    intro T hT
    suffices hle : totalMass (u T) ≤ M₀ + 1 / 2 by dsimp only [B]; linarith
    by_contra hgt; push Not at hgt
    let φ : ℝ → ℝ := fun s ↦ totalMass (u s)
    have hφ_cont : ContinuousOn φ (Icc 0 T) :=
      totalMassCLM.continuous.comp_continuousOn (hu_univ.continuousOn.mono Icc_subset_Ici_self)
    let S : Set ℝ := {s ∈ Icc 0 T | M₀ + 1 / 2 ≤ φ s}
    have hS_closed : IsClosed S := hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar := sInf S
    have htstar_mem : tstar ∈ S :=
      hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hgt.le⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hφ0 : φ 0 ≤ M₀ := by dsimp only [φ, M₀]; rw [hu_univ.apply_zero]; exact le_max_left _ _
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by linarith [h0 ▸ htstar_mem.2]
    have hbefore : ∀ s ∈ Ico 0 tstar, φ s < M₀ + 1 / 2 := fun s hs ↦ by
      by_contra hge
      exact not_le_of_gt hs.2 (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩
        ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩)
    have hφ_tstar : φ tstar ≤ M₀ + 1 / 2 := by
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
      exact le_of_tendsto ((hφ_cont tstar htstar_mem.1).mono fun r (hr : r ∈ Ico 0 tstar) ↦
        ⟨hr.1, hr.2.le.trans htstar_mem.1.2⟩)
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hbefore r hr).le)
    have hu_box_tstar : ∀ s ∈ Icc 0 tstar, u s ∈ boxCube (Fin 3) 0 B := fun s hs ↦ by
      have hφs : φ s ≤ B := by
        rcases hs.2.eq_or_lt with hEq | hlt
        · rw [hEq]; dsimp only [B]; linarith
        · dsimp only [B]; linarith [hbefore s ⟨hs.1, hlt⟩]
      exact mem_boxCube_iff.mpr fun i ↦
        ⟨mem_nonnegOrthant_iff.mp (hu_nn s hs.1) i,
          (coord_le_totalMass (hu_nn s hs.1) i).trans hφs⟩
    have hu_loc : IsLocalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3))
        u₀ tstar u := by
      refine isLocalForwardODESol_iff.mpr
        ⟨htstar_pos.le, hu_univ.apply_zero, fun s hs ↦ hu_nn s hs.1, fun s hs ↦ ?_⟩
      have heq : vClamp (u s) = chemostatField P f₁ f₂ (u s) :=
        congrArg (chemostatField P f₁ f₂) (clampCube_eq_self hB (hu_box_tstar s hs))
      exact heq ▸ (hu_univ.restrict_Icc htstar_pos.le).hasDerivWithinAt hs
    have hexp := totalMass_sub_le_exp_of_isLocalForwardODESol hP hu_loc ⟨htstar_pos.le, le_rfl⟩
    have hexp_le_one : Real.exp (-P.minRemovalRate * tstar) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hP.minRemovalRate_pos])
    have hprod : (totalMass u₀ - C) * Real.exp (-P.minRemovalRate * tstar) ≤ M₀ - C :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (le_max_left _ _) C) (Real.exp_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hexp_le_one (sub_nonneg.mpr (le_max_right _ _))).trans_eq
          (mul_one _))
    have hφ_le_M₀ : φ tstar ≤ M₀ := by dsimp only [φ]; linarith
    linarith [htstar_mem.2]
  have hu_box : ∀ t ≥ 0, u t ∈ boxCube (Fin 3) 0 B := fun t ht ↦
    mem_boxCube_iff.mpr fun i ↦
      ⟨mem_nonnegOrthant_iff.mp (hu_nn t ht) i,
        (coord_le_totalMass (hu_nn t ht) i).trans (hu_mass_lt t ht).le⟩
  refine ⟨u, isGlobalForwardODESol_iff.mpr ⟨hu_univ.apply_zero, hu_nn, fun t ht ↦ ?_⟩⟩
  have heq : vClamp (u t) = chemostatField P f₁ f₂ (u t) :=
    congrArg (chemostatField P f₁ f₂) (clampCube_eq_self hB (hu_box t ht))
  exact heq ▸ hu_univ.hasDerivWithinAt ht

/-- **Forward uniqueness on `[0, ∞)`**: under `P.HasPosRates` and `IsObligateMutualismGrowth`
for `f₁` and `f₂`, any two global forward ODE solutions of `chemostatField P f₁ f₂` (with
arbitrary state-space constraints `Ω₁, Ω₂`, including `Set.univ`) starting at the same initial
state `u₀ ∈ ODE.nonnegOrthant (Fin 3)` coincide on `Set.Ici 0`. -/
theorem eqOn_Ici_of_isGlobalForwardODESol_chemostatField {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 3))} {u₀ : EuclideanSpace ℝ (Fin 3)}
    (hu₀ : u₀ ∈ nonnegOrthant (Fin 3)) {u u' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField P f₁ f₂) Ω₁ u₀ u)
    (hu' : IsGlobalForwardODESol (chemostatField P f₁ f₂) Ω₂ u₀ u') :
    EqOn u u' (Ici 0) := by
  obtain ⟨U, hU_open, hU_sub, -, hU_lip⟩ := exists_isOpen_contDiffOn_chemostatField P hf₁ hf₂
  obtain ⟨w, hw⟩ := exists_isGlobalForwardODESol_chemostatField hP hf₁ hf₂ hu₀
  have hwU := hw.mono_domain hU_sub
  have hwu := eqOn_Ici_of_isGlobalForwardODESol_open hU_open hU_lip hwU
    (hu.mono_domain (subset_univ _))
  have hwu' := eqOn_Ici_of_isGlobalForwardODESol_open hU_open hU_lip hwU
    (hu'.mono_domain (subset_univ _))
  exact fun t ht ↦ (hwu ht).symm.trans (hwu' ht)

/-- Under `P.HasPosRates` and `IsObligateMutualismGrowth` for `f₁` and `f₂`, the nonnegative
orthant `ODE.nonnegOrthant (Fin 3)` is positively invariant for `chemostatField P f₁ f₂`. -/
theorem isPositivelyInvariant_nonnegOrthant_chemostatField {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    IsPositivelyInvariant (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) := by
  rw [isPositivelyInvariant_iff]
  intro x hx hx0 t ht
  obtain ⟨w, hw⟩ := exists_isGlobalForwardODESol_chemostatField hP hf₁ hf₂ hx0
  exact (eqOn_Ici_of_isGlobalForwardODESol_chemostatField hP hf₁ hf₂ hx0 hx hw ht) ▸
    hw.mem_domain ht

/-- Under `P.HasPosRates` and `IsObligateMutualismGrowth` for `f₁` and `f₂`, a curve starting
at `u₀ ∈ ODE.nonnegOrthant (Fin 3)` is a global forward ODE solution of `chemostatField P f₁ f₂`
in `ODE.nonnegOrthant (Fin 3)` if and only if it is a global forward ODE solution in `Set.univ`. -/
theorem isGlobalForwardODESol_chemostatField_nonnegOrthant_iff_univ {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u₀ : EuclideanSpace ℝ (Fin 3)} (hu₀ : u₀ ∈ nonnegOrthant (Fin 3))
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ u ↔
      IsGlobalForwardODESol (chemostatField P f₁ f₂) univ u₀ u := by
  refine ⟨fun hu ↦ hu.mono_domain (subset_univ _), fun hu ↦ ?_⟩
  have hinv := isPositivelyInvariant_nonnegOrthant_chemostatField hP hf₁ hf₂
  rw [isPositivelyInvariant_iff] at hinv
  exact isGlobalForwardODESol_iff.mpr
    ⟨hu.apply_zero, fun t ht ↦ hinv u (hu.apply_zero.symm ▸ hu) (hu.apply_zero ▸ hu₀) t ht,
      fun t ht ↦ hu.hasDerivWithinAt ht⟩

/-- **Exponential total-mass dissipation**: along any global forward trajectory `u` of
`chemostatField P f₁ f₂` in `ODE.nonnegOrthant (Fin 3)` under `P.HasPosRates`,
`totalMass (u t) - D * S_in / D_min ≤ (totalMass u₀ - D * S_in / D_min) * exp (-D_min * t)` for
all `t ≥ 0`. -/
theorem totalMass_sub_le_exp_of_isGlobalForwardODESol {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    totalMass (u t) - P.dilutionRate * P.feedConc / P.minRemovalRate ≤
      (totalMass u₀ - P.dilutionRate * P.feedConc / P.minRemovalRate) *
        Real.exp (-P.minRemovalRate * t) :=
  totalMass_sub_le_exp_of_isLocalForwardODESol hP (hu.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- Along any global forward trajectory `u` of `chemostatField P f₁ f₂` in
`ODE.nonnegOrthant (Fin 3)` under `P.HasPosRates`, `totalMass (u t)` never exceeds
`max (totalMass u₀) (P.dilutionRate * P.feedConc / P.minRemovalRate)`. -/
theorem totalMass_le_max_of_isGlobalForwardODESol {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    totalMass (u t) ≤
      max (totalMass u₀) (P.dilutionRate * P.feedConc / P.minRemovalRate) := by
  let C := P.dilutionRate * P.feedConc / P.minRemovalRate
  have hexp := totalMass_sub_le_exp_of_isGlobalForwardODESol hP hu ht
  have hexp_le_one : Real.exp (-P.minRemovalRate * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hP.minRemovalRate_pos])
  have hprod : (totalMass u₀ - C) * Real.exp (-P.minRemovalRate * t) ≤ max (totalMass u₀) C - C :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_right (le_max_left _ _) C) (Real.exp_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hexp_le_one (sub_nonneg.mpr (le_max_right _ _))).trans_eq
        (mul_one _))
  change totalMass (u t) ≤ max (totalMass u₀) C
  linarith

/-- **Forward norm boundedness**: under `P.HasPosRates`, every global forward trajectory `u` of
`chemostatField P f₁ f₂` in `ODE.nonnegOrthant (Fin 3)` is uniformly bounded in Euclidean norm
on `[0, ∞)`. -/
theorem bddAbove_norm_of_isGlobalForwardODESol {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ u) :
    ∃ M ≥ 0, ∀ t ≥ 0, ‖u t‖ ≤ M := by
  let C := P.dilutionRate * P.feedConc / P.minRemovalRate
  have hC_pos : 0 < C := div_pos (mul_pos hP.dilutionRate_pos hP.feedConc_pos) hP.minRemovalRate_pos
  refine ⟨max (totalMass u₀) C, hC_pos.le.trans (le_max_right _ _), fun t ht ↦ ?_⟩
  exact (norm_le_totalMass_of_mem_nonnegOrthant (hu.mem_domain ht)).trans
    (totalMass_le_max_of_isGlobalForwardODESol hP hu ht)

/-- The absorbing simplex `chemostatAttractorSet P` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_chemostatAttractorSet (P : ChemostatParams) :
    IsClosed (chemostatAttractorSet P) := by
  have heq : chemostatAttractorSet P = nonnegOrthant (Fin 3) ∩
      {u | totalMassCLM u ≤ P.dilutionRate * P.feedConc / P.minRemovalRate} := by ext u; simp
  rw [heq]
  exact (isClosed_nonnegOrthant (Fin 3)).inter
    (isClosed_le totalMassCLM.continuous continuous_const)

/-- The absorbing simplex `chemostatAttractorSet P` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_chemostatAttractorSet (P : ChemostatParams) :
    IsCompact (chemostatAttractorSet P) := by
  let R := P.dilutionRate * P.feedConc / P.minRemovalRate
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_chemostatAttractorSet P) ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun u hu ↦ ?_⟩
  obtain ⟨hunn, humass⟩ := mem_chemostatAttractorSet_iff.mp hu
  exact (norm_le_totalMass_of_mem_nonnegOrthant hunn).trans (humass.trans (le_max_left R 0))

/-- Under `P.HasPosRates`, the washout state `washoutEquilibrium P` belongs to
`chemostatAttractorSet P`. -/
theorem washoutEquilibrium_mem_chemostatAttractorSet {P : ChemostatParams} (hP : P.HasPosRates) :
    washoutEquilibrium P ∈ chemostatAttractorSet P := by
  rw [mem_chemostatAttractorSet_iff, washoutEquilibrium_def, mem_nonnegOrthant_chemostatVec_iff,
    totalMass_chemostatVec, add_zero, add_zero, le_div_iff₀ hP.minRemovalRate_pos]
  refine ⟨⟨hP.feedConc_pos.le, le_rfl, le_rfl⟩, ?_⟩
  linarith [mul_le_mul_of_nonneg_left P.minRemovalRate_le_dilutionRate hP.feedConc_pos.le]

/-- Under `P.HasPosRates`, the simplex `chemostatAttractorSet P` is forward invariant on
`ODE.nonnegOrthant (Fin 3)` for `chemostatField P f₁ f₂`. -/
theorem isForwardInvariantOn_chemostatAttractorSet {P : ChemostatParams} (hP : P.HasPosRates)
    (f₁ f₂ : ℝ × ℝ → ℝ) :
    IsForwardInvariantOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3))
      (chemostatAttractorSet P) := by
  rw [isForwardInvariantOn_iff]
  intro u₀ hu₀ u hu t ht
  obtain ⟨_, hm₀⟩ := mem_chemostatAttractorSet_iff.mp hu₀
  refine mem_chemostatAttractorSet_iff.mpr ⟨hu.mem_domain ht, ?_⟩
  exact (totalMass_le_max_of_isGlobalForwardODESol hP hu ht).trans (max_le hm₀ le_rfl)

/-- Under `P.HasPosRates` and `IsObligateMutualismGrowth` for `f₁` and `f₂`, the simplex
`chemostatAttractorSet P` is positively invariant on `Set.univ` for
`chemostatField P f₁ f₂`. -/
theorem isPositivelyInvariant_chemostatAttractorSet {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂) :
    IsPositivelyInvariant (chemostatField P f₁ f₂) (chemostatAttractorSet P) := by
  rw [isPositivelyInvariant_iff]
  intro u hu hu₀ t ht
  have hunn₀ : u 0 ∈ nonnegOrthant (Fin 3) := (mem_chemostatAttractorSet_iff.mp hu₀).1
  have hu_nn : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) (u 0) u :=
    (isGlobalForwardODESol_chemostatField_nonnegOrthant_iff_univ hP hf₁ hf₂ hunn₀).mpr hu
  have hinv := isForwardInvariantOn_chemostatAttractorSet hP f₁ f₂
  rw [isForwardInvariantOn_iff] at hinv
  exact hinv (u 0) hu₀ u hu_nn t ht

/-- For any state `u ∈ ODE.nonnegOrthant (Fin 3)` under `P.HasPosRates`, the distance from `u` to
`chemostatAttractorSet P` is bounded above by
`max 0 (totalMass u - P.dilutionRate * P.feedConc / P.minRemovalRate)`. -/
theorem infDist_chemostatAttractorSet_le_max_sub {P : ChemostatParams} (hP : P.HasPosRates)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ nonnegOrthant (Fin 3)) :
    infDist u (chemostatAttractorSet P) ≤
      max 0 (totalMass u - P.dilutionRate * P.feedConc / P.minRemovalRate) := by
  let C := P.dilutionRate * P.feedConc / P.minRemovalRate
  have hC_pos : 0 < C := div_pos (mul_pos hP.dilutionRate_pos hP.feedConc_pos) hP.minRemovalRate_pos
  rcases le_or_gt (totalMass u) C with hle | hgt
  · rw [infDist_zero_of_mem (mem_chemostatAttractorSet_iff.mpr ⟨hu, hle⟩)]
    exact le_max_left 0 _
  · have htm_pos : 0 < totalMass u := hC_pos.trans hgt
    let w := (C / totalMass u) • u
    have hw_nn : w ∈ nonnegOrthant (Fin 3) := mem_nonnegOrthant_iff.mpr fun i ↦ by
      dsimp only [w]; rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (div_nonneg hC_pos.le htm_pos.le) (mem_nonnegOrthant_iff.mp hu i)
    have hw_mass : totalMass w ≤ C := by
      dsimp only [w]; rw [totalMass_smul, div_mul_cancel₀ C htm_pos.ne']
    have hw_mem : w ∈ chemostatAttractorSet P := mem_chemostatAttractorSet_iff.mpr ⟨hw_nn, hw_mass⟩
    have hdiff : u - w = ((totalMass u - C) / totalMass u) • u := by
      dsimp only [w]
      nth_rw 1 [← one_smul ℝ u]
      rw [← sub_smul]
      congr 1; field_simp [htm_pos.ne']
    have hdist : dist u w ≤ totalMass u - C := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg
        (div_nonneg (sub_nonneg.mpr hgt.le) htm_pos.le)]
      calc ((totalMass u - C) / totalMass u) * ‖u‖
        _ ≤ ((totalMass u - C) / totalMass u) * totalMass u :=
            mul_le_mul_of_nonneg_left (norm_le_totalMass_of_mem_nonnegOrthant hu)
              (div_nonneg (sub_nonneg.mpr hgt.le) htm_pos.le)
        _ = totalMass u - C := div_mul_cancel₀ _ htm_pos.ne'
    exact (infDist_le_dist_of_mem hw_mem).trans (hdist.trans (le_max_right 0 _))

/-- **Exponential convergence to `Ω`**: under `P.HasPosRates`, every global forward trajectory `u`
of `chemostatField P f₁ f₂` in `ODE.nonnegOrthant (Fin 3)` satisfies
`infDist (u t) (chemostatAttractorSet P) ≤ max 0 (totalMass u₀ - D * S_in / D_min) *
exp (-D_min * t)` for all `t ≥ 0`. -/
theorem infDist_chemostatAttractorSet_le_exp {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    infDist (u t) (chemostatAttractorSet P) ≤
      max 0 (totalMass u₀ - P.dilutionRate * P.feedConc / P.minRemovalRate) *
        Real.exp (-P.minRemovalRate * t) := by
  refine (infDist_chemostatAttractorSet_le_max_sub hP (hu.mem_domain ht)).trans ?_
  refine max_le (mul_nonneg (le_max_left 0 _) (Real.exp_nonneg _)) ?_
  exact (totalMass_sub_le_exp_of_isGlobalForwardODESol hP hu ht).trans
    (mul_le_mul_of_nonneg_right (le_max_right 0 _) (Real.exp_nonneg _))

/-- **Global attractivity of `Ω`**: under `P.HasPosRates`, for every global forward trajectory `u`
of `chemostatField P f₁ f₂` in `ODE.nonnegOrthant (Fin 3)`,
`infDist (u t) (chemostatAttractorSet P) → 0` as `t → +∞`. -/
theorem tendsto_infDist_chemostatAttractorSet_zero {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ u) :
    Tendsto (fun t ↦ infDist (u t) (chemostatAttractorSet P)) atTop (𝓝 0) := by
  let A := max 0 (totalMass u₀ - P.dilutionRate * P.feedConc / P.minRemovalRate)
  have hneg : Tendsto (fun t : ℝ ↦ -P.minRemovalRate * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hP.minRemovalRate_pos) tendsto_id
  have hexp0 : Tendsto (fun t : ℝ ↦ A * Real.exp (-P.minRemovalRate * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul A
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ infDist_nonneg)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact infDist_chemostatAttractorSet_le_exp hP hu ht)
    hexp0

private theorem max_totalMass_sub_le_three_infDist {P : ChemostatParams} (hP : P.HasPosRates)
    (u₀ : EuclideanSpace ℝ (Fin 3)) :
    max 0 (totalMass u₀ - P.dilutionRate * P.feedConc / P.minRemovalRate) ≤
      3 * infDist u₀ (chemostatAttractorSet P) := by
  refine max_le (mul_nonneg (by norm_num) infDist_nonneg) ?_
  have hne : (chemostatAttractorSet P).Nonempty :=
    ⟨washoutEquilibrium P, washoutEquilibrium_mem_chemostatAttractorSet hP⟩
  rw [show (3 : ℝ) * infDist u₀ (chemostatAttractorSet P) =
      3 * (infDist u₀ (chemostatAttractorSet P)) by rfl]
  suffices h : infDist u₀ (chemostatAttractorSet P) ≥
      (totalMass u₀ - P.dilutionRate * P.feedConc / P.minRemovalRate) / 3 by linarith
  refine le_infDist hne |>.mpr fun w hw ↦ ?_
  have hw_mass : totalMass w ≤ P.dilutionRate * P.feedConc / P.minRemovalRate :=
    (mem_chemostatAttractorSet_iff.mp hw).2
  have hcoord (i : Fin 3) : u₀ i - w i ≤ dist u₀ w := by
    have hle : |u₀ i - w i| ≤ ‖u₀ - w‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u₀ - w) i
    rw [dist_eq_norm]; exact (le_abs_self _).trans hle
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
  rw [totalMass_def] at hw_mass ⊢
  linarith

/-- **Set exponential stability of `Ω` on `ODE.nonnegOrthant (Fin 3)`**: under `P.HasPosRates`,
`chemostatAttractorSet P` satisfies `ODE.IsSetExpStableOn` (with uniform decay rate
`P.minRemovalRate` and constant `3`). -/
theorem isSetExpStableOn_chemostatAttractorSet {P : ChemostatParams} (hP : P.HasPosRates)
    (f₁ f₂ : ℝ × ℝ → ℝ) :
    IsSetExpStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3))
      (chemostatAttractorSet P) := by
  rw [isSetExpStableOn_iff]
  refine ⟨1, zero_lt_one, 3, by norm_num, P.minRemovalRate, hP.minRemovalRate_pos,
    fun u₀ _ _ u hu t ht ↦ (infDist_chemostatAttractorSet_le_exp hP hu ht).trans
      (mul_le_mul_of_nonneg_right (max_totalMass_sub_le_three_infDist hP u₀) (Real.exp_nonneg _))⟩

/-- **Set asymptotic stability of `Ω` on `ODE.nonnegOrthant (Fin 3)`**: under `P.HasPosRates`,
`chemostatAttractorSet P` satisfies `ODE.IsSetAsympStableOn`. -/
theorem isSetAsympStableOn_chemostatAttractorSet {P : ChemostatParams} (hP : P.HasPosRates)
    (f₁ f₂ : ℝ × ℝ → ℝ) :
    IsSetAsympStableOn (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3))
      (chemostatAttractorSet P) :=
  (isSetExpStableOn_chemostatAttractorSet hP f₁ f₂).isSetAsympStableOn

/-! ### 4. Equilibrium Structure, Single-Species Exclusion, and Reduced Coexistence System -/

/-- Coordinatewise characterization of `chemostatField P f₁ f₂ u = 0` corresponding to the
steady-state algebraic system. -/
@[grind =]
theorem chemostatField_eq_zero_iff {P : ChemostatParams} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} :
    chemostatField P f₁ f₂ u = 0 ↔
      P.dilutionRate * (P.feedConc - u 0) - f₁ (u 0, u 2) * u 1 - f₂ (u 0, u 1) * u 2 = 0 ∧
        (f₁ (u 0, u 2) - P.removalRateOne) * u 1 = 0 ∧
        (f₂ (u 0, u 1) - P.removalRateTwo) * u 2 = 0 := by
  rw [chemostatField_def, ← chemostatVec_zero, chemostatVec_ext_iff]

/-- The chemostat vector field `chemostatField P f₁ f₂` vanishes identically at
`washoutEquilibrium P`. -/
@[simp]
theorem chemostatField_washoutEquilibrium (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ) :
    chemostatField P f₁ f₂ (washoutEquilibrium P) = 0 := by
  rw [chemostatField_eq_zero_iff, washoutEquilibrium_apply_zero, washoutEquilibrium_apply_one,
    washoutEquilibrium_apply_two]
  simp only [sub_self, mul_zero, and_self]

/-- Whenever `0 ≤ P.feedConc`, `washoutEquilibrium P` is a nonnegative equilibrium of
`chemostatField P f₁ f₂`. -/
theorem isChemostatEquilibrium_washoutEquilibrium {P : ChemostatParams} {f₁ f₂ : ℝ × ℝ → ℝ}
    (hfeed : 0 ≤ P.feedConc) :
    IsChemostatEquilibrium P f₁ f₂ (washoutEquilibrium P) := by
  rw [isChemostatEquilibrium_iff, chemostatField_washoutEquilibrium, washoutEquilibrium_def,
    mem_nonnegOrthant_chemostatVec_iff]
  exact ⟨⟨hfeed, le_rfl, le_rfl⟩, rfl⟩

/-- The washout equilibrium `washoutEquilibrium P` is never a positive coexistence
equilibrium. -/
@[simp]
theorem not_isPositiveEquilibrium_washoutEquilibrium (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ) :
    ¬ IsPositiveEquilibrium P f₁ f₂ (washoutEquilibrium P) := by
  rw [isPositiveEquilibrium_iff, washoutEquilibrium_apply_one]
  exact fun ⟨_, h1, _⟩ ↦ lt_irrefl 0 h1

/-- Every positive coexistence equilibrium `IsPositiveEquilibrium` is a nonnegative chemostat
equilibrium `IsChemostatEquilibrium`. -/
theorem IsPositiveEquilibrium.isChemostatEquilibrium {P : ChemostatParams} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    IsChemostatEquilibrium P f₁ f₂ u := by
  obtain ⟨h0, h1, h2, hf⟩ := isPositiveEquilibrium_iff.mp hu
  exact isChemostatEquilibrium_iff.mpr
    ⟨mem_nonnegOrthant_fin_three_iff.mpr ⟨h0.le, h1.le, h2.le⟩, hf⟩

/-- Under `P.HasPosRates`, every nonnegative equilibrium `IsChemostatEquilibrium` lies inside
the absorbing simplex `chemostatAttractorSet P`. -/
theorem IsChemostatEquilibrium.mem_chemostatAttractorSet {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} (hu : IsChemostatEquilibrium P f₁ f₂ u) :
    u ∈ chemostatAttractorSet P := by
  obtain ⟨hunn, hfield⟩ := isChemostatEquilibrium_iff.mp hu
  have hle := totalMass_chemostatField_le P f₁ f₂ hunn
  rw [hfield, totalMass_zero] at hle
  refine mem_chemostatAttractorSet_iff.mpr ⟨hunn, (le_div_iff₀ hP.minRemovalRate_pos).mpr ?_⟩
  linarith

/-- Under `P.HasPosRates`, every positive coexistence equilibrium `IsPositiveEquilibrium` lies
inside `chemostatAttractorSet P`. -/
theorem IsPositiveEquilibrium.mem_chemostatAttractorSet {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    u ∈ chemostatAttractorSet P :=
  hu.isChemostatEquilibrium.mem_chemostatAttractorSet hP

/-- **Single-species equilibrium exclusion**: under `P.HasPosRates` and
`IsObligateMutualismGrowth` for `f₁` and `f₂`, at any nonnegative equilibrium `u` of
`chemostatField P f₁ f₂`, `u 1 = 0` holds if and only if `u 2 = 0`. -/
theorem apply_one_eq_zero_iff_apply_two_eq_zero_of_isChemostatEquilibrium {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsChemostatEquilibrium P f₁ f₂ u) :
    u 1 = 0 ↔ u 2 = 0 := by
  obtain ⟨hunn, hfield⟩ := isChemostatEquilibrium_iff.mp hu
  obtain ⟨hu0, -, -⟩ := mem_nonnegOrthant_fin_three_iff.mp hunn
  obtain ⟨-, h1, h2⟩ := chemostatField_eq_zero_iff.mp hfield
  refine ⟨fun hu1 ↦ ?_, fun hu2 ↦ ?_⟩
  · rw [hu1, hf₂.zero_right hu0, zero_sub, neg_mul, neg_eq_zero, mul_eq_zero] at h2
    exact h2.resolve_left hP.removalRateTwo_pos.ne'
  · rw [hu2, hf₁.zero_right hu0, zero_sub, neg_mul, neg_eq_zero, mul_eq_zero] at h1
    exact h1.resolve_left hP.removalRateOne_pos.ne'

/-- **Equilibrium dichotomy**: under `P.HasPosRates` and `IsObligateMutualismGrowth` for `f₁`
and `f₂`, `u` is a nonnegative equilibrium of `chemostatField P f₁ f₂` if and only if
`u = washoutEquilibrium P` or `IsPositiveEquilibrium P f₁ f₂ u`. -/
theorem isChemostatEquilibrium_iff_eq_washout_or_isPositiveEquilibrium {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} :
    IsChemostatEquilibrium P f₁ f₂ u ↔
      u = washoutEquilibrium P ∨ IsPositiveEquilibrium P f₁ f₂ u := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨hunn, hfield⟩ := isChemostatEquilibrium_iff.mp hu
    obtain ⟨hu0, hu1, hu2⟩ := mem_nonnegOrthant_fin_three_iff.mp hunn
    obtain ⟨h0, h1, -⟩ := chemostatField_eq_zero_iff.mp hfield
    by_cases h10 : u 1 = 0
    · left
      have h20 : u 2 = 0 :=
        (apply_one_eq_zero_iff_apply_two_eq_zero_of_isChemostatEquilibrium hP hf₁ hf₂ hu).mp h10
      rw [h10, h20, mul_zero, mul_zero, sub_zero, sub_zero, mul_eq_zero] at h0
      have hu0_eq : u 0 = P.feedConc :=
        (sub_eq_zero.mp (h0.resolve_left hP.dilutionRate_pos.ne')).symm
      rw [← chemostatVec_eta u, hu0_eq, h10, h20, washoutEquilibrium_def]
    · right
      have h20 : u 2 ≠ 0 := fun h20 ↦
        h10 ((apply_one_eq_zero_iff_apply_two_eq_zero_of_isChemostatEquilibrium hP hf₁ hf₂ hu).mpr
          h20)
      have h0_ne : u 0 ≠ 0 := fun h00 ↦ by
        rw [h00, hf₁.zero_left hu2, zero_sub, neg_mul, neg_eq_zero, mul_eq_zero] at h1
        exact h1.elim hP.removalRateOne_pos.ne' h10
      exact isPositiveEquilibrium_iff.mpr
        ⟨hu0.lt_of_ne' h0_ne, hu1.lt_of_ne' h10, hu2.lt_of_ne' h20, hfield⟩
  · rintro (rfl | hpos)
    · exact isChemostatEquilibrium_washoutEquilibrium hP.feedConc_pos.le
    · exact hpos.isChemostatEquilibrium

/-- **Reduced planar characterization of positive coexistence equilibria**: under `P.HasPosRates`,
`IsPositiveEquilibrium P f₁ f₂ u` holds if and only if `(u 1, u 2)` belongs to
`interior (chemostatSimplexM P)`, `u 0 = equilibriumSubstrate P (u 1) (u 2)`,
`f₁ (u 0, u 2) = P.removalRateOne`, and `f₂ (u 0, u 1) = P.removalRateTwo`. -/
theorem isPositiveEquilibrium_iff_reduced {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} :
    IsPositiveEquilibrium P f₁ f₂ u ↔
      (u 1, u 2) ∈ interior (chemostatSimplexM P) ∧
        u 0 = equilibriumSubstrate P (u 1) (u 2) ∧
        f₁ (u 0, u 2) = P.removalRateOne ∧
        f₂ (u 0, u 1) = P.removalRateTwo := by
  rw [isPositiveEquilibrium_iff, interior_chemostatSimplexM hP]
  have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
  refine ⟨fun ⟨hu0, hu1, hu2, hfield⟩ ↦ ?_, fun ⟨⟨hu1, hu2, hlt⟩, hu0_eq, hf1, hf2⟩ ↦ ?_⟩
  · obtain ⟨hc0, hc1, hc2⟩ := chemostatField_eq_zero_iff.mp hfield
    have hf1 : f₁ (u 0, u 2) = P.removalRateOne :=
      sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hu1.ne')
    have hf2 : f₂ (u 0, u 1) = P.removalRateTwo :=
      sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right hu2.ne')
    rw [hf1, hf2] at hc0
    have hu0_eq : u 0 = equilibriumSubstrate P (u 1) (u 2) := by
      rw [equilibriumSubstrate_def]; apply mul_left_cancel₀ hd; field_simp [hd]; linarith
    have hlt : (P.removalRateOne / P.dilutionRate) * u 1 +
        (P.removalRateTwo / P.dilutionRate) * u 2 < P.feedConc := by
      rw [hu0_eq, equilibriumSubstrate_def] at hu0; linarith
    exact ⟨⟨hu1, hu2, hlt⟩, hu0_eq, hf1, hf2⟩
  · have hu0 : 0 < u 0 := by rw [hu0_eq, equilibriumSubstrate_def]; linarith
    refine ⟨hu0, hu1, hu2, chemostatField_eq_zero_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [hf1, hf2, hu0_eq, equilibriumSubstrate_def]; field_simp [hd]; ring
    · rw [hf1, sub_self, zero_mul]
    · rw [hf2, sub_self, zero_mul]

/-- The substrate component `u 0` of any positive coexistence equilibrium `u` is strictly
positive. -/
theorem IsPositiveEquilibrium.apply_zero_pos {P : ChemostatParams} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) : 0 < u 0 :=
  (isPositiveEquilibrium_iff.mp hu).1

/-- Under `P.HasPosRates`, the substrate component `u 0` of any positive coexistence equilibrium `u`
is strictly less than `P.feedConc`. -/
theorem IsPositiveEquilibrium.apply_zero_lt_feedConc {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 3)} (hu : IsPositiveEquilibrium P f₁ f₂ u) :
    u 0 < P.feedConc := by
  obtain ⟨hm, hu0_eq, -, -⟩ := (isPositiveEquilibrium_iff_reduced hP).mp hu
  rw [interior_chemostatSimplexM hP] at hm
  obtain ⟨hu1, hu2, -⟩ := hm
  rw [hu0_eq, equilibriumSubstrate_def]
  linarith [mul_pos (div_pos hP.removalRateOne_pos hP.dilutionRate_pos) hu1,
    mul_pos (div_pos hP.removalRateTwo_pos hP.dilutionRate_pos) hu2]

/-- Explicit `chemostatVec` characterization of positive coexistence equilibria with substrate
component `equilibriumSubstrate P x₁ x₂`. -/
theorem isPositiveEquilibrium_chemostatVec_iff {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} {x₁ x₂ : ℝ} :
    IsPositiveEquilibrium P f₁ f₂ (chemostatVec (equilibriumSubstrate P x₁ x₂) x₁ x₂) ↔
      (x₁, x₂) ∈ interior (chemostatSimplexM P) ∧
        f₁ (equilibriumSubstrate P x₁ x₂, x₂) = P.removalRateOne ∧
        f₂ (equilibriumSubstrate P x₁ x₂, x₁) = P.removalRateTwo := by
  rw [isPositiveEquilibrium_iff_reduced hP, chemostatVec_apply_zero, chemostatVec_apply_one,
    chemostatVec_apply_two]
  simp only [true_and]

/-- Under `P.HasPosRates`, a positive coexistence equilibrium of `chemostatField P f₁ f₂`
exists if and only if the reduced planar system has a solution `(x₁, x₂)` in
`interior (chemostatSimplexM P)`. -/
theorem exists_isPositiveEquilibrium_iff {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} :
    (∃ u : EuclideanSpace ℝ (Fin 3), IsPositiveEquilibrium P f₁ f₂ u) ↔
      ∃ p ∈ interior (chemostatSimplexM P),
        f₁ (equilibriumSubstrate P p.1 p.2, p.2) = P.removalRateOne ∧
        f₂ (equilibriumSubstrate P p.1 p.2, p.1) = P.removalRateTwo := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨⟨x₁, x₂⟩, hp, hf1, hf2⟩ ↦ ?_⟩
  · obtain ⟨hm, hu0_eq, hf1, hf2⟩ := (isPositiveEquilibrium_iff_reduced hP).mp hu
    rw [hu0_eq] at hf1 hf2
    exact ⟨(u 1, u 2), hm, hf1, hf2⟩
  · exact ⟨chemostatVec (equilibriumSubstrate P x₁ x₂) x₁ x₂,
      (isPositiveEquilibrium_chemostatVec_iff hP).mpr ⟨hp, hf1, hf2⟩⟩

end Papers.arxiv_2603_11002
