module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Papers.arxiv_2609_29469.UnitLattice

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discreteness, Full-Lattice Structure, and Covolume of `Γ_U`

This module proves that the logarithmic-angular lattices `Γ_U ≤ Γ ⊆ ℝ^d` are discrete full
`ℤ`-lattices (`IsZLattice ℝ`) and establishes the relative index bound `[Γ : Γ_U] ≤ [Z_Λˣ : U]`
and covolume bound `covolume Γ_U ≤ [Z_Λˣ : U] * covolume Γ` from Sections 2 and 4 of Dhanda,
Flynn, and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.instDiscreteTopology_gammaLattice`,
  `Papers.arxiv_2609_29469.instIsZLattice_gammaLattice`: discreteness and full-lattice
  property of `Γ = gammaLattice hd hdim Λ`.
* `Papers.arxiv_2609_29469.instDiscreteTopology_gammaSublattice`,
  `Papers.arxiv_2609_29469.instIsZLattice_gammaSublattice`: discreteness and full-lattice
  property of `Γ_U = gammaSublattice hd hdim U` for finite-index `U ≤ Z_Λˣ`.
* `Papers.arxiv_2609_29469.relIndex_gammaSublattice_le`,
  `Papers.arxiv_2609_29469.covolume_gammaSublattice_le`: relative index and covolume bounds for
  `Γ_U`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 2 (`lem.Balance`, lines 250–267):
  `instDiscreteTopology_gammaLattice`, `instIsZLattice_gammaLattice`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 4 (lines 336–339):
  `instDiscreteTopology_gammaSublattice`, `instIsZLattice_gammaSublattice`,
  `relIndex_gammaSublattice_le`, `covolume_gammaSublattice_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units

namespace Papers.arxiv_2609_29469

section GammaSublattice

private lemma logEmbedding_norm_lt_of_gamma_ball {d : ℕ} (hd : 0 < d)
    {K : IntermediateField ℚ ℝ} [NumberField K] [DecidableEq (InfinitePlace K)]
    (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} {x : Fin d → ℝ}
    {u : (multiplierRing Λ)ˣ} (hx : IsGammaWitness hd hdim x u) {δ r₀ : ℝ} (hδ : 0 < δ)
    (hx_coord : ∀ i : Fin d, |x i| ≤ δ) (hr₀ : 4 * ((d : ℝ) + 1) * δ ≤ r₀) :
    ‖NumberField.Units.logEmbedding K (Additive.ofMul (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ))‖ <
      r₀ := by
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by positivity) hr₀
  rw [pi_norm_lt_iff hr₀_pos]
  intro w
  rw [Real.norm_eq_abs, dirichletUnitTheorem.logEmbedding_component, abs_mul, Nat.abs_cast]
  have hlog_u : |Real.log ((u : K) : ℝ)| ≤ δ := by
    have h0 := hx_coord (gammaIndexEquiv hd hdim (Sum.inl ()))
    rwa [hx.1] at h0
  have hlam_bound : ∀ k : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K),
      |lambdaCoord hdim u k| ≤ (d : ℝ) * δ :=
    abs_lambdaCoord_le_of_forall hd hdim u hδ.le fun k ↦ by
      have hk := hx_coord (gammaIndexEquiv hd hdim (Sum.inr (Sum.inl k)))
      rwa [hx.2.1 k] at hk
  have hmult_le : (w.1.mult : ℝ) ≤ 2 := by rw [InfinitePlace.mult]; split_ifs <;> norm_num
  have hd1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)
  have hinvd : |(1 / (d : ℝ)) * Real.log ((u : K) : ℝ)| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (d : ℝ)) * |Real.log ((u : K) : ℝ)| ≤ 1 * δ :=
          mul_le_mul hd1 hlog_u (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  obtain ⟨s, hs⟩ := (infinitePlaceSumEquiv K).surjective w.1
  have hlog_w : |Real.log (w.1 ((multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) : K))| ≤
      ((d : ℝ) + 1) * δ := by
    rw [← hs, coe_coe_multiplierUnitsEquiv]
    rcases s with ⟨⟩ | (k | j)
    · rw [infinitePlaceSumEquiv_inl, ← InfinitePlace.norm_embedding_eq, embedding_realPlace]
      have hval : ‖(Complex.ofRealHom.comp K.val.toRingHom) (u : K)‖ = |((u : K) : ℝ)| := by
        change ‖(((u : K) : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hval, Real.log_abs]
      have hd1_le : (1 : ℝ) ≤ (d : ℝ) + 1 := by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
      exact hlog_u.trans (le_mul_of_one_le_left hδ.le hd1_le)
    · rw [infinitePlaceSumEquiv_inr_inl, ← InfinitePlace.norm_embedding_eq,
        ← sigmaConj_real hdim k,
        show Real.log ‖sigmaConj hdim (realIdx hdim k) (u : K)‖ =
          lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) k) -
            (1 / (d : ℝ)) * Real.log ((u : K) : ℝ) by rw [lambdaCoord_castAdd]; ring]
      exact (abs_sub _ _).trans (by linarith [hlam_bound (Fin.castAdd (nrComplexPlaces K) k)])
    · rw [infinitePlaceSumEquiv_inr_inr, ← InfinitePlace.norm_embedding_eq,
        ← sigmaConj_complex_pos hdim j,
        show Real.log ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ =
          lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) -
            (1 / (d : ℝ)) * Real.log ((u : K) : ℝ) by rw [lambdaCoord_natAdd]; ring]
      exact (abs_sub _ _).trans (by linarith [hlam_bound (Fin.natAdd (nrRealPlaces K - 1) j)])
  have hmul : (w.1.mult : ℝ) * |Real.log (w.1 ((multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) : K))| ≤
      2 * (((d : ℝ) + 1) * δ) :=
    mul_le_mul hmult_le hlog_w (abs_nonneg _) (by positivity)
  linarith [show 0 < 2 * (((d : ℝ) + 1) * δ) by positivity]

/-- The full logarithmic-angular lattice `Γ` is discrete in `Fin d → ℝ`. -/
instance instDiscreteTopology_gammaLattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) :
    DiscreteTopology (gammaLattice hd hdim Λ) := by
  classical
  have hopen : IsOpen ({0} : Set (multiplierUnitLattice Λ)) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU_open, hU_eq⟩ := hopen
  have h0U : (0 : dirichletUnitTheorem.logSpace K) ∈ U := by
    have h0' : (0 : multiplierUnitLattice Λ) ∈ Subtype.val ⁻¹' U := hU_eq ▸ Set.mem_singleton 0
    exact h0'
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  let δ : ℝ := min (r₀ / (4 * ((d : ℝ) + 1))) 1
  have hδ_pos : 0 < δ := by positivity
  refine discreteTopology_of_isOpen_singleton_zero ?_
  rw [isOpen_induced_iff]
  refine ⟨Metric.ball (0 : Fin d → ℝ) δ, Metric.isOpen_ball, ?_⟩
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
    Subtype.ext_iff, ZeroMemClass.coe_zero]
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := (mem_gammaLattice hd hdim).mp x.2
    have hx_coord : ∀ i : Fin d, |x.1 i| ≤ δ := fun i ↦ by
      simpa [Real.norm_eq_abs] using ((norm_le_pi_norm x.1 i).trans_lt hx).le
    have hδ_le : 4 * ((d : ℝ) + 1) * δ ≤ r₀ := by
      have hpos4 : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
      calc 4 * ((d : ℝ) + 1) * δ
          ≤ 4 * ((d : ℝ) + 1) * (r₀ / (4 * ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hpos4.le
        _ = r₀ := mul_div_cancel₀ _ hpos4.ne'
    have hφ_bound := logEmbedding_norm_lt_of_gamma_ball hd hdim hxu hδ_pos hx_coord hδ_le
    let φu := NumberField.Units.logEmbedding K
      (Additive.ofMul (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ))
    have hφu_mem : φu ∈ multiplierUnitLattice Λ :=
      mem_multiplierUnitLattice.mpr ⟨_, (multiplierUnitsEquiv Λ u).2, rfl⟩
    have hφ0 : φu = 0 := by
      have hmem : (⟨φu, hφu_mem⟩ : multiplierUnitLattice Λ) ∈ Subtype.val ⁻¹' U := by
        apply hr₀_sub
        rw [Metric.mem_ball, dist_zero_right]
        exact hφ_bound
      rw [hU_eq, Set.mem_singleton_iff, Subtype.ext_iff] at hmem
      exact hmem
    have hu1 : u = 1 := logEmbedding_injOn_posMultiplierUnits Λ hu (posMultiplierUnits Λ).one_mem
      (by simpa [φu, multiplierRing_unit_coe_one] using hφ0)
    subst hu1
    ext i
    obtain ⟨s, rfl⟩ := (gammaIndexEquiv hd hdim).surjective i
    rcases s with ⟨⟩ | (k | j)
    · rw [hxu.1]; simp
    · rw [hxu.2.1 k]; simp
    · refine angle_eq_zero_of_exp_eq_one ?_ ?_
      · have hpi : 3 < Real.pi := Real.pi_gt_three
        exact (hx_coord _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
      · simpa [multiplierRing_unit_coe_one] using hxu.2.2 j
  · intro hx0; rw [hx0, norm_zero]; exact hδ_pos

private noncomputable def gammaBasisVecs {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    {u : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) → (multiplierRing Λ)ˣ //
      (∀ a, u a ∈ posMultiplierUnits Λ) ∧
      LinearIndependent ℝ (fun a ↦ logLinearEquiv hd hdim
        (NumberField.Units.logEmbedding K
          (Additive.ofMul (multiplierUnitsEquiv Λ (u a) : (𝓞 K)ˣ))))} := by
  classical
  let L := multiplierUnitLattice Λ
  have hfin : Module.finrank ℤ L = (nrRealPlaces K - 1) + nrComplexPlaces K := by
    rw [finrank_multiplierUnitLattice Λ, units_rank_eq K]
  let bL : Basis (Fin ((nrRealPlaces K - 1) + nrComplexPlaces K)) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex
      (Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hfin,
        Fintype.card_fin]))
  have hu : ∀ a : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K),
      ∃ u : (multiplierRing Λ)ˣ, u ∈ posMultiplierUnits Λ ∧
        NumberField.Units.logEmbedding K (Additive.ofMul (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ)) =
          (bL a : dirichletUnitTheorem.logSpace K) := fun a ↦ by
    have hmem : (bL a : dirichletUnitTheorem.logSpace K) ∈
        (fun u : (multiplierRing Λ)ˣ ↦ NumberField.Units.logEmbedding K
          (Additive.ofMul (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ))) ''
          (posMultiplierUnits Λ : Set (multiplierRing Λ)ˣ) := by
      rw [image_logEmbedding_posMultiplierUnits]
      exact (bL a).2
    exact hmem
  choose u hu_pos hu_log using hu
  refine ⟨u, hu_pos, ?_⟩
  have hb_real : LinearIndependent ℝ (fun a ↦ (bL a : dirichletUnitTheorem.logSpace K)) := by
    convert (bL.ofZLatticeBasis ℝ L).linearIndependent using 1
    ext a; simp
  have hlin := hb_real.map' (logLinearEquiv hd hdim).toLinearMap (LinearEquiv.ker _)
  convert hlin using 1
  ext a s
  simp only [Function.comp_apply, LinearEquiv.coe_coe]
  change (logLinearEquiv hd hdim)
      (NumberField.Units.logEmbedding K (Additive.ofMul (multiplierUnitsEquiv Λ (u a) : (𝓞 K)ˣ)))
      s =
    (logLinearEquiv hd hdim) (bL a : dirichletUnitTheorem.logSpace K) s
  rw [← hu_log a]

private noncomputable def gammaBasisFirst {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (u : (multiplierRing Λ)ˣ) : Fin d → ℝ :=
  fun i ↦ match (gammaIndexEquiv hd hdim).symm i with
    | Sum.inl () => Real.log ((u : K) : ℝ)
    | Sum.inr (Sum.inl k) =>
      lambdaCoord hdim u (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) k.castSucc)
    | Sum.inr (Sum.inr j) => (sigmaConj hdim (complexPosIdx hdim j) (u : K)).arg

private lemma gammaBasisFirst_mem {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    {u : (multiplierRing Λ)ˣ} (hu : u ∈ posMultiplierUnits Λ) :
    gammaBasisFirst hd hdim u ∈ gammaLattice hd hdim Λ := by
  rw [mem_gammaLattice]
  refine ⟨u, hu, ?_, fun k ↦ ?_, fun j ↦ ?_⟩
  · simp only [gammaBasisFirst, Equiv.symm_apply_apply]
  · simp only [gammaBasisFirst, Equiv.symm_apply_apply]
  · simp only [gammaBasisFirst, Equiv.symm_apply_apply]
    have hnorm0 : (‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr
        ((map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero u))
    rw [eq_div_iff hnorm0, mul_comm, Complex.norm_mul_exp_arg_mul_I]

private noncomputable def gammaBasisPeriod {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (j₀ : Fin (nrComplexPlaces K)) :
    Fin d → ℝ :=
  fun i ↦ match (gammaIndexEquiv hd hdim).symm i with
    | Sum.inl () => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr j) => if j = j₀ then 2 * Real.pi else 0

private lemma gammaBasisPeriod_mem {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K)
    (j₀ : Fin (nrComplexPlaces K)) :
    gammaBasisPeriod hd hdim j₀ ∈ gammaLattice hd hdim Λ := by
  rw [mem_gammaLattice]
  refine ⟨1, (posMultiplierUnits Λ).one_mem, ?_, fun k ↦ ?_, fun j ↦ ?_⟩
  · simp only [gammaBasisPeriod, Equiv.symm_apply_apply, multiplierRing_unit_coe_one,
      IntermediateField.coe_one, Real.log_one]
  · simp only [gammaBasisPeriod, Equiv.symm_apply_apply, lambdaCoord_one]
  · simp only [gammaBasisPeriod, Equiv.symm_apply_apply, multiplierRing_unit_coe_one, map_one,
      norm_one, Complex.ofReal_one, div_one]
    split_ifs
    · push_cast; exact Complex.exp_two_pi_mul_I
    · simp

private noncomputable def gammaBasisIndexEquiv {d : ℕ} {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) :
    Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) ⊕ Fin (nrComplexPlaces K) ≃ Fin d :=
  let hsum : ((nrRealPlaces K - 1) + nrComplexPlaces K) + nrComplexPlaces K = d := by
    have := nrRealPlaces_sub_one_add_two_mul_nrComplexPlaces hdim
    omega
  finSumFinEquiv.trans (finCongr hsum)

private noncomputable def gammaLatticeBasis {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    Basis (Fin d) ℝ (Fin d → ℝ) := by
  let data := gammaBasisVecs hd hdim Λ
  let u := data.1
  let B : Fin d → (Fin d → ℝ) := fun i ↦ match (gammaBasisIndexEquiv hdim).symm i with
    | Sum.inl a => gammaBasisFirst hd hdim (u a)
    | Sum.inr j₀ => gammaBasisPeriod hd hdim j₀
  have hli : LinearIndependent ℝ B := by
    rw [← linearIndependent_equiv (gammaBasisIndexEquiv hdim), Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    have hB1 : ∀ a, B (gammaBasisIndexEquiv hdim (Sum.inl a)) = gammaBasisFirst hd hdim (u a) :=
      fun a ↦ by dsimp [B]; rw [Equiv.symm_apply_apply]
    have hB2 : ∀ j₀, B (gammaBasisIndexEquiv hdim (Sum.inr j₀)) = gammaBasisPeriod hd hdim j₀ :=
      fun j₀ ↦ by dsimp [B]; rw [Equiv.symm_apply_apply]
    let c₁ : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K) → ℝ := fun a ↦ c (Sum.inl a)
    let c₂ : Fin (nrComplexPlaces K) → ℝ := fun j₀ ↦ c (Sum.inr j₀)
    have hsum_eq : ∑ a, c₁ a • gammaBasisFirst hd hdim (u a) +
        ∑ j₀, c₂ j₀ • gammaBasisPeriod hd hdim j₀ = 0 := by
      simpa only [Function.comp_apply, hB1, hB2, c₁, c₂] using hc
    let proj : (Fin d → ℝ) →ₗ[ℝ]
        (Unit ⊕ Fin ((nrRealPlaces K - 1) + nrComplexPlaces K - 1) → ℝ) :=
      { toFun := fun x s ↦ match s with
          | Sum.inl () => x (gammaIndexEquiv hd hdim (Sum.inl ()))
          | Sum.inr k => x (gammaIndexEquiv hd hdim (Sum.inr (Sum.inl k)))
        map_add' := fun x y ↦ by ext s; rcases s with ⟨⟩ | k <;> simp
        map_smul' := fun r x ↦ by ext s; rcases s with ⟨⟩ | k <;> simp }
    have hproj_first : ∀ a, proj (gammaBasisFirst hd hdim (u a)) =
        logLinearEquiv hd hdim (NumberField.Units.logEmbedding K
          (Additive.ofMul (multiplierUnitsEquiv Λ (u a) : (𝓞 K)ˣ))) := by
      intro a; ext s
      have hlog : logLinearEquiv hd hdim (NumberField.Units.logEmbedding K
            (Additive.ofMul (multiplierUnitsEquiv Λ (u a) : (𝓞 K)ˣ))) =
          logToGammaBase hd hdim (NumberField.Units.logEmbedding K
            (Additive.ofMul (multiplierUnitsEquiv Λ (u a) : (𝓞 K)ˣ))) := rfl
      rw [hlog, logToGammaBase_logEmbedding hd hdim (u a)]
      rcases s with ⟨⟩ | k <;>
        simp only [proj, gammaBasisFirst, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
    have hproj_period : ∀ j₀, proj (gammaBasisPeriod hd hdim j₀) = 0 := by
      intro j₀; ext s
      rcases s with ⟨⟩ | k <;>
        simp only [proj, gammaBasisPeriod, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
          Pi.zero_apply]
    have hproj_sum := congrArg proj hsum_eq
    simp only [map_add, map_sum, map_smul, map_zero, hproj_first, hproj_period, smul_zero,
      Finset.sum_const_zero, add_zero] at hproj_sum
    have hc₁ : ∀ a, c₁ a = 0 := Fintype.linearIndependent_iff.mp data.2.2 c₁ hproj_sum
    have hsum₂ : ∑ j₀, c₂ j₀ • gammaBasisPeriod hd hdim j₀ = 0 := by simpa [hc₁] using hsum_eq
    have hc₂ : ∀ j, c₂ j = 0 := fun j ↦ by
      have hj := congrFun hsum₂ (gammaIndexEquiv hd hdim (Sum.inr (Sum.inr j)))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gammaBasisPeriod,
        Equiv.symm_apply_apply, Pi.zero_apply] at hj
      rw [Finset.sum_eq_single j] at hj
      · simp only [↓reduceIte] at hj
        exact (mul_eq_zero.mp hj).resolve_right Real.two_pi_pos.ne'
      · intro j₀ _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rintro (a | j₀)
    · exact hc₁ a
    · exact hc₂ j₀
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  exact basisOfLinearIndependentOfCardEqFinrank hli (by simp)

/-- The full logarithmic-angular lattice `Γ` spans `Fin d → ℝ` over `ℝ` (`IsZLattice ℝ`). -/
instance instIsZLattice_gammaLattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    IsZLattice ℝ (gammaLattice hd hdim Λ) where
  span_top := by
    let b := gammaLatticeBasis hd hdim Λ
    rw [eq_top_iff, ← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ?_
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hbi : b i = match (gammaBasisIndexEquiv hdim).symm i with
        | Sum.inl a => gammaBasisFirst hd hdim ((gammaBasisVecs hd hdim Λ).1 a)
        | Sum.inr j₀ => gammaBasisPeriod hd hdim j₀ := by
      dsimp [b, gammaLatticeBasis]
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hbi]
    cases (gammaBasisIndexEquiv hdim).symm i with
    | inl a => exact gammaBasisFirst_mem hd hdim ((gammaBasisVecs hd hdim Λ).2.1 a)
    | inr j₀ => exact gammaBasisPeriod_mem hd hdim Λ j₀

private lemma exists_unique_posMultiplierUnit_of_mem_gammaLattice {d : ℕ} (hd : 0 < d)
    {K : IntermediateField ℚ ℝ} [NumberField K] (hdim : Module.finrank ℚ K = d + 1)
    {Λ : Submodule ℤ K} (x : gammaLattice hd hdim Λ) :
    ∃! u : posMultiplierUnits Λ, IsGammaWitness hd hdim x.1 (u : (multiplierRing Λ)ˣ) := by
  obtain ⟨u, hu, hx⟩ := (mem_gammaLattice hd hdim).mp x.2
  refine ⟨⟨u, hu⟩, hx, ?_⟩
  rintro ⟨v, hv⟩ ⟨hv1, hv2, -⟩
  apply Subtype.ext
  apply logEmbedding_injOn_posMultiplierUnits Λ hv hu
  apply (logLinearEquiv hd hdim).injective
  have hlog (w : (multiplierRing Λ)ˣ) :
      logLinearEquiv hd hdim (NumberField.Units.logEmbedding K
        (Additive.ofMul (multiplierUnitsEquiv Λ w : (𝓞 K)ˣ))) =
      fun s ↦ match s with
        | Sum.inl () => Real.log ((w : K) : ℝ)
        | Sum.inr m => lambdaCoord hdim w
            (Fin.cast (Nat.sub_add_cancel (one_le_rank_places hd hdim)) m.castSucc) :=
    logToGammaBase_logEmbedding hd hdim w
  rw [hlog v, hlog u]
  ext s
  rcases s with ⟨⟩ | m
  · simp [← hv1, ← hx.1]
  · simp [← hv2 m, ← hx.2.1 m]

private noncomputable def gammaLatticeToUnit {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) :
    Multiplicative (gammaLattice hd hdim Λ) →* (multiplierRing Λ)ˣ where
  toFun x := ((exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim x.toAdd).choose :
    (multiplierRing Λ)ˣ)
  map_one' := by
    have h0 : IsGammaWitness hd hdim (0 : gammaLattice hd hdim Λ).1
        ((1 : posMultiplierUnits Λ) : (multiplierRing Λ)ˣ) :=
      isGammaWitness_zero hd hdim Λ
    exact congrArg Subtype.val ((exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim
        (0 : gammaLattice hd hdim Λ)).unique
      (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim 0).choose_spec.1 h0)
  map_mul' x y := by
    let ux := (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim x.toAdd).choose
    let uy := (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim y.toAdd).choose
    have hux : IsGammaWitness hd hdim x.toAdd.1 (ux : (multiplierRing Λ)ˣ) :=
      (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim x.toAdd).choose_spec.1
    have huy : IsGammaWitness hd hdim y.toAdd.1 (uy : (multiplierRing Λ)ˣ) :=
      (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim y.toAdd).choose_spec.1
    have hadd : IsGammaWitness hd hdim (x.toAdd + y.toAdd).1
        ((ux * uy : posMultiplierUnits Λ) : (multiplierRing Λ)ˣ) :=
      isGammaWitness_add hd hdim hux huy
    exact congrArg Subtype.val ((exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim
        (x.toAdd + y.toAdd)).unique
      (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim
        (x.toAdd + y.toAdd)).choose_spec.1 hadd)

/-- Every subgroup lattice `Γ_U` has the discrete topology. -/
instance instDiscreteTopology_gammaSublattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (U : Subgroup (multiplierRing Λ)ˣ) :
    DiscreteTopology (gammaSublattice hd hdim U) := by
  classical
  have hle := gammaSublattice_le_gammaLattice hd hdim U
  exact DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hle) (continuous_induced_dom.subtype_mk _)
    (Submodule.inclusion_injective hle)

private noncomputable def gammaLatticeQuotHom {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (U : Subgroup (multiplierRing Λ)ˣ) :
    Multiplicative (gammaLattice hd hdim Λ) →* (multiplierRing Λ)ˣ ⧸ U :=
  (QuotientGroup.mk' U).comp (gammaLatticeToUnit hd hdim Λ)

private lemma ker_gammaLatticeQuotHom {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (U : Subgroup (multiplierRing Λ)ˣ) :
    (gammaLatticeQuotHom hd hdim U).ker =
      ((gammaSublattice hd hdim U).toAddSubgroup.addSubgroupOf
        (gammaLattice hd hdim Λ).toAddSubgroup).toSubgroup := by
  ext x
  rw [MonoidHom.mem_ker, gammaLatticeQuotHom, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Multiplicative.mem_toSubgroup, AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro hx
    have hux := (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim x.toAdd).choose_spec.1
    exact ⟨_, ⟨(exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim
      x.toAdd).choose.2, hx⟩, hux⟩
  · intro hx
    rcases (mem_gammaSublattice hd hdim).mp hx with ⟨u, hu, hwu1, hwu2, hwu3⟩
    have hwu : IsGammaWitness hd hdim x.toAdd.1 ((⟨u, hu.1⟩ : posMultiplierUnits Λ) :
        (multiplierRing Λ)ˣ) := ⟨hwu1, hwu2, hwu3⟩
    have huniq := (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim x.toAdd).unique
      (exists_unique_posMultiplierUnit_of_mem_gammaLattice hd hdim x.toAdd).choose_spec.1 hwu
    have heq : gammaLatticeToUnit hd hdim Λ x = u := congrArg Subtype.val huniq
    rw [heq]
    exact hu.2

/-- For any finite-index subgroup `U ≤ Z_Λˣ`, the relative index `[Γ : Γ_U]` is at most
`[Z_Λˣ : U]`. -/
theorem relIndex_gammaSublattice_le {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (U : Subgroup (multiplierRing Λ)ˣ) [U.FiniteIndex] :
    (gammaSublattice hd hdim U).toAddSubgroup.relIndex (gammaLattice hd hdim Λ).toAddSubgroup ≤
      U.index := by
  have : Finite ((multiplierRing Λ)ˣ ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  calc (gammaSublattice hd hdim U).toAddSubgroup.relIndex (gammaLattice hd hdim Λ).toAddSubgroup
      = (gammaLatticeQuotHom hd hdim U).ker.index := by
        rw [AddSubgroup.relIndex, ← AddSubgroup.index_toSubgroup, ← ker_gammaLatticeQuotHom]
    _ = Nat.card (gammaLatticeQuotHom hd hdim U).range := Subgroup.index_ker _
    _ ≤ Nat.card ((multiplierRing Λ)ˣ ⧸ U) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
    _ = U.index := (Subgroup.index_eq_card U).symm

private lemma isFiniteRelIndex_gammaSublattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    (U : Subgroup (multiplierRing Λ)ˣ) [U.FiniteIndex] :
    (gammaSublattice hd hdim U).toAddSubgroup.IsFiniteRelIndex
      (gammaLattice hd hdim Λ).toAddSubgroup := by
  have : Finite ((multiplierRing Λ)ˣ ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (gammaLatticeQuotHom hd hdim U).range :=
    Finite.of_injective Subtype.val Subtype.coe_injective
  have hker : (gammaLatticeQuotHom hd hdim U).ker.FiniteIndex :=
    Subgroup.finiteIndex_ker (gammaLatticeQuotHom hd hdim U)
  rw [ker_gammaLatticeQuotHom] at hker
  rw [AddSubgroup.isFiniteRelIndex_iff_finiteIndex]
  exact (AddSubgroup.finiteIndex_toSubgroup_iff _).mp hker

/-- For any finite-index subgroup `U ≤ Z_Λˣ`, `Γ_U` is a full `ℤ`-lattice in `Fin d → ℝ`. -/
instance instIsZLattice_gammaSublattice {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} [Λ.IsFullLattice ℚ]
    (U : Subgroup (multiplierRing Λ)ˣ) [U.FiniteIndex] :
    IsZLattice ℝ (gammaSublattice hd hdim U) where
  span_top := by
    have hrel := isFiniteRelIndex_gammaSublattice hd hdim U
    let H := (gammaSublattice hd hdim U).toAddSubgroup.addSubgroupOf
      (gammaLattice hd hdim Λ).toAddSubgroup
    have hH : H.FiniteIndex := AddSubgroup.IsFiniteRelIndex.to_finiteIndex_addSubgroupOf
    have hn : H.index ≠ 0 := hH.index_ne_zero
    rw [eq_top_iff, ← (instIsZLattice_gammaLattice hd hdim Λ).span_top]
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    have hmem : H.index • (⟨x, hx⟩ : (gammaLattice hd hdim Λ).toAddSubgroup) ∈ H :=
      H.nsmul_index_mem ⟨x, hx⟩
    have hmul : H.index • x ∈ gammaSublattice hd hdim U := AddSubgroup.mem_addSubgroupOf.mp hmem
    have hsp : (H.index : ℝ)⁻¹ • (H.index • x) ∈
        Submodule.span ℝ (gammaSublattice hd hdim U : Set (Fin d → ℝ)) :=
      Submodule.smul_mem _ ((H.index : ℝ)⁻¹) (Submodule.subset_span hmul)
    have hnR : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul] at hsp

/-- For any finite-index subgroup `U ≤ Z_Λˣ`, `covolume Γ_U ≤ [Z_Λˣ : U] * covolume Γ`. -/
theorem covolume_gammaSublattice_le {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K} [Λ.IsFullLattice ℚ]
    (U : Subgroup (multiplierRing Λ)ˣ) [U.FiniteIndex] :
    ZLattice.covolume (gammaSublattice hd hdim U) ≤
      (U.index : ℝ) * ZLattice.covolume (gammaLattice hd hdim Λ) := by
  have hcov : ZLattice.covolume (gammaSublattice hd hdim U) /
        ZLattice.covolume (gammaLattice hd hdim Λ) =
      ((gammaSublattice hd hdim U).toAddSubgroup.relIndex
        (gammaLattice hd hdim Λ).toAddSubgroup : ℝ) :=
    ZLattice.covolume_div_covolume_eq_relIndex (gammaSublattice hd hdim U)
      (gammaLattice hd hdim Λ) (gammaSublattice_le_gammaLattice hd hdim U)
  have hpos : 0 < ZLattice.covolume (gammaLattice hd hdim Λ) :=
    ZLattice.covolume_pos (gammaLattice hd hdim Λ) volume
  rw [div_eq_iff hpos.ne'] at hcov
  rw [hcov]
  have hidx : ((gammaSublattice hd hdim U).toAddSubgroup.relIndex
      (gammaLattice hd hdim Λ).toAddSubgroup : ℝ) ≤ (U.index : ℝ) := by
    exact_mod_cast relIndex_gammaSublattice_le hd hdim U
  exact mul_le_mul_of_nonneg_right hidx hpos.le

end GammaSublattice

end Papers.arxiv_2609_29469
