module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.Circuits
public import Papers.arxiv_2608_13528.MainTheorems
public import Papers.arxiv_2608_13528.Orthogonal
import Mathlib.Topology.Compactness.Compact

/-!
# Intertwiner Depth Lower Bounds Between Equivalent Representations (Section 4)

This module formalizes the representation-intertwiner depth bound from Section 4 (Discussion,
`main.tex:1064`) of Maxwell West, M. Cerezo, and Martin Larocca, *"Ambient unitaries don't enable
shallow group designs"* (`arXiv:2608.13528`): if two continuous unitary representations `π` and
`σ` of a compact group `G` on `n` qubits are intertwined by a depth-`L_Λ` unitary `Λ` via
`σ(g) Λ = Λ π(g)`, then any depth lower bound `d_σ` for `ε`-approximate `k`-designs in `σ` implies
`d_π + 2 L_Λ ≥ d_σ` (equivalently `d_π ≥ d_σ - 2 depth(Λ)`).

## Main results

* `Papers.arxiv_2608_13528.diamondNorm_momentChannel_intertwiner_rep`: conjugating an ensemble
  `μE` by a unitary intertwiner `Λ` satisfying `σ(g) Λ = Λ π(g)` preserves diamond distance to the
  respective `k`-th Haar moment channels and maps depth-`L` support into depth-`(L + 2 L_Λ)`
  support.
* `Papers.arxiv_2608_13528.intertwiner_depth_lower_bound`: transfers any depth lower bound `d_σ`
  in representation `σ` to `d_σ ≤ L + 2 L_Λ` in representation `π` (`main.tex:1064`).
* `Papers.arxiv_2608_13528.intertwiner_depth_lower_bound_witness` and
  `Papers.arxiv_2608_13528.diamondNorm_momentChannel_intertwiner_rep_witness`: concrete
  non-vacuity witnesses for `n = 4`, `G = O(16)`, and a non-trivial depth-`1` intertwiner `Λ = Z_0`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix MeasureTheory Cslib.Quantum

/-- **Intertwiner channel preservation (Section 4, `main.tex:1064`)**: given two continuous unitary
representations `π, σ : G →* U(2^n)` of a compact group `G` intertwined by a depth-`L_Λ` unitary
`Λ` (`∀ g, σ g * Λ = Λ * π g`), conjugating an ensemble `μE` supported on depth-`L` circuits by `Λ`
produces a probability ensemble `μE'` supported on depth-`(L + 2 * L_Λ)` circuits with identical
`k`-th moment diamond distance to `σ_* μ_G` as `μE` has to `π_* μ_G`. -/
theorem diamondNorm_momentChannel_intertwiner_rep {n L L_Λ k : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (π σ : G →* unitaryGroup (Fin n → Bool) ℂ) (hπ : Continuous π) (hσ : Continuous σ)
    (Λ : unitaryGroup (Fin n → Bool) ℂ) (hΛ : IsDepthLCircuit n L_Λ Λ)
    (hinter : ∀ g : G, σ g * Λ = Λ * π g)
    (μE : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit n L U) :
    let μE' := Measure.map (fun U : unitaryGroup (Fin n → Bool) ℂ ↦ Λ * U * Λ⁻¹) μE
    IsProbabilityMeasure μE' ∧
    (∀ U' ∈ μE'.support, IsDepthLCircuit n (L + 2 * L_Λ) U') ∧
    diamondNorm (momentChannel μE' k - momentChannel (Measure.map σ (TauCeti.haarProb G)) k) =
      diamondNorm (momentChannel μE k - momentChannel (Measure.map π (TauCeti.haarProb G)) k) := by
  let conjΛ : unitaryGroup (Fin n → Bool) ℂ → unitaryGroup (Fin n → Bool) ℂ :=
    fun U ↦ Λ * U * Λ⁻¹
  have hconj_cont : Continuous conjΛ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hconj_inv_cont : Continuous (fun U : unitaryGroup (Fin n → Bool) ℂ ↦ Λ⁻¹ * U * Λ) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hprobE' : IsProbabilityMeasure (Measure.map conjΛ μE) :=
    (Measure.isProbabilityMeasure_map_iff hconj_cont.aemeasurable).mpr inferInstance
  have hprobπ : IsProbabilityMeasure (Measure.map π (TauCeti.haarProb G)) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  have hprobσ : IsProbabilityMeasure (Measure.map σ (TauCeti.haarProb G)) :=
    (Measure.isProbabilityMeasure_map_iff hσ.aemeasurable).mpr inferInstance
  refine ⟨hprobE', ?_, ?_⟩
  · intro U' hU'
    let U := Λ⁻¹ * U' * Λ
    have hU_mem : U ∈ μE.support := by
      by_contra hnot
      obtain ⟨N, hN_nhds, hN_zero⟩ := Measure.notMem_support_iff_exists.mp hnot
      obtain ⟨s, hs_sub, hs_open, hs_mem⟩ := mem_nhds_iff.mp hN_nhds
      have hopen : IsOpen ((fun V : unitaryGroup (Fin n → Bool) ℂ ↦ Λ⁻¹ * V * Λ) ⁻¹' s) :=
        hs_open.preimage hconj_inv_cont
      have hnhds' : (fun V : unitaryGroup (Fin n → Bool) ℂ ↦ Λ⁻¹ * V * Λ) ⁻¹' s ∈ nhds U' :=
        hopen.mem_nhds hs_mem
      have hzero' :
          Measure.map conjΛ μE ((fun V : unitaryGroup (Fin n → Bool) ℂ ↦ Λ⁻¹ * V * Λ) ⁻¹' s) =
            0 := by
        rw [Measure.map_apply hconj_cont.measurable hopen.measurableSet]
        have hpre : conjΛ ⁻¹' ((fun V ↦ Λ⁻¹ * V * Λ) ⁻¹' s) = s := by
          ext V
          simp [conjΛ, mul_assoc]
        rw [hpre]
        exact measure_mono_null hs_sub hN_zero
      exact (Measure.notMem_support_iff_exists.mpr ⟨_, hnhds', hzero'⟩) hU'
    have hU'_eq : U' = Λ * U * Λ⁻¹ := by simp [U, mul_assoc]
    rw [hU'_eq]
    exact isDepthLCircuit_conj hΛ (hdepth U hU_mem)
  · have hσ_eq : Measure.map σ (TauCeti.haarProb G) =
        Measure.map conjΛ (Measure.map π (TauCeti.haarProb G)) := by
      rw [Measure.map_map hconj_cont.measurable hπ.measurable]
      congr 1
      ext g
      dsimp only [Function.comp_apply, conjΛ]
      rw [← hinter g, mul_assoc, mul_inv_cancel, mul_one]
    have hdn := diamondNorm_momentChannel_conj_unitary Λ μE
      (Measure.map π (TauCeti.haarProb G)) k
    dsimp only at hdn
    have hch : momentChannel (Measure.map σ (TauCeti.haarProb G)) k =
        momentChannel (Measure.map conjΛ (Measure.map π (TauCeti.haarProb G))) k := by
      ext X i j
      simp only [momentChannel_apply, hσ_eq]
    rwa [hch]

/-- **Intertwiner depth bound (Section 4, `main.tex:1064`)**: suppose `π, σ : G →* U(2^n)` are
continuous unitary representations of a compact group `G` intertwined by a depth-`L_Λ` unitary `Λ`
(`∀ g, σ g * Λ = Λ * π g`). If no depth-`< d_σ` ensemble forms an `ε`-approximate `k`-design in
representation `σ`, then every depth-`L` ensemble forming an `ε`-approximate `k`-design in
representation `π` satisfies `d_σ ≤ L + 2 * L_Λ` (i.e. `d_π ≥ d_σ - 2 depth(Λ)`). -/
theorem intertwiner_depth_lower_bound {n L L_Λ d_σ k : ℕ} {ε : ℝ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (π σ : G →* unitaryGroup (Fin n → Bool) ℂ) (hπ : Continuous π) (hσ : Continuous σ)
    (Λ : unitaryGroup (Fin n → Bool) ℂ) (hΛ : IsDepthLCircuit n L_Λ Λ)
    (hinter : ∀ g : G, σ g * Λ = Λ * π g)
    (hlower_σ : ∀ (L' : ℕ), L' < d_σ →
      ∀ (μ' : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μ'],
        (∀ U ∈ μ'.support, IsDepthLCircuit n L' U) →
        ε < diamondNorm (momentChannel μ' k -
          momentChannel (Measure.map σ (TauCeti.haarProb G)) k))
    (μE : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit n L U)
    (hdesign : diamondNorm (momentChannel μE k -
      momentChannel (Measure.map π (TauCeti.haarProb G)) k) ≤ ε) :
    d_σ ≤ L + 2 * L_Λ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hprob', hsupp', hdn⟩ :=
    diamondNorm_momentChannel_intertwiner_rep (k := k) π σ hπ hσ Λ hΛ hinter μE hdepth
  have hgt := @hlower_σ (L + 2 * L_Λ) hlt _ hprob' hsupp'
  linarith

/-- Non-vacuity witness for `intertwiner_depth_lower_bound`: for `n = 4`, `G = O(16)`, `ε = 7 / 10`,
and the non-trivial depth-`1` intertwiner `Λ = Z_0` relating the defining representation `σ` to
`π(g) = Λ⁻¹ g Λ`, any `7 / 10`-approximate 2-design in `π` of depth `L` satisfies `3 ≤ L + 2`
(hence `1 ≤ L`). -/
theorem intertwiner_depth_lower_bound_witness {L : ℕ}
    (μE : Measure (unitaryGroup (Fin 4 → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit 4 L U)
    (hdesign :
      let Λ : unitaryGroup (Fin 4 → Bool) ℂ :=
        ⟨pauliZPow (fun k ↦ decide (k = (⟨0, by decide⟩ : Fin 4))), pauliZPow_mem_unitaryGroup _⟩
      let π : orthogonalSubgroup 4 →* unitaryGroup (Fin 4 → Bool) ℂ :=
        { toFun := fun g ↦ Λ⁻¹ * g.1 * Λ
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by simp [mul_assoc] }
      diamondNorm (momentChannel μE 2 -
        momentChannel (Measure.map π (TauCeti.haarProb (orthogonalSubgroup 4))) 2) ≤ 7 / 10) :
    1 ≤ L := by
  let j₀ : Fin 4 := ⟨0, by decide⟩
  let Λ : unitaryGroup (Fin 4 → Bool) ℂ :=
    ⟨pauliZPow (fun k ↦ decide (k = j₀)), pauliZPow_mem_unitaryGroup _⟩
  let σ : orthogonalSubgroup 4 →* unitaryGroup (Fin 4 → Bool) ℂ :=
    (orthogonalSubgroup 4).subtype
  let π : orthogonalSubgroup 4 →* unitaryGroup (Fin 4 → Bool) ℂ :=
    { toFun := fun g ↦ Λ⁻¹ * g.1 * Λ
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_assoc] }
  have hσ : Continuous σ := continuous_subtype_val
  have hπ : Continuous π := (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hΛ : IsDepthLCircuit 4 1 Λ := by
    have hsupp : SupportedOn {j₀} (Λ : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) := by
      have hfun : (fun k : Fin 4 ↦ decide (k = j₀)) = Pi.single j₀ true := by
        ext k; by_cases hk : k = j₀
        · subst hk; simp
        · simp [hk]; rfl
      have hzero : (0 : Fin 4 → Bool) = Pi.single j₀ false := by
        ext k; by_cases hk : k = j₀
        · subst hk; simp; rfl
        · simp [hk]
      have h1 : (Λ : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) =
          pauliString (Pi.single j₀ false) (Pi.single j₀ true) := by
        rw [← hfun, ← hzero]
        simp [Λ, pauliString, pauliXPow_zero]
      rw [h1]
      exact supportedOn_pauliString_single j₀ false true
    exact isDepthLCircuit_of_supportedOn_singleton hsupp
  have hinter : ∀ g : orthogonalSubgroup 4, σ g * Λ = Λ * π g := fun g ↦ by
    simp [σ, π, mul_assoc]
  have hlower_σ : ∀ (L' : ℕ), L' < 3 →
      ∀ (μ' : Measure (unitaryGroup (Fin 4 → Bool) ℂ)) [IsProbabilityMeasure μ'],
        (∀ U ∈ μ'.support, IsDepthLCircuit 4 L' U) →
        (7 / 10 : ℝ) < diamondNorm (momentChannel μ' 2 -
          momentChannel (Measure.map σ (TauCeti.haarProb (orthogonalSubgroup 4))) 2) := by
    intro L' hL' μ' _ hdepth'
    have hbound := orthogonal_shallow_design_lower_bound (n := 4) (L := L') (by decide)
      (by omega) μ' hdepth'
    dsimp only at hbound
    have hhaar : Measure.map σ (TauCeti.haarProb (orthogonalSubgroup 4)) =
        haarMeasureOn (orthogonalSubgroup 4) := (haarMeasureOn_eq_map (orthogonalSubgroup 4)).symm
    have hnum : (7 / 10 : ℝ) <
        ((2 : ℝ) ^ 4 * (3 * (2 : ℝ) ^ 4 + 2)) / (4 * ((2 : ℝ) ^ 4 + 2) * ((2 : ℝ) ^ 4 - 1)) := by
      norm_num
    have hchan : momentChannel (Measure.map σ (TauCeti.haarProb (orthogonalSubgroup 4))) 2 =
        momentChannel (haarMeasureOn (orthogonalSubgroup 4)) 2 := by
      ext X i j
      simp only [momentChannel_apply, hhaar]
    rw [hchan]
    exact lt_of_lt_of_le hnum hbound
  have h3 := intertwiner_depth_lower_bound (d_σ := 3) (k := 2) (ε := 7 / 10)
    π σ hπ hσ Λ hΛ hinter hlower_σ μE hdepth hdesign
  omega

/-- Unconditional non-vacuity witness for `diamondNorm_momentChannel_intertwiner_rep`: on `n = 4`
qubits with `G = O(16)`, depth-`1` intertwiner `Λ = Z_0`, and the depth-`0` identity Dirac
ensemble `δ_1`, the intertwined 2-design diamond distance exceeds `7 / 10`. -/
theorem diamondNorm_momentChannel_intertwiner_rep_witness :
    let j₀ : Fin 4 := ⟨0, by decide⟩
    let Λ : unitaryGroup (Fin 4 → Bool) ℂ :=
      ⟨pauliZPow (fun k ↦ decide (k = j₀)), pauliZPow_mem_unitaryGroup _⟩
    let π : orthogonalSubgroup 4 →* unitaryGroup (Fin 4 → Bool) ℂ :=
      { toFun := fun g ↦ Λ⁻¹ * g.1 * Λ
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_assoc] }
    (7 / 10 : ℝ) <
      diamondNorm (momentChannel (Measure.dirac (1 : unitaryGroup (Fin 4 → Bool) ℂ)) 2 -
        momentChannel (Measure.map π (TauCeti.haarProb (orthogonalSubgroup 4))) 2) := by
  intro j₀ Λ π
  by_contra hle
  push Not at hle
  have hsupp : ∀ U ∈ (Measure.dirac (1 : unitaryGroup (Fin 4 → Bool) ℂ)).support,
      IsDepthLCircuit 4 0 U := by
    intro U hU
    have h1 : U = 1 := by
      by_contra hne
      have hopen : IsOpen ({(1 : unitaryGroup (Fin 4 → Bool) ℂ)}ᶜ) := isOpen_compl_singleton
      have hnhds : ({(1 : unitaryGroup (Fin 4 → Bool) ℂ)}ᶜ) ∈ nhds U := hopen.mem_nhds hne
      have hzero : Measure.dirac (1 : unitaryGroup (Fin 4 → Bool) ℂ) ({1}ᶜ) = 0 := by
        rw [Measure.dirac_apply' _ hopen.measurableSet]
        simp
      exact (Measure.notMem_support_iff_exists.mpr ⟨_, hnhds, hzero⟩) hU
    rw [h1]
    exact isDepthLCircuit_one 4 0
  have h1 := intertwiner_depth_lower_bound_witness (L := 0) (Measure.dirac 1) hsupp hle
  omega

end Papers.arxiv_2608_13528
