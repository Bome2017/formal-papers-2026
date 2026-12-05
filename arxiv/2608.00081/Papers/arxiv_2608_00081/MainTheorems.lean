module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
public import Papers.arxiv_2608_00081.MulReduction
public import Papers.arxiv_2608_00081.ReadOnce
import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2608_00081.AdditionGate
import Papers.arxiv_2608_00081.DCore
import Papers.arxiv_2608_00081.KCoreRank
import Papers.arxiv_2608_00081.MixedSharp
import Papers.arxiv_2608_00081.SharpFamily
import Papers.arxiv_2608_00081.VolumeAsymptotics
import Papers.arxiv_2608_00081.VolumeFormula

/-!
# Main Stability, Quasigroup, Read-Once, and Volume Theorems (`arXiv:2608.00081v1`)

This module assembles the distribution-level K-core and D-core bounds, proves closure of the
invariant body under absorbing-zero quasigroup convolution and finite-field multiplication, derives
the headline stability theorems and read-once polynomial value-distribution corollaries, and
connects the exact relative-volume integral to the saddle-point exponential and root asymptotics
for Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* `kk_core`, `kk_core_psi_le`, `kd_core`, `dk_core`, and `k_core`: distribution-level K-core
  comparison and cap bounds on `body Q` for `4 ≤ Fintype.card Q`.
* `d_core`: distribution-level D-core bound `psi (card Q) B ≤ mulBaseline z₀ μ ν` for two D-type
  members of `body Q` (`4 ≤ Fintype.card Q`).
* `opConv_mem_body_of_isAbsorbingZeroQuasigroupOp`, `mulConv_mem_body_of_groupWithZero`, and
  `mulConv_mem_body`: closure of `body` under absorbing-zero quasigroup convolution, `GroupWithZero`
  multiplicative convolution, and finite-field multiplicative convolution.
* `two_quasigroup_gates_mem_body`, `quasigroup_gates_mem_body`, `field_convolutions_mem_body`, and
  `body_stable`: combined quasigroup and abelian-group/finite-field stability theorems.
* `IsReadOncePoly.valueDist_eval_mem_body`, `ReadOnceFormula.valueDist_eval_mem_body`,
  `IsReadOncePoly.valueDist_eval_mem_naiveSpreadRegion`, and
  `ReadOnceFormula.valueDist_eval_mem_naiveSpreadRegion`: membership of uniform-input read-once
  polynomial and formula value distributions in `body F` and `naiveSpreadRegion F`.
* `tendsto_log_volumeFraction_div`, `tendsto_rpow_volumeFraction`,
  `tendsto_log_volumeFraction_sub_two_div`, `tendsto_rpow_volumeFraction_sub_two`,
  `exact_volume_exponential_asymptotics`, and `exact_volume_root_asymptotics`: sharp logarithmic
  and root-exponential asymptotics for `volumeFraction`.

## Source Correspondence

* `thm:KK-core` (`all_q_standalone.tex:1244-1246`): `kk_core_psi_le`, `kk_core`.
* `thm:K-core` (`all_q_standalone.tex:1353-1356`): `k_core` (with `kd_core` and `dk_core`).
* `thm:D-core` (`all_q_standalone.tex:1592-1595`): `d_core`.
* `thm:multiplication` (`all_q_standalone.tex:1612-1616`):
  `opConv_mem_body_of_isAbsorbingZeroQuasigroupOp`, `mulConv_mem_body`.
* `thm:quasigroup` (`all_q_standalone.tex:187-198`):
  `opConv_mem_body_of_isQuasigroupOp`, `opConv_mem_body_of_isAbsorbingZeroQuasigroupOp`,
  `quasigroup_gates_mem_body`.
* `thm:body` (`all_q_standalone.tex:152-156`): `addConv_mem_body`, `mulConv_mem_body`,
  `field_convolutions_mem_body`, `body_stable`.
* `cor:readonce` (`all_q_standalone.tex:160-164`):
  `IsReadOncePoly.valueDist_eval_mem_body`, `ReadOnceFormula.valueDist_eval_mem_body`.
* `prop:B-volume-exact` (`all_q_standalone.tex:2186-2220`):
  `tendsto_log_volumeFraction_div`, `tendsto_rpow_volumeFraction`,
  `tendsto_log_volumeFraction_sub_two_div`, `tendsto_rpow_volumeFraction_sub_two`,
  `exact_volume_exponential_asymptotics`, `exact_volume_root_asymptotics`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Distribution-level K-core and D-core theorems -/

/-- Distribution-level K×K core bound: for two K-type members `μ, ν ∈ body Q` on a finite carrier
`Q` of cardinality at least `4`, the aligned and anti-aligned pairings of their sorted nonzero
blocks satisfy `psi (card Q) C ≤ A` and `C ≤ capRoot (card Q)`. -/
theorem kk_core {Q : Type*} [Fintype Q] {z₀ : Q} (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q)
    (hKμ : IsKType z₀ μ) (hKν : IsKType z₀ ν) :
    psi (Fintype.card Q)
        (mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν)) ≤
      mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ∧
    mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ≤
      capRoot (Fintype.card Q) := by
  have hk2 : 2 ≤ Fintype.card Q := by omega
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hν_s := mem_probSimplex_of_mem_body hν
  have hx_fl :
      psi (Fintype.card Q) (sortedNonzeroBlock z₀ μ ⟨0, by omega⟩) ≤
        sortedNonzeroBlock z₀ μ ⟨Fintype.card Q - 2, by omega⟩ := by
    rw [← smallestAtom_eq_sortedNonzeroBlock_last_of_isKType hk2 hKμ]
    exact psi_sortedNonzeroBlock_zero_le_smallestAtom_of_isKType hk2 hμ hKμ
  have hy_fl :
      psi (Fintype.card Q) (sortedNonzeroBlock z₀ ν ⟨0, by omega⟩) ≤
        sortedNonzeroBlock z₀ ν ⟨Fintype.card Q - 2, by omega⟩ := by
    rw [← smallestAtom_eq_sortedNonzeroBlock_last_of_isKType hk2 hKν]
    exact psi_sortedNonzeroBlock_zero_le_smallestAtom_of_isKType hk2 hν hKν
  rw [mulAligned_eq, mulAntiAligned_eq]
  exact kkCore_blocks hk (antitone_sortedNonzeroBlock z₀ μ) (antitone_sortedNonzeroBlock z₀ ν)
    (sortedNonzeroBlock_nonneg z₀ hμ_s) (sortedNonzeroBlock_nonneg z₀ hν_s) hx_fl hy_fl
    (sortedNonzeroBlock_zero_le_one_sub_sum_of_isKType hk2 hμ_s hKμ)
    (sortedNonzeroBlock_zero_le_one_sub_sum_of_isKType hk2 hν_s hKν)

/-- Profile inequality part of `kk_core` for two K-type members of `body Q` (`4 ≤ card Q`). -/
theorem kk_core_psi_le {Q : Type*} [Fintype Q] {z₀ : Q} (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q)
    (hKμ : IsKType z₀ μ) (hKν : IsKType z₀ ν) :
    psi (Fintype.card Q)
        (mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν)) ≤
      mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) :=
  (kk_core hk hμ hν hKμ hKν).1

/-- Distribution-level K×D core bound: for a K-type member `μ ∈ body Q` and a D-type member
`ν ∈ body Q` (`4 ≤ card Q`), `psi (card Q) C ≤ A` and `C ≤ capRoot (card Q)`. -/
theorem kd_core {Q : Type*} [Fintype Q] {z₀ : Q} (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q)
    (hKμ : IsKType z₀ μ) (hDν : IsDType z₀ ν) :
    psi (Fintype.card Q)
        (mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν)) ≤
      mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ∧
    mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ≤
      capRoot (Fintype.card Q) := by
  have hk2 : 2 ≤ Fintype.card Q := by omega
  have _ : Nonempty Q := ⟨z₀⟩
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hν_s := mem_probSimplex_of_mem_body hν
  have hx_fl :
      psi (Fintype.card Q) (sortedNonzeroBlock z₀ μ ⟨0, by omega⟩) ≤
        sortedNonzeroBlock z₀ μ ⟨Fintype.card Q - 2, by omega⟩ := by
    rw [← smallestAtom_eq_sortedNonzeroBlock_last_of_isKType hk2 hKμ]
    exact psi_sortedNonzeroBlock_zero_le_smallestAtom_of_isKType hk2 hμ hKμ
  have hℓ_nn : 0 ≤ smallestAtom ν := le_smallestAtom_iff.mpr (mem_probSimplex_iff.mp hν_s).1
  have hy_sum : ∑ i, sortedNonzeroBlock z₀ ν i ≤ 1 := by
    rw [sum_sortedNonzeroBlock_eq_nonzeroMass z₀ hν_s]
    exact (nonzeroMass_mem_Icc hν_s).2
  have hy_disp :
      ∑ i, (sortedNonzeroBlock z₀ ν i - smallestAtom ν) ≤
        (∑ i, sortedNonzeroBlock z₀ ν i) ^ Fintype.card Q := by
    have hres : ∑ i, (sortedNonzeroBlock z₀ ν i - smallestAtom ν) = residualTotal z₀ ν := by
      simpa [sortedResidualBlock_apply] using sum_sortedResidualBlock z₀ hν_s
    rw [hres, sum_sortedNonzeroBlock_eq_nonzeroMass z₀ hν_s]
    exact residualTotal_le_nonzeroMass_pow_of_isDType hk hν hDν
  rw [mulAligned_eq, mulAntiAligned_eq]
  exact kdCore_blocks hk (antitone_sortedNonzeroBlock z₀ μ) (antitone_sortedNonzeroBlock z₀ ν)
    (sortedNonzeroBlock_nonneg z₀ hμ_s) hℓ_nn hx_fl
    (sortedNonzeroBlock_zero_le_one_sub_sum_of_isKType hk2 hμ_s hKμ)
    (smallestAtom_le_sortedNonzeroBlock z₀ ν) hy_sum hy_disp

/-- Symmetric distribution-level D×K core bound: for a D-type member `μ ∈ body Q` and a K-type
member `ν ∈ body Q` (`4 ≤ card Q`), `psi (card Q) C ≤ A` and `C ≤ capRoot (card Q)`. -/
theorem dk_core {Q : Type*} [Fintype Q] {z₀ : Q} (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q)
    (hDμ : IsDType z₀ μ) (hKν : IsKType z₀ ν) :
    psi (Fintype.card Q)
        (mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν)) ≤
      mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ∧
    mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ≤
      capRoot (Fintype.card Q) := by
  rw [mulAligned_comm, mulAntiAligned_comm]
  exact kd_core hk hν hμ hKν hDμ

/-- Complete distribution-level K-core theorem: if `μ, ν ∈ body Q` (`4 ≤ card Q`) and at least one
of `μ`, `ν` is K-type with respect to `z₀`, then the sorted nonzero block pairings satisfy
`psi (card Q) C ≤ A` and `C ≤ capRoot (card Q)`. -/
theorem k_core {Q : Type*} [Fintype Q] {z₀ : Q} (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q)
    (hK : IsKType z₀ μ ∨ IsKType z₀ ν) :
    psi (Fintype.card Q)
        (mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν)) ≤
      mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ∧
    mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ≤
      capRoot (Fintype.card Q) := by
  rcases hK with hKμ | hKν
  · rcases isKType_or_isDType z₀ ν with hKν | hDν
    · exact kk_core hk hμ hν hKμ hKν
    · exact kd_core hk hμ hν hKμ hDν
  · rcases isKType_or_isDType z₀ μ with hKμ | hDμ
    · exact kk_core hk hμ hν hKμ hKν
    · exact dk_core hk hμ hν hDμ hKν

/-- Distribution-level D-core theorem: for any two D-type members `μ, ν ∈ body Q` on a finite
carrier `Q` of cardinality at least `4`, the runner-up pairing of their sorted nonzero blocks
satisfies `psi (card Q) B ≤ mulBaseline z₀ μ ν` (holding unconditionally across all values of `B`,
including the branch `B > z`). -/
theorem d_core {Q : Type*} [Fintype Q] {z₀ : Q} (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q)
    (hDμ : IsDType z₀ μ) (hDν : IsDType z₀ ν) :
    psi (Fintype.card Q)
        (mulRunnerUp (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν)) ≤
      mulBaseline z₀ μ ν := by
  set k := Fintype.card Q
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hn2 : 2 ≤ k - 1 := by omega
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hν_s := mem_probSimplex_of_mem_body hν
  have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  set xhat := sortedResidualBlock z₀ μ
  set yhat := sortedResidualBlock z₀ ν
  have hR_sum : ∑ i, xhat i = residualTotal z₀ μ := sum_sortedResidualBlock z₀ hμ_s
  have hS_sum : ∑ i, yhat i = residualTotal z₀ ν := sum_sortedResidualBlock z₀ hν_s
  have hc_eq :
      ((k : ℝ) - 1) * smallestAtom μ * smallestAtom ν +
        smallestAtom μ * (∑ i, yhat i) + smallestAtom ν * (∑ i, xhat i) =
      mulBaseline z₀ μ ν := by
    rw [hR_sum, hS_sum, mulBaseline_eq, hcast1]
  have hB_eq :
      ((k : ℝ) - 1) * smallestAtom μ * smallestAtom ν +
        smallestAtom μ * (∑ i, yhat i) + smallestAtom ν * (∑ i, xhat i) +
        (xhat ⟨0, by omega⟩ * yhat ⟨1, hn2⟩ + xhat ⟨1, hn2⟩ * yhat ⟨0, by omega⟩ +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1), xhat i * yhat i) =
      mulRunnerUp (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) := by
    rw [hc_eq, ← mulRunnerUp_eq_of_two_le hn2 xhat yhat,
      ← mulRunnerUp_sortedNonzeroBlock_eq_add z₀ hk3 hμ_s hν_s]
  have hR_ge : 1 - secondLargestAtom μ - ((k : ℝ) - 1) * smallestAtom μ ≤ ∑ i, xhat i := by
    rw [hR_sum, ← hcast1]
    exact one_sub_secondLargestAtom_sub_le_residualTotal_of_isDType hk2 hDμ
  have hS_ge : 1 - secondLargestAtom ν - ((k : ℝ) - 1) * smallestAtom ν ≤ ∑ i, yhat i := by
    rw [hS_sum, ← hcast1]
    exact one_sub_secondLargestAtom_sub_le_residualTotal_of_isDType hk2 hDν
  have hx0_le :
      xhat ⟨0, by omega⟩ ≤ 1 - secondLargestAtom μ - ((k : ℝ) - 1) * smallestAtom μ := by
    rw [← hcast1]
    exact sortedResidualBlock_zero_le z₀ hk2 hμ_s
  have hy0_le :
      yhat ⟨0, by omega⟩ ≤ 1 - secondLargestAtom ν - ((k : ℝ) - 1) * smallestAtom ν := by
    rw [← hcast1]
    exact sortedResidualBlock_zero_le z₀ hk2 hν_s
  have hB_cap : mulRunnerUp (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ≤ capRoot k :=
    mulRunnerUp_le_capRoot z₀ hk hμ hν
  have hscal := dCore_scalar hk
    ⟨(secondLargestAtom_mem_Icc hμ_s).1, secondLargestAtom_le_capRoot hk2 hμ⟩
    ⟨(secondLargestAtom_mem_Icc hν_s).1, secondLargestAtom_le_capRoot hk2 hν⟩
    (mem_body_iff.mp hμ).2 (mem_body_iff.mp hν).2
    (smallestAtom_le_secondLargestAtom hk2) (smallestAtom_le_secondLargestAtom hk2)
    (two_mul_secondLargestAtom_add_mul_smallestAtom_le_one hk2 hμ_s)
    (two_mul_secondLargestAtom_add_mul_smallestAtom_le_one hk2 hν_s)
    (antitone_sortedResidualBlock z₀ μ) (antitone_sortedResidualBlock z₀ ν)
    (sortedResidualBlock_nonneg z₀ μ) (sortedResidualBlock_nonneg z₀ ν)
    hR_ge hx0_le (sortedResidualBlock_one_le z₀ μ hk3)
    hS_ge hy0_le (sortedResidualBlock_one_le z₀ ν hk3)
    (hB_eq.trans_le hB_cap)
  rwa [hB_eq, hc_eq] at hscal

/-! ## Absorbing-zero quasigroup gate, stability theorems, and read-once value distributions -/

/-- Absorbing-zero quasigroup gate closure: for every absorbing-zero quasigroup operation `op`
with absorbing element `z₀` on a finite carrier `Q` of cardinality at least `4`, fiber convolution
`opConv op` preserves `body Q`. -/
theorem opConv_mem_body_of_isAbsorbingZeroQuasigroupOp {Q : Type*} [Fintype Q]
    {z₀ : Q} {op : Q → Q → Q} (hop : IsAbsorbingZeroQuasigroupOp z₀ op)
    (hk : 4 ≤ Fintype.card Q) {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q) :
    opConv op μ ν ∈ body Q := by
  set k := Fintype.card Q
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hν_s := mem_probSimplex_of_mem_body hν
  set w := opConv op μ ν
  have hw_prob : w ∈ probSimplex Q := opConv_mem_probSimplex op hμ_s hν_s
  rw [mem_body_iff]
  refine ⟨hw_prob, ?_⟩
  obtain ⟨hA_le, h0_le_C, h1_le_B⟩ := mul_rearrangement hop hk μ ν
  by_cases hK : IsKType z₀ μ ∨ IsKType z₀ ν
  · have hKw : IsKType z₀ w := by
      rcases hK with hKμ | hKν
      · exact isKType_opConv_of_left hop hμ_s hν_s hKμ
      · exact isKType_opConv_of_right hop hμ_s hν_s hKν
    obtain ⟨hpsi_C_le_A, hC_cap⟩ := k_core hk hμ hν hK
    rw [secondLargestAtom_eq_sortedNonzeroBlock_zero_of_isKType hk2 hKw,
      smallestAtom_eq_sortedNonzeroBlock_last_of_isKType hk2 hKw]
    have hw0_nn := sortedNonzeroBlock_nonneg z₀ hw_prob ⟨0, by omega⟩
    have hmono := monotoneOn_psi_capRoot hk ⟨hw0_nn, h0_le_C.trans hC_cap⟩
      ⟨hw0_nn.trans h0_le_C, hC_cap⟩ h0_le_C
    exact (hmono.trans hpsi_C_le_A).trans hA_le
  · push Not at hK
    have hDμ : IsDType z₀ μ := isDType_iff.mpr hK.1
    have hDν : IsDType z₀ ν := isDType_iff.mpr hK.2
    obtain ⟨hpsi_z_le_c, hc_le_A, hc_le_z⟩ := dd_baseline_bounds hk hμ hν hDμ hDν
    have hwz_eq : w z₀ = 1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν :=
      opConv_zero_eq hop hμ_s hν_s
    rw [← hwz_eq] at hpsi_z_le_c hc_le_z
    have hc_le_min : mulBaseline z₀ μ ν ≤ smallestAtom w := by
      rw [smallestAtom_eq_min_sortedNonzeroBlock_last z₀ w hk2]
      exact le_min hc_le_z (hc_le_A.trans hA_le)
    rcases isKType_or_isDType z₀ w with hKw | hDw
    · rw [secondLargestAtom_eq_sortedNonzeroBlock_zero_of_isKType hk2 hKw]
      set H := sortedNonzeroBlock z₀ w ⟨0, by omega⟩
      have hH_nn : 0 ≤ H := sortedNonzeroBlock_nonneg z₀ hw_prob ⟨0, by omega⟩
      have hz_Icc : w z₀ ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_mem_probSimplex hw_prob z₀
      have hH_le_z : H ≤ w z₀ := (isKType_iff_sortedNonzeroBlock_zero_le z₀ w hk2).mp hKw
      have hH_sharp : H ≤ sharpComp k (w z₀) := by
        let i₀ : Fin (k - 1) := ⟨0, by omega⟩
        have hsum_w : ∑ i, sortedNonzeroBlock z₀ w i = 1 - w z₀ := by
          rw [sum_sortedNonzeroBlock_eq_nonzeroMass z₀ hw_prob, nonzeroMass_apply]
        have hsplit :
            ∑ i, sortedNonzeroBlock z₀ w i =
              H + ∑ i ∈ Finset.univ.erase i₀, sortedNonzeroBlock z₀ w i :=
          (Finset.add_sum_erase Finset.univ (sortedNonzeroBlock z₀ w) (Finset.mem_univ i₀)).symm
        have hcard : (Finset.univ.erase i₀).card = k - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
          omega
        have hcast2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          rw [Nat.cast_sub hk2, Nat.cast_ofNat]
        have hlow : ∀ i ∈ Finset.univ.erase i₀, psi k (w z₀) ≤ sortedNonzeroBlock z₀ w i := by
          intro i _
          exact (hpsi_z_le_c.trans (hc_le_A.trans hA_le)).trans
            (antitone_sortedNonzeroBlock z₀ w (show i.1 ≤ k - 2 by omega))
        have htail :
            ((k : ℝ) - 2) * psi k (w z₀) ≤
              ∑ i ∈ Finset.univ.erase i₀, sortedNonzeroBlock z₀ w i := by
          calc
            ((k : ℝ) - 2) * psi k (w z₀) =
                ((Finset.univ.erase i₀).card : ℝ) * psi k (w z₀) := by rw [hcard, hcast2]
            _ = ∑ _ ∈ Finset.univ.erase i₀, psi k (w z₀) := by simp
            _ ≤ ∑ i ∈ Finset.univ.erase i₀, sortedNonzeroBlock z₀ w i := Finset.sum_le_sum hlow
        rw [sharpComp_eq]
        linarith
      exact (psi_le_psi_of_le_and_le_sharpComp hk hH_nn hz_Icc hH_le_z hH_sharp).trans
        (hpsi_z_le_c.trans hc_le_min)
    · set B := mulRunnerUp (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν)
      rcases le_or_gt B (w z₀) with hBz | hzB
      · rw [secondLargestAtom_eq_apply_zero_of_isDType_of_le hk3 hDw (h1_le_B.trans hBz)]
        exact hpsi_z_le_c.trans hc_le_min
      · have hsec_le_B : secondLargestAtom w ≤ B :=
          (secondLargestAtom_le_max_sortedNonzeroBlock_one z₀ w hk3).trans
            (max_le hzB.le h1_le_B)
        have hB_cap : B ≤ capRoot k := mulRunnerUp_le_capRoot z₀ hk hμ hν
        have hsec_nn : 0 ≤ secondLargestAtom w := (secondLargestAtom_mem_Icc hw_prob).1
        have hmono := monotoneOn_psi_capRoot hk ⟨hsec_nn, hsec_le_B.trans hB_cap⟩
          ⟨hsec_nn.trans hsec_le_B, hB_cap⟩ hsec_le_B
        exact (hmono.trans (d_core hk hμ hν hDμ hDν)).trans hc_le_min

/-- Multiplicative convolution on any finite `GroupWithZero` of cardinality at least `4` preserves
`body G₀`. -/
theorem mulConv_mem_body_of_groupWithZero {G₀ : Type*} [Fintype G₀] [GroupWithZero G₀]
    (hk : 4 ≤ Fintype.card G₀) {μ ν : G₀ → ℝ} (hμ : μ ∈ body G₀) (hν : ν ∈ body G₀) :
    mulConv μ ν ∈ body G₀ := by
  rw [mulConv_def]
  exact opConv_mem_body_of_isAbsorbingZeroQuasigroupOp
    (GroupWithZero.isAbsorbingZeroQuasigroupOp G₀) hk hμ hν

/-- Multiplicative convolution on any finite field of cardinality at least `4` preserves
`body F`. -/
theorem mulConv_mem_body {F : Type*} [Field F] [Fintype F]
    (hk : 4 ≤ Fintype.card F) {μ ν : F → ℝ} (hμ : μ ∈ body F) (hν : ν ∈ body F) :
    mulConv μ ν ∈ body F :=
  mulConv_mem_body_of_groupWithZero hk hμ hν

/-- Two ordinary quasigroup operations on the same finite carrier `Q` of cardinality at least `4`
both preserve `body Q` under fiber convolution. -/
theorem two_quasigroup_gates_mem_body {Q : Type*} [Fintype Q] {add mul : Q → Q → Q}
    (hadd : IsQuasigroupOp add) (hmul : IsQuasigroupOp mul) (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q) :
    opConv add μ ν ∈ body Q ∧ opConv mul μ ν ∈ body Q :=
  ⟨opConv_mem_body_of_isQuasigroupOp hadd hk hμ hν,
    opConv_mem_body_of_isQuasigroupOp hmul hk hμ hν⟩

/-- Quasigroup extension theorem: on any finite carrier `Q` of cardinality at least `4`, an
ordinary quasigroup operation `add` and an absorbing-zero quasigroup operation `mul` (with no
compatibility law assumed between them) both preserve `body Q` under fiber convolution. -/
theorem quasigroup_gates_mem_body {Q : Type*} [Fintype Q] {z₀ : Q} {add mul : Q → Q → Q}
    (hadd : IsQuasigroupOp add) (hmul : IsAbsorbingZeroQuasigroupOp z₀ mul)
    (hk : 4 ≤ Fintype.card Q) {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q) :
    opConv add μ ν ∈ body Q ∧ opConv mul μ ν ∈ body Q :=
  ⟨opConv_mem_body_of_isQuasigroupOp hadd hk hμ hν,
    opConv_mem_body_of_isAbsorbingZeroQuasigroupOp hmul hk hμ hν⟩

/-- Both additive and multiplicative convolution preserve `body F` on every finite field `F` of
cardinality at least `4`. -/
theorem field_convolutions_mem_body {F : Type*} [Field F] [Fintype F]
    (hk : 4 ≤ Fintype.card F) {μ ν : F → ℝ} (hμ : μ ∈ body F) (hν : ν ∈ body F) :
    addConv μ ν ∈ body F ∧ mulConv μ ν ∈ body F :=
  ⟨addConv_mem_body hk hμ hν, mulConv_mem_body hk hμ hν⟩

/-- Combined stability of the invariant body: additive convolution preserves `body G` on every
finite abelian group `G` of cardinality at least `4`, and multiplicative convolution preserves
`body F` on every finite field `F` of cardinality at least `4`. -/
theorem body_stable {G F : Type*} [AddCommGroup G] [Fintype G] [Field F] [Fintype F]
    (hkG : 4 ≤ Fintype.card G) (hkF : 4 ≤ Fintype.card F) :
    (∀ {μ ν : G → ℝ}, μ ∈ body G → ν ∈ body G → addConv μ ν ∈ body G) ∧
    (∀ {μ ν : F → ℝ}, μ ∈ body F → ν ∈ body F → mulConv μ ν ∈ body F) :=
  ⟨fun hμ hν ↦ addConv_mem_body hkG hμ hν, fun hμ hν ↦ mulConv_mem_body hkF hμ hν⟩

/-- Read-once polynomial value-distribution theorem: over any finite field `F` of cardinality at
least `4`, the output distribution of every read-once multivariate polynomial on independent
uniform inputs belongs to `body F`. -/
theorem IsReadOncePoly.valueDist_eval_mem_body {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] (hk : 4 ≤ Fintype.card F) {p : MvPolynomial σ F}
    (hp : IsReadOncePoly p) :
    valueDist (fun x : σ → F ↦ MvPolynomial.eval x p) ∈ body F := by
  classical
  exact hp.valueDist_eval_mem_of_closed (uniformLaw_mem_body (by omega))
    (single_mem_body (by omega)) (addConv_mem_body hk) (mulConv_mem_body hk)

/-- Read-once formula value-distribution theorem: over any finite field `F` of cardinality at
least `4`, the output distribution of every read-once algebraic formula tree on independent
uniform inputs belongs to `body F`. -/
theorem ReadOnceFormula.valueDist_eval_mem_body {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] (hk : 4 ≤ Fintype.card F) {φ : ReadOnceFormula σ F}
    (hφ : φ.IsReadOnce) :
    valueDist (fun x : σ → F ↦ φ.eval x) ∈ body F := by
  classical
  exact ReadOnceFormula.valueDist_eval_mem_of_closed (uniformLaw_mem_body (by omega))
    (single_mem_body (by omega)) (addConv_mem_body hk) (mulConv_mem_body hk) hφ

/-- Every read-once multivariate polynomial over a finite field `F` of cardinality at least `4`
has uniform-input output distribution in `naiveSpreadRegion F`. -/
theorem IsReadOncePoly.valueDist_eval_mem_naiveSpreadRegion {σ F : Type*} [Fintype σ]
    [DecidableEq σ] [Field F] [Fintype F] (hk : 4 ≤ Fintype.card F) {p : MvPolynomial σ F}
    (hp : IsReadOncePoly p) :
    valueDist (fun x : σ → F ↦ MvPolynomial.eval x p) ∈ naiveSpreadRegion F :=
  body_subset_naiveSpreadRegion (by omega) (hp.valueDist_eval_mem_body hk)

/-- Every read-once algebraic formula tree over a finite field `F` of cardinality at least `4`
has uniform-input output distribution in `naiveSpreadRegion F`. -/
theorem ReadOnceFormula.valueDist_eval_mem_naiveSpreadRegion {σ F : Type*} [Fintype σ]
    [DecidableEq σ] [Field F] [Fintype F] (hk : 4 ≤ Fintype.card F) {φ : ReadOnceFormula σ F}
    (hφ : φ.IsReadOnce) :
    valueDist (fun x : σ → F ↦ φ.eval x) ∈ naiveSpreadRegion F :=
  body_subset_naiveSpreadRegion (by omega) (ReadOnceFormula.valueDist_eval_mem_body hk hφ)

/-! ## Exact-volume exponential and root asymptotics on `volumeFraction` -/

/-- Sharp logarithmic asymptotic for the normalized relative volume `volumeFraction m` (`k = m + 2`)
at the unique positive saddle point `c`. -/
theorem tendsto_log_volumeFraction_div {c : ℝ} (hc : IsVolumeSaddle c) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.log (volumeFraction m) / ((m + 2 : ℕ) : ℝ))
      Filter.atTop (nhds (volumeLogRate c)) :=
  tendsto_log_of_eventually_eq_exactVolumeIntegral
    (fun _ hm ↦ volumeFraction_eq_exactVolumeIntegral hm) hc

/-- Sharp root-exponential asymptotic for the normalized relative volume `volumeFraction m`
(`k = m + 2`) at the unique positive saddle point `c`. -/
theorem tendsto_rpow_volumeFraction {c : ℝ} (hc : IsVolumeSaddle c) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.rpow (volumeFraction m) (1 / ((m + 2 : ℕ) : ℝ)))
      Filter.atTop (nhds (volumeRootRate c)) :=
  tendsto_rpow_of_eventually_eq_exactVolumeIntegral
    (fun _ hm ↦ volumeFraction_eq_exactVolumeIntegral hm) hc

/-- Order-indexed logarithmic asymptotic `log (volumeFraction (k - 2)) / k → volumeLogRate c` as
`k → ∞` at the unique positive saddle point `c`. -/
theorem tendsto_log_volumeFraction_sub_two_div {c : ℝ} (hc : IsVolumeSaddle c) :
    Filter.Tendsto
      (fun k : ℕ ↦ Real.log (volumeFraction (k - 2)) / (k : ℝ))
      Filter.atTop (nhds (volumeLogRate c)) := by
  refine ((tendsto_log_volumeFraction_div hc).comp (Filter.tendsto_sub_atTop_nat 2)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  dsimp only [Function.comp_apply]
  rw [Nat.sub_add_cancel hk]

/-- Order-indexed root-exponential asymptotic `volumeFraction (k - 2) ^ (1 / k) → volumeRootRate c`
as `k → ∞` at the unique positive saddle point `c`. -/
theorem tendsto_rpow_volumeFraction_sub_two {c : ℝ} (hc : IsVolumeSaddle c) :
    Filter.Tendsto
      (fun k : ℕ ↦ Real.rpow (volumeFraction (k - 2)) (1 / (k : ℝ)))
      Filter.atTop (nhds (volumeRootRate c)) := by
  refine ((tendsto_rpow_volumeFraction hc).comp (Filter.tendsto_sub_atTop_nat 2)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  dsimp only [Function.comp_apply]
  rw [Nat.sub_add_cancel hk]

/-- Sharp exponential asymptotics for `volumeFraction`: there exists a unique positive saddle `c`
satisfying `IsVolumeSaddle c`, and `log (volumeFraction m) / (m + 2)` converges to
`volumeLogRate c`. -/
theorem exact_volume_exponential_asymptotics :
    ∃ c : ℝ,
      IsVolumeSaddle c ∧
      (∀ d : ℝ, IsVolumeSaddle d → d = c) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ Real.log (volumeFraction m) / ((m + 2 : ℕ) : ℝ))
        Filter.atTop (nhds (volumeLogRate c)) := by
  obtain ⟨c, hc, hunique⟩ := existsUnique_isVolumeSaddle
  exact ⟨c, hc, hunique, tendsto_log_volumeFraction_div hc⟩

/-- Sharp root-exponential asymptotics for `volumeFraction`: there exists a unique positive saddle
`c` satisfying `IsVolumeSaddle c`, and `volumeFraction m ^ (1 / (m + 2))` converges to
`volumeRootRate c`. -/
theorem exact_volume_root_asymptotics :
    ∃ c : ℝ,
      IsVolumeSaddle c ∧
      (∀ d : ℝ, IsVolumeSaddle d → d = c) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ Real.rpow (volumeFraction m) (1 / ((m + 2 : ℕ) : ℝ)))
        Filter.atTop (nhds (volumeRootRate c)) := by
  obtain ⟨c, hc, hunique⟩ := existsUnique_isVolumeSaddle
  exact ⟨c, hc, hunique, tendsto_rpow_volumeFraction hc⟩

/-! ## Concrete intended-domain instantiations over `ZMod 5` -/

/-- Subtraction on `ZMod 5` is a non-associative, non-commutative quasigroup operation whose fiber
convolution preserves `body (ZMod 5)`. -/
theorem sub_zmod5_isQuasigroupOp_and_preserves_body :
    IsQuasigroupOp (fun a b : ZMod 5 ↦ a - b) ∧
    (¬ ∀ a b c : ZMod 5, (a - b) - c = a - (b - c)) ∧
    ∀ {μ ν : ZMod 5 → ℝ}, μ ∈ body (ZMod 5) → ν ∈ body (ZMod 5) →
      opConv (fun a b : ZMod 5 ↦ a - b) μ ν ∈ body (ZMod 5) := by
  have hq : IsQuasigroupOp (fun a b : ZMod 5 ↦ a - b) := by
    rw [isQuasigroupOp_iff]
    refine ⟨fun a ↦ ⟨fun x y h ↦ ?_, fun z ↦ ⟨a - z, by ring⟩⟩,
      fun b ↦ ⟨fun x y h ↦ ?_, fun z ↦ ⟨z + b, by ring⟩⟩⟩
    · dsimp only at h
      exact sub_right_injective h
    · dsimp only at h
      exact sub_left_injective h
  have hnonassoc : ¬ ∀ a b c : ZMod 5, (a - b) - c = a - (b - c) := by
    intro h
    have h01 := h 0 0 1
    revert h01
    decide
  exact ⟨hq, hnonassoc, fun hμ hν ↦
    opConv_mem_body_of_isQuasigroupOp hq (by rw [ZMod.card 5]; decide) hμ hν⟩

/-- The bilinear read-once polynomial `X 0 * X 1 + X 2 * X 3` over `ZMod 5` satisfies
`IsReadOncePoly` and its uniform-input value distribution belongs to `body (ZMod 5)`. -/
theorem bilinear_readOncePoly_zmod5_mem_body :
    let p : MvPolynomial (Fin 4) (ZMod 5) :=
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3
    IsReadOncePoly p ∧
      valueDist (fun x : Fin 4 → ZMod 5 ↦ MvPolynomial.eval x p) ∈ body (ZMod 5) := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp01 : IsReadOncePoly (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 :
      MvPolynomial (Fin 4) (ZMod 5)) := by
    refine IsReadOncePoly.mul (IsReadOncePoly.var 0) (IsReadOncePoly.var 1) ?_
    rw [MvPolynomial.vars_X, MvPolynomial.vars_X]
    decide
  have hp23 : IsReadOncePoly (MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3 :
      MvPolynomial (Fin 4) (ZMod 5)) := by
    refine IsReadOncePoly.mul (IsReadOncePoly.var 2) (IsReadOncePoly.var 3) ?_
    rw [MvPolynomial.vars_X, MvPolynomial.vars_X]
    decide
  have hp : IsReadOncePoly
      (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 +
        MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) (ZMod 5)) := by
    refine IsReadOncePoly.add hp01 hp23 ?_
    have hsub01 := MvPolynomial.vars_mul
      (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) (ZMod 5)) (MvPolynomial.X 1)
    have hsub23 := MvPolynomial.vars_mul
      (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) (ZMod 5)) (MvPolynomial.X 3)
    rw [MvPolynomial.vars_X, MvPolynomial.vars_X] at hsub01 hsub23
    exact Disjoint.mono hsub01 hsub23 (by decide)
  exact ⟨hp, hp.valueDist_eval_mem_body (by rw [ZMod.card 5]; decide)⟩

/-- At least one of the two explicit `ZMod 5` spread-inequality laws `obstructionLaw₁`,
`obstructionLaw₂` lies outside `body (ZMod 5)`, witnessing strict inclusion of `body (ZMod 5)` in
`naiveSpreadRegion (ZMod 5)`. -/
theorem not_both_obstructionLaws_mem_body_zmod5 :
    ¬ (obstructionLaw₁ ∈ body (ZMod 5) ∧ obstructionLaw₂ ∈ body (ZMod 5)) := by
  rintro ⟨h₁, h₂⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hprod : mulConv obstructionLaw₁ obstructionLaw₂ ∈ body (ZMod 5) :=
    mulConv_mem_body (by rw [ZMod.card 5]; decide) h₁ h₂
  have hspread : mulConv obstructionLaw₁ obstructionLaw₂ ∈ naiveSpreadRegion (ZMod 5) :=
    body_subset_naiveSpreadRegion (by rw [ZMod.card 5]; decide) hprod
  exact mulConv_obstructionLaws_not_mem_naiveSpreadRegion hspread

end Papers.arxiv_2608_00081

end
