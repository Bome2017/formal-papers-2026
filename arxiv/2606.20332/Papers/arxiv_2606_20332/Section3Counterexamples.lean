module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, Juan Ruiz-Álvarez, Bo Wang,
   Dionisio-Félix Yáñez, "Data dependent Shepard approximation through and adaptive modification
   of the shape parameter", arXiv:2606.20332, https://arxiv.org/abs/2606.20332. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20332.SmearingBeltAnalysis

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 3 Sharpness Counterexamples for Adaptive Shepard Smearing Analysis

Sharpness counterexamples complementing `SmearingBeltAnalysis.lean` for Section 3 (`lines 346–441`)
of José Kuruc, Juan Ruiz-Álvarez, Bo Wang, and Dionisio F. Yáñez, *Data dependent Shepard
approximation through an adaptive modification of the shape parameter* (`arXiv:2606.20332`):

1. **Counterexamples to `\eqref{salto}` at proof line 409**:
   - `AdaptiveShepard.not_sideWeightedAvg_sub_le_salto_of_farNodes`: even with `fPlus ≡ 0`, linear
     `fMinus`, `interfaceDist {0} x ≤ R`, and every near pair `(i, j) ∈ I⁺_near × I⁻_near` giving
     `|fPlus (node i) - fMinus (node j)| = 0`, far wrong-side nodes in `I⁻_far` force
     `|f̄⁻(x) - fPlus x| > ‖f‖_d`.
   - `AdaptiveShepard.not_sideWeightedAvg_sub_le_salto_of_varying_fPlus`: even with `I⁻_far = ∅` and
     `I⁺_far = ∅`, a smooth nonconstant `fPlus` can violate `|f̄⁻(x) - fPlus x| ≤ ‖f‖_d`.
2. **Counterexamples to Theorem `\label{thm:thinning-local}` (`lines 364–396`, `437–441`)**:
   - `AdaptiveShepard.not_error_le_of_unshifted_smearingThreshold`: dropping `δ_smooth` inside
     `smearingThreshold` (replacing `δ - δ_smooth` by `δ`) invalidates the error bound `|E(x)| ≤ δ`,
     witnessed on a 3-node Gaussian configuration with smooth `fPlus`, `I⁻_far = ∅`,
     `M_jump = ‖f‖_d`, and all local hypotheses satisfied.
   - `AdaptiveShepard.not_smearingThresholdRaw_radicand_nonneg`: under `(A1)`–`(A3)` and the
     floor hypothesis `farErrorFloor + δ_smooth < δ`, the unclamped logarithm in
     `smearingThresholdRaw` can be strictly negative unless clamped with `max 0`.
   - `AdaptiveShepard.not_smearingBelt_width_ratio_le`: even for genuine adaptive weights
     `ε_adap i = adaptiveShape ε c C t (I_val i)` satisfying `(A1)`–`(A3)` and the floor condition
     on `Set.Ioi 0`, the ratio of global belt widths need not satisfy the pointwise threshold-ratio
     bound.

## Main declarations

* `AdaptiveShepard.not_sideWeightedAvg_sub_le_salto_of_farNodes`
* `AdaptiveShepard.not_sideWeightedAvg_sub_le_salto_of_varying_fPlus`
* `AdaptiveShepard.not_error_le_of_unshifted_smearingThreshold`
* `AdaptiveShepard.not_smearingThresholdRaw_radicand_nonneg`
* `AdaptiveShepard.not_smearingBelt_width_ratio_le`

## Source correspondence

`main_arxiv.tex` (`arXiv:2606.20332`, Section 3):
* Jump bound `\eqref{salto}` (`lines 346–350`, `409`):
  `AdaptiveShepard.not_sideWeightedAvg_sub_le_salto_of_farNodes`,
  `AdaptiveShepard.not_sideWeightedAvg_sub_le_salto_of_varying_fPlus`.
* Theorem `\label{thm:thinning-local}` (`lines 364–396`, `437–441`):
  `AdaptiveShepard.not_error_le_of_unshifted_smearingThreshold`,
  `AdaptiveShepard.not_smearingThresholdRaw_radicand_nonneg`,
  `AdaptiveShepard.not_smearingBelt_width_ratio_le`.

-/

@[expose] public section

namespace Papers.arxiv_2606_20332

namespace AdaptiveShepard

private lemma interfaceDist_singleton_zero (z : ℝ) : interfaceDist {0} z = |z| := by
  rw [interfaceDist_def, Metric.infDist_singleton, dist_eq_norm, sub_zero, Real.norm_eq_abs]

/-- Counterexample showing that the near-pair jump maximum over `I⁺_near × I⁻_near` need not
bound `|f̄⁻(x) - f⁺(x)|` when `I⁻_far` is nonempty: here `fPlus ≡ 0`,
`fMinus z = -1 - 2 * z`, `interfaceDist {0} x = 1 / 2 ≤ R`, every near pair gives `0`, yet
`|f̄⁻(x) - fPlus x| > 0`. -/
theorem not_sideWeightedAvg_sub_le_salto_of_farNodes :
    ∃ (Iplus Iminus : Finset (Fin 3)) (node : Fin 3 → ℝ) (fPlus fMinus : ℝ → ℝ)
      (x R ε : ℝ),
      Disjoint Iplus Iminus ∧
      ContDiff ℝ ⊤ fPlus ∧ ContDiff ℝ ⊤ fMinus ∧
      (∀ i ∈ Iplus, 0 < node i) ∧ (∀ i ∈ Iminus, node i < 0) ∧
      0 < x ∧ interfaceDist {0} x ≤ R ∧ 0 < ε ∧ 0 < R ∧
      (nearWrongNodes Iminus node {0} R).Nonempty ∧
      (farWrongNodes Iminus node {0} R).Nonempty ∧
      sSup {r : ℝ | ∃ i ∈ nearWrongNodes Iplus node {0} R,
          ∃ j ∈ nearWrongNodes Iminus node {0} R, r = |fPlus (node i) - fMinus (node j)|} <
        |sideWeightedAvg Iminus node (fMinus ∘ node) gaussianRBF (fun _ ↦ ε) x - fPlus x| := by
  let Iplus : Finset (Fin 3) := {0}
  let Iminus : Finset (Fin 3) := {1, 2}
  let node : Fin 3 → ℝ := ![1 / 4, -(1 / 2), -2]
  let fPlus : ℝ → ℝ := fun _ ↦ 0
  let fMinus : ℝ → ℝ := fun z ↦ -1 - 2 * z
  let x : ℝ := 1 / 2
  let R : ℝ := 1
  let ε : ℝ := 1
  have hdisj : Disjoint Iplus Iminus := by decide
  have hfP : ContDiff ℝ ⊤ fPlus := contDiff_const
  have hfM : ContDiff ℝ ⊤ fMinus := contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hnearPlus : nearWrongNodes Iplus node {0} R = {0} := by
    ext i
    simp only [mem_nearWrongNodes, Iplus, Finset.mem_singleton]
    refine ⟨And.left, ?_⟩
    rintro rfl
    refine ⟨rfl, ?_⟩
    rw [interfaceDist_singleton_zero]
    norm_num [node, R]
  have hnearMinus : nearWrongNodes Iminus node {0} R = {1} := by
    ext i
    simp only [mem_nearWrongNodes, Iminus, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hle⟩
      · rfl
      · exfalso; rw [interfaceDist_singleton_zero] at hle; norm_num [node, R] at hle
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rw [interfaceDist_singleton_zero]
      norm_num [node, R]
  have hfarMinus : farWrongNodes Iminus node {0} R = {2} := by
    ext i
    simp only [mem_farWrongNodes, Iminus, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hgt⟩
      · exfalso; rw [interfaceDist_singleton_zero] at hgt; norm_num [node, R] at hgt
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rw [interfaceDist_singleton_zero]
      norm_num [node, R]
  have hsSup0 :
      sSup {r : ℝ | ∃ i ∈ nearWrongNodes Iplus node {0} R,
          ∃ j ∈ nearWrongNodes Iminus node {0} R, r = |fPlus (node i) - fMinus (node j)|} = 0 := by
    rw [hnearPlus, hnearMinus]
    have hset :
        {r : ℝ | ∃ i ∈ ({0} : Finset (Fin 3)), ∃ j ∈ ({1} : Finset (Fin 3)),
            r = |fPlus (node i) - fMinus (node j)|} = {0} := by
      ext r
      simp only [Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl, j, rfl, rfl⟩
        norm_num [fPlus, fMinus, node]
      · rintro rfl
        exact ⟨0, rfl, 1, rfl, by norm_num [fPlus, fMinus, node]⟩
    rw [hset, csSup_singleton]
  have havg_pos :
      0 < sideWeightedAvg Iminus node (fMinus ∘ node) gaussianRBF (fun _ ↦ ε) x := by
    rw [sideWeightedAvg_def, sideWeightSum_def]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hw_pos : ∀ i ∈ Iminus, 0 < gaussianRBF (ε * ‖x - node i‖) := fun _ _ ↦ gaussianRBF_pos _
    have hden_pos : 0 < ∑ i ∈ Iminus, gaussianRBF (ε * ‖x - node i‖) :=
      Finset.sum_pos hw_pos ⟨1, by simp [Iminus]⟩
    have hnum_eq :
        (∑ i ∈ Iminus, gaussianRBF (ε * ‖x - node i‖) * (fMinus ∘ node) i) =
          gaussianRBF (ε * ‖x - node 2‖) * 3 := by
      simp only [Iminus, Finset.sum_pair h12, Function.comp_apply]
      have hf1 : fMinus (node 1) = 0 := by norm_num [fMinus, node]
      have hf2 : fMinus (node 2) = 3 := by norm_num [fMinus, node]
      rw [hf1, hf2, mul_zero, zero_add]
    rw [hnum_eq]
    exact div_pos (mul_pos (gaussianRBF_pos _) (by norm_num)) hden_pos
  refine ⟨Iplus, Iminus, node, fPlus, fMinus, x, R, ε, hdisj, hfP, hfM, ?_, ?_, by norm_num,
    ?_, one_pos, one_pos, ?_, ?_, ?_⟩
  · intro i hi; rcases Finset.mem_singleton.mp hi with rfl; norm_num [node]
  · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
    · norm_num [node]
    · rcases Finset.mem_singleton.mp hi with rfl; norm_num [node]
  · rw [interfaceDist_singleton_zero]; norm_num [x, R]
  · rw [hnearMinus]; exact Finset.singleton_nonempty 1
  · rw [hfarMinus]; exact Finset.singleton_nonempty 2
  · rw [hsSup0, show fPlus x = 0 from rfl, sub_zero, abs_of_pos havg_pos]
    exact havg_pos

/-- Counterexample showing that the near-pair jump maximum over `I⁺_near × I⁻_near` also fails
to bound `|f̄⁻(x) - f⁺(x)|` when `I⁻_far = ∅` and `I⁺_far = ∅` if `f⁺` is nonconstant
(`fPlus z = z`): here every node is near, the near-pair supremum equals `1 / 2`, yet
`|f̄⁻(x) - fPlus x| = 1 > 1 / 2`. -/
theorem not_sideWeightedAvg_sub_le_salto_of_varying_fPlus :
    ∃ (Iplus Iminus : Finset (Fin 2)) (node : Fin 2 → ℝ) (fPlus fMinus : ℝ → ℝ)
      (x R ε : ℝ),
      Disjoint Iplus Iminus ∧
      ContDiff ℝ ⊤ fPlus ∧ ContDiff ℝ ⊤ fMinus ∧
      (∀ i ∈ Iplus, 0 < node i) ∧ (∀ i ∈ Iminus, node i < 0) ∧
      0 < x ∧ interfaceDist {0} x ≤ R ∧ 0 < ε ∧ 0 < R ∧
      farWrongNodes Iplus node {0} R = ∅ ∧
      farWrongNodes Iminus node {0} R = ∅ ∧
      sSup {r : ℝ | ∃ i ∈ nearWrongNodes Iplus node {0} R,
          ∃ j ∈ nearWrongNodes Iminus node {0} R, r = |fPlus (node i) - fMinus (node j)|} <
        |sideWeightedAvg Iminus node (fMinus ∘ node) gaussianRBF (fun _ ↦ ε) x - fPlus x| := by
  let Iplus : Finset (Fin 2) := {0}
  let Iminus : Finset (Fin 2) := {1}
  let node : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
  let fPlus : ℝ → ℝ := id
  let fMinus : ℝ → ℝ := fun _ ↦ 0
  let x : ℝ := 1
  let R : ℝ := 2
  let ε : ℝ := 1
  have hdisj : Disjoint Iplus Iminus := by decide
  have hfarP : farWrongNodes Iplus node {0} R = ∅ := by
    ext i
    simp only [mem_farWrongNodes, Finset.notMem_empty, iff_false, not_and, not_lt, Iplus,
      Finset.mem_singleton]
    rintro rfl
    rw [interfaceDist_singleton_zero]
    norm_num [node, R]
  have hfarM : farWrongNodes Iminus node {0} R = ∅ := by
    ext i
    simp only [mem_farWrongNodes, Finset.notMem_empty, iff_false, not_and, not_lt, Iminus,
      Finset.mem_singleton]
    rintro rfl
    rw [interfaceDist_singleton_zero]
    norm_num [node, R]
  have hnearP : nearWrongNodes Iplus node {0} R = {0} := by
    have h := nearWrongNodes_union_farWrongNodes Iplus node {0} R
    rw [hfarP, Finset.union_empty] at h
    exact h
  have hnearM : nearWrongNodes Iminus node {0} R = {1} := by
    have h := nearWrongNodes_union_farWrongNodes Iminus node {0} R
    rw [hfarM, Finset.union_empty] at h
    exact h
  have hsSup :
      sSup {r : ℝ | ∃ i ∈ nearWrongNodes Iplus node {0} R,
          ∃ j ∈ nearWrongNodes Iminus node {0} R, r = |fPlus (node i) - fMinus (node j)|} =
        1 / 2 := by
    rw [hnearP, hnearM]
    have hset :
        {r : ℝ | ∃ i ∈ ({0} : Finset (Fin 2)), ∃ j ∈ ({1} : Finset (Fin 2)),
            r = |fPlus (node i) - fMinus (node j)|} = {1 / 2} := by
      ext r
      simp only [Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl, j, rfl, rfl⟩
        norm_num [fPlus, fMinus, node]
      · rintro rfl
        exact ⟨0, rfl, 1, rfl, by norm_num [fPlus, fMinus, node]⟩
    rw [hset, csSup_singleton]
  have havg0 :
      sideWeightedAvg Iminus node (fMinus ∘ node) gaussianRBF (fun _ ↦ ε) x = 0 := by
    simp [sideWeightedAvg_def, Iminus, fMinus]
  refine ⟨Iplus, Iminus, node, fPlus, fMinus, x, R, ε, hdisj, contDiff_id, contDiff_const,
    ?_, ?_, one_pos, ?_, one_pos, by norm_num, hfarP, hfarM, ?_⟩
  · intro i hi; rcases Finset.mem_singleton.mp hi with rfl; norm_num [node]
  · intro i hi; rcases Finset.mem_singleton.mp hi with rfl; norm_num [node]
  · rw [interfaceDist_singleton_zero]; norm_num [x, R]
  · rw [hsSup, havg0, show fPlus x = 1 from rfl]
    norm_num

private noncomputable def unshiftedThreshX : ℝ :=
  smearingThreshold 1 1 (1 / 2) (gaussianRBF (1 / 10)) 0 1 2 1

private noncomputable def unshiftedThreshNode : Fin 3 → ℝ :=
  ![unshiftedThreshX + 1 / 10, -(1 / 10 : ℝ), 2]

private lemma unshiftedThreshX_nonneg : 0 ≤ unshiftedThreshX :=
  smearingThreshold_nonneg zero_le_one zero_le_one

private lemma unshiftedThreshX_sq : unshiftedThreshX ^ 2 = Real.log 2 + 1 / 100 := by
  have hφ_pos : 0 < gaussianRBF (1 / 10) := gaussianRBF_pos _
  have hφ_le : gaussianRBF (1 / 10) ≤ 1 := by
    simpa using antitoneOn_gaussianRBF le_rfl (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have hx_eq : unshiftedThreshX = smearingThresholdRaw 1 1 (1 / 2) (gaussianRBF (1 / 10)) 0 1 2 1 :=
    smearingThreshold_eq_raw_of_le (by linarith) (by linarith)
  have harg : (1 : ℝ) * 1 / ((1 / 2 : ℝ) * gaussianRBF (1 / 10) - 1 * 0) =
      2 * Real.exp (1 / 100) := by
    rw [gaussianRBF_def, Real.exp_neg]
    norm_num
    field_simp
  have hlog : Real.log (2 * Real.exp (1 / 100)) = Real.log 2 + 1 / 100 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hx_raw : unshiftedThreshX = Real.sqrt (Real.log 2 + 1 / 100) := by
    rw [hx_eq, smearingThresholdRaw_def, harg, hlog, Real.sqrt_eq_rpow]
    norm_num
  rw [hx_raw]
  exact Real.sq_sqrt (by linarith [Real.log_two_gt_d9])

private lemma unshiftedThreshX_gt : 4 / 5 < unshiftedThreshX := by
  have hsq : (4 / 5 : ℝ) ^ 2 < unshiftedThreshX ^ 2 := by
    rw [unshiftedThreshX_sq]; linarith [Real.log_two_gt_d9]
  have := unshiftedThreshX_nonneg
  nlinarith

private lemma unshiftedThreshX_lt : unshiftedThreshX < 9 / 10 := by
  have hsq : unshiftedThreshX ^ 2 < (9 / 10 : ℝ) ^ 2 := by
    rw [unshiftedThreshX_sq]; linarith [Real.log_two_lt_d9]
  have := unshiftedThreshX_nonneg
  nlinarith

private lemma unshiftedThresh_localPlus :
    localPlusDist ({0, 2} : Finset (Fin 3)) unshiftedThreshNode unshiftedThreshX = 1 / 10 := by
  have h0 : unshiftedThreshNode 0 = unshiftedThreshX + 1 / 10 := rfl
  have h2 : unshiftedThreshNode 2 = 2 := rfl
  have hlt := unshiftedThreshX_lt
  have hle :
      localPlusDist ({0, 2} : Finset (Fin 3)) unshiftedThreshNode unshiftedThreshX ≤ 1 / 10 := by
    calc localPlusDist ({0, 2} : Finset (Fin 3)) unshiftedThreshNode unshiftedThreshX
        ≤ ‖unshiftedThreshX - unshiftedThreshNode 0‖ :=
          localPlusDist_le_norm_sub (Finset.mem_insert_self 0 {2})
      _ = 1 / 10 := by rw [h0]; norm_num
  have hge :
      1 / 10 ≤ localPlusDist ({0, 2} : Finset (Fin 3)) unshiftedThreshNode unshiftedThreshX := by
    obtain ⟨j, hj, hdj⟩ := exists_eq_localPlusDist ⟨0, Finset.mem_insert_self 0 {2}⟩
      unshiftedThreshNode unshiftedThreshX
    rw [← hdj]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [h0]; norm_num
    · rw [h2, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  exact le_antisymm hle hge

private lemma unshiftedThresh_nearPlus :
    nearWrongNodes ({0, 2} : Finset (Fin 3)) unshiftedThreshNode {0} 10 = {0, 2} := by
  ext i
  simp only [mem_nearWrongNodes, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨And.left, ?_⟩
  have hgt := unshiftedThreshX_gt
  have hlt := unshiftedThreshX_lt
  rintro (rfl | rfl)
  · refine ⟨Or.inl rfl, ?_⟩
    rw [interfaceDist_singleton_zero, show unshiftedThreshNode 0 = unshiftedThreshX + 1 / 10 by rfl,
      abs_of_pos (by linarith)]
    linarith
  · refine ⟨Or.inr rfl, ?_⟩
    rw [interfaceDist_singleton_zero, show unshiftedThreshNode 2 = 2 by rfl]
    norm_num

private lemma unshiftedThresh_nearMinus :
    nearWrongNodes ({1} : Finset (Fin 3)) unshiftedThreshNode {0} 10 = {1} := by
  ext i
  simp only [mem_nearWrongNodes, Finset.mem_singleton]
  refine ⟨And.left, ?_⟩
  rintro rfl
  refine ⟨rfl, ?_⟩
  rw [interfaceDist_singleton_zero, show unshiftedThreshNode 1 = -(1 / 10 : ℝ) by rfl]
  norm_num

private lemma unshiftedThresh_farMinus :
    farWrongNodes ({1} : Finset (Fin 3)) unshiftedThreshNode {0} 10 = ∅ := by
  ext i
  simp only [mem_farWrongNodes, Finset.notMem_empty, iff_false, not_and, not_lt,
    Finset.mem_singleton]
  rintro rfl
  rw [interfaceDist_singleton_zero, show unshiftedThreshNode 1 = -(1 / 10 : ℝ) by rfl]
  norm_num

private lemma unshiftedThresh_fPlus_exists :
    ∃ fPlus : ℝ → ℝ, ContDiff ℝ ⊤ fPlus ∧ fPlus unshiftedThreshX = 0 ∧
      ∀ i ∈ ({0, 2} : Finset (Fin 3)),
        fPlus (unshiftedThreshNode i) = (![1 / 2, 1, 0] : Fin 3 → ℝ) i := by
  let a : ℝ := 5 / (unshiftedThreshX + 1 / 10 - 2)
  refine ⟨fun z ↦ a * (z - unshiftedThreshX) * (z - 2), ?_, by simp, fun i hi ↦ ?_⟩
  · exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have hlt := unshiftedThreshX_lt
      have hne : unshiftedThreshX + 1 / 10 - 2 ≠ 0 := by linarith
      change a * (unshiftedThreshNode 0 - unshiftedThreshX) * (unshiftedThreshNode 0 - 2) = 1 / 2
      rw [show unshiftedThreshNode 0 = unshiftedThreshX + 1 / 10 by rfl]
      dsimp only [a]
      rw [show unshiftedThreshX + 1 / 10 - unshiftedThreshX = 1 / 10 by ring, mul_assoc,
        mul_comm (1 / 10 : ℝ), ← mul_assoc, div_mul_cancel₀ _ hne]
      norm_num
    · rw [show unshiftedThreshNode 2 = 2 by rfl]; simp

private lemma unshiftedThresh_salto_eq :
    (1 : ℝ) = sSup {r : ℝ |
      ∃ i ∈ nearWrongNodes ({0, 2} : Finset (Fin 3)) unshiftedThreshNode {0} 10,
      ∃ j ∈ nearWrongNodes ({1} : Finset (Fin 3)) unshiftedThreshNode {0} 10,
        r = |(![1 / 2, 1, 0] : Fin 3 → ℝ) i - (![1 / 2, 1, 0] : Fin 3 → ℝ) j|} := by
  let y : Fin 3 → ℝ := ![1 / 2, 1, 0]
  rw [unshiftedThresh_nearPlus, unshiftedThresh_nearMinus]
  have h1_mem : (1 : ℝ) ∈ {r : ℝ | ∃ i ∈ ({0, 2} : Finset (Fin 3)),
      ∃ j ∈ ({1} : Finset (Fin 3)), r = |y i - y j|} :=
    ⟨2, by simp, 1, by simp, by norm_num [y]⟩
  have hbdd : BddAbove {r : ℝ | ∃ i ∈ ({0, 2} : Finset (Fin 3)),
      ∃ j ∈ ({1} : Finset (Fin 3)), r = |y i - y j|} := by
    refine ⟨1, ?_⟩
    rintro r ⟨i, hi, j, hj, rfl⟩
    rcases Finset.mem_singleton.mp hj with rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [y]
  refine le_antisymm (le_csSup hbdd h1_mem) ?_
  exact csSup_le ⟨1, h1_mem⟩ fun r ⟨i, hi, j, hj, hr⟩ ↦ by
    rcases Finset.mem_singleton.mp hj with rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [hr, y]

/-- Counterexample showing that omitting `δ_smooth` inside `smearingThreshold` makes the
unshifted threshold insufficient: on a 3-node Gaussian configuration with `I⁻_far = ∅`, smooth
`fPlus`, and `M_jump` equal to the near-pair jump supremum, all local hypotheses hold while
`|s(x) - fPlusVal| > δ`. -/
theorem not_error_le_of_unshifted_smearingThreshold :
    ∃ (Iplus Iminus : Finset (Fin 3)) (node : Fin 3 → ℝ) (y : Fin 3 → ℝ)
      (x fPlusVal R C₁ C₂ p ε c M_jump δ δ_smooth : ℝ),
      Disjoint Iplus Iminus ∧
      (∃ fPlus : ℝ → ℝ, ContDiff ℝ ⊤ fPlus ∧ fPlus x = fPlusVal ∧
        ∀ i ∈ Iplus, fPlus (node i) = y i) ∧
      (∀ i ∈ Iplus, 0 < node i) ∧ (∀ i ∈ Iminus, node i < 0) ∧ 0 < x ∧
      ExpDecayBound gaussianRBF C₁ C₂ p ∧
      0 < c ∧ 0 < ε ∧ 0 ≤ R ∧ 0 ≤ M_jump ∧
      M_jump = sSup {r : ℝ | ∃ i ∈ nearWrongNodes Iplus node {0} R,
          ∃ j ∈ nearWrongNodes Iminus node {0} R, r = |y i - y j|} ∧
      (∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump) ∧
      farErrorFloor M_jump
          (farFloorWeight (farWrongNodes Iminus node {0} R) C₁ C₂ p ε c R)
          (gaussianRBF (ε * localPlusDist Iplus node x)) + δ_smooth < δ ∧
      |∑ i ∈ Iplus, gaussianRBF (ε * ‖x - node i‖) * (y i - fPlusVal)| /
          (sideWeightSum Iplus node gaussianRBF (fun _ ↦ ε) x +
            sideWeightSum Iminus node gaussianRBF (fun _ ↦ ε) x) ≤ δ_smooth ∧
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node {0} R) C₁) M_jump δ
          (gaussianRBF (ε * localPlusDist Iplus node x))
          (farFloorWeight (farWrongNodes Iminus node {0} R) C₁ C₂ p ε c R) C₂ p ε ≤
        interfaceDist {0} x ∧
      δ < |classicalShepardInterp (Iplus ∪ Iminus) node y gaussianRBF ε x - fPlusVal| := by
  let Iplus : Finset (Fin 3) := {0, 2}
  let Iminus : Finset (Fin 3) := {1}
  let y : Fin 3 → ℝ := ![1 / 2, 1, 0]
  have hdisj : Disjoint Iplus Iminus := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hgt := unshiftedThreshX_gt
  have hlt := unshiftedThreshX_lt
  let w0 : ℝ := gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode 0‖)
  let w1 : ℝ := gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode 1‖)
  let w2 : ℝ := gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode 2‖)
  have hw0_pos : 0 < w0 := gaussianRBF_pos _
  have hw1_pos : 0 < w1 := gaussianRBF_pos _
  have hw2_pos : 0 < w2 := gaussianRBF_pos _
  have hw2_lt_hw1 : w2 < w1 := by
    have h1 : ‖unshiftedThreshX - unshiftedThreshNode 1‖ = unshiftedThreshX + 1 / 10 := by
      rw [show unshiftedThreshNode 1 = -(1 / 10 : ℝ) by rfl, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      ring
    have h2 : ‖unshiftedThreshX - unshiftedThreshNode 2‖ = 2 - unshiftedThreshX := by
      rw [show unshiftedThreshNode 2 = 2 by rfl, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    change gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode 2‖) <
      gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode 1‖)
    rw [h1, h2, one_mul, one_mul, gaussianRBF_def, gaussianRBF_def, Real.exp_lt_exp,
      neg_lt_neg_iff]
    nlinarith
  let Wp := sideWeightSum Iplus unshiftedThreshNode gaussianRBF (fun _ ↦ 1) unshiftedThreshX
  let Wm := sideWeightSum Iminus unshiftedThreshNode gaussianRBF (fun _ ↦ 1) unshiftedThreshX
  have hWp_eq : Wp = w0 + w2 := by
    simp only [Wp, sideWeightSum_def, Iplus, Finset.sum_pair h02, w0, w2]
  have hWm_eq : Wm = w1 := by
    simp only [Wm, sideWeightSum_def, Iminus, Finset.sum_singleton, w1]
  have htot_pos : 0 < Wp + Wm := by linarith [hWp_eq, hWm_eq, hw0_pos, hw1_pos, hw2_pos]
  let δ_smooth : ℝ := (w0 * (1 / 2)) / (Wp + Wm)
  refine ⟨Iplus, Iminus, unshiftedThreshNode, y, unshiftedThreshX, 0, 10, 1, 1, 2, 1, 1, 1,
    1 / 2, δ_smooth, hdisj, unshiftedThresh_fPlus_exists, ?_, ?_, hgt.trans' (by norm_num),
    expDecayBound_gaussianRBF_p2, one_pos, one_pos, by norm_num, zero_le_one,
    unshiftedThresh_salto_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Iplus, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · change 0 < unshiftedThreshX + 1 / 10; linarith
    · change 0 < (2 : ℝ); norm_num
  · intro i hi
    rcases Finset.mem_singleton.mp hi with rfl
    change -(1 / 10 : ℝ) < 0; norm_num
  · intro i hi
    rcases Finset.mem_singleton.mp hi with rfl
    norm_num [y]
  · rw [farErrorFloor_def, unshiftedThresh_farMinus, farFloorWeight_def]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    dsimp only [δ_smooth]
    rw [div_lt_iff₀ htot_pos]
    linarith [hWp_eq, hWm_eq, hw0_pos, hw1_pos, hw2_pos]
  · have hsum_plus :
        (∑ i ∈ Iplus, gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode i‖) *
          (y i - 0)) = w0 * (1 / 2) := by
      simp [Iplus, Finset.sum_pair h02, y, w0]
    rw [hsum_plus, abs_of_pos (mul_pos hw0_pos (by norm_num : (0 : ℝ) < 1 / 2))]
  · rw [unshiftedThresh_nearMinus, unshiftedThresh_farMinus, nearBoundCoeff_def,
      farFloorWeight_def, unshiftedThresh_localPlus, interfaceDist_singleton_zero,
      abs_of_nonneg unshiftedThreshX_nonneg]
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero,
      one_mul, mul_one, zero_mul]
    exact le_rfl
  · rw [classicalShepardInterp_eq_adaptiveShepardInterp, adaptiveShepardInterp_def,
      shepardInterp_def, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hnum :
        (∑ i ∈ Iplus, gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode i‖) * y i) +
            ∑ i ∈ Iminus, gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode i‖) * y i =
          w0 * (1 / 2) + w1 := by
      simp [Iplus, Iminus, Finset.sum_pair h02, w0, w1, y]
    have hden :
        (∑ i ∈ Iplus, gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode i‖)) +
            ∑ i ∈ Iminus, gaussianRBF (1 * ‖unshiftedThreshX - unshiftedThreshNode i‖) =
          Wp + Wm := by
      simp [Wp, Wm, sideWeightSum_def]
    rw [hnum, hden, sub_zero, abs_of_pos (div_pos (by positivity) htot_pos), lt_div_iff₀ htot_pos]
    linarith [hWp_eq, hWm_eq]

/-- Counterexample showing that the unclamped logarithm inside `smearingThresholdRaw` can be
strictly negative under the exponential decay and floor hypotheses `farErrorFloor + δ_smooth < δ`:
when `A * M_jump < (δ - δ_smooth) * φ_den - M_jump * B_far`, `(1 / C₂) * log (...) < 0`, so
`max 0` clamping is required for a nonnegative distance threshold in `ℝ`. -/
theorem not_smearingThresholdRaw_radicand_nonneg :
    ∃ (Iplus Iminus : Finset (Fin 2)) (node : Fin 2 → ℝ) (y : Fin 2 → ℝ)
      (x fPlusVal R C₁ C₂ p ε c M_jump δ δ_smooth : ℝ),
      Disjoint Iplus Iminus ∧
      ExpDecayBound gaussianRBF C₁ C₂ p ∧
      0 < c ∧ 0 < ε ∧ 0 ≤ R ∧ 0 ≤ M_jump ∧
      (∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump) ∧
      farErrorFloor M_jump
          (farFloorWeight (farWrongNodes Iminus node {0} R) C₁ C₂ p ε c R)
          (gaussianRBF (ε * localPlusDist Iplus node x)) + δ_smooth < δ ∧
      (1 / C₂) * Real.log (nearBoundCoeff (nearWrongNodes Iminus node {0} R) C₁ * M_jump /
          ((δ - δ_smooth) * gaussianRBF (ε * localPlusDist Iplus node x) -
            M_jump * farFloorWeight (farWrongNodes Iminus node {0} R) C₁ C₂ p ε c R)) < 0 := by
  let Iplus : Finset (Fin 2) := {0}
  let Iminus : Finset (Fin 2) := {1}
  let node : Fin 2 → ℝ := ![1, -(1 / 2 : ℝ)]
  let y : Fin 2 → ℝ := ![0, 1]
  let x : ℝ := 1
  let R : ℝ := 1
  let ε : ℝ := 1
  let c : ℝ := 1
  let M_jump : ℝ := 1
  let δ : ℝ := 3 / 2
  let δ_smooth : ℝ := 0
  have hlocalPlus : localPlusDist Iplus node x = 0 := by
    apply le_antisymm _ (localPlusDist_nonneg _ _ _)
    simpa [node, x] using localPlusDist_le_norm_sub (j := (0 : Fin 2)) (by simp [Iplus])
      (node := node) (x := x)
  have hnear : nearWrongNodes Iminus node {0} R = Iminus := by
    ext i
    simp only [mem_nearWrongNodes, Iminus, Finset.mem_singleton]
    exact ⟨And.left, by
      rintro rfl; refine ⟨rfl, ?_⟩; rw [interfaceDist_singleton_zero]; norm_num [node, R]⟩
  have hfar : farWrongNodes Iminus node {0} R = ∅ := by
    ext i
    simp only [mem_farWrongNodes, Finset.notMem_empty, iff_false, not_and, not_lt, Iminus,
      Finset.mem_singleton]
    rintro rfl; rw [interfaceDist_singleton_zero]; norm_num [node, R]
  refine ⟨Iplus, Iminus, node, y, x, 0, R, 1, 1, 2, ε, c, M_jump, δ, δ_smooth, by decide,
    expDecayBound_gaussianRBF_p2, one_pos, one_pos, by norm_num, zero_le_one, ?_, ?_, ?_⟩
  · intro i hi; rcases Finset.mem_singleton.mp hi with rfl; norm_num [y, M_jump]
  · rw [farErrorFloor_def, hfar, farFloorWeight_def, hlocalPlus]
    simp [δ, δ_smooth]
  · rw [hnear, hfar, nearBoundCoeff_def, farFloorWeight_def, hlocalPlus]
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, mul_one,
      zero_mul, mul_zero, sub_zero, gaussianRBF_zero, one_div, Iminus, M_jump, δ, δ_smooth]
    have hlog : Real.log ((1 : ℝ) / (3 / 2 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
    simpa using hlog

private noncomputable def beltCounterIVal : Fin 2 → ℝ := ![Real.log (20 / 19), Real.log 20]

private lemma beltCounter_eps0 :
    adaptiveShape 1 (1 / 20) 1 1 (beltCounterIVal 0) = 1 := by
  rw [adaptiveShape_def, decayWeight_def]
  simp only [beltCounterIVal, Matrix.cons_val_zero, one_mul, Real.rpow_one, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 20 / 19)]
  norm_num

private lemma beltCounter_eps1 :
    adaptiveShape 1 (1 / 20) 1 1 (beltCounterIVal 1) = 10 := by
  rw [adaptiveShape_def, decayWeight_def]
  simp only [beltCounterIVal, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, Real.rpow_one,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 20)]
  norm_num

private lemma beltCounter_const_mem {x : ℝ} (hx : 0 < x) :
    (x ∈ smearingBelt (Set.Ioi 0)
      (classicalShepardInterp ({0, 1} : Finset (Fin 2)) ![1, -(1 / 100 : ℝ)] ![0, 1] gaussianRBF
        1) (fun _ ↦ 0) (1 / 2) ↔ x < 99 / 200) := by
  have heval :
      classicalShepardInterp ({0, 1} : Finset (Fin 2)) ![1, -(1 / 100 : ℝ)] ![0, 1]
          gaussianRBF 1 x =
        gaussianRBF |x + 1 / 100| / (gaussianRBF |x - 1| + gaussianRBF |x + 1 / 100|) := by
    have hdisj : Disjoint ({0} : Finset (Fin 2)) {1} := by decide
    rw [show ({0, 1} : Finset (Fin 2)) = {0} ∪ {1} from rfl, classicalShepardInterp_def,
      shepardInterp_def, Finset.sum_union hdisj, Finset.sum_union hdisj]
    simp [sub_neg_eq_add]
  rw [mem_smearingBelt, Set.mem_Ioi, sub_zero, heval,
    abs_of_pos (div_pos (gaussianRBF_pos _) (add_pos (gaussianRBF_pos _) (gaussianRBF_pos _)))]
  have hsum_pos : 0 < gaussianRBF |x - 1| + gaussianRBF |x + 1 / 100| :=
    add_pos (gaussianRBF_pos _) (gaussianRBF_pos _)
  rw [and_iff_right hx, lt_div_iff₀ hsum_pos]
  have heq : (1 / 2 : ℝ) * (gaussianRBF |x - 1| + gaussianRBF |x + 1 / 100|) <
      gaussianRBF |x + 1 / 100| ↔ gaussianRBF |x - 1| < gaussianRBF |x + 1 / 100| :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, gaussianRBF_def, gaussianRBF_def, Real.exp_lt_exp, neg_lt_neg_iff, sq_abs, sq_abs]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma beltCounter_adap_eval (x : ℝ) :
    adaptiveShepardInterp ({0, 1} : Finset (Fin 2)) ![1, -(1 / 100 : ℝ)] ![0, 1] gaussianRBF
        (fun i ↦ adaptiveShape 1 (1 / 20) 1 1 (beltCounterIVal i)) x =
      gaussianRBF (10 * |x + 1 / 100|) /
        (gaussianRBF |x - 1| + gaussianRBF (10 * |x + 1 / 100|)) := by
  have hdisj : Disjoint ({0} : Finset (Fin 2)) {1} := by decide
  rw [show ({0, 1} : Finset (Fin 2)) = {0} ∪ {1} from rfl, adaptiveShepardInterp_def,
    shepardInterp_def, Finset.sum_union hdisj, Finset.sum_union hdisj]
  simp only [Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs]
  rw [beltCounter_eps0, beltCounter_eps1]
  simp [sub_neg_eq_add]

private lemma beltCounter_adap_mem :
    (2 / 25 : ℝ) ∈ smearingBelt (Set.Ioi 0)
      (adaptiveShepardInterp ({0, 1} : Finset (Fin 2)) ![1, -(1 / 100 : ℝ)] ![0, 1] gaussianRBF
        (fun i ↦ adaptiveShape 1 (1 / 20) 1 1 (beltCounterIVal i))) (fun _ ↦ 0) (1 / 2) := by
  rw [mem_smearingBelt, Set.mem_Ioi, sub_zero, beltCounter_adap_eval,
    abs_of_pos (div_pos (gaussianRBF_pos _) (add_pos (gaussianRBF_pos _) (gaussianRBF_pos _)))]
  refine ⟨by norm_num, ?_⟩
  rw [lt_div_iff₀ (add_pos (gaussianRBF_pos _) (gaussianRBF_pos _))]
  have hcmp : gaussianRBF |(2 / 25 : ℝ) - 1| < gaussianRBF (10 * |(2 / 25 : ℝ) + 1 / 100|) := by
    rw [gaussianRBF_def, gaussianRBF_def, Real.exp_lt_exp, neg_lt_neg_iff]
    norm_num
  linarith

private lemma beltCounter_adap_ge :
    (2 / 25 : ℝ) ≤ sSup (interfaceDist {0} ''
      smearingBelt (Set.Ioi 0)
        (adaptiveShepardInterp ({0, 1} : Finset (Fin 2)) ![1, -(1 / 100 : ℝ)] ![0, 1] gaussianRBF
          (fun i ↦ adaptiveShape 1 (1 / 20) 1 1 (beltCounterIVal i))) (fun _ ↦ 0) (1 / 2)) := by
  have hbdd : BddAbove (interfaceDist {0} ''
      smearingBelt (Set.Ioi 0)
        (adaptiveShepardInterp ({0, 1} : Finset (Fin 2)) ![1, -(1 / 100 : ℝ)] ![0, 1] gaussianRBF
          (fun i ↦ adaptiveShape 1 (1 / 20) 1 1 (beltCounterIVal i))) (fun _ ↦ 0) (1 / 2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [interfaceDist_singleton_zero, abs_of_pos hx.1]
    by_contra hgt
    have hx1 : 1 ≤ x := by linarith
    rw [mem_smearingBelt, sub_zero, beltCounter_adap_eval,
      abs_of_pos (div_pos (gaussianRBF_pos _) (add_pos (gaussianRBF_pos _) (gaussianRBF_pos _)))]
      at hx
    have hsum_pos : 0 < gaussianRBF |x - 1| + gaussianRBF (10 * |x + 1 / 100|) :=
      add_pos (gaussianRBF_pos _) (gaussianRBF_pos _)
    have hlt := (lt_div_iff₀ hsum_pos).mp hx.2
    have hcmp : gaussianRBF |x - 1| < gaussianRBF (10 * |x + 1 / 100|) := by linarith
    rw [gaussianRBF_def, gaussianRBF_def, Real.exp_lt_exp, neg_lt_neg_iff, sq_lt_sq,
      abs_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity),
      abs_of_nonneg (sub_nonneg.mpr hx1), abs_of_pos (by linarith)] at hcmp
    linarith
  exact le_csSup hbdd ⟨2 / 25, beltCounter_adap_mem,
    by rw [interfaceDist_singleton_zero, abs_of_pos (by norm_num)]⟩

/-- Counterexample showing that the global belt-width ratio `width(B_δ^adap) / width(B_δ^const)`
need not satisfy the pointwise threshold-ratio upper bound, using genuine adaptive shape
parameters `adaptiveShape ε c C t (I_val i)` satisfying exponential decay, adaptive amplification,
and `farErrorFloor + δ_smooth < δ` on `Set.Ioi 0`: the pointwise bound evaluates uniformly to
`1 / κ = 1 / 10`, whereas `width(B_δ^const) = 99 / 200` and `width(B_δ^adap) ≥ 2 / 25`, giving
ratio `> 16 / 99 > 1 / 10`. -/
theorem not_smearingBelt_width_ratio_le :
    ∃ (Iplus Iminus : Finset (Fin 2)) (node : Fin 2 → ℝ) (y : Fin 2 → ℝ)
      (I_val : Fin 2 → ℝ) (ε κ c C t δ R : ℝ),
      Disjoint Iplus Iminus ∧
      ExpDecayBound gaussianRBF 1 1 2 ∧
      0 < c ∧ 1 < κ ∧ c < κ⁻¹ ∧ 0 < ε ∧ 0 < C ∧ 1 ≤ t ∧ 0 < R ∧
      (∀ i ∈ nearWrongNodes Iminus node {0} R,
        κ * ε ≤ adaptiveShape ε c C t (I_val i)) ∧
      (∀ i ∈ Iplus, adaptiveShape ε c C t (I_val i) = ε) ∧
      farWrongNodes Iminus node {0} R = ∅ ∧
      (∀ x ∈ Set.Ioi (0 : ℝ),
        farErrorFloor 1 (farFloorWeight (farWrongNodes Iminus node {0} R) 1 1 2 ε c R)
            (gaussianRBF (adaptiveShape ε c C t (I_val 0) * localPlusDist Iplus node x)) +
          |∑ i ∈ Iplus, gaussianRBF (adaptiveShape ε c C t (I_val i) * ‖x - node i‖) * (y i - 0)| /
              (sideWeightSum Iplus node gaussianRBF (fun i ↦ adaptiveShape ε c C t (I_val i)) x +
                sideWeightSum Iminus node gaussianRBF
                  (fun i ↦ adaptiveShape ε c C t (I_val i)) x) < δ) ∧
      (smearingBelt (Set.Ioi 0)
        (adaptiveShepardInterp (Iplus ∪ Iminus) node y gaussianRBF
          (fun i ↦ adaptiveShape ε c C t (I_val i))) (fun _ ↦ 0) δ).Nonempty ∧
      (smearingBelt (Set.Ioi 0)
        (classicalShepardInterp (Iplus ∪ Iminus) node y gaussianRBF ε)
        (fun _ ↦ 0) δ).Nonempty ∧
      (∀ x : ℝ,
        (1 / κ) *
            (Real.log ((1 : ℝ) / (δ * gaussianRBF
                (adaptiveShape ε c C t (I_val 0) * localPlusDist Iplus node x))) /
              Real.log ((1 : ℝ) / (δ * gaussianRBF (ε * localPlusDist Iplus node x)))) ^
              (1 / (2 : ℝ)) <
          sSup (interfaceDist {0} ''
              smearingBelt (Set.Ioi 0)
                (adaptiveShepardInterp (Iplus ∪ Iminus) node y gaussianRBF
                  (fun i ↦ adaptiveShape ε c C t (I_val i)))
                (fun _ ↦ 0) δ) /
            sSup (interfaceDist {0} ''
              smearingBelt (Set.Ioi 0)
                (classicalShepardInterp (Iplus ∪ Iminus) node y gaussianRBF ε)
                (fun _ ↦ 0) δ)) := by
  let Iplus : Finset (Fin 2) := {0}
  let Iminus : Finset (Fin 2) := {1}
  let node : Fin 2 → ℝ := ![1, -(1 / 100 : ℝ)]
  let y : Fin 2 → ℝ := ![0, 1]
  have hdisj : Disjoint Iplus Iminus := by decide
  have hnear : nearWrongNodes Iminus node {0} 1 = Iminus := by
    ext i; simp only [mem_nearWrongNodes, Iminus, Finset.mem_singleton]
    exact ⟨And.left, by
      rintro rfl; refine ⟨rfl, ?_⟩; rw [interfaceDist_singleton_zero]; norm_num [node]⟩
  have hfar : farWrongNodes Iminus node {0} 1 = ∅ := by
    ext i; simp only [mem_farWrongNodes, Finset.notMem_empty, iff_false, not_and, not_lt, Iminus,
      Finset.mem_singleton]
    rintro rfl; rw [interfaceDist_singleton_zero]; norm_num [node]
  have hratio_const (x : ℝ) :
      (1 / 10 : ℝ) *
          (Real.log ((1 : ℝ) / ((1 / 2 : ℝ) * gaussianRBF
              (adaptiveShape 1 (1 / 20) 1 1 (beltCounterIVal 0) * localPlusDist Iplus node x))) /
            Real.log ((1 : ℝ) / ((1 / 2 : ℝ) * gaussianRBF (1 * localPlusDist Iplus node x)))) ^
            (1 / (2 : ℝ)) = 1 / 10 := by
    have hden_pos : 0 < (1 / 2 : ℝ) * gaussianRBF (1 * localPlusDist Iplus node x) :=
      mul_pos (by norm_num) (gaussianRBF_pos _)
    have hden_lt : (1 / 2 : ℝ) * gaussianRBF (1 * localPlusDist Iplus node x) < 1 := by
      have hle1 : gaussianRBF (1 * localPlusDist Iplus node x) ≤ 1 := by
        simpa using antitoneOn_gaussianRBF le_rfl
          (mul_nonneg zero_le_one (localPlusDist_nonneg _ _ _))
          (mul_nonneg zero_le_one (localPlusDist_nonneg _ _ _))
      linarith
    have hlog_pos :
        0 < Real.log ((1 : ℝ) / ((1 / 2 : ℝ) * gaussianRBF (1 * localPlusDist Iplus node x))) :=
      Real.log_pos ((one_lt_div hden_pos).mpr hden_lt)
    rw [beltCounter_eps0, div_self hlog_pos.ne', Real.one_rpow]
    norm_num
  have hconst_img :
      interfaceDist {0} ''
          smearingBelt (Set.Ioi 0)
            (classicalShepardInterp (Iplus ∪ Iminus) node y gaussianRBF 1) (fun _ ↦ 0) (1 / 2) =
        Set.Ioo (0 : ℝ) (99 / 200) := by
    ext z
    simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨x, hx, hx_eq⟩ ↦ by
        rw [interfaceDist_singleton_zero, abs_of_pos hx.1] at hx_eq
        exact hx_eq ▸ ⟨hx.1, (beltCounter_const_mem hx.1).mp hx⟩,
      fun ⟨hz0, hz1⟩ ↦ ⟨z, (beltCounter_const_mem hz0).mpr hz1,
        by rw [interfaceDist_singleton_zero, abs_of_pos hz0]⟩⟩
  refine ⟨Iplus, Iminus, node, y, beltCounterIVal, 1, 10, 1 / 20, 1, 1, 1 / 2, 1,
    hdisj, expDecayBound_gaussianRBF_p2, by norm_num, by norm_num, by norm_num, one_pos, one_pos,
    le_rfl, one_pos, ?_, ?_, hfar, ?_, ⟨2 / 25, beltCounter_adap_mem⟩,
    ⟨1 / 100, (beltCounter_const_mem (by norm_num)).mpr (by norm_num)⟩, fun x ↦ ?_⟩
  · rw [hnear]; intro i hi; rcases Finset.mem_singleton.mp hi with rfl
    rw [beltCounter_eps1]; norm_num
  · intro i hi; rcases Finset.mem_singleton.mp hi with rfl; exact beltCounter_eps0
  · intro x _; rw [farErrorFloor_def, hfar, farFloorWeight_def]; simp [Iplus, y]
  · rw [hratio_const x, hconst_img, csSup_Ioo (by norm_num : (0 : ℝ) < 99 / 200)]
    have hadap_div : (2 / 25 : ℝ) / (99 / 200) ≤
        sSup (interfaceDist {0} ''
          smearingBelt (Set.Ioi 0)
            (adaptiveShepardInterp (Iplus ∪ Iminus) node y gaussianRBF
              (fun i ↦ adaptiveShape 1 (1 / 20) 1 1 (beltCounterIVal i)))
            (fun _ ↦ 0) (1 / 2)) / (99 / 200) :=
      div_le_div_of_nonneg_right beltCounter_adap_ge (by norm_num)
    linarith

end AdaptiveShepard

end Papers.arxiv_2606_20332

end
