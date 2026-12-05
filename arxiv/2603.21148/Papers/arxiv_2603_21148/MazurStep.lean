module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.Defs
public import Papers.arxiv_2603_21148.MazurMap
public import Papers.arxiv_2603_21148.SparseCover
public import Papers.arxiv_2603_21148.DataStructure

/-!
# Single-Step Mazur-Cover Layer, Claim 1 Erratum, and Inner Recurrence

This module formalizes Claim `claim:ANN_Mazur_Map` (`ANN.tex:119-146`), its literal counterexample
and sharp radius repair, the single-layer builder `buildMazurLayer`, and the inner-recursion
approximation sequence `innerApproxSeq` (`ANN.tex:148-166`) from `arXiv:2603.21148v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_21148.rawMazurMap_eq_scaledMazurMap`,
  `Papers.arxiv_2603_21148.rawMazurInv_eq_scaledMazurInv`: bridges between raw and scaled Mazur
  maps.
* `Papers.arxiv_2603_21148.claim_ANN_Mazur_Map_counterexample`,
  `Papers.arxiv_2603_21148.claim_ANN_Mazur_Map_counterexample_nonvacuous`: 1-dimensional 2-point
  counterexample to the unshifted scaling radius $C_0 = 2 \beta c_{\mathrm{base}} r$.
* `Papers.arxiv_2603_21148.mazurStepApprox`,
  `Papers.arxiv_2603_21148.claim_ANN_Mazur_Map_repaired`,
  `Papers.arxiv_2603_21148.claim_ANN_Mazur_Map_repaired_two_thirds`: sharp repaired single-step
  Mazur-cover ANN improvement theorem with radius $C_0 = (2 \beta c_{\mathrm{base}} + 1) r$.
* `Papers.arxiv_2603_21148.buildMazurLayer`, `Papers.arxiv_2603_21148.evalMazurLayer`,
  `Papers.arxiv_2603_21148.isMeasurableRandomizedANNWithProb_stepMazurLayer`: concrete layer
  builder, evaluator, and probabilistic step theorem.
* `Papers.arxiv_2603_21148.innerSteps`, `Papers.arxiv_2603_21148.innerReps`,
  `Papers.arxiv_2603_21148.innerApproxSeq`,
  `Papers.arxiv_2603_21148.innerApproxSeq_innerSteps_le`: inner-recursion step count, repetition
  count, and convergence bounds.

## Source correspondence

* Claim `claim:ANN_Mazur_Map` (`ANN.tex:101, 119-146`): `claim_ANN_Mazur_Map_counterexample`,
  `mazurStepApprox`, `claim_ANN_Mazur_Map_repaired`, `claim_ANN_Mazur_Map_repaired_two_thirds`
* Inner approximation recurrence (`ANN.tex:148-166`): `innerSteps`, `innerReps`, `innerApproxSeq`,
  `innerApproxSeq_le`, `innerApproxSeq_innerSteps_le`

## Formalization Notes

In `ANN.tex:101, 119-146` (`arXiv:2603.21148v1`), the Mazur map $M^y$ is scaled for the ball of
radius $C_0 = 2 \beta c_{\mathrm{base}} r$, which contains every cluster point $x \in S - y$ but
need not contain the shifted query $q - y$, whose norm can reach $(2 \beta c_{\mathrm{base}} + 1)r$.
`claim_ANN_Mazur_Map_counterexample` exhibits a 1-dimensional 2-point dataset where the scaled Mazur
map expands the distance from $q$ to its nearest neighbor strictly beyond $r$, causing a valid
$(1, r)$-ANN on $M^y(S - y)$ to return a point at distance strictly exceeding $c_{\mathrm{new}} r$.
Enlarging the scaling radius to $C_0 = (2 \beta c_{\mathrm{base}} + 1) r$ repairs the claim with
approximation factor `mazurStepApprox p t β cBase cT`.
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators
open Metric Finset MeasureTheory

/-! ### 1. Bridge Between Raw and Scaled Mazur Maps -/

/-- `rawMazurMap` coincides with `scaledMazurMap` under `WithLp.toLp`/`WithLp.ofLp`. -/
theorem rawMazurMap_eq_scaledMazurMap (p t C₀ : ℝ) {d : ℕ} (x : LpSpace p d) :
    WithLp.toLp (ENNReal.ofReal t) (rawMazurMap p t C₀ (WithLp.ofLp x)) =
      scaledMazurMap p t C₀ x := by
  ext i; simp [rawMazurMap_apply, scaledMazurMap_apply, mazurCoord_def, mazurScale_def]

/-- `rawMazurInv` coincides with `scaledMazurInv` under `WithLp.toLp`/`WithLp.ofLp`. -/
theorem rawMazurInv_eq_scaledMazurInv (p t C₀ : ℝ) {d : ℕ} (u : LpSpace t d) :
    WithLp.toLp (ENNReal.ofReal p) (rawMazurInv p t C₀ (WithLp.ofLp u)) =
      scaledMazurInv p t C₀ u := by
  ext i; simp [rawMazurInv_apply, scaledMazurInv_apply, mazurCoord_def, mazurScale_def]

/-- Shifted version of `rawMazurMap_eq_scaledMazurMap`. -/
theorem rawMazurMap_sub_eq_shiftedScaledMazurMap (p t C₀ : ℝ) {d : ℕ} (y x : LpSpace p d) :
    WithLp.toLp (ENNReal.ofReal t)
        (rawMazurMap p t C₀ fun i ↦ WithLp.ofLp x i - WithLp.ofLp y i) =
      shiftedScaledMazurMap p t C₀ y x := by
  ext i; simp [rawMazurMap_apply, shiftedScaledMazurMap_apply, mazurCoord_def, mazurScale_def]

/-- Shifted version of `rawMazurInv_eq_scaledMazurInv`. -/
theorem rawMazurInv_add_eq_shiftedScaledMazurInv (p t C₀ : ℝ) {d : ℕ}
    (y : LpSpace p d) (u : LpSpace t d) :
    WithLp.toLp (ENNReal.ofReal p)
        (fun i ↦ rawMazurInv p t C₀ (WithLp.ofLp u) i + WithLp.ofLp y i) =
      shiftedScaledMazurInv p t C₀ y u := by
  ext i; simp [rawMazurInv_apply, shiftedScaledMazurInv_apply, mazurCoord_def, mazurScale_def]

/-! ### 2. Counterexample to Unshifted Scaling Radius in Claim `claim:ANN_Mazur_Map` -/

private theorem lpSpace_dist_fin1 {s : ℝ} (hs : 0 < s) [Fact (1 ≤ ENNReal.ofReal s)]
    (u v : LpSpace s 1) : dist u v = |u 0 - v 0| := by
  have hpow := lpSpace_dist_rpow hs u v
  rw [Fin.sum_univ_one] at hpow
  have h1 := congrArg (· ^ (1 / s)) hpow
  rw [← Real.rpow_mul dist_nonneg, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hs.ne', Real.rpow_one, Real.rpow_one] at h1
  exact h1

private theorem isDeterministicANN_pair {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {a b : M} {r : ℝ} (hr : 0 < r) :
    IsDeterministicANN ({a, b} : Finset M) 1 r
      (fun u ↦ by classical exact if dist u b ≤ r then b else a) := by
  classical
  rw [isDeterministicANN_iff]
  refine ⟨le_rfl, hr, fun u hu ↦ ?_⟩
  obtain ⟨w, hw, hdw⟩ := (hasNearNeighborIn_iff _ u r).mp hu
  split_ifs with hclose
  · exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b), by simpa⟩
  · rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact ⟨Finset.mem_insert_self w _, by rw [dist_comm] at hdw; simpa using hdw⟩
    · rw [Finset.mem_singleton.mp hw', dist_comm] at hdw
      exact absurd hdw hclose

/-- Concrete 1-dimensional 2-point counterexample to the unshifted scaling radius
$C_0 = 2 \beta c_{\mathrm{base}} r$ in Claim `claim:ANN_Mazur_Map` (`ANN.tex:101, 119-146`). -/
theorem claim_ANN_Mazur_Map_counterexample {r : ℝ} (hr : 0 < r) :
    let p : ℝ := 4; let t : ℝ := 2; let β : ℝ := 2; let cBase : ℝ := 1; let cT : ℝ := 1
    let C₀ : ℝ := 2 * β * cBase * r
    let cNew : ℝ := (p / t) ^ (t / p) * cT ^ (t / p) * (4 * β * cBase) ^ (1 - t / p)
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (by norm_num)
    have : Fact (1 ≤ ENNReal.ofReal t) := fact_one_le_ofReal (by norm_num)
    ∃ (X : Finset (LpSpace p 1)) (𝒮 : Finset (Finset (LpSpace p 1)))
      (y : LpSpace p 1) (A_base : LpSpace p 1 → LpSpace p 1)
      (A_S : LpSpace t 1 → LpSpace t 1) (q : LpSpace p 1),
      X.card = 2 ∧ IsSparseCover X β (2 * cBase * r) 𝒮 ∧ X ∈ 𝒮 ∧ y ∈ X ∧
      IsDeterministicANN X cBase r A_base ∧
      IsDeterministicANN (X.image (shiftedScaledMazurMap p t C₀ y)) cT r A_S ∧
      HasNearNeighborIn X q r ∧ A_base q ∈ X ∧
      metricBallIn X (A_base q) (2 * cBase * r) ⊆ X ∧
      ¬ HasNearNeighborIn (X.image (shiftedScaledMazurMap p t C₀ y))
          (shiftedScaledMazurMap p t C₀ y q) r ∧
      let z_out := shiftedScaledMazurInv p t C₀ y (A_S (shiftedScaledMazurMap p t C₀ y q))
      z_out ∈ X ∧ cNew * r < dist q z_out := by
  classical
  have : Fact (1 ≤ ENNReal.ofReal (4 : ℝ)) := fact_one_le_ofReal (by norm_num)
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
  let p : ℝ := 4; let t : ℝ := 2; let β : ℝ := 2; let cBase : ℝ := 1; let cT : ℝ := 1
  let C₀ : ℝ := 2 * β * cBase * r
  let cNew : ℝ := (p / t) ^ (t / p) * cT ^ (t / p) * (4 * β * cBase) ^ (1 - t / p)
  have hC₀_eq : C₀ = 4 * r := by dsimp [C₀, β, cBase]; ring
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; linarith
  have hscale : mazurScale p t C₀ = 8 * r := by
    rw [mazurScale_def, hC₀_eq]
    change (4 / 2 : ℝ) * (4 * r) ^ ((4 : ℝ) / 2 - 1) = 8 * r
    rw [show (4 : ℝ) / 2 = 2 by norm_num]; norm_num; ring
  have hcNew_eq : cNew = 4 := by
    dsimp [cNew, p, t, β, cBase, cT]
    rw [show (4 : ℝ) / 2 = 2 by norm_num, show (2 : ℝ) / 4 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.one_rpow, mul_one,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (2 : ℝ) * (4 * 2 * 1) = (4 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  let y : LpSpace p 1 := WithLp.toLp (ENNReal.ofReal p) (fun _ ↦ 0)
  let xStar : LpSpace p 1 := WithLp.toLp (ENNReal.ofReal p) (fun _ ↦ 4 * r)
  let q : LpSpace p 1 := WithLp.toLp (ENNReal.ofReal p) (fun _ ↦ 5 * r)
  let X : Finset (LpSpace p 1) := {y, xStar}
  let 𝒮 : Finset (Finset (LpSpace p 1)) := {X}
  let A_base : LpSpace p 1 → LpSpace p 1 := fun u ↦ if dist u xStar ≤ r then xStar else y
  let my : LpSpace t 1 := shiftedScaledMazurMap p t C₀ y y
  let mx : LpSpace t 1 := shiftedScaledMazurMap p t C₀ y xStar
  let mq : LpSpace t 1 := shiftedScaledMazurMap p t C₀ y q
  let A_S : LpSpace t 1 → LpSpace t 1 := fun u ↦ if dist u mx ≤ r then mx else my
  have hne : y ≠ xStar := fun h ↦ by
    have : (0 : ℝ) = 4 * r := congrArg (fun v : LpSpace p 1 ↦ v 0) h; linarith
  have hsq_eval : ∀ a : ℝ, 0 ≤ a →
      (shiftedScaledMazurMap p t C₀ y (WithLp.toLp (ENNReal.ofReal p) fun _ ↦ a)) 0 =
        a ^ 2 / (8 * r) := fun a ha ↦ by
    simp only [shiftedScaledMazurMap_apply, hscale]
    rw [show (WithLp.toLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ a)) 0 - y 0 = a by
        change a - 0 = a; ring,
      show p / t = 2 by dsimp [p, t]; norm_num, mazurCoord_of_nonneg (by norm_num) ha,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hmy0 : my 0 = 0 := by simp [my, shiftedScaledMazurMap_apply, y]
  have hmx0 : mx 0 = 2 * r := by rw [hsq_eval (4 * r) (by linarith)]; field_simp [hr.ne']; ring
  have hmq0 : mq 0 = 25 / 8 * r := by rw [hsq_eval (5 * r) (by linarith)]; field_simp [hr.ne']; ring
  have himage : X.image (shiftedScaledMazurMap p t C₀ y) = {my, mx} := by ext u; simp [X, my, mx]
  have hdist_mq_mx : dist mq mx = 9 / 8 * r := by
    rw [lpSpace_dist_fin1 (by norm_num : (0 : ℝ) < t), hmq0, hmx0,
      show 25 / 8 * r - 2 * r = 9 / 8 * r by ring, abs_of_pos (by linarith)]
  have hdist_mq_my : dist mq my = 25 / 8 * r := by
    rw [lpSpace_dist_fin1 (by norm_num : (0 : ℝ) < t), hmq0, hmy0, sub_zero,
      abs_of_pos (by linarith)]
  have hnot_near : ¬ HasNearNeighborIn (X.image (shiftedScaledMazurMap p t C₀ y)) mq r := by
    rw [himage, hasNearNeighborIn_iff]
    rintro ⟨u, hu, hdu⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · rw [dist_comm, hdist_mq_my] at hdu; linarith
    · rw [Finset.mem_singleton.mp hu', dist_comm, hdist_mq_mx] at hdu; linarith
  have hAS_mq : A_S mq = my := by
    dsimp only [A_S]; rw [hdist_mq_mx]; exact ite_eq_right_iff.mpr fun h ↦ by linarith
  have hz_out : shiftedScaledMazurInv p t C₀ y (A_S mq) = y := by
    rw [hAS_mq]
    exact shiftedScaledMazurInv_shiftedScaledMazurMap (by norm_num) (by norm_num) hC₀_pos y y
  refine ⟨X, 𝒮, y, A_base, A_S, q, Finset.card_pair hne, ?_, Finset.mem_singleton_self X,
    Finset.mem_insert_self y _, ?_, ?_, ?_, ?_, metricBallIn_subset X _ _, hnot_near, ?_, ?_⟩
  · rw [isSparseCover_iff]
    refine ⟨fun S hS ↦ by rw [Finset.mem_singleton.mp hS], fun S hS u hu v hv ↦ ?_,
      fun u _ ↦ ⟨X, Finset.mem_singleton_self X, metricBallIn_subset X u _⟩⟩
    rw [Finset.mem_singleton.mp hS] at hu hv
    rw [lpSpace_dist_fin1 (by norm_num : (0 : ℝ) < p), show β * (2 * cBase * r) = 4 * r by
      dsimp [β, cBase]; ring]
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · simp [hr.le]
    · rw [Finset.mem_singleton.mp hv']; change |(0 : ℝ) - 4 * r| ≤ 4 * r
      rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
    · rw [Finset.mem_singleton.mp hu']; change |4 * r - 0| ≤ 4 * r
      rw [sub_zero, abs_of_pos (by linarith)]
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv']; simp [hr.le]
  · simpa only [A_base] using isDeterministicANN_pair (a := y) (b := xStar) hr
  · rw [himage]; simpa only [A_S] using isDeterministicANN_pair (a := my) (b := mx) hr
  · rw [hasNearNeighborIn_iff]
    refine ⟨xStar, Finset.mem_insert_of_mem (Finset.mem_singleton_self xStar), ?_⟩
    rw [lpSpace_dist_fin1 (by norm_num : (0 : ℝ) < p)]
    change |4 * r - 5 * r| ≤ r
    rw [show (4 * r - 5 * r : ℝ) = -r by ring, abs_neg, abs_of_pos hr]
  · dsimp only [A_base]; split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self xStar)
    · exact Finset.mem_insert_self y _
  · rw [hz_out]; exact Finset.mem_insert_self y _
  · rw [hz_out]; change cNew * r < dist q y
    rw [hcNew_eq, lpSpace_dist_fin1 (by norm_num : (0 : ℝ) < p)]
    change 4 * r < |5 * r - 0|
    rw [sub_zero, abs_of_pos (by linarith)]; linarith

/-- Non-vacuity witness for `claim_ANN_Mazur_Map_counterexample` at $r = 1$. -/
theorem claim_ANN_Mazur_Map_counterexample_nonvacuous :
    let p : ℝ := 4; let t : ℝ := 2; let β : ℝ := 2; let cBase : ℝ := 1; let cT : ℝ := 1
    let r : ℝ := 1; let C₀ : ℝ := 2 * β * cBase * r
    let cNew : ℝ := (p / t) ^ (t / p) * cT ^ (t / p) * (4 * β * cBase) ^ (1 - t / p)
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal (by norm_num)
    have : Fact (1 ≤ ENNReal.ofReal t) := fact_one_le_ofReal (by norm_num)
    ∃ (X : Finset (LpSpace p 1)) (𝒮 : Finset (Finset (LpSpace p 1)))
      (y : LpSpace p 1) (A_base : LpSpace p 1 → LpSpace p 1)
      (A_S : LpSpace t 1 → LpSpace t 1) (q : LpSpace p 1),
      X.card = 2 ∧ IsSparseCover X β (2 * cBase * r) 𝒮 ∧ X ∈ 𝒮 ∧ y ∈ X ∧
      IsDeterministicANN X cBase r A_base ∧
      IsDeterministicANN (X.image (shiftedScaledMazurMap p t C₀ y)) cT r A_S ∧
      HasNearNeighborIn X q r ∧
      let z_out := shiftedScaledMazurInv p t C₀ y (A_S (shiftedScaledMazurMap p t C₀ y q))
      z_out ∈ X ∧ cNew * r < dist q z_out := by
  obtain ⟨X, 𝒮, y, A_base, A_S, q, h1, h2, h3, h4, h5, h6, h7, _, _, _, h8, h9⟩ :=
    claim_ANN_Mazur_Map_counterexample (r := 1) one_pos
  exact ⟨X, 𝒮, y, A_base, A_S, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### 3. Sharp Repaired Single-Step `claim:ANN_Mazur_Map` -/

/-- Repaired single-step approximation factor for Claim `claim:ANN_Mazur_Map` with scaling radius
$C_0 = (2 \beta c_{\mathrm{base}} + 1) r$. -/
noncomputable def mazurStepApprox (p t β cBase cT : ℝ) : ℝ :=
  (p / t) ^ (t / p) * cT ^ (t / p) * (4 * β * cBase + 2) ^ (1 - t / p)

theorem mazurStepApprox_def (p t β cBase cT : ℝ) :
    mazurStepApprox p t β cBase cT =
      (p / t) ^ (t / p) * cT ^ (t / p) * (4 * β * cBase + 2) ^ (1 - t / p) := by rfl

/-- The repaired single-step approximation factor is at least $1$. -/
theorem mazurStepApprox_ge_one {p t β cBase cT : ℝ}
    (ht : 1 ≤ t) (htp : t < p) (hβ : 1 ≤ β) (hcBase : 1 ≤ cBase) (hcT : 1 ≤ cT) :
    1 ≤ mazurStepApprox p t β cBase cT := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : 0 < p := ht0.trans htp
  have htp_pos : 0 < t / p := div_pos ht0 hp0
  have htp_le1 : t / p ≤ 1 := (div_le_one hp0).mpr htp.le
  rw [mazurStepApprox_def]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow ((one_le_div ht0).mpr htp.le) htp_pos.le)
      (Real.one_le_rpow hcT htp_pos.le))
    (Real.one_le_rpow (by nlinarith) (by linarith))

/-- Designated cluster center `y ∈ S` for a cluster `S`, falling back to `defaultPt` if empty. -/
noncomputable def mazurClusterCenter {p : ℝ} {d : ℕ}
    (defaultPt : LpSpace p d) (S : Finset (LpSpace p d)) : LpSpace p d :=
  have := Classical.propDecidable
  if h : S.Nonempty then h.choose else defaultPt

theorem mazurClusterCenter_def {p : ℝ} {d : ℕ}
    (defaultPt : LpSpace p d) (S : Finset (LpSpace p d)) :
    mazurClusterCenter defaultPt S =
      @dite _ S.Nonempty (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ defaultPt) := by
  rfl

/-- For every nonempty cluster `S`, `mazurClusterCenter defaultPt S` belongs to `S`. -/
theorem mazurClusterCenter_mem {p : ℝ} {d : ℕ} (defaultPt : LpSpace p d)
    {S : Finset (LpSpace p d)} (hS : S.Nonempty) :
    mazurClusterCenter defaultPt S ∈ S := by
  rw [mazurClusterCenter_def]; simp only [hS, ↓reduceDIte]; exact hS.choose_spec

/-- Build a single concrete Mazur-cover layer `(ptrs, cls)` from a sparse cover `𝒮` of `X` and a
cluster-indexed family of sub-data-structures `subOf`. -/
noncomputable def buildMazurLayer {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (β cBase r : ℝ) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (subOf : Finset (LpSpace p d) → ConcreteANN d) :
    KeyTree (Lex (Fin d → ℝ)) ℕ × List ((Fin d → ℝ) × ℝ × ConcreteANN d) :=
  let clusters : List (Finset (LpSpace p d)) := 𝒮.toList
  let C₀ : ℝ := (2 * β * cBase + 1) * r
  let keys : Finset (Lex (Fin d → ℝ)) := X.image fun x ↦ toLex (WithLp.ofLp x)
  let ptrFn : Lex (Fin d → ℝ) → ℕ := fun k ↦
    let x : LpSpace p d := WithLp.toLp (ENNReal.ofReal p) (ofLex k)
    if hx : x ∈ X then
      clusters.idxOf (Classical.choose (((isSparseCover_iff X β (2 * cBase * r) 𝒮).mp h𝒮).2.2 x hx))
    else 0
  (KeyTree.ofFinset keys ptrFn,
    clusters.map fun S ↦ (WithLp.ofLp (mazurClusterCenter defaultPt S), C₀, subOf S))

/-- Second component (cluster list) of `buildMazurLayer`. -/
theorem buildMazurLayer_snd {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (β cBase r : ℝ) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (subOf : Finset (LpSpace p d) → ConcreteANN d) :
    (buildMazurLayer X β cBase r defaultPt 𝒮 h𝒮 subOf).2 =
      𝒮.toList.map fun S ↦
        (WithLp.ofLp (mazurClusterCenter defaultPt S), (2 * β * cBase + 1) * r, subOf S) := by
  rfl

/-- The pointer BST of `buildMazurLayer` has size `X.card`. -/
theorem buildMazurLayer_ptrs_size {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (β cBase r : ℝ) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (subOf : Finset (LpSpace p d) → ConcreteANN d) :
    (buildMazurLayer X β cBase r defaultPt 𝒮 h𝒮 subOf).1.size = X.card := by
  dsimp only [buildMazurLayer]
  rw [KeyTree.size_ofFinset]
  exact Finset.card_image_of_injective X fun x y hxy ↦
    (WithLp.ofLp_injective (ENNReal.ofReal p)) (toLex.injective hxy)

/-- The pointer BST of `buildMazurLayer` has height at most `Nat.log 2 X.card + 1`. -/
theorem buildMazurLayer_ptrs_height_le {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (β cBase r : ℝ) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (subOf : Finset (LpSpace p d) → ConcreteANN d) :
    (buildMazurLayer X β cBase r defaultPt 𝒮 h𝒮 subOf).1.height ≤ Nat.log 2 X.card + 1 := by
  dsimp only [buildMazurLayer]
  refine (KeyTree.height_ofFinset_le _ _).trans ?_
  have hcard : (X.image fun x ↦ toLex (WithLp.ofLp x)).card = X.card :=
    Finset.card_image_of_injective X fun x y hxy ↦
      (WithLp.ofLp_injective (ENNReal.ofReal p)) (toLex.injective hxy)
  rw [hcard]

/-- Single-layer evaluation step matching `ConcreteANN.eval_mazurCoverChain`. -/
noncomputable def evalMazurLayer {d : ℕ} (p t : ℝ) (defaultPt : Fin d → ℝ)
    (q x : Fin d → ℝ)
    (layer : KeyTree (Lex (Fin d → ℝ)) ℕ × List ((Fin d → ℝ) × ℝ × ConcreteANN d)) :
    Fin d → ℝ :=
  match layer.1.lookup (toLex x) with
  | some idx =>
      match layer.2[idx]? with
      | some (y, C₀, sub) =>
          let q' := rawMazurMap p t C₀ fun i ↦ q i - y i
          fun i ↦ rawMazurInv p t C₀ (sub.eval q') i + y i
      | none => defaultPt
  | none => defaultPt

theorem evalMazurLayer_def {d : ℕ} (p t : ℝ) (defaultPt : Fin d → ℝ) (q x : Fin d → ℝ)
    (layer : KeyTree (Lex (Fin d → ℝ)) ℕ × List ((Fin d → ℝ) × ℝ × ConcreteANN d)) :
    evalMazurLayer p t defaultPt q x layer =
      match layer.1.lookup (toLex x) with
      | some idx =>
          match layer.2[idx]? with
          | some (y, C₀, sub) =>
              let q' := rawMazurMap p t C₀ fun i ↦ q i - y i
              fun i ↦ rawMazurInv p t C₀ (sub.eval q') i + y i
          | none => defaultPt
      | none => defaultPt := by rfl

private theorem evalMazurLayer_buildMazurLayer {p t : ℝ} {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal p)]
    (X : Finset (LpSpace p d)) (β cBase r : ℝ) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (subOf : Finset (LpSpace p d) → ConcreteANN d)
    (q : LpSpace p d) {x : LpSpace p d} (hx : x ∈ X) :
    let hcov := ((isSparseCover_iff X β (2 * cBase * r) 𝒮).mp h𝒮).2.2 x hx
    let S := Classical.choose hcov; let y := mazurClusterCenter defaultPt S
    let C₀ := (2 * β * cBase + 1) * r
    WithLp.toLp (ENNReal.ofReal p)
        (evalMazurLayer p t (WithLp.ofLp defaultPt) (WithLp.ofLp q) (WithLp.ofLp x)
          (buildMazurLayer X β cBase r defaultPt 𝒮 h𝒮 subOf)) =
      shiftedScaledMazurInv p t C₀ y
        ((subOf S).evalLp t (shiftedScaledMazurMap p t C₀ y q)) := by
  dsimp only [evalMazurLayer, buildMazurLayer]
  set S := Classical.choose (((isSparseCover_iff X β (2 * cBase * r) 𝒮).mp h𝒮).2.2 x hx)
  have hS_list : S ∈ 𝒮.toList :=
    Finset.mem_toList.mpr (Classical.choose_spec
      (((isSparseCover_iff X β (2 * cBase * r) 𝒮).mp h𝒮).2.2 x hx)).1
  rw [KeyTree.lookup_ofFinset_of_mem _
    (Finset.mem_image_of_mem (fun x : LpSpace p d ↦ toLex (WithLp.ofLp x)) hx)]
  have hx' : WithLp.toLp (ENNReal.ofReal p) (ofLex (toLex (WithLp.ofLp x))) = x := rfl
  simp only [hx', hx, ↓reduceDIte]
  have hidx_lt : 𝒮.toList.idxOf S < 𝒮.toList.length := List.idxOf_lt_length_iff.mpr hS_list
  have hget : 𝒮.toList[𝒮.toList.idxOf S]? = some S := by
    rw [List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf hidx_lt]
  change WithLp.toLp (ENNReal.ofReal p) (match (𝒮.toList.map fun S ↦
      (WithLp.ofLp (mazurClusterCenter defaultPt S), (2 * β * cBase + 1) * r,
        subOf S))[𝒮.toList.idxOf S]? with
    | some (y, C₀, sub) => fun i ↦
        rawMazurInv p t C₀ (sub.eval (rawMazurMap p t C₀ fun i ↦ WithLp.ofLp q i - y i)) i + y i
    | none => WithLp.ofLp defaultPt) = _
  rw [List.getElem?_map, hget]
  dsimp only [Option.map_some]
  rw [← rawMazurMap_sub_eq_shiftedScaledMazurMap]
  simpa [ConcreteANN.evalLp_def] using
    rawMazurInv_add_eq_shiftedScaledMazurInv p t ((2 * β * cBase + 1) * r)
      (mazurClusterCenter defaultPt S)
      ((subOf S).evalLp t (WithLp.toLp (ENNReal.ofReal t)
        (rawMazurMap p t ((2 * β * cBase + 1) * r)
          fun i ↦ WithLp.ofLp q i - WithLp.ofLp (mazurClusterCenter defaultPt S) i)))

private theorem mazur_step_geometric {p t β cBase cT r : ℝ} {d : ℕ}
    (ht : 1 ≤ t) (htp : t < p) (hβ : 1 ≤ β) (hcBase : 1 ≤ cBase) (hcT : 1 ≤ cT) (hr : 0 < r)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal t)]
    {X S : Finset (LpSpace p d)} {y xBase q : LpSpace p d}
    (hSX : S ⊆ X) (hyS : y ∈ S)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ β * (2 * cBase * r))
    (hcov : metricBallIn X xBase (2 * cBase * r) ⊆ S)
    (hnear : HasNearNeighborIn X q r) (hbase_dist : dist q xBase ≤ cBase * r) :
    let C₀ := (2 * β * cBase + 1) * r
    HasNearNeighborIn (S.image (shiftedScaledMazurMap p t C₀ y))
      (shiftedScaledMazurMap p t C₀ y q) r ∧
    ∀ w ∈ S.image (shiftedScaledMazurMap p t C₀ y),
      dist (shiftedScaledMazurMap p t C₀ y q) w ≤ cT * r →
      shiftedScaledMazurInv p t C₀ y w ∈ X ∧
      dist q (shiftedScaledMazurInv p t C₀ y w) ≤ mazurStepApprox p t β cBase cT * r := by
  classical
  dsimp only
  set C₀ : ℝ := (2 * β * cBase + 1) * r
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : 0 < p := ht0.trans htp
  have hC₀_pos : 0 < C₀ := mul_pos (by nlinarith) hr
  obtain ⟨xStar, hxStarX, hxStar_q⟩ := (hasNearNeighborIn_iff X q r).mp hnear
  have hxStarS : xStar ∈ S := hcov (mem_metricBallIn_iff.mpr ⟨hxStarX, by
    have htri := dist_triangle xBase q xStar
    rw [dist_comm xBase q, dist_comm q xStar] at htri; nlinarith⟩)
  have hxStar_y : dist xStar y ≤ C₀ := by have := hdiam xStar hxStarS y hyS; nlinarith
  have hq_y : dist q y ≤ C₀ := by
    have htri := dist_triangle q xStar y
    rw [dist_comm q xStar] at htri
    have := hdiam xStar hxStarS y hyS; nlinarith
  constructor
  · rw [hasNearNeighborIn_iff]
    exact ⟨shiftedScaledMazurMap p t C₀ y xStar, Finset.mem_image_of_mem _ hxStarS,
      (mazur_map_dist_bounds ht htp hC₀_pos hxStar_y hq_y).2.trans hxStar_q⟩
  · intro w hw hdw
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hw
    rw [shiftedScaledMazurInv_shiftedScaledMazurMap hp0 ht0 hC₀_pos y z]
    refine ⟨hSX hzS, ?_⟩
    have hz_y : dist z y ≤ C₀ := by have := hdiam z hzS y hyS; nlinarith
    have hlow := (mazur_map_dist_bounds ht htp hC₀_pos hz_y hq_y).1
    rw [dist_comm (shiftedScaledMazurMap p t C₀ y z)] at hlow
    have h2C₀_pos : 0 < 2 * C₀ := by linarith
    have h2C₀_eq : 2 * C₀ = (4 * β * cBase + 2) * r := by dsimp [C₀]; ring
    have hfac_pos : 0 < (t / p) * (2 * C₀) ^ (1 - p / t) :=
      mul_pos (div_pos ht0 hp0) (Real.rpow_pos_of_pos h2C₀_pos _)
    have hpow_le : dist z q ^ (p / t) ≤ (p / t) * cT * (4 * β * cBase + 2) ^ (p / t - 1) *
        r ^ (p / t) := by
      refine ((le_div_iff₀' hfac_pos).mpr (hlow.trans hdw)).trans (le_of_eq ?_)
      have hneg : (2 * C₀) ^ (-(1 - p / t)) = (2 * C₀) ^ (p / t - 1) := by congr 1; ring
      have hr_pow : r * r ^ (p / t - 1) = r ^ (p / t) := by
        calc r * r ^ (p / t - 1) = r ^ (1 : ℝ) * r ^ (p / t - 1) := by rw [Real.rpow_one]
          _ = r ^ (1 + (p / t - 1)) := (Real.rpow_add hr _ _).symm
          _ = r ^ (p / t) := by congr 1; ring
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg h2C₀_pos.le, hneg, h2C₀_eq,
        Real.mul_rpow (by nlinarith : (0 : ℝ) ≤ 4 * β * cBase + 2) hr.le]
      calc cT * r * ((t / p)⁻¹ * ((4 * β * cBase + 2) ^ (p / t - 1) * r ^ (p / t - 1)))
            = (p / t) * cT * (4 * β * cBase + 2) ^ (p / t - 1) * (r * r ^ (p / t - 1)) := by
              rw [inv_div]; ring
        _ = (p / t) * cT * (4 * β * cBase + 2) ^ (p / t - 1) * r ^ (p / t) := by rw [hr_pow]
    have hpt_tp : (p / t) * (t / p) = 1 := by field_simp [hp0.ne', ht0.ne']
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hpow_le (div_pos ht0 hp0).le
    rw [← Real.rpow_mul dist_nonneg, hpt_tp, Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by nlinarith) _),
      Real.mul_rpow (div_pos hp0 ht0).le (by linarith),
      ← Real.rpow_mul (by nlinarith : (0 : ℝ) ≤ 4 * β * cBase + 2),
      ← Real.rpow_mul hr.le, hpt_tp, Real.rpow_one,
      show (p / t - 1) * (t / p) = 1 - t / p by field_simp [hp0.ne', ht0.ne'],
      dist_comm z q] at hroot
    exact hroot

/-- One-layer probabilistic composition theorem for `evalMazurLayer` and `buildMazurLayer`. -/
theorem isMeasurableRandomizedANNWithProb_stepMazurLayer
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {p t β cBase cT r p₁ p₂ : ℝ} {d : ℕ}
    (ht : 1 ≤ t) (htp : t < p) (hβ : 1 ≤ β) (hcT : 1 ≤ cT) (hp₂0 : 0 ≤ p₂)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal t)]
    (X : Finset (LpSpace p d)) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (h𝒮_ne : ∀ S ∈ 𝒮, S.Nonempty) (buildPrev : Ω₁ → ConcreteANN d)
    (hPrev : IsMeasurableRandomizedANNWithProb μ₁ X cBase r p₁ buildPrev)
    (subOf : Ω₂ → Finset (LpSpace p d) → ConcreteANN d)
    (hSub : ∀ S ∈ 𝒮,
      let y := mazurClusterCenter defaultPt S; let C₀ := (2 * β * cBase + 1) * r
      IsMeasurableRandomizedANNWithProb μ₂ (S.image (shiftedScaledMazurMap p t C₀ y))
        cT r p₂ (fun ω₂ ↦ subOf ω₂ S))
    (buildNext : Ω₁ × Ω₂ → ConcreteANN d)
    (heval : ∀ (ω : Ω₁ × Ω₂) (q : LpSpace p d),
      (buildNext ω).evalLp p q =
        WithLp.toLp (ENNReal.ofReal p)
          (evalMazurLayer p t (WithLp.ofLp defaultPt) (WithLp.ofLp q)
            (WithLp.ofLp ((buildPrev ω.1).evalLp p q))
            (buildMazurLayer X β cBase r defaultPt 𝒮 h𝒮 (subOf ω.2)))) :
    IsMeasurableRandomizedANNWithProb (μ₁.prod μ₂) X
      (mazurStepApprox p t β cBase cT) r (p₁ * p₂) buildNext := by
  classical
  have h𝒮' := (isSparseCover_iff X β (2 * cBase * r) 𝒮).mp h𝒮
  have hPrev' := (isMeasurableRandomizedANNWithProb_iff μ₁ X cBase r p₁ buildPrev).mp hPrev
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : 0 < p := ht0.trans htp
  have hcBase : 1 ≤ cBase := hPrev'.1; have hr : 0 < r := hPrev'.2.1
  set C₀ : ℝ := (2 * β * cBase + 1) * r
  have hC₀_pos : 0 < C₀ := mul_pos (by nlinarith) hr
  have hstep_eval : ∀ (ω : Ω₁ × Ω₂) (q : LpSpace p d) {x : LpSpace p d} (hx : x ∈ X),
      (buildPrev ω.1).evalLp p q = x →
      let S := Classical.choose (h𝒮'.2.2 x hx); let y := mazurClusterCenter defaultPt S
      (buildNext ω).evalLp p q = shiftedScaledMazurInv p t C₀ y
        ((subOf ω.2 S).evalLp t (shiftedScaledMazurMap p t C₀ y q)) := fun ω q x hx hpx ↦ by
    rw [heval ω q, hpx]
    exact evalMazurLayer_buildMazurLayer X β cBase r defaultPt 𝒮 h𝒮 (subOf ω.2) q hx
  rw [isMeasurableRandomizedANNWithProb_iff]
  refine ⟨mazurStepApprox_ge_one ht htp hβ hcBase hcT, hr, ?_, ?_, ?_⟩
  · intro ω q
    have hx := hPrev'.2.2.1 ω.1 q
    rw [hstep_eval ω q hx rfl]
    set S := Classical.choose (h𝒮'.2.2 _ hx)
    have hS_mem : S ∈ 𝒮 := (Classical.choose_spec (h𝒮'.2.2 _ hx)).1
    have hSub' := (isMeasurableRandomizedANNWithProb_iff μ₂ _ cT r p₂ _).mp (hSub S hS_mem)
    obtain ⟨z, hzS, hzw⟩ := Finset.mem_image.mp (hSub'.2.2.1 ω.2 (shiftedScaledMazurMap p t C₀ _ q))
    rw [← hzw, shiftedScaledMazurInv_shiftedScaledMazurMap hp0 ht0 hC₀_pos]
    exact h𝒮'.1 S hS_mem hzS
  · intro q z
    let B : (x : LpSpace p d) → x ∈ X → Set Ω₂ := fun x hx ↦
      let S := Classical.choose (h𝒮'.2.2 x hx); let y := mazurClusterCenter defaultPt S
      {ω₂ | (subOf ω₂ S).evalLp t (shiftedScaledMazurMap p t C₀ y q) =
        shiftedScaledMazurMap p t C₀ y z}
    have hset : {ω : Ω₁ × Ω₂ | (buildNext ω).evalLp p q = z} =
        ⋃ x ∈ X, {ω₁ | (buildPrev ω₁).evalLp p q = x} ×ˢ
          (if hx : x ∈ X then B x hx else ∅) := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
      constructor
      · intro hqz
        have hx := hPrev'.2.2.1 ω₁ q
        refine ⟨(buildPrev ω₁).evalLp p q, hx, rfl, ?_⟩
        simp only [hx, ↓reduceDIte, B, Set.mem_ofPred_eq]
        rw [hstep_eval (ω₁, ω₂) q hx rfl] at hqz
        have happ := congrArg (shiftedScaledMazurMap p t C₀
          (mazurClusterCenter defaultPt (Classical.choose (h𝒮'.2.2 _ hx)))) hqz
        rwa [shiftedScaledMazurMap_shiftedScaledMazurInv hp0 ht0 hC₀_pos] at happ
      · rintro ⟨x, hx, hpx, hω₂⟩
        simp only [hx, ↓reduceDIte, B, Set.mem_ofPred_eq] at hω₂
        rw [hstep_eval (ω₁, ω₂) q hx hpx, hω₂,
          shiftedScaledMazurInv_shiftedScaledMazurMap hp0 ht0 hC₀_pos]
    rw [hset]
    refine Finset.measurableSet_biUnion X fun x hx ↦ ?_
    simp only [hx, ↓reduceDIte]
    have hS_mem := (Classical.choose_spec (h𝒮'.2.2 x hx)).1
    exact (hPrev'.2.2.2.1 q x).prod
      (((isMeasurableRandomizedANNWithProb_iff μ₂ _ cT r p₂ _).mp (hSub _ hS_mem)).2.2.2.1 _ _)
  · intro q hq
    let A : LpSpace p d → Prop := fun x ↦ dist q x ≤ cBase * r
    let B : LpSpace p d → Set Ω₂ := fun x ↦
      if hx : x ∈ X then
        let S := Classical.choose (h𝒮'.2.2 x hx); let y := mazurClusterCenter defaultPt S
        {ω₂ | (subOf ω₂ S).evalLp t (shiftedScaledMazurMap p t C₀ y q) ∈
            S.image (shiftedScaledMazurMap p t C₀ y) ∧
          dist (shiftedScaledMazurMap p t C₀ y q)
            ((subOf ω₂ S).evalLp t (shiftedScaledMazurMap p t C₀ y q)) ≤ cT * r}
      else ∅
    have hchain := measureReal_prod_chain μ₁ μ₂ X (fun ω₁ ↦ (buildPrev ω₁).evalLp p q)
      (fun x _ ↦ hPrev'.2.2.2.1 q x) A B
      (fun x hx _ ↦ by
        simp only [B, hx, ↓reduceDIte]
        set S := Classical.choose (h𝒮'.2.2 x hx)
        set y := mazurClusterCenter defaultPt S
        exact (hSub S (Classical.choose_spec (h𝒮'.2.2 x hx)).1).measurableSet_pred
          (shiftedScaledMazurMap p t C₀ y q)
          (fun w ↦ dist (shiftedScaledMazurMap p t C₀ y q) w ≤ cT * r))
      hp₂0 (hPrev'.2.2.2.2 q hq)
      (fun x hx hAx ↦ by
        simp only [B, hx, ↓reduceDIte]
        have hS_spec := Classical.choose_spec (h𝒮'.2.2 x hx)
        have hgeom := mazur_step_geometric ht htp hβ hcBase hcT hr
          (h𝒮'.1 _ hS_spec.1) (mazurClusterCenter_mem defaultPt (h𝒮_ne _ hS_spec.1))
          (h𝒮'.2.1 _ hS_spec.1) hS_spec.2 hq hAx
        exact ((isMeasurableRandomizedANNWithProb_iff μ₂ _ cT r p₂ _).mp
          (hSub _ hS_spec.1)).2.2.2.2 _ hgeom.1)
    refine hchain.trans (measureReal_mono ?_)
    rintro ⟨ω₁, ω₂⟩ ⟨hx, hAx, hBx⟩
    simp only [B, hx, ↓reduceDIte] at hBx
    have hS_spec := Classical.choose_spec (h𝒮'.2.2 _ hx)
    have hgeom := mazur_step_geometric ht htp hβ hcBase hcT hr
      (h𝒮'.1 _ hS_spec.1) (mazurClusterCenter_mem defaultPt (h𝒮_ne _ hS_spec.1))
      (h𝒮'.2.1 _ hS_spec.1) hS_spec.2 hq hAx
    change (buildNext (ω₁, ω₂)).evalLp p q ∈ X ∧
      dist q ((buildNext (ω₁, ω₂)).evalLp p q) ≤ mazurStepApprox p t β cBase cT * r
    rw [hstep_eval (ω₁, ω₂) q hx rfl]
    exact hgeom.2 _ hBx.1 hBx.2

/-- Single-layer `ConcreteANN.mazurCoverChain` builder for Claim `claim:ANN_Mazur_Map`. -/
noncomputable def buildSingleMazurStep {Ω₁ Ω₂ : Type*} {p : ℝ} (t : ℝ) {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal p)] (kCov : ℕ)
    (X : Finset (LpSpace p d)) (β cBase r : ℝ) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (buildBase : Ω₁ → ConcreteANN d) (buildSub : ∀ S ∈ 𝒮, Ω₂ → ConcreteANN d)
    (ω : Ω₁ × Ω₂) : ConcreteANN d :=
  let subOf : Finset (LpSpace p d) → ConcreteANN d := fun S ↦
    have := Classical.propDecidable
    if hS : S ∈ 𝒮 then buildSub S hS ω.2
    else ConcreteANN.repeatAmplify t 1 r (WithLp.ofLp defaultPt) []
  ConcreteANN.mazurCoverChain p t kCov (WithLp.ofLp defaultPt) (buildBase ω.1)
    [buildMazurLayer X β cBase r defaultPt 𝒮 h𝒮 subOf]

/-- Sharp repaired Claim `claim:ANN_Mazur_Map` (`ANN.tex:119-146`): using the enlarged scaling
radius $C_0 = (2 \beta c_{\mathrm{base}} + 1) r$, the 1-layer `ConcreteANN.mazurCoverChain`
builder achieves approximation `mazurStepApprox p t β cBase cT` with success probability at least
$p_1 p_2$ on $(\Omega_1 \times \Omega_2, \mu_1 \otimes \mu_2)$. -/
theorem claim_ANN_Mazur_Map_repaired
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {p t β cBase cT r p₁ p₂ : ℝ} {d : ℕ} (kCov : ℕ)
    (ht : 1 ≤ t) (htp : t < p) (hβ : 1 ≤ β) (hcT : 1 ≤ cT) (hp₂0 : 0 ≤ p₂)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal t)]
    (X : Finset (LpSpace p d)) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (h𝒮_ne : ∀ S ∈ 𝒮, S.Nonempty) (buildBase : Ω₁ → ConcreteANN d)
    (hBase : IsMeasurableRandomizedANNWithProb μ₁ X cBase r p₁ buildBase)
    (buildSub : ∀ S ∈ 𝒮, Ω₂ → ConcreteANN d)
    (hSub : ∀ (S : Finset (LpSpace p d)) (hS : S ∈ 𝒮),
      let y := mazurClusterCenter defaultPt S; let C₀ := (2 * β * cBase + 1) * r
      IsMeasurableRandomizedANNWithProb μ₂ (S.image (shiftedScaledMazurMap p t C₀ y))
        cT r p₂ (buildSub S hS)) :
    IsMeasurableRandomizedANNWithProb (μ₁.prod μ₂) X
      (mazurStepApprox p t β cBase cT) r (p₁ * p₂)
      (buildSingleMazurStep t kCov X β cBase r defaultPt 𝒮 h𝒮 buildBase buildSub) := by
  let subOf : Ω₂ → Finset (LpSpace p d) → ConcreteANN d := fun ω₂ S ↦
    have := Classical.propDecidable
    if hS : S ∈ 𝒮 then buildSub S hS ω₂
    else ConcreteANN.repeatAmplify t 1 r (WithLp.ofLp defaultPt) []
  refine isMeasurableRandomizedANNWithProb_stepMazurLayer ht htp hβ hcT hp₂0
    X defaultPt 𝒮 h𝒮 h𝒮_ne buildBase hBase subOf ?_ _ ?_
  · intro S hS; simpa only [subOf, hS, ↓reduceDIte] using hSub S hS
  · intro ω q
    simp only [buildSingleMazurStep, ConcreteANN.evalLp_def, ConcreteANN.eval_mazurCoverChain,
      List.foldl_cons, List.foldl_nil, evalMazurLayer, subOf]
    rfl

/-- Specialization of `claim_ANN_Mazur_Map_repaired` to $p_1 = p_2 = 5/6$, yielding success
probability at least $25/36 \ge 2/3$. -/
theorem claim_ANN_Mazur_Map_repaired_two_thirds
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {p t β cBase cT r : ℝ} {d : ℕ} (kCov : ℕ)
    (ht : 1 ≤ t) (htp : t < p) (hβ : 1 ≤ β) (hcT : 1 ≤ cT)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal t)]
    (X : Finset (LpSpace p d)) (defaultPt : LpSpace p d)
    (𝒮 : Finset (Finset (LpSpace p d))) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
    (h𝒮_ne : ∀ S ∈ 𝒮, S.Nonempty) (buildBase : Ω₁ → ConcreteANN d)
    (hBase : IsMeasurableRandomizedANNWithProb μ₁ X cBase r (5 / 6) buildBase)
    (buildSub : ∀ S ∈ 𝒮, Ω₂ → ConcreteANN d)
    (hSub : ∀ (S : Finset (LpSpace p d)) (hS : S ∈ 𝒮),
      let y := mazurClusterCenter defaultPt S; let C₀ := (2 * β * cBase + 1) * r
      IsMeasurableRandomizedANNWithProb μ₂ (S.image (shiftedScaledMazurMap p t C₀ y))
        cT r (5 / 6) (buildSub S hS)) :
    IsMeasurableRandomizedANN (μ₁.prod μ₂) X (mazurStepApprox p t β cBase cT) r
      (buildSingleMazurStep t kCov X β cBase r defaultPt 𝒮 h𝒮 buildBase buildSub) := by
  rw [isMeasurableRandomizedANN_iff]
  exact (claim_ANN_Mazur_Map_repaired kCov ht htp hβ hcT (by norm_num) X defaultPt 𝒮 h𝒮 h𝒮_ne
    buildBase hBase buildSub hSub).mono le_rfl (by norm_num)

/-! ### 4. Generic Sequential $k$-Step Inner Chain (`ANN.tex:148-176`) -/

/-- Number of inner Mazur-cover iterations $\lceil \log_2 \log_2 c_0 \rceil$ (`ANN.tex:156`). -/
noncomputable def innerSteps (c₀ : ℝ) : ℕ := Nat.ceil (Real.logb 2 (Real.logb 2 c₀))

theorem innerSteps_def (c₀ : ℝ) : innerSteps c₀ = Nat.ceil (Real.logb 2 (Real.logb 2 c₀)) := by
  rfl

/-- Number of independent repetitions $\lceil \log_3 (k + 1) \rceil + 1$ per layer. -/
noncomputable def innerReps (kInner : ℕ) : ℕ := Nat.ceil (Real.logb 3 ((kInner : ℝ) + 1)) + 1

theorem innerReps_def (kInner : ℕ) :
    innerReps kInner = Nat.ceil (Real.logb 3 ((kInner : ℝ) + 1)) + 1 := by rfl

theorem one_le_innerReps (kInner : ℕ) : 1 ≤ innerReps kInner := by rw [innerReps_def]; omega

/-- After `innerSteps c₀` squaring-root steps, $c_0^{(1/2)^k} \le 2$ for every $c_0 \ge 2$. -/
theorem innerSteps_bound {c₀ : ℝ} (hc₀ : 2 ≤ c₀) :
    c₀ ^ ((1 / 2 : ℝ) ^ innerSteps c₀) ≤ 2 := by
  have hc₀_pos : 0 < c₀ := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 c₀ := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) hc₀_pos).mpr hc₀
  have hlog_pos : 0 < Real.logb 2 c₀ := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hpow_le : Real.logb 2 c₀ ≤ (2 : ℝ) ^ innerSteps c₀ := by
    calc Real.logb 2 c₀ = (2 : ℝ) ^ Real.logb 2 (Real.logb 2 c₀) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hlog_pos).symm
      _ ≤ (2 : ℝ) ^ (innerSteps c₀ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ innerSteps c₀ := Real.rpow_natCast 2 _
  have hexp_le : Real.logb 2 c₀ * (1 / 2 : ℝ) ^ innerSteps c₀ ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact hpow_le
  calc c₀ ^ ((1 / 2 : ℝ) ^ innerSteps c₀)
        = ((2 : ℝ) ^ Real.logb 2 c₀) ^ ((1 / 2 : ℝ) ^ innerSteps c₀) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hc₀_pos]
    _ = (2 : ℝ) ^ (Real.logb 2 c₀ * (1 / 2 : ℝ) ^ innerSteps c₀) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = 2 := Real.rpow_one 2

/-- Failure probability per layer with `innerReps kInner` repetitions is at most
$\frac{1}{3(k + 1)}$. -/
theorem innerReps_prob (kInner : ℕ) :
    (1 / 3 : ℝ) ^ innerReps kInner ≤ 1 / (3 * ((kInner : ℝ) + 1)) := by
  set m : ℕ := Nat.ceil (Real.logb 3 ((kInner : ℝ) + 1))
  have hk_pos : (0 : ℝ) < (kInner : ℝ) + 1 := by positivity
  have hpow : (kInner : ℝ) + 1 ≤ (3 : ℝ) ^ m := by
    calc (kInner : ℝ) + 1 = (3 : ℝ) ^ Real.logb 3 ((kInner : ℝ) + 1) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hk_pos).symm
      _ ≤ (3 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (3 : ℝ) ^ m := Real.rpow_natCast 3 m
  rw [one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [innerReps_def, pow_succ']; linarith

/-- Recursive sequence of approximation factors $\hat{c}_j$ across $j$ sequential applications of
the repaired Mazur-cover step (`ANN.tex:148-165`). -/
noncomputable def innerApproxSeq (p t β c₀ cT : ℝ) : ℕ → ℝ
  | 0 => c₀
  | j + 1 => mazurStepApprox p t β (innerApproxSeq p t β c₀ cT j) cT

@[simp]
theorem innerApproxSeq_zero (p t β c₀ cT : ℝ) : innerApproxSeq p t β c₀ cT 0 = c₀ := by rfl

@[simp]
theorem innerApproxSeq_succ (p t β c₀ cT : ℝ) (j : ℕ) :
    innerApproxSeq p t β c₀ cT (j + 1) =
      mazurStepApprox p t β (innerApproxSeq p t β c₀ cT j) cT := by rfl

/-- Every term of `innerApproxSeq` is at least $1$. -/
theorem innerApproxSeq_ge_one {p t β c₀ cT : ℝ}
    (ht : 1 ≤ t) (htp : t < p) (hβ : 1 ≤ β) (hc₀ : 1 ≤ c₀) (hcT : 1 ≤ cT) (j : ℕ) :
    1 ≤ innerApproxSeq p t β c₀ cT j := by
  induction j with
  | zero => exact hc₀
  | succ j ih => exact mazurStepApprox_ge_one ht htp hβ ih hcT

/-- General closed-form recurrence bound for `innerApproxSeq` under a linear domination
$4 \beta \hat{c}_j + 2 \le M \hat{c}_j$. -/
theorem innerApproxSeq_le_general {p t β c₀ cT M : ℝ}
    (ht : 1 ≤ t) (htp : t < p) (hβ : 1 ≤ β) (hc₀ : 1 ≤ c₀) (hcT : 1 ≤ cT) (hM : 1 ≤ M)
    (hlin : ∀ j : ℕ, 4 * β * innerApproxSeq p t β c₀ cT j + 2 ≤
      M * innerApproxSeq p t β c₀ cT j) (j : ℕ) :
    innerApproxSeq p t β c₀ cT j ≤
      ((p / t) * cT * M ^ (p / t - 1)) ^ (1 - (1 - t / p) ^ j) *
        c₀ ^ ((1 - t / p) ^ j) := by
  set α : ℝ := p / t; set θ : ℝ := 1 - t / p; set F : ℝ := α * cT * M ^ (α - 1)
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : 0 < p := ht0.trans htp
  have hα0 : 0 < α := div_pos hp0 ht0
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one hp0).mpr htp)
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hF0 : 0 < F := mul_pos (mul_pos hα0 (by linarith)) (Real.rpow_pos_of_pos hM0 _)
  have hF_step : F ^ (1 - θ) = (p / t) ^ (t / p) * cT ^ (t / p) * M ^ θ := by
    rw [show 1 - θ = t / p by dsimp [θ]; ring]
    dsimp only [F, α]
    rw [Real.mul_rpow (mul_nonneg hα0.le (by linarith)) (Real.rpow_nonneg hM0.le _),
      Real.mul_rpow hα0.le (by linarith), ← Real.rpow_mul hM0.le,
      show (p / t - 1) * (t / p) = θ by dsimp [θ]; field_simp [hp0.ne', ht0.ne']]
  induction j with
  | zero => simp [Real.rpow_zero, Real.rpow_one]
  | succ j ih =>
    rw [innerApproxSeq_succ, mazurStepApprox_def]
    set cj : ℝ := innerApproxSeq p t β c₀ cT j
    have hcj0 : 0 < cj := lt_of_lt_of_le zero_lt_one (innerApproxSeq_ge_one ht htp hβ hc₀ hcT j)
    have hstep1 :
        (p / t) ^ (t / p) * cT ^ (t / p) * (4 * β * cj + 2) ^ θ ≤ F ^ (1 - θ) * cj ^ θ := by
      rw [hF_step, mul_assoc ((p / t) ^ (t / p) * cT ^ (t / p)), ← Real.mul_rpow hM0.le hcj0.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by nlinarith) (hlin j) hθ_pos.le)
        (by positivity)
    calc (p / t) ^ (t / p) * cT ^ (t / p) * (4 * β * cj + 2) ^ θ
          ≤ F ^ (1 - θ) * cj ^ θ := hstep1
      _ ≤ F ^ (1 - θ) * (F ^ (1 - θ ^ j) * c₀ ^ (θ ^ j)) ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hcj0.le ih hθ_pos.le)
            (Real.rpow_nonneg hF0.le _)
      _ = F ^ (1 - θ ^ (j + 1)) * c₀ ^ (θ ^ (j + 1)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hF0.le _) (Real.rpow_nonneg (by linarith) _),
            ← Real.rpow_mul hF0.le, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ c₀),
            ← mul_assoc, ← Real.rpow_add hF0, pow_succ]
          congr 2; ring

/-- General convergence bound for `innerApproxSeq` when $1 < p / t \le 2$ and $\beta \ge 2$:
$\hat{c}_j \le 10 \beta c_t \cdot c_0^{(1/2)^j}$. -/
theorem innerApproxSeq_le {p t β c₀ cT : ℝ}
    (ht : 1 ≤ t) (htp : t < p) (hp2t : p ≤ 2 * t)
    (hβ : 2 ≤ β) (hc₀ : 2 ≤ c₀) (hcT : 1 ≤ cT) (j : ℕ) :
    innerApproxSeq p t β c₀ cT j ≤ 10 * β * cT * c₀ ^ ((1 / 2 : ℝ) ^ j) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : 0 < p := ht0.trans htp
  have hβ1 : 1 ≤ β := by linarith
  have hc₀1 : 1 ≤ c₀ := by linarith
  have hlin : ∀ i : ℕ, 4 * β * innerApproxSeq p t β c₀ cT i + 2 ≤
      (5 * β) * innerApproxSeq p t β c₀ cT i := fun i ↦ by
    have := innerApproxSeq_ge_one ht htp hβ1 hc₀1 hcT i; nlinarith
  have hgen := innerApproxSeq_le_general ht htp hβ1 hc₀1 hcT (by linarith : 1 ≤ 5 * β) hlin j
  set α : ℝ := p / t; set θ : ℝ := 1 - t / p; set F : ℝ := α * cT * (5 * β) ^ (α - 1)
  have hα_le2 : α ≤ 2 := (div_le_iff₀ ht0).mpr hp2t
  have hα_gt1 : 1 < α := (one_lt_div ht0).mpr htp
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr ((div_le_one hp0).mpr htp.le)
  have hθ_le : θ ≤ 1 / 2 := by
    have : 1 / 2 ≤ t / p := by rw [div_le_div_iff₀ (by norm_num) hp0]; linarith
    dsimp [θ]; linarith
  have hF_ge1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hα_gt1.le hcT) (Real.one_le_rpow (by linarith) (by linarith))
  have hF_le : F ≤ 10 * β * cT := by
    have hpow : (5 * β) ^ (α - 1) ≤ 5 * β :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one _)
    calc F ≤ (2 * cT) * (5 * β) := mul_le_mul (mul_le_mul_of_nonneg_right hα_le2 (by linarith))
            hpow (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = 10 * β * cT := by ring
  have hF_pow : F ^ (1 - θ ^ j) ≤ 10 * β * cT :=
    ((Real.rpow_le_rpow_of_exponent_le hF_ge1 (by linarith [pow_nonneg hθ_nn j])).trans_eq
      (Real.rpow_one F)).trans hF_le
  exact hgen.trans (mul_le_mul hF_pow
    (Real.rpow_le_rpow_of_exponent_le hc₀1 (pow_le_pow_left₀ hθ_nn hθ_le j))
    (Real.rpow_nonneg (by linarith) _) (by positivity))

/-- Corollary at $j = \mathrm{innerSteps}(c_0)$: for $1 \le t < p \le 2t$, $\beta \ge 2$,
$c_0 \ge 2$, $c_t \ge 1$, the inner chain reaches approximation at most $20 \beta c_t$. -/
theorem innerApproxSeq_innerSteps_le {p t β c₀ cT : ℝ}
    (ht : 1 ≤ t) (htp : t < p) (hp2t : p ≤ 2 * t)
    (hβ : 2 ≤ β) (hc₀ : 2 ≤ c₀) (hcT : 1 ≤ cT) :
    innerApproxSeq p t β c₀ cT (innerSteps c₀) ≤ 20 * β * cT := by
  calc innerApproxSeq p t β c₀ cT (innerSteps c₀)
        ≤ 10 * β * cT * c₀ ^ ((1 / 2 : ℝ) ^ innerSteps c₀) :=
          innerApproxSeq_le ht htp hp2t hβ hc₀ hcT (innerSteps c₀)
    _ ≤ 10 * β * cT * 2 := mul_le_mul_of_nonneg_left (innerSteps_bound hc₀) (by positivity)
    _ = 20 * β * cT := by ring


end Papers.arxiv_2603_21148
