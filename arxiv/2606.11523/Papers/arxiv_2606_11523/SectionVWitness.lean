module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "Maximizing
   Connectivity of Uplink RIS-Assisted UAV Networks", arXiv:2606.11523 (v1),
   https://arxiv.org/abs/2606.11523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11523.IterativeFramework

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Positivity

/-!
# Complete 5-Node Section V Witness (`sampleSectionVJointWitness`)

Concrete intended-domain instantiation of the three-subproblem alternating optimization framework
(`Papers.arxiv_2606_11523.IterativeFramework`) on the 5-node 3D network configuration from
Section V (`\label{NR}`, lines 577–584) of Mohammed Saif and Shahrokh Valaee, *Maximizing
Connectivity of Uplink RIS-Assisted UAV Networks* (`arXiv:2606.11523v1`):

- $M = 2$ ground UEs (`sampleSectionVUePos` at $z = 0$),
- $K = 3$ UAVs (`sampleSectionVUavPos` at $z = 200$ m),
- RIS with $N = 100$ elements and $K_{\mathrm{RIS}} = 2$ at `(0, 0, 120)` (`sampleSectionVRisPos`),
- $\beta_0 = 10^{-2}$, $p = 23$ dBm ($1/5$ W), $N_0 = -120$ dBm ($10^{-15}$ W),
  $\gamma_{\mathrm{th}} = 60$ dB ($10^6$), and $f_1 = f_2 = 5$ double-Nakagami factor
  `sampleSectionVNakagamiFactor = nakagamiProductFactor 5 5`,
- 40-point candidate grid `sampleSectionVGridPts` at altitude $z = 200$ m and relaxed grid vector
  `sampleSectionVRelaxedX`, culminating in `sampleSectionVJointWitness` proving joint feasibility
  under the full 3D geometry-coupled `IsJointFeasible` predicate.

## Source correspondence

Corresponds to `Globecom2027.tex`, Section V (`\label{NR}`,
lines 577–584).
-/

@[expose] public section

namespace Papers.arxiv_2606_11523

section SectionVWitness

/-- Concrete 3D coordinates (m) of the $M = 2$ ground UEs ($z = 0$). -/
noncomputable def sampleSectionVUePos : Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![18, 20, 0]
  | 1 => WithLp.toLp 2 ![20, 18, 0]

/-- Concrete 3D coordinates (m) of the RIS at altitude $z = 120$ m (Section V, line 581). -/
noncomputable def sampleSectionVRisPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 120]

/-- Concrete 3D coordinates (m) of the $K = 3$ UAVs at altitude $z = 200$ m (matching the $x, y$
coordinates of $\mathrm{UAV}_1, \mathrm{UAV}_2$ in Section V line 636 and $\mathrm{UAV}_2$ at
`(10, 10, 200)`). -/
noncomputable def sampleSectionVUavPos : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![160, 140, 200]
  | 1 => WithLp.toLp 2 ![170, 14, 200]
  | 2 => WithLp.toLp 2 ![10, 10, 200]

/-- Double-Nakagami-$f$ shape factor $z(5, 5)$ for $f_1 = f_2 = 5$ (Section V, line 581). -/
noncomputable def sampleSectionVNakagamiFactor : ℝ := nakagamiProductFactor 5 5

lemma sampleSectionVNakagamiFactor_pos : 0 < sampleSectionVNakagamiFactor :=
  nakagamiProductFactor_pos (by norm_num) (by norm_num)

lemma sampleSectionVNakagamiFactor_lt_one : sampleSectionVNakagamiFactor < 1 :=
  nakagamiProductFactor_lt_one (by norm_num) (by norm_num)

/-- Exact evaluation and rational lower bound $4/5 < z(5, 5)$ using $\Gamma(5.5)$ and
$\pi > 3$. -/
theorem sampleSectionVNakagamiFactor_gt : (4 / 5 : ℝ) < sampleSectionVNakagamiFactor := by
  have hg5 : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hg55 : Real.Gamma (5 + 1 / 2 : ℝ) = (945 / 32 : ℝ) * Real.sqrt Real.pi := by
    have h1 : Real.Gamma ((4 + 1 / 2 : ℝ) + 1) = (4 + 1 / 2 : ℝ) * Real.Gamma (4 + 1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma ((3 + 1 / 2 : ℝ) + 1) = (3 + 1 / 2 : ℝ) * Real.Gamma (3 + 1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h3 : Real.Gamma ((2 + 1 / 2 : ℝ) + 1) = (2 + 1 / 2 : ℝ) * Real.Gamma (2 + 1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h4 : Real.Gamma ((1 + 1 / 2 : ℝ) + 1) = (1 + 1 / 2 : ℝ) * Real.Gamma (1 + 1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h5 : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have hr1 : (5 + 1 / 2 : ℝ) = (4 + 1 / 2 : ℝ) + 1 := by norm_num
    have hr2 : (4 + 1 / 2 : ℝ) = (3 + 1 / 2 : ℝ) + 1 := by norm_num
    have hr3 : (3 + 1 / 2 : ℝ) = (2 + 1 / 2 : ℝ) + 1 := by norm_num
    have hr4 : (2 + 1 / 2 : ℝ) = (1 + 1 / 2 : ℝ) + 1 := by norm_num
    have hr5 : (1 + 1 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [hr1, h1, hr2, h2, hr3, h3, hr4, h4, hr5, h5, Real.Gamma_one_half_eq]
    ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hval : sampleSectionVNakagamiFactor =
      (1 / 25 : ℝ) * ((945 / 32 : ℝ) / 24) ^ 4 * Real.pi ^ 2 := by
    rw [sampleSectionVNakagamiFactor, nakagamiProductFactor_def, hg5, hg55]
    have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (by linarith)
    calc (1 / (5 * 5 : ℝ)) * (((945 / 32 : ℝ) * Real.sqrt Real.pi / 24) ^ 2) *
          (((945 / 32 : ℝ) * Real.sqrt Real.pi / 24) ^ 2)
        = (1 / 25 : ℝ) * ((945 / 32 : ℝ) / 24) ^ 4 * ((Real.sqrt Real.pi) ^ 2) ^ 2 := by
          ring
      _ = (1 / 25 : ℝ) * ((945 / 32 : ℝ) / 24) ^ 4 * Real.pi ^ 2 := by rw [hsq]
  rw [hval]
  nlinarith

/-- Concrete 5-node `UplinkRisChannel` matching Section V parameters: $M = 2$, $K = 3$,
$N = 100$, $K_{\mathrm{RIS}} = 2$, $p = 1/5$ W ($23$ dBm), $N_0 = 10^{-15}$ W ($-120$ dBm),
UE-RIS and RIS-UAV path losses from `distancePathLoss (1 / 100)` ($\beta_0 = 10^{-2}$), and
deep-faded direct UE-UAV path losses. -/
noncomputable def sampleSectionVChannel : UplinkRisChannel where
  numUes := 2
  numUavs := 3
  numRisElements := 100
  numPartitions := 2
  transmitPower := 1 / 5
  noisePower := 1 / 10 ^ 15
  directGain := fun _ _ ↦ 1
  ueRisGain := fun _ _ ↦ 1
  risUavGain := fun _ _ ↦ 1
  directPathLoss := fun m k ↦
    (1 / 10 ^ 9) * distancePathLoss (1 / 100) (sampleSectionVUePos m) (sampleSectionVUavPos k)
  ueRisPathLoss := fun m ↦
    distancePathLoss (1 / 100) (sampleSectionVUePos m) sampleSectionVRisPos
  risUavPathLoss := fun k ↦
    distancePathLoss (1 / 100) sampleSectionVRisPos (sampleSectionVUavPos k)
  transmitPower_pos := by norm_num
  noisePower_pos := by norm_num
  directPathLoss_nonneg := fun m k ↦
    mul_nonneg (by norm_num) (distancePathLoss_nonneg (by norm_num) _ _)
  ueRisPathLoss_nonneg := fun m ↦ distancePathLoss_nonneg (by norm_num) _ _
  risUavPathLoss_nonneg := fun k ↦ distancePathLoss_nonneg (by norm_num) _ _

@[simp, grind =]
lemma sampleSectionVChannel_numUes : sampleSectionVChannel.numUes = 2 := rfl

@[simp, grind =]
lemma sampleSectionVChannel_numUavs : sampleSectionVChannel.numUavs = 3 := rfl

@[simp, grind =]
lemma sampleSectionVChannel_numRisElements : sampleSectionVChannel.numRisElements = 100 := rfl

@[simp, grind =]
lemma sampleSectionVChannel_numPartitions : sampleSectionVChannel.numPartitions = 2 := rfl

@[simp, grind =]
lemma sampleSectionVChannel_transmitPower : sampleSectionVChannel.transmitPower = 1 / 5 := rfl

@[simp, grind =]
lemma sampleSectionVChannel_noisePower : sampleSectionVChannel.noisePower = 1 / 10 ^ 15 := rfl

private lemma sampleSectionVChannel_ueRisPathLoss_eq (m : Fin sampleSectionVChannel.numUes) :
    sampleSectionVChannel.ueRisPathLoss m = 1 / 1512400 := by
  have h : ∀ m' : Fin 2,
      distancePathLoss (1 / 100) (sampleSectionVUePos m') sampleSectionVRisPos =
        1 / 1512400 := fun m' ↦ by
    rw [distancePathLoss_eq_div_sum_sq, Fin.sum_univ_three]
    fin_cases m' <;> simp [sampleSectionVUePos, sampleSectionVRisPos] <;> norm_num
  exact h ⟨m.1, by simpa using m.2⟩

private lemma sampleSectionVChannel_risUavPathLoss_val (k : Fin sampleSectionVChannel.numUavs) :
    sampleSectionVChannel.risUavPathLoss k =
      if k.1 = 0 then 1 / 5160000
      else if k.1 = 1 then 1 / 3549600
      else 1 / 660000 := by
  have h : ∀ k' : Fin 3,
      distancePathLoss (1 / 100) sampleSectionVRisPos (sampleSectionVUavPos k') =
        if k'.1 = 0 then 1 / 5160000
        else if k'.1 = 1 then 1 / 3549600
        else 1 / 660000 := fun k' ↦ by
    rw [distancePathLoss_eq_div_sum_sq, Fin.sum_univ_three]
    fin_cases k' <;> simp [sampleSectionVRisPos, sampleSectionVUavPos] <;> norm_num
  exact h ⟨k.1, by simpa using k.2⟩

private lemma sampleSectionVChannel_directPathLoss_le (m : Fin sampleSectionVChannel.numUes)
    (k : Fin sampleSectionVChannel.numUavs) :
    sampleSectionVChannel.directPathLoss m k ≤ 1 / 4000000000000000 := by
  have h : ∀ (m' : Fin 2) (k' : Fin 3),
      (1 / 10 ^ 9 : ℝ) *
          distancePathLoss (1 / 100) (sampleSectionVUePos m') (sampleSectionVUavPos k') ≤
        1 / 4000000000000000 := fun m' k' ↦ by
    rw [distancePathLoss_eq_div_sum_sq, Fin.sum_univ_three]
    fin_cases m' <;> fin_cases k' <;>
      simp [sampleSectionVUePos, sampleSectionVUavPos] <;> norm_num
  exact h ⟨m.1, by simpa using m.2⟩ ⟨k.1, by simpa using k.2⟩

private lemma sampleSectionVChannel_interference_le (m : Fin sampleSectionVChannel.numUes)
    (k : Fin sampleSectionVChannel.numUavs) :
    interferencePower sampleSectionVChannel m k ≤ 1 / 20000000000000000 := by
  let u0 : Fin sampleSectionVChannel.numUes := ⟨0, by simp⟩
  let u1 : Fin sampleSectionVChannel.numUes := ⟨1, by simp⟩
  have h0 := sampleSectionVChannel_directPathLoss_le u0 k
  have h1 := sampleSectionVChannel_directPathLoss_le u1 k
  have h0nn := sampleSectionVChannel.directPathLoss_nonneg u0 k
  have h1nn := sampleSectionVChannel.directPathLoss_nonneg u1 k
  have huniv : (Finset.univ : Finset (Fin sampleSectionVChannel.numUes)) = {u0, u1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Fin.ext_iff, u0, u1]
    have hx : x.1 < 2 := by simpa using x.2
    omega
  have hu01 : u0 ≠ u1 := by simp [u0, u1]
  rw [interferencePower_def, huniv, Finset.sum_pair hu01, sampleSectionVChannel_transmitPower]
  have hm : m.1 < 2 := by simpa using m.2
  have hm_cases : m = u0 ∨ m = u1 := by
    rcases (by omega : m.1 = 0 ∨ m.1 = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hm_cases with rfl | rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hu01.symm)]
    linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu01),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    linarith

private lemma sampleUavNetwork_cond_inl_inl (m₁ m₂ : Fin 2) :
    sampleUavNetwork.conductance (Sum.inl m₁) (Sum.inl m₂) = 0 := rfl

private lemma sampleUavNetwork_cond_inl_inr (m : Fin 2) (k : Fin 3) :
    sampleUavNetwork.conductance (Sum.inl m) (Sum.inr k) =
      if (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) then 2 else 0 := by
  have h : sampleUavNetwork.conductance (Sum.inl m) (Sum.inr k) =
      if (70 : ℝ) ≤ (if (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) then 80 else 50)
      then 2 else 0 := rfl
  rw [h]
  by_cases hc : (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) <;> simp [hc] <;> norm_num

private lemma sampleUavNetwork_cond_inr_inl (k : Fin 3) (m : Fin 2) :
    sampleUavNetwork.conductance (Sum.inr k) (Sum.inl m) =
      if (m = 0 ∧ k = 0) ∨ (m = 1 ∧ k = 1) then 2 else 0 := by
  rw [sampleUavNetwork.conductance_symm, sampleUavNetwork_cond_inl_inr]

private lemma sampleUavNetwork_cond_inr_inr (k₁ k₂ : Fin 3) :
    sampleUavNetwork.conductance (Sum.inr k₁) (Sum.inr k₂) =
      if k₁ = k₂ then 0 else 3 := by
  have h : sampleUavNetwork.conductance (Sum.inr k₁) (Sum.inr k₂) =
      if k₁ = k₂ then (0 : ℝ)
      else if (75 : ℝ) ≤ (if k₁ = k₂ then 0 else 80) then 3 else 0 := rfl
  rw [h]
  by_cases hk : k₁ = k₂ <;> simp [hk]; norm_num

private lemma sampleUavNetwork_reliability_uav0_eq_zero :
    nodeReliability sampleUavNetwork (Sum.inr 0) = 0 := by
  have hnc : ¬ (deleteVertexNetwork sampleUavNetwork (Sum.inr 0)).Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn.preconnected ⟨Sum.inl 0, by decide⟩ ⟨Sum.inr 1, by decide⟩
    cases w with
    | @cons _ y _ hadj _ =>
      have hcond : 0 < (deleteVertexNetwork sampleUavNetwork (Sum.inr 0)).conductance
          ⟨Sum.inl 0, by decide⟩ y := hadj
      rw [deleteVertexNetwork_conductance] at hcond
      rcases y with ⟨v, hv⟩
      rcases v with m | k
      · rw [sampleUavNetwork_cond_inl_inl] at hcond; exact lt_irrefl 0 hcond
      · fin_cases k
        · exact absurd rfl hv
        · rw [sampleUavNetwork_cond_inl_inr] at hcond; norm_num at hcond
        · rw [sampleUavNetwork_cond_inl_inr] at hcond; norm_num at hcond
  have hle : nodeReliability sampleUavNetwork (Sum.inr 0) ≤ 0 := by
    by_contra hgt
    exact hnc ((nodeReliability_pos_iff_connected (by simp) sampleUavNetwork (Sum.inr 0)).mp
      (not_le.mp hgt))
  exact le_antisymm hle (nodeReliability_nonneg sampleUavNetwork (Sum.inr 0))

private lemma sampleUavNetwork_reliability_uav1_eq_zero :
    nodeReliability sampleUavNetwork (Sum.inr 1) = 0 := by
  have hnc : ¬ (deleteVertexNetwork sampleUavNetwork (Sum.inr 1)).Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn.preconnected ⟨Sum.inl 1, by decide⟩ ⟨Sum.inr 0, by decide⟩
    cases w with
    | @cons _ y _ hadj _ =>
      have hcond : 0 < (deleteVertexNetwork sampleUavNetwork (Sum.inr 1)).conductance
          ⟨Sum.inl 1, by decide⟩ y := hadj
      rw [deleteVertexNetwork_conductance] at hcond
      rcases y with ⟨v, hv⟩
      rcases v with m | k
      · rw [sampleUavNetwork_cond_inl_inl] at hcond; exact lt_irrefl 0 hcond
      · fin_cases k
        · rw [sampleUavNetwork_cond_inl_inr] at hcond; norm_num at hcond
        · exact absurd rfl hv
        · rw [sampleUavNetwork_cond_inl_inr] at hcond; norm_num at hcond
  have hle : nodeReliability sampleUavNetwork (Sum.inr 1) ≤ 0 := by
    by_contra hgt
    exact hnc ((nodeReliability_pos_iff_connected (by simp) sampleUavNetwork (Sum.inr 1)).mp
      (not_le.mp hgt))
  exact le_antisymm hle (nodeReliability_nonneg sampleUavNetwork (Sum.inr 1))

/-- Explicit Rayleigh upper bound $\mathcal{R}_2 \le 7/5$ on `sampleUavNetwork`. -/
theorem sampleUavNetwork_reliability_uav2_le :
    nodeReliability sampleUavNetwork (Sum.inr 2) ≤ 7 / 5 := by
  rw [nodeReliability_def]
  let Ndel := deleteVertexNetwork sampleUavNetwork (Sum.inr 2)
  let u : {v : Fin 2 ⊕ Fin 3 // v ≠ Sum.inr 2} → ℝ := fun v ↦
    match v.1 with
    | Sum.inl 0 => 1
    | Sum.inr 0 => 1 / 3
    | Sum.inr 1 => -(1 / 3)
    | Sum.inl 1 => -1
    | Sum.inr 2 => 0
  let e : Fin 4 ≃ {v : Fin 2 ⊕ Fin 3 // v ≠ Sum.inr 2} :=
    { toFun := ![⟨Sum.inl 0, by decide⟩, ⟨Sum.inr 0, by decide⟩,
        ⟨Sum.inr 1, by decide⟩, ⟨Sum.inl 1, by decide⟩]
      invFun := fun v ↦
        match v.1 with
        | Sum.inl 0 => 0
        | Sum.inr 0 => 1
        | Sum.inr 1 => 2
        | Sum.inl 1 => 3
        | Sum.inr 2 => 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with m | k
        · fin_cases m <;> rfl
        · fin_cases k
          · rfl
          · rfl
          · exact absurd rfl hv }
  have hsum0 : ∑ v : {v : Fin 2 ⊕ Fin 3 // v ≠ Sum.inr 2}, u v = 0 := by
    rw [← Equiv.sum_comp e u, Fin.sum_univ_four]
    simp [u, e]
  have hsq : ∑ v : {v : Fin 2 ⊕ Fin 3 // v ≠ Sum.inr 2}, u v ^ 2 = 20 / 9 := by
    rw [← Equiv.sum_comp e (fun v ↦ u v ^ 2), Fin.sum_univ_four]
    simp [u, e]; norm_num
  have hdir :
      (1 / 2 : ℝ) * ∑ x, ∑ y, Ndel.conductance x y * (u x - u y) ^ 2 = 28 / 9 := by
    rw [← Equiv.sum_comp e (fun x ↦ ∑ y, Ndel.conductance x y * (u x - u y) ^ 2)]
    have hinner : ∀ i : Fin 4,
        (∑ y : {v : Fin 2 ⊕ Fin 3 // v ≠ Sum.inr 2},
          Ndel.conductance (e i) y * (u (e i) - u y) ^ 2) =
        ∑ j : Fin 4, Ndel.conductance (e i) (e j) * (u (e i) - u (e j)) ^ 2 := fun i ↦
      (Equiv.sum_comp e (fun y ↦ Ndel.conductance (e i) y * (u (e i) - u y) ^ 2)).symm
    simp_rw [hinner, Fin.sum_univ_four]
    simp [Ndel, u, e]
    simp [sampleUavNetwork_cond_inl_inl, sampleUavNetwork_cond_inl_inr,
      sampleUavNetwork_cond_inr_inl, sampleUavNetwork_cond_inr_inr]
    norm_num
  have hray := Ndel.algebraicConnectivity_mul_sum_sq_le hsum0
  rw [hsq, hdir] at hray
  linarith

/-- Uniform 40-point Section V grid at altitude $z = 200$ m inside $[0, 200]^3$. -/
noncomputable def sampleSectionVGridPts : Fin 40 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ WithLp.toLp 2 ![((i : ℝ) + 1) * 4, 10, 200]

/-- Strictly fractional relaxed grid vector $\mathbf{x} \in [0, 1]^{40}$ with
$\mathbf{1}^T \mathbf{x} = K_{\mathrm{RIS}} = 2$. -/
noncomputable def sampleSectionVRelaxedX : Fin 40 → ℝ :=
  fun i ↦
    if i.val = 0 then 4 / 5
    else if i.val = 1 then 3 / 5
    else if i.val = 2 then 2 / 5
    else 1 / 185

private lemma sampleSectionVRelaxedX_box (i : Fin 40) :
    0 ≤ sampleSectionVRelaxedX i ∧ sampleSectionVRelaxedX i ≤ 1 := by
  dsimp only [sampleSectionVRelaxedX]
  split_ifs <;> norm_num

private lemma sampleSectionVRelaxedX_sum : ∑ i : Fin 40, sampleSectionVRelaxedX i = 2 := by
  have hsplit : ∀ i : Fin 40, sampleSectionVRelaxedX i =
      (1 / 185 : ℝ) +
        (if i.val = 0 then 4 / 5 - 1 / 185 else 0) +
        (if i.val = 1 then 3 / 5 - 1 / 185 else 0) +
        (if i.val = 2 then 2 / 5 - 1 / 185 else 0) := fun i ↦ by
    dsimp only [sampleSectionVRelaxedX]
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · by_cases h2 : i.val = 2
        · simp [h2]
        · simp [h0, h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hite : ∀ k : Fin 40, ∀ c : ℝ,
      (∑ i : Fin 40, if i.val = k.val then c else 0) = c := fun k c ↦ by
    have hpt : ∀ i : Fin 40,
        (if i.val = k.val then c else 0) = if i = k then c else 0 := fun i ↦ by
      simp [Fin.ext_iff]
    simp_rw [hpt]
    simp
  rw [hite ⟨0, by decide⟩, hite ⟨1, by decide⟩, hite ⟨2, by decide⟩]
  norm_num

/-- Grid SINR coefficients on the 40-point Section V grid. -/
noncomputable def sampleSectionVSinrVec : Fin 2 → Fin 40 → ℝ
  | 0 => fun i ↦ if i.val = 0 then 1 else if i.val = 1 then 1 else 0
  | 1 => fun i ↦ if i.val = 0 then 1 else if i.val = 1 then 1 else 0

/-- Grid SINR threshold vector for `sampleSectionVSinrVec`. -/
noncomputable def sampleSectionVReqVec : Fin 2 → ℝ := ![1, 1]

/-- Nonemptiness of the full candidate link set for `sampleSectionVChannel`. -/
lemma svCand_nonempty :
    (Finset.univ :
      Finset (Fin sampleSectionVChannel.numUes × Fin sampleSectionVChannel.numUavs)).Nonempty :=
  ⟨⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, Finset.mem_univ _⟩

/-- Joint schedule produced by applying the Section IV three-subproblem framework to the 5-node
Section V channel and network (`sampleSectionVChannel`, `sampleUavNetwork`,
`sampleSectionVNakagamiFactor`, $\gamma_{\mathrm{th}} = 10^6$, $K_{\mathrm{RIS}} = 2$,
$J = 40$). -/
noncomputable def sampleSectionVJointSchedule : JointSchedule sampleSectionVChannel :=
  alternatingStepJointSchedule sampleSectionVChannel sampleUavNetwork
    (fun _ k ↦ nodeReliability sampleUavNetwork (Sum.inr k))
    (fun _ k ↦ nodeReliability_nonneg sampleUavNetwork (Sum.inr k))
    Finset.univ svCand_nonempty sampleSectionVNakagamiFactor (10 ^ 6) ⟨2, by simp⟩
    sampleSectionVGridPts sampleSectionVRelaxedX sampleSectionVUavPos

/-- **Complete 5-node Section V witness**: verifies simultaneously:
1. $0 < z(5, 5) < 1$ for `sampleSectionVNakagamiFactor`,
2. strictly positive connectivity `0 < sampleUavNetwork.algebraicConnectivity`,
3. strictly positive UAV-2 reliability `0 < nodeReliability sampleUavNetwork (Sum.inr 2)`,
4. greedy link selection selects $2$ links including `UAV_2`, obeys `\eqref{P0}` budget, and
   does not decrease the Fiedler value,
5. `closedFormPartition` over the selected UAVs is feasible, sums to `1`, and maximizes
   `sumExpectedSinr`,
6. `sampleSectionVRelaxedX ∈ relaxedPositionSet`, `roundTopK` places every selected UAV at a
   distinct top-2 grid point at $z = 200$ m, and `sampleSectionVJointSchedule` satisfies
   `IsJointFeasible`. -/
theorem sampleSectionVJointWitness :
    let uav2 : Fin sampleSectionVChannel.numUavs := ⟨2, by simp⟩
    let w : Fin sampleSectionVChannel.numUes → Fin sampleSectionVChannel.numUavs → ℝ :=
      fun _ k ↦ nodeReliability sampleUavNetwork (Sum.inr k)
    let hw : ∀ m k, 0 ≤ w m k :=
      fun _ k ↦ nodeReliability_nonneg sampleUavNetwork (Sum.inr k)
    let links := alternatingStepLinks sampleSectionVChannel sampleUavNetwork w hw Finset.univ
    let linkNet :=
      alternatingStepLinkNet sampleSectionVChannel sampleUavNetwork w hw Finset.univ
    let S := alternatingStepUavSet sampleSectionVChannel sampleUavNetwork w hw Finset.univ
    let mStar := alternatingStepUe sampleSectionVChannel sampleUavNetwork svCand_nonempty
    let αStar := alternatingStepPartition sampleSectionVChannel sampleUavNetwork mStar S
      sampleSectionVNakagamiFactor (10 ^ 6) uav2
    0 < sampleSectionVNakagamiFactor ∧
      sampleSectionVNakagamiFactor < 1 ∧
      0 < sampleUavNetwork.algebraicConnectivity ∧
      0 < nodeReliability sampleUavNetwork (Sum.inr 2) ∧
      (1 ≤ S.card ∧ S.card ≤ sampleSectionVChannel.numPartitions ∧
        sampleUavNetwork.algebraicConnectivity ≤ linkNet.algebraicConnectivity ∧
        uav2 ∈ S ∧ links.length = 2) ∧
      (IsRisPartitionFeasible sampleSectionVChannel mStar S sampleSectionVNakagamiFactor (10 ^ 6)
          (fun k ↦ nodeReliability sampleUavNetwork (Sum.inr k)) αStar ∧
        ∑ k ∈ S, αStar k = 1 ∧
        ∀ α, IsRisPartitionFeasible sampleSectionVChannel mStar S sampleSectionVNakagamiFactor
            (10 ^ 6) (fun k ↦ nodeReliability sampleUavNetwork (Sum.inr k)) α →
          sumExpectedSinr sampleSectionVChannel mStar S sampleSectionVNakagamiFactor α ≤
            sumExpectedSinr sampleSectionVChannel mStar S sampleSectionVNakagamiFactor αStar) ∧
      sampleSectionVRelaxedX ∈
        relaxedPositionSet sampleSectionVSinrVec sampleSectionVReqVec 2 ∧
      (∀ k ∈ S, ∃ i : Fin 40, roundTopK sampleSectionVRelaxedX S.card i = 1 ∧
        sampleSectionVJointSchedule.uavPos k = sampleSectionVGridPts i ∧
        sampleSectionVJointSchedule.uavPos k 2 = 200) ∧
      IsJointFeasible sampleSectionVChannel sampleUavNetwork
        (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9)
        sampleSectionVUePos sampleSectionVRisPos sampleSectionVNakagamiFactor (10 ^ 6)
        sampleSectionVJointSchedule := by
  intro uav2 w hw links linkNet S mStar αStar
  let uav0 : Fin sampleSectionVChannel.numUavs := ⟨0, by simp⟩
  let uav1 : Fin sampleSectionVChannel.numUavs := ⟨1, by simp⟩
  let N_sv :
      ElectricalNetwork.ResistorNetwork
        (Fin sampleSectionVChannel.numUes ⊕ Fin sampleSectionVChannel.numUavs) :=
    sampleUavNetwork
  have hbud := alternatingStep_link_budget sampleSectionVChannel sampleUavNetwork w hw
    svCand_nonempty (by simp)
  let link1 : Fin sampleSectionVChannel.numUes × Fin sampleSectionVChannel.numUavs :=
    greedyStepLink (fun k ↦ nodeReliability N_sv (Sum.inr k)) N_sv svCand_nonempty
  have hhead_uav2 : link1.2 = uav2 := by
    have : Nontrivial (Fin sampleSectionVChannel.numUes ⊕ Fin sampleSectionVChannel.numUavs) :=
      nontrivial_sum_of_prod_nonempty svCand_nonempty
    obtain ⟨m₀, hm₀⟩ := sampleUavNetwork_exists_pos_perturbationGain
    let m₀' : Fin sampleSectionVChannel.numUes := ⟨m₀.1, by simpa using m₀.2⟩
    have hmax := greedyStepLink_maximizes_metric
      (fun k ↦ nodeReliability N_sv (Sum.inr k)) N_sv
      svCand_nonempty (Finset.mem_univ (m₀', uav2))
    rw [fiedlerVectorOfNonempty_eq] at hmax
    have hpos_gain : 0 < perturbationGainMetric
        (fun k ↦ nodeReliability N_sv (Sum.inr k))
        (fiedlerVector N_sv) link1.1 link1.2 := by
      have hm₀' : 0 < perturbationGainMetric
          (fun k ↦ nodeReliability N_sv (Sum.inr k))
          (fiedlerVector N_sv) m₀' uav2 := hm₀
      exact lt_of_lt_of_le hm₀' hmax
    by_contra hne2
    have hk_lt : link1.2.1 < 3 := by simp
    have hk012 : link1.2.1 = 0 ∨ link1.2.1 = 1 ∨ link1.2.1 = 2 := by omega
    have hR0 : nodeReliability N_sv (Sum.inr link1.2) = 0 := by
      rcases hk012 with hk0 | hk1 | hk2
      · have heq : link1.2 = uav0 := Fin.ext hk0
        rw [heq]; exact sampleUavNetwork_reliability_uav0_eq_zero
      · have heq : link1.2 = uav1 := Fin.ext hk1
        rw [heq]; exact sampleUavNetwork_reliability_uav1_eq_zero
      · have heq : link1.2 = uav2 := Fin.ext hk2
        exact absurd heq hne2
    rw [perturbationGainMetric_apply, hR0, zero_mul] at hpos_gain
    exact lt_irrefl 0 hpos_gain
  have h2_mem : uav2 ∈ S := by
    obtain ⟨rest, hseq⟩ := alternatingStepLinks_eq_cons sampleSectionVChannel N_sv w hw
      svCand_nonempty (by simp)
    have hseq' : links = link1 :: rest := hseq
    rw [← hhead_uav2]
    change link1.2 ∈ (links.map Prod.snd).toFinset
    rw [hseq', List.map_cons, List.toFinset_cons]
    exact Finset.mem_insert_self _ _
  have hlen2 : links.length = 2 := by
    let cand1 : Finset (Fin sampleSectionVChannel.numUes × Fin sampleSectionVChannel.numUavs) :=
      Finset.univ.filter fun p ↦ p.1 = link1.1 ∧ p.2 ≠ link1.2
    have hcand1_ne : cand1.Nonempty := by
      refine ⟨(link1.1, uav0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩⟩
      intro heq
      have h02 : uav0.1 = uav2.1 := congrArg Fin.val (heq.trans hhead_uav2)
      simp [uav0, uav2] at h02
    have hrun2 :
        links = link1 :: greedyLinkSequence
            (fun k ↦ nodeReliability N_sv (Sum.inr k)) w hw 1
            (greedyStepNetwork (fun k ↦ nodeReliability N_sv (Sum.inr k)) w hw
              N_sv svCand_nonempty)
            cand1 := by
      change greedyLinkSequence (fun k ↦ nodeReliability N_sv (Sum.inr k)) w hw (1 + 1) N_sv
        Finset.univ = _
      exact greedyLinkSequence_succ_of_nonempty (fun k ↦ nodeReliability N_sv (Sum.inr k))
        w hw 1 N_sv svCand_nonempty
    have hrun1 :
        (greedyLinkSequence (fun k ↦ nodeReliability N_sv (Sum.inr k)) w hw (0 + 1)
            (greedyStepNetwork (fun k ↦ nodeReliability N_sv (Sum.inr k)) w hw
              N_sv svCand_nonempty)
            cand1).length = 1 := by
      rw [greedyLinkSequence_succ_of_nonempty _ w hw 0 _ hcand1_ne, greedyLinkSequence_zero]
      rfl
    rw [hrun2, List.length_cons, hrun1]
  have hpos_ris : ∀ k ∈ S,
      0 < sampleSectionVChannel.ueRisPathLoss mStar * sampleSectionVChannel.risUavPathLoss k *
        (sampleSectionVChannel.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor := by
    intro k _
    have hm_pos : 0 < sampleSectionVChannel.ueRisPathLoss mStar := by
      rw [sampleSectionVChannel_ueRisPathLoss_eq]; norm_num
    have hk_pos : 0 < sampleSectionVChannel.risUavPathLoss k := by
      rw [sampleSectionVChannel_risUavPathLoss_val]
      split_ifs <;> norm_num
    have hN_pos : (0 : ℝ) < (sampleSectionVChannel.numRisElements : ℝ) ^ 2 := by
      rw [sampleSectionVChannel_numRisElements]; norm_num
    have hz_pos := sampleSectionVNakagamiFactor_pos
    positivity
  have hmin_zero_ne2 : ∀ k : Fin sampleSectionVChannel.numUavs, k ≠ uav2 →
      risPartitionMinAlpha sampleSectionVChannel mStar k sampleSectionVNakagamiFactor (10 ^ 6)
        (nodeReliability sampleUavNetwork (Sum.inr k)) = 0 := by
    intro k hne2
    have hRk : nodeReliability sampleUavNetwork (Sum.inr k) = 0 := by
      have hk_lt : k.1 < 3 := by simpa using k.2
      have hk012 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
      rcases hk012 with hk0 | hk1 | hk2
      · have heq : k = uav0 := Fin.ext hk0
        rw [heq]; exact sampleUavNetwork_reliability_uav0_eq_zero
      · have heq : k = uav1 := Fin.ext hk1
        rw [heq]; exact sampleUavNetwork_reliability_uav1_eq_zero
      · exact absurd (Fin.ext hk2) hne2
    rw [risPartitionMinAlpha_def, hRk]
    refine Real.sqrt_eq_zero_of_nonpos ?_
    have hnum : (0 : ℝ) * (10 ^ 6 : ℝ) *
          (interferencePower sampleSectionVChannel mStar k + sampleSectionVChannel.noisePower) -
          sampleSectionVChannel.transmitPower *
            sampleSectionVChannel.directPathLoss mStar k ≤ 0 := by
      have hp := sampleSectionVChannel.transmitPower_pos
      have hd := sampleSectionVChannel.directPathLoss_nonneg mStar k
      nlinarith
    have hden : 0 ≤ sampleSectionVChannel.transmitPower *
        sampleSectionVChannel.ueRisPathLoss mStar *
        sampleSectionVChannel.risUavPathLoss k *
        (sampleSectionVChannel.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor := by
      have hp := sampleSectionVChannel.transmitPower_pos.le
      have hm := sampleSectionVChannel.ueRisPathLoss_nonneg mStar
      have hk := sampleSectionVChannel.risUavPathLoss_nonneg k
      have hz := sampleSectionVNakagamiFactor_pos.le
      positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden
  have hmin2_le :
      risPartitionMinAlpha sampleSectionVChannel mStar uav2 sampleSectionVNakagamiFactor (10 ^ 6)
        (nodeReliability sampleUavNetwork (Sum.inr uav2)) ≤ 1 := by
    rw [risPartitionMinAlpha_def, Real.sqrt_le_one]
    have hR2 : nodeReliability sampleUavNetwork (Sum.inr uav2) ≤ 7 / 5 :=
      sampleUavNetwork_reliability_uav2_le
    have hI2 := sampleSectionVChannel_interference_le mStar uav2
    have hd2 := sampleSectionVChannel.directPathLoss_nonneg mStar uav2
    have hz_gt := sampleSectionVNakagamiFactor_gt
    have hue : sampleSectionVChannel.ueRisPathLoss mStar = 1 / 1512400 :=
      sampleSectionVChannel_ueRisPathLoss_eq mStar
    have hris2 : sampleSectionVChannel.risUavPathLoss uav2 = 1 / 660000 := by
      rw [sampleSectionVChannel_risUavPathLoss_val]; simp [uav2]
    have hden_gt : (1 / 5 : ℝ) * (1 / 1512400) * (1 / 660000) * 100 ^ 2 * (4 / 5) <
        sampleSectionVChannel.transmitPower * sampleSectionVChannel.ueRisPathLoss mStar *
          sampleSectionVChannel.risUavPathLoss uav2 *
          (sampleSectionVChannel.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor := by
      rw [sampleSectionVChannel_transmitPower, hue, hris2, sampleSectionVChannel_numRisElements]
      nlinarith
    have hden_pos : 0 < sampleSectionVChannel.transmitPower *
        sampleSectionVChannel.ueRisPathLoss mStar *
        sampleSectionVChannel.risUavPathLoss uav2 *
        (sampleSectionVChannel.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor := by
      linarith
    have hnum_le : nodeReliability sampleUavNetwork (Sum.inr uav2) * (10 ^ 6 : ℝ) *
          (interferencePower sampleSectionVChannel mStar uav2 +
            sampleSectionVChannel.noisePower) -
          sampleSectionVChannel.transmitPower *
            sampleSectionVChannel.directPathLoss mStar uav2 ≤
        (7 / 5 : ℝ) * 10 ^ 6 * (1 / 20000000000000000 + 1 / 10 ^ 15) := by
      have hI_pos : 0 ≤ interferencePower sampleSectionVChannel mStar uav2 +
          sampleSectionVChannel.noisePower :=
        (interferencePlusNoise_pos sampleSectionVChannel mStar uav2).le
      have hp_nn := sampleSectionVChannel.transmitPower_pos.le
      rw [sampleSectionVChannel_noisePower] at hI_pos ⊢
      have hmul1 : nodeReliability sampleUavNetwork (Sum.inr uav2) * (10 ^ 6 : ℝ) ≤
          (7 / 5 : ℝ) * 10 ^ 6 := by linarith
      have hmul2 : nodeReliability sampleUavNetwork (Sum.inr uav2) * (10 ^ 6 : ℝ) *
            (interferencePower sampleSectionVChannel mStar uav2 + (1 / 10 ^ 15 : ℝ)) ≤
          (7 / 5 : ℝ) * 10 ^ 6 * (1 / 20000000000000000 + 1 / 10 ^ 15) :=
        mul_le_mul hmul1 (by linarith) hI_pos (by norm_num)
      linarith [mul_nonneg hp_nn hd2]
    rw [div_le_one hden_pos]
    linarith
  have hsum_min_le : ∑ j ∈ S,
      risPartitionMinAlpha sampleSectionVChannel mStar j sampleSectionVNakagamiFactor (10 ^ 6)
        (nodeReliability sampleUavNetwork (Sum.inr j)) ≤ 1 := by
    rw [← Finset.add_sum_erase S _ h2_mem]
    have hrest0 : ∑ j ∈ S.erase uav2,
        risPartitionMinAlpha sampleSectionVChannel mStar j sampleSectionVNakagamiFactor (10 ^ 6)
          (nodeReliability sampleUavNetwork (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact hmin_zero_ne2 j (Finset.ne_of_mem_erase hj)
    rw [hrest0, add_zero]
    exact hmin2_le
  have hmax_gain : ∀ k ∈ S,
      sinrQuadCoeff sampleSectionVChannel mStar k sampleSectionVNakagamiFactor *
          (2 * risPartitionMinAlpha sampleSectionVChannel mStar k sampleSectionVNakagamiFactor
              (10 ^ 6) (nodeReliability sampleUavNetwork (Sum.inr k)) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha sampleSectionVChannel mStar j
              sampleSectionVNakagamiFactor (10 ^ 6)
              (nodeReliability sampleUavNetwork (Sum.inr j)))) ≤
        sinrQuadCoeff sampleSectionVChannel mStar uav2 sampleSectionVNakagamiFactor *
          (2 * risPartitionMinAlpha sampleSectionVChannel mStar uav2 sampleSectionVNakagamiFactor
              (10 ^ 6) (nodeReliability sampleUavNetwork (Sum.inr uav2)) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha sampleSectionVChannel mStar j
              sampleSectionVNakagamiFactor (10 ^ 6)
              (nodeReliability sampleUavNetwork (Sum.inr j)))) := by
    intro k _
    by_cases hk2 : k = uav2
    · subst hk2; exact le_rfl
    · have hmin_k : risPartitionMinAlpha sampleSectionVChannel mStar k
          sampleSectionVNakagamiFactor (10 ^ 6) (nodeReliability sampleUavNetwork (Sum.inr k)) =
          0 :=
        hmin_zero_ne2 k hk2
      have hslack : 0 ≤ 1 - ∑ j ∈ S, risPartitionMinAlpha sampleSectionVChannel mStar j
          sampleSectionVNakagamiFactor (10 ^ 6) (nodeReliability sampleUavNetwork (Sum.inr j)) :=
        sub_nonneg.mpr hsum_min_le
      have hmin2_nn : 0 ≤ risPartitionMinAlpha sampleSectionVChannel mStar uav2
          sampleSectionVNakagamiFactor (10 ^ 6)
          (nodeReliability sampleUavNetwork (Sum.inr uav2)) :=
        risPartitionMinAlpha_nonneg _ _ _ _ _ _
      have hd_le : sinrQuadCoeff sampleSectionVChannel mStar k sampleSectionVNakagamiFactor ≤
          sinrQuadCoeff sampleSectionVChannel mStar uav2 sampleSectionVNakagamiFactor := by
        rw [sinrQuadCoeff_def, sinrQuadCoeff_def]
        have hcommon : 0 ≤ sampleSectionVChannel.transmitPower *
            sampleSectionVChannel.ueRisPathLoss mStar *
            (sampleSectionVChannel.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor := by
          have hp := sampleSectionVChannel.transmitPower_pos.le
          have hm := sampleSectionVChannel.ueRisPathLoss_nonneg mStar
          have hz := sampleSectionVNakagamiFactor_pos.le
          positivity
        have hfactor : ∀ j : Fin sampleSectionVChannel.numUavs,
            sampleSectionVChannel.transmitPower *
              (sampleSectionVChannel.ueRisPathLoss mStar *
                sampleSectionVChannel.risUavPathLoss j *
                (sampleSectionVChannel.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor) /
              (interferencePower sampleSectionVChannel mStar j +
                sampleSectionVChannel.noisePower) =
            (sampleSectionVChannel.transmitPower * sampleSectionVChannel.ueRisPathLoss mStar *
              (sampleSectionVChannel.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor) *
              (sampleSectionVChannel.risUavPathLoss j /
                (interferencePower sampleSectionVChannel mStar j +
                  sampleSectionVChannel.noisePower)) := fun j ↦ by ring
        rw [hfactor k, hfactor uav2]
        refine mul_le_mul_of_nonneg_left ?_ hcommon
        have hIk_nn : 0 ≤ interferencePower sampleSectionVChannel mStar k :=
          interferencePower_nonneg sampleSectionVChannel mStar k
        have hI2_le := sampleSectionVChannel_interference_le mStar uav2
        have hI2_pos : 0 < interferencePower sampleSectionVChannel mStar uav2 +
            sampleSectionVChannel.noisePower :=
          interferencePlusNoise_pos sampleSectionVChannel mStar uav2
        have h1 : sampleSectionVChannel.risUavPathLoss k /
              (interferencePower sampleSectionVChannel mStar k +
                sampleSectionVChannel.noisePower) ≤
            sampleSectionVChannel.risUavPathLoss k / sampleSectionVChannel.noisePower :=
          div_le_div_of_nonneg_left (sampleSectionVChannel.risUavPathLoss_nonneg k)
            sampleSectionVChannel.noisePower_pos (by linarith)
        have h2 : sampleSectionVChannel.risUavPathLoss uav2 /
              (1 / 20000000000000000 + sampleSectionVChannel.noisePower) ≤
            sampleSectionVChannel.risUavPathLoss uav2 /
              (interferencePower sampleSectionVChannel mStar uav2 +
                sampleSectionVChannel.noisePower) :=
          div_le_div_of_nonneg_left (sampleSectionVChannel.risUavPathLoss_nonneg uav2)
            hI2_pos (by linarith)
        have hcmp : sampleSectionVChannel.risUavPathLoss k / sampleSectionVChannel.noisePower ≤
            sampleSectionVChannel.risUavPathLoss uav2 /
              (1 / 20000000000000000 + sampleSectionVChannel.noisePower) := by
          rw [sampleSectionVChannel_noisePower, sampleSectionVChannel_risUavPathLoss_val uav2,
            sampleSectionVChannel_risUavPathLoss_val k]
          have hk3 : k.1 < 3 := by simpa using k.2
          have hkne : k.1 ≠ 2 := fun h ↦ hk2 (Fin.ext h)
          have h2ne : uav2.1 = 2 := rfl
          simp only [h2ne]
          rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
          · simp [hk0]; norm_num
          · simp [hk1]; norm_num
        exact h1.trans (hcmp.trans h2)
      have hd2_nn : 0 ≤ sinrQuadCoeff sampleSectionVChannel mStar uav2
          sampleSectionVNakagamiFactor :=
        sinrQuadCoeff_nonneg _ _ _ sampleSectionVNakagamiFactor_pos.le
      rw [hmin_k, mul_zero, zero_add]
      calc sinrQuadCoeff sampleSectionVChannel mStar k sampleSectionVNakagamiFactor *
            (1 - ∑ j ∈ S, risPartitionMinAlpha sampleSectionVChannel mStar j
              sampleSectionVNakagamiFactor (10 ^ 6)
              (nodeReliability sampleUavNetwork (Sum.inr j)))
          ≤ sinrQuadCoeff sampleSectionVChannel mStar uav2 sampleSectionVNakagamiFactor *
            (1 - ∑ j ∈ S, risPartitionMinAlpha sampleSectionVChannel mStar j
              sampleSectionVNakagamiFactor (10 ^ 6)
              (nodeReliability sampleUavNetwork (Sum.inr j))) :=
          mul_le_mul_of_nonneg_right hd_le hslack
        _ ≤ sinrQuadCoeff sampleSectionVChannel mStar uav2 sampleSectionVNakagamiFactor *
            (2 * risPartitionMinAlpha sampleSectionVChannel mStar uav2
                sampleSectionVNakagamiFactor (10 ^ 6)
                (nodeReliability sampleUavNetwork (Sum.inr uav2)) +
              (1 - ∑ j ∈ S, risPartitionMinAlpha sampleSectionVChannel mStar j
                sampleSectionVNakagamiFactor (10 ^ 6)
                (nodeReliability sampleUavNetwork (Sum.inr j)))) := by
          refine mul_le_mul_of_nonneg_left (by linarith) hd2_nn
  have hpart_opt := alternatingStep_partition_optimal sampleSectionVChannel sampleUavNetwork mStar
    S sampleSectionVNakagamiFactor (10 ^ 6) h2_mem hpos_ris hsum_min_le hmax_gain
  have hrel_mem : sampleSectionVRelaxedX ∈
      relaxedPositionSet sampleSectionVSinrVec sampleSectionVReqVec 2 := by
    rw [mem_relaxedPositionSet_iff]
    refine ⟨sampleSectionVRelaxedX_box, sampleSectionVRelaxedX_sum, fun k ↦ ?_⟩
    have hsum2 : ∑ i : Fin 40,
        sampleSectionVRelaxedX i * sampleSectionVSinrVec k i = 7 / 5 := by
      have hpt : ∀ i : Fin 40, sampleSectionVRelaxedX i * sampleSectionVSinrVec k i =
          (if i.val = 0 then 4 / 5 else 0) + (if i.val = 1 then 3 / 5 else 0) := fun i ↦ by
        fin_cases k
        · dsimp only [sampleSectionVRelaxedX, sampleSectionVSinrVec]
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases h1 : i.val = 1
            · simp [h1]
            · simp [h0, h1]
        · dsimp only [sampleSectionVRelaxedX, sampleSectionVSinrVec]
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases h1 : i.val = 1
            · simp [h1]
            · simp [h0, h1]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hite : ∀ idx : Fin 40, ∀ c : ℝ,
          (∑ i : Fin 40, if i.val = idx.val then c else 0) = c := fun idx c ↦ by
        have hidx : ∀ i : Fin 40,
            (if i.val = idx.val then c else 0) = if i = idx then c else 0 := fun i ↦ by
          simp [Fin.ext_iff]
        simp_rw [hidx]
        simp
      rw [hite ⟨0, by decide⟩, hite ⟨1, by decide⟩]
      norm_num
    rw [hsum2]
    fin_cases k <;> simp [sampleSectionVReqVec] <;> norm_num
  have hpos_grid : ∀ k ∈ S,
      ∃ i : Fin 40, roundTopK sampleSectionVRelaxedX S.card i = 1 ∧
        sampleSectionVJointSchedule.uavPos k = sampleSectionVGridPts i ∧
        sampleSectionVJointSchedule.uavPos k 2 = 200 := by
    have hSJ : S.card ≤ 40 := hbud.2.2.1.trans (by simp)
    have hgrid := alternatingStep_uavPos_mem_roundTopK sampleSectionVChannel sampleUavNetwork w hw
      Finset.univ svCand_nonempty sampleSectionVNakagamiFactor (10 ^ 6) uav2
      sampleSectionVGridPts sampleSectionVRelaxedX sampleSectionVUavPos hSJ
    intro k hk
    obtain ⟨i, hi_round, hi_pos⟩ := hgrid k hk
    have hpos_eq : sampleSectionVJointSchedule.uavPos k = sampleSectionVGridPts i := hi_pos
    refine ⟨i, hi_round, hpos_eq, ?_⟩
    rw [hpos_eq]
    simp [sampleSectionVGridPts]
  have hgrid_ne_ris : ∀ i : Fin 40, sampleSectionVGridPts i ≠ sampleSectionVRisPos := by
    intro i heq
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
    simp [sampleSectionVGridPts, sampleSectionVRisPos] at h2
  have hgrid_ne_ue : ∀ (m : Fin sampleSectionVChannel.numUes) (i : Fin 40),
      sampleSectionVGridPts i ≠ sampleSectionVUePos m := by
    intro m i heq
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
    have hm' : m.1 < 2 := by simpa using m.2
    rcases (by omega : m.1 = 0 ∨ m.1 = 1) with hm0 | hm1
    · have hm_eq : m = ⟨0, by decide⟩ := Fin.ext hm0
      rw [hm_eq] at h2; simp [sampleSectionVGridPts, sampleSectionVUePos] at h2
    · have hm_eq : m = ⟨1, by decide⟩ := Fin.ext hm1
      rw [hm_eq] at h2; simp [sampleSectionVGridPts, sampleSectionVUePos] at h2
  have hbase_ne_ris : ∀ k : Fin sampleSectionVChannel.numUavs,
      sampleSectionVUavPos k ≠ sampleSectionVRisPos := by
    intro k heq
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
    have hk' : k.1 < 3 := by simpa using k.2
    rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) with hk0 | hk1 | hk2
    · have hk_eq : k = ⟨0, by decide⟩ := Fin.ext hk0
      rw [hk_eq] at h2; simp [sampleSectionVUavPos, sampleSectionVRisPos] at h2
    · have hk_eq : k = ⟨1, by decide⟩ := Fin.ext hk1
      rw [hk_eq] at h2; simp [sampleSectionVUavPos, sampleSectionVRisPos] at h2
    · have hk_eq : k = ⟨2, by decide⟩ := Fin.ext hk2
      rw [hk_eq] at h2; simp [sampleSectionVUavPos, sampleSectionVRisPos] at h2
  have hbase_ne_ue :
      ∀ (m : Fin sampleSectionVChannel.numUes) (k : Fin sampleSectionVChannel.numUavs),
        sampleSectionVUavPos k ≠ sampleSectionVUePos m := by
    intro m k heq
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) heq
    have huav : (sampleSectionVUavPos k).ofLp 2 = 200 := by
      have hk' : k.1 < 3 := by simpa using k.2
      rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) with hk0 | hk1 | hk2
      · have hk_eq : k = ⟨0, by decide⟩ := Fin.ext hk0
        rw [hk_eq]; simp [sampleSectionVUavPos]
      · have hk_eq : k = ⟨1, by decide⟩ := Fin.ext hk1
        rw [hk_eq]; simp [sampleSectionVUavPos]
      · have hk_eq : k = ⟨2, by decide⟩ := Fin.ext hk2
        rw [hk_eq]; simp [sampleSectionVUavPos]
    have hm' : m.1 < 2 := by simpa using m.2
    rcases (by omega : m.1 = 0 ∨ m.1 = 1) with hm0 | hm1
    · have hm_eq : m = ⟨0, by decide⟩ := Fin.ext hm0
      rw [hm_eq, huav] at h2; simp [sampleSectionVUePos] at h2
    · have hm_eq : m = ⟨1, by decide⟩ := Fin.ext hm1
      rw [hm_eq, huav] at h2; simp [sampleSectionVUePos] at h2
  have hsinr_pos : ∀ k ∈ S,
      nodeReliability sampleUavNetwork (Sum.inr k) * (10 ^ 6) ≤
        expectedSinr
          (channelAtUavPos sampleSectionVChannel
            (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9)
            sampleSectionVUePos sampleSectionVRisPos sampleSectionVJointSchedule.uavPos)
          mStar k sampleSectionVNakagamiFactor (sampleSectionVJointSchedule.alpha k) := by
    intro k hk
    by_cases hk2 : k = uav2
    · rw [hk2]
      obtain ⟨i, hi_round, hi_pos, _⟩ := hpos_grid uav2 (hk2 ▸ hk)
      have hi_lt2 : i.1 < 2 := by
        by_contra hge2
        have hxi : sampleSectionVRelaxedX i ≤ 2 / 5 := by
          dsimp only [sampleSectionVRelaxedX]
          split_ifs with h0 h1 h2 <;> [omega; omega; norm_num; norm_num]
        have hanti := antitone_comp_topKSortPerm sampleSectionVRelaxedX
        have hlt_perm : ∀ j : Fin 40, j.1 < 2 →
            ((topKSortPerm sampleSectionVRelaxedX).symm j).val <
              ((topKSortPerm sampleSectionVRelaxedX).symm i).val := by
          intro j hj2
          by_contra hle_perm
          have hle_x := hanti (Nat.not_lt.mp hle_perm)
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle_x
          have hxj : 3 / 5 ≤ sampleSectionVRelaxedX j := by
            dsimp only [sampleSectionVRelaxedX]
            split_ifs with h0 h1 h2 <;> [norm_num; norm_num; omega; omega]
          linarith
        have h0lt := hlt_perm ⟨0, by decide⟩ (by decide)
        have h1lt := hlt_perm ⟨1, by decide⟩ (by decide)
        have hne01 : ((topKSortPerm sampleSectionVRelaxedX).symm ⟨0, by decide⟩).val ≠
            ((topKSortPerm sampleSectionVRelaxedX).symm ⟨1, by decide⟩).val := by
          intro heq
          have hfin := (topKSortPerm sampleSectionVRelaxedX).symm.injective (Fin.ext heq)
          simp at hfin
        have hi_round_lt : ((topKSortPerm sampleSectionVRelaxedX).symm i).val < S.card := by
          rw [roundTopK_apply] at hi_round
          split_ifs at hi_round with hlt
          · exact hlt
          · norm_num at hi_round
        have hS2 : S.card ≤ 2 := hbud.2.2.1
        omega
      let C' := channelAtUavPos sampleSectionVChannel
        (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9)
        sampleSectionVUePos sampleSectionVRisPos sampleSectionVJointSchedule.uavPos
      have halpha1 : sampleSectionVJointSchedule.alpha uav2 = 1 := by
        change closedFormPartition sampleSectionVChannel mStar S
          sampleSectionVNakagamiFactor (10 ^ 6)
          (fun j ↦ nodeReliability sampleUavNetwork (Sum.inr j)) uav2 uav2 = 1
        rw [closedFormPartition_self _ _ _ _ _ _ (hk2 ▸ hk)]
        have hrest0 : ∑ j ∈ S.erase uav2,
            risPartitionMinAlpha sampleSectionVChannel mStar j sampleSectionVNakagamiFactor
              (10 ^ 6) (nodeReliability sampleUavNetwork (Sum.inr j)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hmin_zero_ne2 j (Finset.ne_of_mem_erase hj)
        rw [hrest0, sub_zero]
      have hris_ge : (1 / 660000 : ℝ) ≤ C'.risUavPathLoss uav2 := by
        change (1 / 660000 : ℝ) ≤
          distancePathLoss (1 / 100) sampleSectionVRisPos
            (sampleSectionVJointSchedule.uavPos uav2)
        rw [hi_pos, distancePathLoss_eq_div_sum_sq, Fin.sum_univ_three]
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1
        · have hi_eq : i = ⟨0, by decide⟩ := Fin.ext hi0
          rw [hi_eq]; simp [sampleSectionVRisPos, sampleSectionVGridPts]; norm_num
        · have hi_eq : i = ⟨1, by decide⟩ := Fin.ext hi1
          rw [hi_eq]; simp [sampleSectionVRisPos, sampleSectionVGridPts]; norm_num
      have hdir_le : ∀ m' : Fin C'.numUes,
          C'.directPathLoss m' uav2 ≤ 1 / 4000000000000000 := by
        intro m'
        change (1 / 10 ^ 9 : ℝ) *
            distancePathLoss (1 / 100) (sampleSectionVUePos m')
              (sampleSectionVJointSchedule.uavPos uav2) ≤ 1 / 4000000000000000
        rw [hi_pos, distancePathLoss_eq_div_sum_sq, Fin.sum_univ_three]
        have hm' : m'.1 < 2 := m'.2
        rcases (by omega : m'.1 = 0 ∨ m'.1 = 1) with hm0 | hm1 <;>
          rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1
        · rw [show (m' : Fin 2) = ⟨0, by decide⟩ from Fin.ext hm0,
              show i = ⟨0, by decide⟩ from Fin.ext hi0]
          simp [sampleSectionVUePos, sampleSectionVGridPts]; norm_num
        · rw [show (m' : Fin 2) = ⟨0, by decide⟩ from Fin.ext hm0,
              show i = ⟨1, by decide⟩ from Fin.ext hi1]
          simp [sampleSectionVUePos, sampleSectionVGridPts]; norm_num
        · rw [show (m' : Fin 2) = ⟨1, by decide⟩ from Fin.ext hm1,
              show i = ⟨0, by decide⟩ from Fin.ext hi0]
          simp [sampleSectionVUePos, sampleSectionVGridPts]; norm_num
        · rw [show (m' : Fin 2) = ⟨1, by decide⟩ from Fin.ext hm1,
              show i = ⟨1, by decide⟩ from Fin.ext hi1]
          simp [sampleSectionVUePos, sampleSectionVGridPts]; norm_num
      have hI'_le : interferencePower C' mStar uav2 ≤ 1 / 20000000000000000 := by
        let m' : Fin C'.numUes := mStar
        let k' : Fin C'.numUavs := uav2
        change interferencePower C' m' k' ≤ 1 / 20000000000000000
        have hnumUes' : C'.numUes = 2 := rfl
        let u0 : Fin C'.numUes := ⟨0, by omega⟩
        let u1 : Fin C'.numUes := ⟨1, by omega⟩
        have h0 := hdir_le u0
        have h1 := hdir_le u1
        have h0nn := C'.directPathLoss_nonneg u0 uav2
        have h1nn := C'.directPathLoss_nonneg u1 uav2
        have huniv : (Finset.univ : Finset (Fin C'.numUes)) = {u0, u1} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
            Fin.ext_iff, u0, u1]
          have hx : x.1 < 2 := x.2
          omega
        have hu01 : u0 ≠ u1 := by simp [u0, u1]
        rw [interferencePower_def, huniv, Finset.sum_pair hu01]
        have hpow : C'.transmitPower = 1 / 5 := rfl
        rw [hpow]
        have hm : m'.1 < 2 := m'.2
        rcases (by omega : m'.1 = 0 ∨ m'.1 = 1) with hm0 | hm1
        · have hmeq : m' = u0 := Fin.ext hm0
          rw [hmeq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hu01.symm)]
          linarith
        · have hmeq : m' = u1 := Fin.ext hm1
          rw [hmeq, ite_eq_right_iff.mpr (fun h ↦ absurd h hu01),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          linarith
      let m' : Fin C'.numUes := mStar
      let k' : Fin C'.numUavs := uav2
      change nodeReliability sampleUavNetwork (Sum.inr uav2) * (10 ^ 6) ≤
        expectedSinr C' m' k' sampleSectionVNakagamiFactor
          (sampleSectionVJointSchedule.alpha uav2)
      rw [expectedSinr_eq_directBase_add_quadCoeff, halpha1, one_pow, mul_one, sinrQuadCoeff_def]
      have hR2 : nodeReliability sampleUavNetwork (Sum.inr uav2) ≤ 7 / 5 :=
        sampleUavNetwork_reliability_uav2_le
      have hz_gt := sampleSectionVNakagamiFactor_gt
      have hue : C'.ueRisPathLoss mStar = 1 / 1512400 :=
        sampleSectionVChannel_ueRisPathLoss_eq mStar
      have hpow : C'.transmitPower = 1 / 5 := rfl
      have hnoise : C'.noisePower = 1 / 10 ^ 15 := rfl
      have hnel : (C'.numRisElements : ℝ) = 100 := by
        change ((100 : ℕ) : ℝ) = 100; norm_num
      have hden_pos : 0 < interferencePower C' mStar uav2 + C'.noisePower :=
        interferencePlusNoise_pos C' mStar uav2
      have hnum_gt : (1 / 5 : ℝ) * ((1 / 1512400) * (1 / 660000) * 100 ^ 2 * (4 / 5)) <
          C'.transmitPower *
            (C'.ueRisPathLoss mStar * C'.risUavPathLoss uav2 *
              (C'.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor) := by
        rw [hpow, hue, hnel]
        have hprod_le : (1 / 1512400 : ℝ) * (1 / 660000) * 100 ^ 2 * (4 / 5) <
            (1 / 1512400) * C'.risUavPathLoss uav2 * 100 ^ 2 * sampleSectionVNakagamiFactor := by
          nlinarith
        linarith
      have hden_le : interferencePower C' mStar uav2 + C'.noisePower ≤
          1 / 20000000000000000 + 1 / 10 ^ 15 := by
        rw [hnoise]; linarith
      have hlhs : nodeReliability sampleUavNetwork (Sum.inr uav2) * (10 ^ 6 : ℝ) ≤
          (7 / 5 : ℝ) * 10 ^ 6 := by nlinarith
      have hdiv_gt : (7 / 5 : ℝ) * 10 ^ 6 <
          C'.transmitPower *
            (C'.ueRisPathLoss mStar * C'.risUavPathLoss uav2 *
              (C'.numRisElements : ℝ) ^ 2 * sampleSectionVNakagamiFactor) /
            (interferencePower C' mStar uav2 + C'.noisePower) := by
        rw [lt_div_iff₀ hden_pos]
        nlinarith
      linarith [sinrDirectBase_nonneg C' mStar uav2]
    · have hRk : nodeReliability sampleUavNetwork (Sum.inr k) = 0 := by
        have hk_lt : k.1 < 3 := by simpa using k.2
        have hk012 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
        rcases hk012 with hk0 | hk1 | hk2'
        · rw [show k = uav0 from Fin.ext hk0]; exact sampleUavNetwork_reliability_uav0_eq_zero
        · rw [show k = uav1 from Fin.ext hk1]; exact sampleUavNetwork_reliability_uav1_eq_zero
        · exact absurd (Fin.ext hk2') hk2
      rw [hRk, zero_mul]
      exact expectedSinr_nonneg _ _ _ sampleSectionVNakagamiFactor_pos.le _
  have hjoint := alternatingStep_isJointFeasible sampleSectionVChannel sampleUavNetwork w hw
    Finset.univ svCand_nonempty (by simp)
    (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9)
    sampleSectionVUePos sampleSectionVRisPos sampleSectionVNakagamiFactor (10 ^ 6)
    h2_mem hpos_ris hsum_min_le sampleSectionVGridPts sampleSectionVRelaxedX sampleSectionVUavPos
    hgrid_ne_ris hgrid_ne_ue hbase_ne_ris hbase_ne_ue hsinr_pos
  exact ⟨sampleSectionVNakagamiFactor_pos, sampleSectionVNakagamiFactor_lt_one,
    sampleUavNetwork_algebraicConnectivity_pos, sampleUavNetwork_reliability_uav2_pos,
    ⟨hbud.2.1, hbud.2.2.1, hbud.2.2.2, h2_mem, hlen2⟩,
    hpart_opt, hrel_mem, hpos_grid, hjoint⟩

end SectionVWitness

end Papers.arxiv_2606_11523
