module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang,
   "Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked
   Beamforming", arXiv:2607.11781 (v1), https://arxiv.org/abs/2607.11781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11781.DisjointVR

/-!
# Fast-Stage Complexity Analysis (Equation (14)) and Intended-Domain Non-Vacuity

This module formalizes **Section III-D** ("Complexity", Equation (14)) of Changhao He and
Xiaojuan Zhang, *"Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and
Masked Beamforming"* (`arXiv:2607.11781v1`), together with a joint intended-domain non-vacuity
verification on a concrete multi-user near-field XL-MIMO AGV fleet with triple-role container and
AGV-body NLoS scattering, inter-AGV VR blocking, positive-definite masked WMMSE covariance, and
strictly positive globally optimal disjoint-VR sum-rate.

## Main declarations

- `activeAntennaCount`, `activeAntennaCount_le`: active antenna count `M_k = |ℐ_k| ≤ L_k^{max} M_s`
  (Section III-D, line 362).
- `maxActiveAntennas`, `fastStageComplexity`, `fastStageComplexity_le`,
  `fastStageComplexity_le_cubic`: fast-stage operation count
  `T ∑_k (M_k^3 + K M_k^2 + T_μ M_k) = O(T K M_a^3)` (Equation (14)).
- `perUserCubicReduction_eq`, `perUserCubicReduction_le`: per-user cubic complexity reduction
  factor `(S / L_k^{max})^3` comparing full-array and masked WMMSE.
- `nonvacuity_intended_domain_xlmimo`: joint intended-domain non-vacuity witness exercising all
  channel, triple-role NLoS/blocking, association, masked WMMSE, and Proposition 1 hypotheses.
-/

public section

namespace Papers.arxiv_2607_11781

open scoped Real InnerProductSpace ComplexConjugate Matrix ComplexOrder
open Finset

/-! ## Section III-D: Complexity Analysis (Equation (14)) -/

/-- Number of active antennas `M_k = |ℐ_k|` for AGV `k` (Section III-D, line 362). -/
noncomputable def activeAntennaCount {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K) : ℕ :=
  (activeAntennaSupport (M_s := M_s) A δ k).card

theorem activeAntennaCount_def {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K) :
    activeAntennaCount (M_s := M_s) A δ k = (activeAntennaSupport (M_s := M_s) A δ k).card :=
  by rfl

/-- Under binary association `A` and binary VR indicators `δ`, if AGV `k` satisfies the per-user
sub-array budget `∑_s A_{s,k} ≤ L_k^{max}`, then `|𝒜_k| ≤ L_k^{max}` and the number of active
antennas satisfies `M_k = |ℐ_k| ≤ L_k^{max} M_s` (Section III-D, line 362). -/
theorem activeAntennaCount_le {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hA : IsBinaryIndicator A) (hδ : IsBinaryIndicator δ)
    (k : Fin K) (L_max_k : ℕ)
    (hbudget : (∑ s : Fin S, A s k) ≤ (L_max_k : ℝ)) :
    activeAntennaCount (M_s := M_s) A δ k ≤ L_max_k * M_s := by
  rw [activeAntennaCount_def, card_activeAntennaSupport]
  apply Nat.mul_le_mul_right M_s
  have hcard : ((effectiveActiveSet A δ k).card : ℝ) ≤ ∑ s : Fin S, A s k := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    calc
      (∑ s ∈ effectiveActiveSet A δ k, (1 : ℝ))
        = ∑ s ∈ effectiveActiveSet A δ k, A s k := by
          apply Finset.sum_congr rfl
          intro s hs
          exact ((mem_effectiveActiveSet_iff_of_binary hA hδ k s).mp hs).1.symm
      _ ≤ ∑ s : Fin S, A s k :=
          Finset.sum_le_univ_sum_of_nonneg fun s => hA.nonneg s k
  exact Nat.cast_le.mp (hcard.trans hbudget)

/-- Maximum active antenna count `M_a = max_k M_k` across the `K` AGVs (Equation (14),
line 367). -/
def maxActiveAntennas {K : ℕ} (M_k : Fin K → ℕ) : ℕ :=
  univ.sup M_k

theorem le_maxActiveAntennas {K : ℕ} (M_k : Fin K → ℕ) (k : Fin K) :
    M_k k ≤ maxActiveAntennas M_k :=
  Finset.le_sup (f := M_k) (mem_univ k)

/-- **Equation (14)** (`\label{eq:complexity}`): Fast-stage per-slot operation count
`T ∑_{k=1}^K (M_k^3 + K M_k^2 + T_μ M_k)` for `T` WMMSE iterations and `T_μ` bisection steps. -/
def fastStageComplexity {K : ℕ} (T T_μ : ℕ) (M_k : Fin K → ℕ) : ℕ :=
  T * ∑ k : Fin K, (M_k k ^ 3 + K * M_k k ^ 2 + T_μ * M_k k)

theorem fastStageComplexity_def {K : ℕ} (T T_μ : ℕ) (M_k : Fin K → ℕ) :
    fastStageComplexity T T_μ M_k =
      T * ∑ k : Fin K, (M_k k ^ 3 + K * M_k k ^ 2 + T_μ * M_k k) :=
  by rfl

/-- **Equation (14)** dominance bound: if `M_k ≤ M_a` for every user `k`, then
`T ∑_k (M_k^3 + K M_k^2 + T_μ M_k) ≤ T K (M_a^3 + K M_a^2 + T_μ M_a)`. -/
theorem fastStageComplexity_le {K : ℕ} (T T_μ : ℕ) (M_k : Fin K → ℕ) (M_a : ℕ)
    (hMa : ∀ k : Fin K, M_k k ≤ M_a) :
    fastStageComplexity T T_μ M_k ≤ T * (K * (M_a ^ 3 + K * M_a ^ 2 + T_μ * M_a)) := by
  rw [fastStageComplexity_def]
  apply Nat.mul_le_mul_left T
  calc
    (∑ k : Fin K, (M_k k ^ 3 + K * M_k k ^ 2 + T_μ * M_k k))
      ≤ ∑ _k : Fin K, (M_a ^ 3 + K * M_a ^ 2 + T_μ * M_a) := by
        apply Finset.sum_le_sum
        intro k _
        have hk := hMa k
        have h3 : M_k k ^ 3 ≤ M_a ^ 3 := Nat.pow_le_pow_left hk 3
        have h2 : K * M_k k ^ 2 ≤ K * M_a ^ 2 :=
          Nat.mul_le_mul_left K (Nat.pow_le_pow_left hk 2)
        have h1 : T_μ * M_k k ≤ T_μ * M_a := Nat.mul_le_mul_left T_μ hk
        omega
    _ = K * (M_a ^ 3 + K * M_a ^ 2 + T_μ * M_a) := by
        simp

/-- Cubic scaling bound of **Equation (14)**: in the XL-MIMO regime `K ≤ M_a` and `T_μ ≤ M_a^2`
with `M_a = max_k M_k`, the fast-stage operation count satisfies
`T ∑_k (M_k^3 + K M_k^2 + T_μ M_k) ≤ 3 T K M_a^3`, i.e., `O(T K M_a^3)`. -/
theorem fastStageComplexity_le_cubic {K : ℕ} (T T_μ : ℕ) (M_k : Fin K → ℕ)
    (hK : K ≤ maxActiveAntennas M_k) (hTμ : T_μ ≤ maxActiveAntennas M_k ^ 2) :
    fastStageComplexity T T_μ M_k ≤ 3 * (T * K * maxActiveAntennas M_k ^ 3) := by
  set M_a := maxActiveAntennas M_k
  have h1 := fastStageComplexity_le T T_μ M_k M_a (le_maxActiveAntennas M_k)
  have hterm2 : K * M_a ^ 2 ≤ M_a ^ 3 := by
    calc
      K * M_a ^ 2 ≤ M_a * M_a ^ 2 := Nat.mul_le_mul_right (M_a ^ 2) hK
      _ = M_a ^ 3 := by ring
  have hterm3 : T_μ * M_a ≤ M_a ^ 3 := by
    calc
      T_μ * M_a ≤ M_a ^ 2 * M_a := Nat.mul_le_mul_right M_a hTμ
      _ = M_a ^ 3 := by ring
  have hsum : M_a ^ 3 + K * M_a ^ 2 + T_μ * M_a ≤ 3 * M_a ^ 3 := by omega
  calc
    fastStageComplexity T T_μ M_k
      ≤ T * (K * (M_a ^ 3 + K * M_a ^ 2 + T_μ * M_a)) := h1
    _ ≤ T * (K * (3 * M_a ^ 3)) :=
        Nat.mul_le_mul_left T (Nat.mul_le_mul_left K hsum)
    _ = 3 * (T * K * M_a ^ 3) := by ring

/-- Per-user cubic complexity reduction factor `(M / (L_k^{max} M_s))^3 = (S / L_k^{max})^3`
comparing full-array WMMSE (`M = S M_s`) against masked WMMSE (`M_a ≤ L_k^{max} M_s`,
Section III-D, line 367). -/
theorem perUserCubicReduction_eq (S M_s L_max : ℝ) (hMs : M_s ≠ 0) :
    ((S * M_s) / (L_max * M_s)) ^ 3 = (S / L_max) ^ 3 := by
  rw [mul_div_mul_right S L_max hMs]

/-- Whenever `0 < M_a ≤ L_max * M_s` (and `S ≥ 0`, `M_s > 0`, `L_max > 0`), the actual per-user
cubic speedup `(M / M_a)^3` is at least `(S / L_max)^3` (Section III-D, line 367). -/
theorem perUserCubicReduction_le {S M_s L_max M_a : ℝ}
    (hS : 0 ≤ S) (hMs : 0 < M_s) (hL : 0 < L_max)
    (hMa_pos : 0 < M_a) (hMa_le : M_a ≤ L_max * M_s) :
    (S / L_max) ^ 3 ≤ ((S * M_s) / M_a) ^ 3 := by
  rw [← perUserCubicReduction_eq S M_s L_max hMs.ne']
  have hdiv : (S * M_s) / (L_max * M_s) ≤ (S * M_s) / M_a :=
    div_le_div_of_nonneg_left (mul_nonneg hS hMs.le) hMa_pos hMa_le
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg hS hMs.le) (mul_pos hL hMs).le) hdiv 3

/-! ## Intended-Domain Non-Vacuity Verification -/

/-- Concrete static container-only visibility indicator `δ_C` for a `K = 2` AGV, `S = 4` sub-array
smart-port canyon scenario: AGV 0 is in container lane 0 facing sub-arrays `{0, 1}` (with
sub-array `1` line-of-sight before AGV blocking), and AGV 1 is in container lane 1 facing
sub-array `2`. -/
def exampleContainerVR (k : Fin 2) (s : Fin 4) : ℝ :=
  if (k.val = 0 ∧ s.val = 0) ∨ (k.val = 0 ∧ s.val = 1) ∨ (k.val = 1 ∧ s.val = 2) then 1 else 0

/-- Concrete inter-AGV blocking indicator `b k s j`: AGV 1 blocks sub-array 1 for AGV 0
(`b 0 1 1 = 1`), leaving AGV 0 with coupled visibility region `𝒱_0 = {0}` and AGV 1 with
`𝒱_1 = {2}`. -/
def exampleBlocking (k : Fin 2) (s : Fin 4) (j : Fin 2) : ℝ :=
  if k.val = 0 ∧ s.val = 1 ∧ j.val = 1 then 1 else 0

/-- Concrete slow-stage sub-array association matrix `A : Fin 4 → Fin 2 → ℝ`: sub-array 0 is
assigned to AGV 0 (`A 0 0 = 1`) and sub-array 2 is assigned to AGV 1 (`A 2 1 = 1`). -/
def exampleAssociation (s : Fin 4) (k : Fin 2) : ℝ :=
  if (s.val = 0 ∧ k.val = 0) ∨ (s.val = 2 ∧ k.val = 1) then 1 else 0

/-- Concrete 3D antenna positions `u_s : Fin 4 → Fin 2 → ℝ³` for `S = 4` sub-arrays of `M_s = 2`
elements mounted at height `20` m. -/
noncomputable def exampleAntennaPos (s : Fin 4) (m : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(10 * (s.val : ℝ) + (m.val : ℝ)), 0, 20]

/-- Concrete 3D AGV positions `p : Fin 2 → ℝ³` in the smart-port container lanes. -/
noncomputable def exampleAGVPos (k : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(20 * (k.val : ℝ)), 15, 0]

/-- Concrete triple-role NLoS sub-array channel (Equation (4)) with one nontrivial static
container reflection path (`g_C = 1/4`) and one nontrivial dynamic AGV-body scattering path from
each neighboring AGV (`g_A = 1/4`). -/
noncomputable def exampleTripleRoleNLoS (k : Fin 2) (s : Fin 4) : EuclideanSpace ℂ (Fin 2) :=
  tripleRoleNLoS (exampleAntennaPos s) (exampleAntennaPos s 0) 1 k
    1 (fun _ => (1 / 4 : ℂ)) (fun _ => !₂[(10 * (s.val : ℝ)), 10, 12])
    (fun _ => 1) (fun _ _ => (1 / 4 : ℂ)) (fun j _ => exampleAGVPos j)

/-- Concrete near-field Rician sub-array channels `h_{k,s} ∈ ℂ^2` constructed from the near-field
steering vector (Equation (3)), triple-role NLoS model (Equation (4)), and Rician model
(Equation (2)) with unit path gain `β_{k,s} = 1` and Rician factor `κ_{k,s} = 3`. -/
noncomputable def exampleSubarrayChannels (k : Fin 2) (s : Fin 4) :
    EuclideanSpace ℂ (Fin 2) :=
  ricianSubarrayChannel 1 3
    (nearFieldSteeringVec (exampleAntennaPos s) (exampleAntennaPos s 0) 1 (exampleAGVPos k))
    (exampleTripleRoleNLoS k s)

theorem isBinaryIndicator_exampleContainerVR : IsBinaryIndicator exampleContainerVR := by
  rw [isBinaryIndicator_iff]
  intro k s
  unfold exampleContainerVR
  split_ifs <;> simp

theorem isBinary_exampleBlocking (k : Fin 2) (s : Fin 4) (j : Fin 2) :
    exampleBlocking k s j = 0 ∨ exampleBlocking k s j = 1 := by
  unfold exampleBlocking
  split_ifs <;> simp

private theorem univ_erase_fin2_zero : (univ.erase (0 : Fin 2)) = {1} := by decide
private theorem univ_erase_fin2_one : (univ.erase (1 : Fin 2)) = {0} := by decide

theorem exampleCoupledVR_eval (k : Fin 2) (s : Fin 4) :
    coupledVRIndicator exampleContainerVR exampleBlocking k s =
      if (k.val = 0 ∧ s.val = 0) ∨ (k.val = 1 ∧ s.val = 2) then 1 else 0 := by
  rw [coupledVRIndicator_def]
  fin_cases k <;> fin_cases s <;>
    simp [univ_erase_fin2_zero, univ_erase_fin2_one,
      exampleContainerVR, exampleBlocking]

private theorem exampleTripleRoleNLoS_apply_zero (k : Fin 2) (s : Fin 4) :
    exampleTripleRoleNLoS k s 0 = (1 / 2 : ℂ) := by
  unfold exampleTripleRoleNLoS
  rw [tripleRoleNLoS_def, containerNLoS_def, agvScatteringNLoS_def]
  have href : ∀ p : EuclideanSpace ℝ (Fin 3),
      nearFieldSteeringVec (exampleAntennaPos s) (exampleAntennaPos s 0) 1 p 0 = 1 :=
    fun p => nearFieldSteeringVec_apply_of_eq_ref _ _ _ p rfl
  fin_cases k
  · simp [univ_erase_fin2_zero, href]
    norm_num
  · simp [univ_erase_fin2_one, href]
    norm_num

private theorem exampleSubarrayChannels_apply_zero_ne_zero (k : Fin 2) (s : Fin 4) :
    exampleSubarrayChannels k s 0 ≠ 0 := by
  unfold exampleSubarrayChannels
  rw [ricianSubarrayChannel_apply,
    nearFieldSteeringVec_apply_of_eq_ref _ _ _ _ rfl,
    exampleTripleRoleNLoS_apply_zero]
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.zero_re, mul_one, one_mul, Real.sqrt_one, Complex.ofReal_one,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have h1 : (0 : ℝ) < √((3 : ℝ) / (3 + 1)) := Real.sqrt_pos.mpr (by norm_num)
  have h2 : (0 : ℝ) < √((1 : ℝ) / (3 + 1)) * (1 / 2 : ℂ).re := by
    have hre_half : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    rw [hre_half]
    positivity
  linarith

/-- Joint intended-domain non-vacuity theorem: the concrete 2-AGV, 4-sub-array, 2-element
near-field XL-MIMO configuration with nontrivial triple-role container/AGV NLoS scattering
(Equation (4)), inter-AGV blocking (Equation (5)), and near-field Rician channels
(Equations (2)–(3)) jointly satisfies:
1. all slow-stage association constraints (`IsFeasibleAssociation`, Equation (9)) with
   `N_s^{max} = 1` and `L_k^{max} = 1`,
2. pairwise disjointness (`PairwiseDisjointActiveSets`) and mutual invisibility
   (`MutuallyInvisibleActiveSets`) of the effective active sets (hypotheses of **Proposition 1**),
3. positive definiteness of the WMMSE covariance matrix (`posDef_wmmseCovarianceMatrix`) and exact
   VR-support invariance of the matrix-inverted Equation (12) masked WMMSE update,
4. vanishing multi-user interference and global total-power-budget optimality under
   **Proposition 1** (`prop_disjoint`) with `P_{tot} = 2`, `σ^2 = 1`, and strictly positive
   achievable rates `0 < R_k` for every AGV. -/
theorem nonvacuity_intended_domain_xlmimo :
    let δ := coupledVRIndicator exampleContainerVR exampleBlocking
    let h := aggregateChannel δ exampleSubarrayChannels
    let α : Fin 2 → ℝ := fun _ => 1
    let p : Fin 2 → ℝ := fun _ => 1
    let w := maskedMRTBeamformer exampleAssociation δ h p
    let u : Fin 2 → ℂ := wmmseReceiver h w 1
    let ω : Fin 2 → ℝ := wmmseWeight α h w 1
    IsFeasibleAssociation exampleAssociation δ (fun _ => 1) (fun _ => 1) ∧
    PairwiseDisjointActiveSets exampleAssociation δ ∧
    MutuallyInvisibleActiveSets exampleAssociation δ ∧
    (wmmseCovarianceMatrix ω u h 1).PosDef ∧
    IsMaskedBeamformer exampleAssociation δ (maskedWMMSEUpdate exampleAssociation δ ω u h 1) ∧
    IsMaskedBeamformer exampleAssociation δ w ∧
    SatisfiesPowerBudget w 2 ∧
    (∀ k j : Fin 2, j ≠ k → ⟪h k, w j⟫_ℂ = 0) ∧
    (∀ k : Fin 2, 0 < achievableRate h w 1 k) ∧
    (∃ p_opt : Fin 2 → ℝ,
      (∀ k, 0 ≤ p_opt k) ∧
      (∑ k : Fin 2, p_opt k) ≤ 2 ∧
      let w_opt := maskedMRTBeamformer exampleAssociation δ h p_opt
      IsMaskedBeamformer exampleAssociation δ w_opt ∧
      SatisfiesPowerBudget w_opt 2 ∧
      (∀ w' : Fin 2 → EuclideanSpace ℂ (Fin 4 × Fin 2),
        IsMaskedBeamformer exampleAssociation δ w' → SatisfiesPowerBudget w' 2 →
        pfWeightedSumRate α h w' 1 ≤ pfWeightedSumRate α h w_opt 1) ∧
      0 < pfWeightedSumRate α h w_opt 1) := by
  intro δ h α p w u ω
  have hAbin : IsBinaryIndicator exampleAssociation := by
    rw [isBinaryIndicator_iff]
    intro s k
    unfold exampleAssociation
    split_ifs <;> simp
  have hδbin : IsBinaryIndicator δ :=
    isBinaryIndicator_coupledVRIndicator isBinaryIndicator_exampleContainerVR
      isBinary_exampleBlocking
  have hfeas : IsFeasibleAssociation exampleAssociation δ (fun _ => 1) (fun _ => 1) := by
    rw [isFeasibleAssociation_iff]
    refine ⟨hAbin, ?_, ?_, ?_⟩
    · intro s k
      change exampleAssociation s k ≤ coupledVRIndicator exampleContainerVR exampleBlocking k s
      rw [exampleCoupledVR_eval]
      fin_cases s <;> fin_cases k <;> simp [exampleAssociation]
    · intro s
      rw [Fin.sum_univ_two]
      fin_cases s <;> norm_num [exampleAssociation]
    · intro k
      rw [Fin.sum_univ_four]
      fin_cases k <;> norm_num [exampleAssociation]
  have hinv : MutuallyInvisibleActiveSets exampleAssociation δ := by
    rw [mutuallyInvisibleActiveSets_iff]
    intro k j hkj s hs
    rw [mem_effectiveActiveSet] at hs
    change coupledVRIndicator exampleContainerVR exampleBlocking k s = 0
    have hs' : exampleAssociation s j *
        coupledVRIndicator exampleContainerVR exampleBlocking j s = 1 := hs
    rw [exampleCoupledVR_eval] at hs' ⊢
    fin_cases k <;> fin_cases j <;> fin_cases s <;>
      simp_all [exampleAssociation]
  have hdisj : PairwiseDisjointActiveSets exampleAssociation δ :=
    pairwiseDisjointActiveSets_of_mutuallyInvisible hAbin hδbin hinv
  have hp : ∀ k : Fin 2, 0 ≤ p k := fun _ => by norm_num [p]
  have hα_pos : ∀ k : Fin 2, 0 < α k := fun _ => by norm_num [α]
  have hP_sum : (∑ k : Fin 2, p k) ≤ 2 := by simp [p]
  have hσ : (0 : ℝ) < 1 := by norm_num
  have hω_nn : ∀ k : Fin 2, 0 ≤ ω k := fun k => (wmmseWeight_pos hα_pos h w hσ k).le
  have hposdef : (wmmseCovarianceMatrix ω u h 1).PosDef :=
    posDef_wmmseCovarianceMatrix hω_nn u h hσ
  have hwmmse_mask := isMaskedBeamformer_maskedWMMSEUpdate exampleAssociation δ ω u h 1
  have hper := prop_disjoint_attains_per_user_bound hinv exampleSubarrayChannels
    (fun k => (hα_pos k).le) hp hP_sum hσ
  have hpos_rate : ∀ k : Fin 2, 0 < achievableRate h w 1 k := by
    intro k
    rw [hper.2.2.1 k, userInterferenceFreeRateBound_def]
    apply Real.logb_pos (by norm_num)
    have hnorm_pos : 0 < ‖maskVec exampleAssociation δ k (h k)‖ := by
      rw [norm_pos_iff]
      fin_cases k
      · intro hzero
        have heval : maskVec exampleAssociation δ 0 (h 0) (0, 0) = 0 :=
          congrFun (congrArg WithLp.ofLp hzero) (0, 0)
        have hmem0 : (0 : Fin 4) ∈ effectiveActiveSet exampleAssociation δ 0 := by
          rw [mem_effectiveActiveSet]
          change exampleAssociation 0 0 *
            coupledVRIndicator exampleContainerVR exampleBlocking 0 0 = 1
          rw [exampleCoupledVR_eval]
          norm_num [exampleAssociation]
        have hδ00 : δ 0 0 = 1 := by
          change coupledVRIndicator exampleContainerVR exampleBlocking 0 0 = 1
          rw [exampleCoupledVR_eval]
          norm_num
        dsimp only [h] at heval
        simp only [maskVec_apply, hmem0, ↓reduceIte, aggregateChannel_apply, hδ00,
          Complex.ofReal_one, one_mul] at heval
        exact exampleSubarrayChannels_apply_zero_ne_zero 0 0 heval
      · intro hzero
        have heval : maskVec exampleAssociation δ 1 (h 1) (2, 0) = 0 :=
          congrFun (congrArg WithLp.ofLp hzero) (2, 0)
        have hmem2 : (2 : Fin 4) ∈ effectiveActiveSet exampleAssociation δ 1 := by
          rw [mem_effectiveActiveSet]
          change exampleAssociation 2 1 *
            coupledVRIndicator exampleContainerVR exampleBlocking 1 2 = 1
          rw [exampleCoupledVR_eval]
          norm_num [exampleAssociation]
        have hδ12 : δ 1 2 = 1 := by
          change coupledVRIndicator exampleContainerVR exampleBlocking 1 2 = 1
          rw [exampleCoupledVR_eval]
          norm_num
        dsimp only [h] at heval
        simp only [maskVec_apply, hmem2, ↓reduceIte, aggregateChannel_apply, hδ12,
          Complex.ofReal_one, one_mul] at heval
        exact exampleSubarrayChannels_apply_zero_ne_zero 1 2 heval
    have hp1 : p k = 1 := rfl
    rw [hp1, mul_one, div_one]
    linarith [sq_pos_of_pos hnorm_pos]
  have hvan := (prop_disjoint_interference_vanishes hinv exampleSubarrayChannels hper.1).1
  have hpf_pos : 0 < pfWeightedSumRate α h w 1 := by
    rw [pfWeightedSumRate_def, Fin.sum_univ_two]
    have h0 := hpos_rate 0
    have h1 := hpos_rate 1
    simp only [α, one_mul]
    linarith
  have hprop := prop_disjoint hdisj hinv exampleSubarrayChannels hα_pos
    (by norm_num : (0 : ℝ) ≤ 2) hσ
  obtain ⟨p_opt, hp_opt_nn, hp_opt_sum, hw_opt_mask, hw_opt_pow, _, _, hw_opt_max⟩ := hprop.2.2
  refine ⟨hfeas, hdisj, hinv, hposdef, hwmmse_mask, hper.1, hper.2.1, hvan, hpos_rate,
    ⟨p_opt, hp_opt_nn, hp_opt_sum, hw_opt_mask, hw_opt_pow, hw_opt_max, ?_⟩⟩
  exact lt_of_lt_of_le hpf_pos (hw_opt_max w hper.1 hper.2.1)

end Papers.arxiv_2607_11781
