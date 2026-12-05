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

public import Papers.arxiv_2607_11781.ChannelModel
public import Papers.arxiv_2607_11781.SignalModel

/-!
# Two-Timescale VR-Aware Beamforming, Slow-Stage Association, and WMMSE Equivalence

This module formalizes **Section III**, **Section III-A**, and the receiver/weight and PF-refresh
parts of **Section III-B** (Equations (9), (10), (11), and (13)) of Changhao He and Xiaojuan
Zhang, *"Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked
Beamforming"* (`arXiv:2607.11781v1`).

The matrix-inverted masked WMMSE beamformer update (Equation (12)) and VR-constrained active
sub-block KKT optimality are formalized in `Papers.«arxiv-2607.11781».MaskedWMMSE`. Section III-C
(**Proposition 1** `\label{prop:disjoint}`) is formalized in
`Papers.«arxiv-2607.11781».DisjointVR`, and Section III-D (Equation (14)) together with
intended-domain non-vacuity are formalized in `Papers.«arxiv-2607.11781».Complexity`.

## Main declarations

- `pfWeight`, `pfWeightedSumRate`, `IsFeasibleAssociation`, `IsAssociationSupported`:
  proportional-fair (PF) weighted sum-rate objective `∑_{k=1}^K α_k R_k` and Equation (9)
  constraints.
- `slowStageUtility`, `slowStageObjective`: slow-stage binary linear program utility
  `U_{s,k} = β̄_{k,s} - γ ∑_{j ≠ k} δ̄_{j,s}` and total objective `∑_{s,k} U_{s,k} A_{s,k}`
  (Equation (10)).
- `effectiveActiveSet`, `activeAntennaSupport`, `maskVec`, `IsMaskedBeamformer`: effective active
  sub-array set `𝒜_k = {s : A_{s,k} δ_{k,s} = 1}`, active antenna support
  `ℐ_k = ⋃_{s ∈ 𝒜_k} ℳ_s`, and diagonal projection mask `D_k` (Section III-B).
- `wmmseReceiver`, `wmmseError`, `wmmseWeight`: fast-stage MMSE receiver `u_k`, MMSE error `e_k`,
  and PF-weighted MSE weight `ω_k = α_k / e_k` (Equation (11)), with the MMSE-SINR identity
  `wmmseError_eq_inv_one_add_sinr`, MMSE optimality `wmmseError_le_receiverMSE`, and exact
  WMMSE-to-PF-sum-rate equivalence `wmmseAuxObjective_min_le` /
  `wmmseAuxObjective_eq_pfWeightedSumRate`.
- `pfMeanRateUpdate`, `pfWeightUpdate`: slot-wise PF historical rate and weight refresh
  (Equation (13)).
-/

public section

namespace Papers.arxiv_2607_11781

open scoped Real InnerProductSpace ComplexConjugate
open Finset

/-! ## Section III & III-A: Two-Timescale Problem and Slow-Stage Association -/

/-- Proportional-fair (PF) weight `α_k = 1 / R̄_k` associated with historical mean rate `R̄_k`
(Equation (9), line 243). -/
noncomputable def pfWeight {K : ℕ} (R_bar : Fin K → ℝ) (k : Fin K) : ℝ :=
  1 / R_bar k

theorem pfWeight_def {K : ℕ} (R_bar : Fin K → ℝ) (k : Fin K) :
    pfWeight R_bar k = 1 / R_bar k :=
  by rfl

theorem pfWeight_pos {K : ℕ} {R_bar : Fin K → ℝ} {k : Fin K} (hR : 0 < R_bar k) :
    0 < pfWeight R_bar k := by
  rw [pfWeight_def]
  exact one_div_pos.mpr hR

/-- **Equation (9)** (`\label{eq:opt}`): Proportional-fair weighted sum-rate objective
`∑_{k=1}^K α_k R_k`. -/
noncomputable def pfWeightedSumRate {K S M_s : ℕ}
    (α : Fin K → ℝ)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) : ℝ :=
  ∑ k : Fin K, α k * achievableRate h w σ_sq k

theorem pfWeightedSumRate_def {K S M_s : ℕ}
    (α : Fin K → ℝ)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) :
    pfWeightedSumRate α h w σ_sq =
      ∑ k : Fin K, α k * achievableRate h w σ_sq k :=
  by rfl

/-- Single-user interference-free PF-weighted sum-rate `∑_{k=1}^K α_k R_k^{IF}(h_k, w_k)`,
which is a separable sum of per-user terms depending on `W` only through each user's own `w_k`. -/
noncomputable def pfInterferenceFreeSumRate {K S M_s : ℕ}
    (α : Fin K → ℝ)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) : ℝ :=
  ∑ k : Fin K, α k * interferenceFreeRate (h k) (w k) σ_sq

theorem pfInterferenceFreeSumRate_def {K S M_s : ℕ}
    (α : Fin K → ℝ)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) :
    pfInterferenceFreeSumRate α h w σ_sq =
      ∑ k : Fin K, α k * interferenceFreeRate (h k) (w k) σ_sq :=
  by rfl

/-- For nonnegative PF weights `α_k ≥ 0` and positive noise variance `σ^2 > 0`, the PF-weighted
sum-rate is always bounded above by the interference-free PF sum-rate. -/
theorem pfWeightedSumRate_le_pfInterferenceFreeSumRate {K S M_s : ℕ}
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    pfWeightedSumRate α h w σ_sq ≤ pfInterferenceFreeSumRate α h w σ_sq := by
  rw [pfWeightedSumRate_def, pfInterferenceFreeSumRate_def]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (achievableRate_le_interferenceFreeRate h w hσ k) (hα k)

/-- Slow-stage association feasibility constraints in **Equation (9)** (`\label{eq:opt}`):
`A ∈ {0, 1}^{S × K}`, `A_{s,k} ≤ δ_{k,s}`, `∑_k A_{s,k} ≤ N_s^{max}`, and
`∑_s A_{s,k} ≤ L_k^{max}`. -/
def IsFeasibleAssociation {K S : ℕ}
    (A : Fin S → Fin K → ℝ)
    (δ : Fin K → Fin S → ℝ)
    (N_max : Fin S → ℝ)
    (L_max : Fin K → ℝ) : Prop :=
  IsBinaryIndicator A ∧
  (∀ s k, A s k ≤ δ k s) ∧
  (∀ s, (∑ k : Fin K, A s k) ≤ N_max s) ∧
  (∀ k, (∑ s : Fin S, A s k) ≤ L_max k)

@[simp]
theorem isFeasibleAssociation_iff {K S : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (N_max : Fin S → ℝ) (L_max : Fin K → ℝ) :
    IsFeasibleAssociation A δ N_max L_max ↔
      IsBinaryIndicator A ∧
      (∀ s k, A s k ≤ δ k s) ∧
      (∀ s, (∑ k : Fin K, A s k) ≤ N_max s) ∧
      (∀ k, (∑ s : Fin S, A s k) ≤ L_max k) :=
  Iff.rfl

/-- Because inter-AGV blocking satisfies `δ_{k,s} ≤ δ_{k,s}^C`, any association feasible under the
coupled VR indicators `δ` is also feasible under the looser container-only indicators `δ_C`
(Section III-A, line 250). -/
theorem isFeasibleAssociation_container_of_coupled {K S : ℕ}
    {A : Fin S → Fin K → ℝ} {δ_C : Fin K → Fin S → ℝ}
    {b : Fin K → Fin S → Fin K → ℝ}
    {N_max : Fin S → ℝ} {L_max : Fin K → ℝ}
    (hδC : IsBinaryIndicator δ_C)
    (hb : ∀ k s j, b k s j = 0 ∨ b k s j = 1)
    (hfeas : IsFeasibleAssociation A (coupledVRIndicator δ_C b) N_max L_max) :
    IsFeasibleAssociation A δ_C N_max L_max := by
  rcases hfeas with ⟨hA, hle, hcap, hbud⟩
  exact ⟨hA, fun s k => (hle s k).trans (coupledVRIndicator_le_container hδC hb k s), hcap, hbud⟩

/-- Association support constraint of **Equation (9)** (`\label{eq:opt}`, line 241):
`supp(w_k) ⊆ {s : A_{s,k} = 1}`, i.e., `w_k` vanishes on every sub-array with `A_{s,k} ≠ 1`. -/
def IsAssociationSupported {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) : Prop :=
  ∀ k : Fin K, ∀ sm : Fin S × Fin M_s, A sm.1 k ≠ 1 → w k sm = 0

@[simp]
theorem isAssociationSupported_iff {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) :
    IsAssociationSupported A w ↔
      ∀ k : Fin K, ∀ sm : Fin S × Fin M_s, A sm.1 k ≠ 1 → w k sm = 0 :=
  Iff.rfl

/-- **Equation (10)** (`\label{eq:utility}`): Slow-stage association utility for sub-array `s` and
AGV `k`:
`U_{s,k} = β̄_{k,s} - γ ∑_{j ≠ k} δ̄_{j,s}`,
where `β̄_{k,s} = E[β_{k,s}]` is the expected path gain, `δ̄_{j,s} = E[δ_{j,s}]` is the expected
visibility of sub-array `s` to contending AGV `j`, and `γ > 0` is the contention penalty weight. -/
noncomputable def slowStageUtility {K S : ℕ}
    (β_bar δ_bar : Fin K → Fin S → ℝ)
    (γ : ℝ) (s : Fin S) (k : Fin K) : ℝ :=
  β_bar k s - γ * ∑ j ∈ univ.erase k, δ_bar j s

theorem slowStageUtility_def {K S : ℕ}
    (β_bar δ_bar : Fin K → Fin S → ℝ)
    (γ : ℝ) (s : Fin S) (k : Fin K) :
    slowStageUtility β_bar δ_bar γ s k =
      β_bar k s - γ * ∑ j ∈ univ.erase k, δ_bar j s :=
  by rfl

/-- Slow-stage binary linear program objective `∑_{s=1}^S ∑_{k=1}^K U_{s,k} A_{s,k}`
(Section III-A, line 246). -/
noncomputable def slowStageObjective {K S : ℕ}
    (β_bar δ_bar : Fin K → Fin S → ℝ)
    (γ : ℝ) (A : Fin S → Fin K → ℝ) : ℝ :=
  ∑ s : Fin S, ∑ k : Fin K, slowStageUtility β_bar δ_bar γ s k * A s k

theorem slowStageObjective_def {K S : ℕ}
    (β_bar δ_bar : Fin K → Fin S → ℝ)
    (γ : ℝ) (A : Fin S → Fin K → ℝ) :
    slowStageObjective β_bar δ_bar γ A =
      ∑ s : Fin S, ∑ k : Fin K, slowStageUtility β_bar δ_bar γ s k * A s k :=
  by rfl

/-- Higher contention visibility `δ̄'_{j,s} ≥ δ̄_{j,s}` among neighboring AGVs `j ≠ k` reduces
the slow-stage utility `U_{s,k}` whenever `γ ≥ 0` (Section III-A, line 250). -/
theorem slowStageUtility_le_of_contention_le {K S : ℕ}
    (β_bar δ_bar δ_bar' : Fin K → Fin S → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (s : Fin S) (k : Fin K)
    (hδ : ∀ j ≠ k, δ_bar j s ≤ δ_bar' j s) :
    slowStageUtility β_bar δ_bar' γ s k ≤ slowStageUtility β_bar δ_bar γ s k := by
  rw [slowStageUtility_def, slowStageUtility_def]
  have hsum : (∑ j ∈ univ.erase k, δ_bar j s) ≤ ∑ j ∈ univ.erase k, δ_bar' j s := by
    apply Finset.sum_le_sum
    intro j hj
    exact hδ j (mem_erase.mp hj).1
  linarith [mul_le_mul_of_nonneg_left hsum hγ]

/-! ## Section III-B: Effective Active Set and Diagonal Projection Mask -/

/-- Effective active sub-array set `𝒜_k = {s : A_{s,k} δ_{k,s} = 1}` of AGV `k`
(Section III-B, line 270). -/
noncomputable def effectiveActiveSet {K S : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K) : Finset (Fin S) :=
  univ.filter fun s => A s k * δ k s = 1

@[simp]
theorem mem_effectiveActiveSet {K S : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K) (s : Fin S) :
    s ∈ effectiveActiveSet A δ k ↔ A s k * δ k s = 1 := by
  simp [effectiveActiveSet]

/-- Under binary association `A_{s,k} ∈ {0, 1}` and binary VR indicators `δ_{k,s} ∈ {0, 1}`,
sub-array `s` belongs to the effective active set `𝒜_k` if and only if `A_{s,k} = 1` and
`δ_{k,s} = 1`, i.e., `𝒜_k` is the intersection of the slow-stage association and instantaneous
visibility region `𝒱_k`. -/
theorem mem_effectiveActiveSet_iff_of_binary {K S : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hA : IsBinaryIndicator A) (hδ : IsBinaryIndicator δ)
    (k : Fin K) (s : Fin S) :
    s ∈ effectiveActiveSet A δ k ↔ A s k = 1 ∧ δ k s = 1 := by
  rw [mem_effectiveActiveSet]
  rcases isBinaryIndicator_iff.mp hA s k with ha | ha <;>
    rcases isBinaryIndicator_iff.mp hδ k s with hd | hd <;> simp [ha, hd]

theorem effectiveActiveSet_subset_visibilityRegion {K S : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hA : IsBinaryIndicator A) (hδ : IsBinaryIndicator δ) (k : Fin K) :
    effectiveActiveSet A δ k ⊆ visibilityRegion δ k := by
  intro s hs
  rw [mem_effectiveActiveSet_iff_of_binary hA hδ] at hs
  rw [mem_visibilityRegion]
  exact hs.2

/-- When `A` satisfies the instantaneous visibility constraint `A_{s,k} ≤ δ_{k,s}` of Equation (9),
the effective active set `𝒜_k` coincides with the associated sub-array set `{s : A_{s,k} = 1}`. -/
theorem mem_effectiveActiveSet_iff_eq_one_of_feasible {K S : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    {N_max : Fin S → ℝ} {L_max : Fin K → ℝ}
    (hfeas : IsFeasibleAssociation A δ N_max L_max)
    (hδ : IsBinaryIndicator δ) (k : Fin K) (s : Fin S) :
    s ∈ effectiveActiveSet A δ k ↔ A s k = 1 := by
  rw [mem_effectiveActiveSet_iff_of_binary hfeas.1 hδ]
  refine ⟨fun h => h.1, fun hA1 => ⟨hA1, ?_⟩⟩
  have hle := hfeas.2.1 s k
  rcases isBinaryIndicator_iff.mp hδ k s with h0 | h1
  · linarith
  · exact h1

/-- Active antenna index set `ℐ_k = ⋃_{s ∈ 𝒜_k} ℳ_s` for AGV `k` (Section III-B, line 270). -/
noncomputable def activeAntennaSupport {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K) :
    Finset (Fin S × Fin M_s) :=
  (effectiveActiveSet A δ k).biUnion (subarrayAntennas (M_s := M_s))

@[simp]
theorem mem_activeAntennaSupport {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (k : Fin K) (sm : Fin S × Fin M_s) :
    sm ∈ activeAntennaSupport A δ k ↔ sm.1 ∈ effectiveActiveSet A δ k := by
  simp [activeAntennaSupport]

/-- The number of active antennas `|ℐ_k|` equals `|𝒜_k| * M_s`. -/
theorem card_activeAntennaSupport {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K) :
    (activeAntennaSupport (M_s := M_s) A δ k).card =
      (effectiveActiveSet A δ k).card * M_s := by
  unfold activeAntennaSupport
  rw [Finset.card_biUnion]
  · simp [card_subarrayAntennas]
  · intro s₁ _ s₂ _ hne
    exact disjoint_subarrayAntennas hne

/-- If the effective active sub-array sets `𝒜_k` and `𝒜_j` are disjoint, then the corresponding
active antenna supports `ℐ_k` and `ℐ_j` are disjoint. -/
theorem disjoint_activeAntennaSupport_of_disjoint_effectiveActiveSet {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) {k j : Fin K}
    (hdisj : Disjoint (effectiveActiveSet A δ k) (effectiveActiveSet A δ j)) :
    Disjoint (activeAntennaSupport (M_s := M_s) A δ k)
      (activeAntennaSupport (M_s := M_s) A δ j) := by
  rw [Finset.disjoint_left] at hdisj ⊢
  intro sm hk hj
  rw [mem_activeAntennaSupport] at hk hj
  exact hdisj hk hj

/-- Diagonal projection mask `D_k` with `[D_k]_{mm} = 1` iff `m ∈ ℐ_k` (Section III-B, line 270),
acting on a full-array vector `v ∈ ℂ^{S × M_s}`. -/
noncomputable def maskVec {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    EuclideanSpace ℂ (Fin S × Fin M_s) :=
  WithLp.toLp 2 fun sm : Fin S × Fin M_s =>
    if sm.1 ∈ effectiveActiveSet A δ k then v sm else 0

@[simp]
theorem maskVec_apply {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (v : EuclideanSpace ℂ (Fin S × Fin M_s)) (sm : Fin S × Fin M_s) :
    maskVec A δ k v sm = if sm.1 ∈ effectiveActiveSet A δ k then v sm else 0 :=
  by rfl

@[simp]
theorem maskVec_zero {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K) :
    maskVec A δ k (0 : EuclideanSpace ℂ (Fin S × Fin M_s)) = 0 := by
  apply WithLp.ofLp_injective
  ext sm
  simp [maskVec]

theorem maskVec_add {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (u v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    maskVec A δ k (u + v) = maskVec A δ k u + maskVec A δ k v := by
  apply WithLp.ofLp_injective
  ext sm
  change (if sm.1 ∈ effectiveActiveSet A δ k then u sm + v sm else 0) =
    (if sm.1 ∈ effectiveActiveSet A δ k then u sm else 0) +
    (if sm.1 ∈ effectiveActiveSet A δ k then v sm else 0)
  split_ifs <;> ring

theorem maskVec_sub {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (u v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    maskVec A δ k (u - v) = maskVec A δ k u - maskVec A δ k v := by
  apply WithLp.ofLp_injective
  ext sm
  change (if sm.1 ∈ effectiveActiveSet A δ k then u sm - v sm else 0) =
    (if sm.1 ∈ effectiveActiveSet A δ k then u sm else 0) -
    (if sm.1 ∈ effectiveActiveSet A δ k then v sm else 0)
  split_ifs <;> ring

theorem maskVec_smul {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (c : ℂ) (v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    maskVec A δ k (c • v) = c • maskVec A δ k v := by
  apply WithLp.ofLp_injective
  ext sm
  change (if sm.1 ∈ effectiveActiveSet A δ k then c * v sm else 0) =
    c * (if sm.1 ∈ effectiveActiveSet A δ k then v sm else 0)
  split_ifs <;> ring

theorem maskVec_sum {K S M_s : ℕ} {ι : Type*}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (t : Finset ι) (f : ι → EuclideanSpace ℂ (Fin S × Fin M_s)) :
    maskVec A δ k (∑ i ∈ t, f i) = ∑ i ∈ t, maskVec A δ k (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, maskVec_add, ih]

/-- The diagonal mask `D_k` is idempotent: `D_k (D_k v) = D_k v`. -/
@[simp]
theorem maskVec_idem {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    maskVec A δ k (maskVec A δ k v) = maskVec A δ k v := by
  apply WithLp.ofLp_injective
  ext sm
  change (if sm.1 ∈ effectiveActiveSet A δ k then
    (if sm.1 ∈ effectiveActiveSet A δ k then v sm else 0) else 0) =
    (if sm.1 ∈ effectiveActiveSet A δ k then v sm else 0)
  split_ifs <;> rfl

/-- The diagonal mask `D_k` is self-adjoint with respect to the complex inner product:
`(D_k u)^H v = u^H (D_k v)` (`⟪D_k u, v⟫_ℂ = ⟪u, D_k v⟫_ℂ`). -/
theorem inner_maskVec_left {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (u v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    ⟪maskVec A δ k u, v⟫_ℂ = ⟪u, maskVec A δ k v⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro sm _
  change v sm * starRingEnd ℂ (if sm.1 ∈ effectiveActiveSet A δ k then u sm else 0) =
    (if sm.1 ∈ effectiveActiveSet A δ k then v sm else 0) * starRingEnd ℂ (u sm)
  split_ifs <;> simp

theorem inner_maskVec_self_right {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (u v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    ⟪maskVec A δ k u, maskVec A δ k v⟫_ℂ = ⟪maskVec A δ k u, v⟫_ℂ := by
  rw [← inner_maskVec_left, maskVec_idem]

/-- Exact support characterization: `D_k w_k = w_k` if and only if `w_k` vanishes outside the
active antenna support `ℐ_k`. -/
theorem maskVec_eq_self_iff {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) (k : Fin K)
    (w_k : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    maskVec A δ k w_k = w_k ↔
      ∀ sm ∉ activeAntennaSupport (M_s := M_s) A δ k, w_k sm = 0 := by
  constructor
  · intro h sm hsm
    rw [mem_activeAntennaSupport] at hsm
    have hsmEq : maskVec A δ k w_k sm = w_k sm := by rw [h]
    simp [maskVec_apply, hsm] at hsmEq
    exact hsmEq.symm
  · intro h
    apply WithLp.ofLp_injective
    ext sm
    change (if sm.1 ∈ effectiveActiveSet A δ k then w_k sm else 0) = w_k sm
    split_ifs with hmem
    · rfl
    · symm
      apply h
      rwa [mem_activeAntennaSupport]

/-- Fast-stage beamformer support constraint `w_j = D_j w_j` for all users `j` (Section III-B and
proof of Proposition 1, line 333). -/
def IsMaskedBeamformer {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) : Prop :=
  ∀ j : Fin K, maskVec A δ j (w j) = w j

@[simp]
theorem isMaskedBeamformer_iff {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) :
    IsMaskedBeamformer A δ w ↔ ∀ j : Fin K, maskVec A δ j (w j) = w j :=
  Iff.rfl

/-- Every masked beamformer automatically satisfies the association support constraint of
Equation (9) (`supp(w_k) ⊆ {s : A_{s,k} = 1}`). -/
theorem isAssociationSupported_of_isMaskedBeamformer {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hA : IsBinaryIndicator A) (hδ : IsBinaryIndicator δ)
    {w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)}
    (hw : IsMaskedBeamformer A δ w) :
    IsAssociationSupported A w := by
  intro k sm hAne
  have hnotmem : sm ∉ activeAntennaSupport (M_s := M_s) A δ k := by
    rw [mem_activeAntennaSupport, mem_effectiveActiveSet_iff_of_binary hA hδ]
    exact fun h => hAne h.1
  exact (maskVec_eq_self_iff A δ k (w k)).mp (hw k) sm hnotmem

/-- Under an association feasible with respect to the instantaneous VR (`A_{s,k} ≤ δ_{k,s}`), the
fast-stage mask constraint `D_k w_k = w_k` is equivalent to Equation (9)'s support constraint
`supp(w_k) ⊆ {s : A_{s,k} = 1}`. -/
theorem isMaskedBeamformer_iff_isAssociationSupported_of_feasible {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    {N_max : Fin S → ℝ} {L_max : Fin K → ℝ}
    (hfeas : IsFeasibleAssociation A δ N_max L_max) (hδ : IsBinaryIndicator δ)
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) :
    IsMaskedBeamformer A δ w ↔ IsAssociationSupported A w := by
  constructor
  · exact isAssociationSupported_of_isMaskedBeamformer hfeas.1 hδ
  · intro hsupp k
    rw [maskVec_eq_self_iff]
    intro sm hsm
    rw [mem_activeAntennaSupport,
      mem_effectiveActiveSet_iff_eq_one_of_feasible hfeas hδ] at hsm
    exact hsupp k sm hsm

/-! ## Section III-B: WMMSE Receiver, Error, Weight, and PF Sum-Rate Equivalence -/

/-- Total received power `∑_j |h_k^H w_j|^2 + σ^2` at AGV `k` (denominator of `u_k` in
Equation (11)). -/
noncomputable def totalReceivedPower {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) : ℝ :=
  (∑ j : Fin K, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σ_sq

theorem totalReceivedPower_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    totalReceivedPower h w σ_sq k = (∑ j : Fin K, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σ_sq :=
  by rfl

theorem totalReceivedPower_eq_desired_add_interference_add_noise {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    totalReceivedPower h w σ_sq k =
      desiredSignalPower h w k + (multiUserInterferencePower h w k + σ_sq) := by
  rw [totalReceivedPower_def, desiredSignalPower_def, multiUserInterferencePower_def,
    ← Finset.add_sum_erase univ (fun j => ‖⟪h k, w j⟫_ℂ‖ ^ 2) (mem_univ k), add_assoc]

theorem totalReceivedPower_pos {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    0 < totalReceivedPower h w σ_sq k := by
  rw [totalReceivedPower_eq_desired_add_interference_add_noise]
  linarith [desiredSignalPower_nonneg h w k, multiUserInterferencePower_nonneg h w k]

/-- **Equation (11a)** (`\label{eq:wmmse-ue}`): Fast-stage scalar MMSE receiver for AGV `k`:
`u_k = (h_k^H w_k) / (∑_j |h_k^H w_j|^2 + σ^2)`. -/
noncomputable def wmmseReceiver {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) : ℂ :=
  ⟪h k, w k⟫_ℂ / ((totalReceivedPower h w σ_sq k : ℝ) : ℂ)

theorem wmmseReceiver_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    wmmseReceiver h w σ_sq k =
      ⟪h k, w k⟫_ℂ / (((∑ j : Fin K, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σ_sq : ℝ) : ℂ) :=
  by rfl

/-- **Equation (11b)** (`\label{eq:wmmse-ue}`): Minimum mean-square error (MMSE) at AGV `k`:
`e_k = 1 - u_k^* h_k^H w_k = 1 - |h_k^H w_k|^2 / (∑_j |h_k^H w_j|^2 + σ^2)`. -/
noncomputable def wmmseError {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) : ℝ :=
  1 - ‖⟪h k, w k⟫_ℂ‖ ^ 2 / totalReceivedPower h w σ_sq k

theorem wmmseError_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    wmmseError h w σ_sq k = 1 - ‖⟪h k, w k⟫_ℂ‖ ^ 2 / totalReceivedPower h w σ_sq k :=
  by rfl

/-- Complex form of `e_k = 1 - u_k^* h_k^H w_k` in Equation (11b): since
`u_k^* (h_k^H w_k) = |h_k^H w_k|^2 / (∑_j |h_k^H w_j|^2 + σ^2)` is real, the complex expression
`1 - star u_k * ⟪h_k, w_k⟫_ℂ` coincides with `(wmmseError h w σ_sq k : ℂ)`. -/
theorem wmmseError_coe_eq {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    ((wmmseError h w σ_sq k : ℝ) : ℂ) =
      1 - starRingEnd ℂ (wmmseReceiver h w σ_sq k) * ⟪h k, w k⟫_ℂ := by
  rw [wmmseError_def, wmmseReceiver_def, totalReceivedPower_def, map_div₀, Complex.conj_ofReal]
  have hmul : starRingEnd ℂ ⟪h k, w k⟫_ℂ * ⟪h k, w k⟫_ℂ = ((‖⟪h k, w k⟫_ℂ‖ : ℂ) ^ 2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  push_cast
  rw [div_mul_eq_mul_div, hmul]

/-- **Equation (11c)** (`\label{eq:wmmse-ue}`): PF-weighted MSE weight `ω_k = α_k / e_k`. -/
noncomputable def wmmseWeight {K S M_s : ℕ}
    (α : Fin K → ℝ)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) : ℝ :=
  α k / wmmseError h w σ_sq k

theorem wmmseWeight_def {K S M_s : ℕ}
    (α : Fin K → ℝ)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) :
    wmmseWeight α h w σ_sq k = α k / wmmseError h w σ_sq k :=
  by rfl

/-- Fundamental WMMSE identity relating the MMSE `e_k` of Equation (11) to the SINR `γ_k` of
Equation (8) (Shi et al. 2011): `e_k = 1 / (1 + γ_k)`. -/
theorem wmmseError_eq_inv_one_add_sinr {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    wmmseError h w σ_sq k = 1 / (1 + sinr h w σ_sq k) := by
  rw [wmmseError_def, sinr_eq_div, totalReceivedPower_eq_desired_add_interference_add_noise,
    ← desiredSignalPower_def]
  set S_k := desiredSignalPower h w k
  set I_k := multiUserInterferencePower h w k + σ_sq
  have hI : 0 < I_k := by linarith [multiUserInterferencePower_nonneg h w k]
  have hSI : 0 < S_k + I_k := by linarith [desiredSignalPower_nonneg h w k]
  have h1 : 1 + S_k / I_k = (S_k + I_k) / I_k := by
    field_simp
    ring
  rw [h1, one_div_div]
  field_simp
  ring

theorem wmmseError_pos {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    0 < wmmseError h w σ_sq k := by
  rw [wmmseError_eq_inv_one_add_sinr h w hσ k]
  have hγ := sinr_nonneg h w hσ k
  positivity

theorem wmmseError_le_one {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    wmmseError h w σ_sq k ≤ 1 := by
  rw [wmmseError_def]
  have hpos := totalReceivedPower_pos h w hσ k
  have hdiv : 0 ≤ ‖⟪h k, w k⟫_ℂ‖ ^ 2 / totalReceivedPower h w σ_sq k :=
    div_nonneg (sq_nonneg _) hpos.le
  linarith

theorem wmmseWeight_pos {K S M_s : ℕ}
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    0 < wmmseWeight α h w σ_sq k := by
  rw [wmmseWeight_def]
  exact div_pos (hα k) (wmmseError_pos h w hσ k)

/-- Rate-MMSE relation: for `σ^2 > 0`, the achievable rate `R_k = log_2(1 + γ_k)` equals
`log_2(1 / e_k) = -log_2(e_k)`. -/
theorem achievableRate_eq_logb_inv_wmmseError {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    achievableRate h w σ_sq k = Real.logb 2 ((wmmseError h w σ_sq k)⁻¹) := by
  rw [achievableRate_def, wmmseError_eq_inv_one_add_sinr h w hσ k, one_div, inv_inv]

/-- Mean-square error `E[|u^* y_k - x_k|^2]` of an arbitrary scalar linear receiver `u ∈ ℂ` at
AGV `k` under unit-power independent symbols `x_j` and noise variance `σ^2`:
`MSE_k(u) = ‖1 - u^* h_k^H w_k‖^2 + ‖u‖^2 (∑_{j ≠ k} |h_k^H w_j|^2 + σ^2)`. -/
noncomputable def receiverMSE {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) (u : ℂ) : ℝ :=
  ‖(1 : ℂ) - starRingEnd ℂ u * ⟪h k, w k⟫_ℂ‖ ^ 2 +
    ‖u‖ ^ 2 * (multiUserInterferencePower h w k + σ_sq)

theorem receiverMSE_def {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) (k : Fin K) (u : ℂ) :
    receiverMSE h w σ_sq k u =
      ‖(1 : ℂ) - starRingEnd ℂ u * ⟪h k, w k⟫_ℂ‖ ^ 2 +
        ‖u‖ ^ 2 * (multiUserInterferencePower h w k + σ_sq) :=
  by rfl

/-- **MMSE Optimality of Equation (11)**: Completing the square shows
`MSE_k(u) - e_k = (∑_j |h_k^H w_j|^2 + σ^2) ‖u - u_k‖^2`, so `u_k` (`wmmseReceiver`) minimizes
`MSE_k(u)` over all `u ∈ ℂ` with minimum value `MSE_k(u_k) = e_k` (`wmmseError`). -/
theorem receiverMSE_sub_wmmseError {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) (u : ℂ) :
    receiverMSE h w σ_sq k u - wmmseError h w σ_sq k =
      totalReceivedPower h w σ_sq k * ‖u - wmmseReceiver h w σ_sq k‖ ^ 2 := by
  rw [receiverMSE_def, wmmseError_def, wmmseReceiver_def, ← totalReceivedPower_def]
  have hTpos : 0 < totalReceivedPower h w σ_sq k := totalReceivedPower_pos h w hσ k
  have hTne : totalReceivedPower h w σ_sq k ≠ 0 := hTpos.ne'
  have hsplit := totalReceivedPower_eq_desired_add_interference_add_noise h w σ_sq k
  rw [desiredSignalPower_def] at hsplit
  set c : ℂ := ⟪h k, w k⟫_ℂ
  set T : ℝ := totalReceivedPower h w σ_sq k
  set I : ℝ := multiUserInterferencePower h w k + σ_sq
  have hTI : I = T - ‖c‖ ^ 2 := by linarith
  rw [hTI]
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  change ‖(1 : ℂ) - starRingEnd ℂ u * c‖ ^ 2 + ‖u‖ ^ 2 * (T - ‖c‖ ^ 2) - (1 - ‖c‖ ^ 2 / T) =
    T * ‖u - c / (T : ℂ)‖ ^ 2
  rw [hnorm ((1 : ℂ) - starRingEnd ℂ u * c), hnorm u, hnorm c, hnorm (u - c / (T : ℂ))]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp
  ring

theorem wmmseError_le_receiverMSE {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) (u : ℂ) :
    wmmseError h w σ_sq k ≤ receiverMSE h w σ_sq k u := by
  have hpos := totalReceivedPower_pos h w hσ k
  have hsq := receiverMSE_sub_wmmseError h w hσ k u
  have hnonneg : 0 ≤ totalReceivedPower h w σ_sq k * ‖u - wmmseReceiver h w σ_sq k‖ ^ 2 :=
    mul_nonneg hpos.le (sq_nonneg _)
  linarith

@[simp]
theorem receiverMSE_wmmseReceiver {K S M_s : ℕ}
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    receiverMSE h w σ_sq k (wmmseReceiver h w σ_sq k) = wmmseError h w σ_sq k := by
  have hsq := receiverMSE_sub_wmmseError h w hσ k (wmmseReceiver h w σ_sq k)
  simp at hsq
  linarith

/-- Per-user WMMSE auxiliary objective term `ω_k e_k - α_k log ω_k` (Shi et al. 2011, Section
III-B, line 270). -/
noncomputable def wmmseAuxTerm (α_k ω_k e_k : ℝ) : ℝ :=
  ω_k * e_k - α_k * Real.log ω_k

theorem wmmseAuxTerm_def (α_k ω_k e_k : ℝ) :
    wmmseAuxTerm α_k ω_k e_k = ω_k * e_k - α_k * Real.log ω_k :=
  by rfl

/-- **Weight Optimality of Equation (11c)**: for `α_k > 0` and `e_k > 0`, the auxiliary term
`ω_k e_k - α_k log ω_k` is globally minimized over `ω_k > 0` at `ω_k = α_k / e_k`, with minimum
value `α_k (1 - log α_k + log e_k)`. -/
theorem wmmseAuxTerm_min_le {α_k ω_k e_k : ℝ}
    (hα : 0 < α_k) (hω : 0 < ω_k) (he : 0 < e_k) :
    α_k * (1 - Real.log α_k + Real.log e_k) ≤ wmmseAuxTerm α_k ω_k e_k := by
  rw [wmmseAuxTerm_def]
  have ht_pos : 0 < ω_k * e_k / α_k := by positivity
  have hlog := Real.log_le_sub_one_of_pos ht_pos
  rw [Real.log_div (mul_pos hω he).ne' hα.ne', Real.log_mul hω.ne' he.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hα.le
  have hcancel : α_k * (ω_k * e_k / α_k - 1) = ω_k * e_k - α_k := by
    field_simp [hα.ne']
  linarith

/-- **WMMSE-to-PF-Sum-Rate Equivalence (Equation (11))**: evaluating the WMMSE auxiliary objective
`∑_k (ω_k MSE_k(u_k) - α_k log ω_k)` at `(u_k, ω_k)` given by Equation (11) yields
`∑_k α_k (1 - log α_k) - (ln 2) ∑_k α_k R_k`, which is a global lower bound over all
`u : Fin K → ℂ` and `ω > 0`. -/
theorem wmmseAuxObjective_eq_pfWeightedSumRate {K S M_s : ℕ}
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    (∑ k : Fin K, wmmseAuxTerm (α k) (wmmseWeight α h w σ_sq k)
        (receiverMSE h w σ_sq k (wmmseReceiver h w σ_sq k))) =
      (∑ k : Fin K, α k * (1 - Real.log (α k))) -
        Real.log 2 * pfWeightedSumRate α h w σ_sq := by
  rw [pfWeightedSumRate_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have he_pos : 0 < wmmseError h w σ_sq k := wmmseError_pos h w hσ k
  rw [receiverMSE_wmmseReceiver h w hσ k, wmmseAuxTerm_def, wmmseWeight_def,
    achievableRate_eq_logb_inv_wmmseError h w hσ k, Real.logb, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.log_div (hα k).ne' he_pos.ne']
  field_simp [he_pos.ne', hlog2]
  ring

theorem wmmseAuxObjective_min_le {K S M_s : ℕ}
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    (h w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (u : Fin K → ℂ) {ω : Fin K → ℝ} (hω : ∀ k, 0 < ω k) :
    (∑ k : Fin K, α k * (1 - Real.log (α k))) -
        Real.log 2 * pfWeightedSumRate α h w σ_sq ≤
      ∑ k : Fin K, wmmseAuxTerm (α k) (ω k) (receiverMSE h w σ_sq k (u k)) := by
  rw [← wmmseAuxObjective_eq_pfWeightedSumRate hα h w hσ]
  apply Finset.sum_le_sum
  intro k _
  have he_pos : 0 < wmmseError h w σ_sq k := wmmseError_pos h w hσ k
  have hmse_le := wmmseError_le_receiverMSE h w hσ k (u k)
  have hstep1 : wmmseAuxTerm (α k) (wmmseWeight α h w σ_sq k)
      (receiverMSE h w σ_sq k (wmmseReceiver h w σ_sq k)) =
      α k * (1 - Real.log (α k) + Real.log (wmmseError h w σ_sq k)) := by
    rw [receiverMSE_wmmseReceiver h w hσ k, wmmseAuxTerm_def, wmmseWeight_def,
      Real.log_div (hα k).ne' he_pos.ne']
    field_simp [he_pos.ne']
    ring
  rw [hstep1]
  have hstep2 := wmmseAuxTerm_min_le (hα k) (hω k) he_pos
  have hstep3 : wmmseAuxTerm (α k) (ω k) (wmmseError h w σ_sq k) ≤
      wmmseAuxTerm (α k) (ω k) (receiverMSE h w σ_sq k (u k)) := by
    rw [wmmseAuxTerm_def, wmmseAuxTerm_def]
    linarith [mul_le_mul_of_nonneg_left hmse_le (hω k).le]
  exact hstep2.trans hstep3

/-! ## Section III-B: Proportional-Fair Weight Refresh (Equation (13)) -/

/-- **Equation (13a)** (`\label{eq:pf-update}`): Exponential moving-average refresh of the
historical mean rate after each slot: `R̄_k ← (1 - ρ) R̄_k + ρ R_k`. -/
def pfMeanRateUpdate {K : ℕ} (ρ : ℝ) (R_bar R : Fin K → ℝ) (k : Fin K) : ℝ :=
  (1 - ρ) * R_bar k + ρ * R k

theorem pfMeanRateUpdate_def {K : ℕ} (ρ : ℝ) (R_bar R : Fin K → ℝ) (k : Fin K) :
    pfMeanRateUpdate ρ R_bar R k = (1 - ρ) * R_bar k + ρ * R k :=
  by rfl

/-- **Equation (13b)** (`\label{eq:pf-update}`): Updated PF weight `α_k ← 1 / R̄_k` after the slot
refresh. -/
noncomputable def pfWeightUpdate {K : ℕ} (ρ : ℝ) (R_bar R : Fin K → ℝ) (k : Fin K) : ℝ :=
  1 / pfMeanRateUpdate ρ R_bar R k

theorem pfWeightUpdate_def {K : ℕ} (ρ : ℝ) (R_bar R : Fin K → ℝ) (k : Fin K) :
    pfWeightUpdate ρ R_bar R k = 1 / pfMeanRateUpdate ρ R_bar R k :=
  by rfl

theorem pfMeanRateUpdate_pos {K : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {R_bar R : Fin K → ℝ} (k : Fin K) (hRbar : 0 < R_bar k) (hR : 0 ≤ R k) :
    0 < pfMeanRateUpdate ρ R_bar R k := by
  rw [pfMeanRateUpdate_def]
  have h1 : 0 < (1 - ρ) * R_bar k := mul_pos (by linarith) hRbar
  have h2 : 0 ≤ ρ * R k := mul_nonneg hρ0 hR
  linarith

/-- As noted after Equation (13) (Section III-B, lines 286–287), an AGV experiencing complete
blockage (`R_k = 0`) in a slot has its historical average rate reduced by `1 - ρ` and its PF
priority weight strictly increased by `1 / (1 - ρ) > 1`. -/
theorem pfWeightUpdate_gt_of_zero_rate {K : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {R_bar R : Fin K → ℝ} (k : Fin K) (hRbar : 0 < R_bar k) (hRk : R k = 0) :
    pfWeight R_bar k < pfWeightUpdate ρ R_bar R k := by
  rw [pfWeight_def, pfWeightUpdate_def, pfMeanRateUpdate_def, hRk, mul_zero, add_zero]
  apply one_div_lt_one_div_of_lt (mul_pos (by linarith) hRbar)
  nlinarith

end Papers.arxiv_2607_11781
