module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Federico Pontiroli, Ivan
   Romanò, "The petrol station game: the regional average price. A mean field analysis",
   arXiv:2605.24241, https://arxiv.org/abs/2605.24241. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24241.GaussianExpectation
public import Papers.arxiv_2605_24241.MeanFieldEquilibrium
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Closed-Form Equilibrium and Multi-Cluster Contraction

This module formalizes Remark `rmrk:calculation` and the multi-cluster heterogeneous model of
Section 3 (`sec:simulations`) in Bagagiolo, Pontiroli, and Romanò (`arXiv:2605.24241`) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2605.24241».auxEqLhs`, `Papers.«arxiv-2605.24241».auxEqInv`: left-hand side
  `(α + β) N(q) + δ σ q = λ` (`eq:lambda`) and its strictly increasing inverse `Q_i(λ)`.
* `Papers.«arxiv-2605.24241».eq_const_equilibrium_of_forall_bestReply_eq`,
  `Papers.«arxiv-2605.24241».forall_bestReply_eq_iff`,
  `Papers.«arxiv-2605.24241».closedFormEquilibrium_pos_iff`: explicit closed-form mean-field
  equilibrium `p_i = (α - β) / (2δ)` and positivity threshold `β < α` (Remark `rmrk:calculation`).
* `Papers.«arxiv-2605.24241».regionalMeanPrice`,
  `Papers.«arxiv-2605.24241».clusterTransitionMap`,
  `Papers.«arxiv-2605.24241».clusterContractionRate`: multi-cluster regional average price,
  heterogeneous transition operator, and uniform `‖·‖_∞` contraction constant (`sec:simulations`).
* `Papers.«arxiv-2605.24241».contractingWith_clusterTransitionMap`,
  `Papers.«arxiv-2605.24241».existsUnique_clusterMeanFieldEquilibrium`,
  `Papers.«arxiv-2605.24241».existsUnique_partitionedClusterEquilibrium`: contraction and unique
  mean-field equilibrium for `K` heterogeneous clusters of sizes `mCluster ν`.
* `Papers.«arxiv-2605.24241».existsUnique_trentoThreeClusterEquilibrium`: instantiation on the
  3-cluster Trento calibration (`m₀ = 64, m₁ = 61, m₂ = 48`, `m = 173`, `γ = 0`, Table 1).

## Source correspondence

* `1main.tex` lines 409–427 (`rmrk:calculation`, `eq:lambda`).
* `1main.tex` lines 489–562 (`sec:simulations`, `tab:parameters`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal BigOperators

namespace Papers.arxiv_2605_24241

/-! ### Auxiliary equilibrium equation and inverse (Remark `rmrk:calculation`) -/

/-- Left-hand side `(α + β) N(q) + δ σ q` of the fixed-point equation (`eq:lambda`). -/
noncomputable def auxEqLhs (α β δ σ q : ℝ) : ℝ :=
  (α + β) * stdNormalCdf q + δ * σ * q

theorem auxEqLhs_def :
    auxEqLhs = fun α β δ σ q ↦ (α + β) * stdNormalCdf q + δ * σ * q := by
  unfold auxEqLhs; rfl

@[simp]
theorem auxEqLhs_apply (α β δ σ q : ℝ) :
    auxEqLhs α β δ σ q = (α + β) * stdNormalCdf q + δ * σ * q := by
  unfold auxEqLhs; rfl

theorem auxEqLhs_zero (α β δ σ : ℝ) :
    auxEqLhs α β δ σ 0 = (α + β) / 2 := by
  simp only [auxEqLhs_apply, stdNormalCdf_zero, mul_zero, add_zero]
  ring

/-- `q ↦ (α + β) N(q) + δ σ q` is strictly increasing when `0 ≤ α + β` and `0 < δ * σ`. -/
theorem strictMono_auxEqLhs {α β δ σ : ℝ} (hαβ : 0 ≤ α + β) (hδσ : 0 < δ * σ) :
    StrictMono (auxEqLhs α β δ σ) := by
  intro q₁ q₂ hq
  simp only [auxEqLhs_apply]
  have hcdf : (α + β) * stdNormalCdf q₁ ≤ (α + β) * stdNormalCdf q₂ :=
    mul_le_mul_of_nonneg_left ((strictMono_stdNormalCdf hq).le) hαβ
  have hlin : δ * σ * q₁ < δ * σ * q₂ := mul_lt_mul_of_pos_left hq hδσ
  linarith

/-- Coercivity at `+∞`: `lim_{q → +∞} ((α + β) N(q) + δ σ q) = +∞` when `0 < δ * σ`. -/
theorem tendsto_auxEqLhs_atTop {α β δ σ : ℝ} (hδσ : 0 < δ * σ) :
    Tendsto (auxEqLhs α β δ σ) atTop atTop := by
  have hlower : ∀ q : ℝ, δ * σ * q - |α + β| ≤ auxEqLhs α β δ σ q := by
    intro q
    simp only [auxEqLhs_apply]
    have h0 : 0 ≤ stdNormalCdf q := (stdNormalCdf_pos q).le
    have h1 : stdNormalCdf q ≤ 1 := (stdNormalCdf_lt_one q).le
    have habs : |(α + β) * stdNormalCdf q| ≤ |α + β| := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    linarith [neg_abs_le ((α + β) * stdNormalCdf q)]
  have hc : Tendsto (fun q : ℝ ↦ δ * σ * q - |α + β|) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_id.const_mul_atTop hδσ).atTop_add (tendsto_const_nhds (x := -|α + β|))
  exact tendsto_atTop_mono hlower hc

/-- Coercivity at `-∞`: `lim_{q → -∞} ((α + β) N(q) + δ σ q) = -∞` when `0 < δ * σ`. -/
theorem tendsto_auxEqLhs_atBot {α β δ σ : ℝ} (hδσ : 0 < δ * σ) :
    Tendsto (auxEqLhs α β δ σ) atBot atBot := by
  have hupper : ∀ q : ℝ, auxEqLhs α β δ σ q ≤ δ * σ * q + |α + β| := by
    intro q
    simp only [auxEqLhs_apply]
    have h0 : 0 ≤ stdNormalCdf q := (stdNormalCdf_pos q).le
    have h1 : stdNormalCdf q ≤ 1 := (stdNormalCdf_lt_one q).le
    have habs : |(α + β) * stdNormalCdf q| ≤ |α + β| := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    linarith [le_abs_self ((α + β) * stdNormalCdf q)]
  have hc : Tendsto (fun q : ℝ ↦ δ * σ * q + |α + β|) atBot atBot :=
    (tendsto_id.const_mul_atBot hδσ).atBot_add (tendsto_const_nhds (x := |α + β|))
  exact tendsto_atBot_mono hupper hc

/-- Surjectivity of `auxEqLhs α β δ σ` onto `ℝ` when `0 ≤ α + β` and `0 < δ * σ`. -/
theorem surjective_auxEqLhs {α β δ σ : ℝ} (hαβ : 0 ≤ α + β) (hδσ : 0 < δ * σ) :
    Function.Surjective (auxEqLhs α β δ σ) := by
  intro lam
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((tendsto_auxEqLhs_atBot hδσ).eventually_le_atBot lam)
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_auxEqLhs_atTop hδσ).eventually_ge_atTop lam)
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have hlt_val := strictMono_auxEqLhs hαβ hδσ hlt
    linarith [ha a le_rfl, hb b le_rfl]
  have hcont : Continuous (auxEqLhs α β δ σ) := by
    have hcdf : Continuous stdNormalCdf :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCdf x).continuousAt
    have hfn : auxEqLhs α β δ σ = fun q ↦ (α + β) * stdNormalCdf q + δ * σ * q :=
      funext fun q ↦ auxEqLhs_apply α β δ σ q
    rw [hfn]
    fun_prop
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha a le_rfl, hb b le_rfl⟩
  exact ⟨q, hq⟩

/-- Existence and uniqueness of the solution `q` to `auxEqLhs α β δ σ q = lam`. -/
theorem existsUnique_auxEqLhs_eq {α β δ σ : ℝ} (hαβ : 0 ≤ α + β) (hδσ : 0 < δ * σ)
    (lam : ℝ) : ∃! q : ℝ, auxEqLhs α β δ σ q = lam := by
  obtain ⟨q, hq⟩ := surjective_auxEqLhs hαβ hδσ lam
  exact ⟨q, hq, fun q' hq' ↦ (strictMono_auxEqLhs hαβ hδσ).injective (hq'.trans hq.symm)⟩

/-- Unique inverse `Q_i(λ)` of `q ↦ (α + β) N(q) + δ σ q` on the valid parameter regime
`0 ≤ α + β` and `0 < δ * σ` (and `0` outside). -/
noncomputable def auxEqInv (α β δ σ lam : ℝ) : ℝ :=
  if h : 0 ≤ α + β ∧ 0 < δ * σ then
    (existsUnique_auxEqLhs_eq h.1 h.2 lam).choose
  else 0

theorem auxEqInv_def :
    auxEqInv = fun α β δ σ lam ↦
      if h : 0 ≤ α + β ∧ 0 < δ * σ then
        (existsUnique_auxEqLhs_eq h.1 h.2 lam).choose
      else 0 := by
  unfold auxEqInv; rfl

@[simp]
theorem auxEqInv_apply (α β δ σ lam : ℝ) :
    auxEqInv α β δ σ lam =
      if h : 0 ≤ α + β ∧ 0 < δ * σ then
        (existsUnique_auxEqLhs_eq h.1 h.2 lam).choose
      else 0 := by
  unfold auxEqInv; rfl

/-- Right-inverse identity `auxEqLhs α β δ σ (auxEqInv α β δ σ lam) = lam`. -/
theorem auxEqLhs_auxEqInv {α β δ σ : ℝ} (hαβ : 0 ≤ α + β) (hδσ : 0 < δ * σ) (lam : ℝ) :
    auxEqLhs α β δ σ (auxEqInv α β δ σ lam) = lam := by
  have h : 0 ≤ α + β ∧ 0 < δ * σ := ⟨hαβ, hδσ⟩
  simp only [auxEqInv_apply, h]
  exact (existsUnique_auxEqLhs_eq hαβ hδσ lam).choose_spec.1

/-- Left-inverse identity `auxEqInv α β δ σ (auxEqLhs α β δ σ q) = q`. -/
theorem auxEqInv_auxEqLhs {α β δ σ : ℝ} (hαβ : 0 ≤ α + β) (hδσ : 0 < δ * σ) (q : ℝ) :
    auxEqInv α β δ σ (auxEqLhs α β δ σ q) = q :=
  (strictMono_auxEqLhs hαβ hδσ).injective
    (auxEqLhs_auxEqInv hαβ hδσ (auxEqLhs α β δ σ q))

/-- Characterization `auxEqInv α β δ σ lam = q ↔ auxEqLhs α β δ σ q = lam`. -/
theorem auxEqInv_eq_iff {α β δ σ : ℝ} (hαβ : 0 ≤ α + β) (hδσ : 0 < δ * σ) (lam q : ℝ) :
    auxEqInv α β δ σ lam = q ↔ auxEqLhs α β δ σ q = lam := by
  constructor
  · rintro rfl
    exact auxEqLhs_auxEqInv hαβ hδσ lam
  · rintro rfl
    exact auxEqInv_auxEqLhs hαβ hδσ q

theorem auxEqInv_half_add {α β δ σ : ℝ} (hαβ : 0 ≤ α + β) (hδσ : 0 < δ * σ) :
    auxEqInv α β δ σ ((α + β) / 2) = 0 :=
  (auxEqInv_eq_iff hαβ hδσ ((α + β) / 2) 0).mpr (auxEqLhs_zero α β δ σ)

/-- The inverse `λ ↦ Q_i(λ)` is strictly increasing when `0 ≤ α + β` and `0 < δ * σ`. -/
theorem strictMono_auxEqInv {α β δ σ : ℝ} (hαβ : 0 ≤ α + β) (hδσ : 0 < δ * σ) :
    StrictMono (auxEqInv α β δ σ) := by
  intro l₁ l₂ hl
  by_contra hle
  push Not at hle
  have hmono := (strictMono_auxEqLhs hαβ hδσ).monotone hle
  rw [auxEqLhs_auxEqInv hαβ hδσ l₂, auxEqLhs_auxEqInv hαβ hδσ l₁] at hmono
  linarith

/-! ### Explicit closed-form equilibrium and positivity threshold (Remark `rmrk:calculation`) -/

/-- Remark `rmrk:calculation` (uniqueness and explicit formula): any fixed point `p : Fin m → ℝ`
of the homogeneous best-reply dynamics satisfies `p i = (α - β) / (2 * δ)` for every agent `i`,
independently of `γ` and `σ`. -/
theorem eq_const_equilibrium_of_forall_bestReply_eq {m : ℕ} (hm : 0 < m)
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    {σ : Fin m → ℝ} (hσ : ∀ i : Fin m, 0 < σ i) {p : Fin m → ℝ}
    (hp : ∀ i : Fin m, bestReply α β γ δ (σ i) (p i) ((∑ j, p j) / m) = p i) :
    ∀ i : Fin m, p i = (α - β) / (2 * δ) := by
  have hαβ : 0 ≤ α + β := by linarith
  have hδσ : ∀ i : Fin m, 0 < δ * σ i := fun i ↦ mul_pos hδ (hσ i)
  set pBar : ℝ := (∑ j, p j) / m
  set q : Fin m → ℝ := fun i ↦ (p i - pBar) / σ i
  have hp_eq : ∀ i : Fin m, p i = pBar + σ i * q i := by
    intro i
    simp only [q]
    rw [mul_div_cancel₀ _ (hσ i).ne']
    ring
  have hsum_q : ∑ i : Fin m, σ i * q i = 0 := by
    have h1 : (∑ i : Fin m, σ i * q i) = ∑ i : Fin m, (p i - pBar) :=
      Finset.sum_congr rfl fun i _ ↦ by linarith [hp_eq i]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [pBar]
    field_simp [hm_ne]
    ring
  have haux_eq : ∀ i : Fin m, auxEqLhs α β δ (σ i) (q i) = α - δ * pBar := by
    intro i
    have hderiv := (bestReply_eq_iff hα hβ hγ hδ.le (hσ i) (p i) pBar (p i)).mp (hp i)
    rw [expectedCostDeriv_def] at hderiv
    change -α * (1 - stdNormalCdf (q i)) + β * stdNormalCdf (q i) +
      γ * (p i - p i) + δ * p i = 0 at hderiv
    rw [sub_self, mul_zero, add_zero, hp_eq i] at hderiv
    simp only [auxEqLhs_apply]
    linarith
  have hq_inv : ∀ i : Fin m, q i = auxEqInv α β δ (σ i) (α - δ * pBar) := fun i ↦
    ((auxEqInv_eq_iff hαβ (hδσ i) (α - δ * pBar) (q i)).mpr (haux_eq i)).symm
  let F : ℝ → ℝ := fun lam ↦ ∑ i : Fin m, σ i * auxEqInv α β δ (σ i) lam
  have hF_mono : StrictMono F := by
    intro l₁ l₂ hl
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, hm⟩, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left
        ((strictMono_auxEqInv hαβ (hδσ i)).monotone hl.le) (hσ i).le
    · exact mul_lt_mul_of_pos_left
        (strictMono_auxEqInv hαβ (hδσ ⟨0, hm⟩) hl) (hσ ⟨0, hm⟩)
  have hF_lam : F (α - δ * pBar) = 0 := by
    have hcongr : F (α - δ * pBar) = ∑ i : Fin m, σ i * q i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← hq_inv i]
    rw [hcongr, hsum_q]
  have hF_half : F ((α + β) / 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [auxEqInv_half_add hαβ (hδσ i), mul_zero]
  have hlam_eq : α - δ * pBar = (α + β) / 2 :=
    hF_mono.injective (hF_lam.trans hF_half.symm)
  have hpBar_val : pBar = (α - β) / (2 * δ) := by
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp [hδ_ne]
    linarith
  intro i
  have hqi : q i = 0 := by
    rw [hq_inv i, hlam_eq, auxEqInv_half_add hαβ (hδσ i)]
  rw [hp_eq i, hqi, mul_zero, add_zero, hpBar_val]

/-- Remark `rmrk:calculation` (if and only if characterization): `p : Fin m → ℝ` is a
homogeneous mean-field equilibrium if and only if `p i = (α - β) / (2 * δ)` for all `i`. -/
theorem forall_bestReply_eq_iff {m : ℕ} (hm : 0 < m)
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    {σ : Fin m → ℝ} (hσ : ∀ i : Fin m, 0 < σ i) (p : Fin m → ℝ) :
    (∀ i : Fin m, bestReply α β γ δ (σ i) (p i) ((∑ j, p j) / m) = p i) ↔
      ∀ i : Fin m, p i = (α - β) / (2 * δ) := by
  refine ⟨eq_const_equilibrium_of_forall_bestReply_eq hm hα hβ hγ hδ hσ, fun hp i ↦ ?_⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpBar : (∑ j : Fin m, p j) / m = (α - β) / (2 * δ) := by
    have hsum : (∑ j : Fin m, p j) = m * ((α - β) / (2 * δ)) := by
      simp [hp]
    rw [hsum]
    field_simp [hm_ne]
  rw [bestReply_eq_iff hα hβ hγ hδ.le (hσ i) (p i) ((∑ j, p j) / m) (p i),
    expectedCostDeriv_def, hpBar, hp i, sub_self, zero_div, stdNormalCdf_zero,
    mul_zero, add_zero]
  have hδ_ne : δ ≠ 0 := hδ.ne'
  field_simp [hδ_ne]
  ring

/-- Remark `rmrk:minimum` and Remark `rmrk:calculation`: the closed-form equilibrium price
`(α - β) / (2 * δ)` is strictly positive if and only if `β < α`. -/
theorem closedFormEquilibrium_pos_iff {α β δ : ℝ} (hδ : 0 < δ) :
    0 < (α - β) / (2 * δ) ↔ β < α := by
  rw [div_pos_iff_of_pos_right (by positivity : 0 < 2 * δ), sub_pos]

/-! ### Multi-cluster heterogeneous model (Section 3, `sec:simulations`) -/

/-- Regional arithmetic mean price `(1 / m) ∑ i, p i`. -/
noncomputable def regionalMeanPrice {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  (∑ i, p i) / m

theorem regionalMeanPrice_def {m : ℕ} :
    (regionalMeanPrice : (Fin m → ℝ) → ℝ) = fun p : Fin m → ℝ ↦ (∑ i, p i) / m := by
  unfold regionalMeanPrice; rfl

@[simp]
theorem regionalMeanPrice_apply {m : ℕ} (p : Fin m → ℝ) :
    regionalMeanPrice p = (∑ i, p i) / m := by
  unfold regionalMeanPrice; rfl

/-- Multi-cluster best-reply transition map `G : ℝ^m → ℝ^m`, where station `i` belongs to cluster
`clusterOf i : Fin K` with parameters `(α ν, β ν, γ ν, δ ν)` and idiosyncratic noise `σ i`. -/
noncomputable def clusterTransitionMap {K m : ℕ} (clusterOf : Fin m → Fin K)
    (α β γ δ : Fin K → ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ bestReply (α (clusterOf i)) (β (clusterOf i)) (γ (clusterOf i))
    (δ (clusterOf i)) (σ i) (p i) (regionalMeanPrice p)

theorem clusterTransitionMap_def {K m : ℕ} (clusterOf : Fin m → Fin K)
    (α β γ δ : Fin K → ℝ) (σ : Fin m → ℝ) :
    clusterTransitionMap clusterOf α β γ δ σ = fun (p : Fin m → ℝ) (i : Fin m) ↦
      bestReply (α (clusterOf i)) (β (clusterOf i)) (γ (clusterOf i))
        (δ (clusterOf i)) (σ i) (p i) (regionalMeanPrice p) := by
  unfold clusterTransitionMap; rfl

@[simp]
theorem clusterTransitionMap_apply {K m : ℕ} (clusterOf : Fin m → Fin K)
    (α β γ δ : Fin K → ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) (i : Fin m) :
    clusterTransitionMap clusterOf α β γ δ σ p i =
      bestReply (α (clusterOf i)) (β (clusterOf i)) (γ (clusterOf i))
        (δ (clusterOf i)) (σ i) (p i) (regionalMeanPrice p) := by
  unfold clusterTransitionMap; rfl

/-- Uniform `‖·‖_∞` contraction constant `L = max_i (γ_{ν(i)} + A_i) / (A_i + γ_{ν(i)} + δ_{ν(i)})`
with `A_i = (α_{ν(i)} + β_{ν(i)}) / (σ_i √(2π))`. -/
noncomputable def clusterContractionRate {K m : ℕ} (clusterOf : Fin m → Fin K)
    (α β γ δ : Fin K → ℝ) (σ : Fin m → ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    Real.toNNReal
      ((γ (clusterOf i) + ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π)))) /
        (((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
          γ (clusterOf i) + δ (clusterOf i)))

theorem clusterContractionRate_def {K m : ℕ} (clusterOf : Fin m → Fin K)
    (α β γ δ : Fin K → ℝ) (σ : Fin m → ℝ) :
    clusterContractionRate clusterOf α β γ δ σ =
      Finset.univ.sup fun i ↦
        Real.toNNReal
          ((γ (clusterOf i) + ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π)))) /
            (((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
              γ (clusterOf i) + δ (clusterOf i))) := by
  unfold clusterContractionRate; rfl

@[simp]
theorem clusterContractionRate_apply {K m : ℕ} (clusterOf : Fin m → Fin K)
    (α β γ δ : Fin K → ℝ) (σ : Fin m → ℝ) :
    clusterContractionRate clusterOf α β γ δ σ =
      Finset.univ.sup fun i ↦
        Real.toNNReal
          ((γ (clusterOf i) + ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π)))) /
            (((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
              γ (clusterOf i) + δ (clusterOf i))) := by
  unfold clusterContractionRate; rfl

private lemma exists_stdNormalCdf_sub_eq_mul (z₁ z₂ : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ (√(2 * π))⁻¹ ∧ stdNormalCdf z₁ - stdNormalCdf z₂ = s * (z₁ - z₂) := by
  have hcont_all : Continuous stdNormalCdf :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCdf x).continuousAt
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope stdNormalCdf stdNormalPdf hlt
      hcont_all.continuousOn fun x _ ↦ hasDerivAt_stdNormalCdf x
    refine ⟨stdNormalPdf c, stdNormalPdf_nonneg c, stdNormalPdf_le_inv_sqrt_two_pi c, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc
    linarith
  · exact ⟨0, le_rfl, by positivity, by ring⟩
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope stdNormalCdf stdNormalPdf hgt
      hcont_all.continuousOn fun x _ ↦ hasDerivAt_stdNormalCdf x
    refine ⟨stdNormalPdf c, stdNormalPdf_nonneg c, stdNormalPdf_le_inv_sqrt_two_pi c, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hc
    linarith

private lemma dist_bestReply_le {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hσ : 0 < σ) (pMinus₁ pBar₁ pMinus₂ pBar₂ : ℝ) :
    dist (bestReply α β γ δ σ pMinus₁ pBar₁) (bestReply α β γ δ σ pMinus₂ pBar₂) ≤
      ((γ + ((α + β) / (σ * √(2 * π)))) /
        (((α + β) / (σ * √(2 * π))) + γ + δ)) *
        max (dist pMinus₁ pMinus₂) (dist pBar₁ pBar₂) := by
  set q₁ := bestReply α β γ δ σ pMinus₁ pBar₁
  set q₂ := bestReply α β γ δ σ pMinus₂ pBar₂
  set z₁ := (q₁ - pBar₁) / σ
  set z₂ := (q₂ - pBar₂) / σ
  obtain ⟨s, hs0, hs_le, hs_eq⟩ := exists_stdNormalCdf_sub_eq_mul z₁ z₂
  set a := (α + β) * s / σ
  set A := (α + β) / (σ * √(2 * π))
  have ha0 : 0 ≤ a := by positivity
  have ha_le : a ≤ A := by
    calc
      (α + β) * s / σ ≤ (α + β) * (√(2 * π))⁻¹ / σ := by gcongr
      _ = (α + β) / (σ * √(2 * π)) := by
        rw [← div_eq_mul_inv, div_div, mul_comm (√(2 * π)) σ]
  have hcdf_term : (α + β) * (stdNormalCdf z₁ - stdNormalCdf z₂) =
      a * ((q₁ - q₂) - (pBar₁ - pBar₂)) := by
    rw [hs_eq]
    simp only [a, z₁, z₂]
    field_simp [hσ.ne']
    ring
  have hd1 := expectedCostDeriv_bestReply hα hβ hγ hδ.le hσ pMinus₁ pBar₁
  have hd2 := expectedCostDeriv_bestReply hα hβ hγ hδ.le hσ pMinus₂ pBar₂
  rw [expectedCostDeriv_def] at hd1 hd2
  change -α * (1 - stdNormalCdf z₁) + β * stdNormalCdf z₁ +
    γ * (q₁ - pMinus₁) + δ * q₁ = 0 at hd1
  change -α * (1 - stdNormalCdf z₂) + β * stdNormalCdf z₂ +
    γ * (q₂ - pMinus₂) + δ * q₂ = 0 at hd2
  have hid : (a + γ + δ) * (q₁ - q₂) = γ * (pMinus₁ - pMinus₂) + a * (pBar₁ - pBar₂) := by
    linarith
  have haγδ : 0 < a + γ + δ := by linarith
  have habs : (a + γ + δ) * |q₁ - q₂| ≤ (γ + a) * max |pMinus₁ - pMinus₂| |pBar₁ - pBar₂| := by
    calc
      (a + γ + δ) * |q₁ - q₂| = |(a + γ + δ) * (q₁ - q₂)| := by
        rw [abs_mul, abs_of_pos haγδ]
      _ = |γ * (pMinus₁ - pMinus₂) + a * (pBar₁ - pBar₂)| := by rw [hid]
      _ ≤ |γ * (pMinus₁ - pMinus₂)| + |a * (pBar₁ - pBar₂)| := abs_add_le _ _
      _ = γ * |pMinus₁ - pMinus₂| + a * |pBar₁ - pBar₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hγ, abs_of_nonneg ha0]
      _ ≤ γ * max |pMinus₁ - pMinus₂| |pBar₁ - pBar₂| +
            a * max |pMinus₁ - pMinus₂| |pBar₁ - pBar₂| := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = (γ + a) * max |pMinus₁ - pMinus₂| |pBar₁ - pBar₂| := by ring
  have hdiv : |q₁ - q₂| ≤ ((γ + a) / (a + γ + δ)) * max |pMinus₁ - pMinus₂| |pBar₁ - pBar₂| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ haγδ]
    linarith
  have hAγδ : 0 < A + γ + δ := by linarith
  have hrate : (γ + a) / (a + γ + δ) ≤ (γ + A) / (A + γ + δ) := by
    rw [div_le_div_iff₀ haγδ hAγδ]
    nlinarith
  simp only [Real.dist_eq]
  exact hdiv.trans (mul_le_mul_of_nonneg_right hrate (le_max_of_le_left (abs_nonneg _)))

private lemma dist_regionalMeanPrice_le {m : ℕ} (hm : 0 < m) (p₁ p₂ : Fin m → ℝ) :
    dist (regionalMeanPrice p₁) (regionalMeanPrice p₂) ≤ dist p₁ p₂ := by
  simp only [Real.dist_eq, regionalMeanPrice_apply]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub : (∑ i, p₁ i) / m - (∑ i, p₂ i) / m = (∑ i, (p₁ i - p₂ i)) / m := by
    rw [← sub_div, Finset.sum_sub_distrib]
  rw [hsub, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
  calc
    |∑ i : Fin m, (p₁ i - p₂ i)| ≤ ∑ i : Fin m, |p₁ i - p₂ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, dist p₁ p₂ := Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.dist_eq] using dist_le_pi_dist p₁ p₂ i
    _ = dist p₁ p₂ * m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Section 3 (`sec:simulations`): the multi-cluster best-reply map `clusterTransitionMap` is a
strict contraction on `(Fin m → ℝ, ‖·‖_∞)` with contraction factor `clusterContractionRate < 1`. -/
theorem contractingWith_clusterTransitionMap {K m : ℕ} (hm : 0 < m) (clusterOf : Fin m → Fin K)
    {α β γ δ : Fin K → ℝ} (hα : ∀ ν, 0 < α ν) (hβ : ∀ ν, 0 < β ν)
    (hγ : ∀ ν, 0 ≤ γ ν) (hδ : ∀ ν, 0 < δ ν) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    ContractingWith (clusterContractionRate clusterOf α β γ δ σ)
      (clusterTransitionMap clusterOf α β γ δ σ) := by
  let term : Fin m → ℝ≥0 := fun i ↦
    Real.toNNReal
      ((γ (clusterOf i) + ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π)))) /
        (((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
          γ (clusterOf i) + δ (clusterOf i)))
  have hterm_lt_one : ∀ i : Fin m, term i < 1 := by
    intro i
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    have hαi := hα (clusterOf i)
    have hβi := hβ (clusterOf i)
    have hγi := hγ (clusterOf i)
    have hδi := hδ (clusterOf i)
    have hσi := hσ i
    have hnonneg :
        0 ≤ (γ (clusterOf i) + ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π)))) /
          (((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
            γ (clusterOf i) + δ (clusterOf i)) := by positivity
    simp only [term, Real.coe_toNNReal _ hnonneg]
    have hden : 0 < ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
        γ (clusterOf i) + δ (clusterOf i) := by positivity
    rw [div_lt_one hden]
    linarith
  have hrate_lt_one : clusterContractionRate clusterOf α β γ δ σ < 1 := by
    rw [clusterContractionRate_apply, Finset.sup_lt_iff zero_lt_one]
    exact fun i _ ↦ hterm_lt_one i
  refine ⟨hrate_lt_one, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  have hnonneg_rhs : 0 ≤ (clusterContractionRate clusterOf α β γ δ σ : ℝ) * dist p₁ p₂ :=
    mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  rw [dist_pi_le_iff hnonneg_rhs]
  intro i
  have hαi := hα (clusterOf i)
  have hβi := hβ (clusterOf i)
  have hγi := hγ (clusterOf i)
  have hδi := hδ (clusterOf i)
  have hσi := hσ i
  have hq_nonneg :
      0 ≤ (γ (clusterOf i) + ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π)))) /
        (((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
          γ (clusterOf i) + δ (clusterOf i)) := by positivity
  have hle_rate : ((γ (clusterOf i) + ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π)))) /
      (((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
        γ (clusterOf i) + δ (clusterOf i))) ≤
      (clusterContractionRate clusterOf α β γ δ σ : ℝ) := by
    have hsup : term i ≤ clusterContractionRate clusterOf α β γ δ σ :=
      Finset.le_sup (Finset.mem_univ i)
    have hcoe := NNReal.coe_le_coe.mpr hsup
    simpa only [term, Real.coe_toNNReal _ hq_nonneg] using hcoe
  have hmax : max (dist (p₁ i) (p₂ i)) (dist (regionalMeanPrice p₁) (regionalMeanPrice p₂)) ≤
      dist p₁ p₂ :=
    max_le (dist_le_pi_dist p₁ p₂ i) (dist_regionalMeanPrice_le hm p₁ p₂)
  calc
    dist (clusterTransitionMap clusterOf α β γ δ σ p₁ i)
        (clusterTransitionMap clusterOf α β γ δ σ p₂ i) ≤
      ((γ (clusterOf i) + ((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π)))) /
        (((α (clusterOf i) + β (clusterOf i)) / (σ i * √(2 * π))) +
          γ (clusterOf i) + δ (clusterOf i))) *
        max (dist (p₁ i) (p₂ i)) (dist (regionalMeanPrice p₁) (regionalMeanPrice p₂)) :=
      dist_bestReply_le hαi hβi hγi hδi hσi (p₁ i) (regionalMeanPrice p₁) (p₂ i)
        (regionalMeanPrice p₂)
    _ ≤ (clusterContractionRate clusterOf α β γ δ σ : ℝ) * dist p₁ p₂ := by
      gcongr

/-- Section 3 (`sec:simulations`): existence and uniqueness of a mean-field equilibrium for the
`K`-cluster heterogeneous model. -/
theorem existsUnique_clusterMeanFieldEquilibrium {K m : ℕ} (hm : 0 < m)
    (clusterOf : Fin m → Fin K) {α β γ δ : Fin K → ℝ} (hα : ∀ ν, 0 < α ν)
    (hβ : ∀ ν, 0 < β ν) (hγ : ∀ ν, 0 ≤ γ ν) (hδ : ∀ ν, 0 < δ ν)
    {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    ∃! p : Fin m → ℝ, Function.IsFixedPt (clusterTransitionMap clusterOf α β γ δ σ) p := by
  have hc := contractingWith_clusterTransitionMap hm clusterOf hα hβ hγ hδ hσ
  exact ⟨ContractingWith.fixedPoint _ hc,
    ContractingWith.fixedPoint_isFixedPt hc,
    fun p hp ↦ ContractingWith.fixedPoint_unique hc hp⟩

/-! ### Block-partitioned `K`-cluster model and 3-cluster Trento calibration -/

/-- Canonical cluster assignment on `Fin (∑ ν, mCluster ν)` partitioning the `m` stations into
`K` contiguous blocks of cardinalities `mCluster ν`. -/
noncomputable def partitionClusterOf {K : ℕ} (mCluster : Fin K → ℕ) :
    Fin (∑ ν, mCluster ν) → Fin K :=
  fun i ↦ (finSigmaFinEquiv.symm i).1

theorem partitionClusterOf_def {K : ℕ} (mCluster : Fin K → ℕ) :
    partitionClusterOf mCluster = fun i : Fin (∑ ν, mCluster ν) ↦ (finSigmaFinEquiv.symm i).1 := by
  unfold partitionClusterOf; rfl

@[simp]
theorem partitionClusterOf_apply {K : ℕ} (mCluster : Fin K → ℕ) (i : Fin (∑ ν, mCluster ν)) :
    partitionClusterOf mCluster i = (finSigmaFinEquiv.symm i).1 := by
  unfold partitionClusterOf; rfl

/-- Each cluster `ν : Fin K` has cardinality `mCluster ν` under `partitionClusterOf`. -/
theorem card_filter_partitionClusterOf_eq {K : ℕ} (mCluster : Fin K → ℕ) (ν : Fin K) :
    (Finset.univ.filter fun i ↦ partitionClusterOf mCluster i = ν).card = mCluster ν := by
  symm
  rw [← Fintype.card_fin (mCluster ν), ← Finset.card_univ]
  refine Finset.card_bij (fun (j : Fin (mCluster ν)) _ ↦ finSigmaFinEquiv ⟨ν, j⟩) ?_ ?_ ?_
  · intro j _
    simp
  · intro j₁ _ j₂ _ h
    have h' := finSigmaFinEquiv.injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partitionClusterOf_apply] at hi
    refine ⟨hi ▸ (finSigmaFinEquiv.symm i).2, Finset.mem_univ _, ?_⟩
    have hpair : (⟨ν, hi ▸ (finSigmaFinEquiv.symm i).2⟩ : Σ μ, Fin (mCluster μ)) =
        finSigmaFinEquiv.symm i :=
      Sigma.ext hi.symm (by simp)
    rw [hpair, finSigmaFinEquiv.apply_symm_apply]

/-- Section 3 (`sec:simulations`): existence and uniqueness of a mean-field equilibrium for `K`
clusters of sizes `mCluster : Fin K → ℕ` and total population `m = ∑ ν, mCluster ν`. -/
theorem existsUnique_partitionedClusterEquilibrium {K : ℕ} (mCluster : Fin K → ℕ)
    (hm : 0 < ∑ ν, mCluster ν) {α β γ δ : Fin K → ℝ} (hα : ∀ ν, 0 < α ν)
    (hβ : ∀ ν, 0 < β ν) (hγ : ∀ ν, 0 ≤ γ ν) (hδ : ∀ ν, 0 < δ ν)
    {σ : Fin (∑ ν, mCluster ν) → ℝ} (hσ : ∀ i, 0 < σ i) :
    ∃! p : Fin (∑ ν, mCluster ν) → ℝ,
      Function.IsFixedPt (clusterTransitionMap (partitionClusterOf mCluster) α β γ δ σ) p :=
  existsUnique_clusterMeanFieldEquilibrium hm (partitionClusterOf mCluster) hα hβ hγ hδ hσ

/-- Cluster sizes `(m₀, m₁, m₂) = (64, 61, 48)` of the 3-cluster Autonomous Province of Trento
calibration (`1main.tex`, Table 1 `tab:parameters`). -/
def trentoClusterSizes : Fin 3 → ℕ := ![64, 61, 48]

theorem trentoClusterSizes_def : trentoClusterSizes = ![64, 61, 48] := by
  unfold trentoClusterSizes; rfl

@[simp]
theorem trentoClusterSizes_apply (ν : Fin 3) : trentoClusterSizes ν = ![64, 61, 48] ν := by
  unfold trentoClusterSizes; rfl

/-- Total number of petrol stations `m = 64 + 61 + 48 = 173` in the Trento dataset
(`1main.tex`, Section 3 `sec:simulations`). -/
theorem sum_trentoClusterSizes : ∑ ν : Fin 3, trentoClusterSizes ν = 173 := by
  decide

/-- Cluster assignment on `Fin 173` with cluster sizes `64, 61, 48`. -/
noncomputable def trentoClusterOf : Fin 173 → Fin 3 :=
  partitionClusterOf trentoClusterSizes ∘ finCongr sum_trentoClusterSizes.symm

theorem trentoClusterOf_def :
    trentoClusterOf =
      partitionClusterOf trentoClusterSizes ∘ finCongr sum_trentoClusterSizes.symm := by
  unfold trentoClusterOf; rfl

@[simp]
theorem trentoClusterOf_apply (i : Fin 173) :
    trentoClusterOf i =
      partitionClusterOf trentoClusterSizes (finCongr sum_trentoClusterSizes.symm i) := by
  unfold trentoClusterOf; rfl

/-- Each cluster `ν : Fin 3` in the Trento assignment has size `trentoClusterSizes ν`
(`64, 61, 48`). -/
theorem card_filter_trentoClusterOf_eq (ν : Fin 3) :
    (Finset.univ.filter fun i : Fin 173 ↦ trentoClusterOf i = ν).card =
      trentoClusterSizes ν := by
  rw [← card_filter_partitionClusterOf_eq trentoClusterSizes ν]
  refine Finset.card_bij (fun j _ ↦ finCongr sum_trentoClusterSizes.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, trentoClusterOf_apply] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  · intro j₁ _ j₂ _ h
    exact (finCongr sum_trentoClusterSizes.symm).injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hcast : finCongr sum_trentoClusterSizes.symm (finCongr sum_trentoClusterSizes i) = i := by
      ext; simp
    refine ⟨finCongr sum_trentoClusterSizes i, ?_, hcast⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [trentoClusterOf_apply, hcast]
    exact hi

/-- Fitted competition weights `(α₀, α₁, α₂) = (54.3, 67.2, 39.1)`
(`1main.tex`, Table 1 `tab:parameters`). -/
def trentoAlpha : Fin 3 → ℝ := ![54.3, 67.2, 39.1]

theorem trentoAlpha_def : trentoAlpha = ![54.3, 67.2, 39.1] := by
  unfold trentoAlpha; rfl

@[simp]
theorem trentoAlpha_apply (ν : Fin 3) : trentoAlpha ν = ![54.3, 67.2, 39.1] ν := by
  unfold trentoAlpha; rfl

/-- Fitted fidelity weights `(β₀, β₁, β₂) = (0.291, 0.287, 10.5)`
(`1main.tex`, Table 1 `tab:parameters`). -/
def trentoBeta : Fin 3 → ℝ := ![0.291, 0.287, 10.5]

theorem trentoBeta_def : trentoBeta = ![0.291, 0.287, 10.5] := by
  unfold trentoBeta; rfl

@[simp]
theorem trentoBeta_apply (ν : Fin 3) : trentoBeta ν = ![0.291, 0.287, 10.5] ν := by
  unfold trentoBeta; rfl

/-- Fitted reputation weights `(γ₀, γ₁, γ₂) = (0, 0, 0)` (`1main.tex`, Table 1 `tab:parameters`,
reporting `0` for the optimization lower bound `10^{-6}`). -/
def trentoGamma : Fin 3 → ℝ := ![0, 0, 0]

theorem trentoGamma_def : trentoGamma = ![0, 0, 0] := by
  unfold trentoGamma; rfl

@[simp]
theorem trentoGamma_apply (ν : Fin 3) : trentoGamma ν = ![0, 0, 0] ν := by
  unfold trentoGamma; rfl

/-- Fitted absolute price weights `(δ₀, δ₁, δ₂) = (13.2, 7.57, 20.4)`
(`1main.tex`, Table 1 `tab:parameters`). -/
def trentoDelta : Fin 3 → ℝ := ![13.2, 7.57, 20.4]

theorem trentoDelta_def : trentoDelta = ![13.2, 7.57, 20.4] := by
  unfold trentoDelta; rfl

@[simp]
theorem trentoDelta_apply (ν : Fin 3) : trentoDelta ν = ![13.2, 7.57, 20.4] ν := by
  unfold trentoDelta; rfl

/-- Section 3 (`sec:simulations`, Table 1 `tab:parameters`): joint parameter non-vacuity and
existence and uniqueness of the mean-field equilibrium on the 3-cluster Trento calibration
(`m = 173` stations, `m₀ = 64, m₁ = 61, m₂ = 48`) for any positive station noise vector
`σ : Fin 173 → ℝ`. -/
theorem existsUnique_trentoThreeClusterEquilibrium {σ : Fin 173 → ℝ}
    (hσ : ∀ i : Fin 173, 0 < σ i) :
    ∃! p : Fin 173 → ℝ,
      Function.IsFixedPt
        (clusterTransitionMap trentoClusterOf trentoAlpha trentoBeta trentoGamma trentoDelta σ)
        p := by
  have hα : ∀ ν : Fin 3, 0 < trentoAlpha ν := by
    intro ν; fin_cases ν <;> norm_num [trentoAlpha_apply]
  have hβ : ∀ ν : Fin 3, 0 < trentoBeta ν := by
    intro ν; fin_cases ν <;> norm_num [trentoBeta_apply]
  have hγ : ∀ ν : Fin 3, 0 ≤ trentoGamma ν := by
    intro ν; fin_cases ν <;> norm_num [trentoGamma_apply]
  have hδ : ∀ ν : Fin 3, 0 < trentoDelta ν := by
    intro ν; fin_cases ν <;> norm_num [trentoDelta_apply]
  exact existsUnique_clusterMeanFieldEquilibrium (by decide : 0 < 173)
    trentoClusterOf hα hβ hγ hδ hσ

/-- Remark `rmrk:calculation` (in terms of `IsMeanFieldEquilibrium`): for `0 < m`, `α, β, δ > 0`,
`γ ≥ 0`, and `σ_i > 0`, `p : Fin m → ℝ` is a mean-field equilibrium if and only if
`p i = (α - β) / (2 * δ)` for all `i`. -/
theorem isMeanFieldEquilibrium_iff_eq_const {m : ℕ} (hm : 0 < m) {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) {σ : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) (p : Fin m → ℝ) :
    IsMeanFieldEquilibrium α β γ δ σ p ↔ ∀ i, p i = (α - β) / (2 * δ) := by
  rw [isMeanFieldEquilibrium_iff]
  simp only [transitionMap_apply, meanPrice_def]
  exact forall_bestReply_eq_iff hm hα hβ hγ hδ hσ p

/-- Explicit formula `(α - β) / (2 * δ)` for the unique Banach fixed point of `transitionMap`. -/
theorem fixedPoint_transitionMap_eq {m : ℕ} (hm : 0 < m) {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) {σ : Fin m → ℝ}
    (hσ : ∀ i, 0 < σ i) :
    (contractingWith_transitionMap hm hα hβ hγ hδ hσ).fixedPoint
        (transitionMap α β γ δ σ) =
      fun _ ↦ (α - β) / (2 * δ) := by
  symm
  have heq : IsMeanFieldEquilibrium α β γ δ σ (fun _ ↦ (α - β) / (2 * δ)) :=
    (isMeanFieldEquilibrium_iff_eq_const hm hα hβ hγ hδ hσ _).mpr fun _ ↦ rfl
  rw [isMeanFieldEquilibrium_def] at heq
  exact (contractingWith_transitionMap hm hα hβ hγ hδ hσ).fixedPoint_unique heq

/-- The homogeneous transition map `transitionMap` coincides with the single-cluster (`K = 1`)
specialization of `clusterTransitionMap`. -/
theorem clusterTransitionMap_one_eq_transitionMap {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) :
    clusterTransitionMap (fun _ : Fin m ↦ (0 : Fin 1))
      (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ δ) σ =
      transitionMap α β γ δ σ := by
  ext p i
  simp only [clusterTransitionMap_apply, transitionMap_apply, regionalMeanPrice_def,
    meanPrice_def]

end Papers.arxiv_2605_24241
