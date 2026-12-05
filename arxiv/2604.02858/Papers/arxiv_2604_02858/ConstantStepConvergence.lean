module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang,
   Zheming Wang, "Random Reshuffling-Based Distributed Nash Equilibrium Seeking",
   arXiv:2604.02858 (v2), https://arxiv.org/abs/2604.02858v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02858.PartialInfoEpochBound
public import Papers.arxiv_2604_02858.NetworkDisagreement
public import Papers.arxiv_2604_02858.NetworkMatrix
public import Papers.arxiv_2604_02858.ProbabilisticFiltration
public import Papers.arxiv_2604_02858.ProblemSetup

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Constant-Stepsize Convergence of Algorithm 1 (Theorem 1)

Formalizes the constant-stepsize mean-square neighborhood convergence theorem (`alphaBarP`,
`constRhoX`, and `partialInfo_constant_convergence`, Theorem 1) for distributed
partial-decision-information random reshuffling (Algorithm 1) in `arXiv:2604.02858v2`
(`autosam1.tex`, Section 3.3 `\label{thm:partial_constant}`,
lines 676–728, and Appendix C, lines 1263–1334) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2604_02858.alphaBarP`, `Papers.arxiv_2604_02858.alphaBarP_def`,
  `Papers.arxiv_2604_02858.alphaBarP_apply`, `Papers.arxiv_2604_02858.alphaBarP_pos`:
  constant-stepsize upper threshold
  $\bar{\alpha}_{\mathrm{p}} = \min\{\bar{\alpha}_Y, \mu / (m L^2), 1 / (2 m \mu)\}$.
- `Papers.arxiv_2604_02858.constRhoX`, `Papers.arxiv_2604_02858.constRhoX_def`,
  `Papers.arxiv_2604_02858.constRhoX_apply`,
  `Papers.arxiv_2604_02858.three_fourths_le_constRhoX`,
  `Papers.arxiv_2604_02858.constRhoX_pos`, `Papers.arxiv_2604_02858.constRhoX_lt_one`:
  one-epoch action contraction factor $\rho_X = 1 - m \mu \alpha / 2$.
- `partialInfo_constant_convergence`: Theorem 1, establishing explicit non-asymptotic decision
  and consensus
  bounds and the $\mathcal{O}(\alpha^2)$ mean-square $\limsup$ neighborhood.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2604_02858

/-! ### Constant-Stepsize Threshold and Contraction Factor -/

section ConstantStepDefs

/-- Constant-stepsize upper threshold
$\bar{\alpha}_{\mathrm{p}} = \min\{\bar{\alpha}_Y, \mu / (m L^2), 1 / (2 m \mu)\}$. -/
noncomputable def alphaBarP (R Y : ℝ) (n m : ℕ) (q M_Y μ L : ℝ) : ℝ :=
  min (alphaBarY R Y n m q M_Y) (min (μ / ((m : ℝ) * L ^ 2)) (1 / (2 * (m : ℝ) * μ)))

/-- Definitional unfolding of `alphaBarP`. -/
theorem alphaBarP_def :
    alphaBarP = fun (R Y : ℝ) (n m : ℕ) (q M_Y μ L : ℝ) ↦
      min (alphaBarY R Y n m q M_Y) (min (μ / ((m : ℝ) * L ^ 2)) (1 / (2 * (m : ℝ) * μ))) := by
  rfl

/-- Evaluation formula for `alphaBarP`. -/
@[simp, grind =]
theorem alphaBarP_apply (R Y : ℝ) (n m : ℕ) (q M_Y μ L : ℝ) :
    alphaBarP R Y n m q M_Y μ L =
      min (alphaBarY R Y n m q M_Y) (min (μ / ((m : ℝ) * L ^ 2)) (1 / (2 * (m : ℝ) * μ))) := by
  rfl

/-- Positivity of `alphaBarP` when all parameters satisfy their strict positivity conditions and
`0 ≤ q < 1`. -/
theorem alphaBarP_pos {R Y : ℝ} {n m : ℕ} {q M_Y μ L : ℝ} (hR : 0 < R) (hY : 0 < Y)
    (hn : 0 < n) (hm : 0 < m) (hq_nn : 0 ≤ q) (hq_lt : q < 1) (hMY : 0 < M_Y)
    (hμ : 0 < μ) (hL : 0 < L) :
    0 < alphaBarP R Y n m q M_Y μ L := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [alphaBarP_apply]
  exact lt_min (alphaBarY_pos hR hY hn hm hq_nn hq_lt hMY) (lt_min (by positivity) (by positivity))

/-- One-epoch decision contraction factor $\rho_X = 1 - m \mu \alpha / 2$. -/
noncomputable def constRhoX (m : ℕ) (μ α : ℝ) : ℝ := 1 - (m : ℝ) * μ * α / 2

/-- Definitional unfolding of `constRhoX`. -/
theorem constRhoX_def :
    constRhoX = fun (m : ℕ) (μ α : ℝ) ↦ 1 - (m : ℝ) * μ * α / 2 := by
  rfl

/-- Evaluation formula for `constRhoX`. -/
@[simp, grind =]
theorem constRhoX_apply (m : ℕ) (μ α : ℝ) :
    constRhoX m μ α = 1 - (m : ℝ) * μ * α / 2 := by
  rfl

/-- Lower bound `3 / 4 ≤ constRhoX m μ α` under `0 < m`, `0 < μ`, and `α ≤ 1 / (2 * m * μ)`. -/
theorem three_fourths_le_constRhoX {m : ℕ} {μ α : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    (hα : α ≤ 1 / (2 * (m : ℝ) * μ)) :
    3 / 4 ≤ constRhoX m μ α := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : (m : ℝ) * μ * α ≤ 1 / 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ) * μ)).mp hα
    linarith
  rw [constRhoX_apply]
  linarith

/-- Strict positivity `0 < constRhoX m μ α` under `0 < m`, `0 < μ`, and `α ≤ 1 / (2 * m * μ)`. -/
theorem constRhoX_pos {m : ℕ} {μ α : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    (hα : α ≤ 1 / (2 * (m : ℝ) * μ)) :
    0 < constRhoX m μ α :=
  lt_of_lt_of_le (by norm_num) (three_fourths_le_constRhoX hm hμ hα)

/-- Strict upper bound `constRhoX m μ α < 1` when `0 < m`, `0 < μ`, and `0 < α`. -/
theorem constRhoX_lt_one {m : ℕ} {μ α : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hα : 0 < α) :
    constRhoX m μ α < 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [constRhoX_apply]
  linarith [show 0 < (m : ℝ) * μ * α / 2 by positivity]

end ConstantStepDefs

/-! ### Auxiliary Unrolling and Asymptotic Decay Lemmas -/

section Helpers

private lemma geom_rec_linear_le {r u₀ : ℝ} (hr : 0 ≤ r) {u d : ℕ → ℝ}
    (h0 : u 0 ≤ u₀) (hstep : ∀ k, u (k + 1) ≤ r * u k + d k) (K : ℕ) :
    u K ≤ r ^ K * u₀ + ∑ k ∈ Finset.range K, r ^ (K - 1 - k) * d k := by
  induction K with
  | zero => simpa using h0
  | succ K ih =>
    have hmul := mul_le_mul_of_nonneg_left ih hr
    have hsplit : ∑ k ∈ Finset.range (K + 1), r ^ (K - k) * d k =
        r * (∑ k ∈ Finset.range K, r ^ (K - 1 - k) * d k) + d K := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (· + d K) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hk_lt : k < K := Finset.mem_range.mp hk
      rw [show K - k = (K - 1 - k) + 1 by omega, pow_succ', mul_assoc]
    simp only [Nat.add_sub_cancel]
    rw [hsplit, pow_succ']
    linarith [hstep K]

private lemma sum_reflect_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ (K - 1 - k) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrefl : ∑ k ∈ Finset.range K, r ^ (K - 1 - k) = ∑ k ∈ Finset.range K, r ^ k :=
    Finset.sum_range_reflect (fun k ↦ r ^ k) K
  rw [hrefl, le_div_iff₀ h1r, geom_sum_mul_neg]
  exact sub_le_self 1 (pow_nonneg hr0 K)

private lemma sum_reflect_mix_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ (K - 1 - k) * s ^ k ≤ (K : ℝ) * (max r s) ^ (K - 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · set ρ := max r s
    have hρ : 0 ≤ ρ := hr.trans (le_max_left r s)
    calc ∑ k ∈ Finset.range K, r ^ (K - 1 - k) * s ^ k
        ≤ ∑ k ∈ Finset.range K, ρ ^ (K - 1 - k) * ρ ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul
            (pow_le_pow_left₀ hr (le_max_left r s) _)
            (pow_le_pow_left₀ hs (le_max_right r s) _)
            (pow_nonneg hs _) (pow_nonneg hρ _)
      _ = ∑ _k ∈ Finset.range K, ρ ^ (K - 1) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < K := Finset.mem_range.mp hk
          rw [← pow_add, show K - 1 - k + k = K - 1 by omega]
      _ = (K : ℝ) * ρ ^ (K - 1) := by simp

private lemma limsup_const_convergence_le {A : ℕ → ℝ} {ρ_X ρ_bar C₁ C₂ α init : ℝ}
    (hA_nn : ∀ K, 0 ≤ A K) (hρX0 : 0 ≤ ρ_X) (hρX1 : ρ_X < 1)
    (hρb0 : 0 ≤ ρ_bar) (hρb1 : ρ_bar < 1)
    (hA_le : ∀ K : ℕ, A K ≤ ρ_X ^ K * init + C₁ * α ^ 2 + C₂ * α * (K : ℝ) * ρ_bar ^ (K - 1)) :
    Filter.limsup A Filter.atTop ≤ C₁ * α ^ 2 := by
  have h1 : Tendsto (fun K : ℕ ↦ ρ_X ^ K * init) atTop (𝓝 (0 * init)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρX0 hρX1).mul_const init
  have h2 : Tendsto (fun _ : ℕ ↦ C₁ * α ^ 2) atTop (𝓝 (C₁ * α ^ 2)) := tendsto_const_nhds
  have h3_shift : Tendsto (fun k : ℕ ↦ C₂ * α * ((k + 1 : ℕ) : ℝ) * ρ_bar ^ (k + 1 - 1))
      atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hρb0 hρb1
    have hmulp := tendsto_self_mul_const_pow_of_lt_one hρb0 hρb1
    have hsum : Tendsto (fun k : ℕ ↦ (C₂ * α) * ((k : ℝ) * ρ_bar ^ k) + (C₂ * α) * ρ_bar ^ k)
        atTop (𝓝 ((C₂ * α) * 0 + (C₂ * α) * 0)) :=
      (hmulp.const_mul (C₂ * α)).add (hpow.const_mul (C₂ * α))
    rw [mul_zero, add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have h3 : Tendsto (fun K : ℕ ↦ C₂ * α * (K : ℝ) * ρ_bar ^ (K - 1)) atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp h3_shift
  have hbound_tendsto :
      Tendsto (fun K : ℕ ↦ ρ_X ^ K * init + C₁ * α ^ 2 + C₂ * α * (K : ℝ) * ρ_bar ^ (K - 1))
        atTop (𝓝 (C₁ * α ^ 2)) := by
    simpa only [zero_mul, zero_add, add_zero] using (h1.add h2).add h3
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop A :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) hA_nn
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hA_le) hcob
    hbound_tendsto.isBoundedUnder_le).trans_eq hbound_tendsto.limsup_eq

end Helpers

/-! ### Theorem 1: Constant-Stepsize Convergence of Algorithm 1 -/

section Theorem1

/-- **Theorem 1 (`\label{thm:partial_constant}`, constant-stepsize convergence of Algorithm 1)**:
for any constant stepsize `0 < α ≤ alphaBarP R Y n m q (G_R + max L_x L_y * Y) μ (max L_x L_y)`,
the contraction rates satisfy `0 < ρ_X < 1` and `0 < ρ_bar < 1`, and there exist constants
`C₁, C₂ > 0` independent of `K` and `α` such that the expected squared decision error obeys
both the finite-epoch bound and the `O(α^2)` `limsup` neighborhood bound, while the expected
squared consensus disagreement obeys the geometric-plus-`O(α^2)` neighborhood bound. -/
theorem partialInfo_constant_convergence {n m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ jointActionSet Ω)
    (hnash : GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp xStar))
    (hdiff : ∀ i ℓ, DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp xStar)) (xStar i))
    (hconv_cost : ∀ i ℓ, ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp xStar)))
    {R Y μ L_x L_y G_R : ℝ} (hR : 0 ≤ R) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y) (hG_nn : 0 ≤ G_R)
    (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointActionSet Ω) μ (pseudoGrad f))
    (hlip_x : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ∀ z ∈ localActionSet Ω R,
      ‖compPseudoGrad f q x - compPseudoGrad f q z‖ ≤ L_x * ‖x - z‖)
    (hlip_y : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
      ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤ L_y * ‖y₁ - y₂‖)
    (hG : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f q x‖ ≤ G_R)
    {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) (w : ℕ → ℝ)
    (hcontr : ∀ j, ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w j • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx₀ : x₀ ∈ jointActionSet Ω) (hy₀ : ‖disagreement y₀ x₀‖ ≤ Y) :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {α : ℝ}, 0 < α → α ≤ alphaBarP R Y n m q (G_R + max L_x L_y * Y) μ (max L_x L_y) →
        let ρ_X := constRhoX m μ α
        let r_Y := consensusRY m (consensusS q)
        let ρ_bar := max ρ_X r_Y
        let c_Y := consensusCY n q (G_R + max L_x L_y * Y)
        let D_Y := consensusDY n m (consensusS q) c_Y (G_R + max L_x L_y * Y)
        let iter := fun j (ω : CanonProbSpace n m) ↦ partialInfoIterates A Ω hne hcomp hconv
          (partialGrad f) (fun i ↦ canonEpochPerm n m i ω) (fun _ ↦ α) w (x₀, y₀) j
        (0 < ρ_X ∧ ρ_X < 1) ∧
        (0 < ρ_bar ∧ ρ_bar < 1) ∧
        (∀ K : ℕ,
          ∫ ω, ‖(iter K ω).1 - xStar‖ ^ 2 ∂canonProbMeasure n m ≤
            ρ_X ^ K * ‖x₀ - xStar‖ ^ 2 + C₁ * α ^ 2 + C₂ * α * (K : ℝ) * ρ_bar ^ (K - 1)) ∧
        Filter.limsup (fun K : ℕ ↦
          ∫ ω, ‖(iter K ω).1 - xStar‖ ^ 2 ∂canonProbMeasure n m) Filter.atTop ≤ C₁ * α ^ 2 ∧
        (∀ K : ℕ,
          ∫ ω, ‖disagreement (iter K ω).2 (iter K ω).1‖ ^ 2 ∂canonProbMeasure n m ≤
            r_Y ^ K * ‖disagreement y₀ x₀‖ ^ 2 + (D_Y / (1 - r_Y)) * α ^ 2) := by
  let L := max L_x L_y
  let M_Y := G_R + L * Y
  let s := consensusS q
  let c_Y := consensusCY n q M_Y
  let S_m := consensusSm m s
  let T_m := consensusTm m s
  let r_Y := consensusRY m s
  let D_Y := consensusDY n m s c_Y M_Y
  let C_e := epochDecisionCE m L M_Y c_Y T_m
  let C_b := epochDecisionCB m L S_m
  let D_A := (2 / ((m : ℝ) * μ)) * (C_e + C_b * D_Y / (1 - r_Y))
  let B₀ := ‖disagreement y₀ x₀‖ ^ 2
  let D_B := 2 * C_b * B₀ / ((m : ℝ) * μ)
  let C₁ := max (2 * D_A / ((m : ℝ) * μ)) 1
  let C₂ := max D_B 1
  have hm_pos_nat : 0 < m := hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_ico := consensusS_mem_Ico hq_nn hq_lt
  have hs_nn : 0 ≤ s := by linarith [hs_ico.1]
  have hrY_pos : 0 < r_Y := consensusRY_pos m hs_nn
  have hrY_lt : r_Y < 1 := consensusRY_lt_one hm hs_nn hs_ico.2
  have h1rY_pos : 0 < 1 - r_Y := sub_pos.mpr hrY_lt
  have hcY_nn : 0 ≤ c_Y := consensusCY_nonneg n hq_nn hq_lt M_Y
  have hSm_nn : 0 ≤ S_m := consensusSm_nonneg m hs_nn hs_ico.2
  have hTm_nn : 0 ≤ T_m := consensusTm_nonneg m hs_nn
  have hDY_nn : 0 ≤ D_Y := consensusDY_nonneg n m hs_nn hs_ico.2 hcY_nn M_Y
  have hCe_nn : 0 ≤ C_e := epochDecisionCE_nonneg m L M_Y hcY_nn hTm_nn
  have hCb_nn : 0 ≤ C_b := epochDecisionCB_nonneg m L hSm_nn
  have hDA_nn : 0 ≤ D_A := by dsimp only [D_A]; positivity
  have hDB_nn : 0 ≤ D_B := by dsimp only [D_B, B₀]; positivity
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun {α} hα_pos hα_le ↦ ?_⟩
  intro ρ_X r_Y' ρ_bar c_Y' D_Y' iter
  have hα_le' : α ≤ min (alphaBarY R Y n m q M_Y)
      (min (μ / ((m : ℝ) * L ^ 2)) (1 / (2 * (m : ℝ) * μ))) := by
    simpa only [alphaBarP_apply] using hα_le
  have hα_barY : α ≤ alphaBarY R Y n m q M_Y := hα_le'.trans (min_le_left _ _)
  have hα_mu : α ≤ 1 / (2 * (m : ℝ) * μ) :=
    hα_le'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρX_pos : 0 < ρ_X := constRhoX_pos hm_pos_nat hμ hα_mu
  have hρX_lt : ρ_X < 1 := constRhoX_lt_one hm_pos_nat hμ hα_pos
  have hρbar_pos : 0 < ρ_bar := lt_of_lt_of_le hρX_pos (le_max_left _ _)
  have hρbar_lt : ρ_bar < 1 := max_lt hρX_lt hrY_lt
  let A_seq : ℕ → ℝ := fun j ↦ ∫ ω, ‖(iter j ω).1 - xStar‖ ^ 2 ∂canonProbMeasure n m
  let B_seq : ℕ → ℝ := fun j ↦
    ∫ ω, ‖disagreement (iter j ω).2 (iter j ω).1‖ ^ 2 ∂canonProbMeasure n m
  have hB0 : B_seq 0 = B₀ :=
    partialInfo_disagreement_sq_zero A Ω hne hcomp hconv (partialGrad f) (fun _ ↦ α) w x₀ y₀
  have hA0 : A_seq 0 = ‖x₀ - xStar‖ ^ 2 :=
    partialInfo_action_sq_zero A Ω hne hcomp hconv (partialGrad f) (fun _ ↦ α) w x₀ y₀ xStar
  have hB_bound : ∀ k : ℕ, B_seq k ≤ r_Y ^ k * B₀ + (D_Y / (1 - r_Y)) * α ^ 2 := fun k ↦ by
    have hb := partialInfo_const_disagreement_bound hm hne hcomp hconv hR hG_nn hLy hG hlip_y
      hq_nn hq_lt hα_pos.le hα_barY w hcontr hx₀ hy₀ k
    dsimp only at hb
    rwa [← hB0]
  have hA_step : ∀ k : ℕ, A_seq (k + 1) ≤ ρ_X * A_seq k + (D_A * α ^ 3 + D_B * α * r_Y ^ k) :=
      fun k ↦ by
    have hcontr_k := partialInfo_oneEpoch_action_contraction hm hne hcomp hconv hxStar hnash hdiff
      hconv_cost hR hLx hLy hG_nn hstrong hlip_x hlip_y hG hμ hq_nn hq_lt (fun _ ↦ α) w
      (fun _ ↦ hα_pos.le) (fun _ ↦ hα_barY) hcontr hx₀ hy₀ k hα_pos hα_le'
    dsimp only at hcontr_k
    have hcoeff_nn : 0 ≤ (2 * C_b / ((m : ℝ) * μ)) * α := by positivity
    have hB_scaled := mul_le_mul_of_nonneg_left (hB_bound k) hcoeff_nn
    have hne_m : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hne_mu : μ ≠ 0 := hμ.ne'
    have hne_rY : 1 - r_Y ≠ 0 := h1rY_pos.ne'
    have halg : (2 * C_e / ((m : ℝ) * μ)) * α ^ 3 +
        (2 * C_b / ((m : ℝ) * μ)) * α * (r_Y ^ k * B₀ + (D_Y / (1 - r_Y)) * α ^ 2) =
        D_A * α ^ 3 + D_B * α * r_Y ^ k := by
      dsimp only [D_A, D_B]; field_simp; ring
    have hρ_eq : 1 - (m : ℝ) * μ * α / 2 = ρ_X := (constRhoX_apply m μ α).symm
    dsimp only [A_seq, B_seq]
    rw [← hρ_eq]
    linarith [hcontr_k, hB_scaled, halg]
  have hA_bound : ∀ K : ℕ, A_seq K ≤
      ρ_X ^ K * ‖x₀ - xStar‖ ^ 2 + C₁ * α ^ 2 + C₂ * α * (K : ℝ) * ρ_bar ^ (K - 1) :=
      fun K ↦ by
    have hunroll := geom_rec_linear_le hρX_pos.le hA0.le hA_step K
    have hsplit : ∑ k ∈ Finset.range K, ρ_X ^ (K - 1 - k) * (D_A * α ^ 3 + D_B * α * r_Y ^ k) =
        (D_A * α ^ 3) * (∑ k ∈ Finset.range K, ρ_X ^ (K - 1 - k)) +
        (D_B * α) * (∑ k ∈ Finset.range K, ρ_X ^ (K - 1 - k) * r_Y ^ k) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hgeom_sum : (D_A * α ^ 3) * (∑ k ∈ Finset.range K, ρ_X ^ (K - 1 - k)) ≤ C₁ * α ^ 2 := by
      have hs1 := mul_le_mul_of_nonneg_left (sum_reflect_geom_le hρX_pos.le hρX_lt K)
        (by positivity : 0 ≤ D_A * α ^ 3)
      have hne_m : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hne_mu : μ ≠ 0 := hμ.ne'
      have hne_α : α ≠ 0 := hα_pos.ne'
      have h1ρ : 1 - ρ_X = (m : ℝ) * μ * α / 2 := by
        dsimp only [ρ_X]; rw [constRhoX_apply]; ring
      have heq : D_A * α ^ 3 * (1 / (1 - ρ_X)) = (2 * D_A / ((m : ℝ) * μ)) * α ^ 2 := by
        rw [h1ρ]; field_simp
      have hC₁_le : (2 * D_A / ((m : ℝ) * μ)) * α ^ 2 ≤ C₁ * α ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg α)
      exact hs1.trans (heq.trans_le hC₁_le)
    have hmix_sum : (D_B * α) * (∑ k ∈ Finset.range K, ρ_X ^ (K - 1 - k) * r_Y ^ k) ≤
        C₂ * α * (K : ℝ) * ρ_bar ^ (K - 1) := by
      have hs2 := mul_le_mul_of_nonneg_left
        (sum_reflect_mix_le hρX_pos.le hrY_pos.le K) (by positivity : 0 ≤ D_B * α)
      have hC₂_le :
          D_B * α * ((K : ℝ) * ρ_bar ^ (K - 1)) ≤ C₂ * α * (K : ℝ) * ρ_bar ^ (K - 1) := by
        have hmul := mul_le_mul_of_nonneg_right (le_max_left D_B 1)
          (mul_nonneg hα_pos.le
            (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg hρbar_pos.le (K - 1))))
        simpa only [mul_assoc] using hmul
      exact hs2.trans hC₂_le
    rw [hsplit] at hunroll
    linarith
  have hA_nn : ∀ K : ℕ, 0 ≤ A_seq K := fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hlimsup : Filter.limsup A_seq Filter.atTop ≤ C₁ * α ^ 2 :=
    limsup_const_convergence_le hA_nn hρX_pos.le hρX_lt hρbar_pos.le hρbar_lt hA_bound
  exact ⟨⟨hρX_pos, hρX_lt⟩, ⟨hρbar_pos, hρbar_lt⟩, hA_bound, hlimsup, hB_bound⟩

end Theorem1

end Papers.arxiv_2604_02858
