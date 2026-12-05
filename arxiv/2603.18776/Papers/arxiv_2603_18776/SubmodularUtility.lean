module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Nicholas Brendle, Joel T.
   Johnson, David Starobinski, "Physics-grounded Mechanism Design for Spectrum Sharing between
   Passive and Active Users", arXiv:2603.18776, https://arxiv.org/abs/2603.18776v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_18776.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Shadow Prices and Monotone Submodular Retrieval Utility (`arXiv:2603.18776v1`)

Formalization of Section V-A (*Phase I: Continuous Relaxation and Shadow Prices*, Eqs. (14)–(15)),
Section V-B (*Phase II: Submodularity of Discrete Utility*, Eq. (16) and
Proposition `\ref{prop:submodular}`), and Appendix B (*Proof of Monotonicity and Submodularity*,
Eqs. (18)–(22)) of Jiguang Yu, Nicholas Brendle, Joel T. Johnson, and David Starobinski,
*"Physics-grounded Mechanism Design for Spectrum Sharing between Passive and Active Users"*
(`arXiv:2603.18776v1`), proved under standard Lean axioms.

## Main declarations

1. **Phase I — Continuous relaxation, Lagrangian convexity, KKT stationarity, and shadow prices**:
   - `Papers.arxiv_2603_18776.posBandwidthSet`, `convex_posBandwidthSet`: positive bandwidth
     orthant `{B : J → ℝ | ∀ j, 0 < B j}` and its convexity.
   - `RadiometerSystem.contRetrievalVar`, `RadiometerSystem.contRetrievalVar_effectiveBandwidth`,
     `RadiometerSystem.convexOn_contRetrievalVar`: continuous retrieval variance `Var[ŷ_k](B)`
     and its convexity on `posBandwidthSet J`.
   - `RadiometerSystem.contLagrangian`, `RadiometerSystem.convexOn_contLagrangian`: continuous
     procurement Lagrangian `L(B, λ)` and its convexity for `λ ≥ 0`.
   - `RadiometerSystem.shadowPrice`, `RadiometerSystem.shadowPrice_nonneg`,
     `RadiometerSystem.shadowPrice_anti_of_pos`, `RadiometerSystem.antitoneOn_shadowPrice`,
     `RadiometerSystem.hasDerivAt_weightedContVar`,
     `RadiometerSystem.deriv_weightedContVar_eq_neg_shadowPrice`,
     `RadiometerSystem.abs_deriv_weightedContVar_eq_shadowPrice`,
     `RadiometerSystem.hasDerivAt_contLagrangian`,
     `RadiometerSystem.cTot_deriv_eq_shadowPrice_of_minOn_posBandwidthSet`: marginal value density
     (shadow price) `v_j(λ, B_j) = ∑ k, λ_k c_{k,j}^2 κ_j / (τ B_j^2)`, exact partial-derivative
     identity, first-order Lagrangian stationarity condition equating marginal bandwidth cost to
     the shadow price at any interior minimizer on `posBandwidthSet J`, non-negativity, and
     antitonicity on `(0, ∞)`.
2. **Phase II & Appendix B — Channel utility proxy and monotone submodularity**:
   - `RadiometerSystem.channelUtilityProxy`, `RadiometerSystem.channelUtilityProxy_mono`,
     `RadiometerSystem.channelUtilityProxy_lt_insert`,
     `RadiometerSystem.marginalReturn_channelUtilityProxy_of_notMem`,
     `RadiometerSystem.channelUtilityProxy_submodular`: single-channel utility proxy
     `u_j(S) = -1 / B_j(S)`, strict monotonicity when `j(z) = j` and `Δb_z > 0`, closed-form
     marginal gain `\eqref{eq:marginal_gain_explicit}`, and diminishing returns.
   - `RadiometerSystem.discreteUtilityWithBase`, `RadiometerSystem.discreteUtility`,
     `RadiometerSystem.discreteUtility_empty`, `RadiometerSystem.discreteUtility_nonneg`,
     `RadiometerSystem.discreteUtilityWithBase_nonneg`,
     `RadiometerSystem.discreteUtility_mono`, `RadiometerSystem.discreteUtility_submodular`,
     `RadiometerSystem.discreteUtility_isPolymatroidFn`,
     `RadiometerSystem.marginalReturn_discreteUtility_of_notMem`: discrete variance-reduction
     utility `F(S)`, closed-form channel-wise marginal gain, and
     Proposition `\ref{prop:submodular}`.

## Source correspondence

Corresponds to Section V-A–B and Appendix B of `techreport.tex`
(`arXiv:2603.18776v1`):
- `\eqref{eq:Lagrangian}`: `RadiometerSystem.contRetrievalVar`,
  `RadiometerSystem.convexOn_contRetrievalVar`, `RadiometerSystem.contLagrangian`,
  `RadiometerSystem.convexOn_contLagrangian`
- `\eqref{eq:optimality}`: `RadiometerSystem.shadowPrice`,
  `RadiometerSystem.hasDerivAt_weightedContVar`,
  `RadiometerSystem.abs_deriv_weightedContVar_eq_shadowPrice`,
  `RadiometerSystem.cTot_deriv_eq_shadowPrice_of_minOn_posBandwidthSet`,
  `RadiometerSystem.shadowPrice_anti_of_pos`
- `\eqref{eq:F-def}`, Proposition `\ref{prop:submodular}`, and Appendix B
  (`\eqref{eq:marginal_gain_explicit}`):
  `RadiometerSystem.channelUtilityProxy`, `RadiometerSystem.channelUtilityProxy_lt_insert`,
  `RadiometerSystem.marginalReturn_channelUtilityProxy_of_notMem`,
  `RadiometerSystem.channelUtilityProxy_submodular`,
  `RadiometerSystem.discreteUtilityWithBase`, `RadiometerSystem.discreteUtility`,
  `RadiometerSystem.discreteUtility_nonneg`, `RadiometerSystem.discreteUtility_mono`,
  `RadiometerSystem.discreteUtility_submodular`, `RadiometerSystem.discreteUtility_isPolymatroidFn`,
  `RadiometerSystem.marginalReturn_discreteUtility_of_notMem`

## Formalization Notes

None in Section V-A or Proposition `\ref{prop:submodular}` (for the Phase II–III multi-product
target-covering reduction and Wolsey logarithmic approximation bound, see `PostedPrice.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2603_18776

/-! ### 1. Phase I: Continuous Relaxation, Lagrangian Convexity, and Shadow Prices -/

section ContinuousRelaxation

/-- Positive channel bandwidth orthant `{B : J → ℝ | ∀ j, 0 < B j}` for the continuous
relaxation of the radiometric spectrum procurement problem. -/
def posBandwidthSet (J : Type*) : Set (J → ℝ) :=
  {B : J → ℝ | ∀ j, 0 < B j}

/-- Definitional unfolding of `posBandwidthSet`. -/
theorem posBandwidthSet_def (J : Type*) :
    posBandwidthSet J = {B : J → ℝ | ∀ j, 0 < B j} :=
  rfl

/-- Membership characterization for `posBandwidthSet`. -/
@[simp, grind =]
theorem mem_posBandwidthSet_iff {J : Type*} {B : J → ℝ} :
    B ∈ posBandwidthSet J ↔ ∀ j, 0 < B j :=
  Iff.rfl

/-- The positive channel bandwidth orthant `posBandwidthSet J` is convex. -/
theorem convex_posBandwidthSet (J : Type*) : Convex ℝ (posBandwidthSet J) := by
  intro B₁ hB₁ B₂ hB₂ a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mem_posBandwidthSet_iff] at hB₁ hB₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    rw [zero_mul, zero_add, hab, one_mul]
    exact hB₂ j
  · have h1 : 0 < a * B₁ j := mul_pos ha_pos (hB₁ j)
    have h2 : 0 ≤ b * B₂ j := mul_nonneg hb (hB₂ j).le
    linarith

end ContinuousRelaxation

namespace RadiometerSystem

section PhaseI

variable {J K Ω : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]

/-- Continuous retrieval error variance `Var[ŷ_k](B) = ∑ j, c_{k,j}^2 (κ_j / (B_j τ) + φ_j)`
for geophysical product `k` evaluated at continuous channel bandwidths `B : J → ℝ`. -/
noncomputable def contRetrievalVar (sys : RadiometerSystem J K Ω) (B : J → ℝ) (k : K) : ℝ :=
  ∑ j : J, sys.sensitivity k j ^ 2 * (sys.noiseConst j / (B j * sys.tau) + sys.rfiPenalty j)

/-- Definitional unfolding of `contRetrievalVar`. -/
theorem contRetrievalVar_def (sys : RadiometerSystem J K Ω) (B : J → ℝ) (k : K) :
    sys.contRetrievalVar B k =
      ∑ j : J, sys.sensitivity k j ^ 2 *
        (sys.noiseConst j / (B j * sys.tau) + sys.rfiPenalty j) :=
  rfl

/-- Evaluating `sys.contRetrievalVar` at the discrete effective bandwidth profile
`sys.effectiveBandwidth S` recovers `sys.retrievalVar S k`. -/
@[simp]
theorem contRetrievalVar_effectiveBandwidth (sys : RadiometerSystem J K Ω)
    (S : Finset Ω) (k : K) :
    sys.contRetrievalVar (sys.effectiveBandwidth S) k = sys.retrievalVar S k := by
  simp only [contRetrievalVar_def, retrievalVar_def, channelTotalVar_def, thermalNoiseVar_def]

/-- Continuous retrieval error variance `B ↦ sys.contRetrievalVar B k` is convex on the positive
bandwidth orthant `posBandwidthSet J`. -/
theorem convexOn_contRetrievalVar (sys : RadiometerSystem J K Ω) (k : K) :
    ConvexOn ℝ (posBandwidthSet J) (fun B ↦ sys.contRetrievalVar B k) := by
  refine ⟨convex_posBandwidthSet J, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  simp only [contRetrievalVar_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hB₁j : B₁ j ∈ Set.Ioi (0 : ℝ) := hB₁ j
  have hB₂j : B₂ j ∈ Set.Ioi (0 : ℝ) := hB₂ j
  have hinv := (convexOn_zpow (𝕜 := ℝ) (-1)).2 hB₁j hB₂j ha hb hab
  simp only [smul_eq_mul, zpow_neg_one] at hinv
  set w : ℝ := sys.sensitivity k j ^ 2 * (sys.noiseConst j / sys.tau)
  have hw : 0 ≤ w :=
    mul_nonneg (sq_nonneg _) (div_nonneg (sys.noiseConst_nonneg j) sys.tau_pos.le)
  have hterm₁ :
      sys.sensitivity k j ^ 2 *
          (sys.noiseConst j / ((a * B₁ j + b * B₂ j) * sys.tau) + sys.rfiPenalty j) =
        w * (a * B₁ j + b * B₂ j)⁻¹ + sys.sensitivity k j ^ 2 * sys.rfiPenalty j := by
    simp only [w, div_eq_mul_inv, mul_inv]
    ring
  have hterm₂ :
      w * (a * (B₁ j)⁻¹ + b * (B₂ j)⁻¹) +
          (a + b) * (sys.sensitivity k j ^ 2 * sys.rfiPenalty j) =
        a * (sys.sensitivity k j ^ 2 *
            (sys.noiseConst j / (B₁ j * sys.tau) + sys.rfiPenalty j)) +
          b * (sys.sensitivity k j ^ 2 *
            (sys.noiseConst j / (B₂ j * sys.tau) + sys.rfiPenalty j)) := by
    simp only [w, div_eq_mul_inv, mul_inv]
    ring
  calc
    sys.sensitivity k j ^ 2 *
        (sys.noiseConst j / ((a * B₁ j + b * B₂ j) * sys.tau) + sys.rfiPenalty j)
      = w * (a * B₁ j + b * B₂ j)⁻¹ + sys.sensitivity k j ^ 2 * sys.rfiPenalty j := hterm₁
    _ ≤ w * (a * (B₁ j)⁻¹ + b * (B₂ j)⁻¹) +
          (a + b) * (sys.sensitivity k j ^ 2 * sys.rfiPenalty j) := by
        rw [hab, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hinv hw) le_rfl
    _ = a * (sys.sensitivity k j ^ 2 *
            (sys.noiseConst j / (B₁ j * sys.tau) + sys.rfiPenalty j)) +
          b * (sys.sensitivity k j ^ 2 *
            (sys.noiseConst j / (B₂ j * sys.tau) + sys.rfiPenalty j)) := hterm₂

/-- Continuous Lagrangian `L(B, λ) = C_tot(B) + ∑ k, λ_k (Var[ŷ_k](B) - ε_k^2)` for the
continuous bandwidth relaxation with dual multipliers `λ : K → ℝ`. -/
noncomputable def contLagrangian (sys : RadiometerSystem J K Ω)
    (cTot : (J → ℝ) → ℝ) (B : J → ℝ) (lam : K → ℝ) : ℝ :=
  cTot B + ∑ k : K, lam k * (sys.contRetrievalVar B k - sys.maxRmse k ^ 2)

/-- Definitional unfolding of `contLagrangian`. -/
theorem contLagrangian_def (sys : RadiometerSystem J K Ω)
    (cTot : (J → ℝ) → ℝ) (B : J → ℝ) (lam : K → ℝ) :
    sys.contLagrangian cTot B lam =
      cTot B + ∑ k : K, lam k * (sys.contRetrievalVar B k - sys.maxRmse k ^ 2) :=
  rfl

/-- For any convex aggregate bandwidth cost `cTot` on `posBandwidthSet J` and non-negative dual
multipliers `∀ k, 0 ≤ lam k`, the continuous Lagrangian `B ↦ sys.contLagrangian cTot B lam` is
convex on `posBandwidthSet J`. -/
theorem convexOn_contLagrangian (sys : RadiometerSystem J K Ω)
    {cTot : (J → ℝ) → ℝ} (hcTot : ConvexOn ℝ (posBandwidthSet J) cTot)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    ConvexOn ℝ (posBandwidthSet J) (fun B ↦ sys.contLagrangian cTot B lam) := by
  refine ⟨convex_posBandwidthSet J, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  have hc := hcTot.2 hB₁ hB₂ ha hb hab
  have hsum :
      (∑ k : K, lam k * (sys.contRetrievalVar (a • B₁ + b • B₂) k - sys.maxRmse k ^ 2)) ≤
        a * (∑ k : K, lam k * (sys.contRetrievalVar B₁ k - sys.maxRmse k ^ 2)) +
          b * (∑ k : K, lam k * (sys.contRetrievalVar B₂ k - sys.maxRmse k ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (sys.convexOn_contRetrievalVar k).2 hB₁ hB₂ ha hb hab
    simp only [smul_eq_mul] at hk
    calc
      lam k * (sys.contRetrievalVar (a • B₁ + b • B₂) k - sys.maxRmse k ^ 2)
        ≤ lam k * (a * sys.contRetrievalVar B₁ k + b * sys.contRetrievalVar B₂ k -
            (a + b) * sys.maxRmse k ^ 2) := by
          rw [hab, one_mul]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right hk _) (hlam k)
      _ = a * (lam k * (sys.contRetrievalVar B₁ k - sys.maxRmse k ^ 2)) +
            b * (lam k * (sys.contRetrievalVar B₂ k - sys.maxRmse k ^ 2)) := by ring
  simp only [smul_eq_mul] at hc
  simp only [contLagrangian_def, smul_eq_mul]
  linarith

/-- Marginal value density (shadow price)
`v_j(λ, b) = ∑ k, λ_k (c_{k,j}^2 κ_j / (τ b^2))` of clean bandwidth in channel `j` at
bandwidth level `b` under dual multipliers `λ : K → ℝ`. -/
noncomputable def shadowPrice (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (j : J) (b : ℝ) : ℝ :=
  ∑ k : K, lam k * (sys.sensitivity k j ^ 2 * sys.noiseConst j / (sys.tau * b ^ 2))

/-- Definitional unfolding of `shadowPrice`. -/
theorem shadowPrice_def (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (j : J) (b : ℝ) :
    sys.shadowPrice lam j b =
      ∑ k : K, lam k * (sys.sensitivity k j ^ 2 * sys.noiseConst j / (sys.tau * b ^ 2)) :=
  rfl

/-- Under non-negative dual multipliers `∀ k, 0 ≤ lam k`, the shadow price
`sys.shadowPrice lam j b` is non-negative. -/
theorem shadowPrice_nonneg (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (j : J) (b : ℝ) :
    0 ≤ sys.shadowPrice lam j b := by
  rw [shadowPrice_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) ?_
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sys.noiseConst_nonneg j))
    (mul_nonneg sys.tau_pos.le (sq_nonneg b))

/-- Under non-negative dual multipliers `∀ k, 0 ≤ lam k`, the shadow price
`b ↦ sys.shadowPrice lam j b` is monotone non-increasing on `(0, ∞)`. -/
theorem shadowPrice_anti_of_pos (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (j : J) {b₁ b₂ : ℝ}
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    sys.shadowPrice lam j b₂ ≤ sys.shadowPrice lam j b₁ := by
  rw [shadowPrice_def, shadowPrice_def]
  have hsq : b₁ ^ 2 ≤ b₂ ^ 2 := sq_le_sq' (by linarith) hb
  have hden_pos : 0 < sys.tau * b₁ ^ 2 := mul_pos sys.tau_pos (sq_pos_of_pos hb₁)
  have hden_le : sys.tau * b₁ ^ 2 ≤ sys.tau * b₂ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq sys.tau_pos.le
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam k)
  exact div_le_div_of_nonneg_left
    (mul_nonneg (sq_nonneg _) (sys.noiseConst_nonneg j)) hden_pos hden_le

/-- The shadow price `sys.shadowPrice lam j` is antitone on `Set.Ioi (0 : ℝ)` when
`∀ k, 0 ≤ lam k`. -/
theorem antitoneOn_shadowPrice (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (j : J) :
    AntitoneOn (sys.shadowPrice lam j) (Set.Ioi 0) :=
  fun _ hb₁ _ _ hb ↦ sys.shadowPrice_anti_of_pos hlam j hb₁ hb

/-- Partial derivative identity with respect to channel `j`'s bandwidth `b ≠ 0`:
`b ↦ ∑ k, lam k * sys.contRetrievalVar (Function.update B j b) k` has derivative
`-sys.shadowPrice lam j b₀` at `b₀ ≠ 0`. -/
theorem hasDerivAt_weightedContVar (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (B : J → ℝ) (j : J) {b₀ : ℝ} (hb₀ : b₀ ≠ 0) :
    HasDerivAt
      (fun b : ℝ ↦ ∑ k : K, lam k * sys.contRetrievalVar (Function.update B j b) k)
      (-sys.shadowPrice lam j b₀) b₀ := by
  have hk_deriv : ∀ k : K, HasDerivAt
      (fun b : ℝ ↦ lam k * sys.contRetrievalVar (Function.update B j b) k)
      (-(lam k * (sys.sensitivity k j ^ 2 * sys.noiseConst j / (sys.tau * b₀ ^ 2)))) b₀ := by
    intro k
    have hj_deriv : ∀ j' : J, HasDerivAt
        (fun b : ℝ ↦ lam k * (sys.sensitivity k j' ^ 2 *
          (sys.noiseConst j' / (Function.update B j b j' * sys.tau) + sys.rfiPenalty j')))
        (if j' = j then
          -(lam k * (sys.sensitivity k j ^ 2 * sys.noiseConst j / (sys.tau * b₀ ^ 2)))
        else 0) b₀ := by
      intro j'
      split_ifs with hj'
      · subst j'
        set c : ℝ := lam k * sys.sensitivity k j ^ 2 * sys.noiseConst j / sys.tau
        set d : ℝ := lam k * sys.sensitivity k j ^ 2 * sys.rfiPenalty j
        have hfun :
            (fun b : ℝ ↦ lam k * (sys.sensitivity k j ^ 2 *
              (sys.noiseConst j / (Function.update B j b j * sys.tau) + sys.rfiPenalty j))) =
              fun b : ℝ ↦ c * b⁻¹ + d := by
          ext b
          rw [Function.update_self]
          simp only [c, d, div_eq_mul_inv, mul_inv]
          ring
        have hder : -(lam k * (sys.sensitivity k j ^ 2 * sys.noiseConst j / (sys.tau * b₀ ^ 2))) =
            c * -(b₀ ^ 2)⁻¹ := by
          simp only [c, div_eq_mul_inv, mul_inv]
          ring
        rw [hfun, hder]
        exact ((hasDerivAt_inv hb₀).const_mul c).add_const d
      · have hfun :
            (fun b : ℝ ↦ lam k * (sys.sensitivity k j' ^ 2 *
              (sys.noiseConst j' / (Function.update B j b j' * sys.tau) + sys.rfiPenalty j'))) =
              fun _ : ℝ ↦ lam k * (sys.sensitivity k j' ^ 2 *
                (sys.noiseConst j' / (B j' * sys.tau) + sys.rfiPenalty j')) := by
          ext b
          rw [Function.update_of_ne hj']
        rw [hfun]
        exact hasDerivAt_const b₀ _
    have hsum_j := HasDerivAt.fun_sum (u := Finset.univ) fun j' _ ↦ hj_deriv j'
    have hfun_k :
        (fun b : ℝ ↦ ∑ j' : J, lam k * (sys.sensitivity k j' ^ 2 *
          (sys.noiseConst j' / (Function.update B j b j' * sys.tau) + sys.rfiPenalty j'))) =
          fun b : ℝ ↦ lam k * sys.contRetrievalVar (Function.update B j b) k := by
      ext b
      rw [← Finset.mul_sum, contRetrievalVar_def]
    have hder_k :
        (∑ j' : J, if j' = j then
          -(lam k * (sys.sensitivity k j ^ 2 * sys.noiseConst j / (sys.tau * b₀ ^ 2)))
        else 0) =
          -(lam k * (sys.sensitivity k j ^ 2 * sys.noiseConst j / (sys.tau * b₀ ^ 2))) := by
      rw [Finset.sum_ite_eq' Finset.univ j _]
      simp
    rwa [hfun_k, hder_k] at hsum_j
  have hsum_k := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hk_deriv k
  have hder_tot :
      (∑ k : K, -(lam k * (sys.sensitivity k j ^ 2 * sys.noiseConst j / (sys.tau * b₀ ^ 2)))) =
        -sys.shadowPrice lam j b₀ := by
    rw [Finset.sum_neg_distrib, shadowPrice_def]
  rwa [hder_tot] at hsum_k

/-- Exact signed partial derivative of the `lam`-weighted retrieval variance with respect to
channel `j`'s bandwidth at `b₀ ≠ 0`. -/
theorem deriv_weightedContVar_eq_neg_shadowPrice (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (B : J → ℝ) (j : J) {b₀ : ℝ} (hb₀ : b₀ ≠ 0) :
    deriv (fun b : ℝ ↦ ∑ k : K, lam k * sys.contRetrievalVar (Function.update B j b) k) b₀ =
      -sys.shadowPrice lam j b₀ :=
  (sys.hasDerivAt_weightedContVar lam B j hb₀).deriv

/-- First-order shadow-price identity: for `B : J → ℝ`, `j : J`, `0 < B j`, and
`∀ k, 0 ≤ lam k`, the magnitude of the partial derivative of the `lam`-weighted continuous
retrieval variance with respect to `B j` equals `sys.shadowPrice lam j (B j)`. -/
theorem abs_deriv_weightedContVar_eq_shadowPrice (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (B : J → ℝ) (j : J) (hb : 0 < B j) :
    |deriv (fun b : ℝ ↦ ∑ k : K, lam k * sys.contRetrievalVar (Function.update B j b) k)
      (B j)| = sys.shadowPrice lam j (B j) := by
  rw [sys.deriv_weightedContVar_eq_neg_shadowPrice lam B j hb.ne', abs_neg,
    abs_of_nonneg (sys.shadowPrice_nonneg hlam j (B j))]

/-- Partial derivative of the continuous Lagrangian `sys.contLagrangian cTot · lam` along channel
`j` at `b₀ ≠ 0`: equals marginal cost `c'` minus `sys.shadowPrice lam j b₀`. -/
theorem hasDerivAt_contLagrangian (sys : RadiometerSystem J K Ω)
    {cTot : (J → ℝ) → ℝ} (lam : K → ℝ) (B : J → ℝ) (j : J) {b₀ c' : ℝ}
    (hb₀ : b₀ ≠ 0)
    (hcTot : HasDerivAt (fun b : ℝ ↦ cTot (Function.update B j b)) c' b₀) :
    HasDerivAt (fun b : ℝ ↦ sys.contLagrangian cTot (Function.update B j b) lam)
      (c' - sys.shadowPrice lam j b₀) b₀ := by
  have h1 := (hcTot.add (sys.hasDerivAt_weightedContVar lam B j hb₀)).sub_const
    (∑ k : K, lam k * sys.maxRmse k ^ 2)
  convert h1 using 1
  ext b
  simp only [Pi.add_apply, contLagrangian_def, mul_sub, Finset.sum_sub_distrib]
  ring

/-- First-order Lagrangian optimality condition: at any interior bandwidth profile
`B ∈ posBandwidthSet J` minimizing `sys.contLagrangian cTot · lam` on `posBandwidthSet J`, if the
aggregate cost `cTot` has partial derivative `c'` with respect to channel `j`'s bandwidth at `B j`,
then `c' = sys.shadowPrice lam j (B j)`. -/
theorem cTot_deriv_eq_shadowPrice_of_minOn_posBandwidthSet (sys : RadiometerSystem J K Ω)
    {cTot : (J → ℝ) → ℝ} {lam : K → ℝ} {B : J → ℝ} (hB : B ∈ posBandwidthSet J)
    (hmin : ∀ B' ∈ posBandwidthSet J,
      sys.contLagrangian cTot B lam ≤ sys.contLagrangian cTot B' lam)
    (j : J) {c' : ℝ}
    (hcTot : HasDerivAt (fun b : ℝ ↦ cTot (Function.update B j b)) c' (B j)) :
    c' = sys.shadowPrice lam j (B j) := by
  have hB_pos : 0 < B j := hB j
  have hloc : IsLocalMin
      (fun b : ℝ ↦ sys.contLagrangian cTot (Function.update B j b) lam) (B j) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hB_pos) fun b hb ↦ ?_
    have hupd : Function.update B j b ∈ posBandwidthSet J := by
      intro j'
      by_cases hj' : j' = j
      · subst hj'; simpa using hb
      · rw [Function.update_of_ne hj']; exact hB j'
    simpa only [Function.update_eq_self] using hmin (Function.update B j b) hupd
  have hzero := hloc.hasDerivAt_eq_zero (sys.hasDerivAt_contLagrangian lam B j hB_pos.ne' hcTot)
  linarith

end PhaseI

/-! ### 2. Phase II & Appendix B: Channel Utility Proxy and Monotone Submodularity -/

section PhaseII

variable {J K Ω : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]

/-- Single-channel negative-reciprocal bandwidth proxy `u_j(S) = -1 / B_j(S)` isolating the
bandwidth-dependent factor of channel `j`'s thermal-noise variance. -/
noncomputable def channelUtilityProxy (sys : RadiometerSystem J K Ω) (j : J) (S : Finset Ω) : ℝ :=
  -1 / sys.effectiveBandwidth S j

/-- Definitional unfolding of `channelUtilityProxy`. -/
theorem channelUtilityProxy_def (sys : RadiometerSystem J K Ω) (j : J) (S : Finset Ω) :
    sys.channelUtilityProxy j S = -1 / sys.effectiveBandwidth S j :=
  rfl

/-- `sys.channelUtilityProxy j` is monotone non-decreasing with respect to subset inclusion. -/
theorem channelUtilityProxy_mono (sys : RadiometerSystem J K Ω) (j : J) :
    Monotone (sys.channelUtilityProxy j) := by
  intro A Q hAQ
  rw [channelUtilityProxy_def, channelUtilityProxy_def, neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le (sys.effectiveBandwidth_pos A j)
    (sys.effectiveBandwidth_mono hAQ j)

/-- Strict monotonicity of `sys.channelUtilityProxy j`: adjoining a fresh tile `z ∉ A` belonging
to channel `j` with positive spectral volume `0 < sys.tileSpectralVolume z` strictly increases
`sys.channelUtilityProxy j`. -/
theorem channelUtilityProxy_lt_insert (sys : RadiometerSystem J K Ω) {j : J} {A : Finset Ω}
    {z : Ω} (hz : z ∉ A) (hj : sys.tileChannel z = j) (hvol : 0 < sys.tileSpectralVolume z) :
    sys.channelUtilityProxy j A < sys.channelUtilityProxy j (insert z A) := by
  rw [channelUtilityProxy_def, channelUtilityProxy_def, neg_div, neg_div, neg_lt_neg_iff,
    sys.effectiveBandwidth_insert_eq hz hj]
  exact one_div_lt_one_div_of_lt (sys.effectiveBandwidth_pos A j)
    (lt_add_of_pos_right _ (div_pos hvol sys.tau_pos))

/-- Explicit marginal gain formula for `sys.channelUtilityProxy j`: for `z ∉ A`, adjoining `z`
yields `Δb_z / (B_j(A) * (B_j(A) + Δb_z))` if `sys.tileChannel z = j`, and `0` otherwise. -/
theorem marginalReturn_channelUtilityProxy_of_notMem (sys : RadiometerSystem J K Ω) (j : J)
    {z : Ω} {A : Finset Ω} (hz : z ∉ A) :
    marginalReturn (sys.channelUtilityProxy j) z A =
      if sys.tileChannel z = j then
        (sys.tileSpectralVolume z / sys.tau) /
          (sys.effectiveBandwidth A j *
            (sys.effectiveBandwidth A j + sys.tileSpectralVolume z / sys.tau))
      else 0 := by
  rw [marginalReturn_def, channelUtilityProxy_def, channelUtilityProxy_def]
  split_ifs with hj
  · rw [sys.effectiveBandwidth_insert_eq hz hj]
    set b : ℝ := sys.effectiveBandwidth A j
    set db : ℝ := sys.tileSpectralVolume z / sys.tau
    have hb_pos : 0 < b := sys.effectiveBandwidth_pos A j
    have hdb_nonneg : 0 ≤ db := div_nonneg (sys.tileSpectralVolume_nonneg z) sys.tau_pos.le
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hbdb_ne : b + db ≠ 0 := (add_pos_of_pos_of_nonneg hb_pos hdb_nonneg).ne'
    field_simp
    ring
  · rw [sys.effectiveBandwidth_insert_ne A hj, sub_self]

/-- Single-channel utility proxy `sys.channelUtilityProxy j` is submodular
(`TauCeti.IsSubmodular`). -/
theorem channelUtilityProxy_submodular (sys : RadiometerSystem J K Ω) (j : J) :
    TauCeti.IsSubmodular (sys.channelUtilityProxy j) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro A Q hAQ z hzQ
  have hzA : z ∉ A := fun h ↦ hzQ (hAQ h)
  rw [sys.marginalReturn_channelUtilityProxy_of_notMem j hzQ,
    sys.marginalReturn_channelUtilityProxy_of_notMem j hzA]
  split_ifs with hj
  · set bA : ℝ := sys.effectiveBandwidth A j
    set bQ : ℝ := sys.effectiveBandwidth Q j
    set db : ℝ := sys.tileSpectralVolume z / sys.tau
    have hbA : 0 < bA := sys.effectiveBandwidth_pos A j
    have hbAQ : bA ≤ bQ := sys.effectiveBandwidth_mono hAQ j
    have hdb : 0 ≤ db := div_nonneg (sys.tileSpectralVolume_nonneg z) sys.tau_pos.le
    have hden_pos : 0 < bA * (bA + db) := mul_pos hbA (add_pos_of_pos_of_nonneg hbA hdb)
    have hden_le : bA * (bA + db) ≤ bQ * (bQ + db) :=
      mul_le_mul hbAQ (add_le_add hbAQ le_rfl)
        (add_pos_of_pos_of_nonneg hbA hdb).le (hbA.trans_le hbAQ).le
    exact div_le_div_of_nonneg_left hdb hden_pos hden_le
  · exact le_rfl

/-- Weighted retrieval variance reduction
`F(S) = ∑ k, λ_k (Var_k^{base} - Var[ŷ_k](S))` relative to an arbitrary baseline product variance
profile `varBase : K → ℝ`. -/
noncomputable def discreteUtilityWithBase (sys : RadiometerSystem J K Ω)
    (varBase : K → ℝ) (lam : K → ℝ) (S : Finset Ω) : ℝ :=
  ∑ k : K, lam k * (varBase k - sys.retrievalVar S k)

/-- Definitional unfolding of `discreteUtilityWithBase`. -/
theorem discreteUtilityWithBase_def (sys : RadiometerSystem J K Ω)
    (varBase : K → ℝ) (lam : K → ℝ) (S : Finset Ω) :
    sys.discreteUtilityWithBase varBase lam S =
      ∑ k : K, lam k * (varBase k - sys.retrievalVar S k) :=
  rfl

/-- Discrete submodular utility `F(S) = ∑ k, λ_k (Var[ŷ_k](∅) - Var[ŷ_k](S))` measuring
weighted retrieval variance reduction relative to the unprocured baseline `S = ∅`. -/
noncomputable def discreteUtility (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (S : Finset Ω) : ℝ :=
  ∑ k : K, lam k * (sys.retrievalVar ∅ k - sys.retrievalVar S k)

/-- Definitional unfolding of `discreteUtility`. -/
theorem discreteUtility_def (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (S : Finset Ω) :
    sys.discreteUtility lam S =
      ∑ k : K, lam k * (sys.retrievalVar ∅ k - sys.retrievalVar S k) :=
  rfl

/-- `sys.discreteUtility lam` specializes `sys.discreteUtilityWithBase` at `sys.retrievalVar ∅`. -/
theorem discreteUtility_eq_discreteUtilityWithBase (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) (S : Finset Ω) :
    sys.discreteUtility lam S = sys.discreteUtilityWithBase (sys.retrievalVar ∅) lam S :=
  rfl

/-- The discrete utility `sys.discreteUtility lam` vanishes on the empty allocation `∅`. -/
@[simp, grind =]
theorem discreteUtility_empty (sys : RadiometerSystem J K Ω) (lam : K → ℝ) :
    sys.discreteUtility lam ∅ = 0 := by
  simp [discreteUtility_def]

/-- Under non-negative weights `∀ k, 0 ≤ lam k`, the discrete utility `sys.discreteUtility lam S`
is non-negative for every allocation `S`. -/
theorem discreteUtility_nonneg (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (S : Finset Ω) :
    0 ≤ sys.discreteUtility lam S := by
  rw [discreteUtility_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hlam k) (sub_nonneg.mpr (sys.retrievalVar_anti (Finset.empty_subset S) k))

/-- Under non-negative weights `∀ k, 0 ≤ lam k` and baseline variances dominating `retrievalVar ∅`,
`sys.discreteUtilityWithBase varBase lam S` is non-negative for every allocation `S`. -/
theorem discreteUtilityWithBase_nonneg (sys : RadiometerSystem J K Ω)
    {varBase : K → ℝ} (hbase : ∀ k, sys.retrievalVar ∅ k ≤ varBase k)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) (S : Finset Ω) :
    0 ≤ sys.discreteUtilityWithBase varBase lam S := by
  rw [discreteUtilityWithBase_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hlam k)
      (sub_nonneg.mpr ((sys.retrievalVar_anti (Finset.empty_subset S) k).trans (hbase k)))

/-- Under non-negative weights `∀ k, 0 ≤ lam k`, `sys.discreteUtilityWithBase varBase lam` is
monotone non-decreasing with respect to subset inclusion. -/
theorem discreteUtilityWithBase_mono (sys : RadiometerSystem J K Ω)
    (varBase : K → ℝ) {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    Monotone (sys.discreteUtilityWithBase varBase lam) := by
  intro S₁ S₂ hS
  rw [discreteUtilityWithBase_def, discreteUtilityWithBase_def]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_left (sys.retrievalVar_anti hS k) _) (hlam k)

/-- Under non-negative weights `∀ k, 0 ≤ lam k`, `sys.discreteUtility lam` is monotone
non-decreasing with respect to subset inclusion. -/
theorem discreteUtility_mono (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    Monotone (sys.discreteUtility lam) :=
  sys.discreteUtilityWithBase_mono (sys.retrievalVar ∅) hlam

/-- Marginal returns of `sys.discreteUtilityWithBase varBase lam` coincide with those of
`sys.discreteUtility lam` for every baseline `varBase`. -/
theorem marginalReturn_discreteUtilityWithBase_eq (sys : RadiometerSystem J K Ω)
    (varBase : K → ℝ) (lam : K → ℝ) (z : Ω) (A : Finset Ω) :
    marginalReturn (sys.discreteUtilityWithBase varBase lam) z A =
      marginalReturn (sys.discreteUtility lam) z A := by
  simp only [marginalReturn_def, discreteUtilityWithBase_def, discreteUtility_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Explicit channel-wise marginal gain identity: for `z ∉ A` with `j = sys.tileChannel z`,
adjoining `z` to `A` increases `sys.discreteUtility lam` by
`(∑ k, lam k * c_{k,j}^2 * (κ_j / τ)) * ((Δv_z / τ) / (B_j(A) * (B_j(A) + Δv_z / τ)))`. -/
theorem marginalReturn_discreteUtility_of_notMem (sys : RadiometerSystem J K Ω)
    (lam : K → ℝ) {z : Ω} {A : Finset Ω} (hz : z ∉ A) :
    marginalReturn (sys.discreteUtility lam) z A =
      (∑ k : K, lam k * sys.sensitivity k (sys.tileChannel z) ^ 2 *
        (sys.noiseConst (sys.tileChannel z) / sys.tau)) *
        ((sys.tileSpectralVolume z / sys.tau) /
          (sys.effectiveBandwidth A (sys.tileChannel z) *
            (sys.effectiveBandwidth A (sys.tileChannel z) +
              sys.tileSpectralVolume z / sys.tau))) := by
  set j : J := sys.tileChannel z
  set b : ℝ := sys.effectiveBandwidth A j
  set db : ℝ := sys.tileSpectralVolume z / sys.tau
  have hb_pos : 0 < b := sys.effectiveBandwidth_pos A j
  have hdb_nonneg : 0 ≤ db := div_nonneg (sys.tileSpectralVolume_nonneg z) sys.tau_pos.le
  have hbdb_pos : 0 < b + db := add_pos_of_pos_of_nonneg hb_pos hdb_nonneg
  have htau_ne : sys.tau ≠ 0 := sys.tau_pos.ne'
  have hchan_diff : ∀ j' : J,
      sys.channelTotalVar A j' - sys.channelTotalVar (insert z A) j' =
        if j' = j then (sys.noiseConst j / sys.tau) * (db / (b * (b + db))) else 0 := by
    intro j'
    split_ifs with hj'
    · subst hj'
      rw [channelTotalVar_def, channelTotalVar_def, thermalNoiseVar_def,
        thermalNoiseVar_def, sys.effectiveBandwidth_insert_eq hz rfl]
      change sys.noiseConst j / (b * sys.tau) + sys.rfiPenalty j -
          (sys.noiseConst j / ((b + db) * sys.tau) + sys.rfiPenalty j) =
        (sys.noiseConst j / sys.tau) * (db / (b * (b + db)))
      have hb_ne : b ≠ 0 := hb_pos.ne'
      have hbdb_ne : b + db ≠ 0 := hbdb_pos.ne'
      field_simp
      ring
    · rw [channelTotalVar_def, channelTotalVar_def, thermalNoiseVar_def,
        thermalNoiseVar_def, sys.effectiveBandwidth_insert_ne A (Ne.symm hj'), sub_self]
  rw [marginalReturn_def, discreteUtility_def, discreteUtility_def, ← Finset.sum_sub_distrib]
  have hsum_k :
      (∑ k : K, (lam k * (sys.retrievalVar ∅ k - sys.retrievalVar (insert z A) k) -
          lam k * (sys.retrievalVar ∅ k - sys.retrievalVar A k))) =
        ∑ k : K, (lam k * sys.sensitivity k j ^ 2 * (sys.noiseConst j / sys.tau)) *
          (db / (b * (b + db))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvar : sys.retrievalVar A k - sys.retrievalVar (insert z A) k =
        sys.sensitivity k j ^ 2 * ((sys.noiseConst j / sys.tau) * (db / (b * (b + db)))) := by
      rw [retrievalVar_def, retrievalVar_def, ← Finset.sum_sub_distrib]
      have hsum_j :
          (∑ j' : J, (sys.sensitivity k j' ^ 2 * sys.channelTotalVar A j' -
              sys.sensitivity k j' ^ 2 * sys.channelTotalVar (insert z A) j')) =
            ∑ j' : J, if j' = j then
              sys.sensitivity k j ^ 2 * ((sys.noiseConst j / sys.tau) * (db / (b * (b + db))))
            else 0 := by
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [← mul_sub, hchan_diff j']
        split_ifs with h
        · subst h; rfl
        · rw [mul_zero]
      rw [hsum_j, Finset.sum_ite_eq' Finset.univ j _]
      simp
    calc
      lam k * (sys.retrievalVar ∅ k - sys.retrievalVar (insert z A) k) -
          lam k * (sys.retrievalVar ∅ k - sys.retrievalVar A k)
        = lam k * (sys.retrievalVar A k - sys.retrievalVar (insert z A) k) := by ring
      _ = lam k * (sys.sensitivity k j ^ 2 *
            ((sys.noiseConst j / sys.tau) * (db / (b * (b + db))))) := by rw [hvar]
      _ = (lam k * sys.sensitivity k j ^ 2 * (sys.noiseConst j / sys.tau)) *
            (db / (b * (b + db))) := by ring
  rw [hsum_k, ← Finset.sum_mul]

/-- Under non-negative weights `∀ k, 0 ≤ lam k`, `sys.discreteUtility lam` is submodular
(`TauCeti.IsSubmodular`). -/
theorem discreteUtility_submodular (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    TauCeti.IsSubmodular (sys.discreteUtility lam) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro A Q hAQ z hzQ
  have hzA : z ∉ A := fun h ↦ hzQ (hAQ h)
  rw [sys.marginalReturn_discreteUtility_of_notMem lam hzQ,
    sys.marginalReturn_discreteUtility_of_notMem lam hzA]
  have hsub_proxy :=
    (sys.channelUtilityProxy_submodular (sys.tileChannel z)).marginalReturn_le_of_subset hAQ hzQ
  rw [sys.marginalReturn_channelUtilityProxy_of_notMem _ hzQ,
    sys.marginalReturn_channelUtilityProxy_of_notMem _ hzA] at hsub_proxy
  simp only [↓reduceIte] at hsub_proxy
  have hpref : 0 ≤ ∑ k : K, lam k * sys.sensitivity k (sys.tileChannel z) ^ 2 *
      (sys.noiseConst (sys.tileChannel z) / sys.tau) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hlam k) (sq_nonneg _))
        (div_nonneg (sys.noiseConst_nonneg _) sys.tau_pos.le)
  exact mul_le_mul_of_nonneg_left hsub_proxy hpref

/-- Under non-negative weights `∀ k, 0 ≤ lam k`, `sys.discreteUtilityWithBase varBase lam` is
submodular (`TauCeti.IsSubmodular`). -/
theorem discreteUtilityWithBase_submodular (sys : RadiometerSystem J K Ω)
    (varBase : K → ℝ) {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    TauCeti.IsSubmodular (sys.discreteUtilityWithBase varBase lam) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro A Q hAQ z hzQ
  rw [sys.marginalReturn_discreteUtilityWithBase_eq, sys.marginalReturn_discreteUtilityWithBase_eq]
  exact (sys.discreteUtility_submodular hlam).marginalReturn_le_of_subset hAQ hzQ

/-- Under non-negative weights `∀ k, 0 ≤ lam k`, `sys.discreteUtility lam` is a polymatroid rank
function (`IsPolymatroidFn`). -/
theorem discreteUtility_isPolymatroidFn (sys : RadiometerSystem J K Ω)
    {lam : K → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    IsPolymatroidFn (sys.discreteUtility lam) :=
  ⟨sys.discreteUtility_empty lam, sys.discreteUtility_mono hlam,
    sys.discreteUtility_submodular hlam⟩

end PhaseII

end RadiometerSystem

end Papers.arxiv_2603_18776
