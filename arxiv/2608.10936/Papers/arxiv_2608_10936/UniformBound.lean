module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Alexey Piunovskiy,
   Yi Zhang, "Threshold Structure of Optimal Policies in Restart POMDPs", arXiv:2608.10936 (v1),
   https://arxiv.org/abs/2608.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10936.DiscountedThreshold

/-!
# Uniform Boundedness of Optimal Thresholds and Relative Value Functions

This module proves Lemma 3 (`Kostia2026Lem01`), Theorem 3 (`thm:uni_bound_threshold`), and
Theorem 4 (`thm:bound_relative_value`) of `arXiv:2608.10936`:

1. Under Assumptions 1 (`OneStepCostDeterioration`) and 2 (`HasGeometricErgodicCost`), if
   $k^\star_\gamma(x) = \infty$ for some $x \in \mathbf{X}$ and $\gamma \in (0, 1)$, then the
   always-$n$ policy $\varphi^n$ is $\gamma$-discounted optimal (`Kostia2026Lem01`).
2. Under Assumptions 1, 2, and 3 (`TransientGainDominates`), there exist $\gamma_0 \in (0, 1)$
   and $K \in \mathbb{N}_0$ (explicitly characterized via $\delta_0 := \eta \gamma_0^m / (m + 1)$
   and $C \rho^K \le \delta_0 / 4$) such that $k^\star_\gamma(x) < K + 1$ for all
   $\gamma \in [\gamma_0, 1)$ and $x \in \mathbf{X}$ (`thm:uni_bound_threshold`).
3. Whenever $F$ is bounded and $k^\star_\gamma(x) < \bar{K}$ uniformly for
   $\gamma \in [\gamma_0, 1)$, the relative value function $V_\gamma(x, k) - m_\gamma$ satisfies
   the explicit uniform bound $\max\{2\bar{c}/(1 - \gamma_0), 4\bar{K}\bar{c}\}$ across all
   $\gamma \in (0, 1)$ and $(x, k) \in \mathbf{S}$ (`thm:bound_relative_value`).

## Main declarations

* `Papers.arxiv_2608_10936.iterKernelCost_toReal_le_L_of_deterioration`,
  `Papers.arxiv_2608_10936.tendsto_iterKernelCost_toReal`: convergence $(P^k F)(x) \uparrow L$
  and bound $(P^k F)(x) \le L$ (`eq:PkF_le_L`).
* `Papers.arxiv_2608_10936.alwaysNoIntervention_optimal_of_optimalThreshold_eq_top`: Lemma 3
  (`Kostia2026Lem01`).
* `Papers.arxiv_2608_10936.exists_uniform_bound_optimalThreshold`: Theorem 3
  (`thm:uni_bound_threshold`, `eq:delta0_def`, `Kostia2026Eqn06`, `Kostia2026Eqn07`).
* `Papers.arxiv_2608_10936.relativeValue_uniform_bound`: Theorem 4 (`thm:bound_relative_value`,
  `eq:explicit_bound_inf`).

## Source correspondence

* `main.tex` (Section 5):
  * : `iterKernelCost_toReal_le_L_of_deterioration`.
  * , , ,
    : `alwaysNoIntervention_optimal_of_optimalThreshold_eq_top`.
  * , ,
    , , :
    `exists_uniform_bound_optimalThreshold`.
  * , :
    `relativeValue_uniform_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_10936

section ErgodicCostBounds

variable {X : Type*} [MeasurableSpace X]

lemma isMarkovKernel_pow_self (P : Kernel X X) [IsMarkovKernel P] (k : ℕ) :
    IsMarkovKernel (P ^ k) := by
  induction k with
  | zero => rw [pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
  | succ k ih => rw [pow_succ]; exact @Kernel.IsMarkovKernel.comp X X X _ _ _ (P ^ k) ih P _

/-- Under Assumption 2 (`ass:UniGeo`), $F(x) \le L + C$ and $(P^t F)(x) \le L + C < \infty$
for all $t \in \mathbb{N}_0$ and $x \in \mathbf{X}$. -/
lemma iterKernelCost_le_ofReal_add_of_ergodic (P : Kernel X X) [IsMarkovKernel P]
    {F : X → ℝ≥0∞} (hF : Measurable F) {L C ρ : ℝ}
    (herg : HasGeometricErgodicCost P F L C ρ) (t : ℕ) (x : X) :
    iterKernelCost P t F x ≤ ENNReal.ofReal (L + C) := by
  rcases herg with ⟨hFfin, _, _, _, hbound⟩
  have hF_le : ∀ y : X, F y ≤ ENNReal.ofReal (L + C) := by
    intro y
    have h0 := hbound 0 y
    rw [iterKernelCost_zero P hF y, pow_zero, mul_one] at h0
    have hy_le : (F y).toReal ≤ L + C := by
      linarith [(abs_le.mp h0).2]
    calc
      F y = ENNReal.ofReal (F y).toReal := (ENNReal.ofReal_toReal (hFfin y)).symm
      _ ≤ ENNReal.ofReal (L + C) := ENNReal.ofReal_le_ofReal hy_le
  have hPt : IsMarkovKernel (P ^ t) := isMarkovKernel_pow_self P t
  rw [iterKernelCost_def]
  calc
    ∫⁻ y, F y ∂((P ^ t) x) ≤ ∫⁻ _, ENNReal.ofReal (L + C) ∂((P ^ t) x) := lintegral_mono hF_le
    _ = ENNReal.ofReal (L + C) := by simp

lemma iterKernelCost_ne_top_of_ergodic (P : Kernel X X) [IsMarkovKernel P]
    {F : X → ℝ≥0∞} (hF : Measurable F) {L C ρ : ℝ}
    (herg : HasGeometricErgodicCost P F L C ρ) (t : ℕ) (x : X) :
    iterKernelCost P t F x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
    (iterKernelCost_le_ofReal_add_of_ergodic P hF herg t x)

/-- Convergence $\lim_{k \to \infty} (P^k F)(x) = L$ under Assumption 2 (`ass:UniGeo`). -/
theorem tendsto_iterKernelCost_toReal (P : Kernel X X) {F : X → ℝ≥0∞} {L C ρ : ℝ}
    (herg : HasGeometricErgodicCost P F L C ρ) (x : X) :
    Filter.Tendsto (fun k : ℕ ↦ (iterKernelCost P k F x).toReal) Filter.atTop (nhds L) := by
  rcases herg with ⟨_, _, hρ0, hρ1, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun k : ℕ ↦ C * ρ ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by rw [Real.norm_eq_abs]; exact hbound k x) hlim

/-- Under Assumptions 1 (`ass:PFgeF`) and 2 (`ass:UniGeo`), $(P^k F)(x) \le L$ for all
$x \in \mathbf{X}$ and $k \in \mathbb{N}_0$ (`eq:PkF_le_L`), and $0 \le L$. -/
theorem iterKernelCost_toReal_le_L_of_deterioration (P : Kernel X X) [IsMarkovKernel P]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    {L C ρ : ℝ} (herg : HasGeometricErgodicCost P F L C ρ) (k : ℕ) (x : X) :
    (iterKernelCost P k F x).toReal ≤ L := by
  refine ge_of_tendsto (tendsto_iterKernelCost_toReal P herg x) ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hkn
  exact ENNReal.toReal_mono (iterKernelCost_ne_top_of_ergodic P hF herg n x)
    (iterKernelCost_mono P hF h1 x hkn)

lemma nonneg_L_of_ergodic (P : Kernel X X) [IsMarkovKernel P]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    {L C ρ : ℝ} (herg : HasGeometricErgodicCost P F L C ρ) (x : X) :
    0 ≤ L :=
  ENNReal.toReal_nonneg.trans (iterKernelCost_toReal_le_L_of_deterioration P hF h1 herg 0 x)

lemma iterKernelCost_le_ofReal_L (P : Kernel X X) [IsMarkovKernel P]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    {L C ρ : ℝ} (herg : HasGeometricErgodicCost P F L C ρ) (k : ℕ) (x : X) :
    iterKernelCost P k F x ≤ ENNReal.ofReal L := by
  calc
    iterKernelCost P k F x = ENNReal.ofReal (iterKernelCost P k F x).toReal :=
      (ENNReal.ofReal_toReal (iterKernelCost_ne_top_of_ergodic P hF herg k x)).symm
    _ ≤ ENNReal.ofReal L :=
      ENNReal.ofReal_le_ofReal (iterKernelCost_toReal_le_L_of_deterioration P hF h1 herg k x)

lemma lintegral_iterKernelCost_toReal_le_L (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F)
    (h1 : OneStepCostDeterioration P F) {L C ρ : ℝ}
    (herg : HasGeometricErgodicCost P F L C ρ) (k : ℕ) :
    (∫⁻ z, iterKernelCost P k F z ∂ν).toReal ≤ L := by
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero ν
  have hle : ∫⁻ z, iterKernelCost P k F z ∂ν ≤ ENNReal.ofReal L := by
    calc
      ∫⁻ z, iterKernelCost P k F z ∂ν ≤ ∫⁻ _, ENNReal.ofReal L ∂ν :=
        lintegral_mono (iterKernelCost_le_ofReal_L P hF h1 herg k)
      _ = ENNReal.ofReal L := by simp
  calc
    (∫⁻ z, iterKernelCost P k F z ∂ν).toReal ≤ (ENNReal.ofReal L).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
    _ = L := ENNReal.toReal_ofReal (nonneg_L_of_ergodic P hF h1 herg x₀)

end ErgodicCostBounds

section BoundedCostUtilities

variable {X : Type*} [MeasurableSpace X]

lemma beliefStepCost_le_ofReal_of_bounded (P : Kernel X X) [IsMarkovKernel P]
    {F : X → ℝ≥0∞} {MF : ℝ} (hMF0 : 0 ≤ MF) (hFM : ∀ x : X, F x ≤ ENNReal.ofReal MF)
    (G : RestartAction → ℝ≥0) (s : BeliefState X) (a : RestartAction) :
    beliefStepCost P F G s a ≤
      ENNReal.ofReal (MF + max (G .noIntervention : ℝ) (G .restart : ℝ)) := by
  have hPs : IsMarkovKernel (P ^ s.2) := isMarkovKernel_pow_self P s.2
  rw [beliefStepCost_apply, iterKernelCost_def]
  have h1 : (∫⁻ y, F y ∂((P ^ s.2) s.1)) ≤ ENNReal.ofReal MF := by
    calc
      ∫⁻ y, F y ∂((P ^ s.2) s.1) ≤ ∫⁻ _, ENNReal.ofReal MF ∂((P ^ s.2) s.1) := lintegral_mono hFM
      _ = ENNReal.ofReal MF := by simp
  have h2 : (G a : ℝ≥0∞) ≤ ENNReal.ofReal (max (G .noIntervention : ℝ) (G .restart : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc
    (∫⁻ y, F y ∂((P ^ s.2) s.1)) + (G a : ℝ≥0∞)
      ≤ ENNReal.ofReal MF + ENNReal.ofReal (max (G .noIntervention : ℝ) (G .restart : ℝ)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (MF + max (G .noIntervention : ℝ) (G .restart : ℝ)) :=
        (ENNReal.ofReal_add hMF0 (le_trans (NNReal.coe_nonneg _) (le_max_left _ _))).symm

lemma discountedPolicyCost_le_ofReal_div_of_bounded (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} {MF : ℝ} (hMF0 : 0 ≤ MF)
    (hFM : ∀ x : X, F x ≤ ENNReal.ofReal MF) (G : RestartAction → ℝ≥0)
    {γ : ℝ≥0} (hγ : γ < 1) (π : Policy (BeliefState X) RestartAction) (s : BeliefState X) :
    discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ π s ≤
      ENNReal.ofReal ((MF + max (G .noIntervention : ℝ) (G .restart : ℝ)) / (1 - (γ : ℝ))) := by
  let cbar : ℝ := MF + max (G .noIntervention : ℝ) (G .restart : ℝ)
  have hcbar0 : 0 ≤ cbar :=
    add_nonneg hMF0 (le_trans (NNReal.coe_nonneg _) (le_max_left _ _))
  rw [discountedPolicyCost_def]
  have hgeom : (∑' t : ℕ, (γ : ℝ≥0∞) ^ t * ENNReal.ofReal cbar) =
      ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := by
    have hcomm : (∑' t : ℕ, (γ : ℝ≥0∞) ^ t * ENNReal.ofReal cbar) =
        ENNReal.ofReal cbar * ∑' t : ℕ, (γ : ℝ≥0∞) ^ t := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun t ↦ mul_comm _ _
    have hinv : ENNReal.ofReal ((1 - (γ : ℝ))⁻¹) = (1 - (γ : ℝ≥0∞))⁻¹ := by
      let d : ℝ≥0 := ⟨1 - (γ : ℝ), sub_nonneg.mpr hγ.le⟩
      have hd_pos : 0 < d := NNReal.coe_pos.mp (sub_pos.mpr hγ)
      have hd_coe : (d : ℝ) = 1 - (γ : ℝ) := rfl
      have hd_enn : (d : ℝ≥0∞) = 1 - (γ : ℝ≥0∞) := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
        exact congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞))
          (NNReal.eq (by rw [hd_coe, NNReal.coe_sub hγ.le, NNReal.coe_one]))
      rw [← hd_coe, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_inv hd_pos.ne', hd_enn]
    rw [hcomm, ENNReal.tsum_geometric, div_eq_mul_inv, ENNReal.ofReal_mul hcbar0, hinv]
  calc
    ∫⁻ ω, ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * beliefStepCost P F G (ω t).1 (ω t).2
        ∂(strategicMeasure (beliefKernel ν) π s)
      ≤ ∫⁻ _, ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * ENNReal.ofReal cbar
          ∂(strategicMeasure (beliefKernel ν) π s) :=
        lintegral_mono fun ω ↦ tsum_le_tsum fun t ↦
          mul_le_mul_right (beliefStepCost_le_ofReal_of_bounded P hMF0 hFM G _ _) _
    _ = ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * ENNReal.ofReal cbar := by simp
    _ = ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := hgeom

lemma optimalDiscountedValue_le_ofReal_div_of_bounded (P : Kernel X X) [IsMarkovKernel P]
    (ν : Measure X) [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} {MF : ℝ} (hMF0 : 0 ≤ MF)
    (hFM : ∀ x : X, F x ≤ ENNReal.ofReal MF) (G : RestartAction → ℝ≥0)
    {γ : ℝ≥0} (hγ : γ < 1) (s : BeliefState X) :
    optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ s ≤
      ENNReal.ofReal ((MF + max (G .noIntervention : ℝ) (G .restart : ℝ)) / (1 - (γ : ℝ))) :=
  (iInf_le _ alwaysNoInterventionPolicy.toPolicy).trans
    (discountedPolicyCost_le_ofReal_div_of_bounded P ν hMF0 hFM G hγ
      alwaysNoInterventionPolicy.toPolicy s)

end BoundedCostUtilities

section Lemma3AlwaysNoIntervention

variable {X : Type*} [MeasurableSpace X]

/-- Lemma 3 (`Kostia2026Lem01`): under Assumptions 1 (`ass:PFgeF`) and 2 (`ass:UniGeo`), for any
$\gamma \in (0, 1)$, if $k^\star_\gamma(x_0) = \infty$ for some $x_0 \in \mathbf{X}$, then the
always-$n$ policy $\varphi^n$ is $\gamma$-discounted optimal on all of $\mathbf{S}$. -/
theorem alwaysNoIntervention_optimal_of_optimalThreshold_eq_top
    (P : Kernel X X) [IsMarkovKernel P] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    {L C ρ : ℝ} (herg : HasGeometricErgodicCost P F L C ρ)
    (G : RestartAction → ℝ≥0) {γ : ℝ≥0}
    {x₀ : X} (htop : optimalThreshold P ν F G γ x₀ = ⊤) :
    IsDiscountedOptimal (beliefKernel ν) (beliefStepCost P F G) γ
      alwaysNoInterventionPolicy.toPolicy := by
  let V := optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ
  have hstep_x₀ : ∀ k : ℕ,
      V (x₀, k) =
        (iterKernelCost P k F x₀ + (G .noIntervention : ℝ≥0∞)) +
          (γ : ℝ≥0∞) * V (x₀, k + 1) := by
    intro k
    have hlt : (k : ℕ∞) < optimalThreshold P ν F G γ x₀ := by
      rw [htop]
      exact WithTop.coe_lt_top k
    have hbell := (lt_optimalThreshold_iff P ν hF h1 G γ x₀ k).mp hlt
    dsimp only [V]
    rw [optimalDiscountedValue_bellman_apply P ν hF G γ x₀ k,
      min_eq_left (le_of_lt hbell), add_assoc]
  have hunroll_x₀ : ∀ N k : ℕ,
      (∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t *
        (iterKernelCost P (k + t) F x₀ + (G .noIntervention : ℝ≥0∞))) ≤ V (x₀, k) := by
    intro N
    induction N with
    | zero => intro k; simp
    | succ N ih =>
      intro k
      calc
        (∑ t ∈ Finset.range (N + 1), (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (k + t) F x₀ + (G .noIntervention : ℝ≥0∞)))
          = (iterKernelCost P k F x₀ + (G .noIntervention : ℝ≥0∞)) +
              (γ : ℝ≥0∞) * ∑ t ∈ Finset.range N, (γ : ℝ≥0∞) ^ t *
                (iterKernelCost P (k + 1 + t) F x₀ + (G .noIntervention : ℝ≥0∞)) := by
            rw [Finset.sum_range_succ', Finset.mul_sum]
            simp only [pow_zero, one_mul, Nat.add_zero, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [pow_succ', mul_assoc, show k + (t + 1) = t + (k + 1) by omega]
        _ ≤ (iterKernelCost P k F x₀ + (G .noIntervention : ℝ≥0∞)) +
              (γ : ℝ≥0∞) * V (x₀, k + 1) := by
            gcongr
            exact ih (k + 1)
        _ = V (x₀, k) := (hstep_x₀ k).symm
  have hVx₀_eq : ∀ k : ℕ,
      V (x₀, k) =
        ∑' t : ℕ, (γ : ℝ≥0∞) ^ t *
          (iterKernelCost P (k + t) F x₀ + (G .noIntervention : ℝ≥0∞)) := by
    intro k
    refine le_antisymm ?_ ?_
    · rw [← discountedPolicyCost_alwaysNoIntervention P ν hF G γ x₀ k]
      exact iInf_le _ alwaysNoInterventionPolicy.toPolicy
    · rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le fun N ↦ hunroll_x₀ N k
  have hL0 : 0 ≤ L := nonneg_L_of_ergodic P hF h1 herg x₀
  have hsup_iter : ∀ t : ℕ,
      (⨆ k : ℕ, iterKernelCost P (k + 1 + t) F x₀) = ENNReal.ofReal L := by
    intro t
    refine le_antisymm
      (iSup_le fun k ↦ iterKernelCost_le_ofReal_L P hF h1 herg (k + 1 + t) x₀) ?_
    have htend : Filter.Tendsto (fun k : ℕ ↦ iterKernelCost P (k + 1 + t) F x₀)
        Filter.atTop (nhds (ENNReal.ofReal L)) := by
      have h1' : Filter.Tendsto
          (fun k : ℕ ↦ ENNReal.ofReal (iterKernelCost P (k + 1 + t) F x₀).toReal)
          Filter.atTop (nhds (ENNReal.ofReal L)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_iterKernelCost_toReal P herg x₀).comp
            (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩))
      refine h1'.congr fun k ↦ ?_
      exact ENNReal.ofReal_toReal (iterKernelCost_ne_top_of_ergodic P hF herg (k + 1 + t) x₀)
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦
      le_iSup (fun n ↦ iterKernelCost P (n + 1 + t) F x₀) k)
  have hL_bound :
      (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
        ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * (ENNReal.ofReal L + (G .noIntervention : ℝ≥0∞)) ≤
      restartDiscountedCost P ν F G γ := by
    have hsup_tsum :
        (∑' t : ℕ, (γ : ℝ≥0∞) ^ t * (ENNReal.ofReal L + (G .noIntervention : ℝ≥0∞))) =
          ⨆ k : ℕ, ∑' t : ℕ, (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (k + 1 + t) F x₀ + (G .noIntervention : ℝ≥0∞)) := by
      refine le_antisymm ?_ (iSup_le fun k ↦ tsum_le_tsum fun t ↦ by
        gcongr
        exact iterKernelCost_le_ofReal_L P hF h1 herg (k + 1 + t) x₀)
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun sFin ↦ ?_
      have hterm_sup : ∀ t : ℕ,
          (γ : ℝ≥0∞) ^ t * (ENNReal.ofReal L + (G .noIntervention : ℝ≥0∞)) =
            ⨆ k : ℕ, (γ : ℝ≥0∞) ^ t *
              (iterKernelCost P (k + 1 + t) F x₀ + (G .noIntervention : ℝ≥0∞)) := by
        intro t
        refine le_antisymm ?_ (iSup_le fun k ↦ by
          gcongr
          exact iterKernelCost_le_ofReal_L P hF h1 herg (k + 1 + t) x₀)
        rw [← hsup_iter t, ENNReal.iSup_add, ENNReal.mul_iSup]
      simp_rw [hterm_sup]
      have hfin_sup : ∀ s : Finset ℕ,
          (∑ t ∈ s, ⨆ k : ℕ, (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (k + 1 + t) F x₀ + (G .noIntervention : ℝ≥0∞))) ≤
          ⨆ k : ℕ, ∑ t ∈ s, (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (k + 1 + t) F x₀ + (G .noIntervention : ℝ≥0∞)) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine (add_le_add_right ih _).trans ?_
          rw [ENNReal.iSup_add]
          refine iSup_le fun k₁ ↦ ?_
          rw [ENNReal.add_iSup]
          refine iSup_le fun k₂ ↦ ?_
          refine le_trans ?_ (le_iSup _ (max k₁ k₂))
          rw [Finset.sum_insert ha]
          refine add_le_add ?_ (Finset.sum_le_sum fun t _ ↦ ?_)
          · gcongr
            exact iterKernelCost_mono P hF h1 x₀ (by omega)
          · gcongr
            exact iterKernelCost_mono P hF h1 x₀ (by omega)
      refine (hfin_sup sFin).trans (iSup_mono fun k ↦ ?_)
      exact sum_le_tsum sFin
    rw [hsup_tsum, ENNReal.mul_iSup, ENNReal.add_iSup]
    refine iSup_le fun k ↦ ?_
    rw [← hVx₀_eq (k + 1)]
    have hlt : (k : ℕ∞) < optimalThreshold P ν F G γ x₀ := by
      rw [htop]
      exact WithTop.coe_lt_top k
    exact le_of_lt ((lt_optimalThreshold_iff P ν hF h1 G γ x₀ k).mp hlt)
  refine isDiscountedOptimal_of_attains_bellmanMin P ν hF G γ alwaysNoInterventionPolicy
    fun y k ↦ ?_
  refine ⟨fun _ ↦ ?_, fun h ↦ by cases h⟩
  have hVy : V (y, k + 1) ≤
      ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * (ENNReal.ofReal L + (G .noIntervention : ℝ≥0∞)) := by
    calc
      V (y, k + 1) ≤ discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
          alwaysNoInterventionPolicy.toPolicy (y, k + 1) :=
        iInf_le _ alwaysNoInterventionPolicy.toPolicy
      _ = ∑' t : ℕ, (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (k + 1 + t) F y + (G .noIntervention : ℝ≥0∞)) :=
          discountedPolicyCost_alwaysNoIntervention P ν hF G γ y (k + 1)
      _ ≤ ∑' t : ℕ, (γ : ℝ≥0∞) ^ t * (ENNReal.ofReal L + (G .noIntervention : ℝ≥0∞)) :=
          tsum_le_tsum fun t ↦ by
            gcongr
            exact iterKernelCost_le_ofReal_L P hF h1 herg (k + 1 + t) y
  exact (add_le_add_right (mul_le_mul_right hVy _) _).trans hL_bound

end Lemma3AlwaysNoIntervention

section UniformThresholdAndRelativeValue

variable {X : Type*} [MeasurableSpace X]

private lemma exists_gamma0_params {m : ℕ} {η ΔG : ℝ} (hη : 0 < η) :
    ∃ γ₀ : ℝ≥0, 0 < γ₀ ∧ γ₀ < 1 ∧
      (1 - (γ₀ : ℝ)) * ΔG ≤ η * (γ₀ : ℝ) ^ (m + 1) / (2 * (m + 1 : ℝ)) ∧
      (1 - (γ₀ : ℝ) ^ (m + 1)) * ΔG < η * (γ₀ : ℝ) ^ (m + 1) := by
  have hm1 : (0 : ℝ) < 2 * (m + 1 : ℝ) := by positivity
  have hc1 : Continuous (fun t : ℝ ↦ (1 - t) * ΔG) := by fun_prop
  have hc2 : Continuous (fun t : ℝ ↦ η * t ^ (m + 1) / (2 * (m + 1 : ℝ))) := by fun_prop
  have hc3 : Continuous (fun t : ℝ ↦ (1 - t ^ (m + 1)) * ΔG) := by fun_prop
  have hc4 : Continuous (fun t : ℝ ↦ η * t ^ (m + 1)) := by fun_prop
  have hev1 : ∀ᶠ t : ℝ in nhds 1,
      (1 - t) * ΔG < η * t ^ (m + 1) / (2 * (m + 1 : ℝ)) := by
    let c : ℝ := η * (1 : ℝ) ^ (m + 1) / (2 * (m + 1 : ℝ))
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have h1 := (Metric.tendsto_nhds.mp (hc1.tendsto 1)) (c / 2) (by linarith)
    have h2 := (Metric.tendsto_nhds.mp (hc2.tendsto 1)) (c / 2) (by linarith)
    filter_upwards [h1, h2] with t ht1 ht2
    rw [sub_self, zero_mul, Real.dist_eq, sub_zero] at ht1
    rw [Real.dist_eq] at ht2
    have ht1' := (abs_lt.mp ht1).2
    have ht2' := (abs_lt.mp ht2).1
    dsimp only [c] at ht1' ht2'
    linarith
  have hev2 : ∀ᶠ t : ℝ in nhds 1,
      (1 - t ^ (m + 1)) * ΔG < η * t ^ (m + 1) := by
    let c : ℝ := η * (1 : ℝ) ^ (m + 1)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have h1 := (Metric.tendsto_nhds.mp (hc3.tendsto 1)) (c / 2) (by linarith)
    have h2 := (Metric.tendsto_nhds.mp (hc4.tendsto 1)) (c / 2) (by linarith)
    filter_upwards [h1, h2] with t ht1 ht2
    rw [one_pow, sub_self, zero_mul, Real.dist_eq, sub_zero] at ht1
    rw [Real.dist_eq] at ht2
    have ht1' := (abs_lt.mp ht1).2
    have ht2' := (abs_lt.mp ht2).1
    dsimp only [c] at ht1' ht2'
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  let t₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht₀_lt : t₀ < 1 := max_lt (by norm_num) (by linarith)
  have hdist : dist t₀ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt), neg_sub]
    have hge : 1 - δ / 2 ≤ t₀ := le_max_right _ _
    linarith
  obtain ⟨h1, h2⟩ := hδ hdist
  refine ⟨⟨t₀, ht₀_pos.le⟩, NNReal.coe_lt_coe.mp ht₀_pos, NNReal.coe_lt_coe.mp ht₀_lt,
    le_of_lt h1, h2⟩

/-- Theorem 3 (`thm:uni_bound_threshold`): under Assumptions 1 (`ass:PFgeF`), 2 (`ass:UniGeo`),
and 3 (`ass:TG`), there exist $\gamma_0 \in (0, 1)$ and $K \in \mathbb{N}_0$ satisfying
(`Kostia2026Eqn06`), (`Kostia2026Eqn07`), and $C \rho^K \le \delta_0 / 4$ (`eq:delta0_def`)
such that $\sup_{x \in \mathbf{X}} k^\star_\gamma(x) < K + 1$ for all
$\gamma \in [\gamma_0, 1)$, where $\gamma_0 \in (0, 1)$ may be any constant satisfying
(`Kostia2026Eqn06`) and (`Kostia2026Eqn07`) and $K = \min\{t : C\rho^t \le \delta_0 / 4\}$. -/
theorem uniform_bound_optimalThreshold_of_params
    (P : Kernel X X) [IsMarkovKernel P] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    {L C ρ : ℝ} (herg : HasGeometricErgodicCost P F L C ρ)
    (G : RestartAction → ℝ≥0) {m : ℕ} {η : ℝ}
    (htg : TransientGainDominates P ν F G L m η)
    {γ₀ : ℝ≥0} (hγ₀_pos : 0 < γ₀)
    (hEq06 :
      let ΔG : ℝ := (G .restart : ℝ) - (G .noIntervention : ℝ)
      (1 - (γ₀ : ℝ)) * ΔG ≤ η * (γ₀ : ℝ) ^ (m + 1) / (2 * (m + 1 : ℝ)))
    (hEq07 :
      let ΔG : ℝ := (G .restart : ℝ) - (G .noIntervention : ℝ)
      (1 - (γ₀ : ℝ) ^ (m + 1)) * ΔG < η * (γ₀ : ℝ) ^ (m + 1))
    {K : ℕ}
    (hCK :
      let δ₀ : ℝ := η * (γ₀ : ℝ) ^ m / (m + 1 : ℝ)
      C * ρ ^ K ≤ δ₀ / 4) :
    ∀ (γ : ℝ≥0), γ₀ ≤ γ → γ < 1 → ∀ x : X,
      optimalThreshold P ν F G γ x < ((K + 1 : ℕ) : ℕ∞) := by
  rcases htg with ⟨hη, hGnGr, htg_sum⟩
  rcases herg with ⟨hFfin, hC0, hρ0, hρ1, hgeo⟩
  have herg' : HasGeometricErgodicCost P F L C ρ := ⟨hFfin, hC0, hρ0, hρ1, hgeo⟩
  let ΔG : ℝ := (G .restart : ℝ) - (G .noIntervention : ℝ)
  have hΔG0 : 0 < ΔG := sub_pos.mpr hGnGr
  let δ₀ : ℝ := η * (γ₀ : ℝ) ^ m / (m + 1 : ℝ)
  have hδ₀_pos : 0 < δ₀ := by positivity
  dsimp only at hEq06 hEq07 hCK
  intro γ hγ₀γ hγ1 x
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := lt_of_lt_of_le hγ₀_pos hγ₀γ
  have hγ_lt1_r : (γ : ℝ) < 1 := hγ1
  have h1mγ_pos : 0 < 1 - (γ : ℝ) := sub_pos.mpr hγ_lt1_r
  have hL0 : 0 ≤ L := nonneg_L_of_ergodic P hF h1 herg' x
  have hLC0 : 0 ≤ L + C := add_nonneg hL0 hC0
  have hF_bound : ∀ y : X, F y ≤ ENNReal.ofReal (L + C) := fun y ↦
    iterKernelCost_zero P hF y ▸ iterKernelCost_le_ofReal_add_of_ergodic P hF herg' 0 y
  let cbar : ℝ := (L + C) + max (G .noIntervention : ℝ) (G .restart : ℝ)
  have hcbar0 : 0 ≤ cbar :=
    add_nonneg hLC0 (le_trans (NNReal.coe_nonneg _) (le_max_left _ _))
  have hV_fin : ∀ s : BeliefState X,
      optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ s < ⊤ := fun s ↦
    (optimalDiscountedValue_le_ofReal_div_of_bounded P ν hLC0 hF_bound G hγ1 s).trans_lt
      ENNReal.ofReal_lt_top
  have hV0_fin : restartValue0 P ν F G γ < ⊤ := by
    rw [restartValue0_def]
    calc
      ∫⁻ z, optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (z, 0) ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal (cbar / (1 - (γ : ℝ))) ∂ν :=
          lintegral_mono fun z ↦
            optimalDiscountedValue_le_ofReal_div_of_bounded P ν hLC0 hF_bound G hγ1 (z, 0)
      _ = ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hA_fin : restartDiscountedCost P ν F G γ < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top hV0_fin⟩
  -- Step 1: Cycle cost bound (1 - γ) * V_{0,γ} ≤ L + G(n) - δ₀
  have hV0_bound : (1 - (γ : ℝ)) * (restartValue0 P ν F G γ).toReal ≤
      L + (G .noIntervention : ℝ) - δ₀ := by
    let φm : DetStationaryPolicy (BeliefState X) RestartAction := periodicRestartPolicy m
    let Vm := discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ φm.toPolicy
    have hV0_le_Vm : (restartValue0 P ν F G γ).toReal ≤ (∫⁻ z, Vm (z, 0) ∂ν).toReal := by
      have hlint : restartValue0 P ν F G γ ≤ ∫⁻ z, Vm (z, 0) ∂ν :=
        lintegral_mono fun z ↦ iInf_le _ φm.toPolicy
      have hVm_fin : ∫⁻ z, Vm (z, 0) ∂ν < ⊤ := by
        calc
          ∫⁻ z, Vm (z, 0) ∂ν ≤ ∫⁻ _, ENNReal.ofReal (cbar / (1 - (γ : ℝ))) ∂ν :=
            lintegral_mono fun z ↦
              discountedPolicyCost_le_ofReal_div_of_bounded P ν hLC0 hF_bound G hγ1
                φm.toPolicy (z, 0)
          _ = ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := by simp
          _ < ⊤ := ENNReal.ofReal_lt_top
      exact ENNReal.toReal_mono hVm_fin.ne hlint
    let Mnn : ℝ≥0 := ⟨L + C, hLC0⟩
    have hMnn_coe : (Mnn : ℝ) = L + C := rfl
    have hFMnn : ∀ y : X, F y ≤ Mnn := fun y ↦ by
      have hb := hF_bound y
      rwa [← hMnn_coe, ENNReal.ofReal_coe_nnreal] at hb
    have hcyc := lintegral_nu_periodicRestart_mul_eq P ν hF hFMnn G hγ1 m
    have hγm1_lt : (γ : ℝ) ^ (m + 1) < 1 := pow_lt_one₀ (NNReal.coe_nonneg γ) hγ_lt1_r (by omega)
    have h1mγm1_pos : 0 < 1 - (γ : ℝ) ^ (m + 1) := sub_pos.mpr hγm1_lt
    have hcyc_real : (1 - (γ : ℝ) ^ (m + 1)) * (∫⁻ z, Vm (z, 0) ∂ν).toReal =
        (periodicCycleCost P ν F G γ m).toReal := by
      have h1_eq : (1 - (γ : ℝ≥0∞) ^ (m + 1)).toReal = 1 - (γ : ℝ) ^ (m + 1) := by
        rw [ENNReal.toReal_sub_of_le (pow_le_one₀ zero_le (ENNReal.coe_le_one_iff.mpr hγ1.le))
          ENNReal.one_ne_top]
        simp
      have htr := congrArg ENNReal.toReal hcyc
      rw [ENNReal.toReal_mul, h1_eq] at htr
      exact htr
    have hB_real : (periodicCycleCost P ν F G γ m).toReal =
        (∑ j ∈ Finset.range (m + 1), (γ : ℝ) ^ j * (∫⁻ z, iterKernelCost P j F z ∂ν).toReal) +
          (∑ j ∈ Finset.range m, (γ : ℝ) ^ j * (G .noIntervention : ℝ)) +
          (γ : ℝ) ^ m * (G .restart : ℝ) := by
      have hiter_fin : ∀ j : ℕ, ∫⁻ z, iterKernelCost P j F z ∂ν ≠ ⊤ := by
        intro j
        have hle : ∫⁻ z, iterKernelCost P j F z ∂ν ≤ ENNReal.ofReal (L + C) := by
          calc
            ∫⁻ z, iterKernelCost P j F z ∂ν ≤ ∫⁻ _, ENNReal.ofReal (L + C) ∂ν :=
              lintegral_mono (iterKernelCost_le_ofReal_add_of_ergodic P hF herg' j)
            _ = ENNReal.ofReal (L + C) := by simp
        exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hle
      rw [periodicCycleCost_def]
      rw [ENNReal.toReal_add
            (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun j _ ↦
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hiter_fin j),
              ENNReal.sum_ne_top.mpr fun _ _ ↦
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.coe_ne_top⟩)
            (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.coe_ne_top),
          ENNReal.toReal_add
            (ENNReal.sum_ne_top.mpr fun j _ ↦
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hiter_fin j))
            (ENNReal.sum_ne_top.mpr fun _ _ ↦
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.coe_ne_top),
          ENNReal.toReal_sum fun j _ ↦
            ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hiter_fin j),
          ENNReal.toReal_sum fun _ _ ↦
            ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.coe_ne_top]
      simp [ENNReal.toReal_mul]
    let w : ℕ → ℝ := fun j ↦ (1 - (γ : ℝ)) * (γ : ℝ) ^ j / (1 - (γ : ℝ) ^ (m + 1))
    have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ by
      dsimp only [w]; positivity
    have hw_sum : ∑ j ∈ Finset.range (m + 1), w j = 1 := by
      simp only [w, ← Finset.sum_div, ← Finset.mul_sum]
      have hgs := geom_sum_mul_neg (γ : ℝ) (m + 1)
      have hgs' : (1 - (γ : ℝ)) * ∑ j ∈ Finset.range (m + 1), (γ : ℝ) ^ j =
          1 - (γ : ℝ) ^ (m + 1) := by linarith
      rw [hgs', div_self h1mγm1_pos.ne']
    have hwm_le : ∀ j ∈ Finset.range (m + 1), w m ≤ w j := by
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp only [w]
      refine div_le_div_of_nonneg_right ?_ h1mγm1_pos.le
      refine mul_le_mul_of_nonneg_left ?_ h1mγ_pos.le
      exact pow_le_pow_of_le_one (NNReal.coe_nonneg γ) hγ_lt1_r.le (by omega)
    have hwm_ge : (γ : ℝ) ^ m / (m + 1 : ℝ) ≤ w m := by
      have hgs := geom_sum_mul_neg (γ : ℝ) (m + 1)
      have hgs' : 1 - (γ : ℝ) ^ (m + 1) =
          (1 - (γ : ℝ)) * ∑ j ∈ Finset.range (m + 1), (γ : ℝ) ^ j := by linarith
      have hsum_pos : 0 < ∑ j ∈ Finset.range (m + 1), (γ : ℝ) ^ j :=
        Finset.sum_pos (fun j _ ↦ pow_pos hγ_pos j) Finset.nonempty_range_add_one
      have hsum_le : (∑ j ∈ Finset.range (m + 1), (γ : ℝ) ^ j) ≤ (m + 1 : ℝ) := by
        calc
          (∑ j ∈ Finset.range (m + 1), (γ : ℝ) ^ j) ≤ ∑ _ ∈ Finset.range (m + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ pow_le_one₀ (NNReal.coe_nonneg γ) hγ_lt1_r.le
          _ = (m + 1 : ℝ) := by simp
      dsimp only [w]
      rw [hgs', mul_div_mul_left _ _ h1mγ_pos.ne']
      exact div_le_div_of_nonneg_left (pow_nonneg (NNReal.coe_nonneg γ) m) hsum_pos hsum_le
    have hJm_expand : (1 - (γ : ℝ)) * (∫⁻ z, Vm (z, 0) ∂ν).toReal =
        (∑ j ∈ Finset.range (m + 1), w j * (∫⁻ z, iterKernelCost P j F z ∂ν).toReal) +
          (G .noIntervention : ℝ) + w m * ΔG := by
      have h1 : (1 - (γ : ℝ)) * (∫⁻ z, Vm (z, 0) ∂ν).toReal =
          ((1 - (γ : ℝ)) / (1 - (γ : ℝ) ^ (m + 1))) * (periodicCycleCost P ν F G γ m).toReal := by
        rw [← hcyc_real, div_mul_eq_mul_div, mul_div_assoc,
          mul_div_cancel_left₀ _ h1mγm1_pos.ne']
      rw [h1, hB_real, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hsum_g :
          (∑ j ∈ Finset.range m, ((1 - (γ : ℝ)) / (1 - (γ : ℝ) ^ (m + 1))) *
            ((γ : ℝ) ^ j * (G .noIntervention : ℝ))) +
          ((1 - (γ : ℝ)) / (1 - (γ : ℝ) ^ (m + 1))) * ((γ : ℝ) ^ m * (G .restart : ℝ)) =
          (G .noIntervention : ℝ) + w m * ΔG := by
        have hGr : (G .restart : ℝ) = (G .noIntervention : ℝ) + ΔG := by
          dsimp only [ΔG]; ring
        rw [hGr, mul_add, mul_add, ← add_assoc]
        have hmerge :
            (∑ j ∈ Finset.range m, ((1 - (γ : ℝ)) / (1 - (γ : ℝ) ^ (m + 1))) *
              ((γ : ℝ) ^ j * (G .noIntervention : ℝ))) +
            ((1 - (γ : ℝ)) / (1 - (γ : ℝ) ^ (m + 1))) * ((γ : ℝ) ^ m * (G .noIntervention : ℝ)) =
            (∑ j ∈ Finset.range (m + 1), w j) * (G .noIntervention : ℝ) := by
          rw [Finset.sum_range_succ, add_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [w]; ring
          · dsimp only [w]; ring
        rw [hmerge, hw_sum, one_mul]
        congr 1
        dsimp only [w]; ring
      rw [add_assoc, hsum_g, ← add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]; ring
    let d : ℕ → ℝ := fun j ↦ L - (∫⁻ z, iterKernelCost P j F z ∂ν).toReal
    have hd_nonneg : ∀ j, 0 ≤ d j := fun j ↦
      sub_nonneg.mpr (lintegral_iterKernelCost_toReal_le_L P ν hF h1 herg' j)
    have hsum_wd : (∑ j ∈ Finset.range (m + 1), w j * (∫⁻ z, iterKernelCost P j F z ∂ν).toReal) ≤
        L - w m * ∑ j ∈ Finset.range (m + 1), d j := by
      have hid : (∑ j ∈ Finset.range (m + 1), w j * (∫⁻ z, iterKernelCost P j F z ∂ν).toReal) =
          L - ∑ j ∈ Finset.range (m + 1), w j * d j := by
        have hL : L = ∑ j ∈ Finset.range (m + 1), w j * L := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        rw [hL, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [d]; ring
      rw [hid]
      have hlow : w m * ∑ j ∈ Finset.range (m + 1), d j ≤
          ∑ j ∈ Finset.range (m + 1), w j * d j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hwm_le j hj) (hd_nonneg j)
      linarith
    have hδ₀_le : δ₀ ≤ w m * η := by
      dsimp only [δ₀]
      have hpow_le : (γ₀ : ℝ) ^ m ≤ (γ : ℝ) ^ m :=
        pow_le_pow_left₀ (NNReal.coe_nonneg γ₀) hγ₀γ m
      calc
        η * (γ₀ : ℝ) ^ m / (m + 1 : ℝ) ≤ ((γ : ℝ) ^ m / (m + 1 : ℝ)) * η := by
          rw [mul_comm η, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_le hη.le) (by positivity)
        _ ≤ w m * η := mul_le_mul_of_nonneg_right hwm_ge hη.le
    calc
      (1 - (γ : ℝ)) * (restartValue0 P ν F G γ).toReal
        ≤ (1 - (γ : ℝ)) * (∫⁻ z, Vm (z, 0) ∂ν).toReal :=
          mul_le_mul_of_nonneg_left hV0_le_Vm h1mγ_pos.le
      _ ≤ (L - w m * ∑ j ∈ Finset.range (m + 1), d j) + (G .noIntervention : ℝ) + w m * ΔG := by
          rw [hJm_expand]; linarith
      _ = L + (G .noIntervention : ℝ) - w m * ((∑ j ∈ Finset.range (m + 1), d j) - ΔG) := by
          ring
      _ ≤ L + (G .noIntervention : ℝ) - w m * η := by
          have hwm0 : 0 ≤ w m := hw_nonneg m
          have hsub : η ≤ (∑ j ∈ Finset.range (m + 1), d j) - ΔG := by linarith
          nlinarith
      _ ≤ L + (G .noIntervention : ℝ) - δ₀ := by linarith
  -- Step 2: Strict inequality a_γ < G(n) + γ (P^K F)(x) (`eq:a_vs_PK`)
  let aγ : ℝ := (1 - (γ : ℝ)) * (restartDiscountedCost P ν F G γ).toReal
  have haγ_lt_PK : aγ < (G .noIntervention : ℝ) + (γ : ℝ) * (iterKernelCost P K F x).toReal := by
    have hA_real : (restartDiscountedCost P ν F G γ).toReal =
        (G .restart : ℝ) + (γ : ℝ) * (restartValue0 P ν F G γ).toReal := by
      rw [restartDiscountedCost_def, ENNReal.toReal_add ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hV0_fin.ne), ENNReal.toReal_mul]
      simp
    have h1mγ_ΔG : (1 - (γ : ℝ)) * ΔG ≤ (γ : ℝ) * δ₀ / 2 := by
      have h1 : (1 - (γ : ℝ)) * ΔG ≤ (1 - (γ₀ : ℝ)) * ΔG :=
        mul_le_mul_of_nonneg_right (by linarith [show (γ₀ : ℝ) ≤ (γ : ℝ) from hγ₀γ]) hΔG0.le
      have h2 : η * (γ₀ : ℝ) ^ (m + 1) / (2 * (m + 1 : ℝ)) = (γ₀ : ℝ) * δ₀ / 2 := by
        dsimp only [δ₀]
        have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
        rw [pow_succ']
        field_simp [hm1_ne]
      have h3 : (γ₀ : ℝ) * δ₀ / 2 ≤ (γ : ℝ) * δ₀ / 2 := by
        have : (γ₀ : ℝ) ≤ (γ : ℝ) := hγ₀γ
        nlinarith
      linarith
    have haγ_le : aγ ≤ (G .noIntervention : ℝ) + (γ : ℝ) * (L - δ₀ / 2) := by
      dsimp only [aγ]
      rw [hA_real]
      have hGr : (G .restart : ℝ) = (G .noIntervention : ℝ) + ΔG := by dsimp only [ΔG]; ring
      have hmul : (1 - (γ : ℝ)) * ((G .restart : ℝ) + (γ : ℝ) * (restartValue0 P ν F G γ).toReal) =
          (1 - (γ : ℝ)) * (G .noIntervention : ℝ) + (1 - (γ : ℝ)) * ΔG +
            (γ : ℝ) * ((1 - (γ : ℝ)) * (restartValue0 P ν F G γ).toReal) := by
        rw [hGr]; ring
      rw [hmul]
      nlinarith
    have hPK_low : L - δ₀ / 4 ≤ (iterKernelCost P K F x).toReal := by
      have hb := (abs_le.mp (hgeo K x)).1
      linarith
    nlinarith
  -- Step 3: Rule out optimalThreshold = ⊤ using Lemma 3 (`Kostia2026Lem01`)
  have hne_top : optimalThreshold P ν F G γ x ≠ ⊤ := by
    intro htop
    have hopt_n := alwaysNoIntervention_optimal_of_optimalThreshold_eq_top
      P ν hF h1 herg' G htop
    have hbell_n : ∀ k : ℕ,
        (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
          discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
            alwaysNoInterventionPolicy.toPolicy (x, k + 1) ≤
        (G .restart : ℝ≥0∞) + (γ : ℝ≥0∞) *
          ∫⁻ z, discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
            alwaysNoInterventionPolicy.toPolicy (z, 0) ∂ν := by
      intro k
      have hlt : (k : ℕ∞) < optimalThreshold P ν F G γ x := by
        rw [htop]; exact WithTop.coe_lt_top k
      have hle := le_of_lt ((lt_optimalThreshold_iff P ν hF h1 G γ x k).mp hlt)
      rwa [← hopt_n (x, k + 1), restartDiscountedCost_def, restartValue0_def,
        lintegral_congr fun z ↦ (hopt_n (z, 0)).symm] at hle
    have htsum_diff : ∀ k : ℕ,
        (γ : ℝ) * ∑' t : ℕ, (γ : ℝ) ^ t *
          ((iterKernelCost P (k + 1 + t) F x).toReal -
            (∫⁻ z, iterKernelCost P t F z ∂ν).toReal) ≤ ΔG := by
      intro k
      have hVk_fin : discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
          alwaysNoInterventionPolicy.toPolicy (x, k + 1) < ⊤ :=
        (discountedPolicyCost_le_ofReal_div_of_bounded P ν hLC0 hF_bound G hγ1 _ _).trans_lt
          ENNReal.ofReal_lt_top
      have hVz_fin : ∫⁻ z, discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
          alwaysNoInterventionPolicy.toPolicy (z, 0) ∂ν < ⊤ := by
        calc
          ∫⁻ z, discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
              alwaysNoInterventionPolicy.toPolicy (z, 0) ∂ν
            ≤ ∫⁻ _, ENNReal.ofReal (cbar / (1 - (γ : ℝ))) ∂ν :=
              lintegral_mono fun z ↦
                discountedPolicyCost_le_ofReal_div_of_bounded P ν hLC0 hF_bound G hγ1 _ _
          _ = ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := by simp
          _ < ⊤ := ENNReal.ofReal_lt_top
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
          ENNReal.mul_ne_top ENNReal.coe_ne_top hVz_fin.ne⟩) (hbell_n k)
      rw [ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hVk_fin.ne),
        ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hVz_fin.ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul] at hr
      simp only [ENNReal.coe_toReal] at hr
      have hVk_real : (discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
          alwaysNoInterventionPolicy.toPolicy (x, k + 1)).toReal =
          ∑' t : ℕ, (γ : ℝ) ^ t *
            ((iterKernelCost P (k + 1 + t) F x).toReal + (G .noIntervention : ℝ)) := by
        rw [discountedPolicyCost_alwaysNoIntervention P ν hF G γ x (k + 1)]
        have hsumm : Summable (fun t : ℕ ↦ (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (k + 1 + t) F x + (G .noIntervention : ℝ≥0∞))) :=
          CompleteLattice.summable
        have hne : ∀ t : ℕ, (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (k + 1 + t) F x + (G .noIntervention : ℝ≥0∞)) ≠ ⊤ := fun t ↦
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
            (ENNReal.add_ne_top.mpr ⟨iterKernelCost_ne_top_of_ergodic P hF herg' _ x,
              ENNReal.coe_ne_top⟩)
        have htot_ne : (∑' t : ℕ, (γ : ℝ≥0∞) ^ t *
            (iterKernelCost P (k + 1 + t) F x + (G .noIntervention : ℝ≥0∞))) ≠ ⊤ := by
          rw [← discountedPolicyCost_alwaysNoIntervention P ν hF G γ x (k + 1)]
          exact hVk_fin.ne
        rw [ENNReal.tsum_toReal_eq hne]
        refine tsum_congr fun t ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_add
          (iterKernelCost_ne_top_of_ergodic P hF herg' _ x) ENNReal.coe_ne_top]
        simp
      have hVz_real : (∫⁻ z, discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
          alwaysNoInterventionPolicy.toPolicy (z, 0) ∂ν).toReal =
          ∑' t : ℕ, (γ : ℝ) ^ t *
            ((∫⁻ z, iterKernelCost P t F z ∂ν).toReal + (G .noIntervention : ℝ)) := by
        have hswap : (∫⁻ z, discountedPolicyCost (beliefKernel ν) (beliefStepCost P F G) γ
            alwaysNoInterventionPolicy.toPolicy (z, 0) ∂ν) =
            ∑' t : ℕ, (γ : ℝ≥0∞) ^ t *
              ((∫⁻ z, iterKernelCost P t F z ∂ν) + (G .noIntervention : ℝ≥0∞)) := by
          simp_rw [discountedPolicyCost_alwaysNoIntervention P ν hF G γ _ 0, Nat.zero_add]
          rw [lintegral_tsum
            (f := fun t z ↦ (γ : ℝ≥0∞) ^ t *
              (iterKernelCost P t F z + (G .noIntervention : ℝ≥0∞)))
            fun t ↦ (measurable_const.mul
              ((measurable_iterKernelCost P t hF).add measurable_const)).aemeasurable]
          refine tsum_congr fun t ↦ ?_
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top),
            lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        have hiter_ne : ∀ t : ℕ, ∫⁻ z, iterKernelCost P t F z ∂ν ≠ ⊤ := fun t ↦ by
          have hle : ∫⁻ z, iterKernelCost P t F z ∂ν ≤ ENNReal.ofReal (L + C) := by
            calc
              ∫⁻ z, iterKernelCost P t F z ∂ν ≤ ∫⁻ _, ENNReal.ofReal (L + C) ∂ν :=
                lintegral_mono (iterKernelCost_le_ofReal_add_of_ergodic P hF herg' t)
              _ = ENNReal.ofReal (L + C) := by simp
          exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hle
        rw [hswap, ENNReal.tsum_toReal_eq fun t ↦
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
            (ENNReal.add_ne_top.mpr ⟨hiter_ne t, ENNReal.coe_ne_top⟩)]
        refine tsum_congr fun t ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_add (hiter_ne t) ENNReal.coe_ne_top]
        simp
      have hs1 : Summable (fun t : ℕ ↦ (γ : ℝ) ^ t *
          ((iterKernelCost P (k + 1 + t) F x).toReal + (G .noIntervention : ℝ))) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
          ((summable_geometric_of_lt_one (NNReal.coe_nonneg γ) hγ_lt1_r).mul_right cbar)
        have hle1 : (iterKernelCost P (k + 1 + t) F x).toReal ≤ L + C := by
          have hb := iterKernelCost_toReal_le_L_of_deterioration P hF h1 herg' (k + 1 + t) x
          linarith [hC0]
        have hle2 : (G .noIntervention : ℝ) ≤ max (G .noIntervention : ℝ) (G .restart : ℝ) :=
          le_max_left _ _
        exact mul_le_mul_of_nonneg_left (by dsimp only [cbar]; linarith)
          (pow_nonneg (NNReal.coe_nonneg γ) t)
      have hs2 : Summable (fun t : ℕ ↦ (γ : ℝ) ^ t *
          ((∫⁻ z, iterKernelCost P t F z ∂ν).toReal + (G .noIntervention : ℝ))) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
          ((summable_geometric_of_lt_one (NNReal.coe_nonneg γ) hγ_lt1_r).mul_right cbar)
        have hle1 : (∫⁻ z, iterKernelCost P t F z ∂ν).toReal ≤ L :=
          lintegral_iterKernelCost_toReal_le_L P ν hF h1 herg' t
        have hle2 : (G .noIntervention : ℝ) ≤ max (G .noIntervention : ℝ) (G .restart : ℝ) :=
          le_max_left _ _
        exact mul_le_mul_of_nonneg_left (by dsimp only [cbar]; linarith [hC0])
          (pow_nonneg (NNReal.coe_nonneg γ) t)
      rw [hVk_real, hVz_real] at hr
      have hdiff : (∑' t : ℕ, (γ : ℝ) ^ t *
            ((iterKernelCost P (k + 1 + t) F x).toReal + (G .noIntervention : ℝ))) -
          (∑' t : ℕ, (γ : ℝ) ^ t *
            ((∫⁻ z, iterKernelCost P t F z ∂ν).toReal + (G .noIntervention : ℝ))) =
          ∑' t : ℕ, (γ : ℝ) ^ t *
            ((iterKernelCost P (k + 1 + t) F x).toReal -
              (∫⁻ z, iterKernelCost P t F z ∂ν).toReal) := by
        rw [← hs1.tsum_sub hs2]
        refine tsum_congr fun t ↦ by ring
      rw [← hdiff, mul_sub]
      dsimp only [ΔG]
      linarith
    let d : ℕ → ℝ := fun t ↦ L - (∫⁻ z, iterKernelCost P t F z ∂ν).toReal
    have hd_nonneg : ∀ t, 0 ≤ d t := fun t ↦
      sub_nonneg.mpr (lintegral_iterKernelCost_toReal_le_L P ν hF h1 herg' t)
    have hsum_d : Summable (fun t : ℕ ↦ (γ : ℝ) ^ t * d t) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg (pow_nonneg (NNReal.coe_nonneg γ) t) (hd_nonneg t))
        (fun t ↦ mul_le_mul_of_nonneg_left
          (by dsimp only [d]; linarith [show 0 ≤ (∫⁻ z, iterKernelCost P t F z ∂ν).toReal from
            ENNReal.toReal_nonneg])
          (pow_nonneg (NNReal.coe_nonneg γ) t))
        ((summable_geometric_of_lt_one (NNReal.coe_nonneg γ) hγ_lt1_r).mul_right L)
    have hlim_tsum :
        (γ : ℝ) * ∑' t : ℕ, (γ : ℝ) ^ t * d t ≤ ΔG := by
      have hlow : ∀ k : ℕ,
          (γ : ℝ) * ∑' t : ℕ, (γ : ℝ) ^ t * d t -
            (γ : ℝ) * (C * ρ ^ (k + 1)) * (1 - (γ : ℝ))⁻¹ ≤ ΔG := by
        intro k
        have hsum_err : Summable (fun t : ℕ ↦ (γ : ℝ) ^ t * (C * ρ ^ (k + 1))) :=
          (summable_geometric_of_lt_one (NNReal.coe_nonneg γ) hγ_lt1_r).mul_right _
        have hsum_term : Summable (fun t : ℕ ↦ (γ : ℝ) ^ t *
            ((iterKernelCost P (k + 1 + t) F x).toReal -
              (∫⁻ z, iterKernelCost P t F z ∂ν).toReal)) := by
          refine Summable.of_norm_bounded
            ((summable_geometric_of_lt_one (NNReal.coe_nonneg γ) hγ_lt1_r).mul_right L) fun t ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg γ) t)]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (NNReal.coe_nonneg γ) t)
          have h1' := iterKernelCost_toReal_le_L_of_deterioration P hF h1 herg' (k + 1 + t) x
          have h2' := lintegral_iterKernelCost_toReal_le_L P ν hF h1 herg' t
          rw [abs_le]
          exact ⟨by linarith [show 0 ≤ (iterKernelCost P (k + 1 + t) F x).toReal from
            ENNReal.toReal_nonneg],
            by linarith [show 0 ≤ (∫⁻ z, iterKernelCost P t F z ∂ν).toReal from
              ENNReal.toReal_nonneg]⟩
        have hpt : ∀ t : ℕ, (γ : ℝ) ^ t * d t - (γ : ℝ) ^ t * (C * ρ ^ (k + 1)) ≤
            (γ : ℝ) ^ t * ((iterKernelCost P (k + 1 + t) F x).toReal -
              (∫⁻ z, iterKernelCost P t F z ∂ν).toReal) := by
          intro t
          have hg1 := (abs_le.mp (hgeo (k + 1 + t) x)).1
          have hpow : ρ ^ (k + 1 + t) ≤ ρ ^ (k + 1) :=
            pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
          have hc : C * ρ ^ (k + 1 + t) ≤ C * ρ ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hpow hC0
          have hsub : d t - C * ρ ^ (k + 1) ≤
              (iterKernelCost P (k + 1 + t) F x).toReal -
                (∫⁻ z, iterKernelCost P t F z ∂ν).toReal := by
            dsimp only [d]; linarith
          calc
            (γ : ℝ) ^ t * d t - (γ : ℝ) ^ t * (C * ρ ^ (k + 1))
              = (γ : ℝ) ^ t * (d t - C * ρ ^ (k + 1)) := by ring
            _ ≤ (γ : ℝ) ^ t * ((iterKernelCost P (k + 1 + t) F x).toReal -
                  (∫⁻ z, iterKernelCost P t F z ∂ν).toReal) :=
                mul_le_mul_of_nonneg_left hsub (pow_nonneg (NNReal.coe_nonneg γ) t)
        have htsum_le : (∑' t : ℕ, (γ : ℝ) ^ t * d t) -
            (C * ρ ^ (k + 1)) * (1 - (γ : ℝ))⁻¹ ≤
            ∑' t : ℕ, (γ : ℝ) ^ t * ((iterKernelCost P (k + 1 + t) F x).toReal -
              (∫⁻ z, iterKernelCost P t F z ∂ν).toReal) := by
          rw [← tsum_geometric_of_lt_one (NNReal.coe_nonneg γ) hγ_lt1_r, ← tsum_mul_left]
          have hcomm : (∑' t : ℕ, (C * ρ ^ (k + 1)) * (γ : ℝ) ^ t) =
              ∑' t : ℕ, (γ : ℝ) ^ t * (C * ρ ^ (k + 1)) :=
            tsum_congr fun t ↦ mul_comm _ _
          rw [hcomm, ← hsum_d.tsum_sub hsum_err]
          exact (hsum_d.sub hsum_err).tsum_le_tsum hpt hsum_term
        have hmul := mul_le_mul_of_nonneg_left htsum_le hγ_pos.le
        have hlin : (γ : ℝ) * ((∑' t : ℕ, (γ : ℝ) ^ t * d t) -
            (C * ρ ^ (k + 1)) * (1 - (γ : ℝ))⁻¹) =
            (γ : ℝ) * ∑' t : ℕ, (γ : ℝ) ^ t * d t -
              (γ : ℝ) * (C * ρ ^ (k + 1)) * (1 - (γ : ℝ))⁻¹ := by ring
        linarith [htsum_diff k]
      have htend0 : Filter.Tendsto
          (fun k : ℕ ↦ (γ : ℝ) * ∑' t : ℕ, (γ : ℝ) ^ t * d t -
            (γ : ℝ) * (C * ρ ^ (k + 1)) * (1 - (γ : ℝ))⁻¹)
          Filter.atTop (nhds ((γ : ℝ) * ∑' t : ℕ, (γ : ℝ) ^ t * d t)) := by
        have h0 : Filter.Tendsto (fun k : ℕ ↦ (γ : ℝ) * (C * ρ ^ (k + 1)) * (1 - (γ : ℝ))⁻¹)
            Filter.atTop (nhds 0) := by
          have hp : Filter.Tendsto (fun k : ℕ ↦ ρ ^ (k + 1)) Filter.atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp
              (Filter.tendsto_add_atTop_nat 1)
          simpa [mul_assoc] using ((tendsto_const_nhds (x := (γ : ℝ) * C)).mul hp).mul
            (tendsto_const_nhds (x := (1 - (γ : ℝ))⁻¹))
        simpa using tendsto_const_nhds.sub h0
      exact le_of_tendsto htend0 (Filter.Eventually.of_forall hlow)
    have hchain : (γ : ℝ) ^ (m + 1) * (ΔG + η) ≤ ΔG := by
      calc
        (γ : ℝ) ^ (m + 1) * (ΔG + η)
          ≤ (γ : ℝ) ^ (m + 1) * ∑ t ∈ Finset.range (m + 1), d t :=
            mul_le_mul_of_nonneg_left htg_sum (by positivity)
        _ = (γ : ℝ) * ∑ t ∈ Finset.range (m + 1), (γ : ℝ) ^ m * d t := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']; ring
        _ ≤ (γ : ℝ) * ∑ t ∈ Finset.range (m + 1), (γ : ℝ) ^ t * d t := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) hγ_pos.le
            rw [Finset.mem_range] at ht
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (NNReal.coe_nonneg γ) hγ_lt1_r.le (by omega)) (hd_nonneg t)
        _ ≤ (γ : ℝ) * ∑' t : ℕ, (γ : ℝ) ^ t * d t :=
            mul_le_mul_of_nonneg_left
              (hsum_d.sum_le_tsum (Finset.range (m + 1)) (fun t _ ↦
                mul_nonneg (pow_nonneg (NNReal.coe_nonneg γ) t) (hd_nonneg t))) hγ_pos.le
        _ ≤ ΔG := hlim_tsum
    have hcontr : η * (γ : ℝ) ^ (m + 1) ≤ (1 - (γ : ℝ) ^ (m + 1)) * ΔG := by linarith
    have hpow_le : (γ₀ : ℝ) ^ (m + 1) ≤ (γ : ℝ) ^ (m + 1) :=
      pow_le_pow_left₀ (NNReal.coe_nonneg γ₀) (NNReal.coe_le_coe.mpr hγ₀γ) (m + 1)
    have h1' : (1 - (γ : ℝ) ^ (m + 1)) * ΔG ≤ (1 - (γ₀ : ℝ) ^ (m + 1)) * ΔG :=
      mul_le_mul_of_nonneg_right (by linarith) hΔG0.le
    have h2' : η * (γ₀ : ℝ) ^ (m + 1) ≤ η * (γ : ℝ) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hpow_le hη.le
    linarith
  -- Step 4: Obtain finite kstar = optimalThreshold x and show kstar ≤ K
  obtain ⟨kstar, hkstar⟩ := WithTop.ne_top_iff_exists.mp hne_top
  suffices h : kstar < K + 1 by
    rw [← hkstar]
    exact WithTop.coe_lt_coe.mpr h
  by_cases hk0 : kstar = 0
  · omega
  · have hge_kstar : restartDiscountedCost P ν F G γ ≤
        (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, kstar + 1) :=
      (optimalThreshold_le_coe_iff P ν hF h1 G γ x kstar).mp
        (by rw [← hkstar]; exact WithTop.coe_le_coe.mpr le_rfl)
    have hlt_prev :
        (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, kstar) <
        restartDiscountedCost P ν F G γ := by
      have h1' := (lt_optimalThreshold_iff P ν hF h1 G γ x (kstar - 1)).mp
        (by rw [← hkstar]; exact WithTop.coe_lt_coe.mpr (by omega))
      rwa [show kstar - 1 + 1 = kstar by omega] at h1'
    have hVkstar_eq :
        optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ (x, kstar) =
          iterKernelCost P kstar F x + restartDiscountedCost P ν F G γ := by
      rw [optimalDiscountedValue_bellman_apply P ν hF G γ x kstar, min_eq_right hge_kstar]
    have hsand : (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
        (iterKernelCost P kstar F x + restartDiscountedCost P ν F G γ) ≤
        restartDiscountedCost P ν F G γ :=
      hVkstar_eq ▸ le_of_lt hlt_prev
    have hsand_real :
        (G .noIntervention : ℝ) + (γ : ℝ) * (iterKernelCost P kstar F x).toReal ≤ aγ := by
      have hfin_lhs : (G .noIntervention : ℝ≥0∞) + (γ : ℝ≥0∞) *
          (iterKernelCost P kstar F x + restartDiscountedCost P ν F G γ) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
          ENNReal.mul_ne_top ENNReal.coe_ne_top
            (ENNReal.add_ne_top.mpr ⟨iterKernelCost_ne_top_of_ergodic P hF herg' kstar x,
              hA_fin.ne⟩)⟩
      have hr := ENNReal.toReal_mono hA_fin.ne hsand
      rw [ENNReal.toReal_add ENNReal.coe_ne_top
            (ENNReal.mul_ne_top ENNReal.coe_ne_top
              (ENNReal.add_ne_top.mpr ⟨iterKernelCost_ne_top_of_ergodic P hF herg' kstar x,
                hA_fin.ne⟩)),
          ENNReal.toReal_mul,
          ENNReal.toReal_add (iterKernelCost_ne_top_of_ergodic P hF herg' kstar x) hA_fin.ne] at hr
      simp only [ENNReal.coe_toReal] at hr
      dsimp only [aγ]
      linarith
    by_contra hnot_lt
    have hK_le : K ≤ kstar := by omega
    have hmono := ENNReal.toReal_mono (iterKernelCost_ne_top_of_ergodic P hF herg' kstar x)
      (iterKernelCost_mono P hF h1 x hK_le)
    nlinarith

/-- Theorem 3 (`thm:uni_bound_threshold`): existence of $\gamma_0 \in (0, 1)$ and
$K \in \mathbb{N}_0$ with $K = \min\{t \in \mathbb{N}_0 : C\rho^t \le \delta_0 / 4\}$ such that
$\sup_{x \in \mathbf{X}} k^\star_\gamma(x) < K + 1$ for all $\gamma \in [\gamma_0, 1)$. -/
theorem exists_uniform_bound_optimalThreshold
    (P : Kernel X X) [IsMarkovKernel P] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    {L C ρ : ℝ} (herg : HasGeometricErgodicCost P F L C ρ)
    (G : RestartAction → ℝ≥0) {m : ℕ} {η : ℝ}
    (htg : TransientGainDominates P ν F G L m η) :
    ∃ (γ₀ : ℝ≥0) (K : ℕ), 0 < γ₀ ∧ γ₀ < 1 ∧
      let ΔG : ℝ := (G .restart : ℝ) - (G .noIntervention : ℝ)
      let δ₀ : ℝ := η * (γ₀ : ℝ) ^ m / (m + 1 : ℝ)
      (1 - (γ₀ : ℝ)) * ΔG ≤ η * (γ₀ : ℝ) ^ (m + 1) / (2 * (m + 1 : ℝ)) ∧
      (1 - (γ₀ : ℝ) ^ (m + 1)) * ΔG < η * (γ₀ : ℝ) ^ (m + 1) ∧
      C * ρ ^ K ≤ δ₀ / 4 ∧
      ∀ (γ : ℝ≥0), γ₀ ≤ γ → γ < 1 → ∀ x : X,
        optimalThreshold P ν F G γ x < ((K + 1 : ℕ) : ℕ∞) := by
  have hη : 0 < η := htg.1
  have hGnGr : (G .noIntervention : ℝ) < (G .restart : ℝ) := htg.2.1
  have hC0 : 0 ≤ C := herg.2.1
  have hρ0 : 0 < ρ := herg.2.2.1
  have hρ1 : ρ < 1 := herg.2.2.2.1
  let ΔG : ℝ := (G .restart : ℝ) - (G .noIntervention : ℝ)
  have hΔG0 : 0 < ΔG := sub_pos.mpr hGnGr
  obtain ⟨γ₀, hγ₀_pos, hγ₀_lt1, hEq06, hEq07⟩ := exists_gamma0_params (m := m) (ΔG := ΔG) hη
  let δ₀ : ℝ := η * (γ₀ : ℝ) ^ m / (m + 1 : ℝ)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hK_ex : ∃ t : ℕ, C * ρ ^ t ≤ δ₀ / 4 := by
    have htend : Filter.Tendsto (fun t : ℕ ↦ C * ρ ^ t) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
    exact (Filter.Tendsto.eventually_le_const (by linarith) htend).exists
  classical
  let K : ℕ := Nat.find hK_ex
  have hCK : C * ρ ^ K ≤ δ₀ / 4 := Nat.find_spec hK_ex
  exact ⟨γ₀, K, hγ₀_pos, hγ₀_lt1, hEq06, hEq07, hCK,
    uniform_bound_optimalThreshold_of_params P ν hF h1 herg G htg hγ₀_pos
      hEq06 hEq07 hCK⟩

/-- Theorem 4 (`thm:bound_relative_value`): if Assumption 1 (`ass:PFgeF`) holds, $F$ is bounded
by $M_F \ge 0$, and $k^\star_\gamma(x) < \bar{K}$ uniformly for all $\gamma \in [\gamma_0, 1)$
and $x \in \mathbf{X}$, then the relative value function satisfies
$\sup_{\gamma \in (0, 1)} \sup_{(x, k) \in \mathbf{S}} (V_\gamma(x, k) - m_\gamma) \le
\max\{2\bar{c}/(1 - \gamma_0), 4\bar{K}\bar{c}\}$ (`eq:explicit_bound_inf`). -/
theorem relativeValue_uniform_bound
    (P : Kernel X X) [IsMarkovKernel P] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : X → ℝ≥0∞} (hF : Measurable F) (h1 : OneStepCostDeterioration P F)
    {MF : ℝ} (hMF0 : 0 ≤ MF) (hFM : ∀ x : X, F x ≤ ENNReal.ofReal MF)
    (G : RestartAction → ℝ≥0) {γ₀ : ℝ≥0} (hγ₀_lt1 : γ₀ < 1)
    {Kbar : ℕ}
    (hunif : ∀ (γ : ℝ≥0), γ₀ ≤ γ → γ < 1 → ∀ x : X,
      optimalThreshold P ν F G γ x < (Kbar : ℕ∞)) :
    let cbar : ℝ := MF + max (G .noIntervention : ℝ) (G .restart : ℝ)
    ∀ (γ : ℝ≥0), 0 < γ → γ < 1 → ∀ s : BeliefState X,
      (optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ s).toReal -
        (⨅ s' : BeliefState X,
          optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ s').toReal ≤
        max (2 * cbar / (1 - (γ₀ : ℝ))) (4 * (Kbar : ℝ) * cbar) := by
  intro cbar γ hγ0 hγ1 ⟨x, k⟩
  have hcbar0 : 0 ≤ cbar :=
    add_nonneg hMF0 (le_trans (NNReal.coe_nonneg _) (le_max_left _ _))
  have h1mγ_pos : 0 < 1 - (γ : ℝ) := sub_pos.mpr hγ1
  have h1mγ₀_pos : 0 < 1 - (γ₀ : ℝ) := sub_pos.mpr hγ₀_lt1
  let V := optimalDiscountedValue (beliefKernel ν) (beliefStepCost P F G) γ
  have hV_bound : ∀ s' : BeliefState X, V s' ≤ ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := fun s' ↦
    optimalDiscountedValue_le_ofReal_div_of_bounded P ν hMF0 hFM G hγ1 s'
  have hV_real_bound : ∀ s' : BeliefState X, (V s').toReal ≤ cbar / (1 - (γ : ℝ)) := fun s' ↦ by
    calc
      (V s').toReal ≤ (ENNReal.ofReal (cbar / (1 - (γ : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hV_bound s')
      _ = cbar / (1 - (γ : ℝ)) := ENNReal.toReal_ofReal (div_nonneg hcbar0 h1mγ_pos.le)
  by_cases hcase : γ ≤ γ₀
  · have hdiv_le : cbar / (1 - (γ : ℝ)) ≤ 2 * cbar / (1 - (γ₀ : ℝ)) := by
      have h1 : cbar / (1 - (γ : ℝ)) ≤ cbar / (1 - (γ₀ : ℝ)) :=
        div_le_div_of_nonneg_left hcbar0 h1mγ₀_pos
          (by linarith [NNReal.coe_le_coe.mpr hcase])
      have h2 : cbar / (1 - (γ₀ : ℝ)) ≤ 2 * cbar / (1 - (γ₀ : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) h1mγ₀_pos.le
      exact h1.trans h2
    calc
      (V (x, k)).toReal - (⨅ s', V s').toReal
        ≤ (V (x, k)).toReal := sub_le_self _ ENNReal.toReal_nonneg
      _ ≤ cbar / (1 - (γ : ℝ)) := hV_real_bound (x, k)
      _ ≤ 2 * cbar / (1 - (γ₀ : ℝ)) := hdiv_le
      _ ≤ max (2 * cbar / (1 - (γ₀ : ℝ))) (4 * (Kbar : ℝ) * cbar) := le_max_left _ _
  · push Not at hcase
    have hγ₀γ : γ₀ ≤ γ := le_of_lt hcase
    have hV0_fin : restartValue0 P ν F G γ < ⊤ := by
      rw [restartValue0_def]
      calc
        ∫⁻ z, V (z, 0) ∂ν ≤ ∫⁻ _, ENNReal.ofReal (cbar / (1 - (γ : ℝ))) ∂ν :=
          lintegral_mono fun z ↦ hV_bound (z, 0)
        _ = ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hV0_real_le : (restartValue0 P ν F G γ).toReal ≤ cbar / (1 - (γ : ℝ)) := by
      have hle : restartValue0 P ν F G γ ≤ ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := by
        rw [restartValue0_def]
        calc
          ∫⁻ z, V (z, 0) ∂ν ≤ ∫⁻ _, ENNReal.ofReal (cbar / (1 - (γ : ℝ))) ∂ν :=
            lintegral_mono fun z ↦ hV_bound (z, 0)
          _ = ENNReal.ofReal (cbar / (1 - (γ : ℝ))) := by simp
      calc
        (restartValue0 P ν F G γ).toReal ≤ (ENNReal.ofReal (cbar / (1 - (γ : ℝ)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
        _ = cbar / (1 - (γ : ℝ)) := ENNReal.toReal_ofReal (div_nonneg hcbar0 h1mγ_pos.le)
    have hdiff_V0 : ∀ (y : X) (k' : ℕ),
        |(V (y, k')).toReal - (restartValue0 P ν F G γ).toReal| ≤ 2 * (Kbar : ℝ) * cbar := by
      intro y k'
      have hltK : optimalThreshold P ν F G γ y < (Kbar : ℕ∞) := hunif γ hγ₀γ hγ1 y
      obtain ⟨kstar, hkstar⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hltK le_top).ne
      have hkstar_lt : kstar < Kbar := WithTop.coe_lt_coe.mp (by rwa [hkstar])
      let τ : ℕ := kstar - k'
      have hτ_lt : τ < Kbar := by omega
      have hstep_n : ∀ j : ℕ, j < τ →
          V (y, k' + j) = (iterKernelCost P (k' + j) F y + (G .noIntervention : ℝ≥0∞)) +
            (γ : ℝ≥0∞) * V (y, k' + j + 1) := by
        intro j hj
        have hlt : ((k' + j : ℕ) : ℕ∞) < optimalThreshold P ν F G γ y := by
          rw [← hkstar]
          exact WithTop.coe_lt_coe.mpr (by omega)
        have hbell := (lt_optimalThreshold_iff P ν hF h1 G γ y (k' + j)).mp hlt
        dsimp only [V]
        rw [optimalDiscountedValue_bellman_apply P ν hF G γ y (k' + j),
          min_eq_left (le_of_lt hbell), ← add_assoc]
      have hstep_r :
          V (y, k' + τ) = (iterKernelCost P (k' + τ) F y + (G .restart : ℝ≥0∞)) +
            (γ : ℝ≥0∞) * restartValue0 P ν F G γ := by
        have hge : optimalThreshold P ν F G γ y ≤ ((k' + τ : ℕ) : ℕ∞) := by
          rw [← hkstar]
          exact WithTop.coe_le_coe.mpr (by omega)
        have hbell := (optimalThreshold_le_coe_iff P ν hF h1 G γ y (k' + τ)).mp hge
        dsimp only [V]
        rw [optimalDiscountedValue_bellman_apply P ν hF G γ y (k' + τ),
          min_eq_right hbell, restartDiscountedCost_def, add_assoc]
      have hunroll : ∀ j : ℕ, j ≤ τ →
          V (y, k') =
            (∑ t ∈ Finset.range j, (γ : ℝ≥0∞) ^ t *
              (iterKernelCost P (k' + t) F y + (G .noIntervention : ℝ≥0∞))) +
            (γ : ℝ≥0∞) ^ j * V (y, k' + j) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          rw [ih (Nat.le_of_succ_le hj), hstep_n j (by omega), mul_add, ← add_assoc,
            Finset.sum_range_succ, pow_succ', Nat.add_assoc]
          ring
      have hV_exact :
          V (y, k') =
            (∑ t ∈ Finset.range τ, (γ : ℝ≥0∞) ^ t *
              (iterKernelCost P (k' + t) F y + (G .noIntervention : ℝ≥0∞))) +
            (γ : ℝ≥0∞) ^ τ * (iterKernelCost P (k' + τ) F y + (G .restart : ℝ≥0∞)) +
            (γ : ℝ≥0∞) ^ (τ + 1) * restartValue0 P ν F G γ := by
        rw [hunroll τ le_rfl, hstep_r, mul_add, ← add_assoc, pow_succ']
        ring
      have hcost_le : ∀ (j : ℕ) (a : RestartAction),
          (iterKernelCost P j F y + (G a : ℝ≥0∞)).toReal ≤ cbar := by
        intro j a
        have hb := beliefStepCost_le_ofReal_of_bounded P hMF0 hFM G (y, j) a
        rw [beliefStepCost_apply] at hb
        calc
          (iterKernelCost P j F y + (G a : ℝ≥0∞)).toReal
            ≤ (ENNReal.ofReal cbar).toReal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hb
          _ = cbar := ENNReal.toReal_ofReal hcbar0
      have hcost_ne_top : ∀ (j : ℕ) (a : RestartAction),
          iterKernelCost P j F y + (G a : ℝ≥0∞) ≠ ⊤ := fun j a ↦
        ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne
          (by simpa [beliefStepCost_apply] using
            beliefStepCost_le_ofReal_of_bounded P hMF0 hFM G (y, j) a)
      have hV_real_eq :
          (V (y, k')).toReal =
            (∑ t ∈ Finset.range τ, (γ : ℝ) ^ t *
              (iterKernelCost P (k' + t) F y + (G .noIntervention : ℝ≥0∞)).toReal) +
            (γ : ℝ) ^ τ * (iterKernelCost P (k' + τ) F y + (G .restart : ℝ≥0∞)).toReal +
            (γ : ℝ) ^ (τ + 1) * (restartValue0 P ν F G γ).toReal := by
        rw [hV_exact,
          ENNReal.toReal_add
            (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun t _ ↦
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
                (hcost_ne_top (k' + t) .noIntervention),
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
                (hcost_ne_top (k' + τ) .restart)⟩)
            (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hV0_fin.ne),
          ENNReal.toReal_add
            (ENNReal.sum_ne_top.mpr fun t _ ↦
              ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
                (hcost_ne_top (k' + t) .noIntervention))
            (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
              (hcost_ne_top (k' + τ) .restart)),
          ENNReal.toReal_sum fun t _ ↦
            ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
              (hcost_ne_top (k' + t) .noIntervention)]
        simp [ENNReal.toReal_mul]
      have hrewrite : (V (y, k')).toReal - (restartValue0 P ν F G γ).toReal =
          ((∑ t ∈ Finset.range τ, (γ : ℝ) ^ t *
              (iterKernelCost P (k' + t) F y + (G .noIntervention : ℝ≥0∞)).toReal) +
            (γ : ℝ) ^ τ * (iterKernelCost P (k' + τ) F y + (G .restart : ℝ≥0∞)).toReal) -
          (1 - (γ : ℝ) ^ (τ + 1)) * (restartValue0 P ν F G γ).toReal := by
        rw [hV_real_eq]; ring
      have hterm1 :
          0 ≤ (∑ t ∈ Finset.range τ, (γ : ℝ) ^ t *
              (iterKernelCost P (k' + t) F y + (G .noIntervention : ℝ≥0∞)).toReal) +
            (γ : ℝ) ^ τ * (iterKernelCost P (k' + τ) F y + (G .restart : ℝ≥0∞)).toReal := by
        refine add_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) ?_
        · exact mul_nonneg (pow_nonneg (NNReal.coe_nonneg γ) t) ENNReal.toReal_nonneg
        · exact mul_nonneg (pow_nonneg (NNReal.coe_nonneg γ) τ) ENNReal.toReal_nonneg
      have hterm1_le :
          (∑ t ∈ Finset.range τ, (γ : ℝ) ^ t *
              (iterKernelCost P (k' + t) F y + (G .noIntervention : ℝ≥0∞)).toReal) +
            (γ : ℝ) ^ τ * (iterKernelCost P (k' + τ) F y + (G .restart : ℝ≥0∞)).toReal ≤
          (τ + 1 : ℝ) * cbar := by
        calc
          (∑ t ∈ Finset.range τ, (γ : ℝ) ^ t *
              (iterKernelCost P (k' + t) F y + (G .noIntervention : ℝ≥0∞)).toReal) +
            (γ : ℝ) ^ τ * (iterKernelCost P (k' + τ) F y + (G .restart : ℝ≥0∞)).toReal
            ≤ (∑ _ ∈ Finset.range τ, (1 : ℝ) * cbar) + (1 : ℝ) * cbar := by
              refine add_le_add (Finset.sum_le_sum fun t _ ↦ ?_) ?_
              · exact mul_le_mul (pow_le_one₀ (NNReal.coe_nonneg γ) hγ1.le)
                  (hcost_le (k' + t) .noIntervention) ENNReal.toReal_nonneg zero_le_one
              · exact mul_le_mul (pow_le_one₀ (NNReal.coe_nonneg γ) hγ1.le)
                  (hcost_le (k' + τ) .restart) ENNReal.toReal_nonneg zero_le_one
          _ = (τ + 1 : ℝ) * cbar := by simp [add_mul]
      have h1mγτ : 1 - (γ : ℝ) ^ (τ + 1) ≤ (τ + 1 : ℝ) * (1 - (γ : ℝ)) := by
        have hgs := geom_sum_mul_neg (γ : ℝ) (τ + 1)
        have hsum_le : (∑ j ∈ Finset.range (τ + 1), (γ : ℝ) ^ j) ≤ (τ + 1 : ℝ) := by
          calc
            (∑ j ∈ Finset.range (τ + 1), (γ : ℝ) ^ j) ≤ ∑ _ ∈ Finset.range (τ + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ pow_le_one₀ (NNReal.coe_nonneg γ) hγ1.le
            _ = (τ + 1 : ℝ) := by simp
        have h1' : 1 - (γ : ℝ) ^ (τ + 1) =
            (∑ j ∈ Finset.range (τ + 1), (γ : ℝ) ^ j) * (1 - (γ : ℝ)) := by linarith
        rw [h1']
        exact mul_le_mul_of_nonneg_right hsum_le h1mγ_pos.le
      have hterm2 :
          0 ≤ (1 - (γ : ℝ) ^ (τ + 1)) * (restartValue0 P ν F G γ).toReal :=
        mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (NNReal.coe_nonneg γ) hγ1.le))
          ENNReal.toReal_nonneg
      have hterm2_le :
          (1 - (γ : ℝ) ^ (τ + 1)) * (restartValue0 P ν F G γ).toReal ≤ (τ + 1 : ℝ) * cbar := by
        calc
          (1 - (γ : ℝ) ^ (τ + 1)) * (restartValue0 P ν F G γ).toReal
            ≤ ((τ + 1 : ℝ) * (1 - (γ : ℝ))) * (cbar / (1 - (γ : ℝ))) :=
              mul_le_mul h1mγτ hV0_real_le ENNReal.toReal_nonneg (by positivity)
          _ = (τ + 1 : ℝ) * cbar := by
              rw [mul_assoc, mul_div_cancel₀ _ h1mγ_pos.ne']
      rw [hrewrite, abs_le]
      have hτK : (τ + 1 : ℝ) ≤ (Kbar : ℝ) := by exact_mod_cast (show τ + 1 ≤ Kbar by omega)
      constructor
      · nlinarith
      · nlinarith
    have hV0_sub_le_inf :
        (restartValue0 P ν F G γ).toReal - 2 * (Kbar : ℝ) * cbar ≤ (⨅ s', V s').toReal := by
      have hnonneg_inf : 0 ≤ (restartValue0 P ν F G γ).toReal - 2 * (Kbar : ℝ) * cbar ∨
          (restartValue0 P ν F G γ).toReal - 2 * (Kbar : ℝ) * cbar ≤ 0 := le_total 0 _
      rcases hnonneg_inf with hpos | hneg
      · have hle_enn : ENNReal.ofReal ((restartValue0 P ν F G γ).toReal - 2 * (Kbar : ℝ) * cbar) ≤
            ⨅ s', V s' := by
          refine le_iInf fun s' ↦ ?_
          have hV0_s' :
              (restartValue0 P ν F G γ).toReal - (V s').toReal ≤ 2 * (Kbar : ℝ) * cbar := by
            have h1' := (abs_le.mp (hdiff_V0 s'.1 s'.2)).1
            linarith
          calc
            ENNReal.ofReal ((restartValue0 P ν F G γ).toReal - 2 * (Kbar : ℝ) * cbar)
              ≤ ENNReal.ofReal (V s').toReal := ENNReal.ofReal_le_ofReal (by linarith)
            _ = V s' := ENNReal.ofReal_toReal ((hV_bound s').trans_lt ENNReal.ofReal_lt_top).ne
        calc
          (restartValue0 P ν F G γ).toReal - 2 * (Kbar : ℝ) * cbar
            = (ENNReal.ofReal ((restartValue0 P ν F G γ).toReal - 2 * (Kbar : ℝ) * cbar)).toReal :=
              (ENNReal.toReal_ofReal hpos).symm
          _ ≤ (⨅ s', V s').toReal :=
              ENNReal.toReal_mono
                ((iInf_le V (x, k)).trans_lt
                  ((hV_bound (x, k)).trans_lt ENNReal.ofReal_lt_top)).ne hle_enn
      · exact hneg.trans ENNReal.toReal_nonneg
    have hupper := (abs_le.mp (hdiff_V0 x k)).2
    calc
      (V (x, k)).toReal - (⨅ s', V s').toReal
        ≤ 4 * (Kbar : ℝ) * cbar := by linarith
      _ ≤ max (2 * cbar / (1 - (γ₀ : ℝ))) (4 * (Kbar : ℝ) * cbar) := le_max_right _ _

end UniformThresholdAndRelativeValue

end Papers.arxiv_2608_10936
