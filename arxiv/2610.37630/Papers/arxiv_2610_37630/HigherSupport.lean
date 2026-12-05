module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.ClusterExpansion
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Support Truncation and Second-Moment Decay

Formalization under standard Lean axioms of Section 3.1 (`subsec:higher-support`) of Qiang Wu,
*"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"*
(`arXiv:2610.37630v1`):

- **Support-truncated cluster sum and vertex mass**: `higherRetainedSum` ($T_{N,k}$),
  `higherVertexMass` ($M_{N,v}$), mean-square truncation identity
  `integral_normPartitionFn_sub_higherRetainedSum_sq`, higher-order constants `higherFieldCap`
  ($\rho_1$), `higherKappaMin` ($\kappa_{\min}$), `higherBaseConst` ($C_0$), `higherScaleConst`
  ($C_\star$), `higherKappaAlpha` ($\kappa_\alpha$), field-dependent exponent `higherKappa`
  ($\kappa$), and general support scale `supportScale` ($\Phi_N$) with derivative and increment
  bounds `hasDerivAt_supportScale` and `supportScale_increment_ge`.
- **Support-size second-moment decay**: `higherVertexMass_le`, `higherVertexMass_zero_field_le`,
  and `higherVertexMass_le_exp_neg_supportScale`.
- **Higher-order mean-square truncation bound**:
  `integral_normPartitionFn_sub_higherRetainedSum_sq_le`.

## Main declarations

- `Papers.arxiv_2610_37630.higherRetainedSum`, `Papers.arxiv_2610_37630.higherVertexMass`,
  `Papers.arxiv_2610_37630.higherFieldCap`, `Papers.arxiv_2610_37630.higherKappaMin`,
  `Papers.arxiv_2610_37630.higherBaseConst`, `Papers.arxiv_2610_37630.higherScaleConst`,
  `Papers.arxiv_2610_37630.higherKappaAlpha`, `Papers.arxiv_2610_37630.higherKappa`,
  `Papers.arxiv_2610_37630.supportScale`.
- `Papers.arxiv_2610_37630.integral_normPartitionFn_sub_higherRetainedSum_sq`,
  `Papers.arxiv_2610_37630.higherVertexMass_le`,
  `Papers.arxiv_2610_37630.higherVertexMass_zero_field_le`,
  `Papers.arxiv_2610_37630.higherVertexMass_le_exp_neg_supportScale`,
  `Papers.arxiv_2610_37630.hasDerivAt_supportScale`,
  `Papers.arxiv_2610_37630.supportScale_increment_ge`,
  `Papers.arxiv_2610_37630.integral_normPartitionFn_sub_higherRetainedSum_sq_le`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`):
  - Section 3.1: `higherRetainedSum`, `higherVertexMass`
    (`\eqref{eq:higher-retained-sum}`), `higherFieldCap`, `higherKappaMin`, `higherBaseConst`,
    `higherScaleConst`, `higherKappaAlpha`, `higherKappa` (`\eqref{eq:field-dependent-kappa}`),
    `supportScale` (defined in Section 3.1 and recalled in `\eqref{eq:algorithm-support-scale}`),
    `higherVertexMass_le` and `higherVertexMass_zero_field_le` (`\label{lem:higher-support-mass}`,
    `\eqref{eq:higher-support-mass}`), `integral_normPartitionFn_sub_higherRetainedSum_sq_le`
    (`\label{prop:higher-truncation}`, `\eqref{eq:higher-truncation}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory BooleanFunction
open scoped BigOperators

/-! ### Support-Truncated Sums, Constants, and Support Mass -/

section HigherSupportDefs

/-- Retained cluster sum $T_{N,k} = \sum_{\Gamma \subseteq \mathcal E_N,\, |V(\Gamma)| \le k}
W_h(\Gamma)$. -/
noncomputable def higherRetainedSum (M : MixedSpinOrders) (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) (k : ℕ) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ (usedVertices Γ).card ≤ k), clusterWeight h ω Γ

lemma higherRetainedSum_def (M : MixedSpinOrders) (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) (k : ℕ) :
    higherRetainedSum M N h ω k =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
        (fun Γ ↦ (usedVertices Γ).card ≤ k), clusterWeight h ω Γ := by
  unfold higherRetainedSum; rfl

/-- Total expected squared weight $M_{N,v}$ of clusters using exactly $v$ vertices. -/
noncomputable def higherVertexMass (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ) (β h : ℝ)
    (v : ℕ) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ (usedVertices Γ).card = v),
      Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card

lemma higherVertexMass_def (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ) (β h : ℝ) (v : ℕ) :
    higherVertexMass M μ N β h v =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
        (fun Γ ↦ (usedVertices Γ).card = v),
          Real.tanh h ^ (2 * (oddVertices Γ).card) *
            ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card := by
  unfold higherVertexMass; rfl

/-- Nonnegativity of $M_{N,v}$. -/
lemma higherVertexMass_nonneg (M : MixedSpinOrders) (μ : Measure ℝ) (N : ℕ) (β h : ℝ) (v : ℕ) :
    0 ≤ higherVertexMass M μ N β h v := by
  rw [higherVertexMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (Finset.prod_nonneg fun e _ ↦ edgeSecondMoment_nonneg M μ N β e.1.card)

/-- Mean-square truncation identity for support-size truncation:
$\mathbb E|\widehat Z_N - T_{N,k}|^2 = \sum_{v = k + 1}^N M_{N,v}$ for $k \le N$. -/
theorem integral_normPartitionFn_sub_higherRetainedSum_sq (M : MixedSpinOrders) (N : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J) (β h : ℝ)
    {k : ℕ} (hk : k ≤ N) :
    ∫ ω, (normPartitionFn M N β h (J ω) -
        higherRetainedSum M N h (edgeWeight M N β (J ω)) k) ^ 2 ∂P =
      ∑ v ∈ Finset.Icc (k + 1) N, higherVertexMass M μ N β h v := by
  let R : Finset (Finset (Interaction M N)) :=
    Finset.univ.filter fun Γ ↦ (usedVertices Γ).card ≤ k
  simp_rw [higherRetainedSum_def]; rw [truncation_isometry M N hJ β h R]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have hR : Finset.univ \ R = ∅ := by
      ext Γ; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.notMem_empty, iff_false, not_not, R]
      simpa using (usedVertices Γ).card_le_univ
    rw [hR, Finset.sum_empty, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ \ R) (t := Finset.Icc (k + 1) N)
      (g := fun Γ ↦ (usedVertices Γ).card) (fun Γ hΓ ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, R] at hΓ
        exact Finset.mem_Icc.mpr ⟨by omega, by simpa using (usedVertices Γ).card_le_univ⟩)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [higherVertexMass_def]; congr 1; ext Γ
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, R]
    have hv1 := (Finset.mem_Icc.mp hv).1; omega

/-- Normalized external field cap $\rho_1 = \max\{1, \rho_0\}$. -/
def higherFieldCap (ρ₀ : ℝ) : ℝ := max 1 ρ₀

lemma higherFieldCap_def (ρ₀ : ℝ) : higherFieldCap ρ₀ = max 1 ρ₀ := by
  unfold higherFieldCap; rfl

lemma one_le_higherFieldCap (ρ₀ : ℝ) : 1 ≤ higherFieldCap ρ₀ := by
  rw [higherFieldCap_def]; exact le_max_left 1 ρ₀

lemma le_higherFieldCap (ρ₀ : ℝ) : ρ₀ ≤ higherFieldCap ρ₀ := by
  rw [higherFieldCap_def]; exact le_max_right 1 ρ₀

/-- Minimum support-decay exponent $\kappa_{\min} = \frac{p_m - 2}{2 p_m}$. -/
noncomputable def higherKappaMin (M : MixedSpinOrders) : ℝ :=
  ((M.minOrder : ℝ) - 2) / (2 * (M.minOrder : ℝ))

lemma higherKappaMin_def (M : MixedSpinOrders) :
    higherKappaMin M = ((M.minOrder : ℝ) - 2) / (2 * (M.minOrder : ℝ)) := by
  unfold higherKappaMin; rfl

/-- Positivity of $\kappa_{\min}$ for pure higher-order mixtures ($p_m \ge 3$). -/
lemma higherKappaMin_pos {M : MixedSpinOrders} (hM : M.IsHigherOrder) :
    0 < higherKappaMin M := by
  have h3 : (3 : ℝ) ≤ M.minOrder := by exact_mod_cast M.three_le_minOrder_of_isHigherOrder hM
  rw [higherKappaMin_def]; exact div_pos (by linarith) (by linarith)

/-- Base combinatorial constant $C_0 = \exp\bigl(1 + \beta_0^2 \xi(1)\bigr) \rho_1^2$. -/
noncomputable def higherBaseConst (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  Real.exp (1 + β₀ ^ 2 * structureFun M 1) * (higherFieldCap ρ₀) ^ 2

lemma higherBaseConst_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    higherBaseConst M β₀ ρ₀ =
      Real.exp (1 + β₀ ^ 2 * structureFun M 1) * (higherFieldCap ρ₀) ^ 2 := by
  unfold higherBaseConst; rfl

lemma one_le_higherBaseConst (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    1 ≤ higherBaseConst M β₀ ρ₀ := by
  rw [higherBaseConst_def]
  have h1 : 1 ≤ Real.exp (1 + β₀ ^ 2 * structureFun M 1) := by
    rw [Real.one_le_exp_iff]
    nlinarith [sq_nonneg β₀, structureFun_nonneg M (by norm_num : (0 : ℝ) ≤ 1)]
  have h2 : 1 ≤ (higherFieldCap ρ₀) ^ 2 := by nlinarith [one_le_higherFieldCap ρ₀]
  nlinarith

/-- Scaled support constant $C_\star = C_0^{1 / \kappa_{\min}}$. -/
noncomputable def higherScaleConst (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) : ℝ :=
  (higherBaseConst M β₀ ρ₀) ^ (1 / higherKappaMin M)

lemma higherScaleConst_def (M : MixedSpinOrders) (β₀ ρ₀ : ℝ) :
    higherScaleConst M β₀ ρ₀ = (higherBaseConst M β₀ ρ₀) ^ (1 / higherKappaMin M) := by
  unfold higherScaleConst; rfl

/-- Lower bound $C_\star \ge 1$ for pure higher-order mixtures ($p_m \ge 3$). -/
lemma one_le_higherScaleConst {M : MixedSpinOrders} (hM : M.IsHigherOrder) (β₀ ρ₀ : ℝ) :
    1 ≤ higherScaleConst M β₀ ρ₀ := by
  rw [higherScaleConst_def]
  exact Real.one_le_rpow (one_le_higherBaseConst M β₀ ρ₀)
    (div_nonneg zero_le_one (higherKappaMin_pos hM).le)

/-- Exponent $\kappa_\alpha = \min\bigl\{\frac{p_m - 2}{p_m},\, 2\alpha - \frac{1}{p_m}\bigr\}$. -/
noncomputable def higherKappaAlpha (M : MixedSpinOrders) (α : ℝ) : ℝ :=
  min (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) (2 * α - 1 / (M.minOrder : ℝ))

lemma higherKappaAlpha_def (M : MixedSpinOrders) (α : ℝ) :
    higherKappaAlpha M α =
      min (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) (2 * α - 1 / (M.minOrder : ℝ)) := by
  unfold higherKappaAlpha; rfl

lemma higherKappaMin_le_higherKappaAlpha {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    {α : ℝ} (hα : 1 / 4 ≤ α) :
    higherKappaMin M ≤ higherKappaAlpha M α := by
  have h3 : (3 : ℝ) ≤ M.minOrder := by exact_mod_cast M.three_le_minOrder_of_isHigherOrder hM
  have hp : (0 : ℝ) < M.minOrder := by linarith
  rw [higherKappaMin_def, higherKappaAlpha_def]
  refine le_min (by rw [div_le_div_iff₀ (by linarith) hp]; nlinarith) ?_
  rw [div_le_iff₀ (by linarith)]
  have h1 : 1 / (M.minOrder : ℝ) * (2 * (M.minOrder : ℝ)) = 2 := by field_simp [hp.ne']
  nlinarith

/-- Field-dependent support decay exponent $\kappa$. -/
noncomputable def higherKappa (M : MixedSpinOrders) (ρ₀ : ℝ) (N : ℕ) (h : ℝ) : ℝ :=
  if h = 0 then ((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)
  else min (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ))
    (2 * Real.log (higherFieldCap ρ₀ / |Real.tanh h|) / Real.log (N : ℝ) - 1 / (M.minOrder : ℝ))

lemma higherKappa_def (M : MixedSpinOrders) (ρ₀ : ℝ) (N : ℕ) (h : ℝ) :
    higherKappa M ρ₀ N h =
      if h = 0 then ((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)
      else min (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ))
        (2 * Real.log (higherFieldCap ρ₀ / |Real.tanh h|) / Real.log (N : ℝ) -
          1 / (M.minOrder : ℝ)) := by
  unfold higherKappa; rfl

private lemma quarter_le_field_alpha {ρ₀ h : ℝ} (hρ₀ : 0 < ρ₀) {N : ℕ} (hN1 : (1 : ℝ) < N)
    (hh0 : h ≠ 0) (hh : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) :
    1 / 4 ≤ Real.log (higherFieldCap ρ₀ / |Real.tanh h|) / Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by linarith
  have hρ_pos : 0 < higherFieldCap ρ₀ := hρ₀.trans_le (le_higherFieldCap ρ₀)
  have hth_pos : 0 < |Real.tanh h| := by
    rw [abs_pos, Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr hh0) (Real.cosh_pos h).ne'
  have hth_le : |Real.tanh h| ≤ higherFieldCap ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
    (abs_tanh_le_abs_and_lt_one h).1.trans (hh.trans
      (mul_le_mul_of_nonneg_right (le_higherFieldCap ρ₀) (Real.rpow_nonneg hN_pos.le _)))
  have hratio : (N : ℝ) ^ (1 / 4 : ℝ) ≤ higherFieldCap ρ₀ / |Real.tanh h| := by
    rw [le_div_iff₀ hth_pos]
    have hmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hN_pos]; norm_num
    calc (N : ℝ) ^ (1 / 4 : ℝ) * |Real.tanh h|
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (higherFieldCap ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hth_le (Real.rpow_nonneg hN_pos.le _)
      _ = higherFieldCap ρ₀ * 1 := by linear_combination higherFieldCap ρ₀ * hmul
      _ = higherFieldCap ρ₀ := by linarith [hρ_pos]
  rw [le_div_iff₀ (Real.log_pos hN1)]
  calc (1 / 4 : ℝ) * Real.log (N : ℝ)
      = Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) := (Real.log_rpow hN_pos _).symm
    _ ≤ Real.log (higherFieldCap ρ₀ / |Real.tanh h|) :=
        Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hratio

/-- Sandwich $\kappa_{\min} \le \kappa \le \frac{p_m - 2}{p_m}$ for $p_m \ge 3$, $N \ge P$,
$\rho_0 > 0$, and $|h| \le \rho_0 N^{-1/4}$. -/
lemma higherKappa_bounds {M : MixedSpinOrders} (hM : M.IsHigherOrder) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {N : ℕ} (hN : M.maxOrder ≤ N) {h : ℝ} (hh : |h| ≤ ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ))) :
    higherKappaMin M ≤ higherKappa M ρ₀ N h ∧
      higherKappa M ρ₀ N h ≤ ((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ) := by
  have h3 : (3 : ℝ) ≤ M.minOrder := by exact_mod_cast M.three_le_minOrder_of_isHigherOrder hM
  have hN3 : (3 : ℝ) ≤ N := by
    exact_mod_cast (M.three_le_minOrder_of_isHigherOrder hM).trans (M.minOrder_le_maxOrder.trans hN)
  rw [higherKappa_def]
  split_ifs with hh0
  · refine ⟨?_, le_rfl⟩
    rw [higherKappaMin_def, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · refine ⟨?_, min_le_left _ _⟩
    have hα := quarter_le_field_alpha hρ₀ (by linarith) hh0 hh
    simpa [higherKappaAlpha_def, mul_div_assoc] using higherKappaMin_le_higherKappaAlpha hM hα

/-- Support scale function $\Phi_N(t) = \kappa t \log\bigl(N / (C_\star t)\bigr)$ for $t > 0$
and $\Phi_N(0) = 0$. -/
noncomputable def supportScale (κ C_star : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then κ * t * Real.log ((N : ℝ) / (C_star * t)) else 0

lemma supportScale_def (κ C_star : ℝ) (N : ℕ) (t : ℝ) :
    supportScale κ C_star N t =
      if 0 < t then κ * t * Real.log ((N : ℝ) / (C_star * t)) else 0 := by
  unfold supportScale; rfl

@[simp]
lemma supportScale_zero (κ C_star : ℝ) (N : ℕ) : supportScale κ C_star N 0 = 0 := by
  simp [supportScale_def]

lemma supportScale_of_pos (κ C_star : ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    supportScale κ C_star N t = κ * t * Real.log ((N : ℝ) / (C_star * t)) := by
  simp [supportScale_def, ht]

end HigherSupportDefs

section HigherSupportMass

private lemma choose_mul_factorial_le_pow (a b : ℕ) :
    Nat.choose a b * b.factorial ≤ a ^ b := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow a b

private lemma choose_le_exp_div_pow (N v : ℕ) (hv : 1 ≤ v) :
    (Nat.choose N v : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (v : ℝ)) ^ v := by
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hfac_pos : (0 : ℝ) < v.factorial := by exact_mod_cast Nat.factorial_pos v
  have hdesc : (Nat.choose N v : ℝ) * (v.factorial : ℝ) ≤ (N : ℝ) ^ v := by
    exact_mod_cast choose_mul_factorial_le_pow N v
  have hexp : (v : ℝ) ^ v / (v.factorial : ℝ) ≤ Real.exp (v : ℝ) :=
    (Finset.single_le_sum (f := fun i ↦ (v : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self v))).trans
      (Real.sum_le_exp_of_nonneg hv_pos.le (v + 1))
  have hvv : (v : ℝ) ^ v ≤ (v.factorial : ℝ) * (Real.exp 1) ^ v := by
    rw [← Real.exp_nat_mul, mul_one]
    exact ((div_le_iff₀ hfac_pos).mp hexp).trans_eq (mul_comm _ _)
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hv_pos v)]
  calc (Nat.choose N v : ℝ) * (v : ℝ) ^ v
      ≤ (Nat.choose N v : ℝ) * ((v.factorial : ℝ) * (Real.exp 1) ^ v) :=
        mul_le_mul_of_nonneg_left hvv (Nat.cast_nonneg _)
    _ = ((Nat.choose N v : ℝ) * (v.factorial : ℝ)) * (Real.exp 1) ^ v := by ring
    _ ≤ (Real.exp 1) ^ v * (N : ℝ) ^ v :=
        (mul_le_mul_of_nonneg_right hdesc (pow_nonneg (Real.exp_pos 1).le v)).trans_eq
          (mul_comm _ _)

private lemma choose_choose_le_pow_div_factorial (v p n : ℕ) :
    (Nat.choose (Nat.choose v p) n : ℝ) ≤
      (((v : ℝ) ^ p / (p.factorial : ℝ)) ^ n) / (n.factorial : ℝ) := by
  have hinner : (Nat.choose v p : ℝ) ≤ (v : ℝ) ^ p / (p.factorial : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos p)]
    exact_mod_cast choose_mul_factorial_le_pow v p
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n)]
  exact ((by exact_mod_cast choose_mul_factorial_le_pow (Nat.choose v p) n) :
    (Nat.choose (Nat.choose v p) n : ℝ) * (n.factorial : ℝ) ≤ (Nat.choose v p : ℝ) ^ n).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hinner n)

private lemma two_mul_usedVertices_sub_odd_le_degree_sum {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) :
    2 * (usedVertices Γ).card - (oddVertices Γ).card ≤ ∑ e ∈ Γ, e.1.card ∧
      (usedVertices Γ).card ≤ ∑ e ∈ Γ, e.1.card := by
  have hdeg : ∑ i ∈ usedVertices Γ, hyperDegree Γ i = ∑ e ∈ Γ, e.1.card := by
    calc ∑ i ∈ usedVertices Γ, hyperDegree Γ i
        = ∑ i ∈ usedVertices Γ, ∑ e ∈ Γ, if i ∈ e.1 then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [hyperDegree_def, Finset.card_filter]
      _ = ∑ e ∈ Γ, ∑ i ∈ usedVertices Γ, if i ∈ e.1 then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ Γ, e.1.card := Finset.sum_congr rfl fun e he ↦ by
          rw [← Finset.card_filter]; congr 1; ext i
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hi ↦ (mem_usedVertices_iff Γ i).mpr ⟨e, he, hi⟩
  rw [← hdeg]
  have h1 : (usedVertices Γ).card ≤ ∑ i ∈ usedVertices Γ, hyperDegree Γ i := by
    simpa using Finset.sum_le_sum fun i (hi : i ∈ usedVertices Γ) ↦
      Nat.succ_le_of_lt ((hyperDegree_pos_iff Γ i).mpr hi)
  have h2 : ∑ i ∈ usedVertices Γ, (if i ∈ oddVertices Γ then 1 else 2) ≤
      ∑ i ∈ usedVertices Γ, hyperDegree Γ i := Finset.sum_le_sum fun i hi ↦ by
    have hpos := (hyperDegree_pos_iff Γ i).mpr hi
    split_ifs with hodd
    · omega
    · obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ((mem_oddVertices_iff Γ i).not.mp hodd); omega
  have h4 : ∑ i ∈ usedVertices Γ, (if i ∈ oddVertices Γ then 1 else 0) = (oddVertices Γ).card := by
    rw [← Finset.card_filter]; congr 1; ext i
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hi ↦ oddVertices_subset_usedVertices Γ hi
  have hsum : ∑ i ∈ usedVertices Γ, (if i ∈ oddVertices Γ then 1 else 2) +
      (oddVertices Γ).card = 2 * (usedVertices Γ).card := by
    rw [← h4, ← Finset.sum_add_distrib]
    simpa [mul_comm] using Finset.sum_congr rfl fun i (_ : i ∈ usedVertices Γ) ↦
      (by split_ifs <;> omega :
        (if i ∈ oddVertices Γ then 1 else 2) + (if i ∈ oddVertices Γ then 1 else 0) = 2)
  exact ⟨by omega, h1⟩

private lemma degree_sum_eq_order_sum {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) :
    ∑ e ∈ Γ, e.1.card = ∑ p ∈ M.orders, p * (Γ.filter fun e ↦ e.1.card = p).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Γ) (t := M.orders) (g := fun e ↦ e.1.card)
    (fun e _ ↦ e.2)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc ∑ e ∈ Γ.filter (fun e ↦ e.1.card = p), e.1.card
      = ∑ _e ∈ Γ.filter (fun e ↦ e.1.card = p), p :=
        Finset.sum_congr rfl fun _ he ↦ (Finset.mem_filter.mp he).2
    _ = p * (Γ.filter fun e ↦ e.1.card = p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_clusters_subset_fixed_counts (M : MixedSpinOrders) (N : ℕ)
    (U : Finset (Fin N)) (n : ℕ → ℕ) :
    (((Finset.univ : Finset (Finset (Interaction M N))).filter
      (fun Γ ↦ usedVertices Γ ⊆ U ∧ ∀ p ∈ M.orders,
        (Γ.filter fun e ↦ e.1.card = p).card = n p)).card : ℕ) ≤
      ∏ p ∈ M.orders, Nat.choose (Nat.choose U.card p) (n p) := by
  let S := (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ usedVertices Γ ⊆ U ∧ ∀ p ∈ M.orders, (Γ.filter fun e ↦ e.1.card = p).card = n p)
  let φ : Finset (Interaction M N) → (∀ p : M.orders, Finset (Finset (Fin N))) :=
    fun Γ p ↦ (Γ.filter fun e ↦ e.1.card = p.1).image Subtype.val
  have hmaps : ∀ Γ ∈ S, φ Γ ∈ Fintype.piFinset
      (fun p : M.orders ↦ (U.powersetCard p.1).powersetCard (n p.1)) := fun Γ hΓ ↦ by
    obtain ⟨hsub, hcnt⟩ := (Finset.mem_filter.mp hΓ).2
    refine Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_powersetCard.mpr ⟨fun s hs ↦ ?_, ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨heΓ, hecard⟩ := Finset.mem_filter.mp he
      exact Finset.mem_powersetCard.mpr
        ⟨fun i hi ↦ hsub ((mem_usedVertices_iff Γ i).mpr ⟨e, heΓ, hi⟩), hecard⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcnt p.1 p.2
  have hinj : Set.InjOn φ (S : Set (Finset (Interaction M N))) := fun Γ₁ _ Γ₂ _ hEq ↦ by
    ext e
    have hiff : ∀ Δ : Finset (Interaction M N), e.1 ∈ φ Δ ⟨e.1.card, e.2⟩ ↔ e ∈ Δ := fun Δ ↦ by
      simp only [φ, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨e', ⟨he', _⟩, hval⟩ ↦ Subtype.ext hval ▸ he', fun he ↦ ⟨e, ⟨he, rfl⟩, rfl⟩⟩
    rw [← hiff Γ₁, ← hiff Γ₂, congr_fun hEq ⟨e.1.card, e.2⟩]
  refine (Finset.card_le_card_of_injOn φ hmaps hinj).trans_eq ?_
  rw [Fintype.card_piFinset, ← Finset.prod_coe_sort M.orders]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Finset.card_powersetCard, Finset.card_powersetCard]

private lemma order_sum_ratio_ge {M : MixedSpinOrders} (hM : M.IsHigherOrder) (n : ℕ → ℕ) :
    (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)) * (∑ p ∈ M.orders, (p : ℝ) * (n p : ℝ)) ≤
      ∑ p ∈ M.orders, ((p : ℝ) - 1) * (n p : ℝ) := by
  have h3 : (3 : ℝ) ≤ M.minOrder := by exact_mod_cast M.three_le_minOrder_of_isHigherOrder hM
  have hp_pos : (0 : ℝ) < M.minOrder := by linarith
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpm : (M.minOrder : ℝ) ≤ p := by exact_mod_cast M.minOrder_le hp
  have hratio : ((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    rw [div_le_div_iff₀ hp_pos (by linarith)]; nlinarith
  have hstep : (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)) * (p : ℝ) ≤ (p : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_right hratio (show (0 : ℝ) ≤ p by linarith)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  calc ((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ) * ((p : ℝ) * (n p : ℝ))
      = (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ) * (p : ℝ)) * (n p : ℝ) := by ring
    _ ≤ ((p : ℝ) - 1) * (n p : ℝ) := mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)

private lemma higher_exponent_ge {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    (α : ℝ) (v : ℕ) (n : ℕ → ℕ) (hd : v ≤ ∑ p ∈ M.orders, p * n p) :
    higherKappaAlpha M α * (v : ℝ) ≤
      -(v : ℝ) + (∑ p ∈ M.orders, ((p : ℝ) - 1) * (n p : ℝ)) +
        2 * α * max (2 * (v : ℝ) - (∑ p ∈ M.orders, (p : ℝ) * (n p : ℝ))) 0 := by
  set d : ℝ := ∑ p ∈ M.orders, (p : ℝ) * (n p : ℝ)
  have h3 : (3 : ℝ) ≤ M.minOrder := by exact_mod_cast M.three_le_minOrder_of_isHigherOrder hM
  have hp_pos : (0 : ℝ) < M.minOrder := by linarith
  have hdv : (v : ℝ) ≤ d := by simpa [d] using (Nat.cast_le (α := ℝ)).mpr hd
  have hsum_ge := order_sum_ratio_ge hM n
  have hg_2v : higherKappaAlpha M α * (v : ℝ) ≤
      (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ) := by
    rw [higherKappaAlpha_def]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg v)
  have hg_ge : higherKappaAlpha M α * (v : ℝ) ≤
      -(v : ℝ) + (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)) * d +
        2 * α * max (2 * (v : ℝ) - d) 0 := by
    by_cases h2v : d ≤ 2 * (v : ℝ)
    · rw [max_eq_left (by linarith : 0 ≤ 2 * (v : ℝ) - d)]
      have hg_v : higherKappaAlpha M α * (v : ℝ) ≤ (2 * α - 1 / (M.minOrder : ℝ)) * (v : ℝ) := by
        rw [higherKappaAlpha_def]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg v)
      have haff1 : -(v : ℝ) + (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)) * d +
            2 * α * (2 * (v : ℝ) - d) =
          (2 * α - 1 / (M.minOrder : ℝ)) * (v : ℝ) +
            ((((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)) - 2 * α) * (d - (v : ℝ)) := by
        field_simp [hp_pos.ne']; ring
      have haff2 : -(v : ℝ) + (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)) * d +
            2 * α * (2 * (v : ℝ) - d) =
          (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ) +
            (2 * α - (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ))) * (2 * (v : ℝ) - d) := by
        field_simp [hp_pos.ne']; ring
      by_cases hslope : 2 * α ≤ ((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)
      · rw [haff1]; nlinarith
      · rw [haff2]; nlinarith
    · push Not at h2v
      rw [max_eq_right (by linarith : 2 * (v : ℝ) - d ≤ 0), mul_zero, add_zero]
      have hcoeff : 0 ≤ ((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ) :=
        div_nonneg (by linarith) hp_pos.le
      have hstep : -(v : ℝ) + (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)) * (2 * (v : ℝ)) =
          (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ) := by
        field_simp [hp_pos.ne']; ring
      nlinarith
  linarith

private lemma higherVertexMass_fiber_le {M : MixedSpinOrders} {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ β h κ₀ : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β₀)
    {N v : ℕ} (hv1 : 1 ≤ v) (hvN : v ≤ N) (U : Finset (Fin N)) (hUcard : U.card = v)
    (n : ℕ → ℕ)
    (hfield : ∀ Γ : Finset (Interaction M N), (usedVertices Γ).card = v →
      Real.tanh h ^ (2 * (oddVertices Γ).card) *
        ((v : ℝ) / (N : ℝ)) ^
          ((∑ p ∈ M.orders, ((p : ℝ) - 1) * ((Γ.filter fun e ↦ e.1.card = p).card : ℝ)) -
            (v : ℝ)) ≤
      (higherFieldCap ρ₀) ^ (2 * v) * ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ))) :
    (∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
        (fun Γ ↦ usedVertices Γ = U ∧
          ∀ p ∈ M.orders, (Γ.filter fun e ↦ e.1.card = p).card = n p),
          Real.tanh h ^ (2 * (oddVertices Γ).card) *
            ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
      ((v : ℝ) / (N : ℝ)) ^ v * (higherFieldCap ρ₀) ^ (2 * v) *
        ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ)) *
        ∏ p ∈ M.orders,
          ((β₀ ^ 2 * (M.coeff p) ^ 2 * (v : ℝ) / (p.factorial : ℝ)) ^ n p /
            ((n p).factorial : ℝ)) := by
  have hN1 : 1 ≤ N := hv1.trans hvN
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hvN_pos : 0 < (v : ℝ) / (N : ℝ) := div_pos hv_pos hN_pos
  have hρ_nn : 0 ≤ higherFieldCap ρ₀ := by linarith [one_le_higherFieldCap ρ₀]
  let S := (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ usedVertices Γ = U ∧ ∀ p ∈ M.orders, (Γ.filter fun e ↦ e.1.card = p).card = n p)
  let A : ℕ → ℝ := fun p ↦ (β₀ ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1)) ^ n p
  let B : ℕ → ℝ := fun p ↦ ((v : ℝ) / (N : ℝ)) ^ (-((p : ℝ) - 1) * (n p : ℝ))
  let C : ℕ → ℝ := fun p ↦ ((v : ℝ) ^ p / (p.factorial : ℝ)) ^ n p / ((n p).factorial : ℝ)
  let pref : ℝ := ((v : ℝ) / (N : ℝ)) ^ v * (higherFieldCap ρ₀) ^ (2 * v) *
    ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ))
  have hterm : ∀ Γ ∈ S,
      Real.tanh h ^ (2 * (oddVertices Γ).card) * (∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
        pref * ((∏ p ∈ M.orders, A p) * (∏ p ∈ M.orders, B p)) := fun Γ hΓ ↦ by
    obtain ⟨hΓU, hcnt⟩ := (Finset.mem_filter.mp hΓ).2
    have hprod_eq : ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card =
        ∏ p ∈ M.orders, (edgeSecondMoment M μ N β p) ^ n p := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Γ) (t := M.orders) (g := fun e ↦ e.1.card)
        (fun e _ ↦ e.2)]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      calc ∏ e ∈ Γ.filter (fun e ↦ e.1.card = p), edgeSecondMoment M μ N β e.1.card
          = ∏ _e ∈ Γ.filter (fun e ↦ e.1.card = p), edgeSecondMoment M μ N β p :=
            Finset.prod_congr rfl fun _ he ↦ by rw [(Finset.mem_filter.mp he).2]
        _ = (edgeSecondMoment M μ N β p) ^ n p := by rw [Finset.prod_const, hcnt p hp]
    have hprod_le : ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card ≤ ∏ p ∈ M.orders, A p := by
      rw [hprod_eq]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (edgeSecondMoment_nonneg ..) _)
        fun p hp ↦ pow_le_pow_left₀ (edgeSecondMoment_nonneg ..)
          (edgeSecondMoment_le_sq M hμ hN1 hβ0 hβ (M.two_le_order p hp)) _
    set E : ℝ := (∑ p ∈ M.orders, ((p : ℝ) - 1) * ((Γ.filter fun e ↦ e.1.card = p).card : ℝ)) -
      (v : ℝ)
    have hE_cancel : ((v : ℝ) / (N : ℝ)) ^ E * (((v : ℝ) / (N : ℝ)) ^ v * ∏ p ∈ M.orders, B p) =
        1 := by
      have hsum_eq : ∑ p ∈ M.orders, -((p : ℝ) - 1) * (n p : ℝ) = -(E + (v : ℝ)) := by
        dsimp [E]; rw [sub_add_cancel, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [hcnt p hp]; ring
      have hB_eq : ∏ p ∈ M.orders, B p = ((v : ℝ) / (N : ℝ)) ^ (-(E + (v : ℝ))) := by
        dsimp [B]; rw [← Real.rpow_sum_of_pos hvN_pos, hsum_eq]
      rw [hB_eq, ← Real.rpow_natCast ((v : ℝ) / (N : ℝ)) v, ← Real.rpow_add hvN_pos,
        ← Real.rpow_add hvN_pos, show E + ((v : ℝ) + -(E + (v : ℝ))) = 0 by ring, Real.rpow_zero]
    have htanh_nn : 0 ≤ Real.tanh h ^ (2 * (oddVertices Γ).card) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hAB_nn : 0 ≤ ((v : ℝ) / (N : ℝ)) ^ v * (∏ p ∈ M.orders, B p) * (∏ p ∈ M.orders, A p) :=
      mul_nonneg (mul_nonneg (pow_nonneg hvN_pos.le _)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hvN_pos.le _))
        (Finset.prod_nonneg fun _ _ ↦ by dsimp [A]; positivity)
    calc Real.tanh h ^ (2 * (oddVertices Γ).card) * (∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card)
        ≤ Real.tanh h ^ (2 * (oddVertices Γ).card) * (∏ p ∈ M.orders, A p) :=
          mul_le_mul_of_nonneg_left hprod_le htanh_nn
      _ = (Real.tanh h ^ (2 * (oddVertices Γ).card) * ((v : ℝ) / (N : ℝ)) ^ E) *
            (((v : ℝ) / (N : ℝ)) ^ v * (∏ p ∈ M.orders, B p) * (∏ p ∈ M.orders, A p)) := by
          linear_combination -(Real.tanh h ^ (2 * (oddVertices Γ).card) * (∏ p ∈ M.orders, A p)) *
            hE_cancel
      _ ≤ ((higherFieldCap ρ₀) ^ (2 * v) * ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ))) *
            (((v : ℝ) / (N : ℝ)) ^ v * (∏ p ∈ M.orders, B p) * (∏ p ∈ M.orders, A p)) :=
          mul_le_mul_of_nonneg_right (hfield Γ (hΓU ▸ hUcard)) hAB_nn
      _ = pref * ((∏ p ∈ M.orders, A p) * (∏ p ∈ M.orders, B p)) := by dsimp [pref]; ring
  have hcard : (S.card : ℝ) ≤ ∏ p ∈ M.orders, C p := by
    have hsub : S ⊆ (Finset.univ : Finset (Finset (Interaction M N))).filter
        (fun Γ ↦ usedVertices Γ ⊆ U ∧ ∀ p ∈ M.orders, (Γ.filter fun e ↦ e.1.card = p).card = n p) :=
      fun _ hΓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hΓ).2.1.subset,
        (Finset.mem_filter.mp hΓ).2.2⟩
    have hcast : (S.card : ℝ) ≤ ∏ p ∈ M.orders, (Nat.choose (Nat.choose v p) (n p) : ℝ) := by
      rw [← hUcard]
      exact_mod_cast (Finset.card_le_card hsub).trans (card_clusters_subset_fixed_counts M N U n)
    exact hcast.trans (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun p _ ↦
      choose_choose_le_pow_div_factorial v p (n p))
  have hfactor : ∀ p ∈ M.orders, C p * (A p * B p) =
      (β₀ ^ 2 * (M.coeff p) ^ 2 * (v : ℝ) / (p.factorial : ℝ)) ^ n p / ((n p).factorial : ℝ) := by
    intro p hp
    have hp1 : 1 ≤ p := by have := M.two_le_order p hp; omega
    have hB_pow : B p = ((N : ℝ) ^ (p - 1) / (v : ℝ) ^ (p - 1)) ^ n p := by
      dsimp [B]
      rw [neg_mul, Real.rpow_neg hvN_pos.le, ← Real.inv_rpow hvN_pos.le, inv_div,
        Real.rpow_mul (div_nonneg hN_pos.le hv_pos.le), Real.rpow_natCast,
        show ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hp1]; norm_num,
        Real.rpow_natCast, div_pow]
    have hvp : (v : ℝ) ^ p = (v : ℝ) * (v : ℝ) ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, mul_comm]
    have hfac_ne : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
    have hNpow_ne : (N : ℝ) ^ (p - 1) ≠ 0 := (pow_pos hN_pos _).ne'
    have hvpow_ne : (v : ℝ) ^ (p - 1) ≠ 0 := (pow_pos hv_pos _).ne'
    dsimp [C, A]; rw [hB_pow, hvp]
    calc (((v : ℝ) * (v : ℝ) ^ (p - 1) / (p.factorial : ℝ)) ^ n p / ((n p).factorial : ℝ)) *
          ((β₀ ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1)) ^ n p *
            ((N : ℝ) ^ (p - 1) / (v : ℝ) ^ (p - 1)) ^ n p)
        = (((v : ℝ) * (v : ℝ) ^ (p - 1) / (p.factorial : ℝ)) *
            (β₀ ^ 2 * (M.coeff p) ^ 2 / (N : ℝ) ^ (p - 1)) *
            ((N : ℝ) ^ (p - 1) / (v : ℝ) ^ (p - 1))) ^ n p / ((n p).factorial : ℝ) := by
          rw [mul_pow, mul_pow]; ring
      _ = _ := by congr 2; field_simp [hfac_ne, hNpow_ne, hvpow_ne]
  have hrhs_nn : 0 ≤ pref * ((∏ p ∈ M.orders, A p) * (∏ p ∈ M.orders, B p)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hvN_pos.le _) (pow_nonneg hρ_nn _))
      (Real.rpow_nonneg hvN_pos.le _))
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by dsimp [A]; positivity)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hvN_pos.le _))
  calc ∑ Γ ∈ S, Real.tanh h ^ (2 * (oddVertices Γ).card) *
          ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card
      ≤ (S.card : ℝ) * (pref * ((∏ p ∈ M.orders, A p) * (∏ p ∈ M.orders, B p))) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (∏ p ∈ M.orders, C p) * (pref * ((∏ p ∈ M.orders, A p) * (∏ p ∈ M.orders, B p))) :=
        mul_le_mul_of_nonneg_right hcard hrhs_nn
    _ = pref * ((∏ p ∈ M.orders, C p) * ((∏ p ∈ M.orders, A p) * (∏ p ∈ M.orders, B p))) := by
        ring
    _ = pref * ∏ p ∈ M.orders, (C p * (A p * B p)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ = _ := by congr 1; exact Finset.prod_congr rfl hfactor

private lemma higherVertexMass_le_general {M : MixedSpinOrders} {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ β h κ₀ : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β₀)
    {N v : ℕ} (hv1 : 1 ≤ v) (hvN : v ≤ N)
    (hfield : ∀ Γ : Finset (Interaction M N), (usedVertices Γ).card = v →
      Real.tanh h ^ (2 * (oddVertices Γ).card) *
        ((v : ℝ) / (N : ℝ)) ^
          ((∑ p ∈ M.orders, ((p : ℝ) - 1) * ((Γ.filter fun e ↦ e.1.card = p).card : ℝ)) -
            (v : ℝ)) ≤
      (higherFieldCap ρ₀) ^ (2 * v) * ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ))) :
    higherVertexMass M μ N β h v ≤
      (higherBaseConst M β₀ ρ₀) ^ v * ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hvN_pos : 0 < (v : ℝ) / (N : ℝ) := div_pos hv_pos hN_pos
  have hρ_nn : 0 ≤ higherFieldCap ρ₀ := by linarith [one_le_higherFieldCap ρ₀]
  let K : ℕ := Fintype.card (Interaction M N) + 1
  let Tuples := M.orders → Fin K
  let countOf : Finset (Interaction M N) → Tuples := fun Γ p ↦
    ⟨(Γ.filter fun e ↦ e.1.card = p.1).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_le_univ Γ))⟩
  let edgeTerm : ℕ → ℕ → ℝ := fun p m ↦
    (β₀ ^ 2 * (M.coeff p) ^ 2 * (v : ℝ) / (p.factorial : ℝ)) ^ m / (m.factorial : ℝ)
  let pref : ℝ := ((v : ℝ) / (N : ℝ)) ^ v * (higherFieldCap ρ₀) ^ (2 * v) *
    ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ))
  have hsum_τ : ∑ τ : Tuples, ∏ p : M.orders, edgeTerm p.1 (τ p).1 ≤
      Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1)) := by
    rw [(Fintype.prod_sum (fun (p : M.orders) (k : Fin K) ↦ edgeTerm p.1 k.1)).symm]
    have hprod_le : ∏ p : M.orders, (∑ k : Fin K, edgeTerm p.1 k.1) ≤
        ∏ p : M.orders, Real.exp (β₀ ^ 2 * (M.coeff p.1) ^ 2 * (v : ℝ) / (p.1.factorial : ℝ)) := by
      refine Finset.prod_le_prod₀
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [edgeTerm]; positivity) fun p _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ edgeTerm p.1 k)]
      exact Real.sum_le_exp_of_nonneg (by positivity) K
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_coe_sort M.orders
      (fun p ↦ Real.exp (β₀ ^ 2 * (M.coeff p) ^ 2 * (v : ℝ) / (p.factorial : ℝ))),
      ← Real.exp_sum, structureFun_def, Finset.mul_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [one_pow, mul_one]; ring
  have hstepU : ∀ U ∈ (Finset.univ : Finset (Fin N)).powersetCard v,
      (∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ usedVertices Γ = U),
          Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
        pref * Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1)) := fun U hU ↦ by
    have hUcard : U.card = v := (Finset.mem_powersetCard.mp hU).2
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset Tuples)) (g := countOf)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ τ : Tuples,
        (∑ Γ ∈ ((Finset.univ : Finset (Finset (Interaction M N))).filter
            (fun Γ ↦ usedVertices Γ = U)).filter (fun Γ ↦ countOf Γ = τ),
            Real.tanh h ^ (2 * (oddVertices Γ).card) *
              ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
          pref * ∏ p : M.orders, edgeTerm p.1 (τ p).1 := fun τ ↦ by
      let n : ℕ → ℕ := fun p ↦ if hp : p ∈ M.orders then (τ ⟨p, hp⟩).1 else 0
      have heq_f : ((Finset.univ : Finset (Finset (Interaction M N))).filter
            (fun Γ ↦ usedVertices Γ = U)).filter (fun Γ ↦ countOf Γ = τ) =
          (Finset.univ : Finset (Finset (Interaction M N))).filter
            (fun Γ ↦ usedVertices Γ = U ∧
              ∀ p ∈ M.orders, (Γ.filter fun e ↦ e.1.card = p).card = n p) := by
        ext Γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
        intro _; constructor
        · intro hτ p hp; simp [n, hp, ← hτ, countOf]
        · intro hall; funext p; exact Fin.ext (by simpa [countOf, n, p.2] using hall p.1 p.2)
      rw [heq_f]
      refine (higherVertexMass_fiber_le hμ hβ0 hβ hv1 hvN U hUcard n hfield).trans_eq ?_
      congr 1; rw [← Finset.prod_coe_sort M.orders]
      exact Finset.prod_congr rfl fun p _ ↦ by simp [edgeTerm, n, p.2]
    calc _ ≤ pref * ∑ τ : Tuples, ∏ p : M.orders, edgeTerm p.1 (τ p).1 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun τ _ ↦ hfib τ
      _ ≤ pref * Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1)) :=
          mul_le_mul_of_nonneg_left hsum_τ (mul_nonneg (mul_nonneg (pow_nonneg hvN_pos.le _)
            (pow_nonneg hρ_nn _)) (Real.rpow_nonneg hvN_pos.le _))
  have hchoose : (((Finset.univ : Finset (Fin N)).powersetCard v).card : ℝ) *
      ((v : ℝ) / (N : ℝ)) ^ v ≤ (Real.exp 1) ^ v := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc (Nat.choose N v : ℝ) * ((v : ℝ) / (N : ℝ)) ^ v
        ≤ (Real.exp 1 * (N : ℝ) / (v : ℝ)) ^ v * ((v : ℝ) / (N : ℝ)) ^ v :=
          mul_le_mul_of_nonneg_right (choose_le_exp_div_pow N v hv1) (pow_nonneg hvN_pos.le v)
      _ = (Real.exp 1 * (N : ℝ) / (v : ℝ) * ((v : ℝ) / (N : ℝ))) ^ v := (mul_pow _ _ v).symm
      _ = (Real.exp 1) ^ v := by congr 1; field_simp [hv_pos.ne', hN_pos.ne']
  have hbase_eq : (Real.exp 1) ^ v * (higherFieldCap ρ₀) ^ (2 * v) *
      Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1)) = (higherBaseConst M β₀ ρ₀) ^ v := by
    rw [higherBaseConst_def, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, pow_mul]
    calc Real.exp ((v : ℝ) * 1) * ((higherFieldCap ρ₀) ^ 2) ^ v *
            Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1))
        = (Real.exp ((v : ℝ) * 1) * Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1))) *
            ((higherFieldCap ρ₀) ^ 2) ^ v := by ring
      _ = Real.exp ((v : ℝ) * (1 + β₀ ^ 2 * structureFun M 1)) *
            ((higherFieldCap ρ₀) ^ 2) ^ v := by rw [← Real.exp_add]; congr 2; ring
  rw [higherVertexMass_def, ← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (Fin N)).powersetCard v) (g := usedVertices)
    (fun Γ hΓ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hΓ).2⟩)]
  have hrewrite : ∀ U ∈ (Finset.univ : Finset (Fin N)).powersetCard v,
      ((Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (usedVertices Γ).card = v)).filter (fun Γ ↦ usedVertices Γ = U) =
        (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ usedVertices Γ = U) :=
    fun U hU ↦ by
      ext Γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hEq; rw [hEq]; exact (Finset.mem_powersetCard.mp hU).2
  have hsumU : ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard v,
      ∑ Γ ∈ ((Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (usedVertices Γ).card = v)).filter (fun Γ ↦ usedVertices Γ = U),
        Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card ≤
      ((((Finset.univ : Finset (Fin N)).powersetCard v).card : ℝ) * ((v : ℝ) / (N : ℝ)) ^ v) *
        ((higherFieldCap ρ₀) ^ (2 * v) * Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1)) *
          ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ))) := by
    calc _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin N)).powersetCard v,
            (pref * Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1))) :=
          Finset.sum_le_sum fun U hU ↦ by rw [hrewrite U hU]; exact hstepU U hU
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [pref]; ring
  calc _ ≤ (Real.exp 1) ^ v *
        ((higherFieldCap ρ₀) ^ (2 * v) * Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1)) *
          ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ))) :=
      hsumU.trans (mul_le_mul_of_nonneg_right hchoose
        (mul_nonneg (mul_nonneg (pow_nonneg hρ_nn _) (Real.exp_pos _).le)
          (Real.rpow_nonneg hvN_pos.le _)))
    _ = ((Real.exp 1) ^ v * (higherFieldCap ρ₀) ^ (2 * v) *
          Real.exp ((v : ℝ) * (β₀ ^ 2 * structureFun M 1))) *
          ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ)) := by ring
    _ = (higherBaseConst M β₀ ρ₀) ^ v * ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ)) := by rw [hbase_eq]

private lemma baseConst_pow_le_scaleConst_rpow {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    (β₀ ρ₀ : ℝ) {κ₀ : ℝ} (hκ : higherKappaMin M ≤ κ₀) {N v : ℕ} (hv1 : 1 ≤ v) (hvN : v ≤ N) :
    (higherBaseConst M β₀ ρ₀) ^ v * ((v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ)) ≤
      (higherScaleConst M β₀ ρ₀ * (v : ℝ) / (N : ℝ)) ^ (κ₀ * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hvN_pos : 0 < (v : ℝ) / (N : ℝ) := div_pos hv_pos hN_pos
  have hC0 : 1 ≤ higherBaseConst M β₀ ρ₀ := one_le_higherBaseConst M β₀ ρ₀
  have hCstar : 0 ≤ higherScaleConst M β₀ ρ₀ := by linarith [one_le_higherScaleConst hM β₀ ρ₀]
  have hCstar_pow : higherBaseConst M β₀ ρ₀ ≤ (higherScaleConst M β₀ ρ₀) ^ κ₀ := by
    rw [higherScaleConst_def, ← Real.rpow_mul (by linarith)]
    calc higherBaseConst M β₀ ρ₀
        = (higherBaseConst M β₀ ρ₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (higherBaseConst M β₀ ρ₀) ^ (1 / higherKappaMin M * κ₀) := by
          refine Real.rpow_le_rpow_of_exponent_le hC0 ?_
          rw [one_div, inv_mul_eq_div, one_le_div (higherKappaMin_pos hM)]; exact hκ
  have hpow_v : (higherBaseConst M β₀ ρ₀) ^ v ≤ (higherScaleConst M β₀ ρ₀) ^ (κ₀ * (v : ℝ)) :=
    (pow_le_pow_left₀ (by linarith) hCstar_pow v).trans_eq
      (by rw [← Real.rpow_natCast _ v, ← Real.rpow_mul hCstar])
  rw [mul_div_assoc, Real.mul_rpow hCstar hvN_pos.le]
  exact mul_le_mul_of_nonneg_right hpow_v (Real.rpow_nonneg hvN_pos.le _)

/-- Support-size second-moment decay bound for pure higher-order mixtures ($p_m \ge 3$): for
$\alpha \ge 1/4$, $|\tanh h| \le \rho_1 N^{-\alpha}$, and $1 \le v \le N$,
$M_{N,v} \le C_0^v (v/N)^{\kappa_\alpha v} \le (C_\star v / N)^{\kappa_\alpha v}$. -/
theorem higherVertexMass_le {M : MixedSpinOrders} (hM : M.IsHigherOrder) {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ β h α : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β₀)
    (hα : 1 / 4 ≤ α) {N v : ℕ} (hv1 : 1 ≤ v) (hvN : v ≤ N)
    (hh : |Real.tanh h| ≤ higherFieldCap ρ₀ * (N : ℝ) ^ (-α)) :
    higherVertexMass M μ N β h v ≤
        (higherBaseConst M β₀ ρ₀) ^ v * ((v : ℝ) / (N : ℝ)) ^ (higherKappaAlpha M α * (v : ℝ)) ∧
      (higherBaseConst M β₀ ρ₀) ^ v * ((v : ℝ) / (N : ℝ)) ^ (higherKappaAlpha M α * (v : ℝ)) ≤
        (higherScaleConst M β₀ ρ₀ * (v : ℝ) / (N : ℝ)) ^ (higherKappaAlpha M α * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hvN_pos : 0 < (v : ℝ) / (N : ℝ) := div_pos hv_pos hN_pos
  have hvN_le : (v : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hvN)
  refine ⟨higherVertexMass_le_general hμ hβ0 hβ hv1 hvN fun Γ hΓv ↦ ?_,
    baseConst_pow_le_scaleConst_rpow hM β₀ ρ₀ (higherKappaMin_le_higherKappaAlpha hM hα) hv1 hvN⟩
  let n : ℕ → ℕ := fun p ↦ (Γ.filter fun e ↦ e.1.card = p).card
  obtain ⟨h2v_sub, hv_le_d⟩ := two_mul_usedVertices_sub_odd_le_degree_sum Γ
  rw [hΓv, degree_sum_eq_order_sum] at h2v_sub hv_le_d
  set d : ℕ := ∑ p ∈ M.orders, p * n p
  set ℓ : ℕ := 2 * v - d
  have hℓ_real : (ℓ : ℝ) = max (2 * (v : ℝ) - (∑ p ∈ M.orders, (p : ℝ) * (n p : ℝ))) 0 := by
    have hd_cast : (d : ℝ) = ∑ p ∈ M.orders, (p : ℝ) * (n p : ℝ) := by simp [d]
    rw [← hd_cast]
    by_cases hle : d ≤ 2 * v
    · have hle_r : (d : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast hle
      rw [max_eq_left (by linarith)]; dsimp [ℓ]; rw [Nat.cast_sub hle]; push_cast; rfl
    · have hgt : 2 * v ≤ d := by omega
      have hgt_r : 2 * (v : ℝ) ≤ (d : ℝ) := by exact_mod_cast hgt
      rw [max_eq_right (by linarith)]; dsimp [ℓ]; rw [Nat.sub_eq_zero_of_le hgt]; simp
  have htanh_le : Real.tanh h ^ (2 * (oddVertices Γ).card) ≤
      (higherFieldCap ρ₀) ^ (2 * v) * ((v : ℝ) / (N : ℝ)) ^ (2 * α * (ℓ : ℝ)) := by
    have h1 : Real.tanh h ^ (2 * (oddVertices Γ).card) =
        |Real.tanh h| ^ (2 * (oddVertices Γ).card) := by rw [pow_mul, pow_mul, sq_abs]
    have h2 : |Real.tanh h| ^ (2 * (oddVertices Γ).card) ≤ |Real.tanh h| ^ (2 * ℓ) :=
      pow_le_pow_of_le_one (abs_nonneg _) (abs_tanh_le_abs_and_lt_one h).2.le (by omega)
    have h3 : |Real.tanh h| ^ (2 * ℓ) ≤
        (higherFieldCap ρ₀) ^ (2 * ℓ) * (N : ℝ) ^ (-(2 * α * (ℓ : ℝ))) := by
      calc |Real.tanh h| ^ (2 * ℓ)
          ≤ (higherFieldCap ρ₀ * (N : ℝ) ^ (-α)) ^ (2 * ℓ) :=
            pow_le_pow_left₀ (abs_nonneg _) hh (2 * ℓ)
        _ = (higherFieldCap ρ₀) ^ (2 * ℓ) * ((N : ℝ) ^ (-α)) ^ (2 * ℓ) := mul_pow _ _ _
        _ = (higherFieldCap ρ₀) ^ (2 * ℓ) * (N : ℝ) ^ (-(2 * α * (ℓ : ℝ))) := by
            congr 1; rw [← Real.rpow_natCast _ (2 * ℓ), ← Real.rpow_mul hN_pos.le]
            congr 1; push_cast; ring
    have hρ_pow : (higherFieldCap ρ₀) ^ (2 * ℓ) ≤ (higherFieldCap ρ₀) ^ (2 * v) :=
      pow_le_pow_right₀ (one_le_higherFieldCap ρ₀) (by omega)
    have hN_pow : (N : ℝ) ^ (-(2 * α * (ℓ : ℝ))) ≤ ((v : ℝ) / (N : ℝ)) ^ (2 * α * (ℓ : ℝ)) := by
      rw [Real.div_rpow hv_pos.le hN_pos.le, Real.rpow_neg hN_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_right
        (Real.one_le_rpow (by exact_mod_cast hv1) (by positivity)) (Real.rpow_nonneg hN_pos.le _)
    exact h1.trans_le (h2.trans (h3.trans (mul_le_mul hρ_pow hN_pow (Real.rpow_nonneg hN_pos.le _)
      (pow_nonneg (by linarith [one_le_higherFieldCap ρ₀]) _))))
  have hexp := higher_exponent_ge hM α v n hv_le_d
  rw [← hℓ_real] at hexp
  have hrpow_le : ((v : ℝ) / (N : ℝ)) ^ (2 * α * (ℓ : ℝ)) *
      ((v : ℝ) / (N : ℝ)) ^ ((∑ p ∈ M.orders, ((p : ℝ) - 1) * (n p : ℝ)) - (v : ℝ)) ≤
      ((v : ℝ) / (N : ℝ)) ^ (higherKappaAlpha M α * (v : ℝ)) := by
    rw [← Real.rpow_add hvN_pos]
    exact Real.rpow_le_rpow_of_exponent_ge hvN_pos hvN_le (by linarith)
  calc Real.tanh h ^ (2 * (oddVertices Γ).card) *
        ((v : ℝ) / (N : ℝ)) ^ ((∑ p ∈ M.orders, ((p : ℝ) - 1) * (n p : ℝ)) - (v : ℝ))
      ≤ ((higherFieldCap ρ₀) ^ (2 * v) * ((v : ℝ) / (N : ℝ)) ^ (2 * α * (ℓ : ℝ))) *
        ((v : ℝ) / (N : ℝ)) ^ ((∑ p ∈ M.orders, ((p : ℝ) - 1) * (n p : ℝ)) - (v : ℝ)) :=
        mul_le_mul_of_nonneg_right htanh_le (Real.rpow_nonneg hvN_pos.le _)
    _ = (higherFieldCap ρ₀) ^ (2 * v) *
        (((v : ℝ) / (N : ℝ)) ^ (2 * α * (ℓ : ℝ)) *
          ((v : ℝ) / (N : ℝ)) ^ ((∑ p ∈ M.orders, ((p : ℝ) - 1) * (n p : ℝ)) - (v : ℝ))) := by ring
    _ ≤ (higherFieldCap ρ₀) ^ (2 * v) * ((v : ℝ) / (N : ℝ)) ^ (higherKappaAlpha M α * (v : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_le (pow_nonneg (by linarith [one_le_higherFieldCap ρ₀]) _)

/-- Zero-field support-size second-moment decay bound for pure higher-order mixtures ($p_m \ge 3$):
for $1 \le v \le N$,
$M_{N,v}(h=0) \le C_0^v (v/N)^{\frac{p_m - 2}{p_m} v} \le (C_\star v / N)^{\frac{p_m - 2}{p_m} v}$.
-/
theorem higherVertexMass_zero_field_le {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    {μ : Measure ℝ} (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β₀)
    {N v : ℕ} (hv1 : 1 ≤ v) (hvN : v ≤ N) :
    higherVertexMass M μ N β 0 v ≤
        (higherBaseConst M β₀ ρ₀) ^ v *
          ((v : ℝ) / (N : ℝ)) ^ ((((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ)) ∧
      (higherBaseConst M β₀ ρ₀) ^ v *
          ((v : ℝ) / (N : ℝ)) ^ ((((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ)) ≤
        (higherScaleConst M β₀ ρ₀ * (v : ℝ) / (N : ℝ)) ^
          ((((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ)) := by
  have h3 : (3 : ℝ) ≤ M.minOrder := by exact_mod_cast M.three_le_minOrder_of_isHigherOrder hM
  have hp_pos : (0 : ℝ) < M.minOrder := by linarith
  have hκ_le : higherKappaMin M ≤ ((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ) := by
    rw [higherKappaMin_def, div_le_div_iff₀ (by linarith) hp_pos]; nlinarith
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hvN_pos : 0 < (v : ℝ) / (N : ℝ) := div_pos hv_pos hN_pos
  have hvN_le : (v : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hvN)
  refine ⟨higherVertexMass_le_general hμ hβ0 hβ hv1 hvN fun Γ hΓv ↦ ?_,
    baseConst_pow_le_scaleConst_rpow hM β₀ ρ₀ hκ_le hv1 hvN⟩
  by_cases hodd : (oddVertices Γ).card = 0
  · rw [hodd, mul_zero, pow_zero, one_mul]
    let n : ℕ → ℕ := fun p ↦ (Γ.filter fun e ↦ e.1.card = p).card
    obtain ⟨h2v_sub, _⟩ := two_mul_usedVertices_sub_odd_le_degree_sum Γ
    rw [hΓv, hodd, Nat.sub_zero, degree_sum_eq_order_sum] at h2v_sub
    have hd2v : 2 * (v : ℝ) ≤ ∑ p ∈ M.orders, (p : ℝ) * (n p : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr h2v_sub
    have hsum_ge := order_sum_ratio_ge hM n
    have hcoeff : 0 ≤ ((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ) :=
      div_nonneg (by linarith) hp_pos.le
    have heq : (((M.minOrder : ℝ) - 1) / (M.minOrder : ℝ)) * (2 * (v : ℝ)) - (v : ℝ) =
        (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ) := by field_simp [hp_pos.ne']; ring
    have hexp : (((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ) ≤
        (∑ p ∈ M.orders, ((p : ℝ) - 1) * (n p : ℝ)) - (v : ℝ) := by nlinarith
    calc ((v : ℝ) / (N : ℝ)) ^ ((∑ p ∈ M.orders, ((p : ℝ) - 1) * (n p : ℝ)) - (v : ℝ))
        ≤ ((v : ℝ) / (N : ℝ)) ^ ((((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hvN_pos hvN_le hexp
      _ ≤ (higherFieldCap ρ₀) ^ (2 * v) *
          ((v : ℝ) / (N : ℝ)) ^ ((((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ)) := by
          have h1 : 1 ≤ (higherFieldCap ρ₀) ^ (2 * v) := one_le_pow₀ (one_le_higherFieldCap ρ₀)
          nlinarith [Real.rpow_nonneg hvN_pos.le
            ((((M.minOrder : ℝ) - 2) / (M.minOrder : ℝ)) * (v : ℝ))]
  · rw [Real.tanh_zero, zero_pow (by omega), zero_mul]
    exact mul_nonneg (pow_nonneg (by linarith [one_le_higherFieldCap ρ₀]) _)
      (Real.rpow_nonneg hvN_pos.le _)

/-- Unified exponential support-mass bound $M_{N,v} \le e^{-\Phi_N(v)}$ in the weak-field regime
for pure higher-order mixtures ($p_m \ge 3$, $N \ge P$, $1 \le v \le N$). -/
theorem higherVertexMass_le_exp_neg_supportScale {M : MixedSpinOrders} (hM : M.IsHigherOrder)
    {μ : Measure ℝ} (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ β h : ℝ} {N v : ℕ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : M.maxOrder ≤ N) (hv1 : 1 ≤ v) (hvN : v ≤ N) :
    higherVertexMass M μ N β h v ≤
      Real.exp (-supportScale (higherKappa M ρ₀ N h) (higherScaleConst M β₀ ρ₀) N v) := by
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hN3 : (3 : ℝ) ≤ N := by
    exact_mod_cast (M.three_le_minOrder_of_isHigherOrder hM).trans (M.minOrder_le_maxOrder.trans hN)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hCstar_pos : 0 < higherScaleConst M β₀ ρ₀ := by
    linarith [one_le_higherScaleConst hM β₀ ρ₀]
  have hexp_eq : Real.exp (-supportScale (higherKappa M ρ₀ N h) (higherScaleConst M β₀ ρ₀) N v) =
      (higherScaleConst M β₀ ρ₀ * (v : ℝ) / (N : ℝ)) ^ (higherKappa M ρ₀ N h * (v : ℝ)) := by
    rw [supportScale_of_pos _ _ _ hv_pos, Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [show Real.log (higherScaleConst M β₀ ρ₀ * (v : ℝ) / (N : ℝ)) =
      -Real.log ((N : ℝ) / (higherScaleConst M β₀ ρ₀ * (v : ℝ))) by rw [← Real.log_inv, inv_div]]
    ring
  rw [hexp_eq]
  by_cases hh0 : h = 0
  · subst hh0; rw [higherKappa_def]; simp only [↓reduceIte]
    have h0 := higherVertexMass_zero_field_le hM hμ (ρ₀ := ρ₀) hr.beta_nonneg hr.beta_le hv1 hvN
    exact h0.1.trans h0.2
  · have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hth_pos : 0 < |Real.tanh h| := by
      rw [abs_pos, Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_ne_zero.mpr hh0) (Real.cosh_pos h).ne'
    have hρ1 : 0 < higherFieldCap ρ₀ := by linarith [one_le_higherFieldCap ρ₀]
    set α : ℝ := Real.log (higherFieldCap ρ₀ / |Real.tanh h|) / Real.log (N : ℝ)
    have hα : 1 / 4 ≤ α := quarter_le_field_alpha hr.rho0_pos (by linarith) hh0 hr.abs_h_le
    have hth_eq : |Real.tanh h| = higherFieldCap ρ₀ * (N : ℝ) ^ (-α) := by
      have hpow : (N : ℝ) ^ (-α) = |Real.tanh h| / higherFieldCap ρ₀ := by
        rw [Real.rpow_def_of_pos hN_pos]
        have harg : Real.log (N : ℝ) * (-α) = Real.log (|Real.tanh h| / higherFieldCap ρ₀) := by
          rw [show Real.log (|Real.tanh h| / higherFieldCap ρ₀) =
            -Real.log (higherFieldCap ρ₀ / |Real.tanh h|) by rw [← Real.log_inv, inv_div]]
          dsimp [α]; field_simp [hlogN.ne']
        rw [harg, Real.exp_log (div_pos hth_pos hρ1)]
      rw [hpow, mul_div_cancel₀ _ hρ1.ne']
    have hκ_eq : higherKappa M ρ₀ N h = higherKappaAlpha M α := by
      rw [higherKappa_def, higherKappaAlpha_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hh0)]
      dsimp [α]; ring_nf
    rw [hκ_eq]
    have hlem := higherVertexMass_le hM hμ hr.beta_nonneg hr.beta_le hα hv1 hvN hth_eq.le
    exact hlem.1.trans hlem.2

end HigherSupportMass

/-! ### Mean-Square Support Truncation Bound -/

section HigherTruncation

/-- Derivative of the support scale function $\Phi_N(t) = \kappa t \log\bigl(N / (C_\star t)\bigr)$
at every $t > 0$: $\Phi_N'(t) = \kappa \bigl(\log(N / (C_\star t)) - 1\bigr)$. -/
lemma hasDerivAt_supportScale {κ C_star : ℝ} {N : ℕ} (hN : 0 < (N : ℝ))
    (hC : 0 < C_star) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (supportScale κ C_star N) (κ * (Real.log ((N : ℝ) / (C_star * t)) - 1)) t := by
  have hfn : (fun x : ℝ ↦ κ * x * Real.log ((N : ℝ) / (C_star * x))) =ᶠ[nhds t]
      supportScale κ C_star N := by
    filter_upwards [lt_mem_nhds ht] with x hx; exact (supportScale_of_pos κ C_star N hx).symm
  have harg_pos : 0 < (N : ℝ) / (C_star * t) := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ κ * x) κ t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul κ
  have h2 : HasDerivAt (fun x : ℝ ↦ (N : ℝ) / (C_star * x))
      (-(N : ℝ) / (C_star * t ^ 2)) t := by
    have heq : (fun x : ℝ ↦ ((N : ℝ) / C_star) * x⁻¹) = fun x : ℝ ↦ (N : ℝ) / (C_star * x) := by
      ext x; rw [← div_eq_mul_inv, div_div]
    rw [← heq]
    have hsc := (hasDerivAt_inv ht.ne').const_mul ((N : ℝ) / C_star)
    rwa [show (N : ℝ) / C_star * -(t ^ 2)⁻¹ = -(N : ℝ) / (C_star * t ^ 2) by
      field_simp [hC.ne', ht.ne']] at hsc
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log ((N : ℝ) / (C_star * x))) (-1 / t) t := by
    have hc := HasDerivAt.log h2 harg_pos.ne'
    rwa [show -(N : ℝ) / (C_star * t ^ 2) / ((N : ℝ) / (C_star * t)) = -1 / t by
      field_simp [hN.ne', hC.ne', ht.ne']] at hc
  have hprod := h1.mul hlog
  rw [show κ * Real.log ((N : ℝ) / (C_star * t)) + κ * t * (-1 / t) =
    κ * (Real.log ((N : ℝ) / (C_star * t)) - 1) by field_simp [ht.ne']; ring] at hprod
  exact hprod.congr_of_eventuallyEq hfn.symm

/-- Linear lower bound on increments of $\Phi_N$ on $(0, \gamma N]$: when
$\kappa \bigl(\log(1 / (C_\star \gamma)) - 1\bigr) \ge 2$, we have
$\Phi_N(b) \ge \Phi_N(a) + 2 (b - a)$ for all $0 < a \le b \le \gamma N$. -/
lemma supportScale_increment_ge {κ C_star γ : ℝ} {N : ℕ}
    (hκ : 0 < κ) (hC : 0 < C_star) (hN : 0 < (N : ℝ)) (hγ : 0 < γ)
    (hderiv : 2 ≤ κ * (Real.log (1 / (C_star * γ)) - 1))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ γ * (N : ℝ)) :
    supportScale κ C_star N a + 2 * (b - a) ≤ supportScale κ C_star N b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (supportScale κ C_star N) (Set.Icc a b) := fun x hx ↦
      (hasDerivAt_supportScale hN hC (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (supportScale κ C_star N) (Set.Ioo a b) := fun x hx ↦
      (hasDerivAt_supportScale hN hC (ha.trans hx.1)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (supportScale κ C_star N) hlt hcont hdiff
    have hc_pos : 0 < c := ha.trans hc.1
    have hdc := (hasDerivAt_supportScale (κ := κ) hN hC hc_pos).deriv
    have hlog_ge : Real.log (1 / (C_star * γ)) ≤ Real.log ((N : ℝ) / (C_star * c)) := by
      refine Real.log_le_log (by positivity) ?_
      have hc_le : c ≤ γ * (N : ℝ) := hc.2.le.trans hb
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hslope_ge : 2 ≤ (supportScale κ C_star N b - supportScale κ C_star N a) / (b - a) := by
      rw [← hmv, hdc]
      exact hderiv.trans (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
    linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp hslope_ge]

private lemma sum_geom_exp_neg_two_le_two (m : ℕ) :
    ∑ j ∈ Finset.range m, Real.exp (-(2 * (j : ℝ))) ≤ 2 := by
  have hgeom : ∀ j : ℕ, Real.exp (-(2 * (j : ℝ))) = (Real.exp (-2)) ^ j := fun j ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hgeom]
  have hr_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hr_lt : Real.exp (-2) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  rw [geom_sum_eq hr_lt.ne m, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hexp_le : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
  calc (1 - (Real.exp (-2)) ^ m) / (1 - Real.exp (-2))
      ≤ 1 / (1 - Real.exp (-2)) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le m]) (by linarith)
    _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ = 2 := by norm_num

private lemma card_usedVertices_le_maxOrder_mul_card {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) :
    (usedVertices Γ).card ≤ M.maxOrder * Γ.card := by
  rw [usedVertices_def]
  calc (Γ.biUnion Subtype.val).card
      ≤ ∑ e ∈ Γ, e.1.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Γ, M.maxOrder := Finset.sum_le_sum fun e _ ↦ M.le_maxOrder e.2
    _ = M.maxOrder * Γ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Mean-square truncation bound for pure higher-order mixtures: for $p_m \ge 3$, $N \ge P$,
$\gamma \in (0, 1/4)$ with $\kappa_{\min}(\log(1 / (C_\star \gamma)) - 1) \ge 2$, and
$0 \le k < \lfloor \gamma N \rfloor$,
$$\mathbb E|\widehat Z_N - T_{N,k}|^2 \le 2 e^{-\Phi_N(k + 1)} + C_+ \theta^{2 \gamma N / P}.$$ -/
theorem integral_normPartitionFn_sub_higherRetainedSum_sq_le {M : MixedSpinOrders}
    (hM : M.IsHigherOrder) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J)
    {β₀ ρ₀ β h γ : ℝ} (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : M.maxOrder ≤ N)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (hγ_deriv : 2 ≤ higherKappaMin M * (Real.log (1 / (higherScaleConst M β₀ ρ₀ * γ)) - 1))
    {k : ℕ} (hk : k < ⌊γ * (N : ℝ)⌋₊) :
    ∫ ω, (normPartitionFn M N β h (J ω) -
        higherRetainedSum M N h (edgeWeight M N β (J ω)) k) ^ 2 ∂P ≤
      2 * Real.exp (-supportScale (higherKappa M ρ₀ N h) (higherScaleConst M β₀ ρ₀) N (k + 1)) +
        massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * γ * (N : ℝ) / (M.maxOrder : ℝ)) := by
  have hN3 : 3 ≤ N :=
    (M.three_le_minOrder_of_isHigherOrder hM).trans (M.minOrder_le_maxOrder.trans hN)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm_le_N : ⌊γ * (N : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith)
  rw [integral_normPartitionFn_sub_higherRetainedSum_sq M N hJ β h
    ((Nat.le_of_lt hk).trans hm_le_N)]
  set m : ℕ := ⌊γ * (N : ℝ)⌋₊
  have hsplit : ∑ v ∈ Finset.Icc (k + 1) N, higherVertexMass M μ N β h v =
      (∑ v ∈ Finset.Icc (k + 1) m, higherVertexMass M μ N β h v) +
        (∑ v ∈ Finset.Icc (m + 1) N, higherVertexMass M μ N β h v) := by
    have hpart : Finset.Icc (k + 1) N = Finset.Icc (k + 1) m ∪ Finset.Icc (m + 1) N := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
  rw [hsplit]
  set Φk := supportScale (higherKappa M ρ₀ N h) (higherScaleConst M β₀ ρ₀) N (k + 1)
  have hpart1 : ∑ v ∈ Finset.Icc (k + 1) m, higherVertexMass M μ N β h v ≤
      2 * Real.exp (-Φk) := by
    have hκ_bounds := higherKappa_bounds hM hr.rho0_pos hN hr.abs_h_le
    have hκm_pos : 0 < higherKappaMin M := higherKappaMin_pos hM
    have hκ_pos : 0 < higherKappa M ρ₀ N h := hκm_pos.trans_le hκ_bounds.1
    have hCstar_pos : 0 < higherScaleConst M β₀ ρ₀ := by
      linarith [one_le_higherScaleConst hM β₀ ρ₀]
    have hlog_pos : 0 ≤ Real.log (1 / (higherScaleConst M β₀ ρ₀ * γ)) - 1 := by
      by_contra! hneg; linarith [mul_neg_of_pos_of_neg hκm_pos hneg]
    have hκ_deriv : 2 ≤ higherKappa M ρ₀ N h *
        (Real.log (1 / (higherScaleConst M β₀ ρ₀ * γ)) - 1) :=
      hγ_deriv.trans (mul_le_mul_of_nonneg_right hκ_bounds.1 hlog_pos)
    have hterm : ∀ v ∈ Finset.Icc (k + 1) m,
        higherVertexMass M μ N β h v ≤
          Real.exp (-Φk) * Real.exp (-(2 * ((v - (k + 1) : ℕ) : ℝ))) := fun v hv ↦ by
      obtain ⟨hv1, hvm⟩ := Finset.mem_Icc.mp hv
      have hmass := higherVertexMass_le_exp_neg_supportScale hM hJ.law_symm_unit hr hN
        (by omega) (hvm.trans hm_le_N)
      have hinc := supportScale_increment_ge hκ_pos hCstar_pos hN_pos hγ0 hκ_deriv
        (a := ((k + 1 : ℕ) : ℝ)) (b := (v : ℝ)) (by positivity) (by exact_mod_cast hv1)
        ((by exact_mod_cast hvm : (v : ℝ) ≤ m).trans (Nat.floor_le (by positivity)))
      have hsub : (v : ℝ) - ((k + 1 : ℕ) : ℝ) = ((v - (k + 1) : ℕ) : ℝ) := (Nat.cast_sub hv1).symm
      rw [hsub] at hinc
      calc higherVertexMass M μ N β h v
          ≤ Real.exp (-supportScale (higherKappa M ρ₀ N h) (higherScaleConst M β₀ ρ₀) N v) := hmass
        _ ≤ Real.exp (-(supportScale (higherKappa M ρ₀ N h) (higherScaleConst M β₀ ρ₀) N
              ((k + 1 : ℕ) : ℝ) + 2 * ((v - (k + 1) : ℕ) : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-Φk) * Real.exp (-(2 * ((v - (k + 1) : ℕ) : ℝ))) := by
            rw [← Real.exp_add]; dsimp [Φk]; congr 1; push_cast; ring
    have hreindex : ∑ v ∈ Finset.Icc (k + 1) m, Real.exp (-(2 * ((v - (k + 1) : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range (m - k), Real.exp (-(2 * (j : ℝ))) := by
      refine Finset.sum_nbij (fun v ↦ v - (k + 1)) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro v hv; rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega
      · intro v₁ hv₁ v₂ hv₂ hEq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hv₁ hv₂; dsimp at hEq; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + (k + 1), by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩
    calc ∑ v ∈ Finset.Icc (k + 1) m, higherVertexMass M μ N β h v
        ≤ Real.exp (-Φk) * ∑ j ∈ Finset.range (m - k), Real.exp (-(2 * (j : ℝ))) := by
          rw [← hreindex, Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ 2 * Real.exp (-Φk) :=
          (mul_le_mul_of_nonneg_left (sum_geom_exp_neg_two_le_two _) (Real.exp_pos _).le).trans_eq
            (mul_comm _ _)
  have hpart2 : ∑ v ∈ Finset.Icc (m + 1) N, higherVertexMass M μ N β h v ≤
      massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * γ * (N : ℝ) / (M.maxOrder : ℝ)) := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (m + 1) N : Set ℕ)
        (fun v ↦ (Finset.univ : Finset (Finset (Interaction M N))).filter
          fun Γ ↦ (usedVertices Γ).card = v) :=
      fun _ _ _ _ huv ↦ Finset.disjoint_left.mpr fun _ hu hv ↦
        huv ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
    have hsum_eq : ∑ v ∈ Finset.Icc (m + 1) N, higherVertexMass M μ N β h v =
        ∑ Γ ∈ (Finset.Icc (m + 1) N).biUnion (fun v ↦
            (Finset.univ : Finset (Finset (Interaction M N))).filter
              fun Γ ↦ (usedVertices Γ).card = v),
          Real.tanh h ^ (2 * (oddVertices Γ).card) *
            ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card := by
      rw [Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl fun v _ ↦ higherVertexMass_def M μ N β h v
    rw [hsum_eq]
    have hP_pos : (0 : ℝ) < M.maxOrder := by
      exact_mod_cast (by have := M.two_le_maxOrder; omega : 0 < M.maxOrder)
    have hsub : (Finset.Icc (m + 1) N).biUnion (fun v ↦
          (Finset.univ : Finset (Finset (Interaction M N))).filter
            fun Γ ↦ (usedVertices Γ).card = v) ⊆
        (Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ γ * (N : ℝ) / (M.maxOrder : ℝ) < (Γ.card : ℝ)) := by
      intro Γ hΓ
      obtain ⟨v, hv, hcard⟩ := Finset.mem_biUnion.mp hΓ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [div_lt_iff₀ hP_pos]
      have h1 : γ * (N : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (γ * (N : ℝ))
      have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((usedVertices Γ).card : ℝ) := by
        rw [(Finset.mem_filter.mp hcard).2]; exact_mod_cast (Finset.mem_Icc.mp hv).1
      have h3 : ((usedVertices Γ).card : ℝ) ≤ (M.maxOrder : ℝ) * (Γ.card : ℝ) := by
        exact_mod_cast card_usedVertices_le_maxOrder_mul_card Γ
      linarith
    have htail := sum_edgeSecondMoment_card_gt_le_rpow M hJ.law_symm_unit hN hr
      (t := γ * (N : ℝ) / (M.maxOrder : ℝ)) (by positivity)
    rw [show 2 * (γ * (N : ℝ) / (M.maxOrder : ℝ)) = 2 * γ * (N : ℝ) / (M.maxOrder : ℝ) by ring]
      at htail
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        (Finset.prod_nonneg fun e _ ↦ edgeSecondMoment_nonneg M μ N β e.1.card)).trans htail
  exact add_le_add hpart1 hpart2

end HigherTruncation

end Papers.arxiv_2610_37630
