module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Edigarian, "A two-dimensional
   counterexample for Kobayashi completeness of balanced domains", arXiv:2609.07697,
   https://arxiv.org/abs/2609.07697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# One-Variable Potential for a Two-Dimensional Balanced Counterexample

Formalizes Section 2 ("The one-variable potential") of Armen Edigarian's paper
*A two-dimensional counterexample for Kobayashi completeness of balanced domains*
(`arXiv:2609.07697`), together with reusable plurisubharmonicity helpers for locally uniform
limits and logarithms of sums of squared moduli of complex linear forms.

## Main declarations

* `Papers.arxiv_2609_07697.seqA`, `Papers.arxiv_2609_07697.seqR`,
  `Papers.arxiv_2609_07697.seqM`, `Papers.arxiv_2609_07697.seqD`,
  `Papers.arxiv_2609_07697.seqTau`: parameter sequences indexed by `j : ℕ` (corresponding to
  paper index `j + 1 ≥ 1`), with positivity, algebraic relations, and exact geometric sums.
* `Papers.arxiv_2609_07697.psi`, `Papers.arxiv_2609_07697.u`: logarithmic well potentials
  and the total one-variable subharmonic potential `u`.
* `Papers.arxiv_2609_07697.isPlurisubharmonicOn_locallyUniform_limit`,
  `Papers.arxiv_2609_07697.isPlurisubharmonicOn_log_norm_sq_add_norm_sq`,
  `Papers.arxiv_2609_07697.isPlurisubharmonicOn_log_one_add_norm_sq`: reusable
  plurisubharmonicity permanence and model potential results on complex normed spaces.
* `Papers.arxiv_2609_07697.tendstoLocallyUniformlyOn_sum_psi`,
  `Papers.arxiv_2609_07697.summable_psi`, `Papers.arxiv_2609_07697.continuous_u`,
  `Papers.arxiv_2609_07697.isPlurisubharmonicOn_u`, `Papers.arxiv_2609_07697.u_zero`:
  local uniform convergence, continuity, plurisubharmonicity, and normalization at `0`.
* `Papers.arxiv_2609_07697.exists_u_seqA_le`: depth bound `u (seqA j) ≤ -(1 / 2) * seqD j`.
* `Papers.arxiv_2609_07697.psi_le`, `Papers.arxiv_2609_07697.u_le`: linear upper bound
  `u ζ ≤ (4 / 5) * ‖ζ‖`.
* `Papers.arxiv_2609_07697.growthConst`,
  `Papers.arxiv_2609_07697.tendsto_u_sub_log_norm`,
  `Papers.arxiv_2609_07697.exists_u_log_growth`: logarithmic growth `u ζ - log ‖ζ‖ → C` as
  `‖ζ‖ → ∞`.

## Source correspondence

In `main-50_keywords_address.tex`, Section 2:

* `\label{eq:psi}`, `\label{eq:psi-center}`: `psi`, `psi_zero`, `psi_seqA_le`,
  `neg_seqD_sub_le_psi`, `psi_upper_bound`.
* `\label{eq:u}`, `\label{lem:convergence}`: `u`, `tendstoLocallyUniformlyOn_sum_psi`,
  `summable_psi`, `continuous_u`, `isPlurisubharmonicOn_u`, `u_zero`.
* `\label{lem:deep}`, `\label{eq:deep}`: `exists_u_seqA_le`.
* `\label{lem:sublevel}`: `psi_le`, `u_le`.
* `\label{lem:growth}`, `\label{eq:growth}`: `growthConst`, `tendsto_u_sub_log_norm`,
  `exists_u_log_growth`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2609_07697

/-! ### Parameter sequences and geometric sums -/

section Sequences

/-- Center sequence `a_{j+1} = 4^{-(j+1)}`. -/
noncomputable def seqA (j : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ (j + 1)

/-- Radius sequence `R_{j+1} = 2^{-(j+1)}`. -/
noncomputable def seqR (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (j + 1)

/-- Mass sequence `m_{j+1} = 16^{-(j+1)}`. -/
noncomputable def seqM (j : ℕ) : ℝ := (16 : ℝ)⁻¹ ^ (j + 1)

/-- Well-depth sequence `d_{j+1} = 2^{-(j+1)/2}`. -/
noncomputable def seqD (j : ℕ) : ℝ := (Real.sqrt 2)⁻¹ ^ (j + 1)

/-- Core regularization parameter `τ_{j+1} = exp(-d_{j+1} / m_{j+1})`. -/
noncomputable def seqTau (j : ℕ) : ℝ := Real.exp (-seqD j / seqM j)

@[simp]
theorem seqA_pos (j : ℕ) : 0 < seqA j := by
  unfold seqA; positivity

@[simp]
theorem seqR_pos (j : ℕ) : 0 < seqR j := by
  unfold seqR; positivity

@[simp]
theorem seqM_pos (j : ℕ) : 0 < seqM j := by
  unfold seqM; positivity

@[simp]
theorem seqD_pos (j : ℕ) : 0 < seqD j := by
  unfold seqD; positivity

@[simp]
theorem seqTau_pos (j : ℕ) : 0 < seqTau j := by
  unfold seqTau; positivity

theorem seqTau_lt_one (j : ℕ) : seqTau j < 1 := by
  unfold seqTau
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (seqD_pos j)) (seqM_pos j)

theorem seqM_mul_log_seqTau (j : ℕ) : seqM j * Real.log (seqTau j) = -seqD j := by
  unfold seqTau
  rw [Real.log_exp, mul_div_cancel₀ _ (seqM_pos j).ne']

theorem seqR_sq (j : ℕ) : seqR j ^ 2 = seqA j := by
  unfold seqR seqA
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem seqA_sq (j : ℕ) : seqA j ^ 2 = seqM j := by
  unfold seqA seqM
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem seqD_sq (j : ℕ) : seqD j ^ 2 = seqR j := by
  unfold seqD seqR
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]

theorem seqM_div_seqA (j : ℕ) : seqM j / seqA j = seqA j := by
  rw [← seqA_sq, sq, mul_div_cancel_right₀ _ (seqA_pos j).ne']

theorem seqA_le_one (j : ℕ) : seqA j ≤ 1 := by
  unfold seqA
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem seqD_le_one (j : ℕ) : seqD j ≤ 1 := by
  unfold seqD
  refine pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_)
  exact Real.one_le_sqrt.mpr (by norm_num)

theorem summable_seqM : Summable seqM := by
  have h : Summable fun j : ℕ ↦ (16 : ℝ)⁻¹ * (16 : ℝ)⁻¹ ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact h.congr fun j ↦ (pow_succ' _ j).symm

theorem summable_seqA : Summable seqA := by
  have h : Summable fun j : ℕ ↦ (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact h.congr fun j ↦ (pow_succ' _ j).symm

private theorem summable_seqM_div_seqA : Summable fun j : ℕ ↦ seqM j / seqA j :=
  summable_seqA.congr fun j ↦ (seqM_div_seqA j).symm

theorem summable_seqD : Summable seqD := by
  have hlt : (Real.sqrt 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))
  have h : Summable fun j : ℕ ↦ (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ ^ j :=
    (summable_geometric_of_lt_one (by positivity) hlt).mul_left _
  exact h.congr fun j ↦ (pow_succ' _ j).symm

theorem tsum_seqM : (∑' j : ℕ, seqM j) = 1 / 15 := by
  calc
    (∑' j : ℕ, seqM j) = ∑' j : ℕ, (16 : ℝ)⁻¹ * (16 : ℝ)⁻¹ ^ j :=
      tsum_congr fun j ↦ pow_succ' _ j
    _ = (16 : ℝ)⁻¹ * ∑' j : ℕ, (16 : ℝ)⁻¹ ^ j := tsum_mul_left
    _ = (16 : ℝ)⁻¹ * (1 - (16 : ℝ)⁻¹)⁻¹ := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 / 15 := by norm_num

private theorem tsum_seqA : (∑' j : ℕ, seqA j) = 1 / 3 := by
  calc
    (∑' j : ℕ, seqA j) = ∑' j : ℕ, (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ j :=
      tsum_congr fun j ↦ pow_succ' _ j
    _ = (4 : ℝ)⁻¹ * ∑' j : ℕ, (4 : ℝ)⁻¹ ^ j := tsum_mul_left
    _ = (4 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹ := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 / 3 := by norm_num

theorem tsum_seqM_div_seqA : (∑' j : ℕ, seqM j / seqA j) = 1 / 3 := by
  simp_rw [seqM_div_seqA]
  exact tsum_seqA

end Sequences

/-! ### One-variable potential `psi` and `u` -/

section PotentialDef

/-- The `(j + 1)`-th logarithmic well potential `ψ_{j+1}(ζ)`. -/
noncomputable def psi (j : ℕ) (ζ : ℂ) : ℝ :=
  (seqM j / 2) * Real.log ((‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2))

/-- The total one-variable potential `u(ζ)`. -/
noncomputable def u (ζ : ℂ) : ℝ :=
  (7 / 15 : ℝ) * Real.log (1 + ‖ζ‖ ^ 2) + ∑' j : ℕ, psi j ζ

theorem psi_zero (j : ℕ) : psi j 0 = 0 := by
  have hden : (1 : ℝ) + seqTau j ^ 2 ≠ 0 := by positivity
  simp [psi, div_self hden]

private theorem psi_seqA_eq (j : ℕ) :
    psi j (seqA j : ℂ) = -seqD j - (seqM j / 2) * Real.log (1 + seqTau j ^ 2) := by
  have hA : (seqA j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (seqA_pos j).ne'
  have htau : 0 < seqTau j := seqTau_pos j
  rw [psi, div_self hA, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  rw [Real.log_div (sq_pos_of_pos htau).ne' (by positivity), Real.log_pow]
  push_cast
  rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero, seqM_mul_log_seqTau]

theorem psi_seqA_le (j : ℕ) : psi j (seqA j : ℂ) ≤ -seqD j := by
  rw [psi_seqA_eq]
  have hlog : 0 ≤ Real.log (1 + seqTau j ^ 2) :=
    Real.log_nonneg (by linarith [sq_nonneg (seqTau j)])
  nlinarith [seqM_pos j]

theorem neg_seqD_sub_le_psi (j : ℕ) (ζ : ℂ) :
    -seqD j - (seqM j / 2) * Real.log 2 ≤ psi j ζ := by
  have htau : 0 < seqTau j := seqTau_pos j
  have hM : 0 < seqM j := seqM_pos j
  have htau2 : 1 + seqTau j ^ 2 ≤ 2 := by nlinarith [seqTau_lt_one j]
  have hlog2 : Real.log (1 + seqTau j ^ 2) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) htau2
  have h1 : -seqD j - (seqM j / 2) * Real.log 2 ≤ psi j (seqA j : ℂ) := by
    rw [psi_seqA_eq]
    nlinarith
  have hnum : seqTau j ^ 2 ≤ ‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  have hdiv : seqTau j ^ 2 / (1 + seqTau j ^ 2) ≤
      (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have hlog : Real.log (seqTau j ^ 2 / (1 + seqTau j ^ 2)) ≤
      Real.log ((‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2)) :=
    Real.log_le_log (by positivity) hdiv
  have h2 : psi j (seqA j : ℂ) ≤ psi j ζ := by
    have hA : (seqA j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (seqA_pos j).ne'
    rw [psi, psi, div_self hA, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  exact h1.trans h2

theorem psi_upper_bound (j : ℕ) (ζ : ℂ) :
    psi j ζ ≤ (seqM j / 2) * Real.log ((‖ζ‖ / seqA j + 1) ^ 2 + 1) := by
  have hA : 0 < seqA j := seqA_pos j
  have htau_pos : 0 < seqTau j := seqTau_pos j
  have hM : 0 < seqM j := seqM_pos j
  have hnorm : ‖ζ / (seqA j : ℂ) - 1‖ ≤ ‖ζ‖ / seqA j + 1 := by
    calc
      ‖ζ / (seqA j : ℂ) - 1‖ ≤ ‖ζ / (seqA j : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ‖ / seqA j + 1 := by
        rw [norm_div, Complex.norm_of_nonneg hA.le, norm_one]
  have hsq : ‖ζ / (seqA j : ℂ) - 1‖ ^ 2 ≤ (‖ζ‖ / seqA j + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have htau : seqTau j ^ 2 ≤ 1 := by nlinarith [seqTau_lt_one j]
  have hdiv : (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2) ≤
      (‖ζ‖ / seqA j + 1) ^ 2 + 1 := by
    calc
      (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2)
        ≤ (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one
            (by linarith [sq_nonneg (seqTau j)])
      _ = ‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2 := div_one _
      _ ≤ (‖ζ‖ / seqA j + 1) ^ 2 + 1 := add_le_add hsq htau
  have hlog := Real.log_le_log (by positivity) hdiv
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

end PotentialDef

/-! ### Reusable plurisubharmonicity helpers -/

section PshHelpers

/-- Locally uniform limits of continuous plurisubharmonic functions on an open set `U` are
continuous and plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_locallyUniform_limit {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {f : ℕ → V → ℝ} {g : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hlim : TendstoLocallyUniformlyOn f g Filter.atTop U)
    (hcont : ∀ n, ContinuousOn (f n) U)
    (hpsh : ∀ n, Complex.IsPlurisubharmonicOn (fun z ↦ (f n z : EReal)) U) :
    ContinuousOn g U ∧ Complex.IsPlurisubharmonicOn (fun z ↦ (g z : EReal)) U := by
  have hg_cont : ContinuousOn g U := hlim.continuousOn (Eventually.of_forall hcont).frequently
  refine ⟨hg_cont, (Complex.isPlurisubharmonicOn_coe_iff hg_cont).2 fun z hz v hD ↦ ?_⟩
  let D : Set V := (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1
  have hD_comp : IsCompact D := (isCompact_closedBall (0 : ℂ) 1).image (by fun_prop)
  have hunif_D : TendstoUniformlyOn f g atTop D := by
    intro u hu
    have hex : ∀ x : D, ∃ W : Set V, IsOpen W ∧ (x : V) ∈ W ∧
        ∀ᶠ n in atTop, ∀ y ∈ W, (g y, f n y) ∈ u := by
      rintro ⟨x, hx⟩
      obtain ⟨t, ht, htn⟩ := hlim u hu x (hD hx)
      rw [hU.nhdsWithin_eq (hD hx)] at ht
      obtain ⟨W, hWt, hW_open, hxW⟩ := _root_.mem_nhds_iff.1 ht
      exact ⟨W, hW_open, hxW, htn.mono fun n hn y hy ↦ hn y (hWt hy)⟩
    choose W hW_open hxW hWn using hex
    obtain ⟨s, hs⟩ := hD_comp.elim_finite_subcover W hW_open fun y hy ↦
      mem_iUnion.2 ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
    filter_upwards [(eventually_all_finset s).2 fun x _ ↦ hWn x] with n hn y hy
    obtain ⟨x, hxs, hyW⟩ := mem_iUnion₂.1 (hs hy)
    exact hn x hxs y hyW
  let φ : ℕ → ℂ → ℝ := fun n ζ ↦ f n (z + ζ • v)
  let ψ : ℂ → ℝ := fun ζ ↦ g (z + ζ • v)
  have hunif_cb : TendstoUniformlyOn φ ψ atTop (closedBall (0 : ℂ) 1) :=
    fun u hu ↦ (hunif_D u hu).mono fun n hn ζ hζ ↦ hn _ (mem_image_of_mem _ hζ)
  have havg_tend : Tendsto (fun n ↦ Real.circleAverage (φ n) 0 1) atTop
      (𝓝 (Real.circleAverage ψ 0 1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif_cb (ε / 2)
      (half_pos hε))
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hφ_ci : CircleIntegrable (φ n) 0 1 :=
      ((hcont n).comp (by fun_prop) fun ζ hζ ↦
        hD (mem_image_of_mem _ (sphere_subset_closedBall (by simpa using hζ)))).circleIntegrable'
    have hψ_ci : CircleIntegrable ψ 0 1 :=
      (hg_cont.comp (by fun_prop) fun ζ hζ ↦
        hD (mem_image_of_mem _ (sphere_subset_closedBall (by simpa using hζ)))).circleIntegrable'
    have hsub_ci : CircleIntegrable (fun ζ ↦ φ n ζ - ψ ζ) 0 1 := hφ_ci.sub hψ_ci
    have hle : |Real.circleAverage (φ n) 0 1 - Real.circleAverage ψ 0 1| ≤ ε / 2 := by
      rw [← Real.circleAverage_fun_sub hφ_ci hψ_ci]
      refine Real.abs_circleAverage_le_circleAverage_abs.trans
        (Real.circleAverage_mono_on_of_le_circle hsub_ci.fun_abs fun ζ hζ ↦ ?_)
      have hζ_cb : ζ ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (by simpa using hζ)
      simpa [Real.dist_eq, abs_sub_comm] using (hN n hn ζ hζ_cb).le
    rw [Real.dist_eq]
    linarith
  have hz_tend : Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := hlim.tendsto_at hz
  exact le_of_tendsto_of_tendsto' hz_tend havg_tend fun n ↦
    (hpsh n).le_circleAverage (hcont n) hz hD

private lemma contDiffAt_log_norm_complex {u : ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w‖) u := by
  have heq : (fun w : ℂ ↦ Real.log ‖w‖) = (fun t : ℝ ↦ Real.log t / 2) ∘ fun w : ℂ ↦ ‖w‖ ^ 2 := by
    funext w
    simp only [Function.comp_apply, Real.log_pow]
    ring
  rw [heq]
  have ht : ‖u‖ ^ 2 ≠ 0 := by positivity
  have hnorm_sq : ContDiff ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    simpa using (contDiff_id (𝕜 := ℝ) (E := ℂ)).norm_sq ℝ
  exact ((Real.contDiffAt_log.2 ht).div_const 2).comp u (hnorm_sq.contDiffAt (x := u))

private lemma re_leviForm_log_norm_eq_zero {u : ℂ} (hu : u ≠ 0) (c : ℂ) :
    (TauCeti.leviForm (fun w : ℂ ↦ Real.log ‖w‖) u c c).re = 0 := by
  let ψ : ℂ → ℝ := fun w ↦ Real.log ‖w‖
  have hψ : ContDiffAt ℝ 2 ψ u := contDiffAt_log_norm_complex hu
  have hunit : (TauCeti.leviForm ψ u 1 1).re = 0 := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ ψ) u :=
      (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hlap_eq : Laplacian.laplacian ψ u =
        fderiv ℝ (fun w ↦ fderiv ℝ ψ w 1) u 1 +
          fderiv ℝ (fun w ↦ fderiv ℝ ψ w Complex.I) u Complex.I :=
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hfd
    have hlap : Laplacian.laplacian ψ u = 0 := by
      have h := TauCeti.laplacian_log_norm_of_ne hu
      simpa [ψ, Complex.finrank_real_complex] using h
    have hderiv_apply (v : ℂ) :
        fderiv ℝ (fderiv ℝ ψ) u v v = fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) u v := by
      rw [fderiv_clm_apply hfd (differentiableAt_const v)]
      simp
    rw [TauCeti.re_leviForm_apply, smul_eq_mul, mul_one, hderiv_apply 1, hderiv_apply Complex.I,
      ← hlap_eq, hlap, zero_div]
  let L := TauCeti.leviForm ψ u
  have hc : c = c • (1 : ℂ) := (smul_eq_mul c 1 |>.trans (mul_one c)).symm
  have hL : L c c = (starRingEnd ℂ c * c) * L 1 1 := by
    conv_lhs => rw [hc]
    have h1 : L (c • 1) (c • 1) = c • L (c • 1) 1 := map_smul (L (c • 1)) c 1
    have h2 : L (c • 1) = starRingEnd ℂ c • L 1 := map_smulₛₗ L c 1
    rw [h1, h2, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hmul : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    norm_cast
  change (L c c).re = 0
  rw [hL, hmul, Complex.re_ofReal_mul, hunit, mul_zero]

private lemma re_leviForm_log_norm_sq_add_norm_sq_nonneg_of_ne {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (M₁ M₂ : V →L[ℂ] ℂ) {z : V} (hz : M₂ z ≠ 0)
    (v : V) :
    0 ≤ (TauCeti.leviForm (fun w : V ↦ Real.log (‖M₁ w‖ ^ 2 + ‖M₂ w‖ ^ 2)) z v v).re := by
  let W : Set V := {w : V | M₂ w ≠ 0}
  have hW : IsOpen W := (isClosed_singleton.preimage M₂.continuous).isOpen_compl
  let g : V → ℂ := fun w ↦ M₁ w / M₂ w
  have hg_c2 : ContDiffAt ℂ 2 g z := M₁.contDiff.contDiffAt.div M₂.contDiff.contDiffAt hz
  let φ₁ : V → ℝ := fun w ↦ 2 * Real.log ‖M₂ w‖
  let φ₂ : V → ℝ := fun w ↦ Real.log (1 + ‖g w‖ ^ 2)
  have hev : (fun w : V ↦ Real.log (‖M₁ w‖ ^ 2 + ‖M₂ w‖ ^ 2)) =ᶠ[𝓝 z] φ₁ + φ₂ := by
    filter_upwards [hW.mem_nhds hz] with w (hw : M₂ w ≠ 0)
    have hM₂_pos : 0 < ‖M₂ w‖ := norm_pos_iff.mpr hw
    have hprod : ‖M₁ w‖ ^ 2 + ‖M₂ w‖ ^ 2 = ‖M₂ w‖ ^ 2 * (1 + ‖g w‖ ^ 2) := by
      dsimp [g]
      rw [norm_div, div_pow]
      field_simp [hM₂_pos.ne']
      ring
    dsimp [φ₁, φ₂]
    rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [TauCeti.leviForm_congr_of_eventuallyEq hev]
  have hlogNorm_c2 : ContDiffAt ℝ 2 (fun u : ℂ ↦ Real.log ‖u‖) (M₂ z) :=
    contDiffAt_log_norm_complex hz
  have hφ₁_c2 : ContDiffAt ℝ 2 φ₁ z :=
    contDiffAt_const.mul (hlogNorm_c2.comp z (M₂.contDiff.contDiffAt.restrict_scalars ℝ))
  have hnorm_sq : ContDiff ℝ 2 (fun u : ℂ ↦ ‖u‖ ^ 2) := by
    simpa using (contDiff_id (𝕜 := ℝ) (E := ℂ)).norm_sq ℝ
  have hlogOneAdd_c2 : ContDiffAt ℝ 2 (fun u : ℂ ↦ Real.log (1 + ‖u‖ ^ 2)) (g z) :=
    ((contDiffAt_const (c := (1 : ℝ))).add (hnorm_sq.contDiffAt (x := g z))).log (by positivity)
  have hφ₂_c2 : ContDiffAt ℝ 2 φ₂ z := hlogOneAdd_c2.comp z (hg_c2.restrict_scalars ℝ)
  rw [TauCeti.leviForm_add hφ₁_c2 hφ₂_c2, LinearMap.add_apply, LinearMap.add_apply,
    Complex.add_re]
  have h1 : (TauCeti.leviForm φ₁ z v v).re = 0 := by
    have hsmul := TauCeti.leviForm_smul (2 : ℝ) (fun w ↦ Real.log ‖M₂ w‖) z
    have hcomp := TauCeti.leviForm_comp_apply hlogNorm_c2 M₂.contDiff.contDiffAt v v
    have hφ₁_eq : φ₁ = (2 : ℝ) • fun w ↦ Real.log ‖M₂ w‖ := funext fun w ↦ by simp [φ₁]
    rw [hφ₁_eq, hsmul]
    simp only [LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    change (2 : ℝ) * (TauCeti.leviForm ((fun u : ℂ ↦ Real.log ‖u‖) ∘ M₂) z v v).re = 0
    rw [hcomp, re_leviForm_log_norm_eq_zero hz (fderiv ℂ M₂ z v), mul_zero]
  have h2 : 0 ≤ (TauCeti.leviForm φ₂ z v v).re := by
    rw [Complex.re_leviForm_log_one_add_norm_sq_self hg_c2 v]
    positivity
  linarith

/-- For any two continuous `ℂ`-linear functionals `L₁, L₂ : V →L[ℂ] ℂ`, the function
`z ↦ Real.log (‖L₁ z‖ ^ 2 + ‖L₂ z‖ ^ 2)` is continuous and plurisubharmonic on
`{z : V | L₁ z ≠ 0 ∨ L₂ z ≠ 0}`. -/
theorem isPlurisubharmonicOn_log_norm_sq_add_norm_sq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (L₁ L₂ : V →L[ℂ] ℂ) :
    ContinuousOn (fun z : V ↦ Real.log (‖L₁ z‖ ^ 2 + ‖L₂ z‖ ^ 2))
        {z : V | L₁ z ≠ 0 ∨ L₂ z ≠ 0} ∧
      Complex.IsPlurisubharmonicOn
        (fun z : V ↦ (Real.log (‖L₁ z‖ ^ 2 + ‖L₂ z‖ ^ 2) : EReal))
        {z : V | L₁ z ≠ 0 ∨ L₂ z ≠ 0} := by
  let U : Set V := {z : V | L₁ z ≠ 0 ∨ L₂ z ≠ 0}
  have hU : IsOpen U :=
    (isClosed_singleton.preimage L₁.continuous).isOpen_compl.union
      (isClosed_singleton.preimage L₂.continuous).isOpen_compl
  have hnorm_sq : ContDiff ℝ 2 (fun u : ℂ ↦ ‖u‖ ^ 2) := by
    simpa using (contDiff_id (𝕜 := ℝ) (E := ℂ)).norm_sq ℝ
  have hq_c2 : ContDiff ℝ 2 (fun z : V ↦ ‖L₁ z‖ ^ 2 + ‖L₂ z‖ ^ 2) :=
    (hnorm_sq.comp (L₁.contDiff.restrict_scalars ℝ)).add
      (hnorm_sq.comp (L₂.contDiff.restrict_scalars ℝ))
  have hq_ne : ∀ z ∈ U, ‖L₁ z‖ ^ 2 + ‖L₂ z‖ ^ 2 ≠ 0 := by
    rintro z (hz | hz)
    · have : 0 < ‖L₁ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      linarith [sq_nonneg ‖L₂ z‖]
    · have : 0 < ‖L₂ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      linarith [sq_nonneg ‖L₁ z‖]
  have hf_c2 : ContDiffOn ℝ 2 (fun z : V ↦ Real.log (‖L₁ z‖ ^ 2 + ‖L₂ z‖ ^ 2)) U :=
    hq_c2.contDiffOn.log hq_ne
  refine ⟨hf_c2.continuousOn, (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hU hf_c2).2
    fun z hz v ↦ ?_⟩
  rcases hz with hz₁ | hz₂
  · have heq : (fun w : V ↦ Real.log (‖L₁ w‖ ^ 2 + ‖L₂ w‖ ^ 2)) =
        fun w : V ↦ Real.log (‖L₂ w‖ ^ 2 + ‖L₁ w‖ ^ 2) := funext fun w ↦ by rw [add_comm]
    rw [heq]
    exact re_leviForm_log_norm_sq_add_norm_sq_nonneg_of_ne L₂ L₁ hz₁ v
  · exact re_leviForm_log_norm_sq_add_norm_sq_nonneg_of_ne L₁ L₂ hz₂ v

/-- For any continuous `ℂ`-linear functional `L : V →L[ℂ] ℂ` and `c : ℂ`, the function
`z ↦ Real.log (1 + ‖L z + c‖ ^ 2)` is continuous and plurisubharmonic on `Set.univ`. -/
theorem isPlurisubharmonicOn_log_one_add_norm_sq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (L : V →L[ℂ] ℂ) (c : ℂ) :
    Continuous (fun z : V ↦ Real.log (1 + ‖L z + c‖ ^ 2)) ∧
      Complex.IsPlurisubharmonicOn
        (fun z : V ↦ (Real.log (1 + ‖L z + c‖ ^ 2) : EReal)) Set.univ := by
  let L₁ : V × ℂ →L[ℂ] ℂ :=
    L.comp (ContinuousLinearMap.fst ℂ V ℂ) + c • ContinuousLinearMap.snd ℂ V ℂ
  let L₂ : V × ℂ →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ V ℂ
  obtain ⟨hcont, hpsh⟩ := isPlurisubharmonicOn_log_norm_sq_add_norm_sq L₁ L₂
  let ι : V →L[ℂ] V × ℂ := ContinuousLinearMap.inl ℂ V ℂ
  have hmem : ∀ z : V, ι z + (0, (1 : ℂ)) ∈ {p : V × ℂ | L₁ p ≠ 0 ∨ L₂ p ≠ 0} :=
    fun z ↦ Or.inr (by simp [L₂, ι])
  have heq : ∀ z : V,
      Real.log (‖L₁ (ι z + (0, (1 : ℂ)))‖ ^ 2 + ‖L₂ (ι z + (0, (1 : ℂ)))‖ ^ 2) =
        Real.log (1 + ‖L z + c‖ ^ 2) := fun z ↦ by
    simp [L₁, L₂, ι, add_comm]
  refine ⟨?_, ?_⟩
  · have haff : Continuous fun z : V ↦ ι z + (0, (1 : ℂ)) := ι.continuous.add continuous_const
    exact (hcont.comp_continuous haff hmem).congr heq
  · have hpull := hpsh.comp_continuousLinearMap_add_const ι (0, (1 : ℂ))
    have hset : {z : V | ι z + (0, (1 : ℂ)) ∈ {p : V × ℂ | L₁ p ≠ 0 ∨ L₂ p ≠ 0}} = Set.univ :=
      eq_univ_iff_forall.mpr hmem
    rw [hset] at hpull
    exact hpull.congr fun z _ ↦ congrArg ((↑) : ℝ → EReal) (heq z)

/-- Each logarithmic well `psi j` is continuous and plurisubharmonic on `ℂ`. -/
theorem continuous_and_isPlurisubharmonicOn_psi (j : ℕ) :
    Continuous (psi j) ∧
      Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ (psi j ζ : EReal)) Set.univ := by
  have hA_pos : 0 < seqA j := seqA_pos j
  have htau_pos : 0 < seqTau j := seqTau_pos j
  have hM_pos : 0 < seqM j := seqM_pos j
  have hA : (seqA j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have htau : (seqTau j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htau_pos.ne'
  let L : ℂ →L[ℂ] ℂ := (((seqA j * seqTau j : ℝ) : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ
  let c : ℂ := -((seqTau j : ℝ)⁻¹ : ℂ)
  let κ : ℝ := (seqM j / 2) * Real.log (seqTau j ^ 2 / (1 + seqTau j ^ 2))
  have hdecomp : ∀ ζ : ℂ, psi j ζ = κ + (seqM j / 2) * Real.log (1 + ‖L ζ + c‖ ^ 2) := by
    intro ζ
    have haff : L ζ + c = (ζ / (seqA j : ℂ) - 1) / (seqTau j : ℂ) := by
      simp only [L, c, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      push_cast
      field_simp [hA, htau]
      ring
    have hnorm : 1 + ‖L ζ + c‖ ^ 2 =
        (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / seqTau j ^ 2 := by
      rw [haff, norm_div, Complex.norm_of_nonneg htau_pos.le, div_pow]
      field_simp [htau_pos.ne']
      ring
    have hprod : (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2) =
        (seqTau j ^ 2 / (1 + seqTau j ^ 2)) * (1 + ‖L ζ + c‖ ^ 2) := by
      rw [hnorm]
      field_simp [htau_pos.ne']
    rw [psi, hprod, Real.log_mul (by positivity) (by positivity), mul_add]
  obtain ⟨hcont_log, hpsh_log⟩ := isPlurisubharmonicOn_log_one_add_norm_sq L c
  refine ⟨?_, ?_⟩
  · exact (continuous_const.add (continuous_const.mul hcont_log)).congr fun ζ ↦ (hdecomp ζ).symm
  · have hpsh_term := hpsh_log.const_mul (by positivity : 0 ≤ seqM j / 2)
    have hpsh_sum := (Complex.isPlurisubharmonicOn_coe_const κ Set.univ).add hpsh_term
    refine hpsh_sum.congr fun ζ _ ↦ ?_
    simp only [Pi.add_apply, ← EReal.coe_mul, ← EReal.coe_add, hdecomp ζ]

end PshHelpers

/-! ### Main lemmas of Section 2 -/

section MainLemmas

private theorem abs_psi_le_of_norm_le {R : ℝ} (hR : 0 ≤ R) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) (j : ℕ) :
    |psi j ζ| ≤ seqD j + (seqM j / 2) * Real.log 2 + (seqM j / seqA j) * R + seqM j := by
  have hA : 0 < seqA j := seqA_pos j
  have hM : 0 < seqM j := seqM_pos j
  have hD : 0 < seqD j := seqD_pos j
  have hlow : -(seqD j + (seqM j / 2) * Real.log 2 + (seqM j / seqA j) * R + seqM j) ≤
      psi j ζ := by
    have h1 := neg_seqD_sub_le_psi j ζ
    have h2 : 0 ≤ (seqM j / seqA j) * R + seqM j := by positivity
    linarith
  have hhigh : psi j ζ ≤
      seqD j + (seqM j / 2) * Real.log 2 + (seqM j / seqA j) * R + seqM j := by
    let y : ℝ := ‖ζ‖ / seqA j + 1
    have hy0 : 0 ≤ y := by positivity
    have hy_sq : y ^ 2 + 1 ≤ (y + 1) ^ 2 := by nlinarith
    have hlog1 : Real.log (y ^ 2 + 1) ≤ 2 * Real.log (y + 1) := by
      calc
        Real.log (y ^ 2 + 1) ≤ Real.log ((y + 1) ^ 2) :=
          Real.log_le_log (by positivity) hy_sq
        _ = 2 * Real.log (y + 1) := by rw [Real.log_pow]; push_cast; ring
    have hlog2 : Real.log (y + 1) ≤ y := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < y + 1)]
    have hupper : psi j ζ ≤ (seqM j / seqA j) * ‖ζ‖ + seqM j := by
      calc
        psi j ζ ≤ (seqM j / 2) * Real.log (y ^ 2 + 1) := psi_upper_bound j ζ
        _ ≤ (seqM j / 2) * (2 * y) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (seqM j / seqA j) * ‖ζ‖ + seqM j := by
          dsimp [y]
          field_simp [hA.ne']
    have hR_le : (seqM j / seqA j) * ‖ζ‖ ≤ (seqM j / seqA j) * R :=
      mul_le_mul_of_nonneg_left hζ (by positivity)
    have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnonneg : 0 ≤ seqD j + (seqM j / 2) * Real.log 2 := by positivity
    linarith
  exact abs_le.mpr ⟨hlow, hhigh⟩

private theorem summable_psi_bound (R : ℝ) :
    Summable fun j : ℕ ↦
      seqD j + (seqM j / 2) * Real.log 2 + (seqM j / seqA j) * R + seqM j := by
  have h2 : Summable fun j : ℕ ↦ (seqM j / 2) * Real.log 2 :=
    (summable_seqM.mul_right (Real.log 2 / 2)).congr fun j ↦ by ring
  exact ((summable_seqD.add h2).add (summable_seqM_div_seqA.mul_right R)).add summable_seqM

/-- The partial sums `∑ j ∈ Finset.range n, psi j ζ` converge locally uniformly on `ℂ` to
`∑' j : ℕ, psi j ζ`. -/
theorem tendstoLocallyUniformlyOn_sum_psi :
    TendstoLocallyUniformlyOn (fun n (ζ : ℂ) ↦ ∑ j ∈ Finset.range n, psi j ζ)
      (fun ζ : ℂ ↦ ∑' j : ℕ, psi j ζ) Filter.atTop Set.univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε ζ₀ _
  refine ⟨ball ζ₀ 1, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ₀ zero_lt_one), ?_⟩
  let R : ℝ := ‖ζ₀‖ + 1
  have hR_nn : 0 ≤ R := by positivity
  have hM_sum := summable_psi_bound R
  have hbound : ∀ (j : ℕ) (ζ : ℂ), ζ ∈ ball ζ₀ 1 →
      ‖psi j ζ‖ ≤ seqD j + (seqM j / 2) * Real.log 2 + (seqM j / seqA j) * R + seqM j := by
    intro j ζ hζ
    have hζ_norm : ‖ζ‖ ≤ R := by
      calc
        ‖ζ‖ = ‖(ζ - ζ₀) + ζ₀‖ := by ring_nf
        _ ≤ ‖ζ - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖ζ₀‖ := by linarith [mem_ball_iff_norm.1 hζ]
        _ = R := add_comm 1 ‖ζ₀‖
    rw [Real.norm_eq_abs]
    exact abs_psi_le_of_norm_le hR_nn hζ_norm j
  have hunif := tendstoUniformlyOn_tsum (f := psi) hM_sum hbound
  obtain ⟨S, hS⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif ε hε)
  obtain ⟨N, hSN⟩ := Finset.exists_nat_subset_range S
  refine eventually_atTop.2
    ⟨N, fun n hn ζ hζ ↦ hS (Finset.range n) (hSN.trans (Finset.range_mono hn)) ζ hζ⟩

theorem summable_psi : ∀ ζ : ℂ, Summable (fun j : ℕ ↦ psi j ζ) := by
  intro ζ
  refine (summable_psi_bound ‖ζ‖).of_norm_bounded fun j ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_psi_le_of_norm_le (norm_nonneg ζ) le_rfl j

private theorem continuous_and_isPlurisubharmonicOn_tsum_psi :
    Continuous (fun ζ : ℂ ↦ ∑' j : ℕ, psi j ζ) ∧
      Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((∑' j : ℕ, psi j ζ : ℝ) : EReal)) Set.univ := by
  have hcont_sum : ∀ n, ContinuousOn (fun ζ : ℂ ↦ ∑ j ∈ Finset.range n, psi j ζ) Set.univ := by
    intro n
    induction n with
    | zero => simpa using (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : ℝ)) Set.univ)
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_and_isPlurisubharmonicOn_psi n).1.continuousOn
  have hpsh_sum : ∀ n, Complex.IsPlurisubharmonicOn
      (fun ζ : ℂ ↦ ((∑ j ∈ Finset.range n, psi j ζ : ℝ) : EReal)) Set.univ := by
    intro n
    induction n with
    | zero => simpa using (Complex.isPlurisubharmonicOn_coe_const (V := ℂ) 0 Set.univ)
    | succ n ih =>
      simp_rw [Finset.sum_range_succ, EReal.coe_add]
      exact ih.add (continuous_and_isPlurisubharmonicOn_psi n).2
  obtain ⟨hcont, hpsh⟩ := isPlurisubharmonicOn_locallyUniform_limit isOpen_univ
    tendstoLocallyUniformlyOn_sum_psi hcont_sum hpsh_sum
  exact ⟨continuousOn_univ.mp hcont, hpsh⟩

theorem continuous_u : Continuous u := by
  obtain ⟨hcont1, _⟩ := isPlurisubharmonicOn_log_one_add_norm_sq (ContinuousLinearMap.id ℂ ℂ) 0
  have hcont1' : Continuous fun ζ : ℂ ↦ (7 / 15 : ℝ) * Real.log (1 + ‖ζ‖ ^ 2) :=
    continuous_const.mul (by simpa using hcont1)
  exact hcont1'.add continuous_and_isPlurisubharmonicOn_tsum_psi.1

theorem isPlurisubharmonicOn_u :
    Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ (u ζ : EReal)) Set.univ := by
  obtain ⟨_, hpsh1⟩ := isPlurisubharmonicOn_log_one_add_norm_sq (ContinuousLinearMap.id ℂ ℂ) 0
  have hpsh1' : Complex.IsPlurisubharmonicOn
      (fun ζ : ℂ ↦ (((7 / 15 : ℝ) * Real.log (1 + ‖ζ‖ ^ 2) : ℝ) : EReal)) Set.univ := by
    have h := hpsh1.const_mul (by norm_num : (0 : ℝ) ≤ 7 / 15)
    refine h.congr fun ζ _ ↦ ?_
    simp [← EReal.coe_mul]
  have hadd := hpsh1'.add continuous_and_isPlurisubharmonicOn_tsum_psi.2
  refine hadd.congr fun ζ _ ↦ ?_
  simp only [Pi.add_apply, ← EReal.coe_add, u]

theorem u_zero : u 0 = 0 := by
  simp [u, psi_zero]

/-- Linear sublevel upper bound `psi j ζ ≤ (seqM j / (seqA j * (1 + seqTau j ^ 2))) * ‖ζ‖`. -/
theorem psi_le : ∀ (ζ : ℂ) (j : ℕ), psi j ζ ≤ (seqM j / (seqA j * (1 + seqTau j ^ 2))) * ‖ζ‖ := by
  intro ζ j
  have hA : 0 < seqA j := seqA_pos j
  have htau_pos : 0 < seqTau j := seqTau_pos j
  have hM : 0 < seqM j := seqM_pos j
  let r : ℝ := ‖ζ‖ / seqA j
  let x : ℝ := 2 * r / (1 + seqTau j ^ 2)
  have hr0 : 0 ≤ r := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hlog_x : Real.log (1 + x + x ^ 2 / 2) ≤ x := by
    have hexp : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hx0 3
    calc
      Real.log (1 + x + x ^ 2 / 2) ≤ Real.log (Real.exp x) :=
        Real.log_le_log (by positivity) hexp
      _ = x := Real.log_exp x
  have hnorm : ‖ζ / (seqA j : ℂ) - 1‖ ≤ r + 1 := by
    calc
      ‖ζ / (seqA j : ℂ) - 1‖ ≤ ‖ζ / (seqA j : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = r + 1 := by
        rw [norm_div, Complex.norm_of_nonneg hA.le, norm_one]
  have hsq : ‖ζ / (seqA j : ℂ) - 1‖ ^ 2 ≤ (r + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hden_pos : 0 < 1 + seqTau j ^ 2 := by positivity
  have hden_lt : 1 + seqTau j ^ 2 ≤ 2 := by nlinarith [seqTau_lt_one j]
  have hquad : r ^ 2 / (1 + seqTau j ^ 2) ≤ x ^ 2 / 2 := by
    have h1 : r ^ 2 * (1 + seqTau j ^ 2) ≤ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
    have h2 : (r ^ 2 * (1 + seqTau j ^ 2)) / (1 + seqTau j ^ 2) ^ 2 ≤
        (2 * r ^ 2) / (1 + seqTau j ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (r ^ 2 * (1 + seqTau j ^ 2)) / (1 + seqTau j ^ 2) ^ 2 =
        r ^ 2 / (1 + seqTau j ^ 2) := by
      field_simp [hden_pos.ne']
    have h4 : (2 * r ^ 2) / (1 + seqTau j ^ 2) ^ 2 = x ^ 2 / 2 := by
      dsimp [x]
      field_simp [hden_pos.ne']
    linarith
  have harg : (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2) ≤
      1 + x + x ^ 2 / 2 := by
    calc
      (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2)
        ≤ ((r + 1) ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2) :=
          div_le_div_of_nonneg_right (add_le_add_left hsq _) hden_pos.le
      _ = 1 + x + r ^ 2 / (1 + seqTau j ^ 2) := by
          dsimp [x]
          field_simp [hden_pos.ne']
          ring
      _ ≤ 1 + x + x ^ 2 / 2 := add_le_add_right hquad (1 + x)
  have hlog_arg : Real.log ((‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2)) ≤
      x := (Real.log_le_log (by positivity) harg).trans hlog_x
  calc
    psi j ζ ≤ (seqM j / 2) * x := mul_le_mul_of_nonneg_left hlog_arg (by positivity)
    _ = (seqM j / (seqA j * (1 + seqTau j ^ 2))) * ‖ζ‖ := by
      dsimp [x, r]
      field_simp [hA.ne', hden_pos.ne']

theorem u_le : ∀ ζ : ℂ, u ζ ≤ (4 / 5 : ℝ) * ‖ζ‖ := by
  intro ζ
  let r : ℝ := ‖ζ‖
  have hr0 : 0 ≤ r := norm_nonneg ζ
  have hexp : 1 + r ^ 2 ≤ Real.exp r := by
    have h4 : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 ≤ Real.exp r := by
      simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hr0 4
    have hpoly : 1 + r ^ 2 ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 := by
      have hsq : 0 ≤ r * ((r - 3 / 2) ^ 2 + 15 / 4) / 6 := by positivity
      linarith
    exact hpoly.trans h4
  have hlog1 : Real.log (1 + ‖ζ‖ ^ 2) ≤ ‖ζ‖ := by
    calc
      Real.log (1 + r ^ 2) ≤ Real.log (Real.exp r) := Real.log_le_log (by positivity) hexp
      _ = r := Real.log_exp r
  have hterm : ∀ j : ℕ, psi j ζ ≤ (seqM j / seqA j) * ‖ζ‖ := by
    intro j
    refine (psi_le ζ j).trans (mul_le_mul_of_nonneg_right ?_ hr0)
    have hA : 0 < seqA j := seqA_pos j
    have htau : 0 < seqTau j := seqTau_pos j
    exact div_le_div_of_nonneg_left (seqM_pos j).le hA (by nlinarith)
  have hsum_bound : Summable fun j : ℕ ↦ (seqM j / seqA j) * ‖ζ‖ :=
    summable_seqM_div_seqA.mul_right ‖ζ‖
  have htsum_le : (∑' j : ℕ, psi j ζ) ≤ (1 / 3 : ℝ) * ‖ζ‖ := by
    calc
      (∑' j : ℕ, psi j ζ) ≤ ∑' j : ℕ, (seqM j / seqA j) * ‖ζ‖ :=
        (summable_psi ζ).tsum_le_tsum hterm hsum_bound
      _ = (∑' j : ℕ, seqM j / seqA j) * ‖ζ‖ := tsum_mul_right
      _ = (1 / 3 : ℝ) * ‖ζ‖ := by rw [tsum_seqM_div_seqA]
  calc
    u ζ = (7 / 15 : ℝ) * Real.log (1 + ‖ζ‖ ^ 2) + ∑' j : ℕ, psi j ζ := rfl
    _ ≤ (7 / 15 : ℝ) * ‖ζ‖ + (1 / 3 : ℝ) * ‖ζ‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) htsum_le
    _ = (4 / 5 : ℝ) * ‖ζ‖ := by ring

/-- Depth upper bound `u (seqA j) ≤ -(1 / 2) * seqD j` for all sufficiently large `j`. -/
theorem exists_u_seqA_le : ∃ j₀ : ℕ, ∀ j ≥ j₀, u (seqA j : ℂ) ≤ -(1 / 2 : ℝ) * seqD j := by
  refine ⟨0, fun j _ ↦ ?_⟩
  have hAj : 0 < seqA j := seqA_pos j
  have hMj : 0 < seqM j := seqM_pos j
  have hDj : 0 < seqD j := seqD_pos j
  have hlog1 : Real.log (1 + ‖(seqA j : ℂ)‖ ^ 2) ≤ seqM j := by
    have hnorm : ‖(seqA j : ℂ)‖ ^ 2 = seqM j := by
      rw [Complex.norm_of_nonneg hAj.le, seqA_sq]
    rw [hnorm]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + seqM j)]
  let g : ℕ → ℝ := fun k ↦
    if k < j then 0 else if k = j then -seqD j else seqA k * seqA j
  have hpsi_le_g : ∀ k : ℕ, psi k (seqA j : ℂ) ≤ g k := by
    intro k
    have hAk : 0 < seqA k := seqA_pos k
    have hMk : 0 < seqM k := seqM_pos k
    have htauk : 0 < seqTau k := seqTau_pos k
    dsimp only [g]
    split_ifs with hlt heq
    · have hA_lt : seqA j < seqA k := by
        unfold seqA
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hdiv_lt : seqA j / seqA k < 1 := (div_lt_one hAk).mpr hA_lt
      have hdiv_pos : 0 < seqA j / seqA k := div_pos hAj hAk
      have hnorm_lt : ‖(seqA j : ℂ) / (seqA k : ℂ) - 1‖ < 1 := by
        have heq' : (seqA j : ℂ) / (seqA k : ℂ) - 1 = ((seqA j / seqA k - 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq', Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      have hsq_lt : ‖(seqA j : ℂ) / (seqA k : ℂ) - 1‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg ((seqA j : ℂ) / (seqA k : ℂ) - 1)]
      have harg_le : (‖(seqA j : ℂ) / (seqA k : ℂ) - 1‖ ^ 2 + seqTau k ^ 2) /
          (1 + seqTau k ^ 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have hlog_le : Real.log ((‖(seqA j : ℂ) / (seqA k : ℂ) - 1‖ ^ 2 + seqTau k ^ 2) /
          (1 + seqTau k ^ 2)) ≤ 0 := Real.log_nonpos (by positivity) harg_le
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le
    · subst heq
      exact psi_seqA_le k
    · refine (psi_le (seqA j : ℂ) k).trans ?_
      rw [Complex.norm_of_nonneg hAj.le]
      have hdiv : seqM k / (seqA k * (1 + seqTau k ^ 2)) ≤ seqM k / seqA k :=
        div_le_div_of_nonneg_left hMk.le hAk (by nlinarith)
      rw [seqM_div_seqA k] at hdiv
      exact mul_le_mul_of_nonneg_right hdiv hAj.le
  have hg_tail : ∀ m : ℕ, g (m + (j + 1)) = seqM j * seqA m := by
    intro m
    have hnot_lt : ¬ (m + (j + 1) < j) := by omega
    have hne : m + (j + 1) ≠ j := by omega
    dsimp only [g]
    split_ifs
    have hpow : seqA (m + (j + 1)) = seqA j * seqA m := by
      unfold seqA
      rw [show m + (j + 1) + 1 = (j + 1) + (m + 1) by omega, pow_add]
    rw [hpow, mul_right_comm, ← sq, seqA_sq]
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff (j + 1)]
    simpa [hg_tail] using summable_seqA.mul_left (seqM j)
  have htsum_g : (∑' k : ℕ, g k) = -seqD j + (1 / 3 : ℝ) * seqM j := by
    rw [← hg_sum.sum_add_tsum_nat_add (j + 1)]
    have hhead : (∑ k ∈ Finset.range (j + 1), g k) = -seqD j := by
      rw [Finset.sum_range_succ]
      have hzero : (∑ k ∈ Finset.range j, g k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp [g, Finset.mem_range.mp hk]
      simp [g, hzero]
    have htail : (∑' m : ℕ, g (m + (j + 1))) = (1 / 3 : ℝ) * seqM j := by
      simp_rw [hg_tail]
      rw [tsum_mul_left, tsum_seqA, mul_comm]
    rw [hhead, htail]
  have htsum_psi : (∑' k : ℕ, psi k (seqA j : ℂ)) ≤ -seqD j + (1 / 3 : ℝ) * seqM j :=
    ((summable_psi (seqA j : ℂ)).tsum_le_tsum hpsi_le_g hg_sum).trans_eq htsum_g
  have hu_bound : u (seqA j : ℂ) ≤ -seqD j + (4 / 5 : ℝ) * seqM j := by
    calc
      u (seqA j : ℂ) = (7 / 15 : ℝ) * Real.log (1 + ‖(seqA j : ℂ)‖ ^ 2) +
          ∑' k : ℕ, psi k (seqA j : ℂ) := rfl
      _ ≤ (7 / 15 : ℝ) * seqM j + (-seqD j + (1 / 3 : ℝ) * seqM j) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) htsum_psi
      _ = -seqD j + (4 / 5 : ℝ) * seqM j := by ring
  have hM_eq : seqM j = seqD j ^ 7 * seqD j := by
    rw [← seqA_sq, ← seqR_sq, ← seqD_sq]
    ring
  have hD7 : seqD j ^ 7 ≤ 1 / 2 := by
    have hD2 : seqD j ^ 2 ≤ 1 / 2 := by
      rw [seqD_sq]
      unfold seqR
      calc
        (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have hD5 : seqD j ^ 5 ≤ 1 := pow_le_one₀ hDj.le (seqD_le_one j)
    calc
      seqD j ^ 7 = seqD j ^ 2 * seqD j ^ 5 := by ring
      _ ≤ (1 / 2) * 1 := mul_le_mul hD2 hD5 (by positivity) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hM_le : (4 / 5 : ℝ) * seqM j ≤ (1 / 2 : ℝ) * seqD j := by
    rw [hM_eq]
    nlinarith
  linarith

/-- Asymptotic constant `C = lim_{‖ζ‖ → ∞} (u ζ - Real.log ‖ζ‖)`. -/
noncomputable def growthConst : ℝ :=
  ∑' j : ℕ, (-seqM j * Real.log (seqA j) - (seqM j / 2) * Real.log (1 + seqTau j ^ 2))

private noncomputable def cTerm (j : ℕ) : ℝ :=
  -seqM j * Real.log (seqA j) - (seqM j / 2) * Real.log (1 + seqTau j ^ 2)

private noncomputable def rTerm (j : ℕ) (ζ : ℂ) : ℝ :=
  (seqM j / 2) * Real.log (‖1 - (seqA j : ℂ) / ζ‖ ^ 2 + seqTau j ^ 2 * seqA j ^ 2 / ‖ζ‖ ^ 2)

private theorem summable_cTerm : Summable cTerm := by
  let B : ℕ → ℝ := fun j ↦ Real.log 4 * (8 : ℝ)⁻¹ ^ (j + 1) + (Real.log 2 / 2) * seqM j
  have hB_sum : Summable B := by
    have h8 : Summable fun j : ℕ ↦ (8 : ℝ)⁻¹ * (8 : ℝ)⁻¹ ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h8' : Summable fun j : ℕ ↦ (8 : ℝ)⁻¹ ^ (j + 1) :=
      h8.congr fun j ↦ (pow_succ' _ j).symm
    exact (h8'.mul_left (Real.log 4)).add (summable_seqM.mul_left (Real.log 2 / 2))
  refine hB_sum.of_norm_bounded fun j ↦ ?_
  have hj_pow : (j + 1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    have hnat : j + 1 ≤ 2 ^ (j + 1) := by
      induction j with
      | zero => norm_num
      | succ n ih =>
        have h2 : 2 * (n + 1) ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 ih
        have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
        omega
    exact_mod_cast hnat
  have hM : 0 < seqM j := seqM_pos j
  have htau : 0 < seqTau j := seqTau_pos j
  have h1 : -seqM j * Real.log (seqA j) =
      (j + 1 : ℝ) * Real.log 4 * (16 : ℝ)⁻¹ ^ (j + 1) := by
    unfold seqM seqA
    rw [Real.log_pow, Real.log_inv]
    push_cast
    ring
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpart1_nonneg : 0 ≤ -seqM j * Real.log (seqA j) := by
    rw [h1]
    positivity
  have hpart1_le : -seqM j * Real.log (seqA j) ≤ Real.log 4 * (8 : ℝ)⁻¹ ^ (j + 1) := by
    rw [h1]
    calc
      (j + 1 : ℝ) * Real.log 4 * (16 : ℝ)⁻¹ ^ (j + 1)
        ≤ (2 : ℝ) ^ (j + 1) * Real.log 4 * (16 : ℝ)⁻¹ ^ (j + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_pow hlog4_pos) (by positivity)
      _ = Real.log 4 * ((2 : ℝ) * (16 : ℝ)⁻¹) ^ (j + 1) := by
          rw [mul_pow]
          ring
      _ = Real.log 4 * (8 : ℝ)⁻¹ ^ (j + 1) := by norm_num
  have htau2 : 1 + seqTau j ^ 2 ≤ 2 := by nlinarith [seqTau_lt_one j]
  have hlog_tau_nn : 0 ≤ Real.log (1 + seqTau j ^ 2) :=
    Real.log_nonneg (by linarith [sq_nonneg (seqTau j)])
  have hlog_tau_le : Real.log (1 + seqTau j ^ 2) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) htau2
  have hpart2_nn : 0 ≤ (seqM j / 2) * Real.log (1 + seqTau j ^ 2) := by positivity
  have hpart2_le : (seqM j / 2) * Real.log (1 + seqTau j ^ 2) ≤ (Real.log 2 / 2) * seqM j := by
    nlinarith
  rw [Real.norm_eq_abs, abs_le]
  dsimp [cTerm, B]
  constructor <;> linarith

private theorem abs_rTerm_le {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖) (j : ℕ) :
    |rTerm j ζ| ≤ (2 * seqM j * seqA j) * ‖ζ‖⁻¹ := by
  have hA : 0 < seqA j := seqA_pos j
  have hM : 0 < seqM j := seqM_pos j
  have htau : 0 < seqTau j := seqTau_pos j
  let w : ℂ := (seqA j : ℂ) / ζ
  have hw_norm : ‖w‖ = seqA j / ‖ζ‖ := by
    rw [norm_div, Complex.norm_of_nonneg hA.le]
  have hw_le : ‖w‖ ≤ 1 / 2 := by
    rw [hw_norm]
    have hA4 : seqA j ≤ 1 / 4 := by
      unfold seqA
      calc
        (4 : ℝ)⁻¹ ^ (j + 1) ≤ (4 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    calc
      seqA j / ‖ζ‖ ≤ (1 / 4) / 1 := div_le_div₀ (by norm_num) hA4 zero_lt_one hζ
      _ = 1 / 4 := div_one _
      _ ≤ 1 / 2 := by norm_num
  let X : ℝ := ‖1 - w‖ ^ 2 + seqTau j ^ 2 * seqA j ^ 2 / ‖ζ‖ ^ 2
  have h1w_pos : 0 < 1 - ‖w‖ := by linarith
  have hlow_sq : (1 - ‖w‖) ^ 2 ≤ X := by
    have hrev : 1 - ‖w‖ ≤ ‖1 - w‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) w
    have hsq : (1 - ‖w‖) ^ 2 ≤ ‖1 - w‖ ^ 2 := pow_le_pow_left₀ h1w_pos.le hrev 2
    exact hsq.trans (le_add_of_nonneg_right (by positivity))
  have hX_pos : 0 < X := lt_of_lt_of_le (sq_pos_of_pos h1w_pos) hlow_sq
  have hupper_X : X ≤ 1 + 4 * ‖w‖ := by
    have htri : ‖1 - w‖ ≤ 1 + ‖w‖ := by
      simpa using norm_sub_le (1 : ℂ) w
    have hsq1 : ‖1 - w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have htau_sq : seqTau j ^ 2 ≤ 1 := by nlinarith [seqTau_lt_one j]
    have hsq2 : seqTau j ^ 2 * seqA j ^ 2 / ‖ζ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have heq : seqA j ^ 2 / ‖ζ‖ ^ 2 = ‖w‖ ^ 2 := by rw [hw_norm, div_pow]
      rw [mul_div_assoc, heq]
      exact mul_le_of_le_one_left (sq_nonneg _) htau_sq
    have h2w : 2 * ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    dsimp [X]
    linarith
  have hlog_upper : Real.log X ≤ 4 * ‖w‖ := by
    calc
      Real.log X ≤ Real.log (1 + 4 * ‖w‖) := Real.log_le_log hX_pos hupper_X
      _ ≤ 4 * ‖w‖ := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 4 * ‖w‖)]
  have hlog_lower : -4 * ‖w‖ ≤ Real.log X := by
    have hinv_le : (1 - ‖w‖)⁻¹ ≤ 1 + 2 * ‖w‖ := by
      have h12 : 1 / 2 ≤ 1 - ‖w‖ := by linarith
      have hmul : (1 - ‖w‖)⁻¹ * (1 - ‖w‖) = 1 := inv_mul_cancel₀ h1w_pos.ne'
      nlinarith [inv_pos.mpr h1w_pos, norm_nonneg w]
    have hlog_inv : Real.log ((1 - ‖w‖)⁻¹) ≤ 2 * ‖w‖ := by
      calc
        Real.log ((1 - ‖w‖)⁻¹) ≤ Real.log (1 + 2 * ‖w‖) :=
          Real.log_le_log (inv_pos.mpr h1w_pos) hinv_le
        _ ≤ 2 * ‖w‖ := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * ‖w‖)]
    have hlog_sq : Real.log ((1 - ‖w‖) ^ 2) = -2 * Real.log ((1 - ‖w‖)⁻¹) := by
      rw [Real.log_pow, Real.log_inv]
      push_cast
      ring
    have hle_log := Real.log_le_log (sq_pos_of_pos h1w_pos) hlow_sq
    linarith
  have habs_log : |Real.log X| ≤ 4 * ‖w‖ := abs_le.mpr ⟨by linarith, hlog_upper⟩
  calc
    |rTerm j ζ| = |(seqM j / 2) * Real.log X| := rfl
    _ = (seqM j / 2) * |Real.log X| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (seqM j / 2) * (4 * ‖w‖) := mul_le_mul_of_nonneg_left habs_log (by positivity)
    _ = (2 * seqM j * seqA j) * ‖ζ‖⁻¹ := by
      rw [hw_norm, div_eq_mul_inv]
      ring

theorem tendsto_u_sub_log_norm :
    Filter.Tendsto (fun ζ : ℂ ↦ u ζ - Real.log ‖ζ‖) (Bornology.cobounded ℂ) (𝓝 growthConst) := by
  have hcob_norm : Tendsto (fun ζ : ℂ ↦ ‖ζ‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_norm_cobounded_atTop
  have hinv_tend : Tendsto (fun ζ : ℂ ↦ ‖ζ‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcob_norm
  let C₂ : ℝ := ∑' j : ℕ, 2 * seqM j * seqA j
  have hC₂_sum : Summable fun j : ℕ ↦ 2 * seqM j * seqA j := by
    refine (summable_seqM.mul_left 2).of_nonneg_of_le (fun j ↦ by
      have := seqM_pos j; have := seqA_pos j; positivity) fun j ↦ ?_
    have hA1 : seqA j ≤ 1 := seqA_le_one j
    nlinarith [seqM_pos j]
  have hr_tend : Tendsto (fun ζ : ℂ ↦ ∑' j : ℕ, rTerm j ζ) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun ζ ↦ norm_nonneg _) ?_
      (by simpa using hinv_tend.const_mul C₂)
    filter_upwards [hcob_norm.eventually_ge_atTop 1] with ζ hζ
    have hr_sum : Summable fun j : ℕ ↦ rTerm j ζ :=
      (hC₂_sum.mul_right ‖ζ‖⁻¹).of_norm_bounded (abs_rTerm_le hζ)
    calc
      ‖∑' j : ℕ, rTerm j ζ‖ ≤ ∑' j : ℕ, ‖rTerm j ζ‖ := norm_tsum_le_tsum_norm hr_sum.norm
      _ ≤ ∑' j : ℕ, (2 * seqM j * seqA j) * ‖ζ‖⁻¹ :=
        hr_sum.norm.tsum_le_tsum (abs_rTerm_le hζ) (hC₂_sum.mul_right ‖ζ‖⁻¹)
      _ = C₂ * ‖ζ‖⁻¹ := tsum_mul_right
  have hlog_inv_tend : Tendsto (fun ζ : ℂ ↦ (7 / 15 : ℝ) * Real.log (1 + ‖ζ‖⁻¹ ^ 2))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (7 / 15 : ℝ) * Real.log (1 + t ^ 2)) 0 :=
      (continuous_const.mul (Continuous.log (by fun_prop) fun _ ↦ by positivity)).continuousAt
    have hlim0 : Tendsto
        ((fun t : ℝ ↦ (7 / 15 : ℝ) * Real.log (1 + t ^ 2)) ∘ fun ζ : ℂ ↦ ‖ζ‖⁻¹)
        (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa using hcont.tendsto.comp hinv_tend
    exact hlim0.congr' (Eventually.of_forall fun ζ ↦ by simp)
  have hsum_tend : Tendsto
      (fun ζ : ℂ ↦ growthConst + (7 / 15 : ℝ) * Real.log (1 + ‖ζ‖⁻¹ ^ 2) + ∑' j : ℕ, rTerm j ζ)
      (Bornology.cobounded ℂ) (𝓝 growthConst) := by
    simpa using (tendsto_const_nhds.add hlog_inv_tend).add hr_tend
  refine hsum_tend.congr' ?_
  filter_upwards [hcob_norm.eventually_ge_atTop 1] with ζ hζ
  have hζ_pos : 0 < ‖ζ‖ := by linarith
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ_pos.ne'
  have hr_sum : Summable fun j : ℕ ↦ rTerm j ζ :=
    (hC₂_sum.mul_right ‖ζ‖⁻¹).of_norm_bounded (abs_rTerm_le hζ)
  have hpsi_decomp : ∀ j : ℕ, psi j ζ = seqM j * Real.log ‖ζ‖ + cTerm j + rTerm j ζ := by
    intro j
    have hA : 0 < seqA j := seqA_pos j
    have htau : 0 < seqTau j := seqTau_pos j
    have hA_ne : (seqA j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have hdiv_eq : ζ / (seqA j : ℂ) - 1 = (ζ / (seqA j : ℂ)) * (1 - (seqA j : ℂ) / ζ) := by
      field_simp [hA_ne, hζ_ne]
    have hnorm_sq : ‖ζ / (seqA j : ℂ) - 1‖ ^ 2 =
        (‖ζ‖ ^ 2 / seqA j ^ 2) * ‖1 - (seqA j : ℂ) / ζ‖ ^ 2 := by
      rw [hdiv_eq, norm_mul, mul_pow, norm_div, Complex.norm_of_nonneg hA.le, div_pow]
    let P₁ : ℝ := ‖ζ‖ ^ 2 / (seqA j ^ 2 * (1 + seqTau j ^ 2))
    let P₂ : ℝ := ‖1 - (seqA j : ℂ) / ζ‖ ^ 2 + seqTau j ^ 2 * seqA j ^ 2 / ‖ζ‖ ^ 2
    have hP₁_pos : 0 < P₁ := by positivity
    have hP₂_pos : 0 < P₂ := by positivity
    have hprod : (‖ζ / (seqA j : ℂ) - 1‖ ^ 2 + seqTau j ^ 2) / (1 + seqTau j ^ 2) = P₁ * P₂ := by
      rw [hnorm_sq]
      dsimp [P₁, P₂]
      field_simp [hA.ne', hζ_pos.ne']
    have hlogP₁ : Real.log P₁ =
        2 * Real.log ‖ζ‖ - 2 * Real.log (seqA j) - Real.log (1 + seqTau j ^ 2) := by
      dsimp [P₁]
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [psi, hprod, Real.log_mul hP₁_pos.ne' hP₂_pos.ne', hlogP₁]
    dsimp [cTerm, rTerm, P₂]
    ring
  have htsum_psi : (∑' j : ℕ, psi j ζ) =
      (1 / 15 : ℝ) * Real.log ‖ζ‖ + growthConst + ∑' j : ℕ, rTerm j ζ := by
    have hs1 : Summable fun j : ℕ ↦ seqM j * Real.log ‖ζ‖ := summable_seqM.mul_right _
    have hs12 : Summable fun j : ℕ ↦ seqM j * Real.log ‖ζ‖ + cTerm j := hs1.add summable_cTerm
    simp_rw [hpsi_decomp]
    rw [hs12.tsum_add hr_sum, hs1.tsum_add summable_cTerm, tsum_mul_right, tsum_seqM]
    rfl
  have hlog_first : Real.log (1 + ‖ζ‖ ^ 2) = 2 * Real.log ‖ζ‖ + Real.log (1 + ‖ζ‖⁻¹ ^ 2) := by
    have hprod : 1 + ‖ζ‖ ^ 2 = ‖ζ‖ ^ 2 * (1 + ‖ζ‖⁻¹ ^ 2) := by
      field_simp [hζ_pos.ne']
      ring
    rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    rfl
  dsimp [u]
  rw [htsum_psi, hlog_first]
  ring

theorem exists_u_log_growth :
    ∃ C : ℝ, Filter.Tendsto (fun ζ : ℂ ↦ u ζ - Real.log ‖ζ‖) (Bornology.cobounded ℂ) (𝓝 C) :=
  ⟨growthConst, tendsto_u_sub_log_norm⟩

end MainLemmas

end Papers.arxiv_2609_07697
