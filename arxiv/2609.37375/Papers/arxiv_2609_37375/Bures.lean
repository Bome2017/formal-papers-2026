module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Papers.arxiv_2609_37375.Basic

/-!
# Pure-State Bures Geometry, Master Estimate, and Record Sequence Equivalences

This module formalizes Section 3, the equivalence-relation and phase-shift
foundations of Definition 4.1, Lemma 4.6, and the
monotone infinite overlap product calculus of Section 4.1 in Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `buresDist_le_norm_phase_sub`, `exists_unit_phase_buresDist_eq_norm_sub`,
  `buresDist_eq_inf_phase`, `buresDist_triangle`, `buresDist_sq_quasi_subadditive`:
  phase-minimization characterization and metric triangle inequality for the pure-state Bures
  distance $d_B(u, v) = \min_{|c| = 1} \|c u - v\|$.
* `masterKappa`, `RecordFamily.master_estimate_upper`, `RecordFamily.master_estimate_lower`,
  `RecordFamily.master_estimate_log_bounds`,
  `RecordFamily.master_estimate_bures_relative_error`: Proposition 3.1 (Master estimate) and
  relative-error control of negative log-interference by accumulated squared Bures distance.
* `strongEquiv_equivalence`, `weakEquiv_equivalence`, `RecordFamily.mergerEquiv_equivalence`,
  `strongEquivSetoid`, `weakEquivSetoid`, `RecordFamily.mergerSetoid`, `StrongEquivClass`:
  equivalence relations and setoids for strong record equivalence, weak record equivalence, and the
  history merger relation (Definition 4.1 and Lemma 4.6).
* `RecordSeq.phaseShift`, `weakEquiv_iff_exists_phaseShift_strongEquiv`: register-wise phase shifts
  and characterization of weak equivalence as strong equivalence up to per-register phases.
* `partialOverlapProd`, `infiniteOverlapProd`, `tendsto_partialOverlapProd`: monotone convergence
  of partial overlap products $\prod_{m < N} |\langle r_m, r'_m\rangle|$.

## Source correspondence

* Section 3, Equations `\eqref{eq:bures-def}`--`\eqref{eq:bures-accumulated}`
  and Proposition 3.1.
* Section 4, Definition 4.1 and Lemma 4.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ENNReal ComplexInnerProductSpace BigOperators Topology

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Section 3: Pure-State Bures Distance and Proposition 3.1 (Master Estimate) -/

/-- For unit vectors $u, v$ and any unit complex phase $c$ with $|c| = 1$, the pure-state Bures
distance is bounded above by $\|c \cdot u - v\|$. -/
theorem buresDist_le_norm_phase_sub {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {c : ℂ} (hc : ‖c‖ = 1) :
    buresDist u v ≤ ‖c • u - v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (c • u - v)), buresDist_def]
  apply Real.sqrt_le_sqrt
  have hcu : ‖c • u‖ = 1 := by rw [norm_smul, hc, hu, mul_one]
  have hsq : ‖c • u - v‖ ^ 2 = 2 * (1 - (⟪c • u, v⟫).re) := by
    rw [norm_sub_sq (𝕜 := ℂ), hcu, hv]; simp; ring
  have hre : (⟪c • u, v⟫).re ≤ pureFidelity u v := by
    calc
      (⟪c • u, v⟫).re ≤ ‖⟪c • u, v⟫‖ := Complex.re_le_norm _
      _ = ‖starRingEnd ℂ c * ⟪u, v⟫‖ := by rw [inner_smul_left]
      _ = pureFidelity u v := by
        rw [norm_mul, RingHomIsometric.norm_map, hc, one_mul, pureFidelity_def]
  linarith

/-- For unit vectors $u, v$, there exists a unit complex phase $c$ with $|c| = 1$ achieving
$d_B(u, v) = \|c \cdot u - v\|$. -/
theorem exists_unit_phase_buresDist_eq_norm_sub {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ buresDist u v = ‖c • u - v‖ := by
  rcases exists_unit_phase_inner_eq_norm u v with ⟨c, hc, hinner⟩
  refine ⟨c, hc, ?_⟩
  have hcu : ‖c • u‖ = 1 := by rw [norm_smul, hc, hu, mul_one]
  have hsq : ‖c • u - v‖ ^ 2 = 2 * (1 - pureFidelity u v) := by
    rw [norm_sub_sq (𝕜 := ℂ), hcu, hv, hinner, ← pureFidelity_def]
    simp; ring
  rw [← Real.sqrt_sq (norm_nonneg (c • u - v)), hsq, buresDist_def]

/-- Phase-minimization characterization of the pure-state Bures distance on unit vectors:
$d_B(u, v) = \min_{|c| = 1} \|c \cdot u - v\|$. -/
theorem buresDist_eq_inf_phase {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∀ c : ℂ, ‖c‖ = 1 → buresDist u v ≤ ‖c • u - v‖) ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ buresDist u v = ‖c • u - v‖ :=
  ⟨fun _ hc => buresDist_le_norm_phase_sub hu hv hc,
    exists_unit_phase_buresDist_eq_norm_sub hu hv⟩

/-- The triangle inequality for the pure-state Bures distance on unit vectors. -/
theorem buresDist_triangle {u v w : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    buresDist u w ≤ buresDist u v + buresDist v w := by
  rcases exists_unit_phase_buresDist_eq_norm_sub hu hv with ⟨c₁, hc₁, h₁⟩
  rcases exists_unit_phase_buresDist_eq_norm_sub hw hv with ⟨c₂, hc₂, h₂⟩
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc₂
    exact zero_ne_one hc₂
  have hc₁₂ : ‖c₂⁻¹ * c₁‖ = 1 := by
    rw [norm_mul, norm_inv, hc₁, hc₂, inv_one, mul_one]
  have h_decomp : (c₂⁻¹ * c₁) • u - w = c₂⁻¹ • ((c₁ • u - v) + (v - c₂ • w)) := by
    rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc₂_ne, one_smul]
    abel
  calc
    buresDist u w ≤ ‖(c₂⁻¹ * c₁) • u - w‖ := buresDist_le_norm_phase_sub hu hw hc₁₂
    _ = ‖c₂⁻¹ • ((c₁ • u - v) + (v - c₂ • w))‖ := by rw [h_decomp]
    _ = ‖(c₁ • u - v) + (v - c₂ • w)‖ := by
      rw [norm_smul, norm_inv, hc₂, inv_one, one_mul]
    _ ≤ ‖c₁ • u - v‖ + ‖v - c₂ • w‖ := norm_add_le _ _
    _ = buresDist u v + buresDist v w := by
      rw [h₁, buresDist_comm v w, h₂, norm_sub_rev v (c₂ • w)]

/-- Quasi-subadditivity of the squared pure-state Bures distance on unit vectors:
$d_B(u, w)^2 \le 2(d_B(u, v)^2 + d_B(v, w)^2)$. -/
theorem buresDist_sq_quasi_subadditive {u v w : H}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (buresDist u w) ^ 2 ≤ 2 * ((buresDist u v) ^ 2 + (buresDist v w) ^ 2) := by
  have htri := buresDist_triangle hu hv hw
  have hnn : 0 ≤ buresDist u w := buresDist_nonneg u w
  have hsq : (buresDist u w) ^ 2 ≤ (buresDist u v + buresDist v w) ^ 2 :=
    pow_le_pow_left₀ hnn htri 2
  have h_amgm : 0 ≤ (buresDist u v - buresDist v w) ^ 2 := sq_nonneg _
  linarith

/-- The logarithmic slope factor $\kappa(c) = \frac{-\log c}{1 - c}$ controlling the lower bound
in the master estimate. -/
@[expose]
noncomputable def masterKappa (c : ℝ) : ℝ :=
  -Real.log c / (1 - c)

theorem masterKappa_def (c : ℝ) : masterKappa c = -Real.log c / (1 - c) :=
  rfl

theorem masterKappa_nonneg {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ masterKappa c := by
  unfold masterKappa
  apply div_nonneg
  · have : Real.log c ≤ 0 := Real.log_nonpos hc0.le hc1
    linarith
  · linarith

theorem masterKappa_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < masterKappa c := by
  unfold masterKappa
  apply div_pos
  · have : Real.log c < 0 := Real.log_neg hc0 hc1
    linarith
  · linarith

/-- Elementary lower bound $1 - t \le -\log t$ for $t > 0$. -/
theorem one_sub_le_neg_log {t : ℝ} (ht : 0 < t) :
    1 - t ≤ -Real.log t := by
  have h := Real.log_le_sub_one_of_pos ht
  linarith

/-- Concavity bound $-\log t \le \kappa(c)(1 - t)$ for $0 < c \le t \le 1$. -/
theorem neg_log_le_masterKappa_mul_one_sub {c t : ℝ} (hc : 0 < c) (hct : c ≤ t) (ht1 : t ≤ 1) :
    -Real.log t ≤ masterKappa c * (1 - t) := by
  rcases eq_or_lt_of_le (hct.trans ht1) with rfl | hc1
  · have ht_eq : t = 1 := le_antisymm ht1 hct
    subst ht_eq
    simp
  · have h1c : 0 < 1 - c := sub_pos.mpr hc1
    let a : ℝ := (1 - t) / (1 - c)
    let b : ℝ := (t - c) / (1 - c)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht1) h1c.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hct) h1c.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, sub_add_sub_cancel, div_self h1c.ne']
    have hcomb : a * c + b * 1 = t := by
      dsimp [a, b]
      have : (1 - t) * c + (t - c) * 1 = t * (1 - c) := by ring
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this,
        mul_div_cancel_right₀ t h1c.ne']
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hc)
      (Set.mem_Ioi.mpr zero_lt_one) ha hb hab
    simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, add_zero] at hconc
    unfold masterKappa
    have hrew : -Real.log c / (1 - c) * (1 - t) = -(a * Real.log c) := by
      dsimp [a]
      ring
    linarith

/-- Elementary upper bound $-\log(1 - b) \le \frac{b}{1 - b}$ for $b < 1$. -/
theorem neg_log_one_sub_le_div {b : ℝ} (hb1 : b < 1) :
    -Real.log (1 - b) ≤ b / (1 - b) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1b)
  rw [Real.log_inv] at hlog
  have hsub : (1 - b)⁻¹ - 1 = b / (1 - b) := by
    rw [inv_eq_one_div, div_sub_one h1b.ne']
    ring
  linarith

/-- For $0 \le b \le 1 / 2$, $\exp(-2 b) \le 1 - b$. -/
theorem exp_neg_two_mul_le_one_sub {b : ℝ} (hb0 : 0 ≤ b) (hbhalf : b ≤ 1 / 2) :
    Real.exp (-2 * b) ≤ 1 - b := by
  have hb1 : b < 1 := by linarith
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hlog := neg_log_one_sub_le_div hb1
  have hdiv : b / (1 - b) ≤ 2 * b := by
    rw [div_le_iff₀ h1b]
    nlinarith
  have hle : -2 * b ≤ Real.log (1 - b) := by linarith
  calc
    Real.exp (-2 * b) ≤ Real.exp (Real.log (1 - b)) := Real.exp_le_exp.mpr hle
    _ = 1 - b := Real.exp_log h1b

namespace RecordFamily

variable (r : RecordFamily X H)

/-- The accumulated Bures defect equals half the sum of the squared per-step Bures distances. -/
theorem accumulatedDefect_eq_half_sum_buresDist_sq (Ω Θ : History X) (N : ℕ) :
    r.accumulatedDefect Ω Θ N =
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, (buresDist (r.vec (Ω m)) (r.vec (Θ m))) ^ 2 := by
  rw [r.accumulatedDefect_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [r.stepDefect_eq_half_buresDist_sq]
  ring

theorem accumulatedDefect_nonneg (Ω Θ : History X) (N : ℕ) :
    0 ≤ r.accumulatedDefect Ω Θ N :=
  Finset.sum_nonneg fun m _ => r.stepDefect_nonneg Ω Θ m

theorem cumulativeFidelity_nonneg (Ω Θ : History X) (N : ℕ) :
    0 ≤ r.cumulativeFidelity Ω Θ N :=
  Finset.prod_nonneg fun m _ => r.stepFidelity_nonneg Ω Θ m

theorem cumulativeFidelity_le_one (Ω Θ : History X) (N : ℕ) :
    r.cumulativeFidelity Ω Θ N ≤ 1 :=
  Finset.prod_le_one₀ (fun m _ => r.stepFidelity_nonneg Ω Θ m)
    (fun m _ => r.stepFidelity_le_one Ω Θ m)

theorem cumulativeFidelity_pos_of_forall_pos {Ω Θ : History X} {N : ℕ}
    (hpos : ∀ m < N, 0 < r.stepFidelity Ω Θ m) :
    0 < r.cumulativeFidelity Ω Θ N :=
  Finset.prod_pos fun m hm => hpos m (Finset.mem_range.mp hm)

theorem negLogInterference_eq_sum (Ω Θ : History X) {N : ℕ}
    (hpos : ∀ m < N, 0 < r.stepFidelity Ω Θ m) :
    r.negLogInterference Ω Θ N =
      ∑ m ∈ Finset.range N, -Real.log (r.stepFidelity Ω Θ m) := by
  rw [r.negLogInterference_def, r.cumulativeFidelity_def,
    Real.log_prod (fun m hm => (hpos m (Finset.mem_range.mp hm)).ne'), ← Finset.sum_neg_distrib]

/-- Unconditional upper bound of the master estimate:
$\prod_{m < N} F_m \le \exp(-\Sigma_N)$. -/
theorem master_estimate_upper (Ω Θ : History X) (N : ℕ) :
    r.cumulativeFidelity Ω Θ N ≤ Real.exp (-r.accumulatedDefect Ω Θ N) := by
  rw [r.cumulativeFidelity_def, r.accumulatedDefect_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun m _ => r.stepFidelity_nonneg Ω Θ m) fun m _ => ?_
  have h := Real.add_one_le_exp (-r.stepDefect Ω Θ m)
  have hdef : r.stepFidelity Ω Θ m = -r.stepDefect Ω Θ m + 1 := by
    rw [r.stepDefect_def]; ring
  linarith

/-- Logarithmic form of the lower bound in the master estimate when all per-step fidelities
are positive: $\Sigma_N \le S_N$. -/
theorem accumulatedDefect_le_negLogInterference (Ω Θ : History X) {N : ℕ}
    (hpos : ∀ m < N, 0 < r.stepFidelity Ω Θ m) :
    r.accumulatedDefect Ω Θ N ≤ r.negLogInterference Ω Θ N := by
  rw [r.negLogInterference_eq_sum Ω Θ hpos, r.accumulatedDefect_def]
  refine Finset.sum_le_sum fun m hm => ?_
  exact one_sub_le_neg_log (hpos m (Finset.mem_range.mp hm))

/-- Two-sided logarithmic bounds of the master estimate under a uniform per-step fidelity lower
bound $F_m \ge c > 0$: $\Sigma_N \le S_N \le \kappa(c) \Sigma_N$. -/
theorem master_estimate_lower_log (Ω Θ : History X) {N : ℕ} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m < N, c ≤ r.stepFidelity Ω Θ m) :
    r.accumulatedDefect Ω Θ N ≤ r.negLogInterference Ω Θ N ∧
      r.negLogInterference Ω Θ N ≤ masterKappa c * r.accumulatedDefect Ω Θ N := by
  have hpos : ∀ m < N, 0 < r.stepFidelity Ω Θ m :=
    fun m hm => hc.trans_le (hF m hm)
  refine ⟨r.accumulatedDefect_le_negLogInterference Ω Θ hpos, ?_⟩
  rw [r.negLogInterference_eq_sum Ω Θ hpos, r.accumulatedDefect_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  exact neg_log_le_masterKappa_mul_one_sub hc (hF m (Finset.mem_range.mp hm))
    (r.stepFidelity_le_one Ω Θ m)

/-- Exponential lower bound of the master estimate under a uniform per-step fidelity lower bound
$F_m \ge c > 0$: $\exp(-\kappa(c) \Sigma_N) \le \prod_{m < N} F_m$. -/
theorem master_estimate_lower (Ω Θ : History X) {N : ℕ} {c : ℝ}
    (hc : 0 < c) (hF : ∀ m < N, c ≤ r.stepFidelity Ω Θ m) :
    Real.exp (-masterKappa c * r.accumulatedDefect Ω Θ N) ≤ r.cumulativeFidelity Ω Θ N := by
  have hpos : ∀ m < N, 0 < r.stepFidelity Ω Θ m :=
    fun m hm => hc.trans_le (hF m hm)
  have hcum_pos : 0 < r.cumulativeFidelity Ω Θ N :=
    r.cumulativeFidelity_pos_of_forall_pos hpos
  have hlog := (r.master_estimate_lower_log Ω Θ hc hF).2
  rw [r.negLogInterference_def] at hlog
  have hle : -masterKappa c * r.accumulatedDefect Ω Θ N ≤
      Real.log (r.cumulativeFidelity Ω Θ N) := by
    linarith
  calc
    Real.exp (-masterKappa c * r.accumulatedDefect Ω Θ N)
      ≤ Real.exp (Real.log (r.cumulativeFidelity Ω Θ N)) := Real.exp_le_exp.mpr hle
    _ = r.cumulativeFidelity Ω Θ N := Real.exp_log hcum_pos

/-- Two-sided logarithmic bounds of the master estimate when the maximum defect satisfies
$\beta_N < 1$: $\Sigma_N \le -\log \prod_{m < N} F_m \le \frac{\Sigma_N}{1 - \beta_N}$. -/
theorem master_estimate_log_bounds (Ω Θ : History X) {N : ℕ}
    (hβ : r.maxDefect Ω Θ N < 1) :
    r.accumulatedDefect Ω Θ N ≤ r.negLogInterference Ω Θ N ∧
      r.negLogInterference Ω Θ N ≤ r.accumulatedDefect Ω Θ N / (1 - r.maxDefect Ω Θ N) := by
  have hpos : ∀ m < N, 0 < r.stepFidelity Ω Θ m := by
    intro m hm
    have hbm : r.stepDefect Ω Θ m ≤ r.maxDefect Ω Θ N := r.stepDefect_le_maxDefect Ω Θ hm
    rw [r.stepDefect_def] at hbm
    linarith
  refine ⟨r.accumulatedDefect_le_negLogInterference Ω Θ hpos, ?_⟩
  rw [r.negLogInterference_eq_sum Ω Θ hpos, r.accumulatedDefect_def, Finset.sum_div]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' : m < N := Finset.mem_range.mp hm
  have hbm_le : r.stepDefect Ω Θ m ≤ r.maxDefect Ω Θ N := r.stepDefect_le_maxDefect Ω Θ hm'
  have hbm_lt : r.stepDefect Ω Θ m < 1 := hbm_le.trans_lt hβ
  have hF_eq : r.stepFidelity Ω Θ m = 1 - r.stepDefect Ω Θ m := by
    rw [r.stepDefect_def]; ring
  rw [hF_eq]
  calc
    -Real.log (1 - r.stepDefect Ω Θ m)
      ≤ r.stepDefect Ω Θ m / (1 - r.stepDefect Ω Θ m) :=
      neg_log_one_sub_le_div hbm_lt
    _ ≤ r.stepDefect Ω Θ m / (1 - r.maxDefect Ω Θ N) := by
      apply div_le_div_of_nonneg_left (r.stepDefect_nonneg Ω Θ m) <;> linarith

/-- Relative-error bound for the negative log-interference in terms of the accumulated squared
Bures distance when $\beta_N < 1$:
$|S_N - \frac{1}{2} \sum_{m < N} d_B(r(\Omega_m), r(\Theta_m))^2| \le
\frac{\beta_N}{1 - \beta_N} \cdot \frac{1}{2} \sum_{m < N} d_B(r(\Omega_m), r(\Theta_m))^2$. -/
theorem master_estimate_bures_relative_error (Ω Θ : History X) {N : ℕ}
    (hβ : r.maxDefect Ω Θ N < 1) :
    |r.negLogInterference Ω Θ N -
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, (buresDist (r.vec (Ω m)) (r.vec (Θ m))) ^ 2| ≤
      (r.maxDefect Ω Θ N / (1 - r.maxDefect Ω Θ N)) *
        ((1 / 2 : ℝ) * ∑ m ∈ Finset.range N, (buresDist (r.vec (Ω m)) (r.vec (Θ m))) ^ 2) := by
  rw [← r.accumulatedDefect_eq_half_sum_buresDist_sq Ω Θ N]
  obtain ⟨hlow, hhigh⟩ := r.master_estimate_log_bounds Ω Θ hβ
  have h1β : 0 < 1 - r.maxDefect Ω Θ N := sub_pos.mpr hβ
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  have hid : r.accumulatedDefect Ω Θ N / (1 - r.maxDefect Ω Θ N) - r.accumulatedDefect Ω Θ N =
      (r.maxDefect Ω Θ N / (1 - r.maxDefect Ω Θ N)) * r.accumulatedDefect Ω Θ N := by
    rw [div_sub' h1β.ne']
    ring
  linarith

end RecordFamily

/-! ### Section 4 Foundations: Record Equivalences, Phase Shifts, and Overlap Products -/

@[refl]
theorem strongEquiv_refl (R : RecordSeq H) : StrongEquiv R R := by
  rw [strongEquiv_iff]
  have hzero : (fun m => ‖(1 : ℂ) - ⟪R.vec m, R.vec m⟫‖) = fun _ => 0 := by
    ext m; rw [inner_self_eq_norm_sq_to_K, R.norm_vec m]; simp
  rw [hzero]; exact summable_zero

@[symm]
theorem strongEquiv_symm {R R' : RecordSeq H} (h : StrongEquiv R R') :
    StrongEquiv R' R := by
  rw [strongEquiv_iff] at h ⊢
  have heq : (fun m => ‖(1 : ℂ) - ⟪R'.vec m, R.vec m⟫‖) =
      fun m => ‖(1 : ℂ) - ⟪R.vec m, R'.vec m⟫‖ := by
    ext m
    have hconj : (1 : ℂ) - ⟪R'.vec m, R.vec m⟫ =
        starRingEnd ℂ ((1 : ℂ) - ⟪R.vec m, R'.vec m⟫) := by
      rw [map_sub, map_one, inner_conj_symm]
    rw [hconj, RingHomIsometric.norm_map]
  rwa [heq]

@[trans]
theorem strongEquiv_trans {R₁ R₂ R₃ : RecordSeq H}
    (h₁₂ : StrongEquiv R₁ R₂) (h₂₃ : StrongEquiv R₂ R₃) :
    StrongEquiv R₁ R₃ := by
  rw [strongEquiv_iff] at h₁₂ h₂₃ ⊢
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((h₁₂.add h₂₃).mul_left 2)
  exact norm_one_sub_inner_le_two_add (R₁.norm_vec m) (R₂.norm_vec m) (R₃.norm_vec m)

/-- Strong equivalence of record sequences is an equivalence relation. -/
theorem strongEquiv_equivalence : Equivalence (@StrongEquiv H _ _) :=
  ⟨strongEquiv_refl, strongEquiv_symm, strongEquiv_trans⟩

variable (H) in
/-- The `Setoid` of unit-vector sequences under strong equivalence. -/
@[expose]
def strongEquivSetoid : Setoid (RecordSeq H) where
  r := StrongEquiv
  iseqv := strongEquiv_equivalence

variable (H) in
/-- Strong equivalence classes of unit-vector sequences in $H$. -/
abbrev StrongEquivClass : Type _ :=
  Quotient (strongEquivSetoid H)

@[refl]
theorem weakEquiv_refl (R : RecordSeq H) : WeakEquiv R R := by
  rw [weakEquiv_iff]
  have hzero : (fun m => 1 - ‖⟪R.vec m, R.vec m⟫‖) = fun _ => 0 := by
    ext m; rw [inner_self_eq_norm_sq_to_K, R.norm_vec m]; simp
  rw [hzero]; exact summable_zero

@[symm]
theorem weakEquiv_symm {R R' : RecordSeq H} (h : WeakEquiv R R') :
    WeakEquiv R' R := by
  rw [weakEquiv_iff] at h ⊢
  simpa [norm_inner_symm] using h

@[trans]
theorem weakEquiv_trans {R₁ R₂ R₃ : RecordSeq H}
    (h₁₂ : WeakEquiv R₁ R₂) (h₂₃ : WeakEquiv R₂ R₃) :
    WeakEquiv R₁ R₃ := by
  rw [weakEquiv_iff] at h₁₂ h₂₃ ⊢
  refine Summable.of_nonneg_of_le
    (fun m => sub_nonneg.mpr (pureFidelity_le_one (R₁.norm_vec m) (R₃.norm_vec m)))
    (fun m => ?_) ((h₁₂.add h₂₃).mul_left 2)
  exact one_sub_pureFidelity_le_two_add (R₁.norm_vec m) (R₂.norm_vec m) (R₃.norm_vec m)

/-- Weak equivalence of record sequences is an equivalence relation. -/
theorem weakEquiv_equivalence : Equivalence (@WeakEquiv H _ _) :=
  ⟨weakEquiv_refl, weakEquiv_symm, weakEquiv_trans⟩

variable (H) in
/-- The `Setoid` of unit-vector sequences under weak equivalence. -/
@[expose]
def weakEquivSetoid : Setoid (RecordSeq H) where
  r := WeakEquiv
  iseqv := weakEquiv_equivalence

namespace RecordFamily

variable (r : RecordFamily X H)

/-- The merger relation between histories is equivalent to weak equivalence of their associated
record sequences. -/
theorem mergerEquiv_iff_weakEquiv (Ω Θ : History X) :
    r.MergerEquiv Ω Θ ↔ WeakEquiv (r.recordSeq Ω) (r.recordSeq Θ) :=
  Iff.rfl

@[refl]
theorem mergerEquiv_refl (Ω : History X) : r.MergerEquiv Ω Ω :=
  weakEquiv_refl (r.recordSeq Ω)

@[symm]
theorem mergerEquiv_symm {Ω Θ : History X} (h : r.MergerEquiv Ω Θ) :
    r.MergerEquiv Θ Ω :=
  weakEquiv_symm (R := r.recordSeq Ω) (R' := r.recordSeq Θ) h

@[trans]
theorem mergerEquiv_trans {Ω Θ Ξ : History X}
    (h₁₂ : r.MergerEquiv Ω Θ) (h₂₃ : r.MergerEquiv Θ Ξ) :
    r.MergerEquiv Ω Ξ :=
  weakEquiv_trans (R₁ := r.recordSeq Ω) (R₂ := r.recordSeq Θ) (R₃ := r.recordSeq Ξ) h₁₂ h₂₃

/-- The merger relation on histories is an equivalence relation. -/
theorem mergerEquiv_equivalence : Equivalence r.MergerEquiv :=
  ⟨r.mergerEquiv_refl, r.mergerEquiv_symm, r.mergerEquiv_trans⟩

/-- The `Setoid` on histories induced by the merger relation. -/
@[expose]
def mergerSetoid : Setoid (History X) where
  r := r.MergerEquiv
  iseqv := r.mergerEquiv_equivalence

end RecordFamily

/-- Register-wise phase shift of a record sequence by angles $\theta : \mathbb{N} \to \mathbb{R}$,
multiplying the $m$-th vector by $e^{i \theta_m}$. -/
@[expose]
noncomputable def RecordSeq.phaseShift (θ : ℕ → ℝ) (R : RecordSeq H) : RecordSeq H where
  vec m := Complex.exp (θ m * Complex.I) • R.vec m
  norm_vec m := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, R.norm_vec m, one_mul]

theorem RecordSeq.phaseShift_vec (θ : ℕ → ℝ) (R : RecordSeq H) (m : ℕ) :
    (R.phaseShift θ).vec m = Complex.exp (θ m * Complex.I) • R.vec m :=
  rfl

@[simp]
theorem norm_inner_phaseShift_left (θ : ℕ → ℝ) (R R' : RecordSeq H) (m : ℕ) :
    ‖⟪(R.phaseShift θ).vec m, R'.vec m⟫‖ = ‖⟪R.vec m, R'.vec m⟫‖ := by
  rw [RecordSeq.phaseShift_vec, inner_smul_left, norm_mul, RingHomIsometric.norm_map,
    Complex.norm_exp_ofReal_mul_I, one_mul]

@[simp]
theorem norm_inner_phaseShift_right (θ : ℕ → ℝ) (R R' : RecordSeq H) (m : ℕ) :
    ‖⟪R.vec m, (R'.phaseShift θ).vec m⟫‖ = ‖⟪R.vec m, R'.vec m⟫‖ := by
  rw [RecordSeq.phaseShift_vec, inner_smul_right, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Strong equivalence implies weak equivalence. -/
theorem StrongEquiv.weakEquiv {R R' : RecordSeq H} (h : StrongEquiv R R') :
    WeakEquiv R R' := by
  rw [strongEquiv_iff] at h
  rw [weakEquiv_iff]
  refine Summable.of_nonneg_of_le
    (fun m => sub_nonneg.mpr (pureFidelity_le_one (R.norm_vec m) (R'.norm_vec m)))
    (fun m => ?_) h
  simpa using norm_sub_norm_le (1 : ℂ) ⟪R.vec m, R'.vec m⟫

@[simp]
theorem weakEquiv_phaseShift_left_iff (θ : ℕ → ℝ) (R R' : RecordSeq H) :
    WeakEquiv (R.phaseShift θ) R' ↔ WeakEquiv R R' := by
  simp only [weakEquiv_iff, norm_inner_phaseShift_left]

@[simp]
theorem weakEquiv_phaseShift_right_iff (θ : ℕ → ℝ) (R R' : RecordSeq H) :
    WeakEquiv R (R'.phaseShift θ) ↔ WeakEquiv R R' := by
  simp only [weakEquiv_iff, norm_inner_phaseShift_right]

theorem weakEquiv_phaseShift_iff (θ θ' : ℕ → ℝ) (R R' : RecordSeq H) :
    WeakEquiv (R.phaseShift θ) (R'.phaseShift θ') ↔ WeakEquiv R R' := by
  simp only [weakEquiv_iff, norm_inner_phaseShift_left, norm_inner_phaseShift_right]

/-- Two record sequences are weakly equivalent if and only if there exists a phase sequence
$\theta : \mathbb{N} \to \mathbb{R}$ rendering them strongly equivalent. -/
theorem weakEquiv_iff_exists_phaseShift_strongEquiv (R R' : RecordSeq H) :
    WeakEquiv R R' ↔ ∃ θ : ℕ → ℝ, StrongEquiv (R.phaseShift θ) R' := by
  refine ⟨fun h => ?_, fun ⟨θ, hθ⟩ => (weakEquiv_phaseShift_left_iff θ R R').mp hθ.weakEquiv⟩
  refine ⟨fun m => Complex.arg ⟪R.vec m, R'.vec m⟫, ?_⟩
  rw [strongEquiv_iff]
  have heq : (fun m => ‖(1 : ℂ) - ⟪(R.phaseShift
      (fun k => Complex.arg ⟪R.vec k, R'.vec k⟫)).vec m, R'.vec m⟫‖) =
      fun m => 1 - ‖⟪R.vec m, R'.vec m⟫‖ := by
    ext m
    rw [RecordSeq.phaseShift_vec, inner_smul_left]
    set z : ℂ := ⟪R.vec m, R'.vec m⟫
    set u : ℂ := Complex.exp (Complex.arg z * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Complex.arg z)
    have hu_conj_mul : starRingEnd ℂ u * u = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    have hz : u * (‖z‖ : ℂ) = z := by
      rw [mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I z
    have hinner : starRingEnd ℂ u * z = (‖z‖ : ℂ) := by
      calc
        starRingEnd ℂ u * z = starRingEnd ℂ u * (u * (‖z‖ : ℂ)) := by rw [hz]
        _ = (starRingEnd ℂ u * u) * (‖z‖ : ℂ) := by ring
        _ = (‖z‖ : ℂ) := by rw [hu_conj_mul, one_mul]
    rw [hinner]
    have hle : ‖z‖ ≤ 1 := pureFidelity_le_one (R.norm_vec m) (R'.norm_vec m)
    have hcast : (1 : ℂ) - (‖z‖ : ℂ) = ((1 - ‖z‖ : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
  rw [heq]
  exact h

/-- The partial product $\prod_{m < N} |\langle r_m, r'_m\rangle|$ of per-register overlap
fidelities between two record sequences. -/
@[expose]
noncomputable def partialOverlapProd (R R' : RecordSeq H) (N : ℕ) : ℝ :=
  ∏ m ∈ Finset.range N, ‖⟪R.vec m, R'.vec m⟫‖

/-- The infinite product $\prod_m |\langle r_m, r'_m\rangle| =
\inf_N \prod_{m < N} |\langle r_m, r'_m\rangle|$ of per-register overlap fidelities. -/
@[expose]
noncomputable def infiniteOverlapProd (R R' : RecordSeq H) : ℝ :=
  ⨅ N : ℕ, partialOverlapProd R R' N

theorem partialOverlapProd_nonneg (R R' : RecordSeq H) (N : ℕ) :
    0 ≤ partialOverlapProd R R' N :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem partialOverlapProd_le_one (R R' : RecordSeq H) (N : ℕ) :
    partialOverlapProd R R' N ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun m _ => pureFidelity_le_one (R.norm_vec m) (R'.norm_vec m))

theorem partialOverlapProd_antitone (R R' : RecordSeq H) :
    Antitone (partialOverlapProd R R') := by
  refine antitone_nat_of_succ_le fun N => ?_
  unfold partialOverlapProd
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (pureFidelity_le_one (R.norm_vec N) (R'.norm_vec N))

theorem partialOverlapProd_bddBelow (R R' : RecordSeq H) :
    BddBelow (Set.range (partialOverlapProd R R')) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact partialOverlapProd_nonneg R R' N⟩

/-- The partial overlap products $\prod_{m < N} |\langle r_m, r'_m\rangle|$ converge monotonically
to `infiniteOverlapProd R R'` as $N \to \infty$. -/
theorem tendsto_partialOverlapProd (R R' : RecordSeq H) :
    Tendsto (partialOverlapProd R R') atTop (𝓝 (infiniteOverlapProd R R')) :=
  tendsto_atTop_ciInf (partialOverlapProd_antitone R R') (partialOverlapProd_bddBelow R R')

theorem infiniteOverlapProd_nonneg (R R' : RecordSeq H) :
    0 ≤ infiniteOverlapProd R R' :=
  le_ciInf fun N => partialOverlapProd_nonneg R R' N

theorem infiniteOverlapProd_le_partialOverlapProd (R R' : RecordSeq H) (N : ℕ) :
    infiniteOverlapProd R R' ≤ partialOverlapProd R R' N :=
  ciInf_le (partialOverlapProd_bddBelow R R') N

theorem infiniteOverlapProd_le_one (R R' : RecordSeq H) :
    infiniteOverlapProd R R' ≤ 1 :=
  (infiniteOverlapProd_le_partialOverlapProd R R' 0).trans (partialOverlapProd_le_one R R' 0)

theorem partialOverlapProd_le_exp_neg_sum (R R' : RecordSeq H) (N : ℕ) :
    partialOverlapProd R R' N ≤
      Real.exp (-∑ m ∈ Finset.range N, (1 - ‖⟪R.vec m, R'.vec m⟫‖)) := by
  unfold partialOverlapProd
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
  have h := Real.add_one_le_exp (-(1 - ‖⟪R.vec m, R'.vec m⟫‖))
  linarith

end Papers.arxiv_2609_37375
