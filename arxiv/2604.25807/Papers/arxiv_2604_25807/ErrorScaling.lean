module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico D'Alessandro, Phattharaporn
   Singkanipa, Daniel Lidar, "Proof of the Error Scaling for Universally Robust Dynamical
   Decoupling Sequences", arXiv:2604.25807 (v1), https://arxiv.org/abs/2604.25807v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25807.Defs
public import Papers.arxiv_2604_25807.TaylorExpansion
public import Papers.arxiv_2604_25807.AlternatingForms
public import Papers.arxiv_2604_25807.NonzeroSignature
public import Papers.arxiv_2604_25807.ZeroSignature
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Asymptotics.Theta

/-!
# Endpoint Obstruction, UR$n$ Error Scaling, and Concrete Sequence Instantiations

Formalization of the normalized fidelity upper bound, the endpoint obstruction at order
$\epsilon^n$, the main error-scaling and optimality results for universally robust (UR$n$)
sequences, and concrete UR4, UR6, and UR10 instantiations from:

* Domenico D'Alessandro, Phattharaporn Singkanipa, and Daniel Lidar,
  *Proof of the Error Scaling for Universally Robust Dynamical Decoupling Sequences*,
  `arXiv:2604.25807v1` (2026), <https://arxiv.org/abs/2604.25807v1>.

All declarations live strictly inside `namespace Papers.arxiv_2604_25807` and depend only on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `fidelity_le_one`, `fidelity_bounds`: normalized trace fidelity bounds $0 \le F(\epsilon) \le 1$
  for $|\epsilon| \le 1$.
* `tildeP_zero`, `hsInner_tildeP_n_zero`, `overlapCoeff_half_n_of_vanish`: closed-form
  endpoint formulas for $\tilde P_0$, $\langle \tilde P_n, \tilde P_0 \rangle$, and $a_{n/2}$.
* `exists_overlapCoeff_half_n_ne_zero`, `no_phase_seq_vanishes_through_order_n`,
  `even_poly_isLittleO_coeff_eq_zero`, `no_phase_seq_asymptotic_vanishes`: endpoint
  obstruction showing no $\alpha$-independent sequence cancels $G(\epsilon) - 1$ to
  $o(\epsilon^n)$.
* `urLeadingCoeff`, `urPhase_overlapCoeff_eq_zero`, `urPhase_overlapCoeff_half_n`,
  `hsOverlap_urPhase_eq`, `one_sub_fidelity_urPhase_eq`: exact UR$n$ cancellation of lower-order
  coefficients and closed-form $\epsilon^n$ error law.
* `hsOverlap_urPhase_isBigO`, `one_sub_fidelity_urPhase_isBigO`, `exists_urLeadingCoeff_ne_zero`,
  `urLeadingCoeff_isOpen_nonzero`, `urLeadingCoeff_dense_nonzero`,
  `one_sub_fidelity_urPhase_isTheta`, `ur_error_scaling_main`: main UR$n$ error-scaling, generic
  exact-order $\Theta(\epsilon^n)$, and optimality theorem.
* `ur4_error_scaling`, `ur6_error_scaling`, `ur10_error_scaling`, `ur4_isTheta_pi_div_eight`,
  `ur6_isTheta_zero`, `ur10_isTheta_zero`: concrete UR4, UR6, and UR10 instantiations.

## Source correspondence

* Section II (`eq:fidelity1`): `fidelity_le_one`, `fidelity_bounds`.
* Section IV (`th:order-n1`, `eq:1-F-expansion`): `tildeP_zero`, `hsInner_tildeP_n_zero`,
  `overlapCoeff_half_n_of_vanish`, `exists_overlapCoeff_half_n_ne_zero`,
  `no_phase_seq_vanishes_through_order_n`, `no_phase_seq_asymptotic_vanishes`,
  `urLeadingCoeff`, `urPhase_overlapCoeff_half_n`, `hsOverlap_urPhase_eq`,
  `one_sub_fidelity_urPhase_eq`.
* Section II & Section IV (`th:MAIN` parts 1–3): `urPhase_overlapCoeff_eq_zero`,
  `hsOverlap_urPhase_isBigO`, `one_sub_fidelity_urPhase_isBigO`, `exists_urLeadingCoeff_ne_zero`,
  `urLeadingCoeff_isOpen_nonzero`, `urLeadingCoeff_dense_nonzero`,
  `one_sub_fidelity_urPhase_isTheta`, `ur_error_scaling_main`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_25807

public section

noncomputable section

open Complex Matrix Asymptotics
open scoped Topology

/-! ### Normalized fidelity upper bound -/

/-- The normalized trace fidelity satisfies $F(\epsilon) \le 1$ whenever $|\epsilon| \le 1$. -/
theorem fidelity_le_one (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) (hε : |ε| ≤ 1) :
    fidelity α β ε φ ≤ 1 := by
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ := idealPropagator α β φ
  let Uε : Matrix (Fin 2) (Fin 2) ℂ := seqPropagator α β ε φ
  have hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup (idealPropagator_mem_specialUnitaryGroup α β φ)
  have hUε : Uε ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup (seqPropagator_mem_specialUnitaryGroup α β ε φ hε)
  have hU₀_dag : U₀ᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hmul : star U₀ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₀
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hmul
  let W : Matrix (Fin 2) (Fin 2) ℂ := U₀ᴴ * Uε
  have hW : W * star W = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Submonoid.mul_mem _ hU₀_dag hUε)
  have hrow : ∀ i : Fin 2, ‖W i 0‖ ^ 2 + ‖W i 1‖ ^ 2 = 1 := fun i ↦ by
    have hii : ((W * star W) i i).re = ((1 : Matrix (Fin 2) (Fin 2) ℂ) i i).re :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i i).re) hW
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] at hii
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.add_re] at hii
    have hsq : ∀ j : Fin 2, (W i j * star (W i j)).re = ‖W i j‖ ^ 2 := fun j ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rwa [hsq 0, hsq 1] at hii
  have h00 : ‖W 0 0‖ ≤ 1 := by nlinarith [hrow 0, sq_nonneg ‖W 0 1‖, norm_nonneg (W 0 0)]
  have h11 : ‖W 1 1‖ ≤ 1 := by nlinarith [hrow 1, sq_nonneg ‖W 1 0‖, norm_nonneg (W 1 1)]
  rw [fidelity_def, hsOverlap_def, hsInner_def, Matrix.trace_fin_two]
  change ‖(1 / 2 : ℂ) * (W 0 0 + W 1 1)‖ ≤ 1
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  calc (1 / 2 : ℝ) * ‖W 0 0 + W 1 1‖
      ≤ (1 / 2 : ℝ) * (‖W 0 0‖ + ‖W 1 1‖) := by gcongr; exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (1 + 1) := by gcongr
    _ = 1 := by norm_num

/-- The normalized trace fidelity satisfies $0 \le F(\epsilon) \le 1$ whenever
$|\epsilon| \le 1$. -/
theorem fidelity_bounds (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) (hε : |ε| ≤ 1) :
    0 ≤ fidelity α β ε φ ∧ fidelity α β ε φ ≤ 1 :=
  ⟨fidelity_nonneg α β ε φ, fidelity_le_one α β ε φ hε⟩

/-! ### Endpoint $\tilde P_0$ and endpoint obstruction -/

private lemma list_prod_rotMatrix :
    ∀ (m : ℕ) (θ : Fin m → ℝ),
      (List.ofFn fun j : Fin m ↦ rotMatrix (θ j)).reverse.prod = rotMatrix (∑ j : Fin m, θ j)
  | 0, _ => by simp
  | m + 1, θ => by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, list_prod_rotMatrix m (fun j ↦ θ j.castSucc),
      ← rotMatrix_add, Fin.sum_univ_castSucc, add_comm]

private lemma sum_phaseDiff_succ :
    ∀ (m : ℕ) (φ : Fin (m + 1) → ℝ), ∑ j : Fin (m + 1), phaseDiff φ j = φ 0
  | 0, φ => by
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [Fin.sum_univ_one, h0, phaseDiff_last]
  | m + 1, φ => by
    rw [Fin.sum_univ_succ]
    have hfirst : phaseDiff φ 0 = φ 0 - φ ((0 : Fin (m + 1)).succ) := by
      rw [phaseDiff_lt _ _ (by simp)]; rfl
    have htail :
        (∑ j : Fin (m + 1), phaseDiff φ j.succ) =
          ∑ j : Fin (m + 1), phaseDiff (fun k : Fin (m + 1) ↦ φ k.succ) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [phaseDiff_def, phaseDiff_def]
      by_cases hj : (j : ℕ) + 1 < m + 1
      · have hj' : (j.succ : ℕ) + 1 < m + 2 := by simp; omega
        rw [dite_eq_left hj', dite_eq_left hj]; rfl
      · have hj' : ¬ (j.succ : ℕ) + 1 < m + 2 := by simp; omega
        rw [dite_eq_right hj', dite_eq_right hj]
    rw [hfirst, htail, sum_phaseDiff_succ m (fun k ↦ φ k.succ)]
    ring

/-- Under the phase gauge $\varphi_0 = 0$, the zero-$Y$ Taylor operator satisfies
$\tilde P_0 = R(2n\alpha)$. -/
theorem tildeP_zero (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) :
    tildeP α β φ 0 = rotMatrix (2 * (n : ℝ) * α) := by
  have hpc : (Finset.univ : Finset (Fin n)).powersetCard 0 = {∅} := by simp
  rw [tildeP_def, hpc, Finset.sum_singleton, tildePTerm_def]
  have hlist :
      (List.ofFn fun j : Fin n ↦
          if j ∈ (∅ : Finset (Fin n)) then rotMatrix (effAngle α φ j) * modY α β
          else rotMatrix (effAngle α φ j)) =
        List.ofFn fun j : Fin n ↦ rotMatrix (effAngle α φ j) := by simp
  rw [hlist, list_prod_rotMatrix]
  have hsum_pd : ∑ j : Fin n, phaseDiff φ j = 0 := by
    cases n with
    | zero => simp
    | succ m => rw [sum_phaseDiff_succ]; exact hφ0 (Nat.succ_pos m)
  have hsum_eff : ∑ j : Fin n, effAngle α φ j = 2 * (n : ℝ) * α := by
    simp only [effAngle_def, Finset.sum_add_distrib, hsum_pd, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, zero_add]
    ring
  rw [hsum_eff]

/-- For even $n$ and $\varphi_0 = 0$, the Hilbert–Schmidt inner product
$\langle \tilde P_n, \tilde P_0 \rangle$ equals $2(-1)^{n/2}\cos(n\alpha + \Gamma/2)$. -/
theorem hsInner_tildeP_n_zero (α β : ℝ) {n : ℕ} (hn_even : Even n) (φ : Fin n → ℝ)
    (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) :
    hsInner (tildeP α β φ n) (tildeP α β φ 0) =
      2 * (-1 : ℂ) ^ (n / 2) * (Real.cos ((n : ℝ) * α + gammaSum φ / 2) : ℂ) := by
  rw [tildeP_n_eq_idealPropagator α β φ hφ0, tildeP_zero α β φ hφ0, hsInner_def,
    idealPropagator_conjTranspose_eq_of_zero α β hn_even φ hφ0, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, ← rotMatrix_add, rotMatrix_trace]
  rw [show (gammaSum φ + 2 * (n : ℝ) * α) / 2 = (n : ℝ) * α + gammaSum φ / 2 by ring]
  ring

/-- When $a_1, \dots, a_{n/2 - 1}$ vanish for an even-$n$ sequence with $\varphi_0 = 0$, the
endpoint coefficient is $a_{n/2} = 2(-1)^{n/2}\cos(n\alpha + \Gamma/2) - 2$. -/
theorem overlapCoeff_half_n_of_vanish (α β : ℝ) {n : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (φ : Fin n → ℝ) (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0)
    (hvanish : ∀ k ∈ Finset.Icc 1 (n / 2 - 1), overlapCoeff α β φ k = 0) :
    overlapCoeff α β φ (n / 2) =
      2 * (-1 : ℂ) ^ (n / 2) * (Real.cos ((n : ℝ) * α + gammaSum φ / 2) : ℂ) - 2 := by
  have hm_pos : 1 ≤ n / 2 := by omega
  have hn_eq : 2 * (n / 2) = n := by rcases hn_even with ⟨r, rfl⟩; omega
  have htrace := (overlapCoeff_eq_zero_iff_trace_tildeP α β φ (n / 2 - 1) (by omega)).mp hvanish
  rw [overlapCoeff_def, Finset.sum_range_succ]
  have hlast :
      (Nat.choose (n / 2 - n / 2) (n / 2 - n / 2) : ℂ) * (-1 : ℂ) ^ (n / 2 - n / 2) *
          hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * (n / 2))) =
        2 * (-1 : ℂ) ^ (n / 2) * (Real.cos ((n : ℝ) * α + gammaSum φ / 2) : ℂ) := by
    rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul, hn_eq,
      Nat.sub_self]
    exact hsInner_tildeP_n_zero α β hn_even φ hφ0
  have hbin :
      ∑ s ∈ Finset.range (n / 2), (-1 : ℂ) ^ (n / 2 - s) * (Nat.choose (n / 2) s : ℂ) = -1 := by
    have h0 : ((1 : ℂ) + (-1 : ℂ)) ^ (n / 2) = 0 := by rw [add_neg_cancel, zero_pow (by omega)]
    rw [add_pow (1 : ℂ) (-1 : ℂ) (n / 2), Finset.sum_range_succ] at h0
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hprefix :
      ∑ s ∈ Finset.range (n / 2),
          (Nat.choose (n / 2 - s) (n / 2 - s) : ℂ) * (-1 : ℂ) ^ (n / 2 - s) *
            hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * s)) = -2 := by
    have hcongr :
        ∑ s ∈ Finset.range (n / 2),
            (Nat.choose (n / 2 - s) (n / 2 - s) : ℂ) * (-1 : ℂ) ^ (n / 2 - s) *
              hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * s)) =
          ∑ s ∈ Finset.range (n / 2),
            2 * ((-1 : ℂ) ^ (n / 2 - s) * (Nat.choose (n / 2) s : ℂ)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      rw [Nat.choose_self, Nat.cast_one, one_mul,
        htrace s (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)]
      ring
    rw [hcongr, ← Finset.mul_sum, hbin]
    ring
  rw [hprefix, hlast]
  ring

/-- If all lower-order overlap coefficients vanish identically in $\alpha$ for a phase sequence
with $\varphi_0 = 0$, the endpoint coefficient $a_{n/2}$ cannot vanish for all $\alpha$. -/
theorem exists_overlapCoeff_half_n_ne_zero {n : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (φ : Fin n → ℝ) (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) (β : ℝ)
    (hvanish : ∀ α : ℝ, ∀ k ∈ Finset.Icc 1 (n / 2 - 1), overlapCoeff α β φ k = 0) :
    ∃ α : ℝ, overlapCoeff α β φ (n / 2) ≠ 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rcases neg_one_pow_eq_or ℂ (n / 2) with hpow | hpow
  · refine ⟨(Real.pi - gammaSum φ / 2) / (n : ℝ), ?_⟩
    rw [overlapCoeff_half_n_of_vanish _ β hn_even hn φ hφ0 (hvanish _), hpow,
      show (n : ℝ) * ((Real.pi - gammaSum φ / 2) / (n : ℝ)) + gammaSum φ / 2 = Real.pi by
        field_simp; ring, Real.cos_pi]
    norm_num
  · refine ⟨(-gammaSum φ / 2) / (n : ℝ), ?_⟩
    rw [overlapCoeff_half_n_of_vanish _ β hn_even hn φ hφ0 (hvanish _), hpow,
      show (n : ℝ) * ((-gammaSum φ / 2) / (n : ℝ)) + gammaSum φ / 2 = 0 by
        field_simp; ring, Real.cos_zero]
    norm_num

/-- For even $n \ge 2$, no $\alpha$-independent sequence $\varphi$ can make all nonconstant
overlap coefficients $a_1, \dots, a_{n/2}$ (in the gauge $\varphi_j' = \varphi_j - \varphi_0$)
vanish identically in $\alpha$. -/
theorem no_phase_seq_vanishes_through_order_n {n : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (φ : Fin n → ℝ) (β : ℝ) :
    ¬ (∀ α : ℝ, ∀ k ∈ Finset.Icc 1 (n / 2),
      overlapCoeff α β (fun j ↦ φ j - φ ⟨0, by omega⟩) k = 0) := by
  intro h
  let φ' : Fin n → ℝ := fun j ↦ φ j - φ ⟨0, by omega⟩
  have hvanish : ∀ α : ℝ, ∀ k ∈ Finset.Icc 1 (n / 2 - 1), overlapCoeff α β φ' k = 0 :=
    fun α k hk ↦ h α k (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
  obtain ⟨α, hα⟩ :=
    exists_overlapCoeff_half_n_ne_zero hn_even hn φ' (fun _ ↦ sub_self _) β hvanish
  exact hα (h α (n / 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

/-- If a finite even-power polynomial $\sum_{j=1}^m c_j \epsilon^{2j}$ is $o(\epsilon^{2m})$
as $\epsilon \to 0$, every coefficient $c_k$ ($1 \le k \le m$) vanishes. -/
lemma even_poly_isLittleO_coeff_eq_zero (m : ℕ) (c : ℕ → ℂ)
    (ho : (fun ε : ℝ ↦ ∑ j ∈ Finset.Icc 1 m, c j * (ε : ℂ) ^ (2 * j)) =o[𝓝 (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ (2 * m))) :
    ∀ k ∈ Finset.Icc 1 m, c k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hck
    rw [Finset.mem_Icc] at hk
    have hprev : ∀ j ∈ Finset.Icc 1 m, j < k → c j = 0 := fun j hj hjk ↦ ih j hjk hj
    set d : ℝ := ‖c k‖
    have hd : 0 < d := norm_pos_iff.mpr hck
    set S : ℝ := ∑ j ∈ Finset.Icc (k + 1) m, ‖c j‖
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    set η : ℝ := min 1 (d / (4 * (S + 1)))
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hSη : S * η ≤ d / 4 := by
      have h1 : η ≤ d / (4 * (S + 1)) := min_le_right _ _
      calc S * η ≤ S * (d / (4 * (S + 1))) := by gcongr
        _ = (S / (S + 1)) * (d / 4) := by
          rw [div_mul_div_comm, mul_comm (S + 1) 4, mul_div_assoc']
        _ ≤ 1 * (d / 4) := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
        _ = d / 4 := one_mul _
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (ho.bound (show 0 < d / 4 by positivity))
    set ε : ℝ := min (δ / 2) η
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) hη_pos
    have hε_le_η : ε ≤ η := min_le_right _ _
    have hε_le1 : ε ≤ 1 := hε_le_η.trans hη_le1
    have hbound := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have hpow_rhs : ‖ε ^ (2 * m)‖ ≤ ε ^ (2 * k) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε_pos.le _)]
      exact pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega)
    have hsplit :
        ∑ j ∈ Finset.Icc 1 m, c j * (ε : ℂ) ^ (2 * j) =
          c k * (ε : ℂ) ^ (2 * k) + ∑ j ∈ Finset.Icc (k + 1) m, c j * (ε : ℂ) ^ (2 * j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr hk)]
      congr 1; symm
      refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
      · rw [Finset.mem_Icc] at hj
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hj.2⟩⟩
      · rw [Finset.mem_erase, Finset.mem_Icc] at hj
        have hjlt : j < k := by
          by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hj.2.2⟩)
        rw [hprev j (Finset.mem_Icc.mpr hj.2) hjlt, zero_mul]
    have htail_norm :
        ‖∑ j ∈ Finset.Icc (k + 1) m, c j * (ε : ℂ) ^ (2 * j)‖ ≤ (d / 4) * ε ^ (2 * k) := by
      calc ‖∑ j ∈ Finset.Icc (k + 1) m, c j * (ε : ℂ) ^ (2 * j)‖
          ≤ ∑ j ∈ Finset.Icc (k + 1) m, ‖c j * (ε : ℂ) ^ (2 * j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc (k + 1) m, ‖c j‖ * (η * ε ^ (2 * k)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
            gcongr
            calc ε ^ (2 * j) ≤ ε ^ (2 * k + 1) :=
                  pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega)
              _ = ε * ε ^ (2 * k) := by rw [pow_succ']
              _ ≤ η * ε ^ (2 * k) := by gcongr
        _ = (S * η) * ε ^ (2 * k) := by rw [← Finset.sum_mul]; ring
        _ ≤ (d / 4) * ε ^ (2 * k) := by gcongr
    have hmain_norm : ‖c k * (ε : ℂ) ^ (2 * k)‖ = d * ε ^ (2 * k) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hrev :
        ‖c k * (ε : ℂ) ^ (2 * k)‖ - ‖∑ j ∈ Finset.Icc (k + 1) m, c j * (ε : ℂ) ^ (2 * j)‖ ≤
          ‖∑ j ∈ Finset.Icc 1 m, c j * (ε : ℂ) ^ (2 * j)‖ := by
      rw [hsplit]
      simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (c k * (ε : ℂ) ^ (2 * k))
        (-(∑ j ∈ Finset.Icc (k + 1) m, c j * (ε : ℂ) ^ (2 * j)))
    have hpow_pos : 0 < ε ^ (2 * k) := pow_pos hε_pos _
    nlinarith

/-- No $\alpha$-independent phase sequence $\varphi$ of even length $n \ge 2$ can make
$G(\epsilon) - 1 = o(\epsilon^n)$ as $\epsilon \to 0$ for all $\alpha$. -/
theorem no_phase_seq_asymptotic_vanishes {n : ℕ} (hn_even : Even n) (hn : 2 ≤ n)
    (φ : Fin n → ℝ) (β : ℝ) :
    ¬ (∀ α : ℝ, (fun ε : ℝ ↦ hsOverlap α β ε φ - 1) =o[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ n)) := by
  intro h
  let φ' : Fin n → ℝ := fun j ↦ φ j - φ ⟨0, by omega⟩
  have hn_eq : 2 * (n / 2) = n := by rcases hn_even with ⟨r, rfl⟩; omega
  have hvan : ∀ α : ℝ, ∀ k ∈ Finset.Icc 1 (n / 2), overlapCoeff α β φ' k = 0 := by
    intro α
    have hev :
        (fun ε : ℝ ↦ hsOverlap α β ε φ - 1) =ᶠ[𝓝 (0 : ℝ)]
          fun ε : ℝ ↦
            ∑ k ∈ Finset.Icc 1 (n / 2),
              ((1 / 2 : ℂ) * overlapCoeff α β φ' k) * (ε : ℂ) ^ (2 * k) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
      have hshift : hsOverlap α β ε φ = hsOverlap α β ε φ' := by
        simpa [φ', sub_eq_add_neg] using (hsOverlap_add_const α β ε φ (-φ ⟨0, by omega⟩)).symm
      rw [hshift, hsOverlap_eq_poly α β ε hn_even φ' (fun _ ↦ sub_self _) hε.le,
        Finset.sum_range_succ', overlapCoeff_zero, hsInner_tildeP_n_self]
      have htail :
          ∑ j ∈ Finset.range (n / 2), overlapCoeff α β φ' (j + 1) * (ε : ℂ) ^ (2 * (j + 1)) =
            ∑ k ∈ Finset.Icc 1 (n / 2), overlapCoeff α β φ' k * (ε : ℂ) ^ (2 * k) :=
        Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
          (fun _ _ _ _ heq ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
            by rw [Finset.mem_Icc] at hk; omega⟩)
          (fun _ _ ↦ rfl)
      rw [htail, mul_add, Finset.mul_sum]
      simp only [mul_zero, pow_zero, mul_one, ← mul_assoc]
      rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, add_sub_cancel_right]
    have ho' :
        (fun ε : ℝ ↦
            ∑ k ∈ Finset.Icc 1 (n / 2),
              ((1 / 2 : ℂ) * overlapCoeff α β φ' k) * (ε : ℂ) ^ (2 * k)) =o[𝓝 (0 : ℝ)]
          (fun ε : ℝ ↦ ε ^ (2 * (n / 2))) := by
      rw [hn_eq]; exact hev.symm.trans_isLittleO (h α)
    intro k hk
    have hzero := even_poly_isLittleO_coeff_eq_zero (n / 2)
      (fun j ↦ (1 / 2 : ℂ) * overlapCoeff α β φ' j) ho' k hk
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  exact no_phase_seq_vanishes_through_order_n hn_even hn φ β hvan

/-! ### UR$n$ coefficient cancellation and exact error laws -/

/-- Leading $\epsilon^n$ fidelity-error coefficient
$2\sin^2\!\left(\frac{n\alpha}{2} - \frac{n\varphi_2}{4} + \frac{n\pi}{4}\right)$ for the
UR$n$ phase prescription. -/
def urLeadingCoeff (n : ℕ) (φ₂ α : ℝ) : ℝ :=
  2 * Real.sin ((n : ℝ) * α / 2 - (n : ℝ) * φ₂ / 4 + (n : ℝ) * Real.pi / 4) ^ 2

/-- Unfolding lemma for `urLeadingCoeff`. -/
lemma urLeadingCoeff_def (n : ℕ) (φ₂ α : ℝ) :
    urLeadingCoeff n φ₂ α =
      2 * Real.sin ((n : ℝ) * α / 2 - (n : ℝ) * φ₂ / 4 + (n : ℝ) * Real.pi / 4) ^ 2 := by
  rw [urLeadingCoeff]

/-- Nonnegativity of `urLeadingCoeff`. -/
lemma urLeadingCoeff_nonneg (n : ℕ) (φ₂ α : ℝ) : 0 ≤ urLeadingCoeff n φ₂ α := by
  rw [urLeadingCoeff_def]; positivity

/-- Uniform upper bound `urLeadingCoeff n φ₂ α ≤ 2`. -/
lemma urLeadingCoeff_le_two (n : ℕ) (φ₂ α : ℝ) : urLeadingCoeff n φ₂ α ≤ 2 := by
  rw [urLeadingCoeff_def]
  linarith [Real.sin_sq_le_one ((n : ℝ) * α / 2 - (n : ℝ) * φ₂ / 4 + (n : ℝ) * Real.pi / 4)]

/-- For the UR$n$ phase prescription with even $n \ge 4$, all lower-order overlap coefficients
$a_k$ ($1 \le k \le n / 2 - 1$) vanish for arbitrary $\alpha$, $\beta$, and $\varphi_2$. -/
theorem urPhase_overlapCoeff_eq_zero (α β φ₂ : ℝ) {n : ℕ} (plus : Bool) (hn_even : Even n)
    (hn : 4 ≤ n) :
    ∀ k ∈ Finset.Icc 1 (n / 2 - 1), overlapCoeff α β (urPhase n plus φ₂) k = 0 := by
  refine (overlapCoeff_eq_zero_iff_trace_tildeP α β (urPhase n plus φ₂) (n / 2 - 1)
    (by omega)).mpr fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [hsInner_tildeP_n_self]
  · refine hsInner_tildeP_urPhase_eq_of_fourier α β plus φ₂ hn_even hn (by omega)
      (fourierSum_zero_eq hn_even hn (by omega) plus) fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    have hs_pos : 0 < |2 * (a : ℤ)| := by rw [abs_of_pos (by omega)]; omega
    have hs_lt : |2 * (a : ℤ)| < (n : ℤ) := by
      rcases hn_even with ⟨t, rfl⟩; rw [abs_of_pos (by omega)]; omega
    exact nonzero_signature_identity hn_even hn plus ⟨(a : ℤ), by ring⟩ hs_pos hs_lt

/-- Closed-form cosine evaluation of the endpoint overlap coefficient $a_{n/2}$ for the UR$n$
phase prescription when $n \ge 4$ is even. -/
theorem urPhase_overlapCoeff_half_n (α β φ₂ : ℝ) {n : ℕ} (plus : Bool) (hn_even : Even n)
    (hn : 4 ≤ n) :
    overlapCoeff α β (urPhase n plus φ₂) (n / 2) =
      2 * ((-1 : ℂ) ^ (n / 2) * (Real.cos ((n : ℝ) * α - (n : ℝ) * φ₂ / 2) : ℂ) - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hvanish := urPhase_overlapCoeff_eq_zero α β φ₂ plus hn_even hn
  rw [overlapCoeff_half_n_of_vanish α β hn_even (by omega) (urPhase n plus φ₂)
    (fun _ ↦ urPhase_zero plus φ₂) hvanish]
  obtain ⟨m, hm⟩ := urPhi_mul_four_pi plus hn_even hn
  have harg :
      (n : ℝ) * α + gammaSum (urPhase n plus φ₂) / 2 =
        ((n : ℝ) * α - (n : ℝ) * φ₂ / 2) - (m : ℝ) * (2 * Real.pi) := by
    rw [gammaSum_urPhase plus φ₂ hn_even (by omega), hm]; ring
  rw [harg, Real.cos_sub_int_mul_two_pi]
  ring

/-- Identification of the UR$n$ endpoint overlap coefficient as
$a_{n/2} = -2\,\mathrm{urLeadingCoeff}(n, \varphi_2, \alpha)$. -/
theorem urPhase_overlapCoeff_half_n_eq (α β φ₂ : ℝ) {n : ℕ} (plus : Bool) (hn_even : Even n)
    (hn : 4 ≤ n) :
    overlapCoeff α β (urPhase n plus φ₂) (n / 2) = -2 * (urLeadingCoeff n φ₂ α : ℂ) := by
  rw [urPhase_overlapCoeff_half_n α β φ₂ plus hn_even hn, urLeadingCoeff_def]
  set θ : ℝ := (n : ℝ) * α / 2 - (n : ℝ) * φ₂ / 4 + (n : ℝ) * Real.pi / 4
  have hsin_sq : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
    linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
  have hn_half : 2 * (n / 2) = n := by rcases hn_even with ⟨t, rfl⟩; omega
  have h2θ : 2 * θ = ((n : ℝ) * α - (n : ℝ) * φ₂ / 2) + ((n / 2 : ℕ) : ℝ) * Real.pi := by
    have hcast : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_half
      linarith
    rw [hcast]; dsimp [θ]; ring
  have hid :
      2 * ((-1 : ℝ) ^ (n / 2) * Real.cos ((n : ℝ) * α - (n : ℝ) * φ₂ / 2) - 1) =
        -2 * (2 * Real.sin θ ^ 2) := by
    rw [hsin_sq, h2θ, Real.cos_add_nat_mul_pi]; ring
  exact_mod_cast hid

/-- Exact polynomial identity $G(\epsilon) = 1 - \mathrm{urLeadingCoeff}(n,\varphi_2,\alpha)
\,\epsilon^n$ for the UR$n$ phase prescription when $n \ge 4$ is even and $|\epsilon| \le 1$. -/
theorem hsOverlap_urPhase_eq (α β ε φ₂ : ℝ) {n : ℕ} (plus : Bool) (hn_even : Even n)
    (hn : 4 ≤ n) (hε : |ε| ≤ 1) :
    hsOverlap α β ε (urPhase n plus φ₂) =
      1 - (urLeadingCoeff n φ₂ α : ℂ) * (ε : ℂ) ^ n := by
  have : NeZero n := ⟨by omega⟩
  have hn_eq : 2 * (n / 2) = n := by rcases hn_even with ⟨t, rfl⟩; omega
  rw [hsOverlap_eq_poly α β ε hn_even (urPhase n plus φ₂) (fun _ ↦ urPhase_zero plus φ₂) hε,
    Finset.sum_range_succ, show n / 2 = (n / 2 - 1) + 1 by omega, Finset.sum_range_succ']
  have hmid :
      ∑ j ∈ Finset.range (n / 2 - 1),
          overlapCoeff α β (urPhase n plus φ₂) (j + 1) * (ε : ℂ) ^ (2 * (j + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [urPhase_overlapCoeff_eq_zero α β φ₂ plus hn_even hn (j + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), zero_mul]
  rw [hmid, zero_add, overlapCoeff_zero, hsInner_tildeP_n_self, mul_zero, pow_zero, mul_one,
    show (n / 2 - 1 + 1) = n / 2 by omega, hn_eq,
    urPhase_overlapCoeff_half_n_eq α β φ₂ plus hn_even hn]
  ring

/-- Exact fidelity-error formula $1 - F(\epsilon) = \mathrm{urLeadingCoeff}(n,\varphi_2,\alpha)
\,\epsilon^n$ for the UR$n$ sequence when $n \ge 4$ is even and $|\epsilon| \le 1 / 2$. -/
theorem one_sub_fidelity_urPhase_eq (α β ε φ₂ : ℝ) {n : ℕ} (plus : Bool) (hn_even : Even n)
    (hn : 4 ≤ n) (hε : |ε| ≤ 1 / 2) :
    1 - fidelity α β ε (urPhase n plus φ₂) = urLeadingCoeff n φ₂ α * ε ^ n := by
  rw [fidelity_def, hsOverlap_urPhase_eq α β ε φ₂ plus hn_even hn (by linarith)]
  have hcast :
      (1 : ℂ) - (urLeadingCoeff n φ₂ α : ℂ) * (ε : ℂ) ^ n =
        ((1 - urLeadingCoeff n φ₂ α * ε ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hpow_le : ε ^ n ≤ 1 / 2 := by
    calc ε ^ n = |ε| ^ n := (hn_even.pow_abs ε).symm
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (abs_nonneg ε) hε n
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have hnonneg : 0 ≤ 1 - urLeadingCoeff n φ₂ α * ε ^ n := by
    linarith [mul_le_mul (urLeadingCoeff_le_two n φ₂ α) hpow_le (hn_even.pow_nonneg ε)
      (by norm_num : (0 : ℝ) ≤ 2)]
  rw [abs_of_nonneg hnonneg]
  ring

/-! ### UR$n$ main scaling, generic exact order, and optimality -/

/-- For the UR$n$ sequence with even $n \ge 4$, $G(\epsilon) - 1 = O(\epsilon^n)$ as
$\epsilon \to 0$ for arbitrary $\alpha$, $\beta$, and $\varphi_2$. -/
theorem hsOverlap_urPhase_isBigO (α β φ₂ : ℝ) {n : ℕ} (plus : Bool) (hn_even : Even n)
    (hn : 4 ≤ n) :
    (fun ε : ℝ ↦ hsOverlap α β ε (urPhase n plus φ₂) - 1) =O[𝓝 (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ n) := by
  refine Asymptotics.IsBigO.of_bound (urLeadingCoeff n φ₂ α) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  rw [hsOverlap_urPhase_eq α β ε φ₂ plus hn_even hn hε.le]
  simp only [sub_sub_cancel_left, norm_neg, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (urLeadingCoeff_nonneg n φ₂ α)]
  exact le_rfl

/-- For the UR$n$ sequence with even $n \ge 4$, $1 - F(\epsilon) = O(\epsilon^n)$ as
$\epsilon \to 0$ for arbitrary $\alpha$, $\beta$, and $\varphi_2$. -/
theorem one_sub_fidelity_urPhase_isBigO (α β φ₂ : ℝ) {n : ℕ} (plus : Bool) (hn_even : Even n)
    (hn : 4 ≤ n) :
    (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase n plus φ₂)) =O[𝓝 (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ n) := by
  refine Asymptotics.IsBigO.of_bound (urLeadingCoeff n φ₂ α) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  rw [one_sub_fidelity_urPhase_eq α β ε φ₂ plus hn_even hn hε.le]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (urLeadingCoeff_nonneg n φ₂ α)]
  exact le_rfl

/-- For $n \ge 4$ and any $\varphi_2$, the leading $\epsilon^n$ coefficient does not vanish
identically in $\alpha$. -/
theorem exists_urLeadingCoeff_ne_zero {n : ℕ} (hn : 4 ≤ n) (φ₂ : ℝ) :
    ∃ α : ℝ, urLeadingCoeff n φ₂ α ≠ 0 := by
  refine ⟨φ₂ / 2 - Real.pi / 2 + Real.pi / (n : ℝ), ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [urLeadingCoeff_def,
    show (n : ℝ) * (φ₂ / 2 - Real.pi / 2 + Real.pi / (n : ℝ)) / 2 -
        (n : ℝ) * φ₂ / 4 + (n : ℝ) * Real.pi / 4 = Real.pi / 2 by field_simp; ring,
    Real.sin_pi_div_two]
  norm_num

/-- The nonvanishing locus of `urLeadingCoeff n φ₂` in $\alpha \in \mathbb{R}$ is open. -/
theorem urLeadingCoeff_isOpen_nonzero (n : ℕ) (φ₂ : ℝ) :
    IsOpen {α : ℝ | urLeadingCoeff n φ₂ α ≠ 0} := by
  have hcont : Continuous (fun α : ℝ ↦ urLeadingCoeff n φ₂ α) := by
    simp only [urLeadingCoeff_def]; fun_prop
  exact (isClosed_eq hcont continuous_const).isOpen_compl

/-- For $n \ge 4$, the nonvanishing locus of `urLeadingCoeff n φ₂` in $\alpha \in \mathbb{R}$ is
dense in $\mathbb{R}$. -/
theorem urLeadingCoeff_dense_nonzero {n : ℕ} (hn : 4 ≤ n) (φ₂ : ℝ) :
    Dense {α : ℝ | urLeadingCoeff n φ₂ α ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨α₀, hα₀⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hU α₀ hα₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set η : ℝ := min (δ / 2) (Real.pi / (2 * (n : ℝ)))
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by positivity)
  by_cases h0 : urLeadingCoeff n φ₂ α₀ ≠ 0
  · exact ⟨α₀, hα₀, h0⟩
  · have hmem : α₀ + η ∈ U := hδ (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    refine ⟨α₀ + η, hmem, fun h1 ↦ ?_⟩
    rw [not_not, urLeadingCoeff_def] at h0
    rw [urLeadingCoeff_def] at h1
    have hsin0 :
        Real.sin ((n : ℝ) * α₀ / 2 - (n : ℝ) * φ₂ / 4 + (n : ℝ) * Real.pi / 4) = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    have hsin1 :
        Real.sin ((n : ℝ) * (α₀ + η) / 2 - (n : ℝ) * φ₂ / 4 + (n : ℝ) * Real.pi / 4) = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    obtain ⟨k₀, hk₀⟩ := Real.sin_eq_zero_iff.mp hsin0
    obtain ⟨k₁, hk₁⟩ := Real.sin_eq_zero_iff.mp hsin1
    have hdiff : ((k₁ - k₀ : ℤ) : ℝ) * Real.pi = (n : ℝ) * η / 2 := by push_cast; linarith
    have hlo : 0 < ((k₁ - k₀ : ℤ) : ℝ) * Real.pi := by rw [hdiff]; positivity
    have hhi : ((k₁ - k₀ : ℤ) : ℝ) * Real.pi < Real.pi := by
      rw [hdiff]
      have hη_le : η ≤ Real.pi / (2 * (n : ℝ)) := min_le_right _ _
      calc (n : ℝ) * η / 2 ≤ (n : ℝ) * (Real.pi / (2 * (n : ℝ))) / 2 := by gcongr
        _ = Real.pi / 4 := by field_simp; ring
        _ < Real.pi := by linarith [Real.pi_pos]
    have hlt0 : (0 : ℤ) < k₁ - k₀ :=
      by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < ((k₁ - k₀ : ℤ) : ℝ))
    have hlt1 : k₁ - k₀ < 1 :=
      by exact_mod_cast (by nlinarith [Real.pi_pos] : ((k₁ - k₀ : ℤ) : ℝ) < 1)
    omega

/-- Whenever `urLeadingCoeff n φ₂ α ≠ 0` (which holds on an open dense set of $\alpha$), the
UR$n$ fidelity error satisfies $1 - F(\epsilon) = \Theta(\epsilon^n)$ as $\epsilon \to 0$. -/
theorem one_sub_fidelity_urPhase_isTheta (α β φ₂ : ℝ) {n : ℕ} (plus : Bool) (hn_even : Even n)
    (hn : 4 ≤ n) (hcoeff : urLeadingCoeff n φ₂ α ≠ 0) :
    (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase n plus φ₂)) =Θ[𝓝 (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ n) := by
  have hev :
      (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase n plus φ₂)) =ᶠ[𝓝 (0 : ℝ)]
        fun ε : ℝ ↦ urLeadingCoeff n φ₂ α * ε ^ n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    exact one_sub_fidelity_urPhase_eq α β ε φ₂ plus hn_even hn hε.le
  exact hev.trans_isTheta ((isTheta_const_mul_left hcoeff).mpr isTheta_rfl)

/-- Main UR$n$ error-scaling, generic exact-order, and optimality result for even $n \ge 4$ and
either UR sign choice. -/
theorem ur_error_scaling_main {n : ℕ} (hn_even : Even n) (hn : 4 ≤ n) (plus : Bool) (φ₂ : ℝ) :
    (∀ α β : ℝ,
      (fun ε : ℝ ↦ hsOverlap α β ε (urPhase n plus φ₂) - 1) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ n) ∧
      (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase n plus φ₂)) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ n) ∧
      (∀ k ∈ Finset.Icc 1 (n / 2 - 1), overlapCoeff α β (urPhase n plus φ₂) k = 0)) ∧
    ((∃ α : ℝ, urLeadingCoeff n φ₂ α ≠ 0) ∧
      IsOpen {α : ℝ | urLeadingCoeff n φ₂ α ≠ 0} ∧
      Dense {α : ℝ | urLeadingCoeff n φ₂ α ≠ 0} ∧
      (∀ α β : ℝ, urLeadingCoeff n φ₂ α ≠ 0 →
        (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase n plus φ₂)) =Θ[𝓝 (0 : ℝ)]
          (fun ε : ℝ ↦ ε ^ n))) ∧
    (∀ (φ : Fin n → ℝ) (β : ℝ),
      ¬ (∀ α : ℝ, (fun ε : ℝ ↦ hsOverlap α β ε φ - 1) =o[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ n))) :=
  ⟨fun α β ↦ ⟨hsOverlap_urPhase_isBigO α β φ₂ plus hn_even hn,
      one_sub_fidelity_urPhase_isBigO α β φ₂ plus hn_even hn,
      urPhase_overlapCoeff_eq_zero α β φ₂ plus hn_even hn⟩,
    ⟨exists_urLeadingCoeff_ne_zero hn φ₂, urLeadingCoeff_isOpen_nonzero n φ₂,
      urLeadingCoeff_dense_nonzero hn φ₂, fun α β hcoeff ↦
        one_sub_fidelity_urPhase_isTheta α β φ₂ plus hn_even hn hcoeff⟩,
    fun φ β ↦ no_phase_seq_asymptotic_vanishes hn_even (by omega) φ β⟩

/-! ### Concrete UR4, UR6, and UR10 instantiations -/

/-- Concrete UR4 error scaling for both sign choices (`plus = true` and `plus = false`). -/
theorem ur4_error_scaling (plus : Bool) (φ₂ : ℝ) :
    (∀ α β : ℝ,
      (fun ε : ℝ ↦ hsOverlap α β ε (urPhase 4 plus φ₂) - 1) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 4) ∧
      (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase 4 plus φ₂)) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 4) ∧
      overlapCoeff α β (urPhase 4 plus φ₂) 1 = 0 ∧
      (∀ ε : ℝ, |ε| ≤ 1 / 2 →
        1 - fidelity α β ε (urPhase 4 plus φ₂) = urLeadingCoeff 4 φ₂ α * ε ^ 4)) ∧
    (∀ α β : ℝ, urLeadingCoeff 4 φ₂ α ≠ 0 →
      (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase 4 plus φ₂)) =Θ[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 4)) ∧
    (∀ (φ : Fin 4 → ℝ) (β : ℝ),
      ¬ (∀ α : ℝ, (fun ε : ℝ ↦ hsOverlap α β ε φ - 1) =o[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 4))) := by
  have hmain := ur_error_scaling_main (n := 4) (by decide) (by omega) plus φ₂
  refine ⟨fun α β ↦ ⟨(hmain.1 α β).1, (hmain.1 α β).2.1,
      (hmain.1 α β).2.2 1 (by decide),
      fun ε hε ↦ one_sub_fidelity_urPhase_eq α β ε φ₂ plus (by decide) (by omega) hε⟩,
    hmain.2.1.2.2.2, hmain.2.2⟩

/-- Concrete UR6 error scaling for both sign choices (`plus = true` and `plus = false`). -/
theorem ur6_error_scaling (plus : Bool) (φ₂ : ℝ) :
    (∀ α β : ℝ,
      (fun ε : ℝ ↦ hsOverlap α β ε (urPhase 6 plus φ₂) - 1) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 6) ∧
      (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase 6 plus φ₂)) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 6) ∧
      overlapCoeff α β (urPhase 6 plus φ₂) 1 = 0 ∧
      overlapCoeff α β (urPhase 6 plus φ₂) 2 = 0 ∧
      (∀ ε : ℝ, |ε| ≤ 1 / 2 →
        1 - fidelity α β ε (urPhase 6 plus φ₂) = urLeadingCoeff 6 φ₂ α * ε ^ 6)) ∧
    (∀ α β : ℝ, urLeadingCoeff 6 φ₂ α ≠ 0 →
      (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase 6 plus φ₂)) =Θ[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 6)) ∧
    (∀ (φ : Fin 6 → ℝ) (β : ℝ),
      ¬ (∀ α : ℝ, (fun ε : ℝ ↦ hsOverlap α β ε φ - 1) =o[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 6))) := by
  have hmain := ur_error_scaling_main (n := 6) (by decide) (by omega) plus φ₂
  refine ⟨fun α β ↦ ⟨(hmain.1 α β).1, (hmain.1 α β).2.1,
      (hmain.1 α β).2.2 1 (by decide), (hmain.1 α β).2.2 2 (by decide),
      fun ε hε ↦ one_sub_fidelity_urPhase_eq α β ε φ₂ plus (by decide) (by omega) hε⟩,
    hmain.2.1.2.2.2, hmain.2.2⟩

/-- Concrete UR10 error scaling for both sign choices (`plus = true` and `plus = false`). -/
theorem ur10_error_scaling (plus : Bool) (φ₂ : ℝ) :
    (∀ α β : ℝ,
      (fun ε : ℝ ↦ hsOverlap α β ε (urPhase 10 plus φ₂) - 1) =O[𝓝 (0 : ℝ)]
        (fun ε : ℝ ↦ ε ^ 10) ∧
      (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase 10 plus φ₂)) =O[𝓝 (0 : ℝ)]
        (fun ε : ℝ ↦ ε ^ 10) ∧
      (∀ k ∈ Finset.Icc 1 4, overlapCoeff α β (urPhase 10 plus φ₂) k = 0) ∧
      (∀ ε : ℝ, |ε| ≤ 1 / 2 →
        1 - fidelity α β ε (urPhase 10 plus φ₂) = urLeadingCoeff 10 φ₂ α * ε ^ 10)) ∧
    (∀ α β : ℝ, urLeadingCoeff 10 φ₂ α ≠ 0 →
      (fun ε : ℝ ↦ 1 - fidelity α β ε (urPhase 10 plus φ₂)) =Θ[𝓝 (0 : ℝ)]
        (fun ε : ℝ ↦ ε ^ 10)) ∧
    (∀ (φ : Fin 10 → ℝ) (β : ℝ),
      ¬ (∀ α : ℝ, (fun ε : ℝ ↦ hsOverlap α β ε φ - 1) =o[𝓝 (0 : ℝ)]
        (fun ε : ℝ ↦ ε ^ 10))) := by
  have hmain := ur_error_scaling_main (n := 10) (by decide) (by omega) plus φ₂
  refine ⟨fun α β ↦ ⟨(hmain.1 α β).1, (hmain.1 α β).2.1, (hmain.1 α β).2.2,
      fun ε hε ↦ one_sub_fidelity_urPhase_eq α β ε φ₂ plus (by decide) (by omega) hε⟩,
    hmain.2.1.2.2.2, hmain.2.2⟩

/-- Concrete exact-order $\Theta(\epsilon^4)$ example for UR4 at $\alpha = \pi/8$,
$\varphi_2 = 0$. -/
theorem ur4_isTheta_pi_div_eight (β : ℝ) (plus : Bool) :
    (fun ε : ℝ ↦ 1 - fidelity (Real.pi / 8) β ε (urPhase 4 plus 0)) =Θ[𝓝 (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ 4) := by
  have hcoeff : urLeadingCoeff 4 0 (Real.pi / 8) ≠ 0 := by
    rw [urLeadingCoeff_def]
    push_cast
    rw [show (4 : ℝ) * (Real.pi / 8) / 2 - (4 : ℝ) * 0 / 4 + (4 : ℝ) * Real.pi / 4 =
        Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, neg_sq, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact one_sub_fidelity_urPhase_isTheta (Real.pi / 8) β 0 plus (by decide) (by omega) hcoeff

/-- Concrete exact-order $\Theta(\epsilon^6)$ example for UR6 at $\alpha = 0$, $\varphi_2 = 0$. -/
theorem ur6_isTheta_zero (β : ℝ) (plus : Bool) :
    (fun ε : ℝ ↦ 1 - fidelity 0 β ε (urPhase 6 plus 0)) =Θ[𝓝 (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ 6) := by
  have hcoeff : urLeadingCoeff 6 0 0 ≠ 0 := by
    rw [urLeadingCoeff_def]
    push_cast
    rw [show (6 : ℝ) * 0 / 2 - (6 : ℝ) * 0 / 4 + (6 : ℝ) * Real.pi / 4 =
        Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, neg_sq, Real.sin_pi_div_two]
    norm_num
  exact one_sub_fidelity_urPhase_isTheta 0 β 0 plus (by decide) (by omega) hcoeff

/-- Concrete exact-order $\Theta(\epsilon^{10})$ example for UR10 at $\alpha = 0$,
$\varphi_2 = 0$. -/
theorem ur10_isTheta_zero (β : ℝ) (plus : Bool) :
    (fun ε : ℝ ↦ 1 - fidelity 0 β ε (urPhase 10 plus 0)) =Θ[𝓝 (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ 10) := by
  have hcoeff : urLeadingCoeff 10 0 0 ≠ 0 := by
    rw [urLeadingCoeff_def]
    push_cast
    rw [show (10 : ℝ) * 0 / 2 - (10 : ℝ) * 0 / 4 + (10 : ℝ) * Real.pi / 4 =
        Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi_div_two]
    norm_num
  exact one_sub_fidelity_urPhase_isTheta 0 β 0 plus (by decide) (by omega) hcoeff

end

end

end Papers.arxiv_2604_25807
