module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.SemiDual
import Mathlib.Topology.MetricSpace.Basic

/-!
# Raw Fixed-Reference Center and Canonical Affine Recentering

Proves the raw fixed-reference minimizer, its closed-form minimum value, and its high- and
low-temperature asymptotics (`prop:raw-center`), together with
uniqueness of affine tangent recentering up to the simplex gauge (`prop:canonical`), for
`arXiv:2610.30144`.

## Main declarations

* `Papers.arxiv_2610_30144.rawCenterPlan_isMinOn_colConstraint` and
  `Papers.arxiv_2610_30144.rawCenter_isMinOn_simplex`: raw fixed-reference center optimality and
  uniqueness (`prop:raw-center`).
* `Papers.arxiv_2610_30144.eotValue_rawCenter_eq`: closed-form raw minimum value.
* `Papers.arxiv_2610_30144.tendsto_rawCenter_atTop` and
  `Papers.arxiv_2610_30144.l1Norm_rawCenter_sub_le`: high- and low-temperature limits of
  $q_\gamma^\circ(p)$ (`prop:raw-center`).
* `Papers.arxiv_2610_30144.affineCorrectedDiv` and
  `Papers.arxiv_2610_30144.prop_canonical`: uniqueness of affine tangent centering up to
  $\mathrm{span}\{\mathbf{1}\}$ (`prop:canonical`).

## Source correspondence

* `main.tex`.
* `appendix.tex`.

## Formalization Notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_30144

section ScalarEntropyHelpers

lemma neZero_of_mem_simplex {m : ℕ} {p : Fin m → ℝ} (hp : p ∈ simplex m) : NeZero m :=
  ⟨by
    rintro rfl
    have h1 := (mem_simplex_iff.1 hp).2
    simp at h1⟩

/-- Strict convexity tangent bound for $x \mapsto x \log x - x$ on $[0, \infty)$:
for $x \ge 0$ and $y > 0$, $y \log y - y + (\log y)(x - y) \le x \log x - x$. -/
lemma mul_log_sub_tangent_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * Real.log y - y + Real.log y * (x - y) ≤ x * Real.log x - x := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp only [zero_mul, Real.log_zero, sub_zero, zero_sub]
    linarith [hy]
  · have hlog : Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy hx0)
    have hmul : x * Real.log (y / x) ≤ y - x := by
      have h1 := mul_le_mul_of_nonneg_left hlog hx0.le
      have h2 : x * (y / x - 1) = y - x := by field_simp [hx0.ne']
      linarith
    rw [Real.log_div hy.ne' hx0.ne'] at hmul
    linarith

lemma mul_log_sub_tangent_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * Real.log y - y + Real.log y * (x - y) = x * Real.log x - x ↔ x = y := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hx with rfl | hx0
    · simp only [zero_mul, Real.log_zero, sub_zero, zero_sub] at heq
      linarith
    · by_contra hne
      have hdiv_ne : y / x ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hx0.ne').mp h1).symm
      have hlog_lt : Real.log (y / x) < y / x - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hy hx0) hdiv_ne
      have hmul : x * Real.log (y / x) < y - x := by
        have h1 := mul_lt_mul_of_pos_left hlog_lt hx0
        have h2 : x * (y / x - 1) = y - x := by field_simp [hx0.ne']
        linarith
      rw [Real.log_div hy.ne' hx0.ne'] at hmul
      linarith
  · rintro rfl
    ring

/-- Elementary rational-quadratic lower bound for $u \log u - u + 1$ on $[0, \infty)$ used to
establish Pinsker's inequality via Cauchy–Schwarz:
$3 (u - 1)^2 \le (4 + 2 u)(u \log u - u + 1)$ for all $u \ge 0$. -/
lemma three_sq_le_four_add_two_mul_kl {u : ℝ} (hu : 0 ≤ u) :
    3 * (u - 1) ^ 2 ≤ (4 + 2 * u) * (u * Real.log u - u + 1) := by
  rcases eq_or_lt_of_le hu with rfl | hu0
  · norm_num
  · set g : ℝ → ℝ := fun t ↦ (4 + 2 * t) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
    suffices hnonneg : 0 ≤ g u by
      dsimp only [g] at hnonneg
      linarith
    set g' : ℝ → ℝ := fun t ↦ 2 * (t * Real.log t - t + 1) + (4 + 2 * t) * Real.log t - 6 * (t - 1)
    have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt g (g' t) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 4 + 2 * s) 2 t := by
        have h := (hasDerivAt_const t (4 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
        exact h.congr_deriv (by norm_num)
      have hd2 : HasDerivAt (fun s : ℝ ↦ s * Real.log s - s + 1) (Real.log t) t := by
        have hml := Real.hasDerivAt_mul_log ht.ne'
        have h := (hml.sub (hasDerivAt_id t)).add_const (1 : ℝ)
        exact h.congr_deriv (by ring)
      have hd3 : HasDerivAt (fun s : ℝ ↦ 3 * (s - 1) ^ 2) (6 * (t - 1)) t := by
        have hsq := ((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2
        have h := hsq.const_mul 3
        refine h.congr_deriv ?_
        simp only [Nat.cast_ofNat, id_eq, Nat.add_one_sub_one, pow_one, mul_one]
        ring
      have htot := (hd1.mul hd2).sub hd3
      refine htot.congr_deriv ?_
      dsimp only [g']
    have hderiv2 (t : ℝ) (ht : 0 < t) : HasDerivAt g' (4 * Real.log t + 4 / t - 4) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * (s * Real.log s - s + 1)) (2 * Real.log t) t := by
        have hml := Real.hasDerivAt_mul_log ht.ne'
        have h := ((hml.sub (hasDerivAt_id t)).add_const (1 : ℝ)).const_mul 2
        exact h.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (4 + 2 * s) * Real.log s)
          (2 * Real.log t + (4 + 2 * t) * t⁻¹) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ 4 + 2 * s) 2 t := by
          have h := (hasDerivAt_const t (4 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
          exact h.congr_deriv (by norm_num)
        exact ha.mul (Real.hasDerivAt_log ht.ne')
      have hd3 : HasDerivAt (fun s : ℝ ↦ 6 * (s - 1)) 6 t := by
        have h := ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul 6
        exact h.congr_deriv (by norm_num)
      have htot := (hd1.add hd2).sub hd3
      refine htot.congr_deriv ?_
      field_simp [ht.ne']
      ring
    have hg'_pos {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) : 0 < 4 * Real.log t + 4 / t - 4 := by
      have hinv_ne : t⁻¹ ≠ 1 := fun h1 ↦ hne (inv_eq_one.mp h1)
      have hlog : Real.log t⁻¹ < t⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (inv_pos.mpr ht) hinv_ne
      rw [Real.log_inv, ← one_div] at hlog
      have h4 : 4 * (-Real.log t) < 4 * (1 / t - 1) := by linarith
      have hdiv : 4 * (1 / t) = 4 / t := by ring
      linarith
    have hg'_mono_left : StrictMonoOn g' (Set.Ioc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) ?_ ?_
      · intro t ht
        exact (hderiv2 t ht.1).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        rw [(hderiv2 t ht.1).deriv]
        exact hg'_pos ht.1 ht.2.ne
    have hg'_mono_right : StrictMonoOn g' (Set.Ici 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
      · intro t ht
        exact (hderiv2 t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv2 t (lt_trans zero_lt_one ht)).deriv]
        exact hg'_pos (lt_trans zero_lt_one ht) (ne_of_gt ht)
    have hg'1 : g' 1 = 0 := by simp [g']
    have hg1 : g 1 = 0 := by simp [g]
    rcases lt_trichotomy u 1 with hlt | rfl | hgt
    · have hanti : AntitoneOn g (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · intro t ht
          exact (hderiv t ht.1).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          exact (hderiv t ht.1).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          rw [(hderiv t ht.1).deriv]
          have hlt' : g' t < g' 1 :=
            hg'_mono_left ⟨ht.1, ht.2.le⟩ ⟨zero_lt_one, le_rfl⟩ ht.2
          linarith
      have hge := hanti ⟨hu0, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt.le
      linarith
    · simp [hg1]
    · have hmono : MonotoneOn g (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · intro t ht
          exact (hderiv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          exact (hderiv t (lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hderiv t (lt_trans zero_lt_one ht)).deriv]
          have hgt' : g' 1 < g' t := hg'_mono_right le_rfl ht.le ht
          linarith
      have hge := hmono (by norm_num) hgt.le hgt.le
      linarith

end ScalarEntropyHelpers

section RawCenter

variable {m : ℕ}

private lemma rawCenter_col_tangent_le [NeZero m] {p : Fin m → ℝ}
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP0 : ∀ j i, 0 ≤ P j i)
    {i : Fin m} (hpi : 0 < p i) (k : Fin m) :
    C k i * rawCenterPlan C γ p k i +
      γ * (rawCenterPlan C γ p k i * Real.log (rawCenterPlan C γ p k i) -
        rawCenterPlan C γ p k i) +
      γ * (Real.log (p i) - Real.log (gibbsColSum C γ i)) *
        (P k i - rawCenterPlan C γ p k i) ≤
    C k i * P k i + γ * (P k i * Real.log (P k i) - P k i) := by
  set Z := gibbsColSum C γ i
  have hZ : 0 < Z := gibbsColSum_pos C γ i
  set y := rawCenterPlan C γ p k i
  have hy : 0 < y := by
    dsimp only [y]
    rw [rawCenterPlan_apply]
    exact mul_pos hpi (div_pos (gibbsKernel_pos C γ k i) hZ)
  have htan := mul_log_sub_tangent_le (hP0 k i) hy
  have hlogy : Real.log y = Real.log (p i) + (-C k i / γ - Real.log Z) := by
    dsimp only [y]
    rw [rawCenterPlan_apply, gibbsKernel_apply,
      Real.log_mul hpi.ne' (div_pos (Real.exp_pos _) hZ).ne',
      Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left htan hγ.le
  have hlin : C k i * y + γ * (y * Real.log y - y) +
      γ * (Real.log (p i) - Real.log Z) * (P k i - y) =
      C k i * P k i + γ * (y * Real.log y - y + Real.log y * (P k i - y)) := by
    rw [hlogy]
    field_simp [hγ.ne']
    ring
  linarith

/-- Column-constrained minimization (`prop:raw-center`): `rawCenterPlan C γ p` uniquely minimizes
`eotObjective C γ` over all nonnegative couplings with second marginal `p`. -/
theorem rawCenterPlan_isMinOn_colConstraint {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP0 : ∀ j i, 0 ≤ P j i) (hPc : ∀ i, ∑ j, P j i = p i) :
    eotObjective C γ (rawCenterPlan C γ p) ≤ eotObjective C γ P ∧
      (eotObjective C γ (rawCenterPlan C γ p) = eotObjective C γ P ↔
        P = rawCenterPlan C γ p) := by
  have : NeZero m := neZero_of_mem_simplex hp
  obtain ⟨hp0, _⟩ := mem_simplex_iff.1 hp
  have hcol_le (i : Fin m) :
      (∑ j, (C j i * rawCenterPlan C γ p j i +
        γ * (rawCenterPlan C γ p j i * Real.log (rawCenterPlan C γ p j i) -
          rawCenterPlan C γ p j i))) ≤
      (∑ j, (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i))) := by
    rcases eq_or_lt_of_le (hp0 i) with hpi0 | hpi
    · have hPi0 (j : Fin m) : P j i = 0 := by
        have hsum0 : ∑ j, P j i = 0 := hPc i ▸ hpi0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hP0 k i).1 hsum0 j (Finset.mem_univ j)
      simp [rawCenterPlan_apply, ← hpi0, hPi0]
    · set Z := gibbsColSum C γ i
      have hZ : 0 < Z := gibbsColSum_pos C γ i
      have hrow_sum : ∑ j, rawCenterPlan C γ p j i = p i := by
        simp only [rawCenterPlan_apply, ← Finset.mul_sum, ← Finset.sum_div, ← gibbsColSum_def]
        rw [div_self hZ.ne', mul_one]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        rawCenter_col_tangent_le C hγ hP0 hpi j
      have hzero :
          ∑ j, γ * (Real.log (p i) - Real.log Z) * (P j i - rawCenterPlan C γ p j i) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hPc i, hrow_sum, sub_self, mul_zero]
      rw [Finset.sum_add_distrib, hzero, add_zero] at hsum
      exact hsum
  have hle : eotObjective C γ (rawCenterPlan C γ p) ≤ eotObjective C γ P := by
    rw [eotObjective_def, eotObjective_def, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ ↦ hcol_le i
  refine ⟨hle, ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩⟩
  rw [eotObjective_def, eotObjective_def, Finset.sum_comm] at heq
  conv_rhs at heq => rw [Finset.sum_comm]
  have hcol_eq := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hcol_le i)).1 heq
  ext j i
  rcases eq_or_lt_of_le (hp0 i) with hpi0 | hpi
  · have hPi0 : P j i = 0 := by
      have hsum0 : ∑ k, P k i = 0 := hPc i ▸ hpi0.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hP0 k i).1 hsum0 j (Finset.mem_univ j)
    simp [rawCenterPlan_apply, ← hpi0, hPi0]
  · set Z := gibbsColSum C γ i
    have hZ : 0 < Z := gibbsColSum_pos C γ i
    have hrow_sum : ∑ k, rawCenterPlan C γ p k i = p i := by
      simp only [rawCenterPlan_apply, ← Finset.mul_sum, ← Finset.sum_div, ← gibbsColSum_def]
      rw [div_self hZ.ne', mul_one]
    have hci := hcol_eq i (Finset.mem_univ i)
    have hzero :
        ∑ k, γ * (Real.log (p i) - Real.log Z) * (P k i - rawCenterPlan C γ p k i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hPc i, hrow_sum, sub_self, mul_zero]
    have hsum_eq :
        (∑ k, (C k i * rawCenterPlan C γ p k i +
          γ * (rawCenterPlan C γ p k i * Real.log (rawCenterPlan C γ p k i) -
            rawCenterPlan C γ p k i) +
          γ * (Real.log (p i) - Real.log Z) * (P k i - rawCenterPlan C γ p k i))) =
        ∑ k, (C k i * P k i + γ * (P k i * Real.log (P k i) - P k i)) := by
      rw [Finset.sum_add_distrib, hzero, add_zero]
      exact hci
    have hj_eq := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
      rawCenter_col_tangent_le C hγ hP0 hpi k).1 hsum_eq j (Finset.mem_univ j)
    set y := rawCenterPlan C γ p j i
    have hy : 0 < y := by
      dsimp only [y]
      rw [rawCenterPlan_apply]
      exact mul_pos hpi (div_pos (gibbsKernel_pos C γ j i) hZ)
    have hlogy : Real.log y = Real.log (p i) + (-C j i / γ - Real.log Z) := by
      dsimp only [y]
      rw [rawCenterPlan_apply, gibbsKernel_apply,
        Real.log_mul hpi.ne' (div_pos (Real.exp_pos _) hZ).ne',
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    have htan_eq :
        y * Real.log y - y + Real.log y * (P j i - y) = P j i * Real.log (P j i) - P j i := by
      have hlin : C j i * y + γ * (y * Real.log y - y) +
          γ * (Real.log (p i) - Real.log Z) * (P j i - y) =
          C j i * P j i + γ * (y * Real.log y - y + Real.log y * (P j i - y)) := by
        rw [hlogy]
        field_simp [hγ.ne']
        ring
      rw [hlin] at hj_eq
      exact mul_left_cancel₀ hγ.ne' (by linarith)
    exact (mul_log_sub_tangent_eq_iff (hP0 j i) hy).1 htan_eq

/-- Closed-form minimum value at the raw fixed-reference center. -/
theorem eotValue_rawCenter_eq {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    eotValue C γ (rawCenter C γ p) p =
      γ * ∑ i, p i * (Real.log (p i) - 1 - Real.log (gibbsColSum C γ i)) := by
  have : NeZero m := neZero_of_mem_simplex hp
  obtain ⟨hp0, _⟩ := mem_simplex_iff.1 hp
  have hq0 := rawCenter_mem_simplex C γ hp
  rw [eotValue_eq_eotObjective_optimalPlan hq0 hp C γ]
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq0 hp C γ)
  obtain ⟨_, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  have hmin1 := (rawCenterPlan_isMinOn_colConstraint hp C hγ hP0 hPc).1
  have hmin2 := optimalPlan_isMinOn hq0 hp C γ
    (rawCenterPlan_mem_transportPolytope (C := C) (γ := γ) hp)
  have heq : eotObjective C γ (optimalPlan C γ (rawCenter C γ p) p) =
      eotObjective C γ (rawCenterPlan C γ p) := le_antisymm hmin2 hmin1
  rw [heq, eotObjective_def, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hp0 i) with hpi0 | hpi
  · simp [rawCenterPlan_apply, ← hpi0]
  · set Z := gibbsColSum C γ i
    have hZ : 0 < Z := gibbsColSum_pos C γ i
    have hrow_sum : ∑ j, rawCenterPlan C γ p j i = p i := by
      simp only [rawCenterPlan_apply, ← Finset.mul_sum, ← Finset.sum_div, ← gibbsColSum_def]
      rw [div_self hZ.ne', mul_one]
    have hterm (j : Fin m) :
        C j i * rawCenterPlan C γ p j i +
          γ * (rawCenterPlan C γ p j i * Real.log (rawCenterPlan C γ p j i) -
            rawCenterPlan C γ p j i) =
          γ * (Real.log (p i) - 1 - Real.log Z) * rawCenterPlan C γ p j i := by
      set y := rawCenterPlan C γ p j i
      have hlogy : Real.log y = Real.log (p i) + (-C j i / γ - Real.log Z) := by
        dsimp only [y]
        rw [rawCenterPlan_apply, gibbsKernel_apply,
          Real.log_mul hpi.ne' (div_pos (Real.exp_pos _) hZ).ne',
          Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      rw [hlogy]
      field_simp [hγ.ne']
      ring
    simp_rw [hterm, ← Finset.mul_sum, hrow_sum]
    ring

/-- Proposition `prop:raw-center` (minimizer characterization): $q_\gamma^\circ(p)$ uniquely
minimizes $q \mapsto T_\gamma(q, p)$ over $\Delta_m$. -/
theorem rawCenter_isMinOn_simplex {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {q : Fin m → ℝ} (hq : q ∈ simplex m) :
    eotValue C γ (rawCenter C γ p) p ≤ eotValue C γ q p ∧
      (eotValue C γ (rawCenter C γ p) p = eotValue C γ q p ↔ q = rawCenter C γ p) := by
  have : NeZero m := neZero_of_mem_simplex hp
  have hq0 := rawCenter_mem_simplex C γ hp
  rw [eotValue_eq_eotObjective_optimalPlan hq0 hp C γ,
    eotValue_eq_eotObjective_optimalPlan hq hp C γ]
  have hopt_eq : optimalPlan C γ (rawCenter C γ p) p = rawCenterPlan C γ p := by
    obtain ⟨hP0, hPm⟩ :=
      Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq0 hp C γ)
    obtain ⟨_, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
    have h1 := (rawCenterPlan_isMinOn_colConstraint hp C hγ hP0 hPc).1
    have h2 := optimalPlan_isMinOn hq0 hp C γ
      (rawCenterPlan_mem_transportPolytope (C := C) (γ := γ) hp)
    exact ((rawCenterPlan_isMinOn_colConstraint hp C hγ hP0 hPc).2).1 (le_antisymm h1 h2)
  rw [hopt_eq]
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq hp C γ)
  obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  obtain ⟨hle, heq_iff⟩ := rawCenterPlan_isMinOn_colConstraint hp C hγ hP0 hPc
  refine ⟨hle, ⟨fun heq ↦ ?_, by rintro rfl; rw [hopt_eq]⟩⟩
  have hP_eq := heq_iff.1 heq
  ext j
  rw [← hPr j, hP_eq]
  simp only [rawCenter_def, rawCenterPlan_apply]

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {f : α → ℝ → ℝ} {a : α → ℝ}
    (hf : ∀ x, Filter.Tendsto (f x) Filter.atTop (𝓝 (a x))) :
    Filter.Tendsto (fun t ↦ ∑ x, f x t) Filter.atTop (𝓝 (∑ x, a x)) := by
  classical
  suffices ∀ s : Finset α,
      Filter.Tendsto (fun t ↦ ∑ x ∈ s, f x t) Filter.atTop (𝓝 (∑ x ∈ s, a x)) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simpa [Finset.sum_insert hx] using (hf x).add ih

/-- Proposition `prop:raw-center` (high-temperature limit): $q_\gamma^\circ(p) \to m^{-1}\mathbf{1}$
as $\gamma \to \infty$. -/
theorem tendsto_rawCenter_atTop [NeZero m] {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) :
    Filter.Tendsto (fun γ ↦ rawCenter C γ p) Filter.atTop (𝓝 (uniformVec m)) := by
  obtain ⟨_, hp1⟩ := mem_simplex_iff.1 hp
  rw [tendsto_pi_nhds]
  intro j
  have hk_tendsto (k i : Fin m) :
      Filter.Tendsto (fun γ ↦ gibbsKernel C γ k i) Filter.atTop (𝓝 1) := by
    have hdiv : Filter.Tendsto (fun γ : ℝ ↦ -C k i / γ) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa [gibbsKernel_apply] using hdiv.rexp
  have hZ_tendsto (i : Fin m) :
      Filter.Tendsto (fun γ ↦ gibbsColSum C γ i) Filter.atTop (𝓝 (m : ℝ)) := by
    have hsum := tendsto_sum_univ fun k ↦ hk_tendsto k i
    simpa [gibbsColSum_def] using hsum
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hterm (i : Fin m) :
      Filter.Tendsto (fun γ ↦ p i * (gibbsKernel C γ j i / gibbsColSum C γ i))
        Filter.atTop (𝓝 (p i * (1 / (m : ℝ)))) :=
    tendsto_const_nhds.mul ((hk_tendsto j i).div (hZ_tendsto i) hm_ne)
  have hsum := tendsto_sum_univ hterm
  have hlim : ∑ i : Fin m, p i * (1 / (m : ℝ)) = uniformVec m j := by
    rw [one_div, ← Finset.sum_mul, hp1, one_mul, uniformVec_apply]
  rw [hlim] at hsum
  simpa only [rawCenter_def] using hsum

/-- Proposition `prop:raw-center` (low-temperature concentration bound): if $C_{ii} = 0$ and
$C_{ji} \ge \Delta_C$ for $j \ne i$, then
$\|q_\gamma^\circ(p) - p\|_1 \le 2(m - 1) e^{-\Delta_C / \gamma}$. -/
theorem l1Norm_rawCenter_sub_le {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (Δ_C : ℝ)
    (hdiag : ∀ i, C i i = 0) (hoff : ∀ i j, j ≠ i → Δ_C ≤ C j i) :
    l1Norm (rawCenter C γ p - p) ≤ 2 * ((m : ℝ) - 1) * Real.exp (-Δ_C / γ) := by
  have : NeZero m := neZero_of_mem_simplex hp
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  have hcol_bound (i : Fin m) :
      (∑ j, |gibbsKernel C γ j i / gibbsColSum C γ i - if j = i then 1 else 0|) ≤
        2 * ((m : ℝ) - 1) * Real.exp (-Δ_C / γ) := by
    set Z := gibbsColSum C γ i
    have hZ_pos : 0 < Z := gibbsColSum_pos C γ i
    have hKii : gibbsKernel C γ i i = 1 := by simp [gibbsKernel_apply, hdiag i]
    have hZ_eq : Z = 1 + ∑ j ∈ Finset.univ.erase i, gibbsKernel C γ j i := by
      dsimp only [Z]
      rw [gibbsColSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hKii]
    have hZ_ge : 1 ≤ Z := by
      have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, gibbsKernel C γ j i :=
        Finset.sum_nonneg fun j _ ↦ (gibbsKernel_pos C γ j i).le
      linarith
    have hoff_sum : (∑ j ∈ Finset.univ.erase i, gibbsKernel C γ j i) ≤
        ((m : ℝ) - 1) * Real.exp (-Δ_C / γ) := by
      have hterm (j : Fin m) (hj : j ∈ Finset.univ.erase i) :
          gibbsKernel C γ j i ≤ Real.exp (-Δ_C / γ) := by
        rw [Finset.mem_erase] at hj
        rw [gibbsKernel_apply]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hoff i j hj.1)) hγ.le)
      have hle := Finset.sum_le_sum hterm
      have hcard : ((Finset.univ.erase i).card : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (Fin.pos i)]
        simp
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hle
      exact hle
    have hsplit :
        (∑ j, |gibbsKernel C γ j i / Z - if j = i then 1 else 0|) =
          |1 / Z - 1| + ∑ j ∈ Finset.univ.erase i, |gibbsKernel C γ j i / Z - 0| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hKii]
      simp only [↓reduceIte, add_right_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_erase] at hj
      simp [hj.1]
    have habs_diag : |1 / Z - 1| = (Z - 1) / Z := by
      have hle1 : 1 / Z ≤ 1 := (div_le_one hZ_pos).mpr hZ_ge
      rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
      field_simp [hZ_pos.ne']
      ring
    have habs_off : (∑ j ∈ Finset.univ.erase i, |gibbsKernel C γ j i / Z - 0|) = (Z - 1) / Z := by
      have hterm (j : Fin m) : |gibbsKernel C γ j i / Z - 0| = gibbsKernel C γ j i / Z := by
        rw [sub_zero, abs_of_pos (div_pos (gibbsKernel_pos C γ j i) hZ_pos)]
      simp_rw [hterm, ← Finset.sum_div]
      have hdiff : ∑ j ∈ Finset.univ.erase i, gibbsKernel C γ j i = Z - 1 := by linarith
      rw [hdiff]
    have hdiv_le : (Z - 1) / Z ≤ Z - 1 := div_le_self (by linarith) hZ_ge
    rw [hsplit, habs_diag, habs_off]
    linarith
  calc l1Norm (rawCenter C γ p - p)
    _ = ∑ j, |∑ i, p i * (gibbsKernel C γ j i / gibbsColSum C γ i - if j = i then 1 else 0)| := by
        rw [l1Norm_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        simp only [Pi.sub_apply, rawCenter_def]
        have hpj : p j = ∑ i, p i * (if j = i then 1 else 0) := by
          rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Ne.symm hij]) (by simp)]
          simp
        rw [hpj, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ j, ∑ i, |p i * (gibbsKernel C γ j i / gibbsColSum C γ i - if j = i then 1 else 0)| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * ∑ j, |gibbsKernel C γ j i / gibbsColSum C γ i - if j = i then 1 else 0| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [abs_mul, abs_of_nonneg (hp0 i), ← Finset.mul_sum]
    _ ≤ ∑ i, p i * (2 * ((m : ℝ) - 1) * Real.exp (-Δ_C / γ)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcol_bound i) (hp0 i)
    _ = 2 * ((m : ℝ) - 1) * Real.exp (-Δ_C / γ) := by
        rw [← Finset.sum_mul, hp1, one_mul]

end RawCenter

end Papers.arxiv_2610_30144

end
