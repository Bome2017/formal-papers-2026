module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, and
   Zenan Šabanac, "Discrete space-time wave kernels on regular trees", arXiv:2606.27083 (v1),
   https://arxiv.org/abs/2606.27083. Original paper copyright (c) 2026 Amar Bašić, Lejla
   Smajlović, and Zenan Šabanac, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section
   5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_27083/README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.RegularTree
public import PaperLib.Analysis.SpecialFunctions.DiscreteBessel.Defs
public import PaperLib.Analysis.SpecialFunctions.DiscreteBessel.Asymptotics
public import Papers.arxiv_2606_27083.Defs
public import Papers.arxiv_2606_27083.BoundaryCase

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Radial and Boundary Large-Time Asymptotics of Discrete Tree Wave Kernels

Large-radius limits and boundary-case ($a = b(q + 1 - 2\sqrt{q})$, $b > 0$) large-time asymptotic
expansions for the discrete space-time wave kernels $W_{q+1}^{a,b}(r; t)$ and $V_{q+1}^{a,b}(r; t)$
on $(q + 1)$-regular trees from Amar Bašić, Lejla Smajlović, and Zenan Šabanac, *"Discrete
space-time wave kernels on regular trees"* (`arXiv:2606.27083v1`), proved under standard Lean
axioms.

## Main declarations
* `tendsto_treeWaveKernelW_atTop_zero`, `tendsto_treeWaveKernelV_atTop_zero`: large-radius limits.
* `counterexample_discreteBesselJ_four_step_sqrt`, `exists_abs_discreteBesselJ_four_step_le`,
  `discreteBesselJ_four_step_asymptotic`: four-step discrete $J$-Bessel difference counterexample
  at order $t^{-1/2}$ and sharp $t^{-3/2}$ asymptotic expansion.
* `boundaryWaveKernelW_one_large_time_asymptotic`, `boundaryWaveKernelWJ_eq_sum_diff`,
  `boundaryWaveKernelWJ_eq_sum_diff_add_tail`, `treeWaveKernelW_boundary_eq_sum_diff_add_tail`,
  `boundaryAsympConst`, `boundaryAsympConst_def`, `boundaryAsympConst_pos`,
  `boundaryWaveKernelW_large_time_asymptotic`, `tendsto_sqrt_mul_boundaryWaveKernelW_zero`,
  `not_exists_boundaryWaveKernelW_sqrt_asymptotic`,
  `counterexample_boundaryWaveKernelW_cubic_tree`: boundary-case $q = 1$ ($t^{-1/2}$) and
  $q \ge 2$ ($t^{-3/2}$) large-time asymptotics, four-step telescoping decomposition, and
  cubic-tree counterexample to the $t^{-1/2}$ formula.

## Source correspondence
Corresponds to `arXiv_Wave_Kernels_on_Trees.tex`
(`arXiv:2606.27083v1`), Section 1.4 (lines 226--239), Section 6.1 Corollary 6.1 (lines 900--912),
and Section 6.2 Lemma 6.2 (`\eqref{eq. J difference}`, lines 919--935) and Corollary 6.3
(`\eqref{eq. W different form}`, lines 953--980).

## Formalization Notes
In Lemma 6.2 (`\eqref{eq. J difference}`) and Corollary 6.3 ($q \ge 2$) of `arXiv:2606.27083v1`,
the leading $t^{-1/2} (1 + c^2)^{t/2}$ stationary-phase terms of $J_{2n}^c(t)$ and $J_{2n+4}^c(t)$
differ in phase by $2\pi$ and cancel identically. Consequently, $J_{2n}^c(t) - J_{2n+4}^c(t)$ and
the boundary wave kernel $W_{q+1}^{b(q+1-2\sqrt{q}),b}(r; t)$ for $q \ge 2$ have leading
oscillatory order $t^{-3/2}$ rather than $t^{-1/2}$ (while $q = 1$ retains order $t^{-1/2}$).
See `counterexample_discreteBesselJ_four_step_sqrt`, `discreteBesselJ_four_step_asymptotic`,
`counterexample_boundaryWaveKernelW_cubic_tree`, and `boundaryWaveKernelW_large_time_asymptotic`.
-/

public section

namespace Papers.arxiv_2606_27083

open Asymptotics Filter Finset SimpleGraph
open scoped Topology

/-! ### 1. Large Radial Distance Limits -/

/-- At fixed time `t : ℕ`, `treeWaveKernelW q a b r t → 0` as `r → ∞`. -/
theorem tendsto_treeWaveKernelW_atTop_zero (q : ℕ) (a b : ℝ) (t : ℕ) :
    Filter.Tendsto (fun r : ℕ ↦ treeWaveKernelW q a b r t) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (t / 2)] with r hr
  exact (treeWaveKernelW_eq_zero_of_lt q a b hr).symm

/-- At fixed time `t : ℕ`, `treeWaveKernelV q a b r t → 0` as `r → ∞`. -/
theorem tendsto_treeWaveKernelV_atTop_zero (q : ℕ) (a b : ℝ) (t : ℕ) :
    Filter.Tendsto (fun r : ℕ ↦ treeWaveKernelV q a b r t) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (t / 2)] with r hr
  exact (treeWaveKernelV_eq_zero_of_lt q a b (by omega)).symm

/-! ### 2. Four-Step Discrete $J$-Bessel Difference Asymptotics -/

private lemma not_tendsto_cos_linear_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    ¬ Filter.Tendsto (fun t : ℕ ↦ Real.cos ((t : ℝ) * θ + φ)) Filter.atTop (nhds 0) := by
  intro hc
  have hc1 := hc.comp (Filter.tendsto_add_atTop_nat 1)
  have hs_eq : (fun t : ℕ ↦ Real.sin ((t : ℝ) * θ + φ)) = fun t : ℕ ↦
      (Real.cos ((t : ℝ) * θ + φ) * Real.cos θ - Real.cos (((t + 1 : ℕ) : ℝ) * θ + φ)) /
        Real.sin θ := by
    ext t; rw [eq_div_iff hsin]
    have hadd : Real.cos (((t + 1 : ℕ) : ℝ) * θ + φ) =
        Real.cos ((t : ℝ) * θ + φ) * Real.cos θ - Real.sin ((t : ℝ) * θ + φ) * Real.sin θ := by
      rw [show ((t + 1 : ℕ) : ℝ) * θ + φ = ((t : ℝ) * θ + φ) + θ by push_cast; ring, Real.cos_add]
    linarith [hadd]
  have hs : Filter.Tendsto (fun t : ℕ ↦ Real.sin ((t : ℝ) * θ + φ)) Filter.atTop (nhds 0) := by
    rw [hs_eq]; simpa using ((hc.mul_const (Real.cos θ)).sub hc1).div_const (Real.sin θ)
  have hsq : Filter.Tendsto
      (fun t : ℕ ↦ Real.cos ((t : ℝ) * θ + φ) ^ 2 + Real.sin ((t : ℝ) * θ + φ) ^ 2)
      Filter.atTop (nhds 0) := by simpa using (hc.pow 2).add (hs.pow 2)
  simp only [Real.cos_sq_add_sin_sq] at hsq
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsq)

private lemma not_isLittleO_of_tendsto_sqrt_mul_zero {B θ A c₀ : ℝ} (hB : 0 < B)
    (hsin : 0 < Real.sin θ) (hA : A ≠ 0) (hc₀ : 0 < c₀) {f C_b : ℕ → ℝ}
    (hf : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt t * B ^ (-(t : ℝ) / 2) * f t)
      Filter.atTop (nhds 0))
    (hCb : ∀ᶠ t in Filter.atTop, c₀ ≤ |C_b t|) :
    ¬ ((fun t : ℕ ↦ f t - (A / Real.sqrt (Real.pi * (t : ℝ) * Real.sin θ)) * C_b t *
          B ^ ((t : ℝ) / 2) * Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4)) =o[Filter.atTop]
        fun t : ℕ ↦ C_b t * (t : ℝ) ^ (-1 / 2 : ℝ) * B ^ ((t : ℝ) / 2)) := by
  intro ho
  have hf_Cb : Filter.Tendsto
      (fun t : ℕ ↦ (C_b t)⁻¹ * (Real.sqrt t * B ^ (-(t : ℝ) / 2) * f t))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, norm_zero] using hf.norm.const_mul c₀⁻¹)
    filter_upwards [hCb] with t htCb
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ htCb) (abs_nonneg _)
  let K : ℝ := A / Real.sqrt (Real.pi * Real.sin θ)
  have hK_ne : K ≠ 0 := div_ne_zero hA (by positivity)
  have hcos_K : Filter.Tendsto
      (fun t : ℕ ↦ K * Real.cos ((t : ℝ) * θ + (θ / 2 - Real.pi / 4))) Filter.atTop (nhds 0) := by
    have hsub := hf_Cb.sub ho.tendsto_div_nhds_zero; rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hCb] with t ht htCb
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
    have hCb_ne : C_b t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at htCb; linarith
    have hst_ne : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hsps_ne : Real.sqrt (Real.pi * Real.sin θ) ≠ 0 := by positivity
    have hB_ne : B ^ ((t : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    rw [show Real.pi * (t : ℝ) * Real.sin θ = (Real.pi * Real.sin θ) * (t : ℝ) by ring,
      Real.sqrt_mul (by positivity), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow, show -(t : ℝ) / 2 = -((t : ℝ) / 2) by ring,
      Real.rpow_neg hB.le,
      show ((t : ℝ) + 1 / 2) * θ - Real.pi / 4 = (t : ℝ) * θ + (θ / 2 - Real.pi / 4) by ring]
    dsimp only [K]; field_simp [hCb_ne, hst_ne, hsps_ne, hB_ne]; ring
  have hcos0 : Filter.Tendsto
      (fun t : ℕ ↦ Real.cos ((t : ℝ) * θ + (θ / 2 - Real.pi / 4))) Filter.atTop (nhds 0) := by
    have hm := hcos_K.const_mul K⁻¹; rw [mul_zero] at hm
    exact hm.congr fun t ↦ by rw [← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul]
  exact not_tendsto_cos_linear_zero hsin.ne' (θ / 2 - Real.pi / 4) hcos0

/-- Concrete counterexample at `n = 0` and `c = 2 > 0` showing that the `t ^ (-1 / 2)`
stationary-phase expression for `J_{2n}^c(t) - J_{2n+4}^c(t)` fails both up to
`o(t ^ (-1 / 2) * (1 + c ^ 2) ^ (t / 2))` and up to `O(t ^ (-2) * (1 + c ^ 2) ^ (t / 2))`. -/
theorem counterexample_discreteBesselJ_four_step_sqrt :
    let c : ℝ := 2
    let θ : ℝ := Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))
    let R : ℕ → ℝ := fun t ↦
      1 - (t : ℝ) ^ 4 * (0 - c / 2) * (1 - c / 2) * (2 - c / 2) * (3 - c / 2) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4) * (c / 2) ^ 4)
    ¬ ((fun t : ℕ ↦
          (Real.discreteBesselJ c 0 t - Real.discreteBesselJ c 4 t) -
            (1 / Real.sqrt (Real.pi * (t : ℝ) * Real.sin θ)) *
              (1 + c ^ 2) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4) * R t) =o[Filter.atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-1 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) ∧
    ¬ ((fun t : ℕ ↦
          (Real.discreteBesselJ c 0 t - Real.discreteBesselJ c 4 t) -
            (1 / Real.sqrt (Real.pi * (t : ℝ) * Real.sin θ)) *
              (1 + c ^ 2) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4) * R t) =O[Filter.atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (-2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2)) := by
  dsimp only
  set θ : ℝ := Real.arccos ((1 + (2 : ℝ) ^ 2) ^ (-1 / 2 : ℝ))
  have hc2 : (0 : ℝ) < 2 := by norm_num
  have hsin_pos : 0 < Real.sin θ := by
    rw [show θ = Real.discreteBesselPhaseAngle 2 from (Real.discreteBesselPhaseAngle_def 2).symm]
    exact Real.sin_discreteBesselPhaseAngle_pos hc2
  have hR : ∀ t : ℕ,
      1 - (t : ℝ) ^ 4 * (0 - (2 : ℝ) / 2) * (1 - (2 : ℝ) / 2) * (2 - (2 : ℝ) / 2) *
          (3 - (2 : ℝ) / 2) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) * ((t : ℝ) + 4) * ((2 : ℝ) / 2) ^ 4) =
      1 := fun _ ↦ by norm_num
  simp_rw [hR, mul_one]
  have hnot_o : ¬ ((fun t : ℕ ↦
        (Real.discreteBesselJ 2 0 t - Real.discreteBesselJ 2 4 t) -
          (1 / Real.sqrt (Real.pi * (t : ℝ) * Real.sin θ)) * (1 + (2 : ℝ) ^ 2) ^ ((t : ℝ) / 2) *
            Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4)) =o[Filter.atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-1 / 2 : ℝ) * (1 + (2 : ℝ) ^ 2) ^ ((t : ℝ) / 2)) := by
    have h := not_isLittleO_of_tendsto_sqrt_mul_zero (B := 1 + (2 : ℝ) ^ 2) (by norm_num) hsin_pos
      one_ne_zero zero_lt_one (C_b := fun _ ↦ 1)
      (by simpa using Real.tendsto_sqrt_mul_discreteBesselJ_two_mul_sub_add_four hc2 0)
      (Filter.Eventually.of_forall fun _ ↦ by simp)
    simpa only [mul_one, one_mul] using h
  refine ⟨hnot_o, fun hO ↦ hnot_o (hO.trans_isLittleO
    ((Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_))⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht h0
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
    exact absurd h0
      (mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  · refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    dsimp only [Function.comp_def]
    rw [mul_div_mul_right _ _ (by positivity), ← Real.rpow_sub ht_pos,
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)

/-- Uniform sharp four-step asymptotic bound for `J_{2n}^c(t) - J_{2n+4}^c(t)` (`0 < c`). -/
theorem exists_abs_discreteBesselJ_four_step_le {c : ℝ} (hc : 0 < c) :
    let θ : ℝ := Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))
    ∃ C' > 0, ∀ (n t : ℕ), 1 ≤ t →
      |Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t -
          (-1 : ℝ) ^ n *
            (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
              (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4))| ≤
        C' * (1 + (n : ℝ) ^ 3) * (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
  exact Real.exists_abs_discreteBesselJ_two_mul_sub_add_four_le hc

/-- Sharp `t ^ (-3 / 2) * (1 + c ^ 2) ^ (t / 2)` asymptotic expansion of
`J_{2n}^c(t) - J_{2n+4}^c(t)` for `0 < c` and `n : ℕ`. -/
theorem discreteBesselJ_four_step_asymptotic {c : ℝ} (hc : 0 < c) (n : ℕ) :
    let θ : ℝ := Real.arccos ((1 + c ^ 2) ^ (-1 / 2 : ℝ))
    (fun t : ℕ ↦
        Real.discreteBesselJ c (2 * n) t - Real.discreteBesselJ c (2 * n + 4) t -
          (-1 : ℝ) ^ n *
            (8 * ((n : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
              (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4))) =O[Filter.atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + c ^ 2) ^ ((t : ℝ) / 2) := by
  exact Real.isBigO_discreteBesselJ_two_mul_sub_add_four hc n

/-! ### 3. Boundary Wave Kernel Large-Time Asymptotics -/

/-- Exact large-time `t ^ (-1 / 2) * (1 + 4 * b) ^ (t / 2)` asymptotic expansion of the
one-dimensional (`q = 1`) boundary wave kernel `treeWaveKernelW 1 0 b r t` for `0 < b`. -/
theorem boundaryWaveKernelW_one_large_time_asymptotic {b : ℝ} (hb : 0 < b) (r : ℕ) :
    let θ : ℝ := Real.arccos ((1 + 4 * b) ^ (-1 / 2 : ℝ))
    (fun t : ℕ ↦
        treeWaveKernelW 1 0 b r t -
          (-1 : ℝ) ^ r * Real.sqrt (2 / (Real.pi * (t : ℝ) * Real.sin θ)) *
            (1 + 4 * b) ^ ((t : ℝ) / 2) *
            Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4)) =O[Filter.atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + 4 * b) ^ ((t : ℝ) / 2) := by
  dsimp only
  let c : ℝ := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : (2 * c) ^ 2 = 4 * b := by dsimp only [c]; rw [mul_pow, Real.sq_sqrt hb.le]; ring
  have hbase := Real.isBigO_discreteBesselJ_sub_cos (mul_pos zero_lt_two hc) (2 * r)
  dsimp only at hbase; rw [hc2] at hbase
  refine hbase.congr' (Filter.Eventually.of_forall fun t ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  have hW : treeWaveKernelW 1 0 b r t = Real.discreteBesselJ (2 * c) (2 * r) t := by
    rw [← Real.sq_sqrt hb.le, (boundaryWaveKernelWJ_one_sq hc r t).2]
  set α : ℝ := ((t : ℝ) + 1 / 2) * Real.arccos ((1 + 4 * b) ^ (-1 / 2 : ℝ)) - Real.pi / 4
  have hcos : Real.cos (((t : ℝ) + 1 / 2) * Real.arccos ((1 + 4 * b) ^ (-1 / 2 : ℝ)) -
        ((2 * r : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4) = (-1 : ℝ) ^ r * Real.cos α := by
    rw [show ((t : ℝ) + 1 / 2) * Real.arccos ((1 + 4 * b) ^ (-1 / 2 : ℝ)) -
          ((2 * r : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4 = α - (r : ℝ) * Real.pi by
        dsimp only [α]; push_cast; ring,
      Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  rw [hW, hcos]; ring

private lemma sum_zpow_neg_mul_sub {q : ℕ} (hq : 1 ≤ q) (A : ℕ → ℝ) (N : ℕ) :
    (∑ ℓ ∈ Finset.range (N + 1), (q : ℝ) ^ (-(ℓ : ℤ)) * (A ℓ - A (ℓ + 1))) =
      A 0 - ((q : ℝ) - 1) * (∑ ℓ ∈ Finset.Icc 1 N, (q : ℝ) ^ (-(ℓ : ℤ)) * A ℓ) -
        (q : ℝ) ^ (-(N : ℤ)) * A (N + 1) := by
  have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp),
      show -(((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 by omega, zpow_sub₀ hq0, zpow_one]
    field_simp [hq0]; ring

/-- Complete four-step telescoping identity for `boundaryWaveKernelWJ q b r t` (`1 ≤ q`). -/
theorem boundaryWaveKernelWJ_eq_sum_diff {q : ℕ} (hq : 1 ≤ q) (b : ℝ) (r t : ℕ) :
    let N : ℕ := (t - 2 * r) / 4; let cJ : ℝ := boundaryParamJ q b
    boundaryWaveKernelWJ q b r t = (q : ℝ) ^ (-(r : ℝ) / 2) *
      ∑ ℓ ∈ Finset.range (N + 1), (q : ℝ) ^ (-(ℓ : ℤ)) *
        (Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t -
          Real.discreteBesselJ cJ (2 * r + 4 * ℓ + 4) t) := by
  dsimp only
  set N : ℕ := (t - 2 * r) / 4
  set cJ : ℝ := boundaryParamJ q b
  let A : ℕ → ℝ := fun ℓ ↦ Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrew : (∑ ℓ ∈ Finset.range (N + 1), (q : ℝ) ^ (-(ℓ : ℤ)) *
        (Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t -
          Real.discreteBesselJ cJ (2 * r + 4 * ℓ + 4) t)) =
      ∑ ℓ ∈ Finset.range (N + 1), (q : ℝ) ^ (-(ℓ : ℤ)) * (A ℓ - A (ℓ + 1)) :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      dsimp only [A]; rw [show 2 * r + 4 * (ℓ + 1) = 2 * r + 4 * ℓ + 4 by omega]
  rw [hrew, sum_zpow_neg_mul_sub hq A N,
    show A (N + 1) = 0 from Real.discreteBesselJ_of_lt cJ (by omega), mul_zero, sub_zero,
    boundaryWaveKernelWJ_def]
  have hIcc : (∑ ℓ ∈ Finset.Icc 1 N, (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * A ℓ) =
      (q : ℝ) ^ (-(r : ℝ) / 2) * ∑ ℓ ∈ Finset.Icc 1 N, (q : ℝ) ^ (-(ℓ : ℤ)) * A ℓ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [show -((r + 2 * ℓ : ℕ) : ℝ) / 2 = -(r : ℝ) / 2 + -(ℓ : ℝ) by push_cast; ring,
      Real.rpow_add hq_pos, Real.rpow_neg hq_pos.le, Real.rpow_natCast, zpow_neg, zpow_natCast,
      mul_assoc]
  dsimp only [A, cJ, N] at hIcc ⊢; rw [hIcc]; ring

/-- Four-step telescoping decomposition with explicit final-index remainder for
`boundaryWaveKernelWJ q b r t` (`1 ≤ q`). -/
theorem boundaryWaveKernelWJ_eq_sum_diff_add_tail {q : ℕ} (hq : 1 ≤ q) (b : ℝ) (r t : ℕ) :
    let N : ℕ := (t - 2 * r) / 4; let cJ : ℝ := boundaryParamJ q b
    boundaryWaveKernelWJ q b r t = (q : ℝ) ^ (-(r : ℝ) / 2) *
      ((∑ ℓ ∈ Finset.range N, (q : ℝ) ^ (-(ℓ : ℤ)) *
          (Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t -
            Real.discreteBesselJ cJ (2 * r + 4 * ℓ + 4) t)) +
        (q : ℝ) ^ (-(N : ℤ)) * Real.discreteBesselJ cJ (2 * r + 4 * N) t) := by
  dsimp only; rw [boundaryWaveKernelWJ_eq_sum_diff hq b r t, Finset.sum_range_succ,
    Real.discreteBesselJ_of_lt _ (by omega : t < 2 * r + 4 * ((t - 2 * r) / 4) + 4), sub_zero]

/-- Four-step telescoping decomposition with explicit final-index remainder for `treeWaveKernelW`
in the boundary parameter regime (`1 ≤ q`, `0 < b`). -/
theorem treeWaveKernelW_boundary_eq_sum_diff_add_tail {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b)
    (r t : ℕ) :
    let N : ℕ := (t - 2 * r) / 4; let cJ : ℝ := boundaryParamJ q b
    treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t = (q : ℝ) ^ (-(r : ℝ) / 2) *
      ((∑ ℓ ∈ Finset.range N, (q : ℝ) ^ (-(ℓ : ℤ)) *
          (Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t -
            Real.discreteBesselJ cJ (2 * r + 4 * ℓ + 4) t)) +
        (q : ℝ) ^ (-(N : ℤ)) * Real.discreteBesselJ cJ (2 * r + 4 * N) t) := by
  dsimp only
  rw [treeWaveKernelW_boundary_eq hq hb r t, boundaryWaveKernelWJ_eq_sum_diff_add_tail hq b r t]

/-- Positive asymptotic amplitude coefficient of `W_{q+1}^{b(q+1-2√q), b}(r; t)` for `q ≥ 2`. -/
noncomputable def boundaryAsympConst (q : ℕ) (b : ℝ) (r : ℕ) : ℝ :=
  let θ : ℝ := Real.arccos ((1 + 4 * b * Real.sqrt q) ^ (-1 / 2 : ℝ))
  (8 * (q : ℝ) * (((r : ℝ) + 1) * ((q : ℝ) - 1) + 2) / ((q : ℝ) - 1) ^ 2) *
    Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ)

/-- Definitional formula for `boundaryAsympConst`. -/
theorem boundaryAsympConst_def (q : ℕ) (b : ℝ) (r : ℕ) :
    boundaryAsympConst q b r =
      let θ : ℝ := Real.arccos ((1 + 4 * b * Real.sqrt q) ^ (-1 / 2 : ℝ))
      (8 * (q : ℝ) * (((r : ℝ) + 1) * ((q : ℝ) - 1) + 2) / ((q : ℝ) - 1) ^ 2) *
        Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) := by rfl

/-- Strict positivity of `boundaryAsympConst q b r` when `2 ≤ q` and `0 < b`. -/
theorem boundaryAsympConst_pos {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb : 0 < b) (r : ℕ) :
    0 < boundaryAsympConst q b r := by
  rw [boundaryAsympConst_def]; dsimp only
  have hcJ_pos : 0 < boundaryParamJ q b := boundaryParamJ_pos (by omega) hb
  have hsin_pos : 0 < Real.sin (Real.arccos ((1 + 4 * b * Real.sqrt q) ^ (-1 / 2 : ℝ))) := by
    rw [← boundaryParamJ_sq (by omega) hb.le, ← Real.discreteBesselPhaseAngle_def]
    exact Real.sin_discreteBesselPhaseAngle_pos hcJ_pos
  have hqm1 : 0 < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  positivity

private lemma sum_geom_linear {x : ℝ} (hx : 1 - x ≠ 0) (α : ℝ) (M : ℕ) :
    (∑ ℓ ∈ Finset.range M, x ^ ℓ * (α + 2 * (ℓ : ℝ))) =
      (α * (1 - x) + 2 * x) / (1 - x) ^ 2 -
        x ^ M * ((α + 2 * (M : ℝ)) * (1 - x) + 2 * x) / (1 - x) ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp [hx]; push_cast; ring

private lemma nat_add_one_le_three_mul_pow : ∀ m : ℕ, (m : ℝ) + 1 ≤ 3 * (5 / 4 : ℝ) ^ m
  | 0 | 1 | 2 | 3 => by norm_num
  | k + 4 => by
    have ih := nat_add_one_le_three_mul_pow (k + 3)
    have hstep : (((k + 4 : ℕ) : ℝ) + 1) ≤ (5 / 4 : ℝ) * (((k + 3 : ℕ) : ℝ) + 1) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hstep.trans
      ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ]; ring))

private lemma geom_sum_le_inv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℕ) :
    (∑ ℓ ∈ Finset.range M, ρ ^ ℓ) ≤ (1 - ρ)⁻¹ := by
  have hid : (1 - ρ) * ∑ ℓ ∈ Finset.range M, ρ ^ ℓ = 1 - ρ ^ M := by
    induction M with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [← one_div, le_div_iff₀ (by linarith), mul_comm, hid]; linarith [pow_nonneg hρ0 M]

private lemma abs_sum_geom_linear_sub_le {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 1 / 2)
    (r N t : ℕ) (ht : 1 ≤ t) (htN : t ≤ 2 * r + 4 * (N + 1)) :
    |(∑ ℓ ∈ Finset.range (N + 1), x ^ ℓ * ((r : ℝ) + 1 + 2 * (ℓ : ℝ))) -
        (((r : ℝ) + 1) * (1 - x) + 2 * x) / (1 - x) ^ 2| ≤
      36 * ((r : ℝ) + 4) * (2 * (r : ℝ) + 4) * (t : ℝ)⁻¹ := by
  have h1mx : 0 < 1 - x := by linarith
  rw [sum_geom_linear h1mx.ne' ((r : ℝ) + 1) (N + 1), sub_sub_cancel_left, abs_neg,
    abs_of_nonneg (by positivity), mul_div_assoc]
  have hsq := pow_le_pow_left₀ (by positivity) (nat_add_one_le_three_mul_pow (N + 1)) 2
  have hbase : ((5 / 4 : ℝ) ^ (N + 1)) ^ 2 ≤ (2 : ℝ) ^ (N + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) (N + 1)
  have hm2 : (((N + 1 : ℕ) : ℝ) ^ 2) ≤ 9 * (2 : ℝ) ^ (N + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (N + 1), hsq, hbase]
  have hx_half : x ^ (N + 1) ≤ ((2 : ℝ) ^ (N + 1))⁻¹ := by
    rw [← inv_pow]; exact pow_le_pow_left₀ hx0.le (by linarith) (N + 1)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h2_ne : (2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
  have hx_pow : x ^ (N + 1) * ((N + 1 : ℕ) : ℝ) ≤ 9 * ((N + 1 : ℕ) : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hN1_pos, mul_assoc, ← sq]
    exact (mul_le_mul hx_half hm2 (sq_nonneg _) (by positivity)).trans_eq (by field_simp [h2_ne])
  have hnum_le : (((r : ℝ) + 1 + 2 * ((N + 1 : ℕ) : ℝ)) * (1 - x) + 2 * x) / (1 - x) ^ 2 ≤
      4 * ((r : ℝ) + 4) * ((N + 1 : ℕ) : ℝ) := by
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hle := mul_le_mul_of_nonneg_left (show 1 - x ≤ 1 by linarith)
      (by positivity : 0 ≤ (r : ℝ) + 1 + 2 * ((N + 1 : ℕ) : ℝ))
    have htop : ((r : ℝ) + 1 + 2 * ((N + 1 : ℕ) : ℝ)) * (1 - x) + 2 * x ≤
        ((r : ℝ) + 4) * ((N + 1 : ℕ) : ℝ) * 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    rw [div_le_iff₀ (sq_pos_of_pos h1mx)]
    exact (htop.trans (mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * (1 - x) ^ 2 by nlinarith)
      (by positivity))).trans_eq (by ring)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hN1_inv : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ (2 * (r : ℝ) + 4) * (t : ℝ)⁻¹ := by
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hN1_pos ht_pos]
    have ht_le : (t : ℝ) ≤ 2 * (r : ℝ) + 4 * ((N + 1 : ℕ) : ℝ) := by exact_mod_cast htN
    push_cast at ht_le ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) N]
  exact (mul_le_mul_of_nonneg_left hnum_le (by positivity)).trans
    ((show x ^ (N + 1) * (4 * ((r : ℝ) + 4) * ((N + 1 : ℕ) : ℝ)) =
        4 * ((r : ℝ) + 4) * (x ^ (N + 1) * ((N + 1 : ℕ) : ℝ)) by ring) ▸
      (mul_le_mul_of_nonneg_left
        (hx_pow.trans (mul_le_mul_of_nonneg_left hN1_inv (by norm_num)))
        (by positivity)).trans_eq (by ring))

/-- Sharp large-time asymptotic expansion of the boundary wave kernel
`treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t` for `2 ≤ q`, `0 < b`, and `r : ℕ`,
establishing leading `t ^ (-3 / 2) * (1 + 4 * b * √q) ^ (t / 2)` oscillatory behavior with
`O(t ^ (-5 / 2) * (1 + 4 * b * √q) ^ (t / 2))` remainder. -/
theorem boundaryWaveKernelW_large_time_asymptotic {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb : 0 < b)
    (r : ℕ) :
    let θ : ℝ := Real.arccos ((1 + 4 * b * Real.sqrt q) ^ (-1 / 2 : ℝ))
    (fun t : ℕ ↦
        treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t -
          (-1 : ℝ) ^ r * (q : ℝ) ^ (-(r : ℝ) / 2) * boundaryAsympConst q b r *
            (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) *
            Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)) =O[Filter.atTop]
      fun t : ℕ ↦ (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) := by
  dsimp only
  let cJ : ℝ := boundaryParamJ q b
  have hcJ : 0 < cJ := boundaryParamJ_pos (by omega) hb
  have hcJ_sq : cJ ^ 2 = 4 * b * Real.sqrt q := boundaryParamJ_sq (by omega) hb.le
  set θ : ℝ := Real.arccos ((1 + 4 * b * Real.sqrt q) ^ (-1 / 2 : ℝ))
  have hθ_cJ : θ = Real.arccos ((1 + cJ ^ 2) ^ (-1 / 2 : ℝ)) := by rw [hcJ_sq]
  have hsin_pos : 0 < Real.sin θ := by
    rw [hθ_cJ, ← Real.discreteBesselPhaseAngle_def]; exact Real.sin_discreteBesselPhaseAngle_pos hcJ
  obtain ⟨C', hC'_pos, hJ4⟩ := Real.exists_abs_discreteBesselJ_two_mul_sub_add_four_le hcJ
  rw [← hθ_cJ, hcJ_sq] at hJ4
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1_pos : 0 < (q : ℝ) - 1 := by linarith
  let x : ℝ := (q : ℝ)⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hq_pos
  have hx_le_half : x ≤ 1 / 2 := by
    dsimp only [x]; rw [one_div, inv_le_inv₀ hq_pos zero_lt_two]; exact hq2
  have h1mx : 1 - x = ((q : ℝ) - 1) / (q : ℝ) := by dsimp only [x]; field_simp [hq_pos.ne']
  let A_sin : ℝ := 8 * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ)
  have hA_sin_pos : 0 < A_sin := by dsimp only [A_sin]; positivity
  let S_inf : ℝ := (((r : ℝ) + 1) * (1 - x) + 2 * x) / (1 - x) ^ 2
  have hAsymp_eq : boundaryAsympConst q b r = S_inf * A_sin := by
    have hS : S_inf = (q : ℝ) * (((r : ℝ) + 1) * ((q : ℝ) - 1) + 2) / ((q : ℝ) - 1) ^ 2 := by
      dsimp only [S_inf]; rw [h1mx]; dsimp only [x]; field_simp [hq_pos.ne', hqm1_pos.ne']
    rw [boundaryAsympConst_def, hS]; dsimp only [A_sin]; ring
  let K_tail : ℝ := 36 * ((r : ℝ) + 4) * (2 * (r : ℝ) + 4) * A_sin
  let K_rem : ℝ := C' * ((r : ℝ) + 2) ^ 3 * (27 * (128 / 3 : ℝ))
  refine Asymptotics.isBigO_iff.mpr ⟨(q : ℝ) ^ (-(r : ℝ) / 2) * (K_tail + K_rem), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hbase_pos : 0 < 1 + 4 * b * Real.sqrt q := by positivity
  let W5 : ℝ := (t : ℝ) ^ (-5 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2)
  have hW5_pos : 0 < W5 := by dsimp only [W5]; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hW5_pos.le]
  set N : ℕ := (t - 2 * r) / 4
  rw [treeWaveKernelW_boundary_eq (by omega) hb r t,
    boundaryWaveKernelWJ_eq_sum_diff (by omega) b r t]
  let D : ℕ → ℝ := fun ℓ ↦
    Real.discreteBesselJ cJ (2 * (r + 2 * ℓ)) t - Real.discreteBesselJ cJ (2 * (r + 2 * ℓ) + 4) t
  let P_t : ℝ := (-1 : ℝ) ^ r * A_sin * (t : ℝ) ^ (-3 / 2 : ℝ) *
    (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) * Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)
  let M_term : ℕ → ℝ := fun ℓ ↦ ((r : ℝ) + 1 + 2 * (ℓ : ℝ)) * P_t
  have hsum_D : (∑ ℓ ∈ Finset.range (N + 1), (q : ℝ) ^ (-(ℓ : ℤ)) *
        (Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t -
          Real.discreteBesselJ cJ (2 * r + 4 * ℓ + 4) t)) =
      ∑ ℓ ∈ Finset.range (N + 1), x ^ ℓ * D ℓ :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      dsimp only [x, D]
      rw [zpow_neg, zpow_natCast, inv_pow, show 2 * (r + 2 * ℓ) = 2 * r + 4 * ℓ by omega]
  rw [hsum_D, hAsymp_eq,
    show (q : ℝ) ^ (-(r : ℝ) / 2) * (∑ ℓ ∈ Finset.range (N + 1), x ^ ℓ * D ℓ) -
        (-1 : ℝ) ^ r * (q : ℝ) ^ (-(r : ℝ) / 2) * (S_inf * A_sin) *
          (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) *
          Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4) =
      (q : ℝ) ^ (-(r : ℝ) / 2) *
        (((∑ ℓ ∈ Finset.range (N + 1), x ^ ℓ * ((r : ℝ) + 1 + 2 * (ℓ : ℝ))) - S_inf) * P_t +
          ∑ ℓ ∈ Finset.range (N + 1), x ^ ℓ * (D ℓ - M_term ℓ)) by
    dsimp only [M_term, P_t]; rw [sub_mul, Finset.sum_mul]; simp_rw [← mul_assoc, mul_sub]
    rw [Finset.sum_sub_distrib]; ring,
    abs_mul, abs_of_nonneg (by positivity)]
  have htail :
      |((∑ ℓ ∈ Finset.range (N + 1), x ^ ℓ * ((r : ℝ) + 1 + 2 * (ℓ : ℝ))) - S_inf) * P_t| ≤
        K_tail * W5 := by
    have hcoef := abs_sum_geom_linear_sub_le hx_pos hx_le_half r N t ht (by omega)
    have hPt : |P_t| ≤
        A_sin * (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) := by
      dsimp only [P_t]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hA_sin_pos, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hbase_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
    have ht_rpow : (t : ℝ)⁻¹ * (t : ℝ) ^ (-3 / 2 : ℝ) = (t : ℝ) ^ (-5 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; norm_num
    rw [abs_mul]
    refine (mul_le_mul hcoef hPt (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [K_tail, W5]
    linear_combination 36 * ((r : ℝ) + 4) * (2 * (r : ℝ) + 4) * A_sin *
      (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) * ht_rpow
  have hrem : |∑ ℓ ∈ Finset.range (N + 1), x ^ ℓ * (D ℓ - M_term ℓ)| ≤ K_rem * W5 := by
    have hterm : ∀ ℓ ∈ Finset.range (N + 1),
        |x ^ ℓ * (D ℓ - M_term ℓ)| ≤ C' * ((r : ℝ) + 2) ^ 3 * 27 * (125 / 128 : ℝ) ^ ℓ * W5 := by
      intro ℓ _
      have hMeq : M_term ℓ = (-1 : ℝ) ^ (r + 2 * ℓ) *
          (8 * (((r + 2 * ℓ : ℕ) : ℝ) + 1) * Real.sqrt (2 / Real.pi) * Real.sin θ ^ (-3 / 2 : ℝ) *
            (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) *
            Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)) := by
        dsimp only [M_term, P_t, A_sin]
        rw [pow_add (-1 : ℝ), pow_mul, neg_one_sq, one_pow, mul_one]; push_cast; ring
      have hD : |D ℓ - M_term ℓ| ≤ C' * (1 + ((r + 2 * ℓ : ℕ) : ℝ) ^ 3) * W5 := by
        rw [hMeq]; exact (hJ4 (r + 2 * ℓ) t ht).trans_eq (mul_assoc _ _ _)
      have hcube : 1 + ((r + 2 * ℓ : ℕ) : ℝ) ^ 3 ≤ ((r : ℝ) + 2) ^ 3 * ((ℓ : ℝ) + 1) ^ 3 := by
        have h1 : 1 + ((r + 2 * ℓ : ℕ) : ℝ) ^ 3 ≤ (((r + 2 * ℓ : ℕ) : ℝ) + 1) ^ 3 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) ℓ]
        have h2 : ((r + 2 * ℓ : ℕ) : ℝ) + 1 ≤ ((r : ℝ) + 2) * ((ℓ : ℝ) + 1) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) ℓ]
        exact h1.trans ((pow_le_pow_left₀ (by positivity) h2 3).trans_eq (mul_pow _ _ 3))
      have hexp : x ^ ℓ * ((ℓ : ℝ) + 1) ^ 3 ≤ 27 * (125 / 128 : ℝ) ^ ℓ := by
        have h1 := mul_le_mul (pow_le_pow_left₀ hx_pos.le hx_le_half ℓ)
          (pow_le_pow_left₀ (by positivity) (nat_add_one_le_three_mul_pow ℓ) 3)
          (by positivity) (by positivity)
        refine h1.trans_eq ?_
        rw [mul_pow, ← pow_mul, mul_comm ℓ 3, pow_mul,
          show (1 / 2 : ℝ) ^ ℓ * (3 ^ 3 * ((5 / 4 : ℝ) ^ 3) ^ ℓ) =
            3 ^ 3 * ((1 / 2 : ℝ) ^ ℓ * ((5 / 4 : ℝ) ^ 3) ^ ℓ) by ring, ← mul_pow]
        norm_num
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le ℓ)]
      have hstep1 := mul_le_mul_of_nonneg_left
        (hD.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcube hC'_pos.le) hW5_pos.le)) (pow_nonneg hx_pos.le ℓ)
      have hstep2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ C' * ((r : ℝ) + 2) ^ 3)) hW5_pos.le
      linarith
    have hg := geom_sum_le_inv (by norm_num : (0 : ℝ) ≤ 125 / 128) (by norm_num) (N + 1)
    rw [show (1 - (125 / 128 : ℝ))⁻¹ = 128 / 3 by norm_num] at hg
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]; dsimp only [K_rem]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
      hW5_pos.le).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add htail hrem))
    (by positivity)).trans_eq (by dsimp only [W5]; ring)

/-- Normalized decay at `t ^ (-1 / 2)` (`2 ≤ q`, `0 < b`, `r : ℕ`): multiplying the boundary wave
kernel by `√t * (1 + 4 * b * √q) ^ (-t / 2)` produces a sequence tending to `0` as `t → ∞`. -/
theorem tendsto_sqrt_mul_boundaryWaveKernelW_zero {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb : 0 < b)
    (r : ℕ) :
    Filter.Tendsto
      (fun t : ℕ ↦ Real.sqrt t * (1 + 4 * b * Real.sqrt q) ^ (-(t : ℝ) / 2) *
        treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t)
      Filter.atTop (nhds 0) := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (boundaryWaveKernelW_large_time_asymptotic hq hb r)
  set θ : ℝ := Real.arccos ((1 + 4 * b * Real.sqrt q) ^ (-1 / 2 : ℝ))
  let A_r : ℝ := (q : ℝ) ^ (-(r : ℝ) / 2) * boundaryAsympConst q b r
  have hA_r_pos : 0 < A_r := mul_pos (by positivity) (boundaryAsympConst_pos hq hb r)
  let M_c : ℝ := A_r + |K|
  refine squeeze_zero_norm' ?_
    (by simpa [mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul M_c)
  filter_upwards [Filter.eventually_ge_atTop 1, hK] with t ht htK
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hbase_pos : 0 < 1 + 4 * b * Real.sqrt q := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at htK
  let B_t : ℝ := (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2)
  have hBt_pos : 0 < B_t := by dsimp only [B_t]; positivity
  let main_t : ℝ := (-1 : ℝ) ^ r * A_r * B_t * Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4)
  have hmain_le : |main_t| ≤ A_r * B_t := by
    dsimp only [main_t]
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hA_r_pos, abs_of_pos hBt_pos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)
  have herr_le : |treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t - main_t| ≤
      |K| * B_t := by
    rw [show main_t = (-1 : ℝ) ^ r * (q : ℝ) ^ (-(r : ℝ) / 2) * boundaryAsympConst q b r *
        (t : ℝ) ^ (-3 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) *
        Real.cos (((t : ℝ) + 3 / 2) * θ - 3 * Real.pi / 4) by dsimp only [main_t, A_r, B_t]; ring]
    exact htK.trans (mul_le_mul (le_abs_self K)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
        (by positivity)) (by positivity) (abs_nonneg K))
  have hW_abs : |treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t| ≤ M_c * B_t := by
    have htri := abs_add_le
      (treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t - main_t) main_t
    rw [sub_add_cancel] at htri; dsimp only [M_c]; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hcb : (1 + 4 * b * Real.sqrt q) ^ (-(t : ℝ) / 2) *
      (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hbase_pos, show -(t : ℝ) / 2 + (t : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hct : Real.sqrt (t : ℝ) * (t : ℝ) ^ (-3 / 2 : ℝ) = (t : ℝ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos,
      show (1 / 2 : ℝ) + (-3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  refine (mul_le_mul_of_nonneg_left hW_abs (by positivity)).trans_eq ?_
  dsimp only [B_t]
  linear_combination M_c * (t : ℝ)⁻¹ * hcb +
    M_c * ((1 + 4 * b * Real.sqrt q) ^ (-(t : ℝ) / 2) *
      (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2)) * hct

/-- Non-existence of any `t ^ (-1 / 2)` oscillatory asymptotic equivalence for the boundary wave
kernel when `2 ≤ q`, `0 < b`, and `r : ℕ`: no `C_b : ℕ → ℝ` eventually bounded away from zero can
satisfy the `o(C_b t * t ^ (-1 / 2) * (1 + 4 * b * √q) ^ (t / 2))` relation. -/
theorem not_exists_boundaryWaveKernelW_sqrt_asymptotic {q : ℕ} (hq : 2 ≤ q) {b : ℝ} (hb : 0 < b)
    (r : ℕ) :
    let θ : ℝ := Real.arccos ((1 + 4 * b * Real.sqrt q) ^ (-1 / 2 : ℝ))
    ¬ ∃ (C_b : ℕ → ℝ) (c₀ : ℝ), 0 < c₀ ∧ (∀ᶠ t in Filter.atTop, c₀ ≤ |C_b t|) ∧
      (fun t : ℕ ↦
          treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t -
            ((-1 : ℝ) ^ r * (q : ℝ) ^ (-(r : ℝ) / 2) /
                Real.sqrt (Real.pi * (t : ℝ) * Real.sin θ)) *
              C_b t * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) *
              Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4)) =o[Filter.atTop]
        fun t : ℕ ↦
          C_b t * (t : ℝ) ^ (-1 / 2 : ℝ) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) := by
  dsimp only
  have hcJ : 0 < boundaryParamJ q b := boundaryParamJ_pos (by omega) hb
  have hsin_pos : 0 < Real.sin (Real.arccos ((1 + 4 * b * Real.sqrt q) ^ (-1 / 2 : ℝ))) := by
    rw [← boundaryParamJ_sq (by omega) hb.le, ← Real.discreteBesselPhaseAngle_def]
    exact Real.sin_discreteBesselPhaseAngle_pos hcJ
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hA_ne : (-1 : ℝ) ^ r * (q : ℝ) ^ (-(r : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero r (by norm_num)) (Real.rpow_pos_of_pos hq_pos _).ne'
  rintro ⟨C_b, c₀, hc₀, hCb, ho⟩
  exact not_isLittleO_of_tendsto_sqrt_mul_zero (by positivity) hsin_pos hA_ne hc₀
    (tendsto_sqrt_mul_boundaryWaveKernelW_zero hq hb r) hCb ho

/-- Concrete counterexample on the homogeneous cubic tree `SimpleGraph.regularTreeGraph 3`
(`q = 2`, `b = 1`) at a neighbor `x₁` of the root (`dist = 1`) refuting the `t ^ (-1 / 2)`
oscillatory asymptotic equivalence for the boundary wave kernel. -/
theorem counterexample_boundaryWaveKernelW_cubic_tree :
    let G := SimpleGraph.regularTreeGraph 3
    let x₀ := SimpleGraph.regularTreeRoot 3
    let θ : ℝ := Real.arccos ((1 + 4 * Real.sqrt 2) ^ (-1 / 2 : ℝ))
    ∃ x₁ : SimpleGraph.RegularTreeVertex 3,
      G.dist x₀ x₁ = 1 ∧
      ¬ ∃ (C_b : ℕ → ℝ) (c₀ : ℝ), 0 < c₀ ∧ (∀ᶠ t in Filter.atTop, c₀ ≤ |C_b t|) ∧
        (fun t : ℕ ↦
            treeWaveKernelW 2 ((2 : ℝ) + 1 - 2 * Real.sqrt 2) 1 (G.dist x₀ x₁) t -
              ((-1 : ℝ) ^ (G.dist x₀ x₁) * (2 : ℝ) ^ (-((G.dist x₀ x₁ : ℕ) : ℝ) / 2) /
                  Real.sqrt (Real.pi * (t : ℝ) * Real.sin θ)) *
                C_b t * (1 + 4 * Real.sqrt 2) ^ ((t : ℝ) / 2) *
                Real.cos (((t : ℝ) + 1 / 2) * θ - Real.pi / 4)) =o[Filter.atTop]
          fun t : ℕ ↦
            C_b t * (t : ℝ) ^ (-1 / 2 : ℝ) * (1 + 4 * Real.sqrt 2) ^ ((t : ℝ) / 2) := by
  dsimp only
  set G := SimpleGraph.regularTreeGraph 3
  set x₀ := SimpleGraph.regularTreeRoot 3
  have hcard : 0 < (G.neighborFinset x₀).card := by
    rw [← SimpleGraph.degree, SimpleGraph.degree_regularTreeGraph 3 x₀]; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hcard
  refine ⟨x₁, SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x₀ x₁).mp hx₁), ?_⟩
  have href := not_exists_boundaryWaveKernelW_sqrt_asymptotic (q := 2) le_rfl (b := 1) zero_lt_one
    (G.dist x₀ x₁)
  dsimp only at href; rwa [one_mul, mul_one, Nat.cast_ofNat] at href

end Papers.arxiv_2606_27083
