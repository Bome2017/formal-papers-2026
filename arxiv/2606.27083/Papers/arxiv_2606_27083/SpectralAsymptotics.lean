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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PaperLib.Combinatorics.SpectralGraph.RegularTree
public import PaperLib.Analysis.SpecialFunctions.DiscreteBessel.Defs
public import Papers.arxiv_2606_27083.Defs
public import Papers.arxiv_2606_27083.BoundaryCase

import Mathlib.Analysis.Asymptotics.Lemmas
import PaperLib.Combinatorics.SimpleGraph.TreeBoundary
import Papers.arxiv_2606_27083.ArbitraryParameters

/-!
# Spectral Amplitude Bounds, Small-Parameter Regime, and Large-$q$ Wave Kernel Asymptotics

Spectral polynomial identities, discrete wave-energy operator and kernel amplitude bounds,
small-parameter equal-parameter ($a = b$) spectral analysis, and large-branching-number
($q \to \infty$) probabilistic boundary asymptotics for discrete space-time wave kernels on
$(q + 1)$-regular trees from Amar Bašić, Lejla Smajlović, and Zenan Šabanac, *"Discrete space-time
wave kernels on regular trees"* (`arXiv:2606.27083v1`), proved under standard Lean axioms.

## Main declarations
* `sum_even_choose_pow_eq_re_and_cos_arctan`: spectral wave polynomial identity
  $\sum_{k=0}^{\lfloor t/2 \rfloor} (-1)^k \binom{t}{2k} \lambda^k =
  \mathrm{Re}(1 + i\sqrt{\lambda})^t = (1 + \lambda)^{t/2} \cos(t \arctan\sqrt{\lambda})$
  for $\lambda \ge 0$.
* `waveOpW_succ_eq`, `waveOpV_succ_eq`, `norm_waveOpW_le_rpow_of_spec_nonneg`,
  `abs_treeWaveKernelW_le_rpow_of_spec_nonneg`, `boundary_spectrum_and_norm_waveOpW_le`,
  `abs_boundaryWaveKernelW_one_le_pow`, `abs_boundaryWaveKernelW_le_pow`: first-order discrete wave
  system and sharp $(1 + \lambda_{\max})^{t/2}$ operator-norm and radial kernel bounds.
* `comb_vs_boundary_and_probabilistic_spec_max`, `equal_param_spec_nonneg_iff`,
  `counterexample_equal_param_cubic_tree`, `small_param_spectrum_and_waveOpW_bound`,
  `small_param_quintic_tree_witness`: spectral growth comparisons, $q \ge 4$ characterization and
  cubic-tree counterexample for equal parameters $a = b > 0$, and $(1 + \delta)^{t/2}$ bounds.
* `discreteBesselJ_probabilistic_boundary_large_q_isBigO`,
  `probabilistic_boundaryWaveKernelW_large_q_isBigO`,
  `tendsto_probabilistic_boundaryWaveKernelW_large_q_zero`: large-$q$ asymptotic expansion and decay
  for the probabilistic boundary wave kernel.

## Source correspondence
Corresponds to `arXiv_Wave_Kernels_on_Trees.tex`
(`arXiv:2606.27083v1`), Section 1.4 (lines 240--248), Section 6.2 Remark 6.4
(`\eqref{eq. spectal resolution}`, lines 982--989), Section 6.3 (`\eqref{eq. spectral gen}`,
lines 991--1050, Figure 7), and Section 6.4 Corollary 6.5 (`\eqref{eq. asymp large q}`,
lines 1052--1077).

## Formalization Notes
In Section 6.3 (line 1044) of `arXiv:2606.27083v1`, the prose states without qualification on $q$
that when $a = b > 0$, condition `\eqref{eq. main ass a,b}` ($b(q + 1) - a \ge 2|b|\sqrt{q}$) is
fulfilled. For $a = b > 0$, this condition reduces to $q \ge 2\sqrt{q}$, which holds if and only if
$q \ge 4$ (as in the $T_5$, $q = 4$ example of Figure 7 on the same line) and fails for
$q \in \{1, 2, 3\}$, where the $\ell^2$ spectrum extends below $0$. See
`equal_param_spec_nonneg_iff`, `counterexample_equal_param_cubic_tree`, and
`small_param_spectrum_and_waveOpW_bound`.
-/

public section

namespace Papers.arxiv_2606_27083

open Asymptotics Filter Finset SimpleGraph
open scoped InnerProductSpace Topology

/-! ### 1. Spectral Wave Polynomial and Sharp Wave-Energy Amplitude Bounds -/

/-- Spectral wave-polynomial representation for `0 ≤ lam`:
$\sum_{k=0}^{\lfloor t/2 \rfloor} (-1)^k \binom{t}{2k} \lambda^k =
\mathrm{Re}(1 + i\sqrt{\lambda})^t = (1 + \lambda)^{t/2} \cos(t \arctan\sqrt{\lambda})$. -/
theorem sum_even_choose_pow_eq_re_and_cos_arctan (t : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∑ k ∈ Finset.range (t / 2 + 1), (-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ) * lam ^ k) =
        (((1 : ℂ) + Complex.I * (Real.sqrt lam : ℂ)) ^ t).re ∧
      (((1 : ℂ) + Complex.I * (Real.sqrt lam : ℂ)) ^ t).re =
        (1 + lam) ^ ((t : ℝ) / 2) * Real.cos ((t : ℝ) * Real.arctan (Real.sqrt lam)) := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam
  refine ⟨?_, ?_⟩
  · rw [add_comm (1 : ℂ) _, add_pow, Complex.re_sum]
    have hterm : ∀ j : ℕ,
        ((Complex.I * (Real.sqrt lam : ℂ)) ^ j * (1 : ℂ) ^ (t - j) * (t.choose j : ℂ)).re =
          if Even j then (-1 : ℝ) ^ (j / 2) * (t.choose j : ℝ) * Real.sqrt lam ^ j else 0 := by
      intro j
      rw [one_pow, mul_one, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, mul_assoc,
        ← Complex.ofReal_mul, mul_comm (Complex.I ^ j), Complex.re_ofReal_mul]
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev : Even (k + k) := ⟨k, rfl⟩
        rw [ite_eq_left hev, show k + k = 2 * k by omega, Nat.mul_div_right k zero_lt_two,
          pow_mul Complex.I 2 k, Complex.I_sq, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_pow, Complex.ofReal_re]
        ring
      · have hne : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
        rw [ite_eq_right hne, pow_add Complex.I (2 * k) 1, pow_one, pow_mul Complex.I 2 k,
          Complex.I_sq, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow,
          Complex.re_ofReal_mul, Complex.I_re, mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.sum_filter]
    refine Finset.sum_nbij (2 * ·)
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), even_two_mul k⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ two_ne_zero h)
      (fun j hj ↦ ?_)
      (fun k _ ↦ by rw [Nat.mul_div_right k zero_lt_two, pow_mul, hsq])
    obtain ⟨hjt, k, rfl⟩ := Finset.mem_filter.mp hj
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by rw [Finset.mem_range] at hjt; omega)),
      by dsimp only; omega⟩
  · let θ : ℝ := Real.arctan (Real.sqrt lam)
    let R : ℝ := Real.sqrt (1 + lam)
    have h1lam : 0 < 1 + lam := by linarith
    have hR_pos : 0 < R := Real.sqrt_pos.mpr h1lam
    have hRcos : R * Real.cos θ = 1 := by
      dsimp only [R, θ]
      rw [Real.cos_arctan, hsq, mul_one_div_cancel hR_pos.ne']
    have hRsin : R * Real.sin θ = Real.sqrt lam := by
      have htan : Real.sin θ / Real.cos θ = Real.sqrt lam := by
        rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan (Real.sqrt lam)
      have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_arctan_pos (Real.sqrt lam)).ne'
      calc R * Real.sin θ = (R * Real.cos θ) * (Real.sin θ / Real.cos θ) := by
            field_simp [hcos_ne]
        _ = Real.sqrt lam := by rw [hRcos, one_mul, htan]
    have hz : (1 : ℂ) + Complex.I * (Real.sqrt lam : ℂ) =
        (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      calc (1 : ℂ) + Complex.I * (Real.sqrt lam : ℂ)
          = ((R * Real.cos θ : ℝ) : ℂ) + Complex.I * ((R * Real.sin θ : ℝ) : ℂ) := by
            rw [hRcos, hRsin, Complex.ofReal_one]
        _ = (R : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by push_cast; ring
    have hRt : R ^ t = (1 + lam) ^ ((t : ℝ) / 2) := by
      dsimp only [R]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1lam.le]
      congr 1; ring
    rw [hz, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
      show (t : ℂ) * ((θ : ℂ) * Complex.I) = (((t : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hRt]

/-- One-step forward evolution of `waveOpV`: $\mathcal{V}_{t+1}^{a,b} = \mathcal{V}_t^{a,b} +
\mathcal{W}_t^{a,b}$. -/
theorem waveOpV_succ_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ) :
    waveOpV G hreg a b (t + 1) = waveOpV G hreg a b t + waveOpW G hreg a b t := by
  rw [waveOpV_eq_sum_range_waveOpW, waveOpV_eq_sum_range_waveOpW, Finset.sum_range_succ]

/-- One-step forward evolution of `waveOpW`: $\mathcal{W}_{t+1}^{a,b} = \mathcal{W}_t^{a,b} -
\Delta_G^{a,b} \mathcal{V}_t^{a,b}$. -/
theorem waveOpW_succ_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (a b : ℝ) (t : ℕ) :
    waveOpW G hreg a b (t + 1) =
      waveOpW G hreg a b t - (G.genCombLaplacianCLM hreg a b) * (waveOpV G hreg a b t) := by
  let T := G.genCombLaplacianCLM hreg a b
  let M : ℕ := (t + 1) / 2
  have hW_ext : waveOpW G hreg a b t =
      ∑ k ∈ Finset.range (M + 1), ((-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ)) • T ^ k := by
    rw [waveOpW_def]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hk; omega : t < 2 * k)]
  rw [waveOpW_def G hreg a b (t + 1), hW_ext, waveOpV_def, Finset.mul_sum]
  change ∑ k ∈ Finset.range (M + 1), ((-1 : ℝ) ^ k * ((t + 1).choose (2 * k) : ℝ)) • T ^ k =
    (∑ k ∈ Finset.range (M + 1), ((-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ)) • T ^ k) -
      ∑ j ∈ Finset.range M, T * (((-1 : ℝ) ^ j * (t.choose (2 * j + 1) : ℝ)) • T ^ j)
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, ← pow_succ', ← sub_smul]
  congr 1
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ, pow_succ]
  push_cast; ring

private lemma norm_sq_apply_le_mul_inner_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x : E, 0 ≤ ⟪T x, x⟫_ℝ) {Λ : ℝ} (hnorm : ‖T‖ ≤ Λ) (v : E) :
    ‖T v‖ ^ 2 ≤ Λ * ⟪T v, v⟫_ℝ := by
  have hcs (x y : E) : ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
    have hquad (s : ℝ) : 0 ≤ ⟪T x, x⟫_ℝ - 2 * s * ⟪T x, y⟫_ℝ + s ^ 2 * ⟪T y, y⟫_ℝ := by
      have h0 := hpos (x - s • y)
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hsym y x, real_inner_comm (T x) y] at h0
      nlinarith
    rcases eq_or_lt_of_le (hpos y) with hy0 | hy_pos
    · rw [← hy0, mul_zero]
      by_contra hne
      have hxy : ⟪T x, y⟫_ℝ ≠ 0 := fun h0 ↦ hne (by rw [h0]; norm_num)
      have hq := hquad ((⟪T x, x⟫_ℝ + 1) / (2 * ⟪T x, y⟫_ℝ))
      rw [← hy0, mul_zero, add_zero,
        show 2 * ((⟪T x, x⟫_ℝ + 1) / (2 * ⟪T x, y⟫_ℝ)) * ⟪T x, y⟫_ℝ = ⟪T x, x⟫_ℝ + 1 by
          field_simp [hxy]] at hq
      linarith
    · have hq := hquad (⟪T x, y⟫_ℝ / ⟪T y, y⟫_ℝ)
      have hclear := mul_le_mul_of_nonneg_right hq hy_pos.le
      rw [zero_mul] at hclear
      have hsimp : (⟪T x, x⟫_ℝ - 2 * (⟪T x, y⟫_ℝ / ⟪T y, y⟫_ℝ) * ⟪T x, y⟫_ℝ +
            (⟪T x, y⟫_ℝ / ⟪T y, y⟫_ℝ) ^ 2 * ⟪T y, y⟫_ℝ) * ⟪T y, y⟫_ℝ =
          ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ - ⟪T x, y⟫_ℝ ^ 2 := by
        field_simp [hy_pos.ne']; ring
      linarith
  rcases eq_or_lt_of_le (norm_nonneg (T v)) with hTv0 | hTv_pos
  · rw [← hTv0, zero_pow two_ne_zero]
    have hΛ : 0 ≤ Λ := (norm_nonneg T).trans hnorm
    exact mul_nonneg hΛ (hpos v)
  · have hid : ‖T v‖ ^ 2 = ⟪T (T v), v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, hsym (T v) v, real_inner_comm]
    have h1 : (‖T v‖ ^ 2) ^ 2 ≤ ⟪T (T v), T v⟫_ℝ * ⟪T v, v⟫_ℝ := by
      rw [hid]; exact hcs (T v) v
    have h2 : ⟪T (T v), T v⟫_ℝ ≤ Λ * ‖T v‖ ^ 2 := by
      calc ⟪T (T v), T v⟫_ℝ ≤ ‖T (T v)‖ * ‖T v‖ := real_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖T v‖) * ‖T v‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm (T v)) (norm_nonneg _)
        _ ≤ (Λ * ‖T v‖) * ‖T v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
            (norm_nonneg _)
        _ = Λ * ‖T v‖ ^ 2 := by ring
    have h3 : (‖T v‖ ^ 2) ^ 2 ≤ (Λ * ⟪T v, v⟫_ℝ) * ‖T v‖ ^ 2 :=
      h1.trans ((mul_le_mul_of_nonneg_right h2 (hpos v)).trans_eq (by ring))
    nlinarith [sq_pos_of_pos hTv_pos]

/-- Sharp $\ell^2$ operator norm bound for `waveOpW` on any $(q + 1)$-regular tree ($q \ge 1$)
under spectral nonnegativity $b(q + 1) - a \ge 2|b|\sqrt{q}$:
$\|\mathcal{W}_t^{a,b}\|_{\ell^2 \to \ell^2} \le (1 + b(q + 1) - a + 2|b|\sqrt{q})^{t/2}$. -/
theorem norm_waveOpW_le_rpow_of_spec_nonneg {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {a b : ℝ}
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) (t : ℕ) :
    ‖waveOpW G hreg a b t‖ ≤
      (1 + (b * ((q : ℝ) + 1) - a + 2 * |b| * Real.sqrt q)) ^ ((t : ℝ) / 2) := by
  let T := G.genCombLaplacianCLM hreg a b
  let Λ : ℝ := b * ((q : ℝ) + 1) - a + 2 * |b| * Real.sqrt q
  have hΛ_nn : 0 ≤ Λ := by
    dsimp only [Λ]
    have h0 : 0 ≤ 2 * |b| * Real.sqrt q := by positivity
    linarith
  have h1Λ_pos : 0 < 1 + Λ := by linarith
  have hT_sym (x y : lp (fun _ : V ↦ ℝ) 2) : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ :=
    G.inner_genCombLaplacianCLM_eq hreg a b x y
  have hT_pos (x : lp (fun _ : V ↦ ℝ) 2) : 0 ≤ ⟪T x, x⟫_ℝ :=
    (G.inner_genCombLaplacianCLM_nonneg_iff hG hq hreg a b).mpr hab x
  have hT_norm : ‖T‖ ≤ Λ := by
    rw [G.norm_genCombLaplacianCLM hG hq hreg a b,
      abs_of_nonneg (by linarith [ (by positivity : 0 ≤ 2 * |b| * Real.sqrt q)])]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  let u : ℕ → lp (fun _ : V ↦ ℝ) 2 := fun n ↦ waveOpW G hreg a b n f
  let v : ℕ → lp (fun _ : V ↦ ℝ) 2 := fun n ↦ waveOpV G hreg a b n f
  let E : ℕ → ℝ := fun n ↦ ‖u n‖ ^ 2 + ⟪T (v n), v n⟫_ℝ
  have hE_le : ∀ n : ℕ, E n ≤ (1 + Λ) ^ n * ‖f‖ ^ 2 := by
    intro n
    induction n with
    | zero =>
      dsimp only [E, u, v]
      simp [waveOpW_def, waveOpV_def]
    | succ m ih =>
      have hu_succ : u (m + 1) = u m - T (v m) := by
        dsimp only [u, v]
        rw [waveOpW_succ_eq, sub_apply, mul_apply_eq_comp]
      have hv_succ : v (m + 1) = v m + u m := by
        dsimp only [u, v]
        rw [waveOpV_succ_eq, add_apply]
      have hE_id : E (m + 1) = ‖u m‖ ^ 2 + ⟪T (u m), u m⟫_ℝ + ⟪T (v m), v m⟫_ℝ + ‖T (v m)‖ ^ 2 := by
        dsimp only [E]
        rw [hu_succ, hv_succ, ← real_inner_self_eq_norm_sq (u m - T (v m)),
          ← real_inner_self_eq_norm_sq (u m), ← real_inner_self_eq_norm_sq (T (v m))]
        simp only [map_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          hT_sym (v m) (u m), hT_sym (u m) (v m)]
        ring
      have hTu : ⟪T (u m), u m⟫_ℝ ≤ Λ * ‖u m‖ ^ 2 := by
        calc ⟪T (u m), u m⟫_ℝ ≤ ‖T (u m)‖ * ‖u m‖ := real_inner_le_norm _ _
          _ ≤ (‖T‖ * ‖u m‖) * ‖u m‖ :=
            mul_le_mul_of_nonneg_right (T.le_opNorm (u m)) (norm_nonneg _)
          _ ≤ (Λ * ‖u m‖) * ‖u m‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _))
              (norm_nonneg _)
          _ = Λ * ‖u m‖ ^ 2 := by ring
      have hTv : ‖T (v m)‖ ^ 2 ≤ Λ * ⟪T (v m), v m⟫_ℝ :=
        norm_sq_apply_le_mul_inner_of_nonneg hT_sym hT_pos hT_norm (v m)
      have hstep : E (m + 1) ≤ (1 + Λ) * E m := by
        rw [hE_id]; dsimp only [E]; linarith
      calc E (m + 1) ≤ (1 + Λ) * E m := hstep
        _ ≤ (1 + Λ) * ((1 + Λ) ^ m * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left ih h1Λ_pos.le
        _ = (1 + Λ) ^ (m + 1) * ‖f‖ ^ 2 := by rw [pow_succ']; ring
  have hu_sq : ‖u t‖ ^ 2 ≤ ((1 + Λ) ^ ((t : ℝ) / 2) * ‖f‖) ^ 2 := by
    have h1 : ‖u t‖ ^ 2 ≤ E t := by dsimp only [E]; linarith [hT_pos (v t)]
    refine (h1.trans (hE_le t)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((1 + Λ) ^ ((t : ℝ) / 2)) 2,
      ← Real.rpow_mul h1Λ_pos.le, show ((t : ℝ) / 2) * ((2 : ℕ) : ℝ) = (t : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  nlinarith [norm_nonneg (u t), mul_nonneg (Real.rpow_nonneg h1Λ_pos.le ((t : ℝ) / 2))
    (norm_nonneg f)]

private lemma sum_finset_sq_le_norm_sq {V : Type*} (S : Finset V) (f : lp (fun _ : V ↦ ℝ) 2) :
    (∑ x ∈ S, (f x) ^ 2) ≤ ‖f‖ ^ 2 := by
  classical
  let u : lp (fun _ : V ↦ ℝ) 2 := ∑ x ∈ S, lp.single 2 x (f x)
  have hu_val (z : V) : (u : V → ℝ) z = if z ∈ S then f z else 0 := by
    dsimp only [u]; rw [lp.coeFn_sum, Finset.sum_apply]; simp only [lp.coeFn_single]
    by_cases hz : z ∈ S
    · rw [ite_eq_left hz, Finset.sum_eq_single z
        (fun y _ hyz ↦ Pi.single_eq_of_ne (M := fun _ : V ↦ ℝ) hyz.symm (f y))
        (fun hnot ↦ absurd hz hnot), Pi.single_eq_same]
    · rw [ite_eq_right hz]
      exact Finset.sum_eq_zero fun y hy ↦
        Pi.single_eq_of_ne (M := fun _ : V ↦ ℝ) (fun hzy : z = y ↦ hz (hzy ▸ hy)) (f y)
  have huf : ⟪u, f⟫_ℝ = ∑ x ∈ S, (f x) ^ 2 := by
    dsimp only [u]; rw [sum_inner]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, sq]
  have huu : ⟪u, u⟫_ℝ = ∑ x ∈ S, (f x) ^ 2 := by
    conv_lhs => rw [show u = ∑ x ∈ S, lp.single 2 x (f x) from rfl]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, hu_val x, ite_eq_left hx, sq]
  have hdiff : 0 ≤ ⟪f - u, f - u⟫_ℝ := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm u f, huf, huu] at hdiff
  linarith

/-- Sharp radial kernel amplitude bound under spectral nonnegativity $b(q + 1) - a \ge 2|b|\sqrt{q}$
for all $q \ge 1$ and $r, t \in \mathbb{N}$:
$|W_{q+1}^{a,b}(r; t)| \le q^{-r/2} (1 + b(q + 1) - a + 2|b|\sqrt{q})^{t/2}$. -/
theorem abs_treeWaveKernelW_le_rpow_of_spec_nonneg {q : ℕ} (hq : 1 ≤ q) {a b : ℝ}
    (hab : 2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a) (r t : ℕ) :
    |treeWaveKernelW q a b r t| ≤
      (q : ℝ) ^ (-(r : ℝ) / 2) *
        (1 + (b * ((q : ℝ) + 1) - a + 2 * |b| * Real.sqrt q)) ^ ((t : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let Λ : ℝ := b * ((q : ℝ) + 1) - a + 2 * |b| * Real.sqrt q
  have h1Λ_pos : 0 < 1 + Λ := by
    have : 0 ≤ 2 * |b| * Real.sqrt q := by positivity
    dsimp only [Λ]; linarith
  by_cases hd : b * ((q : ℝ) + 1) - a = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have : 0 < 2 * |b| * Real.sqrt q :=
        mul_pos (mul_pos zero_lt_two (abs_pos.mpr hne)) (Real.sqrt_pos.mpr hq_pos)
      linarith
    have ha0 : a = 0 := by subst hb0; linarith
    subst hb0 ha0
    simp only [zero_mul, sub_zero, abs_zero, mul_zero, add_zero, Real.one_rpow, mul_one]
    rcases r with _ | r
    · have hW0 : treeWaveKernelW q 0 0 0 t = 1 := by
        rw [treeWaveKernelW_def, Finset.sum_eq_single 0]
        · simp [Real.discreteBesselI_zero_right]
        · intro k _ hk0; simp [zero_pow hk0]
        · simp
      rw [hW0]; norm_num
    · have hWr : treeWaveKernelW q 0 0 (r + 1) t = 0 := by
        rw [treeWaveKernelW_def]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases k with _ | k
        · simp
        · simp
      rw [hWr, abs_zero]; positivity
  · let G := SimpleGraph.regularTreeGraph (q + 1)
    let hG := SimpleGraph.isTree_regularTreeGraph (q + 1)
    let hreg := SimpleGraph.isRegularOfDegree_regularTreeGraph (q + 1)
    let x₀ := SimpleGraph.regularTreeRoot (q + 1)
    let δ : lp (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ ℝ) 2 := lp.single 2 x₀ 1
    let g : lp (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ ℝ) 2 := waveOpW G hreg a b t δ
    have hδ_norm : ‖δ‖ = 1 := by
      dsimp only [δ]
      rw [lp.norm_single (E := fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ ℝ)
        (by norm_num : (0 : ENNReal) < 2) x₀ (1 : ℝ), norm_one]
    have hg_norm : ‖g‖ ≤ (1 + Λ) ^ ((t : ℝ) / 2) := by
      calc ‖g‖ ≤ ‖waveOpW G hreg a b t‖ * ‖δ‖ := (waveOpW G hreg a b t).le_opNorm δ
        _ = ‖waveOpW G hreg a b t‖ := by rw [hδ_norm, mul_one]
        _ ≤ (1 + Λ) ^ ((t : ℝ) / 2) := norm_waveOpW_le_rpow_of_spec_nonneg G hG hq hreg hab t
    have hcard_ge : (q : ℝ) ^ r ≤ ((hG.sphereFinset x₀ r).card : ℝ) := by
      rw [hG.card_sphereFinset hreg x₀ r]
      rcases r with _ | r
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, Nat.cast_pow]
        rw [pow_succ']
        nlinarith [pow_nonneg hq_pos.le r]
    have hsphere_sum :
        (q : ℝ) ^ r * (treeWaveKernelW q a b r t) ^ 2 ≤ ((1 + Λ) ^ ((t : ℝ) / 2)) ^ 2 := by
      have hval : ∀ x ∈ hG.sphereFinset x₀ r, (g : _ → ℝ) x = treeWaveKernelW q a b r t := by
        intro x hx
        have hdist : G.dist x₀ x = r := by
          simpa only [SimpleGraph.vertexLength_def] using (hG.mem_sphereFinset_iff).mp hx
        dsimp only [g, δ]
        rw [waveOpW_single_eq_treeWaveKernelW_of_paramD_ne_zero G hG hq hreg x₀ hd x t, hdist]
      have hsum_eq : (∑ x ∈ hG.sphereFinset x₀ r, (g x) ^ 2) =
          ((hG.sphereFinset x₀ r).card : ℝ) * (treeWaveKernelW q a b r t) ^ 2 := by
        rw [Finset.sum_congr rfl fun x hx ↦ by rw [hval x hx], Finset.sum_const, nsmul_eq_mul]
      calc (q : ℝ) ^ r * (treeWaveKernelW q a b r t) ^ 2
          ≤ ((hG.sphereFinset x₀ r).card : ℝ) * (treeWaveKernelW q a b r t) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_ge (sq_nonneg _)
        _ = ∑ x ∈ hG.sphereFinset x₀ r, (g x) ^ 2 := hsum_eq.symm
        _ ≤ ‖g‖ ^ 2 := sum_finset_sq_le_norm_sq _ g
        _ ≤ ((1 + Λ) ^ ((t : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg_norm 2
    have hsq_rhs :
        (treeWaveKernelW q a b r t) ^ 2 ≤
          ((q : ℝ) ^ (-(r : ℝ) / 2) * (1 + Λ) ^ ((t : ℝ) / 2)) ^ 2 := by
      have hq_cancel : (q : ℝ) ^ r * ((q : ℝ) ^ (-(r : ℝ) / 2)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ (-(r : ℝ) / 2)) 2, ← Real.rpow_mul hq_pos.le,
          show (-(r : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(r : ℝ) by push_cast; ring, ← Real.rpow_natCast,
          ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_left hsphere_sum
        (sq_nonneg ((q : ℝ) ^ (-(r : ℝ) / 2)))
      calc (treeWaveKernelW q a b r t) ^ 2
          = ((q : ℝ) ^ (-(r : ℝ) / 2)) ^ 2 *
              ((q : ℝ) ^ r * (treeWaveKernelW q a b r t) ^ 2) := by
            linear_combination -(treeWaveKernelW q a b r t) ^ 2 * hq_cancel
        _ ≤ ((q : ℝ) ^ (-(r : ℝ) / 2)) ^ 2 * ((1 + Λ) ^ ((t : ℝ) / 2)) ^ 2 := hmul
        _ = ((q : ℝ) ^ (-(r : ℝ) / 2) * (1 + Λ) ^ ((t : ℝ) / 2)) ^ 2 := (mul_pow _ _ 2).symm
    have hrhs_nn : 0 ≤ (q : ℝ) ^ (-(r : ℝ) / 2) * (1 + Λ) ^ ((t : ℝ) / 2) := by positivity
    rw [← sq_abs] at hsq_rhs
    nlinarith [abs_nonneg (treeWaveKernelW q a b r t)]

/-- Exact continuous spectrum `[0, 4 * b * √q]` and sharp $\ell^2$ operator norm bound
`‖waveOpW G hreg (b * (q + 1 - 2 * √q)) b t‖ ≤ (1 + 4 * b * √q) ^ (t / 2)` in the boundary
parameter regime on any `(q + 1)`-regular tree (`1 ≤ q`, `0 ≤ b`). -/
theorem boundary_spectrum_and_norm_waveOpW_le {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {b : ℝ}
    (hb : 0 ≤ b) (t : ℕ) :
    spectrum ℝ (G.genCombLaplacianCLM hreg (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b) =
        Set.Icc 0 (4 * b * Real.sqrt q) ∧
      ‖waveOpW G hreg (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b t‖ ≤
        (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) := by
  have hab_eq :
      b * ((q : ℝ) + 1) - b * ((q : ℝ) + 1 - 2 * Real.sqrt q) = 2 * |b| * Real.sqrt q := by
    rw [abs_of_nonneg hb]; ring
  refine ⟨?_, (norm_waveOpW_le_rpow_of_spec_nonneg G hG hq hreg hab_eq.symm.le t).trans_eq ?_⟩
  · rw [G.spectrum_genCombLaplacianCLM hG hq hreg, hab_eq, abs_of_nonneg hb]
    congr 1 <;> ring
  · rw [hab_eq, abs_of_nonneg hb]; congr 1; ring

/-- Pointwise amplitude bound `|treeWaveKernelW 1 0 b r t| ≤ (1 + 4 * b) ^ (t / 2)` (`0 ≤ b`). -/
theorem abs_boundaryWaveKernelW_one_le_pow {b : ℝ} (hb : 0 ≤ b) (r t : ℕ) :
    |treeWaveKernelW 1 0 b r t| ≤ (1 + 4 * b) ^ ((t : ℝ) / 2) := by
  have hab : 2 * |b| * Real.sqrt (1 : ℕ) ≤ b * (((1 : ℕ) : ℝ) + 1) - 0 := by
    rw [Nat.cast_one, Real.sqrt_one, abs_of_nonneg hb]; linarith
  refine (abs_treeWaveKernelW_le_rpow_of_spec_nonneg le_rfl hab r t).trans_eq ?_
  rw [Nat.cast_one, Real.sqrt_one, Real.one_rpow, one_mul, abs_of_nonneg hb]
  congr 1; ring

/-- Sharp pointwise amplitude bound
`|W_{q+1}^{b(q+1-2√q), b}(r; t)| ≤ q ^ (-r / 2) * (1 + 4 * b * √q) ^ (t / 2)` for all `1 ≤ q`,
`0 ≤ b`, and `r, t : ℕ`. -/
theorem abs_boundaryWaveKernelW_le_pow {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 ≤ b) (r t : ℕ) :
    |treeWaveKernelW q (b * ((q : ℝ) + 1 - 2 * Real.sqrt q)) b r t| ≤
      (q : ℝ) ^ (-(r : ℝ) / 2) * (1 + 4 * b * Real.sqrt q) ^ ((t : ℝ) / 2) := by
  have hab :
      2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - b * ((q : ℝ) + 1 - 2 * Real.sqrt q) := by
    rw [abs_of_nonneg hb]; linarith
  refine (abs_treeWaveKernelW_le_rpow_of_spec_nonneg hq hab r t).trans_eq ?_
  rw [abs_of_nonneg hb]; congr 2; ring

/-! ### 2. Spectral Growth Comparisons and Small-Parameter Equal-Parameter Regime -/

/-- Strict spectral growth-base comparisons for `2 ≤ q`: the standard combinatorial Laplacian
growth base `2 + q + 2 * √q` strictly exceeds the boundary growth base `1 + 4 * √q`, and the
probabilistic Laplacian spectral maximum `1 + 2 * √q / (q + 1)` is strictly smaller than the
combinatorial Laplacian spectral maximum `q + 1 + 2 * √q`. -/
theorem comb_vs_boundary_and_probabilistic_spec_max {q : ℕ} (hq : 2 ≤ q) :
    1 + 4 * Real.sqrt q < 2 + (q : ℝ) + 2 * Real.sqrt q ∧
      1 + 2 * Real.sqrt q / ((q : ℝ) + 1) < (q : ℝ) + 1 + 2 * Real.sqrt q := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  refine ⟨?_, ?_⟩
  · have hpos : 0 < (Real.sqrt q - 1) ^ 2 := by
      have hgt1 : 1 < Real.sqrt q := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      exact sq_pos_of_pos (by linarith)
    nlinarith
  · have hdiv_le : 2 * Real.sqrt q / ((q : ℝ) + 1) ≤ 2 * Real.sqrt q :=
      div_le_self (by positivity) (by linarith)
    linarith

/-- Characterization of spectral nonnegativity for equal positive parameters `a = b > 0` on a
`(q + 1)`-regular tree (`1 ≤ q`): `2 * |a| * √q ≤ a * (q + 1) - a` holds if and only if `4 ≤ q`. -/
theorem equal_param_spec_nonneg_iff {q : ℕ} (hq : 1 ≤ q) {a : ℝ} (ha : 0 < a) :
    (2 * |a| * Real.sqrt q ≤ a * ((q : ℝ) + 1) - a) ↔ 4 ≤ q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [abs_of_pos ha, show a * ((q : ℝ) + 1) - a = a * (q : ℝ) by ring]
  constructor
  · intro hle
    have hq_ge : 2 * Real.sqrt q ≤ (q : ℝ) := by
      have := (mul_le_mul_iff_right₀ ha).mp (by linarith : a * (2 * Real.sqrt q) ≤ a * (q : ℝ))
      exact this
    have hsq := pow_le_pow_left₀ (by positivity) hq_ge 2
    rw [mul_pow, Real.sq_sqrt hq_pos.le] at hsq
    have hq4 : (4 : ℝ) ≤ (q : ℝ) := by nlinarith
    exact_mod_cast hq4
  · intro hq4
    have hq4_real : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    have hsq : (2 * Real.sqrt q) ^ 2 ≤ (q : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_pos.le]; nlinarith
    have hle : 2 * Real.sqrt q ≤ (q : ℝ) := by nlinarith [Real.sqrt_nonneg q]
    nlinarith

/-- Concrete counterexample on the homogeneous cubic tree `SimpleGraph.regularTreeGraph 3`
(`q = 2`): for every `0 < a`, equal parameters `a = b` violate spectral nonnegativity and place the
strictly negative endpoint `a * (2 - 2 * √2)` inside the $\ell^2$ spectrum of
`G.genCombLaplacianCLM hreg a a`. -/
theorem counterexample_equal_param_cubic_tree {a : ℝ} (ha : 0 < a) :
    let G := SimpleGraph.regularTreeGraph 3
    let hreg := SimpleGraph.isRegularOfDegree_regularTreeGraph 3
    ¬ (2 * |a| * Real.sqrt (2 : ℕ) ≤ a * (((2 : ℕ) : ℝ) + 1) - a) ∧
      a * (2 - 2 * Real.sqrt 2) ∈ spectrum ℝ (G.genCombLaplacianCLM hreg a a) ∧
      a * (2 - 2 * Real.sqrt 2) < 0 := by
  dsimp only
  have hnot : ¬ (2 * |a| * Real.sqrt (2 : ℕ) ≤ a * (((2 : ℕ) : ℝ) + 1) - a) := by
    rw [equal_param_spec_nonneg_iff (by omega : 1 ≤ 2) ha]; omega
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  refine ⟨hnot, ?_, mul_neg_of_pos_of_neg ha (by linarith)⟩
  rw [(SimpleGraph.regularTreeGraph 3).spectrum_genCombLaplacianCLM
    (SimpleGraph.isTree_regularTreeGraph 3) (by omega : 1 ≤ 2)
    (SimpleGraph.isRegularOfDegree_regularTreeGraph 3) a a, abs_of_pos ha]
  refine Set.mem_Icc.mpr ⟨?_, ?_⟩ <;> push_cast <;> nlinarith

/-- Small-parameter spectral localization in `[0, δ)` and sharp `(1 + δ) ^ (t / 2)` operator-norm
and radial kernel bounds on any `(q + 1)`-regular tree (`4 ≤ q`, `0 < δ`,
`a = b ∈ (0, δ / (q + 2 * √q))`). -/
theorem small_param_spectrum_and_waveOpW_bound {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 4 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {δ : ℝ}
    (hδ : 0 < δ) :
    (Set.Ioo 0 (δ / ((q : ℝ) + 2 * Real.sqrt q))).Nonempty ∧
      ∀ a ∈ Set.Ioo 0 (δ / ((q : ℝ) + 2 * Real.sqrt q)),
        2 * |a| * Real.sqrt q ≤ a * ((q : ℝ) + 1) - a ∧
        spectrum ℝ (G.genCombLaplacianCLM hreg a a) ⊆ Set.Ico 0 δ ∧
        (∀ t : ℕ, ‖waveOpW G hreg a a t‖ ≤ (1 + δ) ^ ((t : ℝ) / 2)) ∧
        ∀ r t : ℕ, |treeWaveKernelW q a a r t| ≤
          (q : ℝ) ^ (-(r : ℝ) / 2) * (1 + δ) ^ ((t : ℝ) / 2) := by
  have hden_pos : 0 < (q : ℝ) + 2 * Real.sqrt q := by positivity
  refine ⟨⟨δ / (2 * ((q : ℝ) + 2 * Real.sqrt q)), by positivity,
    (div_lt_div_iff₀ (by positivity) hden_pos).mpr (by nlinarith)⟩, fun a ha ↦ ?_⟩
  rcases Set.mem_Ioo.mp ha with ⟨ha_pos, ha_lt⟩
  have ha_mul : a * ((q : ℝ) + 2 * Real.sqrt q) < δ := (lt_div_iff₀ hden_pos).mp ha_lt
  have hab : 2 * |a| * Real.sqrt q ≤ a * ((q : ℝ) + 1) - a :=
    (equal_param_spec_nonneg_iff (by omega) ha_pos).mpr hq
  have hbase_le (t : ℕ) :
      (1 + (a * ((q : ℝ) + 1) - a + 2 * |a| * Real.sqrt q)) ^ ((t : ℝ) / 2) ≤
        (1 + δ) ^ ((t : ℝ) / 2) := by
    rw [abs_of_pos ha_pos,
      show a * ((q : ℝ) + 1) - a + 2 * a * Real.sqrt q = a * ((q : ℝ) + 2 * Real.sqrt q) by ring]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  refine ⟨hab, ?_, fun t ↦ (norm_waveOpW_le_rpow_of_spec_nonneg G hG (by omega) hreg hab t).trans
    (hbase_le t), fun r t ↦ ?_⟩
  · rw [G.spectrum_genCombLaplacianCLM hG (by omega) hreg a a, abs_of_pos ha_pos]
    exact fun μ hμ ↦ Set.mem_Ico.mpr ⟨by
      have hnn := hab; rw [abs_of_pos ha_pos] at hnn; linarith [(Set.mem_Icc.mp hμ).1],
      by nlinarith [(Set.mem_Icc.mp hμ).2]⟩
  · exact (abs_treeWaveKernelW_le_rpow_of_spec_nonneg (by omega) hab r t).trans
      (mul_le_mul_of_nonneg_left (hbase_le t) (by positivity))

/-- Concrete quintic-tree specialization on `SimpleGraph.regularTreeGraph 5` (`q = 4`,
`a = b = 1 / 100`, `δ = 1 / 10`), verifying exact spectrum `[0, 2 / 25] ⊆ [0, 1 / 10)` and
`(1 + 1 / 10) ^ (t / 2)` operator-norm and radial kernel bounds. -/
theorem small_param_quintic_tree_witness :
    let G := SimpleGraph.regularTreeGraph 5
    let hreg := SimpleGraph.isRegularOfDegree_regularTreeGraph 5
    (1 / 100 : ℝ) ∈ Set.Ioo 0 ((1 / 10 : ℝ) / (((4 : ℕ) : ℝ) + 2 * Real.sqrt (4 : ℕ))) ∧
      spectrum ℝ (G.genCombLaplacianCLM hreg (1 / 100) (1 / 100)) = Set.Icc 0 (2 / 25) ∧
      spectrum ℝ (G.genCombLaplacianCLM hreg (1 / 100) (1 / 100)) ⊆ Set.Ico 0 (1 / 10) ∧
      (∀ t : ℕ, ‖waveOpW G hreg (1 / 100) (1 / 100) t‖ ≤ (1 + 1 / 10 : ℝ) ^ ((t : ℝ) / 2)) ∧
      ∀ r t : ℕ, |treeWaveKernelW 4 (1 / 100) (1 / 100) r t| ≤
        (4 : ℝ) ^ (-(r : ℝ) / 2) * (1 + 1 / 10 : ℝ) ^ ((t : ℝ) / 2) := by
  dsimp only
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hmem :
      (1 / 100 : ℝ) ∈ Set.Ioo 0 ((1 / 10 : ℝ) / (((4 : ℕ) : ℝ) + 2 * Real.sqrt (4 : ℕ))) := by
    rw [hsqrt4]; norm_num
  have hgen := (small_param_spectrum_and_waveOpW_bound (SimpleGraph.regularTreeGraph 5)
    (SimpleGraph.isTree_regularTreeGraph 5) le_rfl
    (SimpleGraph.isRegularOfDegree_regularTreeGraph 5) (by norm_num : (0 : ℝ) < 1 / 10)).2
    (1 / 100) hmem
  refine ⟨hmem, ?_, hgen.2.1, hgen.2.2.1, hgen.2.2.2⟩
  rw [(SimpleGraph.regularTreeGraph 5).spectrum_genCombLaplacianCLM
    (SimpleGraph.isTree_regularTreeGraph 5) (by omega : 1 ≤ 4)
    (SimpleGraph.isRegularOfDegree_regularTreeGraph 5) (1 / 100) (1 / 100), hsqrt4]
  congr 1 <;> norm_num

/-! ### 3. Large-$q$ Asymptotics for the Probabilistic Boundary Wave Kernel -/

private lemma discreteBesselJ_prob_bounds {n t q : ℕ} (ht : 2 * n ≤ t) (hq : 1 ≤ q) :
    let u : ℝ := Real.sqrt q / ((q : ℝ) + 1)
    let cJ : ℝ := boundaryParamJ q (1 / ((q : ℝ) + 1))
    |Real.discreteBesselJ cJ (2 * n) t - (t.choose (2 * n) : ℝ) * u ^ n| ≤
      (∑ j ∈ Finset.range ((t - 2 * n) / 2),
        (t.choose (2 * n + 2 * (j + 1)) : ℝ) * ((2 * n + 2 * (j + 1)).choose (j + 1) : ℝ)) *
        u ^ (n + 1) ∧
    |Real.discreteBesselJ cJ (2 * n) t| ≤
      (∑ m ∈ Finset.range ((t - 2 * n) / 2 + 1),
        (t.choose (2 * n + 2 * m) : ℝ) * ((2 * n + 2 * m).choose m : ℝ)) * u ^ n := by
  dsimp only
  set u : ℝ := Real.sqrt q / ((q : ℝ) + 1)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 := (div_le_one hq1_pos).mpr
    (by nlinarith [Real.sq_sqrt hq_pos.le, sq_nonneg (Real.sqrt q - 1)])
  have hcJ2 : (boundaryParamJ q (1 / ((q : ℝ) + 1)) / 2) ^ 2 = u := by
    rw [boundaryParamJ_div_two_sq hq (by positivity)]; dsimp only [u]; ring
  have hterm_le : ∀ m : ℕ,
      |(-1 : ℝ) ^ m * (t.choose (2 * n + 2 * m) : ℝ) * ((2 * n + 2 * m).choose m : ℝ) *
          (boundaryParamJ q (1 / ((q : ℝ) + 1)) / 2) ^ (2 * m + 2 * n)| =
        (t.choose (2 * n + 2 * m) : ℝ) * ((2 * n + 2 * m).choose m : ℝ) * (u ^ n * u ^ m) := by
    intro m
    rw [show 2 * m + 2 * n = 2 * (n + m) by omega, pow_mul, hcJ2, pow_add, abs_mul, abs_mul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (mul_pos (pow_pos hu_pos _) (pow_pos hu_pos _))]
  refine ⟨?_, ?_⟩
  · rw [Real.discreteBesselJ_eq_sum_choose _ ht, Finset.sum_range_succ']
    have h0 : (-1 : ℝ) ^ 0 * (t.choose (2 * n + 2 * 0) : ℝ) * ((2 * n + 2 * 0).choose 0 : ℝ) *
        (boundaryParamJ q (1 / ((q : ℝ) + 1)) / 2) ^ (2 * 0 + 2 * n) =
        (t.choose (2 * n) : ℝ) * u ^ n := by
      simp only [pow_zero, one_mul, mul_zero, add_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, mul_one, pow_mul, hcJ2]
    rw [h0, add_sub_cancel_right, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [hterm_le (j + 1),
      show u ^ n * u ^ (j + 1) = u ^ (n + 1) * u ^ j by rw [pow_succ, pow_succ']; ring,
      ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hu_pos.le hu_le) (by positivity)).trans_eq
      (mul_one _)
  · rw [Real.discreteBesselJ_eq_sum_choose _ ht, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [hterm_le m, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hu_pos.le hu_le) (by positivity)).trans_eq
      (mul_one _)

/-- Large-`q` asymptotic expansion of `J_{2r + 4ℓ}^{c_J}(t)` at `b = 1 / (q + 1)` for
`2 * r + 4 * ℓ ≤ t`. -/
theorem discreteBesselJ_probabilistic_boundary_large_q_isBigO {r ℓ t : ℕ}
    (ht : 2 * r + 4 * ℓ ≤ t) :
    (fun q : ℕ ↦
        Real.discreteBesselJ (boundaryParamJ q (1 / ((q : ℝ) + 1))) (2 * r + 4 * ℓ) t -
          (t.choose (2 * r + 4 * ℓ) : ℝ) *
            (Real.sqrt q / ((q : ℝ) + 1)) ^ (r + 2 * ℓ)) =O[Filter.atTop]
      fun q : ℕ ↦ (Real.sqrt q / ((q : ℝ) + 1)) ^ (r + 2 * ℓ + 1) := by
  let n : ℕ := r + 2 * ℓ
  have h2n : 2 * r + 4 * ℓ = 2 * n := by omega
  refine Asymptotics.isBigO_iff.mpr
    ⟨∑ j ∈ Finset.range ((t - 2 * n) / 2),
      (t.choose (2 * n + 2 * (j + 1)) : ℝ) * ((2 * n + 2 * (j + 1)).choose (j + 1) : ℝ), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with q hq
  rw [h2n, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (discreteBesselJ_prob_bounds (h2n ▸ ht) hq).1

/-- Large-`q` asymptotic expansion of the probabilistic boundary wave kernel: for fixed `r, t : ℕ`
with `2 * r ≤ t`, `W_{q+1}^{1 - 2√q / (q + 1), 1 / (q + 1)}(r; t) = t.choose (2 * r) *
(q + 1) ^ (-r) * (1 + O((√q)⁻¹))` as `q → ∞`. -/
theorem probabilistic_boundaryWaveKernelW_large_q_isBigO {r t : ℕ} (ht : 2 * r ≤ t) :
    (fun q : ℕ ↦
        treeWaveKernelW q (1 - 2 * Real.sqrt q / ((q : ℝ) + 1)) (1 / ((q : ℝ) + 1)) r t -
          (t.choose (2 * r) : ℝ) * ((q : ℝ) + 1) ^ (-(r : ℤ))) =O[Filter.atTop]
      fun q : ℕ ↦ ((q : ℝ) + 1) ^ (-(r : ℤ)) * (Real.sqrt q)⁻¹ := by
  let K₀ : ℝ := ∑ j ∈ Finset.range ((t - 2 * r) / 2),
    (t.choose (2 * r + 2 * (j + 1)) : ℝ) * ((2 * r + 2 * (j + 1)).choose (j + 1) : ℝ)
  let B_ℓ : ℕ → ℝ := fun ℓ ↦
    ∑ m ∈ Finset.range ((t - 2 * (r + 2 * ℓ)) / 2 + 1),
      (t.choose (2 * (r + 2 * ℓ) + 2 * m) : ℝ) * ((2 * (r + 2 * ℓ) + 2 * m).choose m : ℝ)
  refine Asymptotics.isBigO_iff.mpr ⟨K₀ + ∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4), B_ℓ ℓ, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with q hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  let u : ℝ := Real.sqrt q / ((q : ℝ) + 1)
  have hu_inv : u ≤ (Real.sqrt q)⁻¹ := by
    dsimp only [u]; rw [inv_eq_one_div, div_le_div_iff₀ hq1_pos hsq_pos]
    nlinarith [Real.sq_sqrt hq_pos.le]
  have hqr_u : ∀ k : ℕ, (q : ℝ) ^ (-(k : ℝ) / 2) * u ^ k = (((q : ℝ) + 1) ^ k)⁻¹ := fun k ↦ by
    dsimp only [u]
    rw [show -(k : ℝ) / 2 = (-(1 / 2 : ℝ)) * (k : ℝ) by ring, Real.rpow_mul hq_pos.le,
      Real.rpow_natCast, Real.rpow_neg hq_pos.le, ← Real.sqrt_eq_rpow, div_pow, ← mul_div_assoc,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero k hsq_pos.ne'), one_div]
  rw [show 1 - 2 * Real.sqrt q / ((q : ℝ) + 1) =
        (1 / ((q : ℝ) + 1)) * ((q : ℝ) + 1 - 2 * Real.sqrt q) by field_simp [hq1_pos.ne'],
    treeWaveKernelW_boundary_eq hq (by positivity) r t, boundaryWaveKernelWJ_def,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    show (t.choose (2 * r) : ℝ) * ((q : ℝ) + 1) ^ (-(r : ℤ)) =
      (q : ℝ) ^ (-(r : ℝ) / 2) * ((t.choose (2 * r) : ℝ) * u ^ r) by
      rw [zpow_neg, zpow_natCast, ← hqr_u r]; ring]
  let cJ : ℝ := boundaryParamJ q (1 / ((q : ℝ) + 1))
  have h0_bound :
      |(q : ℝ) ^ (-(r : ℝ) / 2) * (Real.discreteBesselJ cJ (2 * r) t -
          (t.choose (2 * r) : ℝ) * u ^ r)| ≤
        K₀ * (((q : ℝ) + 1) ^ (-(r : ℤ)) * (Real.sqrt q)⁻¹) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq_pos (-(r : ℝ) / 2))]
    have h1 := mul_le_mul_of_nonneg_left (discreteBesselJ_prob_bounds ht hq).1
      (Real.rpow_pos_of_pos hq_pos (-(r : ℝ) / 2)).le
    have hrew : (q : ℝ) ^ (-(r : ℝ) / 2) * (K₀ * u ^ (r + 1)) =
        K₀ * (((q : ℝ) + 1) ^ (-(r : ℤ)) * u) := by
      rw [pow_succ, show (q : ℝ) ^ (-(r : ℝ) / 2) * (K₀ * (u ^ r * u)) =
        K₀ * (((q : ℝ) ^ (-(r : ℝ) / 2) * u ^ r) * u) by ring, hqr_u r, zpow_neg, zpow_natCast]
    exact (h1.trans_eq hrew).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_inv (by positivity))
        (by dsimp only [K₀]; positivity))
  have hsum_bound :
      |((q : ℝ) - 1) * ∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
          (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t| ≤
        (∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4), B_ℓ ℓ) *
          (((q : ℝ) + 1) ^ (-(r : ℤ)) * (Real.sqrt q)⁻¹) := by
    have hqm1 : 0 ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    rw [abs_mul, abs_of_nonneg hqm1, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hqm1).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓ_le : 2 * (r + 2 * ℓ) ≤ t := by have := (Finset.mem_Icc.mp hℓ).2; omega
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hJ_abs : |Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t| ≤ B_ℓ ℓ * u ^ (r + 2 * ℓ) := by
      rw [show 2 * r + 4 * ℓ = 2 * (r + 2 * ℓ) by omega]
      exact (discreteBesselJ_prob_bounds hℓ_le hq).2
    have hdecay : ((q : ℝ) - 1) * (((q : ℝ) + 1) ^ (r + 2 * ℓ))⁻¹ ≤
        ((q : ℝ) + 1) ^ (-(r : ℤ)) * (Real.sqrt q)⁻¹ := by
      rw [pow_add, mul_inv, zpow_neg, zpow_natCast,
        show ((q : ℝ) - 1) * ((((q : ℝ) + 1) ^ r)⁻¹ * (((q : ℝ) + 1) ^ (2 * ℓ))⁻¹) =
          (((q : ℝ) + 1) ^ r)⁻¹ * (((q : ℝ) - 1) / ((q : ℝ) + 1) ^ (2 * ℓ)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdiv : ((q : ℝ) - 1) / ((q : ℝ) + 1) ^ (2 * ℓ) ≤ ((q : ℝ) + 1)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have hp : ((q : ℝ) + 1) ^ 2 ≤ ((q : ℝ) + 1) ^ (2 * ℓ) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        calc (q : ℝ) - 1 ≤ (q : ℝ) + 1 := by linarith
          _ = ((q : ℝ) + 1)⁻¹ * ((q : ℝ) + 1) ^ 2 := by field_simp [hq1_pos.ne']
          _ ≤ ((q : ℝ) + 1)⁻¹ * ((q : ℝ) + 1) ^ (2 * ℓ) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
      exact hdiv.trans (inv_anti₀ hsq_pos
        (by nlinarith [Real.sq_sqrt hq_pos.le, sq_nonneg (Real.sqrt q - 1)]))
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_abs (by positivity))
      hqm1).trans ?_
    rw [show ((q : ℝ) - 1) * ((q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) *
          (B_ℓ ℓ * u ^ (r + 2 * ℓ))) =
        B_ℓ ℓ * (((q : ℝ) - 1) * ((q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * u ^ (r + 2 * ℓ)))
        by ring, hqr_u (r + 2 * ℓ)]
    exact mul_le_mul_of_nonneg_left hdecay (by dsimp only [B_ℓ]; positivity)
  rw [show (q : ℝ) ^ (-(r : ℝ) / 2) * Real.discreteBesselJ cJ (2 * r) t -
        ((q : ℝ) - 1) * (∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
          (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t) -
        (q : ℝ) ^ (-(r : ℝ) / 2) * ((t.choose (2 * r) : ℝ) * u ^ r) =
      (q : ℝ) ^ (-(r : ℝ) / 2) *
          (Real.discreteBesselJ cJ (2 * r) t - (t.choose (2 * r) : ℝ) * u ^ r) -
        ((q : ℝ) - 1) * (∑ ℓ ∈ Finset.Icc 1 ((t - 2 * r) / 4),
          (q : ℝ) ^ (-((r + 2 * ℓ : ℕ) : ℝ) / 2) * Real.discreteBesselJ cJ (2 * r + 4 * ℓ) t) by
    ring]
  exact ((abs_sub _ _).trans (add_le_add h0_bound hsum_bound)).trans_eq (by ring)

/-- For `1 ≤ r` and fixed `t : ℕ`, `W_{q+1}^{1 - 2√q / (q + 1), 1 / (q + 1)}(r; t) → 0` as
`q → ∞`. -/
theorem tendsto_probabilistic_boundaryWaveKernelW_large_q_zero {r t : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun q : ℕ ↦
        treeWaveKernelW q (1 - 2 * Real.sqrt q / ((q : ℝ) + 1)) (1 / ((q : ℝ) + 1)) r t)
      Filter.atTop (nhds 0) := by
  by_cases ht : 2 * r ≤ t
  · obtain ⟨C, hC⟩ :=
      Asymptotics.isBigO_iff.mp (probabilistic_boundaryWaveKernelW_large_q_isBigO ht)
    let M_c : ℝ := (t.choose (2 * r) : ℝ) + |C|
    have hlim0 : Filter.Tendsto (fun q : ℕ ↦ M_c * ((q : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun q : ℕ ↦ ((q : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa [mul_zero] using h1.const_mul M_c
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [Filter.eventually_ge_atTop 1, hC] with q hq hqC
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hq1_ge1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith
    have hzpow_le : ((q : ℝ) + 1) ^ (-(r : ℤ)) ≤ ((q : ℝ) + 1)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) (by simpa only [pow_one] using pow_le_pow_right₀ hq1_ge1 hr)
    have hinv_sq : (Real.sqrt q)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ ((Real.le_sqrt zero_le_one hq_pos.le).mpr (by exact_mod_cast hq))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hqC
    let lead_q : ℝ := (t.choose (2 * r) : ℝ) * ((q : ℝ) + 1) ^ (-(r : ℤ))
    have hlead : |lead_q| ≤ (t.choose (2 * r) : ℝ) * ((q : ℝ) + 1)⁻¹ := by
      dsimp only [lead_q]; rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hzpow_le (Nat.cast_nonneg _)
    let W_q : ℝ := treeWaveKernelW q (1 - 2 * Real.sqrt q / ((q : ℝ) + 1)) (1 / ((q : ℝ) + 1)) r t
    have herr : |W_q - lead_q| ≤ |C| * ((q : ℝ) + 1)⁻¹ :=
      (hqC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul hzpow_le hinv_sq (by positivity) (by positivity)) (abs_nonneg C)).trans_eq
          (by ring))
    rw [Real.norm_eq_abs]
    have htri := abs_add_le (W_q - lead_q) lead_q
    rw [sub_add_cancel] at htri; dsimp only [M_c, W_q] at htri herr ⊢; linarith
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun q ↦
      (treeWaveKernelW_eq_zero_of_lt q _ _ (by omega)).symm)

end Papers.arxiv_2606_27083
