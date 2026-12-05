module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiseok Chae, Donghwan Kim, "Understanding
   Schedule-Free Methods in Nonconvex Optimization: Rate Guarantees and Escaping Saddles",
   arXiv:2607.09167 (v1), https://arxiv.org/abs/2607.09167. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2607_09167.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Log-Concave Schedules, Inactive-Phase Threshold, and Discrete Lyapunov Descent

Formalization of positive log-concave sequence properties (`lemmata_bag.tex`, Appendix A.4;
reusing `PaperLib.Combinatorics.Enumerative.LogConcaveSeq.IsLogConcaveSeq`), warmup and
decoupled averaging-rate monotonicity, decay bounds, and the sharp inactive-phase threshold
(`appx.tex` Appendix D), together with the discrete Lyapunov coefficients, auxiliary inequalities,
and pathwise and deterministic one-step Lyapunov descent inequalities (`appx.tex` Appendix E and
Section 4) from Chae and Kim (`arXiv:2607.09167v1`), proved in Lean under standard Lean axioms.

## Main declarations

* Positive log-concave sequences: `IsPosLogConcaveSeq` (`isPosLogConcaveSeq_def`,
  `isPosLogConcaveSeq_iff`, `isPosLogConcaveSeq_iff_div`, delegating to
  `_root_.IsLogConcaveSeq`), closure under constants, positive affine functions, pointwise
  products, and pointwise minima (`isPosLogConcaveSeq_const`, `linear_logConcave_ineq`,
  `isPosLogConcaveSeq_linear`, `IsPosLogConcaveSeq.mul`, `IsPosLogConcaveSeq.min`), and
  prefix-ratio monotonicity (`antitone_normalized_prefix_sum_of_isPosLogConcaveSeq`).
* Warmup and averaging schedules: `antitone_avgRateTilde_of_isPosLogConcaveSeq`,
  `antitone_avgRate_of_isPosLogConcaveSeq`, `isPosLogConcaveSeq_warmupLr`,
  `antitone_avgRate_warmupLr`, exact decay formulas (`avgRateTilde_warmupLr_of_le`,
  `avgRateTilde_warmupLr_of_ge`), and global upper bounds (`avgRateTilde_warmupLr_le`,
  `avgRate_warmupLr_le`).
* Sharp inactive-phase characterization: `inactiveThreshold`, `inactiveThreshold_ge_neg_one`,
  `avgRate_warmupLr_eq_one_iff`, `avgRate_warmupLr_lt_one_iff`, `inactivePhaseEnd`,
  `inactive_phase_iterates_eq`, `inactive_phase_y_step`, and
  `erratum_inactive_phase_step_at_k0_add_one`.
* Discrete Lyapunov coefficients and descent: `lyapCoeff`, `lyapPotential`, `lyapD`, `lyapG`,
  `lyapS`, `lyapNoiseDir`, coefficient bounds (`lyapCoeff_nonneg`, `lyapCoeff_le_of_eq`, `lyapS_eq`,
  `lyapG_le`, `lyapD_nonpos`), and one-step descent inequalities (`lyapPotential_step_le_of_ge`,
  `lyapPotential_succ_sub_le_of_ge`, `lyapPotential_succ_sub_le_of_lt`,
  `sfgd_lyapPotential_succ_sub_le_of_ge`, `sfgd_lyapPotential_succ_sub_le_of_lt`,
  `sfsgd_lyapPotential_succ_sub_le_of_ge`, `sfsgd_lyapPotential_succ_sub_le_of_lt`).

## Source correspondence

From `lemmata_bag.tex`, `appx.tex`, and `main.tex`:
* `\Cref{defn:log-concave}` (`\eqref{eqn:defn-log-concave}`): `IsPosLogConcaveSeq`,
  `isPosLogConcaveSeq_iff_div`.
* `\Cref{lem:log-concave-preserving}`: `isPosLogConcaveSeq_const`, `linear_logConcave_ineq`,
  `isPosLogConcaveSeq_linear`, `IsPosLogConcaveSeq.mul`, `IsPosLogConcaveSeq.min`.
* `\Cref{lem:log-concave-decr}`: `antitone_normalized_prefix_sum_of_isPosLogConcaveSeq`.
* `\Cref{prop:avg-rate-monotone}`, `\Cref{prop:asmp-4-is-logconcave}`,
  `\Cref{cor:avg-rate-monotone}`: `antitone_avgRateTilde_of_isPosLogConcaveSeq`,
  `antitone_avgRate_of_isPosLogConcaveSeq`, `isPosLogConcaveSeq_warmupLr`,
  `antitone_avgRate_warmupLr`.
* `\eqref{eqn:avg-rate-decay-rate-small}`, `\eqref{eqn:avg-rate-decay-rate}`,
  `\eqref{eqn:c-tilde-upper-bound}`, `\eqref{eqn:avg-rate-upper-bound}`:
  `avgRateTilde_warmupLr_of_le`, `avgRateTilde_warmupLr_of_ge`, `avgRateTilde_warmupLr_le`,
  `avgRate_warmupLr_le`.
* `\Cref{prop:inactive-phase}` (`\eqref{eqn:k-thres}`): `inactiveThreshold`,
  `avgRate_warmupLr_eq_one_iff`, `inactive_phase_iterates_eq`, `inactive_phase_y_step`.
* `\eqref{eqn:lyap-coeffs}`, `\eqref{eqn:35}`, `\eqref{eqn:Dk}`, `\eqref{eqn:Gk}`, `\eqref{eqn:Sk}`,
  `\eqref{eqn:lyapunov-potentials}`, `\eqref{eqn:discrete_lyap_potential}`:
  `lyapCoeff`, `lyapD`, `lyapG`, `lyapS`, `lyapPotential`.
* `\Cref{lem:nonnegative-lyap-coeff}`, `\eqref{eqn:798}`, `\eqref{eqn:393}`, `\Cref{lem:Gk-bound}`,
  `\Cref{lem:Dk-negative}`: `lyapCoeff_nonneg`, `lyapCoeff_le_of_eq`, `lyapS_eq`, `lyapG_le`,
  `lyapD_nonpos`.
* `\Cref{prop:appx-lyapunov-descent}`, `\Cref{prop:lyapunov-descent}` (pathwise and deterministic
  one-step inequalities from which conditional expectations yield `\eqref{eqn:lyapunov-descent}`
  and `\eqref{eqn:simple-descent}`): `lyapPotential_succ_sub_le_of_ge`,
  `lyapPotential_succ_sub_le_of_lt`, `sfgd_lyapPotential_succ_sub_le_of_ge`,
  `sfgd_lyapPotential_succ_sub_le_of_lt`, `sfsgd_lyapPotential_succ_sub_le_of_ge`,
  `sfsgd_lyapPotential_succ_sub_le_of_lt`.

## Formalization Notes

In `appx.tex` (`\Cref{prop:inactive-phase}`), the second conclusion states that
$\mathbf{x}_k = \mathbf{z}_k = \mathbf{y}_k$ and
$\mathbf{y}_{k+1} = \mathbf{y}_k - \gamma_k \mathbf{g}_k$ for all $k = 0, 1, \dots, k_0 + 1$.
While $\mathbf{x}_k = \mathbf{z}_k = \mathbf{y}_k$ holds for $0 \le k \le k_0 + 1$, the single-step
gradient update $\mathbf{y}_{k+1} = \mathbf{y}_k - \gamma_k \mathbf{g}_k$ holds only for
$0 \le k \le k_0$ (not at $k = k_0 + 1$, because $c_{k_0 + 2} < 1$ implies
$\mathbf{y}_{k_0 + 2} = \mathbf{y}_{k_0 + 1} -
  (1 - \beta + \beta c_{k_0 + 2})\gamma_{k_0 + 1}\mathbf{g}_{k_0 + 1}$).
The sharp range $k \le k_0$ is formalized in `inactive_phase_y_step` and witnessed by the
counterexample `erratum_inactive_phase_step_at_k0_add_one`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_09167

open scoped RealInnerProductSpace

/-! ### 1. Positive Log-Concave Sequences -/

section LogConcave

/-- A sequence `w : ℕ → ℝ` is positive and log-concave if every term is strictly positive and
`_root_.IsLogConcaveSeq w` holds (`w (k - 1) * w (k + 1) ≤ (w k) ^ 2` for all `k ≥ 1`). -/
abbrev IsPosLogConcaveSeq (w : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < w k) ∧ _root_.IsLogConcaveSeq w

/-- Defining equality for `IsPosLogConcaveSeq`. -/
theorem isPosLogConcaveSeq_def (w : ℕ → ℝ) :
    IsPosLogConcaveSeq w = ((∀ k : ℕ, 0 < w k) ∧ _root_.IsLogConcaveSeq w) := rfl

/-- Characterization of `IsPosLogConcaveSeq`. -/
theorem isPosLogConcaveSeq_iff {w : ℕ → ℝ} :
    IsPosLogConcaveSeq w ↔ (∀ k : ℕ, 0 < w k) ∧ _root_.IsLogConcaveSeq w := Iff.rfl

/-- Strict positivity of every entry of a positive log-concave sequence. -/
theorem IsPosLogConcaveSeq.pos {w : ℕ → ℝ} (hw : IsPosLogConcaveSeq w) (k : ℕ) : 0 < w k :=
  hw.1 k

/-- Underlying `_root_.IsLogConcaveSeq` witness from `IsPosLogConcaveSeq`. -/
theorem IsPosLogConcaveSeq.isLogConcaveSeq {w : ℕ → ℝ} (hw : IsPosLogConcaveSeq w) :
    _root_.IsLogConcaveSeq w :=
  hw.2

/-- Log-concavity inequality `w (k - 1) * w (k + 1) ≤ (w k) ^ 2` for `k ≥ 1`. -/
theorem IsPosLogConcaveSeq.ineq {w : ℕ → ℝ} (hw : IsPosLogConcaveSeq w) {k : ℕ} (hk : 1 ≤ k) :
    w (k - 1) * w (k + 1) ≤ (w k) ^ 2 :=
  (hw.2 k hk).2

/-- Ratio characterization of positive log-concavity: a positive sequence `w` is log-concave if
and only if `w (k + 1) / w k ≤ w k / w (k - 1)` for all `k ≥ 1`. -/
theorem isPosLogConcaveSeq_iff_div {w : ℕ → ℝ} :
    IsPosLogConcaveSeq w ↔
      (∀ k : ℕ, 0 < w k) ∧ ∀ k : ℕ, 1 ≤ k → w (k + 1) / w k ≤ w k / w (k - 1) :=
  and_congr_right fun hpos ↦ forall₂_congr fun k hk ↦
    (_root_.div_le_div_iff_isLogConcaveAt hk (hpos (k - 1)) (hpos k)).symm

/-- Adjacent-ratio inequality `w (k + 1) / w k ≤ w k / w (k - 1)` for `k ≥ 1`. -/
theorem IsPosLogConcaveSeq.div_le {w : ℕ → ℝ} (hw : IsPosLogConcaveSeq w) {k : ℕ} (hk : 1 ≤ k) :
    w (k + 1) / w k ≤ w k / w (k - 1) :=
  (isPosLogConcaveSeq_iff_div.1 hw).2 k hk

/-- Monotone decrease of adjacent ratios `k ↦ w (k + 1) / w k` for a positive log-concave
sequence. -/
theorem IsPosLogConcaveSeq.ratio_antitone {w : ℕ → ℝ} (hw : IsPosLogConcaveSeq w) :
    Antitone (fun k : ℕ ↦ w (k + 1) / w k) :=
  antitone_nat_of_succ_le fun k ↦ by
    have h := hw.div_le (by omega : 1 ≤ k + 1)
    simpa only [Nat.add_sub_cancel] using h

/-- Any strictly positive constant sequence is positive and log-concave. -/
theorem isPosLogConcaveSeq_const {c : ℝ} (hc : 0 < c) : IsPosLogConcaveSeq (fun _ : ℕ ↦ c) :=
  ⟨fun _ ↦ hc, _root_.isLogConcaveSeq_const c⟩

/-- Algebraic log-concavity inequality for any affine sequence `k ↦ a * k + b` at `k ≥ 1`. -/
theorem linear_logConcave_ineq (a b : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (a * ((k - 1 : ℕ) : ℝ) + b) * (a * ((k + 1 : ℕ) : ℝ) + b) ≤ (a * (k : ℝ) + b) ^ 2 := by
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hk_sub, Nat.cast_add_one]
  nlinarith [sq_nonneg a]

/-- Any positive affine sequence `k ↦ a * k + b` with `0 ≤ a` and `0 < b` is positive and
log-concave. -/
theorem isPosLogConcaveSeq_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsPosLogConcaveSeq (fun k : ℕ ↦ a * (k : ℝ) + b) :=
  ⟨fun k ↦ by positivity, fun k hk ↦ ⟨hk, linear_logConcave_ineq a b k hk⟩⟩

/-- The pointwise product of two positive log-concave sequences is positive and log-concave. -/
theorem IsPosLogConcaveSeq.mul {v w : ℕ → ℝ}
    (hv : IsPosLogConcaveSeq v) (hw : IsPosLogConcaveSeq w) :
    IsPosLogConcaveSeq (fun k : ℕ ↦ v k * w k) :=
  ⟨fun k ↦ mul_pos (hv.pos k) (hw.pos k),
    _root_.IsLogConcaveSeq.mul (fun k ↦ (hv.pos k).le) (fun k ↦ (hw.pos k).le) hv.2 hw.2⟩

/-- The pointwise square of a positive log-concave sequence is positive and log-concave. -/
theorem IsPosLogConcaveSeq.sq {w : ℕ → ℝ} (hw : IsPosLogConcaveSeq w) :
    IsPosLogConcaveSeq (fun k : ℕ ↦ (w k) ^ 2) := by
  have hfun : (fun k : ℕ ↦ (w k) ^ 2) = fun k : ℕ ↦ w k * w k := funext fun k ↦ _root_.sq (w k)
  rw [hfun]
  exact hw.mul hw

/-- The pointwise minimum of two positive log-concave sequences is positive and log-concave. -/
theorem IsPosLogConcaveSeq.min {v w : ℕ → ℝ}
    (hv : IsPosLogConcaveSeq v) (hw : IsPosLogConcaveSeq w) :
    IsPosLogConcaveSeq (fun k : ℕ ↦ min (v k) (w k)) := by
  refine ⟨fun k ↦ lt_min (hv.pos k) (hw.pos k), fun k hk ↦ ⟨hk, ?_⟩⟩
  dsimp only
  rcases le_total (v k) (w k) with hvw | hwv
  · rw [min_eq_left hvw]
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _)
      (le_min (hv.pos _).le (hw.pos _).le) (hv.pos _).le).trans (hv.ineq hk)
  · rw [min_eq_right hwv]
    exact (mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (le_min (hv.pos _).le (hw.pos _).le) (hw.pos _).le).trans (hw.ineq hk)

/-- For any positive log-concave sequence `w`, the normalized prefix ratio
`k ↦ w k / ∑_{j=0}^k w j` is monotone decreasing (`Antitone`). -/
theorem antitone_normalized_prefix_sum_of_isPosLogConcaveSeq {w : ℕ → ℝ}
    (hw : IsPosLogConcaveSeq w) :
    Antitone (fun k : ℕ ↦ w k / (∑ j ∈ Finset.range (k + 1), w j)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set S : ℝ := ∑ j ∈ Finset.range (k + 1), w j
  rw [Finset.sum_range_succ w (k + 1)]
  have hw0_le : w 0 ≤ S :=
    Finset.single_le_sum (fun j _ ↦ (hw.pos j).le) (Finset.mem_range.2 (Nat.zero_lt_succ k))
  have hS_pos : 0 < S := lt_of_lt_of_le (hw.pos 0) hw0_le
  have hS1_pos : 0 < S + w (k + 1) := add_pos hS_pos (hw.pos (k + 1))
  rw [div_le_div_iff₀ hS1_pos hS_pos]
  suffices hdiff : (w (k + 1) - w k) * S ≤ w k * w (k + 1) by linarith
  rcases le_or_gt (w (k + 1)) (w k) with hle | hlt
  · have h1 : (w (k + 1) - w k) * S ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hS_pos.le
    have h2 : 0 ≤ w k * w (k + 1) := mul_nonneg (hw.pos k).le (hw.pos (k + 1)).le
    linarith
  · set r : ℝ := w k / w (k + 1)
    have hr_pos : 0 < r := div_pos (hw.pos k) (hw.pos (k + 1))
    have hr_lt : r < 1 := (div_lt_one (hw.pos (k + 1))).2 hlt
    have hback : ∀ m : ℕ, m ≤ k → w (k - m) ≤ w k * r ^ m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m ≤ k := Nat.le_of_succ_le hm
        have hstep_idx : k - m = (k - (m + 1)) + 1 := by omega
        have hrat : w (k + 1) / w k ≤ w (k - m) / w (k - (m + 1)) := by
          have h := hw.ratio_antitone (by omega : k - (m + 1) ≤ k)
          simpa only [← hstep_idx] using h
        have hmul : w (k + 1) * w (k - (m + 1)) ≤ w (k - m) * w k :=
          (div_le_div_iff₀ (hw.pos k) (hw.pos (k - (m + 1)))).1 hrat
        have hprev : w (k - (m + 1)) ≤ w (k - m) * r := by
          dsimp only [r]
          rw [← mul_div_assoc, le_div_iff₀ (hw.pos (k + 1))]
          linarith
        calc
          w (k - (m + 1)) ≤ w (k - m) * r := hprev
          _ ≤ (w k * r ^ m) * r := mul_le_mul_of_nonneg_right (ih hm') hr_pos.le
          _ = w k * r ^ (m + 1) := by rw [pow_succ, mul_assoc]
    have hsum_le : S ≤ w k * ∑ j ∈ Finset.range (k + 1), r ^ (k - j) := by
      calc
        S ≤ ∑ j ∈ Finset.range (k + 1), w k * r ^ (k - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have h := hback (k - j) (Nat.sub_le k j)
          simpa only [Nat.sub_sub_self hj_le] using h
        _ = w k * ∑ j ∈ Finset.range (k + 1), r ^ (k - j) := by rw [Finset.mul_sum]
    have hreflect :
        (∑ j ∈ Finset.range (k + 1), r ^ (k - j)) = ∑ j ∈ Finset.range (k + 1), r ^ j := by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun m ↦ r ^ m) (k + 1)
    have hgeom_le : ∑ j ∈ Finset.range (k + 1), r ^ (k - j) ≤ 1 / (1 - r) := by
      rw [hreflect, le_div_iff₀ (sub_pos.2 hr_lt), geom_sum_mul_neg r (k + 1)]
      linarith [pow_nonneg hr_pos.le (k + 1)]
    have hS_bound : S ≤ w k * (1 / (1 - r)) :=
      hsum_le.trans (mul_le_mul_of_nonneg_left hgeom_le (hw.pos k).le)
    have hw1_ne : w (k + 1) ≠ 0 := (hw.pos (k + 1)).ne'
    have hsub_ne : w (k + 1) - w k ≠ 0 := (sub_pos.2 hlt).ne'
    calc
      (w (k + 1) - w k) * S ≤ (w (k + 1) - w k) * (w k * (1 / (1 - r))) :=
        mul_le_mul_of_nonneg_left hS_bound (sub_pos.2 hlt).le
      _ = w k * w (k + 1) := by
        dsimp only [r]
        field_simp [hw1_ne, hsub_ne]

end LogConcave

/-! ### 2. Warmup and Averaging-Rate Monotonicity, Decay Bounds, and Inactive-Phase Threshold -/

section SchedulesAndInactivePhase

/-- If the learning-rate sequence `γ` is positive and log-concave, then the unclipped averaging
rate `avgRateTilde γ` is monotone decreasing (`Antitone`). -/
theorem antitone_avgRateTilde_of_isPosLogConcaveSeq {γ : ℕ → ℝ} (hγ : IsPosLogConcaveSeq γ) :
    Antitone (avgRateTilde γ) :=
  antitone_normalized_prefix_sum_of_isPosLogConcaveSeq hγ.sq

/-- If the learning-rate sequence `γ` is positive and log-concave, `β < 1`, and `0 < C`, then the
decoupled averaging rate `avgRate γ β C` is monotone decreasing (`Antitone`). -/
theorem antitone_avgRate_of_isPosLogConcaveSeq {γ : ℕ → ℝ} {β C : ℝ} (hγ : IsPosLogConcaveSeq γ)
    (hβ : β < 1) (hC : 0 < C) : Antitone (avgRate γ β C) := by
  intro k₁ k₂ hk
  have htilde := antitone_avgRateTilde_of_isPosLogConcaveSeq hγ hk
  have hprod : 0 ≤ (1 - β) * C := mul_nonneg (sub_pos.2 hβ).le hC.le
  exact min_le_min_right 1 (mul_le_mul_of_nonneg_right htilde hprod)

/-- The linear warmup learning-rate schedule `warmupLr γ Tw` is positive and log-concave whenever
`0 < γ` and `1 ≤ Tw`. -/
theorem isPosLogConcaveSeq_warmupLr {γ : ℝ} {Tw : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw) :
    IsPosLogConcaveSeq (warmupLr γ Tw) := by
  have hTw_pos : (0 : ℝ) < Tw := Nat.cast_pos.2 (by omega)
  have hlin : IsPosLogConcaveSeq (fun k : ℕ ↦ ((k : ℝ) + 1) / (Tw : ℝ)) := by
    have h0 := isPosLogConcaveSeq_linear (a := 1 / (Tw : ℝ)) (b := 1 / (Tw : ℝ))
      (by positivity) (by positivity)
    have hfun : (fun k : ℕ ↦ (1 / (Tw : ℝ)) * (k : ℝ) + 1 / (Tw : ℝ)) =
        (fun k : ℕ ↦ ((k : ℝ) + 1) / (Tw : ℝ)) := by
      ext k; ring
    rwa [hfun] at h0
  exact (isPosLogConcaveSeq_const hγ).mul ((isPosLogConcaveSeq_const zero_lt_one).min hlin)

/-- Under `warmupLr γ Tw` with `0 < γ`, `1 ≤ Tw`, `β < 1`, and `0 < C`, the decoupled averaging
rate `avgRate (warmupLr γ Tw) β C` is monotone decreasing (`Antitone`). -/
theorem antitone_avgRate_warmupLr {γ β C : ℝ} {Tw : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw)
    (hβ : β < 1) (hC : 0 < C) : Antitone (avgRate (warmupLr γ Tw) β C) :=
  antitone_avgRate_of_isPosLogConcaveSeq (isPosLogConcaveSeq_warmupLr hγ hTw) hβ hC

private lemma natCast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma warmupLr_eq_of_le {γ : ℝ} {Tw k : ℕ} (hTw : 1 ≤ Tw) (hk : k ≤ Tw - 1) :
    warmupLr γ Tw k = γ * (((k : ℝ) + 1) / (Tw : ℝ)) := by
  have hTw_pos : (0 : ℝ) < Tw := Nat.cast_pos.2 (by omega)
  have hle : (k : ℝ) + 1 ≤ (Tw : ℝ) := by
    have hnat : k + 1 ≤ Tw := by omega
    exact_mod_cast hnat
  have hdiv : ((k : ℝ) + 1) / (Tw : ℝ) ≤ 1 := (div_le_one hTw_pos).2 hle
  change γ * min 1 (((k : ℝ) + 1) / (Tw : ℝ)) = γ * (((k : ℝ) + 1) / (Tw : ℝ))
  rw [min_eq_right hdiv]

private lemma sum_range_add_one_sq (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ 2) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_warmupLr_sq_of_le {γ : ℝ} {Tw k : ℕ} (hTw : 1 ≤ Tw) (hk : k ≤ Tw - 1) :
    (∑ i ∈ Finset.range (k + 1), (warmupLr γ Tw i) ^ 2) =
      (γ ^ 2 / (Tw : ℝ) ^ 2) * (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / 6) := by
  calc
    (∑ i ∈ Finset.range (k + 1), (warmupLr γ Tw i) ^ 2)
        = ∑ i ∈ Finset.range (k + 1), (γ ^ 2 / (Tw : ℝ) ^ 2) * ((i : ℝ) + 1) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ Tw - 1 := by
            have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            omega
          rw [warmupLr_eq_of_le hTw hi_le]
          ring
    _ = (γ ^ 2 / (Tw : ℝ) ^ 2) * ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (γ ^ 2 / (Tw : ℝ) ^ 2) *
          (((k : ℝ) + 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / 6) := by
          rw [sum_range_add_one_sq k]

/-- Closed-form expression for `avgRateTilde (warmupLr γ Tw) k` during the warmup phase
`k ≤ Tw - 1`. -/
theorem avgRateTilde_warmupLr_of_le {γ : ℝ} {Tw k : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw)
    (hk : k ≤ Tw - 1) :
    avgRateTilde (warmupLr γ Tw) k =
      6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) := by
  have hTw_pos : (0 : ℝ) < Tw := Nat.cast_pos.2 (by omega)
  change (warmupLr γ Tw k) ^ 2 / (∑ i ∈ Finset.range (k + 1), (warmupLr γ Tw i) ^ 2) = _
  rw [sum_warmupLr_sq_of_le hTw hk, warmupLr_eq_of_le hTw hk]
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hTw_ne : (Tw : ℝ) ≠ 0 := hTw_pos.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hγ_ne, hTw_ne, hk1, hk2, hk3]

/-- Closed-form expression for `avgRateTilde (warmupLr γ Tw) k` at and after warmup saturation
`Tw - 1 ≤ k`. -/
theorem avgRateTilde_warmupLr_of_ge {γ : ℝ} {Tw k : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw)
    (hk : Tw - 1 ≤ k) :
    avgRateTilde (warmupLr γ Tw) k =
      1 / (((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) + (k : ℝ) - (Tw : ℝ) + 1) := by
  have hTw_pos : (0 : ℝ) < Tw := Nat.cast_pos.2 (by omega)
  have hTw_ne : (Tw : ℝ) ≠ 0 := hTw_pos.ne'
  have hTw_le_k1 : Tw ≤ k + 1 := by omega
  have hsplit : k + 1 = Tw + (k + 1 - Tw) := by omega
  have hsum1 : (∑ i ∈ Finset.range Tw, (warmupLr γ Tw i) ^ 2) =
      γ ^ 2 * (((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ))) := by
    rw [show Finset.range Tw = Finset.range ((Tw - 1) + 1) by congr 1; omega,
      sum_warmupLr_sq_of_le hTw le_rfl, natCast_sub_one hTw]
    field_simp [hTw_ne]; ring
  have hsum2 : (∑ i ∈ Finset.range (k + 1 - Tw), (warmupLr γ Tw (Tw + i)) ^ 2) =
      γ ^ 2 * ((k : ℝ) - (Tw : ℝ) + 1) := by
    have hcongr : (∑ i ∈ Finset.range (k + 1 - Tw), (warmupLr γ Tw (Tw + i)) ^ 2) =
        ∑ _i ∈ Finset.range (k + 1 - Tw), γ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [warmupLr_eq_of_ge hTw (by omega)]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sub hTw_le_k1, Nat.cast_add_one]
    ring
  have hsum_tot : (∑ i ∈ Finset.range (k + 1), (warmupLr γ Tw i) ^ 2) =
      γ ^ 2 * (((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) + (k : ℝ) - (Tw : ℝ) + 1) := by
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    rw [hsum1, hsum2]; ring
  change (warmupLr γ Tw k) ^ 2 / (∑ i ∈ Finset.range (k + 1), (warmupLr γ Tw i) ^ 2) = _
  rw [hsum_tot, warmupLr_eq_of_ge hTw hk]
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
  have hden_pos :
      0 < ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) + (k : ℝ) - (Tw : ℝ) + 1 := by
    have h1 : 0 < ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) := by positivity
    have h2 : (Tw : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hTw_le_k1
    linarith
  field_simp [hγ2, hden_pos.ne']

/-- Global decay upper bound
`avgRateTilde (warmupLr γ Tw) k ≤ 6 * (k + 1) / ((k + 2) * (2 * k + 3))` across all phases. -/
theorem avgRateTilde_warmupLr_le {γ : ℝ} {Tw : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw) (k : ℕ) :
    avgRateTilde (warmupLr γ Tw) k ≤
      6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) := by
  rcases le_or_gt k (Tw - 1) with hk | hk
  · rw [avgRateTilde_warmupLr_of_le hγ hTw hk]
  · rw [avgRateTilde_warmupLr_of_ge hγ hTw hk.le]
    have hTw_pos : (0 : ℝ) < Tw := Nat.cast_pos.2 (by omega)
    have hTw_le_k : (Tw : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (by omega)
    set w : ℝ := (Tw : ℝ)
    set j : ℝ := (k : ℝ) - w + 1
    have hj_nonneg : 0 ≤ j := by dsimp only [j]; linarith
    have hk_eq : (k : ℝ) = j + w - 1 := by dsimp only [j]; ring
    have hden1 : 0 < (w + 1) * (2 * w + 1) / (6 * w) + (k : ℝ) - w + 1 := by
      have h1 : 0 < (w + 1) * (2 * w + 1) / (6 * w) := by positivity
      linarith
    have hden2 : 0 < ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hdiff :
        6 * ((k : ℝ) + 1) * ((w + 1) * (2 * w + 1) / (6 * w) + (k : ℝ) - w + 1) -
          1 * (((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) =
        (4 * j ^ 2 * w + 4 * j * w ^ 2 + j) / w := by
      have hw_ne : w ≠ 0 := hTw_pos.ne'
      rw [hk_eq]
      field_simp [hw_ne]
      ring
    have hnonneg : 0 ≤ (4 * j ^ 2 * w + 4 * j * w ^ 2 + j) / w := by positivity
    linarith

/-- Global decay upper bound
`avgRate (warmupLr γ Tw) β C k ≤ 6 * (1 - β) * C * (k + 1) / ((k + 2) * (2 * k + 3))`. -/
theorem avgRate_warmupLr_le {γ β C : ℝ} {Tw : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw)
    (hβ : β < 1) (hC : 0 < C) (k : ℕ) :
    avgRate (warmupLr γ Tw) β C k ≤
      6 * (1 - β) * C * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) := by
  have hprod : 0 ≤ (1 - β) * C := mul_nonneg (sub_pos.2 hβ).le hC.le
  calc
    avgRate (warmupLr γ Tw) β C k
        ≤ avgRateTilde (warmupLr γ Tw) k * ((1 - β) * C) := min_le_left _ _
    _ ≤ (6 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) * ((1 - β) * C) :=
        mul_le_mul_of_nonneg_right (avgRateTilde_warmupLr_le hγ hTw k) hprod
    _ = 6 * (1 - β) * C * ((k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3)) := by ring

/-- Sharp integer threshold `k₀` for the inactive phase of `avgRate (warmupLr γ Tw) β C`,
characterizing the indices `k` where `avgRate (warmupLr γ Tw) β C k = 1`. -/
def inactiveThreshold (β C : ℝ) (Tw : ℕ) : ℤ :=
  if C < 1 / (1 - β) then
    -1
  else if ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (1 - β) * (Tw : ℝ)) ≤ C then
    ⌊(1 - β) * C + (4 * (Tw : ℝ) ^ 2 - 9 * (Tw : ℝ) - 1) / (6 * (Tw : ℝ))⌋
  else
    ⌊(-7 + 6 * (1 - β) * C + Real.sqrt (1 - 36 * (1 - β) * C + 36 * (1 - β) ^ 2 * C ^ 2)) / 4⌋

/-- Defining formula for `inactiveThreshold`. -/
theorem inactiveThreshold_def (β C : ℝ) (Tw : ℕ) :
    inactiveThreshold β C Tw =
      if C < 1 / (1 - β) then
        -1
      else if ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (1 - β) * (Tw : ℝ)) ≤ C then
        ⌊(1 - β) * C + (4 * (Tw : ℝ) ^ 2 - 9 * (Tw : ℝ) - 1) / (6 * (Tw : ℝ))⌋
      else
        ⌊(-7 + 6 * (1 - β) * C +
          Real.sqrt (1 - 36 * (1 - β) * C + 36 * (1 - β) ^ 2 * C ^ 2)) / 4⌋ := rfl

private lemma inactiveThreshold_disc_nonneg {A : ℝ} (hA : 1 ≤ A) :
    0 ≤ 1 - 36 * A + 36 * A ^ 2 := by
  have h1 : 0 ≤ (A - 1) * (36 * A) := mul_nonneg (sub_nonneg.2 hA) (by linarith)
  linarith

private lemma inactiveThreshold_root_nonneg {A : ℝ} (hA : 1 ≤ A) :
    0 ≤ (-7 + 6 * A + Real.sqrt (1 - 36 * A + 36 * A ^ 2)) / 4 := by
  have hsqrt : 7 - 6 * A ≤ Real.sqrt (1 - 36 * A + 36 * A ^ 2) := by
    rcases le_or_gt (7 - 6 * A) 0 with hneg | _
    · exact hneg.trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le ?_
      linarith [show (1 - 36 * A + 36 * A ^ 2) - (7 - 6 * A) ^ 2 = 48 * (A - 1) by ring]
  linarith

private lemma inactiveThreshold_small_root_neg {A : ℝ} (hA : 1 ≤ A) :
    (-7 + 6 * A - Real.sqrt (1 - 36 * A + 36 * A ^ 2)) / 4 < 0 := by
  rcases eq_or_lt_of_le hA with rfl | hgt
  · norm_num
  · have hlt : 6 * A - 7 < Real.sqrt (1 - 36 * A + 36 * A ^ 2) := by
      rcases lt_or_ge (6 * A - 7) 0 with hneg | hnn
      · exact hneg.trans_le (Real.sqrt_nonneg _)
      · have hsq : (6 * A - 7) ^ 2 < 1 - 36 * A + 36 * A ^ 2 := by nlinarith
        calc
          6 * A - 7 = Real.sqrt ((6 * A - 7) ^ 2) := (Real.sqrt_sq hnn).symm
          _ < Real.sqrt (1 - 36 * A + 36 * A ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith

private lemma inactiveThreshold_quad_le_zero_iff {A x : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) :
    (x + 2) * (2 * x + 3) ≤ 6 * A * (x + 1) ↔
      x ≤ (-7 + 6 * A + Real.sqrt (1 - 36 * A + 36 * A ^ 2)) / 4 := by
  have hΔ : 0 ≤ 1 - 36 * A + 36 * A ^ 2 := inactiveThreshold_disc_nonneg hA
  set s : ℝ := Real.sqrt (1 - 36 * A + 36 * A ^ 2)
  set r₁ : ℝ := (-7 + 6 * A - s) / 4
  set r₂ : ℝ := (-7 + 6 * A + s) / 4
  have hs2 : s ^ 2 = 1 - 36 * A + 36 * A ^ 2 := Real.sq_sqrt hΔ
  have hfac : (x + 2) * (2 * x + 3) - 6 * A * (x + 1) = 2 * (x - r₁) * (x - r₂) := by
    dsimp only [r₁, r₂]
    calc
      (x + 2) * (2 * x + 3) - 6 * A * (x + 1)
          = 2 * ((x + (7 - 6 * A) / 4) ^ 2 - (1 - 36 * A + 36 * A ^ 2) / 16) := by ring
      _ = 2 * ((x + (7 - 6 * A) / 4) ^ 2 - s ^ 2 / 16) := by rw [← hs2]
      _ = 2 * (x - (-7 + 6 * A - s) / 4) * (x - (-7 + 6 * A + s) / 4) := by ring
  have hr₁_neg : r₁ < 0 := inactiveThreshold_small_root_neg hA
  have hpos_fac : 0 < 2 * (x - r₁) := by linarith
  constructor
  · intro hle
    have hmul : (2 * (x - r₁)) * (x - r₂) ≤ 0 := by linarith
    have hx_sub : x - r₂ ≤ 0 := nonpos_of_mul_nonpos_right hmul hpos_fac
    linarith
  · intro hxr₂
    have hmul : (2 * (x - r₁)) * (x - r₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos_fac.le (sub_nonpos.2 hxr₂)
    linarith

private lemma warmup_sat_threshold_eq {β : ℝ} {Tw : ℕ} (hβ : β < 1) (hTw : 1 ≤ Tw) :
    ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) =
      (1 - β) * (((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (1 - β) * (Tw : ℝ))) := by
  have h1β : 1 - β ≠ 0 := (sub_pos.2 hβ).ne'
  have hTw_ne : (Tw : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega) : (0 : ℝ) < Tw).ne'
  field_simp [h1β, hTw_ne]

private lemma warmup_sat_threshold_add {Tw : ℕ} (hTw : 1 ≤ Tw) :
    ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) +
      (4 * (Tw : ℝ) ^ 2 - 9 * (Tw : ℝ) - 1) / (6 * (Tw : ℝ)) = (Tw : ℝ) - 1 := by
  have hTw_ne : (Tw : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega) : (0 : ℝ) < Tw).ne'
  field_simp [hTw_ne]; ring

/-- Lower bound `-1 ≤ inactiveThreshold β C Tw` for `β < 1` and `1 ≤ Tw`. -/
theorem inactiveThreshold_ge_neg_one {β C : ℝ} {Tw : ℕ} (hβ : β < 1) (hTw : 1 ≤ Tw) :
    -1 ≤ inactiveThreshold β C Tw := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ
  rw [inactiveThreshold_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have hA_ge : ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) ≤ (1 - β) * C := by
      rw [warmup_sat_threshold_eq hβ hTw]
      exact mul_le_mul_of_nonneg_left h2 h1β.le
    have hX_ge :
        (0 : ℝ) ≤ (1 - β) * C + (4 * (Tw : ℝ) ^ 2 - 9 * (Tw : ℝ) - 1) / (6 * (Tw : ℝ)) := by
      have hTw_ge_one : (1 : ℝ) ≤ (Tw : ℝ) := Nat.one_le_cast.2 hTw
      linarith [warmup_sat_threshold_add hTw]
    have hfl : (0 : ℤ) ≤
        ⌊(1 - β) * C + (4 * (Tw : ℝ) ^ 2 - 9 * (Tw : ℝ) - 1) / (6 * (Tw : ℝ))⌋ :=
      Int.floor_nonneg.2 hX_ge
    omega
  · have hA : 1 ≤ (1 - β) * C := (div_le_iff₀' h1β).1 (not_lt.1 h1)
    have hnn := inactiveThreshold_root_nonneg hA
    have heq : (-7 + 6 * ((1 - β) * C) +
        Real.sqrt (1 - 36 * ((1 - β) * C) + 36 * ((1 - β) * C) ^ 2)) / 4 =
      (-7 + 6 * (1 - β) * C +
        Real.sqrt (1 - 36 * (1 - β) * C + 36 * (1 - β) ^ 2 * C ^ 2)) / 4 := by
      simp only [mul_assoc, mul_pow]
    have hfl : (0 : ℤ) ≤
        ⌊(-7 + 6 * (1 - β) * C +
          Real.sqrt (1 - 36 * (1 - β) * C + 36 * (1 - β) ^ 2 * C ^ 2)) / 4⌋ :=
      Int.floor_nonneg.2 (heq ▸ hnn)
    omega

/-- Sharp characterization of the inactive phase: `avgRate (warmupLr γ Tw) β C k = 1` if and
only if `(k : ℤ) ≤ inactiveThreshold β C Tw`. -/
theorem avgRate_warmupLr_eq_one_iff {γ β C : ℝ} {Tw : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw)
    (hβ : β < 1) (hC : 0 < C) (k : ℕ) :
    avgRate (warmupLr γ Tw) β C k = 1 ↔ (k : ℤ) ≤ inactiveThreshold β C Tw := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ
  have hTw_pos : (0 : ℝ) < Tw := Nat.cast_pos.2 (by omega)
  have hTw_ne : (Tw : ℝ) ≠ 0 := hTw_pos.ne'
  set A : ℝ := (1 - β) * C
  have havg_eq : ∀ n : ℕ,
      (avgRate (warmupLr γ Tw) β C n = 1) ↔ 1 ≤ avgRateTilde (warmupLr γ Tw) n * A := by
    intro n
    change min (avgRateTilde (warmupLr γ Tw) n * A) 1 = 1 ↔ _
    exact min_eq_right_iff
  rw [inactiveThreshold_def]
  split_ifs with h1 h2
  · have hA_lt : A < 1 := (lt_div_iff₀' h1β).1 h1
    constructor
    · intro heq
      have hle0 : avgRate (warmupLr γ Tw) β C k ≤ avgRate (warmupLr γ Tw) β C 0 :=
        antitone_avgRate_warmupLr hγ hTw hβ hC (Nat.zero_le k)
      rw [heq, avgRate_zero (warmupLr_pos hγ hTw 0).ne' β C] at hle0
      have hmin : min A 1 = A := min_eq_left hA_lt.le
      change 1 ≤ min A 1 at hle0
      linarith
    · intro hk; omega
  · have hA_ge : ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) ≤ A := by
      rw [warmup_sat_threshold_eq hβ hTw]
      exact mul_le_mul_of_nonneg_left h2 h1β.le
    set X : ℝ := A + (4 * (Tw : ℝ) ^ 2 - 9 * (Tw : ℝ) - 1) / (6 * (Tw : ℝ))
    have hX_ge : ((Tw - 1 : ℕ) : ℝ) ≤ X := by
      rw [natCast_sub_one hTw]; dsimp only [X]; linarith [warmup_sat_threshold_add hTw]
    have hTw_le_fl : ((Tw - 1 : ℕ) : ℤ) ≤ ⌊X⌋ := Int.le_floor.2 (by exact_mod_cast hX_ge)
    rcases le_or_gt k (Tw - 1) with hk | hk
    · have hk_fl : (k : ℤ) ≤ ⌊X⌋ := le_trans (Nat.cast_le.2 hk) hTw_le_fl
      have hsat : avgRate (warmupLr γ Tw) β C (Tw - 1) = 1 := by
        rw [havg_eq, avgRateTilde_warmupLr_of_le hγ hTw le_rfl, natCast_sub_one hTw]
        have hden : 0 < ((Tw : ℝ) - 1 + 2) * (2 * ((Tw : ℝ) - 1) + 3) := by
          have : 1 ≤ (Tw : ℝ) := Nat.one_le_cast.2 hTw
          nlinarith
        rw [div_mul_eq_mul_div, one_le_div hden]
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * (Tw : ℝ))).1 hA_ge
        linarith [show ((Tw : ℝ) - 1 + 2) * (2 * ((Tw : ℝ) - 1) + 3) =
          ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) by ring,
          show 6 * ((Tw : ℝ) - 1 + 1) * A = A * (6 * (Tw : ℝ)) by ring]
      have hanti := antitone_avgRate_warmupLr hγ hTw hβ hC hk
      exact ⟨fun _ ↦ hk_fl, fun _ ↦ le_antisymm (avgRate_le_one _ _ _ k) (hsat ▸ hanti)⟩
    · rw [havg_eq, avgRateTilde_warmupLr_of_ge hγ hTw hk.le]
      have hTw_le_k1 : (Tw : ℝ) ≤ (k : ℝ) + 1 := by
        have hnat : Tw ≤ k + 1 := by omega
        exact_mod_cast hnat
      have hD_pos : 0 < ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) +
          (k : ℝ) - (Tw : ℝ) + 1 := by
        have h1 : 0 < ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) := by positivity
        linarith
      rw [one_div_mul_eq_div, one_le_div hD_pos]
      have heq_iff :
          ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) + (k : ℝ) - (Tw : ℝ) + 1 ≤ A ↔
            (k : ℝ) ≤ X := by
        have hid : X - (A - (((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) -
            (Tw : ℝ) + 1)) = 0 := by
          dsimp only [X]; field_simp [hTw_ne]; ring
        constructor <;> intro h <;> linarith
      rw [heq_iff]
      exact ⟨fun h ↦ Int.le_floor.2 (by exact_mod_cast h),
        fun h ↦ by exact_mod_cast (Int.le_floor.1 h)⟩
  · have hA : 1 ≤ A := (div_le_iff₀' h1β).1 (not_lt.1 h1)
    have hA_lt : A < ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) / (6 * (Tw : ℝ)) := by
      rw [warmup_sat_threshold_eq hβ hTw]
      exact mul_lt_mul_of_pos_left (not_le.1 h2) h1β
    set Y : ℝ := (-7 + 6 * A + Real.sqrt (1 - 36 * A + 36 * A ^ 2)) / 4
    have hY_rew :
        (-7 + 6 * (1 - β) * C +
          Real.sqrt (1 - 36 * (1 - β) * C + 36 * (1 - β) ^ 2 * C ^ 2)) / 4 = Y := by
      dsimp only [Y, A]; simp only [mul_assoc, ← mul_pow]
    rw [hY_rew]
    have hY_lt : Y < ((Tw - 1 : ℕ) : ℝ) := by
      rw [natCast_sub_one hTw]
      have hTw_ge_one : (1 : ℝ) ≤ (Tw : ℝ) := Nat.one_le_cast.2 hTw
      have hnot : ¬ (((Tw : ℝ) - 1 + 2) * (2 * ((Tw : ℝ) - 1) + 3) ≤
          6 * A * ((Tw : ℝ) - 1 + 1)) := by
        have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (Tw : ℝ))).1 hA_lt
        linarith [show ((Tw : ℝ) - 1 + 2) * (2 * ((Tw : ℝ) - 1) + 3) =
          ((Tw : ℝ) + 1) * (2 * (Tw : ℝ) + 1) by ring,
          show 6 * A * ((Tw : ℝ) - 1 + 1) = A * (6 * (Tw : ℝ)) by ring]
      exact not_le.1 fun hle ↦
        hnot ((inactiveThreshold_quad_le_zero_iff hA (by linarith)).2 hle)
    have hfl_lt : ⌊Y⌋ < ((Tw - 1 : ℕ) : ℤ) := Int.floor_lt.2 (by exact_mod_cast hY_lt)
    have hsmall_iff : ∀ n : ℕ, n ≤ Tw - 1 →
        (avgRate (warmupLr γ Tw) β C n = 1 ↔ (n : ℤ) ≤ ⌊Y⌋) := by
      intro n hn
      rw [havg_eq, avgRateTilde_warmupLr_of_le hγ hTw hn]
      have hden : 0 < ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by positivity
      rw [div_mul_eq_mul_div, one_le_div hden]
      have hmul_eq : 6 * ((n : ℝ) + 1) * A = 6 * A * ((n : ℝ) + 1) := by ring
      rw [hmul_eq, inactiveThreshold_quad_le_zero_iff hA (Nat.cast_nonneg n)]
      exact ⟨fun h ↦ Int.le_floor.2 (by rwa [Int.cast_natCast]),
        fun h ↦ by have h1 := Int.le_floor.1 h; rwa [Int.cast_natCast] at h1⟩
    rcases le_or_gt k (Tw - 1) with hk | hk
    · exact hsmall_iff k hk
    · constructor
      · intro heq
        have hanti := antitone_avgRate_warmupLr hγ hTw hβ hC hk.le
        have hsat : avgRate (warmupLr γ Tw) β C (Tw - 1) = 1 :=
          le_antisymm (avgRate_le_one _ _ _ (Tw - 1)) (heq ▸ hanti)
        have hle_fl : ((Tw - 1 : ℕ) : ℤ) ≤ ⌊Y⌋ := (hsmall_iff (Tw - 1) le_rfl).1 hsat
        omega
      · intro hk_fl; omega

/-- Strict sub-unity characterization: `avgRate (warmupLr γ Tw) β C k < 1` if and only if
`inactiveThreshold β C Tw < (k : ℤ)`. -/
theorem avgRate_warmupLr_lt_one_iff {γ β C : ℝ} {Tw : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw)
    (hβ : β < 1) (hC : 0 < C) (k : ℕ) :
    avgRate (warmupLr γ Tw) β C k < 1 ↔ inactiveThreshold β C Tw < (k : ℤ) := by
  rw [lt_iff_le_and_ne, and_iff_right (avgRate_le_one _ _ _ k), ne_eq,
    avgRate_warmupLr_eq_one_iff hγ hTw hβ hC k, not_le]

/-- In the inactive phase `(k : ℤ) ≤ inactiveThreshold β C Tw`, the unclipped product satisfies
`1 ≤ avgRateTilde (warmupLr γ Tw) k * ((1 - β) * C)`. -/
theorem one_le_avgRateTilde_mul_of_le_inactiveThreshold {γ β C : ℝ} {Tw k : ℕ}
    (hγ : 0 < γ) (hTw : 1 ≤ Tw) (hβ : β < 1) (hC : 0 < C)
    (hk : (k : ℤ) ≤ inactiveThreshold β C Tw) :
    1 ≤ avgRateTilde (warmupLr γ Tw) k * ((1 - β) * C) := by
  have heq := (avgRate_warmupLr_eq_one_iff hγ hTw hβ hC k).2 hk
  change min (avgRateTilde (warmupLr γ Tw) k * ((1 - β) * C)) 1 = 1 at heq
  exact min_eq_right_iff.1 heq

/-- Strictly after the inactive phase `inactiveThreshold β C Tw < (k : ℤ)`, the clipping in
`avgRate` is inactive: `avgRate (warmupLr γ Tw) β C k = avgRateTilde ... k * ((1 - β) * C)`. -/
theorem avgRate_warmupLr_eq_mul_of_inactiveThreshold_lt {γ β C : ℝ} {Tw k : ℕ}
    (hγ : 0 < γ) (hTw : 1 ≤ Tw) (hβ : β < 1) (hC : 0 < C)
    (hk : inactiveThreshold β C Tw < (k : ℤ)) :
    avgRate (warmupLr γ Tw) β C k = avgRateTilde (warmupLr γ Tw) k * ((1 - β) * C) := by
  have hlt := (avgRate_warmupLr_lt_one_iff hγ hTw hβ hC k).2 hk
  change min (avgRateTilde (warmupLr γ Tw) k * ((1 - β) * C)) 1 < 1 at hlt
  have hle : avgRateTilde (warmupLr γ Tw) k * ((1 - β) * C) ≤ 1 := by
    by_contra! hgt
    rw [min_eq_right hgt.le] at hlt
    exact lt_irrefl 1 hlt
  exact min_eq_left hle

/-- Natural-number index `m₀ = (inactiveThreshold β C Tw + 1).toNat` marking the end of the
inactive phase (`k < m₀ ↔ (k : ℤ) ≤ inactiveThreshold β C Tw`). -/
def inactivePhaseEnd (β C : ℝ) (Tw : ℕ) : ℕ :=
  (inactiveThreshold β C Tw + 1).toNat

/-- Defining equality for `inactivePhaseEnd`. -/
theorem inactivePhaseEnd_def (β C : ℝ) (Tw : ℕ) :
    inactivePhaseEnd β C Tw = (inactiveThreshold β C Tw + 1).toNat := rfl

/-- Integer cast identity `(inactivePhaseEnd β C Tw : ℤ) = inactiveThreshold β C Tw + 1`. -/
theorem natCast_inactivePhaseEnd {β C : ℝ} {Tw : ℕ} (hβ : β < 1) (hTw : 1 ≤ Tw) :
    (inactivePhaseEnd β C Tw : ℤ) = inactiveThreshold β C Tw + 1 :=
  Int.toNat_of_nonneg (by linarith [inactiveThreshold_ge_neg_one (C := C) hβ hTw])

/-- Characterization `k < inactivePhaseEnd β C Tw ↔ (k : ℤ) ≤ inactiveThreshold β C Tw`. -/
theorem lt_inactivePhaseEnd_iff {β C : ℝ} {Tw : ℕ} (hβ : β < 1) (hTw : 1 ≤ Tw) (k : ℕ) :
    k < inactivePhaseEnd β C Tw ↔ (k : ℤ) ≤ inactiveThreshold β C Tw := by
  rw [← Nat.cast_lt (α := ℤ), natCast_inactivePhaseEnd hβ hTw]; omega

/-- Characterization `inactivePhaseEnd β C Tw ≤ k ↔ inactiveThreshold β C Tw < (k : ℤ)`. -/
theorem inactivePhaseEnd_le_iff {β C : ℝ} {Tw : ℕ} (hβ : β < 1) (hTw : 1 ≤ Tw) (k : ℕ) :
    inactivePhaseEnd β C Tw ≤ k ↔ inactiveThreshold β C Tw < (k : ℤ) := by
  rw [← Nat.cast_le (α := ℤ), natCast_inactivePhaseEnd hβ hTw]; omega

/-- For `k < inactivePhaseEnd β C Tw`, the averaging rate equals `1`. -/
theorem avgRate_warmupLr_eq_one_of_lt_inactivePhaseEnd {γ β C : ℝ} {Tw k : ℕ}
    (hγ : 0 < γ) (hTw : 1 ≤ Tw) (hβ : β < 1) (hC : 0 < C)
    (hk : k < inactivePhaseEnd β C Tw) :
    avgRate (warmupLr γ Tw) β C k = 1 :=
  (avgRate_warmupLr_eq_one_iff hγ hTw hβ hC k).2 ((lt_inactivePhaseEnd_iff hβ hTw k).1 hk)

/-- For `inactivePhaseEnd β C Tw ≤ k`, the averaging rate is strictly less than `1`. -/
theorem avgRate_warmupLr_lt_one_of_inactivePhaseEnd_le {γ β C : ℝ} {Tw k : ℕ}
    (hγ : 0 < γ) (hTw : 1 ≤ Tw) (hβ : β < 1) (hC : 0 < C)
    (hk : inactivePhaseEnd β C Tw ≤ k) :
    avgRate (warmupLr γ Tw) β C k < 1 :=
  (avgRate_warmupLr_lt_one_iff hγ hTw hβ hC k).2 ((inactivePhaseEnd_le_iff hβ hTw k).1 hk)

/-- During the inactive phase `(k : ℤ) ≤ inactiveThreshold β C Tw + 1`, the Schedule-Free
iterates initialized at `z₀ = x₀` coincide: `x_k = z_k` and `y_k = z_k`. -/
theorem inactive_phase_iterates_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {γ β C : ℝ} {Tw k : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw) (hβ : β < 1) (hC : 0 < C)
    (hk : (k : ℤ) ≤ inactiveThreshold β C Tw + 1) (x₀ : E) (g : ℕ → E) :
    sfX x₀ x₀ (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) g k =
        sfZ x₀ x₀ (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) g k ∧
      sfY x₀ x₀ β (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) g k =
        sfZ x₀ x₀ (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) g k := by
  cases k with
  | zero => exact ⟨rfl, sfY_zero_of_eq rfl β _ _ g⟩
  | succ m =>
    have hm : (m : ℤ) ≤ inactiveThreshold β C Tw := by
      push_cast at hk; omega
    have hc : avgRate (warmupLr γ Tw) β C m = 1 :=
      (avgRate_warmupLr_eq_one_iff hγ hTw hβ hC m).2 hm
    exact ⟨sfX_eq_sfZ_of_eq_one hc x₀ x₀ _ g, sfY_eq_sfZ_of_eq_one hc x₀ x₀ β _ g⟩

/-- For `(k : ℤ) ≤ inactiveThreshold β C Tw`, the gradient-location iterate `y_k` evolves by the
base-optimizer gradient step `y_{k+1} = y_k - γ_k • g_k`. -/
theorem inactive_phase_y_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {γ β C : ℝ} {Tw k : ℕ} (hγ : 0 < γ) (hTw : 1 ≤ Tw) (hβ : β < 1) (hC : 0 < C)
    (hk : (k : ℤ) ≤ inactiveThreshold β C Tw) (x₀ : E) (g : ℕ → E) :
    sfY x₀ x₀ β (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) g (k + 1) =
      sfY x₀ x₀ β (warmupLr γ Tw) (avgRate (warmupLr γ Tw) β C) g k -
        warmupLr γ Tw k • g k := by
  have hk_le : (k : ℤ) ≤ inactiveThreshold β C Tw + 1 := by omega
  have hk1_le : ((k + 1 : ℕ) : ℤ) ≤ inactiveThreshold β C Tw + 1 := by
    push_cast; omega
  rw [(inactive_phase_iterates_eq hγ hTw hβ hC hk1_le x₀ g).2,
    (inactive_phase_iterates_eq hγ hTw hβ hC hk_le x₀ g).2, sfZ_succ]

/-- Counterexample showing that the single-step base-optimizer identity
`y_{k+1} = y_k - γ_k • ∇f(y_k)` fails at `k = k₀ + 1`: for the `1`-smooth quadratic
`f x = ‖x‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 1)` with `γ = 1 / 2`, `Tw = 1`, `β = 1 / 2`,
`C = 2`, and `x₀ = EuclideanSpace.single 0 1`, we have `inactiveThreshold (1 / 2) 2 1 = 0`, yet
`y_2 ≠ y_1 - γ_1 • ∇f(y_1)`. -/
theorem erratum_inactive_phase_step_at_k0_add_one :
    inactiveThreshold (1 / 2) 2 1 = 0 ∧
      sfgdY (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2)
          (EuclideanSpace.single 0 1) (1 / 2)
          (warmupLr (1 / 2) 1) (avgRate (warmupLr (1 / 2) 1) (1 / 2) 2) 2 ≠
        sfgdY (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2)
            (EuclideanSpace.single 0 1) (1 / 2)
            (warmupLr (1 / 2) 1) (avgRate (warmupLr (1 / 2) 1) (1 / 2) 2) 1 -
          warmupLr (1 / 2) 1 1 •
            gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2)
              (sfgdY (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2)
                (EuclideanSpace.single 0 1) (1 / 2)
                (warmupLr (1 / 2) 1) (avgRate (warmupLr (1 / 2) 1) (1 / 2) 2) 1) := by
  have hk0 : inactiveThreshold (1 / 2) 2 1 = 0 := by
    rw [inactiveThreshold_def]
    split_ifs with h1 h2
    · norm_num at h1
    · norm_num
    · norm_num at h2
  refine ⟨hk0, ?_⟩
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  set x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set γs : ℕ → ℝ := warmupLr (1 / 2) 1
  set cs : ℕ → ℝ := avgRate (warmupLr (1 / 2) 1) (1 / 2) 2
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient f x = x := by
    intro x
    have hfun : f = fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; dsimp only [f]; ring
    rw [hfun, TauCeti.gradient_mul_norm_sq_add, one_smul]
  have hγ0 : γs 0 = 1 / 2 := warmupLr_one (1 / 2) 0
  have hγ1 : γs 1 = 1 / 2 := warmupLr_one (1 / 2) 1
  have hc0 : cs 0 = 1 := by
    change avgRate (warmupLr (1 / 2) 1) (1 / 2) 2 0 = 1
    rw [avgRate_zero (by rw [warmupLr_one]; norm_num)]
    norm_num
  have hc1 : cs 1 = 1 / 2 := by
    have htilde : avgRateTilde (warmupLr (1 / 2) 1) 1 = 1 / 2 := by
      rw [avgRateTilde_warmupLr_of_ge (by norm_num) le_rfl (by omega)]
      norm_num
    change min (avgRateTilde (warmupLr (1 / 2) 1) 1 * ((1 - (1 / 2 : ℝ)) * 2)) 1 = 1 / 2
    rw [htilde]
    norm_num
  have hy0 : sfgdY f x₀ (1 / 2) γs cs 0 = x₀ := sfgdY_zero f x₀ (1 / 2) γs cs
  have hz1 : sfgdZ f x₀ (1 / 2) γs cs 1 = (1 / 2 : ℝ) • x₀ := by
    rw [sfgdZ_succ, sfgdZ_zero, hy0, hgrad, hγ0]; module
  have hx1 : sfgdX f x₀ (1 / 2) γs cs 1 = (1 / 2 : ℝ) • x₀ := by
    rw [sfgdX_succ, hc0, hz1]; module
  have hy1 : sfgdY f x₀ (1 / 2) γs cs 1 = (1 / 2 : ℝ) • x₀ := by
    rw [sfgdY_apply, hz1, hx1]; module
  have hz2 : sfgdZ f x₀ (1 / 2) γs cs 2 = (1 / 4 : ℝ) • x₀ := by
    rw [sfgdZ_succ, hz1, hy1, hgrad, hγ1]; module
  have hx2 : sfgdX f x₀ (1 / 2) γs cs 2 = (3 / 8 : ℝ) • x₀ := by
    rw [sfgdX_succ, hx1, hz2, hc1]; module
  have hy2 : sfgdY f x₀ (1 / 2) γs cs 2 = (5 / 16 : ℝ) • x₀ := by
    rw [sfgdY_apply, hz2, hx2]; module
  have hrhs : sfgdY f x₀ (1 / 2) γs cs 1 - γs 1 • gradient f (sfgdY f x₀ (1 / 2) γs cs 1) =
      (1 / 4 : ℝ) • x₀ := by
    rw [hy1, hgrad, hγ1]; module
  rw [hy2, hrhs]
  intro heq
  have hnorm := congrArg norm heq
  simp only [x₀, EuclideanSpace.single, norm_smul, PiLp.norm_single, Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 5 / 16), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    norm_one, mul_one] at hnorm
  norm_num at hnorm

end SchedulesAndInactivePhase

/-! ### 3. Discrete Lyapunov Coefficients, Auxiliary Inequalities, and Descent Lemmas -/

section LyapunovDescent

/-- Discrete Lyapunov potential weight `α_k` for Schedule-Free methods, parameterized by the
phase boundary `m₀ = k₀ + 1` (with `c k` denoting `c_{k+1}`). -/
def lyapCoeff (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) : ℝ :=
  if m₀ + 1 ≤ k then
    β * c (k - 1) * (1 - γ (k - 1) * L * (1 - β + β * c (k - 1))) /
      (2 * γ (k - 1) * (1 - c (k - 1)) ^ 2)
  else
    L * β ^ 2 * (c m₀) ^ 2 / 2 +
      (β * c m₀ * (1 - γ m₀ * L * (1 - β + β * c m₀)) /
        (2 * γ m₀ * (1 - c m₀) ^ 2)) * (1 - c m₀) ^ 2

/-- Defining equality for `lyapCoeff`. -/
theorem lyapCoeff_def (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) :
    lyapCoeff L β γ c m₀ k =
      if m₀ + 1 ≤ k then
        β * c (k - 1) * (1 - γ (k - 1) * L * (1 - β + β * c (k - 1))) /
          (2 * γ (k - 1) * (1 - c (k - 1)) ^ 2)
      else
        L * β ^ 2 * (c m₀) ^ 2 / 2 +
          (β * c m₀ * (1 - γ m₀ * L * (1 - β + β * c m₀)) /
            (2 * γ m₀ * (1 - c m₀) ^ 2)) * (1 - c m₀) ^ 2 := rfl

/-- Unfolding of `lyapCoeff` for `m₀ + 1 ≤ k`. -/
theorem lyapCoeff_of_gt {m₀ k : ℕ} (hk : m₀ + 1 ≤ k) (L β : ℝ) (γ c : ℕ → ℝ) :
    lyapCoeff L β γ c m₀ k =
      β * c (k - 1) * (1 - γ (k - 1) * L * (1 - β + β * c (k - 1))) /
        (2 * γ (k - 1) * (1 - c (k - 1)) ^ 2) := by
  rw [lyapCoeff_def]
  split_ifs
  rfl

/-- Unfolding of `lyapCoeff` for `k ≤ m₀`. -/
theorem lyapCoeff_of_le {m₀ k : ℕ} (hk : k ≤ m₀) (L β : ℝ) (γ c : ℕ → ℝ) :
    lyapCoeff L β γ c m₀ k =
      L * β ^ 2 * (c m₀) ^ 2 / 2 +
        (β * c m₀ * (1 - γ m₀ * L * (1 - β + β * c m₀)) /
          (2 * γ m₀ * (1 - c m₀) ^ 2)) * (1 - c m₀) ^ 2 := by
  rw [lyapCoeff_def]
  split_ifs
  · omega
  · rfl

/-- Discrete Lyapunov potential `V_k = f(y_k) - f^* + α_k ‖z_k - x_k‖^2`. -/
def lyapPotential {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (f_star α_k : ℝ) (x_k y_k z_k : E) : ℝ :=
  f y_k - f_star + α_k * ‖z_k - x_k‖ ^ 2

/-- Defining equality for `lyapPotential`. -/
theorem lyapPotential_def {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (f_star α_k : ℝ) (x_k y_k z_k : E) :
    lyapPotential f f_star α_k x_k y_k z_k = f y_k - f_star + α_k * ‖z_k - x_k‖ ^ 2 := rfl

/-- Unfolding lemma for `lyapPotential`. -/
@[simp]
theorem lyapPotential_apply {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (f_star α_k : ℝ) (x_k y_k z_k : E) :
    lyapPotential f f_star α_k x_k y_k z_k = f y_k - f_star + α_k * ‖z_k - x_k‖ ^ 2 := rfl

/-- Auxiliary coefficient `D_k = L β^2 c_k^2 / 2 + α_{k+1} (1 - c_k)^2 - α_k` multiplying
`‖z_k - x_k‖^2` in the one-step Lyapunov expansion. -/
def lyapD (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) : ℝ :=
  L * β ^ 2 * (c k) ^ 2 / 2 + lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 -
    lyapCoeff L β γ c m₀ k

/-- Defining equality for `lyapD`. -/
theorem lyapD_def (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) :
    lyapD L β γ c m₀ k =
      L * β ^ 2 * (c k) ^ 2 / 2 + lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 -
        lyapCoeff L β γ c m₀ k := rfl

/-- Auxiliary coefficient `G_k` multiplying `‖∇f(y_k)‖^2` in the one-step Lyapunov expansion. -/
def lyapG (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) : ℝ :=
  (γ k) ^ 2 * lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 +
    (γ k) ^ 2 * L * (1 - β + β * c k) ^ 2 / 2 - γ k * (1 - β + β * c k)

/-- Defining equality for `lyapG`. -/
theorem lyapG_def (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) :
    lyapG L β γ c m₀ k =
      (γ k) ^ 2 * lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 +
        (γ k) ^ 2 * L * (1 - β + β * c k) ^ 2 / 2 - γ k * (1 - β + β * c k) := rfl

/-- Auxiliary variance-multiplier coefficient `S_k` in the one-step Lyapunov expansion. -/
def lyapS (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) : ℝ :=
  (γ k) ^ 2 * (lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 + L * (1 - β + β * c k) ^ 2 / 2)

/-- Defining equality for `lyapS`. -/
theorem lyapS_def (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) :
    lyapS L β γ c m₀ k =
      (γ k) ^ 2 * (lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 + L * (1 - β + β * c k) ^ 2 / 2) :=
  rfl

/-- Relation `lyapG L β γ c m₀ k = lyapS L β γ c m₀ k - γ k * (1 - β + β * c k)`. -/
theorem lyapG_eq_lyapS_sub (L β : ℝ) (γ c : ℕ → ℝ) (m₀ k : ℕ) :
    lyapG L β γ c m₀ k = lyapS L β γ c m₀ k - γ k * (1 - β + β * c k) := by
  rw [lyapG_def, lyapS_def]; ring

private lemma lyapCoeff_frac_nonneg {L β γ_j c_j : ℝ} (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : 0 < γ_j) (hγ_le : γ_j ≤ 1 / L) (hc₀ : 0 ≤ c_j) (hc₁ : c_j < 1) :
    0 ≤ β * c_j * (1 - γ_j * L * (1 - β + β * c_j)) / (2 * γ_j * (1 - c_j) ^ 2) := by
  have h1c_pos : 0 < 1 - c_j := sub_pos.2 hc₁
  have hq_nonneg : 0 ≤ 1 - β + β * c_j := by nlinarith
  have hq_le_one : 1 - β + β * c_j ≤ 1 := by nlinarith
  have hγL_le : γ_j * L ≤ 1 := (le_div_iff₀ hL).1 hγ_le
  have hnum_fac : 0 ≤ 1 - γ_j * L * (1 - β + β * c_j) := by nlinarith
  exact div_nonneg (by positivity) (by positivity)

/-- Nonnegativity of `lyapCoeff L β γ c m₀ k` for all `k : ℕ`. -/
theorem lyapCoeff_nonneg {L β : ℝ} {γ c : ℕ → ℝ} {m₀ : ℕ}
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : ∀ j : ℕ, 0 < γ j) (hγ_le : ∀ j : ℕ, γ j ≤ 1 / L)
    (hc : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1) (k : ℕ) :
    0 ≤ lyapCoeff L β γ c m₀ k := by
  rw [lyapCoeff_def]
  split_ifs with hk
  · have hkm1 : m₀ ≤ k - 1 := by omega
    exact lyapCoeff_frac_nonneg hL hβ₀ hβ₁ (hγ_pos (k - 1)) (hγ_le (k - 1))
      (hc (k - 1) hkm1).1 (hc (k - 1) hkm1).2
  · have hfrac := lyapCoeff_frac_nonneg hL hβ₀ hβ₁ (hγ_pos m₀) (hγ_le m₀)
      (hc m₀ le_rfl).1 (hc m₀ le_rfl).2
    have h1 : 0 ≤ L * β ^ 2 * (c m₀) ^ 2 / 2 := by positivity
    have h2 : 0 ≤ (β * c m₀ * (1 - γ m₀ * L * (1 - β + β * c m₀)) /
        (2 * γ m₀ * (1 - c m₀) ^ 2)) * (1 - c m₀) ^ 2 := mul_nonneg hfrac (sq_nonneg _)
    linarith

/-- Simplified identity `lyapCoeff L β γ c m₀ m₀ = β * c m₀ * (1 - γ m₀ * L * (1 - β)) / (2 * γ m₀)`
at the phase boundary `k = m₀`. -/
theorem lyapCoeff_eq_at_phaseEnd {L β : ℝ} {γ c : ℕ → ℝ} {m₀ : ℕ}
    (hγ : 0 < γ m₀) (hc₁ : c m₀ < 1) :
    lyapCoeff L β γ c m₀ m₀ = β * c m₀ * (1 - γ m₀ * L * (1 - β)) / (2 * γ m₀) := by
  rw [lyapCoeff_of_le le_rfl]
  have hγ_ne : γ m₀ ≠ 0 := hγ.ne'
  have h1c_ne : 1 - c m₀ ≠ 0 := (sub_pos.2 hc₁).ne'
  field_simp [hγ_ne, h1c_ne]
  ring

/-- Upper bound `lyapCoeff L β γ c m₀ m₀ ≤ β / (2 * γ m₀)` at the phase boundary `k = m₀`. -/
theorem lyapCoeff_le_of_eq {L β : ℝ} {γ c : ℕ → ℝ} {m₀ : ℕ}
    (hL : 0 ≤ L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ : 0 < γ m₀) (hc₀ : 0 ≤ c m₀) (hc₁ : c m₀ < 1) :
    lyapCoeff L β γ c m₀ m₀ ≤ β / (2 * γ m₀) := by
  rw [lyapCoeff_eq_at_phaseEnd hγ hc₁]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : 1 - γ m₀ * L * (1 - β) ≤ 1 := by
    have : 0 ≤ γ m₀ * L * (1 - β) := mul_nonneg (mul_nonneg hγ.le hL) (sub_pos.2 hβ₁).le
    linarith
  calc
    β * c m₀ * (1 - γ m₀ * L * (1 - β)) ≤ β * c m₀ * 1 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ₀ hc₀)
    _ = β * c m₀ := mul_one _
    _ ≤ β * 1 := mul_le_mul_of_nonneg_left hc₁.le hβ₀
    _ = β := mul_one β

/-- Closed-form simplification of `lyapS L β γ c m₀ k` for `m₀ ≤ k`. -/
theorem lyapS_eq {L β : ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hγ : 0 < γ k) (hc : c k < 1) (hk : m₀ ≤ k) :
    lyapS L β γ c m₀ k =
      (γ k / 2) * (β * (1 + γ k * L * (1 - β)) * c k + γ k * L * (1 - β) ^ 2) := by
  rw [lyapS_def, lyapCoeff_of_gt (by omega : m₀ + 1 ≤ k + 1)]
  simp only [Nat.add_sub_cancel]
  have hγ_ne : γ k ≠ 0 := hγ.ne'
  have h1c_ne : 1 - c k ≠ 0 := (sub_pos.2 hc).ne'
  field_simp [hγ_ne, h1c_ne]
  ring

/-- Nonnegativity of `lyapS L β γ c m₀ k` when `0 ≤ L` and `0 ≤ lyapCoeff L β γ c m₀ (k + 1)`. -/
theorem lyapS_nonneg {L β : ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hL : 0 ≤ L) (hα : 0 ≤ lyapCoeff L β γ c m₀ (k + 1)) :
    0 ≤ lyapS L β γ c m₀ k := by
  rw [lyapS_def]; positivity

/-- Negative upper bound `lyapG L β γ c m₀ k ≤ -(γ k * (1 - β)) / 2` for `m₀ ≤ k`. -/
theorem lyapG_le {L β : ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : 0 < γ k) (hγ_le : γ k ≤ 1 / L) (hc₀ : 0 ≤ c k) (hc₁ : c k < 1)
    (hk : m₀ ≤ k) :
    lyapG L β γ c m₀ k ≤ -(γ k * (1 - β)) / 2 := by
  rw [lyapG_eq_lyapS_sub, lyapS_eq hγ_pos hc₁ hk]
  have hγL : γ k * L ≤ 1 := (le_div_iff₀ hL).1 hγ_le
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ₁
  have h1β_le : 1 - β ≤ 1 := by linarith
  have hprod_le : γ k * L * (1 - β) ≤ 1 := by nlinarith
  have hterm1 : (1 - β) * (γ k * L * (1 - β) - 2) ≤ -(1 - β) := by nlinarith
  have hterm2 : β * c k * (γ k * L * (1 - β) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ₀ hc₀) (by linarith)
  have hid :
      (γ k / 2) * (β * (1 + γ k * L * (1 - β)) * c k + γ k * L * (1 - β) ^ 2) -
        γ k * (1 - β + β * c k) =
      (γ k / 2) * ((1 - β) * (γ k * L * (1 - β) - 2) + β * c k * (γ k * L * (1 - β) - 1)) := by
    ring
  rw [hid]
  calc
    (γ k / 2) * ((1 - β) * (γ k * L * (1 - β) - 2) + β * c k * (γ k * L * (1 - β) - 1))
        ≤ (γ k / 2) * (-(1 - β)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = -(γ k * (1 - β)) / 2 := by ring

/-- Nonpositivity `lyapD L β γ c m₀ k ≤ 0` for all `m₀ ≤ k` when `γ` is monotone and `c` is
antitone on `j ≥ m₀`. -/
theorem lyapD_nonpos {L β : ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hL : 0 < L) (hβ₀ : 0 ≤ β)
    (hγ_pos : ∀ j : ℕ, m₀ ≤ j → 0 < γ j) (hγ_le : ∀ j : ℕ, m₀ ≤ j → γ j ≤ 1 / L)
    (hγ_mono : MonotoneOn γ (Set.Ici m₀))
    (hc : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1)
    (hc_anti : AntitoneOn c (Set.Ici m₀))
    (hk : m₀ ≤ k) :
    lyapD L β γ c m₀ k ≤ 0 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [lyapD_def, lyapCoeff_of_le le_rfl, lyapCoeff_of_gt le_rfl]
    simp only [Nat.add_sub_cancel, sub_self, le_refl]
  · have hkm1_ge : m₀ ≤ k - 1 := by omega
    rw [lyapD_def, lyapCoeff_of_gt (by omega : m₀ + 1 ≤ k + 1), lyapCoeff_of_gt hgt]
    simp only [Nat.add_sub_cancel]
    set γ₁ : ℝ := γ (k - 1)
    set γ₂ : ℝ := γ k
    set c₁ : ℝ := c (k - 1)
    set c₂ : ℝ := c k
    have hγ₁_pos : 0 < γ₁ := hγ_pos (k - 1) hkm1_ge
    have hγ₂_pos : 0 < γ₂ := hγ_pos k hk
    have hγ_le_step : γ₁ ≤ γ₂ := hγ_mono hkm1_ge hk (by omega)
    have hγ₂L : γ₂ * L ≤ 1 := (le_div_iff₀ hL).1 (hγ_le k hk)
    have hc₁₀ : 0 ≤ c₁ := (hc (k - 1) hkm1_ge).1
    have hc_le_step : c₂ ≤ c₁ := hc_anti hkm1_ge hk (by omega)
    have h1c₁_pos : 0 < 1 - c₁ := sub_pos.2 (hc (k - 1) hkm1_ge).2
    have h1c₂_pos : 0 < 1 - c₂ := sub_pos.2 (hc k hk).2
    have hstep1 :
        β * c₁ * (1 - γ₂ * L * (1 - β + β * c₁)) / (2 * γ₂ * (1 - c₁) ^ 2) ≤
          β * c₁ * (1 - γ₁ * L * (1 - β + β * c₁)) / (2 * γ₁ * (1 - c₁) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff :
          β * c₁ * (1 - γ₁ * L * (1 - β + β * c₁)) * (2 * γ₂ * (1 - c₁) ^ 2) -
            β * c₁ * (1 - γ₂ * L * (1 - β + β * c₁)) * (2 * γ₁ * (1 - c₁) ^ 2) =
          2 * β * c₁ * (1 - c₁) ^ 2 * (γ₂ - γ₁) := by ring
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * β * c₁ * (1 - c₁) ^ 2)
        (sub_nonneg.2 hγ_le_step)]
    have hstep2 :
        L * β ^ 2 * c₂ ^ 2 / 2 +
            (β * c₂ * (1 - γ₂ * L * (1 - β + β * c₂)) / (2 * γ₂ * (1 - c₂) ^ 2)) *
              (1 - c₂) ^ 2 ≤
          β * c₁ * (1 - γ₂ * L * (1 - β + β * c₁)) / (2 * γ₂ * (1 - c₁) ^ 2) := by
      have hrew :
          L * β ^ 2 * c₂ ^ 2 / 2 +
              (β * c₂ * (1 - γ₂ * L * (1 - β + β * c₂)) / (2 * γ₂ * (1 - c₂) ^ 2)) *
                (1 - c₂) ^ 2 =
            β * c₂ * (1 - γ₂ * L * (1 - β)) / (2 * γ₂) := by
        have hγ₂_ne : γ₂ ≠ 0 := hγ₂_pos.ne'
        have h1c₂_ne : 1 - c₂ ≠ 0 := h1c₂_pos.ne'
        field_simp [hγ₂_ne, h1c₂_ne]; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : c₂ * (1 - c₁) ^ 2 - c₁ ≤ 0 := by
        have hle := mul_le_mul_of_nonneg_right hc_le_step (sq_nonneg (1 - c₁))
        have hnn : 0 ≤ c₁ ^ 2 * (2 - c₁) := by nlinarith
        linarith [show c₁ * (1 - c₁) ^ 2 - c₁ = -(c₁ ^ 2 * (2 - c₁)) by ring]
      have h2 : c₂ * (1 - c₁) - c₁ ≤ 0 := by
        have hle := mul_le_mul_of_nonneg_right hc_le_step h1c₁_pos.le
        linarith [sq_nonneg c₁, show c₁ * (1 - c₁) - c₁ = -(c₁ ^ 2) by ring]
      have hterm1 : (1 - γ₂ * L) * (c₂ * (1 - c₁) ^ 2 - c₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hγ₂L) h1
      have hterm2 : γ₂ * L * β * (1 - c₁) * (c₂ * (1 - c₁) - c₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
      have hnum :
          β * c₂ * (1 - γ₂ * L * (1 - β)) * (2 * γ₂ * (1 - c₁) ^ 2) -
            β * c₁ * (1 - γ₂ * L * (1 - β + β * c₁)) * (2 * γ₂) =
          2 * γ₂ * β * ((1 - γ₂ * L) * (c₂ * (1 - c₁) ^ 2 - c₁) +
            γ₂ * L * β * (1 - c₁) * (c₂ * (1 - c₁) - c₁)) := by ring
      have hsum : (1 - γ₂ * L) * (c₂ * (1 - c₁) ^ 2 - c₁) +
          γ₂ * L * β * (1 - c₁) * (c₂ * (1 - c₁) - c₁) ≤ 0 := add_nonpos hterm1 hterm2
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * γ₂ * β) hsum]
    linarith

/-- Explicit gradient/residual direction vector multiplying the gradient noise `g_k - ∇f(y_k)` in
the pathwise one-step Lyapunov expansion for `k ≥ m₀`. -/
def lyapNoiseDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L β : ℝ) (γ c : ℕ → ℝ) (m₀ : ℕ) (x_k y_k z_k : E) (k : ℕ) : E :=
  (-(β * c k)) • (z_k - x_k) +
    (2 * lyapS L β γ c m₀ k - γ k * (1 - β + β * c k)) • gradient f y_k

/-- Defining equality for `lyapNoiseDir`. -/
theorem lyapNoiseDir_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (L β : ℝ) (γ c : ℕ → ℝ) (m₀ : ℕ) (x_k y_k z_k : E) (k : ℕ) :
    lyapNoiseDir f L β γ c m₀ x_k y_k z_k k =
      (-(β * c k)) • (z_k - x_k) +
        (2 * lyapS L β γ c m₀ k - γ k * (1 - β + β * c k)) • gradient f y_k := rfl

/-- Unfolding lemma for `lyapNoiseDir`. -/
@[simp]
theorem lyapNoiseDir_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (L β : ℝ) (γ c : ℕ → ℝ) (m₀ : ℕ) (x_k y_k z_k : E) (k : ℕ) :
    lyapNoiseDir f L β γ c m₀ x_k y_k z_k k =
      (-(β * c k)) • (z_k - x_k) +
        (2 * lyapS L β γ c m₀ k - γ k * (1 - β + β * c k)) • gradient f y_k := rfl

private lemma lyap_step_quad_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (L β : ℝ) (γ c : ℕ → ℝ)
    (m₀ k : ℕ) (x_k z_k g_k : E) :
    let y_k := (1 - β) • z_k + β • x_k
    let z_next := z_k - γ k • g_k
    let x_next := (1 - c k) • x_k + c k • z_next
    let y_next := (1 - β) • z_next + β • x_next
    let q := 1 - β + β * c k
    let cross := β * c k - γ k * L * β * c k * q -
      2 * γ k * lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2
    ⟪gradient f y_k, y_next - y_k⟫ + L / 2 * ‖y_next - y_k‖ ^ 2 +
        lyapCoeff L β γ c m₀ (k + 1) * ‖z_next - x_next‖ ^ 2 -
        lyapCoeff L β γ c m₀ k * ‖z_k - x_k‖ ^ 2 =
      lyapD L β γ c m₀ k * ‖z_k - x_k‖ ^ 2 +
        lyapG L β γ c m₀ k * ‖gradient f y_k‖ ^ 2 +
        lyapS L β γ c m₀ k * ‖g_k - gradient f y_k‖ ^ 2 +
        cross * ⟪z_k - x_k, gradient f y_k⟫ +
        ⟪(-(γ k * L * β * c k * q + 2 * γ k * lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2)) •
            (z_k - x_k) +
          (2 * lyapS L β γ c m₀ k - γ k * q) • gradient f y_k, g_k - gradient f y_k⟫ := by
  dsimp only
  rw [lyapD_def, lyapG_def, lyapS_def]
  set v : E := gradient f ((1 - β) • z_k + β • x_k)
  set d : E := z_k - x_k
  set e : E := g_k - v
  set q : ℝ := 1 - β + β * c k
  have hg_eq : g_k = v + e := by dsimp only [e]; abel
  have hy_diff :
      ((1 - β) • (z_k - γ k • g_k) + β • ((1 - c k) • x_k + c k • (z_k - γ k • g_k))) -
        ((1 - β) • z_k + β • x_k) =
      (β * c k) • d - (γ k * q) • (v + e) := by
    rw [hg_eq]; dsimp only [d, q]; module
  have hzx_diff :
      (z_k - γ k • g_k) - ((1 - c k) • x_k + c k • (z_k - γ k • g_k)) =
      (1 - c k) • (d - γ k • (v + e)) := by
    rw [hg_eq]; dsimp only [d]; module
  rw [hy_diff, hzx_diff]
  have hn1 : ‖(β * c k) • d - (γ k * q) • (v + e)‖ ^ 2 =
      (β * c k) ^ 2 * ‖d‖ ^ 2 - 2 * ((β * c k) * (γ k * q)) * (⟪d, v⟫ + ⟪d, e⟫) +
        (γ k * q) ^ 2 * (‖v‖ ^ 2 + 2 * ⟪v, e⟫ + ‖e‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, norm_add_sq_real]
    ring
  have hn2 : ‖(1 - c k) • (d - γ k • (v + e))‖ ^ 2 =
      (1 - c k) ^ 2 * (‖d‖ ^ 2 - 2 * γ k * (⟪d, v⟫ + ⟪d, e⟫) +
        γ k ^ 2 * (‖v‖ ^ 2 + 2 * ⟪v, e⟫ + ‖e‖ ^ 2)) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, inner_add_right, norm_add_sq_real]
    ring
  have hin1 : ⟪v, (β * c k) • d - (γ k * q) • (v + e)⟫ =
      (β * c k) * ⟪d, v⟫ - (γ k * q) * (‖v‖ ^ 2 + ⟪v, e⟫) := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm v d,
      inner_add_right, real_inner_self_eq_norm_sq]
  have hin2 :
      ⟪(-(γ k * L * β * c k * q + 2 * γ k * lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2)) • d +
          (2 * (γ k ^ 2 * (lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 + L * q ^ 2 / 2)) -
            γ k * q) • v, e⟫ =
        (-(γ k * L * β * c k * q + 2 * γ k * lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2)) *
            ⟪d, e⟫ +
          (2 * (γ k ^ 2 * (lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 + L * q ^ 2 / 2)) -
            γ k * q) * ⟪v, e⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hn1, hn2, hin1, hin2]
  ring

/-- General one-step Lyapunov descent inequality for a single Schedule-Free transition from
arbitrary `(x_k, z_k)` with update vector `g_k` at step `k ≥ m₀`. -/
theorem lyapPotential_step_le_of_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {f : E → ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : ∀ j : ℕ, m₀ ≤ j → 0 < γ j) (hγ_le : ∀ j : ℕ, m₀ ≤ j → γ j ≤ 1 / L)
    (hγ_mono : MonotoneOn γ (Set.Ici m₀))
    (hc : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1)
    (hc_anti : AntitoneOn c (Set.Ici m₀))
    (hk : m₀ ≤ k) (f_star : ℝ) (x_k z_k g_k : E) :
    let y_k := (1 - β) • z_k + β • x_k
    let xz_next := sfStep (γ k) (c k) g_k (x_k, z_k)
    let y_next := (1 - β) • xz_next.2 + β • xz_next.1
    lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1)) xz_next.1 y_next xz_next.2 -
        lyapPotential f f_star (lyapCoeff L β γ c m₀ k) x_k y_k z_k ≤
      -(γ k * (1 - β) / 2) * ‖gradient f y_k‖ ^ 2 +
        lyapS L β γ c m₀ k * ‖g_k - gradient f y_k‖ ^ 2 +
        ⟪lyapNoiseDir f L β γ c m₀ x_k y_k z_k k, g_k - gradient f y_k⟫ := by
  dsimp only
  set y_k : E := (1 - β) • z_k + β • x_k
  set z_next : E := z_k - γ k • g_k
  set x_next : E := (1 - c k) • x_k + c k • z_next
  set y_next : E := (1 - β) • z_next + β • x_next
  have hsmooth : f y_next - f y_k ≤
      ⟪gradient f y_k, y_next - y_k⟫ + L / 2 * ‖y_next - y_k‖ ^ 2 := by
    linarith [hf.apply_le_add_inner_add_div_norm_sq y_k y_next]
  have hquad := lyap_step_quad_identity f L β γ c m₀ k x_k z_k g_k
  dsimp only at hquad
  have hγk_pos : 0 < γ k := hγ_pos k hk
  have hck1 : c k < 1 := (hc k hk).2
  have hα_next : lyapCoeff L β γ c m₀ (k + 1) =
      β * c k * (1 - γ k * L * (1 - β + β * c k)) / (2 * γ k * (1 - c k) ^ 2) := by
    rw [lyapCoeff_of_gt (by omega : m₀ + 1 ≤ k + 1)]
    simp only [Nat.add_sub_cancel]
  have hcross :
      β * c k - γ k * L * β * c k * (1 - β + β * c k) -
        2 * γ k * lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2 = 0 := by
    have hγk_ne : γ k ≠ 0 := hγk_pos.ne'
    have h1ck_ne : 1 - c k ≠ 0 := (sub_pos.2 hck1).ne'
    rw [hα_next]; field_simp [hγk_ne, h1ck_ne]; ring
  have hnoise_coeff :
      -(γ k * L * β * c k * (1 - β + β * c k) +
          2 * γ k * lyapCoeff L β γ c m₀ (k + 1) * (1 - c k) ^ 2) = -(β * c k) := by
    linarith
  have hD_term : lyapD L β γ c m₀ k * ‖z_k - x_k‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (lyapD_nonpos hL hβ₀ hγ_pos hγ_le hγ_mono hc hc_anti hk) (sq_nonneg _)
  have hG_term : lyapG L β γ c m₀ k * ‖gradient f y_k‖ ^ 2 ≤
      -(γ k * (1 - β) / 2) * ‖gradient f y_k‖ ^ 2 := by
    have hG_le := lyapG_le hL hβ₀ hβ₁ hγk_pos (hγ_le k hk) (hc k hk).1 hck1 hk
    have hmul := mul_le_mul_of_nonneg_right hG_le (sq_nonneg ‖gradient f y_k‖)
    linarith [show (-(γ k * (1 - β)) / 2) * ‖gradient f y_k‖ ^ 2 =
      -(γ k * (1 - β) / 2) * ‖gradient f y_k‖ ^ 2 by ring]
  change lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1)) x_next y_next z_next -
      lyapPotential f f_star (lyapCoeff L β γ c m₀ k) x_k y_k z_k ≤ _
  have hV_diff :
      lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1)) x_next y_next z_next -
        lyapPotential f f_star (lyapCoeff L β γ c m₀ k) x_k y_k z_k =
      (f y_next - f y_k) + lyapCoeff L β γ c m₀ (k + 1) * ‖z_next - x_next‖ ^ 2 -
        lyapCoeff L β γ c m₀ k * ‖z_k - x_k‖ ^ 2 := by
    simp only [lyapPotential_apply]; ring
  rw [hV_diff, lyapNoiseDir_apply, ← hnoise_coeff]
  rw [hcross, zero_mul, add_zero] at hquad
  dsimp only [y_k, z_next, x_next, y_next] at hsmooth hG_term ⊢
  linarith [hquad]

/-- Pathwise one-step Lyapunov descent inequality for arbitrary Schedule-Free iterates `sfX`,
`sfY`, `sfZ` in the active phase `m₀ ≤ k`. -/
theorem lyapPotential_succ_sub_le_of_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {f : E → ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : ∀ j : ℕ, m₀ ≤ j → 0 < γ j) (hγ_le : ∀ j : ℕ, m₀ ≤ j → γ j ≤ 1 / L)
    (hγ_mono : MonotoneOn γ (Set.Ici m₀))
    (hc : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1)
    (hc_anti : AntitoneOn c (Set.Ici m₀))
    (hk : m₀ ≤ k) (f_star : ℝ) (x₀ z₀ : E) (g : ℕ → E) :
    lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1))
        (sfX x₀ z₀ γ c g (k + 1)) (sfY x₀ z₀ β γ c g (k + 1)) (sfZ x₀ z₀ γ c g (k + 1)) -
      lyapPotential f f_star (lyapCoeff L β γ c m₀ k)
        (sfX x₀ z₀ γ c g k) (sfY x₀ z₀ β γ c g k) (sfZ x₀ z₀ γ c g k) ≤
      -(γ k * (1 - β) / 2) * ‖gradient f (sfY x₀ z₀ β γ c g k)‖ ^ 2 +
        lyapS L β γ c m₀ k * ‖g k - gradient f (sfY x₀ z₀ β γ c g k)‖ ^ 2 +
        ⟪lyapNoiseDir f L β γ c m₀
          (sfX x₀ z₀ γ c g k) (sfY x₀ z₀ β γ c g k) (sfZ x₀ z₀ γ c g k) k,
          g k - gradient f (sfY x₀ z₀ β γ c g k)⟫ :=
  lyapPotential_step_le_of_ge hf hL hβ₀ hβ₁ hγ_pos hγ_le hγ_mono hc hc_anti hk f_star
    (sfX x₀ z₀ γ c g k) (sfZ x₀ z₀ γ c g k) (g k)

/-- Pathwise one-step Lyapunov descent inequality for arbitrary Schedule-Free iterates `sfX`,
`sfY`, `sfZ` in the inactive phase `k < m₀` (where `z₀ = x₀` and `c j = 1` for `j ≤ k`). -/
theorem lyapPotential_succ_sub_le_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {f : E → ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hγ_pos : 0 < γ k) (hγ_le : γ k ≤ 1 / L)
    (hk : k < m₀) (hc : ∀ j : ℕ, j ≤ k → c j = 1)
    (f_star : ℝ) {x₀ z₀ : E} (hz₀ : z₀ = x₀) (g : ℕ → E) :
    lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1))
        (sfX x₀ z₀ γ c g (k + 1)) (sfY x₀ z₀ β γ c g (k + 1)) (sfZ x₀ z₀ γ c g (k + 1)) -
      lyapPotential f f_star (lyapCoeff L β γ c m₀ k)
        (sfX x₀ z₀ γ c g k) (sfY x₀ z₀ β γ c g k) (sfZ x₀ z₀ γ c g k) ≤
      -(γ k / 2) * ‖gradient f (sfY x₀ z₀ β γ c g k)‖ ^ 2 +
        ((γ k) ^ 2 * L / 2) * ‖g k - gradient f (sfY x₀ z₀ β γ c g k)‖ ^ 2 -
        γ k * (1 - γ k * L) * ⟪gradient f (sfY x₀ z₀ β γ c g k),
          g k - gradient f (sfY x₀ z₀ β γ c g k)⟫ := by
  have hx_eq_z : sfX x₀ z₀ γ c g k = sfZ x₀ z₀ γ c g k := by
    cases k with
    | zero => exact hz₀.symm
    | succ j => exact sfX_eq_sfZ_of_eq_one (hc j (Nat.le_succ j)) x₀ z₀ γ g
  have hy_eq_z : sfY x₀ z₀ β γ c g k = sfZ x₀ z₀ γ c g k := by
    cases k with
    | zero => exact (sfY_zero_of_eq hz₀ β γ c g).trans hz₀.symm
    | succ j => exact sfY_eq_sfZ_of_eq_one (hc j (Nat.le_succ j)) x₀ z₀ β γ g
  have hx1_eq_z1 : sfX x₀ z₀ γ c g (k + 1) = sfZ x₀ z₀ γ c g (k + 1) :=
    sfX_eq_sfZ_of_eq_one (hc k le_rfl) x₀ z₀ γ g
  have hy1_eq_z1 : sfY x₀ z₀ β γ c g (k + 1) = sfZ x₀ z₀ γ c g (k + 1) :=
    sfY_eq_sfZ_of_eq_one (hc k le_rfl) x₀ z₀ β γ g
  have hV_diff :
      lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1))
          (sfX x₀ z₀ γ c g (k + 1)) (sfY x₀ z₀ β γ c g (k + 1)) (sfZ x₀ z₀ γ c g (k + 1)) -
        lyapPotential f f_star (lyapCoeff L β γ c m₀ k)
          (sfX x₀ z₀ γ c g k) (sfY x₀ z₀ β γ c g k) (sfZ x₀ z₀ γ c g k) =
      f (sfY x₀ z₀ β γ c g (k + 1)) - f (sfY x₀ z₀ β γ c g k) := by
    simp only [lyapPotential_apply, hx_eq_z, hx1_eq_z1, sub_self, norm_zero]
    ring
  rw [hV_diff]
  have hy_step : sfY x₀ z₀ β γ c g (k + 1) - sfY x₀ z₀ β γ c g k = -(γ k • g k) := by
    rw [hy1_eq_z1, hy_eq_z, sfZ_succ]; abel
  have hsmooth :
      f (sfY x₀ z₀ β γ c g (k + 1)) - f (sfY x₀ z₀ β γ c g k) ≤
        ⟪gradient f (sfY x₀ z₀ β γ c g k), -(γ k • g k)⟫ +
          L / 2 * ‖-(γ k • g k)‖ ^ 2 := by
    rw [← hy_step]
    linarith [hf.apply_le_add_inner_add_div_norm_sq
      (sfY x₀ z₀ β γ c g k) (sfY x₀ z₀ β γ c g (k + 1))]
  set v : E := gradient f (sfY x₀ z₀ β γ c g k)
  set e : E := g k - v
  have hg_eq : g k = v + e := by dsimp only [e]; abel
  have hquad :
      ⟪v, -(γ k • g k)⟫ + L / 2 * ‖-(γ k • g k)‖ ^ 2 =
        (-γ k + (γ k) ^ 2 * L / 2) * ‖v‖ ^ 2 +
          ((γ k) ^ 2 * L / 2) * ‖e‖ ^ 2 -
          γ k * (1 - γ k * L) * ⟪v, e⟫ := by
    rw [hg_eq, inner_neg_right, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_add_sq_real]
    ring
  have hγkL : γ k * L ≤ 1 := (le_div_iff₀ hL).1 hγ_le
  have hcoeff : -γ k + (γ k) ^ 2 * L / 2 ≤ -(γ k / 2) := by
    have : -γ k + (γ k) ^ 2 * L / 2 - (-(γ k / 2)) = (γ k / 2) * (γ k * L - 1) := by ring
    have hnp : (γ k / 2) * (γ k * L - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have hv_term : (-γ k + (γ k) ^ 2 * L / 2) * ‖v‖ ^ 2 ≤ -(γ k / 2) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  linarith

/-- Deterministic `SF-GD` one-step Lyapunov descent inequality in the active phase `m₀ ≤ k`. -/
theorem sfgd_lyapPotential_succ_sub_le_of_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L β : ℝ} {f : E → ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : ∀ j : ℕ, m₀ ≤ j → 0 < γ j) (hγ_le : ∀ j : ℕ, m₀ ≤ j → γ j ≤ 1 / L)
    (hγ_mono : MonotoneOn γ (Set.Ici m₀)) (hc : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1)
    (hc_anti : AntitoneOn c (Set.Ici m₀)) (hk : m₀ ≤ k) (f_star : ℝ) (x₀ : E) :
    lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1))
        (sfgdX f x₀ β γ c (k + 1)) (sfgdY f x₀ β γ c (k + 1)) (sfgdZ f x₀ β γ c (k + 1)) -
      lyapPotential f f_star (lyapCoeff L β γ c m₀ k)
        (sfgdX f x₀ β γ c k) (sfgdY f x₀ β γ c k) (sfgdZ f x₀ β γ c k) ≤
      -(γ k * (1 - β) / 2) * ‖gradient f (sfgdY f x₀ β γ c k)‖ ^ 2 := by
  let g : ℕ → E := fun j ↦ gradient f (sfgdY f x₀ β γ c j)
  have h := lyapPotential_succ_sub_le_of_ge hf hL hβ₀ hβ₁ hγ_pos hγ_le hγ_mono hc hc_anti hk
    f_star x₀ x₀ g
  have hnoise : g k - gradient f (sfY x₀ x₀ β γ c g k) = 0 := by
    dsimp only [g]; rw [← sfgdY_eq_sfY, sub_self]
  rw [hnoise, norm_zero, inner_zero_right] at h
  dsimp only [g] at h
  simp only [← sfgdX_eq_sfX, ← sfgdY_eq_sfY, ← sfgdZ_eq_sfZ, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at h ⊢
  exact h

/-- Deterministic `SF-GD` one-step Lyapunov descent inequality in the inactive phase `k < m₀`. -/
theorem sfgd_lyapPotential_succ_sub_le_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L β : ℝ} {f : E → ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hγ_pos : 0 < γ k) (hγ_le : γ k ≤ 1 / L) (hk : k < m₀) (hc : ∀ j : ℕ, j ≤ k → c j = 1)
    (f_star : ℝ) (x₀ : E) :
    lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1))
        (sfgdX f x₀ β γ c (k + 1)) (sfgdY f x₀ β γ c (k + 1)) (sfgdZ f x₀ β γ c (k + 1)) -
      lyapPotential f f_star (lyapCoeff L β γ c m₀ k)
        (sfgdX f x₀ β γ c k) (sfgdY f x₀ β γ c k) (sfgdZ f x₀ β γ c k) ≤
      -(γ k / 2) * ‖gradient f (sfgdY f x₀ β γ c k)‖ ^ 2 := by
  let g : ℕ → E := fun j ↦ gradient f (sfgdY f x₀ β γ c j)
  have h := lyapPotential_succ_sub_le_of_lt (β := β) hf hL hγ_pos hγ_le hk hc
    f_star (x₀ := x₀) (z₀ := x₀) rfl g
  have hnoise : g k - gradient f (sfY x₀ x₀ β γ c g k) = 0 := by
    dsimp only [g]; rw [← sfgdY_eq_sfY, sub_self]
  rw [hnoise, norm_zero, inner_zero_right] at h
  dsimp only [g] at h
  simp only [← sfgdX_eq_sfX, ← sfgdY_eq_sfY, ← sfgdZ_eq_sfZ, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero] at h ⊢
  exact h

/-- Pathwise `SF-SGD` one-step Lyapunov descent inequality along sample path `ω` in the active
phase `m₀ ≤ k`. -/
theorem sfsgd_lyapPotential_succ_sub_le_of_ge {Ω Ξ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L β : ℝ} {f : E → ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hγ_pos : ∀ j : ℕ, m₀ ≤ j → 0 < γ j) (hγ_le : ∀ j : ℕ, m₀ ≤ j → γ j ≤ 1 / L)
    (hγ_mono : MonotoneOn γ (Set.Ici m₀)) (hc : ∀ j : ℕ, m₀ ≤ j → 0 ≤ c j ∧ c j < 1)
    (hc_anti : AntitoneOn c (Set.Ici m₀)) (hk : m₀ ≤ k) (f_star : ℝ)
    (gradOracle : E → Ξ → E) (x₀ : E) (ζ : ℕ → Ω → Ξ) (ω : Ω) :
    lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1))
        (sfsgdX gradOracle x₀ β γ c ζ ω (k + 1)) (sfsgdY gradOracle x₀ β γ c ζ ω (k + 1))
        (sfsgdZ gradOracle x₀ β γ c ζ ω (k + 1)) -
      lyapPotential f f_star (lyapCoeff L β γ c m₀ k)
        (sfsgdX gradOracle x₀ β γ c ζ ω k) (sfsgdY gradOracle x₀ β γ c ζ ω k)
        (sfsgdZ gradOracle x₀ β γ c ζ ω k) ≤
      -(γ k * (1 - β) / 2) * ‖gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 +
        lyapS L β γ c m₀ k * ‖gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω k) (ζ k ω) -
          gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 +
        ⟪lyapNoiseDir f L β γ c m₀ (sfsgdX gradOracle x₀ β γ c ζ ω k)
          (sfsgdY gradOracle x₀ β γ c ζ ω k) (sfsgdZ gradOracle x₀ β γ c ζ ω k) k,
          gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω k) (ζ k ω) -
            gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)⟫ := by
  let g : ℕ → E := fun j ↦ gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω j) (ζ j ω)
  have h := lyapPotential_succ_sub_le_of_ge hf hL hβ₀ hβ₁ hγ_pos hγ_le hγ_mono hc hc_anti hk
    f_star x₀ x₀ g
  dsimp only [g] at h
  simpa only [← sfsgdX_eq_sfX, ← sfsgdY_eq_sfY, ← sfsgdZ_eq_sfZ] using h

/-- Pathwise `SF-SGD` one-step Lyapunov descent inequality along sample path `ω` in the inactive
phase `k < m₀`. -/
theorem sfsgd_lyapPotential_succ_sub_le_of_lt {Ω Ξ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L β : ℝ} {f : E → ℝ} {γ c : ℕ → ℝ} {m₀ k : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hγ_pos : 0 < γ k) (hγ_le : γ k ≤ 1 / L) (hk : k < m₀) (hc : ∀ j : ℕ, j ≤ k → c j = 1)
    (f_star : ℝ) (gradOracle : E → Ξ → E) (x₀ : E) (ζ : ℕ → Ω → Ξ) (ω : Ω) :
    lyapPotential f f_star (lyapCoeff L β γ c m₀ (k + 1))
        (sfsgdX gradOracle x₀ β γ c ζ ω (k + 1)) (sfsgdY gradOracle x₀ β γ c ζ ω (k + 1))
        (sfsgdZ gradOracle x₀ β γ c ζ ω (k + 1)) -
      lyapPotential f f_star (lyapCoeff L β γ c m₀ k)
        (sfsgdX gradOracle x₀ β γ c ζ ω k) (sfsgdY gradOracle x₀ β γ c ζ ω k)
        (sfsgdZ gradOracle x₀ β γ c ζ ω k) ≤
      -(γ k / 2) * ‖gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 +
        ((γ k) ^ 2 * L / 2) * ‖gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω k) (ζ k ω) -
          gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)‖ ^ 2 -
        γ k * (1 - γ k * L) * ⟪gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k),
          gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω k) (ζ k ω) -
            gradient f (sfsgdY gradOracle x₀ β γ c ζ ω k)⟫ := by
  let g : ℕ → E := fun j ↦ gradOracle (sfsgdY gradOracle x₀ β γ c ζ ω j) (ζ j ω)
  have h := lyapPotential_succ_sub_le_of_lt (β := β) hf hL hγ_pos hγ_le hk hc
    f_star (x₀ := x₀) (z₀ := x₀) rfl g
  dsimp only [g] at h
  simpa only [← sfsgdX_eq_sfX, ← sfsgdY_eq_sfY, ← sfsgdZ_eq_sfZ] using h

end LyapunovDescent

end Papers.arxiv_2607_09167
