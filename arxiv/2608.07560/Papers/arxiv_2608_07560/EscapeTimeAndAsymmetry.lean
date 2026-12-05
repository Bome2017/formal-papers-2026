module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Brian Shen, "The Exponent Set: A
   Third Natural Extension of the Mandelbrot-Julia Framework", arXiv:2608.07560,
   https://arxiv.org/abs/2608.07560. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2608_07560.Framework

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Escape-Time Discontinuity at $x = 1$ and Principal-Argument Vertical Asymmetry at $x = 2$

This module formalizes the extended-valued escape-time function
$T_r : \mathbb{C} \to \mathbb{N}^\infty$, proves its discontinuity at the boundary exponent
$x_0 = 1$ for $(z_0, c, r) = (e, 0, e)$ together with Remark 3.5 characterizing continuity at
$x_0 = 1$ for all other positive thresholds $r \ne e$, and proves the principal-argument vertical
boundedness asymmetry at $x_0 = 2$ for $(z_0, c) = (i, 0)$.

## Main declarations

- `Papers.arxiv_2608_07560.definedEscapeSteps`, `Papers.arxiv_2608_07560.escapeTime`: the set
  of well-defined strict threshold-crossing steps $\{n \in \mathbb{N} : \lVert z_n(x) \rVert > r\}$
  and its infimum $T_r(x) \in \mathbb{N}^\infty$ with empty infimum equal to $\top$.
- `Papers.arxiv_2608_07560.one_mem_frontier_exponentSet_exp_one_zero`,
  `Papers.arxiv_2608_07560.not_continuousAt_escapeTime_exp_one_zero_exp_one`,
  `Papers.arxiv_2608_07560.strict_threshold_escape_time_discontinuity_at_one`: boundary
  membership $1 \in \partial E(e, 0)$, divergence of real perturbations $1 < x' < 1 + \delta$, and
  discontinuity of $T_e$ at $x_0 = 1$.
- `Papers.arxiv_2608_07560.escapeTime_exp_one_zero_eq_zero_of_lt`,
  `Papers.arxiv_2608_07560.continuousAt_escapeTime_exp_one_zero_of_gt`: threshold dependence of
  $T_r$ at $x_0 = 1$ for $0 < r < e$ ($T_r \equiv 0$) and $r > e$ ($T_r$ continuous at $1$).
- `Papers.arxiv_2608_07560.two_add_mul_I_mem_exponentSet_I_zero`,
  `Papers.arxiv_2608_07560.two_sub_mul_I_notMem_exponentSet_I_zero`,
  `Papers.arxiv_2608_07560.two_mem_frontier_exponentSet_I_zero`,
  `Papers.arxiv_2608_07560.principal_argument_vertical_asymmetry_at_two`: vertical boundedness
  asymmetry at $x_0 = 2 \in \partial E(i, 0)$ where $2 + i\varepsilon \in E(i, 0)$ with
  $\lVert z_n^+ \rVert \to 0$ and $2 - i\varepsilon \notin E(i, 0)$ with
  $\lVert z_n^- \rVert \to +\infty$.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.2 (Escape-Time and Directional Asymmetry) & Section 5 ($T_R$):
  `definedEscapeSteps`, `escapeTime`, and characterization lemmas.
- Theorem 3.6 (`\label{thm:boundary-escape-time-instability}`, Strict-Threshold Escape-Time
  Discontinuity at $x = 1$): `one_mem_exponentSet_exp_one_zero`,
  `tendsto_orbitSeq_exp_one_zero_of_one_lt`, `one_mem_frontier_exponentSet_exp_one_zero`,
  `escapeTime_exp_one_zero_exp_one_one`, `escapeTime_exp_one_zero_exp_one_one_add_inv`,
  `not_continuousAt_escapeTime_exp_one_zero_exp_one`,
  `strict_threshold_escape_time_discontinuity_at_one`.
- Remark 3.5 (Threshold dependence): `escapeTime_exp_one_zero_eq_zero_of_lt`,
  `continuousAt_escapeTime_exp_one_zero_of_lt`,
  `continuousAt_escapeTime_exp_one_zero_of_gt`.
- Theorem 3.7 (`\label{thm:principal-argument-vertical-asymmetry}`, Principal-Argument Vertical
  Boundedness Asymmetry at $x = 2$): `two_mem_exponentSet_I_zero`,
  `tendsto_norm_orbitSeq_I_zero_two_add_mul_I_zero`, `two_add_mul_I_mem_exponentSet_I_zero`,
  `tendsto_norm_orbitSeq_I_zero_two_sub_mul_I_atTop`, `two_sub_mul_I_notMem_exponentSet_I_zero`,
  `two_mem_frontier_exponentSet_I_zero`, `principal_argument_vertical_asymmetry_at_two`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENat

namespace Papers.arxiv_2608_07560

/-! ### Extended-Valued Escape-Time Function -/

section EscapeTimeDefinition

/-- Set of iteration indices $n \in \mathbb{N}$ at which the orbit of $(z_0, c, x)$ is defined
and strictly exceeds the escape threshold $r$. -/
@[expose] def definedEscapeSteps (z₀ c : ℂ) (r : ℝ) (x : ℂ) : Set ℕ :=
  {n : ℕ | (orbitOption z₀ c x n).isSome ∧ r < ‖orbitSeq z₀ c x n‖}

/-- Definitional unfolding of `definedEscapeSteps`. -/
theorem definedEscapeSteps_def (z₀ c : ℂ) (r : ℝ) (x : ℂ) :
    definedEscapeSteps z₀ c r x =
      {n : ℕ | (orbitOption z₀ c x n).isSome ∧ r < ‖orbitSeq z₀ c x n‖} := rfl

/-- Membership characterization for `definedEscapeSteps`. -/
@[simp]
theorem mem_definedEscapeSteps_iff {z₀ c : ℂ} {r : ℝ} {x : ℂ} {n : ℕ} :
    n ∈ definedEscapeSteps z₀ c r x ↔
      (orbitOption z₀ c x n).isSome ∧ r < ‖orbitSeq z₀ c x n‖ := Iff.rfl

/-- Extended-valued escape-time function
$T_r(x) := \inf \{n \in \mathbb{N} : z_n(x) \text{ is defined and } \lVert z_n(x) \rVert > r\}
\in \mathbb{N}^\infty$, with empty infimum equal to $\top$. -/
@[expose] noncomputable def escapeTime (z₀ c : ℂ) (r : ℝ) (x : ℂ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' definedEscapeSteps z₀ c r x)

/-- Definitional unfolding of `escapeTime`. -/
theorem escapeTime_def (z₀ c : ℂ) (r : ℝ) (x : ℂ) :
    escapeTime z₀ c r x = sInf ((Nat.cast : ℕ → ℕ∞) '' definedEscapeSteps z₀ c r x) := rfl

/-- When the orbit is all-time defined, `definedEscapeSteps` simplifies to
$\{n \in \mathbb{N} : r < \lVert z_n(x) \rVert\}$. -/
theorem definedEscapeSteps_eq_of_isAllTimeDefined {z₀ c x : ℂ} (h : IsAllTimeDefined z₀ c x)
    (r : ℝ) :
    definedEscapeSteps z₀ c r x = {n : ℕ | r < ‖orbitSeq z₀ c x n‖} := by
  ext n
  simp [h n]

/-- `escapeTime z₀ c r x = ⊤` if and only if no well-defined iterate exceeds $r$. -/
theorem escapeTime_eq_top_iff {z₀ c : ℂ} {r : ℝ} {x : ℂ} :
    escapeTime z₀ c r x = ⊤ ↔ definedEscapeSteps z₀ c r x = ∅ := by
  rw [escapeTime_def, sInf_eq_top]
  constructor
  · intro h
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hn
    have htop := h (n : ℕ∞) ⟨n, hn, rfl⟩
    exact ENat.natCast_ne_top n htop
  · rintro hempty _ ⟨n, hn, _⟩
    rw [hempty] at hn
    exact False.elim hn

/-- `escapeTime z₀ c r x = n` if and only if $n$ is the least well-defined escape step. -/
theorem escapeTime_eq_coe_iff {z₀ c : ℂ} {r : ℝ} {x : ℂ} {n : ℕ} :
    escapeTime z₀ c r x = (n : ℕ∞) ↔
      n ∈ definedEscapeSteps z₀ c r x ∧ ∀ m ∈ definedEscapeSteps z₀ c r x, n ≤ m := by
  rw [escapeTime_def]
  constructor
  · intro h
    have hmem : (n : ℕ∞) ∈ (Nat.cast : ℕ → ℕ∞) '' definedEscapeSteps z₀ c r x := by
      rw [← h]
      apply csInf_mem
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sInf_empty] at h
      exact ENat.natCast_ne_top n h.symm
    rcases hmem with ⟨k, hk, hkn⟩
    have hkeq : k = n := Nat.cast_injective hkn
    subst hkeq
    refine ⟨hk, fun m hm ↦ ?_⟩
    have hle : (k : ℕ∞) ≤ (m : ℕ∞) := by
      rw [← h]
      exact sInf_le ⟨m, hm, rfl⟩
    exact Nat.cast_le.mp hle
  · rintro ⟨hn, hmin⟩
    refine le_antisymm (sInf_le ⟨n, hn, rfl⟩) (le_sInf ?_)
    rintro _ ⟨m, hm, rfl⟩
    exact Nat.cast_le.mpr (hmin m hm)

/-- `(N : ℕ∞) < escapeTime z₀ c r x` if and only if no step $n \le N$ is a well-defined
escape step. -/
theorem lt_escapeTime_iff {z₀ c : ℂ} {r : ℝ} {x : ℂ} {N : ℕ} :
    (N : ℕ∞) < escapeTime z₀ c r x ↔
      ∀ n : ℕ, n ≤ N → n ∉ definedEscapeSteps z₀ c r x := by
  constructor
  · intro hlt n hn hmem
    have hle : escapeTime z₀ c r x ≤ (n : ℕ∞) := by
      rw [escapeTime_def]
      exact sInf_le ⟨n, hmem, rfl⟩
    have hN : (N : ℕ∞) < (n : ℕ∞) := lt_of_lt_of_le hlt hle
    exact not_lt_of_ge hn (Nat.cast_lt.mp hN)
  · intro hnot
    by_contra hle
    push Not at hle
    have hne_top : escapeTime z₀ c r x ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top N) hle
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne_top
    have hk' : escapeTime z₀ c r x = (k : ℕ∞) := hk
    obtain ⟨hkmem, _⟩ := escapeTime_eq_coe_iff.mp hk'
    rw [hk'] at hle
    exact hnot k (Nat.cast_le.mp hle) hkmem

private lemma purePower_isAllTimeDefined_and_ne_zero {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (x : ℂ) :
    IsAllTimeDefined z₀ 0 x ∧ ∀ n : ℕ, orbitSeq z₀ 0 x n ≠ 0 := by
  let orb : ℕ → ℂ := Nat.rec z₀ (fun _ w ↦ w ^ x)
  have hne : ∀ n : ℕ, orb n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hz₀
    | succ n ih =>
      change orb n ^ x ≠ 0
      rw [Complex.cpow_def_of_ne_zero ih]
      exact Complex.exp_ne_zero _
  obtain ⟨hdef, horb⟩ := isAllTimeDefined_of_forall_ne_zero (z₀ := z₀) (c := 0) (x := x)
    orb rfl (fun _ ↦ by simp [orb]) hne
  exact ⟨hdef, fun n ↦ by rw [horb n]; exact hne n⟩

end EscapeTimeDefinition

/-! ### Theorem 3.6 and Remark 3.5: Strict-Threshold Escape-Time Discontinuity at $x = 1$ -/

section EscapeTimeDiscontinuity

/-- For $z_0 = e$ and $c = 0$, the orbit is well-defined for every $x \in \mathbb{C}$ and every
$n \ge 0$. -/
theorem isAllTimeDefined_exp_one_zero (x : ℂ) :
    IsAllTimeDefined (Complex.exp 1) 0 x :=
  (purePower_isAllTimeDefined_and_ne_zero (Complex.exp_ne_zero 1) x).1

private lemma orbitSeq_exp_one_zero_ne_zero (x : ℂ) (n : ℕ) :
    orbitSeq (Complex.exp 1) 0 x n ≠ 0 :=
  (purePower_isAllTimeDefined_and_ne_zero (Complex.exp_ne_zero 1) x).2 n

/-- At $(z_0, c, x) = (e, 0, 1)$, the orbit stays identically equal to $e$. -/
theorem orbitSeq_exp_one_zero_one (n : ℕ) :
    orbitSeq (Complex.exp 1) 0 1 n = Complex.exp 1 := by
  have hdef := isAllTimeDefined_exp_one_zero 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbitSeq_succ_of_isAllTimeDefined hdef n, ih, Complex.cpow_one, add_zero]

/-- $x_0 = 1$ belongs to $E(e, 0)$. -/
theorem one_mem_exponentSet_exp_one_zero :
    (1 : ℂ) ∈ exponentSet (Complex.exp 1) 0 := by
  rw [mem_exponentSet_iff]
  refine ⟨isAllTimeDefined_exp_one_zero 1,
    isBoundedOrbit_iff_exists_le.mpr ⟨Real.exp 1, fun n ↦ ?_⟩⟩
  rw [orbitSeq_exp_one_zero_one n, ← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]

/-- Along real exponents $y \in \mathbb{R}$, the orbit of $(e, 0)$ satisfies
$z_n(y) = e^{y^n}$. -/
theorem orbitSeq_exp_one_zero_ofReal (y : ℝ) (n : ℕ) :
    orbitSeq (Complex.exp 1) 0 (y : ℂ) n = Complex.exp ((y ^ n : ℝ) : ℂ) := by
  have hdef := isAllTimeDefined_exp_one_zero (y : ℂ)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbitSeq_succ_of_isAllTimeDefined hdef n, ih, add_zero,
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), ← Complex.ofReal_exp,
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm,
      ← Complex.ofReal_mul]
    congr 2
    ring

/-- For real $y > 1$, the orbit norms $\lVert z_n(y) \rVert = e^{y^n}$ diverge to $+\infty$. -/
theorem tendsto_orbitSeq_exp_one_zero_of_one_lt {y : ℝ} (hy : 1 < y) :
    Tendsto (fun n : ℕ ↦ ‖orbitSeq (Complex.exp 1) 0 (y : ℂ) n‖) atTop atTop := by
  have hnorm : (fun n : ℕ ↦ ‖orbitSeq (Complex.exp 1) 0 (y : ℂ) n‖) =
      fun n : ℕ ↦ Real.exp (y ^ n) := by
    ext n
    rw [orbitSeq_exp_one_zero_ofReal y n, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm]
  exact Real.tendsto_exp_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hy)

/-- For real $y > 1$, $y \notin E(e, 0)$. -/
theorem ofReal_notMem_exponentSet_exp_one_zero_of_one_lt {y : ℝ} (hy : 1 < y) :
    (y : ℂ) ∉ exponentSet (Complex.exp 1) 0 := by
  rw [mem_exponentSet_iff, isBoundedOrbit_iff_exists_le]
  rintro ⟨_, B, hB⟩
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (tendsto_orbitSeq_exp_one_zero_of_one_lt hy)) (B + 1))
  linarith [hn n le_rfl, hB n]

/-- $x_0 = 1$ lies on the topological boundary $\partial E(e, 0)$. -/
theorem one_mem_frontier_exponentSet_exp_one_zero :
    (1 : ℂ) ∈ frontier (exponentSet (Complex.exp 1) 0) := by
  rw [frontier, Set.mem_sdiff]
  refine ⟨subset_closure one_mem_exponentSet_exp_one_zero, ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  rintro ⟨δ, hδ, hsub⟩
  let x' : ℝ := 1 + δ / 2
  have hx'_mem : (x' : ℂ) ∈ Metric.ball (1 : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (x' : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by
      dsimp [x']
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact ofReal_notMem_exponentSet_exp_one_zero_of_one_lt (by dsimp [x']; linarith) (hsub hx'_mem)

/-- At $r = e$ and $x_0 = 1$, $T_e(1) = +\infty$. -/
theorem escapeTime_exp_one_zero_exp_one_one :
    escapeTime (Complex.exp 1) 0 (Real.exp 1) 1 = ⊤ := by
  rw [escapeTime_eq_top_iff, definedEscapeSteps_eq_of_isAllTimeDefined
    (isAllTimeDefined_exp_one_zero 1)]
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, orbitSeq_exp_one_zero_one n,
    Complex.norm_exp, Complex.one_re]
  exact lt_irrefl _

/-- Along the sequence $x_k = 1 + \frac{1}{k + 1} \to 1$, $T_e(x_k) = 1$ for every $k \ge 0$. -/
theorem escapeTime_exp_one_zero_exp_one_one_add_inv (k : ℕ) :
    escapeTime (Complex.exp 1) 0 (Real.exp 1) (1 + ((1 : ℝ) / ((k : ℝ) + 1) : ℂ)) = 1 := by
  let xk : ℝ := 1 + 1 / ((k : ℝ) + 1)
  have hxk_cast : (1 + ((1 : ℝ) / ((k : ℝ) + 1) : ℂ)) = (xk : ℂ) := by
    dsimp [xk]
    push_cast
    rfl
  rw [hxk_cast, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, escapeTime_eq_coe_iff,
    definedEscapeSteps_eq_of_isAllTimeDefined (isAllTimeDefined_exp_one_zero (xk : ℂ))]
  have hxk_gt : 1 < xk := by
    dsimp [xk]
    have hk : 0 < (k : ℝ) + 1 := by positivity
    linarith [one_div_pos.mpr hk]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, orbitSeq_exp_one_zero_ofReal xk 1, pow_one,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_exp.mpr hxk_gt
  · by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    rw [Set.mem_ofPred_eq, orbitSeq_zero, Complex.norm_exp, Complex.one_re] at hm
    exact lt_irrefl _ hm

/-- **Theorem 3.6 (discontinuity conclusion)**: for $(z_0, c, r) = (e, 0, e)$, the
extended-valued escape-time function $T_e$ is discontinuous at $x_0 = 1$. -/
theorem not_continuousAt_escapeTime_exp_one_zero_exp_one :
    ¬ ContinuousAt (escapeTime (Complex.exp 1) 0 (Real.exp 1)) 1 := by
  intro hcont
  let seq : ℕ → ℂ := fun k ↦ 1 + ((1 : ℝ) / ((k : ℝ) + 1) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h0C : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1) : ℂ)) atTop (𝓝 0) := by
      have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      have h0eq : (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1) : ℂ)) =
          Complex.ofReal ∘ fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) := by
        ext k
        simp
      rw [h0eq, ← Complex.ofReal_zero]
      exact hcomp
    simpa [seq] using tendsto_const_nhds.add h0C
  have hlim : Tendsto (fun k : ℕ ↦ escapeTime (Complex.exp 1) 0 (Real.exp 1) (seq k))
      atTop (𝓝 (escapeTime (Complex.exp 1) 0 (Real.exp 1) 1)) :=
    hcont.tendsto.comp hseq_tend
  have hconst : (fun k : ℕ ↦ escapeTime (Complex.exp 1) 0 (Real.exp 1) (seq k)) =
      fun _ ↦ (1 : ℕ∞) := funext escapeTime_exp_one_zero_exp_one_one_add_inv
  rw [hconst, escapeTime_exp_one_zero_exp_one_one] at hlim
  exact ENat.natCast_ne_top 1
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℕ∞))) hlim)

/-- **Theorem 3.6**: combined statement of boundary membership $1 \in \partial E(e, 0)$, nearby
real escape and divergence for $1 < x' < 1 + \delta$, and discontinuity of $T_e$ at $x_0 = 1$. -/
theorem strict_threshold_escape_time_discontinuity_at_one :
    (1 : ℂ) ∈ frontier (exponentSet (Complex.exp 1) 0) ∧
      IsBoundedOrbit (Complex.exp 1) 0 1 ∧
      (∀ δ : ℝ, 0 < δ → ∃ x' : ℝ, 1 < x' ∧ x' < 1 + δ ∧
        Real.exp 1 < ‖orbitSeq (Complex.exp 1) 0 (x' : ℂ) 1‖ ∧
        Tendsto (fun n : ℕ ↦ ‖orbitSeq (Complex.exp 1) 0 (x' : ℂ) n‖) atTop atTop) ∧
      ¬ ContinuousAt (escapeTime (Complex.exp 1) 0 (Real.exp 1)) 1 := by
  refine ⟨one_mem_frontier_exponentSet_exp_one_zero,
    (mem_exponentSet_iff.mp one_mem_exponentSet_exp_one_zero).2,
    fun δ hδ ↦ ?_, not_continuousAt_escapeTime_exp_one_zero_exp_one⟩
  let x' : ℝ := 1 + δ / 2
  have hx'1 : 1 < x' := by dsimp [x']; linarith
  refine ⟨x', hx'1, by dsimp [x']; linarith, ?_,
    tendsto_orbitSeq_exp_one_zero_of_one_lt hx'1⟩
  rw [orbitSeq_exp_one_zero_ofReal x' 1, pow_one, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_exp.mpr hx'1

/-- **Remark 3.5 (subcritical threshold)**: for $0 < r < e$, $T_r \equiv 0$ on $\mathbb{C}$
when $(z_0, c) = (e, 0)$. -/
theorem escapeTime_exp_one_zero_eq_zero_of_lt {r : ℝ} (hr : r < Real.exp 1) (x : ℂ) :
    escapeTime (Complex.exp 1) 0 r x = 0 := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, escapeTime_eq_coe_iff]
  refine ⟨?_, fun _ _ ↦ Nat.zero_le _⟩
  rw [mem_definedEscapeSteps_iff, orbitSeq_zero, Complex.norm_exp, Complex.one_re]
  exact ⟨(isAllTimeDefined_exp_one_zero x) 0, hr⟩

/-- **Remark 3.5 (subcritical continuity)**: for $0 < r < e$, $T_r$ is continuous at $x_0 = 1$. -/
theorem continuousAt_escapeTime_exp_one_zero_of_lt {r : ℝ} (hr : r < Real.exp 1) :
    ContinuousAt (escapeTime (Complex.exp 1) 0 r) 1 := by
  have hfun : escapeTime (Complex.exp 1) 0 r = fun _ ↦ (0 : ℕ∞) :=
    funext (escapeTime_exp_one_zero_eq_zero_of_lt hr)
  rw [hfun]
  exact continuousAt_const

private lemma continuousAt_orbitSeq_exp_one_zero_one (n : ℕ) :
    ContinuousAt (fun x : ℂ ↦ orbitSeq (Complex.exp 1) 0 x n) 1 := by
  induction n with
  | zero =>
    simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ Complex.exp 1) 1)
  | succ n ih =>
    have hfun : (fun x : ℂ ↦ orbitSeq (Complex.exp 1) 0 x (n + 1)) =
        fun x : ℂ ↦ Complex.exp (x * Complex.log (orbitSeq (Complex.exp 1) 0 x n)) := by
      ext x
      rw [orbitSeq_succ_of_isAllTimeDefined (isAllTimeDefined_exp_one_zero x) n, add_zero,
        Complex.cpow_def_of_ne_zero (orbitSeq_exp_one_zero_ne_zero x n), mul_comm]
    rw [hfun]
    have hslit : orbitSeq (Complex.exp 1) 0 1 n ∈ Complex.slitPlane := by
      rw [orbitSeq_exp_one_zero_one n, Complex.mem_slitPlane_iff]
      left
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re]
      exact Real.exp_pos 1
    have hlog_cont : ContinuousAt
        (fun x : ℂ ↦ Complex.log (orbitSeq (Complex.exp 1) 0 x n)) 1 :=
      ContinuousAt.comp (g := Complex.log) (f := fun x : ℂ ↦ orbitSeq (Complex.exp 1) 0 x n)
        (continuousAt_clog hslit) ih
    exact Complex.continuous_exp.continuousAt.comp (continuousAt_id.mul hlog_cont)

/-- **Remark 3.5 (supercritical continuity)**: for $r > e$, $T_r$ is continuous at $x_0 = 1$
in the order topology on $\mathbb{N}^\infty$. -/
theorem continuousAt_escapeTime_exp_one_zero_of_gt {r : ℝ} (hr : Real.exp 1 < r) :
    ContinuousAt (escapeTime (Complex.exp 1) 0 r) 1 := by
  have hval1 : escapeTime (Complex.exp 1) 0 r 1 = ⊤ := by
    rw [escapeTime_eq_top_iff, definedEscapeSteps_eq_of_isAllTimeDefined
      (isAllTimeDefined_exp_one_zero 1)]
    ext n
    rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, orbitSeq_exp_one_zero_one n,
      Complex.norm_exp, Complex.one_re]
    exact not_lt_of_ge hr.le
  rw [ContinuousAt, hval1, nhds_top_order]
  refine Filter.tendsto_iInf.mpr fun a ↦ Filter.tendsto_iInf.mpr fun ha ↦ ?_
  lift a to ℕ using ha.ne
  rw [tendsto_principal, Filter.eventually_iff]
  have hstep_nhds : ∀ n : ℕ, {x : ℂ | ‖orbitSeq (Complex.exp 1) 0 x n‖ ≤ r} ∈ 𝓝 (1 : ℂ) := by
    intro n
    have hcont_norm : ContinuousAt (fun x : ℂ ↦ ‖orbitSeq (Complex.exp 1) 0 x n‖) 1 :=
      continuous_norm.continuousAt.comp (continuousAt_orbitSeq_exp_one_zero_one n)
    have hlt1 : ‖orbitSeq (Complex.exp 1) 0 1 n‖ < r := by
      rw [orbitSeq_exp_one_zero_one n, ← Complex.ofReal_one, ← Complex.ofReal_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 1)]
      exact hr
    exact Filter.mem_of_superset (hcont_norm (Iio_mem_nhds hlt1)) fun _ hx ↦ le_of_lt hx
  have hball_nhds : (⋂ n ∈ Finset.range (a + 1),
      {x : ℂ | ‖orbitSeq (Complex.exp 1) 0 x n‖ ≤ r}) ∈ 𝓝 (1 : ℂ) :=
    (Filter.biInter_finset_mem (Finset.range (a + 1))).mpr fun n _ ↦ hstep_nhds n
  refine Filter.mem_of_superset hball_nhds fun x hx ↦ ?_
  dsimp only [Set.mem_ofPred_eq]
  rw [Set.mem_Ioi, lt_escapeTime_iff, definedEscapeSteps_eq_of_isAllTimeDefined
    (isAllTimeDefined_exp_one_zero x)]
  intro n hn hgt
  rw [Set.mem_ofPred_eq] at hgt
  rw [Set.mem_iInter₂] at hx
  have hle := hx n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact not_lt_of_ge hle hgt

end EscapeTimeDiscontinuity

/-! ### Theorem 3.7: Principal-Argument Vertical Boundedness Asymmetry at $x = 2$ -/

section VerticalAsymmetry

/-- Step 1 of Theorem 3.7: $x_0 = 2 \in E(i, 0)$, with orbit $i, -1, 1, 1, \ldots$. -/
theorem two_mem_exponentSet_I_zero :
    (2 : ℂ) ∈ exponentSet Complex.I 0 := by
  let seq : ℕ → ℂ
    | 0 => Complex.I
    | 1 => -1
    | _ + 2 => 1
  have hstep : ∀ n : ℕ, seq (n + 1) = seq n ^ (2 : ℂ) + 0 := by
    intro n
    rcases n with _ | _ | n
    · simp [seq]
    · simp [seq]
    · simp [seq]
  have hne : ∀ n : ℕ, seq n ≠ 0 := by
    intro n
    rcases n with _ | _ | n
    · exact Complex.I_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero
  obtain ⟨hdef, hseq⟩ := isAllTimeDefined_of_forall_ne_zero seq rfl hstep hne
  refine mem_exponentSet_iff.mpr ⟨hdef, isBoundedOrbit_iff_exists_le.mpr ⟨1, fun n ↦ ?_⟩⟩
  rw [hseq n]
  rcases n with _ | _ | n <;> simp [seq]

private lemma isAllTimeDefined_I_zero (x : ℂ) :
    IsAllTimeDefined Complex.I 0 x :=
  (purePower_isAllTimeDefined_and_ne_zero Complex.I_ne_zero x).1

private lemma orbitSeq_I_zero_ne_zero (x : ℂ) (n : ℕ) :
    orbitSeq Complex.I 0 x n ≠ 0 :=
  (purePower_isAllTimeDefined_and_ne_zero Complex.I_ne_zero x).2 n

private lemma norm_orbitSeq_I_zero_succ (x : ℂ) (n : ℕ) :
    ‖orbitSeq Complex.I 0 x (n + 1)‖ =
      Real.exp (x.re * Real.log ‖orbitSeq Complex.I 0 x n‖ -
        x.im * Complex.arg (orbitSeq Complex.I 0 x n)) := by
  have hdef := isAllTimeDefined_I_zero x
  have hne := orbitSeq_I_zero_ne_zero x n
  rw [orbitSeq_succ_of_isAllTimeDefined hdef n, add_zero, Complex.cpow_def_of_ne_zero hne,
    Complex.norm_exp, mul_comm, Complex.mul_re, Complex.log_re, Complex.log_im]

private lemma arg_neg_ofReal_of_pos {r : ℝ} (hr : 0 < r) :
    Complex.arg (-(r : ℂ)) = Real.pi :=
  Complex.arg_eq_pi_iff.mpr ⟨by simp [hr], by simp⟩

/-- First iterate at $x_+ = 2 + i\varepsilon$: $z_1^+ = -e^{-\varepsilon\pi / 2}$. -/
theorem orbitSeq_I_zero_two_add_mul_I_one (ε : ℝ) :
    orbitSeq Complex.I 0 (2 + (ε : ℂ) * Complex.I) 1 =
      -(Real.exp (-ε * Real.pi / 2) : ℂ) := by
  let x : ℂ := 2 + (ε : ℂ) * Complex.I
  have hdef := isAllTimeDefined_I_zero x
  rw [orbitSeq_succ_of_isAllTimeDefined hdef 0, orbitSeq_zero, add_zero,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
  have harg : ((Real.pi : ℂ) / 2 * Complex.I) * x =
      ((-ε * Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    dsimp [x]
    push_cast
    linear_combination ((ε : ℂ) * (Real.pi : ℂ) / 2) * Complex.I_sq
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, ← Complex.ofReal_exp]

/-- First iterate at $x_- = 2 - i\varepsilon$: $z_1^- = -e^{\varepsilon\pi / 2}$. -/
theorem orbitSeq_I_zero_two_sub_mul_I_one (ε : ℝ) :
    orbitSeq Complex.I 0 (2 - (ε : ℂ) * Complex.I) 1 =
      -(Real.exp (ε * Real.pi / 2) : ℂ) := by
  let x : ℂ := 2 - (ε : ℂ) * Complex.I
  have hdef := isAllTimeDefined_I_zero x
  rw [orbitSeq_succ_of_isAllTimeDefined hdef 0, orbitSeq_zero, add_zero,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
  have harg : ((Real.pi : ℂ) / 2 * Complex.I) * x =
      ((ε * Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    dsimp [x]
    push_cast
    linear_combination (-(ε : ℂ) * (Real.pi : ℂ) / 2) * Complex.I_sq
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, ← Complex.ofReal_exp]

private lemma norm_orbitSeq_I_zero_two_add_mul_I_two (ε : ℝ) :
    ‖orbitSeq Complex.I 0 (2 + (ε : ℂ) * Complex.I) 2‖ = Real.exp (-2 * ε * Real.pi) := by
  let x : ℂ := 2 + (ε : ℂ) * Complex.I
  have hxre : x.re = 2 := by simp [x]
  have hxim : x.im = ε := by simp [x]
  rw [norm_orbitSeq_I_zero_succ x 1, hxre, hxim, orbitSeq_I_zero_two_add_mul_I_one ε,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp,
    arg_neg_ofReal_of_pos (Real.exp_pos _)]
  congr 1
  ring

private lemma norm_orbitSeq_I_zero_two_sub_mul_I_two (ε : ℝ) :
    ‖orbitSeq Complex.I 0 (2 - (ε : ℂ) * Complex.I) 2‖ = Real.exp (2 * ε * Real.pi) := by
  let x : ℂ := 2 - (ε : ℂ) * Complex.I
  have hxre : x.re = 2 := by simp [x]
  have hxim : x.im = -ε := by simp [x]
  rw [norm_orbitSeq_I_zero_succ x 1, hxre, hxim, orbitSeq_I_zero_two_sub_mul_I_one ε,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp,
    arg_neg_ofReal_of_pos (Real.exp_pos _)]
  congr 1
  ring

/-- Step 4 of Theorem 3.7: for every $\varepsilon > 0$, the orbit of $x_+ = 2 + i\varepsilon$
converges to $0$ in modulus. -/
theorem tendsto_norm_orbitSeq_I_zero_two_add_mul_I_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ‖orbitSeq Complex.I 0 (2 + (ε : ℂ) * Complex.I) n‖) atTop (𝓝 0) := by
  let x : ℂ := 2 + (ε : ℂ) * Complex.I
  have hxre : x.re = 2 := by simp [x]
  have hxim : x.im = ε := by simp [x]
  have hstep_le : ∀ n : ℕ, ‖orbitSeq Complex.I 0 x (n + 1)‖ ≤
      Real.exp (ε * Real.pi) * ‖orbitSeq Complex.I 0 x n‖ ^ 2 := by
    intro n
    rw [norm_orbitSeq_I_zero_succ x n, hxre, hxim, Real.exp_sub, two_mul, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr (orbitSeq_I_zero_ne_zero x n)), ← sq,
      div_eq_mul_inv, ← Real.exp_neg, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [Complex.neg_pi_lt_arg (orbitSeq Complex.I 0 x n)]
  have h2 : ‖orbitSeq Complex.I 0 x 2‖ ≤ Real.exp (-2 * ε * Real.pi) :=
    (norm_orbitSeq_I_zero_two_add_mul_I_two ε).le
  have hgeom : ∀ k : ℕ,
      ‖orbitSeq Complex.I 0 x (k + 2)‖ ≤
        Real.exp (-2 * ε * Real.pi) * (Real.exp (-ε * Real.pi)) ^ k := by
    intro k
    induction k with
    | zero => simpa using h2
    | succ k ih =>
      have hle_base : ‖orbitSeq Complex.I 0 x (k + 2)‖ ≤ Real.exp (-2 * ε * Real.pi) := by
        refine ih.trans ?_
        have hpow : (Real.exp (-ε * Real.pi)) ^ k ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))
        nlinarith [Real.exp_pos (-2 * ε * Real.pi)]
      have hidx : k + 1 + 2 = (k + 2) + 1 := by ring
      rw [hidx]
      calc ‖orbitSeq Complex.I 0 x ((k + 2) + 1)‖
          ≤ Real.exp (ε * Real.pi) * ‖orbitSeq Complex.I 0 x (k + 2)‖ ^ 2 := hstep_le (k + 2)
        _ = (Real.exp (ε * Real.pi) * ‖orbitSeq Complex.I 0 x (k + 2)‖) *
              ‖orbitSeq Complex.I 0 x (k + 2)‖ := by ring
        _ ≤ (Real.exp (ε * Real.pi) * Real.exp (-2 * ε * Real.pi)) *
              (Real.exp (-2 * ε * Real.pi) * (Real.exp (-ε * Real.pi)) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hle_base (Real.exp_pos _).le) ih
            (norm_nonneg _) (by positivity)
        _ = Real.exp (-2 * ε * Real.pi) * (Real.exp (-ε * Real.pi)) ^ (k + 1) := by
          rw [← Real.exp_add, pow_succ]
          have hexp : ε * Real.pi + -2 * ε * Real.pi = -ε * Real.pi := by ring
          rw [hexp]
          ring
  have hlt1 : Real.exp (-ε * Real.pi) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have htend_rhs : Tendsto (fun k : ℕ ↦
      Real.exp (-2 * ε * Real.pi) * (Real.exp (-ε * Real.pi)) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).const_mul
        (Real.exp (-2 * ε * Real.pi))
  have htend_shift : Tendsto (fun k : ℕ ↦ ‖orbitSeq Complex.I 0 x (k + 2)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun _ ↦ norm_nonneg _) hgeom
  exact (tendsto_add_atTop_iff_nat 2).mp htend_shift

/-- For every $\varepsilon > 0$, $2 + i\varepsilon \in E(i, 0)$. -/
theorem two_add_mul_I_mem_exponentSet_I_zero {ε : ℝ} (hε : 0 < ε) :
    2 + (ε : ℂ) * Complex.I ∈ exponentSet Complex.I 0 := by
  rw [mem_exponentSet_iff, isBoundedOrbit_iff_exists_le]
  refine ⟨isAllTimeDefined_I_zero _, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_norm_orbitSeq_I_zero_two_add_mul_I_zero hε)) 1 zero_lt_one)
  let f : ℕ → ℝ := fun k ↦ ‖orbitSeq Complex.I 0 (2 + (ε : ℂ) * Complex.I) k‖
  refine ⟨max 1 (∑ k ∈ Finset.range N, f k), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist.le.trans (le_max_left _ _)
  · push Not at hn
    have hle : f n ≤ ∑ k ∈ Finset.range N, f k :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
    exact hle.trans (le_max_right _ _)

/-- Step 5 of Theorem 3.7: for every $\varepsilon > 0$, the orbit of $x_- = 2 - i\varepsilon$
diverges to $+\infty$ in modulus. -/
theorem tendsto_norm_orbitSeq_I_zero_two_sub_mul_I_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ‖orbitSeq Complex.I 0 (2 - (ε : ℂ) * Complex.I) n‖) atTop atTop := by
  let x : ℂ := 2 - (ε : ℂ) * Complex.I
  have hxre : x.re = 2 := by simp [x]
  have hxim : x.im = -ε := by simp [x]
  let s : ℕ → ℝ := fun n ↦ Real.log ‖orbitSeq Complex.I 0 x n‖
  have hs_step : ∀ n : ℕ, 2 * s n - ε * Real.pi ≤ s (n + 1) := by
    intro n
    dsimp [s]
    rw [norm_orbitSeq_I_zero_succ x n, hxre, hxim, Real.log_exp]
    nlinarith [Complex.neg_pi_lt_arg (orbitSeq Complex.I 0 x n)]
  have hs2 : s 2 = 2 * ε * Real.pi := by
    dsimp [s]
    rw [norm_orbitSeq_I_zero_two_sub_mul_I_two ε, Real.log_exp]
  have hs_low : ∀ k : ℕ, ε * Real.pi + (2 : ℝ) ^ k * (ε * Real.pi) ≤ s (k + 2) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, pow_zero, one_mul]
      linarith [hs2]
    | succ k ih =>
      have hidx : k + 1 + 2 = (k + 2) + 1 := by ring
      rw [hidx]
      have h1 := hs_step (k + 2)
      rw [pow_succ']
      linarith
  have hnorm_low : ∀ k : ℕ,
      Real.exp (ε * Real.pi + (2 : ℝ) ^ k * (ε * Real.pi)) ≤
        ‖orbitSeq Complex.I 0 x (k + 2)‖ := by
    intro k
    have hlog := Real.exp_le_exp.mpr (hs_low k)
    rwa [Real.exp_log (norm_pos_iff.mpr (orbitSeq_I_zero_ne_zero x (k + 2)))] at hlog
  have htend_exp : Tendsto (fun k : ℕ ↦
      Real.exp (ε * Real.pi + (2 : ℝ) ^ k * (ε * Real.pi))) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    exact Filter.tendsto_atTop_add_const_left atTop (ε * Real.pi)
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
        (mul_pos hε Real.pi_pos))
  have htend_shift : Tendsto (fun k : ℕ ↦ ‖orbitSeq Complex.I 0 x (k + 2)‖) atTop atTop :=
    tendsto_atTop_mono hnorm_low htend_exp
  exact (tendsto_add_atTop_iff_nat 2).mp htend_shift

/-- For every $\varepsilon > 0$, $2 - i\varepsilon \notin E(i, 0)$. -/
theorem two_sub_mul_I_notMem_exponentSet_I_zero {ε : ℝ} (hε : 0 < ε) :
    2 - (ε : ℂ) * Complex.I ∉ exponentSet Complex.I 0 := by
  rw [mem_exponentSet_iff, isBoundedOrbit_iff_exists_le]
  rintro ⟨_, B, hB⟩
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp (tendsto_norm_orbitSeq_I_zero_two_sub_mul_I_atTop hε)) (B + 1))
  linarith [hn n le_rfl, hB n]

/-- Step 6 of Theorem 3.7: $x_0 = 2 \in \partial E(i, 0)$. -/
theorem two_mem_frontier_exponentSet_I_zero :
    (2 : ℂ) ∈ frontier (exponentSet Complex.I 0) := by
  rw [frontier, Set.mem_sdiff]
  refine ⟨subset_closure two_mem_exponentSet_I_zero, ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  rintro ⟨δ, hδ, hsub⟩
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hmem : 2 - (ε : ℂ) * Complex.I ∈ Metric.ball (2 : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (2 - (ε : ℂ) * Complex.I) - 2 = -((ε : ℂ) * Complex.I) := by ring
    rw [hdiff, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hε]
    exact half_lt_self hδ
  exact two_sub_mul_I_notMem_exponentSet_I_zero hε (hsub hmem)

/-- **Theorem 3.7**: combined statement of the principal-argument vertical boundedness asymmetry
at $x_0 = 2$ for $(z_0, c) = (i, 0)$. -/
theorem principal_argument_vertical_asymmetry_at_two :
    (2 : ℂ) ∈ exponentSet Complex.I 0 ∧
      (∀ ε : ℝ, 0 < ε →
        2 + (ε : ℂ) * Complex.I ∈ exponentSet Complex.I 0 ∧
        2 - (ε : ℂ) * Complex.I ∉ exponentSet Complex.I 0 ∧
        Tendsto (fun n : ℕ ↦ ‖orbitSeq Complex.I 0 (2 + (ε : ℂ) * Complex.I) n‖) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ ‖orbitSeq Complex.I 0 (2 - (ε : ℂ) * Complex.I) n‖) atTop atTop) ∧
      (2 : ℂ) ∈ frontier (exponentSet Complex.I 0) :=
  ⟨two_mem_exponentSet_I_zero,
    fun _ hε ↦ ⟨two_add_mul_I_mem_exponentSet_I_zero hε,
      two_sub_mul_I_notMem_exponentSet_I_zero hε,
      tendsto_norm_orbitSeq_I_zero_two_add_mul_I_zero hε,
      tendsto_norm_orbitSeq_I_zero_two_sub_mul_I_atTop hε⟩,
    two_mem_frontier_exponentSet_I_zero⟩

end VerticalAsymmetry

end Papers.arxiv_2608_07560
