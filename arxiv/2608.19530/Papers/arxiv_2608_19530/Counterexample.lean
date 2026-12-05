module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine
   Systems", arXiv:2608.19530, https://arxiv.org/abs/2608.19530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19530.CitocDynamics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Counterexample: Non-PWA Infinite-Horizon Value Function for a 2D Linear System

Formalizes Section 3 (`\label{sec:counterexample}`), Appendix A (`\label{app:proof}`), and
Appendix B (`\label{app:explicit}`) of `arXiv:2608.19530v1`, constructing an asymptotically
stable, controllable 2-dimensional linear system with $\ell_1$ stage cost whose finite-horizon
dynamic programming value functions $J_k$ are piecewise affine for every $k \ge 1$, yet whose
infinite-horizon optimal value function $J^\star_\infty$ is **not** piecewise affine on the
compact invariant box $\mathcal{X} = [-10, 10] \times [-2, 2]$.

## Main definitions

* `Papers.«arxiv-2608.19530».counterexampleA`, `counterexampleB`, `counterexampleQ`,
  `counterexampleR`, `counterexamplePwaSystem`, `counterexampleCitoc`: the 2D Jordan block
  system (`\label{eq:lin_sys}`) and its CITOC problem (`\label{citoc_lin}`).
* `Papers.«arxiv-2608.19530».coeffC`, `coeffD`, `coeffR1`, `coeffR2`, `r1Inf`, `r2Inf`: the
  coefficient recurrences (`\label{eq:coeff_init}`, `\label{eq:coeff_updates}`) and their limits
  (`\label{eq:coeff_convergence}`).
* `Papers.«arxiv-2608.19530».counterexampleJInf`: closed-form infinite-horizon value function
  $J^\star_\infty(x) = \sum_{j=0}^\infty (|c_j x_1 + d_j x_2| + |c_j x_2|)$.
* `Papers.«arxiv-2608.19530».counterexampleBox`: the compact invariant rectangle
  $\mathcal{X} = [-10, 10] \times [-2, 2]$.

## Main results

* `Papers.«arxiv-2608.19530».lemma3_triangle_lower_bound` and `lemma3_isLeast`: Lemma 3
  (`\label{lemma:aux}`), showing $u_1 = u_2 = 0$ minimizes the $\ell_1$-penalized affine sum.
* `Papers.«arxiv-2608.19530».prop1_part1_summable`, `prop1_part2_dpValue`, and
  `prop1_part2_infinite_horizon`: Proposition 1 (`\label{prop:closed_form}`).
* `Papers.«arxiv-2608.19530».appB_explicit_Pinf`: Appendix B (`\label{app:explicit}`) explicit
  affine formula for $P_\infty(x) = \sum_{j=0}^\infty a^j |x_1 + j x_2|$ on each cone.
* `Papers.«arxiv-2608.19530».counterexample_not_isPiecewiseAffineOn`: $J^\star_\infty$ for
  $a_1 = 0.8, a_2 = 1, R_1 = 5, R_2 = 31$ is not piecewise affine on $[-10, 10] \times [-2, 2]$.

## Source correspondence

* `root.tex`:
  - Section 3 (`\label{sec:counterexample}`, lines 169–276),
  - Appendix A (`\label{app:proof}`, lines 495–568),
  - Appendix B (`\label{app:explicit}`, lines 573–604).

## Formalization notes

* `root.tex` line 239 writes $r_{1,\infty} = \frac{1}{1 - |a_1|}$, dropping the leading $1 +$ from
  $r_{1,k} = 1 + \sum_{l=0}^{k-1} |a_1^l|$ (line 233, with $r_{1,0} = 1$ on line 202);
  Proposition 1 part 2 holds under $R_1 \ge \frac{1}{1 - |a_1|}$ (in particular for $R_1 = 5$ at
  $a_1 = 0.8$).
* `root.tex` line 597 writes $1 - a^2$ in the denominator of the second display for $P_\infty(x)$,
  whereas line 596 has the correct denominator $(1 - a)^2$.
* `root.tex` line 598 writes $-h x_2 \le x_1 < (-h + 1) x_2$, whereas $h = \lfloor -x_1/x_2 \rfloor$
  for $x_2 < 0$ (line 580) corresponds to $-h x_2 \le x_1 < -(h + 1) x_2$.
-/

public section

open Set Matrix Filter

namespace Papers.arxiv_2608_19530

/-! ### Lemma 3 (`\label{lemma:aux}`, Appendix A) -/

/-- Lemma 3 (`\label{lemma:aux}`, lines 497–520): if $R_1 \ge \sum_{i=1}^h |\alpha_{1,i}|$ and
$R_2 \ge \sum_{i=1}^h |\alpha_{2,i}|$, then for all $x_1, x_2, u_1, u_2 \in \mathbb{R}$,
$\sum_{i=1}^h |F_i(x_1, x_2)| \le R_1 |u_1| + R_2 |u_2| +
\sum_{i=1}^h |F_i(x_1, x_2) + \alpha_{1,i} u_1 + \alpha_{2,i} u_2|$. -/
theorem lemma3_triangle_lower_bound {h : ℕ} (F : Fin h → ℝ → ℝ → ℝ)
    (α₁ α₂ : Fin h → ℝ) {R₁ R₂ : ℝ}
    (hR₁ : ∑ i : Fin h, |α₁ i| ≤ R₁) (hR₂ : ∑ i : Fin h, |α₂ i| ≤ R₂)
    (x₁ x₂ u₁ u₂ : ℝ) :
    ∑ i : Fin h, |F i x₁ x₂| ≤
      R₁ * |u₁| + R₂ * |u₂| + ∑ i : Fin h, |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂| := by
  have hterm : ∀ i : Fin h, |F i x₁ x₂| ≤
      |α₁ i| * |u₁| + |α₂ i| * |u₂| + |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂| := by
    intro i
    have hid : F i x₁ x₂ =
        -(α₁ i * u₁ + α₂ i * u₂) + (F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂) := by ring
    calc
      |F i x₁ x₂|
          = |-(α₁ i * u₁ + α₂ i * u₂) + (F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂)| := by
            conv_lhs => rw [hid]
      _ ≤ |-(α₁ i * u₁ + α₂ i * u₂)| + |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂| := abs_add_le _ _
      _ = |α₁ i * u₁ + α₂ i * u₂| + |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂| := by rw [abs_neg]
      _ ≤ |α₁ i * u₁| + |α₂ i * u₂| + |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂| := by
            linarith [abs_add_le (α₁ i * u₁) (α₂ i * u₂)]
      _ = |α₁ i| * |u₁| + |α₂ i| * |u₂| + |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂| := by
            rw [abs_mul, abs_mul]
  calc
    ∑ i : Fin h, |F i x₁ x₂|
        ≤ ∑ i : Fin h,
            (|α₁ i| * |u₁| + |α₂ i| * |u₂| + |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂|) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin h, |α₁ i|) * |u₁| + (∑ i : Fin h, |α₂ i|) * |u₂| +
          ∑ i : Fin h, |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂| := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ R₁ * |u₁| + R₂ * |u₂| +
          ∑ i : Fin h, |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂| := by
          have h1 := mul_le_mul_of_nonneg_right hR₁ (abs_nonneg u₁)
          have h2 := mul_le_mul_of_nonneg_right hR₂ (abs_nonneg u₂)
          linarith

private theorem lemma3_attained_zero {h : ℕ} (F : Fin h → ℝ → ℝ → ℝ)
    (α₁ α₂ : Fin h → ℝ) (R₁ R₂ x₁ x₂ : ℝ) :
    R₁ * |(0 : ℝ)| + R₂ * |(0 : ℝ)| + ∑ i : Fin h, |F i x₁ x₂ + α₁ i * 0 + α₂ i * 0| =
      ∑ i : Fin h, |F i x₁ x₂| := by
  simp

/-- Lemma 3 (`\label{lemma:aux}`) in `IsLeast` form (`\label{eq:triangle}`). -/
theorem lemma3_isLeast {h : ℕ} (F : Fin h → ℝ → ℝ → ℝ)
    (α₁ α₂ : Fin h → ℝ) {R₁ R₂ : ℝ}
    (hR₁ : ∑ i : Fin h, |α₁ i| ≤ R₁) (hR₂ : ∑ i : Fin h, |α₂ i| ≤ R₂)
    (x₁ x₂ : ℝ) :
    IsLeast
      {v : ℝ | ∃ u₁ u₂ : ℝ,
        v = R₁ * |u₁| + R₂ * |u₂| + ∑ i : Fin h, |F i x₁ x₂ + α₁ i * u₁ + α₂ i * u₂|}
      (∑ i : Fin h, |F i x₁ x₂|) := by
  refine ⟨⟨0, 0, (lemma3_attained_zero F α₁ α₂ R₁ R₂ x₁ x₂).symm⟩, ?_⟩
  rintro _ ⟨u₁, u₂, rfl⟩
  exact lemma3_triangle_lower_bound F α₁ α₂ hR₁ hR₂ x₁ x₂ u₁ u₂

/-! ### 2D Jordan System and CITOC Formulation (`\label{eq:lin_sys}`–`\label{citoc_lin}`) -/

/-- State transition matrix $A = \begin{bmatrix} a_1 & a_2 \\ 0 & a_1 \end{bmatrix}$
(`\label{eq:lin_sys}`, lines 172–174). -/
def counterexampleA (a₁ a₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a₁, a₂; 0, a₁]

/-- Input matrix $B = I_2$ (`\label{eq:lin_sys}`, lines 175–177). -/
def counterexampleB : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- State stage-cost weight matrix $Q = I_2$ (`\label{eq:count_cost}`, line 185). -/
def counterexampleQ : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Input stage-cost weight matrix $R = \mathrm{diag}(R_1, R_2)$
(`\label{eq:count_cost}`, line 185). -/
def counterexampleR (R₁ R₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![R₁, 0; 0, R₂]

@[simp]
theorem counterexampleA_mulVec (a₁ a₂ : ℝ) (x : Fin 2 → ℝ) :
    counterexampleA a₁ a₂ *ᵥ x = ![a₁ * x 0 + a₂ * x 1, a₁ * x 1] := by
  ext i
  fin_cases i <;> simp [counterexampleA, mulVec, dotProduct]

theorem counterexamplePwaSystem_partition_valid (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty) :
    IsPolyhedralPartition (n := 4) (N := 1)
      (fun _ ↦ {z : Fin 4 → ℝ | ![z 0, z 1] ∈ X})
      (⋃ _ : Fin 1, {z : Fin 4 → ℝ | ![z 0, z 1] ∈ X}) := by
  let E : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0]
  have hpoly4 : IsMixedPolyhedron {z : Fin 4 → ℝ | ![z 0, z 1] ∈ X} := by
    have hpre := isMixedPolyhedron_preimage_affine hX_poly E 0
    have heq : {z : Fin 4 → ℝ | E *ᵥ z + 0 ∈ X} = {z : Fin 4 → ℝ | ![z 0, z 1] ∈ X} := by
      ext z
      have hEz : E *ᵥ z + 0 = ![z 0, z 1] := by
        ext i
        fin_cases i <;> simp [E, dotProduct, Fin.sum_univ_four]
      simp only [mem_ofPred_eq, hEz]
    rwa [heq] at hpre
  have hne4 : ({z : Fin 4 → ℝ | ![z 0, z 1] ∈ X}).Nonempty := by
    obtain ⟨x, hx⟩ := hX_ne
    refine ⟨stackStateInput x (0 : Fin 2 → ℝ), ?_⟩
    have hproj : ![stackStateInput x (0 : Fin 2 → ℝ) 0,
        stackStateInput x (0 : Fin 2 → ℝ) 1] = x := by
      ext i; fin_cases i <;> rfl
    simpa [hproj] using hx
  refine ⟨Nat.zero_lt_one, fun _ ↦ hpoly4, fun _ ↦ hne4, ?_, rfl⟩
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

/-- Single-region PWA representation of the constrained 2D linear system (`\label{eq:lin_sys}`,
`\label{citoc_lin}`) with joint domain $\mathcal{D}_1 = \mathcal{X} \times \mathbb{R}^2$. -/
@[expose] def counterexamplePwaSystem (a₁ a₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty) : PwaSystem 2 2 where
  numRegions := 1
  jointRegions := fun _ ↦ {z : Fin 4 → ℝ | ![z 0, z 1] ∈ X}
  stateMat := fun _ ↦ counterexampleA a₁ a₂
  inputMat := fun _ ↦ counterexampleB
  offset := fun _ ↦ 0
  partition_valid := counterexamplePwaSystem_partition_valid X hX_poly hX_ne

private theorem stackStateInput_mem_domain_iff (a₁ a₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty) (x u : Fin 2 → ℝ) :
    stackStateInput x u ∈ (counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).domain ↔ x ∈ X := by
  have hproj : ![stackStateInput x u 0, stackStateInput x u 1] = x := by
    ext i; fin_cases i <;> rfl
  rw [PwaSystem.mem_domain_iff]
  simp only [counterexamplePwaSystem, mem_ofPred_eq, hproj, exists_const]

private theorem counterexamplePwaSystem_eval_of_mem (a₁ a₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty)
    {x : Fin 2 → ℝ} (hx : x ∈ X) (u : Fin 2 → ℝ) :
    (counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).eval x u =
      counterexampleA a₁ a₂ *ᵥ x + u := by
  have hmem : stackStateInput x u ∈
      (counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).jointRegions ⟨0, Nat.zero_lt_one⟩ := by
    have hproj : ![stackStateInput x u 0, stackStateInput x u 1] = x := by
      ext i; fin_cases i <;> rfl
    change ![stackStateInput x u 0, stackStateInput x u 1] ∈ X
    rwa [hproj]
  rw [(counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).eval_eq_of_mem hmem]
  simp [counterexamplePwaSystem, counterexampleB]

/-- The CITOC problem (`\label{citoc_lin}`, lines 189–195) for the 2D Jordan system with $\ell_1$
stage cost (`\label{eq:count_cost}`). -/
@[expose] def counterexampleCitoc (a₁ a₂ R₁ R₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty) : CitocProblem 2 2 2 2 where
  sys := counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne
  normType := .l1
  Q := counterexampleQ
  R := counterexampleR R₁ R₂

/-- Stage cost formula (`\label{eq:count_cost}`, line 185):
$g(x, u) = |x_1| + |x_2| + R_1|u_1| + R_2|u_2|$ for $R_1, R_2 \ge 0$. -/
theorem counterexample_stageCost {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (x u : Fin 2 → ℝ) :
    stageCost .l1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (counterexampleR R₁ R₂) x u =
      |x 0| + |x 1| + R₁ * |u 0| + R₂ * |u 1| := by
  have hx0 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) 0 = x 0 := by simp [one_mulVec]
  have hx1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) 1 = x 1 := by simp [one_mulVec]
  have hu0 : (counterexampleR R₁ R₂ *ᵥ u) 0 = R₁ * u 0 := by
    simp [counterexampleR, mulVec, dotProduct]
  have hu1 : (counterexampleR R₁ R₂ *ᵥ u) 1 = R₂ * u 1 := by
    simp [counterexampleR, mulVec, dotProduct]
  change stageNorm .l1 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) +
      stageNorm .l1 (counterexampleR R₁ R₂ *ᵥ u) = _
  rw [stageNorm_l1_eq, stageNorm_l1_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    hx0, hx1, hu0, hu1, abs_mul, abs_mul, abs_of_nonneg hR₁, abs_of_nonneg hR₂]
  ring

private theorem dpFeasibleSet_zero_iff (prob : CitocProblem 2 2 2 2) (x : Fin 2 → ℝ) :
    x ∈ prob.dpFeasibleSet 0 ↔ ∃ u : Fin 2 → ℝ, stackStateInput x u ∈ prob.sys.domain :=
  Iff.rfl

private theorem dpFeasibleSet_succ_iff (prob : CitocProblem 2 2 2 2) (k : ℕ) (x : Fin 2 → ℝ) :
    x ∈ prob.dpFeasibleSet (k + 1) ↔
      ∃ u : Fin 2 → ℝ, stackStateInput x u ∈ prob.sys.domain ∧
        prob.sys.eval x u ∈ prob.dpFeasibleSet k :=
  Iff.rfl

private theorem dpValue_zero_eq (prob : CitocProblem 2 2 2 2) (x : Fin 2 → ℝ) :
    prob.dpValue 0 x = 0 :=
  rfl

private theorem dpValue_succ_eq (prob : CitocProblem 2 2 2 2) (k : ℕ) (x : Fin 2 → ℝ) :
    prob.dpValue (k + 1) x =
      sInf {r : ℝ | ∃ u : Fin 2 → ℝ,
        stackStateInput x u ∈ prob.sys.domain ∧ prob.sys.eval x u ∈ prob.dpFeasibleSet k ∧
        r = stageCost prob.normType prob.Q prob.R x u + prob.dpValue k (prob.sys.eval x u)} :=
  rfl

private theorem isFeasible_iff (prob : CitocProblem 2 2 2 2) (x : Fin 2 → ℝ)
    (uSeq : ℕ → Fin 2 → ℝ) :
    prob.IsFeasible x uSeq ↔
      ∀ t : ℕ, stackStateInput (prob.sys.traj x uSeq t) (uSeq t) ∈ prob.sys.domain :=
  Iff.rfl

private theorem trajCost_eq (prob : CitocProblem 2 2 2 2) (x : Fin 2 → ℝ)
    (uSeq : ℕ → Fin 2 → ℝ) :
    prob.trajCost x uSeq =
      ∑' t : ℕ, stageCost prob.normType prob.Q prob.R (prob.sys.traj x uSeq t) (uSeq t) :=
  rfl

/-! ### Coefficient Recurrences and Limits (`\label{eq:coeff_init}`–`\label{eq:coeff_convergence}`)
-/

/-- Recurrence $c_0 = 1$, $c_{k+1} = a_1 c_k$
(`\label{eq:coeff_init}`, `\label{eq:coeff_updates}`). -/
@[expose] def coeffC (a₁ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => a₁ * coeffC a₁ k

@[simp]
theorem coeffC_zero (a₁ : ℝ) : coeffC a₁ 0 = 1 := rfl

@[simp]
theorem coeffC_succ (a₁ : ℝ) (k : ℕ) : coeffC a₁ (k + 1) = a₁ * coeffC a₁ k := rfl

/-- Closed form $c_k = a_1^k$ (`\label{eq:coeff_convergence}`, line 231). -/
theorem coeffC_eq (a₁ : ℝ) (k : ℕ) : coeffC a₁ k = a₁ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [coeffC_succ, ih, pow_succ']

/-- Recurrence $d_0 = 0$, $d_{k+1} = a_2 c_k + a_1 d_k$
(`\label{eq:coeff_init}`, `\label{eq:coeff_updates}`). -/
@[expose] def coeffD (a₁ a₂ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a₂ * coeffC a₁ k + a₁ * coeffD a₁ a₂ k

@[simp]
theorem coeffD_zero (a₁ a₂ : ℝ) : coeffD a₁ a₂ 0 = 0 := rfl

@[simp]
theorem coeffD_succ (a₁ a₂ : ℝ) (k : ℕ) :
    coeffD a₁ a₂ (k + 1) = a₂ * coeffC a₁ k + a₁ * coeffD a₁ a₂ k := rfl

/-- Closed form $d_k = k a_1^{k-1} a_2$ (`\label{eq:coeff_convergence}`, line 232). -/
theorem coeffD_eq (a₁ a₂ : ℝ) (k : ℕ) : coeffD a₁ a₂ k = (k : ℝ) * a₁ ^ (k - 1) * a₂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [coeffD_succ, coeffC_eq, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hpow : a₁ * a₁ ^ m = a₁ ^ (m + 1) := (pow_succ' a₁ m).symm
      calc
        a₂ * a₁ ^ (m + 1) + a₁ * (((m + 1 : ℕ) : ℝ) * a₁ ^ m * a₂)
            = a₂ * a₁ ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (a₁ * a₁ ^ m) * a₂ := by ring
        _ = ((m + 1 + 1 : ℕ) : ℝ) * a₁ ^ (m + 1) * a₂ := by
          rw [hpow]; push_cast; ring

/-- Penalty bound recurrence $r_{1,0} = 1$, $r_{1,k+1} = r_{1,k} + |c_k|$
(`\label{eq:coeff_init}`, `\label{eq:coeff_updates}`). -/
@[expose] def coeffR1 (a₁ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => coeffR1 a₁ k + |coeffC a₁ k|

@[simp]
theorem coeffR1_zero (a₁ : ℝ) : coeffR1 a₁ 0 = 1 := rfl

@[simp]
theorem coeffR1_succ (a₁ : ℝ) (k : ℕ) : coeffR1 a₁ (k + 1) = coeffR1 a₁ k + |coeffC a₁ k| := rfl

/-- Partial sum form $r_{1,k} = 1 + \sum_{l=0}^{k-1} |c_l|$ (`\label{eq:r_closed_form}`). -/
theorem coeffR1_eq_sum (a₁ : ℝ) (k : ℕ) :
    coeffR1 a₁ k = 1 + ∑ l ∈ Finset.range k, |coeffC a₁ l| := by
  induction k with
  | zero => simp
  | succ k ih => rw [coeffR1_succ, ih, Finset.sum_range_succ]; ring

/-- Penalty bound recurrence $r_{2,0} = 1$, $r_{2,k+1} = r_{2,k} + |d_k| + |c_k|$
(`\label{eq:coeff_init}`, `\label{eq:coeff_updates}`). -/
@[expose] def coeffR2 (a₁ a₂ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => coeffR2 a₁ a₂ k + |coeffD a₁ a₂ k| + |coeffC a₁ k|

@[simp]
theorem coeffR2_zero (a₁ a₂ : ℝ) : coeffR2 a₁ a₂ 0 = 1 := rfl

@[simp]
theorem coeffR2_succ (a₁ a₂ : ℝ) (k : ℕ) :
    coeffR2 a₁ a₂ (k + 1) = coeffR2 a₁ a₂ k + |coeffD a₁ a₂ k| + |coeffC a₁ k| := rfl

/-- Partial sum form $r_{2,k} = 1 + \sum_{l=0}^{k-1} (|d_l| + |c_l|)$
(`\label{eq:r_closed_form}`). -/
theorem coeffR2_eq_sum (a₁ a₂ : ℝ) (k : ℕ) :
    coeffR2 a₁ a₂ k = 1 + ∑ l ∈ Finset.range k, (|coeffD a₁ a₂ l| + |coeffC a₁ l|) := by
  induction k with
  | zero => simp
  | succ k ih => rw [coeffR2_succ, ih, Finset.sum_range_succ]; ring

/-- Limit $r_{1,\infty} = 1 + \frac{1}{1 - |a_1|}$ of `coeffR1 a₁ k` as $k \to \infty$.
Note that `root.tex` line 239 drops the leading $1 +$ from $r_{1,k} = 1 + \sum_{l=0}^{k-1} |a_1^l|$
on line 233 ($r_{1,0} = 1$ on line 202). -/
noncomputable def r1Inf (a₁ : ℝ) : ℝ :=
  1 + 1 / (1 - |a₁|)

/-- Limit $r_{2,\infty} = 1 + \frac{|a_2|}{(1 - |a_1|)^2} + \frac{1}{1 - |a_1|}$
(`\label{eq:coeff_convergence}`, line 240). -/
noncomputable def r2Inf (a₁ a₂ : ℝ) : ℝ :=
  1 + |a₂| / (1 - |a₁|) ^ 2 + 1 / (1 - |a₁|)

/-! ### Proposition 1 (`\label{prop:closed_form}`, Section 3 & Appendix A) -/

private theorem summable_coe_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
  by_cases hrz : r = 0
  · subst hrz
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (le_refl 0) zero_lt_one)
    cases m <;> simp
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    let s : ℝ := (r + 1) / 2
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    let eps : ℝ := (1 - r) / (2 * r)
    have heps : 0 < eps := div_pos (sub_pos.mpr hr1) (by positivity)
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hs0 hs1).mul_left (1 / eps))
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ eps) m
    have h1eps : 1 + eps = s / r := by dsimp [s, eps]; field_simp; ring
    rw [h1eps, div_pow] at hbern
    have hmul := mul_le_mul_of_nonneg_right hbern (pow_nonneg hr0 m)
    rw [div_mul_cancel₀ _ (pow_ne_zero m hrpos.ne')] at hmul
    have hmr : eps * ((m : ℝ) * r ^ m) ≤ s ^ m := by linarith [pow_nonneg hr0 m]
    have hdiv := (le_div_iff₀' heps).mpr hmr
    calc (m : ℝ) * r ^ m ≤ s ^ m / eps := hdiv
      _ = 1 / eps * s ^ m := by ring

private theorem tsum_coe_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, (m : ℝ) * r ^ m = r / (1 - r) ^ 2 := by
  have hsum := summable_coe_mul_geometric hr0 hr1
  have hg := summable_geometric_of_lt_one hr0 hr1
  have heq : ∑' m : ℕ, (m : ℝ) * r ^ m =
      r * (∑' m : ℕ, (m : ℝ) * r ^ m) + r * (∑' m : ℕ, r ^ m) := by
    conv_lhs => rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hshift : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) =
        fun m : ℕ ↦ r * ((m : ℝ) * r ^ m) + r * r ^ m := by
      ext m; rw [pow_succ']; push_cast; ring
    rw [hshift, (hsum.mul_left r).tsum_add (hg.mul_left r), tsum_mul_left, tsum_mul_left]
  rw [tsum_geometric_of_lt_one hr0 hr1] at heq
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hlin : (1 - r) * (∑' m : ℕ, (m : ℝ) * r ^ m) = r * (1 - r)⁻¹ := by linarith
  calc ∑' m : ℕ, (m : ℝ) * r ^ m
      = ((1 - r) * ∑' m : ℕ, (m : ℝ) * r ^ m) / (1 - r) := by field_simp
    _ = (r * (1 - r)⁻¹) / (1 - r) := by rw [hlin]
    _ = r / (1 - r) ^ 2 := by field_simp

private theorem summable_succ_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m) := by
  convert (summable_coe_mul_geometric hr0 hr1).add (summable_geometric_of_lt_one hr0 hr1) using 1
  ext m; ring

private theorem tsum_succ_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m = 1 / (1 - r) ^ 2 := by
  have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m) = fun m : ℕ ↦ (m : ℝ) * r ^ m + r ^ m := by
    ext m; ring
  rw [heq, (summable_coe_mul_geometric hr0 hr1).tsum_add (summable_geometric_of_lt_one hr0 hr1),
    tsum_coe_mul_geometric hr0 hr1, tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp; ring

/-- Proposition 1, Part 1 (`\label{prop:closed_form}`, item 1): for $|a_1| < 1$, the series
$\sum_{k=0}^\infty |c_k|$ and $\sum_{k=0}^\infty (|d_k| + |c_k|)$ converge, with
$r_{1,\infty} = 1 + \frac{1}{1 - |a_1|}$,
$r_{2,\infty} = 1 + \frac{|a_2|}{(1 - |a_1|)^2} + \frac{1}{1 - |a_1|}$, and
$r_{i,k} \le r_{i,\infty}$ for all $k \ge 0$. -/
theorem prop1_part1_summable {a₁ : ℝ} (a₂ : ℝ) (ha₁ : |a₁| < 1) :
    Summable (fun k ↦ |coeffC a₁ k|) ∧
    Summable (fun k ↦ |coeffD a₁ a₂ k| + |coeffC a₁ k|) ∧
    1 + ∑' k, |coeffC a₁ k| = r1Inf a₁ ∧
    1 + ∑' k, (|coeffD a₁ a₂ k| + |coeffC a₁ k|) = r2Inf a₁ a₂ ∧
    (∀ k, coeffR1 a₁ k ≤ r1Inf a₁) ∧
    (∀ k, coeffR2 a₁ a₂ k ≤ r2Inf a₁ a₂) := by
  have hr0 : 0 ≤ |a₁| := abs_nonneg a₁
  have hc_eq : (fun k ↦ |coeffC a₁ k|) = fun k ↦ |a₁| ^ k := by ext k; rw [coeffC_eq, abs_pow]
  have hc_sum : Summable (fun k ↦ |coeffC a₁ k|) := by
    rw [hc_eq]; exact summable_geometric_of_lt_one hr0 ha₁
  have hc_tsum : ∑' k, |coeffC a₁ k| = 1 / (1 - |a₁|) := by
    rw [hc_eq, tsum_geometric_of_lt_one hr0 ha₁, one_div]
  have hd_shift : (fun m : ℕ ↦ |coeffD a₁ a₂ (m + 1)|) =
      fun m : ℕ ↦ |a₂| * (((m : ℝ) + 1) * |a₁| ^ m) := by
    ext m; rw [coeffD_eq]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, abs_mul, abs_pow]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]; ring
  have hd_sum : Summable (fun k ↦ |coeffD a₁ a₂ k|) := by
    rw [← summable_nat_add_iff 1, hd_shift]
    exact (summable_succ_mul_geometric hr0 ha₁).mul_left |a₂|
  have hd_tsum : ∑' k, |coeffD a₁ a₂ k| = |a₂| / (1 - |a₁|) ^ 2 := by
    rw [hd_sum.tsum_eq_zero_add]
    simp only [coeffD_zero, abs_zero, zero_add, hd_shift, tsum_mul_left,
      tsum_succ_mul_geometric hr0 ha₁]; ring
  have hcd_sum : Summable (fun k ↦ |coeffD a₁ a₂ k| + |coeffC a₁ k|) := hd_sum.add hc_sum
  have hr1_eq : 1 + ∑' k, |coeffC a₁ k| = r1Inf a₁ := by rw [hc_tsum, r1Inf]
  have hr2_eq : 1 + ∑' k, (|coeffD a₁ a₂ k| + |coeffC a₁ k|) = r2Inf a₁ a₂ := by
    rw [hd_sum.tsum_add hc_sum, hd_tsum, hc_tsum, r2Inf]; ring
  refine ⟨hc_sum, hcd_sum, hr1_eq, hr2_eq, ?_, ?_⟩
  · intro k; rw [coeffR1_eq_sum, ← hr1_eq]
    linarith [hc_sum.sum_le_tsum (Finset.range k) fun j _ ↦ abs_nonneg _]
  · intro k; rw [coeffR2_eq_sum, ← hr2_eq]
    linarith [hcd_sum.sum_le_tsum (Finset.range k) fun j _ ↦
      add_nonneg (abs_nonneg _) (abs_nonneg _)]

private theorem subset_dpFeasibleSet_of_inv (a₁ a₂ R₁ R₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty)
    (hX_inv : ∀ x ∈ X, counterexampleA a₁ a₂ *ᵥ x ∈ X) :
    ∀ k : ℕ, X ⊆ (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpFeasibleSet k
  | 0 => fun x hx ↦
      (dpFeasibleSet_zero_iff _ x).mpr
        ⟨0, (stackStateInput_mem_domain_iff a₁ a₂ X hX_poly hX_ne x 0).mpr hx⟩
  | k + 1 => fun x hx ↦ by
      rw [dpFeasibleSet_succ_iff]
      refine ⟨0, (stackStateInput_mem_domain_iff a₁ a₂ X hX_poly hX_ne x 0).mpr hx, ?_⟩
      change (counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).eval x 0 ∈ _
      rw [counterexamplePwaSystem_eval_of_mem a₁ a₂ X hX_poly hX_ne hx 0, add_zero]
      exact subset_dpFeasibleSet_of_inv a₁ a₂ R₁ R₂ X hX_poly hX_ne hX_inv k (hX_inv x hx)

private theorem dpFeasibleSet_subset_X (a₁ a₂ R₁ R₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty) :
    ∀ k : ℕ, (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpFeasibleSet k ⊆ X
  | 0 => fun x hx ↦ by
      obtain ⟨u, hu⟩ := (dpFeasibleSet_zero_iff _ x).mp hx
      exact (stackStateInput_mem_domain_iff a₁ a₂ X hX_poly hX_ne x u).mp hu
  | k + 1 => fun x hx ↦ by
      obtain ⟨u, hu, _⟩ := (dpFeasibleSet_succ_iff _ k x).mp hx
      exact (stackStateInput_mem_domain_iff a₁ a₂ X hX_poly hX_ne x u).mp hu

/-- Proposition 1, Part 2 — finite-horizon DP value function and optimal policy
(`\label{prop:closed_form}`, item 2, lines 220 & 536–567): under $|a_1| < 1$, $A\mathcal{X}
\subseteq \mathcal{X}$, $R_1 \ge \frac{1}{1 - |a_1|}$, and $R_2 \ge r_{2,\infty}$, for every
$k \ge 1$ and $x \in \mathcal{X}$,
$J_k(x) = \sum_{j=0}^{k-1} (|c_j x_1 + d_j x_2| + |c_j x_2|)$ and $u = 0$ attains $J_k(x)$. -/
theorem prop1_part2_dpValue {a₁ a₂ R₁ R₂ : ℝ} (ha₁ : |a₁| < 1)
    {X : Set (Fin 2 → ℝ)} (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty)
    (hX_inv : ∀ x ∈ X, counterexampleA a₁ a₂ *ᵥ x ∈ X)
    (hR₁ : 1 / (1 - |a₁|) ≤ R₁) (hR₂ : r2Inf a₁ a₂ ≤ R₂) :
    ∀ k : ℕ, ∀ x ∈ X,
      (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpValue k x =
        ∑ j ∈ Finset.range k,
          (|coeffC a₁ j * x 0 + coeffD a₁ a₂ j * x 1| + |coeffC a₁ j * x 1|) ∧
      (1 ≤ k → ∃ (hk : ∃ m, k = m + 1),
        let m := Classical.choose hk
        stackStateInput x 0 ∈ (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).sys.domain ∧
        (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).sys.eval x 0 ∈
          (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpFeasibleSet m ∧
        stageCost (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).normType
          (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).Q
          (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).R x 0 +
          (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpValue m
            ((counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).sys.eval x 0) =
          (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpValue k x) := by
  let prob := counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne
  obtain ⟨hc_sum, _, hr1_eq, _, _, hr2_le⟩ := prop1_part1_summable a₂ ha₁
  have h1a : 0 < 1 - |a₁| := sub_pos.mpr ha₁
  have hR₁_nonneg : 0 ≤ R₁ := le_trans (by positivity) hR₁
  have hR₂_nonneg : 0 ≤ R₂ := by
    have : 0 ≤ |a₂| / (1 - |a₁|) ^ 2 + 1 / (1 - |a₁|) := by positivity
    linarith [show r2Inf a₁ a₂ = 1 + |a₂| / (1 - |a₁|) ^ 2 + 1 / (1 - |a₁|) from rfl]
  have heval0_eq : ∀ {y : Fin 2 → ℝ}, y ∈ X → prob.sys.eval y 0 = counterexampleA a₁ a₂ *ᵥ y := by
    intro y hy
    change (counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).eval y 0 = _
    rw [counterexamplePwaSystem_eval_of_mem a₁ a₂ X hX_poly hX_ne hy 0, add_zero]
  have hsc0 : ∀ y : Fin 2 → ℝ, stageCost prob.normType prob.Q prob.R y 0 = |y 0| + |y 1| := by
    intro y
    change stageCost .l1 1 (counterexampleR R₁ R₂) y 0 = |y 0| + |y 1|
    rw [counterexample_stageCost hR₁_nonneg hR₂_nonneg]; simp
  have hshift_sum : ∀ (k : ℕ) (y : Fin 2 → ℝ),
      |y 0| + |y 1| + ∑ j ∈ Finset.range k,
        (|coeffC a₁ j * (counterexampleA a₁ a₂ *ᵥ y) 0 +
          coeffD a₁ a₂ j * (counterexampleA a₁ a₂ *ᵥ y) 1| +
         |coeffC a₁ j * (counterexampleA a₁ a₂ *ᵥ y) 1|) =
      ∑ j ∈ Finset.range (k + 1),
        (|coeffC a₁ j * y 0 + coeffD a₁ a₂ j * y 1| + |coeffC a₁ j * y 1|) := by
    intro k y
    have hterm : ∀ j : ℕ,
        |coeffC a₁ j * (counterexampleA a₁ a₂ *ᵥ y) 0 +
          coeffD a₁ a₂ j * (counterexampleA a₁ a₂ *ᵥ y) 1| +
        |coeffC a₁ j * (counterexampleA a₁ a₂ *ᵥ y) 1| =
        |coeffC a₁ (j + 1) * y 0 + coeffD a₁ a₂ (j + 1) * y 1| +
        |coeffC a₁ (j + 1) * y 1| := by
      intro j
      simp only [counterexampleA_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, coeffC_succ, coeffD_succ]
      congr 1 <;> ring_nf
    simp_rw [hterm]
    rw [Finset.sum_range_succ']
    simp only [coeffC_zero, coeffD_zero, one_mul, zero_mul, add_zero]; ring
  have hstep : ∀ k : ℕ, ∀ x ∈ X,
      prob.dpValue k x =
        ∑ j ∈ Finset.range k,
          (|coeffC a₁ j * x 0 + coeffD a₁ a₂ j * x 1| + |coeffC a₁ j * x 1|) := by
    intro k
    induction k with
    | zero => intro x _; rw [dpValue_zero_eq]; simp
    | succ k ih =>
      intro x hx
      let target : ℝ := ∑ j ∈ Finset.range (k + 1),
        (|coeffC a₁ j * x 0 + coeffD a₁ a₂ j * x 1| + |coeffC a₁ j * x 1|)
      let Sx : Set ℝ := {r : ℝ | ∃ u : Fin 2 → ℝ,
        stackStateInput x u ∈ prob.sys.domain ∧
        prob.sys.eval x u ∈ prob.dpFeasibleSet k ∧
        r = stageCost prob.normType prob.Q prob.R x u + prob.dpValue k (prob.sys.eval x u)}
      rw [dpValue_succ_eq]
      change sInf Sx = target
      have hval0 : stageCost prob.normType prob.Q prob.R x 0 +
          prob.dpValue k (prob.sys.eval x 0) = target := by
        rw [hsc0 x, heval0_eq hx, ih _ (hX_inv x hx)]; exact hshift_sum k x
      have htarget_mem : target ∈ Sx :=
        ⟨0, (stackStateInput_mem_domain_iff a₁ a₂ X hX_poly hX_ne x 0).mpr hx,
         by rw [heval0_eq hx]
            exact subset_dpFeasibleSet_of_inv a₁ a₂ R₁ R₂ X hX_poly hX_ne hX_inv k (hX_inv x hx),
         hval0.symm⟩
      have hlower : ∀ r ∈ Sx, target ≤ r := by
        rintro _ ⟨u, _, hu_feas, rfl⟩
        have hyX := dpFeasibleSet_subset_X a₁ a₂ R₁ R₂ X hX_poly hX_ne k hu_feas
        have hevalu : prob.sys.eval x u = counterexampleA a₁ a₂ *ᵥ x + u :=
          counterexamplePwaSystem_eval_of_mem a₁ a₂ X hX_poly hX_ne hx u
        have hscu : stageCost prob.normType prob.Q prob.R x u =
            |x 0| + |x 1| + R₁ * |u 0| + R₂ * |u 1| := by
          change stageCost .l1 1 (counterexampleR R₁ R₂) x u = _
          exact counterexample_stageCost hR₁_nonneg hR₂_nonneg x u
        rw [hscu, ih _ hyX, hevalu]
        let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
        let F : Fin (k + k) → ℝ → ℝ → ℝ := fun idx z₀ z₁ ↦
          match e.symm idx with
          | Sum.inl j => coeffC a₁ (j + 1) * z₀ + coeffD a₁ a₂ (j + 1) * z₁
          | Sum.inr j => coeffC a₁ (j + 1) * z₁
        let α₁ : Fin (k + k) → ℝ := fun idx ↦
          match e.symm idx with | Sum.inl j => coeffC a₁ j | Sum.inr _ => 0
        let α₂ : Fin (k + k) → ℝ := fun idx ↦
          match e.symm idx with | Sum.inl j => coeffD a₁ a₂ j | Sum.inr j => coeffC a₁ j
        have hsumα₁ : ∑ idx : Fin (k + k), |α₁ idx| ≤ R₁ := by
          rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
          simp only [α₁, Equiv.symm_apply_apply, abs_zero, Finset.sum_const_zero, add_zero]
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ |coeffC a₁ j|)]
          have hle := hc_sum.sum_le_tsum (Finset.range k) fun j _ ↦ abs_nonneg _
          have hts : ∑' j, |coeffC a₁ j| = 1 / (1 - |a₁|) := by
            linarith [hr1_eq, show r1Inf a₁ = 1 + 1 / (1 - |a₁|) from rfl]
          linarith
        have hsumα₂ : ∑ idx : Fin (k + k), |α₂ idx| ≤ R₂ := by
          rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
          simp only [α₂, Equiv.symm_apply_apply]
          rw [← Finset.sum_add_distrib,
            Fin.sum_univ_eq_sum_range (fun j ↦ |coeffD a₁ a₂ j| + |coeffC a₁ j|)]
          have hle := hr2_le k
          rw [coeffR2_eq_sum] at hle
          linarith
        have htri := lemma3_triangle_lower_bound F α₁ α₂ hsumα₁ hsumα₂ (x 0) (x 1) (u 0) (u 1)
        rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_sum_type,
          Fintype.sum_sum_type] at htri
        simp only [F, α₁, α₂, Equiv.symm_apply_apply] at htri
        rw [Fin.sum_univ_eq_sum_range (fun j ↦
              |coeffC a₁ (j + 1) * x 0 + coeffD a₁ a₂ (j + 1) * x 1|),
            Fin.sum_univ_eq_sum_range (fun j ↦ |coeffC a₁ (j + 1) * x 1|),
            Fin.sum_univ_eq_sum_range (fun j ↦
              |coeffC a₁ (j + 1) * x 0 + coeffD a₁ a₂ (j + 1) * x 1 +
                coeffC a₁ j * u 0 + coeffD a₁ a₂ j * u 1|),
            Fin.sum_univ_eq_sum_range (fun j ↦
              |coeffC a₁ (j + 1) * x 1 + 0 * u 0 + coeffC a₁ j * u 1|)] at htri
        simp only [counterexampleA_mulVec, Pi.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hrew1 : ∀ j : ℕ,
            |coeffC a₁ (j + 1) * x 0 + coeffD a₁ a₂ (j + 1) * x 1 +
              coeffC a₁ j * u 0 + coeffD a₁ a₂ j * u 1| =
            |coeffC a₁ j * (a₁ * x 0 + a₂ * x 1 + u 0) +
              coeffD a₁ a₂ j * (a₁ * x 1 + u 1)| := by
          intro j; simp only [coeffC_succ, coeffD_succ]; congr 1; ring
        have hrew2 : ∀ j : ℕ,
            |coeffC a₁ (j + 1) * x 1 + 0 * u 0 + coeffC a₁ j * u 1| =
            |coeffC a₁ j * (a₁ * x 1 + u 1)| := by
          intro j; simp only [coeffC_succ]; congr 1; ring
        simp_rw [hrew1, hrew2] at htri
        dsimp [target]
        rw [Finset.sum_range_succ', Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [coeffC_zero, coeffD_zero, one_mul, zero_mul, add_zero]
        linarith
      exact le_antisymm (csInf_le ⟨target, hlower⟩ htarget_mem)
        (le_csInf ⟨target, htarget_mem⟩ hlower)
  refine fun k x hx ↦ ⟨hstep k x hx, fun hk1 ↦ ?_⟩
  have hex : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  refine ⟨hex, ?_⟩
  set m := Classical.choose hex
  have hkm : k = m + 1 := Classical.choose_spec hex
  refine ⟨(stackStateInput_mem_domain_iff a₁ a₂ X hX_poly hX_ne x 0).mpr hx,
    by rw [heval0_eq hx]
       exact subset_dpFeasibleSet_of_inv a₁ a₂ R₁ R₂ X hX_poly hX_ne hX_inv m (hX_inv x hx), ?_⟩
  change stageCost prob.normType prob.Q prob.R x 0 + prob.dpValue m (prob.sys.eval x 0) =
    prob.dpValue k x
  rw [hkm, heval0_eq hx, hstep m _ (hX_inv x hx), hstep (m + 1) x hx, hsc0 x]
  exact hshift_sum m x

/-- Closed-form infinite-horizon optimal value function
$J^\star_\infty(x) = \sum_{j=0}^\infty (|c_j x_1 + d_j x_2| + |c_j x_2|)$
(`\label{prop:closed_form}`, item 2). -/
noncomputable def counterexampleJInf (a₁ a₂ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑' j : ℕ, (|coeffC a₁ j * x 0 + coeffD a₁ a₂ j * x 1| + |coeffC a₁ j * x 1|)

theorem summable_counterexampleJInf {a₁ : ℝ} (a₂ : ℝ) (ha₁ : |a₁| < 1) (x : Fin 2 → ℝ) :
    Summable fun j : ℕ ↦ |coeffC a₁ j * x 0 + coeffD a₁ a₂ j * x 1| + |coeffC a₁ j * x 1| := by
  obtain ⟨_, hcd_sum, _, _, _, _⟩ := prop1_part1_summable a₂ ha₁
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) ?_
    (hcd_sum.mul_left (|x 0| + |x 1|))
  intro j
  have h1 : |coeffC a₁ j * x 0 + coeffD a₁ a₂ j * x 1| ≤
      |coeffC a₁ j| * |x 0| + |coeffD a₁ a₂ j| * |x 1| := by
    calc |coeffC a₁ j * x 0 + coeffD a₁ a₂ j * x 1|
        ≤ |coeffC a₁ j * x 0| + |coeffD a₁ a₂ j * x 1| := abs_add_le _ _
      _ = |coeffC a₁ j| * |x 0| + |coeffD a₁ a₂ j| * |x 1| := by rw [abs_mul, abs_mul]
  have h2 : |coeffC a₁ j * x 1| = |coeffC a₁ j| * |x 1| := abs_mul _ _
  have hc0 := abs_nonneg (coeffC a₁ j)
  have hd0 := abs_nonneg (coeffD a₁ a₂ j)
  have hx0 := abs_nonneg (x 0)
  have hx1 := abs_nonneg (x 1)
  nlinarith

private theorem traj_zero_eq (a₁ a₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty)
    (hX_inv : ∀ x ∈ X, counterexampleA a₁ a₂ *ᵥ x ∈ X)
    {x : Fin 2 → ℝ} (hx : x ∈ X) (t : ℕ) :
    (counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).traj x (fun _ ↦ 0) t ∈ X ∧
    (counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).traj x (fun _ ↦ 0) t =
      ![coeffC a₁ t * x 0 + coeffD a₁ a₂ t * x 1, coeffC a₁ t * x 1] := by
  induction t with
  | zero =>
    rw [PwaSystem.traj_zero]
    refine ⟨hx, ?_⟩
    ext i; fin_cases i <;> simp
  | succ t ih =>
    obtain ⟨htX, hteq⟩ := ih
    rw [PwaSystem.traj_succ,
      counterexamplePwaSystem_eval_of_mem a₁ a₂ X hX_poly hX_ne htX 0, add_zero]
    refine ⟨hX_inv _ htX, ?_⟩
    rw [hteq]
    ext i; fin_cases i
    · simp [counterexampleA_mulVec, coeffC_succ, coeffD_succ]; ring
    · simp [counterexampleA_mulVec, coeffC_succ]; ring

private theorem traj_shift (sys : PwaSystem 2 2) (x : Fin 2 → ℝ) (uSeq : ℕ → Fin 2 → ℝ) (t : ℕ) :
    sys.traj (sys.eval x (uSeq 0)) (fun s ↦ uSeq (s + 1)) t = sys.traj x uSeq (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

private theorem dpFeasibleSet_of_traj_tail (a₁ a₂ R₁ R₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty) :
    ∀ (k : ℕ) (y : Fin 2 → ℝ) (vSeq : ℕ → Fin 2 → ℝ),
      (∀ t : ℕ, stackStateInput
        ((counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).traj y vSeq t) (vSeq t) ∈
        (counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).domain) →
      y ∈ (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpFeasibleSet k
  | 0, y, vSeq, hv =>
      (dpFeasibleSet_zero_iff _ y).mpr ⟨vSeq 0, by
        have h0 := hv 0
        rw [PwaSystem.traj_zero] at h0
        exact h0⟩
  | k + 1, y, vSeq, hv => by
      rw [dpFeasibleSet_succ_iff]
      refine ⟨vSeq 0, ?_, ?_⟩
      · have h0 := hv 0
        rw [PwaSystem.traj_zero] at h0
        exact h0
      · refine dpFeasibleSet_of_traj_tail a₁ a₂ R₁ R₂ X hX_poly hX_ne k _
          (fun t ↦ vSeq (t + 1)) fun t ↦ ?_
        change stackStateInput ((counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).traj
          ((counterexamplePwaSystem a₁ a₂ X hX_poly hX_ne).eval y (vSeq 0))
          (fun s ↦ vSeq (s + 1)) t) (vSeq (t + 1)) ∈ _
        rw [traj_shift]
        exact hv (t + 1)

private theorem dpValue_nonneg (a₁ a₂ R₁ R₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty) :
    ∀ (k : ℕ) (y : Fin 2 → ℝ),
      0 ≤ (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpValue k y
  | 0, y => le_of_eq (dpValue_zero_eq _ y).symm
  | k + 1, y => by
      rw [dpValue_succ_eq]
      apply Real.sInf_nonneg
      rintro _ ⟨u, _, _, rfl⟩
      exact add_nonneg (stageCost_nonneg _ _ _ _ _)
        (dpValue_nonneg a₁ a₂ R₁ R₂ X hX_poly hX_ne k _)

private theorem dpValue_le_partial_trajCost (a₁ a₂ R₁ R₂ : ℝ) (X : Set (Fin 2 → ℝ))
    (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty) :
    ∀ k : ℕ, ∀ x ∈ X, ∀ uSeq : ℕ → Fin 2 → ℝ,
      (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).IsFeasible x uSeq →
      (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).dpValue k x ≤
        ∑ t ∈ Finset.range k,
          stageCost (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).normType
            (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).Q
            (counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).R
            ((counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne).sys.traj x uSeq t) (uSeq t)
  | 0 => fun x _ _ _ ↦ by rw [dpValue_zero_eq]; simp
  | k + 1 => fun x hx uSeq hfeas ↦ by
      let prob := counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne
      have hfeas' := (isFeasible_iff prob x uSeq).mp hfeas
      have h0 : stackStateInput x (uSeq 0) ∈ prob.sys.domain := by simpa using hfeas' 0
      have h1 : stackStateInput (prob.sys.eval x (uSeq 0)) (uSeq 1) ∈ prob.sys.domain := by
        simpa using hfeas' 1
      have hyX : prob.sys.eval x (uSeq 0) ∈ X :=
        (stackStateInput_mem_domain_iff a₁ a₂ X hX_poly hX_ne _ _).mp h1
      have htail_feas : prob.IsFeasible (prob.sys.eval x (uSeq 0)) (fun t ↦ uSeq (t + 1)) := by
        rw [isFeasible_iff]; intro t; rw [traj_shift]; exact hfeas' (t + 1)
      have hy_feas : prob.sys.eval x (uSeq 0) ∈ prob.dpFeasibleSet k :=
        dpFeasibleSet_of_traj_tail a₁ a₂ R₁ R₂ X hX_poly hX_ne k _ _
          ((isFeasible_iff prob _ _).mp htail_feas)
      have hih : prob.dpValue k (prob.sys.eval x (uSeq 0)) ≤
          ∑ t ∈ Finset.range k,
            stageCost prob.normType prob.Q prob.R
              (prob.sys.traj (prob.sys.eval x (uSeq 0)) (fun s ↦ uSeq (s + 1)) t)
              (uSeq (t + 1)) :=
        dpValue_le_partial_trajCost a₁ a₂ R₁ R₂ X hX_poly hX_ne k
          (prob.sys.eval x (uSeq 0)) hyX (fun t ↦ uSeq (t + 1)) htail_feas
      have htr_eq : ∀ t : ℕ,
          prob.sys.traj (prob.sys.eval x (uSeq 0)) (fun s ↦ uSeq (s + 1)) t =
            prob.sys.traj x uSeq (t + 1) :=
        fun t ↦ traj_shift _ x uSeq t
      simp only [htr_eq] at hih
      have hmem : stageCost prob.normType prob.Q prob.R x (uSeq 0) +
          prob.dpValue k (prob.sys.eval x (uSeq 0)) ∈
          {r : ℝ | ∃ u : Fin 2 → ℝ, stackStateInput x u ∈ prob.sys.domain ∧
            prob.sys.eval x u ∈ prob.dpFeasibleSet k ∧
            r = stageCost prob.normType prob.Q prob.R x u + prob.dpValue k (prob.sys.eval x u)} :=
        ⟨uSeq 0, h0, hy_feas, rfl⟩
      have hbdd : BddBelow {r : ℝ | ∃ u : Fin 2 → ℝ, stackStateInput x u ∈ prob.sys.domain ∧
          prob.sys.eval x u ∈ prob.dpFeasibleSet k ∧
          r = stageCost prob.normType prob.Q prob.R x u + prob.dpValue k (prob.sys.eval x u)} := by
        refine ⟨0, ?_⟩
        rintro _ ⟨u, _, _, rfl⟩
        exact add_nonneg (stageCost_nonneg _ _ _ _ _)
          (dpValue_nonneg a₁ a₂ R₁ R₂ X hX_poly hX_ne k _)
      have hcs : prob.dpValue (k + 1) x ≤
          stageCost prob.normType prob.Q prob.R x (uSeq 0) +
          prob.dpValue k (prob.sys.eval x (uSeq 0)) := by
        rw [dpValue_succ_eq]; exact csInf_le hbdd hmem
      change prob.dpValue (k + 1) x ≤
        ∑ t ∈ Finset.range (k + 1),
          stageCost prob.normType prob.Q prob.R (prob.sys.traj x uSeq t) (uSeq t)
      rw [Finset.sum_range_succ', PwaSystem.traj_zero]; linarith

/-- Proposition 1, Part 2 — infinite-horizon optimality of $U_\infty \equiv 0$ and limit
$J^\star_\infty(x) = \lim_{k \to \infty} J_k(x)$ (`\label{prop:closed_form}`, item 2). -/
theorem prop1_part2_infinite_horizon {a₁ a₂ R₁ R₂ : ℝ} (ha₁ : |a₁| < 1)
    {X : Set (Fin 2 → ℝ)} (hX_poly : IsMixedPolyhedron X) (hX_ne : X.Nonempty)
    (hX_inv : ∀ x ∈ X, counterexampleA a₁ a₂ *ᵥ x ∈ X)
    (hR₁ : 1 / (1 - |a₁|) ≤ R₁) (hR₂ : r2Inf a₁ a₂ ≤ R₂)
    {x : Fin 2 → ℝ} (hx : x ∈ X) :
    let prob := counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne
    prob.IsFeasible x (fun _ ↦ 0) ∧
    Summable (fun t ↦ stageCost prob.normType prob.Q prob.R
      (prob.sys.traj x (fun _ ↦ 0) t) 0) ∧
    prob.trajCost x (fun _ ↦ 0) = counterexampleJInf a₁ a₂ x ∧
    Tendsto (fun k ↦ prob.dpValue k x) atTop (nhds (counterexampleJInf a₁ a₂ x)) ∧
    ∀ uSeq : ℕ → Fin 2 → ℝ, prob.IsFeasible x uSeq →
      Summable (fun t ↦ stageCost prob.normType prob.Q prob.R
        (prob.sys.traj x uSeq t) (uSeq t)) →
      counterexampleJInf a₁ a₂ x ≤ prob.trajCost x uSeq := by
  dsimp only
  let prob := counterexampleCitoc a₁ a₂ R₁ R₂ X hX_poly hX_ne
  have h1a : 0 < 1 - |a₁| := sub_pos.mpr ha₁
  have hR₁_nonneg : 0 ≤ R₁ := le_trans (by positivity) hR₁
  have hR₂_nonneg : 0 ≤ R₂ := by
    have : 0 ≤ |a₂| / (1 - |a₁|) ^ 2 + 1 / (1 - |a₁|) := by positivity
    linarith [show r2Inf a₁ a₂ = 1 + |a₂| / (1 - |a₁|) ^ 2 + 1 / (1 - |a₁|) from rfl]
  have hfeas0 : prob.IsFeasible x (fun _ ↦ 0) := by
    rw [isFeasible_iff]
    intro t
    exact (stackStateInput_mem_domain_iff a₁ a₂ X hX_poly hX_ne _ _).mpr
      (traj_zero_eq a₁ a₂ X hX_poly hX_ne hX_inv hx t).1
  have hterm0 : ∀ t : ℕ,
      stageCost prob.normType prob.Q prob.R (prob.sys.traj x (fun _ ↦ 0) t) 0 =
        |coeffC a₁ t * x 0 + coeffD a₁ a₂ t * x 1| + |coeffC a₁ t * x 1| := by
    intro t
    have htr : prob.sys.traj x (fun _ ↦ 0) t =
        ![coeffC a₁ t * x 0 + coeffD a₁ a₂ t * x 1, coeffC a₁ t * x 1] :=
      (traj_zero_eq a₁ a₂ X hX_poly hX_ne hX_inv hx t).2
    change stageCost .l1 1 (counterexampleR R₁ R₂) (prob.sys.traj x (fun _ ↦ 0) t) 0 = _
    rw [counterexample_stageCost hR₁_nonneg hR₂_nonneg, htr]; simp
  have hsum0 : Summable (fun t ↦ stageCost prob.normType prob.Q prob.R
      (prob.sys.traj x (fun _ ↦ 0) t) 0) := by
    simp_rw [hterm0]; exact summable_counterexampleJInf a₂ ha₁ x
  have hcost0 : prob.trajCost x (fun _ ↦ 0) = counterexampleJInf a₁ a₂ x := by
    rw [trajCost_eq]; simp_rw [hterm0]; rfl
  have htend_dp : Tendsto (fun k ↦ prob.dpValue k x) atTop (nhds (counterexampleJInf a₁ a₂ x)) := by
    have hdp : ∀ k : ℕ, prob.dpValue k x =
        ∑ j ∈ Finset.range k, (|coeffC a₁ j * x 0 + coeffD a₁ a₂ j * x 1| + |coeffC a₁ j * x 1|) :=
      fun k ↦ (prop1_part2_dpValue ha₁ hX_poly hX_ne hX_inv hR₁ hR₂ k x hx).1
    simp_rw [hdp]; exact (summable_counterexampleJInf a₂ ha₁ x).tendsto_sum_tsum_nat
  refine ⟨hfeas0, hsum0, hcost0, htend_dp, ?_⟩
  intro uSeq hfeas hsum
  rw [trajCost_eq]
  exact le_of_tendsto_of_tendsto htend_dp hsum.tendsto_sum_tsum_nat
    (Eventually.of_forall fun k ↦
      dpValue_le_partial_trajCost a₁ a₂ R₁ R₂ X hX_poly hX_ne k x hx uSeq hfeas)

/-! ### Appendix B (`\label{app:explicit}`) and Non-PWA Theorem on $[-10, 10] \times [-2, 2]$ -/

/-- The compact invariant box $\mathcal{X} = [-10, 10] \times [-2, 2]$ (`root.tex`, line 242). -/
def counterexampleBox : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 0 ∈ Icc (-10 : ℝ) 10 ∧ x 1 ∈ Icc (-2 : ℝ) 2}

theorem zero_mem_counterexampleBox : (0 : Fin 2 → ℝ) ∈ counterexampleBox := by
  simp [counterexampleBox]

theorem counterexampleBox_nonempty : counterexampleBox.Nonempty :=
  ⟨0, zero_mem_counterexampleBox⟩

theorem isMixedPolyhedron_counterexampleBox : IsMixedPolyhedron counterexampleBox := by
  have heq : counterexampleBox =
      {x : Fin 2 → ℝ | ∀ i : Fin 2, (![-10, -2] : Fin 2 → ℝ) i ≤ x i ∧
        x i ≤ (![10, 2] : Fin 2 → ℝ) i} := by
    ext x
    simp only [counterexampleBox, mem_ofPred_eq, mem_Icc, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  exact isMixedPolyhedron_box ![-10, -2] ![10, 2]

theorem isPolyhedralSet_counterexampleBox : IsPolyhedralSet counterexampleBox :=
  isPolyhedralSet_of_isMixedPolyhedron isMixedPolyhedron_counterexampleBox
    counterexampleBox_nonempty

/-- Invariance of $\mathcal{X} = [-10, 10] \times [-2, 2]$ under $A = \begin{bmatrix} 0.8 & 1 \\
0 & 0.8 \end{bmatrix}$ (`root.tex`, line 242). -/
theorem counterexampleBox_invariant {x : Fin 2 → ℝ} (hx : x ∈ counterexampleBox) :
    counterexampleA 0.8 1 *ᵥ x ∈ counterexampleBox := by
  rcases hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
  simp only [counterexampleBox, mem_ofPred_eq, mem_Icc, counterexampleA_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private theorem geom_sum_range (a : ℝ) (m : ℕ) :
    (1 - a) * ∑ j ∈ Finset.range m, a ^ j = 1 - a ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

private theorem arith_geom_sum_range (a : ℝ) (m : ℕ) :
    (1 - a) ^ 2 * ∑ j ∈ Finset.range m, (j : ℝ) * a ^ j =
      a - a ^ (m + 1) + (m : ℝ) * a ^ m * (a - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ' a (m + 1), pow_succ' a m]
    push_cast; ring

/-- Appendix B (`\label{app:explicit}`, lines 577–599): explicit affine expression for
$P_\infty(x) = \sum_{j=0}^\infty a^j |x_1 + j x_2|$ on the cone $x_1 \ge 0$, $x_2 < 0$,
$-h x_2 \le x_1 < -(h + 1) x_2$ ($h \in \mathbb{N}$).
Note that `root.tex` line 597 contains a typographical error $1 - a^2$ in the denominator of the
second display (whereas line 596 has $(1 - a)^2$), and line 598 writes $(-h + 1) x_2$ instead of
$-(h + 1) x_2$. -/
theorem appB_explicit_Pinf {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {x : Fin 2 → ℝ} (hx₁ : x 1 < 0) (h : ℕ)
    (hlow : -(h : ℝ) * x 1 ≤ x 0) (hhigh : x 0 < -((h : ℝ) + 1) * x 1) :
    (∑' j : ℕ, a ^ j * |x 0 + (j : ℝ) * x 1|) =
      ((1 - 2 * a ^ (h + 1)) / (1 - a)) * x 0 +
        ((a - 2 * a ^ (h + 2) + 2 * ((h : ℝ) + 1) * a ^ (h + 1) * (a - 1)) /
          (1 - a) ^ 2) * x 1 := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hsum_g := summable_geometric_of_lt_one ha0.le ha1
  have hsum_ag := summable_coe_mul_geometric ha0.le ha1
  have hsum_lin : Summable (fun j : ℕ ↦ a ^ j * (x 0 + (j : ℝ) * x 1)) := by
    have heq : (fun j : ℕ ↦ a ^ j * (x 0 + (j : ℝ) * x 1)) =
        fun j : ℕ ↦ x 0 * a ^ j + x 1 * ((j : ℝ) * a ^ j) := by ext j; ring
    rw [heq]; exact (hsum_g.mul_left (x 0)).add (hsum_ag.mul_left (x 1))
  have hsplit : (fun j : ℕ ↦ a ^ j * |x 0 + (j : ℝ) * x 1|) =
      fun j : ℕ ↦ (if j < h + 1 then 2 * (a ^ j * (x 0 + (j : ℝ) * x 1)) else 0) -
        a ^ j * (x 0 + (j : ℝ) * x 1) := by
    ext j
    by_cases hj : j < h + 1
    · have hjle : (j : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hj
      have hnonneg : 0 ≤ x 0 + (j : ℝ) * x 1 := by nlinarith
      simp only [hj, ↓reduceIte, abs_of_nonneg hnonneg]; ring
    · have hjge : (h : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast not_lt.mp hj
      have hneg : x 0 + (j : ℝ) * x 1 < 0 := by nlinarith
      simp only [hj, ↓reduceIte, abs_of_neg hneg]; ring
  have hsum_ite : Summable (fun j : ℕ ↦
      if j < h + 1 then 2 * (a ^ j * (x 0 + (j : ℝ) * x 1)) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (h + 1)) fun j hj ↦ by
      simp only [Finset.mem_range, not_lt] at hj; simp [not_lt.mpr hj]
  rw [hsplit, hsum_ite.tsum_sub hsum_lin, tsum_eq_sum (s := Finset.range (h + 1)) fun j hj ↦ by
    simp only [Finset.mem_range, not_lt] at hj; simp [not_lt.mpr hj]]
  have hfin_ite : ∑ j ∈ Finset.range (h + 1),
      (if j < h + 1 then 2 * (a ^ j * (x 0 + (j : ℝ) * x 1)) else 0) =
      2 * ((∑ j ∈ Finset.range (h + 1), a ^ j) * x 0 +
        (∑ j ∈ Finset.range (h + 1), (j : ℝ) * a ^ j) * x 1) := by
    have hcongr : ∑ j ∈ Finset.range (h + 1),
        (if j < h + 1 then 2 * (a ^ j * (x 0 + (j : ℝ) * x 1)) else 0) =
        ∑ j ∈ Finset.range (h + 1), (2 * a ^ j * x 0 + 2 * ((j : ℝ) * a ^ j) * x 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_range.mp hj, ↓reduceIte]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hinf_lin : ∑' j : ℕ, a ^ j * (x 0 + (j : ℝ) * x 1) =
      (∑' j : ℕ, a ^ j) * x 0 + (∑' j : ℕ, (j : ℝ) * a ^ j) * x 1 := by
    have heq : (fun j : ℕ ↦ a ^ j * (x 0 + (j : ℝ) * x 1)) =
        fun j : ℕ ↦ a ^ j * x 0 + ((j : ℝ) * a ^ j) * x 1 := by ext j; ring
    rw [heq, (hsum_g.mul_right (x 0)).tsum_add (hsum_ag.mul_right (x 1)),
      tsum_mul_right, tsum_mul_right]
  rw [hfin_ite, hinf_lin]
  have hg_fin : ∑ j ∈ Finset.range (h + 1), a ^ j = (1 - a ^ (h + 1)) / (1 - a) := by
    rw [eq_div_iff h1a, mul_comm]; exact geom_sum_range a (h + 1)
  have hag_fin : ∑ j ∈ Finset.range (h + 1), (j : ℝ) * a ^ j =
      (a - a ^ (h + 2) + ((h : ℝ) + 1) * a ^ (h + 1) * (a - 1)) / (1 - a) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1a), mul_comm]
    simpa [Nat.cast_add, Nat.cast_one] using arith_geom_sum_range a (h + 1)
  have hinv : (1 - a)⁻¹ = 1 / (1 - a) := (one_div (1 - a)).symm
  rw [hg_fin, hag_fin, tsum_geometric_of_lt_one ha0.le ha1, hinv,
    tsum_coe_mul_geometric ha0.le ha1]
  field_simp; ring

private theorem counterexampleJInf_eq_on_cone {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {x : Fin 2 → ℝ} (hx₁ : x 1 < 0) (h : ℕ)
    (hlow : -(h : ℝ) * x 1 ≤ x 0) (hhigh : x 0 < -((h : ℝ) + 1) * x 1) :
    counterexampleJInf a a x =
      ((1 - 2 * a ^ (h + 1)) / (1 - a)) * x 0 +
        (((a - 2 * a ^ (h + 2) + 2 * ((h : ℝ) + 1) * a ^ (h + 1) * (a - 1)) /
          (1 - a) ^ 2) - 1 / (1 - a)) * x 1 := by
  have hterm_eq : ∀ j : ℕ,
      |coeffC a j * x 0 + coeffD a a j * x 1| + |coeffC a j * x 1| =
        a ^ j * |x 0 + (j : ℝ) * x 1| + a ^ j * |x 1| := by
    intro j
    rw [coeffC_eq, coeffD_eq]
    congr 1
    · cases j with
      | zero => simp
      | succ m =>
        calc
          |a ^ (m + 1) * x 0 + ((m + 1 : ℕ) : ℝ) * a ^ (m + 1 - 1) * a * x 1|
              = |a ^ (m + 1) * (x 0 + ((m + 1 : ℕ) : ℝ) * x 1)| := by
                congr 1; simp only [Nat.add_sub_cancel]; rw [pow_succ' a m]; ring
          _ = |a ^ (m + 1)| * |x 0 + ((m + 1 : ℕ) : ℝ) * x 1| := abs_mul _ _
          _ = a ^ (m + 1) * |x 0 + ((m + 1 : ℕ) : ℝ) * x 1| := by
                rw [abs_of_pos (pow_pos ha0 (m + 1))]
    · rw [abs_mul, abs_pow, abs_of_pos ha0]
  have hsum_p : Summable (fun j : ℕ ↦ a ^ j * |x 0 + (j : ℝ) * x 1|) := by
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
      (summable_counterexampleJInf a (by rwa [abs_of_pos ha0]) x)
    rw [hterm_eq j]; linarith [mul_nonneg (pow_nonneg ha0.le j) (abs_nonneg (x 1))]
  have hsum_q : Summable (fun j : ℕ ↦ a ^ j * |x 1|) :=
    (summable_geometric_of_lt_one ha0.le ha1).mul_right |x 1|
  dsimp [counterexampleJInf]
  simp_rw [hterm_eq]
  rw [hsum_p.tsum_add hsum_q, appB_explicit_Pinf ha0 ha1 hx₁ h hlow hhigh,
    tsum_mul_right, tsum_geometric_of_lt_one ha0.le ha1, abs_of_neg hx₁]
  ring

private theorem mixedPolyhedron_convex {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsMixedPolyhedron S) :
    Convex ℝ S := by
  obtain ⟨m₁, m₂, D, b, D', b', hEq⟩ := isMixedPolyhedron_iff.mp hS
  rw [hEq]
  intro x hx y hy a c ha hc hac
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · have hlin : (D *ᵥ (a • x + c • y)) r = a * (D *ᵥ x) r + c * (D *ᵥ y) r := by
      simp [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    calc a * (D *ᵥ x) r + c * (D *ᵥ y) r ≤ a * b r + c * b r :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 r) ha) (mul_le_mul_of_nonneg_left (hy.1 r) hc)
      _ = b r := by linear_combination (b r) * hac
  · have hlin : (D' *ᵥ (a • x + c • y)) r = a * (D' *ᵥ x) r + c * (D' *ᵥ y) r := by
      simp [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hac; subst hac; simpa using hy.2 r
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc a * (D' *ᵥ x) r + c * (D' *ᵥ y) r < a * b' r + c * b' r :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx.2 r) hapos)
              (mul_le_mul_of_nonneg_left (hy.2 r).le hc)
        _ = b' r := by linear_combination (b' r) * hac

/-- Main non-PWA theorem (Section 3 & Appendix B, lines 242–255 & 573–604): for
$a_1 = 0.8, a_2 = 1, R_1 = 5, R_2 = 31$, the infinite-horizon optimal value function
$J^\star_\infty$ of the 2D Jordan system is **not** piecewise affine on
$\mathcal{X} = [-10, 10] \times [-2, 2]$. -/
theorem counterexample_not_isPiecewiseAffineOn :
    ¬ IsPiecewiseAffineOn (fun x : Fin 2 → ℝ ↦ ![counterexampleJInf 0.8 1 x])
      counterexampleBox := by
  rintro ⟨N, P, E, d, hpart, heq⟩
  obtain ⟨_, hP_poly, _, _, hP_cover⟩ := isPolyhedralPartition_iff.mp hpart
  let a : ℝ := 0.8
  have ha0 : 0 < a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have h1a : 1 - a ≠ 0 := by norm_num [a]
  let slopeY : ℕ → ℝ := fun h ↦
    ((a - 2 * a ^ (h + 2) + 2 * ((h : ℝ) + 1) * a ^ (h + 1) * (a - 1)) /
      (1 - a) ^ 2) / a - 1 / (1 - a)
  have hslopey_step : ∀ h : ℕ,
      slopeY (h + 1) - slopeY h = (2 * ((h : ℝ) + 1) * a ^ (h + 1)) / a := by
    intro h; dsimp [slopeY]; rw [Nat.cast_add, Nat.cast_one]
    have hp2 : a ^ (h + 1 + 1) = a * a ^ (h + 1) := pow_succ' a (h + 1)
    have hp3 : a ^ (h + 1 + 2) = a * a * a ^ (h + 1) := by
      rw [show h + 1 + 2 = (h + 1 + 1) + 1 by ring, pow_succ', hp2]; ring
    rw [hp3, hp2]; field_simp; ring
  have hslopey_strictMono : StrictMono slopeY :=
    strictMono_nat_of_lt_succ fun h ↦ by
      have hpos : 0 < (2 * ((h : ℝ) + 1) * a ^ (h + 1)) / a := by positivity
      linarith [hslopey_step h]
  let inCone : ℕ → (Fin 2 → ℝ) → Prop := fun h x ↦
    -10 < x 0 ∧ x 0 < 10 ∧ -2 < x 1 ∧ x 1 < 0 ∧
      -(h : ℝ) * (x 1 / a) < x 0 ∧ x 0 < -((h : ℝ) + 1) * (x 1 / a)
  have hcone_box : ∀ h x, inCone h x → x ∈ counterexampleBox := by
    rintro h x ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi, _, _⟩
    exact ⟨⟨hx0_lo.le, hx0_hi.le⟩, ⟨hx1_lo.le, by linarith⟩⟩
  have hcone_val : ∀ h x, inCone h x →
      counterexampleJInf 0.8 1 x = ((1 - 2 * a ^ (h + 1)) / (1 - a)) * x 0 + slopeY h * x 1 := by
    rintro h x ⟨_, _, _, hx1_neg, hlow, hhigh⟩
    have ha_eq : (0.8 : ℝ) = a := rfl
    have hterm_eq : ∀ j : ℕ,
        |coeffC 0.8 j * x 0 + coeffD 0.8 1 j * x 1| + |coeffC 0.8 j * x 1| =
          a ^ j * |x 0 + (j : ℝ) * (x 1 / a)| + a ^ j * |x 1| := by
      intro j; simp only [coeffC_eq, coeffD_eq, ha_eq]
      congr 1
      · cases j with
        | zero => simp
        | succ m =>
          calc
            |a ^ (m + 1) * x 0 + ((m + 1 : ℕ) : ℝ) * a ^ (m + 1 - 1) * 1 * x 1|
                = |a ^ (m + 1) * (x 0 + ((m + 1 : ℕ) : ℝ) * (x 1 / a))| := by
                  congr 1; simp only [Nat.add_sub_cancel]; rw [pow_succ' a m]; field_simp
            _ = |a ^ (m + 1)| * |x 0 + ((m + 1 : ℕ) : ℝ) * (x 1 / a)| := abs_mul _ _
            _ = a ^ (m + 1) * |x 0 + ((m + 1 : ℕ) : ℝ) * (x 1 / a)| := by
                  rw [abs_of_pos (pow_pos ha0 (m + 1))]
      · rw [abs_mul, abs_pow, abs_of_pos ha0]
    have hsum_p : Summable (fun j : ℕ ↦ a ^ j * |x 0 + (j : ℝ) * (x 1 / a)|) := by
      refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
        (summable_counterexampleJInf (a₁ := 0.8) 1 (by norm_num) x)
      rw [hterm_eq j]; exact le_add_of_nonneg_right (by positivity)
    have hsum_q : Summable (fun j : ℕ ↦ a ^ j * |x 1|) :=
      (summable_geometric_of_lt_one ha0.le ha1).mul_right |x 1|
    let y : Fin 2 → ℝ := ![x 0, x 1 / a]
    have hy1 : y 1 < 0 := div_neg_of_neg_of_pos hx1_neg ha0
    have hy_low : -(h : ℝ) * y 1 ≤ y 0 := hlow.le
    have hy_high : y 0 < -((h : ℝ) + 1) * y 1 := hhigh
    have happ := appB_explicit_Pinf ha0 ha1 hy1 h hy_low hy_high
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at happ
    dsimp [counterexampleJInf]
    simp_rw [hterm_eq]
    rw [hsum_p.tsum_add hsum_q, happ, tsum_mul_right,
      tsum_geometric_of_lt_one ha0.le ha1, abs_of_neg hx1_neg]
    dsimp [slopeY]
    ring
  let pt : Fin (N + 1) → (Fin 2 → ℝ) := fun k ↦ ![1 / a, -1 / ((k.1 : ℝ) + 3 / 4)]
  have hpt_cone : ∀ k : Fin (N + 1), inCone k.1 (pt k) := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
    have hden : 0 < (k.1 : ℝ) + 3 / 4 := by linarith
    refine ⟨by norm_num [pt, a], by norm_num [pt, a], ?_, ?_, ?_, ?_⟩
    · simp only [pt, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [neg_div, neg_lt_neg_iff, div_lt_iff₀ hden]
      nlinarith
    · simp only [pt, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_div, Right.neg_neg_iff]
      exact div_pos zero_lt_one hden
    · simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have heq3 : -(k.1 : ℝ) * (-1 / ((k.1 : ℝ) + 3 / 4) / a) =
          ((k.1 : ℝ) / ((k.1 : ℝ) + 3 / 4)) / a := by ring
      rw [heq3, div_lt_div_iff_of_pos_right ha0, div_lt_one hden]; linarith
    · simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have heq4 : -((k.1 : ℝ) + 1) * (-1 / ((k.1 : ℝ) + 3 / 4) / a) =
          (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 3 / 4)) / a := by ring
      rw [heq4, div_lt_div_iff_of_pos_right ha0, one_lt_div hden]; linarith
  have hpt_in : ∀ k : Fin (N + 1), pt k ∈ ⋃ i, P i := fun k ↦ by
    rw [← hP_cover]; exact hcone_box k.1 (pt k) (hpt_cone k)
  choose cell_of hcell_of using fun k ↦ mem_iUnion.mp (hpt_in k)
  obtain ⟨k₁, k₂, hkne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt cell_of (by simp)
  let i := cell_of k₁
  have hp1 : pt k₁ ∈ P i := hcell_of k₁
  have hp2 : pt k₂ ∈ P i := by have h2 := hcell_of k₂; rwa [← hsame] at h2
  have hconv : Convex ℝ (P i) := mixedPolyhedron_convex (hP_poly i)
  have hseg_pert : ∀ (h : ℕ) (u v : Fin 2 → ℝ), inCone h u →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ inCone h ((1 - t) • u + t • v) := by
    intro h u v ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩
    let c₁ : ℝ := (h : ℝ) / a
    let c₂ : ℝ := ((h : ℝ) + 1) / a
    have hc₁ : 0 ≤ c₁ := by positivity
    have hc₂ : 0 ≤ c₂ := by positivity
    let M : ℝ := 1 + |v 0 - u 0| + (1 + c₁ + c₂) * |v 1 - u 1|
    have hMpos : 0 < M := by positivity
    let δ : ℝ := min (min (u 0 + 10) (10 - u 0))
      (min (min (u 1 + 2) (-u 1))
        (min (u 0 + c₁ * u 1) (-c₂ * u 1 - u 0)))
    have hδpos : 0 < δ := by
      have hu5' : 0 < u 0 + c₁ * u 1 := by
        have : -(h : ℝ) * (u 1 / a) = -c₁ * u 1 := by dsimp [c₁]; ring
        linarith
      have hu6' : 0 < -c₂ * u 1 - u 0 := by
        have : -((h : ℝ) + 1) * (u 1 / a) = -c₂ * u 1 := by dsimp [c₂]; ring
        linarith
      dsimp [δ]
      refine lt_min (lt_min (by linarith) (by linarith))
        (lt_min (lt_min (by linarith) (by linarith)) (lt_min hu5' hu6'))
    let t : ℝ := min 1 (δ / (3 * M))
    have htpos : 0 < t := lt_min zero_lt_one (div_pos hδpos (by positivity))
    have htle1 : t ≤ 1 := min_le_left _ _
    have htd : t * M ≤ δ / 3 := by
      have h1 : t * M ≤ (δ / (3 * M)) * M :=
        mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (δ / (3 * M))) hMpos.le
      have h2 : (δ / (3 * M)) * M = δ / 3 := by field_simp
      linarith
    have h0 : ((1 - t) • u + t • v) 0 = u 0 + t * (v 0 - u 0) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h1 : ((1 - t) • u + t • v) 1 = u 1 + t * (v 1 - u 1) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv0_abs : |v 0 - u 0| ≤ M := by
      have : 0 ≤ (1 + c₁ + c₂) * |v 1 - u 1| := by positivity
      linarith [show M = 1 + |v 0 - u 0| + (1 + c₁ + c₂) * |v 1 - u 1| from rfl]
    have hv1_abs : (1 + c₁ + c₂) * |v 1 - u 1| ≤ M := by
      linarith [abs_nonneg (v 0 - u 0),
        show M = 1 + |v 0 - u 0| + (1 + c₁ + c₂) * |v 1 - u 1| from rfl]
    have hb0 : t * |v 0 - u 0| ≤ δ / 3 :=
      le_trans (mul_le_mul_of_nonneg_left hv0_abs htpos.le) htd
    have hb12 : t * ((1 + c₁ + c₂) * |v 1 - u 1|) ≤ δ / 3 :=
      le_trans (mul_le_mul_of_nonneg_left hv1_abs htpos.le) htd
    have h1_le : |v 1 - u 1| ≤ (1 + c₁ + c₂) * |v 1 - u 1| := by
      nlinarith [abs_nonneg (v 1 - u 1)]
    have hh_le : c₁ * |v 1 - u 1| ≤ (1 + c₁ + c₂) * |v 1 - u 1| := by
      nlinarith [abs_nonneg (v 1 - u 1)]
    have hh1_le : c₂ * |v 1 - u 1| ≤ (1 + c₁ + c₂) * |v 1 - u 1| := by
      nlinarith [abs_nonneg (v 1 - u 1)]
    have hb1 : t * |v 1 - u 1| ≤ δ / 3 :=
      le_trans (mul_le_mul_of_nonneg_left h1_le htpos.le) hb12
    have hbh : c₁ * (t * |v 1 - u 1|) ≤ δ / 3 := by
      have h0' := le_trans (mul_le_mul_of_nonneg_left hh_le htpos.le) hb12
      linarith [show c₁ * (t * |v 1 - u 1|) = t * (c₁ * |v 1 - u 1|) by ring]
    have hbh1 : c₂ * (t * |v 1 - u 1|) ≤ δ / 3 := by
      have h0' := le_trans (mul_le_mul_of_nonneg_left hh1_le htpos.le) hb12
      linarith [show c₂ * (t * |v 1 - u 1|) = t * (c₂ * |v 1 - u 1|) by ring]
    have hδ1 : δ ≤ u 0 + 10 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ2 : δ ≤ 10 - u 0 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ3 : δ ≤ u 1 + 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ4 : δ ≤ -u 1 :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ5 : δ ≤ u 0 + c₁ * u 1 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ6 : δ ≤ -c₂ * u 1 - u 0 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hm0_lo := mul_le_mul_of_nonneg_left (neg_abs_le (v 0 - u 0)) htpos.le
    have hm0_hi := mul_le_mul_of_nonneg_left (le_abs_self (v 0 - u 0)) htpos.le
    have hm1_lo := mul_le_mul_of_nonneg_left (neg_abs_le (v 1 - u 1)) htpos.le
    have hm1_hi := mul_le_mul_of_nonneg_left (le_abs_self (v 1 - u 1)) htpos.le
    have hmh_lo := mul_le_mul_of_nonneg_left hm1_lo hc₁
    have hmh1_hi := mul_le_mul_of_nonneg_left hm1_hi hc₂
    simp only [mul_neg] at hm0_lo hm1_lo hmh_lo
    refine ⟨t, htpos, htle1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0]; linarith
    · rw [h0]; linarith
    · rw [h1]; linarith
    · rw [h1]; linarith
    · rw [h0, h1]
      have hrew : -(h : ℝ) * ((u 1 + t * (v 1 - u 1)) / a) =
          -(c₁ * (u 1 + t * (v 1 - u 1))) := by dsimp [c₁]; ring
      rw [hrew]
      have hsum5 : 0 < (u 0 + c₁ * u 1) + t * (v 0 - u 0) + c₁ * (t * (v 1 - u 1)) := by linarith
      linarith [show (u 0 + t * (v 0 - u 0)) + c₁ * (u 1 + t * (v 1 - u 1)) =
        (u 0 + c₁ * u 1) + t * (v 0 - u 0) + c₁ * (t * (v 1 - u 1)) by ring]
    · rw [h0, h1]
      have hrew : -((h : ℝ) + 1) * ((u 1 + t * (v 1 - u 1)) / a) =
          -(c₂ * (u 1 + t * (v 1 - u 1))) := by dsimp [c₂]; ring
      rw [hrew]
      have hsum6 : (u 0 + c₂ * u 1) + t * (v 0 - u 0) + c₂ * (t * (v 1 - u 1)) < 0 := by linarith
      linarith [show (u 0 + t * (v 0 - u 0)) + c₂ * (u 1 + t * (v 1 - u 1)) =
        (u 0 + c₂ * u 1) + t * (v 0 - u 0) + c₂ * (t * (v 1 - u 1)) by ring]
  have hslope_eq : ∀ k : Fin (N + 1), (k = k₁ ∨ k = k₂) → pt k ∈ P i →
      slopeY k.1 * (pt k₂ 1 - pt k₁ 1) = E i 0 1 * (pt k₂ 1 - pt k₁ 1) := by
    intro k hk12 hpk
    let other := if k = k₁ then pt k₂ else pt k₁
    have hother_mem : other ∈ P i := by dsimp [other]; split_ifs <;> assumption
    obtain ⟨t, ht0, ht1, hz_cone⟩ := hseg_pert k.1 (pt k) other (hpt_cone k)
    let z := (1 - t) • pt k + t • other
    have hz_pi : z ∈ P i := hconv hpk hother_mem (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hval_u := congr_fun (heq i (pt k) hpk) 0
    have hval_z := congr_fun (heq i z hz_pi) 0
    simp only [Matrix.cons_val_fin_one, mulVec, dotProduct, Fin.sum_univ_two,
      Pi.add_apply] at hval_u hval_z
    rw [hcone_val k.1 (pt k) (hpt_cone k)] at hval_u
    rw [hcone_val k.1 z hz_cone] at hval_z
    have hz0 : z 0 = pt k 0 := by
      dsimp [z, other]; split_ifs <;> simp [pt] <;> ring
    have hz1 : z 1 - pt k 1 = t * (other 1 - pt k 1) := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcancel : slopeY k.1 * (other 1 - pt k 1) = E i 0 1 * (other 1 - pt k 1) := by
      apply mul_left_cancel₀ ht0.ne'
      linear_combination hval_z - hval_u -
        ((1 - 2 * a ^ (k.1 + 1)) / (1 - a) - E i 0 0) * hz0 -
        (slopeY k.1 - E i 0 1) * hz1
    dsimp [other] at hcancel
    split_ifs at hcancel with hkk₁
    · subst hkk₁; exact hcancel
    · have hk_eq := hk12.resolve_left hkk₁; subst hk_eq; linarith
  have hy1_ne : pt k₂ 1 - pt k₁ 1 ≠ 0 := by
    simp only [pt, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hden1 : (k₁.1 : ℝ) + 3 / 4 ≠ 0 := by positivity
    have hden2 : (k₂.1 : ℝ) + 3 / 4 ≠ 0 := by positivity
    intro heq0
    have hdiv := sub_eq_zero.mp heq0
    have hcross := (div_eq_div_iff hden2 hden1).mp hdiv
    have hcast : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by linarith
    exact hkne (Fin.ext (Nat.cast_injective hcast))
  have hsl_eq : slopeY k₁.1 = slopeY k₂.1 :=
    mul_right_cancel₀ hy1_ne ((hslope_eq k₁ (Or.inl rfl) hp1).trans
      (hslope_eq k₂ (Or.inr rfl) hp2).symm)
  exact hkne (Fin.ext (hslopey_strictMono.injective hsl_eq))

end Papers.arxiv_2608_19530
