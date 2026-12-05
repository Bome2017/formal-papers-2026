module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.Halpern
public import Papers.arxiv_2608_12043.MagicIdentity
public import Papers.arxiv_2608_12043.Operators

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Deterministic OHM and Dual-OHM Acceleration and Tail Contraction (`arXiv:2608.12043`)

Deterministic fixed-point and root-finding analysis of the Optimal Halpern Method (OHM) and the
Dual Optimal Halpern Method (Dual-OHM) on arbitrary real inner product spaces:

- Deterministic Dual-OHM iteration `Papers.arxiv_2608_12043.dualOHMIter` (as the
  constant-operator specialization `dualOHMSeq N (fun _ ↦ T) y₀`).
- **Proposition 3.3** (`proposition:deterministic-acceleration`): optimal $\mathcal{O}(1/N^2)$
  last-iterate squared fixed-point residual rate
  $\|y_{N-1} - \mathbb{T}(y_{N-1})\|^2 \le \frac{4\|y_0 - y_\star\|^2}{N^2}$ for both
  `MonotoneOperator.halpernIter` (`Papers.arxiv_2608_12043.norm_sub_halpernIter_sq_le`) and
  `Papers.arxiv_2608_12043.dualOHMIter` (`Papers.arxiv_2608_12043.norm_sub_dualOHMIter_sq_le`),
  together with the root-finding specialization for $(1/L)$-cocoercive operators
  (`Papers.arxiv_2608_12043.norm_apply_dualOHMIter_sq_le_of_isCocoercive`).
- **Lemma 4.7** (`lemma:deterministic-tail-difference-bound`): linear step decay
  (`Papers.arxiv_2608_12043.norm_dualOHMIter_succ_sub_le`) and tail difference bound
  $\|y_k - y_{N-1}\| \le \frac{1 + \gamma}{1 - \gamma} \gamma^k \|y_0 - x_\star\|$ for
  $\gamma$-contractive operators (`Papers.arxiv_2608_12043.norm_dualOHMIter_sub_terminal_le`).

## Main declarations

- `Papers.arxiv_2608_12043.dualOHMIter`, `Papers.arxiv_2608_12043.dualOHMIter_def`,
  `Papers.arxiv_2608_12043.dualOHMIter_zero`, `Papers.arxiv_2608_12043.dualOHMIter_one`,
  `Papers.arxiv_2608_12043.dualOHMIter_succ_succ`
- `Papers.arxiv_2608_12043.norm_sub_halpernIter_sq_le`,
  `Papers.arxiv_2608_12043.norm_sub_dualOHMIter_sq_le`,
  `Papers.arxiv_2608_12043.norm_apply_dualOHMIter_sq_le_of_isCocoercive`
- `Papers.arxiv_2608_12043.norm_dualOHMIter_succ_sub_le`,
  `Papers.arxiv_2608_12043.norm_dualOHMIter_sub_terminal_le`

## Source correspondence

- Equation `eqn:Dual-OHM` (`arxiv.tex`, line 318): `Papers.arxiv_2608_12043.dualOHMIter`.
- Proposition 3.3 (`proposition:deterministic-acceleration`, `arxiv.tex`, lines 324–332):
  `Papers.arxiv_2608_12043.norm_sub_halpernIter_sq_le`,
  `Papers.arxiv_2608_12043.norm_sub_dualOHMIter_sq_le`,
  `Papers.arxiv_2608_12043.norm_apply_dualOHMIter_sq_le_of_isCocoercive`.
- Lemma 4.7 (`lemma:deterministic-tail-difference-bound`, `arxiv.tex`, lines 483–486 &
  1021–1033): `Papers.arxiv_2608_12043.norm_dualOHMIter_succ_sub_le`,
  `Papers.arxiv_2608_12043.norm_dualOHMIter_sub_terminal_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset MonotoneOperator
open scoped InnerProductSpace BigOperators

/-! ### Deterministic Dual-OHM Iteration -/

section DualOHMIterDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Deterministic Dual-OHM iteration (`eqn:Dual-OHM`, `arxiv.tex`, line 318) with horizon $N$,
operator $T : E \to E$, and initial point $y_0 \in E$. -/
noncomputable def dualOHMIter (N : ℕ) (T : E → E) (y₀ : E) (k : ℕ) : E :=
  dualOHMSeq N (fun _ ↦ T) y₀ k

/-- Definitional expansion of `dualOHMIter`. -/
theorem dualOHMIter_def (N : ℕ) (T : E → E) (y₀ : E) (k : ℕ) :
    dualOHMIter N T y₀ k = dualOHMSeq N (fun _ ↦ T) y₀ k :=
  rfl

/-- Initial value of `dualOHMIter` at $k = 0$. -/
@[simp, grind =]
theorem dualOHMIter_zero (N : ℕ) (T : E → E) (y₀ : E) :
    dualOHMIter N T y₀ 0 = y₀ :=
  rfl

/-- First step of `dualOHMIter` at $k = 1$. -/
@[simp, grind =]
theorem dualOHMIter_one (N : ℕ) (T : E → E) (y₀ : E) :
    dualOHMIter N T y₀ 1 = y₀ + (((N : ℝ) - 1) / (N : ℝ)) • (T y₀ - y₀) :=
  rfl

/-- Recursive step of `dualOHMIter` at $k + 2$. -/
@[simp, grind =]
theorem dualOHMIter_succ_succ (N : ℕ) (T : E → E) (y₀ : E) (k : ℕ) :
    dualOHMIter N T y₀ (k + 2) =
      dualOHMIter N T y₀ (k + 1) +
        (((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((k + 1 : ℕ) : ℝ))) •
          (T (dualOHMIter N T y₀ (k + 1)) - T (dualOHMIter N T y₀ k)) :=
  rfl

end DualOHMIterDef

/-! ### Proposition 3.3: Deterministic Acceleration of OHM and Dual-OHM -/

section DeterministicAcceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 3.3 (OHM part)** (`proposition:deterministic-acceleration`, `arxiv.tex`,
lines 324–330): for a nonexpansive operator $T : E \to E$ with fixed point
$y_\star \in \mathrm{Fix}(T)$ and $N \ge 2$, the OHM iterate
$y_{N-1} = \mathrm{halpernIter}(T, y_0, N - 1)$ satisfies
$\|y_{N-1} - T(y_{N-1})\|^2 \le \frac{4 \|y_0 - y_\star\|^2}{N^2}$. -/
theorem norm_sub_halpernIter_sq_le {T : E → E} (hT : LipschitzWith 1 T)
    {yStar : E} (hyStar : yStar ∈ Function.fixedPoints T) (y₀ : E) {N : ℕ} (hN : 2 ≤ N) :
    ‖halpernIter T y₀ (N - 1) - T (halpernIter T y₀ (N - 1))‖ ^ 2 ≤
      4 * ‖y₀ - yStar‖ ^ 2 / (N : ℝ) ^ 2 := by
  have hrate := MonotoneOperator.norm_sub_halpernIter_le hT hyStar y₀ (N - 1)
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    ring
  rw [hcast] at hrate
  calc ‖halpernIter T y₀ (N - 1) - T (halpernIter T y₀ (N - 1))‖ ^ 2
      ≤ (2 * ‖y₀ - yStar‖ / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrate 2
    _ = 4 * ‖y₀ - yStar‖ ^ 2 / (N : ℝ) ^ 2 := by ring

/-- **Proposition 3.3 (Dual-OHM part)** (`proposition:deterministic-acceleration`, `arxiv.tex`,
lines 324–330): for a nonexpansive operator $T : E \to E$ with fixed point
$y_\star \in \mathrm{Fix}(T)$ and $N \ge 2$, the Dual-OHM iterate
$y_{N-1} = \mathrm{dualOHMIter}(N, T, y_0, N - 1)$ satisfies
$\|y_{N-1} - T(y_{N-1})\|^2 \le \frac{4 \|y_0 - y_\star\|^2}{N^2}$. -/
theorem norm_sub_dualOHMIter_sq_le {T : E → E} (hT : LipschitzWith 1 T)
    {yStar : E} (hyStar : yStar ∈ Function.fixedPoints T) (y₀ : E) {N : ℕ} (hN : 2 ≤ N) :
    ‖dualOHMIter N T y₀ (N - 1) - T (dualOHMIter N T y₀ (N - 1))‖ ^ 2 ≤
      4 * ‖y₀ - yStar‖ ^ 2 / (N : ℝ) ^ 2 := by
  let F : E → E := fun x ↦ x - T x
  have hFcoc : IsCocoercive (1 / 2 : ℝ) F := isCocoercive_half_sub_of_lipschitzWith_one hT
  have hT_eq : (fun _ : ℕ ↦ fun x : E ↦ x - (1 : ℝ) • F x) = fun _ ↦ T := by
    ext _ x
    simp [F]
  have hid := dualOHMSeq_magic_identity (by omega : 1 ≤ N) (1 : ℝ) (fun _ ↦ F) F y₀
  dsimp only at hid
  rw [hT_eq] at hid
  have hsum_nonneg :
      0 ≤ ∑ j ∈ Finset.Icc 1 (N - 1),
        dualOHMLambda N j 1 *
          dualOHMQ 1 (dualOHMSeq N (fun _ ↦ T) y₀ (j - 1))
            (dualOHMSeq N (fun _ ↦ T) y₀ (N - 1))
            (F (dualOHMSeq N (fun _ ↦ T) y₀ (j - 1)))
            (F (dualOHMSeq N (fun _ ↦ T) y₀ (N - 1))) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    refine mul_nonneg (dualOHMLambda_nonneg (by omega) zero_le_one) ?_
    rw [dualOHMQ_def, real_inner_comm]
    have hq := hFcoc (dualOHMSeq N (fun _ ↦ T) y₀ (j - 1))
      (dualOHMSeq N (fun _ ↦ T) y₀ (N - 1))
    linarith
  have hmain :
      ((N : ℝ) - 1) * (1 : ℝ) ^ 2 / 4 * ‖F (dualOHMIter N T y₀ (N - 1))‖ ^ 2 +
        ((1 : ℝ) / 2) *
          ⟪F (dualOHMIter N T y₀ (N - 1)), dualOHMIter N T y₀ (N - 1) - y₀⟫_ℝ ≤ 0 := by
    rw [dualOHMIter_def]
    linarith
  have hFyStar : F yStar = 0 := sub_eq_zero.mpr hyStar.eq.symm
  have hcoc_star :
      ((1 : ℝ) / 2) * ‖F (dualOHMIter N T y₀ (N - 1))‖ ^ 2 ≤
        ⟪F (dualOHMIter N T y₀ (N - 1)), dualOHMIter N T y₀ (N - 1) - yStar⟫_ℝ := by
    have h := hFcoc (dualOHMIter N T y₀ (N - 1)) yStar
    rwa [hFyStar, sub_zero] at h
  have hres := norm_sq_le_of_magic_identity_nonneg (by omega : 1 ≤ N) one_pos hmain hcoc_star
  simpa [F] using hres

/-- Root-finding specialization of deterministic Dual-OHM acceleration (`arxiv.tex`, lines 332
& 380–388): if $F : E \to E$ is $(1 / L)$-cocoercive with $L > 0$, $F(x_\star) = 0$,
$0 < \alpha \le 2 / L$, and $N \ge 2$, then for $T = I - \alpha F$ and
$y_{N-1} = \mathrm{dualOHMIter}(N, T, y_0, N - 1)$,
$\|F(y_{N-1})\|^2 \le \frac{4 \|y_0 - x_\star\|^2}{\alpha^2 N^2}$. -/
theorem norm_apply_dualOHMIter_sq_le_of_isCocoercive {L α : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα : α ≤ 2 / L) {F : E → E} (hF : IsCocoercive (1 / L) F)
    {xStar : E} (hxStar : F xStar = 0) (y₀ : E) {N : ℕ} (hN : 2 ≤ N) :
    ‖F (dualOHMIter N (nonexpansiveOp α F) y₀ (N - 1))‖ ^ 2 ≤
      4 * ‖y₀ - xStar‖ ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) := by
  have hT : LipschitzWith 1 (nonexpansiveOp α F) :=
    lipschitzWith_one_nonexpansiveOp_of_isCocoercive hL hα₀.le hα hF
  have hfix : xStar ∈ Function.fixedPoints (nonexpansiveOp α F) :=
    (isFixedPt_nonexpansiveOp_iff hα₀.ne').mpr hxStar
  have hres := norm_sub_dualOHMIter_sq_le hT hfix y₀ hN
  have hdiff : dualOHMIter N (nonexpansiveOp α F) y₀ (N - 1) -
      nonexpansiveOp α F (dualOHMIter N (nonexpansiveOp α F) y₀ (N - 1)) =
      α • F (dualOHMIter N (nonexpansiveOp α F) y₀ (N - 1)) := by
    rw [nonexpansiveOp_apply, sub_sub_cancel]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hα₀.le, mul_pow] at hres
  have hα2 : (0 : ℝ) < α ^ 2 := sq_pos_of_pos hα₀
  rw [le_div_iff₀ (mul_pos hα2 (sq_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < N))))]
  have hmul := (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < N)))).mp hres
  linarith

end DeterministicAcceleration

/-! ### Lemma 4.7: Linear Tail Contraction of Deterministic Dual-OHM -/

section TailContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Step-difference contraction for deterministic Dual-OHM with a $\gamma$-contractive operator
(`arxiv.tex`, lines 1024–1027): for $0 \le \gamma < 1$, $x_\star \in \mathrm{Fix}(T)$, and
$k + 1 < N$,
$\|y_{k+1} - y_k\| \le \gamma^k (1 + \gamma) \|y_0 - x_\star\|$. -/
theorem norm_dualOHMIter_succ_sub_le {T : E → E} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hT : ∀ x y : E, ‖T x - T y‖ ≤ γ * ‖x - y‖)
    {xStar : E} (hxStar : xStar ∈ Function.fixedPoints T) (y₀ : E)
    {N k : ℕ} (hk : k + 1 < N) :
    ‖dualOHMIter N T y₀ (k + 1) - dualOHMIter N T y₀ k‖ ≤
      γ ^ k * (1 + γ) * ‖y₀ - xStar‖ := by
  induction k with
  | zero =>
    rw [dualOHMIter_one, dualOHMIter_zero, add_sub_cancel_left, pow_zero, one_mul,
      norm_smul, Real.norm_of_nonneg (by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        exact div_nonneg (by linarith) (by linarith))]
    have hcoeff : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_one hNpos]
      linarith
    have hT0 : ‖T y₀ - y₀‖ ≤ (1 + γ) * ‖y₀ - xStar‖ := by
      have hsplit : T y₀ - y₀ = (T y₀ - xStar) + (xStar - y₀) := by abel
      have h1 : ‖T y₀ - xStar‖ ≤ γ * ‖y₀ - xStar‖ := by
        simpa only [hxStar.eq] using hT y₀ xStar
      have h2 : ‖xStar - y₀‖ = ‖y₀ - xStar‖ := norm_sub_rev xStar y₀
      calc ‖T y₀ - y₀‖ ≤ ‖T y₀ - xStar‖ + ‖xStar - y₀‖ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ γ * ‖y₀ - xStar‖ + ‖y₀ - xStar‖ := by rw [h2]; linarith
        _ = (1 + γ) * ‖y₀ - xStar‖ := by ring
    calc (((N : ℝ) - 1) / (N : ℝ)) * ‖T y₀ - y₀‖
        ≤ 1 * ‖T y₀ - y₀‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = ‖T y₀ - y₀‖ := one_mul _
      _ ≤ (1 + γ) * ‖y₀ - xStar‖ := hT0
  | succ m ih =>
    rw [dualOHMIter_succ_succ, add_sub_cancel_left]
    have hden_pos : (0 : ℝ) < (N : ℝ) - ((m + 1 : ℕ) : ℝ) := by
      have : ((m + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hnum_nonneg : (0 : ℝ) ≤ (N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1 := by
      have : ((m + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
        have h : ((m + 2 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at h ⊢
        linarith
      linarith
    have hcoeff_le :
        (((N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
    calc (((N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - ((m + 1 : ℕ) : ℝ))) *
            ‖T (dualOHMIter N T y₀ (m + 1)) - T (dualOHMIter N T y₀ m)‖
        ≤ 1 * ‖T (dualOHMIter N T y₀ (m + 1)) - T (dualOHMIter N T y₀ m)‖ :=
          mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      _ = ‖T (dualOHMIter N T y₀ (m + 1)) - T (dualOHMIter N T y₀ m)‖ := one_mul _
      _ ≤ γ * ‖dualOHMIter N T y₀ (m + 1) - dualOHMIter N T y₀ m‖ :=
          hT (dualOHMIter N T y₀ (m + 1)) (dualOHMIter N T y₀ m)
      _ ≤ γ * (γ ^ m * (1 + γ) * ‖y₀ - xStar‖) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hγ₀
      _ = γ ^ (m + 1) * (1 + γ) * ‖y₀ - xStar‖ := by rw [pow_succ']; ring

/-- **Lemma 4.7** (`lemma:deterministic-tail-difference-bound`, `arxiv.tex`, lines 483–486 &
1021–1033): for a $\gamma$-contractive operator $T : E \to E$ with $0 \le \gamma < 1$,
$x_\star \in \mathrm{Fix}(T)$, $N \ge 1$, and $0 \le k \le N - 1$,
$$\|y_k - y_{N-1}\| \le \frac{1 + \gamma}{1 - \gamma} \gamma^k \|y_0 - x_\star\|.$$ -/
theorem norm_dualOHMIter_sub_terminal_le {T : E → E} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hT : ∀ x y : E, ‖T x - T y‖ ≤ γ * ‖x - y‖)
    {xStar : E} (hxStar : xStar ∈ Function.fixedPoints T) (y₀ : E)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N - 1) :
    ‖dualOHMIter N T y₀ k - dualOHMIter N T y₀ (N - 1)‖ ≤
      ((1 + γ) / (1 - γ)) * γ ^ k * ‖y₀ - xStar‖ := by
  have hrev : ‖dualOHMIter N T y₀ k - dualOHMIter N T y₀ (N - 1)‖ =
      ‖dualOHMIter N T y₀ (N - 1) - dualOHMIter N T y₀ k‖ := norm_sub_rev _ _
  rw [hrev]
  have htele : dualOHMIter N T y₀ (N - 1) - dualOHMIter N T y₀ k =
      ∑ j ∈ Finset.Ico k (N - 1), (dualOHMIter N T y₀ (j + 1) - dualOHMIter N T y₀ j) :=
    (Finset.sum_Ico_sub (fun j ↦ dualOHMIter N T y₀ j) hk).symm
  have hsum_le :
      ‖dualOHMIter N T y₀ (N - 1) - dualOHMIter N T y₀ k‖ ≤
        ∑ j ∈ Finset.Ico k (N - 1), (γ ^ j * (1 + γ) * ‖y₀ - xStar‖) := by
    rw [htele]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact norm_dualOHMIter_succ_sub_le hγ₀ hT hxStar y₀ (by omega)
  have hfactor :
      ∑ j ∈ Finset.Ico k (N - 1), (γ ^ j * (1 + γ) * ‖y₀ - xStar‖) =
        ((1 + γ) * ‖y₀ - xStar‖) * ∑ j ∈ Finset.Ico k (N - 1), γ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hgeom : ∑ j ∈ Finset.Ico k (N - 1), γ ^ j ≤ γ ^ k / (1 - γ) := by
    have hshift : ∑ j ∈ Finset.Ico k (N - 1), γ ^ j =
        γ ^ k * ∑ m ∈ Finset.range (N - 1 - k), γ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨m + k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [← pow_add, add_tsub_cancel_of_le hj.1]
    rw [hshift, geom_sum_eq hγ₁.ne]
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hpow_nonneg : 0 ≤ γ ^ (N - 1 - k) := pow_nonneg hγ₀ _
    have hfrac : (γ ^ (N - 1 - k) - 1) / (γ - 1) ≤ 1 / (1 - γ) := by
      have heq : (γ ^ (N - 1 - k) - 1) / (γ - 1) = (1 - γ ^ (N - 1 - k)) / (1 - γ) := by
        have hne1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
        have hne2 : 1 - γ ≠ 0 := h1γ.ne'
        field_simp [hne1, hne2]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) h1γ.le
    calc γ ^ k * ((γ ^ (N - 1 - k) - 1) / (γ - 1))
        ≤ γ ^ k * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hfrac (pow_nonneg hγ₀ k)
      _ = γ ^ k / (1 - γ) := by ring
  calc ‖dualOHMIter N T y₀ (N - 1) - dualOHMIter N T y₀ k‖
      ≤ ((1 + γ) * ‖y₀ - xStar‖) * ∑ j ∈ Finset.Ico k (N - 1), γ ^ j := by
        rw [← hfactor]
        exact hsum_le
    _ ≤ ((1 + γ) * ‖y₀ - xStar‖) * (γ ^ k / (1 - γ)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by linarith) (norm_nonneg _))
    _ = ((1 + γ) / (1 - γ)) * γ ^ k * ‖y₀ - xStar‖ := by ring

end TailContraction

end Papers.arxiv_2608_12043
