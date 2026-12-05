module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_12043.Operators

import Mathlib.Tactic

/-!
# Benchmark Cocoercive and Strongly Monotone Operators (`arXiv:2608.12043`)

Concrete operator constructions from Section 5 of Yoon and Loizou (`arXiv:2608.12043`), together
with formal proofs of their cocoercivity, monotonicity, Lipschitz continuity, and strong
monotonicity properties:

- **Experiment 1 (Park–Ryu worst-case nonexpansive / cocoercive operator)**
  (`arxiv.tex`, lines 554–556): cyclic shift-and-negate map `Papers.arxiv_2608_12043.parkRyuH`
  and shifted operator `Papers.arxiv_2608_12043.parkRyuOp`, proved nonexpansive after $I - F$
  (`Papers.arxiv_2608_12043.lipschitzWith_one_sub_parkRyuOp`) and $(1 / 2)$-cocoercive
  (`Papers.arxiv_2608_12043.isCocoercive_half_parkRyuOp`).
- **Experiment 2 (Finite-sum rank-one projection operator)** (`arxiv.tex`, lines 566–578):
  rank-one projection `Papers.arxiv_2608_12043.rankOneProjOp` and finite-sum average
  `Papers.arxiv_2608_12043.finiteSumProjOp`, proved $1$-cocoercive
  (`Papers.arxiv_2608_12043.isCocoercive_one_rankOneProjOp`,
  `Papers.arxiv_2608_12043.isCocoercive_one_finiteSumProjOp`).
- **Experiment 3 (Huber-regularized strongly-convex–strongly-concave minimax saddle operator)**
  (`arxiv.tex`, lines 600–619): coordinatewise clipping `Papers.arxiv_2608_12043.huberClip`
  and saddle operator `Papers.arxiv_2608_12043.huberSaddleOp`, proved $\mu$-strongly monotone
  (`Papers.arxiv_2608_12043.isStronglyMonotoneOperator_huberSaddleOp`), $(1 + \mu)$-Lipschitz
  (`Papers.arxiv_2608_12043.lipschitz_huberSaddleOp`), and $(\mu / (1 + \mu)^2)$-cocoercive
  (`Papers.arxiv_2608_12043.isCocoercive_huberSaddleOp`).

## Main declarations

- `Papers.arxiv_2608_12043.parkRyuH`, `Papers.arxiv_2608_12043.parkRyuH_def`,
  `Papers.arxiv_2608_12043.norm_parkRyuH_sub_eq`,
  `Papers.arxiv_2608_12043.parkRyuOp`, `Papers.arxiv_2608_12043.parkRyuOp_def`,
  `Papers.arxiv_2608_12043.parkRyuOp_apply`,
  `Papers.arxiv_2608_12043.lipschitzWith_one_sub_parkRyuOp`,
  `Papers.arxiv_2608_12043.isCocoercive_half_parkRyuOp`
- `Papers.arxiv_2608_12043.rankOneProjOp`, `Papers.arxiv_2608_12043.rankOneProjOp_def`,
  `Papers.arxiv_2608_12043.rankOneProjOp_apply`,
  `Papers.arxiv_2608_12043.isCocoercive_one_rankOneProjOp`,
  `Papers.arxiv_2608_12043.finiteSumProjOp`, `Papers.arxiv_2608_12043.finiteSumProjOp_def`,
  `Papers.arxiv_2608_12043.finiteSumProjOp_apply`,
  `Papers.arxiv_2608_12043.isCocoercive_one_finiteSumProjOp`
- `Papers.arxiv_2608_12043.huberClip`, `Papers.arxiv_2608_12043.huberClip_def`,
  `Papers.arxiv_2608_12043.isMonotoneOperator_huberClip`,
  `Papers.arxiv_2608_12043.norm_huberClip_sub_le`,
  `Papers.arxiv_2608_12043.huberSaddleOp`, `Papers.arxiv_2608_12043.huberSaddleOp_def`,
  `Papers.arxiv_2608_12043.huberSaddleOp_apply`,
  `Papers.arxiv_2608_12043.isStronglyMonotoneOperator_huberSaddleOp`,
  `Papers.arxiv_2608_12043.lipschitz_huberSaddleOp`,
  `Papers.arxiv_2608_12043.isCocoercive_huberSaddleOp`

## Source correspondence

- Section 5, Experiment 1 (`arxiv.tex`, lines 554–556):
  `Papers.arxiv_2608_12043.parkRyuH`, `Papers.arxiv_2608_12043.parkRyuOp`,
  `Papers.arxiv_2608_12043.isCocoercive_half_parkRyuOp`.
- Section 5, Experiment 2 (`arxiv.tex`, lines 566–578):
  `Papers.arxiv_2608_12043.rankOneProjOp`, `Papers.arxiv_2608_12043.finiteSumProjOp`,
  `Papers.arxiv_2608_12043.isCocoercive_one_finiteSumProjOp`.
- Section 5, Experiment 3 (`arxiv.tex`, lines 600–619):
  `Papers.arxiv_2608_12043.huberClip`, `Papers.arxiv_2608_12043.huberSaddleOp`,
  `Papers.arxiv_2608_12043.isStronglyMonotoneOperator_huberSaddleOp`,
  `Papers.arxiv_2608_12043.lipschitz_huberSaddleOp`,
  `Papers.arxiv_2608_12043.isCocoercive_huberSaddleOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset
open scoped InnerProductSpace BigOperators NNReal

/-! ### Experiment 1: Park–Ryu Worst-Case Cocoercive Operator -/

section ParkRyu

/-- The Park–Ryu cyclic shift-and-negate affine operator
$\mathbb{H}(x_0, \dots, x_{d-1}) = (x_{d-1} - 2/\sqrt{d}, -x_0, \dots, -x_{d-2})$
on `EuclideanSpace ℝ (Fin d)` (`arxiv.tex`, line 555). -/
noncomputable def parkRyuH {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if i.val = 0 then x ⟨d - 1, Nat.sub_lt hd one_pos⟩ - 2 / Real.sqrt (d : ℝ)
    else -x ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Definitional coordinate evaluation of `parkRyuH`. -/
theorem parkRyuH_def {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    parkRyuH hd x i =
      if i.val = 0 then x ⟨d - 1, Nat.sub_lt hd one_pos⟩ - 2 / Real.sqrt (d : ℝ)
      else -x ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :=
  rfl

/-- `parkRyuH` is an isometry: $\|\mathbb{H}(x) - \mathbb{H}(y)\| = \|x - y\|$. -/
theorem norm_parkRyuH_sub_eq {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖parkRyuH hd x - parkRyuH hd y‖ = ‖x - y‖ := by
  have hsq : ‖parkRyuH hd x - parkRyuH hd y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : Fin d ≃ Fin d :=
      { toFun := fun i ↦
          if i.val = 0 then ⟨d - 1, Nat.sub_lt hd one_pos⟩
          else ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        invFun := fun j ↦
          if h : j.val + 1 < d then ⟨j.val + 1, h⟩ else ⟨0, hd⟩
        left_inv := fun i ↦ by
          ext
          by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceIte]
            have hnot : ¬ (d - 1 + 1 < d) := by omega
            simp [hnot]
          · simp only [h0, ↓reduceIte]
            have hlt : i.val - 1 + 1 < d := by omega
            simp only [hlt, ↓reduceDIte]
            omega
        right_inv := fun j ↦ by
          ext
          by_cases hlt : j.val + 1 < d
          · simp only [hlt, ↓reduceDIte]
            simp
          · simp only [hlt, ↓reduceDIte, ↓reduceIte]
            omega }
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    change ‖parkRyuH hd x i - parkRyuH hd y i‖ ^ 2 = ‖x (e i) - y (e i)‖ ^ 2
    by_cases h0 : i.val = 0
    · have hei : e i = ⟨d - 1, Nat.sub_lt hd one_pos⟩ := by simp [e, h0]
      rw [hei, parkRyuH_def, parkRyuH_def]
      simp only [h0, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      ring
    · have hei : e i = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
        simp [e, h0]
      rw [hei, parkRyuH_def, parkRyuH_def]
      simp only [h0, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Shifted Park–Ryu cocoercive operator $\mathbb{F}(x) = \mathbb{H}(x - s) + (x - s)$
from Experiment 1 (`arxiv.tex`, line 555). -/
noncomputable def parkRyuOp {d : ℕ} (hd : 0 < d) (s : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  parkRyuH hd (x - s) + (x - s)

/-- Definitional expansion of `parkRyuOp`. -/
theorem parkRyuOp_def {d : ℕ} (hd : 0 < d) (s x : EuclideanSpace ℝ (Fin d)) :
    parkRyuOp hd s x = parkRyuH hd (x - s) + (x - s) :=
  rfl

/-- Evaluation of `parkRyuOp`. -/
@[simp, grind =]
theorem parkRyuOp_apply {d : ℕ} (hd : 0 < d) (s x : EuclideanSpace ℝ (Fin d)) :
    parkRyuOp hd s x = parkRyuH hd (x - s) + (x - s) :=
  rfl

/-- The operator $I - \mathbb{F}$ for the shifted Park–Ryu construction is nonexpansive
($1$-Lipschitz). -/
theorem lipschitzWith_one_sub_parkRyuOp {d : ℕ} (hd : 0 < d) (s : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith 1 (nonexpansiveOp 1 (parkRyuOp hd s)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, nonexpansiveOp_apply, one_smul, parkRyuOp_apply]
  have hsub : (x - (parkRyuH hd (x - s) + (x - s))) - (y - (parkRyuH hd (y - s) + (y - s))) =
      -(parkRyuH hd (x - s) - parkRyuH hd (y - s)) := by
    abel
  rw [hsub, norm_neg, norm_parkRyuH_sub_eq hd]
  have hxy : (x - s) - (y - s) = x - y := by abel
  rw [hxy]

/-- The shifted Park–Ryu operator $\mathbb{F}(x) = \mathbb{H}(x - s) + (x - s)$ is
$(1 / 2)$-cocoercive (`arxiv.tex`, line 556). -/
theorem isCocoercive_half_parkRyuOp {d : ℕ} (hd : 0 < d) (s : EuclideanSpace ℝ (Fin d)) :
    IsCocoercive (1 / 2 : ℝ) (parkRyuOp hd s) := by
  have h := isCocoercive_half_sub_of_lipschitzWith_one (lipschitzWith_one_sub_parkRyuOp hd s)
  have heq : (fun x ↦ x - nonexpansiveOp 1 (parkRyuOp hd s) x) = parkRyuOp hd s := by
    ext x
    simp [nonexpansiveOp_apply]
  rwa [heq] at h

end ParkRyu

/-! ### Experiment 2: Finite-Sum Rank-One Projection Operator -/

section FiniteSumProj

/-- Component rank-one projection operator $x \mapsto \langle q, x \rangle q$ on a real inner
product space, used in Experiment 2 (`arxiv.tex`, lines 566–578). -/
def rankOneProjOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) : E :=
  ⟪q, x⟫_ℝ • q

/-- Definitional expansion of `rankOneProjOp`. -/
theorem rankOneProjOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) :
    rankOneProjOp q x = ⟪q, x⟫_ℝ • q :=
  rfl

/-- Evaluation of `rankOneProjOp`. -/
@[simp, grind =]
theorem rankOneProjOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) :
    rankOneProjOp q x = ⟪q, x⟫_ℝ • q :=
  rfl

/-- For any vector $q$ with $\|q\| \le 1$, the rank-one projection operator
$x \mapsto \langle q, x \rangle q$ is $1$-cocoercive. -/
theorem isCocoercive_one_rankOneProjOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : E} (hq : ‖q‖ ≤ 1) :
    IsCocoercive 1 (rankOneProjOp q) := by
  intro x y
  have hsub : rankOneProjOp q x - rankOneProjOp q y = ⟪q, x - y⟫_ℝ • q := by
    simp only [rankOneProjOp_apply, inner_sub_right, sub_smul]
  rw [hsub, one_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  have hq2 : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
  calc ⟪q, x - y⟫_ℝ ^ 2 * ‖q‖ ^ 2
      ≤ ⟪q, x - y⟫_ℝ ^ 2 * 1 := mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
    _ = ⟪q, x - y⟫_ℝ * ⟪q, x - y⟫_ℝ := by ring

/-- Finite-sum projection operator
$\mathbb{F}(x) = \frac{1}{n} \sum_{i=1}^n \langle q_i, x \rangle q_i$
from Experiment 2 (`arxiv.tex`, lines 568–578). -/
noncomputable def finiteSumProjOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (q : Fin n → E) (x : E) : E :=
  (1 / (n : ℝ)) • ∑ i : Fin n, rankOneProjOp (q i) x

/-- Definitional expansion of `finiteSumProjOp`. -/
theorem finiteSumProjOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (q : Fin n → E) (x : E) :
    finiteSumProjOp q x = (1 / (n : ℝ)) • ∑ i : Fin n, rankOneProjOp (q i) x :=
  rfl

/-- Evaluation of `finiteSumProjOp`. -/
@[simp, grind =]
theorem finiteSumProjOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (q : Fin n → E) (x : E) :
    finiteSumProjOp q x = (1 / (n : ℝ)) • ∑ i : Fin n, rankOneProjOp (q i) x :=
  rfl

/-- Average of $1$-cocoercive operators is $1$-cocoercive; in particular, `finiteSumProjOp q`
is $1$-cocoercive whenever $n > 0$ and $\|q_i\| \le 1$ for all $i$. -/
theorem isCocoercive_one_finiteSumProjOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) {q : Fin n → E}
    (hq : ∀ i : Fin n, ‖q i‖ ≤ 1) :
    IsCocoercive 1 (finiteSumProjOp q) := by
  intro x y
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : finiteSumProjOp q x - finiteSumProjOp q y =
      (1 / (n : ℝ)) • ∑ i : Fin n, (rankOneProjOp (q i) x - rankOneProjOp (q i) y) := by
    simp only [finiteSumProjOp_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm_sum :
      ‖(1 / (n : ℝ)) • ∑ i : Fin n, (rankOneProjOp (q i) x - rankOneProjOp (q i) y)‖ ^ 2 ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, ‖rankOneProjOp (q i) x - rankOneProjOp (q i) y‖ ^ 2 := by
    have htri : ‖∑ i : Fin n, (rankOneProjOp (q i) x - rankOneProjOp (q i) y)‖ ≤
        ∑ i : Fin n, ‖rankOneProjOp (q i) x - rankOneProjOp (q i) y‖ :=
      norm_sum_le _ _
    have hcs : (∑ i : Fin n, ‖rankOneProjOp (q i) x - rankOneProjOp (q i) y‖) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, ‖rankOneProjOp (q i) x - rankOneProjOp (q i) y‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖rankOneProjOp (q i) x - rankOneProjOp (q i) y‖)
      simpa using h
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)), mul_pow]
    have hsq : ‖∑ i : Fin n, (rankOneProjOp (q i) x - rankOneProjOp (q i) y)‖ ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, ‖rankOneProjOp (q i) x - rankOneProjOp (q i) y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    calc (1 / (n : ℝ)) ^ 2 * ‖∑ i : Fin n, (rankOneProjOp (q i) x - rankOneProjOp (q i) y)‖ ^ 2
        ≤ (1 / (n : ℝ)) ^ 2 *
            ((n : ℝ) * ∑ i : Fin n, ‖rankOneProjOp (q i) x - rankOneProjOp (q i) y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (1 / (n : ℝ)) * ∑ i : Fin n, ‖rankOneProjOp (q i) x - rankOneProjOp (q i) y‖ ^ 2 := by
          field_simp [hn_pos.ne']
  rw [hsub, one_mul, real_inner_smul_left, sum_inner]
  refine hnorm_sum.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [one_mul] using isCocoercive_one_rankOneProjOp (hq i) x y

end FiniteSumProj

/-! ### Experiment 3: Huber-Regularized SCSC Minimax Saddle Operator -/

section HuberSaddle

/-- Coordinatewise clipping map $\mathrm{clip}(u, -\nu, \nu) = \max(-\nu, \min(u, \nu))$
appearing in the Huber-regularized minimax operator (Experiment 3, `arxiv.tex`, line 616). -/
def huberClip {d : ℕ} (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ max (-ν) (min (x i) ν)

/-- Definitional coordinate evaluation of `huberClip`. -/
theorem huberClip_def {d : ℕ} (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    huberClip ν x i = max (-ν) (min (x i) ν) :=
  rfl

private lemma huberClip_coord_monotone_lipschitz (ν a b : ℝ) :
    0 ≤ (max (-ν) (min a ν) - max (-ν) (min b ν)) * (a - b) ∧
    |max (-ν) (min a ν) - max (-ν) (min b ν)| ≤ |a - b| := by
  have hmono : ∀ u v : ℝ, u ≤ v → max (-ν) (min u ν) ≤ max (-ν) (min v ν) := fun u v huv ↦
    max_le_max_left (-ν) (min_le_min_right ν huv)
  have h1 : 0 ≤ (max (-ν) (min a ν) - max (-ν) (min b ν)) * (a - b) := by
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono a b hab)) (sub_nonpos.mpr hab)
    · exact mul_nonneg (sub_nonneg.mpr (hmono b a hba)) (sub_nonneg.mpr hba)
  have h2 : |max (-ν) (min a ν) - max (-ν) (min b ν)| ≤ |a - b| := by
    rw [abs_le]
    rcases le_total a b with hab | hba
    · have hle : max (-ν) (min a ν) ≤ max (-ν) (min b ν) := hmono a b hab
      have hdiff : max (-ν) (min b ν) - max (-ν) (min a ν) ≤ b - a := by
        simp only [max_def, min_def]
        split_ifs <;> linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      constructor <;> linarith
    · have hle : max (-ν) (min b ν) ≤ max (-ν) (min a ν) := hmono b a hba
      have hdiff : max (-ν) (min a ν) - max (-ν) (min b ν) ≤ a - b := by
        simp only [max_def, min_def]
        split_ifs <;> linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      constructor <;> linarith
  exact ⟨h1, h2⟩

/-- `huberClip ν` is a monotone operator on `EuclideanSpace ℝ (Fin d)`. -/
theorem isMonotoneOperator_huberClip {d : ℕ} (ν : ℝ) :
    IsMonotoneOperator (huberClip (d := d) ν) := by
  intro x y
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  change 0 ≤ (x i - y i) * (huberClip ν x i - huberClip ν y i)
  rw [mul_comm, huberClip_def, huberClip_def]
  exact (huberClip_coord_monotone_lipschitz ν (x i) (y i)).1

/-- `huberClip ν` is $1$-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_huberClip_sub_le {d : ℕ} (ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖huberClip ν x - huberClip ν y‖ ≤ ‖x - y‖ := by
  have hsq : ‖huberClip ν x - huberClip ν y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖huberClip ν x i - huberClip ν y i‖ ^ 2 ≤ ‖x i - y i‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, huberClip_def, huberClip_def]
    exact pow_le_pow_left₀ (abs_nonneg _) (huberClip_coord_monotone_lipschitz ν (x i) (y i)).2 2
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- The strongly-convex–strongly-concave Huber minimax saddle operator from Experiment 3
(`arxiv.tex`, lines 614–619) on the $L^2$ product space
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))`. -/
def huberSaddleOp {d : ℕ} (δ ν μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2
    ((1 - δ) • huberClip ν z.ofLp.1 + δ • z.ofLp.2 + μ • z.ofLp.1,
     -(δ • z.ofLp.1) + (1 - δ) • huberClip ν z.ofLp.2 + μ • z.ofLp.2)

/-- Definitional expansion of `huberSaddleOp`. -/
theorem huberSaddleOp_def {d : ℕ} (δ ν μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    huberSaddleOp δ ν μ z =
      WithLp.toLp 2
        ((1 - δ) • huberClip ν z.ofLp.1 + δ • z.ofLp.2 + μ • z.ofLp.1,
         -(δ • z.ofLp.1) + (1 - δ) • huberClip ν z.ofLp.2 + μ • z.ofLp.2) :=
  rfl

/-- Evaluation of `huberSaddleOp`. -/
@[simp, grind =]
theorem huberSaddleOp_apply {d : ℕ} (δ ν μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    huberSaddleOp δ ν μ z =
      WithLp.toLp 2
        ((1 - δ) • huberClip ν z.ofLp.1 + δ • z.ofLp.2 + μ • z.ofLp.1,
         -(δ • z.ofLp.1) + (1 - δ) • huberClip ν z.ofLp.2 + μ • z.ofLp.2) :=
  rfl

/-- The Huber minimax saddle operator is $\mu$-strongly monotone whenever $\delta \le 1$. -/
theorem isStronglyMonotoneOperator_huberSaddleOp {d : ℕ} {δ ν μ : ℝ} (hδ : δ ≤ 1) :
    IsStronglyMonotoneOperator μ (huberSaddleOp (d := d) δ ν μ) := by
  intro z w
  have hinner :
      ⟪huberSaddleOp δ ν μ z - huberSaddleOp δ ν μ w, z - w⟫_ℝ =
        (1 - δ) * ⟪huberClip ν z.ofLp.1 - huberClip ν w.ofLp.1, z.ofLp.1 - w.ofLp.1⟫_ℝ +
        (1 - δ) * ⟪huberClip ν z.ofLp.2 - huberClip ν w.ofLp.2, z.ofLp.2 - w.ofLp.2⟫_ℝ +
        μ * (‖z.ofLp.1 - w.ofLp.1‖ ^ 2 + ‖z.ofLp.2 - w.ofLp.2‖ ^ 2) := by
    rw [WithLp.prod_inner_apply]
    have h1 : (huberSaddleOp δ ν μ z - huberSaddleOp δ ν μ w).ofLp.1 =
        (1 - δ) • (huberClip ν z.ofLp.1 - huberClip ν w.ofLp.1) +
        δ • (z.ofLp.2 - w.ofLp.2) + μ • (z.ofLp.1 - w.ofLp.1) := by
      simp only [WithLp.ofLp_sub, huberSaddleOp_apply, Prod.fst_sub, smul_sub]
      abel
    have h2 : (huberSaddleOp δ ν μ z - huberSaddleOp δ ν μ w).ofLp.2 =
        -(δ • (z.ofLp.1 - w.ofLp.1)) +
        (1 - δ) • (huberClip ν z.ofLp.2 - huberClip ν w.ofLp.2) + μ • (z.ofLp.2 - w.ofLp.2) := by
      simp only [WithLp.ofLp_sub, huberSaddleOp_apply, Prod.snd_sub, smul_sub]
      abel
    rw [h1, h2]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, inner_add_left, inner_neg_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (z.ofLp.1 - w.ofLp.1) (z.ofLp.2 - w.ofLp.2)]
    ring
  have hnorm_sq : ‖z - w‖ ^ 2 = ‖z.ofLp.1 - w.ofLp.1‖ ^ 2 + ‖z.ofLp.2 - w.ofLp.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq]
  have hm1 : 0 ≤ ⟪huberClip ν z.ofLp.1 - huberClip ν w.ofLp.1, z.ofLp.1 - w.ofLp.1⟫_ℝ :=
    isMonotoneOperator_huberClip ν z.ofLp.1 w.ofLp.1
  have hm2 : 0 ≤ ⟪huberClip ν z.ofLp.2 - huberClip ν w.ofLp.2, z.ofLp.2 - w.ofLp.2⟫_ℝ :=
    isMonotoneOperator_huberClip ν z.ofLp.2 w.ofLp.2
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  rw [hinner, hnorm_sq]
  nlinarith

/-- The Huber minimax saddle operator is $(1 + \mu)$-Lipschitz whenever $0 \le \delta \le 1$ and
$\mu \ge 0$. -/
theorem lipschitz_huberSaddleOp {d : ℕ} {δ ν μ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hμ : 0 ≤ μ)
    (z w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ‖huberSaddleOp δ ν μ z - huberSaddleOp δ ν μ w‖ ≤ (1 + μ) * ‖z - w‖ := by
  let cVec : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 (huberClip ν z.ofLp.1 - huberClip ν w.ofLp.1,
      huberClip ν z.ofLp.2 - huberClip ν w.ofLp.2)
  let jVec : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 (z.ofLp.2 - w.ofLp.2, -(z.ofLp.1 - w.ofLp.1))
  have hdecomp : huberSaddleOp δ ν μ z - huberSaddleOp δ ν μ w =
      (1 - δ) • cVec + δ • jVec + μ • (z - w) := by
    apply WithLp.ofLp_injective
    ext i <;>
      simp [cVec, jVec, huberSaddleOp_apply, sub_eq_add_neg, smul_add] <;>
      ring
  have hc_norm : ‖cVec‖ ≤ ‖z - w‖ := by
    have hsq : ‖cVec‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp only [cVec, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
        real_inner_self_eq_norm_sq]
      exact add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (norm_huberClip_sub_le ν _ _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_huberClip_sub_le ν _ _) 2)
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  have hj_norm : ‖jVec‖ = ‖z - w‖ := by
    have hsq : ‖jVec‖ ^ 2 = ‖z - w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp only [jVec, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
        real_inner_self_eq_norm_sq, norm_neg]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  calc ‖huberSaddleOp δ ν μ z - huberSaddleOp δ ν μ w‖
      = ‖(1 - δ) • cVec + δ • jVec + μ • (z - w)‖ := by rw [hdecomp]
    _ ≤ ‖(1 - δ) • cVec + δ • jVec‖ + ‖μ • (z - w)‖ := norm_add_le _ _
    _ ≤ (‖(1 - δ) • cVec‖ + ‖δ • jVec‖) + ‖μ • (z - w)‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ = (1 - δ) * ‖cVec‖ + δ * ‖jVec‖ + μ * ‖z - w‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h1δ,
          Real.norm_of_nonneg hδ₀, Real.norm_of_nonneg hμ]
    _ ≤ (1 - δ) * ‖z - w‖ + δ * ‖z - w‖ + μ * ‖z - w‖ := by
        rw [hj_norm]
        nlinarith
    _ = (1 + μ) * ‖z - w‖ := by ring

/-- The Huber minimax saddle operator is $(\mu / (1 + \mu)^2)$-cocoercive whenever
$0 \le \delta \le 1$ and $\mu > 0$. -/
theorem isCocoercive_huberSaddleOp {d : ℕ} {δ ν μ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hμ : 0 < μ) :
    IsCocoercive (μ / (1 + μ) ^ 2) (huberSaddleOp (d := d) δ ν μ) :=
  isCocoercive_of_isStronglyMonotone_of_lipschitz hμ (by linarith)
    (isStronglyMonotoneOperator_huberSaddleOp hδ₁)
    (lipschitz_huberSaddleOp hδ₀ hδ₁ hμ.le)

end HuberSaddle

end Papers.arxiv_2608_12043
