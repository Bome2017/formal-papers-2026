module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Giordano, "Low-Thrust Trajectory
   Optimization with Quantum Computing and Sequential Convex Programming", arXiv:2609.00861,
   https://arxiv.org/abs/2609.00861v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Low-Thrust Trajectory Optimization: Core Definitions and Parameters

Foundational vector norms, state/control projections, mission and trust-region parameter
specifications, first-order hold (FOH) discretization matrices and defect operators, and the
Earth--Mars benchmark parameters for sequential convex programming (SCP) and QUBO-based low-thrust
trajectory optimization.

## Main declarations

- **Norms on `Fin n → ℝ`**: `l1Norm`, `l2NormSq`, `l2Norm`, `lInfNorm`, with `_def`/`@[simp]` APIs
  and norm comparisons (`l2Norm_le_l1Norm`, `l1Norm_le_sqrt_mul_l2Norm`, `lInfNorm_le_l2Norm`,
  `lInfNorm_le_l1Norm`, `l2Norm_le_sqrt_mul_lInfNorm`, `l1Norm_le_natCast_mul_lInfNorm`).
- **State/control coordinates**: `vecPos`, `vecPosEuclidean`, `vecVel`, `vecLogMass`,
  `stateOfComponents`, `controlGamma`, `controlAlpha`, `controlOfComponents`.
- **Specifications and FOH**: `TransferSpec`, `IsAdmissibleTransferSpec`, `initState`,
  `TrustRegionSpec`, `IsAdmissibleTrustRegionSpec`, `FOHMatrices`, `fohDefect`.
- **Benchmarks (Tables 1--2)**: `earthMarsTransferSpec`, `isAdmissibleTransferSpec_earthMars`,
  `paperTrustRegionSpec`, `isAdmissibleTrustRegionSpec_paper`.

## Source correspondence

Corresponds to Section 2.1 and Section 4 of
`main.tex` (arXiv:2609.00861v1):
- `\label{eq:EoM1}`--`\label{eq:u_cons}`, `\label{eq:Gamma_nl}`: `TransferSpec`,
  `IsAdmissibleTransferSpec`, `initState`, `vecPos`, `vecPosEuclidean`, `vecVel`, `vecLogMass`,
  `stateOfComponents`, `controlGamma`, `controlAlpha`, `controlOfComponents`.
- `\label{eq:J_con}`--`\label{eq:linear_cons}`, `\label{eq:JJ}`--`\label{eq:R}`:
  `l1Norm`, `l2NormSq`, `l2Norm`, `lInfNorm`, `TrustRegionSpec`, `IsAdmissibleTrustRegionSpec`.
- `\label{eq:FOH_def}`, `\label{eq:defects}`: `FOHMatrices`, `fohDefect`.
- `\label{tab:scenariodata}`, `\label{tab:SCPpar}`: `earthMarsTransferSpec`,
  `isAdmissibleTransferSpec_earthMars`, `paperTrustRegionSpec`,
  `isAdmissibleTrustRegionSpec_paper`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2609_00861

/-! ### 1. Finite-dimensional norms on `Fin n → ℝ` -/

section Norms

variable {n : ℕ}

/-- Coordinate $\ell_1$ norm $\|x\|_1 = \sum_{i=0}^{n-1} |x_i|$ on `Fin n → ℝ`. -/
noncomputable def l1Norm (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, |x i|
lemma l1Norm_def (x : Fin n → ℝ) : l1Norm x = ∑ i : Fin n, |x i| := rfl
/-- Nonnegativity of `l1Norm`. -/
lemma l1Norm_nonneg (x : Fin n → ℝ) : 0 ≤ l1Norm x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp, grind =] lemma l1Norm_zero : l1Norm (0 : Fin n → ℝ) = 0 := by simp [l1Norm_def]
@[simp, grind =] lemma l1Norm_neg (x : Fin n → ℝ) : l1Norm (-x) = l1Norm x := by simp [l1Norm_def]
@[simp, grind =] lemma l1Norm_smul (c : ℝ) (x : Fin n → ℝ) :
    l1Norm (c • x) = |c| * l1Norm x := by simp [l1Norm_def, abs_mul, Finset.mul_sum]
@[simp, grind =] lemma l1Norm_eq_zero_iff {x : Fin n → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp (h i (Finset.mem_univ i)), by rintro rfl i _; simp⟩
/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (x y : Fin n → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
/-- Every coordinate magnitude is bounded by the $\ell_1$ norm. -/
theorem abs_apply_le_l1Norm (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ l1Norm x :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
/-- Coordinate expansion of `l1Norm` on `Fin 2 → ℝ`. -/
lemma l1Norm_fin_two (x : Fin 2 → ℝ) : l1Norm x = |x 0| + |x 1| := by
  rw [l1Norm_def, Fin.sum_univ_two]

/-- Squared Euclidean norm $\|x\|_2^2 = \sum_{i=0}^{n-1} x_i^2$ on `Fin n → ℝ`. -/
noncomputable def l2NormSq (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i ^ 2
lemma l2NormSq_def (x : Fin n → ℝ) : l2NormSq x = ∑ i : Fin n, x i ^ 2 := rfl
/-- Nonnegativity of `l2NormSq`. -/
lemma l2NormSq_nonneg (x : Fin n → ℝ) : 0 ≤ l2NormSq x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp, grind =] lemma l2NormSq_zero : l2NormSq (0 : Fin n → ℝ) = 0 := by simp [l2NormSq_def]
@[simp, grind =] lemma l2NormSq_neg (x : Fin n → ℝ) : l2NormSq (-x) = l2NormSq x := by
  simp [l2NormSq_def]
@[simp, grind =] lemma l2NormSq_smul (c : ℝ) (x : Fin n → ℝ) :
    l2NormSq (c • x) = c ^ 2 * l2NormSq x := by simp [l2NormSq_def, mul_pow, Finset.mul_sum]
@[simp, grind =] lemma l2NormSq_eq_zero_iff {x : Fin n → ℝ} : l2NormSq x = 0 ↔ x = 0 := by
  rw [l2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun i ↦ ?_, by rintro rfl i _; simp⟩
  exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
/-- Identification of `l2NormSq x` with `dotProduct x x`. -/
lemma l2NormSq_eq_dotProduct (x : Fin n → ℝ) : l2NormSq x = dotProduct x x := by
  rw [l2NormSq_def, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ sq _
/-- Coordinate expansion of `l2NormSq` on `Fin 2 → ℝ`. -/
lemma l2NormSq_fin_two (x : Fin 2 → ℝ) : l2NormSq x = x 0 ^ 2 + x 1 ^ 2 := by
  rw [l2NormSq_def, Fin.sum_univ_two]

/-- Euclidean $\ell_2$ norm $\|x\|_2 = \sqrt{\|x\|_2^2}$ on `Fin n → ℝ`. -/
noncomputable def l2Norm (x : Fin n → ℝ) : ℝ := Real.sqrt (l2NormSq x)
lemma l2Norm_def (x : Fin n → ℝ) : l2Norm x = Real.sqrt (l2NormSq x) := rfl
/-- Nonnegativity of `l2Norm`. -/
lemma l2Norm_nonneg (x : Fin n → ℝ) : 0 ≤ l2Norm x := Real.sqrt_nonneg _
@[simp, grind =] lemma sq_l2Norm (x : Fin n → ℝ) : l2Norm x ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)
@[simp, grind =] lemma l2Norm_zero : l2Norm (0 : Fin n → ℝ) = 0 := by
  rw [l2Norm_def, l2NormSq_zero, Real.sqrt_zero]
@[simp, grind =] lemma l2Norm_neg (x : Fin n → ℝ) : l2Norm (-x) = l2Norm x := by
  rw [l2Norm_def, l2NormSq_neg, l2Norm_def]
@[simp, grind =] lemma l2Norm_smul (c : ℝ) (x : Fin n → ℝ) : l2Norm (c • x) = |c| * l2Norm x := by
  rw [l2Norm_def, l2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm_def]
@[simp, grind =] lemma l2Norm_eq_zero_iff {x : Fin n → ℝ} : l2Norm x = 0 ↔ x = 0 := by
  rw [l2Norm_def, Real.sqrt_eq_zero (l2NormSq_nonneg x), l2NormSq_eq_zero_iff]
/-- Identification of `l2Norm x` with the canonical norm on `EuclideanSpace ℝ (Fin n)`. -/
lemma l2Norm_eq_norm_toLp (x : Fin n → ℝ) :
    l2Norm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  refine (sq_eq_sq₀ (l2Norm_nonneg x) (norm_nonneg _)).mp ?_
  rw [sq_l2Norm, l2NormSq_def, EuclideanSpace.real_norm_sq_eq]
/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le (x y : Fin n → ℝ) : l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  rw [l2Norm_eq_norm_toLp, l2Norm_eq_norm_toLp, l2Norm_eq_norm_toLp]
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y)
/-- Every coordinate magnitude is bounded by the $\ell_2$ norm. -/
theorem abs_apply_le_l2Norm (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ l2Norm x := by
  rw [l2Norm_def, ← Real.sqrt_sq_eq_abs (x i)]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
/-- Cauchy--Schwarz inequality $|x \cdot y| \le \|x\|_2 \|y\|_2$ on `Fin n → ℝ`. -/
theorem abs_dotProduct_le_l2Norm_mul (x y : Fin n → ℝ) :
    |dotProduct x y| ≤ l2Norm x * l2Norm y := by
  rw [l2Norm_eq_norm_toLp, l2Norm_eq_norm_toLp]
  have hinner : dotProduct x y =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hinner]; exact abs_real_inner_le_norm _ _

/-- Coordinate $\ell_\infty$ norm $\|x\|_\infty = \max_i |x_i|$ on `Fin n → ℝ` (equal to `‖x‖`). -/
noncomputable def lInfNorm (x : Fin n → ℝ) : ℝ := ‖x‖
lemma lInfNorm_def (x : Fin n → ℝ) : lInfNorm x = ‖x‖ := rfl
/-- Nonnegativity of `lInfNorm`. -/
lemma lInfNorm_nonneg (x : Fin n → ℝ) : 0 ≤ lInfNorm x := norm_nonneg x
@[simp, grind =] lemma lInfNorm_zero : lInfNorm (0 : Fin n → ℝ) = 0 := by simp [lInfNorm_def]
@[simp, grind =] lemma lInfNorm_neg (x : Fin n → ℝ) : lInfNorm (-x) = lInfNorm x := by
  simp [lInfNorm_def]
@[simp, grind =] lemma lInfNorm_smul (c : ℝ) (x : Fin n → ℝ) :
    lInfNorm (c • x) = |c| * lInfNorm x := by
  rw [lInfNorm_def, norm_smul, Real.norm_eq_abs, lInfNorm_def]
@[simp, grind =] lemma lInfNorm_eq_zero_iff {x : Fin n → ℝ} : lInfNorm x = 0 ↔ x = 0 := by
  rw [lInfNorm_def, norm_eq_zero]
/-- Triangle inequality for `lInfNorm`. -/
theorem lInfNorm_add_le (x y : Fin n → ℝ) : lInfNorm (x + y) ≤ lInfNorm x + lInfNorm y :=
  norm_add_le x y
/-- Every coordinate magnitude is bounded by the $\ell_\infty$ norm. -/
theorem abs_apply_le_lInfNorm (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ lInfNorm x :=
  Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i
/-- Characterization of upper bounds on `lInfNorm`:
$\|x\|_\infty \le r \iff \forall i,\, |x_i| \le r$ (for $0 \le r$). -/
theorem lInfNorm_le_iff {x : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    lInfNorm x ≤ r ↔ ∀ i : Fin n, |x i| ≤ r := by
  rw [lInfNorm_def, pi_norm_le_iff_of_nonneg hr]; simp only [Real.norm_eq_abs]
/-- Coordinate expansion of `lInfNorm` on `Fin 2 → ℝ`. -/
lemma lInfNorm_fin_two (x : Fin 2 → ℝ) : lInfNorm x = max |x 0| |x 1| := by
  refine le_antisymm ?_ (max_le (abs_apply_le_lInfNorm x 0) (abs_apply_le_lInfNorm x 1))
  rw [lInfNorm_le_iff (le_trans (abs_nonneg _) (le_max_left _ _))]
  intro i; fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Norm comparison $\|x\|_2 \le \|x\|_1$ on `Fin n → ℝ`. -/
theorem l2Norm_le_l1Norm (x : Fin n → ℝ) : l2Norm x ≤ l1Norm x := by
  rw [l2Norm_def, Real.sqrt_le_left (l1Norm_nonneg x), l2NormSq_def, l1Norm_def,
    show ∑ i : Fin n, x i ^ 2 = ∑ i : Fin n, |x i| ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)
/-- Cauchy--Schwarz norm comparison $\|x\|_1 \le \sqrt{n}\,\|x\|_2$ on `Fin n → ℝ`. -/
theorem l1Norm_le_sqrt_mul_l2Norm (x : Fin n → ℝ) : l1Norm x ≤ Real.sqrt n * l2Norm x := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
  have h1 : (∑ _i : Fin n, (1 : ℝ) ^ 2) = n := by simp
  have h2 : (∑ i : Fin n, |x i| ^ 2) = l2NormSq x := by
    rw [l2NormSq_def]; exact Finset.sum_congr rfl fun _ _ ↦ sq_abs _
  simpa only [one_mul, ← l1Norm_def, h1, h2, ← l2Norm_def] using hcs
/-- Norm comparison $\|x\|_\infty \le \|x\|_2$ on `Fin n → ℝ`. -/
theorem lInfNorm_le_l2Norm (x : Fin n → ℝ) : lInfNorm x ≤ l2Norm x :=
  (lInfNorm_le_iff (l2Norm_nonneg x)).mpr (abs_apply_le_l2Norm x)
/-- Norm comparison $\|x\|_\infty \le \|x\|_1$ on `Fin n → ℝ`. -/
theorem lInfNorm_le_l1Norm (x : Fin n → ℝ) : lInfNorm x ≤ l1Norm x :=
  (lInfNorm_le_iff (l1Norm_nonneg x)).mpr (abs_apply_le_l1Norm x)
/-- Norm comparison $\|x\|_2 \le \sqrt{n}\,\|x\|_\infty$ on `Fin n → ℝ`. -/
theorem l2Norm_le_sqrt_mul_lInfNorm (x : Fin n → ℝ) :
    l2Norm x ≤ Real.sqrt n * lInfNorm x := by
  rw [l2Norm_def, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (lInfNorm_nonneg x), ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), l2NormSq_def]
  calc ∑ i : Fin n, x i ^ 2 ≤ ∑ _i : Fin n, lInfNorm x ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_lInfNorm x i) 2
    _ = (n : ℝ) * lInfNorm x ^ 2 := by simp
/-- Norm comparison $\|x\|_1 \le n\,\|x\|_\infty$ on `Fin n → ℝ`. -/
theorem l1Norm_le_natCast_mul_lInfNorm (x : Fin n → ℝ) :
    l1Norm x ≤ (n : ℝ) * lInfNorm x := by
  calc l1Norm x = ∑ i : Fin n, |x i| := rfl
    _ ≤ ∑ _i : Fin n, lInfNorm x := Finset.sum_le_sum fun i _ ↦ abs_apply_le_lInfNorm x i
    _ = (n : ℝ) * lInfNorm x := by simp

end Norms

/-! ### 2. State and control coordinate projections -/

section Projections

/-- Planar position projection $\mathbf{r} = [x_0, x_1]^T \in \mathbb{R}^2$ of `x : Fin 5 → ℝ`. -/
def vecPos (x : Fin 5 → ℝ) : Fin 2 → ℝ := ![x 0, x 1]
lemma vecPos_def (x : Fin 5 → ℝ) : vecPos x = ![x 0, x 1] := rfl
@[simp, grind =] lemma vecPos_zero (x : Fin 5 → ℝ) : vecPos x 0 = x 0 := rfl
@[simp, grind =] lemma vecPos_one (x : Fin 5 → ℝ) : vecPos x 1 = x 1 := rfl
@[simp, grind =] lemma vecPos_zero_vec : vecPos 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp, grind =] lemma vecPos_add (x y : Fin 5 → ℝ) : vecPos (x + y) = vecPos x + vecPos y := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma vecPos_sub (x y : Fin 5 → ℝ) : vecPos (x - y) = vecPos x - vecPos y := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma vecPos_smul (c : ℝ) (x : Fin 5 → ℝ) : vecPos (c • x) = c • vecPos x := by
  ext i; fin_cases i <;> rfl

/-- Planar position projection into `EuclideanSpace ℝ (Fin 2)`. -/
def vecPosEuclidean (x : Fin 5 → ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (vecPos x)
lemma vecPosEuclidean_def (x : Fin 5 → ℝ) : vecPosEuclidean x = WithLp.toLp 2 (vecPos x) := rfl
@[simp, grind =] lemma vecPosEuclidean_apply (x : Fin 5 → ℝ) (i : Fin 2) :
    vecPosEuclidean x i = vecPos x i := rfl
@[simp, grind =] lemma vecPosEuclidean_zero : vecPosEuclidean 0 = 0 := by
  ext i; simp [vecPosEuclidean_def]
@[simp, grind =] lemma vecPosEuclidean_add (x y : Fin 5 → ℝ) :
    vecPosEuclidean (x + y) = vecPosEuclidean x + vecPosEuclidean y := by
  ext i; simp [vecPosEuclidean_def]
@[simp, grind =] lemma vecPosEuclidean_sub (x y : Fin 5 → ℝ) :
    vecPosEuclidean (x - y) = vecPosEuclidean x - vecPosEuclidean y := by
  ext i; simp [vecPosEuclidean_def]
@[simp, grind =] lemma vecPosEuclidean_smul (c : ℝ) (x : Fin 5 → ℝ) :
    vecPosEuclidean (c • x) = c • vecPosEuclidean x := by ext i; simp [vecPosEuclidean_def]
@[simp, grind =] lemma norm_vecPosEuclidean (x : Fin 5 → ℝ) :
    ‖vecPosEuclidean x‖ = l2Norm (vecPos x) := by rw [vecPosEuclidean_def, l2Norm_eq_norm_toLp]
/-- Squared norm of `vecPosEuclidean x` equals `l2NormSq (vecPos x)`. -/
theorem norm_sq_vecPosEuclidean (x : Fin 5 → ℝ) :
    ‖vecPosEuclidean x‖ ^ 2 = l2NormSq (vecPos x) := by
  rw [norm_vecPosEuclidean, sq_l2Norm]
@[simp, grind =] lemma vecPosEuclidean_eq_zero_iff {x : Fin 5 → ℝ} :
    vecPosEuclidean x = 0 ↔ vecPos x = 0 := by
  rw [← norm_eq_zero, norm_vecPosEuclidean, l2Norm_eq_zero_iff]

/-- Planar velocity projection $\mathbf{v} = [x_2, x_3]^T \in \mathbb{R}^2$ of `x : Fin 5 → ℝ`. -/
def vecVel (x : Fin 5 → ℝ) : Fin 2 → ℝ := ![x 2, x 3]
lemma vecVel_def (x : Fin 5 → ℝ) : vecVel x = ![x 2, x 3] := rfl
@[simp, grind =] lemma vecVel_zero (x : Fin 5 → ℝ) : vecVel x 0 = x 2 := rfl
@[simp, grind =] lemma vecVel_one (x : Fin 5 → ℝ) : vecVel x 1 = x 3 := rfl
@[simp, grind =] lemma vecVel_zero_vec : vecVel 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp, grind =] lemma vecVel_add (x y : Fin 5 → ℝ) : vecVel (x + y) = vecVel x + vecVel y := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma vecVel_sub (x y : Fin 5 → ℝ) : vecVel (x - y) = vecVel x - vecVel y := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma vecVel_smul (c : ℝ) (x : Fin 5 → ℝ) : vecVel (c • x) = c • vecVel x := by
  ext i; fin_cases i <;> rfl

/-- Logarithmic mass coordinate $w = \ln(m) = x_4 \in \mathbb{R}$ of `x : Fin 5 → ℝ`. -/
def vecLogMass (x : Fin 5 → ℝ) : ℝ := x 4
lemma vecLogMass_def (x : Fin 5 → ℝ) : vecLogMass x = x 4 := rfl
@[simp, grind =] lemma vecLogMass_zero : vecLogMass 0 = 0 := rfl
@[simp, grind =] lemma vecLogMass_add (x y : Fin 5 → ℝ) :
    vecLogMass (x + y) = vecLogMass x + vecLogMass y := rfl
@[simp, grind =] lemma vecLogMass_sub (x y : Fin 5 → ℝ) :
    vecLogMass (x - y) = vecLogMass x - vecLogMass y := rfl
@[simp, grind =] lemma vecLogMass_smul (c : ℝ) (x : Fin 5 → ℝ) :
    vecLogMass (c • x) = c * vecLogMass x := rfl

/-- Assembles a state vector $\mathbf{x} = [\mathbf{r}^T, \mathbf{v}^T, w]^T \in \mathbb{R}^5$
from position `r`, velocity `v`, and log-mass `w`. -/
def stateOfComponents (r v : Fin 2 → ℝ) (w : ℝ) : Fin 5 → ℝ := ![r 0, r 1, v 0, v 1, w]
lemma stateOfComponents_def (r v : Fin 2 → ℝ) (w : ℝ) :
    stateOfComponents r v w = ![r 0, r 1, v 0, v 1, w] := rfl
@[simp, grind =] lemma stateOfComponents_zero (r v : Fin 2 → ℝ) (w : ℝ) :
    stateOfComponents r v w 0 = r 0 := rfl
@[simp, grind =] lemma stateOfComponents_one (r v : Fin 2 → ℝ) (w : ℝ) :
    stateOfComponents r v w 1 = r 1 := rfl
@[simp, grind =] lemma stateOfComponents_two (r v : Fin 2 → ℝ) (w : ℝ) :
    stateOfComponents r v w 2 = v 0 := rfl
@[simp, grind =] lemma stateOfComponents_three (r v : Fin 2 → ℝ) (w : ℝ) :
    stateOfComponents r v w 3 = v 1 := rfl
@[simp, grind =] lemma stateOfComponents_four (r v : Fin 2 → ℝ) (w : ℝ) :
    stateOfComponents r v w 4 = w := rfl
@[simp, grind =] lemma vecPos_stateOfComponents (r v : Fin 2 → ℝ) (w : ℝ) :
    vecPos (stateOfComponents r v w) = r := by ext i; fin_cases i <;> rfl
@[simp, grind =] lemma vecVel_stateOfComponents (r v : Fin 2 → ℝ) (w : ℝ) :
    vecVel (stateOfComponents r v w) = v := by ext i; fin_cases i <;> rfl
@[simp, grind =] lemma vecLogMass_stateOfComponents (r v : Fin 2 → ℝ) (w : ℝ) :
    vecLogMass (stateOfComponents r v w) = w := rfl
@[simp, grind =] lemma stateOfComponents_vecPos_vecVel_vecLogMass (x : Fin 5 → ℝ) :
    stateOfComponents (vecPos x) (vecVel x) (vecLogMass x) = x := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma stateOfComponents_zero_vec : stateOfComponents 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma stateOfComponents_add (r₁ r₂ v₁ v₂ : Fin 2 → ℝ) (w₁ w₂ : ℝ) :
    stateOfComponents (r₁ + r₂) (v₁ + v₂) (w₁ + w₂) =
      stateOfComponents r₁ v₁ w₁ + stateOfComponents r₂ v₂ w₂ := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma stateOfComponents_sub (r₁ r₂ v₁ v₂ : Fin 2 → ℝ) (w₁ w₂ : ℝ) :
    stateOfComponents (r₁ - r₂) (v₁ - v₂) (w₁ - w₂) =
      stateOfComponents r₁ v₁ w₁ - stateOfComponents r₂ v₂ w₂ := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma stateOfComponents_smul (c : ℝ) (r v : Fin 2 → ℝ) (w : ℝ) :
    c • stateOfComponents r v w = stateOfComponents (c • r) (c • v) (c * w) := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma stateOfComponents_eq_iff {r₁ r₂ v₁ v₂ : Fin 2 → ℝ} {w₁ w₂ : ℝ} :
    stateOfComponents r₁ v₁ w₁ = stateOfComponents r₂ v₂ w₂ ↔ r₁ = r₂ ∧ v₁ = v₂ ∧ w₁ = w₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg vecPos h, by simpa using congrArg vecVel h,
      by simpa using congrArg vecLogMass h⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
/-- Decomposition of `l1Norm` on `stateOfComponents`. -/
theorem l1Norm_stateOfComponents (r v : Fin 2 → ℝ) (w : ℝ) :
    l1Norm (stateOfComponents r v w) = l1Norm r + l1Norm v + |w| := by
  rw [l1Norm_def, Fin.sum_univ_five, l1Norm_fin_two, l1Norm_fin_two]; simp [add_assoc]
/-- Decomposition of `l2NormSq` on `stateOfComponents`. -/
theorem l2NormSq_stateOfComponents (r v : Fin 2 → ℝ) (w : ℝ) :
    l2NormSq (stateOfComponents r v w) = l2NormSq r + l2NormSq v + w ^ 2 := by
  rw [l2NormSq_def, Fin.sum_univ_five, l2NormSq_fin_two, l2NormSq_fin_two]; simp [add_assoc]

/-- Mass-normalized thrust magnitude $\Gamma = T / m = u_0$ of `u : Fin 2 → ℝ`. -/
def controlGamma (u : Fin 2 → ℝ) : ℝ := u 0
lemma controlGamma_def (u : Fin 2 → ℝ) : controlGamma u = u 0 := rfl
@[simp, grind =] lemma controlGamma_zero : controlGamma 0 = 0 := rfl
@[simp, grind =] lemma controlGamma_add (u v : Fin 2 → ℝ) :
    controlGamma (u + v) = controlGamma u + controlGamma v := rfl
@[simp, grind =] lemma controlGamma_sub (u v : Fin 2 → ℝ) :
    controlGamma (u - v) = controlGamma u - controlGamma v := rfl
@[simp, grind =] lemma controlGamma_smul (c : ℝ) (u : Fin 2 → ℝ) :
    controlGamma (c • u) = c * controlGamma u := rfl

/-- Thrust pointing angle $\alpha = u_1$ of `u : Fin 2 → ℝ`. -/
def controlAlpha (u : Fin 2 → ℝ) : ℝ := u 1
lemma controlAlpha_def (u : Fin 2 → ℝ) : controlAlpha u = u 1 := rfl
@[simp, grind =] lemma controlAlpha_zero : controlAlpha 0 = 0 := rfl
@[simp, grind =] lemma controlAlpha_add (u v : Fin 2 → ℝ) :
    controlAlpha (u + v) = controlAlpha u + controlAlpha v := rfl
@[simp, grind =] lemma controlAlpha_sub (u v : Fin 2 → ℝ) :
    controlAlpha (u - v) = controlAlpha u - controlAlpha v := rfl
@[simp, grind =] lemma controlAlpha_smul (c : ℝ) (u : Fin 2 → ℝ) :
    controlAlpha (c • u) = c * controlAlpha u := rfl

/-- Assembles a scaled control vector $\mathbf{u} = [\Gamma, \alpha]^T$ in `Fin 2 → ℝ`. -/
def controlOfComponents (gamma alpha : ℝ) : Fin 2 → ℝ := ![gamma, alpha]
lemma controlOfComponents_def (gamma alpha : ℝ) :
    controlOfComponents gamma alpha = ![gamma, alpha] := rfl
@[simp, grind =] lemma controlOfComponents_zero (gamma alpha : ℝ) :
    controlOfComponents gamma alpha 0 = gamma := rfl
@[simp, grind =] lemma controlOfComponents_one (gamma alpha : ℝ) :
    controlOfComponents gamma alpha 1 = alpha := rfl
@[simp, grind =] lemma controlGamma_controlOfComponents (gamma alpha : ℝ) :
    controlGamma (controlOfComponents gamma alpha) = gamma := rfl
@[simp, grind =] lemma controlAlpha_controlOfComponents (gamma alpha : ℝ) :
    controlAlpha (controlOfComponents gamma alpha) = alpha := rfl
@[simp, grind =] lemma controlOfComponents_controlGamma_controlAlpha (u : Fin 2 → ℝ) :
    controlOfComponents (controlGamma u) (controlAlpha u) = u := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma controlOfComponents_zero_vec : controlOfComponents 0 0 = 0 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma controlOfComponents_add (g₁ g₂ a₁ a₂ : ℝ) :
    controlOfComponents (g₁ + g₂) (a₁ + a₂) =
      controlOfComponents g₁ a₁ + controlOfComponents g₂ a₂ := by ext i; fin_cases i <;> rfl
@[simp, grind =] lemma controlOfComponents_sub (g₁ g₂ a₁ a₂ : ℝ) :
    controlOfComponents (g₁ - g₂) (a₁ - a₂) =
      controlOfComponents g₁ a₁ - controlOfComponents g₂ a₂ := by ext i; fin_cases i <;> rfl
@[simp, grind =] lemma controlOfComponents_smul (c gamma alpha : ℝ) :
    c • controlOfComponents gamma alpha = controlOfComponents (c * gamma) (c * alpha) := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] lemma controlOfComponents_eq_iff {g₁ g₂ a₁ a₂ : ℝ} :
    controlOfComponents g₁ a₁ = controlOfComponents g₂ a₂ ↔ g₁ = g₂ ∧ a₁ = a₂ :=
  ⟨fun h ↦ ⟨congrArg controlGamma h, congrArg controlAlpha h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

end Projections

/-! ### 3. Low-thrust transfer and trust-region specifications -/

section Specifications

/-- Specification of a planar heliocentric low-thrust transfer optimal control problem: physical
constants $(\mu, I_{\mathrm{sp}}, g_0, T_{\max})$, horizon $[t_0, t_f]$, boundary states
$(\mathbf{r}_0, \mathbf{v}_0, \mathbf{r}_f, \mathbf{v}_f)$, and initial spacecraft mass $m_0$. -/
@[ext]
structure TransferSpec where
  /-- Sun gravitational parameter $\mu$. -/
  mu : ℝ
  /-- Thruster specific impulse $I_{\mathrm{sp}}$. -/
  Isp : ℝ
  /-- Sea-level gravitational acceleration $g_0$. -/
  g0 : ℝ
  /-- Maximum available thrust $T_{\max}$. -/
  tMax : ℝ
  /-- Initial mission time $t_0$. -/
  t0 : ℝ
  /-- Final mission time $t_f$. -/
  tf : ℝ
  /-- Prescribed initial planar position $\mathbf{r}_0$. -/
  r0 : Fin 2 → ℝ
  /-- Prescribed initial planar velocity $\mathbf{v}_0$. -/
  v0 : Fin 2 → ℝ
  /-- Prescribed final planar position $\mathbf{r}_f$. -/
  rf : Fin 2 → ℝ
  /-- Prescribed final planar velocity $\mathbf{v}_f$. -/
  vf : Fin 2 → ℝ
  /-- Prescribed initial spacecraft mass $m_0$. -/
  m0 : ℝ

/-- Physical admissibility predicate for a `TransferSpec`, ensuring strict positivity of physical
constants and initial mass, $t_0 < t_f$, and nonzero boundary positions. -/
structure IsAdmissibleTransferSpec (spec : TransferSpec) : Prop where
  /-- Positivity of $\mu$. -/
  mu_pos : 0 < spec.mu
  /-- Positivity of $I_{\mathrm{sp}}$. -/
  isp_pos : 0 < spec.Isp
  /-- Positivity of $g_0$. -/
  g0_pos : 0 < spec.g0
  /-- Positivity of $T_{\max}$. -/
  tMax_pos : 0 < spec.tMax
  /-- Strict time-of-flight ordering $t_0 < t_f$. -/
  t0_lt_tf : spec.t0 < spec.tf
  /-- Positivity of the initial mass $m_0$ (guarding $\ln m_0$). -/
  m0_pos : 0 < spec.m0
  /-- Nonzero initial position $\mathbf{r}_0 \ne 0$. -/
  r0_ne_zero : spec.r0 ≠ 0
  /-- Nonzero final position $\mathbf{r}_f \ne 0$. -/
  rf_ne_zero : spec.rf ≠ 0

lemma isAdmissibleTransferSpec_def (spec : TransferSpec) :
    IsAdmissibleTransferSpec spec ↔
      0 < spec.mu ∧ 0 < spec.Isp ∧ 0 < spec.g0 ∧ 0 < spec.tMax ∧
        spec.t0 < spec.tf ∧ 0 < spec.m0 ∧ spec.r0 ≠ 0 ∧ spec.rf ≠ 0 := by
  constructor
  · intro h; exact ⟨h.mu_pos, h.isp_pos, h.g0_pos, h.tMax_pos, h.t0_lt_tf, h.m0_pos,
      h.r0_ne_zero, h.rf_ne_zero⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

@[simp, grind =] lemma isAdmissibleTransferSpec_iff {spec : TransferSpec} :
    IsAdmissibleTransferSpec spec ↔
      0 < spec.mu ∧ 0 < spec.Isp ∧ 0 < spec.g0 ∧ 0 < spec.tMax ∧
        spec.t0 < spec.tf ∧ 0 < spec.m0 ∧ spec.r0 ≠ 0 ∧ spec.rf ≠ 0 :=
  isAdmissibleTransferSpec_def spec

/-- Time of flight $t_f - t_0$ is strictly positive for any admissible `TransferSpec`. -/
theorem IsAdmissibleTransferSpec.timeOfFlight_pos {spec : TransferSpec}
    (h : IsAdmissibleTransferSpec spec) : 0 < spec.tf - spec.t0 := sub_pos.mpr h.t0_lt_tf
/-- Exhaust velocity $I_{\mathrm{sp}} g_0$ is strictly positive under admissibility. -/
theorem IsAdmissibleTransferSpec.isp_mul_g0_pos {spec : TransferSpec}
    (h : IsAdmissibleTransferSpec spec) : 0 < spec.Isp * spec.g0 := mul_pos h.isp_pos h.g0_pos
/-- Initial radial distance $\|\mathbf{r}_0\|_2$ is strictly positive under admissibility. -/
theorem IsAdmissibleTransferSpec.l2Norm_r0_pos {spec : TransferSpec}
    (h : IsAdmissibleTransferSpec spec) : 0 < l2Norm spec.r0 :=
  (l2Norm_nonneg spec.r0).lt_of_ne' (mt l2Norm_eq_zero_iff.mp h.r0_ne_zero)
/-- Final radial distance $\|\mathbf{r}_f\|_2$ is strictly positive under admissibility. -/
theorem IsAdmissibleTransferSpec.l2Norm_rf_pos {spec : TransferSpec}
    (h : IsAdmissibleTransferSpec spec) : 0 < l2Norm spec.rf :=
  (l2Norm_nonneg spec.rf).lt_of_ne' (mt l2Norm_eq_zero_iff.mp h.rf_ne_zero)

/-- Initial 5D state vector $\mathbf{x}_0 = [\mathbf{r}_0^T, \mathbf{v}_0^T, \ln m_0]^T$. -/
noncomputable def initState (spec : TransferSpec) : Fin 5 → ℝ :=
  stateOfComponents spec.r0 spec.v0 (Real.log spec.m0)
lemma initState_def (spec : TransferSpec) :
    initState spec = stateOfComponents spec.r0 spec.v0 (Real.log spec.m0) := rfl
@[simp, grind =] lemma vecPos_initState (spec : TransferSpec) :
    vecPos (initState spec) = spec.r0 := by simp [initState_def]
@[simp, grind =] lemma vecVel_initState (spec : TransferSpec) :
    vecVel (initState spec) = spec.v0 := by simp [initState_def]
@[simp, grind =] lemma vecLogMass_initState (spec : TransferSpec) :
    vecLogMass (initState spec) = Real.log spec.m0 := by simp [initState_def]
/-- Exponentiating the log-mass of `initState` recovers `spec.m0` under admissibility. -/
theorem IsAdmissibleTransferSpec.exp_vecLogMass_initState {spec : TransferSpec}
    (h : IsAdmissibleTransferSpec spec) : Real.exp (vecLogMass (initState spec)) = spec.m0 := by
  rw [vecLogMass_initState, Real.exp_log h.m0_pos]

/-- Algorithmic parameters for sequential convex programming (SCP): penalty weights
$(\kappa, \theta)$, control weight $\tau$, initial radius $R_0$, trust-region thresholds
$(r_0, r_1, r_2)$, scaling factors $(a, b)$, and tolerances $(\varepsilon_c, \varepsilon_w,
\varepsilon_x, \varepsilon_R)$. -/
@[ext]
structure TrustRegionSpec where
  /-- Virtual-control $\ell_1$-penalty weight $\kappa$. -/
  kappa : ℝ
  /-- Thrust-relaxation penalty weight $\theta$. -/
  theta : ℝ
  /-- Control trust-region scaling weight $\tau$. -/
  tau : ℝ
  /-- Initial trust-region radius $R_0$. -/
  R0 : ℝ
  /-- Step-acceptance lower ratio threshold $r_0$. -/
  r0 : ℝ
  /-- Contraction/unchanged threshold $r_1$. -/
  r1 : ℝ
  /-- Expansion threshold $r_2$. -/
  r2 : ℝ
  /-- Trust-region contraction factor $a > 1$. -/
  a : ℝ
  /-- Trust-region expansion factor $b > 1$. -/
  b : ℝ
  /-- Nonlinear constraint violation stopping tolerance $\varepsilon_c$. -/
  epsC : ℝ
  /-- Cost improvement stopping tolerance $\varepsilon_w$. -/
  epsW : ℝ
  /-- Iterate difference stopping tolerance $\varepsilon_x$. -/
  epsX : ℝ
  /-- Minimum trust-region radius stopping tolerance $\varepsilon_R$. -/
  epsR : ℝ

/-- Admissibility predicate for `TrustRegionSpec`: nonnegativity of $(\kappa, \theta)$, positivity
of $(\tau, R_0, \varepsilon_c, \varepsilon_w, \varepsilon_x, \varepsilon_R)$,
$0 < r_0 < r_1 < r_2 < 1$, and $1 < a, b$. -/
structure IsAdmissibleTrustRegionSpec (spec : TrustRegionSpec) : Prop where
  /-- Nonnegativity of $\kappa$. -/
  kappa_nonneg : 0 ≤ spec.kappa
  /-- Nonnegativity of $\theta$. -/
  theta_nonneg : 0 ≤ spec.theta
  /-- Strict positivity of $\tau$. -/
  tau_pos : 0 < spec.tau
  /-- Strict positivity of $R_0$. -/
  R0_pos : 0 < spec.R0
  /-- Strict positivity of $r_0$. -/
  r0_pos : 0 < spec.r0
  /-- Threshold ordering $r_0 < r_1$. -/
  r0_lt_r1 : spec.r0 < spec.r1
  /-- Threshold ordering $r_1 < r_2$. -/
  r1_lt_r2 : spec.r1 < spec.r2
  /-- Upper bound $r_2 < 1$. -/
  r2_lt_one : spec.r2 < 1
  /-- Contraction factor $a > 1$. -/
  one_lt_a : 1 < spec.a
  /-- Expansion factor $b > 1$. -/
  one_lt_b : 1 < spec.b
  /-- Positivity of $\varepsilon_c$. -/
  epsC_pos : 0 < spec.epsC
  /-- Positivity of $\varepsilon_w$. -/
  epsW_pos : 0 < spec.epsW
  /-- Positivity of $\varepsilon_x$. -/
  epsX_pos : 0 < spec.epsX
  /-- Positivity of $\varepsilon_R$. -/
  epsR_pos : 0 < spec.epsR

lemma isAdmissibleTrustRegionSpec_def (spec : TrustRegionSpec) :
    IsAdmissibleTrustRegionSpec spec ↔
      0 ≤ spec.kappa ∧ 0 ≤ spec.theta ∧ 0 < spec.tau ∧ 0 < spec.R0 ∧ 0 < spec.r0 ∧
        spec.r0 < spec.r1 ∧ spec.r1 < spec.r2 ∧ spec.r2 < 1 ∧ 1 < spec.a ∧ 1 < spec.b ∧
        0 < spec.epsC ∧ 0 < spec.epsW ∧ 0 < spec.epsX ∧ 0 < spec.epsR := by
  constructor
  · intro h; exact ⟨h.kappa_nonneg, h.theta_nonneg, h.tau_pos, h.R0_pos, h.r0_pos, h.r0_lt_r1,
      h.r1_lt_r2, h.r2_lt_one, h.one_lt_a, h.one_lt_b, h.epsC_pos, h.epsW_pos,
      h.epsX_pos, h.epsR_pos⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

@[simp, grind =] lemma isAdmissibleTrustRegionSpec_iff {spec : TrustRegionSpec} :
    IsAdmissibleTrustRegionSpec spec ↔
      0 ≤ spec.kappa ∧ 0 ≤ spec.theta ∧ 0 < spec.tau ∧ 0 < spec.R0 ∧ 0 < spec.r0 ∧
        spec.r0 < spec.r1 ∧ spec.r1 < spec.r2 ∧ spec.r2 < 1 ∧ 1 < spec.a ∧ 1 < spec.b ∧
        0 < spec.epsC ∧ 0 < spec.epsW ∧ 0 < spec.epsX ∧ 0 < spec.epsR :=
  isAdmissibleTrustRegionSpec_def spec

/-- Strict positivity of contraction factor $a$ for any admissible `TrustRegionSpec`. -/
theorem IsAdmissibleTrustRegionSpec.a_pos {spec : TrustRegionSpec}
    (h : IsAdmissibleTrustRegionSpec spec) : 0 < spec.a := zero_lt_one.trans h.one_lt_a
/-- Strict positivity of expansion factor $b$ for any admissible `TrustRegionSpec`. -/
theorem IsAdmissibleTrustRegionSpec.b_pos {spec : TrustRegionSpec}
    (h : IsAdmissibleTrustRegionSpec spec) : 0 < spec.b := zero_lt_one.trans h.one_lt_b

end Specifications

/-! ### 4. First-order hold (FOH) discretization matrices and defect operator -/

section FOHDiscretization

/-- First-order hold (FOH) discrete-time linearization matrices $(\hat{A}_k, \hat{B}_k^-,
\hat{B}_k^+, \mathbf{q}_k)$ for a single time segment $[t_k, t_{k+1}]$. -/
@[ext]
structure FOHMatrices where
  /-- Discrete state transition matrix $\hat{A}_k \in \mathbb{R}^{5 \times 5}$. -/
  Ahat : Matrix (Fin 5) (Fin 5) ℝ
  /-- Control input matrix $\hat{B}_k^- \in \mathbb{R}^{5 \times 2}$ weighting $\mathbf{u}_k$. -/
  BhatMinus : Matrix (Fin 5) (Fin 2) ℝ
  /-- Control input matrix $\hat{B}_k^+ \in \mathbb{R}^{5 \times 2}$ weighting
  $\mathbf{u}_{k+1}$. -/
  BhatPlus : Matrix (Fin 5) (Fin 2) ℝ
  /-- Affine residual vector $\mathbf{q}_k \in \mathbb{R}^5$. -/
  qVec : Fin 5 → ℝ

/-- First-order hold dynamical defect vector
$\Delta_k = \mathbf{x}_{k+1} - (\hat{A}_k \mathbf{x}_k + \hat{B}_k^- \mathbf{u}_k +
\hat{B}_k^+ \mathbf{u}_{k+1} + \mathbf{q}_k + \boldsymbol{\nu}_k) \in \mathbb{R}^5$. -/
def fohDefect (M : FOHMatrices) (xk xk1 : Fin 5 → ℝ) (uk uk1 : Fin 2 → ℝ)
    (nuk : Fin 5 → ℝ) : Fin 5 → ℝ :=
  xk1 - (M.Ahat *ᵥ xk + M.BhatMinus *ᵥ uk + M.BhatPlus *ᵥ uk1 + M.qVec + nuk)

lemma fohDefect_def (M : FOHMatrices) (xk xk1 : Fin 5 → ℝ) (uk uk1 : Fin 2 → ℝ)
    (nuk : Fin 5 → ℝ) :
    fohDefect M xk xk1 uk uk1 nuk =
      xk1 - (M.Ahat *ᵥ xk + M.BhatMinus *ᵥ uk + M.BhatPlus *ᵥ uk1 + M.qVec + nuk) := rfl

@[simp, grind =] lemma fohDefect_apply (M : FOHMatrices) (xk xk1 : Fin 5 → ℝ)
    (uk uk1 : Fin 2 → ℝ) (nuk : Fin 5 → ℝ) (i : Fin 5) :
    fohDefect M xk xk1 uk uk1 nuk i =
      xk1 i - ((M.Ahat *ᵥ xk) i + (M.BhatMinus *ᵥ uk) i +
        (M.BhatPlus *ᵥ uk1) i + M.qVec i + nuk i) := rfl

@[simp, grind =] lemma fohDefect_eq_zero_iff (M : FOHMatrices) (xk xk1 : Fin 5 → ℝ)
    (uk uk1 : Fin 2 → ℝ) (nuk : Fin 5 → ℝ) :
    fohDefect M xk xk1 uk uk1 nuk = 0 ↔
      xk1 = M.Ahat *ᵥ xk + M.BhatMinus *ᵥ uk + M.BhatPlus *ᵥ uk1 + M.qVec + nuk := by
  rw [fohDefect_def, sub_eq_zero]

/-- Subtracting the virtual control $\boldsymbol{\nu}_k$ from the zero-virtual-control defect
recovers `fohDefect`. -/
theorem fohDefect_sub_nuk (M : FOHMatrices) (xk xk1 : Fin 5 → ℝ) (uk uk1 : Fin 2 → ℝ)
    (nuk : Fin 5 → ℝ) : fohDefect M xk xk1 uk uk1 0 - nuk = fohDefect M xk xk1 uk uk1 nuk := by
  ext i; simp only [Pi.sub_apply, fohDefect_apply, Pi.zero_apply, add_zero]; ring

@[simp, grind =] lemma fohDefect_zero_matrices (xk xk1 : Fin 5 → ℝ) (uk uk1 : Fin 2 → ℝ)
    (nuk : Fin 5 → ℝ) : fohDefect ⟨0, 0, 0, 0⟩ xk xk1 uk uk1 nuk = xk1 - nuk := by
  ext i; simp

end FOHDiscretization

/-! ### 5. Earth--Mars test scenario and SCP parameter instantiations -/

section BenchmarkInstances

/-- Earth--Mars low-thrust transfer scenario parameters from Table 1 (in SI units: meters,
kilograms, seconds, and newtons), using standard solar gravitational parameter
$\mu = 1.3271244 \times 10^{20}\,\mathrm{m^3/s^2}$, sea-level gravity
$g_0 = 9.80665\,\mathrm{m/s^2}$, initial epoch $t_0 = 0$, and $t_f = 240\,\mathrm{days}$. -/
def earthMarsTransferSpec : TransferSpec where
  mu := 1.3271244e20
  Isp := 1500
  g0 := 9.80665
  tMax := 0.2
  t0 := 0
  tf := 240 * 86400
  r0 := ![1.496e11, 0]
  v0 := ![0, 29780]
  rf := ![-2.244e11, 0]
  vf := ![0, -24320]
  m0 := 250

/-- The Earth--Mars transfer benchmark `earthMarsTransferSpec` satisfies all admissibility
conditions in `IsAdmissibleTransferSpec`. -/
theorem isAdmissibleTransferSpec_earthMars : IsAdmissibleTransferSpec earthMarsTransferSpec := by
  simp only [isAdmissibleTransferSpec_iff, earthMarsTransferSpec, ne_eq, funext_iff, not_forall]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩

/-- Reference SCP trust-region parameters from Table 2, with thrust-relaxation penalty weight
$\theta = 0$ (matching the QUBO formulation where virtual buffer variables $\eta_k$ are omitted). -/
def paperTrustRegionSpec : TrustRegionSpec where
  kappa := 1000
  theta := 0
  tau := 100
  R0 := 2500
  r0 := 0.01
  r1 := 0.5
  r2 := 0.95
  a := 1.5
  b := 1.5
  epsC := 1e-10
  epsW := 1e-4
  epsX := 1e-8
  epsR := 1e-4

/-- The Table 2 SCP configuration `paperTrustRegionSpec` satisfies all admissibility conditions in
`IsAdmissibleTrustRegionSpec`. -/
theorem isAdmissibleTrustRegionSpec_paper : IsAdmissibleTrustRegionSpec paperTrustRegionSpec := by
  simp only [isAdmissibleTrustRegionSpec_iff, paperTrustRegionSpec]
  norm_num

end BenchmarkInstances

end Papers.arxiv_2609_00861
