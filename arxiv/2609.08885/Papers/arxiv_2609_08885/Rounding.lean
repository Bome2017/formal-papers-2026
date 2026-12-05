module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Matrix Discrepancy, Target Alive Counts, Face Restriction, and Euclidean Rounding

This module develops the coordinate-level rounding, fractional-face restriction/restoration,
target alive-count arithmetic, and matrix discrepancy infrastructure for `arXiv:2609.08885` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_08885.logPlus`: positive logarithm $\log_+ u = \max\{0, \log u\}$.
- `Papers.arxiv_2609_08885.targetAlive`: prescribed-depth target alive count
  $N_R(q) = \max\{\lceil q e^{-R} \rceil - 1, 8\}$, integer equivalence, depth-threshold inversion,
  and evaluation at $R = \log_+(q / 9)$.
- `Papers.arxiv_2609_08885.fractionalCoords`: Finset of coordinates of $x \in [-1, 1]^N$ with
  $|x_j| < 1$.
- `Papers.arxiv_2609_08885.matrixDiscrepancy`: combinatorial discrepancy
  $\mathrm{disc}(A) = \min_{\sigma \in \{-1, 1\}^N} \|A\sigma\|_\infty$, attainment, nonnegativity,
  empty-column evaluation, and equivalence with `Discrepancy.HasDiscrepancyAtMost`.
- `Papers.arxiv_2609_08885.roundOutside`: buffered frozen-coordinate rounding outside an alive
  set $V$, cube/fractional-count preservation, and the buffered discrepancy increment bound.
- `Papers.arxiv_2609_08885.faceMatrix`, `Papers.arxiv_2609_08885.facePoint`,
  `Papers.arxiv_2609_08885.minDistToBoundary`, `Papers.arxiv_2609_08885.restorePoint`:
  restriction to fractional coordinates, positive boundary margin $d_b > 0$, and sign-preserving
  column restoration.
- `Papers.arxiv_2609_08885.exists_signVector_euclidean_rounding`: deterministic inductive proof of
  the Euclidean completion lemma bounding $\|A(\sigma - y)\|_2$ and $\|A(\sigma - y)\|_\infty$ by
  $\sqrt{r}$, together with `two_mul_sqrt_two_eq_sqrt_eight`.

## Source correspondence

- `sections/introduction.tex`: `\label{eq:main}` (`logPlus`), `\label{eq:target}` (`targetAlive`),
  `\label{sec:introduction}` (`matrixDiscrepancy`), and alive-count bound
  (`\label{lem:danger-count}` in `sections/schedule.tex`).
- `sections/restrictions.tex`: fractional-column restriction (`faceMatrix`, `facePoint`) and
  restoration (`restorePoint`).
- `sections/trajectory.tex`: `\label{eq:common-mesh-bound}` (`minDistToBoundary`),
  `\label{eq:buffered-rounding}` (`roundOutside`, `norm_mulVec_roundOutside_sub_le`),
  `\label{lem:euclidean-rounding}` (`exists_signVector_euclidean_rounding`), and depth
  specialization `targetAlive_logPlus_div_nine`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_08885

/-! ### Section 1: Positive Logarithm and Prescribed-Depth Target Count -/

section TargetCount

/-- Positive part of the natural logarithm: $\log_+ u = \max\{0, \log u\}$. -/
noncomputable def logPlus (u : ℝ) : ℝ := max 0 (Real.log u)

/-- Explicit definitional formula for `logPlus`. -/
lemma logPlus_def (u : ℝ) : logPlus u = max 0 (Real.log u) := rfl

/-- `logPlus` is always nonnegative. -/
@[simp] lemma logPlus_nonneg (u : ℝ) : 0 ≤ logPlus u := le_max_left 0 (Real.log u)

/-- For $0 < u \le 1$, $\log_+ u = 0$. -/
lemma logPlus_of_le_one {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) : logPlus u = 0 :=
  max_eq_left (Real.log_nonpos hu.le hu1)

/-- For $u \ge 1$, $\log_+ u = \log u$. -/
lemma logPlus_of_one_le {u : ℝ} (hu : 1 ≤ u) : logPlus u = Real.log u :=
  max_eq_right (Real.log_nonneg hu)

/-- Evaluation of `logPlus` at $1$. -/
@[simp] lemma logPlus_one : logPlus 1 = 0 := by simp [logPlus]

/-- Evaluation of `logPlus` at $0$. -/
@[simp] lemma logPlus_zero : logPlus 0 = 0 := by simp [logPlus]

/-- The natural logarithm is bounded above by `logPlus`. -/
lemma log_le_logPlus (u : ℝ) : Real.log u ≤ logPlus u := le_max_right 0 (Real.log u)

/-- Monotonicity of `logPlus` on $(0, \infty)$. -/
lemma logPlus_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : logPlus u ≤ logPlus v :=
  max_le_max_left 0 (Real.log_le_log hu huv)

/-- Prescribed-depth target alive count $N_R(q) = \max\{\lceil q e^{-R} \rceil - 1, 8\}$. -/
noncomputable def targetAlive (R : ℝ) (q : ℕ) : ℕ :=
  max (⌈(q : ℝ) * Real.exp (-R)⌉₊ - 1) 8

/-- Explicit definitional formula for `targetAlive`. -/
lemma targetAlive_def (R : ℝ) (q : ℕ) :
    targetAlive R q = max (⌈(q : ℝ) * Real.exp (-R)⌉₊ - 1) 8 := rfl

/-- The target alive count is always at least $8$. -/
lemma eight_le_targetAlive (R : ℝ) (q : ℕ) : 8 ≤ targetAlive R q := le_max_right _ 8

/-- Exact integer equivalence for the target alive count:
$(N_R(q) : \mathbb{Z}) = \max\{\lceil q e^{-R} \rceil - 1, 8\}$. -/
lemma coe_targetAlive (R : ℝ) (q : ℕ) :
    (targetAlive R q : ℤ) = max (⌈(q : ℝ) * Real.exp (-R)⌉ - 1) 8 := by
  have hx : 0 ≤ (q : ℝ) * Real.exp (-R) := mul_nonneg (Nat.cast_nonneg q) (Real.exp_nonneg _)
  rw [targetAlive_def, Nat.cast_max, Nat.cast_ofNat]
  rcases Nat.eq_zero_or_pos ⌈(q : ℝ) * Real.exp (-R)⌉₊ with h0 | hpos
  · have hle : (q : ℝ) * Real.exp (-R) ≤ 0 := Nat.ceil_eq_zero.mp h0
    have hEq : (q : ℝ) * Real.exp (-R) = 0 := le_antisymm hle hx
    rw [h0, hEq, Int.ceil_zero]
    norm_num
  · rw [Nat.cast_sub hpos, Nat.cast_one, Int.natCast_ceil_eq_ceil hx]

/-- If $N_R(q) < h$, then $9 \le h$. -/
lemma nine_le_of_targetAlive_lt {R : ℝ} {q h : ℕ} (ht : targetAlive R q < h) : 9 ≤ h :=
  lt_of_le_of_lt (eight_le_targetAlive R q) ht

/-- If $N_R(q) < h$, then $\lceil q e^{-R} \rceil \le h$. -/
lemma ceil_le_of_targetAlive_lt {R : ℝ} {q h : ℕ} (ht : targetAlive R q < h) :
    ⌈(q : ℝ) * Real.exp (-R)⌉₊ ≤ h := by
  have hsub : ⌈(q : ℝ) * Real.exp (-R)⌉₊ - 1 < h :=
    lt_of_le_of_lt (le_max_left _ 8) ht
  omega

/-- If $1 \le q$ and $N_R(q) < h$, then $\log(q / h) \le R$. -/
lemma log_div_le_of_targetAlive_lt {R : ℝ} {q h : ℕ} (hq : 1 ≤ q)
    (ht : targetAlive R q < h) : Real.log ((q : ℝ) / (h : ℝ)) ≤ R := by
  have hh9 : 9 ≤ h := nine_le_of_targetAlive_lt ht
  have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hceil : (q : ℝ) * Real.exp (-R) ≤ (h : ℝ) := by
    have := ceil_le_of_targetAlive_lt ht
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hdiv : (q : ℝ) / (h : ℝ) ≤ Real.exp R := by
    rw [div_le_iff₀ hhpos, mul_comm, ← div_le_iff₀ (Real.exp_pos R)]
    simpa [div_eq_mul_inv, Real.exp_neg] using hceil
  calc
    Real.log ((q : ℝ) / (h : ℝ)) ≤ Real.log (Real.exp R) :=
      Real.log_le_log (div_pos hqpos hhpos) hdiv
    _ = R := Real.log_exp R

/-- If $h \le q$ and $N_R(q) < h$, then $9 \le h$, $1 \le q$, and $\log(q / h) \le R$. -/
lemma nine_le_and_log_le_of_targetAlive_lt {R : ℝ} {q h : ℕ} (hq : h ≤ q)
    (ht : targetAlive R q < h) :
    9 ≤ h ∧ 1 ≤ q ∧ Real.log ((q : ℝ) / (h : ℝ)) ≤ R := by
  have hh9 : 9 ≤ h := nine_le_of_targetAlive_lt ht
  have hq1 : 1 ≤ q := by omega
  exact ⟨hh9, hq1, log_div_le_of_targetAlive_lt hq1 ht⟩

/-- At depth $R = \log_+(q / 9)$ with $q \ge 9$, the target alive count equals $8$. -/
lemma targetAlive_logPlus_div_nine {q : ℕ} (hq : 9 ≤ q) :
    targetAlive (logPlus ((q : ℝ) / 9)) q = 8 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) / 9 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 9), one_mul]
    exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [targetAlive_def, logPlus_of_one_le hq1, Real.exp_neg,
    Real.exp_log (lt_of_lt_of_le zero_lt_one hq1)]
  have hprod : (q : ℝ) * ((q : ℝ) / 9)⁻¹ = (9 : ℝ) := by
    field_simp [hq0]
  have hceil : ⌈(9 : ℝ)⌉₊ = 9 := by
    exact_mod_cast (Nat.ceil_natCast 9 : ⌈((9 : ℕ) : ℝ)⌉₊ = 9)
  rw [hprod, hceil]
  norm_num

end TargetCount

/-! ### Section 2: Fractional Coordinates and Matrix Discrepancy -/

section FractionalAndDiscrepancy

/-- The finset of fractional coordinates $\{j \in N \mid |x_j| < 1\}$ of $x : N \to \mathbb{R}$. -/
noncomputable def fractionalCoords {N : Type*} [Fintype N] (x : N → ℝ) : Finset N := by
  classical exact Finset.univ.filter (fun j ↦ |x j| < 1)

/-- Explicit definitional formula for `fractionalCoords`. -/
lemma fractionalCoords_def {N : Type*} [Fintype N] (x : N → ℝ)
    [DecidablePred (fun j ↦ |x j| < 1)] :
    fractionalCoords x = Finset.univ.filter (fun j ↦ |x j| < 1) := by
  ext j; classical simp [fractionalCoords]

/-- Membership characterization of `fractionalCoords`. -/
@[simp, grind =] lemma mem_fractionalCoords_iff {N : Type*} [Fintype N] {x : N → ℝ} {j : N} :
    j ∈ fractionalCoords x ↔ |x j| < 1 := by
  classical simp [fractionalCoords]

/-- For $x \in [-1, 1]^N$, a coordinate lies outside `fractionalCoords x` iff $|x_j| = 1$. -/
lemma notMem_fractionalCoords_iff_of_mem_cube {N : Type*} [Fintype N] {x : N → ℝ}
    (hx : x ∈ Set.Icc (-1 : N → ℝ) 1) (j : N) :
    j ∉ fractionalCoords x ↔ |x j| = 1 := by
  have hle : |x j| ≤ 1 := abs_le.mpr ⟨(Set.mem_Icc.mp hx).1 j, (Set.mem_Icc.mp hx).2 j⟩
  rw [mem_fractionalCoords_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.ge⟩

/-- A point $x \in [-1, 1]^N$ with no fractional coordinates is a hypercube sign vector. -/
lemma isSignVector_of_fractionalCoords_eq_empty {N : Type*} [Fintype N] {x : N → ℝ}
    (hx : x ∈ Set.Icc (-1 : N → ℝ) 1) (hF : fractionalCoords x = ∅) :
    Discrepancy.IsSignVector x := by
  rw [Discrepancy.isSignVector_iff_abs_eq_one]
  intro j
  rw [← notMem_fractionalCoords_iff_of_mem_cube hx j, hF]
  exact Finset.notMem_empty j

/-- Every sign vector has no fractional coordinates. -/
lemma fractionalCoords_of_isSignVector {N : Type*} [Fintype N] {σ : N → ℝ}
    (hσ : Discrepancy.IsSignVector σ) : fractionalCoords σ = ∅ := by
  ext j
  simp [hσ.abs_eq_one j]

/-- All coordinates of the zero vector are fractional. -/
@[simp] lemma fractionalCoords_zero {N : Type*} [Fintype N] :
    fractionalCoords (0 : N → ℝ) = Finset.univ := by
  ext j
  simp

/-- The zero vector has `Fintype.card N` fractional coordinates. -/
lemma card_fractionalCoords_zero (N : Type*) [Fintype N] :
    (fractionalCoords (0 : N → ℝ)).card = Fintype.card N := by
  simp

/-- Combinatorial discrepancy of a real matrix:
$\mathrm{disc}(A) = \inf_{\sigma \in \{-1, 1\}^N} \|A\sigma\|_\infty$. -/
noncomputable def matrixDiscrepancy {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) : ℝ :=
  sInf (Set.range fun σ : Discrepancy.SignVec N ↦ ‖A *ᵥ σ.1‖)

/-- Explicit definitional formula for `matrixDiscrepancy`. -/
lemma matrixDiscrepancy_def {M N : Type*} [Fintype M] [Fintype N] (A : Matrix M N ℝ) :
    matrixDiscrepancy A = sInf (Set.range fun σ : Discrepancy.SignVec N ↦ ‖A *ᵥ σ.1‖) := rfl

private lemma bddBelow_range_matrixDiscrepancy {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) :
    BddBelow (Set.range fun σ : Discrepancy.SignVec N ↦ ‖A *ᵥ σ.1‖) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩

/-- Every sign vector upper-bounds `matrixDiscrepancy A` by $\|A\sigma\|_\infty$. -/
lemma matrixDiscrepancy_le_of_isSignVector {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) {σ : N → ℝ} (hσ : Discrepancy.IsSignVector σ) :
    matrixDiscrepancy A ≤ ‖A *ᵥ σ‖ :=
  csInf_le (bddBelow_range_matrixDiscrepancy A) ⟨⟨σ, hσ⟩, rfl⟩

/-- Exact attainment of `matrixDiscrepancy A` by a sign vector $\sigma \in \{-1, 1\}^N$. -/
theorem exists_isSignVector_norm_mulVec_eq_matrixDiscrepancy {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) :
    ∃ σ : N → ℝ, Discrepancy.IsSignVector σ ∧ ‖A *ᵥ σ‖ = matrixDiscrepancy A := by
  classical
  let _ : Fintype (Discrepancy.SignVec N) := Discrepancy.instFintypeSignVec N
  let _ : Nonempty (Discrepancy.SignVec N) := ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one N⟩⟩
  obtain ⟨σ₀, -, hmin⟩ :=
    Finset.univ.exists_min_image (fun σ : Discrepancy.SignVec N ↦ ‖A *ᵥ σ.1‖) Finset.univ_nonempty
  refine ⟨σ₀.1, σ₀.2, le_antisymm ?_ (matrixDiscrepancy_le_of_isSignVector A σ₀.2)⟩
  refine le_csInf ⟨‖A *ᵥ σ₀.1‖, ⟨σ₀, rfl⟩⟩ ?_
  rintro _ ⟨σ, rfl⟩
  exact hmin σ (Finset.mem_univ σ)

/-- Matrix discrepancy is always nonnegative. -/
lemma matrixDiscrepancy_nonneg {M N : Type*} [Fintype M] [Fintype N] (A : Matrix M N ℝ) :
    0 ≤ matrixDiscrepancy A := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, rfl⟩
  exact norm_nonneg _

/-- Characterization of `matrixDiscrepancy A ≤ C` via existence of a sign vector. -/
lemma matrixDiscrepancy_le_iff {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (C : ℝ) :
    matrixDiscrepancy A ≤ C ↔ ∃ σ : N → ℝ, Discrepancy.IsSignVector σ ∧ ‖A *ᵥ σ‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨σ, hσ, heq⟩ := exists_isSignVector_norm_mulVec_eq_matrixDiscrepancy A
    exact ⟨σ, hσ, heq ▸ h⟩
  · rintro ⟨σ, hσ, hnorm⟩
    exact (matrixDiscrepancy_le_of_isSignVector A hσ).trans hnorm

/-- A matrix with an empty column index type has discrepancy zero. -/
lemma matrixDiscrepancy_empty_cols {M N : Type*} [Fintype M] [Fintype N] [IsEmpty N]
    (A : Matrix M N ℝ) : matrixDiscrepancy A = 0 := by
  refine le_antisymm ?_ (matrixDiscrepancy_nonneg A)
  have h0 : A *ᵥ (fun _ : N ↦ (1 : ℝ)) = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  calc
    matrixDiscrepancy A ≤ ‖A *ᵥ (fun _ : N ↦ (1 : ℝ))‖ :=
      matrixDiscrepancy_le_of_isSignVector A (Discrepancy.isSignVector_const_one N)
    _ = 0 := by simp [h0]

/-- Equivalence between `matrixDiscrepancy A ≤ C` and `Discrepancy.HasDiscrepancyAtMost` on
columns of $A \in \mathbb{R}^{m \times n}$ when $C \ge 0$. -/
lemma matrixDiscrepancy_le_iff_hasDiscrepancyAtMost {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    matrixDiscrepancy A ≤ C ↔ Discrepancy.HasDiscrepancyAtMost (fun j i ↦ A i j) C := by
  rw [matrixDiscrepancy_le_iff, Discrepancy.hasDiscrepancyAtMost_iff]
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  rw [pi_norm_le_iff_of_nonneg hC]
  refine forall_congr' fun i ↦ ?_
  have hmul : (A *ᵥ σ) i = ∑ j : Fin n, σ j * A i j := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [Real.norm_eq_abs, hmul]

end FractionalAndDiscrepancy

/-! ### Section 3: Buffered Rounding and Fractional-Face Restriction/Restoration -/

section RoundingAndRestriction

/-- Entrywise bound $|A_{i,j}| \le 1$ when every column of $A$ has Euclidean norm at most $1$. -/
lemma abs_entry_le_one_of_col_sq_le_one {M N : Type*} [Fintype M]
    (A : Matrix M N ℝ) (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1) (i : M) (j : N) :
    |A i j| ≤ 1 := by
  have hsq : A i j ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun i' : M ↦ A i' j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans (hA j)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_one.mpr hsq

/-- Buffered frozen-coordinate rounding: coordinates in `V` are kept fixed, while coordinates
outside `V` are rounded to `1` if nonnegative and `-1` if negative. -/
noncomputable def roundOutside {J : Type*} (V : Finset J) (x : J → ℝ) (j : J) : ℝ := by
  classical exact if j ∈ V then x j else if 0 ≤ x j then 1 else -1

/-- Explicit definitional formula for `roundOutside`. -/
lemma roundOutside_def {J : Type*} (V : Finset J) (x : J → ℝ) (j : J)
    [Decidable (j ∈ V)] [Decidable (0 ≤ x j)] :
    roundOutside V x j = if j ∈ V then x j else if 0 ≤ x j then 1 else -1 := by
  dsimp only [roundOutside]
  split_ifs <;> rfl

/-- On alive coordinates $j \in V$, `roundOutside` leaves $x_j$ unchanged. -/
lemma roundOutside_apply_mem {J : Type*} {V : Finset J} (x : J → ℝ) {j : J} (hj : j ∈ V) :
    roundOutside V x j = x j := by
  dsimp only [roundOutside]
  split_ifs
  rfl

/-- Outside $V$, `roundOutside` sends nonnegative coordinates to $1$. -/
lemma roundOutside_apply_notMem_nonneg {J : Type*} {V : Finset J} {x : J → ℝ} {j : J}
    (hj : j ∉ V) (hx : 0 ≤ x j) : roundOutside V x j = 1 := by
  dsimp only [roundOutside]
  split_ifs
  rfl

/-- Outside $V$, `roundOutside` sends negative coordinates to $-1$. -/
lemma roundOutside_apply_notMem_neg {J : Type*} {V : Finset J} {x : J → ℝ} {j : J}
    (hj : j ∉ V) (hx : x j < 0) : roundOutside V x j = -1 := by
  dsimp only [roundOutside]
  split_ifs
  · linarith
  · rfl

/-- `roundOutside V x` stays in the unit hypercube $[-1, 1]^J$ whenever $x \in [-1, 1]^J$. -/
lemma roundOutside_mem_cube {J : Type*} (V : Finset J) {x : J → ℝ}
    (hx : x ∈ Set.Icc (-1 : J → ℝ) 1) :
    roundOutside V x ∈ Set.Icc (-1 : J → ℝ) 1 := by
  refine Set.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j ∈ V
    · rw [roundOutside_apply_mem x hj]; exact (Set.mem_Icc.mp hx).1 j
    · by_cases hx0 : 0 ≤ x j
      · rw [roundOutside_apply_notMem_nonneg hj hx0]; simp
      · rw [roundOutside_apply_notMem_neg hj (not_le.mp hx0)]; simp
  · by_cases hj : j ∈ V
    · rw [roundOutside_apply_mem x hj]; exact (Set.mem_Icc.mp hx).2 j
    · by_cases hx0 : 0 ≤ x j
      · rw [roundOutside_apply_notMem_nonneg hj hx0]; simp
      · rw [roundOutside_apply_notMem_neg hj (not_le.mp hx0)]; simp

/-- Every fractional coordinate of `roundOutside V x` lies in $V$. -/
lemma fractionalCoords_roundOutside_subset {J : Type*} [Fintype J] (V : Finset J) (x : J → ℝ) :
    fractionalCoords (roundOutside V x) ⊆ V := by
  intro j hj
  by_contra hjV
  rw [mem_fractionalCoords_iff] at hj
  by_cases hx0 : 0 ≤ x j
  · rw [roundOutside_apply_notMem_nonneg hjV hx0] at hj; norm_num at hj
  · rw [roundOutside_apply_notMem_neg hjV (not_le.mp hx0)] at hj; norm_num at hj

/-- `roundOutside V x` has at most $|V|$ fractional coordinates. -/
lemma card_fractionalCoords_roundOutside_le {J : Type*} [Fintype J] (V : Finset J) (x : J → ℝ) :
    (fractionalCoords (roundOutside V x)).card ≤ V.card :=
  Finset.card_le_card (fractionalCoords_roundOutside_subset V x)

/-- Each coordinate moves by at most $\gamma$ under `roundOutside V x` when every $j \notin V$
satisfies $1 - \gamma \le |x_j|$ and $\gamma \ge 0$. -/
lemma abs_roundOutside_sub_le {J : Type*} {V : Finset J} {x : J → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    (hV : ∀ j ∉ V, 1 - γ ≤ |x j|) (j : J) :
    |roundOutside V x j - x j| ≤ γ := by
  by_cases hj : j ∈ V
  · rw [roundOutside_apply_mem x hj, sub_self, abs_zero]
    exact hγ
  · have hxj : 1 - γ ≤ |x j| := hV j hj
    have hlo : -1 ≤ x j := (Set.mem_Icc.mp hx).1 j
    have hhi : x j ≤ 1 := (Set.mem_Icc.mp hx).2 j
    by_cases hx0 : 0 ≤ x j
    · rw [roundOutside_apply_notMem_nonneg hj hx0, abs_of_nonneg (sub_nonneg.mpr hhi)]
      rw [abs_of_nonneg hx0] at hxj
      linarith
    · have hxneg : x j < 0 := not_le.mp hx0
      rw [roundOutside_apply_notMem_neg hj hxneg]
      have hneg : -1 - x j ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      rw [abs_of_neg hxneg] at hxj
      linarith

/-- Buffered rounding discrepancy bound:
$\|A(\mathrm{roundOutside}_V(x) - b)\|_\infty \le \|A(x - b)\|_\infty + |J|\gamma$. -/
theorem norm_mulVec_roundOutside_sub_le {M J : Type*} [Fintype M] [Fintype J]
    (A : Matrix M J ℝ) (hA : ∀ j : J, ∑ i : M, A i j ^ 2 ≤ 1)
    (b x : J → ℝ) (V : Finset J) {γ : ℝ} (hγ : 0 ≤ γ)
    (hx : x ∈ Set.Icc (-1 : J → ℝ) 1) (hV : ∀ j ∉ V, 1 - γ ≤ |x j|) :
    ‖A *ᵥ (roundOutside V x - b)‖ ≤ ‖A *ᵥ (x - b)‖ + (Fintype.card J : ℝ) * γ := by
  have hsplit : roundOutside V x - b = (x - b) + (roundOutside V x - x) := by
    ext j; simp [Pi.sub_apply, Pi.add_apply]
  rw [hsplit, Matrix.mulVec_add]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hnonneg : 0 ≤ (Fintype.card J : ℝ) * γ := mul_nonneg (Nat.cast_nonneg _) hγ
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec]
  calc
    |∑ j : J, A i j * (roundOutside V x - x) j|
      ≤ ∑ j : J, |A i j * (roundOutside V x j - x j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : J, |A i j| * |roundOutside V x j - x j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ _j : J, 1 * γ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul
          (abs_entry_le_one_of_col_sq_le_one A hA i j)
          (abs_roundOutside_sub_le hγ hx hV j) (abs_nonneg _) zero_le_one
    _ = (Fintype.card J : ℝ) * γ := by simp

/-- Column restriction of a matrix $A : M \times N \to \mathbb{R}$ to a finset $F \subseteq N$. -/
def faceMatrix {M N : Type*} (A : Matrix M N ℝ) (F : Finset N) : Matrix M F ℝ :=
  fun i j ↦ A i j.1

/-- Explicit definitional formula for `faceMatrix`. -/
lemma faceMatrix_def {M N : Type*} (A : Matrix M N ℝ) (F : Finset N) :
    faceMatrix A F = fun i (j : F) ↦ A i j.1 := rfl

/-- Entry evaluation for `faceMatrix`. -/
@[simp, grind =] lemma faceMatrix_apply {M N : Type*} (A : Matrix M N ℝ) (F : Finset N)
    (i : M) (j : F) : faceMatrix A F i j = A i j.1 := rfl

/-- Column Euclidean norm bound is inherited by `faceMatrix A F`. -/
lemma faceMatrix_col_sq_le_one {M N : Type*} [Fintype M] (A : Matrix M N ℝ)
    (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1) (F : Finset N) (j : F) :
    ∑ i : M, (faceMatrix A F i j) ^ 2 ≤ 1 := hA j.1

/-- Restriction of a vector $b : N \to \mathbb{R}$ to a finset $F \subseteq N$. -/
def facePoint {N : Type*} (b : N → ℝ) (F : Finset N) : F → ℝ :=
  fun j ↦ b j.1

/-- Explicit definitional formula for `facePoint`. -/
lemma facePoint_def {N : Type*} (b : N → ℝ) (F : Finset N) :
    facePoint b F = fun (j : F) ↦ b j.1 := rfl

/-- Coordinate evaluation for `facePoint`. -/
@[simp, grind =] lemma facePoint_apply {N : Type*} (b : N → ℝ) (F : Finset N) (j : F) :
    facePoint b F j = b j.1 := rfl

/-- Hypercube membership is inherited by `facePoint b F`. -/
lemma facePoint_mem_cube {N : Type*} {b : N → ℝ} (hb : b ∈ Set.Icc (-1 : N → ℝ) 1) (F : Finset N) :
    facePoint b F ∈ Set.Icc (-1 : F → ℝ) 1 :=
  Set.mem_Icc.mpr ⟨fun j ↦ (Set.mem_Icc.mp hb).1 j.1, fun j ↦ (Set.mem_Icc.mp hb).2 j.1⟩

/-- Every coordinate of `facePoint b (fractionalCoords b)` has absolute value strictly below $1$. -/
lemma abs_facePoint_lt_one {N : Type*} [Fintype N] (b : N → ℝ) (j : fractionalCoords b) :
    |facePoint b (fractionalCoords b) j| < 1 := by
  simpa [facePoint] using mem_fractionalCoords_iff.mp j.2

/-- Minimum distance from coordinates of $x : \iota \to \mathbb{R}$ to $\{-1, 1\}$:
$d_x = \min_{j \in \iota} (1 - |x_j|)$. -/
noncomputable def minDistToBoundary {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 1 - |x j|)

/-- Explicit definitional formula for `minDistToBoundary`. -/
lemma minDistToBoundary_def {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    minDistToBoundary x = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 1 - |x j|) := rfl

/-- Pointwise upper bound on `minDistToBoundary x`. -/
lemma minDistToBoundary_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (j : ι) :
    minDistToBoundary x ≤ 1 - |x j| :=
  Finset.inf'_le (fun k ↦ 1 - |x k|) (Finset.mem_univ j)

/-- Characterization of lower bounds on `minDistToBoundary x`. -/
lemma le_minDistToBoundary_iff {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {c : ℝ} :
    c ≤ minDistToBoundary x ↔ ∀ j : ι, c ≤ 1 - |x j| := by
  rw [minDistToBoundary_def, Finset.le_inf'_iff]
  simp

/-- Characterization of strict lower bounds on `minDistToBoundary x`. -/
lemma lt_minDistToBoundary_iff {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {c : ℝ} :
    c < minDistToBoundary x ↔ ∀ j : ι, c < 1 - |x j| := by
  rw [minDistToBoundary_def, Finset.lt_inf'_iff]
  simp

/-- `minDistToBoundary x > 0` iff every coordinate satisfies $|x_j| < 1$. -/
lemma minDistToBoundary_pos_iff {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} :
    0 < minDistToBoundary x ↔ ∀ j : ι, |x j| < 1 := by
  simp [lt_minDistToBoundary_iff]

/-- Expression of `minDistToBoundary (facePoint b F)` as an infimum over the finset `F`. -/
lemma minDistToBoundary_eq_inf' {N : Type*} (F : Finset N) (hF : F.Nonempty) (b : N → ℝ)
    [Nonempty F] :
    minDistToBoundary (facePoint b F) = F.inf' hF (fun j ↦ 1 - |b j|) := by
  rw [minDistToBoundary_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro j hj
    exact Finset.inf'_le (fun k : F ↦ 1 - |facePoint b F k|) (Finset.mem_univ ⟨j, hj⟩)
  · rw [Finset.le_inf'_iff]
    intro j _
    exact Finset.inf'_le (fun k ↦ 1 - |b k|) j.2

/-- When `fractionalCoords b` is nonempty, `minDistToBoundary (facePoint b (fractionalCoords b))`
is strictly positive ($d_b > 0$). -/
lemma minDistToBoundary_facePoint_pos {N : Type*} [Fintype N] (b : N → ℝ)
    [Nonempty (fractionalCoords b)] :
    0 < minDistToBoundary (facePoint b (fractionalCoords b)) :=
  minDistToBoundary_pos_iff.mpr (abs_facePoint_lt_one b)

/-- Positivity of the finset-infimum form of $d_b$ whenever `fractionalCoords b` is nonempty. -/
lemma inf'_one_sub_abs_facePoint_pos {N : Type*} [Fintype N] (b : N → ℝ)
    (hF : (fractionalCoords b).Nonempty) :
    0 < (fractionalCoords b).inf' hF (fun j ↦ 1 - |b j|) := by
  have : Nonempty (fractionalCoords b) := hF.to_subtype
  rw [← minDistToBoundary_eq_inf' (fractionalCoords b) hF b]
  exact minDistToBoundary_facePoint_pos b

/-- Restore a point $y_F : F \to \mathbb{R}$ from a restricted face back to $N \to \mathbb{R}$,
keeping $b_j$ unchanged on coordinates $j \notin F$. -/
noncomputable def restorePoint {N : Type*} (F : Finset N) (b : N → ℝ) (yF : F → ℝ)
    (j : N) : ℝ := by
  classical exact if hj : j ∈ F then yF ⟨j, hj⟩ else b j

/-- Explicit definitional formula for `restorePoint`. -/
lemma restorePoint_def {N : Type*} (F : Finset N) (b : N → ℝ) (yF : F → ℝ) (j : N)
    [Decidable (j ∈ F)] :
    restorePoint F b yF j = if hj : j ∈ F then yF ⟨j, hj⟩ else b j := by
  dsimp only [restorePoint]
  split_ifs <;> rfl

/-- On $j \in F$, `restorePoint F b yF` agrees with `yF`. -/
lemma restorePoint_apply_mem {N : Type*} (F : Finset N) (b : N → ℝ) (yF : F → ℝ) {j : N}
    (hj : j ∈ F) : restorePoint F b yF j = yF ⟨j, hj⟩ := by
  dsimp only [restorePoint]
  split_ifs
  rfl

/-- Outside $F$, `restorePoint F b yF` agrees with $b$. -/
lemma restorePoint_apply_notMem {N : Type*} (F : Finset N) (b : N → ℝ) (yF : F → ℝ) {j : N}
    (hj : j ∉ F) : restorePoint F b yF j = b j := by
  dsimp only [restorePoint]
  split_ifs
  rfl

/-- `restorePoint F b yF` lies in $[-1, 1]^N$ whenever $b \in [-1, 1]^N$ and $y_F \in [-1, 1]^F$. -/
lemma restorePoint_mem_cube {N : Type*} (F : Finset N) {b : N → ℝ}
    (hb : b ∈ Set.Icc (-1 : N → ℝ) 1) {yF : F → ℝ} (hyF : yF ∈ Set.Icc (-1 : F → ℝ) 1) :
    restorePoint F b yF ∈ Set.Icc (-1 : N → ℝ) 1 := by
  refine Set.mem_Icc.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j ∈ F
    · rw [restorePoint_apply_mem F b yF hj]; exact (Set.mem_Icc.mp hyF).1 ⟨j, hj⟩
    · rw [restorePoint_apply_notMem F b yF hj]; exact (Set.mem_Icc.mp hb).1 j
  · by_cases hj : j ∈ F
    · rw [restorePoint_apply_mem F b yF hj]; exact (Set.mem_Icc.mp hyF).2 ⟨j, hj⟩
    · rw [restorePoint_apply_notMem F b yF hj]; exact (Set.mem_Icc.mp hb).2 j

/-- Restoring from `F = fractionalCoords b` preserves every coordinate with $|b_j| = 1$. -/
lemma restorePoint_eq_of_abs_eq_one {N : Type*} [Fintype N] (b : N → ℝ)
    (yF : fractionalCoords b → ℝ) {j : N} (hj : |b j| = 1) :
    restorePoint (fractionalCoords b) b yF j = b j := by
  refine restorePoint_apply_notMem (fractionalCoords b) b yF ?_
  rw [mem_fractionalCoords_iff, hj]
  exact lt_irrefl 1

/-- Restoring from `fractionalCoords b` preserves the number of fractional coordinates. -/
lemma card_fractionalCoords_restorePoint {N : Type*} [Fintype N] (b : N → ℝ)
    (yF : fractionalCoords b → ℝ) :
    (fractionalCoords (restorePoint (fractionalCoords b) b yF)).card =
      (fractionalCoords yF).card := by
  symm
  refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
  · intro j hj
    rw [mem_fractionalCoords_iff] at hj ⊢
    simpa [restorePoint_apply_mem (fractionalCoords b) b yF j.2] using hj
  · intro j₁ _ j₂ _ h
    exact Subtype.ext h
  · intro k hk
    rw [mem_fractionalCoords_iff] at hk
    have hkF : k ∈ fractionalCoords b := by
      by_contra hnot
      rw [restorePoint_apply_notMem (fractionalCoords b) b yF hnot] at hk
      exact hnot (mem_fractionalCoords_iff.mpr hk)
    refine ⟨⟨k, hkF⟩, ?_, rfl⟩
    rw [mem_fractionalCoords_iff]
    simpa [restorePoint_apply_mem (fractionalCoords b) b yF hkF] using hk

/-- Matrix-vector increment invariance under fractional-face restriction and restoration:
$A(\mathrm{restorePoint}_F(b, y_F) - b) = (A|_F)(y_F - b|_F)$. -/
lemma mulVec_restorePoint_sub {M N : Type*} [Fintype N] (A : Matrix M N ℝ)
    (F : Finset N) (b : N → ℝ) (yF : F → ℝ) :
    A *ᵥ (restorePoint F b yF - b) = faceMatrix A F *ᵥ (yF - facePoint b F) := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  have hsum :
      (∑ j : N, A i j * (restorePoint F b yF j - b j)) =
        ∑ j ∈ F, A i j * (restorePoint F b yF j - b j) := by
    rw [← Finset.sum_subset (Finset.subset_univ F)]
    intro j _ hj
    simp [restorePoint_apply_notMem F b yF hj]
  rw [hsum, ← Finset.sum_coe_sort F (fun j ↦ A i j * (restorePoint F b yF j - b j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [faceMatrix_apply, facePoint_apply, restorePoint_apply_mem F b yF j.2]

/-- Supremum-norm invariance of the discrepancy increment under restoration. -/
lemma norm_mulVec_restorePoint_sub {M N : Type*} [Fintype M] [Fintype N] (A : Matrix M N ℝ)
    (F : Finset N) (b : N → ℝ) (yF : F → ℝ) :
    ‖A *ᵥ (restorePoint F b yF - b)‖ = ‖faceMatrix A F *ᵥ (yF - facePoint b F)‖ := by
  rw [mulVec_restorePoint_sub]

/-- Euclidean-norm invariance of the discrepancy increment under restoration. -/
lemma norm_toLp_mulVec_restorePoint_sub {M N : Type*} [Fintype M] [Fintype N] (A : Matrix M N ℝ)
    (F : Finset N) (b : N → ℝ) (yF : F → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ (restorePoint F b yF - b))‖ =
      ‖WithLp.toLp 2 (faceMatrix A F *ᵥ (yF - facePoint b F))‖ := by
  rw [mulVec_restorePoint_sub]

end RoundingAndRestriction

/-! ### Section 4: Euclidean Completion -/

section EuclideanCompletion

private lemma euclidean_rounding_step_identity (p_y w a : ℝ) :
    ((1 + p_y) / 2) * (w + (1 - p_y) * a) ^ 2 + ((1 - p_y) / 2) * (w + (-1 - p_y) * a) ^ 2 =
      w ^ 2 + (1 - p_y ^ 2) * a ^ 2 := by
  ring

private lemma mulVec_update_sub {M N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix M N ℝ) (z y : N → ℝ) (j₀ : N) (c : ℝ) (hz : z j₀ = y j₀) (i : M) :
    (A *ᵥ (Function.update z j₀ c - y)) i = (A *ᵥ (z - y)) i + (c - y j₀) * A i j₀ := by
  have hdiff :
      (∑ j : N, A i j * (Function.update z j₀ c j - y j)) - ∑ j : N, A i j * (z j - y j) =
        (c - y j₀) * A i j₀ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
    · simp only [Function.update_self, hz]; ring
    · intro j _ hne
      simp [Function.update_of_ne hne]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply] at hdiff ⊢
  linarith

private lemma exists_partial_euclidean_rounding {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (y : N → ℝ) (hy : y ∈ Set.Icc (-1 : N → ℝ) 1) (T : Finset N) :
    ∃ z : N → ℝ,
      (∀ j ∈ T, z j = 1 ∨ z j = -1) ∧
      (∀ j ∉ T, z j = y j) ∧
      ∑ i : M, ((A *ᵥ (z - y)) i) ^ 2 ≤ ∑ j ∈ T, (1 - y j ^ 2) * ∑ i : M, A i j ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨y, by simp, fun _ _ ↦ rfl, by simp⟩
  | @insert j₀ T' hj₀ ih =>
    obtain ⟨z, hzT', hznot, hbound⟩ := ih
    have hzj₀ : z j₀ = y j₀ := hznot j₀ hj₀
    have hyj₀_lo : -1 ≤ y j₀ := (Set.mem_Icc.mp hy).1 j₀
    have hyj₀_hi : y j₀ ≤ 1 := (Set.mem_Icc.mp hy).2 j₀
    let zPlus : N → ℝ := Function.update z j₀ 1
    let zMinus : N → ℝ := Function.update z j₀ (-1)
    let w : M → ℝ := A *ᵥ (z - y)
    have hwPlus : ∀ i : M, (A *ᵥ (zPlus - y)) i = w i + (1 - y j₀) * A i j₀ :=
      mulVec_update_sub A z y j₀ 1 hzj₀
    have hwMinus : ∀ i : M, (A *ᵥ (zMinus - y)) i = w i + (-1 - y j₀) * A i j₀ :=
      mulVec_update_sub A z y j₀ (-1) hzj₀
    let p : ℝ := (1 + y j₀) / 2
    let q : ℝ := (1 - y j₀) / 2
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith
    have hq0 : 0 ≤ q := by dsimp only [q]; linarith
    have hpq : p + q = 1 := by dsimp only [p, q]; ring
    let SPlus : ℝ := ∑ i : M, ((A *ᵥ (zPlus - y)) i) ^ 2
    let SMinus : ℝ := ∑ i : M, ((A *ᵥ (zMinus - y)) i) ^ 2
    have havg :
        p * SPlus + q * SMinus =
          (∑ i : M, w i ^ 2) + (1 - y j₀ ^ 2) * ∑ i : M, A i j₀ ^ 2 := by
      simp only [SPlus, SMinus, hwPlus, hwMinus]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      trans ∑ i : M, (w i ^ 2 + (1 - y j₀ ^ 2) * A i j₀ ^ 2)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact euclidean_rounding_step_identity (y j₀) (w i) (A i j₀)
      · rw [Finset.sum_add_distrib, Finset.mul_sum]
    let B : ℝ := ∑ j ∈ insert j₀ T', (1 - y j ^ 2) * ∑ i : M, A i j ^ 2
    have havg_le : p * SPlus + q * SMinus ≤ B := by
      rw [havg]
      have hB : B = (1 - y j₀ ^ 2) * (∑ i : M, A i j₀ ^ 2) +
          ∑ j ∈ T', (1 - y j ^ 2) * ∑ i : M, A i j ^ 2 := Finset.sum_insert hj₀
      linarith
    have hbranch : SPlus ≤ B ∨ SMinus ≤ B := by
      by_contra hnot
      push Not at hnot
      have hgt : B < p * SPlus + q * SMinus := by
        calc
          B = p * B + q * B := by rw [← add_mul, hpq, one_mul]
          _ < p * SPlus + q * SMinus := by
            rcases eq_or_lt_of_le hp0 with hpzero | hppos
            · have hqpos : 0 < q := by linarith
              rw [← hpzero, zero_mul, zero_mul, zero_add, zero_add]
              exact mul_lt_mul_of_pos_left hnot.2 hqpos
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hnot.1 hppos)
                (mul_le_mul_of_nonneg_left hnot.2.le hq0)
      linarith
    rcases hbranch with hle | hle
    · refine ⟨zPlus, fun j hj ↦ ?_, fun j hj ↦ ?_, hle⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjT'
        · exact Or.inl (by simp [zPlus])
        · have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjT')
          simpa [zPlus, Function.update_of_ne hne] using hzT' j hjT'
      · have hne : j ≠ j₀ := fun h ↦ hj (h ▸ Finset.mem_insert_self j₀ T')
        have hjT' : j ∉ T' := fun h ↦ hj (Finset.mem_insert_of_mem h)
        simpa [zPlus, Function.update_of_ne hne] using hznot j hjT'
    · refine ⟨zMinus, fun j hj ↦ ?_, fun j hj ↦ ?_, hle⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjT'
        · exact Or.inr (by simp [zMinus])
        · have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjT')
          simpa [zMinus, Function.update_of_ne hne] using hzT' j hjT'
      · have hne : j ≠ j₀ := fun h ↦ hj (h ▸ Finset.mem_insert_self j₀ T')
        have hjT' : j ∉ T' := fun h ↦ hj (Finset.mem_insert_of_mem h)
        simpa [zMinus, Function.update_of_ne hne] using hznot j hjT'

/-- Exact identity $\sqrt{8} = 2\sqrt{2}$. -/
lemma two_mul_sqrt_two_eq_sqrt_eight : √(8 : ℝ) = 2 * √2 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ 2 * 2 := by norm_num
  rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Euclidean completion: given $A \in \mathbb{R}^{M \times N}$ with column $\ell_2$ norms at
most $1$ and $y \in [-1, 1]^N$ having at most $r$ fractional coordinates, there exists a sign
vector $\sigma \in \{-1, 1\}^N$ agreeing with $y$ wherever $|y_j| = 1$ such that
$\|A(\sigma - y)\|_2 \le \sqrt{r}$ and $\|A(\sigma - y)\|_\infty \le \sqrt{r}$. -/
theorem exists_signVector_euclidean_rounding {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1)
    (y : N → ℝ) (hy : y ∈ Set.Icc (-1 : N → ℝ) 1) {r : ℕ}
    (hr : (fractionalCoords y).card ≤ r) :
    ∃ σ : N → ℝ,
      Discrepancy.IsSignVector σ ∧
      (∀ j : N, |y j| = 1 → σ j = y j) ∧
      ‖WithLp.toLp 2 (A *ᵥ (σ - y))‖ ≤ √(r : ℝ) ∧
      ‖A *ᵥ (σ - y)‖ ≤ √(r : ℝ) := by
  obtain ⟨σ, hσF, hσnot, hsum⟩ := exists_partial_euclidean_rounding A y hy (fractionalCoords y)
  have hσSign : Discrepancy.IsSignVector σ := by
    intro j
    by_cases hj : j ∈ fractionalCoords y
    · exact hσF j hj
    · rw [hσnot j hj]
      exact (abs_eq zero_le_one).mp ((notMem_fractionalCoords_iff_of_mem_cube hy j).mp hj)
  have hfixed : ∀ j : N, |y j| = 1 → σ j = y j := by
    intro j hj
    refine hσnot j ?_
    rw [mem_fractionalCoords_iff, hj]
    exact lt_irrefl 1
  have hsum_le_card : ∑ i : M, ((A *ᵥ (σ - y)) i) ^ 2 ≤ ((fractionalCoords y).card : ℝ) := by
    refine hsum.trans ?_
    calc
      ∑ j ∈ fractionalCoords y, (1 - y j ^ 2) * ∑ i : M, A i j ^ 2
        ≤ ∑ _j ∈ fractionalCoords y, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hy1 : 1 - y j ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
            have hA0 : 0 ≤ ∑ i : M, A i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            calc
              (1 - y j ^ 2) * ∑ i : M, A i j ^ 2 ≤ 1 * ∑ i : M, A i j ^ 2 :=
                mul_le_mul_of_nonneg_right hy1 hA0
              _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hA j) zero_le_one
              _ = 1 := one_mul 1
      _ = ((fractionalCoords y).card : ℝ) := by simp
  have hsum_le_r : ∑ i : M, ((A *ᵥ (σ - y)) i) ^ 2 ≤ (r : ℝ) :=
    hsum_le_card.trans (by exact_mod_cast hr)
  have hl2 : ‖WithLp.toLp 2 (A *ᵥ (σ - y))‖ ≤ √(r : ℝ) := by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    simpa [Real.norm_eq_abs, sq_abs] using hsum_le_r
  exact ⟨σ, hσSign, hfixed, hl2, (Discrepancy.norm_le_norm_toLp_two _).trans hl2⟩

/-- Euclidean completion when at most $8$ coordinates are fractional, yielding bound $2\sqrt{2}$. -/
theorem exists_signVector_euclidean_rounding_eight {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1)
    (y : N → ℝ) (hy : y ∈ Set.Icc (-1 : N → ℝ) 1)
    (hr : (fractionalCoords y).card ≤ 8) :
    ∃ σ : N → ℝ,
      Discrepancy.IsSignVector σ ∧
      (∀ j : N, |y j| = 1 → σ j = y j) ∧
      ‖WithLp.toLp 2 (A *ᵥ (σ - y))‖ ≤ 2 * √2 ∧
      ‖A *ᵥ (σ - y)‖ ≤ 2 * √2 := by
  simpa [two_mul_sqrt_two_eq_sqrt_eight] using
    exists_signVector_euclidean_rounding A hA y hy hr

/-- Direct Euclidean rounding bound on matrix discrepancy:
$\mathrm{disc}(A) \le \sqrt{|N|}$ when every column of $A$ has Euclidean norm at most $1$. -/
theorem matrixDiscrepancy_le_sqrt_card {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (hA : ∀ j : N, ∑ i : M, A i j ^ 2 ≤ 1) :
    matrixDiscrepancy A ≤ √(Fintype.card N : ℝ) := by
  have hy0 : (0 : N → ℝ) ∈ Set.Icc (-1 : N → ℝ) 1 := by
    refine Set.mem_Icc.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  obtain ⟨σ, hσ, -, -, hlinf⟩ :=
    exists_signVector_euclidean_rounding A hA 0 hy0 (card_fractionalCoords_zero N).le
  rw [sub_zero] at hlinf
  exact (matrixDiscrepancy_le_of_isSignVector A hσ).trans hlinf

end EuclideanCompletion

end Papers.arxiv_2609_08885
