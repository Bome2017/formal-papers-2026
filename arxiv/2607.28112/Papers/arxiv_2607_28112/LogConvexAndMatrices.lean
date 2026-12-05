module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.SequenceBasics
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Log-Convex Weight Sequences, Carleman's Inequality, Gevrey Weights, and Weight Matrices

This module formalizes anisotropic and 1D log-convexity, successive quotient sequences,
normalization, the standard class $\mathcal{LC}$, non-quasianalyticity via Carleman's inequality,
Gevrey sequences $\mathbf{G}^s_p = (p!)^s$, and anisotropic/1D weight matrices with their growth
and regularity conditions.

## Main declarations

- **Log-convexity and $\mathcal{LC}$**: `Papers.arxiv_2607_28112.IsAnisoLogConvex`,
  `isAnisoLogConvex_scaleSeq_iff`, `IsLogConvex1D`, `stepQuot`,
  `isLogConvex1D_iff_monotoneOn_stepQuot`, `div_zero_eq_prod_stepQuot`,
  `isAnisoLogConvex_isotropicLift_iff`, `IsNormalized1D`, `IsLCSeq`.
- **Non-quasianalyticity and Gevrey sequences**: `IsNonQuasianalytic1D`,
  `carleman_sum_geom_mean_le`, `isNonQuasianalytic1D_iff_summable_root_inv`, `gevreySeq`,
  `isLCSeq_gevreySeq`, `hasModGrowth1D_gevreySeq`, `isNonQuasianalytic1D_gevreySeq_iff`,
  `seqLittleO1D_gevreySeq`.
- **Weight matrices**: `IsWeightMatrix`, `IsWeightMatrix1D`, `IsIsotropicMatrix`,
  `IsConstantMatrix`, `IsConstantMatrix1D`, `IsLogConvexMatrix`, `IsStdLCMatrix`,
  `IsNonQuasianalyticMatrix1D`, `HasMatrixRoumieuMG`, `HasMatrixBeurlingMG`,
  `HasMatrixRoumieuL`, `HasMatrixBeurlingL`, `HasMatrixRoumieuMG1D`, `HasMatrixBeurlingMG1D`,
  `HasMatrixRoumieuL1D`, `HasMatrixBeurlingL1D`, `MatrixRoumieuLe`, `MatrixBeurlingLe`,
  `MatrixLittleO`, `MatrixRoumieuEquiv`, `MatrixBeurlingEquiv`, `MatrixRoumieuLe1D`,
  `MatrixBeurlingLe1D`, `MatrixLittleO1D`, `MatrixRoumieuEquiv1D`, `MatrixBeurlingEquiv1D`,
  `not_matrixLittleO_self`, `not_matrixLittleO1D_self`.

## Source correspondence

- `Convolvedweights.tex`:
  - Section 2.2: `IsAnisoLogConvex`, `IsLogConvex1D`,
    `stepQuot`, `IsNormalized1D`, `IsLCSeq`, `IsNonQuasianalytic1D`, `carleman_sum_geom_mean_le`,
    `isNonQuasianalytic1D_iff_summable_root_inv`, `gevreySeq`.
  - Section 2.3: `IsWeightMatrix`, `IsIsotropicMatrix`,
    `IsConstantMatrix`, `IsLogConvexMatrix`, `IsStdLCMatrix`, `IsNonQuasianalyticMatrix1D`,
    `HasMatrixRoumieuMG`, `HasMatrixBeurlingMG`, `HasMatrixRoumieuL`, `HasMatrixBeurlingL`,
    `MatrixRoumieuLe`, `MatrixBeurlingLe`, `MatrixLittleO`, `MatrixRoumieuEquiv`,
    `MatrixBeurlingEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter Finset Set
open scoped Topology

/-! ### Log-Convexity, Quotient Sequences, and Standard Class $\mathcal{LC}$ -/

section LogConvexity

/-- Anisotropic log-convexity via a convex extension $F : [0, \infty)^d \to \mathbb{R}$. -/
def IsAnisoLogConvex {d : ℕ} (M : MultiIndex d → ℝ) : Prop :=
  IsPosSeq M ∧ ∃ F : (Fin d → ℝ) → ℝ,
    ConvexOn ℝ {x | ∀ i, 0 ≤ x i} F ∧ ∀ α : MultiIndex d, F (fun i ↦ (α i : ℝ)) = Real.log (M α)
theorem isAnisoLogConvex_def {d : ℕ} (M : MultiIndex d → ℝ) :
    IsAnisoLogConvex M = (IsPosSeq M ∧ ∃ F : (Fin d → ℝ) → ℝ,
      ConvexOn ℝ {x | ∀ i, 0 ≤ x i} F ∧
      ∀ α : MultiIndex d, F (fun i ↦ (α i : ℝ)) = Real.log (M α)) := by rfl
@[simp, grind =] theorem isAnisoLogConvex_iff {d : ℕ} {M : MultiIndex d → ℝ} :
    IsAnisoLogConvex M ↔ IsPosSeq M ∧ ∃ F : (Fin d → ℝ) → ℝ,
      ConvexOn ℝ {x | ∀ i, 0 ≤ x i} F ∧
      ∀ α : MultiIndex d, F (fun i ↦ (α i : ℝ)) = Real.log (M α) := Iff.rfl

private lemma isAnisoLogConvex_scaleSeq_of_pos {d : ℕ} {M : MultiIndex d → ℝ} {c : ℝ}
    (hc : 0 < c) (h : IsAnisoLogConvex M) : IsAnisoLogConvex (scaleSeq M c) := by
  rcases h with ⟨hM, F, hFconv, hFval⟩
  rw [isPosSeq_iff] at hM
  refine ⟨isPosSeq_iff.mpr fun α ↦ ?_,
    fun x ↦ F x + Real.log c * ∑ i : Fin d, x i, ?_, fun α ↦ ?_⟩
  · rw [scaleSeq_def]; exact mul_pos (pow_pos hc _) (hM α)
  · refine hFconv.add ⟨hFconv.1, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · dsimp only
    rw [hFval α, scaleSeq_def, Real.log_mul (pow_pos hc _).ne' (hM α).ne', Real.log_pow,
      MultiIndex.degree_def, Nat.cast_sum, mul_comm, add_comm]

/-- Exponential scaling by $c > 0$ preserves `IsAnisoLogConvex`. -/
theorem isAnisoLogConvex_scaleSeq_iff {d : ℕ} {M : MultiIndex d → ℝ} {c : ℝ} (hc : 0 < c) :
    IsAnisoLogConvex (scaleSeq M c) ↔ IsAnisoLogConvex M := by
  refine ⟨fun h ↦ ?_, isAnisoLogConvex_scaleSeq_of_pos hc⟩
  convert isAnisoLogConvex_scaleSeq_of_pos (inv_pos.mpr hc) h using 1
  ext α
  rw [scaleSeq_def, scaleSeq_def, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]

/-- 1D log-convexity: $m$ is strictly positive and $m_p^2 \le m_{p-1} m_{p+1}$ for all $p \ge 1$. -/
def IsLogConvex1D (m : ℕ → ℝ) : Prop :=
  IsPosSeq1D m ∧ ∀ p ≥ 1, (m p) ^ 2 ≤ m (p - 1) * m (p + 1)
theorem isLogConvex1D_def (m : ℕ → ℝ) :
    IsLogConvex1D m = (IsPosSeq1D m ∧ ∀ p ≥ 1, (m p) ^ 2 ≤ m (p - 1) * m (p + 1)) := by rfl
@[simp, grind =] theorem isLogConvex1D_iff {m : ℕ → ℝ} :
    IsLogConvex1D m ↔ IsPosSeq1D m ∧ ∀ p ≥ 1, (m p) ^ 2 ≤ m (p - 1) * m (p + 1) := Iff.rfl

/-- Successive quotient sequence $\mu_p := m_p / m_{p-1}$ for $p \ge 1$,
normalized by $\mu_0 := 1$. -/
noncomputable def stepQuot (m : ℕ → ℝ) (p : ℕ) : ℝ := if p = 0 then 1 else m p / m (p - 1)
theorem stepQuot_def (m : ℕ → ℝ) (p : ℕ) :
    stepQuot m p = if p = 0 then 1 else m p / m (p - 1) := by rfl
@[simp, grind =] theorem stepQuot_zero (m : ℕ → ℝ) : stepQuot m 0 = 1 := by rfl
@[simp, grind =] theorem stepQuot_succ (m : ℕ → ℝ) (p : ℕ) :
    stepQuot m (p + 1) = m (p + 1) / m p := by
  rw [stepQuot_def]; simp

/-- Positivity of `stepQuot m p` for every positive 1D sequence $m$. -/
theorem stepQuot_pos {m : ℕ → ℝ} (hm : IsPosSeq1D m) (p : ℕ) : 0 < stepQuot m p := by
  rw [isPosSeq1D_iff] at hm
  rcases p with _ | p <;> [simp; exact div_pos (hm (p + 1)) (hm p)]

/-- 1D log-convexity is equivalent to positivity and monotonicity of `stepQuot` on $[1, \infty)$. -/
theorem isLogConvex1D_iff_monotoneOn_stepQuot {m : ℕ → ℝ} :
    IsLogConvex1D m ↔ IsPosSeq1D m ∧ MonotoneOn (stepQuot m) (Set.Ici 1) := by
  rw [isLogConvex1D_iff]
  refine and_congr_right fun hm ↦ ⟨fun hlc a ha b _ hab ↦ ?_, fun hmono p hp ↦ ?_⟩
  · rw [isPosSeq1D_iff] at hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simp
    | succ k ih =>
      have ha1 : 1 ≤ a + k := by simp only [Set.mem_Ici] at ha; omega
      refine (ih ha1 (Nat.le_add_right a k)).trans ?_
      obtain ⟨j, hj⟩ : ∃ j, a + k = j + 1 := ⟨a + k - 1, by omega⟩
      rw [← add_assoc, hj, stepQuot_succ, stepQuot_succ, div_le_div_iff₀ (hm j) (hm (j + 1))]
      simpa [sq, mul_comm] using hlc (j + 1) (by omega)
  · rw [isPosSeq1D_iff] at hm
    obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    have hle := hmono (show 1 ≤ j + 1 by omega) (show 1 ≤ j + 2 by omega) (by omega)
    rw [stepQuot_succ, stepQuot_succ, div_le_div_iff₀ (hm j) (hm (j + 1))] at hle
    simpa [sq, mul_comm] using hle

/-- Telescoping product representation $m_p / m_0 = \prod_{i=1}^p \mu_i$ for positive sequences. -/
theorem div_zero_eq_prod_stepQuot {m : ℕ → ℝ} (hm : IsPosSeq1D m) (p : ℕ) :
    m p / m 0 = ∏ i ∈ Finset.Icc 1 p, stepQuot m i := by
  rw [isPosSeq1D_iff] at hm
  induction p with
  | zero => simp [(hm 0).ne']
  | succ p ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih, stepQuot_succ]
    field_simp [(hm 0).ne', (hm p).ne']

/-- For $d \ge 1$, `isotropicLift m` is anisotropically log-convex iff $m$ is 1D log-convex. -/
theorem isAnisoLogConvex_isotropicLift_iff {d : ℕ} [NeZero d] {m : ℕ → ℝ} :
    IsAnisoLogConvex (isotropicLift (d := d) m) ↔ IsLogConvex1D m := by
  constructor
  · rintro ⟨hpos, F, hFconv, hFval⟩
    have hm : IsPosSeq1D m := isPosSeq_isotropicLift_iff.mp hpos
    rw [isPosSeq1D_iff] at hm
    refine ⟨isPosSeq1D_iff.mpr hm, fun p hp ↦ ?_⟩
    let u : Fin d → ℝ := fun i ↦ ((Pi.single 0 (p - 1) : MultiIndex d) i : ℝ)
    let v : Fin d → ℝ := fun i ↦ ((Pi.single 0 (p + 1) : MultiIndex d) i : ℝ)
    let w : Fin d → ℝ := fun i ↦ ((Pi.single 0 p : MultiIndex d) i : ℝ)
    have hu : u ∈ {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := fun _ ↦ Nat.cast_nonneg _
    have hv : v ∈ {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := fun _ ↦ Nat.cast_nonneg _
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = w := by
      ext i; by_cases hi : i = 0
      · subst hi; simp only [u, v, w, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        rw [Nat.cast_sub hp]; push_cast; ring
      · simp [u, v, w, hi]
    have hle := hFconv.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, hFval, hFval, hFval] at hle
    simp only [isotropicLift_apply, MultiIndex.degree_single, smul_eq_mul] at hle
    exact (Real.log_le_log_iff (pow_pos (hm p) 2) (mul_pos (hm _) (hm _))).mp
      (by rw [Real.log_pow, Real.log_mul (hm _).ne' (hm _).ne']; push_cast; linarith)
  · intro hlc
    have hm := hlc.1
    have hmono := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hlc).2
    rw [isPosSeq1D_iff] at hm
    let a : ℕ → ℝ := fun k ↦ Real.log (m k)
    let s : ℕ → ℝ := fun k ↦ a (k + 1) - a k
    have hs_mono : Monotone s := monotone_nat_of_le_succ fun k ↦ by
      have hk := Real.log_le_log (stepQuot_pos (isPosSeq1D_iff.mpr hm) (k + 1))
        (hmono (show 1 ≤ k + 1 by omega) (show 1 ≤ k + 2 by omega) (by omega))
      simpa [s, a, stepQuot_succ, Real.log_div (hm _).ne' (hm _).ne'] using hk
    let L : ℕ → ℝ → ℝ := fun k t ↦ a k + (t - k) * s k
    have hstep : ∀ (k : ℕ) (t : ℝ), L (k + 1) t - L k t = (t - (k + 1 : ℕ)) * (s (k + 1) - s k) :=
      fun k t ↦ by dsimp only [L, s]; push_cast; ring
    let φ : ℝ → ℝ := fun t ↦ L ⌊t⌋₊ t
    have hL_le : ∀ {t : ℝ}, 0 ≤ t → ∀ k : ℕ, L k t ≤ φ t := fun {t} ht k ↦ by
      by_cases hk : k ≤ ⌊t⌋₊
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
        have hup : ∀ n : ℕ, k + n ≤ ⌊t⌋₊ → L k t ≤ L (k + n) t := fun n ↦ by
          induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            have hle_t : ((k + n + 1 : ℕ) : ℝ) ≤ t := (Nat.cast_le.mpr hn).trans (Nat.floor_le ht)
            rw [← add_assoc]
            linarith [ih (by omega), hstep (k + n) t,
              mul_nonneg (sub_nonneg.mpr hle_t) (sub_nonneg.mpr (hs_mono (Nat.le_succ (k + n))))]
        simpa [φ, ← hj] using hup j (by omega)
      · push Not at hk; obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
        have hdn : ∀ n : ℕ, L (⌊t⌋₊ + 1 + n) t ≤ φ t := fun n ↦ by
          induction n with
          | zero =>
            dsimp only [φ]
            have hlt1 : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one t
            linarith [hstep ⌊t⌋₊ t, mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr hlt1.le) (sub_nonneg.mpr (hs_mono (Nat.le_succ ⌊t⌋₊)))]
          | succ n ih =>
            have hlt_t : t ≤ ((⌊t⌋₊ + 1 + n + 1 : ℕ) : ℝ) := by
              have hlt1 : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
                push_cast; exact Nat.lt_floor_add_one t
              exact hlt1.le.trans (Nat.cast_le.mpr (by omega))
            rw [← add_assoc (⌊t⌋₊ + 1) n 1]
            linarith [ih, hstep (⌊t⌋₊ + 1 + n) t, mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr hlt_t) (sub_nonneg.mpr (hs_mono (Nat.le_succ (⌊t⌋₊ + 1 + n))))]
        simpa [← add_assoc, ← hj] using hdn j
    refine ⟨isPosSeq_isotropicLift_iff.mpr (isPosSeq1D_iff.mpr hm), fun x ↦ φ (∑ i, x i),
      ⟨fun x hx y hy u v hu hv _ i ↦ add_nonneg (mul_nonneg hu (hx i)) (mul_nonneg hv (hy i)),
        fun x hx y hy u v hu hv huv ↦ ?_⟩, fun α ↦ ?_⟩
    · have hsumx : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ hx i
      have hsumy : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hy i
      have hlin_sum : ∑ i, (u • x + v • y) i = u * (∑ i, x i) + v * (∑ i, y i) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only
      rw [hlin_sum]
      let k := ⌊u * (∑ i, x i) + v * (∑ i, y i)⌋₊
      have hlin : φ (u * (∑ i, x i) + v * (∑ i, y i)) =
          u * L k (∑ i, x i) + v * L k (∑ i, y i) := by
        change L k (u * (∑ i, x i) + v * (∑ i, y i)) =
          u * L k (∑ i, x i) + v * L k (∑ i, y i)
        dsimp only [L]
        calc a k + (u * ∑ i, x i + v * ∑ i, y i - ↑k) * s k
            = (u + v) * a k + (u * ∑ i, x i + v * ∑ i, y i - (u + v) * ↑k) * s k := by
              rw [huv]; simp only [one_mul]
          _ = u * (a k + (∑ i, x i - ↑k) * s k) + v * (a k + (∑ i, y i - ↑k) * s k) := by ring
      rw [hlin, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hL_le hsumx k) hu)
        (mul_le_mul_of_nonneg_left (hL_le hsumy k) hv)
    · have hdeg_sum : (∑ i : Fin d, (α i : ℝ)) = (α.degree : ℝ) := by
        simp [MultiIndex.degree_def]
      dsimp only
      rw [hdeg_sum]
      simp [φ, L, a]

/-- Normalization $1 = m_0 \le m_1$ of a 1D sequence. -/
def IsNormalized1D (m : ℕ → ℝ) : Prop := m 0 = 1 ∧ m 0 ≤ m 1
theorem isNormalized1D_def (m : ℕ → ℝ) : IsNormalized1D m = (m 0 = 1 ∧ m 0 ≤ m 1) := by rfl
@[simp, grind =] theorem isNormalized1D_iff {m : ℕ → ℝ} :
    IsNormalized1D m ↔ m 0 = 1 ∧ m 0 ≤ m 1 := Iff.rfl

/-- Standard log-convex weight sequence class $\mathcal{LC}$. -/
def IsLCSeq (m : ℕ → ℝ) : Prop := IsLogConvex1D m ∧ IsNormalized1D m ∧ IsWeightSeq1D m
theorem isLCSeq_def (m : ℕ → ℝ) :
    IsLCSeq m = (IsLogConvex1D m ∧ IsNormalized1D m ∧ IsWeightSeq1D m) := by rfl
@[simp, grind =] theorem isLCSeq_iff {m : ℕ → ℝ} :
    IsLCSeq m ↔ IsLogConvex1D m ∧ IsNormalized1D m ∧ IsWeightSeq1D m := Iff.rfl

end LogConvexity

/-! ### Non-Quasianalyticity, Carleman's Inequality, and Gevrey Sequences -/

section CarlemanAndGevrey

/-- Non-quasianalyticity condition $\sum_{p \ge 1} \mu_p^{-1} < +\infty$ for a 1D sequence. -/
def IsNonQuasianalytic1D (m : ℕ → ℝ) : Prop := Summable (fun p : ℕ ↦ (stepQuot m (p + 1))⁻¹)
theorem isNonQuasianalytic1D_def (m : ℕ → ℝ) :
    IsNonQuasianalytic1D m = Summable (fun p : ℕ ↦ (stepQuot m (p + 1))⁻¹) := by rfl
@[simp, grind =] theorem isNonQuasianalytic1D_iff {m : ℕ → ℝ} :
    IsNonQuasianalytic1D m ↔ Summable (fun p : ℕ ↦ (stepQuot m (p + 1))⁻¹) := Iff.rfl

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Finite Carleman inequality: $\sum_{n=0}^{N-1} (\prod_{k=0}^n x_k)^{1/(n+1)} \le
e \sum_{k=0}^{N-1} x_k$ for nonnegative $x_k$. -/
theorem carleman_sum_geom_mean_le {x : ℕ → ℝ} (hx : ∀ k : ℕ, 0 ≤ x k) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∏ k ∈ Finset.range (n + 1), x k) ^ (((n : ℝ) + 1)⁻¹) ≤
      Real.exp 1 * ∑ k ∈ Finset.range N, x k := by
  let B : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ k
  have hB : ∀ k, 0 < B k := fun k ↦ pow_pos (by positivity) k
  let c : ℕ → ℝ := fun k ↦ B (k + 1) / B k
  have hc : ∀ k, 0 < c k := fun k ↦ div_pos (hB (k + 1)) (hB k)
  have hprod_c : ∀ n, ∏ k ∈ Finset.range (n + 1), c k = ((n : ℝ) + 2) ^ (n + 1) := by
    intro n; induction n with
    | zero => simp [c, B]; norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, show ((n : ℝ) + 2) ^ (n + 1) = B (n + 1) by simp [B]; ring]
      dsimp only [c]; rw [mul_div_cancel₀ _ (hB (n + 1)).ne']
      simp only [B, Nat.cast_add, Nat.cast_one]; ring
  have hterm : ∀ n, (∏ k ∈ Finset.range (n + 1), x k) ^ (((n : ℝ) + 1)⁻¹) ≤
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∑ k ∈ Finset.range (n + 1), c k * x k := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.range (n + 1))
      (fun _ ↦ ((n : ℝ) + 1)⁻¹) (fun k ↦ c k * x k) (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, hn1.ne']) (fun k _ ↦ mul_nonneg (hc k).le (hx k))
    rw [← finset_prod_rpow_eq _ _ _ (fun k _ ↦ mul_nonneg (hc k).le (hx k)),
      Finset.prod_mul_distrib, Real.mul_rpow (Finset.prod_nonneg fun k _ ↦ (hc k).le)
        (Finset.prod_nonneg fun k _ ↦ hx k), hprod_c n, ← Real.rpow_natCast,
      ← Real.rpow_mul hn2.le, show ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹ = 1 by
        push_cast; exact mul_inv_cancel₀ hn1.ne', Real.rpow_one, ← Finset.mul_sum] at ham
    exact ((le_div_iff₀' hn2).mpr ham).trans_eq (by field_simp)
  have hswap : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (c k * x k) =
      ∑ k ∈ Finset.range N,
        (c k * ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) * x k := by
    trans ∑ p ∈ (Finset.range N).sigma (fun n ↦ Finset.range (n + 1)),
        (1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))) * (c p.2 * x p.2)
    · rw [Finset.sum_sigma]
    trans ∑ p ∈ (Finset.range N).sigma (fun k ↦ Finset.Ico k N),
        (1 / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) * (c p.1 * x p.1)
    · refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨n, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
      · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
      · rintro ⟨k, n⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
        refine ⟨⟨n, k⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
    · rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htele : ∀ k < N, ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ≤
      1 / ((k : ℝ) + 1) := fun k hk ↦ by
    simp_rw [show ∀ n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      -(1 / (((n + 1 : ℕ) : ℝ) + 1) - 1 / ((n : ℝ) + 1)) by intro n; push_cast; field_simp; ring]
    rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub (f := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) hk.le]
    linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
  have hck : ∀ k : ℕ, c k * (1 / ((k : ℝ) + 1)) ≤ Real.exp 1 := fun k ↦ by
    rw [show c k * (1 / ((k : ℝ) + 1)) = (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) by
      dsimp only [c, B]
      rw [show (1 : ℝ) + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) by field_simp; ring,
        div_pow, Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        pow_succ ((k : ℝ) + 1) k]; field_simp]
    calc (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1)
        ≤ (Real.exp (1 / ((k : ℝ) + 1))) ^ (k + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / ((k : ℝ) + 1))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  calc ∑ n ∈ Finset.range N, (∏ k ∈ Finset.range (n + 1), x k) ^ (((n : ℝ) + 1)⁻¹)
      ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (c k * x k) :=
        Finset.sum_le_sum fun n _ ↦ by rw [← Finset.mul_sum]; exact hterm n
    _ = ∑ k ∈ Finset.range N,
          (c k * ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) * x k := hswap
    _ ≤ ∑ k ∈ Finset.range N, Real.exp 1 * x k := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (htele k (Finset.mem_range.mp hk))
          (hc k).le).trans (hck k)) (hx k)
    _ = Real.exp 1 * ∑ k ∈ Finset.range N, x k := by rw [Finset.mul_sum]

/-- Carleman's inequality equivalence for 1D log-convex sequences:
$\sum_{p \ge 1} \mu_p^{-1} < +\infty \iff \sum_{p \ge 1} (m_p^{1/p})^{-1} < +\infty$. -/
theorem isNonQuasianalytic1D_iff_summable_root_inv {m : ℕ → ℝ} (hm : IsLogConvex1D m) :
    IsNonQuasianalytic1D m ↔ Summable (fun p : ℕ ↦ ((m (p + 1)) ^ ((p + 1 : ℝ)⁻¹))⁻¹) := by
  have hpos := hm.1
  have hmono := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hm).2
  rw [isPosSeq1D_iff] at hpos
  let x : ℕ → ℝ := fun k ↦ (stepQuot m (k + 1))⁻¹
  have hx : ∀ k, 0 < x k := fun k ↦ inv_pos.mpr (stepQuot_pos (isPosSeq1D_iff.mpr hpos) (k + 1))
  have hx_anti : Antitone x := fun a b hab ↦
    inv_anti₀ (stepQuot_pos (isPosSeq1D_iff.mpr hpos) (a + 1))
      (hmono (show 1 ≤ a + 1 by omega) (show 1 ≤ b + 1 by omega) (by omega))
  have hprod : ∀ p, ∏ k ∈ Finset.range (p + 1), x k = m 0 / m (p + 1) := fun p ↦ by
    induction p with
    | zero => simp [x]
    | succ p ih =>
      rw [Finset.prod_range_succ, ih]; dsimp only [x]; rw [stepQuot_succ, inv_div]
      field_simp [(hpos _).ne']
  have hroot : ∀ p, (∏ k ∈ Finset.range (p + 1), x k) ^ (((p : ℝ) + 1)⁻¹) =
      (m 0) ^ (((p : ℝ) + 1)⁻¹) * ((m (p + 1)) ^ ((p + 1 : ℝ)⁻¹))⁻¹ := fun p ↦ by
    rw [hprod p, Real.div_rpow (hpos 0).le (hpos (p + 1)).le, div_eq_mul_inv]
  rw [isNonQuasianalytic1D_iff]
  constructor
  · intro hsum
    have hgm : Summable (fun p : ℕ ↦ (∏ k ∈ Finset.range (p + 1), x k) ^ (((p : ℝ) + 1)⁻¹)) :=
      summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ (hx k).le) _)
        (c := Real.exp 1 * ∑' k, x k) fun N ↦
        (carleman_sum_geom_mean_le (fun k ↦ (hx k).le) N).trans (mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (Finset.range N) fun k _ ↦ (hx k).le) (Real.exp_pos 1).le)
    have hmin : 0 < min (m 0) 1 := lt_min (hpos 0) zero_lt_one
    refine Summable.of_nonneg_of_le (fun p ↦ inv_nonneg.mpr (Real.rpow_nonneg (hpos _).le _))
      (fun p ↦ ?_) (hgm.mul_left (min (m 0) 1)⁻¹)
    rw [hroot p, inv_mul_eq_div, le_div_iff₀' hmin]
    have hm0 : min (m 0) 1 ≤ (m 0) ^ (((p : ℝ) + 1)⁻¹) :=
      ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hmin (min_le_right _ _)
        (inv_le_one_of_one_le₀ (by linarith)))).trans
        (Real.rpow_le_rpow hmin.le (min_le_left _ _) (by positivity))
    exact mul_le_mul_of_nonneg_right hm0 (inv_nonneg.mpr (Real.rpow_nonneg (hpos _).le _))
  · intro hsum_r
    refine Summable.of_nonneg_of_le (fun p ↦ (hx p).le) (fun p ↦ ?_)
      (hsum_r.mul_left (max (m 0) 1))
    have hpow : x p ^ (p + 1) ≤ ∏ k ∈ Finset.range (p + 1), x k := by
      have hge : ∀ n ≤ p + 1, x p ^ n ≤ ∏ k ∈ Finset.range n, x k := fun n hn ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Finset.prod_range_succ]
          exact mul_le_mul (ih (by omega)) (hx_anti (by omega)) (hx p).le
            (Finset.prod_nonneg fun _ _ ↦ (hx _).le)
      exact hge (p + 1) le_rfl
    have hle := Real.rpow_le_rpow (pow_nonneg (hx p).le _) hpow
      (by positivity : (0 : ℝ) ≤ ((p : ℝ) + 1)⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx p).le,
      show ((p + 1 : ℕ) : ℝ) * ((p : ℝ) + 1)⁻¹ = 1 by
        push_cast; exact mul_inv_cancel₀ (by positivity),
      Real.rpow_one, hroot p] at hle
    have hm0 : (m 0) ^ (((p : ℝ) + 1)⁻¹) ≤ max (m 0) 1 :=
      ((Real.rpow_le_rpow (hpos 0).le (le_max_left _ _) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _)
          (inv_le_one_of_one_le₀ (by linarith)))).trans_eq (Real.rpow_one _)
    exact hle.trans (mul_le_mul_of_nonneg_right hm0
      (inv_nonneg.mpr (Real.rpow_nonneg (hpos _).le _)))

/-- Gevrey sequence $\mathbf{G}^s_p := (p!)^s$ for real parameter $s \in \mathbb{R}$. -/
noncomputable def gevreySeq (s : ℝ) (p : ℕ) : ℝ := (p.factorial : ℝ) ^ s
theorem gevreySeq_def (s : ℝ) (p : ℕ) : gevreySeq s p = (p.factorial : ℝ) ^ s := by rfl
@[simp, grind =] theorem gevreySeq_zero (s : ℝ) : gevreySeq s 0 = 1 := by simp [gevreySeq]
@[simp, grind =] theorem gevreySeq_one (s : ℝ) : gevreySeq s 1 = 1 := by simp [gevreySeq]

/-- Strict positivity of `gevreySeq s p`. -/
theorem gevreySeq_pos (s : ℝ) (p : ℕ) : 0 < gevreySeq s p :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.factorial_pos) s

/-- Step quotient of `gevreySeq s`: $\mu_{p+1}(\mathbf{G}^s) = (p + 1)^s$. -/
theorem stepQuot_gevreySeq (s : ℝ) (p : ℕ) :
    stepQuot (gevreySeq s) (p + 1) = (p + 1 : ℝ) ^ s := by
  have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  rw [stepQuot_succ, gevreySeq, gevreySeq, ← Real.div_rpow (by positivity) (by positivity),
    Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_right₀ _ hfac]
  push_cast; rfl

/-- For every $s > 0$, the Gevrey sequence `gevreySeq s` belongs to $\mathcal{LC}$. -/
theorem isLCSeq_gevreySeq {s : ℝ} (hs : 0 < s) : IsLCSeq (gevreySeq s) := by
  refine isLCSeq_iff.mpr ⟨isLogConvex1D_iff_monotoneOn_stepQuot.mpr
    ⟨isPosSeq1D_iff.mpr (gevreySeq_pos s), fun a ha b _ hab ↦ ?_⟩,
    isNormalized1D_iff.mpr ⟨gevreySeq_zero s, by simp⟩,
    isWeightSeq1D_iff.mpr ⟨isPosSeq1D_iff.mpr (gevreySeq_pos s), ?_⟩⟩
  · obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by simp only [Set.mem_Ici] at ha; omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [stepQuot_gevreySeq, stepQuot_gevreySeq]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) hs.le
  · refine tendsto_atTop_mono' atTop (f₁ := fun p : ℕ ↦ ((p : ℝ) / Real.exp 1) ^ s) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : (p : ℝ) ^ p / (p.factorial : ℝ) ≤ (Real.exp 1) ^ p := by
        calc (p : ℝ) ^ p / (p.factorial : ℝ)
            ≤ Real.exp (p : ℝ) := Real.pow_div_factorial_le_exp (p : ℝ) (Nat.cast_nonneg p) p
          _ = Real.exp ((p : ℕ) * 1) := by rw [mul_one]
          _ = (Real.exp 1) ^ p := Real.exp_nat_mul 1 p
      have hfac : ((p : ℝ) / Real.exp 1) ^ p ≤ (p.factorial : ℝ) := by
        rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) p)]
        exact ((div_le_iff₀ (Nat.cast_pos.mpr p.factorial_pos)).mp hexp).trans_eq (mul_comm _ _)
      have hr := Real.rpow_le_rpow (pow_nonneg (by positivity) p) hfac
        (mul_nonneg hs.le (inv_nonneg.mpr (Nat.cast_nonneg p)))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← mul_assoc,
        mul_comm (p : ℝ) s, mul_assoc, mul_inv_cancel₀ hp0, mul_one] at hr
      simpa [gevreySeq, ← Real.rpow_mul (Nat.cast_nonneg p.factorial)] using hr
    · exact (tendsto_rpow_atTop hs).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (Real.exp_pos 1))

/-- For every $s > 0$, the Gevrey sequence `gevreySeq s` satisfies moderate growth. -/
theorem hasModGrowth1D_gevreySeq {s : ℝ} (hs : 0 < s) : HasModGrowth1D (gevreySeq s) := by
  refine hasModGrowth1D_iff.mpr ⟨(2 : ℝ) ^ s, Real.one_le_rpow (by norm_num) hs.le, fun p q ↦ ?_⟩
  have hcomb : ((p + q).factorial : ℝ) ≤
      (2 : ℝ) ^ (p + q) * (p.factorial : ℝ) * (q.factorial : ℝ) := by
    have hch : (p + q).choose p ≤ 2 ^ (p + q) := by
      rw [← Nat.sum_range_choose (p + q)]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right p q)))
    have hnat : (p + q).factorial ≤ 2 ^ (p + q) * p.factorial * q.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q),
        Nat.add_sub_cancel_left]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)
    exact_mod_cast hnat
  have hr := Real.rpow_le_rpow (by positivity) hcomb hs.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), mul_comm ((p + q : ℕ) : ℝ) s,
    Real.rpow_mul (by norm_num), Real.rpow_natCast] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hs.le) (by omega))
    (gevreySeq_pos s p).le) (gevreySeq_pos s q).le)

/-- Non-quasianalyticity characterization of Gevrey sequences: `gevreySeq s` is non-quasianalytic
iff $1 < s$. -/
theorem isNonQuasianalytic1D_gevreySeq_iff {s : ℝ} :
    IsNonQuasianalytic1D (gevreySeq s) ↔ 1 < s := by
  rw [isNonQuasianalytic1D_iff]
  have hfun : (fun p : ℕ ↦ (stepQuot (gevreySeq s) (p + 1))⁻¹) =
      fun p : ℕ ↦ 1 / ((p + 1 : ℕ) : ℝ) ^ s := by
    ext p; rw [stepQuot_gevreySeq, one_div, Nat.cast_add, Nat.cast_one]
  rw [hfun, summable_nat_add_iff 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ s)]
  exact Real.summable_one_div_nat_rpow

/-- Strong Gevrey hierarchy: for $s' < s$, `gevreySeq s'` is strongly dominated by `gevreySeq s`. -/
theorem seqLittleO1D_gevreySeq {s' s : ℝ} (hss' : s' < s) :
    SeqLittleO1D (gevreySeq s') (gevreySeq s) := by
  rw [seqLittleO1D_iff_tendsto (isPosSeq1D_iff.mpr (gevreySeq_pos s'))
    (isPosSeq1D_iff.mpr (gevreySeq_pos s))]
  have htop := (isWeightSeq1D_iff.mp (isLCSeq_iff.mp (isLCSeq_gevreySeq (sub_pos.mpr hss'))).2.2).2
  refine (tendsto_inv_atTop_zero.comp htop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p _
  have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr p.factorial_pos
  dsimp only [Function.comp_apply]
  rw [gevreySeq, gevreySeq, gevreySeq, ← Real.rpow_sub hfac, ← Real.rpow_mul hfac.le,
    ← Real.rpow_neg hfac.le, ← Real.rpow_mul hfac.le]
  congr 1; ring

end CarlemanAndGevrey

/-! ### Weight Matrices and Matrix Growth Relations -/

section WeightMatrices

/-- An anisotropic weight matrix $\mathcal{M} = \{\mathbf{M}^{(\iota)} : \iota > 0\}$ indexed by
$(0, +\infty)$. -/
def IsWeightMatrix {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) : Prop :=
  (∀ ι > 0, IsPosSeq (𝓜 ι)) ∧ ∀ ⦃ι ι₁ : ℝ⦄, 0 < ι → ι ≤ ι₁ → ∀ α, 𝓜 ι α ≤ 𝓜 ι₁ α
theorem isWeightMatrix_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) :
    IsWeightMatrix 𝓜 = ((∀ ι > 0, IsPosSeq (𝓜 ι)) ∧
      ∀ ⦃ι ι₁ : ℝ⦄, 0 < ι → ι ≤ ι₁ → ∀ α, 𝓜 ι α ≤ 𝓜 ι₁ α) := by rfl
@[simp, grind =] theorem isWeightMatrix_iff {d : ℕ} {𝓜 : ℝ → MultiIndex d → ℝ} :
    IsWeightMatrix 𝓜 ↔ (∀ ι > 0, IsPosSeq (𝓜 ι)) ∧
      ∀ ⦃ι ι₁ : ℝ⦄, 0 < ι → ι ≤ ι₁ → ∀ α, 𝓜 ι α ≤ 𝓜 ι₁ α := Iff.rfl

/-- A 1D weight matrix $W = \{W^{(\iota)} : \iota > 0\}$ indexed by $(0, +\infty)$. -/
def IsWeightMatrix1D (W : ℝ → ℕ → ℝ) : Prop :=
  (∀ ι > 0, IsPosSeq1D (W ι)) ∧ ∀ ⦃ι ι₁ : ℝ⦄, 0 < ι → ι ≤ ι₁ → ∀ p, W ι p ≤ W ι₁ p
theorem isWeightMatrix1D_def (W : ℝ → ℕ → ℝ) :
    IsWeightMatrix1D W = ((∀ ι > 0, IsPosSeq1D (W ι)) ∧
      ∀ ⦃ι ι₁ : ℝ⦄, 0 < ι → ι ≤ ι₁ → ∀ p, W ι p ≤ W ι₁ p) := by rfl
@[simp, grind =] theorem isWeightMatrix1D_iff {W : ℝ → ℕ → ℝ} :
    IsWeightMatrix1D W ↔ (∀ ι > 0, IsPosSeq1D (W ι)) ∧
      ∀ ⦃ι ι₁ : ℝ⦄, 0 < ι → ι ≤ ι₁ → ∀ p, W ι p ≤ W ι₁ p := Iff.rfl

/-- Isotropic weight matrix: every row $\mathbf{M}^{(\iota)}$ is isotropic. -/
def IsIsotropicMatrix {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) : Prop :=
  IsWeightMatrix 𝓜 ∧ ∀ ι > 0, IsIsotropicSeq (𝓜 ι)
theorem isIsotropicMatrix_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) :
    IsIsotropicMatrix 𝓜 = (IsWeightMatrix 𝓜 ∧ ∀ ι > 0, IsIsotropicSeq (𝓜 ι)) := by rfl
@[simp, grind =] theorem isIsotropicMatrix_iff {d : ℕ} {𝓜 : ℝ → MultiIndex d → ℝ} :
    IsIsotropicMatrix 𝓜 ↔ IsWeightMatrix 𝓜 ∧ ∀ ι > 0, IsIsotropicSeq (𝓜 ι) := Iff.rfl

/-- Constant anisotropic weight matrix: all rows $\mathbf{M}^{(\iota)}$ are mutually equivalent. -/
def IsConstantMatrix {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) : Prop :=
  IsWeightMatrix 𝓜 ∧ ∀ ι > 0, ∀ ι₁ > 0, SeqEquiv (𝓜 ι) (𝓜 ι₁)
theorem isConstantMatrix_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) :
    IsConstantMatrix 𝓜 = (IsWeightMatrix 𝓜 ∧ ∀ ι > 0, ∀ ι₁ > 0, SeqEquiv (𝓜 ι) (𝓜 ι₁)) := by rfl
@[simp, grind =] theorem isConstantMatrix_iff {d : ℕ} {𝓜 : ℝ → MultiIndex d → ℝ} :
    IsConstantMatrix 𝓜 ↔ IsWeightMatrix 𝓜 ∧ ∀ ι > 0, ∀ ι₁ > 0, SeqEquiv (𝓜 ι) (𝓜 ι₁) := Iff.rfl

/-- Constant 1D weight matrix: all rows $W^{(\iota)}$ are mutually equivalent. -/
def IsConstantMatrix1D (W : ℝ → ℕ → ℝ) : Prop :=
  IsWeightMatrix1D W ∧ ∀ ι > 0, ∀ ι₁ > 0, SeqEquiv1D (W ι) (W ι₁)
theorem isConstantMatrix1D_def (W : ℝ → ℕ → ℝ) :
    IsConstantMatrix1D W = (IsWeightMatrix1D W ∧ ∀ ι > 0, ∀ ι₁ > 0, SeqEquiv1D (W ι) (W ι₁)) := by
  rfl
@[simp, grind =] theorem isConstantMatrix1D_iff {W : ℝ → ℕ → ℝ} :
    IsConstantMatrix1D W ↔ IsWeightMatrix1D W ∧ ∀ ι > 0, ∀ ι₁ > 0, SeqEquiv1D (W ι) (W ι₁) :=
  Iff.rfl

/-- Log-convex anisotropic weight matrix: every row $\mathbf{M}^{(\iota)}$ is log-convex. -/
def IsLogConvexMatrix {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) : Prop :=
  IsWeightMatrix 𝓜 ∧ ∀ ι > 0, IsAnisoLogConvex (𝓜 ι)
theorem isLogConvexMatrix_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) :
    IsLogConvexMatrix 𝓜 = (IsWeightMatrix 𝓜 ∧ ∀ ι > 0, IsAnisoLogConvex (𝓜 ι)) := by rfl
@[simp, grind =] theorem isLogConvexMatrix_iff {d : ℕ} {𝓜 : ℝ → MultiIndex d → ℝ} :
    IsLogConvexMatrix 𝓜 ↔ IsWeightMatrix 𝓜 ∧ ∀ ι > 0, IsAnisoLogConvex (𝓜 ι) := Iff.rfl

/-- Standard log-convex 1D weight matrix: every row $W^{(\iota)}$ belongs to $\mathcal{LC}$. -/
def IsStdLCMatrix (W : ℝ → ℕ → ℝ) : Prop := IsWeightMatrix1D W ∧ ∀ ι > 0, IsLCSeq (W ι)
theorem isStdLCMatrix_def (W : ℝ → ℕ → ℝ) :
    IsStdLCMatrix W = (IsWeightMatrix1D W ∧ ∀ ι > 0, IsLCSeq (W ι)) := by rfl
@[simp, grind =] theorem isStdLCMatrix_iff {W : ℝ → ℕ → ℝ} :
    IsStdLCMatrix W ↔ IsWeightMatrix1D W ∧ ∀ ι > 0, IsLCSeq (W ι) := Iff.rfl

/-- Every row of a standard log-convex weight matrix is a 1D weight sequence. -/
theorem IsStdLCMatrix.isWeightSeq1D {W : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W) {ι : ℝ} (hι : 0 < ι) :
    IsWeightSeq1D (W ι) := ((isStdLCMatrix_iff.mp hW).2 ι hι).2.2

/-- Non-quasianalytic 1D weight matrix: every row $W^{(\iota)}$ is non-quasianalytic. -/
def IsNonQuasianalyticMatrix1D (W : ℝ → ℕ → ℝ) : Prop :=
  IsWeightMatrix1D W ∧ ∀ ι > 0, IsNonQuasianalytic1D (W ι)
theorem isNonQuasianalyticMatrix1D_def (W : ℝ → ℕ → ℝ) :
    IsNonQuasianalyticMatrix1D W = (IsWeightMatrix1D W ∧ ∀ ι > 0, IsNonQuasianalytic1D (W ι)) := by
  rfl
@[simp, grind =] theorem isNonQuasianalyticMatrix1D_iff {W : ℝ → ℕ → ℝ} :
    IsNonQuasianalyticMatrix1D W ↔ IsWeightMatrix1D W ∧ ∀ ι > 0, IsNonQuasianalytic1D (W ι) :=
  Iff.rfl

/-- Roumieu moderate growth $(\mathcal{M}_{\{\mathrm{mg}\}})$. -/
def HasMatrixRoumieuMG {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth (𝓜 ι) (𝓜 ι₁)
theorem hasMatrixRoumieuMG_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) :
    HasMatrixRoumieuMG 𝓜 = (∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth (𝓜 ι) (𝓜 ι₁)) := by rfl
@[simp, grind =] theorem hasMatrixRoumieuMG_iff {d : ℕ} {𝓜 : ℝ → MultiIndex d → ℝ} :
    HasMatrixRoumieuMG 𝓜 ↔ ∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth (𝓜 ι) (𝓜 ι₁) := Iff.rfl

/-- Beurling moderate growth $(\mathcal{M}_{(\mathrm{mg})})$. -/
def HasMatrixBeurlingMG {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth (𝓜 ι₁) (𝓜 ι)
theorem hasMatrixBeurlingMG_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) :
    HasMatrixBeurlingMG 𝓜 = (∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth (𝓜 ι₁) (𝓜 ι)) := by rfl
@[simp, grind =] theorem hasMatrixBeurlingMG_iff {d : ℕ} {𝓜 : ℝ → MultiIndex d → ℝ} :
    HasMatrixBeurlingMG 𝓜 ↔ ∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth (𝓜 ι₁) (𝓜 ι) := Iff.rfl

/-- Roumieu exponential absorption $(\mathcal{M}_{\{\mathrm{L}\}})$. -/
def HasMatrixRoumieuL {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) : Prop :=
  ∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ), ∀ α, h ^ α.degree * 𝓜 ι α ≤ C * 𝓜 ι₁ α
theorem hasMatrixRoumieuL_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) :
    HasMatrixRoumieuL 𝓜 = (∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ),
      ∀ α, h ^ α.degree * 𝓜 ι α ≤ C * 𝓜 ι₁ α) := by rfl
@[simp, grind =] theorem hasMatrixRoumieuL_iff {d : ℕ} {𝓜 : ℝ → MultiIndex d → ℝ} :
    HasMatrixRoumieuL 𝓜 ↔ ∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ),
      ∀ α, h ^ α.degree * 𝓜 ι α ≤ C * 𝓜 ι₁ α := Iff.rfl

/-- Beurling exponential absorption $(\mathcal{M}_{(\mathrm{L})})$. -/
def HasMatrixBeurlingL {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) : Prop :=
  ∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ), ∀ α, h ^ α.degree * 𝓜 ι₁ α ≤ C * 𝓜 ι α
theorem hasMatrixBeurlingL_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) :
    HasMatrixBeurlingL 𝓜 = (∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ),
      ∀ α, h ^ α.degree * 𝓜 ι₁ α ≤ C * 𝓜 ι α) := by rfl
@[simp, grind =] theorem hasMatrixBeurlingL_iff {d : ℕ} {𝓜 : ℝ → MultiIndex d → ℝ} :
    HasMatrixBeurlingL 𝓜 ↔ ∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ),
      ∀ α, h ^ α.degree * 𝓜 ι₁ α ≤ C * 𝓜 ι α := Iff.rfl

/-- 1D Roumieu moderate growth $(W_{\{\mathrm{mg}\}})$. -/
def HasMatrixRoumieuMG1D (W : ℝ → ℕ → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth1D (W ι) (W ι₁)
theorem hasMatrixRoumieuMG1D_def (W : ℝ → ℕ → ℝ) :
    HasMatrixRoumieuMG1D W = (∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth1D (W ι) (W ι₁)) := by rfl
@[simp, grind =] theorem hasMatrixRoumieuMG1D_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixRoumieuMG1D W ↔ ∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth1D (W ι) (W ι₁) := Iff.rfl

/-- 1D Beurling moderate growth $(W_{(\mathrm{mg})})$. -/
def HasMatrixBeurlingMG1D (W : ℝ → ℕ → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth1D (W ι₁) (W ι)
theorem hasMatrixBeurlingMG1D_def (W : ℝ → ℕ → ℝ) :
    HasMatrixBeurlingMG1D W = (∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth1D (W ι₁) (W ι)) := by rfl
@[simp, grind =] theorem hasMatrixBeurlingMG1D_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixBeurlingMG1D W ↔ ∀ ι > 0, ∃ ι₁ > 0, HasMixedModGrowth1D (W ι₁) (W ι) := Iff.rfl

/-- 1D Roumieu exponential absorption $(W_{\{\mathrm{L}\}})$. -/
def HasMatrixRoumieuL1D (W : ℝ → ℕ → ℝ) : Prop :=
  ∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ), ∀ p, h ^ p * W ι p ≤ C * W ι₁ p
theorem hasMatrixRoumieuL1D_def (W : ℝ → ℕ → ℝ) :
    HasMatrixRoumieuL1D W = (∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ),
      ∀ p, h ^ p * W ι p ≤ C * W ι₁ p) := by rfl
@[simp, grind =] theorem hasMatrixRoumieuL1D_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixRoumieuL1D W ↔ ∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ),
      ∀ p, h ^ p * W ι p ≤ C * W ι₁ p := Iff.rfl

/-- 1D Beurling exponential absorption $(W_{(\mathrm{L})})$. -/
def HasMatrixBeurlingL1D (W : ℝ → ℕ → ℝ) : Prop :=
  ∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ), ∀ p, h ^ p * W ι₁ p ≤ C * W ι p
theorem hasMatrixBeurlingL1D_def (W : ℝ → ℕ → ℝ) :
    HasMatrixBeurlingL1D W = (∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ),
      ∀ p, h ^ p * W ι₁ p ≤ C * W ι p) := by rfl
@[simp, grind =] theorem hasMatrixBeurlingL1D_iff {W : ℝ → ℕ → ℝ} :
    HasMatrixBeurlingL1D W ↔ ∀ ι > 0, ∀ h > (0 : ℝ), ∃ ι₁ > 0, ∃ C > (0 : ℝ),
      ∀ p, h ^ p * W ι₁ p ≤ C * W ι p := Iff.rfl

/-- Roumieu matrix domination $\mathcal{M}\{\preceq\}\mathcal{N}$. -/
def MatrixRoumieuLe {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth (𝓜 ι) (𝓝' ι₁)
theorem matrixRoumieuLe_def {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) :
    MatrixRoumieuLe 𝓜 𝓝' = (∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth (𝓜 ι) (𝓝' ι₁)) := by rfl
@[simp, grind =] theorem matrixRoumieuLe_iff {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ} :
    MatrixRoumieuLe 𝓜 𝓝' ↔ ∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth (𝓜 ι) (𝓝' ι₁) := Iff.rfl

/-- Beurling matrix domination $\mathcal{M}(\preceq)\mathcal{N}$. -/
def MatrixBeurlingLe {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) : Prop :=
  ∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth (𝓜 ι₁) (𝓝' ι)
theorem matrixBeurlingLe_def {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) :
    MatrixBeurlingLe 𝓜 𝓝' = (∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth (𝓜 ι₁) (𝓝' ι)) := by rfl
@[simp, grind =] theorem matrixBeurlingLe_iff {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ} :
    MatrixBeurlingLe 𝓜 𝓝' ↔ ∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth (𝓜 ι₁) (𝓝' ι) := Iff.rfl

/-- Strong matrix domination $\mathcal{M} \vartriangleleft \mathcal{N}$. -/
def MatrixLittleO {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) : Prop :=
  ∀ ι > 0, ∀ ι₁ > 0, SeqLittleO (𝓜 ι) (𝓝' ι₁)
theorem matrixLittleO_def {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) :
    MatrixLittleO 𝓜 𝓝' = (∀ ι > 0, ∀ ι₁ > 0, SeqLittleO (𝓜 ι) (𝓝' ι₁)) := by rfl
@[simp, grind =] theorem matrixLittleO_iff {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ} :
    MatrixLittleO 𝓜 𝓝' ↔ ∀ ι > 0, ∀ ι₁ > 0, SeqLittleO (𝓜 ι) (𝓝' ι₁) := Iff.rfl

/-- Roumieu matrix equivalence $\mathcal{M}\{\approx\}\mathcal{N}$. -/
def MatrixRoumieuEquiv {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) : Prop :=
  MatrixRoumieuLe 𝓜 𝓝' ∧ MatrixRoumieuLe 𝓝' 𝓜
theorem matrixRoumieuEquiv_def {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) :
    MatrixRoumieuEquiv 𝓜 𝓝' = (MatrixRoumieuLe 𝓜 𝓝' ∧ MatrixRoumieuLe 𝓝' 𝓜) := by rfl
@[simp, grind =] theorem matrixRoumieuEquiv_iff {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ} :
    MatrixRoumieuEquiv 𝓜 𝓝' ↔ MatrixRoumieuLe 𝓜 𝓝' ∧ MatrixRoumieuLe 𝓝' 𝓜 := Iff.rfl

/-- Beurling matrix equivalence $\mathcal{M}(\approx)\mathcal{N}$. -/
def MatrixBeurlingEquiv {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) : Prop :=
  MatrixBeurlingLe 𝓜 𝓝' ∧ MatrixBeurlingLe 𝓝' 𝓜
theorem matrixBeurlingEquiv_def {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) :
    MatrixBeurlingEquiv 𝓜 𝓝' = (MatrixBeurlingLe 𝓜 𝓝' ∧ MatrixBeurlingLe 𝓝' 𝓜) := by rfl
@[simp, grind =] theorem matrixBeurlingEquiv_iff {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ} :
    MatrixBeurlingEquiv 𝓜 𝓝' ↔ MatrixBeurlingLe 𝓜 𝓝' ∧ MatrixBeurlingLe 𝓝' 𝓜 := Iff.rfl

/-- 1D Roumieu matrix domination $W\{\preceq\}V$. -/
def MatrixRoumieuLe1D (W V : ℝ → ℕ → ℝ) : Prop := ∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth1D (W ι) (V ι₁)
theorem matrixRoumieuLe1D_def (W V : ℝ → ℕ → ℝ) :
    MatrixRoumieuLe1D W V = (∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth1D (W ι) (V ι₁)) := by rfl
@[simp, grind =] theorem matrixRoumieuLe1D_iff {W V : ℝ → ℕ → ℝ} :
    MatrixRoumieuLe1D W V ↔ ∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth1D (W ι) (V ι₁) := Iff.rfl

/-- 1D Beurling matrix domination $W(\preceq)V$. -/
def MatrixBeurlingLe1D (W V : ℝ → ℕ → ℝ) : Prop := ∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth1D (W ι₁) (V ι)
theorem matrixBeurlingLe1D_def (W V : ℝ → ℕ → ℝ) :
    MatrixBeurlingLe1D W V = (∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth1D (W ι₁) (V ι)) := by rfl
@[simp, grind =] theorem matrixBeurlingLe1D_iff {W V : ℝ → ℕ → ℝ} :
    MatrixBeurlingLe1D W V ↔ ∀ ι > 0, ∃ ι₁ > 0, SeqLeGrowth1D (W ι₁) (V ι) := Iff.rfl

/-- 1D strong matrix domination $W \vartriangleleft V$. -/
def MatrixLittleO1D (W V : ℝ → ℕ → ℝ) : Prop := ∀ ι > 0, ∀ ι₁ > 0, SeqLittleO1D (W ι) (V ι₁)
theorem matrixLittleO1D_def (W V : ℝ → ℕ → ℝ) :
    MatrixLittleO1D W V = (∀ ι > 0, ∀ ι₁ > 0, SeqLittleO1D (W ι) (V ι₁)) := by rfl
@[simp, grind =] theorem matrixLittleO1D_iff {W V : ℝ → ℕ → ℝ} :
    MatrixLittleO1D W V ↔ ∀ ι > 0, ∀ ι₁ > 0, SeqLittleO1D (W ι) (V ι₁) := Iff.rfl

/-- 1D Roumieu matrix equivalence $W\{\approx\}V$. -/
def MatrixRoumieuEquiv1D (W V : ℝ → ℕ → ℝ) : Prop :=
  MatrixRoumieuLe1D W V ∧ MatrixRoumieuLe1D V W
theorem matrixRoumieuEquiv1D_def (W V : ℝ → ℕ → ℝ) :
    MatrixRoumieuEquiv1D W V = (MatrixRoumieuLe1D W V ∧ MatrixRoumieuLe1D V W) := by rfl
@[simp, grind =] theorem matrixRoumieuEquiv1D_iff {W V : ℝ → ℕ → ℝ} :
    MatrixRoumieuEquiv1D W V ↔ MatrixRoumieuLe1D W V ∧ MatrixRoumieuLe1D V W := Iff.rfl

/-- 1D Beurling matrix equivalence $W(\approx)V$. -/
def MatrixBeurlingEquiv1D (W V : ℝ → ℕ → ℝ) : Prop :=
  MatrixBeurlingLe1D W V ∧ MatrixBeurlingLe1D V W
theorem matrixBeurlingEquiv1D_def (W V : ℝ → ℕ → ℝ) :
    MatrixBeurlingEquiv1D W V = (MatrixBeurlingLe1D W V ∧ MatrixBeurlingLe1D V W) := by rfl
@[simp, grind =] theorem matrixBeurlingEquiv1D_iff {W V : ℝ → ℕ → ℝ} :
    MatrixBeurlingEquiv1D W V ↔ MatrixBeurlingLe1D W V ∧ MatrixBeurlingLe1D V W := Iff.rfl

/-- Irreflexivity of `MatrixLittleO` for weight matrices in dimension $d \ge 1$. -/
theorem not_matrixLittleO_self {d : ℕ} [NeZero d] {𝓜 : ℝ → MultiIndex d → ℝ}
    (h𝓜 : IsWeightMatrix 𝓜) : ¬ MatrixLittleO 𝓜 𝓜 :=
  fun h ↦ not_seqLittleO_self ((isWeightMatrix_iff.mp h𝓜).1 1 zero_lt_one)
    ((matrixLittleO_iff.mp h) 1 zero_lt_one 1 zero_lt_one)

/-- Irreflexivity of `MatrixLittleO1D` for 1D weight matrices. -/
theorem not_matrixLittleO1D_self {W : ℝ → ℕ → ℝ} (hW : IsWeightMatrix1D W) :
    ¬ MatrixLittleO1D W W :=
  fun h ↦ not_seqLittleO1D_self ((isWeightMatrix1D_iff.mp hW).1 1 zero_lt_one)
    ((matrixLittleO1D_iff.mp h) 1 zero_lt_one 1 zero_lt_one)

end WeightMatrices

end Papers.arxiv_2607_28112

end
