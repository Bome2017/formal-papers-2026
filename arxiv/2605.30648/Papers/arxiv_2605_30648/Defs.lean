module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Problem Formulation, `ℓ_p` / `(p → q)` Norms, and Smoothness Assumptions

Core norm, dual-norm, operator-norm, Hessian, and problem-assumption definitions for
`arXiv:2605.30648v1`: *Convergence of Steepest Descent and Adam under Non-Uniform Smoothness*
by Sharan Vaswani, Yifan Sun, and Reza Babanezhad.

## Main declarations

- **Norms & duality**: `lpNorm`, `abs_inner_le_lpNorm_mul_lpNorm`, `exists_unit_lpNorm_inner_eq`,
  `sSup_inner_unitBall_eq_lpNorm`, `lpNorm_le_of_forall_inner_le`.
- **Operator & Hessian norms**: `clmLpOpNorm`, `matrixToEuclideanCLM`, `matrixOpNorm`,
  `hessianCLM`, `hessianOpNorm`.
- **Standing assumptions**: `optVal`, `IsNonnegC2`, `IsNUS`, `IsNonUniformLojasiewicz`,
  `IsUniformLojasiewicz`, `IsGNUS`.

## Source correspondence

- `Sections/Problem.tex` (`\label{assn:non-negative}`, `\label{assn:nus}`, `\label{assn:pl}`).
- `Appendix/General-NUS.tex` (`\label{assn:gnus}`).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators Matrix
open Set Finset

/-! ### `ℓ_p` vector norms and induced `(p → q)` operator norms -/

section Norms

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The `ℓ_p` norm on `EuclideanSpace ℝ ι`, transported canonically from `PiLp p`. -/
noncomputable def lpNorm (p : ℝ≥0∞) (x : EuclideanSpace ℝ ι) : ℝ :=
  ‖WithLp.toLp p x.ofLp‖

theorem lpNorm_def (p : ℝ≥0∞) (x : EuclideanSpace ℝ ι) :
    lpNorm p x = ‖WithLp.toLp p x.ofLp‖ := by rfl

@[simp]
theorem lpNorm_zero (p : ℝ≥0∞) (hp : 1 ≤ p) : lpNorm p (0 : EuclideanSpace ℝ ι) = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  change ‖(0 : PiLp p (fun _ : ι ↦ ℝ))‖ = 0
  exact norm_zero

@[simp]
theorem lpNorm_two (x : EuclideanSpace ℝ ι) : lpNorm 2 x = ‖x‖ := by rfl

theorem lpNorm_one (x : EuclideanSpace ℝ ι) : lpNorm 1 x = ∑ i : ι, |x.ofLp i| := by
  simpa [lpNorm, Real.norm_eq_abs] using PiLp.norm_eq_of_L1 (WithLp.toLp 1 x.ofLp)

theorem lpNorm_top (x : EuclideanSpace ℝ ι) : lpNorm ∞ x = ⨆ i : ι, |x.ofLp i| := by
  simpa [lpNorm, Real.norm_eq_abs] using PiLp.norm_eq_ciSup (WithLp.toLp ∞ x.ofLp)

theorem lpNorm_eq_sum {p : ℝ≥0∞} (hp : 0 < p.toReal) (x : EuclideanSpace ℝ ι) :
    lpNorm p x = (∑ i : ι, |x.ofLp i| ^ p.toReal) ^ (1 / p.toReal) := by
  simpa [lpNorm, Real.norm_eq_abs] using PiLp.norm_eq_sum hp (WithLp.toLp p x.ofLp)

theorem lpNorm_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    0 ≤ lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_nonneg (WithLp.toLp p x.ofLp)

@[simp]
theorem lpNorm_neg (p : ℝ≥0∞) (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    lpNorm p (-x) = lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  change ‖-(WithLp.toLp p x.ofLp)‖ = ‖WithLp.toLp p x.ofLp‖
  exact norm_neg _

theorem lpNorm_smul {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    lpNorm p (c • x) = |c| * lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  change ‖c • WithLp.toLp p x.ofLp‖ = ‖c‖ * ‖WithLp.toLp p x.ofLp‖
  exact norm_smul c (WithLp.toLp p x.ofLp)

theorem lpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ ι) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_add_le (WithLp.toLp p x.ofLp) (WithLp.toLp p y.ofLp)

theorem lpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ ι) :
    lpNorm p (x - y) ≤ lpNorm p x + lpNorm p y := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_sub_le (WithLp.toLp p x.ofLp) (WithLp.toLp p y.ofLp)

theorem lpNorm_sub_comm {p : ℝ≥0∞} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ ι) :
    lpNorm p (x - y) = lpNorm p (y - x) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_sub_rev (WithLp.toLp p x.ofLp) (WithLp.toLp p y.ofLp)

theorem abs_lpNorm_sub_lpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ ι) :
    |lpNorm p x - lpNorm p y| ≤ lpNorm p (x - y) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact abs_norm_sub_norm_le (WithLp.toLp p x.ofLp) (WithLp.toLp p y.ofLp)

theorem lpNorm_eq_zero_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {x : EuclideanSpace ℝ ι} :
    lpNorm p x = 0 ↔ x = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  change ‖WithLp.toLp p x.ofLp‖ = 0 ↔ x = 0
  rw [norm_eq_zero]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 (WithLp.toLp_injective p h), fun h ↦ by simp [h]⟩

theorem abs_coord_le_lpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) (i : ι) :
    |x.ofLp i| ≤ lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa [lpNorm, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p x.ofLp) i

theorem lpNorm_top_le_iff {x : EuclideanSpace ℝ ι} {C : ℝ} (hC : 0 ≤ C) :
    lpNorm ∞ x ≤ C ↔ ∀ i : ι, |x.ofLp i| ≤ C := by
  constructor
  · intro h i
    exact (abs_coord_le_lpNorm le_top x i).trans h
  · intro h
    rw [lpNorm_top]
    rcases isEmpty_or_nonempty ι with hEmp | _
    · simp [hC]
    · exact ciSup_le h

theorem lpNorm_le_lpNorm_one {p : ℝ≥0∞} (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    lpNorm p x ≤ lpNorm 1 x := by
  classical
  have : Fact (1 ≤ p) := ⟨hp⟩
  calc lpNorm p x = lpNorm p (∑ i : ι, x.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
        congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
    _ ≤ ∑ i : ι, lpNorm p (x.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
        change ‖WithLp.toLp p (∑ i : ι, x.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp‖ ≤ _
        have hsum : WithLp.toLp p (∑ i : ι, x.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp =
            ∑ i : ι, WithLp.toLp p (x.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp := by
          ext j; simp
        rw [hsum]
        exact norm_sum_le univ fun i ↦
          WithLp.toLp p (x.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp
    _ = ∑ i : ι, |x.ofLp i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lpNorm_smul hp]
        have h1 : lpNorm p (EuclideanSpace.single i (1 : ℝ)) = 1 := by
          simp [lpNorm_def]
        rw [h1, mul_one]
    _ = lpNorm 1 x := (lpNorm_one x).symm

/-- Hölder's inequality for the standard inner product on `EuclideanSpace ℝ ι`. -/
theorem abs_inner_le_lpNorm_mul_lpNorm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x y : EuclideanSpace ℝ ι) :
    |⟪x, y⟫| ≤ lpNorm p x * lpNorm q y := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  calc |⟪x, y⟫| = |∑ i : ι, y.ofLp i * x.ofLp i| := by
        simp [PiLp.inner_apply, mul_comm]
    _ ≤ ∑ i : ι, |x.ofLp i| * |y.ofLp i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, mul_comm]
    _ ≤ lpNorm p x * lpNorm q y := by
        rcases eq_or_ne p ∞ with rfl | hp_top
        · have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
          subst hq
          rw [lpNorm_top, lpNorm_one, mul_comm]
          calc ∑ i : ι, |x.ofLp i| * |y.ofLp i|
              ≤ ∑ i : ι, lpNorm ∞ x * |y.ofLp i| := by
                gcongr with i
                exact abs_coord_le_lpNorm le_top x i
            _ = (∑ i : ι, |y.ofLp i|) * lpNorm ∞ x := by
                rw [← Finset.mul_sum, mul_comm, lpNorm_top]
        · rcases eq_or_ne q ∞ with rfl | hq_top
          · have hp : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
            subst hp
            rw [lpNorm_one, lpNorm_top]
            calc ∑ i : ι, |x.ofLp i| * |y.ofLp i|
                ≤ ∑ i : ι, |x.ofLp i| * lpNorm ∞ y := by
                  gcongr with i
                  exact abs_coord_le_lpNorm le_top y i
              _ = (∑ i : ι, |x.ofLp i|) * lpNorm ∞ y := by
                  rw [← Finset.sum_mul, lpNorm_top]
          · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1 (fun h ↦ hq_top
              ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mpr h.symm))
            have hpr_gt1 : 1 < p.toReal := by
              rw [← ENNReal.toReal_one]
              exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt1
            have hqr_pos : 0 < q.toReal :=
              ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq_top
            have hconj : p.toReal.HolderConjugate q.toReal := by
              rw [Real.holderConjugate_iff]
              refine ⟨hpr_gt1, ?_⟩
              have hinv := ENNReal.HolderConjugate.inv_add_inv_eq_one p q
              have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
              have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
              have hto := congrArg ENNReal.toReal hinv
              rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
                ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at hto
            rw [lpNorm_eq_sum (zero_lt_one.trans hpr_gt1), lpNorm_eq_sum hqr_pos]
            exact Real.inner_le_Lp_mul_Lq_of_nonneg univ hconj
              (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)

theorem inner_le_lpNorm_mul_lpNorm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ ≤ lpNorm p x * lpNorm q y :=
  (le_abs_self _).trans (abs_inner_le_lpNorm_mul_lpNorm hpq x y)

/-- Existence of a unit `ℓ_p` vector attaining `⟪d, z⟫ = ‖z‖_q` for Hölder conjugates `(p, q)`. -/
theorem exists_unit_lpNorm_inner_eq {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (z : EuclideanSpace ℝ ι) :
    ∃ d : EuclideanSpace ℝ ι, lpNorm p d ≤ 1 ∧ ⟪d, z⟫ = lpNorm q z := by
  classical
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  by_cases hz : z = 0
  · exact ⟨0, by simp [lpNorm_zero p hp1], by simp [hz, lpNorm_zero q hq1]⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    subst hq
    let d : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
      if 0 < z.ofLp i then 1 else if z.ofLp i < 0 then -1 else 0
    refine ⟨d, ?_, ?_⟩
    · rw [lpNorm_top]
      have : Nonempty ι := Classical.byContradiction fun hne ↦ hz <| by
        have hEmp : IsEmpty ι := not_nonempty_iff.mp hne
        ext i; exact hEmp.elim i
      refine ciSup_le fun i ↦ ?_
      dsimp [d]
      split_ifs <;> norm_num
    · rw [lpNorm_one, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [d]
      rcases lt_trichotomy 0 (z.ofLp i) with hpos | hzero | hneg
      · simp [hpos, abs_of_pos hpos]
      · simp [← hzero]
      · have hnotpos : ¬ (0 < z.ofLp i) := not_lt.mpr hneg.le
        simp [hnotpos, hneg, abs_of_neg hneg]
  · rcases eq_or_ne q ∞ with rfl | hq_top
    · have hp : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
      subst hp
      have hne : (univ : Finset ι).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hz; ext i; exact False.elim (Finset.notMem_empty i (h ▸ Finset.mem_univ i))
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ |z.ofLp i|
      let s : ℝ := if 0 ≤ z.ofLp i₀ then 1 else -1
      let d : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if i = i₀ then s else 0
      refine ⟨d, ?_, ?_⟩
      · rw [lpNorm_one]
        have hsum_d : ∑ i : ι, |d.ofLp i| = |s| := by
          calc ∑ i : ι, |d.ofLp i|
              = ∑ i : ι, if i = i₀ then |s| else 0 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp [d]; split_ifs <;> simp
            _ = |s| := by simp
        rw [hsum_d]
        dsimp [s]; split_ifs <;> norm_num
      · have hsup : lpNorm ∞ z = |z.ofLp i₀| := by
          apply le_antisymm
          · rw [lpNorm_top_le_iff (abs_nonneg _)]
            intro i
            rw [← hi₀]
            exact Finset.le_sup' (fun j ↦ |z.ofLp j|) (Finset.mem_univ i)
          · exact abs_coord_le_lpNorm le_top z i₀
        calc ⟪d, z⟫ = ∑ i : ι, z.ofLp i * (if i = i₀ then s else 0) := by
              simp [PiLp.inner_apply, d]
          _ = z.ofLp i₀ * s := by simp
          _ = |z.ofLp i₀| := by
              dsimp [s]
              split_ifs with h0
              · simp [abs_of_nonneg h0]
              · push Not at h0; simp [abs_of_neg h0]
          _ = lpNorm ∞ z := hsup.symm
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp_top
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq_top
      have hnorm_pos : 0 < lpNorm q z :=
        lt_of_le_of_ne (lpNorm_nonneg hq1 z) (Ne.symm <| (lpNorm_eq_zero_iff hq1).not.mpr hz)
      have hinv_add : 1 / p.toReal + 1 / q.toReal = 1 := by
        have hinv := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)
        rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.ne_zero p q))
          (ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.ne_zero q p)),
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one,
          ← one_div, ← one_div] at hinv
      have hqp : (q.toReal - 1) * p.toReal = q.toReal := by
        have hp0 : p.toReal ≠ 0 := hp_pos.ne'
        have hq0 : q.toReal ≠ 0 := hq_pos.ne'
        field_simp at hinv_add ⊢
        linarith
      let d : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
        (if 0 ≤ z.ofLp i then 1 else -1) *
          (|z.ofLp i| ^ (q.toReal - 1) / (lpNorm q z) ^ (q.toReal - 1))
      have hsum_z : ∑ i : ι, |z.ofLp i| ^ q.toReal = (lpNorm q z) ^ q.toReal := by
        rw [lpNorm_eq_sum hq_pos z, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      refine ⟨d, ?_, ?_⟩
      · rw [lpNorm_eq_sum hp_pos]
        have hd_abs : ∀ i : ι, |d.ofLp i| ^ p.toReal =
            |z.ofLp i| ^ q.toReal / (lpNorm q z) ^ q.toReal := fun i ↦ by
          have hs_abs : |(if 0 ≤ z.ofLp i then (1 : ℝ) else -1)| = 1 := by
            split_ifs <;> norm_num
          dsimp [d]
          rw [abs_mul, hs_abs, one_mul, abs_div,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            abs_of_nonneg (Real.rpow_nonneg hnorm_pos.le _),
            Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hnorm_pos.le _),
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hnorm_pos.le, hqp]
        simp_rw [hd_abs, ← Finset.sum_div, hsum_z,
          div_self (Real.rpow_pos_of_pos hnorm_pos _).ne', Real.one_rpow]
        exact le_rfl
      · have hterm : ∀ i : ι, z.ofLp i * d.ofLp i =
            |z.ofLp i| ^ q.toReal / (lpNorm q z) ^ (q.toReal - 1) := fun i ↦ by
          dsimp [d]
          have hz_sgn : z.ofLp i * (if 0 ≤ z.ofLp i then 1 else -1) = |z.ofLp i| := by
            split_ifs with h0
            · simp [abs_of_nonneg h0]
            · push Not at h0; simp [abs_of_neg h0]
          calc z.ofLp i * ((if 0 ≤ z.ofLp i then 1 else -1) *
                (|z.ofLp i| ^ (q.toReal - 1) / (lpNorm q z) ^ (q.toReal - 1)))
              = |z.ofLp i| * |z.ofLp i| ^ (q.toReal - 1) / (lpNorm q z) ^ (q.toReal - 1) := by
                rw [← mul_assoc, hz_sgn, mul_div_assoc]
            _ = |z.ofLp i| ^ q.toReal / (lpNorm q z) ^ (q.toReal - 1) := by
                congr 1
                rcases eq_or_lt_of_le (abs_nonneg (z.ofLp i)) with h0 | hpos
                · rw [← h0, zero_mul, Real.zero_rpow hq_pos.ne']
                · calc |z.ofLp i| * |z.ofLp i| ^ (q.toReal - 1)
                      = |z.ofLp i| ^ (1 : ℝ) * |z.ofLp i| ^ (q.toReal - 1) := by
                        rw [Real.rpow_one]
                    _ = |z.ofLp i| ^ (1 + (q.toReal - 1)) :=
                        (Real.rpow_add hpos 1 (q.toReal - 1)).symm
                    _ = |z.ofLp i| ^ q.toReal := by ring_nf
        have hinner : ⟪d, z⟫ = ∑ i : ι, z.ofLp i * d.ofLp i := by
          simp [PiLp.inner_apply]
        rw [hinner]
        simp_rw [hterm, ← Finset.sum_div, hsum_z]
        rw [div_eq_iff (Real.rpow_pos_of_pos hnorm_pos _).ne',
          ← Real.rpow_one_add' hnorm_pos.le (by linarith)]
        ring_nf

/-- Dual-norm variational characterization: `‖z‖_q = sup_{‖d‖_p ≤ 1} ⟪d, z⟫`. -/
theorem sSup_inner_unitBall_eq_lpNorm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (z : EuclideanSpace ℝ ι) :
    sSup ((fun d : EuclideanSpace ℝ ι ↦ ⟪d, z⟫) '' {d | lpNorm p d ≤ 1}) = lpNorm q z := by
  obtain ⟨d₀, hd₀_norm, hd₀_eq⟩ := exists_unit_lpNorm_inner_eq hpq z
  apply le_antisymm
  · refine csSup_le ⟨⟪d₀, z⟫, ⟨d₀, hd₀_norm, rfl⟩⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (inner_le_lpNorm_mul_lpNorm hpq d z).trans
      (mul_le_of_le_one_left (lpNorm_nonneg (ENNReal.HolderConjugate.one_le q p) z) hd)
  · rw [← hd₀_eq]
    refine le_csSup ⟨lpNorm q z, ?_⟩ ⟨d₀, hd₀_norm, rfl⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (inner_le_lpNorm_mul_lpNorm hpq d z).trans
      (mul_le_of_le_one_left (lpNorm_nonneg (ENNReal.HolderConjugate.one_le q p) z) hd)

theorem lpNorm_le_of_forall_inner_le {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {z : EuclideanSpace ℝ ι} {C : ℝ}
    (h : ∀ d : EuclideanSpace ℝ ι, lpNorm p d ≤ 1 → ⟪d, z⟫ ≤ C) :
    lpNorm q z ≤ C := by
  obtain ⟨d, hd, hdz⟩ := exists_unit_lpNorm_inner_eq hpq z
  exact hdz ▸ h d hd

/-- Induced `(p → q)` operator norm of a continuous linear map between finite-dimensional
coordinate spaces: `sup_{‖x‖_p ≤ 1} ‖T x‖_q`. -/
noncomputable def clmLpOpNorm (p q : ℝ≥0∞)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ ι ↦ lpNorm q (T x)) '' {x | lpNorm p x ≤ 1})

theorem clmLpOpNorm_def (p q : ℝ≥0∞)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    clmLpOpNorm p q T =
      sSup ((fun x : EuclideanSpace ℝ ι ↦ lpNorm q (T x)) '' {x | lpNorm p x ≤ 1}) := by rfl

private theorem bddAbove_image_lpNorm_unitBall {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    BddAbove ((fun x : EuclideanSpace ℝ ι ↦ lpNorm q (T x)) '' {x | lpNorm p x ≤ 1}) := by
  have htwo_le : ∀ x : EuclideanSpace ℝ ι, lpNorm p x ≤ 1 → ‖x‖ ≤ Real.sqrt (Fintype.card ι) := by
    intro x hx
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : ι, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := by
          gcongr with i
          have hi : |x.ofLp i| ≤ 1 := (abs_coord_le_lpNorm hp x i).trans hx
          rw [Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs]
          exact hi
      _ = Fintype.card ι := by simp
  refine ⟨(Fintype.card κ : ℝ) * (‖T‖ * Real.sqrt (Fintype.card ι)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc lpNorm q (T x) ≤ lpNorm 1 (T x) := lpNorm_le_lpNorm_one hq (T x)
    _ = ∑ j : κ, |(T x).ofLp j| := lpNorm_one (T x)
    _ ≤ ∑ _j : κ, ‖T x‖ := by
        gcongr with j
        simpa [lpNorm_two] using abs_coord_le_lpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2) (T x) j
    _ ≤ (Fintype.card κ : ℝ) * (‖T‖ * Real.sqrt (Fintype.card ι)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        gcongr
        exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left (htwo_le x hx) (norm_nonneg T))

theorem clmLpOpNorm_nonneg {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    0 ≤ clmLpOpNorm p q T := by
  have h0 : (0 : ℝ) ∈ (fun x : EuclideanSpace ℝ ι ↦ lpNorm q (T x)) '' {x | lpNorm p x ≤ 1} :=
    ⟨0, by simp [lpNorm_zero p hp], by simp [lpNorm_zero q hq]⟩
  exact le_csSup (bddAbove_image_lpNorm_unitBall hp hq T) h0

theorem clmLpOpNorm_le_iff {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} {C : ℝ} :
    clmLpOpNorm p q T ≤ C ↔ ∀ x : EuclideanSpace ℝ ι, lpNorm p x ≤ 1 → lpNorm q (T x) ≤ C := by
  constructor
  · intro h x hx
    exact (le_csSup (bddAbove_image_lpNorm_unitBall hp hq T) ⟨x, hx, rfl⟩).trans h
  · intro h
    refine csSup_le ⟨0, ⟨0, by simp [lpNorm_zero p hp], by simp [lpNorm_zero q hq]⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

theorem lpNorm_apply_le_clmLpOpNorm {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    lpNorm q (T x) ≤ clmLpOpNorm p q T * lpNorm p x := by
  by_cases hx0 : lpNorm p x = 0
  · have hx : x = 0 := (lpNorm_eq_zero_iff hp).mp hx0
    simp [hx, lpNorm_zero p hp, lpNorm_zero q hq]
  · have hx_pos : 0 < lpNorm p x := lt_of_le_of_ne (lpNorm_nonneg hp x) (Ne.symm hx0)
    let u : EuclideanSpace ℝ ι := (lpNorm p x)⁻¹ • x
    have hu : lpNorm p u ≤ 1 := by
      rw [lpNorm_smul hp, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    have hTu : lpNorm q (T u) ≤ clmLpOpNorm p q T :=
      le_csSup (bddAbove_image_lpNorm_unitBall hp hq T) ⟨u, hu, rfl⟩
    have hscale : T u = (lpNorm p x)⁻¹ • T x := map_smul T (lpNorm p x)⁻¹ x
    rw [hscale, lpNorm_smul hq, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_le_iff₀ hx_pos,
      mul_comm] at hTu
    exact hTu

theorem clmLpOpNorm_add_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (S T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    clmLpOpNorm p q (S + T) ≤ clmLpOpNorm p q S + clmLpOpNorm p q T := by
  rw [clmLpOpNorm_le_iff hp hq]
  intro x hx
  calc lpNorm q ((S + T) x) = lpNorm q (S x + T x) := rfl
    _ ≤ lpNorm q (S x) + lpNorm q (T x) := lpNorm_add_le hq (S x) (T x)
    _ ≤ clmLpOpNorm p q S * lpNorm p x + clmLpOpNorm p q T * lpNorm p x :=
        add_le_add (lpNorm_apply_le_clmLpOpNorm hp hq S x) (lpNorm_apply_le_clmLpOpNorm hp hq T x)
    _ ≤ clmLpOpNorm p q S + clmLpOpNorm p q T := add_le_add
        (mul_le_of_le_one_right (clmLpOpNorm_nonneg hp hq S) hx)
        (mul_le_of_le_one_right (clmLpOpNorm_nonneg hp hq T) hx)

theorem clmLpOpNorm_smul {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (c : ℝ)
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    clmLpOpNorm p q (c • T) = |c| * clmLpOpNorm p q T := by
  have hle : ∀ (a : ℝ) (S : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ),
      clmLpOpNorm p q (a • S) ≤ |a| * clmLpOpNorm p q S := fun a S ↦ by
    rw [clmLpOpNorm_le_iff hp hq]
    intro x hx
    calc lpNorm q ((a • S) x) = |a| * lpNorm q (S x) := lpNorm_smul hq a (S x)
      _ ≤ |a| * (clmLpOpNorm p q S * lpNorm p x) :=
          mul_le_mul_of_nonneg_left (lpNorm_apply_le_clmLpOpNorm hp hq S x) (abs_nonneg a)
      _ ≤ |a| * clmLpOpNorm p q S := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (clmLpOpNorm_nonneg hp hq S) hx) (abs_nonneg a)
  apply le_antisymm (hle c T)
  rcases eq_or_ne c 0 with rfl | hc
  · simp [clmLpOpNorm_nonneg hp hq (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)]
  · calc |c| * clmLpOpNorm p q T
        = |c| * clmLpOpNorm p q (c⁻¹ • (c • T)) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ ≤ |c| * (|c⁻¹| * clmLpOpNorm p q (c • T)) :=
          mul_le_mul_of_nonneg_left (hle c⁻¹ (c • T)) (abs_nonneg c)
      _ = clmLpOpNorm p q (c • T) := by
          rw [abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]

@[simp]
theorem clmLpOpNorm_two_two (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    clmLpOpNorm 2 2 T = ‖T‖ := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  apply le_antisymm
  · rw [clmLpOpNorm_le_iff h2 h2]
    intro x hx
    rw [lpNorm_two] at hx ⊢
    exact (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx)
  · refine ContinuousLinearMap.opNorm_le_bound T (clmLpOpNorm_nonneg h2 h2 T) fun x ↦ ?_
    simpa [lpNorm_two] using lpNorm_apply_le_clmLpOpNorm h2 h2 T x

/-- Continuous linear map `x ↦ A *ᵥ x` on `EuclideanSpace` (requiring no `DecidableEq`). -/
noncomputable def matrixToEuclideanCLM (A : Matrix κ ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun x y ↦ by
        ext j
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext j
        simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum] }

@[simp]
theorem matrixToEuclideanCLM_ofLp (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (matrixToEuclideanCLM A x).ofLp = A *ᵥ x.ofLp := by rfl

/-- Induced `(p → q)` operator norm of a matrix `A : Matrix κ ι ℝ`. -/
noncomputable def matrixOpNorm (p q : ℝ≥0∞) (A : Matrix κ ι ℝ) : ℝ :=
  clmLpOpNorm p q (matrixToEuclideanCLM A)

theorem matrixOpNorm_def (p q : ℝ≥0∞) (A : Matrix κ ι ℝ) :
    matrixOpNorm p q A = clmLpOpNorm p q (matrixToEuclideanCLM A) := by rfl

theorem matrixOpNorm_nonneg {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (A : Matrix κ ι ℝ) :
    0 ≤ matrixOpNorm p q A :=
  clmLpOpNorm_nonneg hp hq (matrixToEuclideanCLM A)

theorem matrixOpNorm_le_iff {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {A : Matrix κ ι ℝ} {C : ℝ} :
    matrixOpNorm p q A ≤ C ↔
      ∀ x : EuclideanSpace ℝ ι, lpNorm p x ≤ 1 → lpNorm q (matrixToEuclideanCLM A x) ≤ C :=
  clmLpOpNorm_le_iff hp hq

theorem lpNorm_matrixToEuclideanCLM_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    lpNorm q (matrixToEuclideanCLM A x) ≤ matrixOpNorm p q A * lpNorm p x :=
  lpNorm_apply_le_clmLpOpNorm hp hq (matrixToEuclideanCLM A) x

/-- The Hessian operator `∇² f(θ) = fderiv ℝ (gradient f) θ` on `EuclideanSpace ℝ ι`. -/
noncomputable def hessianCLM (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  fderiv ℝ (gradient f) θ

theorem hessianCLM_def (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    hessianCLM f θ = fderiv ℝ (gradient f) θ := by rfl

/-- The `(p → q)` operator norm `‖∇² f(θ)‖_{p → q}` of the Hessian of `f` at `θ`. -/
noncomputable def hessianOpNorm (p q : ℝ≥0∞) (f : EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  clmLpOpNorm p q (hessianCLM f θ)

theorem hessianOpNorm_def (p q : ℝ≥0∞) (f : EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    hessianOpNorm p q f θ = clmLpOpNorm p q (hessianCLM f θ) := by rfl

theorem hessianOpNorm_nonneg {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    0 ≤ hessianOpNorm p q f θ :=
  clmLpOpNorm_nonneg hp hq (hessianCLM f θ)

end Norms

/-! ### Standing problem assumptions (`Sections/Problem.tex`, `Appendix/General-NUS.tex`) -/

section Assumptions

variable {ι : Type*} [Fintype ι]

/-- Optimal objective value `f* := inf_θ f(θ)`. -/
noncomputable def optVal (f : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ⨅ θ : EuclideanSpace ℝ ι, f θ

omit [Fintype ι] in
theorem optVal_def (f : EuclideanSpace ℝ ι → ℝ) :
    optVal f = ⨅ θ : EuclideanSpace ℝ ι, f θ := by rfl

/-- Assumption 1 (`assn:non-negative`): `f` is twice continuously differentiable and
non-negative everywhere (`∀ θ, 0 ≤ f θ`). -/
def IsNonnegC2 (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ θ : EuclideanSpace ℝ ι, 0 ≤ f θ

@[simp]
theorem isNonnegC2_iff {f : EuclideanSpace ℝ ι → ℝ} :
    IsNonnegC2 f ↔ ContDiff ℝ 2 f ∧ ∀ θ : EuclideanSpace ℝ ι, 0 ≤ f θ := by rfl

theorem IsNonnegC2.contDiff {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) :
    ContDiff ℝ 2 f := hf.1

theorem IsNonnegC2.nonneg {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f)
    (θ : EuclideanSpace ℝ ι) : 0 ≤ f θ := hf.2 θ

theorem IsNonnegC2.bddBelow_range {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) :
    BddBelow (Set.range f) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact hf.nonneg θ⟩

theorem IsNonnegC2.optVal_nonneg {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) :
    0 ≤ optVal f :=
  le_ciInf hf.nonneg

theorem IsNonnegC2.optVal_le {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f)
    (θ : EuclideanSpace ℝ ι) : optVal f ≤ f θ :=
  ciInf_le hf.bddBelow_range θ

theorem IsNonnegC2.sub_optVal_nonneg {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f)
    (θ : EuclideanSpace ℝ ι) : 0 ≤ f θ - optVal f :=
  sub_nonneg.mpr (hf.optVal_le θ)

/-- Assumption 2 (`assn:nus`): `(H₀, H₁)` non-uniform smoothness with respect to Hölder
conjugate exponents `(p, q)` (`1/p + 1/q = 1`, `H₀ ≥ 0`, `H₁ ≥ 0`, and
`‖∇² f(θ)‖_{p → q} ≤ H₀ + H₁ f(θ)` for all `θ`). -/
def IsNUS (p q : ℝ≥0∞) (H₀ H₁ : ℝ) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  p.HolderConjugate q ∧ 0 ≤ H₀ ∧ 0 ≤ H₁ ∧
    ∀ θ : EuclideanSpace ℝ ι, hessianOpNorm p q f θ ≤ H₀ + H₁ * f θ

@[simp]
theorem isNUS_iff {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ} :
    IsNUS p q H₀ H₁ f ↔
      p.HolderConjugate q ∧ 0 ≤ H₀ ∧ 0 ≤ H₁ ∧
        ∀ θ : EuclideanSpace ℝ ι, hessianOpNorm p q f θ ≤ H₀ + H₁ * f θ := by rfl

/-- Assumption 3 (`assn:pl`, NL): non-uniform Łojasiewicz condition with exponent `τ ∈ (0, 1]`
and positive modulus function `μ(θ) > 0` satisfying `‖∇ f(θ)‖_q ≥ μ(θ) (f(θ) - f*)^τ`. -/
def IsNonUniformLojasiewicz (q : ℝ≥0∞) (τ : ℝ) (μ : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  τ ∈ Set.Ioc 0 1 ∧ (∀ θ : EuclideanSpace ℝ ι, 0 < μ θ) ∧
    ∀ θ : EuclideanSpace ℝ ι, μ θ * (f θ - optVal f) ^ τ ≤ lpNorm q (gradient f θ)

@[simp]
theorem isNonUniformLojasiewicz_iff {q : ℝ≥0∞} {τ : ℝ} {μ : EuclideanSpace ℝ ι → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} :
    IsNonUniformLojasiewicz q τ μ f ↔
      τ ∈ Set.Ioc 0 1 ∧ (∀ θ : EuclideanSpace ℝ ι, 0 < μ θ) ∧
        ∀ θ : EuclideanSpace ℝ ι, μ θ * (f θ - optVal f) ^ τ ≤ lpNorm q (gradient f θ) := by
  rfl

/-- Uniform Łojasiewicz condition (`assn:pl` with constant modulus `μ(θ) = μ > 0`). -/
def IsUniformLojasiewicz (q : ℝ≥0∞) (τ μ : ℝ) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsNonUniformLojasiewicz q τ (fun _ ↦ μ) f

@[simp]
theorem isUniformLojasiewicz_iff {q : ℝ≥0∞} {τ μ : ℝ} {f : EuclideanSpace ℝ ι → ℝ} :
    IsUniformLojasiewicz q τ μ f ↔
      τ ∈ Set.Ioc 0 1 ∧ 0 < μ ∧
        ∀ θ : EuclideanSpace ℝ ι, μ * (f θ - optVal f) ^ τ ≤ lpNorm q (gradient f θ) := by
  simp [IsUniformLojasiewicz]

/-- Assumption 4 (`assn:gnus`, `Appendix/General-NUS.tex`): `(L₀, L₁)` gradient-based
non-uniform smoothness (`1/p + 1/q = 1`, `L₀ ≥ 0`, `L₁ ≥ 0`, and
`‖∇² f(θ)‖_{p → q} ≤ L₀ + L₁ ‖∇ f(θ)‖_q` for all `θ`). -/
def IsGNUS (p q : ℝ≥0∞) (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  p.HolderConjugate q ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
    ∀ θ : EuclideanSpace ℝ ι, hessianOpNorm p q f θ ≤ L₀ + L₁ * lpNorm q (gradient f θ)

@[simp]
theorem isGNUS_iff {p q : ℝ≥0∞} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ} :
    IsGNUS p q L₀ L₁ f ↔
      p.HolderConjugate q ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ θ : EuclideanSpace ℝ ι, hessianOpNorm p q f θ ≤ L₀ + L₁ * lpNorm q (gradient f θ) := by
  rfl

end Assumptions

end Papers.arxiv_2605_30648
