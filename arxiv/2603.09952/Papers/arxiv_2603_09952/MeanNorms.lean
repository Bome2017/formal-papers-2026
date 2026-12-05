module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruihan Xu, Jiajin Li, and Yiping Lu, "On the Width Scaling of Neural Optimizers Under Matrix
Operator Norms I: Row/Column Normalization and Hyperparameter Transfer", arXiv:2603.09952 (v1),
https://arxiv.org/abs/2603.09952. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_09952/README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities

/-!
# Mean-Normalized `(p, mean)` Vector Norms (`arXiv:2603.09952v1`)

Formalization of the mean-normalized vector norms `‖x‖_{(p, mean)} = n^{-1/p} ‖x‖_p` (`1 ≤ p < ∞`)
and `‖x‖_{(∞, mean)} = ‖x‖_∞` on `ℝ^n`, together with monotonicity in `p` (`fact:pmean-monotone`),
general `(p, mean)` to `(q, mean)` norm comparison (`lemma:stnorm`), Hadamard-product bounds
(`lem:montomeannorm`), and mean-normalized Hölder inner-product bounds (`lem:mean-holder`).

## Main declarations

- `MeanLp`: normed vector space `ℝ^n` carrying the `(p, mean)` norm.
- `toMeanLp`, `meanLpEquiv`: canonical linear maps/equivalences with `Fin n → ℝ`.
- `norm_toMeanLp_one`, `norm_toMeanLp_two`, `norm_toMeanLp_top`: MAV, RMS, and max-norm
  specializations.
- `norm_ones_piLp`, `norm_ones_toMeanLp`: dimension growth of classical `ℓ_p` norms vs. width
  invariance of `(p, mean)` norms on the all-ones vector.
- `norm_toMeanLp_mono`: monotonicity `‖x‖_{(p, mean)} ≤ ‖x‖_{(q, mean)}` for `1 ≤ p ≤ q ≤ ∞`.
- `norm_toMeanLp_le_rpow_mul`: general `(p, mean)` vs `(q, mean)` comparison
  `‖x‖_{(p, mean)} ≤ n ^ max 0 (1 / q - 1 / p) * ‖x‖_{(q, mean)}`.
- `norm_toMeanLp_mul_le`: Hadamard product inequality
  `‖x * y‖_{(p, mean)} ≤ n ^ max 0 (2 / q - 1 / p) * ‖x‖_{(q, mean)} * ‖y‖_{(q, mean)}`.
- `abs_sum_mul_le_meanLp`: inner product inequality
  `|∑ i, x i * y i| ≤ n ^ max 1 (1 / p + 1 / q) * ‖x‖_{(p, mean)} * ‖y‖_{(q, mean)}`.

## Source correspondence

- `\label{eq:mean-norm}`: `MeanLp`, `norm_toMeanLp_one`, `norm_toMeanLp_two`, `norm_toMeanLp_top`
- `\label{fact:pmean-monotone}`: `norm_toMeanLp_mono`
- `\label{lemma:stnorm}`: `norm_toMeanLp_le_rpow_mul`
- `\label{lem:montomeannorm}`: `norm_toMeanLp_mul_le`
- `\label{lem:mean-holder}`: `abs_sum_mul_le_meanLp`
-/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace Papers.arxiv_2603_09952

/-- Mean-normalized `ℓ_p` vector space `ℝ^n` with norm `‖x‖_{(p, mean)} = n^{-1/p} ‖x‖_p` for
`1 ≤ p < ∞` and `‖x‖_{(∞, mean)} = ‖x‖_∞`. -/
structure MeanLp (p : ℝ≥0∞) (n : ℕ) where
  /-- Underlying coordinate vector in `Fin n → ℝ`. -/
  toFun : Fin n → ℝ

namespace MeanLp

@[ext]
theorem ext {p : ℝ≥0∞} {n : ℕ} {x y : MeanLp p n} (h : ∀ i, x.toFun i = y.toFun i) :
    x = y := by
  cases x
  cases y
  congr
  exact funext h

instance {p : ℝ≥0∞} {n : ℕ} : Zero (MeanLp p n) := ⟨⟨0⟩⟩
instance {p : ℝ≥0∞} {n : ℕ} : Add (MeanLp p n) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance {p : ℝ≥0∞} {n : ℕ} : Neg (MeanLp p n) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance {p : ℝ≥0∞} {n : ℕ} : Sub (MeanLp p n) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance {p : ℝ≥0∞} {n : ℕ} : SMul ℕ (MeanLp p n) := ⟨fun k x ↦ ⟨k • x.toFun⟩⟩
instance {p : ℝ≥0∞} {n : ℕ} : SMul ℤ (MeanLp p n) := ⟨fun k x ↦ ⟨k • x.toFun⟩⟩
instance {p : ℝ≥0∞} {n : ℕ} : SMul ℝ (MeanLp p n) := ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

@[simp] theorem zero_toFun {p : ℝ≥0∞} {n : ℕ} : (0 : MeanLp p n).toFun = 0 := rfl
@[simp] theorem add_toFun {p : ℝ≥0∞} {n : ℕ} (x y : MeanLp p n) :
    (x + y).toFun = x.toFun + y.toFun := rfl
@[simp] theorem neg_toFun {p : ℝ≥0∞} {n : ℕ} (x : MeanLp p n) : (-x).toFun = -x.toFun := rfl
@[simp] theorem sub_toFun {p : ℝ≥0∞} {n : ℕ} (x y : MeanLp p n) :
    (x - y).toFun = x.toFun - y.toFun := rfl
@[simp] theorem smul_toFun {p : ℝ≥0∞} {n : ℕ} (c : ℝ) (x : MeanLp p n) :
    (c • x).toFun = c • x.toFun := rfl

instance {p : ℝ≥0∞} {n : ℕ} : AddCommGroup (MeanLp p n) :=
  Function.Injective.addCommGroup MeanLp.toFun
    (fun _ _ h ↦ MeanLp.ext (congrFun h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {p : ℝ≥0∞} {n : ℕ} : Module ℝ (MeanLp p n) :=
  Function.Injective.module ℝ
    { toFun := MeanLp.toFun, map_add' := fun _ _ ↦ rfl, map_zero' := rfl }
    (fun _ _ h ↦ MeanLp.ext (congrFun h))
    (fun _ _ ↦ rfl)

noncomputable instance {p : ℝ≥0∞} {n : ℕ} : Norm (MeanLp p n) where
  norm x := (n : ℝ) ^ (-(p.toReal)⁻¹) * ‖WithLp.toLp p x.toFun‖

theorem norm_def {p : ℝ≥0∞} {n : ℕ} (x : MeanLp p n) :
    ‖x‖ = (n : ℝ) ^ (-(p.toReal)⁻¹) * ‖WithLp.toLp p x.toFun‖ := rfl

private theorem eq_of_norm_eq_zero_aux {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (x : MeanLp p n) (h : ‖x‖ = 0) : x = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · ext i
    exact Fin.elim0 i
  · rw [norm_def] at h
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ (-(p.toReal)⁻¹) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
    have hnorm : ‖WithLp.toLp p x.toFun‖ = 0 :=
      (mul_eq_zero.mp h).resolve_left hn_pos.ne'
    have hzero : WithLp.toLp p x.toFun = 0 := norm_eq_zero.mp hnorm
    ext i
    exact congrArg (fun v : PiLp p (fun _ : Fin n ↦ ℝ) ↦ v.ofLp i) hzero

theorem normSpaceCore (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    NormedSpace.Core ℝ (MeanLp p n) where
  norm_nonneg x := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (norm_nonneg _)
  norm_smul c x := by
    rw [norm_def, norm_def, smul_toFun]
    have h1 : WithLp.toLp p (c • x.toFun) = c • WithLp.toLp p x.toFun := rfl
    rw [h1, norm_smul, mul_left_comm]
  norm_triangle x y := by
    rw [norm_def, norm_def, norm_def, ← mul_add, add_toFun]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact norm_add_le (WithLp.toLp p x.toFun) (WithLp.toLp p y.toFun)
  norm_eq_zero_iff x :=
    ⟨eq_of_norm_eq_zero_aux x, fun h ↦ by subst h; simp [norm_def]⟩

noncomputable instance {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} : NormedAddCommGroup (MeanLp p n) :=
  NormedAddCommGroup.ofCore (normSpaceCore p n)

noncomputable instance {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} : NormedSpace ℝ (MeanLp p n) :=
  NormedSpace.ofCore (normSpaceCore p n)

end MeanLp

/-- Canonical linear equivalence `MeanLp p n ≃ₗ[ℝ] (Fin n → ℝ)`. -/
def meanLpEquiv (p : ℝ≥0∞) (n : ℕ) : MeanLp p n ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := MeanLp.toFun
  invFun := MeanLp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem meanLpEquiv_apply (p : ℝ≥0∞) (n : ℕ) (x : MeanLp p n) :
    meanLpEquiv p n x = x.toFun := rfl

@[simp] theorem meanLpEquiv_symm_apply (p : ℝ≥0∞) (n : ℕ) (x : Fin n → ℝ) :
    (meanLpEquiv p n).symm x = ⟨x⟩ := rfl

noncomputable instance {p : ℝ≥0∞} {n : ℕ} : FiniteDimensional ℝ (MeanLp p n) :=
  (meanLpEquiv p n).symm.finiteDimensional

/-- Canonical linear map embedding `Fin n → ℝ` into `MeanLp p n`. -/
def toMeanLp (p : ℝ≥0∞) {n : ℕ} : (Fin n → ℝ) →ₗ[ℝ] MeanLp p n where
  toFun x := ⟨x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toMeanLp_toFun (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) :
    (toMeanLp p x).toFun = x := rfl

@[simp] theorem ofMeanLp_toFun (p : ℝ≥0∞) {n : ℕ} (x : MeanLp p n) :
    toMeanLp p x.toFun = x := rfl

theorem norm_toMeanLp_eq_mul_piLp (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) :
    ‖toMeanLp p x‖ = (n : ℝ) ^ (-(p.toReal)⁻¹) * ‖WithLp.toLp p x‖ := rfl

@[simp]
theorem norm_toMeanLp_zero_dim (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Fin 0 → ℝ) :
    ‖toMeanLp p x‖ = 0 := by
  have hx : toMeanLp p x = 0 := by
    ext i
    exact Fin.elim0 i
  rw [hx, norm_zero]

@[simp]
theorem norm_toMeanLp_top {n : ℕ} (x : Fin n → ℝ) :
    ‖toMeanLp ⊤ x‖ = ‖WithLp.toLp ⊤ x‖ := by
  simp [norm_toMeanLp_eq_mul_piLp]

theorem norm_toMeanLp_eq_sum {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ⊤) {n : ℕ} (x : Fin n → ℝ) :
    ‖toMeanLp p x‖ = (n : ℝ) ^ (-(p.toReal)⁻¹) * (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
  rw [norm_toMeanLp_eq_mul_piLp, PiLp.norm_eq_sum hp_pos]
  simp

theorem norm_piLp_eq_rpow_mul_meanLp {p : ℝ≥0∞} {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ‖WithLp.toLp p x‖ = (n : ℝ) ^ (1 / p.toReal) * ‖toMeanLp p x‖ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [norm_toMeanLp_eq_mul_piLp, ← mul_assoc, ← Real.rpow_add hn]
  simp

/-- Monotonicity of `(p, mean)` norms:
for `1 ≤ p ≤ q ≤ ∞`, `‖x‖_{(p, mean)} ≤ ‖x‖_{(q, mean)}`. -/
theorem norm_toMeanLp_mono {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {n : ℕ} (x : Fin n → ℝ) :
    ‖toMeanLp p x‖ ≤ ‖toMeanLp q x‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hp.trans hpq⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rcases eq_or_ne q ⊤ with rfl | hqTop
    · rcases eq_or_ne p ⊤ with rfl | hpTop
      · exact le_rfl
      · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
        rw [norm_toMeanLp_eq_sum hp0 hpTop, norm_toMeanLp_top]
        have h_term : ∀ i : Fin n, |x i| ^ p.toReal ≤ ‖WithLp.toLp ⊤ x‖ ^ p.toReal := fun i ↦ by
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
          have hle := PiLp.norm_apply_le (WithLp.toLp (p := ⊤) x) i
          simpa using hle
        have hsum : ∑ i : Fin n, |x i| ^ p.toReal ≤ (n : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p.toReal := by
          calc ∑ i : Fin n, |x i| ^ p.toReal
              ≤ ∑ _i : Fin n, ‖WithLp.toLp ⊤ x‖ ^ p.toReal :=
                Finset.sum_le_sum (fun i _ ↦ h_term i)
            _ = (n : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p.toReal := by
                simp [Finset.sum_const, nsmul_eq_mul]
        calc (n : ℝ) ^ (-(p.toReal)⁻¹) * (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal)
            ≤ (n : ℝ) ^ (-(p.toReal)⁻¹) *
                ((n : ℝ) * ‖WithLp.toLp ⊤ x‖ ^ p.toReal) ^ (1 / p.toReal) := by
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
                  hsum (one_div_nonneg.mpr hp_pos.le))
                (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (-(p.toReal)⁻¹) *
                ((n : ℝ) ^ (1 / p.toReal) * (‖WithLp.toLp ⊤ x‖ ^ p.toReal) ^ (1 / p.toReal)) := by
              rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg (norm_nonneg _) _)]
          _ = ‖WithLp.toLp ⊤ x‖ := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
                ← mul_assoc, ← Real.rpow_add hn_pos, one_div, neg_add_cancel, Real.rpow_zero,
                one_mul]
    · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
      have hpTop : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hqTop)).ne
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
      have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqTop hpq
      rw [norm_toMeanLp_eq_sum hp0 hpTop, norm_toMeanLp_eq_sum hq0 hqTop]
      have hratio : 1 ≤ q.toReal / p.toReal := (one_le_div hp_pos).mpr hpq_real
      have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun i : Fin n ↦ |x i| ^ p.toReal)
        (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
        (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hratio
      have hrhs_eq : (∑ i : Fin n, (n : ℝ)⁻¹ * (|x i| ^ p.toReal) ^ (q.toReal / p.toReal)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, |x i| ^ q.toReal := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne']
      rw [hrhs_eq] at hjensen
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ ↦
          mul_nonneg (inv_nonneg.mpr hn_pos.le) (Real.rpow_nonneg (abs_nonneg _) _))) _)
        hjensen (one_div_nonneg.mpr hq_pos.le)
      have hexp_l : (q.toReal / p.toReal) * (1 / q.toReal) = 1 / p.toReal := by
        field_simp
      rw [← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦
          mul_nonneg (inv_nonneg.mpr hn_pos.le) (Real.rpow_nonneg (abs_nonneg _) _))),
        hexp_l, ← Finset.mul_sum,
        Real.mul_rpow (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
        Real.mul_rpow (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
        Real.inv_rpow hn_pos.le, Real.inv_rpow hn_pos.le,
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hn_pos.le] at hpow
      simpa only [one_div] using hpow

private theorem piLp_norm_anti {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp q x‖ := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have : Fact (1 ≤ p) := ⟨hq.trans hqp⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : (WithLp.toLp p x : PiLp p (fun _ : Fin 0 ↦ ℝ)) = 0 := Subsingleton.elim _ _
    have h2 : (WithLp.toLp q x : PiLp q (fun _ : Fin 0 ↦ ℝ)) = 0 := Subsingleton.elim _ _
    rw [h1, h2, norm_zero, norm_zero]
  · have h_ne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    rcases eq_or_ne p ⊤ with rfl | hpTop
    · rcases eq_or_ne q ⊤ with rfl | hqTop
      · exact le_rfl
      · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
        rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_sum hq_pos]
        refine ciSup_le fun i ↦ ?_
        have hle : |x i| ^ q.toReal ≤ ∑ j : Fin n, |x j| ^ q.toReal :=
          Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
        calc ‖(WithLp.toLp (p := ⊤) x).ofLp i‖
            = |x i| := rfl
          _ = (|x i| ^ q.toReal) ^ (1 / q.toReal) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
          _ ≤ (∑ j : Fin n, |x j| ^ q.toReal) ^ (1 / q.toReal) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle
                (one_div_nonneg.mpr hq_pos.le)
          _ = (∑ j : Fin n, ‖(WithLp.toLp (p := q) x).ofLp j‖ ^ q.toReal) ^ (1 / q.toReal) := rfl
    · have hqTop : q ≠ ⊤ := (hqp.trans_lt (lt_top_iff_ne_top.mpr hpTop)).ne
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (hq.trans hqp)).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
      have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hpTop hqp
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hq_pos]
      exact Real.Lq_le_Lp_of_nonneg Finset.univ (fun i _ ↦ abs_nonneg (x i)) hq_pos hqp_real

/-- General `(p, mean)` vs `(q, mean)` norm comparison:
for `1 ≤ p, q ≤ ∞`, `‖x‖_{(p, mean)} ≤ n ^ max 0 (1 / q - 1 / p) * ‖x‖_{(q, mean)}`. -/
theorem norm_toMeanLp_le_rpow_mul {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {n : ℕ} (x : Fin n → ℝ) :
    ‖toMeanLp p x‖ ≤ (n : ℝ) ^ max 0 (1 / q.toReal - 1 / p.toReal) * ‖toMeanLp q x‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hq⟩
  rcases le_or_gt p q with hpq | hqp
  · have hsub : 1 / q.toReal - 1 / p.toReal ≤ 0 := by
      rcases eq_or_ne q ⊤ with rfl | hqTop
      · simp
      · have hpTop : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hqTop)).ne
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpTop
        have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqTop hpq
        exact sub_nonpos.mpr (one_div_le_one_div_of_le hp_pos hpq_real)
    rw [max_eq_left hsub, Real.rpow_zero, one_mul]
    exact norm_toMeanLp_mono hp hpq x
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hqTop : q ≠ ⊤ := (hqp.trans_le le_top).ne
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqTop
      have hnonneg : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
        rcases eq_or_ne p ⊤ with rfl | hpTop
        · simp [hq_pos.le]
        · have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hpTop hqp.le
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos hqp_real)
      rw [max_eq_right hnonneg, norm_toMeanLp_eq_mul_piLp p x, norm_toMeanLp_eq_mul_piLp q x]
      have hmono : ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp q x‖ := piLp_norm_anti hq hqp.le x
      calc (n : ℝ) ^ (-(p.toReal)⁻¹) * ‖WithLp.toLp p x‖
          ≤ (n : ℝ) ^ (-(p.toReal)⁻¹) * ‖WithLp.toLp q x‖ :=
            mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (1 / q.toReal - 1 / p.toReal) *
              ((n : ℝ) ^ (-(q.toReal)⁻¹) * ‖WithLp.toLp q x‖) := by
            rw [← mul_assoc, ← Real.rpow_add hn_pos]
            congr 2
            simp only [one_div]
            ring

/-- Hadamard-product bound under `(p, mean)` and `(q, mean)` norms:
for `1 ≤ p, q ≤ ∞`,
`‖x * y‖_{(p, mean)} ≤ n ^ max 0 (2 / q - 1 / p) * ‖x‖_{(q, mean)} * ‖y‖_{(q, mean)}`. -/
theorem norm_toMeanLp_mul_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {n : ℕ} (x y : Fin n → ℝ) :
    ‖toMeanLp p (x * y)‖ ≤
      (n : ℝ) ^ max 0 (2 / q.toReal - 1 / p.toReal) * ‖toMeanLp q x‖ * ‖toMeanLp q y‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hq⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h_ne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rcases eq_or_ne p ⊤ with rfl | hpTop
    · have htop_prod : ‖toMeanLp ⊤ (x * y)‖ ≤ ‖toMeanLp ⊤ x‖ * ‖toMeanLp ⊤ y‖ := by
        rw [norm_toMeanLp_top, norm_toMeanLp_top, norm_toMeanLp_top, PiLp.norm_eq_ciSup]
        refine ciSup_le fun i ↦ ?_
        calc ‖(WithLp.toLp (p := ⊤) (x * y)).ofLp i‖
            = |x i| * |y i| := abs_mul _ _
          _ ≤ ‖WithLp.toLp (p := ⊤) x‖ * ‖WithLp.toLp (p := ⊤) y‖ := by
              refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
              · simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) x) i
              · simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) y) i
      have hx := norm_toMeanLp_le_rpow_mul (p := ⊤) (q := q) le_top hq x
      have hy := norm_toMeanLp_le_rpow_mul (p := ⊤) (q := q) le_top hq y
      have hq_nonneg : 0 ≤ 1 / q.toReal := one_div_nonneg.mpr ENNReal.toReal_nonneg
      simp only [ENNReal.toReal_top, div_zero, sub_zero, max_eq_right hq_nonneg] at hx hy
      have h2q : 0 ≤ 2 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal := by
        simp [div_nonneg zero_le_two ENNReal.toReal_nonneg]
      rw [max_eq_right h2q]
      calc ‖toMeanLp ⊤ (x * y)‖
          ≤ ‖toMeanLp ⊤ x‖ * ‖toMeanLp ⊤ y‖ := htop_prod
        _ ≤ ((n : ℝ) ^ (1 / q.toReal) * ‖toMeanLp q x‖) *
              ((n : ℝ) ^ (1 / q.toReal) * ‖toMeanLp q y‖) :=
            mul_le_mul hx hy (norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (norm_nonneg _))
        _ = (n : ℝ) ^ (2 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal) *
              ‖toMeanLp q x‖ * ‖toMeanLp q y‖ := by
            have hexp : 1 / q.toReal + 1 / q.toReal = 2 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal := by
              simp; ring
            rw [← hexp, Real.rpow_add hn_pos]
            ring
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
      have h2p_ge_one : 1 ≤ 2 * p :=
        le_mul_of_one_le_of_le (by norm_num) hp
      have : Fact (1 ≤ 2 * p) := ⟨h2p_ge_one⟩
      have hcs : ‖toMeanLp p (x * y)‖ ≤ ‖toMeanLp (2 * p) x‖ * ‖toMeanLp (2 * p) y‖ := by
        have h2pTop : 2 * p ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hpTop
        have h2p0 : 2 * p ≠ 0 := (zero_lt_one.trans_le h2p_ge_one).ne'
        rw [norm_toMeanLp_eq_sum hp0 hpTop, norm_toMeanLp_eq_sum h2p0 h2pTop,
          norm_toMeanLp_eq_sum h2p0 h2pTop]
        have hsum_cs : ∑ i : Fin n, |(x * y) i| ^ p.toReal ≤
            (∑ i : Fin n, |x i| ^ (2 * p).toReal) ^ (1 / 2 : ℝ) *
              (∑ i : Fin n, |y i| ^ (2 * p).toReal) ^ (1 / 2 : ℝ) := by
          have h_eq1 : ∀ i : Fin n, |(x * y) i| ^ p.toReal =
              (|x i| ^ p.toReal) * (|y i| ^ p.toReal) := fun i ↦ by
            simp [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
          have h_eq2 : ∀ i : Fin n, |(|x i| ^ p.toReal)| ^ (2 : ℝ) =
              |x i| ^ (2 * p).toReal := fun i ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _), ENNReal.toReal_mul]
            norm_num [mul_comm]
          have h_eq3 : ∀ i : Fin n, |(|y i| ^ p.toReal)| ^ (2 : ℝ) =
              |y i| ^ (2 * p).toReal := fun i ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _), ENNReal.toReal_mul]
            norm_num [mul_comm]
          simp_rw [h_eq1]
          have hc := Real.inner_le_Lp_mul_Lq Finset.univ
            (fun i : Fin n ↦ |x i| ^ p.toReal) (fun i : Fin n ↦ |y i| ^ p.toReal)
            Real.HolderConjugate.two_two
          simpa [h_eq2, h_eq3] using hc
        have hrpow := Real.rpow_le_rpow
          (Finset.sum_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
          hsum_cs (one_div_nonneg.mpr hp_pos.le)
        have hexp_half : (1 / 2 : ℝ) * (1 / p.toReal) = 1 / (2 * p).toReal := by
          rw [ENNReal.toReal_mul]
          norm_num
          ring
        have h_n_split : (n : ℝ) ^ (-(p.toReal)⁻¹) =
            (n : ℝ) ^ (-((2 * p).toReal)⁻¹) * (n : ℝ) ^ (-((2 * p).toReal)⁻¹) := by
          rw [← Real.rpow_add hn_pos, ENNReal.toReal_mul]
          congr 1
          norm_num
          ring
        calc (n : ℝ) ^ (-(p.toReal)⁻¹) * (∑ i : Fin n, |(x * y) i| ^ p.toReal) ^ (1 / p.toReal)
            ≤ (n : ℝ) ^ (-(p.toReal)⁻¹) *
                (((∑ i : Fin n, |x i| ^ (2 * p).toReal) ^ (1 / 2 : ℝ) *
                  (∑ i : Fin n, |y i| ^ (2 * p).toReal) ^ (1 / 2 : ℝ)) ^ (1 / p.toReal)) :=
              mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hn_pos.le _)
          _ = ((n : ℝ) ^ (-((2 * p).toReal)⁻¹) *
                  (∑ i : Fin n, |x i| ^ (2 * p).toReal) ^ (1 / (2 * p).toReal)) *
                ((n : ℝ) ^ (-((2 * p).toReal)⁻¹) *
                  (∑ i : Fin n, |y i| ^ (2 * p).toReal) ^ (1 / (2 * p).toReal)) := by
              rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ ↦
                    Real.rpow_nonneg (abs_nonneg _) _)) _)
                  (Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ ↦
                    Real.rpow_nonneg (abs_nonneg _) _)) _),
                ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
                ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
                hexp_half, h_n_split]
              ring
      have hx := norm_toMeanLp_le_rpow_mul h2p_ge_one hq x
      have hy := norm_toMeanLp_le_rpow_mul h2p_ge_one hq y
      have hmax : 2 * max 0 (1 / q.toReal - 1 / (2 * p).toReal) =
          max 0 (2 / q.toReal - 1 / p.toReal) := by
        rw [mul_max_of_nonneg _ _ zero_le_two, mul_zero]
        congr 1
        rw [ENNReal.toReal_mul]
        norm_num
        ring
      calc ‖toMeanLp p (x * y)‖
          ≤ ‖toMeanLp (2 * p) x‖ * ‖toMeanLp (2 * p) y‖ := hcs
        _ ≤ ((n : ℝ) ^ max 0 (1 / q.toReal - 1 / (2 * p).toReal) * ‖toMeanLp q x‖) *
              ((n : ℝ) ^ max 0 (1 / q.toReal - 1 / (2 * p).toReal) * ‖toMeanLp q y‖) :=
            mul_le_mul hx hy (norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (norm_nonneg _))
        _ = (n : ℝ) ^ max 0 (2 / q.toReal - 1 / p.toReal) *
              ‖toMeanLp q x‖ * ‖toMeanLp q y‖ := by
            set e := max 0 (1 / q.toReal - 1 / (2 * p).toReal)
            calc ((n : ℝ) ^ e * ‖toMeanLp q x‖) * ((n : ℝ) ^ e * ‖toMeanLp q y‖)
                = ((n : ℝ) ^ e * (n : ℝ) ^ e) * ‖toMeanLp q x‖ * ‖toMeanLp q y‖ := by ring
              _ = (n : ℝ) ^ (e + e) * ‖toMeanLp q x‖ * ‖toMeanLp q y‖ := by
                  rw [← Real.rpow_add hn_pos]
              _ = (n : ℝ) ^ (2 * e) * ‖toMeanLp q x‖ * ‖toMeanLp q y‖ := by rw [two_mul]
              _ = (n : ℝ) ^ max 0 (2 / q.toReal - 1 / p.toReal) *
                    ‖toMeanLp q x‖ * ‖toMeanLp q y‖ := by rw [hmax]

/-- Inner-product Hölder inequality under `(p, mean)` and `(q, mean)` norms: for `1 ≤ p, q ≤ ∞`,
`|∑ i, x i * y i| ≤ n ^ max 1 (1 / p + 1 / q) * ‖x‖_{(p, mean)} * ‖y‖_{(q, mean)}`. -/
theorem abs_sum_mul_le_meanLp {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {n : ℕ} (x y : Fin n → ℝ) :
    |∑ i, x i * y i| ≤
      (n : ℝ) ^ max 1 (1 / p.toReal + 1 / q.toReal) * ‖toMeanLp p x‖ * ‖toMeanLp q y‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hq⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have h_conj : ∃ pStar : ℝ≥0∞, 1 ≤ pStar ∧
        1 / p.toReal + 1 / pStar.toReal = 1 ∧
        |∑ i, x i * y i| ≤ (n : ℝ) * ‖toMeanLp p x‖ * ‖toMeanLp pStar y‖ := by
      rcases eq_or_ne p ⊤ with rfl | hpTop
      · refine ⟨1, le_rfl, by simp, ?_⟩
        rw [norm_toMeanLp_top, norm_toMeanLp_eq_sum one_ne_zero ENNReal.one_ne_top]
        have h1 : (n : ℝ) * ‖WithLp.toLp (p := ⊤) x‖ *
            ((n : ℝ) ^ (-(1 : ℝ≥0∞).toReal⁻¹) *
              (∑ i : Fin n, |y i| ^ (1 : ℝ≥0∞).toReal) ^ (1 / (1 : ℝ≥0∞).toReal)) =
            ‖WithLp.toLp (p := ⊤) x‖ * ∑ i : Fin n, |y i| := by
          simp only [ENNReal.toReal_one, inv_one, Real.rpow_neg_one, Real.rpow_one, div_one]
          calc (n : ℝ) * ‖WithLp.toLp (p := ⊤) x‖ * ((n : ℝ)⁻¹ * ∑ i : Fin n, |y i|)
              = ((n : ℝ) * (n : ℝ)⁻¹) *
                  (‖WithLp.toLp (p := ⊤) x‖ * ∑ i : Fin n, |y i|) := by ring
            _ = ‖WithLp.toLp (p := ⊤) x‖ * ∑ i : Fin n, |y i| := by
                rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
        rw [h1]
        calc |∑ i : Fin n, x i * y i|
            ≤ ∑ i : Fin n, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin n, |x i| * |y i| := by simp [abs_mul]
          _ ≤ ∑ i : Fin n, ‖WithLp.toLp (p := ⊤) x‖ * |y i| := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) x) i
          _ = ‖WithLp.toLp (p := ⊤) x‖ * ∑ i : Fin n, |y i| := (Finset.mul_sum _ _ _).symm
      · rcases eq_or_ne p 1 with rfl | hp1
        · refine ⟨⊤, le_top, by simp, ?_⟩
          rw [norm_toMeanLp_top, norm_toMeanLp_eq_sum one_ne_zero ENNReal.one_ne_top]
          have h1 : (n : ℝ) *
              ((n : ℝ) ^ (-(1 : ℝ≥0∞).toReal⁻¹) *
                (∑ i : Fin n, |x i| ^ (1 : ℝ≥0∞).toReal) ^ (1 / (1 : ℝ≥0∞).toReal)) *
              ‖WithLp.toLp (p := ⊤) y‖ =
              (∑ i : Fin n, |x i|) * ‖WithLp.toLp (p := ⊤) y‖ := by
            simp only [ENNReal.toReal_one, inv_one, Real.rpow_neg_one, Real.rpow_one, div_one]
            calc (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |x i|) * ‖WithLp.toLp (p := ⊤) y‖
                = ((n : ℝ) * (n : ℝ)⁻¹) *
                    ((∑ i : Fin n, |x i|) * ‖WithLp.toLp (p := ⊤) y‖) := by ring
              _ = (∑ i : Fin n, |x i|) * ‖WithLp.toLp (p := ⊤) y‖ := by
                  rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
          rw [h1]
          calc |∑ i : Fin n, x i * y i|
              ≤ ∑ i : Fin n, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : Fin n, |x i| * |y i| := by simp [abs_mul]
            _ ≤ ∑ i : Fin n, |x i| * ‖WithLp.toLp (p := ⊤) y‖ := by
                refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) y) i
            _ = (∑ i : Fin n, |x i|) * ‖WithLp.toLp (p := ⊤) y‖ := (Finset.sum_mul _ _ _).symm
        · have hp_gt : 1 < p.toReal :=
            (ENNReal.toReal_strict_mono hpTop (lt_of_le_of_ne hp (Ne.symm hp1))).trans_eq'
              ENNReal.toReal_one
          have hc : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
            Real.HolderConjugate.conjExponent hp_gt
          set pStar : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
          have hpStar_ge : 1 ≤ pStar :=
            ENNReal.one_le_ofReal.mpr (le_of_lt hc.symm.lt)
          have hpStarTop : pStar ≠ ⊤ := ENNReal.ofReal_ne_top
          have hpStar0 : pStar ≠ 0 := (zero_lt_one.trans_le hpStar_ge).ne'
          have hpStar_real : pStar.toReal = p.toReal / (p.toReal - 1) :=
            ENNReal.toReal_ofReal hc.symm.nonneg
          have h_inv_sum : 1 / p.toReal + 1 / pStar.toReal = 1 := by
            rw [hpStar_real]
            simpa only [one_div] using hc.inv_add_inv_eq_one
          refine ⟨pStar, hpStar_ge, h_inv_sum, ?_⟩
          rw [norm_toMeanLp_eq_sum hp0 hpTop, norm_toMeanLp_eq_sum hpStar0 hpStarTop]
          have hn_prod :
              (n : ℝ) * (n : ℝ) ^ (-(p.toReal)⁻¹) * (n : ℝ) ^ (-(pStar.toReal)⁻¹) = 1 := by
            calc (n : ℝ) * (n : ℝ) ^ (-(p.toReal)⁻¹) * (n : ℝ) ^ (-(pStar.toReal)⁻¹)
                = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(p.toReal)⁻¹)) *
                    (n : ℝ) ^ (-(pStar.toReal)⁻¹) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((1 : ℝ) + -(p.toReal)⁻¹ + -(pStar.toReal)⁻¹) := by
                  rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              _ = (n : ℝ) ^ (0 : ℝ) := by
                  congr 1
                  simp only [← one_div]
                  linarith
              _ = 1 := Real.rpow_zero _
          calc |∑ i : Fin n, x i * y i|
              ≤ ∑ i : Fin n, |x i| * |y i| := by
                simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i ↦ x i * y i) Finset.univ
            _ ≤ (∑ i : Fin n, |x i| ^ p.toReal) ^ (1 / p.toReal) *
                  (∑ i : Fin n, |y i| ^ pStar.toReal) ^ (1 / pStar.toReal) := by
                have hhol := Real.inner_le_Lp_mul_Lq Finset.univ
                  (fun i : Fin n ↦ |x i|) (fun i : Fin n ↦ |y i|)
                  (hpStar_real ▸ hc)
                simpa using hhol
            _ = (n : ℝ) * ((n : ℝ) ^ (-(p.toReal)⁻¹) *
                    (∑ i : Fin n, |x i| ^ p.toReal) ^ (1 / p.toReal)) *
                  ((n : ℝ) ^ (-(pStar.toReal)⁻¹) *
                    (∑ i : Fin n, |y i| ^ pStar.toReal) ^ (1 / pStar.toReal)) := by
                calc (∑ i : Fin n, |x i| ^ p.toReal) ^ (1 / p.toReal) *
                      (∑ i : Fin n, |y i| ^ pStar.toReal) ^ (1 / pStar.toReal)
                    = 1 * ((∑ i : Fin n, |x i| ^ p.toReal) ^ (1 / p.toReal) *
                        (∑ i : Fin n, |y i| ^ pStar.toReal) ^ (1 / pStar.toReal)) :=
                      (one_mul _).symm
                  _ = ((n : ℝ) * (n : ℝ) ^ (-(p.toReal)⁻¹) * (n : ℝ) ^ (-(pStar.toReal)⁻¹)) *
                        ((∑ i : Fin n, |x i| ^ p.toReal) ^ (1 / p.toReal) *
                        (∑ i : Fin n, |y i| ^ pStar.toReal) ^ (1 / pStar.toReal)) := by
                      rw [hn_prod]
                  _ = _ := by ring
    obtain ⟨pStar, hpStar_ge, h_inv_sum, h_holder⟩ := h_conj
    have : Fact (1 ≤ pStar) := ⟨hpStar_ge⟩
    have hy := norm_toMeanLp_le_rpow_mul hpStar_ge hq y
    have hexp : 1 + max 0 (1 / q.toReal - 1 / pStar.toReal) =
        max 1 (1 / p.toReal + 1 / q.toReal) := by
      have hpStar_inv : 1 / pStar.toReal = 1 - 1 / p.toReal := by linarith
      rw [hpStar_inv]
      rcases le_or_gt (1 / p.toReal + 1 / q.toReal) 1 with hle | hgt
      · have hsub : 1 / q.toReal - (1 - 1 / p.toReal) ≤ 0 := by linarith
        rw [max_eq_left hsub, add_zero, max_eq_left hle]
      · have hsub : 0 ≤ 1 / q.toReal - (1 - 1 / p.toReal) := by linarith
        rw [max_eq_right hsub, max_eq_right hgt.le]
        ring
    calc |∑ i : Fin n, x i * y i|
        ≤ (n : ℝ) * ‖toMeanLp p x‖ * ‖toMeanLp pStar y‖ := h_holder
      _ ≤ (n : ℝ) * ‖toMeanLp p x‖ *
            ((n : ℝ) ^ max 0 (1 / q.toReal - 1 / pStar.toReal) * ‖toMeanLp q y‖) := by
          refine mul_le_mul_of_nonneg_left hy
            (mul_nonneg hn_pos.le (norm_nonneg _))
      _ = (n : ℝ) ^ max 1 (1 / p.toReal + 1 / q.toReal) *
            ‖toMeanLp p x‖ * ‖toMeanLp q y‖ := by
          rw [← hexp, Real.rpow_add hn_pos, Real.rpow_one]
          ring

/-- The `(1, mean)` norm equals the mean absolute value (MAV). -/
theorem norm_toMeanLp_one {n : ℕ} (x : Fin n → ℝ) :
    ‖toMeanLp 1 x‖ = (n : ℝ)⁻¹ * ∑ i : Fin n, |x i| := by
  rw [norm_toMeanLp_eq_sum one_ne_zero ENNReal.one_ne_top]
  simp [Real.rpow_neg_one]

/-- The `(2, mean)` norm equals the root mean square (RMS). -/
theorem norm_toMeanLp_two {n : ℕ} (x : Fin n → ℝ) :
    ‖toMeanLp 2 x‖ = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, |x i| ^ (2 : ℕ)) := by
  rw [norm_toMeanLp_eq_sum (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.inv_rpow (Nat.cast_nonneg n),
    ← Real.rpow_neg (Nat.cast_nonneg n)]
  simp only [one_div]

/-- Every `(p, mean)` norm is bounded above by the supremum norm `‖·‖_∞` for `1 ≤ p`. -/
theorem norm_toMeanLp_le_top {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → ℝ) :
    ‖toMeanLp p x‖ ≤ ‖WithLp.toLp ⊤ x‖ := by
  simpa only [norm_toMeanLp_top] using norm_toMeanLp_mono hp le_top x

/-- Coordinatewise absolute-value monotonicity for `(p, mean)` norms. -/
theorem norm_toMeanLp_le_of_abs_le {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} {x y : Fin n → ℝ}
    (h : ∀ i, |x i| ≤ |y i|) :
    ‖toMeanLp p x‖ ≤ ‖toMeanLp p y‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rcases eq_or_ne p ⊤ with rfl | hpTop
    · rw [norm_toMeanLp_top, norm_toMeanLp_top, PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ (h i).trans ?_
      exact le_ciSup (Finite.bddAbove_range (fun j ↦ ‖(WithLp.toLp (p := ⊤) y).ofLp j‖)) i
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
      rw [norm_toMeanLp_eq_sum hp0 hpTop, norm_toMeanLp_eq_sum hp0 hpTop]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (h i) hp_pos.le)
        (one_div_nonneg.mpr hp_pos.le)

/-- Diagonal-scaling bound under `(p, mean)` norms: if `|a i| ≤ M` for all `i`, then
`‖a * x‖_{(p, mean)} ≤ M * ‖x‖_{(p, mean)}`. -/
theorem norm_toMeanLp_mul_le_const {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (a x : Fin n → ℝ) (ha : ∀ i, |a i| ≤ M) :
    ‖toMeanLp p (a * x)‖ ≤ M * ‖toMeanLp p x‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h1 : ‖toMeanLp p (a * x)‖ ≤ ‖toMeanLp p (M • x)‖ := by
    refine norm_toMeanLp_le_of_abs_le hp fun i ↦ ?_
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
  have h2 : toMeanLp p (M • x) = M • toMeanLp p x := map_smul (toMeanLp p) M x
  rw [h2, norm_smul, Real.norm_of_nonneg hM] at h1
  exact h1

/-- Classical `ℓ_p` norm of the all-ones vector in `ℝ^n` (`‖1‖_p = n^{1/p}` for `1 ≤ p ≤ ∞`). -/
theorem norm_ones_piLp {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} [NeZero n] :
    ‖WithLp.toLp p (fun _ : Fin n ↦ (1 : ℝ))‖ = (n : ℝ) ^ (1 / p.toReal) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rcases eq_or_ne p ⊤ with rfl | hpTop
  · rw [PiLp.norm_eq_ciSup]
    simp
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
    rw [PiLp.norm_eq_sum hp_pos]
    simp

/-- Width invariance of `(p, mean)` norms on the all-ones vector (`‖1‖_{(p, mean)} = 1`). -/
theorem norm_ones_toMeanLp {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ} [NeZero n] :
    ‖toMeanLp p (fun _ : Fin n ↦ (1 : ℝ))‖ = 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [norm_toMeanLp_eq_mul_piLp, norm_ones_piLp hp, ← Real.rpow_add hn]
  simp [one_div]

end Papers.arxiv_2603_09952
