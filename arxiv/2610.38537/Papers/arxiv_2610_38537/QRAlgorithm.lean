module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Martin Köhler, Xiaobo Liu,
   Eda Oktay, "Reduced and Mixed-Precision Block Householder QR Factorization",
   arXiv:2610.38537, https://arxiv.org/abs/2610.38537. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2610_38537.SeqApplyAndBlocks

import PaperLib.Analysis.Matrix.UnitaryProductPerturbation
import Mathlib.Tactic.Linarith

/-!
# Mixed-Precision Householder QR Schedules and Factorization Algorithm

QR and `Q`-formation rounding schedules, full `n`-step mixed-precision Householder QR recursion,
upper-trapezoidal structure, per-step column evolution identities, and exact-arithmetic recovery in
Lean with standard axioms, matching Sections 2–4 of Benner, Köhler, Liu, and Oktay (*Reduced and
Mixed-Precision Block Householder QR Factorization*, `arXiv:2610.38537`):

1. **QR and `Q`-formation rounding schedules**: `QRRound` and `QRound` with `uniform`, `zero`,
   `BoundedBy`, monotonicity, and non-vacuity/non-tautology witnesses at
   `(fp32UnitRoundoff, fp16UnitRoundoff)`.
2. **Full `n`-step mixed-precision Householder QR factorization**: `activeCol`,
   `activeExactReflector`, `mpHouseholderQRStep`, `mpHouseholderQRState`, computed upper-trapezoidal
   factor `mpHouseholderR`, exact orthogonal reflectors `mpHouseholderExactP`, exact orthogonal
   factor `mpHouseholderExactQ`, computed orthogonal factor `mpHouseholderQHat`, per-step column
   evolution identities for finished (`j < k`), active (`j = k`), and trailing (`j > k`) columns,
   and exact-arithmetic recovery `A = Q * R` and `Q_hat = Q`.

## Main declarations

In `namespace Papers.arxiv_2610_38537`:
- Rounding schedules: `QRRound`, `QRound`, `exists_qrRound_boundedBy`,
  `exists_not_qrRound_boundedBy`, `exists_qRound_boundedBy`, `exists_not_qRound_boundedBy`.
- Householder QR algorithm: `activeCol`, `activeExactReflector`, `mpHouseholderQRStep`,
  `mpHouseholderQRState`, `mpHouseholderR`, `mpHouseholderActiveCol`, `mpHouseholderExactP`,
  `mpHouseholderExactQ`, `mpHouseholderExactQTranspose`, `mpHouseholderR_isUpperTrapezoidal`,
  `mpHouseholderExactQ_mem_unitaryGroup`, `eq_mpHouseholderExactQ_mul_R_zero_round`,
  `mpHouseholderQRState_step_col_lt`, `mpHouseholderQRState_step_col_eq`,
  `mpHouseholderQRState_step_col_gt`, `mpHouseholderR_col_exists_perturbation_prod`,
  `mpApplyQRReflectorsVec`, `mpApplyQRReflectorsVec_exists_perturbation_prod`,
  `mpHouseholderQHatTranspose`, `mpHouseholderQHat`, `mpHouseholderQHat_zero_round`.

## Source correspondence

- `background.tex`: classical Householder QR step structure and
  accumulated orthogonal factor `Q = P_1 ⋯ P_n`.
- `reduced_mixed_house.tex`: mixed-precision Householder reflector
  construction and active subvector lengths `m - k`.
- `error.tex`: Householder QR backward-error setup
  (`Q = (P_n ⋯ P_1)^T` with `P_k` the exact reflector of the `k`-th active column), and computed
  orthogonal factor `Q_hat = (Q_hat^T)^T` formed by applying computed reflectors to `I_m`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2610_38537

/-! ### 1. QR and `Q`-formation rounding schedules -/

section QRSchedules

/-- Complete rounding-perturbation schedule for the `n`-step mixed-precision Householder QR
factorization of an `m × n` matrix (`n ≤ m`). -/
@[ext]
structure QRRound (m n : ℕ) where
  /-- Per-step mixed-precision Householder reflector construction schedules on length `m - k`. -/
  refl : (k : Fin n) → ReflectorRound (m - k.1)
  /-- Per-step low-precision reflector application schedules for each column `j : Fin n`. -/
  app : (k : Fin n) → Fin n → ApplyRound (m - k.1)

namespace QRRound

/-- Uniform QR rounding schedule assigning `δ_h` to high-precision operations and `δ_l` to
low-precision operations and conversions at every step. -/
def uniform (m n : ℕ) (δ_h δ_l : ℝ) : QRRound m n where
  refl k := ReflectorRound.uniform (m - k.1) δ_h δ_l
  app k _ := ApplyRound.uniform (m - k.1) δ_l

/-- Exact-arithmetic (`0`-perturbation) QR rounding schedule. -/
def zero (m n : ℕ) : QRRound m n := uniform m n 0 0

/-- Definitional relation `QRRound.zero m n = QRRound.uniform m n 0 0`. -/
theorem zero_eq_uniform (m n : ℕ) : zero m n = uniform m n 0 0 := by rfl

/-- Reflector-schedule projection of `QRRound.uniform`. -/
@[simp] theorem uniform_refl (m n : ℕ) (a b : ℝ) (k : Fin n) :
    (uniform m n a b).refl k = ReflectorRound.uniform (m - k.1) a b := by rfl

/-- Application-schedule projection of `QRRound.uniform`. -/
@[simp] theorem uniform_app (m n : ℕ) (a b : ℝ) (k j : Fin n) :
    (uniform m n a b).app k j = ApplyRound.uniform (m - k.1) b := by rfl

/-- Reflector-schedule projection of `QRRound.zero`. -/
@[simp] theorem zero_refl (m n : ℕ) (k : Fin n) :
    (zero m n).refl k = ReflectorRound.zero (m - k.1) := by
  rw [zero, uniform_refl, ReflectorRound.zero_eq_uniform]

/-- Application-schedule projection of `QRRound.zero`. -/
@[simp] theorem zero_app (m n : ℕ) (k j : Fin n) :
    (zero m n).app k j = ApplyRound.zero (m - k.1) := by
  rw [zero, uniform_app, ApplyRound.zero_eq_uniform]

/-- Unit-roundoff bound predicate on `QRRound m n`. -/
def BoundedBy {m n : ℕ} (ρ : QRRound m n) (u_h u_l : ℝ) : Prop :=
  (∀ k : Fin n, (ρ.refl k).BoundedBy u_h u_l) ∧
    (∀ k : Fin n, ∀ j : Fin n, (ρ.app k j).BoundedBy u_l)

/-- Definitional expansion of `QRRound.BoundedBy`. -/
theorem boundedBy_def {m n : ℕ} (ρ : QRRound m n) (u_h u_l : ℝ) :
    ρ.BoundedBy u_h u_l =
      ((∀ k : Fin n, (ρ.refl k).BoundedBy u_h u_l) ∧
        (∀ k : Fin n, ∀ j : Fin n, (ρ.app k j).BoundedBy u_l)) := by rfl

/-- Characterization of `QRRound.BoundedBy`. -/
@[grind =] theorem boundedBy_iff {m n : ℕ} (ρ : QRRound m n) (u_h u_l : ℝ) :
    ρ.BoundedBy u_h u_l ↔
      (∀ k : Fin n, (ρ.refl k).BoundedBy u_h u_l) ∧
        (∀ k : Fin n, ∀ j : Fin n, (ρ.app k j).BoundedBy u_l) := by rfl

/-- Extracts the reflector-construction bound at step `k` from `QRRound.BoundedBy`. -/
theorem BoundedBy.refl_bounded {m n : ℕ} {ρ : QRRound m n} {u_h u_l : ℝ}
    (h : ρ.BoundedBy u_h u_l) (k : Fin n) : (ρ.refl k).BoundedBy u_h u_l := h.1 k

/-- Extracts the reflector-application bound at step `k`, column `j` from `QRRound.BoundedBy`. -/
theorem BoundedBy.app_bounded {m n : ℕ} {ρ : QRRound m n} {u_h u_l : ℝ}
    (h : ρ.BoundedBy u_h u_l) (k j : Fin n) : (ρ.app k j).BoundedBy u_l := h.2 k j

/-- Monotonicity of `QRRound.BoundedBy` in `(u_h, u_l)`. -/
theorem BoundedBy.mono {m n : ℕ} {ρ : QRRound m n} {u_h u_h' u_l u_l' : ℝ}
    (h : ρ.BoundedBy u_h u_l) (huh : u_h ≤ u_h') (hul : u_l ≤ u_l') : ρ.BoundedBy u_h' u_l' :=
  ⟨fun k ↦ (h.refl_bounded k).mono huh hul, fun k j ↦ (h.app_bounded k j).mono hul⟩

/-- `QRRound.uniform m n δ_h δ_l` is bounded by `(u_h, u_l)` whenever `|δ_h| ≤ u_h` and
`|δ_l| ≤ u_l`. -/
theorem boundedBy_uniform {m n : ℕ} {δ_h δ_l u_h u_l : ℝ}
    (hh : |δ_h| ≤ u_h) (hl : |δ_l| ≤ u_l) : (uniform m n δ_h δ_l).BoundedBy u_h u_l :=
  ⟨fun _ ↦ ReflectorRound.boundedBy_uniform hh hl, fun _ _ ↦ ApplyRound.boundedBy_uniform hl⟩

/-- `QRRound.zero m n` is bounded by any nonnegative `(u_h, u_l)`. -/
theorem boundedBy_zero {m n : ℕ} {u_h u_l : ℝ} (huh : 0 ≤ u_h) (hul : 0 ≤ u_l) :
    (zero m n).BoundedBy u_h u_l := by
  rw [zero_eq_uniform]; exact boundedBy_uniform (by simpa using huh) (by simpa using hul)

end QRRound

/-- Non-vacuity witness: for any `m` and `n > 0`, there exists a nontrivial `QRRound m n`
bounded by `(fp32UnitRoundoff, fp16UnitRoundoff)`. -/
theorem exists_qrRound_boundedBy (m n : ℕ) [NeZero n] :
    ∃ ρ : QRRound m n,
      ρ.BoundedBy fp32UnitRoundoff fp16UnitRoundoff ∧ ρ ≠ QRRound.zero m n := by
  have hord := fp32_lt_fp16_unitRoundoff
  refine ⟨QRRound.uniform m n fp32UnitRoundoff fp16UnitRoundoff,
    QRRound.boundedBy_uniform (by rw [abs_of_pos hord.1])
      (by rw [abs_of_pos (lt_trans hord.1 hord.2.1)]), fun hzero ↦ ?_⟩
  have h0 := congrArg (fun r : QRRound m n ↦ (r.refl 0).sqrtX) hzero
  simp only [QRRound.uniform_refl, QRRound.zero_refl, ReflectorRound.uniform_sqrtX,
    ReflectorRound.zero_sqrtX] at h0
  linarith [hord.1]

/-- Non-tautology witness: for any `m` and `n > 0`, there exists a `QRRound m n` failing
`BoundedBy fp32UnitRoundoff fp16UnitRoundoff`. -/
theorem exists_not_qrRound_boundedBy (m n : ℕ) [NeZero n] :
    ∃ ρ : QRRound m n, ¬ ρ.BoundedBy fp32UnitRoundoff fp16UnitRoundoff := by
  refine ⟨QRRound.uniform m n 1 1, fun h ↦ ?_⟩
  have h0 := (h.refl_bounded 0).sqrtX_le
  simp only [QRRound.uniform_refl, ReflectorRound.uniform_sqrtX, abs_one] at h0
  linarith [fp32_lt_fp16_unitRoundoff.1, fp32_lt_fp16_unitRoundoff.2.1,
    fp32_lt_fp16_unitRoundoff.2.2]

/-- Rounding-perturbation schedule for applying the `n` computed QR reflectors to the `m` columns
of `I_m` to form `Q_hatᵀ` and `Q_hat = (Q_hatᵀ)ᵀ`. -/
@[ext]
structure QRound (m n : ℕ) where
  /-- Per-step low-precision reflector application schedules for each column `j : Fin m` of
  `I_m`. -/
  appQ : (k : Fin n) → Fin m → ApplyRound (m - k.1)

namespace QRound

/-- Uniform low-precision schedule for forming `Q_hatᵀ` from `I_m`. -/
def uniform (m n : ℕ) (δ_l : ℝ) : QRound m n where
  appQ k _ := ApplyRound.uniform (m - k.1) δ_l

/-- Exact-arithmetic (`0`-perturbation) schedule for forming `Q_hatᵀ`. -/
def zero (m n : ℕ) : QRound m n := uniform m n 0

/-- Definitional relation `QRound.zero m n = QRound.uniform m n 0`. -/
theorem zero_eq_uniform (m n : ℕ) : zero m n = uniform m n 0 := by rfl

/-- Projection of `QRound.uniform`. -/
@[simp] theorem uniform_appQ (m n : ℕ) (a : ℝ) (k : Fin n) (j : Fin m) :
    (uniform m n a).appQ k j = ApplyRound.uniform (m - k.1) a := by rfl

/-- Projection of `QRound.zero`. -/
@[simp] theorem zero_appQ (m n : ℕ) (k : Fin n) (j : Fin m) :
    (zero m n).appQ k j = ApplyRound.zero (m - k.1) := by
  rw [zero, uniform_appQ, ApplyRound.zero_eq_uniform]

/-- Unit-roundoff bound predicate on `QRound m n`. -/
def BoundedBy {m n : ℕ} (σ : QRound m n) (u_l : ℝ) : Prop :=
  ∀ k : Fin n, ∀ j : Fin m, (σ.appQ k j).BoundedBy u_l

/-- Definitional expansion of `QRound.BoundedBy`. -/
theorem boundedBy_def {m n : ℕ} (σ : QRound m n) (u_l : ℝ) :
    σ.BoundedBy u_l = ∀ k : Fin n, ∀ j : Fin m, (σ.appQ k j).BoundedBy u_l := by rfl

/-- Characterization of `QRound.BoundedBy`. -/
@[grind =] theorem boundedBy_iff {m n : ℕ} (σ : QRound m n) (u_l : ℝ) :
    σ.BoundedBy u_l ↔ ∀ k : Fin n, ∀ j : Fin m, (σ.appQ k j).BoundedBy u_l := by rfl

/-- Extracts the reflector-application bound at step `k`, column `j` from `QRound.BoundedBy`. -/
theorem BoundedBy.appQ_bounded {m n : ℕ} {σ : QRound m n} {u_l : ℝ}
    (h : σ.BoundedBy u_l) (k : Fin n) (j : Fin m) : (σ.appQ k j).BoundedBy u_l := h k j

/-- Monotonicity of `QRound.BoundedBy` in `u_l`. -/
theorem BoundedBy.mono {m n : ℕ} {σ : QRound m n} {u_l u_l' : ℝ}
    (h : σ.BoundedBy u_l) (hul : u_l ≤ u_l') : σ.BoundedBy u_l' :=
  fun k j ↦ (h k j).mono hul

/-- `QRound.uniform m n δ_l` is bounded by `u_l` whenever `|δ_l| ≤ u_l`. -/
theorem boundedBy_uniform {m n : ℕ} {δ_l u_l : ℝ} (hl : |δ_l| ≤ u_l) :
    (uniform m n δ_l).BoundedBy u_l :=
  fun _ _ ↦ ApplyRound.boundedBy_uniform hl

/-- `QRound.zero m n` is bounded by any nonnegative `u_l`. -/
theorem boundedBy_zero {m n : ℕ} {u_l : ℝ} (hul : 0 ≤ u_l) : (zero m n).BoundedBy u_l := by
  rw [zero_eq_uniform]; exact boundedBy_uniform (by simpa using hul)

end QRound

/-- Non-vacuity witness: for `0 < n ≤ m`, there exists a nontrivial `QRound m n` bounded by
`fp16UnitRoundoff`. -/
theorem exists_qRound_boundedBy {m n : ℕ} [NeZero n] (hnm : n ≤ m) :
    ∃ σ : QRound m n, σ.BoundedBy fp16UnitRoundoff ∧ σ ≠ QRound.zero m n := by
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne n)) hnm
  have hpos : 0 < fp16UnitRoundoff := fp16UnitRoundoff_pos
  refine ⟨QRound.uniform m n fp16UnitRoundoff,
    QRound.boundedBy_uniform (by rw [abs_of_pos hpos]), fun hzero ↦ ?_⟩
  let j0 : Fin m := ⟨0, hm_pos⟩
  let i0 : Fin (m - (0 : Fin n).1) := ⟨0, by simpa using hm_pos⟩
  have h0 := congrFun (congrArg (fun s : QRound m n ↦ (s.appQ 0 j0).dotMul) hzero) i0
  simp only [QRound.uniform_appQ, QRound.zero_appQ, ApplyRound.uniform_dotMul,
    ApplyRound.zero_dotMul, Pi.zero_apply] at h0
  linarith

/-- Non-tautology witness: for `0 < n ≤ m`, there exists a `QRound m n` failing
`BoundedBy fp16UnitRoundoff`. -/
theorem exists_not_qRound_boundedBy {m n : ℕ} [NeZero n] (hnm : n ≤ m) :
    ∃ σ : QRound m n, ¬ σ.BoundedBy fp16UnitRoundoff := by
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne n)) hnm
  let j0 : Fin m := ⟨0, hm_pos⟩
  let i0 : Fin (m - (0 : Fin n).1) := ⟨0, by simpa using hm_pos⟩
  refine ⟨QRound.uniform m n 1, fun h ↦ ?_⟩
  have h0 := (h.appQ_bounded 0 j0).dotMul_le i0
  simp only [QRound.uniform_appQ, ApplyRound.uniform_dotMul, abs_one] at h0
  linarith [fp16UnitRoundoff_lt_one]

end QRSchedules

/-! ### 2. Full `n`-step mixed-precision Householder QR factorization -/

section HouseholderQRAlgorithm

/-- Active subvector of column `k` of `M : Matrix (Fin m) (Fin n) ℝ`, starting at row `k.1` and
having length `m - k.1`. -/
def activeCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) : Fin (m - k.1) → ℝ :=
  lowerTail k.1 (fun i ↦ M i k)

/-- Definitional expansion of `activeCol`. -/
theorem activeCol_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    activeCol M k = lowerTail k.1 (fun i ↦ M i k) := by rfl

/-- Entrywise evaluation of `activeCol`. -/
@[simp, grind =] theorem activeCol_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n)
    (i : Fin (m - k.1)) : activeCol M k i = M ⟨k.1 + i.1, by omega⟩ k := by
  rw [activeCol_def, lowerTail_apply]

/-- Exact embedded `m × m` Householder reflector `I_{k} ⊕ H(x_k)` associated with the `k`-th
active column `x_k = activeCol M k` (`n ≤ m`). -/
noncomputable def activeExactReflector {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  have : NeZero (m - k.1) := ⟨by omega⟩
  embedLowerBlock k.1 (householderReflector 2 (householderUnitVec (activeCol M k)))

/-- Definitional expansion of `activeExactReflector`. -/
theorem activeExactReflector_def {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    activeExactReflector hnm M k =
      have : NeZero (m - k.1) := ⟨by omega⟩
      embedLowerBlock k.1 (householderReflector 2 (householderUnitVec (activeCol M k))) := by rfl

/-- Every `activeExactReflector` is symmetric. -/
@[simp] theorem activeExactReflector_transpose {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    (activeExactReflector hnm M k)ᵀ = activeExactReflector hnm M k := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  rw [activeExactReflector_def, embedLowerBlock_transpose, householderReflector_transpose]

/-- Every `activeExactReflector` is orthogonal (`∈ Matrix.unitaryGroup (Fin m) ℝ`). -/
theorem activeExactReflector_mem_unitaryGroup {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    activeExactReflector hnm M k ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  rw [activeExactReflector_def]
  exact embedLowerBlock_mem_unitaryGroup k.1
    (householderReflector_unitVec_mem_unitaryGroup_all (activeCol M k))

/-- Every `activeExactReflector` is involutive. -/
@[simp] theorem activeExactReflector_mul_self {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    activeExactReflector hnm M k * activeExactReflector hnm M k = 1 := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  rw [activeExactReflector_def, ← embedLowerBlock_mul,
    householderReflector_unitVec_mul_self_all, embedLowerBlock_one]

/-- `activeExactReflector hnm M k` fixes rows `i.1 < k.1` of any vector. -/
theorem activeExactReflector_mulVec_of_lt {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (v : Fin m → ℝ) {i : Fin m} (hi : i.1 < k.1) :
    (activeExactReflector hnm M k *ᵥ v) i = v i := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  rw [activeExactReflector_def]
  exact embedLowerBlock_mulVec_of_lt k.1 _ v hi

/-- Action of `activeExactReflector hnm M k` on the diagonal entry `i.1 = k.1` of column `k`. -/
theorem activeExactReflector_mulVec_activeCol_eq {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) {i : Fin m} (hi : i.1 = k.1) :
    have : NeZero (m - k.1) := ⟨by omega⟩
    (activeExactReflector hnm M k *ᵥ (fun l ↦ M l k)) i = householderAlpha (activeCol M k) := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  rw [activeExactReflector_def, embedLowerBlock_mulVec_of_ge k.1 _ _ hi.ge]
  change (householderReflector 2 (householderUnitVec (activeCol M k)) *ᵥ activeCol M k)
    ⟨i.1 - k.1, by omega⟩ = _
  rw [householderReflector_unitVec_mulVec_all]
  have hz : (⟨i.1 - k.1, by omega⟩ : Fin (m - k.1)) = 0 := Fin.ext (by simp [hi])
  rw [hz]; simp

/-- Action of `activeExactReflector hnm M k` on subdiagonal entries `k.1 < i.1` of column `k`. -/
theorem activeExactReflector_mulVec_activeCol_gt {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) {i : Fin m} (hi : k.1 < i.1) :
    (activeExactReflector hnm M k *ᵥ (fun l ↦ M l k)) i = 0 := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  rw [activeExactReflector_def, embedLowerBlock_mulVec_of_ge k.1 _ _ hi.le]
  change (householderReflector 2 (householderUnitVec (activeCol M k)) *ᵥ activeCol M k)
    ⟨i.1 - k.1, by omega⟩ = 0
  rw [householderReflector_unitVec_mulVec_all]
  have hne : (⟨i.1 - k.1, by omega⟩ : Fin (m - k.1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

/-- `activeExactReflector hnm M k` fixes any vector vanishing on coordinates `i.1 ≥ k.1`. -/
theorem activeExactReflector_mulVec_eq_self_of_vanish {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) {v : Fin m → ℝ}
    (hv : ∀ i : Fin m, k.1 ≤ i.1 → v i = 0) :
    activeExactReflector hnm M k *ᵥ v = v := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  rw [activeExactReflector_def]
  exact embedLowerBlock_mulVec_eq_self_of_vanish k.1 _ hv

/-- Single step `k` of the mixed-precision Householder QR algorithm on `M : Matrix (Fin m) (Fin n)
ℝ` (`n ≤ m`):
- Columns `j.1 < k.1` are untouched.
- Column `k`: rows `< k.1` are untouched, row `k.1` stores
  `mpHouseholderAlpha (activeCol M k) (ρ.refl k)`, and rows `> k.1` are zeroed out.
- Trailing columns `j.1 > k.1`: updated by `mpApplyEmbeddedReflector`. -/
noncomputable def mpHouseholderQRStep {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (ρ : QRRound m n) : Matrix (Fin m) (Fin n) ℝ :=
  have : NeZero (m - k.1) := ⟨by omega⟩
  let x := activeCol M k
  Matrix.of fun i j ↦
    if j.1 < k.1 then M i j
    else if j.1 = k.1 then
      if i.1 < k.1 then M i j
      else if i.1 = k.1 then mpHouseholderAlpha x (ρ.refl k)
      else 0
    else
      mpApplyEmbeddedReflector k.1 (lt_of_lt_of_le k.isLt hnm) x (ρ.refl k) (ρ.app k j)
        (fun l ↦ M l j) i

/-- Definitional expansion of `mpHouseholderQRStep`. -/
theorem mpHouseholderQRStep_def {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (ρ : QRRound m n) :
    mpHouseholderQRStep hnm M k ρ =
      have : NeZero (m - k.1) := ⟨by omega⟩
      let x := activeCol M k
      Matrix.of fun i j ↦
        if j.1 < k.1 then M i j
        else if j.1 = k.1 then
          if i.1 < k.1 then M i j
          else if i.1 = k.1 then mpHouseholderAlpha x (ρ.refl k)
          else 0
        else
          mpApplyEmbeddedReflector k.1 (lt_of_lt_of_le k.isLt hnm) x (ρ.refl k) (ρ.app k j)
            (fun l ↦ M l j) i := by rfl

/-- Step `k` leaves columns `j.1 < k.1` unchanged. -/
theorem mpHouseholderQRStep_apply_of_col_lt {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (ρ : QRRound m n) (i : Fin m) {j : Fin n}
    (hjk : j.1 < k.1) : mpHouseholderQRStep hnm M k ρ i j = M i j := by
  rw [mpHouseholderQRStep_def]; dsimp only; rw [of_apply]
  simp only [hjk, ↓reduceIte]

/-- Step `k` leaves rows `i.1 < k.1` of column `k` unchanged. -/
theorem mpHouseholderQRStep_apply_of_col_eq_row_lt {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (ρ : QRRound m n) {i : Fin m}
    (hik : i.1 < k.1) : mpHouseholderQRStep hnm M k ρ i k = M i k := by
  rw [mpHouseholderQRStep_def]; dsimp only; rw [of_apply]
  simp only [lt_irrefl, ↓reduceIte, hik]

/-- Step `k` sets entry `(k, k)` to `mpHouseholderAlpha (activeCol M k) (ρ.refl k)`. -/
theorem mpHouseholderQRStep_apply_of_col_eq_row_eq {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (ρ : QRRound m n) {i : Fin m}
    (hik : i.1 = k.1) :
    have : NeZero (m - k.1) := ⟨by omega⟩
    mpHouseholderQRStep hnm M k ρ i k = mpHouseholderAlpha (activeCol M k) (ρ.refl k) := by
  rw [mpHouseholderQRStep_def]; dsimp only; rw [of_apply]
  simp only [lt_irrefl, ↓reduceIte, hik]

/-- Step `k` zeros out subdiagonal entries `k.1 < i.1` of column `k`. -/
theorem mpHouseholderQRStep_apply_of_col_eq_row_gt {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (ρ : QRRound m n) {i : Fin m}
    (hik : k.1 < i.1) : mpHouseholderQRStep hnm M k ρ i k = 0 := by
  have h1 : ¬ i.1 < k.1 := by omega
  have h2 : i.1 ≠ k.1 := by omega
  rw [mpHouseholderQRStep_def]; dsimp only; rw [of_apply]
  simp only [lt_irrefl, ↓reduceIte, h1, h2]

/-- Step `k` updates trailing columns `k.1 < j.1` by `mpApplyEmbeddedReflector`. -/
theorem mpHouseholderQRStep_apply_of_col_gt {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (ρ : QRRound m n) (i : Fin m) {j : Fin n}
    (hkj : k.1 < j.1) :
    mpHouseholderQRStep hnm M k ρ i j =
      mpApplyEmbeddedReflector k.1 (lt_of_lt_of_le k.isLt hnm) (activeCol M k)
        (ρ.refl k) (ρ.app k j) (fun l ↦ M l j) i := by
  have h1 : ¬ j.1 < k.1 := by omega
  have h2 : j.1 ≠ k.1 := by omega
  rw [mpHouseholderQRStep_def]; dsimp only; rw [of_apply]
  simp only [h1, ↓reduceIte, h2]

/-- Columnwise discrepancy on active column `k`: the difference between computed column `k` after
step `k` and the exact reflection `activeExactReflector hnm M k *ᵥ col_k(M)` is supported solely on
row `k` with scalar entry `mpHouseholderAlpha x_k (ρ.refl k) - householderAlpha x_k`. -/
theorem mpHouseholderQRStep_col_eq_sub_exact {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) (ρ : QRRound m n) :
    have : NeZero (m - k.1) := ⟨by omega⟩
    (fun i ↦ mpHouseholderQRStep hnm M k ρ i k) -
        activeExactReflector hnm M k *ᵥ (fun l ↦ M l k) =
      (mpHouseholderAlpha (activeCol M k) (ρ.refl k) - householderAlpha (activeCol M k)) •
        Pi.single (⟨k.1, lt_of_lt_of_le k.isLt hnm⟩ : Fin m) 1 := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i.1 k.1 with hi | hi | hi
  · have hne : i ≠ ⟨k.1, lt_of_lt_of_le k.isLt hnm⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [mpHouseholderQRStep_apply_of_col_eq_row_lt hnm M k ρ hi,
      activeExactReflector_mulVec_of_lt hnm M k _ hi, sub_self, Pi.single_eq_of_ne hne, mul_zero]
  · have heq : i = ⟨k.1, lt_of_lt_of_le k.isLt hnm⟩ := Fin.ext hi
    have hsingle :
        (Pi.single (⟨k.1, lt_of_lt_of_le k.isLt hnm⟩ : Fin m) (1 : ℝ) : Fin m → ℝ) i = 1 := by
      rw [heq, Pi.single_eq_same]
    rw [mpHouseholderQRStep_apply_of_col_eq_row_eq hnm M k ρ hi,
      activeExactReflector_mulVec_activeCol_eq hnm M k hi, hsingle, mul_one]
  · have hne : i ≠ ⟨k.1, lt_of_lt_of_le k.isLt hnm⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [mpHouseholderQRStep_apply_of_col_eq_row_gt hnm M k ρ hi,
      activeExactReflector_mulVec_activeCol_gt hnm M k hi, sub_self, Pi.single_eq_of_ne hne,
      mul_zero]

/-- Exact-arithmetic recovery for a single QR step when columns `< k.1` are already upper
trapezoidal: `mpHouseholderQRStep hnm M k 0 = activeExactReflector hnm M k * M`. -/
theorem mpHouseholderQRStep_zero_round {m n : ℕ} (hnm : n ≤ m)
    (M : Matrix (Fin m) (Fin n) ℝ) (k : Fin n)
    (hprev : ∀ i : Fin m, ∀ j : Fin n, j.1 < k.1 → j.1 < i.1 → M i j = 0) :
    mpHouseholderQRStep hnm M k (QRRound.zero m n) = activeExactReflector hnm M k * M := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  ext i j
  have hmul : (activeExactReflector hnm M k * M) i j =
      (activeExactReflector hnm M k *ᵥ (fun l ↦ M l j)) i := by
    rw [Matrix.mul_apply, mulVec, dotProduct]
  rw [hmul]
  rcases lt_trichotomy j.1 k.1 with hjk | hjk | hjk
  · rw [mpHouseholderQRStep_apply_of_col_lt hnm M k _ i hjk]
    have hfix := activeExactReflector_mulVec_eq_self_of_vanish hnm M k (v := fun l ↦ M l j)
      (fun l hl ↦ hprev l j hjk (lt_of_lt_of_le hjk hl))
    exact (congrFun hfix i).symm
  · have hjeq : j = k := Fin.ext hjk
    subst hjeq
    have hdiff := mpHouseholderQRStep_col_eq_sub_exact hnm M j (QRRound.zero m n)
    simp only [QRRound.zero_refl, mpHouseholderAlpha_zero, sub_self, zero_smul] at hdiff
    exact sub_eq_zero.mp (congrFun hdiff i)
  · rw [mpHouseholderQRStep_apply_of_col_gt hnm M k _ i hjk, QRRound.zero_refl, QRRound.zero_app,
      mpApplyEmbeddedReflector_zero_round, activeExactReflector_def]

/-- Working matrix `A^{(t)}` after `t` steps (`0 ≤ t ≤ n`) of mixed-precision Householder QR. -/
noncomputable def mpHouseholderQRState {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    (t : ℕ) → t ≤ n → Matrix (Fin m) (Fin n) ℝ
  | 0, _ => A
  | t + 1, ht =>
      mpHouseholderQRStep hnm (mpHouseholderQRState hnm A ρ t (Nat.le_of_succ_le ht)) ⟨t, ht⟩ ρ

/-- Initial state (`t = 0`) of `mpHouseholderQRState` is `A`. -/
@[simp] theorem mpHouseholderQRState_zero {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (h0 : 0 ≤ n) :
    mpHouseholderQRState hnm A ρ 0 h0 = A := by rfl

/-- Step recurrence (`t + 1`) of `mpHouseholderQRState`. -/
theorem mpHouseholderQRState_succ {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) {t : ℕ} (ht : t + 1 ≤ n) :
    mpHouseholderQRState hnm A ρ (t + 1) ht =
      mpHouseholderQRStep hnm (mpHouseholderQRState hnm A ρ t (Nat.le_of_succ_le ht))
        ⟨t, ht⟩ ρ := by rfl

/-- Partial upper-trapezoidal invariant: after `t` steps, every column `j < t` vanishes strictly
below the diagonal (`j.1 < i.1`). -/
theorem mpHouseholderQRState_eq_zero_of_lt {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    ∀ {t : ℕ} (ht : t ≤ n) {i : Fin m} {j : Fin n},
      j.1 < t → j.1 < i.1 → mpHouseholderQRState hnm A ρ t ht i j = 0
  | 0, _, _, _, hjt, _ => absurd hjt (Nat.not_lt_zero _)
  | t + 1, ht, i, j, hjt, hji => by
      rw [mpHouseholderQRState_succ]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjt) with hlt | heq
      · rw [mpHouseholderQRStep_apply_of_col_lt hnm _ ⟨t, ht⟩ ρ i hlt]
        exact mpHouseholderQRState_eq_zero_of_lt hnm A ρ (Nat.le_of_succ_le ht) hlt hji
      · have hjeq : j = ⟨t, ht⟩ := Fin.ext heq
        subst hjeq
        exact mpHouseholderQRStep_apply_of_col_eq_row_gt hnm _ ⟨t, ht⟩ ρ hji

/-- Computed upper-trapezoidal factor `R_hat = A^{(n)}` produced by `n`-step mixed-precision
Householder QR factorization (`n ≤ m`). -/
noncomputable def mpHouseholderR {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) : Matrix (Fin m) (Fin n) ℝ :=
  mpHouseholderQRState hnm A ρ n le_rfl

/-- Definitional expansion of `mpHouseholderR`. -/
theorem mpHouseholderR_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderR hnm A ρ = mpHouseholderQRState hnm A ρ n le_rfl := by rfl

/-- The computed factor `mpHouseholderR hnm A ρ` is upper trapezoidal. -/
theorem mpHouseholderR_isUpperTrapezoidal {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    (mpHouseholderR hnm A ρ).IsUpperTrapezoidal :=
  Matrix.isUpperTrapezoidal_iff.mpr fun _ j hji ↦
    mpHouseholderQRState_eq_zero_of_lt hnm A ρ le_rfl j.isLt hji

/-- Active column subvector `x_k` extracted at step `k : Fin n` from the computed working matrix
`A^{(k)}`. -/
noncomputable def mpHouseholderActiveCol {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (k : Fin n) : Fin (m - k.1) → ℝ :=
  activeCol (mpHouseholderQRState hnm A ρ k.1 k.isLt.le) k

/-- Definitional expansion of `mpHouseholderActiveCol`. -/
theorem mpHouseholderActiveCol_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (k : Fin n) :
    mpHouseholderActiveCol hnm A ρ k =
      activeCol (mpHouseholderQRState hnm A ρ k.1 k.isLt.le) k := by rfl

/-- Exact embedded `m × m` orthogonal reflector `P_k` associated with the `k`-th active column
of `A^{(k)}`. -/
noncomputable def mpHouseholderExactP {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (k : Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  activeExactReflector hnm (mpHouseholderQRState hnm A ρ k.1 k.isLt.le) k

/-- Definitional expansion of `mpHouseholderExactP`. -/
theorem mpHouseholderExactP_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (k : Fin n) :
    mpHouseholderExactP hnm A ρ k =
      activeExactReflector hnm (mpHouseholderQRState hnm A ρ k.1 k.isLt.le) k := by rfl

/-- Every exact QR reflector `mpHouseholderExactP hnm A ρ k` is symmetric. -/
@[simp] theorem mpHouseholderExactP_transpose {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (k : Fin n) :
    (mpHouseholderExactP hnm A ρ k)ᵀ = mpHouseholderExactP hnm A ρ k := by
  rw [mpHouseholderExactP_def]; exact activeExactReflector_transpose hnm _ k

/-- Every exact QR reflector `mpHouseholderExactP hnm A ρ k` lies in
`Matrix.unitaryGroup (Fin m) ℝ`. -/
theorem mpHouseholderExactP_mem_unitaryGroup {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (k : Fin n) :
    mpHouseholderExactP hnm A ρ k ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [mpHouseholderExactP_def]; exact activeExactReflector_mem_unitaryGroup hnm _ k

/-- Every exact QR reflector `mpHouseholderExactP hnm A ρ k` is involutive. -/
@[simp] theorem mpHouseholderExactP_mul_self {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (k : Fin n) :
    mpHouseholderExactP hnm A ρ k * mpHouseholderExactP hnm A ρ k = 1 := by
  rw [mpHouseholderExactP_def]; exact activeExactReflector_mul_self hnm _ k

/-- Exact accumulated orthogonal factor `Q = P_0 P_1 ⋯ P_{n-1} = (P_{n-1} ⋯ P_0)ᵀ` associated with
the computed active columns of mixed-precision Householder QR. -/
noncomputable def mpHouseholderExactQ {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) : Matrix (Fin m) (Fin m) ℝ :=
  (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k).prod

/-- Definitional expansion of `mpHouseholderExactQ`. -/
theorem mpHouseholderExactQ_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderExactQ hnm A ρ =
      (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k).prod := by rfl

/-- Exact accumulated transpose orthogonal factor `Qᵀ = P_{n-1} ⋯ P_1 P_0`. -/
noncomputable def mpHouseholderExactQTranspose {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) : Matrix (Fin m) (Fin m) ℝ :=
  (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k).reverse.prod

/-- Definitional expansion of `mpHouseholderExactQTranspose`. -/
theorem mpHouseholderExactQTranspose_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderExactQTranspose hnm A ρ =
      (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k).reverse.prod := by rfl

/-- Transpose identity `(mpHouseholderExactQ hnm A ρ)ᵀ = mpHouseholderExactQTranspose hnm A ρ`. -/
@[simp] theorem mpHouseholderExactQ_transpose {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    (mpHouseholderExactQ hnm A ρ)ᵀ = mpHouseholderExactQTranspose hnm A ρ := by
  rw [mpHouseholderExactQ_def, mpHouseholderExactQTranspose_def, Matrix.transpose_list_prod]
  have hL : (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k).map transpose =
      List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun k ↦ mpHouseholderExactP_transpose hnm A ρ k)
  rw [hL]

/-- Transpose identity `(mpHouseholderExactQTranspose hnm A ρ)ᵀ = mpHouseholderExactQ hnm A ρ`. -/
@[simp] theorem mpHouseholderExactQTranspose_transpose {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    (mpHouseholderExactQTranspose hnm A ρ)ᵀ = mpHouseholderExactQ hnm A ρ := by
  rw [← mpHouseholderExactQ_transpose, transpose_transpose]

/-- `mpHouseholderExactQ hnm A ρ` lies in `Matrix.unitaryGroup (Fin m) ℝ`. -/
theorem mpHouseholderExactQ_mem_unitaryGroup {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderExactQ hnm A ρ ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [mpHouseholderExactQ_def]
  refine Matrix.list_prod_mem_unitaryGroup _ fun M hM ↦ ?_
  rw [List.mem_ofFn] at hM; rcases hM with ⟨k, rfl⟩
  exact mpHouseholderExactP_mem_unitaryGroup hnm A ρ k

/-- `mpHouseholderExactQTranspose hnm A ρ` lies in `Matrix.unitaryGroup (Fin m) ℝ`. -/
theorem mpHouseholderExactQTranspose_mem_unitaryGroup {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderExactQTranspose hnm A ρ ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [← mpHouseholderExactQ_transpose]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mem (mpHouseholderExactQ_mem_unitaryGroup hnm A ρ)

/-- Orthogonality identity `Q * Qᵀ = 1` for `mpHouseholderExactQ`. -/
@[simp] theorem mpHouseholderExactQ_mul_exactQTranspose {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderExactQ hnm A ρ * mpHouseholderExactQTranspose hnm A ρ = 1 := by
  have h := mem_unitaryGroup_iff.mp (mpHouseholderExactQ_mem_unitaryGroup hnm A ρ)
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    mpHouseholderExactQ_transpose] using h

/-- Orthogonality identity `Qᵀ * Q = 1` for `mpHouseholderExactQ`. -/
@[simp] theorem mpHouseholderExactQTranspose_mul_exactQ {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderExactQTranspose hnm A ρ * mpHouseholderExactQ hnm A ρ = 1 := by
  have h := mem_unitaryGroup_iff'.mp (mpHouseholderExactQ_mem_unitaryGroup hnm A ρ)
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    mpHouseholderExactQ_transpose] using h

/-- Prefix accumulated transpose orthogonal matrix `P_{t-1} ⋯ P_0` for `0 ≤ t ≤ n`. -/
noncomputable def mpHouseholderExactQTransposePrefix {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (t : ℕ) (ht : t ≤ n) :
    Matrix (Fin m) (Fin m) ℝ :=
  (List.ofFn fun k : Fin t ↦
    mpHouseholderExactP hnm A ρ ⟨k.1, lt_of_lt_of_le k.isLt ht⟩).reverse.prod

/-- Definitional expansion of `mpHouseholderExactQTransposePrefix`. -/
theorem mpHouseholderExactQTransposePrefix_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (t : ℕ) (ht : t ≤ n) :
    mpHouseholderExactQTransposePrefix hnm A ρ t ht =
      (List.ofFn fun k : Fin t ↦
        mpHouseholderExactP hnm A ρ ⟨k.1, lt_of_lt_of_le k.isLt ht⟩).reverse.prod := by rfl

/-- Base case (`t = 0`) of `mpHouseholderExactQTransposePrefix`. -/
@[simp] theorem mpHouseholderExactQTransposePrefix_zero {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (h0 : 0 ≤ n) :
    mpHouseholderExactQTransposePrefix hnm A ρ 0 h0 = 1 := by
  simp [mpHouseholderExactQTransposePrefix_def]

/-- Step recurrence (`t + 1 ≤ n`) of `mpHouseholderExactQTransposePrefix`. -/
theorem mpHouseholderExactQTransposePrefix_succ {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) {t : ℕ} (ht : t + 1 ≤ n) :
    mpHouseholderExactQTransposePrefix hnm A ρ (t + 1) ht =
      mpHouseholderExactP hnm A ρ ⟨t, ht⟩ *
        mpHouseholderExactQTransposePrefix hnm A ρ t (Nat.le_of_succ_le ht) := by
  rw [mpHouseholderExactQTransposePrefix_def, mpHouseholderExactQTransposePrefix_def,
    List.ofFn_succ', List.concat_eq_append, List.reverse_concat, List.prod_cons]; rfl

/-- Full prefix (`t = n`) equals `mpHouseholderExactQTranspose`. -/
@[simp] theorem mpHouseholderExactQTransposePrefix_full {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) :
    mpHouseholderExactQTransposePrefix hnm A ρ n le_rfl =
      mpHouseholderExactQTranspose hnm A ρ := by
  rw [mpHouseholderExactQTransposePrefix_def, mpHouseholderExactQTranspose_def]

/-- Per-step evolution of an already finished column (`j.1 < k.1`): column `j` is unchanged by
step `k` and is fixed exactly by `P_k` (zero perturbation). -/
theorem mpHouseholderQRState_step_col_lt {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) {k : Fin n} {j : Fin n} (hjk : j.1 < k.1) :
    (fun i ↦ mpHouseholderQRState hnm A ρ (k.1 + 1) k.isLt i j) =
      (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i j) ∧
    mpHouseholderExactP hnm A ρ k *ᵥ
        (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i j) =
      (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i j) := by
  constructor
  · ext i
    rw [mpHouseholderQRState_succ]
    exact mpHouseholderQRStep_apply_of_col_lt hnm _ ⟨k.1, k.isLt⟩ ρ i hjk
  · rw [mpHouseholderExactP_def]
    refine activeExactReflector_mulVec_eq_self_of_vanish hnm _ k fun i hi ↦ ?_
    exact mpHouseholderQRState_eq_zero_of_lt hnm A ρ k.isLt.le hjk (lt_of_lt_of_le hjk hi)

/-- Per-step evolution of the active column (`j = k`): the discrepancy between the updated active
column and `P_k *ᵥ col_k(A^{(k)})` is `(α_hat_k - α_k) • e_k`, whose Euclidean norm is
`|α_hat_k - α_k|`. -/
theorem mpHouseholderQRState_step_col_eq {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (k : Fin n) :
    have : NeZero (m - k.1) := ⟨by omega⟩
    (fun i ↦ mpHouseholderQRState hnm A ρ (k.1 + 1) k.isLt i k) -
        mpHouseholderExactP hnm A ρ k *ᵥ
          (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i k) =
      (mpHouseholderAlpha (mpHouseholderActiveCol hnm A ρ k) (ρ.refl k) -
        householderAlpha (mpHouseholderActiveCol hnm A ρ k)) •
        Pi.single (⟨k.1, lt_of_lt_of_le k.isLt hnm⟩ : Fin m) 1 ∧
    ‖WithLp.toLp 2 ((fun i ↦ mpHouseholderQRState hnm A ρ (k.1 + 1) k.isLt i k) -
        mpHouseholderExactP hnm A ρ k *ᵥ
          (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i k))‖ =
      |mpHouseholderAlpha (mpHouseholderActiveCol hnm A ρ k) (ρ.refl k) -
        householderAlpha (mpHouseholderActiveCol hnm A ρ k)| := by
  have : NeZero (m - k.1) := ⟨by omega⟩
  have hvec : (fun i ↦ mpHouseholderQRState hnm A ρ (k.1 + 1) k.isLt i k) -
      mpHouseholderExactP hnm A ρ k *ᵥ
        (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i k) =
      (mpHouseholderAlpha (mpHouseholderActiveCol hnm A ρ k) (ρ.refl k) -
        householderAlpha (mpHouseholderActiveCol hnm A ρ k)) •
        Pi.single (⟨k.1, lt_of_lt_of_le k.isLt hnm⟩ : Fin m) 1 := by
    rw [mpHouseholderExactP_def, mpHouseholderActiveCol_def]
    simpa only [mpHouseholderQRState_succ] using
      mpHouseholderQRStep_col_eq_sub_exact hnm (mpHouseholderQRState hnm A ρ k.1 k.isLt.le) k ρ
  refine ⟨hvec, ?_⟩
  rw [hvec]
  set c : ℝ := mpHouseholderAlpha (mpHouseholderActiveCol hnm A ρ k) (ρ.refl k) -
    householderAlpha (mpHouseholderActiveCol hnm A ρ k)
  set idx : Fin m := ⟨k.1, lt_of_lt_of_le k.isLt hnm⟩
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, sq_abs]
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro hmem
    exact absurd (Finset.mem_univ idx) hmem

/-- Per-step evolution of a trailing column (`k.1 < j.1`): column `j` evolves by
`mpApplyEmbeddedReflector`. -/
theorem mpHouseholderQRState_step_col_gt {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) {k j : Fin n} (hkj : k.1 < j.1) :
    (fun i ↦ mpHouseholderQRState hnm A ρ (k.1 + 1) k.isLt i j) =
      mpApplyEmbeddedReflector k.1 (lt_of_lt_of_le k.isLt hnm)
        (mpHouseholderActiveCol hnm A ρ k) (ρ.refl k) (ρ.app k j)
        (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i j) := by
  ext i
  rw [mpHouseholderQRState_succ, mpHouseholderActiveCol_def]
  exact mpHouseholderQRStep_apply_of_col_gt hnm _ ⟨k.1, k.isLt⟩ ρ i hkj

/-- Generic backward-error product composition for column `j` of `mpHouseholderR`: if for every
step `k : Fin n` there exists `ΔP` satisfying `Good k ΔP` with
`col_j(A^{(k+1)}) = (P_k + ΔP) *ᵥ col_j(A^{(k)})`, then there exists
`ΔP : Fin n → Matrix (Fin m) (Fin m) ℝ` with `∀ k, Good k (ΔP k)` and
`col_j(R_hat) = (P_{n-1} + ΔP_{n-1}) ⋯ (P_0 + ΔP_0) *ᵥ col_j(A)`. -/
theorem mpHouseholderR_col_exists_perturbation_prod {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (j : Fin n)
    (Good : Fin n → Matrix (Fin m) (Fin m) ℝ → Prop)
    (hstep : ∀ k : Fin n,
      ∃ ΔP : Matrix (Fin m) (Fin m) ℝ, Good k ΔP ∧
        (fun i ↦ mpHouseholderQRState hnm A ρ (k.1 + 1) k.isLt i j) =
          (mpHouseholderExactP hnm A ρ k + ΔP) *ᵥ
            (fun i ↦ mpHouseholderQRState hnm A ρ k.1 k.isLt.le i j)) :
    ∃ ΔP : Fin n → Matrix (Fin m) (Fin m) ℝ,
      (∀ k, Good k (ΔP k)) ∧
        (fun i ↦ mpHouseholderR hnm A ρ i j) =
          (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k + ΔP k).reverse.prod *ᵥ
            (fun i ↦ A i j) := by
  choose ΔP hGood hEq using hstep
  refine ⟨ΔP, hGood, ?_⟩
  have hprefix : ∀ (t : ℕ) (ht : t ≤ n),
      (fun i ↦ mpHouseholderQRState hnm A ρ t ht i j) =
        (List.ofFn fun k : Fin t ↦
          mpHouseholderExactP hnm A ρ ⟨k.1, lt_of_lt_of_le k.isLt ht⟩ +
            ΔP ⟨k.1, lt_of_lt_of_le k.isLt ht⟩).reverse.prod *ᵥ (fun i ↦ A i j) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hEq ⟨t, ht⟩, ih (Nat.le_of_succ_le ht), List.ofFn_succ', List.concat_eq_append,
        List.reverse_concat, List.prod_cons, ← mulVec_mulVec]; rfl
  simpa only [mpHouseholderR_def] using hprefix n le_rfl

/-- Exact-arithmetic state recovery: with `QRRound.zero m n`, after `t` steps
`A^{(t)} = Q_tᵀ * A`. -/
theorem mpHouseholderQRState_zero_round {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ {t : ℕ} (ht : t ≤ n),
      mpHouseholderQRState hnm A (QRRound.zero m n) t ht =
        mpHouseholderExactQTransposePrefix hnm A (QRRound.zero m n) t ht * A
  | 0, _ => by simp
  | t + 1, ht => by
      rw [mpHouseholderQRState_succ, mpHouseholderExactQTransposePrefix_succ, Matrix.mul_assoc,
        ← mpHouseholderQRState_zero_round hnm A (Nat.le_of_succ_le ht),
        mpHouseholderExactP_def]
      exact mpHouseholderQRStep_zero_round hnm _ ⟨t, ht⟩ fun i j hjt hji ↦
        mpHouseholderQRState_eq_zero_of_lt hnm A (QRRound.zero m n)
          (Nat.le_of_succ_le ht) hjt hji

/-- Exact-arithmetic recovery for `mpHouseholderR`: `R = Qᵀ * A`. -/
theorem mpHouseholderR_zero_round {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    mpHouseholderR hnm A (QRRound.zero m n) =
      mpHouseholderExactQTranspose hnm A (QRRound.zero m n) * A := by
  simpa only [mpHouseholderR_def, mpHouseholderExactQTransposePrefix_full] using
    mpHouseholderQRState_zero_round hnm A le_rfl

/-- Exact-arithmetic QR factorization identity: `A = Q * R`. -/
theorem eq_mpHouseholderExactQ_mul_R_zero_round {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    A = mpHouseholderExactQ hnm A (QRRound.zero m n) * mpHouseholderR hnm A (QRRound.zero m n) := by
  rw [mpHouseholderR_zero_round, ← Matrix.mul_assoc, mpHouseholderExactQ_mul_exactQTranspose,
    Matrix.one_mul]

/-- Sequential mixed-precision application of the first `t` computed QR reflectors (`0 ≤ t ≤ n`)
to a vector `b : Fin m → ℝ`, in the order `0, 1, ..., t - 1` used to form `Qᵀ`. -/
noncomputable def mpApplyQRReflectorsVec {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n)
    (σ : (k : Fin n) → ApplyRound (m - k.1)) (b : Fin m → ℝ) :
    (t : ℕ) → t ≤ n → Fin m → ℝ
  | 0, _ => b
  | t + 1, ht =>
      let k : Fin n := ⟨t, ht⟩
      mpApplyEmbeddedReflector k.1 (lt_of_lt_of_le k.isLt hnm)
        (mpHouseholderActiveCol hnm A ρ k) (ρ.refl k) (σ k)
        (mpApplyQRReflectorsVec hnm A ρ σ b t (Nat.le_of_succ_le ht))

/-- Base step (`t = 0`) of `mpApplyQRReflectorsVec`. -/
@[simp] theorem mpApplyQRReflectorsVec_zero {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n)
    (σ : (k : Fin n) → ApplyRound (m - k.1)) (b : Fin m → ℝ) (h0 : 0 ≤ n) :
    mpApplyQRReflectorsVec hnm A ρ σ b 0 h0 = b := by rfl

/-- Step recurrence (`t + 1 ≤ n`) of `mpApplyQRReflectorsVec`. -/
theorem mpApplyQRReflectorsVec_succ {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n)
    (σ : (k : Fin n) → ApplyRound (m - k.1)) (b : Fin m → ℝ) {t : ℕ} (ht : t + 1 ≤ n) :
    mpApplyQRReflectorsVec hnm A ρ σ b (t + 1) ht =
      mpApplyEmbeddedReflector t (lt_of_lt_of_le ht hnm)
        (mpHouseholderActiveCol hnm A ρ ⟨t, ht⟩) (ρ.refl ⟨t, ht⟩) (σ ⟨t, ht⟩)
        (mpApplyQRReflectorsVec hnm A ρ σ b t (Nat.le_of_succ_le ht)) := by rfl

/-- Exact-arithmetic recovery for `mpApplyQRReflectorsVec`. -/
theorem mpApplyQRReflectorsVec_zero_round {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∀ {t : ℕ} (ht : t ≤ n),
      mpApplyQRReflectorsVec hnm A (QRRound.zero m n) (fun k ↦ ApplyRound.zero (m - k.1)) b t ht =
        mpHouseholderExactQTransposePrefix hnm A (QRRound.zero m n) t ht *ᵥ b
  | 0, _ => by simp
  | t + 1, ht => by
      rw [mpApplyQRReflectorsVec_succ, mpHouseholderExactQTransposePrefix_succ, ← mulVec_mulVec,
        ← mpApplyQRReflectorsVec_zero_round hnm A b (Nat.le_of_succ_le ht), QRRound.zero_refl,
        mpApplyEmbeddedReflector_zero_round, mpHouseholderExactP_def, activeExactReflector_def,
        mpHouseholderActiveCol_def]

/-- Generic backward-error product composition for `mpApplyQRReflectorsVec`: if each step `k`
admits an embedded perturbation `ΔP` satisfying `Good k ΔP` on every vector, then
`mpApplyQRReflectorsVec hnm A ρ σ b n le_rfl` equals a perturbed product
`(P_{n-1} + ΔP_{n-1}) ⋯ (P_0 + ΔP_0) *ᵥ b` with `∀ k, Good k (ΔP k)`. -/
theorem mpApplyQRReflectorsVec_exists_perturbation_prod {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n)
    (σ : (k : Fin n) → ApplyRound (m - k.1)) (b : Fin m → ℝ)
    (Good : Fin n → Matrix (Fin m) (Fin m) ℝ → Prop)
    (hstep : ∀ (k : Fin n) (v : Fin m → ℝ),
      ∃ ΔP : Matrix (Fin m) (Fin m) ℝ, Good k ΔP ∧
        mpApplyEmbeddedReflector k.1 (lt_of_lt_of_le k.isLt hnm)
          (mpHouseholderActiveCol hnm A ρ k) (ρ.refl k) (σ k) v =
          (mpHouseholderExactP hnm A ρ k + ΔP) *ᵥ v) :
    ∃ ΔP : Fin n → Matrix (Fin m) (Fin m) ℝ,
      (∀ k, Good k (ΔP k)) ∧
        mpApplyQRReflectorsVec hnm A ρ σ b n le_rfl =
          (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k + ΔP k).reverse.prod *ᵥ b := by
  have hcol : ∀ k : Fin n,
      ∃ ΔP : Matrix (Fin m) (Fin m) ℝ, Good k ΔP ∧
        mpApplyQRReflectorsVec hnm A ρ σ b (k.1 + 1) k.isLt =
          (mpHouseholderExactP hnm A ρ k + ΔP) *ᵥ
            mpApplyQRReflectorsVec hnm A ρ σ b k.1 k.isLt.le := fun k ↦ by
    rw [mpApplyQRReflectorsVec_succ]
    exact hstep k (mpApplyQRReflectorsVec hnm A ρ σ b k.1 k.isLt.le)
  choose ΔP hGood hEq using hcol
  refine ⟨ΔP, hGood, ?_⟩
  have hprefix : ∀ (t : ℕ) (ht : t ≤ n),
      mpApplyQRReflectorsVec hnm A ρ σ b t ht =
        (List.ofFn fun k : Fin t ↦
          mpHouseholderExactP hnm A ρ ⟨k.1, lt_of_lt_of_le k.isLt ht⟩ +
            ΔP ⟨k.1, lt_of_lt_of_le k.isLt ht⟩).reverse.prod *ᵥ b := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hEq ⟨t, ht⟩, ih (Nat.le_of_succ_le ht), List.ofFn_succ', List.concat_eq_append,
        List.reverse_concat, List.prod_cons, ← mulVec_mulVec]; rfl
  exact hprefix n le_rfl

/-- Computed transpose orthogonal factor `Q_hatᵀ` obtained by applying the `n` computed QR
reflectors to the `m × m` identity matrix in the order `0, 1, ..., n - 1`. -/
noncomputable def mpHouseholderQHatTranspose {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (σQ : QRound m n) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    mpApplyQRReflectorsVec hnm A ρ (fun k ↦ σQ.appQ k j)
      (fun l ↦ (1 : Matrix (Fin m) (Fin m) ℝ) l j) n le_rfl i

/-- Definitional expansion of `mpHouseholderQHatTranspose`. -/
theorem mpHouseholderQHatTranspose_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (σQ : QRound m n) :
    mpHouseholderQHatTranspose hnm A ρ σQ =
      Matrix.of fun i j ↦
        mpApplyQRReflectorsVec hnm A ρ (fun k ↦ σQ.appQ k j)
          (fun l ↦ (1 : Matrix (Fin m) (Fin m) ℝ) l j) n le_rfl i := by rfl

/-- Column `j` of `mpHouseholderQHatTranspose` equals `mpApplyQRReflectorsVec` applied to the
`j`-th standard basis vector. -/
theorem mpHouseholderQHatTranspose_col {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (σQ : QRound m n) (j : Fin m) :
    (fun i ↦ mpHouseholderQHatTranspose hnm A ρ σQ i j) =
      mpApplyQRReflectorsVec hnm A ρ (fun k ↦ σQ.appQ k j)
        (fun l ↦ (1 : Matrix (Fin m) (Fin m) ℝ) l j) n le_rfl := by rfl

/-- Exact-arithmetic recovery for `mpHouseholderQHatTranspose`: `Q_hatᵀ = Qᵀ`. -/
theorem mpHouseholderQHatTranspose_zero_round {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    mpHouseholderQHatTranspose hnm A (QRRound.zero m n) (QRound.zero m n) =
      mpHouseholderExactQTranspose hnm A (QRRound.zero m n) := by
  ext i j
  rw [mpHouseholderQHatTranspose_def, of_apply]
  have h0 : (fun k : Fin n ↦ (QRound.zero m n).appQ k j) =
      fun k : Fin n ↦ ApplyRound.zero (m - k.1) :=
    funext fun k ↦ QRound.zero_appQ m n k j
  rw [h0, mpApplyQRReflectorsVec_zero_round, mpHouseholderExactQTransposePrefix_full,
    mulVec, dotProduct]
  simp [Matrix.one_apply]

/-- Computed orthogonal factor `Q_hat = (Q_hatᵀ)ᵀ` associated with mixed-precision Householder
QR. -/
noncomputable def mpHouseholderQHat {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (σQ : QRound m n) :
    Matrix (Fin m) (Fin m) ℝ :=
  (mpHouseholderQHatTranspose hnm A ρ σQ)ᵀ

/-- Definitional expansion of `mpHouseholderQHat`. -/
theorem mpHouseholderQHat_def {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (σQ : QRound m n) :
    mpHouseholderQHat hnm A ρ σQ = (mpHouseholderQHatTranspose hnm A ρ σQ)ᵀ := by rfl

/-- Transpose identity `(mpHouseholderQHat hnm A ρ σQ)ᵀ = mpHouseholderQHatTranspose hnm A ρ σQ`. -/
@[simp] theorem mpHouseholderQHat_transpose {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ : QRRound m n) (σQ : QRound m n) :
    (mpHouseholderQHat hnm A ρ σQ)ᵀ = mpHouseholderQHatTranspose hnm A ρ σQ := by
  rw [mpHouseholderQHat_def, transpose_transpose]

/-- Exact-arithmetic recovery for `mpHouseholderQHat`: `Q_hat = Q`. -/
theorem mpHouseholderQHat_zero_round {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    mpHouseholderQHat hnm A (QRRound.zero m n) (QRound.zero m n) =
      mpHouseholderExactQ hnm A (QRRound.zero m n) := by
  rw [mpHouseholderQHat_def, mpHouseholderQHatTranspose_zero_round,
    mpHouseholderExactQTranspose_transpose]

end HouseholderQRAlgorithm

end Papers.arxiv_2610_38537
