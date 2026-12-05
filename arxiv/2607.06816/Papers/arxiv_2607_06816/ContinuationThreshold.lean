module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Step-Difference, Clamped Continuation, and Threshold-Stitching Helpers

Discrete monotonicity invariants, clamped integer continuation (`v`-step concavity), and
threshold-stitching results supporting the backlog monotonicity and indexability proofs of
*Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially Observed
Markov Decision Process* (`main.tex`, `arXiv:2607.06816v1`,
Appendix A). All declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Step-difference and bounded-growth invariants**:
  `Papers.arxiv_2607_06816.IsAntitoneStepDiff`,
  `Papers.arxiv_2607_06816.isAntitoneStepDiff_def`,
  `Papers.arxiv_2607_06816.isAntitoneStepDiff_iff`,
  `Papers.arxiv_2607_06816.IsAntitoneStepDiff.antitone`,
  `Papers.arxiv_2607_06816.IsAntitoneStepDiff.antitone_step`,
  `Papers.arxiv_2607_06816.isAntitoneStepDiff_neg_mul`,
  `Papers.arxiv_2607_06816.isAntitoneStepDiff_sum`,
  `Papers.arxiv_2607_06816.HasBoundedStepGrowth`,
  `Papers.arxiv_2607_06816.hasBoundedStepGrowth_def`,
  `Papers.arxiv_2607_06816.hasBoundedStepGrowth_iff`,
  `Papers.arxiv_2607_06816.HasBoundedStepGrowth.sub_le_one_of_le`.
- **Clamped continuation**:
  `Papers.arxiv_2607_06816.clampedContinuation`,
  `Papers.arxiv_2607_06816.clampedContinuation_def`,
  `Papers.arxiv_2607_06816.clampedContinuation_apply`,
  `Papers.arxiv_2607_06816.antitone_clampedContinuation`,
  `Papers.arxiv_2607_06816.clampedContinuation_vstep_antitone`,
  `Papers.arxiv_2607_06816.antitone_clampedContinuation_vstep`,
  `Papers.arxiv_2607_06816.clampedContinuation_cross_diff`,
  `Papers.arxiv_2607_06816.clampedContinuation_cross_diff_nonneg`,
  `Papers.arxiv_2607_06816.clampedContinuation_nat_cross`,
  `Papers.arxiv_2607_06816.clampedContinuation_min_add_vstep`,
  `Papers.arxiv_2607_06816.clampedContinuation_natMin_add_vstep`,
  `Papers.arxiv_2607_06816.min_cap_cross_diff`.
- **Threshold stitching**:
  `Papers.arxiv_2607_06816.antitone_of_threshold`,
  `Papers.arxiv_2607_06816.exists_withTop_threshold_of_antitone_pred`,
  `Papers.arxiv_2607_06816.antitone_of_pred_threshold`.
- **Concrete non-vacuity witnesses**:
  `Papers.arxiv_2607_06816.isAntitoneStepDiff_neg_mul_witness`,
  `Papers.arxiv_2607_06816.hasBoundedStepGrowth_half_witness`,
  `Papers.arxiv_2607_06816.antitone_threshold_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- `\label{lem:continuation_vconcave}` (Appendix A, lines 932–938):
  `Papers.arxiv_2607_06816.IsAntitoneStepDiff`,
  `Papers.arxiv_2607_06816.clampedContinuation`,
  `Papers.arxiv_2607_06816.antitone_clampedContinuation`,
  `Papers.arxiv_2607_06816.clampedContinuation_vstep_antitone`,
  `Papers.arxiv_2607_06816.clampedContinuation_cross_diff`,
  `Papers.arxiv_2607_06816.clampedContinuation_nat_cross`,
  `Papers.arxiv_2607_06816.clampedContinuation_min_add_vstep`.
- `\label{lem:threshold}` (Appendix A, lines 962–969):
  `Papers.arxiv_2607_06816.antitone_of_threshold`,
  `Papers.arxiv_2607_06816.exists_withTop_threshold_of_antitone_pred`,
  `Papers.arxiv_2607_06816.antitone_of_pred_threshold`.
- `\label{lem:reduction}` / `\label{prop:indexability}` step-growth bound (Appendix A, lines
  1058, 1084–1098): `Papers.arxiv_2607_06816.HasBoundedStepGrowth`,
  `Papers.arxiv_2607_06816.HasBoundedStepGrowth.sub_le_one_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Step-difference and bounded-growth invariants -/

section StepInvariants

/-- A function `W : ℕ → ℝ` satisfies `IsAntitoneStepDiff v W` if `W` is antitone (non-increasing)
and its `v`-step difference `s ↦ W (s + v) - W s` is also antitone. -/
def IsAntitoneStepDiff (v : ℕ) (W : ℕ → ℝ) : Prop :=
  Antitone W ∧ Antitone fun s ↦ W (s + v) - W s

/-- Definitional equality for `IsAntitoneStepDiff`. -/
theorem isAntitoneStepDiff_def (v : ℕ) (W : ℕ → ℝ) :
    IsAntitoneStepDiff v W = (Antitone W ∧ Antitone fun s ↦ W (s + v) - W s) :=
  rfl

/-- Unfolding characterization of `IsAntitoneStepDiff`. -/
@[simp, grind =]
theorem isAntitoneStepDiff_iff (v : ℕ) (W : ℕ → ℝ) :
    IsAntitoneStepDiff v W ↔ Antitone W ∧ Antitone fun s ↦ W (s + v) - W s :=
  Iff.rfl

/-- Extraction of antitonicity from `IsAntitoneStepDiff`. -/
theorem IsAntitoneStepDiff.antitone {v : ℕ} {W : ℕ → ℝ} (hW : IsAntitoneStepDiff v W) :
    Antitone W :=
  hW.1

/-- Extraction of antitonicity of `v`-step differences from `IsAntitoneStepDiff`. -/
theorem IsAntitoneStepDiff.antitone_step {v : ℕ} {W : ℕ → ℝ} (hW : IsAntitoneStepDiff v W) :
    Antitone fun s ↦ W (s + v) - W s :=
  hW.2

/-- `IsAntitoneStepDiff` is preserved by pointwise equality. -/
theorem IsAntitoneStepDiff.congr {v : ℕ} {W₁ W₂ : ℕ → ℝ}
    (hW : IsAntitoneStepDiff v W₁) (heq : ∀ s, W₁ s = W₂ s) :
    IsAntitoneStepDiff v W₂ := by
  have hfun : W₁ = W₂ := funext heq
  subst hfun
  exact hW

/-- Constant functions satisfy `IsAntitoneStepDiff`. -/
theorem isAntitoneStepDiff_const (v : ℕ) (c : ℝ) : IsAntitoneStepDiff v fun _ ↦ c :=
  ⟨antitone_const, fun _ _ _ ↦ by simp⟩

/-- A negative linear function `s ↦ -(c * s)` with `0 ≤ c` satisfies `IsAntitoneStepDiff`. -/
theorem isAntitoneStepDiff_neg_mul {v : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsAntitoneStepDiff v fun s : ℕ ↦ -(c * (s : ℝ)) := by
  refine ⟨fun s₁ s₂ hs ↦ ?_, fun s₁ s₂ hs ↦ ?_⟩
  · have hcast : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hs
    nlinarith
  · push_cast
    linarith

/-- Sum of two functions satisfying `IsAntitoneStepDiff` satisfies `IsAntitoneStepDiff`. -/
theorem IsAntitoneStepDiff.add {v : ℕ} {W₁ W₂ : ℕ → ℝ}
    (h₁ : IsAntitoneStepDiff v W₁) (h₂ : IsAntitoneStepDiff v W₂) :
    IsAntitoneStepDiff v fun s ↦ W₁ s + W₂ s := by
  refine ⟨h₁.1.add h₂.1, fun s₁ s₂ hs ↦ ?_⟩
  have ha := h₁.2 hs
  have hb := h₂.2 hs
  linarith

/-- Scaling by a nonnegative scalar preserves `IsAntitoneStepDiff`. -/
theorem IsAntitoneStepDiff.smul_nonneg {v : ℕ} {W : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hW : IsAntitoneStepDiff v W) :
    IsAntitoneStepDiff v fun s ↦ c * W s := by
  refine ⟨fun s₁ s₂ hs ↦ mul_le_mul_of_nonneg_left (hW.1 hs) hc, fun s₁ s₂ hs ↦ ?_⟩
  have hstep := mul_le_mul_of_nonneg_left (hW.2 hs) hc
  linarith

/-- Nonnegative finite weighted sums preserve `IsAntitoneStepDiff`. -/
theorem isAntitoneStepDiff_sum {ι : Type*} (I : Finset ι) {v : ℕ}
    {w : ι → ℝ} {W : ι → ℕ → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hW : ∀ i ∈ I, IsAntitoneStepDiff v (W i)) :
    IsAntitoneStepDiff v fun s ↦ ∑ i ∈ I, w i * W i s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using isAntitoneStepDiff_const v 0
  | @insert a t ha ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a t)
    have hWa : IsAntitoneStepDiff v (W a) := hW a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hW i (Finset.mem_insert_of_mem hi))
    exact ((hWa.smul_nonneg hwa).add ht).congr fun s ↦
      (Finset.sum_insert (f := fun i ↦ w i * W i s) ha).symm

/-- A function `D : ℕ → ℝ` satisfies `HasBoundedStepGrowth v D` if `D` is monotone (non-decreasing)
and every `v`-step increment `D (s + v) - D s` is bounded above by `1`. -/
def HasBoundedStepGrowth (v : ℕ) (D : ℕ → ℝ) : Prop :=
  Monotone D ∧ ∀ s, D (s + v) - D s ≤ 1

/-- Definitional equality for `HasBoundedStepGrowth`. -/
theorem hasBoundedStepGrowth_def (v : ℕ) (D : ℕ → ℝ) :
    HasBoundedStepGrowth v D = (Monotone D ∧ ∀ s, D (s + v) - D s ≤ 1) :=
  rfl

/-- Unfolding characterization of `HasBoundedStepGrowth`. -/
@[simp, grind =]
theorem hasBoundedStepGrowth_iff (v : ℕ) (D : ℕ → ℝ) :
    HasBoundedStepGrowth v D ↔ Monotone D ∧ ∀ s, D (s + v) - D s ≤ 1 :=
  Iff.rfl

/-- Extraction of monotonicity from `HasBoundedStepGrowth`. -/
theorem HasBoundedStepGrowth.monotone {v : ℕ} {D : ℕ → ℝ} (hD : HasBoundedStepGrowth v D) :
    Monotone D :=
  hD.1

/-- Extraction of the `v`-step bound `≤ 1` from `HasBoundedStepGrowth`. -/
theorem HasBoundedStepGrowth.step_le_one {v : ℕ} {D : ℕ → ℝ} (hD : HasBoundedStepGrowth v D)
    (s : ℕ) : D (s + v) - D s ≤ 1 :=
  hD.2 s

/-- `HasBoundedStepGrowth` is preserved by pointwise equality. -/
theorem HasBoundedStepGrowth.congr {v : ℕ} {D₁ D₂ : ℕ → ℝ}
    (hD : HasBoundedStepGrowth v D₁) (heq : ∀ s, D₁ s = D₂ s) :
    HasBoundedStepGrowth v D₂ := by
  have hfun : D₁ = D₂ := funext heq
  subst hfun
  exact hD

/-- The zero function satisfies `HasBoundedStepGrowth`. -/
theorem hasBoundedStepGrowth_zero (v : ℕ) : HasBoundedStepGrowth v fun _ ↦ 0 :=
  ⟨monotone_const, fun _ ↦ by norm_num⟩

/-- If `D` has bounded `v`-step growth and `s₂ ≤ s₁ ≤ s₂ + v`, then `0 ≤ D s₁ - D s₂ ≤ 1`. -/
theorem HasBoundedStepGrowth.sub_le_one_of_le {v : ℕ} {D : ℕ → ℝ}
    (hD : HasBoundedStepGrowth v D) {s₁ s₂ : ℕ} (hle : s₂ ≤ s₁) (hle_add : s₁ ≤ s₂ + v) :
    0 ≤ D s₁ - D s₂ ∧ D s₁ - D s₂ ≤ 1 := by
  refine ⟨sub_nonneg.mpr (hD.1 hle), ?_⟩
  have hmono : D s₁ ≤ D (s₂ + v) := hD.1 hle_add
  have hstep : D (s₂ + v) - D s₂ ≤ 1 := hD.2 s₂
  linarith

end StepInvariants

/-! ### Clamped continuation and `v`-step concavity (`lem:continuation_vconcave`) -/

section ClampedContinuation

/-- Clamped integer extension `G(y) := W (max y 0)` of a value function `W : ℕ → ℝ`, realized
on `ℤ` via `Int.toNat`. -/
def clampedContinuation (W : ℕ → ℝ) (y : ℤ) : ℝ :=
  W y.toNat

/-- Definitional equality for `clampedContinuation`. -/
theorem clampedContinuation_def (W : ℕ → ℝ) (y : ℤ) :
    clampedContinuation W y = W y.toNat :=
  rfl

/-- Evaluation lemma for `clampedContinuation`. -/
@[simp, grind =]
theorem clampedContinuation_apply (W : ℕ → ℝ) (y : ℤ) :
    clampedContinuation W y = W y.toNat :=
  rfl

/-- On nonnegative integers, `clampedContinuation W (n : ℤ)` equals `W n`. -/
theorem clampedContinuation_natCast (W : ℕ → ℝ) (n : ℕ) :
    clampedContinuation W n = W n := by
  simp

/-- On differences of natural numbers, `clampedContinuation W ((m : ℤ) - n)` equals `W (m - n)`.
-/
theorem clampedContinuation_sub_natCast (W : ℕ → ℝ) (m n : ℕ) :
    clampedContinuation W ((m : ℤ) - (n : ℤ)) = W (m - n) := by
  simp

/-- On nonpositive integers, `clampedContinuation W y` clamps to `W 0`. -/
theorem clampedContinuation_of_nonpos (W : ℕ → ℝ) {y : ℤ} (hy : y ≤ 0) :
    clampedContinuation W y = W 0 := by
  simp [Int.toNat_of_nonpos hy]

/-- If `W : ℕ → ℝ` is antitone, then `clampedContinuation W : ℤ → ℝ` is antitone. -/
theorem antitone_clampedContinuation {W : ℕ → ℝ} (hW : Antitone W) :
    Antitone (clampedContinuation W) :=
  fun _ _ hy ↦ hW (Int.toNat_le_toNat hy)

/-- `v`-step concavity of the clamped continuation (`lem:continuation_vconcave`): if `W` is
antitone with antitone `v`-step differences, then `z ↦ G (z + v) - G z` drops across unit
increments `z ↦ z + 1`. -/
theorem clampedContinuation_vstep_antitone {v : ℕ} {W : ℕ → ℝ}
    (hW : IsAntitoneStepDiff v W) (z : ℤ) :
    clampedContinuation W (z + 1 + v) - clampedContinuation W (z + 1) ≤
      clampedContinuation W (z + v) - clampedContinuation W z := by
  by_cases hz_nonneg : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz_nonneg
    have h1 : ((n : ℤ) + 1 + (v : ℤ)).toNat = n + 1 + v := by omega
    have h2 : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have h3 : ((n : ℤ) + (v : ℤ)).toNat = n + v := by omega
    have h4 : (n : ℤ).toNat = n := by omega
    simp only [clampedContinuation_apply, h1, h2, h3, h4]
    exact hW.2 (Nat.le_succ n)
  · by_cases hz_mid : -(v : ℤ) ≤ z
    · have hz_neg : z < 0 := lt_of_not_ge hz_nonneg
      have hz_le : z ≤ 0 := hz_neg.le
      have hz1_le : z + 1 ≤ 0 := by omega
      have hle_nat : (z + (v : ℤ)).toNat ≤ (z + 1 + (v : ℤ)).toNat :=
        Int.toNat_le_toNat (by omega)
      have hW_le : W (z + 1 + (v : ℤ)).toNat ≤ W (z + (v : ℤ)).toNat := hW.1 hle_nat
      simp only [clampedContinuation_apply, Int.toNat_of_nonpos hz1_le,
        Int.toNat_of_nonpos hz_le]
      linarith
    · have hz_lt : z < -(v : ℤ) := lt_of_not_ge hz_mid
      have h1 : z + 1 + (v : ℤ) ≤ 0 := by omega
      have h2 : z + 1 ≤ 0 := by omega
      have h3 : z + (v : ℤ) ≤ 0 := by omega
      have h4 : z ≤ 0 := by omega
      simp only [clampedContinuation_apply, Int.toNat_of_nonpos h1, Int.toNat_of_nonpos h2,
        Int.toNat_of_nonpos h3, Int.toNat_of_nonpos h4]
      norm_num

/-- Full antitonicity of the `v`-step difference `z ↦ G (z + v) - G z` over `ℤ`. -/
theorem antitone_clampedContinuation_vstep {v : ℕ} {W : ℕ → ℝ}
    (hW : IsAntitoneStepDiff v W) :
    Antitone fun z : ℤ ↦ clampedContinuation W (z + v) - clampedContinuation W z := by
  refine antitone_int_of_succ_le fun z ↦ ?_
  exact clampedContinuation_vstep_antitone hW z

/-- Shift corollary of `clampedContinuation_vstep_antitone` centered at `y = z + v`, matching
the cross-difference inequality `(s, a) ↦ G (x + s - v * a)` in increasing-differences form. -/
theorem clampedContinuation_cross_diff {v : ℕ} {W : ℕ → ℝ}
    (hW : IsAntitoneStepDiff v W) (y : ℤ) :
    clampedContinuation W (y - v) - clampedContinuation W y ≤
      clampedContinuation W (y + 1 - v) - clampedContinuation W (y + 1) := by
  have h := clampedContinuation_vstep_antitone hW (y - v)
  have h1 : y - (v : ℤ) + 1 + (v : ℤ) = y + 1 := by ring
  have h2 : y - (v : ℤ) + 1 = y + 1 - (v : ℤ) := by ring
  have h3 : y - (v : ℤ) + (v : ℤ) = y := by ring
  rw [h1, h2, h3] at h
  linarith

/-- Nonnegativity form `(G y - G (y - v)) - (G (y + 1) - G (y - v + 1)) ≥ 0` of the clamped
continuation cross-difference. -/
theorem clampedContinuation_cross_diff_nonneg {v : ℕ} {W : ℕ → ℝ}
    (hW : IsAntitoneStepDiff v W) (y : ℤ) :
    0 ≤ (clampedContinuation W y - clampedContinuation W (y - v)) -
      (clampedContinuation W (y + 1) - clampedContinuation W (y - v + 1)) := by
  have h := clampedContinuation_cross_diff hW y
  have heq : y + 1 - (v : ℤ) = y - (v : ℤ) + 1 := by ring
  rw [heq] at h
  linarith

/-- Natural-number truncated-subtraction cross-difference corollary for `W (e - v * a)`. -/
theorem clampedContinuation_nat_cross {v : ℕ} {W : ℕ → ℝ}
    (hW : IsAntitoneStepDiff v W) (e a : ℕ) :
    W (e - v * (a + 1)) - W (e - v * a) ≤
      W (e + 1 - v * (a + 1)) - W (e + 1 - v * a) := by
  have h := clampedContinuation_cross_diff hW ((e : ℤ) - (v : ℤ) * (a : ℤ))
  have ha1 : (e : ℤ) - (v : ℤ) * (a : ℤ) - (v : ℤ) =
      (e : ℤ) - ((v * (a + 1) : ℕ) : ℤ) := by push_cast; ring
  have ha2 : (e : ℤ) - (v : ℤ) * (a : ℤ) + 1 - (v : ℤ) =
      ((e + 1 : ℕ) : ℤ) - ((v * (a + 1) : ℕ) : ℤ) := by push_cast; ring
  have ha3 : (e : ℤ) - (v : ℤ) * (a : ℤ) + 1 =
      ((e + 1 : ℕ) : ℤ) - ((v * a : ℕ) : ℤ) := by push_cast; ring
  have ha4 : (e : ℤ) - (v : ℤ) * (a : ℤ) =
      (e : ℤ) - ((v * a : ℕ) : ℤ) := by push_cast; ring
  rw [ha1, ha2, ha3, ha4] at h
  simpa only [clampedContinuation_sub_natCast] using h

/-- For any base demand `x : ℕ`, step `v : ℕ`, and capacity cap `k : ℕ`, the `v`-step increment
of fulfilled orders `s ↦ min (x + s + v) k - min (x + s) k` is antitone in `s : ℕ`. -/
theorem clampedContinuation_min_add_vstep (x v k : ℕ) :
    Antitone fun s : ℕ ↦ (min (x + s + v) k : ℝ) - (min (x + s) k : ℝ) := by
  refine antitone_nat_of_succ_le fun s ↦ ?_
  have hnat : min (x + (s + 1) + v) k + min (x + s) k ≤
      min (x + s + v) k + min (x + (s + 1)) k := by
    omega
  have hreal : (min (x + (s + 1) + v) k : ℝ) + (min (x + s) k : ℝ) ≤
      (min (x + s + v) k : ℝ) + (min (x + (s + 1)) k : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal ⊢
  linarith

/-- Natural-number-`min` version of `clampedContinuation_min_add_vstep`:
`s ↦ ((min (x + s + v) k : ℕ) : ℝ) - ((min (x + s) k : ℕ) : ℝ)` is antitone in `s : ℕ`. -/
theorem clampedContinuation_natMin_add_vstep (x v k : ℕ) :
    Antitone fun s : ℕ ↦ ((min (x + s + v) k : ℕ) : ℝ) - ((min (x + s) k : ℕ) : ℝ) := by
  simpa only [Nat.cast_min, Nat.cast_add] using clampedContinuation_min_add_vstep x v k

/-- Cross-difference inequality for capped fulfilled demand `min e m` when `m₁ ≤ m₂`:
`min e m₂ - min e m₁ ≤ min (e + 1) m₂ - min (e + 1) m₁`. -/
theorem min_cap_cross_diff {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (e : ℕ) :
    (min e m₂ : ℝ) - (min e m₁ : ℝ) ≤ (min (e + 1) m₂ : ℝ) - (min (e + 1) m₁ : ℝ) := by
  have hnat : min e m₂ + min (e + 1) m₁ ≤ min e m₁ + min (e + 1) m₂ := by
    omega
  have hreal : (min e m₂ : ℝ) + (min (e + 1) m₁ : ℝ) ≤
      (min e m₁ : ℝ) + (min (e + 1) m₂ : ℝ) := by
    exact_mod_cast hnat
  linarith

end ClampedContinuation

/-! ### Threshold stitching (`lem:threshold`) -/

section ThresholdStitching

/-- Threshold stitching lemma (`lem:threshold`): if `M` agrees with an antitone function `N`
below a threshold `s₀ : WithTop ℕ`, equals a constant `κ` at and above `s₀`, and satisfies the
seam inequality `κ ≤ N n` whenever `s₀ = n + 1`, then `M` is antitone on `ℕ`. -/
theorem antitone_of_threshold {M N : ℕ → ℝ} {κ : ℝ} {s₀ : WithTop ℕ}
    (hN : Antitone N)
    (hlt : ∀ s : ℕ, (s : WithTop ℕ) < s₀ → M s = N s)
    (hge : ∀ s : ℕ, s₀ ≤ (s : WithTop ℕ) → M s = κ)
    (hseam : ∀ n : ℕ, s₀ = ((n + 1 : ℕ) : WithTop ℕ) → κ ≤ N n) :
    Antitone M := by
  refine antitone_nat_of_succ_le fun s ↦ ?_
  rcases lt_or_ge ((s + 1 : ℕ) : WithTop ℕ) s₀ with hs1_lt | hs1_ge
  · have hs_lt : (s : WithTop ℕ) < s₀ := by
      refine lt_trans ?_ hs1_lt
      rw [← WithTop.coe_natCast s, ← WithTop.coe_natCast (s + 1), WithTop.coe_lt_coe]
      exact Nat.lt_succ_self s
    rw [hlt (s + 1) hs1_lt, hlt s hs_lt]
    exact hN (Nat.le_succ s)
  · rw [hge (s + 1) hs1_ge]
    rcases lt_or_ge (s : WithTop ℕ) s₀ with hs_lt | hs_ge
    · cases s₀ with
      | top =>
        exact False.elim (not_le_of_gt (WithTop.natCast_lt_top (s + 1)) hs1_ge)
      | coe m =>
        have hsm : s < m := by
          rw [← WithTop.coe_natCast s, WithTop.coe_lt_coe] at hs_lt
          exact hs_lt
        have hms1 : m ≤ s + 1 := by
          rw [← WithTop.coe_natCast (s + 1), WithTop.coe_le_coe] at hs1_ge
          exact hs1_ge
        have hm_eq : m = s + 1 := by omega
        subst hm_eq
        rw [hlt s hs_lt]
        exact hseam s rfl
    · rw [hge s hs_ge]

/-- Any downward-closed predicate `P : ℕ → Prop` admits a threshold `s₀ : WithTop ℕ` such that
`P s` holds if and only if `(s : WithTop ℕ) < s₀`. -/
theorem exists_withTop_threshold_of_antitone_pred {P : ℕ → Prop}
    (hP : ∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → P s₂ → P s₁) :
    ∃ s₀ : WithTop ℕ,
      (∀ s : ℕ, (s : WithTop ℕ) < s₀ ↔ P s) ∧
      (∀ s : ℕ, s₀ ≤ (s : WithTop ℕ) ↔ ¬ P s) := by
  classical
  by_cases hex : ∃ s : ℕ, ¬ P s
  · refine ⟨(Nat.find hex : WithTop ℕ), fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [← WithTop.coe_natCast s, ← WithTop.coe_natCast (Nat.find hex), WithTop.coe_lt_coe]
      constructor
      · intro hlt
        by_contra hnp
        exact Nat.lt_le_asymm hlt (Nat.find_min' hex hnp)
      · intro hp
        by_contra hge
        have hle : Nat.find hex ≤ s := not_lt.mp hge
        exact Nat.find_spec hex (hP hle hp)
    · rw [← WithTop.coe_natCast s, ← WithTop.coe_natCast (Nat.find hex), WithTop.coe_le_coe]
      constructor
      · intro hle hp
        exact Nat.find_spec hex (hP hle hp)
      · intro hnp
        exact Nat.find_min' hex hnp
  · refine ⟨⊤, fun s ↦ ?_, fun s ↦ ?_⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ WithTop.natCast_lt_top s⟩
      by_contra hnp
      exact hex ⟨s, hnp⟩
    · constructor
      · intro hle
        exact False.elim (not_le_of_gt (WithTop.natCast_lt_top s) hle)
      · intro hnp
        exact False.elim (hex ⟨s, hnp⟩)

/-- Predicate-threshold form of `antitone_of_threshold`: if `M` equals an antitone function `N`
on a downward-closed set `P : ℕ → Prop`, equals `κ` off `P`, and satisfies `κ ≤ N n` at any
transition `P n ∧ ¬ P (n + 1)`, then `M` is antitone on `ℕ`. -/
theorem antitone_of_pred_threshold {M N : ℕ → ℝ} {κ : ℝ} {P : ℕ → Prop}
    (hN : Antitone N)
    (hP : ∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → P s₂ → P s₁)
    (hM_true : ∀ s : ℕ, P s → M s = N s)
    (hM_false : ∀ s : ℕ, ¬ P s → M s = κ)
    (hseam : ∀ n : ℕ, P n → ¬ P (n + 1) → κ ≤ N n) :
    Antitone M := by
  obtain ⟨s₀, hs_lt, hs_ge⟩ := exists_withTop_threshold_of_antitone_pred hP
  refine antitone_of_threshold hN (fun s hs ↦ hM_true s ((hs_lt s).mp hs))
    (fun s hs ↦ hM_false s ((hs_ge s).mp hs)) (fun n hn ↦ ?_)
  have hn_lt : (n : WithTop ℕ) < s₀ := by
    rw [hn, ← WithTop.coe_natCast n, ← WithTop.coe_natCast (n + 1), WithTop.coe_lt_coe]
    exact Nat.lt_succ_self n
  have hn1_ge : s₀ ≤ ((n + 1 : ℕ) : WithTop ℕ) := by
    rw [hn]
  exact hseam n ((hs_lt n).mp hn_lt) ((hs_ge (n + 1)).mp hn1_ge)

end ThresholdStitching

/-! ### Concrete non-vacuity and sanity witnesses -/

section Witnesses

/-- Concrete witness for `IsAntitoneStepDiff`: linear terminal backlog penalty `s ↦ -(25 * s)`
with step `v = 2`. -/
theorem isAntitoneStepDiff_neg_mul_witness :
    IsAntitoneStepDiff 2 fun s : ℕ ↦ -((25 : ℝ) * (s : ℝ)) :=
  isAntitoneStepDiff_neg_mul (by norm_num)

/-- Concrete witness for `HasBoundedStepGrowth`: `s ↦ (s : ℝ) / 2` with `v = 2` has monotone
values and `2`-step increment `1 ≤ 1`, and satisfies the bounded intermediate-difference bound. -/
theorem hasBoundedStepGrowth_half_witness :
    HasBoundedStepGrowth 2 fun s : ℕ ↦ (s : ℝ) / 2 := by
  refine ⟨fun s₁ s₂ hs ↦ ?_, fun s ↦ ?_⟩
  · have hcast : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hs
    linarith
  · push_cast
    linarith

/-- Concrete witness for `antitone_of_threshold` stitched at `s₀ = 2`: `M 0 = 5`, `M 1 = 3`, and
`M s = 2` for `s ≥ 2`. -/
theorem antitone_threshold_witness :
    Antitone fun s : ℕ ↦ if s < 2 then (5 : ℝ) - 2 * (s : ℝ) else 2 := by
  refine antitone_of_threshold (N := fun s : ℕ ↦ (5 : ℝ) - 2 * (s : ℝ)) (κ := 2)
    (s₀ := ((2 : ℕ) : WithTop ℕ)) ?_ ?_ ?_ ?_
  · intro s₁ s₂ hs
    have hcast : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hs
    linarith
  · intro s hs
    have hlt : s < 2 := WithTop.coe_lt_coe.mp hs
    simp [hlt]
  · intro s hs
    have hge : 2 ≤ s := WithTop.coe_le_coe.mp hs
    simp [not_lt_of_ge hge]
  · intro n hn
    have hcoe : ((n + 1 : ℕ) : WithTop ℕ) = ((2 : ℕ) : WithTop ℕ) := hn.symm
    have hnat : n + 1 = 2 := by
      rw [← WithTop.coe_natCast (n + 1), ← WithTop.coe_natCast 2] at hcoe
      exact WithTop.coe_inj.mp hcoe
    have hn_eq : n = 1 := by omega
    subst hn_eq
    norm_num

end Witnesses

end Papers.arxiv_2607_06816
