module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2605_29448.WeakMatrixMonotone

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2605_29448.LoewnerTheorem
import Papers.arxiv_2605_29448.SpectralSubmodularity
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Non-Matrix-Monotonicity, Bounds on `ζ`, and Practical Weakly Submodular Families

Formalization of Section 3.2 (`\label{lem:concave-but-not-matrix-monotone}`, L970–1113) and
Appendix F
(L2405–2595, L2699–2900) of *How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix
Spectral Functions* (`arXiv:2605.29448v2`), proved unconditionally under standard Lean axioms.
Re-exports all weak DR submodularity, greedy maximization, and weakly matrix monotone spectral
function theorems from `Papers.arxiv_2605_29448.WeakMatrixMonotone`.

## Main declarations

- Failure of matrix monotonicity and submodularity for `phi1`, `phi2`, `phi3`:
  `not_isMatrixMonotoneOn_neg_deriv_phi1`, `not_isMatrixMonotoneOn_neg_deriv_phi2`,
  `not_isMatrixMonotoneOn_neg_deriv_phi3`,
  `not_posSemidef_loewnerMatrix_neg_deriv_phi3_{half,one,two}`,
  `not_forall_isSubmodular_matrixSpectralFun_{phi1,phi2,phi3}`.
- Bound on `ζ`:
  `bound_on_weakly_literal_disproof`, `smul_one_le_cfc_of_antitoneOn`,
  `cfc_le_smul_one_of_antitoneOn`, `isWeaklyMatrixAntitoneOn_Icc_of_antitoneOn`,
  `isNegWeaklyMatrixMonotoneOn_Icc_of_antitoneOn`, `bound_on_weakly_repaired`,
  `bound_on_weakly_repaired_of_contDiffOn`.
- Practical concave families (`\label{lem:some-useful-concave-functions-are-weakly-matrix-monotone}`
  in Appendix F): `isNegWeaklyMatrixMonotoneOn_neg_deriv_{phi1,phi2,phi3}_Icc`,
  `weaklyDRSubmodular_matrixSpectralFun_{phi1_norm,phi1,phi2,phi3}`.

## Formalization note (`neurips_2026_flat.tex` L2797–2799, L2821–2824)

In Lemma `\label{lem:bound-on-weakly}` (L2797–2799, L2821–2824), the inequality direction on
`ζ` is reversed: it asserts `ζ`-weak DR submodularity for `ζ ≥ ϕ'(ϱ)/ϕ'(0)` rather than
`0 ≤ ζ ≤ ϕ'(ϱ)/ϕ'(0)`. `bound_on_weakly_literal_disproof` refutes the literal claim at `ζ = 1`
for `phi2` on an explicit `Fin 5 × Fin 5` PSD Gram matrix, and `bound_on_weakly_repaired`
establishes the sharp bound for all `ζ ∈ [0, g ϱ / g 0]`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set Real
open scoped BigOperators MatrixOrder Topology

namespace Papers.arxiv_2605_29448

/-! ### Concave Functions Failing Matrix Monotonicity (`lem:concave-but-not-matrix-monotone`) -/

section NotMatrixMonotone

private lemma not_posSemidef_loewner2_of_det_neg {ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hpos : 0 < deriv ψ a) (hdet : deriv ψ a * deriv ψ b < ((ψ b - ψ a) / (b - a)) ^ 2) :
    ¬ (loewnerMatrix ψ (![a, b] : Fin 2 → ℝ)).PosSemidef := by
  intro hpsd
  let x : Fin 2 → ℝ := ![a, b]
  let M : Matrix (Fin 2) (Fin 2) ℝ := loewnerMatrix ψ x
  let v : Fin 2 → ℝ := ![M 0 1, -M 0 0]
  have hv : 0 ≤ star v ⬝ᵥ (M *ᵥ v) := hpsd.dotProduct_mulVec_nonneg v
  have h00 : M 0 0 = deriv ψ a := by simp [M, x]
  have h11 : M 1 1 = deriv ψ b := by simp [M, x]
  have h01 : M 0 1 = (ψ b - ψ a) / (b - a) := by
    change loewnerMatrix ψ x 0 1 = (ψ b - ψ a) / (b - a)
    rw [loewnerMatrix_apply_of_ne ψ x zero_ne_one]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
    have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp; ring
  have h10 : M 1 0 = M 0 1 := ((isSymm_loewnerMatrix ψ x).apply 1 0).symm
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, v,
    Matrix.cons_val_zero, Matrix.cons_val_one, h10] at hv
  have hquad : M 0 1 * (M 0 0 * M 0 1 + M 0 1 * -M 0 0) +
      -M 0 0 * (M 0 1 * M 0 1 + M 1 1 * -M 0 0) =
      M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by ring
  rw [hquad, h00, h11, h01] at hv
  have hnn : 0 ≤ deriv ψ a * deriv ψ b - ((ψ b - ψ a) / (b - a)) ^ 2 :=
    nonneg_of_mul_nonneg_right hv hpos
  linarith

private lemma not_isMatrixMonotoneOn_of_loewner2 {ψ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hnot : ¬ (loewnerMatrix ψ (![a, b] : Fin 2 → ℝ)).PosSemidef) :
    ¬ IsMatrixMonotoneOn ψ (Set.Ioi 0) := by
  intro hmono
  have hst : StrictMono (![a, b] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hpos : ∀ i : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [ha, ha.trans hab]
  exact hnot ((loewners_theorem_forward hmono).2 2 ![a, b] hst hpos)

private lemma hasDerivAt_phi1 {α β x : ℝ} (hxb : 0 < x + β) :
    HasDerivAt (phi1 α β) (α * (x + β) ^ (-α - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y + β) 1 x := (hasDerivAt_id x).add_const β
  have h2 := h1.rpow_const (p := -α) (Or.inl hxb.ne')
  have h3 := (hasDerivAt_const x (1 : ℝ)).sub h2
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [phi1_apply])).congr_deriv
    ?_
  ring

private lemma hasDerivAt_neg_deriv_phi1 {α β x : ℝ} (hxb : 0 < x + β) :
    HasDerivAt (fun y ↦ -deriv (phi1 α β) y) (α * (α + 1) * (x + β) ^ (-α - 2)) x := by
  have ha : HasDerivAt (fun y : ℝ ↦ y + β) 1 x := (hasDerivAt_id x).add_const β
  have hp := ha.rpow_const (p := -α - 1) (Or.inl hxb.ne')
  have h1 : HasDerivAt (fun y : ℝ ↦ -(α * (y + β) ^ (-α - 1)))
      (α * (α + 1) * (x + β) ^ (-α - 2)) x := by
    refine (hp.const_mul α).neg.congr_deriv ?_
    rw [show -α - 1 - 1 = -α - 2 by ring]; ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (show -β < x by linarith)] with y hy
  rw [(hasDerivAt_phi1 (show 0 < y + β by linarith [Set.mem_Ioi.mp hy])).deriv]

private lemma rpow_loewner_gap {p : ℝ} (hp : 1 < p) :
    p * (2 - 1) < (2 : ℝ) ^ ((p + 1) / 2) - (2 : ℝ) ^ ((1 - p) / 2) := by
  let h : ℝ → ℝ := fun t ↦ t ^ ((p + 1) / 2) - t ^ ((1 - p) / 2) - p * (t - 1)
  let h' : ℝ → ℝ := fun t ↦
    ((p + 1) / 2) * t ^ ((p - 1) / 2) - ((1 - p) / 2) * t ^ ((-p - 1) / 2) - p
  have hh_deriv : ∀ t > 0, HasDerivAt h (h' t) t := fun t ht ↦ by
    have h1 := Real.hasDerivAt_rpow_const (p := (p + 1) / 2) (Or.inl ht.ne')
    have h2 := Real.hasDerivAt_rpow_const (p := (1 - p) / 2) (Or.inl ht.ne')
    have h3 : HasDerivAt (fun x : ℝ ↦ p * (x - 1)) p t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul p
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp only [h', show (p + 1) / 2 - 1 = (p - 1) / 2 by ring,
      show (1 - p) / 2 - 1 = (-p - 1) / 2 by ring]
  have hh'_deriv : ∀ t > 0, HasDerivAt h'
      (((p ^ 2 - 1) / 4) * (t ^ ((p - 3) / 2) - t ^ ((-p - 3) / 2))) t := fun t ht ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (p := (p - 1) / 2) (Or.inl ht.ne')).const_mul
      ((p + 1) / 2)
    have h2 := (Real.hasDerivAt_rpow_const (p := (-p - 1) / 2) (Or.inl ht.ne')).const_mul
      ((1 - p) / 2)
    refine ((h1.sub h2).sub (hasDerivAt_const t p)).congr_deriv ?_
    rw [show (p - 1) / 2 - 1 = (p - 3) / 2 by ring,
      show (-p - 1) / 2 - 1 = (-p - 3) / 2 by ring]
    ring
  have hh'_strict : StrictMonoOn h' (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun t ht ↦ (hh'_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    have ht1 : 1 < t := by simpa [interior_Ici] using ht
    rw [(hh'_deriv t (by linarith)).deriv]
    refine mul_pos (by nlinarith) (sub_pos.mpr ?_)
    exact Real.rpow_lt_rpow_of_exponent_lt ht1 (by linarith)
  have hh_strict : StrictMonoOn h (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun t ht ↦ (hh_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    have ht1 : 1 < t := by simpa [interior_Ici] using ht
    rw [(hh_deriv t (by linarith)).deriv]
    have h1 : h' 1 = 0 := by simp [h']; ring
    rw [← h1]
    exact hh'_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht1.le) ht1
  have h0 : h 1 = 0 := by simp [h]
  have hgt : 0 < h 2 := by
    rw [← h0]
    exact hh_strict (Set.mem_Ici.mpr le_rfl) (by norm_num) (by norm_num)
  dsimp [h] at hgt
  linarith

/-- **`lem:concave-but-not-matrix-monotone` for `phi1` (L1000–1006, L2446–2482)**: for all
`α > 0` and `β > 0`, `-deriv (phi1 α β)` is not matrix monotone on `(0, ∞)`. -/
theorem not_isMatrixMonotoneOn_neg_deriv_phi1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ IsMatrixMonotoneOn (fun x ↦ -deriv (phi1 α β) x) (Set.Ioi 0) := by
  let ψ : ℝ → ℝ := fun x ↦ -deriv (phi1 α β) x
  let p : ℝ := α + 1
  have hp : 1 < p := by linarith
  let a : ℝ := β
  let b : ℝ := 3 * β
  have ha : 0 < a := hβ
  have hab : a < b := by dsimp [a, b]; linarith
  have hda : deriv ψ a = α * p * (2 * β) ^ (-p - 1) := by
    rw [(hasDerivAt_neg_deriv_phi1 (show 0 < a + β by dsimp [a]; linarith)).deriv]
    simp only [a, p, show β + β = 2 * β by ring, show -α - 2 = -p - 1 by dsimp [p]; ring]
  have hdb : deriv ψ b = α * p * (4 * β) ^ (-p - 1) := by
    rw [(hasDerivAt_neg_deriv_phi1 (show 0 < b + β by dsimp [b]; linarith)).deriv]
    simp only [b, p, show 3 * β + β = 4 * β by ring, show -α - 2 = -p - 1 by dsimp [p]; ring]
  have hψa : ψ a = -(α * (2 * β) ^ (-p)) := by
    dsimp [ψ, a]
    rw [(hasDerivAt_phi1 (show 0 < β + β by linarith)).deriv]
    simp only [p, show β + β = 2 * β by ring, show -α - 1 = -p by dsimp [p]; ring]
  have hψb : ψ b = -(α * (4 * β) ^ (-p)) := by
    dsimp [ψ, b]
    rw [(hasDerivAt_phi1 (show 0 < 3 * β + β by linarith)).deriv]
    simp only [p, show 3 * β + β = 4 * β by ring, show -α - 1 = -p by dsimp [p]; ring]
  refine not_isMatrixMonotoneOn_of_loewner2 ha hab (not_posSemidef_loewner2_of_det_neg hab ?_ ?_)
  · rw [hda]; positivity
  · have h2b : 0 < 2 * β := by linarith
    have h4eq : (4 : ℝ) * β = 2 * (2 * β) := by ring
    have hgap := rpow_loewner_gap hp
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hsq : p ^ 2 < ((2 : ℝ) ^ ((p + 1) / 2) - (2 : ℝ) ^ ((1 - p) / 2)) ^ 2 := by
      have hp0 : 0 ≤ p := by linarith
      nlinarith
    have h2pow : ((2 : ℝ) ^ ((p + 1) / 2) - (2 : ℝ) ^ ((1 - p) / 2)) ^ 2 =
        (2 : ℝ) ^ (p + 1) * (1 - (2 : ℝ) ^ (-p)) ^ 2 := by
      have h1 : (2 : ℝ) ^ ((p + 1) / 2) * (1 - (2 : ℝ) ^ (-p)) =
          (2 : ℝ) ^ ((p + 1) / 2) - (2 : ℝ) ^ ((1 - p) / 2) := by
        rw [mul_sub, mul_one, ← Real.rpow_add h2pos]
        congr 2; ring
      rw [← h1, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
      congr 2; push_cast; ring
    rw [h2pow] at hsq
    have hinv_ineq : p ^ 2 * (2 : ℝ) ^ (-p - 1) < (1 - (2 : ℝ) ^ (-p)) ^ 2 := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (-p - 1) := Real.rpow_pos_of_pos h2pos _
      have hmul := mul_lt_mul_of_pos_right hsq hpos1
      have hcancel : (2 : ℝ) ^ (p + 1) * (1 - (2 : ℝ) ^ (-p)) ^ 2 * (2 : ℝ) ^ (-p - 1) =
          (1 - (2 : ℝ) ^ (-p)) ^ 2 := by
        rw [mul_right_comm, ← Real.rpow_add h2pos]
        simp [show p + 1 + (-p - 1) = 0 by ring]
      linarith
    have hscale_pos : 0 < α ^ 2 * (2 * β) ^ (-2 * p - 2) := by positivity
    have hlhs : deriv ψ a * deriv ψ b =
        α ^ 2 * (2 * β) ^ (-2 * p - 2) * (p ^ 2 * (2 : ℝ) ^ (-p - 1)) := by
      rw [hda, hdb, h4eq, Real.mul_rpow h2pos.le h2b.le]
      have hrp : (2 * β) ^ (-p - 1) * (2 * β) ^ (-p - 1) = (2 * β) ^ (-2 * p - 2) := by
        rw [← Real.rpow_add h2b]; congr 1; ring
      calc
        α * p * (2 * β) ^ (-p - 1) * (α * p * ((2 : ℝ) ^ (-p - 1) * (2 * β) ^ (-p - 1))) =
            α ^ 2 * ((2 * β) ^ (-p - 1) * (2 * β) ^ (-p - 1)) * (p ^ 2 * (2 : ℝ) ^ (-p - 1)) := by
          ring
        _ = α ^ 2 * (2 * β) ^ (-2 * p - 2) * (p ^ 2 * (2 : ℝ) ^ (-p - 1)) := by rw [hrp]
    have hrhs : ((ψ b - ψ a) / (b - a)) ^ 2 =
        α ^ 2 * (2 * β) ^ (-2 * p - 2) * (1 - (2 : ℝ) ^ (-p)) ^ 2 := by
      rw [hψa, hψb, h4eq, Real.mul_rpow h2pos.le h2b.le, show b - a = 2 * β by dsimp [a, b]; ring]
      have hdiv : (-(α * ((2 : ℝ) ^ (-p) * (2 * β) ^ (-p))) - -(α * (2 * β) ^ (-p))) / (2 * β) =
          α * (2 * β) ^ (-p - 1) * (1 - (2 : ℝ) ^ (-p)) := by
        rw [Real.rpow_sub h2b, Real.rpow_one]
        field_simp [h2b.ne']
        ring
      rw [hdiv]
      have hrp : ((2 * β) ^ (-p - 1)) ^ 2 = (2 * β) ^ (-2 * p - 2) := by
        rw [sq, ← Real.rpow_add h2b]; congr 1; ring
      calc
        (α * (2 * β) ^ (-p - 1) * (1 - (2 : ℝ) ^ (-p))) ^ 2 =
            α ^ 2 * ((2 * β) ^ (-p - 1)) ^ 2 * (1 - (2 : ℝ) ^ (-p)) ^ 2 := by ring
        _ = α ^ 2 * (2 * β) ^ (-2 * p - 2) * (1 - (2 : ℝ) ^ (-p)) ^ 2 := by rw [hrp]
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_left hinv_ineq hscale_pos

private lemma hasDerivAt_phi2 (x : ℝ) : HasDerivAt phi2 (Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  refine ((hasDerivAt_const x (1 : ℝ)).sub h1).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [phi2_apply]) |>.congr_deriv ?_
  ring

private lemma deriv_phi2 (x : ℝ) : deriv phi2 x = Real.exp (-x) := (hasDerivAt_phi2 x).deriv

private lemma hasDerivAt_neg_deriv_phi2 (x : ℝ) :
    HasDerivAt (fun y ↦ -deriv phi2 y) (Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -Real.exp (-y)) (-(Real.exp (-x) * (-1))) x :=
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by rw [deriv_phi2])).congr_deriv ?_
  ring

/-- **`lem:concave-but-not-matrix-monotone` for `phi2` (L1000–1006, L2486–2548)**:
`-deriv phi2` is not matrix monotone on `(0, ∞)`. -/
theorem not_isMatrixMonotoneOn_neg_deriv_phi2 :
    ¬ IsMatrixMonotoneOn (fun x ↦ -deriv phi2 x) (Set.Ioi 0) := by
  refine not_isMatrixMonotoneOn_of_loewner2 (a := 1) (b := 3) zero_lt_one (by norm_num)
    (not_posSemidef_loewner2_of_det_neg (by norm_num) ?_ ?_)
  · rw [(hasDerivAt_neg_deriv_phi2 1).deriv]; exact Real.exp_pos _
  · rw [(hasDerivAt_neg_deriv_phi2 1).deriv, (hasDerivAt_neg_deriv_phi2 3).deriv]
    simp only [deriv_phi2]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hmul : Real.exp (-1) * Real.exp (-3) = Real.exp (-4) := by
      rw [← Real.exp_add]; norm_num
    rw [hmul]
    have hdiff : ((-Real.exp (-3) - -Real.exp (-1)) / (3 - 1)) ^ 2 =
        Real.exp (-4) * ((Real.exp 1 - Real.exp (-1)) / 2) ^ 2 := by
      have h1 : Real.exp (-1) = Real.exp (-2) * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (-3) = Real.exp (-2) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp (-2) ^ 2 = Real.exp (-4) := by
        rw [sq, ← Real.exp_add]; norm_num
      calc
        ((-Real.exp (-3) - -Real.exp (-1)) / (3 - 1)) ^ 2 =
            ((-(Real.exp (-2) * Real.exp (-1)) - -(Real.exp (-2) * Real.exp 1)) / (3 - 1)) ^ 2 := by
          rw [← h3, ← h1]
        _ = Real.exp (-2) ^ 2 * ((Real.exp 1 - Real.exp (-1)) / 2) ^ 2 := by ring
        _ = Real.exp (-4) * ((Real.exp 1 - Real.exp (-1)) / 2) ^ 2 := by rw [h4]
    rw [hdiff]
    have hgt1 : 1 < (Real.exp 1 - Real.exp (-1)) / 2 := by
      rw [Real.exp_neg]
      have hinv : (Real.exp 1)⁻¹ < (2.7 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he
      linarith [show (2.7 : ℝ)⁻¹ < 0.4 by norm_num]
    have hsq : 1 < ((Real.exp 1 - Real.exp (-1)) / 2) ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_left hsq (Real.exp_pos (-4))
    linarith

private lemma hasDerivAt_phi3 {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (phi3 α) ((1 + x ^ α) ^ (-1 / α - 1)) x := by
  have h1p : 0 < 1 + x ^ α := by positivity
  have hxa : HasDerivAt (fun y : ℝ ↦ 1 + y ^ α) (α * x ^ (α - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).const_add 1
  have hpow := hxa.rpow_const (p := -(1 / α)) (Or.inl h1p.ne')
  have hprod := (hasDerivAt_id x).mul hpow
  refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have h1y : 0 ≤ 1 + y ^ α := by
      have : 0 < y := Set.mem_Ioi.mp hy; positivity
    simp only [Pi.mul_apply, id_eq, phi3_apply, div_eq_mul_inv, ← Real.rpow_neg h1y]
  · have hxa_mul : x * (α * x ^ (α - 1)) = α * x ^ α := by
      have hmul : x * x ^ (α - 1) = x ^ α := by
        rw [← Real.rpow_one_add' hx.le (by linarith)]
        congr 1; ring
      calc
        x * (α * x ^ (α - 1)) = α * (x * x ^ (α - 1)) := by ring
        _ = α * x ^ α := by rw [hmul]
    have hsplit : (1 + x ^ α) ^ (-(1 / α)) = (1 + x ^ α) * (1 + x ^ α) ^ (-1 / α - 1) := by
      rw [← Real.rpow_one_add' h1p.le (by
        have : (1 : ℝ) + (-1 / α - 1) = -(1 / α) := by ring
        rw [this]; exact neg_ne_zero.mpr (one_div_ne_zero hα.ne'))]
      congr 1; ring
    simp only [id_eq]
    rw [show -(1 / α) - 1 = -1 / α - 1 by ring, hsplit]
    have hfact : 1 * ((1 + x ^ α) * (1 + x ^ α) ^ (-1 / α - 1)) +
        x * (α * x ^ (α - 1) * -(1 / α) * (1 + x ^ α) ^ (-1 / α - 1)) =
        (1 + x ^ α) ^ (-1 / α - 1) * (1 + x ^ α - (1 / α) * (x * (α * x ^ (α - 1)))) := by ring
    rw [hfact, hxa_mul]
    field_simp [hα.ne']
    ring

private lemma hasDerivAt_neg_deriv_phi3 {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (fun y ↦ -deriv (phi3 α) y)
      ((1 + α) * x ^ (α - 1) * (1 + x ^ α) ^ (-1 / α - 2)) x := by
  have h1p : 0 < 1 + x ^ α := by positivity
  have hxa : HasDerivAt (fun y : ℝ ↦ 1 + y ^ α) (α * x ^ (α - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).const_add 1
  have hpow := (hxa.rpow_const (p := -1 / α - 1) (Or.inl h1p.ne')).neg
  have hmain : HasDerivAt (fun y : ℝ ↦ -((1 + y ^ α) ^ (-1 / α - 1)))
      ((1 + α) * x ^ (α - 1) * (1 + x ^ α) ^ (-1 / α - 2)) x := by
    refine hpow.congr_deriv ?_
    rw [show -1 / α - 1 - 1 = -1 / α - 2 by ring]
    field_simp [hα.ne']
    ring
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  rw [(hasDerivAt_phi3 hα (Set.mem_Ioi.mp hy)).deriv]

/-- Explicit `2 × 2` Loewner witness for `phi3 (1/2)` at `(1, 9)` (L2561–2582). -/
theorem not_posSemidef_loewnerMatrix_neg_deriv_phi3_half :
    ¬ (loewnerMatrix (fun x ↦ -deriv (phi3 (1 / 2)) x) (![1, 9] : Fin 2 → ℝ)).PosSemidef := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hd1 := (hasDerivAt_neg_deriv_phi3 hα (by norm_num : (0 : ℝ) < 1)).deriv
  have hd9 := (hasDerivAt_neg_deriv_phi3 hα (by norm_num : (0 : ℝ) < 9)).deriv
  have h9half : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9mhalf : (9 : ℝ) ^ ((1 / 2 : ℝ) - 1) = 1 / 3 := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num), h9half]
    norm_num
  refine not_posSemidef_loewner2_of_det_neg (by norm_num) ?_ ?_
  · rw [hd1]; positivity
  · rw [hd1, hd9, (hasDerivAt_phi3 hα (by norm_num : (0 : ℝ) < 1)).deriv,
      (hasDerivAt_phi3 hα (by norm_num : (0 : ℝ) < 9)).deriv, h9half, h9mhalf]
    norm_num

/-- Explicit `2 × 2` Loewner witness for `phi3 1` at `(1, 2)` (L2583–2585). -/
theorem not_posSemidef_loewnerMatrix_neg_deriv_phi3_one :
    ¬ (loewnerMatrix (fun x ↦ -deriv (phi3 1) x) (![1, 2] : Fin 2 → ℝ)).PosSemidef := by
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hd1 := (hasDerivAt_neg_deriv_phi3 hα (by norm_num : (0 : ℝ) < 1)).deriv
  have hd2 := (hasDerivAt_neg_deriv_phi3 hα (by norm_num : (0 : ℝ) < 2)).deriv
  refine not_posSemidef_loewner2_of_det_neg (by norm_num) ?_ ?_
  · rw [hd1]; positivity
  · rw [hd1, hd2, (hasDerivAt_phi3 hα (by norm_num : (0 : ℝ) < 1)).deriv,
      (hasDerivAt_phi3 hα (by norm_num : (0 : ℝ) < 2)).deriv]
    norm_num

/-- Explicit `2 × 2` Loewner witness for `phi3 2` at `(1, 2)` (L2586–2589). -/
theorem not_posSemidef_loewnerMatrix_neg_deriv_phi3_two :
    ¬ (loewnerMatrix (fun x ↦ -deriv (phi3 2) x) (![1, 2] : Fin 2 → ℝ)).PosSemidef := by
  have hα : (0 : ℝ) < 2 := by norm_num
  have hd1 := (hasDerivAt_neg_deriv_phi3 hα (by norm_num : (0 : ℝ) < 1)).deriv
  have hd2 := (hasDerivAt_neg_deriv_phi3 hα (by norm_num : (0 : ℝ) < 2)).deriv
  refine not_posSemidef_loewner2_of_det_neg (by norm_num) ?_ ?_
  · rw [hd1]; positivity
  · rw [hd1, hd2, (hasDerivAt_phi3 hα (by norm_num : (0 : ℝ) < 1)).deriv,
      (hasDerivAt_phi3 hα (by norm_num : (0 : ℝ) < 2)).deriv]
    have h2_3 : (2 : ℝ) ^ (-1 / (2 : ℝ) - 1) = (2 * Real.sqrt 2)⁻¹ := by
      rw [show -1 / (2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have h5_3 : (5 : ℝ) ^ (-1 / (2 : ℝ) - 1) = (5 * Real.sqrt 5)⁻¹ := by
      rw [show -1 / (2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have h2_5 : (2 : ℝ) ^ (-1 / (2 : ℝ) - 2) = (4 * Real.sqrt 2)⁻¹ := by
      rw [show -1 / (2 : ℝ) - 2 = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, ← Real.sqrt_eq_rpow]
    have h5_5 : (5 : ℝ) ^ (-1 / (2 : ℝ) - 2) = (25 * Real.sqrt 5)⁻¹ := by
      rw [show -1 / (2 : ℝ) - 2 = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        show (5 : ℝ) ^ (2 : ℝ) = 25 by norm_num, ← Real.sqrt_eq_rpow]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsqrt10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hs10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
    have hs10_gt : (380 : ℝ) < 133 * Real.sqrt 10 := by
      have hsq : (380 : ℝ) ^ 2 < (133 * Real.sqrt 10) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    have hsimp_r : (1 + (2 : ℝ)) * (1 : ℝ) ^ ((2 : ℝ) - 1) * (1 + (1 : ℝ) ^ (2 : ℝ)) ^
          (-1 / (2 : ℝ) - 2) * ((1 + 2) * (2 : ℝ) ^ ((2 : ℝ) - 1) * (1 + (2 : ℝ) ^ (2 : ℝ)) ^
          (-1 / (2 : ℝ) - 2)) = 9 / (50 * Real.sqrt 10) := by
      rw [show (1 : ℝ) + (1 : ℝ) ^ (2 : ℝ) = 2 by norm_num,
        show (1 : ℝ) + (2 : ℝ) ^ (2 : ℝ) = 5 by norm_num, h2_5, h5_5]
      have h1 : (1 : ℝ) ^ ((2 : ℝ) - 1) = 1 := by norm_num
      have h2 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
      rw [h1, h2, ← hsqrt10]
      field_simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
      ring
    have hsimp_l : ((-(1 + (2 : ℝ) ^ (2 : ℝ)) ^ (-1 / (2 : ℝ) - 1) -
          -(1 + (1 : ℝ) ^ (2 : ℝ)) ^ (-1 / (2 : ℝ) - 1)) / (2 - 1)) ^ 2 =
        133 / 1000 - 1 / (5 * Real.sqrt 10) := by
      rw [show (1 : ℝ) + (1 : ℝ) ^ (2 : ℝ) = 2 by norm_num,
        show (1 : ℝ) + (2 : ℝ) ^ (2 : ℝ) = 5 by norm_num, h2_3, h5_3, ← hsqrt10]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs2, hs5]
      nlinarith [hsq2, hsq5]
    rw [hsimp_r, hsimp_l]
    have hsum_eq : 1 / (5 * Real.sqrt 10) + 9 / (50 * Real.sqrt 10) = 19 / (50 * Real.sqrt 10) := by
      field_simp [hs10_pos.ne']
      ring
    have hdiv : 19 / (50 * Real.sqrt 10) < 133 / 1000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-- **`lem:concave-but-not-matrix-monotone` for `phi3` (L1000–1006, L2552–2592)**: for all
`α > 0`, `-deriv (phi3 α)` is not matrix monotone on `(0, ∞)`. -/
theorem not_isMatrixMonotoneOn_neg_deriv_phi3 {α : ℝ} (hα : 0 < α) :
    ¬ IsMatrixMonotoneOn (fun x ↦ -deriv (phi3 α) x) (Set.Ioi 0) := by
  let M : ℝ := (1 + α) ^ 2 * (2 : ℝ) ^ (1 / α + 2)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hM_gt4 : 4 < M := by
    have hpow : (4 : ℝ) < (2 : ℝ) ^ (1 / α + 2) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [one_div_pos.mpr hα])
    have hsq : (1 : ℝ) < (1 + α) ^ 2 := by nlinarith
    dsimp [M]; nlinarith
  have hM_pos : 0 < M := by linarith
  let b : ℝ := M ^ (1 / α)
  have hb_gt1 : 1 < b := Real.one_lt_rpow (by linarith) (one_div_pos.mpr hα)
  have hb_pos : 0 < b := by linarith
  have hb_pow : b ^ α = M := by
    dsimp [b]
    rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  refine not_isMatrixMonotoneOn_of_loewner2 (a := 1) (b := b) zero_lt_one hb_gt1
    (not_posSemidef_loewner2_of_det_neg hb_gt1 ?_ ?_)
  · rw [(hasDerivAt_neg_deriv_phi3 hα zero_lt_one).deriv]; positivity
  · rw [(hasDerivAt_neg_deriv_phi3 hα zero_lt_one).deriv,
      (hasDerivAt_neg_deriv_phi3 hα hb_pos).deriv]
    simp only [(hasDerivAt_phi3 hα zero_lt_one).deriv, (hasDerivAt_phi3 hα hb_pos).deriv,
      Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num]
    have h1pb : 4 < 1 + b ^ α := by linarith
    have hneg_div : -1 / α = -(1 / α) := neg_div α 1
    have hinv_pos : 0 < 1 / α := one_div_pos.mpr hα
    have hexp_neg : -1 / α - 1 < 0 := by linarith
    have h4pow : (1 + b ^ α) ^ (-1 / α - 1) < (4 : ℝ) ^ (-1 / α - 1) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) h1pb hexp_neg
    have h4eq : (4 : ℝ) ^ (-1 / α - 1) = (2 : ℝ) ^ (-1 / α - 1) * (2 : ℝ) ^ (-1 / α - 1) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow h2pos.le h2pos.le]
    have h2lt_half : (2 : ℝ) ^ (-1 / α - 1) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    have h4lt_half : (1 + b ^ α) ^ (-1 / α - 1) < (1 / 2) * (2 : ℝ) ^ (-1 / α - 1) := by
      have hpos := Real.rpow_pos_of_pos h2pos (-1 / α - 1)
      nlinarith
    have hnum : (1 / 2) * (2 : ℝ) ^ (-1 / α - 1) <
        -((1 + b ^ α) ^ (-1 / α - 1)) - -((2 : ℝ) ^ (-1 / α - 1)) := by linarith
    have hquot : ((1 / 2) * (2 : ℝ) ^ (-1 / α - 1)) / b <
        (-((1 + b ^ α) ^ (-1 / α - 1)) - -((2 : ℝ) ^ (-1 / α - 1))) / (b - 1) := by
      have hstep1 : ((1 / 2) * (2 : ℝ) ^ (-1 / α - 1)) / b <
          ((1 / 2) * (2 : ℝ) ^ (-1 / α - 1)) / (b - 1) :=
        div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
      have hstep2 : ((1 / 2) * (2 : ℝ) ^ (-1 / α - 1)) / (b - 1) <
          (-((1 + b ^ α) ^ (-1 / α - 1)) - -((2 : ℝ) ^ (-1 / α - 1))) / (b - 1) :=
        div_lt_div_of_pos_right hnum (by linarith)
      exact hstep1.trans hstep2
    have hrhs_lb : (2 : ℝ) ^ (-2 / α - 4) * b ^ (-2 : ℝ) <
        ((-((1 + b ^ α) ^ (-1 / α - 1)) - -((2 : ℝ) ^ (-1 / α - 1))) / (b - 1)) ^ 2 := by
      have hq_pos : 0 < ((1 / 2) * (2 : ℝ) ^ (-1 / α - 1)) / b := by positivity
      have hsq : (((1 / 2) * (2 : ℝ) ^ (-1 / α - 1)) / b) ^ 2 <
          ((-((1 + b ^ α) ^ (-1 / α - 1)) - -((2 : ℝ) ^ (-1 / α - 1))) / (b - 1)) ^ 2 := by
        nlinarith
      refine lt_of_eq_of_lt ?_ hsq
      have hb2 : (b ^ 2)⁻¹ = b ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hb_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_pow, mul_pow, show (1 / 2 : ℝ) ^ 2 = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        sq ((2 : ℝ) ^ (-1 / α - 1)), ← Real.rpow_add h2pos, ← Real.rpow_add h2pos,
        div_eq_mul_inv (a := (2 : ℝ) ^ _), hb2]
      congr 2; ring
    have hexp_neg2 : -1 / α - 2 < 0 := by linarith
    have hterm_b : (1 + b ^ α) ^ (-1 / α - 2) < (b ^ α) ^ (-1 / α - 2) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) hexp_neg2
    have hb_red : b ^ (α - 1) * (b ^ α) ^ (-1 / α - 2) = M⁻¹ * b ^ (-2 : ℝ) := by
      rw [← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos, ← hb_pow,
        ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
      congr 1
      field_simp [hα.ne']
      ring
    have hlhs_ub : (1 + α) * 1 * (2 : ℝ) ^ (-1 / α - 2) *
        ((1 + α) * b ^ (α - 1) * (1 + b ^ α) ^ (-1 / α - 2)) <
        (2 : ℝ) ^ (-2 / α - 4) * b ^ (-2 : ℝ) := by
      have hmul : (1 + α) * 1 * (2 : ℝ) ^ (-1 / α - 2) *
          ((1 + α) * b ^ (α - 1) * (1 + b ^ α) ^ (-1 / α - 2)) <
          (1 + α) * 1 * (2 : ℝ) ^ (-1 / α - 2) *
          ((1 + α) * b ^ (α - 1) * (b ^ α) ^ (-1 / α - 2)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hterm_b (by positivity)) (by positivity)
      refine lt_of_lt_of_eq hmul ?_
      have hre : (1 + α) * 1 * (2 : ℝ) ^ (-1 / α - 2) *
          ((1 + α) * b ^ (α - 1) * (b ^ α) ^ (-1 / α - 2)) =
          (1 + α) ^ 2 * (2 : ℝ) ^ (-1 / α - 2) * (b ^ (α - 1) * (b ^ α) ^ (-1 / α - 2)) := by
        ring
      rw [hre, hb_red]
      dsimp [M]
      rw [mul_inv, ← Real.rpow_neg h2pos.le]
      have h2comb : (2 : ℝ) ^ (-1 / α - 2) * (2 : ℝ) ^ (-(1 / α + 2)) =
          (2 : ℝ) ^ (-2 / α - 4) := by
        rw [← Real.rpow_add h2pos]; congr 1; ring
      have h1a : (1 + α) ^ 2 ≠ 0 := by positivity
      calc
        (1 + α) ^ 2 * (2 : ℝ) ^ (-1 / α - 2) *
            (((1 + α) ^ 2)⁻¹ * (2 : ℝ) ^ (-(1 / α + 2)) * b ^ (-2 : ℝ)) =
            ((1 + α) ^ 2 * ((1 + α) ^ 2)⁻¹) *
            ((2 : ℝ) ^ (-1 / α - 2) * (2 : ℝ) ^ (-(1 / α + 2))) * b ^ (-2 : ℝ) := by ring
        _ = (2 : ℝ) ^ (-2 / α - 4) * b ^ (-2 : ℝ) := by rw [mul_inv_cancel₀ h1a, one_mul, h2comb]
    exact hlhs_ub.trans hrhs_lb

/-- Corollary of `lem:concave-but-not-matrix-monotone` via `thm:matrix-spectral-submodular`:
`phi1 α β` (`α > 0, β > 0`) does not guarantee submodular `matrixSpectralFun`. -/
theorem not_forall_isSubmodular_matrixSpectralFun_phi1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      B.PosSemidef → TauCeti.IsSubmodular (matrixSpectralFun (phi1 α β) B) := by
  intro hsub
  have hc1 : ContDiffOn ℝ 1 (phi1 α β) (Set.Ioi 0) := by
    have heq : phi1 α β = fun x ↦ 1 - (x + β) ^ (-α) := funext (phi1_apply α β)
    rw [heq]
    refine contDiffOn_const.sub fun x hx ↦ ?_
    have hxb : x + β ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    exact ((Real.contDiffAt_rpow_const (Or.inl hxb)).comp x
      (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
  exact not_isMatrixMonotoneOn_neg_deriv_phi1 hα hβ
    (isMatrixMonotoneOn_neg_deriv_of_isSubmodular_matrixSpectralFun hc1 hsub)

/-- Corollary of `lem:concave-but-not-matrix-monotone` via `thm:matrix-spectral-submodular`:
`phi2` does not guarantee submodular `matrixSpectralFun`. -/
theorem not_forall_isSubmodular_matrixSpectralFun_phi2 :
    ¬ ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      B.PosSemidef → TauCeti.IsSubmodular (matrixSpectralFun phi2 B) := by
  intro hsub
  have hc1 : ContDiffOn ℝ 1 phi2 (Set.Ioi 0) := by
    have heq : phi2 = fun x ↦ 1 - Real.exp (-x) := funext phi2_apply
    rw [heq]
    exact (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  exact not_isMatrixMonotoneOn_neg_deriv_phi2
    (isMatrixMonotoneOn_neg_deriv_of_isSubmodular_matrixSpectralFun hc1 hsub)

/-- Corollary of `lem:concave-but-not-matrix-monotone` via `thm:matrix-spectral-submodular`:
`phi3 α` (`α > 0`) does not guarantee submodular `matrixSpectralFun`. -/
theorem not_forall_isSubmodular_matrixSpectralFun_phi3 {α : ℝ} (hα : 0 < α) :
    ¬ ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      B.PosSemidef → TauCeti.IsSubmodular (matrixSpectralFun (phi3 α) B) := by
  intro hsub
  have hc1 : ContDiffOn ℝ 1 (phi3 α) (Set.Ioi 0) := by
    have heq : phi3 α = fun x ↦ x / (1 + x ^ α) ^ (1 / α) := funext (phi3_apply α)
    rw [heq]
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1p : 0 < 1 + x ^ α := by positivity
    have hden : ContDiffAt ℝ 1 (fun y : ℝ ↦ (1 + y ^ α) ^ (1 / α)) x :=
      (Real.contDiffAt_rpow_const (Or.inl h1p.ne')).comp x
        (contDiffAt_const.add (Real.contDiffAt_rpow_const (Or.inl hx0.ne')))
    exact (contDiffAt_id.div hden (Real.rpow_pos_of_pos h1p _).ne').contDiffWithinAt
  exact not_isMatrixMonotoneOn_neg_deriv_phi3 hα
    (isMatrixMonotoneOn_neg_deriv_of_isSubmodular_matrixSpectralFun hc1 hsub)

end NotMatrixMonotone

/-!
### Part 4: Bound on `ζ` (`lem:bound-on-weakly`) — Literal-Statement Disproof & Sharp Repair
-/

section BoundOnWeakly

private lemma daleckiiKrein_diag13_ones (ψ : ℝ → ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 1] ![1, 1]
    let hA : A.IsHermitian := Matrix.isHermitian_diagonal ![1, 3]
    let hP : P.IsHermitian := by
      have hp : P.PosSemidef := by
        simpa [P, star_trivial] using Matrix.posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)
      exact hp.isHermitian
    daleckiiKreinCLM ψ ⟨A, hA.isSelfAdjoint⟩ ⟨P, hP.isSelfAdjoint⟩ =
      loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) := by
  intro A P hA hP
  let U : Matrix (Fin 2) (Fin 2) ℝ := hA.eigenvectorUnitary
  have hU_mul : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hcol_norm : ∀ j : Fin 2, U 0 j ^ 2 + U 1 j ^ 2 = 1 := fun j ↦ by
    have h := congrFun (congrFun hU_mul j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using h
  have hcol_orth : U 0 0 * U 0 1 + U 1 0 * U 1 1 = 0 := by
    have h := congrFun (congrFun hU_mul 0) 1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h
  have heig_eq : ∀ i j : Fin 2, ((![1, 3] : Fin 2 → ℝ) i - hA.eigenvalues j) * U i j = 0 :=
    fun i j ↦ by
      have h := congrFun (hA.mulVec_eigenvectorBasis j) i
      have hl : (A *ᵥ ⇑(hA.eigenvectorBasis j)) i = (![1, 3] : Fin 2 → ℝ) i * U i j := by
        simp [A, U, Matrix.mulVec_diagonal]
      have hr : (hA.eigenvalues j • ⇑(hA.eigenvectorBasis j)) i = hA.eigenvalues j * U i j := by
        simp [U]
      linarith
  have hcol_dich : ∀ j : Fin 2,
      (hA.eigenvalues j = 1 ∧ U 1 j = 0 ∧ U 0 j ^ 2 = 1) ∨
        (hA.eigenvalues j = 3 ∧ U 0 j = 0 ∧ U 1 j ^ 2 = 1) := fun j ↦ by
    have h0 := heig_eq 0 j; have h1 := heig_eq 1 j; have hn := hcol_norm j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    by_cases hu0 : U 0 j = 0
    · have hu1_sq : U 1 j ^ 2 = 1 := by nlinarith
      have hu1_ne : U 1 j ≠ 0 := fun hz ↦ by rw [hz] at hu1_sq; norm_num at hu1_sq
      have hs : hA.eigenvalues j = 3 := by
        have := (mul_eq_zero.mp h1).resolve_right hu1_ne; linarith
      exact Or.inr ⟨hs, hu0, hu1_sq⟩
    · have hs : hA.eigenvalues j = 1 := by
        have := (mul_eq_zero.mp h0).resolve_right hu0; linarith
      have hu1 : U 1 j = 0 :=
        (mul_eq_zero.mp (by rw [hs] at h1; exact h1)).resolve_left (by norm_num)
      have hu0_sq : U 0 j ^ 2 = 1 := by nlinarith
      exact Or.inl ⟨hs, hu1, hu0_sq⟩
  rw [daleckiiKreinCLM_apply]
  change U * ((dividedDiffMatrix ψ A hA).map (algebraMap ℝ ℝ) ⊙ (Uᴴ * P * U)) * Uᴴ =
    loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ)
  have hmap : (dividedDiffMatrix ψ A hA).map (algebraMap ℝ ℝ) = dividedDiffMatrix ψ A hA := by
    ext; simp
  have hL00 : loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) 0 0 = deriv ψ 1 := by simp
  have hL11 : loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) 1 1 = deriv ψ 3 := by simp
  have hL01 : loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) 0 1 = (ψ 3 - ψ 1) / (3 - 1) := by
    rw [loewnerMatrix_apply_of_ne ψ (![1, 3] : Fin 2 → ℝ) zero_ne_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hL10 : loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) 1 0 = (ψ 3 - ψ 1) / (3 - 1) := by
    rw [((isSymm_loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ)).apply 1 0).symm, hL01]
  have hP_one : ∀ a b : Fin 2, P a b = 1 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [P]
  rw [hmap, conjTranspose_eq_transpose_of_trivial]
  rcases hcol_dich 0 with ⟨he0, hu10, hu00⟩ | ⟨he0, hu00, hu10⟩ <;>
    rcases hcol_dich 1 with ⟨he1, hu11, hu01⟩ | ⟨he1, hu01, hu11⟩
  · exfalso; rw [hu10, hu11] at hcol_orth
    have hprod : (U 0 0 * U 0 1) ^ 2 = 1 := by nlinarith
    nlinarith
  · have hdd00 : dividedDiffMatrix ψ A hA 0 0 = deriv ψ 1 := by
      rw [dividedDiffMatrix_apply, dslope_same, he0]
    have hdd11 : dividedDiffMatrix ψ A hA 1 1 = deriv ψ 3 := by
      rw [dividedDiffMatrix_apply, dslope_same, he1]
    have hdd01 : dividedDiffMatrix ψ A hA 0 1 = (ψ 3 - ψ 1) / (3 - 1) := by
      rw [dividedDiffMatrix_apply_of_ne ψ A hA (by rw [he0, he1]; norm_num), he0, he1]
    have hdd10 : dividedDiffMatrix ψ A hA 1 0 = (ψ 3 - ψ 1) / (3 - 1) := by
      rw [dividedDiffMatrix_apply_of_ne ψ A hA (by rw [he0, he1]; norm_num), he0, he1]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.hadamard_apply, Fin.sum_univ_two, hP_one, hu10, hu01, hdd00, hdd11, hdd01, hdd10,
        hL00, hL11, hL01, hL10, mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
      (rcases sq_eq_one_iff.mp hu00 with h | h <;> rcases sq_eq_one_iff.mp hu11 with h' | h' <;>
        simp [h, h'])
  · have hdd00 : dividedDiffMatrix ψ A hA 0 0 = deriv ψ 3 := by
      rw [dividedDiffMatrix_apply, dslope_same, he0]
    have hdd11 : dividedDiffMatrix ψ A hA 1 1 = deriv ψ 1 := by
      rw [dividedDiffMatrix_apply, dslope_same, he1]
    have hdd01 : dividedDiffMatrix ψ A hA 0 1 = (ψ 3 - ψ 1) / (3 - 1) := by
      rw [dividedDiffMatrix_apply_of_ne ψ A hA (by rw [he0, he1]; norm_num), he0, he1]; ring
    have hdd10 : dividedDiffMatrix ψ A hA 1 0 = (ψ 3 - ψ 1) / (3 - 1) := by
      rw [dividedDiffMatrix_apply_of_ne ψ A hA (by rw [he0, he1]; norm_num), he0, he1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.hadamard_apply, Fin.sum_univ_two, hP_one, hu00, hu11, hdd00, hdd11, hdd01, hdd10,
        hL00, hL11, hL01, hL10, mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
      (rcases sq_eq_one_iff.mp hu10 with h | h <;> rcases sq_eq_one_iff.mp hu01 with h' | h' <;>
        simp [h, h'])
  · exfalso; rw [hu00, hu01] at hcol_orth
    have hprod : (U 1 0 * U 1 1) ^ 2 = 1 := by nlinarith
    nlinarith

/-- **Literal-Statement Disproof for `\label{lem:bound-on-weakly}` (`neurips_2026_flat.tex`
L2797–2799, L2821–2824, `arXiv:2605.29448v2`)**: the literal claim asserts `ζ`-weak DR
submodularity for `ζ ≥ ϕ'(ϱ)/ϕ'(0)`. For `ϕ = phi2` (which is normalized, nonnegative, monotone
non-decreasing, concave, `C¹`, with strictly positive derivative on `[0, ∞)`), there exists an
explicit `B : Matrix (Fin 5) (Fin 5) ℝ` (`hB : B.PosSemidef`) constructed from the Lewin block
embedding of `A = diag(1, 3)`, `P = 1 1ᵀ`, `u = (1, -3)` such that `ζ = 1 ∈ [0, 1]` satisfies
`deriv phi2 ϱ / deriv phi2 0 ≤ ζ` (where `ϱ = max_i λ_i(B)` is the spectral radius of `B`), yet
`¬ IsWeaklyDRSubmodularOn ζ (matrixSpectralFun phi2 B) Finset.univ`. -/
theorem bound_on_weakly_literal_disproof :
    phi2 0 = 0 ∧
      (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ phi2 x) ∧
      MonotoneOn phi2 (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ici 0) phi2 ∧
      (∀ x ∈ Set.Ici (0 : ℝ), 0 < deriv phi2 x) ∧
      ∃ (B : Matrix (Fin 5) (Fin 5) ℝ) (hB : B.PosSemidef),
        let ϱ := Finset.univ.sup' Finset.univ_nonempty hB.isHermitian.eigenvalues
        (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        deriv phi2 ϱ / deriv phi2 0 ≤ 1 ∧
        ¬ IsWeaklyDRSubmodularOn 1 (matrixSpectralFun phi2 B) Finset.univ := by
  have hphi2_zero : phi2 0 = 0 := by simp [phi2_apply]
  have hphi2_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ phi2 x := fun x hx ↦ by
    rw [phi2_apply, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hx])
  have hphi2_mono : MonotoneOn phi2 (Set.Ici 0) := fun x _ y _ hxy ↦ by
    rw [phi2_apply, phi2_apply]
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  have hphi2_conc : ConcaveOn ℝ (Set.Ici 0) phi2 := by
    have hdiff : DifferentiableOn ℝ phi2 (Set.Ici 0) :=
      fun x _ ↦ (hasDerivAt_phi2 x).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn (deriv phi2) (interior (Set.Ici (0 : ℝ))) := fun x _ y _ hxy ↦ by
      rw [deriv_phi2, deriv_phi2]
      exact Real.exp_le_exp.mpr (neg_le_neg hxy)
    exact hanti.concaveOn_of_deriv (convex_Ici 0) hdiff.continuousOn (hdiff.mono interior_subset)
  have hphi2_dpos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < deriv phi2 x := fun x _ ↦ by
    rw [deriv_phi2]; exact Real.exp_pos _
  refine ⟨hphi2_zero, hphi2_nonneg, hphi2_mono, hphi2_conc, hphi2_dpos, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.l2OpNormedAlgebraReal
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, 1] ![1, 1]
  let u : Fin 2 → ℝ := ![1, -3]
  let ψ : ℝ → ℝ := fun x ↦ -Real.exp (-x)
  have hA_pd : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA : A.IsHermitian := hA_pd.isHermitian
  have hP_psd : P.PosSemidef := by
    simpa [P, star_trivial] using Matrix.posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)
  have hP : P.IsHermitian := hP_psd.isHermitian
  let Asa : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨A, hA.isSelfAdjoint⟩
  let Psa : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨P, hP.isSelfAdjoint⟩
  have hψ_c1 : ContDiff ℝ 1 ψ := (Real.contDiff_exp.comp contDiff_neg).neg
  have hquad_deriv : HasDerivAt (fun t : ℝ ↦ u ⬝ᵥ (cfc ψ (A + t • P) *ᵥ u))
      (u ⬝ᵥ (loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) *ᵥ u)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ Asa + t • Psa) Psa 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Psa).const_add Asa
    have hfd : HasFDerivAt (Matrix.spectralFun ψ) (daleckiiKreinCLM ψ Asa)
        ((fun t : ℝ ↦ Asa + t • Psa) 0) := by
      simpa using Matrix.hasFDerivAt_spectralFun_of_contDiffOn isOpen_univ convex_univ
        hψ_c1.contDiffOn (A := Asa) (Set.subset_univ _)
    have hf := hfd.comp_hasDerivAt 0 hpath
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ u ⬝ᵥ (M *ᵥ u)
          map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hcomp := L.hasFDerivAt.comp_hasDerivAt 0 hf
    have hdk := daleckiiKrein_diag13_ones ψ
    have hfn : (⇑L ∘ Matrix.spectralFun ψ ∘ fun t : ℝ ↦ Asa + t • Psa) =
        fun t : ℝ ↦ u ⬝ᵥ (cfc ψ (A + t • P) *ᵥ u) :=
      funext fun t ↦ by simp [L, Matrix.spectralFun_def, Asa, Psa]
    rw [hfn] at hcomp
    refine hcomp.congr_deriv ?_
    change u ⬝ᵥ (daleckiiKreinCLM ψ Asa Psa *ᵥ u) =
      u ⬝ᵥ (loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) *ᵥ u)
    rw [hdk]
  have hderiv_neg : u ⬝ᵥ (loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) *ᵥ u) < 0 := by
    have hdψ : ∀ x : ℝ, deriv ψ x = Real.exp (-x) := fun x ↦ by
      have h : HasDerivAt ψ (Real.exp (-x)) x := by
        refine (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg).congr_deriv ?_
        ring
      exact h.deriv
    have h01 : loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) 0 1 =
        (Real.exp (-1) - Real.exp (-3)) / 2 := by
      rw [loewnerMatrix_apply_of_ne ψ (![1, 3] : Fin 2 → ℝ) zero_ne_one]
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have h10 : loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) 1 0 =
        (Real.exp (-1) - Real.exp (-3)) / 2 := by
      rw [((isSymm_loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ)).apply 1 0).symm, h01]
    have hval : u ⬝ᵥ (loewnerMatrix ψ (![1, 3] : Fin 2 → ℝ) *ᵥ u) =
        Real.exp (-1) * (12 * Real.exp (-2) - 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, u, Matrix.cons_val_zero,
        Matrix.cons_val_one, loewnerMatrix_apply_diag, hdψ, h01, h10]
      have h3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      rw [h3]; ring
    rw [hval]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (7 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hm2 : Real.exp (-2) < 1 / 7 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr he2
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  have hex_t : ∃ t₀ : ℝ, 0 < t₀ ∧
      u ⬝ᵥ (cfc (deriv phi2) A *ᵥ u) < u ⬝ᵥ (cfc (deriv phi2) (A + t₀ • P) *ᵥ u) := by
    have hlt := (hquad_deriv.tendsto_slope_zero_right.eventually (gt_mem_nhds hderiv_neg)).and
      self_mem_nhdsWithin
    obtain ⟨t₀, ht₀_neg, ht₀_pos⟩ := hlt.exists
    refine ⟨t₀, ht₀_pos, ?_⟩
    simp only [smul_eq_mul, zero_add, zero_smul, add_zero] at ht₀_neg
    have hinv_pos : 0 < t₀⁻¹ := inv_pos.mpr ht₀_pos
    have hneg : u ⬝ᵥ (cfc ψ (A + t₀ • P) *ᵥ u) - u ⬝ᵥ (cfc ψ A *ᵥ u) < 0 := by nlinarith
    have hψ_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, cfc ψ M = -cfc (deriv phi2) M := fun M ↦ by
      rw [← cfc_neg]; exact cfc_congr fun x _ ↦ by simp [ψ, deriv_phi2]
    rw [hψ_eq, hψ_eq] at hneg
    simp only [Matrix.neg_mulVec, dotProduct_neg] at hneg
    linarith
  obtain ⟨t₀, ht₀_pos, hgap⟩ := hex_t
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := A + t₀ • P
  have hB₂_pd : B₂.PosDef := hA_pd.add_posSemidef (hP_psd.smul ht₀_pos.le)
  have hB₂ : B₂.IsHermitian := hB₂_pd.isHermitian
  have hAB₂ : (B₂ - A).PosSemidef := by
    rw [show B₂ - A = t₀ • P by dsimp [B₂]; abel]
    exact hP_psd.smul ht₀_pos.le
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec u u
  have hU₀_psd : U₀.PosSemidef := by
    simpa [U₀, star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  let U₀sa : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨U₀, hU₀_psd.isHermitian.isSelfAdjoint⟩
  have hphi2_c1 : ContDiff ℝ 1 phi2 := by
    have heq : phi2 = fun x ↦ 1 - Real.exp (-x) := funext phi2_apply
    rw [heq]; exact contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
  have hlim : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian),
      Tendsto (fun ε : ℝ ↦ ε⁻¹ • ((cfc phi2 (M + ε • U₀)).trace - (cfc phi2 M).trace))
        (𝓝[>] (0 : ℝ)) (𝓝 (u ⬝ᵥ (cfc (deriv phi2) M *ᵥ u))) := fun {M} hM ↦ by
    let Msa : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := ⟨M, hM.isSelfAdjoint⟩
    have hpath : HasDerivAt (fun t : ℝ ↦ Msa + t • U₀sa) U₀sa 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const U₀sa).const_add Msa
    have hfd : HasFDerivAt (Matrix.traceSpectralFun phi2) (Matrix.traceSpectralGradCLM phi2 Msa)
        ((fun t : ℝ ↦ Msa + t • U₀sa) 0) := by
      simpa using Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_univ convex_univ
        hphi2_c1.contDiffOn (A := Msa) (Set.subset_univ _)
    have hc := hfd.comp_hasDerivAt 0 hpath
    change HasDerivAt (fun t : ℝ ↦ Matrix.traceSpectralFun phi2 (Msa + t • U₀sa)) _ 0 at hc
    rw [show (fun t : ℝ ↦ Matrix.traceSpectralFun phi2 (Msa + t • U₀sa)) =
        fun t : ℝ ↦ (cfc phi2 (M + t • U₀)).trace from
      funext fun t ↦ by rw [Matrix.traceSpectralFun_def]; rfl] at hc
    rw [Matrix.traceSpectralGradCLM_apply] at hc
    have htr := trace_mul_vecMulVec_real
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate (deriv phi2) M)) u
    simpa [Msa, U₀sa, U₀, htr] using hc.tendsto_slope_zero_right
  have hdiff_tend : Tendsto (fun ε : ℝ ↦
      ε⁻¹ • ((cfc phi2 (B₂ + ε • U₀)).trace - (cfc phi2 B₂).trace) -
      ε⁻¹ • ((cfc phi2 (A + ε • U₀)).trace - (cfc phi2 A).trace))
      (𝓝[>] (0 : ℝ)) (𝓝 (u ⬝ᵥ (cfc (deriv phi2) B₂ *ᵥ u) - u ⬝ᵥ (cfc (deriv phi2) A *ᵥ u))) :=
    (hlim hB₂).sub (hlim hA)
  have hex_eps := (hdiff_tend.eventually (lt_mem_nhds (sub_pos.mpr hgap))).and self_mem_nhdsWithin
  obtain ⟨ε, hε_lt, hε_pos⟩ := hex_eps.exists
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := cfc Real.sqrt A
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := cfc Real.sqrt (B₂ - A)
  have hsq : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ}, M.PosSemidef →
      (cfc Real.sqrt M)ᵀ * cfc Real.sqrt M = M := fun {M} hM ↦ by
    have hs : (cfc Real.sqrt M).IsSymm :=
      isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt M)
    have h := cfc_sqrt_mul_transpose_eq hM; rw [hs.eq] at h ⊢; exact h
  have hS₁ : S₁ᵀ * S₁ = A := hsq hA_pd.posSemidef
  have hS₂ : S₂ᵀ * S₂ = B₂ - A := hsq hAB₂
  let D : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => S₁ 0 j
    | ⟨1, _⟩ => S₁ 1 j
    | ⟨2, _⟩ => S₂ 0 j
    | ⟨3, _⟩ => S₂ 1 j
    | ⟨4, _⟩ => Real.sqrt ε * u j
  let K : Matrix (Fin 5) (Fin 5) ℝ := D * Dᵀ
  have hK_psd : K.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose D
  refine ⟨K, hK_psd, Set.right_mem_Icc.mpr zero_le_one, ?_, ?_⟩
  · have hϱ_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty hK_psd.isHermitian.eigenvalues :=
      (hK_psd.eigenvalues_nonneg 0).trans (Finset.le_sup' _ (Finset.mem_univ 0))
    rw [deriv_phi2, deriv_phi2, neg_zero, Real.exp_zero, div_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · intro hdr
    rw [isWeaklyDRSubmodularOn_def] at hdr
    let X : Finset (Fin 5) := {0, 1}
    let Y : Finset (Fin 5) := {0, 1, 2, 3}
    have hXY : X ⊆ Y := by decide
    have h4Y : (4 : Fin 5) ∈ (Finset.univ : Finset (Fin 5)) \ Y := by decide
    have hmr := hdr.2 X Y hXY (Finset.subset_univ Y) 4 h4Y
    rw [one_mul] at hmr
    have hGX : outerGram D X = A := by
      ext i j
      rw [outerGram_eq_sum_vecMulVec]
      have hX : ∑ k ∈ X, Matrix.vecMulVec (D k) (D k) =
          Matrix.vecMulVec (D 0) (D 0) + Matrix.vecMulVec (D 1) (D 1) := by
        simp [X]
      rw [hX]
      simpa only [Matrix.add_apply, Matrix.vecMulVec_apply, D, Matrix.of_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hS₁ i) j
    have hGY : outerGram D Y = B₂ := by
      ext i j
      rw [outerGram_eq_sum_vecMulVec]
      have hY : ∑ k ∈ Y, Matrix.vecMulVec (D k) (D k) =
          (Matrix.vecMulVec (D 0) (D 0) + Matrix.vecMulVec (D 1) (D 1)) +
          (Matrix.vecMulVec (D 2) (D 2) + Matrix.vecMulVec (D 3) (D 3)) := by
        simp [Y]; abel
      rw [hY]
      have h1 := congrFun (congrFun hS₁ i) j
      have h2 := congrFun (congrFun hS₂ i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.sub_apply] at h1 h2
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, D, Matrix.of_apply]
      linarith
    have hG4 : Matrix.vecMulVec (D 4) (D 4) = ε • U₀ := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, D, U₀, Matrix.of_apply]
      rw [show Real.sqrt ε * u i * (Real.sqrt ε * u j) =
        Real.sqrt ε * Real.sqrt ε * (u i * u j) by ring, Real.mul_self_sqrt hε_pos.le]
    have h4nY : (4 : Fin 5) ∉ Y := by decide
    have h4nX : (4 : Fin 5) ∉ X := by decide
    have hK_eq : ∀ S : Finset (Fin 5),
        matrixSpectralFun phi2 K S = outerMatrixSpectralFun phi2 D S := fun S ↦
      (outerMatrixSpectralFun_eq_matrixSpectralFun hphi2_zero D S).symm
    simp only [marginalReturn_def, hK_eq, outerMatrixSpectralFun_def, outerGram_insert D h4nY,
      outerGram_insert D h4nX, hGX, hGY, hG4] at hmr
    have hscaled : ε⁻¹ • ((cfc phi2 (B₂ + ε • U₀)).trace - (cfc phi2 B₂).trace) ≤
        ε⁻¹ • ((cfc phi2 (A + ε • U₀)).trace - (cfc phi2 A).trace) :=
      smul_le_smul_of_nonneg_left hmr (inv_nonneg.mpr hε_pos.le)
    linarith

/-- Commuting lower eigenvalue bound (L2766–2785): if `g` is antitone on `[0, ϱ]` and
`spectrum ℝ A ⊆ [0, ϱ]`, then `g ϱ • 1 ≤ cfc g A`. -/
theorem smul_one_le_cfc_of_antitoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ → ℝ} {ϱ : ℝ} (hanti : AntitoneOn g (Set.Icc 0 ϱ))
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hsA : spectrum ℝ A ⊆ Set.Icc 0 ϱ) :
    g ϱ • (1 : Matrix ι ι ℝ) ≤ cfc g A := by
  rw [Matrix.le_iff, ← Matrix.nonneg_iff_posSemidef]
  have heq : cfc g A - g ϱ • (1 : Matrix ι ι ℝ) = cfc (fun x ↦ g x - g ϱ) A := by
    rw [cfc_sub g (fun _ ↦ g ϱ) A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _),
      cfc_const (g ϱ) A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [heq]
  refine cfc_nonneg fun x hx ↦ ?_
  have hxIcc := hsA hx
  have hϱIcc : ϱ ∈ Set.Icc 0 ϱ := ⟨hxIcc.1.trans hxIcc.2, le_rfl⟩
  exact sub_nonneg.mpr (hanti hxIcc hϱIcc hxIcc.2)

/-- Commuting upper eigenvalue bound (L2782–2787): if `g` is antitone on `[0, ϱ]` and
`spectrum ℝ B ⊆ [0, ϱ]`, then `cfc g B ≤ g 0 • 1`. -/
theorem cfc_le_smul_one_of_antitoneOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ → ℝ} {ϱ : ℝ} (hanti : AntitoneOn g (Set.Icc 0 ϱ))
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (hsB : spectrum ℝ B ⊆ Set.Icc 0 ϱ) :
    cfc g B ≤ g 0 • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff, ← Matrix.nonneg_iff_posSemidef]
  have heq : g 0 • (1 : Matrix ι ι ℝ) - cfc g B = cfc (fun x ↦ g 0 - g x) B := by
    rw [cfc_sub (fun _ ↦ g 0) g B (B.finite_real_spectrum.continuousOn _)
        (B.finite_real_spectrum.continuousOn _),
      cfc_const (g 0) B hB.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [heq]
  refine cfc_nonneg fun x hx ↦ ?_
  have hxIcc := hsB hx
  have h0Icc : (0 : ℝ) ∈ Set.Icc 0 ϱ := ⟨le_rfl, hxIcc.1.trans hxIcc.2⟩
  exact sub_nonneg.mpr (hanti h0Icc hxIcc hxIcc.1)

/-- Scalar antitone `g` on `[0, ϱ]` with `0 < g 0` and `0 ≤ g ϱ` is `ζ`-weakly matrix antitone on
`[0, ϱ]` for every `ζ ∈ [0, g ϱ / g 0]`. -/
theorem isWeaklyMatrixAntitoneOn_Icc_of_antitoneOn {g : ℝ → ℝ} {ϱ ζ : ℝ} (hϱ : 0 ≤ ϱ)
    (hanti : AntitoneOn g (Set.Icc 0 ϱ)) (hg0 : 0 < g 0)
    (hζ : ζ ∈ Set.Icc 0 (g ϱ / g 0)) :
    IsWeaklyMatrixAntitoneOn ζ g (Set.Icc 0 ϱ) := by
  have hle0 : g ϱ ≤ g 0 := hanti (Set.left_mem_Icc.mpr hϱ) (Set.right_mem_Icc.mpr hϱ) hϱ
  have hζ1 : ζ ≤ 1 := hζ.2.trans ((div_le_one hg0).mpr hle0)
  rw [isWeaklyMatrixAntitoneOn_def]
  refine ⟨⟨hζ.1, hζ1⟩, fun m A B hA hB hsA hsB _ ↦ ?_⟩
  have h1 : g ϱ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ cfc g A :=
    smul_one_le_cfc_of_antitoneOn hanti hA hsA
  have h2 : cfc g B ≤ g 0 • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    cfc_le_smul_one_of_antitoneOn hanti hB hsB
  have h3 : ζ • cfc g B ≤ (ζ * g 0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [mul_smul]
    exact smul_le_smul_of_nonneg_left h2 hζ.1
  have h4 : (ζ * g 0) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ g ϱ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr ((le_div_iff₀ hg0).mp hζ.2))
  exact h3.trans (h4.trans h1)

/-- Equivalent negative-monotone form of `isWeaklyMatrixAntitoneOn_Icc_of_antitoneOn`. -/
theorem isNegWeaklyMatrixMonotoneOn_Icc_of_antitoneOn {g : ℝ → ℝ} {ϱ ζ : ℝ} (hϱ : 0 ≤ ϱ)
    (hanti : AntitoneOn g (Set.Icc 0 ϱ)) (hg0 : 0 < g 0) (hgϱ : 0 ≤ g ϱ)
    (hζ : ζ ∈ Set.Icc 0 (g ϱ / g 0)) :
    IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -g x) (Set.Icc 0 ϱ) :=
  isNegWeaklyMatrixMonotoneOn_iff_antitone.mpr
    ⟨fun _ hx ↦ hgϱ.trans (hanti hx (Set.right_mem_Icc.mpr hϱ) hx.2),
      isWeaklyMatrixAntitoneOn_Icc_of_antitoneOn hϱ hanti hg0 hζ⟩

/-- **Sharp Repair of `\label{lem:bound-on-weakly}` (L2792–2824)**: for any normalized (`ϕ 0 = 0`)
function `ϕ` that is `C¹` on `(0, ∞)` with right derivative `L > 0` at `0` matching
`lim_{x → 0⁺} deriv ϕ x`, if `g x := if x = 0 then L else deriv ϕ x` is antitone on `[0, ϱ]` with
`0 ≤ g ϱ`, and `B : Matrix E E ℝ` is PSD with all eigenvalues `≤ ϱ` (`0 ≤ ϱ`), then
`matrixSpectralFun ϕ B` is monotone and `ζ`-weakly DR submodular on `Finset.univ` for EVERY
`ζ ∈ [0, g ϱ / L]`. -/
theorem bound_on_weakly_repaired {E : Type*} [Fintype E] [DecidableEq E]
    {ϕ : ℝ → ℝ} {L ϱ ζ : ℝ} (hϕ0 : ϕ 0 = 0)
    (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi 0))
    (hd0 : HasDerivWithinAt ϕ L (Set.Ici 0) 0)
    (htend : Tendsto (deriv ϕ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hϱ : 0 ≤ ϱ)
    (hanti : AntitoneOn (fun x ↦ if x = 0 then L else deriv ϕ x) (Set.Icc 0 ϱ))
    (hL : 0 < L) (hgϱ : 0 ≤ if ϱ = 0 then L else deriv ϕ ϱ)
    {B : Matrix E E ℝ} (hB : B.PosSemidef) (hspec : ∀ i, hB.isHermitian.eigenvalues i ≤ ϱ)
    (hζ : ζ ∈ Set.Icc 0 ((if ϱ = 0 then L else deriv ϕ ϱ) / L)) :
    Monotone (matrixSpectralFun ϕ B) ∧
      IsWeaklyDRSubmodularOn ζ (matrixSpectralFun ϕ B) Finset.univ := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then L else deriv ϕ x
  have hg0 : g 0 = L := by simp [g]
  have hmono_neg : IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -g x) (Set.Icc 0 ϱ) :=
    isNegWeaklyMatrixMonotoneOn_Icc_of_antitoneOn hϱ hanti (by rwa [hg0]) hgϱ
      (by simpa [g, hg0] using hζ)
  let D : Matrix E E ℝ := cfc Real.sqrt B
  have hD_symm : D.IsSymm := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt B)
  have hG_univ : outerGram D Finset.univ = B := by
    have hmul : Dᵀ * D = B := by
      have h := cfc_sqrt_mul_transpose_eq hB; rw [hD_symm.eq] at h ⊢; exact h
    ext i j
    rw [outerGram_eq_sum_vecMulVec]
    simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply] using congrFun (congrFun hmul i) j
  have hUϱ : outerGram D Finset.univ ≤ ϱ • (1 : Matrix E E ℝ) := by
    rw [hG_univ]; exact le_smul_one_of_eigenvalues_le hB.isHermitian hspec
  have hfun : matrixSpectralFun ϕ B = outerMatrixSpectralFun ϕ D := by
    ext X; rw [outerMatrixSpectralFun_eq_matrixSpectralFun hϕ0 D X, cfc_sqrt_mul_transpose_eq hB]
  rw [hfun]
  have hres := weaklyDRSubmodularOn_outerMatrixSpectralFun_of_Icc hc1 hd0 htend hmono_neg D hUϱ
  exact ⟨fun X Y hXY ↦ hres.1 X Y hXY (Finset.subset_univ Y), hres.2⟩

/-- Open-domain `ContDiffOn ℝ 1 ϕ s` (`Set.Ici 0 ⊆ s`) form of `bound_on_weakly_repaired`. -/
theorem bound_on_weakly_repaired_of_contDiffOn {E : Type*} [Fintype E] [DecidableEq E]
    {ϕ : ℝ → ℝ} {s : Set ℝ} {ϱ ζ : ℝ} (hϕ0 : ϕ 0 = 0)
    (hs_open : IsOpen s) (hs_sub : Set.Ici (0 : ℝ) ⊆ s) (hc1 : ContDiffOn ℝ 1 ϕ s)
    (hϱ : 0 ≤ ϱ) (hanti : AntitoneOn (deriv ϕ) (Set.Icc 0 ϱ))
    (hd0_pos : 0 < deriv ϕ 0) (hdϱ_nn : 0 ≤ deriv ϕ ϱ)
    {B : Matrix E E ℝ} (hB : B.PosSemidef) (hspec : ∀ i, hB.isHermitian.eigenvalues i ≤ ϱ)
    (hζ : ζ ∈ Set.Icc 0 (deriv ϕ ϱ / deriv ϕ 0)) :
    Monotone (matrixSpectralFun ϕ B) ∧
      IsWeaklyDRSubmodularOn ζ (matrixSpectralFun ϕ B) Finset.univ := by
  have h0s : (0 : ℝ) ∈ s := hs_sub (Set.mem_Ici.mpr le_rfl)
  have hd0 : HasDerivWithinAt ϕ (deriv ϕ 0) (Set.Ici 0) 0 :=
    ((hc1.differentiableOn (by simp)).differentiableAt (hs_open.mem_nhds h0s)).hasDerivAt
      |>.hasDerivWithinAt
  have htend : Tendsto (deriv ϕ) (𝓝[>] (0 : ℝ)) (𝓝 (deriv ϕ 0)) :=
    (((hc1.deriv_of_isOpen hs_open (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn 0 h0s
      |>.continuousAt (hs_open.mem_nhds h0s)).tendsto).mono_left nhdsWithin_le_nhds
  have hg_eq : (fun x ↦ if x = 0 then deriv ϕ 0 else deriv ϕ x) = deriv ϕ := by
    ext x; split_ifs with hx <;> simp [hx]
  have hval : (if ϱ = 0 then deriv ϕ 0 else deriv ϕ ϱ) = deriv ϕ ϱ := by
    split_ifs with h <;> simp [h]
  exact bound_on_weakly_repaired hϕ0 (hc1.mono (Set.Ioi_subset_Ici_self.trans hs_sub))
    hd0 htend hϱ (by rwa [hg_eq]) hd0_pos (by rwa [hval]) hB hspec (by rwa [hval])

end BoundOnWeakly

/-! ### Practical Concave Families (L1097–1104, L2839–2899) -/

section PracticalWeaklyMatrixMonotone

private lemma contDiffOn_phi1_Ioi_neg {α β : ℝ} :
    ContDiffOn ℝ 1 (phi1 α β) (Set.Ioi (-β)) := by
  have heq : phi1 α β = fun x ↦ 1 - (x + β) ^ (-α) := funext (phi1_apply α β)
  rw [heq]
  refine contDiffOn_const.sub fun x hx ↦ ?_
  have hxb : x + β ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
  exact ((Real.contDiffAt_rpow_const (Or.inl hxb)).comp x
    (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt

/-- **`lem:some-useful-concave-functions-are-weakly-matrix-monotone` (matrix monotonicity for
`phi1`, L1097–1104, L2855–2868)**: for `α > 0`, `β > 0`, and `ϱ ≥ 0`, `-deriv (phi1 α β)` is
`ζ`-weakly matrix monotone on `[0, ϱ]` for `ζ = β ^ (α + 1) / (ϱ + β) ^ (α + 1) ∈ (0, 1]`. -/
theorem isNegWeaklyMatrixMonotoneOn_neg_deriv_phi1_Icc {α β ϱ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hϱ : 0 ≤ ϱ) :
    let ζ : ℝ := β ^ (α + 1) / (ϱ + β) ^ (α + 1)
    ζ ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -deriv (phi1 α β) x) (Set.Icc 0 ϱ) := by
  intro ζ
  have hd : ∀ x ∈ Set.Icc 0 ϱ, deriv (phi1 α β) x = α * (x + β) ^ (-α - 1) := fun x hx ↦
    (hasDerivAt_phi1 (by linarith [hx.1])).deriv
  have hanti : AntitoneOn (deriv (phi1 α β)) (Set.Icc 0 ϱ) := fun x hx y hy hxy ↦ by
    rw [hd x hx, hd y hy]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith) (by linarith)
  have hd0 : deriv (phi1 α β) 0 = α * β ^ (-α - 1) := by
    simpa using hd 0 (Set.left_mem_Icc.mpr hϱ)
  have hdϱ : deriv (phi1 α β) ϱ = α * (ϱ + β) ^ (-α - 1) := hd ϱ (Set.right_mem_Icc.mpr hϱ)
  have hratio : deriv (phi1 α β) ϱ / deriv (phi1 α β) 0 = ζ := by
    rw [hdϱ, hd0]
    have h1 : (ϱ + β) ^ (-α - 1) = ((ϱ + β) ^ (α + 1))⁻¹ := by
      rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg (by linarith)]
    have h2 : β ^ (-α - 1) = (β ^ (α + 1))⁻¹ := by
      rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hβ.le]
    rw [h1, h2]
    dsimp [ζ]
    field_simp [hα.ne', (Real.rpow_pos_of_pos (by linarith : 0 < ϱ + β) (α + 1)).ne',
      (Real.rpow_pos_of_pos hβ (α + 1)).ne']
  have hζ_pos : 0 < ζ := by dsimp [ζ]; positivity
  have hζ_le1 : ζ ≤ 1 := by
    dsimp [ζ]
    rw [div_le_one (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.rpow_le_rpow hβ.le (by linarith) (by linarith)
  refine ⟨⟨hζ_pos, hζ_le1⟩, ?_⟩
  exact isNegWeaklyMatrixMonotoneOn_Icc_of_antitoneOn hϱ hanti (by rw [hd0]; positivity)
    (by rw [hdϱ]; positivity) (by rw [hratio]; exact Set.right_mem_Icc.mpr hζ_pos.le)

/-- **Weak DR submodularity and greedy guarantee for normalized `phi1 α β`** (`α > 0, β > 0`):
for any PSD `B : Matrix E E ℝ` with spectral bound `ϱ ≥ 0`, the normalized spectral function
`f(X) = matrixSpectralFun (fun x ↦ phi1 α β x - phi1 α β 0) B X` is monotone, `ζ`-weakly DR
submodular with `ζ = β ^ (α + 1) / (ϱ + β) ^ (α + 1) ∈ (0, 1]`, and achieves the
`(1 - exp (-ζ))` greedy approximation guarantee. -/
theorem weaklyDRSubmodular_matrixSpectralFun_phi1_norm {E : Type*} [Fintype E] [DecidableEq E]
    {α β ϱ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hϱ : 0 ≤ ϱ)
    {B : Matrix E E ℝ} (hB : B.PosSemidef) (hspec : ∀ i, hB.isHermitian.eigenvalues i ≤ ϱ) :
    let ϕ := fun x ↦ phi1 α β x - phi1 α β 0
    let ζ : ℝ := β ^ (α + 1) / (ϱ + β) ^ (α + 1)
    ζ ∈ Set.Ioc (0 : ℝ) 1 ∧
      Monotone (matrixSpectralFun ϕ B) ∧
      IsWeaklyDRSubmodularOn ζ (matrixSpectralFun ϕ B) Finset.univ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ {T : Finset E}, T.card ≤ k →
        (1 - Real.exp (-ζ)) * matrixSpectralFun ϕ B T ≤
          matrixSpectralFun ϕ B
            (greedyPoolSet (fun x S ↦ marginalReturn (matrixSpectralFun ϕ B) x S)
              Finset.univ k) := by
  intro ϕ ζ
  have hζ_mem := (isNegWeaklyMatrixMonotoneOn_neg_deriv_phi1_Icc hα hβ hϱ).1
  have hd_eq : ∀ x, deriv ϕ x = deriv (phi1 α β) x := fun x ↦ deriv_sub_const (phi1 α β 0)
  have hd : ∀ x ∈ Set.Icc 0 ϱ, deriv ϕ x = α * (x + β) ^ (-α - 1) := fun x hx ↦ by
    rw [hd_eq]; exact (hasDerivAt_phi1 (by linarith [hx.1])).deriv
  have hanti : AntitoneOn (deriv ϕ) (Set.Icc 0 ϱ) := fun x hx y hy hxy ↦ by
    rw [hd x hx, hd y hy]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith) (by linarith)) hα.le
  have hd0 : deriv ϕ 0 = α * β ^ (-α - 1) := by simpa using hd 0 (Set.left_mem_Icc.mpr hϱ)
  have hdϱ : deriv ϕ ϱ = α * (ϱ + β) ^ (-α - 1) := hd ϱ (Set.right_mem_Icc.mpr hϱ)
  have hratio : deriv ϕ ϱ / deriv ϕ 0 = ζ := by
    rw [hdϱ, hd0, show -α - 1 = -(α + 1) by ring, Real.rpow_neg (by linarith),
      Real.rpow_neg hβ.le]
    dsimp [ζ]
    field_simp [hα.ne', (Real.rpow_pos_of_pos (by linarith : 0 < ϱ + β) (α + 1)).ne',
      (Real.rpow_pos_of_pos hβ (α + 1)).ne']
  have hmain := bound_on_weakly_repaired_of_contDiffOn (ϕ := ϕ) (s := Set.Ioi (-β))
    (sub_self (phi1 α β 0)) isOpen_Ioi
    (fun x hx ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx]))
    (contDiffOn_phi1_Ioi_neg.sub contDiffOn_const) hϱ hanti (by rw [hd0]; positivity)
    (by rw [hdϱ]; positivity) hB hspec (by rw [hratio]; exact Set.right_mem_Icc.mpr hζ_mem.1.le)
  refine ⟨hζ_mem, hmain.1, hmain.2, fun hk T hTk ↦ ?_⟩
  exact (greedy_approx_of_weaklyDRSubmodular (matrixSpectralFun_empty ϕ B) hmain.1 hmain.2 hk
    (Finset.subset_univ T) hTk).2

/-- **Weak DR submodularity and greedy guarantee for `phi1 α 1`** (`α > 0`, where `phi1 α 1 0 = 0`,
L2434, L2855–2868): `ζ = 1 / (ϱ + 1) ^ (α + 1) ∈ (0, 1]`. -/
theorem weaklyDRSubmodular_matrixSpectralFun_phi1 {E : Type*} [Fintype E] [DecidableEq E]
    {α ϱ : ℝ} (hα : 0 < α) (hϱ : 0 ≤ ϱ)
    {B : Matrix E E ℝ} (hB : B.PosSemidef) (hspec : ∀ i, hB.isHermitian.eigenvalues i ≤ ϱ) :
    let ζ : ℝ := 1 / (ϱ + 1) ^ (α + 1)
    ζ ∈ Set.Ioc (0 : ℝ) 1 ∧
      Monotone (matrixSpectralFun (phi1 α 1) B) ∧
      IsWeaklyDRSubmodularOn ζ (matrixSpectralFun (phi1 α 1) B) Finset.univ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ {T : Finset E}, T.card ≤ k →
        (1 - Real.exp (-ζ)) * matrixSpectralFun (phi1 α 1) B T ≤
          matrixSpectralFun (phi1 α 1) B
            (greedyPoolSet (fun x S ↦ marginalReturn (matrixSpectralFun (phi1 α 1) B) x S)
              Finset.univ k) := by
  have h := weaklyDRSubmodular_matrixSpectralFun_phi1_norm hα zero_lt_one hϱ hB hspec
  have hphi_eq : (fun x ↦ phi1 α 1 x - phi1 α 1 0) = phi1 α 1 := by
    ext x; simp [phi1_apply]
  have hζ_eq : (1 : ℝ) ^ (α + 1) / (ϱ + 1) ^ (α + 1) = 1 / (ϱ + 1) ^ (α + 1) := by
    rw [Real.one_rpow]
  simpa only [hphi_eq, hζ_eq] using h

/-- **`lem:some-useful-concave-functions-are-weakly-matrix-monotone` (matrix monotonicity for
`phi2`, L1097–1104, L2871–2884)**: for `ϱ ≥ 0`, `-deriv phi2` is `Real.exp (-ϱ)`-weakly matrix
monotone on `[0, ϱ]`. -/
theorem isNegWeaklyMatrixMonotoneOn_neg_deriv_phi2_Icc {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    Real.exp (-ϱ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsNegWeaklyMatrixMonotoneOn (Real.exp (-ϱ)) (fun x ↦ -deriv phi2 x) (Set.Icc 0 ϱ) := by
  have hanti : AntitoneOn (deriv phi2) (Set.Icc 0 ϱ) := fun x _ y _ hxy ↦ by
    rw [deriv_phi2, deriv_phi2]; exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hratio : deriv phi2 ϱ / deriv phi2 0 = Real.exp (-ϱ) := by
    rw [deriv_phi2, deriv_phi2, neg_zero, Real.exp_zero, div_one]
  refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩, ?_⟩
  exact isNegWeaklyMatrixMonotoneOn_Icc_of_antitoneOn hϱ hanti
    (by rw [deriv_phi2]; exact Real.exp_pos _) (by rw [deriv_phi2]; exact (Real.exp_pos _).le)
    (by rw [hratio]; exact Set.right_mem_Icc.mpr (Real.exp_pos _).le)

/-- **Weak DR submodularity and greedy guarantee for `phi2`** (L2871–2884): for any PSD
`B : Matrix E E ℝ` with spectral bound `ϱ ≥ 0`, `matrixSpectralFun phi2 B` is monotone,
`Real.exp (-ϱ)`-weakly DR submodular on `Finset.univ`, and achieves the
`(1 - Real.exp (-Real.exp (-ϱ)))` greedy approximation guarantee. -/
theorem weaklyDRSubmodular_matrixSpectralFun_phi2 {E : Type*} [Fintype E] [DecidableEq E]
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {B : Matrix E E ℝ} (hB : B.PosSemidef)
    (hspec : ∀ i, hB.isHermitian.eigenvalues i ≤ ϱ) :
    Real.exp (-ϱ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      Monotone (matrixSpectralFun phi2 B) ∧
      IsWeaklyDRSubmodularOn (Real.exp (-ϱ)) (matrixSpectralFun phi2 B) Finset.univ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ {T : Finset E}, T.card ≤ k →
        (1 - Real.exp (-Real.exp (-ϱ))) * matrixSpectralFun phi2 B T ≤
          matrixSpectralFun phi2 B
            (greedyPoolSet (fun x S ↦ marginalReturn (matrixSpectralFun phi2 B) x S)
              Finset.univ k) := by
  have hc1 : ContDiffOn ℝ 1 phi2 Set.univ := by
    have heq : phi2 = fun x ↦ 1 - Real.exp (-x) := funext phi2_apply
    rw [heq]; exact (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  have hanti : AntitoneOn (deriv phi2) (Set.Icc 0 ϱ) := fun x _ y _ hxy ↦ by
    rw [deriv_phi2, deriv_phi2]; exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hratio : deriv phi2 ϱ / deriv phi2 0 = Real.exp (-ϱ) := by
    rw [deriv_phi2, deriv_phi2, neg_zero, Real.exp_zero, div_one]
  have hmain := bound_on_weakly_repaired_of_contDiffOn (s := Set.univ) (by simp [phi2_apply])
    isOpen_univ (Set.subset_univ _) hc1 hϱ hanti (by rw [deriv_phi2]; exact Real.exp_pos _)
    (by rw [deriv_phi2]; exact (Real.exp_pos _).le) hB hspec
    (by rw [hratio]; exact Set.right_mem_Icc.mpr (Real.exp_pos _).le)
  refine ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩, hmain.1, hmain.2,
    fun hk T hTk ↦ ?_⟩
  exact (greedy_approx_of_weaklyDRSubmodular (matrixSpectralFun_empty phi2 B) hmain.1 hmain.2 hk
    (Finset.subset_univ T) hTk).2

private lemma hasDerivWithinAt_phi3_zero {α : ℝ} (hα : 0 < α) :
    HasDerivWithinAt (phi3 α) 1 (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h1 : ContinuousAt (fun x : ℝ ↦ 1 + x ^ α) 0 :=
    continuousAt_const.add ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousAt)
  have hval : (1 : ℝ) + (0 : ℝ) ^ α ≠ 0 := by rw [Real.zero_rpow hα.ne']; norm_num
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 + x ^ α) ^ (-(1 / α))) 0 :=
    h1.rpow_const (Or.inl hval)
  have htend : Tendsto (fun x : ℝ ↦ (1 + x ^ α) ^ (-(1 / α))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : (1 + (0 : ℝ) ^ α) ^ (-(1 / α)) = 1 := by rw [Real.zero_rpow hα.ne']; simp
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at ht
  have hsub : (Set.Ici (0 : ℝ) \ {0}) = Set.Ioi 0 := by
    ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hsub]
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx_pos : 0 < x)
  rw [slope_def_field, phi3_apply, phi3_apply, zero_div, sub_zero, sub_zero,
    div_div_cancel_left₀ hx_pos.ne', Real.rpow_neg (by positivity), one_div]

private lemma tendsto_deriv_phi3_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (deriv (phi3 α)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 : ContinuousAt (fun x : ℝ ↦ 1 + x ^ α) 0 :=
    continuousAt_const.add ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousAt)
  have hval : (1 : ℝ) + (0 : ℝ) ^ α ≠ 0 := by rw [Real.zero_rpow hα.ne']; norm_num
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 + x ^ α) ^ (-1 / α - 1)) 0 :=
    h1.rpow_const (Or.inl hval)
  have htend : Tendsto (fun x : ℝ ↦ (1 + x ^ α) ^ (-1 / α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : (1 + (0 : ℝ) ^ α) ^ (-1 / α - 1) = 1 := by rw [Real.zero_rpow hα.ne']; simp
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at ht
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hasDerivAt_phi3 hα hx).deriv.symm

/-- **`lem:some-useful-concave-functions-are-weakly-matrix-monotone` (matrix monotonicity for
`phi3`, L1097–1104, L2887–2897)**: for all `α > 0` and `ϱ ≥ 0`, the negative right derivative
`x ↦ -(1 + x ^ α) ^ (-1 / α - 1)` is `ζ`-weakly matrix monotone on `[0, ϱ]` for
`ζ = (1 + ϱ ^ α) ^ (-1 / α - 1) ∈ (0, 1]`. -/
theorem isNegWeaklyMatrixMonotoneOn_neg_deriv_phi3_Icc {α ϱ : ℝ} (hα : 0 < α) (hϱ : 0 ≤ ϱ) :
    let ζ : ℝ := (1 + ϱ ^ α) ^ (-1 / α - 1)
    ζ ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -((1 + x ^ α) ^ (-1 / α - 1))) (Set.Icc 0 ϱ) := by
  intro ζ
  let g : ℝ → ℝ := fun x ↦ (1 + x ^ α) ^ (-1 / α - 1)
  have hneg_div : -1 / α = -(1 / α) := neg_div α 1
  have hanti : AntitoneOn g (Set.Icc 0 ϱ) := fun x hx y hy hxy ↦ by
    dsimp [g]
    have h1x : 0 < 1 + x ^ α := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hx.1 α)
    have hpow : x ^ α ≤ y ^ α := Real.rpow_le_rpow hx.1 hxy hα.le
    exact Real.rpow_le_rpow_of_nonpos h1x (by linarith) (by linarith [one_div_pos.mpr hα])
  have hg0 : g 0 = 1 := by dsimp [g]; rw [Real.zero_rpow hα.ne']; simp
  have h1ϱ : 0 < 1 + ϱ ^ α := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hϱ α)
  have hζ_pos : 0 < ζ := Real.rpow_pos_of_pos h1ϱ _
  have hζ_le1 : ζ ≤ 1 := by
    have := hanti (Set.left_mem_Icc.mpr hϱ) (Set.right_mem_Icc.mpr hϱ) hϱ
    rwa [hg0] at this
  refine ⟨⟨hζ_pos, hζ_le1⟩, ?_⟩
  exact isNegWeaklyMatrixMonotoneOn_Icc_of_antitoneOn (g := g) hϱ hanti
    (by rw [hg0]; exact zero_lt_one) hζ_pos.le
    (by rw [hg0, div_one]; exact Set.right_mem_Icc.mpr hζ_pos.le)

/-- **Weak DR submodularity and greedy guarantee for `phi3 α`** (`α > 0`, L2887–2897): for any
PSD `B : Matrix E E ℝ` with spectral bound `ϱ ≥ 0`, `matrixSpectralFun (phi3 α) B` is monotone,
`ζ`-weakly DR submodular on `Finset.univ` with `ζ = (1 + ϱ ^ α) ^ (-1 / α - 1) ∈ (0, 1]`, and
achieves the `(1 - Real.exp (-ζ))` greedy approximation guarantee (including `0 < α < 1`). -/
theorem weaklyDRSubmodular_matrixSpectralFun_phi3 {E : Type*} [Fintype E] [DecidableEq E]
    {α ϱ : ℝ} (hα : 0 < α) (hϱ : 0 ≤ ϱ)
    {B : Matrix E E ℝ} (hB : B.PosSemidef) (hspec : ∀ i, hB.isHermitian.eigenvalues i ≤ ϱ) :
    let ζ : ℝ := (1 + ϱ ^ α) ^ (-1 / α - 1)
    ζ ∈ Set.Ioc (0 : ℝ) 1 ∧
      Monotone (matrixSpectralFun (phi3 α) B) ∧
      IsWeaklyDRSubmodularOn ζ (matrixSpectralFun (phi3 α) B) Finset.univ ∧
      ∀ {k : ℕ}, 1 ≤ k → ∀ {T : Finset E}, T.card ≤ k →
        (1 - Real.exp (-ζ)) * matrixSpectralFun (phi3 α) B T ≤
          matrixSpectralFun (phi3 α) B
            (greedyPoolSet (fun x S ↦ marginalReturn (matrixSpectralFun (phi3 α) B) x S)
              Finset.univ k) := by
  intro ζ
  have hc1 : ContDiffOn ℝ 1 (phi3 α) (Set.Ioi 0) := by
    have heq : phi3 α = fun x ↦ x / (1 + x ^ α) ^ (1 / α) := funext (phi3_apply α)
    rw [heq]
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1p : 0 < 1 + x ^ α := by positivity
    have hden : ContDiffAt ℝ 1 (fun y : ℝ ↦ (1 + y ^ α) ^ (1 / α)) x :=
      (Real.contDiffAt_rpow_const (Or.inl h1p.ne')).comp x
        (contDiffAt_const.add (Real.contDiffAt_rpow_const (Or.inl hx0.ne')))
    exact (contDiffAt_id.div hden (Real.rpow_pos_of_pos h1p _).ne').contDiffWithinAt
  have hg_eq : ∀ x ∈ Set.Icc 0 ϱ,
      (if x = 0 then (1 : ℝ) else deriv (phi3 α) x) = (1 + x ^ α) ^ (-1 / α - 1) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · simp only [↓reduceIte]; rw [Real.zero_rpow hα.ne']; simp
    · simp only [hlt.ne', ↓reduceIte]; exact (hasDerivAt_phi3 hα hlt).deriv
  have hneg_div : -1 / α = -(1 / α) := neg_div α 1
  have hanti : AntitoneOn (fun x ↦ if x = 0 then (1 : ℝ) else deriv (phi3 α) x) (Set.Icc 0 ϱ) :=
    fun x hx y hy hxy ↦ by
      dsimp only
      rw [hg_eq x hx, hg_eq y hy]
      have h1x : 0 < 1 + x ^ α := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hx.1 α)
      have hpow : x ^ α ≤ y ^ α := Real.rpow_le_rpow hx.1 hxy hα.le
      exact Real.rpow_le_rpow_of_nonpos h1x (by linarith) (by linarith [one_div_pos.mpr hα])
  have hgϱ_eq : (if ϱ = 0 then (1 : ℝ) else deriv (phi3 α) ϱ) = ζ :=
    hg_eq ϱ (Set.right_mem_Icc.mpr hϱ)
  have hζ_mem := (isNegWeaklyMatrixMonotoneOn_neg_deriv_phi3_Icc hα hϱ).1
  have hmain := bound_on_weakly_repaired (by simp [phi3_apply]) hc1
    (hasDerivWithinAt_phi3_zero hα) (tendsto_deriv_phi3_zero hα) hϱ hanti zero_lt_one
    (by rw [hgϱ_eq]; exact hζ_mem.1.le) hB hspec
    (by rw [hgϱ_eq, div_one]; exact Set.right_mem_Icc.mpr hζ_mem.1.le)
  refine ⟨hζ_mem, hmain.1, hmain.2, fun hk T hTk ↦ ?_⟩
  exact (greedy_approx_of_weaklyDRSubmodular (matrixSpectralFun_empty (phi3 α) B) hmain.1 hmain.2 hk
    (Finset.subset_univ T) hTk).2

end PracticalWeaklyMatrixMonotone

end Papers.arxiv_2605_29448
