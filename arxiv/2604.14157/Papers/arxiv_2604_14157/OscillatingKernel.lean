module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clement Boateng Ampadu, "Derivative Type
   Mapping Theorem for the Interpolative Berinde Weak Contraction in Metric Spaces with
   Application", arXiv:2604.14157 (v1), https://arxiv.org/abs/2604.14157. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2604_14157.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Oscillating Kernel and Fixed-Point-Free Counterexample (arXiv:2604.14157v1)

Constructs an everywhere-differentiable kernel `oscKernel` satisfying `IsDerivativeKernel` (with
`oscKernel'(0) = 0` and `oscKernel'(ε) > 0` for all `ε > 0`) on the complete, $d$-bounded,
nonempty metric space `ShiftNat` with fixed-point-free successor map `shiftSucc` (defined in
`Papers.«arxiv-2604.14157».Defs`), such that `shiftSucc` is both a contraction of the derivative
type (Definition 1.4) and an interpolative Berinde weak operator of the derivative type
(Definition 2.1).

This simultaneously refutes:
- the literal statement of Theorem 1.5 (L118-L120) without continuity of `φ'`,
- the literal statement of Theorem 2.3 (L135-L136) without `[CompleteSpace X]` and `[Nonempty X]`,
  and
- fixed-point existence in Theorem 2.3 (L135-L136), even assuming `[CompleteSpace X]`,
  `[Nonempty X]`, and `[BoundedSpace X]`.

## Main declarations

- `Papers.«arxiv-2604.14157».oscKernel`, `Papers.«arxiv-2604.14157».isDerivativeKernel_oscKernel`:
  everywhere-differentiable derivative kernel with
  `derivWithin oscKernel (Ici 0) (1/2 + 2^(-(n+1))) = 4^(-n)`.
- `Papers.«arxiv-2604.14157».isDerivativeContraction_shiftSucc_oscKernel`: `shiftSucc` is a
  derivative contraction with kernel `oscKernel`.
- `Papers.«arxiv-2604.14157».isInterpolativeBerindeDerivativeWith_shiftSucc_oscKernel`,
  `Papers.«arxiv-2604.14157».isInterpolativeBerindeDerivative_shiftSucc_oscKernel`: `shiftSucc` is
  an interpolative Berinde weak operator of the derivative type with kernel `oscKernel`.
- `Papers.«arxiv-2604.14157».not_thm_1_5_literal`: formal counterexample to the literal Theorem 1.5.
- `Papers.«arxiv-2604.14157».not_thm_2_3_existence`: formal disproof of fixed-point existence in
  Theorem 2.3 under all standing and complete/nonempty/bounded hypotheses.
- `Papers.«arxiv-2604.14157».not_thm_2_3_literal`: formal disproof of the literal Theorem 2.3
  without `[CompleteSpace X]` and `[Nonempty X]`.

## Source correspondence

- Theorem 1.5 (L118-L120): `not_thm_1_5_literal`.
- Theorem 2.3 (L135-L136): `not_thm_2_3_existence`, `not_thm_2_3_literal`.
-/

public section

namespace Papers.arxiv_2604_14157

open Filter Function Metric Set
open scoped Topology

/-! ### Sequence Points and Oscillating Differentiable Kernel `oscKernel` -/

private noncomputable def seqPt (r : ℕ) : ℝ := (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1)

private lemma seqPt_def (r : ℕ) : seqPt r = (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1) := by
  unfold seqPt; rfl

private lemma seqPt_apply (r : ℕ) : seqPt r = (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (r + 1) := by
  rw [seqPt_def]

private lemma one_half_lt_seqPt (r : ℕ) : (1 / 2 : ℝ) < seqPt r := by
  rw [seqPt_apply]
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 1) := by positivity
  linarith

private lemma seqPt_le_one (r : ℕ) : seqPt r ≤ 1 := by
  rw [seqPt_apply]
  have hp : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- Radius of the `n`-th dip interval around `seqPt n`. -/
private noncomputable def bumpWidth (n : ℕ) : ℝ := (1 / 8 : ℝ) ^ (n + 2)

private lemma bumpWidth_def (n : ℕ) : bumpWidth n = (1 / 8 : ℝ) ^ (n + 2) := by
  unfold bumpWidth; rfl

private lemma bumpWidth_apply (n : ℕ) : bumpWidth n = (1 / 8 : ℝ) ^ (n + 2) := by
  rw [bumpWidth_def]

private lemma bumpWidth_pos (n : ℕ) : 0 < bumpWidth n := by
  rw [bumpWidth_apply]; positivity

/-- Smooth bump profile on `[-1, 1]` whose derivative satisfies `h(0) = 0`, `h'(0) = -1`,
and `h'(u) ≥ -1` everywhere. -/
private noncomputable def bumpPoly (u : ℝ) : ℝ :=
  if |u| < 1 then -u * (1 - u ^ 2) ^ 2 else 0

private lemma bumpPoly_def (u : ℝ) :
    bumpPoly u = if |u| < 1 then -u * (1 - u ^ 2) ^ 2 else 0 := by
  unfold bumpPoly; rfl

private lemma abs_bumpPoly_le_one (u : ℝ) : |bumpPoly u| ≤ 1 := by
  rw [bumpPoly_def]
  split_ifs with h
  · have hsq1 : u ^ 2 ≤ 1 := by
      have : |u| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg u]
      rw [sq_abs, one_pow] at this
      exact this.le
    have h1 : 0 ≤ 1 - u ^ 2 := by linarith
    have h2 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg h1]
    have h3 : (1 - u ^ 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg u]
  · simp

private lemma bumpPoly_eq_on_Ioo {u : ℝ} (hu : |u| < 1) :
    bumpPoly =ᶠ[𝓝 u] fun x : ℝ ↦ -x * (1 - x ^ 2) ^ 2 := by
  filter_upwards [(isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).mem_nhds (abs_lt.mp hu)] with x hx
  rw [bumpPoly_def]
  split_ifs with h
  · rfl
  · exact absurd (abs_lt.mpr hx) h

private lemma hasDerivAt_bumpPoly_inner (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -x * (1 - x ^ 2) ^ 2) ((1 - u ^ 2) * (5 * u ^ 2 - 1)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id u).neg
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ 2) (2 * (1 - u ^ 2) * (-2 * u)) u := by
    have hp : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).const_sub 1)
    convert hp.pow 2 using 1
    norm_num
  convert h1.mul h2 using 1
  ring

private lemma bumpPoly_le_four_sq_sub_one (u : ℝ) : |bumpPoly u| ≤ 4 * (u - 1) ^ 2 := by
  rw [bumpPoly_def]
  split_ifs with h
  · obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    have heq : -u * (1 - u ^ 2) ^ 2 = -u * (1 + u) ^ 2 * (u - 1) ^ 2 := by ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_pow, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 + u)]
    have h1 : |u| ≤ 1 := h.le
    have h2 : (1 + u) ^ 2 ≤ 4 := by nlinarith
    rw [← abs_pow]
    have hsq0 : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
    rw [abs_of_nonneg hsq0]
    nlinarith [sq_nonneg (u - 1)]
  · simp only [abs_zero]
    positivity

private lemma bumpPoly_le_four_sq_add_one (u : ℝ) : |bumpPoly u| ≤ 4 * (u + 1) ^ 2 := by
  rw [bumpPoly_def]
  split_ifs with h
  · obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    have heq : -u * (1 - u ^ 2) ^ 2 = -u * (1 - u) ^ 2 * (u + 1) ^ 2 := by ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_pow, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
    have h1 : |u| ≤ 1 := h.le
    have h2 : (1 - u) ^ 2 ≤ 4 := by nlinarith
    rw [← abs_pow]
    have hsq0 : 0 ≤ (u + 1) ^ 2 := sq_nonneg (u + 1)
    rw [abs_of_nonneg hsq0]
    nlinarith [sq_nonneg (u + 1)]
  · simp only [abs_zero]
    positivity

private lemma hasDerivAt_bumpPoly_one : HasDerivAt bumpPoly 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hb1 : bumpPoly 1 = 0 := by rw [bumpPoly_def]; split_ifs with h <;> simp_all
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hle : ∀ u : ℝ, ‖slope bumpPoly 1 u‖ ≤ 4 * |u - 1| := by
    intro u
    by_cases hu : u = 1
    · subst hu; simp [slope]
    · rw [slope, hb1, vsub_eq_sub, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hbd := bumpPoly_le_four_sq_sub_one u
      have hpos : (0 : ℝ) < |u - 1| := abs_pos.mpr (sub_ne_zero.mpr hu)
      calc |u - 1|⁻¹ * |bumpPoly u|
          ≤ |u - 1|⁻¹ * (4 * (u - 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 4 * |u - 1| := by
            rw [← sq_abs (u - 1)]
            field_simp [hpos.ne']
  have hzero : Tendsto (fun u : ℝ ↦ 4 * |u - 1|) (𝓝[≠] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ 4 * |u - 1|) := by fun_prop
    have h0 : (4 : ℝ) * |(1 : ℝ) - 1| = 0 := by norm_num
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hzero

private lemma hasDerivAt_bumpPoly_neg_one : HasDerivAt bumpPoly 0 (-1) := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hb1 : bumpPoly (-1) = 0 := by
    rw [bumpPoly_def]; split_ifs with h
    · norm_num at h
    · rfl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hle : ∀ u : ℝ, ‖slope bumpPoly (-1) u‖ ≤ 4 * |u + 1| := by
    intro u
    by_cases hu : u = -1
    · subst hu; simp [slope]
    · rw [slope, hb1, vsub_eq_sub, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hbd := bumpPoly_le_four_sq_add_one u
      have hne : u - (-1) ≠ 0 := sub_ne_zero.mpr hu
      have heq : u - (-1) = u + 1 := by ring
      rw [heq] at hne ⊢
      have hpos : (0 : ℝ) < |u + 1| := abs_pos.mpr hne
      calc |u + 1|⁻¹ * |bumpPoly u|
          ≤ |u + 1|⁻¹ * (4 * (u + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 4 * |u + 1| := by
            rw [← sq_abs (u + 1)]
            field_simp [hpos.ne']
  have hzero : Tendsto (fun u : ℝ ↦ 4 * |u + 1|) (𝓝[≠] (-1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ 4 * |u + 1|) := by fun_prop
    have h0 : (4 : ℝ) * |(-1 : ℝ) + 1| = 0 := by norm_num
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hzero

private lemma hasDerivAt_bumpPoly (u : ℝ) :
    HasDerivAt bumpPoly (if |u| < 1 then (1 - u ^ 2) * (5 * u ^ 2 - 1) else 0) u := by
  rcases lt_trichotomy |u| 1 with hlt | heq | hgt
  · split_ifs with h
    · exact (hasDerivAt_bumpPoly_inner u).congr_of_eventuallyEq (bumpPoly_eq_on_Ioo hlt)
    · exact absurd hlt h
  · split_ifs with h
    · exact absurd h heq.not_lt
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with rfl | rfl
      · exact hasDerivAt_bumpPoly_one
      · exact hasDerivAt_bumpPoly_neg_one
  · split_ifs with h
    · exact absurd h (not_lt.mpr hgt.le)
    · have hev : bumpPoly =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) := by
        have ho : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [ho.mem_nhds hgt] with x hx
        rw [bumpPoly_def]
        split_ifs with h'
        · exact absurd h' (not_lt.mpr (hx : (1 : ℝ) < |x|).le)
        · rfl
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

private lemma neg_one_le_deriv_bumpPoly (u : ℝ) :
    -1 ≤ (if |u| < 1 then (1 - u ^ 2) * (5 * u ^ 2 - 1) else 0) := by
  split_ifs with h
  · have h1 : (1 - u ^ 2) * (5 * u ^ 2 - 1) = -1 + u ^ 2 * (6 - 5 * u ^ 2) := by ring
    rw [h1]
    have hsq : u ^ 2 ≤ 1 := by
      have : |u| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg u]
      rw [sq_abs, one_pow] at this
      exact this.le
    have hprod : 0 ≤ u ^ 2 * (6 - 5 * u ^ 2) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  · norm_num

private lemma seqPt_bumpWidth_disjoint {m n : ℕ} (hmn : m ≠ n) {t : ℝ}
    (hm : |t - seqPt m| ≤ bumpWidth m) (hn : |t - seqPt n| ≤ bumpWidth n) : False := by
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm hn hm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  have hgap : seqPt m - seqPt n ≥ (1 / 2 : ℝ) ^ (m + 2) := by
    rw [seqPt_apply, seqPt_apply]
    have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hhalf : (1 / 2 : ℝ) ^ (m + 1) = 2 * (1 / 2 : ℝ) ^ (m + 2) := by ring
    linarith
  have hw : bumpWidth m + bumpWidth n ≤ (9 / 8 : ℝ) * (1 / 8 : ℝ) ^ (m + 2) := by
    rw [bumpWidth_apply, bumpWidth_apply]
    have hp : (1 / 8 : ℝ) ^ (n + 2) ≤ (1 / 8 : ℝ) ^ (m + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have heq : (1 / 8 : ℝ) ^ (m + 3) = (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ (m + 2) := by ring
    linarith
  have h8 : (1 / 8 : ℝ) ^ (m + 2) = (1 / 4 : ℝ) ^ (m + 2) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [← mul_pow]; norm_num
  have h4 : (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 16 : ℝ) := by
    calc (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  have htri : seqPt m - seqPt n ≤ |t - seqPt m| + |t - seqPt n| := by
    have h1 := neg_le_abs (t - seqPt m)
    have h2 := le_abs_self (t - seqPt n)
    have h1' : seqPt m - t ≤ |t - seqPt m| := by linarith
    have h2' : t - seqPt n ≤ |t - seqPt n| := h2
    linarith
  have hbd : (9 / 8 : ℝ) * (1 / 8 : ℝ) ^ (m + 2) ≤ (9 / 128 : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
    rw [h8]
    nlinarith
  linarith

private noncomputable def bumpTerm (n : ℕ) (t : ℝ) : ℝ :=
  (2 * seqPt n - (1 / 4 : ℝ) ^ n) * bumpWidth n *
    bumpPoly ((t - seqPt n) / bumpWidth n)

private lemma bumpTerm_def (n : ℕ) (t : ℝ) :
    bumpTerm n t = (2 * seqPt n - (1 / 4 : ℝ) ^ n) * bumpWidth n *
      bumpPoly ((t - seqPt n) / bumpWidth n) := by
  unfold bumpTerm; rfl

private lemma bumpTerm_eq_zero_of_le {n : ℕ} {t : ℝ} (ht : bumpWidth n ≤ |t - seqPt n|) :
    bumpTerm n t = 0 := by
  rw [bumpTerm_def, bumpPoly_def]
  have hge : 1 ≤ |(t - seqPt n) / bumpWidth n| := by
    rw [abs_div, abs_of_pos (bumpWidth_pos n), one_le_div (bumpWidth_pos n)]
    exact ht
  split_ifs with h
  · exact absurd h (not_lt.mpr hge)
  · ring

private lemma abs_bumpTerm_le {n : ℕ} {t : ℝ} : |bumpTerm n t| ≤ 2 * bumpWidth n := by
  rw [bumpTerm_def, abs_mul, abs_mul]
  have hc0 : 0 ≤ 2 * seqPt n - (1 / 4 : ℝ) ^ n := by
    have h1 := one_half_lt_seqPt n
    have h4 : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hc2 : 2 * seqPt n - (1 / 4 : ℝ) ^ n ≤ 2 := by
    have h1 := seqPt_le_one n
    have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
    linarith
  have hw0 := (bumpWidth_pos n).le
  rw [abs_of_nonneg hc0, abs_of_nonneg hw0]
  have hb := abs_bumpPoly_le_one ((t - seqPt n) / bumpWidth n)
  calc (2 * seqPt n - (1 / 4 : ℝ) ^ n) * bumpWidth n *
        |bumpPoly ((t - seqPt n) / bumpWidth n)|
      ≤ (2 * seqPt n - (1 / 4 : ℝ) ^ n) * bumpWidth n * 1 :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hc0 hw0)
    _ ≤ 2 * bumpWidth n := by nlinarith

private lemma hasDerivAt_bumpTerm (n : ℕ) (t : ℝ) :
    HasDerivAt (bumpTerm n)
      ((2 * seqPt n - (1 / 4 : ℝ) ^ n) *
        (if |(t - seqPt n) / bumpWidth n| < 1 then
          (1 - ((t - seqPt n) / bumpWidth n) ^ 2) *
            (5 * ((t - seqPt n) / bumpWidth n) ^ 2 - 1) else 0)) t := by
  have hw : bumpWidth n ≠ 0 := (bumpWidth_pos n).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - seqPt n) / bumpWidth n) (bumpWidth n)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const (seqPt n)).div_const (bumpWidth n)
  have hcomp := (hasDerivAt_bumpPoly ((t - seqPt n) / bumpWidth n)).comp t hlin
  have hmul := hcomp.const_mul ((2 * seqPt n - (1 / 4 : ℝ) ^ n) * bumpWidth n)
  convert hmul using 1
  · ext s
    dsimp [Function.comp_def]
    rw [bumpTerm_def]
  · field_simp [hw]

private noncomputable def oscDip (t : ℝ) : ℝ :=
  @dite ℝ (∃ n : ℕ, |t - seqPt n| < bumpWidth n) (Classical.propDecidable _)
    (fun h ↦ bumpTerm (Classical.choose h) t) (fun _ ↦ 0)

/-- Everywhere-differentiable oscillating kernel on `ℝ` equal to `t^2` outside disjoint dip
intervals around `seqPt n`, with derivative `4^(-n)` at `seqPt n` and `0` at `0`. -/
noncomputable def oscKernel (t : ℝ) : ℝ :=
  t ^ 2 + oscDip t

private lemma oscKernel_eq_of_mem {n : ℕ} {t : ℝ} (ht : |t - seqPt n| < bumpWidth n) :
    oscKernel t = t ^ 2 + bumpTerm n t := by
  unfold oscKernel oscDip
  congr 1
  have h : ∃ m : ℕ, |t - seqPt m| < bumpWidth m := ⟨n, ht⟩
  have hchoose : ∀ h' : ∃ m : ℕ, |t - seqPt m| < bumpWidth m, Classical.choose h' = n := by
    intro h'
    by_contra hne
    exact seqPt_bumpWidth_disjoint hne (Classical.choose_spec h').le ht.le
  cases Classical.propDecidable (∃ m : ℕ, |t - seqPt m| < bumpWidth m) with
  | isFalse nh => exact absurd h nh
  | isTrue ph =>
    change bumpTerm (Classical.choose ph) t = bumpTerm n t
    rw [hchoose ph]

private lemma oscKernel_eq_sq_of_not_mem {t : ℝ} (ht : ∀ n : ℕ, bumpWidth n ≤ |t - seqPt n|) :
    oscKernel t = t ^ 2 := by
  unfold oscKernel oscDip
  have h : ¬ ∃ n : ℕ, |t - seqPt n| < bumpWidth n := by
    push Not; exact ht
  cases Classical.propDecidable (∃ n : ℕ, |t - seqPt n| < bumpWidth n) with
  | isFalse _ => change t ^ 2 + 0 = t ^ 2; ring
  | isTrue ph => exact absurd ph h

private lemma oscKernel_eq_sq_add_bumpTerm_near {n : ℕ} {t : ℝ}
    (ht : ∀ m : ℕ, m ≠ n → bumpWidth m ≤ |t - seqPt m|) :
    oscKernel t = t ^ 2 + bumpTerm n t := by
  by_cases hn : |t - seqPt n| < bumpWidth n
  · exact oscKernel_eq_of_mem hn
  · have h0 : bumpTerm n t = 0 := bumpTerm_eq_zero_of_le (not_lt.mp hn)
    rw [h0, add_zero]
    refine oscKernel_eq_sq_of_not_mem fun m ↦ ?_
    by_cases hm : m = n
    · subst hm; exact not_lt.mp hn
    · exact ht m hm

private lemma oscKernel_nonneg (t : ℝ) : 0 ≤ oscKernel t := by
  by_cases h : ∃ n : ℕ, |t - seqPt n| < bumpWidth n
  · obtain ⟨n, hn⟩ := h
    rw [oscKernel_eq_of_mem hn]
    have hw : bumpWidth n ≤ 1 / 64 := by
      rw [bumpWidth_apply]
      calc (1 / 8 : ℝ) ^ (n + 2) ≤ (1 / 8 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 64 := by norm_num
    have ht : 1 / 2 - 1 / 64 < t := by
      have := (abs_lt.mp hn).1
      linarith [one_half_lt_seqPt n]
    have hsq : (1 / 5 : ℝ) < t ^ 2 := by nlinarith
    have hbt := (abs_le.mp (abs_bumpTerm_le (n := n) (t := t))).1
    linarith
  · push Not at h
    rw [oscKernel_eq_sq_of_not_mem h]
    exact sq_nonneg t

private lemma eventually_not_mem_other_bump {t : ℝ} (ht : t ≠ 1 / 2) (n_excl : Option ℕ)
    (ht_excl : ∀ m : ℕ, some m ≠ n_excl → bumpWidth m < |t - seqPt m|) :
    ∀ᶠ s in 𝓝 t, ∀ m : ℕ, some m ≠ n_excl → bumpWidth m ≤ |s - seqPt m| := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have ho : IsOpen (Iio (1 / 2 : ℝ)) := isOpen_Iio
    filter_upwards [ho.mem_nhds hlt] with s hs m _
    have h1 := one_half_lt_seqPt m
    have hc : (1 / 2 : ℝ) ^ (m + 1) < seqPt m - s := by
      rw [seqPt_apply]; linarith [mem_Iio.mp hs]
    have hpos_m : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have hdiff : 0 < seqPt m - s := lt_trans hpos_m hc
    have hpow : (1 / 8 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      calc (1 / 8 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ (1 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [bumpWidth_apply, abs_sub_comm, abs_of_pos hdiff]
    linarith
  · set d : ℝ := (t - 1 / 2) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
    have htail : ∀ s ∈ Ioi (1 / 2 + d), ∀ m ≥ N, bumpWidth m ≤ |s - seqPt m| := by
      intro s hs m hm
      have hp : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      have hc : seqPt m + bumpWidth m < 1 / 2 + d := by
        rw [seqPt_apply, bumpWidth_apply]
        have h1 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N := by
          calc (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
            _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ N := by linarith
        have h2 : (1 / 8 : ℝ) ^ (m + 2) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ N := by
          calc (1 / 8 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) _
            _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
            _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ N := by linarith
        linarith
      have hpos : 0 < s - seqPt m := by linarith [mem_Ioi.mp hs, bumpWidth_pos m]
      rw [abs_of_pos hpos]
      linarith [mem_Ioi.mp hs]
    have hhead : ∀ᶠ s in 𝓝 t, ∀ m ∈ Finset.range N,
        some m ≠ n_excl → bumpWidth m ≤ |s - seqPt m| := by
      rw [eventually_all_finset]
      intro m _
      by_cases hm : some m ≠ n_excl
      · have ho : IsOpen {s : ℝ | bumpWidth m < |s - seqPt m|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
        filter_upwards [ho.mem_nhds (ht_excl m hm)] with s hs _
        exact (hs : bumpWidth m < |s - seqPt m|).le
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hm
    have hmem : ∀ᶠ s in 𝓝 t, s ∈ Ioi (1 / 2 + d) :=
      isOpen_Ioi.mem_nhds (by simp only [mem_Ioi, d]; linarith)
    filter_upwards [hmem, hhead] with s hs1 hs2 m hm
    by_cases hltN : m < N
    · exact hs2 m (Finset.mem_range.mpr hltN) hm
    · exact htail s hs1 m (not_lt.mp hltN)

private lemma abs_oscKernel_sub_sq_le (s : ℝ) :
    |oscKernel s - s ^ 2| ≤ 2 * (s - 1 / 2) ^ 2 := by
  by_cases h : ∃ n : ℕ, |s - seqPt n| < bumpWidth n
  · obtain ⟨n, hn⟩ := h
    rw [oscKernel_eq_of_mem hn, add_sub_cancel_left]
    have hbt : |bumpTerm n s| ≤ 2 * bumpWidth n := abs_bumpTerm_le
    have hgap : (1 / 2 : ℝ) ^ (n + 2) ≤ s - 1 / 2 := by
      have h1 : |s - seqPt n| < bumpWidth n := hn
      have hlo : seqPt n - bumpWidth n < s := by linarith [(abs_lt.mp h1).1]
      have hhalf : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) := by ring
      have hw : bumpWidth n ≤ (1 / 2 : ℝ) ^ (n + 2) := by
        rw [bumpWidth_apply]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [seqPt_apply] at hlo
      linarith
    have hcube : bumpWidth n ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 := by
      rw [bumpWidth_apply]
      have hpow3 : (1 / 8 : ℝ) ^ (n + 2) = ((1 / 2 : ℝ) ^ (n + 2)) ^ 3 := by
        calc (1 / 8 : ℝ) ^ (n + 2) = ((1 / 2 : ℝ) ^ 3) ^ (n + 2) := by norm_num
          _ = (1 / 2 : ℝ) ^ (3 * (n + 2)) := by rw [← pow_mul]
          _ = (1 / 2 : ℝ) ^ ((n + 2) * 3) := by rw [mul_comm]
          _ = ((1 / 2 : ℝ) ^ (n + 2)) ^ 3 := by rw [pow_mul]
      have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
      have hp1 : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc (1 / 8 : ℝ) ^ (n + 2) = ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * (1 / 2 : ℝ) ^ (n + 2) := by
            rw [hpow3]; ring
        _ ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)
        _ = ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 := mul_one _
    have hsq : ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 ≤ (s - 1 / 2) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2) by positivity]
    linarith
  · push Not at h
    rw [oscKernel_eq_sq_of_not_mem h, sub_self, abs_zero]
    positivity

private lemma oscKernel_half : oscKernel (1 / 2) = (1 / 2 : ℝ) ^ 2 := by
  refine oscKernel_eq_sq_of_not_mem fun n ↦ ?_
  have h1 := one_half_lt_seqPt n
  have hw : bumpWidth n ≤ (1 / 2 : ℝ) ^ (n + 2) := by
    rw [bumpWidth_apply]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hhalf : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) := by ring
  rw [seqPt_apply] at h1 ⊢
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

private lemma hasDerivAt_oscKernel_half : HasDerivAt oscKernel 1 (1 / 2) := by
  have hrem : HasDerivAt (fun s : ℝ ↦ oscKernel s - s ^ 2) 0 (1 / 2) := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : oscKernel (1 / 2) - (1 / 2 : ℝ) ^ 2 = 0 := by rw [oscKernel_half, sub_self]
    have hle : ∀ s : ℝ, ‖slope (fun x : ℝ ↦ oscKernel x - x ^ 2) (1 / 2) s‖ ≤
        2 * |s - 1 / 2| := by
      intro s
      by_cases hs : s = 1 / 2
      · subst hs; simp [slope]
      · rw [slope, h0, vsub_eq_sub, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        have hpos : (0 : ℝ) < |s - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hs)
        calc |s - 1 / 2|⁻¹ * |oscKernel s - s ^ 2|
            ≤ |s - 1 / 2|⁻¹ * (2 * (s - 1 / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (abs_oscKernel_sub_sq_le s) (by positivity)
          _ = 2 * |s - 1 / 2| := by
              rw [← sq_abs (s - 1 / 2)]
              field_simp [hpos.ne']
    have hzero : Tendsto (fun s : ℝ ↦ 2 * |s - 1 / 2|) (𝓝[≠] (1 / 2 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ 2 * |s - 1 / 2|) := by fun_prop
      have hev : (2 : ℝ) * |(1 / 2 : ℝ) - 1 / 2| = 0 := by norm_num
      rw [← hev]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hzero
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) 1 (1 / 2) := by
    simpa using hasDerivAt_pow 2 (1 / 2 : ℝ)
  convert hrem.add hsq using 1
  · ext s; dsimp; ring
  · ring

private lemma hasDerivAt_oscKernel_zero : HasDerivAt oscKernel 0 0 := by
  have hne : (0 : ℝ) ≠ 1 / 2 := by norm_num
  have hexcl : ∀ m : ℕ, some m ≠ none → bumpWidth m < |0 - seqPt m| := by
    intro m _
    have h1 := one_half_lt_seqPt m
    have hw : bumpWidth m ≤ 1 / 64 := by
      rw [bumpWidth_apply]
      calc (1 / 8 : ℝ) ^ (m + 2) ≤ (1 / 8 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 64 := by norm_num
    rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hev : oscKernel =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 2 := by
    filter_upwards [eventually_not_mem_other_bump hne none hexcl] with s hs
    exact oscKernel_eq_sq_of_not_mem fun m ↦ hs m (by simp)
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  exact hsq.congr_of_eventuallyEq hev

private lemma derivWithin_oscKernel_zero : derivWithin oscKernel (Ici 0) 0 = 0 :=
  hasDerivAt_oscKernel_zero.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)

private lemma derivWithin_oscKernel_seqPt (n : ℕ) :
    derivWithin oscKernel (Ici 0) (seqPt n) = (1 / 4 : ℝ) ^ n := by
  have hne : seqPt n ≠ 1 / 2 := (one_half_lt_seqPt n).ne'
  have hexcl : ∀ m : ℕ, some m ≠ some n → bumpWidth m < |seqPt n - seqPt m| := by
    intro m hm
    by_contra hle
    have hmn : m ≠ n := fun h ↦ hm (by rw [h])
    refine seqPt_bumpWidth_disjoint hmn (not_lt.mp hle) ?_
    rw [sub_self, abs_zero]
    exact (bumpWidth_pos n).le
  have hev : oscKernel =ᶠ[𝓝 (seqPt n)] fun s : ℝ ↦ s ^ 2 + bumpTerm n s := by
    filter_upwards [eventually_not_mem_other_bump hne (some n) hexcl] with s hs
    refine oscKernel_eq_sq_add_bumpTerm_near fun m hm ↦ hs m ?_
    simpa using hm
  have hd_add : HasDerivAt (fun s : ℝ ↦ s ^ 2 + bumpTerm n s) ((1 / 4 : ℝ) ^ n) (seqPt n) := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * seqPt n) (seqPt n) := by
      simpa using hasDerivAt_pow 2 (seqPt n)
    have hbt := hasDerivAt_bumpTerm n (seqPt n)
    simp only [sub_self, zero_div, abs_zero, zero_lt_one, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero] at hbt
    convert hsq.add hbt using 1
    ring
  have hd := hd_add.congr_of_eventuallyEq hev
  have hpos : (0 : ℝ) ≤ seqPt n := by linarith [one_half_lt_seqPt n]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 (seqPt n) hpos)

private lemma exists_pos_hasDerivAt_oscKernel {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt oscKernel d t := by
  by_cases hhalf : t = 1 / 2
  · subst hhalf
    exact ⟨1, zero_lt_one, hasDerivAt_oscKernel_half⟩
  by_cases hin : ∃ n : ℕ, |t - seqPt n| ≤ bumpWidth n
  · obtain ⟨n, hn⟩ := hin
    have hexcl : ∀ m : ℕ, some m ≠ some n → bumpWidth m < |t - seqPt m| := by
      intro m hm
      by_contra hle
      have hmn : m ≠ n := fun h ↦ hm (by rw [h])
      exact seqPt_bumpWidth_disjoint hmn (not_lt.mp hle) hn
    have hev : oscKernel =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 + bumpTerm n s := by
      filter_upwards [eventually_not_mem_other_bump hhalf (some n) hexcl] with s hs
      exact oscKernel_eq_sq_add_bumpTerm_near fun m hm ↦ hs m (by simpa using hm)
    set u : ℝ := (t - seqPt n) / bumpWidth n
    set db : ℝ := (2 * seqPt n - (1 / 4 : ℝ) ^ n) *
      (if |u| < 1 then (1 - u ^ 2) * (5 * u ^ 2 - 1) else 0)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hbt := hasDerivAt_bumpTerm n t
    have hd : HasDerivAt oscKernel (2 * t + db) t :=
      (hsq.add hbt).congr_of_eventuallyEq hev
    refine ⟨2 * t + db, ?_, hd⟩
    have hneg1 := neg_one_le_deriv_bumpPoly u
    have hc0 : 0 ≤ 2 * seqPt n - (1 / 4 : ℝ) ^ n := by
      have h1 := one_half_lt_seqPt n
      have h4 : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hdb_ge : -(2 * seqPt n - (1 / 4 : ℝ) ^ n) ≤ db := by
      dsimp [db]
      nlinarith
    have hdiff : seqPt n - t ≤ bumpWidth n := by linarith [(abs_le.mp hn).1]
    have hbd : 2 * bumpWidth n < (1 / 4 : ℝ) ^ n := by
      rw [bumpWidth_apply]
      have hpow : (1 / 8 : ℝ) ^ (n + 2) = (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n := by ring
      have h84 : (1 / 8 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have h4pos : (0 : ℝ) < (1 / 4 : ℝ) ^ n := by positivity
      linarith
    linarith
  · push Not at hin
    have hev : oscKernel =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [eventually_not_mem_other_bump hhalf none (fun m _ ↦ hin m)] with s hs
      exact oscKernel_eq_sq_of_not_mem fun m ↦ hs m (by simp)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact ⟨2 * t, by linarith, hsq.congr_of_eventuallyEq hev⟩

/-- `oscKernel` satisfies `IsDerivativeKernel`: it maps `[0, ∞)` into `[0, ∞)`, is
differentiable on `[0, ∞)`, and has strictly positive right derivative at every `ε > 0`. -/
theorem isDerivativeKernel_oscKernel : IsDerivativeKernel oscKernel := by
  rw [isDerivativeKernel_iff]
  refine ⟨fun t _ ↦ oscKernel_nonneg t, fun t ht ↦ ?_, fun ε hε ↦ ?_⟩
  · rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · exact hasDerivAt_oscKernel_zero.differentiableAt.differentiableWithinAt
    · obtain ⟨_, _, hd⟩ := exists_pos_hasDerivAt_oscKernel ht_pos
      exact hd.differentiableAt.differentiableWithinAt
  · obtain ⟨d, hdpos, hd⟩ := exists_pos_hasDerivAt_oscKernel hε
    rwa [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 ε hε.le)]

/-- `shiftSucc` on `ShiftNat` is a contraction of the derivative type with kernel `oscKernel`
(with contraction constant `1 / 4`). -/
theorem isDerivativeContraction_shiftSucc_oscKernel :
    IsDerivativeContraction oscKernel shiftSucc := by
  rw [isDerivativeContraction_iff]
  refine ⟨isDerivativeKernel_oscKernel, 1 / 4, ⟨by norm_num, by norm_num⟩, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp [derivWithin_oscKernel_zero]
  · have hval : x.val ≠ y.val := fun h ↦ hxy (ShiftNat.ext h)
    have hsval : (shiftSucc x).val ≠ (shiftSucc y).val := by
      simp only [shiftSucc_apply]
      omega
    rw [dist_shiftNat, dist_shiftNat, shiftDistFun_of_ne hval, shiftDistFun_of_ne hsval]
    simp only [shiftSucc_apply]
    have hmax : max (x.val + 1) (y.val + 1) = max x.val y.val + 1 := by omega
    rw [hmax, ← seqPt_apply, ← seqPt_apply, derivWithin_oscKernel_seqPt,
      derivWithin_oscKernel_seqPt]
    rw [pow_succ']

/-- `shiftSucc` on `ShiftNat` satisfies the parameterized interpolative Berinde derivative
contraction inequality with kernel `oscKernel` and parameters `λ = 1 / 2`, `α = 1 / 2`. -/
theorem isInterpolativeBerindeDerivativeWith_shiftSucc_oscKernel :
    IsInterpolativeBerindeDerivativeWith oscKernel (1 / 2) (1 / 2) shiftSucc := by
  rw [isInterpolativeBerindeDerivativeWith_iff]
  refine ⟨isDerivativeKernel_oscKernel, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun x y _ _ ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self, derivWithin_oscKernel_zero]
    rw [Real.zero_rpow (by norm_num)]
    simp only [mul_zero, zero_mul, le_refl]
  · have hval : x.val ≠ y.val := fun h ↦ hxy (ShiftNat.ext h)
    have hsval : (shiftSucc x).val ≠ (shiftSucc y).val := by
      simp only [shiftSucc_apply]
      omega
    have hxval : x.val ≠ (shiftSucc x).val := by
      simp only [shiftSucc_apply]
      omega
    rw [dist_shiftNat, dist_shiftNat, dist_shiftNat,
      shiftDistFun_of_ne hsval, shiftDistFun_of_ne hval, shiftDistFun_of_ne hxval]
    simp only [shiftSucc_apply]
    have hmax1 : max (x.val + 1) (y.val + 1) = max x.val y.val + 1 := by omega
    have hmax2 : max x.val (x.val + 1) = x.val + 1 := by omega
    rw [hmax1, hmax2, ← seqPt_apply, ← seqPt_apply, ← seqPt_apply,
      derivWithin_oscKernel_seqPt, derivWithin_oscKernel_seqPt, derivWithin_oscKernel_seqPt]
    have hle : max x.val y.val ≥ x.val := le_max_left _ _
    have hpow_le : (1 / 4 : ℝ) ^ (max x.val y.val) ≤ (1 / 4 : ℝ) ^ x.val :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have hge_half : (1 / 4 : ℝ) ^ (max x.val y.val + 1) ≤ (1 / 4 : ℝ) ^ (x.val + 1) := by
      calc (1 / 4 : ℝ) ^ (max x.val y.val + 1)
          = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (max x.val y.val) := by ring
        _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ x.val := by linarith
        _ = (1 / 4 : ℝ) ^ (x.val + 1) := by ring
    have ha : (0 : ℝ) < (1 / 4 : ℝ) ^ (max x.val y.val) := by positivity
    have hexp : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hexp]
    have hsqrt_le : ((1 / 4 : ℝ) ^ (max x.val y.val + 1)) ^ (1 / 2 : ℝ) ≤
        ((1 / 4 : ℝ) ^ (x.val + 1)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hge_half (by norm_num)
    have hsqrt_eq : ((1 / 4 : ℝ) ^ (max x.val y.val)) ^ (1 / 2 : ℝ) *
        ((1 / 4 : ℝ) ^ (max x.val y.val + 1)) ^ (1 / 2 : ℝ) =
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (max x.val y.val) := by
      rw [← Real.mul_rpow ha.le (by positivity)]
      have hsq : (1 / 4 : ℝ) ^ (max x.val y.val) * (1 / 4 : ℝ) ^ (max x.val y.val + 1) =
          ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (max x.val y.val)) ^ 2 := by ring
      rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    calc (1 / 4 : ℝ) ^ (max x.val y.val + 1)
        = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (max x.val y.val) := by ring
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (max x.val y.val)) := by ring
      _ = (1 / 2 : ℝ) * (((1 / 4 : ℝ) ^ (max x.val y.val)) ^ (1 / 2 : ℝ) *
            ((1 / 4 : ℝ) ^ (max x.val y.val + 1)) ^ (1 / 2 : ℝ)) := by rw [hsqrt_eq]
      _ ≤ (1 / 2 : ℝ) * (((1 / 4 : ℝ) ^ (max x.val y.val)) ^ (1 / 2 : ℝ) *
            ((1 / 4 : ℝ) ^ (x.val + 1)) ^ (1 / 2 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (max x.val y.val)) ^ (1 / 2 : ℝ) *
            ((1 / 4 : ℝ) ^ (x.val + 1)) ^ (1 / 2 : ℝ) := by ring

/-- `shiftSucc` on `ShiftNat` is an interpolative Berinde weak operator of the derivative type
with kernel `oscKernel`. -/
theorem isInterpolativeBerindeDerivative_shiftSucc_oscKernel :
    IsInterpolativeBerindeDerivative oscKernel shiftSucc := by
  rw [isInterpolativeBerindeDerivative_iff]
  exact ⟨1 / 2, 1 / 2, isInterpolativeBerindeDerivativeWith_shiftSucc_oscKernel⟩

/-- Disproof of fixed-point existence for derivative contractions without continuity of `φ'`:
`(ShiftNat, oscKernel, shiftSucc)` satisfies completeness, nonemptiness, `d`-boundedness,
`IsDerivativeKernel oscKernel`, and `IsDerivativeContraction oscKernel shiftSucc`, yet `shiftSucc`
has no fixed point. -/
theorem not_thm_1_5_literal :
    ¬ (∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] [BoundedSpace X]
        (φ : ℝ → ℝ) (T : X → X),
        IsDerivativeKernel φ → IsDerivativeContraction φ T → ∃ z : X, IsFixedPt T z) := by
  intro h
  obtain ⟨z, hz⟩ := h ShiftNat oscKernel shiftSucc
    isDerivativeKernel_oscKernel isDerivativeContraction_shiftSucc_oscKernel
  exact not_isFixedPt_shiftSucc z hz

/-- Formal disproof of fixed-point existence for interpolative Berinde weak operators of the
derivative type under all standing and local hypotheses (`MetricSpace`, `CompleteSpace`,
`Nonempty`, `BoundedSpace`, `IsDerivativeKernel`, `IsInterpolativeBerindeDerivative`):
`(ShiftNat, oscKernel, shiftSucc)` satisfies every hypothesis while having no fixed point. -/
theorem not_thm_2_3_existence :
    ¬ (∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X] [BoundedSpace X]
        (φ : ℝ → ℝ) (T : X → X),
        IsDerivativeKernel φ → IsInterpolativeBerindeDerivative φ T →
          ∃ z : X, IsFixedPt T z) := by
  intro h
  obtain ⟨z, hz⟩ := h ShiftNat oscKernel shiftSucc
    isDerivativeKernel_oscKernel isInterpolativeBerindeDerivative_shiftSucc_oscKernel
  exact not_isFixedPt_shiftSucc z hz

/-- Formal disproof of the literal statement of Theorem 2.3 (without completeness or nonemptiness
hypotheses): `(ShiftNat, oscKernel, shiftSucc)` satisfies `MetricSpace`, `BoundedSpace`,
`IsDerivativeKernel`, and `IsInterpolativeBerindeDerivative`, yet `shiftSucc` has no fixed point. -/
theorem not_thm_2_3_literal :
    ¬ (∀ (X : Type) [MetricSpace X] [BoundedSpace X] (φ : ℝ → ℝ) (T : X → X),
        IsDerivativeKernel φ → IsInterpolativeBerindeDerivative φ T →
          ∃ z : X, IsFixedPt T z) := by
  intro h
  obtain ⟨z, hz⟩ := h ShiftNat oscKernel shiftSucc
    isDerivativeKernel_oscKernel isInterpolativeBerindeDerivative_shiftSucc_oscKernel
  exact not_isFixedPt_shiftSucc z hz

end Papers.arxiv_2604_14157
