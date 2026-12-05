module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadok Jerad, "Fast Adaptive Tensor Methods
   Under Local Smoothness", arXiv:2606.30225 (v1), https://arxiv.org/abs/2606.30225v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_30225.Basic

import PaperLib.Optimization.HighOrder.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity

/-!
# Active-Run Spline Counterexample to the Product-Logarithm Complexity Bound

Constructs a separable $C^6$ piecewise-polynomial spline objective on `EuclideanSpace ℝ (Fin 4)`
together with an explicit four-step accepted `AR6-LS` trajectory at tolerance $\varepsilon = 1$,
proved strictly under standard Lean axioms, showing that all standing hypotheses of the general
nonconvex successful-iteration theorem hold while the product-logarithm formula valid for
$\varepsilon \le e^{-2}$ is strictly exceeded.

## Main declarations

- `counterexample_nonconvex_succFinset_without_exp_neg_two`: existence of a four-step `AR6-LS`
  execution on `EuclideanSpace ℝ (Fin 4)` satisfying `IsARpLSParameterSetting`, `ContDiff ℝ 6`,
  `HasLocalSmoothIteratedFDeriv`, global lower boundedness, `HasLowerBoundedDirectionalTensors`,
  `σMin ≤ σ 0`, `IsARpLSRunUpTo`, and `ε ≤ ‖gradient f (x i)‖` along the active trajectory, while
  refuting the product-logarithm bound when `ε ≤ Real.exp (-2)` is omitted.

## Source correspondence

`document.tex` (`arXiv:2606.30225v1`, Section 3.1):
- `\label{assum1}`–`\label{assum4}`: verified for the separable $C^6$ spline objective with
  $p = 6$, $L_0 = 25200$, $L_1 = 0$, and $f_{\mathrm{low}} = -17 / 1000$.
- `\label{ARp-LS}`, `\label{minimizmodel}`–`\label{sigmakupdate}`: four-step accepted `AR6-LS`
  run (`k = 3`, `(succFinset x s 3).card = 4`) at $\varepsilon = 1$.
- `\label{Skgboundexpr}`, `\label{complexs}` (Lemma 3.4 and Theorem 3.1): counterexample to
  substituting $\log(\kappa_{\mathrm{up}}) |\log \varepsilon|$ for
  $\log(\kappa_{\mathrm{up}} / \varepsilon)$ without $\varepsilon \le e^{-2}$.

## Formalization Notes

In `\label{complexs}`, substituting `\label{Skgboundexpr}` replaces
$\log(\kappa_{\mathrm{up}} / \varepsilon)$ by $\log(\kappa_{\mathrm{up}}) |\log \varepsilon|$,
which vanishes at $\varepsilon = 1 \in (0, 1]$ and reduces the literal right-hand side below $3.78$
on a trajectory with $|\mathcal{S}_3| = 4$ accepted steps (`NonconvexAnalysis.lean` proves both the
unconditional bound `card_succFinset_le` and the $\varepsilon \le e^{-2}$ specialization
`card_succFinset_le_of_le_exp_neg_two`). See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology Optimization
open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_30225

section SplineBuildingBlocks

private noncomputable def rpowNat (n : ℕ) (u : ℝ) : ℝ := (max 0 u) ^ n
private noncomputable def rpow7 (u : ℝ) : ℝ := rpowNat 7 u
private noncomputable def atomSpline (a u : ℝ) : ℝ := -rpow7 u + 2 * rpow7 (u - a) - rpow7 (u - 1)
private noncomputable def polyBump (u : ℝ) : ℝ := 20000 * u ^ 2 * (1 - u) ^ 2
private noncomputable def compBump (c a u : ℝ) : ℝ := polyBump u + c * atomSpline a u
private noncomputable def baseCubic (u : ℝ) : ℝ :=
  -u + (821 / 500 : ℝ) * u ^ 2 - (339 / 500 : ℝ) * u ^ 3
private noncomputable def combSpline (lam c a u : ℝ) : ℝ := lam * baseCubic u + compBump c a u
private noncomputable def f0 (u : ℝ) : ℝ := combSpline 1 5 (3 / 32) u
private noncomputable def f1 (u : ℝ) : ℝ := combSpline 0 (69 / 25) (1545 / 16384) u
private noncomputable def f2 (u : ℝ) : ℝ := combSpline 0 (1377 / 1000) (1545 / 16384) u
private noncomputable def nonconvexSplineObj (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  f0 (z 0) + f1 (z 1) + f2 (z 2)

private lemma hasDerivAt_rpowNat {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    HasDerivAt (rpowNat (n + 1)) ((n + 1 : ℝ) * rpowNat n u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : rpowNat (n + 1) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with x hx; simp [rpowNat, max_eq_left hx.le]
    rw [show (n + 1 : ℝ) * rpowNat n u = 0 by
      simp [rpowNat, max_eq_left hu.le, zero_pow (Nat.ne_of_gt hn)]]
    exact heq.hasDerivAt_iff.mpr (hasDerivAt_const u 0)
  · have hleft : HasDerivWithinAt (rpowNat (n + 1)) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun x hx ↦ by simp [rpowNat, max_eq_left hx]) (by simp [rpowNat])
    have hright : HasDerivWithinAt (rpowNat (n + 1)) 0 (Ici 0) 0 := by
      have hp := (hasDerivAt_pow (n + 1) (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      simp only [Nat.add_sub_cancel, zero_pow (Nat.ne_of_gt hn), mul_zero] at hp
      exact hp.congr (fun x hx ↦ by simp [rpowNat, max_eq_right hx]) (by simp [rpowNat])
    have hunion := hleft.union hright; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    rwa [show (n + 1 : ℝ) * rpowNat n 0 = 0 by simp [rpowNat, zero_pow (Nat.ne_of_gt hn)]]
  · have heq : rpowNat (n + 1) =ᶠ[𝓝 u] fun x ↦ x ^ (n + 1) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx; simp [rpowNat, max_eq_right hx.le]
    rw [show (n + 1 : ℝ) * rpowNat n u = ((n + 1 : ℕ) : ℝ) * u ^ n by
      simp [rpowNat, max_eq_right hu.le]]
    exact heq.hasDerivAt_iff.mpr (hasDerivAt_pow (n + 1) u)

private lemma iteratedDeriv_rpow7 {k : ℕ} (hk : k ≤ 6) :
    iteratedDeriv k rpow7 = fun u ↦ (Nat.descFactorial 7 k : ℝ) * rpowNat (7 - k) u := by
  induction k with
  | zero => ext u; simp [rpow7]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hk)]; ext u
    have hsub : 7 - m = (6 - m) + 1 := by omega
    have hd : HasDerivAt (fun x ↦ (Nat.descFactorial 7 m : ℝ) * rpowNat (7 - m) x)
        ((Nat.descFactorial 7 m : ℝ) * (((6 - m : ℕ) + 1 : ℝ) * rpowNat (6 - m) u)) u := by
      rw [hsub]; exact (hasDerivAt_rpowNat (by omega) u).const_mul _
    rw [hd.deriv, show 7 - (m + 1) = 6 - m by omega, Nat.descFactorial_succ, Nat.cast_mul,
      show ((7 - m : ℕ) : ℝ) = ((6 - m : ℕ) : ℝ) + 1 by exact_mod_cast hsub]; ring

private lemma contDiff_rpow7 : ContDiff ℝ (6 : ℕ) rpow7 := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm ↦ ?_, fun m hm u ↦ ?_⟩
  · rw [iteratedDeriv_rpow7 hm]
    exact continuous_const.mul ((continuous_const.max continuous_id).pow (7 - m))
  · rw [iteratedDeriv_rpow7 hm.le, show 7 - m = (6 - m) + 1 by omega]
    exact ((hasDerivAt_rpowNat (by omega) u).const_mul _).differentiableAt

private lemma contDiff_combSpline (lam c a : ℝ) : ContDiff ℝ (6 : ℕ) (combSpline lam c a) := by
  have hatom : ContDiff ℝ (6 : ℕ) (atomSpline a) :=
    (contDiff_rpow7.neg.add
      (contDiff_const.mul (contDiff_rpow7.comp (contDiff_id.sub contDiff_const)))).sub
      (contDiff_rpow7.comp (contDiff_id.sub contDiff_const))
  exact (contDiff_const.mul (show ContDiff ℝ (6 : ℕ) baseCubic by unfold baseCubic; fun_prop)).add
    ((show ContDiff ℝ (6 : ℕ) polyBump by unfold polyBump; fun_prop).add
      (contDiff_const.mul hatom))

private lemma iteratedDeriv_atomSpline (a : ℝ) {k : ℕ} (hk : k ≤ 6) (u : ℝ) :
    iteratedDeriv k (atomSpline a) u = (Nat.descFactorial 7 k : ℝ) *
      (-rpowNat (7 - k) u + 2 * rpowNat (7 - k) (u - a) - rpowNat (7 - k) (u - 1)) := by
  have h0 : ContDiffAt ℝ k rpow7 u := (contDiff_rpow7.of_le (by exact_mod_cast hk)).contDiffAt
  have hs : ∀ b : ℝ, ContDiffAt ℝ k (fun x ↦ rpow7 (x - b)) u := fun b ↦
    ((contDiff_rpow7.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast hk)).contDiffAt
  rw [show atomSpline a = (fun x ↦ -rpow7 x + 2 * rpow7 (x - a)) - fun x ↦ rpow7 (x - 1) from rfl,
    iteratedDeriv_sub (h0.neg.add (contDiffAt_const.mul (hs a))) (hs 1),
    show (fun x ↦ -rpow7 x + 2 * rpow7 (x - a)) = (fun x ↦ -rpow7 x) + fun x ↦ 2 * rpow7 (x - a)
      from rfl, iteratedDeriv_add h0.neg (contDiffAt_const.mul (hs a)), iteratedDeriv_fun_neg,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const,
    iteratedDeriv_comp_sub_const, iteratedDeriv_rpow7 hk]; ring

private lemma iteratedDeriv_polyBump {k : ℕ} (u : ℝ) :
    iteratedDeriv k polyBump u = 20000 * ((Nat.descFactorial 2 k : ℝ) * u ^ (2 - k)) -
      40000 * ((Nat.descFactorial 3 k : ℝ) * u ^ (3 - k)) +
      20000 * ((Nat.descFactorial 4 k : ℝ) * u ^ (4 - k)) := by
  have hp : polyBump = (fun x ↦ 20000 * x ^ 2 - 40000 * x ^ 3) + fun x ↦ 20000 * x ^ 4 := by
    ext x; unfold polyBump; simp only [Pi.add_apply]; ring
  have hd : ∀ (c : ℝ) (d : ℕ), ContDiffAt ℝ k (fun x : ℝ ↦ c * x ^ d) u := fun _ _ ↦ by fun_prop
  rw [hp, iteratedDeriv_add ((hd 20000 2).sub (hd 40000 3)) (hd 20000 4),
    show (fun x : ℝ ↦ 20000 * x ^ 2 - 40000 * x ^ 3) =
      (fun x ↦ 20000 * x ^ 2) - fun x ↦ 40000 * x ^ 3 from rfl,
    iteratedDeriv_sub (hd 20000 2) (hd 40000 3), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_pow, iteratedDeriv_pow, iteratedDeriv_pow]

private lemma iteratedDeriv_baseCubic {k : ℕ} (u : ℝ) :
    iteratedDeriv k baseCubic u = -(if k = 0 then u else if k = 1 then 1 else 0) +
      (821 / 500 : ℝ) * ((Nat.descFactorial 2 k : ℝ) * u ^ (2 - k)) -
      (339 / 500 : ℝ) * ((Nat.descFactorial 3 k : ℝ) * u ^ (3 - k)) := by
  have hd1 : ContDiffAt ℝ k (fun x : ℝ ↦ -x) u := contDiffAt_id.neg
  have hd2 : ContDiffAt ℝ k (fun x : ℝ ↦ (821 / 500 : ℝ) * x ^ 2) u := by fun_prop
  have hd3 : ContDiffAt ℝ k (fun x : ℝ ↦ (339 / 500 : ℝ) * x ^ 3) u := by fun_prop
  rw [show baseCubic = (fun x ↦ -x + (821 / 500 : ℝ) * x ^ 2) - fun x ↦ (339 / 500 : ℝ) * x ^ 3
      from rfl, iteratedDeriv_sub (hd1.add hd2) hd3,
    show (fun x ↦ -x + (821 / 500 : ℝ) * x ^ 2) = (fun x ↦ -x) + fun x ↦ (821 / 500 : ℝ) * x ^ 2
      from rfl, iteratedDeriv_add hd1 hd2, iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_pow, iteratedDeriv_pow,
    show iteratedDeriv k (fun x : ℝ ↦ x) u = if k = 0 then u else if k = 1 then 1 else 0 from
      iteratedDeriv_id]

private lemma iteratedDeriv_combSpline (lam c a : ℝ) {k : ℕ} (hk : k ≤ 6) (u : ℝ) :
    iteratedDeriv k (combSpline lam c a) u = lam * iteratedDeriv k baseCubic u +
      (iteratedDeriv k polyBump u + c * iteratedDeriv k (atomSpline a) u) := by
  have hb : ContDiffAt ℝ k baseCubic u :=
    ((by unfold baseCubic; fun_prop : ContDiff ℝ (6 : ℕ) baseCubic).of_le
      (by exact_mod_cast hk)).contDiffAt
  have hp : ContDiffAt ℝ k polyBump u :=
    ((by unfold polyBump; fun_prop : ContDiff ℝ (6 : ℕ) polyBump).of_le
      (by exact_mod_cast hk)).contDiffAt
  have ha : ContDiffAt ℝ k (atomSpline a) u :=
    ((((contDiff_rpow7.neg.add
      (contDiff_const.mul (contDiff_rpow7.comp (contDiff_id.sub contDiff_const)))).sub
      (contDiff_rpow7.comp (contDiff_id.sub contDiff_const))).of_le
      (by exact_mod_cast hk))).contDiffAt
  rw [show combSpline lam c a = (fun x ↦ lam * baseCubic x) +
      fun x ↦ polyBump x + c * atomSpline a x from rfl,
    iteratedDeriv_add (contDiffAt_const.mul hb) (hp.add (contDiffAt_const.mul ha)),
    show (fun x ↦ polyBump x + c * atomSpline a x) = polyBump + fun x ↦ c * atomSpline a x from rfl,
    iteratedDeriv_add hp (contDiffAt_const.mul ha),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private lemma iteratedDeriv_compBump (c a : ℝ) {k : ℕ} (hk : k ≤ 6) (u : ℝ) :
    iteratedDeriv k (compBump c a) u =
      iteratedDeriv k polyBump u + c * iteratedDeriv k (atomSpline a) u := by
  have h := iteratedDeriv_combSpline 0 c a hk u
  rw [show combSpline 0 c a = compBump c a by ext x; unfold combSpline; ring,
    zero_mul, zero_add] at h
  exact h

private lemma atomSixAux_lipschitz {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u v : ℝ) :
    |(-max 0 u + 2 * max 0 (u - a) - max 0 (u - 1)) -
      (-max 0 v + 2 * max 0 (v - a) - max 0 (v - 1))| ≤ |u - v| := by
  let g : ℝ → ℝ := fun x ↦ -max 0 x + 2 * max 0 (x - a) - max 0 (x - 1)
  have h1 : ∀ x, g x + x = min 0 x + max 0 (x - a) + min (1 - a) (max 0 (x - a)) := fun x ↦ by
    dsimp [g]; rcases le_or_gt x 0 with hx0 | hx0
    · simp [max_eq_left hx0, min_eq_right hx0, max_eq_left (by linarith : x - a ≤ 0),
        max_eq_left (by linarith : x - 1 ≤ 0), min_eq_right (by linarith : (0 : ℝ) ≤ 1 - a)]
    · rcases le_or_gt x a with hxa | hxa
      · simp [max_eq_right hx0.le, min_eq_left hx0.le, max_eq_left (by linarith : x - a ≤ 0),
          max_eq_left (by linarith : x - 1 ≤ 0), min_eq_right (by linarith : (0 : ℝ) ≤ 1 - a)]
      · rcases le_or_gt x 1 with hx1 | hx1
        · simp [max_eq_right hx0.le, min_eq_left hx0.le, max_eq_right (by linarith : 0 ≤ x - a),
            max_eq_left (by linarith : x - 1 ≤ 0), min_eq_right (by linarith : x - a ≤ 1 - a)]; ring
        · simp [max_eq_right hx0.le, min_eq_left hx0.le, max_eq_right (by linarith : 0 ≤ x - a),
            max_eq_right (by linarith : 0 ≤ x - 1), min_eq_left (by linarith : 1 - a ≤ x - a)]; ring
  have h2 : ∀ x, x - g x = min a x + min a (max 0 x) + max 0 (x - 1) := fun x ↦ by
    dsimp [g]; rcases le_or_gt x 0 with hx0 | hx0
    · simp [max_eq_left hx0, min_eq_right (by linarith : x ≤ a), min_eq_right ha0,
        max_eq_left (by linarith : x - a ≤ 0), max_eq_left (by linarith : x - 1 ≤ 0)]
    · rcases le_or_gt x a with hxa | hxa
      · simp [max_eq_right hx0.le, min_eq_right hxa, max_eq_left (by linarith : x - a ≤ 0),
          max_eq_left (by linarith : x - 1 ≤ 0)]
      · rcases le_or_gt x 1 with hx1 | hx1
        · simp [max_eq_right hx0.le, min_eq_left hxa.le, max_eq_right (by linarith : 0 ≤ x - a),
            max_eq_left (by linarith : x - 1 ≤ 0)]; ring
        · simp [max_eq_right hx0.le, min_eq_left hxa.le, max_eq_right (by linarith : 0 ≤ x - a),
            max_eq_right (by linarith : 0 ≤ x - 1)]; ring
  have hma : Monotone fun x : ℝ ↦ max 0 (x - a) :=
    monotone_const.max (fun _ _ hxy ↦ sub_le_sub_right hxy a)
  have hm1 : Monotone fun x ↦ g x + x := by
    simp only [h1]; exact ((monotone_const.min monotone_id).add hma).add (monotone_const.min hma)
  have hm2 : Monotone fun x ↦ x - g x := by
    simp only [h2]; exact ((monotone_const.min monotone_id).add
      (monotone_const.min (monotone_const.max monotone_id))).add
      (monotone_const.max (fun _ _ hxy ↦ sub_le_sub_right hxy 1))
  change |g u - g v| ≤ |u - v|
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), abs_le]
    exact ⟨by linarith [hm2 huv], by linarith [hm1 huv]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_le]
    exact ⟨by linarith [hm1 hvu], by linarith [hm2 hvu]⟩

private lemma lipschitz_iteratedDeriv_six_comb {lam c a : ℝ}
    (hc0 : 0 ≤ c) (hc5 : c ≤ 5) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u v : ℝ) :
    |iteratedDeriv 6 (combSpline lam c a) u - iteratedDeriv 6 (combSpline lam c a) v| ≤
      25200 * |u - v| := by
  have hval : ∀ x : ℝ, iteratedDeriv 6 (combSpline lam c a) x =
      (5040 * c) * (-max 0 x + 2 * max 0 (x - a) - max 0 (x - 1)) := fun x ↦ by
    rw [iteratedDeriv_combSpline lam c a le_rfl x, iteratedDeriv_baseCubic,
      iteratedDeriv_polyBump, iteratedDeriv_atomSpline a le_rfl x]; unfold rpowNat; norm_num; ring
  rw [hval u, hval v, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (atomSixAux_lipschitz ha0 ha1 u v) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end SplineBuildingBlocks

section SeparableCalculus

private noncomputable def mkVec4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![a, b, c, d]

@[simp] private lemma mkVec4_zero (a b c d : ℝ) : mkVec4 a b c d 0 = a := rfl
@[simp] private lemma mkVec4_one (a b c d : ℝ) : mkVec4 a b c d 1 = b := rfl
@[simp] private lemma mkVec4_two (a b c d : ℝ) : mkVec4 a b c d 2 = c := rfl
@[simp] private lemma mkVec4_three (a b c d : ℝ) : mkVec4 a b c d 3 = d := rfl

private lemma mkVec4_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    mkVec4 a₁ b₁ c₁ d₁ + mkVec4 a₂ b₂ c₂ d₂ =
      mkVec4 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i; fin_cases i <;> simp [mkVec4]

private lemma norm_sq_euclid4 (z : EuclideanSpace ℝ (Fin 4)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm4 (z : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma norm_mkVec4_le_sum (a b c d : ℝ) : ‖mkVec4 a b c d‖ ≤ |a| + |b| + |c| + |d| := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_sq_euclid4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
    ← sq_abs a, ← sq_abs b, ← sq_abs c, ← sq_abs d]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]

private lemma gradient_sep3 {g0 g1 g2 : ℝ → ℝ} {d0 d1 d2 : ℝ} {z : EuclideanSpace ℝ (Fin 4)}
    (h0 : HasDerivAt g0 d0 (z 0)) (h1 : HasDerivAt g1 d1 (z 1)) (h2 : HasDerivAt g2 d2 (z 2)) :
    gradient (fun w : EuclideanSpace ℝ (Fin 4) ↦ g0 (w 0) + g1 (w 1) + g2 (w 2)) z =
      mkVec4 d0 d1 d2 0 := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
  have hd : ∀ (i : Fin 4) {g : ℝ → ℝ} {d : ℝ}, HasDerivAt g d (z i) →
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ g (w i))
        (d • EuclideanSpace.proj (𝕜 := ℝ) i) z := fun i _ _ hg ↦ by
    convert hg.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt using 1; ext u; simp
  refine (((hd 0 h0).add (hd 1 h1)).add (hd 2 h2)).congr_fderiv ?_; ext u
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_four]; simp [mkVec4]; ring

private lemma contDiff_nonconvexSplineObj : ContDiff ℝ (6 : ℕ) nonconvexSplineObj :=
  (((contDiff_combSpline 1 5 (3 / 32)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).add
    ((contDiff_combSpline 0 (69 / 25) (1545 / 16384)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)).add
    ((contDiff_combSpline 0 (1377 / 1000) (1545 / 16384)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)

private lemma gradient_nonconvexSplineObj (z : EuclideanSpace ℝ (Fin 4)) :
    gradient nonconvexSplineObj z =
      mkVec4 (deriv f0 (z 0)) (deriv f1 (z 1)) (deriv f2 (z 2)) 0 :=
  gradient_sep3
    (((contDiff_combSpline 1 5 (3 / 32)).differentiable (by decide)) (z 0)).hasDerivAt
    (((contDiff_combSpline 0 (69 / 25) (1545 / 16384)).differentiable (by decide)) _).hasDerivAt
    (((contDiff_combSpline 0 (1377 / 1000) (1545 / 16384)).differentiable (by decide)) _).hasDerivAt

private lemma iteratedFDeriv_nonconvexSplineObj {i : ℕ} (hi : i ≤ 6)
    (z : EuclideanSpace ℝ (Fin 4)) (m : Fin i → EuclideanSpace ℝ (Fin 4)) :
    iteratedFDeriv ℝ i nonconvexSplineObj z m =
      iteratedDeriv i f0 (z 0) * (∏ r : Fin i, m r 0) +
        iteratedDeriv i f1 (z 1) * (∏ r : Fin i, m r 1) +
        iteratedDeriv i f2 (z 2) * (∏ r : Fin i, m r 2) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  have hf0 : ContDiff ℝ (6 : ℕ) f0 := contDiff_combSpline 1 5 (3 / 32)
  have hf1 : ContDiff ℝ (6 : ℕ) f1 := contDiff_combSpline 0 (69 / 25) (1545 / 16384)
  have hf2 : ContDiff ℝ (6 : ℕ) f2 := contDiff_combSpline 0 (1377 / 1000) (1545 / 16384)
  have hc : ∀ {g : ℝ → ℝ}, ContDiff ℝ (6 : ℕ) g → ∀ j : Fin 4,
      ContDiffAt ℝ i (g ∘ EuclideanSpace.proj (𝕜 := ℝ) j) z :=
    fun hg j ↦ ((hg.comp (EuclideanSpace.proj j).contDiff).of_le (by exact_mod_cast hi)).contDiffAt
  have hsum : iteratedFDeriv ℝ i nonconvexSplineObj z = iteratedFDeriv ℝ i (f0 ∘ p0) z +
      iteratedFDeriv ℝ i (f1 ∘ p1) z + iteratedFDeriv ℝ i (f2 ∘ p2) z := by
    change iteratedFDeriv ℝ i (fun w ↦ (f0 ∘ p0) w + (f1 ∘ p1) w + (f2 ∘ p2) w) z = _
    rw [fun_iteratedFDeriv_add_apply ((hc hf0 0).add (hc hf1 1)) (hc hf2 2),
      fun_iteratedFDeriv_add_apply (hc hf0 0) (hc hf1 1)]
  rw [hsum, add_apply, add_apply, p0.iteratedFDeriv_comp_right hf0 z (by exact_mod_cast hi),
    p1.iteratedFDeriv_comp_right hf1 z (by exact_mod_cast hi),
    p2.iteratedFDeriv_comp_right hf2 z (by exact_mod_cast hi)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, mul_comm]; rfl

private lemma iteratedDirectionalDeriv_nonconvexSplineObj {i : ℕ} (hi : i ≤ 6)
    (z s : EuclideanSpace ℝ (Fin 4)) :
    iteratedDirectionalDeriv nonconvexSplineObj i z s = iteratedDeriv i f0 (z 0) * (s 0) ^ i +
      iteratedDeriv i f1 (z 1) * (s 1) ^ i + iteratedDeriv i f2 (z 2) * (s 2) ^ i := by
  rw [iteratedDirectionalDeriv_def, iteratedFDeriv_nonconvexSplineObj hi z (fun _ ↦ s)]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private noncomputable def tay1d (g : ℝ → ℝ) (u h : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 7, (1 / (i.factorial : ℝ)) * iteratedDeriv i g u * h ^ i
private noncomputable def dtay1d (g : ℝ → ℝ) (u h : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 6, (1 / (i.factorial : ℝ)) * iteratedDeriv (i + 1) g u * h ^ i

private lemma hasDerivAt_tay1d (g : ℝ → ℝ) (u h : ℝ) : HasDerivAt (tay1d g u) (dtay1d g u h) h := by
  have hfn : tay1d g u = fun t : ℝ ↦ iteratedDeriv 0 g u + ∑ i ∈ Finset.range 6,
      (1 / ((i + 1).factorial : ℝ)) * iteratedDeriv (i + 1) g u * t ^ (i + 1) := by
    ext t; unfold tay1d; rw [Finset.sum_range_succ' _ 6]; simp [add_comm]
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i ∈ Finset.range 6,
      (1 / ((i + 1).factorial : ℝ)) * iteratedDeriv (i + 1) g u * t ^ (i + 1))
      (dtay1d g u h) h := by
    unfold dtay1d; refine HasDerivAt.fun_sum fun i _ ↦ ?_
    convert (hasDerivAt_pow (i + 1) h).const_mul
      ((1 / ((i + 1).factorial : ℝ)) * iteratedDeriv (i + 1) g u) using 1
    rw [Nat.factorial_succ]; push_cast
    have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hi1]
  rw [hfn]; simpa using hsum.const_add (iteratedDeriv 0 g u)

private lemma taylorModel_nonconvexSplineObj (z s : EuclideanSpace ℝ (Fin 4)) :
    taylorModel nonconvexSplineObj 6 z s =
      tay1d f0 (z 0) (s 0) + tay1d f1 (z 1) (s 1) + tay1d f2 (z 2) (s 2) := by
  rw [taylorModel_eq_sum_range, Finset.sum_congr rfl fun i hi ↦ by
    rw [iteratedDirectionalDeriv_nonconvexSplineObj (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
      mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; rfl

private lemma gradient_taylorModel_nonconvexSplineObj (z s : EuclideanSpace ℝ (Fin 4)) :
    gradient (taylorModel nonconvexSplineObj 6 z) s =
      mkVec4 (dtay1d f0 (z 0) (s 0)) (dtay1d f1 (z 1) (s 1)) (dtay1d f2 (z 2) (s 2)) 0 := by
  rw [show taylorModel nonconvexSplineObj 6 z =
      fun w ↦ tay1d f0 (z 0) (w 0) + tay1d f1 (z 1) (w 1) + tay1d f2 (z 2) (w 2) from
    funext (taylorModel_nonconvexSplineObj z)]
  exact gradient_sep3 (hasDerivAt_tay1d f0 (z 0) (s 0)) (hasDerivAt_tay1d f1 (z 1) (s 1))
    (hasDerivAt_tay1d f2 (z 2) (s 2))

end SeparableCalculus

section SmoothnessAndGlobalBounds

private lemma hasLocalSmoothIteratedFDeriv_nonconvexSplineObj :
    HasLocalSmoothIteratedFDeriv nonconvexSplineObj 6 25200 0 (10 ^ 20) := by
  rw [hasLocalSmoothIteratedFDeriv_iff]; refine ⟨by norm_num, le_rfl, by norm_num, fun x y _ ↦ ?_⟩
  rw [zero_mul, add_zero]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  change |iteratedFDeriv ℝ 6 nonconvexSplineObj x m - iteratedFDeriv ℝ 6 nonconvexSplineObj y m| ≤ _
  rw [iteratedFDeriv_nonconvexSplineObj le_rfl x m, iteratedFDeriv_nonconvexSplineObj le_rfl y m]
  have hc : ∀ {lam c a : ℝ}, 0 ≤ c → c ≤ 5 → 0 ≤ a → a ≤ 1 → ∀ j : Fin 4,
      |iteratedDeriv 6 (combSpline lam c a) (x j) -
        iteratedDeriv 6 (combSpline lam c a) (y j)| ≤ 25200 * ‖x - y‖ := fun hc0 hc5 ha0 ha1 j ↦
    (lipschitz_iteratedDeriv_six_comb hc0 hc5 ha0 ha1 _ _).trans
      (mul_le_mul_of_nonneg_left (abs_coord_le_norm4 (x - y) j) (by norm_num))
  have hc0 := hc (lam := 1) (c := 5) (a := 3 / 32) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0
  have hc1 := hc (lam := 0) (c := 69 / 25) (a := 1545 / 16384) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1
  have hc2 := hc (lam := 0) (c := 1377 / 1000) (a := 1545 / 16384) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2
  let P : Fin 4 → ℝ := fun j ↦ ∏ r : Fin 6, |m r j|
  have hp : ∀ j, 0 ≤ P j := fun j ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  have htri : |(iteratedDeriv 6 f0 (x 0) * ∏ r : Fin 6, m r 0 +
        iteratedDeriv 6 f1 (x 1) * ∏ r : Fin 6, m r 1 +
        iteratedDeriv 6 f2 (x 2) * ∏ r : Fin 6, m r 2) -
      (iteratedDeriv 6 f0 (y 0) * ∏ r : Fin 6, m r 0 +
        iteratedDeriv 6 f1 (y 1) * ∏ r : Fin 6, m r 1 +
        iteratedDeriv 6 f2 (y 2) * ∏ r : Fin 6, m r 2)| ≤ 25200 * ‖x - y‖ * (P 0 + P 1 + P 2) := by
    have h1 := abs_add_three
      ((iteratedDeriv 6 f0 (x 0) - iteratedDeriv 6 f0 (y 0)) * ∏ r : Fin 6, m r 0)
      ((iteratedDeriv 6 f1 (x 1) - iteratedDeriv 6 f1 (y 1)) * ∏ r : Fin 6, m r 1)
      ((iteratedDeriv 6 f2 (x 2) - iteratedDeriv 6 f2 (y 2)) * ∏ r : Fin 6, m r 2)
    simp only [abs_mul, Finset.abs_prod] at h1
    rw [show (iteratedDeriv 6 f0 (x 0) * ∏ r : Fin 6, m r 0 +
        iteratedDeriv 6 f1 (x 1) * ∏ r : Fin 6, m r 1 +
        iteratedDeriv 6 f2 (x 2) * ∏ r : Fin 6, m r 2) -
      (iteratedDeriv 6 f0 (y 0) * ∏ r : Fin 6, m r 0 +
        iteratedDeriv 6 f1 (y 1) * ∏ r : Fin 6, m r 1 +
        iteratedDeriv 6 f2 (y 2) * ∏ r : Fin 6, m r 2) =
      (iteratedDeriv 6 f0 (x 0) - iteratedDeriv 6 f0 (y 0)) * ∏ r : Fin 6, m r 0 +
        (iteratedDeriv 6 f1 (x 1) - iteratedDeriv 6 f1 (y 1)) * ∏ r : Fin 6, m r 1 +
        (iteratedDeriv 6 f2 (x 2) - iteratedDeriv 6 f2 (y 2)) * ∏ r : Fin 6, m r 2 by ring]
    unfold f0 at hc0 h1; unfold f1 at hc1 h1; unfold f2 at hc2 h1
    exact h1.trans (by dsimp [P] at hp ⊢; nlinarith [mul_le_mul_of_nonneg_right hc0 (hp 0),
      mul_le_mul_of_nonneg_right hc1 (hp 1), mul_le_mul_of_nonneg_right hc2 (hp 2)])
  let tail : ℝ := ‖m 2‖ * ‖m 3‖ * ‖m 4‖ * ‖m 5‖
  have hPj : ∀ j : Fin 4, P j ≤ (|m 0 j| * |m 1 j|) * tail := fun j ↦ by
    dsimp [P, tail]; rw [Fin.prod_univ_six]
    have hm : ∀ r : Fin 6, |m r j| ≤ ‖m r‖ := fun r ↦ abs_coord_le_norm4 (m r) j
    rw [show |m 0 j| * |m 1 j| * |m 2 j| * |m 3 j| * |m 4 j| * |m 5 j| =
      (|m 0 j| * |m 1 j|) * (|m 2 j| * |m 3 j| * |m 4 j| * |m 5 j|) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul (hm 2) (hm 3) (abs_nonneg _)
      (norm_nonneg _)) (hm 4) (by positivity) (by positivity)) (hm 5) (by positivity)
      (by positivity)) (by positivity)
  have hcs : |m 0 0| * |m 1 0| + |m 0 1| * |m 1 1| + |m 0 2| * |m 1 2| ≤ ‖m 0‖ * ‖m 1‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, norm_sq_euclid4 (m 0), norm_sq_euclid4 (m 1), ← sq_abs (m 0 0),
      ← sq_abs (m 0 1), ← sq_abs (m 0 2), ← sq_abs (m 1 0), ← sq_abs (m 1 1), ← sq_abs (m 1 2)]
    nlinarith [sq_nonneg (|m 0 0| * |m 1 1| - |m 0 1| * |m 1 0|),
      sq_nonneg (|m 0 0| * |m 1 2| - |m 0 2| * |m 1 0|),
      sq_nonneg (|m 0 1| * |m 1 2| - |m 0 2| * |m 1 1|), sq_nonneg (m 0 3), sq_nonneg (m 1 3),
      sq_nonneg |m 0 0|, sq_nonneg |m 0 1|, sq_nonneg |m 0 2|,
      sq_nonneg |m 1 0|, sq_nonneg |m 1 1|, sq_nonneg |m 1 2|]
  have hPsum : P 0 + P 1 + P 2 ≤ ∏ r : Fin 6, ‖m r‖ := by
    have ht0 : 0 ≤ tail := by dsimp [tail]; positivity
    exact (add_le_add (add_le_add (hPj 0) (hPj 1)) (hPj 2)).trans (by
      rw [← add_mul, ← add_mul]; exact (mul_le_mul_of_nonneg_right hcs ht0).trans_eq
        (by dsimp [tail]; rw [Fin.prod_univ_six]; ring))
  exact htri.trans (mul_le_mul_of_nonneg_left hPsum (by positivity))

private lemma half_le_pow_of_nine_tenths {b : ℝ} (hb : (9 / 10 : ℝ) ≤ b) {k : ℕ} (hk : k ≤ 6) :
    (1 / 2 : ℝ) ≤ b ^ k :=
  (by norm_num : (1 / 2 : ℝ) ≤ (9 / 10) ^ 6).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans
      (pow_le_pow_left₀ (by norm_num) hb k))

private lemma atomSpline_ge_on_near_one {a t : ℝ} (ha1 : a ≤ 1 / 10)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 10) :
    (2 * (1 - a) ^ 7 - 1) - (14 * (1 - a) ^ 6 - 7) * t - 21 * t ^ 2 ≤ atomSpline a (1 - t) := by
  unfold atomSpline rpow7 rpowNat
  rw [max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_left (by linarith : 1 - t - 1 ≤ 0), zero_pow (by decide : 7 ≠ 0)]
  have hp1 : (1 - t) ^ 7 ≤ 1 - 7 * t + 21 * t ^ 2 := by
    have h1t : 0 ≤ 1 - t := by linarith
    have h3t : 0 ≤ 3 - t := by linarith
    linarith [show (1 - 7 * t + 21 * t ^ 2) - (1 - t) ^ 7 =
      t ^ 3 * (35 * (1 - t) + 7 * t ^ 2 * (3 - t) + t ^ 4) by ring,
      show 0 ≤ t ^ 3 * (35 * (1 - t) + 7 * t ^ 2 * (3 - t) + t ^ 4) by positivity]
  let x := 1 - a - t; let y := 1 - a
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hp2 : y ^ 7 - 7 * y ^ 6 * t ≤ x ^ 7 := by
    linarith [show x ^ 7 - (y ^ 7 - 7 * y ^ 6 * t) = t ^ 2 * (x ^ 5 + 2 * x ^ 4 * y +
        3 * x ^ 3 * y ^ 2 + 4 * x ^ 2 * y ^ 3 + 5 * x * y ^ 4 + 6 * y ^ 5) by dsimp [x, y]; ring,
      show 0 ≤ t ^ 2 * (x ^ 5 + 2 * x ^ 4 * y + 3 * x ^ 3 * y ^ 2 +
        4 * x ^ 2 * y ^ 3 + 5 * x * y ^ 4 + 6 * y ^ 5) by positivity]
  dsimp [x, y] at hp2; rw [show 1 - t - a = 1 - a - t by ring]; linarith

private lemma atomSpline_ge_at_one_add {a w : ℝ} (ha1 : a ≤ 1 / 10) (hw : 0 ≤ w) :
    atomSpline a 1 + 7 * (2 * (1 - a) ^ 6 - 1) * w ≤ atomSpline a (1 + w) := by
  let v := 1 - a
  have hv_ge : (9 / 10 : ℝ) ≤ v := by dsimp [v]; linarith
  have hp : ∀ k ≤ 6, 0 ≤ 2 * v ^ k - 1 := fun k hk ↦
    by linarith [half_le_pow_of_nine_tenths hv_ge hk]
  have hatom1 : atomSpline a 1 = -1 + 2 * v ^ 7 := by
    unfold atomSpline rpow7 rpowNat
    rw [max_eq_right zero_le_one, max_eq_right (by linarith : 0 ≤ 1 - a), sub_self, max_self,
      zero_pow (by decide : 7 ≠ 0)]; dsimp [v]; ring
  have hatomw : atomSpline a (1 + w) = -(1 + w) ^ 7 + 2 * (v + w) ^ 7 - w ^ 7 := by
    unfold atomSpline rpow7 rpowNat
    rw [max_eq_right (by linarith), max_eq_right (by linarith), add_sub_cancel_left,
      max_eq_right hw]; dsimp [v]; ring
  rw [hatom1, hatomw]
  have := hp 5 (by decide); have := hp 4 (by decide); have := hp 3 (by decide)
  have := hp 2 (by decide); have : 0 ≤ 2 * v - 1 := by simpa using hp 1 (by decide)
  linarith [show (-(1 + w) ^ 7 + 2 * (v + w) ^ 7 - w ^ 7) -
      (-1 + 2 * v ^ 7 + 7 * (2 * v ^ 6 - 1) * w) = 21 * (2 * v ^ 5 - 1) * w ^ 2 +
      35 * (2 * v ^ 4 - 1) * w ^ 3 + 35 * (2 * v ^ 3 - 1) * w ^ 4 +
      21 * (2 * v ^ 2 - 1) * w ^ 5 + 7 * (2 * v - 1) * w ^ 6 by ring,
    show 0 ≤ 21 * (2 * v ^ 5 - 1) * w ^ 2 + 35 * (2 * v ^ 4 - 1) * w ^ 3 +
      35 * (2 * v ^ 3 - 1) * w ^ 4 + 21 * (2 * v ^ 2 - 1) * w ^ 5 +
      7 * (2 * v - 1) * w ^ 6 by positivity]

private lemma compBump_ge_on_le_nine_tenths {c a u : ℝ} (hc0 : 0 ≤ c) (hc5 : c ≤ 5)
    (ha0 : 0 ≤ a) (hu : u ≤ 9 / 10) :
    0 ≤ compBump c a u ∧ (0 ≤ u → 195 * u ^ 2 ≤ compBump c a u) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · have hatom : atomSpline a u = 0 := by
      unfold atomSpline rpow7 rpowNat
      rw [max_eq_left hu0, max_eq_left (by linarith : u - a ≤ 0),
        max_eq_left (by linarith : u - 1 ≤ 0)]; norm_num
    refine ⟨by unfold compBump polyBump; rw [hatom, mul_zero, add_zero]; positivity, fun hu' ↦ ?_⟩
    have := le_antisymm hu0 hu'; subst this; unfold compBump polyBump; rw [hatom]; norm_num
  · have h5 : u ^ 5 ≤ 1 := (pow_le_pow_left₀ hu0.le (by linarith : u ≤ 1) 5).trans_eq (one_pow 5)
    have hu7 : u ^ 7 ≤ u ^ 2 := by nlinarith [sq_nonneg u, show u ^ 7 = u ^ 2 * u ^ 5 by ring]
    have hatom : -u ^ 2 ≤ atomSpline a u := by
      unfold atomSpline rpow7 rpowNat
      rw [max_eq_right hu0.le, max_eq_left (by linarith : u - 1 ≤ 0), zero_pow (by decide : 7 ≠ 0),
        sub_zero]; linarith [show 0 ≤ (max 0 (u - a)) ^ 7 by positivity]
    have hpoly : 200 * u ^ 2 ≤ polyBump u := by
      unfold polyBump
      have : (1 / 10 : ℝ) ^ 2 ≤ (1 - u) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      nlinarith [sq_nonneg u]
    have hge : 195 * u ^ 2 ≤ compBump c a u := by unfold compBump; nlinarith [sq_nonneg u]
    exact ⟨by nlinarith [sq_nonneg u], fun _ ↦ hge⟩

private lemma polyBump_near_one_ge {t : ℝ} (ht1 : t ≤ 1 / 10) :
    16200 * t ^ 2 ≤ polyBump (1 - t) := by
  unfold polyBump
  have : (9 / 10 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rw [show (1 - (1 - t)) ^ 2 = t ^ 2 by ring]; nlinarith [sq_nonneg t]

private lemma f0_ge (u : ℝ) : (-16 / 1000 : ℝ) ≤ f0 u := by
  rw [show f0 u = baseCubic u + compBump 5 (3 / 32) u by unfold f0 combSpline; ring]
  rcases le_or_gt u 0 with hu0 | hu0
  · have hb : 0 ≤ baseCubic u := by
      unfold baseCubic; nlinarith [sq_nonneg u, Odd.pow_nonpos (by decide : Odd 3) hu0]
    linarith [(compBump_ge_on_le_nine_tenths (c := 5) (a := 3 / 32) (by norm_num) (by norm_num)
      (by norm_num) (by linarith : u ≤ 9 / 10)).1]
  · rcases le_or_gt u (9 / 10) with hu9 | hu9
    · have hc := (compBump_ge_on_le_nine_tenths (c := 5) (a := 3 / 32) (by norm_num) (by norm_num)
        (by norm_num) hu9).2 hu0.le
      have hb : -u + u ^ 2 ≤ baseCubic u := by unfold baseCubic; nlinarith [sq_nonneg u]
      nlinarith [sq_nonneg (u - 1 / 392)]
    · rcases le_or_gt u 1 with hu1 | hu1
      · let t := 1 - u
        have ht0 : 0 ≤ t := by dsimp [t]; linarith
        have hatom := atomSpline_ge_on_near_one (a := 3 / 32) (by norm_num) ht0
          (show t ≤ 1 / 10 by dsimp [t]; linarith)
        have hpoly := polyBump_near_one_ge (show t ≤ 1 / 10 by dsimp [t]; linarith)
        have hbase : -18 / 500 - (1 / 4 : ℝ) * t - t ^ 2 ≤ baseCubic (1 - t) := by
          linarith [show baseCubic (1 - t) - (-18 / 500 - (1 / 4 : ℝ) * t - t ^ 2) =
            (76 / 125 : ℝ) * t ^ 2 + (339 / 500 : ℝ) * t ^ 3 by unfold baseCubic; ring,
            show 0 ≤ (76 / 125 : ℝ) * t ^ 2 + (339 / 500 : ℝ) * t ^ 3 by positivity]
        have hv7 : (50203 / 100000 : ℝ) ≤ (1 - (3 / 32 : ℝ)) ^ 7 := by norm_num
        have hv6 : (1 - (3 / 32 : ℝ)) ^ 6 ≤ (55398 / 100000 : ℝ) := by norm_num
        rw [show u = 1 - t by dsimp [t]; ring]; unfold compBump
        nlinarith [sq_nonneg (16094 * t - 2015 / 1000)]
      · let w := u - 1; have hw : 0 ≤ w := by dsimp [w]; linarith
        have hatom := atomSpline_ge_at_one_add (a := 3 / 32) (by norm_num) hw
        have hatom1 : (203 / 50000 : ℝ) ≤ atomSpline (3 / 32) 1 := by
          unfold atomSpline rpow7 rpowNat
          rw [max_eq_right zero_le_one, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 3 / 32),
            sub_self, max_self]; norm_num
        have hv6 : (5539 / 10000 : ℝ) ≤ (1 - (3 / 32 : ℝ)) ^ 6 := by norm_num
        have hrem : (-18 / 500 : ℝ) ≤ baseCubic (1 + w) + polyBump (1 + w) := by
          linarith [show baseCubic (1 + w) + polyBump (1 + w) - (-18 / 500) = (1 / 4 : ℝ) * w +
            (2499951 / 125 : ℝ) * w ^ 2 + (19999661 / 500 : ℝ) * w ^ 3 + 20000 * w ^ 4 by
            unfold baseCubic polyBump; ring, show 0 ≤ (1 / 4 : ℝ) * w +
            (2499951 / 125 : ℝ) * w ^ 2 + (19999661 / 500 : ℝ) * w ^ 3 + 20000 * w ^ 4 by
            positivity]
        rw [show u = 1 + w by dsimp [w]; ring]; unfold compBump; nlinarith

private lemma compBump_small_ge {c : ℝ} (hc0 : 0 ≤ c) (hc3 : c ≤ 3) (u : ℝ) :
    -(c * (22 / 100000)) ≤ compBump c (1545 / 16384) u := by
  rcases le_or_gt u (9 / 10) with hu9 | hu9
  · linarith [(compBump_ge_on_le_nine_tenths (c := c) (a := 1545 / 16384)
      hc0 (by linarith) (by norm_num) hu9).1]
  · rcases le_or_gt u 1 with hu1 | hu1
    · let t := 1 - u; have ht1 : t ≤ 1 / 10 := by dsimp [t]; linarith
      have hatom := atomSpline_ge_on_near_one (a := 1545 / 16384) (by norm_num)
        (by dsimp [t]; linarith) ht1
      have hpoly := polyBump_near_one_ge ht1
      have hv7 : (49991 / 100000 : ℝ) ≤ (1 - (1545 / 16384 : ℝ)) ^ 7 := by norm_num
      have hv6 : (1 - (1545 / 16384 : ℝ)) ^ 6 ≤ (55220 / 100000 : ℝ) := by norm_num
      rw [show u = 1 - t by dsimp [t]; ring]; unfold compBump
      nlinarith [sq_nonneg (16100 * t - (37 / 100 : ℝ) * c), sq_nonneg t,
        show c ^ 2 ≤ 3 * c by nlinarith]
    · let w := u - 1
      have hatom := atomSpline_ge_at_one_add (a := 1545 / 16384) (by norm_num)
        (show 0 ≤ w by dsimp [w]; linarith)
      have hatom1 : (-18 / 100000 : ℝ) ≤ atomSpline (1545 / 16384) 1 := by
        unfold atomSpline rpow7 rpowNat
        rw [max_eq_right zero_le_one, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 1545 / 16384),
          sub_self, max_self]; norm_num
      have hv6 : (1 / 2 : ℝ) ≤ (1 - (1545 / 16384 : ℝ)) ^ 6 := by norm_num
      have hp0 : 0 ≤ polyBump (1 + w) := by unfold polyBump; positivity
      rw [show u = 1 + w by dsimp [w]; ring]; unfold compBump; nlinarith

private lemma nonconvexSplineObj_ge (z : EuclideanSpace ℝ (Fin 4)) :
    (-17 / 1000 : ℝ) ≤ nonconvexSplineObj z := by
  have h1 := compBump_small_ge (c := 69 / 25) (by norm_num) (by norm_num) (z 1)
  have h2 := compBump_small_ge (c := 1377 / 1000) (by norm_num) (by norm_num) (z 2)
  unfold nonconvexSplineObj f1 f2 combSpline; linarith [f0_ge (z 0)]

private lemma deriv_compBump_pos_tail {c a w : ℝ} (hc1 : 1 ≤ c) (ha1 : a ≤ 1 / 10) (hw : 1 ≤ w) :
    33 * w ^ 5 + 80000 * w ^ 3 ≤ deriv (compBump c a) (1 + w) := by
  rw [← iteratedDeriv_one, iteratedDeriv_compBump c a (by omega) (1 + w), iteratedDeriv_polyBump,
    iteratedDeriv_atomSpline a (by omega) (1 + w)]
  let b := 1 - a
  have hb_ge : (9 / 10 : ℝ) ≤ b := by dsimp [b]; linarith
  have hp : ∀ k ≤ 6, 0 ≤ 2 * b ^ k - 1 := fun k hk ↦ by
    linarith [half_le_pow_of_nine_tenths hb_ge hk]
  unfold rpowNat
  rw [max_eq_right (by linarith : 0 ≤ 1 + w), max_eq_right (by linarith : 0 ≤ 1 + w - a),
    add_sub_cancel_left, max_eq_right (by linarith : 0 ≤ w),
    show 1 + w - a = b + w by dsimp [b]; ring]
  have := hp 6 (by decide); have := hp 5 (by decide); have := hp 4 (by decide)
  have := hp 3 (by decide); have := hp 2 (by decide)
  have hatom_d : (24 / 5 : ℝ) * w ^ 5 ≤ -(1 + w) ^ 6 + 2 * (b + w) ^ 6 - w ^ 6 := by
    have hpos : 0 ≤ (2 * b ^ 6 - 1) + 6 * (2 * b ^ 5 - 1) * w + 15 * (2 * b ^ 4 - 1) * w ^ 2 +
        20 * (2 * b ^ 3 - 1) * w ^ 3 + 15 * (2 * b ^ 2 - 1) * w ^ 4 := by positivity
    have hlin : (24 / 5 : ℝ) * w ^ 5 ≤ 6 * (2 * b - 1) * w ^ 5 :=
      mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (by positivity)
    linarith [show (-(1 + w) ^ 6 + 2 * (b + w) ^ 6 - w ^ 6) - 6 * (2 * b - 1) * w ^ 5 =
      (2 * b ^ 6 - 1) + 6 * (2 * b ^ 5 - 1) * w + 15 * (2 * b ^ 4 - 1) * w ^ 2 +
        20 * (2 * b ^ 3 - 1) * w ^ 3 + 15 * (2 * b ^ 2 - 1) * w ^ 4 by ring]
  norm_num
  have hpoly_d : 80000 * w ^ 3 ≤
      20000 * (2 * (1 + w)) - 40000 * (3 * (1 + w) ^ 2) + 20000 * (4 * (1 + w) ^ 3) := by
    nlinarith [sq_nonneg w]
  have h7w : (33 : ℝ) * w ^ 5 ≤ 7 * (-(1 + w) ^ 6 + 2 * (b + w) ^ 6 - w ^ 6) := by
    nlinarith [show 0 ≤ w ^ 5 by positivity]
  have hc_mul : 33 * w ^ 5 ≤ c * (7 * (-(1 + w) ^ 6 + 2 * (b + w) ^ 6 - w ^ 6)) :=
    h7w.trans (le_mul_of_one_le_left (by nlinarith [show 0 ≤ w ^ 5 by positivity]) hc1)
  linarith

private lemma abs_iteratedDeriv_comb_le {lam c a : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hc1 : 1 ≤ c) (hc5 : c ≤ 5) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 10)
    {i : ℕ} (hi2 : 2 ≤ i) (hi6 : i ≤ 6) (u : ℝ) :
    |iteratedDeriv i (combSpline lam c a) u| ≤
      10000000 + 100000 * |deriv (combSpline lam c a) u| := by
  have hd_base : deriv baseCubic u = -1 + (1642 / 500 : ℝ) * u - (1017 / 500 : ℝ) * u ^ 2 := by
    rw [← iteratedDeriv_one, iteratedDeriv_baseCubic]; norm_num; ring
  have hd_comb : deriv (combSpline lam c a) u =
      lam * deriv baseCubic u + deriv (compBump c a) u := by
    rw [← iteratedDeriv_one, iteratedDeriv_combSpline lam c a (by omega) u,
      ← iteratedDeriv_compBump c a (by omega) u, iteratedDeriv_one, iteratedDeriv_one]
  have hi_base : |iteratedDeriv i baseCubic u| ≤ 10 * max 1 |u| := by
    rw [iteratedDeriv_baseCubic]
    have h1 : 1 ≤ max 1 |u| := le_max_left _ _; have h2 := abs_le.mp (le_max_right 1 |u|)
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rw [abs_le]; constructor <;> linarith
    · linarith
  have hi_poly : |iteratedDeriv i polyBump u| ≤ 1500000 * max 1 (u ^ 2) := by
    rw [iteratedDeriv_polyBump]
    have h1 : 1 ≤ max 1 (u ^ 2) := le_max_left _ _
    have h2 : u ^ 2 ≤ max 1 (u ^ 2) := le_max_right _ _
    have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
    have hu_le : |u| ≤ max 1 (u ^ 2) := by
      rcases le_or_gt |u| 1 with h | h
      · exact h.trans h1
      · exact (by rw [← sq_abs u]; nlinarith : |u| ≤ u ^ 2).trans h2
    have hule := abs_le.mp hu_le
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num <;> try (rw [abs_le]; constructor <;> linarith)
    linarith
  have hdesc : (Nat.descFactorial 7 i : ℝ) ≤ 5040 := by
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num
  have htri_all : |iteratedDeriv i (combSpline lam c a) u| ≤
      |iteratedDeriv i baseCubic u| + |iteratedDeriv i polyBump u| +
        c * |iteratedDeriv i (atomSpline a) u| := by
    rw [iteratedDeriv_combSpline lam c a hi6 u, ← add_assoc]
    have h1 := abs_add_three (lam * iteratedDeriv i baseCubic u) (iteratedDeriv i polyBump u)
      (c * iteratedDeriv i (atomSpline a) u)
    rw [abs_mul, abs_of_nonneg hl0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)] at h1
    linarith [mul_le_of_le_one_left (abs_nonneg (iteratedDeriv i baseCubic u)) hl1]
  have hatom_bnd : ∀ M : ℝ, 1 ≤ M → u ≤ M →
      |iteratedDeriv i (atomSpline a) u| ≤ 5040 * (4 * M ^ 5) := fun M hM huM ↦ by
    rw [iteratedDeriv_atomSpline a hi6 u, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hr : ∀ x : ℝ, x ≤ M → rpowNat (7 - i) x ≤ M ^ 5 := fun x hx ↦ by
      unfold rpowNat; exact (pow_le_pow_left₀ (le_max_left _ _) (max_le (by linarith) hx) _).trans
        (pow_le_pow_right₀ hM (by omega))
    have h1 := hr u huM; have h2 := hr (u - a) (by linarith); have h3 := hr (u - 1) (by linarith)
    have hp : ∀ x : ℝ, 0 ≤ rpowNat (7 - i) x := fun x ↦ by unfold rpowNat; positivity
    exact mul_le_mul hdesc (abs_le.mpr ⟨by linarith [hp u, hp (u - a), hp (u - 1)],
      by linarith [hp u, hp (u - a), hp (u - 1)]⟩) (abs_nonneg _) (by norm_num)
  rcases le_or_gt u (-1) with hu_neg | hu_gt
  · have hatom0 : iteratedDeriv i (atomSpline a) u = 0 := by
      rw [iteratedDeriv_atomSpline a hi6 u]; unfold rpowNat
      rw [max_eq_left (by linarith : u ≤ 0), max_eq_left (by linarith : u - a ≤ 0),
        max_eq_left (by linarith : u - 1 ≤ 0), zero_pow (by omega : 7 - i ≠ 0)]; ring
    have hd_le : deriv (combSpline lam c a) u ≤ -80000 * (-u) ^ 3 := by
      have hd_cb : deriv (compBump c a) u ≤ -80000 * (-u) ^ 3 := by
        rw [← iteratedDeriv_one, iteratedDeriv_compBump c a (by omega) u, iteratedDeriv_polyBump,
          iteratedDeriv_atomSpline a (by omega) u]; unfold rpowNat
        rw [max_eq_left (by linarith : u ≤ 0), max_eq_left (by linarith : u - a ≤ 0),
          max_eq_left (by linarith : u - 1 ≤ 0)]; norm_num; nlinarith [sq_nonneg u]
      have hd_b : deriv baseCubic u ≤ 0 := by rw [hd_base]; nlinarith [sq_nonneg u]
      rw [hd_comb]; nlinarith [pow_nonneg (by linarith : 0 ≤ -u) 3]
    have habs_d : 80000 * (-u) ^ 3 ≤ |deriv (combSpline lam c a) u| := by
      rw [abs_of_nonpos (by nlinarith [pow_nonneg (by linarith : 0 ≤ -u) 3])]; linarith
    have hm1 : max 1 |u| = -u := by rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
    have hm2 : max 1 (u ^ 2) = (-u) ^ 2 := by
      rw [show u ^ 2 = (-u) ^ 2 by ring, max_eq_right (by nlinarith)]
    rw [hatom0, abs_zero, mul_zero, add_zero] at htri_all
    rw [hm1] at hi_base; rw [hm2] at hi_poly; nlinarith [sq_nonneg u]
  · rcases le_or_gt u 2 with hu2 | hu2
    · have hm1 : max 1 |u| ≤ 2 := max_le (by norm_num) (abs_le.mpr ⟨by linarith, hu2⟩)
      have hm2 : max 1 (u ^ 2) ≤ 4 := max_le (by norm_num) (by nlinarith)
      have hcmul := mul_le_mul hc5 (hatom_bnd 2 (by norm_num) hu2) (abs_nonneg _) (by norm_num)
      linarith [abs_nonneg (deriv (combSpline lam c a) u)]
    · let w := u - 1
      have hw : 1 ≤ w := by dsimp [w]; linarith
      have hw1p : 0 ≤ (w - 1) * (2 * w ^ 2 + 2 * w + 1) := mul_nonneg (by linarith) (by positivity)
      have hw2p : 0 ≤ (w - 1) * (4 * w ^ 2 + 3 * w + 1) := mul_nonneg (by linarith) (by positivity)
      have hm1 : max 1 |u| ≤ 2 * w ^ 3 := by
        rw [abs_of_pos (by linarith : 0 < u), show u = 1 + w by dsimp [w]; ring]
        exact max_le (by nlinarith)
          (by linarith [show 2 * w ^ 3 - (1 + w) = (w - 1) * (2 * w ^ 2 + 2 * w + 1) by ring])
      have hm2 : max 1 (u ^ 2) ≤ 4 * w ^ 3 := by
        rw [show u = 1 + w by dsimp [w]; ring]
        exact max_le (by nlinarith)
          (by linarith [show 4 * w ^ 3 - (1 + w) ^ 2 = (w - 1) * (4 * w ^ 2 + 3 * w + 1) by ring])
      have hd_cb : 33 * w ^ 5 + 80000 * w ^ 3 ≤ deriv (compBump c a) u := by
        rw [show u = 1 + w by dsimp [w]; ring]; exact deriv_compBump_pos_tail hc1 ha1 hw
      have hd_b : -5 * w ^ 3 ≤ deriv baseCubic u := by
        rw [hd_base, show u = 1 + w by dsimp [w]; ring]; nlinarith [sq_nonneg w]
      have hlb : -5 * w ^ 3 ≤ lam * deriv baseCubic u := by
        rcases le_or_gt (deriv baseCubic u) 0 with hdb | hdb
        · exact (by linarith : -5 * w ^ 3 ≤ 1 * deriv baseCubic u).trans
            (mul_le_mul_of_nonpos_right hl1 hdb)
        · have : (0 : ℝ) ≤ w ^ 3 := by positivity
          exact (by linarith : -5 * w ^ 3 ≤ 0).trans (mul_nonneg hl0 hdb.le)
      have habs_d : 33 * w ^ 5 + 79995 * w ^ 3 ≤ |deriv (combSpline lam c a) u| :=
        (by rw [hd_comb]; linarith :
            33 * w ^ 5 + 79995 * w ^ 3 ≤ deriv (combSpline lam c a) u).trans (le_abs_self _)
      have hcmul := mul_le_mul hc5 (hatom_bnd (2 * w) (by linarith) (by dsimp [w]; linarith))
        (abs_nonneg _) (by norm_num)
      linarith [show 0 ≤ w ^ 3 by positivity, show 0 ≤ w ^ 5 by positivity]

private lemma hasLowerBoundedDirectionalTensors_nonconvexSplineObj :
    HasLowerBoundedDirectionalTensors nonconvexSplineObj 6
      (fun _ ↦ (30000000 : ℝ)) (fun _ ↦ (300000 : ℝ)) := by
  rw [hasLowerBoundedDirectionalTensors_iff]; intro i hi
  obtain ⟨hi2, hi6⟩ := Finset.mem_Icc.mp hi; refine ⟨by norm_num, by norm_num, fun z u hu ↦ ?_⟩
  rw [iteratedDirectionalDeriv_nonconvexSplineObj hi6 z u]
  have hp : ∀ j : Fin 4, |(u j) ^ i| ≤ 1 := fun j ↦ by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_norm4 u j).trans_eq hu) i).trans_eq
      (one_pow i)
  have hb0 := abs_iteratedDeriv_comb_le (lam := 1) (c := 5) (a := 3 / 32)
    zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi2 hi6 (z 0)
  have hb1 := abs_iteratedDeriv_comb_le (lam := 0) (c := 69 / 25) (a := 1545 / 16384)
    le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi2 hi6 (z 1)
  have hb2 := abs_iteratedDeriv_comb_le (lam := 0) (c := 1377 / 1000) (a := 1545 / 16384)
    le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi2 hi6 (z 2)
  have hg : ∀ j : Fin 4, |gradient nonconvexSplineObj z j| ≤ ‖gradient nonconvexSplineObj z‖ :=
    fun j ↦ abs_coord_le_norm4 _ j
  have hg0 : |deriv f0 (z 0)| ≤ ‖gradient nonconvexSplineObj z‖ := by
    simpa [gradient_nonconvexSplineObj] using hg 0
  have hg1 : |deriv f1 (z 1)| ≤ ‖gradient nonconvexSplineObj z‖ := by
    simpa [gradient_nonconvexSplineObj] using hg 1
  have hg2 : |deriv f2 (z 2)| ≤ ‖gradient nonconvexSplineObj z‖ := by
    simpa [gradient_nonconvexSplineObj] using hg 2
  have htri : |iteratedDeriv i f0 (z 0) * (u 0) ^ i + iteratedDeriv i f1 (z 1) * (u 1) ^ i +
      iteratedDeriv i f2 (z 2) * (u 2) ^ i| ≤
      |iteratedDeriv i f0 (z 0)| + |iteratedDeriv i f1 (z 1)| + |iteratedDeriv i f2 (z 2)| := by
    have h := abs_add_three (iteratedDeriv i f0 (z 0) * (u 0) ^ i)
      (iteratedDeriv i f1 (z 1) * (u 1) ^ i) (iteratedDeriv i f2 (z 2) * (u 2) ^ i)
    simp only [abs_mul] at h
    exact h.trans (by
      linarith [mul_le_of_le_one_right (abs_nonneg (iteratedDeriv i f0 (z 0))) (hp 0),
        mul_le_of_le_one_right (abs_nonneg (iteratedDeriv i f1 (z 1))) (hp 1),
        mul_le_of_le_one_right (abs_nonneg (iteratedDeriv i f2 (z 2))) (hp 2)])
  exact (neg_le_abs _).trans (htri.trans (by
    unfold f0 at hg0 ⊢; unfold f1 at hg1 ⊢; unfold f2 at hg2 ⊢; linarith))

end SmoothnessAndGlobalBounds

section TrajectoryAnalysis

private lemma tay1d_zero (g : ℝ → ℝ) (u : ℝ) : tay1d g u 0 = g u := by
  unfold tay1d; rw [Finset.sum_range_succ' _ 6]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_zero, mul_one,
    iteratedDeriv_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add]

private lemma dtay1d_zero (g : ℝ → ℝ) (u : ℝ) : dtay1d g u 0 = deriv g u := by
  unfold dtay1d; rw [Finset.sum_range_succ' _ 5]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_zero, mul_one,
    iteratedDeriv_one, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add]

private lemma tay1d_combSpline_zero (lam c a : ℝ) (ha0 : 0 ≤ a) :
    tay1d (combSpline lam c a) 0 1 = lam * (-18 / 500) ∧
      dtay1d (combSpline lam c a) 0 1 = lam * (1 / 4) := by
  have hd : ∀ k ≤ 6, iteratedDeriv k (combSpline lam c a) 0 =
      lam * iteratedDeriv k baseCubic 0 + iteratedDeriv k polyBump 0 := fun k hk ↦ by
    rw [iteratedDeriv_combSpline lam c a hk 0, iteratedDeriv_atomSpline a hk 0]; unfold rpowNat
    rw [max_self, max_eq_left (by linarith : (0 : ℝ) - a ≤ 0),
      max_eq_left (by norm_num : (0 : ℝ) - 1 ≤ 0), zero_pow (by omega : 7 - k ≠ 0)]; ring
  constructor
  · unfold tay1d
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hd k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedDeriv_baseCubic, iteratedDeriv_polyBump]; norm_num; ring
  · unfold dtay1d
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [hd (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedDeriv_baseCubic, iteratedDeriv_polyBump]; norm_num; ring

private lemma tay1d_combSpline_one_recoil {lam c a h : ℝ} (ha1 : a ≤ 1 / 2)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 2) :
    tay1d (combSpline lam c a) 1 (-h) = combSpline lam c a (1 - h) + c * h ^ 7 ∧
      dtay1d (combSpline lam c a) 1 (-h) = deriv (combSpline lam c a) (1 - h) - 7 * c * h ^ 6 := by
  have hd_one : ∀ k ≤ 6, iteratedDeriv k (atomSpline a) 1 =
      (Nat.descFactorial 7 k : ℝ) * (-(1 : ℝ) ^ (7 - k) + 2 * (1 - a) ^ (7 - k)) := fun k hk ↦ by
    rw [iteratedDeriv_atomSpline a hk 1]; unfold rpowNat
    rw [max_eq_right zero_le_one, max_eq_right (by linarith : 0 ≤ 1 - a), sub_self, max_self,
      zero_pow (by omega : 7 - k ≠ 0), sub_zero]
  have hval : combSpline lam c a (1 - h) =
      lam * (-(1 - h) + (821 / 500 : ℝ) * (1 - h) ^ 2 - (339 / 500 : ℝ) * (1 - h) ^ 3) +
        (20000 * (1 - h) ^ 2 * h ^ 2 + c * (-(1 - h) ^ 7 + 2 * (1 - a - h) ^ 7)) := by
    unfold combSpline baseCubic compBump polyBump atomSpline rpow7 rpowNat
    rw [max_eq_right (by linarith : 0 ≤ 1 - h), max_eq_right (by linarith : 0 ≤ 1 - h - a),
      max_eq_left (by linarith : 1 - h - 1 ≤ 0), zero_pow (by decide : 7 ≠ 0)]; ring
  have hder : deriv (combSpline lam c a) (1 - h) =
      lam * (-1 + (1642 / 500 : ℝ) * (1 - h) - (1017 / 500 : ℝ) * (1 - h) ^ 2) +
        (-40000 * h * (1 - h) * (1 - 2 * h) + c * (-7 * (1 - h) ^ 6 + 14 * (1 - a - h) ^ 6)) := by
    rw [← iteratedDeriv_one, iteratedDeriv_combSpline lam c a (by omega) (1 - h),
      iteratedDeriv_baseCubic, iteratedDeriv_polyBump, iteratedDeriv_atomSpline a (by omega) _]
    unfold rpowNat; rw [max_eq_right (by linarith : 0 ≤ 1 - h),
      max_eq_right (by linarith : 0 ≤ 1 - h - a), max_eq_left (by linarith : 1 - h - 1 ≤ 0),
      zero_pow (by decide : 7 - 1 ≠ 0)]; norm_num; ring
  constructor
  · rw [hval]; unfold tay1d; rw [Finset.sum_congr rfl fun k hk ↦ by
      have hk6 : k ≤ 6 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [iteratedDeriv_combSpline lam c a hk6 1, iteratedDeriv_baseCubic,
        iteratedDeriv_polyBump, hd_one k hk6]]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring
  · rw [hder]; unfold dtay1d; rw [Finset.sum_congr rfl fun k hk ↦ by
      have hk6 : k + 1 ≤ 6 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      rw [iteratedDeriv_combSpline lam c a hk6 1, iteratedDeriv_baseCubic,
        iteratedDeriv_polyBump, hd_one (k + 1) hk6]]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring

private lemma sub_pow_six_seven {w h : ℝ} (hh0 : 0 ≤ h) (hhw : h ≤ w) (hw1 : w ≤ 1) :
    (w ^ 6 - 6 * w ^ 5 * h + 15 * w ^ 4 * h ^ 2 - 20 * h ^ 3 ≤ (w - h) ^ 6 ∧
      (w - h) ^ 6 ≤ w ^ 6 - 6 * w ^ 5 * h + 15 * w ^ 4 * h ^ 2) ∧
    (w ^ 7 - 7 * w ^ 6 * h + 21 * w ^ 5 * h ^ 2 - 57 * h ^ 3 ≤ (w - h) ^ 7 ∧
      (w - h) ^ 7 ≤ w ^ 7 - 7 * w ^ 6 * h + 21 * w ^ 5 * h ^ 2) := by
  have hw0 : 0 ≤ w := hh0.trans hhw
  have hw3 : 0 ≤ 1 - w ^ 3 := by linarith [(pow_le_pow_left₀ hw0 hw1 3).trans_eq (one_pow 3)]
  have hw4 : 0 ≤ 1 - w ^ 4 := by linarith [(pow_le_pow_left₀ hw0 hw1 4).trans_eq (one_pow 4)]
  have hw_sub : 0 ≤ w - h := by linarith
  have h3w : 0 ≤ 3 * w - h := by linarith
  have h4w : 0 ≤ 4 * w - 3 * h := by linarith
  have h5w2 : 0 ≤ 5 * w - 2 * h := by linarith
  have h5w3 : 0 ≤ 5 * w - 3 * h := by linarith
  have h6w : 0 ≤ 6 * w - h := by linarith
  have h7w : 0 ≤ 7 * w - h := by linarith
  refine ⟨⟨by linarith [show (w - h) ^ 6 - (w ^ 6 - 6 * w ^ 5 * h + 15 * w ^ 4 * h ^ 2 -
        20 * h ^ 3) = h ^ 3 * (20 * (1 - w ^ 3) + 3 * w * h * (5 * w - 2 * h) + h ^ 3) by ring,
      show 0 ≤ h ^ 3 * (20 * (1 - w ^ 3) + 3 * w * h * (5 * w - 2 * h) + h ^ 3) by positivity],
    by linarith [show (w ^ 6 - 6 * w ^ 5 * h + 15 * w ^ 4 * h ^ 2) - (w - h) ^ 6 =
        h ^ 3 * (5 * w ^ 2 * (4 * w - 3 * h) + h ^ 2 * (6 * w - h)) by ring,
      show 0 ≤ h ^ 3 * (5 * w ^ 2 * (4 * w - 3 * h) + h ^ 2 * (6 * w - h)) by positivity]⟩,
    ⟨by linarith [show (w - h) ^ 7 - (w ^ 7 - 7 * w ^ 6 * h + 21 * w ^ 5 * h ^ 2 -
        57 * h ^ 3) = h ^ 3 * (22 + 35 * (1 - w ^ 4) + 7 * w ^ 2 * h * (5 * w - 3 * h) +
          h ^ 3 * (7 * w - h)) by ring, show 0 ≤ h ^ 3 * (22 + 35 * (1 - w ^ 4) +
        7 * w ^ 2 * h * (5 * w - 3 * h) + h ^ 3 * (7 * w - h)) by positivity],
    by linarith [show (w ^ 7 - 7 * w ^ 6 * h + 21 * w ^ 5 * h ^ 2) - (w - h) ^ 7 =
        h ^ 3 * (35 * w ^ 3 * (w - h) + 7 * w * h ^ 2 * (3 * w - h) + h ^ 4) by ring,
      show 0 ≤ h ^ 3 * (35 * w ^ 3 * (w - h) + 7 * w * h ^ 2 * (3 * w - h) + h ^ 4) by
        positivity]⟩⟩

private lemma combSpline_recoil_bracket {lam c a h : ℝ} (hc0 : 0 ≤ c) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 / 2) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 2) :
    let v := 1 - a
    let dBase := lam * (-1 + (1642 / 500 : ℝ) * (1 - h) - (1017 / 500 : ℝ) * (1 - h) ^ 2) -
      40000 * h * (1 - h) * (1 - 2 * h)
    let fBase := lam * ((-18 / 500 : ℝ) -
      (-(1 - h) + (821 / 500 : ℝ) * (1 - h) ^ 2 - (339 / 500 : ℝ) * (1 - h) ^ 3)) -
      20000 * (1 - h) ^ 2 * h ^ 2
    (dBase + c * (-7 * (1 - 6 * h + 15 * h ^ 2) +
        14 * (v ^ 6 - 6 * v ^ 5 * h + 15 * v ^ 4 * h ^ 2 - 20 * h ^ 3)) ≤
        deriv (combSpline lam c a) (1 - h)) ∧
    (deriv (combSpline lam c a) (1 - h) ≤ dBase + c * (-7 * (1 - 6 * h + 15 * h ^ 2 - 20 * h ^ 3) +
        14 * (v ^ 6 - 6 * v ^ 5 * h + 15 * v ^ 4 * h ^ 2))) ∧
    (fBase + c * ((-7 * h + 21 * h ^ 2 - 57 * h ^ 3) -
        2 * (-7 * v ^ 6 * h + 21 * v ^ 5 * h ^ 2)) ≤
        combSpline lam c a 1 - combSpline lam c a (1 - h)) ∧
    (combSpline lam c a 1 - combSpline lam c a (1 - h) ≤
        fBase + c * ((-7 * h + 21 * h ^ 2) -
          2 * (-7 * v ^ 6 * h + 21 * v ^ 5 * h ^ 2 - 57 * h ^ 3))) := by
  intro v dBase fBase
  have hder : deriv (combSpline lam c a) (1 - h) =
      dBase + c * (-7 * (1 - h) ^ 6 + 14 * (v - h) ^ 6) := by
    rw [← iteratedDeriv_one, iteratedDeriv_combSpline lam c a (by omega) (1 - h),
      iteratedDeriv_baseCubic, iteratedDeriv_polyBump, iteratedDeriv_atomSpline a (by omega) _]
    unfold rpowNat; rw [max_eq_right (by linarith : 0 ≤ 1 - h),
      max_eq_right (by linarith : 0 ≤ 1 - h - a), max_eq_left (by linarith : 1 - h - 1 ≤ 0),
      zero_pow (by decide : 7 - 1 ≠ 0)]; dsimp [v, dBase]; norm_num; ring
  have hdiff : combSpline lam c a 1 - combSpline lam c a (1 - h) =
      fBase + c * (((1 - h) ^ 7 - 1) - 2 * ((v - h) ^ 7 - v ^ 7)) := by
    unfold combSpline baseCubic compBump polyBump atomSpline rpow7 rpowNat
    rw [max_eq_right zero_le_one, max_eq_right (by linarith : 0 ≤ 1 - a), sub_self, max_self,
      max_eq_right (by linarith : 0 ≤ 1 - h), max_eq_right (by linarith : 0 ≤ 1 - h - a),
      max_eq_left (by linarith : 1 - h - 1 ≤ 0), zero_pow (by decide : 7 ≠ 0)]
    dsimp [v, fBase]; ring
  obtain ⟨⟨h6_1l, h6_1u⟩, ⟨h7_1l, h7_1u⟩⟩ := sub_pow_six_seven hh0 (by linarith) le_rfl
  obtain ⟨⟨h6_vl, h6_vu⟩, ⟨h7_vl, h7_vu⟩⟩ :=
    sub_pow_six_seven hh0 (show h ≤ v by dsimp [v]; linarith) (show v ≤ 1 by dsimp [v]; linarith)
  norm_num at h6_1l h6_1u h7_1l h7_1u; rw [hder, hdiff]
  have mulc : ∀ {x y : ℝ}, x ≤ y → c * x ≤ c * y := fun hxy ↦ mul_le_mul_of_nonneg_left hxy hc0
  exact ⟨by linarith [mulc (by linarith : -7 * (1 - 6 * h + 15 * h ^ 2) +
      14 * (v ^ 6 - 6 * v ^ 5 * h + 15 * v ^ 4 * h ^ 2 - 20 * h ^ 3) ≤
      -7 * (1 - h) ^ 6 + 14 * (v - h) ^ 6)],
    by linarith [mulc (by linarith : -7 * (1 - h) ^ 6 + 14 * (v - h) ^ 6 ≤
      -7 * (1 - 6 * h + 15 * h ^ 2 - 20 * h ^ 3) +
      14 * (v ^ 6 - 6 * v ^ 5 * h + 15 * v ^ 4 * h ^ 2))],
    by linarith [mulc (by linarith : -7 * h + 21 * h ^ 2 - 57 * h ^ 3 -
      2 * (-7 * v ^ 6 * h + 21 * v ^ 5 * h ^ 2) ≤ (1 - h) ^ 7 - 1 - 2 * ((v - h) ^ 7 - v ^ 7))],
    by linarith [mulc (by linarith : (1 - h) ^ 7 - 1 - 2 * ((v - h) ^ 7 - v ^ 7) ≤
      -7 * h + 21 * h ^ 2 - 2 * (-7 * v ^ 6 * h + 21 * v ^ 5 * h ^ 2 - 57 * h ^ 3))]⟩

private noncomputable def h0Val : ℝ := 1006165 / 10 ^ 10
private noncomputable def h1Val : ℝ := 501698 / 10 ^ 10
private noncomputable def h2Val : ℝ := 250364 / 10 ^ 10

private noncomputable def trajX : ℕ → EuclideanSpace ℝ (Fin 4)
  | 0 => mkVec4 0 0 0 0 | 1 => mkVec4 1 0 0 0 | 2 => mkVec4 (1 - h0Val) 1 0 0
  | 3 => mkVec4 (1 - h0Val) (1 - h1Val) 1 0 | _ => mkVec4 (1 - h0Val) (1 - h1Val) (1 - h2Val) 1

private noncomputable def trajS : ℕ → EuclideanSpace ℝ (Fin 4)
  | 0 => mkVec4 1 0 0 0 | 1 => mkVec4 (-h0Val) 1 0 0
  | 2 => mkVec4 0 (-h1Val) 1 0 | _ => mkVec4 0 0 (-h2Val) 1

private noncomputable def trajSigma : ℕ → ℝ | 0 => 180 | _ => 1 / 100
private lemma trajX_four : trajX 4 = mkVec4 (1 - h0Val) (1 - h1Val) (1 - h2Val) 1 := rfl
private lemma trajS_three : trajS 3 = mkVec4 0 0 (-h2Val) 1 := rfl

private lemma f_eval_bounds :
    f0 0 = 0 ∧ deriv f0 0 = -1 ∧ f1 0 = 0 ∧ deriv f1 0 = 0 ∧ f2 0 = 0 ∧ deriv f2 0 = 0 ∧
      f0 1 ≤ -15625 / 10 ^ 6 ∧ 40280 / 10 ^ 4 ≤ deriv f0 1 ∧ deriv f0 1 ≤ 40281 / 10 ^ 4 ∧
      f1 1 ≤ -490 / 10 ^ 6 ∧ 20077 / 10 ^ 4 ≤ deriv f1 1 ∧ deriv f1 1 ≤ 20078 / 10 ^ 4 ∧
      f2 1 ≤ -244 / 10 ^ 6 ∧ 10016 / 10 ^ 4 ≤ deriv f2 1 ∧ deriv f2 1 ≤ 10017 / 10 ^ 4 := by
  have hz : ∀ lam c a : ℝ, 0 ≤ a →
      combSpline lam c a 0 = 0 ∧ deriv (combSpline lam c a) 0 = -lam := fun lam c a ha ↦ by
    refine ⟨?_, ?_⟩
    · unfold combSpline baseCubic compBump polyBump atomSpline rpow7 rpowNat
      rw [max_self, max_eq_left (by linarith : (0 : ℝ) - a ≤ 0),
        max_eq_left (by norm_num : (0 : ℝ) - 1 ≤ 0)]; norm_num
    · rw [← iteratedDeriv_one, iteratedDeriv_combSpline lam c a (by omega) 0,
        iteratedDeriv_baseCubic, iteratedDeriv_polyBump, iteratedDeriv_atomSpline a (by omega) 0]
      unfold rpowNat; rw [max_self, max_eq_left (by linarith : (0 : ℝ) - a ≤ 0),
        max_eq_left (by norm_num : (0 : ℝ) - 1 ≤ 0)]; norm_num
  have ho : ∀ lam c a : ℝ, a ≤ 1 →
      combSpline lam c a 1 = lam * (-18 / 500) + c * (-1 + 2 * (1 - a) ^ 7) ∧
      deriv (combSpline lam c a) 1 = lam * (1 / 4) + c * (-7 + 14 * (1 - a) ^ 6) := by
    intro lam c a ha1; refine ⟨?_, ?_⟩
    · unfold combSpline baseCubic compBump polyBump atomSpline rpow7 rpowNat
      rw [max_eq_right zero_le_one, max_eq_right (by linarith : 0 ≤ 1 - a), sub_self, max_self,
        zero_pow (by decide : 7 ≠ 0)]; ring
    · rw [← iteratedDeriv_one, iteratedDeriv_combSpline lam c a (by omega) 1,
        iteratedDeriv_baseCubic, iteratedDeriv_polyBump, iteratedDeriv_atomSpline a (by omega) 1]
      unfold rpowNat; rw [max_eq_right zero_le_one, max_eq_right (by linarith : 0 ≤ 1 - a),
        sub_self, max_self, zero_pow (by decide : 7 - 1 ≠ 0)]
      have h7 : (Nat.descFactorial 7 1 : ℝ) = 7 := by norm_num
      have h2 : (Nat.descFactorial 2 1 : ℝ) = 2 := by norm_num
      have h3 : (Nat.descFactorial 3 1 : ℝ) = 3 := by norm_num
      have h4 : (Nat.descFactorial 4 1 : ℝ) = 4 := by norm_num
      rw [h7, h2, h3, h4,
        show (if (1 : ℕ) = 0 then (1 : ℝ) else if (1 : ℕ) = 1 then 1 else 0) = 1 by norm_num]
      simp only [Nat.reduceSub, one_pow, mul_one, sub_zero]; ring
  have h0z := hz 1 5 (3 / 32) (by norm_num)
  have h1z := hz 0 (69 / 25) (1545 / 16384) (by norm_num)
  have h2z := hz 0 (1377 / 1000) (1545 / 16384) (by norm_num)
  have h0o := ho 1 5 (3 / 32) (by norm_num)
  have h1o := ho 0 (69 / 25) (1545 / 16384) (by norm_num)
  have h2o := ho 0 (1377 / 1000) (1545 / 16384) (by norm_num); unfold f0 f1 f2
  refine ⟨h0z.1, h0z.2, h1z.1, by linarith [h1z.2], h2z.1, by linarith [h2z.2],
    by rw [h0o.1]; norm_num, by rw [h0o.2]; norm_num, by rw [h0o.2]; norm_num,
    by rw [h1o.1]; norm_num, by rw [h1o.2]; norm_num, by rw [h1o.2]; norm_num,
    by rw [h2o.1]; norm_num, by rw [h2o.2]; norm_num, by rw [h2o.2]; norm_num⟩

private lemma recoil_eval_bounds :
    (|deriv f0 (1 - h0Val)| ≤ 1 / 10 ^ 6 ∧
      202 / 10 ^ 6 ≤ f0 1 - f0 (1 - h0Val) ∧ f0 1 - f0 (1 - h0Val) ≤ 203 / 10 ^ 6) ∧
    (|deriv f1 (1 - h1Val)| ≤ 1 / 10 ^ 6 ∧
      50 / 10 ^ 6 ≤ f1 1 - f1 (1 - h1Val) ∧ f1 1 - f1 (1 - h1Val) ≤ 51 / 10 ^ 6) ∧
    (|deriv f2 (1 - h2Val)| ≤ 2 / 10 ^ 6 ∧
      12 / 10 ^ 6 ≤ f2 1 - f2 (1 - h2Val) ∧ f2 1 - f2 (1 - h2Val) ≤ 13 / 10 ^ 6) := by
  have b0 := combSpline_recoil_bracket (lam := 1) (c := 5) (a := 3 / 32) (h := h0Val)
    (by norm_num) (by norm_num) (by norm_num) (by unfold h0Val; norm_num)
    (by unfold h0Val; norm_num)
  have b1 := combSpline_recoil_bracket (lam := 0) (c := 69 / 25) (a := 1545 / 16384) (h := h1Val)
    (by norm_num) (by norm_num) (by norm_num) (by unfold h1Val; norm_num)
    (by unfold h1Val; norm_num)
  have b2 := combSpline_recoil_bracket (lam := 0) (c := 1377 / 1000) (a := 1545 / 16384)
    (h := h2Val) (by norm_num) (by norm_num) (by norm_num)
    (by unfold h2Val; norm_num) (by unfold h2Val; norm_num)
  dsimp only at b0 b1 b2; unfold f0 f1 f2; unfold h0Val at b0 ⊢; unfold h1Val at b1 ⊢
  unfold h2Val at b2 ⊢
  have hle : ∀ {x l u l' u' : ℝ}, l ≤ x → x ≤ u → l' ≤ l → u ≤ u' → l' ≤ x ∧ x ≤ u' :=
    fun h1 h2 h3 h4 ↦ ⟨h3.trans h1, h2.trans h4⟩
  exact ⟨⟨abs_le.mpr ⟨by linarith [b0.1], by linarith [b0.2.1]⟩,
      hle b0.2.2.1 b0.2.2.2 (by norm_num) (by norm_num)⟩,
    ⟨abs_le.mpr ⟨by linarith [b1.1], by linarith [b1.2.1]⟩,
      hle b1.2.2.1 b1.2.2.2 (by norm_num) (by norm_num)⟩,
    ⟨abs_le.mpr ⟨by linarith [b2.1], by linarith [b2.2.1]⟩,
      hle b2.2.2.1 b2.2.2.2 (by norm_num) (by norm_num)⟩⟩

private lemma muConst_nonconvex_le :
    muConst 6 (1 / 100) 1 (fun _ ↦ (30000000 : ℝ)) (fun _ ↦ (300000 : ℝ)) ≤ 10 ^ 20 := by
  rw [muConst_def]
  suffices hmax : (insert (((6 + 1).factorial : ℝ) ^ ((1 : ℝ) / (6 : ℝ)))
      ((Finset.Icc 2 6).image (muTerm 6 (1 / 100) 1 (fun _ ↦ 30000000) (fun _ ↦ 300000)))).max'
      (Finset.insert_nonempty _ _) ≤ 10 ^ 16 by linarith
  rw [Finset.max'_le_iff]; intro y hy; rcases Finset.mem_insert.mp hy with rfl | himg
  · exact ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 6 ≤ 1)).trans
      (Real.rpow_one _).le).trans (by norm_num)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg
    obtain ⟨hi2, hi6⟩ := Finset.mem_Icc.mp hi; rw [muTerm_def]
    have hi_le : (i : ℝ) ≤ 6 := by exact_mod_cast hi6
    have hsub : (1 : ℝ) ≤ (6 : ℝ) - (i : ℝ) + 1 := by linarith
    have hexp1 : -1 ≤ (-(i : ℝ) + 1) / ((6 : ℝ) * ((6 : ℝ) - (i : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hfac_ge : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    have h7eq : ((6 + 1).factorial : ℝ) = 5040 := by norm_num
    have hi_fac : (i.factorial : ℝ) ≤ 5040 := h7eq ▸ (by exact_mod_cast Nat.factorial_le (by omega))
    have hq_ge : (1 : ℝ) ≤
        (((30000000 : ℝ) / 1 + 300000) * ((6 + 1).factorial : ℝ)) / (i.factorial : ℝ) := by
      rw [h7eq, le_div_iff₀ (by positivity)]; linarith
    have hq_le : (((30000000 : ℝ) / 1 + 300000) * ((6 + 1).factorial : ℝ)) / (i.factorial : ℝ) ≤
        (30300000 : ℝ) * 5040 := by rw [h7eq, div_le_iff₀ (by positivity)]; nlinarith
    have ht1 := (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp1).trans_eq
      (by norm_num : ((1 / 100 : ℝ) ^ (-1 : ℝ)) = 100)
    have ht2 := ((Real.rpow_le_rpow_of_exponent_le hq_ge
      ((div_le_one (by positivity)).mpr hsub)).trans (Real.rpow_one _).le).trans hq_le
    exact (mul_le_mul ht1 ht2 (Real.rpow_nonneg (by positivity) _) (by norm_num)).trans
      (by norm_num)

private lemma isARpLSStepAt_recoil (j : ℕ) (hσj : trajSigma j = 1 / 100)
    (hσj1 : trajSigma (j + 1) = 1 / 100) (hadd : trajX j + trajS j = trajX (j + 1))
    (hs_ge : 1 ≤ ‖trajS j‖) (hs7 : ‖trajS j‖ ^ 7 ≤ 11 / 10)
    (lam c a h : ℝ) (hc0 : 0 ≤ c)
    (hc_small : c * h ^ 7 ≤ 1 / 10 ^ 6 ∧ 7 * c * h ^ 6 ≤ 1 / 10 ^ 6)
    (hrec_d : |deriv (combSpline lam c a) (1 - h)| ≤ 2 / 10 ^ 6)
    (hrec_f : (12 / 10 ^ 6 : ℝ) ≤ combSpline lam c a 1 - combSpline lam c a (1 - h))
    (hg_ge : 1 ≤ ‖gradient nonconvexSplineObj (trajX j)‖)
    (hg_le : ‖gradient nonconvexSplineObj (trajX j)‖ ≤ 5)
    (hg_half : ‖gradient nonconvexSplineObj (trajX (j + 1))‖ ≤
      ‖gradient nonconvexSplineObj (trajX j)‖ / 2)
    (htay_eq : nonconvexSplineObj (trajX j) - taylorModel nonconvexSplineObj 6 (trajX j)
      (trajS j) = (combSpline lam c a 1 - combSpline lam c a (1 - h)) - c * h ^ 7)
    (hgtay_le : ‖gradient (taylorModel nonconvexSplineObj 6 (trajX j)) (trajS j)‖ ≤
      |deriv (combSpline lam c a) (1 - h) - 7 * c * h ^ 6| + 2 / 10 ^ 6)
    (hf_ge : nonconvexSplineObj (trajX j) - taylorModel nonconvexSplineObj 6 (trajX j) (trajS j) ≤
      2 * (nonconvexSplineObj (trajX j) - nonconvexSplineObj (trajX j + trajS j))) :
    IsARpLSStepAt nonconvexSplineObj 6 (1 / 100) 100000 1 1 1 (1 / 20000)
      (101 / 100) (101 / 100) (43 / 100) (43 / 100) trajX trajS trajSigma j := by
  classical
  have htay_dec : 11 / 10 ^ 6 ≤
      nonconvexSplineObj (trajX j) - taylorModel nonconvexSplineObj 6 (trajX j) (trajS j) := by
    linarith [htay_eq, hrec_f, hc_small.1]
  have hgtay : ‖gradient (taylorModel nonconvexSplineObj 6 (trajX j)) (trajS j)‖ ≤ 5 / 10 ^ 6 := by
    have hc6nn : 0 ≤ 7 * c * h ^ 6 := by positivity
    have htri := (abs_sub (deriv (combSpline lam c a) (1 - h)) (7 * c * h ^ 6)).trans_eq
      (by rw [abs_of_nonneg hc6nn])
    linarith [hgtay_le, htri, hrec_d, hc_small.2]
  have hρ : (43 / 100 : ℝ) ≤ acceptanceRatio nonconvexSplineObj 6 (trajX j) (trajS j) := by
    rw [acceptanceRatio_def, le_div_iff₀ (by linarith : (0 : ℝ) < _)]; linarith
  rw [isARpLSStepAt_iff]
  have hpow6 : (1 : ℝ) ≤ ‖trajS j‖ ^ 6 :=
    (one_pow 6).symm.trans_le (pow_le_pow_left₀ zero_le_one hs_ge 6)
  have hmk_ge : ‖gradient nonconvexSplineObj (trajX j)‖ ≤
      max 1 ‖gradient nonconvexSplineObj (trajX j)‖ := le_max_right _ _
  have hmk_le : max 1 ‖gradient nonconvexSplineObj (trajX j)‖ ≤ 5 := max_le (by norm_num) hg_le
  have hnotrej : ¬ ARpLSReject nonconvexSplineObj 6 100000 1 1 1 (43 / 100)
      (trajX j) (trajS j) (trajSigma j) := by
    rw [arpLSReject_iff, arpLSRejectStep_iff, arpLSRejectGrad_iff]
    rintro (⟨hgt, _⟩ | hgt | hρlt)
    · rw [hadd] at hgt; linarith
    · rw [kappaUpgrad_def, hadd, hσj] at hgt
      have h1 := hmk_ge.trans (le_mul_of_one_le_right (by positivity) hpow6)
      have hfac : ((100000 : ℝ) + 1) / ((6).factorial : ℝ) * (1 / 100) = 100001 / 72000 := by
        norm_num
      linarith [show ((100000 : ℝ) + 1) / ((6).factorial : ℝ) *
        max 1 ‖gradient nonconvexSplineObj (trajX j)‖ * (1 / 100) * ‖trajS j‖ ^ 6 =
        (100001 / 72000 : ℝ) * (max 1 ‖gradient nonconvexSplineObj (trajX j)‖ * ‖trajS j‖ ^ 6) by
          rw [← hfac]; ring]
    · linarith
  refine ⟨?_, ?_, ?_⟩
  · have h5040 : ((6 + 1).factorial : ℝ) = 5040 := by norm_num
    rw [regModel_def, regModel_zero, hσj, h5040]
    have hmx : (0 : ℝ) ≤ max 1 ‖gradient nonconvexSplineObj (trajX j)‖ := by positivity
    have hreg : (1 / 100 : ℝ) * max 1 ‖gradient nonconvexSplineObj (trajX j)‖ * ‖trajS j‖ ^ 7 /
        5040 ≤ (1 / 100) * 5 * (11 / 10) / 5040 :=
      div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
    linarith
  · rw [hσj, show ((6 : ℕ).factorial : ℝ) = 720 by norm_num]
    have hge1 : (1 : ℝ) ≤ max 1 ‖gradient nonconvexSplineObj (trajX j)‖ := le_max_left _ _
    have hpow6_nonneg : 0 ≤ ‖trajS j‖ ^ 6 := by positivity
    exact hgtay.trans (by nlinarith)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotrej]
    exact ⟨hadd.symm, fun _ ↦ by rw [hσj, hσj1]; norm_num, fun hlt ↦ absurd hlt (not_lt.mpr hρ)⟩

private lemma spline_traj_add (j : Fin 4) : trajX j.val + trajS j.val = trajX (j.val + 1) := by
  fin_cases j <;> simp [trajX, trajS, mkVec4_add, sub_eq_add_neg]

private lemma spline_stepS_bounds (j : Fin 3) :
    1 ≤ ‖trajS (j.val + 1)‖ ∧ ‖trajS (j.val + 1)‖ ^ 7 ≤ 11 / 10 := by
  have hsq_ge : 1 ≤ ‖trajS (j.val + 1)‖ ^ 2 := by
    rw [norm_sq_euclid4]; fin_cases j <;> simp [trajS, h0Val, h1Val, h2Val] <;> norm_num
  have hsq_le : ‖trajS (j.val + 1)‖ ^ 2 ≤ 101 / 100 := by
    rw [norm_sq_euclid4]; fin_cases j <;> simp [trajS, h0Val, h1Val, h2Val] <;> norm_num
  have hge : 1 ≤ ‖trajS (j.val + 1)‖ := by nlinarith [norm_nonneg (trajS (j.val + 1))]
  have h8 : ‖trajS (j.val + 1)‖ ^ 8 ≤ 11 / 10 :=
    (show ‖trajS (j.val + 1)‖ ^ 8 = (‖trajS (j.val + 1)‖ ^ 2) ^ 4 by ring).symm ▸
      ((pow_le_pow_left₀ (sq_nonneg _) hsq_le 4).trans (by norm_num))
  exact ⟨hge, (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hge :
    ‖trajS (j.val + 1)‖ ^ 7 ≤ ‖trajS (j.val + 1)‖ ^ 8).trans h8⟩

private lemma spline_grad_bounds :
    ‖gradient nonconvexSplineObj (trajX 0)‖ = 1 ∧
      (40280 / 10 ^ 4 ≤ ‖gradient nonconvexSplineObj (trajX 1)‖ ∧
        ‖gradient nonconvexSplineObj (trajX 1)‖ ≤ 40281 / 10 ^ 4) ∧
      (20077 / 10 ^ 4 ≤ ‖gradient nonconvexSplineObj (trajX 2)‖ ∧
        ‖gradient nonconvexSplineObj (trajX 2)‖ ≤ 20079 / 10 ^ 4) ∧
      (10016 / 10 ^ 4 ≤ ‖gradient nonconvexSplineObj (trajX 3)‖ ∧
        ‖gradient nonconvexSplineObj (trajX 3)‖ ≤ 10018 / 10 ^ 4) ∧
      ‖gradient nonconvexSplineObj (trajX 4)‖ ≤ 4 / 10 ^ 6 := by
  have hev := f_eval_bounds; have hrec := recoil_eval_bounds
  have hlb : ∀ (k : ℕ) (j : Fin 4) (d : ℝ), 0 ≤ d → d ≤ (gradient nonconvexSplineObj (trajX k)) j →
      d ≤ ‖gradient nonconvexSplineObj (trajX k)‖ := fun k j d hd hdj ↦ by
    have := abs_coord_le_norm4 (gradient nonconvexSplineObj (trajX k)) j
    rw [abs_of_nonneg (hd.trans hdj)] at this; linarith
  have hub : ∀ k : ℕ, ‖gradient nonconvexSplineObj (trajX k)‖ ≤
      |deriv f0 (trajX k 0)| + |deriv f1 (trajX k 1)| + |deriv f2 (trajX k 2)| := fun k ↦ by
    rw [gradient_nonconvexSplineObj]; exact (norm_mkVec4_le_sum _ _ _ _).trans (by simp)
  have hn0 : ‖gradient nonconvexSplineObj (trajX 0)‖ = 1 := by
    rw [gradient_nonconvexSplineObj, trajX, mkVec4_zero, mkVec4_one, mkVec4_two,
      hev.2.1, hev.2.2.2.1, hev.2.2.2.2.2.1]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_euclid4]; norm_num)
  have hd0 := abs_of_nonneg (by linarith [hev.2.2.2.2.2.2.2.1] : 0 ≤ deriv f0 1)
  have hd1 := abs_of_nonneg (by linarith [hev.2.2.2.2.2.2.2.2.2.2.1] : 0 ≤ deriv f1 1)
  have hd2 := abs_of_nonneg (by linarith [hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1] : 0 ≤ deriv f2 1)
  refine ⟨hn0, ⟨hlb 1 0 _ (by norm_num) (by
      simpa [gradient_nonconvexSplineObj, trajX] using hev.2.2.2.2.2.2.2.1),
    (hub 1).trans (by simp only [trajX, mkVec4_zero, mkVec4_one, mkVec4_two, hev.2.2.2.1,
      hev.2.2.2.2.2.1, abs_zero, hd0]; linarith [hev.2.2.2.2.2.2.2.2.1])⟩,
    ⟨hlb 2 1 _ (by norm_num) (by
      simpa [gradient_nonconvexSplineObj, trajX] using hev.2.2.2.2.2.2.2.2.2.2.1),
    (hub 2).trans (by simp only [trajX, mkVec4_zero, mkVec4_one, mkVec4_two, hev.2.2.2.2.2.1,
      abs_zero, hd1]; linarith [hrec.1.1, hev.2.2.2.2.2.2.2.2.2.2.2.1])⟩,
    ⟨hlb 3 2 _ (by norm_num) (by
      simpa [gradient_nonconvexSplineObj, trajX] using hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    (hub 3).trans (by
      simp only [trajX, mkVec4_zero, mkVec4_one, mkVec4_two, hd2]
      linarith [hrec.1.1, hrec.2.1.1, hev.2.2.2.2.2.2.2.2.2.2.2.2.2.2])⟩,
    (hub 4).trans (by
      simp only [trajX_four, mkVec4_zero, mkVec4_one, mkVec4_two]
      linarith [hrec.1.1, hrec.2.1.1, hrec.2.2.1])⟩

private lemma spline_step0 :
    IsARpLSStepAt nonconvexSplineObj 6 (1 / 100) 100000 1 1 1 (1 / 20000)
      (101 / 100) (101 / 100) (43 / 100) (43 / 100) trajX trajS trajSigma 0 := by
  classical
  have hev := f_eval_bounds; have hg := spline_grad_bounds
  have hx0_add : trajX 0 + trajS 0 = trajX 1 := spline_traj_add 0
  have hs0_norm : ‖trajS 0‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_euclid4, trajS]; norm_num)
  have hfx0 : nonconvexSplineObj (trajX 0) = 0 := by
    simp [nonconvexSplineObj, trajX, hev.1, hev.2.2.1, hev.2.2.2.2.1]
  have ht0 := tay1d_combSpline_zero 1 5 (3 / 32) (by norm_num)
  have htay0 : taylorModel nonconvexSplineObj 6 (trajX 0) (trajS 0) = -18 / 500 := by
    simp only [taylorModel_nonconvexSplineObj, trajX, trajS, mkVec4_zero, mkVec4_one, mkVec4_two,
      tay1d_zero, hev.2.2.1, hev.2.2.2.2.1]; unfold f0; rw [ht0.1]; norm_num
  have hgtay0 : ‖gradient (taylorModel nonconvexSplineObj 6 (trajX 0)) (trajS 0)‖ = 1 / 4 := by
    simp only [gradient_taylorModel_nonconvexSplineObj, trajX, trajS, mkVec4_zero, mkVec4_one,
      mkVec4_two, dtay1d_zero, hev.2.2.2.1, hev.2.2.2.2.2.1]; unfold f0; rw [ht0.2]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_euclid4]; norm_num)
  have hρ0 : (43 / 100 : ℝ) ≤ acceptanceRatio nonconvexSplineObj 6 (trajX 0) (trajS 0) := by
    rw [acceptanceRatio_def, hx0_add, hfx0, htay0]
    have hfx1 : nonconvexSplineObj (trajX 1) ≤ -15625 / 10 ^ 6 := by
      simp only [nonconvexSplineObj, trajX, mkVec4_zero, mkVec4_one, mkVec4_two, hev.2.2.1,
        hev.2.2.2.2.1]; linarith [hev.2.2.2.2.2.2.1]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0 - -18 / 500)]; linarith
  have hnotrej0 : ¬ ARpLSReject nonconvexSplineObj 6 100000 1 1 1 (43 / 100)
      (trajX 0) (trajS 0) (trajSigma 0) := by
    rw [arpLSReject_iff, arpLSRejectStep_iff, arpLSRejectGrad_iff]
    rintro (⟨_, hlt⟩ | hgt | hρlt)
    · rw [kappaSup_def, hg.1, hs0_norm, trajSigma] at hlt; norm_num at hlt
    · rw [kappaUpgrad_def, hx0_add, hg.1, hs0_norm, trajSigma] at hgt
      norm_num at hgt; linarith [hg.2.1.2]
    · linarith
  rw [isARpLSStepAt_iff]
  refine ⟨by rw [regModel_def, regModel_zero, hfx0, htay0, hg.1, hs0_norm, trajSigma]; norm_num,
    by rw [hgtay0, hg.1, hs0_norm, trajSigma]; norm_num, ?_⟩
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotrej0]
  exact ⟨hx0_add.symm, fun _ ↦ by dsimp [trajSigma]; norm_num,
    fun hlt ↦ absurd hlt (not_lt.mpr hρ0)⟩

private lemma spline_step_recoil_123 (j : Fin 3) :
    IsARpLSStepAt nonconvexSplineObj 6 (1 / 100) 100000 1 1 1 (1 / 20000)
      (101 / 100) (101 / 100) (43 / 100) (43 / 100) trajX trajS trajSigma (j.val + 1) := by
  have hev := f_eval_bounds; have hrec := recoil_eval_bounds; have hg := spline_grad_bounds
  have hs := spline_stepS_bounds j
  fin_cases j
  · have hadd : trajX 1 + trajS 1 = trajX 2 := by simpa using spline_traj_add 1
    have hr := tay1d_combSpline_one_recoil (lam := 1) (c := 5) (a := 3 / 32) (h := h0Val)
      (by norm_num) (by unfold h0Val; norm_num) (by unfold h0Val; norm_num)
    have ht1 := tay1d_combSpline_zero 0 (69 / 25) (1545 / 16384) (by norm_num)
    have ht_eq : nonconvexSplineObj (trajX 1) - taylorModel nonconvexSplineObj 6 (trajX 1)
        (trajS 1) = (f0 1 - f0 (1 - h0Val)) - 5 * h0Val ^ 7 := by
      simp only [taylorModel_nonconvexSplineObj, nonconvexSplineObj, trajX, trajS, mkVec4_zero,
        mkVec4_one, mkVec4_two, tay1d_zero, hev.2.2.1]; unfold f0 f1; rw [hr.1, ht1.1]; ring
    have hf_eq : nonconvexSplineObj (trajX 1) - nonconvexSplineObj (trajX 1 + trajS 1) =
        (f0 1 - f0 (1 - h0Val)) - f1 1 := by
      rw [hadd]; simp only [nonconvexSplineObj, trajX, mkVec4_zero, mkVec4_one, mkVec4_two,
        hev.2.2.1]; ring
    refine isARpLSStepAt_recoil 1 rfl rfl hadd hs.1 hs.2 1 5 (3 / 32) h0Val (by norm_num)
      ⟨by unfold h0Val; norm_num, by unfold h0Val; norm_num⟩
      (by have h := hrec.1.1; unfold f0 at h; linarith)
      (by have h := hrec.1.2.1; unfold f0 at h; linarith)
      (by linarith [hg.2.1.1]) (by linarith [hg.2.1.2]) (by linarith [hg.2.1.1, hg.2.2.1.2])
      ht_eq (by
        simp only [gradient_taylorModel_nonconvexSplineObj, trajX, trajS, mkVec4_zero, mkVec4_one,
          mkVec4_two, dtay1d_zero, hev.2.2.2.2.2.1]
        exact (norm_mkVec4_le_sum _ _ _ _).trans
          (by unfold f0 f1; rw [hr.2, ht1.2, zero_mul, abs_zero]; norm_num))
      (by linarith [ht_eq, hf_eq, hrec.1.2.1, hev.2.2.2.2.2.2.2.2.2.1,
        show 0 ≤ 5 * h0Val ^ 7 by unfold h0Val; positivity])
  · have hadd : trajX 2 + trajS 2 = trajX 3 := by simpa using spline_traj_add 2
    have hr := tay1d_combSpline_one_recoil (lam := 0) (c := 69 / 25) (a := 1545 / 16384)
      (h := h1Val) (by norm_num) (by unfold h1Val; norm_num) (by unfold h1Val; norm_num)
    have ht2 := tay1d_combSpline_zero 0 (1377 / 1000) (1545 / 16384) (by norm_num)
    have ht_eq : nonconvexSplineObj (trajX 2) - taylorModel nonconvexSplineObj 6 (trajX 2)
        (trajS 2) = (f1 1 - f1 (1 - h1Val)) - (69 / 25) * h1Val ^ 7 := by
      simp only [taylorModel_nonconvexSplineObj, nonconvexSplineObj, trajX, trajS, mkVec4_zero,
        mkVec4_one, mkVec4_two, tay1d_zero, hev.2.2.2.2.1]; unfold f1 f2; rw [hr.1, ht2.1]; ring
    have hf_eq : nonconvexSplineObj (trajX 2) - nonconvexSplineObj (trajX 2 + trajS 2) =
        (f1 1 - f1 (1 - h1Val)) - f2 1 := by
      rw [hadd]; simp only [nonconvexSplineObj, trajX, mkVec4_zero, mkVec4_one, mkVec4_two,
        hev.2.2.2.2.1]; ring
    refine isARpLSStepAt_recoil 2 rfl rfl hadd hs.1 hs.2 0 (69 / 25) (1545 / 16384) h1Val
      (by norm_num) ⟨by unfold h1Val; norm_num, by unfold h1Val; norm_num⟩
      (by have h := hrec.2.1.1; unfold f1 at h; linarith)
      (by have h := hrec.2.1.2.1; unfold f1 at h; linarith)
      (by linarith [hg.2.2.1.1]) (by linarith [hg.2.2.1.2]) (by linarith [hg.2.2.1.1, hg.2.2.2.1.2])
      ht_eq (by
        simp only [gradient_taylorModel_nonconvexSplineObj, trajX, trajS, mkVec4_zero, mkVec4_one,
          mkVec4_two, dtay1d_zero]
        exact (norm_mkVec4_le_sum _ _ _ _).trans
          (by unfold f1 f2; rw [hr.2, ht2.2, zero_mul, abs_zero]; linarith [hrec.1.1]))
      (by linarith [ht_eq, hf_eq, hrec.2.1.2.1, hev.2.2.2.2.2.2.2.2.2.2.2.2.1,
        show 0 ≤ (69 / 25) * h1Val ^ 7 by unfold h1Val; positivity])
  · have hadd : trajX 3 + trajS 3 = trajX 4 := by simpa using spline_traj_add 3
    have hr := tay1d_combSpline_one_recoil (lam := 0) (c := 1377 / 1000) (a := 1545 / 16384)
      (h := h2Val) (by norm_num) (by unfold h2Val; norm_num) (by unfold h2Val; norm_num)
    have ht_eq : nonconvexSplineObj (trajX 3) - taylorModel nonconvexSplineObj 6 (trajX 3)
        (trajS 3) = (f2 1 - f2 (1 - h2Val)) - (1377 / 1000) * h2Val ^ 7 := by
      simp only [taylorModel_nonconvexSplineObj, nonconvexSplineObj, trajX, trajS_three,
        mkVec4_zero, mkVec4_one, mkVec4_two, tay1d_zero]; unfold f2; rw [hr.1]; ring
    have hf_eq : nonconvexSplineObj (trajX 3) - nonconvexSplineObj (trajX 3 + trajS 3) =
        f2 1 - f2 (1 - h2Val) := by
      rw [hadd]; simp only [nonconvexSplineObj, trajX, mkVec4_zero, mkVec4_one, mkVec4_two]; ring
    refine isARpLSStepAt_recoil 3 rfl rfl hadd hs.1 hs.2 0 (1377 / 1000) (1545 / 16384) h2Val
      (by norm_num) ⟨by unfold h2Val; norm_num, by unfold h2Val; norm_num⟩
      (by have h := hrec.2.2.1; unfold f2 at h; linarith)
      (by have h := hrec.2.2.2.1; unfold f2 at h; linarith)
      (by linarith [hg.2.2.2.1.1]) (by linarith [hg.2.2.2.1.2])
      (by linarith [hg.2.2.2.1.1, hg.2.2.2.2]) ht_eq (by
        simp only [gradient_taylorModel_nonconvexSplineObj, trajX, trajS_three, mkVec4_zero,
          mkVec4_one, mkVec4_two, dtay1d_zero]
        exact (norm_mkVec4_le_sum _ _ _ _).trans
          (by unfold f2; rw [hr.2, abs_zero]; linarith [hrec.1.1, hrec.2.1.1]))
      (by linarith [ht_eq, hf_eq, hrec.2.2.2.1,
        show 0 ≤ (1377 / 1000) * h2Val ^ 7 by unfold h2Val; positivity])

private lemma spline_run_steps :
    IsARpLSRunUpTo nonconvexSplineObj 6 (1 / 100) 100000 1 1 1 (1 / 20000)
      (101 / 100) (101 / 100) (43 / 100) (43 / 100) trajX trajS trajSigma 4 ∧
    (∀ i ≤ 3, (1 : ℝ) ≤ ‖gradient nonconvexSplineObj (trajX i)‖) ∧
    (succFinset trajX trajS 3).card = 4 ∧ nonconvexSplineObj (trajX 0) = 0 ∧
    ‖gradient nonconvexSplineObj (trajX 0)‖ = 1 := by
  have hev := f_eval_bounds; have hg := spline_grad_bounds
  refine ⟨?_, ?_, ?_, by simp [nonconvexSplineObj, trajX, hev.1, hev.2.2.1, hev.2.2.2.2.1], hg.1⟩
  · rw [isARpLSRunUpTo_iff]; refine ⟨by rw [trajSigma]; norm_num, fun j hj ↦ ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact spline_step0
    · exact spline_step_recoil_123 0
    · exact spline_step_recoil_123 1
    · exact spline_step_recoil_123 2
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      linarith [hg.1, hg.2.1.1, hg.2.2.1.1, hg.2.2.2.1.1]
  · have heq : succFinset trajX trajS 3 = {0, 1, 2, 3} := by
      ext i; rw [mem_succFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hi, _⟩ ↦ by omega, fun h ↦ by
        rcases h with rfl | rfl | rfl | rfl
        · exact ⟨by omega, (spline_traj_add 0).symm⟩
        · exact ⟨by omega, (spline_traj_add 1).symm⟩
        · exact ⟨by omega, (spline_traj_add 2).symm⟩
        · exact ⟨by omega, (spline_traj_add 3).symm⟩⟩
    rw [heq]; decide

/-- On `EuclideanSpace ℝ (Fin 4)` with `p = 6`, `k = 3`, and `ε = 1`, all hypotheses of the
unconditional nonconvex successful-iteration theorem (`IsARpLSParameterSetting`, `ContDiff ℝ 6`,
`HasLocalSmoothIteratedFDeriv`, global lower bound, `HasLowerBoundedDirectionalTensors`,
`σMin ≤ σ 0`, `IsARpLSRunUpTo ... 4`, and `∀ i ≤ 3, ε ≤ ‖gradient f (x i)‖`) hold simultaneously
for a four-step accepted `AR6-LS` trajectory while the product-logarithm upper bound valid for
`ε ≤ Real.exp (-2)` is strictly violated. -/
theorem counterexample_nonconvex_succFinset_without_exp_neg_two :
    ∃ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
      (L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε fLow : ℝ)
      (M₀ M₁ : ℕ → ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin 4)) (σ : ℕ → ℝ) (k : ℕ),
      IsARpLSParameterSetting 6 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ∧
      ContDiff ℝ 6 f ∧
      HasLocalSmoothIteratedFDeriv f 6 L₀ L₁ δ ∧
      (∀ z, fLow ≤ f z) ∧
      HasLowerBoundedDirectionalTensors f 6 M₀ M₁ ∧
      σMin ≤ σ 0 ∧
      IsARpLSRunUpTo f 6 σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1) ∧
      (∀ i ≤ k, ε ≤ ‖gradient f (x i)‖) ∧
      (1 + Real.log (kappaUp 6 σMin ϑ ς θ₁ M₀ M₁) * |Real.log ε| / Real.log 2) *
          kappaStar 6 κθ θ₁ η₁ ς
            (sigmaMax 6 (σ 0) σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁) (f (x 0)) fLow *
          ε ^ (-(((6 : ℝ) + 1) / (6 : ℝ))) +
        (|Real.log ε| + Real.log ‖gradient f (x 0)‖) / Real.log 2 + 1 <
        ((succFinset x s k).card : ℝ) := by
  let M₀ : ℕ → ℝ := fun _ ↦ 30000000; let M₁ : ℕ → ℝ := fun _ ↦ 300000
  refine ⟨nonconvexSplineObj, 25200, 0, 10 ^ 20, 1 / 100, 100000, 1, 1, 1, 1 / 20000,
    101 / 100, 101 / 100, 43 / 100, 43 / 100, 1, -17 / 1000, M₀, M₁, trajX, trajS, trajSigma, 3,
    ?_⟩
  obtain ⟨hrun, hg_ge, hcard, hfx0, hg0⟩ := spline_run_steps
  refine ⟨by rw [isARpLSParameterSetting_iff]; norm_num, contDiff_nonconvexSplineObj,
    hasLocalSmoothIteratedFDeriv_nonconvexSplineObj, nonconvexSplineObj_ge,
    hasLowerBoundedDirectionalTensors_nonconvexSplineObj,
    by rw [trajSigma]; norm_num, hrun, hg_ge, ?_⟩
  rw [hcard, hfx0, hg0, Real.log_one, abs_zero, mul_zero, zero_div, add_zero, one_mul,
    Real.one_rpow, mul_one, zero_add, zero_div, add_zero]
  have hμ_div : muConst 6 (1 / 100) 1 M₀ M₁ ^ 6 / ((10 : ℝ) ^ 20) ^ 6 ≤ 1 :=
    (div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (muConst_pos 6 (1 / 100) 1 M₀ M₁).le muConst_nonconvex_le 6)
  have hσM : sigmaMax 6 (trajSigma 0) (1 / 100) 100000 1 1 (101 / 100) (43 / 100) 25200 0
      (10 ^ 20) M₀ M₁ = (101 / 100) * (25200 / (57 / 100)) := by
    rw [sigmaMax_def, trajSigma,
      show (25200 / 1 + 0) / (1 - 43 / 100 : ℝ) = 25200 / (57 / 100) by norm_num,
      max_eq_right (hμ_div.trans (by norm_num)),
      show ((25200 : ℝ) / 1 + 0) / 1 = 25200 by norm_num,
      show ((25200 : ℝ) / 1 + 0) / 100000 = 25200 / 100000 by norm_num,
      max_eq_right (by norm_num : (25200 : ℝ) ≤ 25200 / (57 / 100)),
      max_eq_right (by norm_num : (25200 / 100000 : ℝ) ≤ 25200 / (57 / 100)),
      max_eq_right (by norm_num : (180 : ℝ) ≤ 25200 / (57 / 100))]
  rw [hσM, kappaStar_def, kappaSup_def]
  have hpow_lt : (((6 + 1).factorial : ℝ) * (2 * ((1 + 1 : ℝ) / ((6).factorial : ℝ))) ^
        (((6 : ℝ) + 1) / (6 : ℝ)) *
      ((101 / 100 : ℝ) * (25200 / (57 / 100))) ^ ((1 : ℝ) / (6 : ℝ)) *
      (0 - -17 / 1000) / (43 / 100 * 1)) ^ 6 < (3 : ℝ) ^ 6 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast (_ ^ (((6 : ℝ) + 1) / (6 : ℝ))) 6, ← Real.rpow_mul (by positivity),
      show (((6 : ℝ) + 1) / (6 : ℝ)) * (6 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast,
      ← Real.rpow_natCast (_ ^ ((1 : ℝ) / (6 : ℝ))) 6, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / (6 : ℝ)) * (6 : ℕ) = 1 by norm_num, Real.rpow_one]; norm_num
  have hk_lt := lt_of_pow_lt_pow_left₀ 6 (by norm_num) hpow_lt
  norm_num at hk_lt ⊢; linarith

end TrajectoryAnalysis

end Papers.arxiv_2606_30225

end
