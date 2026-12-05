module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A Capacitary
   Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs",
   arXiv:2606.19650 (v1), https://arxiv.org/abs/2606.19650. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Positive-Part Algebra, Smooth $C^2$ Cutoff Calculus, and Discrete Power-Ratio Bound

This module develops the real-analytic cutoff and power-difference estimates used across the
formalization of Mohamed Jleli and Bessem Samet, *A Capacitary Approach to Semilinear Elliptic
Inequalities with Potentials on Weighted Graphs* (`arXiv:2606.19650v1`). All results are proved
from Mathlib under standard Lean axioms.

## Main declarations

- **Positive part**:
  `Papers.arxiv_2606_19650.posPart`, `Papers.arxiv_2606_19650.posPart_def`,
  `Papers.arxiv_2606_19650.posPart_zero`, `Papers.arxiv_2606_19650.posPart_nonneg`,
  `Papers.arxiv_2606_19650.le_posPart`, `Papers.arxiv_2606_19650.posPart_eq_zero_iff`,
  `Papers.arxiv_2606_19650.posPart_of_nonneg`, `Papers.arxiv_2606_19650.posPart_of_nonpos`,
  `Papers.arxiv_2606_19650.posPart_mono`, `Papers.arxiv_2606_19650.posPart_le_iff`.
- **Explicit quintic $C^2$ cutoff and Taylor bounds**:
  `Papers.arxiv_2606_19650.quinticCutoff`, `Papers.arxiv_2606_19650.quinticCutoff_def`,
  `Papers.arxiv_2606_19650.quinticCutoff_of_le_one`,
  `Papers.arxiv_2606_19650.quinticCutoff_of_two_le`,
  `Papers.arxiv_2606_19650.quinticCutoff_of_mem_Ioo`,
  `Papers.arxiv_2606_19650.quinticCutoff_nonneg`,
  `Papers.arxiv_2606_19650.quinticCutoff_le_one`,
  `Papers.arxiv_2606_19650.contDiff_quinticCutoff`,
  `Papers.arxiv_2606_19650.contDiffOn_quinticCutoff_Ici`,
  `Papers.arxiv_2606_19650.deriv_quinticCutoff_of_le_one`,
  `Papers.arxiv_2606_19650.deriv_quinticCutoff_of_two_le`,
  `Papers.arxiv_2606_19650.deriv_quinticCutoff_nonpos`,
  `Papers.arxiv_2606_19650.abs_deriv_quinticCutoff_le`,
  `Papers.arxiv_2606_19650.abs_deriv_deriv_quinticCutoff_le`,
  `Papers.arxiv_2606_19650.quinticCutoff_sub_le`.
- **General $C^2([0, \infty))$ cutoff difference bounds and discrete power-ratio inequality**:
  `Papers.arxiv_2606_19650.exists_deriv_bounds_of_contDiffOn_Ici`,
  `Papers.arxiv_2606_19650.abs_rpow_add_one_sub_div_add_le`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2606.19650v1`):
- Section 1 and Section 3: positive part $f^+ = \max\{f, 0\}$
  appearing in the capacitary Laplacian upper bounds and test-function constructions, together
  with the concrete $C^2$ radial cutoff profile `quinticCutoff` witnessing the cutoff hypotheses.
- Section 5 (`\label{sec5}`, `\eqref{esteta1}`, `\eqref{esteta2}`, `\eqref{esteta3}`): global
  first-difference and symmetric second-difference bounds for arbitrary
  $\eta \in C^2([0, \infty))$ equal to $1$ on $[0, 1]$ and $0$ on $[2, \infty)$, plus the
  one-sided quadratic remainder estimate for `quinticCutoff`.
- Section 6: discrete power-difference ratio bound
  $|(n + 1)^p - n^p| / ((n + 1)^p + n^p) \le p / n$ for $p > 0$ and $n \ge 1$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2606_19650

/-- The positive part $t^+ = \max\{t, 0\}$ of a real number. -/
def posPart (t : ℝ) : ℝ := max t 0

lemma posPart_def (t : ℝ) : posPart t = max t 0 := rfl

@[simp, grind =] lemma posPart_zero : posPart 0 = 0 := max_self 0

lemma posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_right t 0

lemma le_posPart (t : ℝ) : t ≤ posPart t := le_max_left t 0

@[simp, grind =] lemma posPart_eq_zero_iff {t : ℝ} : posPart t = 0 ↔ t ≤ 0 := max_eq_right_iff

lemma posPart_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPart t = t := max_eq_left ht

lemma posPart_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPart t = 0 := max_eq_right ht

lemma posPart_mono : Monotone posPart := fun _ _ h ↦ max_le_max_right 0 h

lemma posPart_le_iff {t c : ℝ} : posPart t ≤ c ↔ t ≤ c ∧ 0 ≤ c := max_le_iff

/-- Explicit globally $C^2$ quintic cutoff function equal to $1$ on $(-\infty, 1]$, equal to $0$
on $[2, \infty)$, and given by $1 - 10(t - 1)^3 + 15(t - 1)^4 - 6(t - 1)^5$ on $(1, 2)$. -/
noncomputable def quinticCutoff (t : ℝ) : ℝ :=
  if t ≤ 1 then 1
  else if 2 ≤ t then 0
  else 1 - 10 * (t - 1) ^ 3 + 15 * (t - 1) ^ 4 - 6 * (t - 1) ^ 5

lemma quinticCutoff_def (t : ℝ) :
    quinticCutoff t =
      if t ≤ 1 then 1
      else if 2 ≤ t then 0
      else 1 - 10 * (t - 1) ^ 3 + 15 * (t - 1) ^ 4 - 6 * (t - 1) ^ 5 := rfl

/-- `quinticCutoff t = 1` for all $t \le 1$. -/
theorem quinticCutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : quinticCutoff t = 1 := by
  rw [quinticCutoff_def]; split_ifs; linarith

/-- `quinticCutoff t = 0` for all $t \ge 2$. -/
theorem quinticCutoff_of_two_le {t : ℝ} (ht : 2 ≤ t) : quinticCutoff t = 0 := by
  rw [quinticCutoff_def]; split_ifs <;> linarith

/-- On $(1, 2)$, `quinticCutoff` is given by $1 - 10(t - 1)^3 + 15(t - 1)^4 - 6(t - 1)^5$. -/
theorem quinticCutoff_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (1 : ℝ) 2) :
    quinticCutoff t = 1 - 10 * (t - 1) ^ 3 + 15 * (t - 1) ^ 4 - 6 * (t - 1) ^ 5 := by
  rw [quinticCutoff_def]; split_ifs <;> linarith [ht.1, ht.2]

/-- `quinticCutoff` is everywhere nonnegative. -/
theorem quinticCutoff_nonneg (t : ℝ) : 0 ≤ quinticCutoff t := by
  rw [quinticCutoff_def]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hfac : 1 - 10 * (t - 1) ^ 3 + 15 * (t - 1) ^ 4 - 6 * (t - 1) ^ 5 =
        (2 - t) ^ 3 * (1 + 3 * (t - 1) + 6 * (t - 1) ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith [sq_nonneg (t - 1)])

/-- `quinticCutoff` is bounded above by $1$ everywhere. -/
theorem quinticCutoff_le_one (t : ℝ) : quinticCutoff t ≤ 1 := by
  rw [quinticCutoff_def]
  split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · have hfac : 1 - (1 - 10 * (t - 1) ^ 3 + 15 * (t - 1) ^ 4 - 6 * (t - 1) ^ 5) =
        (t - 1) ^ 3 * (6 * (t - 9 / 4) ^ 2 + 5 / 8) := by ring
    have hnn : 0 ≤ (t - 1) ^ 3 * (6 * (t - 9 / 4) ^ 2 + 5 / 8) :=
      mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
    linarith

private noncomputable def quinticCutoffDeriv1 (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if 2 ≤ t then 0 else -30 * (t - 1) ^ 2 * (2 - t) ^ 2

private noncomputable def quinticCutoffDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if 2 ≤ t then 0 else -60 * (t - 1) * (2 - t) * (3 - 2 * t)

private lemma hasDerivAt_threePiece {F gL gM gR F' gL' gM' gR' : ℝ → ℝ}
    (hFL : ∀ t ≤ 1, F t = gL t) (hFM : ∀ t ∈ Set.Icc (1 : ℝ) 2, F t = gM t)
    (hFR : ∀ t, 2 ≤ t → F t = gR t)
    (hF'L : ∀ t ≤ 1, F' t = gL' t) (hF'M : ∀ t ∈ Set.Icc (1 : ℝ) 2, F' t = gM' t)
    (hF'R : ∀ t, 2 ≤ t → F' t = gR' t)
    (hdL : ∀ t, HasDerivAt gL (gL' t) t) (hdM : ∀ t, HasDerivAt gM (gM' t) t)
    (hdR : ∀ t, HasDerivAt gR (gR' t) t) :
    ∀ t, HasDerivAt F (F' t) t := by
  intro t
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · rw [hF'L t ht1.le]
    refine (hdL t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht1] with y hy
    exact hFL y hy.le
  · have hleft : HasDerivWithinAt F (F' 1) (Set.Iic 1) 1 := by
      rw [hF'L 1 le_rfl]
      exact (hdL 1).hasDerivWithinAt.congr (fun y hy ↦ hFL y hy) (hFL 1 le_rfl)
    have hright : HasDerivWithinAt F (F' 1) (Set.Ici 1) 1 := by
      rw [hF'M 1 ⟨le_rfl, by norm_num⟩]
      refine (hdM 1).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hFM 1 ⟨le_rfl, by norm_num⟩)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with y hy1 hy2
      exact hFM y ⟨hy2, hy1.le⟩
    exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := (1 : ℝ)) ▸ hleft.union hright)
  · rcases lt_trichotomy t 2 with ht2 | rfl | ht2
    · rw [hF'M t ⟨ht1.le, ht2.le⟩]
      refine (hdM t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht1 ht2] with y hy
      exact hFM y ⟨hy.1.le, hy.2.le⟩
    · have hleft : HasDerivWithinAt F (F' 2) (Set.Iic 2) 2 := by
        rw [hF'M 2 ⟨by norm_num, le_rfl⟩]
        refine (hdM 2).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hFM 2 ⟨by norm_num, le_rfl⟩)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          self_mem_nhdsWithin] with y hy1 hy2
        exact hFM y ⟨hy1.le, hy2⟩
      have hright : HasDerivWithinAt F (F' 2) (Set.Ici 2) 2 := by
        rw [hF'R 2 le_rfl]
        exact (hdR 2).hasDerivWithinAt.congr (fun y hy ↦ hFR y hy) (hFR 2 le_rfl)
      exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := (2 : ℝ)) ▸ hleft.union hright)
    · rw [hF'R t ht2.le]
      refine (hdR t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht2] with y hy
      exact hFR y hy.le

private lemma hasDerivAt_quinticPoly (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - 10 * (s - 1) ^ 3 + 15 * (s - 1) ^ 4 - 6 * (s - 1) ^ 5)
      (-30 * (t - 1) ^ 2 * (2 - t) ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h3 := (hd.pow 3).const_mul 10
  have h4 := (hd.pow 4).const_mul 15
  have h5 := (hd.pow 5).const_mul 6
  have hcomb := (((hasDerivAt_const t (1 : ℝ)).sub h3).add h4).sub h5
  convert hcomb using 1
  ring

private lemma hasDerivAt_quinticPolyDeriv1 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -30 * (s - 1) ^ 2 * (2 - s) ^ 2)
      (-60 * (t - 1) * (2 - t) * (3 - 2 * t)) t := by
  have heq : (fun s : ℝ ↦ -30 * (s - 1) ^ 2 * (2 - s) ^ 2) =
      fun s : ℝ ↦ -30 * (s - 1) ^ 2 + 60 * (s - 1) ^ 3 - 30 * (s - 1) ^ 4 := by
    ext s; ring
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h2 := (hd.pow 2).const_mul (-30)
  have h3 := (hd.pow 3).const_mul 60
  have h4 := (hd.pow 4).const_mul 30
  have hcomb := (h2.add h3).sub h4
  convert hcomb using 1
  ring

private lemma hasDerivAt_quinticCutoff (t : ℝ) :
    HasDerivAt quinticCutoff (quinticCutoffDeriv1 t) t := by
  refine hasDerivAt_threePiece
    (gL := fun _ ↦ 1)
    (gM := fun s ↦ 1 - 10 * (s - 1) ^ 3 + 15 * (s - 1) ^ 4 - 6 * (s - 1) ^ 5)
    (gR := fun _ ↦ 0)
    (gL' := fun _ ↦ 0)
    (gM' := fun s ↦ -30 * (s - 1) ^ 2 * (2 - s) ^ 2)
    (gR' := fun _ ↦ 0)
    (fun s hs ↦ quinticCutoff_of_le_one hs)
    (fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | h1
      · norm_num [quinticCutoff_of_le_one]
      · rcases eq_or_lt_of_le hs.2 with rfl | h2
        · norm_num [quinticCutoff_of_two_le]
        · exact quinticCutoff_of_mem_Ioo ⟨h1, h2⟩)
    (fun s hs ↦ quinticCutoff_of_two_le hs)
    (fun s hs ↦ by dsimp [quinticCutoffDeriv1]; split_ifs; linarith)
    (fun s hs ↦ by
      dsimp [quinticCutoffDeriv1]
      rcases eq_or_lt_of_le hs.1 with rfl | h1
      · norm_num
      · rcases eq_or_lt_of_le hs.2 with rfl | h2
        · norm_num
        · split_ifs <;> linarith)
    (fun s hs ↦ by dsimp [quinticCutoffDeriv1]; split_ifs <;> linarith)
    (fun s ↦ hasDerivAt_const s 1)
    hasDerivAt_quinticPoly
    (fun s ↦ hasDerivAt_const s 0) t

private lemma deriv_quinticCutoff_eq : deriv quinticCutoff = quinticCutoffDeriv1 :=
  funext fun t ↦ (hasDerivAt_quinticCutoff t).deriv

private lemma hasDerivAt_quinticCutoffDeriv1 (t : ℝ) :
    HasDerivAt quinticCutoffDeriv1 (quinticCutoffDeriv2 t) t := by
  refine hasDerivAt_threePiece
    (gL := fun _ ↦ 0)
    (gM := fun s ↦ -30 * (s - 1) ^ 2 * (2 - s) ^ 2)
    (gR := fun _ ↦ 0)
    (gL' := fun _ ↦ 0)
    (gM' := fun s ↦ -60 * (s - 1) * (2 - s) * (3 - 2 * s))
    (gR' := fun _ ↦ 0)
    (fun s hs ↦ by dsimp [quinticCutoffDeriv1]; split_ifs; linarith)
    (fun s hs ↦ by
      dsimp [quinticCutoffDeriv1]
      rcases eq_or_lt_of_le hs.1 with rfl | h1
      · norm_num
      · rcases eq_or_lt_of_le hs.2 with rfl | h2
        · norm_num
        · split_ifs <;> linarith)
    (fun s hs ↦ by dsimp [quinticCutoffDeriv1]; split_ifs <;> linarith)
    (fun s hs ↦ by dsimp [quinticCutoffDeriv2]; split_ifs; linarith)
    (fun s hs ↦ by
      dsimp [quinticCutoffDeriv2]
      rcases eq_or_lt_of_le hs.1 with rfl | h1
      · norm_num
      · rcases eq_or_lt_of_le hs.2 with rfl | h2
        · norm_num
        · split_ifs <;> linarith)
    (fun s hs ↦ by dsimp [quinticCutoffDeriv2]; split_ifs <;> linarith)
    (fun s ↦ hasDerivAt_const s 0)
    hasDerivAt_quinticPolyDeriv1
    (fun s ↦ hasDerivAt_const s 0) t

private lemma deriv_deriv_quinticCutoff_eq :
    deriv (deriv quinticCutoff) = quinticCutoffDeriv2 := by
  rw [deriv_quinticCutoff_eq]
  exact funext fun t ↦ (hasDerivAt_quinticCutoffDeriv1 t).deriv

private lemma continuous_quinticCutoffDeriv2 : Continuous quinticCutoffDeriv2 := by
  have h1 : ContinuousOn quinticCutoffDeriv2 (Set.Iic 1) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by
      have ht' : t ≤ 1 := ht
      dsimp [quinticCutoffDeriv2]; split_ifs; linarith
  have h2 : ContinuousOn quinticCutoffDeriv2 (Set.Ici 1) := by
    have h2L : ContinuousOn quinticCutoffDeriv2 (Set.Icc 1 2) := by
      refine Continuous.continuousOn (by continuity :
        Continuous (fun t : ℝ ↦ -60 * (t - 1) * (2 - t) * (3 - 2 * t))) |>.congr fun t ht ↦ ?_
      dsimp [quinticCutoffDeriv2]
      rcases eq_or_lt_of_le ht.1 with rfl | hlt1
      · norm_num
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
        · norm_num
        · split_ifs <;> linarith
    have h2R : ContinuousOn quinticCutoffDeriv2 (Set.Ici 2) :=
      (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by
        have ht' : 2 ≤ t := ht
        dsimp [quinticCutoffDeriv2]; split_ifs <;> linarith
    have hunion : Set.Icc (1 : ℝ) 2 ∪ Set.Ici 2 = Set.Ici 1 := by
      ext t; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h ↦ h.elim And.left fun h2 ↦ by linarith,
        fun h ↦ (le_total t 2).imp (fun ht ↦ ⟨h, ht⟩) id⟩
    rw [← hunion]
    exact h2L.union_of_isClosed h2R isClosed_Icc isClosed_Ici
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- The quintic cutoff function `quinticCutoff` is globally $C^2$ on $\mathbb{R}$. -/
theorem contDiff_quinticCutoff : ContDiff ℝ 2 quinticCutoff := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t ↦ (hasDerivAt_quinticCutoff t).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨?_, ?_⟩
  · rw [deriv_quinticCutoff_eq]
    exact fun t ↦ (hasDerivAt_quinticCutoffDeriv1 t).differentiableAt
  · rw [deriv_deriv_quinticCutoff_eq]
    exact continuous_quinticCutoffDeriv2

/-- Restriction of `contDiff_quinticCutoff` to $[0, \infty)$. -/
theorem contDiffOn_quinticCutoff_Ici : ContDiffOn ℝ 2 quinticCutoff (Set.Ici 0) :=
  contDiff_quinticCutoff.contDiffOn

/-- `deriv quinticCutoff t = 0` for all $t \le 1$. -/
theorem deriv_quinticCutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : deriv quinticCutoff t = 0 := by
  rw [deriv_quinticCutoff_eq]
  dsimp [quinticCutoffDeriv1]
  split_ifs; linarith

/-- `deriv quinticCutoff t = 0` for all $t \ge 2$. -/
theorem deriv_quinticCutoff_of_two_le {t : ℝ} (ht : 2 ≤ t) : deriv quinticCutoff t = 0 := by
  rw [deriv_quinticCutoff_eq]
  dsimp [quinticCutoffDeriv1]
  split_ifs <;> linarith

/-- `quinticCutoff` has nonpositive first derivative everywhere on $\mathbb{R}$. -/
theorem deriv_quinticCutoff_nonpos (t : ℝ) : deriv quinticCutoff t ≤ 0 := by
  rw [deriv_quinticCutoff_eq]
  dsimp [quinticCutoffDeriv1]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · nlinarith [mul_nonneg (sq_nonneg (t - 1)) (sq_nonneg (2 - t))]

/-- Uniform first-derivative bound $|\eta'(t)| \le 2$ for `quinticCutoff`. -/
theorem abs_deriv_quinticCutoff_le (t : ℝ) : |deriv quinticCutoff t| ≤ 2 := by
  rw [deriv_quinticCutoff_eq]
  dsimp [quinticCutoffDeriv1]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hprod : 0 ≤ (t - 1) * (2 - t) := mul_nonneg (by linarith) (by linarith)
    have hprod_le : (t - 1) * (2 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 3 / 2)]
    have hsq : (t - 1) ^ 2 * (2 - t) ^ 2 ≤ 1 / 16 := by
      have : ((t - 1) * (2 - t)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        nlinarith [hprod, hprod_le]
      linarith [show ((t - 1) * (2 - t)) ^ 2 = (t - 1) ^ 2 * (2 - t) ^ 2 by ring]
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (sq_nonneg (t - 1)) (sq_nonneg (2 - t))])]
    linarith

/-- Uniform second-derivative bound $|\eta''(t)| \le 10$ for `quinticCutoff`. -/
theorem abs_deriv_deriv_quinticCutoff_le (t : ℝ) : |deriv (deriv quinticCutoff) t| ≤ 10 := by
  rw [deriv_deriv_quinticCutoff_eq]
  dsimp [quinticCutoffDeriv2]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · let u : ℝ := t - 3 / 2
    have hu : u ^ 2 ≤ 1 / 4 := by
      have : (t - 1) * (2 - t) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      nlinarith [show u = t - 3 / 2 from rfl]
    have hsq : (-60 * (t - 1) * (2 - t) * (3 - 2 * t)) ^ 2 ≤ 10 ^ 2 := by
      have hid : 100 / 3 - (-60 * (t - 1) * (2 - t) * (3 - 2 * t)) ^ 2 =
          (100 / 3) * (1 - 12 * u ^ 2) ^ 2 * (1 - 3 * u ^ 2) := by
        dsimp [u]; ring
      have hrem : 0 ≤ (100 / 3) * (1 - 12 * u ^ 2) ^ 2 * (1 - 3 * u ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))

private lemma sub_deriv_mul_le_of_abs_deriv_deriv_le {f : ℝ → ℝ} {M : ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (hM : ∀ x, |deriv (deriv f) x| ≤ M) (a b : ℝ) :
    |f b - f a - deriv f a * (b - a)| ≤ (M / 2) * (b - a) ^ 2 := by
  have hbound : ∀ {g : ℝ → ℝ}, Differentiable ℝ g → Differentiable ℝ (deriv g) →
      (∀ x, -M ≤ deriv (deriv g) x) →
        0 ≤ g b - g a - deriv g a * (b - a) + (M / 2) * (b - a) ^ 2 := by
    intro g hg1 hg2 hlow
    let φ : ℝ → ℝ := fun x ↦ g x - g a - deriv g a * (x - a) + (M / 2) * (x - a) ^ 2
    let φ' : ℝ → ℝ := fun x ↦ deriv g x - deriv g a + M * (x - a)
    have hdφ : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦ by
      have h1 : HasDerivAt (fun s ↦ g s - g a) (deriv g x) x :=
        (hg1 x).hasDerivAt.sub_const (g a)
      have h2 : HasDerivAt (fun s ↦ deriv g a * (s - a)) (deriv g a * 1) x :=
        ((hasDerivAt_id x).sub_const a).const_mul (deriv g a)
      have h3 : HasDerivAt (fun s ↦ (M / 2) * (s - a) ^ 2)
          ((M / 2) * ((2 : ℕ) * (id x - a) ^ (2 - 1) * 1)) x :=
        (((hasDerivAt_id x).sub_const a).pow 2).const_mul (M / 2)
      have hcomb : HasDerivAt φ
          ((deriv g x - deriv g a * 1) + (M / 2) * ((2 : ℕ) * (id x - a) ^ (2 - 1) * 1)) x :=
        ((h1.sub h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      convert hcomb using 1
      dsimp [φ']
      ring
    have hdφ' : ∀ x, HasDerivAt φ' (deriv (deriv g) x + M) x := fun x ↦ by
      have h1 : HasDerivAt (fun s ↦ deriv g s - deriv g a) (deriv (deriv g) x) x :=
        (hg2 x).hasDerivAt.sub_const (deriv g a)
      have h2 : HasDerivAt (fun s ↦ M * (s - a)) (M * 1) x :=
        ((hasDerivAt_id x).sub_const a).const_mul M
      have hcomb : HasDerivAt φ' (deriv (deriv g) x + M * 1) x :=
        (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      simpa using hcomb
    have hmono : Monotone φ' := monotone_of_deriv_nonneg
      (fun x ↦ (hdφ' x).differentiableAt)
      (fun x ↦ by rw [(hdφ' x).deriv]; linarith [hlow x])
    have hφa : φ a = 0 := by simp [φ]
    have hφ'a : φ' a = 0 := by simp [φ']
    rcases le_total a b with hab | hba
    · have hmonOn : MonotoneOn φ (Set.Ici a) :=
        monotoneOn_of_deriv_nonneg (convex_Ici a)
          (fun x _ ↦ (hdφ x).differentiableAt.continuousAt.continuousWithinAt)
          (fun x _ ↦ (hdφ x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hdφ x).deriv]
            exact hφ'a ▸ hmono (interior_subset hx))
      have := hmonOn (le_rfl : a ∈ Set.Ici a) hab hab
      rwa [hφa] at this
    · have hantOn : AntitoneOn φ (Set.Iic a) :=
        antitoneOn_of_deriv_nonpos (convex_Iic a)
          (fun x _ ↦ (hdφ x).differentiableAt.continuousAt.continuousWithinAt)
          (fun x _ ↦ (hdφ x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hdφ x).deriv]
            exact hφ'a ▸ hmono (interior_subset hx))
      have := hantOn hba (le_rfl : a ∈ Set.Iic a) hba
      rwa [hφa] at this
  have hpos := hbound hf1 hf2 fun x ↦ (abs_le.mp (hM x)).1
  have hdneg1 : Differentiable ℝ (-f) := hf1.neg
  have hderiv_neg : deriv (-f) = -deriv f := funext fun x ↦ deriv.neg
  have hdneg2 : Differentiable ℝ (deriv (-f)) := by rw [hderiv_neg]; exact hf2.neg
  have hneg := hbound hdneg1 hdneg2 fun x ↦ by
    rw [hderiv_neg, deriv.neg]
    linarith [(abs_le.mp (hM x)).2]
  simp only [Pi.neg_apply, hderiv_neg] at hneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One-sided second-order bound for `quinticCutoff`: for all $a, b \in \mathbb{R}$,
$\eta(a) - \eta(b) \le (-\eta'(a))(b - a) + 5(b - a)^2$. -/
theorem quinticCutoff_sub_le (a b : ℝ) :
    quinticCutoff a - quinticCutoff b ≤
      (-deriv quinticCutoff a) * (b - a) + 5 * (b - a) ^ 2 := by
  have hd2 : Differentiable ℝ (deriv quinticCutoff) := by
    rw [deriv_quinticCutoff_eq]
    exact fun t ↦ (hasDerivAt_quinticCutoffDeriv1 t).differentiableAt
  have h := sub_deriv_mul_le_of_abs_deriv_deriv_le
    (fun t ↦ (hasDerivAt_quinticCutoff t).differentiableAt) hd2
    abs_deriv_deriv_quinticCutoff_le a b
  linarith [(abs_le.mp h).1]

/-- **General $C^2([0, \infty))$ cutoff first- and second-difference bounds**: for every
$\eta \in C^2([0, \infty))$ equal to $1$ on $[0, 1]$ and $0$ on $[2, \infty)$, there exist
$M_1 > 0$ and $M_2 > 0$ such that $|\eta(b) - \eta(a)| \le M_1 |b - a|$ for all $a, b \ge 0$ and
$|\eta(t + h) - 2\eta(t) + \eta(t - h)| \le M_2 h^2$ for all $t \ge h \ge 0$. -/
theorem exists_deriv_bounds_of_contDiffOn_Ici {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η (Set.Ici 0))
    (hη_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = 1)
    (hη_zero : ∀ t, 2 ≤ t → η t = 0) :
    ∃ M₁ > 0, ∃ M₂ > 0,
      (∀ a, 0 ≤ a → ∀ b, 0 ≤ b → |η b - η a| ≤ M₁ * |b - a|) ∧
      (∀ t h, 0 ≤ h → h ≤ t → |η (t + h) - 2 * η t + η (t - h)| ≤ M₂ * h ^ 2) := by
  let ηExt : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 1 else η t
  have hExt_eq : ∀ t, 0 ≤ t → ηExt t = η t := fun t ht ↦ by
    dsimp [ηExt]
    split_ifs with hle
    · exact (hη_one t ⟨ht, by linarith⟩).symm
    · rfl
  have hExt_lt_one : ∀ t < 1, ηExt t = 1 := fun t ht ↦ by
    dsimp [ηExt]
    split_ifs with hle
    · rfl
    · exact hη_one t ⟨by linarith, ht.le⟩
  have hExt_gt_two : ∀ t > 2, ηExt t = 0 := fun t ht ↦ by
    dsimp [ηExt]
    split_ifs with hle
    · linarith
    · exact hη_zero t ht.le
  have hContDiff : ContDiff ℝ 2 ηExt := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 1
    · refine (contDiff_const (c := (1 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact hExt_lt_one y hy
    · have hxpos : 0 < x := by linarith
      have hOn : ContDiffOn ℝ 2 ηExt (Set.Ioi 0) :=
        (hη.mono Set.Ioi_subset_Ici_self).congr fun y hy ↦ hExt_eq y hy.le
      exact hOn.contDiffAt (Ioi_mem_nhds hxpos)
  have hstep1 := (contDiff_succ_iff_deriv (n := 1)).mp hContDiff
  have hd1 : Differentiable ℝ ηExt := hstep1.1
  have hstep2 := contDiff_one_iff_deriv.mp hstep1.2.2
  have hd2 : Differentiable ℝ (deriv ηExt) := hstep2.1
  have hcont2 : Continuous (deriv (deriv ηExt)) := hstep2.2
  have hcont1 : Continuous (deriv ηExt) := hd2.continuous
  have hd1_zero_lt : ∀ x < 1, deriv ηExt x = 0 := fun x hx ↦ by
    have hev : ηExt =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using hExt_lt_one y hy
    simpa using hev.deriv_eq
  have hd1_zero_gt : ∀ x > 2, deriv ηExt x = 0 := fun x hx ↦ by
    have hev : ηExt =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hExt_gt_two y hy
    simpa using hev.deriv_eq
  have hd2_zero_lt : ∀ x < 1, deriv (deriv ηExt) x = 0 := fun x hx ↦ by
    have hev : deriv ηExt =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using hd1_zero_lt y hy
    simpa using hev.deriv_eq
  have hd2_zero_gt : ∀ x > 2, deriv (deriv ηExt) x = 0 := fun x hx ↦ by
    have hev : deriv ηExt =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hd1_zero_gt y hy
    simpa using hev.deriv_eq
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 : ℝ) 2) hcont1.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 : ℝ) 2) hcont2.continuousOn
  let M₁ : ℝ := max C₁ 1
  let M₂ : ℝ := max C₂ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right C₂ 1)
  have hbound1 : ∀ x, |deriv ηExt x| ≤ M₁ := fun x ↦ by
    by_cases hx1 : x < 1
    · rw [hd1_zero_lt x hx1, abs_zero]; exact hM₁_pos.le
    · by_cases hx2 : 2 < x
      · rw [hd1_zero_gt x hx2, abs_zero]; exact hM₁_pos.le
      · exact (Real.norm_eq_abs _ ▸ hC₁ x ⟨not_lt.mp hx1, not_lt.mp hx2⟩).trans (le_max_left C₁ 1)
  have hbound2 : ∀ x, |deriv (deriv ηExt) x| ≤ M₂ := fun x ↦ by
    by_cases hx1 : x < 1
    · rw [hd2_zero_lt x hx1, abs_zero]; exact hM₂_pos.le
    · by_cases hx2 : 2 < x
      · rw [hd2_zero_gt x hx2, abs_zero]; exact hM₂_pos.le
      · exact (Real.norm_eq_abs _ ▸ hC₂ x ⟨not_lt.mp hx1, not_lt.mp hx2⟩).trans (le_max_left C₂ 1)
  refine ⟨M₁, hM₁_pos, M₂, hM₂_pos, ?_, ?_⟩
  · intro a ha b hb
    rw [← hExt_eq a ha, ← hExt_eq b hb, ← Real.norm_eq_abs, ← Real.norm_eq_abs (b - a)]
    exact convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hd1 x)
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hbound1 x) trivial trivial
  · intro t h hh hth
    have ht0 : 0 ≤ t := le_trans hh hth
    have hadd0 : 0 ≤ t + h := add_nonneg ht0 hh
    have hsub0 : 0 ≤ t - h := sub_nonneg.mpr hth
    rw [← hExt_eq (t + h) hadd0, ← hExt_eq t ht0, ← hExt_eq (t - h) hsub0]
    have hplus := sub_deriv_mul_le_of_abs_deriv_deriv_le hd1 hd2 hbound2 t (t + h)
    have hminus := sub_deriv_mul_le_of_abs_deriv_deriv_le hd1 hd2 hbound2 t (t - h)
    have htri : |ηExt (t + h) - 2 * ηExt t + ηExt (t - h)| ≤
        |ηExt (t + h) - ηExt t - deriv ηExt t * ((t + h) - t)| +
          |ηExt (t - h) - ηExt t - deriv ηExt t * ((t - h) - t)| := by
      have hid : ηExt (t + h) - 2 * ηExt t + ηExt (t - h) =
          (ηExt (t + h) - ηExt t - deriv ηExt t * ((t + h) - t)) +
            (ηExt (t - h) - ηExt t - deriv ηExt t * ((t - h) - t)) := by ring
      rw [hid]
      exact abs_add_le _ _
    have hsum : |ηExt (t + h) - ηExt t - deriv ηExt t * ((t + h) - t)| +
        |ηExt (t - h) - ηExt t - deriv ηExt t * ((t - h) - t)| ≤ M₂ * h ^ 2 := by
      have hp : (M₂ / 2) * ((t + h) - t) ^ 2 = (M₂ / 2) * h ^ 2 := by ring
      have hm : (M₂ / 2) * ((t - h) - t) ^ 2 = (M₂ / 2) * h ^ 2 := by ring
      linarith
    exact htri.trans hsum

/-- **Power-difference ratio inequality**: for every $p > 0$ and integer $n \ge 1$,
$\frac{|(n + 1)^p - n^p|}{(n + 1)^p + n^p} \le \frac{p}{n}$. -/
theorem abs_rpow_add_one_sub_div_add_le {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    |((n : ℝ) + 1) ^ p - (n : ℝ) ^ p| / (((n : ℝ) + 1) ^ p + (n : ℝ) ^ p) ≤ p / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hle : (n : ℝ) ^ p ≤ ((n : ℝ) + 1) ^ p :=
    Real.rpow_le_rpow hn_pos.le (by linarith) hp.le
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  let r : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hr_pos : 0 < r := div_pos hn1_pos hn_pos
  have hr_ge : 1 ≤ r := by
    dsimp [r]
    rw [one_le_div hn_pos]
    linarith
  let u : ℝ := p * Real.log r
  have hu_nonneg : 0 ≤ u := mul_nonneg hp.le (Real.log_nonneg hr_ge)
  have hu_le : u ≤ p / (n : ℝ) := by
    have hlog : Real.log r ≤ 1 / (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hr_pos
      have hsub : r - 1 = 1 / (n : ℝ) := by
        dsimp [r]; field_simp [hn_pos.ne']; ring
      linarith
    calc u = p * Real.log r := rfl
      _ ≤ p * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog hp.le
      _ = p / (n : ℝ) := mul_one_div p (n : ℝ)
  have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
  have hrpow : ((n : ℝ) + 1) ^ p = (n : ℝ) ^ p * Real.exp u := by
    have hdiv : ((n : ℝ) + 1) ^ p / (n : ℝ) ^ p = Real.exp u := by
      rw [← Real.div_rpow hn1_pos.le hn_pos.le, Real.rpow_def_of_pos hr_pos]
      dsimp [u, r]
      ring_nf
    linarith [(div_eq_iff hnp_pos.ne').mp hdiv]
  have hquot : (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) / (((n : ℝ) + 1) ^ p + (n : ℝ) ^ p) =
      (Real.exp u - 1) / (Real.exp u + 1) := by
    rw [hrpow]
    have hexp_pos : 0 < Real.exp u + 1 := by positivity
    field_simp [hnp_pos.ne', hexp_pos.ne']
  rw [hquot]
  have hexp_bound : Real.exp u - 1 ≤ u * (Real.exp u + 1) := by
    have h1 := Real.add_one_le_exp (-u)
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    nlinarith [Real.exp_pos u, hu_nonneg]
  have hdiv_le : (Real.exp u - 1) / (Real.exp u + 1) ≤ u :=
    (div_le_iff₀ (by positivity)).mpr hexp_bound
  exact hdiv_le.trans hu_le

end Papers.arxiv_2606_19650
