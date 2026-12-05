module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.Defs
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The $6k$-Gon Construction: Definitions, Periodicity, and Same-Block Invariance

This module defines the regular unit-diameter $6k$-gon $X$, the equilateral $6k$-gon $Y$, and its
diameter-$2$ rescaling $P$ from Section 4 of `arXiv:2603.07088`,
proving basic properties of $\delta = \pi/(6k)$, $\Delta(X)$, $2k$-shift invariance, and
same-block distance preservation between $Y$ and $X$.

## Main declarations

- `Papers.arxiv_2603_07088.sixMultDelta`, `Papers.arxiv_2603_07088.sixMultEdgeLen`,
  `Papers.arxiv_2603_07088.sixMultDirIdx`: angular step $\delta = \pi/(6k)$, edge length
  $\ell = \sin\delta$, and edge direction multiplier
- `Papers.arxiv_2603_07088.sixMultX`, `Papers.arxiv_2603_07088.sixMultY`,
  `Papers.arxiv_2603_07088.sixMultPoly`: regular unit-diameter $6k$-gon $X$, equilateral
  $6k$-gon $Y$, and diameter-$2$ rescaled polygon $P$
- `Papers.arxiv_2603_07088.discProd_sixMultX`, `Papers.arxiv_2603_07088.norm_sixMultY_shift2k`,
  `Papers.arxiv_2603_07088.norm_sixMultX_shift2k`,
  `Papers.arxiv_2603_07088.norm_sixMultY_eq_norm_sixMultX_of_same_block`: $\Delta(X)$, $2k$-shift
  invariance, and same-block distance invariance

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 4: constructions of $X, Y, P$, periodicity, and
    same-block distance invariance

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Construction of `X`, `Y`, and `P` for `n = 6 * k` -/

/-- Angular step $\delta = \pi / (6k)$ for the $6k$-gon construction. -/
noncomputable def sixMultDelta (k : ℕ) : ℝ := Real.pi / (6 * (k : ℝ))

/-- Definitional unfolding of `sixMultDelta`. -/
theorem sixMultDelta_def (k : ℕ) : sixMultDelta k = Real.pi / (6 * (k : ℝ)) := by rfl

/-- Common edge length $\ell = \sin(\delta)$ of $X$ and $Y$. -/
noncomputable def sixMultEdgeLen (k : ℕ) : ℝ := Real.sin (sixMultDelta k)

/-- Definitional unfolding of `sixMultEdgeLen`. -/
theorem sixMultEdgeLen_def (k : ℕ) : sixMultEdgeLen k = Real.sin (sixMultDelta k) := by rfl

/-- Direction multiplier (in units of $\delta$) for the $r$-th edge of $Y$ across the six blocks
of length $k$. -/
def sixMultDirIdx (k r : ℕ) : ℕ :=
  if (r / k) % 2 = 0 then 2 * r else 2 * r - 1

/-- Definitional unfolding of `sixMultDirIdx`. -/
theorem sixMultDirIdx_def (k r : ℕ) :
    sixMultDirIdx k r = if (r / k) % 2 = 0 then 2 * r else 2 * r - 1 := by rfl

/-- Regular unit-diameter $6k$-gon $X$ indexed by `ℕ`, matching the edge directions
`2 * r * δ`. -/
noncomputable def sixMultXNat (k m : ℕ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp (Complex.I *
    (2 * (m : ℂ) * sixMultDelta k - Real.pi / 2 - sixMultDelta k))

/-- Definitional unfolding of `sixMultXNat`. -/
theorem sixMultXNat_def (k m : ℕ) :
    sixMultXNat k m = (1 / 2 : ℂ) * Complex.exp (Complex.I *
      (2 * (m : ℂ) * sixMultDelta k - Real.pi / 2 - sixMultDelta k)) := by rfl

/-- Regular unit-diameter $6k$-gon $X = A_0 A_1 \cdots A_{6k-1}$. -/
noncomputable def sixMultX (k : ℕ) (r : Fin (6 * k)) : ℂ := sixMultXNat k r.val

/-- Definitional unfolding of `sixMultX`. -/
theorem sixMultX_def (k : ℕ) (r : Fin (6 * k)) : sixMultX k r = sixMultXNat k r.val := by rfl

/-- The $s$-th edge vector $\ell e^{i \cdot \mathrm{dirIdx}(s) \delta}$ of $Y$, indexed by
`ℕ`. -/
noncomputable def sixMultEdgeYNat (k s : ℕ) : ℂ :=
  (sixMultEdgeLen k : ℂ) * Complex.exp (Complex.I * ((sixMultDirIdx k s : ℝ) * sixMultDelta k))

/-- Definitional unfolding of `sixMultEdgeYNat`. -/
theorem sixMultEdgeYNat_def (k s : ℕ) :
    sixMultEdgeYNat k s = (sixMultEdgeLen k : ℂ) *
      Complex.exp (Complex.I * ((sixMultDirIdx k s : ℝ) * sixMultDelta k)) := by rfl

/-- The $r$-th edge vector of $Y$ for `r : Fin (6 * k)`. -/
noncomputable def sixMultEdgeY (k : ℕ) (r : Fin (6 * k)) : ℂ := sixMultEdgeYNat k r.val

/-- Definitional unfolding of `sixMultEdgeY`. -/
theorem sixMultEdgeY_def (k : ℕ) (r : Fin (6 * k)) :
    sixMultEdgeY k r = sixMultEdgeYNat k r.val := by rfl

/-- Cumulative sum of edge vectors defining the vertices of $Y$ on `ℕ`. -/
noncomputable def sixMultYNat (k m : ℕ) : ℂ :=
  ∑ s ∈ Finset.range m, sixMultEdgeYNat k s

/-- Definitional unfolding of `sixMultYNat`. -/
theorem sixMultYNat_def (k m : ℕ) :
    sixMultYNat k m = ∑ s ∈ Finset.range m, sixMultEdgeYNat k s := by rfl

/-- The equilateral $6k$-gon $Y = B_0 B_1 \cdots B_{6k-1}$. -/
noncomputable def sixMultY (k : ℕ) (r : Fin (6 * k)) : ℂ := sixMultYNat k r.val

/-- Definitional unfolding of `sixMultY`. -/
theorem sixMultY_def (k : ℕ) (r : Fin (6 * k)) : sixMultY k r = sixMultYNat k r.val := by rfl

/-- Rescaled diameter-$2$ polygon $P = \frac{2}{\cos(\pi / (2n))} Y$ for $n = 6k$. -/
noncomputable def sixMultPoly (k : ℕ) (r : Fin (6 * k)) : ℂ :=
  ((2 / Real.cos (sixMultDelta k / 2) : ℝ) : ℂ) * sixMultY k r

/-- Definitional unfolding of `sixMultPoly`. -/
theorem sixMultPoly_def (k : ℕ) (r : Fin (6 * k)) :
    sixMultPoly k r = ((2 / Real.cos (sixMultDelta k / 2) : ℝ) : ℂ) * sixMultY k r := by rfl

/-! ### 2. Basic Properties of `sixMultDelta`, `sixMultX`, and `sixMultY` -/

theorem sixMultDelta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sixMultDelta k := by
  rw [sixMultDelta_def]; have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity

theorem sixMultDelta_le_pi_div_six {k : ℕ} (hk : 1 ≤ k) : sixMultDelta k ≤ Real.pi / 6 := by
  rw [sixMultDelta_def]; have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)

theorem six_mul_cast_mul_sixMultDelta {k : ℕ} (hk : 1 ≤ k) :
    6 * (k : ℝ) * sixMultDelta k = Real.pi := by
  rw [sixMultDelta_def]; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hk0]

theorem sixMultEdgeLen_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sixMultEdgeLen k := by
  rw [sixMultEdgeLen_def]
  exact Real.sin_pos_of_pos_of_lt_pi (sixMultDelta_pos hk)
    (by linarith [sixMultDelta_le_pi_div_six hk, Real.pi_pos])

theorem cos_sixMultDelta_div_two_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.cos (sixMultDelta k / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [sixMultDelta_pos hk, Real.pi_pos],
    by linarith [sixMultDelta_le_pi_div_six hk, Real.pi_pos]⟩

theorem ofReal_sin_eq (x : ℝ) :
    (Real.sin x : ℂ) =
      (Complex.exp (Complex.I * x) - Complex.exp (-Complex.I * x)) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin, show (x : ℂ) * Complex.I = Complex.I * x from mul_comm _ _,
    show -(x : ℂ) * Complex.I = -(Complex.I * x) by ring,
    show -Complex.I * (x : ℂ) = -(Complex.I * x) by ring]
  field_simp [show (2 * Complex.I : ℂ) ≠ 0 by norm_num]
  linear_combination (Complex.exp (-(Complex.I * x)) - Complex.exp (Complex.I * x)) * Complex.I_sq

theorem exp_six_mul_sixMultDelta {k : ℕ} (hk : 1 ≤ k) :
    Complex.exp (Complex.I * (6 * (k : ℂ) * (sixMultDelta k : ℂ))) = -1 := by
  have h6 : (6 * (k : ℂ) * sixMultDelta k) = Real.pi := by
    exact_mod_cast six_mul_cast_mul_sixMultDelta hk
  rw [h6, mul_comm, Complex.exp_pi_mul_I]

private lemma exp_twelve_mul_sixMultDelta {k : ℕ} (hk : 1 ≤ k) :
    Complex.exp (Complex.I * (12 * (k : ℂ) * (sixMultDelta k : ℂ))) = 1 := by
  have h6 : (6 * (k : ℂ) * sixMultDelta k) = Real.pi := by
    exact_mod_cast six_mul_cast_mul_sixMultDelta hk
  rw [show Complex.I * (12 * (k : ℂ) * sixMultDelta k) = 2 * (Real.pi : ℂ) * Complex.I by
    linear_combination 2 * Complex.I * h6, Complex.exp_two_pi_mul_I]

theorem sixMultX_eq_rootsOfUnity (k : ℕ) (r : Fin (6 * k)) :
    sixMultX k r = (1 / 2 : ℂ) *
      Complex.exp (-Complex.I * ((Real.pi / 2 + sixMultDelta k : ℝ) : ℂ)) *
      rootsOfUnity (6 * k) r := by
  have hkpos : 0 < 6 * k := by have := r.isLt; omega
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sixMultX_def, sixMultXNat_def, rootsOfUnity_def, sixMultDelta_def, mul_assoc (1 / 2 : ℂ),
    ← Complex.exp_add]; congr 2; push_cast; field_simp [hk0]; ring

private lemma norm_exp_neg_I_shift (k : ℕ) :
    ‖Complex.exp (-Complex.I * ((Real.pi / 2 + sixMultDelta k : ℝ) : ℂ))‖ = 1 := by
  rw [show -Complex.I * ((Real.pi / 2 + sixMultDelta k : ℝ) : ℂ) =
    ((-(Real.pi / 2 + sixMultDelta k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem norm_sixMultX (k : ℕ) (r : Fin (6 * k)) : ‖sixMultX k r‖ = 1 / 2 := by
  rw [sixMultX_eq_rootsOfUnity, norm_mul, norm_mul, norm_rootsOfUnity, norm_exp_neg_I_shift,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num), mul_one, mul_one]

theorem sixMultX_injective (k : ℕ) : Function.Injective (sixMultX k) := by
  intro r s hrs; rw [sixMultX_eq_rootsOfUnity, sixMultX_eq_rootsOfUnity] at hrs
  exact rootsOfUnity_injective (6 * k)
    (mul_left_cancel₀ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) hrs)

theorem discProd_sixMultX (k : ℕ) :
    discProd (sixMultX k) = (1 / 2 : ℝ) ^ (6 * k * (6 * k - 1)) * ((6 * k : ℕ) : ℝ) ^ (6 * k) := by
  have hfn : (sixMultX k : Fin (6 * k) → ℂ) = fun r ↦ ((1 / 2 : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * ((Real.pi / 2 + sixMultDelta k : ℝ) : ℂ)) *
        rootsOfUnity (6 * k) r) := by ext r; rw [sixMultX_eq_rootsOfUnity]; push_cast; ring
  rw [hfn, discProd_real_smul, discProd_mul_unit (norm_exp_neg_I_shift k), discProd_rootsOfUnity,
    abs_of_nonneg (by norm_num)]

theorem discProd_sixMultX_pos (k : ℕ) : 0 < discProd (sixMultX k) :=
  (discProd_pos_iff_injective (sixMultX k)).mpr (sixMultX_injective k)

theorem exp_neg_I_pi_div_two :
    Complex.exp (-Complex.I * (Real.pi / 2)) = -Complex.I := by
  rw [show -Complex.I * (Real.pi / 2 : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]
  simp [Complex.cos_neg, Complex.sin_neg]

theorem sixMultXNat_sub_eq (k a m : ℕ) (_hk : 1 ≤ k) :
    sixMultXNat k (a + m) - sixMultXNat k a =
      (Real.sin ((m : ℝ) * sixMultDelta k) : ℂ) *
        Complex.exp (Complex.I * ((2 * (a : ℝ) + (m : ℝ) - 1) * sixMultDelta k)) := by
  rw [ofReal_sin_eq]
  set u : ℂ := Complex.I * ((2 * (a : ℝ) + (m : ℝ) - 1) * sixMultDelta k)
  set t : ℝ := (m : ℝ) * sixMultDelta k
  have hhalf : (1 / 2 : ℂ) * Complex.exp (-Complex.I * (Real.pi / 2)) = 1 / (2 * Complex.I) := by
    rw [exp_neg_I_pi_div_two]; field_simp; linear_combination -Complex.I_sq
  have ha : sixMultXNat k (a + m) =
      (1 / 2 : ℂ) * Complex.exp (u + -Complex.I * (Real.pi / 2) + Complex.I * (t : ℂ)) := by
    rw [sixMultXNat_def]; congr 2; dsimp [u, t]; push_cast; ring
  have hb : sixMultXNat k a =
      (1 / 2 : ℂ) * Complex.exp (u + -Complex.I * (Real.pi / 2) + -Complex.I * (t : ℂ)) := by
    rw [sixMultXNat_def]; congr 2; dsimp [u, t]; push_cast; ring
  rw [ha, hb, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  linear_combination (Complex.exp u *
    (Complex.exp (Complex.I * t) - Complex.exp (-Complex.I * t))) * hhalf

theorem sixMultXNat_add_six_mul {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    sixMultXNat k (m + 6 * k) = sixMultXNat k m := by
  rw [← sub_eq_zero, sixMultXNat_sub_eq k m (6 * k) hk,
    show ((6 * k : ℕ) : ℝ) * sixMultDelta k = Real.pi by
      push_cast; exact six_mul_cast_mul_sixMultDelta hk, Real.sin_pi]; simp

theorem sixMultDirIdx_add_two_mul {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    sixMultDirIdx k (r + 2 * k) = sixMultDirIdx k r + 4 * k := by
  rw [sixMultDirIdx_def, sixMultDirIdx_def, Nat.add_mul_div_right r 2 (by omega), Nat.add_mod,
    show 2 % 2 = 0 by norm_num, add_zero, Nat.mod_mod]
  split_ifs with h
  · omega
  · have : k ≤ r := by by_contra hlt; simp [Nat.div_eq_of_lt (by omega : r < k)] at h
    omega

theorem sixMultDirIdx_add_six_mul {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    sixMultDirIdx k (r + 6 * k) = sixMultDirIdx k r + 12 * k := by
  rw [show r + 6 * k = (r + 2 * k + 2 * k) + 2 * k by omega, sixMultDirIdx_add_two_mul hk,
    sixMultDirIdx_add_two_mul hk, sixMultDirIdx_add_two_mul hk]; omega

theorem sixMultEdgeYNat_add_two_mul {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    sixMultEdgeYNat k (s + 2 * k) =
      Complex.exp (2 * Real.pi * Complex.I / 3) * sixMultEdgeYNat k s := by
  rw [sixMultEdgeYNat_def, sixMultEdgeYNat_def, sixMultDirIdx_add_two_mul hk s]
  have h4c : 4 * (k : ℂ) * sixMultDelta k = 2 * Real.pi / 3 := by
    have := six_mul_cast_mul_sixMultDelta hk
    exact_mod_cast (by linarith : 4 * (k : ℝ) * sixMultDelta k = 2 * Real.pi / 3)
  rw [show Complex.I * (((sixMultDirIdx k s + 4 * k : ℕ) : ℝ) * sixMultDelta k) =
      2 * Real.pi * Complex.I / 3 + Complex.I * ((sixMultDirIdx k s : ℝ) * sixMultDelta k) by
    push_cast; linear_combination Complex.I * h4c, Complex.exp_add]; ring

theorem sixMultEdgeYNat_add_six_mul {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    sixMultEdgeYNat k (s + 6 * k) = sixMultEdgeYNat k s := by
  rw [sixMultEdgeYNat_def, sixMultEdgeYNat_def, sixMultDirIdx_add_six_mul hk s,
    show Complex.I * (((sixMultDirIdx k s + 12 * k : ℕ) : ℝ) * sixMultDelta k) =
      Complex.I * (12 * (k : ℂ) * (sixMultDelta k : ℂ)) +
        Complex.I * ((sixMultDirIdx k s : ℝ) * sixMultDelta k) by push_cast; ring,
    Complex.exp_add, exp_twelve_mul_sixMultDelta hk, one_mul]

private lemma one_add_omega_add_omega_sq :
    1 + Complex.exp (2 * Real.pi * Complex.I / 3) +
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 = 0 := by
  set ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hcube : ω ^ 3 = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul,
      show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
  have hne : ω ≠ 1 := fun h1 ↦ by
    have him := congr_arg Complex.im h1
    rw [show ω = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by
        dsimp [ω]; congr 1; push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos] : 2 * Real.pi / 3 < Real.pi); linarith
  have hfact : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
  rw [hcube, sub_self] at hfact; exact (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hne)

theorem sum_range_six_mul_sixMultEdgeYNat (k : ℕ) :
    ∑ s ∈ Finset.range (6 * k), sixMultEdgeYNat k s = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  set ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hsh (m : ℕ) : ∑ s ∈ Finset.range (2 * k), sixMultEdgeYNat k (m + 2 * k + s) =
      ω * ∑ s ∈ Finset.range (2 * k), sixMultEdgeYNat k (m + s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show m + 2 * k + s = (m + s) + 2 * k by omega, sixMultEdgeYNat_add_two_mul hk]
  have h2 : ∑ s ∈ Finset.range (2 * k), sixMultEdgeYNat k (2 * k + s) =
      ω * ∑ s ∈ Finset.range (2 * k), sixMultEdgeYNat k s := by simpa using hsh 0
  have h4 : ∑ s ∈ Finset.range (2 * k), sixMultEdgeYNat k (2 * k + 2 * k + s) =
      ω ^ 2 * ∑ s ∈ Finset.range (2 * k), sixMultEdgeYNat k s := by
    rw [show 2 * k + 2 * k = 2 * k + 2 * k by rfl, hsh (2 * k), h2]; ring
  rw [show 6 * k = 4 * k + 2 * k by ring, Finset.sum_range_add,
    show 4 * k = 2 * k + 2 * k by ring, Finset.sum_range_add, h2, h4,
    show ∀ a : ℂ, a + ω * a + ω ^ 2 * a = (1 + ω + ω ^ 2) * a from fun _ ↦ by ring,
    one_add_omega_add_omega_sq, zero_mul]

theorem sum_sixMultEdgeY_eq_zero (k : ℕ) : ∑ r : Fin (6 * k), sixMultEdgeY k r = 0 := by
  simpa [sixMultEdgeY_def] using
    (Fin.sum_univ_eq_sum_range (sixMultEdgeYNat k) (6 * k)).trans
      (sum_range_six_mul_sixMultEdgeYNat k)

theorem sixMultYNat_add_six_mul {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    sixMultYNat k (m + 6 * k) = sixMultYNat k m := by
  rw [sixMultYNat_def, sixMultYNat_def, add_comm m (6 * k), Finset.sum_range_add,
    sum_range_six_mul_sixMultEdgeYNat k, zero_add]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [add_comm (6 * k) s, sixMultEdgeYNat_add_six_mul hk]

theorem sixMultYNat_sub_eq_sum_Ico {k a b : ℕ} (hab : a ≤ b) :
    sixMultYNat k b - sixMultYNat k a = ∑ s ∈ Finset.Ico a b, sixMultEdgeYNat k s := by
  rw [sixMultYNat_def, sixMultYNat_def, ← Finset.sum_range_add_sum_Ico _ hab]; ring

theorem sixMultY_sub_eq_sum_Ico {k : ℕ} (r s : Fin (6 * k)) (hrs : r ≤ s) :
    sixMultY k s - sixMultY k r = ∑ t ∈ Finset.Ico r.val s.val, sixMultEdgeYNat k t := by
  rw [sixMultY_def, sixMultY_def]; exact sixMultYNat_sub_eq_sum_Ico hrs

private lemma mod_six_mul_apply {α : Type*} {k : ℕ} (f : ℕ → α)
    (hf : ∀ m, f (m + 6 * k) = f m) {a : ℕ} (ha : a < 12 * k) : f (a % (6 * k)) = f a := by
  rcases lt_or_ge a (6 * k) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega), ← hf (a - 6 * k),
      Nat.sub_add_cancel hge]

private lemma norm_exp_two_pi_div_three : ‖Complex.exp (2 * Real.pi * Complex.I / 3)‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem norm_sixMultY_shift2k (k : ℕ) (r s : Fin (6 * k)) :
    ‖sixMultY k ⟨(r.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := r.isLt; omega)⟩ -
        sixMultY k ⟨(s.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := s.isLt; omega)⟩‖ =
      ‖sixMultY k r - sixMultY k s‖ := by
  have hkpos : 1 ≤ k := by have := r.isLt; omega
  have hshift (t : Fin (6 * k)) :
      sixMultY k ⟨(t.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := t.isLt; omega)⟩ =
        sixMultYNat k (2 * k) + Complex.exp (2 * Real.pi * Complex.I / 3) * sixMultY k t := by
    have ht := t.isLt
    rw [sixMultY_def, sixMultY_def,
      mod_six_mul_apply _ (sixMultYNat_add_six_mul hkpos) (by omega),
      sixMultYNat_def, sixMultYNat_def, sixMultYNat_def, add_comm t.val (2 * k),
      Finset.sum_range_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [add_comm (2 * k) i, sixMultEdgeYNat_add_two_mul hkpos]
  rw [hshift r, hshift s, show ∀ a b c ω : ℂ, (c + ω * a) - (c + ω * b) = ω * (a - b) from
    fun _ _ _ _ ↦ by ring, norm_mul, norm_exp_two_pi_div_three, one_mul]

theorem norm_sixMultX_shift2k (k : ℕ) (r s : Fin (6 * k)) :
    ‖sixMultX k ⟨(r.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := r.isLt; omega)⟩ -
        sixMultX k ⟨(s.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := s.isLt; omega)⟩‖ =
      ‖sixMultX k r - sixMultX k s‖ := by
  have hkpos : 1 ≤ k := by have := r.isLt; omega
  have hshift (t : Fin (6 * k)) :
      sixMultX k ⟨(t.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := t.isLt; omega)⟩ =
        Complex.exp (2 * Real.pi * Complex.I / 3) * sixMultX k t := by
    have ht := t.isLt
    rw [sixMultX_def, sixMultX_def,
      mod_six_mul_apply _ (sixMultXNat_add_six_mul hkpos) (by omega),
      sixMultXNat_def, sixMultXNat_def, mul_comm (Complex.exp (2 * Real.pi * Complex.I / 3)),
      mul_assoc (1 / 2 : ℂ), ← Complex.exp_add]; congr 2
    have h4c : 4 * (k : ℂ) * sixMultDelta k = 2 * Real.pi / 3 := by
      have := six_mul_cast_mul_sixMultDelta hkpos
      exact_mod_cast (by linarith : 4 * (k : ℝ) * sixMultDelta k = 2 * Real.pi / 3)
    push_cast; linear_combination Complex.I * h4c
  rw [hshift r, hshift s, ← mul_sub, norm_mul, norm_exp_two_pi_div_three, one_mul]

theorem sixMultYNat_sub_within_block {k : ℕ} (hk : 1 ≤ k) {b a m : ℕ}
    (ha : b * k ≤ a) (hm : a + m ≤ (b + 1) * k) :
    sixMultYNat k (a + m) - sixMultYNat k a =
      (if b % 2 = 0 then (1 : ℂ) else Complex.exp (-Complex.I * sixMultDelta k)) *
        (sixMultXNat k (a + m) - sixMultXNat k a) := by
  have hxstep (s : ℕ) : sixMultXNat k (s + 1) - sixMultXNat k s =
      (sixMultEdgeLen k : ℂ) * Complex.exp (Complex.I * (2 * (s : ℝ) * sixMultDelta k)) := by
    rw [sixMultXNat_sub_eq k s 1 hk, sixMultEdgeLen_def, Nat.cast_one, one_mul]
    congr 2; push_cast; ring
  have hxtel : ∑ s ∈ Finset.Ico a (a + m),
      (sixMultEdgeLen k : ℂ) * Complex.exp (Complex.I * (2 * (s : ℝ) * sixMultDelta k)) =
      sixMultXNat k (a + m) - sixMultXNat k a := by
    simp_rw [← hxstep, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simpa [Nat.add_assoc] using Finset.sum_range_sub (fun t ↦ sixMultXNat k (a + t)) m
  rw [sixMultYNat_sub_eq_sum_Ico (Nat.le_add_right a m), ← hxtel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_lo : b * k ≤ s := ha.trans (Finset.mem_Ico.mp hs).1
  have hs_hi : s < (b + 1) * k := (Finset.mem_Ico.mp hs).2.trans_le hm
  have hdiv : s / k = b := Nat.le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [hs_hi])))
    ((Nat.le_div_iff_mul_le (by omega)).mpr hs_lo)
  rw [sixMultEdgeYNat_def, sixMultDirIdx_def, hdiv]
  split_ifs with hb
  · rw [one_mul]; congr 1; push_cast; ring
  · have hsk : 1 ≤ s := by
      have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hb
      have : 1 * k ≤ b * k := Nat.mul_le_mul_right k (Nat.one_le_iff_ne_zero.mpr hb0); omega
    have hcast : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    rw [hcast, show Complex.I * (((2 * (s : ℝ) - 1 : ℝ) : ℂ) * sixMultDelta k) =
        -Complex.I * sixMultDelta k + Complex.I * (2 * (s : ℝ) * sixMultDelta k) by
      push_cast; ring, Complex.exp_add]; ring

theorem norm_sixMultYNat_eq_norm_sixMultXNat_of_same_block {k : ℕ} (hk : 1 ≤ k) {b r s : ℕ}
    (hr1 : b * k ≤ r) (hr2 : r ≤ (b + 1) * k) (hs1 : b * k ≤ s) (hs2 : s ≤ (b + 1) * k) :
    ‖sixMultYNat k r - sixMultYNat k s‖ = ‖sixMultXNat k r - sixMultXNat k s‖ := by
  wlog hrs : r ≤ s generalizing r s
  · rw [norm_sub_rev (sixMultYNat k r), norm_sub_rev (sixMultXNat k r)]
    exact this hs1 hs2 hr1 hr2 (le_of_not_ge hrs)
  rw [norm_sub_rev (sixMultYNat k r), norm_sub_rev (sixMultXNat k r)]
  have hdiff := sixMultYNat_sub_within_block hk hr1 (by omega : r + (s - r) ≤ (b + 1) * k)
  rw [Nat.add_sub_cancel' hrs] at hdiff; rw [hdiff, norm_mul]
  have hnorm : ‖if b % 2 = 0 then (1 : ℂ) else Complex.exp (-Complex.I * sixMultDelta k)‖ = 1 := by
    split_ifs
    · simp
    · rw [show -Complex.I * (sixMultDelta k : ℂ) = ((-sixMultDelta k : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, one_mul]

theorem norm_sixMultY_eq_norm_sixMultX_of_same_block {k b : ℕ} {r s : Fin (6 * k)}
    (hr1 : b * k ≤ r.val) (hr2 : r.val ≤ (b + 1) * k)
    (hs1 : b * k ≤ s.val) (hs2 : s.val ≤ (b + 1) * k) :
    ‖sixMultY k r - sixMultY k s‖ = ‖sixMultX k r - sixMultX k s‖ := by
  have hk : 1 ≤ k := by have := r.isLt; omega
  rw [sixMultY_def, sixMultY_def, sixMultX_def, sixMultX_def]
  exact norm_sixMultYNat_eq_norm_sixMultXNat_of_same_block hk hr1 hr2 hs1 hs2

end Papers.arxiv_2603_07088
