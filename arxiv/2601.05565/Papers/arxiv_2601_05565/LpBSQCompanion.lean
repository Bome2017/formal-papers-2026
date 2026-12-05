module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.LpBSQ
public import Papers.arxiv_2601_05565.LpBSQNinePoint

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3D Companions of lpBSQ, Lattice KP Compatibility, L-Shaped Equations, and Evolutionary Solvers

Formalization of Section 3.2 prerequisites of Sun–Zhang–Nijhoff (`arXiv:2601.05565v1`): Lemma 3.5
(`\eqref{eq:qc}`, `\eqref{eq:QCH}`: 9 nine-point equations `Q` and 3D companions `C_{αβ}`,
`C_{βγ}`, `C_{γα}`), Remark 3.6 (cyclic sum `C_{αβ} + C_{βγ} + C_{γα} = 0`, literal `C_{αβ}` typo
counterexample, and compatibility with the lattice KP equation `H(w) = 0`), Remark 3.7 (L-shaped
3D nine-point equations `\mathcal{L}_{αβ}`, `\mathcal{L}_{βγ}`, `\mathcal{L}_{γα}`), and unique
linear solvers for the planar nine-point equation (Figure 6) and the three cubic-system modes
(Figure 7).

## Main declarations

* `lpBSQCompanion`, `lemma_3_5`: 3D companions `C_{αβ}`, `C_{βγ}`, `C_{γα}` and Lemma 3.5
  deriving all nine-point and companion equations from `LpBSQ3Comp3D`.
* `lpBSQCompanion_cyclic_sum`, `lpBSQCompanion_third_of_two`, `literal_C_ab_sum_counterexample`:
  cyclic dependence `C_{αβ} + C_{βγ} + C_{γα} = 0` and literal `2 C_{αβ} + C_{βγ}` erratum.
* `lpKPEq`, `lpKPEq_eq_zero_of_lpBSQ3Comp3D`, `lpBSQLShape`,
  `lpBSQLShape_eq_companion_sub_kp`, `lpBSQLShape_of_lpBSQ3Comp3D`: lattice KP equation `(3.21)`
  and L-shaped equations `(3.23)–(3.24)`.
* `solvePlanarQ`, `lpBSQ9Pt_eq_zero_iff_eq_solvePlanarQ`, `solveCubeMode1`, `solveCubeMode2`,
  `solveCubeMode3`, `cube_companion_iff_mode1`, `cube_companion_iff_mode2`,
  `cube_companion_iff_mode3`: unique evolutionary solvers for Figures 6 and 7.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Lemma 3.5  (`\eqref{eq:qc}`–`\eqref{eq:QCH}`, lines 890–1030):
    `lpBSQCompanion`, `lemma_3_5`
  - Remark 3.6  (`\eqref{eq:hw}`, lines 1034–1043):
    `lpBSQCompanion_cyclic_sum`, `lpKPEq`, `lpKPEq_eq_zero_of_lpBSQ3Comp3D`
  - Remark 3.7 (lines 1044–1060, Fig. 5): `lpBSQLShape`, `lpBSQLShape_eq_companion_sub_kp`,
    `lpBSQLShape_of_lpBSQ3Comp3D`
  - Figs. 6–7 (`main.tex:1163–1362`): `solvePlanarQ`, `lpBSQ9Pt_eq_zero_iff_eq_solvePlanarQ`,
    `solveCubeMode1`, `solveCubeMode2`, `solveCubeMode3`, `cube_companion_iff_mode1`,
    `cube_companion_iff_mode2`, `cube_companion_iff_mode3`

## Formalization Notes

* `main.tex:1034, 1037, 1353`: prints `C_{\alpha\beta}(w)` twice instead of `C_{\gamma\alpha}(w)`
  in `C_{\alpha\beta}(w) + C_{\beta\gamma}(w) + C_{\alpha\beta}(w) = 0`; witnessed by
  `literal_C_ab_sum_counterexample`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. 3D companions `C`, Lemma 3.5, lattice KP, and L-shaped equations -/

section CompanionEquations

variable {K : Type*} [Field K]

/-- 3D companion of lpBSQ `C_{αβ}(w)` with respect to ordered shift operators `(s₁, s₂, s₃)`
and parameters `(α, β, γ)` (`(3.16b)`). Cyclic permutation gives `C_{βγ}` and `C_{γα}`. -/
def lpBSQCompanion {ι : Type*} (s₁ s₂ s₃ : (ι → K) → (ι → K)) (w : ι → K) (α β γ : K)
    (q : ι) : K :=
  (s₁ (s₃ w) q - s₂ (s₃ w) q) * (w q - s₂ (s₁ (s₃ w)) q) +
    (α ^ 3 - γ ^ 3) / (s₁ w q - s₃ w q) - (β ^ 3 - γ ^ 3) / (s₂ w q - s₃ w q)

theorem lpBSQCompanion_def {ι : Type*} (s₁ s₂ s₃ : (ι → K) → (ι → K)) (w : ι → K)
    (α β γ : K) (q : ι) :
    lpBSQCompanion s₁ s₂ s₃ w α β γ q =
      (s₁ (s₃ w) q - s₂ (s₃ w) q) * (w q - s₂ (s₁ (s₃ w)) q) +
        (α ^ 3 - γ ^ 3) / (s₁ w q - s₃ w q) - (β ^ 3 - γ ^ 3) / (s₂ w q - s₃ w q) := by
  rfl

private lemma lpBSQCompanion_of_eqs {ι : Type*} (s₁ s₂ s₃ : (ι → K) → (ι → K))
    {w x y : ι → K} {α β γ : K} {q : ι}
    (h13 : s₁ (s₃ x) q = w q * s₁ (s₃ w) q - y q + (γ ^ 3 - α ^ 3) / (s₃ w q - s₁ w q))
    (h23 : s₂ (s₃ x) q = w q * s₂ (s₃ w) q - y q + (γ ^ 3 - β ^ 3) / (s₃ w q - s₂ w q))
    (hw12 : s₂ (s₁ (s₃ w)) q = (s₂ (s₃ x) q - s₁ (s₃ x) q) / (s₂ (s₃ w) q - s₁ (s₃ w) q))
    (h12_top : s₂ (s₃ w) q ≠ s₁ (s₃ w) q) :
    lpBSQCompanion s₁ s₂ s₃ w α β γ q = 0 := by
  have h12_sub : s₂ (s₃ w) q - s₁ (s₃ w) q ≠ 0 := sub_ne_zero.mpr h12_top
  have hsw : ∀ a b c d : K, (a - b) / (c - d) = (b - a) / (d - c) := fun a b c d ↦ by
    rw [← neg_sub b a, ← neg_sub d c, neg_div_neg_eq]
  rw [hsw (γ ^ 3) (α ^ 3)] at h13
  rw [hsw (γ ^ 3) (β ^ 3)] at h23
  have hm : s₂ (s₁ (s₃ w)) q * (s₂ (s₃ w) q - s₁ (s₃ w) q) = s₂ (s₃ x) q - s₁ (s₃ x) q :=
    (eq_div_iff h12_sub).mp hw12
  rw [lpBSQCompanion_def]
  linear_combination -h13 + h23 + hm

/-- Companion identity: every 3D solution `(w, x, y)` of the three-component
lpBSQ system with distinct edge shifts satisfies all three nine-point equations
`Q_{αβ}, Q_{βγ}, Q_{γα}` and all three 3D companion equations `C_{αβ}, C_{βγ}, C_{γα}` at every
lattice point `q`. -/
theorem lemma_3_5 {w x y : ℤ × ℤ × ℤ → K} {α β γ : K}
    (hsol : LpBSQ3Comp3D w x y α β γ)
    (hnm : ∀ q : ℤ × ℤ × ℤ, shiftM w q ≠ shiftN w q)
    (hnl : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftN w q)
    (hml : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftM w q) :
    LpBSQ9Pt3D w α β γ ∧
    (∀ q : ℤ × ℤ × ℤ, lpBSQCompanion shiftN shiftM shiftL w α β γ q = 0) ∧
    (∀ q : ℤ × ℤ × ℤ, lpBSQCompanion shiftM shiftL shiftN w β γ α q = 0) ∧
    (∀ q : ℤ × ℤ × ℤ, lpBSQCompanion shiftL shiftN shiftM w γ α β q = 0) := by
  refine ⟨lpBSQ9Pt3D_of_lpBSQ3Comp3D hsol hnm hnl hml, ?_, ?_, ?_⟩ <;>
    (rw [lpBSQ3Comp3D_iff] at hsol; intro ⟨n, m, l⟩)
  · have h13 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp hsol.2.1 (n, m, l)).2.2
    have h23 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp hsol.2.2 (n, m, l)).2.2
    have h12 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp hsol.1 (n, m, l + 1)).1
    have htop := hnm (n, m, l + 1)
    have h12' : shiftM (shiftN (shiftL w)) (n, m, l) =
        (shiftM (shiftL x) (n, m, l) - shiftN (shiftL x) (n, m, l)) /
          (shiftM (shiftL w) (n, m, l) - shiftN (shiftL w) (n, m, l)) := by
      simpa only [shiftN_apply, shiftM_apply, shiftL_apply] using h12
    have htop' : shiftM (shiftL w) (n, m, l) ≠ shiftN (shiftL w) (n, m, l) := by
      simpa only [shiftN_apply, shiftM_apply, shiftL_apply] using htop
    exact lpBSQCompanion_of_eqs shiftN shiftM shiftL h13 h23 h12' htop'
  · have h1 := (lpBSQ3CompOn_swap (shiftN_shiftM (α := K))).mp hsol.1
    have h2 := (lpBSQ3CompOn_swap (shiftN_shiftL (α := K))).mp hsol.2.1
    have h13 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp h1 (n, m, l)).2.2
    have h23 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp h2 (n, m, l)).2.2
    have h12 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp hsol.2.2 (n + 1, m, l)).1
    have htop := hml (n + 1, m, l)
    have h12' : shiftL (shiftM (shiftN w)) (n, m, l) =
        (shiftL (shiftN x) (n, m, l) - shiftM (shiftN x) (n, m, l)) /
          (shiftL (shiftN w) (n, m, l) - shiftM (shiftN w) (n, m, l)) := by
      simpa only [shiftN_apply, shiftM_apply, shiftL_apply] using h12
    have htop' : shiftL (shiftN w) (n, m, l) ≠ shiftM (shiftN w) (n, m, l) := by
      simpa only [shiftN_apply, shiftM_apply, shiftL_apply] using htop
    exact lpBSQCompanion_of_eqs shiftM shiftL shiftN h13 h23 h12' htop'
  · have h1 := (lpBSQ3CompOn_swap (shiftM_shiftL (α := K))).mp hsol.2.2
    have h2 := (lpBSQ3CompOn_swap (shiftN_shiftL (α := K))).mp hsol.2.1
    have h13 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp h1 (n, m, l)).2.2
    have h23 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp hsol.1 (n, m, l)).2.2
    have h12 := ((lpBSQ3CompOn_iff _ _ _ _ _ _ _).mp h2 (n, m + 1, l)).1
    have htop := (hnl (n, m + 1, l)).symm
    have h12' : shiftN (shiftL (shiftM w)) (n, m, l) =
        (shiftN (shiftM x) (n, m, l) - shiftL (shiftM x) (n, m, l)) /
          (shiftN (shiftM w) (n, m, l) - shiftL (shiftM w) (n, m, l)) := by
      simpa only [shiftN_apply, shiftM_apply, shiftL_apply] using h12
    have htop' : shiftN (shiftM w) (n, m, l) ≠ shiftL (shiftM w) (n, m, l) := by
      simpa only [shiftN_apply, shiftM_apply, shiftL_apply] using htop
    exact lpBSQCompanion_of_eqs shiftL shiftN shiftM h13 h23 h12' htop'

/-- Cyclic companion identity: for any three pairwise commuting shift operators
`s₁, s₂, s₃`, the cyclic sum `C_{αβ}(w) + C_{βγ}(w) + C_{γα}(w)` vanishes identically. -/
theorem lpBSQCompanion_cyclic_sum {ι : Type*} {s₁ s₂ s₃ : (ι → K) → (ι → K)}
    (h12 : ∀ f : ι → K, s₁ (s₂ f) = s₂ (s₁ f))
    (h13 : ∀ f : ι → K, s₁ (s₃ f) = s₃ (s₁ f))
    (h23 : ∀ f : ι → K, s₂ (s₃ f) = s₃ (s₂ f))
    (w : ι → K) (α β γ : K) (q : ι) :
    lpBSQCompanion s₁ s₂ s₃ w α β γ q + lpBSQCompanion s₂ s₃ s₁ w β γ α q +
      lpBSQCompanion s₃ s₁ s₂ w γ α β q = 0 := by
  rw [lpBSQCompanion_def, lpBSQCompanion_def, lpBSQCompanion_def]
  have e1 : s₁ (s₃ w) q = s₃ (s₁ w) q := by rw [h13 w]
  have e2 : s₂ (s₁ w) q = s₁ (s₂ w) q := by rw [h12 w]
  have e3 : s₃ (s₂ w) q = s₂ (s₃ w) q := by rw [h23 w]
  have e4 : s₃ (s₂ (s₁ w)) q = s₂ (s₁ (s₃ w)) q := by rw [← h23 (s₁ w), ← h13 w]
  have e5 : s₁ (s₃ (s₂ w)) q = s₂ (s₁ (s₃ w)) q := by
    rw [h13 (s₂ w), h12 w, ← h23 (s₁ w), ← h13 w]
  have hswap : ∀ a b c d : K, (a - b) / (c - d) = (b - a) / (d - c) := fun a b c d ↦ by
    rw [← neg_sub b a, ← neg_sub d c, neg_div_neg_eq]
  rw [e1, e2, e3, e4, e5,
    hswap (γ ^ 3) (α ^ 3) (s₃ w q) (s₁ w q),
    hswap (α ^ 3) (β ^ 3) (s₁ w q) (s₂ w q),
    hswap (β ^ 3) (γ ^ 3) (s₂ w q) (s₃ w q)]
  ring

/-- Any two of `{C_{αβ} = 0, C_{βγ} = 0, C_{γα} = 0}` imply the third. -/
theorem lpBSQCompanion_third_of_two {ι : Type*} {s₁ s₂ s₃ : (ι → K) → (ι → K)}
    (h12 : ∀ f : ι → K, s₁ (s₂ f) = s₂ (s₁ f))
    (h13 : ∀ f : ι → K, s₁ (s₃ f) = s₃ (s₁ f))
    (h23 : ∀ f : ι → K, s₂ (s₃ f) = s₃ (s₂ f))
    {w : ι → K} {α β γ : K} {q : ι}
    (h1 : lpBSQCompanion s₁ s₂ s₃ w α β γ q = 0)
    (h2 : lpBSQCompanion s₂ s₃ s₁ w β γ α q = 0) :
    lpBSQCompanion s₃ s₁ s₂ w γ α β q = 0 := by
  have hsum := lpBSQCompanion_cyclic_sum h12 h13 h23 w α β γ q
  linear_combination hsum - h1 - h2

/-- Counterexample refuting the typographical duplication `C_{αβ}(w) + C_{βγ}(w) + C_{αβ}(w) = 0`
(`main.tex:1034, 1037, 1353`). -/
theorem literal_C_ab_sum_counterexample :
    let w : ℤ × ℤ × ℤ → ℚ := fun q ↦ (q.1 : ℚ) ^ 2 + 2 * (q.2.1 : ℚ) + 4 * (q.2.2 : ℚ)
    let C_ab := lpBSQCompanion shiftN shiftM shiftL w 3 2 1 (0, 0, 0)
    let C_bc := lpBSQCompanion shiftM shiftL shiftN w 2 1 3 (0, 0, 0)
    let C_ca := lpBSQCompanion shiftL shiftN shiftM w 1 3 2 (0, 0, 0)
    C_ab + C_bc + C_ca = 0 ∧ C_ab + C_bc + C_ab ≠ 0 := by
  dsimp only
  refine ⟨lpBSQCompanion_cyclic_sum shiftN_shiftM shiftN_shiftL shiftM_shiftL _ 3 2 1 (0, 0, 0), ?_⟩
  simp only [lpBSQCompanion_def, shiftN_apply, shiftM_apply, shiftL_apply]
  norm_num

/-- Discrete Kadomtsev–Petviashvili (KP) equation `H(w)` (`(3.21)`, `main.tex:1039`). -/
def lpKPEq {ι : Type*} (s₁ s₂ s₃ : (ι → K) → (ι → K)) (w : ι → K) (q : ι) : K :=
  s₁ (s₂ w) q * (s₂ w q - s₁ w q) + s₂ (s₃ w) q * (s₃ w q - s₂ w q) +
    s₁ (s₃ w) q * (s₁ w q - s₃ w q)

theorem lpKPEq_def {ι : Type*} (s₁ s₂ s₃ : (ι → K) → (ι → K)) (w : ι → K) (q : ι) :
    lpKPEq s₁ s₂ s₃ w q =
      s₁ (s₂ w) q * (s₂ w q - s₁ w q) + s₂ (s₃ w) q * (s₃ w q - s₂ w q) +
        s₁ (s₃ w) q * (s₁ w q - s₃ w q) := by
  rfl

/-- Every 3D solution of `LpBSQ3Comp3D` with distinct edge shifts satisfies `H(w) = 0`
(`(3.21)`). -/
theorem lpKPEq_eq_zero_of_lpBSQ3Comp3D {w x y : ℤ × ℤ × ℤ → K} {α β γ : K}
    (hsol : LpBSQ3Comp3D w x y α β γ)
    (hnm : ∀ q : ℤ × ℤ × ℤ, shiftM w q ≠ shiftN w q)
    (hnl : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftN w q)
    (hml : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftM w q) (q : ℤ × ℤ × ℤ) :
    lpKPEq shiftN shiftM shiftL w q = 0 := by
  rw [lpBSQ3Comp3D_iff, lpBSQ3CompOn_iff, lpBSQ3CompOn_iff, lpBSQ3CompOn_iff] at hsol
  have hm12 := (eq_div_iff (sub_ne_zero.mpr (hnm q))).mp (hsol.1 q).1
  have hm13 := (eq_div_iff (sub_ne_zero.mpr (hnl q))).mp (hsol.2.1 q).1
  have hm23 := (eq_div_iff (sub_ne_zero.mpr (hml q))).mp (hsol.2.2 q).1
  rw [lpKPEq_def]
  linear_combination hm12 + hm23 - hm13

/-- L-shaped 3D nine-point lpBSQ expression `\mathcal{L}_{αβ}(w)` (`(3.23)`, `main.tex:1054`). -/
def lpBSQLShape {ι : Type*} (s₁ s₂ s₃ : (ι → K) → (ι → K)) (w : ι → K) (α β γ : K)
    (q : ι) : K :=
  (s₁ (s₃ w) q - s₂ (s₃ w) q) * w q +
    (s₁ (s₃ (s₃ w)) q - s₂ (s₃ (s₃ w)) q) * s₃ (s₃ w) q +
    s₂ (s₃ w) q * s₂ (s₃ (s₃ w)) q - s₁ (s₃ w) q * s₁ (s₃ (s₃ w)) q +
    (α ^ 3 - γ ^ 3) / (s₁ w q - s₃ w q) - (β ^ 3 - γ ^ 3) / (s₂ w q - s₃ w q)

theorem lpBSQLShape_def {ι : Type*} (s₁ s₂ s₃ : (ι → K) → (ι → K)) (w : ι → K) (α β γ : K)
    (q : ι) :
    lpBSQLShape s₁ s₂ s₃ w α β γ q =
      (s₁ (s₃ w) q - s₂ (s₃ w) q) * w q +
        (s₁ (s₃ (s₃ w)) q - s₂ (s₃ (s₃ w)) q) * s₃ (s₃ w) q +
        s₂ (s₃ w) q * s₂ (s₃ (s₃ w)) q - s₁ (s₃ w) q * s₁ (s₃ (s₃ w)) q +
        (α ^ 3 - γ ^ 3) / (s₁ w q - s₃ w q) - (β ^ 3 - γ ^ 3) / (s₂ w q - s₃ w q) := by
  rfl

/-- Elimination identity `\mathcal{L}_{αβ}(w) = C_{αβ}(w) - s₃(H(w))` (`main.tex:1058`). -/
theorem lpBSQLShape_eq_companion_sub_kp {ι : Type*} {s₁ s₂ s₃ : (ι → K) → (ι → K)}
    (h12 : ∀ f : ι → K, s₁ (s₂ f) = s₂ (s₁ f))
    (h13 : ∀ f : ι → K, s₁ (s₃ f) = s₃ (s₁ f))
    (h23 : ∀ f : ι → K, s₂ (s₃ f) = s₃ (s₂ f))
    (w : ι → K) (α β γ : K) (q : ι) :
    lpBSQLShape s₁ s₂ s₃ w α β γ q =
      lpBSQCompanion s₁ s₂ s₃ w α β γ q - lpKPEq s₁ s₂ s₃ (s₃ w) q := by
  rw [lpBSQLShape_def, lpBSQCompanion_def, lpKPEq_def]
  have e1 : s₁ (s₂ (s₃ w)) q = s₂ (s₁ (s₃ w)) q := by rw [h12]
  have e2 : s₂ (s₃ (s₃ w)) q = s₃ (s₂ (s₃ w)) q := by rw [h23]
  have e3 : s₁ (s₃ (s₃ w)) q = s₃ (s₁ (s₃ w)) q := by rw [h13]
  rw [e1, e2, e3]; ring

/-- All three L-shaped 3D nine-point equations `\mathcal{L}_{αβ}`, `\mathcal{L}_{βγ}`,
`\mathcal{L}_{γα}` hold on any `LpBSQ3Comp3D` solution with distinct edge shifts. -/
theorem lpBSQLShape_of_lpBSQ3Comp3D {w x y : ℤ × ℤ × ℤ → K} {α β γ : K}
    (hsol : LpBSQ3Comp3D w x y α β γ)
    (hnm : ∀ q : ℤ × ℤ × ℤ, shiftM w q ≠ shiftN w q)
    (hnl : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftN w q)
    (hml : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftM w q) :
    (∀ q : ℤ × ℤ × ℤ, lpBSQLShape shiftN shiftM shiftL w α β γ q = 0) ∧
    (∀ q : ℤ × ℤ × ℤ, lpBSQLShape shiftM shiftL shiftN w β γ α q = 0) ∧
    (∀ q : ℤ × ℤ × ℤ, lpBSQLShape shiftL shiftN shiftM w γ α β q = 0) := by
  obtain ⟨_, hCab, hCbc, hCca⟩ := lemma_3_5 hsol hnm hnl hml
  have hkp : ∀ q, lpKPEq shiftN shiftM shiftL w q = 0 :=
    fun q ↦ lpKPEq_eq_zero_of_lpBSQ3Comp3D hsol hnm hnl hml q
  refine ⟨fun ⟨n, m, l⟩ ↦ ?_, fun ⟨n, m, l⟩ ↦ ?_, fun ⟨n, m, l⟩ ↦ ?_⟩
  · rw [lpBSQLShape_eq_companion_sub_kp shiftN_shiftM shiftN_shiftL shiftM_shiftL, hCab (n, m, l)]
    have hk : lpKPEq shiftN shiftM shiftL (shiftL w) (n, m, l) =
        lpKPEq shiftN shiftM shiftL w (n, m, l + 1) := by
      simp only [lpKPEq_def, shiftN_apply, shiftM_apply, shiftL_apply]
    rw [hk, hkp, sub_zero]
  · rw [lpBSQLShape_eq_companion_sub_kp shiftM_shiftL (fun f ↦ (shiftN_shiftM f).symm)
      (fun f ↦ (shiftN_shiftL f).symm), hCbc (n, m, l)]
    have hk : lpKPEq shiftM shiftL shiftN (shiftN w) (n, m, l) =
        lpKPEq shiftN shiftM shiftL w (n + 1, m, l) := by
      simp only [lpKPEq_def, shiftN_apply, shiftM_apply, shiftL_apply]; ring
    rw [hk, hkp, sub_zero]
  · rw [lpBSQLShape_eq_companion_sub_kp (fun f ↦ (shiftN_shiftL f).symm)
      (fun f ↦ (shiftM_shiftL f).symm) shiftN_shiftM, hCca (n, m, l)]
    have hk : lpKPEq shiftL shiftN shiftM (shiftM w) (n, m, l) =
        lpKPEq shiftN shiftM shiftL w (n, m + 1, l) := by
      simp only [lpKPEq_def, shiftN_apply, shiftM_apply, shiftL_apply]; ring
    rw [hk, hkp, sub_zero]

end CompanionEquations

/-! ### 2. Planar and cubic unique evolutionary solvers (Figures 6 and 7) -/

section EvolutionarySolvers

variable {K : Type*} [Field K]

/-- Unique linear solver for the top-right corner `w₂₂` of the planar nine-point lpBSQ equation
`Q_{αβ}(w) = 0` (`Figure 6`, `main.tex:1249`). -/
def solvePlanarQ (α β w00 w10 w20 w01 w11 w21 w02 w12 : K) : K :=
  (w00 * (w10 - w01) + (w01 * w12 - w10 * w21) +
    (α ^ 3 - β ^ 3) / (w11 - w20) - (α ^ 3 - β ^ 3) / (w02 - w11)) / (w12 - w21)

theorem solvePlanarQ_def (α β w00 w10 w20 w01 w11 w21 w02 w12 : K) :
    solvePlanarQ α β w00 w10 w20 w01 w11 w21 w02 w12 =
      (w00 * (w10 - w01) + (w01 * w12 - w10 * w21) +
        (α ^ 3 - β ^ 3) / (w11 - w20) - (α ^ 3 - β ^ 3) / (w02 - w11)) / (w12 - w21) := by
  rfl

/-- On an elementary `3 × 3` square where `w₁₂ ≠ w₂₁`, `Q_{αβ}(w) = 0` uniquely determines `w₂₂`
as `solvePlanarQ`. -/
theorem lpBSQ9Pt_eq_zero_iff_eq_solvePlanarQ {ι : Type*} {s₁ s₂ : (ι → K) → (ι → K)}
    (w : ι → K) (α β : K) (q : ι)
    (hden : s₂ (s₂ (s₁ w)) q ≠ s₂ (s₁ (s₁ w)) q) :
    lpBSQ9Pt s₁ s₂ w α β q = 0 ↔
      s₂ (s₂ (s₁ (s₁ w))) q = solvePlanarQ α β (w q) (s₁ w q) (s₁ (s₁ w) q) (s₂ w q)
        (s₂ (s₁ w) q) (s₂ (s₁ (s₁ w)) q) (s₂ (s₂ w) q) (s₂ (s₂ (s₁ w)) q) := by
  have hne : s₂ (s₂ (s₁ w)) q - s₂ (s₁ (s₁ w)) q ≠ 0 := sub_ne_zero.mpr hden
  rw [lpBSQ9Pt_def, solvePlanarQ_def, eq_div_iff hne]
  constructor <;> intro h <;> linear_combination h

/-- Unique solver for Mode 1 of the cubic companion system (`Figure 7`, cube 1): given
`(w, wt, wh, wb, wtb, whb)`, recovers `(wth, wthb)`. -/
def solveCubeMode1 (α β γ w wt wh wb wtb whb : K) : K × K :=
  let Fab := (α ^ 3 - γ ^ 3) / (wt - wb) - (β ^ 3 - γ ^ 3) / (wh - wb)
  let Fbc := (β ^ 3 - α ^ 3) / (wh - wt) - (γ ^ 3 - α ^ 3) / (wb - wt)
  (wtb + (Fbc / Fab) * (wtb - whb), w + Fab / (wtb - whb))

theorem solveCubeMode1_def (α β γ w wt wh wb wtb whb : K) :
    solveCubeMode1 α β γ w wt wh wb wtb whb =
      let Fab := (α ^ 3 - γ ^ 3) / (wt - wb) - (β ^ 3 - γ ^ 3) / (wh - wb)
      let Fbc := (β ^ 3 - α ^ 3) / (wh - wt) - (γ ^ 3 - α ^ 3) / (wb - wt)
      (wtb + (Fbc / Fab) * (wtb - whb), w + Fab / (wtb - whb)) := by
  rfl

/-- Unique solver for Mode 2 of the cubic companion system (`Figure 7`, cube 2): given
`(w, wt, wh, wb, whb, wth)`, recovers `(wtb, wthb)` via cyclic rotation `(γ, α, β)`. -/
def solveCubeMode2 (α β γ w wt wh wb whb wth : K) : K × K :=
  solveCubeMode1 γ α β w wb wt wh whb wth

/-- Unique solver for Mode 3 of the cubic companion system (`Figure 7`, cube 3): given
`(w, wt, wh, wb, wth, wtb)`, recovers `(whb, wthb)` via cyclic rotation `(β, γ, α)`. -/
def solveCubeMode3 (α β γ w wt wh wb wth wtb : K) : K × K :=
  solveCubeMode1 β γ α w wh wb wt wth wtb

theorem solveCubeMode2_def (α β γ w wt wh wb whb wth : K) :
    solveCubeMode2 α β γ w wt wh wb whb wth = solveCubeMode1 γ α β w wb wt wh whb wth := by rfl

theorem solveCubeMode3_def (α β γ w wt wh wb wth wtb : K) :
    solveCubeMode3 α β γ w wt wh wb wth wtb = solveCubeMode1 β γ α w wh wb wt wth wtb := by rfl

private lemma cube_mode1_alg (w w12 w13 w23 w123 Fab Fbc : K)
    (hden : w13 - w23 ≠ 0) (hFab : Fab ≠ 0) :
    ((w13 - w23) * (w - w123) + Fab = 0 ∧ (w12 - w13) * (w - w123) + Fbc = 0) ↔
      (w12 = w13 + (Fbc / Fab) * (w13 - w23) ∧ w123 = w + Fab / (w13 - w23)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have htop : w123 = w + Fab / (w13 - w23) := by
      have hm : (w - w123) * (w13 - w23) = -Fab := by linear_combination h1
      have hdiv := (eq_div_iff hden).mpr hm
      linear_combination -hdiv
    have hdiff : w - w123 = -Fab / (w13 - w23) := by rw [htop]; field_simp [hden]; ring
    rw [hdiff] at h2
    have hm1 : (w12 - w13) * (-Fab / (w13 - w23)) = -Fbc := by linear_combination h2
    have hm2 : (w12 - w13) * (-Fab) = -Fbc * (w13 - w23) := by
      have h3 := congrArg (· * (w13 - w23)) hm1
      calc (w12 - w13) * (-Fab) = (w12 - w13) * (-Fab / (w13 - w23)) * (w13 - w23) := by
            field_simp [hden]
        _ = -Fbc * (w13 - w23) := h3
    have hm3 : w12 - w13 = (Fbc / Fab) * (w13 - w23) := by
      apply mul_right_cancel₀ (neg_ne_zero.mpr hFab)
      rw [hm2]; field_simp [hFab]
    exact ⟨by linear_combination hm3, htop⟩
  · rintro ⟨hw12, htop⟩
    have hdiff : w - w123 = -Fab / (w13 - w23) := by rw [htop]; ring
    constructor
    · rw [hdiff]; field_simp [hden]; ring
    · rw [hdiff, hw12]; field_simp [hden, hFab]; ring

/-- Generic Mode-1 uniqueness equivalence for any three pairwise commuting shift operators:
`C_{αβ} = 0 ∧ C_{βγ} = 0` uniquely determines `(s₁ (s₂ w), s₂ (s₁ (s₃ w)))` as `solveCubeMode1`. -/
theorem cube_companion_iff_mode1_on {ι : Type*} {s₁ s₂ s₃ : (ι → K) → (ι → K)}
    (h12 : ∀ f : ι → K, s₁ (s₂ f) = s₂ (s₁ f))
    (h13 : ∀ f : ι → K, s₁ (s₃ f) = s₃ (s₁ f))
    (h23 : ∀ f : ι → K, s₂ (s₃ f) = s₃ (s₂ f))
    (w : ι → K) (α β γ : K) (q : ι)
    (hwtb_whb : s₁ (s₃ w) q ≠ s₂ (s₃ w) q)
    (hFab : (α ^ 3 - γ ^ 3) / (s₁ w q - s₃ w q) - (β ^ 3 - γ ^ 3) / (s₂ w q - s₃ w q) ≠ 0) :
    (lpBSQCompanion s₁ s₂ s₃ w α β γ q = 0 ∧ lpBSQCompanion s₂ s₃ s₁ w β γ α q = 0) ↔
      (s₁ (s₂ w) q, s₂ (s₁ (s₃ w)) q) =
        solveCubeMode1 α β γ (w q) (s₁ w q) (s₂ w q) (s₃ w q) (s₁ (s₃ w) q) (s₂ (s₃ w) q) := by
  have hden : s₁ (s₃ w) q - s₂ (s₃ w) q ≠ 0 := sub_ne_zero.mpr hwtb_whb
  rw [lpBSQCompanion_def, lpBSQCompanion_def, solveCubeMode1_def, Prod.ext_iff]
  dsimp only
  have e1 : s₂ (s₁ w) q = s₁ (s₂ w) q := by rw [h12]
  have e2 : s₃ (s₁ w) q = s₁ (s₃ w) q := by rw [h13]
  have e3 : s₃ (s₂ (s₁ w)) q = s₂ (s₁ (s₃ w)) q := by rw [← h23 (s₁ w), ← h13 w]
  rw [e1, e2, e3]
  have hassoc : ∀ a b c : K, a + b - c = a + (b - c) := fun _ _ _ ↦ add_sub_assoc _ _ _
  rw [hassoc, hassoc]
  exact cube_mode1_alg (w q) (s₁ (s₂ w) q) (s₁ (s₃ w) q) (s₂ (s₃ w) q)
    (s₂ (s₁ (s₃ w)) q) _ _ hden hFab

/-- Mode 1 uniqueness (`Figure 7`, cube 1): `C_{αβ} = 0 ∧ C_{βγ} = 0` uniquely determines
`(\wh{\wt{w}}, \wh{\wt{\overline{w}}})` in terms of `(w, \wt{w}, \wh{w}, \overline{w},
\wt{\overline{w}}, \wh{\overline{w}})`. -/
theorem cube_companion_iff_mode1 (w : ℤ × ℤ × ℤ → K) (α β γ : K) (q : ℤ × ℤ × ℤ)
    (hwtb_whb : shiftN (shiftL w) q ≠ shiftM (shiftL w) q)
    (hFab : (α ^ 3 - γ ^ 3) / (shiftN w q - shiftL w q) -
      (β ^ 3 - γ ^ 3) / (shiftM w q - shiftL w q) ≠ 0) :
    (lpBSQCompanion shiftN shiftM shiftL w α β γ q = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN w β γ α q = 0) ↔
      (shiftN (shiftM w) q, shiftM (shiftN (shiftL w)) q) =
        solveCubeMode1 α β γ (w q) (shiftN w q) (shiftM w q) (shiftL w q)
          (shiftN (shiftL w) q) (shiftM (shiftL w) q) :=
  cube_companion_iff_mode1_on shiftN_shiftM shiftN_shiftL shiftM_shiftL w α β γ q
    hwtb_whb hFab

/-- Mode 2 uniqueness (`Figure 7`, cube 2): `C_{αβ} = 0 ∧ C_{βγ} = 0` uniquely determines
`(\wt{\overline{w}}, \wh{\wt{\overline{w}}})` in terms of `(w, \wt{w}, \wh{w}, \overline{w},
\wh{\overline{w}}, \wh{\wt{w}})`. -/
theorem cube_companion_iff_mode2 (w : ℤ × ℤ × ℤ → K) (α β γ : K) (q : ℤ × ℤ × ℤ)
    (hwhb_wth : shiftL (shiftM w) q ≠ shiftN (shiftM w) q)
    (hFca : (γ ^ 3 - β ^ 3) / (shiftL w q - shiftM w q) -
      (α ^ 3 - β ^ 3) / (shiftN w q - shiftM w q) ≠ 0) :
    (lpBSQCompanion shiftN shiftM shiftL w α β γ q = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN w β γ α q = 0) ↔
      (shiftL (shiftN w) q, shiftN (shiftL (shiftM w)) q) =
        solveCubeMode2 α β γ (w q) (shiftN w q) (shiftM w q) (shiftL w q)
          (shiftM (shiftL w) q) (shiftN (shiftM w) q) := by
  have hiff := cube_companion_iff_mode1_on
    (fun f ↦ (shiftN_shiftL f).symm) (fun f ↦ (shiftM_shiftL f).symm) shiftN_shiftM
    w γ α β q hwhb_wth hFca
  have hc : (lpBSQCompanion shiftN shiftM shiftL w α β γ q = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN w β γ α q = 0) ↔
      (lpBSQCompanion shiftL shiftN shiftM w γ α β q = 0 ∧
        lpBSQCompanion shiftN shiftM shiftL w α β γ q = 0) := by
    constructor <;> rintro ⟨ha, hb⟩
    · exact ⟨lpBSQCompanion_third_of_two shiftN_shiftM shiftN_shiftL shiftM_shiftL ha hb, ha⟩
    · have hsum := lpBSQCompanion_cyclic_sum shiftN_shiftM shiftN_shiftL shiftM_shiftL w α β γ q
      exact ⟨hb, by linear_combination hsum - ha - hb⟩
  have hm : shiftM (shiftL w) q = shiftL (shiftM w) q := by rw [shiftM_shiftL]
  simpa only [solveCubeMode2_def, hm] using hc.trans hiff

/-- Mode 3 uniqueness (`Figure 7`, cube 3): `C_{αβ} = 0 ∧ C_{βγ} = 0` uniquely determines
`(\wh{\overline{w}}, \wh{\wt{\overline{w}}})` in terms of `(w, \wt{w}, \wh{w}, \overline{w},
\wh{\wt{w}}, \wt{\overline{w}})`. -/
theorem cube_companion_iff_mode3 (w : ℤ × ℤ × ℤ → K) (α β γ : K) (q : ℤ × ℤ × ℤ)
    (hwth_wtb : shiftM (shiftN w) q ≠ shiftL (shiftN w) q)
    (hFbc : (β ^ 3 - α ^ 3) / (shiftM w q - shiftN w q) -
      (γ ^ 3 - α ^ 3) / (shiftL w q - shiftN w q) ≠ 0) :
    (lpBSQCompanion shiftN shiftM shiftL w α β γ q = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN w β γ α q = 0) ↔
      (shiftM (shiftL w) q, shiftL (shiftM (shiftN w)) q) =
        solveCubeMode3 α β γ (w q) (shiftN w q) (shiftM w q) (shiftL w q)
          (shiftN (shiftM w) q) (shiftN (shiftL w) q) := by
  have hiff := cube_companion_iff_mode1_on
    shiftM_shiftL (fun f ↦ (shiftN_shiftM f).symm) (fun f ↦ (shiftN_shiftL f).symm)
    w β γ α q hwth_wtb hFbc
  have hc : (lpBSQCompanion shiftN shiftM shiftL w α β γ q = 0 ∧
      lpBSQCompanion shiftM shiftL shiftN w β γ α q = 0) ↔
      (lpBSQCompanion shiftM shiftL shiftN w β γ α q = 0 ∧
        lpBSQCompanion shiftL shiftN shiftM w γ α β q = 0) := by
    constructor <;> rintro ⟨ha, hb⟩
    · exact ⟨hb, lpBSQCompanion_third_of_two shiftN_shiftM shiftN_shiftL shiftM_shiftL ha hb⟩
    · have hsum := lpBSQCompanion_cyclic_sum shiftN_shiftM shiftN_shiftL shiftM_shiftL w α β γ q
      exact ⟨by linear_combination hsum - ha - hb, ha⟩
  have hn : shiftN (shiftL w) q = shiftL (shiftN w) q := by rw [shiftN_shiftL]
  have hm : shiftN (shiftM w) q = shiftM (shiftN w) q := by rw [shiftN_shiftM]
  simpa only [solveCubeMode3_def, hn, hm] using hc.trans hiff

end EvolutionarySolvers

end Papers.arxiv_2601_05565
