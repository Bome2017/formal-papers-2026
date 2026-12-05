module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Hyperbolic,
   Trigonometric and Periodic Solutions of Local and Nonlocal Fokas-Lennels Equations",
   arXiv:2609.29019 (v1), https://arxiv.org/abs/2609.29019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29019.HyperbolicTrigPower

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Periodic Jacobi Elliptic Solutions (`arXiv:2609.29019v1`, Section 3.4)

Formalizes Solutions XVII–XXXIV of the `A = 0` reduced Fokas–Lennels amplitude ODE
$\phi''(y) = c_1 \phi(y)^5 + c_2 \phi(y)^3 + c_3 \phi(y)$ in terms of parameter-form Jacobi
elliptic functions $\mathrm{sn}(u, m)$, $\mathrm{cn}(u, m)$, $\mathrm{dn}(u, m)$ (`m = k^2`),
including the hyperbolic `m = 1` limits (`fle_zeroA_sol17_at_one`, `fle_zeroA_sol18_at_one`)
and parity identities for nonlocal FLE reductions.

## Main declarations

* `Papers.arxiv_2609_29019.fle_zeroA_sol17` through
  `Papers.arxiv_2609_29019.fle_zeroA_sol34`: exact Jacobi elliptic amplitude profiles and
  algebraic parameter relations for Solutions XVII–XXXIV (`\ref{4.1}`–`\ref{4.36}`).
* `Papers.arxiv_2609_29019.fle_zeroA_sol17_at_one`,
  `Papers.arxiv_2609_29019.fle_zeroA_sol18_at_one`: hyperbolic `m = 1` specializations of
  Solutions XVII and XVIII recovering Solution III.
* Parity identities `fle_zeroA_sol17_neg`, `fle_zeroA_sol18_neg`, `fle_zeroA_sol19_neg`,
  `fle_zeroA_sol20_neg`, `fle_zeroA_sol21_neg`, `fle_zeroA_sol22_neg`, `fle_zeroA_sol23_neg`,
  `fle_zeroA_sol24_neg`, `fle_zeroA_sol25_neg`, `fle_zeroA_sol26_neg`, `fle_zeroA_sol27_neg`,
  `fle_zeroA_sol28_neg`, `fle_zeroA_sol29_neg`, `fle_zeroA_sol30_neg`, `fle_zeroA_sol31_neg`,
  `fle_zeroA_sol32_neg`, `fle_zeroA_sol33_neg`, `fle_zeroA_sol34_neg`.

## Source correspondence

* `esfle2.tex`:
  - Eqs. (`\ref{4.1}`)–(`\ref{4.20}`): Solutions XVII–XXVI (`fle_zeroA_sol17`–`fle_zeroA_sol26`).
  - Eqs. (`\ref{4.21}`)–(`\ref{4.36}`): Solutions XXVII–XXXIV (`fle_zeroA_sol27`–`fle_zeroA_sol34`).

## Formalization Notes

* Eqs. (`\ref{4.2}`), (`\ref{4.4}`), (`\ref{4.6}`), (`\ref{4.8}`): `esfle2.tex` prints the
  opposite signs on $c_2 A^2$ ($-2m\beta^2$, $-2\beta^2$, $-2\sqrt{1-m}\beta^2$,
  $+2\sqrt{1-m}\beta^2$); differentiating $\phi$ gives $+2m\beta^2$, $+2\beta^2$,
  $+2\sqrt{1-m}\beta^2$, $-2\sqrt{1-m}\beta^2$, respectively.
* Eq. (`\ref{4.14}`) (Solution XXIII) prints $(1 + B) c_1 A^4 = -\frac{3}{4}(B - 1)[B^2 +
  (1 - m)]\beta^2$; differentiating
  $\phi = A\sqrt{(1 - \mathrm{dn}(\beta y, m))/(B + \mathrm{dn}(\beta y, m))}$ yields
  $(1 + B) c_1 A^4 = -\frac{3}{4}(B - 1)[B^2 - (1 - m)]\beta^2$.
* Eq. (`\ref{4.26}`) (Solution XXIX) prints $(1 - \sqrt{m} B) c_3 A^4$ for the $\phi^5$
  coefficient $(1 - \sqrt{m} B) c_1 A^4$.
* Eq. (`\ref{4.30}`) (Solution XXXI) prints $c_1 A^4 = -3 B [(1 - m) B - 1] \beta^2$ without
  the $(B + 1)$ prefactor and with $1$ instead of $m$; the exact relation is
  $(B + 1) c_1 A^4 = -3 B [(1 - m) B - m] \beta^2$.
* Eq. (`\ref{4.34}`) (Solution XXXIII) prints $[(1 - m) B - m] m^2 c_1 A^4 = -B[3m^2 +
  (2 + 4m - 3m^2) B]\beta^2$; differentiating $\phi = A\,\mathrm{dn}(\beta y, m) /
  \sqrt{1 + B\,\mathrm{cn}^2(\beta y, m)}$ yields $[(1 - m) B - m] c_1 A^4 = -3 B (B + 1)\beta^2$.
* Eq. (`\ref{4.36}`) (Solution XXXIV) omits the $-(1 - m)|B|^2$ term in $|B| c_2 A^2$ and
  misprints $|B| c_1 A^4$; the exact relations are
  $|B| c_2 A^2 = 2[3m - 2(2m - 1)|B| - (1 - m)|B|^2]\beta^2$ and
  $|B| c_1 A^4 = -3(1 - |B|)(m + (1 - m)|B|)\beta^2$.
-/

public section

namespace Papers.arxiv_2609_29019

/-! ### Second-Derivative and Squared-First-Derivative Identities for Jacobi Functions -/

private lemma hasDerivAt_jScale {f f' f'' : ℝ → ℝ}
    (hf' : ∀ u : ℝ, HasDerivAt f (f' u) u) (hf'' : ∀ u : ℝ, HasDerivAt f' (f'' u) u)
    (β : ℝ) :
    (∀ y : ℝ, HasDerivAt (fun t ↦ f (β * t)) (β * f' (β * y)) y) ∧
    (∀ y : ℝ, HasDerivAt (fun t ↦ β * f' (β * t)) (β ^ 2 * f'' (β * y)) y) := by
  refine ⟨?_, ?_⟩
  · intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    refine ((hf' (β * y)).comp y h1).congr_deriv ?_
    ring
  · intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have h2 := ((hf'' (β * y)).comp y h1).const_mul β
    refine h2.congr_deriv ?_
    ring

private lemma hasDerivAt_jDn_deriv {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    HasDerivAt (fun t ↦ -m * jSn m t * jCn m t)
      (((2 - m) - 2 * jDn m u ^ 2) * jDn m u) u := by
  have h1 := ((hasDerivAt_jSn m u).const_mul (-m)).mul (hasDerivAt_jCn m u)
  refine h1.congr_deriv ?_
  have hsc := jSn_sq_add_jCn_sq m u
  have hds := jDn_sq_add_mul_jSn_sq hm u
  linear_combination -m * jDn m u * hsc + 2 * jDn m u * hds

private lemma jDn_deriv_sq {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    (-m * jSn m u * jCn m u) ^ 2 = (1 - jDn m u ^ 2) * (jDn m u ^ 2 - (1 - m)) := by
  have hsc := jSn_sq_add_jCn_sq m u
  have hds := jDn_sq_add_mul_jSn_sq hm u
  linear_combination
    m ^ 2 * jSn m u ^ 2 * hsc + (jDn m u ^ 2 - m * jSn m u ^ 2 + m - 1) * hds

private lemma hasDerivAt_jCn_deriv {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    HasDerivAt (fun t ↦ -jSn m t * jDn m t)
      (-((1 - 2 * m) + 2 * m * jCn m u ^ 2) * jCn m u) u := by
  have hsn : HasDerivAt (fun t ↦ -jSn m t) (-(jCn m u * jDn m u)) u :=
    (hasDerivAt_jSn m u).neg
  have h1 := hsn.mul (hasDerivAt_jDn hm u)
  refine h1.congr_deriv ?_
  have hsc := jSn_sq_add_jCn_sq m u
  have hds := jDn_sq_add_mul_jSn_sq hm u
  linear_combination 2 * m * jCn m u * hsc - jCn m u * hds

private lemma jCn_deriv_sq {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    (-jSn m u * jDn m u) ^ 2 = (1 - jCn m u ^ 2) * ((1 - m) + m * jCn m u ^ 2) := by
  have hsc := jSn_sq_add_jCn_sq m u
  have hds := jDn_sq_add_mul_jSn_sq hm u
  linear_combination
    jSn m u ^ 2 * hds + ((1 - m) + m * jCn m u ^ 2 - m * jSn m u ^ 2) * hsc

private lemma hasDerivAt_jSn_deriv {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    HasDerivAt (fun t ↦ jCn m t * jDn m t)
      (-((1 + m) - 2 * m * jSn m u ^ 2) * jSn m u) u := by
  have h1 := (hasDerivAt_jCn m u).mul (hasDerivAt_jDn hm u)
  refine h1.congr_deriv ?_
  have hsc := jSn_sq_add_jCn_sq m u
  have hds := jDn_sq_add_mul_jSn_sq hm u
  linear_combination -m * jSn m u * hsc - jSn m u * hds

private lemma jSn_deriv_sq {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    (jCn m u * jDn m u) ^ 2 = (1 - jSn m u ^ 2) * (1 - m * jSn m u ^ 2) := by
  have hsc := jSn_sq_add_jCn_sq m u
  have hds := jDn_sq_add_mul_jSn_sq hm u
  linear_combination jCn m u ^ 2 * hds + (1 - m * jSn m u ^ 2) * hsc

private lemma hasDerivAt_one_add_mul_jCn_sq {m : ℝ} (hm : 0 ≤ m) (B β : ℝ) :
    (∀ y : ℝ, HasDerivAt (fun t ↦ 1 + B * jCn m (β * t) ^ 2)
      (-2 * B * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y)) y) ∧
    (∀ y : ℝ, HasDerivAt (fun t ↦ -2 * B * β * jSn m (β * t) * jCn m (β * t) * jDn m (β * t))
      (-2 * B * β ^ 2 * (jCn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
        jSn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
        m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2)) y) := by
  rcases hasDerivAt_jScale (hasDerivAt_jCn m) (hasDerivAt_jCn_deriv hm) β with ⟨hc', _⟩
  rcases hasDerivAt_jScale (hasDerivAt_jSn m) (hasDerivAt_jSn_deriv hm) β with ⟨hs', _⟩
  rcases hasDerivAt_jScale (hasDerivAt_jDn hm) (hasDerivAt_jDn_deriv hm) β with ⟨hd', _⟩
  refine ⟨?_, ?_⟩
  · intro y
    refine (((hc' y).pow 2).const_mul B).const_add 1 |>.congr_deriv ?_
    ring
  · intro y
    have h1 := (((hs' y).const_mul (-2 * B * β)).fun_mul (hc' y)).fun_mul (hd' y)
    refine h1.congr_deriv ?_
    ring

/-! ### Solutions XVII–XX (Single-Factor Square-Root Profiles) -/

/-- **Solution XVII** (`\ref{4.1}`–`\ref{4.2}`): `ϕ(y) = A * √(1 + cn(β y, m))` (`0 ≤ m`, `A ≠ 0`)
valid off the nodal zeros where `1 + cn(β y, m) = 0` (repairing `c_2 A^2 = +2 m β^2` in
`\ref{4.2}`). -/
theorem fle_zeroA_sol17 {m A β c₁ c₂ c₃ : ℝ} (hm : 0 ≤ m) (hA : A ≠ 0)
    (hc₁ : c₁ * A ^ 4 = -(3 * m * β ^ 2 / 4))
    (hc₂ : c₂ * A ^ 2 = 2 * m * β ^ 2)
    (hc₃ : c₃ = -((4 * m + 1) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 + jCn m (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt (1 + jCn m (β * y))) := by
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 + jCn m (β * y)}) (A := A) (β := β) (a := 1) (b := 1) (c := 1) (d := 0)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jCn m) (hasDerivAt_jCn_deriv hm)
    (fun y hy ↦ by simpa using hy) (fun _ _ ↦ by norm_num) ?_
  · convert hOn using 2
    simp
  · intro y _
    dsimp only
    rw [jCn_deriv_sq hm (β * y)]
    set c := jCn m (β * y)
    have hpoly :
        β ^ 2 * (1 * 1 - 1 * 0) *
          (2 * (1 + 1 * c) * (1 + 0 * c) * (-((1 - 2 * m) + 2 * m * c ^ 2) * c) -
            (1 * 1 - 1 * 0 + 4 * 0 * (1 + 1 * c)) *
              ((1 - c ^ 2) * ((1 - m) + m * c ^ 2))) -
        4 * (c₁ * A ^ 4 * (1 + 1 * c) ^ 4 + c₂ * A ^ 2 * (1 + 1 * c) ^ 3 * (1 + 0 * c) +
          c₃ * (1 + 1 * c) ^ 2 * (1 + 0 * c) ^ 2) =
        -4 * (1 + c) ^ 4 * (c₁ * A ^ 4 + 3 * m * β ^ 2 / 4) -
        4 * (1 + c) ^ 3 * (c₂ * A ^ 2 - 2 * m * β ^ 2) -
        4 * (1 + c) ^ 2 * (c₃ + (4 * m + 1) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (by
      rw [hpoly]
      linear_combination -4 * (1 + c) ^ 4 * hc₁ - 4 * (1 + c) ^ 3 * hc₂ - 4 * (1 + c) ^ 2 * hc₃)

/-- Hyperbolic `m = 1` specialization of **Solution XVII** recovering Solution III globally. -/
theorem fle_zeroA_sol17_at_one {A β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0)
    (hc₁ : c₁ * A ^ 4 = -(3 * 1 * β ^ 2 / 4))
    (hc₂ : c₂ * A ^ 2 = 2 * 1 * β ^ 2)
    (hc₃ : c₃ = -((4 * 1 + 1) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A * Real.sqrt (1 + jCn 1 (β * y))) := by
  have h3 := fle_zeroA_sol3 (β := β) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) hA
    (by linarith) (by linarith) (by linarith)
  have h_eq : (fun y ↦ A * Real.sqrt (1 + sech (β * y))) =
      (fun y ↦ A * Real.sqrt (1 + jCn 1 (β * y))) := by
    ext y
    rw [jCn_one_param]
  rwa [← h_eq]

/-- Parity of **Solution XVII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol17_neg (m A β y : ℝ) :
    A * Real.sqrt (1 + jCn m (β * -y)) = A * Real.sqrt (1 + jCn m (β * y)) := by
  simp [mul_neg]

/-- **Solution XVIII** (`\ref{4.3}`–`\ref{4.4}`): `ϕ(y) = A * √(1 + dn(β y, m))` for `0 ≤ m ≤ 1`,
`A ≠ 0` (repairing `c_2 A^2 = +2 β^2` in `\ref{4.4}`). -/
theorem fle_zeroA_sol18 {m A β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hA : A ≠ 0)
    (hc₁ : c₁ * A ^ 4 = -(3 * β ^ 2 / 4))
    (hc₂ : c₂ * A ^ 2 = 2 * β ^ 2)
    (hc₃ : c₃ = -((4 + m) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A * Real.sqrt (1 + jDn m (β * y))) := by
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := Set.univ) (A := A) (β := β) (a := 1) (b := 1) (c := 1) (d := 0)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jDn hm0) (hasDerivAt_jDn_deriv hm0)
    (fun y _ ↦ by simpa using add_pos zero_lt_one (jDn_pos_of_mem_Icc hm0 hm1 (β * y)))
    (fun _ _ ↦ by norm_num) ?_
  · rcases (isPhi6ZeroAODESolutionOn_def _ _ _ _ _).mp hOn with ⟨ϕ', ϕ'', h1, h2, h3⟩
    have h_eq : (fun y ↦ A * Real.sqrt (1 + jDn m (β * y))) =
        (fun y ↦ A * Real.sqrt ((1 + 1 * jDn m (β * y)) / (1 + 0 * jDn m (β * y)))) := by
      ext y
      simp
    rw [h_eq]
    exact ⟨ϕ', ϕ'', fun y ↦ h1 y trivial, fun y ↦ h2 y trivial, fun y ↦ h3 y trivial⟩
  · intro y _
    dsimp only
    rw [jDn_deriv_sq hm0 (β * y)]
    set d := jDn m (β * y)
    have hpoly :
        β ^ 2 * (1 * 1 - 1 * 0) *
          (2 * (1 + 1 * d) * (1 + 0 * d) * (((2 - m) - 2 * d ^ 2) * d) -
            (1 * 1 - 1 * 0 + 4 * 0 * (1 + 1 * d)) *
              ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
        4 * (c₁ * A ^ 4 * (1 + 1 * d) ^ 4 + c₂ * A ^ 2 * (1 + 1 * d) ^ 3 * (1 + 0 * d) +
          c₃ * (1 + 1 * d) ^ 2 * (1 + 0 * d) ^ 2) =
        -4 * (1 + d) ^ 4 * (c₁ * A ^ 4 + 3 * β ^ 2 / 4) -
        4 * (1 + d) ^ 3 * (c₂ * A ^ 2 - 2 * β ^ 2) -
        4 * (1 + d) ^ 2 * (c₃ + (4 + m) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (by
      rw [hpoly]
      linear_combination -4 * (1 + d) ^ 4 * hc₁ - 4 * (1 + d) ^ 3 * hc₂ - 4 * (1 + d) ^ 2 * hc₃)

/-- Hyperbolic `m = 1` specialization of **Solution XVIII** recovering Solution III. -/
theorem fle_zeroA_sol18_at_one {A β c₁ c₂ c₃ : ℝ} (hA : A ≠ 0)
    (hc₁ : c₁ * A ^ 4 = -(3 * β ^ 2 / 4))
    (hc₂ : c₂ * A ^ 2 = 2 * β ^ 2)
    (hc₃ : c₃ = -((4 + 1) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A * Real.sqrt (1 + jDn 1 (β * y))) :=
  fle_zeroA_sol18 zero_le_one le_rfl hA hc₁ hc₂ hc₃

/-- Parity of **Solution XVIII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol18_neg (m A β y : ℝ) :
    A * Real.sqrt (1 + jDn m (β * -y)) = A * Real.sqrt (1 + jDn m (β * y)) := by
  simp [mul_neg]

/-- **Solution XIX** (`\ref{4.5}`–`\ref{4.6}`):
`ϕ(y) = A * √(dn(β y, m) + √(1 - m))` for `0 ≤ m < 1`, `A ≠ 0`
(repairing `c_2 A^2 = +2 √(1 - m) β^2` in `\ref{4.6}`). -/
theorem fle_zeroA_sol19 {m A β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hA : A ≠ 0)
    (hc₁ : c₁ * A ^ 4 = -(3 * β ^ 2 / 4))
    (hc₂ : c₂ * A ^ 2 = 2 * Real.sqrt (1 - m) * β ^ 2)
    (hc₃ : c₃ = (5 * m - 4) * β ^ 2 / 4) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt (jDn m (β * y) + Real.sqrt (1 - m))) := by
  have h1m : 0 < 1 - m := by linarith
  have hsr2 : Real.sqrt (1 - m) ^ 2 = 1 - m := Real.sq_sqrt h1m.le
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := Set.univ) (A := A) (β := β) (a := Real.sqrt (1 - m)) (b := 1) (c := 1) (d := 0)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jDn hm0) (hasDerivAt_jDn_deriv hm0)
    (fun y _ ↦ by
      have hd := jDn_pos_of_mem_Icc hm0 hm1.le (β * y)
      have hs := Real.sqrt_pos.mpr h1m
      linarith)
    (fun _ _ ↦ by norm_num) ?_
  · rcases (isPhi6ZeroAODESolutionOn_def _ _ _ _ _).mp hOn with ⟨ϕ', ϕ'', h1, h2, h3⟩
    have h_eq : (fun y ↦ A * Real.sqrt (jDn m (β * y) + Real.sqrt (1 - m))) =
        (fun y ↦ A * Real.sqrt
          ((Real.sqrt (1 - m) + 1 * jDn m (β * y)) / (1 + 0 * jDn m (β * y)))) := by
      ext y
      simp [add_comm]
    rw [h_eq]
    exact ⟨ϕ', ϕ'', fun y ↦ h1 y trivial, fun y ↦ h2 y trivial, fun y ↦ h3 y trivial⟩
  · intro y _
    dsimp only
    rw [jDn_deriv_sq hm0 (β * y)]
    set d := jDn m (β * y)
    set r := Real.sqrt (1 - m)
    have hpoly :
        β ^ 2 * (1 * 1 - r * 0) *
          (2 * (r + 1 * d) * (1 + 0 * d) * (((2 - m) - 2 * d ^ 2) * d) -
            (1 * 1 - r * 0 + 4 * 0 * (r + 1 * d)) *
              ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
        4 * (c₁ * A ^ 4 * (r + 1 * d) ^ 4 + c₂ * A ^ 2 * (r + 1 * d) ^ 3 * (1 + 0 * d) +
          c₃ * (r + 1 * d) ^ 2 * (1 + 0 * d) ^ 2) =
        -4 * (r + d) ^ 4 * (c₁ * A ^ 4 + 3 * β ^ 2 / 4) -
        4 * (r + d) ^ 3 * (c₂ * A ^ 2 - 2 * r * β ^ 2) -
        4 * (r + d) ^ 2 * (c₃ - (5 * m - 4) * β ^ 2 / 4) := by
      calc
        β ^ 2 * (1 * 1 - r * 0) *
            (2 * (r + 1 * d) * (1 + 0 * d) * (((2 - m) - 2 * d ^ 2) * d) -
              (1 * 1 - r * 0 + 4 * 0 * (r + 1 * d)) *
                ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
          4 * (c₁ * A ^ 4 * (r + 1 * d) ^ 4 + c₂ * A ^ 2 * (r + 1 * d) ^ 3 * (1 + 0 * d) +
            c₃ * (r + 1 * d) ^ 2 * (1 + 0 * d) ^ 2) =
          β ^ 2 * (2 * (r + d) * ((2 - m - 2 * d ^ 2) * d) - (1 - d ^ 2) * (d ^ 2 - r ^ 2)) -
          4 * (c₁ * A ^ 4 * (r + d) ^ 4 + c₂ * A ^ 2 * (r + d) ^ 3 + c₃ * (r + d) ^ 2) := by
            rw [hsr2]
            ring
        _ = -4 * (r + d) ^ 4 * (c₁ * A ^ 4 + 3 * β ^ 2 / 4) -
            4 * (r + d) ^ 3 * (c₂ * A ^ 2 - 2 * r * β ^ 2) -
            4 * (r + d) ^ 2 * (c₃ - (5 * m - 4) * β ^ 2 / 4) := by
            have hm_eq : m = 1 - r ^ 2 := by linarith [hsr2]
            rw [hm_eq]
            ring
    exact sub_eq_zero.mp (by
      rw [hpoly]
      linear_combination -4 * (r + d) ^ 4 * hc₁ - 4 * (r + d) ^ 3 * hc₂ - 4 * (r + d) ^ 2 * hc₃)

/-- Parity of **Solution XIX**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol19_neg (m A β y : ℝ) :
    A * Real.sqrt (jDn m (β * -y) + Real.sqrt (1 - m)) =
      A * Real.sqrt (jDn m (β * y) + Real.sqrt (1 - m)) := by
  simp [mul_neg]

/-- **Solution XX** (`\ref{4.7}`–`\ref{4.8}`):
`ϕ(y) = A * √(dn(β y, m) - √(1 - m))` for `0 ≤ m ≤ 1`, `A ≠ 0`, valid on the open domain
`{y : ℝ | √(1 - m) < dn(β y, m)}` (repairing `c_2 A^2 = -2 √(1 - m) β^2` in `\ref{4.8}`). -/
theorem fle_zeroA_sol20 {m A β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hA : A ≠ 0)
    (hc₁ : c₁ * A ^ 4 = -(3 * β ^ 2 / 4))
    (hc₂ : c₂ * A ^ 2 = -(2 * Real.sqrt (1 - m) * β ^ 2))
    (hc₃ : c₃ = (5 * m - 4) * β ^ 2 / 4) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | Real.sqrt (1 - m) < jDn m (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt (jDn m (β * y) - Real.sqrt (1 - m))) := by
  have hsr2 : Real.sqrt (1 - m) ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | Real.sqrt (1 - m) < jDn m (β * y)})
    (A := A) (β := β) (a := -Real.sqrt (1 - m)) (b := 1) (c := 1) (d := 0)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jDn hm0) (hasDerivAt_jDn_deriv hm0)
    (fun y hy ↦ by
      change Real.sqrt (1 - m) < jDn m (β * y) at hy
      linarith)
    (fun _ _ ↦ by norm_num) ?_
  · have h_eq :
        (fun y ↦ A * Real.sqrt (jDn m (β * y) - Real.sqrt (1 - m))) =
        (fun y ↦ A * Real.sqrt
          ((-Real.sqrt (1 - m) + 1 * jDn m (β * y)) / (1 + 0 * jDn m (β * y)))) := by
      ext y
      simp [sub_eq_add_neg, add_comm]
    rwa [h_eq]
  · intro y _
    dsimp only
    rw [jDn_deriv_sq hm0 (β * y)]
    set d := jDn m (β * y)
    set r := Real.sqrt (1 - m)
    have hpoly :
        β ^ 2 * (1 * 1 - -r * 0) *
          (2 * (-r + 1 * d) * (1 + 0 * d) * (((2 - m) - 2 * d ^ 2) * d) -
            (1 * 1 - -r * 0 + 4 * 0 * (-r + 1 * d)) *
              ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
        4 * (c₁ * A ^ 4 * (-r + 1 * d) ^ 4 + c₂ * A ^ 2 * (-r + 1 * d) ^ 3 * (1 + 0 * d) +
          c₃ * (-r + 1 * d) ^ 2 * (1 + 0 * d) ^ 2) =
        -4 * (d - r) ^ 4 * (c₁ * A ^ 4 + 3 * β ^ 2 / 4) -
        4 * (d - r) ^ 3 * (c₂ * A ^ 2 + 2 * r * β ^ 2) -
        4 * (d - r) ^ 2 * (c₃ - (5 * m - 4) * β ^ 2 / 4) := by
      calc
        β ^ 2 * (1 * 1 - -r * 0) *
            (2 * (-r + 1 * d) * (1 + 0 * d) * (((2 - m) - 2 * d ^ 2) * d) -
              (1 * 1 - -r * 0 + 4 * 0 * (-r + 1 * d)) *
                ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
          4 * (c₁ * A ^ 4 * (-r + 1 * d) ^ 4 + c₂ * A ^ 2 * (-r + 1 * d) ^ 3 * (1 + 0 * d) +
            c₃ * (-r + 1 * d) ^ 2 * (1 + 0 * d) ^ 2) =
          β ^ 2 * (2 * (d - r) * ((2 - m - 2 * d ^ 2) * d) - (1 - d ^ 2) * (d ^ 2 - r ^ 2)) -
          4 * (c₁ * A ^ 4 * (d - r) ^ 4 + c₂ * A ^ 2 * (d - r) ^ 3 + c₃ * (d - r) ^ 2) := by
            rw [hsr2]
            ring
        _ = -4 * (d - r) ^ 4 * (c₁ * A ^ 4 + 3 * β ^ 2 / 4) -
            4 * (d - r) ^ 3 * (c₂ * A ^ 2 + 2 * r * β ^ 2) -
            4 * (d - r) ^ 2 * (c₃ - (5 * m - 4) * β ^ 2 / 4) := by
            have hm_eq : m = 1 - r ^ 2 := by linarith [hsr2]
            rw [hm_eq]
            ring
    exact sub_eq_zero.mp (by
      rw [hpoly]
      linear_combination -4 * (d - r) ^ 4 * hc₁ - 4 * (d - r) ^ 3 * hc₂ - 4 * (d - r) ^ 2 * hc₃)

/-- Parity of **Solution XX**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol20_neg (m A β y : ℝ) :
    A * Real.sqrt (jDn m (β * -y) - Real.sqrt (1 - m)) =
      A * Real.sqrt (jDn m (β * y) - Real.sqrt (1 - m)) := by
  simp [mul_neg]

/-! ### Solutions XXI–XXX (Linear-Fractional Square-Root Profiles) -/

/-- **Solution XXI** (`\ref{4.9}`–`\ref{4.10}`):
`ϕ(y) = A * √((1 + dn(β y, m)) / (B + dn(β y, m)))` for `0 ≤ m ≤ 1`, `1 < B`, `A ≠ 0`. -/
theorem fle_zeroA_sol21 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hA : A ≠ 0)
    (hB : 1 < B)
    (hc₁ : (B - 1) * c₁ * A ^ 4 = -(3 * (1 + B) * (B ^ 2 - (1 - m)) * β ^ 2 / 4))
    (hc₂ : (B - 1) * c₂ * A ^ 2 = (B * (2 * B + m) - 2 * (1 - m)) * β ^ 2)
    (hc₃ : (B - 1) * c₃ = -(((4 + m) * B + (5 * m - 4)) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 + jDn m (β * y)) / (B + jDn m (β * y)))) := by
  have hB1 : B - 1 ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := Set.univ) (A := A) (β := β) (a := 1) (b := 1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jDn hm0) (hasDerivAt_jDn_deriv hm0)
    (fun y _ ↦ by simpa using add_pos zero_lt_one (jDn_pos_of_mem_Icc hm0 hm1 (β * y)))
    (fun y _ ↦ by
      have hd := jDn_pos_of_mem_Icc hm0 hm1 (β * y)
      linarith) ?_
  · rcases (isPhi6ZeroAODESolutionOn_def _ _ _ _ _).mp hOn with ⟨ϕ', ϕ'', h1, h2, h3⟩
    have h_eq :
        (fun y ↦ A * Real.sqrt ((1 + jDn m (β * y)) / (B + jDn m (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + 1 * jDn m (β * y)) / (B + 1 * jDn m (β * y)))) := by
      ext y
      simp
    rw [h_eq]
    exact ⟨ϕ', ϕ'', fun y ↦ h1 y trivial, fun y ↦ h2 y trivial, fun y ↦ h3 y trivial⟩
  · intro y _
    dsimp only
    rw [jDn_deriv_sq hm0 (β * y)]
    set d := jDn m (β * y)
    have hpoly :
        (B - 1) * (β ^ 2 * (1 * B - 1 * 1) *
          (2 * (1 + 1 * d) * (B + 1 * d) * (((2 - m) - 2 * d ^ 2) * d) -
            (1 * B - 1 * 1 + 4 * 1 * (1 + 1 * d)) *
              ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
          4 * (c₁ * A ^ 4 * (1 + 1 * d) ^ 4 + c₂ * A ^ 2 * (1 + 1 * d) ^ 3 * (B + 1 * d) +
            c₃ * (1 + 1 * d) ^ 2 * (B + 1 * d) ^ 2)) =
        -4 * (1 + d) ^ 4 * ((B - 1) * c₁ * A ^ 4 + 3 * (1 + B) * (B ^ 2 - (1 - m)) * β ^ 2 / 4) -
        4 * (1 + d) ^ 3 * (B + d) *
          ((B - 1) * c₂ * A ^ 2 - (B * (2 * B + m) - 2 * (1 - m)) * β ^ 2) -
        4 * (1 + d) ^ 2 * (B + d) ^ 2 *
          ((B - 1) * c₃ + ((4 + m) * B + (5 * m - 4)) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 + d) ^ 4 * hc₁ - 4 * (1 + d) ^ 3 * (B + d) * hc₂ -
        4 * (1 + d) ^ 2 * (B + d) ^ 2 * hc₃))

/-- Parity of **Solution XXI**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol21_neg (m A B β y : ℝ) :
    A * Real.sqrt ((1 + jDn m (β * -y)) / (B + jDn m (β * -y))) =
      A * Real.sqrt ((1 + jDn m (β * y)) / (B + jDn m (β * y))) := by
  simp [mul_neg]

/-- **Solution XXII** (`\ref{4.11}`–`\ref{4.12}`):
`ϕ(y) = A * √((1 + cn(β y, m)) / (B + cn(β y, m)))` for `0 ≤ m`, `1 < B`, `A ≠ 0`, valid on
`{y : ℝ | 0 < 1 + cn(β y, m)}`. -/
theorem fle_zeroA_sol22 {m A B β c₁ c₂ c₃ : ℝ} (hm : 0 ≤ m) (hA : A ≠ 0) (hB : 1 < B)
    (hc₁ : (B - 1) * c₁ * A ^ 4 = -(3 * (1 + B) * (m * B ^ 2 + (1 - m)) * β ^ 2 / 4))
    (hc₂ : (B - 1) * c₂ * A ^ 2 = (B * (2 * m * B + 1) + 2 * (1 - m)) * β ^ 2)
    (hc₃ : (B - 1) * c₃ = -(((4 * m + 1) * B + (5 - 4 * m)) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 + jCn m (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 + jCn m (β * y)) / (B + jCn m (β * y)))) := by
  have hB1 : B - 1 ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 + jCn m (β * y)}) (A := A) (β := β) (a := 1) (b := 1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jCn m) (hasDerivAt_jCn_deriv hm)
    (fun y hy ↦ by simpa using hy)
    (fun y _ ↦ by
      have hc := (abs_le.mp (abs_jCn_le_one m (β * y))).1
      linarith) ?_
  · convert hOn using 2
    simp
  · intro y _
    dsimp only
    rw [jCn_deriv_sq hm (β * y)]
    set c := jCn m (β * y)
    have hpoly :
        (B - 1) * (β ^ 2 * (1 * B - 1 * 1) *
          (2 * (1 + 1 * c) * (B + 1 * c) * (-((1 - 2 * m) + 2 * m * c ^ 2) * c) -
            (1 * B - 1 * 1 + 4 * 1 * (1 + 1 * c)) *
              ((1 - c ^ 2) * ((1 - m) + m * c ^ 2))) -
          4 * (c₁ * A ^ 4 * (1 + 1 * c) ^ 4 + c₂ * A ^ 2 * (1 + 1 * c) ^ 3 * (B + 1 * c) +
            c₃ * (1 + 1 * c) ^ 2 * (B + 1 * c) ^ 2)) =
        -4 * (1 + c) ^ 4 *
          ((B - 1) * c₁ * A ^ 4 + 3 * (1 + B) * (m * B ^ 2 + (1 - m)) * β ^ 2 / 4) -
        4 * (1 + c) ^ 3 * (B + c) *
          ((B - 1) * c₂ * A ^ 2 - (B * (2 * m * B + 1) + 2 * (1 - m)) * β ^ 2) -
        4 * (1 + c) ^ 2 * (B + c) ^ 2 *
          ((B - 1) * c₃ + ((4 * m + 1) * B + (5 - 4 * m)) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 + c) ^ 4 * hc₁ - 4 * (1 + c) ^ 3 * (B + c) * hc₂ -
        4 * (1 + c) ^ 2 * (B + c) ^ 2 * hc₃))

/-- Parity of **Solution XXII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol22_neg (m A B β y : ℝ) :
    A * Real.sqrt ((1 + jCn m (β * -y)) / (B + jCn m (β * -y))) =
      A * Real.sqrt ((1 + jCn m (β * y)) / (B + jCn m (β * y))) := by
  simp [mul_neg]

/-- **Solution XXIII** (`\ref{4.13}`–`\ref{4.14}`):
`ϕ(y) = A * √((1 - dn(β y, m)) / (B + dn(β y, m)))` for `0 ≤ m ≤ 1`, `1 < B`, `A ≠ 0`, valid on
`{y : ℝ | 0 < 1 - dn(β y, m)}` (repairing `[B^2 - (1 - m)]` in `\ref{4.14}`). -/
theorem fle_zeroA_sol23 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hA : A ≠ 0)
    (hB : 1 < B)
    (hc₁ : (1 + B) * c₁ * A ^ 4 = -(3 * (B - 1) * (B ^ 2 - (1 - m)) * β ^ 2 / 4))
    (hc₂ : (1 + B) * c₂ * A ^ 2 = (B * (2 * B - m) - 2 * (1 - m)) * β ^ 2)
    (hc₃ : (1 + B) * c₃ = -(((4 + m) * B + (4 - 5 * m)) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 - jDn m (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 - jDn m (β * y)) / (B + jDn m (β * y)))) := by
  have hB1 : 1 + B ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 - jDn m (β * y)}) (A := A) (β := β) (a := 1) (b := -1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jDn hm0) (hasDerivAt_jDn_deriv hm0)
    (fun y hy ↦ by simpa [sub_eq_add_neg] using hy)
    (fun y _ ↦ by
      have hd := jDn_pos_of_mem_Icc hm0 hm1 (β * y)
      linarith) ?_
  · have h_eq :
        (fun y ↦ A * Real.sqrt ((1 - jDn m (β * y)) / (B + jDn m (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + -1 * jDn m (β * y)) / (B + 1 * jDn m (β * y)))) := by
      ext y
      ring_nf
    rwa [h_eq]
  · intro y _
    dsimp only
    rw [jDn_deriv_sq hm0 (β * y)]
    set d := jDn m (β * y)
    have hpoly :
        (1 + B) * (β ^ 2 * (-1 * B - 1 * 1) *
          (2 * (1 + -1 * d) * (B + 1 * d) * (((2 - m) - 2 * d ^ 2) * d) -
            (-1 * B - 1 * 1 + 4 * 1 * (1 + -1 * d)) *
              ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
          4 * (c₁ * A ^ 4 * (1 + -1 * d) ^ 4 + c₂ * A ^ 2 * (1 + -1 * d) ^ 3 * (B + 1 * d) +
            c₃ * (1 + -1 * d) ^ 2 * (B + 1 * d) ^ 2)) =
        -4 * (1 - d) ^ 4 *
          ((1 + B) * c₁ * A ^ 4 + 3 * (B - 1) * (B ^ 2 - (1 - m)) * β ^ 2 / 4) -
        4 * (1 - d) ^ 3 * (B + d) *
          ((1 + B) * c₂ * A ^ 2 - (B * (2 * B - m) - 2 * (1 - m)) * β ^ 2) -
        4 * (1 - d) ^ 2 * (B + d) ^ 2 *
          ((1 + B) * c₃ + ((4 + m) * B + (4 - 5 * m)) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 - d) ^ 4 * hc₁ - 4 * (1 - d) ^ 3 * (B + d) * hc₂ -
        4 * (1 - d) ^ 2 * (B + d) ^ 2 * hc₃))

/-- Parity of **Solution XXIII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol23_neg (m A B β y : ℝ) :
    A * Real.sqrt ((1 - jDn m (β * -y)) / (B + jDn m (β * -y))) =
      A * Real.sqrt ((1 - jDn m (β * y)) / (B + jDn m (β * y))) := by
  simp [mul_neg]

/-- **Solution XXIV** (`\ref{4.15}`–`\ref{4.16}`):
`ϕ(y) = A * √((1 - cn(β y, m)) / (B + cn(β y, m)))` for `0 ≤ m`, `1 < B`, `A ≠ 0`, valid on
`{y : ℝ | 0 < 1 - cn(β y, m)}`. -/
theorem fle_zeroA_sol24 {m A B β c₁ c₂ c₃ : ℝ} (hm : 0 ≤ m) (hA : A ≠ 0) (hB : 1 < B)
    (hc₁ : (1 + B) * c₁ * A ^ 4 = -(3 * (B - 1) * (m * B ^ 2 + (1 - m)) * β ^ 2 / 4))
    (hc₂ : (1 + B) * c₂ * A ^ 2 = (B * (2 * m * B - 1) + 2 * (1 - m)) * β ^ 2)
    (hc₃ : (1 + B) * c₃ = -(((4 * m + 1) * B - (5 - 4 * m)) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 - jCn m (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 - jCn m (β * y)) / (B + jCn m (β * y)))) := by
  have hB1 : 1 + B ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 - jCn m (β * y)}) (A := A) (β := β) (a := 1) (b := -1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jCn m) (hasDerivAt_jCn_deriv hm)
    (fun y hy ↦ by simpa [sub_eq_add_neg] using hy)
    (fun y _ ↦ by
      have hc := (abs_le.mp (abs_jCn_le_one m (β * y))).1
      linarith) ?_
  · have h_eq :
        (fun y ↦ A * Real.sqrt ((1 - jCn m (β * y)) / (B + jCn m (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + -1 * jCn m (β * y)) / (B + 1 * jCn m (β * y)))) := by
      ext y
      ring_nf
    rwa [h_eq]
  · intro y _
    dsimp only
    rw [jCn_deriv_sq hm (β * y)]
    set c := jCn m (β * y)
    have hpoly :
        (1 + B) * (β ^ 2 * (-1 * B - 1 * 1) *
          (2 * (1 + -1 * c) * (B + 1 * c) * (-((1 - 2 * m) + 2 * m * c ^ 2) * c) -
            (-1 * B - 1 * 1 + 4 * 1 * (1 + -1 * c)) *
              ((1 - c ^ 2) * ((1 - m) + m * c ^ 2))) -
          4 * (c₁ * A ^ 4 * (1 + -1 * c) ^ 4 + c₂ * A ^ 2 * (1 + -1 * c) ^ 3 * (B + 1 * c) +
            c₃ * (1 + -1 * c) ^ 2 * (B + 1 * c) ^ 2)) =
        -4 * (1 - c) ^ 4 *
          ((1 + B) * c₁ * A ^ 4 + 3 * (B - 1) * (m * B ^ 2 + (1 - m)) * β ^ 2 / 4) -
        4 * (1 - c) ^ 3 * (B + c) *
          ((1 + B) * c₂ * A ^ 2 - (B * (2 * m * B - 1) + 2 * (1 - m)) * β ^ 2) -
        4 * (1 - c) ^ 2 * (B + c) ^ 2 *
          ((1 + B) * c₃ + ((4 * m + 1) * B - (5 - 4 * m)) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 - c) ^ 4 * hc₁ - 4 * (1 - c) ^ 3 * (B + c) * hc₂ -
        4 * (1 - c) ^ 2 * (B + c) ^ 2 * hc₃))

/-- Parity of **Solution XXIV**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol24_neg (m A B β y : ℝ) :
    A * Real.sqrt ((1 - jCn m (β * -y)) / (B + jCn m (β * -y))) =
      A * Real.sqrt ((1 - jCn m (β * y)) / (B + jCn m (β * y))) := by
  simp [mul_neg]

/-- **Solution XXV** (`\ref{4.17}`–`\ref{4.18}`):
`ϕ(y) = A * √((1 + sn(β y, m)) / (B + sn(β y, m)))` for `0 ≤ m`, `1 < B`, `A ≠ 0`, valid on
`{y : ℝ | 0 < 1 + sn(β y, m)}`. -/
theorem fle_zeroA_sol25 {m A B β c₁ c₂ c₃ : ℝ} (hm : 0 ≤ m) (hA : A ≠ 0) (hB : 1 < B)
    (hc₁ : (B - 1) * c₁ * A ^ 4 = -(3 * (1 + B) * (1 - m * B ^ 2) * β ^ 2 / 4))
    (hc₂ : (B - 1) * c₂ * A ^ 2 = -((m * B * (2 * B + 1) - (B + 2)) * β ^ 2))
    (hc₃ : (B - 1) * c₃ = ((5 * m - 1) * B - (5 - m)) * β ^ 2 / 4) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 + jSn m (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 + jSn m (β * y)) / (B + jSn m (β * y)))) := by
  have hB1 : B - 1 ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 + jSn m (β * y)}) (A := A) (β := β) (a := 1) (b := 1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jSn m) (hasDerivAt_jSn_deriv hm)
    (fun y hy ↦ by simpa using hy)
    (fun y _ ↦ by
      have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).1
      linarith) ?_
  · convert hOn using 2
    simp
  · intro y _
    dsimp only
    rw [jSn_deriv_sq hm (β * y)]
    set s := jSn m (β * y)
    have hpoly :
        (B - 1) * (β ^ 2 * (1 * B - 1 * 1) *
          (2 * (1 + 1 * s) * (B + 1 * s) * (-((1 + m) - 2 * m * s ^ 2) * s) -
            (1 * B - 1 * 1 + 4 * 1 * (1 + 1 * s)) *
              ((1 - s ^ 2) * (1 - m * s ^ 2))) -
          4 * (c₁ * A ^ 4 * (1 + 1 * s) ^ 4 + c₂ * A ^ 2 * (1 + 1 * s) ^ 3 * (B + 1 * s) +
            c₃ * (1 + 1 * s) ^ 2 * (B + 1 * s) ^ 2)) =
        -4 * (1 + s) ^ 4 * ((B - 1) * c₁ * A ^ 4 + 3 * (1 + B) * (1 - m * B ^ 2) * β ^ 2 / 4) -
        4 * (1 + s) ^ 3 * (B + s) *
          ((B - 1) * c₂ * A ^ 2 + (m * B * (2 * B + 1) - (B + 2)) * β ^ 2) -
        4 * (1 + s) ^ 2 * (B + s) ^ 2 *
          ((B - 1) * c₃ - ((5 * m - 1) * B - (5 - m)) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 + s) ^ 4 * hc₁ - 4 * (1 + s) ^ 3 * (B + s) * hc₂ -
        4 * (1 + s) ^ 2 * (B + s) ^ 2 * hc₃))

/-- Reflection symmetry of **Solution XXV**: `ϕ(-y)` exchanges `+sn` with `-sn`. -/
theorem fle_zeroA_sol25_neg (m A B β y : ℝ) :
    A * Real.sqrt ((1 + jSn m (β * -y)) / (B + jSn m (β * -y))) =
      A * Real.sqrt ((1 - jSn m (β * y)) / (B - jSn m (β * y))) := by
  simp [mul_neg, sub_eq_add_neg]

/-- **Solution XXVI** (`\ref{4.19}`–`\ref{4.20}`):
`ϕ(y) = A * √((1 - sn(β y, m)) / (B + sn(β y, m)))` for `0 ≤ m`, `1 < B`, `A ≠ 0`, valid on
`{y : ℝ | 0 < 1 - sn(β y, m)}`. -/
theorem fle_zeroA_sol26 {m A B β c₁ c₂ c₃ : ℝ} (hm : 0 ≤ m) (hA : A ≠ 0) (hB : 1 < B)
    (hc₁ : (1 + B) * c₁ * A ^ 4 = -(3 * (B - 1) * (1 - m * B ^ 2) * β ^ 2 / 4))
    (hc₂ : (1 + B) * c₂ * A ^ 2 = -((2 * m * B ^ 2 + B * (1 - m) - 2) * β ^ 2))
    (hc₃ : (1 + B) * c₃ = ((5 * m - 1) * B + (5 - m)) * β ^ 2 / 4) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | 0 < 1 - jSn m (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 - jSn m (β * y)) / (B + jSn m (β * y)))) := by
  have hB1 : 1 + B ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | 0 < 1 - jSn m (β * y)}) (A := A) (β := β) (a := 1) (b := -1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jSn m) (hasDerivAt_jSn_deriv hm)
    (fun y hy ↦ by simpa [sub_eq_add_neg] using hy)
    (fun y _ ↦ by
      have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).1
      linarith) ?_
  · have h_eq :
        (fun y ↦ A * Real.sqrt ((1 - jSn m (β * y)) / (B + jSn m (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + -1 * jSn m (β * y)) / (B + 1 * jSn m (β * y)))) := by
      ext y
      ring_nf
    rwa [h_eq]
  · intro y _
    dsimp only
    rw [jSn_deriv_sq hm (β * y)]
    set s := jSn m (β * y)
    have hpoly :
        (1 + B) * (β ^ 2 * (-1 * B - 1 * 1) *
          (2 * (1 + -1 * s) * (B + 1 * s) * (-((1 + m) - 2 * m * s ^ 2) * s) -
            (-1 * B - 1 * 1 + 4 * 1 * (1 + -1 * s)) *
              ((1 - s ^ 2) * (1 - m * s ^ 2))) -
          4 * (c₁ * A ^ 4 * (1 + -1 * s) ^ 4 + c₂ * A ^ 2 * (1 + -1 * s) ^ 3 * (B + 1 * s) +
            c₃ * (1 + -1 * s) ^ 2 * (B + 1 * s) ^ 2)) =
        -4 * (1 - s) ^ 4 * ((1 + B) * c₁ * A ^ 4 + 3 * (B - 1) * (1 - m * B ^ 2) * β ^ 2 / 4) -
        4 * (1 - s) ^ 3 * (B + s) *
          ((1 + B) * c₂ * A ^ 2 + (2 * m * B ^ 2 + B * (1 - m) - 2) * β ^ 2) -
        4 * (1 - s) ^ 2 * (B + s) ^ 2 *
          ((1 + B) * c₃ - ((5 * m - 1) * B + (5 - m)) * β ^ 2 / 4) := by ring
    exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 - s) ^ 4 * hc₁ - 4 * (1 - s) ^ 3 * (B + s) * hc₂ -
        4 * (1 - s) ^ 2 * (B + s) ^ 2 * hc₃))

/-- Reflection symmetry of **Solution XXVI**: `ϕ(-y)` exchanges `-sn` with `+sn`. -/
theorem fle_zeroA_sol26_neg (m A B β y : ℝ) :
    A * Real.sqrt ((1 - jSn m (β * -y)) / (B + jSn m (β * -y))) =
      A * Real.sqrt ((1 + jSn m (β * y)) / (B - jSn m (β * y))) := by
  simp [mul_neg, sub_eq_add_neg]

/-- **Solution XXVII** (`\ref{4.21}`–`\ref{4.22}`):
`ϕ(y) = A * √((dn(β y, m) + √(1 - m)) / (B + dn(β y, m)))` for `0 ≤ m < 1`, `1 < B`,
`A ≠ 0`. -/
theorem fle_zeroA_sol27 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hA : A ≠ 0)
    (hB : 1 < B)
    (hc₁ : (B - Real.sqrt (1 - m)) * c₁ * A ^ 4 =
      -(3 * (B + Real.sqrt (1 - m)) * (B ^ 2 - 1) * β ^ 2 / 4))
    (hc₂ : (B - Real.sqrt (1 - m)) * c₂ * A ^ 2 =
      -((m * B - 2 * (B ^ 2 - 1) * Real.sqrt (1 - m)) * β ^ 2))
    (hc₃ : (B - Real.sqrt (1 - m)) * c₃ =
      ((5 * m - 4) * B + (4 + m) * Real.sqrt (1 - m)) * β ^ 2 / 4) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((jDn m (β * y) + Real.sqrt (1 - m)) /
        (B + jDn m (β * y)))) := by
  have h1m : 0 < 1 - m := by linarith
  have hsr2 : Real.sqrt (1 - m) ^ 2 = 1 - m := Real.sq_sqrt h1m.le
  have hsr_le : Real.sqrt (1 - m) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hBsr : B - Real.sqrt (1 - m) ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := Set.univ) (A := A) (β := β) (a := Real.sqrt (1 - m)) (b := 1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jDn hm0) (hasDerivAt_jDn_deriv hm0)
    (fun y _ ↦ by
      have hd := jDn_pos_of_mem_Icc hm0 hm1.le (β * y)
      have hs := Real.sqrt_pos.mpr h1m
      linarith)
    (fun y _ ↦ by
      have hd := jDn_pos_of_mem_Icc hm0 hm1.le (β * y)
      linarith) ?_
  · rcases (isPhi6ZeroAODESolutionOn_def _ _ _ _ _).mp hOn with ⟨ϕ', ϕ'', h1, h2, h3⟩
    have h_eq :
        (fun y ↦ A * Real.sqrt ((jDn m (β * y) + Real.sqrt (1 - m)) /
          (B + jDn m (β * y)))) =
        (fun y ↦ A * Real.sqrt ((Real.sqrt (1 - m) + 1 * jDn m (β * y)) /
          (B + 1 * jDn m (β * y)))) := by
      ext y
      simp [add_comm]
    rw [h_eq]
    exact ⟨ϕ', ϕ'', fun y ↦ h1 y trivial, fun y ↦ h2 y trivial, fun y ↦ h3 y trivial⟩
  · intro y _
    dsimp only
    rw [jDn_deriv_sq hm0 (β * y)]
    set d := jDn m (β * y)
    set r := Real.sqrt (1 - m)
    have hpoly :
        (B - r) * (β ^ 2 * (1 * B - r * 1) *
          (2 * (r + 1 * d) * (B + 1 * d) * (((2 - m) - 2 * d ^ 2) * d) -
            (1 * B - r * 1 + 4 * 1 * (r + 1 * d)) *
              ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
          4 * (c₁ * A ^ 4 * (r + 1 * d) ^ 4 + c₂ * A ^ 2 * (r + 1 * d) ^ 3 * (B + 1 * d) +
            c₃ * (r + 1 * d) ^ 2 * (B + 1 * d) ^ 2)) =
        -4 * (r + d) ^ 4 * ((B - r) * c₁ * A ^ 4 + 3 * (B + r) * (B ^ 2 - 1) * β ^ 2 / 4) -
        4 * (r + d) ^ 3 * (B + d) *
          ((B - r) * c₂ * A ^ 2 + (m * B - 2 * (B ^ 2 - 1) * r) * β ^ 2) -
        4 * (r + d) ^ 2 * (B + d) ^ 2 *
          ((B - r) * c₃ - ((5 * m - 4) * B + (4 + m) * r) * β ^ 2 / 4) := by
      have hm_eq : m = 1 - r ^ 2 := by linarith [hsr2]
      calc
        (B - r) * (β ^ 2 * (1 * B - r * 1) *
            (2 * (r + 1 * d) * (B + 1 * d) * (((2 - m) - 2 * d ^ 2) * d) -
              (1 * B - r * 1 + 4 * 1 * (r + 1 * d)) *
                ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
            4 * (c₁ * A ^ 4 * (r + 1 * d) ^ 4 + c₂ * A ^ 2 * (r + 1 * d) ^ 3 * (B + 1 * d) +
              c₃ * (r + 1 * d) ^ 2 * (B + 1 * d) ^ 2)) =
          (B - r) * (β ^ 2 * (B - r) *
            (2 * (r + d) * (B + d) * ((2 - (1 - r ^ 2) - 2 * d ^ 2) * d) -
              (B - r + 4 * (r + d)) * ((1 - d ^ 2) * (d ^ 2 - r ^ 2))) -
            4 * (c₁ * A ^ 4 * (r + d) ^ 4 + c₂ * A ^ 2 * (r + d) ^ 3 * (B + d) +
              c₃ * (r + d) ^ 2 * (B + d) ^ 2)) := by
            rw [hsr2, hm_eq]
            ring
        _ = -4 * (r + d) ^ 4 * ((B - r) * c₁ * A ^ 4 + 3 * (B + r) * (B ^ 2 - 1) * β ^ 2 / 4) -
            4 * (r + d) ^ 3 * (B + d) *
              ((B - r) * c₂ * A ^ 2 + ((1 - r ^ 2) * B - 2 * (B ^ 2 - 1) * r) * β ^ 2) -
            4 * (r + d) ^ 2 * (B + d) ^ 2 *
              ((B - r) * c₃ - ((5 * (1 - r ^ 2) - 4) * B + (4 + (1 - r ^ 2)) * r) * β ^ 2 / 4) := by
            ring
        _ = -4 * (r + d) ^ 4 * ((B - r) * c₁ * A ^ 4 + 3 * (B + r) * (B ^ 2 - 1) * β ^ 2 / 4) -
            4 * (r + d) ^ 3 * (B + d) *
              ((B - r) * c₂ * A ^ 2 + (m * B - 2 * (B ^ 2 - 1) * r) * β ^ 2) -
            4 * (r + d) ^ 2 * (B + d) ^ 2 *
              ((B - r) * c₃ - ((5 * m - 4) * B + (4 + m) * r) * β ^ 2 / 4) := by
            rw [← hm_eq]
    exact sub_eq_zero.mp (mul_left_cancel₀ hBsr (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (r + d) ^ 4 * hc₁ - 4 * (r + d) ^ 3 * (B + d) * hc₂ -
        4 * (r + d) ^ 2 * (B + d) ^ 2 * hc₃))

/-- Parity of **Solution XXVII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol27_neg (m A B β y : ℝ) :
    A * Real.sqrt ((jDn m (β * -y) + Real.sqrt (1 - m)) / (B + jDn m (β * -y))) =
      A * Real.sqrt ((jDn m (β * y) + Real.sqrt (1 - m)) / (B + jDn m (β * y))) := by
  simp [mul_neg]

/-- **Solution XXVIII** (`\ref{4.23}`–`\ref{4.24}`):
`ϕ(y) = A * √((dn(β y, m) - √(1 - m)) / (B + dn(β y, m)))` for `0 ≤ m ≤ 1`, `1 < B`, `A ≠ 0`,
valid on `{y : ℝ | √(1 - m) < dn(β y, m)}`. -/
theorem fle_zeroA_sol28 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hA : A ≠ 0)
    (hB : 1 < B)
    (hc₁ : (B + Real.sqrt (1 - m)) * c₁ * A ^ 4 =
      -(3 * (B - Real.sqrt (1 - m)) * (B ^ 2 - 1) * β ^ 2 / 4))
    (hc₂ : (B + Real.sqrt (1 - m)) * c₂ * A ^ 2 =
      -((2 * (B ^ 2 - 1) * Real.sqrt (1 - m) + m * B) * β ^ 2))
    (hc₃ : (B + Real.sqrt (1 - m)) * c₃ =
      ((5 * m - 4) * B - (4 + m) * Real.sqrt (1 - m)) * β ^ 2 / 4) :
    IsPhi6ZeroAODESolutionOn {y : ℝ | Real.sqrt (1 - m) < jDn m (β * y)} c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((jDn m (β * y) - Real.sqrt (1 - m)) /
        (B + jDn m (β * y)))) := by
  have hsr2 : Real.sqrt (1 - m) ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  have hsr_nn : 0 ≤ Real.sqrt (1 - m) := Real.sqrt_nonneg _
  have hBsr : B + Real.sqrt (1 - m) ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := {y : ℝ | Real.sqrt (1 - m) < jDn m (β * y)})
    (A := A) (β := β) (a := -Real.sqrt (1 - m)) (b := 1) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jDn hm0) (hasDerivAt_jDn_deriv hm0)
    (fun y hy ↦ by
      change Real.sqrt (1 - m) < jDn m (β * y) at hy
      linarith)
    (fun y _ ↦ by
      have hd := jDn_pos_of_mem_Icc hm0 hm1 (β * y)
      linarith) ?_
  · have h_eq :
        (fun y ↦ A * Real.sqrt ((jDn m (β * y) - Real.sqrt (1 - m)) /
          (B + jDn m (β * y)))) =
        (fun y ↦ A * Real.sqrt ((-Real.sqrt (1 - m) + 1 * jDn m (β * y)) /
          (B + 1 * jDn m (β * y)))) := by
      ext y
      simp [sub_eq_add_neg, add_comm]
    rwa [h_eq]
  · intro y _
    dsimp only
    rw [jDn_deriv_sq hm0 (β * y)]
    set d := jDn m (β * y)
    set r := Real.sqrt (1 - m)
    have hpoly :
        (B + r) * (β ^ 2 * (1 * B - -r * 1) *
          (2 * (-r + 1 * d) * (B + 1 * d) * (((2 - m) - 2 * d ^ 2) * d) -
            (1 * B - -r * 1 + 4 * 1 * (-r + 1 * d)) *
              ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
          4 * (c₁ * A ^ 4 * (-r + 1 * d) ^ 4 + c₂ * A ^ 2 * (-r + 1 * d) ^ 3 * (B + 1 * d) +
            c₃ * (-r + 1 * d) ^ 2 * (B + 1 * d) ^ 2)) =
        -4 * (d - r) ^ 4 * ((B + r) * c₁ * A ^ 4 + 3 * (B - r) * (B ^ 2 - 1) * β ^ 2 / 4) -
        4 * (d - r) ^ 3 * (B + d) *
          ((B + r) * c₂ * A ^ 2 + (2 * (B ^ 2 - 1) * r + m * B) * β ^ 2) -
        4 * (d - r) ^ 2 * (B + d) ^ 2 *
          ((B + r) * c₃ - ((5 * m - 4) * B - (4 + m) * r) * β ^ 2 / 4) := by
      have hm_eq : m = 1 - r ^ 2 := by linarith [hsr2]
      calc
        (B + r) * (β ^ 2 * (1 * B - -r * 1) *
            (2 * (-r + 1 * d) * (B + 1 * d) * (((2 - m) - 2 * d ^ 2) * d) -
              (1 * B - -r * 1 + 4 * 1 * (-r + 1 * d)) *
                ((1 - d ^ 2) * (d ^ 2 - (1 - m)))) -
            4 * (c₁ * A ^ 4 * (-r + 1 * d) ^ 4 + c₂ * A ^ 2 * (-r + 1 * d) ^ 3 * (B + 1 * d) +
              c₃ * (-r + 1 * d) ^ 2 * (B + 1 * d) ^ 2)) =
          (B + r) * (β ^ 2 * (B + r) *
            (2 * (d - r) * (B + d) * ((2 - (1 - r ^ 2) - 2 * d ^ 2) * d) -
              (B + r + 4 * (d - r)) * ((1 - d ^ 2) * (d ^ 2 - r ^ 2))) -
            4 * (c₁ * A ^ 4 * (d - r) ^ 4 + c₂ * A ^ 2 * (d - r) ^ 3 * (B + d) +
              c₃ * (d - r) ^ 2 * (B + d) ^ 2)) := by
            rw [hsr2, hm_eq]
            ring
        _ = -4 * (d - r) ^ 4 * ((B + r) * c₁ * A ^ 4 + 3 * (B - r) * (B ^ 2 - 1) * β ^ 2 / 4) -
            4 * (d - r) ^ 3 * (B + d) *
              ((B + r) * c₂ * A ^ 2 + (2 * (B ^ 2 - 1) * r + (1 - r ^ 2) * B) * β ^ 2) -
            4 * (d - r) ^ 2 * (B + d) ^ 2 *
              ((B + r) * c₃ - ((5 * (1 - r ^ 2) - 4) * B - (4 + (1 - r ^ 2)) * r) * β ^ 2 / 4) := by
            ring
        _ = -4 * (d - r) ^ 4 * ((B + r) * c₁ * A ^ 4 + 3 * (B - r) * (B ^ 2 - 1) * β ^ 2 / 4) -
            4 * (d - r) ^ 3 * (B + d) *
              ((B + r) * c₂ * A ^ 2 + (2 * (B ^ 2 - 1) * r + m * B) * β ^ 2) -
            4 * (d - r) ^ 2 * (B + d) ^ 2 *
              ((B + r) * c₃ - ((5 * m - 4) * B - (4 + m) * r) * β ^ 2 / 4) := by
            rw [← hm_eq]
    exact sub_eq_zero.mp (mul_left_cancel₀ hBsr (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (d - r) ^ 4 * hc₁ - 4 * (d - r) ^ 3 * (B + d) * hc₂ -
        4 * (d - r) ^ 2 * (B + d) ^ 2 * hc₃))

/-- Parity of **Solution XXVIII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol28_neg (m A B β y : ℝ) :
    A * Real.sqrt ((jDn m (β * -y) - Real.sqrt (1 - m)) / (B + jDn m (β * -y))) =
      A * Real.sqrt ((jDn m (β * y) - Real.sqrt (1 - m)) / (B + jDn m (β * y))) := by
  simp [mul_neg]

/-- **Solution XXIX** (`\ref{4.25}`–`\ref{4.26}`):
`ϕ(y) = A * √((1 + √m sn(β y, m)) / (B + sn(β y, m)))` for `0 ≤ m < 1`, `1 < B`, `√m B < 1`,
`A ≠ 0` (repairing `(1 - √m B) c_3 A^4` → `(1 - √m B) c_1 A^4` in `\ref{4.26}`). -/
theorem fle_zeroA_sol29 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hA : A ≠ 0)
    (hB : 1 < B) (hBm : Real.sqrt m * B < 1)
    (hc₁ : (1 - Real.sqrt m * B) * c₁ * A ^ 4 =
      -(3 * (Real.sqrt m * B + 1) * (B ^ 2 - 1) * β ^ 2 / 4))
    (hc₂ : (1 - Real.sqrt m * B) * c₂ * A ^ 2 =
      (2 * Real.sqrt m * (B ^ 2 - 1) + (1 - m) * B) * β ^ 2)
    (hc₃ : (1 - Real.sqrt m * B) * c₃ =
      -(((5 - m) * Real.sqrt m * B - (5 * m - 1)) * β ^ 2 / 4)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 + Real.sqrt m * jSn m (β * y)) /
        (B + jSn m (β * y)))) := by
  have hsm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hsm_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hsm_lt : Real.sqrt m < 1 := by
    calc
      Real.sqrt m < Real.sqrt 1 := Real.sqrt_lt_sqrt hm0 hm1
      _ = 1 := Real.sqrt_one
  have hBm0 : 1 - Real.sqrt m * B ≠ 0 := by linarith
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := Set.univ) (A := A) (β := β) (a := 1) (b := Real.sqrt m) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jSn m) (hasDerivAt_jSn_deriv hm0)
    (fun y _ ↦ by
      have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).1
      nlinarith)
    (fun y _ ↦ by
      have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).1
      linarith) ?_
  · rcases (isPhi6ZeroAODESolutionOn_def _ _ _ _ _).mp hOn with ⟨ϕ', ϕ'', h1, h2, h3⟩
    have h_eq :
        (fun y ↦ A * Real.sqrt ((1 + Real.sqrt m * jSn m (β * y)) /
          (B + jSn m (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + Real.sqrt m * jSn m (β * y)) /
          (B + 1 * jSn m (β * y)))) := by
      ext y
      simp
    rw [h_eq]
    exact ⟨ϕ', ϕ'', fun y ↦ h1 y trivial, fun y ↦ h2 y trivial, fun y ↦ h3 y trivial⟩
  · intro y _
    dsimp only
    rw [jSn_deriv_sq hm0 (β * y)]
    set s := jSn m (β * y)
    set k := Real.sqrt m
    have hpoly :
        (1 - k * B) * (β ^ 2 * (k * B - 1 * 1) *
          (2 * (1 + k * s) * (B + 1 * s) * (-((1 + m) - 2 * m * s ^ 2) * s) -
            (k * B - 1 * 1 + 4 * 1 * (1 + k * s)) *
              ((1 - s ^ 2) * (1 - m * s ^ 2))) -
          4 * (c₁ * A ^ 4 * (1 + k * s) ^ 4 + c₂ * A ^ 2 * (1 + k * s) ^ 3 * (B + 1 * s) +
            c₃ * (1 + k * s) ^ 2 * (B + 1 * s) ^ 2)) =
        -4 * (1 + k * s) ^ 4 *
          ((1 - k * B) * c₁ * A ^ 4 + 3 * (k * B + 1) * (B ^ 2 - 1) * β ^ 2 / 4) -
        4 * (1 + k * s) ^ 3 * (B + s) *
          ((1 - k * B) * c₂ * A ^ 2 - (2 * k * (B ^ 2 - 1) + (1 - m) * B) * β ^ 2) -
        4 * (1 + k * s) ^ 2 * (B + s) ^ 2 *
          ((1 - k * B) * c₃ + ((5 - m) * k * B - (5 * m - 1)) * β ^ 2 / 4) := by
      calc
        (1 - k * B) * (β ^ 2 * (k * B - 1 * 1) *
            (2 * (1 + k * s) * (B + 1 * s) * (-((1 + m) - 2 * m * s ^ 2) * s) -
              (k * B - 1 * 1 + 4 * 1 * (1 + k * s)) *
                ((1 - s ^ 2) * (1 - m * s ^ 2))) -
            4 * (c₁ * A ^ 4 * (1 + k * s) ^ 4 + c₂ * A ^ 2 * (1 + k * s) ^ 3 * (B + 1 * s) +
              c₃ * (1 + k * s) ^ 2 * (B + 1 * s) ^ 2)) =
          (1 - k * B) * (β ^ 2 * (k * B - 1) *
            (2 * (1 + k * s) * (B + s) * (-((1 + k ^ 2) - 2 * k ^ 2 * s ^ 2) * s) -
              (k * B - 1 + 4 * (1 + k * s)) * ((1 - s ^ 2) * (1 - k ^ 2 * s ^ 2))) -
            4 * (c₁ * A ^ 4 * (1 + k * s) ^ 4 + c₂ * A ^ 2 * (1 + k * s) ^ 3 * (B + s) +
              c₃ * (1 + k * s) ^ 2 * (B + s) ^ 2)) := by
            rw [← hsm2]
            ring
        _ = -4 * (1 + k * s) ^ 4 *
              ((1 - k * B) * c₁ * A ^ 4 + 3 * (k * B + 1) * (B ^ 2 - 1) * β ^ 2 / 4) -
            4 * (1 + k * s) ^ 3 * (B + s) *
              ((1 - k * B) * c₂ * A ^ 2 - (2 * k * (B ^ 2 - 1) + (1 - k ^ 2) * B) * β ^ 2) -
            4 * (1 + k * s) ^ 2 * (B + s) ^ 2 *
              ((1 - k * B) * c₃ + ((5 - k ^ 2) * k * B - (5 * k ^ 2 - 1)) * β ^ 2 / 4) := by
            ring
        _ = -4 * (1 + k * s) ^ 4 *
              ((1 - k * B) * c₁ * A ^ 4 + 3 * (k * B + 1) * (B ^ 2 - 1) * β ^ 2 / 4) -
            4 * (1 + k * s) ^ 3 * (B + s) *
              ((1 - k * B) * c₂ * A ^ 2 - (2 * k * (B ^ 2 - 1) + (1 - m) * B) * β ^ 2) -
            4 * (1 + k * s) ^ 2 * (B + s) ^ 2 *
              ((1 - k * B) * c₃ + ((5 - m) * k * B - (5 * m - 1)) * β ^ 2 / 4) := by
            rw [hsm2]
    exact sub_eq_zero.mp (mul_left_cancel₀ hBm0 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 + k * s) ^ 4 * hc₁ - 4 * (1 + k * s) ^ 3 * (B + s) * hc₂ -
        4 * (1 + k * s) ^ 2 * (B + s) ^ 2 * hc₃))

/-- Reflection symmetry of **Solution XXIX**: `ϕ(-y)` exchanges `+√m sn` with `-√m sn`. -/
theorem fle_zeroA_sol29_neg (m A B β y : ℝ) :
    A * Real.sqrt ((1 + Real.sqrt m * jSn m (β * -y)) / (B + jSn m (β * -y))) =
      A * Real.sqrt ((1 - Real.sqrt m * jSn m (β * y)) / (B - jSn m (β * y))) := by
  simp [mul_neg, sub_eq_add_neg]

/-- **Solution XXX** (`\ref{4.27}`–`\ref{4.28}`):
`ϕ(y) = A * √((1 - √m sn(β y, m)) / (B + sn(β y, m)))` for `0 ≤ m < 1`, `1 < B`, `A ≠ 0`. -/
theorem fle_zeroA_sol30 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hA : A ≠ 0)
    (hB : 1 < B)
    (hc₁ : (Real.sqrt m * B + 1) * c₁ * A ^ 4 =
      -(3 * (1 - Real.sqrt m * B) * (B ^ 2 - 1) * β ^ 2 / 4))
    (hc₂ : (Real.sqrt m * B + 1) * c₂ * A ^ 2 =
      -((2 * Real.sqrt m * (B ^ 2 - 1) - (1 - m) * B) * β ^ 2))
    (hc₃ : (Real.sqrt m * B + 1) * c₃ =
      ((5 - m) * Real.sqrt m * B + (5 * m - 1)) * β ^ 2 / 4) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * Real.sqrt ((1 - Real.sqrt m * jSn m (β * y)) /
        (B + jSn m (β * y)))) := by
  have hsm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
  have hsm_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hsm_lt : Real.sqrt m < 1 := by
    calc
      Real.sqrt m < Real.sqrt 1 := Real.sqrt_lt_sqrt hm0 hm1
      _ = 1 := Real.sqrt_one
  have hBm0 : Real.sqrt m * B + 1 ≠ 0 := by positivity
  have hOn := isPhi6ZeroAODESolutionOn_of_linearFrac
    (S := Set.univ) (A := A) (β := β) (a := 1) (b := -Real.sqrt m) (c := B) (d := 1)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hA (hasDerivAt_jSn m) (hasDerivAt_jSn_deriv hm0)
    (fun y _ ↦ by
      have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).2
      nlinarith)
    (fun y _ ↦ by
      have hs := (abs_le.mp (abs_jSn_le_one m (β * y))).1
      linarith) ?_
  · rcases (isPhi6ZeroAODESolutionOn_def _ _ _ _ _).mp hOn with ⟨ϕ', ϕ'', h1, h2, h3⟩
    have h_eq :
        (fun y ↦ A * Real.sqrt ((1 - Real.sqrt m * jSn m (β * y)) /
          (B + jSn m (β * y)))) =
        (fun y ↦ A * Real.sqrt ((1 + -Real.sqrt m * jSn m (β * y)) /
          (B + 1 * jSn m (β * y)))) := by
      ext y
      simp [sub_eq_add_neg]
    rw [h_eq]
    exact ⟨ϕ', ϕ'', fun y ↦ h1 y trivial, fun y ↦ h2 y trivial, fun y ↦ h3 y trivial⟩
  · intro y _
    dsimp only
    rw [jSn_deriv_sq hm0 (β * y)]
    set s := jSn m (β * y)
    set k := Real.sqrt m
    have hpoly :
        (k * B + 1) * (β ^ 2 * (-k * B - 1 * 1) *
          (2 * (1 + -k * s) * (B + 1 * s) * (-((1 + m) - 2 * m * s ^ 2) * s) -
            (-k * B - 1 * 1 + 4 * 1 * (1 + -k * s)) *
              ((1 - s ^ 2) * (1 - m * s ^ 2))) -
          4 * (c₁ * A ^ 4 * (1 + -k * s) ^ 4 + c₂ * A ^ 2 * (1 + -k * s) ^ 3 * (B + 1 * s) +
            c₃ * (1 + -k * s) ^ 2 * (B + 1 * s) ^ 2)) =
        -4 * (1 - k * s) ^ 4 *
          ((k * B + 1) * c₁ * A ^ 4 + 3 * (1 - k * B) * (B ^ 2 - 1) * β ^ 2 / 4) -
        4 * (1 - k * s) ^ 3 * (B + s) *
          ((k * B + 1) * c₂ * A ^ 2 + (2 * k * (B ^ 2 - 1) - (1 - m) * B) * β ^ 2) -
        4 * (1 - k * s) ^ 2 * (B + s) ^ 2 *
          ((k * B + 1) * c₃ - ((5 - m) * k * B + (5 * m - 1)) * β ^ 2 / 4) := by
      calc
        (k * B + 1) * (β ^ 2 * (-k * B - 1 * 1) *
            (2 * (1 + -k * s) * (B + 1 * s) * (-((1 + m) - 2 * m * s ^ 2) * s) -
              (-k * B - 1 * 1 + 4 * 1 * (1 + -k * s)) *
                ((1 - s ^ 2) * (1 - m * s ^ 2))) -
            4 * (c₁ * A ^ 4 * (1 + -k * s) ^ 4 + c₂ * A ^ 2 * (1 + -k * s) ^ 3 * (B + 1 * s) +
              c₃ * (1 + -k * s) ^ 2 * (B + 1 * s) ^ 2)) =
          (k * B + 1) * (β ^ 2 * (-k * B - 1) *
            (2 * (1 - k * s) * (B + s) * (-((1 + k ^ 2) - 2 * k ^ 2 * s ^ 2) * s) -
              (-k * B - 1 + 4 * (1 - k * s)) * ((1 - s ^ 2) * (1 - k ^ 2 * s ^ 2))) -
            4 * (c₁ * A ^ 4 * (1 - k * s) ^ 4 + c₂ * A ^ 2 * (1 - k * s) ^ 3 * (B + s) +
              c₃ * (1 - k * s) ^ 2 * (B + s) ^ 2)) := by
            rw [← hsm2]
            ring
        _ = -4 * (1 - k * s) ^ 4 *
              ((k * B + 1) * c₁ * A ^ 4 + 3 * (1 - k * B) * (B ^ 2 - 1) * β ^ 2 / 4) -
            4 * (1 - k * s) ^ 3 * (B + s) *
              ((k * B + 1) * c₂ * A ^ 2 + (2 * k * (B ^ 2 - 1) - (1 - k ^ 2) * B) * β ^ 2) -
            4 * (1 - k * s) ^ 2 * (B + s) ^ 2 *
              ((k * B + 1) * c₃ - ((5 - k ^ 2) * k * B + (5 * k ^ 2 - 1)) * β ^ 2 / 4) := by
            ring
        _ = -4 * (1 - k * s) ^ 4 *
              ((k * B + 1) * c₁ * A ^ 4 + 3 * (1 - k * B) * (B ^ 2 - 1) * β ^ 2 / 4) -
            4 * (1 - k * s) ^ 3 * (B + s) *
              ((k * B + 1) * c₂ * A ^ 2 + (2 * k * (B ^ 2 - 1) - (1 - m) * B) * β ^ 2) -
            4 * (1 - k * s) ^ 2 * (B + s) ^ 2 *
              ((k * B + 1) * c₃ - ((5 - m) * k * B + (5 * m - 1)) * β ^ 2 / 4) := by
            rw [hsm2]
    exact sub_eq_zero.mp (mul_left_cancel₀ hBm0 (by
      rw [mul_zero, hpoly]
      linear_combination
        -4 * (1 - k * s) ^ 4 * hc₁ - 4 * (1 - k * s) ^ 3 * (B + s) * hc₂ -
        4 * (1 - k * s) ^ 2 * (B + s) ^ 2 * hc₃))

/-- Reflection symmetry of **Solution XXX**: `ϕ(-y)` exchanges `-√m sn` with `+√m sn`. -/
theorem fle_zeroA_sol30_neg (m A B β y : ℝ) :
    A * Real.sqrt ((1 - Real.sqrt m * jSn m (β * -y)) / (B + jSn m (β * -y))) =
      A * Real.sqrt ((1 + Real.sqrt m * jSn m (β * y)) / (B - jSn m (β * y))) := by
  simp [mul_neg, sub_eq_add_neg]

/-! ### Solutions XXXI–XXXIV (Elliptic Kink and Pulse Ratios) -/

/-- **Solution XXXI** (`\ref{4.29}`–`\ref{4.30}`):
`ϕ(y) = A * sn(β y, m) / √(1 + B cn^2(β y, m))` for `0 ≤ m ≤ 1`, `0 < B`
(repairing `(B + 1) c_1 A^4 = -3 B [(1 - m) B - m] β^2` in `\ref{4.30}`). -/
theorem fle_zeroA_sol31 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hB : 0 < B)
    (hc₁ : (B + 1) * c₁ * A ^ 4 = -(3 * B * ((1 - m) * B - m) * β ^ 2))
    (hc₂ : (B + 1) * c₂ * A ^ 2 = -(2 * ((2 * B - m) - (1 - m) * B ^ 2) * β ^ 2))
    (hc₃ : (B + 1) * c₃ = ((2 - m) * B - (1 + m)) * β ^ 2) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * jSn m (β * y) / Real.sqrt (1 + B * jCn m (β * y) ^ 2)) := by
  have hB1 : B + 1 ≠ 0 := by linarith
  have hQ_pos : ∀ y : ℝ, 0 < 1 + B * jCn m (β * y) ^ 2 := fun y ↦ by
    have : 0 ≤ B * jCn m (β * y) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
    linarith
  rcases hasDerivAt_jScale (hasDerivAt_jSn m) (hasDerivAt_jSn_deriv hm0) β with ⟨hs', hs''⟩
  rcases hasDerivAt_one_add_mul_jCn_sq hm0 B β with ⟨hQ', hQ''⟩
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos
    (N := fun y ↦ jSn m (β * y))
    (N' := fun y ↦ β * (jCn m (β * y) * jDn m (β * y)))
    (N'' := fun y ↦ β ^ 2 * (-((1 + m) - 2 * m * jSn m (β * y) ^ 2) * jSn m (β * y)))
    (Q := fun y ↦ 1 + B * jCn m (β * y) ^ 2)
    (Q' := fun y ↦ -2 * B * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y))
    (Q'' := fun y ↦ -2 * B * β ^ 2 * (jCn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
      jSn m (β * y) ^ 2 * jDn m (β * y) ^ 2 - m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2))
    hs' hs'' hQ' hQ'' ?_
  intro y
  set s := jSn m (β * y)
  set c := jCn m (β * y)
  set d := jDn m (β * y)
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith [jSn_sq_add_jCn_sq m (β * y)]
  have hd2 : d ^ 2 = 1 - m * s ^ 2 := by linarith [jDn_sq_add_mul_jSn_sq hm0 (β * y)]
  have hpoly :
      (B + 1) * ((4 * (β ^ 2 * (-((1 + m) - 2 * m * s ^ 2) * s)) * (1 + B * c ^ 2) ^ 2 -
        4 * (β * (c * d)) * (-2 * B * β * s * c * d) * (1 + B * c ^ 2) -
        2 * s * (-2 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2)) *
          (1 + B * c ^ 2) +
        3 * s * (-2 * B * β * s * c * d) ^ 2) -
        4 * s * (c₁ * A ^ 4 * s ^ 4 + c₂ * A ^ 2 * s ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2)) =
      -4 * s ^ 5 * ((B + 1) * c₁ * A ^ 4 + 3 * B * ((1 - m) * B - m) * β ^ 2) -
      4 * s ^ 3 * (1 + B * (1 - s ^ 2)) *
        ((B + 1) * c₂ * A ^ 2 + 2 * ((2 * B - m) - (1 - m) * B ^ 2) * β ^ 2) -
      4 * s * (1 + B * (1 - s ^ 2)) ^ 2 *
        ((B + 1) * c₃ - ((2 - m) * B - (1 + m)) * β ^ 2) := by
    calc
      (B + 1) * ((4 * (β ^ 2 * (-((1 + m) - 2 * m * s ^ 2) * s)) * (1 + B * c ^ 2) ^ 2 -
          4 * (β * (c * d)) * (-2 * B * β * s * c * d) * (1 + B * c ^ 2) -
          2 * s * (-2 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2)) *
            (1 + B * c ^ 2) +
          3 * s * (-2 * B * β * s * c * d) ^ 2) -
          4 * s * (c₁ * A ^ 4 * s ^ 4 + c₂ * A ^ 2 * s ^ 2 * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) =
        (B + 1) * ((-4 * β ^ 2 * (1 + m - 2 * m * s ^ 2) * s * (1 + B * c ^ 2) ^ 2 +
          8 * B * β ^ 2 * s * c ^ 2 * d ^ 2 * (1 + B * c ^ 2) +
          4 * B * β ^ 2 * s * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2) *
            (1 + B * c ^ 2) +
          12 * B ^ 2 * β ^ 2 * s ^ 3 * c ^ 2 * d ^ 2) -
          4 * s * (c₁ * A ^ 4 * s ^ 4 + c₂ * A ^ 2 * s ^ 2 * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) := by ring
      _ = (B + 1) * ((-4 * β ^ 2 * (1 + m - 2 * m * s ^ 2) * s * (1 + B * (1 - s ^ 2)) ^ 2 +
          8 * B * β ^ 2 * s * (1 - s ^ 2) * (1 - m * s ^ 2) * (1 + B * (1 - s ^ 2)) +
          4 * B * β ^ 2 * s *
            ((1 - s ^ 2) * (1 - m * s ^ 2) - s ^ 2 * (1 - m * s ^ 2) - m * s ^ 2 * (1 - s ^ 2)) *
            (1 + B * (1 - s ^ 2)) +
          12 * B ^ 2 * β ^ 2 * s ^ 3 * (1 - s ^ 2) * (1 - m * s ^ 2)) -
          4 * s * (c₁ * A ^ 4 * s ^ 4 + c₂ * A ^ 2 * s ^ 2 * (1 + B * (1 - s ^ 2)) +
            c₃ * (1 + B * (1 - s ^ 2)) ^ 2)) := by rw [hc2, hd2]
      _ = -4 * s ^ 5 * ((B + 1) * c₁ * A ^ 4 + 3 * B * ((1 - m) * B - m) * β ^ 2) -
          4 * s ^ 3 * (1 + B * (1 - s ^ 2)) *
            ((B + 1) * c₂ * A ^ 2 + 2 * ((2 * B - m) - (1 - m) * B ^ 2) * β ^ 2) -
          4 * s * (1 + B * (1 - s ^ 2)) ^ 2 *
            ((B + 1) * c₃ - ((2 - m) * B - (1 + m)) * β ^ 2) := by ring
  exact sub_eq_zero.mp (mul_left_cancel₀ hB1 (by
    rw [mul_zero, hpoly]
    linear_combination
      -4 * s ^ 5 * hc₁ - 4 * s ^ 3 * (1 + B * (1 - s ^ 2)) * hc₂ -
      4 * s * (1 + B * (1 - s ^ 2)) ^ 2 * hc₃))

/-- Parity of **Solution XXXI**: `ϕ(-y) = -ϕ(y)` (odd periodic elliptic kink). -/
theorem fle_zeroA_sol31_neg (m A B β y : ℝ) :
    A * jSn m (β * -y) / Real.sqrt (1 + B * jCn m (β * -y) ^ 2) =
      -(A * jSn m (β * y) / Real.sqrt (1 + B * jCn m (β * y) ^ 2)) := by
  simp [mul_neg, neg_div]

private lemma jSn_sq_and_jDn_sq {m : ℝ} (hm0 : 0 ≤ m) (u : ℝ) :
    jSn m u ^ 2 = 1 - jCn m u ^ 2 ∧ jDn m u ^ 2 = (1 - m) + m * jCn m u ^ 2 := by
  have h1 := jSn_sq_add_jCn_sq m u
  have h2 := jDn_sq_add_mul_jSn_sq hm0 u
  exact ⟨by linarith, by linear_combination h2 - m * h1⟩

/-- **Solution XXXII** (`\ref{4.31}`–`\ref{4.32}`):
`ϕ(y) = A * cn(β y, m) / √(1 + B cn^2(β y, m))` for `0 ≤ m`, `0 < B`. -/
theorem fle_zeroA_sol32 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hB : 0 < B)
    (hc₁ : c₁ * A ^ 4 = -(3 * B * (B + 1) * ((1 - m) * B - m) * β ^ 2))
    (hc₂ : c₂ * A ^ 2 = -(2 * (m + 2 * B * (2 * m - 1) - 3 * (1 - m) * B ^ 2) * β ^ 2))
    (hc₃ : c₃ = (2 * m - 1 - 3 * B * (1 - m)) * β ^ 2) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * jCn m (β * y) / Real.sqrt (1 + B * jCn m (β * y) ^ 2)) := by
  have hQ_pos : ∀ y : ℝ, 0 < 1 + B * jCn m (β * y) ^ 2 := fun y ↦ by
    have : 0 ≤ B * jCn m (β * y) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
    linarith
  rcases hasDerivAt_jScale (hasDerivAt_jCn m) (hasDerivAt_jCn_deriv hm0) β with ⟨hc', hc''⟩
  rcases hasDerivAt_one_add_mul_jCn_sq hm0 B β with ⟨hQ', hQ''⟩
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos
    (N := fun y ↦ jCn m (β * y))
    (N' := fun y ↦ β * (-jSn m (β * y) * jDn m (β * y)))
    (N'' := fun y ↦ β ^ 2 * (-((1 - 2 * m) + 2 * m * jCn m (β * y) ^ 2) * jCn m (β * y)))
    (Q := fun y ↦ 1 + B * jCn m (β * y) ^ 2)
    (Q' := fun y ↦ -2 * B * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y))
    (Q'' := fun y ↦ -2 * B * β ^ 2 * (jCn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
      jSn m (β * y) ^ 2 * jDn m (β * y) ^ 2 - m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2))
    hc' hc'' hQ' hQ'' ?_
  intro y
  rcases jSn_sq_and_jDn_sq hm0 (β * y) with ⟨hs2, hd2⟩
  set s := jSn m (β * y)
  set c := jCn m (β * y)
  set d := jDn m (β * y)
  have hpoly :
      (4 * (β ^ 2 * (-((1 - 2 * m) + 2 * m * c ^ 2) * c)) * (1 + B * c ^ 2) ^ 2 -
        4 * (β * (-s * d)) * (-2 * B * β * s * c * d) * (1 + B * c ^ 2) -
        2 * c * (-2 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2)) *
          (1 + B * c ^ 2) +
        3 * c * (-2 * B * β * s * c * d) ^ 2) -
      4 * c * (c₁ * A ^ 4 * c ^ 4 + c₂ * A ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
        c₃ * (1 + B * c ^ 2) ^ 2) =
      -4 * c ^ 5 * (c₁ * A ^ 4 + 3 * B * (B + 1) * ((1 - m) * B - m) * β ^ 2) -
      4 * c ^ 3 * (1 + B * c ^ 2) *
        (c₂ * A ^ 2 + 2 * (m + 2 * B * (2 * m - 1) - 3 * (1 - m) * B ^ 2) * β ^ 2) -
      4 * c * (1 + B * c ^ 2) ^ 2 * (c₃ - (2 * m - 1 - 3 * B * (1 - m)) * β ^ 2) := by
    calc
      (4 * (β ^ 2 * (-((1 - 2 * m) + 2 * m * c ^ 2) * c)) * (1 + B * c ^ 2) ^ 2 -
          4 * (β * (-s * d)) * (-2 * B * β * s * c * d) * (1 + B * c ^ 2) -
          2 * c * (-2 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2)) *
            (1 + B * c ^ 2) +
          3 * c * (-2 * B * β * s * c * d) ^ 2) -
        4 * c * (c₁ * A ^ 4 * c ^ 4 + c₂ * A ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2) =
        (-4 * β ^ 2 * (1 - 2 * m + 2 * m * c ^ 2) * c * (1 + B * c ^ 2) ^ 2 -
          8 * B * β ^ 2 * c * s ^ 2 * d ^ 2 * (1 + B * c ^ 2) +
          4 * B * β ^ 2 * c * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2) *
            (1 + B * c ^ 2) +
          12 * B ^ 2 * β ^ 2 * c ^ 3 * s ^ 2 * d ^ 2) -
        4 * c * (c₁ * A ^ 4 * c ^ 4 + c₂ * A ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2) := by ring
      _ = (-4 * β ^ 2 * (1 - 2 * m + 2 * m * c ^ 2) * c * (1 + B * c ^ 2) ^ 2 -
          8 * B * β ^ 2 * c * (1 - c ^ 2) * ((1 - m) + m * c ^ 2) * (1 + B * c ^ 2) +
          4 * B * β ^ 2 * c *
            (c ^ 2 * ((1 - m) + m * c ^ 2) - (1 - c ^ 2) * ((1 - m) + m * c ^ 2) -
              m * (1 - c ^ 2) * c ^ 2) * (1 + B * c ^ 2) +
          12 * B ^ 2 * β ^ 2 * c ^ 3 * (1 - c ^ 2) * ((1 - m) + m * c ^ 2)) -
        4 * c * (c₁ * A ^ 4 * c ^ 4 + c₂ * A ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2) := by rw [hs2, hd2]
      _ = -4 * c ^ 5 * (c₁ * A ^ 4 + 3 * B * (B + 1) * ((1 - m) * B - m) * β ^ 2) -
          4 * c ^ 3 * (1 + B * c ^ 2) *
            (c₂ * A ^ 2 + 2 * (m + 2 * B * (2 * m - 1) - 3 * (1 - m) * B ^ 2) * β ^ 2) -
          4 * c * (1 + B * c ^ 2) ^ 2 * (c₃ - (2 * m - 1 - 3 * B * (1 - m)) * β ^ 2) := by ring
  exact sub_eq_zero.mp (by
    rw [hpoly]
    linear_combination
      -4 * c ^ 5 * hc₁ - 4 * c ^ 3 * (1 + B * c ^ 2) * hc₂ - 4 * c * (1 + B * c ^ 2) ^ 2 * hc₃)

/-- Parity of **Solution XXXII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol32_neg (m A B β y : ℝ) :
    A * jCn m (β * -y) / Real.sqrt (1 + B * jCn m (β * -y) ^ 2) =
      A * jCn m (β * y) / Real.sqrt (1 + B * jCn m (β * y) ^ 2) := by
  simp [mul_neg]

/-- **Solution XXXIII** (`\ref{4.33}`–`\ref{4.34}`):
`ϕ(y) = A * dn(β y, m) / √(1 + B cn^2(β y, m))` for `0 ≤ m ≤ 1`, `0 < B`, `(1 - m) B ≠ m`
(repairing `[(1 - m) B - m] c_1 A^4 = -3 B (B + 1) β^2` in `\ref{4.34}`). -/
theorem fle_zeroA_sol33 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hB : 0 < B)
    (hBm : (1 - m) * B - m ≠ 0)
    (hc₁ : ((1 - m) * B - m) * c₁ * A ^ 4 = -(3 * B * (B + 1) * β ^ 2))
    (hc₂ : ((1 - m) * B - m) * c₂ * A ^ 2 = 2 * (m + 2 * B + (1 - m) * B ^ 2) * β ^ 2)
    (hc₃ : ((1 - m) * B - m) * c₃ = -((m * (2 - m) + (1 - m ^ 2) * B) * β ^ 2)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃
      (fun y ↦ A * jDn m (β * y) / Real.sqrt (1 + B * jCn m (β * y) ^ 2)) := by
  have hQ_pos : ∀ y : ℝ, 0 < 1 + B * jCn m (β * y) ^ 2 := fun y ↦ by
    have : 0 ≤ B * jCn m (β * y) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
    linarith
  rcases hasDerivAt_jScale (hasDerivAt_jDn hm0) (hasDerivAt_jDn_deriv hm0) β with ⟨hd', hd''⟩
  rcases hasDerivAt_one_add_mul_jCn_sq hm0 B β with ⟨hQ', hQ''⟩
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos
    (N := fun y ↦ jDn m (β * y))
    (N' := fun y ↦ β * (-m * jSn m (β * y) * jCn m (β * y)))
    (N'' := fun y ↦ β ^ 2 * (((2 - m) - 2 * jDn m (β * y) ^ 2) * jDn m (β * y)))
    (Q := fun y ↦ 1 + B * jCn m (β * y) ^ 2)
    (Q' := fun y ↦ -2 * B * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y))
    (Q'' := fun y ↦ -2 * B * β ^ 2 * (jCn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
      jSn m (β * y) ^ 2 * jDn m (β * y) ^ 2 - m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2))
    hd' hd'' hQ' hQ'' ?_
  intro y
  rcases jSn_sq_and_jDn_sq hm0 (β * y) with ⟨hs2, hd2⟩
  set s := jSn m (β * y)
  set c := jCn m (β * y)
  set d := jDn m (β * y)
  have hpoly :
      ((1 - m) * B - m) * ((4 * (β ^ 2 * (((2 - m) - 2 * d ^ 2) * d)) * (1 + B * c ^ 2) ^ 2 -
        4 * (β * (-m * s * c)) * (-2 * B * β * s * c * d) * (1 + B * c ^ 2) -
        2 * d * (-2 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2)) *
          (1 + B * c ^ 2) +
        3 * d * (-2 * B * β * s * c * d) ^ 2) -
        4 * d * (c₁ * A ^ 4 * d ^ 4 + c₂ * A ^ 2 * d ^ 2 * (1 + B * c ^ 2) +
          c₃ * (1 + B * c ^ 2) ^ 2)) =
      -4 * d ^ 5 * (((1 - m) * B - m) * c₁ * A ^ 4 + 3 * B * (B + 1) * β ^ 2) -
      4 * d ^ 3 * (1 + B * c ^ 2) *
        (((1 - m) * B - m) * c₂ * A ^ 2 - 2 * (m + 2 * B + (1 - m) * B ^ 2) * β ^ 2) -
      4 * d * (1 + B * c ^ 2) ^ 2 *
        (((1 - m) * B - m) * c₃ + (m * (2 - m) + (1 - m ^ 2) * B) * β ^ 2) := by
    calc
      ((1 - m) * B - m) * ((4 * (β ^ 2 * (((2 - m) - 2 * d ^ 2) * d)) * (1 + B * c ^ 2) ^ 2 -
          4 * (β * (-m * s * c)) * (-2 * B * β * s * c * d) * (1 + B * c ^ 2) -
          2 * d * (-2 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2)) *
            (1 + B * c ^ 2) +
          3 * d * (-2 * B * β * s * c * d) ^ 2) -
          4 * d * (c₁ * A ^ 4 * d ^ 4 + c₂ * A ^ 2 * d ^ 2 * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) =
        ((1 - m) * B - m) * ((4 * β ^ 2 * (2 - m - 2 * d ^ 2) * d * (1 + B * c ^ 2) ^ 2 -
          8 * m * B * β ^ 2 * d * s ^ 2 * c ^ 2 * (1 + B * c ^ 2) +
          4 * B * β ^ 2 * d * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2) *
            (1 + B * c ^ 2) +
          12 * B ^ 2 * β ^ 2 * d * d ^ 2 * s ^ 2 * c ^ 2) -
          4 * d * (c₁ * A ^ 4 * (d ^ 2) ^ 2 + c₂ * A ^ 2 * d ^ 2 * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) := by ring
      _ = ((1 - m) * B - m) *
          ((4 * β ^ 2 * (2 - m - 2 * ((1 - m) + m * c ^ 2)) * d * (1 + B * c ^ 2) ^ 2 -
            8 * m * B * β ^ 2 * d * (1 - c ^ 2) * c ^ 2 * (1 + B * c ^ 2) +
            4 * B * β ^ 2 * d *
              (c ^ 2 * ((1 - m) + m * c ^ 2) - (1 - c ^ 2) * ((1 - m) + m * c ^ 2) -
                m * (1 - c ^ 2) * c ^ 2) * (1 + B * c ^ 2) +
            12 * B ^ 2 * β ^ 2 * d * ((1 - m) + m * c ^ 2) * (1 - c ^ 2) * c ^ 2) -
          4 * d * (c₁ * A ^ 4 * ((1 - m) + m * c ^ 2) ^ 2 +
            c₂ * A ^ 2 * ((1 - m) + m * c ^ 2) * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) := by rw [hs2, hd2]
      _ = -4 * d * ((1 - m) + m * c ^ 2) ^ 2 *
            (((1 - m) * B - m) * c₁ * A ^ 4 + 3 * B * (B + 1) * β ^ 2) -
          4 * d * ((1 - m) + m * c ^ 2) * (1 + B * c ^ 2) *
            (((1 - m) * B - m) * c₂ * A ^ 2 - 2 * (m + 2 * B + (1 - m) * B ^ 2) * β ^ 2) -
          4 * d * (1 + B * c ^ 2) ^ 2 *
            (((1 - m) * B - m) * c₃ + (m * (2 - m) + (1 - m ^ 2) * B) * β ^ 2) := by ring
      _ = -4 * d ^ 5 * (((1 - m) * B - m) * c₁ * A ^ 4 + 3 * B * (B + 1) * β ^ 2) -
          4 * d ^ 3 * (1 + B * c ^ 2) *
            (((1 - m) * B - m) * c₂ * A ^ 2 - 2 * (m + 2 * B + (1 - m) * B ^ 2) * β ^ 2) -
          4 * d * (1 + B * c ^ 2) ^ 2 *
            (((1 - m) * B - m) * c₃ + (m * (2 - m) + (1 - m ^ 2) * B) * β ^ 2) := by
            rw [← hd2]
            ring
  exact sub_eq_zero.mp (mul_left_cancel₀ hBm (by
    rw [mul_zero, hpoly]
    linear_combination
      -4 * d ^ 5 * hc₁ - 4 * d ^ 3 * (1 + B * c ^ 2) * hc₂ -
      4 * d * (1 + B * c ^ 2) ^ 2 * hc₃))

/-- Parity of **Solution XXXIII**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol33_neg (m A B β y : ℝ) :
    A * jDn m (β * -y) / Real.sqrt (1 + B * jCn m (β * -y) ^ 2) =
      A * jDn m (β * y) / Real.sqrt (1 + B * jCn m (β * y) ^ 2) := by
  simp [mul_neg]

/-- **Solution XXXIV** (`\ref{4.35}`–`\ref{4.36}`):
`ϕ(y) = A / √(1 + B cn^2(β y, m))` for `0 ≤ m`, `-1 < B < 0`, `A ≠ 0`
(repairing `|B| c_2 A^2` and `|B| c_1 A^4` in `\ref{4.36}`). -/
theorem fle_zeroA_sol34 {m A B β c₁ c₂ c₃ : ℝ} (hm0 : 0 ≤ m) (hA : A ≠ 0)
    (hB1 : -1 < B) (hB2 : B < 0)
    (hc₁ : |B| * c₁ * A ^ 4 = -(3 * (1 - |B|) * (m + (1 - m) * |B|) * β ^ 2))
    (hc₂ : |B| * c₂ * A ^ 2 =
      2 * (3 * m - 2 * (2 * m - 1) * |B| - (1 - m) * |B| ^ 2) * β ^ 2)
    (hc₃ : |B| * c₃ = -((3 * m - (2 * m - 1) * |B|) * β ^ 2)) :
    IsPhi6ZeroAODESolution c₁ c₂ c₃ (fun y ↦ A / Real.sqrt (1 + B * jCn m (β * y) ^ 2)) := by
  rw [← isPhi6ODESolution_zero_iff]
  have habs : |B| = -B := abs_of_neg hB2
  have hB0 : |B| ≠ 0 := by linarith
  have hQ_pos : ∀ y : ℝ, 0 < 1 + B * jCn m (β * y) ^ 2 := fun y ↦ by
    have hc : jCn m (β * y) ^ 2 ≤ 1 := by
      have := abs_jCn_le_one m (β * y)
      nlinarith [abs_nonneg (jCn m (β * y)), sq_abs (jCn m (β * y))]
    nlinarith
  have h_eq : (fun y ↦ A / Real.sqrt (1 + B * jCn m (β * y) ^ 2)) =
      (fun y ↦ A * Real.sqrt (1 / (1 + B * jCn m (β * y) ^ 2))) := by
    ext y
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
  rw [h_eq]
  rcases hasDerivAt_one_add_mul_jCn_sq hm0 B β with ⟨hQ', hQ''⟩
  refine isPhi6ODESolution_of_sqrt_div (c₄ := 0) hA
    (P := fun _ ↦ 1) (P' := fun _ ↦ 0) (P'' := fun _ ↦ 0)
    (Q := fun y ↦ 1 + B * jCn m (β * y) ^ 2)
    (Q' := fun y ↦ -2 * B * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y))
    (Q'' := fun y ↦ -2 * B * β ^ 2 * (jCn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
      jSn m (β * y) ^ 2 * jDn m (β * y) ^ 2 - m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2))
    (fun _ ↦ zero_lt_one) hQ_pos
    (fun _ ↦ hasDerivAt_const _ _) (fun _ ↦ hasDerivAt_const _ _) hQ' hQ'' ?_
  intro y
  rcases jSn_sq_and_jDn_sq hm0 (β * y) with ⟨hs2, hd2⟩
  set s := jSn m (β * y)
  set c := jCn m (β * y)
  set d := jDn m (β * y)
  have hc₁' : -B * c₁ * A ^ 4 = -(3 * (1 + B) * (m - (1 - m) * B) * β ^ 2) := by
    have h := hc₁
    rw [habs] at h
    linear_combination h
  have hc₂' : -B * c₂ * A ^ 2 =
      2 * (3 * m + 2 * (2 * m - 1) * B - (1 - m) * B ^ 2) * β ^ 2 := by
    have h := hc₂
    rw [habs] at h
    linear_combination h
  have hc₃' : -B * c₃ = -((3 * m + (2 * m - 1) * B) * β ^ 2) := by
    have h := hc₃
    rw [habs] at h
    linear_combination h
  have hpoly :
      |B| * (A ^ 4 * (2 * 1 * ((0 * (1 + B * c ^ 2) -
          1 * (-2 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2))) *
          (1 + B * c ^ 2) -
          2 * (-2 * B * β * s * c * d) * (0 * (1 + B * c ^ 2) - 1 * (-2 * B * β * s * c * d))) -
          (0 * (1 + B * c ^ 2) - 1 * (-2 * B * β * s * c * d)) ^ 2) -
        4 * (c₁ * A ^ 8 * 1 ^ 4 + c₂ * A ^ 6 * 1 ^ 3 * (1 + B * c ^ 2) +
          c₃ * A ^ 4 * 1 ^ 2 * (1 + B * c ^ 2) ^ 2 + 0 * (1 + B * c ^ 2) ^ 4)) =
      -4 * A ^ 4 * (-B * c₁ * A ^ 4 + 3 * (1 + B) * (m - (1 - m) * B) * β ^ 2) -
      4 * A ^ 4 * (1 + B * c ^ 2) *
        (-B * c₂ * A ^ 2 - 2 * (3 * m + 2 * (2 * m - 1) * B - (1 - m) * B ^ 2) * β ^ 2) -
      4 * A ^ 4 * (1 + B * c ^ 2) ^ 2 * (-B * c₃ + (3 * m + (2 * m - 1) * B) * β ^ 2) := by
    calc
      |B| * (A ^ 4 * (2 * 1 * ((0 * (1 + B * c ^ 2) -
            1 * (-2 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2))) *
            (1 + B * c ^ 2) -
            2 * (-2 * B * β * s * c * d) * (0 * (1 + B * c ^ 2) - 1 * (-2 * B * β * s * c * d))) -
            (0 * (1 + B * c ^ 2) - 1 * (-2 * B * β * s * c * d)) ^ 2) -
          4 * (c₁ * A ^ 8 * 1 ^ 4 + c₂ * A ^ 6 * 1 ^ 3 * (1 + B * c ^ 2) +
            c₃ * A ^ 4 * 1 ^ 2 * (1 + B * c ^ 2) ^ 2 + 0 * (1 + B * c ^ 2) ^ 4)) =
        (-B) * (A ^ 4 * (4 * B * β ^ 2 * (c ^ 2 * d ^ 2 - s ^ 2 * d ^ 2 - m * s ^ 2 * c ^ 2) *
            (1 + B * c ^ 2) + 12 * B ^ 2 * β ^ 2 * s ^ 2 * c ^ 2 * d ^ 2) -
          4 * A ^ 4 * (c₁ * A ^ 4 + c₂ * A ^ 2 * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) := by
          rw [habs]
          ring
      _ = (-B) * (A ^ 4 * (4 * B * β ^ 2 *
            (c ^ 2 * ((1 - m) + m * c ^ 2) - (1 - c ^ 2) * ((1 - m) + m * c ^ 2) -
              m * (1 - c ^ 2) * c ^ 2) * (1 + B * c ^ 2) +
            12 * B ^ 2 * β ^ 2 * (1 - c ^ 2) * c ^ 2 * ((1 - m) + m * c ^ 2)) -
          4 * A ^ 4 * (c₁ * A ^ 4 + c₂ * A ^ 2 * (1 + B * c ^ 2) +
            c₃ * (1 + B * c ^ 2) ^ 2)) := by rw [hs2, hd2]
      _ = -4 * A ^ 4 * (-B * c₁ * A ^ 4 + 3 * (1 + B) * (m - (1 - m) * B) * β ^ 2) -
          4 * A ^ 4 * (1 + B * c ^ 2) *
            (-B * c₂ * A ^ 2 - 2 * (3 * m + 2 * (2 * m - 1) * B - (1 - m) * B ^ 2) * β ^ 2) -
          4 * A ^ 4 * (1 + B * c ^ 2) ^ 2 * (-B * c₃ + (3 * m + (2 * m - 1) * B) * β ^ 2) := by
          ring
  exact sub_eq_zero.mp (mul_left_cancel₀ hB0 (by
    rw [mul_zero, hpoly]
    linear_combination
      -4 * A ^ 4 * hc₁' - 4 * A ^ 4 * (1 + B * c ^ 2) * hc₂' -
      4 * A ^ 4 * (1 + B * c ^ 2) ^ 2 * hc₃'))

/-- Parity of **Solution XXXIV**: `ϕ(-y) = ϕ(y)`. -/
theorem fle_zeroA_sol34_neg (m A B β y : ℝ) :
    A / Real.sqrt (1 + B * jCn m (β * -y) ^ 2) = A / Real.sqrt (1 + B * jCn m (β * y) ^ 2) := by
  simp [mul_neg]

end Papers.arxiv_2609_29019
