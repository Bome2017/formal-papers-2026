module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00391.TwoTimeSigmaForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Double-Scaling Parameterization and Proposition 4.1

Formalizes the double-scaling parameterization, chain rules, Euler identity, and
Proposition 4.1 from Section 4.1 of Lyu--Lyu (`arXiv:2603.00391v1`) under
`t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)` as `n → ∞` with `s₁ ≠ 0` and `0 < s₂`:

* Scaling definitions (`dsT1`, `dsT2`, `scaledD2`, `scaledH2`, `scaledR2`, `scaledR2Star`,
  `scaledS2`, `scaledr2`, `scaledr2Star`), chain rules (`\eqref{DHnts}`, `\eqref{defxnyn}`,
  `\eqref{RxD}`), and Euler invariance of `H_n(s₁/(2n), s₂/(4n^2))`.
* Proposition 4.1 (`\eqref{dsrHR}`–`\eqref{dsr*HR*-1}`): proof via `\eqref{Rnsol2}`–
  `\eqref{Rn*sol2}` and the Riccati equation `\eqref{rnRD}` that `∂_{s₁} H < 0`,
  `n R_n → -s₁ ∂_{s₁} H = -r`, and `n R_n^* → -2 s₂ ∂_{s₂} H = -r^*`.
* Scaled derivative bridges (`pderiv*_S2_dsScale`, `R2_dsScale_eq`, `R2Star_dsScale_eq`,
  `S2_dsScale_eq`, `T2_dsScale_eq`) shared with `DoubleScalingCoupled` and
  `DoubleScalingSigma`.

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Section 4.1,
lines 670–745 and 859–865): `\eqref{ds}`, Proposition 4.1 (`\eqref{dsrHR}`–`\eqref{Rn*lim}`).

## Formalization Notes

None in Proposition 4.1 (see `DoubleScalingCoupled.lean` and `DoubleScalingSigma.lean` for
the source erratum in Theorem 4.2, eq. `\eqref{RR*limeq1}`).
-/

public section

namespace Papers.arxiv_2603_00391

open Filter Set
open scoped ContDiff Topology
/-! ### Double-scaling parameterization and chain rules -/

/-- Double-scaled parameter `t₁(s₁) := s₁ / (2 n)` (`\eqref{ds}`). -/
@[expose] noncomputable def dsT1 (n : ℕ) (s₁ : ℝ) : ℝ := s₁ / (2 * (n : ℝ))

theorem dsT1_def (n : ℕ) (s₁ : ℝ) : dsT1 n s₁ = s₁ / (2 * (n : ℝ)) := rfl

/-- Double-scaled parameter `t₂(s₂) := s₂ / (4 n^2)` (`\eqref{ds}`). -/
@[expose] noncomputable def dsT2 (n : ℕ) (s₂ : ℝ) : ℝ := s₂ / (4 * (n : ℝ) ^ 2)

theorem dsT2_def (n : ℕ) (s₂ : ℝ) : dsT2 n s₂ = s₂ / (4 * (n : ℝ) ^ 2) := rfl

/-- Double-scaled Hankel determinant `D_n(s₁ / (2 n), s₂ / (4 n^2))` (line 685). -/
@[expose] noncomputable def scaledD2 (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  D2 α (dsT1 n s₁) (dsT2 n s₂) n

theorem scaledD2_def (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) :
    scaledD2 α n s₁ s₂ = D2 α (dsT1 n s₁) (dsT2 n s₂) n := rfl

/-- Double-scaled logarithmic Hankel derivative `φ_n(s₁, s₂) := H_n(s₁ / (2 n), s₂ / (4 n^2))`
(lines 688 and 859). -/
@[expose] noncomputable def scaledH2 (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  H2 α (dsT1 n s₁) (dsT2 n s₂) n

theorem scaledH2_def (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) :
    scaledH2 α n s₁ s₂ = H2 α (dsT1 n s₁) (dsT2 n s₂) n := rfl

/-- Double-scaled auxiliary quantity `x_n(s₁, s₂) := n R_n(s₁ / (2 n), s₂ / (4 n^2))`
(`\eqref{defxnyn}`). -/
@[expose] noncomputable def scaledR2 (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  (n : ℝ) * R2 α (dsT1 n s₁) (dsT2 n s₂) n

theorem scaledR2_def (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) :
    scaledR2 α n s₁ s₂ = (n : ℝ) * R2 α (dsT1 n s₁) (dsT2 n s₂) n := rfl

/-- Double-scaled auxiliary quantity `y_n(s₁, s₂) := n R_n^*(s₁ / (2 n), s₂ / (4 n^2))`
(`\eqref{defxnyn}`). -/
@[expose] noncomputable def scaledR2Star (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  (n : ℝ) * R2Star α (dsT1 n s₁) (dsT2 n s₂) n

theorem scaledR2Star_def (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) :
    scaledR2Star α n s₁ s₂ = (n : ℝ) * R2Star α (dsT1 n s₁) (dsT2 n s₂) n := rfl

/-- Double-scaled sum `x_n + y_n = n S_n(s₁ / (2 n), s₂ / (4 n^2))`. -/
@[expose] noncomputable def scaledS2 (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  scaledR2 α n s₁ s₂ + scaledR2Star α n s₁ s₂

theorem scaledS2_def (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) :
    scaledS2 α n s₁ s₂ = scaledR2 α n s₁ s₂ + scaledR2Star α n s₁ s₂ := rfl

/-- Double-scaled auxiliary quantity `r_n(s₁ / (2 n), s₂ / (4 n^2))`. -/
@[expose] noncomputable def scaledr2 (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  r2 α (dsT1 n s₁) (dsT2 n s₂) n

theorem scaledr2_def (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) :
    scaledr2 α n s₁ s₂ = r2 α (dsT1 n s₁) (dsT2 n s₂) n := rfl

/-- Double-scaled auxiliary quantity `r_n^*(s₁ / (2 n), s₂ / (4 n^2))`. -/
@[expose] noncomputable def scaledr2Star (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) : ℝ :=
  r2Star α (dsT1 n s₁) (dsT2 n s₂) n

theorem scaledr2Star_def (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) :
    scaledr2Star α n s₁ s₂ = r2Star α (dsT1 n s₁) (dsT2 n s₂) n := rfl

theorem dsT1_ne_zero {n : ℕ} (hn : 1 ≤ n) {s₁ : ℝ} (hs₁ : s₁ ≠ 0) : dsT1 n s₁ ≠ 0 :=
  div_ne_zero hs₁ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

theorem dsT2_pos {n : ℕ} (hn : 1 ≤ n) {s₂ : ℝ} (hs₂ : 0 < s₂) : 0 < dsT2 n s₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_pos hs₂ (by positivity)

theorem scaledR2_ne_zero (α : ℝ) {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) : scaledR2 α n s₁ s₂ ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (R2_ne_zero α (dsT1_ne_zero hn hs₁) (dsT2_pos hn hs₂) n)

theorem scaledR2Star_pos (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    0 < scaledR2Star α n s₁ s₂ :=
  mul_pos (Nat.cast_pos.mpr hn) (R2Star_pos α (dsT1 n s₁) (dsT2_pos hn hs₂) n)

theorem scaledS2_eq_n_mul_S2 (α : ℝ) (n : ℕ) (s₁ s₂ : ℝ) :
    scaledS2 α n s₁ s₂ = (n : ℝ) * S2 α (dsT1 n s₁) (dsT2 n s₂) n := by
  rw [scaledS2_def, scaledR2_def, scaledR2Star_def, S2_def]
  ring

theorem contDiffOn_dsScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (dsT1 n (s 0)) (dsT2 n (s 1)))
      (ValidParam 2 (by decide)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi
      ![((2 * (n : ℝ))⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0),
        ((4 * (n : ℝ) ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)]
  have hcomp : (fun s : Fin 2 → ℝ ↦ f (dsT1 n (s 0)) (dsT2 n (s 1))) =
      (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) ∘ L := by
    ext s
    simp [L, dsT1_def, dsT2_def, div_eq_mul_inv, mul_comm]
  rw [hcomp]
  refine hf.comp L.contDiff.contDiffOn fun s hs ↦ ?_
  change 0 < (L s) 1
  simp only [L, ContinuousLinearMap.pi_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (by positivity)) hs

private lemma pderiv1_div_const_eq (f : ℝ → ℝ → ℝ) (c u v : ℝ) :
    pderiv1 (fun a b ↦ f a b / c) u v = pderiv1 f u v / c := by
  simp only [pderiv1_def, deriv_div_const]

private lemma pderiv2_div_const_eq (f : ℝ → ℝ → ℝ) (c u v : ℝ) :
    pderiv2 (fun a b ↦ f a b / c) u v = pderiv2 f u v / c := by
  simp only [pderiv2_def, deriv_div_const]

private lemma pderiv1_const_mul_eq (f : ℝ → ℝ → ℝ) (c u v : ℝ) :
    pderiv1 (fun a b ↦ c * f a b) u v = c * pderiv1 f u v := by
  simp only [pderiv1_def, deriv_const_mul_field]

private lemma pderiv2_const_mul_eq (f : ℝ → ℝ → ℝ) (c u v : ℝ) :
    pderiv2 (fun a b ↦ c * f a b) u v = c * pderiv2 f u v := by
  simp only [pderiv2_def, deriv_const_mul_field]

theorem pderiv1_dsScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv1 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv1 f (dsT1 n s₁) (dsT2 n s₂) / (2 * (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht₂ : 0 < dsT2 n s₂ := dsT2_pos hn hs₂
  have hdf := hasDerivAt_pderiv1_of_contDiffOn hf (dsT1 n s₁) ht₂
  have hlin : HasDerivAt (fun u : ℝ ↦ dsT1 n u) (1 / (2 * (n : ℝ))) s₁ := by
    convert (hasDerivAt_id s₁).div_const (2 * (n : ℝ)) using 1
    funext u; rfl
  have hcomp := hdf.comp s₁ hlin
  have hderiv : deriv (fun u ↦ f (dsT1 n u) (dsT2 n s₂)) s₁ =
      pderiv1 f (dsT1 n s₁) (dsT2 n s₂) * (1 / (2 * (n : ℝ))) := hcomp.deriv
  rw [pderiv1_def, hderiv]
  ring

theorem pderiv2_dsScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv2 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv2 f (dsT1 n s₁) (dsT2 n s₂) / (4 * (n : ℝ) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht₂ : 0 < dsT2 n s₂ := dsT2_pos hn hs₂
  have hdf := hasDerivAt_pderiv2_of_contDiffOn hf (dsT1 n s₁) ht₂
  have hlin : HasDerivAt (fun v : ℝ ↦ dsT2 n v) (1 / (4 * (n : ℝ) ^ 2)) s₂ := by
    convert (hasDerivAt_id s₂).div_const (4 * (n : ℝ) ^ 2) using 1
    funext v; rfl
  have hcomp := hdf.comp s₂ hlin
  have hderiv : deriv (fun v ↦ f (dsT1 n s₁) (dsT2 n v)) s₂ =
      pderiv2 f (dsT1 n s₁) (dsT2 n s₂) * (1 / (4 * (n : ℝ) ^ 2)) := hcomp.deriv
  rw [pderiv2_def, hderiv]
  ring

theorem pderiv11_dsScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv11 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv11 f (dsT1 n s₁) (dsT2 n s₂) / (4 * (n : ℝ) ^ 2) := by
  have hcongr : pderiv11 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv1 (fun u v ↦ pderiv1 f (dsT1 n u) (dsT2 n v) / (2 * (n : ℝ))) s₁ s₂ := by
    rw [pderiv11_def]
    exact pderiv1_congr_validParam s₁ hs₂ fun u v hv ↦ pderiv1_dsScale hf hn u hv
  rw [hcongr, pderiv1_div_const_eq (fun u v ↦ pderiv1 f (dsT1 n u) (dsT2 n v)),
    pderiv1_dsScale (contDiffOn_pderiv1 hf) hn s₁ hs₂, pderiv11_def]
  ring

theorem pderiv12_dsScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv12 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv12 f (dsT1 n s₁) (dsT2 n s₂) / (8 * (n : ℝ) ^ 3) := by
  have hcongr : pderiv12 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv1 (fun u v ↦ pderiv2 f (dsT1 n u) (dsT2 n v) / (4 * (n : ℝ) ^ 2)) s₁ s₂ := by
    rw [pderiv12_def]
    exact pderiv1_congr_validParam s₁ hs₂ fun u v hv ↦ pderiv2_dsScale hf hn u hv
  rw [hcongr, pderiv1_div_const_eq (fun u v ↦ pderiv2 f (dsT1 n u) (dsT2 n v)),
    pderiv1_dsScale (contDiffOn_pderiv2 hf) hn s₁ hs₂, pderiv12_def]
  ring

theorem pderiv21_dsScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv21 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv21 f (dsT1 n s₁) (dsT2 n s₂) / (8 * (n : ℝ) ^ 3) := by
  have hcongr : pderiv21 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv2 (fun u v ↦ pderiv1 f (dsT1 n u) (dsT2 n v) / (2 * (n : ℝ))) s₁ s₂ := by
    rw [pderiv21_def]
    exact pderiv2_congr_validParam s₁ hs₂ fun u v hv ↦ pderiv1_dsScale hf hn u hv
  rw [hcongr, pderiv2_div_const_eq (fun u v ↦ pderiv1 f (dsT1 n u) (dsT2 n v)),
    pderiv2_dsScale (contDiffOn_pderiv1 hf) hn s₁ hs₂, pderiv21_def]
  ring

theorem pderiv22_dsScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv22 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv22 f (dsT1 n s₁) (dsT2 n s₂) / (16 * (n : ℝ) ^ 4) := by
  have hcongr : pderiv22 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      pderiv2 (fun u v ↦ pderiv2 f (dsT1 n u) (dsT2 n v) / (4 * (n : ℝ) ^ 2)) s₁ s₂ := by
    rw [pderiv22_def]
    exact pderiv2_congr_validParam s₁ hs₂ fun u v hv ↦ pderiv2_dsScale hf hn u hv
  rw [hcongr, pderiv2_div_const_eq (fun u v ↦ pderiv2 f (dsT1 n u) (dsT2 n v)),
    pderiv2_dsScale (contDiffOn_pderiv2 hf) hn s₁ hs₂, pderiv22_def]
  ring

theorem pderiv1_dsMulScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv1 f (dsT1 n s₁) (dsT2 n s₂) =
      2 * pderiv1 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := pderiv1_dsScale hf hn s₁ hs₂
  rw [pderiv1_const_mul_eq (fun u v ↦ f (dsT1 n u) (dsT2 n v)), h1]
  field_simp [hn0]

theorem pderiv2_dsMulScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv2 f (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) * pderiv2 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := pderiv2_dsScale hf hn s₁ hs₂
  rw [pderiv2_const_mul_eq (fun u v ↦ f (dsT1 n u) (dsT2 n v)), h2]
  field_simp [hn0]

theorem pderiv11_dsMulScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv11 f (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) * pderiv11 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h11 := pderiv11_dsScale hf hn s₁ hs₂
  have hcongr : pderiv11 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      (n : ℝ) * pderiv11 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
    rw [pderiv11_def, pderiv1_congr_validParam s₁ hs₂ (fun u v _ ↦
      pderiv1_const_mul_eq (fun a b ↦ f (dsT1 n a) (dsT2 n b)) (n : ℝ) u v),
      pderiv1_const_mul_eq (fun a b ↦ pderiv1 (fun c d ↦ f (dsT1 n c) (dsT2 n d)) a b),
      ← pderiv11_def]
  rw [hcongr, h11]
  field_simp [hn0]

theorem pderiv12_dsMulScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv12 f (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 2 * pderiv12 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h12 := pderiv12_dsScale hf hn s₁ hs₂
  have hcongr : pderiv12 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      (n : ℝ) * pderiv12 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
    rw [pderiv12_def, pderiv1_congr_validParam s₁ hs₂ (fun u v _ ↦
      pderiv2_const_mul_eq (fun a b ↦ f (dsT1 n a) (dsT2 n b)) (n : ℝ) u v),
      pderiv1_const_mul_eq (fun a b ↦ pderiv2 (fun c d ↦ f (dsT1 n c) (dsT2 n d)) a b),
      ← pderiv12_def]
  rw [hcongr, h12]
  field_simp [hn0]

theorem pderiv21_dsMulScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv21 f (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 2 * pderiv21 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h21 := pderiv21_dsScale hf hn s₁ hs₂
  have hcongr : pderiv21 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      (n : ℝ) * pderiv21 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
    rw [pderiv21_def, pderiv2_congr_validParam s₁ hs₂ (fun u v _ ↦
      pderiv1_const_mul_eq (fun a b ↦ f (dsT1 n a) (dsT2 n b)) (n : ℝ) u v),
      pderiv2_const_mul_eq (fun a b ↦ pderiv1 (fun c d ↦ f (dsT1 n c) (dsT2 n d)) a b),
      ← pderiv21_def]
  rw [hcongr, h21]
  field_simp [hn0]

theorem pderiv22_dsMulScale {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv22 f (dsT1 n s₁) (dsT2 n s₂) =
      16 * (n : ℝ) ^ 3 * pderiv22 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h22 := pderiv22_dsScale hf hn s₁ hs₂
  have hcongr : pderiv22 (fun u v ↦ (n : ℝ) * f (dsT1 n u) (dsT2 n v)) s₁ s₂ =
      (n : ℝ) * pderiv22 (fun u v ↦ f (dsT1 n u) (dsT2 n v)) s₁ s₂ := by
    rw [pderiv22_def, pderiv2_congr_validParam s₁ hs₂ (fun u v _ ↦
      pderiv2_const_mul_eq (fun a b ↦ f (dsT1 n a) (dsT2 n b)) (n : ℝ) u v),
      pderiv2_const_mul_eq (fun a b ↦ pderiv2 (fun c d ↦ f (dsT1 n c) (dsT2 n d)) a b),
      ← pderiv22_def]
  rw [hcongr, h22]
  field_simp [hn0]

/-- Euler scaling invariance (line 688):
`scaledH2 α n s₁ s₂ = (s₁ ∂_{s₁} + 2 s₂ ∂_{s₂}) log (scaledD2 α n s₁ s₂)`. -/
theorem scaledH2_eq_euler_log_scaledD2 (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ}
    (hs₂ : 0 < s₂) :
    scaledH2 α n s₁ s₂ =
      s₁ * pderiv1 (fun u v ↦ Real.log (scaledD2 α n u v)) s₁ s₂ +
        2 * s₂ * pderiv2 (fun u v ↦ Real.log (scaledD2 α n u v)) s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := pderiv1_dsScale (f := fun u v ↦ Real.log (D2 α u v n))
    (contDiffOn_log_D2 α n) hn s₁ hs₂
  have h2 := pderiv2_dsScale (f := fun u v ↦ Real.log (D2 α u v n))
    (contDiffOn_log_D2 α n) hn s₁ hs₂
  have h1' : pderiv1 (fun u v ↦ Real.log (scaledD2 α n u v)) s₁ s₂ =
      pderiv1 (fun u v ↦ Real.log (D2 α u v n)) (dsT1 n s₁) (dsT2 n s₂) / (2 * (n : ℝ)) := h1
  have h2' : pderiv2 (fun u v ↦ Real.log (scaledD2 α n u v)) s₁ s₂ =
      pderiv2 (fun u v ↦ Real.log (D2 α u v n)) (dsT1 n s₁) (dsT2 n s₂) / (4 * (n : ℝ) ^ 2) := h2
  rw [scaledH2_def, H2_eq, h1', h2', dsT1_def, dsT2_def]
  field_simp [hn0]

/-- Double-scaled derivative `s₁ ∂_{s₁} φ_n = r_n` (lines 703–705). -/
theorem s1_pderiv1_scaledH2 (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    s₁ * pderiv1 (scaledH2 α n) s₁ s₂ = scaledr2 α n s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := pderiv1_dsScale (f := fun u v ↦ H2 α u v n) (contDiffOn_H2 α n) hn s₁ hs₂
  change pderiv1 (scaledH2 α n) s₁ s₂ =
      pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) / (2 * (n : ℝ)) at h1
  have hr := t1_pderiv1_H2 α (dsT1 n s₁) (dsT2_pos hn hs₂) n
  rw [dsT1_def] at hr
  rw [h1, scaledr2_def, dsT1_def]
  field_simp [hn0] at hr ⊢
  linarith

/-- Double-scaled derivative `2 s₂ ∂_{s₂} φ_n = r_n^*` (lines 703–705). -/
theorem two_s2_pderiv2_scaledH2 (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ = scaledr2Star α n s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := pderiv2_dsScale (f := fun u v ↦ H2 α u v n) (contDiffOn_H2 α n) hn s₁ hs₂
  change pderiv2 (scaledH2 α n) s₁ s₂ =
      pderiv2 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) / (4 * (n : ℝ) ^ 2) at h2
  have hr := two_t2_pderiv2_H2 α (dsT1 n s₁) (dsT2_pos hn hs₂) n
  rw [dsT2_def] at hr
  rw [h2, scaledr2Star_def, dsT2_def]
  field_simp [hn0] at hr ⊢
  linarith

/-! ### Proposition 4.1: Connection between `(R, R^*, r, r^*)` and `H` -/

/-- A convergent sequence divided by `n ^ k` (`k ≥ 1`) tends to `0`. -/
theorem tendsto_div_nat_pow_zero {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ k) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    simpa [one_pow, div_pow, zero_pow (Nat.pos_iff_ne_zero.mp hk)] using h1.pow k
  simpa [div_eq_mul_inv] using hf.mul hinv

/-- A constant divided by `n ^ k` (`k ≥ 1`) tends to `0`. -/
theorem tendsto_const_div_nat_pow_zero (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_div_nat_pow_zero tendsto_const_nhds hk

/-- Square of `Real.sign x` is `1` for nonzero `x`. -/
theorem sign_sq_eq_one {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

/-- Sign times absolute value equals `x`. -/
theorem sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma neg_of_sign_eq_neg_one {x : ℝ} (hx : Real.sign x = -1) : x < 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact h
  · simp at hx
  · rw [Real.sign_of_pos h] at hx; norm_num at hx

/-- Finite-`n` formula `\eqref{Rnsol2}` expressing `R_n` purely in terms of `H_n` and its
partial derivatives for `1 ≤ n`, `t₁ ≠ 0`, `0 < t₂`. -/
theorem R2_sol_H2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    let H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₁₁ := pderiv11 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₁₂ := pderiv12 (fun u v ↦ H2 α u v n) t₁ t₂
    let β := beta2 α t₁ t₂ n
    let D := (t₁ * H₁₁ + 2 * t₂ * H₁₂) ^ 2 + 4 * β * H₁ * (H₁ - 1)
    R2 α t₁ t₂ n =
      (-t₁ * (t₁ * H₁₁ + 2 * t₂ * H₁₂) + t₁ * Real.sqrt D) / (2 * β) := by
  dsimp only
  have hsol := R2_sol α ht₁ ht₂ hn
  rw [pderiv1_beta2_eq_H2 α t₁ ht₂ n] at hsol
  have hΔ := Delta2_eq_H2 α t₁ ht₂ n
  set D := (t₁ * pderiv11 (fun u v ↦ H2 α u v n) t₁ t₂ +
      2 * t₂ * pderiv12 (fun u v ↦ H2 α u v n) t₁ t₂) ^ 2 +
    4 * beta2 α t₁ t₂ n * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
      (pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - 1)
  have hD_nonneg : 0 ≤ D := by
    have hnn := Delta2_nonneg α t₁ ht₂ n
    rw [hΔ] at hnn
    exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_ne_zero ht₁)
  have hsq : Real.sign t₁ * Real.sqrt (Delta2 α t₁ t₂ n) = t₁ * Real.sqrt D := by
    rw [hΔ, Real.sqrt_mul (sq_nonneg t₁), Real.sqrt_sq_eq_abs, ← mul_assoc, sign_mul_abs]
  rw [hsol, hsq]
  ring

/-- Finite-`n` formula `\eqref{Rn*sol2}` expressing `R_n^*` purely in terms of `H_n` and its
partial derivatives for `1 ≤ n`, `t₁ ≠ 0`, `0 < t₂`. -/
theorem R2Star_sol_H2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    let H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₂ := pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₁₁ := pderiv11 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₁₂ := pderiv12 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₂₁ := pderiv21 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₂₂ := pderiv22 (fun u v ↦ H2 α u v n) t₁ t₂
    let β := beta2 α t₁ t₂ n
    let D := (t₁ * H₁₁ + 2 * t₂ * H₁₂) ^ 2 + 4 * β * H₁ * (H₁ - 1)
    R2Star α t₁ t₂ n =
      (t₁ * t₂ *
          (2 * H₂ * (2 * H₁ - 1) +
            (t₁ * H₁₁ + 2 * t₂ * H₁₂) * (t₁ * H₂₁ + 2 * t₂ * H₂₂ + H₂) / β)) /
          (t₁ * Real.sqrt D) -
        t₂ / β * (t₁ * H₂₁ + 2 * t₂ * H₂₂ + H₂) := by
  dsimp only
  have hsol := R2Star_sol α ht₁ ht₂ hn
  rw [← two_t2_pderiv2_H2 α t₁ ht₂ n, ← t1_pderiv1_H2 α t₁ ht₂ n,
    pderiv1_beta2_eq_H2 α t₁ ht₂ n, pderiv2_beta2_eq_H2 α t₁ ht₂ n] at hsol
  have hΔ := Delta2_eq_H2 α t₁ ht₂ n
  have hsq : Real.sign t₁ * Real.sqrt (Delta2 α t₁ t₂ n) =
      t₁ * Real.sqrt ((t₁ * pderiv11 (fun u v ↦ H2 α u v n) t₁ t₂ +
          2 * t₂ * pderiv12 (fun u v ↦ H2 α u v n) t₁ t₂) ^ 2 +
        4 * beta2 α t₁ t₂ n * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
          (pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - 1)) := by
    rw [hΔ, Real.sqrt_mul (sq_nonneg t₁), Real.sqrt_sq_eq_abs, ← mul_assoc, sign_mul_abs]
  rw [hsol, hsq]
  have hβ : beta2 α t₁ t₂ n ≠ 0 := beta2_ne_zero α t₁ ht₂ hn
  have hsqD : t₁ * Real.sqrt ((t₁ * pderiv11 (fun u v ↦ H2 α u v n) t₁ t₂ +
        2 * t₂ * pderiv12 (fun u v ↦ H2 α u v n) t₁ t₂) ^ 2 +
      4 * beta2 α t₁ t₂ n * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
        (pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - 1)) ≠ 0 := by
    rw [← hsq]
    exact mul_ne_zero (mt Real.sign_eq_zero_iff.mp ht₁)
      (Real.sqrt_pos.mpr (Delta2_pos α ht₁ ht₂ hn)).ne'
  field_simp [ht₁, hβ, hsqD]

private lemma scaled_beta2_div_n2 (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2 =
      1 + α / (n : ℝ) +
        (s₁ * pderiv1 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ -
          scaledH2 α n s₁ s₂) / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ := beta2_eq_r_sub_H2 α (dsT1 n s₁) (dsT2_pos hn hs₂) n
  change beta2 α (dsT1 n s₁) (dsT2 n s₂) n =
      scaledr2 α n s₁ s₂ + scaledr2Star α n s₁ s₂ - scaledH2 α n s₁ s₂ +
        (n : ℝ) * ((n : ℝ) + α) at hβ
  rw [← s1_pderiv1_scaledH2 α hn s₁ hs₂, ← two_s2_pderiv2_scaledH2 α hn s₁ hs₂] at hβ
  rw [hβ]
  field_simp [hn0]
  ring

private lemma scaled_D_div_n2 (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    let H₁ := pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂)
    let H₁₁ := pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂)
    let H₁₂ := pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂)
    let β := beta2 α (dsT1 n s₁) (dsT2 n s₂) n
    let D := (dsT1 n s₁ * H₁₁ + 2 * dsT2 n s₂ * H₁₂) ^ 2 + 4 * β * H₁ * (H₁ - 1)
    let φ₁ := pderiv1 (scaledH2 α n) s₁ s₂
    let φ₁₁ := pderiv11 (scaledH2 α n) s₁ s₂
    let φ₁₂ := pderiv12 (scaledH2 α n) s₁ s₂
    D / (n : ℝ) ^ 4 =
      16 * (β / (n : ℝ) ^ 2) * φ₁ ^ 2 - 8 * (β / (n : ℝ) ^ 2) * φ₁ / (n : ℝ) +
        4 * (s₁ * φ₁₁ + 2 * s₂ * φ₁₂) ^ 2 / (n : ℝ) ^ 2 := by
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ H2 α (s 0) (s 1) n)
      (ValidParam 2 (by decide)) := contDiffOn_H2 α n
  have h1 := pderiv1_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h11 := pderiv11_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h12 := pderiv12_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  change pderiv1 (scaledH2 α n) s₁ s₂ = _ at h1
  change pderiv11 (scaledH2 α n) s₁ s₂ = _ at h11
  change pderiv12 (scaledH2 α n) s₁ s₂ = _ at h12
  have h1' : pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      2 * (n : ℝ) * pderiv1 (scaledH2 α n) s₁ s₂ := by rw [h1]; field_simp [hn0]
  have h11' : pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) ^ 2 * pderiv11 (scaledH2 α n) s₁ s₂ := by rw [h11]; field_simp [hn0]
  have h12' : pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 3 * pderiv12 (scaledH2 α n) s₁ s₂ := by rw [h12]; field_simp [hn0]
  rw [h1', h11', h12', dsT1_def, dsT2_def]
  field_simp [hn0]
  ring

private lemma tendsto_scaled_sqrt_D (α : ℝ) {s₁ s₂ H H₁ H₂ H₁₁ H₁₂ : ℝ} (hH₁ : H₁ ≠ 0)
    (hs₂ : 0 < s₂)
    (hH : Tendsto (fun n ↦ scaledH2 α n s₁ s₂) atTop (𝓝 H))
    (hd1 : Tendsto (fun n ↦ pderiv1 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁))
    (hd2 : Tendsto (fun n ↦ pderiv2 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂))
    (hd11 : Tendsto (fun n ↦ pderiv11 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₁))
    (hd12 : Tendsto (fun n ↦ pderiv12 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₂)) :
    Tendsto (fun n ↦ beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun n ↦
        Real.sqrt ((dsT1 n s₁ * pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) +
              2 * dsT2 n s₂ * pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂)) ^ 2 +
            4 * beta2 α (dsT1 n s₁) (dsT2 n s₂) n *
              pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) *
              (pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) - 1)) / (n : ℝ) ^ 2)
        atTop (𝓝 (4 * |H₁|)) := by
  have hnum : Tendsto (fun n ↦ s₁ * pderiv1 (scaledH2 α n) s₁ s₂ +
      2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ - scaledH2 α n s₁ s₂) atTop
      (𝓝 (s₁ * H₁ + 2 * s₂ * H₂ - H)) :=
    ((hd1.const_mul s₁).add (hd2.const_mul (2 * s₂))).sub hH
  have hβ_lim : Tendsto (fun n ↦ beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) atTop
      (𝓝 1) := by
    have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_nat_pow_zero α (k := 1) le_rfl)).add
      (tendsto_div_nat_pow_zero hnum (by decide : 1 ≤ 2))
    simp only [pow_one, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (scaled_beta2_div_n2 α hn s₁ hs₂).symm
  refine ⟨hβ_lim, ?_⟩
  have hD_lim : Tendsto (fun n ↦
      ((dsT1 n s₁ * pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) +
            2 * dsT2 n s₂ * pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂)) ^ 2 +
          4 * beta2 α (dsT1 n s₁) (dsT2 n s₂) n *
            pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) *
            (pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) - 1)) / (n : ℝ) ^ 4)
      atTop (𝓝 (16 * H₁ ^ 2)) := by
    have ht1 : Tendsto (fun n ↦ 16 * (beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) *
        pderiv1 (scaledH2 α n) s₁ s₂ ^ 2) atTop (𝓝 (16 * H₁ ^ 2)) := by
      simpa [one_mul, mul_one] using ((hβ_lim.const_mul 16).mul (hd1.pow 2))
    have ht2 : Tendsto (fun n ↦
        8 * (beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) * pderiv1 (scaledH2 α n) s₁ s₂ /
          (n : ℝ)) atTop (𝓝 0) := by
      simpa [pow_one] using tendsto_div_nat_pow_zero ((hβ_lim.const_mul 8).mul hd1) (k := 1) le_rfl
    have ht3 : Tendsto (fun n ↦
        4 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) ^ 2 /
          (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_div_nat_pow_zero
        ((((hd11.const_mul s₁).add (hd12.const_mul (2 * s₂))).pow 2).const_mul 4)
        (by decide : 1 ≤ 2)
    have htot := (ht1.sub ht2).add ht3
    simp only [sub_zero, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (scaled_D_div_n2 α hn s₁ hs₂).symm
  have hsqrt : Tendsto (fun n ↦ Real.sqrt
      (((dsT1 n s₁ * pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) +
            2 * dsT2 n s₂ * pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂)) ^ 2 +
          4 * beta2 α (dsT1 n s₁) (dsT2 n s₂) n *
            pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) *
            (pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) - 1)) / (n : ℝ) ^ 4))
      atTop (𝓝 (Real.sqrt (16 * H₁ ^ 2))) := hD_lim.sqrt
  have hrad_target : Real.sqrt (16 * H₁ ^ 2) = 4 * |H₁| := by
    rw [show 16 * H₁ ^ 2 = (4 * |H₁|) ^ 2 by rw [mul_pow, sq_abs]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hrad_target] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq hn2.le]

/-- **Proposition 4.1 intermediate limit** (`\eqref{Rnlim}`):
`lim_{n → ∞} n R_n(s₁ / (2 n), s₂ / (4 n^2)) = sgn(∂_{s₁} H) · s₁ ∂_{s₁} H`. -/
theorem tendsto_scaledR2_sign (α : ℝ) {s₁ s₂ H H₁ H₂ H₁₁ H₁₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : 0 < s₂)
    (hH₁ : H₁ ≠ 0)
    (hH : Tendsto (fun n ↦ scaledH2 α n s₁ s₂) atTop (𝓝 H))
    (hd1 : Tendsto (fun n ↦ pderiv1 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁))
    (hd2 : Tendsto (fun n ↦ pderiv2 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂))
    (hd11 : Tendsto (fun n ↦ pderiv11 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₁))
    (hd12 : Tendsto (fun n ↦ pderiv12 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₂)) :
    Tendsto (fun n ↦ scaledR2 α n s₁ s₂) atTop (𝓝 (Real.sign H₁ * s₁ * H₁)) := by
  have hprep := tendsto_scaled_sqrt_D α hH₁ hs₂ hH hd1 hd2 hd11 hd12
  have hβ_lim := hprep.1
  have hsq_lim := hprep.2
  have hfirst : Tendsto (fun n ↦
      -(s₁ * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂)) /
        (n : ℝ)) atTop (𝓝 0) := by
    have h0 := tendsto_div_nat_pow_zero
      (((hd11.const_mul s₁).add (hd12.const_mul (2 * s₂))).const_mul s₁).neg
      (k := 1) le_rfl
    convert h0 using 2 with n
    ring
  have hnum_lim : Tendsto (fun n ↦
      -(s₁ * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂)) /
          (n : ℝ) +
        (s₁ / 2) * (Real.sqrt
          ((dsT1 n s₁ * pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) +
              2 * dsT2 n s₂ * pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂)) ^ 2 +
            4 * beta2 α (dsT1 n s₁) (dsT2 n s₂) n *
              pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) *
              (pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) - 1)) / (n : ℝ) ^ 2))
      atTop (𝓝 (2 * s₁ * |H₁|)) := by
    have h := hfirst.add (hsq_lim.const_mul (s₁ / 2))
    simpa [show 0 + s₁ / 2 * (4 * |H₁|) = 2 * s₁ * |H₁| by ring] using h
  have htot := hnum_lim.div (hβ_lim.const_mul 2) (by norm_num)
  have htarget : 2 * s₁ * |H₁| / (2 * (1 : ℝ)) = Real.sign H₁ * s₁ * H₁ := by
    rcases lt_or_gt_of_ne hH₁ with h | h
    · rw [abs_of_neg h, Real.sign_of_neg h]; ring
    · rw [abs_of_pos h, Real.sign_of_pos h]; ring
  rw [htarget] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Pi.div_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : dsT1 n s₁ ≠ 0 := dsT1_ne_zero hn hs₁
  have ht2 : 0 < dsT2 n s₂ := dsT2_pos hn hs₂
  have hsol := R2_sol_H2 α ht1 ht2 hn
  dsimp only at hsol
  have hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ H2 α (s 0) (s 1) n)
      (ValidParam 2 (by decide)) := contDiffOn_H2 α n
  have h1 := pderiv1_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h11 := pderiv11_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h12 := pderiv12_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  change pderiv1 (scaledH2 α n) s₁ s₂ = _ at h1
  change pderiv11 (scaledH2 α n) s₁ s₂ = _ at h11
  change pderiv12 (scaledH2 α n) s₁ s₂ = _ at h12
  have h1' : pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      2 * (n : ℝ) * pderiv1 (scaledH2 α n) s₁ s₂ := by rw [h1]; field_simp [hn0]
  have h11' : pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) ^ 2 * pderiv11 (scaledH2 α n) s₁ s₂ := by rw [h11]; field_simp [hn0]
  have h12' : pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 3 * pderiv12 (scaledH2 α n) s₁ s₂ := by rw [h12]; field_simp [hn0]
  rw [scaledR2_def, hsol, h1', h11', h12', dsT1_def, dsT2_def]
  have hβ : beta2 α (s₁ / (2 * (n : ℝ))) (s₂ / (4 * (n : ℝ) ^ 2)) n ≠ 0 :=
    beta2_ne_zero α _ ht2 hn
  field_simp [hn0, hβ]
  ring

/-- **Proposition 4.1 intermediate limit** (`\eqref{Rn*lim}`):
`lim_{n → ∞} n R_n^*(s₁ / (2 n), s₂ / (4 n^2)) = sgn(∂_{s₁} H) · 2 s₂ ∂_{s₂} H`. -/
theorem tendsto_scaledR2Star_sign (α : ℝ) {s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) (hH₁ : H₁ ≠ 0)
    (hH : Tendsto (fun n ↦ scaledH2 α n s₁ s₂) atTop (𝓝 H))
    (hd1 : Tendsto (fun n ↦ pderiv1 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁))
    (hd2 : Tendsto (fun n ↦ pderiv2 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂))
    (hd11 : Tendsto (fun n ↦ pderiv11 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₁))
    (hd12 : Tendsto (fun n ↦ pderiv12 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₂))
    (hd21 : Tendsto (fun n ↦ pderiv21 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂₁))
    (hd22 : Tendsto (fun n ↦ pderiv22 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂₂)) :
    Tendsto (fun n ↦ scaledR2Star α n s₁ s₂) atTop (𝓝 (Real.sign H₁ * (2 * s₂ * H₂))) := by
  have hprep := tendsto_scaled_sqrt_D α hH₁ hs₂ hH hd1 hd2 hd11 hd12
  have hβ_lim := hprep.1
  have hsq_lim := hprep.2
  have hrem_num : Tendsto (fun n ↦
      -4 * pderiv2 (scaledH2 α n) s₁ s₂ / (n : ℝ) +
        4 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) *
          (s₁ * pderiv21 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ +
            pderiv2 (scaledH2 α n) s₁ s₂) /
          ((beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) * (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have ha : Tendsto (fun n ↦ -4 * pderiv2 (scaledH2 α n) s₁ s₂ / (n : ℝ)) atTop (𝓝 0) := by
      simpa [pow_one] using tendsto_div_nat_pow_zero (hd2.const_mul (-4)) (k := 1) le_rfl
    have hb_top : Tendsto (fun n ↦
        4 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) *
          (s₁ * pderiv21 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ +
            pderiv2 (scaledH2 α n) s₁ s₂) / (beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2))
        atTop (𝓝 (4 * (s₁ * H₁₁ + 2 * s₂ * H₁₂) * (s₁ * H₂₁ + 2 * s₂ * H₂₂ + H₂))) := by
      have h := (((((hd11.const_mul s₁).add (hd12.const_mul (2 * s₂))).const_mul 4).mul
        (((hd21.const_mul s₁).add (hd22.const_mul (2 * s₂))).add hd2)).div hβ_lim one_ne_zero)
      rw [div_one] at h
      exact h
    have hb : Tendsto (fun n ↦
        4 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) *
          (s₁ * pderiv21 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ +
            pderiv2 (scaledH2 α n) s₁ s₂) /
          ((beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa [div_div] using tendsto_div_nat_pow_zero hb_top (by decide : 1 ≤ 2)
    simpa using ha.add hb
  have hmain_num : Tendsto (fun n ↦
      16 * pderiv2 (scaledH2 α n) s₁ s₂ * pderiv1 (scaledH2 α n) s₁ s₂ +
        (-4 * pderiv2 (scaledH2 α n) s₁ s₂ / (n : ℝ) +
          4 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) *
            (s₁ * pderiv21 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ +
              pderiv2 (scaledH2 α n) s₁ s₂) /
            ((beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) * (n : ℝ) ^ 2)))
      atTop (𝓝 (16 * H₂ * H₁)) := by
    simpa using ((hd2.const_mul 16).mul hd1).add hrem_num
  have hterm1 : Tendsto (fun n ↦
      (s₂ / 2) *
        (16 * pderiv2 (scaledH2 α n) s₁ s₂ * pderiv1 (scaledH2 α n) s₁ s₂ +
          (-4 * pderiv2 (scaledH2 α n) s₁ s₂ / (n : ℝ) +
            4 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) *
              (s₁ * pderiv21 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ +
                pderiv2 (scaledH2 α n) s₁ s₂) /
              ((beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) * (n : ℝ) ^ 2))) /
        (Real.sqrt ((dsT1 n s₁ * pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) +
            2 * dsT2 n s₂ * pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂)) ^ 2 +
          4 * beta2 α (dsT1 n s₁) (dsT2 n s₂) n *
            pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) *
            (pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) - 1)) / (n : ℝ) ^ 2))
      atTop (𝓝 ((s₂ / 2) * (16 * H₂ * H₁) / (4 * |H₁|))) :=
    (hmain_num.const_mul (s₂ / 2)).div hsq_lim (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hH₁))
  have hterm2 : Tendsto (fun n ↦
      s₂ * (s₁ * pderiv21 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ +
          pderiv2 (scaledH2 α n) s₁ s₂) /
        ((beta2 α (dsT1 n s₁) (dsT2 n s₂) n / (n : ℝ) ^ 2) * (n : ℝ)))
      atTop (𝓝 0) := by
    have htop := ((((hd21.const_mul s₁).add (hd22.const_mul (2 * s₂))).add hd2).const_mul s₂).div
      hβ_lim one_ne_zero
    simpa [Pi.div_apply, div_div, pow_one] using tendsto_div_nat_pow_zero htop (k := 1) le_rfl
  have htot := hterm1.sub hterm2
  have htarget : (s₂ / 2) * (16 * H₂ * H₁) / (4 * |H₁|) - 0 = Real.sign H₁ * (2 * s₂ * H₂) := by
    rcases lt_or_gt_of_ne hH₁ with h | h
    · rw [abs_of_neg h, Real.sign_of_neg h]
      field_simp [h.ne]
      ring
    · rw [abs_of_pos h, Real.sign_of_pos h]
      field_simp [h.ne']
      ring
  rw [htarget] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : dsT1 n s₁ ≠ 0 := dsT1_ne_zero hn hs₁
  have ht2 : 0 < dsT2 n s₂ := dsT2_pos hn hs₂
  have hsol := R2Star_sol_H2 α ht1 ht2 hn
  dsimp only at hsol
  have hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ H2 α (s 0) (s 1) n)
      (ValidParam 2 (by decide)) := contDiffOn_H2 α n
  have h1 := pderiv1_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h2 := pderiv2_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h11 := pderiv11_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h12 := pderiv12_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h21 := pderiv21_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h22 := pderiv22_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  change pderiv1 (scaledH2 α n) s₁ s₂ = _ at h1
  change pderiv2 (scaledH2 α n) s₁ s₂ = _ at h2
  change pderiv11 (scaledH2 α n) s₁ s₂ = _ at h11
  change pderiv12 (scaledH2 α n) s₁ s₂ = _ at h12
  change pderiv21 (scaledH2 α n) s₁ s₂ = _ at h21
  change pderiv22 (scaledH2 α n) s₁ s₂ = _ at h22
  have h1' : pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      2 * (n : ℝ) * pderiv1 (scaledH2 α n) s₁ s₂ := by rw [h1]; field_simp [hn0]
  have h2' : pderiv2 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) ^ 2 * pderiv2 (scaledH2 α n) s₁ s₂ := by rw [h2]; field_simp [hn0]
  have h11' : pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) ^ 2 * pderiv11 (scaledH2 α n) s₁ s₂ := by rw [h11]; field_simp [hn0]
  have h12' : pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 3 * pderiv12 (scaledH2 α n) s₁ s₂ := by rw [h12]; field_simp [hn0]
  have h21' : pderiv21 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 3 * pderiv21 (scaledH2 α n) s₁ s₂ := by rw [h21]; field_simp [hn0]
  have h22' : pderiv22 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      16 * (n : ℝ) ^ 4 * pderiv22 (scaledH2 α n) s₁ s₂ := by rw [h22]; field_simp [hn0]
  rw [scaledR2Star_def, hsol, h1', h2', h11', h12', h21', h22', dsT1_def, dsT2_def]
  have hβ : beta2 α (s₁ / (2 * (n : ℝ))) (s₂ / (4 * (n : ℝ) ^ 2)) n ≠ 0 :=
    beta2_ne_zero α _ ht2 hn
  have hsq_pos :
      Real.sqrt
          ((s₁ / (2 * (n : ℝ)) * (4 * (n : ℝ) ^ 2 * pderiv11 (scaledH2 α n) s₁ s₂) +
              2 * (s₂ / (4 * (n : ℝ) ^ 2)) *
                (8 * (n : ℝ) ^ 3 * pderiv12 (scaledH2 α n) s₁ s₂)) ^ 2 +
            4 * beta2 α (s₁ / (2 * (n : ℝ))) (s₂ / (4 * (n : ℝ) ^ 2)) n *
              (2 * (n : ℝ) * pderiv1 (scaledH2 α n) s₁ s₂) *
              (2 * (n : ℝ) * pderiv1 (scaledH2 α n) s₁ s₂ - 1)) ≠ 0 := by
    have hpos := Delta2_pos α ht1 ht2 hn
    rw [Delta2_eq_H2 α (dsT1 n s₁) ht2 n] at hpos
    rw [h1', h11', h12', dsT1_def, dsT2_def] at hpos
    exact (Real.sqrt_pos.mpr (pos_of_mul_pos_right hpos (sq_nonneg _))).ne'
  field_simp [hn0, hs₁, hβ, hsq_pos]
  ring

/-- **Proposition 4.1** (`\eqref{dsrHR}`–`\eqref{dsr*HR*-1}`): under double scaling
`t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)` with `s₁ ≠ 0` and `0 < s₂`, if `scaledH2` and its partial
derivatives up to order two converge with `∂_{s₁} H ≠ 0` and `∂_{s₁} (scaledS2) / n → 0`, then
`∂_{s₁} H < 0`, `r_n → s₁ ∂_{s₁} H`, `r_n^* → 2 s₂ ∂_{s₂} H`, `n R_n → -s₁ ∂_{s₁} H = -r`,
and `n R_n^* → -2 s₂ ∂_{s₂} H = -r^*`. -/
theorem doubleScaling_RRStarH (α : ℝ) {s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) (hH₁ : H₁ ≠ 0)
    (hH : Tendsto (fun n ↦ scaledH2 α n s₁ s₂) atTop (𝓝 H))
    (hd1 : Tendsto (fun n ↦ pderiv1 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁))
    (hd2 : Tendsto (fun n ↦ pderiv2 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂))
    (hd11 : Tendsto (fun n ↦ pderiv11 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₁))
    (hd12 : Tendsto (fun n ↦ pderiv12 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₂))
    (hd21 : Tendsto (fun n ↦ pderiv21 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂₁))
    (hd22 : Tendsto (fun n ↦ pderiv22 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂₂))
    (hdS : Tendsto (fun n ↦ pderiv1 (scaledS2 α n) s₁ s₂ / (n : ℝ)) atTop (𝓝 0)) :
    H₁ < 0 ∧
      Tendsto (fun n ↦ scaledr2 α n s₁ s₂) atTop (𝓝 (s₁ * H₁)) ∧
      Tendsto (fun n ↦ scaledr2Star α n s₁ s₂) atTop (𝓝 (2 * s₂ * H₂)) ∧
      Tendsto (fun n ↦ scaledR2 α n s₁ s₂) atTop (𝓝 (-s₁ * H₁)) ∧
      Tendsto (fun n ↦ scaledR2Star α n s₁ s₂) atTop (𝓝 (-2 * s₂ * H₂)) := by
  have hr_lim : Tendsto (fun n ↦ scaledr2 α n s₁ s₂) atTop (𝓝 (s₁ * H₁)) := by
    refine (hd1.const_mul s₁).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s1_pderiv1_scaledH2 α hn s₁ hs₂
  have hrs_lim : Tendsto (fun n ↦ scaledr2Star α n s₁ s₂) atTop (𝓝 (2 * s₂ * H₂)) := by
    refine (hd2.const_mul (2 * s₂)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact two_s2_pderiv2_scaledH2 α hn s₁ hs₂
  have hR_sign := tendsto_scaledR2_sign α hs₁ hs₂ hH₁ hH hd1 hd2 hd11 hd12
  have hRs_sign := tendsto_scaledR2Star_sign α hs₁ hs₂ hH₁ hH hd1 hd2 hd11 hd12 hd21 hd22
  have h_lhs : Tendsto (fun n ↦ dsT1 n s₁ * pderiv1 (fun u v ↦ S2 α u v n) (dsT1 n s₁) (dsT2 n s₂))
      atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun n ↦ s₁ * (pderiv1 (scaledS2 α n) s₁ s₂ / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdS.const_mul s₁
    refine hmul0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := pderiv1_dsMulScale (f := fun u v ↦ S2 α u v n) (contDiffOn_S2 α n) hn s₁ hs₂
    have heq : (fun u v ↦ (n : ℝ) * S2 α (dsT1 n u) (dsT2 n v) n) = scaledS2 α n := by
      ext u v; exact (scaledS2_eq_n_mul_S2 α n u v).symm
    rw [heq] at hmul
    rw [hmul, dsT1_def]
    field_simp [hn0]
  have h_rhs : Tendsto (fun n ↦ 2 * scaledr2 α n s₁ s₂ +
      (2 * (n : ℝ) + 1 + α + S2 α (dsT1 n s₁) (dsT2 n s₂) n) * R2 α (dsT1 n s₁) (dsT2 n s₂) n -
        dsT1 n s₁)
      atTop (𝓝 (2 * (s₁ * H₁) + 2 * (Real.sign H₁ * s₁ * H₁))) := by
    have hS_div : Tendsto (fun n ↦ S2 α (dsT1 n s₁) (dsT2 n s₂) n) atTop (𝓝 0) := by
      have hadd := tendsto_div_nat_pow_zero (hR_sign.add hRs_sign) (k := 1) le_rfl
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← scaledS2_def, scaledS2_eq_n_mul_S2, pow_one]
      field_simp [hn0]
    have h1_n : Tendsto (fun n : ℕ ↦ (1 + α + S2 α (dsT1 n s₁) (dsT2 n s₂) n) / (n : ℝ))
        atTop (𝓝 0) := by
      simpa [pow_one] using
        tendsto_div_nat_pow_zero ((tendsto_const_nhds (x := 1 + α)).add hS_div) (k := 1) le_rfl
    have hcoef : Tendsto (fun n : ℕ ↦ (2 : ℝ) +
        (1 + α + S2 α (dsT1 n s₁) (dsT2 n s₂) n) / (n : ℝ)) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add h1_n
    have ht1 : Tendsto (fun n ↦ dsT1 n s₁) atTop (𝓝 0) := by
      convert tendsto_const_div_nat_pow_zero (s₁ / 2) (k := 1) le_rfl using 2 with n
      rw [dsT1_def]
      ring
    have hlim := ((hr_lim.const_mul 2).add (hcoef.mul hR_sign)).sub ht1
    simp only [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [scaledR2_def, scaledr2_def]
    field_simp [hn0]
    ring
  have h_eq : 0 = 2 * (s₁ * H₁) + 2 * (Real.sign H₁ * s₁ * H₁) := by
    refine tendsto_nhds_unique h_lhs (h_rhs.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (riccati_S2_1 α (dsT1 n s₁) (dsT2_pos hn hs₂) n).symm
  have hsgn : Real.sign H₁ = -1 := by
    have hprod : 2 * s₁ * H₁ * (1 + Real.sign H₁) = 0 := by linarith
    have hne : 2 * s₁ * H₁ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hs₁) hH₁
    have hsum := (mul_eq_zero.mp hprod).resolve_left hne
    linarith
  have hH1_neg : H₁ < 0 := neg_of_sign_eq_neg_one hsgn
  rw [hsgn] at hR_sign hRs_sign
  have hR_lim : Tendsto (fun n ↦ scaledR2 α n s₁ s₂) atTop (𝓝 (-s₁ * H₁)) := by
    simpa [neg_mul] using hR_sign
  have hRs_lim : Tendsto (fun n ↦ scaledR2Star α n s₁ s₂) atTop (𝓝 (-2 * s₂ * H₂)) := by
    simpa [neg_mul, mul_assoc] using hRs_sign
  exact ⟨hH1_neg, hr_lim, hrs_lim, hR_lim, hRs_lim⟩


/-! ### Shared double-scaled `S₂`, `R₂`, `R₂*`, and `T₂` bridges -/

/-- Partial derivatives of `scaledS2` equal sums of those of `scaledR2` and `scaledR2Star`. -/
theorem pderiv_sum_scaled (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv1 (scaledS2 α n) s₁ s₂ =
        pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂ ∧
      pderiv2 (scaledS2 α n) s₁ s₂ =
        pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂ ∧
      pderiv11 (scaledS2 α n) s₁ s₂ =
        pderiv11 (scaledR2 α n) s₁ s₂ + pderiv11 (scaledR2Star α n) s₁ s₂ ∧
      pderiv12 (scaledS2 α n) s₁ s₂ =
        pderiv12 (scaledR2 α n) s₁ s₂ + pderiv12 (scaledR2Star α n) s₁ s₂ ∧
      pderiv21 (scaledS2 α n) s₁ s₂ =
        pderiv21 (scaledR2 α n) s₁ s₂ + pderiv21 (scaledR2Star α n) s₁ s₂ ∧
      pderiv22 (scaledS2 α n) s₁ s₂ =
        pderiv22 (scaledR2 α n) s₁ s₂ + pderiv22 (scaledR2Star α n) s₁ s₂ := by
  have hRc : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ scaledR2 α n (s 0) (s 1))
      (ValidParam 2 (by decide)) :=
    contDiffOn_const.mul
      (contDiffOn_dsScale (f := fun u v ↦ R2 α u v n) (contDiffOn_R2 α n) hn)
  have hRsc : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ scaledR2Star α n (s 0) (s 1))
      (ValidParam 2 (by decide)) :=
    contDiffOn_const.mul
      (contDiffOn_dsScale (f := fun u v ↦ R2Star α u v n) (contDiffOn_R2Star α n) hn)
  have hs_fun : scaledS2 α n = fun a b ↦ scaledR2 α n a b + scaledR2Star α n a b := by
    ext a b; exact scaledS2_def α n a b
  have hp1 : ∀ u v, 0 < v →
      pderiv1 (scaledS2 α n) u v = pderiv1 (scaledR2 α n) u v + pderiv1 (scaledR2Star α n) u v :=
    fun u v hv ↦ by
      rw [hs_fun, pderiv1_def, deriv_fun_add
        (differentiableAt_pderiv1_of_contDiffOn hRc u hv)
        (differentiableAt_pderiv1_of_contDiffOn hRsc u hv)]
      rfl
  have hp2 : ∀ u v, 0 < v →
      pderiv2 (scaledS2 α n) u v = pderiv2 (scaledR2 α n) u v + pderiv2 (scaledR2Star α n) u v :=
    fun u v hv ↦ by
      rw [hs_fun, pderiv2_def, deriv_fun_add
        (differentiableAt_pderiv2_of_contDiffOn hRc u hv)
        (differentiableAt_pderiv2_of_contDiffOn hRsc u hv)]
      rfl
  refine ⟨hp1 s₁ s₂ hs₂, hp2 s₁ s₂ hs₂, ?_, ?_, ?_, ?_⟩
  · rw [pderiv11_def, pderiv1_congr_validParam s₁ hs₂ hp1, pderiv1_def, deriv_fun_add
      (differentiableAt_pderiv1_of_contDiffOn (contDiffOn_pderiv1 hRc) s₁ hs₂)
      (differentiableAt_pderiv1_of_contDiffOn (contDiffOn_pderiv1 hRsc) s₁ hs₂)]
    rfl
  · rw [pderiv12_def, pderiv1_congr_validParam s₁ hs₂ hp2, pderiv1_def, deriv_fun_add
      (differentiableAt_pderiv1_of_contDiffOn (contDiffOn_pderiv2 hRc) s₁ hs₂)
      (differentiableAt_pderiv1_of_contDiffOn (contDiffOn_pderiv2 hRsc) s₁ hs₂)]
    rfl
  · rw [pderiv21_def, pderiv2_congr_validParam s₁ hs₂ hp1, pderiv2_def, deriv_fun_add
      (differentiableAt_pderiv2_of_contDiffOn (contDiffOn_pderiv1 hRc) s₁ hs₂)
      (differentiableAt_pderiv2_of_contDiffOn (contDiffOn_pderiv1 hRsc) s₁ hs₂)]
    rfl
  · rw [pderiv22_def, pderiv2_congr_validParam s₁ hs₂ hp2, pderiv2_def, deriv_fun_add
      (differentiableAt_pderiv2_of_contDiffOn (contDiffOn_pderiv2 hRc) s₁ hs₂)
      (differentiableAt_pderiv2_of_contDiffOn (contDiffOn_pderiv2 hRsc) s₁ hs₂)]
    rfl

/-- Scaled first `t₁`-derivative bridge for `S2`. -/
theorem pderiv1_S2_dsScale (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv1 (fun u v ↦ S2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      2 * (pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂) := by
  rw [pderiv1_dsMulScale (f := fun u v ↦ S2 α u v n) (contDiffOn_S2 α n) hn s₁ hs₂]
  have heq : (fun u v ↦ (n : ℝ) * S2 α (dsT1 n u) (dsT2 n v) n) = scaledS2 α n := by
    ext u v; exact (scaledS2_eq_n_mul_S2 α n u v).symm
  rw [heq, (pderiv_sum_scaled α hn s₁ hs₂).1]

/-- Scaled first `t₂`-derivative bridge for `S2`. -/
theorem pderiv2_S2_dsScale (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ} (hs₂ : 0 < s₂) :
    pderiv2 (fun u v ↦ S2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) * (pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂) := by
  rw [pderiv2_dsMulScale (f := fun u v ↦ S2 α u v n) (contDiffOn_S2 α n) hn s₁ hs₂]
  have heq : (fun u v ↦ (n : ℝ) * S2 α (dsT1 n u) (dsT2 n v) n) = scaledS2 α n := by
    ext u v; exact (scaledS2_eq_n_mul_S2 α n u v).symm
  rw [heq, (pderiv_sum_scaled α hn s₁ hs₂).2.1]

/-- Scaled `t₁ t₁`-derivative bridge for `S2`. -/
theorem pderiv11_S2_dsScale (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ}
    (hs₂ : 0 < s₂) :
    pderiv11 (fun u v ↦ S2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) * (pderiv11 (scaledR2 α n) s₁ s₂ + pderiv11 (scaledR2Star α n) s₁ s₂) := by
  rw [pderiv11_dsMulScale (f := fun u v ↦ S2 α u v n) (contDiffOn_S2 α n) hn s₁ hs₂]
  have heq : (fun u v ↦ (n : ℝ) * S2 α (dsT1 n u) (dsT2 n v) n) = scaledS2 α n := by
    ext u v; exact (scaledS2_eq_n_mul_S2 α n u v).symm
  rw [heq, (pderiv_sum_scaled α hn s₁ hs₂).2.2.1]

/-- Scaled `t₁ t₂`-derivative bridge for `S2`. -/
theorem pderiv12_S2_dsScale (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ}
    (hs₂ : 0 < s₂) :
    pderiv12 (fun u v ↦ S2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 2 *
        (pderiv12 (scaledR2 α n) s₁ s₂ + pderiv12 (scaledR2Star α n) s₁ s₂) := by
  rw [pderiv12_dsMulScale (f := fun u v ↦ S2 α u v n) (contDiffOn_S2 α n) hn s₁ hs₂]
  have heq : (fun u v ↦ (n : ℝ) * S2 α (dsT1 n u) (dsT2 n v) n) = scaledS2 α n := by
    ext u v; exact (scaledS2_eq_n_mul_S2 α n u v).symm
  rw [heq, (pderiv_sum_scaled α hn s₁ hs₂).2.2.2.1]

/-- Scaled `t₂ t₁`-derivative bridge for `S2`. -/
theorem pderiv21_S2_dsScale (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ}
    (hs₂ : 0 < s₂) :
    pderiv21 (fun u v ↦ S2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 2 *
        (pderiv21 (scaledR2 α n) s₁ s₂ + pderiv21 (scaledR2Star α n) s₁ s₂) := by
  rw [pderiv21_dsMulScale (f := fun u v ↦ S2 α u v n) (contDiffOn_S2 α n) hn s₁ hs₂]
  have heq : (fun u v ↦ (n : ℝ) * S2 α (dsT1 n u) (dsT2 n v) n) = scaledS2 α n := by
    ext u v; exact (scaledS2_eq_n_mul_S2 α n u v).symm
  rw [heq, (pderiv_sum_scaled α hn s₁ hs₂).2.2.2.2.1]

/-- Scaled `t₂ t₂`-derivative bridge for `S2`. -/
theorem pderiv22_S2_dsScale (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ : ℝ) {s₂ : ℝ}
    (hs₂ : 0 < s₂) :
    pderiv22 (fun u v ↦ S2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      16 * (n : ℝ) ^ 3 *
        (pderiv22 (scaledR2 α n) s₁ s₂ + pderiv22 (scaledR2Star α n) s₁ s₂) := by
  rw [pderiv22_dsMulScale (f := fun u v ↦ S2 α u v n) (contDiffOn_S2 α n) hn s₁ hs₂]
  have heq : (fun u v ↦ (n : ℝ) * S2 α (dsT1 n u) (dsT2 n v) n) = scaledS2 α n := by
    ext u v; exact (scaledS2_eq_n_mul_S2 α n u v).symm
  rw [heq, (pderiv_sum_scaled α hn s₁ hs₂).2.2.2.2.2]

/-- Expresses unscaled `R2` in terms of `scaledR2 / n`. -/
theorem R2_dsScale_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ s₂ : ℝ) :
    R2 α (dsT1 n s₁) (dsT2 n s₂) n = scaledR2 α n s₁ s₂ / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaledR2_def]; field_simp [hn0]

/-- Expresses unscaled `R2Star` in terms of `scaledR2Star / n`. -/
theorem R2Star_dsScale_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ s₂ : ℝ) :
    R2Star α (dsT1 n s₁) (dsT2 n s₂) n = scaledR2Star α n s₁ s₂ / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaledR2Star_def]; field_simp [hn0]

/-- Expresses unscaled `S2` in terms of `(scaledR2 + scaledR2Star) / n`. -/
theorem S2_dsScale_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ s₂ : ℝ) :
    S2 α (dsT1 n s₁) (dsT2 n s₂) n =
      (scaledR2 α n s₁ s₂ + scaledR2Star α n s₁ s₂) / (n : ℝ) := by
  rw [S2_def, R2_dsScale_eq α hn s₁ s₂, R2Star_dsScale_eq α hn s₁ s₂]; ring

/-- Expresses `T2` as `scaledR2Star / scaledR2` along the double scaling. -/
theorem T2_dsScale_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (s₁ s₂ : ℝ) :
    T2 α (dsT1 n s₁) (dsT2 n s₂) n = scaledR2Star α n s₁ s₂ / scaledR2 α n s₁ s₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [T2_def, R2_dsScale_eq α hn s₁ s₂, R2Star_dsScale_eq α hn s₁ s₂]; field_simp [hn0]

end Papers.arxiv_2603_00391

end
