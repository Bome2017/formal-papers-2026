module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03025.AxialMetricFamily
public import Papers.arxiv_2605_03025.SpacetimeGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Field
import Papers.arxiv_2605_03025.AxialJetVariation
import Papers.arxiv_2605_03025.WormholeCurvature
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Linearized Ricci, Scalar Curvature, and Einstein Variations for Axial Perturbations

Computes the exact first-order variations `δR = 0`, `δR_{jk} = 0` for same-parity pairs, and exact
`δR_{tφ}`, `δR_{rφ}`, `δR_{θφ}`, and linearized Einstein tensor `δG_{jk} = δR_{jk} - (1/2) R h_{jk}`
along `axialMetricFamily` for any smooth axisymmetric (`∂_φ u = ∂_φ v = 0`) perturbation `(u, v)`.

## Main declarations

- `hasDerivAt_ricci_axial_sameParity`: vanishing of `δR_{jk}` when `(j == 3) = (k == 3)`.
- `deriv_scalarCurvature_axial_eq_zero`: `δR = 0` identically.
- `hasDerivAt_ricci_axial_03`, `hasDerivAt_ricci_axial_13`, `hasDerivAt_ricci_axial_23`: exact
  linearized Ricci components `δR_{tφ}`, `δR_{rφ}`, `δR_{θφ}`.
- `hasDerivAt_einsteinTensor_axial`: full linearized Einstein tensor `δG_{jk}` in all `16` entries.

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 3 (`\label{sec-3}`,
`main.tex:137–154`): linearized axial Ricci and Einstein tensors.

## Source notes

See `AxialPerturbations.lean` and `ErrataCounterexamples.lean` for the scalar-curvature coefficient
discrepancy in `\label{G-r-Phi}` (`main.tex:139–144`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Module Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Exact Linearized Connection Coefficients `axialGamma1` -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private def axialGamma1 (f0 g0 f' g' r θ u0 v0 : ℝ) (u1 v1 : Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  if k = 0 then
    if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then u0 / (r * f0) + (v1 0 - u1 1) / (2 * f0)
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
      u0 * Real.cos θ / (Real.sin θ * f0) - u1 2 / (2 * f0)
    else 0
  else if k = 1 then
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then g0 * (v1 0 - u1 1) / 2
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -(g0 * v0) / r
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
      g0 * v1 2 / 2 - g0 * v0 * Real.cos θ / Real.sin θ
    else 0
  else if k = 2 then
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -u1 2 / (2 * r ^ 2)
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -v1 2 / (2 * r ^ 2)
    else 0
  else
    if i = 0 ∧ j = 0 then (u1 0 - g0 * v0 * f' / 2) / (r ^ 2 * Real.sin θ ^ 2)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
      ((u1 1 + v1 0) / 2 - u0 * f' / (2 * f0)) / (r ^ 2 * Real.sin θ ^ 2)
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then u1 2 / (2 * r ^ 2 * Real.sin θ ^ 2)
    else if i = 1 ∧ j = 1 then (v1 1 + v0 * g' / (2 * g0)) / (r ^ 2 * Real.sin θ ^ 2)
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then v1 2 / (2 * r ^ 2 * Real.sin θ ^ 2)
    else if i = 2 ∧ j = 2 then g0 * v0 / (r * Real.sin θ ^ 2)
    else if i = 3 ∧ j = 3 then g0 * v0 / r
    else 0

private lemma sum_axialInv1 (a b : ℝ) (F : Fin 4 → ℝ) (k : Fin 4) :
    ∑ l : Fin 4, Matrix.of (axialInv1 a b) k l * F l =
      if k = 0 then a * F 3
      else if k = 1 then b * F 3
      else if k = 2 then 0
      else a * F 0 + b * F 1 := by
  fin_cases k <;> simp [Fin.sum_univ_four, axialInv1_apply]

private lemma sum_diag (d F : Fin 4 → ℝ) (k : Fin 4) :
    ∑ l : Fin 4, Matrix.diagonal d k l * F l = d k * F k := by
  simp [Matrix.diagonal_apply]

private lemma sum_wormholeJetD1 (g0 f' g' r θ : ℝ) (m l : Fin 4) (F : Fin 4 → ℝ) :
    ∑ q : Fin 4, wormholeJetD1 g0 f' g' r θ m q l * F q =
      wormholeJetD1 g0 f' g' r θ m l l * F l := by
  fin_cases l <;> fin_cases m <;> simp [wormholeJetD1_apply]

private lemma sum_axialJetD1 (u1 v1 : Fin 4 → ℝ) (m l : Fin 4) (F : Fin 4 → ℝ) :
    ∑ q : Fin 4, axialJetD1 u1 v1 m q l * F q =
      if l = 0 then u1 m * F 3
      else if l = 1 then v1 m * F 3
      else if l = 2 then 0
      else u1 m * F 0 + v1 m * F 1 := by
  fin_cases l <;> simp [Fin.sum_univ_four, axialJetD1_apply]

private lemma christoffelOfJetInv_wormhole {f0 g0 f' g' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (i j k : Fin 4) :
    christoffelOfJetInv (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])⁻¹
      (wormholeJetD1 g0 f' g' r θ) i j k = wormholeGamma f0 g0 f' g' r θ i j k := by
  simpa only [christoffelOfJetInv_def, christoffelOfJet_def] using
    christoffelOfJet_wormhole hf0 hg0 hr hsin i j k

private lemma christoffelVarOfJet_axial_k (k : Fin 4) {f0 g0 f' g' r θ u0 v0 : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0)
    {u1 v1 : Fin 4 → ℝ} (hu : u1 3 = 0) (hv : v1 3 = 0) (i j : Fin 4) :
    let d0inv : Fin 4 → ℝ := ![(-f0)⁻¹, g0, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹]
    let a1 := u0 / (f0 * r ^ 2 * Real.sin θ ^ 2)
    let b1 := -(g0 * v0) / (r ^ 2 * Real.sin θ ^ 2)
    christoffelVarOfJet (Matrix.diagonal d0inv) (Matrix.of (axialInv1 a1 b1))
      (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i j k =
      axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 i j k := by
  intro d0inv a1 b1
  have hd0 : d0inv 0 = (-f0)⁻¹ := rfl
  have hd1 : d0inv 1 = g0 := rfl
  have hd2 : d0inv 2 = (r ^ 2)⁻¹ := rfl
  have hd3 : d0inv 3 = (r ^ 2 * Real.sin θ ^ 2)⁻¹ := rfl
  rw [christoffelVarOfJet_def, Finset.sum_add_distrib, sum_axialInv1, sum_diag]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [hd0, hd1, hd2, hd3, a1, b1, axialGamma1, wormholeJetD1_apply, axialJetD1_apply,
      hu, hv, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, or_false, false_or,
      ↓reduceIte] <;>
    (field_simp [hf0, hg0, hr, hsin]; ring)

private lemma christoffelDerivVarOfJet_axial_simp {f0 g0 f' f'' g' g'' r θ u0 v0 : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0)
    {u1 v1 : Fin 4 → ℝ} {u2 v2 : Fin 4 → Fin 4 → ℝ}
    (hu1 : u1 3 = 0) (hv1 : v1 3 = 0) (m i j k : Fin 4) :
    let d0inv : Fin 4 → ℝ := ![(-f0)⁻¹, g0, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹]
    let a1 := u0 / (f0 * r ^ 2 * Real.sin θ ^ 2)
    let b1 := -(g0 * v0) / (r ^ 2 * Real.sin θ ^ 2)
    christoffelDerivVarOfJet (Matrix.diagonal d0inv) (Matrix.of (axialInv1 a1 b1))
      (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1)
      (wormholeJetD2 g0 f'' g' g'' r θ) (axialJetD2 u2 v2) m i j k =
      (∑ l, axialInv1 a1 b1 k l *
          (2⁻¹ * (wormholeJetD2 g0 f'' g' g'' r θ m i j l +
              wormholeJetD2 g0 f'' g' g'' r θ m j i l -
              wormholeJetD2 g0 f'' g' g'' r θ m l i j) -
            wormholeJetD1 g0 f' g' r θ m l l * wormholeGamma f0 g0 f' g' r θ i j l)) +
        d0inv k * (2⁻¹ * (axialJetD2 u2 v2 m i j k + axialJetD2 u2 v2 m j i k -
            axialJetD2 u2 v2 m k i j) -
          ((if k = 0 then u1 m * wormholeGamma f0 g0 f' g' r θ i j 3
            else if k = 1 then v1 m * wormholeGamma f0 g0 f' g' r θ i j 3
            else if k = 2 then 0
            else u1 m * wormholeGamma f0 g0 f' g' r θ i j 0 +
              v1 m * wormholeGamma f0 g0 f' g' r θ i j 1) +
            wormholeJetD1 g0 f' g' r θ m k k *
              axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 i j k)) := by
  intro d0inv a1 b1
  have hd : ∀ q : Fin 4, (![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] : Fin 4 → ℝ) q ≠ 0 := by
    intro q; fin_cases q <;> simp [hf0, hg0, hr, hsin]
  have hdinv : (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])⁻¹ =
      Matrix.diagonal d0inv := by
    rw [matrix_inv_diag4 _ hd]
    ext a b; fin_cases a <;> fin_cases b <;> simp [d0inv]
  have hΓ0 (a b c : Fin 4) :
      christoffelOfJetInv (Matrix.diagonal d0inv) (wormholeJetD1 g0 f' g' r θ) a b c =
        wormholeGamma f0 g0 f' g' r θ a b c := by
    rw [← hdinv]
    exact christoffelOfJetInv_wormhole hf0 hg0 hr hsin a b c
  have hΓ1 (a b c : Fin 4) :
      christoffelVarOfJet (Matrix.diagonal d0inv) (Matrix.of (axialInv1 a1 b1))
        (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) a b c =
        axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 a b c :=
    christoffelVarOfJet_axial_k c hf0 hg0 hr hsin hu1 hv1 a b
  rw [christoffelDerivVarOfJet_def, Finset.sum_add_distrib]
  simp_rw [hΓ0, hΓ1, Finset.sum_add_distrib, sum_wormholeJetD1, sum_axialJetD1, sum_diag,
    Matrix.of_apply]

private lemma riemannVarOfJet_axial_eq {f0 g0 f' f'' g' g'' r θ u0 v0 : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0)
    {u1 v1 : Fin 4 → ℝ} {u2 v2 : Fin 4 → Fin 4 → ℝ}
    (hu1 : u1 3 = 0) (hv1 : v1 3 = 0) (j k : Fin 4) :
    let d0inv : Fin 4 → ℝ := ![(-f0)⁻¹, g0, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹]
    let a1 := u0 / (f0 * r ^ 2 * Real.sin θ ^ 2)
    let b1 := -(g0 * v0) / (r ^ 2 * Real.sin θ ^ 2)
    ∑ i, riemannVarOfJet (Matrix.diagonal d0inv) (Matrix.of (axialInv1 a1 b1))
      (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1)
      (wormholeJetD2 g0 f'' g' g'' r θ) (axialJetD2 u2 v2) i j k i =
      ∑ i,
        ((∑ l, axialInv1 a1 b1 i l *
            (2⁻¹ * (wormholeJetD2 g0 f'' g' g'' r θ i j k l +
                wormholeJetD2 g0 f'' g' g'' r θ i k j l -
                wormholeJetD2 g0 f'' g' g'' r θ i l j k) -
              wormholeJetD1 g0 f' g' r θ i l l * wormholeGamma f0 g0 f' g' r θ j k l)) +
          d0inv i * (2⁻¹ * (axialJetD2 u2 v2 i j k i + axialJetD2 u2 v2 i k j i -
              axialJetD2 u2 v2 i i j k) -
            ((if i = 0 then u1 i * wormholeGamma f0 g0 f' g' r θ j k 3
              else if i = 1 then v1 i * wormholeGamma f0 g0 f' g' r θ j k 3
              else if i = 2 then 0
              else u1 i * wormholeGamma f0 g0 f' g' r θ j k 0 +
                v1 i * wormholeGamma f0 g0 f' g' r θ j k 1) +
              wormholeJetD1 g0 f' g' r θ i i i *
                axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 j k i)) -
        ((∑ l, axialInv1 a1 b1 i l *
            (2⁻¹ * (wormholeJetD2 g0 f'' g' g'' r θ j i k l +
                wormholeJetD2 g0 f'' g' g'' r θ j k i l -
                wormholeJetD2 g0 f'' g' g'' r θ j l i k) -
              wormholeJetD1 g0 f' g' r θ j l l * wormholeGamma f0 g0 f' g' r θ i k l)) +
          d0inv i * (2⁻¹ * (axialJetD2 u2 v2 j i k i + axialJetD2 u2 v2 j k i i -
              axialJetD2 u2 v2 j i i k) -
            ((if i = 0 then u1 j * wormholeGamma f0 g0 f' g' r θ i k 3
              else if i = 1 then v1 j * wormholeGamma f0 g0 f' g' r θ i k 3
              else if i = 2 then 0
              else u1 j * wormholeGamma f0 g0 f' g' r θ i k 0 +
                v1 j * wormholeGamma f0 g0 f' g' r θ i k 1) +
              wormholeJetD1 g0 f' g' r θ j i i *
                axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 i k i))) +
        ∑ m, (axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 j k m *
            wormholeGamma f0 g0 f' g' r θ i m i +
          wormholeGamma f0 g0 f' g' r θ j k m *
            axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 i m i -
          (axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 i k m *
              wormholeGamma f0 g0 f' g' r θ j m i +
            wormholeGamma f0 g0 f' g' r θ i k m *
              axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 j m i))) := by
  intro d0inv a1 b1
  have hd : ∀ q : Fin 4, (![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] : Fin 4 → ℝ) q ≠ 0 := by
    intro q; fin_cases q <;> simp [hf0, hg0, hr, hsin]
  have hdinv : (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])⁻¹ =
      Matrix.diagonal d0inv := by
    rw [matrix_inv_diag4 _ hd]; ext a b; fin_cases a <;> fin_cases b <;> simp [d0inv]
  have hΓ0 (a b c : Fin 4) :
      christoffelOfJetInv (Matrix.diagonal d0inv) (wormholeJetD1 g0 f' g' r θ) a b c =
        wormholeGamma f0 g0 f' g' r θ a b c := by
    rw [← hdinv]; exact christoffelOfJetInv_wormhole hf0 hg0 hr hsin a b c
  have hΓ1 (a b c : Fin 4) :
      christoffelVarOfJet (Matrix.diagonal d0inv) (Matrix.of (axialInv1 a1 b1))
        (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) a b c =
        axialGamma1 f0 g0 f' g' r θ u0 v0 u1 v1 a b c :=
    christoffelVarOfJet_axial_k c hf0 hg0 hr hsin hu1 hv1 a b
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [riemannVarOfJet_def, christoffelDerivVarOfJet_axial_simp hf0 hg0 hr hsin hu1 hv1,
    christoffelDerivVarOfJet_axial_simp hf0 hg0 hr hsin hu1 hv1]
  simp_rw [hΓ0, hΓ1]
  rfl

private lemma axialMetricFamily_var_jet_eq (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (j k : Fin 4) :
    let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    let θ := (x : E4) 2
    let d0inv : Fin 4 → ℝ := ![(-(f r))⁻¹, g r, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹]
    let a1 := u x.1 / (f r * r ^ 2 * Real.sin θ ^ 2)
    let b1 := -(g r * v x.1) / (r ^ 2 * Real.sin θ ^ 2)
    let dg₀ := wormholeJetD1 (g r) (deriv f r) (deriv g r) r θ
    let dg₁ := axialJetD1 (fun p ↦ fderiv ℝ u x.1 (e4Basis p))
      (fun p ↦ fderiv ℝ v x.1 (e4Basis p))
    let ddg₀ := wormholeJetD2 (g r) (deriv (deriv f) r) (deriv g r) (deriv (deriv g) r) r θ
    let ddg₁ := axialJetD2
      (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x.1 (e4Basis p₁))
      (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x.1 (e4Basis p₁))
    HasDerivAt (fun s ↦ leviCivitaRicci
        ((axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd).metric s) x (B j) (B k))
      (∑ i, riemannVarOfJet (Matrix.diagonal d0inv) (Matrix.of (axialInv1 a1 b1))
        dg₀ dg₁ ddg₀ ddg₁ i j k i) 0 := by
  intro B r θ d0inv a1 b1 dg₀ dg₁ ddg₀ ddg₁
  set fam := axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  let M₀ := Matrix.diagonal ![-f r, (g r)⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2]
  let M : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ M₀ + bumpParam δ s • axialMat (u x.1) (v x.1)
  have hM : ∀ p q, HasDerivAt (fun s ↦ M s p q) (axialMat (u x.1) (v x.1) p q) 0 := by
    intro p q
    have h1 : (fun s ↦ M s p q) =
        fun s ↦ M₀ p q + bumpParam δ s * axialMat (u x.1) (v x.1) p q := rfl
    rw [h1]
    have hsm := (hasDerivAt_bumpParam_zero δ).mul_const (axialMat (u x.1) (v x.1) p q)
    exact ((hasDerivAt_const 0 (M₀ p q)).fun_add hsm).congr_deriv (by rw [zero_add, one_mul])
  have hM0 : M 0 = M₀ := by simp [M]
  have hdet0 : (M 0).det ≠ 0 := by
    rw [hM0, Matrix.det_diagonal]
    dsimp only [r, θ]
    simp [Fin.prod_univ_four, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hdg : ∀ q a b, HasDerivAt (fun s ↦ dg₀ q a b + bumpParam δ s * dg₁ q a b) (dg₁ q a b) 0 := by
    intro q a b
    have hsm := (hasDerivAt_bumpParam_zero δ).mul_const (dg₁ q a b)
    exact ((hasDerivAt_const 0 (dg₀ q a b)).fun_add hsm).congr_deriv (by rw [zero_add, one_mul])
  have hddg : ∀ m q a b,
      HasDerivAt (fun s ↦ ddg₀ m q a b + bumpParam δ s * ddg₁ m q a b) (ddg₁ m q a b) 0 := by
    intro m q a b
    have hsm := (hasDerivAt_bumpParam_zero δ).mul_const (ddg₁ m q a b)
    exact ((hasDerivAt_const 0 (ddg₀ m q a b)).fun_add hsm).congr_deriv (by rw [zero_add, one_mul])
  have hR := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasDerivAt_riemannOfJet hM hdet0 hdg hddg i j k i
  have hfn : (fun s ↦ leviCivitaRicci (fam.metric s) x (B j) (B k)) =
      fun s ↦ ∑ i, riemannOfJet (M s) (fun q a b ↦ dg₀ q a b + bumpParam δ s * dg₁ q a b)
        (fun m q a b ↦ ddg₀ m q a b + bumpParam δ s * ddg₁ m q a b) i j k i := by
    funext s
    exact ricci_axialMetricFamily_eq_sum_riemannOfJet U f g u v δ hδ hf hg hu hv hreg hnd s x j k
  rw [hfn]
  have hd : ∀ q : Fin 4, (![-f r, (g r)⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] : Fin 4 → ℝ) q ≠ 0 := by
    intro q; fin_cases q <;> simp [r, θ, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hM0inv : (M 0)⁻¹ = Matrix.diagonal d0inv := by
    rw [hM0, matrix_inv_diag4 _ hd]
    ext a b; fin_cases a <;> fin_cases b <;> simp [d0inv]
  have hM1inv : -((M 0)⁻¹ * axialMat (u x.1) (v x.1) * (M 0)⁻¹) =
      Matrix.of (axialInv1 a1 b1) := by
    rw [hM0]
    exact wormhole_inv_mul_axial (f r) (g r) r θ (u x.1) (v x.1)
      hr.2.2.1 hr.2.2.2 hr.1 hr.2.1
  have hdg0 : (fun q a b ↦ dg₀ q a b + bumpParam δ 0 * dg₁ q a b) = dg₀ := by simp
  have hddg0 : (fun m q a b ↦ ddg₀ m q a b + bumpParam δ 0 * ddg₁ m q a b) = ddg₀ := by simp
  rwa [hM1inv, hM0inv, hdg0, hddg0] at hR

private lemma ax_derivs_of_phi {u : E4 → ℝ} {x : E4} (hu : ContDiffAt ℝ ∞ u x)
    (hu_ax : ∀ᶠ z in 𝓝 x, fderiv ℝ u z (e4Basis 3) = 0) :
    fderiv ℝ u x (e4Basis 3) = 0 ∧
      ∀ m : Fin 4, fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis 3)) x (e4Basis m) = 0 ∧
        fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis m)) x (e4Basis 3) = 0 := by
  refine ⟨hu_ax.self_of_nhds, fun m ↦ ?_⟩
  have hev : (fun z ↦ fderiv ℝ u z (e4Basis 3)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hu_ax
  have h1 : fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis 3)) x (e4Basis m) = 0 := by
    rw [hev.fderiv_eq]; simp
  refine ⟨h1, ?_⟩
  rw [sndFDeriv_apply_comm hu 3 m]
  exact h1

/-! ### 2. Linearized Ricci, Scalar Curvature, and Einstein Variations -/

/-- Every diagonal and non-`φ` Ricci component (`(j == 3) = (k == 3)`) has zero first variation
along an axisymmetric axial metric perturbation `axialMetricFamily`. -/
theorem hasDerivAt_ricci_axial_sameParity (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (hu_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ u z (e4Basis 3) = 0)
    (hv_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ v z (e4Basis 3) = 0)
    {j k : Fin 4} (hjk : (j == 3) = (k == 3)) :
    let fam := axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    HasDerivAt (fun s ↦ leviCivitaRicci (fam.metric s) x (B j) (B k)) 0 0 := by
  intro fam e B
  dsimp only [fam, e, B]
  obtain ⟨hu1, hu2⟩ := ax_derivs_of_phi (hu x.1 x.2) hu_ax
  obtain ⟨hv1, hv2⟩ := ax_derivs_of_phi (hv x.1 x.2) hv_ax
  have hvar := axialMetricFamily_var_jet_eq U f g u v δ hδ hf hg hu hv hreg hnd x j k
  have h0 := riemannVarOfJet_axial_sameParity (d := ![(-(f (x.1 1)))⁻¹, g (x.1 1),
      ((x.1 1) ^ 2)⁻¹, ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2)⁻¹])
    (a1 := u x.1 / (f (x.1 1) * (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2))
    (b1 := -(g (x.1 1) * v x.1) / ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2))
    (g0 := g (x.1 1)) (f' := deriv f (x.1 1)) (f'' := deriv (deriv f) (x.1 1))
    (g' := deriv g (x.1 1)) (g'' := deriv (deriv g) (x.1 1)) (r := x.1 1) (θ := x.1 2)
    (u1 := fun p ↦ fderiv ℝ u x.1 (e4Basis p))
    (v1 := fun p ↦ fderiv ℝ v x.1 (e4Basis p))
    (u2 := fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x.1 (e4Basis p₁))
    (v2 := fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x.1 (e4Basis p₁))
    (j := j) (k := k)
    hu1 hv1 hu2 hv2 (by cases hj : isPhi j <;> cases hk : isPhi k <;> simp_all [isPhi_def])
  dsimp only at hvar
  rw [h0] at hvar
  exact hvar

/-- First variation of the intrinsic scalar curvature `δR` vanishes identically for any smooth
axisymmetric axial perturbation `(u, v)`. -/
theorem deriv_scalarCurvature_axial_eq_zero (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (hu_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ u z (e4Basis 3) = 0)
    (hv_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ v z (e4Basis 3) = 0) :
    let fam := axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd
    HasDerivAt (fun s ↦ metricScalarCurvature (fam.metric s) x) 0 0 := by
  intro fam
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  obtain ⟨hu1, hu2⟩ := ax_derivs_of_phi (hu x.1 x.2) hu_ax
  obtain ⟨hv1, hv2⟩ := ax_derivs_of_phi (hv x.1 x.2) hv_ax
  let r := (x : E4) 1
  let θ := (x : E4) 2
  let M₀ := Matrix.diagonal ![-f r, (g r)⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2]
  let M : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ M₀ + bumpParam δ s • axialMat (u x.1) (v x.1)
  let dg₀ := wormholeJetD1 (g r) (deriv f r) (deriv g r) r θ
  let dg₁ := axialJetD1 (fun p ↦ fderiv ℝ u x.1 (e4Basis p))
    (fun p ↦ fderiv ℝ v x.1 (e4Basis p))
  let ddg₀ := wormholeJetD2 (g r) (deriv (deriv f) r) (deriv g r) (deriv (deriv g) r) r θ
  let ddg₁ := axialJetD2
    (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x.1 (e4Basis p₁))
    (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x.1 (e4Basis p₁))
  have hM : ∀ p q, HasDerivAt (fun s ↦ M s p q) (axialMat (u x.1) (v x.1) p q) 0 := by
    intro p q
    have hsm := (hasDerivAt_bumpParam_zero δ).mul_const (axialMat (u x.1) (v x.1) p q)
    exact ((hasDerivAt_const 0 (M₀ p q)).fun_add hsm).congr_deriv (by rw [zero_add, one_mul])
  have hM0 : M 0 = M₀ := by simp [M]
  have hdet0 : (M 0).det ≠ 0 := by
    rw [hM0, Matrix.det_diagonal]
    dsimp only [r, θ]
    simp [Fin.prod_univ_four, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hdg : ∀ q a b, HasDerivAt (fun s ↦ dg₀ q a b + bumpParam δ s * dg₁ q a b) (dg₁ q a b) 0 :=
    fun q a b ↦
      ((hasDerivAt_const 0 (dg₀ q a b)).fun_add
        ((hasDerivAt_bumpParam_zero δ).mul_const (dg₁ q a b))).congr_deriv
        (by rw [zero_add, one_mul])
  have hddg : ∀ m q a b,
      HasDerivAt (fun s ↦ ddg₀ m q a b + bumpParam δ s * ddg₁ m q a b) (ddg₁ m q a b) 0 :=
    fun m q a b ↦
      ((hasDerivAt_const 0 (ddg₀ m q a b)).fun_add
        ((hasDerivAt_bumpParam_zero δ).mul_const (ddg₁ m q a b))).congr_deriv
        (by rw [zero_add, one_mul])
  have hsc := hasDerivAt_scalarCurvatureOfJet hM hdet0 hdg hddg
  have hfn : (fun s ↦ metricScalarCurvature (fam.metric s) x) =
      fun s ↦ scalarCurvatureOfJet (M s) (fun q a b ↦ dg₀ q a b + bumpParam δ s * dg₁ q a b)
        (fun m q a b ↦ ddg₀ m q a b + bumpParam δ s * ddg₁ m q a b) := by
    funext s
    exact scalarCurvature_axialMetricFamily_eq_scalarCurvatureOfJet U f g u v δ hδ hf hg hu hv
      hreg hnd s x
  rw [← hfn] at hsc
  have hzero : scalarCurvatureVarOfJet (M 0) (-((M 0)⁻¹ * axialMat (u x.1) (v x.1) * (M 0)⁻¹))
      (fun q a b ↦ dg₀ q a b + bumpParam δ 0 * dg₁ q a b) dg₁
      (fun m q a b ↦ ddg₀ m q a b + bumpParam δ 0 * ddg₁ m q a b) ddg₁ = 0 := by
    have hd : ∀ q : Fin 4, (![-f r, (g r)⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] : Fin 4 → ℝ) q ≠ 0 := by
      intro q; fin_cases q <;> simp [r, θ, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
    let d0inv : Fin 4 → ℝ := ![(-(f r))⁻¹, g r, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹]
    let a1 := u x.1 / (f r * r ^ 2 * Real.sin θ ^ 2)
    let b1 := -(g r * v x.1) / (r ^ 2 * Real.sin θ ^ 2)
    have hM0inv : M₀⁻¹ = Matrix.diagonal d0inv := by
      rw [matrix_inv_diag4 _ hd]
      ext a b; fin_cases a <;> fin_cases b <;> simp [d0inv]
    have hM1inv : -(M₀⁻¹ * axialMat (u x.1) (v x.1) * M₀⁻¹) =
        Matrix.of (axialInv1 a1 b1) :=
      wormhole_inv_mul_axial (f r) (g r) r θ (u x.1) (v x.1)
        hr.2.2.1 hr.2.2.2 hr.1 hr.2.1
    rw [hM0, scalarCurvatureVarOfJet_def, hM1inv, hM0inv]
    simp only [bumpParam_zero, zero_mul, add_zero]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hdiag : Matrix.diagonal d0inv j k *
        ∑ i, riemannVarOfJet (Matrix.diagonal d0inv) (Matrix.of (axialInv1 a1 b1))
          dg₀ dg₁ ddg₀ ddg₁ i j k i = 0 := by
      by_cases hjk : j = k
      · subst hjk
        rw [riemannVarOfJet_axial_sameParity hu1 hv1 hu2 hv2 (by cases isPhi j <;> simp), mul_zero]
      · simp [hjk]
    have hric0 : Matrix.of (axialInv1 a1 b1) j k * ∑ i, riemannOfJet M₀ dg₀ ddg₀ i j k i = 0 := by
      by_cases hjk : j = k
      · subst hjk
        have ha : axialInv1 a1 b1 j j = 0 := by fin_cases j <;> simp [axialInv1_apply]
        simp [Matrix.of_apply, ha]
      · have hric_eq : ∑ i, riemannOfJet M₀ dg₀ ddg₀ i j k i =
            leviCivitaRicci (wormholeMetric U f g hf hg hreg) x
              ((trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
                (mem_baseSet_trivializationAt E4 _ x) j)
              ((trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
                (mem_baseSet_trivializationAt E4 _ x) k) := by
          have h0 := ricci_axialMetricFamily_eq_sum_riemannOfJet U f g u v δ hδ hf hg hu hv hreg
            hnd 0 x j k
          simp only [bumpParam_zero, zero_smul, add_zero, zero_mul,
            axialMetricFamily_metric_zero] at h0
          exact h0.symm
        rw [hric_eq, ricci_wormholeMetric U f g hf hg hreg x j k,
          Matrix.diagonal_apply_ne _ hjk, mul_zero]
    rw [hric0, hdiag, add_zero]
  simpa only [hzero] using hsc

/-- Coordinate first derivative `∂_q u(x)` along `e4Basis q`. -/
@[expose] def coordDeriv (u : E4 → ℝ) (x : E4) (q : Fin 4) : ℝ := fderiv ℝ u x (e4Basis q)

theorem coordDeriv_def (u : E4 → ℝ) (x : E4) (q : Fin 4) :
    coordDeriv u x q = fderiv ℝ u x (e4Basis q) := by rfl

/-- Coordinate second derivative `∂_m ∂_q u(x)` along `e4Basis m`, `e4Basis q`. -/
def coordHess (u : E4 → ℝ) (x : E4) (m q : Fin 4) : ℝ :=
  fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis q)) x (e4Basis m)

theorem coordHess_def (u : E4 → ℝ) (x : E4) (m q : Fin 4) :
    coordHess u x m q = fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis q)) x (e4Basis m) := by rfl

/-- Exact linearized Ricci variation `δR_{tφ}` for axisymmetric axial perturbations `(u, v)`. -/
def axialDeltaR03 (f g : ℝ → ℝ) (u v : E4 → ℝ) (x : E4) : ℝ :=
  -(coordHess u x 2 2 - (Real.cos (x 2) / Real.sin (x 2)) * coordDeriv u x 2) / (2 * x 1 ^ 2) -
    g (x 1) * coordHess u x 1 1 / 2 +
    (g (x 1) * deriv f (x 1) / f (x 1) - deriv g (x 1)) * coordDeriv u x 1 / 4 +
    g (x 1) * coordHess v x 0 1 / 2 +
    (g (x 1) / x 1 + deriv g (x 1) / 4 - g (x 1) * deriv f (x 1) / (4 * f (x 1))) *
      coordDeriv v x 0 -
    g (x 1) * deriv f (x 1) / (x 1 * f (x 1)) * u x

theorem axialDeltaR03_def (f g : ℝ → ℝ) (u v : E4 → ℝ) (x : E4) :
    axialDeltaR03 f g u v x =
      -(coordHess u x 2 2 - (Real.cos (x 2) / Real.sin (x 2)) * coordDeriv u x 2) /
          (2 * x 1 ^ 2) -
        g (x 1) * coordHess u x 1 1 / 2 +
        (g (x 1) * deriv f (x 1) / f (x 1) - deriv g (x 1)) * coordDeriv u x 1 / 4 +
        g (x 1) * coordHess v x 0 1 / 2 +
        (g (x 1) / x 1 + deriv g (x 1) / 4 - g (x 1) * deriv f (x 1) / (4 * f (x 1))) *
          coordDeriv v x 0 -
        g (x 1) * deriv f (x 1) / (x 1 * f (x 1)) * u x := by rfl

/-- Exact linearized Ricci variation `δR_{rφ}` for axisymmetric axial perturbations `(u, v)`. -/
def axialDeltaR13 (f g : ℝ → ℝ) (u v : E4 → ℝ) (x : E4) : ℝ :=
  (coordHess v x 0 0 - coordHess u x 0 1 + 2 * coordDeriv u x 0 / x 1) / (2 * f (x 1)) -
    v x / 2 * (deriv g (x 1) / x 1 +
      g (x 1) * (2 * f (x 1) + x 1 * deriv f (x 1)) / (x 1 ^ 2 * f (x 1))) -
    (coordHess v x 2 2 - (Real.cos (x 2) / Real.sin (x 2)) * coordDeriv v x 2) / (2 * x 1 ^ 2)

theorem axialDeltaR13_def (f g : ℝ → ℝ) (u v : E4 → ℝ) (x : E4) :
    axialDeltaR13 f g u v x =
      (coordHess v x 0 0 - coordHess u x 0 1 + 2 * coordDeriv u x 0 / x 1) / (2 * f (x 1)) -
        v x / 2 * (deriv g (x 1) / x 1 +
          g (x 1) * (2 * f (x 1) + x 1 * deriv f (x 1)) / (x 1 ^ 2 * f (x 1))) -
        (coordHess v x 2 2 - (Real.cos (x 2) / Real.sin (x 2)) * coordDeriv v x 2) /
          (2 * x 1 ^ 2) := by rfl

/-- Exact linearized Ricci variation `δR_{θφ}` for axisymmetric axial perturbations `(u, v)`. -/
def axialDeltaR23 (f g : ℝ → ℝ) (u v : E4 → ℝ) (x : E4) : ℝ :=
  (-(coordHess u x 0 2 - 2 * (Real.cos (x 2) / Real.sin (x 2)) * coordDeriv u x 0) / f (x 1) +
    g (x 1) * (coordHess v x 1 2 - 2 * (Real.cos (x 2) / Real.sin (x 2)) * coordDeriv v x 1) +
    2⁻¹ * (g (x 1) * deriv f (x 1) / f (x 1) + deriv g (x 1)) *
      (coordDeriv v x 2 - 2 * (Real.cos (x 2) / Real.sin (x 2)) * v x)) / 2

theorem axialDeltaR23_def (f g : ℝ → ℝ) (u v : E4 → ℝ) (x : E4) :
    axialDeltaR23 f g u v x =
      (-(coordHess u x 0 2 - 2 * (Real.cos (x 2) / Real.sin (x 2)) * coordDeriv u x 0) / f (x 1) +
        g (x 1) *
          (coordHess v x 1 2 - 2 * (Real.cos (x 2) / Real.sin (x 2)) * coordDeriv v x 1) +
        2⁻¹ * (g (x 1) * deriv f (x 1) / f (x 1) + deriv g (x 1)) *
          (coordDeriv v x 2 - 2 * (Real.cos (x 2) / Real.sin (x 2)) * v x)) / 2 := by rfl

private lemma riemannVarOfJet_axial_col3 (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hreg : IsRegularMetricDomain f g U) (x : U)
    (hu_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ u z (e4Basis 3) = 0)
    (hv_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ v z (e4Basis 3) = 0)
    (j : Fin 4) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    ∑ i, riemannVarOfJet
        (Matrix.diagonal ![(-(f (x.1 1)))⁻¹, g (x.1 1), ((x.1 1) ^ 2)⁻¹,
          ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2)⁻¹])
        (Matrix.of (axialInv1 (u x.1 / (f (x.1 1) * (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2))
          (-(g (x.1 1) * v x.1) / ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2))))
        (wormholeJetD1 (g (x.1 1)) (deriv f (x.1 1)) (deriv g (x.1 1)) (x.1 1) (x.1 2))
        (axialJetD1 (fun p ↦ fderiv ℝ u x.1 (e4Basis p)) (fun p ↦ fderiv ℝ v x.1 (e4Basis p)))
        (wormholeJetD2 (g (x.1 1)) (deriv (deriv f) (x.1 1)) (deriv g (x.1 1))
          (deriv (deriv g) (x.1 1)) (x.1 1) (x.1 2))
        (axialJetD2 (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x.1 (e4Basis p₁))
          (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x.1 (e4Basis p₁)))
        i j 3 i =
      if j = 0 then axialDeltaR03 f g u v x.1
      else if j = 1 then axialDeltaR13 f g u v x.1
      else axialDeltaR23 f g u v x.1 := by
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  obtain ⟨hu1, hu2⟩ := ax_derivs_of_phi (hu x.1 x.2) hu_ax
  obtain ⟨hv1, hv2⟩ := ax_derivs_of_phi (hv x.1 x.2) hv_ax
  have hv10 : fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis 0)) x.1 (e4Basis 1) =
      fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis 1)) x.1 (e4Basis 0) :=
    sndFDeriv_apply_comm (hv x.1 x.2) 1 0
  have hu10 : fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis 0)) x.1 (e4Basis 1) =
      fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis 1)) x.1 (e4Basis 0) :=
    sndFDeriv_apply_comm (hu x.1 x.2) 1 0
  have hu20 : fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis 0)) x.1 (e4Basis 2) =
      fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis 2)) x.1 (e4Basis 0) :=
    sndFDeriv_apply_comm (hu x.1 x.2) 2 0
  have hv21 : fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis 1)) x.1 (e4Basis 2) =
      fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis 2)) x.1 (e4Basis 1) :=
    sndFDeriv_apply_comm (hv x.1 x.2) 2 1
  have hu1' : coordDeriv u x.1 3 = 0 := hu1
  have hv1' : coordDeriv v x.1 3 = 0 := hv1
  have vec4_0 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl
  have vec4_1 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl
  have vec4_2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
  have vec4_3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl
  let d0inv : Fin 4 → ℝ := ![(-(f (x.1 1)))⁻¹, g (x.1 1), ((x.1 1) ^ 2)⁻¹,
    ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2)⁻¹]
  have heq_goal :
      (∑ i, riemannVarOfJet
        (Matrix.diagonal ![(-(f (x.1 1)))⁻¹, g (x.1 1), ((x.1 1) ^ 2)⁻¹,
          ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2)⁻¹])
        (Matrix.of (axialInv1 (u x.1 / (f (x.1 1) * (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2))
          (-(g (x.1 1) * v x.1) / ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2))))
        (wormholeJetD1 (g (x.1 1)) (deriv f (x.1 1)) (deriv g (x.1 1)) (x.1 1) (x.1 2))
        (axialJetD1 (fun p ↦ fderiv ℝ u x.1 (e4Basis p)) (fun p ↦ fderiv ℝ v x.1 (e4Basis p)))
        (wormholeJetD2 (g (x.1 1)) (deriv (deriv f) (x.1 1)) (deriv g (x.1 1))
          (deriv (deriv g) (x.1 1)) (x.1 1) (x.1 2))
        (axialJetD2 (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x.1 (e4Basis p₁))
          (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x.1 (e4Basis p₁)))
        i j 3 i) =
      ∑ i, riemannVarOfJet (Matrix.diagonal d0inv)
        (Matrix.of (axialInv1 (u x.1 / (f (x.1 1) * (x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2))
          (-(g (x.1 1) * v x.1) / ((x.1 1) ^ 2 * Real.sin (x.1 2) ^ 2))))
        (wormholeJetD1 (g (x.1 1)) (deriv f (x.1 1)) (deriv g (x.1 1)) (x.1 1) (x.1 2))
        (axialJetD1 (coordDeriv u x.1) (coordDeriv v x.1))
        (wormholeJetD2 (g (x.1 1)) (deriv (deriv f) (x.1 1)) (deriv g (x.1 1))
          (deriv (deriv g) (x.1 1)) (x.1 1) (x.1 2))
        (axialJetD2 (coordHess u x.1) (coordHess v x.1))
        i j 3 i := rfl
  rw [heq_goal]
  rcases hj with rfl | rfl | rfl <;>
    (rw [riemannVarOfJet_axial_eq hr.2.2.1 hr.2.2.2 hr.1 hr.2.1 hu1' hv1'];
     simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, axialDeltaR03_def, axialDeltaR13_def,
       axialDeltaR23_def, Fin.sum_univ_four, wormholeJetD1_apply, wormholeJetD2_apply,
       axialJetD2_apply, axialInv1_apply, wormholeGamma_zero,
       wormholeGamma_one, wormholeGamma_two, wormholeGamma_three, axialGamma1, coordDeriv,
       coordHess, hu2, hv2, vec4_0, vec4_1, vec4_2, vec4_3, and_self, and_true,
       true_and, and_false, or_self, or_false, false_or, or_true, add_zero, zero_add, sub_zero,
       zero_sub, mul_zero, zero_mul, neg_zero];
     try rw [hv10];
     try rw [hu10];
     try rw [hu20, hv21];
     field_simp [hr.2.2.1, hr.2.2.2, hr.1, hr.2.1]; ring)

/-- Exact first-order variation `δR_{tφ}` for any smooth axisymmetric perturbation `(u, v)`. -/
theorem hasDerivAt_ricci_axial_03 (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (hu_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ u z (e4Basis 3) = 0)
    (hv_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ v z (e4Basis 3) = 0) :
    let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    HasDerivAt (fun s ↦ leviCivitaRicci
        ((axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd).metric s) x (B 0) (B 3))
      (axialDeltaR03 f g u v x.1) 0 := by
  have hvar := axialMetricFamily_var_jet_eq U f g u v δ hδ hf hg hu hv hreg hnd x 0 3
  have hid := riemannVarOfJet_axial_col3 U f g u v hu hv hreg x hu_ax hv_ax 0 (Or.inl rfl)
  simp only [↓reduceIte] at hid
  simpa only [hid] using hvar

/-- Exact first-order variation `δR_{rφ}` for any smooth axisymmetric perturbation `(u, v)`. -/
theorem hasDerivAt_ricci_axial_13 (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (hu_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ u z (e4Basis 3) = 0)
    (hv_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ v z (e4Basis 3) = 0) :
    let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    HasDerivAt (fun s ↦ leviCivitaRicci
        ((axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd).metric s) x (B 1) (B 3))
      (axialDeltaR13 f g u v x.1) 0 := by
  have hvar := axialMetricFamily_var_jet_eq U f g u v δ hδ hf hg hu hv hreg hnd x 1 3
  have hid := riemannVarOfJet_axial_col3 U f g u v hu hv hreg x hu_ax hv_ax 1 (Or.inr (Or.inl rfl))
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hid
  simpa only [hid] using hvar

/-- Exact first-order variation `δR_{θφ}` for any smooth axisymmetric perturbation `(u, v)`. -/
theorem hasDerivAt_ricci_axial_23 (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (hu_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ u z (e4Basis 3) = 0)
    (hv_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ v z (e4Basis 3) = 0) :
    let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    HasDerivAt (fun s ↦ leviCivitaRicci
        ((axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd).metric s) x (B 2) (B 3))
      (axialDeltaR23 f g u v x.1) 0 := by
  have hvar := axialMetricFamily_var_jet_eq U f g u v δ hδ hf hg hu hv hreg hnd x 2 3
  have hid := riemannVarOfJet_axial_col3 U f g u v hu hv hreg x hu_ax hv_ax 2 (Or.inr (Or.inr rfl))
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hid
  simpa only [hid] using hvar

/-- Exact linearized Einstein tensor `δG_{jk} = δR_{jk} - (1/2) R^{(0)} h_{jk}` for every pair of
coordinate frame indices `j k : Fin 4` along an axisymmetric smooth axial perturbation `(u, v)`. -/
theorem hasDerivAt_einsteinTensor_axial (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (hu_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ u z (e4Basis 3) = 0)
    (hv_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ v z (e4Basis 3) = 0) (j k : Fin 4) :
    let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    let R0 := metricScalarCurvature (wormholeMetric U f g hf hg hreg) x
    HasDerivAt (fun s ↦ einsteinTensor
        ((axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd).metric s) x (B j) (B k))
      (if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) then axialDeltaR03 f g u v x.1 - 2⁻¹ * R0 * u x.1
      else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then
        axialDeltaR13 f g u v x.1 - 2⁻¹ * R0 * v x.1
      else if (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2) then axialDeltaR23 f g u v x.1
      else 0) 0 := by
  intro B R0
  set fam := axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd
  set G0 := wormholeMetric U f g hf hg hreg
  have hfn : (fun s ↦ einsteinTensor (fam.metric s) x (B j) (B k)) =
      fun s ↦ leviCivitaRicci (fam.metric s) x (B j) (B k) -
        2⁻¹ * metricScalarCurvature (fam.metric s) x * (fam.metric s) x (B j) (B k) := by
    funext s; exact einsteinTensor_apply (fam.metric s) x (B j) (B k)
  rw [hfn]
  have hsc := deriv_scalarCurvature_axial_eq_zero U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax
  have hg_d : HasDerivAt (fun s ↦ (fam.metric s) x (B j) (B k))
      (axialTensor U u v x (B j) (B k)) 0 := by
    have h1 : (fun s ↦ (fam.metric s) x (B j) (B k)) =
        fun s ↦ G0 x (B j) (B k) + bumpParam δ s * axialTensor U u v x (B j) (B k) := by
      funext s
      rw [axialMetricFamily_apply, axialFamilyAmbientBilin_def]
      dsimp only [G0]
      rw [wormholeMetric_apply, axialTensor_apply]
      let va : E4 := tangentSpaceOpenEquiv (I := I4) x (B j)
      let vb : E4 := tangentSpaceOpenEquiv (I := I4) x (B k)
      change (wormholeBilin f g x.1 + bumpParam δ s • axialBilin u v x.1) va vb =
        wormholeBilin f g x.1 va vb + bumpParam δ s * axialBilin u v x.1 va vb
      simp only [add_apply, smul_apply, smul_eq_mul]
    rw [h1]
    exact ((hasDerivAt_const 0 (G0 x (B j) (B k))).fun_add
      ((hasDerivAt_bumpParam_zero δ).mul_const (axialTensor U u v x (B j) (B k)))).congr_deriv
      (by rw [zero_add, one_mul])
  have hterm : HasDerivAt (fun s ↦ 2⁻¹ * metricScalarCurvature (fam.metric s) x *
      (fam.metric s) x (B j) (B k)) (2⁻¹ * R0 * axialTensor U u v x (B j) (B k)) 0 := by
    have hhalf := hsc.const_mul (2⁻¹ : ℝ)
    have hm := hhalf.mul hg_d
    have hsc0 : metricScalarCurvature (fam.metric 0) x = R0 := by
      rw [axialMetricFamily_metric_zero]
    rw [hsc0] at hm
    exact hm.congr_deriv (by simp [mul_zero, zero_mul, zero_add])
  have hric_symm (a b : Fin 4) (s : ℝ) :
      leviCivitaRicci (fam.metric s) x (B a) (B b) =
        leviCivitaRicci (fam.metric s) x (B b) (B a) := by
    have hcov : ContMDiffCovariantDerivative (fam.metric s).leviCivitaConnection ∞ :=
      (fam.metric s).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    rw [leviCivitaRicci_def]
    exact (fam.metric s).isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x (B a) (B b)
  have hax_val : axialTensor U u v x (B j) (B k) =
      if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) then u x.1
      else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then v x.1
      else 0 := by
    rw [axialTensor_apply, tangentSpaceOpenEquiv_basisAt_e4Basis,
      tangentSpaceOpenEquiv_basisAt_e4Basis, axialBilin_apply]
    fin_cases j <;> fin_cases k <;> simp
  have hric_d : HasDerivAt (fun s ↦ leviCivitaRicci (fam.metric s) x (B j) (B k))
      (if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) then axialDeltaR03 f g u v x.1
      else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then axialDeltaR13 f g u v x.1
      else if (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2) then axialDeltaR23 f g u v x.1
      else 0) 0 := by
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq]
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_03 U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_13 U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
    · exact hasDerivAt_ricci_axial_23 U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax
    · have hsymm : (fun s ↦ leviCivitaRicci (fam.metric s) x (B 3) (B 0)) =
          fun s ↦ leviCivitaRicci (fam.metric s) x (B 0) (B 3) := funext (hric_symm 3 0)
      rw [hsymm]
      exact hasDerivAt_ricci_axial_03 U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax
    · have hsymm : (fun s ↦ leviCivitaRicci (fam.metric s) x (B 3) (B 1)) =
          fun s ↦ leviCivitaRicci (fam.metric s) x (B 1) (B 3) := funext (hric_symm 3 1)
      rw [hsymm]
      exact hasDerivAt_ricci_axial_13 U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax
    · have hsymm : (fun s ↦ leviCivitaRicci (fam.metric s) x (B 3) (B 2)) =
          fun s ↦ leviCivitaRicci (fam.metric s) x (B 2) (B 3) := funext (hric_symm 3 2)
      rw [hsymm]
      exact hasDerivAt_ricci_axial_23 U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax
    · exact hasDerivAt_ricci_axial_sameParity U f g u v δ hδ hf hg hu hv hreg hnd x hu_ax hv_ax rfl
  have hsub := hric_d.sub hterm
  rw [hax_val] at hsub
  refine hsub.congr_deriv ?_
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp

end Papers.arxiv_2605_03025
