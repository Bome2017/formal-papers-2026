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

public import Papers.arxiv_2605_03025.SpacetimeGeometry

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Field
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Explicit Christoffel Symbols, Ricci Curvature, Scalar Curvature, and Einstein Operator

Computes the exact coordinate jets, Christoffel symbols, Ricci tensor components, scalar curvature
`R`, and mixed Einstein tensor components `G^μ_ν` of the static spherically symmetric metric
`wormholeMetric` on `U : Opens E4`.

## Main declarations

- `wormholeJetD1`, `wormholeJetD2`, `wormholeGamma`, `RadialJetAt`: coordinate jet data and
  Christoffel symbol formulas for `ds² = -f(r) dt² + g(r)⁻¹ dr² + r² (dθ² + sin² θ dφ²)`.
- `ricci_wormholeMetric`, `scalarCurvature_wormholeMetric`: intrinsic Levi-Civita Ricci and scalar
  curvature formulas of `wormholeMetric`.
- `einsteinOp_tt`, `einsteinOp_tt_shape`, `einsteinOp_rr`, `einsteinOp_thetatheta`,
  `einsteinOp_phiphi_eq_thetatheta`, `einsteinOp_offDiag`: exact mixed Einstein tensor components
  `G^μ_ν` for `wormholeMetric` and its shape-function form `g(r) = 1 - b(r) / r`.

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 2 (`\label{sec-2}`,
`main.tex:84–96`): Einstein tensor and scalar curvature equations underlying
`\label{wormhole metric ansatz}` (`main.tex:86–88`) and `b = 2M`, `R = 0` (`main.tex:95`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Module Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. First and Second Coordinate Jets of `wormholeBilin` -/

private def fin4Vec {α : Type*} (a0 a1 a2 a3 : α) (i : Fin 4) : α :=
  if i.1 = 0 then a0 else if i.1 = 1 then a1 else if i.1 = 2 then a2 else a3

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private def diag4Mat {α : Type*} [Zero α] (a0 a1 a2 a3 : α) (u v : Fin 4) : α :=
  fin4Vec
    (fin4Vec a0 0 0 0 v)
    (fin4Vec 0 a1 0 0 v)
    (fin4Vec 0 0 a2 0 v)
    (fin4Vec 0 0 0 a3 v)
    u

/-- Exact first coordinate derivatives `∂_q g_{uv}` of `wormholeBilin` at radial/polar values
`(g₀, f', g', r, θ)`. -/
def wormholeJetD1 (g0 f' g' r θ : ℝ) (q u v : Fin 4) : ℝ :=
  fin4Vec
    0
    (diag4Mat (-f') (-g' / g0 ^ 2) (2 * r) (2 * r * Real.sin θ ^ 2) u v)
    (diag4Mat 0 0 0 (2 * r ^ 2 * Real.sin θ * Real.cos θ) u v)
    0
    q

/-- Exact second coordinate derivatives `∂_m ∂_q g_{uv}` of `wormholeBilin` at `(g₀, f'',
g', g'', r, θ)`. -/
def wormholeJetD2 (g0 f'' g' g'' r θ : ℝ) (m q u v : Fin 4) : ℝ :=
  fin4Vec
    0
    (fin4Vec
      0
      (diag4Mat (-f'') ((2 * g' ^ 2 - g0 * g'') / g0 ^ 3) 2 (2 * Real.sin θ ^ 2) u v)
      (diag4Mat 0 0 0 (4 * r * Real.sin θ * Real.cos θ) u v)
      0
      q)
    (fin4Vec
      0
      (diag4Mat 0 0 0 (4 * r * Real.sin θ * Real.cos θ) u v)
      (diag4Mat 0 0 0 (2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) u v)
      0
      q)
    0
    m

/-- Component evaluation lemma for `wormholeJetD1`. -/
theorem wormholeJetD1_apply (g0 f' g' r θ : ℝ) (q u v : Fin 4) :
    wormholeJetD1 g0 f' g' r θ q u v =
      if q = 1 then
        if u = 0 ∧ v = 0 then -f'
        else if u = 1 ∧ v = 1 then -g' / g0 ^ 2
        else if u = 2 ∧ v = 2 then 2 * r
        else if u = 3 ∧ v = 3 then 2 * r * Real.sin θ ^ 2
        else 0
      else if q = 2 ∧ u = 3 ∧ v = 3 then 2 * r ^ 2 * Real.sin θ * Real.cos θ
      else 0 := by
  fin_cases q <;> fin_cases u <;> fin_cases v <;> rfl

/-- Component evaluation lemma for `wormholeJetD2`. -/
theorem wormholeJetD2_apply (g0 f'' g' g'' r θ : ℝ) (m q u v : Fin 4) :
    wormholeJetD2 g0 f'' g' g'' r θ m q u v =
      if m = 1 ∧ q = 1 then
        if u = 0 ∧ v = 0 then -f''
        else if u = 1 ∧ v = 1 then (2 * g' ^ 2 - g0 * g'') / g0 ^ 3
        else if u = 2 ∧ v = 2 then 2
        else if u = 3 ∧ v = 3 then 2 * Real.sin θ ^ 2
        else 0
      else if ((m = 1 ∧ q = 2) ∨ (m = 2 ∧ q = 1)) ∧ u = 3 ∧ v = 3 then
        4 * r * Real.sin θ * Real.cos θ
      else if m = 2 ∧ q = 2 ∧ u = 3 ∧ v = 3 then
        2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
      else 0 := by
  fin_cases m <;> fin_cases q <;> fin_cases u <;> fin_cases v <;> rfl

/-- Bundle of first- and second-order radial derivative data for a smooth radial function `f` at
`r : ℝ`. -/
structure RadialJetAt (f : ℝ → ℝ) (r f' f'' : ℝ) : Prop where
  hasDerivAt_self : HasDerivAt f f' r
  eventually_diff : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f s
  hasDerivAt_deriv : HasDerivAt (deriv f) f'' r

lemma radialJetAt_of_contDiffAt {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ ∞ f r) :
    RadialJetAt f r (deriv f r) (deriv (deriv f) r) where
  hasDerivAt_self := (hf.differentiableAt (by simp)).hasDerivAt
  eventually_diff := by
    have h1 : ContDiffAt ℝ (1 : ℕ∞ω) f r := hf.of_le (by simp)
    exact (h1.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by simp)
  hasDerivAt_deriv := by
    have h : ContDiffAt ℝ (1 : ℕ∞ω) (deriv f) r := hf.derivWithin (by simp)
    exact (h.differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_neg_deriv_div_sq {g : ℝ → ℝ} {r g' g'' : ℝ}
    (hg : RadialJetAt g r g' g'') (hg0 : g r ≠ 0) :
    HasDerivAt (fun s ↦ -deriv g s / g s ^ 2) ((2 * g' ^ 2 - g r * g'') / g r ^ 3) r := by
  have hnum : HasDerivAt (fun s ↦ -deriv g s) (-g'') r := hg.hasDerivAt_deriv.neg
  have hden : HasDerivAt (fun s ↦ g s ^ 2) (2 * g r * g') r := by
    have hp := hg.hasDerivAt_self.fun_pow 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using hp
  have hq := hnum.fun_div hden (pow_ne_zero 2 hg0)
  rw [hg.hasDerivAt_self.deriv] at hq
  refine hq.congr_deriv ?_
  field_simp [hg0]
  ring

private lemma hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
  have h := (Real.hasDerivAt_sin θ).fun_pow 2
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

private lemma hasDerivAt_sin_mul_cos (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.sin s * Real.cos s)
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) θ := by
  have h := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
  convert h using 1
  ring

private lemma wormholeBilin_offDiag {f g : ℝ → ℝ} {u v : Fin 4} (huv : u ≠ v) (z : E4) :
    wormholeBilin f g z (e4Basis u) (e4Basis v) = 0 := by
  fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | simp [wormholeBilin_apply]

private lemma wormholeJetD1_offDiag {g0 f' g' r θ : ℝ} {q u v : Fin 4} (huv : u ≠ v) :
    wormholeJetD1 g0 f' g' r θ q u v = 0 := by
  fin_cases u <;> fin_cases v <;> first
    | exact (huv rfl).elim
    | (fin_cases q <;> rfl)

private lemma wormholeJetD2_offDiag {g0 f'' g' g'' r θ : ℝ} {m q u v : Fin 4}
    (huv : u ≠ v) :
    wormholeJetD2 g0 f'' g' g'' r θ m q u v = 0 := by
  fin_cases u <;> fin_cases v <;> first
    | exact (huv rfl).elim
    | (fin_cases m <;> fin_cases q <;> rfl)

private lemma fderiv_zero_basis (x : E4) (m : Fin 4) :
    fderiv ℝ (fun _ : E4 ↦ (0 : ℝ)) x (e4Basis m) = 0 := by
  simp

private lemma hasFDerivAt_coord (k : Fin 4) (x : E4) :
    HasFDerivAt (fun z : E4 ↦ z k) (coordCLM k) x := by
  have h : (fun z : E4 ↦ z k) = coordCLM k := by
    funext z; exact (coordCLM_apply k z).symm
  rw [h]
  exact (coordCLM k).hasFDerivAt

private lemma continuousAt_coord (k : Fin 4) (x : E4) :
    ContinuousAt (fun z : E4 ↦ z k) x :=
  (hasFDerivAt_coord k x).continuousAt

private lemma hasFDerivAt_comp_coord {h : ℝ → ℝ} {h' : ℝ} (k : Fin 4) (x : E4)
    (hh : HasDerivAt h h' (x k)) :
    HasFDerivAt (fun z : E4 ↦ h (z k))
      ((ContinuousLinearMap.toSpanSingleton ℝ h').comp (coordCLM k)) x :=
  hh.hasFDerivAt.comp x (hasFDerivAt_coord k x)

theorem fderiv_wormholeBilin_eq_wormholeJetD1 {f g : ℝ → ℝ} {x : E4} {f' g' : ℝ}
    (hf : HasDerivAt f f' (x 1)) (hg : HasDerivAt g g' (x 1)) (hg0 : g (x 1) ≠ 0)
    (q u v : Fin 4) :
    fderiv ℝ (fun z : E4 ↦ wormholeBilin f g z (e4Basis u) (e4Basis v)) x (e4Basis q) =
      wormholeJetD1 (g (x 1)) f' g' (x 1) (x 2) q u v := by
  by_cases huv : u = v
  · subst huv
    rcases fin4_cases u with rfl | rfl | rfl | rfl
    · have hfn : (fun z : E4 ↦ wormholeBilin f g z (e4Basis 0) (e4Basis 0)) =
          fun z ↦ (-f (z 1)) := by
        funext z; simp [wormholeBilin_apply]
      rw [hfn, fderiv_comp_coordCLM hf.fun_neg q]
      fin_cases q <;> dsimp [wormholeJetD1, diag4Mat, fin4Vec]
    · have hfn : (fun z : E4 ↦ wormholeBilin f g z (e4Basis 1) (e4Basis 1)) =
          fun z ↦ (g (z 1))⁻¹ := by
        funext z; simp [wormholeBilin_apply]
      have hinv : HasDerivAt (fun s ↦ (g s)⁻¹) (-g' / g (x 1) ^ 2) (x 1) := by
        simpa [div_eq_mul_inv] using hg.fun_inv hg0
      rw [hfn, fderiv_comp_coordCLM hinv q]
      fin_cases q <;> dsimp [wormholeJetD1, diag4Mat, fin4Vec]
    · have hfn : (fun z : E4 ↦ wormholeBilin f g z (e4Basis 2) (e4Basis 2)) =
          fun z ↦ (z 1) ^ 2 := by
        funext z; simp [wormholeBilin_apply]
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
        simpa using (hasDerivAt_id' (x 1)).fun_pow 2
      rw [hfn, fderiv_comp_coordCLM hp q]
      fin_cases q <;> dsimp [wormholeJetD1, diag4Mat, fin4Vec]
    · have hfn : (fun z : E4 ↦ wormholeBilin f g z (e4Basis 3) (e4Basis 3)) =
          fun z ↦ (z 1) ^ 2 * Real.sin (z 2) ^ 2 := by
        funext z; simp [wormholeBilin_apply]
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
        simpa using (hasDerivAt_id' (x 1)).fun_pow 2
      have h2 := hasDerivAt_sin_sq (x 2)
      have hf1 := hasFDerivAt_comp_coord 1 x h1
      have hf2 := hasFDerivAt_comp_coord 2 x h2
      rw [hfn, (hf1.fun_mul hf2).fderiv]
      fin_cases q <;>
        simp [wormholeJetD1, diag4Mat, fin4Vec,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] <;> ring
  · have hfn : (fun z : E4 ↦ wormholeBilin f g z (e4Basis u) (e4Basis v)) = fun _ ↦ 0 := by
      funext z; exact wormholeBilin_offDiag huv z
    rw [hfn, fderiv_zero_basis, wormholeJetD1_offDiag huv]

private lemma wormholeBilin_jetD1_eventuallyEq {f g : ℝ → ℝ} {x : E4}
    {f' f'' g' g'' : ℝ} (hf : RadialJetAt f (x 1) f' f'')
    (hg : RadialJetAt g (x 1) g' g'') (hg0 : g (x 1) ≠ 0) (q u v : Fin 4) :
    (fun z : E4 ↦ fderiv ℝ (fun z' ↦ wormholeBilin f g z' (e4Basis u) (e4Basis v)) z
        (e4Basis q)) =ᶠ[𝓝 x]
      (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1)) (z 1) (z 2) q u v) := by
  have hg_cont : ContinuousAt (fun z : E4 ↦ g (z 1)) x :=
    ContinuousAt.comp (g := g) hg.hasDerivAt_self.continuousAt (continuousAt_coord 1 x)
  have hg_ne : ∀ᶠ z in 𝓝 x, g (z 1) ≠ 0 := hg_cont.eventually_ne hg0
  have hf_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f (z 1) :=
    (continuousAt_coord 1 x).eventually hf.eventually_diff
  have hg_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g (z 1) :=
    (continuousAt_coord 1 x).eventually hg.eventually_diff
  filter_upwards [hg_ne, hf_ev, hg_ev] with z hgz hfz hgz_diff
  exact fderiv_wormholeBilin_eq_wormholeJetD1 hfz.hasDerivAt hgz_diff.hasDerivAt hgz q u v

private lemma fderiv_wormholeJetD1_diag3 {f g : ℝ → ℝ} {x : E4} (m q : Fin 4) :
    fderiv ℝ (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
        (z 1) (z 2) q 3 3) x (e4Basis m) =
      wormholeJetD2 (g (x 1)) (deriv (deriv f) (x 1)) (deriv g (x 1))
        (deriv (deriv g) (x 1)) (x 1) (x 2) m q 3 3 := by
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · have hfn : (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
        (z 1) (z 2) 0 3 3) = fun _ ↦ 0 := rfl
    rw [hfn, fderiv_zero_basis]
    fin_cases m <;> rfl
  · have hfn : (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
        (z 1) (z 2) 1 3 3) = fun z ↦ 2 * z 1 * Real.sin (z 2) ^ 2 := by
      funext z; rfl
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (x 1) := by
      simpa using (hasDerivAt_id' (x 1)).const_mul 2
    have h2 := hasDerivAt_sin_sq (x 2)
    have hf1 := hasFDerivAt_comp_coord 1 x h1
    have hf2 := hasFDerivAt_comp_coord 2 x h2
    rw [hfn, (hf1.fun_mul hf2).fderiv]
    fin_cases m <;>
      simp [wormholeJetD2, diag4Mat, fin4Vec,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] <;> ring
  · have hfn : (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
        (z 1) (z 2) 2 3 3) =
        fun z ↦ 2 * (z 1) ^ 2 * (Real.sin (z 2) * Real.cos (z 2)) := by
      funext z; dsimp [wormholeJetD1, diag4Mat, fin4Vec]; ring
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * x 1) (x 1) := by
      convert ((hasDerivAt_id' (x 1)).fun_pow 2).const_mul 2 using 1
      ring
    have h2 := hasDerivAt_sin_mul_cos (x 2)
    have hf1 := hasFDerivAt_comp_coord 1 x h1
    have hf2 := hasFDerivAt_comp_coord 2 x h2
    rw [hfn, (hf1.fun_mul hf2).fderiv]
    (fin_cases m <;>
      simp [wormholeJetD2, diag4Mat, fin4Vec,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]); ring
  · have hfn : (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
        (z 1) (z 2) 3 3 3) = fun _ ↦ 0 := rfl
    rw [hfn, fderiv_zero_basis]
    fin_cases m <;> rfl

theorem fderiv_fderiv_wormholeBilin_eq_wormholeJetD2 {f g : ℝ → ℝ} {x : E4}
    {f' f'' g' g'' : ℝ} (hf : RadialJetAt f (x 1) f' f'')
    (hg : RadialJetAt g (x 1) g' g'') (hg0 : g (x 1) ≠ 0) (m q u v : Fin 4) :
    fderiv ℝ (fun z : E4 ↦ fderiv ℝ
        (fun z' : E4 ↦ wormholeBilin f g z' (e4Basis u) (e4Basis v)) z (e4Basis q)) x
      (e4Basis m) = wormholeJetD2 (g (x 1)) f'' g' g'' (x 1) (x 2) m q u v := by
  rw [(wormholeBilin_jetD1_eventuallyEq hf hg hg0 q u v).fderiv_eq]
  by_cases huv : u = v
  · subst huv
    rcases fin4_cases u with rfl | rfl | rfl | rfl
    · rcases fin4_cases q with rfl | rfl | rfl | rfl
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 0 0 0) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
      · have hd : HasDerivAt (fun s ↦ -deriv f s) (-f'') (x 1) := hf.hasDerivAt_deriv.neg
        rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 1 0 0) = fun z ↦ -deriv f (z 1) from rfl, fderiv_comp_coordCLM hd m]
        fin_cases m <;> dsimp [wormholeJetD2, diag4Mat, fin4Vec]
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 2 0 0) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 3 0 0) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
    · rcases fin4_cases q with rfl | rfl | rfl | rfl
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 0 1 1) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
      · have hd := hasDerivAt_neg_deriv_div_sq hg hg0
        rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 1 1 1) = fun z ↦ -deriv g (z 1) / g (z 1) ^ 2 from rfl,
          fderiv_comp_coordCLM hd m]
        fin_cases m <;> dsimp [wormholeJetD2, diag4Mat, fin4Vec]
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 2 1 1) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 3 1 1) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
    · rcases fin4_cases q with rfl | rfl | rfl | rfl
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 0 2 2) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
      · have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (x 1) := by
          simpa using (hasDerivAt_id (x 1)).const_mul 2
        rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 1 2 2) = fun z ↦ 2 * z 1 from rfl, fderiv_comp_coordCLM hd m]
        fin_cases m <;> dsimp [wormholeJetD2, diag4Mat, fin4Vec]
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 2 2 2) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
      · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
            (z 1) (z 2) 3 2 2) = fun _ ↦ 0 from rfl, fderiv_zero_basis]
        fin_cases m <;> rfl
    · rw [fderiv_wormholeJetD1_diag3 m q]
      fin_cases m <;> fin_cases q <;> rfl
  · rw [show (fun z : E4 ↦ wormholeJetD1 (g (z 1)) (deriv f (z 1)) (deriv g (z 1))
        (z 1) (z 2) q u v) = fun _ ↦ 0 from funext fun _ ↦ wormholeJetD1_offDiag huv,
      fderiv_zero_basis, wormholeJetD2_offDiag huv]

/-! ### 2. Explicit Christoffel Symbols and Curvature of `wormholeMetric` -/

/-- Explicit Christoffel symbols `Γ^k_{ij}` of the static spherically symmetric metric
`ds² = -f(r) dt² + g(r)⁻¹ dr² + r² (dθ² + sin² θ dφ²)`. -/
def wormholeGamma (f0 g0 f' g' r θ : ℝ) (i j k : Fin 4) : ℝ :=
  fin4Vec
    (fin4Vec (fin4Vec 0 (f' / (2 * f0)) 0 0 j) (fin4Vec (f' / (2 * f0)) 0 0 0 j) 0 0 i)
    (fin4Vec
      (fin4Vec (g0 * f' / 2) 0 0 0 j)
      (fin4Vec 0 (-g' / (2 * g0)) 0 0 j)
      (fin4Vec 0 0 (-g0 * r) 0 j)
      (fin4Vec 0 0 0 (-g0 * r * Real.sin θ ^ 2) j)
      i)
    (fin4Vec
      0
      (fin4Vec 0 0 (r⁻¹) 0 j)
      (fin4Vec 0 (r⁻¹) 0 0 j)
      (fin4Vec 0 0 0 (-(Real.sin θ * Real.cos θ)) j)
      i)
    (fin4Vec
      0
      (fin4Vec 0 0 0 (r⁻¹) j)
      (fin4Vec 0 0 0 (Real.cos θ / Real.sin θ) j)
      (fin4Vec 0 (r⁻¹) (Real.cos θ / Real.sin θ) 0 j)
      i)
    k

/-- `t`-Christoffel symbol components `wormholeGamma ... i j 0`. -/
theorem wormholeGamma_zero (f0 g0 f' g' r θ : ℝ) (i j : Fin 4) :
    wormholeGamma f0 g0 f' g' r θ i j 0 =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then f' / (2 * f0) else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `r`-Christoffel symbol components `wormholeGamma ... i j 1`. -/
theorem wormholeGamma_one (f0 g0 f' g' r θ : ℝ) (i j : Fin 4) :
    wormholeGamma f0 g0 f' g' r θ i j 1 =
      if i = 0 ∧ j = 0 then g0 * f' / 2
      else if i = 1 ∧ j = 1 then -g' / (2 * g0)
      else if i = 2 ∧ j = 2 then -g0 * r
      else if i = 3 ∧ j = 3 then -g0 * r * Real.sin θ ^ 2
      else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `θ`-Christoffel symbol components `wormholeGamma ... i j 2`. -/
theorem wormholeGamma_two (f0 g0 f' g' r θ : ℝ) (i j : Fin 4) :
    wormholeGamma f0 g0 f' g' r θ i j 2 =
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then r⁻¹
      else if i = 3 ∧ j = 3 then -(Real.sin θ * Real.cos θ)
      else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `φ`-Christoffel symbol components `wormholeGamma ... i j 3`. -/
theorem wormholeGamma_three (f0 g0 f' g' r θ : ℝ) (i j : Fin 4) :
    wormholeGamma f0 g0 f' g' r θ i j 3 =
      if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then r⁻¹
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then Real.cos θ / Real.sin θ
      else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private def wormholeGammaDeriv (f0 g0 f' f'' g' g'' r θ : ℝ) (m i j k : Fin 4) : ℝ :=
  fin4Vec
    0
    (fin4Vec
      (fin4Vec (fin4Vec 0 ((f0 * f'' - f' ^ 2) / (2 * f0 ^ 2)) 0 0 j)
        (fin4Vec ((f0 * f'' - f' ^ 2) / (2 * f0 ^ 2)) 0 0 0 j) 0 0 i)
      (fin4Vec
        (fin4Vec ((g' * f' + g0 * f'') / 2) 0 0 0 j)
        (fin4Vec 0 ((g' ^ 2 - g0 * g'') / (2 * g0 ^ 2)) 0 0 j)
        (fin4Vec 0 0 (-(g' * r + g0)) 0 j)
        (fin4Vec 0 0 0 (-(g' * r + g0) * Real.sin θ ^ 2) j)
        i)
      (fin4Vec
        0
        (fin4Vec 0 0 (-(r ^ 2)⁻¹) 0 j)
        (fin4Vec 0 (-(r ^ 2)⁻¹) 0 0 j)
        0
        i)
      (fin4Vec
        0
        (fin4Vec 0 0 0 (-(r ^ 2)⁻¹) j)
        0
        (fin4Vec 0 (-(r ^ 2)⁻¹) 0 0 j)
        i)
      k)
    (fin4Vec
      0
      (fin4Vec 0 0 0 (fin4Vec 0 0 0 (-2 * g0 * r * Real.sin θ * Real.cos θ) j) i)
      (fin4Vec 0 0 0 (fin4Vec 0 0 0 (-(Real.cos θ ^ 2 - Real.sin θ ^ 2)) j) i)
      (fin4Vec
        0
        0
        (fin4Vec 0 0 0 (-((Real.sin θ) ^ 2)⁻¹) j)
        (fin4Vec 0 0 (-((Real.sin θ) ^ 2)⁻¹) 0 j)
        i)
      k)
    0
    m

private lemma matrix_inv_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ q, d q ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal d⁻¹ :=
  Matrix.inv_eq_right_inv (by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Pi.inv_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (hd i)
    · rfl)

private lemma christoffelOfJet_diagonal {d : Fin 4 → ℝ} (hd : ∀ q, d q ≠ 0)
    (dg : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) :
    christoffelOfJet (Matrix.diagonal d) dg i j k =
      2⁻¹ * (d k)⁻¹ * (dg i j k + dg j i k - dg k i j) := by
  rw [christoffelOfJet_def, matrix_inv_diagonal d hd]
  simp only [Matrix.diagonal_apply, Pi.inv_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma christoffelDerivOfJet_diagonal {d : Fin 4 → ℝ} (hd : ∀ q, d q ≠ 0)
    (dg : Fin 4 → Fin 4 → Fin 4 → ℝ) (ddg : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (m i j k : Fin 4) :
    christoffelDerivOfJet (Matrix.diagonal d) dg ddg m i j k =
      (d k)⁻¹ * (2⁻¹ * (ddg m i j k + ddg m j i k - ddg m k i j) -
        ∑ q : Fin 4, dg m q k * christoffelOfJet (Matrix.diagonal d) dg i j q) := by
  rw [christoffelDerivOfJet_def, matrix_inv_diagonal d hd]
  simp only [Matrix.diagonal_apply, Pi.inv_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma diag_wormhole_ne_zero {f0 g0 r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (q : Fin 4) :
    (![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] : Fin 4 → ℝ) q ≠ 0 := by
  fin_cases q
  · exact neg_ne_zero.mpr hf0
  · exact inv_ne_zero hg0
  · exact pow_ne_zero 2 hr
  · exact mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hsin)

private lemma inv_diag_wormhole (f0 g0 r θ : ℝ) (k : Fin 4) :
    ((![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] : Fin 4 → ℝ) k)⁻¹ =
      fin4Vec (-f0)⁻¹ g0 (r ^ 2)⁻¹ (r ^ 2 * Real.sin θ ^ 2)⁻¹ k := by
  fin_cases k <;> simp [fin4Vec]

private lemma christoffelOfJet_wormhole_k (k : Fin 4) {f0 g0 f' g' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (i j : Fin 4) :
    christoffelOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
      (wormholeJetD1 g0 f' g' r θ) i j k = wormholeGamma f0 g0 f' g' r θ i j k := by
  rw [christoffelOfJet_diagonal (diag_wormhole_ne_zero hf0 hg0 hr hsin), inv_diag_wormhole]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    dsimp [wormholeJetD1, wormholeGamma, diag4Mat, fin4Vec] <;>
    field [hf0, hg0, hr, hsin]

/-- Identification of `christoffelOfJet` for `wormholeBilin` with `wormholeGamma`. -/
theorem christoffelOfJet_wormhole {f0 g0 f' g' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (i j k : Fin 4) :
    christoffelOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
      (wormholeJetD1 g0 f' g' r θ) i j k = wormholeGamma f0 g0 f' g' r θ i j k :=
  christoffelOfJet_wormhole_k k hf0 hg0 hr hsin i j

private lemma christoffelDerivOfJet_wormhole_m1 (k : Fin 4) {f0 g0 f' f'' g' g'' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (i j : Fin 4) :
    christoffelDerivOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
      (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) 1 i j k =
      wormholeGammaDeriv f0 g0 f' f'' g' g'' r θ 1 i j k := by
  rw [christoffelDerivOfJet_diagonal (diag_wormhole_ne_zero hf0 hg0 hr hsin), inv_diag_wormhole]
  simp only [christoffelOfJet_wormhole_k _ hf0 hg0 hr hsin, Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    dsimp [wormholeJetD1, wormholeJetD2, wormholeGamma, wormholeGammaDeriv, diag4Mat, fin4Vec] <;>
    field [hf0, hg0, hr, hsin]

private lemma christoffelDerivOfJet_wormhole_m2 (k : Fin 4) {f0 g0 f' f'' g' g'' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (i j : Fin 4) :
    christoffelDerivOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
      (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) 2 i j k =
      wormholeGammaDeriv f0 g0 f' f'' g' g'' r θ 2 i j k := by
  rw [christoffelDerivOfJet_diagonal (diag_wormhole_ne_zero hf0 hg0 hr hsin), inv_diag_wormhole]
  simp only [christoffelOfJet_wormhole_k _ hf0 hg0 hr hsin, Fin.sum_univ_four]
  have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    dsimp [wormholeJetD1, wormholeJetD2, wormholeGamma, wormholeGammaDeriv, diag4Mat, fin4Vec] <;>
    (simp only [inv_eq_one_div]; field_simp [hf0, hg0, hr, hsin]; (try rw [hsc]); ring)

private lemma christoffelDerivOfJet_wormhole_m03 (m : Fin 4) (hm : m = 0 ∨ m = 3)
    {f0 g0 f' f'' g' g'' r θ : ℝ} (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin θ ≠ 0) (i j k : Fin 4) :
    christoffelDerivOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
      (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) m i j k =
      wormholeGammaDeriv f0 g0 f' f'' g' g'' r θ m i j k := by
  rw [christoffelDerivOfJet_diagonal (diag_wormhole_ne_zero hf0 hg0 hr hsin), inv_diag_wormhole]
  simp only [christoffelOfJet_wormhole_k _ hf0 hg0 hr hsin, Fin.sum_univ_four]
  rcases hm with rfl | rfl <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    dsimp [wormholeJetD1, wormholeJetD2, wormholeGammaDeriv, diag4Mat, fin4Vec] <;> ring

private lemma christoffelDerivOfJet_wormhole {f0 g0 f' f'' g' g'' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (m i j k : Fin 4) :
    christoffelDerivOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
      (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) m i j k =
      wormholeGammaDeriv f0 g0 f' f'' g' g'' r θ m i j k := by
  fin_cases m
  · exact christoffelDerivOfJet_wormhole_m03 0 (Or.inl rfl) hf0 hg0 hr hsin i j k
  · exact christoffelDerivOfJet_wormhole_m1 k hf0 hg0 hr hsin i j
  · exact christoffelDerivOfJet_wormhole_m2 k hf0 hg0 hr hsin i j
  · exact christoffelDerivOfJet_wormhole_m03 3 (Or.inr rfl) hf0 hg0 hr hsin i j k

private def wormholeRicciFormula (f0 g0 f' f'' g' r θ : ℝ) (j k : Fin 4) : ℝ :=
  diag4Mat
    (g0 * f'' / 2 + g' * f' / 4 - g0 * f' ^ 2 / (4 * f0) + g0 * f' / r)
    (-f'' / (2 * f0) + f' ^ 2 / (4 * f0 ^ 2) - f' * g' / (4 * f0 * g0) - g' / (r * g0))
    (1 - g0 - r * (g' + g0 * f' / f0) / 2)
    ((1 - g0 - r * (g' + g0 * f' / f0) / 2) * Real.sin θ ^ 2)
    j k

private lemma ricci_wormhole_jet_expand {f0 g0 f' f'' g' g'' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (j k : Fin 4) :
    ∑ i : Fin 4, riemannOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
        (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) i j k i =
      ∑ i : Fin 4,
        (wormholeGammaDeriv f0 g0 f' f'' g' g'' r θ i j k i -
            wormholeGammaDeriv f0 g0 f' f'' g' g'' r θ j i k i +
          ∑ m : Fin 4,
            (wormholeGamma f0 g0 f' g' r θ j k m * wormholeGamma f0 g0 f' g' r θ i m i -
              wormholeGamma f0 g0 f' g' r θ i k m * wormholeGamma f0 g0 f' g' r θ j m i)) := by
  simp only [riemannOfJet_def, christoffelDerivOfJet_wormhole hf0 hg0 hr hsin,
    christoffelOfJet_wormhole_k _ hf0 hg0 hr hsin]

private lemma ricci_wormhole_jet_diag (j : Fin 4) {f0 g0 f' f'' g' g'' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    ∑ i : Fin 4, riemannOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
        (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) i j j i =
      wormholeRicciFormula f0 g0 f' f'' g' r θ j j := by
  rw [ricci_wormhole_jet_expand hf0 hg0 hr hsin j j]
  simp only [Fin.sum_univ_four]
  have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  fin_cases j <;>
    dsimp [wormholeGamma, wormholeGammaDeriv, wormholeRicciFormula, diag4Mat, fin4Vec] <;>
    (simp only [inv_eq_one_div]; field_simp [hf0, hg0, hr, hsin];
      (try rw [hsc]); ring)

private lemma ricci_wormhole_jet_offDiag {f0 g0 f' f'' g' g'' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0)
    {j k : Fin 4} (hjk : j ≠ k) :
    ∑ i : Fin 4, riemannOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
        (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) i j k i =
      wormholeRicciFormula f0 g0 f' f'' g' r θ j k := by
  rw [ricci_wormhole_jet_expand hf0 hg0 hr hsin j k]
  simp only [Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> first
    | exact (hjk rfl).elim
    | (dsimp [wormholeGamma, wormholeGammaDeriv, wormholeRicciFormula, diag4Mat, fin4Vec]; ring)

private lemma ricci_wormhole_jet {f0 g0 f' f'' g' g'' r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (j k : Fin 4) :
    ∑ i : Fin 4, riemannOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
        (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) i j k i =
      Matrix.diagonal
        ![g0 * f'' / 2 + g' * f' / 4 - g0 * f' ^ 2 / (4 * f0) + g0 * f' / r,
          -f'' / (2 * f0) + f' ^ 2 / (4 * f0 ^ 2) - f' * g' / (4 * f0 * g0) - g' / (r * g0),
          1 - g0 - r * (g' + g0 * f' / f0) / 2,
          (1 - g0 - r * (g' + g0 * f' / f0) / 2) * Real.sin θ ^ 2] j k := by
  have h1 : ∑ i : Fin 4, riemannOfJet (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2])
      (wormholeJetD1 g0 f' g' r θ) (wormholeJetD2 g0 f'' g' g'' r θ) i j k i =
      wormholeRicciFormula f0 g0 f' f'' g' r θ j k := by
    by_cases hjk : j = k
    · subst hjk; exact ricci_wormhole_jet_diag j hf0 hg0 hr hsin
    · exact ricci_wormhole_jet_offDiag hf0 hg0 hr hsin hjk
  rw [h1]
  fin_cases j <;> fin_cases k <;> simp [wormholeRicciFormula, diag4Mat, fin4Vec]

/-- Explicit Levi-Civita Ricci tensor components of `wormholeMetric` in the coordinate chart frame
`basisAt e4Basis`. -/
theorem ricci_wormholeMetric (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) (j k : Fin 4) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    let θ := (x : E4) 2
    let f0 := f r
    let g0 := g r
    let f' := deriv f r
    let f'' := deriv (deriv f) r
    let g' := deriv g r
    leviCivitaRicci (wormholeMetric U f g hf hg hreg) x (B j) (B k) =
      Matrix.diagonal
        ![g0 * f'' / 2 + g' * f' / 4 - g0 * f' ^ 2 / (4 * f0) + g0 * f' / r,
          -f'' / (2 * f0) + f' ^ 2 / (4 * f0 ^ 2) - f' * g' / (4 * f0 * g0) - g' / (r * g0),
          1 - g0 - r * (g' + g0 * f' / f0) / 2,
          (1 - g0 - r * (g' + g0 * f' / f0) / 2) * Real.sin θ ^ 2] j k := by
  intro e B r θ f0 g0 f' f'' g'
  have hjetf := radialJetAt_of_contDiffAt (hf x.1 x.2)
  have hjetg := radialJetAt_of_contDiffAt (hg x.1 x.2)
  have hr_reg := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  rw [opens_e4_ricciTensor_eq_sum_riemannOfJet U (wormholeBilin f g)
    (wormholeMetric U f g hf hg hreg) (wormholeMetric_apply U f g hf hg hreg) e4Basis x j k]
  have hmat : LinearMap.toMatrix₂ e4Basis e4Basis (wormholeBilin f g x.1).toBilinForm =
      Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] :=
    wormholeBilin_toMatrix f g x.1
  have hd1 : (fun q u v ↦ fderiv ℝ (fun z ↦ wormholeBilin f g z (e4Basis u) (e4Basis v))
      (x : E4) (e4Basis q)) = wormholeJetD1 g0 f' g' r θ := by
    funext q u v
    exact fderiv_wormholeBilin_eq_wormholeJetD1 hjetf.hasDerivAt_self hjetg.hasDerivAt_self
      hr_reg.2.2.2 q u v
  have hd2 : (fun m q u v ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
      wormholeBilin f g z' (e4Basis u) (e4Basis v)) z (e4Basis q)) (x : E4) (e4Basis m)) =
      wormholeJetD2 g0 f'' g' (deriv (deriv g) r) r θ := by
    funext m q u v
    exact fderiv_fderiv_wormholeBilin_eq_wormholeJetD2 hjetf hjetg hr_reg.2.2.2 m q u v
  rw [hmat, hd1, hd2, ricci_wormhole_jet hr_reg.2.2.1 hr_reg.2.2.2 hr_reg.1 hr_reg.2.1 j k]

private lemma diag_vec0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma diag_vec1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma diag_vec2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma diag_vec3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private def diagMetricCoeff (f0 g0 r θ : ℝ) (k : Fin 4) : ℝ :=
  fin4Vec (-f0) g0⁻¹ (r ^ 2) (r ^ 2 * Real.sin θ ^ 2) k

private lemma diagMetricCoeff_ne_zero {f0 g0 r θ : ℝ}
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) (k : Fin 4) :
    diagMetricCoeff f0 g0 r θ k ≠ 0 := by
  fin_cases k <;> dsimp [diagMetricCoeff, fin4Vec]
  · exact neg_ne_zero.mpr hf0
  · exact inv_ne_zero hg0
  · exact pow_ne_zero 2 hr
  · exact mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hsin)

private lemma wormholeMetric_basis_apply (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) (i j : Fin 4) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    wormholeMetric U f g hf hg hreg x (B i) (B j) =
      if i = j then diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) i else 0 := by
  intro e B
  rw [wormholeMetric_apply, tangentSpaceOpenEquiv_basisAt_e4Basis,
    tangentSpaceOpenEquiv_basisAt_e4Basis, wormholeBilin_apply]
  fin_cases i <;> fin_cases j <;> simp [diagMetricCoeff, fin4Vec]

/-- Explicit Levi-Civita scalar curvature `R` of `wormholeMetric` on `U : Opens E4`. -/
theorem scalarCurvature_wormholeMetric (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let r := (x : E4) 1
    let f0 := f r
    let g0 := g r
    let f' := deriv f r
    let f'' := deriv (deriv f) r
    let g' := deriv g r
    metricScalarCurvature (wormholeMetric U f g hf hg hreg) x =
      -g0 * f'' / f0 + g0 * f' ^ 2 / (2 * f0 ^ 2) - g' * f' / (2 * f0) -
        2 * g0 * f' / (r * f0) - 2 * g' / r + 2 * (1 - g0) / r ^ 2 := by
  dsimp only
  set G := wormholeMetric U f g hf hg hreg
  let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
  let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
  let d : Fin 4 → TangentSpace I4 x := fun j ↦
    (diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) j)⁻¹ • B j
  have hr_reg := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hd : ∀ i j : Fin 4,
      (G x).toBilinForm (B i) (d j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    change G x (B i) ((diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) j)⁻¹ • B j) = _
    rw [ContinuousLinearMap.map_smul, smul_eq_mul,
      wormholeMetric_basis_apply U f g hf hg hreg x i j]
    split_ifs with hij
    · subst hij
      exact inv_mul_cancel₀
        (diagMetricCoeff_ne_zero hr_reg.2.2.1 hr_reg.2.2.2 hr_reg.1 hr_reg.2.1 i)
    · simp
  have hcov : ContMDiffCovariantDerivative G.leviCivitaConnection ∞ :=
    G.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  rw [metricScalarCurvature_def]
  change @ContMDiffNondegenerateMetric.scalarCurvature E4 _ _ _ E4 _ I4 U _ _ _ _ G
    G.leviCivitaConnection hcov x = _
  rw [@ContMDiffNondegenerateMetric.scalarCurvature_def E4 _ _ _ E4 _ I4 U _ _ _ _ G
    G.leviCivitaConnection hcov x,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (G.symm x) (G.nondegenerate x)
      (@CovariantDerivative.ricciTensor E4 _ _ _ E4 _ I4 U _ _ _ _
        G.leviCivitaConnection hcov x) B d hd,
    Fin.sum_univ_four]
  have hdual (i : Fin 4) :
      (@CovariantDerivative.ricciTensor E4 _ _ _ E4 _ I4 U _ _ _ _
        G.leviCivitaConnection hcov x) (B i) (d i) =
        (diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) i)⁻¹ *
          leviCivitaRicci G x (B i) (B i) := by
    dsimp [d]; rw [LinearMap.map_smul, smul_eq_mul, ← leviCivitaRicci_def]
  rw [hdual 0, hdual 1, hdual 2, hdual 3,
    ricci_wormholeMetric U f g hf hg hreg x 0 0,
    ricci_wormholeMetric U f g hf hg hreg x 1 1,
    ricci_wormholeMetric U f g hf hg hreg x 2 2,
    ricci_wormholeMetric U f g hf hg hreg x 3 3]
  simp only [Matrix.diagonal_apply_eq, diag_vec0, diag_vec1, diag_vec2, diag_vec3]
  dsimp [diagMetricCoeff, fin4Vec]
  simp only [inv_eq_one_div]
  field_simp [hr_reg.1, hr_reg.2.1, hr_reg.2.2.1, hr_reg.2.2.2]
  ring

/-! ### 3. Mixed Einstein Tensor `G^μ_ν` of `wormholeMetric` -/

private lemma einsteinOp_wormholeMetric_coeff (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) (i k : Fin 4) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B i)) k =
      (diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) k)⁻¹ *
        (leviCivitaRicci (wormholeMetric U f g hf hg hreg) x (B k) (B i) -
          (2 : ℝ)⁻¹ * metricScalarCurvature (wormholeMetric U f g hf hg hreg) x *
            (if k = i then diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) k else 0)) := by
  intro e B
  set G := wormholeMetric U f g hf hg hreg
  have hr_reg := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hdk : diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) k ≠ 0 :=
    diagMetricCoeff_ne_zero hr_reg.2.2.1 hr_reg.2.2.2 hr_reg.1 hr_reg.2.1 k
  have hbas (a b : Fin 4) :
      G x (B a) (B b) =
        if a = b then diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) a else 0 :=
    wormholeMetric_basis_apply U f g hf hg hreg x a b
  have happly : G x (B k) (einsteinOp G x (B i)) =
      einsteinTensor G x (B i) (B k) := by
    rw [G.apply_comm x, apply_einsteinOp_apply]
  have hLHS : G x (B k) (einsteinOp G x (B i)) =
      B.repr (einsteinOp G x (B i)) k *
        diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) k := by
    conv_lhs => rw [← B.sum_repr (einsteinOp G x (B i))]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, hbas k]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hcov : ContMDiffCovariantDerivative G.leviCivitaConnection ∞ :=
    G.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hsymm : leviCivitaRicci G x (B i) (B k) = leviCivitaRicci G x (B k) (B i) := by
    rw [leviCivitaRicci_def]
    exact G.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x (B i) (B k)
  have hRHS : einsteinTensor G x (B i) (B k) =
      leviCivitaRicci G x (B k) (B i) -
        (2 : ℝ)⁻¹ * metricScalarCurvature G x *
          (if k = i then diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) k else 0) := by
    rw [einsteinTensor_apply, hsymm, hbas i k]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, ne_comm.mp hki]
  have heq : diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) k *
      B.repr (einsteinOp G x (B i)) k =
      leviCivitaRicci G x (B k) (B i) -
        (2 : ℝ)⁻¹ * metricScalarCurvature G x *
          (if k = i then diagMetricCoeff (f (x.1 1)) (g (x.1 1)) (x.1 1) (x.1 2) k else 0) := by
    rw [mul_comm]
    exact hLHS.symm.trans (happly.trans hRHS)
  exact eq_inv_mul_iff_mul_eq₀ hdk |>.mpr heq

/-- Mixed Einstein component `G^t_t = (g - 1) / r² + g' / r`. -/
theorem einsteinOp_tt (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 0)) 0 =
      (g r - 1) / r ^ 2 + deriv g r / r := by
  dsimp only
  have hr_reg := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  rw [einsteinOp_wormholeMetric_coeff U f g hf hg hreg x 0 0,
    ricci_wormholeMetric U f g hf hg hreg x 0 0, scalarCurvature_wormholeMetric,
    Matrix.diagonal_apply_eq, diag_vec0]
  dsimp [diagMetricCoeff, fin4Vec]
  simp only [inv_eq_one_div]
  field_simp [hr_reg.2.2.1, hr_reg.2.2.2, hr_reg.1]
  ring

/-- Shape-function form of `G^t_t`: for `g(r) = 1 - b(r) / r`, `G^t_t = -b'(r) / r²`. -/
theorem einsteinOp_tt_shape (U : Opens E4) (f b : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hb : ∀ x ∈ U, ContDiffAt ℝ ∞ b (x 1))
    (hreg : IsRegularMetricDomain f (fun r ↦ 1 - b r / r) U)
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun r ↦ 1 - b r / r) (x 1)) (x : U) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    B.repr (einsteinOp (wormholeMetric U f (fun s ↦ 1 - b s / s) hf hg hreg) x (B 0)) 0 =
      -(deriv b r / r ^ 2) := by
  dsimp only
  have hr_reg := (isRegularMetricDomain_iff _ _ U).mp hreg x.1 x.2
  have hbd : HasDerivAt b (deriv b (x.1 1)) (x.1 1) :=
    ((hb x.1 x.2).differentiableAt (by simp)).hasDerivAt
  have hgd : HasDerivAt (fun s ↦ 1 - b s / s)
      (-((deriv b (x.1 1) * x.1 1 - b (x.1 1)) / x.1 1 ^ 2)) (x.1 1) := by
    simpa using (hasDerivAt_const (x.1 1) (1 : ℝ)).fun_sub
      (hbd.fun_div (hasDerivAt_id (x.1 1)) hr_reg.1)
  rw [einsteinOp_tt U f (fun s ↦ 1 - b s / s) hf hg hreg x, hgd.deriv]
  field_simp [hr_reg.1]
  ring

/-- Mixed Einstein component `G^r_r = (g - 1) / r² + g f' / (r f)`. -/
theorem einsteinOp_rr (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 1)) 1 =
      (g r - 1) / r ^ 2 + g r * deriv f r / (r * f r) := by
  dsimp only
  have hr_reg := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  rw [einsteinOp_wormholeMetric_coeff U f g hf hg hreg x 1 1,
    ricci_wormholeMetric U f g hf hg hreg x 1 1, scalarCurvature_wormholeMetric,
    Matrix.diagonal_apply_eq, diag_vec1]
  dsimp [diagMetricCoeff, fin4Vec]
  simp only [inv_eq_one_div]
  field_simp [hr_reg.2.2.1, hr_reg.2.2.2, hr_reg.1]
  ring

/-- Mixed Einstein component
`G^θ_θ = g f''/(2f) + g' f'/(4f) - g f'²/(4f²) + (g' + g f'/f)/(2r)`. -/
theorem einsteinOp_thetatheta (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 2)) 2 =
      g r * deriv (deriv f) r / (2 * f r) + deriv g r * deriv f r / (4 * f r) -
        g r * deriv f r ^ 2 / (4 * f r ^ 2) +
        (deriv g r + g r * deriv f r / f r) / (2 * r) := by
  dsimp only
  have hr_reg := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  rw [einsteinOp_wormholeMetric_coeff U f g hf hg hreg x 2 2,
    ricci_wormholeMetric U f g hf hg hreg x 2 2, scalarCurvature_wormholeMetric,
    Matrix.diagonal_apply_eq, diag_vec2]
  dsimp [diagMetricCoeff, fin4Vec]
  simp only [inv_eq_one_div]
  field_simp [hr_reg.2.2.1, hr_reg.2.2.2, hr_reg.1]
  ring

/-- Spherical symmetry identity `G^φ_φ = G^θ_θ`. -/
theorem einsteinOp_phiphi_eq_thetatheta (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 3)) 3 =
      B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B 2)) 2 := by
  dsimp only
  have hr_reg := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  rw [einsteinOp_wormholeMetric_coeff U f g hf hg hreg x 3 3,
    ricci_wormholeMetric U f g hf hg hreg x 3 3, scalarCurvature_wormholeMetric,
    einsteinOp_thetatheta U f g hf hg hreg x,
    Matrix.diagonal_apply_eq, diag_vec3]
  dsimp [diagMetricCoeff, fin4Vec]
  simp only [inv_eq_one_div]
  field_simp [hr_reg.2.2.1, hr_reg.2.2.2, hr_reg.1, hr_reg.2.1]
  ring

/-- Off-diagonal mixed Einstein tensor components `G^k_i` (`k ≠ i`) vanish identically. -/
theorem einsteinOp_offDiag (U : Opens E4) (f g : ℝ → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) {i k : Fin 4} (hik : k ≠ i) :
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    B.repr (einsteinOp (wormholeMetric U f g hf hg hreg) x (B i)) k = 0 := by
  dsimp only
  rw [einsteinOp_wormholeMetric_coeff U f g hf hg hreg x i k,
    ricci_wormholeMetric U f g hf hg hreg x k i]
  simp [hik]

end Papers.arxiv_2605_03025
