module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_12006.Defs
public import Papers.arxiv_2609_12006.PainleveThreshold

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Affine Normal Forms of the Painlevé-Integrable Sectors

Explicit Galilean, affine-shift, and scaling equivalences reducing the pole-admissible
polynomial generalized Korteweg--de Vries (pgKdV) sectors `m = 1` and `m = 2` to standard KdV
and focusing/defocusing modified KdV equations.

## Main declarations

* **Linear characteristic speed (`m = 1`, KdV sector)**:
  * `Papers.arxiv_2609_12006.kdvGalileanTransform`, `kdvGalileanTransform_def`,
    `kdvGalileanTransform_apply`, `kdvGalileanEquiv`, `isPgKdVSolution_linear_iff_kdv`: Galilean
    boost eliminating the constant drift `a₀ u_x`.
  * `Papers.arxiv_2609_12006.kdvScaleTransform`, `kdvScaleTransform_def`,
    `kdvScaleTransform_apply`, `kdvScaleEquiv`, `isPgKdVSolution_kdv_iff_standard`: scaling
    equivalence reducing `v_t + a₁ v v_X + κ v_{XXX} = 0` (`a₁ ≠ 0`, `κ ≠ 0`) to standard KdV
    `w_T + 6 w w_X + w_{XXX} = 0`.
  * `Papers.arxiv_2609_12006.kdvNormalFormEquiv`, `exists_kdv_normal_form`: combined invertible
    transformation to standard KdV.
* **Quadratic characteristic speed (`m = 2`, Gardner / mKdV sector)**:
  * `Papers.arxiv_2609_12006.gardnerShiftSpeed`, `gardnerShiftSpeed_def`,
    `gardner_poly_identity`, `gardnerAffineTransform`, `gardnerAffineEquiv`,
    `isPgKdVSolution_quadratic_iff_mkdv`: completing-the-square shift and Galilean boost reducing
    the Gardner equation to pure mKdV.
  * `Papers.arxiv_2609_12006.mkdvScaleTransform`, `mkdvScaleEquiv`,
    `isPgKdVSolution_mkdv_iff_normalized`, `gardnerNormalFormEquiv`, `exists_mkdv_normal_form`:
    scaling equivalence to normalized focusing (`a₂ / κ > 0`) or defocusing (`a₂ / κ < 0`) mKdV.
* **Classification theorem**:
  * `Papers.arxiv_2609_12006.polynomial_painleve_integrable_sectors`,
    `charPoly_painleve_integrable_sectors`: unified classification showing that `m = 1, 2` are the
    sole WTC integer-pole degrees and are explicitly equivalent to KdV or mKdV.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 4.1: `kdvGalileanTransform`, `kdvGalileanEquiv`,
    `isPgKdVSolution_linear_iff_kdv`, `kdvScaleTransform`, `kdvScaleEquiv`,
    `isPgKdVSolution_kdv_iff_standard`, `kdvNormalFormEquiv`, `exists_kdv_normal_form`.
  * Section 4.2 (`\label{eq:shift}`, Theorem 4.1):
    `gardnerShiftSpeed`, `gardner_poly_identity`, `gardnerAffineTransform`, `gardnerAffineEquiv`,
    `isPgKdVSolution_quadratic_iff_mkdv`, `mkdvScaleTransform`, `mkdvScaleEquiv`,
    `isPgKdVSolution_mkdv_iff_normalized`, `gardnerNormalFormEquiv`, `exists_mkdv_normal_form`,
    `polynomial_painleve_integrable_sectors`, `charPoly_painleve_integrable_sectors`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2609_12006

section AffineNormalForms

section WaveTransformHelper

private def affineWaveTransform (α c β γ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  α * v (p.1 - c * p.2, β * p.2) + γ

private lemma contDiff_affineWaveTransform (α c β γ : ℝ) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) : ContDiff ℝ 3 (affineWaveTransform α c β γ v) := by
  have hcoord : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ (p.1 - c * p.2, β * p.2)) :=
    (contDiff_fst.sub (contDiff_const.mul contDiff_snd)).prodMk (contDiff_const.mul contDiff_snd)
  exact (contDiff_const.mul (hv.comp hcoord)).add contDiff_const

private lemma partialT_affineWaveTransform (α c β γ : ℝ) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) (x t : ℝ) :
    partialT (affineWaveTransform α c β γ v) x t =
      α * (β * partialT v (x - c * t) (β * t) - c * partialX v (x - c * t) (β * t)) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hL : HasFDerivAt v (fderiv ℝ v (x - c * t, β * t)) (x - c * t, β * t) :=
    (hv1.differentiable one_ne_zero (x - c * t, β * t)).hasFDerivAt
  have hγ1 : HasDerivAt (fun τ ↦ x - c * τ) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub x
  have hγ2 : HasDerivAt (fun τ ↦ β * τ) β t := by
    simpa using (hasDerivAt_id t).const_mul β
  have hcomp : HasDerivAt (fun τ ↦ affineWaveTransform α c β γ v (x, τ))
      (α * fderiv ℝ v (x - c * t, β * t) (-c, β)) t := by
    have h1 := ((hL.comp t (hγ1.prodMk hγ2)).hasDerivAt.const_mul α).add_const γ
    simpa [affineWaveTransform] using h1
  have hpx : fderiv ℝ v (x - c * t, β * t) ((1 : ℝ), (0 : ℝ)) =
      partialX v (x - c * t) (β * t) := by
    rw [partialX_def]
    simpa [Function.comp_def] using (hL.comp (x - c * t)
      ((hasDerivAt_id (x - c * t)).prodMk
        (hasDerivAt_const (x - c * t) (β * t)))).hasDerivAt.deriv.symm
  have hpt : fderiv ℝ v (x - c * t, β * t) ((0 : ℝ), (1 : ℝ)) =
      partialT v (x - c * t) (β * t) := by
    rw [partialT_def]
    simpa [Function.comp_def] using (hL.comp (β * t)
      ((hasDerivAt_const (β * t) (x - c * t)).prodMk
        (hasDerivAt_id (β * t)))).hasDerivAt.deriv.symm
  have hvec : ((-c : ℝ), β) = (-c) • ((1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [partialT_def, hcomp.deriv, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hpx, hpt]
  ring

private lemma partialX_affineWaveTransform (α c β γ : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX (affineWaveTransform α c β γ v) x t =
      α * partialX v (x - c * t) (β * t) := by
  rw [partialX_def, partialX_def]
  let f : ℝ → ℝ := fun y ↦ v (y, β * t)
  have heq : (fun y ↦ affineWaveTransform α c β γ v (y, t)) =
      fun y ↦ α * f (y - c * t) + γ := rfl
  rw [heq, deriv_add_const, deriv_const_mul_field, deriv_comp_sub_const]

private lemma partialXXX_affineWaveTransform (α c β γ : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXXX (affineWaveTransform α c β γ v) x t =
      α * partialXXX v (x - c * t) (β * t) := by
  rw [partialXXX_def, partialXXX_def]
  let f : ℝ → ℝ := fun y ↦ v (y, β * t)
  have heq : (fun y ↦ affineWaveTransform α c β γ v (y, t)) =
      fun y ↦ α * f (y - c * t) + γ := rfl
  rw [heq, iteratedDeriv_succ']
  have hdc : deriv (fun y ↦ α * f (y - c * t) + γ) =
      deriv (fun y ↦ α * f (y - c * t)) :=
    funext fun y ↦ deriv_add_const (f := fun z ↦ α * f (z - c * t)) γ
  rw [hdc, ← iteratedDeriv_succ' (n := 2) (f := fun y ↦ α * f (y - c * t)),
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const]

private lemma isPgKdVSolution_affineWaveTransform_iff
    (P Q : Polynomial ℝ) (κ κ' α c β γ : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 3 v)
    (hres : ∀ x t : ℝ,
      partialT (affineWaveTransform α c β γ v) x t +
        P.eval (affineWaveTransform α c β γ v (x, t)) *
          partialX (affineWaveTransform α c β γ v) x t +
        κ * partialXXX (affineWaveTransform α c β γ v) x t =
      α * β * (partialT v (x - c * t) (β * t) +
        Q.eval (v (x - c * t, β * t)) * partialX v (x - c * t) (β * t) +
        κ' * partialXXX v (x - c * t) (β * t))) :
    IsPgKdVSolution P κ (affineWaveTransform α c β γ v) ↔ IsPgKdVSolution Q κ' v := by
  have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
  rw [isPgKdVSolution_iff, isPgKdVSolution_iff]
  refine ⟨fun ⟨_, hpde⟩ ↦ ⟨hv, fun X T ↦ ?_⟩,
    fun ⟨_, hpde⟩ ↦ ⟨contDiff_affineWaveTransform α c β γ hv, fun x t ↦ ?_⟩⟩
  · have hx : (X + (c / β) * T) - c * (T / β) = X := by field_simp; ring
    have ht : β * (T / β) = T := by field_simp
    have h0 := hpde (X + (c / β) * T) (T / β)
    rw [hres, hx, ht, mul_eq_zero] at h0
    exact h0.resolve_left hαβ
  · rw [hres x t, hpde (x - c * t) (β * t), mul_zero]

end WaveTransformHelper

section KdVSector

/-- Galilean coordinate transformation `(x, t) ↦ v (x - a₀ * t, t)` eliminating the constant
advection term `a₀ u_x` in a linear characteristic speed `P₁(u) = a₀ + a₁ u`. -/
def kdvGalileanTransform (a₀ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  v (p.1 - a₀ * p.2, p.2)

/-- Definitional expansion of `kdvGalileanTransform`. -/
theorem kdvGalileanTransform_def (a₀ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    kdvGalileanTransform a₀ v p = v (p.1 - a₀ * p.2, p.2) := by
  rfl

@[simp] theorem kdvGalileanTransform_apply (a₀ : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    kdvGalileanTransform a₀ v (x, t) = v (x - a₀ * t, t) := by
  rfl

/-- Explicit equivalence on `ℝ × ℝ → ℝ` induced by the Galilean boost `x ↦ x - a₀ * t`. -/
def kdvGalileanEquiv (a₀ : ℝ) : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ) where
  toFun := kdvGalileanTransform a₀
  invFun := kdvGalileanTransform (-a₀)
  left_inv v := by ext ⟨x, t⟩; simp [kdvGalileanTransform_def]
  right_inv v := by ext ⟨x, t⟩; simp [kdvGalileanTransform_def]

@[simp] theorem kdvGalileanEquiv_apply (a₀ : ℝ) (v : ℝ × ℝ → ℝ) :
    kdvGalileanEquiv a₀ v = kdvGalileanTransform a₀ v := by
  rfl

@[simp] theorem kdvGalileanEquiv_symm_apply (a₀ : ℝ) (u : ℝ × ℝ → ℝ) :
    (kdvGalileanEquiv a₀).symm u = kdvGalileanTransform (-a₀) u := by
  rfl

/-- Galilean equivalence between the general linear pgKdV equation
`u_t + (a₀ + a₁ u) u_x + κ u_{xxx} = 0` and the zero-drift KdV equation
`v_t + a₁ v v_X + κ v_{XXX} = 0` for any `C^3` field `v`. -/
theorem isPgKdVSolution_linear_iff_kdv (a₀ a₁ κ : ℝ) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 3 v) :
    IsPgKdVSolution (C a₀ + C a₁ * X) κ (kdvGalileanTransform a₀ v) ↔
      IsPgKdVSolution (C a₁ * X) κ v := by
  have heq : kdvGalileanTransform a₀ v = affineWaveTransform 1 a₀ 1 0 v :=
    funext fun p ↦ by simp [kdvGalileanTransform_def, affineWaveTransform]
  rw [heq]
  refine isPgKdVSolution_affineWaveTransform_iff (C a₀ + C a₁ * X) (C a₁ * X) κ κ 1 a₀ 1 0
    one_ne_zero one_ne_zero hv fun x t ↦ ?_
  rw [partialT_affineWaveTransform _ _ _ _ hv, partialX_affineWaveTransform,
    partialXXX_affineWaveTransform]
  simp only [affineWaveTransform, eval_add, eval_mul, eval_C, eval_X, one_mul, add_zero]
  ring

/-- Field and time scaling transformation `(x, t) ↦ (6 * κ / a₁) * w (x, κ * t)` normalizing
`v_t + a₁ v v_X + κ v_{XXX} = 0` to standard KdV `w_T + 6 w w_X + w_{XXX} = 0`. -/
def kdvScaleTransform (a₁ κ : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (6 * κ / a₁) * w (p.1, κ * p.2)

/-- Definitional expansion of `kdvScaleTransform`. -/
theorem kdvScaleTransform_def (a₁ κ : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    kdvScaleTransform a₁ κ w p = (6 * κ / a₁) * w (p.1, κ * p.2) := by
  rfl

@[simp] theorem kdvScaleTransform_apply (a₁ κ : ℝ) (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    kdvScaleTransform a₁ κ w (x, t) = (6 * κ / a₁) * w (x, κ * t) := by
  rfl

/-- Explicit equivalence on `ℝ × ℝ → ℝ` induced by `kdvScaleTransform` when `a₁ ≠ 0` and
`κ ≠ 0`. -/
def kdvScaleEquiv (a₁ κ : ℝ) (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0) : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ) where
  toFun := kdvScaleTransform a₁ κ
  invFun v p := (a₁ / (6 * κ)) * v (p.1, p.2 / κ)
  left_inv w := by
    ext ⟨x, t⟩
    simp only [kdvScaleTransform_def]
    have ht : κ * (t / κ) = t := mul_div_cancel₀ t hκ
    have ha : (a₁ / (6 * κ)) * (6 * κ / a₁) = 1 := by field_simp
    rw [ht, ← mul_assoc, ha, one_mul]
  right_inv v := by
    ext ⟨x, t⟩
    simp only [kdvScaleTransform_def]
    have ht : (κ * t) / κ = t := mul_div_cancel_left₀ t hκ
    have ha : (6 * κ / a₁) * (a₁ / (6 * κ)) = 1 := by field_simp
    rw [ht, ← mul_assoc, ha, one_mul]

@[simp] theorem kdvScaleEquiv_apply (a₁ κ : ℝ) (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0) (w : ℝ × ℝ → ℝ) :
    kdvScaleEquiv a₁ κ ha₁ hκ w = kdvScaleTransform a₁ κ w := by
  rfl

@[simp] theorem kdvScaleEquiv_symm_apply (a₁ κ : ℝ) (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0)
    (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    (kdvScaleEquiv a₁ κ ha₁ hκ).symm v (x, t) = (a₁ / (6 * κ)) * v (x, t / κ) := by
  rfl

/-- Scaling equivalence between `v_t + a₁ v v_X + κ v_{XXX} = 0` (`a₁ ≠ 0`, `κ ≠ 0`) and the
canonical KdV equation `w_T + 6 w w_X + w_{XXX} = 0` for any `C^3` field `w`. -/
theorem isPgKdVSolution_kdv_iff_standard {a₁ κ : ℝ} (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 3 w) :
    IsPgKdVSolution (C a₁ * X) κ (kdvScaleTransform a₁ κ w) ↔
      IsPgKdVSolution (C 6 * X) 1 w := by
  have heq : kdvScaleTransform a₁ κ w = affineWaveTransform (6 * κ / a₁) 0 κ 0 w :=
    funext fun p ↦ by simp [kdvScaleTransform_def, affineWaveTransform]
  have hα : 6 * κ / a₁ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hκ) ha₁
  rw [heq]
  refine isPgKdVSolution_affineWaveTransform_iff (C a₁ * X) (C 6 * X) κ 1 (6 * κ / a₁) 0 κ 0
    hα hκ hw fun x t ↦ ?_
  rw [partialT_affineWaveTransform _ _ _ _ hw, partialX_affineWaveTransform,
    partialXXX_affineWaveTransform]
  simp only [affineWaveTransform, eval_mul, eval_C, eval_X, zero_mul, sub_zero, add_zero, one_mul]
  field_simp

/-- Combined invertible Galilean and scaling equivalence reducing
`u_t + (a₀ + a₁ u) u_x + κ u_{xxx} = 0` (`a₁ ≠ 0`, `κ ≠ 0`) to standard KdV
`w_T + 6 w w_X + w_{XXX} = 0`. -/
def kdvNormalFormEquiv (a₀ a₁ κ : ℝ) (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0) :
    (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ) :=
  (kdvScaleEquiv a₁ κ ha₁ hκ).trans (kdvGalileanEquiv a₀)

@[simp] theorem kdvNormalFormEquiv_apply (a₀ a₁ κ : ℝ) (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0)
    (w : ℝ × ℝ → ℝ) :
    kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ w =
      kdvGalileanTransform a₀ (kdvScaleTransform a₁ κ w) := by
  rfl

@[simp] theorem kdvNormalFormEquiv_symm_apply (a₀ a₁ κ : ℝ) (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0)
    (u : ℝ × ℝ → ℝ) :
    (kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ).symm u =
      (kdvScaleEquiv a₁ κ ha₁ hκ).symm (kdvGalileanTransform (-a₀) u) := by
  rfl

private lemma contDiff_kdvNormalFormEquiv_iff (a₀ a₁ κ : ℝ) (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0)
    (w : ℝ × ℝ → ℝ) :
    ContDiff ℝ 3 (kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ w) ↔ ContDiff ℝ 3 w := by
  have hα : 6 * κ / a₁ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hκ) ha₁
  refine ⟨fun hu ↦ ?_, fun hw ↦ ?_⟩
  · have hcoord : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ (p.1 + (a₀ / κ) * p.2, p.2 / κ)) :=
      (contDiff_fst.add (contDiff_const.mul contDiff_snd)).prodMk
        (contDiff_snd.div_const κ)
    have hid : w = fun p : ℝ × ℝ ↦
        (a₁ / (6 * κ)) * (kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ w)
          (p.1 + (a₀ / κ) * p.2, p.2 / κ) := by
      ext ⟨X, T⟩
      simp only [kdvNormalFormEquiv_apply, kdvGalileanTransform_apply, kdvScaleTransform_apply]
      have hx : (X + (a₀ / κ) * T) - a₀ * (T / κ) = X := by field_simp; ring
      have ht : κ * (T / κ) = T := mul_div_cancel₀ T hκ
      have ha : (a₁ / (6 * κ)) * (6 * κ / a₁) = 1 := by field_simp
      rw [hx, ht, ← mul_assoc, ha, one_mul]
    rw [hid]
    exact contDiff_const.mul (hu.comp hcoord)
  · have hs : ContDiff ℝ 3 (kdvScaleTransform a₁ κ w) := by
      have heq : kdvScaleTransform a₁ κ w = affineWaveTransform (6 * κ / a₁) 0 κ 0 w :=
        funext fun p ↦ by simp [kdvScaleTransform_def, affineWaveTransform]
      rw [heq]
      exact contDiff_affineWaveTransform (6 * κ / a₁) 0 κ 0 hw
    have hg : kdvGalileanTransform a₀ (kdvScaleTransform a₁ κ w) =
        affineWaveTransform 1 a₀ 1 0 (kdvScaleTransform a₁ κ w) :=
      funext fun p ↦ by simp [kdvGalileanTransform_def, affineWaveTransform]
    rw [kdvNormalFormEquiv_apply, hg]
    exact contDiff_affineWaveTransform 1 a₀ 1 0 hs

/-- Every linear pgKdV equation `u_t + (a₀ + a₁ u) u_x + κ u_{xxx} = 0` (`a₁ ≠ 0`, `κ ≠ 0`) is
equivalent via an explicit invertible Galilean and scaling transformation to the standard KdV
equation `w_T + 6 w w_X + w_{XXX} = 0`. -/
theorem exists_kdv_normal_form (a₀ : ℝ) {a₁ κ : ℝ} (ha₁ : a₁ ≠ 0) (hκ : κ ≠ 0) :
    ∃ Φ : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ),
      (∀ w, Φ w = kdvGalileanTransform a₀ (kdvScaleTransform a₁ κ w)) ∧
      (∀ w, ContDiff ℝ 3 (Φ w) ↔ ContDiff ℝ 3 w) ∧
      (∀ w, IsPgKdVSolution (C a₀ + C a₁ * X) κ (Φ w) ↔
        IsPgKdVSolution (C 6 * X) 1 w) ∧
      (∀ u, IsPgKdVSolution (C a₀ + C a₁ * X) κ u ↔
        IsPgKdVSolution (C 6 * X) 1 (Φ.symm u)) := by
  refine ⟨kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ, fun _ ↦ rfl,
    contDiff_kdvNormalFormEquiv_iff a₀ a₁ κ ha₁ hκ, fun w ↦ ?_, fun u ↦ ?_⟩
  · constructor
    · intro hsol
      have hw : ContDiff ℝ 3 w :=
        (contDiff_kdvNormalFormEquiv_iff a₀ a₁ κ ha₁ hκ w).mp
          ((isPgKdVSolution_iff _ _ _).mp hsol).1
      have hs : ContDiff ℝ 3 (kdvScaleTransform a₁ κ w) := by
        have heq : kdvScaleTransform a₁ κ w =
            affineWaveTransform (6 * κ / a₁) 0 κ 0 w :=
          funext fun p ↦ by simp [kdvScaleTransform_def, affineWaveTransform]
        rw [heq]
        exact contDiff_affineWaveTransform (6 * κ / a₁) 0 κ 0 hw
      exact (isPgKdVSolution_kdv_iff_standard ha₁ hκ hw).mp
        ((isPgKdVSolution_linear_iff_kdv a₀ a₁ κ hs).mp hsol)
    · intro hsol
      have hw : ContDiff ℝ 3 w := ((isPgKdVSolution_iff _ _ _).mp hsol).1
      have hs : ContDiff ℝ 3 (kdvScaleTransform a₁ κ w) := by
        have heq : kdvScaleTransform a₁ κ w =
            affineWaveTransform (6 * κ / a₁) 0 κ 0 w :=
          funext fun p ↦ by simp [kdvScaleTransform_def, affineWaveTransform]
        rw [heq]
        exact contDiff_affineWaveTransform (6 * κ / a₁) 0 κ 0 hw
      exact (isPgKdVSolution_linear_iff_kdv a₀ a₁ κ hs).mpr
        ((isPgKdVSolution_kdv_iff_standard ha₁ hκ hw).mpr hsol)
  · have hiff : IsPgKdVSolution (C a₀ + C a₁ * X) κ
        (kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ ((kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ).symm u)) ↔
        IsPgKdVSolution (C 6 * X) 1 ((kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ).symm u) := by
      set w := (kdvNormalFormEquiv a₀ a₁ κ ha₁ hκ).symm u
      constructor
      · intro hsol
        have hw : ContDiff ℝ 3 w :=
          (contDiff_kdvNormalFormEquiv_iff a₀ a₁ κ ha₁ hκ w).mp
            ((isPgKdVSolution_iff _ _ _).mp hsol).1
        have hs : ContDiff ℝ 3 (kdvScaleTransform a₁ κ w) := by
          have heq : kdvScaleTransform a₁ κ w =
              affineWaveTransform (6 * κ / a₁) 0 κ 0 w :=
            funext fun p ↦ by simp [kdvScaleTransform_def, affineWaveTransform]
          rw [heq]
          exact contDiff_affineWaveTransform (6 * κ / a₁) 0 κ 0 hw
        exact (isPgKdVSolution_kdv_iff_standard ha₁ hκ hw).mp
          ((isPgKdVSolution_linear_iff_kdv a₀ a₁ κ hs).mp hsol)
      · intro hsol
        have hw : ContDiff ℝ 3 w := ((isPgKdVSolution_iff _ _ _).mp hsol).1
        have hs : ContDiff ℝ 3 (kdvScaleTransform a₁ κ w) := by
          have heq : kdvScaleTransform a₁ κ w =
              affineWaveTransform (6 * κ / a₁) 0 κ 0 w :=
            funext fun p ↦ by simp [kdvScaleTransform_def, affineWaveTransform]
          rw [heq]
          exact contDiff_affineWaveTransform (6 * κ / a₁) 0 κ 0 hw
        exact (isPgKdVSolution_linear_iff_kdv a₀ a₁ κ hs).mpr
          ((isPgKdVSolution_kdv_iff_standard ha₁ hκ hw).mpr hsol)
    simpa only [Equiv.apply_symm_apply] using hiff

end KdVSector

section MKdVSector

/-- Galilean frame velocity `c₀ = a₀ - a₁^2 / (4 a₂)` obtained by completing the square in the
quadratic characteristic speed `P₂(u) = a₀ + a₁ u + a₂ u^2`. -/
def gardnerShiftSpeed {k : Type*} [Field k] (a₀ a₁ a₂ : k) : k :=
  a₀ - a₁ ^ 2 / (4 * a₂)

/-- Definitional expansion of `gardnerShiftSpeed`. -/
theorem gardnerShiftSpeed_def {k : Type*} [Field k] (a₀ a₁ a₂ : k) :
    gardnerShiftSpeed a₀ a₁ a₂ = a₀ - a₁ ^ 2 / (4 * a₂) := by
  rfl

/-- Completing-the-square identity `a₀ + a₁ u + a₂ u^2 = a₂ (u + a₁ / (2 a₂))^2 + c₀` for
quadratic characteristic speeds with `a₂ ≠ 0`. -/
theorem gardner_poly_identity {k : Type*} [Field k] [CharZero k]
    (a₀ a₁ : k) {a₂ : k} (ha₂ : a₂ ≠ 0) (u : k) :
    (C a₀ + C a₁ * X + C a₂ * X ^ 2).eval u =
      a₂ * (u + a₁ / (2 * a₂)) ^ 2 + gardnerShiftSpeed a₀ a₁ a₂ := by
  rw [gardnerShiftSpeed_def]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp
  ring

/-- Combined Galilean boost and constant field shift
`u(x, t) = v(x - c₀ t, t) - a₁ / (2 a₂)` reducing the Gardner equation
`u_t + (a₀ + a₁ u + a₂ u^2) u_x + κ u_{xxx} = 0` to pure mKdV `v_t + a₂ v^2 v_X + κ v_{XXX} = 0`. -/
def gardnerAffineTransform (a₀ a₁ a₂ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  v (p.1 - gardnerShiftSpeed a₀ a₁ a₂ * p.2, p.2) - a₁ / (2 * a₂)

/-- Definitional expansion of `gardnerAffineTransform`. -/
theorem gardnerAffineTransform_def (a₀ a₁ a₂ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gardnerAffineTransform a₀ a₁ a₂ v p =
      v (p.1 - gardnerShiftSpeed a₀ a₁ a₂ * p.2, p.2) - a₁ / (2 * a₂) := by
  rfl

@[simp] theorem gardnerAffineTransform_apply (a₀ a₁ a₂ : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    gardnerAffineTransform a₀ a₁ a₂ v (x, t) =
      v (x - gardnerShiftSpeed a₀ a₁ a₂ * t, t) - a₁ / (2 * a₂) := by
  rfl

/-- Explicit equivalence on `ℝ × ℝ → ℝ` induced by `gardnerAffineTransform`. -/
def gardnerAffineEquiv (a₀ a₁ a₂ : ℝ) : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ) where
  toFun := gardnerAffineTransform a₀ a₁ a₂
  invFun u p := u (p.1 + gardnerShiftSpeed a₀ a₁ a₂ * p.2, p.2) + a₁ / (2 * a₂)
  left_inv v := by ext ⟨x, t⟩; simp [gardnerAffineTransform_def]
  right_inv u := by ext ⟨x, t⟩; simp [gardnerAffineTransform_def]

@[simp] theorem gardnerAffineEquiv_apply (a₀ a₁ a₂ : ℝ) (v : ℝ × ℝ → ℝ) :
    gardnerAffineEquiv a₀ a₁ a₂ v = gardnerAffineTransform a₀ a₁ a₂ v := by
  rfl

@[simp] theorem gardnerAffineEquiv_symm_apply (a₀ a₁ a₂ : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    (gardnerAffineEquiv a₀ a₁ a₂).symm u (x, t) =
      u (x + gardnerShiftSpeed a₀ a₁ a₂ * t, t) + a₁ / (2 * a₂) := by
  rfl

/-- Equivalence between the quadratic pgKdV (Gardner) equation
`u_t + (a₀ + a₁ u + a₂ u^2) u_x + κ u_{xxx} = 0` (`a₂ ≠ 0`) and the unnormalized mKdV equation
`v_t + a₂ v^2 v_X + κ v_{XXX} = 0` for any `C^3` field `v`. -/
theorem isPgKdVSolution_quadratic_iff_mkdv (a₀ a₁ : ℝ) {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (κ : ℝ)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 3 v) :
    IsPgKdVSolution (C a₀ + C a₁ * X + C a₂ * X ^ 2) κ (gardnerAffineTransform a₀ a₁ a₂ v) ↔
      IsPgKdVSolution (C a₂ * X ^ 2) κ v := by
  let c₀ : ℝ := gardnerShiftSpeed a₀ a₁ a₂
  let γ : ℝ := -a₁ / (2 * a₂)
  have heq : gardnerAffineTransform a₀ a₁ a₂ v = affineWaveTransform 1 c₀ 1 γ v :=
    funext fun p ↦ by
      simp [gardnerAffineTransform_def, affineWaveTransform, c₀, γ, sub_eq_add_neg, neg_div]
  rw [heq]
  refine isPgKdVSolution_affineWaveTransform_iff (C a₀ + C a₁ * X + C a₂ * X ^ 2)
    (C a₂ * X ^ 2) κ κ 1 c₀ 1 γ one_ne_zero one_ne_zero hv fun x t ↦ ?_
  rw [partialT_affineWaveTransform _ _ _ _ hv, partialX_affineWaveTransform,
    partialXXX_affineWaveTransform]
  simp only [affineWaveTransform, one_mul]
  have hpoly := gardner_poly_identity a₀ a₁ ha₂ (v (x - c₀ * t, t) + γ)
  have hshift : (v (x - c₀ * t, t) + γ) + a₁ / (2 * a₂) = v (x - c₀ * t, t) := by
    dsimp only [γ]; ring
  rw [hpoly, hshift]
  simp only [eval_mul, eval_pow, eval_C, eval_X, c₀]
  ring

/-- Field and time scaling `(x, t) ↦ √(6 |κ / a₂|) * w (x, κ * t)` normalizing
`v_t + a₂ v^2 v_X + κ v_{XXX} = 0` to focusing/defocusing mKdV
`w_T + 6 sign(a₂ / κ) w^2 w_X + w_{XXX} = 0`. -/
def mkdvScaleTransform (a₂ κ : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (6 * |κ / a₂|) * w (p.1, κ * p.2)

/-- Definitional expansion of `mkdvScaleTransform`. -/
theorem mkdvScaleTransform_def (a₂ κ : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    mkdvScaleTransform a₂ κ w p = Real.sqrt (6 * |κ / a₂|) * w (p.1, κ * p.2) := by
  rfl

@[simp] theorem mkdvScaleTransform_apply (a₂ κ : ℝ) (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    mkdvScaleTransform a₂ κ w (x, t) = Real.sqrt (6 * |κ / a₂|) * w (x, κ * t) := by
  rfl

private lemma sqrt_six_abs_div_ne_zero {a₂ κ : ℝ} (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0) :
    Real.sqrt (6 * |κ / a₂|) ≠ 0 := by
  have hpos : 0 < 6 * |κ / a₂| := mul_pos (by norm_num) (abs_pos.mpr (div_ne_zero hκ ha₂))
  exact (Real.sqrt_pos.mpr hpos).ne'

/-- Explicit equivalence on `ℝ × ℝ → ℝ` induced by `mkdvScaleTransform` when `a₂ ≠ 0` and
`κ ≠ 0`. -/
def mkdvScaleEquiv (a₂ κ : ℝ) (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0) : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ) where
  toFun := mkdvScaleTransform a₂ κ
  invFun v p := (Real.sqrt (6 * |κ / a₂|))⁻¹ * v (p.1, p.2 / κ)
  left_inv w := by
    ext ⟨x, t⟩
    simp only [mkdvScaleTransform_def]
    have hα : Real.sqrt (6 * |κ / a₂|) ≠ 0 := sqrt_six_abs_div_ne_zero ha₂ hκ
    rw [mul_div_cancel₀ t hκ, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  right_inv v := by
    ext ⟨x, t⟩
    simp only [mkdvScaleTransform_def]
    have hα : Real.sqrt (6 * |κ / a₂|) ≠ 0 := sqrt_six_abs_div_ne_zero ha₂ hκ
    rw [mul_div_cancel_left₀ t hκ, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]

@[simp] theorem mkdvScaleEquiv_apply (a₂ κ : ℝ) (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0) (w : ℝ × ℝ → ℝ) :
    mkdvScaleEquiv a₂ κ ha₂ hκ w = mkdvScaleTransform a₂ κ w := by
  rfl

@[simp] theorem mkdvScaleEquiv_symm_apply (a₂ κ : ℝ) (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0)
    (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    (mkdvScaleEquiv a₂ κ ha₂ hκ).symm v (x, t) =
      (Real.sqrt (6 * |κ / a₂|))⁻¹ * v (x, t / κ) := by
  rfl

private lemma mul_abs_div_eq_mul_sign {a₂ κ : ℝ} (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0) :
    a₂ * |κ / a₂| = κ * Real.sign (a₂ / κ) := by
  rcases lt_trichotomy (a₂ / κ) 0 with h | h | h
  · have h1 : κ / a₂ < 0 := by simpa [inv_div] using inv_lt_zero.mpr h
    rw [Real.sign_of_neg h, abs_of_neg h1]
    field_simp
  · exact False.elim ((div_ne_zero ha₂ hκ) h)
  · have h1 : 0 < κ / a₂ := by simpa [inv_div] using inv_pos.mpr h
    rw [Real.sign_of_pos h, abs_of_pos h1]
    field_simp

/-- Scaling equivalence between `v_t + a₂ v^2 v_X + κ v_{XXX} = 0` (`a₂ ≠ 0`, `κ ≠ 0`) and the
normalized focusing (`Real.sign (a₂ / κ) = 1`) or defocusing (`Real.sign (a₂ / κ) = -1`) mKdV
equation `w_T + 6 sign(a₂ / κ) w^2 w_X + w_{XXX} = 0` for any `C^3` field `w`. -/
theorem isPgKdVSolution_mkdv_iff_normalized {a₂ κ : ℝ} (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 3 w) :
    IsPgKdVSolution (C a₂ * X ^ 2) κ (mkdvScaleTransform a₂ κ w) ↔
      IsPgKdVSolution (C (6 * Real.sign (a₂ / κ)) * X ^ 2) 1 w := by
  let α : ℝ := Real.sqrt (6 * |κ / a₂|)
  have hα : α ≠ 0 := sqrt_six_abs_div_ne_zero ha₂ hκ
  have heq : mkdvScaleTransform a₂ κ w = affineWaveTransform α 0 κ 0 w :=
    funext fun p ↦ by simp [mkdvScaleTransform_def, affineWaveTransform, α]
  rw [heq]
  refine isPgKdVSolution_affineWaveTransform_iff (C a₂ * X ^ 2)
    (C (6 * Real.sign (a₂ / κ)) * X ^ 2) κ 1 α 0 κ 0 hα hκ hw fun x t ↦ ?_
  rw [partialT_affineWaveTransform _ _ _ _ hw, partialX_affineWaveTransform,
    partialXXX_affineWaveTransform]
  simp only [affineWaveTransform, eval_mul, eval_pow, eval_C, eval_X, zero_mul, sub_zero, add_zero,
    one_mul]
  have hsq : α ^ 2 = 6 * |κ / a₂| := Real.sq_sqrt (by positivity)
  have hcoeff : a₂ * α ^ 2 = κ * (6 * Real.sign (a₂ / κ)) := by
    rw [hsq]
    calc a₂ * (6 * |κ / a₂|) = 6 * (a₂ * |κ / a₂|) := by ring
      _ = 6 * (κ * Real.sign (a₂ / κ)) := by rw [mul_abs_div_eq_mul_sign ha₂ hκ]
      _ = κ * (6 * Real.sign (a₂ / κ)) := by ring
  calc α * (κ * partialT w x (κ * t)) +
        a₂ * (α * w (x, κ * t)) ^ 2 * (α * partialX w x (κ * t)) +
        κ * (α * partialXXX w x (κ * t))
      = α * κ * partialT w x (κ * t) +
          (a₂ * α ^ 2) * (w (x, κ * t)) ^ 2 * (α * partialX w x (κ * t)) +
          κ * (α * partialXXX w x (κ * t)) := by ring
    _ = α * κ * (partialT w x (κ * t) +
          6 * Real.sign (a₂ / κ) * w (x, κ * t) ^ 2 * partialX w x (κ * t) +
          partialXXX w x (κ * t)) := by rw [hcoeff]; ring

/-- Combined invertible affine shift, Galilean boost, and scaling equivalence reducing the
quadratic pgKdV (Gardner) equation `u_t + (a₀ + a₁ u + a₂ u^2) u_x + κ u_{xxx} = 0` (`a₂ ≠ 0`,
`κ ≠ 0`) to normalized focusing/defocusing mKdV. -/
def gardnerNormalFormEquiv (a₀ a₁ a₂ κ : ℝ) (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0) :
    (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ) :=
  (mkdvScaleEquiv a₂ κ ha₂ hκ).trans (gardnerAffineEquiv a₀ a₁ a₂)

@[simp] theorem gardnerNormalFormEquiv_apply (a₀ a₁ a₂ κ : ℝ) (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0)
    (w : ℝ × ℝ → ℝ) :
    gardnerNormalFormEquiv a₀ a₁ a₂ κ ha₂ hκ w =
      gardnerAffineTransform a₀ a₁ a₂ (mkdvScaleTransform a₂ κ w) := by
  rfl

@[simp] theorem gardnerNormalFormEquiv_symm_apply (a₀ a₁ a₂ κ : ℝ) (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0)
    (u : ℝ × ℝ → ℝ) :
    (gardnerNormalFormEquiv a₀ a₁ a₂ κ ha₂ hκ).symm u =
      (mkdvScaleEquiv a₂ κ ha₂ hκ).symm ((gardnerAffineEquiv a₀ a₁ a₂).symm u) := by
  rfl

private lemma contDiff_gardnerNormalFormEquiv_iff (a₀ a₁ a₂ κ : ℝ) (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0)
    (w : ℝ × ℝ → ℝ) :
    ContDiff ℝ 3 (gardnerNormalFormEquiv a₀ a₁ a₂ κ ha₂ hκ w) ↔ ContDiff ℝ 3 w := by
  let α : ℝ := Real.sqrt (6 * |κ / a₂|)
  have hα : α ≠ 0 := sqrt_six_abs_div_ne_zero ha₂ hκ
  refine ⟨fun hu ↦ ?_, fun hw ↦ ?_⟩
  · have hcoord : ContDiff ℝ 3
        (fun p : ℝ × ℝ ↦ (p.1 + gardnerShiftSpeed a₀ a₁ a₂ * (p.2 / κ), p.2 / κ)) :=
      (contDiff_fst.add (contDiff_const.mul (contDiff_snd.div_const κ))).prodMk
        (contDiff_snd.div_const κ)
    have hid : w = fun p : ℝ × ℝ ↦
        α⁻¹ * ((gardnerNormalFormEquiv a₀ a₁ a₂ κ ha₂ hκ w)
          (p.1 + gardnerShiftSpeed a₀ a₁ a₂ * (p.2 / κ), p.2 / κ) + a₁ / (2 * a₂)) := by
      ext ⟨X, T⟩
      simp only [gardnerNormalFormEquiv_apply, gardnerAffineTransform_apply,
        mkdvScaleTransform_apply, α]
      have hx : (X + gardnerShiftSpeed a₀ a₁ a₂ * (T / κ)) -
          gardnerShiftSpeed a₀ a₁ a₂ * (T / κ) = X := add_sub_cancel_right _ _
      have ht : κ * (T / κ) = T := mul_div_cancel₀ T hκ
      rw [hx, ht, sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
    rw [hid]
    exact contDiff_const.mul ((hu.comp hcoord).add contDiff_const)
  · have hs : ContDiff ℝ 3 (mkdvScaleTransform a₂ κ w) := by
      have heq : mkdvScaleTransform a₂ κ w = affineWaveTransform α 0 κ 0 w :=
        funext fun p ↦ by simp [mkdvScaleTransform_def, affineWaveTransform, α]
      rw [heq]
      exact contDiff_affineWaveTransform α 0 κ 0 hw
    have hg : gardnerAffineTransform a₀ a₁ a₂ (mkdvScaleTransform a₂ κ w) =
        affineWaveTransform 1 (gardnerShiftSpeed a₀ a₁ a₂) 1 (-a₁ / (2 * a₂))
          (mkdvScaleTransform a₂ κ w) :=
      funext fun p ↦ by
        simp [gardnerAffineTransform_def, affineWaveTransform, sub_eq_add_neg, neg_div]
    rw [gardnerNormalFormEquiv_apply, hg]
    exact contDiff_affineWaveTransform 1 (gardnerShiftSpeed a₀ a₁ a₂) 1 (-a₁ / (2 * a₂)) hs

private lemma isPgKdVSolution_gardnerNormalFormEquiv_iff (a₀ a₁ a₂ κ : ℝ)
    (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0) (w : ℝ × ℝ → ℝ) :
    IsPgKdVSolution (C a₀ + C a₁ * X + C a₂ * X ^ 2) κ
        (gardnerNormalFormEquiv a₀ a₁ a₂ κ ha₂ hκ w) ↔
      IsPgKdVSolution (C (6 * Real.sign (a₂ / κ)) * X ^ 2) 1 w := by
  let α : ℝ := Real.sqrt (6 * |κ / a₂|)
  have hs_cd : ContDiff ℝ 3 w → ContDiff ℝ 3 (mkdvScaleTransform a₂ κ w) := fun hw ↦ by
    have heq : mkdvScaleTransform a₂ κ w = affineWaveTransform α 0 κ 0 w :=
      funext fun p ↦ by simp [mkdvScaleTransform_def, affineWaveTransform, α]
    rw [heq]
    exact contDiff_affineWaveTransform α 0 κ 0 hw
  constructor
  · intro hsol
    have hw : ContDiff ℝ 3 w :=
      (contDiff_gardnerNormalFormEquiv_iff a₀ a₁ a₂ κ ha₂ hκ w).mp
        ((isPgKdVSolution_iff _ _ _).mp hsol).1
    exact (isPgKdVSolution_mkdv_iff_normalized ha₂ hκ hw).mp
      ((isPgKdVSolution_quadratic_iff_mkdv a₀ a₁ ha₂ κ (hs_cd hw)).mp hsol)
  · intro hsol
    have hw : ContDiff ℝ 3 w := ((isPgKdVSolution_iff _ _ _).mp hsol).1
    exact (isPgKdVSolution_quadratic_iff_mkdv a₀ a₁ ha₂ κ (hs_cd hw)).mpr
      ((isPgKdVSolution_mkdv_iff_normalized ha₂ hκ hw).mpr hsol)

/-- Every quadratic pgKdV (Gardner) equation `u_t + (a₀ + a₁ u + a₂ u^2) u_x + κ u_{xxx} = 0`
(`a₂ ≠ 0`, `κ ≠ 0`) is equivalent via an explicit invertible affine, Galilean, and scaling
transformation to normalized focusing/defocusing mKdV. -/
theorem exists_mkdv_normal_form (a₀ a₁ : ℝ) {a₂ κ : ℝ} (ha₂ : a₂ ≠ 0) (hκ : κ ≠ 0) :
    ∃ Φ : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ),
      (∀ w, Φ w = gardnerAffineTransform a₀ a₁ a₂ (mkdvScaleTransform a₂ κ w)) ∧
      (∀ w, ContDiff ℝ 3 (Φ w) ↔ ContDiff ℝ 3 w) ∧
      (∀ w, IsPgKdVSolution (C a₀ + C a₁ * X + C a₂ * X ^ 2) κ (Φ w) ↔
        IsPgKdVSolution (C (6 * Real.sign (a₂ / κ)) * X ^ 2) 1 w) ∧
      (∀ u, IsPgKdVSolution (C a₀ + C a₁ * X + C a₂ * X ^ 2) κ u ↔
        IsPgKdVSolution (C (6 * Real.sign (a₂ / κ)) * X ^ 2) 1 (Φ.symm u)) := by
  refine ⟨gardnerNormalFormEquiv a₀ a₁ a₂ κ ha₂ hκ, fun _ ↦ rfl,
    contDiff_gardnerNormalFormEquiv_iff a₀ a₁ a₂ κ ha₂ hκ,
    isPgKdVSolution_gardnerNormalFormEquiv_iff a₀ a₁ a₂ κ ha₂ hκ, fun u ↦ ?_⟩
  have hiff := isPgKdVSolution_gardnerNormalFormEquiv_iff a₀ a₁ a₂ κ ha₂ hκ
    ((gardnerNormalFormEquiv a₀ a₁ a₂ κ ha₂ hκ).symm u)
  simpa only [Equiv.apply_symm_apply] using hiff

end MKdVSector

section ClassificationTheorem

/-- Classification of the WTC pole-admissible polynomial generalized KdV sectors:
1. For any degree `m ≥ 1`, the WTC principal exponent `wtcDominantExponent m = -2 / m` is an
   integer if and only if `m = 1` or `m = 2`.
2. Every `m = 1` equation (`a₁ ≠ 0`, `κ ≠ 0`) is equivalent via an explicit invertible Galilean
   and scaling transformation to standard KdV (`u_t + 6 u u_x + u_{xxx} = 0`).
3. Every `m = 2` equation (`a₂ ≠ 0`, `κ ≠ 0`) is equivalent via an explicit invertible affine,
   Galilean, and scaling transformation to normalized focusing (`a₂ / κ > 0`,
   `u_t + 6 u^2 u_x + u_{xxx} = 0`) or defocusing (`a₂ / κ < 0`,
   `u_t - 6 u^2 u_x + u_{xxx} = 0`) modified KdV. -/
theorem polynomial_painleve_integrable_sectors :
    (∀ {m : ℕ}, 1 ≤ m →
      ((∃ n : ℤ, wtcDominantExponent m = (n : ℚ)) ↔ m = 1 ∨ m = 2)) ∧
    (∀ a₀ a₁ κ : ℝ, a₁ ≠ 0 → κ ≠ 0 →
      ∃ Φ : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ),
        (∀ w, Φ w = kdvGalileanTransform a₀ (kdvScaleTransform a₁ κ w)) ∧
        (∀ w, ContDiff ℝ 3 (Φ w) ↔ ContDiff ℝ 3 w) ∧
        (∀ w, IsPgKdVSolution (C a₀ + C a₁ * X) κ (Φ w) ↔
          IsPgKdVSolution (C 6 * X) 1 w)) ∧
    (∀ a₀ a₁ a₂ κ : ℝ, a₂ ≠ 0 → κ ≠ 0 →
      ∃ Φ : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ),
        (∀ w, Φ w = gardnerAffineTransform a₀ a₁ a₂ (mkdvScaleTransform a₂ κ w)) ∧
        (∀ w, ContDiff ℝ 3 (Φ w) ↔ ContDiff ℝ 3 w) ∧
        (∀ w, IsPgKdVSolution (C a₀ + C a₁ * X + C a₂ * X ^ 2) κ (Φ w) ↔
          IsPgKdVSolution (C (6 * Real.sign (a₂ / κ)) * X ^ 2) 1 w) ∧
        (0 < a₂ / κ → ∀ w,
          IsPgKdVSolution (C a₀ + C a₁ * X + C a₂ * X ^ 2) κ (Φ w) ↔
            IsPgKdVSolution (C 6 * X ^ 2) 1 w) ∧
        (a₂ / κ < 0 → ∀ w,
          IsPgKdVSolution (C a₀ + C a₁ * X + C a₂ * X ^ 2) κ (Φ w) ↔
            IsPgKdVSolution (C (-6) * X ^ 2) 1 w)) := by
  refine ⟨fun hm ↦ wtc_integer_pole_order_iff hm, fun a₀ a₁ κ ha₁ hκ ↦ ?_,
    fun a₀ a₁ a₂ κ ha₂ hκ ↦ ?_⟩
  · obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦ_sol, _⟩ := exists_kdv_normal_form a₀ ha₁ hκ
    exact ⟨Φ, hΦ_eq, hΦ_cd, hΦ_sol⟩
  · obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦ_sol, _⟩ := exists_mkdv_normal_form a₀ a₁ ha₂ hκ
    refine ⟨Φ, hΦ_eq, hΦ_cd, hΦ_sol, fun hpos w ↦ ?_, fun hneg w ↦ ?_⟩
    · simpa [Real.sign_of_pos hpos] using hΦ_sol w
    · simpa [Real.sign_of_neg hneg] using hΦ_sol w

/-- Formulation of the Painlevé-integrable polynomial classification directly on `charPoly a`
for degree `m = 1` (`a 1 ≠ 0`) and degree `m = 2` (`a 2 ≠ 0`). -/
theorem charPoly_painleve_integrable_sectors :
    (∀ (a : Fin 2 → ℝ) (κ : ℝ), a 1 ≠ 0 → κ ≠ 0 →
      ∃ Φ : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ),
        ∀ w, IsPgKdVSolution (charPoly a) κ (Φ w) ↔ IsPgKdVSolution (C 6 * X) 1 w) ∧
    (∀ (a : Fin 3 → ℝ) (κ : ℝ), a 2 ≠ 0 → κ ≠ 0 →
      ∃ Φ : (ℝ × ℝ → ℝ) ≃ (ℝ × ℝ → ℝ),
        ∀ w, IsPgKdVSolution (charPoly a) κ (Φ w) ↔
          IsPgKdVSolution (C (6 * Real.sign (a 2 / κ)) * X ^ 2) 1 w) := by
  refine ⟨fun a κ ha₁ hκ ↦ ?_, fun a κ ha₂ hκ ↦ ?_⟩
  · obtain ⟨Φ, -, -, hΦ_sol, -⟩ := exists_kdv_normal_form (a 0) ha₁ hκ
    exact ⟨Φ, fun w ↦ by simpa [charPoly_fin_two] using hΦ_sol w⟩
  · obtain ⟨Φ, -, -, hΦ_sol, -⟩ := exists_mkdv_normal_form (a 0) (a 1) ha₂ hκ
    exact ⟨Φ, fun w ↦ by simpa [charPoly_fin_three] using hΦ_sol w⟩

end ClassificationTheorem

end AffineNormalForms

end Papers.arxiv_2609_12006
