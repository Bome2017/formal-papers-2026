module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingzhou Ji, Li-Shi Luo, "Residual-Driven Lattice Boltzmann Equation. Part I: Framework and
Nonlinear Solution Methods", arXiv:2611.22078 (v1), https://arxiv.org/abs/2611.22078v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_22078.D2Q9Model
public import Papers.arxiv_2611_22078.ResidualOperator

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# Spacetime Calculus and Pull-Residual Taylor Expansion

Spacetime differential operators, pull-form D2Q9 collision-streaming operators, smoothness,
linearity, and commutation lemmas on `ℝ × EuclideanSpace ℝ (Fin 2)`, and the quantitative Taylor
expansion of the pull residual from Appendix A of Xingzhou Ji and Li-Shi Luo, *Residual-Driven
Lattice Boltzmann Equation. Part I: Framework and Nonlinear Solution Methods*
(`arXiv:2611.22078v1`).

## Main declarations

- **Spacetime differential operators and pull fields**:
  - `Papers.arxiv_2611_22078.timeDeriv`, `Papers.arxiv_2611_22078.spaceDirDeriv`,
    `Papers.arxiv_2611_22078.partialCoord`, `Papers.arxiv_2611_22078.laplacian2D`,
    `Papers.arxiv_2611_22078.div2D`, `Papers.arxiv_2611_22078.transportOp`,
    `Papers.arxiv_2611_22078.pullField`, `Papers.arxiv_2611_22078.pullCollisionStream`.
- **Smoothness, linearity, and commutation**:
  - `Papers.arxiv_2611_22078.spaceDirDeriv_eq_sum_partialCoord`,
    `Papers.arxiv_2611_22078.contDiff_timeDeriv`,
    `Papers.arxiv_2611_22078.contDiff_spaceDirDeriv`,
    `Papers.arxiv_2611_22078.contDiff_partialCoord`,
    `Papers.arxiv_2611_22078.timeDeriv_spaceDirDeriv_comm`,
    `Papers.arxiv_2611_22078.spaceDirDeriv_comm`,
    `Papers.arxiv_2611_22078.partialCoord_comm`,
    `Papers.arxiv_2611_22078.timeDeriv_partialCoord_comm`.
  - `Papers.arxiv_2611_22078.timeDeriv_add`, `Papers.arxiv_2611_22078.timeDeriv_const_mul`,
    `Papers.arxiv_2611_22078.timeDeriv_sum`, `Papers.arxiv_2611_22078.spaceDirDeriv_add`,
    `Papers.arxiv_2611_22078.spaceDirDeriv_const_mul`,
    `Papers.arxiv_2611_22078.spaceDirDeriv_sum`, `Papers.arxiv_2611_22078.partialCoord_add`,
    `Papers.arxiv_2611_22078.partialCoord_const_mul`,
    `Papers.arxiv_2611_22078.partialCoord_sum`,
    `Papers.arxiv_2611_22078.spaceDirDeriv_sq_eq_sum_partialCoord`,
    `Papers.arxiv_2611_22078.transportOp_add`,
    `Papers.arxiv_2611_22078.transportOp_const_mul`,
    `Papers.arxiv_2611_22078.transportOp_sq_expand`,
    `Papers.arxiv_2611_22078.contDiff_pullField`,
    `Papers.arxiv_2611_22078.pullField_timeDeriv_shift`.
- **Taylor expansion of the pull residual**:
  - `Papers.arxiv_2611_22078.space_taylor_one_remainder`,
    `Papers.arxiv_2611_22078.space_taylor_two_remainder`,
    `Papers.arxiv_2611_22078.pullResidual_taylor_identity`,
    `Papers.arxiv_2611_22078.pullResidual_taylor_bound`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2611.22078v1`), Appendix A:
- `\label{app:ce}`, `\label{app:ce-expansion}` (`lines 2118–2254`): spacetime differential
  operators, pull distribution, and Taylor expansion `\label{eq:ce-taylor}`.
-/

@[expose] public section

namespace Papers.arxiv_2611_22078

open Set
open scoped InnerProductSpace

/-! ### Spacetime differential operators and pull distribution -/

/-- Partial derivative with respect to physical time `∂_t g(t, r)`. -/
noncomputable def timeDeriv (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s ↦ g s r) t

theorem timeDeriv_def (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    timeDeriv g = fun t r ↦ deriv (fun s ↦ g s r) t := rfl

@[simp, grind =]
theorem timeDeriv_apply (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    timeDeriv g t r = deriv (fun s ↦ g s r) t := rfl

/-- Spatial directional derivative `(v · ∇) g(t, r)`. -/
noncomputable def spaceDirDeriv (v : EuclideanSpace ℝ (Fin 2))
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ g t y) r v

theorem spaceDirDeriv_def (v : EuclideanSpace ℝ (Fin 2))
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    spaceDirDeriv v g = fun t r ↦ fderiv ℝ (fun y ↦ g t y) r v := rfl

@[simp, grind =]
theorem spaceDirDeriv_apply (v : EuclideanSpace ℝ (Fin 2))
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    spaceDirDeriv v g t r = fderiv ℝ (fun y ↦ g t y) r v := rfl

/-- Spatial coordinate partial derivative `∂_i g(t, r)` for `i ∈ Fin 2`. -/
noncomputable def partialCoord (i : Fin 2) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  spaceDirDeriv (EuclideanSpace.single i 1) g t r

theorem partialCoord_def (i : Fin 2) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    partialCoord i g = fun t r ↦ spaceDirDeriv (EuclideanSpace.single i 1) g t r := rfl

@[simp, grind =]
theorem partialCoord_apply (i : Fin 2) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    partialCoord i g t r = fderiv ℝ (fun y ↦ g t y) r (EuclideanSpace.single i 1) := rfl

/-- Two-dimensional spatial Laplacian `Δ g(t, r) = ∑_i ∂_i ∂_i g(t, r)`. -/
noncomputable def laplacian2D (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, partialCoord i (partialCoord i g) t r

theorem laplacian2D_def (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    laplacian2D g = fun t r ↦ ∑ i : Fin 2, partialCoord i (partialCoord i g) t r := rfl

theorem laplacian2D_apply (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D g t r = ∑ i : Fin 2, partialCoord i (partialCoord i g) t r := rfl

/-- Two-dimensional spatial divergence `∇ · u(t, r) = ∑_i ∂_i (u_i)(t, r)`. -/
noncomputable def div2D (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i) t r

theorem div2D_def (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    div2D u = fun t r ↦ ∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i) t r := rfl

theorem div2D_apply (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    div2D u t r = ∑ i : Fin 2, partialCoord i (fun s y ↦ u s y i) t r := rfl

/-- Physical-time transport operator `K_α g = ∂_t g + (ξ_α · ∇) g`. -/
noncomputable def transportOp (c : ℝ) (α : Fin 9) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  timeDeriv g t r + spaceDirDeriv (d2q9Xi c α) g t r

theorem transportOp_def (c : ℝ) (α : Fin 9) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    transportOp c α g = fun t r ↦ timeDeriv g t r + spaceDirDeriv (d2q9Xi c α) g t r := rfl

theorem transportOp_apply (c : ℝ) (α : Fin 9) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    transportOp c α g t r = timeDeriv g t r + spaceDirDeriv (d2q9Xi c α) g t r := rfl

/-- Pull distribution `f_{\cev{\alpha}}(t, r) := f_α(t, r - δ_t ξ_α)`. -/
def pullField (c δt : ℝ) (f : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f α t (r - δt • d2q9Xi c α)

theorem pullField_def (c δt : ℝ) (f : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    pullField c δt f = fun α t r ↦ f α t (r - δt • d2q9Xi c α) := rfl

@[simp, grind =]
theorem pullField_apply (c δt : ℝ) (f : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    pullField c δt f α t r = f α t (r - δt • d2q9Xi c α) := rfl

/-- Continuous-space pull-form D2Q9 BGK collision-streaming update `T_δ(f)`. -/
noncomputable def pullCollisionStream (c δt ω : ℝ)
    (f f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pullField c δt f α t r +
    bgkCollisionScaled ω (fun β ↦ f β t (r - δt • d2q9Xi c α))
      (fun β ↦ f0 β t (r - δt • d2q9Xi c α)) α

theorem pullCollisionStream_def (c δt ω : ℝ)
    (f f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    pullCollisionStream c δt ω f f0 = fun α t r ↦
      pullField c δt f α t r +
        bgkCollisionScaled ω (fun β ↦ f β t (r - δt • d2q9Xi c α))
          (fun β ↦ f0 β t (r - δt • d2q9Xi c α)) α := rfl

theorem pullCollisionStream_apply (c δt ω : ℝ)
    (f f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    pullCollisionStream c δt ω f f0 α t r =
      pullField c δt f α t r +
        bgkCollisionScaled ω (fun β ↦ f β t (r - δt • d2q9Xi c α))
          (fun β ↦ f0 β t (r - δt • d2q9Xi c α)) α := rfl

/-! ### Basic smoothness, linearity, and partial-derivative commutation -/

private lemma space_decomp_two (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

theorem spaceDirDeriv_eq_sum_partialCoord (v : EuclideanSpace ℝ (Fin 2))
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (fun y ↦ g t y) r) :
    spaceDirDeriv v g t r = ∑ i : Fin 2, v i * partialCoord i g t r := by
  obtain ⟨L, hL⟩ := hg
  simp only [spaceDirDeriv_apply, partialCoord_apply, hL.fderiv]
  conv_lhs => rw [space_decomp_two v]
  simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_two]

private lemma contDiff_timeSlice {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ) :
    ContDiff ℝ n (fun y ↦ g t y) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_spaceSlice {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hg : ContDiff ℝ n (Function.uncurry g)) (r : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ n (fun s ↦ g s r) :=
  hg.comp (contDiff_id.prodMk contDiff_const)

private lemma differentiableAt_timeSlice {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun s ↦ g s r) t :=
  (contDiff_spaceSlice hg r).differentiable (Nat.cast_ne_zero.mpr (by omega)) t

private lemma differentiableAt_spaceSlice {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ g t y) r :=
  (contDiff_timeSlice hg t).differentiable (Nat.cast_ne_zero.mpr (by omega)) r

private lemma timeDeriv_eq_fderiv_uncurry {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    timeDeriv g t r = fderiv ℝ (Function.uncurry g) (t, r) (1, 0) := by
  have hG : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (t, r)) (t, r) :=
    (hg.differentiable (Nat.cast_ne_zero.mpr (by omega)) (t, r)).hasFDerivAt
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, r)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  exact (hG.comp_hasDerivAt t hpath).deriv

private lemma spaceDirDeriv_eq_fderiv_uncurry (v : EuclideanSpace ℝ (Fin 2))
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    spaceDirDeriv v g t r = fderiv ℝ (Function.uncurry g) (t, r) (0, v) := by
  have hG : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (t, r)) (t, r) :=
    (hg.differentiable (Nat.cast_ne_zero.mpr (by omega)) (t, r)).hasFDerivAt
  have hpath : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) r :=
    (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)
  have hc := (hG.comp r hpath).fderiv
  rw [spaceDirDeriv_apply, show (fun y ↦ g t y) = Function.uncurry g ∘ Prod.mk t from rfl, hc]
  rfl

/-- Time derivative preserves `ContDiff ℝ m` regularity (losing one derivative). -/
theorem contDiff_timeDeriv {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) :
    ContDiff ℝ m (Function.uncurry (timeDeriv g)) := by
  have heq : Function.uncurry (timeDeriv g) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨t, r⟩
    exact timeDeriv_eq_fderiv_uncurry (Nat.le_add_left 1 m) hg t r
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1, (0 : EuclideanSpace ℝ (Fin 2)))).contDiff.comp
    (hg.fderiv_right le_rfl)

/-- Spatial directional derivative preserves `ContDiff ℝ m` regularity (losing one derivative). -/
theorem contDiff_spaceDirDeriv (v : EuclideanSpace ℝ (Fin 2))
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) :
    ContDiff ℝ m (Function.uncurry (spaceDirDeriv v g)) := by
  have heq : Function.uncurry (spaceDirDeriv v g) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (Function.uncurry g) p (0, v) := by
    ext ⟨t, r⟩
    exact spaceDirDeriv_eq_fderiv_uncurry v (Nat.le_add_left 1 m) hg t r
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), v)).contDiff.comp (hg.fderiv_right le_rfl)

/-- Spatial coordinate partial derivative preserves `ContDiff ℝ m` regularity. -/
theorem contDiff_partialCoord (i : Fin 2)
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) :
    ContDiff ℝ m (Function.uncurry (partialCoord i g)) :=
  contDiff_spaceDirDeriv (EuclideanSpace.single i 1) hg

private lemma fderiv_eval_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} (hG : ContDiff ℝ 2 G) (x u w : E) :
    fderiv ℝ (fun p ↦ fderiv ℝ G p u) x w = fderiv ℝ (fun p ↦ fderiv ℝ G p w) x u := by
  have h1 : HasFDerivAt (fun p ↦ fderiv ℝ G p u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ G) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have h2 : HasFDerivAt (fun p ↦ fderiv ℝ G p w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ G) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
      ((hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hG.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) w u

/-- Mixed time-space derivatives commute on `C²` spacetime fields. -/
theorem timeDeriv_spaceDirDeriv_comm (v : EuclideanSpace ℝ (Fin 2))
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    timeDeriv (spaceDirDeriv v g) t r = spaceDirDeriv v (timeDeriv g) t r := by
  have hs : Function.uncurry (spaceDirDeriv v g) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (Function.uncurry g) p (0, v) := by
    ext ⟨s, y⟩
    exact spaceDirDeriv_eq_fderiv_uncurry v (by decide) hg s y
  have ht : Function.uncurry (timeDeriv g) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨s, y⟩
    exact timeDeriv_eq_fderiv_uncurry (by decide) hg s y
  have hcs : ContDiff ℝ 1 (Function.uncurry (spaceDirDeriv v g)) := contDiff_spaceDirDeriv v hg
  have hct : ContDiff ℝ 1 (Function.uncurry (timeDeriv g)) := contDiff_timeDeriv hg
  rw [timeDeriv_eq_fderiv_uncurry le_rfl hcs t r, spaceDirDeriv_eq_fderiv_uncurry v le_rfl hct t r]
  rw [hs, ht]
  exact fderiv_eval_symm hg (t, r) (0, v) (1, 0)

/-- Spatial directional derivatives commute on `C²` spacetime fields. -/
theorem spaceDirDeriv_comm (v w : EuclideanSpace ℝ (Fin 2))
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    spaceDirDeriv v (spaceDirDeriv w g) t r = spaceDirDeriv w (spaceDirDeriv v g) t r := by
  have hw : Function.uncurry (spaceDirDeriv w g) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (Function.uncurry g) p (0, w) := by
    ext ⟨s, y⟩
    exact spaceDirDeriv_eq_fderiv_uncurry w (by decide) hg s y
  have hv : Function.uncurry (spaceDirDeriv v g) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (Function.uncurry g) p (0, v) := by
    ext ⟨s, y⟩
    exact spaceDirDeriv_eq_fderiv_uncurry v (by decide) hg s y
  have hcw : ContDiff ℝ 1 (Function.uncurry (spaceDirDeriv w g)) := contDiff_spaceDirDeriv w hg
  have hcv : ContDiff ℝ 1 (Function.uncurry (spaceDirDeriv v g)) := contDiff_spaceDirDeriv v hg
  rw [spaceDirDeriv_eq_fderiv_uncurry v le_rfl hcw t r,
    spaceDirDeriv_eq_fderiv_uncurry w le_rfl hcv t r, hw, hv]
  exact fderiv_eval_symm hg (t, r) (0, w) (0, v)

/-- Coordinate partial derivatives commute on `C²` spacetime fields. -/
theorem partialCoord_comm (i j : Fin 2)
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    partialCoord i (partialCoord j g) t r = partialCoord j (partialCoord i g) t r :=
  spaceDirDeriv_comm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) hg t r

/-- Time derivative and coordinate partial derivative commute on `C²` spacetime fields. -/
theorem timeDeriv_partialCoord_comm (i : Fin 2)
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    timeDeriv (partialCoord i g) t r = partialCoord i (timeDeriv g) t r :=
  timeDeriv_spaceDirDeriv_comm (EuclideanSpace.single i 1) hg t r

/-- Additivity of `timeDeriv`. -/
theorem timeDeriv_add {g1 g2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (h1 : DifferentiableAt ℝ (fun s ↦ g1 s r) t) (h2 : DifferentiableAt ℝ (fun s ↦ g2 s r) t) :
    timeDeriv (fun s y ↦ g1 s y + g2 s y) t r = timeDeriv g1 t r + timeDeriv g2 t r :=
  deriv_add h1 h2

/-- Scalar multiplication homogeneity of `timeDeriv`. -/
theorem timeDeriv_const_mul (a : ℝ) {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (fun s ↦ g s r) t) :
    timeDeriv (fun s y ↦ a * g s y) t r = a * timeDeriv g t r :=
  deriv_const_mul a hg

/-- Finite-sum linearity of `timeDeriv`. -/
theorem timeDeriv_sum {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (fun τ ↦ g i τ r) t) :
    timeDeriv (fun τ y ↦ ∑ i ∈ s, g i τ y) t r = ∑ i ∈ s, timeDeriv (g i) t r := by
  have hsum_fn : (fun τ ↦ ∑ i ∈ s, g i τ r) = ∑ i ∈ s, fun τ ↦ g i τ r := by
    ext τ
    simp
  rw [timeDeriv_apply, hsum_fn, deriv_sum hg]
  rfl

/-- Additivity of `spaceDirDeriv`. -/
theorem spaceDirDeriv_add (v : EuclideanSpace ℝ (Fin 2))
    {g1 g2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (h1 : DifferentiableAt ℝ (fun y ↦ g1 t y) r) (h2 : DifferentiableAt ℝ (fun y ↦ g2 t y) r) :
    spaceDirDeriv v (fun s y ↦ g1 s y + g2 s y) t r =
      spaceDirDeriv v g1 t r + spaceDirDeriv v g2 t r := by
  rw [spaceDirDeriv_apply, spaceDirDeriv_apply, spaceDirDeriv_apply]
  change fderiv ℝ ((fun y ↦ g1 t y) + (fun y ↦ g2 t y)) r v = _
  rw [fderiv_add h1 h2]
  rfl

/-- Scalar multiplication homogeneity of `spaceDirDeriv`. -/
theorem spaceDirDeriv_const_mul (v : EuclideanSpace ℝ (Fin 2)) (a : ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (fun y ↦ g t y) r) :
    spaceDirDeriv v (fun s y ↦ a * g s y) t r = a * spaceDirDeriv v g t r := by
  rw [spaceDirDeriv_apply, spaceDirDeriv_apply]
  change fderiv ℝ (a • fun y ↦ g t y) r v = _
  rw [fderiv_const_smul hg]
  simp [smul_eq_mul]

/-- Finite-sum linearity of `spaceDirDeriv`. -/
theorem spaceDirDeriv_sum (v : EuclideanSpace ℝ (Fin 2)) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ g i t y) r) :
    spaceDirDeriv v (fun τ y ↦ ∑ i ∈ s, g i τ y) t r =
      ∑ i ∈ s, spaceDirDeriv v (g i) t r := by
  have hsum_fn : (fun y ↦ ∑ i ∈ s, g i t y) = ∑ i ∈ s, fun y ↦ g i t y := by
    ext y
    simp
  have hf : fderiv ℝ (fun y ↦ ∑ i ∈ s, g i t y) r = ∑ i ∈ s, fderiv ℝ (fun y ↦ g i t y) r := by
    rw [hsum_fn]
    exact fderiv_sum hg
  simp only [spaceDirDeriv_apply, hf, FunLike.coe_sum, Finset.sum_apply]

/-- Additivity of `partialCoord`. -/
theorem partialCoord_add (i : Fin 2) {g1 g2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (h1 : DifferentiableAt ℝ (fun y ↦ g1 t y) r) (h2 : DifferentiableAt ℝ (fun y ↦ g2 t y) r) :
    partialCoord i (fun s y ↦ g1 s y + g2 s y) t r =
      partialCoord i g1 t r + partialCoord i g2 t r :=
  spaceDirDeriv_add (EuclideanSpace.single i 1) h1 h2

/-- Scalar multiplication homogeneity of `partialCoord`. -/
theorem partialCoord_const_mul (i : Fin 2) (a : ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ (fun y ↦ g t y) r) :
    partialCoord i (fun s y ↦ a * g s y) t r = a * partialCoord i g t r :=
  spaceDirDeriv_const_mul (EuclideanSpace.single i 1) a hg

/-- Finite-sum linearity of `partialCoord`. -/
theorem partialCoord_sum (i : Fin 2) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ k ∈ s, DifferentiableAt ℝ (fun y ↦ g k t y) r) :
    partialCoord i (fun τ y ↦ ∑ k ∈ s, g k τ y) t r =
      ∑ k ∈ s, partialCoord i (g k) t r :=
  spaceDirDeriv_sum (EuclideanSpace.single i 1) s g hg

/-- Expansion of the squared spatial directional derivative in coordinate partials. -/
theorem spaceDirDeriv_sq_eq_sum_partialCoord (v : EuclideanSpace ℝ (Fin 2))
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    spaceDirDeriv v (spaceDirDeriv v g) t r =
      ∑ i : Fin 2, ∑ j : Fin 2, v i * v j * partialCoord i (partialCoord j g) t r := by
  have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      DifferentiableAt ℝ (fun y ↦ v j * partialCoord j g t y) r := by
    intro j _
    exact ((contDiff_timeSlice (contDiff_partialCoord j hg) t).differentiable
      one_ne_zero r).const_mul _
  rw [spaceDirDeriv_eq_sum_partialCoord v
    (differentiableAt_spaceSlice le_rfl (contDiff_spaceDirDeriv v hg) t r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun s y ↦ spaceDirDeriv v g s y) =
      fun s y ↦ ∑ j : Fin 2, v j * partialCoord j g s y := by
    ext s y
    exact spaceDirDeriv_eq_sum_partialCoord v (differentiableAt_spaceSlice (by decide) hg s y)
  have hp : partialCoord i (spaceDirDeriv v g) t r =
      ∑ j : Fin 2, v j * partialCoord i (partialCoord j g) t r := by
    rw [show partialCoord i (spaceDirDeriv v g) t r =
        partialCoord i (fun s y ↦ ∑ j : Fin 2, v j * partialCoord j g s y) t r by
      simp [partialCoord_apply, hfun]]
    rw [partialCoord_sum i Finset.univ (fun j s y ↦ v j * partialCoord j g s y) hdiff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact partialCoord_const_mul i (v j)
      ((contDiff_timeSlice (contDiff_partialCoord j hg) t).differentiable one_ne_zero r)
  rw [hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Additivity of `transportOp`. -/
theorem transportOp_add (c : ℝ) (α : Fin 9) {g1 g2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (ht1 : DifferentiableAt ℝ (fun s ↦ g1 s r) t) (ht2 : DifferentiableAt ℝ (fun s ↦ g2 s r) t)
    (hs1 : DifferentiableAt ℝ (fun y ↦ g1 t y) r) (hs2 : DifferentiableAt ℝ (fun y ↦ g2 t y) r) :
    transportOp c α (fun s y ↦ g1 s y + g2 s y) t r =
      transportOp c α g1 t r + transportOp c α g2 t r := by
  rw [transportOp_apply, transportOp_apply, transportOp_apply,
    timeDeriv_add ht1 ht2, spaceDirDeriv_add (d2q9Xi c α) hs1 hs2]
  ring

/-- Scalar multiplication homogeneity of `transportOp`. -/
theorem transportOp_const_mul (c : ℝ) (α : Fin 9) (a : ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {r : EuclideanSpace ℝ (Fin 2)}
    (ht : DifferentiableAt ℝ (fun s ↦ g s r) t)
    (hs : DifferentiableAt ℝ (fun y ↦ g t y) r) :
    transportOp c α (fun s y ↦ a * g s y) t r = a * transportOp c α g t r := by
  rw [transportOp_apply, transportOp_apply, timeDeriv_const_mul a ht,
    spaceDirDeriv_const_mul _ _ hs]
  ring

/-- Expansion of `K_α (K_α g)` into pure time, mixed, and pure spatial second derivatives. -/
theorem transportOp_sq_expand (c : ℝ) (α : Fin 9)
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    transportOp c α (transportOp c α g) t r =
      timeDeriv (timeDeriv g) t r +
        2 * spaceDirDeriv (d2q9Xi c α) (timeDeriv g) t r +
        spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) g) t r := by
  have ht : ContDiff ℝ 1 (Function.uncurry (timeDeriv g)) := contDiff_timeDeriv hg
  have hs : ContDiff ℝ 1 (Function.uncurry (spaceDirDeriv (d2q9Xi c α) g)) :=
    contDiff_spaceDirDeriv (d2q9Xi c α) hg
  have ht_t := differentiableAt_timeSlice le_rfl ht t r
  have hs_t := differentiableAt_timeSlice le_rfl hs t r
  have ht_s := differentiableAt_spaceSlice le_rfl ht t r
  have hs_s := differentiableAt_spaceSlice le_rfl hs t r
  rw [transportOp_apply]
  have h1 : timeDeriv (transportOp c α g) t r =
      timeDeriv (timeDeriv g) t r + timeDeriv (spaceDirDeriv (d2q9Xi c α) g) t r :=
    timeDeriv_add ht_t hs_t
  have h2 : spaceDirDeriv (d2q9Xi c α) (transportOp c α g) t r =
      spaceDirDeriv (d2q9Xi c α) (timeDeriv g) t r +
        spaceDirDeriv (d2q9Xi c α) (spaceDirDeriv (d2q9Xi c α) g) t r :=
    spaceDirDeriv_add (d2q9Xi c α) ht_s hs_s
  rw [h1, h2, timeDeriv_spaceDirDeriv_comm (d2q9Xi c α) hg t r]
  ring

/-! ### Quantitative Taylor expansion and pull residual identity -/

private lemma line_deriv_one {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (r v : EuclideanSpace ℝ (Fin 2)) :
    ∀ s : ℝ, deriv (fun τ : ℝ ↦ h (r + τ • v)) s = fderiv ℝ h (r + s • v) v := by
  intro s
  have hH : HasFDerivAt h (fderiv ℝ h (r + s • v)) (r + s • v) :=
    (hh.differentiable two_ne_zero (r + s • v)).hasFDerivAt
  have hp : HasDerivAt (fun τ : ℝ ↦ r + τ • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add r
  exact (hH.comp_hasDerivAt s hp).deriv

private lemma line_deriv_two {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (r v : EuclideanSpace ℝ (Fin 2)) :
    ∀ s : ℝ, iteratedDeriv 2 (fun τ : ℝ ↦ h (r + τ • v)) s =
      fderiv ℝ (fun y ↦ fderiv ℝ h y v) (r + s • v) v := by
  intro s
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun τ : ℝ ↦ h (r + τ • v)) = fun τ : ℝ ↦ fderiv ℝ h (r + τ • v) v := by
    ext τ
    exact line_deriv_one hh r v τ
  rw [hfun]
  have hf' : ContDiff ℝ 1 (fun y ↦ fderiv ℝ h y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hh.fderiv_right (m := 1) le_rfl)
  have hH : HasFDerivAt (fun y ↦ fderiv ℝ h y v)
      (fderiv ℝ (fun y ↦ fderiv ℝ h y v) (r + s • v)) (r + s • v) :=
    (hf'.differentiable one_ne_zero (r + s • v)).hasFDerivAt
  have hp : HasDerivAt (fun τ : ℝ ↦ r + τ • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add r
  exact (hH.comp_hasDerivAt s hp).deriv

private lemma line_deriv_three {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 3 h)
    (r v : EuclideanSpace ℝ (Fin 2)) :
    ∀ s : ℝ, iteratedDeriv 3 (fun τ : ℝ ↦ h (r + τ • v)) s =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ h z v) y v) (r + s • v) v := by
  intro s
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 (fun τ : ℝ ↦ h (r + τ • v)) =
      fun τ : ℝ ↦ fderiv ℝ (fun y ↦ fderiv ℝ h y v) (r + τ • v) v := by
    ext τ
    exact line_deriv_two hh.of_succ r v τ
  rw [hfun]
  have hf' : ContDiff ℝ 2 (fun y ↦ fderiv ℝ h y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hh.fderiv_right (m := 2) le_rfl)
  have hf'' : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ h z v) y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf'.fderiv_right (m := 1) le_rfl)
  have hH : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ h z v) y v)
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ h z v) y v) (r + s • v)) (r + s • v) :=
    (hf''.differentiable one_ne_zero (r + s • v)).hasFDerivAt
  have hp : HasDerivAt (fun τ : ℝ ↦ r + τ • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add r
  exact (hH.comp_hasDerivAt s hp).deriv

/-- First-order directional Taylor remainder bound along `r + δt • v`. -/
theorem space_taylor_one_remainder {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (r v : EuclideanSpace ℝ (Fin 2)) {M : ℝ}
    (hbound : ∀ y, |fderiv ℝ (fun z ↦ fderiv ℝ h z v) y v| ≤ M) (δt : ℝ) :
    |h (r + δt • v) - (h r + δt * fderiv ℝ h r v)| ≤ M * δt ^ 2 / 2 := by
  by_cases hδ : δt = 0
  · subst hδ
    simp only [zero_smul, add_zero, zero_mul, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, le_refl]
  · let φ : ℝ → ℝ := fun τ ↦ h (r + τ • v)
    have hφ : ContDiff ℝ 2 φ :=
      hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    obtain ⟨s', _, hs'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (Ne.symm hδ)
      hφ.contDiffOn
    have hu : UniqueDiffOn ℝ (uIcc 0 δt) := uniqueDiffOn_uIcc (Ne.symm hδ)
    have htay : taylorWithinEval φ 1 (uIcc 0 δt) 0 δt = h r + δt * fderiv ℝ h r v := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : iteratedDerivWithin 0 φ (uIcc 0 δt) 0 = h r := by
        simp [iteratedDerivWithin_zero, φ]
      have h1 : iteratedDerivWithin 1 φ (uIcc 0 δt) 0 = fderiv ℝ h r v := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le (by norm_cast))
          left_mem_uIcc, iteratedDeriv_one]
        simpa using line_deriv_one hh r v 0
      rw [h0, h1]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
        one_mul, Nat.factorial_one, sub_zero, pow_one]
    rw [htay, line_deriv_two hh r v s'] at hs'
    have hrem : h (r + δt • v) - (h r + δt * fderiv ℝ h r v) =
        fderiv ℝ (fun z ↦ fderiv ℝ h z v) (r + s' • v) v * δt ^ 2 / 2 := by
      simpa [φ, Nat.factorial] using hs'
    rw [hrem, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbound (r + s' • v)) (sq_nonneg δt)) (by norm_num)

/-- Second-order directional Taylor remainder bound along `r + δt • v`. -/
theorem space_taylor_two_remainder {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 3 h)
    (r v : EuclideanSpace ℝ (Fin 2)) {M : ℝ}
    (hbound : ∀ y, |fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ h w v) z v) y v| ≤ M)
    (δt : ℝ) :
    |h (r + δt • v) -
        (h r + δt * fderiv ℝ h r v +
          (δt ^ 2 / 2) * fderiv ℝ (fun z ↦ fderiv ℝ h z v) r v)| ≤
      M * |δt| ^ 3 / 6 := by
  by_cases hδ : δt = 0
  · subst hδ
    simp only [zero_smul, add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_self, abs_zero, mul_zero, le_refl]
  · let φ : ℝ → ℝ := fun τ ↦ h (r + τ • v)
    have hφ : ContDiff ℝ 3 φ :=
      hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    obtain ⟨s', _, hs'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) (Ne.symm hδ)
      hφ.contDiffOn
    have hu : UniqueDiffOn ℝ (uIcc 0 δt) := uniqueDiffOn_uIcc (Ne.symm hδ)
    have htay : taylorWithinEval φ 2 (uIcc 0 δt) 0 δt =
        h r + δt * fderiv ℝ h r v +
          (δt ^ 2 / 2) * fderiv ℝ (fun z ↦ fderiv ℝ h z v) r v := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : iteratedDerivWithin 0 φ (uIcc 0 δt) 0 = h r := by
        simp [iteratedDerivWithin_zero, φ]
      have h1 : iteratedDerivWithin 1 φ (uIcc 0 δt) 0 = fderiv ℝ h r v := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le (by norm_cast))
          left_mem_uIcc, iteratedDeriv_one]
        simpa using line_deriv_one hh.of_succ r v 0
      have h2 : iteratedDerivWithin 2 φ (uIcc 0 δt) 0 =
          fderiv ℝ (fun z ↦ fderiv ℝ h z v) r v := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le (by norm_cast))
          left_mem_uIcc]
        simpa using line_deriv_two hh.of_succ r v 0
      rw [h0, h1, h2]
      simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, inv_one, pow_zero,
        mul_one, smul_eq_mul, one_mul, sub_zero, pow_one]
      ring
    rw [htay, line_deriv_three hh r v s'] at hs'
    have hrem : h (r + δt • v) -
        (h r + δt * fderiv ℝ h r v +
          (δt ^ 2 / 2) * fderiv ℝ (fun z ↦ fderiv ℝ h z v) r v) =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ h z v) y v) (r + s' • v) v * δt ^ 3 / 6 := by
      simpa [φ, Nat.factorial] using hs'
    rw [hrem, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbound (r + s' • v)) (pow_nonneg (abs_nonneg δt) 3))
      (by norm_num)

/-- Pull distribution `pullField` preserves `ContDiff ℝ n` regularity. -/
theorem contDiff_pullField (c δt : ℝ)
    {f : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {α : Fin 9} {n : ℕ}
    (hf : ContDiff ℝ n (Function.uncurry (f α))) :
    ContDiff ℝ n (Function.uncurry (pullField c δt f α)) := by
  have heq : Function.uncurry (pullField c δt f α) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Function.uncurry (f α) (p.1, p.2 - δt • d2q9Xi c α) := by
    ext ⟨t, r⟩
    rfl
  rw [heq]
  exact hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))

/-- Spatial shift cancels the pull-field offset in the time derivative. -/
theorem pullField_timeDeriv_shift (c δt : ℝ)
    (f : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    timeDeriv (pullField c δt f α) t (r + δt • d2q9Xi c α) = timeDeriv (f α) t r := by
  simp [timeDeriv_apply, pullField_apply, add_sub_cancel_right]

/-- Exact Taylor decomposition of the pull-form residual equation.
Separates `∂_t f_{\cev{\alpha}}` into the BGK collision at the upwind point, the directional
transport terms, the physical-time truncation error `DT_f - ∂_t f`, the nonlinear residual
`DT_f + A_δ(f)`, and the spatial/temporal Taylor remainders. -/
theorem pullResidual_taylor_identity (c ω : ℝ) {δt : ℝ} (hδt : δt ≠ 0)
    (f f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (DT : (Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    let ξ := d2q9Xi c α
    let fpull := pullField c δt f α
    timeDeriv fpull t r -
      (bgkCollision ω δt (fun β ↦ f β t (r - δt • ξ)) (fun β ↦ f0 β t (r - δt • ξ)) α -
        (spaceDirDeriv ξ fpull t r +
          δt * ((1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ fpull) t r +
            spaceDirDeriv ξ (timeDeriv fpull) t r))) =
      (DT f α t r + scaledResidual (fun g ↦ pullCollisionStream c δt ω g f0) δt f α t r) -
        (DT f α t r - timeDeriv (f α) t r) -
        (timeDeriv fpull t (r + δt • ξ) -
          (timeDeriv fpull t r + δt * spaceDirDeriv ξ (timeDeriv fpull) t r)) -
        ((fpull t (r + δt • ξ) -
            (fpull t r + δt * spaceDirDeriv ξ fpull t r +
              (δt ^ 2 / 2) * spaceDirDeriv ξ (spaceDirDeriv ξ fpull) t r)) / δt) := by
  intro ξ fpull
  have hshift_f : fpull t (r + δt • ξ) = f α t r := by
    simp [fpull, ξ, pullField_apply, add_sub_cancel_right]
  have hshift_t : timeDeriv fpull t (r + δt • ξ) = timeDeriv (f α) t r :=
    pullField_timeDeriv_shift c δt f α t r
  have hres : scaledResidual (fun g ↦ pullCollisionStream c δt ω g f0) δt f α t r =
      (f α t r - fpull t r) / δt -
        bgkCollision ω δt (fun β ↦ f β t (r - δt • ξ)) (fun β ↦ f0 β t (r - δt • ξ)) α := by
    rw [scaledResidual_apply]
    change δt⁻¹ * (f α t r - pullCollisionStream c δt ω f f0 α t r) = _
    rw [pullCollisionStream_apply, bgkCollisionScaled_apply, bgkCollision_apply]
    change δt⁻¹ * (f α t r - (fpull t r + -ω * (f α t (r - δt • ξ) - f0 α t (r - δt • ξ)))) =
      (f α t r - fpull t r) / δt - -(ω / δt) * (f α t (r - δt • ξ) - f0 α t (r - δt • ξ))
    field_simp [hδt]
    ring
  rw [hres, hshift_f, hshift_t]
  field_simp [hδt]
  ring

/-- Quantitative `O(δt² + |δT|^κ + ε_NL)` error bound for the Taylor-expanded pull residual
`\label{eq:ce-taylor}` under explicit `C³` derivative bounds, physical-time truncation bound,
and nonlinear residual tolerance. -/
theorem pullResidual_taylor_bound (c ω : ℝ) {δt : ℝ} (hδt : δt ≠ 0)
    (f f0 : Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (DT : (Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) →
      Fin 9 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (α : Fin 9) (t : ℝ) (r : EuclideanSpace ℝ (Fin 2))
    (hf : ContDiff ℝ 3 (Function.uncurry (f α)))
    {M2 M3 CT δT κ εNL : ℝ}
    (hb2 : ∀ y, |fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ timeDeriv (pullField c δt f α) t w) z
      (d2q9Xi c α)) y (d2q9Xi c α)| ≤ M2)
    (hb3 : ∀ y, |fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ (fun x ↦ pullField c δt f α t x) w (d2q9Xi c α)) z (d2q9Xi c α)) y
      (d2q9Xi c α)| ≤ M3)
    (hDT : |DT f α t r - timeDeriv (f α) t r| ≤ CT * |δT| ^ κ)
    (hNL : |DT f α t r + scaledResidual (fun g ↦ pullCollisionStream c δt ω g f0) δt f α t r| ≤
      εNL) :
    let ξ := d2q9Xi c α
    let fpull := pullField c δt f α
    |timeDeriv fpull t r -
      (bgkCollision ω δt (fun β ↦ f β t (r - δt • ξ)) (fun β ↦ f0 β t (r - δt • ξ)) α -
        (spaceDirDeriv ξ fpull t r +
          δt * ((1 / 2 : ℝ) * spaceDirDeriv ξ (spaceDirDeriv ξ fpull) t r +
            spaceDirDeriv ξ (timeDeriv fpull) t r)))| ≤
      (M2 / 2 + M3 / 6) * δt ^ 2 + CT * |δT| ^ κ + εNL := by
  intro ξ fpull
  have hfpull : ContDiff ℝ 3 (Function.uncurry fpull) := contDiff_pullField c δt hf
  have hfpull_t : ContDiff ℝ 2 (fun y ↦ timeDeriv fpull t y) :=
    contDiff_timeSlice (contDiff_timeDeriv hfpull) t
  have hfpull_s : ContDiff ℝ 3 (fun y ↦ fpull t y) := contDiff_timeSlice hfpull t
  have hrt := space_taylor_one_remainder hfpull_t r ξ hb2 δt
  have hrs := space_taylor_two_remainder hfpull_s r ξ hb3 δt
  have hrs_div :
      |(fpull t (r + δt • ξ) -
          (fpull t r + δt * spaceDirDeriv ξ fpull t r +
            (δt ^ 2 / 2) * spaceDirDeriv ξ (spaceDirDeriv ξ fpull) t r)) / δt| ≤
        M3 * δt ^ 2 / 6 := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hδt)]
    have hpow : |δt| ^ 3 = δt ^ 2 * |δt| := by
      rw [pow_succ, sq_abs]
    calc
      |fpull t (r + δt • ξ) -
          (fpull t r + δt * spaceDirDeriv ξ fpull t r +
            (δt ^ 2 / 2) * spaceDirDeriv ξ (spaceDirDeriv ξ fpull) t r)| ≤
          M3 * |δt| ^ 3 / 6 := by simpa only [spaceDirDeriv_apply] using hrs
      _ = M3 * δt ^ 2 / 6 * |δt| := by rw [hpow]; ring
  rw [pullResidual_taylor_identity c ω hδt f f0 DT α t r]
  have htri : ∀ a b c d : ℝ, |a - b - c - d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    calc
      |a - b - c - d| ≤ |a - b - c| + |d| := abs_sub _ _
      _ ≤ |a - b| + |c| + |d| := by linarith [abs_sub (a - b) c]
      _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_sub a b]
  have hrt' : |timeDeriv fpull t (r + δt • ξ) -
      (timeDeriv fpull t r + δt * spaceDirDeriv ξ (timeDeriv fpull) t r)| ≤ M2 * δt ^ 2 / 2 := by
    simpa only [spaceDirDeriv_apply] using hrt
  calc
    |(DT f α t r + scaledResidual (fun g ↦ pullCollisionStream c δt ω g f0) δt f α t r) -
        (DT f α t r - timeDeriv (f α) t r) -
        (timeDeriv fpull t (r + δt • ξ) -
          (timeDeriv fpull t r + δt * spaceDirDeriv ξ (timeDeriv fpull) t r)) -
        ((fpull t (r + δt • ξ) -
            (fpull t r + δt * spaceDirDeriv ξ fpull t r +
              (δt ^ 2 / 2) * spaceDirDeriv ξ (spaceDirDeriv ξ fpull) t r)) / δt)|
      ≤ |DT f α t r + scaledResidual (fun g ↦ pullCollisionStream c δt ω g f0) δt f α t r| +
          |DT f α t r - timeDeriv (f α) t r| +
          |timeDeriv fpull t (r + δt • ξ) -
            (timeDeriv fpull t r + δt * spaceDirDeriv ξ (timeDeriv fpull) t r)| +
          |(fpull t (r + δt • ξ) -
              (fpull t r + δt * spaceDirDeriv ξ fpull t r +
                (δt ^ 2 / 2) * spaceDirDeriv ξ (spaceDirDeriv ξ fpull) t r)) / δt| :=
        htri _ _ _ _
    _ ≤ εNL + CT * |δT| ^ κ + M2 * δt ^ 2 / 2 + M3 * δt ^ 2 / 6 := by
        linarith [hNL, hDT, hrt', hrs_div]
    _ = (M2 / 2 + M3 / 6) * δt ^ 2 + CT * |δT| ^ κ + εNL := by ring

end Papers.arxiv_2611_22078
