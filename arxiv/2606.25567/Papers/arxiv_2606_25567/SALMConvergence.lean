module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Jannis Krüger,
   "Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Lojasiewicz
   constraint qualification for Constrained Composite Optimization", arXiv:2606.25567v1,
   https://arxiv.org/abs/2606.25567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25567.Background

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Safeguarded Augmented Lagrangian Method and Convergence to M-Stationarity

Formalization of Section 3.1 of Kanzow and Krüger (`arXiv:2606.25567v1`):
Lagrangian and Hestenes–Powell–Rockafellar augmented Lagrangian functions (`lagrangian`,
`augLagrangian`), subdifferential formulas (`innerLimitingSubdiff_lagrangian_eq`,
`innerLimitingSubdiff_augLagrangian_eq`), the Safeguarded Augmented Lagrangian Method
(`IsSALMSequence`), primal-dual subdifferential equivalence (`lagrangeEquivalence`), composite
M-stationarity (`IsMStationary`), and global convergence of accumulation points
(`mStationary_of_tendsto_salm`, `mStationary_of_mapClusterPt_salm`).

## Main declarations

- `Papers.arxiv_2606_25567.CompositeProgram.lagrangian`,
  `Papers.arxiv_2606_25567.CompositeProgram.augLagrangian`,
  `Papers.arxiv_2606_25567.CompositeProgram.innerLimitingSubdiff_lagrangian_eq`,
  `Papers.arxiv_2606_25567.CompositeProgram.innerLimitingSubdiff_augLagrangian_eq`:
  classical Lagrangian, augmented Lagrangian, and exact Mordukhovich subdifferential formulas.
- `Papers.arxiv_2606_25567.CompositeProgram.IsSALMSequence`,
  `Papers.arxiv_2606_25567.CompositeProgram.lagrangeEquivalence`:
  SALM iterate specification and primal-dual subdifferential equivalence.
- `Papers.arxiv_2606_25567.CompositeProgram.IsMStationary`,
  `Papers.arxiv_2606_25567.CompositeProgram.isMStationary_iff_zero_mem_lagrangian`,
  `Papers.arxiv_2606_25567.CompositeProgram.mStationary_of_tendsto_salm`,
  `Papers.arxiv_2606_25567.CompositeProgram.mStationary_of_mapClusterPt_salm`:
  composite M-stationarity and convergence of SALM accumulation points.

## Source correspondence

Anchored to `SALM_PLCQ.tex` (`arXiv:2606.25567v1`, Section 3):
- Section 3 Lagrangian & augmented Lagrangian: `lagrangian`, `augLagrangian`.
- Algorithm `\ref{algo:SALM}`: `IsSALMSequence`.
- Lemma `\ref{lagrangeEquivalence}`: `lagrangeEquivalence`.
- M-stationarity definition and Theorem `\ref{thm:bounded->KKT}`: `IsMStationary`,
  `mStationary_of_tendsto_salm`, `mStationary_of_mapClusterPt_salm`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set InnerProductSpace VariationalAnalysis
open scoped Topology Gradient

namespace Papers.arxiv_2606_25567

private lemma continuous_gradient_of_contDiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ H).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma tendsto_finset_sum' {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (𝓝 0))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

namespace CompositeProgram

variable {n m p : ℕ}

/-! ### Lagrangian, Augmented Lagrangian, and the Safeguarded ALM -/

/-- The classical Lagrangian function
`L(x, λ, μ) = f(x) + φ(x) + ⟪λ, g(x)⟫ + ⟪μ, h(x)⟫`. -/
noncomputable def lagrangian (P : CompositeProgram n m p)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) : ℝ :=
  P.f x + P.φ x + ⟪lam, P.g x⟫_ℝ + ⟪mu, P.h x⟫_ℝ

/-- Definitional unfolding of `CompositeProgram.lagrangian`. -/
theorem lagrangian_def (P : CompositeProgram n m p)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    P.lagrangian x lam mu = P.f x + P.φ x + ⟪lam, P.g x⟫_ℝ + ⟪mu, P.h x⟫_ℝ := rfl

/-- Evaluation formula for `CompositeProgram.lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply (P : CompositeProgram n m p)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    P.lagrangian x lam mu = P.f x + P.φ x + ⟪lam, P.g x⟫_ℝ + ⟪mu, P.h x⟫_ℝ := rfl

/-- The Hestenes–Powell–Rockafellar augmented Lagrangian function
`L_ρ(x, λ, μ) = f(x) + φ(x) + (ρ / 2) * (‖(g(x) + ρ⁻¹ • λ)_+‖^2 + ‖h(x) + ρ⁻¹ • μ‖^2)`. -/
noncomputable def augLagrangian (P : CompositeProgram n m p) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) : ℝ :=
  P.f x + P.φ x +
    (ρ / 2) * (‖posPart (P.g x + ρ⁻¹ • lam)‖ ^ 2 + ‖P.h x + ρ⁻¹ • mu‖ ^ 2)

/-- Definitional unfolding of `CompositeProgram.augLagrangian`. -/
theorem augLagrangian_def (P : CompositeProgram n m p) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    P.augLagrangian ρ x lam mu = P.f x + P.φ x +
      (ρ / 2) * (‖posPart (P.g x + ρ⁻¹ • lam)‖ ^ 2 + ‖P.h x + ρ⁻¹ • mu‖ ^ 2) := rfl

/-- Evaluation formula for `CompositeProgram.augLagrangian`. -/
@[simp, grind =]
theorem augLagrangian_apply (P : CompositeProgram n m p) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    P.augLagrangian ρ x lam mu = P.f x + P.φ x +
      (ρ / 2) * (‖posPart (P.g x + ρ⁻¹ • lam)‖ ^ 2 + ‖P.h x + ρ⁻¹ • mu‖ ^ 2) := rfl

private noncomputable def lagrangianSmooth (P : CompositeProgram n m p)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.f x + ⟪lam, P.g x⟫_ℝ + ⟪mu, P.h x⟫_ℝ

private lemma contDiff_and_hasGradientAt_lagrangianSmooth {P : CompositeProgram n m p}
    (hf : ContDiff ℝ 1 P.f) (hg : ContDiff ℝ 1 P.g) (hh : ContDiff ℝ 1 P.h)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (P.lagrangianSmooth lam mu) ∧
      HasGradientAt (P.lagrangianSmooth lam mu)
        (gradient P.f x +
          (∑ i : Fin m, lam i • gradient (fun y ↦ P.g y i) x) +
          (∑ j : Fin p, mu j • gradient (fun y ↦ P.h y j) x)) x := by
  have hg_cd : ContDiff ℝ 1 (fun y ↦ ⟪lam, P.g y⟫_ℝ) :=
    contDiff_const.inner (𝕜 := ℝ) hg
  have hh_cd : ContDiff ℝ 1 (fun y ↦ ⟪mu, P.h y⟫_ℝ) :=
    contDiff_const.inner (𝕜 := ℝ) hh
  refine ⟨(hf.add hg_cd).add hh_cd, ?_⟩
  have hf_g : HasGradientAt P.f (gradient P.f x) x :=
    (hf.contDiffAt.differentiableAt one_ne_zero).hasGradientAt
  have hg_g := hasGradientAt_inner_const_left hg lam x
  have hh_g := hasGradientAt_inner_const_left hh mu x
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add]
  exact (hf_g.hasFDerivAt.add hg_g.hasFDerivAt).add hh_g.hasFDerivAt

private noncomputable def augLagrangianSmooth (P : CompositeProgram n m p) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.f x + (ρ / 2) * ‖posPart (P.g x + ρ⁻¹ • u)‖ ^ 2 + (ρ / 2) * ‖P.h x + ρ⁻¹ • v‖ ^ 2

private lemma contDiff_and_hasGradientAt_augLagrangianSmooth {P : CompositeProgram n m p}
    (hf : ContDiff ℝ 1 P.f) (hg : ContDiff ℝ 1 P.g) (hh : ContDiff ℝ 1 P.h)
    {ρ : ℝ} (hρ : 0 < ρ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (P.augLagrangianSmooth ρ u v) ∧
      HasGradientAt (P.augLagrangianSmooth ρ u v)
        (gradient P.f x +
          (∑ i : Fin m, max 0 (u i + ρ * P.g x i) • gradient (fun y ↦ P.g y i) x) +
          (∑ j : Fin p, (v j + ρ * P.h x j) • gradient (fun y ↦ P.h y j) x)) x := by
  obtain ⟨hcd1, hg1⟩ := contDiff_and_hasGradientAt_augIneq hg hρ u x
  obtain ⟨hcd2, hg2⟩ := contDiff_and_hasGradientAt_augEq hh hρ v x
  refine ⟨(hf.add hcd1).add hcd2, ?_⟩
  have hf_g : HasGradientAt P.f (gradient P.f x) x :=
    (hf.contDiffAt.differentiableAt one_ne_zero).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add]
  exact (hf_g.hasFDerivAt.add hg1.hasFDerivAt).add hg2.hasFDerivAt

/-- Explicit formula for the Mordukhovich limiting subdifferential of the Lagrangian
`x ↦ L(x, λ, μ)`. -/
theorem innerLimitingSubdiff_lagrangian_eq {P : CompositeProgram n m p}
    (hf : ContDiff ℝ 1 P.f) (hg : ContDiff ℝ 1 P.g) (hh : ContDiff ℝ 1 P.h)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    innerLimitingSubdiff (fun y ↦ (P.lagrangian y lam mu : EReal)) x =
      {gradient P.f x + z +
        (∑ i : Fin m, lam i • gradient (fun y ↦ P.g y i) x) +
        (∑ j : Fin p, mu j • gradient (fun y ↦ P.h y j) x) |
        z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) x} := by
  obtain ⟨hcd, hgrad⟩ := contDiff_and_hasGradientAt_lagrangianSmooth hf hg hh lam mu x
  have hfun : (fun y ↦ (P.lagrangian y lam mu : EReal)) =
      fun y ↦ (P.lagrangianSmooth lam mu y : EReal) + (P.φ y : EReal) := by
    ext y
    simp only [lagrangian_apply, lagrangianSmooth, ← EReal.coe_add]
    congr 1
    ring
  rw [hfun, innerLimitingSubdiff_add_coe_of_contDiffAt hcd.contDiffAt, hgrad.gradient]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by abel⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by abel⟩

/-- Explicit formula for the Mordukhovich limiting subdifferential of the augmented Lagrangian
`x ↦ L_ρ(x, u, v)` for `ρ > 0`. -/
theorem innerLimitingSubdiff_augLagrangian_eq {P : CompositeProgram n m p}
    (hf : ContDiff ℝ 1 P.f) (hg : ContDiff ℝ 1 P.g) (hh : ContDiff ℝ 1 P.h)
    {ρ : ℝ} (hρ : 0 < ρ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    innerLimitingSubdiff (fun y ↦ (P.augLagrangian ρ y u v : EReal)) x =
      {gradient P.f x + z +
        (∑ i : Fin m, max 0 (u i + ρ * P.g x i) • gradient (fun y ↦ P.g y i) x) +
        (∑ j : Fin p, (v j + ρ * P.h x j) • gradient (fun y ↦ P.h y j) x) |
        z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) x} := by
  obtain ⟨hcd, hgrad⟩ := contDiff_and_hasGradientAt_augLagrangianSmooth hf hg hh hρ u v x
  have hfun : (fun y ↦ (P.augLagrangian ρ y u v : EReal)) =
      fun y ↦ (P.augLagrangianSmooth ρ u v y : EReal) + (P.φ y : EReal) := by
    ext y
    simp only [augLagrangian_apply, augLagrangianSmooth, ← EReal.coe_add]
    congr 1
    ring
  rw [hfun, innerLimitingSubdiff_add_coe_of_contDiffAt hcd.contDiffAt, hgrad.gradient]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by abel⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by abel⟩

/-- Specification of an infinite sequence generated by the Safeguarded Augmented Lagrangian
Method (`Algorithm 3.1`, steps `(S.0)`–`(S.5)`). -/
def IsSALMSequence (P : CompositeProgram n m p)
    (uMax vMin vMax tau gamma : ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (v : ℕ → EuclideanSpace ℝ (Fin p))
    (eps : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (lam : ℕ → EuclideanSpace ℝ (Fin m))
    (mu : ℕ → EuclideanSpace ℝ (Fin p))
    (rho : ℕ → ℝ) : Prop :=
  0 < uMax ∧
  vMin < vMax ∧
  (∀ k i, u k i ∈ Set.Icc 0 uMax) ∧
  (∀ k j, v k j ∈ Set.Icc vMin vMax) ∧
  (∀ k, 0 < eps k) ∧
  Tendsto eps atTop (𝓝 0) ∧
  (∀ i, 0 ≤ lam 0 i) ∧
  0 < rho 0 ∧
  tau ∈ Set.Ioo 0 1 ∧
  1 < gamma ∧
  (∀ k, IsEpsStationaryReal (fun y ↦ P.augLagrangian (rho k) y (u k) (v k))
    (eps k) (x (k + 1))) ∧
  (∀ k i, lam (k + 1) i = max 0 (u k i + rho k * P.g (x (k + 1)) i)) ∧
  (∀ k j, mu (k + 1) j = v k j + rho k * P.h (x (k + 1)) j) ∧
  (∀ k, rho (k + 1) =
    if k = 0 ∨ (‖P.h (x (k + 1))‖ ≤ tau * ‖P.h (x k)‖ ∧
      ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖ ≤
        tau * ‖vecMin (-P.g (x k)) ((rho (k - 1))⁻¹ • u (k - 1))‖)
    then rho k else gamma * rho k)

/-- Definitional unfolding of `CompositeProgram.IsSALMSequence`. -/
theorem isSALMSequence_def (P : CompositeProgram n m p)
    (uMax vMin vMax tau gamma : ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin m))
    (v : ℕ → EuclideanSpace ℝ (Fin p))
    (eps : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (lam : ℕ → EuclideanSpace ℝ (Fin m))
    (mu : ℕ → EuclideanSpace ℝ (Fin p))
    (rho : ℕ → ℝ) :
    P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho =
      (0 < uMax ∧
      vMin < vMax ∧
      (∀ k i, u k i ∈ Set.Icc 0 uMax) ∧
      (∀ k j, v k j ∈ Set.Icc vMin vMax) ∧
      (∀ k, 0 < eps k) ∧
      Tendsto eps atTop (𝓝 0) ∧
      (∀ i, 0 ≤ lam 0 i) ∧
      0 < rho 0 ∧
      tau ∈ Set.Ioo 0 1 ∧
      1 < gamma ∧
      (∀ k, IsEpsStationaryReal (fun y ↦ P.augLagrangian (rho k) y (u k) (v k))
        (eps k) (x (k + 1))) ∧
      (∀ k i, lam (k + 1) i = max 0 (u k i + rho k * P.g (x (k + 1)) i)) ∧
      (∀ k j, mu (k + 1) j = v k j + rho k * P.h (x (k + 1)) j) ∧
      (∀ k, rho (k + 1) =
        if k = 0 ∨ (‖P.h (x (k + 1))‖ ≤ tau * ‖P.h (x k)‖ ∧
          ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖ ≤
            tau * ‖vecMin (-P.g (x k)) ((rho (k - 1))⁻¹ • u (k - 1))‖)
        then rho k else gamma * rho k)) := rfl

namespace IsSALMSequence

variable {P : CompositeProgram n m p}
  {uMax vMin vMax tau gamma : ℝ}
  {u : ℕ → EuclideanSpace ℝ (Fin m)}
  {v : ℕ → EuclideanSpace ℝ (Fin p)}
  {eps : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)}
  {lam : ℕ → EuclideanSpace ℝ (Fin m)}
  {mu : ℕ → EuclideanSpace ℝ (Fin p)}
  {rho : ℕ → ℝ}

theorem uMax_pos (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho) :
    0 < uMax := h.1

theorem vMin_lt_vMax (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho) :
    vMin < vMax := h.2.1

theorem u_mem_Icc (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) (i : Fin m) : u k i ∈ Set.Icc 0 uMax := h.2.2.1 k i

theorem v_mem_Icc (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) (j : Fin p) : v k j ∈ Set.Icc vMin vMax := h.2.2.2.1 k j

theorem eps_pos (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) : 0 < eps k := h.2.2.2.2.1 k

theorem eps_tendsto (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho) :
    Tendsto eps atTop (𝓝 0) := h.2.2.2.2.2.1

theorem lam_zero_nonneg (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (i : Fin m) : 0 ≤ lam 0 i := h.2.2.2.2.2.2.1 i

theorem rho_zero_pos (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho) :
    0 < rho 0 := h.2.2.2.2.2.2.2.1

theorem tau_mem_Ioo (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho) :
    tau ∈ Set.Ioo 0 1 := h.2.2.2.2.2.2.2.2.1

theorem one_lt_gamma (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho) :
    1 < gamma := h.2.2.2.2.2.2.2.2.2.1

theorem eps_stationary (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) :
    IsEpsStationaryReal (fun y ↦ P.augLagrangian (rho k) y (u k) (v k)) (eps k) (x (k + 1)) :=
  h.2.2.2.2.2.2.2.2.2.2.1 k

theorem lam_update (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) (i : Fin m) :
    lam (k + 1) i = max 0 (u k i + rho k * P.g (x (k + 1)) i) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 k i

theorem mu_update (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) (j : Fin p) :
    mu (k + 1) j = v k j + rho k * P.h (x (k + 1)) j :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 k j

theorem rho_update (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) :
    rho (k + 1) =
      if k = 0 ∨ (‖P.h (x (k + 1))‖ ≤ tau * ‖P.h (x k)‖ ∧
        ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖ ≤
          tau * ‖vecMin (-P.g (x k)) ((rho (k - 1))⁻¹ • u (k - 1))‖)
      then rho k else gamma * rho k :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2 k

/-- Every penalty parameter `ρ_k` in a SALM sequence is strictly positive. -/
theorem rho_pos (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) : 0 < rho k := by
  induction k with
  | zero => exact h.rho_zero_pos
  | succ k ih =>
    rw [h.rho_update k]
    split_ifs
    · exact ih
    · exact mul_pos (zero_lt_one.trans h.one_lt_gamma) ih

/-- Every inequality multiplier coordinate `λ^k_i` in a SALM sequence is nonnegative. -/
theorem lam_nonneg (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) (i : Fin m) : 0 ≤ lam k i := by
  cases k with
  | zero => exact h.lam_zero_nonneg i
  | succ k =>
    rw [h.lam_update k i]
    exact le_max_left 0 _

/-- The penalty parameter sequence `{ρ_k}` is monotone nondecreasing. -/
theorem monotone_rho (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho) :
    Monotone rho := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [h.rho_update k]
  split_ifs
  · exact le_rfl
  · exact le_mul_of_one_le_left (h.rho_pos k).le h.one_lt_gamma.le

/-- Dichotomy for the penalty sequence `{ρ_k}`: either `ρ_k → ∞`, or `{ρ_k}` is eventually
constant and the step-acceptance condition holds for all sufficiently large `k`. -/
theorem rho_tendsto_or_eventually_const
    (h : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho) :
    Tendsto rho atTop atTop ∨
      ∃ N ≥ 1, ∀ k ≥ N, rho k = rho N ∧
        ‖P.h (x (k + 1))‖ ≤ tau * ‖P.h (x k)‖ ∧
        ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖ ≤
          tau * ‖vecMin (-P.g (x k)) ((rho (k - 1))⁻¹ • u (k - 1))‖ := by
  by_cases hcond : ∃ N ≥ 1, ∀ k ≥ N,
      ‖P.h (x (k + 1))‖ ≤ tau * ‖P.h (x k)‖ ∧
      ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖ ≤
        tau * ‖vecMin (-P.g (x k)) ((rho (k - 1))⁻¹ • u (k - 1))‖
  · right
    rcases hcond with ⟨N, hN1, hN⟩
    refine ⟨N, hN1, fun k hk ↦ ⟨?_, hN k hk⟩⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction t with
    | zero => rfl
    | succ t ih =>
      have hkt : N ≤ N + t := Nat.le_add_right N t
      have hup := h.rho_update (N + t)
      split_ifs at hup with hc
      · rw [← add_assoc, hup, ih]
      · exact False.elim (hc (Or.inr (hN (N + t) hkt)))
  · left
    have hcond' : ∀ N ≥ 1, ∃ k ≥ N, ¬ (‖P.h (x (k + 1))‖ ≤ tau * ‖P.h (x k)‖ ∧
        ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖ ≤
          tau * ‖vecMin (-P.g (x k)) ((rho (k - 1))⁻¹ • u (k - 1))‖) :=
      fun N hN ↦ not_forall_not.1 fun hall ↦
        hcond ⟨N, hN, fun k hk ↦ not_not.1 (not_and.1 (hall k) hk)⟩
    have hgamma0 : 0 ≤ gamma := zero_le_one.trans h.one_lt_gamma.le
    have hpow : ∀ t : ℕ, ∃ K : ℕ, gamma ^ t * rho 0 ≤ rho K := by
      intro t
      induction t with
      | zero => exact ⟨0, by simp⟩
      | succ t ih =>
        rcases ih with ⟨K, hK⟩
        obtain ⟨k, hk_ge, hk_fail⟩ := hcond' (max K 1) (le_max_right K 1)
        have hK_le : K ≤ k := (le_max_left K 1).trans hk_ge
        have hk_ne0 : k ≠ 0 := by omega
        refine ⟨k + 1, ?_⟩
        have hup := h.rho_update k
        split_ifs at hup with hc
        · rcases hc with rfl | hpair
          · exact False.elim (hk_ne0 rfl)
          · exact False.elim (hk_fail hpair)
        · calc gamma ^ (t + 1) * rho 0
              = gamma * (gamma ^ t * rho 0) := by ring
            _ ≤ gamma * rho K := mul_le_mul_of_nonneg_left hK hgamma0
            _ ≤ gamma * rho k := mul_le_mul_of_nonneg_left (h.monotone_rho hK_le) hgamma0
            _ = rho (k + 1) := hup.symm
    rw [tendsto_atTop_atTop]
    intro b
    have hlim : Tendsto (fun t : ℕ ↦ gamma ^ t * rho 0) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt h.one_lt_gamma).atTop_mul_const h.rho_zero_pos
    obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.1 hlim) b
    obtain ⟨K, hK⟩ := hpow T
    exact ⟨K, fun k hk ↦ (hT T le_rfl).trans (hK.trans (h.monotone_rho hk))⟩

end IsSALMSequence

/-- **Primal–dual subdifferential equivalence** (`Lemma 3.2` / `lagrangeEquivalence`):
along SALM iterates, `∂_x L(x^{k+1}, λ^{k+1}, μ^{k+1}) = ∂_x L_{ρ_k}(x^{k+1}, u^k, v^k)`. -/
theorem lagrangeEquivalence {P : CompositeProgram n m p} (hP : P.IsRegular)
    {uMax vMin vMax tau gamma : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin p)}
    {eps : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)}
    {mu : ℕ → EuclideanSpace ℝ (Fin p)}
    {rho : ℕ → ℝ}
    (hsalm : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    (k : ℕ) :
    innerLimitingSubdiff (fun y ↦ (P.lagrangian y (lam (k + 1)) (mu (k + 1)) : EReal))
        (x (k + 1)) =
      innerLimitingSubdiff (fun y ↦ (P.augLagrangian (rho k) y (u k) (v k) : EReal))
        (x (k + 1)) := by
  rw [innerLimitingSubdiff_lagrangian_eq hP.contDiff_f hP.contDiff_g hP.contDiff_h,
    innerLimitingSubdiff_augLagrangian_eq hP.contDiff_f hP.contDiff_g hP.contDiff_h
      (hsalm.rho_pos k)]
  simp only [hsalm.lam_update k, hsalm.mu_update k]

/-! ### Composite M-Stationarity and Convergence of SALM Accumulation Points -/

/-- Composite M-stationarity (`Definition 3.3`): `(x*, λ*, μ*) ∈ ℝ^n × ℝ^m_+ × ℝ^p` satisfies
stationarity, equality feasibility, inequality feasibility, and complementarity. -/
def IsMStationary (P : CompositeProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m))
    (muStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ i : Fin m, 0 ≤ lamStar i) ∧
  (∃ z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) xStar,
    gradient P.f xStar + z +
      (∑ i : Fin m, lamStar i • gradient (fun y ↦ P.g y i) xStar) +
      (∑ j : Fin p, muStar j • gradient (fun y ↦ P.h y j) xStar) = 0) ∧
  P.h xStar = 0 ∧
  (∀ i : Fin m, P.g xStar i ≤ 0) ∧
  ⟪lamStar, P.g xStar⟫_ℝ = 0

/-- Definitional unfolding of `CompositeProgram.IsMStationary`. -/
theorem isMStationary_def (P : CompositeProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m))
    (muStar : EuclideanSpace ℝ (Fin p)) :
    P.IsMStationary xStar lamStar muStar =
      ((∀ i : Fin m, 0 ≤ lamStar i) ∧
      (∃ z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) xStar,
        gradient P.f xStar + z +
          (∑ i : Fin m, lamStar i • gradient (fun y ↦ P.g y i) xStar) +
          (∑ j : Fin p, muStar j • gradient (fun y ↦ P.h y j) xStar) = 0) ∧
      P.h xStar = 0 ∧
      (∀ i : Fin m, P.g xStar i ≤ 0) ∧
      ⟪lamStar, P.g xStar⟫_ℝ = 0) := rfl

/-- Characterization of `CompositeProgram.IsMStationary`. -/
@[simp, grind =]
theorem isMStationary_iff {P : CompositeProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin p)} :
    P.IsMStationary xStar lamStar muStar ↔
      (∀ i : Fin m, 0 ≤ lamStar i) ∧
      (∃ z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) xStar,
        gradient P.f xStar + z +
          (∑ i : Fin m, lamStar i • gradient (fun y ↦ P.g y i) xStar) +
          (∑ j : Fin p, muStar j • gradient (fun y ↦ P.h y j) xStar) = 0) ∧
      P.h xStar = 0 ∧
      (∀ i : Fin m, P.g xStar i ≤ 0) ∧
      ⟪lamStar, P.g xStar⟫_ℝ = 0 := Iff.rfl

/-- Under `C^1` smoothness of `f, g, h`, stationarity in `IsMStationary` is equivalent to
`0 ∈ ∂_x L(x*, λ*, μ*)`. -/
theorem isMStationary_iff_zero_mem_lagrangian {P : CompositeProgram n m p}
    (hf : ContDiff ℝ 1 P.f) (hg : ContDiff ℝ 1 P.g) (hh : ContDiff ℝ 1 P.h)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin p)} :
    P.IsMStationary xStar lamStar muStar ↔
      (∀ i : Fin m, 0 ≤ lamStar i) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        innerLimitingSubdiff (fun y ↦ (P.lagrangian y lamStar muStar : EReal)) xStar ∧
      P.h xStar = 0 ∧
      (∀ i : Fin m, P.g xStar i ≤ 0) ∧
      ⟪lamStar, P.g xStar⟫_ℝ = 0 := by
  rw [isMStationary_iff, innerLimitingSubdiff_lagrangian_eq hf hg hh]
  simp only [Set.mem_ofPred_eq]

private lemma geometric_bound_of_eventually_le {a : ℕ → ℝ} {tau : ℝ} (htau : 0 ≤ tau)
    {N : ℕ} (hstep : ∀ k ≥ N, a (k + 1) ≤ tau * a k) :
    ∀ t : ℕ, a (N + t) ≤ tau ^ t * a N := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc]
    calc a (N + t + 1)
        ≤ tau * a (N + t) := hstep (N + t) (Nat.le_add_right N t)
      _ ≤ tau * (tau ^ t * a N) := mul_le_mul_of_nonneg_left ih htau
      _ = tau ^ (t + 1) * a N := by ring

private lemma tendsto_zero_of_geometric_step {a : ℕ → ℝ} {tau : ℝ}
    (htau : tau ∈ Set.Ioo 0 1) (ha_nonneg : ∀ k, 0 ≤ a k)
    {N : ℕ} (hstep : ∀ k ≥ N, a (k + 1) ≤ tau * a k) :
    Tendsto a atTop (𝓝 0) := by
  have hgeom : ∀ t : ℕ, a (N + t) ≤ tau ^ t * a N :=
    geometric_bound_of_eventually_le htau.1.le hstep
  have hpow : Tendsto (fun t : ℕ ↦ tau ^ t * a N) atTop (𝓝 (0 * a N)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one htau.1.le htau.2).mul_const (a N)
  rw [zero_mul] at hpow
  have hshift : Tendsto (fun t : ℕ ↦ a (N + t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun t ↦ ha_nonneg (N + t)) hgeom
  exact (tendsto_add_atTop_iff_nat N).1 (by simpa [Nat.add_comm] using hshift)

private lemma sub_one_comp_strictMono_tendsto {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Tendsto (fun k ↦ σ (k + 1) - 1) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by
    have h1 : k + 1 ≤ σ (k + 1) := hσ.id_le (k + 1)
    omega⟩

private lemma coord_tendsto_of_tendsto {k : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin k)} (hu : Tendsto u atTop (𝓝 x)) (i : Fin k) :
    Tendsto (fun n ↦ u n i) atTop (𝓝 (x i)) :=
  (EuclideanSpace.proj i).continuous.tendsto x |>.comp hu

private lemma grad_coord_tendsto_of_contDiff {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1 g) {u : ℕ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : Tendsto u atTop (𝓝 x)) (i : Fin m) :
    Tendsto (fun k ↦ gradient (fun y ↦ g y i) (u k)) atTop
      (𝓝 (gradient (fun y ↦ g y i) x)) :=
  (continuous_gradient_of_contDiff (contDiff_euclideanSpace_iff.1 hg i)).tendsto x |>.comp hu

private lemma salm_eventually_compl_zero {P : CompositeProgram n m p}
    (hg : ContDiff ℝ 1 P.g)
    {uMax vMin vMax tau gamma : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin p)}
    {eps : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)}
    {mu : ℕ → EuclideanSpace ℝ (Fin p)}
    {rho : ℕ → ℝ}
    (hsalm : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hx : Tendsto (x ∘ σ) atTop (𝓝 xStar))
    {i : Fin m} (hi_neg : P.g xStar i < 0) :
    ∀ᶠ k in atTop, lam (σ k) i = 0 := by
  have hg_cont : Continuous (fun y ↦ P.g y i) :=
    (contDiff_euclideanSpace_iff.1 hg i).continuous
  have hgi_lim : Tendsto (fun k ↦ P.g (x (σ k)) i) atTop (𝓝 (P.g xStar i)) :=
    (hg_cont.tendsto xStar).comp hx
  rcases hsalm.rho_tendsto_or_eventually_const with hrho_inf | ⟨N, _, hN⟩
  · have hpred_lim : Tendsto (fun k ↦ σ k - 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun k hk ↦ by
        have h1 : b + 1 ≤ σ k := (b + 1).le_trans hk (hσ.id_le k)
        omega⟩
    have hrho_pred : Tendsto (fun k ↦ rho (σ k - 1)) atTop atTop :=
      hrho_inf.comp hpred_lim
    have hprod_bot : Tendsto (fun k ↦ rho (σ k - 1) * P.g (x (σ k)) i) atTop atBot :=
      Filter.Tendsto.atTop_mul_neg hi_neg hrho_pred hgi_lim
    have hle_neg : ∀ᶠ k in atTop,
        u (σ k - 1) i + rho (σ k - 1) * P.g (x (σ k)) i ≤ 0 := by
      filter_upwards [hprod_bot.eventually (Iic_mem_atBot (-uMax))] with k hk
      have hu_le : u (σ k - 1) i ≤ uMax := (hsalm.u_mem_Icc (σ k - 1) i).2
      linarith
    filter_upwards [hle_neg, eventually_ge_atTop 1] with k hk hk1
    have hpos_k : 0 < σ k := lt_of_lt_of_le zero_lt_one (hk1.trans (hσ.id_le k))
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k.ne'
    rw [Nat.succ_eq_add_one] at hm₀
    have hk' : u m₀ i + rho m₀ * P.g (x (m₀ + 1)) i ≤ 0 := by
      change u (σ k - 1) i + rho (σ k - 1) * P.g (x (σ k)) i ≤ 0 at hk
      rwa [hm₀, Nat.add_sub_cancel] at hk
    rw [hm₀, hsalm.lam_update m₀ i]
    exact max_eq_left hk'
  · have hmin_zero : Tendsto
        (fun k ↦ ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖) atTop (𝓝 0) :=
      tendsto_zero_of_geometric_step hsalm.tau_mem_Ioo (fun _ ↦ norm_nonneg _)
        (N := N) fun k hk ↦ (hN (k + 1) (by omega)).2.2
    have hmin_sub : Tendsto
        (fun k ↦ vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1)) i)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1))‖)
          atTop (𝓝 0) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        have hcomp := hmin_zero.comp (sub_one_comp_strictMono_tendsto hσ)
        refine hcomp.congr' ?_
        filter_upwards with k
        have h1 : 1 ≤ σ (k + 1) := Nat.one_le_of_lt (hσ.id_le (k + 1))
        have heq : σ (k + 1) - 1 + 1 = σ (k + 1) := Nat.sub_add_cancel h1
        dsimp only [Function.comp_def]
        rw [heq]
      refine squeeze_zero_norm (fun k ↦ ?_) h1
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1))) i
    have hu_div_zero : Tendsto (fun k ↦ (rho (σ k - 1))⁻¹ * u (σ k - 1) i) atTop (𝓝 0) := by
      have hneg_pos : 0 < -P.g xStar i := neg_pos.2 hi_neg
      have hev_eq : ∀ᶠ k in atTop,
          vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1)) i =
            (rho (σ k - 1))⁻¹ * u (σ k - 1) i := by
        have h1 : ∀ᶠ k in atTop, (-P.g xStar i) / 2 < -P.g (x (σ k)) i :=
          hgi_lim.neg (Ioi_mem_nhds (half_lt_self hneg_pos))
        have h2 : ∀ᶠ k in atTop,
            vecMin (-P.g (x (σ k))) ((rho (σ k - 1))⁻¹ • u (σ k - 1)) i <
              (-P.g xStar i) / 2 :=
          hmin_sub (Iio_mem_nhds (half_pos hneg_pos))
        filter_upwards [h1, h2] with k hk1 hk2
        simp only [vecMin_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hk2 ⊢
        rcases le_total (-P.g (x (σ k)) i) ((rho (σ k - 1))⁻¹ * u (σ k - 1) i) with hle | hle
        · rw [min_eq_left hle] at hk2
          linarith
        · exact min_eq_right hle
      exact hmin_sub.congr' hev_eq
    have hu_zero : Tendsto (fun k ↦ u (σ k - 1) i) atTop (𝓝 0) := by
      have hev_eq : ∀ᶠ k in atTop,
          u (σ k - 1) i = rho N * ((rho (σ k - 1))⁻¹ * u (σ k - 1) i) := by
        filter_upwards [eventually_ge_atTop (N + 1)] with k hk
        have hle : k ≤ σ k := hσ.id_le k
        have hkN : N ≤ σ k - 1 := by omega
        rw [(hN (σ k - 1) hkN).1, mul_inv_cancel_left₀ (hsalm.rho_pos N).ne']
      have hmul := (tendsto_const_nhds (x := rho N)).mul hu_div_zero
      rw [mul_zero] at hmul
      exact hmul.congr' (hev_eq.mono fun _ h ↦ h.symm)
    have hsum_neg : Tendsto (fun k ↦ u (σ k - 1) i + rho (σ k - 1) * P.g (x (σ k)) i)
        atTop (𝓝 (rho N * P.g xStar i)) := by
      have hrho_sub : Tendsto (fun k ↦ rho (σ k - 1)) atTop (𝓝 (rho N)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (N + 1)] with k hk
        have hle : k ≤ σ k := hσ.id_le k
        have hkN : N ≤ σ k - 1 := by omega
        exact (hN (σ k - 1) hkN).1.symm
      simpa [zero_add] using hu_zero.add (hrho_sub.mul hgi_lim)
    have hprod_neg : rho N * P.g xStar i < 0 :=
      mul_neg_of_pos_of_neg (hsalm.rho_pos N) hi_neg
    filter_upwards [hsum_neg (Iic_mem_nhds hprod_neg), eventually_ge_atTop 1] with k hk hk1
    have hpos_k : 0 < σ k := lt_of_lt_of_le zero_lt_one (hk1.trans (hσ.id_le k))
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k.ne'
    rw [Nat.succ_eq_add_one] at hm₀
    have hk' : u m₀ i + rho m₀ * P.g (x (m₀ + 1)) i ≤ 0 := by
      change u (σ k - 1) i + rho (σ k - 1) * P.g (x (σ k)) i ≤ 0 at hk
      rwa [hm₀, Nat.add_sub_cancel] at hk
    rw [hm₀, hsalm.lam_update m₀ i]
    exact max_eq_left hk'

/-- **Global convergence of SALM accumulation points to M-stationary points**
(`Theorem 3.4` / `thm:bounded->KKT`): if a subsequence `(x^{σ(k)}, λ^{σ(k)}, μ^{σ(k)})` of a
SALM sequence converges to `(x*, λ*, μ*)`, then `(x*, λ*, μ*)` is M-stationary. -/
theorem mStationary_of_tendsto_salm {P : CompositeProgram n m p} (hP : P.IsRegular)
    {uMax vMin vMax tau gamma : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin p)}
    {eps : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)}
    {mu : ℕ → EuclideanSpace ℝ (Fin p)}
    {rho : ℕ → ℝ}
    (hsalm : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin p)}
    (hx : Tendsto (x ∘ σ) atTop (𝓝 xStar))
    (hlam : Tendsto (lam ∘ σ) atTop (𝓝 lamStar))
    (hmu : Tendsto (mu ∘ σ) atTop (𝓝 muStar)) :
    P.IsMStationary xStar lamStar muStar := by
  have hlam_nonneg : ∀ i : Fin m, 0 ≤ lamStar i := fun i ↦
    ge_of_tendsto (coord_tendsto_of_tendsto hlam i)
      (Eventually.of_forall fun k ↦ hsalm.lam_nonneg (σ k) i)
  have hh_cont : Continuous P.h := hP.contDiff_h.continuous
  have hg_cont : Continuous P.g := hP.contDiff_g.continuous
  have hh_lim : Tendsto (fun k ↦ P.h (x (σ k))) atTop (𝓝 (P.h xStar)) :=
    (hh_cont.tendsto xStar).comp hx
  have hg_lim : Tendsto (fun k ↦ P.g (x (σ k))) atTop (𝓝 (P.g xStar)) :=
    (hg_cont.tendsto xStar).comp hx
  have hfeas : P.h xStar = 0 ∧ ∀ i : Fin m, P.g xStar i ≤ 0 := by
    rcases hsalm.rho_tendsto_or_eventually_const with hrho_inf | ⟨N, _, hN⟩
    · have hpred_lim : Tendsto (fun k ↦ σ k - 1) atTop atTop :=
        tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun k hk ↦ by
          have h1 : b + 1 ≤ σ k := (b + 1).le_trans hk (hσ.id_le k)
          omega⟩
      have hrho_pred : Tendsto (fun k ↦ rho (σ k - 1)) atTop atTop :=
        hrho_inf.comp hpred_lim
      have hinv_zero : Tendsto (fun k ↦ (rho (σ k - 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hrho_pred
      have hh_zero : P.h xStar = 0 := by
        ext j
        have hmu_j := (coord_tendsto_of_tendsto hmu j).abs
        obtain ⟨M, hM⟩ := hmu_j.isBoundedUnder_le
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hM
        have hle : ∀ k ≥ max N₀ 1,
            |P.h (x (σ k)) j| ≤ (rho (σ k - 1))⁻¹ * (M + max |vMin| |vMax|) := by
          intro k hk
          have hpos_k : 0 < σ k := lt_of_lt_of_le zero_lt_one
            ((le_trans (le_max_right N₀ 1) hk).trans (hσ.id_le k))
          obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k.ne'
          rw [Nat.succ_eq_add_one] at hm₀
          have hmu_eq : mu (m₀ + 1) j = v m₀ j + rho m₀ * P.h (x (m₀ + 1)) j :=
            hsalm.mu_update m₀ j
          have hrho_p : 0 < rho m₀ := hsalm.rho_pos m₀
          have hv_b : |v m₀ j| ≤ max |vMin| |vMax| := by
            have hv := hsalm.v_mem_Icc m₀ j
            rw [abs_le]
            exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le vMin).trans hv.1),
              (hv.2.trans (le_abs_self vMax)).trans (le_max_right _ _)⟩
          have hmu_b : |mu (m₀ + 1) j| ≤ M := by
            have h1 : |mu (σ k) j| ≤ M := hN₀ k (le_trans (le_max_left N₀ 1) hk)
            rwa [hm₀] at h1
          have hprod_b : rho m₀ * |P.h (x (m₀ + 1)) j| ≤ M + max |vMin| |vMax| := by
            rw [← abs_of_pos hrho_p, ← abs_mul]
            have heq : rho m₀ * P.h (x (m₀ + 1)) j = mu (m₀ + 1) j - v m₀ j := by linarith
            rw [heq]
            exact (abs_sub _ _).trans (add_le_add hmu_b hv_b)
          rw [mul_comm, ← le_div_iff₀ hrho_p, div_eq_mul_inv, mul_comm] at hprod_b
          rw [hm₀, Nat.add_sub_cancel]
          exact hprod_b
        have hbound_zero : Tendsto (fun k ↦ (rho (σ k - 1))⁻¹ * (M + max |vMin| |vMax|))
            atTop (𝓝 0) := by
          simpa using hinv_zero.mul_const (M + max |vMin| |vMax|)
        have habs_zero : Tendsto (fun k ↦ |P.h (x (σ k)) j|) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (eventually_atTop.2 ⟨max N₀ 1, hle⟩)
        have hlim_j := (coord_tendsto_of_tendsto hh_lim j).abs
        exact abs_eq_zero.1 (tendsto_nhds_unique hlim_j habs_zero)
      refine ⟨hh_zero, fun i ↦ ?_⟩
      have hlam_i := (coord_tendsto_of_tendsto hlam i).abs
      obtain ⟨M, hM⟩ := hlam_i.isBoundedUnder_le
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hM
      have hle : ∀ k ≥ max N₀ 1, max 0 (P.g (x (σ k)) i) ≤ (rho (σ k - 1))⁻¹ * M := by
        intro k hk
        have hpos_k : 0 < σ k := lt_of_lt_of_le zero_lt_one
          ((le_trans (le_max_right N₀ 1) hk).trans (hσ.id_le k))
        obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k.ne'
        rw [Nat.succ_eq_add_one] at hm₀
        have hlam_eq : lam (m₀ + 1) i = max 0 (u m₀ i + rho m₀ * P.g (x (m₀ + 1)) i) :=
          hsalm.lam_update m₀ i
        have hrho_p : 0 < rho m₀ := hsalm.rho_pos m₀
        have hu_nn : 0 ≤ u m₀ i := (hsalm.u_mem_Icc m₀ i).1
        have hlam_b : lam (m₀ + 1) i ≤ M := by
          have h1 : |lam (σ k) i| ≤ M := hN₀ k (le_trans (le_max_left N₀ 1) hk)
          rw [hm₀] at h1
          exact (le_abs_self _).trans h1
        have hpos_le : max 0 (rho m₀ * P.g (x (m₀ + 1)) i) ≤ M :=
          (max_le_max_left 0 (by linarith)).trans (hlam_eq ▸ hlam_b)
        rw [← mul_zero (rho m₀), ← mul_max_of_nonneg _ _ hrho_p.le, mul_comm,
          ← le_div_iff₀ hrho_p, div_eq_mul_inv, mul_comm] at hpos_le
        rw [hm₀, Nat.add_sub_cancel]
        exact hpos_le
      have hbound_zero : Tendsto (fun k ↦ (rho (σ k - 1))⁻¹ * M) atTop (𝓝 0) := by
        simpa using hinv_zero.mul_const M
      have hpos_zero : Tendsto (fun k ↦ max 0 (P.g (x (σ k)) i)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
          (Eventually.of_forall fun _ ↦ le_max_left 0 _)
          (eventually_atTop.2 ⟨max N₀ 1, hle⟩)
      have hlim_i : Tendsto (fun k ↦ max 0 (P.g (x (σ k)) i)) atTop (𝓝 (max 0 (P.g xStar i))) :=
        (continuous_const.max continuous_id).tendsto (P.g xStar i) |>.comp
          (coord_tendsto_of_tendsto hg_lim i)
      have hmax0 : max 0 (P.g xStar i) = 0 := tendsto_nhds_unique hlim_i hpos_zero
      exact hmax0 ▸ le_max_right 0 (P.g xStar i)
    · have hh_full : Tendsto (fun k ↦ ‖P.h (x k)‖) atTop (𝓝 0) :=
        tendsto_zero_of_geometric_step hsalm.tau_mem_Ioo (fun _ ↦ norm_nonneg _)
          (N := N) fun k hk ↦ (hN k hk).2.1
      have hh_zero : P.h xStar = 0 := by
        have h1 : Tendsto (fun k ↦ ‖P.h (x (σ k))‖) atTop (𝓝 ‖P.h xStar‖) :=
          continuous_norm.tendsto (P.h xStar) |>.comp hh_lim
        exact norm_eq_zero.1 (tendsto_nhds_unique h1 (hh_full.comp hσ.tendsto_atTop))
      have hmin_full : Tendsto
          (fun k ↦ ‖vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)‖) atTop (𝓝 0) :=
        tendsto_zero_of_geometric_step hsalm.tau_mem_Ioo (fun _ ↦ norm_nonneg _)
          (N := N) fun k hk ↦ (hN (k + 1) (by omega)).2.2
      refine ⟨hh_zero, fun i ↦ ?_⟩
      by_contra! hi_pos
      have hmin_lim : Tendsto
          (fun k ↦ vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k) i) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_) hmin_full
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (vecMin (-P.g (x (k + 1))) ((rho k)⁻¹ • u k)) i
      have hgi_sub : Tendsto (fun k ↦ P.g (x (σ (k + 1))) i) atTop (𝓝 (P.g xStar i)) :=
        (coord_tendsto_of_tendsto hg_lim i).comp (tendsto_add_atTop_nat 1)
      have hmin_sub : Tendsto
          (fun k ↦ vecMin (-P.g (x (σ (k + 1)))) ((rho (σ (k + 1) - 1))⁻¹ • u (σ (k + 1) - 1)) i)
          atTop (𝓝 0) := by
        have hcomp := hmin_lim.comp (sub_one_comp_strictMono_tendsto hσ)
        refine hcomp.congr' ?_
        filter_upwards with k
        have h1 : 1 ≤ σ (k + 1) := Nat.one_le_of_lt (hσ.id_le (k + 1))
        have heq : σ (k + 1) - 1 + 1 = σ (k + 1) := Nat.sub_add_cancel h1
        dsimp only [Function.comp_def]
        rw [heq]
      have hev_lt : ∀ᶠ k in atTop,
          vecMin (-P.g (x (σ (k + 1)))) ((rho (σ (k + 1) - 1))⁻¹ • u (σ (k + 1) - 1)) i ≤
            -(P.g xStar i / 2) := by
        filter_upwards [hgi_sub (Ioi_mem_nhds (half_lt_self hi_pos))] with k hk
        change P.g xStar i / 2 < P.g (x (σ (k + 1))) i at hk
        simp only [vecMin_apply, PiLp.neg_apply]
        exact (min_le_left _ _).trans (by linarith)
      have h0_le : (0 : ℝ) ≤ -(P.g xStar i / 2) := le_of_tendsto hmin_sub hev_lt
      linarith
  have hstat : ∃ z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) xStar,
      gradient P.f xStar + z +
        (∑ i : Fin m, lamStar i • gradient (fun y ↦ P.g y i) xStar) +
        (∑ j : Fin p, muStar j • gradient (fun y ↦ P.h y j) xStar) = 0 := by
    have hex_z : ∀ k : ℕ, ∃ z : EuclideanSpace ℝ (Fin n),
        z ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) (x (k + 1)) ∧
        ‖gradient P.f (x (k + 1)) + z +
          (∑ i : Fin m, lam (k + 1) i • gradient (fun y ↦ P.g y i) (x (k + 1))) +
          (∑ j : Fin p, mu (k + 1) j • gradient (fun y ↦ P.h y j) (x (k + 1)))‖ ≤ eps k := by
      intro k
      obtain ⟨eta, heta_mem, heta_norm⟩ := hsalm.eps_stationary k
      rw [← lagrangeEquivalence hP hsalm k,
        innerLimitingSubdiff_lagrangian_eq hP.contDiff_f hP.contDiff_g hP.contDiff_h] at heta_mem
      rcases heta_mem with ⟨z, hz, rfl⟩
      exact ⟨z, hz, heta_norm⟩
    choose z hz_mem hz_norm using hex_z
    let zStar : EuclideanSpace ℝ (Fin n) :=
      -(gradient P.f xStar +
        (∑ i : Fin m, lamStar i • gradient (fun y ↦ P.g y i) xStar) +
        (∑ j : Fin p, muStar j • gradient (fun y ↦ P.h y j) xStar))
    have hz_tend : Tendsto (fun k ↦ z (σ (k + 1) - 1)) atTop (𝓝 zStar) := by
      let E : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
        gradient P.f (x (σ (k + 1))) + z (σ (k + 1) - 1) +
          (∑ i : Fin m, lam (σ (k + 1)) i • gradient (fun y ↦ P.g y i) (x (σ (k + 1)))) +
          (∑ j : Fin p, mu (σ (k + 1)) j • gradient (fun y ↦ P.h y j) (x (σ (k + 1))))
      have hE_zero : Tendsto E atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_)
          (hsalm.eps_tendsto.comp (sub_one_comp_strictMono_tendsto hσ))
        have h1 : 1 ≤ σ (k + 1) := Nat.one_le_of_lt (hσ.id_le (k + 1))
        have heq : σ (k + 1) - 1 + 1 = σ (k + 1) := Nat.sub_add_cancel h1
        dsimp only [E, Function.comp_def]
        simpa only [heq] using hz_norm (σ (k + 1) - 1)
      have hx_s : Tendsto (fun k ↦ x (σ (k + 1))) atTop (𝓝 xStar) :=
        hx.comp (tendsto_add_atTop_nat 1)
      have hlam_s : Tendsto (fun k ↦ lam (σ (k + 1))) atTop (𝓝 lamStar) :=
        hlam.comp (tendsto_add_atTop_nat 1)
      have hmu_s : Tendsto (fun k ↦ mu (σ (k + 1))) atTop (𝓝 muStar) :=
        hmu.comp (tendsto_add_atTop_nat 1)
      have hf_lim : Tendsto (fun k ↦ gradient P.f (x (σ (k + 1)))) atTop (𝓝 (gradient P.f xStar)) :=
        (continuous_gradient_of_contDiff hP.contDiff_f).tendsto xStar |>.comp hx_s
      have hg_sum : Tendsto
          (fun k ↦ ∑ i : Fin m, lam (σ (k + 1)) i • gradient (fun y ↦ P.g y i) (x (σ (k + 1))))
          atTop (𝓝 (∑ i : Fin m, lamStar i • gradient (fun y ↦ P.g y i) xStar)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ (coord_tendsto_of_tendsto hlam_s i).smul
          (grad_coord_tendsto_of_contDiff hP.contDiff_g hx_s i)
      have hh_sum : Tendsto
          (fun k ↦ ∑ j : Fin p, mu (σ (k + 1)) j • gradient (fun y ↦ P.h y j) (x (σ (k + 1))))
          atTop (𝓝 (∑ j : Fin p, muStar j • gradient (fun y ↦ P.h y j) xStar)) :=
        tendsto_finset_sum' Finset.univ fun j _ ↦ (coord_tendsto_of_tendsto hmu_s j).smul
          (grad_coord_tendsto_of_contDiff hP.contDiff_h hx_s j)
      have hdiff := hE_zero.sub ((hf_lim.add hg_sum).add hh_sum)
      rw [zero_sub] at hdiff
      refine hdiff.congr fun k ↦ ?_
      dsimp only [E]
      abel
    have hφ_prop : IsProper (fun y ↦ (P.φ y : EReal)) :=
      ⟨⟨xStar, mem_effectiveDom_iff.2 (EReal.coe_lt_top _)⟩, fun _ ↦ EReal.coe_ne_bot _⟩
    have hatt : TendstoAttentive (fun y ↦ (P.φ y : EReal))
        (fun k ↦ x (σ (k + 1))) xStar := by
      rw [tendstoAttentive_coe_iff]
      exact ⟨hx.comp (tendsto_add_atTop_nat 1),
        (hP.locallyLipschitz_φ.continuous.tendsto xStar).comp (hx.comp (tendsto_add_atTop_nat 1))⟩
    have hz_mem' : ∀ k, z (σ (k + 1) - 1) ∈
        innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) (x (σ (k + 1))) := by
      intro k
      have h1 : 1 ≤ σ (k + 1) := Nat.one_le_of_lt (hσ.id_le (k + 1))
      have heq : σ (k + 1) - 1 + 1 = σ (k + 1) := Nat.sub_add_cancel h1
      simpa only [heq] using hz_mem (σ (k + 1) - 1)
    have hzStar_mem : zStar ∈ innerLimitingSubdiff (fun y ↦ (P.φ y : EReal)) xStar := by
      rw [innerLimitingSubdiff_eq_limsup_attentive hφ_prop
        (mem_effectiveDom_iff.2 (EReal.coe_lt_top _))]
      exact ⟨fun k ↦ x (σ (k + 1)), fun k ↦ z (σ (k + 1) - 1), hatt, hz_tend, hz_mem'⟩
    refine ⟨zStar, hzStar_mem, ?_⟩
    dsimp only [zStar]
    abel
  have hcompl : ⟪lamStar, P.g xStar⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hfeas.2 i) with hi_zero | hi_neg
    · simp [hi_zero]
    · have hzero : lamStar i = 0 := tendsto_nhds_unique
        ((coord_tendsto_of_tendsto hlam i).congr'
          (salm_eventually_compl_zero hP.contDiff_g hsalm hσ hx hi_neg))
        tendsto_const_nhds
      simp [hzero]
  exact ⟨hlam_nonneg, hstat, hfeas.1, hfeas.2, hcompl⟩

/-- Accumulation-point formulation of `Theorem 3.4` (`thm:bounded->KKT`): every cluster point
of a SALM iterate sequence `{(x^k, λ^k, μ^k)}` is M-stationary. -/
theorem mStationary_of_mapClusterPt_salm {P : CompositeProgram n m p} (hP : P.IsRegular)
    {uMax vMin vMax tau gamma : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {v : ℕ → EuclideanSpace ℝ (Fin p)}
    {eps : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)}
    {mu : ℕ → EuclideanSpace ℝ (Fin p)}
    {rho : ℕ → ℝ}
    (hsalm : P.IsSALMSequence uMax vMin vMax tau gamma u v eps x lam mu rho)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin p)}
    (hacc : MapClusterPt (xStar, lamStar, muStar) atTop (fun k ↦ (x k, lam k, mu k))) :
    P.IsMStationary xStar lamStar muStar := by
  obtain ⟨σ, hσ, hlim⟩ := hacc.tendsto_subseq
  exact mStationary_of_tendsto_salm hP hsalm hσ
    (continuous_fst.tendsto _ |>.comp hlim)
    ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hlim)
    ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hlim)

end CompositeProgram

end Papers.arxiv_2606_25567
