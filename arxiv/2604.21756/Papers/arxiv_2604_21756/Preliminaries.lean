module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gossrin Jean-Marc Bomisso, Ali Ouattara
   Kouma, Marie Esther Anassé, "Maximum principle and local stability for a class of coupled
   nonlinear thermo--reaction--phase systems", arXiv:2604.21756,
   https://arxiv.org/abs/2604.21756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21756.ModelAndHypotheses
public import TauCeti.Analysis.ODE.Gronwall

import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Preliminary Analytical Tools: Sub- and Super-Solutions, Positive/Negative Parts, Gronwall

Formalizes Section 2 (`sec:prelim`) of `arXiv:2604.21756`:
* **Definition 2.1**: Weak Neumann sub-solutions and super-solutions (`IsNeumannParabolicSubsol`,
  `IsNeumannParabolicSupersol`) and proof that any weak Neumann solution is both.
* **Definition 2.2**: Pointwise and Sobolev $H^1(\Omega) = W^{1,2}(\Omega)$ positive and negative
  parts `[u]⁺ = max(u, 0)` and `[u]⁻ = max(-u, 0)`, decompositions `u = [u]⁺ - [u]⁻`,
  `|u| = [u]⁺ + [u]⁻`, `[u]⁺ · [u]⁻ = 0`, and weak gradient formulas
  `∇[u]⁺ = 1_{u > 0} ∇u` and `∇[u]⁻ = -1_{u < 0} ∇u`.
* **Lemma 2.3 (`lem:Gronwall`)**: Integral Gronwall lemma (`gronwall_integral_le`) and its
  differential corollary (`le_mul_exp_of_hasDerivAt_le_mul_Ioo`).
* **Theorem 2.4 (`thm:max_par`)**: Parabolic weak comparison and maximum/minimum principles for
  Neumann sub-solutions and super-solutions (`parabolic_neumann_comparison_subsol`,
  `parabolic_neumann_comparison_supersol`).

## Main declarations

* `Papers.arxiv_2604_21756.IsNeumannParabolicSubsol`,
  `Papers.arxiv_2604_21756.IsNeumannParabolicSupersol`,
  `Papers.arxiv_2604_21756.IsWeakNeumannEvolution.isSubsol`,
  `Papers.arxiv_2604_21756.IsWeakNeumannEvolution.isSupersol`.
* `Papers.arxiv_2604_21756.posPartFun`, `Papers.arxiv_2604_21756.negPartFun`,
  `Papers.arxiv_2604_21756.w1pPosPart_value_ae`, `Papers.arxiv_2604_21756.w1pNegPart_value_ae`,
  `Papers.arxiv_2604_21756.w1pPosPart_sub_w1pNegPart_ae`,
  `Papers.arxiv_2604_21756.w1pPosPart_add_w1pNegPart_ae`,
  `Papers.arxiv_2604_21756.w1pPosPart_mul_w1pNegPart_ae`,
  `Papers.arxiv_2604_21756.w1pPosPart_gradient_ae`,
  `Papers.arxiv_2604_21756.w1pNegPart_gradient_ae`,
  `Papers.arxiv_2604_21756.inner_gradient_w1pPosPart_ae`,
  `Papers.arxiv_2604_21756.inner_gradient_w1pNegPart_ae`,
  `Papers.arxiv_2604_21756.norm_sq_w1pPosPart_eq_zero_iff_nonpos_ae`,
  `Papers.arxiv_2604_21756.norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae`.
* `Papers.arxiv_2604_21756.gronwall_integral_le`,
  `Papers.arxiv_2604_21756.le_mul_exp_of_hasDerivAt_le_mul_Ioo`.
* `Papers.arxiv_2604_21756.parabolic_neumann_comparison_subsol`,
  `Papers.arxiv_2604_21756.parabolic_neumann_comparison_supersol`.

## Source correspondence

Corresponds to `english_version_trp.tex` (`arXiv:2604.21756`,
Section 2):
* Definition 2.1 (Sub-solution and super-solution) — `IsNeumannParabolicSubsol`,
  `IsNeumannParabolicSupersol`.
* Definition 2.2 (Positive and negative parts) — `posPartFun`, `negPartFun`,
  `w1pPosPart_value_ae`, `w1pNegPart_value_ae`, `w1pPosPart_sub_w1pNegPart_ae`,
  `w1pPosPart_add_w1pNegPart_ae`, `w1pPosPart_mul_w1pNegPart_ae`,
  `w1pPosPart_gradient_ae`, `w1pNegPart_gradient_ae`.
* `\label{lem:Gronwall}` — `gronwall_integral_le`, `le_mul_exp_of_hasDerivAt_le_mul_Ioo`.
* `\label{thm:max_par}` — `parabolic_neumann_comparison_subsol`,
  `parabolic_neumann_comparison_supersol`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_21756

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Sub-Solutions and Super-Solutions (Definition 2.1) -/

section SubSuperSolutions

variable {N : ℕ}

/-- Weak Neumann sub-solution of
$\sigma \partial_t u - \nabla\cdot(a(x)\nabla u) = f(t, x, u)$ on $\Omega \times (0, T)$ with
initial datum $u_0$ and homogeneous Neumann boundary condition
$\partial u / \partial \mathbf{n} \le 0$. -/
def IsNeumannParabolicSubsol (Ω_open : Opens (EuclideanSpace ℝ (Fin N)))
    (σ : ℝ) (a : EuclideanSpace ℝ (Fin N) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (T : ℝ)
    (u : ℝ → TauCeti.W1p volume Ω_open 2)
    (dt_u : ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))) : Prop :=
  (∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
    TauCeti.W1p.value (u 0) x ≤ u₀ x) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ ψ : TauCeti.W1p volume Ω_open 2,
      (∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value ψ x) →
      (∫ x in Ω_open, σ * dt_u t x * TauCeti.W1p.value ψ x) +
        (∫ x in Ω_open, a x *
          ⟪TauCeti.W1p.gradient (u t) x, TauCeti.W1p.gradient ψ x⟫_ℝ) ≤
        ∫ x in Ω_open, f t x (TauCeti.W1p.value (u t) x) * TauCeti.W1p.value ψ x

/-- Weak Neumann super-solution of
$\sigma \partial_t u - \nabla\cdot(a(x)\nabla u) = f(t, x, u)$ on $\Omega \times (0, T)$ with
initial datum $u_0$ and homogeneous Neumann boundary condition
$\partial u / \partial \mathbf{n} \ge 0$. -/
def IsNeumannParabolicSupersol (Ω_open : Opens (EuclideanSpace ℝ (Fin N)))
    (σ : ℝ) (a : EuclideanSpace ℝ (Fin N) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (T : ℝ)
    (u : ℝ → TauCeti.W1p volume Ω_open 2)
    (dt_u : ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))) : Prop :=
  (∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
    u₀ x ≤ TauCeti.W1p.value (u 0) x) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ ψ : TauCeti.W1p volume Ω_open 2,
      (∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value ψ x) →
      (∫ x in Ω_open, f t x (TauCeti.W1p.value (u t) x) * TauCeti.W1p.value ψ x) ≤
        (∫ x in Ω_open, σ * dt_u t x * TauCeti.W1p.value ψ x) +
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (u t) x, TauCeti.W1p.gradient ψ x⟫_ℝ)

/-- Every weak Neumann solution is a weak Neumann sub-solution. -/
theorem IsWeakNeumannEvolution.isSubsol {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    {σ : ℝ} {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {T : ℝ}
    {u : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_u : ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hu : IsWeakNeumannEvolution Ω_open σ (fun _ x ↦ a x)
      (fun t x ↦ f t x (TauCeti.W1p.value (u t) x)) u₀ T u dt_u) :
    IsNeumannParabolicSubsol Ω_open σ a f u₀ T u dt_u :=
  ⟨hu.1.mono fun _ hx ↦ le_of_eq hx, fun t ht ψ _ ↦ le_of_eq (hu.2.1 t ht ψ)⟩

/-- Every weak Neumann solution is a weak Neumann super-solution. -/
theorem IsWeakNeumannEvolution.isSupersol {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    {σ : ℝ} {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {T : ℝ}
    {u : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_u : ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hu : IsWeakNeumannEvolution Ω_open σ (fun _ x ↦ a x)
      (fun t x ↦ f t x (TauCeti.W1p.value (u t) x)) u₀ T u dt_u) :
    IsNeumannParabolicSupersol Ω_open σ a f u₀ T u dt_u :=
  ⟨hu.1.mono fun _ hx ↦ ge_of_eq hx, fun t ht ψ _ ↦ ge_of_eq (hu.2.1 t ht ψ)⟩

end SubSuperSolutions

/-! ### 2. Positive and Negative Parts in $L^2(\Omega)$ and $H^1(\Omega)$ (Definition 2.2) -/

section PositiveNegativeParts

/-- Pointwise positive part $[u]^+(x) = \max(u(x), 0)$. -/
def posPartFun {α : Type*} (u : α → ℝ) (x : α) : ℝ :=
  max (u x) 0

/-- Pointwise negative part $[u]^-(x) = \max(-u(x), 0)$. -/
def negPartFun {α : Type*} (u : α → ℝ) (x : α) : ℝ :=
  max (-u x) 0

/-- Decomposition $u(x) = [u]^+(x) - [u]^-(x)$. -/
theorem posPartFun_sub_negPartFun {α : Type*} (u : α → ℝ) (x : α) :
    posPartFun u x - negPartFun u x = u x := by
  dsimp [posPartFun, negPartFun]
  rcases le_total (u x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring

/-- Absolute value decomposition $|u(x)| = [u]^+(x) + [u]^-(x)$. -/
theorem posPartFun_add_negPartFun {α : Type*} (u : α → ℝ) (x : α) :
    posPartFun u x + negPartFun u x = |u x| := by
  dsimp [posPartFun, negPartFun]
  rcases le_total (u x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]; ring

/-- Orthogonality $[u]^+(x) \cdot [u]^-(x) = 0$. -/
theorem posPartFun_mul_negPartFun {α : Type*} (u : α → ℝ) (x : α) :
    posPartFun u x * negPartFun u x = 0 := by
  dsimp [posPartFun, negPartFun]
  rcases le_total (u x) 0 with hx | hx
  · rw [max_eq_right hx, zero_mul]
  · rw [max_eq_right (neg_nonpos.mpr hx), mul_zero]

variable {N : ℕ} {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}

/-- Almost-everywhere pointwise identification of `w1pPosPart u` in $H^1(\Omega)$. -/
theorem w1pPosPart_value_ae (u : TauCeti.W1p volume Ω_open 2) :
    ⇑(TauCeti.W1p.value (w1pPosPart u)) =ᵐ[volume.restrict
        (Ω_open : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ max (TauCeti.W1p.value u x) 0 := by
  rw [w1pPosPart_def, TauCeti.W1p.value_posPart]
  exact Lp.coeFn_posPart (TauCeti.W1p.value u)

/-- Almost-everywhere pointwise identification of `w1pNegPart u` in $H^1(\Omega)$. -/
theorem w1pNegPart_value_ae (u : TauCeti.W1p volume Ω_open 2) :
    ⇑(TauCeti.W1p.value (w1pNegPart u)) =ᵐ[volume.restrict
        (Ω_open : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ max (-TauCeti.W1p.value u x) 0 := by
  rw [w1pNegPart_def, TauCeti.W1p.value_posPart]
  filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (-u)),
    TauCeti.W1p.value_neg_ae u] with x hx hneg
  rw [hx, hneg, Pi.neg_apply]

/-- Nonnegativity of `w1pPosPart u` almost everywhere. -/
theorem w1pPosPart_nonneg_ae (u : TauCeti.W1p volume Ω_open 2) :
    ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value (w1pPosPart u) x := by
  filter_upwards [w1pPosPart_value_ae u] with x hx
  rw [hx]; exact le_max_right _ _

/-- Nonnegativity of `w1pNegPart u` almost everywhere. -/
theorem w1pNegPart_nonneg_ae (u : TauCeti.W1p volume Ω_open 2) :
    ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value (w1pNegPart u) x := by
  filter_upwards [w1pNegPart_value_ae u] with x hx
  rw [hx]; exact le_max_right _ _

/-- Decomposition $u = [u]^+ - [u]^-$ a.e. for $u \in H^1(\Omega)$. -/
theorem w1pPosPart_sub_w1pNegPart_ae (u : TauCeti.W1p volume Ω_open 2) :
    ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (w1pPosPart u) x - TauCeti.W1p.value (w1pNegPart u) x =
        TauCeti.W1p.value u x := by
  filter_upwards [w1pPosPart_value_ae u, w1pNegPart_value_ae u] with x hp hn
  rw [hp, hn]
  exact posPartFun_sub_negPartFun (TauCeti.W1p.value u) x

/-- Decomposition $|u| = [u]^+ + [u]^-$ a.e. for $u \in H^1(\Omega)$. -/
theorem w1pPosPart_add_w1pNegPart_ae (u : TauCeti.W1p volume Ω_open 2) :
    ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (w1pPosPart u) x + TauCeti.W1p.value (w1pNegPart u) x =
        |TauCeti.W1p.value u x| := by
  filter_upwards [w1pPosPart_value_ae u, w1pNegPart_value_ae u] with x hp hn
  rw [hp, hn]
  exact posPartFun_add_negPartFun (TauCeti.W1p.value u) x

/-- Orthogonality $[u]^+ \cdot [u]^- = 0$ a.e. for $u \in H^1(\Omega)$. -/
theorem w1pPosPart_mul_w1pNegPart_ae (u : TauCeti.W1p volume Ω_open 2) :
    ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (w1pPosPart u) x * TauCeti.W1p.value (w1pNegPart u) x = 0 := by
  filter_upwards [w1pPosPart_value_ae u, w1pNegPart_value_ae u] with x hp hn
  rw [hp, hn]
  exact posPartFun_mul_negPartFun (TauCeti.W1p.value u) x

/-- Weak gradient identity $\nabla [u]^+ = \mathbf{1}_{\{u > 0\}} \nabla u$ a.e. in $\Omega$. -/
theorem w1pPosPart_gradient_ae (u : TauCeti.W1p volume Ω_open 2) :
    ⇑(TauCeti.W1p.gradient (w1pPosPart u)) =ᵐ[volume.restrict
        (Ω_open : Set (EuclideanSpace ℝ (Fin N)))]
      {x | 0 < TauCeti.W1p.value u x}.indicator ⇑(TauCeti.W1p.gradient u) :=
  TauCeti.W1p.gradient_posPart_ae (by norm_num) u

/-- Weak gradient identity $\nabla [u]^- = -\mathbf{1}_{\{u < 0\}} \nabla u$ a.e. in $\Omega$. -/
theorem w1pNegPart_gradient_ae (u : TauCeti.W1p volume Ω_open 2) :
    ⇑(TauCeti.W1p.gradient (w1pNegPart u)) =ᵐ[volume.restrict
        (Ω_open : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ -({x | TauCeti.W1p.value u x < 0}.indicator ⇑(TauCeti.W1p.gradient u) x) := by
  have hgn_ae : ⇑(TauCeti.W1p.gradient (-u)) =ᵐ[volume.restrict
      (Ω_open : Set (EuclideanSpace ℝ (Fin N)))]
      -(⇑(TauCeti.W1p.gradient u)) := by
    simpa only [← TauCeti.W1p.gradientL_apply, map_neg] using
      Lp.coeFn_neg (TauCeti.W1p.gradient u)
  filter_upwards [TauCeti.W1p.gradient_posPart_ae (by norm_num) (-u),
    TauCeti.W1p.value_neg_ae u, hgn_ae] with x hg hv hgn
  rw [w1pNegPart_def, hg]
  by_cases hx : TauCeti.W1p.value u x < 0
  · have hx' : 0 < TauCeti.W1p.value (-u) x := by rw [hv, Pi.neg_apply]; linarith
    rw [indicator_of_mem (s := {y | 0 < TauCeti.W1p.value (-u) y}) hx',
      indicator_of_mem (s := {y | TauCeti.W1p.value u y < 0}) hx, hgn, Pi.neg_apply]
  · have hx' : ¬ (0 < TauCeti.W1p.value (-u) x) := by rw [hv, Pi.neg_apply]; linarith
    rw [indicator_of_notMem (s := {y | 0 < TauCeti.W1p.value (-u) y}) hx',
      indicator_of_notMem (s := {y | TauCeti.W1p.value u y < 0}) hx, neg_zero]

/-- Pointwise inner product $\langle \nabla u, \nabla [u]^+ \rangle = \|\nabla [u]^+\|^2$ a.e. -/
theorem inner_gradient_w1pPosPart_ae (u : TauCeti.W1p volume Ω_open 2) :
    ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (w1pPosPart u) x⟫_ℝ =
        ‖TauCeti.W1p.gradient (w1pPosPart u) x‖ ^ 2 := by
  classical
  filter_upwards [w1pPosPart_gradient_ae u] with x hg
  rw [hg]
  by_cases hx : 0 < TauCeti.W1p.value u x
  · rw [indicator_of_mem (s := {y | 0 < TauCeti.W1p.value u y}) hx, real_inner_self_eq_norm_sq]
  · rw [indicator_of_notMem (s := {y | 0 < TauCeti.W1p.value u y}) hx, inner_zero_right,
      norm_zero, sq, mul_zero]

/-- Pointwise inner product $\langle \nabla u, \nabla [u]^- \rangle = -\|\nabla [u]^-\|^2$ a.e. -/
theorem inner_gradient_w1pNegPart_ae (u : TauCeti.W1p volume Ω_open 2) :
    ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient (w1pNegPart u) x⟫_ℝ =
        -‖TauCeti.W1p.gradient (w1pNegPart u) x‖ ^ 2 := by
  classical
  filter_upwards [w1pNegPart_gradient_ae u] with x hg
  rw [hg]
  by_cases hx : TauCeti.W1p.value u x < 0
  · rw [indicator_of_mem (s := {y | TauCeti.W1p.value u y < 0}) hx, inner_neg_right,
      norm_neg, real_inner_self_eq_norm_sq]
  · rw [indicator_of_notMem (s := {y | TauCeti.W1p.value u y < 0}) hx, neg_zero,
      inner_zero_right, norm_zero, sq, mul_zero, neg_zero]

/-- Vanishing of `‖W1p.value (w1pPosPart u)‖ ^ 2` is equivalent to `u ≤ 0` a.e. in `Ω`. -/
theorem norm_sq_w1pPosPart_eq_zero_iff_nonpos_ae (u : TauCeti.W1p volume Ω_open 2) :
    ‖TauCeti.W1p.value (w1pPosPart u)‖ ^ 2 = 0 ↔
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.value u x ≤ 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero, Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, w1pPosPart_value_ae u,
      Lp.coeFn_zero ℝ 2 (volume.restrict
        (Ω_open : Set (EuclideanSpace ℝ (Fin N))))] with x hx hp hz
    rw [hz, Pi.zero_apply, hp, max_eq_right_iff] at hx
    exact hx
  · filter_upwards [h, w1pPosPart_value_ae u,
      Lp.coeFn_zero ℝ 2 (volume.restrict
        (Ω_open : Set (EuclideanSpace ℝ (Fin N))))] with x hx hp hz
    rw [hz, Pi.zero_apply, hp, max_eq_right hx]

/-- Vanishing of `‖W1p.value (w1pNegPart u)‖ ^ 2` is equivalent to `0 ≤ u` a.e. in `Ω`. -/
theorem norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae (u : TauCeti.W1p volume Ω_open 2) :
    ‖TauCeti.W1p.value (w1pNegPart u)‖ ^ 2 = 0 ↔
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value u x := by
  rw [sq_eq_zero_iff, norm_eq_zero, Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, w1pNegPart_value_ae u,
      Lp.coeFn_zero ℝ 2 (volume.restrict
        (Ω_open : Set (EuclideanSpace ℝ (Fin N))))] with x hx hn hz
    rw [hz, Pi.zero_apply, hn, max_eq_right_iff, neg_nonpos] at hx
    exact hx
  · filter_upwards [h, w1pNegPart_value_ae u,
      Lp.coeFn_zero ℝ 2 (volume.restrict
        (Ω_open : Set (EuclideanSpace ℝ (Fin N))))] with x hx hn hz
    rw [hz, Pi.zero_apply, hn, max_eq_right (neg_nonpos.mpr hx)]

end PositiveNegativeParts

/-! ### 3. Integral and Differential Gronwall Inequalities (Lemma 2.3) -/

section Gronwall

/-- **Lemma 2.3 (Gronwall, integral form)**: if $\psi$ is continuous on $[0, \mathcal{T}]$,
$a, b \ge 0$, and $\psi(t) \le a + b \int_0^t \psi(s)\,ds$ for all $t \in [0, \mathcal{T}]$, then
$\psi(t) \le a e^{bt}$ for all $t \in [0, \mathcal{T}]$. -/
theorem gronwall_integral_le {ψ : ℝ → ℝ} {T a b : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) (hb : 0 ≤ b)
    (h : ∀ t ∈ Set.Icc 0 T, ψ t ≤ a + b * ∫ s in (0 : ℝ)..t, ψ s) :
    ∀ t ∈ Set.Icc 0 T, ψ t ≤ a * Real.exp (b * t) := by
  intro t ht
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hψ hb h t ht

/-- Differential Gronwall bound on `[0, T]` from `HasDerivAt ψ (ψ' s) s` on `(0, T)` and
`ψ' s ≤ C * ψ s`. -/
theorem le_mul_exp_of_hasDerivAt_le_mul_Ioo {ψ ψ' : ℝ → ℝ} {T C : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 T))
    (hψ_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt ψ (ψ' s) s)
    (hle : ∀ s ∈ Set.Ioo 0 T, ψ' s ≤ C * ψ s) :
    ∀ t ∈ Set.Icc 0 T, ψ t ≤ ψ 0 * Real.exp (C * t) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  have hsub_bound : ∀ ε ∈ Set.Ioo 0 t, ψ t ≤ ψ ε * Real.exp (C * (t - ε)) := by
    intro ε hε
    have hεT : Set.Icc ε t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hε.1.le ht.2
    have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := ψ) (f' := ψ')
      (δ := ψ ε) (K := C) (ε := 0) (a := ε) (b := t) (hψ_cont.mono hεT)
      (fun s hs r hr ↦
        (hψ_deriv s ⟨lt_of_lt_of_le hε.1 hs.1,
          lt_of_lt_of_le hs.2 ht.2⟩).hasDerivWithinAt.liminf_right_slope_le hr)
      le_rfl
      (fun s hs ↦ by
        linarith [hle s ⟨lt_of_lt_of_le hε.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩])
      t ⟨hε.2.le, le_rfl⟩
    simpa only [gronwallBound_ε0] using hgr
  have hlim_left : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) := by
    have hcw : ContinuousWithinAt ψ (Set.Icc 0 T) 0 := hψ_cont 0 ⟨le_rfl, ht_pos.le.trans ht.2⟩
    refine hcw.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with s hs
    exact ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hlim_exp : Tendsto (fun ε ↦ Real.exp (C * (t - ε))) (𝓝[>] 0) (𝓝 (Real.exp (C * t))) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.exp (C * (t - ε))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_prod :
      Tendsto (fun ε ↦ ψ ε * Real.exp (C * (t - ε))) (𝓝[>] 0)
        (𝓝 (ψ 0 * Real.exp (C * t))) := hlim_left.mul hlim_exp
  exact tendsto_le_of_eventuallyLE tendsto_const_nhds hlim_prod
    (Filter.Eventually.mono (Ioo_mem_nhdsGT ht_pos) fun ε hε ↦ hsub_bound ε hε)

end Gronwall

/-! ### 4. Parabolic Weak Comparison and Maximum Principle (Theorem 2.4) -/

section ParabolicComparison

variable {N : ℕ} {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}

/-- Integrability helper for `x ↦ a x * ⟪g₁ x, g₂ x⟫_ℝ` when `a` is `AEStronglyMeasurable` and
bounded on `Ω`, and `g₁, g₂` lie in `L²(Ω)`. -/
lemma integrable_bdd_mul_inner {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    {M : ℝ} (ha : ∀ x ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))), |a x| ≤ M)
    (g₁ g₂ : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))) :
    Integrable (fun x ↦ a x * ⟪g₁ x, g₂ x⟫_ℝ)
      (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hprod : Integrable (fun x ↦ max M 0 * (‖g₁ x‖ * ‖g₂ x‖))
      (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) :=
    ((Lp.memLp g₁).norm.integrable_mul (Lp.memLp g₂).norm).const_mul (max M 0)
  refine hprod.mono' (ha_meas.mul ((Lp.aestronglyMeasurable g₁).inner (Lp.aestronglyMeasurable g₂)))
    ((ae_restrict_mem Ω_open.isOpen.measurableSet).mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul ((ha x hx).trans (le_max_left M 0))
    ((abs_real_inner_le_norm (g₁ x) (g₂ x)).trans le_rfl)
    (abs_nonneg _) (le_max_right M 0)

/-- Norm-squared integral identity `‖v‖ ^ 2 = ∫ x in Ω_open, (v x) ^ 2` for `v ∈ L²(Ω)`. -/
lemma lp_two_norm_sq_eq_integral_sq
    (v : Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))) :
    ‖v‖ ^ 2 = ∫ x in Ω_open, (v x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, sq]

/-- **Theorem 2.4 (Parabolic weak comparison / maximum principle, sub-solution form)**: if `u` is
a weak Neumann solution of $\sigma \partial_t u - \nabla\cdot(a(x)\nabla u) = f(t, x, u)$ on
$\Omega \times (0, \mathcal{T})$ with $\sigma > 0$, $0 < a_0 \le a(x) \le a_{\sup}$, and $f$
uniformly $L$-Lipschitz in $u$, and $\underline{u}$ is a weak Neumann sub-solution with
$\underline{u}(\cdot, 0) \le u(\cdot, 0)$ a.e., then $\underline{u} \le u$ a.e. in
$\Omega \times [0, \mathcal{T}]$. -/
theorem parabolic_neumann_comparison_subsol
    {σ a₀ a_sup L T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ u₀_sub : EuclideanSpace ℝ (Fin N) → ℝ}
    {u u_sub : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_u dt_sub : ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hσ : 0 < σ) (ha₀ : 0 < a₀)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    (ha : ∀ x ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))), a₀ ≤ a x ∧ a x ≤ a_sup)
    (hf_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      ∀ r₁ r₂ : ℝ, |f t x r₁ - f t x r₂| ≤ L * |r₁ - r₂|)
    (hf_mem : ∀ t ∈ Set.Ioo 0 T,
      MemLp (fun x ↦ f t x (TauCeti.W1p.value (u t) x)) 2
        (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) ∧
      MemLp (fun x ↦ f t x (TauCeti.W1p.value (u_sub t) x)) 2
        (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    (hu_sol : IsWeakNeumannEvolution Ω_open σ (fun _ x ↦ a x)
      (fun t x ↦ f t x (TauCeti.W1p.value (u t) x)) u₀ T u dt_u)
    (hu_sub : IsNeumannParabolicSubsol Ω_open σ a f u₀_sub T u_sub dt_sub)
    (hinit : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))), u₀_sub x ≤ u₀ x)
    (hw_cont : ContinuousOn (fun t ↦ ‖TauCeti.W1p.value (w1pNegPart (u t - u_sub t))‖ ^ 2)
      (Set.Icc 0 T))
    (hw_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ ‖TauCeti.W1p.value (w1pNegPart (u s - u_sub s))‖ ^ 2)
        (-2 * ∫ x in Ω_open, (dt_u t x - dt_sub t x) *
          TauCeti.W1p.value (w1pNegPart (u t - u_sub t)) x) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (u_sub t) x ≤ TauCeti.W1p.value (u t) x := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  let w : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ u t - u_sub t
  let ψ : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ w1pNegPart (w t)
  let Φ : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.value (ψ t)‖ ^ 2
  let Φ' : ℝ → ℝ :=
    fun t ↦ -2 * ∫ x in Ω_open, (dt_u t x - dt_sub t x) * TauCeti.W1p.value (ψ t) x
  have ha_abs : ∀ x ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))), |a x| ≤ a_sup := fun x hx ↦
    abs_le.mpr ⟨by linarith [(ha x hx).1, (ha x hx).2, ha₀], (ha x hx).2⟩
  have hΦ_deriv : ∀ t ∈ Set.Ioo 0 T, Φ' t ≤ (2 * L / σ) * Φ t := by
    intro t ht
    have hsol_t := hu_sol.2.1 t ht (ψ t)
    have hsub_t := hu_sub.2 t ht (ψ t) (w1pNegPart_nonneg_ae (w t))
    have hint_dt1 : Integrable (fun x ↦ σ * dt_u t x * TauCeti.W1p.value (ψ t) x) μ :=
      (((Lp.memLp (dt_u t)).const_mul σ).integrable_mul (Lp.memLp (TauCeti.W1p.value (ψ t))))
    have hint_dt2 : Integrable (fun x ↦ σ * dt_sub t x * TauCeti.W1p.value (ψ t) x) μ :=
      (((Lp.memLp (dt_sub t)).const_mul σ).integrable_mul (Lp.memLp (TauCeti.W1p.value (ψ t))))
    have hint_a1 : Integrable (fun x ↦
        a x * ⟪TauCeti.W1p.gradient (u t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) μ :=
      integrable_bdd_mul_inner ha_meas ha_abs (TauCeti.W1p.gradient (u t))
        (TauCeti.W1p.gradient (ψ t))
    have hint_a2 : Integrable (fun x ↦
        a x * ⟪TauCeti.W1p.gradient (u_sub t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) μ :=
      integrable_bdd_mul_inner ha_meas ha_abs (TauCeti.W1p.gradient (u_sub t))
        (TauCeti.W1p.gradient (ψ t))
    have hint_f1 : Integrable (fun x ↦
        f t x (TauCeti.W1p.value (u t) x) * TauCeti.W1p.value (ψ t) x) μ :=
      (hf_mem t ht).1.integrable_mul (Lp.memLp (TauCeti.W1p.value (ψ t)))
    have hint_f2 : Integrable (fun x ↦
        f t x (TauCeti.W1p.value (u_sub t) x) * TauCeti.W1p.value (ψ t) x) μ :=
      (hf_mem t ht).2.integrable_mul (Lp.memLp (TauCeti.W1p.value (ψ t)))
    have hdiff_ge :
        (∫ x in Ω_open, σ * (dt_u t x - dt_sub t x) * TauCeti.W1p.value (ψ t) x) +
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (w t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) ≥
        ∫ x in Ω_open, (f t x (TauCeti.W1p.value (u t) x) -
          f t x (TauCeti.W1p.value (u_sub t) x)) * TauCeti.W1p.value (ψ t) x := by
      have hdt_eq :
          (∫ x in Ω_open, σ * (dt_u t x - dt_sub t x) * TauCeti.W1p.value (ψ t) x) =
          (∫ x in Ω_open, σ * dt_u t x * TauCeti.W1p.value (ψ t) x) -
          (∫ x in Ω_open, σ * dt_sub t x * TauCeti.W1p.value (ψ t) x) := by
        rw [← integral_sub hint_dt1 hint_dt2]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      have ha_eq :
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (w t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) =
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (u t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) -
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (u_sub t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) := by
        rw [← integral_sub hint_a1 hint_a2]
        refine integral_congr_ae ?_
        have hgsub : ⇑(TauCeti.W1p.gradient (u t - u_sub t)) =ᵐ[μ]
            TauCeti.W1p.gradient (u t) - TauCeti.W1p.gradient (u_sub t) := by
          simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
            Lp.coeFn_sub (TauCeti.W1p.gradient (u t)) (TauCeti.W1p.gradient (u_sub t))
        filter_upwards [hgsub] with x hgx
        dsimp [w]
        rw [hgx]
        simp [inner_sub_left, mul_sub]
      have hf_eq :
          (∫ x in Ω_open, (f t x (TauCeti.W1p.value (u t) x) -
            f t x (TauCeti.W1p.value (u_sub t) x)) * TauCeti.W1p.value (ψ t) x) =
          (∫ x in Ω_open, f t x (TauCeti.W1p.value (u t) x) * TauCeti.W1p.value (ψ t) x) -
          (∫ x in Ω_open, f t x (TauCeti.W1p.value (u_sub t) x) * TauCeti.W1p.value (ψ t) x) := by
        rw [← integral_sub hint_f1 hint_f2]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      linarith
    have ha_nonpos :
        (∫ x in Ω_open, a x *
          ⟪TauCeti.W1p.gradient (w t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem Ω_open.isOpen.measurableSet,
        inner_gradient_w1pNegPart_ae (w t)] with x hxΩ hinner
      have ha_pos : 0 ≤ a x := le_trans ha₀.le (ha x hxΩ).1
      dsimp [ψ]
      rw [hinner]
      nlinarith [sq_nonneg ‖TauCeti.W1p.gradient (w1pNegPart (w t)) x‖]
    have hf_ge :
        -L * Φ t ≤
        ∫ x in Ω_open, (f t x (TauCeti.W1p.value (u t) x) -
          f t x (TauCeti.W1p.value (u_sub t) x)) * TauCeti.W1p.value (ψ t) x := by
      have hΦ_eq : -L * Φ t = ∫ x in Ω_open, (-L * (TauCeti.W1p.value (ψ t) x) ^ 2) := by
        dsimp [Φ]; rw [lp_two_norm_sq_eq_integral_sq, integral_const_mul]
      rw [hΦ_eq]
      refine integral_mono_ae
        (((Lp.memLp (TauCeti.W1p.value (ψ t))).integrable_sq).const_mul (-L))
        ((hint_f1.sub hint_f2).congr (Eventually.of_forall fun x ↦ by simp [sub_mul])) ?_
      filter_upwards [ae_restrict_mem Ω_open.isOpen.measurableSet,
        TauCeti.W1p.value_sub_ae (u t) (u_sub t),
        w1pNegPart_value_ae (w t)] with x hxΩ hwv hψv
      have hψ_eq : TauCeti.W1p.value (ψ t) x = max (-(TauCeti.W1p.value (u t) x -
          TauCeti.W1p.value (u_sub t) x)) 0 := by
        dsimp [ψ, w]; rw [hψv, hwv, Pi.sub_apply]
      rw [hψ_eq]
      rcases lt_or_ge (TauCeti.W1p.value (u t) x - TauCeti.W1p.value (u_sub t) x) 0 with hneg | hnn
      · have hm : max (-(TauCeti.W1p.value (u t) x - TauCeti.W1p.value (u_sub t) x)) 0 =
            TauCeti.W1p.value (u_sub t) x - TauCeti.W1p.value (u t) x := by
          rw [max_eq_left (by linarith)]; ring
        rw [hm]
        have hlip := hf_lip t ht x hxΩ (TauCeti.W1p.value (u t) x) (TauCeti.W1p.value (u_sub t) x)
        have habs_eq : |TauCeti.W1p.value (u t) x - TauCeti.W1p.value (u_sub t) x| =
            TauCeti.W1p.value (u_sub t) x - TauCeti.W1p.value (u t) x := by
          rw [abs_of_neg hneg]; ring
        rw [habs_eq, abs_le] at hlip
        nlinarith [hlip.1]
      · rw [max_eq_right (neg_nonpos.mpr hnn)]
        simp
    have hdt_pull :
        (∫ x in Ω_open, σ * (dt_u t x - dt_sub t x) * TauCeti.W1p.value (ψ t) x) =
        σ * ∫ x in Ω_open, (dt_u t x - dt_sub t x) * TauCeti.W1p.value (ψ t) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hσ_ineq : σ * (∫ x in Ω_open, (dt_u t x - dt_sub t x) * TauCeti.W1p.value (ψ t) x) ≥
        -L * Φ t := by linarith
    dsimp [Φ']
    have hdiv_ineq : -(∫ x in Ω_open, (dt_u t x - dt_sub t x) * TauCeti.W1p.value (ψ t) x) ≤
        (L * Φ t) / σ := by
      rw [le_div_iff₀ hσ]
      nlinarith
    have hrhs_eq : (2 * L / σ) * Φ t = 2 * ((L * Φ t) / σ) := by ring
    linarith
  have hgr := le_mul_exp_of_hasDerivAt_le_mul_Ioo hw_cont hw_deriv hΦ_deriv
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ, ψ, w]
    rw [norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae]
    filter_upwards [TauCeti.W1p.value_sub_ae (u 0) (u_sub 0),
      hu_sol.1, hu_sub.1, hinit] with x hsub hu0 hsub0 hi
    rw [hsub, Pi.sub_apply, hu0]
    linarith
  intro t ht
  have hΦt_le : Φ t ≤ 0 := by
    have h1 : Φ t ≤ Φ 0 * Real.exp ((2 * L / σ) * t) := hgr t ht
    rw [hΦ0, zero_mul] at h1
    exact h1
  have hΦt_zero : Φ t = 0 := le_antisymm hΦt_le (sq_nonneg _)
  have hw_nn := (norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae (w t)).mp hΦt_zero
  filter_upwards [hw_nn, TauCeti.W1p.value_sub_ae (u t) (u_sub t)] with x hwx hsubx
  rw [hsubx, Pi.sub_apply] at hwx
  linarith

/-- **Theorem 2.4 (Parabolic weak comparison / maximum principle, super-solution form)**: if `u`
is a weak Neumann solution of $\sigma \partial_t u - \nabla\cdot(a(x)\nabla u) = f(t, x, u)$ on
$\Omega \times (0, \mathcal{T})$ with $\sigma > 0$, $0 < a_0 \le a(x) \le a_{\sup}$, and $f$
uniformly $L$-Lipschitz in $u$, and $\overline{u}$ is a weak Neumann super-solution with
$u(\cdot, 0) \le \overline{u}(\cdot, 0)$ a.e., then $u \le \overline{u}$ a.e. in
$\Omega \times [0, \mathcal{T}]$. -/
theorem parabolic_neumann_comparison_supersol
    {σ a₀ a_sup L T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ u₀_sup : EuclideanSpace ℝ (Fin N) → ℝ}
    {u u_sup : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_u dt_sup : ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hσ : 0 < σ) (ha₀ : 0 < a₀)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    (ha : ∀ x ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))), a₀ ≤ a x ∧ a x ≤ a_sup)
    (hf_lip : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      ∀ r₁ r₂ : ℝ, |f t x r₁ - f t x r₂| ≤ L * |r₁ - r₂|)
    (hf_mem : ∀ t ∈ Set.Ioo 0 T,
      MemLp (fun x ↦ f t x (TauCeti.W1p.value (u t) x)) 2
        (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) ∧
      MemLp (fun x ↦ f t x (TauCeti.W1p.value (u_sup t) x)) 2
        (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    (hu_sol : IsWeakNeumannEvolution Ω_open σ (fun _ x ↦ a x)
      (fun t x ↦ f t x (TauCeti.W1p.value (u t) x)) u₀ T u dt_u)
    (hu_sup : IsNeumannParabolicSupersol Ω_open σ a f u₀_sup T u_sup dt_sup)
    (hinit : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))), u₀ x ≤ u₀_sup x)
    (hw_cont : ContinuousOn (fun t ↦ ‖TauCeti.W1p.value (w1pNegPart (u_sup t - u t))‖ ^ 2)
      (Set.Icc 0 T))
    (hw_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ ‖TauCeti.W1p.value (w1pNegPart (u_sup s - u s))‖ ^ 2)
        (-2 * ∫ x in Ω_open, (dt_sup t x - dt_u t x) *
          TauCeti.W1p.value (w1pNegPart (u_sup t - u t)) x) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (u t) x ≤ TauCeti.W1p.value (u_sup t) x := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  let w : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ u_sup t - u t
  let ψ : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ w1pNegPart (w t)
  let Φ : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.value (ψ t)‖ ^ 2
  let Φ' : ℝ → ℝ :=
    fun t ↦ -2 * ∫ x in Ω_open, (dt_sup t x - dt_u t x) * TauCeti.W1p.value (ψ t) x
  have ha_abs : ∀ x ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))), |a x| ≤ a_sup := fun x hx ↦
    abs_le.mpr ⟨by linarith [(ha x hx).1, (ha x hx).2, ha₀], (ha x hx).2⟩
  have hΦ_deriv : ∀ t ∈ Set.Ioo 0 T, Φ' t ≤ (2 * L / σ) * Φ t := by
    intro t ht
    have hsup_t := hu_sup.2 t ht (ψ t) (w1pNegPart_nonneg_ae (w t))
    have hsol_t := hu_sol.2.1 t ht (ψ t)
    have hint_dt1 : Integrable (fun x ↦ σ * dt_sup t x * TauCeti.W1p.value (ψ t) x) μ :=
      (((Lp.memLp (dt_sup t)).const_mul σ).integrable_mul (Lp.memLp (TauCeti.W1p.value (ψ t))))
    have hint_dt2 : Integrable (fun x ↦ σ * dt_u t x * TauCeti.W1p.value (ψ t) x) μ :=
      (((Lp.memLp (dt_u t)).const_mul σ).integrable_mul (Lp.memLp (TauCeti.W1p.value (ψ t))))
    have hint_a1 : Integrable (fun x ↦
        a x * ⟪TauCeti.W1p.gradient (u_sup t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) μ :=
      integrable_bdd_mul_inner ha_meas ha_abs (TauCeti.W1p.gradient (u_sup t))
        (TauCeti.W1p.gradient (ψ t))
    have hint_a2 : Integrable (fun x ↦
        a x * ⟪TauCeti.W1p.gradient (u t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) μ :=
      integrable_bdd_mul_inner ha_meas ha_abs (TauCeti.W1p.gradient (u t))
        (TauCeti.W1p.gradient (ψ t))
    have hint_f1 : Integrable (fun x ↦
        f t x (TauCeti.W1p.value (u_sup t) x) * TauCeti.W1p.value (ψ t) x) μ :=
      (hf_mem t ht).2.integrable_mul (Lp.memLp (TauCeti.W1p.value (ψ t)))
    have hint_f2 : Integrable (fun x ↦
        f t x (TauCeti.W1p.value (u t) x) * TauCeti.W1p.value (ψ t) x) μ :=
      (hf_mem t ht).1.integrable_mul (Lp.memLp (TauCeti.W1p.value (ψ t)))
    have hdiff_ge :
        (∫ x in Ω_open, σ * (dt_sup t x - dt_u t x) * TauCeti.W1p.value (ψ t) x) +
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (w t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) ≥
        ∫ x in Ω_open, (f t x (TauCeti.W1p.value (u_sup t) x) -
          f t x (TauCeti.W1p.value (u t) x)) * TauCeti.W1p.value (ψ t) x := by
      have hdt_eq :
          (∫ x in Ω_open, σ * (dt_sup t x - dt_u t x) * TauCeti.W1p.value (ψ t) x) =
          (∫ x in Ω_open, σ * dt_sup t x * TauCeti.W1p.value (ψ t) x) -
          (∫ x in Ω_open, σ * dt_u t x * TauCeti.W1p.value (ψ t) x) := by
        rw [← integral_sub hint_dt1 hint_dt2]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      have ha_eq :
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (w t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) =
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (u_sup t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) -
          (∫ x in Ω_open, a x *
            ⟪TauCeti.W1p.gradient (u t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) := by
        rw [← integral_sub hint_a1 hint_a2]
        refine integral_congr_ae ?_
        have hgsub : ⇑(TauCeti.W1p.gradient (u_sup t - u t)) =ᵐ[μ]
            TauCeti.W1p.gradient (u_sup t) - TauCeti.W1p.gradient (u t) := by
          simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
            Lp.coeFn_sub (TauCeti.W1p.gradient (u_sup t)) (TauCeti.W1p.gradient (u t))
        filter_upwards [hgsub] with x hgx
        dsimp [w]
        rw [hgx]
        simp [inner_sub_left, mul_sub]
      have hf_eq :
          (∫ x in Ω_open, (f t x (TauCeti.W1p.value (u_sup t) x) -
            f t x (TauCeti.W1p.value (u t) x)) * TauCeti.W1p.value (ψ t) x) =
          (∫ x in Ω_open, f t x (TauCeti.W1p.value (u_sup t) x) * TauCeti.W1p.value (ψ t) x) -
          (∫ x in Ω_open, f t x (TauCeti.W1p.value (u t) x) * TauCeti.W1p.value (ψ t) x) := by
        rw [← integral_sub hint_f1 hint_f2]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      linarith
    have ha_nonpos :
        (∫ x in Ω_open, a x *
          ⟪TauCeti.W1p.gradient (w t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem Ω_open.isOpen.measurableSet,
        inner_gradient_w1pNegPart_ae (w t)] with x hxΩ hinner
      have ha_pos : 0 ≤ a x := le_trans ha₀.le (ha x hxΩ).1
      dsimp [ψ]
      rw [hinner]
      nlinarith [sq_nonneg ‖TauCeti.W1p.gradient (w1pNegPart (w t)) x‖]
    have hf_ge :
        -L * Φ t ≤
        ∫ x in Ω_open, (f t x (TauCeti.W1p.value (u_sup t) x) -
          f t x (TauCeti.W1p.value (u t) x)) * TauCeti.W1p.value (ψ t) x := by
      have hΦ_eq : -L * Φ t = ∫ x in Ω_open, (-L * (TauCeti.W1p.value (ψ t) x) ^ 2) := by
        dsimp [Φ]; rw [lp_two_norm_sq_eq_integral_sq, integral_const_mul]
      rw [hΦ_eq]
      refine integral_mono_ae
        (((Lp.memLp (TauCeti.W1p.value (ψ t))).integrable_sq).const_mul (-L))
        ((hint_f1.sub hint_f2).congr (Eventually.of_forall fun x ↦ by simp [sub_mul])) ?_
      filter_upwards [ae_restrict_mem Ω_open.isOpen.measurableSet,
        TauCeti.W1p.value_sub_ae (u_sup t) (u t),
        w1pNegPart_value_ae (w t)] with x hxΩ hwv hψv
      have hψ_eq : TauCeti.W1p.value (ψ t) x = max (-(TauCeti.W1p.value (u_sup t) x -
          TauCeti.W1p.value (u t) x)) 0 := by
        dsimp [ψ, w]; rw [hψv, hwv, Pi.sub_apply]
      rw [hψ_eq]
      rcases lt_or_ge (TauCeti.W1p.value (u_sup t) x - TauCeti.W1p.value (u t) x) 0 with hneg | hnn
      · have hm : max (-(TauCeti.W1p.value (u_sup t) x - TauCeti.W1p.value (u t) x)) 0 =
            TauCeti.W1p.value (u t) x - TauCeti.W1p.value (u_sup t) x := by
          rw [max_eq_left (by linarith)]; ring
        rw [hm]
        have hlip := hf_lip t ht x hxΩ (TauCeti.W1p.value (u_sup t) x) (TauCeti.W1p.value (u t) x)
        have habs_eq : |TauCeti.W1p.value (u_sup t) x - TauCeti.W1p.value (u t) x| =
            TauCeti.W1p.value (u t) x - TauCeti.W1p.value (u_sup t) x := by
          rw [abs_of_neg hneg]; ring
        rw [habs_eq, abs_le] at hlip
        nlinarith [hlip.1]
      · rw [max_eq_right (neg_nonpos.mpr hnn)]
        simp
    have hdt_pull :
        (∫ x in Ω_open, σ * (dt_sup t x - dt_u t x) * TauCeti.W1p.value (ψ t) x) =
        σ * ∫ x in Ω_open, (dt_sup t x - dt_u t x) * TauCeti.W1p.value (ψ t) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hσ_ineq : σ * (∫ x in Ω_open, (dt_sup t x - dt_u t x) * TauCeti.W1p.value (ψ t) x) ≥
        -L * Φ t := by linarith
    dsimp [Φ']
    have hdiv_ineq : -(∫ x in Ω_open, (dt_sup t x - dt_u t x) * TauCeti.W1p.value (ψ t) x) ≤
        (L * Φ t) / σ := by
      rw [le_div_iff₀ hσ]
      nlinarith
    have hrhs_eq : (2 * L / σ) * Φ t = 2 * ((L * Φ t) / σ) := by ring
    linarith
  have hgr := le_mul_exp_of_hasDerivAt_le_mul_Ioo hw_cont hw_deriv hΦ_deriv
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ, ψ, w]
    rw [norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae]
    filter_upwards [TauCeti.W1p.value_sub_ae (u_sup 0) (u 0),
      hu_sup.1, hu_sol.1, hinit] with x hsub hsup0 hu0 hi
    rw [hsub, Pi.sub_apply, hu0]
    linarith
  intro t ht
  have hΦt_le : Φ t ≤ 0 := by
    have h1 : Φ t ≤ Φ 0 * Real.exp ((2 * L / σ) * t) := hgr t ht
    rw [hΦ0, zero_mul] at h1
    exact h1
  have hΦt_zero : Φ t = 0 := le_antisymm hΦt_le (sq_nonneg _)
  have hw_nn := (norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae (w t)).mp hΦt_zero
  filter_upwards [hw_nn, TauCeti.W1p.value_sub_ae (u_sup t) (u t)] with x hwx hsubx
  rw [hsubx, Pi.sub_apply] at hwx
  linarith

end ParabolicComparison

end Papers.arxiv_2604_21756

end
