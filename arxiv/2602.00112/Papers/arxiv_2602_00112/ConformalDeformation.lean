module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beldjilali Gherici, Bayour Benaoumeur,
   Bouzir Habib, "Torse-forming vector field with certain deformations", arXiv:2602.00112 (v1),
   https://arxiv.org/abs/2602.00112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TorseForming.Basic

import PaperLib.Geometry.TorseForming.DiagonalMetric

/-!
# Conformal Deformations of Torse-Forming Vector Fields

This module formalizes Section 1 (Proposition 1.1) and Section 2.1 (conformal Levi-Civita
connection identity and Theorem 2.1) of Beldjilali Gherici, Bayour Benaoumeur, and Bouzir Habib,
*Torse-forming vector field with certain deformations* (`arXiv:2602.00112v1`), under standard Lean
axioms.

Given a smooth Riemannian manifold `(M, g)` and a torse-forming vector field `V` with conformal
scalar `f : M → ℝ` and generating one-form `θ` satisfying `g(V, V) = e^{2ρ}`, Proposition 1.1
identifies `θ = dρ - f e^{-2ρ} ω` where `ω = V^♭`. Under a conformal metric deformation
`g̃ = e^{2σ} g` with `σ ∈ C^∞(M)`, the Levi-Civita connection `∇̃` satisfies
`∇̃_X V = (f + V(σ)) X + (X(ρ) + X(σ)) V - ω(X)(f e^{-2ρ} V + grad_g σ)`. When `dim M ≥ 2`, a
proper torse-forming vector field `V` becomes recurrent with respect to `g̃` if and only if
`grad_g σ = -f e^{-2ρ} V`.

## Main declarations

- `Papers.arxiv_2602_00112.covariantDeriv_flat_of_torseForming`: covariant derivative identity
  `(∇_u ω)_x(w) = f(x) g_x(u, w) + θ_x(u) ω_x(w)`.
- `Papers.arxiv_2602_00112.flat_self_eq_exp_iff_sqrt_inner_eq_exp`: agreement equivalence
  `ω_x(V_x) = e^{2 ρ(x)} ↔ √(g_x(V_x, V_x)) = e^{ρ(x)}`.
- `Papers.arxiv_2602_00112.generatingForm_apply_of_torseForming`: pointwise generating one-form
  identity `θ_x(u) = dρ_x(u) - f(x) e^{-2 ρ(x)} ω_x(u)`.
- `Papers.arxiv_2602_00112.generatingForm_eq_of_torseForming`: continuous linear map form
  `θ_x = dρ_x - (f(x) e^{-2 ρ(x)}) • ω_x` (Proposition 1.1).
- `Papers.arxiv_2602_00112.leviCivitaConnection_expRescale_torseForming`: Levi-Civita covariant
  derivative of `V` under `g̃ = e^{2σ} g`.
- `Papers.arxiv_2602_00112.exists_isTorseForming_expRescale_mgradient_ne`: witness on hyperbolic
  3-space in horospherical coordinates showing a proper torse-forming field with `g(V, V) = e^{2ρ}`
  remains torse-forming under `σ = 0` without `grad_g σ = -f e^{-2ρ} V`.
- `Papers.arxiv_2602_00112.isRecurrentWith_expRescale_of_mgradient_eq`: sufficiency direction of
  Theorem 2.1 (`grad_g σ = -f e^{-2ρ} V` implies `V` is recurrent with form `θ` under `g̃`).
- `Papers.arxiv_2602_00112.mgradient_eq_of_isRecurrent_expRescale`: necessity direction of
  Theorem 2.1 in dimension `2 ≤ dim E`.
- `Papers.arxiv_2602_00112.isRecurrent_expRescale_iff`: combined equivalence of Theorem 2.1 under
  `2 ≤ Module.finrank ℝ E`.
- `Papers.arxiv_2602_00112.exists_isRecurrent_expRescale_real_mgradient_ne`: sharp `1`-dimensional
  proper torse-forming counterexample on `M = ℝ` showing necessity fails without
  `2 ≤ Module.finrank ℝ E`.

## Source correspondence

- `TorseForming_Deformation.tex` (`arXiv:2602.00112v1`), Section 1
  and Section 2.1:
  - Eq. `\label{TFVF2}` and Agreement (`‖V‖ = e^ρ ↔ ω(V) = e^{2ρ}`):
    `covariantDeriv_flat_of_torseForming`, `flat_self_eq_exp_iff_sqrt_inner_eq_exp`.
  - Proposition 1.1 (`\label{Prop1}`, eq. `\label{Theta}`): `generatingForm_apply_of_torseForming`,
    `generatingForm_eq_of_torseForming`.
  - Conformal connection formula and line 169 remark:
    `leviCivitaConnection_expRescale_torseForming`,
    `exists_isTorseForming_expRescale_mgradient_ne`.
  - Theorem 2.1: `isRecurrentWith_expRescale_of_mgradient_eq`,
    `mgradient_eq_of_isRecurrent_expRescale`, `isRecurrent_expRescale_iff`.

## Formalization notes

- In Section 2.1 (line 169 of `TorseForming_Deformation.tex`, `arXiv:2602.00112v1`), the prose
  remarks that "`V` is a torse-forming vector field on `(M, g̃)` if and only if
  `grad σ = -f e^{-2ρ} V`". Under all standing hypotheses of Section 2.1, taking `σ = 0` leaves
  `g̃ = g`, so a proper torse-forming vector field `V` remains torse-forming on `(M, g̃)` even when
  `f ≠ 0` and `grad_g σ = 0 ≠ -f e^{-2ρ} V` (`exists_isTorseForming_expRescale_mgradient_ne`). It
  is specifically the stronger condition that `V` becomes *recurrent* (`f̃ = 0`) on `(M, g̃)` that
  requires `grad_g σ = -f e^{-2ρ} V`.
- Theorem 2.1 in `arXiv:2602.00112v1` requires dimension `n ≥ 2`
  (`2 ≤ Module.finrank ℝ E`) so that the orthogonal distribution `(V_x)^⊥` is nontrivial at each
  point, decoupling the `X` and `V` components in the necessity direction. On `M = ℝ` with
  `g₀ = dx²`, `V(x) = e^x ∂_x`, `ρ(x) = x`, `f(x) = 2 e^x`, `θ_x = -dx`, and `σ = 0`, `V` is
  proper torse-forming on `(ℝ, g₀)` and already recurrent under `g̃ = g₀` while
  `grad_{g₀} σ = 0 ≠ -f e^{-2ρ} V`, as verified by
  `exists_isRecurrent_expRescale_real_mgradient_ne`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

section ManifoldResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-! ### 1. Generating One-Form Identity (Proposition 1.1) -/

/-- **Dual one-form covariant derivative identity.** For a torse-forming vector
field `V` with `(f, θ)` on `(M, g)` and `ω = g.flat V`,
`(∇_u ω)_x(w) = f(x) g_x(u, w) + θ_x(u) ω_x(w)`. -/
theorem covariantDeriv_flat_of_torseForming
    {f : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V) (x : M) (u w : TangentSpace I x) :
    (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (g.flat V)) x u w =
      f x * g.inner x u w + θ x u * g.flat V x w :=
  g.hom_leviCivitaConnection_flat_of_isTorseFormingWith h x u w

omit [FiniteDimensional ℝ E] in
/-- **Section 1 Agreement (`‖V‖ = e^ρ ↔ ω(V) = e^{2ρ}`).** For any vector field `V` and scalar
`ρ : M → ℝ` on `(M, g)`, `ω_x(V_x) = e^{2 ρ(x)}` if and only if `√(g_x(V_x, V_x)) = e^{ρ(x)}`. -/
theorem flat_self_eq_exp_iff_sqrt_inner_eq_exp
    (V : Π x : M, TangentSpace I x) (ρ : M → ℝ) (x : M) :
    g.flat V x (V x) = Real.exp (2 * ρ x) ↔ √(g.inner x (V x) (V x)) = Real.exp (ρ x) := by
  rw [flat_apply, two_mul, Real.exp_add, ← sq]
  exact (Real.sqrt_eq_iff_eq_sq (g.inner_self_nonneg x (V x)) (Real.exp_pos (ρ x)).le).symm

/-- **Proposition 1.1 (`\label{Prop1}`, pointwise form).** For a torse-forming vector field `V`
with `(f, θ)` on `(M, g)` satisfying `g_x(V_x, V_x) = e^{2 ρ(x)}`, the generating one-form
evaluates on `u : TangentSpace I x` as `θ_x(u) = dρ_x(u) - f(x) e^{-2 ρ(x)} ω_x(u)`. -/
theorem generatingForm_apply_of_torseForming
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (x : M) (u : TangentSpace I x) :
    θ x u = mvfderiv I ρ x u - f x * Real.exp (-2 * ρ x) * g.flat V x u :=
  g.generatingForm_apply_of_isTorseFormingWith h hρ x u

/-- **Proposition 1.1 (`\label{Prop1}`, eq. `\label{Theta}`).** For a torse-forming vector field `V`
with `(f, θ)` on `(M, g)` satisfying `g_x(V_x, V_x) = e^{2 ρ(x)}`,
`θ_x = dρ_x - (f(x) e^{-2 ρ(x)}) • ω_x` where `ω = g.flat V`. -/
theorem generatingForm_eq_of_torseForming
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x)) (x : M) :
    θ x = mvfderiv I ρ x - (f x * Real.exp (-2 * ρ x)) • g.flat V x :=
  g.generatingForm_eq_of_isTorseFormingWith h hρ x

/-! ### 2. Conformal Levi-Civita Connection Identity -/

/-- **Conformal covariant derivative identity.** Under `g̃ = e^{2σ} g` with
`σ ∈ C^∞(M)`, for a torse-forming vector field `V` with `(f, θ)` satisfying
`g_x(V_x, V_x) = e^{2 ρ(x)}`,
`∇̃_u V(x) = (f(x) + dσ_x(V_x)) • u + (dρ_x(u) + dσ_x(u)) • V_x`
`  - ω_x(u) • ((f(x) e^{-2 ρ(x)}) • V_x + grad_g σ(x))`. -/
theorem leviCivitaConnection_expRescale_torseForming
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (x : M) (u : TangentSpace I x) :
    (g.expRescale σ hσ).leviCivitaConnection V x u =
      (f x + mvfderiv I σ x (V x)) • u + (mvfderiv I ρ x u + mvfderiv I σ x u) • V x -
        g.flat V x u • ((f x * Real.exp (-2 * ρ x)) • V x + g.mgradient σ x) := by
  rw [g.leviCivitaConnection_expRescale_apply σ hσ (h.mdifferentiableAt x) u,
    h.leviCivitaConnection_eq x u, generatingForm_apply_of_torseForming g h hρ x u,
    g.flat_apply_comm V x u, mul_comm (f x * Real.exp (-2 * ρ x)) (g.flat V x u)]
  simp only [sub_smul, mul_smul, add_smul, smul_add]
  abel

/-! ### 3. Conformal Transformation to a Recurrent Vector Field (Theorem 2.1) -/

private theorem scalar_add_mvfderiv_self_eq_zero_of_mgradient_eq
    {f ρ σ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, g.mgradient σ x = -(f x * Real.exp (-2 * ρ x)) • V x) (x : M) :
    f x + mvfderiv I σ x (V x) = 0 := by
  have hinner : g.inner x (V x) (V x) = Real.exp (2 * ρ x) := by
    rw [← g.flat_apply]; exact hρ x
  have hexp : Real.exp (-2 * ρ x) * Real.exp (2 * ρ x) = 1 := by
    rw [← Real.exp_add, show -2 * ρ x + 2 * ρ x = 0 by ring, Real.exp_zero]
  rw [← g.inner_mgradient σ x (V x), hgrad x, map_smul, smul_apply, smul_eq_mul, hinner]
  calc f x + -(f x * Real.exp (-2 * ρ x)) * Real.exp (2 * ρ x)
      = f x - f x * (Real.exp (-2 * ρ x) * Real.exp (2 * ρ x)) := by ring
    _ = 0 := by rw [hexp, mul_one, sub_self]

private theorem mvfderiv_add_mvfderiv_eq_generatingForm_of_mgradient_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hgrad : ∀ x : M, g.mgradient σ x = -(f x * Real.exp (-2 * ρ x)) • V x)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I ρ x u + mvfderiv I σ x u = θ x u := by
  rw [← g.inner_mgradient σ x u, hgrad x, map_smul, smul_apply, smul_eq_mul,
    ← flat_apply, generatingForm_apply_of_torseForming g h hρ x u]
  ring

/-- **Sufficiency direction of Theorem 2.1.** On a Riemannian manifold `(M, g)`,
if `V` is proper torse-forming with `(f, θ)` and `g(V, V) = e^{2ρ}`, and
`grad_g σ = -f e^{-2ρ} V`, then `V` is recurrent with generating one-form `θ` with respect to
`g̃ = e^{2σ} g`. -/
theorem isRecurrentWith_expRescale_of_mgradient_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M, g.mgradient σ x = -(f x * Real.exp (-2 * ρ x)) • V x) :
    (g.expRescale σ hσ).IsRecurrentWith θ V := by
  have : Nonempty M := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hp.scalar_ne_zero (funext fun x ↦ isEmptyElim x)
  rw [isRecurrentWith_iff]
  refine ⟨hp.contMDiff, hp.isTorseFormingWith.contMDiff_form, fun x u ↦ ?_, ?_⟩
  · rw [leviCivitaConnection_expRescale_torseForming g hp.isTorseFormingWith hρ hσ x u,
      scalar_add_mvfderiv_self_eq_zero_of_mgradient_eq g hρ hgrad x,
      mvfderiv_add_mvfderiv_eq_generatingForm_of_mgradient_eq g hp.isTorseFormingWith hρ hgrad x u,
      hgrad x]
    simp only [neg_smul, add_neg_cancel, zero_smul, smul_zero, zero_add, sub_zero]
  · obtain ⟨U, -, hU_dense, hU_ne⟩ := hp.exists_dense_open_form_ne_zero
    obtain ⟨x₀, hx₀⟩ := hU_dense.nonempty
    exact fun h0 ↦ hU_ne x₀ hx₀ (congrFun h0 x₀)

/-- Existential form of the sufficiency direction of Theorem 2.1. -/
theorem isRecurrent_expRescale_of_mgradient_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M, g.mgradient σ x = -(f x * Real.exp (-2 * ρ x)) • V x) :
    (g.expRescale σ hσ).IsRecurrent V := by
  rw [isRecurrent_iff]
  exact ⟨θ, isRecurrentWith_expRescale_of_mgradient_eq g hp hρ hσ hgrad⟩

private theorem scalar_add_mvfderiv_self_eq_zero_of_isRecurrent_expRescale
    (hn : 2 ≤ Module.finrank ℝ E)
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hrec : (g.expRescale σ hσ).IsRecurrent V) (x : M) :
    f x + mvfderiv I σ x (V x) = 0 := by
  obtain ⟨θ', hrec'⟩ := (isRecurrent_iff _ V).mp hrec
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := g.exists_mem_orthogonalDistribution_ne_zero V hn x
  have hu₀_flat : g.flat V x u₀ = 0 := (g.mem_orthogonalDistribution_iff).mp hu₀_mem
  have hu₀_orth : g.inner x (V x) u₀ = 0 := by rw [← g.flat_apply]; exact hu₀_flat
  have heq := (leviCivitaConnection_expRescale_torseForming g h hρ hσ x u₀).symm.trans
    (hrec'.leviCivitaConnection_eq x u₀)
  rw [hu₀_flat, zero_smul, sub_zero] at heq
  have hpair := congrArg (fun w ↦ g.inner x w u₀) heq
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hu₀_orth, mul_zero,
    add_zero] at hpair
  exact (mul_eq_zero.mp hpair).resolve_right (g.pos x u₀ hu₀_ne).ne'

/-- **Necessity direction of Theorem 2.1.** On a Riemannian manifold `(M, g)` of
dimension `2 ≤ dim E`, if `V` is torse-forming with `(f, θ)` and `g(V, V) = e^{2ρ}`, and `V` is
recurrent with respect to `g̃ = e^{2σ} g`, then `grad_g σ = -f e^{-2ρ} V` everywhere on `M`. -/
theorem mgradient_eq_of_isRecurrent_expRescale
    (hn : 2 ≤ Module.finrank ℝ E)
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hrec : (g.expRescale σ hσ).IsRecurrent V) (x : M) :
    g.mgradient σ x = -(f x * Real.exp (-2 * ρ x)) • V x := by
  obtain ⟨θ', hrec'⟩ := (isRecurrent_iff _ V).mp hrec
  have ha : f x + mvfderiv I σ x (V x) = 0 :=
    scalar_add_mvfderiv_self_eq_zero_of_isRecurrent_expRescale g hn h hρ hσ
      ((isRecurrent_iff _ V).mpr ⟨θ', hrec'⟩) x
  set W : TangentSpace I x := (f x * Real.exp (-2 * ρ x)) • V x + g.mgradient σ x
  have heqV := (leviCivitaConnection_expRescale_torseForming g h hρ hσ x (V x)).symm.trans
    (hrec'.leviCivitaConnection_eq x (V x))
  rw [ha, zero_smul, zero_add, hρ x] at heqV
  have hW_par : W = (Real.exp (-2 * ρ x) *
      (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x) - θ' x (V x))) • V x := by
    have hsub : Real.exp (2 * ρ x) • W =
        (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x) - θ' x (V x)) • V x := by
      rw [sub_smul, eq_sub_iff_add_eq, add_comm]
      exact (sub_eq_iff_eq_add.mp heqV).symm
    have hexp : Real.exp (-2 * ρ x) * Real.exp (2 * ρ x) = 1 := by
      rw [← Real.exp_add, show -2 * ρ x + 2 * ρ x = 0 by ring, Real.exp_zero]
    calc W = (Real.exp (-2 * ρ x) * Real.exp (2 * ρ x)) • W := by rw [hexp, one_smul]
      _ = Real.exp (-2 * ρ x) • (Real.exp (2 * ρ x) • W) := mul_smul _ _ _
      _ = (Real.exp (-2 * ρ x) *
            (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x) - θ' x (V x))) • V x := by
          rw [hsub, ← mul_smul]
  have hinner : g.inner x (V x) (V x) = Real.exp (2 * ρ x) := by
    rw [← g.flat_apply]; exact hρ x
  have hW_orth : g.inner x W (V x) = 0 := by
    have hexp : Real.exp (-2 * ρ x) * Real.exp (2 * ρ x) = 1 := by
      rw [← Real.exp_add, show -2 * ρ x + 2 * ρ x = 0 by ring, Real.exp_zero]
    simp only [W, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hinner,
      g.inner_mgradient]
    calc (f x * Real.exp (-2 * ρ x)) * Real.exp (2 * ρ x) + mvfderiv I σ x (V x)
        = f x * (Real.exp (-2 * ρ x) * Real.exp (2 * ρ x)) + mvfderiv I σ x (V x) := by ring
      _ = f x + mvfderiv I σ x (V x) := by rw [hexp, mul_one]
      _ = 0 := ha
  have hc_zero : Real.exp (-2 * ρ x) *
      (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x) - θ' x (V x)) = 0 := by
    rw [hW_par, map_smul, smul_apply, smul_eq_mul, hinner] at hW_orth
    exact (mul_eq_zero.mp hW_orth).resolve_right (Real.exp_pos _).ne'
  have hW_zero : W = 0 := by rw [hW_par, hc_zero, zero_smul]
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right hW_zero

/-- **Theorem 2.1.** On a Riemannian manifold `(M, g)` of dimension `2 ≤ dim E`,
let `V` be a proper torse-forming vector field with `(f, θ)` satisfying `g(V, V) = e^{2ρ}`. For
any `σ ∈ C^∞(M)`, `V` is recurrent with respect to `g̃ = e^{2σ} g` if and only if
`grad_g σ = -f e^{-2ρ} V`. -/
theorem isRecurrent_expRescale_iff
    (hn : 2 ≤ Module.finrank ℝ E)
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    (g.expRescale σ hσ).IsRecurrent V ↔
      ∀ x : M, g.mgradient σ x = -(f x * Real.exp (-2 * ρ x)) • V x :=
  ⟨mgradient_eq_of_isRecurrent_expRescale g hn hp.isTorseFormingWith hρ hσ,
    isRecurrent_expRescale_of_mgradient_eq g hp hρ hσ⟩

/-- **Theorem 2.1 (`\label{Th1}`, explicit generating form).** Under the hypotheses of
`isRecurrent_expRescale_iff`, `V` is recurrent with generating one-form `θ` with respect to
`g̃ = e^{2σ} g` if and only if `grad_g σ = -f e^{-2ρ} V`. -/
theorem isRecurrentWith_expRescale_iff
    (hn : 2 ≤ Module.finrank ℝ E)
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ} {V : Π x : M, TangentSpace I x}
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    (g.expRescale σ hσ).IsRecurrentWith θ V ↔
      ∀ x : M, g.mgradient σ x = -(f x * Real.exp (-2 * ρ x)) • V x :=
  ⟨fun hrec ↦ mgradient_eq_of_isRecurrent_expRescale g hn hp.isTorseFormingWith hρ hσ
      ((isRecurrent_iff _ V).mpr ⟨θ, hrec⟩),
    isRecurrentWith_expRescale_of_mgradient_eq g hp hρ hσ⟩

end ManifoldResults

/-! ### 4. Sharpness Counterexamples and Prose Remark Witness -/

section SharpnessAndNotes

private def horosphericalScale (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if i = 0 then 1 else Real.exp (x 0)

private lemma contMDiff_horosphericalScale (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (horosphericalScale i) := by
  have hp : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact contMDiff_const
  · exact hp.exp.contMDiff
  · exact hp.exp.contMDiff

private lemma horosphericalScale_ne_zero (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    horosphericalScale i x ≠ 0 := by
  fin_cases i <;> simp [horosphericalScale, Real.exp_ne_zero]

/-- **Counterexample to the line-169 prose remark on hyperbolic 3-space.** At line 169 of
`TorseForming_Deformation.tex` (`arXiv:2602.00112v1`), the source states that "`V` is a
torse-forming vector field on `(M, g̃)` if and only if `grad σ = -f e^{-2ρ} V`". On
`EuclideanSpace ℝ (Fin 3)` (dimension `3 ≥ 2`) with the horospherical hyperbolic metric
`g = dx₀² + e^{2 x₀} (dx₁² + dx₂²)`, the unit vector field `V = ∂_{x₀}` satisfies all standing
hypotheses of Section 2.1: it is *proper* torse-forming with `f = 1` and `θ = -dx₀`, and
`g(V, V) = e^{2·0}` (`ρ = 0`). Taking `σ = 0` yields `g̃ = g`, so `V` remains torse-forming on
`(M, g̃)` while `grad_g 0 (0) = 0 ≠ -(f(0) e^{-2 ρ(0)}) • V(0)`. It is specifically *recurrence*
(`f̃ = 0`), not the torse-forming property, that forces `grad_g σ = -f e^{-2ρ} V`. -/
theorem exists_isTorseForming_expRescale_mgradient_ne :
    let h0 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := contMDiff_const
    ∃ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x))
      (f ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x),
      2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      g.IsProperTorseFormingWith f θ V ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), g.flat V x (V x) = Real.exp (2 * ρ x)) ∧
      (g.expRescale 0 h0).IsTorseForming V ∧
      g.mgradient 0 0 ≠ -(f 0 * Real.exp (-2 * ρ 0)) • V 0 := by
  intro h0
  let g := diagonalRiemannianMetric horosphericalScale
    contMDiff_horosphericalScale horosphericalScale_ne_zero
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
  let θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    fun x ↦ -mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ diagonalFrame horosphericalScale 0 x
  have hV : CMDiff ∞ (T% V) :=
    contMDiff_diagonalFrame contMDiff_horosphericalScale horosphericalScale_ne_zero 0
  have hproj : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  have hθ_smooth : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (θ x)) := by
    refine ((contMDiff_const (c := (-1 : ℝ))).smul_section
      (g.contMDiff_mvfderiv_section hproj)).congr fun x ↦ ?_
    dsimp only [TotalSpace.mk', θ]
    congr 1
    ext u
    simp
  have hθV : ∀ x : EuclideanSpace ℝ (Fin 3), θ x (V x) = -1 := fun x ↦ by
    dsimp only [θ, V]
    rw [neg_apply, mvfderiv_diagonalFrame]
    have hs0 : horosphericalScale 0 x = 1 := rfl
    rw [hs0, coordPartial_coord, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hθ_other : ∀ (x : EuclideanSpace ℝ (Fin 3)) {i : Fin 3}, i ≠ 0 →
      θ x (diagonalFrame horosphericalScale i x) = 0 := fun x i hi ↦ by
    dsimp only [θ]
    rw [neg_apply, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    ring
  have htf_eq : ∀ (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x),
      g.leviCivitaConnection V x u = f x • u + θ x u • V x := by
    intro x u
    refine DFunLike.congr_fun
      (clm_ext_diagonalFrame contMDiff_horosphericalScale horosphericalScale_ne_zero
        (L₁ := g.leviCivitaConnection V x)
        (L₂ := f x • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) +
          (θ x).smulRight (V x)) fun i ↦ ?_) u
    have hs0 : horosphericalScale 0 = fun _ ↦ 1 := rfl
    have hs1 : horosphericalScale 1 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0) := rfl
    have hs2 : horosphericalScale 2 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0) := rfl
    have hexp0 : coordPartial 0 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x =
        Real.exp (x 0) := by
      rw [coordPartial_comp_coord_eq Real.differentiableAt_exp, Real.deriv_exp,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    · have h00 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 0 x) = 0 := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_zero, hs0]
        simp
      rw [h00, hθV x]
      simp [f, V]
    · have h01 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 1 x) =
          diagonalFrame horosphericalScale 1 x := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_one, hs1, hs0, hexp0]
        simp [Real.exp_ne_zero]
      rw [h01, hθ_other x (by decide)]
      simp [f]
    · have h02 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 2 x) =
          diagonalFrame horosphericalScale 2 x := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_two, hs2, hs0, hexp0]
        simp [Real.exp_ne_zero]
      rw [h02, hθ_other x (by decide)]
      simp [f]
  have hp : g.IsProperTorseFormingWith f θ V := by
    rw [g.isProperTorseFormingWith_iff, g.isTorseFormingWith_iff]
    refine ⟨⟨hV, contMDiff_const, hθ_smooth, htf_eq⟩,
      fun h0' ↦ one_ne_zero (congrFun h0' 0), Set.univ, isOpen_univ, dense_univ, fun x _ h0' ↦ ?_⟩
    have h1 := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦ L (V x)) h0'
    rw [hθV x, zero_apply] at h1
    norm_num at h1
  have hρ : ∀ x : EuclideanSpace ℝ (Fin 3), g.flat V x (V x) = Real.exp (2 * ρ x) := by
    intro x
    rw [flat_apply]
    dsimp only [g, V, ρ]
    rw [diagonalRiemannianMetric_inner_diagonalFrame]
    simp
  have htf_tilde : (g.expRescale 0 h0).IsTorseForming V := by
    rw [g.expRescale_zero]
    exact hp.isTorseFormingWith.isTorseForming
  have hne : g.mgradient 0 0 ≠ -(f 0 * Real.exp (-2 * ρ 0)) • V 0 := by
    change g.mgradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) 0 ≠ _
    rw [g.mgradient_const 0 0]
    intro hcontra
    have hV0 : V 0 = 0 := by
      simp only [f, ρ, mul_zero, Real.exp_zero, mul_one, neg_smul, one_smul] at hcontra
      exact neg_eq_zero.mp hcontra.symm
    have hnorm := hρ 0
    rw [flat_apply, hV0, map_zero] at hnorm
    simp [ρ] at hnorm
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  exact ⟨g, f, ρ, θ, V, hdim, hp, hρ, htf_tilde, hne⟩

/-- **Sharpness of `2 ≤ Module.finrank ℝ E` in Theorem 2.1.** On `M = ℝ` with its standard flat
metric `g₀`, the nowhere-vanishing vector field `V(x) = e^x ∂_x` satisfies `g₀(V, V) = e^{2x}`
(`ρ(x) = x`) and is *proper* torse-forming with `f(x) = 2 e^x` and `θ_x = -dx` (since
`2 e^x u - dx(u) V_x = e^x dx(u) ∂_x = ∇_u V(x)` in dimension `1`, `f ≠ 0`, and `θ_x ≠ 0`
everywhere). With conformal factor `σ = 0`, `V` is already recurrent under `g₀.expRescale 0 _ = g₀`,
yet `grad_{g₀} 0 (0) = 0 ≠ -f(0) e^{-2·0} V(0)`. -/
theorem exists_isRecurrent_expRescale_real_mgradient_ne :
    let g₀ := (riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
    let V : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x :=
      fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (Real.exp x)
    let f : ℝ → ℝ := fun x ↦ 2 * Real.exp x
    let θ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ :=
      fun x ↦ -mvfderiv 𝓘(ℝ, ℝ) (ContinuousLinearMap.id ℝ ℝ) x
    let h0 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (0 : ℝ → ℝ) := contMDiff_const
    g₀.IsProperTorseFormingWith f θ V ∧
      (∀ x : ℝ, g₀.flat V x (V x) = Real.exp (2 * x)) ∧
      (g₀.expRescale 0 h0).IsRecurrent V ∧
      g₀.mgradient 0 0 ≠ -(f 0 * Real.exp (-2 * 0)) • V 0 := by
  let g₀ := (riemannianMetricVectorSpace ℝ).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  let V : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x :=
    fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (Real.exp x)
  let f : ℝ → ℝ := fun x ↦ 2 * Real.exp x
  let θ₀ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ :=
    fun x ↦ mvfderiv 𝓘(ℝ, ℝ) (ContinuousLinearMap.id ℝ ℝ) x
  let θ : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ := fun x ↦ -θ₀ x
  let h0 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (0 : ℝ → ℝ) := contMDiff_const
  have hrec0 : g₀.IsRecurrentWith θ₀ V := by
    simpa [g₀, V, θ₀, smul_eq_mul, mul_one] using
      isRecurrentWith_euclideanExp (F := ℝ) (1 : ℝ) (α := ContinuousLinearMap.id ℝ ℝ)
        (fun h ↦ by have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h; simp at h1)
  have hθ₀ : ∀ (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x),
      θ₀ x u = tangentSpaceCastModel 𝓘(ℝ, ℝ) x u := by
    intro x u
    have hcast : NormedSpace.fromTangentSpace (𝕜 := ℝ) x u = tangentSpaceCastModel 𝓘(ℝ, ℝ) x u :=
      rfl
    simp only [θ₀, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hcast, (ContinuousLinearMap.id ℝ ℝ).fderiv,
      ContinuousLinearMap.id_apply]
  have hθ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x (θ x)) := by
    have hneg : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
          (mvfderiv 𝓘(ℝ, ℝ) (-ContinuousLinearMap.id ℝ ℝ) x)) :=
      g₀.contMDiff_mvfderiv_section (-ContinuousLinearMap.id ℝ ℝ).contDiff.contMDiff
    refine hneg.congr fun x ↦ ?_
    congr 1
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hcast : NormedSpace.fromTangentSpace (𝕜 := ℝ) x u = tangentSpaceCastModel 𝓘(ℝ, ℝ) x u :=
      rfl
    simp only [θ, neg_apply, hθ₀ x u, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hcast, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.id_apply]
  have htf : g₀.IsTorseFormingWith f θ V := by
    rw [isTorseFormingWith_iff]
    refine ⟨hrec0.isTorseFormingWith.contMDiff,
      (contMDiff_const (c := (2 : ℝ))).mul Real.contDiff_exp.contMDiff, hθ_smooth, fun x u ↦ ?_⟩
    rw [hrec0.leviCivitaConnection_eq x u]
    simp only [θ, neg_apply, hθ₀ x u, f]
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
    simp only [map_add, map_smul, V, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
    ring
  have hf_ne : f ≠ 0 := fun h ↦ by
    have h0' := congrFun h 0
    simp [f] at h0'
  have hθ_ne : ∀ x ∈ (Set.univ : Set ℝ), θ x ≠ 0 := by
    intro x _ h0'
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ ↦
      L ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm 1)) h0'
    simp [θ, hθ₀] at h1
  have hp : g₀.IsProperTorseFormingWith f θ V :=
    (isProperTorseFormingWith_iff g₀ f θ V).mpr
      ⟨htf, hf_ne, Set.univ, isOpen_univ, dense_univ, hθ_ne⟩
  have hflat : ∀ x : ℝ, g₀.flat V x (V x) = Real.exp (2 * x) := by
    intro x
    rw [flat_apply, ofLE_inner]
    change inner ℝ (Real.exp x) (Real.exp x) = Real.exp (2 * x)
    rw [RCLike.inner_apply, conj_trivial, ← Real.exp_add, two_mul]
  have hrec : (g₀.expRescale 0 h0).IsRecurrent V := by
    rw [g₀.expRescale_zero, isRecurrent_iff]
    exact ⟨θ₀, hrec0⟩
  have hne : g₀.mgradient 0 0 ≠ -(f 0 * Real.exp (-2 * 0)) • V 0 := by
    change g₀.mgradient (fun _ : ℝ ↦ (0 : ℝ)) 0 ≠ _
    rw [g₀.mgradient_const 0 0]
    intro hcontra
    have h1 := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ) 0) hcontra
    simp only [f, map_zero, map_smul, V, ContinuousLinearEquiv.apply_symm_apply,
      Real.exp_zero, mul_zero, mul_one, smul_eq_mul] at h1
    norm_num at h1
  exact ⟨hp, hflat, hrec, hne⟩

end SharpnessAndNotes

end Papers.arxiv_2602_00112
