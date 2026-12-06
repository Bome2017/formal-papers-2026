module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın and Rafael López,
   "Generalization of the catenary in the Dual plane", arXiv:2603.02107 (v1),
   https://arxiv.org/abs/2603.02107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02107.DualPlaneCurves
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Potential $\alpha$-Energy, First Variations, and Euler–Lagrange Reductions in $\mathbb{D}^2$

Variational theory under standard Lean axioms for potential $\alpha$-catenaries in the
Euclidean and dual planes:

1. **Open half-plane & $\alpha$-energy**: `openHalfPlane`, `dualAlphaEnergy`, `realAlphaEnergy`,
   `dualAlphaEnergyPart`, and `dualAlphaEnergy_eq_dualNum`.
2. **Smooth variations & stationarity**: `IsSmoothRealVariationOn`,
   `IsSmoothAdmissibleVariationOn`, `IsRealAlphaCatenaryOn`, `IsDualAlphaCatenaryOn`,
   `IsDualCatenaryOn`, `hasDerivAt_dualAlphaEnergy_iff`, and
   `isDualAlphaCatenaryOn_iff_firstVariation_split`.
3. **Parametric calculus helpers**: mixed partial commutation on `Icc a b` and integral rules.
4. **Euclidean variational theory**: `hasDerivAt_realAlphaEnergy_variation`,
   `isRealAlphaCatenaryOn_iff_curvature`, conserved first integral & transversality dichotomy,
   graph ODEs (`isRealAlphaCatenaryOn_vec2_graph_iff`,
   `exists_first_integral_of_realAlphaCatenary_graph`), and non-constancy of $w$ for $\alpha \neq 0$
   (`const_snd_of_const_fst_realAlphaCatenary_dualGraphCurve`).
5. **Dual first variation & sufficiency**: `hasDerivAt_dualAlphaEnergy_variation` and
   `isDualAlphaCatenaryOn_of_curvature_eq`.

## Main declarations

- `openHalfPlane`, `dualAlphaEnergy`, `realAlphaEnergy`, `dualAlphaEnergyPart`,
  `dualAlphaEnergy_eq_dualNum`, `IsSmoothRealVariationOn`, `IsSmoothAdmissibleVariationOn`,
  `IsRealAlphaCatenaryOn`, `IsDualAlphaCatenaryOn`, `IsDualCatenaryOn`,
  `hasDerivAt_dualAlphaEnergy_iff`, `isDualAlphaCatenaryOn_iff_firstVariation_split`.
- `hasDerivAt_realAlphaEnergy_variation`, `isRealAlphaCatenaryOn_iff_curvature`,
  `isRealAlphaCatenaryOn_vec2_graph_iff`, `exists_first_integral_of_realAlphaCatenary_graph`,
  `const_snd_of_const_fst_realAlphaCatenary_dualGraphCurve`,
  `hasDerivAt_dualAlphaEnergy_variation`, `isDualAlphaCatenaryOn_of_curvature_eq`.

## Source correspondence

- `dualstationary.tex`: Section 1 (lines 91–109, Eq. (1),
  Definition 1.1), Section 2 (lines 134–179, 195, 205–216, Eqs. (3), (4), (5), (8), (9), (10)),
  and Section 3 (lines 397–401, Eq. (17), and the `⇐` direction of Theorem 3.2).

## Formalization Notes

None recorded in this module.
-/

public section

namespace Papers.arxiv_2603_02107

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval RealInnerProductSpace

private theorem top_add_one_le_infty : (∞ : ℕ∞ω) + 1 ≤ ∞ := le_rfl
private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### 1. Open Half-Plane and Potential $\alpha$-Energy Functional -/

/-- The open half-plane $\mathbb{R}^2_+(\vec{u}) = \{p \in \mathbb{R}^2 : \langle p, \vec{u}
\rangle > 0\}$. -/
def openHalfPlane (u : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < ⟪p, u⟫_ℝ}

theorem openHalfPlane_def (u : EuclideanSpace ℝ (Fin 2)) :
    openHalfPlane u = {p | 0 < ⟪p, u⟫_ℝ} := by rfl

@[simp, grind =] theorem mem_openHalfPlane_iff (u p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openHalfPlane u ↔ 0 < ⟪p, u⟫_ℝ := by rfl

theorem isOpen_openHalfPlane (u : EuclideanSpace ℝ (Fin 2)) : IsOpen (openHalfPlane u) :=
  isOpen_lt continuous_const (continuous_id.inner continuous_const)

theorem mem_openHalfPlane_vec2_zero_one (x y : ℝ) :
    vec2 x y ∈ openHalfPlane (vec2 0 1) ↔ 0 < y := by simp [mem_openHalfPlane_iff, inner_vec2]

/-- The dual potential $\alpha$-energy functional
$\mathcal{E}[\gamma] = \int_a^b \langle \mathbf{u}, \gamma(t) \rangle^\alpha |\gamma'(t)|\,dt$. -/
noncomputable def dualAlphaEnergy (u : DualPlane) (α a b : ℝ) (γ : ℝ → DualPlane) :
    DualNumber ℝ :=
  ∫ t in a..b, dualRpow (dualInner u (γ t)) α * dualNorm (derivWithin γ (Set.Icc a b) t)

theorem dualAlphaEnergy_def (u : DualPlane) (α a b : ℝ) (γ : ℝ → DualPlane) :
    dualAlphaEnergy u α a b γ =
      ∫ t in a..b, dualRpow (dualInner u (γ t)) α * dualNorm (derivWithin γ (Set.Icc a b) t) := by
  rfl

/-- The Euclidean potential $\alpha$-energy functional
$\mathcal{E}_0[\psi] = \int_a^b \langle \vec{u}, \psi(t) \rangle^\alpha |\psi'(t)|\,dt$. -/
noncomputable def realAlphaEnergy (u : EuclideanSpace ℝ (Fin 2)) (α a b : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in a..b, ⟪u, ψ t⟫_ℝ ^ α * ‖derivWithin ψ (Set.Icc a b) t‖

theorem realAlphaEnergy_def (u : EuclideanSpace ℝ (Fin 2)) (α a b : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    realAlphaEnergy u α a b ψ =
      ∫ t in a..b, ⟪u, ψ t⟫_ℝ ^ α * ‖derivWithin ψ (Set.Icc a b) t‖ := by rfl

/-- The dual energy component
$\mathcal{E}_1[\psi, \phi] = \alpha \int_a^b (\langle \vec{u}, \phi(t) \rangle +
\langle \vec{v}, \psi(t) \rangle) \langle \vec{u}, \psi(t) \rangle^{\alpha - 1} |\psi'(t)|\,dt$. -/
noncomputable def dualAlphaEnergyPart (u : DualPlane) (α a b : ℝ)
    (ψ ϕ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  α * ∫ t in a..b, (⟪realPart u, ϕ t⟫_ℝ + ⟪dualPart u, ψ t⟫_ℝ) *
    ⟪realPart u, ψ t⟫_ℝ ^ (α - 1) * ‖derivWithin ψ (Set.Icc a b) t‖

theorem dualAlphaEnergyPart_def (u : DualPlane) (α a b : ℝ)
    (ψ ϕ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    dualAlphaEnergyPart u α a b ψ ϕ = α * ∫ t in a..b,
      (⟪realPart u, ϕ t⟫_ℝ + ⟪dualPart u, ψ t⟫_ℝ) *
        ⟪realPart u, ψ t⟫_ℝ ^ (α - 1) * ‖derivWithin ψ (Set.Icc a b) t‖ := by rfl

@[simp, grind =] theorem dualAlphaEnergyPart_zero_alpha (u : DualPlane) (a b : ℝ)
    (ψ ϕ : ℝ → EuclideanSpace ℝ (Fin 2)) : dualAlphaEnergyPart u 0 a b ψ ϕ = 0 := by
  simp [dualAlphaEnergyPart_def]

private theorem dualNum_eq_inl_add_inr (a b : ℝ) :
    dualNum a b = TrivSqZeroExt.inlCLM ℝ ℝ a + TrivSqZeroExt.inrCLM ℝ ℝ b := by
  rw [dualNum_def]; rfl

private theorem dualNumber_mul_inv_cancel {z : DualNumber ℝ} (hz : z.fst ≠ 0) : z * z⁻¹ = 1 := by
  have h := dual_mul_inv_eq (a := z.fst) (b := z.snd) (c := z.fst) (d := z.snd) hz
  rw [dualNum_fst_snd, div_self hz, mul_comm z.snd z.fst, sub_self, zero_div] at h
  rw [h]; ext <;> simp

private theorem hasDerivAt_dualNum_iff {f₀ f₁ : ℝ → ℝ} {d₀ d₁ x : ℝ} :
    HasDerivAt (fun ρ ↦ dualNum (f₀ ρ) (f₁ ρ)) (dualNum d₀ d₁) x ↔
      HasDerivAt f₀ d₀ x ∧ HasDerivAt f₁ d₁ x := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  · simpa [Function.comp_def] using (TrivSqZeroExt.fstCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h
  · simpa [Function.comp_def] using (TrivSqZeroExt.sndCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h
  · simp_rw [dualNum_eq_inl_add_inr]
    exact ((TrivSqZeroExt.inlCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h₀).add
      ((TrivSqZeroExt.inrCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h₁)

private theorem continuousOn_dualInner {P : Type*} [TopologicalSpace P]
    {u w : P → DualPlane} {s : Set P} (hu : ContinuousOn u s) (hw : ContinuousOn w s) :
    ContinuousOn (fun p ↦ dualInner (u p) (w p)) s := by
  rw [show (fun p ↦ dualInner (u p) (w p)) = fun p ↦ u p 0 * w p 0 + u p 1 * w p 1 from
    (funext fun p ↦ by rw [dualInner_def, Fin.sum_univ_two])]
  exact ((continuousOn_pi.mp hu 0).mul (continuousOn_pi.mp hw 0)).add
    ((continuousOn_pi.mp hu 1).mul (continuousOn_pi.mp hw 1))

private theorem continuousOn_dualRpow_curve {g : ℝ → DualNumber ℝ} {s : Set ℝ}
    (hg : ContinuousOn g s) (hpos : ∀ t ∈ s, 0 < (g t).fst) (α : ℝ) :
    ContinuousOn (fun t ↦ dualRpow (g t) α) s := by
  rw [show (fun t ↦ dualRpow (g t) α) = fun t ↦ TrivSqZeroExt.inlCLM ℝ ℝ ((g t).fst ^ α) +
      TrivSqZeroExt.inrCLM ℝ ℝ (α * (g t).snd * (g t).fst ^ (α - 1)) from
    (funext fun t ↦ by rw [dualRpow_def, dualNum_eq_inl_add_inr])]
  have hfst := (TrivSqZeroExt.fstCLM ℝ ℝ).continuous.comp_continuousOn hg
  have hsnd := (TrivSqZeroExt.sndCLM ℝ ℝ).continuous.comp_continuousOn hg
  exact ((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.comp_continuousOn
    (hfst.rpow_const fun t ht ↦ Or.inl (hpos t ht).ne')).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).continuous.comp_continuousOn
      ((continuousOn_const.mul hsnd).mul (hfst.rpow_const fun t ht ↦ Or.inl (hpos t ht).ne')))

/-- Real/dual decomposition $\mathcal{E}[\gamma] = \mathcal{E}_0[\psi] +
\varepsilon\,\mathcal{E}_1[\psi, \phi]$ of the dual potential $\alpha$-energy along an admissible
curve $\gamma = \psi + \varepsilon \phi$ in $\mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$. -/
theorem dualAlphaEnergy_eq_dualNum {u : DualPlane} {α a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    (hpos : ∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u)) :
    dualAlphaEnergy u α a b γ =
      dualNum (realAlphaEnergy (realPart u) α a b (fun t ↦ realPart (γ t)))
        (dualAlphaEnergyPart u α a b (fun t ↦ realPart (γ t)) (fun t ↦ dualPart (γ t))) := by
  let ψ := fun t ↦ realPart (γ t); let ϕ := fun t ↦ dualPart (γ t)
  have hpos' : ∀ t ∈ Icc a b, 0 < (dualInner u (γ t)).fst := fun t ht ↦ by
    rw [fst_dualInner, real_inner_comm]; exact hpos t ht
  have hint : IntervalIntegrable
      (fun t ↦ dualRpow (dualInner u (γ t)) α * dualNorm (derivWithin γ (Icc a b) t)) volume a b :=
    (ContinuousOn.congr ((continuousOn_dualRpow_curve (continuousOn_dualInner continuousOn_const
      hγ.contDiffOn.continuousOn) hpos' α).mul
        ((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.comp_continuousOn
          (hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab).continuousOn))
      fun t ht ↦ by simp [hγ.dualNorm_derivWithin hab ht]).intervalIntegrable_of_Icc hab.le
  have hfst : (dualAlphaEnergy u α a b γ).fst = realAlphaEnergy (realPart u) α a b ψ := by
    have hc := (TrivSqZeroExt.fstCLM ℝ ℝ).intervalIntegral_comp_comm hint
    simp only [TrivSqZeroExt.fstCLM_apply] at hc
    rw [dualAlphaEnergy_def, ← hc, realAlphaEnergy_def]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht
      simp [hγ.dualNorm_derivWithin hab (Ioc_subset_Icc_self ht), fst_dualInner, ψ])
  have hsnd : (dualAlphaEnergy u α a b γ).snd = dualAlphaEnergyPart u α a b ψ ϕ := by
    have hc := (TrivSqZeroExt.sndCLM ℝ ℝ).intervalIntegral_comp_comm hint
    simp only [TrivSqZeroExt.sndCLM_apply] at hc
    rw [dualAlphaEnergy_def, ← hc, dualAlphaEnergyPart_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le hab.le] at ht
    simp only [DualNumber.snd_mul, fst_dualRpow, snd_dualRpow, fst_dualInner, snd_dualInner,
      hγ.dualNorm_derivWithin hab (Ioc_subset_Icc_self ht), TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, mul_zero, ψ, ϕ]; ring
  rw [← hfst, ← hsnd, dualNum_fst_snd]

/-! ### 2. Smooth Fixed-Endpoint Variations and First-Variation Splitting -/

/-- A smooth fixed-endpoint variation $\Psi : (-\delta, \delta) \times [a, b] \to \mathbb{R}^2$
of a regular Euclidean curve $\psi : [a, b] \to \mathbb{R}^2$. -/
def IsSmoothRealVariationOn (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2))
    (Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ t ∈ Set.Icc a b, Ψ 0 t = ψ t) ∧
    ∃ δ > 0, ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) ∧
      ∀ ρ ∈ Set.Ioo (-δ) δ, Ψ ρ a = ψ a ∧ Ψ ρ b = ψ b ∧ IsRealRegularCurveOn a b (Ψ ρ)

theorem isSmoothRealVariationOn_iff (a b : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2))
    (Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSmoothRealVariationOn a b ψ Ψ ↔
      (∀ t ∈ Set.Icc a b, Ψ 0 t = ψ t) ∧
        ∃ δ > 0, ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) ∧
          ∀ ρ ∈ Set.Ioo (-δ) δ, Ψ ρ a = ψ a ∧ Ψ ρ b = ψ b ∧ IsRealRegularCurveOn a b (Ψ ρ) :=
  Iff.rfl

/-- A smooth fixed-endpoint admissible variation $\Gamma : (-\delta, \delta) \times [a, b] \to
\mathbb{D}^2$ of $\gamma : [a, b] \to \mathbb{D}^2$. -/
def IsSmoothAdmissibleVariationOn (a b : ℝ) (γ : ℝ → DualPlane) (Γ : ℝ → ℝ → DualPlane) : Prop :=
  (∀ t ∈ Set.Icc a b, Γ 0 t = γ t) ∧
    ∃ δ > 0, ContDiffOn ℝ ∞ (Function.uncurry Γ) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) ∧
      ∀ ρ ∈ Set.Ioo (-δ) δ, Γ ρ a = γ a ∧ Γ ρ b = γ b ∧ IsAdmissibleCurveOn a b (Γ ρ)

theorem isSmoothAdmissibleVariationOn_iff (a b : ℝ) (γ : ℝ → DualPlane)
    (Γ : ℝ → ℝ → DualPlane) :
    IsSmoothAdmissibleVariationOn a b γ Γ ↔
      (∀ t ∈ Set.Icc a b, Γ 0 t = γ t) ∧
        ∃ δ > 0, ContDiffOn ℝ ∞ (Function.uncurry Γ) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) ∧
          ∀ ρ ∈ Set.Ioo (-δ) δ, Γ ρ a = γ a ∧ Γ ρ b = γ b ∧ IsAdmissibleCurveOn a b (Γ ρ) :=
  Iff.rfl

/-- The Euclidean real part of a smooth admissible variation is a smooth real variation of the real
part of the base curve. -/
theorem IsSmoothAdmissibleVariationOn.isSmoothRealVariationOn_realPart {a b : ℝ}
    {γ : ℝ → DualPlane} {Γ : ℝ → ℝ → DualPlane}
    (hΓ : IsSmoothAdmissibleVariationOn a b γ Γ) :
    IsSmoothRealVariationOn a b (fun t ↦ realPart (γ t)) (fun ρ t ↦ realPart (Γ ρ t)) := by
  rcases hΓ with ⟨h0, δ, hδ, hsmooth, hprop⟩
  refine ⟨fun t ht ↦ congrArg realPart (h0 t ht), δ, hδ,
    ((realPartCLM 2).contDiff.comp_contDiffOn hsmooth).congr
      (fun ⟨_, _⟩ _ ↦ by simp [realPartCLM_apply]), fun ρ hρ ↦ ?_⟩
  rcases hprop ρ hρ with ⟨ha, hb, hadm⟩
  exact ⟨congrArg realPart ha, congrArg realPart hb, hadm.isRealRegularCurveOn_realPart⟩

private theorem exists_mem_openHalfPlane_of_contDiffOn {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {u₀ : EuclideanSpace ℝ (Fin 2)} {ψ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} (h0 : ∀ t ∈ Icc a b, Ψ 0 t = ψ t)
    (hsmooth : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Ioo (-δ) δ ×ˢ Icc a b))
    (hpos : ∀ t ∈ Icc a b, ψ t ∈ openHalfPlane u₀) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ ρ ∈ Ioo (-δ') δ', ∀ t ∈ Icc a b, Ψ ρ t ∈ openHalfPlane u₀ := by
  let f : ℝ × ℝ → ℝ := fun p ↦ ⟪Ψ p.1 p.2, u₀⟫_ℝ
  have hf_cont : ContinuousOn f (Ioo (-δ) δ ×ˢ Icc a b) :=
    hsmooth.continuousOn.inner continuousOn_const
  let K : Set (ℝ × ℝ) := Icc (-(δ / 2)) (δ / 2) ×ˢ Icc a b
  have hK_sub : K ⊆ Ioo (-δ) δ ×ˢ Icc a b :=
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) Subset.rfl
  have hf0_cont : ContinuousOn (fun t ↦ f (0, t)) (Icc a b) :=
    (hf_cont.mono hK_sub).comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨⟨by linarith, by linarith⟩, ht⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hf0_cont
  have hf_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hf_cont.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at hf_unif
  obtain ⟨η, hη, hdist⟩ := hf_unif (f (0, t₀)) (by simpa [f, h0 t₀ ht₀] using hpos t₀ ht₀)
  refine ⟨min (δ / 2) η, lt_min (by linarith) hη, (min_le_left _ _).trans (by linarith), ?_⟩
  intro ρ hρ t ht
  have hpt : dist (ρ, t) (0, t) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hρ.1,
      lt_of_lt_of_le hρ.2 (min_le_right _ _)⟩
  have hdiff := hdist (ρ, t) ⟨⟨le_trans (neg_le_neg (min_le_left _ _)) hρ.1.le,
    le_trans hρ.2.le (min_le_left _ _)⟩, ht⟩ (0, t) ⟨⟨by linarith, by linarith⟩, ht⟩ hpt
  rw [Real.dist_eq, abs_lt] at hdiff; have hft : f (0, t₀) ≤ f (0, t) := hmin ht
  exact show 0 < f (ρ, t) by linarith

/-- A smooth real variation of a curve in $\mathbb{R}^2_+(\vec{u}_0)$ remains in
$\mathbb{R}^2_+(\vec{u}_0)$ on $[a, b]$ for all sufficiently small parameters $|\rho| < \delta'$. -/
theorem IsSmoothRealVariationOn.exists_mem_openHalfPlane {a b : ℝ} (hab : a < b)
    {u₀ : EuclideanSpace ℝ (Fin 2)} {ψ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} (hΨ : IsSmoothRealVariationOn a b ψ Ψ)
    (hpos : ∀ t ∈ Set.Icc a b, ψ t ∈ openHalfPlane u₀) :
    ∃ δ' > 0, ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Set.Ioo (-δ') δ' ×ˢ Set.Icc a b) ∧
      (∀ ρ ∈ Set.Ioo (-δ') δ', Ψ ρ a = ψ a ∧ Ψ ρ b = ψ b ∧ IsRealRegularCurveOn a b (Ψ ρ)) ∧
      ∀ ρ ∈ Set.Ioo (-δ') δ', ∀ t ∈ Set.Icc a b, Ψ ρ t ∈ openHalfPlane u₀ := by
  obtain ⟨δ, hδ, hsm, hpr⟩ := hΨ.2
  obtain ⟨δ', hδ', hle, hmem⟩ := exists_mem_openHalfPlane_of_contDiffOn hab hδ hΨ.1 hsm hpos
  exact ⟨δ', hδ', hsm.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg hle) hle) Subset.rfl),
    fun ρ hρ ↦ hpr ρ (Ioo_subset_Ioo (neg_le_neg hle) hle hρ), hmem⟩

/-- A smooth admissible variation of a dual curve whose real part lies in
$\mathbb{R}^2_+(\vec{u}_0)$ keeps its real part in $\mathbb{R}^2_+(\vec{u}_0)$ for small
$|\rho| < \delta'$. -/
theorem IsSmoothAdmissibleVariationOn.exists_mem_openHalfPlane {a b : ℝ} (hab : a < b)
    {u₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → DualPlane} {Γ : ℝ → ℝ → DualPlane}
    (hΓ : IsSmoothAdmissibleVariationOn a b γ Γ)
    (hpos : ∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane u₀) :
    ∃ δ' > 0, ContDiffOn ℝ ∞ (Function.uncurry Γ) (Set.Ioo (-δ') δ' ×ˢ Set.Icc a b) ∧
      (∀ ρ ∈ Set.Ioo (-δ') δ', Γ ρ a = γ a ∧ Γ ρ b = γ b ∧ IsAdmissibleCurveOn a b (Γ ρ)) ∧
      ∀ ρ ∈ Set.Ioo (-δ') δ', ∀ t ∈ Set.Icc a b, realPart (Γ ρ t) ∈ openHalfPlane u₀ := by
  obtain ⟨δ, hδ, hsm, hpr⟩ := hΓ.2
  obtain ⟨δ', hδ', hle, hmem⟩ := exists_mem_openHalfPlane_of_contDiffOn hab hδ
    (Ψ := fun ρ t ↦ realPart (Γ ρ t)) (fun t ht ↦ congrArg realPart (hΓ.1 t ht))
    (((realPartCLM 2).contDiff.comp_contDiffOn hsm).congr
      (fun ⟨_, _⟩ _ ↦ by simp [realPartCLM_apply])) hpos
  exact ⟨δ', hδ', hsm.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg hle) hle) Subset.rfl),
    fun ρ hρ ↦ hpr ρ (Ioo_subset_Ioo (neg_le_neg hle) hle hρ), hmem⟩

/-- A regular Euclidean curve $\psi : [a, b] \to \mathbb{R}^2_+(\vec{u})$ is a real
$\alpha$-catenary if it is a stationary point of $\mathcal{E}_0$ under all smooth fixed-endpoint
variations. -/
def IsRealAlphaCatenaryOn (u : EuclideanSpace ℝ (Fin 2)) (α a b : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsRealRegularCurveOn a b ψ ∧ (∀ t ∈ Set.Icc a b, ψ t ∈ openHalfPlane u) ∧
    ∀ Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      IsSmoothRealVariationOn a b ψ Ψ → HasDerivAt (fun ρ ↦ realAlphaEnergy u α a b (Ψ ρ)) 0 0

theorem isRealAlphaCatenaryOn_iff (u : EuclideanSpace ℝ (Fin 2)) (α a b : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) : IsRealAlphaCatenaryOn u α a b ψ ↔
      IsRealRegularCurveOn a b ψ ∧ (∀ t ∈ Set.Icc a b, ψ t ∈ openHalfPlane u) ∧
        ∀ Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2), IsSmoothRealVariationOn a b ψ Ψ →
          HasDerivAt (fun ρ ↦ realAlphaEnergy u α a b (Ψ ρ)) 0 0 := by rfl

/-- An admissible dual curve $\gamma : [a, b] \to \mathbb{D}^2$ with real part in
$\mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$ is a dual $\alpha$-catenary if it is a stationary point
of $\mathcal{E}$ under all smooth fixed-endpoint admissible variations. -/
def IsDualAlphaCatenaryOn (u : DualPlane) (α a b : ℝ) (γ : ℝ → DualPlane) : Prop :=
  IsAdmissibleCurveOn a b γ ∧ (∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u)) ∧
    ∀ Γ : ℝ → ℝ → DualPlane,
      IsSmoothAdmissibleVariationOn a b γ Γ → HasDerivAt (fun ρ ↦ dualAlphaEnergy u α a b (Γ ρ)) 0 0

theorem isDualAlphaCatenaryOn_iff (u : DualPlane) (α a b : ℝ) (γ : ℝ → DualPlane) :
    IsDualAlphaCatenaryOn u α a b γ ↔ IsAdmissibleCurveOn a b γ ∧
      (∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u)) ∧
      ∀ Γ : ℝ → ℝ → DualPlane, IsSmoothAdmissibleVariationOn a b γ Γ →
        HasDerivAt (fun ρ ↦ dualAlphaEnergy u α a b (Γ ρ)) 0 0 := by rfl

/-- A dual catenary ($\alpha = 1$) on $[a, b]$ in direction $\mathbf{u}$. -/
def IsDualCatenaryOn (u : DualPlane) (a b : ℝ) (γ : ℝ → DualPlane) : Prop :=
  IsDualAlphaCatenaryOn u 1 a b γ

theorem isDualCatenaryOn_iff (u : DualPlane) (a b : ℝ) (γ : ℝ → DualPlane) :
    IsDualCatenaryOn u a b γ ↔ IsDualAlphaCatenaryOn u 1 a b γ := by rfl

/-- Splitting of the first variation $\mathcal{E}'[\gamma] = \mathcal{E}_0'[\psi] +
\varepsilon\,\mathcal{E}_1'[\psi, \phi]$ along a smooth admissible variation. -/
theorem hasDerivAt_dualAlphaEnergy_iff {u : DualPlane} {α a b d₀ d₁ : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hpos : ∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u))
    {Γ : ℝ → ℝ → DualPlane} (hΓ : IsSmoothAdmissibleVariationOn a b γ Γ) :
    HasDerivAt (fun ρ ↦ dualAlphaEnergy u α a b (Γ ρ)) (dualNum d₀ d₁) 0 ↔
      HasDerivAt (fun ρ ↦ realAlphaEnergy (realPart u) α a b (fun t ↦ realPart (Γ ρ t))) d₀ 0 ∧
        HasDerivAt (fun ρ ↦ dualAlphaEnergyPart u α a b
          (fun t ↦ realPart (Γ ρ t)) (fun t ↦ dualPart (Γ ρ t))) d₁ 0 := by
  obtain ⟨δ', hδ', _, hprop, hmem⟩ := hΓ.exists_mem_openHalfPlane hab hpos
  have heq : (fun ρ ↦ dualAlphaEnergy u α a b (Γ ρ)) =ᶠ[nhds 0]
      fun ρ ↦ dualNum (realAlphaEnergy (realPart u) α a b (fun t ↦ realPart (Γ ρ t)))
        (dualAlphaEnergyPart u α a b (fun t ↦ realPart (Γ ρ t)) (fun t ↦ dualPart (Γ ρ t))) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ') hδ') fun ρ hρ ↦
      dualAlphaEnergy_eq_dualNum hab (hprop ρ hρ).2.2 (hmem ρ hρ)
  rw [Filter.EventuallyEq.hasDerivAt_iff heq, hasDerivAt_dualNum_iff]

/-- First-variation splitting equivalence for dual $\alpha$-catenaries: $\gamma$ is a dual
$\alpha$-catenary iff both $\mathcal{E}_0'[\psi] = 0$ and $\mathcal{E}_1'[\psi, \phi] = 0$
along every smooth fixed-endpoint admissible variation. -/
theorem isDualAlphaCatenaryOn_iff_firstVariation_split {u : DualPlane} {α a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} :
    IsDualAlphaCatenaryOn u α a b γ ↔
      IsAdmissibleCurveOn a b γ ∧
        (∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u)) ∧
        ∀ Γ : ℝ → ℝ → DualPlane, IsSmoothAdmissibleVariationOn a b γ Γ →
          HasDerivAt (fun ρ ↦ realAlphaEnergy (realPart u) α a b
            (fun t ↦ realPart (Γ ρ t))) 0 0 ∧
          HasDerivAt (fun ρ ↦ dualAlphaEnergyPart u α a b
            (fun t ↦ realPart (Γ ρ t)) (fun t ↦ dualPart (Γ ρ t))) 0 0 := by
  have hzero : (0 : DualNumber ℝ) = dualNum 0 0 := by ext <;> simp
  refine ⟨fun ⟨hγ, hpos, hstat⟩ ↦ ⟨hγ, hpos, fun Γ hΓ ↦ ?_⟩,
    fun ⟨hγ, hpos, hstat⟩ ↦ ⟨hγ, hpos, fun Γ hΓ ↦ ?_⟩⟩
  · have h := hstat Γ hΓ; rwa [hzero, hasDerivAt_dualAlphaEnergy_iff hab hpos hΓ] at h
  · rw [hzero, hasDerivAt_dualAlphaEnergy_iff hab hpos hΓ]; exact hstat Γ hΓ

/-- Sufficient condition for a dual $\alpha$-catenary from real stationarity and vanishing dual
component variation. -/
theorem isDualAlphaCatenaryOn_of_isRealAlphaCatenaryOn {u : DualPlane} {α a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    (hψ : IsRealAlphaCatenaryOn (realPart u) α a b (fun t ↦ realPart (γ t)))
    (hE₁ : ∀ Γ : ℝ → ℝ → DualPlane, IsSmoothAdmissibleVariationOn a b γ Γ →
      HasDerivAt (fun ρ ↦ dualAlphaEnergyPart u α a b
        (fun t ↦ realPart (Γ ρ t)) (fun t ↦ dualPart (Γ ρ t))) 0 0) :
    IsDualAlphaCatenaryOn u α a b γ := by
  rw [isDualAlphaCatenaryOn_iff_firstVariation_split hab]
  exact ⟨hγ, hψ.2.1, fun Γ hΓ ↦ ⟨hψ.2.2 _ hΓ.isSmoothRealVariationOn_realPart, hE₁ Γ hΓ⟩⟩

/-! ### 3. Parametric Differentiation, Mixed-Partial Commutation, and Calculus Helpers -/

section ParametricHelpers

private theorem is_const_on_Icc_of_derivWithin_eq_zero {a b : ℝ} (f : ℝ → ℝ)
    (hdiff : DifferentiableOn ℝ f (Icc a b))
    (hzero : ∀ s ∈ Icc a b, derivWithin f (Icc a b) s = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) : f t₁ = f t₂ := by
  refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff (fun s hs ↦ ?_) ht₁ ht₂
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hf : fderivWithin ℝ f (Icc a b) s 1 = derivWithin f (Icc a b) s := rfl
  simp only [zero_apply]; rw [show v = v • (1 : ℝ) by simp, map_smul, hf, hzero s hs, smul_zero]

private theorem deriv_const_on_Ioo_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E} {c : E} (hc : ∀ ρ ∈ Ioo (-δ) δ, f ρ = c) : deriv f 0 = 0 := by
  have heq : f =ᶠ[nhds 0] fun _ ↦ c :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩) hc
  rw [heq.deriv_eq]; simp

private theorem hasDerivWithinAt_param_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ : ℝ} {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b))
    {ρ t : ℝ} (hρ : ρ ∈ Ioo (-δ) δ) (ht : t ∈ Icc a b) : HasDerivWithinAt (F ρ)
      (fderivWithin ℝ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b) (ρ, t) (0, 1)) (Icc a b) t :=
  ((hF (ρ, t) ⟨hρ, ht⟩).differentiableWithinAt
    infty_ne_zero).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t (Icc a b) ρ).prodMk (hasDerivWithinAt_id t (Icc a b)))
    (by intro _ hs; exact ⟨hρ, hs⟩)

private theorem hasDerivAt_param_rho {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ : ℝ} {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b))
    {ρ t : ℝ} (hρ : ρ ∈ Ioo (-δ) δ) (ht : t ∈ Icc a b) : HasDerivAt (fun r ↦ F r t)
      (fderivWithin ℝ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b) (ρ, t) (1, 0)) ρ := by
  have h := (((hF (ρ, t) ⟨hρ, ht⟩).differentiableWithinAt
    infty_ne_zero).hasFDerivWithinAt.comp_hasDerivWithinAt ρ
    ((hasDerivWithinAt_id ρ (Ioo (-δ) δ)).prodMk (hasDerivWithinAt_const ρ (Ioo (-δ) δ) t))
    (by intro _ hr; exact ⟨hr, ht⟩)).hasDerivAt (isOpen_Ioo.mem_nhds hρ)
  simpa [Function.comp_def] using h

private theorem hasDerivAt_param_rho_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun r ↦ F r t) (deriv (fun r ↦ F r t) 0) 0 :=
  let hd := hasDerivAt_param_rho hF ⟨neg_lt_zero.mpr hδ, hδ⟩ ht; hd.congr_deriv hd.deriv.symm

private theorem contDiffOn_derivWithin_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ : ℝ} (hab : a < b) {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ derivWithin (F p.1) (Icc a b) p.2) (Ioo (-δ) δ ×ˢ Icc a b) :=
  ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
    (hF.fderivWithin (isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab))
      top_add_one_le_infty)).congr fun p hp ↦
    (hasDerivWithinAt_param_t hF hp.1 hp.2).derivWithin (uniqueDiffOn_Icc hab p.2 hp.2)

private theorem contDiffOn_deriv_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun t ↦ deriv (fun ρ ↦ F ρ t) 0) (Icc a b) :=
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  (((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn
    (hF.fderivWithin (isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab))
      top_add_one_le_infty)).comp ((contDiffOn_const (c := (0 : ℝ))).prodMk contDiffOn_id)
    fun _ ht ↦ ⟨h0, ht⟩).congr fun _ ht ↦ (hasDerivAt_param_rho hF h0 ht).deriv

private theorem deriv_derivWithin_eq_derivWithin_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    deriv (fun ρ ↦ derivWithin (F ρ) (Icc a b) t) 0 =
      derivWithin (fun s ↦ deriv (fun ρ ↦ F ρ s) 0) (Icc a b) t := by
  let S := Ioo (-δ) δ ×ˢ Icc a b
  have hS : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  let DF := fderivWithin ℝ (Function.uncurry F) S
  have hDDF : HasFDerivWithinAt DF (fderivWithin ℝ DF S (0, t)) S (0, t) :=
    (((hF.fderivWithin hS top_add_one_le_infty) (0, t) ⟨h0, ht⟩).differentiableWithinAt
      infty_ne_zero).hasFDerivWithinAt
  have hLHS : deriv (fun ρ ↦ derivWithin (F ρ) (Icc a b) t) 0 =
      fderivWithin ℝ DF S (0, t) (1, 0) (0, 1) := by
    have hd := ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasFDerivWithinAt
      (0, t) hDDF |>.comp_hasDerivWithinAt 0 ((hasDerivWithinAt_id 0 (Ioo (-δ) δ)).prodMk
      (hasDerivWithinAt_const 0 (Ioo (-δ) δ) t)) (by intro _ hr; exact ⟨hr, ht⟩)).hasDerivAt
      (isOpen_Ioo.mem_nhds h0)
    exact (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0) fun ρ hρ ↦
      (hasDerivWithinAt_param_t hF hρ ht).derivWithin (uniqueDiffOn_Icc hab t ht))).deriv
  have hRHS : derivWithin (fun s ↦ deriv (fun ρ ↦ F ρ s) 0) (Icc a b) t =
      fderivWithin ℝ DF S (0, t) (0, 1) (1, 0) := by
    have hd := (ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasFDerivWithinAt
      (0, t) hDDF |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).prodMk
      (hasDerivWithinAt_id t (Icc a b))) (by intro _ hs; exact ⟨h0, hs⟩)
    have heq : EqOn (fun s ↦ deriv (fun ρ ↦ F ρ s) 0) (fun s ↦ DF (0, s) (1, 0)) (Icc a b) :=
      fun s hs ↦ (hasDerivAt_param_rho hF h0 hs).deriv
    rw [derivWithin_congr heq (heq ht)]; exact hd.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hcl : ((0 : ℝ), t) ∈ closure (interior S) := by
    rw [interior_prod_eq, isOpen_Ioo.interior_eq, interior_Icc, closure_prod_eq,
      closure_Ioo (by linarith : -δ ≠ δ), closure_Ioo hab.ne]; exact ⟨⟨by linarith, hδ.le⟩, ht⟩
  have hsymm := (hF (0, t) ⟨h0, ht⟩).isSymmSndFDerivWithinAt (by simp) hS hcl ⟨h0, ht⟩ (1, 0) (0, 1)
  dsimp only [S, DF] at hLHS hRHS; rw [hLHS, hRHS]; exact hsymm

private theorem hasDerivAt_param_derivWithin_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioo (-δ) δ ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun ρ ↦ derivWithin (F ρ) (Icc a b) t)
      (derivWithin (fun s ↦ deriv (fun ρ ↦ F ρ s) 0) (Icc a b) t) 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hd := (((contDiffOn_derivWithin_param hab hF (0, t) ⟨h0, ht⟩).differentiableWithinAt
    infty_ne_zero).hasFDerivWithinAt.comp_hasDerivWithinAt 0
    ((hasDerivWithinAt_id (0 : ℝ) (Ioo (-δ) δ)).prodMk
      (hasDerivWithinAt_const (0 : ℝ) (Ioo (-δ) δ) t))
    (by intro _ hr; exact ⟨hr, ht⟩)).hasDerivAt (isOpen_Ioo.mem_nhds h0)
  rw [← deriv_derivWithin_eq_derivWithin_deriv hab hδ hF ht]; exact hd.congr_deriv hd.deriv.symm

private theorem hasDerivAt_integral_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {g : ℝ → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioo (-δ) δ ×ˢ Icc a b)) :
    HasDerivAt (fun ρ ↦ ∫ t in a..b, g ρ t) (∫ t in a..b, deriv (fun ρ ↦ g ρ t) 0) 0 := by
  let S := Ioo (-δ) δ ×ˢ Icc a b
  have hS : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds h0) (uIcc_of_le hab.le ▸ hg.of_le (by simp))
  have hint_deriv : IntervalIntegrable (fun t ↦ fderiv ℝ (fun ρ ↦ g ρ t) 0) volume a b := by
    let inlL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
    have hcomp_cont : ContinuousOn
        (fun t ↦ (fderivWithin ℝ (Function.uncurry g) S (0, t)).comp inlL) (Icc a b) :=
      ((hg.fderivWithin hS top_add_one_le_infty).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨h0, ht⟩).clm_comp
        continuousOn_const
    refine (hcomp_cont.congr fun t ht ↦ ?_).intervalIntegrable_of_Icc hab.le
    have hFd := ((hg (0, t) ⟨h0, ht⟩).differentiableWithinAt infty_ne_zero).hasFDerivWithinAt
    have hpath : HasFDerivWithinAt (fun ρ ↦ (ρ, t)) inlL (Ioo (-δ) δ) 0 :=
      (hasFDerivWithinAt_id (0 : ℝ) (Ioo (-δ) δ)).prodMk
        (hasFDerivWithinAt_const t (0 : ℝ) (Ioo (-δ) δ))
    have hf := ((hFd.comp 0 hpath (by intro _ hr; exact ⟨hr, ht⟩)).hasFDerivAt
      (isOpen_Ioo.mem_nhds h0)).fderiv
    simpa [Function.comp_def] using hf
  have happly := ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).intervalIntegral_comp_comm
    hint_deriv).symm
  have hd_eq : (∫ t in a..b, (ContinuousLinearMap.apply ℝ E (1 : ℝ))
      (fderiv ℝ (fun ρ ↦ g ρ t) 0)) = ∫ t in a..b, deriv (fun ρ ↦ g ρ t) 0 :=
    intervalIntegral.integral_congr fun _ _ ↦ rfl
  have hfd_d : HasDerivAt (fun ρ ↦ ∫ t in a..b, g ρ t)
      ((ContinuousLinearMap.apply ℝ E (1 : ℝ)) (∫ t in a..b, fderiv ℝ (fun ρ ↦ g ρ t) 0)) 0 :=
    hfd.hasDerivAt
  rw [happly, hd_eq] at hfd_d; exact hfd_d

private theorem contDiffOn_inner_rpow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : EuclideanSpace ℝ (Fin 2)} {f : P → EuclideanSpace ℝ (Fin 2)} {s : Set P}
    (hf : ContDiffOn ℝ ∞ f s) (hpos : ∀ p ∈ s, 0 < ⟪u, f p⟫_ℝ) (α : ℝ) :
    ContDiffOn ℝ ∞ (fun p ↦ ⟪u, f p⟫_ℝ ^ α) s := fun p hp ↦ by
  change ContDiffWithinAt ℝ ∞ ((fun x : ℝ ↦ x ^ α) ∘ fun q ↦ ⟪u, f q⟫_ℝ) s p
  exact (Real.contDiffAt_rpow_const_of_ne (hpos p hp).ne').comp_contDiffWithinAt p
    ((contDiffOn_const.inner ℝ hf) p hp)

private theorem contDiffOn_dualInner {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u w : P → DualPlane} {s : Set P} (hu : ContDiffOn ℝ ∞ u s) (hw : ContDiffOn ℝ ∞ w s) :
    ContDiffOn ℝ ∞ (fun p ↦ dualInner (u p) (w p)) s := by
  rw [show (fun p ↦ dualInner (u p) (w p)) = fun p ↦ ∑ i : Fin 2, u p i * w p i from
    funext fun p ↦ dualInner_def (u p) (w p)]
  exact ContDiffOn.sum fun i _ ↦ (contDiffOn_pi.mp hu i).mul (contDiffOn_pi.mp hw i)

private theorem contDiffOn_dualRpow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → DualNumber ℝ} {s : Set P} (hg : ContDiffOn ℝ ∞ g s)
    (hpos : ∀ p ∈ s, 0 < (g p).fst) (α : ℝ) : ContDiffOn ℝ ∞ (fun p ↦ dualRpow (g p) α) s := by
  rw [show (fun p ↦ dualRpow (g p) α) = fun p ↦ TrivSqZeroExt.inlCLM ℝ ℝ ((g p).fst ^ α) +
      TrivSqZeroExt.inrCLM ℝ ℝ (α * (g p).snd * (g p).fst ^ (α - 1)) from
    (funext fun p ↦ by rw [dualRpow_def, dualNum_eq_inl_add_inr])]
  have hfst := (TrivSqZeroExt.fstCLM ℝ ℝ).contDiff.comp_contDiffOn hg
  have hsnd := (TrivSqZeroExt.sndCLM ℝ ℝ).contDiff.comp_contDiffOn hg
  have hp1 : ContDiffOn ℝ ∞ (fun p ↦ (g p).fst ^ α) s := fun p hp ↦ by
    change ContDiffWithinAt ℝ ∞ ((fun x : ℝ ↦ x ^ α) ∘ fun q ↦ (g q).fst) s p
    exact (Real.contDiffAt_rpow_const_of_ne (hpos p hp).ne').comp_contDiffWithinAt p (hfst p hp)
  have hp2 : ContDiffOn ℝ ∞ (fun p ↦ (g p).fst ^ (α - 1)) s := fun p hp ↦ by
    change ContDiffWithinAt ℝ ∞ ((fun x : ℝ ↦ x ^ (α - 1)) ∘ fun q ↦ (g q).fst) s p
    exact (Real.contDiffAt_rpow_const_of_ne (hpos p hp).ne').comp_contDiffWithinAt p (hfst p hp)
  exact ((TrivSqZeroExt.inlCLM ℝ ℝ).contDiff.comp_contDiffOn hp1).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).contDiff.comp_contDiffOn ((contDiffOn_const.mul hsnd).mul hp2))

private theorem hasDerivWithinAt_dualInner {u w : ℝ → DualPlane} {u' w' : DualPlane}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun r ↦ dualInner (u r) (w r))
      (dualInner u' (w t) + dualInner (u t) w') s t := by
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivWithinAt_pi.mp hu i).mul (hasDerivWithinAt_pi.mp hw i)
  change HasDerivWithinAt (fun r ↦ ∑ i : Fin 2, u r i * w r i) _ s t at hsum
  rw [show (fun r ↦ ∑ i : Fin 2, u r i * w r i) = fun r ↦ dualInner (u r) (w r) from
    funext fun r ↦ (dualInner_def (u r) (w r)).symm] at hsum
  exact hsum.congr_deriv (by rw [Finset.sum_add_distrib, ← dualInner_def, ← dualInner_def])

private theorem hasDerivAt_dualInner {u w : ℝ → DualPlane} {u' w' : DualPlane} {t : ℝ}
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun r ↦ dualInner (u r) (w r)) (dualInner u' (w t) + dualInner (u t) w') t := by
  rw [← hasDerivWithinAt_univ] at hu hw ⊢; exact hasDerivWithinAt_dualInner hu hw

private theorem hasDerivWithinAt_dualSmul {z : ℝ → DualNumber ℝ} {w : ℝ → DualPlane}
    {z' : DualNumber ℝ} {w' : DualPlane} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' s t) (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun r ↦ z r • w r) (z' • w t + z t • w') s t :=
  hasDerivWithinAt_pi.mpr fun i ↦ (hz.mul (hasDerivWithinAt_pi.mp hw i)).congr_deriv (by simp)

end ParametricHelpers

/-! ### 4. Coordinate-Free Real First Variation, Curvature Characterization, and Graph ODEs -/

/-- **Coordinate-free real first variation formula**: along a smooth fixed-endpoint variation
$\Psi$ of a regular curve $\psi : [a, b] \to \mathbb{R}^2_+(\vec{u})$,
$$\left.\frac{d}{d\rho}\right|_{\rho=0}\mathcal{E}_0[\Psi_\rho] =
\int_a^b |\psi'(t)| \langle \vec{u}, \psi(t) \rangle^\alpha \left(
\alpha \frac{\langle N_\psi(t), \vec{u} \rangle}{\langle \psi(t), \vec{u} \rangle}
- \kappa_\psi(t)\right) \langle N_\psi(t), \eta(t) \rangle\,dt.$$ -/
theorem hasDerivAt_realAlphaEnergy_variation {u : EuclideanSpace ℝ (Fin 2)} {α a b : ℝ}
    (hab : a < b) (_hu : ‖u‖ = 1) {ψ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hψ : IsRealRegularCurveOn a b ψ)
    (hpos : ∀ t ∈ Set.Icc a b, ψ t ∈ openHalfPlane u)
    {Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} (hΨ : IsSmoothRealVariationOn a b ψ Ψ) :
    HasDerivAt (fun ρ ↦ realAlphaEnergy u α a b (Ψ ρ))
      (∫ t in a..b, ‖derivWithin ψ (Set.Icc a b) t‖ * ⟪u, ψ t⟫_ℝ ^ α *
        (α * (⟪realUnitNormal a b ψ t, u⟫_ℝ / ⟪ψ t, u⟫_ℝ) - realSignedCurvature a b ψ t) *
        ⟪realUnitNormal a b ψ t, deriv (fun ρ ↦ Ψ ρ t) 0⟫_ℝ) 0 := by
  obtain ⟨δ', hδ', hsmooth', hprop', hmem⟩ := hΨ.exists_mem_openHalfPlane hab hpos
  let S' := Ioo (-δ') δ' ×ˢ Icc a b
  have hnorm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ‖derivWithin (Ψ p.1) (Icc a b) p.2‖) S' :=
    (contDiffOn_derivWithin_param hab hsmooth').norm ℝ
      fun p hp ↦ (hprop' p.1 hp.1).2.2.derivWithin_ne_zero hp.2
  have hpot_smooth := contDiffOn_inner_rpow hsmooth'
    (fun p hp ↦ by rw [real_inner_comm]; exact hmem p.1 hp.1 p.2 hp.2) α
  let g : ℝ → ℝ → ℝ := fun ρ t ↦ ⟪u, Ψ ρ t⟫_ℝ ^ α * ‖derivWithin (Ψ ρ) (Icc a b) t‖
  have hunder := hasDerivAt_integral_of_contDiffOn hab hδ'
    (show ContDiffOn ℝ ∞ (Function.uncurry g) S' from hpot_smooth.mul hnorm_smooth)
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ deriv (fun ρ ↦ Ψ ρ t) 0
  have hη_smooth := contDiffOn_deriv_param hab hδ' hsmooth'
  have hηa : η a = 0 := deriv_const_on_Ioo_eq_zero hδ' fun ρ hρ ↦ (hprop' ρ hρ).1
  have hηb : η b = 0 := deriv_const_on_Ioo_eq_zero hδ' fun ρ hρ ↦ (hprop' ρ hρ).2.1
  let T := realUnitTangent a b ψ; let N := realUnitNormal a b ψ; let κ := realSignedCurvature a b ψ
  have hT_smooth := hψ.contDiffOn_realUnitTangent hab
  have hF_smooth : ContDiffOn ℝ ∞ (fun t ↦ ⟪u, ψ t⟫_ℝ ^ α • T t) (Icc a b) :=
    (contDiffOn_inner_rpow hψ.contDiffOn
      (fun t ht ↦ by rw [real_inner_comm]; exact hpos t ht) α).smul hT_smooth
  let F' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (α * ⟪u, ψ t⟫_ℝ ^ (α - 1) * ⟪u, derivWithin ψ (Icc a b) t⟫_ℝ) • T t +
      ⟪u, ψ t⟫_ℝ ^ α • ((‖derivWithin ψ (Icc a b) t‖ * κ t) • N t)
  have hF_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ ⟪u, ψ s⟫_ℝ ^ α • T s) (F' t) (Icc a b) t := fun t ht ↦ by
    have hpu : 0 < ⟪u, ψ t⟫_ℝ := by rw [real_inner_comm]; exact hpos t ht
    have hψd := ((hψ.contDiffOn t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
    have hpotd : HasDerivWithinAt (fun s ↦ ⟪u, ψ s⟫_ℝ ^ α)
        (α * ⟪u, ψ t⟫_ℝ ^ (α - 1) * ⟪u, derivWithin ψ (Icc a b) t⟫_ℝ) (Icc a b) t := by
      have hi := (hasDerivWithinAt_const t (Icc a b) u).inner ℝ hψd
      simp only [inner_zero_left, add_zero] at hi
      simpa [Function.comp_def, mul_assoc] using (Real.hasStrictDerivAt_rpow_const
        (p := α) (Or.inl hpu.ne')).hasDerivAt.comp_hasDerivWithinAt t hi
    have hTd : HasDerivWithinAt T ((‖derivWithin ψ (Icc a b) t‖ * κ t) • N t) (Icc a b) t := by
      rw [← hψ.derivWithin_realUnitTangent hab ht]
      exact ((hT_smooth t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
    exact (hpotd.smul hTd).congr_deriv (add_comm _ _)
  have hint_b : IntervalIntegrable
      (fun t ↦ ⟪⟪u, ψ t⟫_ℝ ^ α • T t, derivWithin η (Icc a b) t⟫_ℝ) volume a b :=
    (hF_smooth.continuousOn.inner (hη_smooth.derivWithin (uniqueDiffOn_Icc hab)
      top_add_one_le_infty).continuousOn).intervalIntegrable_of_Icc hab.le
  have hint_F : IntervalIntegrable (fun t ↦ ⟪F' t, η t⟫_ℝ) volume a b :=
    ((((continuousOn_const.mul (contDiffOn_inner_rpow hψ.contDiffOn
      (fun t ht ↦ by rw [real_inner_comm]; exact hpos t ht) (α - 1)).continuousOn).mul
      (continuousOn_const.inner (hψ.contDiffOn_derivWithin hab).continuousOn)).smul
        hT_smooth.continuousOn |>.add ((contDiffOn_inner_rpow hψ.contDiffOn
          (fun t ht ↦ by rw [real_inner_comm]; exact hpos t ht) α).continuousOn.smul
          (((hψ.contDiffOn_norm_derivWithin hab).continuousOn.mul
            (hψ.contDiffOn_realSignedCurvature hab).continuousOn).smul
              (hψ.contDiffOn_realUnitNormal hab).continuousOn))).inner
      hη_smooth.continuousOn).intervalIntegrable_of_Icc hab.le
  have hibp : (∫ t in a..b, ⟪⟪u, ψ t⟫_ℝ ^ α • T t, derivWithin η (Icc a b) t⟫_ℝ) =
      -∫ t in a..b, ⟪F' t, η t⟫_ℝ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hF_smooth.continuousOn.inner hη_smooth.continuousOn) (fun t ht ↦ by
        have htI := Ioo_subset_Icc_self ht
        have hηd := ((hη_smooth t htI).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
        exact ((hF_deriv t htI).inner ℝ hηd).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.congr_deriv
          (add_comm _ _)) (hint_F.add hint_b)
    rw [show deriv (fun ρ ↦ Ψ ρ b) 0 = η b from rfl, show deriv (fun ρ ↦ Ψ ρ a) 0 = η a from rfl,
      hηa, hηb, inner_zero_right, inner_zero_right, sub_self,
      intervalIntegral.integral_add hint_F hint_b] at hftc
    linarith
  have hg_deriv : ∀ t ∈ Icc a b, deriv (fun ρ ↦ g ρ t) 0 =
      α * ⟪u, ψ t⟫_ℝ ^ (α - 1) * ⟪u, η t⟫_ℝ * ‖derivWithin ψ (Icc a b) t‖ +
        ⟪⟪u, ψ t⟫_ℝ ^ α • T t, derivWithin η (Icc a b) t⟫_ℝ := fun t ht ↦ by
    have hpu : 0 < ⟪u, ψ t⟫_ℝ := by rw [real_inner_comm]; exact hpos t ht
    have hΨ0 : Ψ 0 t = ψ t := hΨ.1 t ht
    have hΨ'_0 : derivWithin (Ψ 0) (Icc a b) t = derivWithin ψ (Icc a b) t :=
      derivWithin_congr (fun s hs ↦ hΨ.1 s hs) hΨ0
    have hpot_rho : HasDerivAt (fun ρ ↦ ⟪u, Ψ ρ t⟫_ℝ ^ α)
        (α * ⟪u, ψ t⟫_ℝ ^ (α - 1) * ⟪u, η t⟫_ℝ) 0 := by
      have hi := (hasDerivAt_const 0 u).inner ℝ (hasDerivAt_param_rho_deriv hδ' hsmooth' ht)
      simp only [inner_zero_left, add_zero] at hi
      have hpu0 : 0 < ⟪u, Ψ 0 t⟫_ℝ := by rw [hΨ0]; exact hpu
      simpa [Function.comp_def, hΨ0, mul_assoc] using (Real.hasStrictDerivAt_rpow_const
        (p := α) (Or.inl hpu0.ne')).hasDerivAt.comp 0 hi
    have hnorm_rho : HasDerivAt (fun ρ ↦ ‖derivWithin (Ψ ρ) (Icc a b) t‖)
        ⟪T t, derivWithin η (Icc a b) t⟫_ℝ 0 := by
      have hsq : HasDerivAt (fun ρ ↦ ‖derivWithin (Ψ ρ) (Icc a b) t‖ ^ 2)
          (2 * ⟪derivWithin ψ (Icc a b) t, derivWithin η (Icc a b) t⟫_ℝ) 0 := by
        simpa [hΨ'_0] using (hasDerivAt_param_derivWithin_zero hab hδ' hsmooth' ht).norm_sq
      have hsqrt := hsq.sqrt (pow_ne_zero 2
        (norm_ne_zero_iff.mpr (by rw [hΨ'_0]; exact hψ.derivWithin_ne_zero ht)))
      rw [show (fun ρ ↦ √(‖derivWithin (Ψ ρ) (Icc a b) t‖ ^ 2)) =
        fun ρ ↦ ‖derivWithin (Ψ ρ) (Icc a b) t‖ from
        funext fun ρ ↦ Real.sqrt_sq (norm_nonneg _)] at hsqrt
      refine hsqrt.congr_deriv ?_; dsimp only [T]
      rw [Real.sqrt_sq (norm_nonneg _), hΨ'_0, realUnitTangent_def, real_inner_smul_left,
        div_eq_inv_mul]
      field_simp [(hψ.norm_derivWithin_pos ht).ne']
    have hm := (hpot_rho.mul hnorm_rho).deriv
    change deriv (fun ρ ↦ g ρ t) 0 = _ at hm
    simpa only [hΨ0, hΨ'_0, real_inner_smul_left] using hm
  have hint_a : IntervalIntegrable (fun t ↦
      α * ⟪u, ψ t⟫_ℝ ^ (α - 1) * ⟪u, η t⟫_ℝ * ‖derivWithin ψ (Icc a b) t‖) volume a b :=
    (((continuousOn_const.mul (contDiffOn_inner_rpow hψ.contDiffOn
      (fun t ht ↦ by rw [real_inner_comm]; exact hpos t ht) (α - 1)).continuousOn).mul
      (continuousOn_const.inner hη_smooth.continuousOn)).mul
        (hψ.contDiffOn_norm_derivWithin hab).continuousOn).intervalIntegrable_of_Icc hab.le
  have htot_eq : (∫ t in a..b, deriv (fun ρ ↦ g ρ t) 0) =
      ∫ t in a..b, ‖derivWithin ψ (Icc a b) t‖ * ⟪u, ψ t⟫_ℝ ^ α *
        (α * (⟪N t, u⟫_ℝ / ⟪ψ t, u⟫_ℝ) - κ t) * ⟪N t, η t⟫_ℝ := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ hg_deriv t (uIcc_of_le hab.le ▸ ht)),
      intervalIntegral.integral_add hint_a hint_b, hibp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hint_a hint_F]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hab.le] at ht
    have hpu : 0 < ⟪ψ t, u⟫_ℝ := hpos t ht
    have hpow : ⟪u, ψ t⟫_ℝ ^ (α - 1) = ⟪u, ψ t⟫_ℝ ^ α / ⟪ψ t, u⟫_ℝ := by
      rw [show ⟪u, ψ t⟫_ℝ = ⟪ψ t, u⟫_ℝ from real_inner_comm _ _]
      exact eq_div_of_mul_eq hpu.ne' (by rw [← Real.rpow_add_one hpu.ne', sub_add_cancel])
    have hψ'_eq : derivWithin ψ (Icc a b) t = ‖derivWithin ψ (Icc a b) t‖ • T t := by
      dsimp only [T]
      rw [realUnitTangent_def, smul_smul,
        mul_inv_cancel₀ (hψ.norm_derivWithin_pos ht).ne', one_smul]
    have hu_inner : ⟪u, η t⟫_ℝ = ⟪T t, u⟫_ℝ * ⟪T t, η t⟫_ℝ + ⟪N t, u⟫_ℝ * ⟪N t, η t⟫_ℝ := by
      conv_lhs => rw [orthonormal_pair_rot90 (hψ.norm_realUnitTangent ht) u]
      simp only [inner_add_left, real_inner_smul_left, realUnitNormal_def, T, N]
    have hψ'u : ⟪u, derivWithin ψ (Icc a b) t⟫_ℝ = ‖derivWithin ψ (Icc a b) t‖ * ⟪T t, u⟫_ℝ := by
      conv_lhs => rw [hψ'_eq, real_inner_smul_right]
      rw [real_inner_comm u (T t)]
    dsimp only [F']
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      hu_inner, hψ'u, hpow]; ring
  dsimp only [N, κ] at htot_eq; rw [htot_eq] at hunder; exact hunder

/-- **Euclidean curvature characterization**: a regular curve
$\psi : [a, b] \to \mathbb{R}^2_+(\vec{u})$ is a real $\alpha$-catenary iff
$\kappa_\psi(t) = \alpha \langle N_\psi(t), \vec{u} \rangle / \langle \psi(t), \vec{u} \rangle$
on $[a, b]$. -/
theorem isRealAlphaCatenaryOn_iff_curvature {u : EuclideanSpace ℝ (Fin 2)} {α a b : ℝ}
    (hab : a < b) (hu : ‖u‖ = 1) {ψ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hψ : IsRealRegularCurveOn a b ψ) (hpos : ∀ t ∈ Set.Icc a b, ψ t ∈ openHalfPlane u) :
    IsRealAlphaCatenaryOn u α a b ψ ↔
      ∀ t ∈ Set.Icc a b,
        realSignedCurvature a b ψ t = α * (⟪realUnitNormal a b ψ t, u⟫_ℝ / ⟪ψ t, u⟫_ℝ) := by
  refine ⟨fun hcat ↦ ?_, fun hcurv ↦ ⟨hψ, hpos, fun Ψ hΨ ↦ ?_⟩⟩
  · let f : ℝ → ℝ := fun t ↦ ‖derivWithin ψ (Icc a b) t‖ * ⟪u, ψ t⟫_ℝ ^ α *
      (α * (⟪realUnitNormal a b ψ t, u⟫_ℝ / ⟪ψ t, u⟫_ℝ) - realSignedCurvature a b ψ t)
    have hf_smooth : ContDiffOn ℝ ∞ f (Icc a b) :=
      ((hψ.contDiffOn_norm_derivWithin hab).mul (contDiffOn_inner_rpow hψ.contDiffOn
        (fun t ht ↦ by rw [real_inner_comm]; exact hpos t ht) α)).mul
        ((contDiffOn_const.mul (((hψ.contDiffOn_realUnitNormal hab).inner ℝ
          (contDiffOn_const (c := u))).div (hψ.contDiffOn.inner ℝ (contDiffOn_const (c := u)))
          fun t ht ↦ (hpos t ht).ne')).sub (hψ.contDiffOn_realSignedCurvature hab))
    let q : ℝ → ℝ := fun t ↦ (t - a) * (b - t)
    have hq_smooth : ContDiffOn ℝ ∞ q (Icc a b) :=
      (contDiffOn_id.sub contDiffOn_const).mul (contDiffOn_const.sub contDiffOn_id)
    let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (q t * f t) • realUnitNormal a b ψ t
    have hη_smooth : ContDiffOn ℝ ∞ η (Icc a b) :=
      (hq_smooth.mul hf_smooth).smul (hψ.contDiffOn_realUnitNormal hab)
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩
      (hψ.contDiffOn_norm_derivWithin hab).continuousOn
    obtain ⟨t₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩
      (hη_smooth.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty).continuousOn.norm
    let m := ‖derivWithin ψ (Icc a b) t₀‖; let M := ‖derivWithin η (Icc a b) t₁‖
    let δ := m / (M + 1)
    have hδ : 0 < δ := div_pos (hψ.norm_derivWithin_pos ht₀) (by positivity)
    let Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ t ↦ ψ t + ρ • η t
    have hΨ : IsSmoothRealVariationOn a b ψ Ψ := by
      refine ⟨fun t _ ↦ by simp [Ψ], δ, hδ, ?_, fun ρ hρ ↦ ⟨by simp [Ψ, η, q], by simp [Ψ, η, q],
        isRealRegularCurveOn_iff.mpr ⟨hψ.contDiffOn.add (hη_smooth.const_smul ρ), fun t ht ↦ ?_⟩⟩⟩
      · have hsnd : MapsTo Prod.snd (Ioo (-δ) δ ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
        exact (hψ.contDiffOn.comp contDiffOn_snd hsnd).add
          (contDiffOn_fst.smul (hη_smooth.comp contDiffOn_snd hsnd))
      · have hder : derivWithin (Ψ ρ) (Icc a b) t =
            derivWithin ψ (Icc a b) t + ρ • derivWithin η (Icc a b) t :=
          ((hψ.contDiffOn t ht).differentiableWithinAt infty_ne_zero |>.hasDerivWithinAt.add
            (((hη_smooth t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.const_smul
              ρ)).derivWithin (uniqueDiffOn_Icc hab t ht)
        rw [hder]; intro h0
        have hnorm_eq : ‖derivWithin ψ (Icc a b) t‖ = |ρ| * ‖derivWithin η (Icc a b) t‖ := by
          rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_eq_abs]
        have hlt : |ρ| * ‖derivWithin η (Icc a b) t‖ < m := by
          calc |ρ| * ‖derivWithin η (Icc a b) t‖
              < δ * (M + 1) := mul_lt_mul'' (abs_lt.mpr hρ)
                (lt_of_le_of_lt (hmax ht) (by linarith)) (abs_nonneg _) (norm_nonneg _)
            _ = m := div_mul_cancel₀ _ (by positivity)
        have hmin' : m ≤ ‖derivWithin ψ (Icc a b) t‖ := hmin ht; linarith
    have hint0 := (hasDerivAt_realAlphaEnergy_variation hab hu hψ hpos hΨ).unique (hcat.2.2 Ψ hΨ)
    have hint_sq : (∫ t in a..b, q t * f t ^ 2) = 0 := by
      rw [← hint0]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab.le] at ht
      have hηd : deriv (fun ρ ↦ Ψ ρ t) 0 = η t := by
        simpa [Ψ] using (((hasDerivAt_id (0 : ℝ)).smul_const (η t)).const_add (ψ t)).deriv
      have hN_sq : ⟪realUnitNormal a b ψ t, realUnitNormal a b ψ t⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hψ.norm_realUnitNormal ht, one_pow]
      rw [hηd]; simp only [η, real_inner_smul_right, hN_sq, mul_one, f]; ring
    have hf_Ioo : ∀ t ∈ Ioo a b, f t = 0 := fun t ht ↦ by
      by_contra hne
      have hpos_int := intervalIntegral.integral_pos hab
        (hq_smooth.continuousOn.mul (hf_smooth.continuousOn.pow 2))
        (fun s hs ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2))
          (sq_nonneg _)) ⟨t, Ioo_subset_Icc_self ht,
          mul_pos (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (sq_pos_iff.mpr hne)⟩
      change 0 < ∫ s in a..b, q s * f s ^ 2 at hpos_int; linarith
    intro t ht
    have hf_t : f t = 0 := by
      have : (nhdsWithin t (Ioo a b)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ ht)
      exact tendsto_nhds_unique ((hf_smooth.continuousOn.continuousWithinAt ht).mono
        Ioo_subset_Icc_self) (tendsto_const_nhds.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hf_Ioo s hs).symm))
    have h2 : 0 < ⟪u, ψ t⟫_ℝ ^ α :=
      Real.rpow_pos_of_pos (by rw [real_inner_comm]; exact hpos t ht) _
    linarith [(mul_eq_zero.mp hf_t).resolve_left (mul_pos (hψ.norm_derivWithin_pos ht) h2).ne']
  · have hfv := hasDerivAt_realAlphaEnergy_variation (α := α) hab hu hψ hpos hΨ
    have hint0 : (∫ t in a..b, ‖derivWithin ψ (Icc a b) t‖ * ⟪u, ψ t⟫_ℝ ^ α *
        (α * (⟪realUnitNormal a b ψ t, u⟫_ℝ / ⟪ψ t, u⟫_ℝ) - realSignedCurvature a b ψ t) *
        ⟪realUnitNormal a b ψ t, deriv (fun ρ ↦ Ψ ρ t) 0⟫_ℝ) = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := ℝ)]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab.le] at ht; simp [hcurv t ht]
    rwa [hint0] at hfv

/-- Along any Euclidean $\alpha$-catenary $\psi : [a, b] \to \mathbb{R}^2_+(\vec{u})$, the
quantity $\langle \psi(t), \vec{u} \rangle^\alpha \langle N_\psi(t), \vec{u} \rangle$ has zero
derivative everywhere on $[a, b]$. -/
theorem IsRealAlphaCatenaryOn.derivWithin_firstIntegral_eq_zero {u : EuclideanSpace ℝ (Fin 2)}
    {α a b : ℝ} (hab : a < b) (hu : ‖u‖ = 1) {ψ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hψ : IsRealAlphaCatenaryOn u α a b ψ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (fun s ↦ ⟪ψ s, u⟫_ℝ ^ α * ⟪realUnitNormal a b ψ s, u⟫_ℝ) (Set.Icc a b) t = 0 := by
  have hcurv := (isRealAlphaCatenaryOn_iff_curvature hab hu hψ.1 hψ.2.1).mp hψ t ht
  have hpu : 0 < ⟪ψ t, u⟫_ℝ := hψ.2.1 t ht
  have hψd := ((hψ.1.contDiffOn t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
  have hpotd : HasDerivWithinAt (fun s ↦ ⟪ψ s, u⟫_ℝ ^ α)
      (α * ⟪ψ t, u⟫_ℝ ^ (α - 1) * ⟪derivWithin ψ (Icc a b) t, u⟫_ℝ) (Icc a b) t := by
    have hi := hψd.inner ℝ (hasDerivWithinAt_const t (Icc a b) u)
    simp only [inner_zero_right, zero_add] at hi
    simpa [Function.comp_def, mul_assoc] using (Real.hasStrictDerivAt_rpow_const
      (p := α) (Or.inl hpu.ne')).hasDerivAt.comp_hasDerivWithinAt t hi
  have hNd : HasDerivWithinAt (fun s ↦ ⟪realUnitNormal a b ψ s, u⟫_ℝ)
      ⟪-(‖derivWithin ψ (Icc a b) t‖ * realSignedCurvature a b ψ t) •
        realUnitTangent a b ψ t, u⟫_ℝ (Icc a b) t := by
    have hN := ((hψ.1.contDiffOn_realUnitNormal hab t ht).differentiableWithinAt
      infty_ne_zero).hasDerivWithinAt
    rw [hψ.1.derivWithin_realUnitNormal hab ht] at hN
    simpa only [inner_zero_right, zero_add] using hN.inner ℝ (hasDerivWithinAt_const t (Icc a b) u)
  have hd := (hpotd.mul hNd).derivWithin (uniqueDiffOn_Icc hab t ht)
  change derivWithin (fun s ↦ ⟪ψ s, u⟫_ℝ ^ α * ⟪realUnitNormal a b ψ s, u⟫_ℝ) (Icc a b) t = _ at hd
  rw [hd]
  have hpow : ⟪ψ t, u⟫_ℝ ^ (α - 1) = ⟪ψ t, u⟫_ℝ ^ α / ⟪ψ t, u⟫_ℝ :=
    eq_div_of_mul_eq hpu.ne' (by rw [← Real.rpow_add_one hpu.ne', sub_add_cancel])
  have hψ'_eq : derivWithin ψ (Icc a b) t =
      ‖derivWithin ψ (Icc a b) t‖ • realUnitTangent a b ψ t := by
    rw [realUnitTangent_def, smul_smul,
      mul_inv_cancel₀ (hψ.1.norm_derivWithin_pos ht).ne', one_smul]
  nth_rw 1 [hψ'_eq]; rw [real_inner_smul_left, real_inner_smul_left, hpow, hcurv]; ring

/-- Constancy of the Euclidean first integral $\langle \psi(t), \vec{u} \rangle^\alpha
\langle N_\psi(t), \vec{u} \rangle$ along any Euclidean $\alpha$-catenary on $[a, b]$. -/
theorem IsRealAlphaCatenaryOn.firstIntegral_eq {u : EuclideanSpace ℝ (Fin 2)} {α a b : ℝ}
    (hab : a < b) (hu : ‖u‖ = 1) {ψ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hψ : IsRealAlphaCatenaryOn u α a b ψ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    ⟪ψ t₁, u⟫_ℝ ^ α * ⟪realUnitNormal a b ψ t₁, u⟫_ℝ =
      ⟪ψ t₂, u⟫_ℝ ^ α * ⟪realUnitNormal a b ψ t₂, u⟫_ℝ := by
  have hpot : ContDiffOn ℝ ∞ (fun s ↦ ⟪ψ s, u⟫_ℝ ^ α) (Icc a b) := fun s hs ↦ by
    change ContDiffWithinAt ℝ ∞ ((fun x : ℝ ↦ x ^ α) ∘ fun r ↦ ⟪ψ r, u⟫_ℝ) (Icc a b) s
    exact (Real.contDiffAt_rpow_const_of_ne (hψ.2.1 s hs).ne').comp_contDiffWithinAt s
      ((hψ.1.contDiffOn.inner ℝ (contDiffOn_const (c := u))) s hs)
  exact is_const_on_Icc_of_derivWithin_eq_zero _
    ((hpot.mul ((hψ.1.contDiffOn_realUnitNormal hab).inner ℝ
      (contDiffOn_const (c := u)))).differentiableOn infty_ne_zero)
    (fun s hs ↦ hψ.derivWithin_firstIntegral_eq_zero hab hu hs) ht₁ ht₂

/-- Transversality dichotomy for Euclidean $\alpha$-catenaries: along any Euclidean
$\alpha$-catenary on $[a, b]$ ($a < b$), $\langle N_\psi(t), \vec{u} \rangle$ is either nowhere
zero or identically zero on $[a, b]$. -/
theorem IsRealAlphaCatenaryOn.exists_inner_realUnitNormal_ne_zero_iff
    {u : EuclideanSpace ℝ (Fin 2)} {α a b : ℝ} (hab : a < b) (hu : ‖u‖ = 1)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealAlphaCatenaryOn u α a b ψ) :
    (∃ t ∈ Set.Icc a b, ⟪realUnitNormal a b ψ t, u⟫_ℝ ≠ 0) ↔
      (∀ t ∈ Set.Icc a b, ⟪realUnitNormal a b ψ t, u⟫_ℝ ≠ 0) := by
  refine ⟨fun ⟨t₀, ht₀, hne⟩ t ht hzero ↦ ?_,
    fun h ↦ ⟨a, left_mem_Icc.mpr hab.le, h a (left_mem_Icc.mpr hab.le)⟩⟩
  have hconst := hψ.firstIntegral_eq hab hu ht₀ ht; rw [hzero, mul_zero] at hconst
  exact hne ((mul_eq_zero.mp hconst).resolve_left (Real.rpow_pos_of_pos (hψ.2.1 t₀ ht₀) _).ne')

/-- Coordinate ODE characterization of a Euclidean graph $\alpha$-catenary
$\psi(x) = (x, y(x))$ in the upper half-plane $y > 0$. -/
theorem isRealAlphaCatenaryOn_vec2_graph_iff {α a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y (Set.Icc a b)) :
    IsRealAlphaCatenaryOn (vec2 0 1) α a b (fun x ↦ vec2 x (y x)) ↔
      (∀ x ∈ Set.Icc a b, 0 < y x) ∧
        ∀ x ∈ Set.Icc a b,
          derivWithin (derivWithin y (Set.Icc a b)) (Set.Icc a b) x /
            (1 + derivWithin y (Set.Icc a b) x ^ 2) = α / y x := by
  have hu : ‖vec2 0 1‖ = 1 := by simp
  have hreg := isRealRegularCurveOn_vec2_graph hab hy
  have hpos_iff : (∀ x ∈ Icc a b, vec2 x (y x) ∈ openHalfPlane (vec2 0 1)) ↔
      ∀ x ∈ Icc a b, 0 < y x := by simp only [mem_openHalfPlane_vec2_zero_one]
  have hcurv_iff : ∀ x ∈ Icc a b, 0 < y x →
      (realSignedCurvature a b (fun t ↦ vec2 t (y t)) x =
        α * (⟪realUnitNormal a b (fun t ↦ vec2 t (y t)) x, vec2 0 1⟫_ℝ /
          ⟪vec2 x (y x), vec2 0 1⟫_ℝ) ↔
      derivWithin (derivWithin y (Icc a b)) (Icc a b) x /
        (1 + derivWithin y (Icc a b) x ^ 2) = α / y x) := by
    intro x hx hyx
    rw [realSignedCurvature_vec2_graph hab hy hx, realUnitNormal_vec2_graph hab hy hx,
      real_inner_smul_left, inner_vec2, inner_vec2]
    have hpos1 : 0 < 1 + derivWithin y (Icc a b) x ^ 2 := by positivity
    have hcube : √(1 + derivWithin y (Icc a b) x ^ 2) ^ 3 =
        √(1 + derivWithin y (Icc a b) x ^ 2) * (1 + derivWithin y (Icc a b) x ^ 2) := by
      rw [pow_succ', Real.sq_sqrt hpos1.le]
    have hrt : √(1 + derivWithin y (Icc a b) x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
    simp only [mul_zero, mul_one, zero_add]; rw [hcube]
    constructor <;> intro h
    · have hm := congrArg (· * √(1 + derivWithin y (Icc a b) x ^ 2)) h
      field_simp [hrt, hyx.ne'] at hm ⊢; exact hm
    · field_simp [hrt, hyx.ne']; field_simp [hyx.ne', hpos1.ne'] at h; exact h
  refine ⟨fun hcat ↦ ⟨hpos_iff.mp hcat.2.1, fun x hx ↦
      (hcurv_iff x hx (hpos_iff.mp hcat.2.1 x hx)).mp
        ((isRealAlphaCatenaryOn_iff_curvature hab hu hreg hcat.2.1).mp hcat x hx)⟩,
    fun ⟨hpos, hode⟩ ↦ (isRealAlphaCatenaryOn_iff_curvature hab hu hreg (hpos_iff.mpr hpos)).mpr
      fun x hx ↦ (hcurv_iff x hx (hpos x hx)).mpr (hode x hx)⟩

/-- First integral of a Euclidean graph $\alpha$-catenary on $[a, b]$: there exists a unique
$c > 0$ such that $1 + y'(x)^2 = c^2 y(x)^{2\alpha}$ and
$y''(x) = \alpha c^2 y(x)^{2\alpha - 1}$ for all $x \in [a, b]$. -/
theorem exists_first_integral_of_realAlphaCatenary_graph {α a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hψ : IsRealAlphaCatenaryOn (vec2 0 1) α a b (fun x ↦ vec2 x (y x))) :
    ∃! c : ℝ, 0 < c ∧ ∀ x ∈ Set.Icc a b,
      1 + derivWithin y (Set.Icc a b) x ^ 2 = c ^ 2 * y x ^ (2 * α) ∧
        derivWithin (derivWithin y (Set.Icc a b)) (Set.Icc a b) x =
          α * c ^ 2 * y x ^ (2 * α - 1) := by
  have hy : ContDiffOn ℝ ∞ y (Icc a b) := (contDiffOn_vec2_iff.mp hψ.1.contDiffOn).2
  have ⟨hpos, hode⟩ := (isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mp hψ
  have hu : ‖vec2 0 1‖ = 1 := by simp
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  let c : ℝ := √(1 + derivWithin y (Icc a b) a ^ 2) / y a ^ α
  have hc_pos : 0 < c :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (hpos a ha) _)
  refine ⟨c, ⟨hc_pos, fun x hx ↦ ?_⟩, fun c' ⟨hc'_pos, hc'⟩ ↦ ?_⟩
  · have hconst := hψ.firstIntegral_eq hab hu hx ha
    rw [realUnitNormal_vec2_graph hab hy hx, realUnitNormal_vec2_graph hab hy ha] at hconst
    simp only [real_inner_smul_left, inner_vec2, mul_zero, mul_one, zero_add] at hconst
    have hrt_x : √(1 + derivWithin y (Icc a b) x ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrt_a : √(1 + derivWithin y (Icc a b) a ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hya_ne : y a ^ α ≠ 0 := (Real.rpow_pos_of_pos (hpos a ha) _).ne'
    have hrt_eq : √(1 + derivWithin y (Icc a b) x ^ 2) = c * y x ^ α := by
      dsimp only [c]; field_simp [hrt_x, hrt_a, hya_ne] at hconst ⊢; exact hconst.symm
    have hsq_eq : 1 + derivWithin y (Icc a b) x ^ 2 = c ^ 2 * y x ^ (2 * α) := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 1 + derivWithin y (Icc a b) x ^ 2), hrt_eq,
        mul_pow, ← Real.rpow_natCast (y x ^ α) 2, ← Real.rpow_mul (hpos x hx).le,
        Nat.cast_ofNat, mul_comm α 2]
    refine ⟨hsq_eq, ?_⟩
    have hode_x := hode x hx; rw [hsq_eq] at hode_x
    have hdd : derivWithin (derivWithin y (Icc a b)) (Icc a b) x =
        (α / y x) * (c ^ 2 * y x ^ (2 * α)) := by
      field_simp [hc_pos.ne', (Real.rpow_pos_of_pos (hpos x hx) _).ne'] at hode_x ⊢; exact hode_x
    rw [hdd, show (α / y x) * (c ^ 2 * y x ^ (2 * α)) = α * c ^ 2 * (y x ^ (2 * α) / y x) by ring,
      Real.rpow_sub (hpos x hx), Real.rpow_one]
  · have h2 : 1 + derivWithin y (Icc a b) a ^ 2 = c ^ 2 * y a ^ (2 * α) := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 1 + derivWithin y (Icc a b) a ^ 2),
        show c = √(1 + derivWithin y (Icc a b) a ^ 2) / y a ^ α from rfl, div_pow,
        ← Real.rpow_natCast (y a ^ α) 2, ← Real.rpow_mul (hpos a ha).le, Nat.cast_ofNat,
        mul_comm α 2]
      field_simp [(Real.rpow_pos_of_pos (hpos a ha) _).ne']
    have hsq_c : c' ^ 2 = c ^ 2 :=
      mul_right_cancel₀ (Real.rpow_pos_of_pos (hpos a ha) _).ne' ((hc' a ha).1.symm.trans h2)
    nlinarith

/-- If an admissible dual graph curve $\gamma(x) = (x, y(x)) + \varepsilon (w(x), z(x))$ has
real $\alpha$-catenary real part ($\alpha \neq 0$) and constant first dual coordinate $w$ on
$[a, b]$, then $z$ is also constant on $[a, b]$. -/
theorem const_snd_of_const_fst_realAlphaCatenary_dualGraphCurve {α a b : ℝ} (hab : a < b)
    (hα : α ≠ 0) {y w z : ℝ → ℝ}
    (hγ : IsAdmissibleCurveOn a b (dualGraphCurve y w z))
    (hψ : IsRealAlphaCatenaryOn (vec2 0 1) α a b (fun x ↦ vec2 x (y x)))
    (hw : ∃ w₀ : ℝ, ∀ x ∈ Set.Icc a b, w x = w₀) :
    ∃ z₀ : ℝ, ∀ x ∈ Set.Icc a b, z x = z₀ := by
  obtain ⟨hy, _, hz_sm, hort⟩ := (isAdmissibleCurveOn_dualGraphCurve_iff hab).mp hγ
  obtain ⟨c, ⟨hc, hode⟩, _⟩ := exists_first_integral_of_realAlphaCatenary_graph hab hψ
  have hpos := (isRealAlphaCatenaryOn_vec2_graph_iff hab hy).mp hψ |>.1
  obtain ⟨w₀, hw₀⟩ := hw
  have hw' : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x = 0 := fun x hx ↦ by
    rw [derivWithin_congr (fun s hs ↦ hw₀ s hs) (hw₀ x hx)]
    exact (hasDerivWithinAt_const x (Icc a b) w₀).derivWithin (uniqueDiffOn_Icc hab x hx)
  have hyz' : ∀ x ∈ Icc a b, derivWithin y (Icc a b) x * derivWithin z (Icc a b) x = 0 :=
    fun x hx ↦ by linarith [hort x hx, hw' x hx]
  have hy'_inj : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b,
      derivWithin y (Icc a b) x₁ = 0 → derivWithin y (Icc a b) x₂ = 0 → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hy₁ hy₂; by_contra hne
    wlog hlt : x₁ < x₂ generalizing x₁ x₂
    · exact this x₂ hx₂ x₁ hx₁ hy₂ hy₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hy' := (hy.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty).continuousOn
    obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hlt
      (hy'.mono (Icc_subset_Icc hx₁.1 hx₂.2)) (hy₁.trans hy₂.symm)
    have hξ_Ioo : ξ ∈ Ioo a b := ⟨lt_of_le_of_lt hx₁.1 hξ.1, lt_of_lt_of_le hξ.2 hx₂.2⟩
    have hξ_Icc := Ioo_subset_Icc_self hξ_Ioo
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)] at hξ0
    have hval := (hode ξ hξ_Icc).2; rw [hξ0] at hval
    exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 hc.ne'))
      (Real.rpow_pos_of_pos (hpos ξ hξ_Icc) _).ne' hval.symm
  have hz'_sm := (hz_sm.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty).continuousOn
  have hz' : ∀ x ∈ Icc a b, derivWithin z (Icc a b) x = 0 := by
    intro x hx; by_cases hyx : derivWithin y (Icc a b) x = 0
    · have hz_other : ∀ t ∈ Icc a b \ {x}, derivWithin z (Icc a b) t = 0 := fun t ht ↦
        (mul_eq_zero.mp (hyz' t ht.1)).resolve_left fun hyt ↦ ht.2 (hy'_inj t ht.1 x hx hyt hyx)
      have hx_cl : x ∈ closure (Icc a b \ {x}) := by
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact closure_mono (show Ioo a b ⊆ Icc a b \ {a} from
            fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩)
            (closure_Ioo hab.ne ▸ left_mem_Icc.mpr hab.le)
        · exact closure_mono (show Ioo a x ⊆ Icc a b \ {x} from
            fun t ht ↦ ⟨⟨ht.1.le, ht.2.le.trans hx.2⟩, ht.2.ne⟩)
            (closure_Ioo hax.ne ▸ right_mem_Icc.mpr hax.le)
      have : (nhdsWithin x (Icc a b \ {x})).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
      exact tendsto_nhds_unique ((hz'_sm.continuousWithinAt hx).mono Set.sdiff_subset)
        (tendsto_const_nhds.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hz_other t ht).symm))
    · exact (mul_eq_zero.mp (hyz' x hx)).resolve_left hyx
  exact ⟨z a, fun x hx ↦ is_const_on_Icc_of_derivWithin_eq_zero z
    (hz_sm.differentiableOn infty_ne_zero) hz' hx (left_mem_Icc.mpr hab.le)⟩

/-! ### 5. Coordinate-Free Dual First Variation Formula and Curvature Sufficiency -/

/-- **Coordinate-free dual first variation formula**: along a smooth fixed-endpoint admissible
variation $\Gamma$ of an admissible curve $\gamma : [a, b] \to \mathbb{D}^2$ with
$\mathrm{Re}(\gamma([a, b])) \subset \mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$,
$$\left.\frac{d}{d\rho}\right|_{\rho=0}\mathcal{E}[\Gamma_\rho] =
\int_a^b |\psi'(t)| \langle \mathbf{u}, \gamma(t) \rangle^\alpha \left(
\alpha \frac{\langle N_\gamma(t), \mathbf{u} \rangle}{\langle \gamma(t), \mathbf{u} \rangle}
- \kappa_\gamma(t)\right) \langle N_\gamma(t), \eta_{\mathbb{D}}(t) \rangle\,dt.$$ -/
theorem hasDerivAt_dualAlphaEnergy_variation {u : DualPlane} {α a b : ℝ} (hab : a < b)
    (_hu : IsUnitDualVec u) {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    (hpos : ∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u))
    {Γ : ℝ → ℝ → DualPlane} (hΓ : IsSmoothAdmissibleVariationOn a b γ Γ) :
    HasDerivAt (fun ρ ↦ dualAlphaEnergy u α a b (Γ ρ))
      (∫ t in a..b, TrivSqZeroExt.inl ‖derivWithin (fun s ↦ realPart (γ s)) (Set.Icc a b) t‖ *
        dualRpow (dualInner u (γ t)) α * (TrivSqZeroExt.inl α *
          (dualInner (dualUnitNormal a b γ t) u * (dualInner (γ t) u)⁻¹) - dualCurvature a b γ t) *
        dualInner (dualUnitNormal a b γ t) (deriv (fun ρ ↦ Γ ρ t) 0)) 0 := by
  obtain ⟨δ', hδ', hsmooth', hprop', hmem⟩ := hΓ.exists_mem_openHalfPlane hab hpos
  have h0 : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨neg_lt_zero.mpr hδ', hδ'⟩
  let S' := Ioo (-δ') δ' ×ˢ Icc a b
  let Γ_real : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ t ↦ realPart (Γ ρ t)
  have hΓ_real_smooth : ContDiffOn ℝ ∞ (Function.uncurry Γ_real) S' :=
    ((realPartCLM 2).contDiff.comp_contDiffOn hsmooth').congr
      (fun ⟨_, _⟩ _ ↦ by simp [Γ_real, realPartCLM_apply])
  have hnorm_smooth : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ ‖derivWithin (Γ_real p.1) (Icc a b) p.2‖) S' :=
    (contDiffOn_derivWithin_param hab hΓ_real_smooth).norm ℝ
      fun p hp ↦ (hprop' p.1 hp.1).2.2.derivWithin_realPart_ne_zero hp.2
  have hpot_smooth := contDiffOn_dualRpow (contDiffOn_dualInner contDiffOn_const hsmooth')
    (fun p hp ↦ by rw [fst_dualInner, real_inner_comm]; exact hmem p.1 hp.1 p.2 hp.2) α
  let g₀ : ℝ → ℝ → DualNumber ℝ := fun ρ t ↦
    dualRpow (dualInner u (Γ ρ t)) α * TrivSqZeroExt.inl ‖derivWithin (Γ_real ρ) (Icc a b) t‖
  have henergy_eq : (fun ρ ↦ dualAlphaEnergy u α a b (Γ ρ)) =ᶠ[nhds 0]
      fun ρ ↦ ∫ t in a..b, g₀ ρ t := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with ρ hρ
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hab.le] at ht; rw [(hprop' ρ hρ).2.2.dualNorm_derivWithin hab ht]
  have hunder := (hasDerivAt_integral_of_contDiffOn hab hδ'
    (show ContDiffOn ℝ ∞ (Function.uncurry g₀) S' from hpot_smooth.mul
      ((TrivSqZeroExt.inlCLM ℝ ℝ).contDiff.comp_contDiffOn hnorm_smooth))).congr_of_eventuallyEq
    henergy_eq
  let η : ℝ → DualPlane := fun t ↦ deriv (fun ρ ↦ Γ ρ t) 0
  have hη_smooth := contDiffOn_deriv_param hab hδ' hsmooth'
  have hηa : η a = 0 := deriv_const_on_Ioo_eq_zero hδ' fun ρ hρ ↦ (hprop' ρ hρ).1
  have hηb : η b = 0 := deriv_const_on_Ioo_eq_zero hδ' fun ρ hρ ↦ (hprop' ρ hρ).2.1
  let ψ := fun s ↦ realPart (γ s)
  let T := dualUnitTangent a b γ; let N := dualUnitNormal a b γ; let κ := dualCurvature a b γ
  have hT_smooth := hγ.contDiffOn_dualUnitTangent hab
  have hN_smooth := hγ.contDiffOn_dualUnitNormal hab
  have hpotγ_smooth : ContDiffOn ℝ ∞ (fun t ↦ dualRpow (dualInner u (γ t)) α) (Icc a b) :=
    contDiffOn_dualRpow (contDiffOn_dualInner contDiffOn_const hγ.contDiffOn)
      (fun t ht ↦ by rw [fst_dualInner, real_inner_comm]; exact hpos t ht) α
  have hF_smooth : ContDiffOn ℝ ∞ (fun t ↦ dualRpow (dualInner u (γ t)) α • T t) (Icc a b) :=
    contDiffOn_pi.mpr fun i ↦ hpotγ_smooth.mul (contDiffOn_pi.mp hT_smooth i)
  let F' : ℝ → DualPlane := fun t ↦ (TrivSqZeroExt.inl α * dualRpow (dualInner u (γ t)) (α - 1) *
    dualInner u (derivWithin γ (Icc a b) t)) • T t + dualRpow (dualInner u (γ t)) α •
    ((TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ * κ t) • N t)
  have hF_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ dualRpow (dualInner u (γ s)) α • T s) (F' t) (Icc a b) t := by
    intro t ht
    have hpu : 0 < (dualInner u (γ t)).fst := by
      rw [fst_dualInner, real_inner_comm]; exact hpos t ht
    have hi := hasDerivWithinAt_dualInner (hasDerivWithinAt_const t (Icc a b) u)
      ((hγ.contDiffOn t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
    simp only [dualInner_zero_left, zero_add] at hi
    have hTd : HasDerivWithinAt T
        ((TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ * κ t) • N t) (Icc a b) t := by
      rw [← hγ.derivWithin_dualUnitTangent hab ht]
      exact ((hT_smooth t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
    exact hasDerivWithinAt_dualSmul
      (hasDerivWithinAt_dualRpow (g := fun s ↦ dualInner u (γ s)) hpu hi α) hTd
  have hF'_cont : ContinuousOn F' (Icc a b) := by
    have hpot1 := continuousOn_dualRpow_curve
      (continuousOn_dualInner continuousOn_const hγ.contDiffOn.continuousOn)
      (fun t ht ↦ by rw [fst_dualInner, real_inner_comm]; exact hpos t ht) (α - 1)
    have hκ_cont : ContinuousOn κ (Icc a b) := by
      rw [show κ = fun t ↦ TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖⁻¹ *
          dualInner (derivWithin T (Icc a b) t) (N t) from funext fun t ↦ dualCurvature_def a b γ t]
      exact ((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.comp_continuousOn
        (((hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab).inv fun t ht ↦
          (hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht).ne').continuousOn)).mul
        (continuousOn_dualInner (hT_smooth.derivWithin (uniqueDiffOn_Icc hab)
          top_add_one_le_infty).continuousOn hN_smooth.continuousOn)
    have hdγ_in := continuousOn_dualInner (continuousOn_const (c := u))
      (hγ.contDiffOn.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty).continuousOn
    exact (continuousOn_pi.mpr fun i ↦ ((continuousOn_const.mul hpot1).mul hdγ_in).mul
      (continuousOn_pi.mp hT_smooth.continuousOn i)).add (continuousOn_pi.mpr fun i ↦
        hpotγ_smooth.continuousOn.mul ((((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.comp_continuousOn
          (hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab).continuousOn).mul
            hκ_cont).mul (continuousOn_pi.mp hN_smooth.continuousOn i)))
  have hint_b : IntervalIntegrable (fun t ↦
      dualRpow (dualInner u (γ t)) α * dualInner (T t) (derivWithin η (Icc a b) t)) volume a b :=
    (hpotγ_smooth.continuousOn.mul (continuousOn_dualInner hT_smooth.continuousOn
      (hη_smooth.derivWithin (uniqueDiffOn_Icc hab)
        top_add_one_le_infty).continuousOn)).intervalIntegrable_of_Icc hab.le
  have hint_F : IntervalIntegrable (fun t ↦ dualInner (F' t) (η t)) volume a b :=
    (continuousOn_dualInner hF'_cont hη_smooth.continuousOn).intervalIntegrable_of_Icc hab.le
  have hibp : (∫ t in a..b, dualRpow (dualInner u (γ t)) α *
        dualInner (T t) (derivWithin η (Icc a b) t)) = -∫ t in a..b, dualInner (F' t) (η t) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (continuousOn_dualInner hF_smooth.continuousOn hη_smooth.continuousOn) (fun t ht ↦ by
        have htI := Ioo_subset_Icc_self ht
        have hpair := hasDerivWithinAt_dualInner (hF_deriv t htI)
          ((hη_smooth t htI).differentiableWithinAt infty_ne_zero).hasDerivWithinAt
        rw [dualInner_dualSmul_left] at hpair; exact hpair.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hint_F.add hint_b)
    rw [show deriv (fun ρ ↦ Γ ρ b) 0 = η b from rfl, show deriv (fun ρ ↦ Γ ρ a) 0 = η a from rfl,
      hηa, hηb, dualInner_zero_right, dualInner_zero_right, sub_self,
      intervalIntegral.integral_add hint_F hint_b] at hftc
    exact eq_neg_of_add_eq_zero_right hftc
  have hg₀_deriv : ∀ t ∈ Icc a b, deriv (fun ρ ↦ g₀ ρ t) 0 =
      (TrivSqZeroExt.inl α * dualRpow (dualInner u (γ t)) (α - 1) * dualInner u (η t)) *
          TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ +
        dualRpow (dualInner u (γ t)) α * dualInner (T t) (derivWithin η (Icc a b) t) := by
    intro t ht
    have hpu : 0 < (dualInner u (γ t)).fst := by
      rw [fst_dualInner, real_inner_comm]; exact hpos t ht
    have hΓ0 : Γ 0 t = γ t := hΓ.1 t ht
    have hΓ'_0 : derivWithin (Γ 0) (Icc a b) t = derivWithin γ (Icc a b) t :=
      derivWithin_congr (fun s hs ↦ hΓ.1 s hs) hΓ0
    have hΓr'_0 : derivWithin (Γ_real 0) (Icc a b) t = derivWithin ψ (Icc a b) t :=
      derivWithin_congr (fun s hs ↦ congrArg realPart (hΓ.1 s hs)) (congrArg realPart hΓ0)
    have hpot_rho : HasDerivAt (fun ρ ↦ dualRpow (dualInner u (Γ ρ t)) α)
        (TrivSqZeroExt.inl α * dualRpow (dualInner u (γ t)) (α - 1) * dualInner u (η t)) 0 := by
      have hi := hasDerivAt_dualInner (hasDerivAt_const 0 u)
        (hasDerivAt_param_rho_deriv hδ' hsmooth' ht)
      simp only [dualInner_zero_left, zero_add, hΓ0] at hi
      simpa only [hΓ0] using hasDerivAt_dualRpow (g := fun ρ ↦ dualInner u (Γ ρ t))
        (by rw [hΓ0]; exact hpu) hi α
    have hnorm_rho : HasDerivAt (fun ρ ↦ TrivSqZeroExt.inl ‖derivWithin (Γ_real ρ) (Icc a b) t‖)
        (dualInner (T t) (derivWithin η (Icc a b) t)) 0 := by
      have hsq_eq : (fun ρ ↦ dualInner (derivWithin (Γ ρ) (Icc a b) t)
          (derivWithin (Γ ρ) (Icc a b) t)) =ᶠ[nhds 0]
          fun ρ ↦ TrivSqZeroExt.inl (‖derivWithin (Γ_real ρ) (Icc a b) t‖ ^ 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds h0] with ρ hρ
        have hadm := (hprop' ρ hρ).2.2
        have hne : realPart (derivWithin (Γ ρ) (Icc a b) t) ≠ 0 := by
          rw [realPart_derivWithin hab hadm.contDiffOn ht]
          exact hadm.derivWithin_realPart_ne_zero ht
        rw [← dualNorm_sq_eq_dualInner_self hne, hadm.dualNorm_derivWithin hab ht, sq,
          ← TrivSqZeroExt.inl_mul, ← sq]
      have hnorm_r : HasDerivAt (fun ρ ↦ ‖derivWithin (Γ_real ρ) (Icc a b) t‖)
          (deriv (fun ρ ↦ ‖derivWithin (Γ_real ρ) (Icc a b) t‖) 0) 0 := by
        have hd := (((hnorm_smooth (0, t) ⟨h0, ht⟩).differentiableWithinAt
          infty_ne_zero).hasFDerivWithinAt.comp_hasDerivWithinAt 0
          ((hasDerivWithinAt_id (0 : ℝ) (Ioo (-δ') δ')).prodMk
            (hasDerivWithinAt_const (0 : ℝ) (Ioo (-δ') δ') t))
          (by intro _ hr; exact ⟨hr, ht⟩)).hasDerivAt (isOpen_Ioo.mem_nhds h0)
        exact hd.congr_deriv hd.deriv.symm
      have hlhs : HasDerivAt (fun ρ ↦ dualInner (derivWithin (Γ ρ) (Icc a b) t)
          (derivWithin (Γ ρ) (Icc a b) t))
          ((2 : ℝ) • dualInner (derivWithin γ (Icc a b) t) (derivWithin η (Icc a b) t)) 0 := by
        have hΓ'_rho := hasDerivAt_param_derivWithin_zero hab hδ' hsmooth' ht
        have h := hasDerivAt_dualInner hΓ'_rho hΓ'_rho
        rwa [hΓ'_0, dualInner_comm (derivWithin η (Icc a b) t) (derivWithin γ (Icc a b) t),
          ← two_smul ℝ] at h
      have hrhs : HasDerivAt (fun ρ ↦ TrivSqZeroExt.inl (M := ℝ)
          (‖derivWithin (Γ_real ρ) (Icc a b) t‖ ^ 2)) (TrivSqZeroExt.inl (M := ℝ)
          (2 * ‖derivWithin ψ (Icc a b) t‖ *
            deriv (fun ρ ↦ ‖derivWithin (Γ_real ρ) (Icc a b) t‖) 0)) 0 := by
        have hsq := hnorm_r.pow 2; rw [hΓr'_0, pow_one] at hsq
        exact ((TrivSqZeroExt.inlCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hsq).congr_deriv
          (by simp only [TrivSqZeroExt.inlCLM_apply]; congr 1)
      have hsc_in := congrArg (fun x : DualNumber ℝ ↦ TrivSqZeroExt.inl (2⁻¹ : ℝ) *
        (TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖⁻¹ * x))
        ((hlhs.congr_of_eventuallyEq hsq_eq.symm).unique hrhs)
      have h2_inl : TrivSqZeroExt.inl (2⁻¹ : ℝ) * (TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖⁻¹ *
            ((2 : ℝ) • dualInner (derivWithin γ (Icc a b) t) (derivWithin η (Icc a b) t))) =
          dualInner (T t) (derivWithin η (Icc a b) t) := by
        rw [show T t = ‖derivWithin ψ (Icc a b) t‖⁻¹ • derivWithin γ (Icc a b) t from
          dualUnitTangent_def a b γ t, dualInner_smul_left]; ext <;> simp [smul_eq_mul]
      have h2_rhs : TrivSqZeroExt.inl (M := ℝ) (2⁻¹ : ℝ) * (TrivSqZeroExt.inl
            ‖derivWithin ψ (Icc a b) t‖⁻¹ * TrivSqZeroExt.inl (2 * ‖derivWithin ψ (Icc a b) t‖ *
              deriv (fun ρ ↦ ‖derivWithin (Γ_real ρ) (Icc a b) t‖) 0)) =
          TrivSqZeroExt.inl (deriv (fun ρ ↦ ‖derivWithin (Γ_real ρ) (Icc a b) t‖) 0) := by
        rw [← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_mul]; congr 1
        have hpos_n := (hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht).ne'
        dsimp only [ψ] at *; field_simp [hpos_n]
      have hinl : HasDerivAt (fun ρ ↦ TrivSqZeroExt.inl ‖derivWithin (Γ_real ρ) (Icc a b) t‖)
          (TrivSqZeroExt.inl (deriv (fun ρ ↦ ‖derivWithin (Γ_real ρ) (Icc a b) t‖) 0)) 0 :=
        (TrivSqZeroExt.inlCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hnorm_r
      rw [← h2_rhs, ← hsc_in, h2_inl] at hinl; exact hinl
    have hm := (hpot_rho.mul hnorm_rho).deriv
    change deriv (fun ρ ↦ g₀ ρ t) 0 = _ at hm; simpa only [hΓ0, hΓr'_0] using hm
  have hint_a : IntervalIntegrable (fun t ↦
      (TrivSqZeroExt.inl α * dualRpow (dualInner u (γ t)) (α - 1) * dualInner u (η t)) *
        TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖) volume a b :=
    (((continuousOn_const.mul (continuousOn_dualRpow_curve (continuousOn_dualInner
      continuousOn_const hγ.contDiffOn.continuousOn) (fun t ht ↦ by
        rw [fst_dualInner, real_inner_comm]; exact hpos t ht) (α - 1))).mul
      (continuousOn_dualInner continuousOn_const hη_smooth.continuousOn)).mul
        ((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.comp_continuousOn
          (hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin
            hab).continuousOn)).intervalIntegrable_of_Icc hab.le
  have htot_eq : (∫ t in a..b, deriv (fun ρ ↦ g₀ ρ t) 0) =
      ∫ t in a..b, TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ * dualRpow (dualInner u (γ t)) α *
          (TrivSqZeroExt.inl α * (dualInner (N t) u * (dualInner (γ t) u)⁻¹) - κ t) *
          dualInner (N t) (η t) := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ hg₀_deriv t (uIcc_of_le hab.le ▸ ht)),
      intervalIntegral.integral_add hint_a hint_b, hibp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hint_a hint_F]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hab.le] at ht
    have hpu : 0 < (dualInner (γ t) u).fst := by rw [fst_dualInner]; exact hpos t ht
    have hpow : dualRpow (dualInner u (γ t)) (α - 1) =
        dualRpow (dualInner u (γ t)) α * (dualInner (γ t) u)⁻¹ := by
      have hid := dualRpow_mul_self_sub_one (by rwa [dualInner_comm] at hpu) α
      calc dualRpow (dualInner u (γ t)) (α - 1)
          = dualRpow (dualInner u (γ t)) (α - 1) * (dualInner (γ t) u * (dualInner (γ t) u)⁻¹) :=
            by rw [dualNumber_mul_inv_cancel hpu.ne', mul_one]
        _ = (dualRpow (dualInner u (γ t)) (α - 1) * dualInner u (γ t)) *
              (dualInner (γ t) u)⁻¹ := by rw [dualInner_comm (γ t) u, mul_assoc]
        _ = dualRpow (dualInner u (γ t)) α * (dualInner (γ t) u)⁻¹ := by rw [hid]
    have hγ'_eq : derivWithin γ (Icc a b) t =
        TrivSqZeroExt.inl (M := ℝ) ‖derivWithin ψ (Icc a b) t‖ • T t := by
      have h1 : derivWithin γ (Icc a b) t = ‖derivWithin ψ (Icc a b) t‖ • T t := by
        dsimp only [T]; rw [dualUnitTangent_def, smul_smul,
          mul_inv_cancel₀ (hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht).ne', one_smul]
      rw [h1]; funext i; ext <;> simp [smul_eq_mul]
    have hu_inner : dualInner u (η t) =
        dualInner (T t) u * dualInner (T t) (η t) + dualInner (N t) u * dualInner (N t) (η t) := by
      conv_lhs => rw [(hγ.isUnitDualVec_dualUnitTangent hab ht).orthonormal_expansion u]
      simp only [dualInner_add_left, dualInner_dualSmul_left, dualUnitNormal_def, T, N]
    have hγ'u : dualInner u (derivWithin γ (Icc a b) t) =
        TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ * dualInner (T t) u := by
      conv_lhs => rw [hγ'_eq]
      rw [dualInner_dualSmul_right, dualInner_comm u (T t)]
    dsimp only [F']
    rw [dualInner_add_left, dualInner_dualSmul_left, dualInner_dualSmul_left,
      dualInner_dualSmul_left, hu_inner, hγ'u, hpow]; ring
  dsimp only [ψ, T, N, κ] at htot_eq; rw [htot_eq] at hunder; exact hunder

/-- **Unconditional sufficiency of the dual curvature equation**:
for any $\alpha \in \mathbb{R}$ and any admissible curve $\gamma : [a, b] \to \mathbb{D}^2$ with
$\mathrm{Re}(\gamma([a, b])) \subset \mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$, if
$\kappa_\gamma(t) = \alpha \langle N_\gamma(t), \mathbf{u} \rangle / \langle \gamma(t),
\mathbf{u} \rangle$ for all $t \in [a, b]$, then $\gamma$ is a dual $\alpha$-catenary on
$[a, b]$ in direction $\mathbf{u}$. -/
theorem isDualAlphaCatenaryOn_of_curvature_eq {u : DualPlane} {α a b : ℝ} (hab : a < b)
    (hu : IsUnitDualVec u) {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    (hpos : ∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u))
    (hcurv : ∀ t ∈ Set.Icc a b, dualCurvature a b γ t =
      TrivSqZeroExt.inl α * (dualInner (dualUnitNormal a b γ t) u * (dualInner (γ t) u)⁻¹)) :
    IsDualAlphaCatenaryOn u α a b γ := by
  refine ⟨hγ, hpos, fun Γ hΓ ↦ ?_⟩
  have hfv := hasDerivAt_dualAlphaEnergy_variation (α := α) hab hu hγ hpos hΓ
  have hint0 : (∫ t in a..b, TrivSqZeroExt.inl ‖derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t‖ *
      dualRpow (dualInner u (γ t)) α * (TrivSqZeroExt.inl α *
        (dualInner (dualUnitNormal a b γ t) u * (dualInner (γ t) u)⁻¹) - dualCurvature a b γ t) *
      dualInner (dualUnitNormal a b γ t) (deriv (fun ρ ↦ Γ ρ t) 0)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := DualNumber ℝ)]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hab.le] at ht; simp [hcurv t ht]
  rwa [hint0] at hfv

end Papers.arxiv_2603_02107
