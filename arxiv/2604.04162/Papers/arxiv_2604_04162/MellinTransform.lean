module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.TransitionFinitePoles
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# The Mellin Transform Formulation of Measure Transitions

This module formalizes Remark 3.5 ("The Mellin Transform",
`Revised_Laplace_ghosts.tex`, L419–427) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):

- Midpoint normalization on $(0, +\infty)$ (`IsMellinMidpointNormalized`), the integrated-by-parts
  Riemann–Stieltjes Mellin integral `riemannStieltjesMellin`, improper convergence predicates
  `HasMellinStieltjes`, `HasMellinStieltjesOnStrip`, and `HasImproperMellin`, and exact change of
  variables $x = e^{-t}$ ($t = \log(1/x)$) linking them to `BilateralLaplace` and Mathlib's
  `mellin` / `HasMellin`.
- Mellin pairs `IsMellinPair` and absolutely continuous Mellin pairs `IsAbsContMellinPair` on a
  vertical strip $\Omega_{a, b}$ with separatrix $\mathrm{Re}\,s = c$, together with equivalences
  to `IsLaplacePair` and `IsAbsContLaplacePair` and the primitive embedding
  `IsAbsContMellinPair.toIsMellinPair`.
- The finite-pole Mellin transition formulas (`cor_finitepoles_mellin`,
  `cor_finitepoles_mellin_of_separatrix`, `lem_transitionforfinite_mellin_ae`,
  `lem_transitionforfinite_mellin_of_continuousAt`, `lem_transitionforfinite_mellin`) and a
  non-vacuity instantiation on $F(s) = 1 / s$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Remark ("The Mellin Transform", L419–427): `IsMellinMidpointNormalized`,
    `riemannStieltjesMellin`, `HasMellinStieltjes`, `HasMellinStieltjesOnStrip`,
    `HasImproperMellin`, `IsMellinPair`, `IsAbsContMellinPair`,
    `isMellinPair_iff_isLaplacePair`, `isAbsContMellinPair_iff_isAbsContLaplacePair`,
    `cor_finitepoles_mellin`, `lem_transitionforfinite_mellin`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Exponential–Logarithm Change-of-Variables Helpers -/

private lemma exp_neg_log_one_div {x : ℝ} (hx : 0 < x) :
    Real.exp (-Real.log (1 / x)) = x := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hx]

private lemma log_one_div_exp_neg (t : ℝ) :
    Real.log (1 / Real.exp (-t)) = t := by
  rw [one_div, Real.exp_neg, inv_inv, Real.log_exp]

private lemma ofReal_cpow_eq_cexp_log_one_div {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = Complex.exp (-s * (Real.log (1 / x) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'),
    ← Complex.ofReal_log hx.le, one_div, Real.log_inv, Complex.ofReal_neg]
  congr 1
  ring

private lemma ofReal_cpow_neg_eq_cexp_log_one_div {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) = Complex.exp (s * (Real.log (1 / x) : ℂ)) := by
  simpa using ofReal_cpow_eq_cexp_log_one_div hx (-s)

private lemma exp_neg_cpow_eq_cexp (t : ℝ) (s : ℂ) :
    (Real.exp (-t) : ℂ) ^ s = Complex.exp (-s * (t : ℂ)) := by
  rw [ofReal_cpow_eq_cexp_log_one_div (Real.exp_pos (-t)) s, log_one_div_exp_neg]

private lemma exp_neg_mul_cpow_sub_one (t : ℝ) (s : ℂ) :
    (Real.exp (-t) : ℂ) * (Real.exp (-t) : ℂ) ^ (s - 1) = Complex.exp (-s * (t : ℂ)) := by
  rw [exp_neg_cpow_eq_cexp t (s - 1), Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integral_comp_exp_neg_sub_one (g : ℝ → ℂ) (s : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, (x : ℂ) ^ (s - 1) * g x =
      ∫ t in Real.log (1 / b)..Real.log (1 / a),
        Complex.exp (-s * (t : ℂ)) * g (Real.exp (-t)) := by
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := Real.log (1 / b)) (b := Real.log (1 / a))
    (f := fun t : ℝ ↦ Real.exp (-t)) (f' := fun t : ℝ ↦ -Real.exp (-t))
    (g := fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * g x)
    (by fun_prop)
    (fun t _ ↦ by simpa [mul_neg, mul_one] using (hasDerivAt_neg t).exp)
    (fun t _ ↦ neg_nonpos.2 (Real.exp_pos _).le)
  rw [exp_neg_log_one_div hb, exp_neg_log_one_div ha, intervalIntegral.integral_symm a b] at hsub
  simp only [Function.comp_apply] at hsub
  have hcongr :
      ∫ t in Real.log (1 / b)..Real.log (1 / a),
          (-Real.exp (-t)) • ((Real.exp (-t) : ℂ) ^ (s - 1) * g (Real.exp (-t))) =
        -∫ t in Real.log (1 / b)..Real.log (1 / a),
          Complex.exp (-s * (t : ℂ)) * g (Real.exp (-t)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_neg, neg_mul, ← mul_assoc,
      exp_neg_mul_cpow_sub_one t s]
  rw [hcongr] at hsub
  exact (neg_inj.1 hsub).symm

private lemma integral_cexp_comp_exp_neg (g : ℝ → ℂ) (s : ℂ) (A B : ℝ) :
    ∫ t in A..B, Complex.exp (-s * (t : ℂ)) * g (Real.exp (-t)) =
      ∫ x in Real.exp (-B)..Real.exp (-A), (x : ℂ) ^ (s - 1) * g x := by
  have h := integral_comp_exp_neg_sub_one g s (Real.exp_pos (-B)) (Real.exp_pos (-A))
  rw [log_one_div_exp_neg, log_one_div_exp_neg] at h
  exact h.symm

private lemma tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.log (1 / x)) (𝓝[>] 0) atTop :=
  (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun x ↦ by
    dsimp only [Function.comp_apply]; rw [one_div]

private lemma tendsto_log_one_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (1 / x)) atTop atBot :=
  (Real.tendsto_log_nhdsGT_zero.comp tendsto_inv_atTop_nhdsGT_zero).congr fun x ↦ by
    dsimp only [Function.comp_apply]; rw [one_div]

private lemma tendsto_exp_neg_atTop_nhdsGT :
    Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝[>] 0) :=
  Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot

private lemma tendsto_exp_neg_atBot_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-t)) atBot atTop :=
  Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop

/-! ### Midpoint Normalization and Riemann–Stieltjes Mellin Transform on `(0, ∞)` -/

/-- A determining function $\beta : \mathbb{R} \to \mathbb{C}$ is *Mellin midpoint-normalized* on
$(0, +\infty)$ if $\beta(1) = 0$ and $\beta(x) = \frac{1}{2}(\beta(x+) + \beta(x-))$ for every
$x > 0$ (corresponding to $\mu(t) = -\beta(e^{-t})$ being midpoint-normalized on $\mathbb{R}$). -/
def IsMellinMidpointNormalized (β : ℝ → ℂ) : Prop :=
  β 1 = 0 ∧ ∀ x : ℝ, 0 < x → β x = (2⁻¹ : ℝ) • (Function.rightLim β x + Function.leftLim β x)

/-- Unfolding characterization of `IsMellinMidpointNormalized`. -/
theorem isMellinMidpointNormalized_iff (β : ℝ → ℂ) :
    IsMellinMidpointNormalized β ↔
      β 1 = 0 ∧ ∀ x : ℝ, 0 < x →
        β x = (2⁻¹ : ℝ) • (Function.rightLim β x + Function.leftLim β x) :=
  Iff.rfl

/-- Projection to $\beta(1) = 0$ from `IsMellinMidpointNormalized`. -/
theorem IsMellinMidpointNormalized.one {β : ℝ → ℂ} (h : IsMellinMidpointNormalized β) :
    β 1 = 0 :=
  h.1

/-- Projection to the midpoint identity on $(0, +\infty)$ from `IsMellinMidpointNormalized`. -/
theorem IsMellinMidpointNormalized.apply_eq {β : ℝ → ℂ} (h : IsMellinMidpointNormalized β)
    {x : ℝ} (hx : 0 < x) :
    β x = (2⁻¹ : ℝ) • (Function.rightLim β x + Function.leftLim β x) :=
  h.2 x hx

/-- The integrated-by-parts complex Riemann–Stieltjes Mellin integral
$\int_a^b x^s \, d\beta(x) = b^s \beta(b) - a^s \beta(a) - s \int_a^b x^{s-1} \beta(x)\,dx$. -/
noncomputable def riemannStieltjesMellin (β : ℝ → ℂ) (s : ℂ) (a b : ℝ) : ℂ :=
  (b : ℂ) ^ s * β b - (a : ℂ) ^ s * β a - s * ∫ x in a..b, (x : ℂ) ^ (s - 1) * β x

/-- Function-level unfolding of `riemannStieltjesMellin`. -/
theorem riemannStieltjesMellin_def (β : ℝ → ℂ) (s : ℂ) :
    riemannStieltjesMellin β s = fun a b : ℝ ↦
      (b : ℂ) ^ s * β b - (a : ℂ) ^ s * β a - s * ∫ x in a..b, (x : ℂ) ^ (s - 1) * β x := by
  unfold riemannStieltjesMellin
  rfl

/-- Pointwise evaluation of `riemannStieltjesMellin`. -/
@[simp, grind =]
theorem riemannStieltjesMellin_apply (β : ℝ → ℂ) (s : ℂ) (a b : ℝ) :
    riemannStieltjesMellin β s a b =
      (b : ℂ) ^ s * β b - (a : ℂ) ^ s * β a - s * ∫ x in a..b, (x : ℂ) ^ (s - 1) * β x := by
  unfold riemannStieltjesMellin
  rfl

/-- Change-of-variables identity equating `riemannStieltjesMellin β s a b` (for $a, b > 0$) with
`BilateralLaplace.riemannStieltjesCExp (fun t ↦ -β (Real.exp (-t))) s (Real.log (1 / b))
(Real.log (1 / a))`. -/
theorem riemannStieltjesMellin_eq_riemannStieltjesCExp (β : ℝ → ℂ) (s : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    riemannStieltjesMellin β s a b =
      BilateralLaplace.riemannStieltjesCExp (fun t ↦ -β (Real.exp (-t))) s
        (Real.log (1 / b)) (Real.log (1 / a)) := by
  simp only [riemannStieltjesMellin_apply, BilateralLaplace.riemannStieltjesCExp_apply]
  have hint := integral_comp_exp_neg_sub_one β s ha hb
  have hneg : ∫ t in Real.log (1 / b)..Real.log (1 / a),
      Complex.exp (-s * (t : ℂ)) * (-β (Real.exp (-t))) =
      -∫ x in a..b, (x : ℂ) ^ (s - 1) * β x := by
    rw [hint, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hba : Complex.exp (-s * (Real.log (1 / a) : ℂ)) * (-β (Real.exp (-Real.log (1 / a)))) =
      -((a : ℂ) ^ s * β a) := by
    rw [← ofReal_cpow_eq_cexp_log_one_div ha s, exp_neg_log_one_div ha]
    ring
  have hbb : Complex.exp (-s * (Real.log (1 / b) : ℂ)) * (-β (Real.exp (-Real.log (1 / b)))) =
      -((b : ℂ) ^ s * β b) := by
    rw [← ofReal_cpow_eq_cexp_log_one_div hb s, exp_neg_log_one_div hb]
    ring
  rw [hba, hbb, hneg]
  ring

/-- Inverse change-of-variables identity expressing `BilateralLaplace.riemannStieltjesCExp μ s A B`
in terms of `riemannStieltjesMellin` for $\beta(x) = -\mu(\log(1/x))$. -/
theorem riemannStieltjesCExp_eq_riemannStieltjesMellin (μ : ℝ → ℂ) (s : ℂ) (A B : ℝ) :
    BilateralLaplace.riemannStieltjesCExp μ s A B =
      riemannStieltjesMellin (fun x ↦ -μ (Real.log (1 / x))) s
        (Real.exp (-B)) (Real.exp (-A)) := by
  have h := riemannStieltjesMellin_eq_riemannStieltjesCExp
    (fun x ↦ -μ (Real.log (1 / x))) s (Real.exp_pos (-B)) (Real.exp_pos (-A))
  simp only [log_one_div_exp_neg, neg_neg] at h
  exact h.symm

/-- Improper Riemann–Stieltjes Mellin convergence:
$\int_a^b x^s\,d\beta(x) \to L$ as $a \to 0^+$ and $b \to +\infty$ independently. -/
def HasMellinStieltjes (β : ℝ → ℂ) (s L : ℂ) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ riemannStieltjesMellin β s p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L)

/-- Definitional characterization of `HasMellinStieltjes`. -/
@[simp, grind =]
theorem hasMellinStieltjes_iff (β : ℝ → ℂ) (s L : ℂ) :
    HasMellinStieltjes β s L ↔
      Tendsto (fun p : ℝ × ℝ ↦ riemannStieltjesMellin β s p.1 p.2)
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L) :=
  Iff.rfl

/-- Uniqueness of the limit of `HasMellinStieltjes`. -/
theorem HasMellinStieltjes.unique {β : ℝ → ℂ} {s L₁ L₂ : ℂ}
    (h₁ : HasMellinStieltjes β s L₁) (h₂ : HasMellinStieltjes β s L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- $F$ is the Riemann–Stieltjes Mellin transform of $\beta$ on the open vertical strip
$\Omega_{a, b} = \{s \in \mathbb{C} : a < \mathrm{Re}\,s < b\}$. -/
def HasMellinStieltjesOnStrip (β : ℝ → ℂ) (a b : EReal) (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, a < (s.re : EReal) → (s.re : EReal) < b → HasMellinStieltjes β s (F s)

/-- Unfolding characterization of `HasMellinStieltjesOnStrip`. -/
theorem hasMellinStieltjesOnStrip_iff (β : ℝ → ℂ) (a b : EReal) (F : ℂ → ℂ) :
    HasMellinStieltjesOnStrip β a b F ↔
      ∀ s : ℂ, a < (s.re : EReal) → (s.re : EReal) < b → HasMellinStieltjes β s (F s) :=
  Iff.rfl

/-- Evaluation of `HasMellinStieltjesOnStrip` at an interior point. -/
theorem HasMellinStieltjesOnStrip.apply {β : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hF : HasMellinStieltjesOnStrip β a b F) {s : ℂ} (ha : a < (s.re : EReal))
    (hb : (s.re : EReal) < b) : HasMellinStieltjes β s (F s) :=
  hF s ha hb

/-- Improper Mellin integral convergence:
$\int_a^b x^{s-1} g(x)\,dx \to L$ as $a \to 0^+$ and $b \to +\infty$ independently. -/
def HasImproperMellin (g : ℝ → ℂ) (s L : ℂ) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, (x : ℂ) ^ (s - 1) * g x)
    (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L)

/-- Definitional characterization of `HasImproperMellin`. -/
@[simp, grind =]
theorem hasImproperMellin_iff (g : ℝ → ℂ) (s L : ℂ) :
    HasImproperMellin g s L ↔
      Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, (x : ℂ) ^ (s - 1) * g x)
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 L) :=
  Iff.rfl

/-- Uniqueness of the limit of `HasImproperMellin`. -/
theorem HasImproperMellin.unique {g : ℝ → ℂ} {s L₁ L₂ : ℂ}
    (h₁ : HasImproperMellin g s L₁) (h₂ : HasImproperMellin g s L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Mathlib's Lebesgue Mellin convergence `HasMellin g s L` implies improper convergence
`HasImproperMellin g s L`. -/
theorem HasMellin.hasImproperMellin {g : ℝ → ℂ} {s L : ℂ} (hg : HasMellin g s L) :
    HasImproperMellin g s L := by
  let l : Filter (ℝ × ℝ) := 𝓝[>] (0 : ℝ) ×ˢ atTop
  let φ : ℝ × ℝ → Set ℝ := fun p ↦ Ioc p.1 p.2
  have hφ : AECover (volume.restrict (Ioi (0 : ℝ))) l φ :=
    { measurableSet := fun _ ↦ measurableSet_Ioc
      ae_eventually_mem := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have h1 : ∀ᶠ p : ℝ × ℝ in l, p.1 < x :=
          ((tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := atTop)).mono_right nhdsWithin_le_nhds).eventually
            (eventually_lt_nhds hx)
        have h2 : ∀ᶠ p : ℝ × ℝ in l, x ≤ p.2 :=
          (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := atTop)).eventually (eventually_ge_atTop x)
        filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩ }
  have hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * g x) (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul] using hg.1
  have htend := hφ.integral_tendsto_of_countably_generated hint
  have heq : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * g x = L := by
    simpa only [mellin, smul_eq_mul] using hg.2
  rw [heq] at htend
  refine htend.congr' ?_
  have hp1 : ∀ᶠ p : ℝ × ℝ in l, 0 < p.1 :=
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := atTop)).eventually self_mem_nhdsWithin
  have hp1' : ∀ᶠ p : ℝ × ℝ in l, p.1 < 1 :=
    ((tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := atTop)).mono_right nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds zero_lt_one)
  have hp2 : ∀ᶠ p : ℝ × ℝ in l, 1 ≤ p.2 :=
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := atTop)).eventually (eventually_ge_atTop 1)
  filter_upwards [hp1, hp1', hp2] with p h01 h11 h12
  have hle : p.1 ≤ p.2 := h11.le.trans h12
  have hsub : Ioc p.1 p.2 ⊆ Ioi 0 := fun x hx ↦ h01.trans hx.1
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub,
    ← intervalIntegral.integral_of_le hle]

/-- If $t \mapsto e^{-s t} f(t)$ is Lebesgue integrable on $\mathbb{R}$, then
$x \mapsto f(\log(1/x))$ has Mathlib Mellin transform $\int_{\mathbb{R}} e^{-s t} f(t)\,dt$ at $s$.
-/
theorem hasMellin_of_integrable_laplace {f : ℝ → ℂ} {s : ℂ}
    (hf : Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t) volume) :
    HasMellin (fun x : ℝ ↦ f (Real.log (1 / x))) s
      (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * f t) := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let φ' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hφ_deriv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt φ (φ' t) univ t := fun t _ ↦
    (by simpa [φ, φ', mul_neg, mul_one] using (hasDerivAt_neg t).exp :
      HasDerivAt φ (φ' t) t).hasDerivWithinAt
  have hφ_anti : AntitoneOn φ univ := fun x _ y _ hxy ↦ Real.exp_le_exp.2 (neg_le_neg hxy)
  have hφ_img : φ '' univ = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_Ioi, φ]
    exact ⟨by rintro ⟨t, rfl⟩; exact Real.exp_pos _,
      fun hx ↦ ⟨Real.log (1 / x), exp_neg_log_one_div hx⟩⟩
  have h_integrand_eq :
      (fun t : ℝ ↦ (-φ' t) • ((φ t : ℂ) ^ (s - 1) • f (Real.log (1 / φ t)))) =
        fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f t := by
    ext t
    simp only [φ, φ', neg_neg, Complex.real_smul, smul_eq_mul, log_one_div_exp_neg,
      ← mul_assoc, exp_neg_mul_cpow_sub_one t s]
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent, ← hφ_img,
      integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn MeasurableSet.univ hφ_deriv
        hφ_anti,
      h_integrand_eq, integrableOn_univ]
    exact hf
  · rw [mellin, ← hφ_img,
      integral_image_eq_integral_deriv_smul_of_antitoneOn MeasurableSet.univ hφ_deriv hφ_anti,
      h_integrand_eq, setIntegral_univ]

/-- Equivalence between `HasMellinStieltjes β s L` and bilateral Laplace–Stieltjes convergence of
$t \mapsto -\beta(e^{-t})$ at $s$. -/
theorem hasMellinStieltjes_iff_hasBilateralLaplace (β : ℝ → ℂ) (s L : ℂ) :
    HasMellinStieltjes β s L ↔
      BilateralLaplace.HasBilateralLaplace (fun t ↦ -β (Real.exp (-t))) s L := by
  constructor
  · intro h
    have hmap : Tendsto (fun q : ℝ × ℝ ↦ (Real.exp (-q.2), Real.exp (-q.1)))
        (atBot ×ˢ atTop) (𝓝[>] (0 : ℝ) ×ˢ atTop) :=
      (tendsto_exp_neg_atTop_nhdsGT.comp tendsto_snd).prodMk
        (tendsto_exp_neg_atBot_atTop.comp tendsto_fst)
    rw [BilateralLaplace.hasBilateralLaplace_iff]
    refine (h.comp hmap).congr fun q ↦ ?_
    dsimp only [Function.comp_apply]
    rw [riemannStieltjesMellin_eq_riemannStieltjesCExp β s (Real.exp_pos _) (Real.exp_pos _),
      log_one_div_exp_neg, log_one_div_exp_neg]
  · intro h
    rw [BilateralLaplace.hasBilateralLaplace_iff] at h
    have hmap : Tendsto (fun p : ℝ × ℝ ↦ (Real.log (1 / p.2), Real.log (1 / p.1)))
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (atBot ×ˢ atTop) :=
      (tendsto_log_one_div_atTop.comp tendsto_snd).prodMk
        (tendsto_log_one_div_nhdsGT_zero.comp tendsto_fst)
    refine (h.comp hmap).congr' ?_
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      tendsto_snd.eventually (eventually_gt_atTop (0 : ℝ))] with p hp1 hp2
    exact (riemannStieltjesMellin_eq_riemannStieltjesCExp β s hp1 hp2).symm

/-- Equivalence between `HasMellinStieltjes` for $\beta(x) = -\mu(\log(1/x))$ and
`BilateralLaplace.HasBilateralLaplace μ s L`. -/
theorem hasMellinStieltjes_of_laplace_iff (μ : ℝ → ℂ) (s L : ℂ) :
    HasMellinStieltjes (fun x ↦ -μ (Real.log (1 / x))) s L ↔
      BilateralLaplace.HasBilateralLaplace μ s L := by
  have h := hasMellinStieltjes_iff_hasBilateralLaplace (fun x ↦ -μ (Real.log (1 / x))) s L
  simpa only [log_one_div_exp_neg, neg_neg] using h

/-- Equivalence between improper Mellin convergence of $g$ at $s$ and improper bilateral Laplace
convergence of $t \mapsto g(e^{-t})$ at $s$. -/
theorem hasImproperMellin_iff_tendsto_laplace (g : ℝ → ℂ) (s L : ℂ) :
    HasImproperMellin g s L ↔
      Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * (t : ℂ)) * g (Real.exp (-t)))
        (atBot ×ˢ atTop) (𝓝 L) := by
  constructor
  · intro h
    have hmap : Tendsto (fun q : ℝ × ℝ ↦ (Real.exp (-q.2), Real.exp (-q.1)))
        (atBot ×ˢ atTop) (𝓝[>] (0 : ℝ) ×ˢ atTop) :=
      (tendsto_exp_neg_atTop_nhdsGT.comp tendsto_snd).prodMk
        (tendsto_exp_neg_atBot_atTop.comp tendsto_fst)
    exact (h.comp hmap).congr fun q ↦ (integral_cexp_comp_exp_neg g s q.1 q.2).symm
  · intro h
    have hmap : Tendsto (fun p : ℝ × ℝ ↦ (Real.log (1 / p.2), Real.log (1 / p.1)))
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (atBot ×ˢ atTop) :=
      (tendsto_log_one_div_atTop.comp tendsto_snd).prodMk
        (tendsto_log_one_div_nhdsGT_zero.comp tendsto_fst)
    refine (h.comp hmap).congr' ?_
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      tendsto_snd.eventually (eventually_gt_atTop (0 : ℝ))] with p hp1 hp2
    exact (integral_comp_exp_neg_sub_one g s hp1 hp2).symm

/-- Equivalence between improper Mellin convergence of $x \mapsto f(\log(1/x))$ and improper
bilateral Laplace convergence of $f$ at $s$. -/
theorem hasImproperMellin_of_laplace_iff (f : ℝ → ℂ) (s L : ℂ) :
    HasImproperMellin (fun x ↦ f (Real.log (1 / x))) s L ↔
      Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * (t : ℂ)) * f t)
        (atBot ×ˢ atTop) (𝓝 L) := by
  have h := hasImproperMellin_iff_tendsto_laplace (fun x ↦ f (Real.log (1 / x))) s L
  simpa only [log_one_div_exp_neg] using h

/-! ### Mellin Pairs and Equivalence with Laplace Pairs -/

private lemma locallyBoundedVariationOn_comp_exp_neg {β : ℝ → ℂ}
    (hβ : LocallyBoundedVariationOn β (Ioi 0)) :
    LocallyBoundedVariationOn (fun t : ℝ ↦ -β (Real.exp (-t))) univ := by
  intro A B _ _
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hφ_anti : AntitoneOn φ univ := fun x _ y _ hxy ↦ Real.exp_le_exp.2 (neg_le_neg hxy)
  have hφ_img : φ '' univ = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_Ioi, φ]
    exact ⟨by rintro ⟨t, rfl⟩; exact Real.exp_pos _,
      fun hx ↦ ⟨Real.log (1 / x), exp_neg_log_one_div hx⟩⟩
  change eVariationOn (-(β ∘ φ)) (univ ∩ Icc A B) ≠ ⊤
  rw [eVariationOn.neg,
    eVariationOn.comp_inter_Icc_eq_of_antitoneOn β φ hφ_anti (mem_univ A) (mem_univ B), hφ_img]
  exact hβ (φ B) (φ A) (Real.exp_pos _) (Real.exp_pos _)

private lemma locallyBoundedVariationOn_comp_log_one_div {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) :
    LocallyBoundedVariationOn (fun x : ℝ ↦ -μ (Real.log (1 / x))) (Ioi 0) := by
  intro a b ha hb
  let ψ : ℝ → ℝ := fun x ↦ Real.log (1 / x)
  have hψ_anti : AntitoneOn ψ (Ioi 0) := fun x hx y hy hxy ↦
    Real.log_le_log (one_div_pos.2 hy) (one_div_le_one_div_of_le hx hxy)
  have hψ_img : ψ '' Ioi (0 : ℝ) = univ := by
    ext t
    simp only [mem_image, mem_Ioi, mem_univ, iff_true, ψ]
    exact ⟨Real.exp (-t), Real.exp_pos _, log_one_div_exp_neg t⟩
  change eVariationOn (-(μ ∘ ψ)) (Ioi 0 ∩ Icc a b) ≠ ⊤
  rw [eVariationOn.neg,
    eVariationOn.comp_inter_Icc_eq_of_antitoneOn μ ψ hψ_anti ha hb, hψ_img]
  exact hμ (ψ b) (ψ a) (mem_univ _) (mem_univ _)

private lemma tendsto_log_one_div_nhdsGT {x : ℝ} (hx : 0 < x) :
    Tendsto (fun u : ℝ ↦ Real.log (1 / u)) (𝓝[>] x) (𝓝[<] (Real.log (1 / x))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun u : ℝ ↦ Real.log (1 / u)) x :=
      (Real.continuousAt_log (one_div_pos.2 hx).ne').comp
        ((continuousAt_const.div continuousAt_id hx.ne'))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact Real.log_lt_log (one_div_pos.2 (hx.trans hu)) (one_div_lt_one_div_of_lt hx hu)

private lemma tendsto_log_one_div_nhdsLT {x : ℝ} (hx : 0 < x) :
    Tendsto (fun u : ℝ ↦ Real.log (1 / u)) (𝓝[<] x) (𝓝[>] (Real.log (1 / x))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun u : ℝ ↦ Real.log (1 / u)) x :=
      (Real.continuousAt_log (one_div_pos.2 hx).ne').comp
        ((continuousAt_const.div continuousAt_id hx.ne'))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT hx] with u hu
    exact Real.log_lt_log (one_div_pos.2 hx) (one_div_lt_one_div_of_lt hu.1 hu.2)

private lemma rightLim_neg_comp_log_one_div {μ : ℝ → ℂ} (hμ : LocallyBoundedVariationOn μ univ)
    {x : ℝ} (hx : 0 < x) :
    Function.rightLim (fun u ↦ -μ (Real.log (1 / u))) x =
      -Function.leftLim μ (Real.log (1 / x)) :=
  _root_.rightLim_eq_of_tendsto ((hμ.tendsto_leftLim (Real.log (1 / x))).neg.comp
    (tendsto_log_one_div_nhdsGT hx))

private lemma leftLim_neg_comp_log_one_div {μ : ℝ → ℂ} (hμ : LocallyBoundedVariationOn μ univ)
    {x : ℝ} (hx : 0 < x) :
    Function.leftLim (fun u ↦ -μ (Real.log (1 / u))) x =
      -Function.rightLim μ (Real.log (1 / x)) :=
  _root_.leftLim_eq_of_tendsto ((hμ.tendsto_rightLim (Real.log (1 / x))).neg.comp
    (tendsto_log_one_div_nhdsLT hx))

private lemma rightLim_neg_comp_exp_neg {β : ℝ → ℂ}
    (hβ : LocallyBoundedVariationOn β (Ioi 0)) (t : ℝ) :
    Function.rightLim (fun u ↦ -β (Real.exp (-u))) t = -Function.leftLim β (Real.exp (-t)) := by
  let μ : ℝ → ℂ := fun u ↦ -β (Real.exp (-u))
  have hμ : LocallyBoundedVariationOn μ univ := locallyBoundedVariationOn_comp_exp_neg hβ
  have hcongr : (fun u ↦ -μ (Real.log (1 / u))) =ᶠ[𝓝[<] (Real.exp (-t))] β := by
    filter_upwards [Ioo_mem_nhdsLT (Real.exp_pos (-t))] with u hu
    dsimp only [μ]
    rw [exp_neg_log_one_div hu.1, neg_neg]
  have htend : Tendsto β (𝓝[<] (Real.exp (-t))) (𝓝 (-Function.rightLim μ t)) := by
    have h1 := (hμ.tendsto_rightLim t).neg
    have h2 := tendsto_log_one_div_nhdsLT (Real.exp_pos (-t))
    rw [log_one_div_exp_neg] at h2
    exact (h1.comp h2).congr' hcongr
  rw [_root_.leftLim_eq_of_tendsto htend, neg_neg]

private lemma leftLim_neg_comp_exp_neg {β : ℝ → ℂ}
    (hβ : LocallyBoundedVariationOn β (Ioi 0)) (t : ℝ) :
    Function.leftLim (fun u ↦ -β (Real.exp (-u))) t = -Function.rightLim β (Real.exp (-t)) := by
  let μ : ℝ → ℂ := fun u ↦ -β (Real.exp (-u))
  have hμ : LocallyBoundedVariationOn μ univ := locallyBoundedVariationOn_comp_exp_neg hβ
  have hcongr : (fun u ↦ -μ (Real.log (1 / u))) =ᶠ[𝓝[>] (Real.exp (-t))] β := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_pos : 0 < u := (Real.exp_pos (-t)).trans hu
    dsimp only [μ]
    rw [exp_neg_log_one_div hu_pos, neg_neg]
  have htend : Tendsto β (𝓝[>] (Real.exp (-t))) (𝓝 (-Function.leftLim μ t)) := by
    have h1 := (hμ.tendsto_leftLim t).neg
    have h2 := tendsto_log_one_div_nhdsGT (Real.exp_pos (-t))
    rw [log_one_div_exp_neg] at h2
    exact (h1.comp h2).congr' hcongr
  rw [_root_.rightLim_eq_of_tendsto htend, neg_neg]

private lemma isMidpointNormalized_neg_comp_exp_neg {β : ℝ → ℂ}
    (hβ_bv : LocallyBoundedVariationOn β (Ioi 0)) (hβ : IsMellinMidpointNormalized β) :
    Function.IsMidpointNormalized (fun t ↦ -β (Real.exp (-t))) := by
  rw [Function.isMidpointNormalized_iff]
  refine ⟨by simp [hβ.one], fun t ↦ ?_⟩
  rw [rightLim_neg_comp_exp_neg hβ_bv t, leftLim_neg_comp_exp_neg hβ_bv t,
    ← neg_add, smul_neg, add_comm, ← hβ.apply_eq (Real.exp_pos (-t))]

private lemma isMellinMidpointNormalized_neg_comp_log_one_div {μ : ℝ → ℂ}
    (hμ_bv : LocallyBoundedVariationOn μ univ) (hμ : Function.IsMidpointNormalized μ) :
    IsMellinMidpointNormalized (fun x ↦ -μ (Real.log (1 / x))) := by
  refine ⟨by simp [hμ.zero], fun x hx ↦ ?_⟩
  rw [rightLim_neg_comp_log_one_div hμ_bv hx, leftLim_neg_comp_log_one_div hμ_bv hx,
    ← neg_add, smul_neg, add_comm, ← hμ.apply_eq (Real.log (1 / x))]

private lemma locallyIntegrableOn_Ioi_iff_locallyIntegrable_comp_exp_neg (g : ℝ → ℂ) :
    LocallyIntegrableOn g (Ioi 0) volume ↔
      LocallyIntegrable (fun t : ℝ ↦ g (Real.exp (-t))) volume := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let φ' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hderiv : ∀ A B : ℝ, A ≤ B →
      (IntegrableOn (fun t : ℝ ↦ φ' t • g (φ t)) (Icc A B) ↔
        IntegrableOn g (Icc (φ B) (φ A))) := fun A B hAB ↦
    integrableOn_Icc_deriv_smul_iff_of_deriv_nonpos
      (by fun_prop)
      (fun t _ ↦ by simpa [φ, φ', mul_neg, mul_one] using (hasDerivAt_neg t).exp)
      (fun t _ ↦ neg_nonpos.2 (Real.exp_pos _).le) hAB
  constructor
  · intro hg t₀
    have hsub : Icc (φ (t₀ + 1)) (φ (t₀ - 1)) ⊆ Ioi (0 : ℝ) := fun x hx ↦
      (Real.exp_pos _).trans_le hx.1
    have hint_img : IntegrableOn g (Icc (φ (t₀ + 1)) (φ (t₀ - 1))) :=
      hg.integrableOn_compact_subset hsub isCompact_Icc
    have hint_mul : IntegrableOn (fun t : ℝ ↦ φ' t • g (φ t)) (Icc (t₀ - 1) (t₀ + 1)) :=
      (hderiv (t₀ - 1) (t₀ + 1) (by linarith)).2 hint_img
    have hint_g : IntegrableOn (fun t : ℝ ↦ g (φ t)) (Icc (t₀ - 1) (t₀ + 1)) := by
      have hsmul := hint_mul.continuousOn_smul (f := fun t : ℝ ↦ -Real.exp t)
        (by fun_prop) isCompact_Icc
      refine hsmul.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
      have h1 : (-Real.exp t) * φ' t = 1 := by
        simp only [φ', mul_neg, neg_mul, neg_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp only
      rw [← mul_smul, h1, one_smul]
    exact ⟨Icc (t₀ - 1) (t₀ + 1), Icc_mem_nhds (by linarith) (by linarith), hint_g⟩
  · intro hf x hx
    have ha : 0 < x / 2 := half_pos hx
    have hb : 0 < 2 * x := by linarith
    let A := Real.log (1 / (2 * x))
    let B := Real.log (1 / (x / 2))
    have hAB : A ≤ B := Real.log_le_log (one_div_pos.2 hb)
      (one_div_le_one_div_of_le ha (by linarith))
    have hint_f : IntegrableOn (fun t : ℝ ↦ g (φ t)) (Icc A B) :=
      hf.integrableOn_isCompact isCompact_Icc
    have hint_mul : IntegrableOn (fun t : ℝ ↦ φ' t • g (φ t)) (Icc A B) :=
      hint_f.continuousOn_smul (by fun_prop) isCompact_Icc
    have hint_g : IntegrableOn g (Icc (x / 2) (2 * x)) := by
      have h := (hderiv A B hAB).1 hint_mul
      simpa only [φ, A, B, exp_neg_log_one_div ha, exp_neg_log_one_div hb] using h
    exact ⟨Icc (x / 2) (2 * x), nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)),
      hint_g⟩

/-- A function $F : \mathbb{C} \to \mathbb{C}$ forms a *Mellin pair* $(\beta_l, \beta_r)$ on
$\Omega_{a, b}$ with separatrix $\mathrm{Re}\,s = c$ ($a < c < b$) if $F$ is meromorphic on
$\Omega_{a, b}$, $\beta_l, \beta_r$ are Mellin midpoint-normalized functions of locally bounded
variation on $(0, +\infty)$, $F = \mathcal{M}(\beta_l)$ on $\Omega_{a, c}$, and
$F = \mathcal{M}(\beta_r)$ on $\Omega_{c, b}$. -/
structure IsMellinPair (F : ℂ → ℂ) (β_l β_r : ℝ → ℂ) (a : EReal) (c : ℝ) (b : EReal) :
    Prop where
  /-- The separatrix lies strictly to the right of $a$. -/
  hac : a < (c : EReal)
  /-- The separatrix lies strictly to the left of $b$. -/
  hcb : (c : EReal) < b
  /-- $F$ is meromorphic on $\Omega_{a, b}$. -/
  meromorphicOn : MeromorphicOn F (verticalStrip a b)
  /-- $\beta_l$ has locally bounded variation on $(0, +\infty)$. -/
  lbv_left : LocallyBoundedVariationOn β_l (Ioi 0)
  /-- $\beta_r$ has locally bounded variation on $(0, +\infty)$. -/
  lbv_right : LocallyBoundedVariationOn β_r (Ioi 0)
  /-- $\beta_l$ is Mellin midpoint-normalized on $(0, +\infty)$. -/
  norm_left : IsMellinMidpointNormalized β_l
  /-- $\beta_r$ is Mellin midpoint-normalized on $(0, +\infty)$. -/
  norm_right : IsMellinMidpointNormalized β_r
  /-- $F = \mathcal{M}(\beta_l)$ on the left substrip $\Omega_{a, c}$. -/
  rep_left : HasMellinStieltjesOnStrip β_l a (c : EReal) F
  /-- $F = \mathcal{M}(\beta_r)$ on the right substrip $\Omega_{c, b}$. -/
  rep_right : HasMellinStieltjesOnStrip β_r (c : EReal) b F

private lemma isMellinMidpointNormalized_congr {β β' : ℝ → ℂ}
    (hβ_bv : LocallyBoundedVariationOn β (Ioi 0))
    (hβ'bv : LocallyBoundedVariationOn β' (Ioi 0)) (heq : EqOn β β' (Ioi 0))
    (hnorm : IsMellinMidpointNormalized β) : IsMellinMidpointNormalized β' := by
  refine ⟨by rw [← heq (by norm_num : (1 : ℝ) ∈ Ioi 0), hnorm.one], fun x hx ↦ ?_⟩
  let μ : ℝ → ℂ := fun t ↦ -β (Real.exp (-t))
  let μ' : ℝ → ℂ := fun t ↦ -β' (Real.exp (-t))
  have hμ : LocallyBoundedVariationOn μ univ := locallyBoundedVariationOn_comp_exp_neg hβ_bv
  have hμ' : LocallyBoundedVariationOn μ' univ := locallyBoundedVariationOn_comp_exp_neg hβ'bv
  have hμμ' : μ = μ' := funext fun t ↦ by simp [μ, μ', heq (Real.exp_pos (-t))]
  have hR : Function.rightLim β x = Function.rightLim β' x := by
    have ht1 : Tendsto β (𝓝[>] x) (𝓝 (-Function.leftLim μ (Real.log (1 / x)))) :=
      ((hμ.tendsto_leftLim (Real.log (1 / x))).neg.comp (tendsto_log_one_div_nhdsGT hx)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with u hu
            dsimp only [Function.comp_apply, μ]
            rw [exp_neg_log_one_div (hx.trans hu), neg_neg])
    have ht2 : Tendsto β' (𝓝[>] x) (𝓝 (-Function.leftLim μ' (Real.log (1 / x)))) :=
      ((hμ'.tendsto_leftLim (Real.log (1 / x))).neg.comp (tendsto_log_one_div_nhdsGT hx)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with u hu
            dsimp only [Function.comp_apply, μ']
            rw [exp_neg_log_one_div (hx.trans hu), neg_neg])
    rw [_root_.rightLim_eq_of_tendsto ht1, _root_.rightLim_eq_of_tendsto ht2, hμμ']
  have hL : Function.leftLim β x = Function.leftLim β' x := by
    have ht1 : Tendsto β (𝓝[<] x) (𝓝 (-Function.rightLim μ (Real.log (1 / x)))) :=
      ((hμ.tendsto_rightLim (Real.log (1 / x))).neg.comp (tendsto_log_one_div_nhdsLT hx)).congr'
        (by filter_upwards [Ioo_mem_nhdsLT hx] with u hu
            dsimp only [Function.comp_apply, μ]
            rw [exp_neg_log_one_div hu.1, neg_neg])
    have ht2 : Tendsto β' (𝓝[<] x) (𝓝 (-Function.rightLim μ' (Real.log (1 / x)))) :=
      ((hμ'.tendsto_rightLim (Real.log (1 / x))).neg.comp (tendsto_log_one_div_nhdsLT hx)).congr'
        (by filter_upwards [Ioo_mem_nhdsLT hx] with u hu
            dsimp only [Function.comp_apply, μ']
            rw [exp_neg_log_one_div hu.1, neg_neg])
    rw [_root_.leftLim_eq_of_tendsto ht1, _root_.leftLim_eq_of_tendsto ht2, hμμ']
  rw [← heq hx, ← hR, ← hL]
  exact hnorm.apply_eq hx

private lemma hasMellinStieltjes_congr {β β' : ℝ → ℂ} (heq : EqOn β β' (Ioi 0))
    {s L : ℂ} (h : HasMellinStieltjes β s L) : HasMellinStieltjes β' s L := by
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually (eventually_gt_atTop (0 : ℝ))] with p hp1 hp2
  rw [riemannStieltjesMellin_eq_riemannStieltjesCExp β s hp1 hp2,
    riemannStieltjesMellin_eq_riemannStieltjesCExp β' s hp1 hp2]
  congr 1
  ext t
  rw [heq (Real.exp_pos (-t))]

/-- Congruence for `IsMellinPair` under equality on $(0, +\infty)$. -/
theorem IsMellinPair.congr {F : ℂ → ℂ} {β_l β_l' β_r β_r' : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsMellinPair F β_l β_r a c b)
    (hl : EqOn β_l β_l' (Ioi 0)) (hr : EqOn β_r β_r' (Ioi 0)) :
    IsMellinPair F β_l' β_r' a c b := by
  have hlbv_l : LocallyBoundedVariationOn β_l' (Ioi 0) := h.lbv_left.congr hl
  have hlbv_r : LocallyBoundedVariationOn β_r' (Ioi 0) := h.lbv_right.congr hr
  exact
    { hac := h.hac
      hcb := h.hcb
      meromorphicOn := h.meromorphicOn
      lbv_left := hlbv_l
      lbv_right := hlbv_r
      norm_left := isMellinMidpointNormalized_congr h.lbv_left hlbv_l hl h.norm_left
      norm_right := isMellinMidpointNormalized_congr h.lbv_right hlbv_r hr h.norm_right
      rep_left := fun s hsa hsc ↦ hasMellinStieltjes_congr hl (h.rep_left s hsa hsc)
      rep_right := fun s hsc hsb ↦ hasMellinStieltjes_congr hr (h.rep_right s hsc hsb) }

/-- An *absolutely continuous Mellin pair* $(g_l, g_r)$ for $F$ on $\Omega_{a, b}$ with
separatrix $\mathrm{Re}\,s = c$. -/
structure IsAbsContMellinPair (F : ℂ → ℂ) (g_l g_r : ℝ → ℂ) (a : EReal) (c : ℝ) (b : EReal) :
    Prop where
  /-- The separatrix lies strictly to the right of $a$. -/
  hac : a < (c : EReal)
  /-- The separatrix lies strictly to the left of $b$. -/
  hcb : (c : EReal) < b
  /-- $F$ is meromorphic on $\Omega_{a, b}$. -/
  meromorphicOn : MeromorphicOn F (verticalStrip a b)
  /-- $g_l$ is locally integrable on $(0, +\infty)$. -/
  locInt_left : LocallyIntegrableOn g_l (Ioi 0) volume
  /-- $g_r$ is locally integrable on $(0, +\infty)$. -/
  locInt_right : LocallyIntegrableOn g_r (Ioi 0) volume
  /-- $F(s) = \int_0^{+\infty} x^{s-1} g_l(x)\,dx$ on $\Omega_{a, c}$. -/
  rep_left : ∀ s ∈ verticalStrip a (c : EReal), HasImproperMellin g_l s (F s)
  /-- $F(s) = \int_0^{+\infty} x^{s-1} g_r(x)\,dx$ on $\Omega_{c, b}$. -/
  rep_right : ∀ s ∈ verticalStrip (c : EReal) b, HasImproperMellin g_r s (F s)

private lemma hasImproperMellin_congr {g g' : ℝ → ℂ} (heq : EqOn g g' (Ioi 0))
    {s L : ℂ} (h : HasImproperMellin g s L) : HasImproperMellin g' s L := by
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually (eventually_gt_atTop (0 : ℝ))] with p hp1 hp2
  rw [integral_comp_exp_neg_sub_one g s hp1 hp2, integral_comp_exp_neg_sub_one g' s hp1 hp2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [heq (Real.exp_pos (-t))]

/-- Congruence for `IsAbsContMellinPair` under equality on $(0, +\infty)$. -/
theorem IsAbsContMellinPair.congr {F : ℂ → ℂ} {g_l g_l' g_r g_r' : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsAbsContMellinPair F g_l g_r a c b)
    (hl : EqOn g_l g_l' (Ioi 0)) (hr : EqOn g_r g_r' (Ioi 0)) :
    IsAbsContMellinPair F g_l' g_r' a c b where
  hac := h.hac
  hcb := h.hcb
  meromorphicOn := h.meromorphicOn
  locInt_left := h.locInt_left.congr (ae_restrict_of_forall_mem measurableSet_Ioi hl)
  locInt_right := h.locInt_right.congr (ae_restrict_of_forall_mem measurableSet_Ioi hr)
  rep_left := fun s hs ↦ hasImproperMellin_congr hl (h.rep_left s hs)
  rep_right := fun s hs ↦ hasImproperMellin_congr hr (h.rep_right s hs)

/-- The normalized cumulative Mellin primitive $\beta(x) = \int_1^x g(u) / u\,du$ of a locally
integrable function $g$ on $(0, +\infty)$. -/
noncomputable def mellinAbsContPrimitive (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ u in (1 : ℝ)..x, g u / (u : ℂ)

/-- Function-level unfolding of `mellinAbsContPrimitive`. -/
theorem mellinAbsContPrimitive_def (g : ℝ → ℂ) :
    mellinAbsContPrimitive g = fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, g u / (u : ℂ) := by
  unfold mellinAbsContPrimitive
  rfl

/-- Pointwise evaluation of `mellinAbsContPrimitive`. -/
@[simp, grind =]
theorem mellinAbsContPrimitive_apply (g : ℝ → ℂ) (x : ℝ) :
    mellinAbsContPrimitive g x = ∫ u in (1 : ℝ)..x, g u / (u : ℂ) := by
  unfold mellinAbsContPrimitive
  rfl

/-- `mellinAbsContPrimitive g` vanishes at $x = 1$. -/
theorem mellinAbsContPrimitive_one (g : ℝ → ℂ) : mellinAbsContPrimitive g 1 = 0 := by
  simp [mellinAbsContPrimitive_apply]

/-- For $x > 0$, `mellinAbsContPrimitive g x` equals
$-\mathrm{absContPrimitive}(t \mapsto g(e^{-t}))(\log(1/x))$. -/
theorem mellinAbsContPrimitive_eq_neg_absContPrimitive (g : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    mellinAbsContPrimitive g x =
      -absContPrimitive (fun t : ℝ ↦ g (Real.exp (-t))) (Real.log (1 / x)) := by
  rw [mellinAbsContPrimitive_apply, absContPrimitive_apply]
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := 0) (b := Real.log (1 / x))
    (f := fun t : ℝ ↦ Real.exp (-t)) (f' := fun t : ℝ ↦ -Real.exp (-t))
    (g := fun u : ℝ ↦ g u / (u : ℂ))
    (by fun_prop)
    (fun t _ ↦ by simpa [mul_neg, mul_one] using (hasDerivAt_neg t).exp)
    (fun t _ ↦ neg_nonpos.2 (Real.exp_pos _).le)
  rw [neg_zero, Real.exp_zero, exp_neg_log_one_div hx] at hsub
  rw [← hsub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hne : (Real.exp (-t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  dsimp only [Function.comp_apply]
  rw [Complex.real_smul, Complex.ofReal_neg, neg_mul, mul_div_cancel₀ _ hne]

/-- Every Mellin pair $(\beta_l, \beta_r)$ induces a Laplace pair $(\mu_l, \mu_r)$ via
$\mu_{l,r}(t) = -\beta_{l,r}(e^{-t})$. -/
theorem IsMellinPair.toIsLaplacePair {F : ℂ → ℂ} {β_l β_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsMellinPair F β_l β_r a c b) :
    IsLaplacePair F (fun t ↦ -β_l (Real.exp (-t))) (fun t ↦ -β_r (Real.exp (-t))) a c b where
  hac := h.hac
  hcb := h.hcb
  meromorphicOn := h.meromorphicOn
  lbv_left := locallyBoundedVariationOn_comp_exp_neg h.lbv_left
  lbv_right := locallyBoundedVariationOn_comp_exp_neg h.lbv_right
  norm_left := isMidpointNormalized_neg_comp_exp_neg h.lbv_left h.norm_left
  norm_right := isMidpointNormalized_neg_comp_exp_neg h.lbv_right h.norm_right
  rep_left := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsa hsc ↦
    (hasMellinStieltjes_iff_hasBilateralLaplace β_l s (F s)).1 (h.rep_left.apply hsa hsc)
  rep_right := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsc hsb ↦
    (hasMellinStieltjes_iff_hasBilateralLaplace β_r s (F s)).1 (h.rep_right.apply hsc hsb)

/-- Every Laplace pair $(\mu_l, \mu_r)$ induces a Mellin pair $(\beta_l, \beta_r)$ via
$\beta_{l,r}(x) = -\mu_{l,r}(\log(1/x))$. -/
theorem IsLaplacePair.toIsMellinPair {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsLaplacePair F μ_l μ_r a c b) :
    IsMellinPair F (fun x ↦ -μ_l (Real.log (1 / x))) (fun x ↦ -μ_r (Real.log (1 / x)))
      a c b where
  hac := h.hac
  hcb := h.hcb
  meromorphicOn := h.meromorphicOn
  lbv_left := locallyBoundedVariationOn_comp_log_one_div h.lbv_left
  lbv_right := locallyBoundedVariationOn_comp_log_one_div h.lbv_right
  norm_left := isMellinMidpointNormalized_neg_comp_log_one_div h.lbv_left h.norm_left
  norm_right := isMellinMidpointNormalized_neg_comp_log_one_div h.lbv_right h.norm_right
  rep_left := fun s hsa hsc ↦
    (hasMellinStieltjes_of_laplace_iff μ_l s (F s)).2 (h.rep_left.apply hsa hsc)
  rep_right := fun s hsc hsb ↦
    (hasMellinStieltjes_of_laplace_iff μ_r s (F s)).2 (h.rep_right.apply hsc hsb)

/-- Equivalence between Mellin pairs $(\beta_l, \beta_r)$ and Laplace pairs
$(\mu_l, \mu_r)$ with $\mu_{l,r}(t) = -\beta_{l,r}(e^{-t})$. -/
theorem isMellinPair_iff_isLaplacePair (F : ℂ → ℂ) (β_l β_r : ℝ → ℂ)
    (a : EReal) (c : ℝ) (b : EReal) :
    IsMellinPair F β_l β_r a c b ↔
      IsLaplacePair F (fun t ↦ -β_l (Real.exp (-t))) (fun t ↦ -β_r (Real.exp (-t)))
        a c b := by
  refine ⟨IsMellinPair.toIsLaplacePair, fun h ↦ ?_⟩
  exact h.toIsMellinPair.congr
    (fun x hx ↦ by dsimp only; rw [exp_neg_log_one_div hx, neg_neg])
    (fun x hx ↦ by dsimp only; rw [exp_neg_log_one_div hx, neg_neg])

/-- Every absolutely continuous Mellin pair $(g_l, g_r)$ induces an absolutely continuous Laplace
pair $(f_l, f_r)$ via $f_{l,r}(t) = g_{l,r}(e^{-t})$. -/
theorem IsAbsContMellinPair.toIsAbsContLaplacePair {F : ℂ → ℂ} {g_l g_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsAbsContMellinPair F g_l g_r a c b) :
    IsAbsContLaplacePair F (fun t ↦ g_l (Real.exp (-t))) (fun t ↦ g_r (Real.exp (-t)))
      a c b where
  hac := h.hac
  hcb := h.hcb
  meromorphicOn := h.meromorphicOn
  locInt_left := (locallyIntegrableOn_Ioi_iff_locallyIntegrable_comp_exp_neg g_l).1 h.locInt_left
  locInt_right :=
    (locallyIntegrableOn_Ioi_iff_locallyIntegrable_comp_exp_neg g_r).1 h.locInt_right
  rep_left := fun s hs ↦
    (hasImproperMellin_iff_tendsto_laplace g_l s (F s)).1 (h.rep_left s hs)
  rep_right := fun s hs ↦
    (hasImproperMellin_iff_tendsto_laplace g_r s (F s)).1 (h.rep_right s hs)

/-- Every absolutely continuous Laplace pair $(f_l, f_r)$ induces an absolutely continuous Mellin
pair $(g_l, g_r)$ via $g_{l,r}(x) = f_{l,r}(\log(1/x))$. -/
theorem IsAbsContLaplacePair.toIsAbsContMellinPair {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsAbsContLaplacePair F f_l f_r a c b) :
    IsAbsContMellinPair F (fun x ↦ f_l (Real.log (1 / x))) (fun x ↦ f_r (Real.log (1 / x)))
      a c b where
  hac := h.hac
  hcb := h.hcb
  meromorphicOn := h.meromorphicOn
  locInt_left := (locallyIntegrableOn_Ioi_iff_locallyIntegrable_comp_exp_neg _).2
    (by simpa [log_one_div_exp_neg] using h.locInt_left)
  locInt_right := (locallyIntegrableOn_Ioi_iff_locallyIntegrable_comp_exp_neg _).2
    (by simpa [log_one_div_exp_neg] using h.locInt_right)
  rep_left := fun s hs ↦ (hasImproperMellin_of_laplace_iff f_l s (F s)).2 (h.rep_left s hs)
  rep_right := fun s hs ↦ (hasImproperMellin_of_laplace_iff f_r s (F s)).2 (h.rep_right s hs)

/-- Equivalence between absolutely continuous Mellin pairs $(g_l, g_r)$ and absolutely continuous
Laplace pairs $(f_l, f_r)$ with $f_{l,r}(t) = g_{l,r}(e^{-t})$. -/
theorem isAbsContMellinPair_iff_isAbsContLaplacePair (F : ℂ → ℂ) (g_l g_r : ℝ → ℂ)
    (a : EReal) (c : ℝ) (b : EReal) :
    IsAbsContMellinPair F g_l g_r a c b ↔
      IsAbsContLaplacePair F (fun t ↦ g_l (Real.exp (-t))) (fun t ↦ g_r (Real.exp (-t)))
        a c b := by
  refine ⟨IsAbsContMellinPair.toIsAbsContLaplacePair, fun h ↦ ?_⟩
  exact h.toIsAbsContMellinPair.congr
    (fun x hx ↦ by dsimp only; rw [exp_neg_log_one_div hx])
    (fun x hx ↦ by dsimp only; rw [exp_neg_log_one_div hx])

/-- Every absolutely continuous Mellin pair $(g_l, g_r)$ induces a Mellin pair
$(\beta_l, \beta_r)$ via $\beta_{l,r}(x) = \int_1^x g_{l,r}(u)/u\,du =
-\mathrm{absContPrimitive}(t \mapsto g_{l,r}(e^{-t}))(\log(1/x))$. -/
theorem IsAbsContMellinPair.toIsMellinPair {F : ℂ → ℂ} {g_l g_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsAbsContMellinPair F g_l g_r a c b) :
    IsMellinPair F (mellinAbsContPrimitive g_l) (mellinAbsContPrimitive g_r) a c b :=
  h.toIsAbsContLaplacePair.toIsLaplacePair.toIsMellinPair.congr
    (fun _ hx ↦ (mellinAbsContPrimitive_eq_neg_absContPrimitive g_l hx).symm)
    (fun _ hx ↦ (mellinAbsContPrimitive_eq_neg_absContPrimitive g_r hx).symm)

/-! ### Mellin Transition Formulas (Remark 3.5, L419–427) -/

/-- **Finite-pole Mellin transition formula on an arbitrary separatrix** (Remark 3.5 on
$\mathrm{Re}\,s = c$): for $t > 0$,
$\beta_r(t) - \beta_l(t) = \sum_{p \in P} \mathrm{Res}_{s = c + i p}((1 - t^{-s}) F(s) / s)$. -/
theorem cor_finitepoles_mellin_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {β_l β_r : ℝ → ℂ}
    (hMP : IsMellinPair F β_l β_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s) :
    ∀ t : ℝ, 0 < t → β_r t - β_l t =
      ∑ p ∈ P, TauCeti.Contour.residue
        (fun s : ℂ ↦ (1 - (t : ℂ) ^ (-s)) * F s / s) ((c : ℂ) + (p : ℂ) * Complex.I) := by
  intro t ht
  have hcor := cor_finitepoles_of_separatrix hac hcb hMP.toIsLaplacePair hPL hAn (Real.log (1 / t))
  have hdiff : β_r t - β_l t =
      -((-β_r (Real.exp (-Real.log (1 / t)))) - (-β_l (Real.exp (-Real.log (1 / t))))) := by
    rw [exp_neg_log_one_div ht]
    ring
  rw [hdiff, hcor, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfun : (fun s : ℂ ↦ (1 - (t : ℂ) ^ (-s)) * F s / s) =
      fun s : ℂ ↦ (-1 : ℂ) * ((Complex.exp (s * (Real.log (1 / t) : ℂ)) - 1) * F s / s) := by
    ext s
    rw [ofReal_cpow_neg_eq_cexp_log_one_div ht s]
    ring
  rw [hfun, TauCeti.Contour.residue_const_mul]
  ring

/-- **Finite-pole Mellin transition formula** (Remark 3.5, L424): for a meromorphic Mellin pair
$(\beta_l, \beta_r)$ on $\Omega_{a, b}$ ($a < 0 < b$) satisfying `SatisfiesPLCondition F a b` and
analytic away from finitely many poles $i p$ ($p \in P$) on the imaginary axis, for every $t > 0$,
$\beta_r(t) - \beta_l(t) = \sum_{p \in P} \mathrm{Res}_{s = i p}((1 - t^{-s}) F(s) / s)$. -/
theorem cor_finitepoles_mellin {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {β_l β_r : ℝ → ℂ}
    (hMP : IsMellinPair F β_l β_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s) :
    ∀ t : ℝ, 0 < t → β_r t - β_l t =
      ∑ p ∈ P, TauCeti.Contour.residue
        (fun s : ℂ ↦ (1 - (t : ℂ) ^ (-s)) * F s / s) ((p : ℂ) * Complex.I) := by
  simpa using cor_finitepoles_mellin_of_separatrix ha hb hMP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))

/-- Explicit link to the corresponding Laplace determining functions $\mu_{l,r}(u) =
-\beta_{l,r}(e^{-u})$ in Remark 3.5 (L424) on an arbitrary separatrix $\mathrm{Re}\,s = c$:
$\beta_r(t) - \beta_l(t) = \mu_l(\log(1/t)) - \mu_r(\log(1/t)) =
\sum_{p \in P} \mathrm{Res}_{s = c + i p}((1 - t^{-s}) F(s) / s)$. -/
theorem cor_finitepoles_mellin_eq_laplace_sub_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {β_l β_r μ_l μ_r : ℝ → ℂ}
    (hMP : IsMellinPair F β_l β_r (a : EReal) c (b : EReal))
    (hμ_l : ∀ u : ℝ, μ_l u = -β_l (Real.exp (-u)))
    (hμ_r : ∀ u : ℝ, μ_r u = -β_r (Real.exp (-u)))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s) :
    ∀ t : ℝ, 0 < t →
      β_r t - β_l t = μ_l (Real.log (1 / t)) - μ_r (Real.log (1 / t)) ∧
        μ_l (Real.log (1 / t)) - μ_r (Real.log (1 / t)) =
          ∑ p ∈ P, TauCeti.Contour.residue
            (fun s : ℂ ↦ (1 - (t : ℂ) ^ (-s)) * F s / s) ((c : ℂ) + (p : ℂ) * Complex.I) := by
  intro t ht
  have hlink : β_r t - β_l t = μ_l (Real.log (1 / t)) - μ_r (Real.log (1 / t)) := by
    rw [hμ_l, hμ_r, exp_neg_log_one_div ht]
    ring
  exact ⟨hlink, hlink.symm.trans (cor_finitepoles_mellin_of_separatrix hac hcb hMP hPL hAn t ht)⟩

/-- Explicit link to the corresponding Laplace determining functions $\mu_{l,r}(u) =
-\beta_{l,r}(e^{-u})$ in Remark 3.5 (L424) along the imaginary axis $\mathrm{Re}\,s = 0$. -/
theorem cor_finitepoles_mellin_eq_laplace_sub {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {β_l β_r μ_l μ_r : ℝ → ℂ}
    (hMP : IsMellinPair F β_l β_r (a : EReal) 0 (b : EReal))
    (hμ_l : ∀ u : ℝ, μ_l u = -β_l (Real.exp (-u)))
    (hμ_r : ∀ u : ℝ, μ_r u = -β_r (Real.exp (-u)))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s) :
    ∀ t : ℝ, 0 < t →
      β_r t - β_l t = μ_l (Real.log (1 / t)) - μ_r (Real.log (1 / t)) ∧
        μ_l (Real.log (1 / t)) - μ_r (Real.log (1 / t)) =
          ∑ p ∈ P, TauCeti.Contour.residue
            (fun s : ℂ ↦ (1 - (t : ℂ) ^ (-s)) * F s / s) ((p : ℂ) * Complex.I) := by
  simpa using cor_finitepoles_mellin_eq_laplace_sub_of_separatrix ha hb hMP hμ_l hμ_r hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))

private lemma ae_restrict_Ioi_of_ae_comp_log_one_div {φ ψ : ℝ → ℂ} (h : φ =ᵐ[volume] ψ) :
    (fun t : ℝ ↦ φ (Real.log (1 / t))) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ ψ (Real.log (1 / t)) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi, ae_iff]
  rw [Filter.EventuallyEq, ae_iff] at h
  let N : Set ℝ := {u : ℝ | φ u ≠ ψ u}
  have hN : volume N = 0 := h
  obtain ⟨M, hNM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hN
  let f : ℝ → ℝ := fun u ↦ Real.exp (-u)
  have hf_deriv : ∀ u ∈ M, HasDerivWithinAt f (-Real.exp (-u)) M u := fun u _ ↦
    (by simpa [f, mul_neg, mul_one] using (hasDerivAt_neg u).exp :
      HasDerivAt f (-Real.exp (-u)) u).hasDerivWithinAt
  have hf_anti : AntitoneOn f M := fun x _ y _ hxy ↦ Real.exp_le_exp.2 (neg_le_neg hxy)
  have himg_zero : volume (f '' M) = 0 := by
    rw [← MeasureTheory.lintegral_deriv_eq_volume_image_of_antitoneOn hM_meas hf_deriv hf_anti]
    exact setLIntegral_measure_zero M _ hM_zero
  have hsub : {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) → φ (Real.log (1 / t)) = ψ (Real.log (1 / t)))} ⊆
      f '' M := by
    intro t ht
    simp only [mem_ofPred_eq, not_imp, mem_Ioi] at ht
    refine ⟨Real.log (1 / t), hNM ht.2, ?_⟩
    exact exp_neg_log_one_div ht.1
  exact measure_mono_null hsub himg_zero

/-- **Almost-everywhere finite-pole Mellin transition formula on an arbitrary separatrix**
(Remark 3.5 on $\mathrm{Re}\,s = c$). -/
theorem lem_transitionforfinite_mellin_ae_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {g_l g_r : ℝ → ℂ}
    (hMP : IsAbsContMellinPair F g_l g_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {h_hol : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (h_hol p) ((c : ℂ) + (p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((c : ℂ) + (p : ℂ) * Complex.I)]
      fun s ↦ h_hol p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - ((c : ℂ) + (p : ℂ) * Complex.I)) ^ k) :
    (fun t : ℝ ↦ g_r t - g_l t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦
      ∑ p ∈ P, (t : ℂ) ^ (-((c : ℂ) + (p : ℂ) * Complex.I)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((Real.log (1 / t) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  have hae := lem_transitionforfinite_ae_of_separatrix hac hcb hMP.toIsAbsContLaplacePair
    hPL hAn hg hLaurent
  have hae' := ae_restrict_Ioi_of_ae_comp_log_one_div hae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hae'] with t ht ht_eq
  rw [exp_neg_log_one_div ht] at ht_eq
  rw [ht_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ofReal_cpow_neg_eq_cexp_log_one_div ht ((c : ℂ) + (p : ℂ) * Complex.I)]

/-- **Almost-everywhere finite-pole Mellin transition formula** (Remark 3.5, L425). -/
theorem lem_transitionforfinite_mellin_ae {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {g_l g_r : ℝ → ℂ}
    (hMP : IsAbsContMellinPair F g_l g_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {h_hol : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (h_hol p) ((p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ h_hol p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - (p : ℂ) * Complex.I) ^ k) :
    (fun t : ℝ ↦ g_r t - g_l t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦
      ∑ p ∈ P, (t : ℂ) ^ (-((p : ℂ) * Complex.I)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((Real.log (1 / t) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  simpa using lem_transitionforfinite_mellin_ae_of_separatrix ha hb hMP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))
    (fun p hp ↦ by simpa using hg p hp)
    (fun p hp ↦ by simpa using hLaurent p hp)

/-- **Pointwise finite-pole Mellin transition formula at continuity points on an arbitrary
separatrix** (Remark 3.5 on $\mathrm{Re}\,s = c$). -/
theorem lem_transitionforfinite_mellin_of_continuousAt_of_separatrix {a c b : ℝ}
    (hac : a < c) (hcb : c < b) {F : ℂ → ℂ} {g_l g_r : ℝ → ℂ}
    (hMP : IsAbsContMellinPair F g_l g_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {h_hol : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (h_hol p) ((c : ℂ) + (p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((c : ℂ) + (p : ℂ) * Complex.I)]
      fun s ↦ h_hol p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - ((c : ℂ) + (p : ℂ) * Complex.I)) ^ k)
    {t : ℝ} (ht0 : 0 < t) (ht : ContinuousAt (fun u : ℝ ↦ g_r u - g_l u) t) :
    g_r t - g_l t =
      ∑ p ∈ P, (t : ℂ) ^ (-((c : ℂ) + (p : ℂ) * Complex.I)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((Real.log (1 / t) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  let u₀ : ℝ := Real.log (1 / t)
  have hu₀_cont : ContinuousAt (fun u : ℝ ↦ g_r (Real.exp (-u)) - g_l (Real.exp (-u))) u₀ :=
    ht.comp_of_eq (f := fun u : ℝ ↦ Real.exp (-u)) (by fun_prop) (exp_neg_log_one_div ht0)
  have hpt := lem_transitionforfinite_of_continuousAt_of_separatrix hac hcb
    hMP.toIsAbsContLaplacePair hPL hAn hg hLaurent hu₀_cont
  dsimp only [u₀] at hpt
  rw [exp_neg_log_one_div ht0] at hpt
  rw [hpt]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ofReal_cpow_neg_eq_cexp_log_one_div ht0 ((c : ℂ) + (p : ℂ) * Complex.I)]

/-- **Pointwise finite-pole Mellin transition formula at continuity points** (Remark 3.5, L425). -/
theorem lem_transitionforfinite_mellin_of_continuousAt {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {g_l g_r : ℝ → ℂ}
    (hMP : IsAbsContMellinPair F g_l g_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {h_hol : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (h_hol p) ((p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ h_hol p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - (p : ℂ) * Complex.I) ^ k)
    {t : ℝ} (ht0 : 0 < t) (ht : ContinuousAt (fun u : ℝ ↦ g_r u - g_l u) t) :
    g_r t - g_l t =
      ∑ p ∈ P, (t : ℂ) ^ (-((p : ℂ) * Complex.I)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((Real.log (1 / t) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  simpa using lem_transitionforfinite_mellin_of_continuousAt_of_separatrix ha hb hMP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))
    (fun p hp ↦ by simpa using hg p hp)
    (fun p hp ↦ by simpa using hLaurent p hp) ht0 ht

/-- **Continuous finite-pole Mellin transition formula on an arbitrary separatrix** (Remark 3.5
on $\mathrm{Re}\,s = c$). -/
theorem lem_transitionforfinite_mellin_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {g_l g_r : ℝ → ℂ}
    (hMP : IsAbsContMellinPair F g_l g_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {h_hol : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (h_hol p) ((c : ℂ) + (p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((c : ℂ) + (p : ℂ) * Complex.I)]
      fun s ↦ h_hol p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - ((c : ℂ) + (p : ℂ) * Complex.I)) ^ k)
    (hcont : ContinuousOn (fun u : ℝ ↦ g_r u - g_l u) (Ioi 0)) :
    ∀ t : ℝ, 0 < t → g_r t - g_l t =
      ∑ p ∈ P, (t : ℂ) ^ (-((c : ℂ) + (p : ℂ) * Complex.I)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((Real.log (1 / t) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := fun _ ht0 ↦
  lem_transitionforfinite_mellin_of_continuousAt_of_separatrix hac hcb hMP hPL hAn hg hLaurent
    ht0 (hcont.continuousAt (isOpen_Ioi.mem_nhds ht0))

/-- **Finite-pole Mellin transition formula** (Remark 3.5, L425) when $g_r - g_l$ is continuous
on $(0, +\infty)$. -/
theorem lem_transitionforfinite_mellin {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {g_l g_r : ℝ → ℂ}
    (hMP : IsAbsContMellinPair F g_l g_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {r : ℝ → ℕ} {a_coeff : ℝ → ℕ → ℂ} {h_hol : ℝ → ℂ → ℂ}
    (hg : ∀ p ∈ P, AnalyticAt ℂ (h_hol p) ((p : ℂ) * Complex.I))
    (hLaurent : ∀ p ∈ P, F =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
      fun s ↦ h_hol p s + ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k /
        (s - (p : ℂ) * Complex.I) ^ k)
    (hcont : ContinuousOn (fun u : ℝ ↦ g_r u - g_l u) (Ioi 0)) :
    ∀ t : ℝ, 0 < t → g_r t - g_l t =
      ∑ p ∈ P, (t : ℂ) ^ (-((p : ℂ) * Complex.I)) *
        ∑ k ∈ Finset.Icc 1 (r p), a_coeff p k *
          ((Real.log (1 / t) : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ)) := by
  simpa using lem_transitionforfinite_mellin_of_separatrix ha hb hMP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))
    (fun p hp ↦ by simpa using hg p hp)
    (fun p hp ↦ by simpa using hLaurent p hp) hcont

/-! ### Non-Vacuity Witness on $F(s) = 1 / s$ -/

private lemma locallyIntegrableOn_ite_const {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (c₁ c₂ : ℂ) :
    LocallyIntegrableOn (fun x : ℝ ↦ if p x then c₁ else c₂) (Ioi 0) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k _ hk
  refine (integrableOn_const (C := max ‖c₁‖ ‖c₂‖) hk.measure_lt_top.ne).mono' ?_ ?_
  · exact (measurable_const.ite hp measurable_const).aestronglyMeasurable.restrict
  · filter_upwards with x
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Non-vacuity witness: $F(s) = 1 / s$ on $\Omega_{-1, 1}$ forms an `IsAbsContMellinPair` with
$g_l(x) = -\mathbf{1}_{(1, +\infty)}(x)$ and $g_r(x) = \mathbf{1}_{(0, 1]}(x)$. -/
theorem isAbsContMellinPair_inv_id :
    IsAbsContMellinPair (fun s : ℂ ↦ 1 / s)
      (fun x : ℝ ↦ if 1 < x then (-1 : ℂ) else 0)
      (fun x : ℝ ↦ if x ≤ 1 then (1 : ℂ) else 0)
      (-1 : EReal) 0 (1 : EReal) where
  hac := by norm_num
  hcb := by norm_num
  meromorphicOn := fun s _ ↦ (analyticAt_const (v := (1 : ℂ))).meromorphicAt.div
    analyticAt_id.meromorphicAt
  locInt_left := locallyIntegrableOn_ite_const (p := (1 < ·)) measurableSet_Ioi (-1) 0
  locInt_right := locallyIntegrableOn_ite_const (p := (· ≤ 1)) measurableSet_Iic 1 0
  rep_left := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    have hs0 : s.re < 0 := EReal.coe_lt_coe_iff.1 hs.2
    have hs1 : (s - 1).re < -1 := by simpa using sub_lt_iff_lt_add.2 (by linarith : s.re < -1 + 1)
    have hconv : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (Ioi 1) :=
      integrableOn_Ioi_cpow_of_lt hs1 zero_lt_one
    have hmell : HasMellin (fun x : ℝ ↦ if 1 < x then (-1 : ℂ) else 0) s (1 / s) := by
      have heq_Ioi : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) •
            (if 1 < x then (-1 : ℂ) else 0))
          ((Ioi (1 : ℝ)).indicator fun x : ℝ ↦ -(x : ℂ) ^ (s - 1)) (Ioi 0) := by
        intro x _
        by_cases hx : 1 < x
        · simp [hx]
        · simp [hx]
      refine ⟨?_, ?_⟩
      · rw [MellinConvergent, integrableOn_congr_fun heq_Ioi measurableSet_Ioi,
          IntegrableOn, integrable_indicator_iff measurableSet_Ioi,
          IntegrableOn, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one)]
        exact hconv.neg
      · rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq_Ioi,
          setIntegral_indicator measurableSet_Ioi,
          inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
          integral_neg, integral_Ioi_cpow_of_lt hs1 zero_lt_one, sub_add_cancel]
        simp [neg_div]
    exact HasMellin.hasImproperMellin hmell
  rep_right := fun s hs ↦ by
    rw [mem_verticalStrip_iff] at hs
    have hs0 : 0 < s.re := EReal.coe_lt_coe_iff.1 hs.1
    have h1 := hasMellin_one_Ioc hs0
    have heq_Ioi : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (if x ≤ 1 then (1 : ℂ) else 0))
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x)
        (Ioi 0) := by
      intro x hx
      dsimp only
      by_cases hx1 : x ≤ 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h),
          Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx, hx1⟩), smul_eq_mul, mul_one]
      · simp [hx1]
    have hmell : HasMellin (fun x : ℝ ↦ if x ≤ 1 then (1 : ℂ) else 0) s (1 / s) := by
      refine ⟨?_, ?_⟩
      · rw [MellinConvergent, integrableOn_congr_fun heq_Ioi measurableSet_Ioi]
        exact h1.1
      · rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq_Ioi]
        exact h1.2
    exact HasMellin.hasImproperMellin hmell

/-- Non-vacuity witness: $F(s) = 1 / s$ on $\Omega_{-1, 1}$ forms an `IsMellinPair` with
$\beta_l(x) = -\mathbf{1}_{(1, +\infty)}(x) \log x$ and $\beta_r(x) = \mathbf{1}_{(0, 1]}(x) \log
x$.
-/
theorem isMellinPair_inv_id :
    IsMellinPair (fun s : ℂ ↦ 1 / s)
      (fun x : ℝ ↦ if 1 < x then -(Real.log x : ℂ) else 0)
      (fun x : ℝ ↦ if x ≤ 1 then (Real.log x : ℂ) else 0)
      (-1 : EReal) 0 (1 : EReal) := by
  refine isAbsContMellinPair_inv_id.toIsMellinPair.congr ?_ ?_
  · intro x hx
    rw [mellinAbsContPrimitive_apply]
    dsimp only
    rcases lt_or_ge 1 x with hx1 | hx1
    · have hcongr : ∫ u in (1 : ℝ)..x, (if 1 < u then (-1 : ℂ) else 0) / (u : ℂ) =
          ∫ u in (1 : ℝ)..x, ((-((u⁻¹ : ℝ) : ℂ))) := by
        rw [intervalIntegral.integral_of_le hx1.le, intervalIntegral.integral_of_le hx1.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        simp [hu.1, div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_ofReal,
        _root_.integral_inv_of_pos zero_lt_one hx, div_one,
        ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
    · have hcongr : ∫ u in (1 : ℝ)..x, (if 1 < u then (-1 : ℂ) else 0) / (u : ℂ) =
          ∫ _ in (1 : ℝ)..x, (0 : ℂ) := by
        rw [intervalIntegral.integral_symm x 1, intervalIntegral.integral_symm x 1]
        congr 1
        rw [intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le hx1]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        have hnot : ¬ (1 < u) := not_lt.2 hu.2
        simp [hnot]
      rw [hcongr, intervalIntegral.integral_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hx1)]
  · intro x hx
    rw [mellinAbsContPrimitive_apply]
    dsimp only
    rcases le_or_gt x 1 with hx1 | hx1
    · have hcongr : ∫ u in (1 : ℝ)..x, (if u ≤ 1 then (1 : ℂ) else 0) / (u : ℂ) =
          ∫ u in (1 : ℝ)..x, ((u⁻¹ : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_symm x 1, intervalIntegral.integral_symm x 1]
        congr 1
        rw [intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le hx1]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        simp [hu.2, div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_ofReal,
        _root_.integral_inv_of_pos zero_lt_one hx, div_one,
        ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
    · have hcongr : ∫ u in (1 : ℝ)..x, (if u ≤ 1 then (1 : ℂ) else 0) / (u : ℂ) =
          ∫ _ in (1 : ℝ)..x, (0 : ℂ) := by
        rw [intervalIntegral.integral_of_le hx1.le, intervalIntegral.integral_of_le hx1.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        have hnot : ¬ (u ≤ 1) := not_le.2 hu.1
        simp [hnot]
      rw [hcongr, intervalIntegral.integral_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hx1)]

/-- Non-vacuity witness for `HasMellinStieltjesOnStrip` on the left substrip $\Omega_{-1, 0}$
of $F(s) = 1 / s$. -/
theorem hasMellinStieltjesOnStrip_inv_id_left :
    HasMellinStieltjesOnStrip (fun x : ℝ ↦ if 1 < x then -(Real.log x : ℂ) else 0)
      (-1 : EReal) (0 : EReal) (fun s : ℂ ↦ 1 / s) :=
  isMellinPair_inv_id.rep_left

/-- Non-vacuity witness for `HasMellinStieltjesOnStrip` on the right substrip $\Omega_{0, 1}$
of $F(s) = 1 / s$. -/
theorem hasMellinStieltjesOnStrip_inv_id_right :
    HasMellinStieltjesOnStrip (fun x : ℝ ↦ if x ≤ 1 then (Real.log x : ℂ) else 0)
      (0 : EReal) (1 : EReal) (fun s : ℂ ↦ 1 / s) :=
  isMellinPair_inv_id.rep_right

/-- Non-vacuity instantiation of both Remark 3.5 Mellin transition formulas
(`cor_finitepoles_mellin` and `lem_transitionforfinite_mellin`) on $F(s) = 1 / s$ across
$\mathrm{Re}\,s = 0$. -/
theorem mellin_inv_id_transition_witness (t : ℝ) (ht : 0 < t) :
    ((if t ≤ 1 then (Real.log t : ℂ) else 0) -
        (if 1 < t then -(Real.log t : ℂ) else 0) =
      TauCeti.Contour.residue (fun s : ℂ ↦ (1 - (t : ℂ) ^ (-s)) * (1 / s) / s) 0 ∧
      (if t ≤ 1 then (Real.log t : ℂ) else 0) -
        (if 1 < t then -(Real.log t : ℂ) else 0) = (Real.log t : ℂ)) ∧
      ((if t ≤ 1 then (1 : ℂ) else 0) - (if 1 < t then (-1 : ℂ) else 0) =
        (t : ℂ) ^ (-(((0 : ℝ) : ℂ) * Complex.I)) *
          (1 * ((Real.log (1 / t) : ℂ) ^ (1 - 1) / ((1 - 1).factorial : ℂ))) ∧
        (if t ≤ 1 then (1 : ℂ) else 0) - (if 1 < t then (-1 : ℂ) else 0) = 1) := by
  have hPL : SatisfiesPLCondition (fun s : ℂ ↦ 1 / s) (-1) 1 :=
    { hab := by norm_num
      meromorphicOn := fun s _ ↦ (analyticAt_const (v := (1 : ℂ))).meromorphicAt.div
        analyticAt_id.meromorphicAt
      continuousOn_boundary := fun s hs ↦ by
        have hs0 : s ≠ 0 := by
          intro h0
          rw [h0, Complex.zero_re] at hs
          norm_num at hs
        exact (continuousAt_const.div continuousAt_id hs0).continuousWithinAt
      exists_bound := by
        refine ⟨1, one_pos, 1, one_pos, 1, one_pos, 1, one_pos, ?_, ?_⟩
        · rw [show |(1 : ℝ) - (-1)| = 2 by norm_num]
          linarith [Real.pi_gt_three]
        · intro x _ y hy
          have hnorm : 1 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
            calc (1 : ℝ) ≤ |y| := hy
              _ = |((x : ℂ) + (y : ℂ) * Complex.I).im| := by simp
              _ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
          have hle1 : ‖(1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 1 := by
            rw [norm_div, norm_one]
            exact div_le_self zero_le_one hnorm
          have hexp : (1 : ℝ) ≤ 1 * Real.exp (1 * Real.exp (1 * |y|)) := by
            rw [one_mul]
            conv_lhs => rw [← Real.exp_zero]
            exact Real.exp_le_exp.2 (mul_nonneg zero_le_one (Real.exp_pos _).le)
          exact hle1.trans hexp }
  have hAn : ∀ s ∈ verticalStrip (-1 : EReal) (1 : EReal),
      (∀ p ∈ ({0} : Finset ℝ), s ≠ (p : ℂ) * Complex.I) →
      AnalyticAt ℂ (fun s : ℂ ↦ 1 / s) s := fun s _ hp ↦
    analyticAt_const.div analyticAt_id (by simpa using hp 0 (Finset.mem_singleton_self 0))
  have hg : ∀ p ∈ ({0} : Finset ℝ), AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) ((p : ℂ) * Complex.I) :=
    fun _ _ ↦ analyticAt_const
  have hLaurent : ∀ p ∈ ({0} : Finset ℝ),
      (fun s : ℂ ↦ 1 / s) =ᶠ[𝓝[≠] ((p : ℂ) * Complex.I)]
        fun s ↦ (0 : ℂ) + ∑ k ∈ Finset.Icc 1 1, (1 : ℂ) / (s - (p : ℂ) * Complex.I) ^ k := by
    intro p hp
    rcases Finset.mem_singleton.1 hp with rfl
    filter_upwards with s
    simp
  have hcor := cor_finitepoles_mellin (a := -1) (b := 1) (by norm_num) (by norm_num)
    isMellinPair_inv_id hPL hAn t ht
  simp only [Finset.sum_singleton, Complex.ofReal_zero, zero_mul] at hcor
  have hcont : ContinuousOn
      (fun u : ℝ ↦ (if u ≤ 1 then (1 : ℂ) else 0) - (if 1 < u then (-1 : ℂ) else 0))
      (Ioi 0) := by
    have heq : (fun u : ℝ ↦ (if u ≤ 1 then (1 : ℂ) else 0) - (if 1 < u then (-1 : ℂ) else 0)) =
        fun _ ↦ (1 : ℂ) := by
      ext u
      by_cases hu : u ≤ 1
      · simp [hu, not_lt.2 hu]
      · simp [hu, lt_of_not_ge hu]
    rw [heq]
    exact continuousOn_const
  have hlem := lem_transitionforfinite_mellin (a := -1) (b := 1) (by norm_num) (by norm_num)
    isAbsContMellinPair_inv_id hPL hAn (r := fun _ ↦ 1) (a_coeff := fun _ _ ↦ 1)
    (h_hol := fun _ _ ↦ 0) hg hLaurent hcont t ht
  simp only [Finset.sum_singleton, Finset.Icc_self] at hlem
  have hlog_eq : (if t ≤ 1 then (Real.log t : ℂ) else 0) -
      (if 1 < t then -(Real.log t : ℂ) else 0) = (Real.log t : ℂ) := by
    by_cases ht1 : t ≤ 1
    · simp [ht1, not_lt.2 ht1]
    · simp [ht1, lt_of_not_ge ht1]
  have hone_eq : (if t ≤ 1 then (1 : ℂ) else 0) - (if 1 < t then (-1 : ℂ) else 0) = 1 := by
    by_cases ht1 : t ≤ 1
    · simp [ht1, not_lt.2 ht1]
    · simp [ht1, lt_of_not_ge ht1]
  exact ⟨⟨hcor, hlog_eq⟩, ⟨hlem, hone_eq⟩⟩

end Papers.arxiv_2604_04162
