module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. S. Hallyburton, I. Giorgio, C.
   Rodriguez, "One-dimensional second-gradient elasticity: pantograph-inspired energies and
   solitary waves", arXiv:2610.36198 (v1), https://arxiv.org/abs/2610.36198. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_36198.Kinematics

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact

/-!
# Principle of Virtual Power, Mechanical Energy Balance, and Displacement Dynamics

Formalizes Sections 2.2–2.7 (the Principle of Virtual Power, localization to the second-gradient
field equation and endpoint contact actions, balance of linear momentum, kinetic-energy identity,
hyperelastic constitutive relations and global mechanical energy balance, and the fully expanded
fourth-order displacement equation of motion), Section 4.1 constitutive relations and matched
effective tension, and Section 1.2 (the spring–pantograph energy of Giorgio et al., Boussinesq
rescaling, and nonexistence of finite-energy solitary waves) of R. S. Hallyburton, I. Giorgio,
and C. Rodriguez, *One-dimensional second-gradient elasticity: pantograph-inspired energies and
solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `partialF`, `partialH`: first partial derivatives `\partial_1, \partial_2` of a real-valued
  function on `\mathbb{R} \times \mathbb{R}`.
* `internalVirtualPower`, `externalVirtualPower`: internal and external virtual power functionals
  on a reference subinterval `(a, b)`.
* `localized_internal_virtual_power`: double integration by parts of the internal virtual power.
* `principle_of_virtual_power_localization`: localization of the Principle of Virtual Power to
  the field equation `\partial_X(P - \partial_X M) + B_{\mathrm{tot}} = 0` on `[a, b]` and the
  four endpoint contact actions `\tau_a, \tau_b, \mu_a, \mu_b`.
* `intervalOutwardNormal`, `outwardNormal_contact_actions`: outward-unit-normal representation of
  endpoint tractions and double forces.
* `linearMomentum`, `kineticEnergy`, `totalMechanicalEnergy`: linear momentum, kinetic energy,
  and total mechanical energy of a reference subinterval `(a, b)`.
* `balance_of_linear_momentum`, `kinetic_energy_identity`, `global_energy_balance`,
  `global_energy_conservation`: momentum balance, kinetic-energy power balance, and total
  mechanical energy balance / conservation derived via differentiation under the integral sign.
* `expanded_deriv_P`, `expanded_deriv_M`, `expanded_second_deriv_M`,
  `fully_expanded_dynamic_equation`: chain-rule expansion of the homogeneous second-gradient
  effective tension and fourth-order equation of motion in displacement form.
* `matchedPiolaForce`, `matchedPiolaDoubleForce`, `matched_constitutive_relations`,
  `matched_effective_tension`: constitutive Piola force and double force for matched
  pantograph-inspired energies and factorization of `P - \partial_X M`.
* `giorgioEnergy`, `giorgio_dynamic_equation`, `giorgio_boussinesq_rescaling`,
  `giorgio_no_nontrivial_solitary_wave`: spring–pantograph stored energy, fourth-order wave
  equation, generalized good Boussinesq rescaling, and nonexistence of nontrivial solitary waves.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 1.2
(lines 263–291), Sections 2.2–2.7
(lines 488–788, `\label{internal-virtual-power}` through
`\label{fully-expanded-dynamic-equation}`), and Section 4.1 (lines 1221–1242).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter MeasureTheory Set Topology intervalIntegral

/-! ### Partial Derivatives and Private Calculus Helpers -/

/-- First partial derivative `\partial_1 \Phi(x, y) = \partial_x \Phi(x, y)` of a function
`\Phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}`. -/
noncomputable def partialF (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ Φ (x, p.2)) p.1

lemma partialF_def (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialF Φ p = deriv (fun x ↦ Φ (x, p.2)) p.1 := by
  rfl

/-- Second partial derivative `\partial_2 \Phi(x, y) = \partial_y \Phi(x, y)` of a function
`\Phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}`. -/
noncomputable def partialH (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ Φ (p.1, y)) p.2

lemma partialH_def (Φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialH Φ p = deriv (fun y ↦ Φ (p.1, y)) p.2 := by
  rfl

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} {m k : ℕ}
    (hf : ContDiffAt ℝ (m + k : ℕ) f x) :
    ContDiffAt ℝ (m : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing m with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : ContDiffAt ℝ ((m + 1) + k : ℕ) f x := by
      have heq : (m + 1) + k = m + (k + 1) := by omega
      rwa [heq]
    have hd : ContDiffAt ℝ (m : ℕ) (deriv (iteratedDeriv k f)) x :=
      (ih h1).derivWithin (by norm_cast)
    simpa [iteratedDeriv_succ] using hd

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have h1 : ContDiffAt ℝ (1 + k : ℕ) f x := by
    have heq : 1 + k = k + 1 := by omega
    rwa [heq]
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv h1).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_sub_deriv {P M : ℝ → ℝ} {X : ℝ}
    (hP : ContDiffAt ℝ (1 : ℕ) P X) (hM : ContDiffAt ℝ (2 : ℕ) M X) :
    HasDerivAt (fun x ↦ P x - deriv M x) (deriv P X - iteratedDeriv 2 M X) X := by
  have h1 : HasDerivAt P (deriv P X) X := (hP.differentiableAt (by simp)).hasDerivAt
  have h2 : HasDerivAt (deriv M) (iteratedDeriv 2 M X) X := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) hM
  exact h1.fun_sub h2

private lemma partialF_eq_fderiv {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ Φ p) :
    partialF Φ p = fderiv ℝ Φ p (1, 0) := by
  rw [partialF_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hΦ.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

private lemma partialH_eq_fderiv {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ Φ p) :
    partialH Φ p = fderiv ℝ Φ p (0, 1) := by
  rw [partialH_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hΦ.hasFDerivAt.comp_hasDerivAt p.2 h1).deriv

private lemma contDiffAt_partialF {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hΦ : ContDiffAt ℝ (n + 1 : ℕ) Φ p) :
    ContDiffAt ℝ (n : ℕ) (partialF Φ) p := by
  have hev : partialF Φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ Φ q (1, 0) := by
    filter_upwards [hΦ.eventually (by simp)] with q hq
    exact partialF_eq_fderiv (hq.differentiableAt (by simp))
  exact ((hΦ.fderiv_right (m := n) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

private lemma contDiffAt_partialH {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hΦ : ContDiffAt ℝ (n + 1 : ℕ) Φ p) :
    ContDiffAt ℝ (n : ℕ) (partialH Φ) p := by
  have hev : partialH Φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ Φ q (0, 1) := by
    filter_upwards [hΦ.eventually (by simp)] with q hq
    exact partialH_eq_fderiv (hq.differentiableAt (by simp))
  exact ((hΦ.fderiv_right (m := n) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

private lemma partialH_partialF_eq_partialF_partialH {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΦ : ContDiffAt ℝ (2 : ℕ) Φ p) :
    partialH (partialF Φ) p = partialF (partialH Φ) p := by
  have hsymm : IsSymmSndFDerivAt ℝ Φ p := hΦ.isSymmSndFDerivAt (by simp)
  have hevF : partialF Φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ Φ q (1, 0) := by
    filter_upwards [hΦ.eventually (by simp)] with q hq
    exact partialF_eq_fderiv (hq.differentiableAt (by simp))
  have hevH : partialH Φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ Φ q (0, 1) := by
    filter_upwards [hΦ.eventually (by simp)] with q hq
    exact partialH_eq_fderiv (hq.differentiableAt (by simp))
  have hdiff : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
    (hΦ.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have h1 : partialH (partialF Φ) p = fderiv ℝ (fderiv ℝ Φ) p (0, 1) (1, 0) := by
    rw [partialH_eq_fderiv ((contDiffAt_partialF (n := 1) hΦ).differentiableAt (by simp)),
      Filter.EventuallyEq.fderiv_eq hevF]
    simp [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) p)).fderiv]
  have h2 : partialF (partialH Φ) p = fderiv ℝ (fderiv ℝ Φ) p (1, 0) (0, 1) := by
    rw [partialF_eq_fderiv ((contDiffAt_partialH (n := 1) hΦ).differentiableAt (by simp)),
      Filter.EventuallyEq.fderiv_eq hevH]
    simp [(hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) p)).fderiv]
  rw [h1, h2, hsymm.eq]

private lemma hasDerivAt_comp_pair {G : ℝ × ℝ → ℝ} {f g : ℝ → ℝ} {X f' g' : ℝ}
    (hG : DifferentiableAt ℝ G (f X, g X))
    (hf : HasDerivAt f f' X) (hg : HasDerivAt g g' X) :
    HasDerivAt (fun x ↦ G (f x, g x))
      (partialF G (f X, g X) * f' + partialH G (f X, g X) * g') X := by
  have hcomp := hG.hasFDerivAt.comp_hasDerivAt X (HasDerivAt.prodMk hf hg)
  have hdecomp : (f', g') = f' • ((1 : ℝ), (0 : ℝ)) + g' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialF_eq_fderiv hG, ← partialH_eq_fderiv hG] at hcomp
  simpa [Function.comp_def, mul_comm] using hcomp

private lemma hasDerivAt_partial_snd {Φ : ℝ × ℝ → ℝ} {x y : ℝ}
    (hΦ : ContDiffAt ℝ (1 : ℕ) Φ (x, y)) :
    HasDerivAt (fun t ↦ Φ (x, t)) (partialH Φ (x, y)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hd := (hΦ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y h1
  rw [← partialH_eq_fderiv (hΦ.differentiableAt (by simp))] at hd
  simpa [Function.comp_def] using hd

private lemma hasDerivAt_integral_of_C1_param {f f_t : ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (uIcc a b ×ˢ s))
    (hcont_t : ContinuousOn (fun p : ℝ × ℝ ↦ f_t p.1 p.2) (uIcc a b ×ˢ s))
    (hdiff : ∀ X ∈ uIcc a b, ∀ t ∈ s, HasDerivAt (fun τ ↦ f X τ) (f_t X t) t) :
    HasDerivAt (fun t ↦ ∫ X in a..b, f X t) (∫ X in a..b, f_t X t₀) t₀ := by
  rcases Metric.mem_nhds_iff.mp hs with ⟨δ, hδ, hball⟩
  set K : Set ℝ := Metric.closedBall t₀ (δ / 2)
  have hK_nhds : K ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ (half_pos hδ)
  have hK_sub : K ⊆ s := fun t ht ↦ hball (by
    rw [Metric.mem_closedBall] at ht; rw [Metric.mem_ball]; linarith)
  have hcomp : IsCompact (uIcc a b ×ˢ K) := isCompact_uIcc.prod (isCompact_closedBall t₀ (δ / 2))
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hcont_t.mono (prod_mono Subset.rfl hK_sub))
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun X ↦ f X t) (volume.restrict (uIoc a b)) := by
    filter_upwards [hK_nhds] with t ht
    have hct : ContinuousOn (fun X ↦ f X t) (uIcc a b) :=
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun X hX ↦ ⟨hX, hK_sub ht⟩)
    exact (hct.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (fun X ↦ f X t₀) volume a b :=
    (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun X hX ↦ ⟨hX, mem_of_mem_nhds hs⟩)).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (fun X ↦ f_t X t₀) (volume.restrict (uIoc a b)) :=
    ((hcont_t.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun X hX ↦ ⟨hX, mem_of_mem_nhds hs⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hK_nhds hF_meas hF_int
    hF'_meas (Eventually.of_forall fun X hX t ht ↦ hC (X, t) ⟨uIoc_subset_uIcc hX, ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun X hX t ht ↦ hdiff X (uIoc_subset_uIcc hX) t (hK_sub ht))).2

private lemma hermite_boundary_vanish {a b c₁ c₂ c₃ c₄ : ℝ} (hab : a < b)
    (hbdry : ∀ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w →
      c₁ * w a + c₂ * w b + c₃ * deriv w a + c₄ * deriv w b = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  set L : ℝ := b - a
  have hL : L ≠ 0 := (sub_pos.mpr hab).ne'
  let t : ℝ → ℝ := fun x ↦ (x - a) / L
  have ht_cd : ContDiff ℝ (⊤ : ℕ∞) t := (contDiff_id.sub contDiff_const).div_const L
  have ht_d : ∀ x, HasDerivAt t L⁻¹ x := fun x ↦ by
    simpa [one_div] using ((hasDerivAt_id x).sub_const a).div_const L
  have hta : t a = 0 := by simp [t]
  have htb : t b = 1 := by simp [t, L, div_self hL]
  let w₁ : ℝ → ℝ := fun x ↦ (1 - t x) ^ 2 * (1 + 2 * t x)
  have hw₁ : ∀ x, HasDerivAt w₁ (-6 * t x * (1 - t x) * L⁻¹) x := fun x ↦ by
    have h1 := ((ht_d x).const_sub 1).fun_pow 2
    have h2 : HasDerivAt (fun y ↦ 1 + 2 * t y) (2 * L⁻¹) x := by
      simpa using ((ht_d x).const_mul 2).const_add 1
    convert h1.fun_mul h2 using 1; ring
  have h1 := hbdry w₁ (((contDiff_const.sub ht_cd).pow 2).mul
    (contDiff_const.add (contDiff_const.mul ht_cd)))
  simp only [w₁, hta, htb, (hw₁ a).deriv, (hw₁ b).deriv] at h1
  let w₂ : ℝ → ℝ := fun x ↦ t x ^ 2 * (3 - 2 * t x)
  have hw₂ : ∀ x, HasDerivAt w₂ (6 * t x * (1 - t x) * L⁻¹) x := fun x ↦ by
    convert ((ht_d x).fun_pow 2).fun_mul (((ht_d x).const_mul 2).const_sub 3) using 1; ring
  have h2 := hbdry w₂ ((ht_cd.pow 2).mul (contDiff_const.sub (contDiff_const.mul ht_cd)))
  simp only [w₂, hta, htb, (hw₂ a).deriv, (hw₂ b).deriv] at h2
  let w₃ : ℝ → ℝ := fun x ↦ L * t x * (1 - t x) ^ 2
  have hw₃ : ∀ x, HasDerivAt w₃ ((1 - t x) * (1 - 3 * t x)) x := fun x ↦ by
    convert ((ht_d x).const_mul L).fun_mul (((ht_d x).const_sub 1).fun_pow 2) using 1
    field_simp [hL]; ring
  have h3 := hbdry w₃ ((contDiff_const.mul ht_cd).mul ((contDiff_const.sub ht_cd).pow 2))
  simp only [w₃, hta, htb, (hw₃ a).deriv, (hw₃ b).deriv] at h3
  let w₄ : ℝ → ℝ := fun x ↦ L * t x ^ 2 * (t x - 1)
  have hw₄ : ∀ x, HasDerivAt w₄ (t x * (3 * t x - 2)) x := fun x ↦ by
    convert (((ht_d x).fun_pow 2).const_mul L).fun_mul ((ht_d x).sub_const 1) using 1
    field_simp [hL]; ring
  have h4 := hbdry w₄ ((contDiff_const.mul (ht_cd.pow 2)).mul (ht_cd.sub contDiff_const))
  simp only [w₄, hta, htb, (hw₄ a).deriv, (hw₄ b).deriv] at h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Section 2.2: Virtual Power and Contact Actions -/

/-- The internal virtual power of a one-dimensional second-gradient continuum on `(a, b)`
evaluated at virtual velocity `w`:
`\mathscr{P}_{\mathrm{int}}((a,b); w) = \int_a^b (P w' + M w'')\,dX`. -/
noncomputable def internalVirtualPower (a b : ℝ) (P M w : ℝ → ℝ) : ℝ :=
  ∫ X in a..b, (P X * deriv w X + M X * iteratedDeriv 2 w X)

lemma internalVirtualPower_def (a b : ℝ) (P M w : ℝ → ℝ) :
    internalVirtualPower a b P M w =
      ∫ X in a..b, (P X * deriv w X + M X * iteratedDeriv 2 w X) := by
  rfl

/-- The external virtual power on `(a, b)` due to total body force `Btot`, endpoint forces
`\tau_a, \tau_b`, and endpoint double forces `\mu_a, \mu_b`:
`\mathscr{P}_{\mathrm{ext}}((a,b); w) = \int_a^b B_{\mathrm{tot}} w\,dX
  + \tau_a w(a) + \tau_b w(b) - \mu_a w'(a) + \mu_b w'(b)`. -/
noncomputable def externalVirtualPower (a b : ℝ) (Btot : ℝ → ℝ)
    (τa τb μa μb : ℝ) (w : ℝ → ℝ) : ℝ :=
  (∫ X in a..b, Btot X * w X) + τa * w a + τb * w b - μa * deriv w a + μb * deriv w b

lemma externalVirtualPower_def (a b : ℝ) (Btot : ℝ → ℝ) (τa τb μa μb : ℝ) (w : ℝ → ℝ) :
    externalVirtualPower a b Btot τa τb μa μb w =
      (∫ X in a..b, Btot X * w X) + τa * w a + τb * w b -
        μa * deriv w a + μb * deriv w b := by
  rfl

/-- Double integration by parts of the internal virtual power: if `P` is `C^1` and `M, w` are `C^2`
at every point of `uIcc a b`, then
`\mathscr{P}_{\mathrm{int}}((a,b); w) = \int_a^b (-P' + M'') w\,dX
  + [(P - M') w + M w']_a^b`. -/
theorem localized_internal_virtual_power {a b : ℝ} {P M w : ℝ → ℝ}
    (hP : ∀ X ∈ uIcc a b, ContDiffAt ℝ (1 : ℕ) P X)
    (hM : ∀ X ∈ uIcc a b, ContDiffAt ℝ (2 : ℕ) M X)
    (hw : ∀ X ∈ uIcc a b, ContDiffAt ℝ (2 : ℕ) w X) :
    internalVirtualPower a b P M w =
      (∫ X in a..b, (-deriv P X + iteratedDeriv 2 M X) * w X) +
        ((P b - deriv M b) * w b + M b * deriv w b) -
        ((P a - deriv M a) * w a + M a * deriv w a) := by
  rw [internalVirtualPower_def]
  have hP_c : ContinuousOn P (uIcc a b) := fun X hX ↦ (hP X hX).continuousAt.continuousWithinAt
  have hP'_c : ContinuousOn (deriv P) (uIcc a b) := fun X hX ↦
    ((hP X hX).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hM_c : ContinuousOn M (uIcc a b) := fun X hX ↦ (hM X hX).continuousAt.continuousWithinAt
  have hM'_c : ContinuousOn (deriv M) (uIcc a b) := fun X hX ↦
    ((hM X hX).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hM''_c : ContinuousOn (iteratedDeriv 2 M) (uIcc a b) := fun X hX ↦
    (contDiffAt_iteratedDeriv (m := 0) (k := 2) (hM X hX)).continuousAt.continuousWithinAt
  have hw_c : ContinuousOn w (uIcc a b) := fun X hX ↦ (hw X hX).continuousAt.continuousWithinAt
  have hw'_c : ContinuousOn (deriv w) (uIcc a b) := fun X hX ↦
    ((hw X hX).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hw''_c : ContinuousOn (iteratedDeriv 2 w) (uIcc a b) := fun X hX ↦
    (contDiffAt_iteratedDeriv (m := 0) (k := 2) (hw X hX)).continuousAt.continuousWithinAt
  have hsplit : ∫ X in a..b, (P X * deriv w X + M X * iteratedDeriv 2 w X) =
      (∫ X in a..b, P X * deriv w X) + ∫ X in a..b, M X * iteratedDeriv 2 w X :=
    integral_add (hP_c.mul hw'_c).intervalIntegrable (hM_c.mul hw''_c).intervalIntegrable
  have hibp1 : ∫ X in a..b, P X * deriv w X =
      P b * w b - P a * w a - ∫ X in a..b, deriv P X * w X :=
    integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ ((hP x hx).differentiableAt (by simp)).hasDerivAt)
      (fun x hx ↦ ((hw x hx).differentiableAt (by simp)).hasDerivAt)
      hP'_c.intervalIntegrable hw'_c.intervalIntegrable
  have hibp2 : ∫ X in a..b, M X * iteratedDeriv 2 w X =
      M b * deriv w b - M a * deriv w a - ∫ X in a..b, deriv M X * deriv w X :=
    integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ ((hM x hx).differentiableAt (by simp)).hasDerivAt)
      (fun x hx ↦ by
        simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hw x hx))
      hM'_c.intervalIntegrable hw''_c.intervalIntegrable
  have hibp3 : ∫ X in a..b, deriv M X * deriv w X =
      deriv M b * w b - deriv M a * w a - ∫ X in a..b, iteratedDeriv 2 M X * w X :=
    integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ by
        simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hM x hx))
      (fun x hx ↦ ((hw x hx).differentiableAt (by simp)).hasDerivAt)
      hM''_c.intervalIntegrable hw'_c.intervalIntegrable
  have hcomb : (∫ X in a..b, (-deriv P X + iteratedDeriv 2 M X) * w X) =
      -(∫ X in a..b, deriv P X * w X) + ∫ X in a..b, iteratedDeriv 2 M X * w X := by
    have h1 : IntervalIntegrable (fun X ↦ -(deriv P X * w X)) volume a b :=
      (hP'_c.mul hw_c).intervalIntegrable.neg
    have h2 : IntervalIntegrable (fun X ↦ iteratedDeriv 2 M X * w X) volume a b :=
      (hM''_c.mul hw_c).intervalIntegrable
    rw [← intervalIntegral.integral_neg, ← integral_add h1 h2]
    exact integral_congr fun X _ ↦ by ring
  rw [hsplit, hibp1, hibp2, hibp3, hcomb]
  ring

/-- Localization of the Principle of Virtual Power: if `a < b`, `P` is `C^1` on `[a, b]`,
`M` is `C^2` on `[a, b]`, `B_{\mathrm{tot}}` is continuous on `[a, b]`, and
`\mathscr{P}_{\mathrm{int}}((a,b); w) = \mathscr{P}_{\mathrm{ext}}((a,b); w)` holds for every
smooth virtual velocity `w \in C^\infty(\mathbb{R})`, then:
1. the governing field equation `\partial_X(P - \partial_X M) + B_{\mathrm{tot}} = 0` holds at
   every point of `[a, b]`, and
2. the endpoint contact actions satisfy
   `\tau_a = -(P - M')(a)`, `\tau_b = (P - M')(b)`, `\mu_a = M(a)`, and `\mu_b = M(b)`. -/
theorem principle_of_virtual_power_localization {a b τa τb μa μb : ℝ} {P M Btot : ℝ → ℝ}
    (hab : a < b)
    (hP : ∀ X ∈ Icc a b, ContDiffAt ℝ (1 : ℕ) P X)
    (hM : ∀ X ∈ Icc a b, ContDiffAt ℝ (2 : ℕ) M X)
    (hB : ContinuousOn Btot (Icc a b))
    (hpvp : ∀ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w →
      internalVirtualPower a b P M w = externalVirtualPower a b Btot τa τb μa μb w) :
    (∀ X ∈ Icc a b, deriv (fun x ↦ P x - deriv M x) X + Btot X = 0) ∧
    (τa = -(P a - deriv M a) ∧ τb = P b - deriv M b ∧ μa = M a ∧ μb = M b) := by
  set R : ℝ → ℝ := fun X ↦ deriv (fun x ↦ P x - deriv M x) X + Btot X
  have hP'_c : ContinuousOn (deriv P) (Icc a b) := fun X hX ↦
    ((hP X hX).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hM''_c : ContinuousOn (iteratedDeriv 2 M) (Icc a b) := fun X hX ↦
    (contDiffAt_iteratedDeriv (m := 0) (k := 2) (hM X hX)).continuousAt.continuousWithinAt
  have hR_eq : ∀ X ∈ Icc a b, R X = deriv P X - iteratedDeriv 2 M X + Btot X := fun X hX ↦ by
    dsimp only [R]; rw [(hasDerivAt_sub_deriv (hP X hX) (hM X hX)).deriv]
  have hR_c : ContinuousOn R (Icc a b) := ((hP'_c.sub hM''_c).add hB).congr hR_eq
  have hvar : ∀ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w →
      (∫ X in a..b, R X * w X) +
        (τa + (P a - deriv M a)) * w a + (τb - (P b - deriv M b)) * w b +
        (M a - μa) * deriv w a + (μb - M b) * deriv w b = 0 := by
    intro w hw
    have hloc := localized_internal_virtual_power
      (fun X hX ↦ hP X (uIcc_of_le hab.le ▸ hX)) (fun X hX ↦ hM X (uIcc_of_le hab.le ▸ hX))
      (fun _ _ ↦ (hw.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    have heq := hpvp w hw
    rw [hloc, externalVirtualPower_def] at heq
    have hB_int : IntervalIntegrable (fun X ↦ Btot X * w X) volume a b :=
      (hB.mul hw.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
    have hPM_int : IntervalIntegrable
        (fun X ↦ (-deriv P X + iteratedDeriv 2 M X) * w X) volume a b :=
      ((hP'_c.neg.add hM''_c).mul hw.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
    have hint_comb : ∫ X in a..b, R X * w X = (∫ X in a..b, Btot X * w X) -
        ∫ X in a..b, (-deriv P X + iteratedDeriv 2 M X) * w X := by
      rw [← integral_sub hB_int hPM_int]
      refine integral_congr fun X hX ↦ ?_
      rw [uIcc_of_le hab.le] at hX; rw [hR_eq X hX]; ring
    linarith
  have hR_Ioo : ∀ X ∈ Ioo a b, R X = 0 := by
    intro X₀ hX₀
    by_contra hne
    have hsign : ∀ᶠ x in 𝓝 X₀, 0 < R x * R X₀ :=
      ((hR_c.continuousAt (Icc_mem_nhds hX₀.1 hX₀.2)).mul continuousAt_const).eventually
        (Ioi_mem_nhds (mul_self_pos.mpr hne))
    rcases Metric.mem_nhds_iff.mp hsign with ⟨δ₁, hδ₁, hball₁⟩
    set m : ℝ := min (min δ₁ (X₀ - a)) (b - X₀)
    have hm_pos : 0 < m := lt_min (lt_min hδ₁ (sub_pos.mpr hX₀.1)) (sub_pos.mpr hX₀.2)
    have hrOut_pos : 0 < m / 2 := half_pos hm_pos
    have hrOut_lt_δ₁ : m / 2 < δ₁ := by
      have : m ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _); linarith
    have hrOut_lt_a : m / 2 < X₀ - a := by
      have : m ≤ X₀ - a := le_trans (min_le_left _ _) (min_le_right _ _); linarith
    have hrOut_lt_b : m / 2 < b - X₀ := by
      have : m ≤ b - X₀ := min_le_right _ _; linarith
    let φ : ContDiffBump X₀ := ⟨m / 4, m / 2, by linarith, by linarith⟩
    have hφ_za : ∀ᶠ x in 𝓝 a, φ x = 0 := by
      have hd : m / 2 < dist a X₀ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hX₀.1)]; linarith
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (Ioi_mem_nhds hd)] with x hx using φ.zero_of_le_dist hx.le
    have hφ_zb : ∀ᶠ x in 𝓝 b, φ x = 0 := by
      have hd : m / 2 < dist b X₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hX₀.2)]; linarith
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (Ioi_mem_nhds hd)] with x hx using φ.zero_of_le_dist hx.le
    have hφ'a : deriv (fun x ↦ φ x) a = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hφ_za, deriv_const]
    have hφ'b : deriv (fun x ↦ φ x) b = 0 := by
      rw [Filter.EventuallyEq.deriv_eq hφ_zb, deriv_const]
    have hint0 : ∫ X in a..b, R X * φ X = 0 := by
      have h := hvar (fun x ↦ φ x) φ.contDiff
      simp only [hφ_za.self_of_nhds, hφ_zb.self_of_nhds, hφ'a, hφ'b, mul_zero, add_zero] at h
      exact h
    have hmul0 : ∫ X in a..b, (R X * R X₀) * φ X = 0 := by
      have : (fun X ↦ (R X * R X₀) * φ X) = fun X ↦ R X₀ * (R X * φ X) := by ext X; ring
      rw [this, intervalIntegral.integral_const_mul, hint0, mul_zero]
    have hnonneg : ∀ X ∈ Ioc a b, 0 ≤ (R X * R X₀) * φ X := fun X _ ↦ by
      by_cases hmem : X ∈ Metric.ball X₀ (m / 2)
      · exact mul_nonneg (hball₁ (Metric.ball_subset_ball hrOut_lt_δ₁.le hmem)).le φ.nonneg
      · rw [φ.zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball] using hmem)), mul_zero]
    have hlt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab continuousOn_const
      ((hR_c.mul continuousOn_const).mul φ.continuous.continuousOn) hnonneg
      ⟨X₀, Ioo_subset_Icc_self hX₀,
        mul_pos (mul_self_pos.mpr hne) (φ.pos_of_mem_ball (Metric.mem_ball_self hrOut_pos))⟩
    change (∫ _ in a..b, (0 : ℝ)) < ∫ X in a..b, (R X * R X₀) * φ X at hlt
    rw [intervalIntegral.integral_zero, hmul0] at hlt
    exact lt_irrefl _ hlt
  have hR_Icc : ∀ X ∈ Icc a b, R X = 0 := fun X hX ↦ by
    have : (𝓝[Ioo a b] X).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ hX)
    exact tendsto_nhds_unique
      ((hR_c X hX).mono_left (nhdsWithin_mono X Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hR_Ioo y hy).symm))
  refine ⟨hR_Icc, ?_⟩
  have hbdry := hermite_boundary_vanish hab (c₁ := τa + (P a - deriv M a))
    (c₂ := τb - (P b - deriv M b)) (c₃ := M a - μa) (c₄ := μb - M b) fun w hw ↦ by
    have h := hvar w hw
    have hint : ∫ X in a..b, R X * w X = 0 := by
      rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
      refine integral_congr fun X hX ↦ ?_
      rw [hR_Icc X (uIcc_of_le hab.le ▸ hX), zero_mul]
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Outward unit normal to an interval `(a, b)` evaluated at its endpoints:
`-1` at the left endpoint `a`, `+1` at the right endpoint `b`, and `0` elsewhere. -/
noncomputable def intervalOutwardNormal (a b x : ℝ) : ℝ :=
  if x = a then -1 else if x = b then 1 else 0

lemma intervalOutwardNormal_def (a b x : ℝ) :
    intervalOutwardNormal a b x = if x = a then -1 else if x = b then 1 else 0 := by
  rfl

@[simp]
lemma intervalOutwardNormal_left (a b : ℝ) : intervalOutwardNormal a b a = -1 := by
  simp [intervalOutwardNormal]

lemma intervalOutwardNormal_right {a b : ℝ} (hab : a < b) :
    intervalOutwardNormal a b b = 1 := by
  simp [intervalOutwardNormal, hab.ne']

/-- Outward-unit-normal formulation of the second-gradient endpoint contact actions from the
Principle of Virtual Power: `\tau = (P - M') N_J` and `\mu = M = N_J M N_J` at both endpoints
`a` and `b` of `J = (a, b)`. -/
theorem outwardNormal_contact_actions {a b τa τb μa μb : ℝ} {P M Btot : ℝ → ℝ}
    (hab : a < b)
    (hP : ∀ X ∈ Icc a b, ContDiffAt ℝ (1 : ℕ) P X)
    (hM : ∀ X ∈ Icc a b, ContDiffAt ℝ (2 : ℕ) M X)
    (hB : ContinuousOn Btot (Icc a b))
    (hpvp : ∀ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w →
      internalVirtualPower a b P M w = externalVirtualPower a b Btot τa τb μa μb w) :
    τa = (P a - deriv M a) * intervalOutwardNormal a b a ∧
    τb = (P b - deriv M b) * intervalOutwardNormal a b b ∧
    μa = intervalOutwardNormal a b a * M a * intervalOutwardNormal a b a ∧
    μb = intervalOutwardNormal a b b * M b * intervalOutwardNormal a b b := by
  obtain ⟨_, hτa, hτb, hμa, hμb⟩ :=
    principle_of_virtual_power_localization hab hP hM hB hpvp
  rw [intervalOutwardNormal_left, intervalOutwardNormal_right hab]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### Sections 2.3–2.6: Linear Momentum, Kinetic Energy, and Total Energy Balance -/

/-- Linear momentum of a reference subinterval `(a, b)`:
`\mathscr{L}((a,b), t) = \int_a^b \rho_0(X) V(X, t)\,dX`. -/
noncomputable def linearMomentum (a b : ℝ) (ρ₀ V : ℝ → ℝ) : ℝ :=
  ∫ X in a..b, ρ₀ X * V X

lemma linearMomentum_def (a b : ℝ) (ρ₀ V : ℝ → ℝ) :
    linearMomentum a b ρ₀ V = ∫ X in a..b, ρ₀ X * V X := by
  rfl

/-- Kinetic energy of a reference subinterval `(a, b)`:
`\mathscr{K}((a,b), t) = \frac{1}{2} \int_a^b \rho_0(X) V(X, t)^2\,dX`. -/
noncomputable def kineticEnergy (a b : ℝ) (ρ₀ V : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ X in a..b, ρ₀ X * (V X) ^ 2

lemma kineticEnergy_def (a b : ℝ) (ρ₀ V : ℝ → ℝ) :
    kineticEnergy a b ρ₀ V = (1 / 2) * ∫ X in a..b, ρ₀ X * (V X) ^ 2 := by
  rfl

/-- Total mechanical energy of a reference subinterval `(a, b)`:
`\int_a^b (\frac{1}{2} \rho_0(X) V(X)^2 + \Psi(F(X), H(X)))\,dX`. -/
noncomputable def totalMechanicalEnergy (a b : ℝ) (ρ₀ V F H : ℝ → ℝ)
    (Ψ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ X in a..b, (ρ₀ X / 2 * (V X) ^ 2 + Ψ (F X, H X))

lemma totalMechanicalEnergy_def (a b : ℝ) (ρ₀ V F H : ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ) :
    totalMechanicalEnergy a b ρ₀ V F H Ψ =
      ∫ X in a..b, (ρ₀ X / 2 * (V X) ^ 2 + Ψ (F X, H X)) := by
  rfl

/-- Balance of linear momentum: testing the Principle of Virtual Power with the translational
virtual velocity `w \equiv 1` and body-force decomposition
`B_{\mathrm{tot}} = B - \rho_0 \dot{V}` yields
`\frac{d}{dt} \mathscr{L}((a,b), t)|_{t_0} = \int_a^b B(X, t_0)\,dX + \tau_a + \tau_b`. -/
theorem balance_of_linear_momentum {a b t₀ τa τb μa μb : ℝ}
    {ρ₀ : ℝ → ℝ} {V V_t B P M : ℝ → ℝ → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hρ : ContinuousOn ρ₀ (uIcc a b))
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2) (uIcc a b ×ˢ s))
    (hVt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V_t p.1 p.2) (uIcc a b ×ˢ s))
    (hV_diff : ∀ X ∈ uIcc a b, ∀ t ∈ s, HasDerivAt (fun τ ↦ V X τ) (V_t X t) t)
    (hB_int : IntervalIntegrable (fun X ↦ B X t₀) volume a b)
    (hpvp : ∀ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w →
      internalVirtualPower a b (fun X ↦ P X t₀) (fun X ↦ M X t₀) w =
        externalVirtualPower a b (fun X ↦ B X t₀ - ρ₀ X * V_t X t₀) τa τb μa μb w) :
    HasDerivAt (fun t ↦ linearMomentum a b ρ₀ (fun X ↦ V X t))
      ((∫ X in a..b, B X t₀) + τa + τb) t₀ := by
  have hρ_p : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1) (uIcc a b ×ˢ s) :=
    hρ.comp continuous_fst.continuousOn (fun _ h ↦ h.1)
  have hderiv : HasDerivAt (fun t ↦ linearMomentum a b ρ₀ (fun X ↦ V X t))
      (∫ X in a..b, ρ₀ X * V_t X t₀) t₀ :=
    hasDerivAt_integral_of_C1_param (f := fun X t ↦ ρ₀ X * V X t)
      (f_t := fun X t ↦ ρ₀ X * V_t X t) hs (hρ_p.mul hV_cont) (hρ_p.mul hVt_cont)
      (fun X hX t ht ↦ (hV_diff X hX t ht).const_mul (ρ₀ X))
  have h1 := hpvp (fun _ ↦ 1) contDiff_const
  have hderiv1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext x; simp
  have hiter2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]; simp
  rw [internalVirtualPower_def, externalVirtualPower_def, hderiv1, hiter2] at h1
  simp only [mul_zero, add_zero, intervalIntegral.integral_zero, mul_one, sub_zero] at h1
  have hρVt_int : IntervalIntegrable (fun X ↦ ρ₀ X * V_t X t₀) volume a b :=
    (hρ.mul (hVt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun X hX ↦ ⟨hX, mem_of_mem_nhds hs⟩))).intervalIntegrable
  rw [integral_sub hB_int hρVt_int] at h1
  have heq : (∫ X in a..b, ρ₀ X * V_t X t₀) = (∫ X in a..b, B X t₀) + τa + τb := by linarith
  rwa [heq] at hderiv

/-- Kinetic-energy identity: under the dynamic equation
`\rho_0 \dot{V} = \partial_X(P - \partial_X M) + B`, the time derivative of the kinetic energy
satisfies
`\frac{d}{dt}\mathscr{K}((a,b), t)|_{t_0} = -\mathscr{P}_{\mathrm{int}}((a,b); V(\cdot, t_0))
  + \int_a^b B V\,dX + [(P - M') V + M V']_a^b`. -/
theorem kinetic_energy_identity {a b t₀ : ℝ}
    {ρ₀ : ℝ → ℝ} {V V_t B P M : ℝ → ℝ → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hρ : ContinuousOn ρ₀ (uIcc a b))
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2) (uIcc a b ×ˢ s))
    (hVt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V_t p.1 p.2) (uIcc a b ×ˢ s))
    (hV_diff : ∀ X ∈ uIcc a b, ∀ t ∈ s, HasDerivAt (fun τ ↦ V X τ) (V_t X t) t)
    (hV_space : ∀ X ∈ uIcc a b, ContDiffAt ℝ (2 : ℕ) (fun x ↦ V x t₀) X)
    (hP_space : ∀ X ∈ uIcc a b, ContDiffAt ℝ (1 : ℕ) (fun x ↦ P x t₀) X)
    (hM_space : ∀ X ∈ uIcc a b, ContDiffAt ℝ (2 : ℕ) (fun x ↦ M x t₀) X)
    (hB_cont : ContinuousOn (fun X ↦ B X t₀) (uIcc a b))
    (hdyn : ∀ X ∈ uIcc a b, ρ₀ X * V_t X t₀ =
      deriv (fun x ↦ P x t₀ - deriv (fun y ↦ M y t₀) x) X + B X t₀) :
    HasDerivAt (fun t ↦ kineticEnergy a b ρ₀ (fun X ↦ V X t))
      (-internalVirtualPower a b (fun X ↦ P X t₀) (fun X ↦ M X t₀) (fun X ↦ V X t₀) +
        (∫ X in a..b, B X t₀ * V X t₀) +
        ((P b t₀ - deriv (fun y ↦ M y t₀) b) * V b t₀ +
          M b t₀ * deriv (fun y ↦ V y t₀) b) -
        ((P a t₀ - deriv (fun y ↦ M y t₀) a) * V a t₀ +
          M a t₀ * deriv (fun y ↦ V y t₀) a)) t₀ := by
  have hρ_p : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1) (uIcc a b ×ˢ s) :=
    hρ.comp continuous_fst.continuousOn (fun _ h ↦ h.1)
  have hint_deriv : HasDerivAt (fun t ↦ ∫ X in a..b, ρ₀ X * (V X t) ^ 2)
      (∫ X in a..b, ρ₀ X * (2 * V X t₀ * V_t X t₀)) t₀ :=
    hasDerivAt_integral_of_C1_param (f := fun X t ↦ ρ₀ X * (V X t) ^ 2)
      (f_t := fun X t ↦ ρ₀ X * (2 * V X t * V_t X t)) hs (hρ_p.mul (hV_cont.pow 2))
      (hρ_p.mul ((continuousOn_const.mul hV_cont).mul hVt_cont))
      (fun X hX t ht ↦ by simpa [pow_one] using ((hV_diff X hX t ht).fun_pow 2).const_mul (ρ₀ X))
  have hK_deriv : HasDerivAt (fun t ↦ kineticEnergy a b ρ₀ (fun X ↦ V X t))
      (∫ X in a..b, ρ₀ X * V_t X t₀ * V X t₀) t₀ := by
    have h1 : HasDerivAt (fun t ↦ kineticEnergy a b ρ₀ (fun X ↦ V X t))
        ((1 / 2 : ℝ) * ∫ X in a..b, ρ₀ X * (2 * V X t₀ * V_t X t₀)) t₀ :=
      hint_deriv.const_mul (1 / 2 : ℝ)
    convert h1 using 1
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun X _ ↦ by ring
  have hloc := localized_internal_virtual_power (a := a) (b := b) hP_space hM_space hV_space
  have hP'_c : ContinuousOn (deriv (fun X ↦ P X t₀)) (uIcc a b) := fun X hX ↦
    ((hP_space X hX).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hM''_c : ContinuousOn (iteratedDeriv 2 (fun X ↦ M X t₀)) (uIcc a b) := fun X hX ↦
    (contDiffAt_iteratedDeriv (m := 0) (k := 2) (hM_space X hX)).continuousAt.continuousWithinAt
  have hV0_c : ContinuousOn (fun X ↦ V X t₀) (uIcc a b) := fun X hX ↦
    (hV_space X hX).continuousAt.continuousWithinAt
  have hPM_int : IntervalIntegrable
      (fun X ↦ (-deriv (fun x ↦ P x t₀) X + iteratedDeriv 2 (fun x ↦ M x t₀) X) * V X t₀)
      volume a b := ((hP'_c.neg.add hM''_c).mul hV0_c).intervalIntegrable
  have hdyn_int : ∫ X in a..b, ρ₀ X * V_t X t₀ * V X t₀ =
      -(∫ X in a..b,
        (-deriv (fun x ↦ P x t₀) X + iteratedDeriv 2 (fun x ↦ M x t₀) X) * V X t₀) +
      ∫ X in a..b, B X t₀ * V X t₀ := by
    have hPM_neg : IntervalIntegrable
        (fun X ↦ -((-deriv (fun x ↦ P x t₀) X + iteratedDeriv 2 (fun x ↦ M x t₀) X) * V X t₀))
        volume a b := hPM_int.neg
    have hB_int : IntervalIntegrable (fun X ↦ B X t₀ * V X t₀) volume a b :=
      (hB_cont.mul hV0_c).intervalIntegrable
    rw [← intervalIntegral.integral_neg, ← integral_add hPM_neg hB_int]
    refine integral_congr fun X hX ↦ ?_
    rw [hdyn X hX, (hasDerivAt_sub_deriv (hP_space X hX) (hM_space X hX)).deriv]; ring
  have hrhs : (∫ X in a..b, ρ₀ X * V_t X t₀ * V X t₀) =
      -internalVirtualPower a b (fun X ↦ P X t₀) (fun X ↦ M X t₀) (fun X ↦ V X t₀) +
        (∫ X in a..b, B X t₀ * V X t₀) +
        ((P b t₀ - deriv (fun y ↦ M y t₀) b) * V b t₀ +
          M b t₀ * deriv (fun y ↦ V y t₀) b) -
        ((P a t₀ - deriv (fun y ↦ M y t₀) a) * V a t₀ +
          M a t₀ * deriv (fun y ↦ V y t₀) a) := by rw [hloc, hdyn_int]; ring
  rwa [hrhs] at hK_deriv

/-- Balance of total mechanical energy for a hyperelastic second-gradient material with
stored energy `\Psi(F, H)`, displacement `U(X, t)`, stretch `F = 1 + U_X`, stretch gradient
`H = U_{XX}`, velocity `V = U_t`, constitutive actions `P = \partial_F \Psi(F, H)` and
`M = \partial_H \Psi(F, H)`, and endpoint contact actions `\tau_a, \tau_b, \mu_a, \mu_b`:
`\frac{d}{dt} \int_a^b (\frac{1}{2} \rho_0 V^2 + \Psi(F, H))\,dX|_{t_0}
  = \int_a^b B V\,dX + \tau_a V(a) + \tau_b V(b) - \mu_a V'(a) + \mu_b V'(b)`. -/
theorem global_energy_balance {a b t₀ τa τb μa μb : ℝ}
    {ρ₀ : ℝ → ℝ} {U Ψ : ℝ × ℝ → ℝ} {B : ℝ → ℝ → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hρ : ContinuousOn ρ₀ (uIcc a b))
    (hU : ∀ X ∈ uIcc a b, ∀ t ∈ s, ContDiffAt ℝ (4 : ℕ) U (X, t))
    (hΨ : ∀ X ∈ uIcc a b, ∀ t ∈ s,
      ContDiffAt ℝ (3 : ℕ) Ψ (1 + partialF U (X, t), partialF (partialF U) (X, t)))
    (hB_cont : ContinuousOn (fun X ↦ B X t₀) (uIcc a b))
    (hdyn : ∀ X ∈ uIcc a b,
      let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t₀)
      let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t₀)
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
      ρ₀ X * partialH (partialH U) (X, t₀) = deriv (fun x ↦ P x - deriv M x) X + B X t₀)
    (hτa :
      let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t₀)
      let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t₀)
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
      τa = -(P a - deriv M a))
    (hτb :
      let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t₀)
      let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t₀)
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
      τb = P b - deriv M b)
    (hμa : μa = partialH Ψ (1 + partialF U (a, t₀), partialF (partialF U) (a, t₀)))
    (hμb : μb = partialH Ψ (1 + partialF U (b, t₀), partialF (partialF U) (b, t₀))) :
    HasDerivAt
      (fun t ↦ totalMechanicalEnergy a b ρ₀
        (fun X ↦ partialH U (X, t))
        (fun X ↦ 1 + partialF U (X, t))
        (fun X ↦ partialF (partialF U) (X, t)) Ψ)
      ((∫ X in a..b, B X t₀ * partialH U (X, t₀)) +
        τa * partialH U (a, t₀) + τb * partialH U (b, t₀) -
        μa * deriv (fun X ↦ partialH U (X, t₀)) a +
        μb * deriv (fun X ↦ partialH U (X, t₀)) b) t₀ := by
  set V : ℝ → ℝ → ℝ := fun X t ↦ partialH U (X, t)
  set F : ℝ → ℝ → ℝ := fun X t ↦ 1 + partialF U (X, t)
  set H : ℝ → ℝ → ℝ := fun X t ↦ partialF (partialF U) (X, t)
  set P : ℝ → ℝ → ℝ := fun X t ↦ partialF Ψ (F X t, H X t)
  set M : ℝ → ℝ → ℝ := fun X t ↦ partialH Ψ (F X t, H X t)
  have ht₀ : t₀ ∈ s := mem_of_mem_nhds hs
  have hUF3 : ∀ X ∈ uIcc a b, ∀ t ∈ s, ContDiffAt ℝ (3 : ℕ) (partialF U) (X, t) :=
    fun X hX t ht ↦ contDiffAt_partialF (n := 3) (hU X hX t ht)
  have hUH3 : ∀ X ∈ uIcc a b, ∀ t ∈ s, ContDiffAt ℝ (3 : ℕ) (partialH U) (X, t) :=
    fun X hX t ht ↦ contDiffAt_partialH (n := 3) (hU X hX t ht)
  have hUFF2 : ∀ X ∈ uIcc a b, ∀ t ∈ s, ContDiffAt ℝ (2 : ℕ) (partialF (partialF U)) (X, t) :=
    fun X hX t ht ↦ contDiffAt_partialF (n := 2) (hUF3 X hX t ht)
  have hV_c : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2) (uIcc a b ×ˢ s) :=
    fun p hp ↦ (hUH3 p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  have hVt_c : ContinuousOn (fun p : ℝ × ℝ ↦ partialH (partialH U) p) (uIcc a b ×ˢ s) :=
    fun p hp ↦
      (contDiffAt_partialH (n := 2) (hUH3 p.1 hp.1 p.2 hp.2)).continuousAt.continuousWithinAt
  have hFH_sp : ∀ X ∈ uIcc a b, ContDiffAt ℝ (2 : ℕ) (fun x ↦ (F x t₀, H x t₀)) X := fun X hX ↦ by
    have hp : ContDiffAt ℝ (2 : ℕ) (fun x : ℝ ↦ (x, t₀)) X :=
      contDiffAt_id.prodMk contDiffAt_const
    have hF' : ContDiffAt ℝ (2 : ℕ) (partialF U ∘ fun x ↦ (x, t₀)) X :=
      ((hUF3 X hX t₀ ht₀).of_le (by norm_num)).comp X hp
    have hH' : ContDiffAt ℝ (2 : ℕ) (partialF (partialF U) ∘ fun x ↦ (x, t₀)) X :=
      (hUFF2 X hX t₀ ht₀).comp X hp
    exact (contDiffAt_const.add hF').prodMk hH'
  have hV_sp : ∀ X ∈ uIcc a b, ContDiffAt ℝ (2 : ℕ) (fun x ↦ V x t₀) X := fun X hX ↦
    ((hUH3 X hX t₀ ht₀).of_le (by norm_num)).comp X (contDiffAt_id.prodMk contDiffAt_const)
  have hP_sp : ∀ X ∈ uIcc a b, ContDiffAt ℝ (1 : ℕ) (fun x ↦ P x t₀) X := fun X hX ↦ by
    have h1 : ContDiffAt ℝ (1 : ℕ) (partialF Ψ) (F X t₀, H X t₀) :=
      (contDiffAt_partialF (n := 2) (hΨ X hX t₀ ht₀)).of_le (by norm_num)
    exact h1.comp X ((hFH_sp X hX).of_le (by norm_num))
  have hM_sp : ∀ X ∈ uIcc a b, ContDiffAt ℝ (2 : ℕ) (fun x ↦ M x t₀) X := fun X hX ↦ by
    have h1 : ContDiffAt ℝ (2 : ℕ) (partialH Ψ) (F X t₀, H X t₀) :=
      contDiffAt_partialH (n := 2) (hΨ X hX t₀ ht₀)
    exact h1.comp X (hFH_sp X hX)
  have hK := kinetic_energy_identity hs hρ hV_c hVt_c
    (fun X hX t ht ↦ hasDerivAt_partial_snd ((hUH3 X hX t ht).of_le (by norm_num)))
    hV_sp hP_sp hM_sp hB_cont hdyn
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (F p.1 p.2, H p.1 p.2)
  have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (uIcc a b ×ˢ s) :=
    continuousOn_const.add fun p hp ↦ (hUF3 p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  have hH_c : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (uIcc a b ×ˢ s) :=
    fun p hp ↦ (hUFF2 p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  have hFH_c : ContinuousOn Φ (uIcc a b ×ˢ s) := hF_c.prodMk hH_c
  have hΨ_c : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ (Φ p)) (uIcc a b ×ˢ s) := fun p hp ↦
    ContinuousAt.comp_continuousWithinAt (g := Ψ) (f := Φ)
      (hΨ p.1 hp.1 p.2 hp.2).continuousAt (hFH_c p hp)
  have hP_c : ContinuousOn (fun p : ℝ × ℝ ↦ partialF Ψ (Φ p)) (uIcc a b ×ˢ s) := fun p hp ↦
    ContinuousAt.comp_continuousWithinAt (g := partialF Ψ) (f := Φ)
      (contDiffAt_partialF (n := 2) (hΨ p.1 hp.1 p.2 hp.2)).continuousAt (hFH_c p hp)
  have hM_c : ContinuousOn (fun p : ℝ × ℝ ↦ partialH Ψ (Φ p)) (uIcc a b ×ˢ s) := fun p hp ↦
    ContinuousAt.comp_continuousWithinAt (g := partialH Ψ) (f := Φ)
      (contDiffAt_partialH (n := 2) (hΨ p.1 hp.1 p.2 hp.2)).continuousAt (hFH_c p hp)
  have hΨt_c : ContinuousOn
      (fun p : ℝ × ℝ ↦ P p.1 p.2 * partialH (partialF U) p +
        M p.1 p.2 * partialH (partialF (partialF U)) p) (uIcc a b ×ˢ s) :=
    (hP_c.mul fun p hp ↦
      (contDiffAt_partialH (n := 2) (hUF3 p.1 hp.1 p.2 hp.2)).continuousAt.continuousWithinAt).add
      (hM_c.mul fun p hp ↦
        (contDiffAt_partialH (n := 1) (hUFF2 p.1 hp.1 p.2 hp.2)).continuousAt.continuousWithinAt)
  have hW : HasDerivAt (fun t ↦ ∫ X in a..b, Ψ (F X t, H X t))
      (internalVirtualPower a b (fun X ↦ P X t₀) (fun X ↦ M X t₀) (fun X ↦ V X t₀)) t₀ := by
    have h1 := hasDerivAt_integral_of_C1_param (f := fun X t ↦ Ψ (F X t, H X t))
      (f_t := fun X t ↦ P X t * partialH (partialF U) (X, t) +
        M X t * partialH (partialF (partialF U)) (X, t)) hs hΨ_c hΨt_c fun X hX t ht ↦
      hasDerivAt_comp_pair ((hΨ X hX t ht).differentiableAt (by simp))
        ((hasDerivAt_partial_snd ((hUF3 X hX t ht).of_le (by norm_num))).const_add 1)
        (hasDerivAt_partial_snd ((hUFF2 X hX t ht).of_le (by norm_num)))
    have heq : (∫ X in a..b,
        (P X t₀ * partialH (partialF U) (X, t₀) +
          M X t₀ * partialH (partialF (partialF U)) (X, t₀))) =
        internalVirtualPower a b (fun X ↦ P X t₀) (fun X ↦ M X t₀) (fun X ↦ V X t₀) := by
      rw [internalVirtualPower_def]
      refine integral_congr fun X hX ↦ ?_
      have hcomm1 : partialH (partialF U) (X, t₀) = deriv (fun x ↦ V x t₀) X := by
        rw [partialH_partialF_eq_partialF_partialH ((hU X hX t₀ ht₀).of_le (by norm_num)),
          partialF_def]
      have hcomm2 : partialH (partialF (partialF U)) (X, t₀) =
          iteratedDeriv 2 (fun x ↦ V x t₀) X := by
        rw [partialH_partialF_eq_partialF_partialH ((hUF3 X hX t₀ ht₀).of_le (by norm_num))]
        have hev : (fun x ↦ partialH (partialF U) (x, t₀)) =ᶠ[𝓝 X]
            fun x ↦ deriv (fun y ↦ V y t₀) x := by
          have hp : ContinuousAt (fun x : ℝ ↦ (x, t₀)) X :=
            continuousAt_id.prodMk continuousAt_const
          filter_upwards [hp.eventually ((hU X hX t₀ ht₀).eventually (by simp))] with x hx
          rw [partialH_partialF_eq_partialF_partialH (hx.of_le (by norm_num)), partialF_def]
        rw [partialF_def, Filter.EventuallyEq.deriv_eq hev, iteratedDeriv_succ, iteratedDeriv_one]
      rw [hcomm1, hcomm2]
    rwa [heq] at h1
  have hfun_eq : (fun t ↦ totalMechanicalEnergy a b ρ₀ (fun X ↦ V X t)
      (fun X ↦ F X t) (fun X ↦ H X t) Ψ) =ᶠ[𝓝 t₀]
      fun t ↦ kineticEnergy a b ρ₀ (fun X ↦ V X t) + ∫ X in a..b, Ψ (F X t, H X t) := by
    filter_upwards [hs] with t ht
    rw [kineticEnergy_def, totalMechanicalEnergy_def]
    have hVt_sp : ContinuousOn (fun X ↦ V X t) (uIcc a b) :=
      hV_c.comp (continuous_id.prodMk continuous_const).continuousOn (fun X hX ↦ ⟨hX, ht⟩)
    have hK_int : IntervalIntegrable (fun X ↦ (1 / 2 : ℝ) * (ρ₀ X * (V X t) ^ 2)) volume a b :=
      (continuousOn_const.mul (hρ.mul (hVt_sp.pow 2))).intervalIntegrable
    have hΨ_int : IntervalIntegrable (fun X ↦ Ψ (F X t, H X t)) volume a b :=
      (hΨ_c.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun X hX ↦ ⟨hX, ht⟩)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← integral_add hK_int hΨ_int]
    exact integral_congr fun X _ ↦ by ring
  convert (hK.fun_add hW).congr_of_eventuallyEq hfun_eq using 1
  rw [hτa, hτb, hμa, hμb]
  ring

/-- Conservation of total mechanical energy on `[0, T]`: when the external body force and all
endpoint contact actions vanish (`B = 0`, `\tau_a = \tau_b = \mu_a = \mu_b = 0`), the total
mechanical energy has zero time derivative and is constant on `[0, T]`. -/
theorem global_energy_conservation {a b T : ℝ} (hT : 0 ≤ T)
    {ρ₀ : ℝ → ℝ} {U Ψ : ℝ × ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_sub : Icc 0 T ⊆ s)
    (hρ : ContinuousOn ρ₀ (uIcc a b))
    (hU : ∀ X ∈ uIcc a b, ∀ t ∈ s, ContDiffAt ℝ (4 : ℕ) U (X, t))
    (hΨ : ∀ X ∈ uIcc a b, ∀ t ∈ s,
      ContDiffAt ℝ (3 : ℕ) Ψ (1 + partialF U (X, t), partialF (partialF U) (X, t)))
    (hdyn : ∀ t ∈ Icc 0 T, ∀ X ∈ uIcc a b,
      let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
      let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
      ρ₀ X * partialH (partialH U) (X, t) = deriv (fun x ↦ P x - deriv M x) X)
    (hτa : ∀ t ∈ Icc 0 T,
      let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
      let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
      P a - deriv M a = 0)
    (hτb : ∀ t ∈ Icc 0 T,
      let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
      let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
      P b - deriv M b = 0)
    (hμa : ∀ t ∈ Icc 0 T,
      partialH Ψ (1 + partialF U (a, t), partialF (partialF U) (a, t)) = 0)
    (hμb : ∀ t ∈ Icc 0 T,
      partialH Ψ (1 + partialF U (b, t), partialF (partialF U) (b, t)) = 0) :
    (∀ t ∈ Icc 0 T, HasDerivAt
      (fun τ ↦ totalMechanicalEnergy a b ρ₀
        (fun X ↦ partialH U (X, τ))
        (fun X ↦ 1 + partialF U (X, τ))
        (fun X ↦ partialF (partialF U) (X, τ)) Ψ) 0 t) ∧
    ∀ t ∈ Icc 0 T,
      totalMechanicalEnergy a b ρ₀
        (fun X ↦ partialH U (X, t))
        (fun X ↦ 1 + partialF U (X, t))
        (fun X ↦ partialF (partialF U) (X, t)) Ψ =
      totalMechanicalEnergy a b ρ₀
        (fun X ↦ partialH U (X, 0))
        (fun X ↦ 1 + partialF U (X, 0))
        (fun X ↦ partialF (partialF U) (X, 0)) Ψ := by
  set E : ℝ → ℝ := fun t ↦ totalMechanicalEnergy a b ρ₀
    (fun X ↦ partialH U (X, t))
    (fun X ↦ 1 + partialF U (X, t))
    (fun X ↦ partialF (partialF U) (X, t)) Ψ
  have hderiv : ∀ t ∈ Icc 0 T, HasDerivAt E 0 t := fun t ht ↦ by
    have hbal := global_energy_balance (a := a) (b := b) (t₀ := t) (τa := 0) (τb := 0)
      (μa := 0) (μb := 0) (B := fun _ _ ↦ 0) (hs_open.mem_nhds (hs_sub ht))
      hρ hU hΨ continuousOn_const
      (fun X hX ↦ by simpa using hdyn t ht X hX)
      (by simp [hτa t ht]) (by simp [hτb t ht])
      (hμa t ht).symm (hμb t ht).symm
    simpa [E, intervalIntegral.integral_zero] using hbal
  refine ⟨hderiv, fun t ht ↦ ?_⟩
  have hnorm : ‖E t - E 0‖ ≤ 0 * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hderiv τ hτ).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (convex_Icc 0 T) (left_mem_Icc.mpr hT) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-! ### Section 2.7: Equation of Motion in Displacement Form -/

/-- Chain-rule expansion of the spatial derivative of the Piola force `P = \Psi_F(1 + U_X, U_{XX})`:
`\partial_X \Psi_F = \Psi_{FF} U_{XX} + \Psi_{FH} U_{XXX}`. -/
theorem expanded_deriv_P {Ψ : ℝ × ℝ → ℝ} {U : ℝ → ℝ} {X : ℝ}
    (hΨ : ContDiffAt ℝ (2 : ℕ) Ψ (1 + deriv U X, iteratedDeriv 2 U X))
    (hU : ContDiffAt ℝ (3 : ℕ) U X) :
    HasDerivAt (fun x ↦ partialF Ψ (1 + deriv U x, iteratedDeriv 2 U x))
      (partialF (partialF Ψ) (1 + deriv U X, iteratedDeriv 2 U X) * iteratedDeriv 2 U X +
        partialH (partialF Ψ) (1 + deriv U X, iteratedDeriv 2 U X) * iteratedDeriv 3 U X) X := by
  have h1 : HasDerivAt (fun x ↦ 1 + deriv U x) (iteratedDeriv 2 U X) X := by
    simpa [iteratedDeriv_one] using
      (hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hU.of_le (by norm_num))).const_add 1
  exact hasDerivAt_comp_pair ((contDiffAt_partialF (n := 1) hΨ).differentiableAt (by simp)) h1
    (hasDerivAt_iteratedDeriv_of_contDiffAt (k := 2) hU)

/-- Chain-rule expansion of the spatial derivative of the Piola double force
`M = \Psi_H(1 + U_X, U_{XX})`:
`\partial_X \Psi_H = \Psi_{FH} U_{XX} + \Psi_{HH} U_{XXX}`. -/
theorem expanded_deriv_M {Ψ : ℝ × ℝ → ℝ} {U : ℝ → ℝ} {X : ℝ}
    (hΨ : ContDiffAt ℝ (2 : ℕ) Ψ (1 + deriv U X, iteratedDeriv 2 U X))
    (hU : ContDiffAt ℝ (3 : ℕ) U X) :
    HasDerivAt (fun x ↦ partialH Ψ (1 + deriv U x, iteratedDeriv 2 U x))
      (partialH (partialF Ψ) (1 + deriv U X, iteratedDeriv 2 U X) * iteratedDeriv 2 U X +
        partialH (partialH Ψ) (1 + deriv U X, iteratedDeriv 2 U X) * iteratedDeriv 3 U X) X := by
  have h1 : HasDerivAt (fun x ↦ 1 + deriv U x) (iteratedDeriv 2 U X) X := by
    simpa [iteratedDeriv_one] using
      (hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hU.of_le (by norm_num))).const_add 1
  have hc := hasDerivAt_comp_pair
    ((contDiffAt_partialH (n := 1) hΨ).differentiableAt (by simp)) h1
    (hasDerivAt_iteratedDeriv_of_contDiffAt (k := 2) hU)
  rwa [← partialH_partialF_eq_partialF_partialH hΨ] at hc

/-- Second spatial derivative of the Piola double force `M = \Psi_H(1 + U_X, U_{XX})`:
`\partial_X^2 \Psi_H = \Psi_{FFH} U_{XX}^2 + 2 \Psi_{FHH} U_{XX} U_{XXX}
  + \Psi_{HHH} U_{XXX}^2 + \Psi_{FH} U_{XXX} + \Psi_{HH} U_{XXXX}`. -/
theorem expanded_second_deriv_M {Ψ : ℝ × ℝ → ℝ} {U : ℝ → ℝ} {X : ℝ}
    (hΨ : ContDiffAt ℝ (3 : ℕ) Ψ (1 + deriv U X, iteratedDeriv 2 U X))
    (hU : ContDiffAt ℝ (4 : ℕ) U X) :
    HasDerivAt (deriv (fun x ↦ partialH Ψ (1 + deriv U x, iteratedDeriv 2 U x)))
      (partialF (partialF (partialH Ψ)) (1 + deriv U X, iteratedDeriv 2 U X) *
          (iteratedDeriv 2 U X) ^ 2 +
        2 * partialF (partialH (partialH Ψ)) (1 + deriv U X, iteratedDeriv 2 U X) *
          iteratedDeriv 2 U X * iteratedDeriv 3 U X +
        partialH (partialH (partialH Ψ)) (1 + deriv U X, iteratedDeriv 2 U X) *
          (iteratedDeriv 3 U X) ^ 2 +
        partialH (partialF Ψ) (1 + deriv U X, iteratedDeriv 2 U X) * iteratedDeriv 3 U X +
        partialH (partialH Ψ) (1 + deriv U X, iteratedDeriv 2 U X) * iteratedDeriv 4 U X) X := by
  set p : ℝ → ℝ × ℝ := fun x ↦ (1 + deriv U x, iteratedDeriv 2 U x)
  have hp_cont : ContinuousAt p X :=
    (continuousAt_const.add (hU.derivWithin (m := 3) (by norm_num)).continuousAt).prodMk
      (contDiffAt_iteratedDeriv (m := 2) (k := 2) hU).continuousAt
  have hev_M' : deriv (fun x ↦ partialH Ψ (p x)) =ᶠ[𝓝 X]
      fun x ↦ partialF (partialH Ψ) (p x) * iteratedDeriv 2 U x +
        partialH (partialH Ψ) (p x) * iteratedDeriv 3 U x := by
    have hΨ2 : ContDiffAt ℝ (2 : ℕ) Ψ (p X) := hΨ.of_le (by norm_num)
    have hU3 : ContDiffAt ℝ (3 : ℕ) U X := hU.of_le (by norm_num)
    filter_upwards [hp_cont.eventually (hΨ2.eventually (by simp)),
      hU3.eventually (by simp)] with x hxΨ hxU
    rw [(expanded_deriv_M hxΨ hxU).deriv, partialH_partialF_eq_partialF_partialH hxΨ]
  have hd1 : HasDerivAt (fun x ↦ 1 + deriv U x) (iteratedDeriv 2 U X) X := by
    simpa [iteratedDeriv_one] using
      (hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hU.of_le (by norm_num))).const_add 1
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiffAt (k := 2) (hU.of_le (by norm_num))
  have hd3 := hasDerivAt_iteratedDeriv_of_contDiffAt (k := 3) hU
  have hΨH2 : ContDiffAt ℝ (2 : ℕ) (partialH Ψ) (p X) := contDiffAt_partialH (n := 2) hΨ
  have hA := hasDerivAt_comp_pair ((contDiffAt_partialF (n := 1) hΨH2).differentiableAt (by simp))
    hd1 hd2
  have hB := hasDerivAt_comp_pair ((contDiffAt_partialH (n := 1) hΨH2).differentiableAt (by simp))
    hd1 hd2
  convert ((hA.fun_mul hd2).fun_add (hB.fun_mul hd3)).congr_of_eventuallyEq hev_M' using 1
  rw [partialH_partialF_eq_partialF_partialH hΨH2,
    ← partialH_partialF_eq_partialF_partialH (hΨ.of_le (by norm_num))]
  ring

/-- Fully expanded spatial divergence of the effective tension for a homogeneous `C^3` stored
energy `\Psi(F, H)` and `C^4` displacement `U`: the mixed `\Psi_{FH} U_{XXX}` terms cancel,
leaving
`\partial_X(P - \partial_X M) = -\Psi_{HH} U_{XXXX} - \Psi_{HHH} U_{XXX}^2
  - 2 \Psi_{FHH} U_{XX} U_{XXX} - \Psi_{FFH} U_{XX}^2 + \Psi_{FF} U_{XX}`. -/
theorem fully_expanded_dynamic_equation {Ψ : ℝ × ℝ → ℝ} {U : ℝ → ℝ} {X : ℝ}
    (hΨ : ContDiffAt ℝ (3 : ℕ) Ψ (1 + deriv U X, iteratedDeriv 2 U X))
    (hU : ContDiffAt ℝ (4 : ℕ) U X) :
    HasDerivAt
      (fun x ↦ partialF Ψ (1 + deriv U x, iteratedDeriv 2 U x) -
        deriv (fun y ↦ partialH Ψ (1 + deriv U y, iteratedDeriv 2 U y)) x)
      (-partialH (partialH Ψ) (1 + deriv U X, iteratedDeriv 2 U X) * iteratedDeriv 4 U X -
        partialH (partialH (partialH Ψ)) (1 + deriv U X, iteratedDeriv 2 U X) *
          (iteratedDeriv 3 U X) ^ 2 -
        2 * partialF (partialH (partialH Ψ)) (1 + deriv U X, iteratedDeriv 2 U X) *
          iteratedDeriv 2 U X * iteratedDeriv 3 U X -
        partialF (partialF (partialH Ψ)) (1 + deriv U X, iteratedDeriv 2 U X) *
          (iteratedDeriv 2 U X) ^ 2 +
        partialF (partialF Ψ) (1 + deriv U X, iteratedDeriv 2 U X) * iteratedDeriv 2 U X) X := by
  convert (expanded_deriv_P (hΨ.of_le (by norm_num)) (hU.of_le (by norm_num))).fun_sub
    (expanded_second_deriv_M hΨ hU) using 1
  ring

/-! ### Section 4.1: Constitutive Relations and Effective Tension for Matched Energies -/

/-- Constitutive Piola force for the matched pantograph-inspired stored energy along a stretch
field `f`:
`P_{\mathrm{matched}}(X) = \eta'(f(X)) U'(\eta(f(X)))
  + \kappa \eta'(f(X)) \eta''(f(X)) (f'(X))^2`. -/
noncomputable def matchedPiolaForce (κ : ℝ) (η U f : ℝ → ℝ) (X : ℝ) : ℝ :=
  deriv η (f X) * deriv U (η (f X)) +
    κ * deriv η (f X) * iteratedDeriv 2 η (f X) * (deriv f X) ^ 2

lemma matchedPiolaForce_def (κ : ℝ) (η U f : ℝ → ℝ) (X : ℝ) :
    matchedPiolaForce κ η U f X =
      deriv η (f X) * deriv U (η (f X)) +
        κ * deriv η (f X) * iteratedDeriv 2 η (f X) * (deriv f X) ^ 2 := by
  rfl

/-- Constitutive Piola double force for the matched pantograph-inspired stored energy along a
stretch field `f`:
`M_{\mathrm{matched}}(X) = \kappa (\eta'(f(X)))^2 f'(X)`. -/
noncomputable def matchedPiolaDoubleForce (κ : ℝ) (η f : ℝ → ℝ) (X : ℝ) : ℝ :=
  κ * (deriv η (f X)) ^ 2 * deriv f X

lemma matchedPiolaDoubleForce_def (κ : ℝ) (η f : ℝ → ℝ) (X : ℝ) :
    matchedPiolaDoubleForce κ η f X = κ * (deriv η (f X)) ^ 2 * deriv f X := by
  rfl

/-- Constitutive Piola force `P_\eta` and Piola double force `M_\eta` for the matched
pantograph-inspired stored energy `\Psi_\eta(F, H) = \frac{\kappa}{2}(\eta'(F) H)^2 + U(\eta(F))`:
`\partial_F \Psi_\eta(F, H) = \eta'(F) U'(\eta(F)) + \kappa \eta'(F) \eta''(F) H^2` and
`\partial_H \Psi_\eta(F, H) = \kappa (\eta'(F))^2 H`. -/
theorem matched_constitutive_relations (S : NormalizedStrain) (κ : ℝ) {U : ℝ → ℝ}
    {F H : ℝ} (hF : F ∈ S.J) (hU : ContDiffOn ℝ 2 U S.range) :
    HasDerivAt (fun x ↦ matchedEnergy κ S.η U x H)
      (deriv S.η F * deriv U (S.η F) +
        κ * deriv S.η F * iteratedDeriv 2 S.η F * H ^ 2) F ∧
    HasDerivAt (fun y ↦ matchedEnergy κ S.η U F y)
      (κ * (deriv S.η F) ^ 2 * H) H := by
  have hη'_diff : HasDerivAt (deriv S.η) (iteratedDeriv 2 S.η F) F := by
    have hcd2 : ContDiffAt ℝ (2 : ℕ) S.η F :=
      (S.contDiffOn.contDiffAt (S.isOpen_J.mem_nhds hF)).of_le (WithTop.coe_le_coe.mpr le_top)
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) hcd2
  have hmem : S.η F ∈ S.range := by rw [NormalizedStrain.range_def]; exact ⟨F, hF, rfl⟩
  have hU_diff : HasDerivAt U (deriv U (S.η F)) (S.η F) :=
    ((hU.contDiffAt (S.isOpen_range.mem_nhds hmem)).differentiableAt (by simp)).hasDerivAt
  refine ⟨?_, ?_⟩
  · have h2 := ((hη'_diff.mul_const H).fun_pow 2).const_mul (κ / 2)
    have h3 : HasDerivAt (fun x ↦ U (S.η x)) (deriv U (S.η F) * deriv S.η F) F :=
      hU_diff.comp F (S.hasDerivAt hF)
    rw [show (fun x ↦ matchedEnergy κ S.η U x H) =
        fun x ↦ κ / 2 * (deriv S.η x * H) ^ 2 + U (S.η x) from
      funext fun x ↦ matchedEnergy_def κ S.η U x H]
    convert h2.fun_add h3 using 1; ring
  · have h2 := (((hasDerivAt_id' H).const_mul (deriv S.η F)).fun_pow 2).const_mul (κ / 2)
    rw [show (fun y ↦ matchedEnergy κ S.η U F y) =
        fun y ↦ κ / 2 * (deriv S.η F * y) ^ 2 + U (S.η F) from
      funext fun y ↦ matchedEnergy_def κ S.η U F y]
    convert h2.add_const (U (S.η F)) using 1; norm_num; ring

/-- Matched-energy effective tension factorization: for a normalized strain `S`, gradient
stiffness `\kappa`, spring energy `U`, and `C^2` stretch field `f` with `f(X) \in S.J`,
`P_{\mathrm{matched}}(X) - \partial_X M_{\mathrm{matched}}(X)
  = \eta'(f(X)) (U'(\eta(f(X))) - \kappa \partial_X^2 (\eta \circ f)(X))`. -/
theorem matched_effective_tension (S : NormalizedStrain) (κ : ℝ) {U f : ℝ → ℝ} {X : ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ) f X) (hfJ : f X ∈ S.J) :
    matchedPiolaForce κ S.η U f X - deriv (matchedPiolaDoubleForce κ S.η f) X =
      deriv S.η (f X) * (deriv U (S.η (f X)) - κ * iteratedDeriv 2 (fun x ↦ S.η (f x)) X) := by
  have hη'_at : HasDerivAt (deriv S.η) (iteratedDeriv 2 S.η (f X)) (f X) := by
    have hcd2 : ContDiffAt ℝ (2 : ℕ) S.η (f X) :=
      (S.contDiffOn.contDiffAt (S.isOpen_J.mem_nhds hfJ)).of_le (WithTop.coe_le_coe.mpr le_top)
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) hcd2
  have hf_at : HasDerivAt f (deriv f X) X := (hf.differentiableAt (by simp)).hasDerivAt
  have hf'_at : HasDerivAt (deriv f) (iteratedDeriv 2 f X) X := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) hf
  have hη'f_at : HasDerivAt (fun x ↦ deriv S.η (f x))
      (iteratedDeriv 2 S.η (f X) * deriv f X) X := hη'_at.comp X hf_at
  have hM_deriv : HasDerivAt (matchedPiolaDoubleForce κ S.η f)
      (κ * (2 * deriv S.η (f X) * (iteratedDeriv 2 S.η (f X) * deriv f X)) * deriv f X +
        κ * (deriv S.η (f X)) ^ 2 * iteratedDeriv 2 f X) X := by
    rw [show matchedPiolaDoubleForce κ S.η f = fun x ↦ κ * (deriv S.η (f x)) ^ 2 * deriv f x from
      funext (matchedPiolaDoubleForce_def κ S.η f)]
    convert ((hη'f_at.fun_pow 2).const_mul κ).fun_mul hf'_at using 1; ring
  have hηf_ev : deriv (fun x ↦ S.η (f x)) =ᶠ[𝓝 X] fun x ↦ deriv S.η (f x) * deriv f x := by
    filter_upwards [hf.continuousAt.eventually (S.isOpen_J.mem_nhds hfJ),
      hf.eventually (by simp)] with x hxJ hxf
    exact ((S.hasDerivAt hxJ).comp x (hxf.differentiableAt (by simp)).hasDerivAt).deriv
  have hηf_d2 : iteratedDeriv 2 (fun x ↦ S.η (f x)) X =
      iteratedDeriv 2 S.η (f X) * (deriv f X) ^ 2 + deriv S.η (f X) * iteratedDeriv 2 f X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hηf_ev,
      (hη'f_at.fun_mul hf'_at).deriv]; ring
  rw [hM_deriv.deriv, hηf_d2, matchedPiolaForce_def]; ring

/-! ### Section 1.2: Giorgio et al. Model, Boussinesq Rescaling, and Solitary-Wave Nonexistence -/

/-- Stored energy density of the spring–pantograph chain of Giorgio et al.:
`\Phi(u, H) = \frac{k_1}{2} u^2 + \frac{k_3}{4} u^4 + \frac{k_2}{2} H^2`. -/
noncomputable def giorgioEnergy (k₁ k₂ k₃ u H : ℝ) : ℝ :=
  k₁ / 2 * u ^ 2 + k₃ / 4 * u ^ 4 + k₂ / 2 * H ^ 2

lemma giorgioEnergy_def (k₁ k₂ k₃ u H : ℝ) :
    giorgioEnergy k₁ k₂ k₃ u H = k₁ / 2 * u ^ 2 + k₃ / 4 * u ^ 4 + k₂ / 2 * H ^ 2 := by
  rfl

/-- Effective tension divergence for the Giorgio et al. stored energy: for a `C^4` displacement `U`
with `k_1 \neq 0`,
`\partial_X(P - \partial_X M) = k_1 U_{XX}(1 + \frac{3 k_3}{k_1} U_X^2) - k_2 U_{XXXX}`. -/
theorem giorgio_dynamic_equation {k₁ k₂ k₃ : ℝ} (hk₁ : k₁ ≠ 0) {U : ℝ → ℝ} {X : ℝ}
    (hU : ContDiffAt ℝ (4 : ℕ) U X) :
    let Ψ : ℝ × ℝ → ℝ := fun p ↦ giorgioEnergy k₁ k₂ k₃ (p.1 - 1) p.2
    HasDerivAt
      (fun x ↦ partialF Ψ (1 + deriv U x, iteratedDeriv 2 U x) -
        deriv (fun y ↦ partialH Ψ (1 + deriv U y, iteratedDeriv 2 U y)) x)
      (k₁ * iteratedDeriv 2 U X * (1 + 3 * k₃ / k₁ * (deriv U X) ^ 2) -
        k₂ * iteratedDeriv 4 U X) X := by
  intro Ψ
  have hP_eq : ∀ x, partialF Ψ (1 + deriv U x, iteratedDeriv 2 U x) =
      k₁ * deriv U x + k₃ * (deriv U x) ^ 3 := fun x ↦ by
    rw [partialF_def]
    have h1 := (hasDerivAt_id' (1 + deriv U x)).sub_const 1
    have hsum := (((h1.fun_pow 2).const_mul (k₁ / 2)).fun_add
      ((h1.fun_pow 4).const_mul (k₃ / 4))).add_const (k₂ / 2 * (iteratedDeriv 2 U x) ^ 2)
    rw [show (fun F : ℝ ↦ Ψ (F, iteratedDeriv 2 U x)) =
        fun F ↦ k₁ / 2 * (F - 1) ^ 2 + k₃ / 4 * (F - 1) ^ 4 +
          k₂ / 2 * (iteratedDeriv 2 U x) ^ 2 from
      funext fun F ↦ giorgioEnergy_def k₁ k₂ k₃ (F - 1) (iteratedDeriv 2 U x)]
    dsimp only; rw [hsum.deriv]; norm_num; ring
  have hM_eq : ∀ y, partialH Ψ (1 + deriv U y, iteratedDeriv 2 U y) =
      k₂ * iteratedDeriv 2 U y := fun y ↦ by
    rw [partialH_def]
    have hsum := ((hasDerivAt_pow 2 (iteratedDeriv 2 U y)).const_mul (k₂ / 2)).const_add
      (k₁ / 2 * (1 + deriv U y - 1) ^ 2 + k₃ / 4 * (1 + deriv U y - 1) ^ 4)
    rw [show (fun H : ℝ ↦ Ψ (1 + deriv U y, H)) =
        fun H ↦ k₁ / 2 * (1 + deriv U y - 1) ^ 2 + k₃ / 4 * (1 + deriv U y - 1) ^ 4 +
          k₂ / 2 * H ^ 2 from
      funext fun H ↦ giorgioEnergy_def k₁ k₂ k₃ (1 + deriv U y - 1) H]
    dsimp only; rw [hsum.deriv]; ring
  have hM'_ev : deriv (fun y ↦ partialH Ψ (1 + deriv U y, iteratedDeriv 2 U y)) =ᶠ[𝓝 X]
      fun y ↦ k₂ * iteratedDeriv 3 U y := by
    have hU3 : ContDiffAt ℝ (3 : ℕ) U X := hU.of_le (by norm_num)
    filter_upwards [hU3.eventually (by simp)] with y hy
    rw [show (fun z ↦ partialH Ψ (1 + deriv U z, iteratedDeriv 2 U z)) =
        fun z ↦ k₂ * iteratedDeriv 2 U z from funext hM_eq]
    exact ((hasDerivAt_iteratedDeriv_of_contDiffAt (k := 2) hy).const_mul k₂).deriv
  have hd1 : HasDerivAt (deriv U) (iteratedDeriv 2 U X) X := by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hU.of_le (by norm_num))
  have hP_d := (hd1.const_mul k₁).fun_add ((hd1.fun_pow 3).const_mul k₃)
  have hM2_d := (hasDerivAt_iteratedDeriv_of_contDiffAt (k := 3) hU).const_mul k₂
  have hev : (fun x ↦ partialF Ψ (1 + deriv U x, iteratedDeriv 2 U x) -
      deriv (fun y ↦ partialH Ψ (1 + deriv U y, iteratedDeriv 2 U y)) x) =ᶠ[𝓝 X]
      fun x ↦ (k₁ * deriv U x + k₃ * (deriv U x) ^ 3) - k₂ * iteratedDeriv 3 U x := by
    filter_upwards [hM'_ev] with x hx; rw [hP_eq x, hx]
  convert (hP_d.fun_sub hM2_d).congr_of_eventuallyEq hev using 1
  norm_num; field_simp [hk₁]

private lemma giorgio_strain_pde_of_displacement {k₁ k₂ k₃ ρ₀ : ℝ} (hk₁ : k₁ ≠ 0)
    {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ (5 : ℕ) U)
    (hpde : ∀ X t,
      let Ψ : ℝ × ℝ → ℝ := fun p ↦ giorgioEnergy k₁ k₂ k₃ (p.1 - 1) p.2
      ρ₀ * iteratedDeriv 2 (fun s ↦ U (X, s)) t -
        deriv (fun y ↦ partialF Ψ (1 + deriv (fun z ↦ U (z, t)) y,
            iteratedDeriv 2 (fun z ↦ U (z, t)) y) -
          deriv (fun z ↦ partialH Ψ (1 + deriv (fun w ↦ U (w, t)) z,
            iteratedDeriv 2 (fun w ↦ U (w, t)) z)) y) X = 0) :
    let v : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun y ↦ U (y, t)) X
    ∀ X t,
      ρ₀ * iteratedDeriv 2 (fun s ↦ v X s) t -
        k₁ * iteratedDeriv 2 (fun y ↦ v y t) X -
        k₃ * iteratedDeriv 2 (fun y ↦ (v y t) ^ 3) X +
        k₂ * iteratedDeriv 4 (fun y ↦ v y t) X = 0 := by
  intro v X t
  have hUx : ContDiff ℝ (5 : ℕ) (fun y ↦ U (y, t)) :=
    hU.comp (contDiff_id.prodMk contDiff_const)
  have hUF4 : ContDiff ℝ (4 : ℕ) (partialF U) :=
    contDiff_iff_contDiffAt.mpr fun p ↦ contDiffAt_partialF (n := 4) hU.contDiffAt
  have hvx : ContDiff ℝ (4 : ℕ) (fun y ↦ v y t) := by
    have : (fun y ↦ v y t) = fun y ↦ partialF U (y, t) := rfl
    rw [this]; exact hUF4.comp (contDiff_id.prodMk contDiff_const)
  have hU_eq : ∀ y, ρ₀ * iteratedDeriv 2 (fun s ↦ U (y, s)) t -
      (k₁ * iteratedDeriv 1 (fun z ↦ v z t) y +
        3 * k₃ * (v y t) ^ 2 * iteratedDeriv 1 (fun z ↦ v z t) y -
        k₂ * iteratedDeriv 3 (fun z ↦ v z t) y) = 0 := fun y ↦ by
    have hdyn := giorgio_dynamic_equation (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) hk₁
      ((hUx.of_le (by norm_num)).contDiffAt (x := y))
    have hp := hpde y t
    dsimp only at hdyn hp
    rw [hdyn.deriv] at hp
    have h1 : iteratedDeriv 2 (fun z ↦ U (z, t)) y = iteratedDeriv 1 (fun z ↦ v z t) y := by
      rw [iteratedDeriv_succ']
    have h3 : iteratedDeriv 4 (fun z ↦ U (z, t)) y = iteratedDeriv 3 (fun z ↦ v z t) y := by
      rw [iteratedDeriv_succ']
    have hv_def : deriv (fun z ↦ U (z, t)) y = v y t := rfl
    rw [h1, h3, hv_def] at hp
    have hrew : k₁ * iteratedDeriv 1 (fun z ↦ v z t) y * (1 + 3 * k₃ / k₁ * (v y t) ^ 2) =
        k₁ * iteratedDeriv 1 (fun z ↦ v z t) y +
          3 * k₃ * (v y t) ^ 2 * iteratedDeriv 1 (fun z ↦ v z t) y := by
      field_simp [hk₁]
    linarith
  have hderiv0 : deriv (fun y ↦ ρ₀ * iteratedDeriv 2 (fun s ↦ U (y, s)) t -
      (k₁ * iteratedDeriv 1 (fun z ↦ v z t) y +
        3 * k₃ * (v y t) ^ 2 * iteratedDeriv 1 (fun z ↦ v z t) y -
        k₂ * iteratedDeriv 3 (fun z ↦ v z t) y)) X = 0 := by
    rw [show (fun y ↦ _) = fun _ ↦ (0 : ℝ) from funext hU_eq, deriv_const]
  have hUtt_d : HasDerivAt (fun y ↦ iteratedDeriv 2 (fun s ↦ U (y, s)) t)
      (iteratedDeriv 2 (fun s ↦ v X s) t) X := by
    have hUH4 : ContDiff ℝ (4 : ℕ) (partialH U) :=
      contDiff_iff_contDiffAt.mpr fun p ↦ contDiffAt_partialH (n := 4) hU.contDiffAt
    have hUHH3 : ContDiff ℝ (3 : ℕ) (partialH (partialH U)) :=
      contDiff_iff_contDiffAt.mpr fun p ↦ contDiffAt_partialH (n := 3) hUH4.contDiffAt
    have hd := (hUHH3.differentiable (by simp) (X, t)).hasFDerivAt.comp_hasDerivAt X
      ((hasDerivAt_id X).prodMk (hasDerivAt_const X t))
    rw [← partialF_eq_fderiv (hUHH3.differentiable (by simp) (X, t))] at hd
    have hcomm : partialF (partialH (partialH U)) (X, t) = iteratedDeriv 2 (fun s ↦ v X s) t := by
      rw [← partialH_partialF_eq_partialF_partialH (hUH4.of_le (by norm_num)).contDiffAt]
      have heq : (fun s ↦ partialF (partialH U) (X, s)) = fun s ↦ partialH (partialF U) (X, s) :=
        funext fun s ↦ (partialH_partialF_eq_partialF_partialH
          (hU.of_le (by norm_num)).contDiffAt).symm
      rw [partialH_def, heq, iteratedDeriv_succ, iteratedDeriv_one]; rfl
    have hUtt_eq : (fun y ↦ iteratedDeriv 2 (fun s ↦ U (y, s)) t) =
        fun y ↦ partialH (partialH U) (y, t) :=
      funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
    rw [hcomm] at hd
    simpa [Function.comp_def, hUtt_eq] using hd
  have hdv1 : HasDerivAt (fun y ↦ v y t) (iteratedDeriv 1 (fun z ↦ v z t) X) X := by
    simpa [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 0) (hvx.of_le (by norm_num)).contDiffAt
  have hdv2 := hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1)
    ((hvx.of_le (by norm_num)).contDiffAt (x := X))
  have hdv4 := hasDerivAt_iteratedDeriv_of_contDiffAt (k := 3) (hvx.contDiffAt (x := X))
  have hcube2 : iteratedDeriv 2 (fun y ↦ (v y t) ^ 3) X =
      6 * v X t * (iteratedDeriv 1 (fun z ↦ v z t) X) ^ 2 +
        3 * (v X t) ^ 2 * iteratedDeriv 2 (fun z ↦ v z t) X := by
    have h1 : deriv (fun y ↦ (v y t) ^ 3) =
        fun y ↦ 3 * (v y t) ^ 2 * iteratedDeriv 1 (fun z ↦ v z t) y := funext fun y ↦ by
      have hdy : HasDerivAt (fun z ↦ v z t) (iteratedDeriv 1 (fun z ↦ v z t) y) y := by
        simpa [iteratedDeriv_zero] using
          hasDerivAt_iteratedDeriv_of_contDiffAt (k := 0) (hvx.of_le (by norm_num)).contDiffAt
      simpa [mul_assoc] using (hdy.fun_pow 3).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
      (((hdv1.fun_pow 2).const_mul 3).fun_mul hdv2).deriv]
    ring
  have hterm_d : HasDerivAt (fun y ↦
      ρ₀ * iteratedDeriv 2 (fun s ↦ U (y, s)) t -
        (k₁ * iteratedDeriv 1 (fun z ↦ v z t) y +
          3 * k₃ * (v y t) ^ 2 * iteratedDeriv 1 (fun z ↦ v z t) y -
          k₂ * iteratedDeriv 3 (fun z ↦ v z t) y))
      (ρ₀ * iteratedDeriv 2 (fun s ↦ v X s) t - k₁ * iteratedDeriv 2 (fun z ↦ v z t) X -
        k₃ * (6 * v X t * (iteratedDeriv 1 (fun z ↦ v z t) X) ^ 2 +
          3 * (v X t) ^ 2 * iteratedDeriv 2 (fun z ↦ v z t) X) +
        k₂ * iteratedDeriv 4 (fun z ↦ v z t) X) X := by
    convert (hUtt_d.const_mul ρ₀).fun_sub
      (((hdv2.const_mul k₁).fun_add (((hdv1.fun_pow 2).const_mul (3 * k₃)).fun_mul hdv2)).fun_sub
        (hdv4.const_mul k₂)) using 1
    ring
  rw [hcube2, ← hterm_d.deriv]
  exact hderiv0

/-- Boussinesq rescaling of the Giorgio et al. wave equation: for `k_1, k_2, \rho_0 > 0`, if a
`C^5` displacement `U(X, t)` satisfies `\rho_0 U_{tt} - \partial_X(P - \partial_X M) = 0` for
the Giorgio et al. stored energy, then the rescaled engineering strain
`u(x, \tau) = U_X(\sqrt{k_2/k_1}\,x, (\sqrt{\rho_0 k_2}/k_1)\,\tau)` satisfies the generalized
good Boussinesq equation
`u_{\tau\tau} - u_{xx} + \partial_x^2(u_{xx} - (k_3 / k_1) u^3) = 0`. -/
theorem giorgio_boussinesq_rescaling {k₁ k₂ k₃ ρ₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hρ₀ : 0 < ρ₀)
    {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ (5 : ℕ) U)
    (hpde : ∀ X t,
      let Ψ : ℝ × ℝ → ℝ := fun p ↦ giorgioEnergy k₁ k₂ k₃ (p.1 - 1) p.2
      ρ₀ * iteratedDeriv 2 (fun s ↦ U (X, s)) t -
        deriv (fun y ↦ partialF Ψ (1 + deriv (fun z ↦ U (z, t)) y,
            iteratedDeriv 2 (fun z ↦ U (z, t)) y) -
          deriv (fun z ↦ partialH Ψ (1 + deriv (fun w ↦ U (w, t)) z,
            iteratedDeriv 2 (fun w ↦ U (w, t)) z)) y) X = 0) :
    let α : ℝ := Real.sqrt (k₂ / k₁)
    let β : ℝ := Real.sqrt (ρ₀ * k₂) / k₁
    let u : ℝ → ℝ → ℝ := fun x τ ↦ deriv (fun X ↦ U (X, β * τ)) (α * x)
    ∀ x τ,
      iteratedDeriv 2 (fun s ↦ u x s) τ -
        iteratedDeriv 2 (fun y ↦ u y τ) x +
        iteratedDeriv 2
          (fun y ↦ iteratedDeriv 2 (fun z ↦ u z τ) y - (k₃ / k₁) * (u y τ) ^ 3) x = 0 := by
  intro α β u x τ
  set v : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun y ↦ U (y, t)) X
  have hv_pde := giorgio_strain_pde_of_displacement hk₁.ne' hU hpde
  have hUF4 : ContDiff ℝ (4 : ℕ) (partialF U) :=
    contDiff_iff_contDiffAt.mpr fun p ↦ contDiffAt_partialF (n := 4) hU.contDiffAt
  have hv_x : ∀ t, ContDiff ℝ (4 : ℕ) (fun X ↦ v X t) := fun t ↦
    hUF4.comp (contDiff_id.prodMk contDiff_const)
  have hv_t : ∀ X, ContDiff ℝ (2 : ℕ) (fun t ↦ v X t) := fun X ↦
    (hUF4.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hα_sq : α ^ 2 = k₂ / k₁ := Real.sq_sqrt (div_nonneg hk₂.le hk₁.le)
  have hβ_sq : β ^ 2 = ρ₀ * k₂ / k₁ ^ 2 := by
    dsimp only [β]; rw [div_pow, Real.sq_sqrt (mul_nonneg hρ₀.le hk₂.le)]
  have hu_t2 : iteratedDeriv 2 (fun s ↦ u x s) τ =
      β ^ 2 * iteratedDeriv 2 (fun t ↦ v (α * x) t) (β * τ) := by
    simpa [u, v, Function.comp_def] using
      congrFun (iteratedDeriv_comp_const_mul (hv_t (α * x)) β) τ
  have hu_x2_fun : (fun y ↦ iteratedDeriv 2 (fun z ↦ u z τ) y) =
      fun y ↦ α ^ 2 * iteratedDeriv 2 (fun z ↦ v z (β * τ)) (α * y) := funext fun y ↦ by
    simpa [u, v, Function.comp_def] using
      congrFun (iteratedDeriv_comp_const_mul (n := 2) ((hv_x (β * τ)).of_le (by norm_num)) α) y
  have hv_x2_cd2 : ContDiff ℝ (2 : ℕ) (iteratedDeriv 2 (fun z ↦ v z (β * τ))) :=
    contDiff_iff_contDiffAt.mpr fun y ↦
      contDiffAt_iteratedDeriv (m := 2) (k := 2) (hv_x (β * τ)).contDiffAt
  have hu_x4 : iteratedDeriv 2 (fun y ↦ iteratedDeriv 2 (fun z ↦ u z τ) y) x =
      α ^ 4 * iteratedDeriv 4 (fun z ↦ v z (β * τ)) (α * x) := by
    rw [hu_x2_fun, iteratedDeriv_const_mul_field]
    have h := congrFun (iteratedDeriv_comp_const_mul (n := 2) hv_x2_cd2 α) x
    have h22 : iteratedDeriv 2 (iteratedDeriv 2 (fun z ↦ v z (β * τ))) (α * x) =
        iteratedDeriv 4 (fun z ↦ v z (β * τ)) (α * x) := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [h22] at h
    rw [h]; ring
  have hu_cube_x2 : iteratedDeriv 2 (fun y ↦ (k₃ / k₁) * (u y τ) ^ 3) x =
      (k₃ / k₁) * α ^ 2 * iteratedDeriv 2 (fun z ↦ (v z (β * τ)) ^ 3) (α * x) := by
    rw [iteratedDeriv_const_mul_field]
    have h := congrFun (iteratedDeriv_comp_const_mul (n := 2)
      (((hv_x (β * τ)).of_le (by norm_num)).pow 3) α) x
    simpa [u, v, Function.comp_def, mul_assoc] using congrArg ((k₃ / k₁) * ·) h
  have hdisp_cd : ContDiff ℝ (2 : ℕ) (fun y ↦ iteratedDeriv 2 (fun z ↦ u z τ) y) := by
    rw [hu_x2_fun]; exact contDiff_const.mul (hv_x2_cd2.comp (contDiff_const.mul contDiff_id))
  have hnl_cd : ContDiff ℝ (2 : ℕ) (fun y ↦ (k₃ / k₁) * (u y τ) ^ 3) :=
    contDiff_const.mul ((((hv_x (β * τ)).of_le (by norm_num)).comp
      (contDiff_const.mul contDiff_id)).pow 3)
  have hsub2 : iteratedDeriv 2
      (fun y ↦ iteratedDeriv 2 (fun z ↦ u z τ) y - (k₃ / k₁) * (u y τ) ^ 3) x =
      iteratedDeriv 2 (fun y ↦ iteratedDeriv 2 (fun z ↦ u z τ) y) x -
        iteratedDeriv 2 (fun y ↦ (k₃ / k₁) * (u y τ) ^ 3) x := by
    have h1 : deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ u z τ) y - (k₃ / k₁) * (u y τ) ^ 3) =
        fun y ↦ deriv (fun z ↦ iteratedDeriv 2 (fun w ↦ u w τ) z) y -
          deriv (fun z ↦ (k₃ / k₁) * (u z τ) ^ 3) y := funext fun y ↦
      deriv_sub (hdisp_cd.differentiable (by simp) y) (hnl_cd.differentiable (by simp) y)
    have hd_disp : HasDerivAt (deriv (fun z ↦ iteratedDeriv 2 (fun w ↦ u w τ) z))
        (iteratedDeriv 2 (fun y ↦ iteratedDeriv 2 (fun z ↦ u z τ) y) x) x := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hdisp_cd.contDiffAt (x := x))
    have hd_nl : HasDerivAt (deriv (fun z ↦ (k₃ / k₁) * (u z τ) ^ 3))
        (iteratedDeriv 2 (fun y ↦ (k₃ / k₁) * (u y τ) ^ 3) x) x := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hnl_cd.contDiffAt (x := x))
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    exact (hd_disp.fun_sub hd_nl).deriv
  rw [hu_t2, congrFun hu_x2_fun x, hsub2, hu_x4, hu_cube_x2]
  have hα4 : α ^ 4 = (k₂ / k₁) ^ 2 := by calc α ^ 4 = (α ^ 2) ^ 2 := by ring
    _ = (k₂ / k₁) ^ 2 := by rw [hα_sq]
  rw [hβ_sq, hα_sq, hα4]
  have hfactor :
      ρ₀ * k₂ / k₁ ^ 2 * iteratedDeriv 2 (fun t ↦ v (α * x) t) (β * τ) -
        k₂ / k₁ * iteratedDeriv 2 (fun z ↦ v z (β * τ)) (α * x) +
        ((k₂ / k₁) ^ 2 * iteratedDeriv 4 (fun z ↦ v z (β * τ)) (α * x) -
          k₃ / k₁ * (k₂ / k₁) * iteratedDeriv 2 (fun z ↦ (v z (β * τ)) ^ 3) (α * x)) =
      (k₂ / k₁ ^ 2) *
        (ρ₀ * iteratedDeriv 2 (fun t ↦ v (α * x) t) (β * τ) -
          k₁ * iteratedDeriv 2 (fun z ↦ v z (β * τ)) (α * x) -
          k₃ * iteratedDeriv 2 (fun z ↦ (v z (β * τ)) ^ 3) (α * x) +
          k₂ * iteratedDeriv 4 (fun z ↦ v z (β * τ)) (α * x)) := by
    field_simp [hk₁.ne']; ring
  rw [hfactor, hv_pde (α * x) (β * τ), mul_zero]

private lemma not_isMax_of_deriv2_pos {g : ℝ → ℝ} {z₀ D : ℝ}
    (hg : Continuous g) (hmax : ∀ z, g z ≤ g z₀) (h1 : deriv g z₀ = 0)
    (h2 : HasDerivAt (deriv g) D z₀) (hD : 0 < D) : False := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (deriv g (z₀ + t) - deriv g z₀) :=
    h2.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  have hstrict : StrictMonoOn g (Icc z₀ (z₀ + δ / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuousOn fun z hz ↦ ?_
    rw [interior_Icc] at hz
    have ht : 0 < z - z₀ := sub_pos.mpr hz.1
    have hq := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith [hz.2]) ht
    rw [add_sub_cancel, h1, sub_zero, smul_eq_mul] at hq
    exact pos_of_mul_pos_right hq (inv_pos.mpr ht).le
  exact not_lt_of_ge (hmax (z₀ + δ / 2))
    (hstrict (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith))

/-- Nonexistence of nontrivial finite-energy solitary waves for the Giorgio et al. model:
for `k_2, k_3 > 0` and arbitrary `k_1, \rho_0, c \in \mathbb{R}`, every classical `C^2`
traveling strain profile `u : \mathbb{R} \to \mathbb{R}` satisfying
`k_2 u'' = (k_1 - \rho_0 c^2) u + k_3 u^3` with `u(z) \to 0` and `u'(z) \to 0` as `|z| \to \infty`
vanishes identically (`\forall z, u(z) = 0`). -/
theorem giorgio_no_nontrivial_solitary_wave {k₁ k₂ k₃ ρ₀ : ℝ}
    (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (c : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ (2 : ℕ) u)
    (hode : ∀ z, k₂ * iteratedDeriv 2 u z = (k₁ - ρ₀ * c ^ 2) * u z + k₃ * (u z) ^ 3)
    (hu_lim : Tendsto u (cocompact ℝ) (𝓝 0))
    (hu'_lim : Tendsto (deriv u) (cocompact ℝ) (𝓝 0)) :
    ∀ z, u z = 0 := by
  let E : ℝ → ℝ := fun z ↦
    k₂ / 2 * (deriv u z) ^ 2 - (k₁ - ρ₀ * c ^ 2) / 2 * (u z) ^ 2 - k₃ / 4 * (u z) ^ 4
  have hE_deriv : ∀ z, HasDerivAt E 0 z := fun z ↦ by
    have hu1 : HasDerivAt u (deriv u z) z := (hu.differentiable (by simp) z).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u z) z := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hu.contDiffAt (x := z))
    convert (((hu2.fun_pow 2).const_mul (k₂ / 2)).fun_sub
      ((hu1.fun_pow 2).const_mul ((k₁ - ρ₀ * c ^ 2) / 2))).fun_sub
      ((hu1.fun_pow 4).const_mul (k₃ / 4)) using 1
    calc (0 : ℝ) = deriv u z * (k₂ * iteratedDeriv 2 u z -
            ((k₁ - ρ₀ * c ^ 2) * u z + k₃ * (u z) ^ 3)) := by rw [hode z, sub_self, mul_zero]
      _ = _ := by ring
  have hE_const : ∀ z₁ z₂, E z₁ = E z₂ :=
    is_const_of_deriv_eq_zero (fun z ↦ (hE_deriv z).differentiableAt)
      (fun z ↦ (hE_deriv z).deriv)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have ht := hu_lim.mono_left atTop_le_cocompact
    have ht' := hu'_lim.mono_left atTop_le_cocompact
    simpa [E] using (((ht'.pow 2).const_mul (k₂ / 2)).sub
      ((ht.pow 2).const_mul ((k₁ - ρ₀ * c ^ 2) / 2))).sub ((ht.pow 4).const_mul (k₃ / 4))
  have hfirst_int : ∀ z,
      k₂ / 2 * (deriv u z) ^ 2 = (k₁ - ρ₀ * c ^ 2) / 2 * (u z) ^ 2 + k₃ / 4 * (u z) ^ 4 := by
    intro z
    have hEz : E z = 0 := tendsto_nhds_unique
      (by rw [show E = fun _ ↦ E z from funext fun x ↦ hE_const x z]; exact tendsto_const_nhds)
      hE_lim
    dsimp only [E] at hEz; linarith
  by_contra hne
  push Not at hne
  obtain ⟨z₀, hz₀⟩ := hne
  have hpos₀ : 0 < (u z₀) ^ 2 := sq_pos_of_ne_zero hz₀
  have hev : {z : ℝ | (u z) ^ 2 < (u z₀) ^ 2} ∈ cocompact ℝ :=
    (by simpa using hu_lim.pow 2 : Tendsto (fun z ↦ (u z) ^ 2) (cocompact ℝ) (𝓝 0)).eventually
      (Iio_mem_nhds hpos₀)
  rw [Filter.mem_cocompact] at hev
  obtain ⟨K, hK_c, hK_sub⟩ := hev
  rcases hK_c.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  set M : ℝ := max (max R |z₀|) 1
  have hz₀_mem : z₀ ∈ Icc (-M) M := abs_le.mp (le_trans (le_max_right _ _) (le_max_left _ _))
  have hK_Icc : K ⊆ Icc (-M) M := fun x hx ↦ by
    have hb : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
    exact abs_le.mp (hb.trans (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨z_max, _, hmax_on⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨z₀, hz₀_mem⟩ (hu.continuous.pow 2).continuousOn
  have hmax_all : ∀ z : ℝ, (u z) ^ 2 ≤ (u z_max) ^ 2 := fun z ↦ by
    by_cases hz : z ∈ Icc (-M) M
    · exact hmax_on hz
    · exact le_trans (le_of_lt (hK_sub fun h ↦ hz (hK_Icc h))) (hmax_on hz₀_mem)
  have hmax_pos : 0 < (u z_max) ^ 2 := lt_of_lt_of_le hpos₀ (hmax_on hz₀_mem)
  have hderiv_sq : deriv (fun z ↦ (u z) ^ 2) z_max = 0 :=
    (IsMaxOn.isLocalMax (fun z _ ↦ hmax_all z) univ_mem).deriv_eq_zero
  have hd_sq : ∀ z, HasDerivAt (fun y ↦ (u y) ^ 2) (2 * u z * deriv u z) z := fun z ↦ by
    simpa [pow_one] using ((hu.differentiable (by simp) z).hasDerivAt).fun_pow 2
  have hu'_max : deriv u z_max = 0 := by
    have h0 := hderiv_sq; rw [(hd_sq z_max).deriv] at h0
    exact (mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero two_ne_zero fun h ↦ by simp [h] at hmax_pos)
  have hfi := hfirst_int z_max
  rw [hu'_max, zero_pow two_ne_zero, mul_zero] at hfi
  have hcoeff : k₁ - ρ₀ * c ^ 2 = -(k₃ / 2) * (u z_max) ^ 2 := by
    have h1 : ((k₁ - ρ₀ * c ^ 2) / 2 + k₃ / 4 * (u z_max) ^ 2) * (u z_max) ^ 2 = 0 := by linarith
    linarith [(mul_eq_zero.mp h1).resolve_right hmax_pos.ne']
  have hu''_eq : k₂ * iteratedDeriv 2 u z_max = (k₃ / 2) * (u z_max) ^ 3 := by
    have ho := hode z_max; rw [hcoeff] at ho; linarith
  have h2nd : HasDerivAt (deriv (fun z ↦ (u z) ^ 2))
      (2 * u z_max * iteratedDeriv 2 u z_max) z_max := by
    rw [show deriv (fun z ↦ (u z) ^ 2) = fun z ↦ 2 * u z * deriv u z from
      funext fun z ↦ (hd_sq z).deriv]
    have hu1 : HasDerivAt u (deriv u z_max) z_max :=
      (hu.differentiable (by simp) z_max).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u z_max) z_max := by
      simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (hu.contDiffAt (x := z_max))
    convert (hu1.const_mul 2).fun_mul hu2 using 1
    rw [hu'_max]; ring
  have h2nd_pos : 0 < 2 * u z_max * iteratedDeriv 2 u z_max := by
    have hprod : 0 < k₂ * (2 * u z_max * iteratedDeriv 2 u z_max) := by
      calc (0 : ℝ) < k₃ * ((u z_max) ^ 2) ^ 2 := mul_pos hk₃ (sq_pos_of_pos hmax_pos)
        _ = 2 * u z_max * (k₃ / 2 * (u z_max) ^ 3) := by ring
        _ = 2 * u z_max * (k₂ * iteratedDeriv 2 u z_max) := by rw [hu''_eq]
        _ = k₂ * (2 * u z_max * iteratedDeriv 2 u z_max) := by ring
    exact pos_of_mul_pos_right hprod hk₂.le
  exact not_isMax_of_deriv2_pos (hu.continuous.pow 2) hmax_all hderiv_sq h2nd h2nd_pos

end Papers.arxiv_2610_36198
