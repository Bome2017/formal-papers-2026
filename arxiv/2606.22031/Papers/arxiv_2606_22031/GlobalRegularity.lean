module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.DoubleWell

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Clopen
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global C² Regularity, Uniqueness Across Contact Times, and C¹ Non-Uniqueness

Section 3.3 of
`Piero-Renan_2026_.tex`:

1. **Global `C²` regularity** (`contDiff_two_of_isWeakEulerLagrangeOn_top`,
   `IsCConnection.entireConnectingOrbit_contDiff_two`): when `ϕ ∈ C¹([0, ∞))` and `ϕ 0 > 0`, every
   global `C¹` weak solution (and in particular `entireConnectingOrbit α ω q`) is globally
   `ContDiff ℝ 2` and satisfies the Euler–Lagrange equation classically at every `t : ℝ`.
2. **Global uniqueness across contact times** (`eq_of_isWeakEulerLagrangeOn_top_of_eq`,
   `IsCConnection.unique_entire_extension`): when in addition `LocallyLipschitz (gradient V)`
   (in particular whenever `V` is `ContDiff ℝ 2`, `locallyLipschitz_gradient_of_contDiff_two`), any
   two global `C¹` weak solutions with matching Cauchy data at some time `t₀` coincide on all of
   `ℝ`, so `entireConnectingOrbit α ω q` is the unique global `C¹` weak extension of `q`.
3. **Sharpness counterexample for `ContDiff ℝ 1` potentials**
   (`nonunique_extension_contDiff_one_witness`): with `ϕ ≡ 1` (`ContDiffOn ℝ 1 ϕ (Ici 0)` and
   `ϕ 0 = 1 > 0`) and a `ContDiff ℝ 1` double-well potential `V` on `EuclideanSpace ℝ (Fin 1)`, a
   minimal `0`-connection on `(0, ⊤)` admits two distinct `ContDiff ℝ 2` global solutions of
   `IsWeakEulerLagrangeOn` agreeing on `[0, ∞)` (symmetric reflection vs. resting at `0`).

## Source correspondence

* `\label{r:regolaritàglobale}`: Section 3.3.

## Formalization Notes

See `README.md#formalization-notes` for `\label{r:regolaritàglobale}` (`arXiv:2606.22031`):
unique continuation across contact times requires `∇V` to be locally Lipschitz in addition to
`V ∈ C¹`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Global C² regularity and ODE uniqueness across contact times -/

section GlobalRegularityAndUniqueness

/-- When `ϕ ∈ C¹([0, ∞))` and `0 < ϕ 0`, every global `C¹` weak solution `q` of
`(ϕ(‖q'‖) q')' = ∇V(q)` is globally `C²` on `ℝ` and solves the Euler–Lagrange equation
classically at every `t : ℝ`. -/
theorem contDiff_two_of_isWeakEulerLagrangeOn_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) (hcd0 : ContDiffOn ℝ 1 ϕ (Ici 0)) (hϕ0 : 0 < ϕ 0)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) {q : ℝ → E} (hq : ContDiff ℝ 1 q)
    (hEL : IsWeakEulerLagrangeOn ϕ V ⊤ q (deriv q)) :
    ContDiff ℝ 2 q ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ momentumField ϕ (deriv q s)) (gradient V (q t)) t := by
  have hgrad_cont : Continuous (fun t ↦ gradient V (q t)) :=
    (continuous_gradient_of_contDiff hV).comp hq.continuous
  have hmom_cont : Continuous (fun t ↦ momentumField ϕ (deriv q t)) :=
    hϕ.continuous_momentumField.comp (hq.continuous_deriv le_rfl)
  have hinv_cd : ContDiff ℝ 1 (momentumInv ϕ : E → E) :=
    hϕ.contDiff_momentumInv_of_contDiffOn_Ici hcd0 hϕ0
  have hpoint : ∀ t₀ : ℝ, ContDiffAt ℝ 2 q t₀ ∧
      HasDerivAt (fun s ↦ momentumField ϕ (deriv q s)) (gradient V (q t₀)) t₀ := fun t₀ ↦ by
    let a := t₀ - 1; let b := t₀ + 1
    have ht₀_Ioo : t₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    obtain ⟨c₀, hc₀⟩ := (hEL.mono (U' := ⟨Ioo a b, isOpen_Ioo⟩)
      le_top).exists_ae_eq_add_integral_gradient ht₀_Ioo
    let p : ℝ → E := fun t ↦ c₀ + ∫ s in t₀..t, gradient V (q s)
    have hp_deriv : ∀ t : ℝ, HasDerivAt p (gradient V (q t)) t := fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hgrad_cont.intervalIntegrable t₀ t)
        (hgrad_cont.stronglyMeasurableAtFilter _ _) hgrad_cont.continuousAt).const_add c₀
    have hp_cd : ContDiff ℝ 1 p := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hp_deriv t).differentiableAt,
      by simpa only [show deriv p = fun t ↦ gradient V (q t) from
        funext fun t ↦ (hp_deriv t).deriv] using hgrad_cont⟩
    have heq_Ioo : EqOn (fun t ↦ momentumField ϕ (deriv q t)) p (Ioo a b) :=
      Measure.eqOn_open_of_ae_eq hc₀ isOpen_Ioo hmom_cont.continuousOn hp_cd.continuous.continuousOn
    have hd_cd : ContDiffOn ℝ 1 (deriv q) (Ioo a b) :=
      (hinv_cd.comp hp_cd).contDiffOn.congr fun t ht ↦ by
        dsimp [Function.comp_def]; rw [← heq_Ioo ht, hϕ.momentumInv_momentumField]
    have hq_cd2 : ContDiffOn ℝ 2 q (Ioo a b) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun t _ ↦ (hq.differentiable one_ne_zero t).differentiableWithinAt,
        fun h ↦ absurd h (by simp), hd_cd⟩
    exact ⟨hq_cd2.contDiffAt (isOpen_Ioo.mem_nhds ht₀_Ioo),
      (hp_deriv t₀).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₀_Ioo) fun t ht ↦ heq_Ioo ht)⟩
  exact ⟨contDiff_iff_contDiffAt.2 fun t ↦ (hpoint t).1, fun t ↦ (hpoint t).2⟩

/-- Global `C²` regularity of `entireConnectingOrbit α ω q` when `ϕ ∈ C¹([0, ∞))` and `0 < ϕ 0`. -/
theorem IsCConnection.entireConnectingOrbit_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) (hcd0 : ContDiffOn ℝ 1 ϕ (Ici 0)) (hϕ0 : 0 < ϕ 0)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {α ω : EReal} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q) :
    let q_c := entireConnectingOrbit α ω q
    ContDiff ℝ 2 q_c ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ momentumField ϕ (deriv q_c s)) (gradient V (q_c t)) t := by
  obtain ⟨hcd1, _, hEL, _⟩ := hc.entireConnectingOrbit_properties hϕ hV hsep
  exact contDiff_two_of_isWeakEulerLagrangeOn_top hϕ hcd0 hϕ0 hV hcd1 hEL

/-- Any `C²` potential has locally Lipschitz gradient. -/
theorem locallyLipschitz_gradient_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} (hV : ContDiff ℝ 2 V) :
    LocallyLipschitz (gradient V) := by
  have hgrad : gradient V = ((InnerProductSpace.toDual ℝ E).symm : StrongDual ℝ E → E) ∘
      fderiv ℝ V := by
    rw [gradient_eq fun x ↦ ((hV.differentiable (by norm_num) x).hasFDerivAt).hasGradientAt]
    rfl
  rw [hgrad]
  exact ((InnerProductSpace.toDual ℝ E).symm.isometry.lipschitzWith.locallyLipschitz).comp
    (hV.fderiv_right (m := 1) (by norm_num)).locallyLipschitz

/-- Global uniqueness of `C¹` weak solutions across contact times: when `ϕ ∈ C¹([0, ∞))`,
`0 < ϕ 0`, and `LocallyLipschitz (gradient V)`, any two global `C¹` weak solutions agreeing in
position and velocity at some time `t₀ : ℝ` are equal everywhere on `ℝ`. -/
theorem eq_of_isWeakEulerLagrangeOn_top_of_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) (hcd0 : ContDiffOn ℝ 1 ϕ (Ici 0)) (hϕ0 : 0 < ϕ 0)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hV_lip : LocallyLipschitz (gradient V))
    {q₁ q₂ : ℝ → E} (hq₁ : ContDiff ℝ 1 q₁) (hEL₁ : IsWeakEulerLagrangeOn ϕ V ⊤ q₁ (deriv q₁))
    (hq₂ : ContDiff ℝ 1 q₂) (hEL₂ : IsWeakEulerLagrangeOn ϕ V ⊤ q₂ (deriv q₂))
    {t₀ : ℝ} (hq_eq : q₁ t₀ = q₂ t₀) (hd_eq : deriv q₁ t₀ = deriv q₂ t₀) : q₁ = q₂ := by
  have hinv_lip : LocallyLipschitz (momentumInv ϕ : E → E) :=
    hϕ.locallyLipschitz_momentumInv_of_contDiffOn_Ici hcd0 hϕ0
  let F : E × E → E × E := fun z ↦ (momentumInv ϕ z.2, gradient V z.1)
  have hF_lip : LocallyLipschitz F :=
    (hinv_lip.comp LipschitzWith.prod_snd.locallyLipschitz).prodMk
      (hV_lip.comp LipschitzWith.prod_fst.locallyLipschitz)
  have hcl₁ := (contDiff_two_of_isWeakEulerLagrangeOn_top hϕ hcd0 hϕ0 hV hq₁ hEL₁).2
  have hcl₂ := (contDiff_two_of_isWeakEulerLagrangeOn_top hϕ hcd0 hϕ0 hV hq₂ hEL₂).2
  let z₁ : ℝ → E × E := fun t ↦ (q₁ t, momentumField ϕ (deriv q₁ t))
  let z₂ : ℝ → E × E := fun t ↦ (q₂ t, momentumField ϕ (deriv q₂ t))
  have hz₁_cont : Continuous z₁ :=
    hq₁.continuous.prodMk (hϕ.continuous_momentumField.comp (hq₁.continuous_deriv le_rfl))
  have hz₂_cont : Continuous z₂ :=
    hq₂.continuous.prodMk (hϕ.continuous_momentumField.comp (hq₂.continuous_deriv le_rfl))
  have hz₁_deriv : ∀ t : ℝ, HasDerivAt z₁ (F (z₁ t)) t := fun t ↦ by
    have h1 : HasDerivAt q₁ (momentumInv ϕ (z₁ t).2) t := by
      dsimp [z₁]; rw [hϕ.momentumInv_momentumField]
      exact (hq₁.differentiable one_ne_zero t).hasDerivAt
    exact h1.prodMk (hcl₁ t)
  have hz₂_deriv : ∀ t : ℝ, HasDerivAt z₂ (F (z₂ t)) t := fun t ↦ by
    have h1 : HasDerivAt q₂ (momentumInv ϕ (z₂ t).2) t := by
      dsimp [z₂]; rw [hϕ.momentumInv_momentumField]
      exact (hq₂.differentiable one_ne_zero t).hasDerivAt
    exact h1.prodMk (hcl₂ t)
  let S : Set ℝ := {t : ℝ | z₁ t = z₂ t}
  have hS_closed : IsClosed S := isClosed_eq hz₁_cont hz₂_cont
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t ht
    obtain ⟨K, U, hU_nhds, hU_lip⟩ := hF_lip (z₁ t)
    have h1 : ∀ᶠ s in 𝓝 t, z₁ s ∈ U := hz₁_cont.continuousAt.eventually_mem hU_nhds
    have h2 : ∀ᶠ s in 𝓝 t, z₂ s ∈ U := hz₂_cont.continuousAt.eventually_mem (ht ▸ hU_nhds)
    have hev := ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ U)
      (Eventually.of_forall fun _ ↦ hU_lip)
      (h1.mono fun s hs ↦ ⟨hz₁_deriv s, hs⟩)
      (h2.mono fun s hs ↦ ⟨hz₂_deriv s, hs⟩) ht
    exact hev.mono fun s hs ↦ hs
  have hS_univ : S = univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩
      ⟨t₀, Prod.ext hq_eq (congrArg (momentumField ϕ) hd_eq)⟩
  funext t
  exact congrArg Prod.fst (hS_univ.symm ▸ mem_univ t : t ∈ S)

/-- Under `ϕ ∈ C¹([0, ∞))`, `0 < ϕ 0`, and `LocallyLipschitz (gradient V)`,
`entireConnectingOrbit α ω q` is the unique global `C¹` weak Euler–Lagrange extension of `q` on
`closedInterval α ω`. -/
theorem IsCConnection.unique_entire_extension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) (hcd0 : ContDiffOn ℝ 1 ϕ (Ici 0)) (hϕ0 : 0 < ϕ 0)
    {V : E → ℝ} (hV : ContDiff ℝ 1 V) (hV_lip : LocallyLipschitz (gradient V))
    {c : ℝ} {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α ω : EReal} {q qtilde : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus α ω q)
    (hq_cd1 : ContDiff ℝ 1 qtilde) (hq_EL : IsWeakEulerLagrangeOn ϕ V ⊤ qtilde (deriv qtilde))
    (hagree : ∀ t ∈ closedInterval α ω, qtilde t = q t) :
    qtilde = entireConnectingOrbit α ω q := by
  obtain ⟨t₀, ht₀⟩ := openInterval_nonempty_iff.2 hc.lt
  let q_c := entireConnectingOrbit α ω q
  have hqc_prop := hc.entireConnectingOrbit_properties hϕ hV hsep
  have hev_eq : qtilde =ᶠ[𝓝 t₀] q_c :=
    Filter.Eventually.mono ((isOpen_openInterval α ω).mem_nhds ht₀) fun t ht ↦ by
      have hts := openInterval_subset_closedInterval α ω ht
      rw [hagree t hts]
      exact (entireConnectingOrbit_eq_on_closedInterval hc.lt q hts).symm
  exact eq_of_isWeakEulerLagrangeOn_top_of_eq hϕ hcd0 hϕ0 hV hV_lip hq_cd1 hq_EL hqc_prop.1
    hqc_prop.2.2.1 (t₀ := t₀) hev_eq.eq_of_nhds hev_eq.deriv_eq

end GlobalRegularityAndUniqueness

/-! ### Active C² regularity/uniqueness witness and C¹ non-uniqueness counterexample -/

section Witnesses

/-- Active witness for `IsCConnection.entireConnectingOrbit_contDiff_two` and
`IsCConnection.unique_entire_extension`: for `ϕ(s) = 1 + s²` (`ϕ 0 = 1 > 0`, `C¹` on `[0, ∞)`) and
quartic double-well `V(x) = ‖x - e₀‖² ‖x + e₀‖²` (`C²`) on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`),
the generated `0`-energy connecting orbit is globally `ContDiff ℝ 2` and is the unique global `C¹`
weak extension. -/
theorem entireConnectingOrbit_contDiff_two_and_unique_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    ∃ α ω : EReal, ∃ q : ℝ → EuclideanSpace ℝ (Fin d),
      IsMinimalCConnection (fun s ↦ 1 + s ^ 2) V 0 {-e₀} {e₀} α ω q ∧
      ContDiff ℝ 2 (entireConnectingOrbit α ω q) ∧
      ∀ qtilde : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 qtilde →
        IsWeakEulerLagrangeOn (fun s ↦ 1 + s ^ 2) V ⊤ qtilde (deriv qtilde) →
        (∀ t ∈ closedInterval α ω, qtilde t = q t) →
        qtilde = entireConnectingOrbit α ω q := by
  intro e₀ V
  have hϕ : IsQuasilinearProfile (fun s ↦ 1 + s ^ 2) 2 4 := isQuasilinearProfile_one_add_sq
  have hcd0 : ContDiffOn ℝ 1 (fun s : ℝ ↦ 1 + s ^ 2) (Ici 0) :=
    (contDiff_const.add (contDiff_id.pow 2)).contDiffOn
  have hϕ0 : (0 : ℝ) < 1 + (0 : ℝ) ^ 2 := by norm_num
  have hdw : IsDoubleWellPotential V (-e₀) e₀ := isDoubleWellPotential_quartic_witness d
  have hV2 : ContDiff ℝ 2 V :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const))
  have hV1 : ContDiff ℝ 1 V := hV2.of_le (by norm_num)
  have hV_lip : LocallyLipschitz (gradient V) := locallyLipschitz_gradient_of_contDiff_two hV2
  have hsep : IsSublevelSeparated V 0 {-e₀} {e₀} := isSublevelSeparated_doubleWell
  obtain ⟨α, ω, q, hmin⟩ := doubleWell_quartic_minimalCConnection_witness d
  exact ⟨α, ω, q, hmin,
    (hmin.1.entireConnectingOrbit_contDiff_two hϕ hcd0 hϕ0 hV1 hsep).1,
    fun qtilde hq_cd hq_EL hagree ↦ hmin.1.unique_entire_extension hϕ hcd0 hϕ0 hV1 hV_lip hsep
      hq_cd hq_EL hagree⟩

private lemma isQuasilinearProfile_one : IsQuasilinearProfile (fun _ : ℝ ↦ (1 : ℝ)) 2 2 := by
  refine IsQuasilinearProfile.mk_of_bounds contDiffOn_const (fun _ _ ↦ zero_lt_one)
    one_lt_two le_rfl fun s _ ↦ ?_
  have hd : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) * r) 1 s := by
    simpa using (hasDerivAt_id s).const_mul (1 : ℝ)
  rw [hd.deriv, div_one]; norm_num

private lemma nFunctionOfDensity_one (s : ℝ) :
    nFunctionOfDensity (fun _ : ℝ ↦ (1 : ℝ)) s = s ^ 2 / 2 := by
  rw [nFunctionOfDensity_def]
  have hhd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (x * 1) x := fun x ↦ by
    simpa [mul_comm] using ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hhd x)
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)]
  simp [sq_abs]

private def cePow32 (u : ℝ) : ℝ := |u| * √|u|
private def cePow32Deriv (u : ℝ) : ℝ := (3 / 2 : ℝ) * (if 0 ≤ u then √|u| else -√|u|)
private def cePow52 (w : ℝ) : ℝ := w ^ 2 * √|w|
private def cePow52Deriv (w : ℝ) : ℝ := (5 / 2 : ℝ) * (w * √|w|)
private def cePot1D (x : ℝ) : ℝ := 8 * cePow32 x * cePow52 (1 - x)
private def ceY (t : ℝ) : ℝ := t ^ 4 / (1 + t ^ 4)
private def ceYDeriv (t : ℝ) : ℝ := 4 * t ^ 3 / (1 + t ^ 4) ^ 2
private def ceYSecond (t : ℝ) : ℝ :=
  (12 * t ^ 2 * (1 + t ^ 4) ^ 2 - 4 * t ^ 3 * (8 * t ^ 3 * (1 + t ^ 4))) / (1 + t ^ 4) ^ 4

private lemma hasDerivAt_cePow32 (u : ℝ) : HasDerivAt cePow32 (cePow32Deriv u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : cePow32 =ᶠ[𝓝 u] fun s ↦ (-s) * √(-s) :=
      Filter.Eventually.mono (Iio_mem_nhds hu) fun s (hs : s < 0) ↦ by
        simp [cePow32, abs_of_neg hs]
    have hsqrt : HasDerivAt (fun s ↦ √(-s)) (1 / (2 * √(-u)) * (-1)) u :=
      (Real.hasDerivAt_sqrt (neg_ne_zero.2 hu.ne)).comp u (hasDerivAt_neg u)
    have hmul := (hasDerivAt_neg u).mul hsqrt
    have hpos : 0 < -u := neg_pos.2 hu
    have hsq : √(-u) * √(-u) = -u := Real.mul_self_sqrt hpos.le
    have hne : √(-u) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cePow32Deriv, ite_eq_right (not_le.2 hu), abs_of_neg hu]
    calc (-1) * √(-u) + (-u) * (1 / (2 * √(-u)) * (-1))
        = (-1) * √(-u) + (√(-u) * √(-u)) * (1 / (2 * √(-u)) * (-1)) := by rw [hsq]
      _ = (3 / 2 : ℝ) * (-√(-u)) := by field_simp [hne]; ring
  · rw [cePow32Deriv, ite_eq_left le_rfl, abs_zero, Real.sqrt_zero, mul_zero,
      hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_abs_tendsto_zero]
    have ht : Tendsto (fun t : ℝ ↦ √|t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ √|t|) := Real.continuous_sqrt.comp continuous_abs
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' (eventually_nhdsWithin_of_forall fun t ht0 ↦ ?_)
    have hne : t ≠ 0 := ht0
    simp only [Function.comp_def, cePow32, abs_zero, Real.sqrt_zero, mul_zero, sub_zero, zero_add]
    rw [smul_eq_mul, abs_mul, abs_inv, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_cancel_left₀ (abs_ne_zero.2 hne)]
  · have hev : cePow32 =ᶠ[𝓝 u] fun s ↦ s * √s :=
      Filter.Eventually.mono (Ioi_mem_nhds hu) fun s (hs : 0 < s) ↦ by
        simp [cePow32, abs_of_pos hs]
    have hmul := (hasDerivAt_id u).mul (Real.hasDerivAt_sqrt hu.ne')
    have hsq : √u * √u = u := Real.mul_self_sqrt hu.le
    have hne : √u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
    refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cePow32Deriv, ite_eq_left hu.le, abs_of_pos hu]
    calc 1 * √u + u * (1 / (2 * √u))
        = √u + (√u * √u) * (1 / (2 * √u)) := by rw [one_mul, hsq]
      _ = (3 / 2 : ℝ) * √u := by field_simp [hne]; ring

private lemma continuous_cePow32Deriv : Continuous cePow32Deriv := by
  rw [continuous_iff_continuousAt]; intro u
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hcont : Continuous (fun s : ℝ ↦ (3 / 2 : ℝ) * (-√(-s))) :=
      continuous_const.mul (Real.continuous_sqrt.comp continuous_neg).neg
    refine hcont.continuousAt.congr
      (Filter.Eventually.mono (Iio_mem_nhds hu) fun s (hs : s < 0) ↦ ?_)
    simp [cePow32Deriv, not_le.2 hs, abs_of_neg hs]
  · rw [ContinuousAt, cePow32Deriv, ite_eq_left le_rfl, abs_zero, Real.sqrt_zero, mul_zero,
      tendsto_zero_iff_abs_tendsto_zero]
    have hc : Continuous (fun s : ℝ ↦ (3 / 2 : ℝ) * √|s|) :=
      continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
    have ht : Tendsto (fun s : ℝ ↦ (3 / 2 : ℝ) * √|s|) (𝓝 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := 0)).tendsto
    exact ht.congr fun s ↦ by
      dsimp [Function.comp_def, cePow32Deriv]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hcont : Continuous (fun s : ℝ ↦ (3 / 2 : ℝ) * √s) :=
      continuous_const.mul Real.continuous_sqrt
    refine hcont.continuousAt.congr
      (Filter.Eventually.mono (Ioi_mem_nhds hu) fun s (hs : 0 < s) ↦ ?_)
    simp [cePow32Deriv, hs.le, abs_of_pos hs]

private lemma hasDerivAt_cePow52 (w : ℝ) : HasDerivAt cePow52 (cePow52Deriv w) w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hev : cePow52 =ᶠ[𝓝 w] fun s ↦ s ^ 2 * √(-s) :=
      Filter.Eventually.mono (Iio_mem_nhds hw) fun s (hs : s < 0) ↦ by
        simp [cePow52, abs_of_neg hs]
    have hsqrt : HasDerivAt (fun s ↦ √(-s)) (1 / (2 * √(-w)) * (-1)) w :=
      (Real.hasDerivAt_sqrt (neg_ne_zero.2 hw.ne)).comp w (hasDerivAt_neg w)
    have hmul := (hasDerivAt_pow 2 w).mul hsqrt
    have hsq : √(-w) * √(-w) = -w := Real.mul_self_sqrt (neg_pos.2 hw).le
    have hne : √(-w) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hw)).ne'
    refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cePow52Deriv, abs_of_neg hw]
    calc (2 : ℝ) * w ^ (2 - 1) * √(-w) + w ^ 2 * (1 / (2 * √(-w)) * (-1))
        = (4 * w * (√(-w) * √(-w)) - w ^ 2) / (2 * √(-w)) := by simp; field_simp [hne]; ring
      _ = (4 * w * (-w) - w ^ 2) / (2 * √(-w)) := by rw [hsq]
      _ = (5 * w * (-w)) / (2 * √(-w)) := by ring
      _ = (5 * w * (√(-w) * √(-w))) / (2 * √(-w)) := by rw [hsq]
      _ = (5 / 2 : ℝ) * (w * √(-w)) := by field_simp [hne]
  · rw [cePow52Deriv, zero_mul, mul_zero, hasDerivAt_iff_tendsto_slope_zero,
      tendsto_zero_iff_abs_tendsto_zero]
    have ht : Tendsto (fun t : ℝ ↦ |t| * √|t|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| * √|t|) :=
        continuous_abs.mul (Real.continuous_sqrt.comp continuous_abs)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' (eventually_nhdsWithin_of_forall fun t ht0 ↦ ?_)
    have hne : t ≠ 0 := ht0
    simp only [Function.comp_def, cePow52, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero, zero_add]
    rw [smul_eq_mul, abs_mul, abs_inv, abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _), sq,
      mul_assoc, inv_mul_cancel_left₀ (abs_ne_zero.2 hne)]
  · have hev : cePow52 =ᶠ[𝓝 w] fun s ↦ s ^ 2 * √s :=
      Filter.Eventually.mono (Ioi_mem_nhds hw) fun s (hs : 0 < s) ↦ by
        simp [cePow52, abs_of_pos hs]
    have hmul := (hasDerivAt_pow 2 w).mul (Real.hasDerivAt_sqrt hw.ne')
    have hsq : √w * √w = w := Real.mul_self_sqrt hw.le
    have hne : √w ≠ 0 := (Real.sqrt_pos.2 hw).ne'
    refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [cePow52Deriv, abs_of_pos hw]
    calc (2 : ℝ) * w ^ (2 - 1) * √w + w ^ 2 * (1 / (2 * √w))
        = (4 * w * (√w * √w) + w ^ 2) / (2 * √w) := by simp; field_simp [hne]; ring
      _ = (4 * w * w + w ^ 2) / (2 * √w) := by rw [hsq]
      _ = (5 * w * w) / (2 * √w) := by ring
      _ = (5 * w * (√w * √w)) / (2 * √w) := by rw [hsq]
      _ = (5 / 2 : ℝ) * (w * √w) := by field_simp [hne]

private lemma contDiff_cePot1D : ContDiff ℝ 1 cePot1D := by
  have h32 : ContDiff ℝ 1 cePow32 := contDiff_one_iff_deriv.2
    ⟨fun u ↦ (hasDerivAt_cePow32 u).differentiableAt, by
      simpa only [show deriv cePow32 = cePow32Deriv from
        funext fun u ↦ (hasDerivAt_cePow32 u).deriv] using continuous_cePow32Deriv⟩
  have h52_cont : Continuous cePow52Deriv :=
    continuous_const.mul (continuous_id.mul (Real.continuous_sqrt.comp continuous_abs))
  have h52 : ContDiff ℝ 1 cePow52 := contDiff_one_iff_deriv.2
    ⟨fun w ↦ (hasDerivAt_cePow52 w).differentiableAt, by
      simpa only [show deriv cePow52 = cePow52Deriv from
        funext fun w ↦ (hasDerivAt_cePow52 w).deriv] using h52_cont⟩
  exact (contDiff_const.mul h32).mul (h52.comp (contDiff_const.sub contDiff_id))

private lemma hasDerivAt_cePot1D_zero : HasDerivAt cePot1D 0 0 := by
  have h1 : HasDerivAt (fun x ↦ 8 * cePow32 x) 0 0 := by
    simpa [cePow32Deriv] using (hasDerivAt_cePow32 0).const_mul (8 : ℝ)
  have h2 := (hasDerivAt_cePow52 (1 - 0)).comp 0 ((hasDerivAt_const 0 1).sub (hasDerivAt_id 0))
  have hm := h1.mul h2
  have heq : ((fun x ↦ 8 * cePow32 x) * (cePow52 ∘ fun x ↦ 1 - x)) = cePot1D := rfl
  rw [heq] at hm
  refine hm.congr_deriv ?_
  simp [cePow32]

private lemma cePot1D_nonneg (x : ℝ) : 0 ≤ cePot1D x := by
  dsimp [cePot1D, cePow32, cePow52]; positivity

private lemma cePot1D_pos {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : 0 < cePot1D x := by
  dsimp [cePot1D, cePow32, cePow52]
  have ha : 0 < |x| := abs_pos.2 hx0
  have hs : 0 < (1 - x) ^ 2 := sq_pos_iff.2 (sub_ne_zero.2 hx1.symm)
  have hb : 0 < |1 - x| := abs_pos.2 (sub_ne_zero.2 hx1.symm)
  positivity

private lemma ceY_den_pos (t : ℝ) : 0 < 1 + t ^ 4 := by positivity

private lemma ceY_mem_Ico (t : ℝ) : ceY t ∈ Ico (0 : ℝ) 1 := by
  have hd := ceY_den_pos t
  refine ⟨div_nonneg (pow_nonneg (sq_nonneg _) 2 |>.trans_eq (by ring)) hd.le,
    (div_lt_one hd).2 (by linarith [show 0 ≤ t ^ 4 by positivity])⟩

private lemma hasDerivAt_ceY (t : ℝ) : HasDerivAt ceY (ceYDeriv t) t := by
  have hd := (ceY_den_pos t).ne'
  refine ((hasDerivAt_pow 4 t).div
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 4 t)) hd).congr_deriv ?_
  change (4 * t ^ (4 - 1) * (1 + t ^ 4) - t ^ 4 * (0 + 4 * t ^ (4 - 1))) / (1 + t ^ 4) ^ 2 =
    ceYDeriv t
  simp only [ceYDeriv]
  field_simp [hd]; ring

private lemma hasDerivAt_ceYDeriv (t : ℝ) : HasDerivAt ceYDeriv (ceYSecond t) t := by
  have hd := (ceY_den_pos t).ne'
  have hd2 : (1 + t ^ 4) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hnum : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (12 * t ^ 2) t := by
    simpa [mul_assoc] using ((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 4) ^ 2) (8 * t ^ 3 * (1 + t ^ 4)) t :=
    (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 4 t)).pow 2).congr_deriv (by simp; ring)
  exact (hnum.div hden hd2).congr_deriv (by simp only [ceYSecond]; field_simp [hd2])

private lemma half_sq_ceYDeriv_eq_cePot1D (t : ℝ) :
    (1 / 2 : ℝ) * (ceYDeriv t) ^ 2 = cePot1D (ceY t) := by
  have hd := ceY_den_pos t
  have hmem := ceY_mem_Ico t
  have h1y : 1 - ceY t = 1 / (1 + t ^ 4) := by dsimp [ceY]; field_simp [hd.ne']; ring
  have hsqrt1 : √(ceY t) = t ^ 2 / √(1 + t ^ 4) := by
    dsimp [ceY]
    rw [Real.sqrt_div (by positivity), show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
  have hsqrt2 : √(1 - ceY t) = 1 / √(1 + t ^ 4) := by
    rw [h1y, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsqd : √(1 + t ^ 4) * √(1 + t ^ 4) = 1 + t ^ 4 := Real.mul_self_sqrt hd.le
  have hne_s : √(1 + t ^ 4) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  rw [cePot1D, cePow32, cePow52, abs_of_nonneg hmem.1, abs_of_nonneg (sub_nonneg.2 hmem.2.le),
    hsqrt1, hsqrt2, h1y]
  dsimp [ceY, ceYDeriv]
  calc (1 / 2 : ℝ) * (4 * t ^ 3 / (1 + t ^ 4) ^ 2) ^ 2
      = 8 * t ^ 6 / (1 + t ^ 4) ^ 4 := by rw [div_pow]; ring
    _ = 8 * t ^ 6 / ((1 + t ^ 4) ^ 3 * (√(1 + t ^ 4) * √(1 + t ^ 4))) := by rw [hsqd]; ring
    _ = 8 * (t ^ 4 / (1 + t ^ 4) * (t ^ 2 / √(1 + t ^ 4))) *
          ((1 / (1 + t ^ 4)) ^ 2 * (1 / √(1 + t ^ 4))) := by field_simp [hd.ne', hne_s]

private lemma ceYSecond_eq_deriv_cePot1D (t : ℝ) :
    ceYSecond t = deriv cePot1D (ceY t) := by
  by_cases ht0 : t = 0
  · subst ht0; simp [ceYSecond, ceY, hasDerivAt_cePot1D_zero.deriv]
  · have hL : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (ceYDeriv s) ^ 2) (ceYDeriv t * ceYSecond t) t := by
      convert ((hasDerivAt_ceYDeriv t).pow 2).const_mul (1 / 2 : ℝ) using 1; ring
    have hR : HasDerivAt (fun s ↦ cePot1D (ceY s)) (deriv cePot1D (ceY t) * ceYDeriv t) t :=
      (contDiff_cePot1D.differentiable one_ne_zero (ceY t)).hasDerivAt.comp t (hasDerivAt_ceY t)
    have heq : (fun s ↦ (1 / 2 : ℝ) * (ceYDeriv s) ^ 2) = fun s ↦ cePot1D (ceY s) :=
      funext half_sq_ceYDeriv_eq_cePot1D
    have hmul : ceYDeriv t * ceYSecond t = deriv cePot1D (ceY t) * ceYDeriv t :=
      hL.unique (heq ▸ hR)
    have hyd : ceYDeriv t ≠ 0 := by
      dsimp [ceYDeriv]; exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht0))
        (pow_ne_zero 2 (ceY_den_pos t).ne')
    exact mul_left_cancel₀ hyd (hmul.trans (mul_comm _ _))

/-- Sharpness counterexample for `\label{r:regolaritàglobale}` (`arXiv:2606.22031`, Section 3.3):
with `ϕ ≡ 1` (`ContDiffOn ℝ 1 ϕ (Ici 0)` and `ϕ 0 = 1 > 0`) and the `ContDiff ℝ 1` double-well
potential `V(x) = 8 * |x 0|^(3/2) * |1 - x 0|^(5/2)` on `EuclideanSpace ℝ (Fin 1)`, the explicit
trajectory `q₀(t) = (t⁴ / (1 + t⁴)) • e₀` is a minimal `0`-connection on `(0, ⊤)` between `{0}`
and `{e₀}` that admits two distinct `ContDiff ℝ 2` global solutions `q₁, q₂` of
`IsWeakEulerLagrangeOn (fun _ ↦ 1) V ⊤` (symmetric reflection vs. resting at `0` for `t ≤ 0`)
matching `q₀` on `closedInterval (0 : EReal) ⊤` and agreeing in `(q, deriv q)` at `t = 0`, yet
`q₁ (-1) ≠ q₂ (-1)` (and `¬ LocallyLipschitz (gradient V)`). -/
theorem nonunique_extension_contDiff_one_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ϕ : ℝ → ℝ := fun _ ↦ 1
    let V : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ 8 * (|x 0| * √|x 0|) * ((1 - x 0) ^ 2 * √|1 - x 0|)
    let q₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ 4 / (1 + t ^ 4)) • e₀
    IsQuasilinearProfile ϕ 2 2 ∧
      ContDiffOn ℝ 1 ϕ (Ici 0) ∧
      0 < ϕ 0 ∧
      ContDiff ℝ 1 V ∧
      IsDoubleWellPotential V 0 e₀ ∧
      IsMinimalCConnection ϕ V 0 {0} {e₀} (0 : EReal) ⊤ q₀ ∧
      ∃ q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin 1),
        ContDiff ℝ 2 q₁ ∧ ContDiff ℝ 2 q₂ ∧
        IsWeakEulerLagrangeOn ϕ V ⊤ q₁ (deriv q₁) ∧
        IsWeakEulerLagrangeOn ϕ V ⊤ q₂ (deriv q₂) ∧
        (∀ t : ℝ, energy ϕ V q₁ (deriv q₁) t = 0) ∧
        (∀ t : ℝ, energy ϕ V q₂ (deriv q₂) t = 0) ∧
        (∀ t ∈ closedInterval (0 : EReal) ⊤, q₁ t = q₀ t) ∧
        (∀ t ∈ closedInterval (0 : EReal) ⊤, q₂ t = q₀ t) ∧
        q₁ 0 = q₂ 0 ∧ deriv q₁ 0 = deriv q₂ 0 ∧ q₁ (-1) ≠ q₂ (-1) ∧
        ¬ LocallyLipschitz (gradient V) := by
  intro e₀ ϕ V q₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx_repr : ∀ x : EuclideanSpace ℝ (Fin 1), x = (x 0) • e₀ := fun x ↦
    PiLp.ext fun i ↦ by fin_cases i; simp [e₀]
  have hnorm_x : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
    conv_lhs => rw [hx_repr x]
    rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
  have hϕ : IsQuasilinearProfile ϕ 2 2 := isQuasilinearProfile_one
  have hcd0 : ContDiffOn ℝ 1 ϕ (Ici 0) := contDiffOn_const
  have hϕ0 : 0 < ϕ 0 := zero_lt_one
  have hV_eq : V = fun x ↦ cePot1D (x 0) := rfl
  have hq₀_eq : q₀ = fun t ↦ ceY t • e₀ := rfl
  have hV_cd : ContDiff ℝ 1 V := by
    rw [hV_eq]
    exact contDiff_cePot1D.comp
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hgrad_V : ∀ x : EuclideanSpace ℝ (Fin 1), gradient V x = deriv cePot1D (x 0) • e₀ :=
    fun x ↦ by
      have hV_deriv : HasFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (deriv cePot1D (x 0) • e₀)) x := by
        rw [hV_eq]
        have h1 := ((contDiff_cePot1D.differentiable one_ne_zero (x 0)).hasDerivAt
          ).comp_hasFDerivAt x (EuclideanSpace.proj (0 : Fin 1) :
            EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
        refine h1.congr_fderiv ?_
        ext w
        simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, e₀, Finset.univ_unique,
          mul_comm]
      exact (hasGradientAt_iff_hasFDerivAt.2 hV_deriv).gradient
  have hdw : IsDoubleWellPotential V 0 e₀ := by
    refine isDoubleWellPotential_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; have := h0.symm ▸ he₀; simp at this
    · simp [V]
    · simp [V, e₀]
    · intro x hx0 hx1
      rw [hV_eq]
      refine cePot1D_pos (fun hx ↦ hx0 (by rw [hx_repr x, hx, zero_smul])) ?_
      intro hx; exact hx1 (by rw [hx_repr x, hx, one_smul])
    · refine lt_of_lt_of_le (by norm_num : (0 : EReal) < 1) ?_
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2).compl_mem_cocompact]
        with x hx
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, hnorm_x x] at hx
      have h32 : 1 ≤ cePow32 (x 0) := by
        dsimp [cePow32]
        have hsqrt1 : 1 ≤ √|x 0| := Real.one_le_sqrt.2 (by linarith)
        nlinarith
      have h52 : 1 ≤ cePow52 (1 - x 0) := by
        dsimp [cePow52]
        have h1x : 1 ≤ |1 - x 0| := by
          rcases le_or_gt 0 (x 0) with h | h
          · rw [abs_of_nonneg h] at hx; rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_neg h] at hx; rw [abs_of_nonneg (by linarith)]; linarith
        have hsqrt2 : 1 ≤ √|1 - x 0| := Real.one_le_sqrt.2 h1x
        have hsq : 1 ≤ (1 - x 0) ^ 2 := by nlinarith [sq_abs (1 - x 0)]
        nlinarith
      exact EReal.coe_le_coe_iff.2 (by rw [hV_eq]; dsimp [cePot1D]; nlinarith)
  have hq₀_deriv : ∀ t : ℝ, deriv q₀ t = ceYDeriv t • e₀ := fun t ↦ by
    rw [hq₀_eq]; exact ((hasDerivAt_ceY t).smul_const e₀).deriv
  have hq₀_cd : ContDiff ℝ 2 q₀ := by
    have hY_cd : ContDiff ℝ 2 ceY :=
      (contDiff_id.pow 4).div (contDiff_const.add (contDiff_id.pow 4))
        fun t ↦ (ceY_den_pos t).ne'
    rw [hq₀_eq]; exact hY_cd.smul contDiff_const
  have hq₀_EL : ∀ t : ℝ, HasDerivAt (fun s ↦ momentumField ϕ (deriv q₀ s)) (gradient V (q₀ t)) t :=
    fun t ↦ by
      have heq_mom : (fun s ↦ momentumField ϕ (deriv q₀ s)) = fun s ↦ ceYDeriv s • e₀ :=
        funext fun s ↦ by rw [momentumField_def, one_smul, hq₀_deriv s]
      rw [heq_mom, hgrad_V (q₀ t), show q₀ t 0 = ceY t by rw [hq₀_eq]; simp [e₀],
        ← ceYSecond_eq_deriv_cePot1D t]
      exact (hasDerivAt_ceYDeriv t).smul_const e₀
  have hq₀_en : ∀ t : ℝ, energy ϕ V q₀ (deriv q₀) t = 0 := fun t ↦ by
    rw [energy_apply, energyDensity_def, hq₀_deriv t, nFunctionOfDensity_one, one_mul,
      norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs, show V (q₀ t) = cePot1D (ceY t) by
        rw [hV_eq, hq₀_eq]; simp [e₀]]
    linarith [half_sq_ceYDeriv_eq_cePot1D t]
  have hq₀_C : IsCConnection ϕ V 0 {0} {e₀} (0 : EReal) ⊤ q₀ := by
    refine ⟨EReal.coe_lt_top 0, ⟨1, fun t _ ↦ ?_⟩, hq₀_cd.contDiffOn.of_le (by norm_num),
      hq₀_cd.contDiffOn, fun t _ ↦ hq₀_EL t, fun t ht ↦ ⟨?_, by simpa using hq₀_en t⟩, ?_, ?_⟩
    · have hmem := ceY_mem_Ico t
      rw [hnorm_x, show q₀ t 0 = ceY t by rw [hq₀_eq]; simp [e₀], abs_of_nonneg hmem.1]
      exact hmem.2.le
    · rw [show V (q₀ t) = cePot1D (ceY t) by rw [hV_eq, hq₀_eq]; simp [e₀]]
      have ht_pos : 0 < t := EReal.coe_lt_coe_iff.1 (by simpa using _root_.id ht.1)
      have h0 : ceY t ≠ 0 := div_ne_zero (pow_ne_zero 4 ht_pos.ne') (ceY_den_pos t).ne'
      exact cePot1D_pos h0 (ceY_mem_Ico t).2.ne
    · rw [← EReal.coe_zero, rightAt_coe]
      simp_rw [Metric.infDist_singleton]
      have hcont : Continuous (fun t : ℝ ↦ dist (q₀ t) 0) :=
        hq₀_cd.continuous.dist continuous_const
      have h0 : dist (q₀ 0) 0 = 0 := by rw [hq₀_eq]; simp [ceY]
      simpa [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · rw [leftAt_top]
      have hy_lim : Tendsto ceY atTop (𝓝 1) := by
        have heq : ∀ᶠ t : ℝ in atTop, ceY t = 1 - 1 / (1 + t ^ 4) :=
          Eventually.of_forall fun t ↦ by dsimp [ceY]; field_simp [(ceY_den_pos t).ne']; ring
        have hinv : Tendsto (fun t : ℝ ↦ 1 / (1 + t ^ 4)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num)))
        have hsub : Tendsto (fun t : ℝ ↦ (1 : ℝ) - 1 / (1 + t ^ 4)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        exact hsub.congr' (heq.mono fun _ h ↦ h.symm)
      have hq_lim : Tendsto (fun t ↦ q₀ t - e₀) atTop (𝓝 0) := by
        simpa [hq₀_eq] using (hy_lim.smul_const e₀).sub_const e₀
      exact (tendsto_zero_iff_norm_tendsto_zero.1 hq_lim).congr fun t ↦ by
        simp [Metric.infDist_singleton, dist_eq_norm]
  let y2 : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else ceY t
  let y2' : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else ceYDeriv t
  let y2'' : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else ceYSecond t
  have hy2_deriv : ∀ t : ℝ, HasDerivAt y2 (y2' t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : y2 =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by simp [y2, hs.le]
      simpa [y2', ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hL : HasDerivWithinAt y2 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Iic 0) 0).congr
          (fun s (hs : s ≤ 0) ↦ by simp [y2, hs]) (by simp [y2])
      have hR : HasDerivWithinAt y2 0 (Ici 0) 0 := by
        have h0 : HasDerivWithinAt ceY (ceYDeriv 0) (Ici 0) 0 :=
          (hasDerivAt_ceY 0).hasDerivWithinAt
        rw [show ceYDeriv 0 = 0 by simp [ceYDeriv]] at h0
        refine h0.congr (fun s (hs : 0 ≤ s) ↦ ?_) (by simp [y2, ceY])
        rcases eq_or_lt_of_le hs with rfl | hpos
        · simp [y2, ceY]
        · simp [y2, not_le.2 hpos]
      simpa [y2'] using
        hasDerivWithinAt_univ.1 ((Iic_union_Ici (a := (0 : ℝ))) ▸ hL.union hR)
    · have hev : y2 =ᶠ[𝓝 t] ceY :=
        Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [y2, not_le.2 hs]
      simpa [y2', not_le.2 ht] using (hasDerivAt_ceY t).congr_of_eventuallyEq hev
  have hy2'_deriv : ∀ t : ℝ, HasDerivAt y2' (y2'' t) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : y2' =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by simp [y2', hs.le]
      simpa [y2'', ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hL : HasDerivWithinAt y2' 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Iic 0) 0).congr
          (fun s (hs : s ≤ 0) ↦ by simp [y2', hs]) (by simp [y2'])
      have hR : HasDerivWithinAt y2' 0 (Ici 0) 0 := by
        have h0 : HasDerivWithinAt ceYDeriv (ceYSecond 0) (Ici 0) 0 :=
          (hasDerivAt_ceYDeriv 0).hasDerivWithinAt
        rw [show ceYSecond 0 = 0 by simp [ceYSecond]] at h0
        refine h0.congr (fun s (hs : 0 ≤ s) ↦ ?_) (by simp [y2', ceYDeriv])
        rcases eq_or_lt_of_le hs with rfl | hpos
        · simp [y2', ceYDeriv]
        · simp [y2', not_le.2 hpos]
      simpa [y2''] using
        hasDerivWithinAt_univ.1 ((Iic_union_Ici (a := (0 : ℝ))) ▸ hL.union hR)
    · have hev : y2' =ᶠ[𝓝 t] ceYDeriv :=
        Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [y2', not_le.2 hs]
      simpa [y2'', not_le.2 ht] using (hasDerivAt_ceYDeriv t).congr_of_eventuallyEq hev
  have hy2''_cont : Continuous y2'' := by
    have hsec_cont : Continuous ceYSecond := by
      change Continuous (fun t : ℝ ↦
        (12 * t ^ 2 * (1 + t ^ 4) ^ 2 - 4 * t ^ 3 * (8 * t ^ 3 * (1 + t ^ 4))) /
          (1 + t ^ 4) ^ 4)
      exact (((continuous_const.mul (continuous_pow 2)).mul
        ((continuous_const.add (continuous_pow 4)).pow 2)).sub
        ((continuous_const.mul (continuous_pow 3)).mul
          ((continuous_const.mul (continuous_pow 3)).mul (continuous_const.add (continuous_pow 4))))
        ).div ((continuous_const.add (continuous_pow 4)).pow 4) fun t ↦
          pow_ne_zero 4 (ceY_den_pos t).ne'
    change Continuous (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else ceYSecond t)
    exact continuous_const.if_le hsec_cont continuous_id continuous_const fun t ht ↦ by
      simp [ht, ceYSecond]
  have hy2_cd2 : ContDiff ℝ 2 y2 := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hy2_deriv t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiff_one_iff_deriv]
    have hd_eq : deriv y2 = y2' := funext fun t ↦ (hy2_deriv t).deriv
    rw [hd_eq]
    refine ⟨fun t ↦ (hy2'_deriv t).differentiableAt, ?_⟩
    rwa [show deriv y2' = y2'' from funext fun t ↦ (hy2'_deriv t).deriv]
  let q₁ : ℝ → EuclideanSpace ℝ (Fin 1) := entireConnectingOrbit (0 : EReal) ⊤ q₀
  let q₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ y2 t • e₀
  have hq₁_eq : q₁ = q₀ := funext fun t ↦ by
    dsimp [q₁]; rw [← EReal.coe_zero, entireConnectingOrbit_coe_top, reflectLeft_def]
    split_ifs with ht
    · have h4 : (2 * (0 : ℝ) - t) ^ 4 = t ^ 4 := by ring
      rw [hq₀_eq]; dsimp [ceY]; rw [h4]
    · rfl
  have hq₂_cd2 : ContDiff ℝ 2 q₂ := hy2_cd2.smul contDiff_const
  have hq₂_deriv : ∀ t : ℝ, deriv q₂ t = y2' t • e₀ := fun t ↦
    ((hy2_deriv t).smul_const e₀).deriv
  have hq₂_EL_pt : ∀ t : ℝ,
      HasDerivAt (fun s ↦ momentumField ϕ (deriv q₂ s)) (gradient V (q₂ t)) t := fun t ↦ by
    have heq_mom : (fun s ↦ momentumField ϕ (deriv q₂ s)) = fun s ↦ y2' s • e₀ :=
      funext fun s ↦ by rw [momentumField_def, one_smul, hq₂_deriv s]
    rw [heq_mom, hgrad_V (q₂ t)]
    rcases le_or_gt t 0 with ht | ht
    · have h0 : q₂ t 0 = 0 := by simp [q₂, y2, ht]
      rw [h0, hasDerivAt_cePot1D_zero.deriv]
      simpa [y2'', ht] using (hy2'_deriv t).smul_const e₀
    · have hy_eq : q₂ t 0 = ceY t := by simp [q₂, y2, not_le.2 ht, e₀]
      rw [hy_eq, ← ceYSecond_eq_deriv_cePot1D t,
        show ceYSecond t = y2'' t by simp [y2'', not_le.2 ht]]
      exact (hy2'_deriv t).smul_const e₀
  have hq₂_EL : IsWeakEulerLagrangeOn ϕ V ⊤ q₂ (deriv q₂) :=
    IsWeakEulerLagrangeOn.of_classical
      (hϕ.continuous_momentumField.comp (hq₂_cd2.continuous_deriv (by norm_num))).continuousOn
      ((continuous_gradient_of_contDiff hV_cd).comp hq₂_cd2.continuous).continuousOn
      fun t _ ↦ hq₂_EL_pt t
  have hq₂_en : ∀ t : ℝ, energy ϕ V q₂ (deriv q₂) t = 0 := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [energy_apply, hq₂_deriv t, show y2' t = 0 by simp [y2', ht], zero_smul, norm_zero,
        energyDensity_zero, show q₂ t = 0 by simp [q₂, y2, ht],
        show V 0 = 0 by rw [hV_eq]; simp [cePot1D, cePow32], sub_zero]
    · have hev : q₂ =ᶠ[𝓝 t] q₀ :=
        Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
          rw [hq₀_eq]; simp [q₂, y2, not_le.2 hs]
      rw [energy_apply, hev.deriv_eq, hev.eq_of_nhds]
      simpa [energy_apply] using hq₀_en t
  have hq₁_EL : IsWeakEulerLagrangeOn ϕ V ⊤ q₁ (deriv q₁) := by
    rw [hq₁_eq]
    exact IsWeakEulerLagrangeOn.of_classical
      (hϕ.continuous_momentumField.comp (hq₀_cd.continuous_deriv (by norm_num))).continuousOn
      ((continuous_gradient_of_contDiff hV_cd).comp hq₀_cd.continuous).continuousOn
      fun t _ ↦ hq₀_EL t
  have hq₁_en : ∀ t : ℝ, energy ϕ V q₁ (deriv q₁) t = 0 := fun t ↦ by
    rw [hq₁_eq]; exact hq₀_en t
  let W : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, √(2 * cePot1D s)
  have hW_int : Continuous (fun s : ℝ ↦ √(2 * cePot1D s)) :=
    Real.continuous_sqrt.comp (continuous_const.mul contDiff_cePot1D.continuous)
  have hW_deriv : ∀ u : ℝ, HasDerivAt W (√(2 * cePot1D u)) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hW_int.intervalIntegrable 0 u)
      (hW_int.stronglyMeasurableAtFilter _ _) hW_int.continuousAt
  have hW_cd : ContDiff ℝ 1 W := contDiff_one_iff_deriv.2 ⟨fun u ↦ (hW_deriv u).differentiableAt,
    by simpa only [show deriv W = fun u ↦ √(2 * cePot1D u) from
      funext fun u ↦ (hW_deriv u).deriv] using hW_int⟩
  have hW_mono : Monotone W := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hW_deriv u).differentiableAt) fun u ↦ ?_
    rw [(hW_deriv u).deriv]; exact Real.sqrt_nonneg _
  have hW1_nn : 0 ≤ W 1 := (show W 0 = 0 by simp [W]) ▸ hW_mono zero_le_one
  let ΦW : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ W (x 0)
  have hΦW_cd : ContDiff ℝ 1 ΦW :=
    hW_cd.comp (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hΦW_fderiv : ∀ x ξ : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ ΦW x ξ = √(2 * cePot1D (x 0)) * ξ 0 := fun x ξ ↦ by
    have hf := (hW_deriv (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have heq :
        (W ∘ ⇑(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) = ΦW := rfl
    rw [heq] at hf
    rw [hf.fderiv]; simp
  have hq₂_adm : q₂ ∈ admissibleSet ϕ V 0 {0} {e₀} := admissibleSet_tendsto
    ⟨isW1PhiCurve_of_contDiff_one hϕ.isNFunction (hq₂_cd2.of_le (by norm_num)),
      fun t ↦ by rw [hV_eq]; exact cePot1D_nonneg _⟩
    (tendsto_const_nhds.congr' <| Eventually.mono (Iic_mem_atBot 0) fun t (ht : t ≤ 0) ↦ by
      simp [q₂, y2, ht])
    (by
      have heq : q₂ =ᶠ[atTop] q₀ :=
        (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
          rw [hq₀_eq]; simp [q₂, y2, not_le.2 ht]
      have hlim : Tendsto (fun t ↦ Metric.infDist (q₀ t) {e₀}) atTop (𝓝 0) := by
        simpa [leftAt_top] using hq₀_C.tendsto_infDist_leftAt
      exact hlim.congr' (heq.mono fun t ht ↦ by dsimp only; rw [ht]))
  have hIoi_val : actionOn ϕ V 0 (Ioi 0) q₀ = ENNReal.ofReal (W 1) := by
    have hY_lim : Tendsto (fun k : ℕ ↦ ceY (k : ℝ)) atTop (𝓝 1) := by
      have heq : ∀ k : ℕ, ceY (k : ℝ) = 1 - 1 / (1 + (k : ℝ) ^ 4) := fun k ↦ by
        dsimp [ceY]; field_simp [(ceY_den_pos (k : ℝ)).ne']; ring
      simp_rw [heq]
      have hinv : Tendsto (fun k : ℝ ↦ 1 / (1 + k ^ 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num)))
      have hinv_nat : Tendsto (fun k : ℕ ↦ 1 / (1 + (k : ℝ) ^ 4)) atTop (𝓝 0) :=
        hinv.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_nat
    have hid : ∀ k : ℕ, ∫ t in (0 : ℝ)..(k : ℝ),
        (nFunctionOfDensity ϕ ‖deriv q₀ t‖ + V (q₀ t)) = W (ceY k) := fun k ↦ by
      have hsub : ∀ t ∈ uIcc (0 : ℝ) k,
          nFunctionOfDensity ϕ ‖deriv q₀ t‖ + V (q₀ t) = √(2 * cePot1D (ceY t)) * ceYDeriv t :=
        fun t ht ↦ by
          rw [uIcc_of_le (Nat.cast_nonneg k)] at ht
          have ht0 : 0 ≤ t := ht.1
          have hyd_nn : 0 ≤ ceYDeriv t :=
            div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht0 3)) (by positivity)
          rw [hq₀_deriv t, nFunctionOfDensity_one, norm_smul, he₀, mul_one, Real.norm_eq_abs,
            sq_abs, show V (q₀ t) = cePot1D (ceY t) by rw [hV_eq, hq₀_eq]; simp [e₀],
            ← half_sq_ceYDeriv_eq_cePot1D t, show 2 * ((1 / 2 : ℝ) * (ceYDeriv t) ^ 2) =
              (ceYDeriv t) ^ 2 by ring, Real.sqrt_sq hyd_nn]
          ring
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) k,
          HasDerivAt (fun s ↦ W (ceY s)) (√(2 * cePot1D (ceY t)) * ceYDeriv t) t := fun t _ ↦
        (hW_deriv (ceY t)).comp t (hasDerivAt_ceY t)
      have hcont : Continuous (fun t : ℝ ↦ √(2 * cePot1D (ceY t)) * ceYDeriv t) := by
        refine (hW_int.comp (continuous_iff_continuousAt.2 fun s ↦
          (hasDerivAt_ceY s).continuousAt)).mul ?_
        exact (continuous_const.mul (continuous_pow 3)).div
          ((continuous_const.add (continuous_pow 4)).pow 2) fun t ↦
            pow_ne_zero 2 (ceY_den_pos t).ne'
      rw [intervalIntegral.integral_congr hsub,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 k)]
      simp [ceY, W]
    have hlim_k : Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..(k : ℝ),
        (nFunctionOfDensity ϕ ‖deriv q₀ t‖ + V (q₀ t))) atTop (𝓝 (W 1)) := by
      simp_rw [hid]
      exact (hW_cd.continuous.continuousAt (x := 1)).tendsto.comp hY_lim
    let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q₀ t‖ + V (q₀ t))
    have hf_meas : Measurable f := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      have hd_cont : Continuous (fun t : ℝ ↦ ‖deriv q₀ t‖) :=
        continuous_norm.comp (hq₀_cd.continuous_deriv (by norm_num))
      exact ((hϕ.isNFunction.continuous.comp hd_cont).add
        (hV_cd.continuous.comp hq₀_cd.continuous)).measurable
    have hf_iSup : (∫⁻ t in Ioi (0 : ℝ), f t) = ⨆ k : ℕ, ∫⁻ t in Ioc (0 : ℝ) (k : ℝ), f t := by
      rw [← lintegral_indicator measurableSet_Ioi]
      have h_eq : Set.indicator (Ioi (0 : ℝ)) f =
          ⨆ k : ℕ, Set.indicator (Ioc (0 : ℝ) (k : ℝ)) f := by
        ext t; rw [iSup_apply]
        by_cases ht : 0 < t
        · obtain ⟨k, hk⟩ := exists_nat_ge t
          refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
          · rw [Set.indicator_of_mem (mem_Ioi.2 ht)]
            exact le_iSup_of_le k (le_of_eq (Set.indicator_of_mem (Set.mem_Ioc.2 ⟨ht, hk⟩) f).symm)
          · by_cases htm : t ≤ (m : ℝ)
            · rw [Set.indicator_of_mem (mem_Ioi.2 ht),
                Set.indicator_of_mem (Set.mem_Ioc.2 ⟨ht, htm⟩)]
            · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioc (0 : ℝ) (m : ℝ) ↦ htm hm.2)]
              exact bot_le
        · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
          simp [Set.indicator_of_notMem (fun hm : t ∈ Ioc (0 : ℝ) _ ↦ ht hm.1)]
      have hmono : Monotone fun k : ℕ ↦ fun t : ℝ ↦ Set.indicator (Ioc (0 : ℝ) (k : ℝ)) f t :=
        fun i j hij t ↦ by
          dsimp only
          by_cases ht : 0 < t
          · by_cases hti : t ≤ (i : ℝ)
            · have htj : t ≤ (j : ℝ) := hti.trans (Nat.cast_le.2 hij)
              rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨ht, hti⟩),
                Set.indicator_of_mem (Set.mem_Ioc.2 ⟨ht, htj⟩)]
            · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioc (0 : ℝ) (i : ℝ) ↦ hti hm.2)]
              exact bot_le
          · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioc (0 : ℝ) (i : ℝ) ↦ ht hm.1)]
            exact bot_le
      rw [h_eq]; simp_rw [iSup_apply]
      rw [lintegral_iSup (fun k ↦ hf_meas.indicator measurableSet_Ioc) hmono]
      simp_rw [lintegral_indicator measurableSet_Ioc]
    have hact_k : ∀ k : ℕ, (∫⁻ t in Ioc (0 : ℝ) (k : ℝ), f t) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..(k : ℝ), (nFunctionOfDensity ϕ ‖deriv q₀ t‖ + V (q₀ t))) :=
      fun k ↦ by
        have hint : Continuous (fun t ↦ nFunctionOfDensity ϕ ‖deriv q₀ t‖ + V (q₀ t)) :=
          (hϕ.isNFunction.continuous.comp (continuous_norm.comp
            (hq₀_cd.continuous_deriv (by norm_num)))).add (hV_cd.continuous.comp hq₀_cd.continuous)
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg k),
          ofReal_integral_eq_lintegral_ofReal (hint.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun t ↦ add_nonneg (hϕ.isNFunction.nonneg _) (by
              rw [hV_eq]; exact cePot1D_nonneg _))]
    have hLHS : actionOn ϕ V 0 (Ioi 0) q₀ = ∫⁻ t in Ioi (0 : ℝ), f t := by
      simp [actionOn_def, f]
    rw [hLHS, hf_iSup]
    simp_rw [hact_k]
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · rw [ENNReal.ofReal_le_ofReal_iff hW1_nn, hid k]
      exact hW_mono (ceY_mem_Ico (k : ℝ)).2.le
    · exact le_of_tendsto (ENNReal.continuous_ofReal.tendsto (W 1) |>.comp hlim_k)
        (Eventually.of_forall fun k ↦ le_iSup (fun m : ℕ ↦
          ENNReal.ofReal (∫ t in (0 : ℝ)..(m : ℝ),
            (nFunctionOfDensity ϕ ‖deriv q₀ t‖ + V (q₀ t)))) k)
  have hq₂_act : actionFun ϕ V 0 q₂ = ENNReal.ofReal (W 1) := by
    have hIio0 : actionOn ϕ V 0 (Iio 0) q₂ = 0 := by
      rw [actionOn_def, ← lintegral_zero (μ := volume.restrict (Iio (0 : ℝ)))]
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Iio).mono fun t (ht : t < 0) ↦ ?_)
      have hev : q₂ =ᶠ[𝓝 t] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) :=
        Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by simp [q₂, y2, hs.le]
      dsimp only
      rw [hev.deriv_eq, deriv_const', norm_zero, nFunctionOfDensity_one, hev.eq_of_nhds,
        show V 0 = 0 by rw [hV_eq]; simp [cePot1D, cePow32]]
      norm_num
    have hsplit : actionFun ϕ V 0 q₂ = actionOn ϕ V 0 (Iio 0) q₂ + actionOn ϕ V 0 (Ioi 0) q₂ := by
      have hu : Iio (0 : ℝ) ∪ Ioi 0 =ᵐ[volume] univ := by
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht; simp [ht]
      rw [← actionOn_univ, ← actionOn_congr_set hu, actionOn_union_of_disjoint
        (Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1 h2) measurableSet_Ioi]
    have hIoi_eq : actionOn ϕ V 0 (Ioi 0) q₂ = actionOn ϕ V 0 (Ioi 0) q₀ :=
      actionOn_congr_on_ae measurableSet_Ioi (fun t (ht : 0 < t) ↦ by
        rw [hq₀_eq]; simp [q₂, y2, not_le.2 ht])
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
          rw [hq₂_deriv t, hq₀_deriv t]; simp [y2', not_le.2 ht])
    rw [hsplit, hIio0, hIoi_eq, zero_add, hIoi_val]
  have hlower : ENNReal.ofReal (W 1) ≤ minAction ϕ V 0 {0} {e₀} := by
    rw [minAction_def]
    refine le_iInf₂ fun p hp_mem ↦ ?_
    by_cases hfin : actionFun ϕ V 0 p < ⊤
    · have hle_ab : ∀ {a b : ℝ}, a ≤ b →
          ENNReal.ofReal (W (p b 0) - W (p a 0)) ≤ actionFun ϕ V 0 p := fun {a b} hab ↦ by
        have hfin_Ioc : actionOn ϕ V 0 (Ioc a b) p < ⊤ :=
          (actionOn_le_actionFun (Ioc a b) p).trans_lt hfin
        have hact_Ioc := actionOn_eq_ofReal_integral hϕ.isNFunction hV_cd.continuous
          measurableSet_Ioc hp_mem.1.1 (fun t _ ↦ hp_mem.1.2 t) hfin_Ioc
        rw [← intervalIntegral.integral_of_le hab] at hact_Ioc
        have hR_int : IntervalIntegrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv p t‖ + (V (p t) - 0))
            volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
          ((integrableOn_nFunction_deriv_of_actionOn_lt_top hϕ.isNFunction measurableSet_Ioc
            hp_mem.1.1 (fun t _ ↦ hp_mem.1.2 t) hfin_Ioc).add
            (integrableOn_sub_of_actionOn_lt_top hϕ.isNFunction hV_cd.continuous measurableSet_Ioc
              hp_mem.1.1 (fun t _ ↦ hp_mem.1.2 t) hfin_Ioc))
        have hL_eq := (hp_mem.1.1.absolutelyContinuousOnInterval hab).integral_fderiv_apply_eq_sub
          (hp_mem.1.1.ae_hasDerivAt.mono fun _ ht _ ↦ ht) hΦW_cd
        have hpt_le : ∀ t : ℝ, |fderiv ℝ ΦW (p t) (deriv p t)| ≤
            nFunctionOfDensity ϕ ‖deriv p t‖ + (V (p t) - 0) := fun t ↦ by
          rw [hΦW_fderiv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), nFunctionOfDensity_one,
            sub_zero, show V (p t) = cePot1D (p t 0) by rw [hV_eq], hnorm_x (deriv p t), sq_abs]
          have hsq : (√(2 * cePot1D (p t 0))) ^ 2 = 2 * cePot1D (p t 0) :=
            Real.sq_sqrt (by linarith [cePot1D_nonneg (p t 0)])
          nlinarith [sq_nonneg (√(2 * cePot1D (p t 0)) - |deriv p t 0|), sq_abs (deriv p t 0)]
        have hL_meas : AEStronglyMeasurable (fun t ↦ fderiv ℝ ΦW (p t) (deriv p t))
            (volume.restrict (Ioc a b)) := by
          simp_rw [hΦW_fderiv]
          have h1 : Continuous (fun t ↦ √(2 * cePot1D (p t 0))) :=
            hW_int.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp hp_mem.1.1.continuous)
          have h2 : AEStronglyMeasurable (fun t ↦ deriv p t 0) (volume.restrict (Ioc a b)) :=
            ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_aestronglyMeasurable
              hp_mem.1.1.aestronglyMeasurable_deriv).restrict
          exact h1.aestronglyMeasurable.restrict.mul h2
        have hL_int : IntervalIntegrable (fun t ↦ fderiv ℝ ΦW (p t) (deriv p t)) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 <|
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hR_int).mono' hL_meas
              (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hpt_le t)
        have hint_le : ΦW (p b) - ΦW (p a) ≤
            ∫ t in a..b, (nFunctionOfDensity ϕ ‖deriv p t‖ + (V (p t) - 0)) := by
          rw [← hL_eq]
          exact intervalIntegral.integral_mono_on hab hL_int hR_int fun t _ ↦
            (le_abs_self _).trans (hpt_le t)
        exact ((ENNReal.ofReal_le_ofReal hint_le).trans_eq hact_Ioc.symm).trans
          (actionOn_le_actionFun (Ioc a b) p)
      obtain ⟨hfreqM, hfreqP⟩ := (mem_admissibleSet_iff_frequently.1 hp_mem).2
      have hex_a : ∀ n : ℕ, ∃ a ≤ (0 : ℝ), dist (p a) 0 < 1 / ((n : ℝ) + 1) := fun n ↦ by
        simpa [Metric.infDist_singleton] using
          frequently_atBot.1 (hfreqM (1 / ((n : ℝ) + 1)) (by positivity)) 0
      have hex_b : ∀ n : ℕ, ∃ b ≥ (0 : ℝ), dist (p b) e₀ < 1 / ((n : ℝ) + 1) := fun n ↦ by
        simpa [Metric.infDist_singleton] using
          frequently_atTop.1 (hfreqP (1 / ((n : ℝ) + 1)) (by positivity)) 0
      choose a ha0 ha_dist using hex_a
      choose b hb0 hb_dist using hex_b
      have hpa_lim : Tendsto (fun n : ℕ ↦ p (a n) 0) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, ← hnorm_x (p (a n)), ← dist_zero_right (p (a n))]
        refine (ha_dist n).trans_le ((one_div_le_one_div_of_le (by positivity) ?_).trans hN.le)
        exact_mod_cast Nat.succ_le_succ hn
      have hpb_lim : Tendsto (fun n : ℕ ↦ p (b n) 0) atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, show |p (b n) 0 - 1| = dist (p (b n)) e₀ by
          rw [dist_eq_norm, hnorm_x (p (b n) - e₀)]; simp [e₀]]
        refine (hb_dist n).trans_le ((one_div_le_one_div_of_le (by positivity) ?_).trans hN.le)
        exact_mod_cast Nat.succ_le_succ hn
      have hW_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (W (p (b n) 0) - W (p (a n) 0))) atTop
          (𝓝 (ENNReal.ofReal (W 1))) := by
        have hw : Tendsto (fun n : ℕ ↦ W (p (b n) 0) - W (p (a n) 0)) atTop (𝓝 (W 1 - W 0)) :=
          (hW_cd.continuous.tendsto 1 |>.comp hpb_lim).sub
            (hW_cd.continuous.tendsto 0 |>.comp hpa_lim)
        rw [show W 1 - W 0 = W 1 by simp [W]] at hw
        exact ENNReal.continuous_ofReal.tendsto (W 1) |>.comp hw
      exact le_of_tendsto hW_lim (Eventually.of_forall fun n ↦ hle_ab ((ha0 n).trans (hb0 n)))
    · have htop : actionFun ϕ V 0 p = ⊤ := eq_top_iff.2 (not_lt.1 hfin)
      rw [htop]; exact le_top
  have hmin_conn : IsMinimalCConnection ϕ V 0 {0} {e₀} (0 : EReal) ⊤ q₀ := by
    refine ⟨hq₀_C, le_antisymm ?_ ?_⟩
    · rw [← EReal.coe_zero, openInterval_coe_top, hIoi_val]
      exact hlower
    · rw [← EReal.coe_zero, openInterval_coe_top, hIoi_val, ← hq₂_act, minAction_def]
      exact iInf₂_le q₂ hq₂_adm
  have hq₁_agree : ∀ t ∈ closedInterval (0 : EReal) ⊤, q₁ t = q₀ t := fun t _ ↦ by
    rw [hq₁_eq]
  have hq₂_agree : ∀ t ∈ closedInterval (0 : EReal) ⊤, q₂ t = q₀ t := fun t ht ↦ by
    rw [← EReal.coe_zero, closedInterval_coe_top] at ht
    have ht0 : 0 ≤ t := ht
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · simp [q₂, hq₀_eq, y2, ceY]
    · simp [q₂, hq₀_eq, y2, not_le.2 hpos]
  have hq_0 : q₁ 0 = q₂ 0 := by simp [hq₁_eq, hq₀_eq, q₂, ceY, y2]
  have hd_0 : deriv q₁ 0 = deriv q₂ 0 := by
    rw [hq₁_eq, hq₀_deriv 0, hq₂_deriv 0]
    simp [ceYDeriv, y2']
  have hne_neg1 : q₁ (-1) ≠ q₂ (-1) := fun heq ↦ by
    rw [hq₁_eq] at heq
    have h1 : q₀ (-1) = (1 / 2 : ℝ) • e₀ := by
      rw [hq₀_eq]; dsimp [ceY]; norm_num
    have h2 : q₂ (-1) = 0 := by simp [q₂, y2, show (-1 : ℝ) ≤ 0 by norm_num]
    rw [h1, h2] at heq
    have hn := congrArg norm heq
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀, mul_one,
      norm_zero] at hn
    norm_num at hn
  have hnot_lip : ¬ LocallyLipschitz (gradient V) := fun hV_lip ↦
    hne_neg1 <| congrFun (eq_of_isWeakEulerLagrangeOn_top_of_eq hϕ hcd0 hϕ0 hV_cd hV_lip
      (hq₁_eq ▸ hq₀_cd.of_le (by norm_num)) hq₁_EL (hq₂_cd2.of_le (by norm_num)) hq₂_EL
      hq_0 hd_0) (-1)
  exact ⟨hϕ, hcd0, hϕ0, hV_cd, hdw, hmin_conn, q₁, q₂, hq₁_eq ▸ hq₀_cd, hq₂_cd2, hq₁_EL, hq₂_EL,
    hq₁_en, hq₂_en, hq₁_agree, hq₂_agree, hq_0, hd_0, hne_neg1, hnot_lip⟩

end Witnesses

end Papers.arxiv_2606_22031
