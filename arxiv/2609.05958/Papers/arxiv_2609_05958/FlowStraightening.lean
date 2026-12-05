/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Cylinder Flow Straightening and Outgoing Exit Defect

Formalization of the flow-straightening coordinate construction and outgoing scalar exit defect of
Section 4.2 of Zeyu Zeng, *Single Lie Brackets on Closed Manifolds* (`arXiv:2609.05958`,
`main.tex`, lines 590–684).

Given a smooth vector field `V` on `ℝ × EuclideanSpace ℝ (Fin m)` satisfying `(V q).1 ≥ 1 / 2`
everywhere and `V = (1, 0)` outside a compact set (as well as on bottom, top, and lateral exterior
regions of the auxiliary cylinder `[0, L] × ℝ^m`), its global flow `Φ` defines a global smooth
diffeomorphism `Θ(r, u) = Φ r (0, u)` pushing `∂_r` forward to `V`, together with a smooth top
hitting time `T(u) ∈ (0, 2 L]`, a smooth transverse exit map `H₀(u)`, and the outgoing scalar
discrepancy `c(u) = g(H₀(u)) - g(u) + ε * (L - T(u))`.

## Main declarations

* `VectorField.graphExitDefect`, `VectorField.graphExitDefect_def`,
  `VectorField.graphExitDefect_apply`: outgoing scalar discrepancy
  `c(u) = g(H₀(u)) - g(u) + ε * (L - T(u))` along the variable exit graph.
* `VectorField.exists_flowStraighteningDiffeomorph`: existence of the global flow-straightening
  diffeomorphism `Θ`, smooth top hitting time `T`, and smooth transverse exit map `H₀`, together
  with their explicit formulas on the bottom, lateral, and top collars.

## Source correspondence

* Section 4.2, straightening flow `Θ`, hitting time `T`, and transverse exit map `H₀`
  (`main.tex`, lines 590–664):
  `VectorField.exists_flowStraighteningDiffeomorph`.
* Section 4.2, Equation (4.3) (`\label{eq:defect}`, lines 680–682):
  `VectorField.graphExitDefect`, `VectorField.graphExitDefect_def`,
  `VectorField.graphExitDefect_apply`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold NNReal

namespace Papers.arxiv_2609_05958

open _root_.AddCircle _root_.Manifold _root_.VectorField

namespace VectorField

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Outgoing scalar discrepancy at the variable exit graph -/

/-- Outgoing scalar discrepancy `c(u) = g(H₀(u)) - g(u) + ε * (L - T(u))` along the variable exit
graph of a straightened cylinder flow, where `g` is the graph profile, `L` is the auxiliary
cylinder height, `ε` is the normal orientation sign, `T` is the top hitting time, and `H₀` is the
transverse exit map. -/
def graphExitDefect {E : Type*} (ε L : ℝ) (g T : E → ℝ) (H₀ : E → E) (u : E) : ℝ :=
  g (H₀ u) - g u + ε * (L - T u)

/-- Function-level unfolding of `VectorField.graphExitDefect`. -/
theorem graphExitDefect_def {E : Type*} (ε L : ℝ) (g T : E → ℝ) (H₀ : E → E) :
    graphExitDefect ε L g T H₀ = fun u ↦ g (H₀ u) - g u + ε * (L - T u) := by
  unfold graphExitDefect
  rfl

@[simp, grind =]
theorem graphExitDefect_apply {E : Type*} (ε L : ℝ) (g T : E → ℝ) (H₀ : E → E) (u : E) :
    graphExitDefect ε L g T H₀ u = g (H₀ u) - g u + ε * (L - T u) := by
  rw [graphExitDefect_def]

/-! ### Global flow completeness, hitting times, and straightening diffeomorphism -/

private theorem exists_complete_flow_hitting_time {m : ℕ}
    {V : ℝ × Euc m → ℝ × Euc m} (hV : ContDiff ℝ ∞ V)
    {K_V : Set (ℝ × Euc m)} (hK_V : IsCompact K_V)
    (hV_off : ∀ q ∉ K_V, V q = (1, 0))
    (hV_pos : ∀ q : ℝ × Euc m, 1 / 2 ≤ (V q).1) :
    ∃ (hV_cmd1 : ContMDiff 𝓘(ℝ, ℝ × Euc m) (𝓘(ℝ, ℝ × Euc m)).tangent 1
        (fun q ↦ (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, ℝ × Euc m) (ℝ × Euc m))))
      (hV_comp : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, ℝ × Euc m)) V)
      (t_hit : ℝ → (ℝ × Euc m) → ℝ),
      let Φ := TauCeti.globalFlow (I := 𝓘(ℝ, ℝ × Euc m)) V hV_cmd1 hV_comp
      ContDiff ℝ ∞ (fun p : ℝ × (ℝ × Euc m) ↦ Φ p.1 p.2) ∧
      (∀ q : ℝ × Euc m, ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s q) (V (Φ t q)) t) ∧
      (∀ q : ℝ × Euc m, StrictMono (fun s ↦ (Φ s q).1)) ∧
      (∀ q : ℝ × Euc m, ∀ t ≥ 0, q.1 + t / 2 ≤ (Φ t q).1) ∧
      (∀ c : ℝ, ContDiff ℝ ∞ (t_hit c)) ∧
      (∀ (c : ℝ) (q : ℝ × Euc m), (Φ (t_hit c q) q).1 = c) ∧
      (∀ (c : ℝ) (q : ℝ × Euc m) (t : ℝ), (Φ t q).1 = c ↔ t = t_hit c q) := by
  have hfd_zero : ∀ q ∉ K_V, fderiv ℝ V q = 0 := fun q hq ↦ by
    have hev : V =ᶠ[𝓝 q] fun _ ↦ ((1 : ℝ), (0 : Euc m)) :=
      eventually_of_mem (hK_V.isClosed.isOpen_compl.mem_nhds hq) fun x hx ↦ hV_off x hx
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hfd_cont : Continuous (fun q ↦ ‖fderiv ℝ V q‖) :=
    (hV.fderiv_right (m := ∞) (by simp)).continuous.norm
  have hfd_supp : HasCompactSupport (fun q ↦ ‖fderiv ℝ V q‖) :=
    HasCompactSupport.of_support_subset_isCompact hK_V fun q hq ↦ by
      by_contra hnot; exact hq (by simp [hfd_zero q hnot])
  obtain ⟨M₀, hM₀⟩ := hfd_cont.bounded_above_of_compact_support hfd_supp
  let K_lip : ℝ≥0 := Real.toNNReal (max M₀ 0)
  have hV_lip : LipschitzWith K_lip V :=
    lipschitzWith_of_nnNorm_fderiv_le (hV.differentiable (by simp)) fun q ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
      exact (le_trans (le_abs_self _) (by simpa using hM₀ q)).trans (le_max_left _ _)
  have hV_cmd : ContMDiff 𝓘(ℝ, ℝ × Euc m) (𝓘(ℝ, ℝ × Euc m)).tangent ∞
      (fun q ↦ (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, ℝ × Euc m) (ℝ × Euc m))) :=
    (contMDiff_vectorSpace_iff_contDiff (V := V)).2 hV
  have hV_cmd1 := hV_cmd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hsol_ic : ∀ q : ℝ × Euc m,
      IsMIntegralCurve (I := 𝓘(ℝ, ℝ × Euc m)) (ODE.globalSolution V hV_lip q) V :=
    fun q t ↦ (ODE.hasDerivAt_globalSolution V hV_lip q t).hasFDerivAt.hasMFDerivAt
  have hV_comp : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, ℝ × Euc m)) V :=
    TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun q ↦
      ⟨ODE.globalSolution V hV_lip q, ODE.globalSolution_zero V hV_lip q, hsol_ic q⟩
  let Φ := TauCeti.globalFlow (I := 𝓘(ℝ, ℝ × Euc m)) V hV_cmd1 hV_comp
  have hΦ_eq_sol : ∀ t : ℝ, ∀ q : ℝ × Euc m, Φ t q = ODE.globalSolution V hV_lip q t := by
    intro t q
    have h := TauCeti.globalFlow_eq_of_isMIntegralCurve hV_cmd1 hV_comp (hsol_ic q) t
    rwa [ODE.globalSolution_zero] at h
  have hΦ_cd_swap : ContDiff ℝ ∞ (fun p : (ℝ × Euc m) × ℝ ↦ Φ p.2 p.1) :=
    ((TauCeti.contMDiff_globalFlow_uncurry hV_comp (n := ⊤) (by simp) hV_cmd).comp
      (contDiff_snd.contMDiff.prodMk contDiff_fst.contMDiff)).contDiff
  have hΦ_deriv : ∀ q : ℝ × Euc m, ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s q) (V (Φ t q)) t := by
    intro q t
    rw [show (fun s ↦ Φ s q) = ODE.globalSolution V hV_lip q from funext fun s ↦ hΦ_eq_sol s q,
      hΦ_eq_sol t q]
    exact ODE.hasDerivAt_globalSolution V hV_lip q t
  have hΦ_fst_deriv : ∀ q : ℝ × Euc m, ∀ t : ℝ, HasDerivAt (fun s ↦ (Φ s q).1) (V (Φ t q)).1 t :=
    fun q t ↦ (hΦ_deriv q t).fst
  have hΦ_strictMono : ∀ q : ℝ × Euc m, StrictMono (fun s ↦ (Φ s q).1) := fun q ↦
    strictMono_of_deriv_pos fun t ↦ by rw [(hΦ_fst_deriv q t).deriv]; linarith [hV_pos (Φ t q)]
  have hΦ_growth : ∀ q : ℝ × Euc m,
      (∀ t ≥ 0, q.1 + t / 2 ≤ (Φ t q).1) ∧ (∀ t ≤ 0, (Φ t q).1 ≤ q.1 + t / 2) := by
    intro q
    let d_fn : ℝ → ℝ := fun s ↦ (Φ s q).1 - (q.1 + s / 2)
    have hd_fn : ∀ s : ℝ, HasDerivAt d_fn ((V (Φ s q)).1 - 1 / 2) s := fun s ↦
      (hΦ_fst_deriv q s).sub (by simpa using ((hasDerivAt_id s).div_const 2).const_add q.1)
    have hd_mono : Monotone d_fn := monotone_of_deriv_nonneg
      (fun s ↦ (hd_fn s).differentiableAt) fun s ↦ by
        rw [(hd_fn s).deriv]; linarith [hV_pos (Φ s q)]
    have hd0 : d_fn 0 = 0 := by simp [d_fn, Flow.map_zero_apply]
    exact ⟨fun t ht ↦ by have h := hd_mono ht; rw [hd0] at h; dsimp [d_fn] at h; linarith,
      fun t ht ↦ by have h := hd_mono ht; rw [hd0] at h; dsimp [d_fn] at h; linarith⟩
  have hexists_hit : ∀ (c : ℝ) (q : ℝ × Euc m), ∃ t : ℝ, (Φ t q).1 = c := fun c q ↦ by
    let t_lo : ℝ := -2 * |c - q.1|
    let t_hi : ℝ := 2 * |c - q.1|
    have ht_lo : t_lo ≤ 0 := by dsimp [t_lo]; linarith [abs_nonneg (c - q.1)]
    have ht_hi : 0 ≤ t_hi := by dsimp [t_hi]; positivity
    have hlo : (Φ t_lo q).1 ≤ c := by
      have h := (hΦ_growth q).2 t_lo ht_lo
      have habs : q.1 - c ≤ |c - q.1| := by rw [abs_sub_comm]; exact le_abs_self _
      dsimp [t_lo] at h; linarith
    have hhi : c ≤ (Φ t_hi q).1 := by
      have h := (hΦ_growth q).1 t_hi ht_hi
      dsimp [t_hi] at h; linarith [le_abs_self (c - q.1)]
    obtain ⟨t, -, ht_eq⟩ := intermediate_value_Icc (ht_lo.trans ht_hi)
      (Differentiable.continuous fun s ↦ (hΦ_fst_deriv q s).differentiableAt).continuousOn
      ⟨hlo, hhi⟩
    exact ⟨t, ht_eq⟩
  let t_hit : ℝ → (ℝ × Euc m) → ℝ := fun c q ↦ Classical.choose (hexists_hit c q)
  have ht_hit_spec : ∀ (c : ℝ) (q : ℝ × Euc m), (Φ (t_hit c q) q).1 = c :=
    fun c q ↦ Classical.choose_spec (hexists_hit c q)
  have ht_hit_iff : ∀ (c : ℝ) (q : ℝ × Euc m) (t : ℝ), (Φ t q).1 = c ↔ t = t_hit c q :=
    fun c q t ↦ ⟨fun h ↦ (hΦ_strictMono q).injective (h.trans (ht_hit_spec c q).symm),
      fun h ↦ h ▸ ht_hit_spec c q⟩
  let G : (ℝ × Euc m) × ℝ → ℝ := fun p ↦ (Φ p.2 p.1).1
  have ht_hit_cd : ∀ c : ℝ, ContDiff ℝ ∞ (t_hit c) := fun c ↦ contDiff_iff_contDiffAt.2 fun q₀ ↦ by
    let t₀ := t_hit c q₀
    have hGq₀ : ContDiffAt ℝ ∞ G (q₀, t₀) := hΦ_cd_swap.fst.contDiffAt
    have hfderiv_inr : fderiv ℝ G (q₀, t₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × Euc m) ℝ =
        (1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t₀ q₀)).1 :=
      ((hGq₀.differentiableAt (by simp)).hasFDerivAt.comp t₀
        (hasFDerivAt_prodMk_right q₀ t₀)).unique
        (hasDerivAt_iff_hasFDerivAt.mp (hΦ_fst_deriv q₀ t₀))
    have hv_ne : (V (Φ t₀ q₀)).1 ≠ 0 := by linarith [hV_pos (Φ t₀ q₀)]
    have hinv : (fderiv ℝ G (q₀, t₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × Euc m) ℝ).IsInvertible := by
      rw [hfderiv_inr]
      exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv_ne), by ext; simp⟩
    refine (hGq₀.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq ?_
    filter_upwards [hGq₀.eventually_apply_implicitFunction (by simp) hinv] with q hq
    exact ((ht_hit_iff c q _).1 (hq.trans (ht_hit_spec c q₀))).symm
  exact ⟨hV_cmd1, hV_comp, t_hit, hΦ_cd_swap.comp (contDiff_snd.prodMk contDiff_fst),
    hΦ_deriv, hΦ_strictMono, fun q ↦ (hΦ_growth q).1, ht_hit_cd, ht_hit_spec, ht_hit_iff⟩

/-- **Cylinder flow-straightening diffeomorphism.** Let `V` be a smooth vector field on
`ℝ × EuclideanSpace ℝ (Fin m)` equal to `(1, 0)` outside a compact set `K_V` and satisfying
`1 / 2 ≤ (V q).1` everywhere. Suppose `0 < L`, `0 < δ_end`, and `V q = (1, 0)` whenever
`q.1 < δ_end`, `L - δ_end < q.1`, or `r_lat < dist q.2 u₀`. Then there exist a global smooth
diffeomorphism `Θ : (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₘ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m))`, a smooth
top hitting time `T : EuclideanSpace ℝ (Fin m) → ℝ` with `0 < T u ≤ 2 * L`, and a smooth transverse
exit map `H₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` such that `dΘ(∂_r) = V ∘ Θ`,
`Θ` preserves `{r > -δ₀}` for every `δ₀ > 0`, `Θ(r, u) = (r, u)` for `r < δ_end` and for
`r_lat < dist u u₀` (where `T u = L` and `H₀ u = u`), and `Θ(r, u) = (L + r - T u, H₀ u)` for
`T u - δ_end < r`. -/
theorem exists_flowStraighteningDiffeomorph {m : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin m)} {L δ_end r_lat : ℝ} (hL : 0 < L) (hδ_end : 0 < δ_end)
    {V : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m)} (hV : ContDiff ℝ ∞ V)
    {K_V : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hK_V : IsCompact K_V)
    (hV_off : ∀ q ∉ K_V, V q = (1, 0))
    (hV_pos : ∀ q : ℝ × EuclideanSpace ℝ (Fin m), 1 / 2 ≤ (V q).1)
    (hV_bot : ∀ q : ℝ × EuclideanSpace ℝ (Fin m), q.1 < δ_end → V q = (1, 0))
    (hV_top : ∀ q : ℝ × EuclideanSpace ℝ (Fin m), L - δ_end < q.1 → V q = (1, 0))
    (hV_lat : ∀ q : ℝ × EuclideanSpace ℝ (Fin m), r_lat < dist q.2 u₀ → V q = (1, 0)) :
    ∃ (Θ : (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₘ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)))
      (T : EuclideanSpace ℝ (Fin m) → ℝ)
      (H₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ H₀ ∧
      (∀ r : ℝ, ∀ u : EuclideanSpace ℝ (Fin m), fderiv ℝ Θ (r, u) (1, 0) = V (Θ (r, u))) ∧
      (∀ δ₀ > 0, ∀ r : ℝ, ∀ u : EuclideanSpace ℝ (Fin m), -δ₀ < r → -δ₀ < (Θ (r, u)).1) ∧
      (∀ u : EuclideanSpace ℝ (Fin m), 0 < T u ∧ T u ≤ 2 * L) ∧
      (∀ r : ℝ, ∀ u : EuclideanSpace ℝ (Fin m), r < δ_end → Θ (r, u) = (r, u)) ∧
      (∀ r : ℝ, ∀ u : EuclideanSpace ℝ (Fin m), r_lat < dist u u₀ → Θ (r, u) = (r, u)) ∧
      (∀ u : EuclideanSpace ℝ (Fin m), r_lat < dist u u₀ → T u = L ∧ H₀ u = u) ∧
      (∀ r : ℝ, ∀ u : EuclideanSpace ℝ (Fin m),
        T u - δ_end < r → Θ (r, u) = (L + r - T u, H₀ u)) := by
  obtain ⟨hV_cmd1, hV_comp, t_hit, hΦ_cd, hΦ_deriv, hΦ_strictMono, hΦ_growth,
      ht_hit_cd, ht_hit_spec, ht_hit_iff⟩ :=
    exists_complete_flow_hitting_time hV hK_V hV_off hV_pos
  let Φ := TauCeti.globalFlow (I := 𝓘(ℝ, ℝ × Euc m)) V hV_cmd1 hV_comp
  let Θ : (ℝ × Euc m) ≃ₘ[ℝ] (ℝ × Euc m) :=
    { toFun := fun p ↦ Φ p.1 (0, p.2)
      invFun := fun q ↦ (-t_hit 0 q, (Φ (t_hit 0 q) q).2)
      left_inv := fun ⟨r, u⟩ ↦ by
        have hback : (Φ (-r) (Φ r (0, u))).1 = 0 := by
          rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
        have hth : t_hit 0 (Φ r (0, u)) = -r := ((ht_hit_iff 0 (Φ r (0, u)) (-r)).1 hback).symm
        ext <;> dsimp
        · rw [hth, neg_neg]
        · rw [hth, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
      right_inv := fun q ↦ by
        let t₀ := t_hit 0 q
        have hpt : (0, (Φ t₀ q).2) = Φ t₀ q := Prod.ext (ht_hit_spec 0 q).symm rfl
        change Φ (-t₀) (0, (Φ t₀ q).2) = q
        rw [hpt, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
      contMDiff_toFun :=
        (hΦ_cd.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).contMDiff
      contMDiff_invFun :=
        ((ht_hit_cd 0).neg.prodMk
          ((hΦ_cd.comp ((ht_hit_cd 0).prodMk contDiff_id)).snd)).contMDiff }
  have hΘ_apply : ∀ r : ℝ, ∀ u : Euc m, Θ (r, u) = Φ r (0, u) := fun _ _ ↦ rfl
  have hΘ_fderiv : ∀ r : ℝ, ∀ u : Euc m, fderiv ℝ Θ (r, u) (1, 0) = V (Θ (r, u)) := by
    intro r u
    have hd₁ := (Θ.contDiff.differentiable (by simp) (r, u)).hasFDerivAt.comp r
      ((hasDerivAt_id r).hasFDerivAt.prodMk (hasDerivAt_const r u).hasFDerivAt)
    have hd₂ := (hΦ_deriv (0, u) r).hasFDerivAt
    simpa [hΘ_apply] using congrArg (fun L_clm : ℝ →L[ℝ] ℝ × Euc m ↦ L_clm 1) (hd₁.unique hd₂)
  have hΘ_bot : ∀ r : ℝ, ∀ u : Euc m, r < δ_end → Θ (r, u) = (r, u) := by
    intro r u hr
    let a := min r (-1) - 1
    have h0_sub : (0 : ℝ) ∈ Ioo a δ_end := ⟨by dsimp [a]; linarith [min_le_right r (-1)], hδ_end⟩
    have hr_in : r ∈ Ioo a δ_end := ⟨by dsimp [a]; linarith [min_le_left r (-1)], hr⟩
    have hγ_line : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × Euc m)) (fun s : ℝ ↦ (s, u)) V
        (Ioo a δ_end) := fun s hs ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (t, u)) (V (s, u)) s := by
        rw [hV_bot (s, u) hs.2]; exact (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
      exact hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0_sub hV_cmd1
      ((TauCeti.isMIntegralCurve_globalFlow hV_cmd1 hV_comp (0, u)).isMIntegralCurveOn _)
      hγ_line (by simp [Flow.map_zero_apply]) hr_in
  have hΘ_gt_neg : ∀ δ₀ > 0, ∀ r : ℝ, ∀ u : Euc m, -δ₀ < r → -δ₀ < (Θ (r, u)).1 := by
    intro δ₀ hδ₀ r u hr
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [hΘ_bot r u (hr0.trans_lt hδ_end)]; exact hr
    · have h0 : (Φ 0 (0, u)).1 = 0 := by rw [Flow.map_zero_apply]
      rw [hΘ_apply]; linarith [hΦ_strictMono (0, u) hr0]
  have hΘ_lat : ∀ r : ℝ, ∀ u : Euc m, r_lat < dist u u₀ → Θ (r, u) = (r, u) := fun r u hu ↦
    TauCeti.globalFlow_eq_of_isMIntegralCurve hV_cmd1 hV_comp (fun s ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (t, u)) (V (s, u)) s := by
        rw [hV_lat (s, u) hu]; exact (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
      exact hd.hasFDerivAt.hasMFDerivAt) r
  let T : Euc m → ℝ := fun u ↦ t_hit L (0, u)
  have hT_cd : ContDiff ℝ ∞ T := (ht_hit_cd L).comp (contDiff_const.prodMk contDiff_id)
  have hT_bounds : ∀ u : Euc m, 0 < T u ∧ T u ≤ 2 * L := fun u ↦ by
    have hTL : (Φ (T u) (0, u)).1 = L := ht_hit_spec L (0, u)
    have h0 : (Φ 0 (0, u)).1 = 0 := by rw [Flow.map_zero_apply]
    have h2L : L ≤ (Φ (2 * L) (0, u)).1 := by linarith [hΦ_growth (0, u) (2 * L) (by positivity)]
    exact ⟨by by_contra! hle; linarith [(hΦ_strictMono (0, u)).monotone hle],
      by by_contra! hgt; linarith [hΦ_strictMono (0, u) hgt]⟩
  let H₀ : Euc m → Euc m := fun u ↦ (Θ (T u, u)).2
  have hH₀_cd : ContDiff ℝ ∞ H₀ := (Θ.contDiff.comp (hT_cd.prodMk contDiff_id)).snd
  have hTH_lat : ∀ u : Euc m, r_lat < dist u u₀ → T u = L ∧ H₀ u = u := fun u hu ↦ by
    have hTu : T u = L := ((ht_hit_iff L (0, u) L).1 (congrArg Prod.fst (hΘ_lat L u hu))).symm
    exact ⟨hTu, by dsimp [H₀]; rw [hTu, hΘ_lat L u hu]⟩
  have hΘ_top : ∀ r : ℝ, ∀ u : Euc m, T u - δ_end < r → Θ (r, u) = (L + r - T u, H₀ u) := by
    intro r u hr
    let b := max r (T u) + 1
    have h0_in : (0 : ℝ) ∈ Ioo (-δ_end) (b - T u) :=
      ⟨by linarith, by dsimp [b]; linarith [le_max_right r (T u)]⟩
    have hsub_in : r - T u ∈ Ioo (-δ_end) (b - T u) :=
      ⟨by linarith, by dsimp [b]; linarith [le_max_left r (T u)]⟩
    have hγ₁ : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × Euc m))
        (fun s : ℝ ↦ Φ (s + T u) (0, u)) V (Ioo (-δ_end) (b - T u)) :=
      ((TauCeti.isMIntegralCurve_globalFlow hV_cmd1 hV_comp (0, u)).isMIntegralCurveOn
        univ).comp_add (T u) |>.mono (subset_univ _)
    have hγ₂ : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × Euc m))
        (fun s : ℝ ↦ (L + s, H₀ u)) V (Ioo (-δ_end) (b - T u)) := fun s hs ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (L + t, H₀ u)) (V (L + s, H₀ u)) s := by
        rw [hV_top (L + s, H₀ u) (by dsimp; linarith [hs.1])]
        simpa using ((hasDerivAt_id s).const_add L).prodMk (hasDerivAt_const s (H₀ u))
      exact hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hinit : Φ (0 + T u) (0, u) = (L + 0, H₀ u) := by
      rw [zero_add, add_zero]; exact Prod.ext (ht_hit_spec L (0, u)) rfl
    have h_at :=
      isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0_in hV_cmd1 hγ₁ hγ₂ hinit hsub_in
    rw [hΘ_apply]; simpa only [sub_add_cancel, add_sub_assoc'] using h_at
  exact ⟨Θ, T, H₀, hT_cd, hH₀_cd, hΘ_fderiv, hΘ_gt_neg, hT_bounds, hΘ_bot, hΘ_lat, hTH_lat,
    hΘ_top⟩

end VectorField

end Papers.arxiv_2609_05958
