module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Alizadeh, F. Lara, "Existence Results
   and KKT Optimality Conditions for Generalized Quasiconvex Functions", arXiv:2602.12455,
   https://arxiv.org/abs/2602.12455. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12455/README.md.
-/

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2602_12455.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Structural Properties and Characterizations of $e$-Quasiconvex Functions

Formalization of the general theorems from Sections 2 and 3 of Alizadeh–Lara (`arXiv:2602.12455`):
sublevel-set and Arrow–Enthoven characterizations of quasiconvexity, local-to-global optimality for
pseudoconvex functions, the gradient characterization of $e$-quasiconvexity (`Theorem 5`),
structural calculus (`Proposition 6`), the limsup obstruction (`Proposition 8`), and the
linear-perturbation duality characterization (`Proposition 10`).

## Main declarations

* `Papers.arxiv_2602_12455.quasiconvexOn_iff_convex_sublevelSet`,
  `Papers.arxiv_2602_12455.quasiconvexOn_iff_forall_inner_gradient_sub_nonpos`,
  `Papers.arxiv_2602_12455.IsPseudoconvexOn.isRealGlobalMinOn_of_isLocalMinOn`,
  `Papers.arxiv_2602_12455.IsPseudoconvexOn.mono`: Section 2 characterizations.
* `Papers.arxiv_2602_12455.IsRealEQuasiconvexOn.inner_gradient_sub_le`,
  `Papers.arxiv_2602_12455.IsEQuasiconvex.inner_gradient_sub_le`,
  `Papers.arxiv_2602_12455.isRealEQuasiconvexOn_two_mul_of_inner_gradient_sub_le`: gradient
  characterization (`Theorem 5`).
* `Papers.arxiv_2602_12455.IsEQuasiconvex.mono_error`,
  `quasiconvexOn_iff_forall_isEQuasiconvex`, `quasiconvexOn_iff_forall_isRealEQuasiconvexOn`,
  `IsEQuasiconvex.convex_dom`, `isEQuasiconvex_iSup`, `isRealEQuasiconvexOn_iSup`,
  `IsEQuasiconvex.add_of_comonotone`, `IsEQuasiconvex.add_quasiconvex`: structural calculus
  (`Proposition 6`).
* `Papers.arxiv_2602_12455.limsup_le_of_isEQuasiconvex`,
  `not_exists_isEQuasiconvex_of_limsup_eq_top`: limsup obstruction (`Proposition 8`).
* `Papers.arxiv_2602_12455.isEConvex_iff_forall_add_dual_isEQuasiconvex`: duality
  characterization (`Proposition 10`).

## Source correspondence

Read against `AL-2026.tex`:
* Section 2 (`\label{sec:02}`, lines 142–157): `quasiconvexOn_iff_convex_sublevelSet`,
  `quasiconvexOn_iff_forall_inner_gradient_sub_nonpos` (`\eqref{char:AE}`),
  `IsPseudoconvexOn.isRealGlobalMinOn_of_isLocalMinOn`.
* Section 3 (`\label{sec:03}`, lines 350–467): Theorem 5,
  Proposition 6, Proposition 8,
  Proposition 10.

## Formalization Notes

* In Theorem 5 (`\label{Th 3.6. Huang}`, `AL-2026.tex:350-357`), the converse asserts global
  $2e$-quasiconvexity of `f` on `dom f` while assuming `\eqref{eq(conv=mon)}` only on a
  nonempty open set `Ω ⊂ dom f` without assuming `Ω` is convex or `Ω = dom f`. The repaired
  converse `isRealEQuasiconvexOn_two_mul_of_inner_gradient_sub_le` states $2e$-quasiconvexity on
  convex `Ω`; counterexamples to the un-repaired converse are formalized in
  `Papers.arxiv_2602_12455.Examples`.
-/

public section

namespace Papers.arxiv_2602_12455

open Set Filter

/-! ### Section 2 Characterizations -/

section Section2

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A proper function `f : E → EReal` with convex effective domain `{x | f x ≠ ⊤}` is
quasiconvex on `{x | f x ≠ ⊤}` if and only if every real sublevel set `sublevelSet f lam` is
convex (`AL-2026.tex:142`). -/
theorem quasiconvexOn_iff_convex_sublevelSet {f : E → EReal}
    (hproper : TauCeti.IsProper f) (hdom : Convex ℝ {x : E | f x ≠ ⊤}) :
    QuasiconvexOn ℝ {x : E | f x ≠ ⊤} f ↔ ∀ lam : ℝ, Convex ℝ (sublevelSet f lam) := by
  have hsub_eq (lam : ℝ) :
      {x : E | f x ≠ ⊤} ∩ {x : E | f x ≤ (lam : EReal)} = sublevelSet f lam := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sublevelSet_iff]
    exact ⟨fun h ↦ h.2, fun hle ↦ ⟨fun hxtop ↦ by simp [hxtop] at hle, hle⟩⟩
  constructor
  · intro hq lam
    have hq_lam : Convex ℝ ({x : E | f x ≠ ⊤} ∩ {x : E | f x ≤ (lam : EReal)}) := hq (lam : EReal)
    rwa [hsub_eq lam] at hq_lam
  · intro hsub r
    cases r using EReal.rec with
    | bot =>
      have hempty : {x : E | f x ≠ ⊤} ∩ {x : E | f x ≤ ⊥} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, le_bot_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro _ hbot
        exact hproper.ne_bot x hbot
      change Convex ℝ ({x : E | f x ≠ ⊤} ∩ {x : E | f x ≤ ⊥})
      rw [hempty]
      exact convex_empty
    | coe lam =>
      change Convex ℝ ({x : E | f x ≠ ⊤} ∩ {x : E | f x ≤ (lam : EReal)})
      rw [hsub_eq lam]
      exact hsub lam
    | top =>
      have huniv : {x : E | f x ≠ ⊤} ∩ {x : E | f x ≤ ⊤} = {x : E | f x ≠ ⊤} := by
        ext _
        simp
      change Convex ℝ ({x : E | f x ≠ ⊤} ∩ {x : E | f x ≤ ⊤})
      rw [huniv]
      exact hdom

/-- Pseudoconvexity is downward monotone with respect to set inclusion. -/
theorem IsPseudoconvexOn.mono
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S T : Set H} {f : H → ℝ} (hf : IsPseudoconvexOn T f) (hST : S ⊆ T) :
    IsPseudoconvexOn S f :=
  isPseudoconvexOn_iff.2 ⟨fun _ hx ↦ hf.differentiableAt (hST hx),
    fun _ hx _ hy hgrad ↦ hf.le_of_inner_nonneg (hST hx) (hST hy) hgrad⟩

/-- Every local minimum on a convex set `K` of a pseudoconvex function `f : H → ℝ`
is a global minimum on `K` (`\cite[Theorem 3.2.5]{CMA}`, `AL-2026.tex:156-157`). -/
theorem IsPseudoconvexOn.isRealGlobalMinOn_of_isLocalMinOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK : Convex ℝ K) {f : H → ℝ} (hf : IsPseudoconvexOn K f)
    {x₀ : H} (hx₀ : x₀ ∈ K) (hloc : IsLocalMinOn f K x₀) :
    IsRealGlobalMinOn f K x₀ := by
  refine isRealGlobalMinOn_iff.2 ⟨hx₀, fun y hy ↦ ?_⟩
  by_contra! hlt
  have hgrad_neg : inner ℝ (gradient f x₀) (y - x₀) < 0 := by
    by_contra! hge
    exact not_lt_of_ge (hf.le_of_inner_nonneg hx₀ hy hge) hlt
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (y - x₀)) (y - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
  have hfx : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • (y - x₀)) := by
    simpa using (hf.differentiableAt hx₀).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • (y - x₀))) (fderiv ℝ f x₀ (y - x₀)) 0 :=
    hfx.comp_hasDerivAt (0 : ℝ) hline
  have htend_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x₀ + t • (y - x₀)) - f x₀))
      (nhdsWithin 0 (Ioi 0)) (nhds (fderiv ℝ f x₀ (y - x₀))) := by
    refine (hcomp.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi 0) ↦ ne_of_gt ht))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp
  have htend_within : Tendsto (fun t : ℝ ↦ x₀ + t • (y - x₀))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin x₀ K) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hpt : x₀ + t • (y - x₀) = (1 - t) • x₀ + t • y := by module
      rw [hpt]
      exact hK hx₀ hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hslope_nonneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      0 ≤ t⁻¹ * (f (x₀ + t • (y - x₀)) - f x₀) := by
    filter_upwards [htend_within.eventually hloc, self_mem_nhdsWithin] with t hmin (ht : 0 < t)
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 hmin)
  have hderiv_nonneg : 0 ≤ fderiv ℝ f x₀ (y - x₀) :=
    ge_of_tendsto htend_slope hslope_nonneg
  rw [real_inner_comm, inner_gradient_right] at hgrad_neg
  simp only [starRingEnd_apply, star_trivial] at hgrad_neg
  linarith

end Section2

/-! ### Gradient Characterization (Theorem 5 and Arrow–Enthoven) -/

section Theorem5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Forward direction of **Theorem 5** (`\label{Th 3.6. Huang}`, `\eqref{eq(conv=mon)}`,
`AL-2026.tex:350-355`) for real-valued $e$-quasiconvex functions on a convex set `K`:
if `f` is $e$-quasiconvex on `K` and differentiable at `x ∈ K`, then `f y ≤ f x` implies
`⟪gradient f x, y - x⟫_ℝ ≤ e x y` for all `y ∈ K`. -/
theorem IsRealEQuasiconvexOn.inner_gradient_sub_le
    {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : IsRealEQuasiconvexOn e K f) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hdiff : DifferentiableAt ℝ f x) (hle : f y ≤ f x) :
    inner ℝ (gradient f x) (y - x) ≤ e x y := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
    simpa using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (fderiv ℝ f x (y - x)) 0 :=
    hfx.comp_hasDerivAt (0 : ℝ) hline
  have htend_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
      (nhdsWithin 0 (Ioi 0)) (nhds (fderiv ℝ f x (y - x))) := by
    refine (hcomp.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi 0) ↦ ne_of_gt ht))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp
  have htend_rhs : Tendsto (fun t : ℝ ↦ (1 - t) * e x y)
      (nhdsWithin 0 (Ioi 0)) (nhds (e x y)) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * e x y) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ (1 - t) * e x y := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : x + t • (y - x) = t • y + (1 - t) • x := by module
    have hq := hf.ineq hy hx ht.1 ht.2
    rw [← hpt, max_eq_right hle, hf.isRealErrorBifunction.symm y x] at hq
    have hdiff_le : f (x + t • (y - x)) - f x ≤ t * ((1 - t) * e x y) := by linarith
    calc
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ t⁻¹ * (t * ((1 - t) * e x y)) :=
        mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.2 ht.1.le)
      _ = (1 - t) * e x y := by field_simp [ht.1.ne']
  have hderiv_le : fderiv ℝ f x (y - x) ≤ e x y :=
    le_of_tendsto_of_tendsto htend_slope htend_rhs hle_ev
  have hgrad_eq : inner ℝ (gradient f x) (y - x) = fderiv ℝ f x (y - x) := by
    rw [real_inner_comm, inner_gradient_right]
    simp
  linarith

/-- Forward direction of **Theorem 5** (`\label{Th 3.6. Huang}`, `\eqref{eq(conv=mon)}`,
`AL-2026.tex:350-355`) for extended-real $e$-quasiconvex functions `f : E → EReal` agreeing with a
differentiable real function on an open subset `Ω ⊆ dom f`. -/
theorem IsEQuasiconvex.inner_gradient_sub_le
    {e : E → E → EReal} {f : E → EReal} (hf : IsEQuasiconvex e f)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩ_dom : Ω ⊆ {x : E | f x ≠ ⊤ ∧ f x ≠ ⊥})
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hdiff : DifferentiableAt ℝ (fun z ↦ (f z).toReal) x)
    (hle : f y ≤ f x) :
    ((inner ℝ (gradient (fun z ↦ (f z).toReal) x) (y - x) : ℝ) : EReal) ≤ e x y := by
  have hx_dom := hΩ_dom hx
  have hy_dom := hΩ_dom hy
  have he_top : e x y ≠ ⊤ := hf.dom_ne_top hx_dom.1 hy_dom.1
  have he_bot : e x y ≠ ⊥ := hf.isErrorBifunction.ne_bot x y
  set rxy : ℝ := (e x y).toReal
  have he_eq : e x y = (rxy : EReal) := (EReal.coe_toReal he_top he_bot).symm
  rw [he_eq, EReal.coe_le_coe_iff]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hfx : HasFDerivAt (fun z ↦ (f z).toReal) (fderiv ℝ (fun z ↦ (f z).toReal) x)
      (x + (0 : ℝ) • (y - x)) := by
    simpa using hdiff.hasFDerivAt
  have hcomp : HasDerivAt ((fun z ↦ (f z).toReal) ∘ fun t : ℝ ↦ x + t • (y - x))
      (fderiv ℝ (fun z ↦ (f z).toReal) x (y - x)) 0 :=
    hfx.comp_hasDerivAt (0 : ℝ) hline
  have htend_slope :
      Tendsto (fun t : ℝ ↦ t⁻¹ * ((f (x + t • (y - x))).toReal - (f x).toReal))
        (nhdsWithin 0 (Ioi 0)) (nhds (fderiv ℝ (fun z ↦ (f z).toReal) x (y - x))) := by
    refine (hcomp.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi 0) ↦ ne_of_gt ht))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp
  have htend_rhs : Tendsto (fun t : ℝ ↦ (1 - t) * rxy)
      (nhdsWithin 0 (Ioi 0)) (nhds rxy) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * rxy) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), x + t • (y - x) ∈ Ω := by
    have htend0 : Tendsto (fun t : ℝ ↦ x + t • (y - x)) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact htend0.eventually (hΩ.mem_nhds hx)
  have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      t⁻¹ * ((f (x + t • (y - x))).toReal - (f x).toReal) ≤ (1 - t) * rxy := by
    filter_upwards [hev_mem, Ioo_mem_nhdsGT zero_lt_one] with t ht_mem ht
    have hz_dom := hΩ_dom ht_mem
    have hpt : x + t • (y - x) = t • y + (1 - t) • x := by module
    have hq := hf.ineq (x := y) (y := x) ht.1 ht.2
    rw [← hpt, max_eq_right hle, hf.isErrorBifunction.symm y x] at hq
    have hfz : f (x + t • (y - x)) = ((f (x + t • (y - x))).toReal : EReal) :=
      (EReal.coe_toReal hz_dom.1 hz_dom.2).symm
    have hfx' : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx_dom.1 hx_dom.2).symm
    rw [hfz, hfx', he_eq, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    have hdiff_le : (f (x + t • (y - x))).toReal - (f x).toReal ≤ t * ((1 - t) * rxy) := by
      linarith
    calc
      t⁻¹ * ((f (x + t • (y - x))).toReal - (f x).toReal)
          ≤ t⁻¹ * (t * ((1 - t) * rxy)) := mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.2 ht.1.le)
      _ = (1 - t) * rxy := by field_simp [ht.1.ne']
  have hderiv_le : fderiv ℝ (fun z ↦ (f z).toReal) x (y - x) ≤ rxy :=
    le_of_tendsto_of_tendsto htend_slope htend_rhs hle_ev
  have hgrad_eq : inner ℝ (gradient (fun z ↦ (f z).toReal) x) (y - x) =
      fderiv ℝ (fun z ↦ (f z).toReal) x (y - x) := by
    rw [real_inner_comm, inner_gradient_right]
    simp
  linarith

private theorem exists_hasDerivAt_eq_slope_Icc {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hderiv : ∀ r ∈ Set.Ioo a b, HasDerivAt φ (φ' r) r) :
    ∃ c ∈ Set.Ioo a b, φ' c = (φ b - φ a) / (b - a) := by
  set m : ℝ := (φ b - φ a) / (b - a)
  let g : ℝ → ℝ := fun r ↦ φ r - m * (r - a)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hcont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_eq : g a = g b := by
    dsimp [g, m]
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    field_simp [hba]
    ring
  have hg_deriv : ∀ r ∈ Set.Ioo a b, HasDerivAt g (φ' r - m) r := fun r hr ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ m * (x - a)) m r := by
      simpa using ((hasDerivAt_id r).sub_const a).const_mul m
    exact (hderiv r hr).sub hlin
  obtain ⟨c, hc, hzc⟩ := exists_hasDerivAt_eq_zero hab hg_cont hg_eq hg_deriv
  exact ⟨c, hc, sub_eq_zero.1 hzc⟩

private theorem isRealEQuasiconvexOn_two_mul_aux {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hK : Convex ℝ K) (he : IsRealErrorBifunction e) (he_diag : ∀ x ∈ K, e x x = 0)
    (he_conv : ∀ y ∈ K, ConvexOn ℝ K (fun x ↦ e x y))
    (hf_diff : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hgrad : ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x → inner ℝ (gradient f x) (y - x) ≤ e x y)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxy : f x ≤ f y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    f (t • x + (1 - t) • y) ≤ f y + 2 * t * (1 - t) * e x y := by
  set z : E := t • x + (1 - t) • y
  by_cases hfz : f z ≤ f y
  · have herr : 0 ≤ 2 * t * (1 - t) * e x y := by
      have h1t : 0 < 1 - t := sub_pos.2 ht1
      have := he.nonneg x y
      positivity
    linarith
  · push Not at hfz
    let γ : ℝ → E := fun s ↦ s • x + (1 - s) • y
    have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ K := fun s hs ↦
      hK hx hy hs.1 (sub_nonneg.2 hs.2) (add_sub_cancel s 1)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (x - y) s := fun s ↦ by
      have hrew : γ = fun r : ℝ ↦ y + r • (x - y) := by ext r; dsimp [γ]; module
      rw [hrew]
      simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    have hcomp_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun r ↦ f (γ r)) (inner ℝ (gradient f (γ s)) (x - y)) s := fun s hs ↦ by
      have hfx : HasFDerivAt f (fderiv ℝ f (γ s)) (γ s) :=
        (hf_diff (γ s) (hγ_mem s hs)).hasFDerivAt
      have hc := hfx.comp_hasDerivAt s (hγ_deriv s)
      have hgrad_eq : fderiv ℝ f (γ s) (x - y) = inner ℝ (gradient f (γ s)) (x - y) := by
        rw [real_inner_comm, inner_gradient_right]
        simp
      rwa [hgrad_eq] at hc
    have hcont : ContinuousOn (fun r ↦ f (γ r)) (Set.Icc 0 1) := fun s hs ↦
      (hcomp_deriv s hs).continuousAt.continuousWithinAt
    have hγ0 : γ 0 = y := by dsimp [γ]; simp
    have hγ1 : γ 1 = x := by dsimp [γ]; simp
    have hγt : γ t = z := rfl
    rcases le_or_gt t (1 / 2) with ht_half | ht_half
    · let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | f (γ s) ≤ f y}
      have hS_closed : IsClosed S := by
        have hS_eq : S = Set.Icc 0 t ∩ (Set.Icc 0 1 ∩ (fun r ↦ f (γ r)) ⁻¹' Set.Iic (f y)) := by
          ext s
          simp only [S, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Iic]
          exact ⟨fun h ↦ ⟨h.1, ⟨⟨h.1.1, h.1.2.trans ht1.le⟩, h.2⟩⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
        rw [hS_eq]
        exact isClosed_Icc.inter (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht0.le⟩, by rw [hγ0]⟩⟩
      have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
      set s₁ : ℝ := sSup S
      have hs₁_mem : s₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hs₁_lt : s₁ < t := lt_of_le_of_ne hs₁_mem.1.2 fun heq ↦
        not_le_of_gt hfz (by simpa [heq, hγt] using hs₁_mem.2)
      have hcont_sub : ContinuousOn (fun r ↦ f (γ r)) (Set.Icc s₁ t) :=
        hcont.mono fun s hs ↦ ⟨hs₁_mem.1.1.trans hs.1, hs.2.trans ht1.le⟩
      obtain ⟨c₁, hc₁, hslope⟩ := exists_hasDerivAt_eq_slope_Icc hs₁_lt hcont_sub
        (fun r hr ↦ hcomp_deriv r ⟨hs₁_mem.1.1.trans hr.1.le, hr.2.le.trans ht1.le⟩)
      have hgt_y : f y < f (γ c₁) := by
        by_contra! hle_y
        have hc₁_mem : c₁ ∈ S :=
          ⟨⟨hs₁_mem.1.1.trans hc₁.1.le, hc₁.2.le⟩, hle_y⟩
        exact not_lt_of_ge (le_csSup hS_bdd hc₁_mem) hc₁.1
      have hc₁_K : γ c₁ ∈ K := hγ_mem c₁ ⟨hs₁_mem.1.1.trans hc₁.1.le, hc₁.2.le.trans ht1.le⟩
      have h1c_pos : 0 < 1 - c₁ := by linarith [hc₁.2]
      have hvec_x : x - γ c₁ = (1 - c₁) • (x - y) := by dsimp [γ]; module
      have hgrad_c₁ : inner ℝ (gradient f (γ c₁)) (x - γ c₁) ≤ e (γ c₁) x :=
        hgrad (γ c₁) hc₁_K x hx (hxy.trans hgt_y.le)
      rw [hvec_x, real_inner_smul_right] at hgrad_c₁
      have he_c₁ : e (γ c₁) x ≤ (1 - c₁) * e x y := by
        have hconv_step := (he_conv x hx).2 hx hy
          (hs₁_mem.1.1.trans hc₁.1.le) (sub_nonneg.2 (hc₁.2.le.trans ht1.le)) (add_sub_cancel c₁ 1)
        simp only [he_diag x hx, he.symm y x, smul_eq_mul, mul_zero, zero_add] at hconv_step
        exact hconv_step
      have hinner_le : inner ℝ (gradient f (γ c₁)) (x - y) ≤ e x y := by
        nlinarith
      have hdiff_pos : 0 < t - s₁ := sub_pos.2 hs₁_lt
      rw [eq_div_iff hdiff_pos.ne'] at hslope
      have hfz_bound : f z - f y ≤ (t - s₁) * e x y := by
        have h1 : f (γ t) - f (γ s₁) ≤ (t - s₁) * e x y := by
          rw [← hslope, mul_comm]
          exact mul_le_mul_of_nonneg_left hinner_le hdiff_pos.le
        rw [hγt] at h1
        linarith [hs₁_mem.2]
      have hts_le : t - s₁ ≤ 2 * t * (1 - t) := by
        have h1t : 1 ≤ 2 * (1 - t) := by linarith
        have := hs₁_mem.1.1
        nlinarith [he.nonneg x y]
      have hstep_mul : (t - s₁) * e x y ≤ 2 * t * (1 - t) * e x y :=
        mul_le_mul_of_nonneg_right hts_le (he.nonneg x y)
      linarith
    · let S : Set ℝ := {s ∈ Set.Icc t 1 | f (γ s) ≤ f y}
      have hS_closed : IsClosed S := by
        have hS_eq : S = Set.Icc t 1 ∩ (Set.Icc 0 1 ∩ (fun r ↦ f (γ r)) ⁻¹' Set.Iic (f y)) := by
          ext s
          simp only [S, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Iic]
          exact ⟨fun h ↦ ⟨h.1, ⟨⟨ht0.le.trans h.1.1, h.1.2⟩, h.2⟩⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
        rw [hS_eq]
        exact isClosed_Icc.inter (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      have hS_ne : S.Nonempty := ⟨1, ⟨⟨ht1.le, le_rfl⟩, by rw [hγ1]; exact hxy⟩⟩
      have hS_bdd : BddBelow S := ⟨t, fun _ hs ↦ hs.1.1⟩
      set s₂ : ℝ := sInf S
      have hs₂_mem : s₂ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht_lt : t < s₂ := lt_of_le_of_ne hs₂_mem.1.1 fun heq ↦
        not_le_of_gt hfz (by simpa [← heq, hγt] using hs₂_mem.2)
      have hcont_sub : ContinuousOn (fun r ↦ f (γ r)) (Set.Icc t s₂) :=
        hcont.mono fun s hs ↦ ⟨ht0.le.trans hs.1, hs.2.trans hs₂_mem.1.2⟩
      obtain ⟨c₂, hc₂, hslope⟩ := exists_hasDerivAt_eq_slope_Icc ht_lt hcont_sub
        (fun r hr ↦ hcomp_deriv r ⟨ht0.le.trans hr.1.le, hr.2.le.trans hs₂_mem.1.2⟩)
      have hgt_y : f y < f (γ c₂) := by
        by_contra! hle_y
        have hc₂_mem : c₂ ∈ S :=
          ⟨⟨hc₂.1.le, hc₂.2.le.trans hs₂_mem.1.2⟩, hle_y⟩
        exact not_lt_of_ge (csInf_le hS_bdd hc₂_mem) hc₂.2
      have hc₂_K : γ c₂ ∈ K := hγ_mem c₂ ⟨ht0.le.trans hc₂.1.le, hc₂.2.le.trans hs₂_mem.1.2⟩
      have hc₂_pos : 0 < c₂ := ht0.trans hc₂.1
      have hvec_y : y - γ c₂ = c₂ • (y - x) := by dsimp [γ]; module
      have hgrad_c₂ : inner ℝ (gradient f (γ c₂)) (y - γ c₂) ≤ e (γ c₂) y :=
        hgrad (γ c₂) hc₂_K y hy hgt_y.le
      rw [hvec_y, real_inner_smul_right] at hgrad_c₂
      have he_c₂ : e (γ c₂) y ≤ c₂ * e x y := by
        have hconv_step := (he_conv y hy).2 hx hy
          hc₂_pos.le (sub_nonneg.2 (hc₂.2.le.trans hs₂_mem.1.2)) (add_sub_cancel c₂ 1)
        simp only [he_diag y hy, smul_eq_mul, mul_zero, add_zero] at hconv_step
        exact hconv_step
      have hinner_ge : -e x y ≤ inner ℝ (gradient f (γ c₂)) (x - y) := by
        have hneg : inner ℝ (gradient f (γ c₂)) (y - x) =
            -inner ℝ (gradient f (γ c₂)) (x - y) := by
          rw [← inner_neg_right, neg_sub]
        nlinarith
      have hdiff_pos : 0 < s₂ - t := sub_pos.2 ht_lt
      rw [eq_div_iff hdiff_pos.ne'] at hslope
      have hfz_bound : f z - f y ≤ (s₂ - t) * e x y := by
        have h1 : f (γ s₂) - f (γ t) = (s₂ - t) * inner ℝ (gradient f (γ c₂)) (x - y) := by
          rw [mul_comm]; exact hslope.symm
        rw [hγt] at h1
        nlinarith [hs₂_mem.2]
      have hst_le : s₂ - t ≤ 2 * t * (1 - t) := by
        have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1.le
        have h2t : 1 ≤ 2 * t := by linarith
        have := hs₂_mem.1.2
        nlinarith
      have hstep_mul : (s₂ - t) * e x y ≤ 2 * t * (1 - t) * e x y :=
        mul_le_mul_of_nonneg_right hst_le (he.nonneg x y)
      linarith

/-- Repaired converse of **Theorem 5** (`\label{Th 3.6. Huang}`, `AL-2026.tex:350-357`): if `K` is
convex, `e` is a real error bifunction vanishing on the diagonal of `K` with `e(·, y)` convex on
`K` for every `y ∈ K`, `f : E → ℝ` is differentiable on `K`, and
`f y ≤ f x → ⟪gradient f x, y - x⟫_ℝ ≤ e x y` holds for all `x, y ∈ K`, then `f` is
`(2 * e)`-quasiconvex on `K`. -/
theorem isRealEQuasiconvexOn_two_mul_of_inner_gradient_sub_le
    {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hK : Convex ℝ K) (he : IsRealErrorBifunction e) (he_diag : ∀ x ∈ K, e x x = 0)
    (he_conv : ∀ y ∈ K, ConvexOn ℝ K (fun x ↦ e x y))
    (hf_diff : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hgrad : ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x → inner ℝ (gradient f x) (y - x) ≤ e x y) :
    IsRealEQuasiconvexOn (fun x y ↦ 2 * e x y) K f := by
  refine isRealEQuasiconvexOn_iff.2 ⟨hK,
    isRealErrorBifunction_iff.2 ⟨fun x y ↦ mul_nonneg zero_le_two (he.nonneg x y),
      fun x y ↦ by rw [he.symm x y]⟩,
    fun x hx y hy t ht0 ht1 ↦ ?_⟩
  rcases le_total (f x) (f y) with hxy | hyx
  · rw [max_eq_right hxy, show t * (1 - t) * (2 * e x y) = 2 * t * (1 - t) * e x y by ring]
    exact isRealEQuasiconvexOn_two_mul_aux hK he he_diag he_conv hf_diff hgrad hx hy hxy ht0 ht1
  · rw [max_eq_left hyx]
    have hpt : t • x + (1 - t) • y = (1 - t) • y + (1 - (1 - t)) • x := by module
    rw [hpt]
    have hstep := isRealEQuasiconvexOn_two_mul_aux hK he he_diag he_conv hf_diff hgrad hy hx hyx
      (sub_pos.2 ht1) (sub_lt_self 1 ht0)
    have hmul : 2 * (1 - t) * (1 - (1 - t)) * e y x = t * (1 - t) * (2 * e x y) := by
      rw [he.symm y x]
      ring
    linarith

/-- Arrow–Enthoven characterization (`\eqref{char:AE}`, `AL-2026.tex:146-149`): a differentiable
function `f : E → ℝ` on a convex set `K` is quasiconvex on `K` if and only if
`f y ≤ f x → ⟪gradient f x, y - x⟫_ℝ ≤ 0` for all `x, y ∈ K`. -/
theorem quasiconvexOn_iff_forall_inner_gradient_sub_nonpos
    {K : Set E} (hK : Convex ℝ K) {f : E → ℝ} (hf_diff : ∀ x ∈ K, DifferentiableAt ℝ f x) :
    QuasiconvexOn ℝ K f ↔
      ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x → inner ℝ (gradient f x) (y - x) ≤ 0 := by
  have he0 : IsRealErrorBifunction (fun _ _ : E ↦ (0 : ℝ)) :=
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  constructor
  · intro hq x hx y hy hle
    have h0 : IsRealEQuasiconvexOn (fun _ _ : E ↦ (0 : ℝ)) K f :=
      isRealEQuasiconvexOn_iff.2 ⟨hK, he0, fun u hu v hv t ht0 ht1 ↦ by
        simpa using (quasiconvexOn_iff_le_max.1 hq).2 hu hv ht0.le (sub_nonneg.2 ht1.le)
          (add_sub_cancel t 1)⟩
    exact h0.inner_gradient_sub_le hx hy (hf_diff x hx) hle
  · intro hgrad
    have h2 : IsRealEQuasiconvexOn (fun _ _ : E ↦ 2 * (0 : ℝ)) K f :=
      isRealEQuasiconvexOn_two_mul_of_inner_gradient_sub_le hK he0 (fun _ _ ↦ rfl)
        (fun _ _ ↦ convexOn_const 0 hK) hf_diff hgrad
    refine quasiconvexOn_iff_le_max.2 ⟨hK, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; subst hab; simp
      · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
        rw [hb_eq]
        simpa using h2.ineq hx hy ha' (by linarith)

end Theorem5

/-! ### Proposition 6: Structural Properties of $e$-Quasiconvex Functions -/

section Proposition6

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private theorem max_coe_ereal (a b : ℝ) :
    max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.2 h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.2 h)]

/-- Proposition 6(a) (`\label{properties}`, `AL-2026.tex:362`): monotonicity of $e$-quasiconvexity
in the error bifunction `e`. -/
theorem IsEQuasiconvex.mono_error {e e' : E → E → EReal} {f : E → EReal}
    (hf : IsEQuasiconvex e f) (he' : IsErrorBifunction e')
    (hdom' : ∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e' x y ≠ ⊤)
    (hle : ∀ x y : E, e x y ≤ e' x y) :
    IsEQuasiconvex e' f := by
  refine isEQuasiconvex_iff.2 ⟨he', hdom', fun x y t ht0 ht1 ↦ (hf.ineq ht0 ht1).trans ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hle x y)
    (EReal.coe_nonneg.2 (mul_nonneg ht0.le (sub_nonneg.2 ht1.le)))) _

/-- Proposition 6(c) (`\label{properties}`, `AL-2026.tex:366`): every $e$-quasiconvex function
has convex effective domain `{x | f x ≠ ⊤}`. -/
theorem IsEQuasiconvex.convex_dom {e : E → E → EReal} {f : E → EReal}
    (hf : IsEQuasiconvex e f) : Convex ℝ {x : E | f x ≠ ⊤} := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp only [add_zero] at hab; subst hab; simpa using hx
    · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      have ha1 : a < 1 := by linarith
      have hstep := hf.ineq (x := x) (y := y) ha' ha1
      rw [hb_eq]
      have hmax_ne : max (f x) (f y) ≠ ⊤ :=
        (max_lt (lt_top_iff_ne_top.2 hx) (lt_top_iff_ne_top.2 hy)).ne
      have herr_ne : ((a * (1 - a) : ℝ) : EReal) * e x y ≠ ⊤ :=
        (EReal.mul_ne_top _ _).2 ⟨Or.inl (EReal.coe_ne_bot _),
          Or.inr (hf.isErrorBifunction.ne_bot x y),
          Or.inl (EReal.coe_ne_top _), Or.inr (hf.dom_ne_top hx hy)⟩
      exact (lt_of_le_of_lt hstep (lt_top_iff_ne_top.2 (EReal.add_ne_top hmax_ne herr_ne))).ne

/-- Proposition 6(b) (`\label{properties}`, `AL-2026.tex:364`): `f` is quasiconvex on its
effective domain iff it is $e$-quasiconvex for every error bifunction `e` finite on
`dom f × dom f`. -/
theorem quasiconvexOn_iff_forall_isEQuasiconvex {f : E → EReal} :
    QuasiconvexOn ℝ {x : E | f x ≠ ⊤} f ↔
      ∀ e : E → E → EReal, IsErrorBifunction e →
        (∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) → IsEQuasiconvex e f := by
  refine ⟨fun hq e he hdom ↦ QuasiconvexOn.isEQuasiconvex hq he hdom, fun hall ↦ ?_⟩
  by_cases hE : Nonempty E
  · have hzero := hall (zeroErrorBifunction E) isErrorBifunction_zero
      (fun _ _ _ _ ↦ by simp [EReal.zero_ne_top])
    refine quasiconvexOn_iff_le_max.2 ⟨hzero.convex_dom, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; subst hab; simp
      · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
        have ha1 : a < 1 := by linarith
        have hstep := hzero.ineq (x := x) (y := y) ha' ha1
        simp only [zeroErrorBifunction_apply, mul_zero, add_zero] at hstep
        rwa [hb_eq]
  · have hempty : {x : E | f x ≠ ⊤} = ∅ := eq_empty_of_forall_notMem (fun x _ ↦ hE ⟨x⟩)
    rw [hempty]
    exact fun _ ↦ by simp [convex_empty]

/-- Real-valued Proposition 6(b) (`\label{properties}`, `AL-2026.tex:364`): on a convex set `K`,
`f : E → ℝ` is quasiconvex on `K` iff it is $e$-quasiconvex on `K` for every real error
bifunction `e`. -/
theorem quasiconvexOn_iff_forall_isRealEQuasiconvexOn {K : Set E} (hK : Convex ℝ K) {f : E → ℝ} :
    QuasiconvexOn ℝ K f ↔
      ∀ e : E → E → ℝ, IsRealErrorBifunction e → IsRealEQuasiconvexOn e K f := by
  have he0 : IsRealErrorBifunction (fun _ _ : E ↦ (0 : ℝ)) :=
    isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  constructor
  · intro hq e he
    refine isRealEQuasiconvexOn_iff.2 ⟨hK, he, fun x hx y hy t ht0 ht1 ↦ ?_⟩
    have hle := (quasiconvexOn_iff_le_max.1 hq).2 hx hy ht0.le (sub_nonneg.2 ht1.le)
      (add_sub_cancel t 1)
    have herr : 0 ≤ t * (1 - t) * e x y :=
      mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 ht1.le)) (he.nonneg x y)
    linarith
  · intro hall
    have h0 := hall (fun _ _ ↦ 0) he0
    refine quasiconvexOn_iff_le_max.2 ⟨hK, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; subst hab; simp
      · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
        rw [hb_eq]
        simpa using h0.ineq hx hy ha' (by linarith)

/-- Proposition 6(d) (`\label{properties}`, `AL-2026.tex:368-369`): the pointwise supremum of
a family of $e$-quasiconvex functions is $e$-quasiconvex whenever it is proper. -/
theorem isEQuasiconvex_iSup {ι : Type*} {e : E → E → EReal} {fs : ι → E → EReal}
    (hfs : ∀ i, IsEQuasiconvex e (fs i))
    (hproper : TauCeti.IsProper (fun x ↦ ⨆ i, fs i x)) :
    IsEQuasiconvex e (fun x ↦ ⨆ i, fs i x) := by
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x₀, _⟩ := hproper.exists_ne_top
    exact hproper.ne_bot x₀ (by simp)
  obtain ⟨i₀⟩ := hι
  refine isEQuasiconvex_iff.2
    ⟨(hfs i₀).isErrorBifunction, fun x y hx hy ↦ ?_, fun x y t ht0 ht1 ↦ iSup_le fun i ↦ ?_⟩
  · have hix : fs i₀ x ≠ ⊤ :=
      (lt_of_le_of_lt (le_iSup (fun j ↦ fs j x) i₀) (lt_top_iff_ne_top.2 hx)).ne
    have hiy : fs i₀ y ≠ ⊤ :=
      (lt_of_le_of_lt (le_iSup (fun j ↦ fs j y) i₀) (lt_top_iff_ne_top.2 hy)).ne
    exact (hfs i₀).dom_ne_top hix hiy
  · exact ((hfs i).ineq ht0 ht1).trans
      (add_le_add_left (max_le_max (le_iSup (fun j ↦ fs j x) i) (le_iSup (fun j ↦ fs j y) i)) _)

/-- Real-valued Proposition 6(d) (`\label{properties}`, `AL-2026.tex:368-369`): the pointwise
supremum of a bounded-above family of real $e$-quasiconvex functions on a convex set `K` is
$e$-quasiconvex on `K`. -/
theorem isRealEQuasiconvexOn_iSup {ι : Type*} [Nonempty ι] {e : E → E → ℝ} {K : Set E}
    {fs : ι → E → ℝ} (hfs : ∀ i, IsRealEQuasiconvexOn e K (fs i))
    (hbdd : ∀ x ∈ K, BddAbove (Set.range (fun i ↦ fs i x))) :
    IsRealEQuasiconvexOn e K (fun x ↦ ⨆ i, fs i x) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine isRealEQuasiconvexOn_iff.2 ⟨(hfs i₀).convex, (hfs i₀).isRealErrorBifunction,
    fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have hxy : t • x + (1 - t) • y ∈ K :=
    (hfs i₀).convex hx hy ht0.le (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
  refine ciSup_le fun i ↦ ?_
  have hstep := (hfs i).ineq hx hy ht0 ht1
  have hmx : fs i x ≤ ⨆ j, fs j x := le_ciSup (hbdd x hx) i
  have hmy : fs i y ≤ ⨆ j, fs j y := le_ciSup (hbdd y hy) i
  have hmax : max (fs i x) (fs i y) ≤ max (⨆ j, fs j x) (⨆ j, fs j y) := max_le_max hmx hmy
  linarith

private theorem add_max_le_max_add_of_comonotone {a₁ a₂ b₁ b₂ : ℝ}
    (h : 0 ≤ (a₁ - a₂) * (b₁ - b₂)) :
    max a₁ a₂ + max b₁ b₂ ≤ max (a₁ + b₁) (a₂ + b₂) := by
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    exact le_max_right _ _
  · have hprod : (a₁ - a₂) * (b₁ - b₂) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ha) (sub_nonneg.2 hb)
    rcases mul_eq_zero.1 (le_antisymm hprod h) with ha0 | hb0
    · obtain rfl := sub_eq_zero.1 ha0
      rw [max_self, max_eq_left hb]; exact le_max_left _ _
    · obtain rfl := sub_eq_zero.1 hb0
      rw [max_eq_right ha, max_self]; exact le_max_right _ _
  · have hprod : (a₁ - a₂) * (b₁ - b₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha) (sub_nonpos.2 hb)
    rcases mul_eq_zero.1 (le_antisymm hprod h) with ha0 | hb0
    · obtain rfl := sub_eq_zero.1 ha0
      rw [max_self, max_eq_right hb]; exact le_max_right _ _
    · obtain rfl := sub_eq_zero.1 hb0
      rw [max_eq_left ha, max_self]; exact le_max_left _ _
  · rw [max_eq_left ha, max_eq_left hb]
    exact le_max_left _ _

/-- Proposition 6(e) (`\label{properties}`, `\cite[Proposition 3.12]{Huang 24}`,
`AL-2026.tex:371`): the sum of comonotone $e$-quasiconvex and $e'$-quasiconvex functions is
`(e + e')`-quasiconvex. -/
theorem IsEQuasiconvex.add_of_comonotone {e e' : E → E → EReal} {f g : E → EReal}
    (hf : IsEQuasiconvex e f) (hg : IsEQuasiconvex e' g)
    (hf_bot : ∀ x : E, f x ≠ ⊥) (hg_bot : ∀ x : E, g x ≠ ⊥)
    (hdom_ne : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤)
    (hcomo : ∀ x y : E, f x ≠ ⊤ → g x ≠ ⊤ → f y ≠ ⊤ → g y ≠ ⊤ →
      0 ≤ ((f x).toReal - (f y).toReal) * ((g x).toReal - (g y).toReal)) :
    IsEQuasiconvex (addErrorBifunction e e') (fun x ↦ f x + g x) := by
  obtain ⟨x₀, hfx₀, hgx₀⟩ := hdom_ne
  have herr : IsErrorBifunction (addErrorBifunction e e') :=
    hf.isErrorBifunction.add hg.isErrorBifunction
      ⟨(x₀, x₀), hf.dom_ne_top hfx₀ hfx₀, hg.dom_ne_top hgx₀ hgx₀⟩
  refine isEQuasiconvex_iff.2 ⟨herr, fun x y hx hy ↦ ?_, fun x y t ht0 ht1 ↦ ?_⟩
  · have hfx : f x ≠ ⊤ := fun h ↦ hx (by rw [h, EReal.top_add_of_ne_bot (hg_bot x)])
    have hgx : g x ≠ ⊤ := fun h ↦ hx (by rw [h, EReal.add_top_of_ne_bot (hf_bot x)])
    have hfy : f y ≠ ⊤ := fun h ↦ hy (by rw [h, EReal.top_add_of_ne_bot (hg_bot y)])
    have hgy : g y ≠ ⊤ := fun h ↦ hy (by rw [h, EReal.add_top_of_ne_bot (hf_bot y)])
    rw [addErrorBifunction_apply]
    exact EReal.add_ne_top (hf.dom_ne_top hfx hfy) (hg.dom_ne_top hgx hgy)
  · have h1t : 0 < 1 - t := sub_pos.2 ht1
    have herr_nonneg : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * addErrorBifunction e e' x y :=
      mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le h1t.le)) (herr.nonneg x y)
    have herr_ne_bot : ((t * (1 - t) : ℝ) : EReal) * addErrorBifunction e e' x y ≠ ⊥ :=
      ne_bot_of_le_ne_bot (by simp) herr_nonneg
    by_cases hfx : f x = ⊤
    · simp only [hfx, EReal.top_add_of_ne_bot (hg_bot x), max_eq_left (le_top : f y + g y ≤ ⊤),
        EReal.top_add_of_ne_bot herr_ne_bot, le_top]
    · by_cases hgx : g x = ⊤
      · simp only [hgx, EReal.add_top_of_ne_bot (hf_bot x), max_eq_left (le_top : f y + g y ≤ ⊤),
          EReal.top_add_of_ne_bot herr_ne_bot, le_top]
      · by_cases hfy : f y = ⊤
        · simp only [hfy, EReal.top_add_of_ne_bot (hg_bot y),
            max_eq_right (le_top : f x + g x ≤ ⊤), EReal.top_add_of_ne_bot herr_ne_bot, le_top]
        · by_cases hgy : g y = ⊤
          · simp only [hgy, EReal.add_top_of_ne_bot (hf_bot y),
              max_eq_right (le_top : f x + g x ≤ ⊤), EReal.top_add_of_ne_bot herr_ne_bot, le_top]
          · have hf_step := hf.ineq (x := x) (y := y) ht0 ht1
            have hg_step := hg.ineq (x := x) (y := y) ht0 ht1
            have he_top : e x y ≠ ⊤ := hf.dom_ne_top hfx hfy
            have he'_top : e' x y ≠ ⊤ := hg.dom_ne_top hgx hgy
            set fx := (f x).toReal; set fy := (f y).toReal
            set gx := (g x).toReal; set gy := (g y).toReal
            set re := (e x y).toReal; set re' := (e' x y).toReal
            have hfx_eq : f x = (fx : EReal) := (EReal.coe_toReal hfx (hf_bot x)).symm
            have hfy_eq : f y = (fy : EReal) := (EReal.coe_toReal hfy (hf_bot y)).symm
            have hgx_eq : g x = (gx : EReal) := (EReal.coe_toReal hgx (hg_bot x)).symm
            have hgy_eq : g y = (gy : EReal) := (EReal.coe_toReal hgy (hg_bot y)).symm
            have he_eq : e x y = (re : EReal) :=
              (EReal.coe_toReal he_top (hf.isErrorBifunction.ne_bot x y)).symm
            have he'_eq : e' x y = (re' : EReal) :=
              (EReal.coe_toReal he'_top (hg.isErrorBifunction.ne_bot x y)).symm
            rw [hfx_eq, hfy_eq, he_eq, max_coe_ereal, ← EReal.coe_mul, ← EReal.coe_add] at hf_step
            rw [hgx_eq, hgy_eq, he'_eq, max_coe_ereal, ← EReal.coe_mul, ← EReal.coe_add] at hg_step
            have hfz_top : f (t • x + (1 - t) • y) ≠ ⊤ :=
              (lt_of_le_of_lt hf_step (EReal.coe_lt_top _)).ne
            have hgz_top : g (t • x + (1 - t) • y) ≠ ⊤ :=
              (lt_of_le_of_lt hg_step (EReal.coe_lt_top _)).ne
            set fz := (f (t • x + (1 - t) • y)).toReal
            set gz := (g (t • x + (1 - t) • y)).toReal
            have hfz_eq : f (t • x + (1 - t) • y) = (fz : EReal) :=
              (EReal.coe_toReal hfz_top (hf_bot _)).symm
            have hgz_eq : g (t • x + (1 - t) • y) = (gz : EReal) :=
              (EReal.coe_toReal hgz_top (hg_bot _)).symm
            rw [hfz_eq, EReal.coe_le_coe_iff] at hf_step
            rw [hgz_eq, EReal.coe_le_coe_iff] at hg_step
            rw [hfz_eq, hgz_eq, hfx_eq, hgx_eq, hfy_eq, hgy_eq, addErrorBifunction_apply,
              he_eq, he'_eq, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
              ← EReal.coe_add, max_coe_ereal, ← EReal.coe_mul, ← EReal.coe_add,
              EReal.coe_le_coe_iff]
            have hc := add_max_le_max_add_of_comonotone (hcomo x y hfx hgx hfy hgy)
            linarith

/-- Particular case of Proposition 6(e) (`AL-2026.tex:371-372`): adding a comonotone
quasiconvex function `g` preserves $e$-quasiconvexity with the same error bifunction `e`. -/
theorem IsEQuasiconvex.add_quasiconvex {e : E → E → EReal} {f g : E → EReal}
    (hf : IsEQuasiconvex e f) (hg : QuasiconvexOn ℝ {x : E | g x ≠ ⊤} g)
    (hf_bot : ∀ x : E, f x ≠ ⊥) (hg_bot : ∀ x : E, g x ≠ ⊥)
    (hdom_ne : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤)
    (hcomo : ∀ x y : E, f x ≠ ⊤ → g x ≠ ⊤ → f y ≠ ⊤ → g y ≠ ⊤ →
      0 ≤ ((f x).toReal - (f y).toReal) * ((g x).toReal - (g y).toReal)) :
    IsEQuasiconvex e (fun x ↦ f x + g x) := by
  have : Nonempty E := ⟨hdom_ne.choose⟩
  have hg_eq : IsEQuasiconvex (zeroErrorBifunction E) g :=
    QuasiconvexOn.isEQuasiconvex hg isErrorBifunction_zero
      (fun _ _ _ _ ↦ by simp [EReal.zero_ne_top])
  have hsum := hf.add_of_comonotone hg_eq hf_bot hg_bot hdom_ne hcomo
  exact hsum.mono_error hf.isErrorBifunction
    (fun x y hx hy ↦ by
      have hfx : f x ≠ ⊤ := fun h ↦ hx (by rw [h, EReal.top_add_of_ne_bot (hg_bot x)])
      have hfy : f y ≠ ⊤ := fun h ↦ hy (by rw [h, EReal.top_add_of_ne_bot (hg_bot y)])
      exact hf.dom_ne_top hfx hfy)
    (fun x y ↦ by simp [addErrorBifunction_apply])

end Proposition6

/-! ### Proposition 8 and Proposition 10 -/

section Propositions8And10

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Proposition 8(b) (`\label{fornot:eqcx}`, `AL-2026.tex:419-423`): if `f` is $e$-quasiconvex
and `f x₁ = 0 = f x₂`, then `limsup_{t → 0⁺} t⁻¹ * f(t x₁ + (1 - t) x₂) ≤ e x₁ x₂`. -/
theorem limsup_le_of_isEQuasiconvex {e : E → E → EReal} {f : E → EReal}
    (hf : IsEQuasiconvex e f) {x₁ x₂ : E}
    (hx₁ : f x₁ = 0) (hx₂ : f x₂ = 0) (hbot : ∀ z : E, f z ≠ ⊥) :
    Filter.limsup (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * f (t • x₁ + (1 - t) • x₂))
      (nhdsWithin 0 (Set.Ioi 0)) ≤ e x₁ x₂ := by
  have he_top : e x₁ x₂ ≠ ⊤ := hf.dom_ne_top (by simp [hx₁]) (by simp [hx₂])
  have he_nonneg : 0 ≤ e x₁ x₂ := hf.isErrorBifunction.nonneg x₁ x₂
  set re := (e x₁ x₂).toReal
  have hre : 0 ≤ re := EReal.toReal_nonneg he_nonneg
  have he_eq : e x₁ x₂ = (re : EReal) :=
    (EReal.coe_toReal he_top (hf.isErrorBifunction.ne_bot x₁ x₂)).symm
  refine Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hstep := hf.ineq (x := x₁) (y := x₂) ht.1 ht.2
  rw [hx₁, hx₂, max_self, zero_add, he_eq, ← EReal.coe_mul] at hstep
  have hz_top : f (t • x₁ + (1 - t) • x₂) ≠ ⊤ := (lt_of_le_of_lt hstep (EReal.coe_lt_top _)).ne
  set rz := (f (t • x₁ + (1 - t) • x₂)).toReal
  have hfz : f (t • x₁ + (1 - t) • x₂) = (rz : EReal) :=
    (EReal.coe_toReal hz_top (hbot _)).symm
  rw [hfz, EReal.coe_le_coe_iff] at hstep
  rw [hfz, ← EReal.coe_mul, he_eq, EReal.coe_le_coe_iff]
  have hmul : t⁻¹ * rz ≤ (1 - t) * re := by
    calc
      t⁻¹ * rz ≤ t⁻¹ * (t * (1 - t) * re) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 ht.1.le)
      _ = (1 - t) * re := by field_simp [ht.1.ne']
  have h1t : 1 - t ≤ 1 := by linarith [ht.1]
  nlinarith

/-- Proposition 8(a) (`\label{fornot:eqcx}`, `AL-2026.tex:413-417`): if `f` vanishes at two
points `x₁, x₂` and `limsup_{t → 0⁺} t⁻¹ * f(t x₁ + (1 - t) x₂) = +∞`, then `f` is not
$e$-quasiconvex for any error bifunction `e`. -/
theorem not_exists_isEQuasiconvex_of_limsup_eq_top {f : E → EReal} {x₁ x₂ : E}
    (hx₁ : f x₁ = 0) (hx₂ : f x₂ = 0) (hbot : ∀ z : E, f z ≠ ⊥)
    (hlim : Filter.limsup (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * f (t • x₁ + (1 - t) • x₂))
      (nhdsWithin 0 (Set.Ioi 0)) = ⊤) :
    ¬ ∃ e : E → E → EReal, IsEQuasiconvex e f := by
  rintro ⟨e, he⟩
  have hle := limsup_le_of_isEQuasiconvex he hx₁ hx₂ hbot
  rw [hlim] at hle
  exact he.dom_ne_top (by simp [hx₁]) (by simp [hx₂]) (top_le_iff.1 hle)

/-- Proposition 10 (`\label{char:eqcx}`, `AL-2026.tex:446-448`): a proper function `f` on a real
normed space is $e$-convex if and only if `f + x*` is $e$-quasiconvex for every continuous
linear functional `x*`. -/
theorem isEConvex_iff_forall_add_dual_isEQuasiconvex
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : F → F → EReal} {f : F → EReal}
    (hproper : TauCeti.IsProper f) :
    IsEConvex e f ↔
      ∀ xStar : StrongDual ℝ F, IsEQuasiconvex e (fun x ↦ f x + (xStar x : EReal)) := by
  constructor
  · intro hf xStar
    have hdom : ∀ x y : F,
        f x + (xStar x : EReal) ≠ ⊤ → f y + (xStar y : EReal) ≠ ⊤ → e x y ≠ ⊤ := by
      intro x y hx hy
      have hfx : f x ≠ ⊤ := fun h ↦ hx (by rw [h, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
      have hfy : f y ≠ ⊤ := fun h ↦ hy (by rw [h, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
      exact hf.dom_ne_top hfx hfy
    have heconv_pert : IsEConvex e (fun x ↦ f x + (xStar x : EReal)) := by
      refine isEConvex_iff.2 ⟨hf.isErrorBifunction, hdom, fun x y t ht0 ht1 ↦ ?_⟩
      have h1t : 0 < 1 - t := sub_pos.2 ht1
      have herr_nonneg : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * e x y :=
        mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le h1t.le)) (hf.isErrorBifunction.nonneg x y)
      have herr_ne_bot : ((t * (1 - t) : ℝ) : EReal) * e x y ≠ ⊥ :=
        ne_bot_of_le_ne_bot (by simp) herr_nonneg
      by_cases hx : f x = ⊤
      · have hy_bot : ((1 - t : ℝ) : EReal) * (f y + (xStar y : EReal)) ≠ ⊥ := by
          refine (EReal.mul_ne_bot ((1 - t : ℝ) : EReal) _).2 ?_
          refine ⟨Or.inl (EReal.coe_ne_bot _), Or.inr ?_,
            Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 h1t.le)⟩
          exact EReal.add_ne_bot_iff.2 ⟨hproper.ne_bot y, EReal.coe_ne_bot _⟩
        rw [hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
          EReal.mul_top_of_pos (EReal.coe_pos.2 ht0),
          EReal.top_add_of_ne_bot hy_bot, EReal.top_add_of_ne_bot herr_ne_bot]
        exact le_top
      · by_cases hy : f y = ⊤
        · have hx_bot : (t : EReal) * (f x + (xStar x : EReal)) ≠ ⊥ := by
            refine (EReal.mul_ne_bot (t : EReal) _).2 ?_
            refine ⟨Or.inl (EReal.coe_ne_bot _), Or.inr ?_,
              Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 ht0.le)⟩
            exact EReal.add_ne_bot_iff.2 ⟨hproper.ne_bot x, EReal.coe_ne_bot _⟩
          rw [hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
            EReal.mul_top_of_pos (EReal.coe_pos.2 h1t),
            EReal.add_top_of_ne_bot hx_bot, EReal.top_add_of_ne_bot herr_ne_bot]
          exact le_top
        · have hbase := hf.ineq (x := x) (y := y) ht0 ht1
          have hlin : (xStar (t • x + (1 - t) • y) : EReal) =
              (t : EReal) * (xStar x : EReal) + ((1 - t : ℝ) : EReal) * (xStar y : EReal) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
              EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
          rw [hlin]
          have hadd := add_le_add_left hbase
            ((t : EReal) * (xStar x : EReal) + ((1 - t : ℝ) : EReal) * (xStar y : EReal))
          set rx := (f x).toReal; set ry := (f y).toReal
          have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx (hproper.ne_bot x)).symm
          have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy (hproper.ne_bot y)).symm
          rw [hfx, hfy] at hadd ⊢
          have hrearr :
              (t : EReal) * (rx : EReal) + ((1 - t : ℝ) : EReal) * (ry : EReal) +
                ((t * (1 - t) : ℝ) : EReal) * e x y +
                ((t : EReal) * (xStar x : EReal) + ((1 - t : ℝ) : EReal) * (xStar y : EReal)) =
              (t : EReal) * ((rx : EReal) + (xStar x : EReal)) +
                ((1 - t : ℝ) : EReal) * ((ry : EReal) + (xStar y : EReal)) +
                ((t * (1 - t) : ℝ) : EReal) * e x y := by
            simp only [← EReal.coe_mul, ← EReal.coe_add]
            rw [add_assoc ((t * rx + (1 - t) * ry : ℝ) : EReal),
              add_comm (((t * (1 - t) : ℝ) : EReal) * e x y), ← add_assoc, ← EReal.coe_add]
            congr 2
            ring
          rwa [hrearr] at hadd
    exact heconv_pert.isEQuasiconvex (fun x ↦
      EReal.add_ne_bot_iff.2 ⟨hproper.ne_bot x, EReal.coe_ne_bot _⟩)
  · intro hall
    have herr : IsErrorBifunction e := (hall 0).isErrorBifunction
    have hdom : ∀ x y : F, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤ := by
      intro x y hx hy
      exact (hall 0).dom_ne_top (by simpa using hx) (by simpa using hy)
    refine isEConvex_iff.2 ⟨herr, hdom, fun x y t ht0 ht1 ↦ ?_⟩
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    have herr_nonneg : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * e x y :=
      mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le h1t.le)) (herr.nonneg x y)
    have herr_ne_bot : ((t * (1 - t) : ℝ) : EReal) * e x y ≠ ⊥ :=
      ne_bot_of_le_ne_bot (by simp) herr_nonneg
    by_cases hx : f x = ⊤
    · have hy_bot : ((1 - t : ℝ) : EReal) * f y ≠ ⊥ := by
        refine (EReal.mul_ne_bot ((1 - t : ℝ) : EReal) (f y)).2 ?_
        exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot y),
          Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 h1t.le)⟩
      rw [hx, EReal.mul_top_of_pos (EReal.coe_pos.2 ht0),
        EReal.top_add_of_ne_bot hy_bot, EReal.top_add_of_ne_bot herr_ne_bot]
      exact le_top
    · by_cases hy : f y = ⊤
      · have hx_bot : (t : EReal) * f x ≠ ⊥ := by
          refine (EReal.mul_ne_bot (t : EReal) (f x)).2 ?_
          exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot x),
            Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 ht0.le)⟩
        rw [hy, EReal.mul_top_of_pos (EReal.coe_pos.2 h1t),
          EReal.add_top_of_ne_bot hx_bot, EReal.top_add_of_ne_bot herr_ne_bot]
        exact le_top
      · set rx := (f x).toReal; set ry := (f y).toReal
        have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx (hproper.ne_bot x)).symm
        have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy (hproper.ne_bot y)).symm
        have hexists_dual : ∃ xStar : StrongDual ℝ F, xStar (y - x) = rx - ry := by
          by_cases hyx : y - x = 0
          · obtain rfl := sub_eq_zero.1 hyx
            exact ⟨0, by simp [rx, ry]⟩
          · obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℝ (y - x) (norm_ne_zero_iff.2 hyx)
            refine ⟨((rx - ry) / ‖y - x‖) • φ, ?_⟩
            simp only [smul_apply, smul_eq_mul, hφ, RCLike.ofReal_real_eq_id, id_eq]
            field_simp [norm_ne_zero_iff.2 hyx]
        obtain ⟨xStar, hxStar⟩ := hexists_dual
        have hstep := (hall xStar).ineq (x := x) (y := y) ht0 ht1
        have hy_lin : xStar y = xStar x + (rx - ry) := by
          have : y = x + (y - x) := (add_sub_cancel x y).symm
          rw [this, map_add, hxStar]
        have heq_vals : f x + (xStar x : EReal) = f y + (xStar y : EReal) := by
          rw [hfx, hfy, hy_lin, ← EReal.coe_add, ← EReal.coe_add]
          congr 1; ring
        rw [heq_vals, max_self] at hstep
        have he_eq : e x y = ((e x y).toReal : EReal) :=
          (EReal.coe_toReal (hdom x y hx hy) (herr.ne_bot x y)).symm
        have hz_lin : xStar (t • x + (1 - t) • y) = xStar x + (1 - t) * (rx - ry) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy_lin]; ring
        rw [hfy, hy_lin, he_eq, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add] at hstep
        have hz_top : f (t • x + (1 - t) • y) ≠ ⊤ := by
          intro htop
          rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hstep
          exact (lt_of_le_of_lt hstep (EReal.coe_lt_top _)).ne rfl
        set rz := (f (t • x + (1 - t) • y)).toReal
        have hfz : f (t • x + (1 - t) • y) = (rz : EReal) :=
          (EReal.coe_toReal hz_top (hproper.ne_bot _)).symm
        rw [hfz, hz_lin, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
        rw [hfz, hfx, hfy, he_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith

end Propositions8And10

end Papers.arxiv_2602_12455
