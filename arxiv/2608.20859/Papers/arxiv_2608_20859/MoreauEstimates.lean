module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tao, "Counterexamples to Whole-Sequence
   Convergence of Variable-Smoothing Full-Splitting Methods", arXiv:2608.20859,
   https://arxiv.org/abs/2608.20859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Standing Assumptions, Smoothed Potential, and Uniform Moreau Estimates

This module formalizes Section 2's standing assumptions, limiting lifted stationarity, the
smoothed potential function $\Psi$, and Appendix A's uniform Moreau envelope estimates
(`uniform_moreau_estimates`) for the structured fractional optimization problem in
Min Tao, *Counterexamples to Whole-Sequence Convergence of Variable-Smoothing Full-Splitting
Methods*, `arXiv:2608.20859`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_20859.StandingAssumption`: standing structural, convexity, smoothness,
  positivity, and subgradient boundedness assumptions on `(S, A, K, g, f, h, L_h, ℓ)`.
- `Papers.arxiv_2608_20859.IsLimitingLiftedStationary`: limiting lifted stationarity predicate
  and normal-cone / scaled-stationarity equivalences.
- `Papers.arxiv_2608_20859.smoothedPotential`,
  `Papers.arxiv_2608_20859.smoothedPotentialReal`: extended-real and real smoothed potential
  functions, Moreau envelope dual representation, smoothing-parameter comparison, quadratic descent
  of `h` on `S`, and smoothness of `x ↦ (TauCeti.moreauYosida g γ (A x)).toReal`.
- `Papers.arxiv_2608_20859.uniform_moreau_estimates`: uniform Moreau gradient, proximal step,
  envelope gap, and Lipschitz estimates on `A '' S`.
- Continuity, compact subdifferential boundedness, and sequential graph-closedness helpers on
  `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

Anchored to `FGCounter20260827f.tex` (Section 2 and Appendix A):

- `\label{ass:standing}`: `StandingAssumption` and remark/projection helpers.
- `\label{def:limiting-lifted-stationarity}`: `IsLimitingLiftedStationary` and equivalences.
- `\label{eq:Psi}`: `smoothedPotential`, `smoothedPotentialReal`, dual identity, smoothing
  monotonicity, `h_descent_on_S`, and `moreau_comp_linear_smoothness`.
- `\label{lem:uniform-moreau-estimates}` (and `\label{appA}`): `uniform_moreau_estimates`
  and componentwise bounds.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2608_20859

/-! ### Standing assumptions and basic domain/subdifferential helpers -/

section StandingAssumptions

/-- Standing assumptions for the structured fractional optimization problem
$\min_{x \in \mathcal{S}} \frac{g(Ax) + h(x)}{f(Kx)}$. -/
structure StandingAssumption {n p s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (f : EuclideanSpace ℝ (Fin p) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (L_h ℓ : ℝ) : Prop where
  S_nonempty : S.Nonempty
  S_convex : Convex ℝ S
  S_compact : IsCompact S
  A_ne_zero : A ≠ 0
  K_ne_zero : K ≠ 0
  g_proper : VariationalAnalysis.IsProperPotential g
  g_convex : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2}
  g_lsc : LowerSemicontinuous g
  f_proper : VariationalAnalysis.IsProperPotential f
  f_convex : Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | f q.1 ≤ q.2}
  f_lsc : LowerSemicontinuous f
  L_h_nonneg : 0 ≤ L_h
  h_smooth_nbhd : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
    (∀ x ∈ U, HasGradientAt h (gradient h x) x) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖gradient h x - gradient h y‖ ≤ L_h * ‖x - y‖)
  K_image_subset_interior : K '' S ⊆ interior {z | f z ≠ ⊤}
  f_pos_on_KS : ∀ x ∈ S, (0 : EReal) < f (K x)
  S_inter_dom_g_nonempty : (S ∩ A ⁻¹' {w | g w ≠ ⊤}).Nonempty
  inf_numer_pos : (0 : EReal) < ⨅ x : S, (g (A x.1) + (h x.1 : EReal))
  A_image_subset_dom_subdiff :
    ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty
  ell_pos : 0 < ℓ
  dist_subdiff_le : ∀ x ∈ S,
    Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
      (TauCeti.subdifferential (innerₗ _) g (A x)) ≤ ℓ

section SubdifferentialHelpers

/-- Any function `g : E → EReal` with nonempty subdifferential at `w` is finite at `w`. -/
theorem ne_bot_and_ne_top_of_nonempty_subdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : E → EReal} {w : E}
    (hne : (TauCeti.subdifferential (innerₗ E) g w).Nonempty) :
    g w ≠ ⊥ ∧ g w ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hne
  exact ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hv,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv⟩

/-- For a real inner product space, the subdifferential `TauCeti.subdifferential (innerₗ E) g w`
is closed and convex. -/
theorem isClosed_and_convex_subdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E → EReal) (w : E) :
    IsClosed (TauCeti.subdifferential (innerₗ E) g w) ∧
      Convex ℝ (TauCeti.subdifferential (innerₗ E) g w) := by
  refine ⟨TauCeti.isClosed_subdifferential (innerₗ E) (fun x ↦ ?_) g w,
    TauCeti.convex_subdifferential (innerₗ E) g w⟩
  convert (continuous_const.inner continuous_id : Continuous fun y : E ↦ ⟪x, y⟫_ℝ) using 1
  ext y
  exact (innerₗ_apply_apply x y).symm

/-- Existence of a minimum-norm subgradient via `Optimization.metricProj` onto `∂g(w)`. -/
theorem exists_mem_subdifferential_norm_eq_infDist {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : E → EReal} {w : E}
    (hne : (TauCeti.subdifferential (innerₗ E) g w).Nonempty) :
    ∃ v ∈ TauCeti.subdifferential (innerₗ E) g w,
      ‖v‖ = Metric.infDist (0 : E) (TauCeti.subdifferential (innerₗ E) g w) := by
  set D := TauCeti.subdifferential (innerₗ E) g w
  obtain ⟨hDcl, hDconv⟩ := isClosed_and_convex_subdifferential g w
  set v := Optimization.metricProj D 0
  have hv : v ∈ D := Optimization.metricProj_mem hne hDcl hDconv 0
  have hle : ∀ y ∈ D, ‖v‖ ≤ ‖y‖ := fun y hy ↦ by
    have hvi := Optimization.inner_sub_metricProj_le_zero hne hDcl hDconv 0 hy
    change ⟪0 - v, y - v⟫_ℝ ≤ 0 at hvi
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hvi
    have hinner : ‖v‖ ^ 2 ≤ ⟪v, y⟫_ℝ := by linarith
    have hcs : ‖v‖ ^ 2 ≤ ‖v‖ * ‖y‖ := hinner.trans (real_inner_le_norm v y)
    rcases (norm_nonneg v).eq_or_lt with hv0 | hvpos
    · rw [← hv0]; exact norm_nonneg y
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hcs) hvpos
  refine ⟨v, hv, le_antisymm ?_ ?_⟩
  · rw [← dist_zero_left v]
    refine (Metric.le_infDist ⟨v, hv⟩).2 fun y hy ↦ ?_
    simpa only [dist_zero_left] using hle y hy
  · rw [← dist_zero_left v]
    exact Metric.infDist_le_dist_of_mem hv

/-- Existence of a minimum-norm subgradient bounded by `ℓ` when `Metric.infDist 0 (∂g(w)) ≤ ℓ`. -/
theorem exists_mem_subdifferential_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : E → EReal} {w : E} {ℓ : ℝ}
    (hne : (TauCeti.subdifferential (innerₗ E) g w).Nonempty)
    (hdist : Metric.infDist (0 : E) (TauCeti.subdifferential (innerₗ E) g w) ≤ ℓ) :
    ∃ v ∈ TauCeti.subdifferential (innerₗ E) g w,
      ‖v‖ = Metric.infDist (0 : E) (TauCeti.subdifferential (innerₗ E) g w) ∧ ‖v‖ ≤ ℓ := by
  obtain ⟨v, hv, hnorm⟩ := exists_mem_subdifferential_norm_eq_infDist hne
  exact ⟨v, hv, hnorm, hnorm.le.trans hdist⟩

/-- Under `A(S) ⊆ dom(∂g)`, we have `S ⊆ A ⁻¹' {w | g w ≠ ⊤}` and hence
`S ∩ A ⁻¹' {w | g w ≠ ⊤} = S`. -/
theorem inter_preimage_dom_eq_self {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    (hdom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty) :
    S ∩ A ⁻¹' {w | g w ≠ ⊤} = S := by
  ext x
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
  exact (ne_bot_and_ne_top_of_nonempty_subdifferential (hdom x hx)).2

/-- Lower bound on `(g (A x)).toReal + h x` over `S` from positivity of the extended-real
infimum `⨅ x : S, (g (A x.1) + (h x.1 : EReal))` when `g ∘ A` is finite on `S`. -/
theorem exists_pos_le_toReal_add_of_iInf_pos {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hSne : S.Nonempty) (hg_bot : ∀ w, g w ≠ ⊥) (hg_top : ∀ x ∈ S, g (A x) ≠ ⊤)
    (hinf : (0 : EReal) < ⨅ x : S, (g (A x.1) + (h x.1 : EReal))) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ (g (A x)).toReal + h x := by
  set c : EReal := ⨅ x : S, (g (A x.1) + (h x.1 : EReal))
  obtain ⟨x₀, hx₀⟩ := hSne
  have hc_bot : c ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hinf)
  have hc_lt_top : c < ⊤ := by
    have hle : c ≤ g (A x₀) + (h x₀ : EReal) :=
      iInf_le (fun x : S ↦ g (A x.1) + (h x.1 : EReal)) ⟨x₀, hx₀⟩
    have hfin : g (A x₀) + (h x₀ : EReal) = (((g (A x₀)).toReal + h x₀ : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal (hg_top x₀ hx₀) (hg_bot (A x₀))]
      rw [EReal.coe_add]
    exact lt_of_le_of_lt (hle.trans_eq hfin) (EReal.coe_lt_top _)
  have hc_eq : (c.toReal : EReal) = c := EReal.coe_toReal hc_lt_top.ne hc_bot
  refine ⟨c.toReal, EReal.coe_lt_coe_iff.1 (by simpa only [hc_eq, EReal.coe_zero] using hinf),
    fun x hx ↦ ?_⟩
  have hle : c ≤ g (A x) + (h x : EReal) :=
    iInf_le (fun y : S ↦ g (A y.1) + (h y.1 : EReal)) ⟨x, hx⟩
  conv_lhs at hle => rw [← hc_eq]
  conv_rhs at hle => rw [← EReal.coe_toReal (hg_top x hx) (hg_bot (A x))]
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

end SubdifferentialHelpers

/-! ### Continuity, boundedness, and graph-closedness helpers -/

section ConvexContinuityAndClosedness

/-- On a finite-dimensional normed real space, a convex extended-real function avoiding `⊥` has
continuous real representative on any subset contained in the interior of its effective domain. -/
theorem continuousOn_toReal_of_subset_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hbot : ∀ z, f z ≠ ⊥) (hconv : Convex ℝ {q : E × ℝ | f q.1 ≤ q.2})
    {C : Set E} (hsub : C ⊆ interior {z | f z ≠ ⊤}) :
    ContinuousOn (fun z ↦ (f z).toReal) C :=
  (TauCeti.convexOn_toReal hconv hbot).continuousOn_interior.mono hsub

/-- On `EuclideanSpace ℝ (Fin p)`, a convex extended-real function avoiding `⊥` has bounded
subdifferential image over any compact subset `C ⊆ interior {z | f z ≠ ⊤}`. -/
theorem bounded_subdifferential_on_compact_interior {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    (hbot : ∀ z, f z ≠ ⊥)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | f q.1 ≤ q.2})
    {C : Set (EuclideanSpace ℝ (Fin p))} (hC : IsCompact C)
    (hsub : C ⊆ interior {z | f z ≠ ⊤}) :
    ∃ R : ℝ, ∀ z ∈ C, ∀ y ∈ TauCeti.subdifferential (innerₗ _) f z, ‖y‖ ≤ R :=
  TauCeti.exists_norm_le_of_mem_subdifferential hconv hbot hC hsub

/-- On `EuclideanSpace ℝ (Fin p)`, the subgradient image `⋃ z ∈ C, ∂f(z)` of a compact subset
`C ⊆ interior {z | f z ≠ ⊤}` is compact (and hence bounded). -/
theorem isCompact_subgradientImage_on_compact_interior {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    (hbot : ∀ z, f z ≠ ⊥)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | f q.1 ≤ q.2})
    {C : Set (EuclideanSpace ℝ (Fin p))} (hC : IsCompact C)
    (hsub : C ⊆ interior {z | f z ≠ ⊤}) :
    IsCompact (TauCeti.subgradientImage (innerₗ _) f C) :=
  TauCeti.isCompact_subgradientImage hconv hbot hC hsub

/-- Positive lower and upper real bounds on `(f (K x)).toReal` over compact nonempty `S`
when `K '' S ⊆ interior {z | f z ≠ ⊤}` and `0 < f (K x)` on `S`. -/
theorem exists_bounds_toReal_comp_on_compact {n p : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | f q.1 ≤ q.2})
    (hKint : K '' S ⊆ interior {z | f z ≠ ⊤})
    (hf_pos : ∀ x ∈ S, (0 : EReal) < f (K x)) :
    ∃ m_f M_f : ℝ, 0 < m_f ∧ ∀ x ∈ S, m_f ≤ (f (K x)).toReal ∧ (f (K x)).toReal ≤ M_f := by
  have hcont_im : ContinuousOn (fun z ↦ (f z).toReal) (K '' S) :=
    continuousOn_toReal_of_subset_interior hf_prop.ne_bot hf_conv hKint
  have hcont : ContinuousOn (fun x ↦ (f (K x)).toReal) S :=
    hcont_im.comp K.continuous.continuousOn (mapsTo_image K S)
  obtain ⟨x_min, hx_min, hmin⟩ := hScomp.exists_isMinOn hSne hcont
  obtain ⟨x_max, hx_max, hmax⟩ := hScomp.exists_isMaxOn hSne hcont
  have hx_min_top : f (K x_min) ≠ ⊤ := interior_subset (hKint (mem_image_of_mem K hx_min))
  have hpos_min : 0 < (f (K x_min)).toReal := by
    have hlt := hf_pos x_min hx_min
    rwa [← EReal.coe_toReal hx_min_top (hf_prop.ne_bot _), ← EReal.coe_zero,
      EReal.coe_lt_coe_iff] at hlt
  exact ⟨(f (K x_min)).toReal, (f (K x_max)).toReal, hpos_min,
    fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-- Sequential closedness of the Hilbert subdifferential graph for any proper, lower
semicontinuous extended-real functional `φ : E → EReal`. -/
theorem mem_subdifferential_of_tendsto {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → EReal} (hφ_prop : VariationalAnalysis.IsProperPotential φ)
    (hφ_lsc : LowerSemicontinuous φ) {xseq yseq : ℕ → E} {x y : E}
    (hx : Tendsto xseq atTop (𝓝 x)) (hy : Tendsto yseq atTop (𝓝 y))
    (hsub : ∀ k, yseq k ∈ TauCeti.subdifferential (innerₗ E) φ (xseq k)) :
    y ∈ TauCeti.subdifferential (innerₗ E) φ x := by
  have hbot : ∀ z, φ z ≠ ⊥ := hφ_prop.ne_bot
  have hlim (z : E) (hz : φ z ≠ ⊤) (r : ℝ) (hr : (r : EReal) < φ x) :
      r + ⟪z - x, y⟫_ℝ ≤ (φ z).toReal := by
    have hev : ∀ᶠ k in atTop, (r : EReal) < φ (xseq k) :=
      hx.eventually ((hφ_lsc.isOpen_preimage (r : EReal)).mem_nhds hr)
    refine le_of_tendsto (tendsto_const_nhds.add ((tendsto_const_nhds.sub hx).inner hy))
      (hev.mono fun k hk ↦ ?_)
    have hn_eq : (r : EReal) < (((φ (xseq k)).toReal : ℝ) : EReal) := by
      rwa [EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (hsub k))
        (hbot (xseq k))]
    have hn' : r < (φ (xseq k)).toReal := EReal.coe_lt_coe_iff.1 hn_eq
    have hs := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hsub k) hz
    rw [innerₗ_apply_apply] at hs
    linarith
  have hx_top : φ x ≠ ⊤ := fun htop ↦ by
    obtain ⟨z₀, hz₀⟩ := hφ_prop.exists_ne_top
    linarith [hlim z₀ hz₀ ((φ z₀).toReal - ⟪z₀ - x, y⟫_ℝ + 1) (htop ▸ EReal.coe_lt_top _)]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hx_top).2
    fun z hz ↦ ?_
  rw [innerₗ_apply_apply]
  by_contra! hgt
  let ε : ℝ := ((φ x).toReal + ⟪z - x, y⟫_ℝ - (φ z).toReal) / 2
  have hr : (((φ x).toReal - ε : ℝ) : EReal) < φ x :=
    (EReal.coe_lt_coe_iff.2 (by dsimp only [ε]; linarith)).trans_eq
      (EReal.coe_toReal hx_top (hbot x))
  have hc := hlim z hz ((φ x).toReal - ε) hr
  dsimp only [ε] at hc
  linarith

/-- Sequential closedness of `Optimization.normalCone S` for closed `S`. -/
theorem mem_normalCone_of_tendsto {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : IsClosed S) {xseq ξseq : ℕ → E} {x ξ : E}
    (hx : Tendsto xseq atTop (𝓝 x)) (hξ : Tendsto ξseq atTop (𝓝 ξ))
    (hmem : ∀ k, ξseq k ∈ Optimization.normalCone S (xseq k)) :
    ξ ∈ Optimization.normalCone S x := by
  refine ⟨hS.mem_of_tendsto hx (Eventually.of_forall fun k ↦ (hmem k).1), fun y hy ↦ ?_⟩
  have htend : Tendsto (fun k ↦ ⟪ξseq k, y - xseq k⟫_ℝ) atTop (𝓝 ⟪ξ, y - x⟫_ℝ) :=
    hξ.inner (tendsto_const_nhds.sub hx)
  exact le_of_tendsto htend (Eventually.of_forall fun k ↦ (hmem k).2 y hy)

end ConvexContinuityAndClosedness

section StandingAssumptionCorollaries

variable {n p s : ℕ}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
  {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {g : EuclideanSpace ℝ (Fin s) → EReal}
  {f : EuclideanSpace ℝ (Fin p) → EReal}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {L_h ℓ : ℝ}

/-- Under `StandingAssumption`, `S` is closed. -/
theorem StandingAssumption.S_isClosed (hAss : StandingAssumption S A K g f h L_h ℓ) :
    IsClosed S :=
  hAss.S_compact.isClosed

/-- Under `StandingAssumption`, `g (A x)` is finite (`≠ ⊥` and `≠ ⊤`) for every `x ∈ S`. -/
theorem StandingAssumption.g_finite_on_S (hAss : StandingAssumption S A K g f h L_h ℓ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    g (A x) ≠ ⊥ ∧ g (A x) ≠ ⊤ :=
  ne_bot_and_ne_top_of_nonempty_subdifferential (hAss.A_image_subset_dom_subdiff x hx)

/-- Under `StandingAssumption`, `S ∩ A ⁻¹' {w | g w ≠ ⊤} = S` (realizing the paper's remark). -/
theorem StandingAssumption.S_inter_dom_g_eq_self
    (hAss : StandingAssumption S A K g f h L_h ℓ) :
    S ∩ A ⁻¹' {w | g w ≠ ⊤} = S :=
  inter_preimage_dom_eq_self hAss.A_image_subset_dom_subdiff

/-- Under `StandingAssumption`, there exists `m > 0` such that `m ≤ (g (A x)).toReal + h x`
for all `x ∈ S`. -/
theorem StandingAssumption.exists_pos_le_toReal_add
    (hAss : StandingAssumption S A K g f h L_h ℓ) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ (g (A x)).toReal + h x :=
  exists_pos_le_toReal_add_of_iInf_pos hAss.S_nonempty hAss.g_proper.ne_bot
    (fun _ hx ↦ (hAss.g_finite_on_S hx).2) hAss.inf_numer_pos

/-- Under `StandingAssumption`, `f (K x)` is finite for all `x ∈ S` and bounded between
constants `0 < m_f ≤ (f (K x)).toReal ≤ M_f`. -/
theorem StandingAssumption.exists_bounds_toReal_f_comp
    (hAss : StandingAssumption S A K g f h L_h ℓ) :
    ∃ m_f M_f : ℝ, 0 < m_f ∧ ∀ x ∈ S, m_f ≤ (f (K x)).toReal ∧ (f (K x)).toReal ≤ M_f :=
  exists_bounds_toReal_comp_on_compact hAss.S_nonempty hAss.S_compact hAss.f_proper
    hAss.f_convex hAss.K_image_subset_interior hAss.f_pos_on_KS

/-- Under `StandingAssumption`, the subdifferential image `⋃ z ∈ K '' S, ∂f(z)` is bounded. -/
theorem StandingAssumption.exists_norm_le_subdifferential_f
    (hAss : StandingAssumption S A K g f h L_h ℓ) :
    ∃ R_f : ℝ, ∀ x ∈ S, ∀ y ∈ TauCeti.subdifferential (innerₗ _) f (K x), ‖y‖ ≤ R_f := by
  obtain ⟨R_f, hR⟩ := bounded_subdifferential_on_compact_interior hAss.f_proper.ne_bot
    hAss.f_convex (hAss.S_compact.image K.continuous) hAss.K_image_subset_interior
  exact ⟨R_f, fun x hx y hy ↦ hR (K x) (mem_image_of_mem K hx) y hy⟩

/-- Under `StandingAssumption`, `h` is continuous on `S`. -/
theorem StandingAssumption.continuousOn_h (hAss : StandingAssumption S A K g f h L_h ℓ) :
    ContinuousOn h S := by
  obtain ⟨U, -, hSU, hgrad, -⟩ := hAss.h_smooth_nbhd
  exact fun x hx ↦ (hgrad x (hSU hx)).continuousAt.continuousWithinAt

/-- Under `StandingAssumption`, `gradient h` is continuous on `S` and bounded on `S`. -/
theorem StandingAssumption.exists_norm_gradient_h_le
    (hAss : StandingAssumption S A K g f h L_h ℓ) :
    ∃ M_h : ℝ, ∀ x ∈ S, ‖gradient h x‖ ≤ M_h := by
  obtain ⟨U, -, hSU, -, hlip⟩ := hAss.h_smooth_nbhd
  have hcont : ContinuousOn (fun x ↦ ‖gradient h x‖) S := by
    refine continuous_norm.comp_continuousOn ?_
    refine (lipschitzOnWith_iff_norm_sub_le (C := Real.toNNReal L_h)).2 (fun x hx y hy ↦ ?_)
      |>.continuousOn
    simpa [Real.coe_toNNReal L_h hAss.L_h_nonneg] using hlip x (hSU hx) y (hSU hy)
  obtain ⟨x_max, -, hmax⟩ := hAss.S_compact.exists_isMaxOn hAss.S_nonempty hcont
  exact ⟨‖gradient h x_max‖, fun x hx ↦ hmax hx⟩

end StandingAssumptionCorollaries

end StandingAssumptions

/-! ### Limiting lifted stationarity -/

section LimitingLiftedStationarity

/-- A point `x ∈ S ∩ A⁻¹(dom ∂g) ∩ K⁻¹(dom ∂f)` with `f(Kx) > 0` is a
*limiting lifted stationary point* of the structured fractional problem if
`0 ∈ f(Kx) (A* ∂g(Ax) + ∇h(x) + ∂ι_S(x)) - (g(Ax) + h(x)) K* ∂f(Kx)`. -/
def IsLimitingLiftedStationary {n p s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (f : EuclideanSpace ℝ (Fin p) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ S ∧
    (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty ∧
    (TauCeti.subdifferential (innerₗ _) f (K x)).Nonempty ∧
    (0 : EReal) < f (K x) ∧
    ∃ v_g ∈ TauCeti.subdifferential (innerₗ _) g (A x),
      ∃ v_f ∈ TauCeti.subdifferential (innerₗ _) f (K x),
        ∃ ξ ∈ Optimization.erealSubdifferential (Optimization.erealIndicator S) x,
          (f (K x)).toReal • (A.adjoint v_g + gradient h x + ξ) -
            ((g (A x)).toReal + h x) • (K.adjoint v_f) = 0

/-- Definitional unfolding of `IsLimitingLiftedStationary`. -/
theorem isLimitingLiftedStationary_def {n p s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (f : EuclideanSpace ℝ (Fin p) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLimitingLiftedStationary S A K g f h x =
      (x ∈ S ∧
        (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty ∧
        (TauCeti.subdifferential (innerₗ _) f (K x)).Nonempty ∧
        (0 : EReal) < f (K x) ∧
        ∃ v_g ∈ TauCeti.subdifferential (innerₗ _) g (A x),
          ∃ v_f ∈ TauCeti.subdifferential (innerₗ _) f (K x),
            ∃ ξ ∈ Optimization.erealSubdifferential (Optimization.erealIndicator S) x,
              (f (K x)).toReal • (A.adjoint v_g + gradient h x + ξ) -
                ((g (A x)).toReal + h x) • (K.adjoint v_f) = 0) := rfl

/-- Logical equivalence characterizing `IsLimitingLiftedStationary`. -/
@[simp, grind =]
theorem isLimitingLiftedStationary_iff {n p s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsLimitingLiftedStationary S A K g f h x ↔
      x ∈ S ∧
        (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty ∧
        (TauCeti.subdifferential (innerₗ _) f (K x)).Nonempty ∧
        (0 : EReal) < f (K x) ∧
        ∃ v_g ∈ TauCeti.subdifferential (innerₗ _) g (A x),
          ∃ v_f ∈ TauCeti.subdifferential (innerₗ _) f (K x),
            ∃ ξ ∈ Optimization.erealSubdifferential (Optimization.erealIndicator S) x,
              (f (K x)).toReal • (A.adjoint v_g + gradient h x + ξ) -
                ((g (A x)).toReal + h x) • (K.adjoint v_f) = 0 := Iff.rfl

/-- Equivalence expressing `IsLimitingLiftedStationary` via `Optimization.normalCone S x`. -/
theorem isLimitingLiftedStationary_iff_normalCone {n p s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsLimitingLiftedStationary S A K g f h x ↔
      x ∈ S ∧ (0 : EReal) < f (K x) ∧
        ∃ v_g ∈ TauCeti.subdifferential (innerₗ _) g (A x),
          ∃ v_f ∈ TauCeti.subdifferential (innerₗ _) f (K x),
            ∃ ξ ∈ Optimization.normalCone S x,
              (f (K x)).toReal • (A.adjoint v_g + gradient h x + ξ) -
                ((g (A x)).toReal + h x) • (K.adjoint v_f) = 0 := by
  rw [isLimitingLiftedStationary_iff,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone]
  refine ⟨fun ⟨hx, _, _, hfpos, vg, hvg, vf, hvf, ξ, hξ, heq⟩ ↦
      ⟨hx, hfpos, vg, hvg, vf, hvf, ξ, hξ, heq⟩,
    fun ⟨hx, hfpos, vg, hvg, vf, hvf, ξ, hξ, heq⟩ ↦
      ⟨hx, ⟨vg, hvg⟩, ⟨vf, hvf⟩, hfpos, vg, hvg, vf, hvf, ξ, hξ, heq⟩⟩

/-- Scaling from the divided stationarity inclusion
`A* v_g + ∇h(x) + ξ - ((g(Ax) + h(x)) / f(Kx)) K* v_f = 0` with `0 < f(Kx)` to
`IsLimitingLiftedStationary`. -/
theorem isLimitingLiftedStationary_of_sub_eq_zero {n p s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ S) (hfpos : (0 : EReal) < f (K x))
    {v_g : EuclideanSpace ℝ (Fin s)} (hvg : v_g ∈ TauCeti.subdifferential (innerₗ _) g (A x))
    {v_f : EuclideanSpace ℝ (Fin p)} (hvf : v_f ∈ TauCeti.subdifferential (innerₗ _) f (K x))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ Optimization.normalCone S x)
    (heq : A.adjoint v_g + gradient h x + ξ -
      (((g (A x)).toReal + h x) / (f (K x)).toReal) • (K.adjoint v_f) = 0) :
    IsLimitingLiftedStationary S A K g f h x := by
  refine isLimitingLiftedStationary_iff_normalCone.2 ⟨hx, hfpos, v_g, hvg, v_f, hvf, ξ, hξ, ?_⟩
  have hf_top : f (K x) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hvf
  have hf_bot : f (K x) ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ _) hvf
  have hf_real_pos : (0 : ℝ) < (f (K x)).toReal := by
    rwa [← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hfpos
  have hmul := congrArg (fun u ↦ (f (K x)).toReal • u) heq
  rw [smul_zero, smul_sub, smul_smul, mul_div_cancel₀ _ hf_real_pos.ne'] at hmul
  exact hmul

end LimitingLiftedStationarity

/-! ### Smoothed potential function and Moreau smoothness properties -/

section SmoothedPotential

/-- Extended-real smoothed potential function
$\Psi(x, z; \gamma) = \langle z, Ax \rangle - g^*(z) + h(x) + \iota_{\mathcal S}(x)
  - \frac{\gamma}{2}\|z\|^2$. -/
noncomputable def smoothedPotential {n s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin s))
    (γ : ℝ) : EReal :=
  ((⟪z, A x⟫_ℝ + h x - (γ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ _) g z + Optimization.erealIndicator S x

/-- Real-valued smoothed potential function on `S` and `dom g^*`:
$\langle z, Ax \rangle - g^*(z) + h(x) - \frac{\gamma}{2}\|z\|^2$. -/
noncomputable def smoothedPotentialReal {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin s))
    (γ : ℝ) : ℝ :=
  ⟪z, A x⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ _) g z).toReal + h x - (γ / 2) * ‖z‖ ^ 2

/-- Definitional unfolding of `smoothedPotential`. -/
theorem smoothedPotential_def {n s : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin s))
    (γ : ℝ) :
    smoothedPotential S A g h x z γ =
      ((⟪z, A x⟫_ℝ + h x - (γ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ _) g z + Optimization.erealIndicator S x := rfl

/-- Definitional unfolding of `smoothedPotentialReal`. -/
theorem smoothedPotentialReal_def {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → EReal)
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin s))
    (γ : ℝ) :
    smoothedPotentialReal A g h x z γ =
      ⟪z, A x⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ _) g z).toReal +
        h x - (γ / 2) * ‖z‖ ^ 2 := rfl

/-- When `x ∈ S` and `g^*(z)` is finite, `smoothedPotential` coerces from
`smoothedPotentialReal`. -/
theorem smoothedPotential_eq_coe {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin s)} {γ : ℝ}
    (hx : x ∈ S)
    (hz_bot : TauCeti.fenchelConjugate (innerₗ _) g z ≠ ⊥)
    (hz_top : TauCeti.fenchelConjugate (innerₗ _) g z ≠ ⊤) :
    smoothedPotential S A g h x z γ = (smoothedPotentialReal A g h x z γ : EReal) := by
  rw [smoothedPotential_def, smoothedPotentialReal_def, Optimization.erealIndicator_of_mem hx,
    add_zero]
  conv_lhs => rw [← EReal.coe_toReal hz_top hz_bot]
  rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

/-- On a Hilbert space, the dual proximal point `prox_{g^*/γ}(u/γ)` equals the Moreau envelope
gradient `∇g_γ(u)`. -/
theorem proximalOp_fenchelConjugate_eq_gradient_toReal_moreauYosida {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ≥0} (hγ : 0 < γ) (u : H) :
    VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) g) γ⁻¹ ((γ : ℝ)⁻¹ • u) =
      gradient (fun w ↦ (TauCeti.moreauYosida g γ w).toReal) u := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hdecomp := VariationalAnalysis.moreau_decomposition_proximalOp hg_prop hg_conv hg_lsc hγ u
  have hgrad := VariationalAnalysis.gradient_toReal_moreauYosida hg_prop hg_conv hg_lsc hγ u
  have hsub : u - VariationalAnalysis.proximalOp g γ u =
      (γ : ℝ) • VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) g) γ⁻¹
        ((γ : ℝ)⁻¹ • u) := by
    have h1 := congrArg (· - VariationalAnalysis.proximalOp g γ u) hdecomp
    simpa only [add_sub_cancel_left] using h1
  rw [hgrad, hsub, inv_smul_smul₀ hγ_pos.ne']

/-- Dual Moreau envelope identity at `z = prox_{g^*/γ}(u/γ)`:
`⟪z, u⟫_ℝ - (g^*(z)).toReal - (γ / 2) * ‖z‖ ^ 2 = (g_γ(u)).toReal`. -/
theorem inner_sub_toReal_fenchelConjugate_sub_eq_toReal_moreauYosida {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ≥0} (hγ : 0 < γ) (u : H) :
    let z := VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) g) γ⁻¹
      ((γ : ℝ)⁻¹ • u)
    ⟪z, u⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ H) g z).toReal - ((γ : ℝ) / 2) * ‖z‖ ^ 2 =
      (TauCeti.moreauYosida g γ u).toReal := by
  intro z
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hconj := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hg_prop hg_conv hg_lsc
  have hsum := VariationalAnalysis.toReal_moreauYosida_add_fenchelConjugate
    hg_prop hg_conv hg_lsc hγ u
  have hdual := VariationalAnalysis.toReal_moreauYosida_eq hconj.1 hconj.2.1 hconj.2.2
    (inv_pos.2 hγ) ((γ : ℝ)⁻¹ • u)
  change (TauCeti.moreauYosida (TauCeti.fenchelConjugate (innerₗ H) g) γ⁻¹
    ((γ : ℝ)⁻¹ • u)).toReal = (TauCeti.fenchelConjugate (innerₗ H) g z).toReal +
      ‖(γ : ℝ)⁻¹ • u - z‖ ^ 2 / (2 * ((γ⁻¹ : ℝ≥0) : ℝ)) at hdual
  have hnorm : ‖(γ : ℝ)⁻¹ • u - z‖ ^ 2 / (2 * ((γ⁻¹ : ℝ≥0) : ℝ)) =
      ‖u‖ ^ 2 / (2 * (γ : ℝ)) - ⟪z, u⟫_ℝ + ((γ : ℝ) / 2) * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real ((γ : ℝ)⁻¹ • u) z, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hγ_pos.le), mul_pow, real_inner_smul_left,
      real_inner_comm u z, NNReal.coe_inv]
    field_simp [hγ_pos.ne']
  linarith

/-- Dual representation of `smoothedPotentialReal`: at
`z = prox_{g^*/γ}(A x / γ)`, `smoothedPotentialReal A g h x z γ = (g_γ(Ax)).toReal + h(x)`. -/
theorem smoothedPotentialReal_proximalOp_fenchelConjugate {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothedPotentialReal A g h x
      (VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g) γ⁻¹
        ((γ : ℝ)⁻¹ • A x)) (γ : ℝ) =
      (TauCeti.moreauYosida g γ (A x)).toReal + h x := by
  have heq := inner_sub_toReal_fenchelConjugate_sub_eq_toReal_moreauYosida
    hg_prop hg_conv hg_lsc hγ (A x)
  rw [smoothedPotentialReal_def]
  linarith

/-- Dual representation of `smoothedPotential` on `S`: for `x ∈ S` and
`z = prox_{g^*/γ}(A x / γ)`,
`smoothedPotential S A g h x z γ = ((g_γ(Ax)).toReal + h(x) : EReal)`. -/
theorem smoothedPotential_proximalOp_fenchelConjugate {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ≥0} (hγ : 0 < γ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    smoothedPotential S A g h x
      (VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g) γ⁻¹
        ((γ : ℝ)⁻¹ • A x)) (γ : ℝ) =
      (((TauCeti.moreauYosida g γ (A x)).toReal + h x : ℝ) : EReal) := by
  have hconj := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hg_prop hg_conv hg_lsc
  set z := VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ _) g) γ⁻¹
    ((γ : ℝ)⁻¹ • A x)
  have hz_top := VariationalAnalysis.apply_proximalOp_ne_top hconj.1 hconj.2.1 hconj.2.2
    (inv_pos.2 hγ) ((γ : ℝ)⁻¹ • A x)
  rw [smoothedPotential_eq_coe hx (hconj.1.ne_bot z) hz_top,
    smoothedPotentialReal_proximalOp_fenchelConjugate A h hg_prop hg_conv hg_lsc hγ x]

/-- Dual variational upper bound: for any `z` with `g^*(z) ≠ ⊤` and any `γ > 0`,
`⟪z, u⟫_ℝ - (g^*(z)).toReal - (γ / 2) * ‖z‖ ^ 2 ≤ (g_γ(u)).toReal`. -/
theorem inner_sub_toReal_fenchelConjugate_sub_le_toReal_moreauYosida {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ≥0} (hγ : 0 < γ) (u z : H)
    (hz_top : TauCeti.fenchelConjugate (innerₗ H) g z ≠ ⊤) :
    ⟪z, u⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ H) g z).toReal - ((γ : ℝ) / 2) * ‖z‖ ^ 2 ≤
      (TauCeti.moreauYosida g γ u).toReal := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set p := VariationalAnalysis.proximalOp g γ u
  have hp_bot : g p ≠ ⊥ := VariationalAnalysis.apply_proximalOp_ne_bot hg_prop γ u
  have hp_top : g p ≠ ⊤ := VariationalAnalysis.apply_proximalOp_ne_top hg_prop hg_conv hg_lsc hγ u
  have hz_bot : TauCeti.fenchelConjugate (innerₗ H) g z ≠ ⊥ :=
    (VariationalAnalysis.isProperPotential_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc).ne_bot z
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ H) g p z
  rw [innerₗ_apply_apply] at hfy
  conv_lhs at hfy => rw [← EReal.coe_toReal hp_top hp_bot]
  conv_rhs at hfy => rw [← EReal.coe_toReal hz_top hz_bot]
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
  have hsq : 0 ≤ ((γ : ℝ) / 2) * ‖(γ : ℝ)⁻¹ • (u - p) - z‖ ^ 2 := by positivity
  rw [norm_sub_sq_real ((γ : ℝ)⁻¹ • (u - p)) z, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hγ_pos.le), mul_pow, real_inner_smul_left,
    inner_sub_left] at hsq
  have hsimp : ((γ : ℝ) / 2) * (((γ : ℝ)⁻¹) ^ 2 * ‖u - p‖ ^ 2 -
      2 * ((γ : ℝ)⁻¹ * (⟪u, z⟫_ℝ - ⟪p, z⟫_ℝ)) + ‖z‖ ^ 2) =
      ‖u - p‖ ^ 2 / (2 * (γ : ℝ)) - ⟪u, z⟫_ℝ + ⟪p, z⟫_ℝ + ((γ : ℝ) / 2) * ‖z‖ ^ 2 := by
    field_simp [hγ_pos.ne']
    ring
  rw [VariationalAnalysis.toReal_moreauYosida_eq hg_prop hg_conv hg_lsc hγ u]
  linarith [hsimp, real_inner_comm z u]

/-- Upper bound for `smoothedPotentialReal` by the Moreau envelope objective. -/
theorem smoothedPotentialReal_le_toReal_moreauYosida_add {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin s))
    (hz_top : TauCeti.fenchelConjugate (innerₗ _) g z ≠ ⊤) :
    smoothedPotentialReal A g h x z (γ : ℝ) ≤
      (TauCeti.moreauYosida g γ (A x)).toReal + h x := by
  have hle := inner_sub_toReal_fenchelConjugate_sub_le_toReal_moreauYosida
    hg_prop hg_conv hg_lsc hγ (A x) z hz_top
  rw [smoothedPotentialReal_def]
  linarith

/-- Smoothing-parameter comparison for the Moreau envelope:
`g_{γ₂}(u) ≤ g_{γ₁}(u) + ((γ₁ - γ₂) / 2) * ‖∇g_{γ₂}(u)‖ ^ 2` for all `γ₁, γ₂ > 0`. -/
theorem toReal_moreauYosida_le_add_sq_norm_gradient {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ₁ γ₂ : ℝ≥0} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (u : H) :
    (TauCeti.moreauYosida g γ₂ u).toReal ≤
      (TauCeti.moreauYosida g γ₁ u).toReal +
        (((γ₁ : ℝ) - (γ₂ : ℝ)) / 2) *
          ‖gradient (fun w ↦ (TauCeti.moreauYosida g γ₂ w).toReal) u‖ ^ 2 := by
  have hconj := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hg_prop hg_conv hg_lsc
  set z₂ := VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ H) g) γ₂⁻¹
    ((γ₂ : ℝ)⁻¹ • u)
  have hz₂_eq : z₂ = gradient (fun w ↦ (TauCeti.moreauYosida g γ₂ w).toReal) u :=
    proximalOp_fenchelConjugate_eq_gradient_toReal_moreauYosida hg_prop hg_conv hg_lsc hγ₂ u
  have hz₂_top := VariationalAnalysis.apply_proximalOp_ne_top hconj.1 hconj.2.1 hconj.2.2
    (inv_pos.2 hγ₂) ((γ₂ : ℝ)⁻¹ • u)
  have h2 := inner_sub_toReal_fenchelConjugate_sub_eq_toReal_moreauYosida
    hg_prop hg_conv hg_lsc hγ₂ u
  have h1 := inner_sub_toReal_fenchelConjugate_sub_le_toReal_moreauYosida
    hg_prop hg_conv hg_lsc hγ₁ u z₂ hz₂_top
  rw [← hz₂_eq]
  change ⟪z₂, u⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ H) g z₂).toReal -
      ((γ₂ : ℝ) / 2) * ‖z₂‖ ^ 2 = (TauCeti.moreauYosida g γ₂ u).toReal at h2
  linarith

/-- Quadratic descent inequality for `h` on `S`: uses the segment `segment ℝ x y ⊆ S ⊆ U`
via 1D calculus, without requiring convexity of the open neighborhood `U`. -/
theorem h_descent_on_S {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h : ℝ}
    (hS_conv : Convex ℝ S)
    (h_smooth : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ S ⊆ U ∧
      (∀ x ∈ U, HasGradientAt h (gradient h x) x) ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖gradient h x - gradient h y‖ ≤ L_h * ‖x - y‖))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) :
    h y ≤ h x + ⟪gradient h x, y - x⟫_ℝ + (L_h / 2) * ‖y - x‖ ^ 2 := by
  obtain ⟨U, -, hSU, hgrad, hlip⟩ := h_smooth
  let φ : ℝ → ℝ := h ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ h x + t * ⟪gradient h x, y - x⟫_ℝ + L_h * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg : MapsTo (AffineMap.lineMap (k := ℝ) x y) (Icc 0 1) S := hS_conv.mapsTo_lineMap hx hy
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪gradient h (AffineMap.lineMap (k := ℝ) x y t), y - x⟫_ℝ t := fun t ht ↦ by
    have hg := (hgrad _ (hSU (hseg ht))).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
    simpa [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hg
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradient h x, y - x⟫_ℝ + L_h * ‖y - x‖ ^ 2 * t) t :=
    fun t ↦ by
      have hid := (hasDerivAt_id' t).mul_const ⟪gradient h x, y - x⟫_ℝ
      rw [one_mul] at hid
      have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const 2).const_mul
        (L_h * ‖y - x‖ ^ 2)
      rw [show L_h * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L_h * ‖y - x‖ ^ 2 * t by ring] at hcm
      exact (hid.const_add (h x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradient h (AffineMap.lineMap (k := ℝ) x y t), y - x⟫_ℝ ≤
        ⟪gradient h x, y - x⟫_ℝ + L_h * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm (gradient h (AffineMap.lineMap (k := ℝ) x y t) - gradient h x)
      (y - x)
    rw [inner_sub_left] at hcs
    have hl := hlip _ (hSU (hseg (Ico_subset_Icc_self ht))) x (hSU hx)
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hl
    nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = h y := by simp [φ]
  have hB1 : B 1 = h x + ⟪gradient h x, y - x⟫_ℝ + (L_h / 2) * ‖y - x‖ ^ 2 := by
    simp [B]
    ring
  linarith

/-- Gradient formula and Lipschitz smoothness for `x ↦ (g_γ(Ax)).toReal`, with Lipschitz
constant `‖A‖ ^ 2 / γ`. -/
theorem moreau_comp_linear_smoothness {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ≥0} (hγ : 0 < γ) :
    (∀ x : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun z ↦ (TauCeti.moreauYosida g γ (A z)).toReal)
        (A.adjoint (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x))) x) ∧
    (∀ x y : EuclideanSpace ℝ (Fin n),
      ‖A.adjoint (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x)) -
          A.adjoint (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A y))‖ ≤
        (‖A‖ ^ 2 / (γ : ℝ)) * ‖x - y‖) := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hgrad := VariationalAnalysis.hasGradientAt_toReal_moreauYosida
      hg_prop hg_conv hg_lsc hγ (A x)
    rw [← VariationalAnalysis.gradient_toReal_moreauYosida hg_prop hg_conv hg_lsc hγ (A x)]
      at hgrad
    have hcomp := hgrad.hasFDerivAt.comp x A.hasFDerivAt
    have hclm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin s))
        (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x))).comp A =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (A.adjoint (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x))) := by
      ext w
      simp [ContinuousLinearMap.adjoint_inner_left]
    rw [hclm] at hcomp
    exact hasGradientAt_iff_hasFDerivAt.2 hcomp
  · have hlip := VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida
      hg_prop hg_conv hg_lsc hγ
    have h1 := hlip.dist_le_mul (A x) (A y)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, ← map_sub A x y] at h1
    rw [← map_sub A.adjoint]
    calc ‖A.adjoint (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x) -
            gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A y))‖
        ≤ ‖A.adjoint‖ * ‖gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x) -
            gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A y)‖ :=
          A.adjoint.le_opNorm _
      _ ≤ ‖A‖ * ((γ : ℝ)⁻¹ * ‖A (x - y)‖) := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact mul_le_mul_of_nonneg_left h1 (norm_nonneg A)
      _ ≤ ‖A‖ * ((γ : ℝ)⁻¹ * (‖A‖ * ‖x - y‖)) := by
          gcongr
          exact A.le_opNorm (x - y)
      _ = (‖A‖ ^ 2 / (γ : ℝ)) * ‖x - y‖ := by
          rw [div_eq_mul_inv]
          ring

/-- Quadratic descent inequality for `x ↦ (g_γ(Ax)).toReal`. -/
theorem moreau_comp_linear_descent {n s : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s))
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    {γ : ℝ≥0} (hγ : 0 < γ) (x y : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.moreauYosida g γ (A y)).toReal ≤
      (TauCeti.moreauYosida g γ (A x)).toReal +
        ⟪A.adjoint (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x)), y - x⟫_ℝ +
        ((‖A‖ ^ 2 / (γ : ℝ)) / 2) * ‖y - x‖ ^ 2 := by
  obtain ⟨hgrad, hlip⟩ := moreau_comp_linear_smoothness A hg_prop hg_conv hg_lsc hγ
  have hgrad_eq : ∀ z, gradient (fun w ↦ (TauCeti.moreauYosida g γ (A w)).toReal) z =
      A.adjoint (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A z)) :=
    fun z ↦ (hgrad z).gradient
  have hdesc := h_descent_on_S (S := Set.univ) convex_univ
    ⟨Set.univ, isOpen_univ, Subset.rfl,
      fun z _ ↦ (hgrad_eq z).symm ▸ hgrad z,
      fun z _ w _ ↦ (hgrad_eq z).symm ▸ (hgrad_eq w).symm ▸ hlip z w⟩
    (Set.mem_univ x) (Set.mem_univ y)
  rwa [hgrad_eq x] at hdesc

/-- Combined quadratic descent inequality for `x ↦ (g_γ(Ax)).toReal + h x` on `S`. -/
theorem moreau_comp_linear_add_h_descent_on_S {n p s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ : ℝ}
    (hAss : StandingAssumption S A K g f h L_h ℓ)
    {γ : ℝ≥0} (hγ : 0 < γ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) :
    (TauCeti.moreauYosida g γ (A y)).toReal + h y ≤
      (TauCeti.moreauYosida g γ (A x)).toReal + h x +
        ⟪A.adjoint (gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x)) +
            gradient h x, y - x⟫_ℝ +
        ((L_h + ‖A‖ ^ 2 / (γ : ℝ)) / 2) * ‖y - x‖ ^ 2 := by
  have hm := moreau_comp_linear_descent A hAss.g_proper hAss.g_convex hAss.g_lsc hγ x y
  have hh := h_descent_on_S hAss.S_convex hAss.h_smooth_nbhd hx hy
  rw [inner_add_left]
  linarith

end SmoothedPotential

/-! ### Uniform Moreau estimates on A(S) -/

section UniformMoreauEstimates

section ComponentEstimates

variable {n s : ℕ}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
  {g : EuclideanSpace ℝ (Fin s) → EReal}
  {ℓ : ℝ}

/-- Finiteness and `EReal.coe_toReal` equality for `g` at points `w ∈ A '' S` under
`A(S) ⊆ dom(∂g)`. -/
theorem g_ne_bot_and_ne_top_on_image
    (hdom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty)
    {w : EuclideanSpace ℝ (Fin s)} (hw : w ∈ A '' S) :
    g w ≠ ⊥ ∧ g w ≠ ⊤ ∧ ((g w).toReal : EReal) = g w := by
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨hb, ht⟩ := ne_bot_and_ne_top_of_nonempty_subdifferential (hdom x hx)
  exact ⟨hb, ht, EReal.coe_toReal ht hb⟩

/-- Uniform gradient bound `‖∇g_γ(w)‖ ≤ ℓ` for `w ∈ A '' S` and `0 < γ`. -/
theorem norm_gradient_toReal_moreauYosida_le
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hℓ : 0 < ℓ)
    (hdom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty)
    (hdist : ∀ x ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A x)) ≤ ℓ)
    {w : EuclideanSpace ℝ (Fin s)} (hw : w ∈ A '' S) {γ : ℝ≥0} (hγ : 0 < γ) :
    ‖gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) w‖ ≤ ℓ := by
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨v, hv_sub, -, hv_norm⟩ :=
    exists_mem_subdifferential_norm_le (hdom x hx) (hdist x hx)
  set p := VariationalAnalysis.proximalOp g γ (A x)
  set q := gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) (A x)
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hq_eq : q = (γ : ℝ)⁻¹ • (A x - p) :=
    VariationalAnalysis.gradient_toReal_moreauYosida hg_prop hg_conv hg_lsc hγ (A x)
  have hq_sub : q ∈ TauCeti.subdifferential (innerₗ _) g p := by
    rw [hq_eq]
    exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      hg_prop hg_conv hg_lsc hγ (A x)
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ _) hv_sub hq_sub
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hpw : p - A x = -((γ : ℝ) • q) := by
    rw [hq_eq, smul_inv_smul₀ hγ_pos.ne']
    abel
  rw [hpw, inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, neg_le_neg_iff] at hmono
  have hinner : ‖q‖ ^ 2 ≤ ⟪v, q⟫_ℝ := by
    rw [real_inner_comm]
    exact le_of_mul_le_mul_left hmono hγ_pos
  have hcs : ‖q‖ ^ 2 ≤ ‖v‖ * ‖q‖ := hinner.trans (real_inner_le_norm v q)
  rcases (norm_nonneg q).eq_or_lt with hq0 | hqpos
  · rw [← hq0]; exact hℓ.le
  · exact (le_of_mul_le_mul_right (by simpa only [sq] using hcs) hqpos).trans hv_norm

/-- Uniform proximal step bound `‖prox_{γ g}(w) - w‖ ≤ γ * ℓ` for `w ∈ A '' S` and `0 < γ`. -/
theorem norm_proximalOp_sub_le
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hℓ : 0 < ℓ)
    (hdom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty)
    (hdist : ∀ x ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A x)) ≤ ℓ)
    {w : EuclideanSpace ℝ (Fin s)} (hw : w ∈ A '' S) {γ : ℝ≥0} (hγ : 0 < γ) :
    ‖VariationalAnalysis.proximalOp g γ w - w‖ ≤ (γ : ℝ) * ℓ := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hq := VariationalAnalysis.gradient_toReal_moreauYosida hg_prop hg_conv hg_lsc hγ w
  have hpw : VariationalAnalysis.proximalOp g γ w - w =
      -((γ : ℝ) • gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) w) := by
    rw [hq, smul_inv_smul₀ hγ_pos.ne']
    abel
  rw [hpw, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le]
  exact mul_le_mul_of_nonneg_left
    (norm_gradient_toReal_moreauYosida_le hg_prop hg_conv hg_lsc hℓ hdom hdist hw hγ) hγ_pos.le

/-- Uniform Moreau envelope gap `0 ≤ (g w).toReal - (g_γ(w)).toReal ≤ γ * ℓ ^ 2 / 2`
for `w ∈ A '' S` and `0 < γ`. -/
theorem toReal_sub_toReal_moreauYosida_bounds
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hℓ : 0 < ℓ)
    (hdom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty)
    (hdist : ∀ x ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A x)) ≤ ℓ)
    {w : EuclideanSpace ℝ (Fin s)} (hw : w ∈ A '' S) {γ : ℝ≥0} (hγ : 0 < γ) :
    0 ≤ (g w).toReal - (TauCeti.moreauYosida g γ w).toReal ∧
      (g w).toReal - (TauCeti.moreauYosida g γ w).toReal ≤ (γ : ℝ) * ℓ ^ 2 / 2 := by
  obtain ⟨x, hx, rfl⟩ := hw
  obtain ⟨v, hv_sub, -, hv_norm⟩ :=
    exists_mem_subdifferential_norm_le (hdom x hx) (hdist x hx)
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hw_top : g (A x) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hv_sub
  have hm_bot : TauCeti.moreauYosida g γ (A x) ≠ ⊥ :=
    VariationalAnalysis.moreauYosida_ne_bot hg_prop hg_conv hg_lsc hγ (A x)
  have hlow : (TauCeti.moreauYosida g γ (A x)).toReal ≤ (g (A x)).toReal :=
    EReal.toReal_le_toReal (TauCeti.moreauYosida_le_self g γ (A x)) hm_bot hw_top
  refine ⟨sub_nonneg.2 hlow, ?_⟩
  set p := VariationalAnalysis.proximalOp g γ (A x)
  have hp_top : g p ≠ ⊤ :=
    VariationalAnalysis.apply_proximalOp_ne_top hg_prop hg_conv hg_lsc hγ (A x)
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hv_sub hp_top
  rw [innerₗ_apply_apply] at hsub
  have hm_eq := VariationalAnalysis.toReal_moreauYosida_eq hg_prop hg_conv hg_lsc hγ (A x)
  rw [norm_sub_rev (A x) p] at hm_eq
  have hsq : 0 ≤ ‖(p - A x) + (γ : ℝ) • v‖ ^ 2 / (2 * (γ : ℝ)) := by positivity
  rw [norm_add_sq_real (p - A x) ((γ : ℝ) • v), norm_smul, Real.norm_of_nonneg hγ_pos.le,
    mul_pow, real_inner_smul_right] at hsq
  have hdiv : (‖p - A x‖ ^ 2 + 2 * ((γ : ℝ) * ⟪p - A x, v⟫_ℝ) +
      (γ : ℝ) ^ 2 * ‖v‖ ^ 2) / (2 * (γ : ℝ)) =
      ‖p - A x‖ ^ 2 / (2 * (γ : ℝ)) + ⟪p - A x, v⟫_ℝ + (γ : ℝ) * ‖v‖ ^ 2 / 2 := by
    field_simp [hγ_pos.ne']
  rw [hdiv] at hsq
  have hv_sq : ‖v‖ ^ 2 ≤ ℓ ^ 2 := by nlinarith [norm_nonneg v]
  have hmul : (γ : ℝ) * ‖v‖ ^ 2 / 2 ≤ (γ : ℝ) * ℓ ^ 2 / 2 := by gcongr
  linarith

/-- Uniform Lipschitz continuity of `(g ·).toReal` on `A '' S` with constant `ℓ`. -/
theorem abs_toReal_sub_le_of_mem_image
    (hdom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty)
    (hdist : ∀ x ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A x)) ≤ ℓ)
    {u v : EuclideanSpace ℝ (Fin s)} (hu : u ∈ A '' S) (hv : v ∈ A '' S) :
    |(g u).toReal - (g v).toReal| ≤ ℓ * ‖u - v‖ := by
  obtain ⟨xu, hxu, rfl⟩ := hu
  obtain ⟨xv, hxv, rfl⟩ := hv
  obtain ⟨vu, hvu_sub, -, hvu_norm⟩ :=
    exists_mem_subdifferential_norm_le (hdom xu hxu) (hdist xu hxu)
  obtain ⟨vv, hvv_sub, -, hvv_norm⟩ :=
    exists_mem_subdifferential_norm_le (hdom xv hxv) (hdist xv hxv)
  have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hvu_sub
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hvv_sub)
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hvv_sub
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hvu_sub)
  rw [innerₗ_apply_apply] at h1 h2
  have hcs1 : ‖A xv - A xu‖ * ‖vu‖ ≤ ℓ * ‖A xu - A xv‖ := by
    rw [norm_sub_rev (A xv) (A xu), mul_comm]
    exact mul_le_mul_of_nonneg_right hvu_norm (norm_nonneg (A xu - A xv))
  have hcs2 : ‖A xu - A xv‖ * ‖vv‖ ≤ ℓ * ‖A xu - A xv‖ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hvv_norm (norm_nonneg (A xu - A xv))
  have hiu := (abs_le.1 (abs_real_inner_le_norm (A xv - A xu) vu)).1
  have hiv := (abs_le.1 (abs_real_inner_le_norm (A xu - A xv) vv)).1
  exact abs_le.2 ⟨by linarith, by linarith⟩

end ComponentEstimates

/-- **Uniform Moreau envelope and Lipschitz estimates** on $A(\mathcal{S})$:
under properness, convexity, and lower semicontinuity of `g` and subgradient boundedness
(`A(S) ⊆ dom(∂g)` and `dist(0, ∂g(Ax)) ≤ ℓ`), for every `w ∈ A '' S` and every `γ > 0`:
1. `‖∇g_γ(w)‖ ≤ ℓ`;
2. `‖prox_{γ g}(w) - w‖ ≤ γ ℓ`;
3. `0 ≤ g(w) - g_γ(w) ≤ γ ℓ² / 2` (with `g(w)` and `g_γ(w)` finite);
4. `|g(u) - g(v)| ≤ ℓ ‖u - v‖` for all `u, v ∈ A '' S`. -/
theorem uniform_moreau_estimates {n s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {g : EuclideanSpace ℝ (Fin s) → EReal} {ℓ : ℝ}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin s) × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hℓ : 0 < ℓ)
    (hdom : ∀ x ∈ S, (TauCeti.subdifferential (innerₗ _) g (A x)).Nonempty)
    (hdist : ∀ x ∈ S,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin s))
        (TauCeti.subdifferential (innerₗ _) g (A x)) ≤ ℓ) :
    (∀ w ∈ A '' S, ∀ γ : ℝ≥0, 0 < γ →
      g w ≠ ⊥ ∧ g w ≠ ⊤ ∧ ((g w).toReal : EReal) = g w ∧
      ‖gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) w‖ ≤ ℓ ∧
      ‖VariationalAnalysis.proximalOp g γ w - w‖ ≤ (γ : ℝ) * ℓ ∧
      0 ≤ (g w).toReal - (TauCeti.moreauYosida g γ w).toReal ∧
      (g w).toReal - (TauCeti.moreauYosida g γ w).toReal ≤ (γ : ℝ) * ℓ ^ 2 / 2) ∧
    (∀ u ∈ A '' S, ∀ v ∈ A '' S, |(g u).toReal - (g v).toReal| ≤ ℓ * ‖u - v‖) := by
  refine ⟨fun w hw γ hγ ↦ ?_, fun u hu v hv ↦ abs_toReal_sub_le_of_mem_image hdom hdist hu hv⟩
  obtain ⟨hb, ht, hcoe⟩ := g_ne_bot_and_ne_top_on_image hdom hw
  obtain ⟨hgap0, hgap1⟩ :=
    toReal_sub_toReal_moreauYosida_bounds hg_prop hg_conv hg_lsc hℓ hdom hdist hw hγ
  exact ⟨hb, ht, hcoe,
    norm_gradient_toReal_moreauYosida_le hg_prop hg_conv hg_lsc hℓ hdom hdist hw hγ,
    norm_proximalOp_sub_le hg_prop hg_conv hg_lsc hℓ hdom hdist hw hγ,
    hgap0, hgap1⟩

/-- Convenience specialization of `uniform_moreau_estimates` under `StandingAssumption`. -/
theorem StandingAssumption.uniform_moreau_estimates {n p s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin s)}
    {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin s) → EReal}
    {f : EuclideanSpace ℝ (Fin p) → EReal}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h ℓ : ℝ}
    (hAss : StandingAssumption S A K g f h L_h ℓ) :
    (∀ w ∈ A '' S, ∀ γ : ℝ≥0, 0 < γ →
      g w ≠ ⊥ ∧ g w ≠ ⊤ ∧ ((g w).toReal : EReal) = g w ∧
      ‖gradient (fun u ↦ (TauCeti.moreauYosida g γ u).toReal) w‖ ≤ ℓ ∧
      ‖VariationalAnalysis.proximalOp g γ w - w‖ ≤ (γ : ℝ) * ℓ ∧
      0 ≤ (g w).toReal - (TauCeti.moreauYosida g γ w).toReal ∧
      (g w).toReal - (TauCeti.moreauYosida g γ w).toReal ≤ (γ : ℝ) * ℓ ^ 2 / 2) ∧
    (∀ u ∈ A '' S, ∀ v ∈ A '' S, |(g u).toReal - (g v).toReal| ≤ ℓ * ‖u - v‖) :=
  Papers.arxiv_2608_20859.uniform_moreau_estimates hAss.g_proper hAss.g_convex hAss.g_lsc
    hAss.ell_pos hAss.A_image_subset_dom_subdiff hAss.dist_subdiff_le

end UniformMoreauEstimates

end Papers.arxiv_2608_20859

end
