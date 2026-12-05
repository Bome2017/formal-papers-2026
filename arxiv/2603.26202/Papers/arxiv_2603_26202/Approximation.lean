module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Potthink, Jasmin Raissy, "Non-bulging
   Fatou components for transcendental skew-products", arXiv:2603.26202,
   https://arxiv.org/abs/2603.26202v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Complex.RationalApproximation
import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Topology.FilledHull

/-!
# Runge Approximation, Weierstrass Exhaustion, and Bivariate Growth Order

This module formalizes the complex-analytic approximation and growth-order tools used in
Sections 3 and 4 of Potthink and Raissy, *Non-bulging Fatou components for transcendental
skew-products* (`arXiv:2603.26202v1`), proved under standard Lean axioms:

1. **Weierstrass's exhaustion theorem**:
   holomorphicity of a locally uniform / compact-uniform limit of holomorphic functions along an
   increasing open exhaustion of $\mathbb{C}$, together with the entire specialization on nested
   compact exhaustions.
2. **Runge's entire approximation theorem**:
   three-piece nonconstant entire approximation on pairwise disjoint compact subsets with connected
   complements, and entire approximation with prescribed positive tolerances $\varepsilon_n > 0$ on
   a pairwise disjoint sequence of compact sets $E_n \subseteq \mathbb{C}$ with connected
   complements escaping to infinity.
3. **Bivariate maximum modulus and partial order of growth**:
   the bidisc maximum modulus $M(r_1, r_2; f)$, bivariate order $\rho(f)$, partial order
   $\rho_1(f)$ in the first variable, independence of $\rho_1(f)$ from the transverse radius
   $r_2 > 0$ via multivariate Cauchy--Taylor estimates, exponential-power upper bounds for
   functions with $\rho_1(f) < \beta$, and explicit evaluations on canonical entire examples.

## Main declarations

* `Papers.arxiv_2603_26202.differentiableOn_iUnion_of_tendstoUniformlyOn_isCompact`,
  `Papers.arxiv_2603_26202.differentiable_of_tendstoUniformlyOn_compact_exhaustion`:
  Weierstrass's theorem for increasing open and compact exhaustions.
* `Papers.arxiv_2603_26202.runge_entire_approx_three`,
  `Papers.arxiv_2603_26202.runge_entire_approx_seq`,
  `Papers.arxiv_2603_26202.runge_entire_approx_of_tendsto_sInf`:
  Runge's entire approximation on three disjoint compacts and on escaping sequences of disjoint
  compacts with connected complements.
* `Papers.arxiv_2603_26202.maxModulus2`, `Papers.arxiv_2603_26202.posLog`,
  `Papers.arxiv_2603_26202.orderOfGrowth2`, `Papers.arxiv_2603_26202.partialOrderZAt`,
  `Papers.arxiv_2603_26202.partialOrderZ`:
  bivariate maximum modulus, positive logarithm, total order, and partial order in $z$.
* `Papers.arxiv_2603_26202.partialOrderZAt_eq_partialOrderZ`,
  `Papers.arxiv_2603_26202.partialOrderZAt_eq_partialOrderZAt`,
  `Papers.arxiv_2603_26202.exists_maxModulus2_le_exp_rpow_of_partialOrderZ_lt`:
  independence of the partial order from $r_2 > 0$ and large-radius modulus growth bound.
* `Papers.arxiv_2603_26202.partialOrderZ_const`,
  `Papers.arxiv_2603_26202.partialOrderZ_exp_z`,
  `Papers.arxiv_2603_26202.partialOrderZ_exp_exp_z`,
  `Papers.arxiv_2603_26202.partialOrderZ_sq_z_add_exp_w`:
  concrete partial-order evaluations ($0$, $1$, $\infty$, and $0$).

## Source correspondence

In `main_wd-final.tex`:

* Lemma 3.1: `runge_entire_approx_three`, `runge_entire_approx_seq`,
  `runge_entire_approx_of_tendsto_sInf`.
* Theorem 3.2:
  `differentiableOn_iUnion_of_tendstoUniformlyOn_isCompact`,
  `differentiable_of_tendstoUniformlyOn_compact_exhaustion`.
* Definition 4.3: `maxModulus2`, `posLog`, `orderOfGrowth2`,
  `partialOrderZAt`, `partialOrderZ`.
* Remark 4.4 and Section 4 growth estimate: `partialOrderZAt_eq_partialOrderZ`,
  `partialOrderZAt_eq_partialOrderZAt`,
  `exists_maxModulus2_le_exp_rpow_of_partialOrderZ_lt`.

## Formalization Notes

None.
-/

public section

open Bornology Filter Function Metric Polynomial Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2603_26202

/-! ### Part 1: Weierstrass's Exhaustion Theorem -/

/-- If $(G_n)_{n \in \mathbb{N}}$ is a monotone sequence of open subsets of $\mathbb{C}$, each
$f_n$ is complex differentiable on $G_n$, and $(f_n)$ converges uniformly to $f$ on every compact
subset of $\bigcup_n G_n$, then $f$ is complex differentiable on $\bigcup_n G_n$. -/
theorem differentiableOn_iUnion_of_tendstoUniformlyOn_isCompact {G : ℕ → Set ℂ}
    (hG_open : ∀ n, IsOpen (G n)) (hG_mono : Monotone G)
    {fSeq : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (fSeq n) (G n))
    {f : ℂ → ℂ}
    (hconv : ∀ K ⊆ ⋃ n, G n, IsCompact K →
      TendstoUniformlyOn fSeq f Filter.atTop K) :
    DifferentiableOn ℂ f (⋃ n, G n) := by
  intro z₀ hz₀
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hz₀
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((hG_open n₀).mem_nhds hn₀)
  have hsub_u : closedBall z₀ r ⊆ ⋃ n, G n :=
    hball.trans (subset_iUnion G n₀)
  have hloc : TendstoLocallyUniformlyOn fSeq f atTop (ball z₀ r) :=
    ((hconv (closedBall z₀ r) hsub_u (isCompact_closedBall z₀ r)).mono
      ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hev : ∀ᶠ n in atTop, DifferentiableOn ℂ (fSeq n) (ball z₀ r) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (hf n).mono (ball_subset_closedBall.trans (hball.trans (hG_mono hn)))
  have hdiff_ball : DifferentiableOn ℂ f (ball z₀ r) :=
    hloc.differentiableOn hev isOpen_ball
  exact (hdiff_ball.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

/-- If $(H_k)_{k \in \mathbb{N}}$ is a sequence of subsets of $\mathbb{C}$ satisfying
$H_k \subseteq \mathrm{int}(H_{k + 1})$ whose interiors cover $\mathbb{C}$, and $(f_k)$ is a
sequence of entire functions converging uniformly to $f$ on each $H_k$, then $f$ is entire. -/
theorem differentiable_of_tendstoUniformlyOn_compact_exhaustion {H : ℕ → Set ℂ}
    (hH_sub : ∀ k, H k ⊆ interior (H (k + 1)))
    (hH_cov : (⋃ k, interior (H k)) = Set.univ)
    {fSeq : ℕ → ℂ → ℂ} (hf : ∀ k, Differentiable ℂ (fSeq k))
    {f : ℂ → ℂ} (hconv : ∀ k, TendstoUniformlyOn fSeq f Filter.atTop (H k)) :
    Differentiable ℂ f := by
  have hmono_H : Monotone H :=
    monotone_nat_of_le_succ fun k ↦ (hH_sub k).trans interior_subset
  have hmono_int : Monotone (fun k ↦ interior (H k)) :=
    fun _ _ hle ↦ interior_mono (hmono_H hle)
  have hdiff_univ : DifferentiableOn ℂ f (⋃ k, interior (H k)) := by
    refine differentiableOn_iUnion_of_tendstoUniformlyOn_isCompact
      (fun _ ↦ isOpen_interior) hmono_int (fun k ↦ (hf k).differentiableOn) ?_
    intro K _ hK
    have hcov_K : K ⊆ ⋃ k, interior (H k) := by rw [hH_cov]; exact subset_univ K
    obtain ⟨m, hm⟩ := hK.elim_directed_cover (fun k ↦ interior (H k))
      (fun _ ↦ isOpen_interior) hcov_K hmono_int.directed_le
    exact (hconv m).mono (hm.trans interior_subset)
  rwa [hH_cov, differentiableOn_univ] at hdiff_univ

/-! ### Part 2: Runge's Entire Approximation Theorem -/

private lemma differentiable_eval_poly (P : ℂ[X]) :
    Differentiable ℂ (fun z : ℂ ↦ P.eval z) :=
  fun z ↦ (AnalyticOnNhd.eval_polynomial P z trivial).differentiableAt

private lemma filledHull_eq_self_of_isConnected_compl {K : Set ℂ}
    (hK : IsCompact K) (hc : IsConnected Kᶜ) :
    TauCeti.filledHull K = K :=
  TauCeti.filledHull_eq_self hc.isPreconnected fun hbdd ↦
    NormedSpace.unbounded_univ ℝ ℂ ((union_compl_self K) ▸ hK.isBounded.union hbdd)

private lemma filledHull_union_eq_of_disjoint_frontier {H K : Set ℂ}
    (hH : IsCompact H) (hK : IsCompact K)
    (hHf : TauCeti.filledHull H = H) (hKf : TauCeti.filledHull K = K)
    (hd : Disjoint (frontier H) K) :
    TauCeti.filledHull (H ∪ K) = H ∪ K := by
  classical
  refine Subset.antisymm (fun z hz ↦ ?_) TauCeti.subset_filledHull
  by_contra hzHK
  have hzH : z ∉ TauCeti.filledHull H := hHf.symm ▸ fun h ↦ hzHK (Or.inl h)
  have hzK : z ∉ TauCeti.filledHull K := hKf.symm ▸ fun h ↦ hzHK (Or.inr h)
  have hlogH : TauCeti.HasContinuousLogOn (fun w ↦ w - z) H :=
    (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hH.isClosed hH.isBounded).mpr hzH
  have hlogK : TauCeti.HasContinuousLogOn (fun w ↦ w - z) K :=
    (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hK.isClosed hK.isBounded).mpr hzK
  set C₂ : Set ℂ := K \ interior H
  have hHC₂_disj : Disjoint H C₂ := disjoint_left.mpr fun w hwH ⟨hwK, hnotInt⟩ ↦
    disjoint_left.mp hd ⟨subset_closure hwH, hnotInt⟩ hwK
  have hHC₂_int : IsPreconnected (H ∩ C₂) := by rw [hHC₂_disj.eq_bot]; exact isPreconnected_empty
  have hunion_eq : H ∪ C₂ = H ∪ K := by
    ext w; simp only [C₂, mem_union, Set.mem_sdiff]
    exact ⟨fun hw ↦ hw.elim Or.inl fun h ↦ Or.inr h.1, fun hw ↦ hw.elim Or.inl fun hwK ↦
      if hwInt : w ∈ interior H then Or.inl (interior_subset hwInt) else Or.inr ⟨hwK, hwInt⟩⟩
  have hlogHK : TauCeti.HasContinuousLogOn (fun w ↦ w - z) (H ∪ K) :=
    hunion_eq ▸ hlogH.union hH.isClosed (hK.isClosed.sdiff isOpen_interior) hHC₂_int
      (hlogK.mono sdiff_subset)
  exact ((TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull
    (hH.union hK).isClosed (hH.union hK).isBounded).mp hlogHK) hz

private lemma filledHull_union_eq_of_disjoint {H K : Set ℂ}
    (hH : IsCompact H) (hK : IsCompact K)
    (hHf : TauCeti.filledHull H = H) (hKf : TauCeti.filledHull K = K)
    (hd : Disjoint H K) :
    TauCeti.filledHull (H ∪ K) = H ∪ K :=
  filledHull_union_eq_of_disjoint_frontier hH hK hHf hKf
    (hd.mono_left (frontier_subset_closure.trans hH.isClosed.closure_subset))

private lemma filledHull_closedBall_zero (R : ℝ) :
    TauCeti.filledHull (closedBall (0 : ℂ) R) = closedBall (0 : ℂ) R := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [closedBall_eq_empty.mpr hR, TauCeti.filledHull_empty]
  · refine Subset.antisymm ?_ TauCeti.subset_filledHull
    exact (TauCeti.filledHull_subset_closedConvexHull (nonempty_closedBall.mpr hR)).trans
      (closedConvexHull_min subset_rfl (convex_closedBall 0 R) isClosed_closedBall)

private lemma exists_disjoint_open_nhds_of_isCompact {K₁ K₂ U₁ U₂ : Set ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hd : Disjoint K₁ K₂)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hsub₁ : K₁ ⊆ U₁) (hsub₂ : K₂ ⊆ U₂) :
    ∃ V₁ V₂ : Set ℂ, IsOpen V₁ ∧ IsOpen V₂ ∧ K₁ ⊆ V₁ ∧ K₂ ⊆ V₂ ∧
      V₁ ⊆ U₁ ∧ V₂ ⊆ U₂ ∧ Disjoint V₁ V₂ := by
  obtain ⟨δ, hδ, hth⟩ := hd.exists_thickenings hK₁ hK₂.isClosed
  exact ⟨thickening δ K₁ ∩ U₁, thickening δ K₂ ∩ U₂,
    isOpen_thickening.inter hU₁, isOpen_thickening.inter hU₂,
    subset_inter (self_subset_thickening hδ K₁) hsub₁,
    subset_inter (self_subset_thickening hδ K₂) hsub₂,
    inter_subset_right, inter_subset_right,
    hth.mono inter_subset_left inter_subset_left⟩

private lemma differentiableOn_piecewise_of_disjoint_open {V₁ V₂ : Set ℂ}
    [DecidablePred (· ∈ V₁)]
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hd : Disjoint V₁ V₂)
    {f₁ f₂ : ℂ → ℂ} (hf₁ : DifferentiableOn ℂ f₁ V₁) (hf₂ : DifferentiableOn ℂ f₂ V₂) :
    DifferentiableOn ℂ (V₁.piecewise f₁ f₂) (V₁ ∪ V₂) := by
  intro z hz
  rcases hz with hz₁ | hz₂
  · have hd_at : DifferentiableAt ℂ f₁ z := hf₁.differentiableAt (hV₁.mem_nhds hz₁)
    refine (hd_at.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hV₁.mem_nhds hz₁] with w hw
    exact piecewise_eq_of_mem V₁ f₁ f₂ hw
  · have hd_at : DifferentiableAt ℂ f₂ z := hf₂.differentiableAt (hV₂.mem_nhds hz₂)
    refine (hd_at.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hV₂.mem_nhds hz₂] with w hw
    exact piecewise_eq_of_notMem V₁ f₁ f₂ (disjoint_right.mp hd hw)

private lemma exists_poly_approx_two {K₁ K₂ U₁ U₂ : Set ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hf₁ : TauCeti.filledHull K₁ = K₁) (hf₂ : TauCeti.filledHull K₂ = K₂)
    (hd : Disjoint K₁ K₂) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : K₁ ⊆ U₁) (hsub₂ : K₂ ⊆ U₂)
    {ψ₁ ψ₂ : ℂ → ℂ} (hψ₁ : DifferentiableOn ℂ ψ₁ U₁) (hψ₂ : DifferentiableOn ℂ ψ₂ U₂)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ P : ℂ[X], (∀ z ∈ K₁, ‖P.eval z - ψ₁ z‖ < ε₁) ∧
      (∀ z ∈ K₂, ‖P.eval z - ψ₂ z‖ < ε₂) := by
  classical
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV₁, hKV₂, hVU₁, hVU₂, hdV⟩ :=
    exists_disjoint_open_nhds_of_isCompact hK₁ hK₂ hd hU₁ hU₂ hsub₁ hsub₂
  have hdiff : DifferentiableOn ℂ (V₁.piecewise ψ₁ ψ₂) (V₁ ∪ V₂) :=
    differentiableOn_piecewise_of_disjoint_open hV₁ hV₂ hdV (hψ₁.mono hVU₁) (hψ₂.mono hVU₂)
  obtain ⟨P, hP⟩ := Complex.runge_polynomial_approx (hK₁.union hK₂)
    (filledHull_union_eq_of_disjoint hK₁ hK₂ hf₁ hf₂ hd) (hV₁.union hV₂)
    (union_subset_union hKV₁ hKV₂) hdiff (lt_min hε₁ hε₂)
  refine ⟨P, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hPz := hP z (Or.inl hz)
    rw [piecewise_eq_of_mem V₁ ψ₁ ψ₂ (hKV₁ hz), norm_sub_rev] at hPz
    exact hPz.trans_le (min_le_left _ _)
  · have hPz := hP z (Or.inr hz)
    rw [piecewise_eq_of_notMem V₁ ψ₁ ψ₂ (disjoint_right.mp hdV (hKV₂ hz)), norm_sub_rev] at hPz
    exact hPz.trans_le (min_le_right _ _)

/-- Given three pairwise disjoint compact subsets $K_1, K_2, K_3 \subseteq \mathbb{C}$ with
connected complements, open neighborhoods $U_i \supseteq K_i$, holomorphic functions
$\psi_i : U_i \to \mathbb{C}$, and $\varepsilon > 0$, there exists a nonconstant entire function
$h : \mathbb{C} \to \mathbb{C}$ approximating each $\psi_i$ within $\varepsilon$ on $K_i$. -/
theorem runge_entire_approx_three {K₁ K₂ K₃ U₁ U₂ U₃ : Set ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₃ : IsCompact K₃)
    (hc₁ : IsConnected K₁ᶜ) (hc₂ : IsConnected K₂ᶜ) (hc₃ : IsConnected K₃ᶜ)
    (hd₁₂ : Disjoint K₁ K₂) (hd₁₃ : Disjoint K₁ K₃) (hd₂₃ : Disjoint K₂ K₃)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU₃ : IsOpen U₃)
    (hsub₁ : K₁ ⊆ U₁) (hsub₂ : K₂ ⊆ U₂) (hsub₃ : K₃ ⊆ U₃)
    {ψ₁ ψ₂ ψ₃ : ℂ → ℂ}
    (hψ₁ : DifferentiableOn ℂ ψ₁ U₁) (hψ₂ : DifferentiableOn ℂ ψ₂ U₂)
    (hψ₃ : DifferentiableOn ℂ ψ₃ U₃) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∃ z₁ z₂ : ℂ, h z₁ ≠ h z₂) ∧
      (∀ z ∈ K₁, ‖h z - ψ₁ z‖ < ε) ∧ (∀ z ∈ K₂, ‖h z - ψ₂ z‖ < ε) ∧
      (∀ z ∈ K₃, ‖h z - ψ₃ z‖ < ε) := by
  classical
  have hf₁ := filledHull_eq_self_of_isConnected_compl hK₁ hc₁
  have hf₂ := filledHull_eq_self_of_isConnected_compl hK₂ hc₂
  have hf₃ := filledHull_eq_self_of_isConnected_compl hK₃ hc₃
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV₁, hKV₂, hVU₁, hVU₂, hdV₁₂⟩ :=
    exists_disjoint_open_nhds_of_isCompact hK₁ hK₂ hd₁₂ hU₁ hU₂ hsub₁ hsub₂
  have hdiff₁₂ : DifferentiableOn ℂ (V₁.piecewise ψ₁ ψ₂) (V₁ ∪ V₂) :=
    differentiableOn_piecewise_of_disjoint_open hV₁ hV₂ hdV₁₂ (hψ₁.mono hVU₁) (hψ₂.mono hVU₂)
  obtain ⟨P, hP₁₂, hP₃⟩ := exists_poly_approx_two (hK₁.union hK₂) hK₃
    (filledHull_union_eq_of_disjoint hK₁ hK₂ hf₁ hf₂ hd₁₂) hf₃
    (hd₁₃.union_left hd₂₃) (hV₁.union hV₂) hU₃ (union_subset_union hKV₁ hKV₂) hsub₃
    hdiff₁₂ hψ₃ (half_pos hε) (half_pos hε)
  obtain ⟨R, hR⟩ := ((hK₁.union hK₂).union hK₃).isBounded.subset_closedBall 0
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  set η : ℝ := ε / (4 * M)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  by_cases hconst : ∀ z : ℂ, P.eval z = P.eval 0
  · have hpert : ∀ {z w : ℂ}, z ∈ (K₁ ∪ K₂) ∪ K₃ → ‖P.eval z - w‖ < ε / 2 →
        ‖(P.eval z + (η : ℂ) * z) - w‖ < ε := by
      intro z w hzU hPz
      have hzM : ‖z‖ ≤ M :=
        (mem_closedBall_zero_iff.mp (hR hzU)).trans
          ((le_max_left R 0).trans (by dsimp [M]; linarith))
      have hηM : η * M = ε / 4 := by dsimp [η]; field_simp [hM_pos.ne']
      calc ‖(P.eval z + (η : ℂ) * z) - w‖
          = ‖(P.eval z - w) + (η : ℂ) * z‖ := by ring_nf
        _ ≤ ‖P.eval z - w‖ + ‖(η : ℂ) * z‖ := norm_add_le _ _
        _ < ε / 2 + η * M := by
            refine add_lt_add_of_lt_of_le hPz ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
            exact mul_le_mul_of_nonneg_left hzM hη_pos.le
        _ < ε := by linarith
    refine ⟨fun z ↦ P.eval z + (η : ℂ) * z,
      (differentiable_eval_poly P).add (differentiable_id.const_mul _),
      ⟨0, 1, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only
      rw [hconst 1]
      simp [Complex.ofReal_eq_zero, hη_pos.ne']
    · intro z hz
      have hPz := hP₁₂ z (Or.inl hz)
      rw [piecewise_eq_of_mem V₁ ψ₁ ψ₂ (hKV₁ hz)] at hPz
      exact hpert (Or.inl (Or.inl hz)) hPz
    · intro z hz
      have hPz := hP₁₂ z (Or.inr hz)
      rw [piecewise_eq_of_notMem V₁ ψ₁ ψ₂ (disjoint_right.mp hdV₁₂ (hKV₂ hz))] at hPz
      exact hpert (Or.inl (Or.inr hz)) hPz
    · exact fun z hz ↦ hpert (Or.inr hz) (hP₃ z hz)
  · push Not at hconst
    obtain ⟨z₁, hz₁⟩ := hconst
    refine ⟨fun z ↦ P.eval z, differentiable_eval_poly P, ⟨z₁, 0, hz₁⟩,
      fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ (hP₃ z hz).trans (half_lt_self hε)⟩
    · have hPz := hP₁₂ z (Or.inl hz)
      rw [piecewise_eq_of_mem V₁ ψ₁ ψ₂ (hKV₁ hz)] at hPz
      exact hPz.trans (half_lt_self hε)
    · have hPz := hP₁₂ z (Or.inr hz)
      rw [piecewise_eq_of_notMem V₁ ψ₁ ψ₂ (disjoint_right.mp hdV₁₂ (hKV₂ hz))] at hPz
      exact hPz.trans (half_lt_self hε)

private lemma filledHull_biUnion_eq_of_pairwise_disjoint {E : ℕ → Set ℂ}
    (hE_cpt : ∀ n, IsCompact (E n)) (hE_fill : ∀ n, TauCeti.filledHull (E n) = E n)
    (hE_disj : Pairwise (Disjoint on E)) (I : Finset ℕ) :
    IsCompact (⋃ m ∈ I, E m) ∧
      TauCeti.filledHull (⋃ m ∈ I, E m) = ⋃ m ∈ I, E m := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [TauCeti.filledHull_empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have hd : Disjoint (E a) (⋃ m ∈ s, E m) :=
      disjoint_iUnion₂_right.mpr fun m hm ↦
        hE_disj (fun hEq ↦ ha (hEq ▸ hm))
    exact ⟨(hE_cpt a).union ih.1,
      filledHull_union_eq_of_disjoint (hE_cpt a) ih.1 (hE_fill a) ih.2 hd⟩

private lemma filledHull_union_biUnion_eq_of_disjoint_frontier {H : Set ℂ}
    (hH_cpt : IsCompact H) (hH_fill : TauCeti.filledHull H = H)
    {E : ℕ → Set ℂ} (hE_cpt : ∀ n, IsCompact (E n))
    (hE_fill : ∀ n, TauCeti.filledHull (E n) = E n)
    (hE_disj : Pairwise (Disjoint on E)) (J : Finset ℕ)
    (hfr : ∀ m ∈ J, Disjoint (frontier H) (E m)) :
    IsCompact (H ∪ ⋃ m ∈ J, E m) ∧
      TauCeti.filledHull (H ∪ ⋃ m ∈ J, E m) = H ∪ ⋃ m ∈ J, E m := by
  obtain ⟨hJ_cpt, hJ_fill⟩ :=
    filledHull_biUnion_eq_of_pairwise_disjoint hE_cpt hE_fill hE_disj J
  have hd_fr : Disjoint (frontier H) (⋃ m ∈ J, E m) :=
    disjoint_iUnion₂_right.mpr hfr
  exact ⟨hH_cpt.union hJ_cpt,
    filledHull_union_eq_of_disjoint_frontier hH_cpt hJ_cpt hH_fill hJ_fill hd_fr⟩

private lemma finite_inter_closedBall_of_esc {E : ℕ → Set ℂ}
    (hE_esc : ∀ R : ℝ, ∀ᶠ n in Filter.atTop, ∀ z ∈ E n, R ≤ ‖z‖) (R : ℝ) :
    {m : ℕ | (E m ∩ closedBall (0 : ℂ) R).Nonempty}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hE_esc (R + 1))
  refine (Set.finite_lt_nat N).subset fun m ⟨z, hzE, hzB⟩ ↦ ?_
  by_contra hm
  have hge := hN m (not_lt.mp hm) z hzE
  have hle := mem_closedBall_zero_iff.mp hzB
  linarith

private lemma exists_next_runge_step {E : ℕ → Set ℂ}
    (hE_cpt : ∀ n, IsCompact (E n)) (hE_fill : ∀ n, TauCeti.filledHull (E n) = E n)
    (hE_disj : Pairwise (Disjoint on E))
    (hE_esc : ∀ R : ℝ, ∀ᶠ n in Filter.atTop, ∀ z ∈ E n, R ≤ ‖z‖)
    {U : Set ℂ} (hU : IsOpen U) (hEU : (⋃ n, E n) ⊆ U)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ U)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (k : ℕ) (K : Set ℂ) (A : Finset ℕ) (P : ℂ[X])
    (hK_cpt : IsCompact K) (hK_fill : TauCeti.filledHull K = K)
    (hE_dich : ∀ n, E n ⊆ K ∨ Disjoint (E n) K)
    (hA_mem : ∀ n, E n ⊆ K → (E n).Nonempty → n ∈ A) :
    ∃ (K' : Set ℂ) (A' : Finset ℕ) (P' : ℂ[X]),
      IsCompact K' ∧ TauCeti.filledHull K' = K' ∧
      closedBall (0 : ℂ) ((k : ℝ) + 1) ⊆ interior K' ∧ K ⊆ K' ∧ insert k A ⊆ A' ∧
      (∀ m ∈ A' \ A, E m ⊆ K') ∧
      (∀ n, E n ⊆ K' ∨ Disjoint (E n) K') ∧
      (∀ n, E n ⊆ K' → (E n).Nonempty → n ∈ A') ∧
      (∀ z ∈ K, ‖P'.eval z - P.eval z‖ <
        (1 / 2 : ℝ) ^ (k + 2) * (insert k A).inf' (Finset.insert_nonempty k A) ε) ∧
      (∀ m ∈ A' \ A, ∀ z ∈ E m, ‖P'.eval z - ψ z‖ < ε m / 2) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall 0
  set Rk : ℝ := max R₀ (k + 2)
  have hK_sub_Rk : K ⊆ closedBall 0 Rk :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hball_sub_Rk : closedBall (0 : ℂ) ((k : ℝ) + 1) ⊆ ball 0 Rk := fun z hz ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt
      (lt_of_lt_of_le (by linarith) (le_max_right R₀ (k + 2))))
  let S₀ : Finset ℕ := (finite_inter_closedBall_of_esc hE_esc Rk).toFinset
  have hS₀_cpt : IsCompact (closedBall (0 : ℂ) Rk ∪ ⋃ m ∈ S₀, E m) :=
    (isCompact_closedBall 0 Rk).union (S₀.finite_toSet.isCompact_biUnion fun m _ ↦ hE_cpt m)
  obtain ⟨M₀, hM₀⟩ := hS₀_cpt.isBounded.subset_closedBall 0
  set Mk : ℝ := max M₀ Rk
  have hS₀_sub_Mk : closedBall (0 : ℂ) Rk ∪ (⋃ m ∈ S₀, E m) ⊆ closedBall 0 Mk :=
    hM₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let S₁ : Finset ℕ := insert k ((finite_inter_closedBall_of_esc hE_esc Mk).toFinset)
  let A' : Finset ℕ := A ∪ S₁
  let I : Finset ℕ := A' \ A
  have hI_disj_K : ∀ m ∈ I, Disjoint (E m) K := by
    intro m hm
    obtain ⟨_, hmNotA⟩ := Finset.mem_sdiff.mp hm
    rcases (E m).eq_empty_or_nonempty with hem | hne
    · simp [hem]
    · rcases hE_dich m with hsub | hd
      · exact (hmNotA (hA_mem m hsub hne)).elim
      · exact hd
  obtain ⟨hI_cpt, hI_fill⟩ :=
    filledHull_biUnion_eq_of_pairwise_disjoint hE_cpt hE_fill hE_disj I
  have hd_KI : Disjoint K (⋃ m ∈ I, E m) :=
    disjoint_iUnion₂_right.mpr fun m hm ↦ (hI_disj_K m hm).symm
  set δA : ℝ := (insert k A).inf' (Finset.insert_nonempty k A) ε
  have hδA_pos : 0 < δA := (Finset.lt_inf'_iff _).mpr fun m _ ↦ hε m
  set δI : ℝ := (insert k I).inf' (Finset.insert_nonempty k I) (fun m ↦ ε m / 2)
  have hδI_pos : 0 < δI := (Finset.lt_inf'_iff _).mpr fun m _ ↦ half_pos (hε m)
  have hI_sub_U : (⋃ m ∈ I, E m) ⊆ U :=
    (iUnion₂_subset fun m _ ↦ subset_iUnion E m).trans hEU
  obtain ⟨P', hP'_K, hP'_I⟩ := exists_poly_approx_two hK_cpt hI_cpt hK_fill hI_fill hd_KI
    isOpen_univ hU (subset_univ K) hI_sub_U
    (differentiable_eval_poly P).differentiableOn hψ
    (mul_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2)) hδA_pos) hδI_pos
  set B₀ : Set ℂ := closedBall (0 : ℂ) Rk ∪ ⋃ m ∈ S₀, E m
  have hB₀_closed : IsClosed B₀ := hS₀_cpt.isClosed
  set Hstar : Set ℂ := TauCeti.filledHull B₀
  have hHstar_sub_Mk : Hstar ⊆ closedBall 0 Mk :=
    (TauCeti.filledHull_mono hS₀_sub_Mk).trans (filledHull_closedBall_zero Mk).le
  have hHstar_cpt : IsCompact Hstar :=
    isCompact_of_isClosed_isBounded hB₀_closed.isClosed_filledHull
      (isBounded_closedBall.subset hHstar_sub_Mk)
  have hHstar_fill : TauCeti.filledHull Hstar = Hstar := by
    refine Subset.antisymm (fun z hz ↦ ?_) TauCeti.subset_filledHull
    by_contra hz_out
    have hnotB₀ : z ∉ TauCeti.filledHull B₀ := hz_out
    have hsub_compl : connectedComponentIn B₀ᶜ z ⊆ Hstarᶜ := fun y hy hyH ↦
      hnotB₀ ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hy).mp hyH)
    have hsub_cc : connectedComponentIn B₀ᶜ z ⊆ connectedComponentIn Hstarᶜ z :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn fun hzB ↦ hz_out (TauCeti.subset_filledHull hzB))
        hsub_compl
    exact hnotB₀ (TauCeti.mem_filledHull_iff.mpr
      ((TauCeti.mem_filledHull_iff.mp hz).subset hsub_cc))
  have hfr_Hstar : frontier Hstar ⊆ B₀ := by
    intro z hz
    have hzH : z ∈ Hstar := hHstar_cpt.isClosed.closure_subset hz.1
    by_contra hzB₀
    have hopen_sdiff : IsOpen (Hstar \ B₀) := hB₀_closed.isOpen_filledHull_sdiff
    have hz_int_sdiff : z ∈ interior (Hstar \ B₀) :=
      hopen_sdiff.interior_eq.symm ▸ (⟨hzH, hzB₀⟩ : z ∈ Hstar \ B₀)
    exact hz.2 (interior_mono sdiff_subset hz_int_sdiff)
  let J : Finset ℕ := S₁ \ S₀
  have hfr_disj : ∀ m ∈ J, Disjoint (frontier Hstar) (E m) := by
    intro m hm
    obtain ⟨_, hmNotS₀⟩ := Finset.mem_sdiff.mp hm
    refine Disjoint.mono_left hfr_Hstar ?_
    refine Disjoint.union_left ?_ (disjoint_iUnion₂_left.mpr fun r hr ↦ ?_)
    · refine disjoint_left.mpr fun z hzB hzE ↦ hmNotS₀ ?_
      rw [Set.Finite.mem_toFinset]
      exact ⟨z, hzE, hzB⟩
    · exact hE_disj fun hEq ↦ hmNotS₀ (hEq ▸ hr)
  obtain ⟨hK'_cpt, hK'_fill⟩ :=
    filledHull_union_biUnion_eq_of_disjoint_frontier hHstar_cpt hHstar_fill hE_cpt hE_fill
      hE_disj J hfr_disj
  set K' : Set ℂ := Hstar ∪ ⋃ m ∈ J, E m
  have hB₀_sub_K' : B₀ ⊆ K' := TauCeti.subset_filledHull.trans subset_union_left
  have hK_sub_K' : K ⊆ K' :=
    (hK_sub_Rk.trans subset_union_left).trans hB₀_sub_K'
  have hball_int_K' : closedBall (0 : ℂ) ((k : ℝ) + 1) ⊆ interior K' :=
    hball_sub_Rk.trans (isOpen_ball.subset_interior_iff.mpr
      ((ball_subset_closedBall.trans subset_union_left).trans hB₀_sub_K'))
  have hS₁_sub_K' : ∀ m ∈ S₁, E m ⊆ K' := by
    intro m hm
    by_cases hm₀ : m ∈ S₀
    · exact (subset_biUnion_of_mem hm₀).trans (subset_union_right.trans hB₀_sub_K')
    · exact (subset_biUnion_of_mem (Finset.mem_sdiff.mpr ⟨hm, hm₀⟩)).trans subset_union_right
  have hnotS₁_disj : ∀ n, n ∉ S₁ → Disjoint (E n) K' := by
    intro n hnS₁
    have hnNotMk : Disjoint (E n) (closedBall (0 : ℂ) Mk) := by
      refine disjoint_left.mpr fun z hzE hzB ↦ hnS₁ (Finset.mem_insert_of_mem ?_)
      rw [Set.Finite.mem_toFinset]
      exact ⟨z, hzE, hzB⟩
    exact Disjoint.union_right (hnNotMk.mono_right hHstar_sub_Mk)
      (disjoint_iUnion₂_right.mpr fun m hm ↦
        hE_disj fun hEq ↦ hnS₁ (hEq ▸ (Finset.mem_sdiff.mp hm).1))
  have hK'_dich : ∀ n, E n ⊆ K' ∨ Disjoint (E n) K' := by
    intro n
    by_cases hnS₁ : n ∈ S₁
    · exact Or.inl (hS₁_sub_K' n hnS₁)
    · exact Or.inr (hnotS₁_disj n hnS₁)
  have hA'_mem : ∀ n, E n ⊆ K' → (E n).Nonempty → n ∈ A' := by
    intro n hsub ⟨z, hz⟩
    by_cases hnS₁ : n ∈ S₁
    · exact Finset.mem_union_right A hnS₁
    · exact (disjoint_left.mp (hnotS₁_disj n hnS₁) hz (hsub hz)).elim
  have hins_sub : insert k A ⊆ A' :=
    Finset.insert_subset (Finset.mem_union_right A (Finset.mem_insert_self k _))
      Finset.subset_union_left
  have hI_sub_K' : ∀ m ∈ A' \ A, E m ⊆ K' := fun m hm ↦
    hS₁_sub_K' m ((Finset.mem_union.mp (Finset.mem_sdiff.mp hm).1).resolve_left
      (Finset.mem_sdiff.mp hm).2)
  refine ⟨K', A', P', hK'_cpt, hK'_fill, hball_int_K', hK_sub_K', hins_sub,
    hI_sub_K', hK'_dich, hA'_mem, hP'_K,
    fun m hm z hz ↦ ?_⟩
  have hzI : z ∈ ⋃ r ∈ I, E r := mem_biUnion hm hz
  exact (hP'_I z hzI).trans_le (Finset.inf'_le _ (Finset.mem_insert_of_mem hm))

private lemma half_pow_tail_tsum_le (k : ℕ) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + k + 2)) ≤ (1 / 2 : ℝ) := by
  have heq : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + k + 2)) =
      fun i : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ i := by
    ext i; ring
  rw [heq, tsum_mul_left, tsum_geometric_two]
  have hle : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- **Runge's entire approximation theorem on escaping disjoint compact sets**:
let $(E_n)_{n \in \mathbb{N}}$ be pairwise disjoint compact subsets of $\mathbb{C}$ with connected
complements escaping locally finitely to infinity, let $\psi$ be complex differentiable on an open
neighborhood $U \supseteq \bigcup_n E_n$, and let $\varepsilon_n > 0$ for each $n$. Then there
exists an entire function $h : \mathbb{C} \to \mathbb{C}$ such that
$\|h(z) - \psi(z)\| < \varepsilon_n$ for all $n \in \mathbb{N}$ and $z \in E_n$. -/
theorem runge_entire_approx_seq {E : ℕ → Set ℂ}
    (hE_cpt : ∀ n, IsCompact (E n))
    (hE_compl : ∀ n, IsConnected (E n)ᶜ)
    (hE_disj : Pairwise (Disjoint on E))
    (hE_esc : ∀ R : ℝ, ∀ᶠ n in Filter.atTop, ∀ z ∈ E n, R ≤ ‖z‖)
    {U : Set ℂ} (hU : IsOpen U) (hEU : (⋃ n, E n) ⊆ U)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ U)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ n, ∀ z ∈ E n, ‖h z - ψ z‖ < ε n := by
  classical
  have hE_fill : ∀ n, TauCeti.filledHull (E n) = E n :=
    fun n ↦ filledHull_eq_self_of_isConnected_compl (hE_cpt n) (hE_compl n)
  let StepData := {s : Set ℂ × Finset ℕ × ℂ[X] //
    IsCompact s.1 ∧ TauCeti.filledHull s.1 = s.1 ∧
    (∀ n, E n ⊆ s.1 ∨ Disjoint (E n) s.1) ∧
    (∀ n, E n ⊆ s.1 → (E n).Nonempty → n ∈ s.2.1)}
  have hstep : ∀ (k : ℕ) (s : StepData), ∃ s' : StepData,
      closedBall (0 : ℂ) ((k : ℝ) + 1) ⊆ interior s'.1.1 ∧
      s.1.1 ⊆ s'.1.1 ∧ insert k s.1.2.1 ⊆ s'.1.2.1 ∧
      (∀ m ∈ s'.1.2.1 \ s.1.2.1, E m ⊆ s'.1.1) ∧
      (∀ z ∈ s.1.1, ‖s'.1.2.2.eval z - s.1.2.2.eval z‖ <
        (1 / 2 : ℝ) ^ (k + 2) * (insert k s.1.2.1).inf' (Finset.insert_nonempty k s.1.2.1) ε) ∧
      (∀ m ∈ s'.1.2.1 \ s.1.2.1, ∀ z ∈ E m, ‖s'.1.2.2.eval z - ψ z‖ < ε m / 2) := by
    intro k ⟨⟨K, A, P⟩, hKc, hKf, hdich, hAm⟩
    obtain ⟨K', A', P', hK'c, hK'f, hball, hsubK, hsubA, hIsub, hdich', hAm', herrK, herrI⟩ :=
      exists_next_runge_step hE_cpt hE_fill hE_disj hE_esc hU hEU hψ hε k K A P
        hKc hKf hdich hAm
    exact ⟨⟨(K', A', P'), hK'c, hK'f, hdich', hAm'⟩,
      hball, hsubK, hsubA, hIsub, herrK, herrI⟩
  choose nxt hnxt_ball hnxt_K hnxt_A hnxt_Isub hnxt_errK hnxt_errI using hstep
  let s₀ : StepData := ⟨(∅, ∅, 0), isCompact_empty, TauCeti.filledHull_empty,
    fun n ↦ Or.inr (disjoint_empty _),
    fun n hsub ⟨z, hz⟩ ↦ (hsub hz).elim⟩
  let seq : ℕ → StepData := fun k ↦ Nat.recOn k s₀ nxt
  let Kseq : ℕ → Set ℂ := fun k ↦ (seq k).1.1
  let Aseq : ℕ → Finset ℕ := fun k ↦ (seq k).1.2.1
  let Pseq : ℕ → ℂ[X] := fun k ↦ (seq k).1.2.2
  have hK_mono : Monotone Kseq := monotone_nat_of_le_succ fun k ↦ hnxt_K k (seq k)
  have hA_mono : Monotone Aseq :=
    monotone_nat_of_le_succ fun k ↦ (Finset.subset_insert k _).trans (hnxt_A k (seq k))
  have hA_ins : ∀ k, insert k (Aseq k) ⊆ Aseq (k + 1) := fun k ↦ hnxt_A k (seq k)
  have hP0 : Pseq 0 = 0 := rfl
  let g : ℕ → ℂ → ℂ := fun j z ↦ (Pseq (j + 1)).eval z - (Pseq j).eval z
  have htele : ∀ N z, ∑ j ∈ Finset.range N, g j z = (Pseq N).eval z := by
    intro N z
    induction N with
    | zero => simp [hP0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [g]
      ring
  have htail_bound : ∀ k i, ∀ z ∈ Kseq k,
      ‖g (i + k) z‖ ≤
        (insert k (Aseq k)).inf' (Finset.insert_nonempty k (Aseq k)) ε *
          (1 / 2 : ℝ) ^ (i + k + 2) := by
    intro k i z hz
    have hz_ik : z ∈ Kseq (i + k) := hK_mono (Nat.le_add_left k i) hz
    have hlt := hnxt_errK (i + k) (seq (i + k)) z hz_ik
    have hsub_ins : insert k (Aseq k) ⊆ insert (i + k) (Aseq (i + k)) := by
      rcases i with _ | i'
      · simp
      · exact (hA_ins k).trans
          ((hA_mono (by omega : k + 1 ≤ i' + 1 + k)).trans (Finset.subset_insert _ _))
    have hinf_le :
        (insert (i + k) (Aseq (i + k))).inf'
          (Finset.insert_nonempty (i + k) (Aseq (i + k))) ε ≤
        (insert k (Aseq k)).inf' (Finset.insert_nonempty k (Aseq k)) ε :=
      Finset.inf'_mono ε hsub_ins (Finset.insert_nonempty k (Aseq k))
    calc ‖g (i + k) z‖
        ≤ (1 / 2 : ℝ) ^ (i + k + 2) *
            (insert (i + k) (Aseq (i + k))).inf'
              (Finset.insert_nonempty (i + k) (Aseq (i + k))) ε := hlt.le
      _ ≤ (1 / 2 : ℝ) ^ (i + k + 2) *
            (insert k (Aseq k)).inf' (Finset.insert_nonempty k (Aseq k)) ε :=
          mul_le_mul_of_nonneg_left hinf_le (by positivity)
      _ = (insert k (Aseq k)).inf' (Finset.insert_nonempty k (Aseq k)) ε *
            (1 / 2 : ℝ) ^ (i + k + 2) := mul_comm _ _
  let h : ℂ → ℂ := fun z ↦ ∑' j : ℕ, g j z
  have hsum_norm_K : ∀ k, ∀ z ∈ Kseq k, Summable (fun j : ℕ ↦ ‖g j z‖) := by
    intro k z hz
    rw [← summable_nat_add_iff k]
    set Ck : ℝ := (insert k (Aseq k)).inf' (Finset.insert_nonempty k (Aseq k)) ε
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ htail_bound k i z hz)
      ((summable_geometric_two.comp_injective (add_left_injective (k + 2))).mul_left Ck)
  have hconv_K : ∀ k, TendstoUniformlyOn (fun N z ↦ (Pseq N).eval z) h atTop (Kseq k) := by
    intro k
    set Ck : ℝ := (insert k (Aseq k)).inf' (Finset.insert_nonempty k (Aseq k)) ε
    let u : ℕ → ℝ := fun j ↦
      if j < k then sSup ((fun z ↦ ‖g j z‖) '' Kseq k)
      else Ck * (1 / 2 : ℝ) ^ (j + 2)
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff k]
      have heq : (fun i ↦ u (i + k)) = fun i ↦ Ck * (1 / 2 : ℝ) ^ (i + k + 2) := by
        ext i; dsimp [u]; split_ifs with hlt
        · omega
        · rfl
      rw [heq]
      exact (summable_geometric_two.comp_injective (add_left_injective (k + 2))).mul_left Ck
    have hg_le : ∀ j, ∀ z ∈ Kseq k, ‖g j z‖ ≤ u j := by
      intro j z hz
      dsimp [u]
      split_ifs with hjk
      · have hKc : IsCompact (Kseq k) := (seq k).2.1
        have hcont : Continuous (fun w ↦ ‖g j w‖) :=
          ((differentiable_eval_poly (Pseq (j + 1))).sub
            (differentiable_eval_poly (Pseq j))).continuous.norm
        exact le_csSup (hKc.image hcont).bddAbove (mem_image_of_mem _ hz)
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by omega⟩
        exact htail_bound k i z hz
    have htend := tendstoUniformlyOn_tsum_nat hu_sum hg_le
    exact htend.congr (Eventually.of_forall fun N z _ ↦ htele N z)
  have hdiff_h : Differentiable ℂ h := by
    refine differentiable_of_tendstoUniformlyOn_compact_exhaustion
      (H := fun k : ℕ ↦ closedBall (0 : ℂ) ((k : ℝ) + 1)) ?_ ?_
      (fun N ↦ differentiable_eval_poly (Pseq N)) ?_
    · intro k z hz
      rw [interior_closedBall (0 : ℂ) (by positivity : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0)]
      exact mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hz).trans_lt (by push_cast; linarith))
    · refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [interior_closedBall (0 : ℂ) (by positivity : ((k : ℝ) + 1) ≠ 0)]
      exact mem_ball_zero_iff.mpr (hk.trans (by linarith))
    · intro k
      exact (hconv_K (k + 1)).mono ((hnxt_ball k (seq k)).trans interior_subset)
  refine ⟨h, hdiff_h, fun n z hzn ↦ ?_⟩
  have hn_ex : ∃ m, n ∈ Aseq m := ⟨n + 1, hA_ins n (Finset.mem_insert_self n _)⟩
  let m₀ := Nat.find hn_ex
  have hm₀_mem : n ∈ Aseq m₀ := Nat.find_spec hn_ex
  have hm₀_pos : 0 < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with hm0 | hpos
    · exfalso
      have : Aseq 0 = ∅ := rfl
      rw [hm0, this] at hm₀_mem
      exact Finset.notMem_empty n hm₀_mem
    · exact hpos
  obtain ⟨k, hk_eq⟩ : ∃ k, m₀ = k + 1 := ⟨m₀ - 1, by omega⟩
  have hn_not_Ak : n ∉ Aseq k := Nat.find_min hn_ex (by omega : k < m₀)
  have hn_in_sdiff : n ∈ Aseq (k + 1) \ Aseq k :=
    Finset.mem_sdiff.mpr ⟨hk_eq ▸ hm₀_mem, hn_not_Ak⟩
  have hzK : z ∈ Kseq (k + 1) := hnxt_Isub k (seq k) n hn_in_sdiff hzn
  have hbase_lt : ‖(Pseq (k + 1)).eval z - ψ z‖ < ε n / 2 :=
    hnxt_errI k (seq k) n hn_in_sdiff z hzn
  have hsum_g : Summable (fun j : ℕ ↦ g j z) := (hsum_norm_K (k + 1) z hzK).of_norm
  have hhz_sub : h z - (Pseq (k + 1)).eval z = ∑' i : ℕ, g (i + (k + 1)) z := by
    have hsplit := hsum_g.sum_add_tsum_nat_add (k + 1)
    dsimp [h]
    rw [← hsplit, htele (k + 1) z, add_sub_cancel_left]
  have htail_norm_sum : Summable (fun i : ℕ ↦ ‖g (i + (k + 1)) z‖) :=
    (summable_nat_add_iff (k + 1)).mpr (hsum_norm_K (k + 1) z hzK)
  set Ck1 : ℝ :=
    (insert (k + 1) (Aseq (k + 1))).inf' (Finset.insert_nonempty (k + 1) (Aseq (k + 1))) ε
  have hCk1_le : Ck1 ≤ ε n :=
    Finset.inf'_le ε (Finset.mem_insert_of_mem (hk_eq ▸ hm₀_mem))
  have hmaj_sum : Summable (fun i : ℕ ↦ Ck1 * (1 / 2 : ℝ) ^ (i + (k + 1) + 2)) :=
    (summable_geometric_two.comp_injective (add_left_injective ((k + 1) + 2))).mul_left Ck1
  have htail_le : ‖h z - (Pseq (k + 1)).eval z‖ ≤ ε n / 2 := by
    rw [hhz_sub]
    have hCk1_nonneg : 0 ≤ Ck1 := ((Finset.lt_inf'_iff _).mpr fun m _ ↦ hε m).le
    calc ‖∑' i : ℕ, g (i + (k + 1)) z‖
        ≤ ∑' i : ℕ, ‖g (i + (k + 1)) z‖ := norm_tsum_le_tsum_norm htail_norm_sum
      _ ≤ ∑' i : ℕ, Ck1 * (1 / 2 : ℝ) ^ (i + (k + 1) + 2) :=
          htail_norm_sum.tsum_le_tsum (fun i ↦ htail_bound (k + 1) i z hzK) hmaj_sum
      _ = Ck1 * ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (k + 1) + 2) := tsum_mul_left
      _ ≤ ε n * (1 / 2 : ℝ) :=
          mul_le_mul hCk1_le (half_pow_tail_tsum_le (k + 1))
            (tsum_nonneg fun _ ↦ by positivity) (hε n).le
      _ = ε n / 2 := by ring
  calc ‖h z - ψ z‖
      = ‖(h z - (Pseq (k + 1)).eval z) + ((Pseq (k + 1)).eval z - ψ z)‖ := by ring_nf
    _ ≤ ‖h z - (Pseq (k + 1)).eval z‖ + ‖(Pseq (k + 1)).eval z - ψ z‖ := norm_add_le _ _
    _ < ε n / 2 + ε n / 2 := add_lt_add_of_le_of_lt htail_le hbase_lt
    _ = ε n := add_halves (ε n)

/-- **Minimum-modulus specialization of Runge's entire approximation theorem**:
if $(E_n)_{n \in \mathbb{N}}$ are pairwise disjoint compact subsets of $\mathbb{C}$ with connected
complements satisfying $\inf_{z \in E_n} \|z\| \to \infty$ as $n \to \infty$, $\psi$ is complex
differentiable on an open neighborhood $U \supseteq \bigcup_n E_n$, and $\varepsilon_n > 0$ for
each $n$, then there exists an entire function $h : \mathbb{C} \to \mathbb{C}$ with
$\|h(z) - \psi(z)\| < \varepsilon_n$ for all $n \in \mathbb{N}$ and $z \in E_n$. -/
theorem runge_entire_approx_of_tendsto_sInf {E : ℕ → Set ℂ}
    (hE_cpt : ∀ n, IsCompact (E n))
    (hE_compl : ∀ n, IsConnected (E n)ᶜ)
    (hE_disj : Pairwise (Disjoint on E))
    (hE_min : Filter.Tendsto (fun n ↦ sInf (norm '' E n)) Filter.atTop Filter.atTop)
    {U : Set ℂ} (hU : IsOpen U) (hEU : (⋃ n, E n) ⊆ U)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ U)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ n, ∀ z ∈ E n, ‖h z - ψ z‖ < ε n := by
  refine runge_entire_approx_seq hE_cpt hE_compl hE_disj (fun R ↦ ?_) hU hEU hψ hε
  filter_upwards [tendsto_atTop.mp hE_min R] with n hn z hz
  exact hn.trans (csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ norm_nonneg w⟩ (mem_image_of_mem norm hz))

/-! ### Part 3: Bivariate Maximum Modulus and Partial Order of Growth -/

/-- The closed bidisc $\{p \in \mathbb{C}^2 \mid \|p_0\| \leq r_1,\; \|p_1\| \leq r_2\}$ in
`EuclideanSpace ℂ (Fin 2)`. -/
def closedBidisc2 (r₁ r₂ : ℝ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {p : EuclideanSpace ℂ (Fin 2) | ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂}

/-- Definitional unfolding of `closedBidisc2`. -/
theorem closedBidisc2_def (r₁ r₂ : ℝ) :
    closedBidisc2 r₁ r₂ = {p : EuclideanSpace ℂ (Fin 2) | ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂} := by
  rw [closedBidisc2]

/-- Pointwise membership characterization of `closedBidisc2`. -/
@[simp, grind =]
theorem mem_closedBidisc2_iff {r₁ r₂ : ℝ} {p : EuclideanSpace ℂ (Fin 2)} :
    p ∈ closedBidisc2 r₁ r₂ ↔ ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂ := by
  rw [closedBidisc2_def]; rfl

/-- Compactness of the closed bidisc `{p : EuclideanSpace ℂ (Fin 2) | ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂}`. -/
theorem isCompact_closedBidisc2 (r₁ r₂ : ℝ) :
    IsCompact {p : EuclideanSpace ℂ (Fin 2) | ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂} := by
  have hclosed : IsClosed {p : EuclideanSpace ℂ (Fin 2) | ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂} :=
    (isClosed_le ((PiLp.continuous_apply 2 _ 0).norm) continuous_const).inter
      (isClosed_le ((PiLp.continuous_apply 2 _ 1).norm) continuous_const)
  have hbdd : IsBounded {p : EuclideanSpace ℂ (Fin 2) | ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max r₁ 0 + max r₂ 0, fun p hp ↦ ?_⟩
    have hp0 : ‖p 0‖ ≤ max r₁ 0 := hp.1.trans (le_max_left _ _)
    have hp1 : ‖p 1‖ ≤ max r₂ 0 := hp.2.trans (le_max_left _ _)
    have hsq : ‖p‖ ^ 2 ≤ (max r₁ 0 + max r₂ 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      nlinarith [norm_nonneg (p 0), norm_nonneg (p 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact isCompact_of_isClosed_isBounded hclosed hbdd

/-- The bivariate maximum modulus
$M(r_1, r_2; f) = \sup\{\|f(z, w)\| \mid \|z\| \leq r_1,\; \|w\| \leq r_2\}$ of
$f : \mathbb{C}^2 \to \mathbb{C}$. -/
noncomputable def maxModulus2 (f : EuclideanSpace ℂ (Fin 2) → ℂ) (r₁ r₂ : ℝ) : ℝ :=
  sSup ((norm ∘ f) '' {p : EuclideanSpace ℂ (Fin 2) | ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂})

/-- Definitional unfolding of `maxModulus2`. -/
theorem maxModulus2_def (f : EuclideanSpace ℂ (Fin 2) → ℂ) (r₁ r₂ : ℝ) :
    maxModulus2 f r₁ r₂ =
      sSup ((norm ∘ f) '' {p : EuclideanSpace ℂ (Fin 2) | ‖p 0‖ ≤ r₁ ∧ ‖p 1‖ ≤ r₂}) := by
  rw [maxModulus2]

/-- The positive logarithm $\log^+ x = \max(0, \log x)$ on $\mathbb{R}$. -/
noncomputable def posLog (x : ℝ) : ℝ := max 0 (Real.log x)

/-- Definitional unfolding of `posLog`. -/
theorem posLog_def (x : ℝ) : posLog x = max 0 (Real.log x) := by
  rw [posLog]

/-- `posLog x` is always nonnegative. -/
theorem posLog_nonneg (x : ℝ) : 0 ≤ posLog x := by
  rw [posLog_def]; exact le_max_left 0 _

/-- Monotonicity of `posLog` on `(0, ∞)`. -/
theorem posLog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : posLog x ≤ posLog y := by
  rw [posLog_def, posLog_def]; exact max_le_max_left 0 (Real.log_le_log hx hxy)

/-- When $1 \leq M$, iterating `posLog` agrees with $\log^+(\log M)$ because $\log M \geq 0$. -/
theorem posLog_posLog_eq_posLog_log {M : ℝ} (hM : 1 ≤ M) :
    posLog (posLog M) = posLog (Real.log M) := by
  rw [posLog_def M, max_eq_right (Real.log_nonneg hM)]

/-- The total order of growth
$\rho(f) = \limsup_{r \to \infty} \frac{\log^+ \log^+ M(r, r; f)}{\log r} \in [0, \infty]$ of a
bivariate function $f : \mathbb{C}^2 \to \mathbb{C}$. -/
noncomputable def orderOfGrowth2 (f : EuclideanSpace ℂ (Fin 2) → ℂ) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ ↦ ENNReal.ofReal (posLog (posLog (maxModulus2 f r r)) / Real.log r))
    Filter.atTop

/-- Definitional unfolding of `orderOfGrowth2`. -/
theorem orderOfGrowth2_def (f : EuclideanSpace ℂ (Fin 2) → ℂ) :
    orderOfGrowth2 f =
      Filter.limsup
        (fun r : ℝ ↦ ENNReal.ofReal (posLog (posLog (maxModulus2 f r r)) / Real.log r))
        Filter.atTop := by
  rw [orderOfGrowth2]

/-- The partial order of growth of $f : \mathbb{C}^2 \to \mathbb{C}$ in the first coordinate at
transverse radius $r_2$:
$\rho_1(f; r_2) = \limsup_{r_1 \to \infty} \frac{\log^+ \log^+ M(r_1, r_2; f)}{\log r_1}$. -/
noncomputable def partialOrderZAt (f : EuclideanSpace ℂ (Fin 2) → ℂ) (r₂ : ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun r₁ : ℝ ↦ ENNReal.ofReal (posLog (posLog (maxModulus2 f r₁ r₂)) / Real.log r₁))
    Filter.atTop

/-- Definitional unfolding of `partialOrderZAt`. -/
theorem partialOrderZAt_def (f : EuclideanSpace ℂ (Fin 2) → ℂ) (r₂ : ℝ) :
    partialOrderZAt f r₂ =
      Filter.limsup
        (fun r₁ : ℝ ↦ ENNReal.ofReal (posLog (posLog (maxModulus2 f r₁ r₂)) / Real.log r₁))
        Filter.atTop := by
  rw [partialOrderZAt]

/-- The canonical partial order of growth $\rho_1(f) := \rho_1(f; 1)$ of
$f : \mathbb{C}^2 \to \mathbb{C}$ in the first coordinate. -/
noncomputable def partialOrderZ (f : EuclideanSpace ℂ (Fin 2) → ℂ) : ℝ≥0∞ :=
  partialOrderZAt f 1

/-- Definitional unfolding of `partialOrderZ`. -/
theorem partialOrderZ_def (f : EuclideanSpace ℂ (Fin 2) → ℂ) :
    partialOrderZ f = partialOrderZAt f 1 := by
  rw [partialOrderZ]

/-- Pointwise upper bound $\|f(p)\| \leq M(r_1, r_2; f)$ for a continuous function $f$ on the
closed bidisc $\|p_0\| \leq r_1$, $\|p_1\| \leq r_2$. -/
theorem norm_le_maxModulus2 {f : EuclideanSpace ℂ (Fin 2) → ℂ} (hf : Continuous f)
    {r₁ r₂ : ℝ} {p : EuclideanSpace ℂ (Fin 2)} (hp₁ : ‖p 0‖ ≤ r₁) (hp₂ : ‖p 1‖ ≤ r₂) :
    ‖f p‖ ≤ maxModulus2 f r₁ r₂ := by
  rw [maxModulus2_def]
  exact le_csSup ((isCompact_closedBidisc2 r₁ r₂).image (continuous_norm.comp hf)).bddAbove
    ⟨p, ⟨hp₁, hp₂⟩, rfl⟩

/-- Nonnegativity of `maxModulus2 f r₁ r₂` for continuous $f$ and $r_1, r_2 \geq 0$. -/
theorem maxModulus2_nonneg {f : EuclideanSpace ℂ (Fin 2) → ℂ} (hf : Continuous f)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    0 ≤ maxModulus2 f r₁ r₂ :=
  (norm_nonneg (f 0)).trans
    (norm_le_maxModulus2 hf (by simpa using hr₁) (by simpa using hr₂))

/-- Least-upper-bound property of `maxModulus2`: if $\|f(p)\| \leq C$ on the closed bidisc for
$r_1, r_2 \geq 0$, then $M(r_1, r_2; f) \leq C$. -/
theorem maxModulus2_le_of_forall_le {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    {r₁ r₂ C : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hC : ∀ p : EuclideanSpace ℂ (Fin 2), ‖p 0‖ ≤ r₁ → ‖p 1‖ ≤ r₂ → ‖f p‖ ≤ C) :
    maxModulus2 f r₁ r₂ ≤ C := by
  rw [maxModulus2_def]
  refine csSup_le ⟨‖f 0‖, 0, ⟨by simpa using hr₁, by simpa using hr₂⟩, rfl⟩ ?_
  rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
  exact hC p hp₁ hp₂

/-- Monotonicity of `maxModulus2 f` in both radii for continuous $f$ and nonnegative lower radii. -/
theorem maxModulus2_mono {f : EuclideanSpace ℂ (Fin 2) → ℂ} (hf : Continuous f)
    {r₁ r₁' r₂ r₂' : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') :
    maxModulus2 f r₁ r₂ ≤ maxModulus2 f r₁' r₂' :=
  maxModulus2_le_of_forall_le hr₁ hr₂ fun _ hp₁ hp₂ ↦
    norm_le_maxModulus2 hf (hp₁.trans h₁) (hp₂.trans h₂)

private lemma summable_half_pow_fin2 :
    HasSum (fun α : Fin 2 → ℕ ↦ (1 / 2 : ℝ) ^ α 0 * (1 / 2 : ℝ) ^ α 1) 4 := by
  have hs1 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := hasSum_geometric_two
  have hnorm : Summable (fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ n‖) :=
    summable_geometric_two.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hs_prod : HasSum (fun q : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.2) 4 := by
    have hm := hs1.mul hs1 (summable_mul_of_summable_norm hnorm hnorm)
    norm_num at hm
    exact hm
  let e : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
    { toFun := fun α ↦ (α 0, α 1)
      invFun := fun q ↦ ![q.1, q.2]
      left_inv := fun α ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact e.hasSum_iff.mpr hs_prod

private lemma maxModulus2_le_four_mul_rpow_of_entire {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hf : Differentiable ℂ f) {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ K ≥ (1 : ℝ), ∀ r₁ ≥ (1 : ℝ),
      maxModulus2 f r₁ b ≤
        K * (maxModulus2 f ((2 * r₁) ^ θ⁻¹) a) ^ θ := by
  let F : (Fin 2 → ℂ) → ℂ := fun z ↦ f (WithLp.toLp 2 z)
  have hF_diff : Differentiable ℂ F :=
    hf.comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.differentiable
  have hsub_θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  set Rθ : ℝ := (2 * b / a ^ θ) ^ (1 - θ)⁻¹
  have hRθ_pos : 0 < Rθ :=
    Real.rpow_pos_of_pos (div_pos (by positivity) (Real.rpow_pos_of_pos ha θ)) _
  have haRθ : a ^ θ * Rθ ^ (1 - θ) = 2 * b := by
    dsimp [Rθ]
    rw [← Real.rpow_mul (div_nonneg (by positivity) (Real.rpow_nonneg ha.le θ)),
      inv_mul_cancel₀ hsub_θ.ne', Real.rpow_one,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha θ).ne']
  set Cθ : ℝ := max (maxModulus2 f 1 Rθ) 1
  have hCθ_ge : 1 ≤ Cθ := le_max_right _ _
  refine ⟨4 * Cθ ^ (1 - θ), ?_, fun r₁ _ ↦ ?_⟩
  · have : 1 ≤ Cθ ^ (1 - θ) := Real.one_le_rpow hCθ_ge hsub_θ.le
    linarith
  set ρ₁ : ℝ := (2 * r₁) ^ θ⁻¹
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos (by positivity) _
  have hρ₁_pow : ρ₁ ^ θ = 2 * r₁ := by
    dsimp [ρ₁]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ₀.ne', Real.rpow_one]
  set M₁ : ℝ := maxModulus2 f ρ₁ a
  let c : (Fin 2 → ℕ) → ℂ := Complex.holomorphicTaylorCoeff F 0
  have hc_bound₁ : ∀ α : Fin 2 → ℕ, ‖c α‖ * ρ₁ ^ α 0 * a ^ α 1 ≤ M₁ := by
    intro α
    let Rvec : Fin 2 → ℝ := ![ρ₁, a]
    have hb_tor : ∀ ζ ∈ univ.pi (fun j ↦ sphere (0 : ℂ) (Rvec j)), ‖F ζ‖ ≤ M₁ := fun ζ hζ ↦
      norm_le_maxModulus2 hf.continuous (mem_sphere_zero_iff_norm.mp (hζ 0 trivial)).le
        (mem_sphere_zero_iff_norm.mp (hζ 1 trivial)).le
    have hle := Complex.norm_holomorphicTaylorCoeff_le (c := 0) isOpen_univ
      hF_diff.differentiableOn (Fin.forall_fin_two.mpr ⟨hρ₁_pos, ha⟩) (subset_univ _) hb_tor α
    rw [Fin.prod_univ_two] at hle
    dsimp [Rvec] at hle
    calc ‖c α‖ * ρ₁ ^ α 0 * a ^ α 1
        = ‖c α‖ * (ρ₁ ^ α 0 * a ^ α 1) := mul_assoc _ _ _
      _ ≤ (M₁ * (ρ₁⁻¹ ^ α 0 * a⁻¹ ^ α 1)) * (ρ₁ ^ α 0 * a ^ α 1) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = M₁ * ((ρ₁⁻¹ * ρ₁) ^ α 0 * (a⁻¹ * a) ^ α 1) := by simp only [mul_pow]; ring
      _ = M₁ := by rw [inv_mul_cancel₀ hρ₁_pos.ne', inv_mul_cancel₀ ha.ne', one_pow, one_pow]; ring
  have hc_bound₂ : ∀ α : Fin 2 → ℕ, ‖c α‖ * Rθ ^ α 1 ≤ Cθ := by
    intro α
    let Rvec : Fin 2 → ℝ := ![1, Rθ]
    have hb_tor : ∀ ζ ∈ univ.pi (fun j ↦ sphere (0 : ℂ) (Rvec j)), ‖F ζ‖ ≤ Cθ := fun ζ hζ ↦
      (norm_le_maxModulus2 hf.continuous (mem_sphere_zero_iff_norm.mp (hζ 0 trivial)).le
        (mem_sphere_zero_iff_norm.mp (hζ 1 trivial)).le).trans (le_max_left _ _)
    have hle := Complex.norm_holomorphicTaylorCoeff_le (c := 0) isOpen_univ
      hF_diff.differentiableOn (Fin.forall_fin_two.mpr ⟨zero_lt_one, hRθ_pos⟩)
      (subset_univ _) hb_tor α
    rw [Fin.prod_univ_two] at hle
    dsimp [Rvec] at hle
    rw [inv_one, one_pow, one_mul] at hle
    calc ‖c α‖ * Rθ ^ α 1 ≤ (Cθ * Rθ⁻¹ ^ α 1) * Rθ ^ α 1 :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg hRθ_pos.le _)
      _ = Cθ * (Rθ⁻¹ * Rθ) ^ α 1 := by rw [mul_assoc, ← mul_pow]
      _ = Cθ := by rw [inv_mul_cancel₀ hRθ_pos.ne', one_pow, mul_one]
  have hterm_bound : ∀ α : Fin 2 → ℕ,
      ‖c α‖ * r₁ ^ α 0 * b ^ α 1 ≤
        (Cθ ^ (1 - θ) * M₁ ^ θ) * ((1 / 2 : ℝ) ^ α 0 * (1 / 2 : ℝ) ^ α 1) := by
    intro α
    have hLHS₁ := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ₁_pos.le _)) (pow_nonneg ha.le _))
      (hc_bound₁ α) hθ₀.le
    have hLHS₂ := Real.rpow_le_rpow
      (mul_nonneg (norm_nonneg _) (pow_nonneg hRθ_pos.le _)) (hc_bound₂ α) hsub_θ.le
    have hprod_le := mul_le_mul hLHS₂ hLHS₁ (by positivity) (by positivity)
    have hprod_eq :
        (‖c α‖ * Rθ ^ α 1) ^ (1 - θ) * (‖c α‖ * ρ₁ ^ α 0 * a ^ α 1) ^ θ =
          ‖c α‖ * (2 * r₁) ^ α 0 * (2 * b) ^ α 1 := by
      rw [Real.mul_rpow (norm_nonneg _) (pow_nonneg hRθ_pos.le _),
        Real.mul_rpow (mul_nonneg (norm_nonneg _) (pow_nonneg hρ₁_pos.le _)) (pow_nonneg ha.le _),
        Real.mul_rpow (norm_nonneg _) (pow_nonneg hρ₁_pos.le _),
        ← Real.rpow_natCast Rθ, ← Real.rpow_mul hRθ_pos.le, ← Real.rpow_natCast ρ₁,
        ← Real.rpow_mul hρ₁_pos.le, ← Real.rpow_natCast a, ← Real.rpow_mul ha.le]
      have hnorm_c : ‖c α‖ ^ (1 - θ) * ‖c α‖ ^ θ = ‖c α‖ := by
        rcases eq_or_lt_of_le (norm_nonneg (c α)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hsub_θ.ne', zero_mul]
        · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      have hρ_term : ρ₁ ^ ((α 0 : ℝ) * θ) = (2 * r₁) ^ α 0 := by
        rw [mul_comm (α 0 : ℝ) θ, Real.rpow_mul hρ₁_pos.le, hρ₁_pow, Real.rpow_natCast]
      have hb_term : Rθ ^ ((α 1 : ℝ) * (1 - θ)) * a ^ ((α 1 : ℝ) * θ) = (2 * b) ^ α 1 := by
        rw [mul_comm (α 1 : ℝ) (1 - θ), Real.rpow_mul hRθ_pos.le, mul_comm (α 1 : ℝ) θ,
          Real.rpow_mul ha.le, Real.rpow_natCast, Real.rpow_natCast, ← mul_pow, mul_comm, haRθ]
      calc (‖c α‖ ^ (1 - θ) * Rθ ^ (↑(α 1) * (1 - θ))) *
              (‖c α‖ ^ θ * ρ₁ ^ (↑(α 0) * θ) * a ^ (↑(α 1) * θ))
          = (‖c α‖ ^ (1 - θ) * ‖c α‖ ^ θ) * ρ₁ ^ (↑(α 0) * θ) *
              (Rθ ^ (↑(α 1) * (1 - θ)) * a ^ (↑(α 1) * θ)) := by ring
        _ = ‖c α‖ * (2 * r₁) ^ α 0 * (2 * b) ^ α 1 := by rw [hnorm_c, hρ_term, hb_term]
    rw [hprod_eq] at hprod_le
    have hscale :
        ‖c α‖ * r₁ ^ α 0 * b ^ α 1 =
          (‖c α‖ * (2 * r₁) ^ α 0 * (2 * b) ^ α 1) *
            ((1 / 2 : ℝ) ^ α 0 * (1 / 2 : ℝ) ^ α 1) := by
      rw [mul_pow 2 r₁, mul_pow 2 b]
      have h20 : (2 : ℝ) ^ α 0 * (1 / 2 : ℝ) ^ α 0 = 1 := by rw [← mul_pow]; norm_num
      have h21 : (2 : ℝ) ^ α 1 * (1 / 2 : ℝ) ^ α 1 = 1 := by rw [← mul_pow]; norm_num
      calc ‖c α‖ * r₁ ^ α 0 * b ^ α 1
          = ‖c α‖ * r₁ ^ α 0 * ((2 : ℝ) ^ α 0 * (1 / 2 : ℝ) ^ α 0) * b ^ α 1 *
              ((2 : ℝ) ^ α 1 * (1 / 2 : ℝ) ^ α 1) := by rw [h20, h21]; ring
        _ = (‖c α‖ * (2 ^ α 0 * r₁ ^ α 0) * (2 ^ α 1 * b ^ α 1)) *
              ((1 / 2) ^ α 0 * (1 / 2) ^ α 1) := by ring
    rw [hscale]; exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
  refine maxModulus2_le_of_forall_le (by positivity) hb.le fun p hp₁ hp₂ ↦ ?_
  let z : Fin 2 → ℂ := fun j ↦ p j
  have hhasSum : HasSum (fun α : Fin 2 → ℕ ↦ (∏ j, z j ^ α j) • c α) (f p) :=
    Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      isOpen_univ Complex.isCompleteReinhardt_univ hF_diff.differentiableOn (mem_univ z)
  have hmaj_hasSum := summable_half_pow_fin2.mul_left (Cθ ^ (1 - θ) * M₁ ^ θ)
  have hnorm_le_term : ∀ α : Fin 2 → ℕ,
      ‖(∏ j, z j ^ α j) • c α‖ ≤
        (Cθ ^ (1 - θ) * M₁ ^ θ) * ((1 / 2 : ℝ) ^ α 0 * (1 / 2 : ℝ) ^ α 1) := by
    intro α; rw [norm_smul, norm_prod, Fin.prod_univ_two, norm_pow, norm_pow]
    have hz0 : ‖z 0‖ ^ α 0 ≤ r₁ ^ α 0 := pow_le_pow_left₀ (norm_nonneg _) hp₁ _
    have hz1 : ‖z 1‖ ^ α 1 ≤ b ^ α 1 := pow_le_pow_left₀ (norm_nonneg _) hp₂ _
    have h1 : (‖z 0‖ ^ α 0 * ‖z 1‖ ^ α 1) * ‖c α‖ ≤ ‖c α‖ * r₁ ^ α 0 * b ^ α 1 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul hz0 hz1 (by positivity) (by positivity)) (norm_nonneg (c α))
      linarith
    exact h1.trans (hterm_bound α)
  have hnorm_sum : Summable (fun α : Fin 2 → ℕ ↦ ‖(∏ j, z j ^ α j) • c α‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le_term hmaj_hasSum.summable
  rw [← hhasSum.tsum_eq]
  calc ‖∑' α : Fin 2 → ℕ, (∏ j, z j ^ α j) • c α‖
      ≤ ∑' α : Fin 2 → ℕ, ‖(∏ j, z j ^ α j) • c α‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' α : Fin 2 → ℕ, (Cθ ^ (1 - θ) * M₁ ^ θ) * ((1 / 2 : ℝ) ^ α 0 * (1 / 2 : ℝ) ^ α 1) :=
        hnorm_sum.tsum_le_tsum hnorm_le_term hmaj_hasSum.summable
    _ = 4 * Cθ ^ (1 - θ) * M₁ ^ θ := by rw [hmaj_hasSum.tsum_eq]; ring

private lemma posLog_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    posLog x ≤ posLog y := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [posLog_def 0, Real.log_zero, max_self]; exact posLog_nonneg y
  · exact posLog_mono hx_pos hxy

private lemma posLog_posLog_mul_rpow_le {K M θ : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    posLog (posLog (K * M ^ θ)) ≤ posLog (Real.log K + 1) + posLog (posLog M) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hKM_nonneg : 0 ≤ K * M ^ θ := mul_nonneg hK_pos.le (Real.rpow_nonneg hM θ)
  by_cases hM_le : M ≤ Real.exp 1
  · have hMθ : M ^ θ ≤ Real.exp θ := by
      calc M ^ θ ≤ (Real.exp 1) ^ θ := Real.rpow_le_rpow hM hM_le hθ₀.le
        _ = Real.exp θ := by rw [← Real.exp_mul, one_mul]
    have hKM_le : K * M ^ θ ≤ K * Real.exp 1 :=
      (mul_le_mul_of_nonneg_left hMθ hK_pos.le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hθ₁.le) hK_pos.le)
    have hKe_ge1 : 1 ≤ K * Real.exp 1 :=
      one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp zero_le_one)
    have hp1 : posLog (K * M ^ θ) ≤ Real.log K + 1 := by
      calc posLog (K * M ^ θ)
          ≤ posLog (K * Real.exp 1) := posLog_mono_nonneg hKM_nonneg hKM_le
        _ = Real.log (K * Real.exp 1) := by
            rw [posLog_def]; exact max_eq_right (Real.log_nonneg hKe_ge1)
        _ = Real.log K + 1 := by
            rw [Real.log_mul hK_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    calc posLog (posLog (K * M ^ θ))
        ≤ posLog (Real.log K + 1) := posLog_mono_nonneg (posLog_nonneg _) hp1
      _ ≤ posLog (Real.log K + 1) + posLog (posLog M) :=
          le_add_of_nonneg_right (posLog_nonneg _)
  · push Not at hM_le
    have hM_gt1 : 1 < M := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hM_le
    have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
    have hlogM_gt1 : 1 < Real.log M := by
      rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) hM_pos]
    have hKM_gt1 : 1 < K * M ^ θ :=
      lt_of_lt_of_le (Real.one_lt_rpow hM_gt1 hθ₀)
        (le_mul_of_one_le_left (Real.rpow_pos_of_pos hM_pos θ).le hK)
    have hpKM : posLog (K * M ^ θ) = Real.log K + θ * Real.log M := by
      rw [posLog_def, max_eq_right (Real.log_nonneg hKM_gt1.le),
        Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hM_pos θ).ne',
        Real.log_rpow hM_pos]
    have hpM : posLog M = Real.log M := by
      rw [posLog_def]; exact max_eq_right (Real.log_nonneg hM_gt1.le)
    have hppM : posLog (posLog M) = Real.log (Real.log M) := by
      rw [hpM, posLog_def, max_eq_right (Real.log_nonneg hlogM_gt1.le)]
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
    have hsum_nn : 0 ≤ Real.log K + θ * Real.log M := by positivity
    have hsum_le : Real.log K + θ * Real.log M ≤ (Real.log K + 1) * Real.log M := by nlinarith
    have hprod_ge1 : 1 ≤ (Real.log K + 1) * Real.log M :=
      one_le_mul_of_one_le_of_one_le (by linarith) hlogM_gt1.le
    rw [hpKM, hppM]
    have hlog_prod :
        posLog ((Real.log K + 1) * Real.log M) =
          Real.log (Real.log K + 1) + Real.log (Real.log M) := by
      rw [posLog_def, max_eq_right (Real.log_nonneg hprod_ge1),
        Real.log_mul (by linarith) (by linarith)]
    calc posLog (Real.log K + θ * Real.log M)
        ≤ posLog ((Real.log K + 1) * Real.log M) :=
          posLog_mono_nonneg hsum_nn hsum_le
      _ = Real.log (Real.log K + 1) + Real.log (Real.log M) := hlog_prod
      _ ≤ posLog (Real.log K + 1) + Real.log (Real.log M) := by
          rw [posLog_def]
          exact add_le_add (le_max_right 0 (Real.log (Real.log K + 1))) le_rfl

private lemma partialOrderZAt_le_mul_inv_theta {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hf : Differentiable ℂ f) {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    partialOrderZAt f b ≤ ENNReal.ofReal θ⁻¹ * partialOrderZAt f a := by
  obtain ⟨K, hK₁, hKbound⟩ := maxModulus2_le_four_mul_rpow_of_entire hf ha hb hθ₀ hθ₁
  set C₀ : ℝ := posLog (Real.log K + 1)
  let gA : ℝ → ℝ≥0∞ := fun ρ ↦
    ENNReal.ofReal (posLog (posLog (maxModulus2 f ρ a)) / Real.log ρ)
  let gB : ℝ → ℝ≥0∞ := fun r₁ ↦
    ENNReal.ofReal (posLog (posLog (maxModulus2 f r₁ b)) / Real.log r₁)
  let φ : ℝ → ℝ := fun r₁ ↦ (2 * r₁) ^ θ⁻¹
  have hφ_tendsto : Tendsto φ atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hθ₀)).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
  let uConst : ℝ → ℝ≥0∞ := fun r₁ ↦ ENNReal.ofReal (C₀ / Real.log r₁)
  let uRatio : ℝ → ℝ≥0∞ := fun r₁ ↦
    ENNReal.ofReal (Real.log (φ r₁) / Real.log r₁)
  have hev_le : ∀ᶠ r₁ : ℝ in atTop, gB r₁ ≤ uConst r₁ + uRatio r₁ * gA (φ r₁) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r₁ hr₁
    have hlog_pos : 0 < Real.log r₁ := Real.log_pos hr₁
    have hφ_gt1 : 1 < φ r₁ := by
      dsimp [φ]; exact Real.one_lt_rpow (by linarith) (inv_pos.mpr hθ₀)
    have hlogφ_pos : 0 < Real.log (φ r₁) := Real.log_pos hφ_gt1
    have hM_nn : 0 ≤ maxModulus2 f (φ r₁) a :=
      maxModulus2_nonneg hf.continuous (zero_lt_one.trans hφ_gt1).le ha.le
    have hMb_nn : 0 ≤ maxModulus2 f r₁ b :=
      maxModulus2_nonneg hf.continuous (zero_lt_one.trans hr₁).le hb.le
    have hpp_le : posLog (posLog (maxModulus2 f r₁ b)) ≤
        C₀ + posLog (posLog (maxModulus2 f (φ r₁) a)) :=
      (posLog_mono_nonneg (posLog_nonneg _)
        (posLog_mono_nonneg hMb_nn (hKbound r₁ hr₁.le))).trans
        (posLog_posLog_mul_rpow_le hK₁ hM_nn hθ₀ hθ₁)
    have hdiv_le : posLog (posLog (maxModulus2 f r₁ b)) / Real.log r₁ ≤
        C₀ / Real.log r₁ + (Real.log (φ r₁) / Real.log r₁) *
          (posLog (posLog (maxModulus2 f (φ r₁) a)) / Real.log (φ r₁)) := by
      have hrw : (Real.log (φ r₁) / Real.log r₁) *
          (posLog (posLog (maxModulus2 f (φ r₁) a)) / Real.log (φ r₁)) =
          posLog (posLog (maxModulus2 f (φ r₁) a)) / Real.log r₁ := by
        field_simp [hlog_pos.ne', hlogφ_pos.ne']
      rw [hrw, ← add_div]; exact div_le_div_of_nonneg_right hpp_le hlog_pos.le
    have hC0_nn : 0 ≤ C₀ / Real.log r₁ := div_nonneg (posLog_nonneg _) hlog_pos.le
    have hRat_nn : 0 ≤ Real.log (φ r₁) / Real.log r₁ := div_nonneg hlogφ_pos.le hlog_pos.le
    have hgA_nn : 0 ≤ posLog (posLog (maxModulus2 f (φ r₁) a)) / Real.log (φ r₁) :=
      div_nonneg (posLog_nonneg _) hlogφ_pos.le
    dsimp [gB, uConst, uRatio, gA]
    refine (ENNReal.ofReal_le_ofReal hdiv_le).trans_eq ?_
    rw [ENNReal.ofReal_add hC0_nn (mul_nonneg hRat_nn hgA_nn), ENNReal.ofReal_mul hRat_nn]
  have hcomp_le : limsup (fun r₁ ↦ gA (φ r₁)) atTop ≤ partialOrderZAt f a :=
    hφ_tendsto.limsup_comp_le_limsup (f := atTop) (u := gA) (v := φ)
      (IsBoundedUnder.isCoboundedUnder_le
        ⟨(0 : ℝ≥0∞), eventually_map.mpr (Eventually.of_forall fun _ ↦ bot_le)⟩)
      ⟨(⊤ : ℝ≥0∞), eventually_map.mpr (Eventually.of_forall fun _ ↦ le_top)⟩
  have huConst_tendsto : Tendsto uConst atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      ((Real.isLittleO_const_log_atTop (c := C₀)).tendsto_div_nhds_zero)
  have huRatio_tendsto : Tendsto uRatio atTop (𝓝 (ENNReal.ofReal θ⁻¹)) := by
    refine (ENNReal.continuous_ofReal.tendsto θ⁻¹).comp ?_
    have hcongr : (fun r₁ : ℝ ↦ Real.log (φ r₁) / Real.log r₁) =ᶠ[atTop]
        fun r₁ : ℝ ↦ θ⁻¹ * (Real.log 2 / Real.log r₁ + 1) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r₁ hr₁
      have hlog_ne : Real.log r₁ ≠ 0 := (Real.log_pos hr₁).ne'
      dsimp [φ]; rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) (by positivity)]
      field_simp [hlog_ne]
    refine Tendsto.congr' hcongr.symm ?_
    have h0 : Tendsto (fun r₁ : ℝ ↦ Real.log 2 / Real.log r₁) atTop (𝓝 0) :=
      (Real.isLittleO_const_log_atTop (c := Real.log 2)).tendsto_div_nhds_zero
    simpa only [zero_add, mul_one] using (h0.add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul θ⁻¹
  have hmul_le : limsup (fun r₁ ↦ uConst r₁ + uRatio r₁ * gA (φ r₁)) atTop ≤
      ENNReal.ofReal θ⁻¹ * partialOrderZAt f a := by
    by_cases htop : partialOrderZAt f a = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hθ₀)).ne']; exact le_top
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact le_top
    lift c to ℝ≥0 using hc_top
    have hne_top : ENNReal.ofReal θ⁻¹ * partialOrderZAt f a ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
    have hlt_real : (ENNReal.ofReal θ⁻¹ * partialOrderZAt f a).toReal < (c : ℝ) :=
      (ENNReal.toReal_lt_toReal hne_top ENNReal.coe_ne_top).mpr hc
    set ρ : ℝ := (partialOrderZAt f a).toReal
    have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
    set ε : ℝ := ((c : ℝ) - θ⁻¹ * ρ) / 3
    have hε : 0 < ε := by
      have hmul_eq : (ENNReal.ofReal θ⁻¹ * partialOrderZAt f a).toReal = θ⁻¹ * ρ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hθ₀).le]
      dsimp [ε]; linarith
    set η : ℝ := ε / (1 + ρ)
    have hη : 0 < η := div_pos hε (by linarith)
    set δ : ℝ := ε / (θ⁻¹ + η + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have h1 : ∀ᶠ r₁ in atTop, uConst r₁ < ENNReal.ofReal ε :=
      huConst_tendsto.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    have h2 : ∀ᶠ r₁ in atTop, uRatio r₁ < ENNReal.ofReal (θ⁻¹ + η) :=
      huRatio_tendsto.eventually (Iio_mem_nhds
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
    have h3 : ∀ᶠ r₁ in atTop, gA (φ r₁) < partialOrderZAt f a + ENNReal.ofReal δ :=
      eventually_lt_of_limsup_lt
        (hcomp_le.trans_lt (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hδ).ne'))
    refine limsup_le_of_le
      ⟨0, fun a ha ↦ (eventually_map.mp ha).exists.elim fun _ hx ↦ bot_le.trans hx⟩ ?_
    filter_upwards [h1, h2, h3] with r₁ hr1 hr2 hr3
    have hne_rhs : ENNReal.ofReal ε +
        ENNReal.ofReal (θ⁻¹ + η) * (partialOrderZAt f a + ENNReal.ofReal δ) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top⟩)⟩
    refine (add_le_add hr1.le (mul_le_mul hr2.le hr3.le bot_le bot_le)).trans ?_
    rw [← ENNReal.toReal_le_toReal hne_rhs ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top⟩)),
      ENNReal.toReal_mul, ENNReal.toReal_add htop ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hδ.le]
    have hηρ : η * ρ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    have hδ_prod : (θ⁻¹ + η) * δ ≤ ε := by
      dsimp [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < θ⁻¹ + η + 1)]; nlinarith
    have heps : ε + (θ⁻¹ + η) * (ρ + δ) ≤ 3 * ε + θ⁻¹ * ρ := by linarith
    dsimp [ε] at heps ⊢; linarith
  calc partialOrderZAt f b
      = limsup gB atTop := rfl
    _ ≤ limsup (fun r₁ ↦ uConst r₁ + uRatio r₁ * gA (φ r₁)) atTop := limsup_le_limsup hev_le
    _ ≤ ENNReal.ofReal θ⁻¹ * partialOrderZAt f a := hmul_le

/-- For an entire bivariate map $f : \mathbb{C}^2 \to \mathbb{C}$, the partial order of growth
$\rho_1(f; r_2)$ in the first coordinate is independent of the choice of transverse radius
$r_2 > 0$: for any $a, b > 0$, `partialOrderZAt f a = partialOrderZAt f b`. -/
theorem partialOrderZAt_eq_partialOrderZAt {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hf : Differentiable ℂ f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    partialOrderZAt f a = partialOrderZAt f b := by
  have hle : ∀ {x y : ℝ}, 0 < x → 0 < y → partialOrderZAt f y ≤ partialOrderZAt f x := by
    intro x y hx hy
    by_cases htop : partialOrderZAt f x = ⊤
    · rw [htop]; exact le_top
    have hθ_all : ∀ k : ℕ,
        partialOrderZAt f y ≤
          ENNReal.ofReal (((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹ * partialOrderZAt f x := fun k ↦
      partialOrderZAt_le_mul_inv_theta hf hx hy (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith)
    have htend : Tendsto
        (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹ * partialOrderZAt f x)
        atTop (𝓝 (partialOrderZAt f x)) := by
      have hreal : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹) atTop (𝓝 1) := by
        have heq : (fun k : ℕ ↦ (((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹) =
            fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1) := by
          ext k
          have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1]; ring
        rw [heq]
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have henn : Tendsto
          (fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹) atTop (𝓝 1) := by
        simpa only [Function.comp_def, ENNReal.ofReal_one] using
          (ENNReal.continuous_ofReal.tendsto 1).comp hreal
      simpa using ENNReal.Tendsto.mul_const henn (Or.inr htop)
    exact ge_of_tendsto htend (Eventually.of_forall hθ_all)
  exact le_antisymm (hle hb ha) (hle ha hb)

/-- For an entire bivariate map $f : \mathbb{C}^2 \to \mathbb{C}$ and any $r_2 > 0$,
`partialOrderZAt f r₂ = partialOrderZ f`. -/
theorem partialOrderZAt_eq_partialOrderZ {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hf : Differentiable ℂ f) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    partialOrderZAt f r₂ = partialOrderZ f :=
  partialOrderZAt_eq_partialOrderZAt hf hr₂ zero_lt_one

/-- **Large-radius modulus bound from partial order**:
if $f : \mathbb{C}^2 \to \mathbb{C}$ is entire, $r_2 > 0$, $\beta > 0$, and
`partialOrderZ f < ENNReal.ofReal β`, then there exists $L > 0$ such that
$M(\sigma, r_2; f) \leq \exp(\sigma^\beta)$ for all $\sigma \geq L$. -/
theorem exists_maxModulus2_le_exp_rpow_of_partialOrderZ_lt
    {f : EuclideanSpace ℂ (Fin 2) → ℂ} (hf : Differentiable ℂ f)
    {r₂ : ℝ} (hr₂ : 0 < r₂) {β : ℝ} (hβ : 0 < β)
    (hord : partialOrderZ f < ENNReal.ofReal β) :
    ∃ L : ℝ, 0 < L ∧ ∀ σ : ℝ, L ≤ σ → maxModulus2 f σ r₂ ≤ Real.exp (σ ^ β) := by
  rw [← partialOrderZAt_eq_partialOrderZ hf hr₂] at hord
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hord)
  set L : ℝ := max R 2
  refine ⟨L, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _), fun σ hσ ↦ ?_⟩
  have hσ_gt1 : 1 < σ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_right R 2).trans hσ)
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ_gt1
  have hlogσ_pos : 0 < Real.log σ := Real.log_pos hσ_gt1
  have hpp_lt : posLog (posLog (maxModulus2 f σ r₂)) < β * Real.log σ :=
    (div_lt_iff₀ hlogσ_pos).mp ((ENNReal.ofReal_lt_ofReal_iff hβ).mp
      (hR σ ((le_max_left R 2).trans hσ)))
  by_cases hM_le1 : maxModulus2 f σ r₂ ≤ 1
  · exact hM_le1.trans (Real.one_le_exp (Real.rpow_nonneg hσ_pos.le β))
  · push Not at hM_le1
    have hM_pos : 0 < maxModulus2 f σ r₂ := zero_lt_one.trans hM_le1
    have hlog_pos : 0 < Real.log (maxModulus2 f σ r₂) := Real.log_pos hM_le1
    have hp_eq : posLog (maxModulus2 f σ r₂) = Real.log (maxModulus2 f σ r₂) := by
      rw [posLog_def]; exact max_eq_right hlog_pos.le
    rw [hp_eq, posLog_def] at hpp_lt
    have hlog_log_lt : Real.log (Real.log (maxModulus2 f σ r₂)) < β * Real.log σ :=
      (le_max_right 0 _).trans_lt hpp_lt
    have hlog_lt : Real.log (maxModulus2 f σ r₂) < σ ^ β := by
      have hexp := Real.exp_lt_exp.mpr hlog_log_lt
      rw [Real.exp_log hlog_pos] at hexp
      rwa [Real.rpow_def_of_pos hσ_pos, mul_comm (Real.log σ) β]
    have hexp2 := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log hM_pos] at hexp2
    exact hexp2.le

/-! ### Concrete Partial-Order Benchmarks -/

/-- The partial order in $z$ of any constant map $(z, w) \mapsto c$ is $0$. -/
theorem partialOrderZ_const (c : ℂ) :
    partialOrderZ (fun _ : EuclideanSpace ℂ (Fin 2) ↦ c) = 0 := by
  rw [partialOrderZ_def, partialOrderZAt_def]
  have hcongr :
      (fun r₁ : ℝ ↦ ENNReal.ofReal
        (posLog (posLog (maxModulus2 (fun _ ↦ c) r₁ 1)) / Real.log r₁)) =ᶠ[atTop]
      fun r₁ : ℝ ↦ ENNReal.ofReal (posLog (posLog ‖c‖) / Real.log r₁) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r₁ hr₁
    have hM : maxModulus2 (fun _ ↦ c) r₁ 1 = ‖c‖ := by
      refine le_antisymm
        (maxModulus2_le_of_forall_le hr₁ zero_le_one fun _ _ _ ↦ le_rfl) ?_
      exact norm_le_maxModulus2 (p := (0 : EuclideanSpace ℂ (Fin 2))) continuous_const
        (by simpa using hr₁) (by simp)
    rw [hM]
  rw [limsup_congr hcongr]
  have ht : Tendsto (fun r₁ : ℝ ↦ ENNReal.ofReal (posLog (posLog ‖c‖) / Real.log r₁))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      ((Real.isLittleO_const_log_atTop (c := posLog (posLog ‖c‖))).tendsto_div_nhds_zero)
  exact ht.limsup_eq

/-- The partial order in $z$ of $(z, w) \mapsto \exp(z)$ is $1$. -/
theorem partialOrderZ_exp_z :
    partialOrderZ (fun p : EuclideanSpace ℂ (Fin 2) ↦ Complex.exp (p 0)) = 1 := by
  rw [partialOrderZ_def, partialOrderZAt_def]
  have hcongr :
      (fun r₁ : ℝ ↦ ENNReal.ofReal
        (posLog (posLog (maxModulus2 (fun p ↦ Complex.exp (p 0)) r₁ 1)) / Real.log r₁)) =ᶠ[atTop]
      fun _ : ℝ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with r₁ hr₁
    have hr₁_gt1 : 1 < r₁ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hr₁
    have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
    have hM : maxModulus2 (fun p ↦ Complex.exp (p 0)) r₁ 1 = Real.exp r₁ := by
      refine le_antisymm
        (maxModulus2_le_of_forall_le hr₁_pos.le zero_le_one fun p hp₁ _ ↦ ?_) ?_
      · rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm (p 0)).trans hp₁)
      · let p₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(r₁ : ℂ), 0]
        have hp₀_val : ‖Complex.exp (p₀ 0)‖ = Real.exp r₁ := by
          change ‖Complex.exp (r₁ : ℂ)‖ = Real.exp r₁
          rw [Complex.norm_exp, Complex.ofReal_re]
        rw [← hp₀_val]
        exact norm_le_maxModulus2 (Complex.continuous_exp.comp (PiLp.continuous_apply 2 _ 0))
          (by change ‖(r₁ : ℂ)‖ ≤ r₁; rw [Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le])
          (by change ‖(0 : ℂ)‖ ≤ 1; simp)
    have hlog_r₁_pos : 0 < Real.log r₁ := Real.log_pos hr₁_gt1
    have hp1 : posLog (Real.exp r₁) = r₁ := by
      rw [posLog_def, Real.log_exp, max_eq_right hr₁_pos.le]
    have hp2 : posLog r₁ = Real.log r₁ := by rw [posLog_def, max_eq_right hlog_r₁_pos.le]
    rw [hM, hp1, hp2, div_self hlog_r₁_pos.ne', ENNReal.ofReal_one]
  rw [limsup_congr hcongr, limsup_const]

/-- The partial order in $z$ of $(z, w) \mapsto \exp(\exp(z))$ is $\top = \infty$. -/
theorem partialOrderZ_exp_exp_z :
    partialOrderZ
      (fun p : EuclideanSpace ℂ (Fin 2) ↦ Complex.exp (Complex.exp (p 0))) = ⊤ := by
  rw [partialOrderZ_def, partialOrderZAt_def, eq_top_iff]
  refine le_of_forall_lt fun b hb ↦ ?_
  lift b to ℝ≥0 using hb.ne
  set B : ℝ := (b : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hlt : (b : ℝ≥0∞) < ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by dsimp [B]; linarith)
  refine hlt.trans_le ?_
  have hev : ∀ᶠ r₁ : ℝ in atTop,
      ENNReal.ofReal B ≤
        ENNReal.ofReal
          (posLog (posLog (maxModulus2
            (fun p ↦ Complex.exp (Complex.exp (p 0))) r₁ 1)) / Real.log r₁) := by
    have hdiv_tendsto : Tendsto (fun r₁ : ℝ ↦ r₁ / Real.log r₁) atTop atTop := by
      have h0 : Tendsto (fun r₁ : ℝ ↦ Real.log r₁ / r₁) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have hpos : ∀ᶠ r₁ : ℝ in atTop, 0 < Real.log r₁ / r₁ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with r₁ hr₁
        exact div_pos (Real.log_pos hr₁) (zero_lt_one.trans hr₁)
      exact (Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩)).congr fun r₁ ↦ inv_div (Real.log r₁) r₁
    filter_upwards [eventually_gt_atTop (1 : ℝ), hdiv_tendsto.eventually_ge_atTop B]
      with r₁ hr₁ hBr₁
    have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁
    have hlog_pos : 0 < Real.log r₁ := Real.log_pos hr₁
    let p₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(r₁ : ℂ), 0]
    have hcont : Continuous
        (fun p : EuclideanSpace ℂ (Fin 2) ↦ Complex.exp (Complex.exp (p 0))) :=
      Complex.continuous_exp.comp (Complex.continuous_exp.comp (PiLp.continuous_apply 2 _ 0))
    have hM_ge : Real.exp (Real.exp r₁) ≤
        maxModulus2 (fun p ↦ Complex.exp (Complex.exp (p 0))) r₁ 1 := by
      have hp₀_val : ‖Complex.exp (Complex.exp (p₀ 0))‖ = Real.exp (Real.exp r₁) := by
        change ‖Complex.exp (Complex.exp (r₁ : ℂ))‖ = Real.exp (Real.exp r₁)
        rw [Complex.norm_exp, ← Complex.ofReal_exp, Complex.ofReal_re]
      rw [← hp₀_val]
      exact norm_le_maxModulus2 hcont
        (by change ‖(r₁ : ℂ)‖ ≤ r₁; rw [Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le])
        (by change ‖(0 : ℂ)‖ ≤ 1; simp)
    have hp1 : r₁ ≤ posLog (posLog (maxModulus2
        (fun p ↦ Complex.exp (Complex.exp (p 0))) r₁ 1)) := by
      have h1 : Real.exp r₁ ≤ posLog (maxModulus2
          (fun p ↦ Complex.exp (Complex.exp (p 0))) r₁ 1) := by
        calc Real.exp r₁
            = posLog (Real.exp (Real.exp r₁)) := by
              rw [posLog_def, Real.log_exp, max_eq_right (Real.exp_pos r₁).le]
          _ ≤ posLog (maxModulus2 (fun p ↦ Complex.exp (Complex.exp (p 0))) r₁ 1) :=
              posLog_mono (Real.exp_pos _) hM_ge
      calc r₁ = posLog (Real.exp r₁) := by
            rw [posLog_def, Real.log_exp, max_eq_right hr₁_pos.le]
        _ ≤ posLog (posLog (maxModulus2
              (fun p ↦ Complex.exp (Complex.exp (p 0))) r₁ 1)) :=
            posLog_mono (Real.exp_pos _) h1
    exact ENNReal.ofReal_le_ofReal (hBr₁.trans (div_le_div_of_nonneg_right hp1 hlog_pos.le))
  rw [← limsup_const (f := (atTop : Filter ℝ)) (ENNReal.ofReal B)]
  exact limsup_le_limsup hev

/-- The partial order in $z$ of the genuinely bivariate map $(z, w) \mapsto z^2 + \exp(w)$ is $0$
(polynomial growth in $z$, despite exponential growth in $w$). -/
theorem partialOrderZ_sq_z_add_exp_w :
    partialOrderZ
      (fun p : EuclideanSpace ℂ (Fin 2) ↦ p 0 ^ 2 + Complex.exp (p 1)) = 0 := by
  rw [partialOrderZ_def, partialOrderZAt_def, ← nonpos_iff_eq_zero]
  have hev : ∀ᶠ r₁ : ℝ in atTop,
      ENNReal.ofReal
        (posLog (posLog (maxModulus2
          (fun p ↦ p 0 ^ 2 + Complex.exp (p 1)) r₁ 1)) / Real.log r₁) ≤
      ENNReal.ofReal ((Real.log 3 + Real.log (Real.log r₁)) / Real.log r₁) := by
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with r₁ hr₁
    have hr₁_gt_e : Real.exp 1 < r₁ :=
      (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2)).trans_le hr₁
    have hr₁_gt1 : 1 < r₁ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hr₁_gt_e
    have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
    have hlog_ge2 : 2 ≤ Real.log r₁ := by
      have := Real.log_le_log (Real.exp_pos 2) hr₁; rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log r₁ := by linarith
    have hM_le : maxModulus2 (fun p ↦ p 0 ^ 2 + Complex.exp (p 1)) r₁ 1 ≤ r₁ ^ 3 := by
      refine maxModulus2_le_of_forall_le hr₁_pos.le zero_le_one fun p hp₁ hp₂ ↦ ?_
      have h0 : ‖p 0 ^ 2‖ ≤ r₁ ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hp₁ 2
      have h1 : ‖Complex.exp (p 1)‖ ≤ Real.exp 1 := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm (p 1)).trans hp₂)
      have hr₁_ge2 : 2 ≤ r₁ := by linarith [Real.add_one_le_exp 2]
      have he1_le_sq : Real.exp 1 ≤ r₁ ^ 2 := by
        have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three; nlinarith
      calc ‖p 0 ^ 2 + Complex.exp (p 1)‖
          ≤ ‖p 0 ^ 2‖ + ‖Complex.exp (p 1)‖ := norm_add_le _ _
        _ ≤ r₁ ^ 2 + Real.exp 1 := add_le_add h0 h1
        _ ≤ 2 * r₁ ^ 2 := by linarith
        _ ≤ r₁ ^ 3 := by nlinarith
    have hM_nn : 0 ≤ maxModulus2 (fun p ↦ p 0 ^ 2 + Complex.exp (p 1)) r₁ 1 :=
      maxModulus2_nonneg
        (((PiLp.continuous_apply 2 _ 0).pow 2).add
          (Complex.continuous_exp.comp (PiLp.continuous_apply 2 _ 1)))
        hr₁_pos.le zero_le_one
    have hp1 : posLog (maxModulus2 (fun p ↦ p 0 ^ 2 + Complex.exp (p 1)) r₁ 1) ≤
        3 * Real.log r₁ := by
      calc posLog (maxModulus2 (fun p ↦ p 0 ^ 2 + Complex.exp (p 1)) r₁ 1)
          ≤ posLog (r₁ ^ 3) := posLog_mono_nonneg hM_nn hM_le
        _ = Real.log (r₁ ^ 3) := by
            rw [posLog_def]; exact max_eq_right (Real.log_nonneg (one_le_pow₀ hr₁_gt1.le))
        _ = 3 * Real.log r₁ := by rw [Real.log_pow]; norm_num
    have hp2 : posLog (posLog (maxModulus2 (fun p ↦ p 0 ^ 2 + Complex.exp (p 1)) r₁ 1)) ≤
        Real.log 3 + Real.log (Real.log r₁) := by
      calc posLog (posLog (maxModulus2 (fun p ↦ p 0 ^ 2 + Complex.exp (p 1)) r₁ 1))
          ≤ posLog (3 * Real.log r₁) := posLog_mono_nonneg (posLog_nonneg _) hp1
        _ = Real.log (3 * Real.log r₁) := by
            rw [posLog_def]; exact max_eq_right (Real.log_nonneg (by linarith))
        _ = Real.log 3 + Real.log (Real.log r₁) :=
            Real.log_mul (by norm_num) hlog_pos.ne'
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hp2 hlog_pos.le)
  have ht : Tendsto
      (fun r₁ : ℝ ↦ ENNReal.ofReal ((Real.log 3 + Real.log (Real.log r₁)) / Real.log r₁))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    have hcongr : (fun r₁ : ℝ ↦ (Real.log 3 + Real.log (Real.log r₁)) / Real.log r₁) =
        fun r₁ : ℝ ↦ Real.log 3 / Real.log r₁ + Real.log (Real.log r₁) / Real.log r₁ := by
      ext r₁; exact add_div _ _ _
    rw [hcongr]
    have h1 : Tendsto (fun r₁ : ℝ ↦ Real.log 3 / Real.log r₁) atTop (𝓝 0) :=
      (Real.isLittleO_const_log_atTop (c := Real.log 3)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun r₁ : ℝ ↦ Real.log (Real.log r₁) / Real.log r₁) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
    simpa using h1.add h2
  exact (limsup_le_limsup hev).trans_eq ht.limsup_eq

end Papers.arxiv_2603_26202
