module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Leonardo Colombo,
   "Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs",
   arXiv:2609.19362 (v1), https://arxiv.org/abs/2609.19362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import Papers.arxiv_2609_19362.ExtendedBarriers
public import TauCeti.Analysis.Convex.Body

import Mathlib.Topology.Sion

/-!
# Robust Aggregate HOCBF Feasibility and Minimax Duality

Formalizes the primal-dual minimax characterization of aggregate bounded-input HOCBF feasibility
from Section II-B and Section III-B of Omayra Yago Nieto and Leonardo Colombo, *"Feasibility and
Singularity in High-Order Safety-Critical Control for Quadrotor UAVs"* (`arXiv:2609.19362v1`),
using canonical `Optimization.probSimplex` and `ConvexBody.innerSupportFun` carriers.

## Main declarations

- `simplex_min_eq_sInf`, `compact_convex_affine_minimax`, `aggregateAffineMargin`,
  `aggregateAffineMargin_duality`: simplex vertex identity and Sion minimax duality for finite
  collections of affine functions over any `ConvexBody (EuclideanSpace ℝ ι)`.
- `thrustBox`, `thrustBoxBody`, `fullThrustRow`, `robustThrustThreshold`, `robustThrustMargin`,
  `robustThrustMarginOf`, `robustAggregateFeasibility_duality`, `innerSupportFun_thrustBoxBody`,
  `robustThrustMargin_box_closedForm`: Definition 2.2 ($\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x)$),
  Theorem 2.4 (minimax dual formula over `Optimization.probSimplex`, feasibility iff
  $\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x) \ge 0$, and strict feasibility iff
  $\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x) > 0$), and Corollary 2.5 (closed-form support function
  over $\mathcal{F} = \prod_i [f_i^{\min}, f_i^{\max}]$).
- `admissibleExtendedInputBody`, `robustExtendedMargin`, `robustExtendedMarginOf`,
  `extendedFeasibility_duality`: Proposition 3.3 ($\Gamma_{\mathrm{ext}}^{\mathrm{rob}}(z)$ dual
  formula over $\Delta_M$ and $\mathcal{W}_a(z)$, and feasibility equivalence
  $\Gamma_{\mathrm{ext}}^{\mathrm{rob}}(z) \ge 0$).

## Source correspondence

- `paper.tex`:
  - Eqs. `\eqref{eq:pairwise_affine_constraint}`, `\eqref{eq:aggregate_constraints}` (lines 414–438)
  - Definition 2.2, Eq. `\eqref{eq:Gamma_th_primal}` (lines 444–459)
  - Theorem 2.4 (`thm:robust_aggregate_feasibility`), Eq. `\eqref{eq:Gamma_th_dual}` (lines 473–544)
  - Corollary 2.5, Eq. `\eqref{eq:Gamma_th_box}` (lines 548–581)
  - Eqs. `\eqref{eq:aggregate_ext}`, `\eqref{eq:Gamma_ext}` and Proposition 3.3
    (`prop:extended_feasibility`), Eq. `\eqref{eq:Gamma_ext_dual}` (lines 842–926)
-/

public section

namespace Papers.arxiv_2609_19362

open scoped InnerProductSpace BigOperators

/-! ### Simplex Identity, Sion Minimax, and Convex-Body Duality -/

/-- Simplex minimum identity: for any $s : \mathrm{Fin}\ M \to \mathbb{R}$ with $M \ge 1$,
$\inf_{\lambda \in \Delta_M} \sum_e \lambda_e s_e = \min_{e} s_e$. -/
theorem simplex_min_eq_sInf {M : ℕ} [NeZero M] (s : Fin M → ℝ) :
    sInf ((fun lam : Fin M → ℝ ↦ ∑ e : Fin M, lam e * s e) ''
        Optimization.probSimplex M) =
      Finset.univ.inf' Finset.univ_nonempty s := by
  set m0 := Finset.univ.inf' Finset.univ_nonempty s
  obtain ⟨eStar, _, heStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
  let w0 : Fin M → ℝ := Pi.single eStar (1 : ℝ)
  have hsingle : w0 ∈ Optimization.probSimplex M := Optimization.single_mem_probSimplex eStar
  have hsingle_val : ∑ e : Fin M, w0 e * s e = s eStar := by
    simp [w0, Pi.single_apply]
  have hlb : ∀ lam ∈ Optimization.probSimplex M, m0 ≤ ∑ e : Fin M, lam e * s e :=
    fun lam hlam ↦ by
      rw [Optimization.mem_probSimplex_iff] at hlam
      calc m0 = (∑ e : Fin M, lam e) * m0 := by rw [hlam.2, one_mul]
        _ = ∑ e : Fin M, lam e * m0 := Finset.sum_mul _ _ _
        _ ≤ ∑ e : Fin M, lam e * s e := Finset.sum_le_sum fun e _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le s (Finset.mem_univ e)) (hlam.1 e)
  refine le_antisymm ?_ ?_
  · refine csInf_le_of_le ⟨m0, ?_⟩ ⟨w0, hsingle, hsingle_val⟩ heStar.symm.le
    rintro _ ⟨lam, hlam, rfl⟩; exact hlb lam hlam
  · refine le_csInf ⟨s eStar, w0, hsingle, hsingle_val⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩; exact hlb lam hlam

/-- Minimax theorem for a finite collection of continuous affine functions over a nonempty
compact convex set $K \subset \mathrm{EuclideanSpace}\ \mathbb{R}\ \iota$:
$$\max_{u \in K} \min_{e} \phi_e(u) = \min_{\lambda \in \Delta_M} \max_{u \in K}
\sum_e \lambda_e \phi_e(u),$$
together with existence of a primal maximizer $u^\star \in K$. -/
theorem compact_convex_affine_minimax {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]
    {K : Set (EuclideanSpace ℝ ι)} (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (a : Fin M → EuclideanSpace ℝ ι) (b : Fin M → ℝ) :
    let primalObj : EuclideanSpace ℝ ι → ℝ :=
      fun u ↦ Finset.univ.inf' Finset.univ_nonempty (fun e ↦ ⟪a e, u⟫_ℝ - b e)
    let dualObj : (Fin M → ℝ) → ℝ :=
      fun lam ↦ sSup ((fun u ↦ ∑ e : Fin M, lam e * (⟪a e, u⟫_ℝ - b e)) '' K)
    (∃ uStar ∈ K, IsMaxOn primalObj K uStar ∧
      sSup (primalObj '' K) = sInf (dualObj '' Optimization.probSimplex M)) := by
  intro primalObj dualObj
  let L : (Fin M → ℝ) → EuclideanSpace ℝ ι → ℝ :=
    fun lam u ↦ ∑ e : Fin M, lam e * (⟪a e, u⟫_ℝ - b e)
  have hL_cont_lam : ∀ u, Continuous (fun lam : Fin M → ℝ ↦ L lam u) := fun u ↦ by
    dsimp only [L]; fun_prop
  have hL_cont_u : ∀ lam, Continuous (fun u : EuclideanSpace ℝ ι ↦ L lam u) := fun lam ↦ by
    dsimp only [L]; fun_prop
  have hL_qconv : ∀ u ∈ K, QuasiconvexOn ℝ (Optimization.probSimplex M) (fun lam ↦ L lam u) :=
    fun u _ ↦ by
      refine ConvexOn.quasiconvexOn
        ⟨Optimization.convex_probSimplex M, fun l₁ _ l₂ _ c₁ c₂ _ _ _ ↦ ?_⟩
      simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ e : Fin M, (c₁ * l₁ e + c₂ * l₂ e) * (⟪a e, u⟫_ℝ - b e)
          = c₁ * ∑ e : Fin M, l₁ e * (⟪a e, u⟫_ℝ - b e) +
              c₂ * ∑ e : Fin M, l₂ e * (⟪a e, u⟫_ℝ - b e) := by
            simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ c₁ * ∑ e : Fin M, l₁ e * (⟪a e, u⟫_ℝ - b e) +
              c₂ * ∑ e : Fin M, l₂ e * (⟪a e, u⟫_ℝ - b e) := le_rfl
  have hL_qconc : ∀ lam ∈ Optimization.probSimplex M, QuasiconcaveOn ℝ K (fun u ↦ L lam u) :=
    fun lam _ ↦ by
      refine ConcaveOn.quasiconcaveOn ⟨hconv, fun u₁ _ u₂ _ c₁ c₂ _ _ hc12 ↦ ?_⟩
      have haff : ∀ e, ⟪a e, c₁ • u₁ + c₂ • u₂⟫_ℝ - b e =
          c₁ * (⟪a e, u₁⟫_ℝ - b e) + c₂ * (⟪a e, u₂⟫_ℝ - b e) := fun e ↦ by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc c₁ * ⟪a e, u₁⟫_ℝ + c₂ * ⟪a e, u₂⟫_ℝ - b e
            = c₁ * ⟪a e, u₁⟫_ℝ + c₂ * ⟪a e, u₂⟫_ℝ - (c₁ + c₂) * b e := by rw [hc12, one_mul]
          _ = c₁ * (⟪a e, u₁⟫_ℝ - b e) + c₂ * (⟪a e, u₂⟫_ℝ - b e) := by ring
      simp only [L]
      calc c₁ * ∑ e : Fin M, lam e * (⟪a e, u₁⟫_ℝ - b e) +
            c₂ * ∑ e : Fin M, lam e * (⟪a e, u₂⟫_ℝ - b e)
          = ∑ e : Fin M, lam e * (c₁ * (⟪a e, u₁⟫_ℝ - b e) + c₂ * (⟪a e, u₂⟫_ℝ - b e)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e _ ↦ by ring
        _ ≤ ∑ e : Fin M, lam e * (⟪a e, c₁ • u₁ + c₂ • u₂⟫_ℝ - b e) := by
            refine le_of_eq (Finset.sum_congr rfl fun e _ ↦ ?_); rw [haff]
  obtain ⟨lamStar, hlamStar, uStar, huStar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn'
      (ne_X := Optimization.probSimplex_nonempty (NeZero.pos M)) (ne_Y := hne)
      (cX := Optimization.convex_probSimplex M) (cY := hconv)
      (kX := Optimization.isCompact_probSimplex M) (kY := hcomp)
      (hfy := fun u _ ↦ (hL_cont_lam u).lowerSemicontinuous.lowerSemicontinuousOn
        (Optimization.probSimplex M))
      (hfy' := hL_qconv)
      (hfx := fun lam _ ↦ (hL_cont_u lam).upperSemicontinuous.upperSemicontinuousOn K)
      (hfx' := hL_qconc)
  have hprimal_le : ∀ (u : EuclideanSpace ℝ ι) {lam : Fin M → ℝ},
      lam ∈ Optimization.probSimplex M → primalObj u ≤ L lam u := fun u {lam} hlam ↦ by
    rw [Optimization.mem_probSimplex_iff] at hlam
    dsimp only [primalObj, L]
    calc Finset.univ.inf' Finset.univ_nonempty (fun e ↦ ⟪a e, u⟫_ℝ - b e)
        = (∑ e : Fin M, lam e) *
            Finset.univ.inf' Finset.univ_nonempty (fun e ↦ ⟪a e, u⟫_ℝ - b e) := by
          rw [hlam.2, one_mul]
      _ = ∑ e : Fin M, lam e *
            Finset.univ.inf' Finset.univ_nonempty (fun e ↦ ⟪a e, u⟫_ℝ - b e) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ e : Fin M, lam e * (⟪a e, u⟫_ℝ - b e) := Finset.sum_le_sum fun e _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ e)) (hlam.1 e)
  have hprimal_uStar : primalObj uStar = L lamStar uStar := by
    refine le_antisymm (hprimal_le uStar hlamStar) ?_
    have hinf_eq_p : primalObj uStar =
        sInf ((fun lam : Fin M → ℝ ↦ L lam uStar) '' Optimization.probSimplex M) :=
      (simplex_min_eq_sInf (fun e ↦ ⟪a e, uStar⟫_ℝ - b e)).symm
    rw [hinf_eq_p]
    refine le_csInf ⟨L lamStar uStar, lamStar, hlamStar, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact hsaddle lam hlam uStar huStar
  have hmax_uStar : IsMaxOn primalObj K uStar := fun u hu ↦ by
    calc primalObj u ≤ L lamStar u := hprimal_le u hlamStar
      _ ≤ L lamStar uStar := hsaddle lamStar hlamStar u hu
      _ = primalObj uStar := hprimal_uStar.symm
  have hsup_eq : sSup (primalObj '' K) = L lamStar uStar := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image primalObj) ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [← hprimal_uStar]
      exact hmax_uStar hu
    · rw [← hprimal_uStar]
      exact le_csSup ⟨primalObj uStar, by rintro _ ⟨u, hu, rfl⟩; exact hmax_uStar hu⟩
        ⟨uStar, huStar, rfl⟩
  have hdual_lamStar : dualObj lamStar = L lamStar uStar := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hsaddle lamStar hlamStar u hu
    · exact le_csSup ⟨L lamStar uStar,
        by rintro _ ⟨u, hu, rfl⟩; exact hsaddle lamStar hlamStar u hu⟩
        ⟨uStar, huStar, rfl⟩
  have hinf_eq : sInf (dualObj '' Optimization.probSimplex M) = L lamStar uStar := by
    refine le_antisymm ?_ ?_
    · rw [← hdual_lamStar]
      refine csInf_le ⟨L lamStar uStar, ?_⟩ ⟨lamStar, hlamStar, rfl⟩
      rintro _ ⟨lam, hlam, rfl⟩
      calc L lamStar uStar ≤ L lam uStar := hsaddle lam hlam uStar huStar
        _ ≤ dualObj lam := le_csSup ((hcomp.image (hL_cont_u lam)).bddAbove)
            ⟨uStar, huStar, rfl⟩
    · refine le_csInf ⟨dualObj lamStar, lamStar, hlamStar, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      calc L lamStar uStar ≤ L lam uStar := hsaddle lam hlam uStar huStar
        _ ≤ dualObj lam := le_csSup ((hcomp.image (hL_cont_u lam)).bddAbove)
            ⟨uStar, huStar, rfl⟩
  exact ⟨uStar, huStar, hmax_uStar, hsup_eq.trans hinf_eq.symm⟩

private lemma sInf_dual_eq_innerSupportFun {ι : Type*} [Fintype ι] {M : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ ι)) (A : Fin M → EuclideanSpace ℝ ι) (b : Fin M → ℝ) :
    sInf ((fun lam : Fin M → ℝ ↦
      sSup ((fun u ↦ ∑ e : Fin M, lam e * (⟪A e, u⟫_ℝ - b e)) '' (K : Set (EuclideanSpace ℝ ι))))
        '' Optimization.probSimplex M) =
    sInf ((fun lam : Fin M → ℝ ↦
      K.innerSupportFun (∑ e : Fin M, lam e • A e) - ∑ e : Fin M, lam e * b e) ''
      Optimization.probSimplex M) := by
  have hpoint : ∀ lam : Fin M → ℝ,
      sSup ((fun u ↦ ∑ e : Fin M, lam e * (⟪A e, u⟫_ℝ - b e)) '' (K : Set (EuclideanSpace ℝ ι))) =
      K.innerSupportFun (∑ e : Fin M, lam e • A e) - ∑ e : Fin M, lam e * b e := fun lam ↦ by
    have hfun : (fun u : EuclideanSpace ℝ ι ↦ ∑ e : Fin M, lam e * (⟪A e, u⟫_ℝ - b e)) =
        fun u ↦ inner ℝ u (∑ e : Fin M, lam e • A e) - ∑ e : Fin M, lam e * b e := by
      ext u
      rw [real_inner_comm, sum_inner]
      simp_rw [inner_smul_left, RCLike.conj_to_real, mul_sub, Finset.sum_sub_distrib]
    rw [hfun, ConvexBody.innerSupportFun_def]
    have hub1 : BddAbove ((fun u ↦ inner ℝ u (∑ e : Fin M, lam e • A e)) ''
        (K : Set (EuclideanSpace ℝ ι))) :=
      (K.isCompact.image (by fun_prop)).bddAbove
    have hub2 : BddAbove ((fun u ↦ inner ℝ u (∑ e : Fin M, lam e • A e) -
        ∑ e : Fin M, lam e * b e) '' (K : Set (EuclideanSpace ℝ ι))) :=
      (K.isCompact.image (by fun_prop)).bddAbove
    refine le_antisymm ?_ ?_
    · refine csSup_le (K.nonempty.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      linarith [le_csSup hub1 ⟨u, hu, rfl⟩]
    · have hle : sSup ((fun u ↦ inner ℝ u (∑ e : Fin M, lam e • A e)) ''
          (K : Set (EuclideanSpace ℝ ι))) ≤
          sSup ((fun u ↦ inner ℝ u (∑ e : Fin M, lam e • A e) -
            ∑ e : Fin M, lam e * b e) '' (K : Set (EuclideanSpace ℝ ι))) +
          ∑ e : Fin M, lam e * b e := by
        refine csSup_le (K.nonempty.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        linarith [le_csSup hub2 ⟨u, hu, rfl⟩]
      linarith
  congr 1; ext v; constructor
  · rintro ⟨lam, hlam, rfl⟩; exact ⟨lam, hlam, (hpoint lam).symm⟩
  · rintro ⟨lam, hlam, rfl⟩; exact ⟨lam, hlam, hpoint lam⟩

/-- Primal aggregate affine margin over a convex body $K \subset \mathrm{EuclideanSpace}\
\mathbb{R}\ \iota$: $\max_{u \in K} \min_e (\langle A_e, u \rangle - r_e)$. -/
noncomputable def aggregateAffineMargin {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]
    (K : ConvexBody (EuclideanSpace ℝ ι)) (A : Fin M → EuclideanSpace ℝ ι)
    (r : Fin M → ℝ) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ ι ↦
    Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, u⟫_ℝ - r e)) ''
      (K : Set (EuclideanSpace ℝ ι)))

theorem aggregateAffineMargin_def {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]
    (K : ConvexBody (EuclideanSpace ℝ ι)) (A : Fin M → EuclideanSpace ℝ ι) (r : Fin M → ℝ) :
    aggregateAffineMargin K A r =
      sSup ((fun u : EuclideanSpace ℝ ι ↦
        Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, u⟫_ℝ - r e)) ''
          (K : Set (EuclideanSpace ℝ ι))) := by rfl

/-- Minimax duality and feasibility characterization for `aggregateAffineMargin` over any convex
body $K$. -/
theorem aggregateAffineMargin_duality {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]
    (K : ConvexBody (EuclideanSpace ℝ ι)) (A : Fin M → EuclideanSpace ℝ ι) (r : Fin M → ℝ) :
    aggregateAffineMargin K A r =
      sInf ((fun lam : Fin M → ℝ ↦
        K.innerSupportFun (∑ e : Fin M, lam e • A e) - ∑ e : Fin M, lam e * r e) ''
        Optimization.probSimplex M) ∧
    ((∃ u ∈ K, ∀ e : Fin M, r e ≤ ⟪A e, u⟫_ℝ) ↔ 0 ≤ aggregateAffineMargin K A r) ∧
    ((∃ u ∈ K, ∃ ε > (0 : ℝ), ∀ e : Fin M, r e + ε ≤ ⟪A e, u⟫_ℝ) ↔
      0 < aggregateAffineMargin K A r) := by
  obtain ⟨uStar, huStar, huMax, hminimax⟩ :=
    compact_convex_affine_minimax K.nonempty K.convex K.isCompact A r
  have hGamma_eq : aggregateAffineMargin K A r =
      Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, uStar⟫_ℝ - r e) := by
    rw [aggregateAffineMargin_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (K.nonempty.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact huMax hu
    · exact le_csSup ⟨_, by rintro _ ⟨u, hu, rfl⟩; exact huMax hu⟩ ⟨uStar, huStar, rfl⟩
  refine ⟨hminimax.trans (sInf_dual_eq_innerSupportFun K A r), ?_, ?_⟩
  · constructor
    · rintro ⟨u, hu, hfeas⟩
      rw [hGamma_eq]
      calc Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, uStar⟫_ℝ - r e)
          ≥ Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, u⟫_ℝ - r e) :=
            huMax hu
        _ ≥ 0 := (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun e _ ↦ sub_nonneg.mpr (hfeas e)
    · intro hnonneg
      rw [hGamma_eq, Finset.le_inf'_iff] at hnonneg
      exact ⟨uStar, huStar, fun e ↦ sub_nonneg.mp (hnonneg e (Finset.mem_univ e))⟩
  · constructor
    · rintro ⟨u, hu, ε, hε, hfeas⟩
      have hmax_u :
          Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, u⟫_ℝ - r e) ≤
            Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, uStar⟫_ℝ - r e) :=
        huMax hu
      rw [hGamma_eq]
      have hle : ε ≤ Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, u⟫_ℝ - r e) :=
        (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun e _ ↦ by linarith [hfeas e]
      linarith
    · intro hpos
      have hpos' :
          0 < Finset.univ.inf' Finset.univ_nonempty (fun e : Fin M ↦ ⟪A e, uStar⟫_ℝ - r e) := by
        rw [← hGamma_eq]; exact hpos
      refine ⟨uStar, huStar, aggregateAffineMargin K A r, hpos, fun e ↦ ?_⟩
      have he : aggregateAffineMargin K A r ≤ ⟪A e, uStar⟫_ℝ - r e := by
        rw [hGamma_eq]; exact Finset.inf'_le _ (Finset.mem_univ e)
      linarith

/-! ### Second-Order Thrust Aggregate Feasibility (Section II-B) -/

/-- Admissible thrust hyperrectangle $\mathcal{F} = \prod_{i=1}^N [f_i^{\min}, f_i^{\max}]$. -/
def thrustBox {N : ℕ} (fMin fMax : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {f | ∀ i, fMin i ≤ f i ∧ f i ≤ fMax i}

theorem thrustBox_def {N : ℕ} (fMin fMax : Fin N → ℝ) :
    thrustBox fMin fMax = {f | ∀ i, fMin i ≤ f i ∧ f i ≤ fMax i} := by rfl

@[simp] theorem mem_thrustBox_iff {N : ℕ} {fMin fMax : Fin N → ℝ}
    {f : EuclideanSpace ℝ (Fin N)} :
    f ∈ thrustBox fMin fMax ↔ ∀ i, fMin i ≤ f i ∧ f i ≤ fMax i := Iff.rfl

theorem convex_thrustBox {N : ℕ} (fMin fMax : Fin N → ℝ) : Convex ℝ (thrustBox fMin fMax) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab i
  refine ⟨?_, ?_⟩
  · calc fMin i = (a + b) * fMin i := by rw [hab, one_mul]
      _ = a * fMin i + b * fMin i := add_mul _ _ _
      _ ≤ a * f₁ i + b * f₂ i := add_le_add (mul_le_mul_of_nonneg_left (hf₁ i).1 ha)
          (mul_le_mul_of_nonneg_left (hf₂ i).1 hb)
  · calc a * f₁ i + b * f₂ i ≤ a * fMax i + b * fMax i :=
          add_le_add (mul_le_mul_of_nonneg_left (hf₁ i).2 ha)
            (mul_le_mul_of_nonneg_left (hf₂ i).2 hb)
      _ = (a + b) * fMax i := (add_mul _ _ _).symm
      _ = fMax i := by rw [hab, one_mul]

theorem isCompact_thrustBox {N : ℕ} (fMin fMax : Fin N → ℝ) : IsCompact (thrustBox fMin fMax) := by
  have hclosed : IsClosed (thrustBox fMin fMax) := by
    have heq : thrustBox fMin fMax =
        ⋂ i : Fin N, {f : EuclideanSpace ℝ (Fin N) | fMin i ≤ f i ∧ f i ≤ fMax i} := by
      ext f; simp [thrustBox]
    rw [heq]
    refine isClosed_iInter fun i ↦
      (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
        (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)
  have hbdd : Bornology.IsBounded (thrustBox fMin fMax) := by
    let R : ℝ := ∑ i : Fin N, (|fMin i| + |fMax i|)
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := R)).subset
      fun f hf_mem ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin N, |f i| ≤ |fMin i| + |fMax i| := fun i ↦ by
      have h1 := (hf_mem i).1
      have h2 := (hf_mem i).2
      rcases le_total 0 (f i) with hpos | hneg
      · rw [abs_of_nonneg hpos]; linarith [le_abs_self (fMax i), abs_nonneg (fMin i)]
      · rw [abs_of_nonpos hneg]; linarith [neg_le_abs (fMin i), abs_nonneg (fMax i)]
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, |f i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg (f i)
    have hsq : ‖f‖ ^ 2 ≤ (∑ i : Fin N, |f i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsq_eq : ∑ i : Fin N, ‖f i‖ ^ 2 = ∑ i : Fin N, |f i| ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
      rw [hsq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (f i)
    have hle_sum : ‖f‖ ≤ ∑ i : Fin N, |f i| := by nlinarith [norm_nonneg f]
    exact hle_sum.trans (Finset.sum_le_sum fun i _ ↦ hcoord i)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The admissible thrust hyperrectangle $\mathcal{F}$ packaged as a canonical `ConvexBody`. -/
noncomputable def thrustBoxBody {N : ℕ} {fMin fMax : Fin N → ℝ}
    (hf : ∀ i, fMin i ≤ fMax i) : ConvexBody (EuclideanSpace ℝ (Fin N)) :=
  ⟨thrustBox fMin fMax, convex_thrustBox fMin fMax, isCompact_thrustBox fMin fMax,
    ⟨WithLp.toLp 2 fMin, fun i ↦ ⟨le_rfl, hf i⟩⟩⟩

theorem coe_thrustBoxBody {N : ℕ} {fMin fMax : Fin N → ℝ} (hf : ∀ i, fMin i ≤ fMax i) :
    (thrustBoxBody hf : Set (EuclideanSpace ℝ (Fin N))) = thrustBox fMin fMax := by rfl

@[simp] theorem mem_thrustBoxBody_iff {N : ℕ} {fMin fMax : Fin N → ℝ}
    (hf : ∀ i, fMin i ≤ fMax i) {f : EuclideanSpace ℝ (Fin N)} :
    f ∈ thrustBoxBody hf ↔ ∀ i, fMin i ≤ f i ∧ f i ≤ fMax i := Iff.rfl

/-- Full-team thrust row $\bar{B}_{ij}(x) \in \mathbb{R}^N$ whose only nonzero coordinates are
$i$ and $j$ given by $B_{ij}(x)$ (Section II-B, Eq. `(7)`). -/
noncomputable def fullThrustRow {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent)
    (i j : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k ↦
    if k = i then thrustRow m x i j 0
    else if k = j then thrustRow m x i j 1
    else 0

theorem fullThrustRow_def {N : ℕ} (m : Fin N → ℝ) (x : Fin N → QuadrotorAgent)
    (i j : Fin N) :
    fullThrustRow m x i j =
      WithLp.toLp 2 fun k ↦
        if k = i then thrustRow m x i j 0
        else if k = j then thrustRow m x i j 1
        else 0 := by rfl

/-- Robust second-order scalar threshold $r_{ij}^{\mathrm{rob}}(x) = -\widehat{c}_{ij}(x) +
\rho_{ij}^{(2)}(x)$. -/
noncomputable def robustThrustThreshold {N : ℕ} (m : Fin N → ℝ) (dMin : ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (μf : Fin N → Vec3 → Vec3 → Vec3)
    (dBar : Fin N → Vec3 → Vec3 → ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) : ℝ :=
  -secondOrderKnownDrift m dMin α₁ α₁' α₂ μf x i j + secondOrderResidualBound m dBar x i j

theorem robustThrustThreshold_def {N : ℕ} (m : Fin N → ℝ) (dMin : ℝ)
    (α₁ α₁' α₂ : ℝ → ℝ) (μf : Fin N → Vec3 → Vec3 → Vec3)
    (dBar : Fin N → Vec3 → Vec3 → ℝ) (x : Fin N → QuadrotorAgent) (i j : Fin N) :
    robustThrustThreshold m dMin α₁ α₁' α₂ μf dBar x i j =
      -secondOrderKnownDrift m dMin α₁ α₁' α₂ μf x i j +
        secondOrderResidualBound m dBar x i j := by rfl

/-- Robust aggregate thrust-feasibility margin $\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x)$
from Definition 2.2 (Eq. `(9)`):
$$\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x) := \max_{f \in \mathcal{F}} \min_{(i,j) \in \mathcal{E}}
\bigl(\bar{B}_{ij}(x) f - r_{ij}^{\mathrm{rob}}(x)\bigr).$$ -/
noncomputable def robustThrustMargin {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (edges : Fin M → Fin N × Fin N) (x : Fin N → QuadrotorAgent)
    (fMin fMax : Fin N → ℝ) (rRob : Fin M → ℝ) : ℝ :=
  sSup ((fun f : EuclideanSpace ℝ (Fin N) ↦
    Finset.univ.inf' Finset.univ_nonempty
      (fun e : Fin M ↦ ⟪fullThrustRow m x (edges e).1 (edges e).2, f⟫_ℝ - rRob e)) ''
      thrustBox fMin fMax)

theorem robustThrustMargin_def {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (edges : Fin M → Fin N × Fin N) (x : Fin N → QuadrotorAgent)
    (fMin fMax : Fin N → ℝ) (rRob : Fin M → ℝ) :
    robustThrustMargin m edges x fMin fMax rRob =
      sSup ((fun f : EuclideanSpace ℝ (Fin N) ↦
        Finset.univ.inf' Finset.univ_nonempty
          (fun e : Fin M ↦ ⟪fullThrustRow m x (edges e).1 (edges e).2, f⟫_ℝ - rRob e)) ''
          thrustBox fMin fMax) := by rfl

/-- Robust aggregate thrust-feasibility margin evaluated directly at
$r_{ij}^{\mathrm{rob}}(x) = -\widehat{c}_{ij}(x) + \rho_{ij}^{(2)}(x)$ (Eq. `(9)`). -/
noncomputable def robustThrustMarginOf {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (dMin : ℝ) (α₁ α₁' α₂ : ℝ → ℝ)
    (μf : Fin N → Vec3 → Vec3 → Vec3) (dBar : Fin N → Vec3 → Vec3 → ℝ)
    (edges : Fin M → Fin N × Fin N) (fMin fMax : Fin N → ℝ)
    (x : Fin N → QuadrotorAgent) : ℝ :=
  robustThrustMargin m edges x fMin fMax
    (fun e ↦ robustThrustThreshold m dMin α₁ α₁' α₂ μf dBar x (edges e).1 (edges e).2)

theorem robustThrustMarginOf_def {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (dMin : ℝ) (α₁ α₁' α₂ : ℝ → ℝ)
    (μf : Fin N → Vec3 → Vec3 → Vec3) (dBar : Fin N → Vec3 → Vec3 → ℝ)
    (edges : Fin M → Fin N × Fin N) (fMin fMax : Fin N → ℝ)
    (x : Fin N → QuadrotorAgent) :
    robustThrustMarginOf m dMin α₁ α₁' α₂ μf dBar edges fMin fMax x =
      robustThrustMargin m edges x fMin fMax
        (fun e ↦ robustThrustThreshold m dMin α₁ α₁' α₂ μf dBar x (edges e).1 (edges e).2) := by
  rfl

/-- Theorem 2.4 (`thm:robust_aggregate_feasibility`): primal-dual minimax characterization
of $\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x)$ over the probability simplex $\Delta_M$, together
with the non-strict and strict aggregate feasibility equivalences. -/
theorem robustAggregateFeasibility_duality {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (edges : Fin M → Fin N × Fin N) (x : Fin N → QuadrotorAgent)
    {fMin fMax : Fin N → ℝ} (hf : ∀ i, fMin i ≤ fMax i) (rRob : Fin M → ℝ) :
    let B : Fin M → EuclideanSpace ℝ (Fin N) := fun e ↦ fullThrustRow m x (edges e).1 (edges e).2
    let BTransLam : (Fin M → ℝ) → EuclideanSpace ℝ (Fin N) := fun lam ↦ ∑ e : Fin M, lam e • B e
    robustThrustMargin m edges x fMin fMax rRob =
      sInf ((fun lam : Fin M → ℝ ↦
        (thrustBoxBody hf).innerSupportFun (BTransLam lam) - ∑ e : Fin M, lam e * rRob e) ''
        Optimization.probSimplex M) ∧
    ((∃ f ∈ thrustBox fMin fMax, ∀ e : Fin M, rRob e ≤ ⟪B e, f⟫_ℝ) ↔
      0 ≤ robustThrustMargin m edges x fMin fMax rRob) ∧
    ((∃ f ∈ thrustBox fMin fMax, ∃ ε > (0 : ℝ), ∀ e : Fin M, rRob e + ε ≤ ⟪B e, f⟫_ℝ) ↔
      0 < robustThrustMargin m edges x fMin fMax rRob) := by
  dsimp only
  exact aggregateAffineMargin_duality (thrustBoxBody hf)
    (fun e ↦ fullThrustRow m x (edges e).1 (edges e).2) rRob

/-- Box support function identity: for $\mathcal{F} = \prod_{i=1}^N [f_i^{\min}, f_i^{\max}]$,
$\sigma_{\mathcal{F}}(y) = \bar{f}^\top y + (d^f)^\top |y|$, where
$\bar{f}_i = (f_i^{\max} + f_i^{\min}) / 2$ and $d_i^f = (f_i^{\max} - f_i^{\min}) / 2$. -/
theorem innerSupportFun_thrustBoxBody {N : ℕ} {fMin fMax : Fin N → ℝ}
    (hf : ∀ i, fMin i ≤ fMax i) (y : EuclideanSpace ℝ (Fin N)) :
    (thrustBoxBody hf).innerSupportFun y =
      ∑ i : Fin N, ((fMax i + fMin i) / 2) * y i +
        ∑ i : Fin N, ((fMax i - fMin i) / 2) * |y i| := by
  set rhs := ∑ i : Fin N, ((fMax i + fMin i) / 2) * y i +
    ∑ i : Fin N, ((fMax i - fMin i) / 2) * |y i|
  rw [ConvexBody.innerSupportFun_def]
  have hub : ∀ f ∈ (thrustBoxBody hf : Set (EuclideanSpace ℝ (Fin N))), inner ℝ f y ≤ rhs :=
    fun f hf_mem ↦ by
      rw [real_inner_comm, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      have hterm : ∀ i : Fin N, f i * y i ≤
          ((fMax i + fMin i) / 2) * y i + ((fMax i - fMin i) / 2) * |y i| := fun i ↦ by
        have h1 := (hf_mem i).1
        have h2 := (hf_mem i).2
        rcases le_total 0 (y i) with hy | hy
        · rw [abs_of_nonneg hy]; nlinarith
        · rw [abs_of_nonpos hy]; nlinarith
      calc ∑ i : Fin N, f i * y i
          ≤ ∑ i : Fin N, (((fMax i + fMin i) / 2) * y i + ((fMax i - fMin i) / 2) * |y i|) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = rhs := Finset.sum_add_distrib
  refine le_antisymm ?_ ?_
  · refine csSup_le ((thrustBoxBody hf).nonempty.image _) ?_
    rintro _ ⟨f, hf_mem, rfl⟩; exact hub f hf_mem
  · let fOpt : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun i ↦ if 0 ≤ y i then fMax i else fMin i
    have hfOpt : fOpt ∈ (thrustBoxBody hf : Set (EuclideanSpace ℝ (Fin N))) := fun i ↦ by
      dsimp only [fOpt]
      split_ifs with hy
      · exact ⟨hf i, le_rfl⟩
      · exact ⟨le_rfl, hf i⟩
    have heq : inner ℝ fOpt y = rhs := by
      rw [real_inner_comm, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, rhs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [fOpt]
      split_ifs with hy
      · rw [abs_of_nonneg hy]; ring
      · push Not at hy; rw [abs_of_nonpos hy.le]; ring
    rw [← heq]
    exact le_csSup ⟨rhs, by rintro _ ⟨f, hf_mem, rfl⟩; exact hub f hf_mem⟩ ⟨fOpt, hfOpt, rfl⟩

/-- Corollary 2.5 (`eq:Gamma_th_box`): explicit closed-form dual expression for
$\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x)$ over the hyperrectangle $\mathcal{F}$. -/
theorem robustThrustMargin_box_closedForm {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (edges : Fin M → Fin N × Fin N) (x : Fin N → QuadrotorAgent)
    {fMin fMax : Fin N → ℝ} (hf : ∀ i, fMin i ≤ fMax i) (rRob : Fin M → ℝ) :
    let BTransLam : (Fin M → ℝ) → EuclideanSpace ℝ (Fin N) :=
      fun lam ↦ ∑ e : Fin M, lam e • fullThrustRow m x (edges e).1 (edges e).2
    robustThrustMargin m edges x fMin fMax rRob =
      sInf ((fun lam : Fin M → ℝ ↦
        (∑ i : Fin N, ((fMax i + fMin i) / 2) * (BTransLam lam) i +
          ∑ i : Fin N, ((fMax i - fMin i) / 2) * |(BTransLam lam) i|) -
        ∑ e : Fin M, lam e * rRob e) '' Optimization.probSimplex M) := by
  dsimp only
  rw [(robustAggregateFeasibility_duality m edges x hf rRob).1]
  congr 1; ext v; constructor
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨lam, hlam, ?_⟩
    dsimp only; rw [innerSupportFun_thrustBoxBody hf]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨lam, hlam, ?_⟩
    dsimp only; rw [innerSupportFun_thrustBoxBody hf]

/-! ### Fourth-Order Extended Aggregate Feasibility (Section III-B, Proposition 3.3) -/

/-- When nonempty, the state-dependent admissible extended-input set $\mathcal{W}_a(z)$ forms
a canonical `ConvexBody` in $\mathbb{R}^{4N}$. -/
noncomputable def admissibleExtendedInputBody {N : ℕ}
    {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    (hW0_conv : Convex ℝ W0) (hW0_comp : IsCompact W0)
    (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (hne : (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z).Nonempty) :
    ConvexBody (EuclideanSpace ℝ (Fin (4 * N))) :=
  ⟨admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z,
    convex_admissibleExtendedInputSet hW0_conv fMin fMax αf₁ αf₂ z,
    isCompact_admissibleExtendedInputSet hW0_comp fMin fMax αf₁ αf₂ z,
    hne⟩

theorem coe_admissibleExtendedInputBody {N : ℕ}
    {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    (hW0_conv : Convex ℝ W0) (hW0_comp : IsCompact W0)
    (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (hne : (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z).Nonempty) :
    (admissibleExtendedInputBody hW0_conv hW0_comp fMin fMax αf₁ αf₂ z hne :
        Set (EuclideanSpace ℝ (Fin (4 * N)))) =
      admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z := by rfl

/-- Robust extended aggregate feasibility margin $\Gamma_{\mathrm{ext}}^{\mathrm{rob}}(z)$
from Eq. `(16)`:
$$\Gamma_{\mathrm{ext}}^{\mathrm{rob}}(z) := \max_{w \in \mathcal{W}_a(z)}
\min_{(i,j) \in \mathcal{E}} \bigl(\bar{A}_{ij}^{\mathrm{ext}}(z) w -
r_{\mathrm{ext},ij}^{\mathrm{rob}}(z)\bigr).$$ -/
noncomputable def robustExtendedMargin {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (edges : Fin M → Fin N × Fin N)
    (W0 : Set (EuclideanSpace ℝ (Fin (4 * N))))
    (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (rExtRob : Fin M → ℝ) : ℝ :=
  sSup ((fun w : EuclideanSpace ℝ (Fin (4 * N)) ↦
    Finset.univ.inf' Finset.univ_nonempty
      (fun e : Fin M ↦
        ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, w⟫_ℝ - rExtRob e)) ''
    admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z)

theorem robustExtendedMargin_def {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (edges : Fin M → Fin N × Fin N)
    (W0 : Set (EuclideanSpace ℝ (Fin (4 * N))))
    (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (rExtRob : Fin M → ℝ) :
    robustExtendedMargin m J edges W0 fMin fMax αf₁ αf₂ z rExtRob =
      sSup ((fun w : EuclideanSpace ℝ (Fin (4 * N)) ↦
        Finset.univ.inf' Finset.univ_nonempty
          (fun e : Fin M ↦
            ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, w⟫_ℝ - rExtRob e)) ''
        admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z) := by rfl

/-- Robust extended aggregate feasibility margin evaluated directly at
$r_{\mathrm{ext},ij}^{\mathrm{rob}}(z) = \rho_{ij}^{(4)}(z) - \ell_{ij}^{\mathrm{ref}}(z)$. -/
noncomputable def robustExtendedMarginOf {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (dMin : ℝ)
    (α₁ α₂ α₃ α₄ αf₁ αf₂ : ℝ → ℝ) (edges : Fin M → Fin N × Fin N)
    (W0 : Set (EuclideanSpace ℝ (Fin (4 * N))))
    (fMin fMax : Fin N → ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (ρ4 : Fin M → ℝ) : ℝ :=
  robustExtendedMargin m J edges W0 fMin fMax αf₁ αf₂ z
    (fun e ↦ ρ4 e -
      fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z (edges e).1 (edges e).2)

/-- Proposition 3.3 (`prop:extended_feasibility`): when $\mathcal{W}_a(z)$ is nonempty (for compact
convex $\mathcal{W}_0$),
$$\Gamma_{\mathrm{ext}}^{\mathrm{rob}}(z) = \min_{\lambda \in \Delta_M}
\left[\sigma_{\mathcal{W}_a(z)}\bigl(A^{\mathrm{ext}}(z)^\top \lambda\bigr) -
\lambda^\top r_{\mathrm{ext}}^{\mathrm{rob}}(z)\right],$$
and the robust fourth-order aggregate HOCBF constraints are feasible iff
$\Gamma_{\mathrm{ext}}^{\mathrm{rob}}(z) \ge 0$. -/
theorem extendedFeasibility_duality {N M : ℕ} [NeZero M]
    (m : Fin N → ℝ) (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ)
    (edges : Fin M → Fin N × Fin N)
    {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    (hW0_conv : Convex ℝ W0) (hW0_comp : IsCompact W0)
    (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent)
    (hne : (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z).Nonempty)
    (rExtRob : Fin M → ℝ) :
    let ATransLam : (Fin M → ℝ) → EuclideanSpace ℝ (Fin (4 * N)) :=
      fun lam ↦ ∑ e : Fin M, lam e • fullExtendedInputRow m J z (edges e).1 (edges e).2
    let WaBody := admissibleExtendedInputBody hW0_conv hW0_comp fMin fMax αf₁ αf₂ z hne
    robustExtendedMargin m J edges W0 fMin fMax αf₁ αf₂ z rExtRob =
      sInf ((fun lam : Fin M → ℝ ↦
        WaBody.innerSupportFun (ATransLam lam) - ∑ e : Fin M, lam e * rExtRob e) ''
        Optimization.probSimplex M) ∧
    ((∃ w ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z,
        ∀ e : Fin M, rExtRob e ≤ ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, w⟫_ℝ) ↔
      0 ≤ robustExtendedMargin m J edges W0 fMin fMax αf₁ αf₂ z rExtRob) := by
  dsimp only
  have hdual := aggregateAffineMargin_duality
    (admissibleExtendedInputBody hW0_conv hW0_comp fMin fMax αf₁ αf₂ z hne)
    (fun e ↦ fullExtendedInputRow m J z (edges e).1 (edges e).2) rExtRob
  exact ⟨hdual.1, hdual.2.1⟩

end Papers.arxiv_2609_19362
