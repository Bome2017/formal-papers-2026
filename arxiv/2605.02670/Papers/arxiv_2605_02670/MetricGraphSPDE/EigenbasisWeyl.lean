module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2605_02670.MetricGraphSPDE.MaternOperator

import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Metric-Graph Laplacian Eigenbasis, Weyl Quadratic Lower Bound, and Trace-Class Summability

Formalization of the spectral decomposition of $L = \kappa^2 - \Delta$ and the trace-class
summability threshold $\beta > 1 / 4$ in Section 2.2 of `arXiv:2605.02670`:

1. Variational eigenvalues $0 = \lambda_0 \le \lambda_1 \le \dots \to \infty$ (`lapEigval`),
   Matérn eigenvalues $\mu_n = \lambda_n + \kappa^2$ (`maternEigval`), and orthonormal eigenbasis
   `lapEigenbasis` of $L^2(\Gamma)$.
2. One-dimensional subinterval mean-zero Poincaré inequality (`poincare_edgeRep_Ioo_of_integral`)
   and Weyl-type quadratic lower bound $\lambda_k \ge c k^2$
   (`div_maxEdgeLen_sq_le_lapEigval`, `weyl_quadratic_lower_bound_lapEigval`).
3. Trace-class summability $\sum_{n=0}^\infty (\lambda_n + \kappa^2)^{-2\beta} < \infty$ for all
   $\kappa \ne 0$ and $\beta > 1 / 4$ (`summable_maternEigval_rpow_neg_two_mul`).

## Main declarations

- `Papers.arxiv_2605_02670.MetricGraph.lapEigval`,
  `Papers.arxiv_2605_02670.MetricGraph.maternEigval`,
  `Papers.arxiv_2605_02670.MetricGraph.lapEigenbasis`,
  `Papers.arxiv_2605_02670.MetricGraph.lapEigenvec`
- `Papers.arxiv_2605_02670.MetricGraph.poincare_edgeRep_Ioo_of_integral`,
  `Papers.arxiv_2605_02670.MetricGraph.div_maxEdgeLen_sq_le_lapEigval`,
  `Papers.arxiv_2605_02670.MetricGraph.weyl_quadratic_lower_bound_lapEigval`,
  `Papers.arxiv_2605_02670.MetricGraph.summable_maternEigval_rpow_neg_two_mul`

## Source correspondence

- `main.tex`:
  - Section 2.2 (Eq. (1), line 142, smoothness parameter $\beta \in (1/4, 1)$).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.MetricGraph

open Filter MeasureTheory Set Topology InnerProductSpace _root_.MetricGraph
open scoped InnerProductSpace

section EigenbasisAndWeyl

variable {V BEdge : Type*} [Fintype BEdge]

/-- $k$-th variational eigenvalue $\lambda_k$ of the Neumann--Kirchhoff Laplacian $-\Delta$ on
`G`. -/
@[expose, nolint defsWithUnderscore]
def lapEigval [Finite V] (G : MetricGraph V BEdge Empty) (k : ℕ) : ℝ :=
  G.schrodingerEigval ∅ (fun _ ↦ 0) 0 k

lemma lapEigval_def [Finite V] (G : MetricGraph V BEdge Empty) (k : ℕ) :
    lapEigval G k = G.schrodingerEigval ∅ (fun _ ↦ 0) 0 k := rfl

/-- $k$-th variational eigenvalue $\mu_k = \lambda_k + \kappa^2$ of the Matérn operator
$L = \kappa^2 - \Delta$ on `G`. -/
@[expose, nolint defsWithUnderscore]
def maternEigval [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ) (k : ℕ) : ℝ :=
  lapEigval G k + κ ^ 2

lemma maternEigval_def [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ) (k : ℕ) :
    maternEigval G κ k = lapEigval G k + κ ^ 2 := rfl

/-- Identification of `maternEigval G κ k` with the Schrödinger eigenvalue for
`maternPotential G κ`. -/
theorem schrodingerEigval_maternPotential_eq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ : ℝ) (k : ℕ) :
    G.schrodingerEigval ∅ (fun _ ↦ 0) (maternPotential G κ) k = maternEigval G κ k := by
  have h := G.schrodingerEigval_add_const ∅ (fun _ ↦ 0) 0 (κ ^ 2) k
  rw [zero_add] at h
  exact h

/-- Canonical $\mathbb{N}$-indexed orthonormal eigenbasis $(e_n)_{n \in \mathbb{N}}$ of
`G.GraphL2` diagonalizing $-\Delta$ and $L = \kappa^2 - \Delta$. -/
@[expose, nolint defsWithUnderscore]
def lapEigenbasis [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    HilbertBasis ℕ ℝ G.GraphL2 :=
  (G.exists_schrodinger_eigenbasis ∅ (fun _ ↦ 0) 0).choose

/-- $H^1(\Gamma)$ variational eigenfunctions $(u_n)_{n \in \mathbb{N}}$ whose $L^2(\Gamma)$ images
are `lapEigenbasis G`. -/
@[expose, nolint defsWithUnderscore]
def lapEigenvec [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (k : ℕ) :
    G.FormDomain ∅ :=
  (G.exists_schrodinger_eigenbasis ∅ (fun _ ↦ 0) 0).choose_spec.choose k

theorem lapEigenvec_spec [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    Monotone (lapEigval G) ∧
      Tendsto (lapEigval G) atTop atTop ∧
      (∀ k, FormDomain.toL2 (lapEigenvec G k) = lapEigenbasis G k) ∧
      ∀ (k : ℕ) (w : G.FormDomain ∅),
        G.schrodingerForm ∅ (fun _ ↦ 0) 0 (lapEigenvec G k) w =
          lapEigval G k * ⟪FormDomain.toL2 (lapEigenvec G k), FormDomain.toL2 w⟫_ℝ :=
  (G.exists_schrodinger_eigenbasis ∅ (fun _ ↦ 0) 0).choose_spec.choose_spec

theorem monotone_lapEigval [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    Monotone (lapEigval G) := (lapEigenvec_spec G).1

theorem tendsto_lapEigval_atTop [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    Tendsto (lapEigval G) atTop atTop := (lapEigenvec_spec G).2.1

theorem toL2_lapEigenvec [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (k : ℕ) :
    FormDomain.toL2 (lapEigenvec G k) = lapEigenbasis G k := (lapEigenvec_spec G).2.2.1 k

theorem lapEigval_nonneg [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (k : ℕ) :
    0 ≤ lapEigval G k := by
  have heig := (lapEigenvec_spec G).2.2.2 k (lapEigenvec G k)
  rw [toL2_lapEigenvec G k, real_inner_self_eq_norm_sq, (lapEigenbasis G).orthonormal.1 k,
    one_pow, mul_one] at heig
  rw [← heig]
  have hpot0 : (0 : G.GraphL2) = maternPotential G 0 := by
    ext e
    filter_upwards [maternPotential_ae_eq G 0 e,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx h0
    have h0' : (0 : G.GraphL2) e x = 0 := h0
    rw [hx, h0', sq, mul_zero]
  have hm := maternForm_self G 0 (lapEigenvec G k)
  rw [maternForm_def, ← hpot0] at hm
  rw [hm]
  positivity

/-- The ground eigenvalue of the Neumann--Kirchhoff Laplacian is $0$. -/
theorem lapEigval_zero_eq_zero [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    lapEigval G 0 = 0 :=
  G.schrodingerEigval_empty_zero_zero

/-- Variational eigenvalue equation for `maternForm G κ` on `lapEigenvec G k`. -/
theorem maternForm_lapEigenvec [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (κ : ℝ)
    (k : ℕ) (w : G.FormDomain ∅) :
    maternForm G κ (lapEigenvec G k) w =
      maternEigval G κ k * ⟪FormDomain.toL2 (lapEigenvec G k), FormDomain.toL2 w⟫_ℝ := by
  have h0 := (lapEigenvec_spec G).2.2.2 k w
  have hsub := G.schrodingerForm_sub ∅ (fun _ ↦ 0) (maternPotential G κ) 0 (lapEigenvec G k) w
  rw [← maternForm_def] at hsub
  rw [maternEigval_def]
  have hpot : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      (maternPotential G κ - 0) e x * FormDomain.edgeRep (lapEigenvec G k) e x *
        FormDomain.edgeRep w e x =
      κ ^ 2 * ⟪FormDomain.toL2 (lapEigenvec G k), FormDomain.toL2 w⟫_ℝ := by
    rw [G.inner_graphL2_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [maternPotential_ae_eq G κ e, FormDomain.toL2_ae_eq_edgeRep (lapEigenvec G k) e,
      FormDomain.toL2_ae_eq_edgeRep w e,
      Lp.coeFn_sub (maternPotential G κ e) ((0 : G.GraphL2) e),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hq hu hw hsubx h0x
    have hq0 : (maternPotential G κ - 0) e x = κ ^ 2 := by
      change (maternPotential G κ e - (0 : G.GraphL2) e) x = κ ^ 2
      have h0' : (0 : G.GraphL2) e x = 0 := h0x
      rw [hsubx, Pi.sub_apply, hq, h0', sub_zero]
    rw [hq0, hu, hw, mul_assoc]
  linarith

theorem monotone_maternEigval [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (κ : ℝ) :
    Monotone (maternEigval G κ) := fun i j hij ↦ by
  rw [maternEigval_def, maternEigval_def]
  linarith [monotone_lapEigval G hij]

theorem tendsto_maternEigval_atTop [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ : ℝ) :
    Tendsto (maternEigval G κ) atTop atTop :=
  Filter.tendsto_atTop_add_const_right atTop (κ ^ 2) (tendsto_lapEigval_atTop G)

theorem sq_le_maternEigval [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (κ : ℝ)
    (k : ℕ) : κ ^ 2 ≤ maternEigval G κ k := by
  rw [maternEigval_def]
  linarith [lapEigval_nonneg G k]

theorem maternEigval_pos [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) {κ : ℝ}
    (hκ : κ ≠ 0) (k : ℕ) : 0 < maternEigval G κ k :=
  (sq_pos_iff.mpr hκ).trans_le (sq_le_maternEigval G κ k)

/-- Maximal bounded-edge length $\max_{e \in \mathcal{E}_{\mathrm{b}}} \ell_e$ on `G` (`0` when
`BEdge` is empty). -/
@[expose, nolint defsWithUnderscore] def maxEdgeLen (G : MetricGraph V BEdge Empty) : ℝ :=
  if h : (Finset.univ : Finset BEdge).Nonempty then
    Finset.univ.sup' h fun e ↦ G.edgeLen e
  else 0

lemma maxEdgeLen_def (G : MetricGraph V BEdge Empty) :
    maxEdgeLen G =
      if h : (Finset.univ : Finset BEdge).Nonempty then
        Finset.univ.sup' h fun e ↦ G.edgeLen e
      else 0 := rfl

lemma edgeLen_le_maxEdgeLen (G : MetricGraph V BEdge Empty) (e : BEdge) :
    G.edgeLen e ≤ maxEdgeLen G := by
  have hne : (Finset.univ : Finset BEdge).Nonempty := ⟨e, Finset.mem_univ e⟩
  rw [maxEdgeLen_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun e' ↦ G.edgeLen e') (Finset.mem_univ e)

lemma maxEdgeLen_pos [Nonempty BEdge] (G : MetricGraph V BEdge Empty) : 0 < maxEdgeLen G := by
  obtain ⟨e⟩ := ‹Nonempty BEdge›
  exact (G.edgeLen_pos e).trans_le (edgeLen_le_maxEdgeLen G e)

omit [Fintype BEdge] in
/-- **One-dimensional subinterval mean-zero Poincaré inequality** for $u \in H^1(\Gamma)$:
if $\int_a^b u_e(t)\,dt = 0$ on $[a, b] \subseteq [0, \ell_e]$, then
$\int_a^b u_e(t)^2\,dt \le (b - a)^2 \int_a^b (u_e'(t))^2\,dt$. -/
theorem poincare_edgeRep_Ioo_of_integral {G : MetricGraph V BEdge Empty}
    (u : G.FormDomain ∅) (e : BEdge) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ G.edgeLen e)
    (hmean : ∫ t in Ioo a b, FormDomain.edgeRep u e t = 0) :
    ∫ t in Ioo a b, FormDomain.edgeRep u e t ^ 2 ≤
      (b - a) ^ 2 * ∫ t in Ioo a b, (FormDomain.toDerivL2 u e t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hIcc_sub : Icc a b ⊆ Icc 0 (G.edgeLen e) := Icc_subset_Icc ha hb
  have hIoo_sub : Ioo a b ⊆ Ioo 0 (G.edgeLen e) := Ioo_subset_Ioo ha hb
  have hcont_u : ContinuousOn (FormDomain.edgeRep u e) (Icc a b) :=
    (FormDomain.continuousOn_edgeRep u e).mono hIcc_sub
  have hint_u_Ioo : IntegrableOn (FormDomain.edgeRep u e) (Ioo a b) volume :=
    (hcont_u.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hξ0⟩ : ∃ ξ ∈ Icc a b, FormDomain.edgeRep u e ξ = 0 := by
    by_contra hne
    push Not at hne
    have hconn : _root_.IsConnected (Icc a b) := isConnected_Icc hlt.le
    have himg : _root_.IsConnected (FormDomain.edgeRep u e '' Icc a b) :=
      hconn.image (FormDomain.edgeRep u e) hcont_u
    have hsign : (∀ t ∈ Icc a b, 0 < FormDomain.edgeRep u e t) ∨
        (∀ t ∈ Icc a b, FormDomain.edgeRep u e t < 0) := by
      rcases lt_or_gt_of_ne (hne a (left_mem_Icc.mpr hlt.le)) with ha_lt | ha_gt
      · right
        intro t ht
        by_contra hge
        have h0mem : (0 : ℝ) ∈ FormDomain.edgeRep u e '' Icc a b :=
          himg.isPreconnected.Icc_subset ⟨a, left_mem_Icc.mpr hlt.le, rfl⟩
            ⟨t, ht, rfl⟩ ⟨ha_lt.le, not_lt.mp hge⟩
        obtain ⟨z, hz, hz0⟩ := h0mem
        exact hne z hz hz0
      · left
        intro t ht
        by_contra hle
        have h0mem : (0 : ℝ) ∈ FormDomain.edgeRep u e '' Icc a b :=
          himg.isPreconnected.Icc_subset ⟨t, ht, rfl⟩
            ⟨a, left_mem_Icc.mpr hlt.le, rfl⟩ ⟨not_lt.mp hle, ha_gt.le⟩
        obtain ⟨z, hz, hz0⟩ := h0mem
        exact hne z hz hz0
    rcases hsign with hpos | hneg
    · have hm := setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hpos t (Ioo_subset_Icc_self ht)).le)
        hint_u_Ioo
      have hsub_supp : Ioo a b ⊆ Function.support (FormDomain.edgeRep u e) ∩ Ioo a b :=
        fun t ht ↦ ⟨(hpos t (Ioo_subset_Icc_self ht)).ne', ht⟩
      have hvol_pos : 0 < volume (Function.support (FormDomain.edgeRep u e) ∩ Ioo a b) :=
        lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt))
          (measure_mono hsub_supp)
      linarith [hm.mpr hvol_pos]
    · have hm := setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          neg_nonneg.mpr (hneg t (Ioo_subset_Icc_self ht)).le)
        hint_u_Ioo.neg
      have hsub_supp : Ioo a b ⊆ Function.support (-FormDomain.edgeRep u e) ∩ Ioo a b :=
        fun t ht ↦ ⟨neg_ne_zero.mpr (hneg t (Ioo_subset_Icc_self ht)).ne, ht⟩
      have hvol_pos : 0 < volume (Function.support (-FormDomain.edgeRep u e) ∩ Ioo a b) :=
        lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt))
          (measure_mono hsub_supp)
      have hneg_int : 0 < ∫ t in Ioo a b, -FormDomain.edgeRep u e t := hm.mpr hvol_pos
      rw [integral_neg, hmean, neg_zero] at hneg_int
      linarith
  have hd_mem : MemLp (FormDomain.toDerivL2 u e) 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp (FormDomain.toDerivL2 u e)).mono_measure (Measure.restrict_mono hIoo_sub le_rfl)
  have hd_abs_int : IntegrableOn (fun s ↦ |FormDomain.toDerivL2 u e s|) (Ioo a b) volume :=
    (hd_mem.norm.integrable one_le_two).congr (Eventually.of_forall fun s ↦ by
      simp only [Real.norm_eq_abs])
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) :
      FormDomain.edgeRep u e t ^ 2 ≤
        (b - a) * ∫ s in Ioo a b, (FormDomain.toDerivL2 u e s) ^ 2 := by
    have hftc := FormDomain.edgeRep_sub_eq_intervalIntegral u e
      (hIcc_sub (Ioo_subset_Icc_self ht)) (hIcc_sub hξ)
    rw [hξ0, sub_zero] at hftc
    have h_abs_le : |FormDomain.edgeRep u e t| ≤
        ∫ s in Ioo a b, |FormDomain.toDerivL2 u e s| := by
      rcases le_total ξ t with hξt | htξ
      · rw [hftc, intervalIntegral.integral_of_le hξt, integral_Ioc_eq_integral_Ioo]
        refine abs_integral_le_integral_abs.trans (setIntegral_mono_set hd_abs_int
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo hξ.1 ht.2.le hx))
      · rw [hftc, intervalIntegral.integral_of_ge htξ, abs_neg, integral_Ioc_eq_integral_Ioo]
        refine abs_integral_le_integral_abs.trans (setIntegral_mono_set hd_abs_int
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo ht.1.le hξ.2 hx))
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
    let g : Lp ℝ 2 (volume.restrict (Ioo a b)) := hd_mem.toLp (FormDomain.toDerivL2 u e)
    have hg_sq : ‖g‖ ^ 2 = ∫ s in Ioo a b, (FormDomain.toDerivL2 u e s) ^ 2 := by
      rw [hd_mem.norm_toLp_sq]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp only [Real.norm_eq_abs, sq_abs]
    have hg_L1 : ∫ s in Ioo a b, |FormDomain.toDerivL2 u e s| ≤ Real.sqrt (b - a) * ‖g‖ := by
      have h1 := Lp.integral_norm_le_mul_norm g
      have hcongr : ∫ s in Ioo a b, |FormDomain.toDerivL2 u e s| = ∫ s in Ioo a b, ‖g s‖ :=
        integral_congr_ae (hd_mem.coeFn_toLp.mono fun s hs ↦ by
          dsimp only; rw [hs, Real.norm_eq_abs])
      rw [hcongr]
      refine h1.trans_eq ?_
      simp only [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofNat]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (sub_nonneg.2 hlt.le), Real.sqrt_eq_rpow]
    have hsq_step : FormDomain.edgeRep u e t ^ 2 ≤ (Real.sqrt (b - a) * ‖g‖) ^ 2 := by
      rw [← sq_abs (FormDomain.edgeRep u e t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h_abs_le.trans hg_L1) 2
    refine hsq_step.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hlt.le), hg_sq]
  have hint_sq : IntegrableOn (fun t ↦ FormDomain.edgeRep u e t ^ 2) (Ioo a b) volume :=
    ((hcont_u.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hconst : ∫ _ in Ioo a b, (b - a) * ∫ s in Ioo a b, (FormDomain.toDerivL2 u e s) ^ 2 =
      (b - a) ^ 2 * ∫ s in Ioo a b, (FormDomain.toDerivL2 u e s) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hlt.le)]
    ring
  rw [← hconst]
  exact setIntegral_mono_on hint_sq (integrableOn_const (hs := by rw [Real.volume_Ioo]; simp))
    measurableSet_Ioo hpt

private lemma form_zero_eq_norm_deriv_sq [Finite V] (G : MetricGraph V BEdge Empty)
    (u : G.FormDomain ∅) :
    G.schrodingerForm ∅ (fun _ ↦ 0) 0 u u = ‖FormDomain.toDerivL2 u‖ ^ 2 := by
  have hpot0 : (0 : G.GraphL2) = maternPotential G 0 := by
    ext e
    filter_upwards [maternPotential_ae_eq G 0 e,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx h0
    have h0' : (0 : G.GraphL2) e x = 0 := h0
    rw [hx, h0', sq, mul_zero]
  have hm := maternForm_self G 0 u
  rw [maternForm_def, ← hpot0] at hm
  rw [hm, zero_pow two_ne_zero, zero_mul, add_zero]

/-- **Weyl-type quadratic eigenvalue lower bound**: for every $k \in \mathbb{N}$ on a compact
rayless metric multigraph `G`,
$\frac{\lfloor k / |\mathcal{E}_{\mathrm{b}}|\rfloor^2}{L_{\max}^2} \le \lambda_k$. -/
theorem div_maxEdgeLen_sq_le_lapEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    ((k / Fintype.card BEdge : ℕ) : ℝ) ^ 2 / maxEdgeLen G ^ 2 ≤ lapEigval G k := by
  let m : ℕ := k / Fintype.card BEdge
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · change ((m : ℝ) ^ 2 / maxEdgeLen G ^ 2) ≤ lapEigval G k
    rw [hm0, Nat.cast_zero, zero_pow two_ne_zero, zero_div]
    exact lapEigval_nonneg G k
  · have h_dim : Fintype.card (BEdge × Fin m) < k + 1 := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.lt_succ_of_le
        ((Nat.div_mul_le_self k (Fintype.card BEdge)).trans' (by rw [mul_comm]))
    have hLmax_pos : 0 < maxEdgeLen G := maxEdgeLen_pos G
    have hm_pos_R : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [lapEigval_def, schrodingerEigval_def]
    refine le_csInf ?_ ?_
    · obtain ⟨basis, eigvec, -, -, hJ, -⟩ := G.exists_schrodinger_eigenbasis ∅ (fun _ ↦ 0) 0
      let v : Fin (k + 1) → G.FormDomain ∅ := fun j ↦ eigvec j.1
      have horth : Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (v j)) := by
        rw [orthonormal_iff_ite]
        intro i j
        rw [show v i = eigvec i.1 from rfl, show v j = eigvec j.1 from rfl, hJ, hJ,
          orthonormal_iff_ite.mp basis.orthonormal i.1 j.1]
        simp [Fin.ext_iff]
      let toL2Lin : G.FormDomain ∅ →ₗ[ℝ] G.GraphL2 :=
        (FormDomain.toL2 (G := G) (D := ∅)).toLinearMap
      have hlin : LinearIndependent ℝ v :=
        horth.linearIndependent.of_comp toL2Lin
      exact ⟨_, Submodule.span ℝ (Set.range v),
        by rw [finrank_span_eq_card hlin, Fintype.card_fin], rfl⟩
    · rintro _ ⟨E, hfinE, rfl⟩
      have : FiniteDimensional ℝ E :=
        Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
      let Λ : E →ₗ[ℝ] (BEdge × Fin m → ℝ) :=
        { toFun := fun u p ↦
            ∫ t in Ioo ((p.2 : ℝ) * (G.edgeLen p.1 / m))
                (((p.2 : ℝ) + 1) * (G.edgeLen p.1 / m)),
              FormDomain.edgeRep u.1 p.1 t
          map_add' := fun u₁ u₂ ↦ by
            ext p
            dsimp only [Pi.add_apply]
            have hle_len : ((p.2 : ℝ) + 1) * (G.edgeLen p.1 / m) ≤ G.edgeLen p.1 := by
              have h1 : ((p.2 : ℝ) + 1) ≤ m := by exact_mod_cast Nat.succ_le_of_lt p.2.2
              calc
                ((p.2 : ℝ) + 1) * (G.edgeLen p.1 / m)
                    ≤ (m : ℝ) * (G.edgeLen p.1 / m) :=
                      mul_le_mul_of_nonneg_right h1 (div_nonneg (G.edgeLen_nonneg p.1) hm_pos_R.le)
                _ = G.edgeLen p.1 := mul_div_cancel₀ _ hm_pos_R.ne'
            have hsub_Icc : Icc ((p.2 : ℝ) * (G.edgeLen p.1 / m))
                (((p.2 : ℝ) + 1) * (G.edgeLen p.1 / m)) ⊆ Icc 0 (G.edgeLen p.1) :=
              Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _)
                (div_nonneg (G.edgeLen_nonneg p.1) hm_pos_R.le)) hle_len
            have hi1 : IntegrableOn (FormDomain.edgeRep u₁.1 p.1)
                (Ioo ((p.2 : ℝ) * (G.edgeLen p.1 / m))
                  (((p.2 : ℝ) + 1) * (G.edgeLen p.1 / m))) volume :=
              (((FormDomain.continuousOn_edgeRep u₁.1 p.1).mono hsub_Icc).integrableOn_Icc).mono_set
                Ioo_subset_Icc_self
            have hi2 : IntegrableOn (FormDomain.edgeRep u₂.1 p.1)
                (Ioo ((p.2 : ℝ) * (G.edgeLen p.1 / m))
                  (((p.2 : ℝ) + 1) * (G.edgeLen p.1 / m))) volume :=
              (((FormDomain.continuousOn_edgeRep u₂.1 p.1).mono hsub_Icc).integrableOn_Icc).mono_set
                Ioo_subset_Icc_self
            have hcongr : (fun t ↦ FormDomain.edgeRep (u₁ + u₂).1 p.1 t) =
                (fun t ↦ FormDomain.edgeRep u₁.1 p.1 t + FormDomain.edgeRep u₂.1 p.1 t) := by
              ext t
              exact FormDomain.edgeRep_add u₁.1 u₂.1 p.1 t
            rw [hcongr]
            exact integral_add hi1 hi2
          map_smul' := fun r u₁ ↦ by
            ext p
            have hcongr : (fun t ↦ FormDomain.edgeRep (r • u₁).1 p.1 t) =
                (fun t ↦ r * FormDomain.edgeRep u₁.1 p.1 t) := by
              ext t
              exact FormDomain.edgeRep_smul r u₁.1 p.1 t
            rw [hcongr]
            exact integral_const_mul r _ }
      have hker : LinearMap.ker Λ ≠ ⊥ :=
        Λ.ker_ne_bot_of_finrank_lt (by simpa [hfinE] using h_dim)
      obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hu₀_val_ne : u₀.1 ≠ 0 := Subtype.coe_ne_coe.mpr hu₀_ne
      have hzero_sub (e : BEdge) (j : Fin m) :
          ∫ t in Ioo ((j : ℝ) * (G.edgeLen e / m)) (((j : ℝ) + 1) * (G.edgeLen e / m)),
            FormDomain.edgeRep u₀.1 e t = 0 :=
        congrFun (LinearMap.mem_ker.mp hu₀_ker) (e, j)
      have h_edge_le (e : BEdge) :
          ∫ t in Ioo 0 (G.edgeLen e), FormDomain.edgeRep u₀.1 e t ^ 2 ≤
            (maxEdgeLen G / m) ^ 2 *
              ∫ t in Ioo 0 (G.edgeLen e), (FormDomain.toDerivL2 u₀.1 e t) ^ 2 := by
        let pt : ℕ → ℝ := fun j ↦ (j : ℝ) * (G.edgeLen e / m)
        have hpt_mono (j : ℕ) : pt j ≤ pt (j + 1) := by
          dsimp [pt]
          exact mul_le_mul_of_nonneg_right (by push_cast; linarith)
            (div_nonneg (G.edgeLen_nonneg e) hm_pos_R.le)
        have hpt_le (j : ℕ) (hj : j ≤ m) : pt j ≤ G.edgeLen e := by
          dsimp [pt]
          calc
            (j : ℝ) * (G.edgeLen e / m) ≤ (m : ℝ) * (G.edgeLen e / m) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
                (div_nonneg (G.edgeLen_nonneg e) hm_pos_R.le)
            _ = G.edgeLen e := mul_div_cancel₀ _ hm_pos_R.ne'
        have hpt0 : pt 0 = 0 := by simp [pt]
        have hptm : pt m = G.edgeLen e := mul_div_cancel₀ _ hm_pos_R.ne'
        have h_sub_poinc (j : Fin m) :
            ∫ t in Ioo (pt j.1) (pt (j.1 + 1)), FormDomain.edgeRep u₀.1 e t ^ 2 ≤
              (maxEdgeLen G / m) ^ 2 *
                ∫ t in Ioo (pt j.1) (pt (j.1 + 1)), (FormDomain.toDerivL2 u₀.1 e t) ^ 2 := by
          have ha : 0 ≤ pt j.1 :=
            mul_nonneg (Nat.cast_nonneg _) (div_nonneg (G.edgeLen_nonneg e) hm_pos_R.le)
          have hmean : ∫ t in Ioo (pt j.1) (pt (j.1 + 1)), FormDomain.edgeRep u₀.1 e t = 0 := by
            simpa [pt, Nat.cast_add, Nat.cast_one] using hzero_sub e j
          have hp := poincare_edgeRep_Ioo_of_integral u₀.1 e ha (hpt_mono j.1)
            (hpt_le (j.1 + 1) (Nat.succ_le_of_lt j.2)) hmean
          have hlen_le : pt (j.1 + 1) - pt j.1 ≤ maxEdgeLen G / m := by
            dsimp [pt]
            have hdiff : ((j.1 + 1 : ℕ) : ℝ) * (G.edgeLen e / m) -
                (j.1 : ℝ) * (G.edgeLen e / m) = G.edgeLen e / m := by
              push_cast; ring
            rw [hdiff]
            exact div_le_div_of_nonneg_right (edgeLen_le_maxEdgeLen G e) hm_pos_R.le
          have hsq_le : (pt (j.1 + 1) - pt j.1) ^ 2 ≤ (maxEdgeLen G / m) ^ 2 :=
            pow_le_pow_left₀ (sub_nonneg.mpr (hpt_mono j.1)) hlen_le 2
          have hi_nonneg :
              0 ≤ ∫ t in Ioo (pt j.1) (pt (j.1 + 1)), (FormDomain.toDerivL2 u₀.1 e t) ^ 2 :=
            setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
          exact hp.trans (mul_le_mul_of_nonneg_right hsq_le hi_nonneg)
        have h_sum_u : ∑ j ∈ Finset.range m,
            ∫ t in pt j..pt (j + 1), FormDomain.edgeRep u₀.1 e t ^ 2 =
            ∫ t in (0 : ℝ)..(G.edgeLen e), FormDomain.edgeRep u₀.1 e t ^ 2 := by
          have hsum := intervalIntegral.sum_integral_adjacent_intervals
            (f := fun t ↦ FormDomain.edgeRep u₀.1 e t ^ 2) (μ := volume) (a := pt) (n := m)
            fun j hj ↦ by
              refine ((FormDomain.continuousOn_edgeRep u₀.1 e).pow 2).intervalIntegrable_of_Icc
                (G.edgeLen_nonneg e) |>.mono_set ?_
              rw [uIcc_of_le (hpt_mono j), uIcc_of_le (G.edgeLen_nonneg e)]
              exact Icc_subset_Icc
                (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (G.edgeLen_nonneg e) hm_pos_R.le))
                (hpt_le (j + 1) (Nat.succ_le_of_lt hj))
          simpa only [hpt0, hptm] using hsum
        have hd_int_full :
            IntegrableOn (fun t ↦ (FormDomain.toDerivL2 u₀.1 e t) ^ 2)
              (Icc 0 (G.edgeLen e)) volume := by
          rw [integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)]
          exact ((Lp.memLp (FormDomain.toDerivL2 u₀.1 e)).integrable_norm_pow two_ne_zero).congr
            (Eventually.of_forall fun t ↦ by simp only [Real.norm_eq_abs, sq_abs])
        have h_sum_d : ∑ j ∈ Finset.range m,
            ∫ t in pt j..pt (j + 1), (FormDomain.toDerivL2 u₀.1 e t) ^ 2 =
            ∫ t in (0 : ℝ)..(G.edgeLen e), (FormDomain.toDerivL2 u₀.1 e t) ^ 2 := by
          have hsum := intervalIntegral.sum_integral_adjacent_intervals
            (f := fun t ↦ (FormDomain.toDerivL2 u₀.1 e t) ^ 2) (μ := volume) (a := pt) (n := m)
            fun j hj ↦ (hd_int_full.mono_set (by
              rw [uIcc_of_le (hpt_mono j)]
              exact Icc_subset_Icc
                (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (G.edgeLen_nonneg e) hm_pos_R.le))
                (hpt_le (j + 1) (Nat.succ_le_of_lt hj)))).intervalIntegrable
          simpa only [hpt0, hptm] using hsum
        have h_conv_u (j : ℕ) :
            ∫ t in pt j..pt (j + 1), FormDomain.edgeRep u₀.1 e t ^ 2 =
              ∫ t in Ioo (pt j) (pt (j + 1)), FormDomain.edgeRep u₀.1 e t ^ 2 := by
          rw [intervalIntegral.integral_of_le (hpt_mono j), integral_Ioc_eq_integral_Ioo]
        have h_conv_d (j : ℕ) :
            ∫ t in pt j..pt (j + 1), (FormDomain.toDerivL2 u₀.1 e t) ^ 2 =
              ∫ t in Ioo (pt j) (pt (j + 1)), (FormDomain.toDerivL2 u₀.1 e t) ^ 2 := by
          rw [intervalIntegral.integral_of_le (hpt_mono j), integral_Ioc_eq_integral_Ioo]
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (G.edgeLen_nonneg e),
          ← h_sum_u, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (G.edgeLen_nonneg e), ← h_sum_d, Finset.mul_sum,
          ← Finset.sum_coe_sort (Finset.range m), ← Finset.sum_coe_sort (Finset.range m)]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : j.1 < m := Finset.mem_range.mp j.2
        rw [h_conv_u j.1, h_conv_d j.1]
        exact h_sub_poinc ⟨j.1, hj⟩
      have h_L2_le : ‖FormDomain.toL2 u₀.1‖ ^ 2 ≤
          (maxEdgeLen G / m) ^ 2 * ‖FormDomain.toDerivL2 u₀.1‖ ^ 2 := by
        rw [G.norm_sq_graphL2_eq_sum (FormDomain.toL2 u₀.1),
          G.norm_sq_graphL2_eq_sum (FormDomain.toDerivL2 u₀.1), Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have he_u : ∫ t in Ioo 0 (G.edgeLen e), (FormDomain.toL2 u₀.1 e t) ^ 2 =
            ∫ t in Ioo 0 (G.edgeLen e), FormDomain.edgeRep u₀.1 e t ^ 2 :=
          integral_congr_ae ((FormDomain.toL2_ae_eq_edgeRep u₀.1 e).mono fun t ht ↦ by
            dsimp only; rw [ht])
        rw [he_u]
        exact h_edge_le e
      have h_norm_pos : 0 < ‖FormDomain.toL2 u₀.1‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
          hu₀_val_ne (FormDomain.injective_toL2 (h0.trans (map_zero (FormDomain.toL2 (G := G)
            (D := ∅))).symm)))
      have hquot : (m : ℝ) ^ 2 / maxEdgeLen G ^ 2 ≤
          G.schrodingerForm ∅ (fun _ ↦ 0) 0 u₀.1 u₀.1 / ‖FormDomain.toL2 u₀.1‖ ^ 2 := by
        rw [form_zero_eq_norm_deriv_sq G u₀.1, le_div_iff₀ h_norm_pos]
        have hmul : (m : ℝ) ^ 2 / maxEdgeLen G ^ 2 * ‖FormDomain.toL2 u₀.1‖ ^ 2 ≤
            (m : ℝ) ^ 2 / maxEdgeLen G ^ 2 *
              ((maxEdgeLen G / (m : ℝ)) ^ 2 * ‖FormDomain.toDerivL2 u₀.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_L2_le (by positivity)
        have hcancel : (m : ℝ) ^ 2 / maxEdgeLen G ^ 2 * (maxEdgeLen G / (m : ℝ)) ^ 2 = 1 := by
          field_simp [hm_pos_R.ne', hLmax_pos.ne']
        rw [← mul_assoc, hcancel, one_mul] at hmul
        exact hmul
      exact hquot.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E)
        ⟨u₀.1, u₀.2, hu₀_val_ne, rfl⟩)

/-- **Quadratic Weyl lower bound (linear index form)** for $k \ge |\mathcal{E}_{\mathrm{b}}|$:
$\frac{(k + 1)^2}{4 |\mathcal{E}_{\mathrm{b}}|^2 L_{\max}^2} \le \lambda_k$. -/
theorem weyl_quadratic_lower_bound_lapEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {k : ℕ} (hk : Fintype.card BEdge ≤ k) :
    ((k + 1 : ℝ) / (2 * (Fintype.card BEdge : ℝ) * maxEdgeLen G)) ^ 2 ≤ lapEigval G k := by
  have hE_pos : 0 < Fintype.card BEdge := Fintype.card_pos
  have hm_ge1 : 1 ≤ k / Fintype.card BEdge := (Nat.le_div_iff_mul_le hE_pos).mpr (by simpa)
  have hdiv_ge : (k + 1 : ℝ) / (2 * (Fintype.card BEdge : ℝ)) ≤
      ((k / Fintype.card BEdge : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : k + 1 ≤ (k / Fintype.card BEdge + 1) * Fintype.card BEdge := by
      have hmod := Nat.div_add_mod k (Fintype.card BEdge)
      have hlt := Nat.mod_lt k hE_pos
      nlinarith
    have hnat2 : (k / Fintype.card BEdge + 1) * Fintype.card BEdge ≤
        2 * (k / Fintype.card BEdge) * Fintype.card BEdge := by
      have : k / Fintype.card BEdge + 1 ≤ 2 * (k / Fintype.card BEdge) := by omega
      exact Nat.mul_le_mul_right _ this
    have hcast : ((k + 1 : ℕ) : ℝ) ≤
        ((2 * (k / Fintype.card BEdge) * Fintype.card BEdge : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hnat.trans hnat2)
    push_cast at hcast
    linarith
  have hLmax_pos : 0 < maxEdgeLen G := maxEdgeLen_pos G
  have hsq : ((k + 1 : ℝ) / (2 * (Fintype.card BEdge : ℝ) * maxEdgeLen G)) ^ 2 ≤
      ((k / Fintype.card BEdge : ℕ) : ℝ) ^ 2 / maxEdgeLen G ^ 2 := by
    rw [div_pow, show (2 * (Fintype.card BEdge : ℝ) * maxEdgeLen G) ^ 2 =
        (2 * (Fintype.card BEdge : ℝ)) ^ 2 * maxEdgeLen G ^ 2 by ring,
      ← div_div, ← div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv_ge 2)
      (sq_nonneg (maxEdgeLen G))
  exact hsq.trans (div_maxEdgeLen_sq_le_lapEigval G k)

/-- **Trace-class summability**: for any $\kappa \ne 0$ and $\beta > 1 / 4$, the covariance
eigenvalue series $\sum_{n = 0}^\infty \mu_n^{-2\beta} =
\sum_{n=0}^\infty (\lambda_n + \kappa^2)^{-2\beta}$ converges. -/
theorem summable_maternEigval_rpow_neg_two_mul [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ : 1 / 4 < β) :
    Summable fun n : ℕ ↦ (maternEigval G κ n) ^ (-(2 * β)) := by
  let N : ℕ := Fintype.card BEdge
  have hN_card_pos : 0 < N := Fintype.card_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_card_pos
  have hLmax_pos : 0 < maxEdgeLen G := maxEdgeLen_pos G
  let C : ℝ := (2 * (N : ℝ) * maxEdgeLen G) ^ (4 * β)
  have hC_pos : 0 < C := by positivity
  rw [← summable_nat_add_iff N]
  have hp_sum : Summable fun k : ℕ ↦ C * ((k + N : ℕ) : ℝ) ^ (-(4 * β)) := by
    have hp : Summable fun k : ℕ ↦ ((k : ℝ) ^ (4 * β))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hp' : Summable fun k : ℕ ↦ ((k : ℝ) ^ (-(4 * β))) :=
      hp.congr fun k ↦ (Real.rpow_neg (Nat.cast_nonneg k) (4 * β)).symm
    have hp'' : Summable fun k : ℕ ↦ (((k + N : ℕ) : ℝ) ^ (-(4 * β))) :=
      (summable_nat_add_iff N).mpr hp'
    exact hp''.mul_left C
  refine hp_sum.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (maternEigval_pos G hκ _).le _)
    fun k ↦ ?_
  have hw := weyl_quadratic_lower_bound_lapEigval G (k := k + N) (Nat.le_add_left N k)
  have hmu_ge : (((k + N : ℕ) : ℝ) / (2 * (N : ℝ) * maxEdgeLen G)) ^ 2 ≤
      maternEigval G κ (k + N) := by
    have h1 : (((k + N : ℕ) : ℝ) / (2 * (N : ℝ) * maxEdgeLen G)) ^ 2 ≤
        (((k + N : ℕ) + 1 : ℝ) / (2 * (N : ℝ) * maxEdgeLen G)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity)) 2
      linarith
    have h2 : lapEigval G (k + N) ≤ maternEigval G κ (k + N) := by
      rw [maternEigval_def]; linarith [sq_nonneg κ]
    exact (h1.trans hw).trans h2
  have hkn_pos : 0 < ((k + N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_right k hN_card_pos)
  have hbase_pos : 0 < (((k + N : ℕ) : ℝ) / (2 * (N : ℝ) * maxEdgeLen G)) ^ 2 := by positivity
  have hrpow : (maternEigval G κ (k + N)) ^ (-(2 * β)) ≤
      ((((k + N : ℕ) : ℝ) / (2 * (N : ℝ) * maxEdgeLen G)) ^ 2) ^ (-(2 * β)) :=
    Real.rpow_le_rpow_of_nonpos hbase_pos hmu_ge (by linarith)
  refine hrpow.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.div_rpow hkn_pos.le (by positivity), show ((2 : ℕ) : ℝ) * -(2 * β) = -(4 * β) by ring,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) * maxEdgeLen G),
    Real.rpow_neg hkn_pos.le, div_inv_eq_mul, inv_eq_one_div]
  dsimp [C]
  ring

end EigenbasisAndWeyl

end Papers.arxiv_2605_02670.MetricGraph

end
