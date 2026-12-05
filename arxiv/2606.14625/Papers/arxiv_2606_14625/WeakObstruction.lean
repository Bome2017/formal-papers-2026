module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14625.PolygonalReduction
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Closed Witness-Contact Order, Weak Obstructions, and Compactness Reductions

This module formalizes uniform stability of oriented support offsets and contact faces, the closed
witness-contact order principle under subsequential parameter extraction, Arzelà--Ascoli
compactness for uniformly bounded $1$-Lipschitz planar curves on $[0, L]$, weak obstructions of
length at most $L$ (specializing to $L = 1$ and $L = 10048 / 10000$), the weak-hull compactness
reduction, stabilized finite weak support-role assignments $\mathcal{R}$ and obstruction classes
$\mathcal{A}(K, \mathcal{R})$, and length-minimizing selection in $\mathcal{A}(K, \mathcal{R})$.

## Main declarations

- `Papers.arxiv_2606_14625.closed_witness_contact_order_of_length`,
  `Papers.arxiv_2606_14625.closed_witness_contact_order`: subsequential limit preservation of
  support-face contacts and weak parameter-order inequalities.
- `Papers.arxiv_2606_14625.lipschitz_subseq_tendstoUniformlyOn_of_length`,
  `Papers.arxiv_2606_14625.lipschitz_subseq_tendstoUniformlyOn`: Arzelà--Ascoli uniform
  subsequence extraction for $1$-Lipschitz curves in `Plane`.
- `Papers.arxiv_2606_14625.WeakObstructionOfLength`,
  `Papers.arxiv_2606_14625.WeakObstruction`,
  `Papers.arxiv_2606_14625.weak_hull_reduction_of_length`,
  `Papers.arxiv_2606_14625.weak_hull_reduction`: weak obstructions and Hausdorff convex-hull
  reduction.
- `Papers.arxiv_2606_14625.SupportRoleAssignment`,
  `Papers.arxiv_2606_14625.RealizesRoleAssignment`,
  `Papers.arxiv_2606_14625.RoleObstructionClass`,
  `Papers.arxiv_2606_14625.closed_weak_order_selection_of_length`,
  `Papers.arxiv_2606_14625.closed_weak_order_selection`: compactness and arclength minimizer
  existence in stabilized finite support-role classes (`lem:closed-order-selection`).

## Source correspondence

- `arXiv:2606.14625`, Section 2.2 (`lem:closed-contact-order`).
- `arXiv:2606.14625`, Section 2.3 & Appendix B.2 (`def:weak-obstruction`, `lem:reduction`,
  `lem:closed-order-selection`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14625

open Filter Metric Real Set Topology
open scoped NNReal ENNReal

/-! ### 1. Support-function stability and closed witness-contact order -/

private lemma abs_supportProj_sub_le (X Y : Plane) (θ : ℝ) :
    |supportProj X θ - supportProj Y θ| ≤ dist X Y := by
  rw [supportProj_sub_inner, dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_supportNormal, mul_one])

/-- Uniform perturbation bound on `supportOffset` of convex hulls of curve images. -/
theorem abs_supportOffset_sub_le {s : Set ℝ} (hs_comp : IsCompact s) (hs_ne : s.Nonempty)
    {f₁ f₂ : ℝ → Plane} (hf₁ : ContinuousOn f₁ s) (hf₂ : ContinuousOn f₂ s)
    {ε : ℝ} (hdist : ∀ t ∈ s, dist (f₁ t) (f₂ t) ≤ ε) (θ : ℝ) :
    |supportOffset (convexHull ℝ (f₁ '' s)) θ -
      supportOffset (convexHull ℝ (f₂ '' s)) θ| ≤ ε := by
  rw [supportOffset_convexHull (hs_comp.image_of_continuousOn hf₁) (hs_ne.image f₁) θ,
    supportOffset_convexHull (hs_comp.image_of_continuousOn hf₂) (hs_ne.image f₂) θ,
    abs_sub_le_iff]
  have half_le : ∀ {g₁ g₂ : ℝ → Plane}, ContinuousOn g₂ s →
      (∀ t ∈ s, dist (g₁ t) (g₂ t) ≤ ε) →
      supportOffset (g₁ '' s) θ - supportOffset (g₂ '' s) θ ≤ ε := by
    intro g₁ g₂ hg₂ hd
    rw [sub_le_iff_le_add']
    refine csSup_le ((hs_ne.image g₁).image _) ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hdiff := (abs_le.mp (abs_supportProj_sub_le (g₁ t) (g₂ t) θ)).2
    have hle2 : supportProj (g₂ t) θ ≤ supportOffset (g₂ '' s) θ :=
      subset_supportHalfPlane_of_isCompact (hs_comp.image_of_continuousOn hg₂) θ ⟨t, ht, rfl⟩
    linarith [hd t ht]
  exact ⟨half_le hf₂ hdist, half_le hf₁ fun t ht => dist_comm (f₂ t) (f₁ t) ▸ hdist t ht⟩

/-- Continuity of `supportOffset` along uniformly convergent curves on `[0, L]`. -/
theorem tendsto_supportOffset_of_tendstoUniformlyOn_Icc {L : ℝ} (hL : 0 ≤ L)
    {γseq : ℕ → ℝ → Plane} {γ : ℝ → Plane}
    (hcont_n : ∀ n, ContinuousOn (γseq n) (Set.Icc 0 L))
    (hcont : ContinuousOn γ (Set.Icc 0 L))
    (hunif : TendstoUniformlyOn γseq γ atTop (Set.Icc 0 L)) (θ : ℝ) :
    Tendsto (fun n => supportOffset (convexHull ℝ (γseq n '' Set.Icc 0 L)) θ) atTop
      (𝓝 (supportOffset (convexHull ℝ (γ '' Set.Icc 0 L)) θ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hle := abs_supportOffset_sub_le isCompact_Icc (nonempty_Icc.mpr hL)
    (hcont_n n) hcont
    (fun t ht => (dist_comm (γ t) (γseq n t) ▸ (hN n hn t ht).le)) θ
  linarith

/-- Continuity of `supportOffset` along uniformly convergent curves on `[0, 1]`. -/
theorem tendsto_supportOffset_of_tendstoUniformlyOn {γseq : ℕ → ℝ → Plane} {γ : ℝ → Plane}
    (hcont_n : ∀ n, ContinuousOn (γseq n) (Set.Icc 0 1)) (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hunif : TendstoUniformlyOn γseq γ atTop (Set.Icc 0 1)) (θ : ℝ) :
    Tendsto (fun n => supportOffset (convexHull ℝ (γseq n '' Set.Icc 0 1)) θ) atTop
      (𝓝 (supportOffset (convexHull ℝ (γ '' Set.Icc 0 1)) θ)) :=
  tendsto_supportOffset_of_tendstoUniformlyOn_Icc zero_le_one hcont_n hcont hunif θ

private lemma tendsto_eval_of_tendstoUniformlyOn {L : ℝ} {γseq : ℕ → ℝ → Plane} {γ : ℝ → Plane}
    (hcont : ContinuousOn γ (Set.Icc 0 L))
    (hunif : TendstoUniformlyOn γseq γ atTop (Set.Icc 0 L))
    {tseq : ℕ → ℝ} {tlim : ℝ} (ht_mem : ∀ n, tseq n ∈ Set.Icc 0 L)
    (ht_tend : Tendsto tseq atTop (𝓝 tlim)) :
    Tendsto (fun n => γseq n (tseq n)) atTop (𝓝 (γ tlim)) := by
  have htlim_mem : tlim ∈ Set.Icc (0 : ℝ) L :=
    isClosed_Icc.mem_of_tendsto ht_tend (Eventually.of_forall ht_mem)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
  have hγ_tend : Tendsto (fun n => γ (tseq n)) atTop (𝓝 (γ tlim)) :=
    (hcont tlim htlim_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
        (Eventually.of_forall ht_mem))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hγ_tend (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : dist (γseq n (tseq n)) (γ (tseq n)) < ε / 2 :=
    dist_comm (γ (tseq n)) _ ▸ hN₁ n (le_of_max_le_left hn) (tseq n) (ht_mem n)
  have h2 : dist (γ (tseq n)) (γ tlim) < ε / 2 := hN₂ n (le_of_max_le_right hn)
  linarith [dist_triangle (γseq n (tseq n)) (γ (tseq n)) (γ tlim)]

/-- Pointwise stability of `TouchesSupport` under uniform curve convergence and parameter
convergence on `[0, L]`. -/
theorem touchesSupport_of_tendstoUniformlyOn_Icc {L : ℝ} (hL : 0 ≤ L)
    {γseq : ℕ → ℝ → Plane} {γ : ℝ → Plane}
    (hcont_n : ∀ n, ContinuousOn (γseq n) (Set.Icc 0 L))
    (hcont : ContinuousOn γ (Set.Icc 0 L))
    (hunif : TendstoUniformlyOn γseq γ atTop (Set.Icc 0 L))
    {tseq : ℕ → ℝ} {tlim : ℝ} (ht_mem : ∀ n, tseq n ∈ Set.Icc 0 L)
    (ht_tend : Tendsto tseq atTop (𝓝 tlim)) (θ : ℝ)
    (hcontact : ∀ n, TouchesSupport (convexHull ℝ (γseq n '' Set.Icc 0 L)) θ (γseq n (tseq n))) :
    Tendsto (fun n => γseq n (tseq n)) atTop (𝓝 (γ tlim)) ∧
      TouchesSupport (convexHull ℝ (γ '' Set.Icc 0 L)) θ (γ tlim) := by
  have htlim_mem : tlim ∈ Set.Icc (0 : ℝ) L :=
    isClosed_Icc.mem_of_tendsto ht_tend (Eventually.of_forall ht_mem)
  have hpt_tend := tendsto_eval_of_tendstoUniformlyOn hcont hunif ht_mem ht_tend
  refine ⟨hpt_tend, subset_convexHull ℝ _ ⟨tlim, htlim_mem, rfl⟩, ?_⟩
  have hlhs : Tendsto (fun n => supportProj (γseq n (tseq n)) θ) atTop
      (𝓝 (supportProj (γ tlim) θ)) :=
    hpt_tend.inner tendsto_const_nhds
  have hrhs := tendsto_supportOffset_of_tendstoUniformlyOn_Icc hL hcont_n hcont hunif θ
  exact tendsto_nhds_unique hlhs (hrhs.congr' (Eventually.of_forall fun n => (hcontact n).2.symm))

/-- Pointwise stability of `TouchesSupport` under uniform curve convergence and parameter
convergence on `[0, 1]`. -/
theorem touchesSupport_of_tendstoUniformlyOn {γseq : ℕ → ℝ → Plane} {γ : ℝ → Plane}
    (hcont_n : ∀ n, ContinuousOn (γseq n) (Set.Icc 0 1)) (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hunif : TendstoUniformlyOn γseq γ atTop (Set.Icc 0 1))
    {tseq : ℕ → ℝ} {tlim : ℝ} (ht_mem : ∀ n, tseq n ∈ Set.Icc 0 1)
    (ht_tend : Tendsto tseq atTop (𝓝 tlim)) (θ : ℝ)
    (hcontact : ∀ n, TouchesSupport (convexHull ℝ (γseq n '' Set.Icc 0 1)) θ (γseq n (tseq n))) :
    Tendsto (fun n => γseq n (tseq n)) atTop (𝓝 (γ tlim)) ∧
      TouchesSupport (convexHull ℝ (γ '' Set.Icc 0 1)) θ (γ tlim) :=
  touchesSupport_of_tendstoUniformlyOn_Icc zero_le_one hcont_n hcont hunif ht_mem ht_tend θ hcontact

private lemma tendstoUniformlyOn_subseq {s : Set ℝ} {γseq : ℕ → ℝ → Plane} {γ : ℝ → Plane}
    (hunif : TendstoUniformlyOn γseq γ atTop s) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoUniformlyOn (fun m => γseq (φ m)) γ atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
  exact ⟨N, fun m hm t ht => hN (φ m) (hm.trans (hφ.id_le m)) t ht⟩

/-- **Closed Witness-Contact Order (`lem:closed-contact-order`, general `[0, L]`)**:
Given continuous curves `γseq` on `[0, L]` converging uniformly to `γ`, closed intervals
`I_j ⊆ [0, L]`, and witness parameters `tseq n j ∈ I_j` touching `L_{θ_j}(conv(γseq n([0, L])))`
and satisfying weak order relations `rel i j`, a strictly increasing subsequence `φ` extracts limits
`tlim j ∈ I_j` with `γ (tlim j)` touching `L_{θ_j}(conv(γ([0, L])))` and
`rel i j → tlim i ≤ tlim j`. -/
theorem closed_witness_contact_order_of_length {L : ℝ} (hL : 0 ≤ L) {N : ℕ}
    {γseq : ℕ → ℝ → Plane} {γ : ℝ → Plane}
    (hcont_n : ∀ n, ContinuousOn (γseq n) (Set.Icc 0 L))
    (hcont : ContinuousOn γ (Set.Icc 0 L))
    (hunif : TendstoUniformlyOn γseq γ atTop (Set.Icc 0 L))
    {I : Fin N → Set ℝ} (hI_sub : ∀ j, I j ⊆ Set.Icc 0 L) (hI_closed : ∀ j, IsClosed (I j))
    {tseq : ℕ → Fin N → ℝ} (ht_mem : ∀ n j, tseq n j ∈ I j) (θ : Fin N → ℝ)
    (hcontact : ∀ n j,
      TouchesSupport (convexHull ℝ (γseq n '' Set.Icc 0 L)) (θ j) (γseq n (tseq n j)))
    {rel : Fin N → Fin N → Prop} (hord : ∀ n i j, rel i j → tseq n i ≤ tseq n j) :
    ∃ (φ : ℕ → ℕ) (tlim : Fin N → ℝ),
      StrictMono φ ∧
        Tendsto (tseq ∘ φ) atTop (𝓝 tlim) ∧
        (∀ j, Tendsto (fun m => γseq (φ m) (tseq (φ m) j)) atTop (𝓝 (γ (tlim j)))) ∧
        (∀ j, tlim j ∈ I j) ∧
        (∀ j, TouchesSupport (convexHull ℝ (γ '' Set.Icc 0 L)) (θ j) (γ (tlim j))) ∧
        ∀ i j, rel i j → tlim i ≤ tlim j := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) L) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨tlim, _, φ, hφ_mono, hφ_tend⟩ :=
    hcube.tendsto_subseq fun n j _ => hI_sub j (ht_mem n j)
  have hj_tend : ∀ j, Tendsto (fun m => tseq (φ m) j) atTop (𝓝 (tlim j)) :=
    tendsto_pi_nhds.mp hφ_tend
  have hunif_sub := tendstoUniformlyOn_subseq hunif hφ_mono
  have htouch_all : ∀ j, Tendsto (fun m => γseq (φ m) (tseq (φ m) j)) atTop (𝓝 (γ (tlim j))) ∧
      TouchesSupport (convexHull ℝ (γ '' Set.Icc 0 L)) (θ j) (γ (tlim j)) := fun j =>
    touchesSupport_of_tendstoUniformlyOn_Icc hL (fun m => hcont_n (φ m)) hcont hunif_sub
      (fun m => hI_sub j (ht_mem (φ m) j)) (hj_tend j) (θ j) (fun m => hcontact (φ m) j)
  refine ⟨φ, tlim, hφ_mono, hφ_tend, fun j => (htouch_all j).1, ?_, fun j => (htouch_all j).2, ?_⟩
  · exact fun j => (hI_closed j).mem_of_tendsto (hj_tend j)
      (Eventually.of_forall fun m => ht_mem (φ m) j)
  · exact fun i j hij => le_of_tendsto_of_tendsto (hj_tend i) (hj_tend j)
      (Eventually.of_forall fun m => hord (φ m) i j hij)

/-- **Closed Witness-Contact Order (`lem:closed-contact-order`)**:
Subsequential preservation of finite support-face witness contacts and weak parameter-order
relations on `[0, 1]`. -/
theorem closed_witness_contact_order {N : ℕ} {γseq : ℕ → ℝ → Plane} {γ : ℝ → Plane}
    (hcont_n : ∀ n, ContinuousOn (γseq n) (Set.Icc 0 1)) (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hunif : TendstoUniformlyOn γseq γ atTop (Set.Icc 0 1))
    {I : Fin N → Set ℝ} (hI_sub : ∀ j, I j ⊆ Set.Icc 0 1) (hI_closed : ∀ j, IsClosed (I j))
    {tseq : ℕ → Fin N → ℝ} (ht_mem : ∀ n j, tseq n j ∈ I j) (θ : Fin N → ℝ)
    (hcontact : ∀ n j,
      TouchesSupport (convexHull ℝ (γseq n '' Set.Icc 0 1)) (θ j) (γseq n (tseq n j)))
    {rel : Fin N → Fin N → Prop} (hord : ∀ n i j, rel i j → tseq n i ≤ tseq n j) :
    ∃ (φ : ℕ → ℕ) (tlim : Fin N → ℝ),
      StrictMono φ ∧
        Tendsto (tseq ∘ φ) atTop (𝓝 tlim) ∧
        (∀ j, Tendsto (fun m => γseq (φ m) (tseq (φ m) j)) atTop (𝓝 (γ (tlim j)))) ∧
        (∀ j, tlim j ∈ I j) ∧
        (∀ j, TouchesSupport (convexHull ℝ (γ '' Set.Icc 0 1)) (θ j) (γ (tlim j))) ∧
        ∀ i j, rel i j → tlim i ≤ tlim j :=
  closed_witness_contact_order_of_length zero_le_one hcont_n hcont hunif hI_sub hI_closed
    ht_mem θ hcontact hord

/-! ### 2. Arzelà--Ascoli compactness and weak obstructions of length at most `L` -/

/-- Arzelà--Ascoli subsequential uniform convergence on `[0, L]` (`0 ≤ L`) for uniformly bounded
`1`-Lipschitz curves in `ℝ²`. -/
theorem lipschitz_subseq_tendstoUniformlyOn_of_length {L : ℝ} (hL : 0 ≤ L)
    {γseq : ℕ → ℝ → Plane} {R : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ n, ‖γseq n 0‖ ≤ R)
    (hlip : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L,
      dist (γseq n s) (γseq n t) ≤ |s - t|) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → Plane),
      StrictMono φ ∧
        (∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) ∧
        TendstoUniformlyOn (γseq ∘ φ) γ atTop (Set.Icc 0 L) := by
  let _ := hR
  let I0L := Set.Icc (0 : ℝ) L
  have : CompactSpace I0L := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont_n : ∀ n, ContinuousOn (γseq n) I0L := fun n =>
    (lipschitzOnWith_iff_dist_le_mul (K := 1).mpr fun s hs t ht => by
      simpa [NNReal.coe_one, one_mul, Real.dist_eq] using hlip n s hs t ht).continuousOn
  let F (n : ℕ) : BoundedContinuousFunction I0L Plane := BoundedContinuousFunction.mkOfCompact
    ⟨I0L.domRestrict (γseq n), continuousOn_iff_continuous_domRestrict.mp (hcont_n n)⟩
  let sBall := Metric.closedBall (0 : Plane) (R + L)
  have hin_s : ∀ f ∈ Set.range F, ∀ x : I0L, (f : I0L → Plane) x ∈ sBall := by
    rintro _ ⟨n, rfl⟩ x
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : dist (γseq n x.1) (γseq n 0) ≤ L := by
      have h := hlip n x.1 x.2 0 ⟨le_rfl, hL⟩
      rw [sub_zero, abs_of_nonneg x.2.1] at h
      exact h.trans x.2.2
    have hnorm_diff : ‖γseq n x.1 - γseq n 0‖ ≤ L := by
      rwa [dist_eq_norm] at hd
    have hFn : (F n) x = γseq n x.1 := rfl
    rw [hFn]
    linarith [norm_le_norm_add_norm_sub' (γseq n x.1) (γseq n 0), hbdd n]
  have hequi : Equicontinuous (fun f : Set.range F => (f.1 : I0L → Plane)) := by
    intro x₀
    refine Metric.equicontinuousAt_of_continuity_modulus (fun x : I0L => dist x₀ x)
      (continuous_const.dist continuous_id |>.tendsto' x₀ 0 (dist_self x₀)) _
      (Eventually.of_forall fun x ⟨_, ⟨n, rfl⟩⟩ => ?_)
    simpa [F, Subtype.dist_eq, Real.dist_eq] using hlip n x₀.1 x₀.2 x.1 x.2
  have hcomp_cl : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli sBall (isCompact_closedBall _ _) _
      (fun f x hf => hin_s f hf x) hequi
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ := hcomp_cl.tendsto_subseq fun n => subset_closure ⟨n, rfl⟩
  have hunif_sub : TendstoUniformly (fun m x => γseq (φ m) (x : I0L).1) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_tend
  let proj (t : ℝ) : I0L :=
    ⟨max 0 (min L t), le_max_left _ _, max_le hL (min_le_left _ _)⟩
  let γ (t : ℝ) : Plane := g (proj t)
  have hproj_id : ∀ x : I0L, proj x.1 = x := fun x => Subtype.ext <| by
    dsimp only [proj]
    rw [min_eq_right x.2.2, max_eq_right x.2.1]
  have hglip : ∀ x y : I0L, dist (g x) (g y) ≤ |x.1 - y.1| := fun x y => by
    have hptx : Tendsto (fun m => γseq (φ m) x.1) atTop (𝓝 (g x)) := hunif_sub.tendsto_at x
    have hpty : Tendsto (fun m => γseq (φ m) y.1) atTop (𝓝 (g y)) := hunif_sub.tendsto_at y
    exact le_of_tendsto (hptx.dist hpty) (Eventually.of_forall fun m => hlip (φ m) x.1 x.2 y.1 y.2)
  refine ⟨φ, γ, hφ_mono, fun s t => ?_, ?_⟩
  · have hlip_p : LipschitzWith 1 (fun r : ℝ => max (0 : ℝ) (min L r)) :=
      (LipschitzWith.id.const_min L).const_max 0
    exact (hglip (proj s) (proj t)).trans
      (by simpa [Real.dist_eq, proj] using hlip_p.dist_le_mul s t)
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have heq_g : γ ∘ (Subtype.val : I0L → ℝ) = g := funext fun x => congrArg g (hproj_id x)
    rw [heq_g]
    exact hunif_sub

/-- Arzelà--Ascoli subsequential uniform convergence on `[0, 1]` for uniformly bounded
`1`-Lipschitz curves in `ℝ²`. -/
theorem lipschitz_subseq_tendstoUniformlyOn {γseq : ℕ → ℝ → Plane} {R : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ n, ‖γseq n 0‖ ≤ R)
    (hlip : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γseq n s) (γseq n t) ≤ |s - t|) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → Plane),
      StrictMono φ ∧
        (∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) ∧
        TendstoUniformlyOn (γseq ∘ φ) γ atTop (Set.Icc 0 1) :=
  lipschitz_subseq_tendstoUniformlyOn_of_length zero_le_one hR hbdd hlip

private lemma simplePolygonalArc_image_Icc_eq {α : SimplePolygonalArc} {L : ℝ} (hlen : α.len ≤ L) :
    α.toFun '' Set.Icc 0 L = α.arcImage :=
  Subset.antisymm (by rintro _ ⟨t, _, rfl⟩; exact α.toFun_mem_arcImage t)
    (by rw [α.arcImage_def]; exact image_mono (Icc_subset_Icc_right hlen))

private lemma simplePolygonalArc_eVariationOn_Icc_le {α : SimplePolygonalArc} {L : ℝ}
    (hlen : α.len ≤ L) :
    eVariationOn α.toFun (Set.Icc 0 L) ≤ ENNReal.ofReal L := by
  let I0L : Set ℝ := Set.Icc 0 L
  have hsplit := eVariationOn.Icc_add_Icc (f := α.toFun) (s := I0L)
    α.len_pos.le hlen ⟨α.len_pos.le, hlen⟩
  rw [inter_eq_self_of_subset_right (Icc_subset_Icc_right hlen),
    inter_eq_self_of_subset_right (Icc_subset_Icc_left α.len_pos.le), inter_self] at hsplit
  have hconst : eVariationOn α.toFun (Set.Icc α.len L) = 0 :=
    eVariationOn.constant_on (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      rw [α.toFun_of_len_le s hs.1, α.toFun_of_len_le t ht.1])
  change eVariationOn α.toFun I0L ≤ ENNReal.ofReal L
  rw [← hsplit, hconst, add_zero]
  exact α.eVariationOn_le_len.trans (ENNReal.ofReal_le_ofReal hlen)

/-- A *weak obstruction of length at most `L`* (`def:weak-obstruction`, parameterized by `L`):
a limiting curve `curve : ℝ → Plane` obtained as a uniform limit on `[0, L]` of unit-speed
`SimplePolygonalArc`s `approx n` of length at most `L` (clamped constantly outside
`[0, (approx n).len]`), together with finitely many witness parameters
`witnessParams : Fin numWitnesses → ℝ` in prescribed closed intervals `witnessIntervals j ⊆ [0, L]`.
-/
structure WeakObstructionOfLength (L : ℝ) where
  /-- Number `N` of recorded witness parameters. -/
  numWitnesses : ℕ
  /-- Limiting parametrized curve `η : ℝ → Plane`. -/
  curve : ℝ → Plane
  /-- Sequence of simple polygonal approximants `α_n` of length at most `L`. -/
  approx : ℕ → SimplePolygonalArc
  approx_len_le : ∀ n, (approx n).len ≤ L
  tendsto_approx : TendstoUniformlyOn (fun n => (approx n).toFun) curve atTop (Set.Icc 0 L)
  /-- Prescribed closed parameter intervals `I_j ⊆ [0, L]`. -/
  witnessIntervals : Fin numWitnesses → Set ℝ
  witnessIntervals_subset : ∀ j, witnessIntervals j ⊆ Set.Icc 0 L
  witnessIntervals_isClosed : ∀ j, IsClosed (witnessIntervals j)
  /-- Selected witness parameters `t_1, ..., t_N`. -/
  witnessParams : Fin numWitnesses → ℝ
  witnessParams_mem : ∀ j, witnessParams j ∈ witnessIntervals j

/-- A *weak obstruction of length at most one* (`def:weak-obstruction`). -/
abbrev WeakObstruction : Type := WeakObstructionOfLength 1

namespace WeakObstructionOfLength

/-- Planar curve image `W.curve '' [0, L]`. -/
def curveImage {L : ℝ} (W : WeakObstructionOfLength L) : Set Plane :=
  W.curve '' Set.Icc 0 L

/-- Convex hull `convexHull ℝ W.curveImage`. -/
def hull {L : ℝ} (W : WeakObstructionOfLength L) : Set Plane :=
  convexHull ℝ W.curveImage

@[simp]
theorem curveImage_def {L : ℝ} (W : WeakObstructionOfLength L) :
    W.curveImage = W.curve '' Set.Icc 0 L := by rfl

@[simp]
theorem hull_def {L : ℝ} (W : WeakObstructionOfLength L) :
    W.hull = convexHull ℝ (W.curve '' Set.Icc 0 L) := by rfl

/-- `W.curve` is `1`-Lipschitz on `[0, L]`. -/
theorem lipschitzOn_curve {L : ℝ} (W : WeakObstructionOfLength L) :
    ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L,
      dist (W.curve s) (W.curve t) ≤ |s - t| := by
  intro s hs t ht
  exact le_of_tendsto ((W.tendsto_approx.tendsto_at hs).dist (W.tendsto_approx.tendsto_at ht))
    (Eventually.of_forall fun n => (W.approx n).lipschitz_one s t)

/-- `W.curve` is continuous on `[0, L]`. -/
theorem continuousOn_curve {L : ℝ} (W : WeakObstructionOfLength L) :
    ContinuousOn W.curve (Set.Icc 0 L) :=
  (lipschitzOnWith_iff_dist_le_mul (K := 1).mpr fun s hs t ht => by
    simpa [NNReal.coe_one, one_mul, Real.dist_eq] using W.lipschitzOn_curve s hs t ht).continuousOn

/-- Lower semicontinuity of arclength bounds total variation of `W.curve` on `[0, L]` by `L`. -/
theorem eVariationOn_le {L : ℝ} (W : WeakObstructionOfLength L) :
    eVariationOn W.curve (Set.Icc 0 L) ≤ ENNReal.ofReal L := by
  by_contra! hgt
  have hev := eVariationOn.lowerSemicontinuous_aux
    (fun t ht => W.tendsto_approx.tendsto_at ht) hgt
  obtain ⟨n, hn⟩ := hev.exists
  exact not_le_of_gt hn (simplePolygonalArc_eVariationOn_Icc_le (W.approx_len_le n))

/-- `W.curve` has bounded variation on `[0, L]`. -/
theorem boundedVariationOn_curve {L : ℝ} (W : WeakObstructionOfLength L) :
    BoundedVariationOn W.curve (Set.Icc 0 L) :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top W.eVariationOn_le

/-- `W.curveImage` is compact. -/
theorem isCompact_curveImage {L : ℝ} (W : WeakObstructionOfLength L) :
    IsCompact W.curveImage :=
  isCompact_Icc.image_of_continuousOn W.continuousOn_curve

/-- `W.curveImage` is nonempty when `0 ≤ L`. -/
theorem curveImage_nonempty {L : ℝ} (hL : 0 ≤ L) (W : WeakObstructionOfLength L) :
    W.curveImage.Nonempty :=
  (nonempty_Icc.mpr hL).image W.curve

/-- `W.hull` packaged as a `ConvexBody Plane` when `0 ≤ L`. -/
noncomputable def hullBody {L : ℝ} (hL : 0 ≤ L) (W : WeakObstructionOfLength L) :
    ConvexBody Plane :=
  TopologicalSpace.NonemptyCompacts.convexHullBody
    ⟨⟨W.curveImage, W.isCompact_curveImage⟩, W.curveImage_nonempty hL⟩

@[simp]
theorem coe_hullBody {L : ℝ} (hL : 0 ≤ L) (W : WeakObstructionOfLength L) :
    (W.hullBody hL : Set Plane) = W.hull :=
  TopologicalSpace.NonemptyCompacts.coe_convexHullBody _

/-- `W` is *noncovered* by `C` (`def:weak-obstruction`) iff no congruent copy of `C` contains
`W.hull`. -/
def NoncoveredBy {L : ℝ} (C : Set Plane) (W : WeakObstructionOfLength L) : Prop :=
  ¬ IsCoveredBy C W.hull

@[simp]
theorem noncoveredBy_iff {L : ℝ} (C : Set Plane) (W : WeakObstructionOfLength L) :
    W.NoncoveredBy C ↔ ¬ IsCoveredBy C (convexHull ℝ (W.curve '' Set.Icc 0 L)) := Iff.rfl

/-- The convex hulls `(W.approx n).hullBody` converge in the Hausdorff metric to `W.hullBody`. -/
theorem tendsto_approx_hullBody {L : ℝ} (hL : 0 ≤ L) (W : WeakObstructionOfLength L) :
    Tendsto (fun n => (W.approx n).hullBody) atTop (𝓝 (W.hullBody hL)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp W.tendsto_approx (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  let A_n : TopologicalSpace.NonemptyCompacts Plane :=
    ⟨⟨(W.approx n).arcImage, (W.approx n).isCompact_arcImage⟩, (W.approx n).arcImage_nonempty⟩
  let A : TopologicalSpace.NonemptyCompacts Plane :=
    ⟨⟨W.curveImage, W.isCompact_curveImage⟩, W.curveImage_nonempty hL⟩
  have hbody_eq : (W.approx n).hullBody = A_n.convexHullBody := by
    ext x
    rw [(W.approx n).coe_hullBody, TopologicalSpace.NonemptyCompacts.coe_convexHullBody]
    dsimp only [A_n]
    rfl
  have hconv_le : dist (W.approx n).hullBody (W.hullBody hL) ≤ dist A_n A := by
    rw [hbody_eq]
    exact TopologicalSpace.NonemptyCompacts.dist_convexHullBody_le A_n A
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hconv_le
  have himg_eq : (A_n : Set Plane) = (W.approx n).toFun '' Set.Icc 0 L :=
    (simplePolygonalArc_image_Icc_eq (W.approx_len_le n)).symm
  have hhd_le : Metric.hausdorffDist (A_n : Set Plane) (A : Set Plane) ≤ ε / 2 := by
    rw [himg_eq]
    refine Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨W.curve t, ⟨t, ht, rfl⟩, dist_comm (W.curve t) _ ▸ (hN n hn t ht).le⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(W.approx n).toFun t, ⟨t, ht, rfl⟩, (hN n hn t ht).le⟩
  linarith

end WeakObstructionOfLength

namespace WeakObstruction

/-- Approximant length bound `≤ 1` for a `WeakObstruction`. -/
theorem approx_len_le_one (W : WeakObstruction) (n : ℕ) : (W.approx n).len ≤ 1 :=
  W.approx_len_le n

/-- Lower semicontinuity of arclength bounds total variation of `W.curve` on `[0, 1]` by `1`. -/
theorem eVariationOn_le_one (W : WeakObstruction) : eVariationOn W.curve (Set.Icc 0 1) ≤ 1 := by
  simpa only [ENNReal.ofReal_one] using W.eVariationOn_le

/-- `W.hull` packaged as a `ConvexBody Plane`. -/
noncomputable def hullBody (W : WeakObstruction) : ConvexBody Plane :=
  WeakObstructionOfLength.hullBody zero_le_one W

@[simp]
theorem coe_hullBody (W : WeakObstruction) : (W.hullBody : Set Plane) = W.hull :=
  WeakObstructionOfLength.coe_hullBody zero_le_one W

/-- The convex hulls `(W.approx n).hullBody` converge in the Hausdorff metric to `W.hullBody`. -/
theorem tendsto_approx_hullBody (W : WeakObstruction) :
    Tendsto (fun n => (W.approx n).hullBody) atTop (𝓝 W.hullBody) :=
  WeakObstructionOfLength.tendsto_approx_hullBody zero_le_one W

end WeakObstruction

/-- Canonical constant-sequence `WeakObstructionOfLength L` associated to a
`SimplePolygonalArc` of length at most `L`. -/
noncomputable def SimplePolygonalArc.toWeakObstructionOfLength (α : SimplePolygonalArc)
    {L : ℝ} (hlen : α.len ≤ L) : WeakObstructionOfLength L where
  numWitnesses := 0
  curve := α.toFun
  approx := fun _ => α
  approx_len_le := fun _ => hlen
  tendsto_approx := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Filter.Eventually.of_forall fun _ _ _ => by simpa using hε
  witnessIntervals := Fin.elim0
  witnessIntervals_subset := fun j => Fin.elim0 j
  witnessIntervals_isClosed := fun j => Fin.elim0 j
  witnessParams := Fin.elim0
  witnessParams_mem := fun j => Fin.elim0 j

/-- Canonical constant-sequence `WeakObstruction` associated to a `SimplePolygonalArc` of length at
most `1`. -/
noncomputable def SimplePolygonalArc.toWeakObstruction (α : SimplePolygonalArc)
    (hlen : α.len ≤ 1) : WeakObstruction :=
  α.toWeakObstructionOfLength hlen

/-- **Weak-Hull Reduction (`lem:reduction`, general length `L > 0`)**:
If a compact set `C ⊆ ℝ²` fails to cover some simple rectifiable arc of length at most `L`, then
there exists `W : WeakObstructionOfLength L` whose convex hull `W.hullBody hL.le` is the Hausdorff
limit of `(W.approx n).hullBody` and remains noncovered by `C`. -/
theorem weak_hull_reduction_of_length {L : ℝ} (hL : 0 < L) {C : Set Plane} (hC : IsCompact C)
    (hfail : ∃ Γ : Set Plane, IsSimpleArcOfLengthAtMost L Γ ∧ ¬ IsCoveredBy C Γ) :
    ∃ W : WeakObstructionOfLength L,
      eVariationOn W.curve (Set.Icc 0 L) ≤ ENNReal.ofReal L ∧
        Tendsto (fun n => (W.approx n).hullBody) atTop (𝓝 (W.hullBody hL.le)) ∧
        W.NoncoveredBy C := by
  have hnot_poly : ¬ ∀ α : SimplePolygonalArc, α.len ≤ L → IsCoveredBy C α.arcImage := by
    intro hall
    rcases hfail with ⟨Γ, hΓ, huncov⟩
    exact huncov (wetzel_wichiramala_polygonal_reduction hC hL hall Γ hΓ)
  push Not at hnot_poly
  rcases hnot_poly with ⟨α, hlen, huncov⟩
  let W := α.toWeakObstructionOfLength hlen
  refine ⟨W, W.eVariationOn_le, W.tendsto_approx_hullBody hL.le, ?_⟩
  rw [WeakObstructionOfLength.noncoveredBy_iff]
  change ¬ IsCoveredBy C (convexHull ℝ (α.toFun '' Set.Icc 0 L))
  rw [simplePolygonalArc_image_Icc_eq hlen]
  exact fun hcov => huncov (hcov.mono (subset_convexHull ℝ α.arcImage))

/-- **Weak-Hull Reduction (`lem:reduction`)**:
Let `C ⊆ ℝ²` be compact. If `C` fails to cover some planar unit arc, then there exists a
`WeakObstruction` `W` of length at most `1` whose convex hull `W.hullBody` is the Hausdorff limit
of the convex hulls `(W.approx n).hullBody` of simple polygonal arcs of length at most `1` and
remains noncovered by `C`. -/
theorem weak_hull_reduction {C : Set Plane} (hC : IsCompact C)
    (hfail : ∃ Γ : Set Plane, IsUnitArc Γ ∧ ¬ IsCoveredBy C Γ) :
    ∃ W : WeakObstruction,
      eVariationOn W.curve (Set.Icc 0 1) ≤ 1 ∧
        Tendsto (fun n => (W.approx n).hullBody) atTop (𝓝 W.hullBody) ∧
        W.NoncoveredBy C := by
  have hfail' : ∃ Γ : Set Plane, IsSimpleArcOfLengthAtMost 1 Γ ∧ ¬ IsCoveredBy C Γ := by
    rcases hfail with ⟨Γ, hΓ, huncov⟩
    exact ⟨Γ, (isUnitArc_iff Γ).mp hΓ, huncov⟩
  obtain ⟨W, hvar, htend, huncov⟩ := weak_hull_reduction_of_length one_pos hC hfail'
  exact ⟨W, by simpa only [ENNReal.ofReal_one] using hvar, htend, huncov⟩

/-! ### 3. Stabilized finite support-role assignments and `closed_weak_order_selection` -/

/-- Stabilized finite weak support-role assignment $\mathcal{R}$ on $[0, L]$
(`subsec:hull-survey`, `lem:closed-order-selection`), recording prescribed closed witness
intervals $I_j \subseteq [0, L]$, oriented support-line contacts $L_{\theta}$, closed affine
normalization/incidence/escape inequalities $c \le \langle u, \eta(t_j)\rangle$, and weak
parameter-order relations $t_i \le t_j$. -/
structure SupportRoleAssignment (L : ℝ) where
  /-- Number `N` of witness slots. -/
  numWitnesses : ℕ
  /-- Prescribed closed parameter intervals `I_j ⊆ [0, L]`. -/
  intervals : Fin numWitnesses → Set ℝ
  intervals_subset : ∀ j, intervals j ⊆ Set.Icc 0 L
  intervals_isClosed : ∀ j, IsClosed (intervals j)
  /-- Support-line contact requirements `(j, θ)`: `η (t j)` touches `L_θ(conv(η([0, L])))`. -/
  supportRoles : List (Fin numWitnesses × ℝ)
  /-- Closed affine witness inequalities `(j, u, c)`: `c ≤ inner ℝ u (η (t j))`. -/
  affineBounds : List (Fin numWitnesses × Plane × ℝ)
  /-- Weak parameter-order relations `(i, j)`: `t i ≤ t j`. -/
  orderPairs : List (Fin numWitnesses × Fin numWitnesses)

/-- A curve `η : ℝ → Plane` together with witness parameters `t : Fin R.numWitnesses → ℝ`
realizes the stabilized finite weak support-role assignment `R` on `[0, L]`. -/
def RealizesRoleAssignment (L : ℝ) (R : SupportRoleAssignment L)
    (η : ℝ → Plane) (t : Fin R.numWitnesses → ℝ) : Prop :=
  (∀ j, t j ∈ R.intervals j) ∧
    (∀ r ∈ R.supportRoles,
      TouchesSupport (convexHull ℝ (η '' Set.Icc 0 L)) r.2 (η (t r.1))) ∧
    (∀ b ∈ R.affineBounds, b.2.2 ≤ inner ℝ b.2.1 (η (t b.1))) ∧
    (∀ p ∈ R.orderPairs, t p.1 ≤ t p.2)

/-- Unfolding characterization of `RealizesRoleAssignment`. -/
theorem realizesRoleAssignment_iff (L : ℝ) (R : SupportRoleAssignment L)
    (η : ℝ → Plane) (t : Fin R.numWitnesses → ℝ) :
    RealizesRoleAssignment L R η t ↔
      (∀ j, t j ∈ R.intervals j) ∧
        (∀ r ∈ R.supportRoles,
          TouchesSupport (convexHull ℝ (η '' Set.Icc 0 L)) r.2 (η (t r.1))) ∧
        (∀ b ∈ R.affineBounds, b.2.2 ≤ inner ℝ b.2.1 (η (t b.1))) ∧
        (∀ p ∈ R.orderPairs, t p.1 ≤ t p.2) := Iff.rfl

/-- `RealizesRoleAssignment` is closed under uniform curve convergence on `[0, L]` and
coordinatewise parameter convergence. -/
theorem realizesRoleAssignment_of_tendstoUniformlyOn {L : ℝ} (hL : 0 ≤ L)
    (R : SupportRoleAssignment L) {ηseq : ℕ → ℝ → Plane} {η : ℝ → Plane}
    (hcont_n : ∀ n, ContinuousOn (ηseq n) (Set.Icc 0 L))
    (hcont : ContinuousOn η (Set.Icc 0 L))
    (hunif : TendstoUniformlyOn ηseq η atTop (Set.Icc 0 L))
    {tseq : ℕ → Fin R.numWitnesses → ℝ} {t : Fin R.numWitnesses → ℝ}
    (ht_tend : ∀ j, Tendsto (fun n => tseq n j) atTop (𝓝 (t j)))
    (hreal : ∀ n, RealizesRoleAssignment L R (ηseq n) (tseq n)) :
    RealizesRoleAssignment L R η t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun j => (R.intervals_isClosed j).mem_of_tendsto (ht_tend j)
      (Eventually.of_forall fun n => (hreal n).1 j)
  · intro r hr
    exact (touchesSupport_of_tendstoUniformlyOn_Icc hL hcont_n hcont hunif
      (fun n => R.intervals_subset r.1 ((hreal n).1 r.1)) (ht_tend r.1) r.2
      (fun n => (hreal n).2.1 r hr)).2
  · intro b hb
    have hpt := tendsto_eval_of_tendstoUniformlyOn hcont hunif
      (fun n => R.intervals_subset b.1 ((hreal n).1 b.1)) (ht_tend b.1)
    have hinner : Tendsto (fun n => inner ℝ b.2.1 (ηseq n (tseq n b.1))) atTop
        (𝓝 (inner ℝ b.2.1 (η (t b.1)))) :=
      tendsto_const_nhds.inner hpt
    exact ge_of_tendsto hinner (Eventually.of_forall fun n => (hreal n).2.2.1 b hb)
  · exact fun p hp => le_of_tendsto_of_tendsto (ht_tend p.1) (ht_tend p.2)
      (Eventually.of_forall fun n => (hreal n).2.2.2 p hp)

private lemma convexHull_eq_of_tendstoUniformlyOn {L : ℝ} (hL : 0 ≤ L)
    {ηseq : ℕ → ℝ → Plane} {η : ℝ → Plane} {K : Set Plane}
    (hcont_n : ∀ n, ContinuousOn (ηseq n) (Set.Icc 0 L))
    (hcont : ContinuousOn η (Set.Icc 0 L))
    (hunif : TendstoUniformlyOn ηseq η atTop (Set.Icc 0 L))
    (hK_n : ∀ n, convexHull ℝ (ηseq n '' Set.Icc 0 L) = K) :
    convexHull ℝ (η '' Set.Icc 0 L) = K := by
  let B (n : ℕ) : ConvexBody Plane :=
    TopologicalSpace.NonemptyCompacts.convexHullBody
      ⟨⟨ηseq n '' Set.Icc 0 L, isCompact_Icc.image_of_continuousOn (hcont_n n)⟩,
        (nonempty_Icc.mpr hL).image _⟩
  let B_lim : ConvexBody Plane :=
    TopologicalSpace.NonemptyCompacts.convexHullBody
      ⟨⟨η '' Set.Icc 0 L, isCompact_Icc.image_of_continuousOn hcont⟩,
        (nonempty_Icc.mpr hL).image _⟩
  have htend : Tendsto B atTop (𝓝 B_lim) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    let A_n : TopologicalSpace.NonemptyCompacts Plane :=
      ⟨⟨ηseq n '' Set.Icc 0 L, isCompact_Icc.image_of_continuousOn (hcont_n n)⟩,
        (nonempty_Icc.mpr hL).image _⟩
    let A_lim : TopologicalSpace.NonemptyCompacts Plane :=
      ⟨⟨η '' Set.Icc 0 L, isCompact_Icc.image_of_continuousOn hcont⟩,
        (nonempty_Icc.mpr hL).image _⟩
    have hconv_le : dist (B n) B_lim ≤ dist A_n A_lim :=
      TopologicalSpace.NonemptyCompacts.dist_convexHullBody_le A_n A_lim
    rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hconv_le
    have hhd_le : Metric.hausdorffDist (A_n : Set Plane) (A_lim : Set Plane) ≤ ε / 2 := by
      refine Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨η t, ⟨t, ht, rfl⟩, dist_comm (η t) _ ▸ (hN n hn t ht).le⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨ηseq n t, ⟨t, ht, rfl⟩, (hN n hn t ht).le⟩
    linarith
  have hB_eq : ∀ n, B n = B 0 := fun n => by
    ext x
    change x ∈ convexHull ℝ (ηseq n '' Set.Icc 0 L) ↔ x ∈ convexHull ℝ (ηseq 0 '' Set.Icc 0 L)
    rw [hK_n n, hK_n 0]
  have hlim_eq : B_lim = B 0 :=
    tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hB_eq n).symm))
  have hcoe_lim : (B_lim : Set Plane) = convexHull ℝ (η '' Set.Icc 0 L) :=
    TopologicalSpace.NonemptyCompacts.coe_convexHullBody _
  have hcoe_zero : (B 0 : Set Plane) = convexHull ℝ (ηseq 0 '' Set.Icc 0 L) :=
    TopologicalSpace.NonemptyCompacts.coe_convexHullBody _
  rw [← hcoe_lim, hlim_eq, hcoe_zero, hK_n 0]

/-- The stabilized weak obstruction class $\mathcal{A}(K, \mathcal{R})$
(`subsec:hull-survey`, `lem:closed-order-selection`): pairs `(η, t)` where `η : ℝ → Plane` is
a uniform limit on `[0, L]` of congruent unit-speed simple polygonal arcs `f_n ∘ α_n` of length at
most `L` realizing `R` with witness parameters `t_n → t`, `convexHull ℝ (η '' Set.Icc 0 L) = K`,
and `RealizesRoleAssignment L R η t`. -/
def RoleObstructionClass (L : ℝ) (K : Set Plane) (R : SupportRoleAssignment L) :
    Set ((ℝ → Plane) × (Fin R.numWitnesses → ℝ)) :=
  {p |
    (∃ (α : ℕ → SimplePolygonalArc) (f : ℕ → (Plane ≃ᵢ Plane))
        (tseq : ℕ → Fin R.numWitnesses → ℝ),
      (∀ n, (α n).len ≤ L) ∧
      (∀ n, RealizesRoleAssignment L R (fun s => f n ((α n).toFun s)) (tseq n)) ∧
      TendstoUniformlyOn (fun n s => f n ((α n).toFun s)) p.1 atTop (Set.Icc 0 L) ∧
      ∀ j, Tendsto (fun n => tseq n j) atTop (𝓝 (p.2 j))) ∧
    convexHull ℝ (p.1 '' Set.Icc 0 L) = K ∧
    RealizesRoleAssignment L R p.1 p.2}

/-- Unfolding characterization of membership in `RoleObstructionClass`. -/
theorem mem_roleObstructionClass_iff (L : ℝ) (K : Set Plane) (R : SupportRoleAssignment L)
    (p : (ℝ → Plane) × (Fin R.numWitnesses → ℝ)) :
    p ∈ RoleObstructionClass L K R ↔
      (∃ (α : ℕ → SimplePolygonalArc) (f : ℕ → (Plane ≃ᵢ Plane))
          (tseq : ℕ → Fin R.numWitnesses → ℝ),
        (∀ n, (α n).len ≤ L) ∧
        (∀ n, RealizesRoleAssignment L R (fun s => f n ((α n).toFun s)) (tseq n)) ∧
        TendstoUniformlyOn (fun n s => f n ((α n).toFun s)) p.1 atTop (Set.Icc 0 L) ∧
        ∀ j, Tendsto (fun n => tseq n j) atTop (𝓝 (p.2 j))) ∧
      convexHull ℝ (p.1 '' Set.Icc 0 L) = K ∧
      RealizesRoleAssignment L R p.1 p.2 := Iff.rfl

/-- Every curve in `RoleObstructionClass L K R` is `1`-Lipschitz on `[0, L]`. -/
theorem RoleObstructionClass.lipschitzOn {L : ℝ} {K : Set Plane} {R : SupportRoleAssignment L}
    {p : (ℝ → Plane) × (Fin R.numWitnesses → ℝ)} (hp : p ∈ RoleObstructionClass L K R) :
    ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, dist (p.1 s) (p.1 t) ≤ |s - t| := by
  rcases hp with ⟨⟨α, f, _, _, _, hunif, _⟩, _, _⟩
  intro s hs t ht
  refine le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
    (Eventually.of_forall fun n => ?_)
  rw [(f n).dist_eq]
  exact (α n).lipschitz_one s t

/-- Every curve in `RoleObstructionClass L K R` is continuous on `[0, L]`. -/
theorem RoleObstructionClass.continuousOn {L : ℝ} {K : Set Plane} {R : SupportRoleAssignment L}
    {p : (ℝ → Plane) × (Fin R.numWitnesses → ℝ)} (hp : p ∈ RoleObstructionClass L K R) :
    ContinuousOn p.1 (Set.Icc 0 L) :=
  (lipschitzOnWith_iff_dist_le_mul (K := 1).mpr fun s hs t ht => by
    simpa [NNReal.coe_one, one_mul, Real.dist_eq] using
      RoleObstructionClass.lipschitzOn hp s hs t ht).continuousOn

/-- Every curve in `RoleObstructionClass L K R` has total variation on `[0, L]` at most `L`. -/
theorem RoleObstructionClass.eVariationOn_le {L : ℝ} {K : Set Plane} {R : SupportRoleAssignment L}
    {p : (ℝ → Plane) × (Fin R.numWitnesses → ℝ)} (hp : p ∈ RoleObstructionClass L K R) :
    eVariationOn p.1 (Set.Icc 0 L) ≤ ENNReal.ofReal L := by
  rcases hp with ⟨⟨α, f, _, hlen, _, hunif, _⟩, _, _⟩
  by_contra! hgt
  have hev := eVariationOn.lowerSemicontinuous_aux (fun t ht => hunif.tendsto_at ht) hgt
  obtain ⟨n, hn⟩ := hev.exists
  have hvar_n : eVariationOn (fun s => f n ((α n).toFun s)) (Set.Icc 0 L) ≤ ENNReal.ofReal L := by
    have hcomp := (f n).isometry.lipschitzWith.lipschitzOnWith.comp_eVariationOn_le
      (g := (α n).toFun) (s := Set.Icc 0 L) (mapsTo_image _ _)
    have hcomp' : eVariationOn (fun s => f n ((α n).toFun s)) (Set.Icc 0 L) ≤
        eVariationOn (α n).toFun (Set.Icc 0 L) := by
      simpa [NNReal.coe_one, one_mul, Function.comp_def] using hcomp
    exact hcomp'.trans (simplePolygonalArc_eVariationOn_Icc_le (hlen n))
  exact not_le_of_gt hn hvar_n

/-- **Closed Weak-Order Selection (`lem:closed-order-selection`, general length `0 < L`)**:
Let `K ⊆ ℝ²` be compact and `R : SupportRoleAssignment L` (`0 < L`) be a stabilized finite weak
support-role assignment with `(RoleObstructionClass L K R).Nonempty`. Then:
1. Every sequence in `RoleObstructionClass L K R` has a subsequence converging uniformly on
   `[0, L]` and coordinatewise in `Fin R.numWitnesses → ℝ` to a limit in
   `RoleObstructionClass L K R` (sequential compactness and closedness).
2. There exists an arclength-minimizing representative `(η_*, t_*) ∈ RoleObstructionClass L K R`
   satisfying `eVariationOn η_* (Set.Icc 0 L) ≤ eVariationOn p.1 (Set.Icc 0 L)` for all
   `p ∈ RoleObstructionClass L K R`, `eVariationOn η_* (Set.Icc 0 L) ≤ ENNReal.ofReal L`,
   `convexHull ℝ (η_* '' Set.Icc 0 L) = K`, and `RealizesRoleAssignment L R η_* t_*`. -/
theorem closed_weak_order_selection_of_length {L : ℝ} (hL : 0 < L)
    {K : Set Plane} (hK : IsCompact K) (R : SupportRoleAssignment L)
    (hne : (RoleObstructionClass L K R).Nonempty) :
    (∀ seq : ℕ → (ℝ → Plane) × (Fin R.numWitnesses → ℝ),
      (∀ m, seq m ∈ RoleObstructionClass L K R) →
        ∃ (φ : ℕ → ℕ) (p_star : (ℝ → Plane) × (Fin R.numWitnesses → ℝ)),
          StrictMono φ ∧
            TendstoUniformlyOn (fun k => (seq (φ k)).1) p_star.1 atTop (Set.Icc 0 L) ∧
            (∀ j, Tendsto (fun k => (seq (φ k)).2 j) atTop (𝓝 (p_star.2 j))) ∧
            p_star ∈ RoleObstructionClass L K R) ∧
      ∃ p_min ∈ RoleObstructionClass L K R,
        (∀ p ∈ RoleObstructionClass L K R,
          eVariationOn p_min.1 (Set.Icc 0 L) ≤ eVariationOn p.1 (Set.Icc 0 L)) ∧
          eVariationOn p_min.1 (Set.Icc 0 L) ≤ ENNReal.ofReal L ∧
          convexHull ℝ (p_min.1 '' Set.Icc 0 L) = K ∧
          RealizesRoleAssignment L R p_min.1 p_min.2 := by
  have hseq_comp :
      ∀ seq : ℕ → (ℝ → Plane) × (Fin R.numWitnesses → ℝ),
        (∀ m, seq m ∈ RoleObstructionClass L K R) →
          ∃ (φ : ℕ → ℕ) (p_star : (ℝ → Plane) × (Fin R.numWitnesses → ℝ)),
            StrictMono φ ∧
              TendstoUniformlyOn (fun k => (seq (φ k)).1) p_star.1 atTop (Set.Icc 0 L) ∧
              (∀ j, Tendsto (fun k => (seq (φ k)).2 j) atTop (𝓝 (p_star.2 j))) ∧
              p_star ∈ RoleObstructionClass L K R := by
    intro seq hseq
    obtain ⟨R_K, hRK⟩ := hK.isBounded.exists_pos_norm_le
    have hbdd0 : ∀ m, ‖(seq m).1 0‖ ≤ R_K := fun m => by
      have hmem : (seq m).1 0 ∈ K := by
        rw [← (hseq m).2.1]
        exact subset_convexHull ℝ _ ⟨0, ⟨le_rfl, hL.le⟩, rfl⟩
      exact hRK.2 _ hmem
    obtain ⟨φ₁, η_star, hφ₁_mono, hη_lip, hunif₁⟩ :=
      lipschitz_subseq_tendstoUniformlyOn_of_length hL.le hRK.1.le hbdd0
        (fun m => RoleObstructionClass.lipschitzOn (hseq m))
    have hcube : IsCompact (Set.pi Set.univ fun _ : Fin R.numWitnesses => Set.Icc (0 : ℝ) L) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨t_star, _, φ₂, hφ₂_mono, ht_tend₂⟩ :=
      hcube.tendsto_subseq fun k j _ => R.intervals_subset j ((hseq (φ₁ k)).2.2.1 j)
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
    have hunif_φ : TendstoUniformlyOn (fun k => (seq (φ k)).1) η_star atTop (Set.Icc 0 L) :=
      tendstoUniformlyOn_subseq hunif₁ hφ₂_mono
    have ht_tend_φ : ∀ j, Tendsto (fun k => (seq (φ k)).2 j) atTop (𝓝 (t_star j)) :=
      tendsto_pi_nhds.mp ht_tend₂
    have hdiag_ex : ∀ k : ℕ, ∃ (α_k : SimplePolygonalArc) (f_k : Plane ≃ᵢ Plane)
        (t_k : Fin R.numWitnesses → ℝ),
        α_k.len ≤ L ∧
          RealizesRoleAssignment L R (fun s => f_k (α_k.toFun s)) t_k ∧
          (∀ s ∈ Set.Icc (0 : ℝ) L,
            dist (f_k (α_k.toFun s)) ((seq (φ k)).1 s) < 1 / ((k : ℝ) + 1)) ∧
          ∀ j, dist (t_k j) ((seq (φ k)).2 j) < 1 / ((k : ℝ) + 1) := by
      intro k
      rcases (hseq (φ k)).1 with ⟨α_seq, f_seq, t_seq, hlen_s, hreal_s, hunif_s, ht_s⟩
      have hε_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_s (1 / ((k : ℝ) + 1)) hε_pos)
      have hN_all : ∀ j : Fin R.numWitnesses, ∃ Nj : ℕ, ∀ n ≥ Nj,
          dist (t_seq n j) ((seq (φ k)).2 j) < 1 / ((k : ℝ) + 1) := fun j =>
        Metric.tendsto_atTop.mp (ht_s j) (1 / ((k : ℝ) + 1)) hε_pos
      choose Nj hNj using hN_all
      let n_k := max N₀ (Finset.univ.sup Nj)
      refine ⟨α_seq n_k, f_seq n_k, t_seq n_k, hlen_s n_k, hreal_s n_k, ?_, ?_⟩
      · intro s hs
        rw [dist_comm]
        exact hN₀ n_k (le_max_left _ _) s hs
      · intro j
        exact hNj j n_k ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _))
    choose α_d f_d t_d hlen_d hreal_d hdist_c hdist_t using hdiag_ex
    have hunif_diag :
        TendstoUniformlyOn (fun k s => f_d k ((α_d k).toFun s)) η_star atTop (Set.Icc 0 L) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      rw [Filter.eventually_atTop]
      obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_φ (ε / 2) (half_pos hε))
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max K₁ K₂, fun k hk s hs => ?_⟩
      have h1 : dist (η_star s) ((seq (φ k)).1 s) < ε / 2 :=
        hK₁ k ((le_max_left _ _).trans hk) s hs
      have h2 : dist (f_d k ((α_d k).toFun s)) ((seq (φ k)).1 s) < ε / 2 := by
        have hk2 : 2 / ε < (k : ℝ) + 1 :=
          hK₂.trans_le (by exact_mod_cast Nat.le_succ_of_le ((le_max_right _ _).trans hk))
        have hinv : 1 / ((k : ℝ) + 1) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hε] at hk2
          linarith
        exact (hdist_c k s hs).trans hinv
      rw [dist_comm] at h2
      linarith [dist_triangle (η_star s) ((seq (φ k)).1 s) (f_d k ((α_d k).toFun s))]
    have ht_diag : ∀ j, Tendsto (fun k => t_d k j) atTop (𝓝 (t_star j)) := by
      intro j
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (ht_tend_φ j) (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      have h1 : dist ((seq (φ k)).2 j) (t_star j) < ε / 2 := hK₁ k ((le_max_left _ _).trans hk)
      have h2 : dist (t_d k j) ((seq (φ k)).2 j) < ε / 2 := by
        have hk2 : 2 / ε < (k : ℝ) + 1 :=
          hK₂.trans_le (by exact_mod_cast Nat.le_succ_of_le ((le_max_right _ _).trans hk))
        have hinv : 1 / ((k : ℝ) + 1) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hε] at hk2
          linarith
        exact (hdist_t k j).trans hinv
      linarith [dist_triangle (t_d k j) ((seq (φ k)).2 j) (t_star j)]
    have hη_cont : ContinuousOn η_star (Set.Icc 0 L) :=
      (lipschitzOnWith_iff_dist_le_mul (K := 1).mpr fun s _ t _ => by
        simpa [NNReal.coe_one, one_mul, Real.dist_eq] using hη_lip s t).continuousOn
    have hK_star : convexHull ℝ (η_star '' Set.Icc 0 L) = K :=
      convexHull_eq_of_tendstoUniformlyOn hL.le
        (fun k => RoleObstructionClass.continuousOn (hseq (φ k))) hη_cont hunif_φ
        (fun k => (hseq (φ k)).2.1)
    have hreal_star : RealizesRoleAssignment L R η_star t_star :=
      realizesRoleAssignment_of_tendstoUniformlyOn hL.le R
        (fun k => RoleObstructionClass.continuousOn (hseq (φ k))) hη_cont hunif_φ
        ht_tend_φ (fun k => (hseq (φ k)).2.2)
    exact ⟨φ, (η_star, t_star), hφ_mono, hunif_φ, ht_tend_φ,
      ⟨⟨α_d, f_d, t_d, hlen_d, hreal_d, hunif_diag, ht_diag⟩, hK_star, hreal_star⟩⟩
  refine ⟨hseq_comp, ?_⟩
  let lenSet : Set ℝ := (fun p => (eVariationOn p.1 (Set.Icc 0 L)).toReal) ''
    RoleObstructionClass L K R
  have hlen_ne : lenSet.Nonempty := hne.image _
  have hlen_bdd : BddBelow lenSet := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  set μ := sInf lenSet
  have hμ_nonneg : 0 ≤ μ := le_csInf hlen_ne (by rintro _ ⟨p, _, rfl⟩; exact ENNReal.toReal_nonneg)
  have hex_min_seq : ∀ m : ℕ, ∃ p ∈ RoleObstructionClass L K R,
      (eVariationOn p.1 (Set.Icc 0 L)).toReal < μ + 1 / ((m : ℝ) + 1) := fun m => by
    have hlt : μ < μ + 1 / ((m : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨p, hp, rfl⟩, hplt⟩ := exists_lt_of_csInf_lt hlen_ne hlt
    exact ⟨p, hp, hplt⟩
  choose seq hseq_mem hseq_lt using hex_min_seq
  obtain ⟨φ, p_min, hφ_mono, hunif_min, _, hp_min_mem⟩ := hseq_comp seq hseq_mem
  have hvar_min_le_μ : eVariationOn p_min.1 (Set.Icc 0 L) ≤ ENNReal.ofReal μ := by
    by_contra! hgt
    have hp_fin : eVariationOn p_min.1 (Set.Icc 0 L) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (RoleObstructionClass.eVariationOn_le hp_min_mem)
    have hμ_lt_r : μ < (eVariationOn p_min.1 (Set.Icc 0 L)).toReal := by
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hp_fin).mpr hgt
      rwa [ENNReal.toReal_ofReal hμ_nonneg] at h1
    set ε := ((eVariationOn p_min.1 (Set.Icc 0 L)).toReal - μ) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hμ_lt_r)
    have hgt_ε : ENNReal.ofReal (μ + ε) < eVariationOn p_min.1 (Set.Icc 0 L) := by
      rw [← ENNReal.ofReal_toReal hp_fin]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith) |>.mpr (by dsimp [ε]; linarith)
    have hev := eVariationOn.lowerSemicontinuous_aux (fun t ht => hunif_min.tendsto_at ht) hgt_ε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / ε)
    let k := max K₀ K₁
    have hk_var := hK₀ k (le_max_left _ _)
    have hk_fin : eVariationOn (seq (φ k)).1 (Set.Icc 0 L) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (RoleObstructionClass.eVariationOn_le (hseq_mem (φ k)))
    have hk_real : μ + ε < (eVariationOn (seq (φ k)).1 (Set.Icc 0 L)).toReal := by
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hk_fin).mpr hk_var
      rwa [ENNReal.toReal_ofReal (by linarith)] at h1
    have hk_step : 1 / ((φ k : ℝ) + 1) < ε := by
      have hk1 : 1 / ε < (k : ℝ) + 1 :=
        hK₁.trans_le (by exact_mod_cast Nat.le_succ_of_le (le_max_right _ _))
      have hφk : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le k)
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hk1
      nlinarith
    linarith [hseq_lt (φ k)]
  refine ⟨p_min, hp_min_mem, ?_, RoleObstructionClass.eVariationOn_le hp_min_mem,
    hp_min_mem.2.1, hp_min_mem.2.2⟩
  intro p hp
  have hp_fin : eVariationOn p.1 (Set.Icc 0 L) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (RoleObstructionClass.eVariationOn_le hp)
  have hμ_le : μ ≤ (eVariationOn p.1 (Set.Icc 0 L)).toReal :=
    csInf_le hlen_bdd ⟨p, hp, rfl⟩
  calc
    eVariationOn p_min.1 (Set.Icc 0 L) ≤ ENNReal.ofReal μ := hvar_min_le_μ
    _ ≤ ENNReal.ofReal ((eVariationOn p.1 (Set.Icc 0 L)).toReal) := ENNReal.ofReal_le_ofReal hμ_le
    _ = eVariationOn p.1 (Set.Icc 0 L) := ENNReal.ofReal_toReal hp_fin

/-- **Closed Weak-Order Selection (`lem:closed-order-selection`, unit length `L = 1`)**:
Compactness and arclength-minimizing representative existence in $\mathcal{A}(K, \mathcal{R})$
on `[0, 1]`. -/
theorem closed_weak_order_selection {K : Set Plane} (hK : IsCompact K)
    (R : SupportRoleAssignment 1) (hne : (RoleObstructionClass 1 K R).Nonempty) :
    (∀ seq : ℕ → (ℝ → Plane) × (Fin R.numWitnesses → ℝ),
      (∀ m, seq m ∈ RoleObstructionClass 1 K R) →
        ∃ (φ : ℕ → ℕ) (p_star : (ℝ → Plane) × (Fin R.numWitnesses → ℝ)),
          StrictMono φ ∧
            TendstoUniformlyOn (fun k => (seq (φ k)).1) p_star.1 atTop (Set.Icc 0 1) ∧
            (∀ j, Tendsto (fun k => (seq (φ k)).2 j) atTop (𝓝 (p_star.2 j))) ∧
            p_star ∈ RoleObstructionClass 1 K R) ∧
      ∃ p_min ∈ RoleObstructionClass 1 K R,
        (∀ p ∈ RoleObstructionClass 1 K R,
          eVariationOn p_min.1 (Set.Icc 0 1) ≤ eVariationOn p.1 (Set.Icc 0 1)) ∧
          eVariationOn p_min.1 (Set.Icc 0 1) ≤ 1 ∧
          convexHull ℝ (p_min.1 '' Set.Icc 0 1) = K ∧
          RealizesRoleAssignment 1 R p_min.1 p_min.2 := by
  obtain ⟨hcomp, p_min, hp_mem, hmin, hvar1, hK_eq, hreal⟩ :=
    closed_weak_order_selection_of_length one_pos hK R hne
  exact ⟨hcomp, p_min, hp_mem, hmin, by simpa only [ENNReal.ofReal_one] using hvar1, hK_eq, hreal⟩

end Papers.arxiv_2606_14625
