module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Oren Yakir, "Dragon curves
   in Littlewood roots", arXiv:2606.25440, https://arxiv.org/abs/2606.25440. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25440.Defs
public import Papers.arxiv_2606_25440.LocalDragon
public import Papers.arxiv_2606_25440.NoDoubleZeros
public import PaperLib.Topology.Hyperspace.NonemptyChabauty

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Relative Closure, Root Labeling, and Kuratowski–Chabauty Dragon Curve Limits

This module develops the relative-closure geometry of Littlewood root sets in $\mathbb{D}$,
Chabauty–Fell hyperspace carriers in `TopologicalSpace.NonemptyChabautyCloseds ℂ`, almost sure
Hurwitz root labeling on compact subsets of $\mathbb{D}$, and Kuratowski–Chabauty convergence of
magnified extension root sets $\overline{T_{n, \alpha_n}(R_n)} \to \mathcal{D}_\alpha$ for Marcus
Michelen and Oren Yakir, *"Dragon curves in Littlewood roots"* (`arXiv:2606.25440`).

## Main declarations

* `Papers.arxiv_2606_25440.isClosed_preimage_littlewoodSeriesRoots`,
  `Papers.arxiv_2606_25440.closure_iUnion_littlewoodPolyRoots_inter_ball`: relative closedness of
  $\mathcal{Z}_\infty$ in $\mathbb{D}$ and the Hurwitz relative-closure identity
  $\overline{\bigcup_{n \ge 1} \mathcal{Z}_n} \cap \mathbb{D} = \mathcal{Z}_\infty$.
* `Papers.arxiv_2606_25440.isClosed_preimage_extensionRootSet`,
  `Papers.arxiv_2606_25440.closure_extensionRootSet_inter_ball`,
  `Papers.arxiv_2606_25440.not_isClosed_extensionRootSet_all_const_true`,
  `Papers.arxiv_2606_25440.not_isClosed_extensionRootSet_const_true`: relative closedness of
  $R(P_n)$ in $\mathbb{D}$ vs. boundary accumulation on $\partial\mathbb{D}$ in $\mathbb{C}$ for
  every degree $n \in \mathbb{N}$.
* `Papers.arxiv_2606_25440.closedExtensionRootSet`,
  `Papers.arxiv_2606_25440.closedMagnifyExtensionRootSet`: canonical elements of
  `TopologicalSpace.NonemptyChabautyCloseds ℂ`.
* `Papers.arxiv_2606_25440.exists_root_labeling_on_compact_of_no_double_roots`,
  `Papers.arxiv_2606_25440.ae_exists_root_labeling_on_compact`: injective root labelings and unit
  root multiplicities on compact subsets $K \subset \mathbb{D}$.
* `Papers.arxiv_2606_25440.limsup_magnifyMap_extensionRootSet_subset_scaledDragon`,
  `Papers.arxiv_2606_25440.tendsto_magnifyMap_extensionRootSet_chabauty`: Kuratowski upper-limit
  containment $\mathrm{Ls}(T_{n, \alpha_n}(R_n)) \subseteq \mathcal{D}_\alpha$ and Chabauty–Fell
  convergence $\overline{T_{n, \alpha_n}(R_n)} \to \mathcal{D}_\alpha$.

## Source correspondence

- `main.tex` (`arXiv:2606.25440`):
  - Introduction (`main.tex:151–152`): `closure_iUnion_littlewoodPolyRoots_inter_ball`.
  - Eq. `\eqref{eq:def_of_R_n}` (`main.tex:331–334`): `isClosed_preimage_extensionRootSet`,
    `closure_extensionRootSet_inter_ball`, `not_isClosed_extensionRootSet_all_const_true`,
    `closedExtensionRootSet`, `closedMagnifyExtensionRootSet`.
  - Claim `\label{claim:convergence_of_roots_in_compacts}` (`main.tex:630–647`):
    `exists_root_labeling_on_compact_of_no_double_roots`, `ae_exists_root_labeling_on_compact`.
  - Eq. `\eqref{eq:convergence_of_labels_in_fell_topology}` and Claim
    `\label{claim:dragon_contains_limit_superior}` (`main.tex:650–723`):
    `limsup_magnifyMap_extensionRootSet_subset_scaledDragon`,
    `tendsto_magnifyMap_extensionRootSet_chabauty`.

## Formalization Notes

1. In `main.tex:151–152` and `main.tex:331–334`, $\overline{\bigcup_{n \ge 1} \mathcal{Z}_n}$ and
   $R_n = R(F_n)$ denote relative closures inside $\mathbb{D}$: in $\mathbb{C}$, extension roots of
   the all-$+1$ polynomial $P_n$ accumulate at $1 \in \partial\mathbb{D} \setminus R(P_n)$ for
   every $n \in \mathbb{N}$ (`not_isClosed_extensionRootSet_all_const_true`), whereas taking
   closures in $\mathbb{C}$ via `closedExtensionRootSet` and `closedMagnifyExtensionRootSet` adds
   no points in $\mathbb{D}$ (`closure_extensionRootSet_inter_ball`) and preserves Kuratowski
   `seqSetLiminf` and `seqSetLimsup`.
2. In Claim `\label{claim:convergence_of_roots_in_compacts}` (`main.tex:630–640`), matching root
   counts in $K$ requires either $\partial K \cap \mathcal{Z}(F) = \emptyset$ or enumerating roots
   of $F_n$ in a separating relatively compact open neighborhood $U \supseteq K$ with
   $K \cap \mathcal{Z}(F) = U \cap \mathcal{Z}(F)$; both forms are proved in
   `ae_exists_root_labeling_on_compact`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_25440

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Relative Closures in the Unit Disk and Chabauty–Fell Hyperspace Carriers -/

private lemma continuous_littlewoodSeriesEval_uncurry :
    Continuous fun p : (ℕ → Bool) × Metric.ball (0 : ℂ) 1 ↦
      littlewoodSeriesEval p.1 (p.2 : ℂ) := by
  rw [continuous_iff_continuousAt]; intro p₀
  have hp₀ : ‖(p₀.2 : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using p₀.2.2
  obtain ⟨r, hr₀, hr1⟩ := exists_between hp₀
  let V : Set ((ℕ → Bool) × Metric.ball (0 : ℂ) 1) :=
    Set.univ ×ˢ {z : Metric.ball (0 : ℂ) 1 | ‖(z : ℂ)‖ < r}
  have hV_open : IsOpen V :=
    isOpen_univ.prod (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  have hunif : TendstoUniformlyOn
      (fun (m : ℕ) (p : (ℕ → Bool) × Metric.ball (0 : ℂ) 1) ↦ littlewoodPolyEval m p.1 (p.2 : ℂ))
      (fun p : (ℕ → Bool) × Metric.ball (0 : ℂ) 1 ↦ littlewoodSeriesEval p.1 (p.2 : ℂ))
      atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hr_nn : 0 ≤ r := (norm_nonneg _).trans hr₀.le
    have hlim : Tendsto (fun m : ℕ ↦ r ^ (m + 1) * (1 - r)⁻¹) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr1).comp
        (tendsto_add_atTop_nat 1)).mul_const (1 - r)⁻¹
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with m hm p hp
    have hzD : ‖(p.2 : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using p.2.2
    rw [dist_eq_norm]
    refine (norm_littlewoodSeriesEval_sub_poly_le m p.1 hzD).trans_lt
      (lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp.2.le _)
        (inv_anti₀ (sub_pos.mpr hr1) (sub_le_sub_left hp.2.le 1))
        (inv_nonneg.mpr (sub_nonneg.mpr hzD.le)) (pow_nonneg hr_nn _)) hm)
  refine (hunif.continuousOn (Frequently.of_forall fun m ↦ Continuous.continuousOn ?_)).continuousAt
    (hV_open.mem_nhds ⟨trivial, hr₀⟩)
  simp_rw [littlewoodPolyEval_apply]
  exact (Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb)
    continuous_const fun k _ ↦
      (((continuous_of_discreteTopology (f := littlewoodSign)).comp
        ((continuous_apply k).comp continuous_fst)).mul
        ((continuous_subtype_val.comp continuous_snd).pow k))).congr
    fun p ↦ Finset.sum_apply p _ _

private lemma closure_inter_ball_subset_of_isClosed_preimage {S : Set ℂ}
    (hcl : IsClosed (((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' S)) :
    closure S ∩ Metric.ball (0 : ℂ) 1 ⊆ S := by
  rintro z ⟨hzcl, hzD⟩
  let z' : Metric.ball (0 : ℂ) 1 := ⟨z, hzD⟩
  have hmem : z' ∈ closure (((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' S) := by
    rw [_root_.mem_closure_iff]; intro U hU hz'U
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨w, ⟨hwV, hwD⟩, hwS⟩ := _root_.mem_closure_iff.mp hzcl
      (V ∩ Metric.ball (0 : ℂ) 1) (hV.inter Metric.isOpen_ball) ⟨hz'U, hzD⟩
    exact ⟨⟨w, hwD⟩, hwV, hwS⟩
  rwa [hcl.closure_eq] at hmem

private lemma analyticOrderNatAt_series_pos_of_zero {c : ℕ → Bool} {w : ℂ}
    (hwD : w ∈ Metric.ball (0 : ℂ) 1) (hw0 : littlewoodSeriesEval c w = 0) :
    1 ≤ analyticOrderNatAt (littlewoodSeriesEval c) w := by
  have hA := analyticOnNhd_littlewoodSeriesEval c
  have h0D : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have h0ne : littlewoodSeriesEval c 0 ≠ 0 := by rw [littlewoodSeriesEval_zero]; cases c 0 <;> simp
  have htop := hA.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected
    h0D hwD (by simp [(hA 0 h0D).analyticOrderAt_eq_zero.mpr h0ne])
  have hne0 : analyticOrderAt (littlewoodSeriesEval c) w ≠ 0 :=
    mt (hA w hwD).analyticOrderAt_eq_zero.mp (not_not.mpr hw0)
  have hpos : 0 < analyticOrderNatAt (littlewoodSeriesEval c) w := by
    simp [analyticOrderNatAt, ENat.toNat_pos, hne0, htop]
  omega

/-- The Littlewood power-series root set $\mathcal{Z}_\infty$ is relatively closed in the open unit
disk $\mathbb{D}$. -/
theorem isClosed_preimage_littlewoodSeriesRoots :
    IsClosed (((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' littlewoodSeriesRoots) := by
  let Ψ : (ℕ → Bool) × Metric.ball (0 : ℂ) 1 → ℂ :=
    fun p ↦ littlewoodSeriesEval p.1 (p.2 : ℂ)
  have hZ : IsClosed (Ψ ⁻¹' {(0 : ℂ)}) :=
    isClosed_singleton.preimage continuous_littlewoodSeriesEval_uncurry
  have himg : Prod.snd '' (Ψ ⁻¹' {(0 : ℂ)}) =
      ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' littlewoodSeriesRoots := by
    ext z
    simp only [mem_image, mem_preimage, mem_singleton_iff, Prod.exists, exists_eq_right, Ψ]
    exact ⟨fun h ↦ ⟨z.2, h⟩, fun h ↦ h.2⟩
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace _ hZ

/-- Relative-closure identity in the open unit disk (`main.tex:151–152`): the closure of
$\bigcup_{n \ge 1} \mathcal{Z}_n$ inside $\mathbb{D}$ equals $\mathcal{Z}_\infty$. -/
theorem closure_iUnion_littlewoodPolyRoots_inter_ball :
    closure (⋃ n : ℕ, littlewoodPolyRoots (n + 1)) ∩ Metric.ball (0 : ℂ) 1 =
      littlewoodSeriesRoots := by
  refine Subset.antisymm ?_ ?_
  · have hsub : closure (⋃ n : ℕ, littlewoodPolyRoots (n + 1)) ⊆ closure littlewoodSeriesRoots :=
      closure_mono (iUnion_subset fun n ↦ littlewoodPolyRoots_subset_littlewoodSeriesRoots (n + 1))
    exact (inter_subset_inter_left _ hsub).trans
      (closure_inter_ball_subset_of_isClosed_preimage isClosed_preimage_littlewoodSeriesRoots)
  · rintro β ⟨hβD, c, hβ0⟩
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, hβD⟩
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball β hβD
    have hord_pos : 1 ≤ analyticOrderNatAt (littlewoodSeriesEval c) β :=
      analyticOrderNatAt_series_pos_of_zero hβD hβ0
    obtain ⟨r, hev_n, hr0, hr_lt⟩ :=
      ((hurwitz_prefix_root_multiplicity c hβD hβ0).and (Ioo_mem_nhdsGT (lt_min hε hδ))).exists
    obtain ⟨m, hm1, hm_eq⟩ := ((eventually_ge_atTop 1).and hev_n).exists
    let n : ℕ := m - 1
    have hm_succ : m = n + 1 := (Nat.sub_add_cancel hm1).symm
    rw [hm_succ] at hm_eq
    have hex : ∃ w ∈ Metric.ball β r, littlewoodPolyEval (n + 1) c w = 0 := by
      by_contra! hno
      have h0 := TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero hno
      omega
    obtain ⟨w, hwr, hw0⟩ := hex
    have hwD : w ∈ Metric.ball (0 : ℂ) 1 :=
      hball_sub (Metric.ball_subset_ball (hr_lt.le.trans (min_le_right ε δ)) hwr)
    have hw_dist : dist β w < ε := by
      rw [dist_comm]
      exact (Metric.mem_ball.mp hwr).trans (hr_lt.trans_le (min_le_left ε δ))
    exact ⟨w, mem_iUnion.mpr ⟨n, hwD, c, hw0⟩, hw_dist⟩

/-- The extension root set $R(P_n)$ is relatively closed in the open unit disk $\mathbb{D}$. -/
theorem isClosed_preimage_extensionRootSet (n : ℕ) (c : ℕ → Bool) :
    IsClosed (((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' extensionRootSet n c) := by
  let Φ : (ℕ → Bool) × Metric.ball (0 : ℂ) 1 → ℂ :=
    fun p ↦ littlewoodExtensionEval n c p.1 (p.2 : ℂ)
  have hpoly : Continuous (littlewoodPolyEval n c) := by
    rw [littlewoodPolyEval_def]
    fun_prop
  have hΦ : Continuous Φ := by
    dsimp only [Φ]
    simp_rw [littlewoodExtensionEval_apply]
    exact (hpoly.comp (continuous_subtype_val.comp continuous_snd)).add
      (((continuous_subtype_val.comp continuous_snd).pow (n + 1)).mul
        continuous_littlewoodSeriesEval_uncurry)
  have hZ : IsClosed (Φ ⁻¹' {(0 : ℂ)}) := isClosed_singleton.preimage hΦ
  have himg : Prod.snd '' (Φ ⁻¹' {(0 : ℂ)}) =
      ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' extensionRootSet n c := by
    ext z
    simp only [mem_image, mem_preimage, mem_singleton_iff, Prod.exists, exists_eq_right, Φ]
    exact ⟨fun h ↦ ⟨z.2, h⟩, fun h ↦ h.2⟩
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace _ hZ

/-- Taking the closure of $R(P_n)$ in $\mathbb{C}$ adds no new points inside $\mathbb{D}$:
$\overline{R(P_n)} \cap \mathbb{D} = R(P_n)$. -/
theorem closure_extensionRootSet_inter_ball (n : ℕ) (c : ℕ → Bool) :
    closure (extensionRootSet n c) ∩ Metric.ball (0 : ℂ) 1 = extensionRootSet n c :=
  Subset.antisymm
    (closure_inter_ball_subset_of_isClosed_preimage (isClosed_preimage_extensionRootSet n c))
    (subset_inter subset_closure fun _ hz ↦ hz.1)

/-- Every root $\xi \in \mathbb{D}$ of $P_n$ belongs to $R(P_n)$ (witnessed by the periodic
extension of $P_n$). -/
theorem mem_extensionRootSet_of_littlewoodPolyEval_eq_zero {n : ℕ} {c : ℕ → Bool} {ξ : ℂ}
    (hξD : ξ ∈ Metric.ball (0 : ℂ) 1) (hξ0 : littlewoodPolyEval n c ξ = 0) :
    ξ ∈ extensionRootSet n c := by
  have hmem : ξ ∈ littlewoodPolyRoots n := ⟨hξD, c, hξ0⟩
  obtain ⟨_, f, hf⟩ := littlewoodPolyRoots_subset_littlewoodSeriesRoots n hmem
  refine ⟨hξD, f, ?_⟩
  rw [littlewoodExtensionEval_apply, hξ0, hf, mul_zero, add_zero]

/-- For every $n \in \mathbb{N}$ and every sign sequence $c : \mathbb{N} \to \mathrm{Bool}$,
the extension root set $R(P_n)$ in $\mathbb{D}$ is nonempty. -/
theorem extensionRootSet_nonempty (n : ℕ) (c : ℕ → Bool) :
    (extensionRootSet n c).Nonempty := by
  let b : Bool := !(c 0)
  let f : ℕ → Bool := fun _ ↦ b
  let δ : ℝ := 1 / (2 * ((n : ℝ) + 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let r₁ : ℝ := 1 - δ
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < 1 := by dsimp only [r₁]; linarith
  let g : ℝ → ℝ := fun r ↦
    (∑ k ∈ Finset.range (n + 1), ProbabilityTheory.rademacherBoolSign (c k) * r ^ k) +
      r ^ (n + 1) * (ProbabilityTheory.rademacherBoolSign b / (1 - r))
  have hg_cont : ContinuousOn g (Set.Icc 0 r₁) := by
    refine ContinuousOn.add ?_ ((continuous_pow (n + 1)).continuousOn.mul
      (continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
        fun r hr ↦ by linarith [hr.2.trans_lt hr₁_lt]))
    exact (by fun_prop : Continuous fun r : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), ProbabilityTheory.rademacherBoolSign (c k) * r ^ k).continuousOn
  have hg0 : g 0 = ProbabilityTheory.rademacherBoolSign (c 0) := by
    dsimp only [g]; rw [Finset.sum_range_succ']; simp
  have hpoly_le :
      |∑ k ∈ Finset.range (n + 1), ProbabilityTheory.rademacherBoolSign (c k) * r₁ ^ k| ≤
        (n : ℝ) + 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq (by simp))
    rw [abs_mul, ProbabilityTheory.abs_rademacherBoolSign, one_mul,
      abs_of_nonneg (pow_nonneg hr₁_pos.le k)]
    exact pow_le_one₀ hr₁_pos.le hr₁_lt.le
  have htail_ge : (n : ℝ) + 2 ≤ r₁ ^ (n + 1) / (1 - r₁) := by
    have hbern : 1 - ((n : ℝ) + 1) * δ ≤ r₁ ^ (n + 1) := by
      simpa [r₁, sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -δ) (by linarith) (n + 1)
    have hmul : ((n : ℝ) + 1) * δ ≤ 1 / 2 := by
      dsimp only [δ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsub : 1 - r₁ = δ := by dsimp only [r₁]; ring
    rw [hsub, le_div_iff₀ hδ_pos]
    have hhalf : ((n : ℝ) + 2) * δ = 1 / 2 := by dsimp only [δ]; field_simp
    linarith
  have hroot : ∃ r ∈ Set.Icc 0 r₁, g r = 0 := by
    rcases hc0 : c 0 with _ | _
    · have hb : ProbabilityTheory.rademacherBoolSign b = 1 := by simp [b, hc0]
      refine intermediate_value_Icc hr₁_pos.le hg_cont ⟨by simp [hg0, hc0], ?_⟩
      dsimp only [g]; rw [hb, one_div, ← div_eq_mul_inv]
      linarith [neg_abs_le
        (∑ k ∈ Finset.range (n + 1), ProbabilityTheory.rademacherBoolSign (c k) * r₁ ^ k)]
    · have hb : ProbabilityTheory.rademacherBoolSign b = -1 := by simp [b, hc0]
      refine intermediate_value_Icc' hr₁_pos.le hg_cont ⟨?_, by simp [hg0, hc0]⟩
      dsimp only [g]; rw [hb, neg_div, mul_neg, ← div_eq_mul_one_div]
      linarith [le_abs_self
        (∑ k ∈ Finset.range (n + 1), ProbabilityTheory.rademacherBoolSign (c k) * r₁ ^ k)]
  obtain ⟨r, hrIcc, hgr⟩ := hroot
  have hzrD : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hrIcc.1]
    exact hrIcc.2.trans_lt hr₁_lt
  refine ⟨(r : ℂ), hzrD, f, ?_⟩
  have hnorm_lt1 : ‖(r : ℂ)‖ < 1 := by simpa [Metric.mem_ball] using hzrD
  have hf_eval : littlewoodSeriesEval f (r : ℂ) = (littlewoodSign b) * (1 - (r : ℂ))⁻¹ := by
    rw [littlewoodSeriesEval_apply]; simp_rw [f]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt1]
  rw [littlewoodExtensionEval_apply, hf_eval]
  have hcast : littlewoodPolyEval n c (r : ℂ) +
      (r : ℂ) ^ (n + 1) * (littlewoodSign b * (1 - (r : ℂ))⁻¹) = (g r : ℂ) := by
    dsimp only [g]; rw [littlewoodPolyEval_apply]; push_cast; simp_rw [littlewoodSign_def]; ring
  rw [hcast, hgr, Complex.ofReal_zero]

/-- For every degree $n \in \mathbb{N}$ (in particular every $n \ge 1$), the extension root set
$R(P_n)$ of the all-$+1$ polynomial $P_n(z) = \sum_{k=0}^n z^k$ is not closed in $\mathbb{C}$,
because positive real extension roots $(1/2)^{1/(n + m + 2)} \in R(P_n)$ accumulate at
$1 \in \partial\mathbb{D} \setminus R(P_n)$. -/
theorem not_isClosed_extensionRootSet_all_const_true (n : ℕ) :
    ¬ IsClosed (extensionRootSet n (fun _ ↦ true)) := by
  intro hclosed
  let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1))
  have hmem : ∀ m : ℕ, (r (m + (n + 1)) : ℂ) ∈ extensionRootSet n (fun _ ↦ true) := by
    intro m
    let M : ℕ := m + (n + 1)
    have hr_pos : 0 < r M := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt1 : r M < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    have hpow : r M ^ (M + 1) = 1 / 2 := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((1 : ℝ) / ((M : ℝ) + 1))) (M + 1),
        ← Real.rpow_mul (by norm_num)]
      have hmul : (1 : ℝ) / ((M : ℝ) + 1) * ((M + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
      rw [hmul, Real.rpow_one]
    have hzD : (r M : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    have hnorm : ‖(r M : ℂ)‖ < 1 := by simpa [Metric.mem_ball] using hzD
    refine ⟨hzD, fun k ↦ decide (k < m + 1), ?_⟩
    rw [littlewoodExtensionEval_eq_littlewoodSeriesEval n _ _ hnorm]
    have hsplice : spliceSigns n (fun _ ↦ true) (fun k ↦ decide (k < m + 1)) =
        fun k ↦ decide (k ≤ M) := by
      funext k
      change (if k ≤ n then true else decide (k - (n + 1) < m + 1)) = decide (k ≤ M)
      by_cases hkn : k ≤ n
      · simp [hkn, show k ≤ M by omega]
      · simp [hkn, show (k - (n + 1) < m + 1) ↔ (k ≤ M) by omega]
    rw [hsplice, littlewoodSeriesEval_apply,
      ← (summable_littlewoodSeries (fun k ↦ decide (k ≤ M)) hnorm).sum_add_tsum_nat_add (M + 1)]
    have hhead : (∑ k ∈ Finset.range (M + 1),
        littlewoodSign (decide (k ≤ M)) * (r M : ℂ) ^ k) =
        ∑ k ∈ Finset.range (M + 1), (r M : ℂ) ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    have htail : (∑' k : ℕ,
        littlewoodSign (decide (k + (M + 1) ≤ M)) * (r M : ℂ) ^ (k + (M + 1))) =
        -((r M : ℂ) ^ (M + 1) * ∑' k : ℕ, (r M : ℂ) ^ k) := by
      rw [← tsum_mul_left, ← tsum_neg]
      exact tsum_congr fun k ↦ by simp [show ¬ k + (M + 1) ≤ M by omega, pow_add]; ring
    rw [hhead, htail]
    have hne1 : (r M : ℂ) ≠ 1 := fun h1 ↦ by linarith [Complex.ofReal_injective h1]
    rw [geom_sum_eq hne1, tsum_geometric_of_norm_lt_one hnorm]
    have hpowC : (r M : ℂ) ^ (M + 1) = (1 / 2 : ℂ) := by rw [← Complex.ofReal_pow, hpow]; norm_num
    rw [hpowC]
    field_simp [sub_ne_zero.mpr hne1.symm, sub_ne_zero.mpr hne1]
    ring
  have htend_r : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    have hrpow := (ContinuousAt.tendsto (Real.continuousAt_const_rpow (a := (1 / 2 : ℝ))
      (b := 0) (by norm_num))).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [r, Function.comp_def] using hrpow
  have htend_complex : Tendsto (fun m : ℕ ↦ (r (m + (n + 1)) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa [Function.comp_def] using
      ((Complex.continuous_ofReal.tendsto 1).comp htend_r).comp (tendsto_add_atTop_nat (n + 1))
  have h1ball := (hclosed.mem_of_tendsto htend_complex (Eventually.of_forall hmem)).1
  simp [Metric.mem_ball] at h1ball

/-- In $\mathbb{C}$ (as opposed to $\mathbb{D}$), $R(P_0)$ for the all-$+1$ polynomial $P_0(z) = 1$
is not closed because extension roots $(1/2)^{1/(m+2)} \in R(P_0)$ converge to $1 \in \partial
\mathbb{D} \setminus R(P_0)$. -/
theorem not_isClosed_extensionRootSet_const_true :
    ¬ IsClosed (extensionRootSet 0 (fun _ ↦ true)) :=
  not_isClosed_extensionRootSet_all_const_true 0

/-- Closure $\overline{R(P_n)}$ of the extension root set in $\mathbb{C}$, packaged as an element of
the nonempty Chabauty–Fell hyperspace `NonemptyChabautyCloseds ℂ`. -/
noncomputable def closedExtensionRootSet (n : ℕ) (c : ℕ → Bool) :
    TopologicalSpace.NonemptyChabautyCloseds ℂ :=
  TopologicalSpace.NonemptyChabautyCloseds.ofClosed (closure (extensionRootSet n c))
    isClosed_closure (extensionRootSet_nonempty n c).closure

/-- Definitional unfolding of `closedExtensionRootSet`. -/
theorem closedExtensionRootSet_def (n : ℕ) (c : ℕ → Bool) :
    closedExtensionRootSet n c =
      TopologicalSpace.NonemptyChabautyCloseds.ofClosed (closure (extensionRootSet n c))
        isClosed_closure (extensionRootSet_nonempty n c).closure := by
  rfl

@[simp, grind =]
theorem coe_closedExtensionRootSet (n : ℕ) (c : ℕ → Bool) :
    (closedExtensionRootSet n c : Set ℂ) = closure (extensionRootSet n c) := by
  rw [closedExtensionRootSet_def, TopologicalSpace.NonemptyChabautyCloseds.coe_ofClosed]

/-- Magnified extension root set $\overline{T_{n, \xi}(R(P_n))}$ in
`NonemptyChabautyCloseds ℂ`. -/
noncomputable def closedMagnifyExtensionRootSet (n : ℕ) (c : ℕ → Bool) (ξ : ℂ) :
    TopologicalSpace.NonemptyChabautyCloseds ℂ :=
  TopologicalSpace.NonemptyChabautyCloseds.ofClosed
    (closure (magnifyMap n ξ '' extensionRootSet n c))
    isClosed_closure ((extensionRootSet_nonempty n c).image (magnifyMap n ξ)).closure

/-- Definitional unfolding of `closedMagnifyExtensionRootSet`. -/
theorem closedMagnifyExtensionRootSet_def (n : ℕ) (c : ℕ → Bool) (ξ : ℂ) :
    closedMagnifyExtensionRootSet n c ξ =
      TopologicalSpace.NonemptyChabautyCloseds.ofClosed
        (closure (magnifyMap n ξ '' extensionRootSet n c))
        isClosed_closure ((extensionRootSet_nonempty n c).image (magnifyMap n ξ)).closure := by
  rfl

@[simp, grind =]
theorem coe_closedMagnifyExtensionRootSet (n : ℕ) (c : ℕ → Bool) (ξ : ℂ) :
    (closedMagnifyExtensionRootSet n c ξ : Set ℂ) =
      closure (magnifyMap n ξ '' extensionRootSet n c) := by
  rw [closedMagnifyExtensionRootSet_def, TopologicalSpace.NonemptyChabautyCloseds.coe_ofClosed]

/-- Whenever $\xi \neq 0$, `magnifyMap n ξ` is a homeomorphism of $\mathbb{C}$, so
`closedMagnifyExtensionRootSet n c ξ` equals $T_{n, \xi}(\overline{R(P_n)})$. -/
theorem coe_closedMagnifyExtensionRootSet_eq_image {n : ℕ} {c : ℕ → Bool} {ξ : ℂ} (hξ : ξ ≠ 0) :
    (closedMagnifyExtensionRootSet n c ξ : Set ℂ) =
      magnifyMap n ξ '' (closedExtensionRootSet n c : Set ℂ) := by
  rw [coe_closedMagnifyExtensionRootSet, coe_closedExtensionRootSet]
  have hpow : ξ ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hξ
  let e : ℂ ≃ₜ ℂ :=
    { toFun := magnifyMap n ξ
      invFun := fun w ↦ ξ + ξ ^ (n + 1) * w
      left_inv := fun z ↦ by
        simp only [magnifyMap_apply]
        field_simp [hpow]
        ring
      right_inv := fun w ↦ by
        simp only [magnifyMap_apply]
        field_simp [hpow]
        ring
      continuous_toFun := by
        rw [magnifyMap_def]
        exact (continuous_id.sub continuous_const).div_const _
      continuous_invFun := continuous_const.add (continuous_const.mul continuous_id) }
  change closure (e '' extensionRootSet n c) = e '' closure (extensionRootSet n c)
  exact (e.image_closure (extensionRootSet n c)).symm

/-! ### 2. Root Labeling and Unit Multiplicities on Compact Subsets of the Disk -/

private lemma exists_radius_lt_one_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ K ⊆ Metric.ball (0 : ℂ) R := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1 / 2, by norm_num, by norm_num, empty_subset _⟩
  · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hz₀1 : ‖z₀‖ < 1 := by
      have h := hKD hz₀K
      rwa [Metric.mem_ball, dist_zero_right] at h
    refine ⟨(‖z₀‖ + 1) / 2, by positivity, by linarith, fun z hz ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖z‖ ≤ ‖z₀‖ := hz₀max hz
    linarith

/-- Every Littlewood power series has only finitely many zeros on any compact subset
$K \subset \mathbb{D}$. -/
theorem finite_zeros_littlewoodSeriesEval (c : ℕ → Bool) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) :
    {z ∈ K | littlewoodSeriesEval c z = 0}.Finite := by
  have h0ne : littlewoodSeriesEval c 0 ≠ 0 := by
    rw [littlewoodSeriesEval_zero]
    cases c 0 <;> simp
  exact (analyticOnNhd_littlewoodSeriesEval c).finite_setOf_mem_and_eq_zero_of_isCompact
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) h0ne hK hKD

/-- Every Littlewood polynomial has only finitely many zeros on any compact subset
$K \subset \mathbb{C}$. -/
theorem finite_zeros_littlewoodPolyEval (n : ℕ) (c : ℕ → Bool) {K : Set ℂ}
    (hK : IsCompact K) :
    {z ∈ K | littlewoodPolyEval n c z = 0}.Finite := by
  have h0ne : littlewoodPolyEval n c 0 ≠ 0 := by
    rw [littlewoodPolyEval_zero]
    cases c 0 <;> simp
  exact (analyticOnNhd_littlewoodPolyEval n c).finite_setOf_mem_and_eq_zero_of_isCompact
    isPreconnected_univ (mem_univ (0 : ℂ)) h0ne hK (subset_univ K)

private lemma tendstoUniformlyOn_littlewoodPolyEval (c : ℕ → Bool) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n ↦ littlewoodPolyEval n c) (littlewoodSeriesEval c) atTop K := by
  obtain ⟨R, hR0, hR1, hKR⟩ := exists_radius_lt_one_of_isCompact hK hKD
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ R ^ (n + 1) * (1 - R)⁻¹) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ R ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR1).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.mul_const (1 - R)⁻¹
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with n hn z hzK
  have hzR : ‖z‖ < R := by
    have h := hKR hzK
    rwa [Metric.mem_ball, dist_zero_right] at h
  have hz1 : ‖z‖ < 1 := hzR.trans hR1
  rw [dist_eq_norm]
  calc
    ‖littlewoodSeriesEval c z - littlewoodPolyEval n c z‖
      ≤ ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ := norm_littlewoodSeriesEval_sub_poly_le n c hz1
    _ ≤ R ^ (n + 1) * (1 - R)⁻¹ := by
        refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hzR.le _) ?_
          (inv_nonneg.mpr (sub_nonneg.mpr hz1.le)) (pow_nonneg hR0.le _)
        exact inv_anti₀ (sub_pos.mpr hR1) (sub_le_sub_left hzR.le 1)
    _ < ε := hn

private lemma eventually_forall_littlewoodPolyEval_ne_zero_of_isCompact (c : ℕ → Bool)
    {L : Set ℂ} (hL : IsCompact L) (hLD : L ⊆ Metric.ball (0 : ℂ) 1)
    (hne : ∀ z ∈ L, littlewoodSeriesEval c z ≠ 0) :
    ∀ᶠ n in atTop, ∀ z ∈ L, littlewoodPolyEval n c z ≠ 0 := by
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · exact Eventually.of_forall fun _ _ hz ↦ hz.elim
  · have hcont : ContinuousOn (fun z ↦ ‖littlewoodSeriesEval c z‖) L :=
      continuous_norm.comp_continuousOn ((analyticOnNhd_littlewoodSeriesEval c).continuousOn.mono
        hLD)
    obtain ⟨z₀, hz₀L, hz₀min⟩ := hL.exists_isMinOn hLne hcont
    let δ : ℝ := ‖littlewoodSeriesEval c z₀‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (hne z₀ hz₀L)
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_littlewoodPolyEval c hL hLD) (δ / 2) (half_pos hδ_pos)
    filter_upwards [hunif] with n hn z hzL hzero
    have hge : δ ≤ ‖littlewoodSeriesEval c z‖ := hz₀min hzL
    have hlt : ‖littlewoodSeriesEval c z - littlewoodPolyEval n c z‖ < δ / 2 := by
      simpa [dist_eq_norm] using hn z hzL
    rw [hzero, sub_zero] at hlt
    linarith

private lemma analyticOrderNatAt_poly_pos_of_zero {n : ℕ} {c : ℕ → Bool} {w : ℂ}
    (hw0 : littlewoodPolyEval n c w = 0) :
    1 ≤ analyticOrderNatAt (littlewoodPolyEval n c) w := by
  have hA := analyticOnNhd_littlewoodPolyEval n c
  have h0ne : littlewoodPolyEval n c 0 ≠ 0 := by
    rw [littlewoodPolyEval_zero]
    cases c 0 <;> simp
  have htop : analyticOrderAt (littlewoodPolyEval n c) w ≠ ⊤ :=
    hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ (0 : ℂ))
      (mem_univ w) (by simp [(hA 0 (mem_univ 0)).analyticOrderAt_eq_zero.mpr h0ne])
  have hne0 : analyticOrderAt (littlewoodPolyEval n c) w ≠ 0 := by
    rw [ne_eq, (hA w (mem_univ w)).analyticOrderAt_eq_zero]
    exact not_not.mpr hw0
  have hpos : 0 < analyticOrderNatAt (littlewoodPolyEval n c) w := by
    simp [analyticOrderNatAt, ENat.toNat_pos, hne0, htop]
  omega

private lemma eventually_existsUnique_poly_zero_in_ball {c : ℕ → Bool} {z₀ : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hcbD : Metric.closedBall z₀ ρ ⊆ Metric.ball (0 : ℂ) 1)
    (hz₀ : littlewoodSeriesEval c z₀ = 0) (hd : deriv (littlewoodSeriesEval c) z₀ ≠ 0)
    (honly : ∀ z ∈ Metric.closedBall z₀ ρ, littlewoodSeriesEval c z = 0 → z = z₀) :
    (∀ᶠ n in atTop,
      (∃! z, z ∈ Metric.ball z₀ ρ ∧ littlewoodPolyEval n c z = 0) ∧
        ∀ z ∈ Metric.ball z₀ ρ,
          littlewoodPolyEval n c z = 0 → analyticOrderNatAt (littlewoodPolyEval n c) z = 1) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        ∃ z ∈ Metric.ball z₀ (min ρ ε), littlewoodPolyEval n c z = 0 := by
  have hcount : ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∀ᶠ n in atTop,
        (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt (littlewoodPolyEval n c) z) = 1 := by
    intro r hr0 hrρ
    have hsub : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ ρ :=
      Metric.closedBall_subset_closedBall hrρ
    have hcb_r : Metric.closedBall z₀ r ⊆ Metric.ball (0 : ℂ) 1 := hsub.trans hcbD
    have hsph : ∀ z ∈ Metric.sphere z₀ r, littlewoodSeriesEval c z ≠ 0 := fun z hz h0 ↦ by
      have heq : z = z₀ := honly z (hsub (Metric.sphere_subset_closedBall hz)) h0
      rw [heq, Metric.mem_sphere, dist_self] at hz; linarith
    have hev := hurwitz_prefix_order_eq_ball c hcb_r hsph
    have hser_sum :
        (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt (littlewoodSeriesEval c) z) = 1 := by
      have hfin_eq :
          (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt (littlewoodSeriesEval c) z) =
            ∑ z ∈ ({z₀} : Finset ℂ), analyticOrderNatAt (littlewoodSeriesEval c) z := by
        refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) fun z hz ↦ ?_
        · exact Finset.mem_singleton.mpr (honly z (hsub (Metric.ball_subset_closedBall hz.1))
            (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hz.2)))
        · rw [Finset.mem_coe, Finset.mem_singleton] at hz; exact hz ▸ Metric.mem_ball_self hr0
      rw [hfin_eq, Finset.sum_singleton]
      have hA0 :=
        (analyticOnNhd_littlewoodSeriesEval c) z₀ (hcb_r (Metric.mem_closedBall_self hr0.le))
      simp [analyticOrderNatAt, hA0.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz₀ hd]
    exact hev.mono fun n hn ↦ hn.trans hser_sum
  refine ⟨(hcount ρ hρ le_rfl).mono fun n hn ↦ ?_, fun ε hε ↦ ?_⟩
  · have hex : ∃ w ∈ Metric.ball z₀ ρ, littlewoodPolyEval n c w = 0 := by
      by_contra! hno
      have h0 := TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero hno
      omega
    obtain ⟨w, hwB, hw0⟩ := hex
    have huniq : ∀ y, y ∈ Metric.ball z₀ ρ ∧ littlewoodPolyEval n c y = 0 → y = w := by
      rintro y ⟨hyB, hy0⟩
      by_contra hyw
      classical
      have hfin : {z | z ∈ Metric.ball z₀ ρ ∧ littlewoodPolyEval n c z = 0}.Finite :=
        (finite_zeros_littlewoodPolyEval n c (isCompact_closedBall z₀ ρ)).subset
          fun z hz ↦ ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩
      let S : Finset ℂ := hfin.toFinset
      have hsumS :
          (∑ᶠ z ∈ Metric.ball z₀ ρ, analyticOrderNatAt (littlewoodPolyEval n c) z) =
            ∑ z ∈ S, analyticOrderNatAt (littlewoodPolyEval n c) z :=
        finsum_mem_eq_sum_of_subset _
          (fun z hz ↦ hfin.mem_toFinset.mpr
            ⟨hz.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hz.2)⟩)
          (fun z hz ↦ (hfin.mem_toFinset.mp (Finset.mem_coe.mp hz)).1)
      have hpair_sub : ({y, w} : Finset ℂ) ⊆ S := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hfin.mem_toFinset.mpr ⟨hyB, hy0⟩
        · exact Finset.mem_singleton.mp hu' ▸ hfin.mem_toFinset.mpr ⟨hwB, hw0⟩
      have hle := Finset.sum_le_sum_of_subset (f := analyticOrderNatAt (littlewoodPolyEval n c))
        hpair_sub
      rw [Finset.sum_pair hyw, ← hsumS, hn] at hle
      have h1 := analyticOrderNatAt_poly_pos_of_zero hy0
      have h2 := analyticOrderNatAt_poly_pos_of_zero hw0
      omega
    refine ⟨⟨w, ⟨hwB, hw0⟩, huniq⟩, fun z hzB hz0 ↦ ?_⟩
    have hfin_z :
        (∑ᶠ u ∈ Metric.ball z₀ ρ, analyticOrderNatAt (littlewoodPolyEval n c) u) =
          ∑ u ∈ ({z} : Finset ℂ), analyticOrderNatAt (littlewoodPolyEval n c) u :=
      finsum_mem_eq_sum_of_subset _
        (fun u hu ↦ Finset.mem_singleton.mpr ((huniq u ⟨hu.1,
          apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hu.2)⟩).trans
          (huniq z ⟨hzB, hz0⟩).symm))
        (fun u hu ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hu)) ▸ hzB)
    rw [hfin_z, Finset.sum_singleton] at hn
    exact hn
  · refine (hcount (min ρ ε) (lt_min hρ hε) (min_le_left ρ ε)).mono fun n hn ↦ ?_
    by_contra! hno
    have h0 := TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero hno
    omega

private lemma exists_pos_forall_le_of_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) : ∃ ρ > 0, ∀ i ∈ s, ρ ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ρ, hρ, hs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min (f a) ρ, lt_min (hf a (Finset.mem_insert_self a s)) hρ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs i hi')

/-- Deterministic Hurwitz root-labeling and multiplicity-one theorem on compact subsets
$K \subset \mathbb{D}$ whenever `littlewoodSeriesEval c` has no multiple roots in $\mathbb{D}$. -/
theorem exists_root_labeling_on_compact_of_no_double_roots {c : ℕ → Bool}
    (hnd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      littlewoodSeriesEval c z = 0 → deriv (littlewoodSeriesEval c) z ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) ∧
      closure U ⊆ Metric.ball (0 : ℂ) 1 ∧
      K ∩ {z | littlewoodSeriesEval c z = 0} = U ∩ {z | littlewoodSeriesEval c z = 0} ∧
      ∃ (m : ℕ) (α : Fin m → ℂ) (α_n : ℕ → Fin m → ℂ),
        Function.Injective α ∧
        Set.range α = K ∩ {z | littlewoodSeriesEval c z = 0} ∧
        (∀ i : Fin m, analyticOrderNatAt (littlewoodSeriesEval c) (α i) = 1) ∧
        (∀ᶠ n in atTop,
          Function.Injective (α_n n) ∧
            Set.range (α_n n) = U ∩ {z | littlewoodPolyEval n c z = 0} ∧
            ∀ i : Fin m, analyticOrderNatAt (littlewoodPolyEval n c) (α_n n i) = 1) ∧
        ((∀ z ∈ frontier K, littlewoodSeriesEval c z ≠ 0) →
          ∀ᶠ n in atTop, Set.range (α_n n) = K ∩ {z | littlewoodPolyEval n c z = 0}) ∧
        ∀ i : Fin m, Tendsto (fun n ↦ α_n n i) atTop (𝓝 (α i)) := by
  classical
  obtain ⟨R, _, hR1, hKR⟩ := exists_radius_lt_one_of_isCompact hK hKD
  have hZR_fin : {z ∈ Metric.closedBall (0 : ℂ) R | littlewoodSeriesEval c z = 0}.Finite :=
    finite_zeros_littlewoodSeriesEval c (isCompact_closedBall (0 : ℂ) R)
      (Metric.closedBall_subset_ball hR1)
  have hZK_fin : {z ∈ K | littlewoodSeriesEval c z = 0}.Finite :=
    finite_zeros_littlewoodSeriesEval c hK hKD
  let Z_out : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) R | littlewoodSeriesEval c z = 0} \ K
  let U₀ : Set ℂ := Metric.ball (0 : ℂ) R \ Z_out
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball.sdiff hZR_fin.sdiff.isClosed
  obtain ⟨L, hL_comp, hKL_int, hLU₀⟩ :=
    exists_compact_between hK hU₀_open (fun z hz ↦ ⟨hKR hz, fun hmem ↦ hmem.2 hz⟩)
  let U : Set ℂ := interior L
  have hU_open : IsOpen U := isOpen_interior
  have hKU : K ⊆ U := hKL_int
  have hclU_sub_L : closure U ⊆ L := hL_comp.isClosed.closure_subset_iff.mpr interior_subset
  have hclU_comp : IsCompact (closure U) := hL_comp.of_isClosed_subset isClosed_closure hclU_sub_L
  have hclU_sub_U₀ : closure U ⊆ U₀ := hclU_sub_L.trans hLU₀
  have hclU_sub_D : closure U ⊆ Metric.ball (0 : ℂ) 1 :=
    hclU_sub_U₀.trans (sdiff_subset.trans (Metric.ball_subset_ball hR1.le))
  have hclU_zeros :
      closure U ∩ {z | littlewoodSeriesEval c z = 0} =
        K ∩ {z | littlewoodSeriesEval c z = 0} := by
    refine Subset.antisymm (fun z ⟨hzcl, hz0⟩ ↦ ⟨?_, hz0⟩)
      (fun z ⟨hzK, hz0⟩ ↦ ⟨subset_closure (hKU hzK), hz0⟩)
    have hzU₀ : z ∈ U₀ := hclU_sub_U₀ hzcl
    by_contra hzK
    exact hzU₀.2 ⟨⟨Metric.ball_subset_closedBall hzU₀.1, hz0⟩, hzK⟩
  have hU_zeros :
      K ∩ {z | littlewoodSeriesEval c z = 0} = U ∩ {z | littlewoodSeriesEval c z = 0} :=
    Subset.antisymm (fun z ⟨hzK, hz0⟩ ↦ ⟨hKU hzK, hz0⟩)
      (fun z ⟨hzU, hz0⟩ ↦ hclU_zeros ▸ ⟨subset_closure hzU, hz0⟩)
  let S : Finset ℂ := hZK_fin.toFinset
  let m : ℕ := S.card
  let e : Fin m ≃ S := (Finset.equivFin S).symm
  let α : Fin m → ℂ := fun i ↦ (e i : ℂ)
  have hα_inj : Function.Injective α := Subtype.val_injective.comp e.injective
  have hα_mem : ∀ i : Fin m, α i ∈ K ∧ littlewoodSeriesEval c (α i) = 0 := fun i ↦
    hZK_fin.mem_toFinset.mp (e i).2
  have hα_range : Set.range α = K ∩ {z | littlewoodSeriesEval c z = 0} := by
    ext z; simp only [mem_range, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hα_mem i,
      fun hz ↦ ⟨e.symm ⟨z, hZK_fin.mem_toFinset.mpr hz⟩, by simp [α]⟩⟩
  have hα_mult : ∀ i : Fin m, analyticOrderNatAt (littlewoodSeriesEval c) (α i) = 1 := by
    intro i
    have hαD : α i ∈ Metric.ball (0 : ℂ) 1 := hKD (hα_mem i).1
    have hAi := (analyticOnNhd_littlewoodSeriesEval c) (α i) hαD
    have hord1 := hAi.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (hα_mem i).2
      (hnd (α i) hαD (hα_mem i).2)
    simp [analyticOrderNatAt, hord1]
  have hex_rU : ∀ i : Fin m, ∃ r > 0, Metric.closedBall (α i) r ⊆ U := fun i ↦
    Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds (hKU (hα_mem i).1))
  let rU : Fin m → ℝ := fun i ↦ Classical.choose (hex_rU i)
  have hrU_pos : ∀ i : Fin m, 0 < rU i := fun i ↦ (Classical.choose_spec (hex_rU i)).1
  have hrU_sub : ∀ i : Fin m, Metric.closedBall (α i) (rU i) ⊆ U := fun i ↦
    (Classical.choose_spec (hex_rU i)).2
  let rInt : Fin m → ℝ := fun i ↦
    if h : α i ∈ interior K then Classical.choose (Metric.isOpen_iff.mp isOpen_interior (α i) h)
    else 1
  have hrInt_pos : ∀ i : Fin m, 0 < rInt i := fun i ↦ by
    dsimp only [rInt]; split_ifs with h
    · exact (Classical.choose_spec (Metric.isOpen_iff.mp isOpen_interior (α i) h)).1
    · exact one_pos
  have hrInt_sub : ∀ i : Fin m, α i ∈ interior K → Metric.ball (α i) (rInt i) ⊆ interior K := by
    intro i h; dsimp only [rInt]; split_ifs
    exact (Classical.choose_spec (Metric.isOpen_iff.mp isOpen_interior (α i) h)).2
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le⟩ :=
    exists_pos_forall_le_of_finset (Finset.univ : Finset (Fin m))
      (f := fun i ↦ min (rU i) (rInt i)) (fun i _ ↦ lt_min (hrU_pos i) (hrInt_pos i))
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le⟩ :=
    exists_pos_forall_le_of_finset pairs (f := fun p ↦ dist (α p.1) (α p.2) / 3) (fun p hp ↦
      div_pos (dist_pos.mpr (hα_inj.ne (Finset.mem_filter.mp hp).2)) (by norm_num))
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  have hcb_sub_U : ∀ i : Fin m, Metric.closedBall (α i) ρ ⊆ U := fun i ↦
    (Metric.closedBall_subset_closedBall ((min_le_left ρ₁ ρ₂).trans
      ((hρ₁_le i (Finset.mem_univ i)).trans (min_le_left _ _)))).trans (hrU_sub i)
  have hball_sub_int : ∀ i : Fin m, α i ∈ interior K → Metric.ball (α i) ρ ⊆ interior K :=
    fun i hint ↦ (Metric.ball_subset_ball ((min_le_left ρ₁ ρ₂).trans
      ((hρ₁_le i (Finset.mem_univ i)).trans (min_le_right _ _)))).trans (hrInt_sub i hint)
  have hsep : ∀ {i j : Fin m}, i ≠ j → 3 * ρ ≤ dist (α i) (α j) := fun {i j} hij ↦ by
    have hle := (min_le_right ρ₁ ρ₂).trans (hρ₂_le (i, j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
    linarith
  have hdisj : ∀ {i j : Fin m}, i ≠ j →
      Disjoint (Metric.ball (α i) ρ) (Metric.ball (α j) ρ) := fun hij ↦
    Metric.ball_disjoint_ball (by linarith [hsep hij])
  have honly : ∀ (i : Fin m) (z : ℂ), z ∈ Metric.closedBall (α i) ρ →
      littlewoodSeriesEval c z = 0 → z = α i := by
    intro i z hz hz0
    have hz_mem : z ∈ U ∩ {w | littlewoodSeriesEval c w = 0} := ⟨hcb_sub_U i hz, hz0⟩
    rw [← hU_zeros, ← hα_range] at hz_mem
    obtain ⟨j, hj⟩ := hz_mem
    rw [← hj]; refine congr_arg α ?_; by_contra hij
    linarith [hsep hij, hj ▸ Metric.mem_closedBall.mp hz]
  have hloc : ∀ i : Fin m,
      (∀ᶠ n in atTop,
        (∃! z, z ∈ Metric.ball (α i) ρ ∧ littlewoodPolyEval n c z = 0) ∧
          ∀ z ∈ Metric.ball (α i) ρ,
            littlewoodPolyEval n c z = 0 → analyticOrderNatAt (littlewoodPolyEval n c) z = 1) ∧
        ∀ ε > 0, ∀ᶠ n in atTop,
          ∃ z ∈ Metric.ball (α i) (min ρ ε), littlewoodPolyEval n c z = 0 := fun i ↦
    eventually_existsUnique_poly_zero_in_ball hρ_pos
      ((hcb_sub_U i).trans (subset_closure.trans hclU_sub_D)) (hα_mem i).2
      (hnd (α i) (hKD (hα_mem i).1) (hα_mem i).2) (honly i)
  let α_n : ℕ → Fin m → ℂ := fun n i ↦
    if h : ∃ z ∈ Metric.ball (α i) ρ, littlewoodPolyEval n c z = 0 then Classical.choose h else α i
  have hα_n_uniq_all : ∀ᶠ n in atTop, ∀ i : Fin m,
      (α_n n i ∈ Metric.ball (α i) ρ ∧ littlewoodPolyEval n c (α_n n i) = 0 ∧
        analyticOrderNatAt (littlewoodPolyEval n c) (α_n n i) = 1) ∧
        ∀ y, y ∈ Metric.ball (α i) ρ ∧ littlewoodPolyEval n c y = 0 → y = α_n n i := by
    rw [eventually_all]; intro i
    refine (hloc i).1.mono fun n ⟨⟨z, hz, huniq⟩, hmult1⟩ ↦ ?_
    have hex : ∃ w ∈ Metric.ball (α i) ρ, littlewoodPolyEval n c w = 0 := ⟨z, hz.1, hz.2⟩
    have hch : α_n n i ∈ Metric.ball (α i) ρ ∧ littlewoodPolyEval n c (α_n n i) = 0 := by
      dsimp only [α_n]; split_ifs; exact Classical.choose_spec hex
    have heq : α_n n i = z := huniq (α_n n i) hch
    exact ⟨⟨hch.1, hch.2, hmult1 (α_n n i) hch.1 hch.2⟩, fun y hy ↦ (huniq y hy).trans heq.symm⟩
  let L_rem : Set ℂ := closure U \ ⋃ i : Fin m, Metric.ball (α i) ρ
  have hL_rem_no_zero : ∀ z ∈ L_rem, littlewoodSeriesEval c z ≠ 0 := by
    intro z ⟨hzcl, hznot⟩ hz0
    have hzK : z ∈ K ∩ {w | littlewoodSeriesEval c w = 0} := hclU_zeros ▸ ⟨hzcl, hz0⟩
    rw [← hα_range] at hzK; obtain ⟨i, rfl⟩ := hzK
    exact hznot (mem_iUnion.mpr ⟨i, Metric.mem_ball_self hρ_pos⟩)
  have hpoly_rem : ∀ᶠ n in atTop, ∀ z ∈ L_rem, littlewoodPolyEval n c z ≠ 0 :=
    eventually_forall_littlewoodPolyEval_ne_zero_of_isCompact c
      (hclU_comp.diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball))
      (sdiff_subset.trans hclU_sub_D) hL_rem_no_zero
  have h_enum_U : ∀ᶠ n in atTop,
      Function.Injective (α_n n) ∧
        Set.range (α_n n) = U ∩ {z | littlewoodPolyEval n c z = 0} ∧
        ∀ i : Fin m, analyticOrderNatAt (littlewoodPolyEval n c) (α_n n i) = 1 := by
    filter_upwards [hα_n_uniq_all, hpoly_rem] with n hn hrem
    refine ⟨fun i j hij ↦ ?_, Subset.antisymm ?_ ?_, fun i ↦ (hn i).1.2.2⟩
    · by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hn i).1.1 (hij ▸ (hn j).1.1)
    · rintro z ⟨i, rfl⟩
      exact ⟨hcb_sub_U i (Metric.ball_subset_closedBall (hn i).1.1), (hn i).1.2.1⟩
    · rintro z ⟨hzU, hz0⟩
      have hmem_union : z ∈ ⋃ i : Fin m, Metric.ball (α i) ρ :=
        by_contra fun hnu ↦ hrem z ⟨subset_closure hzU, hnu⟩ hz0
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hmem_union
      exact ⟨i, ((hn i).2 z ⟨hzi, hz0⟩).symm⟩
  refine ⟨U, hU_open, hKU, hclU_comp, hclU_sub_D, hU_zeros, m, α, α_n, hα_inj, hα_range,
    hα_mult, h_enum_U, ?_, ?_⟩
  · intro hfront
    have hint_all : ∀ i : Fin m, α i ∈ interior K := fun i ↦
      by_contra fun hni ↦ hfront (α i)
        (by rw [frontier, hK.isClosed.closure_eq]; exact ⟨(hα_mem i).1, hni⟩) (hα_mem i).2
    filter_upwards [h_enum_U, hα_n_uniq_all] with n ⟨_, hrangeU, _⟩ hn
    refine Subset.antisymm ?_ fun z ⟨hzK, hz0⟩ ↦ hrangeU.symm ▸ ⟨hKU hzK, hz0⟩
    rintro z ⟨i, rfl⟩
    exact ⟨interior_subset (hball_sub_int i (hint_all i) (hn i).1.1), (hn i).1.2.1⟩
  · intro i
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hα_n_uniq_all, (hloc i).2 ε hε] with n hn ⟨w, hw_min, hw0⟩
    rw [← (hn i).2 w ⟨Metric.ball_subset_ball (min_le_left ρ ε) hw_min, hw0⟩]
    exact Metric.ball_subset_ball (min_le_right ρ ε) hw_min

/-- Almost surely under `ProbabilityTheory.rademacherMeasure`, for every compact subset
$K \subset \mathbb{D}$ there exists a relatively compact open neighborhood $U \supseteq K$ in
$\mathbb{D}$ with $K \cap \mathcal{Z}(F) = U \cap \mathcal{Z}(F)$ and an injective labeling
$\alpha : \mathrm{Fin}\, m \to \mathbb{C}$ of $K \cap \mathcal{Z}(F)$ (all of multiplicity $1$)
together with eventually injective labelings $\alpha_n : \mathrm{Fin}\, m \to \mathbb{C}$ of
$U \cap \mathcal{Z}(F_n)$ (all of multiplicity $1$, and enumerating $K \cap \mathcal{Z}(F_n)$
whenever $\partial K \cap \mathcal{Z}(F) = \emptyset$) such that $\alpha_n(i) \to \alpha(i)$ for
every $i : \mathrm{Fin}\, m$. -/
theorem ae_exists_root_labeling_on_compact :
    ∀ᵐ c ∂ProbabilityTheory.rademacherMeasure,
      ∀ (K : Set ℂ), IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
        ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) ∧
          closure U ⊆ Metric.ball (0 : ℂ) 1 ∧
          K ∩ {z | littlewoodSeriesEval c z = 0} = U ∩ {z | littlewoodSeriesEval c z = 0} ∧
          ∃ (m : ℕ) (α : Fin m → ℂ) (α_n : ℕ → Fin m → ℂ),
            Function.Injective α ∧
            Set.range α = K ∩ {z | littlewoodSeriesEval c z = 0} ∧
            (∀ i : Fin m, analyticOrderNatAt (littlewoodSeriesEval c) (α i) = 1) ∧
            (∀ᶠ n in atTop,
              Function.Injective (α_n n) ∧
                Set.range (α_n n) = U ∩ {z | littlewoodPolyEval n c z = 0} ∧
                ∀ i : Fin m, analyticOrderNatAt (littlewoodPolyEval n c) (α_n n i) = 1) ∧
            ((∀ z ∈ frontier K, littlewoodSeriesEval c z ≠ 0) →
              ∀ᶠ n in atTop,
                Function.Injective (α_n n) ∧
                  Set.range (α_n n) = K ∩ {z | littlewoodPolyEval n c z = 0}) ∧
            ∀ i : Fin m, Tendsto (fun n ↦ α_n n i) atTop (𝓝 (α i)) := by
  refine ae_no_double_roots.mono fun c hc K hK hKD ↦ ?_
  obtain ⟨U, hUo, hKU, hclU, hclUD, hUz, m, α, α_n, hα_inj, hα_rng, hα_mult, hU_ev, hfr_ev,
    htend⟩ := exists_root_labeling_on_compact_of_no_double_roots
      (fun z hzD hz0 hd0 ↦ hc z hzD ⟨hz0, hd0⟩) hK hKD
  refine ⟨U, hUo, hKU, hclU, hclUD, hUz, m, α, α_n, hα_inj, hα_rng, hα_mult, hU_ev,
    fun hfr ↦ ?_, htend⟩
  exact (hU_ev.and (hfr_ev hfr)).mono fun _ ⟨⟨hinj, _, _⟩, hrK⟩ ↦ ⟨hinj, hrK⟩

/-! ### 3. Kuratowski and Chabauty–Fell Convergence to Scaled Dragon Curves -/

private lemma eventually_eq_of_tendsto_poly_roots {c : ℕ → Bool} {α : ℂ}
    (hαD : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : littlewoodSeriesEval c α = 0)
    (hd : deriv (littlewoodSeriesEval c) α ≠ 0) {α_n α'_n : ℕ → ℂ}
    (h1_zero : ∀ᶠ n in atTop, littlewoodPolyEval n c (α_n n) = 0)
    (h1_tend : Tendsto α_n atTop (𝓝 α))
    (h2_zero : ∀ᶠ n in atTop, littlewoodPolyEval n c (α'_n n) = 0)
    (h2_tend : Tendsto α'_n atTop (𝓝 α)) :
    α_n =ᶠ[atTop] α'_n := by
  classical
  have hα1 : ‖α‖ < 1 := by simpa [Metric.mem_ball] using hαD
  let r₁ : ℝ := (1 - ‖α‖) / 2
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hcb₁ : Metric.closedBall α r₁ ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_add_le (z - α) α; rw [sub_add_cancel] at htri
    dsimp only [r₁] at hz; linarith
  have hZ_fin : ({z ∈ Metric.closedBall α r₁ | littlewoodSeriesEval c z = 0} \ {α}).Finite :=
    (finite_zeros_littlewoodSeriesEval c (isCompact_closedBall α r₁) hcb₁).sdiff
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le⟩ :=
    exists_pos_forall_le_of_finset hZ_fin.toFinset (f := fun z ↦ dist z α / 2)
      (fun z hz ↦ half_pos (dist_pos.mpr (by simpa using (hZ_fin.mem_toFinset.mp hz).2)))
  let ρ : ℝ := min r₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hr₁_pos hρ₂_pos
  have hcb_ρ : Metric.closedBall α ρ ⊆ Metric.ball (0 : ℂ) 1 :=
    (Metric.closedBall_subset_closedBall (min_le_left r₁ ρ₂)).trans hcb₁
  have honly : ∀ z ∈ Metric.closedBall α ρ, littlewoodSeriesEval c z = 0 → z = α := by
    intro z hz hz0; by_contra hne
    have hz_mem : z ∈ hZ_fin.toFinset := hZ_fin.mem_toFinset.mpr
      ⟨⟨Metric.closedBall_subset_closedBall (min_le_left r₁ ρ₂) hz, hz0⟩, by simpa using hne⟩
    linarith [(min_le_right r₁ ρ₂).trans (hρ₂_le z hz_mem), Metric.mem_closedBall.mp hz]
  have huniq := (eventually_existsUnique_poly_zero_in_ball hρ_pos hcb_ρ hα0 hd honly).1
  filter_upwards [huniq, h1_zero, h2_zero,
    h1_tend.eventually (Metric.ball_mem_nhds α hρ_pos),
    h2_tend.eventually (Metric.ball_mem_nhds α hρ_pos)]
    with n ⟨⟨_, _, hw_uniq⟩, _⟩ h1z h2z h1b h2b
  exact (hw_uniq (α_n n) ⟨h1b, h1z⟩).trans (hw_uniq (α'_n n) ⟨h2b, h2z⟩).symm

private lemma exists_dist_pow_bound_of_tendsto_poly_roots {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ) {c : ℕ → Bool}
    (hc : IsKappaGood K κ c) {α : ℂ} (hαK : α ∈ K) (hα0 : littlewoodSeriesEval c α = 0)
    {α_n : ℕ → ℂ} (hα_n_zero : ∀ᶠ n in atTop, littlewoodPolyEval n c (α_n n) = 0)
    (hα_n_tendsto : Tendsto α_n atTop (𝓝 α)) :
    ∃ C₁ > 0, ∀ᶠ n in atTop, ‖α_n n - α‖ ≤ C₁ * ‖α‖ ^ (n + 1) := by
  classical
  have hακ : κ ≤ ‖deriv (littlewoodSeriesEval c) α‖ := hc α hαK hα0
  have hd_ne : deriv (littlewoodSeriesEval c) α ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hακ; linarith
  have hαD : α ∈ Metric.ball (0 : ℂ) 1 := hKD hαK
  have hα1 : ‖α‖ < 1 := by simpa [Metric.mem_ball] using hαD
  obtain ⟨C₀, hC₀_pos, hprefix⟩ := exists_prefix_root_dist_le hK hKD
  have hex := hprefix hκ c hαK hα0 hακ
  let P_pred (n : ℕ) (z : ℂ) : Prop :=
    z ∈ Metric.ball (0 : ℂ) 1 ∧
      littlewoodPolyEval n c z = 0 ∧ ‖z - α‖ ≤ C₀ * κ⁻¹ * ‖α‖ ^ (n + 1)
  let α'_n : ℕ → ℂ := fun n ↦ if h : ∃ z, P_pred n z then Classical.choose h else α
  have hα'_ev : ∀ᶠ n in atTop, P_pred n (α'_n n) :=
    hex.mono fun n ⟨z, hzD, hz0, hzdist⟩ ↦ by
      have hex_n : ∃ w, P_pred n w := ⟨z, hzD, hz0, hzdist⟩
      simpa [α'_n, hex_n] using Classical.choose_spec hex_n
  have hα'_dist : ∀ᶠ n in atTop, ‖α'_n n - α‖ ≤ (C₀ * κ⁻¹) * ‖α‖ ^ (n + 1) :=
    hα'_ev.mono fun _ h ↦ h.2.2
  have hα'_tend : Tendsto α'_n atTop (𝓝 α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun n : ℕ ↦ ‖α‖ ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα1).comp (tendsto_add_atTop_nat 1)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hα'_dist
      (by simpa using hpow.const_mul (C₀ * κ⁻¹))
  have heq : α_n =ᶠ[atTop] α'_n :=
    eventually_eq_of_tendsto_poly_roots hαD hα0 hd_ne hα_n_zero hα_n_tendsto
      (hα'_ev.mono fun _ h ↦ h.2.1) hα'_tend
  refine ⟨C₀ * κ⁻¹, by positivity, ?_⟩
  filter_upwards [heq, hα'_dist] with n hn hdist; rwa [hn]

/-- For any $\kappa$-good Littlewood series `c` on compact $K \subset \mathbb{D}$ ($\kappa > 0$),
any root $\alpha \in K$ of `littlewoodSeriesEval c`, and any sequence $\alpha_n \to \alpha$ with
$F_n(\alpha_n) = 0$ eventually, the Kuratowski upper limit $\mathrm{Ls}(T_{n,\alpha_n}(R_n))$ is
contained in the rescaled dragon curve $\mathcal{D}_\alpha$. -/
theorem limsup_magnifyMap_extensionRootSet_subset_scaledDragon {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ) {c : ℕ → Bool}
    (hc : IsKappaGood K κ c) {α : ℂ} (hαK : α ∈ K)
    (hα0 : littlewoodSeriesEval c α = 0) {α_n : ℕ → ℂ}
    (hα_n_zero : ∀ᶠ n in atTop, littlewoodPolyEval n c (α_n n) = 0)
    (hα_n_tendsto : Tendsto α_n atTop (𝓝 α)) :
    TopologicalSpace.seqSetLimsup (fun n ↦ magnifyMap n (α_n n) '' extensionRootSet n c) ⊆
      (scaledDragonCurve (α := α) c (by simpa [Metric.mem_ball] using hKD hαK) : Set ℂ) := by
  have hαD : ‖α‖ < 1 := by simpa [Metric.mem_ball] using hKD hαK
  rw [TopologicalSpace.seqSetLimsup_subset_iff_forall_isCompact_disjoint
    (scaledDragonCurve c hαD).isCompact.isClosed]
  intro M hM hDisj
  rcases M.eq_empty_or_nonempty with rfl | _
  · exact Eventually.of_forall fun _ ↦ disjoint_empty _
  obtain ⟨η, hη_pos, hη_sep⟩ :=
    Metric.exists_pos_forall_lt_edist hM (scaledDragonCurve c hαD).isCompact.isClosed hDisj.symm
  have hη_dist : ∀ x ∈ M, ∀ y ∈ (scaledDragonCurve c hαD : Set ℂ), (η : ℝ) < dist x y := by
    intro x hx y hy; by_contra! hle
    exact (hη_sep x hx y hy).not_ge
      (by rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hle)
  obtain ⟨B, hMB⟩ := hM.isBounded.subset_ball (0 : ℂ)
  let R_M : ℝ := max B 1
  have hRM_pos : 0 < R_M := lt_max_of_lt_right zero_lt_one
  have hM_norm : ∀ x ∈ M, ‖x‖ < R_M := fun x hx ↦
    (by simpa [Metric.mem_ball, dist_zero_right] using hMB hx : ‖x‖ < B).trans_le (le_max_left B 1)
  obtain ⟨C₁, hC₁_pos, hα_n_rate⟩ :=
    exists_dist_pow_bound_of_tendsto_poly_roots hK hKD hκ hc hαK hα0 hα_n_zero hα_n_tendsto
  obtain ⟨r₀, hr₀_pos, hunif⟩ := tendsto_magnifyMap_extension_root_uniform hK hKD hκ
  have hCase1 := hunif c hc hαK hα0 α_n hα_n_zero ⟨C₁, hC₁_pos, hα_n_rate⟩ (η : ℝ)
    (NNReal.coe_pos.mpr hη_pos)
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := norm_littlewoodSign (c 0)
    rw [← littlewoodSeriesEval_zero, ← h0, hα0, norm_zero] at h1; norm_num at h1
  let q : ℝ := (‖α‖ + 1) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hnorm_tend : Tendsto (fun n ↦ ‖α_n n‖) atTop (𝓝 ‖α‖) := hα_n_tendsto.norm
  have hq_pow : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le (by dsimp only [q]; linarith)).comp
      (tendsto_add_atTop_nat 1)
  filter_upwards [hCase1,
    (Metric.tendsto_nhds.mp hα_n_tendsto) (r₀ / 2) (half_pos hr₀_pos),
    (tendsto_order.mp hnorm_tend).1 0 hα_pos,
    (tendsto_order.mp hnorm_tend).2 q (by dsimp only [q]; linarith),
    (tendsto_order.mp hq_pow).2 ((r₀ / 2) / R_M) (div_pos (half_pos hr₀_pos) hRM_pos)]
    with n hclose hαn_r0 hαn_pos hαn_q hqn_small
  rw [Set.disjoint_left]
  rintro x ⟨β, ⟨_, f, hGβ⟩, rfl⟩ hxM
  by_cases hβ : β ∈ Metric.ball α r₀
  · let y : ℂ := (deriv (littlewoodSeriesEval c) α)⁻¹ * littlewoodSeriesEval (fun k ↦ !(f k)) α
    have hyD : y ∈ (scaledDragonCurve c hαD : Set ℂ) := by
      rw [coe_scaledDragonCurve_eq]; exact ⟨fun k ↦ !(f k), rfl⟩
    have hf_not : littlewoodSeriesEval (fun k ↦ !(f k)) α = -littlewoodSeriesEval f α := by
      rw [littlewoodSeriesEval_apply, littlewoodSeriesEval_apply, ← tsum_neg]
      exact tsum_congr fun k ↦ by simp
    have hlt : dist (magnifyMap n (α_n n) β) y < (η : ℝ) := by
      dsimp only [y]
      rw [dist_eq_norm, hf_not, show magnifyMap n (α_n n) β -
          (deriv (littlewoodSeriesEval c) α)⁻¹ * (-littlewoodSeriesEval f α) =
          magnifyMap n (α_n n) β +
            littlewoodSeriesEval f α / deriv (littlewoodSeriesEval c) α by
        rw [div_eq_mul_inv]; ring]
      exact hclose f β hβ hGβ
    linarith [hη_dist _ hxM y hyD]
  · have hβα : r₀ ≤ ‖β - α‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hβ
    have hαnα : ‖α_n n - α‖ < r₀ / 2 := by simpa [dist_eq_norm] using hαn_r0
    have hβ_αn : r₀ / 2 ≤ ‖β - α_n n‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub β (α_n n) α]
    have hpow_pos : 0 < ‖α_n n‖ ^ (n + 1) := pow_pos hαn_pos (n + 1)
    have hpow_le : ‖α_n n‖ ^ (n + 1) ≤ q ^ (n + 1) :=
      pow_le_pow_left₀ hαn_pos.le hαn_q.le (n + 1)
    have hmul_lt : R_M * ‖α_n n‖ ^ (n + 1) < r₀ / 2 := by
      have h1 : R_M * q ^ (n + 1) < r₀ / 2 := by linarith [(lt_div_iff₀ hRM_pos).mp hqn_small]
      linarith [mul_le_mul_of_nonneg_left hpow_le hRM_pos.le]
    have hmag_gt : R_M < ‖magnifyMap n (α_n n) β‖ := by
      rw [magnifyMap_apply, norm_div, norm_pow, lt_div_iff₀ hpow_pos]
      exact hmul_lt.trans_le hβ_αn
    exact hmag_gt.not_gt (hM_norm _ hxM)

/-- **Chabauty–Fell convergence of magnified extension roots**
(Eq. `\eqref{eq:convergence_of_labels_in_fell_topology}`): for any $\kappa$-good Littlewood series
`c` on compact $K \subset \mathbb{D}$ ($\kappa > 0$), any root $\alpha \in K$ of
`littlewoodSeriesEval c`, and any sequence $\alpha_n \to \alpha$ with $F_n(\alpha_n) = 0$
eventually, `closedMagnifyExtensionRootSet n c (α_n n)` converges in
`TopologicalSpace.NonemptyChabautyCloseds ℂ` to `scaledDragonCurve c _`. -/
theorem tendsto_magnifyMap_extensionRootSet_chabauty {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ Metric.ball (0 : ℂ) 1) {κ : ℝ} (hκ : 0 < κ) {c : ℕ → Bool}
    (hc : IsKappaGood K κ c) {α : ℂ} (hαK : α ∈ K)
    (hα0 : littlewoodSeriesEval c α = 0) {α_n : ℕ → ℂ}
    (hα_n_zero : ∀ᶠ n in atTop, littlewoodPolyEval n c (α_n n) = 0)
    (hα_n_tendsto : Tendsto α_n atTop (𝓝 α)) :
    Tendsto (fun n ↦ closedMagnifyExtensionRootSet n c (α_n n)) atTop
      (𝓝 (TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
        (scaledDragonCurve (α := α) c (by simpa [Metric.mem_ball] using hKD hαK)))) := by
  have hαD : ‖α‖ < 1 := by simpa [Metric.mem_ball] using hKD hαK
  rw [TopologicalSpace.NonemptyChabautyCloseds.tendsto_iff_seqSetLiminf_and_seqSetLimsup]
  simp only [TopologicalSpace.NonemptyChabautyCloseds.coe_ofNonemptyCompacts,
    coe_closedMagnifyExtensionRootSet, TopologicalSpace.seqSetLiminf_closure,
    TopologicalSpace.seqSetLimsup_closure]
  refine ⟨?_, limsup_magnifyMap_extensionRootSet_subset_scaledDragon hK hKD hκ hc hαK hα0
    hα_n_zero hα_n_tendsto⟩
  intro y hy
  rw [coe_scaledDragonCurve_eq] at hy
  obtain ⟨g, rfl⟩ := hy
  let f : ℕ → Bool := fun k ↦ !(g k)
  have hακ : κ ≤ ‖deriv (littlewoodSeriesEval c) α‖ := hc α hαK hα0
  obtain ⟨C₁, hC₁_pos, hα_n_rate⟩ :=
    exists_dist_pow_bound_of_tendsto_poly_roots hK hKD hκ hc hαK hα0 hα_n_zero hα_n_tendsto
  obtain ⟨r₁, _, hex_ext⟩ := exists_unique_extension_root_near hK hKD hκ
  obtain ⟨hcb_D, hev_ext⟩ := hex_ext c hαK hα0 hακ
  obtain ⟨r₂, hr₂_pos, hunif⟩ := tendsto_magnifyMap_extension_root_uniform hK hKD hκ
  let Q (n : ℕ) (β : ℂ) : Prop :=
    β ∈ Metric.ball α r₁ ∧ littlewoodExtensionEval n c f β = 0 ∧
      ‖α - β‖ ≤ (‖α‖ * Real.exp (1 - ‖α‖)) ^ (n + 1)
  classical
  let β_n : ℕ → ℂ := fun n ↦ if h : ∃ β, Q n β then Classical.choose h else α
  have hβ_ev : ∀ᶠ n in atTop, Q n (β_n n) := by
    filter_upwards [hev_ext] with n hn
    obtain ⟨⟨β, ⟨hβr1, hβ0⟩, _⟩, hβdist⟩ := hn f
    have hex : ∃ w, Q n w := ⟨β, hβr1, hβ0, hβdist β hβr1 hβ0⟩
    simpa [β_n, hex] using Classical.choose_spec hex
  have hq_nn : 0 ≤ ‖α‖ * Real.exp (1 - ‖α‖) :=
    mul_nonneg (norm_nonneg α) (Real.exp_pos _).le
  have hq_lt1 : ‖α‖ * Real.exp (1 - ‖α‖) < 1 := by
    have hlt_exp : ‖α‖ < Real.exp (‖α‖ - 1) := by
      linarith [Real.add_one_lt_exp (by linarith : ‖α‖ - 1 ≠ 0)]
    calc
      ‖α‖ * Real.exp (1 - ‖α‖)
        < Real.exp (‖α‖ - 1) * Real.exp (1 - ‖α‖) :=
          mul_lt_mul_of_pos_right hlt_exp (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hβ_tend : Tendsto β_n atTop (𝓝 α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun n : ℕ ↦ (‖α‖ * Real.exp (1 - ‖α‖)) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).comp (tendsto_add_atTop_nat 1)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hβ_ev.mono fun n ⟨_, _, hd⟩ ↦ by rwa [norm_sub_rev]) hpow
  refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
    ⟨fun n ↦ magnifyMap n (α_n n) (β_n n), ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hf_not : littlewoodSeriesEval f α = -littlewoodSeriesEval g α := by
      rw [littlewoodSeriesEval_apply, littlewoodSeriesEval_apply, ← tsum_neg]
      exact tsum_congr fun k ↦ by simp [f]
    filter_upwards [hβ_ev, hβ_tend.eventually (Metric.ball_mem_nhds α hr₂_pos),
      hunif c hc hαK hα0 α_n hα_n_zero ⟨C₁, hC₁_pos, hα_n_rate⟩ ε hε]
      with n ⟨_, hβ0, _⟩ hβr2 hclose
    rw [dist_eq_norm, show magnifyMap n (α_n n) (β_n n) -
        (deriv (littlewoodSeriesEval c) α)⁻¹ * littlewoodSeriesEval g α =
        magnifyMap n (α_n n) (β_n n) +
          littlewoodSeriesEval f α / deriv (littlewoodSeriesEval c) α by
      rw [hf_not, div_eq_mul_inv]; ring]
    exact hclose f (β_n n) hβr2 hβ0
  · filter_upwards [hβ_ev] with n ⟨hβr1, hβ0, _⟩
    exact ⟨β_n n, ⟨hcb_D (Metric.ball_subset_closedBall hβr1), f, hβ0⟩, rfl⟩

end Papers.arxiv_2606_25440
