module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2608_25145.BarycentricPrimal
public import Papers.arxiv_2608_25145.OrdinaryIGW

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Barycentric Weak Optimal Transport Blueprint and Convex-Order Projection

This module formalizes Section 2.2 of `arXiv:2608.25145` (*Barycentric Weak Inner-Product
Gromov–Wasserstein* by Youssef Mroueh), establishing the linear-growth convex-order
characterization, the barycentric weak optimal transport duality blueprint (Theorem 2.4),
uniqueness of the optimal barycentric map under strong convexity, and the Gozlan–Juillet
$W_2^2$ convex-order projection identity, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».convexOrder_iff_linearGrowth`: linear-growth convex-function
  characterization of convex order (`\label{def:convex-order}`).
- `Papers.«arxiv-2608.25145».condMeanMap_memLp_and_convexOrder`,
  `Papers.«arxiv-2608.25145».exists_coupling_condMeanMap_ae_eq`: conditional-Jensen and Strassen
  correspondence between couplings $\pi \in \Pi(\mu, \nu)$ and admissible maps
  $m \in \mathcal{C}_\nu$.
- `Papers.«arxiv-2608.25145».barycentric_wot_blueprint`,
  `Papers.«arxiv-2608.25145».barycentric_wot_unique_map`: Theorem 2.4 (`\label{thm:wot-blueprint}`,
  `\label{eq:wot-blueprint}`), establishing well-posedness of $Q_c u$, primal attainment,
  coupling/map equivalence, quadratic convex potential duality, and map uniqueness under strong
  convexity.
- `Papers.«arxiv-2608.25145».wot_projection_blueprint`: Gozlan–Juillet convex-order $W_2^2$
  projection identity (`\label{eq:wot-projection-blueprint}`).

## Source correspondence

- `main.tex`: Section 2.2 (`\label{def:convex-order}`,
  `\label{thm:wot-blueprint}`, `\label{eq:wot-projection-blueprint}`, lines 854–1034).
- `proofs_appendix_v_4.tex`: Appendix A.2 (`\label{proof:2.4}`,
  lines 176–289).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private helpers for Section 2.2 -/

private lemma convexOn_norm_sq_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
        = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by rw [hab, one_mul]
      _ = _ := by ring
  simpa only [smul_eq_mul] using (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (by linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))])

private lemma memLp_fst_snd_of_coupling_local {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    MemLp (Prod.fst : Eucl dx × Eucl dy → Eucl dx) 2 π ∧
      MemLp (Prod.snd : Eucl dx × Eucl dy → Eucl dy) 2 π :=
  ⟨(hπ.measurePreserving_fst.map_eq.symm ▸ hμ).comp_of_map measurable_fst.aemeasurable,
   (hπ.measurePreserving_snd.map_eq.symm ▸ hν).comp_of_map measurable_snd.aemeasurable⟩

private lemma lpPushforward_prob_memLp {dx dy : ℕ} {μ : Measure (Eucl dx)}
    [IsProbabilityMeasure μ] (m : Lp (Eucl dy) 2 μ) :
    IsProbabilityMeasure (lpPushforward m) ∧
      MemLp (id : Eucl dy → Eucl dy) 2 (lpPushforward m) := by
  rw [lpPushforward_def]
  exact ⟨(Measure.isProbabilityMeasure_map_iff (Lp.aestronglyMeasurable m).aemeasurable).mpr
    inferInstance, (memLp_map_measure_iff aestronglyMeasurable_id
    (Lp.aestronglyMeasurable m).aemeasurable).mpr (Lp.memLp m)⟩

private lemma integrable_of_quad_bound {d : ℕ} {ρ : Measure (Eucl d)} [IsProbabilityMeasure ρ]
    (hρ : MemLp (id : Eucl d → Eucl d) 2 ρ) {u : Eucl d → ℝ}
    (hu_m : AEStronglyMeasurable u ρ) {C : ℝ} (hC : ∀ z, |u z| ≤ C * (1 + ‖z‖ ^ 2)) :
    Integrable u ρ :=
  (((integrable_const (1 : ℝ)).fun_add (hρ.integrable_norm_pow two_ne_zero)).const_mul
    (max C 0)).mono' hu_m (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact (hC z).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))

private lemma lp_norm_sq_eq_integral_local {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 μ) _ _ m, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (m x))

private lemma upperSemicontinuous_sInf_range_local {X Y : Type*} [TopologicalSpace X]
    [Nonempty Y] {F : X → Y → ℝ} (hF : ∀ y, Continuous (fun x ↦ F x y))
    (hbdd : ∀ x, BddBelow (Set.range fun y ↦ F x y)) :
    UpperSemicontinuous (fun x ↦ sInf (Set.range fun y ↦ F x y)) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  have heq : { x : X | sInf (Set.range fun y ↦ F x y) < r } = ⋃ y : Y, { x : X | F x y < r } := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hlt ↦ let ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
      ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ (csInf_le (hbdd x) ⟨y, rfl⟩).trans_lt hy⟩
  change IsOpen { x : X | sInf (Set.range fun y ↦ F x y) < r }
  rw [heq]; exact isOpen_iUnion fun y ↦ isOpen_lt (hF y) continuous_const

/-! ### Section 2.2: Convex Order, Barycentric Weak OT Blueprint, and Gozlan–Juillet Projection -/

/-- Linear-growth convex-function characterization of convex order:
for $\eta, \nu \in \mathcal{P}_1(\mathbb{R}^d)$, $\eta \preceq_{\mathrm{cx}} \nu$ if and only if
$\int u \, d\eta \le \int u \, d\nu$ for every finite convex function $u : \mathbb{R}^d \to
\mathbb{R}$ of at most linear growth $|u(z)| \le C(1 + \lVert z \rVert)$. -/
theorem convexOrder_iff_linearGrowth {d : ℕ} {η ν : Measure (Eucl d)}
    (hη : HasFiniteFirstMoment η) (hν : HasFiniteFirstMoment ν) :
    ConvexOrder η ν ↔
      ∀ u : Eucl d → ℝ, ConvexOn ℝ Set.univ u →
        (∃ C : ℝ, ∀ z : Eucl d, |u z| ≤ C * (1 + ‖z‖)) →
        ∫ z, u z ∂η ≤ ∫ z, u z ∂ν := by
  let _ : IsProbabilityMeasure η := hη.isProbabilityMeasure
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  constructor
  · intro hcx u hu ⟨C, hC⟩
    have hu_cont : Continuous u := continuousOn_univ.mp (hu.continuousOn isOpen_univ)
    have hbd : ∀ z : Eucl d, ‖u z‖ ≤ max C 0 * (1 + ‖z‖) := fun z ↦ by
      rw [Real.norm_eq_abs]
      exact (hC z).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    exact hcx.integral_le hu hu_cont
      ((((integrable_const (1 : ℝ)).fun_add hη.integrable_id.norm).const_mul (max C 0)).mono'
        hu_cont.aestronglyMeasurable (Eventually.of_forall hbd))
      ((((integrable_const (1 : ℝ)).fun_add hν.integrable_id.norm).const_mul (max C 0)).mono'
        hu_cont.aestronglyMeasurable (Eventually.of_forall hbd))
  · intro hall; rw [(strassen_characterization hη hν).1]
    intro K u hu hlip
    refine hall u hu ⟨|u 0| + (K : ℝ), fun z ↦ ?_⟩
    have hd := hlip.dist_le_mul z 0; rw [Real.dist_eq, dist_zero_right] at hd
    have habs : |u z| ≤ |u 0| + (K : ℝ) * ‖z‖ := by linarith [abs_sub_abs_le_abs_sub (u z) (u 0)]
    nlinarith [abs_nonneg (u 0), NNReal.coe_nonneg K, norm_nonneg z]

/-- Conditional Jensen for couplings: for any coupling $\pi \in \Pi(\mu, \nu)$ with
$\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$, the conditional mean map $m_\pi$ is Borel measurable,
lies in $L^2(\mu; \mathbb{R}^{d_y})$ with $\int \lVert m_\pi(x) \rVert^2 \, d\mu(x) \le M_2(\nu)$,
satisfies $(m_\pi)_\# \mu \preceq_{\mathrm{cx}} \nu$, and defines an element of
`admissibleMapSet μ ν`. -/
theorem condMeanMap_memLp_and_convexOrder {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    IsAdmissibleMeanMap μ ν (condMeanMap π) ∧
      (∫ x, ‖condMeanMap π x‖ ^ 2 ∂μ) ≤ secondMoment ν ∧
      ∃ hm : MemLp (condMeanMap π) 2 μ, hm.toLp (condMeanMap π) ∈ admissibleMapSet μ ν := by
  obtain ⟨hadm, m, hm_mem, hm_ae, _⟩ := condMeanMap_mem_admissibleMapSet hν hπ
  obtain ⟨_, hm_lp, hm_cx⟩ := isAdmissibleMeanMap_iff.mp hadm
  obtain ⟨hnorm_eq, hnorm_le⟩ := norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm_mem
  have hint_eq : ∫ x, ‖condMeanMap π x‖ ^ 2 ∂μ = ∫ x, ‖m x‖ ^ 2 ∂μ :=
    integral_congr_ae (hm_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  refine ⟨hadm, by linarith, hm_lp, ?_⟩
  rw [mem_admissibleMapSet_iff, lpPushforward_eq_map_of_ae_eq _ hm_lp.coeFn_toLp]
  exact hm_cx

/-- Strassen gluing for admissible barycentric maps: every $m \in \mathcal{C}_\nu$ is realized
$\mu$-almost everywhere as the conditional mean map `condMeanMap π` of a coupling
$\pi \in \Pi(\mu, \nu)$. -/
theorem exists_coupling_condMeanMap_ae_eq {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {m : Lp (Eucl dy) 2 μ}
    (hm : m ∈ admissibleMapSet μ ν) :
    ∃ π : Measure (Eucl dx × Eucl dy),
      TauCeti.IsCoupling π μ ν ∧ condMeanMap π =ᵐ[μ] (m : Eucl dx → Eucl dy) := by
  obtain ⟨π, hπ, hae, _⟩ := exists_isCoupling_condMeanMap_ae_eq hν hm
  exact ⟨π, hπ, hae⟩

private lemma isContinuousCorrespondence_closedBall {dx dy : ℕ} {ρ : Eucl dx → ℝ}
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ x, 0 < ρ x) :
    IsContinuousCorrespondence (fun x : Eucl dx ↦ Metric.closedBall (0 : Eucl dy) (ρ x)) := by
  refine ⟨fun x ↦ ⟨0, Metric.mem_closedBall_self (hρ_pos x).le⟩,
    fun x ↦ isCompact_closedBall 0 (ρ x), ?_, ?_⟩
  · rw [upperHemicontinuous_iff_forall_isOpen]; intro x U hU hsub
    obtain ⟨δ, hδ_pos, hthick⟩ :=
      (isCompact_closedBall (0 : Eucl dy) (ρ x)).exists_thickening_subset_open hU hsub
    have hlt : ρ x < ρ x + δ := by linarith
    filter_upwards [hρ_cont.continuousAt.tendsto.eventually (gt_mem_nhds hlt)]
      with x' hx' z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine hthick (Metric.mem_thickening_iff.mpr ?_)
    rcases le_or_gt ‖z‖ (ρ x) with hle | hgt
    · exact ⟨z, by rw [Metric.mem_closedBall, dist_zero_right]; exact hle, by simpa using hδ_pos⟩
    · have hz_pos : 0 < ‖z‖ := (hρ_pos x).trans hgt
      refine ⟨(ρ x / ‖z‖) • z, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg (hρ_pos x).le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
      · rw [dist_eq_norm, show z - (ρ x / ‖z‖) • z = ((‖z‖ - ρ x) / ‖z‖) • z by
            rw [sub_div, div_self hz_pos.ne', sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hgt.le) hz_pos.le),
          div_mul_cancel₀ _ hz_pos.ne']
        change ‖z‖ - ρ x < δ; linarith
  · rw [lowerHemicontinuous_iff]; intro x; rw [lowerHemicontinuousAt_iff]
    intro U hU ⟨z, hz_ball, hzU⟩; rw [Metric.mem_closedBall, dist_zero_right] at hz_ball
    obtain ⟨ε, hε_pos, hεU⟩ := Metric.isOpen_iff.mp hU z hzU
    let t : ℝ := max (1 / 2) (1 - ε / (2 * (‖z‖ + 1)))
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_lt : t < 1 := max_lt (by norm_num) (by
      have : 0 < ε / (2 * (‖z‖ + 1)) := by positivity
      linarith)
    have htzU : t • z ∈ U := hεU <| by
      rw [Metric.mem_ball, dist_eq_norm,
        show t • z - z = -((1 - t) • z) by rw [sub_smul, one_smul]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
      have h1mt : 1 - t ≤ ε / (2 * (‖z‖ + 1)) := by
        linarith [le_max_right (1 / 2) (1 - ε / (2 * (‖z‖ + 1)))]
      have hmul : (1 - t) * ‖z‖ ≤ (ε / (2 * (‖z‖ + 1))) * (‖z‖ + 1) :=
        mul_le_mul h1mt (by linarith) (norm_nonneg z) (by positivity)
      have hsimp : (ε / (2 * (‖z‖ + 1))) * (‖z‖ + 1) = ε / 2 := by
        have hne : ‖z‖ + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hstrict : ‖t • z‖ < ρ x := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
      · rw [← hz0, mul_zero]; exact hρ_pos x
      · exact (mul_lt_mul_of_pos_right ht_lt hz_pos).trans_le (by rwa [one_mul])
    filter_upwards [hρ_cont.continuousAt.tendsto.eventually (lt_mem_nhds hstrict)] with x' hx'
    exact ⟨t • z, by rw [Metric.mem_closedBall, dist_zero_right]; exact hx'.le, htzU⟩

private lemma quad_cost_integrable_and_lsc {dx dy : ℕ} {μ : Measure (Eucl dx)}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (g : Eucl dx → Eucl dy → ℝ) (hg_cont : Continuous (Function.uncurry g))
    (K : ℝ) (hK_nn : 0 ≤ K) (hg_lb : ∀ x z, -K * (1 + ‖x‖ ^ 2) ≤ g x z)
    (hg_ub : ∀ x z, g x z ≤ K * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2)) :
    (∀ m : Lp (Eucl dy) 2 μ, Integrable (fun x ↦ g x (m x)) μ) ∧
      LowerSemicontinuous (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, g x (m x) ∂μ) := by
  have hint : ∀ m : Lp (Eucl dy) 2 μ, Integrable (fun x ↦ g x (m x)) μ := fun m ↦
    ((((integrable_const (1 : ℝ)).fun_add (hμ.integrable_norm_pow two_ne_zero)).fun_add
      ((Lp.memLp m).integrable_norm_pow two_ne_zero)).const_mul K).mono'
      (hg_cont.comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable m)))
      (Eventually.of_forall fun x ↦ by
        dsimp only [id_eq]
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by nlinarith [hg_lb x (m x), sq_nonneg ‖m x‖], hg_ub x (m x)⟩)
  refine ⟨hint, lowerSemicontinuous_iff_isClosed_preimage.mpr fun r ↦
    isSeqClosed_iff_isClosed.mp fun u m hu_mem hu_tend ↦ ?_⟩
  obtain ⟨ns, _, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hu_tend).exists_seq_tendsto_ae
  let hshift : Eucl dx → ℝ := fun x ↦ K * (1 + ‖x‖ ^ 2)
  have hh_int : Integrable hshift μ :=
    ((integrable_const (1 : ℝ)).fun_add (hμ.integrable_norm_pow two_ne_zero)).const_mul K
  have hnn : ∀ (k : ℕ) (x : Eucl dx), 0 ≤ g x (u (ns k) x) + hshift x := fun k x ↦ by
    dsimp only [hshift]; linarith [hg_lb x (u (ns k) x)]
  have hnn_m : ∀ x : Eucl dx, 0 ≤ g x (m x) + hshift x := fun x ↦ by
    dsimp only [hshift]; linarith [hg_lb x (m x)]
  have hfatou := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun k x ↦ ENNReal.ofReal (g x (u (ns k) x) + hshift x))
    (fun k ↦ ((hint (u (ns k))).fun_add hh_int).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hlhs : ∫⁻ x, ENNReal.ofReal (g x (m x) + hshift x) ∂μ ≤
      ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (g x (u (ns k) x) + hshift x)) atTop ∂μ := by
    refine lintegral_mono_ae (hae_lim.mono fun x hx ↦ ?_)
    have hcont_x : Continuous (fun z : Eucl dy ↦ ENNReal.ofReal (g x z + hshift x)) :=
      ENNReal.continuous_ofReal.comp
        ((hg_cont.comp (continuous_const.prodMk continuous_id)).add continuous_const)
    have hlim : liminf (fun k ↦ ENNReal.ofReal (g x (u (ns k) x) + hshift x)) atTop =
        ENNReal.ofReal (g x (m x) + hshift x) :=
      ((hcont_x.tendsto (m x)).comp hx).liminf_eq
    exact hlim.symm.le
  have hrhs_le : liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (g x (u (ns k) x) + hshift x) ∂μ) atTop ≤
      ENNReal.ofReal (r + ∫ x, hshift x ∂μ) := by
    refine liminf_le_of_le ⟨0, by simp⟩ fun b hb ↦ ?_
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint (u (ns k))).fun_add hh_int)
      (Eventually.of_forall (hnn k)), integral_add (hint (u (ns k))) hh_int]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [show (∫ x, g x (u (ns k) x) ∂μ) ≤ r from hu_mem (ns k)])
  have hcomb := (hlhs.trans hfatou).trans hrhs_le
  rw [← ofReal_integral_eq_lintegral_ofReal ((hint m).fun_add hh_int) (Eventually.of_forall hnn_m),
    integral_add (hint m) hh_int] at hcomb
  have hsign : 0 ≤ r + ∫ x, hshift x ∂μ := by
    have h0 : 0 ≤ ∫ x, (g x (u (ns 0) x) + hshift x) ∂μ := integral_nonneg (hnn 0)
    rw [integral_add (hint (u (ns 0))) hh_int] at h0
    linarith [show (∫ x, g x (u (ns 0) x) ∂μ) ≤ r from hu_mem (ns 0)]
  change (∫ x, g x (m x) ∂μ) ≤ r
  linarith [(ENNReal.ofReal_le_ofReal_iff hsign).mp hcomb]

private lemma wot_quad_wellposed {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {c : Eucl dx → Eucl dy → ℝ} (hc_cont : Continuous (Function.uncurry c))
    {α C₀ : ℝ} (hα : 0 < α)
    (hc_lb : ∀ x z, α * ‖z‖ ^ 2 - C₀ * (1 + ‖x‖ ^ 2) ≤ c x z)
    (hc_ub : ∀ x z, c x z ≤ C₀ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    {u : Eucl dy → ℝ} (hu : u ∈ quadConvexPotentials dy) :
    (∀ x, BddBelow (Set.range fun z ↦ c x z + u z)) ∧
      Integrable (barycentricQTransform c u) μ ∧ Integrable u ν ∧
      ∃ (K : ℝ), 0 ≤ K ∧ ∀ x z, (α / 2) * ‖z‖ ^ 2 - K * (1 + ‖x‖ ^ 2) ≤ c x z + u z := by
  obtain ⟨hu_cont, hu_conv, Cu, hCu⟩ := mem_quadConvexPotentials_iff.mp hu
  obtain ⟨l, b, hle_aff, _⟩ := hu_conv.exists_affine_le_of_lt (𝕜 := ℝ) (x := (0 : Eucl dy))
    (a := u 0 - 1) (mem_univ 0) (by linarith) isClosed_univ
    (hu_cont.lowerSemicontinuous.lowerSemicontinuousOn Set.univ)
  have hab : ∀ z : Eucl dy, -‖l‖ * ‖z‖ + b ≤ u z := fun z ↦ by
    have h1 : l z + b ≤ u z := by simpa using hle_aff ⟨z, mem_univ z⟩
    have h2 : |l z| ≤ ‖l‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using l.le_opNorm z
    linarith [neg_abs_le (l z)]
  let K : ℝ := max C₀ 0 + |b| + ‖l‖ ^ 2 / (2 * α)
  have hK_nn : 0 ≤ K := by positivity
  have hcoerc : ∀ x z, (α / 2) * ‖z‖ ^ 2 - K * (1 + ‖x‖ ^ 2) ≤ c x z + u z := fun x z ↦ by
    have hquad : -(‖l‖ ^ 2 / (2 * α)) ≤ (α / 2) * ‖z‖ ^ 2 - ‖l‖ * ‖z‖ := by
      have hsq : 0 ≤ (α * ‖z‖ - ‖l‖) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (α * ‖z‖ - ‖l‖) ^ 2 / (2 * α) := div_nonneg hsq (by positivity)
      have hexp : (α * ‖z‖ - ‖l‖) ^ 2 / (2 * α) =
          (α / 2) * ‖z‖ ^ 2 - ‖l‖ * ‖z‖ + ‖l‖ ^ 2 / (2 * α) := by field_simp [hα.ne']; ring
      linarith
    have hc0 : C₀ * (1 + ‖x‖ ^ 2) ≤ max C₀ 0 * (1 + ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)
    have hK_exp : K * (1 + ‖x‖ ^ 2) =
        max C₀ 0 * (1 + ‖x‖ ^ 2) + (|b| + ‖l‖ ^ 2 / (2 * α)) * (1 + ‖x‖ ^ 2) := by
      dsimp only [K]; ring
    have hbx : |b| + ‖l‖ ^ 2 / (2 * α) ≤ (|b| + ‖l‖ ^ 2 / (2 * α)) * (1 + ‖x‖ ^ 2) := by
      have hnn : 0 ≤ |b| + ‖l‖ ^ 2 / (2 * α) := by positivity
      nlinarith [sq_nonneg ‖x‖]
    linarith [hc_lb x z, hab z, neg_abs_le b]
  have hbdd : ∀ x, BddBelow (Set.range fun z ↦ c x z + u z) := fun x ↦
    ⟨-K * (1 + ‖x‖ ^ 2), by rintro _ ⟨z, rfl⟩; nlinarith [hcoerc x z, sq_nonneg ‖z‖]⟩
  have hmeasQ : Measurable (barycentricQTransform c u) := by
    have heq : barycentricQTransform c u = fun x ↦ sInf (Set.range fun z ↦ c x z + u z) :=
      funext (barycentricQTransform_def c u)
    rw [heq]
    exact (upperSemicontinuous_sInf_range_local
      (fun z ↦ (hc_cont.comp (continuous_id.prodMk continuous_const)).add continuous_const)
      hbdd).measurable
  have hQ_int : Integrable (barycentricQTransform c u) μ :=
    integrable_of_quad_bound hμ hmeasQ.aestronglyMeasurable (C := K + max C₀ 0 + |u 0|) fun x ↦ by
      rw [abs_le]
      have hlow : -K * (1 + ‖x‖ ^ 2) ≤ barycentricQTransform c u x := by
        rw [barycentricQTransform_def]; refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨z, rfl⟩; nlinarith [hcoerc x z, sq_nonneg ‖z‖]
      have hhigh : barycentricQTransform c u x ≤ c x 0 + u 0 := by
        rw [barycentricQTransform_def]; exact csInf_le (hbdd x) ⟨0, rfl⟩
      have h0 : c x 0 ≤ max C₀ 0 * (1 + ‖x‖ ^ 2) := by
        have h := hc_ub x 0; simp only [norm_zero, zero_pow two_ne_zero, add_zero] at h
        nlinarith [le_max_left C₀ 0, sq_nonneg ‖x‖]
      have hx1 : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      have hC0_nn : 0 ≤ max C₀ 0 := le_max_right C₀ 0
      exact ⟨by nlinarith [abs_nonneg (u 0)], by nlinarith [le_abs_self (u 0), abs_nonneg (u 0)]⟩
  exact ⟨hbdd, hQ_int, integrable_of_quad_bound hν hu_cont.aestronglyMeasurable hCu, K, hK_nn,
    hcoerc⟩

private lemma slater_1d_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F G : E → ℝ} (hF : ConvexOn ℝ Set.univ F) (hG : ConvexOn ℝ Set.univ G)
    (hG0 : G 0 < 0) (hfeas : ∀ m, G m ≤ 0 → 0 ≤ F m) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ m, 0 ≤ F m + τ * G m := by
  let T : Set (ℝ × ℝ) := { p | ∃ m : E, F m < p.1 ∧ G m < p.2 }
  have hT_open : IsOpen T := by
    rw [show T = ⋃ m : E, Set.Ioi (F m) ×ˢ Set.Ioi (G m) by ext ⟨p1, p2⟩; simp [T]]
    exact isOpen_iUnion fun m ↦ isOpen_Ioi.prod isOpen_Ioi
  have hstrict_comb : ∀ {x₁ x₂ y₁ y₂ a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      x₁ < y₁ → x₂ < y₂ → a * x₁ + b * x₂ < a * y₁ + b * y₂ := by
    intro x₁ x₂ y₁ y₂ a b ha hb hab h1 h2
    rcases ha.eq_or_lt with rfl | hap
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · rcases hb.eq_or_lt with rfl | hbp
      · have ha1 : a = 1 := by linarith
        subst ha1; linarith
      · linarith [mul_lt_mul_of_pos_left h1 hap, mul_lt_mul_of_pos_left h2 hbp]
  have hT_conv : Convex ℝ T := by
    rintro ⟨p1, p2⟩ ⟨m₁, hF1, hG1⟩ ⟨q1, q2⟩ ⟨m₂, hF2, hG2⟩ a b ha hb hab
    refine ⟨a • m₁ + b • m₂, ?_, ?_⟩
    · have h1 := hF.2 (mem_univ m₁) (mem_univ m₂) ha hb hab
      simp only [smul_eq_mul] at h1 ⊢
      exact h1.trans_lt (hstrict_comb ha hb hab hF1 hF2)
    · have h2 := hG.2 (mem_univ m₁) (mem_univ m₂) ha hb hab
      simp only [smul_eq_mul] at h2 ⊢
      exact h2.trans_lt (hstrict_comb ha hb hab hG1 hG2)
  have h0_nmem : ((0 : ℝ), (0 : ℝ)) ∉ T := fun ⟨m, hFm, hGm⟩ ↦ by linarith [hfeas m hGm.le]
  obtain ⟨ℓ, hℓ_sep⟩ := geometric_hahn_banach_point_open hT_conv hT_open h0_nmem
  let a0 : ℝ := ℓ (1, 0); let b0 : ℝ := ℓ (0, 1)
  have hℓ_zero : ℓ (0, 0) = 0 := map_zero ℓ
  have hℓ_eval : ∀ p : ℝ × ℝ, ℓ p = a0 * p.1 + b0 * p.2 := fun ⟨x, y⟩ ↦ by
    have hd : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hℓ_pos : ∀ (m : E) (ε : ℝ), 0 < ε → 0 < a0 * (F m + ε) + b0 * (G m + ε) :=
    fun m ε hε ↦ by
      have h := hℓ_sep (F m + ε, G m + ε) ⟨m, by dsimp; linarith, by dsimp; linarith⟩
      rw [hℓ_zero, hℓ_eval] at h; exact h
  have ha0_nn : 0 ≤ a0 := by
    by_contra hneg; push Not at hneg
    set c1 : ℝ := (|b0 * (G 0 + 1)| + |a0 * F 0| + 1) / (-a0)
    set t : ℝ := max 1 c1
    have ht_ge : 1 ≤ t := le_max_left 1 c1
    have hsep := hℓ_sep (F 0 + t, G 0 + 1) ⟨0, by dsimp; linarith, by dsimp; linarith⟩
    rw [hℓ_zero, hℓ_eval] at hsep; dsimp only at hsep
    have hmul := mul_le_mul_of_nonneg_left (le_max_right 1 c1 : c1 ≤ t) (neg_pos.mpr hneg).le
    rw [mul_div_cancel₀ _ (neg_pos.mpr hneg).ne'] at hmul
    linarith [le_abs_self (a0 * F 0), le_abs_self (b0 * (G 0 + 1))]
  have hb0_nn : 0 ≤ b0 := by
    by_contra hneg; push Not at hneg
    set c2 : ℝ := (|a0 * (F 0 + 1)| + |b0 * G 0| + 1) / (-b0)
    set t : ℝ := max 1 c2
    have ht_ge : 1 ≤ t := le_max_left 1 c2
    have hsep := hℓ_sep (F 0 + 1, G 0 + t) ⟨0, by dsimp; linarith, by dsimp; linarith⟩
    rw [hℓ_zero, hℓ_eval] at hsep; dsimp only at hsep
    have hmul := mul_le_mul_of_nonneg_left (le_max_right 1 c2 : c2 ≤ t) (neg_pos.mpr hneg).le
    rw [mul_div_cancel₀ _ (neg_pos.mpr hneg).ne'] at hmul
    linarith [le_abs_self (b0 * G 0), le_abs_self (a0 * (F 0 + 1))]
  have hcomb_nn : ∀ m : E, 0 ≤ a0 * F m + b0 * G m := fun m ↦ by
    by_contra hneg; push Not at hneg
    let ε : ℝ := -(a0 * F m + b0 * G m) / (2 * (a0 + b0 + 1))
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
    have h := hℓ_pos m ε hε_pos
    have hle : (a0 + b0) * ε ≤ -(a0 * F m + b0 * G m) / 2 := by
      dsimp only [ε]
      have hden : 0 < 2 * (a0 + b0 + 1) := by positivity
      calc (a0 + b0) * (-(a0 * F m + b0 * G m) / (2 * (a0 + b0 + 1)))
          = ((a0 + b0) * (-(a0 * F m + b0 * G m))) / (2 * (a0 + b0 + 1)) := by ring
        _ ≤ ((a0 + b0 + 1) * (-(a0 * F m + b0 * G m))) / (2 * (a0 + b0 + 1)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hden.le
        _ = -(a0 * F m + b0 * G m) / 2 := by
            have hne : a0 + b0 + 1 ≠ 0 := by positivity
            field_simp [hne]
    linarith
  have ha0_pos : 0 < a0 := by
    rcases ha0_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hbp : 0 < b0 := hb0_nn.lt_of_ne' fun hb0 ↦ by
        have h := hℓ_pos 0 1 one_pos; rw [← h0, hb0] at h; linarith
      have h0' := hcomb_nn 0; rw [← h0, zero_mul, zero_add] at h0'; nlinarith
    · exact hpos
  refine ⟨b0 / a0, div_nonneg hb0_nn ha0_pos.le, fun m ↦ ?_⟩
  have h := div_nonneg (hcomb_nn m) ha0_pos.le
  have hdiv : (a0 * F m + b0 * G m) / a0 = F m + (b0 / a0) * G m := by field_simp [ha0_pos.ne']
  linarith

private lemma exists_lp_selector_eq_Q {dx dy : ℕ} {μ : Measure (Eucl dx)} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) {c : Eucl dx → Eucl dy → ℝ}
    (hc_cont : Continuous (Function.uncurry c)) {α C₀ Ku : ℝ} (hα : 0 < α) (hKu_nn : 0 ≤ Ku)
    (hc_ub : ∀ x z, c x z ≤ C₀ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    {u : Eucl dy → ℝ} (hu_cont : Continuous u)
    (hcoerc : ∀ x z, (α / 2) * ‖z‖ ^ 2 - Ku * (1 + ‖x‖ ^ 2) ≤ c x z + u z)
    (hbdd : ∀ x, BddBelow (Set.range fun z ↦ c x z + u z)) :
    ∃ m : Lp (Eucl dy) 2 μ,
      ∀ᵐ x ∂μ, c x (m x) + u (m x) = barycentricQTransform c u x := by
  let M0 : ℝ := Ku + max C₀ 0 + |u 0|
  let ρ : Eucl dx → ℝ := fun x ↦ Real.sqrt (2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1)) + 1
  have hρ_cont : Continuous ρ := by unfold ρ; fun_prop
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ by dsimp only [ρ]; positivity
  have hΓ := isContinuousCorrespondence_closedBall (dy := dy) hρ_cont hρ_pos
  let Obj : Eucl dx → Eucl dy → ℝ := fun x z ↦ -(c x z + u z)
  have hObj_cont : Continuous (Function.uncurry Obj) :=
    (hc_cont.add (hu_cont.comp continuous_snd)).neg
  let σ : Eucl dx → Eucl dy := measurableArgmaxSelector hΓ hObj_cont.continuousOn
  have hσ_meas : Measurable σ := measurable_measurableArgmaxSelector hΓ hObj_cont.continuousOn
  have hσ_mem : ∀ x, ‖σ x‖ ≤ ρ x := fun x ↦ by
    have h := measurableArgmaxSelector_mem hΓ hObj_cont.continuousOn x
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hσ_memLp : MemLp σ 2 μ := by
    have hρ_sq_int : Integrable (fun x ↦ (ρ x) ^ 2) μ :=
      integrable_of_quad_bound hμ (hρ_cont.pow 2).aestronglyMeasurable
        (C := 2 * (2 / α * (M0 + 1)) + 2) fun x ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]
          have hnn : 0 ≤ 2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1) := by dsimp only [M0]; positivity
          have hsq : (ρ x) ^ 2 ≤ 2 * (2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1)) + 2 := by
            have h1 : (Real.sqrt (2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1)) + 1) ^ 2 ≤
                2 * (Real.sqrt (2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1))) ^ 2 + 2 := by
              nlinarith [sq_nonneg (Real.sqrt (2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1)) - 1)]
            simpa only [ρ, Real.sq_sqrt hnn] using h1
          have hx1 : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
          have hM0 : 0 ≤ M0 := by dsimp only [M0]; positivity
          have h2a : 0 ≤ 2 / α := by positivity
          nlinarith [mul_le_mul_of_nonneg_left
            (show M0 * (1 + ‖x‖ ^ 2) + 1 ≤ (M0 + 1) * (1 + ‖x‖ ^ 2) by nlinarith) h2a]
    exact (memLp_two_iff_integrable_sq_norm hσ_meas.aestronglyMeasurable).mpr <|
      hρ_sq_int.mono' (hσ_meas.norm.pow_const 2).aestronglyMeasurable <|
        Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hσ_mem x) 2
  refine ⟨hσ_memLp.toLp σ, hσ_memLp.coeFn_toLp.mono fun x hx ↦ ?_⟩
  rw [hx, barycentricQTransform_def]
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) (csInf_le (hbdd x) ⟨σ x, rfl⟩)
  rintro _ ⟨z, rfl⟩; dsimp only
  by_cases hz : z ∈ Metric.closedBall (0 : Eucl dy) (ρ x)
  · have hmax := isMaxOn_iff.mp
      (measurableArgmaxSelector_mem_argmaxCorrespondence hΓ hObj_cont.continuousOn x).2 z hz
    change -(c x z + u z) ≤ -(c x (σ x) + u (σ x)) at hmax
    linarith
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hmax0 := isMaxOn_iff.mp
      (measurableArgmaxSelector_mem_argmaxCorrespondence hΓ hObj_cont.continuousOn x).2 0
      (Metric.mem_closedBall_self (hρ_pos x).le)
    change -(c x 0 + u 0) ≤ -(c x (σ x) + u (σ x)) at hmax0
    have h0_ub : c x 0 + u 0 ≤ (max C₀ 0 + |u 0|) * (1 + ‖x‖ ^ 2) := by
      have hc0 := hc_ub x 0; simp only [norm_zero, zero_pow two_ne_zero, add_zero] at hc0
      nlinarith [le_max_left C₀ 0, le_abs_self (u 0), abs_nonneg (u 0), sq_nonneg ‖x‖]
    have hnn : 0 ≤ 2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1) := by dsimp only [M0]; positivity
    have hrad_sq : 2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1) ≤ ‖z‖ ^ 2 :=
      (Real.sq_sqrt hnn).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp only [ρ] at hz; linarith) 2)
    have hcancel : (α / 2) * (2 / α * (M0 * (1 + ‖x‖ ^ 2) + 1)) = M0 * (1 + ‖x‖ ^ 2) + 1 := by
      field_simp [hα.ne']
    have hcz_lb : M0 * (1 + ‖x‖ ^ 2) + 1 - Ku * (1 + ‖x‖ ^ 2) ≤ c x z + u z := by
      rw [← hcancel]; nlinarith [hcoerc x z]
    dsimp only [M0] at hcz_lb; linarith

/-- Barycentric weak optimal transport duality blueprint: under continuity, convexity in $z$,
coercivity
$\alpha \lVert z \rVert^2 - C_0(1 + \lVert x \rVert^2) \le c(x, z) \le
C_0(1 + \lVert x \rVert^2 + \lVert z \rVert^2)$ ($\alpha > 0$),
(i) every $u \in \mathcal{U}_2^{\mathrm{cvx}}$ has lower-bounded, $\mu$-integrable transform
$Q_c u$ and $\nu$-integrable $u$;
(ii) the coupling infimum $\mathsf{WT}_c^{\mathrm{bar}}(\mu, \nu)$ is attained;
(iii) it equals the attained minimum over $m \in \mathcal{C}_\nu \subset
L^2(\mu; \mathbb{R}^{d_y})$;
and (iv) strong duality holds over $u \in \mathcal{U}_2^{\mathrm{cvx}}$. -/
theorem barycentric_wot_blueprint {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {c : Eucl dx → Eucl dy → ℝ} (hc_cont : Continuous (Function.uncurry c))
    (hc_conv : ∀ x, ConvexOn ℝ Set.univ (c x))
    {α C₀ : ℝ} (hα : 0 < α)
    (hc_lb : ∀ x z, α * ‖z‖ ^ 2 - C₀ * (1 + ‖x‖ ^ 2) ≤ c x z)
    (hc_ub : ∀ x z, c x z ≤ C₀ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2)) :
    (∀ u ∈ quadConvexPotentials dy,
      (∀ x, BddBelow (Set.range fun z ↦ c x z + u z)) ∧
      Integrable (barycentricQTransform c u) μ ∧ Integrable u ν) ∧
    (∃ πStar : Measure (Eucl dx × Eucl dy),
      TauCeti.IsCoupling πStar μ ν ∧
      (∫ x, c x (condMeanMap πStar x) ∂μ) = barycentricWOTCost c μ ν) ∧
    (barycentricWOTCost c μ ν =
        sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, c x (m x) ∂μ) '' admissibleMapSet μ ν) ∧
      ∃ mStar ∈ admissibleMapSet μ ν,
        IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, c x (m x) ∂μ) (admissibleMapSet μ ν) mStar ∧
        (∫ x, c x (mStar x) ∂μ) = barycentricWOTCost c μ ν) ∧
    barycentricWOTCost c μ ν =
      sSup ((fun u : Eucl dy → ℝ ↦ (∫ x, barycentricQTransform c u x ∂μ) - ∫ y, u y ∂ν) ''
        quadConvexPotentials dy) := by
  have hwell := fun u hu ↦ wot_quad_wellposed hμ hν hc_cont hα hc_lb hc_ub (u := u) hu
  have hcm_int : ∀ m : Lp (Eucl dy) 2 μ, Integrable (fun x ↦ c x (m x)) μ :=
    (quad_cost_integrable_and_lsc hμ c hc_cont (max C₀ 0) (le_max_right C₀ 0)
      (fun x z ↦ by
        have h1 : C₀ * (1 + ‖x‖ ^ 2) ≤ max C₀ 0 * (1 + ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)
        nlinarith [hc_lb x z, sq_nonneg ‖z‖])
      (fun x z ↦ (hc_ub x z).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)))).1
  have hmap_img : (fun π : Measure (Eucl dx × Eucl dy) ↦ ∫ x, c x (condMeanMap π x) ∂μ) ''
      { π | TauCeti.IsCoupling π μ ν } =
      (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, c x (m x) ∂μ) '' admissibleMapSet μ ν := by
    ext r; constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨_, _, hm_lp, hm_mem⟩ := condMeanMap_memLp_and_convexOrder hν hπ
      exact ⟨hm_lp.toLp (condMeanMap π), hm_mem,
        integral_congr_ae (hm_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨π, hπ, hae⟩ := exists_coupling_condMeanMap_ae_eq hν hm
      exact ⟨π, hπ, integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])⟩
  have hprimal_eq : barycentricWOTCost c μ ν =
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, c x (m x) ∂μ) '' admissibleMapSet μ ν) := by
    rw [barycentricWOTCost_def, hmap_img]
  have hquad_int_m : ∀ (u : Eucl dy → ℝ), Continuous u → (∃ C, ∀ z, |u z| ≤ C * (1 + ‖z‖ ^ 2)) →
      ∀ m : Lp (Eucl dy) 2 μ, Integrable (fun x ↦ u (m x)) μ := by
    intro u hu ⟨C, hC⟩ m
    exact (((integrable_const (1 : ℝ)).fun_add
      ((Lp.memLp m).integrable_norm_pow two_ne_zero)).const_mul (max C 0)).mono'
      (hu.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hC (m x)).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
  have hcx_quad : ∀ {m : Lp (Eucl dy) 2 μ}, m ∈ admissibleMapSet μ ν →
      ∀ {u : Eucl dy → ℝ}, u ∈ quadConvexPotentials dy → ∫ x, u (m x) ∂μ ≤ ∫ y, u y ∂ν := by
    intro m hm u hu
    obtain ⟨hu_cont, hu_conv, Cu, hCu⟩ := mem_quadConvexPotentials_iff.mp hu
    obtain ⟨_, hlp⟩ := lpPushforward_prob_memLp m
    rw [← integral_map (Lp.aestronglyMeasurable m).aemeasurable hu_cont.aestronglyMeasurable,
      ← lpPushforward_def]
    exact (mem_admissibleMapSet_iff.mp hm).integral_le hu_conv hu_cont
      (integrable_of_quad_bound hlp hu_cont.aestronglyMeasurable hCu)
      (integrable_of_quad_bound hν hu_cont.aestronglyMeasurable hCu)
  have hweak_dual : ∀ u ∈ quadConvexPotentials dy, ∀ m ∈ admissibleMapSet μ ν,
      (∫ x, barycentricQTransform c u x ∂μ) - (∫ y, u y ∂ν) ≤ ∫ x, c x (m x) ∂μ := by
    intro u hu m hm
    obtain ⟨hbdd, hQ_int, _, _⟩ := hwell u hu
    obtain ⟨hu_cont, _, hCu⟩ := mem_quadConvexPotentials_iff.mp hu
    have hum_int := hquad_int_m u hu_cont hCu m
    have hle1 : ∫ x, barycentricQTransform c u x ∂μ ≤ ∫ x, (c x (m x) + u (m x)) ∂μ :=
      integral_mono hQ_int ((hcm_int m).fun_add hum_int) fun x ↦ by
        rw [barycentricQTransform_def]; exact csInf_le (hbdd x) ⟨m x, rfl⟩
    rw [integral_add (hcm_int m) hum_int] at hle1; linarith [hcx_quad hm hu]
  have hC_ne : (admissibleMapSet μ ν).Nonempty := admissibleMapSet_nonempty hν
  set Rsq : ℝ := secondMoment ν + 1
  have hRsq_pos : 0 < Rsq := by linarith [secondMoment_nonneg ν]
  set X_R : Set (Lp (Eucl dy) 2 μ) := { m | ‖m‖ ^ 2 ≤ Rsq }
  have hX_R_ball : X_R = Metric.closedBall (0 : Lp (Eucl dy) 2 μ) (Real.sqrt Rsq) := by
    ext m; simp only [X_R, Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq]
    exact ⟨fun h ↦ (Real.sqrt_sq (norm_nonneg m)).symm.trans_le (Real.sqrt_le_sqrt h),
      fun h ↦ (pow_le_pow_left₀ (norm_nonneg m) h 2).trans_eq (Real.sq_sqrt hRsq_pos.le)⟩
  have hX_R_closed : IsClosed X_R := hX_R_ball ▸ Metric.isClosed_closedBall
  have hX_R_conv : Convex ℝ X_R := hX_R_ball ▸ convex_closedBall 0 _
  have hX_R_bdd : Bornology.IsBounded X_R := hX_R_ball ▸ Metric.isBounded_closedBall
  have hC_sub_XR : admissibleMapSet μ ν ⊆ X_R := fun m hm ↦ by
    change ‖m‖ ^ 2 ≤ secondMoment ν + 1
    linarith [(norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm).2]
  set W_R : Set (WeakSpace ℝ (Lp (Eucl dy) 2 μ)) := toWeakSpace ℝ _ '' X_R
  have hW_R_ne : W_R.Nonempty := ⟨toWeakSpace ℝ _ 0, 0, by simp [X_R, hRsq_pos.le], rfl⟩
  have hW_R_conv : Convex ℝ W_R := hX_R_conv.linear_image (toWeakSpace ℝ _).toLinearMap
  have hW_R_comp : IsCompact W_R :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      (surjective_inclusionInDoubleDual_hilbert _) hX_R_closed hX_R_conv hX_R_bdd
  let V2 : Submodule ℝ (Eucl dy → ℝ) :=
    { carrier := { f | Continuous f ∧ ∃ C : ℝ, ∀ z : Eucl dy, |f z| ≤ C * (1 + ‖z‖ ^ 2) }
      zero_mem' := ⟨continuous_const, 0, fun _ ↦ by simp⟩
      add_mem' := fun {f g} ⟨hf, Cf, hCf⟩ ⟨hg, Cg, hCg⟩ ↦
        ⟨hf.add hg, max Cf 0 + max Cg 0, fun z ↦ (abs_add_le _ _).trans (by
          have h1 := (hCf z).trans (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (by positivity))
          have h2 := (hCg z).trans (mul_le_mul_of_nonneg_right (le_max_left Cg 0) (by positivity))
          linarith)⟩
      smul_mem' := fun r {f} ⟨hf, Cf, hCf⟩ ↦
        ⟨continuous_const.mul hf, |r| * max Cf 0, fun z ↦ by
          change |r * f z| ≤ _; rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((hCf z).trans (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (by positivity)))
            (abs_nonneg r)⟩ }
  have hV2_int_m : ∀ (f : V2) (m : Lp (Eucl dy) 2 μ), Integrable (fun x ↦ f.1 (m x)) μ :=
    fun f m ↦ hquad_int_m f.1 f.2.1 f.2.2 m
  have hV2_int_ν : ∀ f : V2, Integrable f.1 ν := fun f ↦
    let ⟨C, hC⟩ := f.2.2; integrable_of_quad_bound hν f.2.1.aestronglyMeasurable hC
  let Φ_lin : V2 →ₗ[ℝ] (ℝ × (X_R → ℝ)) :=
    { toFun := fun f ↦ (∫ y, f.1 y ∂ν, fun m ↦ ∫ x, f.1 (m.1 x) ∂μ)
      map_add' := fun f g ↦ Prod.ext (integral_add (hV2_int_ν f) (hV2_int_ν g))
        (funext fun m ↦ integral_add (hV2_int_m f m.1) (hV2_int_m g m.1))
      map_smul' := fun r f ↦ Prod.ext (integral_const_mul r f.1)
        (funext fun m ↦ integral_const_mul r (fun x ↦ f.1 (m.1 x))) }
  let _ : TopologicalSpace V2 := TopologicalSpace.induced Φ_lin inferInstance
  have hΦ_ind : Topology.IsInducing (Φ_lin : V2 → ℝ × (X_R → ℝ)) := ⟨rfl⟩
  have _ : IsTopologicalAddGroup V2 := hΦ_ind.isTopologicalAddGroup Φ_lin.toAddMonoidHom
  have _ : ContinuousSMul ℝ V2 :=
    hΦ_ind.continuousSMul continuous_id (fun {r f} ↦ Φ_lin.map_smul r f)
  let Y_cvx : Set V2 := { f : V2 | ConvexOn ℝ Set.univ f.1 }
  have hY_ne : Y_cvx.Nonempty := ⟨0, convexOn_const 0 convex_univ⟩
  have hY_conv : Convex ℝ Y_cvx := fun f hf g hg a b ha hb _ ↦ (hf.smul ha).add (hg.smul hb)
  let L : WeakSpace ℝ (Lp (Eucl dy) 2 μ) → V2 → ℝ := fun w f ↦
    let m := (toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w
    (∫ x, (c x (m x) + f.1 (m x)) ∂μ) - ∫ y, f.1 y ∂ν
  have hconv_cf : ∀ (f : V2), ConvexOn ℝ Set.univ f.1 →
      ConvexOn ℝ Set.univ (fun m : Lp (Eucl dy) 2 μ ↦
        (∫ x, (c x (m x) + f.1 (m x)) ∂μ) - ∫ y, f.1 y ∂ν) := by
    intro f hf
    refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
    have hi : ∀ m : Lp (Eucl dy) 2 μ, Integrable (fun x ↦ c x (m x) + f.1 (m x)) μ :=
      fun m ↦ (hcm_int m).fun_add (hV2_int_m f m)
    have hae : (a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) =ᵐ[μ] fun x ↦ a • m₁ x + b • m₂ x := by
      filter_upwards [Lp.coeFn_add (a • m₁) (b • m₂), Lp.coeFn_smul a m₁, Lp.coeFn_smul b m₂]
        with x h1 h2 h3
      simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 h3; rw [h1, h2, h3]
    have hle_int : ∫ x, (c x ((a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x) +
          f.1 ((a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x)) ∂μ ≤
        a * (∫ x, (c x (m₁ x) + f.1 (m₁ x)) ∂μ) + b * ∫ x, (c x (m₂ x) + f.1 (m₂ x)) ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hi m₁).const_mul a) ((hi m₂).const_mul b)]
      refine integral_mono_ae (hi _) (((hi m₁).const_mul a).fun_add ((hi m₂).const_mul b))
        (hae.mono fun x hx ↦ ?_)
      dsimp only; rw [hx]
      simpa only [Pi.add_apply, smul_eq_mul] using
        ((hc_conv x).add hf).2 (mem_univ _) (mem_univ _) ha hb hab
    have hlin : a * (∫ y, f.1 y ∂ν) + b * (∫ y, f.1 y ∂ν) = ∫ y, f.1 y ∂ν := by
      rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]; linarith
  have hlsc_x : ∀ f ∈ Y_cvx, LowerSemicontinuousOn (fun w ↦ L w f) W_R := by
    intro f hf
    obtain ⟨_, _, _, Kf, hKf_nn, hcoerc⟩ :=
      hwell f.1 (mem_quadConvexPotentials_iff.mpr ⟨f.2.1, hf, f.2.2⟩)
    obtain ⟨Cf, hCf⟩ := f.2.2
    let Kg : ℝ := max Kf (max C₀ 0 + max Cf 0)
    have hKg_nn : 0 ≤ Kg := hKf_nn.trans (le_max_left _ _)
    have hgf_cont : Continuous (Function.uncurry fun x z ↦ c x z + f.1 z) :=
      hc_cont.add (f.2.1.comp continuous_snd)
    have hlsc_norm := (quad_cost_integrable_and_lsc hμ (fun x z ↦ c x z + f.1 z) hgf_cont
      Kg hKg_nn
      (fun x z ↦ by
        have h1 := hcoerc x z
        have h2 : Kf * (1 + ‖x‖ ^ 2) ≤ Kg * (1 + ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        nlinarith [sq_nonneg ‖z‖])
      (fun x z ↦ by
        have h3 : f.1 z ≤ max Cf 0 * (1 + ‖z‖ ^ 2) := (le_abs_self _).trans
          ((hCf z).trans (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (by positivity)))
        have h4 : c x z ≤ max C₀ 0 * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2) :=
          (hc_ub x z).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
        have hCf_nn : 0 ≤ max Cf 0 := le_max_right Cf 0
        have hfx : max Cf 0 * (1 + ‖z‖ ^ 2) ≤ max Cf 0 * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x‖]) hCf_nn
        have hsum : (max C₀ 0 + max Cf 0) * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2) ≤
            Kg * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        linarith)).2
    have hlsc_sub : LowerSemicontinuousOn (fun m : Lp (Eucl dy) 2 μ ↦
        (∫ x, (c x (m x) + f.1 (m x)) ∂μ) - ∫ y, f.1 y ∂ν) X_R := by
      simpa only [sub_eq_add_neg] using
        (hlsc_norm.add continuous_const.lowerSemicontinuous).lowerSemicontinuousOn X_R
    exact isWeaklyLSCOn_of_lowerSemicontinuousOn_of_convexOn hX_R_closed hX_R_conv
      hlsc_sub ((hconv_cf f hf).subset (subset_univ _) hX_R_conv)
  have hqconv_x : ∀ f ∈ Y_cvx, QuasiconvexOn ℝ W_R (fun w ↦ L w f) := fun f hf ↦
    ConvexOn.quasiconvexOn ⟨hW_R_conv, fun w₁ _ w₂ _ a b ha hb hab ↦ by
      dsimp only [L]; rw [map_add, map_smul, map_smul]
      exact (hconv_cf f hf).2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have husc_y : ∀ w ∈ W_R, UpperSemicontinuousOn (fun f : V2 ↦ L w f) Y_cvx := by
    rintro w ⟨m, hm, rfl⟩
    have heq : (fun f : V2 ↦ L (toWeakSpace ℝ _ m) f) =
        fun f ↦ ((∫ x, c x (m x) ∂μ) + (Φ_lin f).2 ⟨m, hm⟩) - (Φ_lin f).1 := by
      ext f
      change (∫ x, (c x (m x) + f.1 (m x)) ∂μ) - (∫ y, f.1 y ∂ν) =
        ((∫ x, c x (m x) ∂μ) + ∫ x, f.1 (m x) ∂μ) - ∫ y, f.1 y ∂ν
      rw [integral_add (hcm_int m) (hV2_int_m f m)]
    rw [heq]
    have hcont_f : Continuous (fun f : V2 ↦
        ((∫ x, c x (m x) ∂μ) + (Φ_lin f).2 ⟨m, hm⟩) - (Φ_lin f).1) :=
      (continuous_const.add (((continuous_apply ⟨m, hm⟩).comp continuous_snd).comp
        hΦ_ind.continuous)).sub (continuous_fst.comp hΦ_ind.continuous)
    exact hcont_f.upperSemicontinuous.upperSemicontinuousOn Y_cvx
  have hqconc_y : ∀ w ∈ W_R, QuasiconcaveOn ℝ Y_cvx (fun f : V2 ↦ L w f) := by
    rintro w ⟨m, hm, rfl⟩
    refine ConcaveOn.quasiconcaveOn ⟨hY_conv, fun f _ g _ a b ha hb hab ↦ ?_⟩
    dsimp only [L]; simp only [LinearEquiv.symm_apply_apply, smul_eq_mul]
    rw [integral_add (hcm_int m) (hV2_int_m (a • f + b • g) m),
      integral_add (hcm_int m) (hV2_int_m f m), integral_add (hcm_int m) (hV2_int_m g m)]
    have h1 : ∫ x, (a • f + b • g).1 (m x) ∂μ =
        a * (∫ x, f.1 (m x) ∂μ) + b * ∫ x, g.1 (m x) ∂μ := by
      change ∫ x, (a * f.1 (m x) + b * g.1 (m x)) ∂μ = _
      rw [integral_add ((hV2_int_m f m).const_mul a) ((hV2_int_m g m).const_mul b),
        integral_const_mul, integral_const_mul]
    have h2 : ∫ y, (a • f + b • g).1 y ∂ν = a * (∫ y, f.1 y ∂ν) + b * ∫ y, g.1 y ∂ν := by
      change ∫ y, (a * f.1 y + b * g.1 y) ∂ν = _
      rw [integral_add ((hV2_int_ν f).const_mul a) ((hV2_int_ν g).const_mul b),
        integral_const_mul, integral_const_mul]
    have h3 : a * (∫ x, c x (m x) ∂μ) + b * (∫ x, c x (m x) ∂μ) = ∫ x, c x (m x) ∂μ := by
      rw [← add_mul, hab, one_mul]
    linarith
  obtain ⟨hminmax, wStar, hwStar_W, hwStar_eq⟩ := sion_minimax_ereal hW_R_ne hW_R_conv
    hW_R_comp hY_ne hY_conv hlsc_x hqconv_x husc_y hqconc_y
  rcases hwStar_W with ⟨mStar, hmStar_XR, rfl⟩
  have hsup_admiss : ∀ m ∈ admissibleMapSet μ ν,
      (⨆ f ∈ Y_cvx, (L (toWeakSpace ℝ _ m) f : EReal)) = ((∫ x, c x (m x) ∂μ : ℝ) : EReal) := by
    intro m hm
    refine le_antisymm ?_
      (le_iSup₂_of_le (0 : V2) (convexOn_const 0 convex_univ) (by dsimp [L]; simp))
    refine iSup₂_le fun f hf ↦ EReal.coe_le_coe_iff.mpr ?_
    dsimp only [L]; simp only [LinearEquiv.symm_apply_apply]
    rw [integral_add (hcm_int m) (hV2_int_m f m)]
    linarith [hcx_quad hm (mem_quadConvexPotentials_iff.mpr ⟨f.2.1, hf, f.2.2⟩)]
  have hsup_nonadmiss : ∀ m ∈ X_R, m ∉ admissibleMapSet μ ν →
      (⨆ f ∈ Y_cvx, (L (toWeakSpace ℝ _ m) f : EReal)) = ⊤ := by
    intro m _ hnot
    obtain ⟨_, hlp⟩ := lpPushforward_prob_memLp m
    rw [mem_admissibleMapSet_iff, (strassen_characterization
      (hasFiniteFirstMoment_of_memLp_two hlp) (hasFiniteFirstMoment_of_memLp_two hν)).1] at hnot
    push Not at hnot; obtain ⟨K, u, hu_conv, hu_lip, hgt⟩ := hnot
    let uV : V2 := ⟨u, hu_lip.continuous, |u 0| + (K : ℝ), fun z ↦ by
      have hd := hu_lip.dist_le_mul z 0; rw [Real.dist_eq, dist_zero_right] at hd
      have habs : |u z| ≤ |u 0| + (K : ℝ) * ‖z‖ := by linarith [abs_sub_abs_le_abs_sub (u z) (u 0)]
      nlinarith [sq_nonneg (‖z‖ - 1), abs_nonneg (u 0), NNReal.coe_nonneg K]⟩
    have hδ : 0 < (∫ x, u (m x) ∂μ) - ∫ y, u y ∂ν := by
      rw [lpPushforward_def, integral_map (Lp.aestronglyMeasurable m).aemeasurable
        hu_lip.continuous.aestronglyMeasurable] at hgt; linarith
    rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact bot_le
    | top => exact absurd hb (lt_irrefl _)
    | coe r =>
      set cr : ℝ := (r - ∫ x, c x (m x) ∂μ) / ((∫ x, u (m x) ∂μ) - ∫ y, u y ∂ν) + 1
      set t : ℝ := max 0 cr
      refine le_iSup₂_of_le (t • uV) (hu_conv.smul (le_max_left 0 cr)) (EReal.coe_le_coe_iff.mpr ?_)
      dsimp only [L]; simp only [LinearEquiv.symm_apply_apply]
      rw [integral_add (hcm_int m) (hV2_int_m (t • uV) m),
        show ∫ x, (t • uV).1 (m x) ∂μ = t * ∫ x, u (m x) ∂μ from integral_const_mul t _,
        show ∫ y, (t • uV).1 y ∂ν = t * ∫ y, u y ∂ν from integral_const_mul t _]
      have hmul := mul_le_mul_of_nonneg_right (le_max_right 0 cr : cr ≤ t) hδ.le
      rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hmul; linarith
  have hmStar_mem : mStar ∈ admissibleMapSet μ ν := by
    by_contra hnot; obtain ⟨m₀, hm₀⟩ := hC_ne
    have hw₀_mem : toWeakSpace ℝ _ m₀ ∈ W_R := ⟨m₀, hC_sub_XR hm₀, rfl⟩
    have hiInf : (⨅ x ∈ W_R, ⨆ y ∈ Y_cvx, (L x y : EReal)) ≤
        ⨆ y ∈ Y_cvx, (L (toWeakSpace ℝ _ m₀) y : EReal) :=
      iInf₂_le (toWeakSpace ℝ _ m₀) hw₀_mem
    have hle := hiInf.trans_eq (hsup_admiss m₀ hm₀)
    rw [← hwStar_eq, hsup_nonadmiss mStar hmStar_XR hnot] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  have hmStar_min : IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, c x (m x) ∂μ)
      (admissibleMapSet μ ν) mStar := isMinOn_iff.mpr fun m hm ↦ by
    have hwm_mem : toWeakSpace ℝ _ m ∈ W_R := ⟨m, hC_sub_XR hm, rfl⟩
    have hiInf : (⨅ x ∈ W_R, ⨆ y ∈ Y_cvx, (L x y : EReal)) ≤
        ⨆ y ∈ Y_cvx, (L (toWeakSpace ℝ _ m) y : EReal) :=
      iInf₂_le (toWeakSpace ℝ _ m) hwm_mem
    have hle := hwStar_eq.trans_le hiInf
    rwa [hsup_admiss mStar hmStar_mem, hsup_admiss m hm, EReal.coe_le_coe_iff] at hle
  have hmStar_eq_primal : (∫ x, c x (mStar x) ∂μ) = barycentricWOTCost c μ ν := by
    rw [hprimal_eq]
    exact le_antisymm
      (le_csInf ⟨_, mStar, hmStar_mem, rfl⟩
        (by rintro _ ⟨m, hm, rfl⟩; exact isMinOn_iff.mp hmStar_min m hm))
      (csInf_le ⟨_, by rintro _ ⟨m, hm, rfl⟩; exact isMinOn_iff.mp hmStar_min m hm⟩
        ⟨mStar, hmStar_mem, rfl⟩)
  obtain ⟨πStar, hπStar, hae_πStar⟩ := exists_coupling_condMeanMap_ae_eq hν hmStar_mem
  have hπStar_eq : (∫ x, c x (condMeanMap πStar x) ∂μ) = barycentricWOTCost c μ ν :=
    (integral_congr_ae (hae_πStar.mono fun x hx ↦ by rw [hx])).trans hmStar_eq_primal
  have hdual_bdd : BddAbove ((fun u : Eucl dy → ℝ ↦
      (∫ x, barycentricQTransform c u x ∂μ) - ∫ y, u y ∂ν) '' quadConvexPotentials dy) :=
    ⟨∫ x, c x (mStar x) ∂μ, by rintro _ ⟨u, hu, rfl⟩; exact hweak_dual u hu mStar hmStar_mem⟩
  have hdual_eq : barycentricWOTCost c μ ν =
      sSup ((fun u : Eucl dy → ℝ ↦ (∫ x, barycentricQTransform c u x ∂μ) - ∫ y, u y ∂ν) ''
        quadConvexPotentials dy) := by
    refine le_antisymm ?_ (csSup_le ⟨_, 0, mem_quadConvexPotentials_iff.mpr
      ⟨continuous_const, convexOn_const 0 convex_univ, 0, fun _ ↦ by simp⟩, rfl⟩ (by
        rintro _ ⟨u, hu, rfl⟩; rw [← hmStar_eq_primal]; exact hweak_dual u hu mStar hmStar_mem))
    rw [← EReal.coe_le_coe_iff, ← hmStar_eq_primal, ← hsup_admiss mStar hmStar_mem,
      hwStar_eq, hminmax]
    refine iSup₂_le fun f₀ hf₀ ↦ ?_
    obtain ⟨w₀, hw₀, hw₀_min⟩ := (hlsc_x f₀ hf₀).exists_isMinOn hW_R_ne hW_R_comp
    set v₀ : ℝ := L w₀ f₀
    refine (iInf₂_le w₀ hw₀).trans (EReal.coe_le_coe_iff.mpr ?_)
    let F : Lp (Eucl dy) 2 μ → ℝ :=
      fun m ↦ (∫ x, (c x (m x) + f₀.1 (m x)) ∂μ) - (∫ y, f₀.1 y ∂ν) - v₀
    let G : Lp (Eucl dy) 2 μ → ℝ := fun m ↦ ‖m‖ ^ 2 - Rsq
    have hF_conv : ConvexOn ℝ Set.univ F := ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ by
      have h := (hconv_cf f₀ hf₀).2 (mem_univ m₁) (mem_univ m₂) ha hb hab
      have habv : a * v₀ + b * v₀ = v₀ := by rw [← add_mul, hab, one_mul]
      dsimp only [F]; simp only [smul_eq_mul] at h ⊢; linarith⟩
    have hG_conv : ConvexOn ℝ Set.univ G := ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ by
      have h := convexOn_norm_sq_local.2 (mem_univ m₁) (mem_univ m₂) ha hb hab
      have habr : a * Rsq + b * Rsq = Rsq := by rw [← add_mul, hab, one_mul]
      dsimp only [G]; simp only [smul_eq_mul] at h ⊢; linarith⟩
    obtain ⟨τ, hτ_nn, hτ_ge⟩ := slater_1d_nonneg hF_conv hG_conv
      (by dsimp only [G]; simp only [norm_zero, zero_pow two_ne_zero]; linarith)
      fun m hGm ↦ by
        have hle := isMinOn_iff.mp hw₀_min (toWeakSpace ℝ _ m)
          ⟨m, by dsimp [X_R, G] at hGm ⊢; linarith, rfl⟩
        dsimp only [F, v₀, L] at hle ⊢; simp only [LinearEquiv.symm_apply_apply] at hle; linarith
    let uTilde : Eucl dy → ℝ := fun z ↦ f₀.1 z + τ * ‖z‖ ^ 2
    have huTilde_mem : uTilde ∈ quadConvexPotentials dy := by
      rw [mem_quadConvexPotentials_iff]; obtain ⟨Cf, hCf⟩ := f₀.2.2
      refine ⟨f₀.2.1.add (continuous_const.mul (continuous_norm.pow 2)),
        hf₀.add (convexOn_norm_sq_local.smul hτ_nn), max Cf 0 + τ, fun z ↦
          (abs_add_le _ _).trans (by
            have h1 := (hCf z).trans
              (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (by positivity))
            rw [abs_of_nonneg (by positivity : 0 ≤ τ * ‖z‖ ^ 2)]; nlinarith)⟩
    obtain ⟨hbdd_u, _, _, Ku, hKu_nn, hcoerc_u⟩ := hwell uTilde huTilde_mem
    obtain ⟨mSel, hmSel_ae⟩ := exists_lp_selector_eq_Q hμ hc_cont hα hKu_nn hc_ub
      (mem_quadConvexPotentials_iff.mp huTilde_mem).1 hcoerc_u hbdd_u
    have hv₀_le : v₀ ≤ (∫ x, barycentricQTransform c uTilde x ∂μ) - ∫ y, uTilde y ∂ν := by
      have h1 : ∫ x, (c x (mSel x) + uTilde (mSel x)) ∂μ =
          (∫ x, (c x (mSel x) + f₀.1 (mSel x)) ∂μ) + τ * ‖mSel‖ ^ 2 := by
        have hrew : (fun x ↦ c x (mSel x) + uTilde (mSel x)) =
            fun x ↦ (c x (mSel x) + f₀.1 (mSel x)) + τ * ‖mSel x‖ ^ 2 := by
          ext x; dsimp [uTilde]; ring
        rw [hrew, integral_add ((hcm_int mSel).fun_add (hV2_int_m f₀ mSel))
          (((Lp.memLp mSel).integrable_norm_pow two_ne_zero).const_mul τ),
          integral_const_mul, ← lp_norm_sq_eq_integral_local mSel]
      have h2 : ∫ y, uTilde y ∂ν = (∫ y, f₀.1 y ∂ν) + τ * secondMoment ν := by
        have hν_sq : Integrable (fun y : Eucl dy ↦ ‖y‖ ^ 2) ν :=
          hν.integrable_norm_pow two_ne_zero
        dsimp only [uTilde]
        rw [integral_add (hV2_int_ν f₀) (hν_sq.const_mul τ), integral_const_mul, ← secondMoment_def]
      have h3 : ∫ x, (c x (mSel x) + uTilde (mSel x)) ∂μ =
          ∫ x, barycentricQTransform c uTilde x ∂μ := integral_congr_ae hmSel_ae
      have hτm := hτ_ge mSel; dsimp only [F, G, Rsq] at hτm; nlinarith
    exact hv₀_le.trans (le_csSup hdual_bdd ⟨uTilde, huTilde_mem, rfl⟩)
  exact ⟨fun u hu ↦ ⟨(hwell u hu).1, (hwell u hu).2.1, (hwell u hu).2.2.1⟩,
    ⟨πStar, hπStar, hπStar_eq⟩, ⟨hprimal_eq, mStar, hmStar_mem, hmStar_min, hmStar_eq_primal⟩,
    hdual_eq⟩

/-- Uniqueness of the minimizing barycentric map in $L^2(\mu; \mathbb{R}^{d_y})$ under uniform
strong convexity of $c(x, \cdot)$. -/
theorem barycentric_wot_unique_map {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    {c : Eucl dx → Eucl dy → ℝ} (hc_cont : Continuous (Function.uncurry c))
    {lam C₀ : ℝ} (hlam : 0 < lam) (hc_sc : ∀ x, StrongConvexOn Set.univ lam (c x))
    (hc_lb : ∀ x z, -C₀ * (1 + ‖x‖ ^ 2) ≤ c x z)
    (hc_ub : ∀ x z, c x z ≤ C₀ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2))
    {m₁ m₂ : Lp (Eucl dy) 2 μ}
    (hm₁ : m₁ ∈ admissibleMapSet μ ν) (hm₂ : m₂ ∈ admissibleMapSet μ ν)
    (hmin₁ : IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, c x (m x) ∂μ) (admissibleMapSet μ ν) m₁)
    (hmin₂ : IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, c x (m x) ∂μ) (admissibleMapSet μ ν) m₂) :
    m₁ = m₂ := by
  let mMid : Lp (Eucl dy) 2 μ := (2⁻¹ : ℝ) • m₁ + (2⁻¹ : ℝ) • m₂
  have hmMid_ae : mMid =ᵐ[μ] fun x ↦ (2⁻¹ : ℝ) • m₁ x + (2⁻¹ : ℝ) • m₂ x := by
    filter_upwards [Lp.coeFn_add ((2⁻¹ : ℝ) • m₁) ((2⁻¹ : ℝ) • m₂),
      Lp.coeFn_smul (2⁻¹ : ℝ) m₁, Lp.coeFn_smul (2⁻¹ : ℝ) m₂] with x h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 h3; rw [h1, h2, h3]
  have hmMid_mem : mMid ∈ admissibleMapSet μ ν :=
    convex_admissibleMapSet hm₁ hm₂ (by norm_num) (by norm_num) (by norm_num)
  have hint := (quad_cost_integrable_and_lsc hμ c hc_cont (max C₀ 0) (le_max_right C₀ 0)
    (fun x z ↦ by
      have h1 : C₀ * (1 + ‖x‖ ^ 2) ≤ max C₀ 0 * (1 + ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)
      linarith [hc_lb x z])
    (fun x z ↦ (hc_ub x z).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)))).1
  have hdiff_sub : MemLp (fun x ↦ m₁ x - m₂ x) 2 μ := (Lp.memLp m₁).sub (Lp.memLp m₂)
  have hdiff_int : Integrable (fun x ↦ (lam / 8) * ‖m₁ x - m₂ x‖ ^ 2) μ :=
    (hdiff_sub.integrable_norm_pow two_ne_zero).const_mul (lam / 8)
  have hmid_le : ∫ x, c x (mMid x) ∂μ ≤
      2⁻¹ * (∫ x, c x (m₁ x) ∂μ) + 2⁻¹ * (∫ x, c x (m₂ x) ∂μ) -
        (lam / 8) * ∫ x, ‖m₁ x - m₂ x‖ ^ 2 ∂μ := by
    have hrhs : ∫ x, ((2⁻¹ * c x (m₁ x) + 2⁻¹ * c x (m₂ x)) - (lam / 8) * ‖m₁ x - m₂ x‖ ^ 2) ∂μ =
        2⁻¹ * (∫ x, c x (m₁ x) ∂μ) + 2⁻¹ * (∫ x, c x (m₂ x) ∂μ) -
          (lam / 8) * ∫ x, ‖m₁ x - m₂ x‖ ^ 2 ∂μ := by
      rw [integral_sub (((hint m₁).const_mul 2⁻¹).fun_add ((hint m₂).const_mul 2⁻¹)) hdiff_int,
        integral_add ((hint m₁).const_mul 2⁻¹) ((hint m₂).const_mul 2⁻¹),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hrhs_int : Integrable (fun x ↦
        (2⁻¹ * c x (m₁ x) + 2⁻¹ * c x (m₂ x)) - (lam / 8) * ‖m₁ x - m₂ x‖ ^ 2) μ :=
      (((hint m₁).const_mul 2⁻¹).fun_add ((hint m₂).const_mul 2⁻¹)).sub hdiff_int
    rw [← hrhs]
    refine integral_mono_ae (hint mMid) hrhs_int (hmMid_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; dsimp only
    have hsc := (strongConvexOn_iff_convex.mp (hc_sc x)).2 (mem_univ (m₁ x)) (mem_univ (m₂ x))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    have hpar : 2⁻¹ * ‖m₁ x‖ ^ 2 + 2⁻¹ * ‖m₂ x‖ ^ 2 - ‖(2⁻¹ : ℝ) • m₁ x + (2⁻¹ : ℝ) • m₂ x‖ ^ 2 =
        (1 / 4 : ℝ) * ‖m₁ x - m₂ x‖ ^ 2 := by
      have h1 := norm_add_sq_real (m₁ x) (m₂ x); have h2 := norm_sub_sq_real (m₁ x) (m₂ x)
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]; nlinarith
    simp only [smul_eq_mul] at hsc
    linarith [congrArg (fun t ↦ (lam / 2) * t) hpar]
  have heq_min : ∫ x, c x (m₁ x) ∂μ = ∫ x, c x (m₂ x) ∂μ :=
    le_antisymm (isMinOn_iff.mp hmin₁ m₂ hm₂) (isMinOn_iff.mp hmin₂ m₁ hm₁)
  have hge_min : ∫ x, c x (m₁ x) ∂μ ≤ ∫ x, c x (mMid x) ∂μ := isMinOn_iff.mp hmin₁ mMid hmMid_mem
  have hnorm_zero : ∫ x, ‖m₁ x - m₂ x‖ ^ 2 ∂μ = 0 := by
    have hnn : 0 ≤ ∫ x, ‖m₁ x - m₂ x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  have hnorm_lp : ‖m₁ - m₂‖ ^ 2 = 0 := by
    rw [lp_norm_sq_eq_integral_local, ← hnorm_zero]
    refine integral_congr_ae ((Lp.coeFn_sub m₁ m₂).mono fun x hx ↦ ?_)
    simp only [Pi.sub_apply] at hx; dsimp only; rw [hx]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_lp))

/-- Gozlan–Juillet convex-order projection identity:
for $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
$\mathsf{WT}_{\lVert x - z \rVert^2}^{\mathrm{bar}}(\mu, \nu) =
\inf_{\eta \in \mathcal{P}_2(\mathbb{R}^d),\ \eta \preceq_{\mathrm{cx}} \nu}
W_2^2(\mu, \eta)$. -/
theorem wot_projection_blueprint {d : ℕ} {μ ν : Measure (Eucl d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl d → Eucl d) 2 μ) (hν : MemLp (id : Eucl d → Eucl d) 2 ν) :
    barycentricWOTCost (fun x z : Eucl d ↦ ‖x - z‖ ^ 2) μ ν =
      sInf ((fun η : Measure (Eucl d) ↦ (TauCeti.wassersteinEDist 2 μ η).toReal ^ 2) ''
        { η | IsProbabilityMeasure η ∧ MemLp (id : Eucl d → Eucl d) 2 η ∧ ConvexOrder η ν }) := by
  set S : Set (Measure (Eucl d)) :=
    { η | IsProbabilityMeasure η ∧ MemLp (id : Eucl d → Eucl d) 2 η ∧ ConvexOrder η ν }
  have hν_S : ν ∈ S := ⟨inferInstance, hν, ConvexOrder.refl (hasFiniteFirstMoment_of_memLp_two hν)⟩
  have hS_bdd : BddBelow ((fun η : Measure (Eucl d) ↦
      (TauCeti.wassersteinEDist 2 μ η).toReal ^ 2) '' S) :=
    ⟨0, by rintro _ ⟨η, _, rfl⟩; exact sq_nonneg _⟩
  have hcost_bdd : BddBelow ((fun π : Measure (Eucl d × Eucl d) ↦
      ∫ x, ‖x - condMeanMap π x‖ ^ 2 ∂μ) '' { π | TauCeti.IsCoupling π μ ν }) :=
    ⟨0, by rintro _ ⟨π, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hed_meas : Measurable (fun q : Eucl d × Eucl d ↦ edist q.1 q.2) :=
    continuous_edist.measurable
  have hW2_sq : ∀ (η : Measure (Eucl d)), [IsProbabilityMeasure η] →
      MemLp (id : Eucl d → Eucl d) 2 η →
      (TauCeti.wassersteinEDist 2 μ η).toReal ^ 2 =
        sInf ((fun γ : Measure (Eucl d × Eucl d) ↦ ∫ q, ‖q.1 - q.2‖ ^ 2 ∂γ) ''
          { γ | TauCeti.IsCoupling γ μ η }) := by
    intro η _ hη
    have hfin : TauCeti.wassersteinEDist 2 μ η ≠ ⊤ := by
      have hπ₀ : TauCeti.IsCoupling (μ.prod η) μ η := TauCeti.isCoupling_prod μ η
      obtain ⟨h1, h2⟩ := memLp_fst_snd_of_coupling_local hμ hη hπ₀
      have hsub_lp : MemLp (fun z : Eucl d × Eucl d ↦ z.1 - z.2) 2 (μ.prod η) := h1.sub h2
      have hed_lp : MemLp (fun z : Eucl d × Eucl d ↦ edist z.1 z.2) 2 (μ.prod η) :=
        (memLp_congr_eNorm hsub_lp.aestronglyMeasurable hed_meas.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mp hsub_lp
      exact ((TauCeti.wassersteinEDist_le hπ₀ 2).trans_lt hed_lp.eLpNorm_lt_top).ne
    have htc_eq : (TauCeti.wassersteinEDist 2 μ η) ^ (2 : ℝ) =
        TauCeti.transportCost (fun q : Eucl d × Eucl d ↦ edist q.1 q.2 ^ (2 : ℝ)) μ η := by
      rw [TauCeti.wassersteinEDist_eq_transportCost_rpow hed_meas two_ne_zero (by simp),
        ← ENNReal.rpow_mul, ENNReal.toReal_ofNat]; norm_num
    have htc_fin : TauCeti.transportCost
        (fun q : Eucl d × Eucl d ↦ edist q.1 q.2 ^ (2 : ℝ)) μ η ≠ ⊤ :=
      htc_eq ▸ ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
    have htoReal_sq : (TauCeti.wassersteinEDist 2 μ η).toReal ^ 2 =
        (TauCeti.transportCost (fun q : Eucl d × Eucl d ↦ edist q.1 q.2 ^ (2 : ℝ)) μ η).toReal := by
      rw [← htc_eq, ← Real.rpow_natCast, ENNReal.toReal_rpow]; norm_cast
    rw [htoReal_sq]
    have hlint_eq : ∀ {γ : Measure (Eucl d × Eucl d)}, TauCeti.IsCoupling γ μ η →
        (∫⁻ q, edist q.1 q.2 ^ (2 : ℝ) ∂γ) = ENNReal.ofReal (∫ q, ‖q.1 - q.2‖ ^ 2 ∂γ) := by
      intro γ hγ
      obtain ⟨h1, h2⟩ := memLp_fst_snd_of_coupling_local hμ hη hγ
      have hpt : (fun q : Eucl d × Eucl d ↦ edist q.1 q.2 ^ (2 : ℝ)) =
          fun q ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2) := funext fun q ↦ by
        rw [edist_dist, dist_eq_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hpt]
      have hsub_lp : MemLp (fun q : Eucl d × Eucl d ↦ q.1 - q.2) 2 γ := h1.sub h2
      exact (ofReal_integral_eq_lintegral_ofReal (hsub_lp.integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, μ.prod η, TauCeti.isCoupling_prod μ η, rfl⟩ ?_
      rintro _ ⟨γ, hγ, rfl⟩
      have hle := TauCeti.transportCost_le_lintegral hγ
        (fun q : Eucl d × Eucl d ↦ edist q.1 q.2 ^ (2 : ℝ))
      rw [hlint_eq hγ] at hle
      exact ((ENNReal.toReal_le_toReal htc_fin ENNReal.ofReal_ne_top).mpr hle).trans_eq
        (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _))
    · obtain ⟨γStar, hγStar, hopt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
        two_ne_zero (by simp) μ η ⟨μ.prod η, TauCeti.isCoupling_prod μ η⟩
      have hopt_tc : ∫⁻ q, edist q.1 q.2 ^ (2 : ℝ) ∂γStar =
          TauCeti.transportCost (fun q : Eucl d × Eucl d ↦ edist q.1 q.2 ^ (2 : ℝ)) μ η := by
        rw [← htc_eq, ← hopt, TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero (by simp)
          hed_meas.aemeasurable, ← ENNReal.rpow_mul, ENNReal.toReal_ofNat]
        norm_num
      have hval : ∫ q, ‖q.1 - q.2‖ ^ 2 ∂γStar =
          (TauCeti.transportCost
            (fun q : Eucl d × Eucl d ↦ edist q.1 q.2 ^ (2 : ℝ)) μ η).toReal := by
        rw [← hopt_tc, hlint_eq hγStar, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hval ▸ csInf_le ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
        ⟨γStar, hγStar, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ν, hν_S, rfl⟩ ?_
    rintro _ ⟨η, ⟨hη_prob, hη_lp, hη_cx⟩, rfl⟩
    let _ : IsProbabilityMeasure η := hη_prob
    dsimp only; rw [hW2_sq η hη_lp]
    refine le_csInf ⟨_, μ.prod η, TauCeti.isCoupling_prod μ η, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩; dsimp only
    have hγ_c : TauCeti.IsCoupling γ μ η := hγ
    let _ : IsProbabilityMeasure γ := hγ_c.isProbabilityMeasure
    obtain ⟨_, _, hm_lp, hm_mem_η⟩ := condMeanMap_memLp_and_convexOrder hη_lp hγ_c
    have hm_mem_ν : hm_lp.toLp (condMeanMap γ) ∈ admissibleMapSet μ ν :=
      mem_admissibleMapSet_iff.mpr ((mem_admissibleMapSet_iff.mp hm_mem_η).trans hη_cx)
    obtain ⟨π, hπ, hae_π⟩ := exists_coupling_condMeanMap_ae_eq hν hm_mem_ν
    obtain ⟨h1_γ, h2_γ⟩ := memLp_fst_snd_of_coupling_local hμ hη_lp hγ_c
    have hsub_γ : MemLp (fun q : Eucl d × Eucl d ↦ q.1 - q.2) 2 γ := h1_γ.sub h2_γ
    have hint_diff : Integrable (fun q : Eucl d × Eucl d ↦ ‖q.1 - q.2‖ ^ 2) γ :=
      hsub_γ.integrable_norm_pow two_ne_zero
    have hint_cp : Integrable (fun q : Eucl d × Eucl d ↦ ‖q.1 - q.2‖ ^ 2) (μ ⊗ₘ γ.condKernel) := by
      rwa [hγ_c.compProd_condKernel]
    have hdisint : ∫ q, ‖q.1 - q.2‖ ^ 2 ∂γ =
        ∫ x, (∫ z, ‖x - z‖ ^ 2 ∂(γ.condKernel x)) ∂μ := by
      have heq := Measure.integral_compProd hint_cp
      rwa [hγ_c.compProd_condKernel] at heq
    have hae_id : ∀ᵐ x ∂μ, Integrable (id : Eucl d → Eucl d) (γ.condKernel x) :=
      Measure.ae_integrable_of_integrable_comp
        (hγ_c.condKernel_comp.symm ▸ hη_lp.integrable one_le_two)
    have hae_sq : ∀ᵐ x ∂μ, Integrable (fun z ↦ ‖x - z‖ ^ 2) (γ.condKernel x) :=
      (Measure.integrable_compProd_iff hint_cp.aestronglyMeasurable).mp hint_cp |>.1
    have hsub_m : MemLp (fun x ↦ x - condMeanMap γ x) 2 μ := hμ.sub hm_lp
    have hle_jensen : ∫ x, ‖x - condMeanMap γ x‖ ^ 2 ∂μ ≤ ∫ q, ‖q.1 - q.2‖ ^ 2 ∂γ := by
      rw [hdisint]
      refine integral_mono_ae (hsub_m.integrable_norm_pow two_ne_zero)
        hint_cp.integral_compProd ?_
      filter_upwards [hae_id, hae_sq] with x hx_id hx_sq
      rw [condMeanMap_apply]
      have hconv_x : ConvexOn ℝ Set.univ (fun z : Eucl d ↦ ‖x - z‖ ^ 2) :=
        ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
          dsimp only
          have hsub : x - (a • z₁ + b • z₂) = a • (x - z₁) + b • (x - z₂) := by
            calc x - (a • z₁ + b • z₂) = (a + b) • x - (a • z₁ + b • z₂) := by rw [hab, one_smul]
              _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
          rw [hsub]; exact convexOn_norm_sq_local.2 (mem_univ _) (mem_univ _) ha hb hab⟩
      exact hconv_x.map_integral_le
        (by fun_prop : Continuous fun z : Eucl d ↦ ‖x - z‖ ^ 2).continuousOn
        isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _) hx_id hx_sq
    have hπ_eq : ∫ x, ‖x - condMeanMap π x‖ ^ 2 ∂μ = ∫ x, ‖x - condMeanMap γ x‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae_π, hm_lp.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [barycentricWOTCost_def]
    exact (csInf_le hcost_bdd ⟨π, hπ, rfl⟩).trans (hπ_eq.le.trans hle_jensen)
  · rw [barycentricWOTCost_def]
    refine le_csInf ⟨_, μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    obtain ⟨hm_adm, _, _⟩ := condMeanMap_memLp_and_convexOrder hν hπ
    obtain ⟨hm_meas, hm_lp, hm_cx⟩ := isAdmissibleMeanMap_iff.mp hm_adm
    let η : Measure (Eucl d) := μ.map (condMeanMap π)
    have _ : IsProbabilityMeasure η :=
      (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr inferInstance
    have hη_lp : MemLp (id : Eucl d → Eucl d) 2 η :=
      (memLp_map_measure_iff aestronglyMeasurable_id hm_meas.aemeasurable).mpr hm_lp
    have hW_le : (TauCeti.wassersteinEDist 2 μ η).toReal ^ 2 ≤
        ∫ x, ‖x - condMeanMap π x‖ ^ 2 ∂μ := by
      rw [hW2_sq η hη_lp]
      let g : Eucl d → Eucl d × Eucl d := fun x ↦ (x, condMeanMap π x)
      have hg_meas : Measurable g := measurable_id.prodMk hm_meas
      let γ : Measure (Eucl d × Eucl d) := μ.map g
      have hγ : TauCeti.IsCoupling γ μ η := ⟨by
        rw [Measure.fst, Measure.map_map measurable_fst hg_meas]
        exact Measure.map_id, by
        rw [Measure.snd, Measure.map_map measurable_snd hg_meas]; rfl⟩
      have hγ_int : ∫ q, ‖q.1 - q.2‖ ^ 2 ∂γ = ∫ x, ‖x - condMeanMap π x‖ ^ 2 ∂μ :=
        integral_map hg_meas.aemeasurable
          (by fun_prop : Continuous fun q : Eucl d × Eucl d ↦ ‖q.1 - q.2‖ ^ 2).aestronglyMeasurable
      exact hγ_int ▸ csInf_le
        ⟨0, by rintro _ ⟨γ', _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩ ⟨γ, hγ, rfl⟩
    exact (csInf_le hS_bdd ⟨η, ⟨inferInstance, hη_lp, hm_cx⟩, rfl⟩).trans hW_le

end Papers.arxiv_2608_25145

end
