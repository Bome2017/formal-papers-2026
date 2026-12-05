module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Santilli,
"When all parallel sets of a C^1-hypersurface are nowhere C^1-regular",
arXiv:2604.26764 (v1), https://arxiv.org/abs/2604.26764.
Original paper copyright (c) 2026 Mario Santilli, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.26764/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2604_26764.Defs

import PaperLib.Geometry.Euclidean.FedererReach
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Distance Calculus and Weak Continuity of the Metric Projection

This module develops the foundational differentiability, Lebesgue-nullity, weak-continuity, and
$C^1$-regularity properties of the Euclidean distance function `Metric.infDist · K` and the
multivalued metric projection `Metric.metricProjSet K` for a closed subset
$K \subseteq \mathbb{R}^n$:

- **Weak continuity of the metric projection**: compactness of bounded closed sets in
  $\mathbb{R}^n$ yields `IsWeaklyContinuousAt (Metric.metricProjSet K) a` at every
  $a \in \mathbb{R}^n$ whenever $K$ is closed and nonempty.
- **Fréchet differentiability and unit gradient on `Kᶜ`**: outside a nonempty closed set $K$,
  `Metric.infDist · K` is differentiable at $x \in \mathbb{R}^n \setminus K$ if and only if
  $x \in \mathrm{Unp}(K)$ (`exteriorUnpSet K`), with gradient
  $d(x, K)^{-1} (x - \pi_K(x))$ of Euclidean norm $1$.
- **Almost-everywhere uniqueness via Rademacher's theorem**: combining $1$-Lipschitzness of
  `Metric.infDist · K` with the exterior differentiability characterization yields
  $\mathscr{L}^n(\mathbb{R}^n \setminus (K \cup \mathrm{Unp}(K))) = 0$.
- **$C^1$ regularity on the interior**: continuity of `Metric.nearestPointProj K` on
  `Metric.unpSet K` makes `Metric.infDist · K` continuously differentiable (`ContDiffOn ℝ 1`) on
  every open subset of `exteriorUnpSet K`, and in particular on
  $\mathrm{Int}(\mathrm{Unp}(K) \setminus K)$.
- **Bundled basic lemma and 2D witnesses**: `infDist_and_metricProjSet_basic` packages all
  three parts together, accompanied by concrete positive and negative witnesses on
  $K = \{-e_0, e_0\} \subseteq \mathbb{R}^2$.

## Main declarations

- `isWeaklyContinuousAt_metricProjSet`: weak continuity of `Metric.metricProjSet K` at every
  point of $\mathbb{R}^n$ for closed nonempty $K$.
- `hasFDerivAt_infDist_of_mem_exteriorUnpSet`: explicit Fréchet derivative of
  `Metric.infDist · K` on `exteriorUnpSet K`.
- `gradient_infDist_of_mem_exteriorUnpSet`,
  `norm_gradient_infDist_eq_one_of_mem_exteriorUnpSet`: gradient formula and unit-norm
  identity on `exteriorUnpSet K`.
- `mem_exteriorUnpSet_of_differentiableAt_infDist`,
  `differentiableAt_infDist_iff_mem_exteriorUnpSet`,
  `norm_gradient_infDist_eq_one_of_differentiableAt`: converse uniqueness from
  differentiability on $K^c$, iff characterization, and unit gradient under differentiability.
- `volume_compl_union_exteriorUnpSet_eq_zero`: Lebesgue nullity of
  $\mathbb{R}^n \setminus (K \cup \mathrm{Unp}(K))$.
- `contDiffOn_infDist_of_isOpen_subset_exteriorUnpSet`,
  `contDiffOn_infDist_interior_exteriorUnpSet`: $C^1$ regularity on open subsets of
  `exteriorUnpSet K` and on $\mathrm{Int}(\mathrm{Unp}(K) \setminus K)$.
- `infDist_and_metricProjSet_basic`: bundled 3-part distance calculus theorem.
- `zero_notMem_exteriorUnpSet_pair_single`,
  `not_differentiableAt_infDist_pair_single_zero`,
  `single_two_mem_exteriorUnpSet_pair_single`: explicit planar witnesses for
  $\{-e_0, e_0\} \subseteq \mathbb{R}^2$.

## Source correspondence

- `Level_sets_that_are_nowhere_regular.tex` (`arXiv:2604.26764v1`):
  - Section 2, Lemma 2.4 (`\label{lem basic}`):
    - Part (1): `hasFDerivAt_infDist_of_mem_exteriorUnpSet`,
      `gradient_infDist_of_mem_exteriorUnpSet`,
      `norm_gradient_infDist_eq_one_of_mem_exteriorUnpSet`,
      `mem_exteriorUnpSet_of_differentiableAt_infDist`,
      `differentiableAt_infDist_iff_mem_exteriorUnpSet`,
      `norm_gradient_infDist_eq_one_of_differentiableAt`,
      `volume_compl_union_exteriorUnpSet_eq_zero`.
    - Part (2): `isWeaklyContinuousAt_metricProjSet`.
    - Part (3): `contDiffOn_infDist_of_isOpen_subset_exteriorUnpSet`,
      `contDiffOn_infDist_interior_exteriorUnpSet`.
    - Bundled statement: `infDist_and_metricProjSet_basic`.

## Formalization notes

Notes on tacit conventions in `arXiv:2604.26764v1`:
- In Lemma 2.4 (`\label{lem basic}`), the nonemptiness hypothesis `K.Nonempty` is tacit: for
  $K = \emptyset$, $\Pi_\emptyset(a) = \emptyset$ fails the nonemptiness clause of weak continuity
  (`IsWeaklyContinuousAt`) and
  $\mathbb{R}^n \setminus (\emptyset \cup \mathrm{Unp}(\emptyset)) = \mathbb{R}^n$ has infinite
  Lebesgue measure. Parts (1) and (2) therefore take `(hKne : K.Nonempty)` explicitly, whereas
  the $C^1$-regularity statements in part (3) hold for all closed $K$ since
  `exteriorUnpSet ∅ = ∅`.
-/

public section

namespace Papers.arxiv_2604_26764

open Filter Metric Set
open scoped Pointwise RealInnerProductSpace Topology

/-! ### Weak continuity of the metric projection -/

section WeakContinuityMetricProj

/-- For a nonempty closed subset $K \subseteq \mathbb{R}^n$, the multivalued metric projection
`Metric.metricProjSet K` is weakly continuous at every $a \in \mathbb{R}^n$. -/
theorem isWeaklyContinuousAt_metricProjSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty)
    (a : EuclideanSpace ℝ (Fin n)) :
    IsWeaklyContinuousAt (metricProjSet K) a := by
  rw [isWeaklyContinuousAt_iff]
  refine ⟨metricProjSet_nonempty hKne hK a, fun ε hε ↦ ?_⟩
  by_contra! hnot
  have hseq : ∀ k : ℕ, ∃ x p : EuclideanSpace ℝ (Fin n),
      ‖x - a‖ < ((k : ℝ) + 1)⁻¹ ∧ p ∈ metricProjSet K x ∧
        p ∉ metricProjSet K a + Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    intro k
    obtain ⟨x, hx_norm, hx_nsub⟩ := hnot (((k : ℝ) + 1)⁻¹) (by positivity)
    obtain ⟨p, hp_mem, hp_nmem⟩ := Set.not_subset.mp hx_nsub
    exact ⟨x, p, hx_norm, hp_mem, hp_nmem⟩
  choose x p hx_norm hp_proj hp_nmem using hseq
  obtain ⟨p₀, hp₀⟩ := metricProjSet_nonempty hKne hK a
  have hp₀_K : p₀ ∈ K := metricProjSet_subset K a hp₀
  set R : ℝ := 2 + dist a p₀
  have hp_ball : ∀ k : ℕ, p k ∈ Metric.closedBall a R := by
    intro k
    have hx1 : ‖x k - a‖ ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (hx_norm k).le.trans (inv_le_one_of_one_le₀ hk1)
    have hpk_le : dist (x k) (p k) ≤ dist (x k) p₀ :=
      (mem_metricProjSet_iff.mp (hp_proj k)).2 p₀ hp₀_K
    have h1 : dist a (p k) ≤ dist a (x k) + dist (x k) (p k) := dist_triangle a (x k) (p k)
    have h2 : dist (x k) p₀ ≤ dist (x k) a + dist a p₀ := dist_triangle (x k) a p₀
    have hax : dist a (x k) = ‖x k - a‖ := by rw [dist_comm, dist_eq_norm]
    have hxa : dist (x k) a = ‖x k - a‖ := dist_eq_norm _ _
    rw [Metric.mem_closedBall, dist_comm]
    linarith
  obtain ⟨pLim, -, φ, hφ_mono, hp_tend⟩ :=
    (isCompact_closedBall a R).tendsto_subseq hp_ball
  have hpLim_K : pLim ∈ K :=
    hK.mem_of_tendsto hp_tend
      (Eventually.of_forall fun k ↦ metricProjSet_subset K (x (φ k)) (hp_proj (φ k)))
  have hx_tend : Tendsto x atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hk_le : ((k : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by gcongr)
    exact (hx_norm k).trans_le (hk_le.trans hN.le)
  have hxφ_tend : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 a) :=
    hx_tend.comp hφ_mono.tendsto_atTop
  have hdist_tend : Tendsto (fun k ↦ dist (x (φ k)) (p (φ k))) atTop (𝓝 (dist a pLim)) :=
    hxφ_tend.dist hp_tend
  have hinf_tend : Tendsto (fun k ↦ infDist (x (φ k)) K) atTop (𝓝 (infDist a K)) :=
    ((continuous_infDist_pt K).tendsto a).comp hxφ_tend
  have hdist_eq : dist a pLim = infDist a K := by
    refine tendsto_nhds_unique hdist_tend (hinf_tend.congr fun k ↦ ?_)
    exact (mem_metricProjSet_iff_dist_eq_infDist.mp (hp_proj (φ k))).2.symm
  have hpLim_proj : pLim ∈ metricProjSet K a :=
    mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hpLim_K, hdist_eq⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_tend ε hε
  have hk : dist ((p ∘ φ) N) pLim < ε := hN N le_rfl
  have hmem : p (φ N) ∈ metricProjSet K a + Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    refine Set.mem_add.mpr ⟨pLim, hpLim_proj, p (φ N) - pLim, ?_, add_sub_cancel pLim (p (φ N))⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hk
  exact hp_nmem (φ N) hmem

end WeakContinuityMetricProj

/-! ### Differentiability and unit gradient of `infDist` on `Kᶜ` -/

section DistanceDifferentiability

/-- On `exteriorUnpSet K` for nonempty closed $K \subseteq \mathbb{R}^n$, the distance
function `Metric.infDist · K` is Fréchet differentiable at $x$ with derivative
`d(x, K)⁻¹ • innerSL ℝ (x - nearestPointProj K x)`. -/
theorem hasFDerivAt_infDist_of_mem_exteriorUnpSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ exteriorUnpSet K) :
    HasFDerivAt (fun y ↦ infDist y K)
      ((infDist x K)⁻¹ • innerSL ℝ (x - nearestPointProj K x)) x := by
  have hx_notMem : x ∉ K := notMem_of_mem_exteriorUnpSet hx
  have hx_unp : x ∈ unpSet K := mem_unpSet_of_mem_exteriorUnpSet hx
  have hd_pos : 0 < infDist x K := (hK.notMem_iff_infDist_pos hKne).mp hx_notMem
  have hd_sq_ne : infDist x K ^ 2 ≠ 0 := (pow_pos hd_pos 2).ne'
  have hsq : HasFDerivAt (fun y ↦ infDist y K ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - nearestPointProj K x)) x :=
    hasFDerivAt_infDist_sq hKne hK hx_unp
  have hsqrt := hsq.sqrt hd_sq_ne
  have hfun : (fun y ↦ √(infDist y K ^ 2)) = fun y ↦ infDist y K :=
    funext fun y ↦ Real.sqrt_sq infDist_nonneg
  have hderiv : (1 / (2 * √(infDist x K ^ 2))) • ((2 : ℝ) • innerSL ℝ (x - nearestPointProj K x)) =
      (infDist x K)⁻¹ • innerSL ℝ (x - nearestPointProj K x) := by
    rw [Real.sqrt_sq hd_pos.le, smul_smul]
    congr 1
    field_simp [hd_pos.ne']
  rw [hfun, hderiv] at hsqrt
  exact hsqrt

/-- On `exteriorUnpSet K` for nonempty closed $K \subseteq \mathbb{R}^n$, the gradient of
`Metric.infDist · K` at $x$ is `d(x, K)⁻¹ • (x - nearestPointProj K x)`. -/
theorem gradient_infDist_of_mem_exteriorUnpSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ exteriorUnpSet K) :
    gradient (fun y ↦ infDist y K) x = (infDist x K)⁻¹ • (x - nearestPointProj K x) := by
  have hgrad := (hasFDerivAt_infDist_of_mem_exteriorUnpSet hK hKne hx).hasGradientAt.gradient
  rw [hgrad]
  have hsymm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (innerSL ℝ (x - nearestPointProj K x)) = x - nearestPointProj K x := by
    rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_eq]
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [map_smul, hsymm]

/-- On `exteriorUnpSet K` for nonempty closed $K \subseteq \mathbb{R}^n$, the gradient of
`Metric.infDist · K` at $x$ has Euclidean norm $1$. -/
theorem norm_gradient_infDist_eq_one_of_mem_exteriorUnpSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ exteriorUnpSet K) :
    ‖gradient (fun y ↦ infDist y K) x‖ = 1 := by
  have hd_pos : 0 < infDist x K :=
    (hK.notMem_iff_infDist_pos hKne).mp (notMem_of_mem_exteriorUnpSet hx)
  rw [gradient_infDist_of_mem_exteriorUnpSet hK hKne hx, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_nearestPointProj_of_mem_exteriorUnpSet hx,
    inv_mul_cancel₀ hd_pos.ne']

/-- If $K \subseteq \mathbb{R}^n$ is closed and nonempty, $x \notin K$, and `Metric.infDist · K`
is differentiable at $x$, then $x \in \mathrm{Unp}(K)$ (`exteriorUnpSet K`). -/
theorem mem_exteriorUnpSet_of_differentiableAt_infDist {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K)
    (hd : DifferentiableAt ℝ (fun y ↦ infDist y K) x) :
    x ∈ exteriorUnpSet K := by
  set r : ℝ := infDist x K
  set g : EuclideanSpace ℝ (Fin n) := gradient (fun y ↦ infDist y K) x
  have hr_pos : 0 < r := (hK.notMem_iff_infDist_pos hKne).mp hx
  have hg_norm : ‖g‖ ≤ 1 := by
    have hfderiv_norm : ‖fderiv ℝ (fun y ↦ infDist y K) x‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitz_infDist_pt K)
    have hdual : ‖g‖ = ‖fderiv ℝ (fun y ↦ infDist y K) x‖ := by
      rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map, toDual_gradient]
    rwa [hdual]
  have hproj_eq : ∀ p ∈ metricProjSet K x, p = x - r • g := by
    intro p hp
    have hpK : p ∈ K := metricProjSet_subset K x hp
    have hxp_dist : ‖x - p‖ = r := by
      rw [← dist_eq_norm]
      exact (mem_metricProjSet_iff_dist_eq_infDist.mp hp).2
    set u : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x - p)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hxp_dist,
        inv_mul_cancel₀ hr_pos.ne']
    have hray : ∀ t ∈ Icc (0 : ℝ) r, infDist (x - t • u) K = r - t := by
      intro t ht
      have hsub_p : (x - t • u) - p = (r - t) • u := by
        have hxp : x - p = r • u := by
          rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        calc
          (x - t • u) - p = (x - p) - t • u := by abel
          _ = r • u - t • u := by rw [hxp]
          _ = (r - t) • u := (sub_smul r t u).symm
      have hupper : infDist (x - t • u) K ≤ r - t := by
        refine (infDist_le_dist_of_mem hpK).trans_eq ?_
        rw [dist_eq_norm, hsub_p, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      have hlower : r - t ≤ infDist (x - t • u) K := by
        have htri : r ≤ infDist (x - t • u) K + dist x (x - t • u) :=
          infDist_le_infDist_add_dist
        have hdist_xt : dist x (x - t • u) = t := by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, hu_norm, mul_one,
            Real.norm_of_nonneg ht.1]
        linarith
      exact le_antisymm hupper hlower
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x - t • u
    have hγ_deriv : HasDerivAt γ (-u) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (-u)) ((1 : ℝ) • (-u)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (-u)).const_add x
      simpa [γ, sub_eq_add_neg, smul_neg] using h1
    have hcomp : HasDerivAt (fun t ↦ infDist (γ t) K)
        ((fderiv ℝ (fun y ↦ infDist y K) x) (-u)) 0 := by
      have hfd : HasFDerivAt (fun y ↦ infDist y K) (fderiv ℝ (fun y ↦ infDist y K) x) (γ 0) := by
        simpa [γ] using hd.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ_deriv
    have h1 : HasDerivWithinAt (fun t ↦ r - t) (-⟪g, u⟫) (Icc 0 r) 0 := by
      have hwithin := hcomp.hasDerivWithinAt (s := Icc 0 r)
      have hcongr : ∀ t ∈ Icc (0 : ℝ) r, r - t = infDist (γ t) K := fun t ht ↦ (hray t ht).symm
      have h0 : r - 0 = infDist (γ 0) K := hray 0 (left_mem_Icc.mpr hr_pos.le) |>.symm
      have hres := hwithin.congr hcongr h0
      simpa [g, inner_gradient_left, map_neg] using hres
    have h2 : HasDerivWithinAt (fun t ↦ r - t) (-1 : ℝ) (Icc 0 r) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_sub r).hasDerivWithinAt
    have huniq : -⟪g, u⟫ = -1 := by
      simpa using (uniqueDiffOn_Icc hr_pos).eq (left_mem_Icc.mpr hr_pos.le) h1 h2
    have hinner : ⟪g, u⟫ = 1 := by linarith
    have hsq : ‖g - u‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hu_norm, hinner]
      nlinarith [norm_nonneg g]
    have hgu : g = u := by
      have hnorm0 : ‖g - u‖ = 0 := by nlinarith [norm_nonneg (g - u), sq_nonneg ‖g - u‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hxp : x - p = r • u := by
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    calc
      p = x - (x - p) := by abel
      _ = x - r • u := by rw [hxp]
      _ = x - r • g := by rw [hgu]
  obtain ⟨p₀, hp₀⟩ := metricProjSet_nonempty hKne hK x
  refine mem_exteriorUnpSet_iff.mpr ⟨hx, p₀, hp₀, fun q hq ↦ ?_⟩
  rw [hproj_eq q hq, hproj_eq p₀ hp₀]

/-- For a nonempty closed subset $K \subseteq \mathbb{R}^n$ and $x \notin K$,
`Metric.infDist · K` is differentiable at $x$ if and only if $x \in \mathrm{Unp}(K)$
(`exteriorUnpSet K`). -/
theorem differentiableAt_infDist_iff_mem_exteriorUnpSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) :
    DifferentiableAt ℝ (fun y ↦ infDist y K) x ↔ x ∈ exteriorUnpSet K :=
  ⟨mem_exteriorUnpSet_of_differentiableAt_infDist hK hKne hx,
    fun h ↦ (hasFDerivAt_infDist_of_mem_exteriorUnpSet hK hKne h).differentiableAt⟩

/-- If $K \subseteq \mathbb{R}^n$ is closed and nonempty, $x \notin K$, and `Metric.infDist · K`
is differentiable at $x$, then $\lVert \nabla d(\cdot, K)(x) \rVert = 1$. -/
theorem norm_gradient_infDist_eq_one_of_differentiableAt {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K)
    (hd : DifferentiableAt ℝ (fun y ↦ infDist y K) x) :
    ‖gradient (fun y ↦ infDist y K) x‖ = 1 :=
  norm_gradient_infDist_eq_one_of_mem_exteriorUnpSet hK hKne
    ((differentiableAt_infDist_iff_mem_exteriorUnpSet hK hKne hx).mp hd)

end DistanceDifferentiability

/-! ### Lebesgue nullity of the exterior non-differentiability locus -/

section MeasureNullity

/-- For any nonempty closed subset $K \subseteq \mathbb{R}^n$, the set
$\mathbb{R}^n \setminus (K \cup \mathrm{Unp}(K))$ has Lebesgue measure zero. -/
theorem volume_compl_union_exteriorUnpSet_eq_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty) :
    MeasureTheory.volume ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) \
      (K ∪ exteriorUnpSet K)) = 0 := by
  have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ (fun y ↦ infDist y K) x :=
    (lipschitz_infDist_pt K).ae_differentiableAt
  rw [MeasureTheory.ae_iff] at hae
  refine MeasureTheory.measure_mono_null (fun x hx ↦ ?_) hae
  obtain ⟨-, hx_not⟩ := hx
  rw [Set.mem_union, not_or] at hx_not
  exact fun hd ↦ hx_not.2 ((differentiableAt_infDist_iff_mem_exteriorUnpSet hK hKne hx_not.1).mp hd)

end MeasureNullity

/-! ### Continuous differentiability on open subsets of `exteriorUnpSet K` -/

section ContDiffRegularity

/-- For any closed subset $K \subseteq \mathbb{R}^n$, `Metric.infDist · K` is continuously
differentiable (`ContDiffOn ℝ 1`) on every open subset $U \subseteq \mathrm{Unp}(K)$
(`exteriorUnpSet K`). -/
theorem contDiffOn_infDist_of_isOpen_subset_exteriorUnpSet {n : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hU : IsOpen U)
    (hsub : U ⊆ exteriorUnpSet K) :
    ContDiffOn ℝ 1 (fun y ↦ infDist y K) U := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [exteriorUnpSet_empty, Set.subset_empty_iff] at hsub
    subst hsub
    exact contDiffOn_empty
  · rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx ↦
      (hasFDerivAt_infDist_of_mem_exteriorUnpSet hK hKne (hsub hx)).differentiableAt
        |>.differentiableWithinAt,
      fun hω ↦ False.elim (by cases hω), ?_⟩
    rw [contDiffOn_zero]
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      fun y ↦ (infDist y K)⁻¹ • innerSL ℝ (y - nearestPointProj K y)
    have hg_cont : ContinuousOn g U := by
      intro y hy
      have hy_ext : y ∈ exteriorUnpSet K := hsub hy
      have hy_notMem : y ∉ K := notMem_of_mem_exteriorUnpSet hy_ext
      have hy_pos : 0 < infDist y K := (hK.notMem_iff_infDist_pos hKne).mp hy_notMem
      have hinv : ContinuousAt (fun z ↦ (infDist z K)⁻¹) y :=
        (continuous_infDist_pt K).continuousAt.inv₀ hy_pos.ne'
      have hproj : ContinuousAt (nearestPointProj K) y :=
        continuousAt_nearestPointProj hKne hK (mem_unpSet_of_mem_exteriorUnpSet hy_ext)
      have hvec : ContinuousAt (fun z ↦ innerSL ℝ (z - nearestPointProj K z)) y :=
        (innerSL ℝ).continuous.continuousAt.comp (continuousAt_id.sub hproj)
      exact (hinv.smul hvec).continuousWithinAt
    refine hg_cont.congr fun y hy ↦ ?_
    exact (hasFDerivAt_infDist_of_mem_exteriorUnpSet hK hKne (hsub hy)).fderiv

/-- For any closed subset $K \subseteq \mathbb{R}^n$, `Metric.infDist · K` is continuously
differentiable (`ContDiffOn ℝ 1`) on $\mathrm{Int}(\mathrm{Unp}(K) \setminus K)$. -/
theorem contDiffOn_infDist_interior_exteriorUnpSet {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) :
    ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ infDist y K)
      (interior (exteriorUnpSet K \ K)) :=
  contDiffOn_infDist_of_isOpen_subset_exteriorUnpSet hK isOpen_interior
    (interior_subset.trans sdiff_subset)

end ContDiffRegularity

/-! ### Bundled basic lemma and 2D witnesses -/

section BundledAndWitnesses

/-- Bundled differentiability, Lebesgue-nullity, weak-continuity, and $C^1$-regularity properties
of `Metric.infDist · K` and `Metric.metricProjSet K` for any nonempty closed subset
$K \subseteq \mathbb{R}^n$. -/
theorem infDist_and_metricProjSet_basic {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hKne : K.Nonempty) :
    ((∀ x ∉ K,
        (DifferentiableAt ℝ (fun y ↦ infDist y K) x ↔ x ∈ exteriorUnpSet K) ∧
          (x ∈ exteriorUnpSet K → ‖gradient (fun y ↦ infDist y K) x‖ = 1)) ∧
      MeasureTheory.volume ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) \
        (K ∪ exteriorUnpSet K)) = 0) ∧
    (∀ a : EuclideanSpace ℝ (Fin n), IsWeaklyContinuousAt (metricProjSet K) a) ∧
    ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ infDist y K)
      (interior (exteriorUnpSet K \ K)) :=
  ⟨⟨fun _ hx ↦ ⟨differentiableAt_infDist_iff_mem_exteriorUnpSet hK hKne hx,
        norm_gradient_infDist_eq_one_of_mem_exteriorUnpSet hK hKne⟩,
      volume_compl_union_exteriorUnpSet_eq_zero hK hKne⟩,
    isWeaklyContinuousAt_metricProjSet hK hKne,
    contDiffOn_infDist_interior_exteriorUnpSet hK⟩

private lemma pair_single_isClosed :
    IsClosed ({-PiLp.single 2 (0 : Fin 2) (1 : ℝ), PiLp.single 2 (0 : Fin 2) (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
  ((Set.finite_singleton _).insert _).isClosed

private lemma pair_single_nonempty :
    ({-PiLp.single 2 (0 : Fin 2) (1 : ℝ), PiLp.single 2 (0 : Fin 2) (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨PiLp.single 2 (0 : Fin 2) (1 : ℝ), by simp⟩

private lemma zero_notMem_pair_single :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      ({-PiLp.single 2 (0 : Fin 2) (1 : ℝ), PiLp.single 2 (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro (h | h)
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0

/-- Negative 2D witness: for $K = \{-e_0, e_0\} \subseteq \mathbb{R}^2$, the origin does not
belong to `exteriorUnpSet K`. -/
theorem zero_notMem_exteriorUnpSet_pair_single :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      exteriorUnpSet ({-PiLp.single 2 (0 : Fin 2) (1 : ℝ), PiLp.single 2 (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {-e₀, e₀}
  intro hx
  obtain ⟨-, p, -, huniq⟩ := mem_exteriorUnpSet_iff.mp hx
  have hnorm_e₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hp_neg : -e₀ ∈ metricProjSet K 0 := by
    refine mem_metricProjSet_iff.mpr ⟨by simp [K], fun q hq ↦ ?_⟩
    rcases hq with rfl | rfl <;> simp [dist_eq_norm, hnorm_e₀]
  have hp_pos : e₀ ∈ metricProjSet K 0 := by
    refine mem_metricProjSet_iff.mpr ⟨by simp [K], fun q hq ↦ ?_⟩
    rcases hq with rfl | rfl <;> simp [dist_eq_norm, hnorm_e₀]
  have heq : -e₀ = e₀ := (huniq (-e₀) hp_neg).trans (huniq e₀ hp_pos).symm
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [e₀] at h0
  norm_num at h0

/-- Negative 2D differentiability witness: for $K = \{-e_0, e_0\} \subseteq \mathbb{R}^2$, the
distance function `Metric.infDist · K` is not differentiable at the origin. -/
theorem not_differentiableAt_infDist_pair_single_zero :
    ¬ DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        infDist y {-PiLp.single 2 (0 : Fin 2) (1 : ℝ), PiLp.single 2 (0 : Fin 2) (1 : ℝ)}) 0 := by
  intro hd
  exact zero_notMem_exteriorUnpSet_pair_single
    ((differentiableAt_infDist_iff_mem_exteriorUnpSet
      pair_single_isClosed pair_single_nonempty zero_notMem_pair_single).mp hd)

/-- Positive 2D witness: for $K = \{-e_0, e_0\} \subseteq \mathbb{R}^2$, the point $2 e_0$ belongs
to `exteriorUnpSet K`. -/
theorem single_two_mem_exteriorUnpSet_pair_single :
    PiLp.single 2 (0 : Fin 2) (2 : ℝ) ∈
      exteriorUnpSet ({-PiLp.single 2 (0 : Fin 2) (1 : ℝ), PiLp.single 2 (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  set x : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (2 : ℝ)
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {-e₀, e₀}
  have hx_notMem : x ∉ K := by
    rintro (h | h)
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp only [x, e₀, PiLp.neg_apply, PiLp.single_eq_same] at h0
      linarith
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp only [x, e₀, PiLp.single_eq_same] at h0
      linarith
  have hdist_pos : dist x e₀ = 1 := by
    have hsq : ‖x - e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x, e₀]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x - e₀)]
  have hdist_neg : dist x (-e₀) = 3 := by
    have hsq : ‖x - (-e₀)‖ ^ 2 = 9 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x, e₀]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x - (-e₀))]
  refine mem_exteriorUnpSet_iff.mpr ⟨hx_notMem, e₀, ?_, fun q hq ↦ ?_⟩
  · refine mem_metricProjSet_iff.mpr ⟨by simp [K], fun q hq ↦ ?_⟩
    rcases hq with rfl | rfl
    · rw [hdist_pos, hdist_neg]; norm_num
    · rw [hdist_pos]
  · obtain ⟨hqK, hq_min⟩ := mem_metricProjSet_iff.mp hq
    rcases hqK with rfl | rfl
    · have hle := hq_min e₀ (by simp [K])
      rw [hdist_neg, hdist_pos] at hle
      norm_num at hle
    · rfl

end BundledAndWitnesses

end Papers.arxiv_2604_26764

end
