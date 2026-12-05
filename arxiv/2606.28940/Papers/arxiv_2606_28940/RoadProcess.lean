module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import PaperLib.Probability.RandomMeasure.CoxProcess
public import PaperLib.Probability.StochasticGeometry.BooleanModel
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.Analysis.Convex.Basic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Road Network Model: Embeddings, MPLP, Line-Hitting Counts, and Partition Tuples

This module formalizes Section I of `arXiv:2606.28940v1`:

1. **Line coordinate embeddings & Manhattan Poisson Line Process (Definition 1)**:
   1D-to-2D embeddings $\mathcal{T}_{\mathsf{x}}, \mathcal{T}_{\mathsf{y}}$, road orientation
   space $\{\mathsf{horiz}, \mathsf{vert}\}$, horizontal and vertical line collections
   $\Phi_{\mathrm{h}}, \Phi_{\mathrm{v}}$, orthogonal axis projections
   $\mathsf{P}_y(K), \mathsf{P}_x(K)$ bridged to `ProbabilityTheory.hittingLocus`, measurability
   and finite volume for bounded convex sets, Poisson hitting-count laws, and canonical
   `poissonLaw` inhabitation.
2. **MPLP-PPP point-set model (Definition 2)**:
   line-embedded 1D Poisson processes and the planar vehicle union $\Psi = \Psi_{\mathrm{h}} \cup
   \Psi_{\mathrm{v}}$.
3. **Faà di Bruno partition index set $\mathrm{N}_k$**:
   finite set `partitionTuples k` of tuples satisfying $\sum_{i=1}^k i\, b_i = k$ and explicit
   evaluations for $k = 0, 1, 2$.

## Main declarations

- `Papers.arxiv_2606_28940.horizEmbed`, `Papers.arxiv_2606_28940.vertEmbed`,
  `Papers.arxiv_2606_28940.RoadOrientation`, `Papers.arxiv_2606_28940.roadEmbed`,
  `Papers.arxiv_2606_28940.horizLine`, `Papers.arxiv_2606_28940.vertLine`,
  `Papers.arxiv_2606_28940.mplpRoadNetwork`,
  `Papers.arxiv_2606_28940.hasLaw_mplp_horizLine_hits_of_convex`,
  `Papers.arxiv_2606_28940.hasLaw_mplp_vertLine_hits_of_convex`,
  `Papers.arxiv_2606_28940.hasLaw_mplp_totalLine_hits`,
  `Papers.arxiv_2606_28940.exists_mplp_roadProcess`:
  Definition 1 (MPLP) and its canonical stochastic realization.
- `Papers.arxiv_2606_28940.mplpHorizVehicles`, `Papers.arxiv_2606_28940.mplpVertVehicles`,
  `Papers.arxiv_2606_28940.mplpVehicleProcess`,
  `Papers.arxiv_2606_28940.isPoissonRandomMeasure_map_horizEmbed`,
  `Papers.arxiv_2606_28940.isPoissonRandomMeasure_map_vertEmbed`:
  Definition 2 (MPLP-PPP) embeddings.
- `Papers.arxiv_2606_28940.partitionTuples`:
  Faà di Bruno partition index set $\mathrm{N}_k$.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section I, lines 223–236 ($\mathcal{T}_{\mathsf{x}}, \mathcal{T}_{\mathsf{y}}$, $\mathrm{N}_k$),
  lines 281–297 (Definition 1: MPLP), lines 298–320 (Definition 2: MPLP-PPP).

## Formalization Notes

None in Section I.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Section I: Coordinate embeddings, road lines, and projections -/

/-- Horizontal line coordinate embedding $\mathcal{T}_{\mathsf{x}}(x) = (x, \rho)$ mapping a 1D
coordinate $x \in \mathbb{R}$ onto the horizontal line at signed ordinate $\rho \in \mathbb{R}$. -/
def horizEmbed (ρ x : ℝ) : ℝ × ℝ :=
  (x, ρ)

/-- Defining equation for `horizEmbed`. -/
theorem horizEmbed_def (ρ x : ℝ) : horizEmbed ρ x = (x, ρ) := (rfl)

@[simp, grind =]
theorem horizEmbed_fst (ρ x : ℝ) : (horizEmbed ρ x).1 = x := (rfl)

@[simp, grind =]
theorem horizEmbed_snd (ρ x : ℝ) : (horizEmbed ρ x).2 = ρ := (rfl)

/-- The horizontal embedding `horizEmbed ρ` is continuous. -/
@[fun_prop]
theorem continuous_horizEmbed (ρ : ℝ) : Continuous (horizEmbed ρ) :=
  continuous_id.prodMk continuous_const

/-- The horizontal embedding `horizEmbed ρ` is measurable. -/
@[fun_prop]
theorem measurable_horizEmbed (ρ : ℝ) : Measurable (horizEmbed ρ) :=
  (continuous_horizEmbed ρ).measurable

/-- The horizontal embedding `horizEmbed ρ` is injective. -/
theorem injective_horizEmbed (ρ : ℝ) : Injective (horizEmbed ρ) := by
  intro _ _ h
  exact congrArg Prod.fst h

/-- Vertical line coordinate embedding $\mathcal{T}_{\mathsf{y}}(y) = (\rho, y)$ mapping a 1D
coordinate $y \in \mathbb{R}$ onto the vertical line at signed abscissa $\rho \in \mathbb{R}$. -/
def vertEmbed (ρ y : ℝ) : ℝ × ℝ :=
  (ρ, y)

/-- Defining equation for `vertEmbed`. -/
theorem vertEmbed_def (ρ y : ℝ) : vertEmbed ρ y = (ρ, y) := (rfl)

@[simp, grind =]
theorem vertEmbed_fst (ρ y : ℝ) : (vertEmbed ρ y).1 = ρ := (rfl)

@[simp, grind =]
theorem vertEmbed_snd (ρ y : ℝ) : (vertEmbed ρ y).2 = y := (rfl)

/-- The vertical embedding `vertEmbed ρ` is continuous. -/
@[fun_prop]
theorem continuous_vertEmbed (ρ : ℝ) : Continuous (vertEmbed ρ) :=
  continuous_const.prodMk continuous_id

/-- The vertical embedding `vertEmbed ρ` is measurable. -/
@[fun_prop]
theorem measurable_vertEmbed (ρ : ℝ) : Measurable (vertEmbed ρ) :=
  (continuous_vertEmbed ρ).measurable

/-- The vertical embedding `vertEmbed ρ` is injective. -/
theorem injective_vertEmbed (ρ : ℝ) : Injective (vertEmbed ρ) := by
  intro _ _ h
  exact congrArg Prod.snd h

/-- Orientation index $\{0, \pi/2\}$ of a Manhattan road line. -/
inductive RoadOrientation : Type
  | horiz
  | vert
  deriving DecidableEq, Repr

instance : Fintype RoadOrientation :=
  ⟨{.horiz, .vert}, fun d ↦ by cases d <;> simp⟩

instance : MeasurableSpace RoadOrientation := ⊤

instance : MeasurableSingletonClass RoadOrientation := ⟨fun _ ↦ trivial⟩

/-- Unified 1D-to-2D road coordinate embedding indexed by base position and orientation
`(ρ, dir) : ℝ × RoadOrientation`. -/
def roadEmbed (r : ℝ × RoadOrientation) (t : ℝ) : ℝ × ℝ :=
  match r.2 with
  | .horiz => horizEmbed r.1 t
  | .vert => vertEmbed r.1 t

/-- Defining equation for `roadEmbed` on horizontal roads. -/
@[simp, grind =]
theorem roadEmbed_horiz (ρ t : ℝ) : roadEmbed (ρ, .horiz) t = horizEmbed ρ t := (rfl)

/-- Defining equation for `roadEmbed` on vertical roads. -/
@[simp, grind =]
theorem roadEmbed_vert (ρ t : ℝ) : roadEmbed (ρ, .vert) t = vertEmbed ρ t := (rfl)

/-- The unified road embedding `Function.uncurry roadEmbed` is measurable. -/
@[fun_prop]
theorem measurable_uncurry_roadEmbed : Measurable (Function.uncurry roadEmbed) := by
  have heq : Function.uncurry roadEmbed = fun p : (ℝ × RoadOrientation) × ℝ ↦
      if p.1.2 = .horiz then (p.2, p.1.1) else (p.1.1, p.2) := by
    ext ⟨⟨ρ, d⟩, t⟩ <;> cases d <;> rfl
  rw [heq]
  have hs : MeasurableSet {p : (ℝ × RoadOrientation) × ℝ | p.1.2 = .horiz} :=
    (measurable_snd.comp measurable_fst) (MeasurableSet.singleton RoadOrientation.horiz)
  exact Measurable.ite hs
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

/-- The horizontal line in $\mathbb{R}^2$ at signed ordinate $\rho \in \mathbb{R}$. -/
def horizLine (ρ : ℝ) : Set (ℝ × ℝ) :=
  Set.range (horizEmbed ρ)

/-- Defining equation for `horizLine`. -/
theorem horizLine_def (ρ : ℝ) : horizLine ρ = Set.range (horizEmbed ρ) := (rfl)

/-- A point $p \in \mathbb{R}^2$ belongs to `horizLine ρ` iff its second coordinate is $\rho$. -/
@[simp, grind =]
theorem mem_horizLine_iff {ρ : ℝ} {p : ℝ × ℝ} : p ∈ horizLine ρ ↔ p.2 = ρ := by
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro hp; exact ⟨p.1, Prod.ext rfl hp.symm⟩

/-- The vertical line in $\mathbb{R}^2$ at signed abscissa $\rho \in \mathbb{R}$. -/
def vertLine (ρ : ℝ) : Set (ℝ × ℝ) :=
  Set.range (vertEmbed ρ)

/-- Defining equation for `vertLine`. -/
theorem vertLine_def (ρ : ℝ) : vertLine ρ = Set.range (vertEmbed ρ) := (rfl)

/-- A point $p \in \mathbb{R}^2$ belongs to `vertLine ρ` iff its first coordinate is $\rho$. -/
@[simp, grind =]
theorem mem_vertLine_iff {ρ : ℝ} {p : ℝ × ℝ} : p ∈ vertLine ρ ↔ p.1 = ρ := by
  constructor
  · rintro ⟨y, rfl⟩; rfl
  · intro hp; exact ⟨p.2, Prod.ext hp.symm rfl⟩

/-- Line in $\mathbb{R}^2$ generated by a pair `(ρ, dir) : ℝ × RoadOrientation`. -/
def roadLine (r : ℝ × RoadOrientation) : Set (ℝ × ℝ) :=
  Set.range (roadEmbed r)

/-- Defining equation for `roadLine` on horizontal lines. -/
@[simp, grind =]
theorem roadLine_horiz (ρ : ℝ) : roadLine (ρ, .horiz) = horizLine ρ := (rfl)

/-- Defining equation for `roadLine` on vertical lines. -/
@[simp, grind =]
theorem roadLine_vert (ρ : ℝ) : roadLine (ρ, .vert) = vertLine ρ := (rfl)

/-- Union of horizontal lines $\Phi_{\mathrm{h}}$ generated by 1D ordinate set $\Phi_h$. -/
def mplpHorizLines (Φh : Set ℝ) : Set (ℝ × ℝ) :=
  ⋃ ρ ∈ Φh, horizLine ρ

/-- Defining equation for `mplpHorizLines`. -/
theorem mplpHorizLines_def (Φh : Set ℝ) : mplpHorizLines Φh = ⋃ ρ ∈ Φh, horizLine ρ := (rfl)

@[simp, grind =]
theorem mem_mplpHorizLines_iff {Φh : Set ℝ} {p : ℝ × ℝ} :
    p ∈ mplpHorizLines Φh ↔ p.2 ∈ Φh := by
  simp [mplpHorizLines_def]

/-- Union of vertical lines $\Phi_{\mathrm{v}}$ generated by 1D abscissa set $\Phi_v$. -/
def mplpVertLines (Φv : Set ℝ) : Set (ℝ × ℝ) :=
  ⋃ ρ ∈ Φv, vertLine ρ

/-- Defining equation for `mplpVertLines`. -/
theorem mplpVertLines_def (Φv : Set ℝ) : mplpVertLines Φv = ⋃ ρ ∈ Φv, vertLine ρ := (rfl)

@[simp, grind =]
theorem mem_mplpVertLines_iff {Φv : Set ℝ} {p : ℝ × ℝ} :
    p ∈ mplpVertLines Φv ↔ p.1 ∈ Φv := by
  simp [mplpVertLines_def]

/-- Manhattan Poisson Line Process (MPLP): the union
$\Phi_\ell = \Phi_{\mathrm{h}} \cup \Phi_{\mathrm{v}}$ of horizontal and vertical lines
in $\mathbb{R}^2$ generated by 1D line coordinate sets $\Phi_h, \Phi_v$. -/
def mplpRoadNetwork (Φh Φv : Set ℝ) : Set (ℝ × ℝ) :=
  mplpHorizLines Φh ∪ mplpVertLines Φv

/-- Defining equation for `mplpRoadNetwork`. -/
theorem mplpRoadNetwork_def (Φh Φv : Set ℝ) :
    mplpRoadNetwork Φh Φv = mplpHorizLines Φh ∪ mplpVertLines Φv := (rfl)

@[simp, grind =]
theorem mem_mplpRoadNetwork_iff {Φh Φv : Set ℝ} {p : ℝ × ℝ} :
    p ∈ mplpRoadNetwork Φh Φv ↔ p.2 ∈ Φh ∨ p.1 ∈ Φv := by
  simp [mplpRoadNetwork_def]

/-- Projection of a planar region $K \subseteq \mathbb{R}^2$ onto the $\mathsf{y}$-axis. -/
def yProj (K : Set (ℝ × ℝ)) : Set ℝ :=
  Prod.snd '' K

/-- Defining equation for `yProj`. -/
theorem yProj_def (K : Set (ℝ × ℝ)) : yProj K = Prod.snd '' K := (rfl)

/-- Projection of a planar region $K \subseteq \mathbb{R}^2$ onto the $\mathsf{x}$-axis. -/
def xProj (K : Set (ℝ × ℝ)) : Set ℝ :=
  Prod.fst '' K

/-- Defining equation for `xProj`. -/
theorem xProj_def (K : Set (ℝ × ℝ)) : xProj K = Prod.fst '' K := (rfl)

/-- The hitting locus of `horizLine` against a region $K \subseteq \mathbb{R}^2$ equals
`yProj K`. -/
@[simp, grind =]
theorem hittingLocus_horizLine (K : Set (ℝ × ℝ)) :
    ProbabilityTheory.hittingLocus horizLine K = yProj K := by
  ext ρ
  simp only [ProbabilityTheory.mem_hittingLocus_iff, Set.Nonempty, mem_inter_iff,
    mem_horizLine_iff, yProj_def, mem_image]
  exact ⟨fun ⟨p, hρ, hpK⟩ ↦ ⟨p, hpK, hρ⟩, fun ⟨p, hpK, hρ⟩ ↦ ⟨p, hρ, hpK⟩⟩

/-- The hitting locus of `vertLine` against a region $K \subseteq \mathbb{R}^2$ equals
`xProj K`. -/
@[simp, grind =]
theorem hittingLocus_vertLine (K : Set (ℝ × ℝ)) :
    ProbabilityTheory.hittingLocus vertLine K = xProj K := by
  ext ρ
  simp only [ProbabilityTheory.mem_hittingLocus_iff, Set.Nonempty, mem_inter_iff,
    mem_vertLine_iff, xProj_def, mem_image]
  exact ⟨fun ⟨p, hρ, hpK⟩ ↦ ⟨p, hpK, hρ⟩, fun ⟨p, hpK, hρ⟩ ↦ ⟨p, hρ, hpK⟩⟩

/-- The $\mathsf{y}$-axis projection of a convex planar region is convex. -/
theorem convex_yProj {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) : Convex ℝ (yProj K) :=
  hK.linear_image (LinearMap.snd ℝ ℝ ℝ)

/-- The $\mathsf{x}$-axis projection of a convex planar region is convex. -/
theorem convex_xProj {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) : Convex ℝ (xProj K) :=
  hK.linear_image (LinearMap.fst ℝ ℝ ℝ)

/-- Every convex planar region has measurable $\mathsf{y}$-projection. -/
theorem measurableSet_yProj_of_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) :
    MeasurableSet (yProj K) :=
  (convex_iff_ordConnected.mp (convex_yProj hK)).measurableSet

/-- Every convex planar region has measurable $\mathsf{x}$-projection. -/
theorem measurableSet_xProj_of_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) :
    MeasurableSet (xProj K) :=
  (convex_iff_ordConnected.mp (convex_xProj hK)).measurableSet

/-- Every bounded planar region has finite-volume $\mathsf{y}$-projection. -/
theorem isBounded_volume_yProj_lt_top {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K) :
    volume (yProj K) < ∞ := by
  obtain ⟨R, hKR⟩ := hK.subset_closedBall (0 : ℝ × ℝ)
  have hsub : yProj K ⊆ Icc (-R) R := by
    rintro y ⟨p, hp, rfl⟩
    have hnorm : ‖p.2‖ ≤ R := (norm_snd_le p).trans (mem_closedBall_zero_iff.mp (hKR hp))
    rw [Real.norm_eq_abs, abs_le] at hnorm
    exact hnorm
  exact (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- Every bounded planar region has finite-volume $\mathsf{x}$-projection. -/
theorem isBounded_volume_xProj_lt_top {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K) :
    volume (xProj K) < ∞ := by
  obtain ⟨R, hKR⟩ := hK.subset_closedBall (0 : ℝ × ℝ)
  have hsub : xProj K ⊆ Icc (-R) R := by
    rintro x ⟨p, hp, rfl⟩
    have hnorm : ‖p.1‖ ≤ R := (norm_fst_le p).trans (mem_closedBall_zero_iff.mp (hKR hp))
    rw [Real.norm_eq_abs, abs_le] at hnorm
    exact hnorm
  exact (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-! ### Definition 1: MPLP Poisson line-intersection count distributions & realization -/

/-- Sigma-finiteness of `c • volume` on `ℝ` for every `c : ℝ≥0`. -/
theorem sigmaFinite_nnreal_smul_volume (c : ℝ≥0) :
    SigmaFinite ((c : ℝ≥0∞) • (volume : Measure ℝ)) := by
  refine ⟨⟨{
    set := fun n : ℕ ↦ Icc (-(n : ℝ)) n
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [smul_apply, smul_eq_mul, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
    spanning := by
      rw [iUnion_eq_univ_iff]
      intro x
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, abs_le.mp hn⟩
  }⟩⟩

/-- Horizontal line-intersection count distribution of the MPLP:
for any planar region $K$ whose $\mathsf{y}$-projection is measurable with finite Lebesgue measure,
the number of horizontal lines intersecting $K$ is Poisson distributed with mean
$\lambda_\ell\, \mathrm{volume}(\mathsf{P}_y(K))$. -/
theorem hasLaw_mplp_horizLine_hits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φh : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet (yProj K)) (hfin : volume (yProj K) < ∞) :
    HasLaw (fun ω ↦ ⌊(Φh ω (ProbabilityTheory.hittingLocus horizLine K)).toNNReal⌋₊)
      (poissonMeasure (lamL * (volume (yProj K)).toNNReal)) P := by
  rw [hittingLocus_horizLine]
  have hlt : ((lamL : ℝ≥0∞) • volume) (yProj K) < ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  have hlaw := hΦh.hasLaw_natFloor hK hlt
  have hrate : (((lamL : ℝ≥0∞) • volume) (yProj K)).toNNReal =
      lamL * (volume (yProj K)).toNNReal := by
    rw [smul_apply, smul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  rwa [hrate] at hlaw

/-- Vertical line-intersection count distribution of the MPLP:
for any planar region $K$ whose $\mathsf{x}$-projection is measurable with finite Lebesgue measure,
the number of vertical lines intersecting $K$ is Poisson distributed with mean
$\lambda_\ell\, \mathrm{volume}(\mathsf{P}_x(K))$. -/
theorem hasLaw_mplp_vertLine_hits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φv : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet (xProj K)) (hfin : volume (xProj K) < ∞) :
    HasLaw (fun ω ↦ ⌊(Φv ω (ProbabilityTheory.hittingLocus vertLine K)).toNNReal⌋₊)
      (poissonMeasure (lamL * (volume (xProj K)).toNNReal)) P := by
  rw [hittingLocus_vertLine]
  have hlt : ((lamL : ℝ≥0∞) • volume) (xProj K) < ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  have hlaw := hΦv.hasLaw_natFloor hK hlt
  have hrate : (((lamL : ℝ≥0∞) • volume) (xProj K)).toNNReal =
      lamL * (volume (xProj K)).toNNReal := by
    rw [smul_apply, smul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  rwa [hrate] at hlaw

/-- Convex bounded specialization of `hasLaw_mplp_horizLine_hits`. -/
theorem hasLaw_mplp_horizLine_hits_of_convex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φh : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    {K : Set (ℝ × ℝ)} (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) :
    HasLaw (fun ω ↦ ⌊(Φh ω (ProbabilityTheory.hittingLocus horizLine K)).toNNReal⌋₊)
      (poissonMeasure (lamL * (volume (yProj K)).toNNReal)) P :=
  hasLaw_mplp_horizLine_hits hΦh (measurableSet_yProj_of_convex hKc)
    (isBounded_volume_yProj_lt_top hKb)

/-- Convex bounded specialization of `hasLaw_mplp_vertLine_hits`. -/
theorem hasLaw_mplp_vertLine_hits_of_convex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φv : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    {K : Set (ℝ × ℝ)} (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) :
    HasLaw (fun ω ↦ ⌊(Φv ω (ProbabilityTheory.hittingLocus vertLine K)).toNNReal⌋₊)
      (poissonMeasure (lamL * (volume (xProj K)).toNNReal)) P :=
  hasLaw_mplp_vertLine_hits hΦv (measurableSet_xProj_of_convex hKc)
    (isBounded_volume_xProj_lt_top hKb)

/-- Total line-intersection count distribution of the MPLP:
because $\Phi_{\mathrm{h}}$ and $\Phi_{\mathrm{v}}$ are independent, the total number of roads
intersecting a bounded convex region $K$ follows `poissonMeasure` with mean
$\lambda_\ell (\mathrm{volume}(\mathsf{P}_y(K)) + \mathrm{volume}(\mathsf{P}_x(K)))$. -/
theorem hasLaw_mplp_totalLine_hits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φh Φv : Ω → Measure ℝ} {lamL : ℝ≥0}
    (hind : IndepFun Φh Φv P)
    (hΦh : TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume))
    (hΦv : TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume))
    {K : Set (ℝ × ℝ)} (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) :
    HasLaw (fun ω ↦
        ⌊(Φh ω (ProbabilityTheory.hittingLocus horizLine K)).toNNReal⌋₊ +
          ⌊(Φv ω (ProbabilityTheory.hittingLocus vertLine K)).toNNReal⌋₊)
      (poissonMeasure (lamL * ((volume (yProj K)).toNNReal + (volume (xProj K)).toNNReal))) P := by
  have hh_meas : Measurable (fun μ : Measure ℝ ↦
      ⌊(μ (ProbabilityTheory.hittingLocus horizLine K)).toNNReal⌋₊) := by
    rw [hittingLocus_horizLine]
    exact Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
      (Measure.measurable_coe (measurableSet_yProj_of_convex hKc)))
  have hv_meas : Measurable (fun μ : Measure ℝ ↦
      ⌊(μ (ProbabilityTheory.hittingLocus vertLine K)).toNNReal⌋₊) := by
    rw [hittingLocus_vertLine]
    exact Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
      (Measure.measurable_coe (measurableSet_xProj_of_convex hKc)))
  have hind_hits : IndepFun
      (fun ω ↦ ⌊(Φh ω (ProbabilityTheory.hittingLocus horizLine K)).toNNReal⌋₊)
      (fun ω ↦ ⌊(Φv ω (ProbabilityTheory.hittingLocus vertLine K)).toNNReal⌋₊) P :=
    hind.comp hh_meas hv_meas
  have hsum := hind_hits.hasLaw_add_poissonMeasure
    (hasLaw_mplp_horizLine_hits_of_convex hΦh hKc hKb)
    (hasLaw_mplp_vertLine_hits_of_convex hΦv hKc hKb)
  rwa [← mul_add] at hsum

/-- Splitting an MPLP random measure on the orientation representation space
$\mathbb{R} \times \{\mathsf{horiz}, \mathsf{vert}\}$ yields two independent 1D Poisson random
measures on $\mathbb{R}$. -/
theorem mplp_prod_orientation_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (ℝ × RoadOrientation)} {lamL : ℝ≥0}
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φ
      (((lamL : ℝ≥0∞) • (volume : Measure ℝ)).prod Measure.count)) :
    let Φh : Ω → Measure ℝ := fun ω ↦ ((Φ ω).restrict (univ ×ˢ {.horiz})).map Prod.fst
    let Φv : Ω → Measure ℝ := fun ω ↦ ((Φ ω).restrict (univ ×ˢ {.vert})).map Prod.fst
    IndepFun Φh Φv P ∧
      TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume) := by
  have hSh : MeasurableSet ((univ : Set ℝ) ×ˢ ({RoadOrientation.horiz} : Set RoadOrientation)) :=
    MeasurableSet.univ.prod (MeasurableSet.singleton _)
  have hSv : MeasurableSet ((univ : Set ℝ) ×ˢ ({RoadOrientation.vert} : Set RoadOrientation)) :=
    MeasurableSet.univ.prod (MeasurableSet.singleton _)
  have hdisj : Disjoint ((univ : Set ℝ) ×ˢ ({RoadOrientation.horiz} : Set RoadOrientation))
      ((univ : Set ℝ) ×ˢ ({RoadOrientation.vert} : Set RoadOrientation)) := by
    rw [Set.disjoint_left]
    rintro ⟨_, d⟩ ⟨_, hd1⟩ ⟨_, hd2⟩
    simp only [mem_singleton_iff] at hd1 hd2
    rw [hd1] at hd2
    exact RoadOrientation.noConfusion hd2
  refine ⟨hΦ.indepFun_map_fst_restrict hSh hSv hdisj, ?_, ?_⟩
  · have hmap : ((((lamL : ℝ≥0∞) • (volume : Measure ℝ)).prod Measure.count).restrict
        ((univ : Set ℝ) ×ˢ ({RoadOrientation.horiz} : Set RoadOrientation))).map Prod.fst =
        (lamL : ℝ≥0∞) • volume := by
      ext s hs
      have hpre : (Prod.fst : ℝ × RoadOrientation → ℝ) ⁻¹' s =
          s ×ˢ (univ : Set RoadOrientation) := by
        ext ⟨x, d⟩; simp
      rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
        hpre, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
        Measure.prod_prod, Measure.count_singleton, mul_one]
    simpa only [hmap] using (hΦ.restrict hSh).map measurable_fst
  · have hmap : ((((lamL : ℝ≥0∞) • (volume : Measure ℝ)).prod Measure.count).restrict
        ((univ : Set ℝ) ×ˢ ({RoadOrientation.vert} : Set RoadOrientation))).map Prod.fst =
        (lamL : ℝ≥0∞) • volume := by
      ext s hs
      have hpre : (Prod.fst : ℝ × RoadOrientation → ℝ) ⁻¹' s =
          s ×ˢ (univ : Set RoadOrientation) := by
        ext ⟨x, d⟩; simp
      rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
        hpre, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
        Measure.prod_prod, Measure.count_singleton, mul_one]
    simpa only [hmap] using (hΦ.restrict hSv).map measurable_fst

/-- Canonical stochastic inhabitation of the MPLP: for every road density $\lambda_\ell \ge 0$,
there exists a probability space carrying independent horizontal and vertical 1D Poisson random
measures with intensity $\lambda_\ell\,\mathrm{vol}$. -/
theorem exists_mplp_roadProcess (lamL : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Φh Φv : Ω → Measure ℝ),
      IsProbabilityMeasure P ∧ IndepFun Φh Φv P ∧
        TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume) ∧
        TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume) := by
  let μ : Measure ℝ := (lamL : ℝ≥0∞) • volume
  have : SigmaFinite μ := sigmaFinite_nnreal_smul_volume lamL
  let Λ : Measure (ℝ × RoadOrientation) := μ.prod Measure.count
  let P₀ : Measure (Measure (ℝ × RoadOrientation)) := Λ.poissonLaw
  have hP₀ : TauCeti.Probability.IsPoissonRandomMeasure P₀ id Λ :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  obtain ⟨hind, hΦh, hΦv⟩ := mplp_prod_orientation_indep hP₀
  dsimp only [id_eq] at hind hΦh hΦv
  exact ⟨Measure (ℝ × RoadOrientation), inferInstance, P₀,
    fun ω ↦ (ω.restrict (univ ×ˢ {.horiz})).map Prod.fst,
    fun ω ↦ (ω.restrict (univ ×ˢ {.vert})).map Prod.fst,
    inferInstance, hind, hΦh, hΦv⟩

/-! ### 1D Poisson road embeddings and planar vehicle sets -/

/-- Superposition $\Psi_{\mathrm{h}} = \bigcup_{\rho \in \Phi_{\mathrm{h}}}
\mathcal{T}_{\mathsf{x}}(\rho)(\psi_{\mathrm{h}}(\rho))$ of 1D vehicle configurations along all
horizontal roads. -/
def mplpHorizVehicles (Φh : Set ℝ) (ψh : ℝ → Set ℝ) : Set (ℝ × ℝ) :=
  ⋃ ρ ∈ Φh, horizEmbed ρ '' ψh ρ

/-- Defining equation for `mplpHorizVehicles`. -/
theorem mplpHorizVehicles_def (Φh : Set ℝ) (ψh : ℝ → Set ℝ) :
    mplpHorizVehicles Φh ψh = ⋃ ρ ∈ Φh, horizEmbed ρ '' ψh ρ := (rfl)

@[simp, grind =]
theorem mem_mplpHorizVehicles_iff {Φh : Set ℝ} {ψh : ℝ → Set ℝ} {p : ℝ × ℝ} :
    p ∈ mplpHorizVehicles Φh ψh ↔ p.2 ∈ Φh ∧ p.1 ∈ ψh p.2 := by
  simp only [mplpHorizVehicles_def, mem_iUnion, mem_image, horizEmbed_def, Prod.ext_iff]
  constructor
  · rintro ⟨ρ, hρ, x, hx, rfl, rfl⟩; exact ⟨hρ, hx⟩
  · rintro ⟨hρ, hx⟩; exact ⟨p.2, hρ, p.1, hx, rfl, rfl⟩

/-- Superposition $\Psi_{\mathrm{v}} = \bigcup_{\rho \in \Phi_{\mathrm{v}}}
\mathcal{T}_{\mathsf{y}}(\rho)(\psi_{\mathrm{v}}(\rho))$ of 1D vehicle configurations along all
vertical roads. -/
def mplpVertVehicles (Φv : Set ℝ) (ψv : ℝ → Set ℝ) : Set (ℝ × ℝ) :=
  ⋃ ρ ∈ Φv, vertEmbed ρ '' ψv ρ

/-- Defining equation for `mplpVertVehicles`. -/
theorem mplpVertVehicles_def (Φv : Set ℝ) (ψv : ℝ → Set ℝ) :
    mplpVertVehicles Φv ψv = ⋃ ρ ∈ Φv, vertEmbed ρ '' ψv ρ := (rfl)

@[simp, grind =]
theorem mem_mplpVertVehicles_iff {Φv : Set ℝ} {ψv : ℝ → Set ℝ} {p : ℝ × ℝ} :
    p ∈ mplpVertVehicles Φv ψv ↔ p.1 ∈ Φv ∧ p.2 ∈ ψv p.1 := by
  simp only [mplpVertVehicles_def, mem_iUnion, mem_image, vertEmbed_def, Prod.ext_iff]
  constructor
  · rintro ⟨ρ, hρ, y, hy, rfl, rfl⟩; exact ⟨hρ, hy⟩
  · rintro ⟨hρ, hy⟩; exact ⟨p.1, hρ, p.2, hy, rfl, rfl⟩

/-- Set view of the MPLP-PPP planar vehicular point process
$\Psi = \Psi_{\mathrm{h}} \cup \Psi_{\mathrm{v}}$ formed by the union of 1D point processes
embedded on all horizontal and vertical lines of an MPLP. -/
def mplpVehicleProcess (Φh Φv : Set ℝ) (ψh ψv : ℝ → Set ℝ) : Set (ℝ × ℝ) :=
  mplpHorizVehicles Φh ψh ∪ mplpVertVehicles Φv ψv

/-- Defining equation for `mplpVehicleProcess`. -/
theorem mplpVehicleProcess_def (Φh Φv : Set ℝ) (ψh ψv : ℝ → Set ℝ) :
    mplpVehicleProcess Φh Φv ψh ψv =
      mplpHorizVehicles Φh ψh ∪ mplpVertVehicles Φv ψv := (rfl)

/-- Every vehicle in `mplpVehicleProcess Φh Φv ψh ψv` lies on the MPLP road network
`mplpRoadNetwork Φh Φv`. -/
theorem mplpVehicleProcess_subset_mplpRoadNetwork (Φh Φv : Set ℝ) (ψh ψv : ℝ → Set ℝ) :
    mplpVehicleProcess Φh Φv ψh ψv ⊆ mplpRoadNetwork Φh Φv := by
  intro p hp
  simp only [mplpVehicleProcess_def, mem_union, mem_mplpHorizVehicles_iff,
    mem_mplpVertVehicles_iff, mem_mplpRoadNetwork_iff] at hp ⊢
  exact hp.imp And.left And.left

/-- Embedding a 1D Poisson point process along horizontal line $\rho$ via
$\mathcal{T}_{\mathsf{x}}$ produces a Poisson random measure on $\mathbb{R}^2$. -/
theorem isPoissonRandomMeasure_map_horizEmbed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : Ω → Measure ℝ} {Λ : Measure ℝ}
    (hψ : TauCeti.Probability.IsPoissonRandomMeasure P ψ Λ) (ρ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (ψ ω).map (horizEmbed ρ)) (Λ.map (horizEmbed ρ)) :=
  hψ.map (measurable_horizEmbed ρ)

/-- Embedding a 1D Poisson point process along vertical line $\rho$ via
$\mathcal{T}_{\mathsf{y}}$ produces a Poisson random measure on $\mathbb{R}^2$. -/
theorem isPoissonRandomMeasure_map_vertEmbed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : Ω → Measure ℝ} {Λ : Measure ℝ}
    (hψ : TauCeti.Probability.IsPoissonRandomMeasure P ψ Λ) (ρ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω ↦ (ψ ω).map (vertEmbed ρ)) (Λ.map (vertEmbed ρ)) :=
  hψ.map (measurable_vertEmbed ρ)

/-! ### Faà di Bruno partition index set $\mathrm{N}_k$ -/

/-- The finite index set $\mathrm{N}_k$ of $k$-tuples $(b_1, \ldots, b_k) \in \mathbb{N}^k$
(indexed by `i : Fin k` with 1-based weight `i.1 + 1`) satisfying
$\sum_{i=1}^k i\, b_i = k$. -/
def partitionTuples (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic k).filter
    fun b : Fin k → ℕ ↦ ∑ i : Fin k, (i.1 + 1) * b i = k

/-- Defining equation for `partitionTuples`. -/
theorem partitionTuples_def (k : ℕ) :
    partitionTuples k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic k).filter
        fun b : Fin k → ℕ ↦ ∑ i : Fin k, (i.1 + 1) * b i = k := (rfl)

/-- Membership in $\mathrm{N}_k$: a tuple $b : \mathrm{Fin}\, k \to \mathbb{N}$ belongs to
`partitionTuples k` iff $\sum_{i=1}^k i\, b_i = k$. -/
@[simp, grind =]
theorem mem_partitionTuples_iff {k : ℕ} {b : Fin k → ℕ} :
    b ∈ partitionTuples k ↔ ∑ i : Fin k, (i.1 + 1) * b i = k := by
  rw [partitionTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun hsum ↦ ⟨fun i ↦ Finset.mem_Iic.mpr ?_, hsum⟩⟩
  have hle : (i.1 + 1) * b i ≤ ∑ j : Fin k, (j.1 + 1) * b j :=
    Finset.single_le_sum (f := fun j : Fin k ↦ (j.1 + 1) * b j)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  calc b i ≤ (i.1 + 1) * b i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
    _ ≤ ∑ j : Fin k, (j.1 + 1) * b j := hle
    _ = k := hsum

/-- For $k = 0$, $\mathrm{N}_0$ contains the unique empty tuple. -/
@[simp]
theorem card_partitionTuples_zero : (partitionTuples 0).card = 1 := by
  decide

/-- For $k = 1$, $\mathrm{N}_1 = \{(1)\}$ has cardinality $1$. -/
@[simp]
theorem card_partitionTuples_one : (partitionTuples 1).card = 1 := by
  decide

/-- A 1-tuple $b : \mathrm{Fin}\, 1 \to \mathbb{N}$ belongs to $\mathrm{N}_1$ iff
$b(0) = 1$. -/
theorem mem_partitionTuples_one_iff {b : Fin 1 → ℕ} :
    b ∈ partitionTuples 1 ↔ b 0 = 1 := by
  rw [mem_partitionTuples_iff, Fin.sum_univ_one]
  simp

/-- For $k = 2$, $\mathrm{N}_2 = \{(2, 0), (0, 1)\}$ has cardinality $2$. -/
@[simp]
theorem card_partitionTuples_two : (partitionTuples 2).card = 2 := by
  decide

/-- A 2-tuple $b : \mathrm{Fin}\, 2 \to \mathbb{N}$ belongs to $\mathrm{N}_2$ iff
$(b_1, b_2) = (2, 0)$ or $(b_1, b_2) = (0, 1)$. -/
theorem mem_partitionTuples_two_iff {b : Fin 2 → ℕ} :
    b ∈ partitionTuples 2 ↔ (b 0 = 2 ∧ b 1 = 0) ∨ (b 0 = 0 ∧ b 1 = 1) := by
  rw [mem_partitionTuples_iff, Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, one_mul, Fin.val_one]
  omega

end Papers.arxiv_2606_28940
