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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Convex.Caratheodory
public import Papers.arxiv_2608_25145.VariationalFoundations

import Mathlib.Analysis.Convex.Integral
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Compact-Support Domains, Hull Potentials, and Convex-Order Indicator

This module formalizes the compact-support domain constructions, ambient hull evaluations,
and convex-order indicator characterization for Section 7 and Appendix C.1 of
`arXiv:2608.25145` (*Barycentric Weak Inner-Product Gromov–Wasserstein* by Youssef Mroueh),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».compactSupportHull`, `Papers.«arxiv-2608.25145».compactRadius`,
  `Papers.«arxiv-2608.25145».compactBallA`, `Papers.«arxiv-2608.25145».compactBallB`,
  `Papers.«arxiv-2608.25145».compactMapSet`, `Papers.«arxiv-2608.25145».compactConvexPotentials`:
  compact-support dual domains (`\label{eq:compact-dual-domains}`).
- `Papers.«arxiv-2608.25145».lpCrossMoment_mem_compactBallA`,
  `Papers.«arxiv-2608.25145».lpSecondMoment_mem_compactBallB`:
  constrained Fenchel optimizer membership and identities on `compactBallA KX KY` and
  `compactBallB KY` (`\label{eq:moment-fenchel-identities}`).
- `Papers.«arxiv-2608.25145».evalOnHull`,
  `Papers.«arxiv-2608.25145».integral_evalOnHull_eq_of_eqOn`,
  `Papers.«arxiv-2608.25145».compact_convexOrder_indicator`:
  ambient evaluation of hull potentials and convex-order indicator on `compactMapSet μ KY`
  (`\label{eq:app-cx-indicator}`).

## Source correspondence

- `main.tex`: Section 7 (`\label{sec:compact-duality}`,
  `\label{eq:compact-dual-domains}`, lines 1686–1746).
- `proofs_appendix_v_4.tex`: Appendix C.1
  (`\label{proof:7.1}`, `\label{eq:app-cx-indicator}`, lines 654–705).

-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 7: Compact-support domains, hull potentials, and convex-order indicator -/

/-- Convex hull $K = \mathrm{conv}(K_Y) \subset \mathbb{R}^{d_y}$ of a target support set $K_Y$. -/
def compactSupportHull {dy : ℕ} (KY : Set (Eucl dy)) : Set (Eucl dy) :=
  convexHull ℝ KY

/-- Definitional formula for `compactSupportHull`. -/
lemma compactSupportHull_def {dy : ℕ} (KY : Set (Eucl dy)) :
    compactSupportHull KY = convexHull ℝ KY := by rfl

/-- Membership characterization for `compactSupportHull`. -/
@[simp, grind =]
lemma mem_compactSupportHull_iff {dy : ℕ} {KY : Set (Eucl dy)} {z : Eucl dy} :
    z ∈ compactSupportHull KY ↔ z ∈ convexHull ℝ KY := by rfl

/-- Carathéodory compactness of `compactSupportHull KY` when $K_Y \subset \mathbb{R}^{d_y}$ is
compact. -/
theorem isCompact_compactSupportHull {dy : ℕ} {KY : Set (Eucl dy)} (hKY : IsCompact KY) :
    IsCompact (compactSupportHull KY) :=
  hKY.convexHull

/-- Convexity of `compactSupportHull KY`. -/
theorem convex_compactSupportHull {dy : ℕ} (KY : Set (Eucl dy)) :
    Convex ℝ (compactSupportHull KY) :=
  convex_convexHull ℝ KY

/-- Euclidean norm radius $R_S = \sup_{x \in S} \lVert x \rVert$ of a subset $S \subset
\mathbb{R}^d$. -/
def compactRadius {d : ℕ} (S : Set (Eucl d)) : ℝ :=
  sSup (norm '' S)

/-- Definitional formula for `compactRadius`. -/
lemma compactRadius_def {d : ℕ} (S : Set (Eucl d)) :
    compactRadius S = sSup (norm '' S) := by rfl

/-- Nonnegativity of `compactRadius S` for any subset $S \subset \mathbb{R}^d$. -/
theorem compactRadius_nonneg {d : ℕ} (S : Set (Eucl d)) :
    0 ≤ compactRadius S := by
  rw [compactRadius_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x)

/-- Pointwise norm bound $\lVert x \rVert \le R_S$ on a compact set $S \subset \mathbb{R}^d$. -/
theorem norm_le_compactRadius {d : ℕ} {S : Set (Eucl d)} (hS : IsCompact S)
    {x : Eucl d} (hx : x ∈ S) :
    ‖x‖ ≤ compactRadius S := by
  rw [compactRadius_def]
  exact le_csSup (hS.image continuous_norm).bddAbove (mem_image_of_mem norm hx)

/-- Any probability measure $\rho$ on $\mathbb{R}^d$ supported in a compact set $S$ satisfies
$S \ne \emptyset$, $\rho$-almost-everywhere membership in $S$, square-integrability
$\mathrm{id} \in L^2(\rho)$, and $M_2(\rho) \le R_S^2$. -/
theorem memLp_id_two_of_support_subset_isCompact {d : ℕ} {ρ : Measure (Eucl d)}
    [IsProbabilityMeasure ρ] {S : Set (Eucl d)} (hS : IsCompact S)
    (hsupp : ρ.support ⊆ S) :
    S.Nonempty ∧ (∀ᵐ z ∂ρ, z ∈ S) ∧
      MemLp (id : Eucl d → Eucl d) 2 ρ ∧ secondMoment ρ ≤ compactRadius S ^ 2 := by
  have hne : S.Nonempty := (Measure.nonempty_support (IsProbabilityMeasure.ne_zero ρ)).mono hsupp
  have hae_supp : ∀ᵐ z ∂ρ, z ∈ ρ.support := Measure.support_mem_ae
  have hae : ∀ᵐ z ∂ρ, z ∈ S := hae_supp.mono fun _ hz ↦ hsupp hz
  have hae_sq : ∀ᵐ z ∂ρ, ‖z‖ ^ 2 ≤ compactRadius S ^ 2 :=
    hae.mono fun _ hz ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_compactRadius hS hz) 2
  have hint_sq : Integrable (fun z : Eucl d ↦ ‖z‖ ^ 2) ρ :=
    (integrable_const (compactRadius S ^ 2)).mono'
      (continuous_norm.pow 2).aestronglyMeasurable
      (hae_sq.mono fun _ hz ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  have hmem : MemLp (id : Eucl d → Eucl d) 2 ρ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hint_sq
  have hmom : secondMoment ρ ≤ compactRadius S ^ 2 := by
    rw [secondMoment_def]
    exact (integral_mono_ae hint_sq (integrable_const _) hae_sq).trans_eq (by simp)
  exact ⟨hne, hae, hmem, hmom⟩

/-- Compact-support cross-moment Frobenius ball
$\mathcal{A} = \{ A \in \mathbb{R}^{d_x \times d_y} : \lVert A \rVert_F \le R_X R_Y \}$. -/
def compactBallA {dx dy : ℕ} (KX : Set (Eucl dx)) (KY : Set (Eucl dy)) :
    Set (Matrix (Fin dx) (Fin dy) ℝ) :=
  { A | ‖A‖ ≤ compactRadius KX * compactRadius (convexHull ℝ KY) }

/-- Membership characterization for `compactBallA`. -/
@[simp, grind =]
lemma mem_compactBallA_iff {dx dy : ℕ} {KX : Set (Eucl dx)} {KY : Set (Eucl dy)}
    {A : Matrix (Fin dx) (Fin dy) ℝ} :
    A ∈ compactBallA KX KY ↔ ‖A‖ ≤ compactRadius KX * compactRadius (convexHull ℝ KY) := by rfl

/-- Zero matrix belongs to `compactBallA KX KY`. -/
lemma zero_mem_compactBallA {dx dy : ℕ} (KX : Set (Eucl dx)) (KY : Set (Eucl dy)) :
    (0 : Matrix (Fin dx) (Fin dy) ℝ) ∈ compactBallA KX KY := by
  rw [mem_compactBallA_iff, norm_zero]
  exact mul_nonneg (compactRadius_nonneg KX) (compactRadius_nonneg _)

/-- Convexity of `compactBallA KX KY`. -/
theorem convex_compactBallA {dx dy : ℕ} (KX : Set (Eucl dx)) (KY : Set (Eucl dy)) :
    Convex ℝ (compactBallA KX KY) := by
  have hball : compactBallA KX KY = Metric.closedBall (0 : Matrix (Fin dx) (Fin dy) ℝ)
      (compactRadius KX * compactRadius (convexHull ℝ KY)) := by
    ext A; simp [mem_compactBallA_iff, dist_zero_right]
  rw [hball]
  exact convex_closedBall _ _

/-- Compactness of `compactBallA KX KY`. -/
theorem isCompact_compactBallA {dx dy : ℕ} (KX : Set (Eucl dx)) (KY : Set (Eucl dy)) :
    IsCompact (compactBallA KX KY) := by
  have hball : compactBallA KX KY = Metric.closedBall (0 : Matrix (Fin dx) (Fin dy) ℝ)
      (compactRadius KX * compactRadius (convexHull ℝ KY)) := by
    ext A; simp [mem_compactBallA_iff, dist_zero_right]
  rw [hball]
  exact isCompact_closedBall _ _

/-- Compact-support positive-semidefinite order interval
$\mathcal{B} = \{ B \in \mathbb{S}_+^{d_y} : 0 \preceq B \preceq R_Y^2 I_{d_y} \}$. -/
def compactBallB {dy : ℕ} (KY : Set (Eucl dy)) : Set (Matrix (Fin dy) (Fin dy) ℝ) :=
  { B | B.PosSemidef ∧
      ((compactRadius (convexHull ℝ KY)) ^ 2 • (1 : Matrix (Fin dy) (Fin dy) ℝ) - B).PosSemidef }

/-- Membership characterization for `compactBallB`. -/
@[simp, grind =]
lemma mem_compactBallB_iff {dy : ℕ} {KY : Set (Eucl dy)} {B : Matrix (Fin dy) (Fin dy) ℝ} :
    B ∈ compactBallB KY ↔ B.PosSemidef ∧
      ((compactRadius (convexHull ℝ KY)) ^ 2 • (1 : Matrix (Fin dy) (Fin dy) ℝ) - B).PosSemidef :=
  by rfl

private lemma posSemidef_add_cd {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) : (M + N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM hN ⊢
  exact ⟨hM.1.add hN.1, fun v ↦ by
    simp only [Matrix.add_mulVec, dotProduct_add]; exact add_nonneg (hM.2 v) (hN.2 v)⟩

private lemma posSemidef_smul_cd {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    have hij := congrArg (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X i j) hM.1
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    rw [hij]
  · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_nonneg hc (hM.2 v)

private lemma posSemidef_one_cd (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · simp only [Matrix.one_mulVec, dotProduct, star_trivial]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- Zero matrix belongs to `compactBallB KY`. -/
lemma zero_mem_compactBallB {dy : ℕ} (KY : Set (Eucl dy)) :
    (0 : Matrix (Fin dy) (Fin dy) ℝ) ∈ compactBallB KY := by
  rw [mem_compactBallB_iff, sub_zero]
  exact ⟨Matrix.PosSemidef.zero, posSemidef_smul_cd (posSemidef_one_cd dy) (sq_nonneg _)⟩

/-- Convexity of `compactBallB KY`. -/
theorem convex_compactBallB {dy : ℕ} (KY : Set (Eucl dy)) :
    Convex ℝ (compactBallB KY) := by
  intro B₁ h₁ B₂ h₂ a b ha hb hab
  rw [mem_compactBallB_iff] at h₁ h₂ ⊢
  refine ⟨posSemidef_add_cd (posSemidef_smul_cd h₁.1 ha) (posSemidef_smul_cd h₂.1 hb), ?_⟩
  set c : ℝ := compactRadius (convexHull ℝ KY) ^ 2
  have hrew : c • (1 : Matrix (Fin dy) (Fin dy) ℝ) - (a • B₁ + b • B₂) =
      a • (c • (1 : Matrix (Fin dy) (Fin dy) ℝ) - B₁) +
        b • (c • (1 : Matrix (Fin dy) (Fin dy) ℝ) - B₂) := by
    calc c • (1 : Matrix (Fin dy) (Fin dy) ℝ) - (a • B₁ + b • B₂)
        = (a + b) • (c • (1 : Matrix (Fin dy) (Fin dy) ℝ)) - (a • B₁ + b • B₂) := by
            rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hrew]
  exact posSemidef_add_cd (posSemidef_smul_cd h₁.2 ha) (posSemidef_smul_cd h₂.2 hb)

/-- Compactness of `compactBallB KY`. -/
theorem isCompact_compactBallB {dy : ℕ} (KY : Set (Eucl dy)) :
    IsCompact (compactBallB KY) := by
  set c : ℝ := compactRadius (convexHull ℝ KY) ^ 2
  have hsub : compactBallB KY ⊆
      Metric.closedBall (0 : Matrix (Fin dy) (Fin dy) ℝ) ((dy : ℝ) * c) := by
    intro B hB
    rw [mem_compactBallB_iff] at hB
    rw [Metric.mem_closedBall, dist_zero_right]
    have htr_nonneg : 0 ≤ (c • (1 : Matrix (Fin dy) (Fin dy) ℝ) - B).trace := hB.2.trace_nonneg
    have htr_exp : (c • (1 : Matrix (Fin dy) (Fin dy) ℝ) - B).trace = (dy : ℝ) * c - B.trace := by
      simp [Matrix.trace, mul_comm]
    linarith [posSemidef_frobenius_norm_le_trace hB.1]
  have hclosed : IsClosed (compactBallB KY) := by
    have heq : compactBallB KY = { B | B.PosSemidef } ∩
        (fun B : Matrix (Fin dy) (Fin dy) ℝ ↦ c • (1 : Matrix (Fin dy) (Fin dy) ℝ) - B) ⁻¹'
          { M | M.PosSemidef } := rfl
    rw [heq]
    exact (isClosed_posSemidef dy).inter
      ((isClosed_posSemidef dy).preimage (continuous_const.sub continuous_id))
  exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub

/-- Compact-support map set $\mathcal{M} = \{ m \in L^2(\mu; \mathbb{R}^{d_y}) : m(x) \in
\mathrm{conv}(K_Y)\ \mu\text{-a.e.} \}$. -/
def compactMapSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (KY : Set (Eucl dy)) :
    Set (Lp (Eucl dy) 2 μ) :=
  { m | ∀ᵐ x ∂μ, m x ∈ convexHull ℝ KY }

/-- Membership characterization for `compactMapSet`. -/
@[simp, grind =]
lemma mem_compactMapSet_iff {dx dy : ℕ} {μ : Measure (Eucl dx)} {KY : Set (Eucl dy)}
    {m : Lp (Eucl dy) 2 μ} :
    m ∈ compactMapSet μ KY ↔ ∀ᵐ x ∂μ, m x ∈ convexHull ℝ KY := by rfl

private lemma convexOn_infDist_of_isCompact_convex {d : ℕ} {K : Set (Eucl d)}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    ConvexOn ℝ Set.univ (fun z : Eucl d ↦ Metric.infDist z K) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨w₁, hw₁K, hw₁⟩ := hK_comp.exists_infDist_eq_dist hK_ne z₁
  obtain ⟨w₂, hw₂K, hw₂⟩ := hK_comp.exists_infDist_eq_dist hK_ne z₂
  calc Metric.infDist (a • z₁ + b • z₂) K
      ≤ dist (a • z₁ + b • z₂) (a • w₁ + b • w₂) :=
        Metric.infDist_le_dist_of_mem (hK_conv hw₁K hw₂K ha hb hab)
    _ = ‖a • (z₁ - w₁) + b • (z₂ - w₂)‖ := by
          rw [dist_eq_norm, show (a • z₁ + b • z₂) - (a • w₁ + b • w₂) =
            a • (z₁ - w₁) + b • (z₂ - w₂) by rw [smul_sub, smul_sub]; abel]
    _ ≤ a * ‖z₁ - w₁‖ + b * ‖z₂ - w₂‖ :=
          (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    _ = a • Metric.infDist z₁ K + b • Metric.infDist z₂ K := by
          rw [hw₁, hw₂, dist_eq_norm, dist_eq_norm, smul_eq_mul, smul_eq_mul]

/-- Every convex-order admissible map $m \in \mathcal{C}_\nu$ takes values $\mu$-almost everywhere
in $K = \mathrm{conv}(K_Y)$ whenever $\mathrm{supp}(\nu) \subset K_Y$ with $K_Y$ compact. -/
theorem admissibleMapSet_subset_compactMapSet {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) (hsuppY : ν.support ⊆ KY) :
    admissibleMapSet μ ν ⊆ compactMapSet μ KY := by
  obtain ⟨hKY_ne, hae_ν_KY, hν_lp, _⟩ := memLp_id_two_of_support_subset_isCompact hKY hsuppY
  set K : Set (Eucl dy) := convexHull ℝ KY
  have hK_ne : K.Nonempty := hKY_ne.convexHull
  have hK_comp : IsCompact K := hKY.convexHull
  have hdist_conv := convexOn_infDist_of_isCompact_convex hK_ne hK_comp (convex_convexHull ℝ KY)
  have hdist_lip : LipschitzWith 1 (fun z : Eucl dy ↦ Metric.infDist z K) :=
    Metric.lipschitz_infDist_pt K
  intro m hm
  rw [mem_compactMapSet_iff]
  have hm_cx : ConvexOrder (lpPushforward m) ν := mem_admissibleMapSet_iff.mp hm
  have hη_lp : MemLp (id : Eucl dy → Eucl dy) 2 (lpPushforward m) := by
    rw [lpPushforward_def]
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (Lp.aestronglyMeasurable m).aemeasurable).mpr (Lp.memLp m)
  have _ : IsProbabilityMeasure (lpPushforward m) := by
    rw [lpPushforward_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (Lp.aestronglyMeasurable m).aemeasurable).mpr inferInstance
  have hle := ((strassen_characterization (hasFiniteFirstMoment_of_memLp_two hη_lp)
    (hasFiniteFirstMoment_of_memLp_two hν_lp)).1.mp hm_cx) 1 _ hdist_conv hdist_lip
  rw [lpPushforward_def, integral_map (Lp.aestronglyMeasurable m).aemeasurable
    hdist_lip.continuous.aestronglyMeasurable] at hle
  have hν_zero : ∫ y, Metric.infDist y K ∂ν = 0 :=
    (integral_congr_ae (hae_ν_KY.mono fun y hy ↦
      Metric.infDist_zero_of_mem (subset_convexHull ℝ KY hy))).trans (by simp)
  have hm_int : Integrable (fun x ↦ Metric.infDist (m x) K) μ := by
    refine (((integrable_const (Metric.infDist (0 : Eucl dy) K)).fun_add
      ((Lp.memLp m).integrable one_le_two).norm)).mono'
      (hdist_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    simpa [dist_zero_right] using Metric.infDist_le_infDist_add_dist (x := m x) (y := 0) (s := K)
  have hm_zero : ∫ x, Metric.infDist (m x) K ∂μ = 0 :=
    le_antisymm (hle.trans_eq hν_zero) (integral_nonneg fun _ ↦ Metric.infDist_nonneg)
  have hae_dist0 : ∀ᵐ x ∂μ, Metric.infDist (m x) K = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hm_int).mp hm_zero
  exact hae_dist0.mono fun x hx ↦ (hK_comp.isClosed.mem_iff_infDist_zero hK_ne).mpr hx

/-- Nonemptiness of `compactMapSet μ KY` whenever $K_Y$ is nonempty. -/
theorem compactMapSet_nonempty {dx dy : ℕ} (μ : Measure (Eucl dx)) [IsFiniteMeasure μ]
    {KY : Set (Eucl dy)} (hKY : KY.Nonempty) :
    (compactMapSet μ KY).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hKY
  refine ⟨(memLp_const z₀).toLp (fun _ ↦ z₀), ?_⟩
  rw [mem_compactMapSet_iff]
  exact (memLp_const z₀).coeFn_toLp.mono fun x hx ↦ by rw [hx]; exact subset_convexHull ℝ KY hz₀

/-- Convexity of `compactMapSet μ KY` in $L^2(\mu; \mathbb{R}^{d_y})$. -/
theorem convex_compactMapSet {dx dy : ℕ} (μ : Measure (Eucl dx)) (KY : Set (Eucl dy)) :
    Convex ℝ (compactMapSet μ KY) := by
  intro m₁ hm₁ m₂ hm₂ a b ha hb hab
  rw [mem_compactMapSet_iff] at hm₁ hm₂ ⊢
  filter_upwards [Lp.coeFn_add (a • m₁) (b • m₂), Lp.coeFn_smul a m₁, Lp.coeFn_smul b m₂,
    hm₁, hm₂] with x hadd h1 h2 hx1 hx2
  simp only [Pi.add_apply, Pi.smul_apply] at hadd h1 h2
  rw [hadd, h1, h2]
  exact convex_convexHull ℝ KY hx1 hx2 ha hb hab

private lemma lp_norm_sq_eq_integral_cd {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 μ) _ _ m, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (m x))

/-- Norm boundedness of `compactMapSet μ KY` by $R_Y$ in $L^2(\mu; \mathbb{R}^{d_y})$. -/
theorem isBounded_compactMapSet {dx dy : ℕ} {μ : Measure (Eucl dx)} [IsProbabilityMeasure μ]
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) :
    Bornology.IsBounded (compactMapSet μ KY) := by
  have hK_comp : IsCompact (convexHull ℝ KY) := hKY.convexHull
  refine (Metric.isBounded_closedBall (x := (0 : Lp (Eucl dy) 2 μ))
    (r := compactRadius (convexHull ℝ KY))).subset fun m hm ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hae_le : ∀ᵐ x ∂μ, ‖m x‖ ^ 2 ≤ compactRadius (convexHull ℝ KY) ^ 2 :=
    (mem_compactMapSet_iff.mp hm).mono fun x hx ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_compactRadius hK_comp hx) 2
  have hsq : ‖m‖ ^ 2 ≤ compactRadius (convexHull ℝ KY) ^ 2 := by
    rw [lp_norm_sq_eq_integral_cd]
    exact (integral_mono_ae ((Lp.memLp m).integrable_norm_pow two_ne_zero)
      (integrable_const _) hae_le).trans_eq (by simp)
  simpa only [Real.sqrt_sq (norm_nonneg m),
    Real.sqrt_sq (compactRadius_nonneg (convexHull ℝ KY))] using Real.sqrt_le_sqrt hsq

/-- Strong ($L^2$-norm) closedness of `compactMapSet μ KY` when $K_Y$ is compact. -/
theorem isClosed_compactMapSet {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) :
    IsClosed (compactMapSet μ KY) := by
  have hK_closed : IsClosed (convexHull ℝ KY) := hKY.convexHull.isClosed
  refine isSeqClosed_iff_isClosed.mp fun u m hu_mem hu_tend ↦ ?_
  obtain ⟨ns, _, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hu_tend).exists_seq_tendsto_ae
  have hae_all : ∀ᵐ x ∂μ, ∀ k : ℕ, u (ns k) x ∈ convexHull ℝ KY :=
    ae_all_iff.mpr fun k ↦ mem_compactMapSet_iff.mp (hu_mem (ns k))
  rw [mem_compactMapSet_iff]
  filter_upwards [hae_lim, hae_all] with x hx_lim hx_all
  exact hK_closed.mem_of_tendsto hx_lim (Eventually.of_forall hx_all)

/-- Weak closedness of `compactMapSet μ KY` in $L^2(\mu; \mathbb{R}^{d_y})$ when $K_Y$ is
compact. -/
theorem isWeaklyClosed_compactMapSet {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) :
    IsWeaklyClosed (compactMapSet μ KY) :=
  isWeaklyClosed_of_isClosed_of_convex (isClosed_compactMapSet hKY) (convex_compactMapSet μ KY)

/-- Weak compactness of `compactMapSet μ KY` in $L^2(\mu; \mathbb{R}^{d_y})$ when $K_Y$ is
compact. -/
theorem isWeaklyCompact_compactMapSet {dx dy : ℕ} {μ : Measure (Eucl dx)} [IsProbabilityMeasure μ]
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) :
    IsWeaklyCompact (compactMapSet μ KY) := by
  rw [isWeaklyCompact_def]
  exact TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    (surjective_inclusionInDoubleDual_hilbert _) (isClosed_compactMapSet hKY)
    (convex_compactMapSet μ KY) (isBounded_compactMapSet hKY)

/-- Constrained Fenchel optimizer membership and identity on `compactBallA KX KY` for every
$m \in \mathcal{M}$. -/
theorem lpCrossMoment_mem_compactBallA {dx dy : ℕ} {μ : Measure (Eucl dx)} [IsProbabilityMeasure μ]
    {KX : Set (Eucl dx)} {KY : Set (Eucl dy)} (hKX : IsCompact KX) (hKY : IsCompact KY)
    (hsuppX : μ.support ⊆ KX) {m : Lp (Eucl dy) 2 μ} (hm : m ∈ compactMapSet μ KY) :
    lpCrossMoment m ∈ compactBallA KX KY ∧
      sInf ((fun A ↦ 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) '' compactBallA KX KY) =
        -2 * ‖lpCrossMoment m‖ ^ 2 := by
  obtain ⟨_, _, hμ_lp, hmomX⟩ := memLp_id_two_of_support_subset_isCompact hKX hsuppX
  have hK_comp : IsCompact (convexHull ℝ KY) := hKY.convexHull
  have hae_m : ∀ᵐ x ∂μ, ‖m x‖ ^ 2 ≤ compactRadius (convexHull ℝ KY) ^ 2 :=
    (mem_compactMapSet_iff.mp hm).mono fun _ hx ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_compactRadius hK_comp hx) 2
  have hint_m : ∫ x, ‖m x‖ ^ 2 ∂μ ≤ compactRadius (convexHull ℝ KY) ^ 2 :=
    (integral_mono_ae ((Lp.memLp m).integrable_norm_pow two_ne_zero) (integrable_const _)
      hae_m).trans_eq (by simp)
  have hmem : lpCrossMoment m ∈ compactBallA KX KY := by
    rw [mem_compactBallA_iff, lpCrossMoment_def]
    have hcs := frobNorm_mapCrossMoment_le hμ_lp (Lp.memLp m)
    have hmul : secondMoment μ * (∫ x, ‖m x‖ ^ 2 ∂μ) ≤
        (compactRadius KX * compactRadius (convexHull ℝ KY)) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hmomX hint_m (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    exact hcs.trans ((Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq
      (mul_nonneg (compactRadius_nonneg KX) (compactRadius_nonneg _))))
  have hge : ∀ A, -2 * ‖lpCrossMoment m‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ :=
    fun A ↦ by
      rw [two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)]
      nlinarith [sq_nonneg ‖A - lpCrossMoment m‖]
  have hat : 2 * ‖lpCrossMoment m‖ ^ 2 - 4 * ⟪lpCrossMoment m, lpCrossMoment m⟫ =
      -2 * ‖lpCrossMoment m‖ ^ 2 := by
    rw [two_mul_norm_sq_sub_four_inner]; simp
  have hbdd : BddBelow ((fun A ↦ 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) '' compactBallA KX KY) :=
    ⟨-2 * ‖lpCrossMoment m‖ ^ 2, by rintro _ ⟨A, _, rfl⟩; exact hge A⟩
  have hle : sInf ((fun A ↦ 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) '' compactBallA KX KY) ≤
      -2 * ‖lpCrossMoment m‖ ^ 2 :=
    (csInf_le hbdd ⟨lpCrossMoment m, hmem, rfl⟩).trans_eq hat
  exact ⟨hmem, le_antisymm hle (le_csInf ⟨_, lpCrossMoment m, hmem, rfl⟩
    (by rintro _ ⟨A, _, rfl⟩; exact hge A))⟩

/-- Constrained Fenchel optimizer membership and identity on `compactBallB KY` for every
$m \in \mathcal{M}$. -/
theorem lpSecondMoment_mem_compactBallB {dx dy : ℕ} {μ : Measure (Eucl dx)} [IsProbabilityMeasure μ]
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) {m : Lp (Eucl dy) 2 μ}
    (hm : m ∈ compactMapSet μ KY) :
    lpSecondMoment m ∈ compactBallB KY ∧
      sSup ((fun B ↦ 2 * ⟪B, lpSecondMoment m⟫ - ‖B‖ ^ 2) '' compactBallB KY) =
        ‖lpSecondMoment m‖ ^ 2 := by
  have hK_comp : IsCompact (convexHull ℝ KY) := hKY.convexHull
  set RY : ℝ := compactRadius (convexHull ℝ KY)
  have hm_lp : MemLp (m : Eucl dx → Eucl dy) 2 μ := Lp.memLp m
  have hpsd_S : (lpSecondMoment m).PosSemidef := by
    rw [lpSecondMoment_def]; exact posSemidef_mapSecondMoment hm_lp
  have hpsd_diff : (RY ^ 2 • (1 : Matrix (Fin dy) (Fin dy) ℝ) - lpSecondMoment m).PosSemidef := by
    rw [lpSecondMoment_def, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext j k
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mapSecondMoment_apply]
      by_cases h : j = k
      · subst h; rfl
      · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim,
          ite_eq_right_iff.mpr fun h' ↦ (h h'.symm).elim, mul_zero, zero_sub, zero_sub, neg_inj]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      let ve : Eucl dy := WithLp.toLp 2 v
      have hvv : v ⬝ᵥ v = ‖ve‖ ^ 2 := by
        rw [eucl_norm_sq_eq_sum]; simp [dotProduct, ve, sq]
      have hint : ∀ j k : Fin dy, Integrable (fun x ↦ v j * (m x j * m x k) * v k) μ := fun j k ↦
        ((integrable_coord_mul_of_memLp_two hm_lp hm_lp j k).const_mul (v j)).mul_const (v k)
      have hSm : v ⬝ᵥ mapSecondMoment μ m *ᵥ v = ∫ x, ⟪ve, m x⟫ ^ 2 ∂μ := by
        have h1 : v ⬝ᵥ mapSecondMoment μ m *ᵥ v =
            ∑ j : Fin dy, ∑ k : Fin dy, ∫ x, v j * (m x j * m x k) * v k ∂μ := by
          simp only [dotProduct, Matrix.mulVec, mapSecondMoment_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
        rw [h1]
        trans ∫ x, ∑ j : Fin dy, ∑ k : Fin dy, v j * (m x j * m x k) * v k ∂μ
        · rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
          exact Finset.sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun k _ ↦ hint j k).symm
        · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [eucl_inner_eq_sum, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [ve]; ring
      have hae_cs : ∀ᵐ x ∂μ, ⟪ve, m x⟫ ^ 2 ≤ RY ^ 2 * ‖ve‖ ^ 2 :=
        (mem_compactMapSet_iff.mp hm).mono fun x hx ↦ by
          have h1 := (abs_real_inner_le_norm ve (m x)).trans
            (mul_le_mul_of_nonneg_left (norm_le_compactRadius hK_comp hx) (norm_nonneg ve))
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at hsq; linarith [show (‖ve‖ * RY) ^ 2 = RY ^ 2 * ‖ve‖ ^ 2 by ring]
      have hint_ip : Integrable (fun x ↦ ⟪ve, m x⟫ ^ 2) μ :=
        (integrable_const (RY ^ 2 * ‖ve‖ ^ 2)).mono'
          ((by fun_prop : Continuous fun z : Eucl dy ↦ ⟪ve, z⟫ ^ 2).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable m))
          (hae_cs.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
      have hle_int : ∫ x, ⟪ve, m x⟫ ^ 2 ∂μ ≤ RY ^ 2 * ‖ve‖ ^ 2 :=
        (integral_mono_ae hint_ip (integrable_const _) hae_cs).trans_eq (by simp)
      rw [hvv, hSm]; linarith
  have hmem : lpSecondMoment m ∈ compactBallB KY := ⟨hpsd_S, hpsd_diff⟩
  have hle : ∀ B, 2 * ⟪B, lpSecondMoment m⟫ - ‖B‖ ^ 2 ≤ ‖lpSecondMoment m‖ ^ 2 := fun B ↦ by
    rw [two_mul_inner_sub_norm_sq B (lpSecondMoment m)]
    nlinarith [sq_nonneg ‖B - lpSecondMoment m‖]
  have hat : 2 * ⟪lpSecondMoment m, lpSecondMoment m⟫ - ‖lpSecondMoment m‖ ^ 2 =
      ‖lpSecondMoment m‖ ^ 2 := by rw [two_mul_inner_sub_norm_sq]; simp
  refine ⟨hmem, le_antisymm (csSup_le ⟨_, lpSecondMoment m, hmem, rfl⟩
      (by rintro _ ⟨B, _, rfl⟩; exact hle B))
    (hat.symm.trans_le (le_csSup ⟨‖lpSecondMoment m‖ ^ 2, by
      rintro _ ⟨B, _, rfl⟩; exact hle B⟩ ⟨lpSecondMoment m, hmem, rfl⟩))⟩

/-- Convex cone $\mathcal{U}_K = \{ u \in C(\mathrm{conv}(K_Y)) : u \text{ is convex on }
\mathrm{conv}(K_Y) \}$ equipped with the uniform topology on $C(\mathrm{conv}(K_Y))$. -/
def compactConvexPotentials {dy : ℕ} (KY : Set (Eucl dy)) : Set C(convexHull ℝ KY, ℝ) :=
  { u | ∀ ⦃z₁ z₂ : Eucl dy⦄ (hz₁ : z₁ ∈ convexHull ℝ KY) (hz₂ : z₂ ∈ convexHull ℝ KY)
      ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      u ⟨a • z₁ + b • z₂, convex_convexHull ℝ KY hz₁ hz₂ ha hb hab⟩ ≤
        a * u ⟨z₁, hz₁⟩ + b * u ⟨z₂, hz₂⟩ }

/-- Membership characterization for `compactConvexPotentials`. -/
@[simp, grind =]
lemma mem_compactConvexPotentials_iff {dy : ℕ} {KY : Set (Eucl dy)}
    {u : C(convexHull ℝ KY, ℝ)} :
    u ∈ compactConvexPotentials KY ↔
      ∀ ⦃z₁ z₂ : Eucl dy⦄ (hz₁ : z₁ ∈ convexHull ℝ KY) (hz₂ : z₂ ∈ convexHull ℝ KY)
        ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        u ⟨a • z₁ + b • z₂, convex_convexHull ℝ KY hz₁ hz₂ ha hb hab⟩ ≤
          a * u ⟨z₁, hz₁⟩ + b * u ⟨z₂, hz₂⟩ := by rfl

/-- Zero potential belongs to `compactConvexPotentials KY`. -/
lemma zero_mem_compactConvexPotentials {dy : ℕ} (KY : Set (Eucl dy)) :
    (0 : C(convexHull ℝ KY, ℝ)) ∈ compactConvexPotentials KY := by
  intro _ _ _ _ _ _ _ _ _; simp

/-- Nonnegative conic scaling in `compactConvexPotentials KY`. -/
theorem smul_mem_compactConvexPotentials {dy : ℕ} {KY : Set (Eucl dy)}
    {u : C(convexHull ℝ KY, ℝ)} (hu : u ∈ compactConvexPotentials KY) {t : ℝ} (ht : 0 ≤ t) :
    t • u ∈ compactConvexPotentials KY := by
  intro z₁ z₂ hz₁ hz₂ a b ha hb hab
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hu hz₁ hz₂ ha hb hab) ht]

/-- Additive closure of the cone `compactConvexPotentials KY`. -/
theorem add_mem_compactConvexPotentials {dy : ℕ} {KY : Set (Eucl dy)}
    {u₁ u₂ : C(convexHull ℝ KY, ℝ)}
    (hu₁ : u₁ ∈ compactConvexPotentials KY) (hu₂ : u₂ ∈ compactConvexPotentials KY) :
    u₁ + u₂ ∈ compactConvexPotentials KY := by
  intro z₁ z₂ hz₁ hz₂ a b ha hb hab
  simp only [ContinuousMap.add_apply]
  linarith [hu₁ hz₁ hz₂ ha hb hab, hu₂ hz₁ hz₂ ha hb hab]

/-- Convexity of `compactConvexPotentials KY` in $C(\mathrm{conv}(K_Y))$. -/
theorem convex_compactConvexPotentials {dy : ℕ} (KY : Set (Eucl dy)) :
    Convex ℝ (compactConvexPotentials KY) :=
  fun _ hu₁ _ hu₂ _ _ ha hb _ ↦
    add_mem_compactConvexPotentials (smul_mem_compactConvexPotentials hu₁ ha)
      (smul_mem_compactConvexPotentials hu₂ hb)

/-- Ambient evaluation of $u \in C(\mathrm{conv}(K_Y))$ on $\mathbb{R}^{d_y}$, equal to $u(z)$ on
$\mathrm{conv}(K_Y)$ and $0$ off $\mathrm{conv}(K_Y)$. -/
def evalOnHull {dy : ℕ} {KY : Set (Eucl dy)} (u : C(convexHull ℝ KY, ℝ)) (z : Eucl dy) : ℝ :=
  have := Classical.propDecidable (z ∈ convexHull ℝ KY)
  if hz : z ∈ convexHull ℝ KY then u ⟨z, hz⟩ else 0

/-- Definitional formula for `evalOnHull`. -/
lemma evalOnHull_def {dy : ℕ} {KY : Set (Eucl dy)} (u : C(convexHull ℝ KY, ℝ)) (z : Eucl dy) :
    evalOnHull u z =
      have := Classical.propDecidable (z ∈ convexHull ℝ KY)
      if hz : z ∈ convexHull ℝ KY then u ⟨z, hz⟩ else 0 := by rfl

/-- Evaluation of `evalOnHull u` on $z \in \mathrm{conv}(K_Y)$. -/
@[simp, grind =]
lemma evalOnHull_of_mem {dy : ℕ} {KY : Set (Eucl dy)} (u : C(convexHull ℝ KY, ℝ))
    {z : Eucl dy} (hz : z ∈ convexHull ℝ KY) :
    evalOnHull u z = u ⟨z, hz⟩ := by
  rw [evalOnHull_def]
  simp only [hz, ↓reduceDIte]

/-- Evaluation of `evalOnHull u` outside $\mathrm{conv}(K_Y)$. -/
lemma evalOnHull_of_notMem {dy : ℕ} {KY : Set (Eucl dy)} (u : C(convexHull ℝ KY, ℝ))
    {z : Eucl dy} (hz : z ∉ convexHull ℝ KY) :
    evalOnHull u z = 0 := by
  rw [evalOnHull_def]
  simp only [hz, ↓reduceDIte]

/-- Extension-independence of $\int u \, d\rho$: for any measure $\rho$ with
$\mathrm{supp}(\rho) \subset K_Y$ and any ambient function $g : \mathbb{R}^{d_y} \to \mathbb{R}$
agreeing with $u$ on $\mathrm{conv}(K_Y)$,
$\int g \, d\rho = \int \mathrm{evalOnHull}(u) \, d\rho$. -/
theorem integral_evalOnHull_eq_of_eqOn {dy : ℕ} {KY : Set (Eucl dy)}
    {ρ : Measure (Eucl dy)} (hsupp : ρ.support ⊆ KY)
    (u : C(convexHull ℝ KY, ℝ)) {g : Eucl dy → ℝ}
    (hg : ∀ z (hz : z ∈ convexHull ℝ KY), g z = u ⟨z, hz⟩) :
    ∫ y, g y ∂ρ = ∫ y, evalOnHull u y ∂ρ := by
  have hae_supp : ∀ᵐ y ∂ρ, y ∈ ρ.support := Measure.support_mem_ae
  refine integral_congr_ae (hae_supp.mono fun y hy ↦ ?_)
  have hyK : y ∈ convexHull ℝ KY := subset_convexHull ℝ KY (hsupp hy)
  rw [hg y hyK, evalOnHull_of_mem u hyK]

/-- Pointwise vanishing of `evalOnHull` at the zero potential. -/
@[simp, grind =]
lemma evalOnHull_zero {dy : ℕ} {KY : Set (Eucl dy)} (z : Eucl dy) :
    evalOnHull (0 : C(convexHull ℝ KY, ℝ)) z = 0 := by
  by_cases hz : z ∈ convexHull ℝ KY <;> simp [evalOnHull_of_mem, evalOnHull_of_notMem, hz]

/-- Pointwise additivity of `evalOnHull`. -/
lemma evalOnHull_add {dy : ℕ} {KY : Set (Eucl dy)}
    (u₁ u₂ : C(convexHull ℝ KY, ℝ)) (z : Eucl dy) :
    evalOnHull (u₁ + u₂) z = evalOnHull u₁ z + evalOnHull u₂ z := by
  by_cases hz : z ∈ convexHull ℝ KY <;> simp [evalOnHull_of_mem, evalOnHull_of_notMem, hz]

/-- Pointwise homogeneity of `evalOnHull`. -/
lemma evalOnHull_smul {dy : ℕ} {KY : Set (Eucl dy)}
    (c : ℝ) (u : C(convexHull ℝ KY, ℝ)) (z : Eucl dy) :
    evalOnHull (c • u) z = c * evalOnHull u z := by
  by_cases hz : z ∈ convexHull ℝ KY <;> simp [evalOnHull_of_mem, evalOnHull_of_notMem, hz]

/-- Continuity of `evalOnHull u` on the convex hull domain `convexHull ℝ KY`. -/
lemma continuousOn_evalOnHull {dy : ℕ} {KY : Set (Eucl dy)}
    (u : C(convexHull ℝ KY, ℝ)) :
    ContinuousOn (evalOnHull u) (convexHull ℝ KY) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (convexHull ℝ KY).domRestrict (evalOnHull u) = u := by
    ext ⟨z, hz⟩; exact evalOnHull_of_mem u hz
  rw [heq]; exact u.continuous

/-- Equivalence between convexity of `evalOnHull u` on `convexHull ℝ KY` and membership of $u$
in `compactConvexPotentials KY`. -/
lemma convexOn_evalOnHull_iff {dy : ℕ} {KY : Set (Eucl dy)}
    {u : C(convexHull ℝ KY, ℝ)} :
    ConvexOn ℝ (convexHull ℝ KY) (evalOnHull u) ↔ u ∈ compactConvexPotentials KY := by
  rw [mem_compactConvexPotentials_iff]
  constructor
  · intro h z₁ z₂ hz₁ hz₂ a b ha hb hab
    simpa only [evalOnHull_of_mem u hz₁, evalOnHull_of_mem u hz₂,
      evalOnHull_of_mem u (convex_convexHull ℝ KY hz₁ hz₂ ha hb hab), smul_eq_mul] using
      h.2 hz₁ hz₂ ha hb hab
  · intro hu
    refine ⟨convex_convexHull ℝ KY, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    simpa only [evalOnHull_of_mem u hz₁, evalOnHull_of_mem u hz₂,
      evalOnHull_of_mem u (convex_convexHull ℝ KY hz₁ hz₂ ha hb hab), smul_eq_mul] using
      hu hz₁ hz₂ ha hb hab

/-- Borel measurability of `evalOnHull u` when $K_Y$ is compact. -/
lemma measurable_evalOnHull {dy : ℕ} {KY : Set (Eucl dy)} (hKY : IsCompact KY)
    (u : C(convexHull ℝ KY, ℝ)) :
    Measurable (evalOnHull u) := by
  have hK_meas : MeasurableSet (convexHull ℝ KY) := hKY.convexHull.isClosed.measurableSet
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (u.continuous.isOpen_preimage U hU)
  classical
  have hpre : evalOnHull u ⁻¹' U =
      (convexHull ℝ KY ∩ W) ∪ (if (0 : ℝ) ∈ U then (convexHull ℝ KY)ᶜ else ∅) := by
    ext z
    by_cases hz : z ∈ convexHull ℝ KY
    · have hzW : u ⟨z, hz⟩ ∈ U ↔ z ∈ W := by
        change (⟨z, hz⟩ : convexHull ℝ KY) ∈ u ⁻¹' U ↔ z ∈ W; rw [← hW_eq]; rfl
      simp only [mem_preimage, evalOnHull_of_mem u hz, mem_union, mem_inter_iff, hz, true_and]
      split_ifs <;> simp [hz, hzW]
    · simp only [mem_preimage, evalOnHull_of_notMem u hz, mem_union, mem_inter_iff, hz, false_and,
        false_or]
      split_ifs with h0 <;> simp [hz, h0]
  rw [hpre]
  refine (hK_meas.inter hW_open.measurableSet).union ?_
  split_ifs
  · exact hK_meas.compl
  · exact MeasurableSet.empty

/-- Uniform pointwise bound $| \mathrm{evalOnHull}(u)(z) | \le \lVert u \rVert_\infty$ when
$K_Y$ is compact. -/
lemma norm_evalOnHull_le {dy : ℕ} {KY : Set (Eucl dy)} (hKY : IsCompact KY)
    (u : C(convexHull ℝ KY, ℝ)) (z : Eucl dy) :
    let _ : CompactSpace (convexHull ℝ KY) :=
      isCompact_iff_compactSpace.mp (IsCompact.convexHull hKY)
    ‖evalOnHull u z‖ ≤ ‖u‖ := by
  let _ : CompactSpace (convexHull ℝ KY) :=
    isCompact_iff_compactSpace.mp (IsCompact.convexHull hKY)
  by_cases hz : z ∈ convexHull ℝ KY
  · rw [evalOnHull_of_mem u hz]; exact u.norm_coe_le_norm ⟨z, hz⟩
  · rw [evalOnHull_of_notMem u hz, norm_zero]; exact norm_nonneg u

/-- Integrability of `fun x ↦ evalOnHull u (f x)` under a finite measure when $K_Y$ is compact
and $f$ is a.e. strongly measurable. -/
lemma integrable_evalOnHull_comp {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {dy : ℕ} {KY : Set (Eucl dy)} (hKY : IsCompact KY)
    (u : C(convexHull ℝ KY, ℝ)) {f : α → Eucl dy} (hf : AEStronglyMeasurable f ρ) :
    Integrable (fun x ↦ evalOnHull u (f x)) ρ := by
  let _ : CompactSpace (convexHull ℝ KY) :=
    isCompact_iff_compactSpace.mp (IsCompact.convexHull hKY)
  exact (integrable_const ‖u‖).mono'
    ((measurable_evalOnHull hKY u).aestronglyMeasurable.comp_aemeasurable hf.aemeasurable)
    (Eventually.of_forall fun x ↦ norm_evalOnHull_le hKY u (f x))

/-- $2$-Lipschitz continuity of $u \mapsto \int \mathrm{evalOnHull}(u)(m(x)) \, d\mu(x) -
\int \mathrm{evalOnHull}(u)(y) \, d\nu(y)$ on $C(\mathrm{conv}(K_Y))$. -/
lemma lipschitz_integral_evalOnHull_diff {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) (m : Lp (Eucl dy) 2 μ) :
    let _ : CompactSpace (convexHull ℝ KY) :=
      isCompact_iff_compactSpace.mp (IsCompact.convexHull hKY)
    LipschitzWith 2 (fun u : C(convexHull ℝ KY, ℝ) ↦
      (∫ x, evalOnHull u (m x) ∂μ) - ∫ y, evalOnHull u y ∂ν) := by
  let _ : CompactSpace (convexHull ℝ KY) :=
    isCompact_iff_compactSpace.mp (IsCompact.convexHull hKY)
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  have hbd : ∀ {α : Type} [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ]
      {f : α → Eucl dy}, AEStronglyMeasurable f ρ →
      |(∫ a, evalOnHull u₁ (f a) ∂ρ) - ∫ a, evalOnHull u₂ (f a) ∂ρ| ≤ ‖u₁ - u₂‖ :=
    fun {α} _ {ρ} _ {f} hf ↦ by
      rw [← integral_sub (integrable_evalOnHull_comp hKY u₁ hf)
        (integrable_evalOnHull_comp hKY u₂ hf)]
      refine abs_integral_le_integral_abs.trans
        ((integral_mono_ae ((integrable_evalOnHull_comp hKY u₁ hf).sub
          (integrable_evalOnHull_comp hKY u₂ hf)).abs (integrable_const ‖u₁ - u₂‖)
          (Eventually.of_forall fun a ↦ ?_)).trans_eq (by simp))
      have hs : evalOnHull u₁ (f a) - evalOnHull u₂ (f a) = evalOnHull (u₁ - u₂) (f a) := by
        rw [sub_eq_add_neg u₁ u₂, evalOnHull_add, show -u₂ = (-1 : ℝ) • u₂ by simp, evalOnHull_smul]
        ring
      change |evalOnHull u₁ (f a) - evalOnHull u₂ (f a)| ≤ ‖u₁ - u₂‖
      rw [hs, ← Real.norm_eq_abs]; exact norm_evalOnHull_le hKY (u₁ - u₂) (f a)
  rw [Real.dist_eq, show ((∫ x, evalOnHull u₁ (m x) ∂μ) - ∫ y, evalOnHull u₁ y ∂ν) -
      ((∫ x, evalOnHull u₂ (m x) ∂μ) - ∫ y, evalOnHull u₂ y ∂ν) =
      ((∫ x, evalOnHull u₁ (m x) ∂μ) - ∫ x, evalOnHull u₂ (m x) ∂μ) -
        ((∫ y, evalOnHull u₁ y ∂ν) - ∫ y, evalOnHull u₂ y ∂ν) by ring,
    dist_eq_norm, NNReal.coe_two]
  have h1 : |(∫ x, evalOnHull u₁ (m x) ∂μ) - ∫ x, evalOnHull u₂ (m x) ∂μ| ≤ ‖u₁ - u₂‖ :=
    hbd (Lp.aestronglyMeasurable m)
  have h2 : |(∫ y, evalOnHull u₁ y ∂ν) - ∫ y, evalOnHull u₂ y ∂ν| ≤ ‖u₁ - u₂‖ :=
    hbd (f := fun y ↦ y) aestronglyMeasurable_id
  exact (abs_sub _ _).trans (by linarith)

/-- Convex-order indicator on `compactMapSet μ KY`: for every
$m \in \mathcal{M}$, $m \in \mathcal{C}_\nu$ if and only if
$\int u(m(x)) \, d\mu(x) \le \int u(y) \, d\nu(y)$ for all $u \in \mathcal{U}_K$; moreover, the
extended-real supremum over $u \in \mathcal{U}_K$ equals $0$ when $m \in \mathcal{C}_\nu$ and
$+\infty$ when $m \notin \mathcal{C}_\nu$. -/
theorem compact_convexOrder_indicator {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) (hsuppY : ν.support ⊆ KY)
    {m : Lp (Eucl dy) 2 μ} (hm : m ∈ compactMapSet μ KY) :
    (m ∈ admissibleMapSet μ ν ↔
      ∀ u ∈ compactConvexPotentials KY,
        ∫ x, evalOnHull u (m x) ∂μ ≤ ∫ y, evalOnHull u y ∂ν) ∧
    (m ∈ admissibleMapSet μ ν →
      (⨆ u ∈ compactConvexPotentials KY,
        (((∫ x, evalOnHull u (m x) ∂μ) - ∫ y, evalOnHull u y ∂ν : ℝ) : EReal)) = 0) ∧
    (m ∉ admissibleMapSet μ ν →
      (⨆ u ∈ compactConvexPotentials KY,
        (((∫ x, evalOnHull u (m x) ∂μ) - ∫ y, evalOnHull u y ∂ν : ℝ) : EReal)) = ⊤) := by
  obtain ⟨_, hae_ν_KY, hν_lp, _⟩ := memLp_id_two_of_support_subset_isCompact hKY hsuppY
  set K : Set (Eucl dy) := convexHull ℝ KY
  have hK_closed : IsClosed K := hKY.convexHull.isClosed
  have hfwd : m ∈ admissibleMapSet μ ν →
      ∀ u ∈ compactConvexPotentials KY,
        ∫ x, evalOnHull u (m x) ∂μ ≤ ∫ y, evalOnHull u y ∂ν := by
    intro hm_adm u hu
    obtain ⟨π, hπ, hae_π⟩ := exists_coupling_condMeanMap_ae_eq hν_lp hm_adm
    let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
    have hcomp_eq : π.condKernel ∘ₘ μ = ν := hπ.condKernel_comp
    have hν_Kc : ν Kᶜ = 0 :=
      ae_iff.mp (hae_ν_KY.mono fun _ hy ↦ subset_convexHull ℝ KY hy)
    have hae_Kc : ∀ᵐ x ∂μ, (π.condKernel x) Kᶜ = 0 := by
      have hbind : ∫⁻ x, (π.condKernel x) Kᶜ ∂μ = 0 := by
        rw [← Measure.bind_apply hK_closed.isOpen_compl.measurableSet π.condKernel.aemeasurable,
          hcomp_eq, hν_Kc]
      exact (lintegral_eq_zero_iff
        (Kernel.measurable_coe π.condKernel hK_closed.isOpen_compl.measurableSet)).mp hbind
    have hae_id : ∀ᵐ x ∂μ, Integrable (id : Eucl dy → Eucl dy) (π.condKernel x) :=
      Measure.ae_integrable_of_integrable_comp
        (hcomp_eq.symm ▸ (hasFiniteFirstMoment_of_memLp_two hν_lp).integrable_id)
    have hu_ν : Integrable (evalOnHull u) ν :=
      integrable_evalOnHull_comp hKY u aestronglyMeasurable_id
    have hu_comp : Integrable (evalOnHull u) ((π.condKernel ∘ₖ Kernel.const Unit μ) ()) :=
      Measure.comp_eq_comp_const_apply.symm ▸ (hcomp_eq.symm ▸ hu_ν)
    have hu_k_int : Integrable (fun x ↦ ∫ y, evalOnHull u y ∂(π.condKernel x)) μ := by
      simpa using hu_comp.integral_comp
    have hu_k_eq : ∫ x, (∫ y, evalOnHull u y ∂(π.condKernel x)) ∂μ =
        ∫ y, evalOnHull u y ∂ν := by
      rw [show (∫ x, (∫ y, evalOnHull u y ∂(π.condKernel x)) ∂μ) =
          ∫ y, evalOnHull u y ∂(π.condKernel ∘ₘ μ) by
        rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hu_comp]; simp, hcomp_eq]
    have hae_jensen : ∀ᵐ x ∂μ,
        evalOnHull u (m x) ≤ ∫ y, evalOnHull u y ∂(π.condKernel x) := by
      filter_upwards [hae_π, hae_Kc, hae_id] with x hx_π hx_Kc hx_id
      rw [← hx_π, condMeanMap_apply]
      exact (convexOn_evalOnHull_iff.mpr hu).map_integral_le (continuousOn_evalOnHull u)
        hK_closed (ae_iff.mpr hx_Kc) hx_id
        (integrable_evalOnHull_comp hKY u aestronglyMeasurable_id)
    exact (integral_mono_ae (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m))
      hu_k_int hae_jensen).trans_eq hu_k_eq
  have hbwd : (∀ u ∈ compactConvexPotentials KY,
      ∫ x, evalOnHull u (m x) ∂μ ≤ ∫ y, evalOnHull u y ∂ν) → m ∈ admissibleMapSet μ ν := by
    intro hall
    have hη_lp : MemLp (id : Eucl dy → Eucl dy) 2 (lpPushforward m) := by
      rw [lpPushforward_def]
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        (Lp.aestronglyMeasurable m).aemeasurable).mpr (Lp.memLp m)
    have _ : IsProbabilityMeasure (lpPushforward m) := by
      rw [lpPushforward_def]
      exact (Measure.isProbabilityMeasure_map_iff
        (Lp.aestronglyMeasurable m).aemeasurable).mpr inferInstance
    rw [mem_admissibleMapSet_iff, (strassen_characterization
      (hasFiniteFirstMoment_of_memLp_two hη_lp) (hasFiniteFirstMoment_of_memLp_two hν_lp)).1]
    intro L w hw_conv hw_lip
    let u₀ : C(convexHull ℝ KY, ℝ) := ⟨fun z ↦ w z.1, hw_lip.continuous.comp continuous_subtype_val⟩
    have hu₀_mem : u₀ ∈ compactConvexPotentials KY := fun z₁ z₂ _ _ a b ha hb hab ↦ by
      change w (a • z₁ + b • z₂) ≤ a * w z₁ + b * w z₂
      simpa only [smul_eq_mul] using hw_conv.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
    have hm_eq : ∫ z, w z ∂(lpPushforward m) = ∫ x, evalOnHull u₀ (m x) ∂μ := by
      rw [lpPushforward_def, integral_map (Lp.aestronglyMeasurable m).aemeasurable
        hw_lip.continuous.aestronglyMeasurable]
      exact integral_congr_ae ((mem_compactMapSet_iff.mp hm).mono fun x hx ↦ by
        dsimp only; rw [evalOnHull_of_mem u₀ hx]; rfl)
    rw [hm_eq, integral_evalOnHull_eq_of_eqOn hsuppY u₀ fun _ _ ↦ rfl]
    exact hall u₀ hu₀_mem
  refine ⟨⟨hfwd, hbwd⟩, fun hadm ↦ ?_, fun hnot ↦ ?_⟩
  · refine le_antisymm (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (by linarith [hfwd hadm u hu]))
      (le_iSup₂_of_le 0 (zero_mem_compactConvexPotentials KY) (by simp [evalOnHull_zero]))
  · have hnot_all : ¬ ∀ u ∈ compactConvexPotentials KY,
        ∫ x, evalOnHull u (m x) ∂μ ≤ ∫ y, evalOnHull u y ∂ν := fun h ↦ hnot (hbwd h)
    push Not at hnot_all
    obtain ⟨u₀, hu₀_mem, hgt⟩ := hnot_all
    set δ : ℝ := (∫ x, evalOnHull u₀ (m x) ∂μ) - ∫ y, evalOnHull u₀ y ∂ν
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact bot_le
    | top => exact absurd hb (lt_irrefl _)
    | coe r =>
      set cr : ℝ := r / δ + 1
      set t : ℝ := max 0 cr
      refine le_iSup₂_of_le (t • u₀) (smul_mem_compactConvexPotentials hu₀_mem (le_max_left 0 cr))
        (EReal.coe_le_coe_iff.mpr ?_)
      have h1 : ∫ x, evalOnHull (t • u₀) (m x) ∂μ = t * ∫ x, evalOnHull u₀ (m x) ∂μ := by
        simp_rw [evalOnHull_smul]; exact integral_const_mul t _
      have h2 : ∫ y, evalOnHull (t • u₀) y ∂ν = t * ∫ y, evalOnHull u₀ y ∂ν := by
        simp_rw [evalOnHull_smul]; exact integral_const_mul t _
      rw [h1, h2]
      have hmul := mul_le_mul_of_nonneg_right (le_max_right 0 cr : cr ≤ t) hδ_pos.le
      have hsimp : cr * δ = r + δ := by dsimp only [cr]; field_simp [hδ_pos.ne']
      linarith

end Papers.arxiv_2608_25145

end
