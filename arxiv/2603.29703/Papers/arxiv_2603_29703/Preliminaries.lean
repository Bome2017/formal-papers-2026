module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On Lipschitzian properties of
   multifunctions defined implicitly by "split" feasibility problems", arXiv:2603.29703,
   https://arxiv.org/abs/2603.29703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.MetricRegularity.Subtransversality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.GradientFlow.Slope

import TauCeti.Topology.MetricSpace.Ekeland
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Preliminaries for Parametric Split Feasibility Problems

Formalization of Sections 1 and 2 of Amos Uderzo, "On Lipschitzian properties of multifunctions
defined implicitly by 'split' feasibility problems" (`arXiv:2603.29703`), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **SFP & merit**: `solMap`, `isClosed_solMap`, `convex_solMap`, `meritAQ`, `meritC`, `meritFun`,
  `solMap_eq_sublevel_meritFun`, `solMap_eq_level_meritFun`, `lipschitzWith_meritFun_right`,
  `continuous_meritFun_right`, `convexOn_meritFun_right`.
- **Lipschitzian properties & moduli**: `IsLipLscAtWith`, `IsLipLscAt`, `exactLipLscBound`,
  `IsCalmMultiAtWith`, `IsCalmMultiAt`, `exactCalmMultiBound`, `IsIsolatedCalmAt`,
  `IsLipUscAtWith`, `IsLipUscAt`, `exactLipUscBound`, `HasAubinAroundWith`, `HasAubinAround`,
  `exactAubinBound`, implication lemmas and counterexamples, `IsLscMultiAt`,
  `IsInnerSemicontinuousAt`, `IsMapCalmAtMetricWith`, `IsMapCalmAtMetric`, `exactMapCalmBound`,
  `IsUnifCalmAtWith`, `IsUnifCalmAt`, `exactUnifCalmBound`, `IsMapLipAroundWith`, `IsMapLipAround`,
  `exactMapLipBound`, `IsJointLipAroundWith`, `IsJointLipAround`, `exactJointLipBound`,
  `IsLocallyCompactAround`.
- **Slope, Basic Lemma & scalarization**: `partialStrongSlope`, `partialSlopeModulus`,
  `basic_lemma`, `continuousAt_meritFun_left`, `hasAubinAround_iff_locallyLipschitz_infDist`,
  `hasAubinAround_iff_isMapLipAround_infDist_of_nonempty`.

## Source correspondence

Anchored to `Reich80b.tex` (Section 1 and Sections 2.1–2.2):

- Split feasibility solution map & Proposition 2.1: `solMap`, `isClosed_solMap`, `convex_solMap`,
  `meritFun`, `solMap_eq_sublevel_meritFun`, `solMap_eq_level_meritFun`,
  `lipschitzWith_meritFun_right`, `continuous_meritFun_right`, `convexOn_meritFun_right`.
- Definition 2.1 (Lipschitzian properties & moduli), implication diagram & counterexamples,
  lower/inner semicontinuity, local compactness, single-valued/uniform/joint Lipschitzian notions:
  `IsLipLscAtWith`, `IsCalmMultiAtWith`, `IsIsolatedCalmAt`, `IsLipUscAtWith`,
  `HasAubinAroundWith`, `IsLscMultiAt`, `IsInnerSemicontinuousAt`, `IsLocallyCompactAround`,
  `IsMapCalmAtMetricWith`, `IsMapLipAroundWith`, `IsUnifCalmAtWith`, `IsJointLipAroundWith`.
- Partial strong slope, Lemma 2.1 (Basic Lemma), Lemma 2.2, Proposition 2.2:
  `partialStrongSlope`, `partialSlopeModulus`, `basic_lemma`, `continuousAt_meritFun_left`,
  `hasAubinAround_iff_locallyLipschitz_infDist`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_29703

private lemma real_le_of_forall_pos_le_add {a b : ℝ} (h : ∀ ε > 0, a ≤ b + ε) : a ≤ b := by
  by_contra hlt; push Not at hlt; linarith [h ((a - b) / 2) (by linarith)]

/-! ### Parameterized SFP solution map and merit scalarization -/

section MeritC
variable {P X : Type*} [NormedAddCommGroup X]
/-- Domain-space distance residual $\nu_C(p, x) = \mathrm{dist}(x, C(p))$. -/
noncomputable def meritC (C : P → Set X) (p : P) (x : X) : ℝ := Metric.infDist x (C p)
lemma meritC_def (C : P → Set X) (p : P) (x : X) : meritC C p x = Metric.infDist x (C p) := rfl
lemma meritC_nonneg {C : P → Set X} {p : P} {x : X} : 0 ≤ meritC C p x := Metric.infDist_nonneg
lemma meritC_eq_zero_iff {C : P → Set X} {p : P} {x : X}
    (hC_ne : (C p).Nonempty) (hC_cl : IsClosed (C p)) : meritC C p x = 0 ↔ x ∈ C p :=
  (hC_cl.mem_iff_infDist_zero hC_ne).symm
end MeritC

section SFPAndMerit
variable {P X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Solution map $\Sigma(p) = \{x \in C(p) \mid A(p, x) \in Q(p)\}$ of a parameterized SFP. -/
def solMap (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p : P) : Set X :=
  {x ∈ C p | A p x ∈ Q p}
lemma solMap_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p : P) :
    solMap C Q A p = {x ∈ C p | A p x ∈ Q p} := rfl
@[simp, grind =] lemma mem_solMap_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p : P} {x : X} : x ∈ solMap C Q A p ↔ x ∈ C p ∧ A p x ∈ Q p := Iff.rfl
lemma solMap_eq_inter_preimage (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p : P) :
    solMap C Q A p = C p ∩ (A p) ⁻¹' (Q p) := rfl
/-- If `C p` and `Q p` are closed, then `solMap C Q A p` is closed. -/
theorem isClosed_solMap {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p : P}
    (hC : IsClosed (C p)) (hQ : IsClosed (Q p)) : IsClosed (solMap C Q A p) :=
  hC.inter (hQ.preimage (A p).continuous)
/-- If `C p` and `Q p` are convex, then `solMap C Q A p` is convex. -/
theorem convex_solMap {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p : P}
    (hC : Convex ℝ (C p)) (hQ : Convex ℝ (Q p)) : Convex ℝ (solMap C Q A p) :=
  hC.inter (hQ.linear_preimage (A p).toLinearMap)
/-- Image-space distance residual $\nu_{A,Q}(p, x) = \mathrm{dist}(A(p, x), Q(p))$. -/
noncomputable def meritAQ (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p : P) (x : X) : ℝ :=
  Metric.infDist (A p x) (Q p)
lemma meritAQ_def (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p : P) (x : X) :
    meritAQ Q A p x = Metric.infDist (A p x) (Q p) := rfl
lemma meritAQ_nonneg {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p : P} {x : X} :
    0 ≤ meritAQ Q A p x := Metric.infDist_nonneg
lemma meritAQ_eq_zero_iff {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p : P} {x : X}
    (hQ_ne : (Q p).Nonempty) (hQ_cl : IsClosed (Q p)) : meritAQ Q A p x = 0 ↔ A p x ∈ Q p :=
  (hQ_cl.mem_iff_infDist_zero hQ_ne).symm
/-- Merit function $\nu(p, x) = \mathrm{dist}(A(p, x), Q(p)) + \mathrm{dist}(x, C(p))$. -/
noncomputable def meritFun (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p : P) (x : X) : ℝ :=
  Metric.infDist (A p x) (Q p) + Metric.infDist x (C p)
lemma meritFun_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p : P) (x : X) :
    meritFun C Q A p x = Metric.infDist (A p x) (Q p) + Metric.infDist x (C p) := rfl
lemma meritFun_eq_meritAQ_add_meritC (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p : P) (x : X) : meritFun C Q A p x = meritAQ Q A p x + meritC C p x := rfl
lemma meritFun_nonneg {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p : P} {x : X} :
    0 ≤ meritFun C Q A p x := add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg
lemma meritFun_eq_zero_iff_mem_solMap {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p : P} {x : X} (hC_ne : (C p).Nonempty) (hC_cl : IsClosed (C p))
    (hQ_ne : (Q p).Nonempty) (hQ_cl : IsClosed (Q p)) :
    meritFun C Q A p x = 0 ↔ x ∈ solMap C Q A p := by
  rw [meritFun_eq_meritAQ_add_meritC, add_eq_zero_iff_of_nonneg meritAQ_nonneg meritC_nonneg,
    meritAQ_eq_zero_iff hQ_ne hQ_cl, meritC_eq_zero_iff hC_ne hC_cl, mem_solMap_iff, and_comm]
/-- Scalarization of `solMap C Q A p` as the $0$-sublevel set of `meritFun C Q A p`. -/
theorem solMap_eq_sublevel_meritFun {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p : P}
    (hC_ne : (C p).Nonempty) (hC_cl : IsClosed (C p))
    (hQ_ne : (Q p).Nonempty) (hQ_cl : IsClosed (Q p)) :
    solMap C Q A p = {x | meritFun C Q A p x ≤ 0} := by
  ext x; simp only [Set.mem_ofPred_eq]
  rw [← meritFun_eq_zero_iff_mem_solMap hC_ne hC_cl hQ_ne hQ_cl]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h meritFun_nonneg⟩
/-- Scalarization of `solMap C Q A p` as the $0$-level set of `meritFun C Q A p`. -/
theorem solMap_eq_level_meritFun {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p : P}
    (hC_ne : (C p).Nonempty) (hC_cl : IsClosed (C p))
    (hQ_ne : (Q p).Nonempty) (hQ_cl : IsClosed (Q p)) :
    solMap C Q A p = {x | meritFun C Q A p x = 0} := by
  ext x; exact (meritFun_eq_zero_iff_mem_solMap hC_ne hC_cl hQ_ne hQ_cl).symm
/-- For every `p`, `x ↦ meritFun C Q A p x` is Lipschitz with constant `‖A p‖₊ + 1`. -/
theorem lipschitzWith_meritFun_right (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p : P) : LipschitzWith (‖A p‖₊ + 1) (meritFun C Q A p) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hQ := (Metric.lipschitz_infDist_pt (Q p)).dist_le_mul (A p x) (A p y)
  have hC := (Metric.lipschitz_infDist_pt (C p)).dist_le_mul x y
  have hA : dist (A p x) (A p y) ≤ ‖A p‖ * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact (A p).le_opNorm (x - y)
  have htri : dist (meritFun C Q A p x) (meritFun C Q A p y) ≤
      dist (Metric.infDist (A p x) (Q p)) (Metric.infDist (A p y) (Q p)) +
        dist (Metric.infDist x (C p)) (Metric.infDist y (C p)) := by
    rw [meritFun_def, meritFun_def, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (congrArg abs (by ring)).le.trans (abs_add_le _ _)
  calc dist (meritFun C Q A p x) (meritFun C Q A p y)
      ≤ 1 * dist (A p x) (A p y) + 1 * dist x y := htri.trans (add_le_add hQ hC)
    _ ≤ ‖A p‖ * dist x y + dist x y := by linarith
    _ = ↑(‖A p‖₊ + 1) * dist x y := by simp [add_mul]
/-- For every `p`, `x ↦ meritFun C Q A p x` is continuous on `X`. -/
theorem continuous_meritFun_right (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p : P) :
    Continuous (meritFun C Q A p) := (lipschitzWith_meritFun_right C Q A p).continuous
private lemma convexOn_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) :
    ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist x S) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ real_le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨y₁, hy₁, hdy₁⟩ := (Metric.infDist_lt_iff hS_ne).mp (lt_add_of_pos_right _ hε)
  obtain ⟨y₂, hy₂, hdy₂⟩ := (Metric.infDist_lt_iff hS_ne).mp (lt_add_of_pos_right _ hε)
  have hdist : Metric.infDist (a • x₁ + b • x₂) S ≤ a * dist x₁ y₁ + b * dist x₂ y₂ := by
    refine (Metric.infDist_le_dist_of_mem (hS_conv hy₁ hy₂ ha hb hab)).trans ?_
    rw [dist_eq_norm, show a • x₁ + b • x₂ - (a • y₁ + b • y₂) =
      a • (x₁ - y₁) + b • (x₂ - y₂) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      ← dist_eq_norm, ← dist_eq_norm]
  have hbound : a * dist x₁ y₁ + b * dist x₂ y₂ ≤
      a * (Metric.infDist x₁ S + ε) + b * (Metric.infDist x₂ S + ε) :=
    add_le_add (mul_le_mul_of_nonneg_left hdy₁.le ha) (mul_le_mul_of_nonneg_left hdy₂.le hb)
  have hcalc : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  linarith [hdist.trans hbound]
/-- For every `p`, if `C p` and `Q p` are nonempty and convex, then `x ↦ meritFun C Q A p x` is
convex on `X`. -/
theorem convexOn_meritFun_right {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p : P}
    (hC_ne : (C p).Nonempty) (hC_conv : Convex ℝ (C p))
    (hQ_ne : (Q p).Nonempty) (hQ_conv : Convex ℝ (Q p)) :
    ConvexOn ℝ Set.univ (meritFun C Q A p) := by
  have hAQ : ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist (A p x) (Q p)) :=
    ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      simpa [map_add, map_smul] using (convexOn_infDist hQ_ne hQ_conv).2
        (Set.mem_univ (A p x₁)) (Set.mem_univ (A p x₂)) ha hb hab⟩
  exact hAQ.add (convexOn_infDist hC_ne hC_conv)
end SFPAndMerit

/-! ### Private `sInf` modulus helpers -/

section ModulusHelpers
private lemma sInf_ofReal_le_of_mem {Q : ℝ → Prop} {ℓ : ℝ} (hℓ : Q ℓ) :
    sInf {q : ℝ≥0∞ | ∃ r : ℝ, Q r ∧ q = ENNReal.ofReal r} ≤ ENNReal.ofReal ℓ := sInf_le ⟨ℓ, hℓ, rfl⟩
private lemma exists_lt_of_sInf_ofReal_lt {Q : ℝ → Prop} {γ : ℝ}
    (h : sInf {q : ℝ≥0∞ | ∃ r : ℝ, Q r ∧ q = ENNReal.ofReal r} < ENNReal.ofReal γ) :
    ∃ ℓ : ℝ, ℓ < γ ∧ Q ℓ := by
  obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hq⟩ := sInf_lt_iff.mp h
  have hγ : 0 < γ := by
    by_contra hγ0; push Not at hγ0; rw [ENNReal.ofReal_of_nonpos hγ0] at hq; exact not_lt_bot hq
  exact ⟨ℓ, (ENNReal.ofReal_lt_ofReal_iff hγ).mp hq, hℓ⟩
private lemma mem_of_sInf_ofReal_lt {Q : ℝ → Prop}
    (hmono : ∀ ⦃ℓ₁ ℓ₂ : ℝ⦄, Q ℓ₁ → ℓ₁ ≤ ℓ₂ → Q ℓ₂) {γ : ℝ}
    (h : sInf {q : ℝ≥0∞ | ∃ r : ℝ, Q r ∧ q = ENNReal.ofReal r} < ENNReal.ofReal γ) : Q γ :=
  let ⟨_, hℓγ, hℓ⟩ := exists_lt_of_sInf_ofReal_lt h; hmono hℓ hℓγ.le
private lemma sInf_ofReal_le_of_forall_gt {Q : ℝ → Prop} {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → Q γ) :
    sInf {q : ℝ≥0∞ | ∃ r : ℝ, Q r ∧ q = ENNReal.ofReal r} ≤ b := by
  by_cases hb : b = ⊤
  · subst hb; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : b < ENNReal.ofReal (b.toReal + (ε : ℝ)) := by
    simpa [ENNReal.ofReal_toReal hb] using
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (lt_add_of_pos_right b.toReal (NNReal.coe_pos.mpr hε))
  refine (sInf_ofReal_le_of_mem (h (b.toReal + (ε : ℝ)) hlt)).trans ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg, ENNReal.ofReal_toReal hb,
    ENNReal.ofReal_coe_nnreal]
private lemma exists_iff_sInf_ofReal_ne_top {Q : ℝ → Prop} :
    (∃ ℓ : ℝ, Q ℓ) ↔ sInf {q : ℝ≥0∞ | ∃ r : ℝ, Q r ∧ q = ENNReal.ofReal r} ≠ ⊤ :=
  ⟨fun ⟨_, hℓ⟩ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_ofReal_le_of_mem hℓ),
    fun hne ↦ by
      by_contra hno; apply hne
      rw [show {q : ℝ≥0∞ | ∃ r : ℝ, Q r ∧ q = ENNReal.ofReal r} = ∅ from
        Set.eq_empty_of_forall_notMem fun _ ⟨r, hr, _⟩ ↦ hno ⟨r, hr⟩, sInf_empty]⟩
end ModulusHelpers

/-! ### Multifunction Lipschitzian properties, moduli, and semicontinuity -/

section MultifunctionLipschitzian
variable {P X : Type*} [MetricSpace P] [MetricSpace X]

/-- `F : P → Set X` is Lipschitz lower semicontinuous at `(p₀, x₀)` with constant `ℓ > 0`. -/
def IsLipLscAtWith (F : P → Set X) (p₀ : P) (x₀ : X) (ℓ : ℝ) : Prop :=
  (p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0,
    ∀ p ∈ Metric.closedBall p₀ δ, (F p ∩ Metric.closedBall x₀ (ℓ * dist p p₀)).Nonempty
section LipLscAPI
variable {F : P → Set X} {p₀ : P} {x₀ : X}
lemma isLipLscAtWith_def (F : P → Set X) (p₀ : P) (x₀ : X) (ℓ : ℝ) : IsLipLscAtWith F p₀ x₀ ℓ =
    ((p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0,
      ∀ p ∈ Metric.closedBall p₀ δ, (F p ∩ Metric.closedBall x₀ (ℓ * dist p p₀)).Nonempty) := rfl
@[simp, grind =] lemma isLipLscAtWith_iff {ℓ : ℝ} : IsLipLscAtWith F p₀ x₀ ℓ ↔
    (p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0,
      ∀ p ∈ Metric.closedBall p₀ δ, (F p ∩ Metric.closedBall x₀ (ℓ * dist p p₀)).Nonempty := Iff.rfl
lemma IsLipLscAtWith.mem_graph {ℓ : ℝ} (h : IsLipLscAtWith F p₀ x₀ ℓ) :
    (p₀, x₀) ∈ SetValuedMap.graph F := h.1
lemma IsLipLscAtWith.pos {ℓ : ℝ} (h : IsLipLscAtWith F p₀ x₀ ℓ) : 0 < ℓ := h.2.1
lemma IsLipLscAtWith.mono {ℓ₁ ℓ₂ : ℝ} (h : IsLipLscAtWith F p₀ x₀ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    IsLipLscAtWith F p₀ x₀ ℓ₂ :=
  let ⟨hgph, hℓ₁, δ, hδ, hball⟩ := h
  ⟨hgph, hℓ₁.trans_le hle, δ, hδ, fun p hp ↦ (hball p hp).mono (Set.inter_subset_inter_right _
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hle dist_nonneg)))⟩
/-- Lipschitz lower semicontinuity of `F : P → Set X` at `(p₀, x₀)`. -/
def IsLipLscAt (F : P → Set X) (p₀ : P) (x₀ : X) : Prop := ∃ ℓ : ℝ, IsLipLscAtWith F p₀ x₀ ℓ
lemma isLipLscAt_def : IsLipLscAt F p₀ x₀ = ∃ ℓ : ℝ, IsLipLscAtWith F p₀ x₀ ℓ := rfl
@[simp, grind =] lemma isLipLscAt_iff :
    IsLipLscAt F p₀ x₀ ↔ ∃ ℓ : ℝ, IsLipLscAtWith F p₀ x₀ ℓ := Iff.rfl
lemma IsLipLscAt.mem_graph (h : IsLipLscAt F p₀ x₀) : (p₀, x₀) ∈ SetValuedMap.graph F :=
  let ⟨_, hℓ⟩ := h; hℓ.mem_graph
/-- Exact Lipschitz lower semicontinuity bound `Liplsc(F; p₀, x₀)` in `ℝ≥0∞`. -/
noncomputable def exactLipLscBound (F : P → Set X) (p₀ : P) (x₀ : X) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsLipLscAtWith F p₀ x₀ ℓ ∧ q = ENNReal.ofReal ℓ}
lemma exactLipLscBound_def : exactLipLscBound F p₀ x₀ =
    sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsLipLscAtWith F p₀ x₀ ℓ ∧ q = ENNReal.ofReal ℓ} := rfl
lemma exactLipLscBound_le_of_isLipLscAtWith {ℓ : ℝ} (h : IsLipLscAtWith F p₀ x₀ ℓ) :
    exactLipLscBound F p₀ x₀ ≤ ENNReal.ofReal ℓ := sInf_ofReal_le_of_mem h
lemma exists_isLipLscAtWith_of_lt_exactLipLscBound {γ : ℝ}
    (h : exactLipLscBound F p₀ x₀ < ENNReal.ofReal γ) :
    ∃ ℓ : ℝ, ℓ < γ ∧ IsLipLscAtWith F p₀ x₀ ℓ := exists_lt_of_sInf_ofReal_lt h
lemma isLipLscAtWith_of_exactLipLscBound_lt {γ : ℝ}
    (h : exactLipLscBound F p₀ x₀ < ENNReal.ofReal γ) : IsLipLscAtWith F p₀ x₀ γ :=
  mem_of_sInf_ofReal_lt (fun _ _ h₁ hle ↦ h₁.mono hle) h
lemma exactLipLscBound_le_of_forall_gt {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → IsLipLscAtWith F p₀ x₀ γ) :
    exactLipLscBound F p₀ x₀ ≤ b := sInf_ofReal_le_of_forall_gt h
lemma isLipLscAt_iff_exactLipLscBound_ne_top :
    IsLipLscAt F p₀ x₀ ↔ exactLipLscBound F p₀ x₀ ≠ ⊤ := exists_iff_sInf_ofReal_ne_top
end LipLscAPI

/-- Calmness of `F : P → Set X` at `(p₀, x₀)` with constant `ℓ > 0`. -/
def IsCalmMultiAtWith (F : P → Set X) (p₀ : P) (x₀ : X) (ℓ : ℝ) : Prop :=
  (p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0, ∃ ζ > 0,
    ∀ p ∈ Metric.closedBall p₀ δ,
      F p ∩ Metric.closedBall x₀ ζ ⊆ Metric.cthickening (ℓ * dist p p₀) (F p₀)
section CalmMultiAPI
variable {F : P → Set X} {p₀ : P} {x₀ : X}
lemma isCalmMultiAtWith_def (F : P → Set X) (p₀ : P) (x₀ : X) (ℓ : ℝ) :
    IsCalmMultiAtWith F p₀ x₀ ℓ = ((p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0, ∃ ζ > 0,
      ∀ p ∈ Metric.closedBall p₀ δ,
        F p ∩ Metric.closedBall x₀ ζ ⊆ Metric.cthickening (ℓ * dist p p₀) (F p₀)) := rfl
@[simp, grind =] lemma isCalmMultiAtWith_iff {ℓ : ℝ} : IsCalmMultiAtWith F p₀ x₀ ℓ ↔
    (p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0, ∃ ζ > 0, ∀ p ∈ Metric.closedBall p₀ δ,
      F p ∩ Metric.closedBall x₀ ζ ⊆ Metric.cthickening (ℓ * dist p p₀) (F p₀) := Iff.rfl
lemma IsCalmMultiAtWith.mem_graph {ℓ : ℝ} (h : IsCalmMultiAtWith F p₀ x₀ ℓ) :
    (p₀, x₀) ∈ SetValuedMap.graph F := h.1
lemma IsCalmMultiAtWith.pos {ℓ : ℝ} (h : IsCalmMultiAtWith F p₀ x₀ ℓ) : 0 < ℓ := h.2.1
lemma IsCalmMultiAtWith.mono {ℓ₁ ℓ₂ : ℝ} (h : IsCalmMultiAtWith F p₀ x₀ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    IsCalmMultiAtWith F p₀ x₀ ℓ₂ :=
  let ⟨hgph, hℓ₁, δ, hδ, ζ, hζ, hcalm⟩ := h
  ⟨hgph, hℓ₁.trans_le hle, δ, hδ, ζ, hζ, fun p hp ↦ (hcalm p hp).trans
    (Metric.cthickening_mono (mul_le_mul_of_nonneg_right hle dist_nonneg) _)⟩
/-- Calmness of a set-valued map `F : P → Set X` at `(p₀, x₀)`. -/
def IsCalmMultiAt (F : P → Set X) (p₀ : P) (x₀ : X) : Prop := ∃ ℓ : ℝ, IsCalmMultiAtWith F p₀ x₀ ℓ
lemma isCalmMultiAt_def : IsCalmMultiAt F p₀ x₀ = ∃ ℓ : ℝ, IsCalmMultiAtWith F p₀ x₀ ℓ := rfl
@[simp, grind =] lemma isCalmMultiAt_iff :
    IsCalmMultiAt F p₀ x₀ ↔ ∃ ℓ : ℝ, IsCalmMultiAtWith F p₀ x₀ ℓ := Iff.rfl
lemma IsCalmMultiAt.mem_graph (h : IsCalmMultiAt F p₀ x₀) : (p₀, x₀) ∈ SetValuedMap.graph F :=
  let ⟨_, hℓ⟩ := h; hℓ.mem_graph
/-- Exact calmness bound `clm(F; p₀, x₀)` in `ℝ≥0∞`. -/
noncomputable def exactCalmMultiBound (F : P → Set X) (p₀ : P) (x₀ : X) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsCalmMultiAtWith F p₀ x₀ ℓ ∧ q = ENNReal.ofReal ℓ}
lemma exactCalmMultiBound_def : exactCalmMultiBound F p₀ x₀ =
    sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsCalmMultiAtWith F p₀ x₀ ℓ ∧ q = ENNReal.ofReal ℓ} := rfl
lemma exactCalmMultiBound_le_of_isCalmMultiAtWith {ℓ : ℝ} (h : IsCalmMultiAtWith F p₀ x₀ ℓ) :
    exactCalmMultiBound F p₀ x₀ ≤ ENNReal.ofReal ℓ := sInf_ofReal_le_of_mem h
lemma exists_isCalmMultiAtWith_of_lt_exactCalmMultiBound {γ : ℝ}
    (h : exactCalmMultiBound F p₀ x₀ < ENNReal.ofReal γ) :
    ∃ ℓ : ℝ, ℓ < γ ∧ IsCalmMultiAtWith F p₀ x₀ ℓ := exists_lt_of_sInf_ofReal_lt h
lemma isCalmMultiAtWith_of_exactCalmMultiBound_lt {γ : ℝ}
    (h : exactCalmMultiBound F p₀ x₀ < ENNReal.ofReal γ) : IsCalmMultiAtWith F p₀ x₀ γ :=
  mem_of_sInf_ofReal_lt (fun _ _ h₁ hle ↦ h₁.mono hle) h
lemma exactCalmMultiBound_le_of_forall_gt {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → IsCalmMultiAtWith F p₀ x₀ γ) :
    exactCalmMultiBound F p₀ x₀ ≤ b := sInf_ofReal_le_of_forall_gt h
lemma isCalmMultiAt_iff_exactCalmMultiBound_ne_top :
    IsCalmMultiAt F p₀ x₀ ↔ exactCalmMultiBound F p₀ x₀ ≠ ⊤ := exists_iff_sInf_ofReal_ne_top
end CalmMultiAPI

/-- Isolated calmness of `F : P → Set X` at `(p₀, x₀)`. -/
def IsIsolatedCalmAt (F : P → Set X) (p₀ : P) (x₀ : X) : Prop :=
  IsCalmMultiAt F p₀ x₀ ∧ ∃ η₀ > 0, F p₀ ∩ Metric.closedBall x₀ η₀ = {x₀}
lemma isIsolatedCalmAt_def (F : P → Set X) (p₀ : P) (x₀ : X) : IsIsolatedCalmAt F p₀ x₀ =
    (IsCalmMultiAt F p₀ x₀ ∧ ∃ η₀ > 0, F p₀ ∩ Metric.closedBall x₀ η₀ = {x₀}) := rfl
@[simp, grind =] lemma isIsolatedCalmAt_iff {F : P → Set X} {p₀ : P} {x₀ : X} :
    IsIsolatedCalmAt F p₀ x₀ ↔
      IsCalmMultiAt F p₀ x₀ ∧ ∃ η₀ > 0, F p₀ ∩ Metric.closedBall x₀ η₀ = {x₀} := Iff.rfl
lemma IsIsolatedCalmAt.isCalmMultiAt {F : P → Set X} {p₀ : P} {x₀ : X}
    (h : IsIsolatedCalmAt F p₀ x₀) : IsCalmMultiAt F p₀ x₀ := h.1
lemma IsIsolatedCalmAt.mem_graph {F : P → Set X} {p₀ : P} {x₀ : X}
    (h : IsIsolatedCalmAt F p₀ x₀) : (p₀, x₀) ∈ SetValuedMap.graph F := h.1.mem_graph

/-- Ball-localization characterization of `IsIsolatedCalmAt`. -/
theorem isIsolatedCalmAt_iff_subset_closedBall {F : P → Set X} {p₀ : P} {x₀ : X} :
    IsIsolatedCalmAt F p₀ x₀ ↔
      (p₀, x₀) ∈ SetValuedMap.graph F ∧ ∃ δ > 0, ∃ ζ > 0, ∃ ℓ > 0,
        ∀ p ∈ Metric.closedBall p₀ δ,
          F p ∩ Metric.closedBall x₀ ζ ⊆ Metric.closedBall x₀ (ℓ * dist p p₀) := by
  constructor
  · rintro ⟨⟨ℓ, hgph, hℓ, δ, hδ, ζ, hζ, hcalm⟩, η₀, hη₀, hiso⟩
    have hx₀F : x₀ ∈ F p₀ := SetValuedMap.mem_graph_iff.mp hgph
    refine ⟨hgph, min δ (η₀ / (4 * ℓ)), by positivity, min ζ (η₀ / 4), by positivity, ℓ, hℓ, ?_⟩
    intro p hp y ⟨hyF, hyζ⟩
    have hy_inf : Metric.infDist y (F p₀) ≤ ℓ * dist p p₀ :=
      (TauCeti.mem_cthickening_iff_infDist_le ⟨x₀, hx₀F⟩ (by positivity)).mp
        (hcalm p (Metric.closedBall_subset_closedBall (min_le_left _ _) hp)
          ⟨hyF, Metric.closedBall_subset_closedBall (min_le_left _ _) hyζ⟩)
    have hpd : ℓ * dist p p₀ ≤ η₀ / 4 :=
      (mul_le_mul_of_nonneg_left ((Metric.mem_closedBall.mp hp).trans (min_le_right _ _))
        hℓ.le).trans_eq (by field_simp [hℓ.ne'])
    have hy0 : dist y x₀ ≤ η₀ / 4 := (Metric.mem_closedBall.mp hyζ).trans (min_le_right _ _)
    refine Metric.mem_closedBall.mpr (real_le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨z, hzF, hyz⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀F⟩).mp
      (hy_inf.trans_lt (lt_add_of_pos_right _ (lt_min hε (by positivity : 0 < η₀ / 4))))
    have hzx₀ : dist z x₀ < η₀ := by
      have h1 := dist_triangle z y x₀; rw [dist_comm z y] at h1
      linarith [min_le_right ε (η₀ / 4)]
    have hz_mem : z ∈ F p₀ ∩ Metric.closedBall x₀ η₀ := ⟨hzF, Metric.mem_closedBall.mpr hzx₀.le⟩
    rw [hiso, Set.mem_singleton_iff] at hz_mem; subst hz_mem
    linarith [min_le_left ε (η₀ / 4)]
  · rintro ⟨hgph, δ, hδ, ζ, hζ, ℓ, hℓ, hsub⟩
    have hx₀F : x₀ ∈ F p₀ := SetValuedMap.mem_graph_iff.mp hgph
    refine ⟨⟨ℓ, hgph, hℓ, δ, hδ, ζ, hζ, fun p hp y hy ↦ ?_⟩, ζ, hζ, ?_⟩
    · rw [Metric.mem_cthickening_iff]; refine (Metric.infEDist_le_edist_of_mem hx₀F).trans ?_
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp (hsub p hp hy))
    · refine Set.Subset.antisymm ?_
        (Set.singleton_subset_iff.mpr ⟨hx₀F, Metric.mem_closedBall_self hζ.le⟩)
      have h0 := hsub p₀ (Metric.mem_closedBall_self hδ.le)
      rwa [dist_self, mul_zero, Metric.closedBall_zero] at h0

/-- Lipschitz upper semicontinuity of `F : P → Set X` at `p₀` with constant `ℓ > 0`. -/
def IsLipUscAtWith (F : P → Set X) (p₀ : P) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ, F p ⊆ Metric.cthickening (ℓ * dist p p₀) (F p₀)
section LipUscAPI
variable {F : P → Set X} {p₀ : P}
lemma isLipUscAtWith_def (F : P → Set X) (p₀ : P) (ℓ : ℝ) : IsLipUscAtWith F p₀ ℓ =
    (0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ,
      F p ⊆ Metric.cthickening (ℓ * dist p p₀) (F p₀)) := rfl
@[simp, grind =] lemma isLipUscAtWith_iff {ℓ : ℝ} : IsLipUscAtWith F p₀ ℓ ↔
    0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ,
      F p ⊆ Metric.cthickening (ℓ * dist p p₀) (F p₀) := Iff.rfl
lemma IsLipUscAtWith.pos {ℓ : ℝ} (h : IsLipUscAtWith F p₀ ℓ) : 0 < ℓ := h.1
lemma IsLipUscAtWith.mono {ℓ₁ ℓ₂ : ℝ} (h : IsLipUscAtWith F p₀ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    IsLipUscAtWith F p₀ ℓ₂ :=
  let ⟨hℓ₁, δ, hδ, husc⟩ := h; ⟨hℓ₁.trans_le hle, δ, hδ, fun p hp ↦ (husc p hp).trans
    (Metric.cthickening_mono (mul_le_mul_of_nonneg_right hle dist_nonneg) _)⟩
/-- Lipschitz upper semicontinuity of `F : P → Set X` at `p₀`. -/
def IsLipUscAt (F : P → Set X) (p₀ : P) : Prop := ∃ ℓ : ℝ, IsLipUscAtWith F p₀ ℓ
lemma isLipUscAt_def : IsLipUscAt F p₀ = ∃ ℓ : ℝ, IsLipUscAtWith F p₀ ℓ := rfl
@[simp, grind =] lemma isLipUscAt_iff : IsLipUscAt F p₀ ↔ ∃ ℓ : ℝ, IsLipUscAtWith F p₀ ℓ := Iff.rfl
/-- Exact Lipschitz upper semicontinuity bound `Lipusc(F; p₀)` in `ℝ≥0∞`. -/
noncomputable def exactLipUscBound (F : P → Set X) (p₀ : P) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsLipUscAtWith F p₀ ℓ ∧ q = ENNReal.ofReal ℓ}
lemma exactLipUscBound_def : exactLipUscBound F p₀ =
    sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsLipUscAtWith F p₀ ℓ ∧ q = ENNReal.ofReal ℓ} := rfl
lemma exactLipUscBound_le_of_isLipUscAtWith {ℓ : ℝ} (h : IsLipUscAtWith F p₀ ℓ) :
    exactLipUscBound F p₀ ≤ ENNReal.ofReal ℓ := sInf_ofReal_le_of_mem h
lemma exists_isLipUscAtWith_of_lt_exactLipUscBound {γ : ℝ}
    (h : exactLipUscBound F p₀ < ENNReal.ofReal γ) : ∃ ℓ : ℝ, ℓ < γ ∧ IsLipUscAtWith F p₀ ℓ :=
  exists_lt_of_sInf_ofReal_lt h
lemma isLipUscAtWith_of_exactLipUscBound_lt {γ : ℝ}
    (h : exactLipUscBound F p₀ < ENNReal.ofReal γ) : IsLipUscAtWith F p₀ γ :=
  mem_of_sInf_ofReal_lt (fun _ _ h₁ hle ↦ h₁.mono hle) h
lemma exactLipUscBound_le_of_forall_gt {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → IsLipUscAtWith F p₀ γ) : exactLipUscBound F p₀ ≤ b :=
  sInf_ofReal_le_of_forall_gt h
lemma isLipUscAt_iff_exactLipUscBound_ne_top :
    IsLipUscAt F p₀ ↔ exactLipUscBound F p₀ ≠ ⊤ := exists_iff_sInf_ofReal_ne_top
end LipUscAPI

/-- Aubin (Lipschitz-like) property of `F : P → Set X` around `(p₀, x₀)` with constant `ℓ > 0`. -/
def HasAubinAroundWith (F : P → Set X) (p₀ : P) (x₀ : X) (ℓ : ℝ) : Prop :=
  (p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0, ∃ η > 0,
    ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
      F p₁ ∩ Metric.closedBall x₀ η ⊆ Metric.cthickening (ℓ * dist p₁ p₂) (F p₂)
section AubinAPI
variable {F : P → Set X} {p₀ : P} {x₀ : X}
lemma hasAubinAroundWith_def (F : P → Set X) (p₀ : P) (x₀ : X) (ℓ : ℝ) :
    HasAubinAroundWith F p₀ x₀ ℓ = ((p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0, ∃ η > 0,
      ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
        F p₁ ∩ Metric.closedBall x₀ η ⊆ Metric.cthickening (ℓ * dist p₁ p₂) (F p₂)) := rfl
@[simp, grind =] lemma hasAubinAroundWith_iff {ℓ : ℝ} : HasAubinAroundWith F p₀ x₀ ℓ ↔
    (p₀, x₀) ∈ SetValuedMap.graph F ∧ 0 < ℓ ∧ ∃ δ > 0, ∃ η > 0,
      ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
        F p₁ ∩ Metric.closedBall x₀ η ⊆ Metric.cthickening (ℓ * dist p₁ p₂) (F p₂) := Iff.rfl
lemma HasAubinAroundWith.mem_graph {ℓ : ℝ} (h : HasAubinAroundWith F p₀ x₀ ℓ) :
    (p₀, x₀) ∈ SetValuedMap.graph F := h.1
lemma HasAubinAroundWith.pos {ℓ : ℝ} (h : HasAubinAroundWith F p₀ x₀ ℓ) : 0 < ℓ := h.2.1
lemma HasAubinAroundWith.mono {ℓ₁ ℓ₂ : ℝ} (h : HasAubinAroundWith F p₀ x₀ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    HasAubinAroundWith F p₀ x₀ ℓ₂ :=
  let ⟨hgph, hℓ₁, δ, hδ, η, hη, haub⟩ := h
  ⟨hgph, hℓ₁.trans_le hle, δ, hδ, η, hη, fun p₁ hp₁ p₂ hp₂ ↦ (haub p₁ hp₁ p₂ hp₂).trans
    (Metric.cthickening_mono (mul_le_mul_of_nonneg_right hle dist_nonneg) _)⟩
/-- The Aubin property of `F : P → Set X` around `(p₀, x₀)`. -/
def HasAubinAround (F : P → Set X) (p₀ : P) (x₀ : X) : Prop :=
  ∃ ℓ : ℝ, HasAubinAroundWith F p₀ x₀ ℓ
lemma hasAubinAround_def : HasAubinAround F p₀ x₀ = ∃ ℓ : ℝ, HasAubinAroundWith F p₀ x₀ ℓ := rfl
@[simp, grind =] lemma hasAubinAround_iff :
    HasAubinAround F p₀ x₀ ↔ ∃ ℓ : ℝ, HasAubinAroundWith F p₀ x₀ ℓ := Iff.rfl
lemma HasAubinAround.mem_graph (h : HasAubinAround F p₀ x₀) : (p₀, x₀) ∈ SetValuedMap.graph F :=
  let ⟨_, hℓ⟩ := h; hℓ.mem_graph
/-- Exact Aubin property bound `Lip(F; p₀, x₀)` in `ℝ≥0∞`. -/
noncomputable def exactAubinBound (F : P → Set X) (p₀ : P) (x₀ : X) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, HasAubinAroundWith F p₀ x₀ ℓ ∧ q = ENNReal.ofReal ℓ}
lemma exactAubinBound_def : exactAubinBound F p₀ x₀ =
    sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, HasAubinAroundWith F p₀ x₀ ℓ ∧ q = ENNReal.ofReal ℓ} := rfl
lemma exactAubinBound_le_of_hasAubinAroundWith {ℓ : ℝ} (h : HasAubinAroundWith F p₀ x₀ ℓ) :
    exactAubinBound F p₀ x₀ ≤ ENNReal.ofReal ℓ := sInf_ofReal_le_of_mem h
lemma exists_hasAubinAroundWith_of_lt_exactAubinBound {γ : ℝ}
    (h : exactAubinBound F p₀ x₀ < ENNReal.ofReal γ) :
    ∃ ℓ : ℝ, ℓ < γ ∧ HasAubinAroundWith F p₀ x₀ ℓ := exists_lt_of_sInf_ofReal_lt h
lemma hasAubinAroundWith_of_exactAubinBound_lt {γ : ℝ}
    (h : exactAubinBound F p₀ x₀ < ENNReal.ofReal γ) : HasAubinAroundWith F p₀ x₀ γ :=
  mem_of_sInf_ofReal_lt (fun _ _ h₁ hle ↦ h₁.mono hle) h
lemma exactAubinBound_le_of_forall_gt {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → HasAubinAroundWith F p₀ x₀ γ) :
    exactAubinBound F p₀ x₀ ≤ b := sInf_ofReal_le_of_forall_gt h
lemma hasAubinAround_iff_exactAubinBound_ne_top :
    HasAubinAround F p₀ x₀ ↔ exactAubinBound F p₀ x₀ ≠ ⊤ := exists_iff_sInf_ofReal_ne_top
end AubinAPI

/-! #### Implication diagram and independence counterexamples -/

/-- Lipschitz u.s.c. at `p₀` implies calmness at `(p₀, x₀)` for `(p₀, x₀) ∈ graph F`. -/
theorem IsLipUscAtWith.isCalmMultiAtWith {F : P → Set X} {p₀ : P} {x₀ : X} {ℓ : ℝ}
    (h : IsLipUscAtWith F p₀ ℓ) (hgph : (p₀, x₀) ∈ SetValuedMap.graph F) :
    IsCalmMultiAtWith F p₀ x₀ ℓ :=
  let ⟨hℓ, δ, hδ, husc⟩ := h
  ⟨hgph, hℓ, δ, hδ, 1, zero_lt_one, fun p hp ↦ Set.inter_subset_left.trans (husc p hp)⟩
theorem IsLipUscAt.isCalmMultiAt {F : P → Set X} {p₀ : P} {x₀ : X} (h : IsLipUscAt F p₀)
    (hgph : (p₀, x₀) ∈ SetValuedMap.graph F) : IsCalmMultiAt F p₀ x₀ :=
  let ⟨ℓ, hℓ⟩ := h; ⟨ℓ, hℓ.isCalmMultiAtWith hgph⟩
theorem exactCalmMultiBound_le_exactLipUscBound {F : P → Set X} {p₀ : P} {x₀ : X}
    (hgph : (p₀, x₀) ∈ SetValuedMap.graph F) :
    exactCalmMultiBound F p₀ x₀ ≤ exactLipUscBound F p₀ :=
  exactCalmMultiBound_le_of_forall_gt fun _ hγ ↦
    (isLipUscAtWith_of_exactLipUscBound_lt hγ).isCalmMultiAtWith hgph

/-- The Aubin property around `(p₀, x₀)` implies calmness at `(p₀, x₀)` with the same constant. -/
theorem HasAubinAroundWith.isCalmMultiAtWith {F : P → Set X} {p₀ : P} {x₀ : X} {ℓ : ℝ}
    (h : HasAubinAroundWith F p₀ x₀ ℓ) : IsCalmMultiAtWith F p₀ x₀ ℓ :=
  let ⟨hgph, hℓ, δ, hδ, η, hη, haub⟩ := h
  ⟨hgph, hℓ, δ, hδ, η, hη, fun p hp ↦ haub p hp p₀ (Metric.mem_closedBall_self hδ.le)⟩
theorem HasAubinAround.isCalmMultiAt {F : P → Set X} {p₀ : P} {x₀ : X}
    (h : HasAubinAround F p₀ x₀) : IsCalmMultiAt F p₀ x₀ :=
  let ⟨ℓ, hℓ⟩ := h; ⟨ℓ, hℓ.isCalmMultiAtWith⟩
theorem exactCalmMultiBound_le_exactAubinBound {F : P → Set X} {p₀ : P} {x₀ : X} :
    exactCalmMultiBound F p₀ x₀ ≤ exactAubinBound F p₀ x₀ :=
  exactCalmMultiBound_le_of_forall_gt fun _ hγ ↦
    (hasAubinAroundWith_of_exactAubinBound_lt hγ).isCalmMultiAtWith

/-- The Aubin property with constant `ℓ` implies Lipschitz l.s.c. with any `ℓ' > ℓ`. -/
theorem HasAubinAroundWith.isLipLscAtWith_of_lt {F : P → Set X} {p₀ : P} {x₀ : X} {ℓ ℓ' : ℝ}
    (h : HasAubinAroundWith F p₀ x₀ ℓ) (hlt : ℓ < ℓ') : IsLipLscAtWith F p₀ x₀ ℓ' := by
  rcases h with ⟨hgph, hℓ, δ, hδ, η, hη, haub⟩
  refine ⟨hgph, hℓ.trans hlt, δ, hδ, fun p hp ↦ ?_⟩
  rcases eq_or_ne p p₀ with rfl | hne
  · exact ⟨x₀, hgph, by simp [dist_self]⟩
  · have hmem : x₀ ∈ Metric.cthickening (ℓ * dist p₀ p) (F p) :=
      haub p₀ (Metric.mem_closedBall_self hδ.le) p hp ⟨hgph, Metric.mem_closedBall_self hη.le⟩
    have hd_pos : 0 < dist p p₀ := dist_pos.mpr hne
    have hlt_edist : Metric.infEDist x₀ (F p) < ENNReal.ofReal (ℓ' * dist p p₀) :=
      (Metric.mem_cthickening_iff.mp hmem).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (hℓ.trans hlt) hd_pos)).mpr
        (by rw [dist_comm]; exact mul_lt_mul_of_pos_right hlt hd_pos))
    obtain ⟨y, hyF, hyx⟩ := Metric.infEDist_lt_iff.mp hlt_edist
    rw [edist_comm, edist_dist] at hyx
    exact ⟨y, hyF, Metric.mem_closedBall.mpr
      ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (hℓ.trans hlt) hd_pos)).mp hyx).le⟩
theorem HasAubinAround.isLipLscAt {F : P → Set X} {p₀ : P} {x₀ : X}
    (h : HasAubinAround F p₀ x₀) : IsLipLscAt F p₀ x₀ :=
  let ⟨ℓ, hℓ⟩ := h; ⟨ℓ + 1, hℓ.isLipLscAtWith_of_lt (lt_add_one ℓ)⟩
theorem exactLipLscBound_le_exactAubinBound {F : P → Set X} {p₀ : P} {x₀ : X} :
    exactLipLscBound F p₀ x₀ ≤ exactAubinBound F p₀ x₀ :=
  exactLipLscBound_le_of_forall_gt fun _ hγ ↦
    let ⟨_, hℓγ, hℓ⟩ := exists_hasAubinAroundWith_of_lt_exactAubinBound hγ
    hℓ.isLipLscAtWith_of_lt hℓγ

private lemma real_mul_lt_sqrt {ℓ p : ℝ} (hℓ : 0 < ℓ) (hp_pos : 0 < p)
    (hp_le : p ≤ 1 / (4 * ℓ ^ 2)) : ℓ * p < Real.sqrt p := by
  have hsqrt_le : Real.sqrt p ≤ 1 / (2 * ℓ) := (Real.sqrt_le_sqrt hp_le).trans_eq
    ((congrArg Real.sqrt (show 1 / (4 * ℓ ^ 2) = (1 / (2 * ℓ)) ^ 2 by ring)).trans
      (Real.sqrt_sq (by positivity)))
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  calc ℓ * p = ℓ * (Real.sqrt p * Real.sqrt p) := by rw [Real.mul_self_sqrt hp_pos.le]
    _ ≤ (ℓ * (1 / (2 * ℓ))) * Real.sqrt p := by rw [← mul_assoc]; gcongr
    _ = (1 / 2) * Real.sqrt p := by field_simp [hℓ.ne']
    _ < Real.sqrt p := by linarith

/-- Counterexample showing Lipschitz l.s.c. does not imply calmness: `F p = {0, √|p|}` on `ℝ`. -/
theorem exists_isLipLscAt_not_isCalmMultiAt :
    ∃ (F : ℝ → Set ℝ) (p₀ x₀ : ℝ), (∀ p, (F p).Nonempty ∧ IsClosed (F p)) ∧
      IsLipLscAt F p₀ x₀ ∧ ¬ IsCalmMultiAt F p₀ x₀ := by
  let F : ℝ → Set ℝ := fun p ↦ {0, Real.sqrt |p|}
  refine ⟨F, 0, 0, fun p ↦ ⟨⟨0, Set.mem_insert _ _⟩,
    by rw [show F p = {0} ∪ {Real.sqrt |p|} from Set.insert_eq _ _]
       exact isClosed_singleton.union isClosed_singleton⟩,
    ⟨1, Set.mem_insert _ _, zero_lt_one, 1, zero_lt_one, fun _ _ ↦
      ⟨0, Set.mem_insert _ _, Metric.mem_closedBall_self (by positivity)⟩⟩, ?_⟩
  rintro ⟨ℓ, _, hℓ, δ, hδ, ζ, hζ, hcalm⟩
  set p : ℝ := min (min δ (ζ ^ 2)) (1 / (4 * ℓ ^ 2))
  have hp_pos : 0 < p := lt_min (lt_min hδ (sq_pos_of_pos hζ)) (by positivity)
  have hct := hcalm p (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos]
    exact (min_le_left _ _).trans (min_le_left _ _))
    ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos,
        abs_of_nonneg (Real.sqrt_nonneg p)]
      exact (Real.sqrt_le_sqrt ((min_le_left _ _).trans (min_le_right _ _))).trans_eq
        (Real.sqrt_sq hζ.le)⟩
  have hF0 : F 0 = {(0 : ℝ)} := by ext y; simp [F]
  rw [hF0, Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall,
    dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp_pos,
    abs_of_nonneg (Real.sqrt_nonneg p)] at hct
  exact (real_mul_lt_sqrt hℓ hp_pos (min_le_right _ _)).not_ge hct

/-- Counterexample showing calmness does not imply Lipschitz l.s.c. with nonempty closed convex
values: `F 0 = [0, 1]` and `F p = {√|p|}` for `p ≠ 0` on `ℝ`. -/
theorem exists_isCalmMultiAt_not_isLipLscAt :
    ∃ (F : ℝ → Set ℝ) (p₀ x₀ : ℝ), (∀ p, (F p).Nonempty ∧ IsClosed (F p) ∧ Convex ℝ (F p)) ∧
      IsCalmMultiAt F p₀ x₀ ∧ ¬ IsLipLscAt F p₀ x₀ := by
  let F : ℝ → Set ℝ := fun p ↦ if p = 0 then Set.Icc 0 1 else {Real.sqrt |p|}
  refine ⟨F, 0, 0, fun p ↦ ?_, ⟨1, by simp [F], zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun p hp x hx ↦ ?_⟩, ?_⟩
  · by_cases hp : p = 0
    · simp only [F, hp, ↓reduceIte]; exact ⟨⟨0, le_rfl, zero_le_one⟩, isClosed_Icc, convex_Icc 0 1⟩
    · simp only [F, hp, ↓reduceIte]; exact ⟨⟨_, rfl⟩, isClosed_singleton, convex_singleton _⟩
  · by_cases hp0 : p = 0
    · subst hp0; rw [dist_self, mul_zero, Metric.cthickening_zero,
        (by simpa [F] using isClosed_Icc : IsClosed (F 0)).closure_eq]; exact hx.1
    · have hx_eq : x = Real.sqrt |p| := by simpa [F, hp0] using hx.1
      have hp_le : |p| ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp
      exact Metric.self_subset_cthickening _ (by
        simp only [F, ↓reduceIte, Set.mem_Icc]; rw [hx_eq]
        exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hp_le).trans_eq Real.sqrt_one⟩)
  · rintro ⟨ℓ, _, hℓ, δ, hδ, hlip⟩
    set p : ℝ := min δ (1 / (4 * ℓ ^ 2))
    have hp_pos : 0 < p := lt_min hδ (by positivity)
    obtain ⟨y, hyF, hyB⟩ := hlip p (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos]
      exact min_le_left _ _)
    have hy_eq : y = Real.sqrt p := by
      have : y ∈ ({Real.sqrt |p|} : Set ℝ) := by simpa [F, hp_pos.ne'] using hyF
      simpa [abs_of_pos hp_pos] using this
    rw [hy_eq, Metric.mem_closedBall, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hp_pos, abs_of_nonneg (Real.sqrt_nonneg p)] at hyB
    exact (real_mul_lt_sqrt hℓ hp_pos (min_le_right _ _)).not_ge hyB

/-! #### Lower semicontinuity, inner semicontinuity, and local compactness -/

/-- Local lower semicontinuity of `F : P → Set X` at `(p₀, x₀) ∈ SetValuedMap.graph F`. -/
def IsLscMultiAt (F : P → Set X) (p₀ : P) (x₀ : X) : Prop :=
  (p₀, x₀) ∈ SetValuedMap.graph F ∧ ∀ ε > 0, ∃ δ > 0,
    ∀ p ∈ Metric.closedBall p₀ δ, (F p ∩ Metric.ball x₀ ε).Nonempty
lemma isLscMultiAt_def (F : P → Set X) (p₀ : P) (x₀ : X) : IsLscMultiAt F p₀ x₀ =
    ((p₀, x₀) ∈ SetValuedMap.graph F ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ p ∈ Metric.closedBall p₀ δ, (F p ∩ Metric.ball x₀ ε).Nonempty) := rfl
@[simp, grind =] lemma isLscMultiAt_iff {F : P → Set X} {p₀ : P} {x₀ : X} :
    IsLscMultiAt F p₀ x₀ ↔ (p₀, x₀) ∈ SetValuedMap.graph F ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ p ∈ Metric.closedBall p₀ δ, (F p ∩ Metric.ball x₀ ε).Nonempty := Iff.rfl
lemma IsLscMultiAt.mem_graph {F : P → Set X} {p₀ : P} {x₀ : X} (h : IsLscMultiAt F p₀ x₀) :
    (p₀, x₀) ∈ SetValuedMap.graph F := h.1

/-- Lipschitz lower semicontinuity at `(p₀, x₀)` implies lower semicontinuity at `(p₀, x₀)`. -/
theorem IsLipLscAt.isLscMultiAt {F : P → Set X} {p₀ : P} {x₀ : X} (h : IsLipLscAt F p₀ x₀) :
    IsLscMultiAt F p₀ x₀ := by
  rcases h with ⟨ℓ, hgph, hℓ, δ₀, hδ₀, hlip⟩
  refine ⟨hgph, fun ε hε ↦ ⟨min δ₀ (ε / (2 * ℓ)), by positivity, fun p hp ↦ ?_⟩⟩
  have hlt : ℓ * dist p p₀ < ε :=
    ((mul_le_mul_of_nonneg_left ((Metric.mem_closedBall.mp hp).trans (min_le_right _ _))
      hℓ.le).trans_eq (by field_simp [hℓ.ne'])).trans_lt (half_lt_self hε)
  exact (hlip p (Metric.closedBall_subset_closedBall (min_le_left _ _) hp)).mono
    (Set.inter_subset_inter_right _ (Metric.closedBall_subset_ball hlt))

/-- Inner semicontinuity of `F : P → Set X` at `p₀`: `eExcess (F p₀) (F p) → 0` as `p → p₀`. -/
def IsInnerSemicontinuousAt (F : P → Set X) (p₀ : P) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ p ∈ Metric.closedBall p₀ r,
    VariationalAnalysis.eExcess (F p₀) (F p) < ENNReal.ofReal ε
lemma isInnerSemicontinuousAt_def (F : P → Set X) (p₀ : P) : IsInnerSemicontinuousAt F p₀ =
    ∀ ε > 0, ∃ r > 0, ∀ p ∈ Metric.closedBall p₀ r,
      VariationalAnalysis.eExcess (F p₀) (F p) < ENNReal.ofReal ε := rfl
@[simp, grind =] lemma isInnerSemicontinuousAt_iff {F : P → Set X} {p₀ : P} :
    IsInnerSemicontinuousAt F p₀ ↔ ∀ ε > 0, ∃ r > 0, ∀ p ∈ Metric.closedBall p₀ r,
      VariationalAnalysis.eExcess (F p₀) (F p) < ENNReal.ofReal ε := Iff.rfl

/-- Inner semicontinuity at `p₀` implies lower semicontinuity at every `(p₀, x₀) ∈ graph F`. -/
theorem IsInnerSemicontinuousAt.isLscMultiAt {F : P → Set X} {p₀ : P} {x₀ : X}
    (h : IsInnerSemicontinuousAt F p₀) (hx₀ : (p₀, x₀) ∈ SetValuedMap.graph F) :
    IsLscMultiAt F p₀ x₀ := by
  refine ⟨hx₀, fun ε hε ↦ ?_⟩; obtain ⟨r, hr, hexc⟩ := h ε hε
  refine ⟨r, hr, fun p hp ↦ ?_⟩
  obtain ⟨y, hyF, hyx⟩ := Metric.infEDist_lt_iff.mp
    ((VariationalAnalysis.infEDist_le_eExcess (SetValuedMap.mem_graph_iff.mp hx₀)).trans_lt
      (hexc p hp))
  rw [edist_comm, edist_dist] at hyx
  exact ⟨y, hyF, Metric.mem_ball.mpr ((ENNReal.ofReal_lt_ofReal_iff hε).mp hyx)⟩

/-- Lower semicontinuity of `F` at `(p₀, x₀)` implies continuity of `(p, x) ↦ infDist x (F p)`
at `(p₀, x₀)`. -/
theorem IsLscMultiAt.continuousAt_infDist {F : P → Set X} {p₀ : P} {x₀ : X}
    (h : IsLscMultiAt F p₀ x₀) :
    ContinuousAt (fun q : P × X ↦ Metric.infDist q.2 (F q.1)) (p₀, x₀) := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hlsc⟩ := h.2 (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), by positivity, fun {q} hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  obtain ⟨y, hyF, hyx₀⟩ := hlsc q.1 (Metric.mem_closedBall.mpr (hq.1.le.trans (min_le_left _ _)))
  have hlt_x₀ : dist x₀ y < ε / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hyx₀
  have hlt_q₂ : dist q.2 x₀ < ε / 2 := hq.2.trans_le (min_le_right _ _)
  have hbound : Metric.infDist q.2 (F q.1) < ε :=
    (Metric.infDist_le_dist_of_mem hyF).trans_lt ((dist_triangle q.2 x₀ y).trans_lt (by linarith))
  dsimp only
  rwa [Metric.infDist_zero_of_mem (SetValuedMap.mem_graph_iff.mp h.1), dist_zero_right,
    Real.norm_of_nonneg Metric.infDist_nonneg]

/-- Local compactness of a set-valued map `F : P → Set X` around `p₀`. -/
def IsLocallyCompactAround (F : P → Set X) (p₀ : P) : Prop :=
  ∃ r > 0, ∃ K : Set X, IsCompact K ∧ ∀ p ∈ Metric.closedBall p₀ r, F p ⊆ K
lemma isLocallyCompactAround_def (F : P → Set X) (p₀ : P) : IsLocallyCompactAround F p₀ =
    ∃ r > 0, ∃ K : Set X, IsCompact K ∧ ∀ p ∈ Metric.closedBall p₀ r, F p ⊆ K := rfl
@[simp, grind =] lemma isLocallyCompactAround_iff {F : P → Set X} {p₀ : P} :
    IsLocallyCompactAround F p₀ ↔
      ∃ r > 0, ∃ K : Set X, IsCompact K ∧ ∀ p ∈ Metric.closedBall p₀ r, F p ⊆ K := Iff.rfl
end MultifunctionLipschitzian

/-! ### Single-valued calmness, uniform calmness, and local Lipschitz properties -/

section SingleValuedCalmAndLip
variable {P X : Type*} [MetricSpace P] [MetricSpace X]

/-- Calmness of a single-valued map `f : P → X` at `p₀` with constant `ℓ > 0`. -/
def IsMapCalmAtMetricWith (f : P → X) (p₀ : P) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ, dist (f p) (f p₀) ≤ ℓ * dist p p₀
section MapCalmAPI
variable {f : P → X} {p₀ : P}
lemma isMapCalmAtMetricWith_def (f : P → X) (p₀ : P) (ℓ : ℝ) : IsMapCalmAtMetricWith f p₀ ℓ =
    (0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ, dist (f p) (f p₀) ≤ ℓ * dist p p₀) := rfl
@[simp, grind =] lemma isMapCalmAtMetricWith_iff {ℓ : ℝ} : IsMapCalmAtMetricWith f p₀ ℓ ↔
    0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ, dist (f p) (f p₀) ≤ ℓ * dist p p₀ := Iff.rfl
lemma IsMapCalmAtMetricWith.pos {ℓ : ℝ} (h : IsMapCalmAtMetricWith f p₀ ℓ) : 0 < ℓ := h.1
lemma IsMapCalmAtMetricWith.mono {ℓ₁ ℓ₂ : ℝ} (h : IsMapCalmAtMetricWith f p₀ ℓ₁)
    (hle : ℓ₁ ≤ ℓ₂) : IsMapCalmAtMetricWith f p₀ ℓ₂ :=
  let ⟨hℓ₁, δ, hδ, hcalm⟩ := h
  ⟨hℓ₁.trans_le hle, δ, hδ, fun p hp ↦ (hcalm p hp).trans
    (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩
/-- Single-valued calmness of `f : P → X` at `p₀`. -/
def IsMapCalmAtMetric (f : P → X) (p₀ : P) : Prop := ∃ ℓ : ℝ, IsMapCalmAtMetricWith f p₀ ℓ
lemma isMapCalmAtMetric_def : IsMapCalmAtMetric f p₀ = ∃ ℓ : ℝ, IsMapCalmAtMetricWith f p₀ ℓ := rfl
@[simp, grind =] lemma isMapCalmAtMetric_iff :
    IsMapCalmAtMetric f p₀ ↔ ∃ ℓ : ℝ, IsMapCalmAtMetricWith f p₀ ℓ := Iff.rfl
/-- Exact single-valued calmness bound `clm(f; p₀)` in `ℝ≥0∞`. -/
noncomputable def exactMapCalmBound (f : P → X) (p₀ : P) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsMapCalmAtMetricWith f p₀ ℓ ∧ q = ENNReal.ofReal ℓ}
lemma exactMapCalmBound_def : exactMapCalmBound f p₀ =
    sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsMapCalmAtMetricWith f p₀ ℓ ∧ q = ENNReal.ofReal ℓ} := rfl
lemma exactMapCalmBound_le_of_isMapCalmAtMetricWith {ℓ : ℝ} (h : IsMapCalmAtMetricWith f p₀ ℓ) :
    exactMapCalmBound f p₀ ≤ ENNReal.ofReal ℓ := sInf_ofReal_le_of_mem h
lemma exists_isMapCalmAtMetricWith_of_lt_exactMapCalmBound {γ : ℝ}
    (h : exactMapCalmBound f p₀ < ENNReal.ofReal γ) :
    ∃ ℓ : ℝ, ℓ < γ ∧ IsMapCalmAtMetricWith f p₀ ℓ := exists_lt_of_sInf_ofReal_lt h
lemma isMapCalmAtMetricWith_of_exactMapCalmBound_lt {γ : ℝ}
    (h : exactMapCalmBound f p₀ < ENNReal.ofReal γ) : IsMapCalmAtMetricWith f p₀ γ :=
  mem_of_sInf_ofReal_lt (fun _ _ h₁ hle ↦ h₁.mono hle) h
lemma exactMapCalmBound_le_of_forall_gt {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → IsMapCalmAtMetricWith f p₀ γ) :
    exactMapCalmBound f p₀ ≤ b := sInf_ofReal_le_of_forall_gt h
lemma isMapCalmAtMetric_iff_exactMapCalmBound_ne_top :
    IsMapCalmAtMetric f p₀ ↔ exactMapCalmBound f p₀ ≠ ⊤ := exists_iff_sInf_ofReal_ne_top
end MapCalmAPI

/-- Single-valued calmness at `p₀` implies continuity at `p₀`. -/
theorem IsMapCalmAtMetric.continuousAt {f : P → X} {p₀ : P} (h : IsMapCalmAtMetric f p₀) :
    ContinuousAt f p₀ := by
  rcases h with ⟨ℓ, hℓ, δ, hδ, hcalm⟩; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min δ (ε / (2 * ℓ)), by positivity, fun {p} hp ↦ ?_⟩
  exact ((hcalm p (Metric.mem_closedBall.mpr (hp.le.trans (min_le_left _ _)))).trans_lt
    (mul_lt_mul_of_pos_left (hp.trans_le (min_le_right _ _)) hℓ)).trans
    ((by field_simp [hℓ.ne'] : ℓ * (ε / (2 * ℓ)) = ε / 2).trans_lt (half_lt_self hε))

/-- Local Lipschitz continuity of `f : P → X` around `p₀` with constant `ℓ > 0`. -/
def IsMapLipAroundWith (f : P → X) (p₀ : P) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∃ δ > 0, ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
    dist (f p₁) (f p₂) ≤ ℓ * dist p₁ p₂
section MapLipAPI
variable {f : P → X} {p₀ : P}
lemma isMapLipAroundWith_def (f : P → X) (p₀ : P) (ℓ : ℝ) : IsMapLipAroundWith f p₀ ℓ =
    (0 < ℓ ∧ ∃ δ > 0, ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
      dist (f p₁) (f p₂) ≤ ℓ * dist p₁ p₂) := rfl
@[simp, grind =] lemma isMapLipAroundWith_iff {ℓ : ℝ} : IsMapLipAroundWith f p₀ ℓ ↔
    0 < ℓ ∧ ∃ δ > 0, ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
      dist (f p₁) (f p₂) ≤ ℓ * dist p₁ p₂ := Iff.rfl
lemma IsMapLipAroundWith.pos {ℓ : ℝ} (h : IsMapLipAroundWith f p₀ ℓ) : 0 < ℓ := h.1
lemma IsMapLipAroundWith.mono {ℓ₁ ℓ₂ : ℝ} (h : IsMapLipAroundWith f p₀ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    IsMapLipAroundWith f p₀ ℓ₂ :=
  let ⟨hℓ₁, δ, hδ, hlip⟩ := h
  ⟨hℓ₁.trans_le hle, δ, hδ, fun p₁ hp₁ p₂ hp₂ ↦ (hlip p₁ hp₁ p₂ hp₂).trans
    (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩
lemma IsMapLipAroundWith.isMapCalmAtMetricWith {ℓ : ℝ} (h : IsMapLipAroundWith f p₀ ℓ) :
    IsMapCalmAtMetricWith f p₀ ℓ :=
  let ⟨hℓ, δ, hδ, hlip⟩ := h
  ⟨hℓ, δ, hδ, fun p hp ↦ hlip p hp p₀ (Metric.mem_closedBall_self hδ.le)⟩
/-- Local Lipschitz continuity of `f : P → X` around `p₀`. -/
def IsMapLipAround (f : P → X) (p₀ : P) : Prop := ∃ ℓ : ℝ, IsMapLipAroundWith f p₀ ℓ
lemma isMapLipAround_def : IsMapLipAround f p₀ = ∃ ℓ : ℝ, IsMapLipAroundWith f p₀ ℓ := rfl
@[simp, grind =] lemma isMapLipAround_iff :
    IsMapLipAround f p₀ ↔ ∃ ℓ : ℝ, IsMapLipAroundWith f p₀ ℓ := Iff.rfl
lemma IsMapLipAround.isMapCalmAtMetric (h : IsMapLipAround f p₀) : IsMapCalmAtMetric f p₀ :=
  let ⟨ℓ, hℓ⟩ := h; ⟨ℓ, hℓ.isMapCalmAtMetricWith⟩
lemma IsMapLipAround.continuousAt (h : IsMapLipAround f p₀) : ContinuousAt f p₀ :=
  h.isMapCalmAtMetric.continuousAt
/-- Exact local Lipschitz bound `lip(f; p₀)` in `ℝ≥0∞`. -/
noncomputable def exactMapLipBound (f : P → X) (p₀ : P) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsMapLipAroundWith f p₀ ℓ ∧ q = ENNReal.ofReal ℓ}
lemma exactMapLipBound_def : exactMapLipBound f p₀ =
    sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsMapLipAroundWith f p₀ ℓ ∧ q = ENNReal.ofReal ℓ} := rfl
lemma exactMapLipBound_le_of_isMapLipAroundWith {ℓ : ℝ} (h : IsMapLipAroundWith f p₀ ℓ) :
    exactMapLipBound f p₀ ≤ ENNReal.ofReal ℓ := sInf_ofReal_le_of_mem h
lemma exists_isMapLipAroundWith_of_lt_exactMapLipBound {γ : ℝ}
    (h : exactMapLipBound f p₀ < ENNReal.ofReal γ) :
    ∃ ℓ : ℝ, ℓ < γ ∧ IsMapLipAroundWith f p₀ ℓ := exists_lt_of_sInf_ofReal_lt h
lemma isMapLipAroundWith_of_exactMapLipBound_lt {γ : ℝ}
    (h : exactMapLipBound f p₀ < ENNReal.ofReal γ) : IsMapLipAroundWith f p₀ γ :=
  mem_of_sInf_ofReal_lt (fun _ _ h₁ hle ↦ h₁.mono hle) h
lemma exactMapLipBound_le_of_forall_gt {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → IsMapLipAroundWith f p₀ γ) :
    exactMapLipBound f p₀ ≤ b := sInf_ofReal_le_of_forall_gt h
lemma isMapLipAround_iff_exactMapLipBound_ne_top :
    IsMapLipAround f p₀ ↔ exactMapLipBound f p₀ ≠ ⊤ := exists_iff_sInf_ofReal_ne_top
end MapLipAPI

/-- For `f : P → X`, `exactAubinBound (fun p ↦ {f p}) p₀ (f p₀) = exactMapLipBound f p₀`. -/
theorem exactAubinBound_singleton_eq_exactMapLipBound (f : P → X) (p₀ : P) :
    exactAubinBound (fun p ↦ ({f p} : Set X)) p₀ (f p₀) = exactMapLipBound f p₀ := by
  have heq : ∀ ℓ : ℝ,
      HasAubinAroundWith (fun p ↦ ({f p} : Set X)) p₀ (f p₀) ℓ ↔ IsMapLipAroundWith f p₀ ℓ := by
    intro ℓ; constructor
    · rintro ⟨_, hℓ, δ, hδ, η, hη, haub⟩
      refine ⟨hℓ, min δ (η / ℓ), by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
      have hp₁δ := Metric.closedBall_subset_closedBall (min_le_left _ _) hp₁
      have h01 := haub p₀ (Metric.mem_closedBall_self hδ.le) p₁ hp₁δ
        ⟨rfl, Metric.mem_closedBall_self hη.le⟩
      rw [Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall,
        dist_comm (f p₀), dist_comm p₀] at h01
      have h1η : dist (f p₁) (f p₀) ≤ η := h01.trans ((mul_le_mul_of_nonneg_left
        ((Metric.mem_closedBall.mp hp₁).trans (min_le_right _ _)) hℓ.le).trans_eq
        (by field_simp [hℓ.ne']))
      have h12 := haub p₁ hp₁δ p₂ (Metric.closedBall_subset_closedBall (min_le_left _ _) hp₂)
        ⟨rfl, Metric.mem_closedBall.mpr h1η⟩
      rwa [Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall] at h12
    · rintro ⟨hℓ, δ, hδ, hlip⟩
      refine ⟨rfl, hℓ, δ, hδ, 1, zero_lt_one, fun p₁ hp₁ p₂ hp₂ y hy ↦ ?_⟩
      obtain rfl : y = f p₁ := hy.1
      rw [Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall]
      exact hlip p₁ hp₁ p₂ hp₂
  simp only [exactAubinBound, exactMapLipBound, heq]
end SingleValuedCalmAndLip

section UniformAndJointLipschitzian

/-- Uniform single-valued calmness of `G : P → X → Y` at `p₀` with constant `ℓ > 0`. -/
def IsUnifCalmAtWith {P X Y : Type*} [MetricSpace P] [MetricSpace Y]
    (G : P → X → Y) (p₀ : P) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ, ∀ x : X, dist (G p x) (G p₀ x) ≤ ℓ * dist p p₀
section UnifCalm
variable {P X Y : Type*} [MetricSpace P] [MetricSpace Y] {G : P → X → Y} {p₀ : P}
lemma isUnifCalmAtWith_def (G : P → X → Y) (p₀ : P) (ℓ : ℝ) : IsUnifCalmAtWith G p₀ ℓ =
    (0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ, ∀ x : X,
      dist (G p x) (G p₀ x) ≤ ℓ * dist p p₀) := rfl
@[simp, grind =] lemma isUnifCalmAtWith_iff {ℓ : ℝ} : IsUnifCalmAtWith G p₀ ℓ ↔
    0 < ℓ ∧ ∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ, ∀ x : X,
      dist (G p x) (G p₀ x) ≤ ℓ * dist p p₀ := Iff.rfl
lemma IsUnifCalmAtWith.pos {ℓ : ℝ} (h : IsUnifCalmAtWith G p₀ ℓ) : 0 < ℓ := h.1
lemma IsUnifCalmAtWith.mono {ℓ₁ ℓ₂ : ℝ} (h : IsUnifCalmAtWith G p₀ ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    IsUnifCalmAtWith G p₀ ℓ₂ :=
  let ⟨hℓ₁, δ, hδ, hcalm⟩ := h
  ⟨hℓ₁.trans_le hle, δ, hδ, fun p hp x ↦ (hcalm p hp x).trans
    (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩
/-- Uniform single-valued calmness of `G : P → X → Y` at `p₀`. -/
def IsUnifCalmAt (G : P → X → Y) (p₀ : P) : Prop := ∃ ℓ : ℝ, IsUnifCalmAtWith G p₀ ℓ
lemma isUnifCalmAt_def : IsUnifCalmAt G p₀ = ∃ ℓ : ℝ, IsUnifCalmAtWith G p₀ ℓ := rfl
@[simp, grind =] lemma isUnifCalmAt_iff :
    IsUnifCalmAt G p₀ ↔ ∃ ℓ : ℝ, IsUnifCalmAtWith G p₀ ℓ := Iff.rfl
/-- Exact uniform calmness bound of `G : P → X → Y` at `p₀` in `ℝ≥0∞`. -/
noncomputable def exactUnifCalmBound (G : P → X → Y) (p₀ : P) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsUnifCalmAtWith G p₀ ℓ ∧ q = ENNReal.ofReal ℓ}
lemma exactUnifCalmBound_def : exactUnifCalmBound G p₀ =
    sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsUnifCalmAtWith G p₀ ℓ ∧ q = ENNReal.ofReal ℓ} := rfl
lemma exactUnifCalmBound_le_of_isUnifCalmAtWith {ℓ : ℝ} (h : IsUnifCalmAtWith G p₀ ℓ) :
    exactUnifCalmBound G p₀ ≤ ENNReal.ofReal ℓ := sInf_ofReal_le_of_mem h
lemma exists_isUnifCalmAtWith_of_lt_exactUnifCalmBound {γ : ℝ}
    (h : exactUnifCalmBound G p₀ < ENNReal.ofReal γ) :
    ∃ ℓ : ℝ, ℓ < γ ∧ IsUnifCalmAtWith G p₀ ℓ := exists_lt_of_sInf_ofReal_lt h
lemma isUnifCalmAtWith_of_exactUnifCalmBound_lt {γ : ℝ}
    (h : exactUnifCalmBound G p₀ < ENNReal.ofReal γ) : IsUnifCalmAtWith G p₀ γ :=
  mem_of_sInf_ofReal_lt (fun _ _ h₁ hle ↦ h₁.mono hle) h
lemma exactUnifCalmBound_le_of_forall_gt {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → IsUnifCalmAtWith G p₀ γ) :
    exactUnifCalmBound G p₀ ≤ b := sInf_ofReal_le_of_forall_gt h
lemma isUnifCalmAt_iff_exactUnifCalmBound_ne_top :
    IsUnifCalmAt G p₀ ↔ exactUnifCalmBound G p₀ ≠ ⊤ := exists_iff_sInf_ofReal_ne_top
end UnifCalm

section JointLip
variable {P X Y : Type*} [MetricSpace P] [MetricSpace X] [MetricSpace Y] {G : P → X → Y}
  {p₀ : P} {x₀ : X}
/-- Joint local Lipschitz continuity of `G : P → X → Y` around `(p₀, x₀)` with constant `ℓ > 0`
in the $\ell_1$-sum metric `dist p₁ p₂ + dist x₁ x₂`. -/
def IsJointLipAroundWith (G : P → X → Y) (p₀ : P) (x₀ : X) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∃ δ > 0,
    ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
    ∀ x₁ ∈ Metric.closedBall x₀ δ, ∀ x₂ ∈ Metric.closedBall x₀ δ,
      dist (G p₁ x₁) (G p₂ x₂) ≤ ℓ * (dist p₁ p₂ + dist x₁ x₂)
lemma isJointLipAroundWith_def (G : P → X → Y) (p₀ : P) (x₀ : X) (ℓ : ℝ) :
    IsJointLipAroundWith G p₀ x₀ ℓ = (0 < ℓ ∧ ∃ δ > 0,
      ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
      ∀ x₁ ∈ Metric.closedBall x₀ δ, ∀ x₂ ∈ Metric.closedBall x₀ δ,
        dist (G p₁ x₁) (G p₂ x₂) ≤ ℓ * (dist p₁ p₂ + dist x₁ x₂)) := rfl
@[simp, grind =] lemma isJointLipAroundWith_iff {ℓ : ℝ} : IsJointLipAroundWith G p₀ x₀ ℓ ↔
    0 < ℓ ∧ ∃ δ > 0, ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
      ∀ x₁ ∈ Metric.closedBall x₀ δ, ∀ x₂ ∈ Metric.closedBall x₀ δ,
        dist (G p₁ x₁) (G p₂ x₂) ≤ ℓ * (dist p₁ p₂ + dist x₁ x₂) := Iff.rfl
lemma IsJointLipAroundWith.pos {ℓ : ℝ} (h : IsJointLipAroundWith G p₀ x₀ ℓ) : 0 < ℓ := h.1
lemma IsJointLipAroundWith.mono {ℓ₁ ℓ₂ : ℝ} (h : IsJointLipAroundWith G p₀ x₀ ℓ₁)
    (hle : ℓ₁ ≤ ℓ₂) : IsJointLipAroundWith G p₀ x₀ ℓ₂ :=
  let ⟨hℓ₁, δ, hδ, hlip⟩ := h
  ⟨hℓ₁.trans_le hle, δ, hδ, fun p₁ hp₁ p₂ hp₂ x₁ hx₁ x₂ hx₂ ↦
    (hlip p₁ hp₁ p₂ hp₂ x₁ hx₁ x₂ hx₂).trans
      (mul_le_mul_of_nonneg_right hle (add_nonneg dist_nonneg dist_nonneg))⟩
/-- Joint local Lipschitz continuity of `G : P → X → Y` around `(p₀, x₀)`. -/
def IsJointLipAround (G : P → X → Y) (p₀ : P) (x₀ : X) : Prop :=
  ∃ ℓ : ℝ, IsJointLipAroundWith G p₀ x₀ ℓ
lemma isJointLipAround_def :
    IsJointLipAround G p₀ x₀ = ∃ ℓ : ℝ, IsJointLipAroundWith G p₀ x₀ ℓ := rfl
@[simp, grind =] lemma isJointLipAround_iff :
    IsJointLipAround G p₀ x₀ ↔ ∃ ℓ : ℝ, IsJointLipAroundWith G p₀ x₀ ℓ := Iff.rfl
/-- Exact joint local Lipschitz bound of `G : P → X → Y` around `(p₀, x₀)` in `ℝ≥0∞`. -/
noncomputable def exactJointLipBound (G : P → X → Y) (p₀ : P) (x₀ : X) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsJointLipAroundWith G p₀ x₀ ℓ ∧ q = ENNReal.ofReal ℓ}
lemma exactJointLipBound_def : exactJointLipBound G p₀ x₀ =
    sInf {q : ℝ≥0∞ | ∃ ℓ : ℝ, IsJointLipAroundWith G p₀ x₀ ℓ ∧ q = ENNReal.ofReal ℓ} := rfl
lemma exactJointLipBound_le_of_isJointLipAroundWith {ℓ : ℝ}
    (h : IsJointLipAroundWith G p₀ x₀ ℓ) : exactJointLipBound G p₀ x₀ ≤ ENNReal.ofReal ℓ :=
  sInf_ofReal_le_of_mem h
lemma exists_isJointLipAroundWith_of_lt_exactJointLipBound {γ : ℝ}
    (h : exactJointLipBound G p₀ x₀ < ENNReal.ofReal γ) :
    ∃ ℓ : ℝ, ℓ < γ ∧ IsJointLipAroundWith G p₀ x₀ ℓ := exists_lt_of_sInf_ofReal_lt h
lemma isJointLipAroundWith_of_exactJointLipBound_lt {γ : ℝ}
    (h : exactJointLipBound G p₀ x₀ < ENNReal.ofReal γ) : IsJointLipAroundWith G p₀ x₀ γ :=
  mem_of_sInf_ofReal_lt (fun _ _ h₁ hle ↦ h₁.mono hle) h
lemma exactJointLipBound_le_of_forall_gt {b : ℝ≥0∞}
    (h : ∀ γ : ℝ, b < ENNReal.ofReal γ → IsJointLipAroundWith G p₀ x₀ γ) :
    exactJointLipBound G p₀ x₀ ≤ b := sInf_ofReal_le_of_forall_gt h
lemma isJointLipAround_iff_exactJointLipBound_ne_top :
    IsJointLipAround G p₀ x₀ ↔ exactJointLipBound G p₀ x₀ ≠ ⊤ := exists_iff_sInf_ofReal_ne_top
/-- Joint local Lipschitz continuity of `G` around `(p₀, x₀)` implies continuity of `p ↦ G p x₀`
at `p₀`. -/
theorem IsJointLipAround.continuousAt_left (h : IsJointLipAround G p₀ x₀) :
    ContinuousAt (fun p ↦ G p x₀) p₀ := by
  rcases h with ⟨ℓ, hℓ, δ, hδ, hlip⟩
  exact IsMapCalmAtMetric.continuousAt ⟨ℓ, hℓ, δ, hδ, fun p hp ↦ by
    simpa [dist_self, add_zero] using hlip p hp p₀ (Metric.mem_closedBall_self hδ.le)
      x₀ (Metric.mem_closedBall_self hδ.le) x₀ (Metric.mem_closedBall_self hδ.le)⟩
/-- Joint local Lipschitz continuity of `G` around `(p₀, x₀)` is equivalent to local Lipschitz
continuity of `Function.uncurry G` around `(p₀, x₀)` in `P × X`. -/
theorem isJointLipAround_iff_isMapLipAround_uncurry :
    IsJointLipAround G p₀ x₀ ↔ IsMapLipAround (Function.uncurry G) (p₀, x₀) := by
  constructor
  · rintro ⟨ℓ, hℓ, δ, hδ, hlip⟩
    refine ⟨2 * ℓ, by positivity, δ, hδ, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hq₁ hq₂
    refine (hlip q₁.1 (Metric.mem_closedBall.mpr hq₁.1) q₂.1 (Metric.mem_closedBall.mpr hq₂.1)
      q₁.2 (Metric.mem_closedBall.mpr hq₁.2) q₂.2 (Metric.mem_closedBall.mpr hq₂.2)).trans ?_
    calc ℓ * (dist q₁.1 q₂.1 + dist q₁.2 q₂.2)
        ≤ ℓ * (2 * max (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)) := by
          gcongr; linarith [le_max_left (dist q₁.1 q₂.1) (dist q₁.2 q₂.2),
            le_max_right (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)]
      _ = (2 * ℓ) * dist q₁ q₂ := by rw [Prod.dist_eq]; ring
  · rintro ⟨ℓ, hℓ, δ, hδ, hlip⟩
    refine ⟨ℓ, hℓ, δ, hδ, fun p₁ hp₁ p₂ hp₂ x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hq₁ : (p₁, x₁) ∈ Metric.closedBall (p₀, x₀) δ := Metric.mem_closedBall.mpr (by
      rw [Prod.dist_eq]
      exact max_le (Metric.mem_closedBall.mp hp₁) (Metric.mem_closedBall.mp hx₁))
    have hq₂ : (p₂, x₂) ∈ Metric.closedBall (p₀, x₀) δ := Metric.mem_closedBall.mpr (by
      rw [Prod.dist_eq]
      exact max_le (Metric.mem_closedBall.mp hp₂) (Metric.mem_closedBall.mp hx₂))
    refine (hlip (p₁, x₁) hq₁ (p₂, x₂) hq₂).trans ?_
    rw [Prod.dist_eq]; gcongr
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
end JointLip

end UniformAndJointLipschitzian

/-! ### Partial strong slope, Basic Lemma, merit continuity, and Aubin scalarization -/

section SlopeAndBasicLemma

/-- Partial strong slope $|\nabla_x \varphi|(p_0, x_0)$ with respect to the second variable. -/
noncomputable def partialStrongSlope {P X : Type*} [EMetricSpace X]
    (φ : P → X → EReal) (p₀ : P) (x₀ : X) : ℝ≥0∞ :=
  TauCeti.descendingSlope (φ p₀) x₀
lemma partialStrongSlope_def {P X : Type*} [EMetricSpace X]
    (φ : P → X → EReal) (p₀ : P) (x₀ : X) :
    partialStrongSlope φ p₀ x₀ = TauCeti.descendingSlope (φ p₀) x₀ := rfl
/-- The partial strong slope vanishes at a local minimizer with respect to the second variable. -/
theorem partialStrongSlope_eq_zero_of_isLocalMin {P X : Type*} [EMetricSpace X]
    {φ : P → X → EReal} {p₀ : P} {x₀ : X} (h : IsLocalMin (φ p₀) x₀) :
    partialStrongSlope φ p₀ x₀ = 0 := h.descendingSlope_eq_zero

/-- Uniform infimal modulus $\tau_\nabla(\delta)$ of the partial strong slope of $\varphi$ on
$(\mathrm{B}(\bar p; \delta) \times \mathrm{B}(\bar x; \delta)) \cap [\varphi > 0]$. -/
noncomputable def partialSlopeModulus {P X : Type*} [MetricSpace P] [MetricSpace X]
    (φ : P → X → ℝ) (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ, 0 < φ p x ∧
    s = partialStrongSlope (fun q z ↦ (φ q z : EReal)) p x}
lemma partialSlopeModulus_def {P X : Type*} [MetricSpace P] [MetricSpace X]
    (φ : P → X → ℝ) (p₀ : P) (x₀ : X) (δ : ℝ) : partialSlopeModulus φ p₀ x₀ δ =
      sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ, 0 < φ p x ∧
        s = partialStrongSlope (fun q z ↦ (φ q z : EReal)) p x} := rfl
lemma le_partialSlopeModulus_iff {P X : Type*} [MetricSpace P] [MetricSpace X]
    {φ : P → X → ℝ} {p₀ : P} {x₀ : X} {δ : ℝ} {b : ℝ≥0∞} :
    b ≤ partialSlopeModulus φ p₀ x₀ δ ↔ ∀ p ∈ Metric.ball p₀ δ, ∀ x ∈ Metric.ball x₀ δ,
      0 < φ p x → b ≤ partialStrongSlope (fun q z ↦ (φ q z : EReal)) p x := by
  simp only [partialSlopeModulus_def, le_sInf_iff, Set.mem_ofPred_eq]
  exact ⟨fun h p hp x hx hφ ↦ h _ ⟨p, hp, x, hx, hφ, rfl⟩,
    fun h _ ⟨p, hp, x, hx, hφ, hs⟩ ↦ hs ▸ h p hp x hx hφ⟩

private lemma ekeland_sublevel_of_ball {P X : Type*} [MetricSpace P] [MetricSpace X]
    [CompleteSpace X] {φ : P → X → ℝ} {p₀ p : P} {x₀ x : X} {δ τ : ℝ}
    (hφ_nn : ∀ q z, 0 ≤ φ q z) (hlsc : LowerSemicontinuous (φ p))
    (hpδ : p ∈ Metric.ball p₀ δ) (hτ_pos : 0 < τ)
    (hτ_lt : ENNReal.ofReal τ < partialSlopeModulus φ p₀ x₀ δ)
    (hx_small : dist x x₀ + τ⁻¹ * φ p x < δ) :
    ∃ z : X, φ p z ≤ 0 ∧ τ * dist z x ≤ φ p x := by
  obtain ⟨z, hz_le, hz_min⟩ := hlsc.exists_add_mul_dist_le_and_lt_add_mul_dist
    ⟨0, by rintro _ ⟨w, rfl⟩; exact hφ_nn p w⟩ hτ_pos x
  have hz_tau : τ * dist z x ≤ φ p x := by linarith [hφ_nn p z]
  have hz_dx : dist z x ≤ τ⁻¹ * φ p x := by
    rw [← inv_mul_cancel_left₀ hτ_pos.ne' (dist z x)]
    exact mul_le_mul_of_nonneg_left hz_tau (by positivity)
  have hz_ball : z ∈ Metric.ball x₀ δ := Metric.mem_ball.mpr (by linarith [dist_triangle z x x₀])
  refine ⟨z, ?_, hz_tau⟩
  by_contra hpos; push Not at hpos
  have hslope : TauCeti.descendingSlope (fun w ↦ (φ p w : EReal)) z ≤ ENNReal.ofReal τ := by
    refine TauCeti.descendingSlope_le_of_eventually_le ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist]
    exact (ENNReal.ofReal_le_ofReal (by rw [dist_comm]; linarith [hz_min w hw])).trans_eq
      (ENNReal.ofReal_mul hτ_pos.le)
  exact (hτ_lt.trans_le ((le_partialSlopeModulus_iff.mp le_rfl p hpδ z hz_ball hpos).trans
    hslope)).false

private lemma le_inv_mul_of_forall_ofReal_lt {a M : ℝ≥0∞} {c : ℝ}
    (ha : a ≠ ⊤) (hM : 0 < M)
    (h : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < M → a ≤ (ENNReal.ofReal τ)⁻¹ * ENNReal.ofReal c) :
    a ≤ M⁻¹ * ENNReal.ofReal c := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rw [← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hM.ne') (Or.inr ENNReal.ofReal_ne_top)]
  by_contra hlt; push Not at hlt
  obtain ⟨τ, _, hτ_lo, hτ_hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    ((ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha)).mpr (by simpa [mul_comm] using hlt))
  have hτ_pos : 0 < τ := ENNReal.ofReal_pos.mp (bot_le.trans_lt hτ_lo)
  have hmul : a * ENNReal.ofReal τ ≤ ENNReal.ofReal c :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hτ_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp (by rw [ENNReal.div_eq_inv_mul]; exact h τ hτ_pos hτ_hi)
  have hgt := (ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha)).mp hτ_lo
  rw [mul_comm] at hgt; exact hgt.not_ge hmul

/-- **Basic Lemma**: under a positive partial strong slope modulus on a neighborhood of
`(p₀, x₀)` in a complete metric space `X`, the $0$-sublevel set of `φ p` is locally nonempty near
`x₀` for `p` near `p₀` and satisfies a uniform error bound. -/
theorem basic_lemma {P X : Type*} [MetricSpace P] [MetricSpace X] [CompleteSpace X]
    (φ : P → X → ℝ) (p₀ : P) (x₀ : X) {δ : ℝ}
    (hφ_nn : ∀ p x, 0 ≤ φ p x) (hφ_zero : φ p₀ x₀ = 0)
    (hφ_usc : UpperSemicontinuousAt (fun p ↦ φ p x₀) p₀)
    (hφ_lsc : ∃ r > 0, ∀ p ∈ Metric.ball p₀ r, LowerSemicontinuous (φ p))
    (hδ : 0 < δ) (hτ : 0 < partialSlopeModulus φ p₀ x₀ δ) :
    ∃ η > 0, ∃ ζ > 0,
      (∀ p ∈ Metric.closedBall p₀ ζ, ({z | φ p z ≤ 0} ∩ Metric.closedBall x₀ η).Nonempty) ∧
      (∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ η,
        Metric.infEDist x {z | φ p z ≤ 0} ≤
          (partialSlopeModulus φ p₀ x₀ δ)⁻¹ * ENNReal.ofReal (φ p x)) := by
  set M : ℝ≥0∞ := partialSlopeModulus φ p₀ x₀ δ
  obtain ⟨r, hr, hlsc⟩ := hφ_lsc
  set δ₀ : ℝ := min r δ; have hδ₀ : 0 < δ₀ := lt_min hr hδ
  set η : ℝ := δ₀ / 4; have hη : 0 < η := by positivity
  obtain ⟨τ₀, hτ₀_pos, hτ₀_lt⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ENNReal.ofReal τ₀ < M := by
    by_cases hM : M = ⊤
    · exact ⟨1, zero_lt_one, hM ▸ ENNReal.ofReal_lt_top⟩
    · have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hτ.ne' hM
      exact ⟨M.toReal / 2, half_pos hM_pos, by
        simpa [ENNReal.ofReal_toReal hM] using
          (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (half_lt_self hM_pos)⟩
  obtain ⟨ζ₀, hζ₀, hζ₀_lt⟩ := Metric.mem_nhds_iff.mp
    (hφ_usc (τ₀ * η) (by dsimp only; rw [hφ_zero]; positivity))
  set ζ : ℝ := min (ζ₀ / 2) (δ₀ / 2); have hζ : 0 < ζ := lt_min (half_pos hζ₀) (half_pos hδ₀)
  have hp_sub : ∀ p ∈ Metric.closedBall p₀ ζ,
      p ∈ Metric.ball p₀ ζ₀ ∧ p ∈ Metric.ball p₀ r ∧ p ∈ Metric.ball p₀ δ := fun p hp ↦ by
    have hdp : dist p p₀ ≤ ζ := Metric.mem_closedBall.mp hp
    exact ⟨hdp.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hζ₀)),
      hdp.trans_lt (((min_le_right _ _).trans_lt (half_lt_self hδ₀)).trans_le (min_le_left _ _)),
      hdp.trans_lt (((min_le_right _ _).trans_lt (half_lt_self hδ₀)).trans_le (min_le_right _ _))⟩
  have hpart1 : ∀ p ∈ Metric.closedBall p₀ ζ,
      ({z | φ p z ≤ 0} ∩ Metric.closedBall x₀ η).Nonempty := fun p hp ↦ by
    obtain ⟨hpζ₀, hpr, hpδ⟩ := hp_sub p hp
    have h1 : τ₀⁻¹ * φ p x₀ < η :=
      (mul_lt_mul_of_pos_left (hζ₀_lt hpζ₀) (inv_pos.mpr hτ₀_pos)).trans_eq (by field_simp)
    obtain ⟨z, hz_le0, hz_tau⟩ := ekeland_sublevel_of_ball hφ_nn (hlsc p hpr) hpδ hτ₀_pos hτ₀_lt
      (by rw [dist_self, zero_add]
          exact h1.trans_le ((div_le_self hδ₀.le (by norm_num)).trans (min_le_right _ _)))
    exact ⟨z, hz_le0, Metric.mem_closedBall.mpr
      (lt_of_mul_lt_mul_left (hz_tau.trans_lt (hζ₀_lt hpζ₀)) hτ₀_pos.le).le⟩
  refine ⟨η, hη, ζ, hζ, hpart1, fun p hp x hx ↦ ?_⟩
  obtain ⟨_, hpr, hpδ⟩ := hp_sub p hp; obtain ⟨z₀, hz₀_le, hz₀_ball⟩ := hpart1 p hp
  have hinf_ub : Metric.infEDist x {z | φ p z ≤ 0} ≤ ENNReal.ofReal (δ₀ / 2) := by
    refine (Metric.infEDist_le_edist_of_mem hz₀_le).trans ?_; rw [edist_dist]
    have h1 : dist x x₀ ≤ δ₀ / 4 := Metric.mem_closedBall.mp hx
    have h2 : dist x₀ z₀ ≤ δ₀ / 4 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz₀_ball
    exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle x x₀ z₀])
  refine le_inv_mul_of_forall_ofReal_lt
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hinf_ub) hτ fun τ hτ_pos hτ_lt ↦ ?_
  by_cases hfx : φ p x ≤ 0
  · rw [Metric.infEDist_zero_of_mem hfx]; exact bot_le
  · by_cases hcase : δ₀ / 2 ≤ τ⁻¹ * φ p x
    · refine hinf_ub.trans ((ENNReal.ofReal_le_ofReal hcase).trans_eq ?_)
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hτ_pos.le), ENNReal.ofReal_inv_of_pos hτ_pos]
    · push Not at hcase; have hx0 : dist x x₀ ≤ δ₀ / 4 := Metric.mem_closedBall.mp hx
      obtain ⟨w, hw_le0, hw_tau⟩ := ekeland_sublevel_of_ball hφ_nn (hlsc p hpr) hpδ hτ_pos hτ_lt
        ((by linarith : dist x x₀ + τ⁻¹ * φ p x < δ₀).trans_le (min_le_right _ _))
      have hwx : dist x w ≤ τ⁻¹ * φ p x := by
        rw [dist_comm, ← inv_mul_cancel_left₀ hτ_pos.ne' (dist w x)]
        exact mul_le_mul_of_nonneg_left hw_tau (by positivity)
      refine (Metric.infEDist_le_edist_of_mem hw_le0).trans ?_
      rw [edist_dist, ← ENNReal.ofReal_inv_of_pos hτ_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hτ_pos.le)]
      exact ENNReal.ofReal_le_ofReal hwx

/-- Continuity of `p ↦ meritFun C Q A p x₀` at `p₀` when `(p₀, x₀) ∈ graph (solMap C Q A)`,
`C` is l.s.c. at `(p₀, x₀)`, `Q` is l.s.c. at `(p₀, A p₀ x₀)`, and `p ↦ A p x₀` is continuous
at `p₀`. -/
theorem continuousAt_meritFun_left {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀))
    (hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀) :
    ContinuousAt (fun p ↦ meritFun C Q A p x₀) p₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δC, hδC, hC⟩ := hC_lsc.2 (ε / 3) (by positivity)
  obtain ⟨δQ, hδQ, hQ⟩ := hQ_lsc.2 (ε / 3) (by positivity)
  obtain ⟨δA, hδA, hA⟩ := Metric.continuousAt_iff.mp hA_cont (ε / 3) (by positivity)
  refine ⟨min δC (min δQ δA), by positivity, fun {p} hp ↦ ?_⟩
  obtain ⟨c, hcC, hcx₀⟩ := hC p (Metric.mem_closedBall.mpr (hp.le.trans (min_le_left _ _)))
  obtain ⟨q, hqQ, hqA⟩ := hQ p (Metric.mem_closedBall.mpr
    (hp.le.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h1 := (Metric.infDist_le_dist_of_mem hcC).trans_lt
    (by rw [dist_comm]; exact Metric.mem_ball.mp hcx₀)
  have h2 := (Metric.infDist_le_dist_of_mem hqQ).trans_lt
    (by rw [dist_comm]; exact Metric.mem_ball.mp hqA)
  have h3 := hA (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have htri := Metric.infDist_le_infDist_add_dist (x := A p x₀) (y := A p₀ x₀) (s := Q p)
  have hsol' : x₀ ∈ C p₀ ∧ A p₀ x₀ ∈ Q p₀ := SetValuedMap.mem_graph_iff.mp hsol
  rw [show meritFun C Q A p₀ x₀ = 0 by
      rw [meritFun_def, Metric.infDist_zero_of_mem hsol'.2,
        Metric.infDist_zero_of_mem hsol'.1, add_zero],
    dist_zero_right, Real.norm_of_nonneg meritFun_nonneg, meritFun_def]; linarith

/-- Scalarization criterion for the Aubin property: for `(p₀, x₀) ∈ SetValuedMap.graph F`,
`F` has the Aubin property around `(p₀, x₀)` if and only if `F` takes nonempty values near `p₀`
and `(p, x) ↦ Metric.infDist x (F p)` is locally Lipschitz around `(p₀, x₀)`. -/
theorem hasAubinAround_iff_locallyLipschitz_infDist {P X : Type*}
    [MetricSpace P] [MetricSpace X] {F : P → Set X} {p₀ : P} {x₀ : X}
    (hgph : (p₀, x₀) ∈ SetValuedMap.graph F) :
    HasAubinAround F p₀ x₀ ↔
      (∃ δ > 0, ∀ p ∈ Metric.closedBall p₀ δ, (F p).Nonempty) ∧
      IsMapLipAround (fun q : P × X ↦ Metric.infDist q.2 (F q.1)) (p₀, x₀) := by
  have hx₀F : x₀ ∈ F p₀ := SetValuedMap.mem_graph_iff.mp hgph
  constructor
  · rintro ⟨ℓ, _, hℓ, δ, hδ, η, hη, haub⟩
    have hne : ∀ p ∈ Metric.closedBall p₀ δ, (F p).Nonempty := fun p hp ↦ by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have hmem := haub p₀ (Metric.mem_closedBall_self hδ.le) p hp
        ⟨hx₀F, Metric.mem_closedBall_self hη.le⟩
      rw [hem, Metric.cthickening_empty] at hmem; exact hmem
    set r : ℝ := min δ (min (η / 4) (η / (4 * ℓ)))
    refine ⟨⟨δ, hδ, hne⟩, 1 + ℓ, by positivity, r, by positivity, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    have hside : ∀ a b : P × X, a ∈ Metric.closedBall (p₀, x₀) r →
        b ∈ Metric.closedBall (p₀, x₀) r →
        Metric.infDist a.2 (F a.1) - Metric.infDist b.2 (F b.1) ≤ (1 + ℓ) * dist a b := by
      intro a b ha hb
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at ha hb
      have haδ : a.1 ∈ Metric.closedBall p₀ δ :=
        Metric.mem_closedBall.mpr (ha.1.trans (min_le_left _ _))
      have hbδ : b.1 ∈ Metric.closedBall p₀ δ :=
        Metric.mem_closedBall.mpr (hb.1.trans (min_le_left _ _))
      have hx₀_inf := (TauCeti.mem_cthickening_iff_infDist_le (hne b.1 hbδ) (by positivity)).mp
        (haub p₀ (Metric.mem_closedBall_self hδ.le) b.1 hbδ
          ⟨hx₀F, Metric.mem_closedBall_self hη.le⟩)
      have hb' : dist p₀ b.1 ≤ η / (4 * ℓ) := by
        rw [dist_comm]; exact hb.1.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hlb : ℓ * dist p₀ b.1 ≤ η / 4 :=
        (mul_le_mul_of_nonneg_left hb' hℓ.le).trans_eq (by field_simp [hℓ.ne'])
      have hb2_x0 : dist b.2 x₀ ≤ η / 4 := hb.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hinf_b : Metric.infDist b.2 (F b.1) ≤ η / 2 := by
        linarith [Metric.infDist_le_infDist_add_dist (x := b.2) (y := x₀) (s := F b.1)]
      refine sub_le_iff_le_add'.mpr (real_le_of_forall_pos_le_add fun ε hε ↦ ?_)
      obtain ⟨y, hyF, hyb⟩ := (Metric.infDist_lt_iff (hne b.1 hbδ)).mp
        (lt_add_of_pos_right (Metric.infDist b.2 (F b.1)) (lt_min hε (by positivity : 0 < η / 4)))
      have hy_x0 : dist y x₀ ≤ η := by
        have h1 : dist y b.2 < η / 2 + η / 4 := by
          rw [dist_comm]; linarith [min_le_right ε (η / 4)]
        linarith [dist_triangle y b.2 x₀]
      have hy_inf : Metric.infDist y (F a.1) ≤ ℓ * dist a.1 b.1 := by
        rw [dist_comm a.1 b.1]
        exact (TauCeti.mem_cthickening_iff_infDist_le (hne a.1 haδ) (by positivity)).mp
          (haub b.1 hbδ a.1 haδ ⟨hyF, Metric.mem_closedBall.mpr hy_x0⟩)
      have ha_tri := Metric.infDist_le_infDist_add_dist (x := a.2) (y := y) (s := F a.1)
      have hy_tri := dist_triangle a.2 b.2 y
      have hm1 : ℓ * dist a.1 b.1 ≤ ℓ * dist a b :=
        mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _) hℓ.le
      have hda2 : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
      linarith [min_le_left ε (η / 4)]
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨hside q₁ q₂ hq₁ hq₂,
      by rw [dist_comm q₁ q₂]; exact hside q₂ q₁ hq₂ hq₁⟩
  · rintro ⟨⟨r₀, hr₀, hne⟩, ⟨ℓ, hℓ, δ, hδ, hlip⟩⟩
    refine ⟨ℓ, hgph, hℓ, min r₀ δ, by positivity, min r₀ δ, by positivity,
      fun p₁ hp₁ p₂ hp₂ x hx ↦ ?_⟩
    have hq₁ : (p₁, x) ∈ Metric.closedBall (p₀, x₀) δ := Metric.mem_closedBall.mpr (by
      rw [Prod.dist_eq]; exact max_le ((Metric.mem_closedBall.mp hp₁).trans (min_le_right _ _))
        ((Metric.mem_closedBall.mp hx.2).trans (min_le_right _ _)))
    have hq₂ : (p₂, x) ∈ Metric.closedBall (p₀, x₀) δ := Metric.mem_closedBall.mpr (by
      rw [Prod.dist_eq]; exact max_le ((Metric.mem_closedBall.mp hp₂).trans (min_le_right _ _))
        ((Metric.mem_closedBall.mp hx.2).trans (min_le_right _ _)))
    have hdist := hlip (p₂, x) hq₂ (p₁, x) hq₁
    dsimp only at hdist
    rw [Metric.infDist_zero_of_mem hx.1, dist_zero_right,
      Real.norm_of_nonneg Metric.infDist_nonneg, Prod.dist_eq, dist_self,
      max_eq_left dist_nonneg, dist_comm p₂ p₁] at hdist
    exact (TauCeti.mem_cthickening_iff_infDist_le
      (hne p₂ (Metric.closedBall_subset_closedBall (min_le_left _ _) hp₂))
      (mul_nonneg hℓ.le dist_nonneg)).mpr hdist

/-- Scalarization criterion for the Aubin property when `F` takes nonempty values on a closed ball
around `p₀`. -/
theorem hasAubinAround_iff_isMapLipAround_infDist_of_nonempty {P X : Type*}
    [MetricSpace P] [MetricSpace X] {F : P → Set X} {p₀ : P} {x₀ : X}
    (hgph : (p₀, x₀) ∈ SetValuedMap.graph F)
    {δ : ℝ} (hδ : 0 < δ) (hF_ne : ∀ p ∈ Metric.closedBall p₀ δ, (F p).Nonempty) :
    HasAubinAround F p₀ x₀ ↔
      IsMapLipAround (fun q : P × X ↦ Metric.infDist q.2 (F q.1)) (p₀, x₀) := by
  rw [hasAubinAround_iff_locallyLipschitz_infDist hgph]; exact and_iff_right ⟨δ, hδ, hF_ne⟩

end SlopeAndBasicLemma

end Papers.arxiv_2603_29703
