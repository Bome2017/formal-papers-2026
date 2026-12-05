module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "First-order approximations of
   multifunctions defined implicitly by "split" feasibility problems with applications to
   optimization", arXiv:2608.28319, https://arxiv.org/abs/2608.28319. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Parameterized Split Feasibility Problems, Dual Regularity, and Error Bounds

Formalization of the parameterized split feasibility problem setup, standing assumptions,
pointwise lower semicontinuity, residual merit function, dual regularity condition (`DRC`),
Solverbo-type error bound theorem, local solvability corollary, and introductory examples from
Amos Uderzo's paper *"First-order approximations of multifunctions defined implicitly by 'split'
feasibility problems with applications to optimization"* (`arXiv:2608.28319`).

All declarations are proved constructively or classically under standard Lean axioms.
-/

namespace Papers.arxiv_2608_28319

open Filter Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise

public section

/-! ### 1. Standing Assumptions and Solution Map -/

/-- Standing convexity, closedness, and nonemptiness assumptions `(a₁)` on the constraint
multifunctions `C : P → Set X` and `Q : P → Set Y` of a parameterized split feasibility problem. -/
@[expose] def IsSplitFeasibleData {P X Y : Type*}
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    (C : P → Set X) (Q : P → Set Y) : Prop :=
  (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
    (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))

theorem isSplitFeasibleData_def {P X Y : Type*}
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    (C : P → Set X) (Q : P → Set Y) :
    IsSplitFeasibleData C Q =
      ((∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
        (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))) := rfl

@[simp, grind =]
theorem isSplitFeasibleData_iff {P X Y : Type*}
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    {C : P → Set X} {Q : P → Set Y} :
    IsSplitFeasibleData C Q ↔
      (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
        (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) := Iff.rfl

/-- The solution set-valued map `S(p) = {x ∈ C(p) | A(p, x) ∈ Q(p)}` of a parameterized split
feasibility problem. -/
@[expose] def solutionMap {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y) (p : P) : Set X :=
  {x ∈ C p | A p x ∈ Q p}

theorem solutionMap_def {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y) (p : P) :
    solutionMap A C Q p = {x ∈ C p | A p x ∈ Q p} := rfl

@[simp, grind =]
theorem mem_solutionMap_iff {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y} {p : P} {x : X} :
    x ∈ solutionMap A C Q p ↔ x ∈ C p ∧ A p x ∈ Q p := Iff.rfl

theorem solutionMap_eq_inter_preimage {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y) (p : P) :
    solutionMap A C Q p = C p ∩ (A p) ⁻¹' Q p := rfl

theorem isClosed_solutionMap {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q) (p : P) :
    IsClosed (solutionMap A C Q p) :=
  (hdata.1 p).2.1.inter ((hdata.2 p).2.1.preimage (A p).continuous)

theorem convex_solutionMap {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q) (p : P) :
    Convex ℝ (solutionMap A C Q p) :=
  (hdata.1 p).2.2.inter ((hdata.2 p).2.2.linear_preimage (A p).toLinearMap)

/-! ### 2. Pointwise Lower Semicontinuity -/

/-- Pointwise lower semicontinuity of a set-valued map `F : α → Set β` at `(p₀, x₀) ∈ graph F`:
for every neighborhood `V` of `x₀`, `F p ∩ V` is nonempty for all `p` sufficiently near `p₀`. -/
@[expose] def IsLowerSemicontinuousAtPt {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (F : α → Set β) (p₀ : α) (x₀ : β) : Prop :=
  x₀ ∈ F p₀ ∧ ∀ V ∈ 𝓝 x₀, ∀ᶠ p in 𝓝 p₀, (F p ∩ V).Nonempty

theorem isLowerSemicontinuousAtPt_def {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (F : α → Set β) (p₀ : α) (x₀ : β) :
    IsLowerSemicontinuousAtPt F p₀ x₀ =
      (x₀ ∈ F p₀ ∧ ∀ V ∈ 𝓝 x₀, ∀ᶠ p in 𝓝 p₀, (F p ∩ V).Nonempty) := rfl

@[simp, grind =]
theorem isLowerSemicontinuousAtPt_iff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {F : α → Set β} {p₀ : α} {x₀ : β} :
    IsLowerSemicontinuousAtPt F p₀ x₀ ↔
      x₀ ∈ F p₀ ∧ ∀ V ∈ 𝓝 x₀, ∀ᶠ p in 𝓝 p₀, (F p ∩ V).Nonempty := Iff.rfl

theorem isLowerSemicontinuousAtPt_of_lowerHemicontinuousAt {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {F : α → Set β} {p₀ : α} {x₀ : β}
    (hF : LowerHemicontinuousAt F p₀) (hx₀ : x₀ ∈ F p₀) :
    IsLowerSemicontinuousAtPt F p₀ x₀ := by
  refine ⟨hx₀, fun V hV ↦ ?_⟩
  rcases mem_nhds_iff.mp hV with ⟨U, hUV, hUopen, hx₀U⟩
  have hne : (F p₀ ∩ U).Nonempty := ⟨x₀, hx₀, hx₀U⟩
  exact (lowerHemicontinuousAt_iff.mp hF U hUopen hne).mono fun p hp ↦
    hp.mono (inter_subset_inter_right _ hUV)

theorem tendsto_infDist_eq_zero_of_isLowerSemicontinuousAtPt {α β : Type*}
    [TopologicalSpace α] [PseudoMetricSpace β] {F : α → Set β} {p₀ : α} {x₀ : β}
    (hF : IsLowerSemicontinuousAtPt F p₀ x₀) :
    Tendsto (fun p ↦ Metric.infDist x₀ (F p)) (𝓝 p₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine (hF.2 (Metric.ball x₀ ε) (Metric.ball_mem_nhds x₀ hε)).mono fun p hp ↦ ?_
  rcases hp with ⟨y, hyF, hyB⟩
  have h0 : 0 ≤ Metric.infDist x₀ (F p) := Metric.infDist_nonneg
  have hle : Metric.infDist x₀ (F p) ≤ dist x₀ y := Metric.infDist_le_dist_of_mem hyF
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  rw [Metric.mem_ball, dist_comm] at hyB
  linarith

/-! ### 3. Merit Function, Closed Thickening, and Dual Regularity Condition -/

/-- The image-space feasibility residual `μ_{A,Q}(p, x) = dist(A(p, x), Q(p))`. -/
@[expose] noncomputable def meritAQ {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (Q : P → Set Y) (p : P) (x : X) : ℝ :=
  Metric.infDist (A p x) (Q p)

theorem meritAQ_def {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (Q : P → Set Y) (p : P) (x : X) :
    meritAQ A Q p x = Metric.infDist (A p x) (Q p) := rfl

@[simp, grind =]
theorem meritAQ_apply {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (Q : P → Set Y) (p : P) (x : X) :
    meritAQ A Q p x = Metric.infDist (A p x) (Q p) := rfl

theorem meritAQ_nonneg {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (Q : P → Set Y) (p : P) (x : X) :
    0 ≤ meritAQ A Q p x := Metric.infDist_nonneg

/-- The domain-space feasibility residual `μ_C(p, x) = dist(x, C(p))`. -/
@[expose] noncomputable def meritC {P X : Type*} [PseudoMetricSpace X]
    (C : P → Set X) (p : P) (x : X) : ℝ :=
  Metric.infDist x (C p)

theorem meritC_def {P X : Type*} [PseudoMetricSpace X]
    (C : P → Set X) (p : P) (x : X) :
    meritC C p x = Metric.infDist x (C p) := rfl

@[simp, grind =]
theorem meritC_apply {P X : Type*} [PseudoMetricSpace X]
    (C : P → Set X) (p : P) (x : X) :
    meritC C p x = Metric.infDist x (C p) := rfl

theorem meritC_nonneg {P X : Type*} [PseudoMetricSpace X]
    (C : P → Set X) (p : P) (x : X) :
    0 ≤ meritC C p x := Metric.infDist_nonneg

/-- The total feasibility residual merit function
`μ(p, x) = dist(A(p, x), Q(p)) + dist(x, C(p))`. -/
@[expose] noncomputable def meritFun {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y) (p : P) (x : X) : ℝ :=
  meritAQ A Q p x + meritC C p x

theorem meritFun_def {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y) (p : P) (x : X) :
    meritFun A C Q p x = meritAQ A Q p x + meritC C p x := rfl

@[simp, grind =]
theorem meritFun_apply {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y) (p : P) (x : X) :
    meritFun A C Q p x = meritAQ A Q p x + meritC C p x := rfl

theorem meritFun_nonneg {P X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y) (p : P) (x : X) :
    0 ≤ meritFun A C Q p x :=
  add_nonneg (meritAQ_nonneg A Q p x) (meritC_nonneg C p x)

theorem mem_solutionMap_iff_meritFun_eq_zero {P X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q) {p : P} {x : X} :
    x ∈ solutionMap A C Q p ↔ meritFun A C Q p x = 0 := by
  have hC_mem : x ∈ C p ↔ meritC C p x = 0 := by
    rw [meritC_apply, (hdata.1 p).2.1.mem_iff_infDist_zero (hdata.1 p).1]
  have hQ_mem : A p x ∈ Q p ↔ meritAQ A Q p x = 0 := by
    rw [meritAQ_apply, (hdata.2 p).2.1.mem_iff_infDist_zero (hdata.2 p).1]
  rw [mem_solutionMap_iff, hC_mem, hQ_mem, meritFun_apply]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro hsum
    have h1 := meritAQ_nonneg A Q p x
    have h2 := meritC_nonneg C p x
    exact ⟨by linarith, by linarith⟩

/-- The closed `r`-enlargement `B[S; r] = {z | dist(z, S) ≤ r}` of a subset `S` in a
pseudometric space. -/
@[expose] noncomputable def closedThickening {E : Type*} [PseudoMetricSpace E]
    (S : Set E) (r : ℝ) : Set E :=
  {z | Metric.infDist z S ≤ r}

theorem closedThickening_def {E : Type*} [PseudoMetricSpace E] (S : Set E) (r : ℝ) :
    closedThickening S r = {z | Metric.infDist z S ≤ r} := rfl

@[simp, grind =]
theorem mem_closedThickening_iff {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {r : ℝ} {z : E} :
    z ∈ closedThickening S r ↔ Metric.infDist z S ≤ r := Iff.rfl

theorem closedThickening_zero_of_isClosed {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : IsClosed S) (hSne : S.Nonempty) :
    closedThickening S 0 = S := by
  ext z
  rw [mem_closedThickening_iff]
  constructor
  · intro h
    exact (hS.mem_iff_infDist_zero hSne).mpr (le_antisymm h Metric.infDist_nonneg)
  · intro hz
    rw [(hS.mem_iff_infDist_zero hSne).mp hz]

theorem isClosed_closedThickening {E : Type*} [PseudoMetricSpace E]
    (S : Set E) (r : ℝ) :
    IsClosed (closedThickening S r) :=
  isClosed_le (Metric.continuous_infDist_pt S) continuous_const

private theorem convexOn_infDist_univ {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hSne : S.Nonempty) (hS : Convex ℝ S) :
    ConvexOn ℝ Set.univ (fun z : E ↦ Metric.infDist z S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  have hle_uv : ∀ u ∈ S, ∀ v ∈ S,
      Metric.infDist (a • x + b • y) S ≤ a * dist x u + b * dist y v := by
    intro u hu v hv
    calc Metric.infDist (a • x + b • y) S
        ≤ dist (a • x + b • y) (a • u + b • v) :=
          Metric.infDist_le_dist_of_mem (hS hu hv ha hb hab)
      _ = ‖a • (x - u) + b • (y - v)‖ := by
          rw [dist_eq_norm]
          congr 1
          module
      _ ≤ ‖a • (x - u)‖ + ‖b • (y - v)‖ := norm_add_le _ _
      _ = a * dist x u + b * dist y v := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            dist_eq_norm, dist_eq_norm]
  rcases hSne with ⟨s₀, hs₀⟩
  let _ : Nonempty S := ⟨⟨s₀, hs₀⟩⟩
  have h1 : ∀ u ∈ S, Metric.infDist (a • x + b • y) S - a * dist x u ≤
      b * Metric.infDist y S := by
    intro u hu
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have h0 : Metric.infDist (a • x + (0 : ℝ) • y) S ≤ a * dist x u := by
        simpa using hle_uv u hu s₀ hs₀
      linarith
    · rw [mul_comm b, ← div_le_iff₀ hb_pos, Metric.infDist_eq_iInf (x := y)]
      refine le_ciInf fun v ↦ ?_
      rw [div_le_iff₀ hb_pos]
      linarith [hle_uv u hu v.1 v.2, mul_comm b (dist y v.1)]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using h1 s₀ hs₀
  · have h2 : (Metric.infDist (a • x + b • y) S - b * Metric.infDist y S) / a ≤
        Metric.infDist x S := by
      rw [Metric.infDist_eq_iInf (x := x)]
      refine le_ciInf fun u ↦ ?_
      rw [div_le_iff₀ ha_pos]
      linarith [h1 u.1 u.2, mul_comm a (dist x u.1)]
    rw [div_le_iff₀ ha_pos] at h2
    linarith

theorem convex_closedThickening {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hSne : S.Nonempty) (hS : Convex ℝ S) (r : ℝ) :
    Convex ℝ (closedThickening S r) := by
  simpa [closedThickening_def] using (convexOn_infDist_univ hSne hS).convex_le r

theorem mem_closedThickening_self {E : Type*} [PseudoMetricSpace E]
    (S : Set E) (z : E) :
    z ∈ closedThickening S (Metric.infDist z S) := by
  rw [mem_closedThickening_iff]

/-- First regularity modulus `τ_{A,Q}(δ)` on the region `μ_{A,Q}(p, x) > 0` near `(pBar, xBar)`. -/
@[expose] noncomputable def dualRegTauAQ {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ (p : P) (x : X) (yStar : StrongDual ℝ Y) (xStarC : StrongDual ℝ X),
    0 < meritAQ A Q p x ∧
    p ∈ Metric.ball pBar δ ∧
    x ∈ Metric.ball xBar δ ∧
    yStar ∈ frechetNormalCone (closedThickening (Q p) (meritAQ A Q p x)) (A p x) ∧
    ‖yStar‖ = 1 ∧
    xStarC ∈ frechetNormalCone (closedThickening (C p) (meritC C p x)) x ∧
    ‖xStarC‖ ≤ 1 ∧
    q = ENNReal.ofReal ‖adjointCLM (A p) yStar + xStarC‖}

theorem dualRegTauAQ_def {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (δ : ℝ) :
    dualRegTauAQ A C Q pBar xBar δ =
      sInf {q : ℝ≥0∞ | ∃ (p : P) (x : X) (yStar : StrongDual ℝ Y) (xStarC : StrongDual ℝ X),
        0 < meritAQ A Q p x ∧
        p ∈ Metric.ball pBar δ ∧
        x ∈ Metric.ball xBar δ ∧
        yStar ∈ frechetNormalCone (closedThickening (Q p) (meritAQ A Q p x)) (A p x) ∧
        ‖yStar‖ = 1 ∧
        xStarC ∈ frechetNormalCone (closedThickening (C p) (meritC C p x)) x ∧
        ‖xStarC‖ ≤ 1 ∧
        q = ENNReal.ofReal ‖adjointCLM (A p) yStar + xStarC‖} := rfl

/-- Second regularity modulus `τ_C(δ)` on the region `μ_{A,Q}(p, x) = 0`, `μ_C(p, x) > 0` near
`(pBar, xBar)`. -/
@[expose] noncomputable def dualRegTauC {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ (p : P) (x : X) (yStar : StrongDual ℝ Y) (xStarC : StrongDual ℝ X),
    meritAQ A Q p x = 0 ∧
    0 < meritC C p x ∧
    p ∈ Metric.ball pBar δ ∧
    x ∈ Metric.ball xBar δ ∧
    yStar ∈ frechetNormalCone (Q p) (A p x) ∧
    ‖yStar‖ ≤ 1 ∧
    xStarC ∈ frechetNormalCone (closedThickening (C p) (meritC C p x)) x ∧
    ‖xStarC‖ = 1 ∧
    q = ENNReal.ofReal ‖adjointCLM (A p) yStar + xStarC‖}

theorem dualRegTauC_def {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (δ : ℝ) :
    dualRegTauC A C Q pBar xBar δ =
      sInf {q : ℝ≥0∞ | ∃ (p : P) (x : X) (yStar : StrongDual ℝ Y) (xStarC : StrongDual ℝ X),
        meritAQ A Q p x = 0 ∧
        0 < meritC C p x ∧
        p ∈ Metric.ball pBar δ ∧
        x ∈ Metric.ball xBar δ ∧
        yStar ∈ frechetNormalCone (Q p) (A p x) ∧
        ‖yStar‖ ≤ 1 ∧
        xStarC ∈ frechetNormalCone (closedThickening (C p) (meritC C p x)) x ∧
        ‖xStarC‖ = 1 ∧
        q = ENNReal.ofReal ‖adjointCLM (A p) yStar + xStarC‖} := rfl

/-- Combined dual regularity modulus `τ(δ) = min {τ_{A,Q}(δ), τ_C(δ)}`. -/
@[expose] noncomputable def dualRegTau {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (δ : ℝ) : ℝ≥0∞ :=
  min (dualRegTauAQ A C Q pBar xBar δ) (dualRegTauC A C Q pBar xBar δ)

theorem dualRegTau_def {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (δ : ℝ) :
    dualRegTau A C Q pBar xBar δ =
      min (dualRegTauAQ A C Q pBar xBar δ) (dualRegTauC A C Q pBar xBar δ) := rfl

theorem dualRegTau_le_dualRegTauAQ {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (δ : ℝ) :
    dualRegTau A C Q pBar xBar δ ≤ dualRegTauAQ A C Q pBar xBar δ :=
  min_le_left _ _

theorem dualRegTau_le_dualRegTauC {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) (δ : ℝ) :
    dualRegTau A C Q pBar xBar δ ≤ dualRegTauC A C Q pBar xBar δ :=
  min_le_right _ _

/-- The Dual Regularity Condition (`DRC`) near `(pBar, xBar)`: `∃ δ > 0, τ(δ) > 0`. -/
@[expose] def SatisfiesDRC {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) : Prop :=
  ∃ δ > (0 : ℝ), 0 < dualRegTau A C Q pBar xBar δ

theorem satisfiesDRC_def {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) :
    SatisfiesDRC A C Q pBar xBar = (∃ δ > (0 : ℝ), 0 < dualRegTau A C Q pBar xBar δ) := rfl

@[simp, grind =]
theorem satisfiesDRC_iff {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    {pBar : P} {xBar : X} :
    SatisfiesDRC A C Q pBar xBar ↔ ∃ δ > (0 : ℝ), 0 < dualRegTau A C Q pBar xBar δ := Iff.rfl

/-! ### 4. Error Bound Theorem and Local Solvability -/

private theorem subdiff_infDist_normal_and_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hSne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {z₀ : E} {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ (Metric.infDist z S : EReal)) z₀) :
    ξ ∈ frechetNormalCone (closedThickening S (Metric.infDist z₀ S)) z₀ ∧
      ‖ξ‖ ≤ 1 ∧ (z₀ ∉ S → ‖ξ‖ = 1) := by
  have hsub : ∀ z : E, Metric.infDist z₀ S + ξ (z - z₀) ≤ Metric.infDist z S := by
    intro z
    have h1 := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ E).flip
      (f := fun w ↦ (Metric.infDist w S : EReal)) hξ z
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact h1
  have hnormal : ξ ∈ frechetNormalCone (closedThickening S (Metric.infDist z₀ S)) z₀ := by
    rw [mem_frechetNormalCone_iff_of_convex
      (convex_closedThickening hSne hS_conv _) (mem_closedThickening_self S z₀)]
    intro y hy
    rw [mem_closedThickening_iff] at hy
    linarith [hsub y]
  have hnorm_le : ‖ξ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound ξ zero_le_one fun v ↦ ?_
    rw [one_mul, Real.norm_eq_abs, abs_le]
    have hpos : ξ v ≤ ‖v‖ := by
      have h1 := hsub (z₀ + v)
      rw [add_sub_cancel_left] at h1
      have h2 : Metric.infDist (z₀ + v) S ≤ Metric.infDist z₀ S + dist (z₀ + v) z₀ :=
        Metric.infDist_le_infDist_add_dist
      rw [dist_eq_norm, add_sub_cancel_left] at h2
      linarith
    have hneg : -‖v‖ ≤ ξ v := by
      have h1 := hsub (z₀ + (-v))
      rw [add_sub_cancel_left, map_neg] at h1
      have h2 : Metric.infDist (z₀ + (-v)) S ≤ Metric.infDist z₀ S + dist (z₀ + (-v)) z₀ :=
        Metric.infDist_le_infDist_add_dist
      rw [dist_eq_norm, add_sub_cancel_left, norm_neg] at h2
      linarith
    exact ⟨hneg, hpos⟩
  refine ⟨hnormal, hnorm_le, fun hz₀ ↦ le_antisymm hnorm_le ?_⟩
  have hd_pos : 0 < Metric.infDist z₀ S :=
    (hS_closed.notMem_iff_infDist_pos hSne).mp hz₀
  have h6 : Metric.infDist z₀ S ≤ ‖ξ‖ * Metric.infDist z₀ S :=
    le_of_forall_pos_le_add fun ε' hε' ↦ by
      rcases (Metric.infDist_lt_iff hSne).mp (lt_add_of_pos_right _ hε') with ⟨y', hy'S, hydist'⟩
      have h1' := hsub y'
      rw [Metric.infDist_zero_of_mem hy'S] at h1'
      have h2' : Metric.infDist z₀ S ≤ ξ (z₀ - y') := by
        have : ξ (z₀ - y') = -ξ (y' - z₀) := by rw [← map_neg, neg_sub]
        linarith
      have h3' : ξ (z₀ - y') ≤ ‖ξ‖ * ‖z₀ - y'‖ :=
        (Real.le_norm_self _).trans (ξ.le_opNorm (z₀ - y'))
      rw [← dist_eq_norm] at h3'
      have h4' : ‖ξ‖ * dist z₀ y' ≤ ‖ξ‖ * (Metric.infDist z₀ S + ε') :=
        mul_le_mul_of_nonneg_left hydist'.le (norm_nonneg ξ)
      nlinarith [norm_nonneg ξ, hε'.le]
  exact (le_mul_iff_one_le_left hd_pos).mp h6

private theorem ekeland_contradiction {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} {δ : ℝ} (_hδ : 0 < δ)
    {p : P} (hp : p ∈ Metric.ball pBar δ)
    {xHat : X} (hxHat_ball : xHat ∈ Metric.ball xBar δ)
    (hxHat_pos : 0 < meritFun A C Q p xHat)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hmin : ∀ z : X, z ≠ xHat →
      meritFun A C Q p xHat < meritFun A C Q p z + γ * dist z xHat) :
    dualRegTau A C Q pBar xBar δ ≤ ENNReal.ofReal γ := by
  let f : X → EReal := fun z ↦ (Metric.infDist z (C p) : EReal)
  let g : Y → EReal := fun w ↦ (Metric.infDist w (Q p) : EReal)
  let h : X → EReal := fun z ↦ ((γ * ‖z - xHat‖ : ℝ) : EReal)
  have hf_conv : Convex ℝ {q : X × ℝ | f q.1 ≤ q.2} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, f,
      EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    have hcx := (convexOn_infDist_univ (hdata.1 p).1 (hdata.1 p).2.2).2
      (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hcx
    nlinarith
  have hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2} := by
    rintro ⟨y₁, r₁⟩ hr₁ ⟨y₂, r₂⟩ hr₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, g,
      EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    have hcy := (convexOn_infDist_univ (hdata.2 p).1 (hdata.2 p).2.2).2
      (mem_univ y₁) (mem_univ y₂) ha hb hab
    simp only [smul_eq_mul] at hcy
    nlinarith
  have hh_conv : Convex ℝ {q : X × ℝ | h q.1 ≤ q.2} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, h,
      EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    have hlin : (a • x₁ + b • x₂) - xHat = a • (x₁ - xHat) + b • (x₂ - xHat) := by
      have h1 : xHat = (a + b) • xHat := by rw [hab, one_smul]
      conv_lhs => rw [h1]
      module
    have htri : ‖(a • x₁ + b • x₂) - xHat‖ ≤ a * ‖x₁ - xHat‖ + b * ‖x₂ - xHat‖ := by
      rw [hlin]
      calc ‖a • (x₁ - xHat) + b • (x₂ - xHat)‖
          ≤ ‖a • (x₁ - xHat)‖ + ‖b • (x₂ - xHat)‖ := norm_add_le _ _
        _ = a * ‖x₁ - xHat‖ + b * ‖x₂ - xHat‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  have hfg_conv : Convex ℝ {q : X × ℝ | (f q.1 + g (A p q.1)) ≤ q.2} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, f, g,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    have hcx := (convexOn_infDist_univ (hdata.1 p).1 (hdata.1 p).2.2).2
      (mem_univ x₁) (mem_univ x₂) ha hb hab
    have hcy := (convexOn_infDist_univ (hdata.2 p).1 (hdata.2 p).2.2).2
      (mem_univ (A p x₁)) (mem_univ (A p x₂)) ha hb hab
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul] at hcx hcy
    nlinarith
  have hlocmin : IsLocalMin (fun z ↦ (f z + g (A p z)) + h z) xHat := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rcases eq_or_ne z xHat with rfl | hne
    · exact le_rfl
    · simp only [f, g, h, ← EReal.coe_add, EReal.coe_le_coe_iff,
        sub_self, norm_zero, mul_zero, add_zero]
      have hlt := hmin z hne
      simp only [dist_eq_norm, meritFun_apply, meritAQ_apply, meritC_apply] at hlt
      linarith
  have h0_fsub : (0 : StrongDual ℝ X) ∈
      frechetSubdiff (fun z ↦ (f z + g (A p z)) + h z) xHat :=
    zero_mem_frechetSubdiff_of_isLocalMin
      (by simp [f, g, h, ← EReal.coe_add]) (by simp [f, g, h, ← EReal.coe_add]) hlocmin
  have htot_conv : Convex ℝ {q : X × ℝ | ((f q.1 + g (A p q.1)) + h q.1) ≤ q.2} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, f, g, h,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hr₁ hr₂ ⊢
    have h1 := hfg_conv (x := (x₁, Metric.infDist x₁ (C p) + Metric.infDist (A p x₁) (Q p)))
      (by simp [f, g, ← EReal.coe_add])
      (y := (x₂, Metric.infDist x₂ (C p) + Metric.infDist (A p x₂) (Q p)))
      (by simp [f, g, ← EReal.coe_add]) ha hb hab
    have h2 := hh_conv (x := (x₁, γ * ‖x₁ - xHat‖))
      (by simp [h]) (y := (x₂, γ * ‖x₂ - xHat‖)) (by simp [h]) ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, f, g, h,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    nlinarith
  rw [frechetSubdiff_eq_subdifferential_of_convex_epigraph htot_conv] at h0_fsub
  have hqual1 : ∃ x₀ : X, f x₀ + g (A p x₀) ≠ ⊤ ∧ h x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, h w ≤ M := by
    refine ⟨xHat, by simp [f, g, ← EReal.coe_add], by simp [h], (1 : ℝ), ?_⟩
    have hcont : Continuous (fun w : X ↦ γ * ‖w - xHat‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    have hlt1 : (fun w : X ↦ γ * ‖w - xHat‖) xHat < (1 : ℝ) := by simp
    refine (hcont.continuousAt.eventually (isOpen_Iio.mem_nhds hlt1)).mono fun w hw ↦ ?_
    simp only [h]
    exact EReal.coe_le_coe_iff.2 hw.le
  have hsum1 := TauCeti.subdifferential_add_eq hfg_conv hh_conv
    (fun z ↦ by simp [f, g, ← EReal.coe_add]) (fun z ↦ EReal.coe_ne_bot _) hqual1 xHat
  change (0 : StrongDual ℝ X) ∈
    TauCeti.subdifferential (topDualPairing ℝ X).flip
      ((fun z ↦ f z + g (A p z)) + h) xHat at h0_fsub
  rw [hsum1] at h0_fsub
  rcases Set.mem_add.mp h0_fsub with ⟨ξ₁, hξ₁, ξ₂, hξ₂, hξ_sum⟩
  have hqual2 : ∃ x₀ : X, f x₀ ≠ ⊤ ∧ g (A p x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (A p x₀), g w ≤ M := by
    refine ⟨xHat, by simp [f], by simp [g], Metric.infDist (A p xHat) (Q p) + 1, ?_⟩
    refine ((Metric.continuous_infDist_pt (Q p)).continuousAt.eventually
      (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun w hw ↦ ?_
    exact EReal.coe_le_coe_iff.2 hw.le
  rw [TauCeti.subdifferential_add_comp_eq (A p) hf_conv hg_conv
    (fun z ↦ EReal.coe_ne_bot _) (fun w ↦ EReal.coe_ne_bot _) hqual2 xHat] at hξ₁
  rcases Set.mem_add.mp hξ₁ with ⟨xStarC, hxStarC, _, ⟨yStar, hyStar, rfl⟩, rfl⟩
  have hξ₂_norm : ‖ξ₂‖ ≤ γ := by
    refine ContinuousLinearMap.opNorm_le_bound ξ₂ hγ_pos.le fun v ↦ ?_
    have hbound : ∀ w : X, ξ₂ w ≤ γ * ‖w‖ := by
      intro w
      have h1 := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ X).flip
        (f := h) hξ₂ (xHat + w)
      simp only [h, sub_self, norm_zero, mul_zero, add_sub_cancel_left, EReal.coe_zero,
        zero_add, EReal.coe_le_coe_iff] at h1
      exact h1
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hbound v⟩
    have hneg := hbound (-v)
    rw [map_neg, norm_neg] at hneg
    linarith
  have hadj_norm : ‖adjointCLM (A p) yStar + xStarC‖ ≤ γ := by
    have heq : adjointCLM (A p) yStar + xStarC = -ξ₂ := by
      ext v
      have h0v : (xStarC + yStar.comp (A p) + ξ₂) v = (0 : StrongDual ℝ X) v := by
        rw [hξ_sum]
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, neg_apply] at h0v ⊢
      change yStar (A p v) + xStarC v = -ξ₂ v
      linarith
    rw [heq, norm_neg]
    exact hξ₂_norm
  obtain ⟨hxC_cone, hxC_le, hxC_eq⟩ :=
    subdiff_infDist_normal_and_norm (hdata.1 p).1 (hdata.1 p).2.1 (hdata.1 p).2.2 hxStarC
  obtain ⟨hyQ_cone, hyQ_le, hyQ_eq⟩ :=
    subdiff_infDist_normal_and_norm (hdata.2 p).1 (hdata.2 p).2.1 (hdata.2 p).2.2 hyStar
  rcases lt_or_eq_of_le (meritAQ_nonneg A Q p xHat) with hAQ_pos | hAQ_zero
  · have hy_notMem : A p xHat ∉ Q p :=
      ((hdata.2 p).2.1.notMem_iff_infDist_pos (hdata.2 p).1).mpr hAQ_pos
    refine (dualRegTau_le_dualRegTauAQ A C Q pBar xBar δ).trans ?_
    refine (csInf_le (OrderBot.bddBelow _) ?_).trans (ENNReal.ofReal_le_ofReal hadj_norm)
    exact ⟨p, xHat, yStar, xStarC, hAQ_pos, hp, hxHat_ball, hyQ_cone,
      hyQ_eq hy_notMem, hxC_cone, hxC_le, rfl⟩
  · have hAQ_zero' : meritAQ A Q p xHat = 0 := hAQ_zero.symm
    have hC_pos : 0 < meritC C p xHat := by
      rw [meritFun_apply, hAQ_zero', zero_add] at hxHat_pos
      exact hxHat_pos
    have hx_notMem : xHat ∉ C p :=
      ((hdata.1 p).2.1.notMem_iff_infDist_pos (hdata.1 p).1).mpr hC_pos
    have hyQ_cone0 : yStar ∈ frechetNormalCone (Q p) (A p xHat) := by
      rw [meritAQ_apply] at hAQ_zero'
      rwa [hAQ_zero', closedThickening_zero_of_isClosed (hdata.2 p).2.1 (hdata.2 p).1] at hyQ_cone
    refine (dualRegTau_le_dualRegTauC A C Q pBar xBar δ).trans ?_
    refine (csInf_le (OrderBot.bddBelow _) ?_).trans (ENNReal.ofReal_le_ofReal hadj_norm)
    exact ⟨p, xHat, yStar, xStarC, hAQ_zero', hC_pos, hp, hxHat_ball, hyQ_cone0,
      hyQ_le, hxC_cone, hxC_eq hx_notMem, rfl⟩

/-- **Solverbo-type error bound theorem** for parameterized split feasibility problems:
under standing assumptions `(a₁)`–`(a₂)`, pointwise lower semicontinuity of `C` and `Q`,
continuity of `p ↦ A(p, xBar)` at `pBar`, and the dual regularity condition `τ(δ) > 0`, there
exist `η, ζ > 0` such that `S(p) ∩ B[xBar; η] ≠ ∅` for all `p ∈ B[pBar; ζ]` and
`τ(δ) · dist(x, S(p)) ≤ μ(p, x)` on `B[pBar; ζ] × B[xBar; η]`. -/
theorem errorBound_solutionMap {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : IsLowerSemicontinuousAtPt C pBar xBar)
    (hQ_lsc : IsLowerSemicontinuousAtPt Q pBar (A pBar xBar))
    (hA_cont : ContinuousAt (fun p ↦ A p xBar) pBar)
    {δ : ℝ} (hδ : 0 < δ) (hτ : 0 < dualRegTau A C Q pBar xBar δ) :
    ∃ η > (0 : ℝ), η ≤ δ ∧ ∃ ζ > (0 : ℝ),
      (∀ p ∈ Metric.closedBall pBar ζ, (solutionMap A C Q p ∩ Metric.closedBall xBar η).Nonempty) ∧
      (∀ p ∈ Metric.closedBall pBar ζ, ∀ x ∈ Metric.closedBall xBar η,
        dualRegTau A C Q pBar xBar δ * Metric.infEDist x (solutionMap A C Q p) ≤
          ENNReal.ofReal (meritFun A C Q p x)) ∧
      (dualRegTau A C Q pBar xBar δ < ⊤ →
        ∀ p ∈ Metric.closedBall pBar ζ, ∀ x ∈ Metric.closedBall xBar η,
          Metric.infDist x (solutionMap A C Q p) ≤
            (dualRegTau A C Q pBar xBar δ).toReal⁻¹ * meritFun A C Q p x) := by
  have hxBar_mem : xBar ∈ solutionMap A C Q pBar := hgraph
  have hmerit_tendsto : Tendsto (fun p ↦ meritFun A C Q p xBar) (𝓝 pBar) (𝓝 0) := by
    have hC_t := tendsto_infDist_eq_zero_of_isLowerSemicontinuousAtPt hC_lsc
    have hQ_t := tendsto_infDist_eq_zero_of_isLowerSemicontinuousAtPt hQ_lsc
    have hA_t : Tendsto (fun p ↦ dist (A p xBar) (A pBar xBar)) (𝓝 pBar) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hA_cont
    rw [Metric.tendsto_nhds] at hC_t hQ_t hA_t ⊢
    intro ε hε
    filter_upwards [hC_t (ε / 3) (by linarith), hQ_t (ε / 3) (by linarith),
      hA_t (ε / 3) (by linarith)] with p hCp hQp hAp
    have h0 := meritFun_nonneg A C Q p xBar
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at *
    rw [abs_of_nonneg Metric.infDist_nonneg] at hCp hQp
    rw [abs_of_nonneg dist_nonneg] at hAp
    have htri : Metric.infDist (A p xBar) (Q p) ≤
        Metric.infDist (A pBar xBar) (Q p) + dist (A p xBar) (A pBar xBar) :=
      Metric.infDist_le_infDist_add_dist
    rw [meritFun_apply, meritAQ_apply, meritC_apply]
    linarith
  obtain ⟨c₀, hc₀_pos, hc₀_lt⟩ : ∃ c₀ > (0 : ℝ),
      ENNReal.ofReal c₀ < dualRegTau A C Q pBar xBar δ := by
    rcases eq_top_or_lt_top (dualRegTau A C Q pBar xBar δ) with htop | hlt
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < (dualRegTau A C Q pBar xBar δ).toReal :=
        ENNReal.toReal_pos hτ.ne' hlt.ne
      refine ⟨(dualRegTau A C Q pBar xBar δ).toReal / 2, half_pos hpos, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
  have h_ev : ∀ᶠ p in 𝓝 pBar, meritFun A C Q p xBar < c₀ * (δ / 4) := by
    have hpos : 0 < c₀ * (δ / 4) := mul_pos hc₀_pos (by linarith)
    refine ((Metric.tendsto_nhds.mp hmerit_tendsto) (c₀ * (δ / 4)) hpos).mono fun p hp ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (meritFun_nonneg A C Q p xBar)] at hp
    exact hp
  rcases Metric.nhds_basis_closedBall.eventually_iff.mp h_ev with ⟨ζ₀, hζ₀_pos, hζ₀⟩
  have hstep1 : ∀ p ∈ Metric.closedBall pBar (min ζ₀ (δ / 2)),
      (solutionMap A C Q p ∩ Metric.closedBall xBar (δ / 4)).Nonempty := by
    intro p hp
    have hp_ζ₀ : p ∈ Metric.closedBall pBar ζ₀ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hp
    have hp_ball : p ∈ Metric.ball pBar δ := by
      rw [Metric.mem_ball]
      have h1 : dist p pBar ≤ δ / 2 := (Metric.mem_closedBall.mp hp).trans (min_le_right _ _)
      linarith
    rcases eq_or_lt_of_le (meritFun_nonneg A C Q p xBar) with h0 | hpos
    · exact ⟨xBar, (mem_solutionMap_iff_meritFun_eq_zero hdata).mpr h0.symm,
        Metric.mem_closedBall_self (by linarith)⟩
    · have hcont_φ : Continuous (fun z ↦ meritFun A C Q p z) :=
        ((Metric.continuous_infDist_pt (Q p)).comp (A p).continuous).add
          (Metric.continuous_infDist_pt (C p))
      obtain ⟨xHat, _, hle2, hstrict, _⟩ := exists_ekeland_two_param
        hcont_φ.lowerSemicontinuous (fun z ↦ meritFun_nonneg A C Q p z)
        hpos (show (0 : ℝ) < δ / 4 by linarith) (by rw [zero_add])
      have hxHat_ball : xHat ∈ Metric.ball xBar δ := by
        rw [Metric.mem_ball] at *; linarith
      rcases eq_or_lt_of_le (meritFun_nonneg A C Q p xHat) with hxHat_zero | hxHat_pos
      · exact ⟨xHat, (mem_solutionMap_iff_meritFun_eq_zero hdata).mpr hxHat_zero.symm,
          Metric.mem_closedBall.mpr hle2⟩
      · exfalso
        have hγ_pos : 0 < meritFun A C Q p xBar / (δ / 4) := div_pos hpos (by linarith)
        have hγ_lt : meritFun A C Q p xBar / (δ / 4) < c₀ :=
          (div_lt_iff₀ (by linarith)).mpr (hζ₀ hp_ζ₀)
        have hle_τ := ekeland_contradiction hdata hδ hp_ball hxHat_ball hxHat_pos hγ_pos hstrict
        have hlt_τ : ENNReal.ofReal (meritFun A C Q p xBar / (δ / 4)) <
            dualRegTau A C Q pBar xBar δ :=
          ((ENNReal.ofReal_lt_ofReal_iff hc₀_pos).mpr hγ_lt).trans hc₀_lt
        exact not_lt_of_ge hle_τ hlt_τ
  have hbound_c : ∀ c : ℝ, 0 < c → ENNReal.ofReal c < dualRegTau A C Q pBar xBar δ →
      ∀ p ∈ Metric.closedBall pBar (min ζ₀ (δ / 2)),
      ∀ x ∈ Metric.closedBall xBar (δ / 4),
        Metric.infDist x (solutionMap A C Q p) ≤ c⁻¹ * meritFun A C Q p x := by
    intro c hc hlt_c p hp x hx
    by_contra hnot
    push Not at hnot
    rcases hstep1 p hp with ⟨x_sol, hx_sol_mem, hx_sol_ball⟩
    have hsol_ne : (solutionMap A C Q p).Nonempty := ⟨x_sol, hx_sol_mem⟩
    have hr_pos : 0 < Metric.infDist x (solutionMap A C Q p) :=
      lt_of_le_of_lt (mul_nonneg (inv_nonneg.mpr hc.le) (meritFun_nonneg A C Q p x)) hnot
    have hx_not_sol : x ∉ solutionMap A C Q p :=
      ((isClosed_solutionMap hdata p).notMem_iff_infDist_pos hsol_ne).mpr hr_pos
    have hε_pos : 0 < meritFun A C Q p x := by
      rcases lt_or_eq_of_le (meritFun_nonneg A C Q p x) with hpos | h0
      · exact hpos
      · exact absurd ((mem_solutionMap_iff_meritFun_eq_zero hdata).mpr h0.symm) hx_not_sol
    have hr_le : Metric.infDist x (solutionMap A C Q p) ≤ δ / 2 := by
      calc Metric.infDist x (solutionMap A C Q p)
          ≤ dist x x_sol := Metric.infDist_le_dist_of_mem hx_sol_mem
        _ ≤ dist x xBar + dist xBar x_sol := dist_triangle _ _ _
        _ ≤ δ / 4 + δ / 4 := add_le_add (Metric.mem_closedBall.mp hx)
            (by rw [dist_comm]; exact Metric.mem_closedBall.mp hx_sol_ball)
        _ = δ / 2 := by ring
    let r' : ℝ := (c⁻¹ * meritFun A C Q p x + Metric.infDist x (solutionMap A C Q p)) / 2
    have hr'_pos : 0 < r' := by
      have : 0 < c⁻¹ * meritFun A C Q p x := mul_pos (inv_pos.mpr hc) hε_pos
      dsimp only [r']; linarith
    have hr'_lt : r' < Metric.infDist x (solutionMap A C Q p) := by
      dsimp only [r']; linarith
    have hcont_φ : Continuous (fun z ↦ meritFun A C Q p z) :=
      ((Metric.continuous_infDist_pt (Q p)).comp (A p).continuous).add
        (Metric.continuous_infDist_pt (C p))
    obtain ⟨xHat, _, hle2, hstrict, _⟩ := exists_ekeland_two_param
      hcont_φ.lowerSemicontinuous (fun z ↦ meritFun_nonneg A C Q p z)
      hε_pos hr'_pos (by rw [zero_add])
    have hxHat_not_sol : xHat ∉ solutionMap A C Q p := by
      intro hxHat_sol
      have h1 : Metric.infDist x (solutionMap A C Q p) ≤ dist x xHat :=
        Metric.infDist_le_dist_of_mem hxHat_sol
      rw [dist_comm] at h1
      linarith
    have hxHat_pos : 0 < meritFun A C Q p xHat := by
      rcases lt_or_eq_of_le (meritFun_nonneg A C Q p xHat) with hpos | h0
      · exact hpos
      · exact absurd ((mem_solutionMap_iff_meritFun_eq_zero hdata).mpr h0.symm) hxHat_not_sol
    have hp_ball : p ∈ Metric.ball pBar δ := by
      rw [Metric.mem_ball]
      have h1 : dist p pBar ≤ δ / 2 := (Metric.mem_closedBall.mp hp).trans (min_le_right _ _)
      linarith
    have hxHat_ball : xHat ∈ Metric.ball xBar δ := by
      rw [Metric.mem_ball]
      calc dist xHat xBar ≤ dist xHat x + dist x xBar := dist_triangle _ _ _
        _ ≤ r' + δ / 4 := add_le_add hle2 (Metric.mem_closedBall.mp hx)
        _ < δ / 2 + δ / 4 := by linarith
        _ < δ := by linarith
    have hγ_pos : 0 < meritFun A C Q p x / r' := div_pos hε_pos hr'_pos
    have hγ_lt_c : meritFun A C Q p x / r' < c := by
      rw [div_lt_iff₀ hr'_pos]
      have h1 : c⁻¹ * meritFun A C Q p x < r' := by dsimp only [r']; linarith
      have h2 := mul_lt_mul_of_pos_left h1 hc
      rwa [mul_inv_cancel_left₀ hc.ne'] at h2
    have hle_τ := ekeland_contradiction hdata hδ hp_ball hxHat_ball hxHat_pos hγ_pos hstrict
    have hlt_τ : ENNReal.ofReal (meritFun A C Q p x / r') <
        dualRegTau A C Q pBar xBar δ :=
      ((ENNReal.ofReal_lt_ofReal_iff hc).mpr hγ_lt_c).trans hlt_c
    exact not_lt_of_ge hle_τ hlt_τ
  have h_enn : ∀ p ∈ Metric.closedBall pBar (min ζ₀ (δ / 2)),
      ∀ x ∈ Metric.closedBall xBar (δ / 4),
        dualRegTau A C Q pBar xBar δ * Metric.infEDist x (solutionMap A C Q p) ≤
          ENNReal.ofReal (meritFun A C Q p x) := by
    intro p hp x hx
    rcases hstep1 p hp with ⟨x_sol, hx_sol_mem, _⟩
    have hsol_ne : (solutionMap A C Q p).Nonempty := ⟨x_sol, hx_sol_mem⟩
    have hinf_ne_top : Metric.infEDist x (solutionMap A C Q p) ≠ ⊤ :=
      Metric.infEDist_ne_top hsol_ne
    have hdist_eq : ENNReal.ofReal (Metric.infDist x (solutionMap A C Q p)) =
        Metric.infEDist x (solutionMap A C Q p) :=
      ENNReal.ofReal_toReal hinf_ne_top
    rw [← hdist_eq]
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := solutionMap A C Q p)) with
      hd_zero | hd_pos
    · rw [← hd_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · refine ENNReal.le_of_forall_pos_le_add fun ε _ _ ↦ ?_
      have htarget : ∀ c : ℝ, 0 < c → ENNReal.ofReal c < dualRegTau A C Q pBar xBar δ →
          ENNReal.ofReal c * ENNReal.ofReal (Metric.infDist x (solutionMap A C Q p)) ≤
            ENNReal.ofReal (meritFun A C Q p x) := by
        intro c hc hlt_c
        rw [← ENNReal.ofReal_mul hc.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hb := hbound_c c hc hlt_c p hp x hx
        have hmul := mul_le_mul_of_nonneg_left hb hc.le
        rwa [mul_inv_cancel_left₀ hc.ne'] at hmul
      rcases eq_top_or_lt_top (dualRegTau A C Q pBar xBar δ) with htop | hlt
      · exfalso
        have hbig : ∀ c : ℝ, 0 < c → c * Metric.infDist x (solutionMap A C Q p) ≤
            meritFun A C Q p x := by
          intro c hc
          have h1 := htarget c hc (htop ▸ ENNReal.ofReal_lt_top)
          rw [← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_le_ofReal_iff
            (meritFun_nonneg A C Q p x)] at h1
          exact h1
        have hc_big : 0 < (meritFun A C Q p x + 1) / Metric.infDist x (solutionMap A C Q p) :=
          div_pos (by linarith [meritFun_nonneg A C Q p x]) hd_pos
        have h2 := hbig _ hc_big
        rw [div_mul_cancel₀ _ hd_pos.ne'] at h2
        linarith
      · have hτ_real_pos : 0 < (dualRegTau A C Q pBar xBar δ).toReal :=
          ENNReal.toReal_pos hτ.ne' hlt.ne
        have hseq : ∀ n : ℕ, ENNReal.ofReal
            ((dualRegTau A C Q pBar xBar δ).toReal * ((n + 1 : ℝ) / (n + 2 : ℝ))) *
              ENNReal.ofReal (Metric.infDist x (solutionMap A C Q p)) ≤
            ENNReal.ofReal (meritFun A C Q p x) := by
          intro n
          have hn1 : (0 : ℝ) < n + 1 := by positivity
          have hn2 : (0 : ℝ) < n + 2 := by positivity
          have hfrac_pos : 0 < (n + 1 : ℝ) / (n + 2 : ℝ) := div_pos hn1 hn2
          have hfrac_lt : (n + 1 : ℝ) / (n + 2 : ℝ) < 1 := by
            rw [div_lt_one hn2]; linarith
          refine htarget _ (mul_pos hτ_real_pos hfrac_pos) ?_
          conv_rhs => rw [← ENNReal.ofReal_toReal hlt.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hτ_real_pos).mpr
            (mul_lt_of_lt_one_right hτ_real_pos hfrac_lt)
        have htendsto : Tendsto (fun n : ℕ ↦
            ENNReal.ofReal ((dualRegTau A C Q pBar xBar δ).toReal *
              ((n + 1 : ℝ) / (n + 2 : ℝ))) *
              ENNReal.ofReal (Metric.infDist x (solutionMap A C Q p))) atTop
            (𝓝 (dualRegTau A C Q pBar xBar δ *
              ENNReal.ofReal (Metric.infDist x (solutionMap A C Q p)))) := by
          have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 1) := by
            have hsub : ∀ n : ℕ, (n + 1 : ℝ) / (n + 2 : ℝ) =
                1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
              intro n
              push_cast
              field_simp
              ring
            simp_rw [hsub]
            have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) + 1))
                atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub
                (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
            simpa only [sub_zero] using ht0
          have h2 : Tendsto (fun n : ℕ ↦
              ENNReal.ofReal ((dualRegTau A C Q pBar xBar δ).toReal *
                ((n + 1 : ℝ) / (n + 2 : ℝ)))) atTop
              (𝓝 (dualRegTau A C Q pBar xBar δ)) := by
            have hmul : Tendsto (fun n : ℕ ↦
                (dualRegTau A C Q pBar xBar δ).toReal * ((n + 1 : ℝ) / (n + 2 : ℝ)))
                atTop (𝓝 ((dualRegTau A C Q pBar xBar δ).toReal * 1)) :=
              tendsto_const_nhds.mul h1
            have h3 := (ENNReal.continuous_ofReal.tendsto
              ((dualRegTau A C Q pBar xBar δ).toReal * 1)).comp hmul
            simpa only [Function.comp_def, mul_one, ENNReal.ofReal_toReal hlt.ne] using h3
          exact ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
        exact (le_of_tendsto' htendsto hseq).trans le_self_add
  refine ⟨δ / 4, by linarith, by linarith, min ζ₀ (δ / 2), lt_min hζ₀_pos (by linarith),
    hstep1, h_enn, ?_⟩
  intro hlt p hp x hx
  have hτ_real_pos : 0 < (dualRegTau A C Q pBar xBar δ).toReal :=
    ENNReal.toReal_pos hτ.ne' hlt.ne
  rcases hstep1 p hp with ⟨x_sol, hx_sol_mem, _⟩
  have hinf_ne_top : Metric.infEDist x (solutionMap A C Q p) ≠ ⊤ :=
    Metric.infEDist_ne_top ⟨x_sol, hx_sol_mem⟩
  have hdist_eq : ENNReal.ofReal (Metric.infDist x (solutionMap A C Q p)) =
      Metric.infEDist x (solutionMap A C Q p) :=
    ENNReal.ofReal_toReal hinf_ne_top
  have h1 := h_enn p hp x hx
  rw [← ENNReal.ofReal_toReal hlt.ne, ← hdist_eq, ← ENNReal.ofReal_mul hτ_real_pos.le,
    ENNReal.ofReal_le_ofReal_iff (meritFun_nonneg A C Q p x)] at h1
  rw [inv_mul_eq_div, le_div_iff₀' hτ_real_pos]
  exact h1

private theorem dualRegTau_anti_radius {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : P → (X →L[ℝ] Y)) (C : P → Set X) (Q : P → Set Y)
    (pBar : P) (xBar : X) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    dualRegTau A C Q pBar xBar δ₂ ≤ dualRegTau A C Q pBar xBar δ₁ := by
  refine min_le_min (sInf_le_sInf ?_) (sInf_le_sInf ?_)
  · rintro q ⟨p, x, yStar, xStarC, h1, hp, hx, h2, h3, h4, h5, rfl⟩
    exact ⟨p, x, yStar, xStarC, h1, Metric.ball_subset_ball hδ hp,
      Metric.ball_subset_ball hδ hx, h2, h3, h4, h5, rfl⟩
  · rintro q ⟨p, x, yStar, xStarC, h1, h2, hp, hx, h3, h4, h5, h6, rfl⟩
    exact ⟨p, x, yStar, xStarC, h1, h2, Metric.ball_subset_ball hδ hp,
      Metric.ball_subset_ball hδ hx, h3, h4, h5, h6, rfl⟩

/-- Local solvability and lower semicontinuity of `solutionMap A C Q` at `(pBar, xBar)` under
the Dual Regularity Condition (`DRC`). -/
theorem localSolvability_and_lsc_of_drc {P X Y : Type*}
    [NormedAddCommGroup P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : P → (X →L[ℝ] Y)} {C : P → Set X} {Q : P → Set Y}
    (hdata : IsSplitFeasibleData C Q)
    {pBar : P} {xBar : X} (hgraph : (pBar, xBar) ∈ SetValuedMap.graph (solutionMap A C Q))
    (hC_lsc : IsLowerSemicontinuousAtPt C pBar xBar)
    (hQ_lsc : IsLowerSemicontinuousAtPt Q pBar (A pBar xBar))
    (hA_cont : ContinuousAt (fun p ↦ A p xBar) pBar)
    (hdrc : SatisfiesDRC A C Q pBar xBar) :
    pBar ∈ interior (SetValuedMap.dom (solutionMap A C Q)) ∧
      IsLowerSemicontinuousAtPt (solutionMap A C Q) pBar xBar := by
  rcases hdrc with ⟨δ, hδ, hτ⟩
  obtain ⟨η, _hη, _hη_le, ζ, hζ, hsol, _, _⟩ :=
    errorBound_solutionMap hdata hgraph hC_lsc hQ_lsc hA_cont hδ hτ
  refine ⟨?_, ⟨hgraph, fun V hV ↦ ?_⟩⟩
  · rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds pBar hζ) fun p hp ↦ ?_
    rcases hsol p hp with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rcases Metric.nhds_basis_closedBall.mem_iff.mp hV with ⟨ε, hε, hεV⟩
    have hδ' : 0 < min δ ε := lt_min hδ hε
    have hτ' : 0 < dualRegTau A C Q pBar xBar (min δ ε) :=
      lt_of_lt_of_le hτ (dualRegTau_anti_radius A C Q pBar xBar (min_le_left δ ε))
    obtain ⟨η', _hη', hη'_le, ζ', hζ', hsol', _, _⟩ :=
      errorBound_solutionMap hdata hgraph hC_lsc hQ_lsc hA_cont hδ' hτ'
    refine Filter.Eventually.mono (Metric.closedBall_mem_nhds pBar hζ') fun p hp ↦ ?_
    rcases hsol' p hp with ⟨x, hxS, hxη'⟩
    refine ⟨x, hxS, hεV ?_⟩
    exact Metric.closedBall_subset_closedBall (hη'_le.trans (min_le_right δ ε)) hxη'

/-! ### 5. Examples of Parameterized Split Feasibility Problems -/

/-- Planar rotation operator `O_p ∈ SO(2)` on `EuclideanSpace ℝ (Fin 2)` by angle `p : ℝ`. -/
@[expose] noncomputable def rot2D (p : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![Real.cos p * x 0 - Real.sin p * x 1,
        Real.sin p * x 0 + Real.cos p * x 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

@[simp, grind =]
theorem rot2D_apply (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D p x = WithLp.toLp 2 ![Real.cos p * x 0 - Real.sin p * x 1,
      Real.sin p * x 0 + Real.cos p * x 1] := rfl

theorem rot2D_comp (p q : ℝ) :
    (rot2D p).comp (rot2D q) = rot2D (p + q) := by
  ext x i
  fin_cases i
  · simp [Real.cos_add, Real.sin_add]; ring
  · simp [Real.cos_add, Real.sin_add]; ring

theorem rot2D_zero :
    rot2D 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i
  fin_cases i <;> simp

theorem norm_rot2D (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rot2D p x‖ = ‖x‖ := by
  have hsq : ‖rot2D p x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rot2D_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hsc := Real.sin_sq_add_cos_sq p
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hsc
  nlinarith [norm_nonneg (rot2D p x), norm_nonneg x]

theorem isometry_rot2D (p : ℝ) : Isometry (rot2D p) := by
  rw [AddMonoidHomClass.isometry_iff_norm]
  exact norm_rot2D p

/-- Example (rotation feasibility, subcase 1): when `C(p) = sphere 0 |p|` and
`Q(p) = sphere 0 (|p| + 1)`, the solution map is constantly empty. -/
theorem solutionMap_rot2D_spheres_eq_empty (p : ℝ) :
    solutionMap rot2D (fun r ↦ Metric.sphere 0 |r|) (fun r ↦ Metric.sphere 0 (|r| + 1)) p = ∅ := by
  ext x
  simp only [mem_solutionMap_iff, mem_sphere_zero_iff_norm, norm_rot2D, mem_empty_iff_false,
    iff_false, not_and]
  intro h1 h2
  linarith

/-- Example (rotation feasibility, subcase 2): when `C(p) = [0, +∞) × {0}` and
`Q(p) = sphere 0 |p|`, `S(p) = {(|p|, 0)}` for every `p : ℝ`. -/
theorem solutionMap_rot2D_ray_sphere (p : ℝ) :
    solutionMap rot2D
      (fun _ ↦ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0})
      (fun r ↦ Metric.sphere 0 |r|) p =
      {WithLp.toLp 2 ![|p|, 0]} := by
  ext x
  simp only [mem_solutionMap_iff, mem_ofPred_eq, mem_sphere_zero_iff_norm, norm_rot2D,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hnorm⟩
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1]
    have hx0_abs : x 0 = |p| := by
      have habs : |x 0| = |p| := by
        rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq (norm_nonneg x), hnorm]
      rwa [abs_of_nonneg hx0] at habs
    ext i
    fin_cases i
    · simp [hx0_abs]
    · simp [hx1]
  · rintro rfl
    refine ⟨⟨by simp, by simp⟩, ?_⟩
    have hsq : ‖(WithLp.toLp 2 ![|p|, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |p| ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![|p|, 0] : EuclideanSpace ℝ (Fin 2)), abs_nonneg p]

/-- Example (rotation feasibility, subcase 3): when `C(p) = [0, +∞) × {0}` and
`Q(p) = (p • closedBall 0 1) ∩ ℝ²_+`, `S(p) = [0, |p|] × {0}` if `p ∈ ⋃ k : ℤ, [2kπ, 2kπ + π/2]`
and `S(p) = {(0, 0)}` otherwise. -/
theorem solutionMap_rot2D_ray_quarterBall (p : ℝ) :
    solutionMap rot2D
      (fun _ ↦ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0})
      (fun r ↦ (r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩
        {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1}) p =
      @ite _ (∃ k : ℤ, (2 * k : ℝ) * Real.pi ≤ p ∧ p ≤ (2 * k : ℝ) * Real.pi + Real.pi / 2)
        (Classical.propDecidable _)
        {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ |p|}
        {0} := by
  have hsmul_ball : (p • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) |p| := by
    ext y
    simp only [mem_smul_set, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg p) hz
    · intro hy
      rcases eq_or_ne p 0 with rfl | hp
      · simp only [abs_zero, norm_le_zero_iff] at hy
        exact ⟨0, by simp, by simp [hy]⟩
      · refine ⟨p⁻¹ • y, ?_, smul_inv_smul₀ hp y⟩
        rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr hp)]
        linarith
  have hquad_iff : (0 ≤ Real.cos p ∧ 0 ≤ Real.sin p) ↔
      ∃ k : ℤ, (2 * k : ℝ) * Real.pi ≤ p ∧ p ≤ (2 * k : ℝ) * Real.pi + Real.pi / 2 := by
    constructor
    · rintro ⟨hcos, hsin⟩
      let k : ℤ := ⌊p / (2 * Real.pi)⌋
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      have hk_le : (2 * k : ℝ) * Real.pi ≤ p := by
        have := Int.floor_le (p / (2 * Real.pi))
        rw [le_div_iff₀ h2pi] at this
        linarith
      have hlt_k1 : p < (2 * (k + 1 : ℤ) : ℝ) * Real.pi := by
        have := Int.lt_floor_add_one (p / (2 * Real.pi))
        rw [div_lt_iff₀ h2pi] at this
        push_cast; linarith
      refine ⟨k, hk_le, ?_⟩
      by_contra hgt
      push Not at hgt
      let θ : ℝ := p - (2 * k : ℝ) * Real.pi
      have hθ_lo : Real.pi / 2 < θ := by dsimp only [θ]; linarith
      have hθ_hi : θ < 2 * Real.pi := by
        dsimp only [θ]; push_cast at hlt_k1; linarith
      have hcos_θ : Real.cos θ = Real.cos p := by
        have hp_eq : p = θ + (k : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
        rw [hp_eq, Real.cos_add_int_mul_two_pi]
      have hsin_θ : Real.sin θ = Real.sin p := by
        have hp_eq : p = θ + (k : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
        rw [hp_eq, Real.sin_add_int_mul_two_pi]
      rw [← hcos_θ] at hcos
      rw [← hsin_θ] at hsin
      rcases lt_or_ge θ Real.pi with hlt_pi | hge_pi
      · have : Real.cos θ < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hθ_lo (by linarith [Real.pi_pos])
        linarith
      · rcases eq_or_lt_of_le hge_pi with h_eq | hgt_pi
        · rw [← h_eq, Real.cos_pi] at hcos; linarith
        · have hsin_neg : Real.sin θ < 0 := by
            have hθ_eq : θ = (θ - Real.pi) + Real.pi := by ring
            have hφ_pos : 0 < θ - Real.pi := sub_pos.mpr hgt_pi
            have hφ_lt : θ - Real.pi < Real.pi := by linarith
            rw [hθ_eq, Real.sin_add_pi]
            linarith [Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt]
          linarith
    · rintro ⟨k, hlo, hhi⟩
      let θ : ℝ := p - (2 * k : ℝ) * Real.pi
      have hθ_lo : 0 ≤ θ := by dsimp only [θ]; linarith
      have hθ_hi : θ ≤ Real.pi / 2 := by dsimp only [θ]; linarith
      have hcos_θ : Real.cos θ = Real.cos p := by
        have hp_eq : p = θ + (k : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
        rw [hp_eq, Real.cos_add_int_mul_two_pi]
      have hsin_θ : Real.sin θ = Real.sin p := by
        have hp_eq : p = θ + (k : ℤ) * (2 * Real.pi) := by dsimp only [θ]; ring
        rw [hp_eq, Real.sin_add_int_mul_two_pi]
      rw [← hcos_θ, ← hsin_θ]
      exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_hi⟩,
        Real.sin_nonneg_of_mem_Icc ⟨hθ_lo, by linarith [Real.pi_pos]⟩⟩
  split_ifs with hcond
  · have ⟨hcos, hsin⟩ := hquad_iff.mpr hcond
    ext x
    rw [mem_solutionMap_iff, hsmul_ball, mem_inter_iff, mem_closedBall_zero_iff, norm_rot2D]
    simp only [mem_ofPred_eq, rot2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hnorm, _, _⟩
      have hx0_le : x 0 ≤ |p| := by
        have hsq : ‖x‖ ^ 2 = x 0 ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1]
        have habs : |x 0| ≤ |p| := by
          rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq (norm_nonneg x)]
          exact hnorm
        rwa [abs_of_nonneg hx0] at habs
      exact ⟨hx1, hx0, hx0_le⟩
    · rintro ⟨hx1, hx0, hx0_le⟩
      have hnorm : ‖x‖ ≤ |p| := by
        have hsq : ‖x‖ ^ 2 = x 0 ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1]
        nlinarith [norm_nonneg x, abs_nonneg p]
      refine ⟨⟨hx0, hx1⟩, hnorm, ?_, ?_⟩
      · rw [hx1]; nlinarith
      · rw [hx1]; nlinarith
  · have hnot_quad : ¬ (0 ≤ Real.cos p ∧ 0 ≤ Real.sin p) := fun h ↦ hcond (hquad_iff.mp h)
    ext x
    rw [mem_solutionMap_iff, hsmul_ball, mem_inter_iff, mem_closedBall_zero_iff, norm_rot2D]
    simp only [mem_ofPred_eq, rot2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, _, h1, h2⟩
      rw [hx1, mul_zero, sub_zero] at h1
      rw [hx1, mul_zero, add_zero] at h2
      have hx0_zero : x 0 = 0 := by
        by_contra hx0_ne
        have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm hx0_ne)
        exact hnot_quad ⟨nonneg_of_mul_nonneg_left h1 hx0_pos,
          nonneg_of_mul_nonneg_left h2 hx0_pos⟩
      ext i
      fin_cases i <;> simp [hx0_zero, hx1]
    · rintro rfl
      simp

/-- Differential operator `A_P(x)(t) = x'(t) - P(t) x(t)` for a perturbed linear ODE system. -/
@[expose] noncomputable def odeSplitOp {n : ℕ} (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  deriv x t - (P t).mulVec (x t)

theorem odeSplitOp_def {n : ℕ} (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ) :
    odeSplitOp P x t = deriv x t - (P t).mulVec (x t) := rfl

@[simp, grind =]
theorem odeSplitOp_apply {n : ℕ} (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ) :
    odeSplitOp P x t = deriv x t - (P t).mulVec (x t) := rfl

/-- Solution set of the nonnegative perturbed linear ODE split feasibility problem on `[0, T]`:
`x ∈ C^1` with `x(t) ≥ 0` on `[0, T]` and `x'(t) - P(t) x(t) = b(t)`. -/
@[expose] def odeSolutionSet {n : ℕ} (T : ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) : Set (ℝ → Fin n → ℝ) :=
  {x | ContDiff ℝ 1 x ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, 0 ≤ x t i) ∧ odeSplitOp P x = b}

theorem odeSolutionSet_def {n : ℕ} (T : ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ → Fin n → ℝ) :
    odeSolutionSet T P b =
      {x : ℝ → Fin n → ℝ |
        ContDiff ℝ 1 x ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, 0 ≤ x t i) ∧ odeSplitOp P x = b} := rfl

@[simp, grind =]
theorem mem_odeSolutionSet_iff {n : ℕ} {T : ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → Fin n → ℝ} {x : ℝ → Fin n → ℝ} :
    x ∈ odeSolutionSet T P b ↔
      ContDiff ℝ 1 x ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, 0 ≤ x t i) ∧
        ∀ t, deriv x t = (P t).mulVec (x t) + b t := by
  simp only [odeSolutionSet_def, mem_ofPred_eq, funext_iff, odeSplitOp_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun t i ↦ by rw [Pi.sub_apply, Pi.add_apply, sub_eq_iff_eq_add, add_comm]

theorem zero_mem_odeSolutionSet_zero {n : ℕ} (T : ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (0 : ℝ → Fin n → ℝ) ∈ odeSolutionSet T P 0 := by
  rw [mem_odeSolutionSet_iff]
  refine ⟨contDiff_const, fun _ _ _ ↦ le_rfl, fun t ↦ ?_⟩
  simp

end

end Papers.arxiv_2608_28319
