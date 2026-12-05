module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20121.FunctionalProgram
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Ultrafilter
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Strong Duality for the Functional Program

This module formalizes (in Lean with standard axioms) strong duality
for the infinite-dimensional measure and functional programs of
`sn-article.tex`:
- the compactly supported `C^1` predual submodule `C1CompactSubmodule`, the predual Banach space
  `DualPredual`, the weak-star primal operator `primalEmbed`, and weak-star closedness and
  convexity of the primal image set (`isClosed_primalImageSet`, `isClosed_primalImageCone`) via
  Prokhorov compactness along ultrafilters;
- strong duality via geometric Hahn–Banach separation, proved both
  unconditionally in `EReal` (`measureProgramOptEReal_eq_functionalProgramOptEReal`, including
  unboundedness below of the dual when the primal is infeasible) and in `ℝ` under primal
  feasibility (`measureProgramOpt_eq_functionalProgramOpt`).

## Main declarations

- `Papers.arxiv_2608_20121.C1CompactSubmodule`, `Papers.arxiv_2608_20121.DualPredual`,
  `Papers.arxiv_2608_20121.primalEmbed`, `Papers.arxiv_2608_20121.primalImageSet`,
  `Papers.arxiv_2608_20121.isClosed_primalImageSet`: weak-star closedness of the primal image.
- `Papers.arxiv_2608_20121.measureProgramOptEReal_eq_functionalProgramOptEReal`,
  `Papers.arxiv_2608_20121.measureProgramOpt_eq_functionalProgramOpt`: zero duality gap
  (strong duality).

## Source correspondence

- `sn-article.tex`: `\label{theorem:functional}`,
  `\label{sec:appendix_A}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 3. Predual Space and Primal Embedding -/

/-- Ambient Banach space of bounded continuous functions paired with bounded continuous Fréchet
derivative fields on `ℝ × StateSpace n`. -/
abbrev Z_amb (n : ℕ) :=
  ((ℝ × StateSpace n) →ᵇ ℝ) × ((ℝ × StateSpace n) →ᵇ ((ℝ × StateSpace n) →L[ℝ] ℝ))

/-- Submodule of globally `C^1` functions whose value and Fréchet derivative are bounded and whose
topological support lies in `Metric.closedBall 0 R`. -/
def C1CompactSubmodule (n : ℕ) (R : ℝ) : Submodule ℝ (Z_amb n) where
  carrier := {p : Z_amb n | ContDiff ℝ 1 (p.1 : ℝ × StateSpace n → ℝ) ∧
    tsupport (p.1 : ℝ × StateSpace n → ℝ) ⊆ Metric.closedBall 0 R ∧
    ∀ z, p.2 z = fderiv ℝ (p.1 : ℝ × StateSpace n → ℝ) z}
  zero_mem' := ⟨contDiff_const, by simp, fun z ↦ by simp⟩
  add_mem' {p q} hp hq := by
    have hcoe : (⇑(p.1 + q.1) : ℝ × StateSpace n → ℝ) = ⇑p.1 + ⇑q.1 := by ext z; simp
    refine ⟨hp.1.add hq.1, ?_, fun z ↦ ?_⟩
    · change tsupport (⇑(p.1 + q.1)) ⊆ Metric.closedBall 0 R
      rw [hcoe]; exact (tsupport_add _ _).trans (union_subset hp.2.1 hq.2.1)
    · change p.2 z + q.2 z = fderiv ℝ (⇑(p.1 + q.1)) z
      rw [hcoe, fderiv_add (hp.1.differentiable one_ne_zero z) (hq.1.differentiable one_ne_zero z),
        hp.2.2 z, hq.2.2 z]
  smul_mem' c {p} hp := by
    have hcoe : (⇑(c • p.1) : ℝ × StateSpace n → ℝ) = (fun _ : ℝ × StateSpace n ↦ c) • ⇑p.1 := by
      ext z; simp
    refine ⟨hp.1.const_smul c, ?_, fun z ↦ ?_⟩
    · change tsupport (⇑(c • p.1)) ⊆ Metric.closedBall 0 R
      rw [hcoe]; exact (tsupport_smul_subset_right (fun _ ↦ c) ⇑p.1).trans hp.2.1
    · change c • p.2 z = fderiv ℝ (⇑(c • p.1)) z
      rw [show (⇑(c • p.1) : ℝ × StateSpace n → ℝ) = c • ⇑p.1 from by ext y; simp,
        fderiv_const_smul (hp.1.differentiable one_ne_zero z) c, hp.2.2 z]

/-- Defining membership characterization for `C1CompactSubmodule`. -/
@[simp, grind =] theorem mem_C1CompactSubmodule_iff {n : ℕ} {R : ℝ} {p : Z_amb n} :
    p ∈ C1CompactSubmodule n R ↔ ContDiff ℝ 1 (p.1 : ℝ × StateSpace n → ℝ) ∧
      tsupport (p.1 : ℝ × StateSpace n → ℝ) ⊆ Metric.closedBall 0 R ∧
      ∀ z, p.2 z = fderiv ℝ (p.1 : ℝ × StateSpace n → ℝ) z := Iff.rfl

/-- Cut off a globally `C^1` function by a smooth compactly supported cutoff whose support lies in
`Metric.closedBall 0 R` to obtain a jet pair in `C1CompactSubmodule n R`. -/
def cutoffMemC1Compact {n : ℕ} {R : ℝ} {χ : ℝ × StateSpace n → ℝ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_ts : tsupport χ ⊆ Metric.closedBall 0 R)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiff ℝ 1 v) : C1CompactSubmodule n R :=
  let vtilde : ℝ × StateSpace n → ℝ := fun z ↦ χ z * v z
  have hv_cd : ContDiff ℝ 1 vtilde := (hχ_cd.of_le (by simp)).mul hv
  have hv_cpt : HasCompactSupport vtilde := hχ_cpt.mul_right
  have hfd_cont : Continuous (fderiv ℝ vtilde) := hv_cd.continuous_fderiv one_ne_zero
  let b1 := hv_cpt.exists_bound_of_continuous hv_cd.continuous
  let b2 := (hv_cpt.fderiv ℝ).exists_bound_of_continuous hfd_cont
  ⟨(BoundedContinuousFunction.ofNormedAddCommGroup vtilde hv_cd.continuous b1.choose b1.choose_spec,
      BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ vtilde) hfd_cont
        b2.choose b2.choose_spec),
    hv_cd, (tsupport_mul_subset_left (f := χ) (g := v)).trans hχ_ts, fun _ ↦ rfl⟩

/-- Evaluation formula for `cutoffMemC1Compact`. -/
@[simp]
theorem cutoffMemC1Compact_apply {n : ℕ} {R : ℝ} {χ : ℝ × StateSpace n → ℝ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_ts : tsupport χ ⊆ Metric.closedBall 0 R)
    {v : ℝ × StateSpace n → ℝ} (hv : ContDiff ℝ 1 v) (z : ℝ × StateSpace n) :
    ((cutoffMemC1Compact hχ_cd hχ_cpt hχ_ts hv : Z_amb n).1 : ℝ × StateSpace n → ℝ) z =
      χ z * v z := rfl

/-- The normed predual Banach space `C¹_c × ℝ × ℝ^A × C_b(ℝ^n)` whose weak dual hosts the
infinite-dimensional primal linear program. -/
@[ext]
structure DualPredual (n : ℕ) (A : Finset (Fin n →₀ ℕ)) (R : ℝ) where
  /-- Function and Fréchet-derivative bounded continuous pair. -/
  jet : Z_amb n
  /-- Compact-support `C^1` and derivative consistency membership. -/
  mem : jet ∈ C1CompactSubmodule n R
  /-- Lagrange multiplier for probability mass normalization. -/
  ν : ℝ
  /-- Lagrange multipliers for initial moment constraints. -/
  γ : A → ℝ
  /-- Continuous bounded test function for the domination constraint. -/
  g : StateSpace n →ᵇ ℝ

namespace DualPredual

variable {n : ℕ} {A : Finset (Fin n →₀ ℕ)} {R : ℝ}

/-- The underlying `ℝ × StateSpace n → ℝ` test function of a `DualPredual` element. -/
def val (e : DualPredual n A R) : ℝ × StateSpace n → ℝ := e.jet.1

/-- Construct a `DualPredual` element from a `C1CompactSubmodule` element. -/
def ofC1 (p : C1CompactSubmodule n R) (ν : ℝ) (γ : A → ℝ) (g : StateSpace n →ᵇ ℝ) :
    DualPredual n A R := ⟨p.1, p.2, ν, γ, g⟩

/-- Underlying raw product embedding of `DualPredual`. -/
def raw (x : DualPredual n A R) : Z_amb n × ℝ × (A → ℝ) × (StateSpace n →ᵇ ℝ) :=
  (x.jet, x.ν, x.γ, x.g)

theorem raw_inj : Function.Injective (raw (n := n) (A := A) (R := R)) := by
  intro x y h; rcases x with ⟨_, _, _, _, _⟩; rcases y with ⟨_, _, _, _, _⟩
  simp only [raw, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

instance : Zero (DualPredual n A R) := ⟨⟨0, (C1CompactSubmodule n R).zero_mem, 0, 0, 0⟩⟩
instance : Add (DualPredual n A R) := ⟨fun x y ↦
  ⟨x.jet + y.jet, (C1CompactSubmodule n R).add_mem x.mem y.mem, x.ν + y.ν, x.γ + y.γ, x.g + y.g⟩⟩
instance : Neg (DualPredual n A R) := ⟨fun x ↦ ⟨-x.jet, by
  have h : -x.jet = (-1 : ℝ) • x.jet := by ext <;> simp
  rw [h]; exact (C1CompactSubmodule n R).smul_mem (-1 : ℝ) x.mem, -x.ν, -x.γ, -x.g⟩⟩
instance : Sub (DualPredual n A R) := ⟨fun x y ↦ ⟨x.jet - y.jet, by
  have h : x.jet - y.jet = x.jet + (-1 : ℝ) • y.jet := by ext <;> simp [sub_eq_add_neg]
  rw [h]; exact (C1CompactSubmodule n R).add_mem x.mem
    ((C1CompactSubmodule n R).smul_mem (-1 : ℝ) y.mem), x.ν - y.ν, x.γ - y.γ, x.g - y.g⟩⟩
instance : SMul ℕ (DualPredual n A R) := ⟨fun k x ↦ ⟨k • x.jet, by
  have h : k • x.jet = (k : ℝ) • x.jet := by ext <;> simp
  rw [h]; exact (C1CompactSubmodule n R).smul_mem (k : ℝ) x.mem, k • x.ν, k • x.γ, k • x.g⟩⟩
instance : SMul ℤ (DualPredual n A R) := ⟨fun k x ↦ ⟨k • x.jet, by
  have h : k • x.jet = (k : ℝ) • x.jet := by ext <;> simp
  rw [h]; exact (C1CompactSubmodule n R).smul_mem (k : ℝ) x.mem, k • x.ν, k • x.γ, k • x.g⟩⟩
instance : SMul ℝ (DualPredual n A R) := ⟨fun c x ↦
  ⟨c • x.jet, (C1CompactSubmodule n R).smul_mem c x.mem, c • x.ν, c • x.γ, c • x.g⟩⟩

instance : AddCommGroup (DualPredual n A R) := raw_inj.addCommGroup raw rfl (fun _ _ ↦ rfl)
  (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (DualPredual n A R) where
  smul := (· • ·)
  one_smul x := raw_inj (one_smul ℝ (raw x))
  mul_smul a b x := raw_inj (mul_smul a b (raw x))
  smul_zero a := by
    refine DualPredual.ext ?_ (smul_zero a) (smul_zero a) (smul_zero a)
    refine Prod.ext (smul_zero a)
      (BoundedContinuousFunction.ext fun z ↦ ContinuousLinearMap.ext fun v ↦ ?_)
    change a * (0 : (ℝ × StateSpace n) →L[ℝ] ℝ) v = (0 : (ℝ × StateSpace n) →L[ℝ] ℝ) v
    simp
  smul_add a x y := by
    refine DualPredual.ext ?_ (mul_add a x.ν y.ν) (smul_add a x.γ y.γ) (smul_add a x.g y.g)
    refine Prod.ext (smul_add a x.jet.1 y.jet.1)
      (BoundedContinuousFunction.ext fun z ↦ ContinuousLinearMap.ext fun v ↦ ?_)
    change a * (x.jet.2 z v + y.jet.2 z v) = a * x.jet.2 z v + a * y.jet.2 z v
    exact mul_add a _ _
  add_smul a b x := by
    refine DualPredual.ext ?_ (add_mul a b x.ν) (add_smul a b x.γ) (add_smul a b x.g)
    refine Prod.ext (add_smul a b x.jet.1)
      (BoundedContinuousFunction.ext fun z ↦ ContinuousLinearMap.ext fun v ↦ ?_)
    change (a + b) * x.jet.2 z v = a * x.jet.2 z v + b * x.jet.2 z v
    exact add_mul a b _
  zero_smul x := by
    refine DualPredual.ext ?_ (zero_mul x.ν) (zero_smul ℝ x.γ) (zero_smul ℝ x.g)
    refine Prod.ext (zero_smul ℝ x.jet.1)
      (BoundedContinuousFunction.ext fun z ↦ ContinuousLinearMap.ext fun v ↦ ?_)
    change (0 : ℝ) * x.jet.2 z v = (0 : (ℝ × StateSpace n) →L[ℝ] ℝ) v
    simp

/-- Linear embedding into the raw product Banach space. -/
def toRaw : DualPredual n A R →ₗ[ℝ] (Z_amb n × ℝ × (A → ℝ) × (StateSpace n →ᵇ ℝ)) where
  toFun := raw; map_add' _ _ := rfl; map_smul' _ _ := rfl

instance : NormedAddCommGroup (DualPredual n A R) :=
  NormedAddCommGroup.induced (DualPredual n A R) _ toRaw (fun _ _ h ↦ raw_inj h)

theorem norm_eq (x : DualPredual n A R) : ‖x‖ = ‖raw x‖ := rfl

instance : NormedSpace ℝ (DualPredual n A R) where
  toModule := inferInstance
  norm_smul_le c x := by rw [norm_eq, norm_eq]; exact norm_smul_le c (raw x)

instance : IsTopologicalAddGroup (DualPredual n A R) :=
  @SeminormedAddCommGroup.toIsTopologicalAddGroup (DualPredual n A R) _

theorem norm_jet_le (x : DualPredual n A R) : ‖x.jet‖ ≤ ‖x‖ := le_max_left _ _
theorem norm_ν_le (x : DualPredual n A R) : ‖x.ν‖ ≤ ‖x‖ :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem norm_γ_le (x : DualPredual n A R) : ‖x.γ‖ ≤ ‖x‖ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem norm_g_le (x : DualPredual n A R) : ‖x.g‖ ≤ ‖x‖ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

@[simp] lemma add_ν (x y : DualPredual n A R) : (x + y).ν = x.ν + y.ν := rfl
@[simp] lemma add_γ (x y : DualPredual n A R) : (x + y).γ = x.γ + y.γ := rfl
@[simp] lemma smul_ν (c : ℝ) (x : DualPredual n A R) : (c • x).ν = c * x.ν := rfl
@[simp] lemma smul_γ (c : ℝ) (x : DualPredual n A R) : (c • x).γ = c • x.γ := rfl

end DualPredual

/-- Cone membership predicate for `(μ₀, μ, μ_T, μ_a, μ_z)` in the standard-form primal LP. -/
def IsPrimalCone {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n)) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) (μ_a μ_z : Measure (StateSpace n)) : Prop :=
  SupportedOn X₀ μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧
    SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K μ_a ∧ SupportedOn X μ_z

/-- Defining equality for `IsPrimalCone`. -/
theorem isPrimalCone_def {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (μ₀ : Measure (StateSpace n)) (μ μ_T : Measure (ℝ × StateSpace n))
    (μ_a μ_z : Measure (StateSpace n)) :
    IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z =
      (SupportedOn X₀ μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K μ_a ∧ SupportedOn X μ_z) := rfl

/-- Characterization of `IsPrimalCone`. -/
@[simp, grind =]
theorem isPrimalCone_iff {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n))
    (μ₀ : Measure (StateSpace n)) (μ μ_T : Measure (ℝ × StateSpace n))
    (μ_a μ_z : Measure (StateSpace n)) :
    IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z ↔
      SupportedOn X₀ μ₀ ∧ SupportedOn (Icc 0 T ×ˢ X) μ ∧
        SupportedOn (Icc 0 T ×ˢ X) μ_T ∧ SupportedOn K μ_a ∧ SupportedOn X μ_z := Iff.rfl

private lemma isPrimalCone_zero {n : ℕ} (T : ℝ) (X X₀ K : Set (StateSpace n)) :
    IsPrimalCone T X X₀ K 0 0 0 0 0 :=
  ⟨⟨inferInstance, by simp⟩, ⟨inferInstance, by simp⟩, ⟨inferInstance, by simp⟩,
    ⟨inferInstance, by simp⟩, ⟨inferInstance, by simp⟩⟩

private lemma isPrimalCone_add {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {μ₀₁ μ₀₂ : Measure (StateSpace n)} {μ₁ μ₂ μT₁ μT₂ : Measure (ℝ × StateSpace n)}
    {μa₁ μa₂ μz₁ μz₂ : Measure (StateSpace n)} (h₁ : IsPrimalCone T X X₀ K μ₀₁ μ₁ μT₁ μa₁ μz₁)
    (h₂ : IsPrimalCone T X X₀ K μ₀₂ μ₂ μT₂ μa₂ μz₂) :
    IsPrimalCone T X X₀ K (μ₀₁ + μ₀₂) (μ₁ + μ₂) (μT₁ + μT₂) (μa₁ + μa₂) (μz₁ + μz₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1,
    h₁.2.2.2.1.add h₂.2.2.2.1, h₁.2.2.2.2.add h₂.2.2.2.2⟩

private lemma isPrimalCone_smul {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)} (c : ℝ≥0)
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a μ_z : Measure (StateSpace n)} (h : IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z) :
    IsPrimalCone T X X₀ K (c • μ₀) (c • μ) (c • μ_T) (c • μ_a) (c • μ_z) :=
  ⟨h.1.smul c, h.2.1.smul c, h.2.2.1.smul c, h.2.2.2.1.smul c, h.2.2.2.2.smul c⟩

/-- Raw bilinear pairing evaluating `(μ₀, μ, μ_T, μ_a, μ_z)` against `e : DualPredual n A R`. -/
def primalPairing {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) (μ_a μ_z : Measure (StateSpace n))
    (e : DualPredual n A R) : ℝ :=
  (∫ z, e.val z ∂μ_T - ∫ x, e.val (0, x) ∂μ₀ - ∫ z, lieDeriv f e.val z.1 z.2 ∂μ) +
    e.ν * μ₀.real Set.univ + (∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀) +
    (∫ x, e.g x ∂(projX μ_T) - ∫ x, e.g x ∂μ_a - ∫ x, e.g x ∂μ_z)

/-- Evaluation formula for `primalPairing`. -/
theorem primalPairing_def {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) (μ_a μ_z : Measure (StateSpace n))
    (e : DualPredual n A R) :
    primalPairing f A μ₀ μ μ_T μ_a μ_z e =
      (∫ z, e.val z ∂μ_T - ∫ x, e.val (0, x) ∂μ₀ - ∫ z, lieDeriv f e.val z.1 z.2 ∂μ) +
        e.ν * μ₀.real Set.univ + (∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀) +
        (∫ x, e.g x ∂(projX μ_T) - ∫ x, e.g x ∂μ_a - ∫ x, e.g x ∂μ_z) := rfl

private lemma integrable_val_of_finite {n : ℕ} {A : Finset (Fin n →₀ ℕ)} {R : ℝ}
    {μ : Measure (ℝ × StateSpace n)} [IsFiniteMeasure μ] (e : DualPredual n A R) :
    Integrable e.val μ := e.jet.1.integrable μ

private lemma integrable_val_init_of_finite {n : ℕ} {A : Finset (Fin n →₀ ℕ)} {R : ℝ}
    {μ₀ : Measure (StateSpace n)} [IsFiniteMeasure μ₀] (e : DualPredual n A R) :
    Integrable (fun x ↦ e.val (0, x)) μ₀ :=
  (e.jet.1.compContinuous ⟨fun x ↦ (0, x), continuous_const.prodMk continuous_id⟩).integrable μ₀

private lemma integrable_lieDeriv_of_supportedOn {n : ℕ} {R T : ℝ} {X : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {μ : Measure (ℝ × StateSpace n)}
    (hμ : SupportedOn (Icc 0 T ×ˢ X) μ) (e : DualPredual n A R) :
    Integrable (fun z ↦ lieDeriv f e.val z.1 z.2) μ := by
  obtain ⟨Uf, hUf_open, hUf_sub, hfUf⟩ := hf
  exact hμ.integrable_of_continuousOn (isCompact_Icc.prod hX)
    ((continuousOn_lieDeriv hUf_open (mem_C1CompactSubmodule_iff.mp e.mem).1.contDiffOn
      Subset.rfl hfUf.continuousOn).mono hUf_sub)

private lemma norm_integral_le_const_mul_measureReal {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {h : E → ℝ} (hh : Integrable h μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖h x‖ ≤ C) : ‖∫ x, h x ∂μ‖ ≤ C * μ.real Set.univ :=
  (norm_integral_le_integral_norm h).trans
    ((integral_mono_ae hh.norm (integrable_const C) hC).trans_eq (by simp [mul_comm]))

private lemma primalPairing_add_predual {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ))
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a μ_z : Measure (StateSpace n)} (hcone : IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z)
    (e₁ e₂ : DualPredual n A R) :
    primalPairing f A μ₀ μ μ_T μ_a μ_z (e₁ + e₂) =
      primalPairing f A μ₀ μ μ_T μ_a μ_z e₁ + primalPairing f A μ₀ μ μ_T μ_a μ_z e₂ := by
  have hfin₀ := hcone.1.1; have hfinT := hcone.2.2.1.1
  have hfina := hcone.2.2.2.1.1; have hfinz := hcone.2.2.2.2.1
  have hlie_pt : ∀ z : ℝ × StateSpace n, lieDeriv f (e₁ + e₂).val z.1 z.2 =
      lieDeriv f e₁.val z.1 z.2 + lieDeriv f e₂.val z.1 z.2 := fun z ↦
    lieDeriv_add f ((mem_C1CompactSubmodule_iff.mp e₁.mem).1.differentiable one_ne_zero z)
      ((mem_C1CompactSubmodule_iff.mp e₂.mem).1.differentiable one_ne_zero z)
  have hg_int (ν : Measure (StateSpace n)) [IsFiniteMeasure ν] :
      ∫ x, (e₁ + e₂).g x ∂ν = ∫ x, e₁.g x ∂ν + ∫ x, e₂.g x ∂ν :=
    integral_add (e₁.g.integrable ν) (e₂.g.integrable ν)
  simp only [primalPairing]
  simp_rw [show ∀ z, (e₁ + e₂).val z = e₁.val z + e₂.val z from fun _ ↦ rfl, hlie_pt]
  rw [integral_add (integrable_val_of_finite e₁) (integrable_val_of_finite e₂),
    integral_add (integrable_val_init_of_finite e₁) (integrable_val_init_of_finite e₂),
    integral_add (integrable_lieDeriv_of_supportedOn hX hf hcone.2.1 e₁)
      (integrable_lieDeriv_of_supportedOn hX hf hcone.2.1 e₂),
    hg_int (projX μ_T), hg_int μ_a, hg_int μ_z]
  simp only [DualPredual.add_ν, DualPredual.add_γ, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma primalPairing_smul_predual {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) {μ₀ : Measure (StateSpace n)}
    {μ μ_T : Measure (ℝ × StateSpace n)} {μ_a μ_z : Measure (StateSpace n)}
    (c : ℝ) (e : DualPredual n A R) :
    primalPairing f A μ₀ μ μ_T μ_a μ_z (c • e) = c * primalPairing f A μ₀ μ μ_T μ_a μ_z e := by
  have hv : (c • e).val = fun z ↦ c * e.val z := rfl
  have hlie_pt : (fun z : ℝ × StateSpace n ↦ lieDeriv f (c • e).val z.1 z.2) =
      fun z ↦ c * lieDeriv f e.val z.1 z.2 := funext fun z ↦ lieDeriv_smul f c e.val z.1 z.2
  have hg_int (ν : Measure (StateSpace n)) : ∫ x, (c • e).g x ∂ν = c * ∫ x, e.g x ∂ν :=
    integral_const_mul c _
  simp only [primalPairing]
  rw [show ∫ z, (c • e).val z ∂μ_T = c * ∫ z, e.val z ∂μ_T from hv ▸ integral_const_mul c _,
    show ∫ x, (c • e).val (0, x) ∂μ₀ = c * ∫ x, e.val (0, x) ∂μ₀ from
      hv ▸ integral_const_mul c _,
    show ∫ z, lieDeriv f (c • e).val z.1 z.2 ∂μ = c * ∫ z, lieDeriv f e.val z.1 z.2 ∂μ from
      hlie_pt ▸ integral_const_mul c _, hg_int (projX μ_T), hg_int μ_a, hg_int μ_z]
  simp only [DualPredual.smul_ν, DualPredual.smul_γ, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]; ring

private lemma norm_integral_bcf_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] (b : E →ᵇ ℝ) {r : ℝ} (hbr : ‖b‖ ≤ r) :
    ‖∫ x, b x ∂μ‖ ≤ μ.real Set.univ * r :=
  (norm_integral_le_const_mul_measureReal (b.integrable μ)
    (Eventually.of_forall fun x ↦ (b.norm_coe_le_norm x).trans hbr)).trans_eq (mul_comm _ _)

private lemma norm_sub_sub_le (a b c : ℝ) : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_sub_le (a - b) c).trans (add_le_add (norm_sub_le a b) le_rfl)

private lemma norm_add4_le (a b c d : ℝ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans
    (add_le_add ((norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)) le_rfl)

/-- Existence of an operator-norm bound on `primalPairing` for a cone-feasible 5-tuple. -/
theorem exists_bound_primalPairing {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ))
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a μ_z : Measure (StateSpace n)} (hcone : IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z) :
    ∃ C : ℝ, ∀ e : DualPredual n A R, ‖primalPairing f A μ₀ μ μ_T μ_a μ_z e‖ ≤ C * ‖e‖ := by
  have hfin₀ := hcone.1.1; have hfin := hcone.2.1.1; have hfinT := hcone.2.2.1.1
  have hfina := hcone.2.2.2.1.1; have hfinz := hcone.2.2.2.2.1
  obtain ⟨Cf₀, hCf₀⟩ := (isCompact_Icc.prod hX).exists_bound_of_continuousOn
    (continuousOn_const.prodMk hf.continuousOn :
      ContinuousOn (fun z : ℝ × StateSpace n ↦ ((1 : ℝ), f z.1 z.2)) (Icc 0 T ×ˢ X))
  let Cf : ℝ := max Cf₀ 0; let Cmom : ℝ := ∑ α : A, |∫ x, spaceMonomial α.1 x ∂μ₀|
  let C : ℝ := (μ_T.real Set.univ + μ₀.real Set.univ + Cf * μ.real Set.univ) + μ₀.real Set.univ +
    Cmom + ((projX μ_T).real Set.univ + μ_a.real Set.univ + μ_z.real Set.univ)
  refine ⟨C, fun e ↦ ?_⟩
  have hj1 : ‖e.jet.1‖ ≤ ‖e‖ := (le_max_left _ _).trans e.norm_jet_le
  have hj2 : ‖e.jet.2‖ ≤ ‖e‖ := (le_max_right _ _).trans e.norm_jet_le
  have hT_le : ‖∫ z, e.val z ∂μ_T‖ ≤ μ_T.real Set.univ * ‖e‖ :=
    norm_integral_bcf_le (μ := μ_T) e.jet.1 hj1
  have h0_le : ‖∫ x, e.val (0, x) ∂μ₀‖ ≤ μ₀.real Set.univ * ‖e‖ :=
    (norm_integral_le_const_mul_measureReal (integrable_val_init_of_finite e)
      (Eventually.of_forall fun x ↦ (e.jet.1.norm_coe_le_norm (0, x)).trans hj1)).trans_eq
      (mul_comm _ _)
  have hlie_le : ‖∫ z, lieDeriv f e.val z.1 z.2 ∂μ‖ ≤ (Cf * μ.real Set.univ) * ‖e‖ := by
    have hbd := norm_integral_le_const_mul_measureReal (C := Cf * ‖e‖)
      (integrable_lieDeriv_of_supportedOn hX hf hcone.2.1 e) (by
        filter_upwards [ae_iff.mpr hcone.2.1.2] with z hz
        calc ‖lieDeriv f e.val z.1 z.2‖
            = ‖e.jet.2 z ((1 : ℝ), f z.1 z.2)‖ := by
                rw [lieDeriv_def, DualPredual.val, (mem_C1CompactSubmodule_iff.mp e.mem).2.2 z]
          _ ≤ ‖e.jet.2 z‖ * ‖((1 : ℝ), f z.1 z.2)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖e‖ * Cf := mul_le_mul ((e.jet.2.norm_coe_le_norm z).trans hj2)
              ((hCf₀ z hz).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg e)
          _ = Cf * ‖e‖ := mul_comm _ _)
    linarith
  have hγ_sum : ‖∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀‖ ≤ Cmom * ‖e‖ := by
    calc ‖∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀‖
        ≤ ∑ α : A, ‖e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀‖ := norm_sum_le _ _
      _ ≤ ∑ α : A, ‖e‖ * |∫ x, spaceMonomial α.1 x ∂μ₀| := Finset.sum_le_sum fun α _ ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm e.γ α).trans e.norm_γ_le)
            (abs_nonneg _)
      _ = Cmom * ‖e‖ := by rw [← Finset.mul_sum, mul_comm]
  have hgT := norm_integral_bcf_le (μ := projX μ_T) e.g e.norm_g_le
  have hga := norm_integral_bcf_le (μ := μ_a) e.g e.norm_g_le
  have hgz := norm_integral_bcf_le (μ := μ_z) e.g e.norm_g_le
  have hν_abs : ‖e.ν * μ₀.real Set.univ‖ ≤ μ₀.real Set.univ * ‖e‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_left e.norm_ν_le measureReal_nonneg
  have h1 := norm_sub_sub_le (∫ z, e.val z ∂μ_T) (∫ x, e.val (0, x) ∂μ₀)
    (∫ z, lieDeriv f e.val z.1 z.2 ∂μ)
  have h4 := norm_sub_sub_le (∫ x, e.g x ∂(projX μ_T)) (∫ x, e.g x ∂μ_a) (∫ x, e.g x ∂μ_z)
  have htop := norm_add4_le
    (∫ z, e.val z ∂μ_T - ∫ x, e.val (0, x) ∂μ₀ - ∫ z, lieDeriv f e.val z.1 z.2 ∂μ)
    (e.ν * μ₀.real Set.univ) (∑ α : A, e.γ α * ∫ x, spaceMonomial α.1 x ∂μ₀)
    (∫ x, e.g x ∂(projX μ_T) - ∫ x, e.g x ∂μ_a - ∫ x, e.g x ∂μ_z)
  change ‖(_ + _ + _) + _‖ ≤ _
  dsimp only [C]; linarith [h1, h4, htop, hT_le, h0_le, hlie_le, hν_abs, hγ_sum, hgT, hga, hgz]

/-- Embedding of `(μ₀, μ, μ_T, μ_a, μ_z)` into `WeakDual ℝ (DualPredual n A R)`. -/
def primalEmbed {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ))
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a μ_z : Measure (StateSpace n)} (hcone : IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z) :
    WeakDual ℝ (DualPredual n A R) :=
  let L : DualPredual n A R →ₗ[ℝ] ℝ :=
    { toFun := primalPairing f A μ₀ μ μ_T μ_a μ_z
      map_add' := by intro e₁ e₂; exact primalPairing_add_predual hX hf A hcone e₁ e₂
      map_smul' := by intro c e; exact (primalPairing_smul_predual f A c e).trans (by simp) }
  let hex := exists_bound_primalPairing (R := R) hX hf A hcone
  StrongDual.toWeakDual (L.mkContinuous (Classical.choose hex) (Classical.choose_spec hex))

/-- Evaluation formula for `primalEmbed`. -/
@[simp]
theorem primalEmbed_apply {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ))
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a μ_z : Measure (StateSpace n)} (hcone : IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z)
    (e : DualPredual n A R) :
    primalEmbed hX hf A hcone e = primalPairing f A μ₀ μ μ_T μ_a μ_z e := rfl

/-- Raw evaluation formula for `bDual` on `DualPredual n A R`. -/
def bDualPairing {n : ℕ} (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)
    {R : ℝ} (e : DualPredual n A R) : ℝ :=
  e.ν + ∑ α : A, e.γ α * b α.1

/-- The target functional `e ↦ e.ν + ∑ α : A, e.γ α * b α.1` in
`WeakDual ℝ (DualPredual n A R)`. -/
def bDual {n : ℕ} (R : ℝ) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    WeakDual ℝ (DualPredual n A R) :=
  let L : DualPredual n A R →ₗ[ℝ] ℝ :=
    { toFun := bDualPairing A b
      map_add' := fun e₁ e₂ ↦ by simp [bDualPairing, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c e ↦ by
        simp [bDualPairing, mul_assoc, ← Finset.mul_sum]; ring }
  let C : ℝ := 1 + ∑ α : A, |b α.1|
  StrongDual.toWeakDual (L.mkContinuous C fun e ↦ by
    have hsum : ‖∑ α : A, e.γ α * b α.1‖ ≤ (∑ α : A, |b α.1|) * ‖e‖ := by
      calc ‖∑ α : A, e.γ α * b α.1‖ ≤ ∑ α : A, ‖e.γ α * b α.1‖ := norm_sum_le _ _
        _ ≤ ∑ α : A, ‖e‖ * |b α.1| := Finset.sum_le_sum fun α _ ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm e.γ α).trans e.norm_γ_le)
              (abs_nonneg _)
        _ = (∑ α : A, |b α.1|) * ‖e‖ := by rw [← Finset.mul_sum, mul_comm]
    change ‖e.ν + ∑ α : A, e.γ α * b α.1‖ ≤ C * ‖e‖
    exact (norm_add_le _ _).trans <| (add_le_add e.norm_ν_le hsum).trans_eq (by simp [C]; ring))

/-- Evaluation formula for `bDual`. -/
@[simp] theorem bDual_apply {n : ℕ} {R : ℝ} (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)
    (e : DualPredual n A R) : bDual R A b e = e.ν + ∑ α : A, e.γ α * b α.1 := rfl

private lemma primalPairing_zero {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (e : DualPredual n A R) : primalPairing f A 0 0 0 0 0 e = 0 := by
  simp [primalPairing, projX_def]

private lemma primalPairing_add_arg {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ))
    {μ₀₁ μ₀₂ : Measure (StateSpace n)} {μ₁ μ₂ μT₁ μT₂ : Measure (ℝ × StateSpace n)}
    {μa₁ μa₂ μz₁ μz₂ : Measure (StateSpace n)} (h₁ : IsPrimalCone T X X₀ K μ₀₁ μ₁ μT₁ μa₁ μz₁)
    (h₂ : IsPrimalCone T X X₀ K μ₀₂ μ₂ μT₂ μa₂ μz₂) (e : DualPredual n A R) :
    primalPairing f A (μ₀₁ + μ₀₂) (μ₁ + μ₂) (μT₁ + μT₂) (μa₁ + μa₂) (μz₁ + μz₂) e =
      primalPairing f A μ₀₁ μ₁ μT₁ μa₁ μz₁ e + primalPairing f A μ₀₂ μ₂ μT₂ μa₂ μz₂ e := by
  have hfin₀₁ := h₁.1.1; have hfin₀₂ := h₂.1.1; have hfinT₁ := h₁.2.2.1.1
  have hfinT₂ := h₂.2.2.1.1; have hfina₁ := h₁.2.2.2.1.1; have hfina₂ := h₂.2.2.2.1.1
  have hfinz₁ := h₁.2.2.2.2.1; have hfinz₂ := h₂.2.2.2.2.1
  have hproj : projX (μT₁ + μT₂) = projX μT₁ + projX μT₂ := by
    rw [projX_def, projX_def, projX_def, Measure.map_add _ _ measurable_snd]
  have hmom : ∀ α : A, ∫ x, spaceMonomial α.1 x ∂(μ₀₁ + μ₀₂) =
      ∫ x, spaceMonomial α.1 x ∂μ₀₁ + ∫ x, spaceMonomial α.1 x ∂μ₀₂ := fun α ↦
    integral_add_measure
      ((h₁.1.mono hX₀X).integrable_of_continuousOn hX (continuous_spaceMonomial α.1).continuousOn)
      ((h₂.1.mono hX₀X).integrable_of_continuousOn hX (continuous_spaceMonomial α.1).continuousOn)
  simp only [primalPairing]
  rw [integral_add_measure (integrable_val_of_finite e) (integrable_val_of_finite e),
    integral_add_measure (integrable_val_init_of_finite e) (integrable_val_init_of_finite e),
    integral_add_measure (integrable_lieDeriv_of_supportedOn hX hf h₁.2.1 e)
      (integrable_lieDeriv_of_supportedOn hX hf h₂.2.1 e),
    measureReal_add_apply, hproj,
    integral_add_measure (e.g.integrable (projX μT₁)) (e.g.integrable (projX μT₂)),
    integral_add_measure (e.g.integrable μa₁) (e.g.integrable μa₂),
    integral_add_measure (e.g.integrable μz₁) (e.g.integrable μz₂)]
  simp_rw [hmom, mul_add, Finset.sum_add_distrib]; ring

private lemma primalPairing_smul_arg {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (c : ℝ≥0) (μ₀ : Measure (StateSpace n))
    (μ μ_T : Measure (ℝ × StateSpace n)) (μ_a μ_z : Measure (StateSpace n))
    (e : DualPredual n A R) :
    primalPairing f A (c • μ₀) (c • μ) (c • μ_T) (c • μ_a) (c • μ_z) e =
      (c : ℝ) * primalPairing f A μ₀ μ μ_T μ_a μ_z e := by
  have hproj_smul : projX (c • μ_T) = c • projX μ_T := by
    rw [projX_def, projX_def, Measure.map_smul c measurable_snd.aemeasurable]
  simp only [primalPairing, hproj_smul, integral_smul_nnreal_measure, NNReal.smul_def,
    smul_eq_mul, measureReal_nnreal_smul_apply]
  simp_rw [mul_left_comm (e.γ _) (c : ℝ), ← Finset.mul_sum]; ring

private lemma primalPairing_dirac_init {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (x : StateSpace n) (e : DualPredual n A R) :
    primalPairing f A (Measure.dirac x) 0 0 0 0 e =
      -e.val (0, x) + e.ν + ∑ α : A, e.γ α * spaceMonomial α.1 x := by
  simp [primalPairing, projX_def, Measure.real]

private lemma primalPairing_dirac_occ {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (z : ℝ × StateSpace n) (e : DualPredual n A R) :
    primalPairing f A 0 (Measure.dirac z) 0 0 0 e = -lieDeriv f e.val z.1 z.2 := by
  simp [primalPairing, projX_def, Measure.real]

private lemma primalPairing_dirac_term {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (z : ℝ × StateSpace n) (e : DualPredual n A R) :
    primalPairing f A 0 0 (Measure.dirac z) 0 0 e = e.val z + e.g z.2 := by
  rw [primalPairing, projX_def, Measure.map_dirac' measurable_snd z]; simp [Measure.real]

private lemma primalPairing_dirac_aux {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (x : StateSpace n) (e : DualPredual n A R) :
    primalPairing f A 0 0 0 (Measure.dirac x) 0 e = -e.g x := by
  simp [primalPairing, projX_def, Measure.real]

private lemma primalPairing_dirac_slack {n : ℕ} {R : ℝ} (f : ℝ → StateSpace n → StateSpace n)
    (A : Finset (Fin n →₀ ℕ)) (x : StateSpace n) (e : DualPredual n A R) :
    primalPairing f A 0 0 0 0 (Measure.dirac x) e = -e.g x := by
  simp [primalPairing, projX_def, Measure.real]

private lemma lieDeriv_zero_fun {n : ℕ} (f : ℝ → StateSpace n → StateSpace n) (t : ℝ)
    (x : StateSpace n) : lieDeriv f (0 : ℝ × StateSpace n → ℝ) t x = 0 := by simp [lieDeriv_def]

private lemma cutoff_ae_nhds {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {s : Set E} (hs : μ sᶜ = 0) {g h : E → ℝ}
    (hgh : ∀ x ∈ s, g =ᶠ[𝓝 x] h) : ∫ x, g x ∂μ = ∫ x, h x ∂μ :=
  integral_congr_ae (by filter_upwards [ae_iff.mpr hs] with x hx using (hgh x hx).eq_of_nhds)

private lemma primalEmbed_eq_bDual_iff {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hT : 0 ≤ T) (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hRball : Icc 0 T ×ˢ X ⊆ Metric.ball (0 : ℝ × StateSpace n) R)
    {μ₀ : Measure (StateSpace n)} {μ μ_T : Measure (ℝ × StateSpace n)}
    {μ_a μ_z : Measure (StateSpace n)} (hcone : IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z) :
    primalEmbed hX hf A hcone = bDual R A b ↔
      IsMeasureProgramFeasible T X X₀ K f A b μ₀ μ μ_T μ_a ∧ μ_a + μ_z = projX μ_T := by
  have hfin₀ := hcone.1.1; have hfinT := hcone.2.2.1.1
  have hfina := hcone.2.2.2.1.1; have hfinz := hcone.2.2.2.2.1
  constructor
  · intro heq
    have h_eval : ∀ e : DualPredual n A R,
        primalPairing f A μ₀ μ μ_T μ_a μ_z e = bDualPairing A b e := fun e ↦ by
      simpa [primalEmbed_apply, bDual_apply, bDualPairing] using DFunLike.congr_fun heq e
    have hμ₀_real : μ₀.real Set.univ = 1 := by
      let e0 : DualPredual n A R := ⟨0, (C1CompactSubmodule n R).zero_mem, 1, 0, 0⟩
      have hres := h_eval e0; dsimp only [primalPairing, bDualPairing] at hres
      rw [show e0.val = 0 from rfl, show e0.g = 0 from rfl] at hres
      simpa [e0, lieDeriv_zero_fun] using hres
    have hμ₀_univ : μ₀ Set.univ = 1 := by
      rw [← ofReal_measureReal (measure_ne_top μ₀ Set.univ), hμ₀_real, ENNReal.ofReal_one]
    have hμ₀_mom : ∀ α ∈ A, ∫ x, spaceMonomial α x ∂μ₀ = b α := fun α hα ↦ by
      classical
      let eα : DualPredual n A R :=
        ⟨0, (C1CompactSubmodule n R).zero_mem, 0, Pi.single ⟨α, hα⟩ 1, 0⟩
      have hres := h_eval eα; dsimp only [primalPairing, bDualPairing] at hres
      rw [show eα.val = 0 from rfl, show eα.g = 0 from rfl] at hres
      simp only [eα, Pi.zero_apply, integral_zero, lieDeriv_zero_fun, sub_self,
        zero_mul, zero_add, add_zero] at hres
      simpa [Pi.single_apply] using hres
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
      (isCompact_Icc.prod hX).exists_contDiff_cutoff Metric.isOpen_ball hRball
    have hliouv : IsWeakLiouville T X f μ₀ μ μ_T := fun v hv ↦ by
      let pv := cutoffMemC1Compact hχ_cd hχ_cpt (hχ_ts.trans Metric.ball_subset_closedBall) hv
      let ev := DualPredual.ofC1 (A := A) pv 0 0 0
      have hnhds : ∀ z ∈ Icc 0 T ×ˢ X, ev.val =ᶠ[𝓝 z] v := fun z hz ↦ by
        filter_upwards [isOpen_interior.mem_nhds (hχ_one hz)] with y hy
        have hy1 : χ y = 1 := interior_subset hy
        simp [ev, DualPredual.ofC1, DualPredual.val, pv, hy1]
      have hterm := cutoff_ae_nhds hcone.2.2.1.2 hnhds
      have hinit_ae : (fun x ↦ ev.val (0, x)) =ᵐ[μ₀] fun x ↦ v (0, x) := by
        filter_upwards [ae_iff.mpr hcone.1.2] with x hx
        exact (hnhds (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx⟩).eq_of_nhds
      have hinit : ∫ x, ev.val (0, x) ∂μ₀ = ∫ x, v (0, x) ∂μ₀ := integral_congr_ae hinit_ae
      have hocc_ae : (fun z : ℝ × StateSpace n ↦ lieDeriv f ev.val z.1 z.2) =ᵐ[μ]
          fun z ↦ lieDeriv f v z.1 z.2 := by
        filter_upwards [ae_iff.mpr hcone.2.1.2] with z hz
        exact lieDeriv_congr_nhds f (hnhds z hz)
      have hocc : ∫ z, lieDeriv f ev.val z.1 z.2 ∂μ = ∫ z, lieDeriv f v z.1 z.2 ∂μ :=
        integral_congr_ae hocc_ae
      have hres := h_eval ev; dsimp only [primalPairing, bDualPairing] at hres
      rw [hterm, hinit, hocc] at hres
      have hev0 : ev.ν = 0 := rfl; have hevγ : ev.γ = 0 := rfl; have hevg : ev.g = 0 := rfl
      simp only [hev0, hevγ, hevg, FunLike.coe_zero, Pi.zero_apply, integral_zero, zero_mul,
        Finset.sum_const_zero, add_zero, sub_self] at hres; linarith
    have hsum_meas : μ_a + μ_z = projX μ_T := by
      have h_eq : ∀ g : StateSpace n →ᵇ ℝ,
          ∫ x, g x ∂(μ_a + μ_z) = ∫ x, g x ∂(projX μ_T) := fun g ↦ by
        let eg : DualPredual n A R := ⟨0, (C1CompactSubmodule n R).zero_mem, 0, 0, g⟩
        have hres := h_eval eg; dsimp only [primalPairing, bDualPairing] at hres
        rw [show eg.val = 0 from rfl] at hres
        simp only [eg, Pi.zero_apply, integral_zero, lieDeriv_zero_fun, sub_self, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add] at hres
        rw [integral_add_measure (g.integrable μ_a) (g.integrable μ_z)]; linarith
      exact le_antisymm (measure_le_of_forall_integral_bcf_le fun g _ ↦ (h_eq g).le)
        (measure_le_of_forall_integral_bcf_le fun g _ ↦ (h_eq g).ge)
    exact ⟨⟨⟨hcone.1, hμ₀_univ, hμ₀_mom⟩, hcone.2.1, hcone.2.2.1, hcone.2.2.2.1, hliouv,
      hsum_meas ▸ Measure.le_add_right le_rfl⟩, hsum_meas⟩
  · rintro ⟨hmeas, hsum⟩; refine DFunLike.ext _ _ fun e ↦ ?_
    have hliouv := hmeas.2.2.2.2.1 e.val (mem_C1CompactSubmodule_iff.mp e.mem).1
    have hg_eq : ∫ x, e.g x ∂(projX μ_T) = ∫ x, e.g x ∂μ_a + ∫ x, e.g x ∂μ_z := by
      rw [← hsum, integral_add_measure (e.g.integrable μ_a) (e.g.integrable μ_z)]
    change primalPairing f A μ₀ μ μ_T μ_a μ_z e = e.ν + ∑ α : A, e.γ α * b α.1
    rw [primalPairing, hliouv, hmeas.measureReal_init, mul_one, hg_eq,
      Finset.sum_congr rfl fun α _ ↦ by rw [hmeas.1.2.2 α.1 α.2]]; ring

/-! ### 4. Convexity and Weak-Star Closedness of the Primal Image -/

/-- Image of `IsPrimalCone` under `(primalEmbed, μ_a.real univ)`. -/
def primalImageSet {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)}
    (X₀ K : Set (StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    Set (WeakDual ℝ (DualPredual n A R) × ℝ) :=
  {d | ∃ (μ₀ : Measure (StateSpace n)) (μ μ_T : Measure (ℝ × StateSpace n))
      (μ_a μ_z : Measure (StateSpace n)) (hcone : IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z),
      d = (primalEmbed hX hf A hcone, μ_a.real Set.univ)}

/-- Projection of `primalImageSet` onto `WeakDual ℝ (DualPredual n A R)`. -/
def primalImageCone {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)}
    (X₀ K : Set (StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    Set (WeakDual ℝ (DualPredual n A R)) :=
  Prod.fst '' primalImageSet R T X₀ K hX hf A

private lemma zero_mem_primalImageSet {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)}
    (X₀ K : Set (StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    (0 : WeakDual ℝ (DualPredual n A R) × ℝ) ∈ primalImageSet R T X₀ K hX hf A :=
  ⟨0, 0, 0, 0, 0, isPrimalCone_zero T X X₀ K, Prod.ext
    (DFunLike.ext _ _ fun e ↦ (primalPairing_zero f A e).symm) (by simp)⟩

private lemma zero_mem_primalImageCone {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)}
    (X₀ K : Set (StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    (0 : WeakDual ℝ (DualPredual n A R)) ∈ primalImageCone R T X₀ K hX hf A :=
  ⟨0, zero_mem_primalImageSet R T X₀ K hX hf A, rfl⟩

private lemma smul_mem_primalImageSet {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) {t : ℝ} (ht : 0 ≤ t)
    {d : WeakDual ℝ (DualPredual n A R) × ℝ} (hd : d ∈ primalImageSet R T X₀ K hX hf A) :
    t • d ∈ primalImageSet R T X₀ K hX hf A := by
  rcases hd with ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, rfl⟩; let t₀ : ℝ≥0 := ⟨t, ht⟩
  exact ⟨t₀ • μ₀, t₀ • μ, t₀ • μ_T, t₀ • μ_a, t₀ • μ_z, isPrimalCone_smul t₀ hcone, Prod.ext
    (DFunLike.ext _ _ fun e ↦ (primalPairing_smul_arg f A t₀ μ₀ μ μ_T μ_a μ_z e).symm)
    (by rw [measureReal_nnreal_smul_apply]; rfl)⟩

private lemma smul_mem_primalImageCone {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) {t : ℝ} (ht : 0 ≤ t)
    {φ : WeakDual ℝ (DualPredual n A R)} (hφ : φ ∈ primalImageCone R T X₀ K hX hf A) :
    t • φ ∈ primalImageCone R T X₀ K hX hf A := by
  rcases hφ with ⟨d, hd, rfl⟩; exact ⟨t • d, smul_mem_primalImageSet hX hf A ht hd, rfl⟩

private lemma convex_primalImageSet {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)}
    (X₀ K : Set (StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hX₀X : X₀ ⊆ X) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    Convex ℝ (primalImageSet R T X₀ K hX hf A) := by
  rw [convex_iff_forall_pos]
  rintro d₁ ⟨μ₀₁, μ₁, μT₁, μa₁, μz₁, h₁, rfl⟩ d₂ ⟨μ₀₂, μ₂, μT₂, μa₂, μz₂, h₂, rfl⟩ a b ha hb _
  let a₀ : ℝ≥0 := ⟨a, ha.le⟩; let b₀ : ℝ≥0 := ⟨b, hb.le⟩
  have hfa₁ := (isPrimalCone_smul a₀ h₁).2.2.2.1.1; have hfa₂ := (isPrimalCone_smul b₀ h₂).2.2.2.1.1
  refine ⟨a₀ • μ₀₁ + b₀ • μ₀₂, a₀ • μ₁ + b₀ • μ₂, a₀ • μT₁ + b₀ • μT₂, a₀ • μa₁ + b₀ • μa₂,
    a₀ • μz₁ + b₀ • μz₂, isPrimalCone_add (isPrimalCone_smul a₀ h₁) (isPrimalCone_smul b₀ h₂),
    Prod.ext (DFunLike.ext _ _ fun e ↦ ?_) ?_⟩
  · change a * primalPairing f A μ₀₁ μ₁ μT₁ μa₁ μz₁ e +
        b * primalPairing f A μ₀₂ μ₂ μT₂ μa₂ μz₂ e =
      primalPairing f A (a₀ • μ₀₁ + b₀ • μ₀₂) (a₀ • μ₁ + b₀ • μ₂) (a₀ • μT₁ + b₀ • μT₂)
        (a₀ • μa₁ + b₀ • μa₂) (a₀ • μz₁ + b₀ • μz₂) e
    rw [primalPairing_add_arg hX hX₀X hf A (isPrimalCone_smul a₀ h₁) (isPrimalCone_smul b₀ h₂),
      primalPairing_smul_arg, primalPairing_smul_arg]; rfl
  · rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]; rfl

private lemma convex_primalImageCone {n : ℕ} (R T : ℝ) {X : Set (StateSpace n)}
    (X₀ K : Set (StateSpace n)) {f : ℝ → StateSpace n → StateSpace n} (hX : IsCompact X)
    (hX₀X : X₀ ⊆ X) (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) :
    Convex ℝ (primalImageCone R T X₀ K hX hf A) :=
  (convex_primalImageSet R T X₀ K hX hX₀X hf A).linear_image
    (LinearMap.fst ℝ (WeakDual ℝ (DualPredual n A R)) ℝ)

private lemma tendsto_integral_of_tendsto_finiteMeasure_of_continuousOn
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L : Filter ι} {μs : ι → FiniteMeasure E}
    {μ : FiniteMeasure E} (hlim : Tendsto μs L (𝓝 μ)) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hμs : ∀ᶠ i in L, (μs i : Measure E) Kᶜ = 0) (hμ : (μ : Measure E) Kᶜ = 0)
    {g : E → ℝ} (hg : ContinuousOn g U) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure E)) L (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, hχ_ts⟩ := hK.exists_contDiff_cutoff hU hKU
  let gtilde : E → ℝ := fun x ↦ χ x * g x
  have hgtilde_cont : Continuous gtilde := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ U
    · exact hχ_smooth.continuous.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
    · have h0 : gtilde =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hχ_ts h)] with y hy
        simp [gtilde, hy]
      exact continuousAt_const.congr_of_eventuallyEq h0
  obtain ⟨C, hC⟩ := (hχ_cpt.mul_right).exists_bound_of_continuous hgtilde_cont
  let b : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup gtilde hgtilde_cont C hC
  have hb_eq : ∀ x ∈ K, b x = g x := fun x hx ↦ by
    have hx1 : χ x = 1 := interior_subset (hχ_one hx); simp [b, gtilde, hx1]
  have ht := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) b
  rw [integral_congr_ae (by filter_upwards [ae_iff.mpr hμ] with x hx; exact hb_eq x hx)] at ht
  refine ht.congr' ?_
  filter_upwards [hμs] with i hi
  exact integral_congr_ae (by filter_upwards [ae_iff.mpr hi] with x hx; exact hb_eq x hx)

private lemma mk_fm_limit {E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {U : Ultrafilter ι} {K : Set E} (hK : IsCompact K) (C : ℝ) {μs : ι → Measure E}
    (hsupp : ∀ᶠ i in U, (μs i) Kᶜ = 0) (hbd : ∀ᶠ i in U, (μs i).real Set.univ ≤ C)
    (μf : ι → FiniteMeasure E) (hf : ∀ᶠ i in U, (μf i : Measure E) = μs i) :
    ∃ μ : FiniteMeasure E, (μ : Measure E) Kᶜ = 0 ∧ Tendsto μf U (𝓝 μ) :=
  TauCeti.exists_tendsto_finiteMeasure_of_eventually_measure_compl_eq_zero hK (by
    filter_upwards [hsupp, hbd, hf] with i hs hb hEq; rw [hEq]; exact ⟨hs, hb⟩)

private lemma exists_primalCone_of_tendsto {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hT : 0 ≤ T) (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) (hRball : Icc 0 T ×ˢ X ⊆ Metric.ball (0 : ℝ × StateSpace n) R)
    {ι : Type*} {U : Ultrafilter ι}
    {μ₀s μas μzs : ι → Measure (StateSpace n)} {μs μTs : ι → Measure (ℝ × StateSpace n)}
    (hcone_ev : ∀ᶠ i in U, IsPrimalCone T X X₀ K (μ₀s i) (μs i) (μTs i) (μas i) (μzs i))
    {ℓ : WeakDual ℝ (DualPredual n A R)}
    (hlim : ∀ e : DualPredual n A R,
      Tendsto (fun i ↦ primalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e) U (𝓝 (ℓ e))) :
    ∃ (μ₀ : Measure (StateSpace n)) (μ μ_T : Measure (ℝ × StateSpace n))
      (μ_a μ_z : Measure (StateSpace n)) (hcone : IsPrimalCone T X X₀ K μ₀ μ μ_T μ_a μ_z),
      primalEmbed hX hf A hcone = ℓ ∧
        Tendsto (fun i ↦ (μas i).real Set.univ) U (𝓝 (μ_a.real Set.univ)) := by
  classical
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
    (isCompact_Icc.prod hX).exists_contDiff_cutoff Metric.isOpen_ball hRball
  have hχ_ball := hχ_ts.trans Metric.ball_subset_closedBall
  let p_one := cutoffMemC1Compact hχ_cd hχ_cpt hχ_ball (v := fun _ ↦ (1 : ℝ)) contDiff_const
  let p_Tsubt := cutoffMemC1Compact hχ_cd hχ_cpt hχ_ball (v := fun w ↦ T - w.1)
    (contDiff_const.sub contDiff_fst)
  let e₁ : DualPredual n A R := ⟨0, (C1CompactSubmodule n R).zero_mem, 1, 0, 0⟩
  let e₂ : DualPredual n A R := DualPredual.ofC1 p_one 0 0 0
  let e₃ : DualPredual n A R := DualPredual.ofC1 p_Tsubt 0 0 0
  let e₄ : DualPredual n A R :=
    ⟨0, (C1CompactSubmodule n R).zero_mem, 0, 0, BoundedContinuousFunction.const (StateSpace n) 1⟩
  have hnhds_one : ∀ z ∈ Icc 0 T ×ˢ X, e₂.val =ᶠ[𝓝 z] (fun _ ↦ (1 : ℝ)) := fun z hz ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ_one hz)] with y hy
    have hy1 : χ y = 1 := interior_subset hy
    simp [e₂, DualPredual.ofC1, DualPredual.val, p_one, hy1]
  have hnhds_Tsubt : ∀ z ∈ Icc 0 T ×ˢ X, e₃.val =ᶠ[𝓝 z] (fun w ↦ T - w.1) := fun z hz ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ_one hz)] with y hy
    have hy1 : χ y = 1 := interior_subset hy
    simp [e₃, DualPredual.ofC1, DualPredual.val, p_Tsubt, hy1]
  have hlie_Tsubt : ∀ z : ℝ × StateSpace n,
      lieDeriv f (fun w : ℝ × StateSpace n ↦ T - w.1) z.1 z.2 = -1 := fun ⟨t, x⟩ ↦ by
    have hfd : HasFDerivAt (fun w : ℝ × StateSpace n ↦ T - w.1)
        (0 - ContinuousLinearMap.fst ℝ ℝ (StateSpace n)) (t, x) :=
      (hasFDerivAt_const T (t, x)).sub (ContinuousLinearMap.fst ℝ ℝ (StateSpace n)).hasFDerivAt
    simp [lieDeriv_def, hfd.fderiv]
  have he₁_ev : ∀ᶠ i in U, primalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e₁ =
      (μ₀s i).real Set.univ := hcone_ev.mono fun i _ ↦ by
    simp [e₁, primalPairing, projX_def, DualPredual.val, lieDeriv_zero_fun]
  have he₂_ev : ∀ᶠ i in U, primalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e₂ =
      (μTs i).real Set.univ - (μ₀s i).real Set.univ := by
    filter_upwards [hcone_ev] with i hi; have hfin₀ := hi.1.1; have hfinT := hi.2.2.1.1
    have hT_eq : ∫ z, e₂.val z ∂(μTs i) = (μTs i).real Set.univ := by
      rw [cutoff_ae_nhds hi.2.2.1.2 hnhds_one]; simp
    have h0_eq : ∫ x, e₂.val (0, x) ∂(μ₀s i) = (μ₀s i).real Set.univ := by
      have h0_ae : (fun x ↦ e₂.val (0, x)) =ᵐ[μ₀s i] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_iff.mpr hi.1.2] with x hx
        exact (hnhds_one (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx⟩).eq_of_nhds
      rw [integral_congr_ae h0_ae]; simp
    have hlie_eq : ∫ z, lieDeriv f e₂.val z.1 z.2 ∂(μs i) = 0 :=
      (integral_congr_ae (by
        filter_upwards [ae_iff.mpr hi.2.1.2] with z hz
        exact (lieDeriv_congr_nhds f (hnhds_one z hz)).trans (lieDeriv_const f 1 z.1 z.2))).trans
        (integral_zero _ _)
    dsimp only [e₂, DualPredual.ofC1, primalPairing] at hT_eq h0_eq hlie_eq ⊢
    simp only [FunLike.coe_zero, Pi.zero_apply, integral_zero, zero_mul, Finset.sum_const_zero,
      add_zero, sub_zero]; rw [hT_eq, h0_eq, hlie_eq, sub_zero]
  have he₃_ev : ∀ᶠ i in U, (μs i).real Set.univ ≤
      primalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e₃ + T * (μ₀s i).real Set.univ := by
    filter_upwards [hcone_ev] with i hi; have hfin₀ := hi.1.1; have hfinT := hi.2.2.1.1
    have hT_nn : 0 ≤ ∫ z, e₃.val z ∂(μTs i) := by
      rw [cutoff_ae_nhds hi.2.2.1.2 hnhds_Tsubt]
      exact integral_nonneg_of_ae (by
        filter_upwards [ae_iff.mpr hi.2.2.1.2] with z hz; exact sub_nonneg.mpr hz.1.2)
    have h0_eq : ∫ x, e₃.val (0, x) ∂(μ₀s i) = T * (μ₀s i).real Set.univ := by
      rw [integral_congr_ae (by
        filter_upwards [ae_iff.mpr hi.1.2] with x hx
        simpa using (hnhds_Tsubt (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx⟩).eq_of_nhds)]; simp [mul_comm]
    have hlie_eq : ∫ z, lieDeriv f e₃.val z.1 z.2 ∂(μs i) = -(μs i).real Set.univ := by
      rw [integral_congr_ae (by
        filter_upwards [ae_iff.mpr hi.2.1.2] with z hz
        exact (lieDeriv_congr_nhds f (hnhds_Tsubt z hz)).trans (hlie_Tsubt z))]; simp
    dsimp only [e₃, DualPredual.ofC1, primalPairing] at hT_nn h0_eq hlie_eq ⊢
    simp only [FunLike.coe_zero, Pi.zero_apply, integral_zero, zero_mul, Finset.sum_const_zero,
      add_zero, sub_zero]; rw [h0_eq, hlie_eq]; linarith
  have he₄_ev : ∀ᶠ i in U, primalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e₄ =
      (μTs i).real Set.univ - (μas i).real Set.univ - (μzs i).real Set.univ :=
    hcone_ev.mono fun _ hi ↦ by
      have hfinT := hi.2.2.1.1; have hfina := hi.2.2.2.1.1; have hfinz := hi.2.2.2.2.1
      simp [e₄, primalPairing, DualPredual.val, lieDeriv_zero_fun, projX_real_univ]
  have hμ₀_bd : ∀ᶠ i in U, (μ₀s i).real Set.univ ≤ ℓ e₁ + 1 :=
    (((hlim e₁).congr' he₁_ev).eventually (gt_mem_nhds (lt_add_one (ℓ e₁)))).mono fun _ h ↦ h.le
  have hμT_bd : ∀ᶠ i in U, (μTs i).real Set.univ ≤ (ℓ e₂ + ℓ e₁) + 1 := by
    have ht := ((hlim e₂).add (hlim e₁)).eventually (gt_mem_nhds (lt_add_one (ℓ e₂ + ℓ e₁)))
    filter_upwards [he₂_ev, he₁_ev, ht] with i h₂ h₁ hlt; linarith
  have hμ_bd : ∀ᶠ i in U, (μs i).real Set.univ ≤ (ℓ e₃ + T * ℓ e₁) + 1 := by
    have ht := ((hlim e₃).add (tendsto_const_nhds.mul (hlim e₁))).eventually
      (gt_mem_nhds (lt_add_one (ℓ e₃ + T * ℓ e₁)))
    filter_upwards [he₃_ev, he₁_ev, ht] with i h₃ h₁ hlt; rw [h₁] at hlt; linarith
  have hμaz_bd : ∀ᶠ i in U, (μas i).real Set.univ + (μzs i).real Set.univ ≤
      (ℓ e₂ + ℓ e₁ - ℓ e₄) + 1 := by
    have ht := (((hlim e₂).add (hlim e₁)).sub (hlim e₄)).eventually
      (gt_mem_nhds (lt_add_one (ℓ e₂ + ℓ e₁ - ℓ e₄)))
    filter_upwards [he₂_ev, he₁_ev, he₄_ev, ht] with i h₂ h₁ h₄ hlt; linarith
  let μ₀f i : FiniteMeasure (StateSpace n) :=
    if h : IsFiniteMeasure (μ₀s i) then ⟨μ₀s i, h⟩ else 0
  let μf i : FiniteMeasure (ℝ × StateSpace n) :=
    if h : IsFiniteMeasure (μs i) then ⟨μs i, h⟩ else 0
  let μTf i : FiniteMeasure (ℝ × StateSpace n) :=
    if h : IsFiniteMeasure (μTs i) then ⟨μTs i, h⟩ else 0
  let μaf i : FiniteMeasure (StateSpace n) :=
    if h : IsFiniteMeasure (μas i) then ⟨μas i, h⟩ else 0
  let μzf i : FiniteMeasure (StateSpace n) :=
    if h : IsFiniteMeasure (μzs i) then ⟨μzs i, h⟩ else 0
  have hf_eq : ∀ᶠ i in U, (μ₀f i : Measure (StateSpace n)) = μ₀s i ∧
      (μf i : Measure (ℝ × StateSpace n)) = μs i ∧ (μTf i : Measure (ℝ × StateSpace n)) = μTs i ∧
      (μaf i : Measure (StateSpace n)) = μas i ∧ (μzf i : Measure (StateSpace n)) = μzs i :=
    hcone_ev.mono fun _ hi ↦ ⟨by simp [μ₀f, hi.1.1], by simp [μf, hi.2.1.1],
      by simp [μTf, hi.2.2.1.1], by simp [μaf, hi.2.2.2.1.1], by simp [μzf, hi.2.2.2.2.1]⟩
  obtain ⟨μ₀_lim, hμ₀_c, hμ₀_tend⟩ := mk_fm_limit hX₀ (ℓ e₁ + 1)
    (hcone_ev.mono fun _ h ↦ h.1.2) hμ₀_bd μ₀f (hf_eq.mono fun _ h ↦ h.1)
  obtain ⟨μ_lim, hμ_c, hμ_tend⟩ := mk_fm_limit (isCompact_Icc.prod hX) (ℓ e₃ + T * ℓ e₁ + 1)
    (hcone_ev.mono fun _ h ↦ h.2.1.2) hμ_bd μf (hf_eq.mono fun _ h ↦ h.2.1)
  obtain ⟨μT_lim, hμT_c, hμT_tend⟩ := mk_fm_limit (isCompact_Icc.prod hX) (ℓ e₂ + ℓ e₁ + 1)
    (hcone_ev.mono fun _ h ↦ h.2.2.1.2) hμT_bd μTf (hf_eq.mono fun _ h ↦ h.2.2.1)
  obtain ⟨μa_lim, hμa_c, hμa_tend⟩ := mk_fm_limit hK (ℓ e₂ + ℓ e₁ - ℓ e₄ + 1)
    (hcone_ev.mono fun _ h ↦ h.2.2.2.1.2)
    (hμaz_bd.mono fun i h ↦ by linarith [measureReal_nonneg (μ := μzs i) (s := Set.univ)])
    μaf (hf_eq.mono fun _ h ↦ h.2.2.2.1)
  obtain ⟨μz_lim, hμz_c, hμz_tend⟩ := mk_fm_limit hX (ℓ e₂ + ℓ e₁ - ℓ e₄ + 1)
    (hcone_ev.mono fun _ h ↦ h.2.2.2.2.2)
    (hμaz_bd.mono fun i h ↦ by linarith [measureReal_nonneg (μ := μas i) (s := Set.univ)])
    μzf (hf_eq.mono fun _ h ↦ h.2.2.2.2)
  have hcone_lim : IsPrimalCone T X X₀ K (μ₀_lim : Measure (StateSpace n))
      (μ_lim : Measure (ℝ × StateSpace n)) (μT_lim : Measure (ℝ × StateSpace n))
      (μa_lim : Measure (StateSpace n)) (μz_lim : Measure (StateSpace n)) :=
    ⟨⟨μ₀_lim.2, hμ₀_c⟩, ⟨μ_lim.2, hμ_c⟩, ⟨μT_lim.2, hμT_c⟩, ⟨μa_lim.2, hμa_c⟩, ⟨μz_lim.2, hμz_c⟩⟩
  refine ⟨μ₀_lim, μ_lim, μT_lim, μa_lim, μz_lim, hcone_lim, ?_, ?_⟩
  · refine DFunLike.ext _ _ fun e ↦ ?_; obtain ⟨Uf, hUf_open, hUf_sub, hfUf⟩ := hf
    have ht_T := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμT_tend) e.jet.1
    have ht_0 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ₀_tend)
      (e.jet.1.compContinuous ⟨fun x ↦ (0, x), continuous_const.prodMk continuous_id⟩)
    have ht_lie := tendsto_integral_of_tendsto_finiteMeasure_of_continuousOn hμ_tend
      (isCompact_Icc.prod hX) hUf_open hUf_sub
      (by filter_upwards [hcone_ev, hf_eq] with i hi hEq; rw [hEq.2.1]; exact hi.2.1.2)
      hμ_c (continuousOn_lieDeriv hUf_open (mem_C1CompactSubmodule_iff.mp e.mem).1.contDiffOn
        Subset.rfl hfUf.continuousOn)
    have ht_mass := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ₀_tend)
      (BoundedContinuousFunction.const (StateSpace n) 1)
    have ht_mom : ∀ α : A, Tendsto (fun i ↦ ∫ x, spaceMonomial α.1 x ∂(μ₀f i : Measure _))
        U (𝓝 (∫ x, spaceMonomial α.1 x ∂(μ₀_lim : Measure _))) := fun α ↦
      tendsto_integral_of_tendsto_finiteMeasure_of_continuousOn hμ₀_tend hX₀ isOpen_univ
        (subset_univ _) (by filter_upwards [hcone_ev, hf_eq] with i hi hEq
                            rw [hEq.1]; exact hi.1.2)
        hμ₀_c (continuous_spaceMonomial α.1).continuousOn
    have ht_gT : Tendsto (fun i ↦ ∫ x, e.g x ∂(projX (μTf i : Measure (ℝ × StateSpace n))))
        U (𝓝 (∫ x, e.g x ∂(projX (μT_lim : Measure (ℝ × StateSpace n))))) := by
      simpa [integral_projX_bcf] using (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
        hμT_tend) (e.g.compContinuous ⟨Prod.snd, continuous_snd⟩)
    have ht_ga := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμa_tend) e.g
    have ht_gz := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμz_tend) e.g
    have hsum : Tendsto (fun i ↦ ∑ α : A, e.γ α *
        ∫ x, spaceMonomial α.1 x ∂(μ₀f i : Measure (StateSpace n))) U (𝓝 (∑ α : A, e.γ α *
          ∫ x, spaceMonomial α.1 x ∂(μ₀_lim : Measure (StateSpace n)))) :=
      tendsto_finsetSum Finset.univ fun α _ ↦ tendsto_const_nhds.mul (ht_mom α)
    have hmass' : Tendsto (fun i ↦ e.ν * (μ₀f i : Measure (StateSpace n)).real Set.univ)
        U (𝓝 (e.ν * (μ₀_lim : Measure (StateSpace n)).real Set.univ)) := by
      simpa using tendsto_const_nhds.mul ht_mass
    have ht_all : Tendsto (fun i ↦ primalPairing f A (μ₀f i) (μf i) (μTf i) (μaf i) (μzf i) e)
        U (𝓝 (primalPairing f A μ₀_lim μ_lim μT_lim μa_lim μz_lim e)) :=
      (((ht_T.sub ht_0).sub ht_lie).add hmass').add hsum |>.add ((ht_gT.sub ht_ga).sub ht_gz)
    have ht_orig : Tendsto (fun i ↦ primalPairing f A (μ₀s i) (μs i) (μTs i) (μas i) (μzs i) e)
        U (𝓝 (primalPairing f A μ₀_lim μ_lim μT_lim μa_lim μz_lim e)) :=
      ht_all.congr' (hf_eq.mono fun _ h ↦ by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2])
    change primalPairing f A μ₀_lim μ_lim μT_lim μa_lim μz_lim e = ℓ e
    exact tendsto_nhds_unique ht_orig (hlim e)
  · have ht := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμa_tend)
      (BoundedContinuousFunction.const (StateSpace n) 1)
    exact (by simpa using ht : Tendsto (fun i ↦ (μaf i : Measure (StateSpace n)).real Set.univ)
      U (𝓝 ((μa_lim : Measure (StateSpace n)).real Set.univ))).congr'
      (hf_eq.mono fun _ h ↦ by rw [h.2.2.2.1])

/-- The primal image set `primalImageSet` is closed in the weak-star product topology. -/
theorem isClosed_primalImageSet {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hT : 0 ≤ T) (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) (hRball : Icc 0 T ×ˢ X ⊆ Metric.ball (0 : ℝ × StateSpace n) R) :
    IsClosed (primalImageSet R T X₀ K hX hf A) := by
  classical
  rw [isClosed_iff_ultrafilter]; rintro ⟨ℓ, r⟩ u hu_le hSu
  let S := primalImageSet R T X₀ K hX hf A
  let pick (d : WeakDual ℝ (DualPredual n A R) × ℝ) := if hd : d ∈ S then (hd.choose,
    hd.choose_spec.choose, hd.choose_spec.choose_spec.choose,
    hd.choose_spec.choose_spec.choose_spec.choose,
    hd.choose_spec.choose_spec.choose_spec.choose_spec.choose) else (0, 0, 0, 0, 0)
  have hspec_ev : ∀ᶠ d in (u : Filter _), ∃ hcone : IsPrimalCone T X X₀ K (pick d).1 (pick d).2.1
      (pick d).2.2.1 (pick d).2.2.2.1 (pick d).2.2.2.2,
      d = (primalEmbed hX hf A hcone, (pick d).2.2.2.1.real Set.univ) := by
    filter_upwards [hSu] with d hd
    have hp : pick d = (hd.choose, hd.choose_spec.choose, hd.choose_spec.choose_spec.choose,
        hd.choose_spec.choose_spec.choose_spec.choose,
        hd.choose_spec.choose_spec.choose_spec.choose_spec.choose) := by
      dsimp only [pick]; split_ifs with h'
      · rfl
      · exact (h' hd).elim
    rw [hp]; exact hd.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hlim_fst : ∀ e : DualPredual n A R, Tendsto (fun d ↦ primalPairing f A (pick d).1
      (pick d).2.1 (pick d).2.2.1 (pick d).2.2.2.1 (pick d).2.2.2.2 e) u (𝓝 (ℓ e)) := fun e ↦
    (((WeakDual.eval_continuous e).comp continuous_fst).continuousAt.tendsto.mono_left
      hu_le).congr' (hspec_ev.mono fun d ⟨hcone, hd⟩ ↦ by
        conv_lhs => rw [hd]; exact primalEmbed_apply hX hf A hcone e)
  obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, hEmbed, hμa_lim⟩ := exists_primalCone_of_tendsto hT hX hX₀
    hX₀X hK hf A hRball (hspec_ev.mono fun _ ⟨h, _⟩ ↦ h) hlim_fst
  have hr_lim : Tendsto (fun d ↦ (pick d).2.2.2.1.real Set.univ) u (𝓝 r) :=
    (continuous_snd.continuousAt.tendsto.mono_left hu_le).congr'
      (hspec_ev.mono fun _ ⟨_, hd⟩ ↦ by conv_lhs => rw [hd])
  exact ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone,
    Prod.ext hEmbed.symm (tendsto_nhds_unique hμa_lim hr_lim).symm⟩

/-- The projected primal cone `primalImageCone` is weak-star closed. -/
theorem isClosed_primalImageCone {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hT : 0 ≤ T) (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) (hRball : Icc 0 T ×ˢ X ⊆ Metric.ball (0 : ℝ × StateSpace n) R) :
    IsClosed (primalImageCone R T X₀ K hX hf A) := by
  classical
  rw [isClosed_iff_ultrafilter]; rintro ℓ u hu_le hSu
  let S := primalImageCone R T X₀ K hX hf A
  have hex_ev : ∀ φ ∈ S, ∃ μ₀ μ μ_T μ_a μ_z, ∃ hcone : IsPrimalCone T X X₀ K
      μ₀ μ μ_T μ_a μ_z, φ = primalEmbed hX hf A hcone := by
    rintro φ ⟨d, ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, rfl⟩, rfl⟩; exact ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, rfl⟩
  let pick (φ : WeakDual ℝ (DualPredual n A R)) := if hφ : φ ∈ S then let h := hex_ev φ hφ
    (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose) else (0, 0, 0, 0, 0)
  have hspec_ev : ∀ᶠ φ in (u : Filter _), ∃ hcone : IsPrimalCone T X X₀ K (pick φ).1 (pick φ).2.1
      (pick φ).2.2.1 (pick φ).2.2.2.1 (pick φ).2.2.2.2, φ = primalEmbed hX hf A hcone := by
    filter_upwards [hSu] with φ hφ; have h := hex_ev φ hφ
    have hp : pick φ = (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.choose_spec.choose) := by
      dsimp only [pick]; split_ifs with h'
      · rfl
      · exact (h' hφ).elim
    rw [hp]; exact h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hlim_ev : ∀ e : DualPredual n A R, Tendsto (fun φ ↦ primalPairing f A (pick φ).1
      (pick φ).2.1 (pick φ).2.2.1 (pick φ).2.2.2.1 (pick φ).2.2.2.2 e) u (𝓝 (ℓ e)) := fun e ↦
    ((WeakDual.eval_continuous e).continuousAt.tendsto.mono_left hu_le).congr'
      (hspec_ev.mono fun φ ⟨hcone, hφ⟩ ↦ by
        conv_lhs => rw [hφ]; exact primalEmbed_apply hX hf A hcone e)
  obtain ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, hEmbed, _⟩ := exists_primalCone_of_tendsto hT hX hX₀ hX₀X
    hK hf A hRball (hspec_ev.mono fun _ ⟨h, _⟩ ↦ h) hlim_ev
  exact ⟨(primalEmbed hX hf A hcone, μ_a.real Set.univ), ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, rfl⟩,
    hEmbed⟩

/-! ### 5. Strong Duality -/

private lemma cone_nonneg_of_strict_sep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : E →ₗ[ℝ] ℝ) (S : Set E) (hzero : (0 : E) ∈ S)
    (hcone : ∀ (t : ℝ) (x : E), 0 ≤ t → x ∈ S → t • x ∈ S)
    {u : ℝ} (hsep : ∀ x ∈ S, u < l x) : u < 0 ∧ ∀ x ∈ S, 0 ≤ l x := by
  have hu : u < 0 := by simpa using hsep 0 hzero
  refine ⟨hu, fun x hx ↦ ?_⟩; by_contra hneg; push Not at hneg
  let t : ℝ := (u - 1) / l x
  have hlt := hsep (t • x) (hcone t x (div_nonneg_of_nonpos (by linarith) hneg.le) hx)
  rw [map_smul, smul_eq_mul] at hlt
  have hval : t * l x = u - 1 := div_mul_cancel₀ (u - 1) hneg.ne; linarith

private lemma dirac_bounds_of_nonneg {n : ℕ} {R T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) (e : DualPredual n A R)
    (lam : ℝ) (hnonneg : ∀ d ∈ primalImageSet R T X₀ K hX hf A, 0 ≤ d.1 e + d.2 * lam) :
    (∀ x ∈ X₀, 0 ≤ -e.val (0, x) + e.ν + ∑ α : A, e.γ α * spaceMonomial α.1 x) ∧
      (∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f e.val z.1 z.2 ≤ 0) ∧
      (∀ z ∈ Icc 0 T ×ˢ X, 0 ≤ e.val z + e.g z.2) ∧
      (∀ x ∈ K, 0 ≤ -e.g x + lam) ∧ (∀ x ∈ X, 0 ≤ -e.g x) := by
  have hz := isPrimalCone_zero T X X₀ K
  refine ⟨fun x hx ↦ ?_, fun z hzx ↦ ?_, fun z hzx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hc : IsPrimalCone T X X₀ K (Measure.dirac x) 0 0 0 0 := ⟨supportedOn_dirac hx, hz.2⟩
    have h := hnonneg _ ⟨_, 0, 0, 0, 0, hc, rfl⟩
    dsimp only at h; rw [primalEmbed_apply, primalPairing_dirac_init] at h; simpa using h
  · have hc : IsPrimalCone T X X₀ K 0 (Measure.dirac z) 0 0 0 :=
      ⟨hz.1, supportedOn_dirac hzx, hz.2.2⟩
    have h := hnonneg _ ⟨0, _, 0, 0, 0, hc, rfl⟩
    dsimp only at h; rw [primalEmbed_apply, primalPairing_dirac_occ] at h; simpa using h
  · have hc : IsPrimalCone T X X₀ K 0 0 (Measure.dirac z) 0 0 :=
      ⟨hz.1, hz.2.1, supportedOn_dirac hzx, hz.2.2.2⟩
    have h := hnonneg _ ⟨0, 0, _, 0, 0, hc, rfl⟩
    dsimp only at h; rw [primalEmbed_apply, primalPairing_dirac_term] at h; simpa using h
  · have hc : IsPrimalCone T X X₀ K 0 0 0 (Measure.dirac x) 0 :=
      ⟨hz.1, hz.2.1, hz.2.2.1, supportedOn_dirac hx, hz.2.2.2.2⟩
    have h := hnonneg _ ⟨0, 0, 0, Measure.dirac x, 0, hc, rfl⟩
    dsimp only at h; rw [primalEmbed_apply, primalPairing_dirac_aux] at h
    simpa [measureReal_def] using h
  · have hc : IsPrimalCone T X X₀ K 0 0 0 0 (Measure.dirac x) :=
      ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, supportedOn_dirac hx⟩
    have h := hnonneg _ ⟨0, 0, 0, 0, _, hc, rfl⟩
    dsimp only at h; rw [primalEmbed_apply, primalPairing_dirac_slack] at h; simpa using h

private lemma sum_ite_mul {n : ℕ} (A : Finset (Fin n →₀ ℕ)) (s : ℝ) (γ : A → ℝ)
    (w : (Fin n →₀ ℕ) → ℝ) :
    ∑ β ∈ A, (if h : β ∈ A then -s * γ ⟨β, h⟩ else 0) * w β = -s * ∑ β : A, γ β * w β.1 := by
  rw [← Finset.sum_attach A (fun β ↦ (if h : β ∈ A then -s * γ ⟨β, h⟩ else 0) * w β),
    ← Finset.univ_eq_attach]
  simp only [Finset.coe_mem, ↓reduceDIte, mul_assoc, ← Finset.mul_sum]

/-- When the measure program is feasible, every `α` strictly above `measureProgramOpt` is
strictly above some achievable objective value of the functional program. -/
theorem strongDuality_feasible_approx {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X)
    (hK : IsCompact K) (hKX : K ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) {α : ℝ}
    (hα : measureProgramOpt T X X₀ K f A b < α) :
    ∃ c ∈ functionalProgramSet T X X₀ K f A b, c < α := by
  obtain ⟨R, _, hRball⟩ := (isCompact_Icc.prod hX).isBounded.subset_ball_lt 0 (0 : ℝ × StateSpace n)
  let S := primalImageSet R T X₀ K hX hf A
  have hnot : (bDual R A b, α) ∉ S := by
    rintro ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, heq⟩
    obtain ⟨hmeas, _⟩ := (primalEmbed_eq_bDual_iff hT hX hX₀X hf hRball hcone).mp
      (congrArg Prod.fst heq).symm
    have hle := le_csSup (measureProgramSet_bddAbove T X X₀ K f A b)
      ⟨μ₀, μ, μ_T, μ_a, hmeas, congrArg Prod.snd heq⟩
    rw [measureProgramOpt_def] at hα; linarith
  obtain ⟨L, u, hL_pt, hL_set⟩ := geometric_hahn_banach_point_closed
    (convex_primalImageSet R T X₀ K hX hX₀X hf A)
    (isClosed_primalImageSet hT hX hX₀ hX₀X hK hf A hRball) hnot
  obtain ⟨hu, hL_nonneg⟩ := cone_nonneg_of_strict_sep L.toLinearMap S
    (zero_mem_primalImageSet R T X₀ K hX hf A)
    (fun t x ht hx ↦ smul_mem_primalImageSet hX hf A ht hx) hL_set
  have hL_neg : L (bDual R A b, α) < 0 := hL_pt.trans hu; let lam : ℝ := L (0, 1)
  obtain ⟨e, he⟩ := WeakDual.exists_forall_apply_eq_apply
    (L.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ (DualPredual n A R)) ℝ))
  have hL_eq : ∀ (φ : WeakDual ℝ (DualPredual n A R)) (c : ℝ), L (φ, c) = φ e + c * lam :=
    fun φ c ↦ by
      have hsplit : (φ, c) = ContinuousLinearMap.inl ℝ _ ℝ φ + c • ((0, 1)) := by ext <;> simp
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, smul_eq_mul]; exact congrArg (· + c * lam) (he φ)
  obtain ⟨p₀, μ₀p, μp, μTp, μap, hfeasp, rfl⟩ := hne
  obtain ⟨μzp, hμzp_supp, hμzp_sum⟩ := (measure_le_iff_exists_add_supportedOn
    (supportedOn_projX hfeasp.2.2.1 hX.isClosed.measurableSet)).mp hfeasp.2.2.2.2.2
  have hcone_p : IsPrimalCone T X X₀ K μ₀p μp μTp μap μzp :=
    ⟨hfeasp.1.1, hfeasp.2.1, hfeasp.2.2.1, hfeasp.2.2.2.1, hμzp_supp⟩
  have hmem_p : (bDual R A b, μap.real Set.univ) ∈ S :=
    ⟨μ₀p, μp, μTp, μap, μzp, hcone_p, Prod.ext
      ((primalEmbed_eq_bDual_iff hT hX hX₀X hf hRball hcone_p).mpr ⟨hfeasp, hμzp_sum⟩).symm rfl⟩
  have hp₀_ge : 0 ≤ bDual R A b e + μap.real Set.univ * lam := by
    simpa [hL_eq] using hL_nonneg _ hmem_p
  have hα_lt : bDual R A b e + α * lam < 0 := by simpa [hL_eq] using hL_neg
  have hp₀_le : μap.real Set.univ ≤ measureProgramOpt T X X₀ K f A b :=
    le_csSup (measureProgramSet_bddAbove T X X₀ K f A b) ⟨μ₀p, μp, μTp, μap, hfeasp, rfl⟩
  have hlam_neg : lam < 0 := by nlinarith
  obtain ⟨h_init, h_occ, h_term, h_aux, h_slack⟩ :=
    dirac_bounds_of_nonneg hX hf A e lam fun d hd ↦ by simpa [hL_eq] using hL_nonneg d hd
  let s : ℝ := (-lam)⁻¹; have hs_pos : 0 < s := inv_pos.mpr (neg_pos.mpr hlam_neg)
  have hs_mul : s * (-lam) = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr hlam_neg.ne)
  let ω : ℝ × StateSpace n → ℝ := fun z ↦ s * e.val z; let ν' : ℝ := -s * e.ν
  let γ' : (Fin n →₀ ℕ) → ℝ := fun β ↦ if h : β ∈ A then -s * e.γ ⟨β, h⟩ else 0
  refine ⟨functionalObj A b γ' ν', ⟨ω, γ', ν', ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · exact contDiff_const.mul (mem_C1CompactSubmodule_iff.mp e.mem).1
  · intro z hz; have h1 := h_term z ⟨hz.1, hKX hz.2⟩; have h2 := h_aux z.2 hz.2
    simpa [ω, hs_mul] using mul_le_mul_of_nonneg_left (by linarith : -lam ≤ e.val z) hs_pos.le
  · intro z hz; exact mul_nonneg hs_pos.le (by linarith [h_term z hz, h_slack z.2 hz.2])
  · intro z hz; rw [show lieDeriv f ω z.1 z.2 = s * lieDeriv f e.val z.1 z.2 from
      lieDeriv_smul f s e.val z.1 z.2]
    exact mul_nonpos_of_nonneg_of_nonpos hs_pos.le (h_occ z hz)
  · intro x hx; rw [sum_ite_mul A s e.γ (fun β ↦ spaceMonomial β x)]
    have hmul := mul_nonneg hs_pos.le (h_init x hx); dsimp only [ω, ν']; linarith
  · simp only [functionalObj_apply]; rw [sum_ite_mul A s e.γ b]
    have hmul := mul_lt_mul_of_pos_left (by linarith : bDual R A b e < (-lam) * α) hs_pos
    rw [← mul_assoc, hs_mul, one_mul, bDual_apply] at hmul; dsimp only [ν']; linarith

/-- When the measure program is infeasible, the functional dual program is unbounded below. -/
theorem strongDuality_infeasible_unbounded {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X)
    (hK : IsCompact K) (hKX : K ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hnne : ¬(measureProgramSet T X X₀ K f A b).Nonempty) (M : ℝ) :
    ∃ c ∈ functionalProgramSet T X X₀ K f A b, c < M := by
  obtain ⟨R, _, hRball⟩ := (isCompact_Icc.prod hX).isBounded.subset_ball_lt 0 (0 : ℝ × StateSpace n)
  let S₀ := primalImageCone R T X₀ K hX hf A
  have hnot : bDual R A b ∉ S₀ := by
    rintro ⟨d, ⟨μ₀, μ, μ_T, μ_a, μ_z, hcone, rfl⟩, heq⟩
    obtain ⟨hmeas, _⟩ := (primalEmbed_eq_bDual_iff hT hX hX₀X hf hRball hcone).mp heq
    exact hnne ⟨μ_a.real Set.univ, μ₀, μ, μ_T, μ_a, hmeas, rfl⟩
  obtain ⟨l, u, hl_pt, hl_set⟩ := geometric_hahn_banach_point_closed
    (convex_primalImageCone R T X₀ K hX hX₀X hf A)
    (isClosed_primalImageCone hT hX hX₀ hX₀X hK hf A hRball) hnot
  obtain ⟨hu, hl_nonneg⟩ := cone_nonneg_of_strict_sep l.toLinearMap S₀
    (zero_mem_primalImageCone R T X₀ K hX hf A)
    (fun t φ ht hφ ↦ smul_mem_primalImageCone hX hf A ht hφ) hl_set
  obtain ⟨e, he⟩ := WeakDual.exists_forall_apply_eq_apply l
  have hb_neg : bDual R A b e < 0 := by simpa [he] using hl_pt.trans hu
  obtain ⟨h_init, h_occ, h_term, _, h_slack⟩ := dirac_bounds_of_nonneg hX hf A e 0 fun d hd ↦ by
    simpa [he] using hl_nonneg d.1 ⟨d, hd, rfl⟩
  let δ : ℝ := -(bDual R A b e); have hδ_pos : 0 < δ := neg_pos.mpr hb_neg
  let t : ℝ := max 1 ((1 - M) / δ + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ω : ℝ × StateSpace n → ℝ := fun z ↦ 1 + t * e.val z; let ν' : ℝ := -t * e.ν - 1
  let γ' : (Fin n →₀ ℕ) → ℝ := fun β ↦ if h : β ∈ A then -t * e.γ ⟨β, h⟩ else 0
  refine ⟨functionalObj A b γ' ν', ⟨ω, γ', ν', ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (mem_C1CompactSubmodule_iff.mp e.mem).1)
  · intro z hz; exact le_add_of_nonneg_right (mul_nonneg ht_pos.le
      (by linarith [h_term z ⟨hz.1, hKX hz.2⟩, h_slack z.2 (hKX hz.2)]))
  · intro z hz; exact add_nonneg zero_le_one (mul_nonneg ht_pos.le
      (by linarith [h_term z hz, h_slack z.2 hz.2]))
  · intro z hz
    have hcd1 : ContDiff ℝ 1 (fun _ : ℝ × StateSpace n ↦ (1 : ℝ)) := contDiff_const
    have hcdt : ContDiff ℝ 1 (t • e.val) := (mem_C1CompactSubmodule_iff.mp e.mem).1.const_smul t
    rw [show lieDeriv f ω z.1 z.2 = t * lieDeriv f e.val z.1 z.2 by
      change lieDeriv f ((fun _ ↦ (1 : ℝ)) + t • e.val) z.1 z.2 = _
      rw [lieDeriv_add f (hcd1.differentiable one_ne_zero z) (hcdt.differentiable one_ne_zero z),
        lieDeriv_const, zero_add, lieDeriv_smul]]
    exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (h_occ z hz)
  · intro x hx; rw [sum_ite_mul A t e.γ (fun β ↦ spaceMonomial β x)]
    have hmul := mul_nonneg ht_pos.le (h_init x hx); dsimp only [ω, ν']; linarith
  · simp only [functionalObj_apply]; rw [sum_ite_mul A t e.γ b]
    have hmul : 1 - M < t * δ :=
      (div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    dsimp only [ν', δ] at hmul ⊢; rw [bDual_apply] at hmul; linarith

/-- Unconditional strong duality in `EReal` (`P* = D*`). -/
theorem measureProgramOptEReal_eq_functionalProgramOptEReal {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X)
    (hK : IsCompact K) (hKX : K ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    measureProgramOptEReal T X X₀ K f A b = functionalProgramOptEReal T X X₀ K f A b := by
  refine le_antisymm (measureProgramOptEReal_le_functionalProgramOptEReal hX hX₀X hf A b) ?_
  by_cases hne : (measureProgramSet T X X₀ K f A b).Nonempty
  · rw [measureProgramOptEReal_eq_coe hne, functionalProgramOptEReal_eq_coe hX hX₀X hf hne,
      EReal.coe_le_coe_iff]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨c, hc, hlt⟩ := strongDuality_feasible_approx hT hX hX₀ hX₀X hK hKX hf hne
      (α := measureProgramOpt T X X₀ K f A b + ε) (by linarith)
    exact (csInf_le (functionalProgramSet_bddBelow_of_measure hX hX₀X hf hne) hc).trans_lt hlt
  · have hbot : functionalProgramOptEReal T X X₀ K f A b = ⊥ := by
      rw [eq_bot_iff, ← not_lt]; intro hgt
      obtain ⟨M, hM⟩ : ∃ M : ℝ, (M : EReal) < functionalProgramOptEReal T X X₀ K f A b := by
        rcases eq_or_ne (functionalProgramOptEReal T X X₀ K f A b) ⊤ with htop | hntop
        · exact ⟨0, by rw [htop]; exact EReal.coe_lt_top 0⟩
        · refine ⟨(functionalProgramOptEReal T X X₀ K f A b).toReal - 1, ?_⟩
          conv_rhs => rw [← EReal.coe_toReal hntop (ne_of_gt hgt)]
          exact EReal.coe_lt_coe_iff.mpr (sub_one_lt _)
      obtain ⟨c, hc, hlt⟩ := strongDuality_infeasible_unbounded hT hX hX₀ hX₀X hK hKX hf hne M
      have hle : functionalProgramOptEReal T X X₀ K f A b ≤ (c : EReal) := sInf_le ⟨c, hc, rfl⟩
      exact (EReal.coe_lt_coe_iff.mp (hM.trans_le hle)).not_ge hlt.le
    rw [hbot]; exact bot_le

/-- Strong duality in `ℝ` (`P* = D*`) when the measure program is feasible. -/
theorem measureProgramOpt_eq_functionalProgramOpt {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X)
    (hK : IsCompact K) (hKX : K ⊆ X) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    (hne : (measureProgramSet T X X₀ K f A b).Nonempty) :
    measureProgramOpt T X X₀ K f A b = functionalProgramOpt T X X₀ K f A b := by
  have h := measureProgramOptEReal_eq_functionalProgramOptEReal hT hX hX₀ hX₀X hK hKX hf A b
  rw [measureProgramOptEReal_eq_coe hne, functionalProgramOptEReal_eq_coe hX hX₀X hf hne] at h
  exact EReal.coe_injective h

end

end Papers.arxiv_2608_20121
