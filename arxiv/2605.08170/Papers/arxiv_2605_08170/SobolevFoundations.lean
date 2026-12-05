module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Hilbert Sobolev Spaces and Multi-Index Weak Derivatives

This module formalizes the foundational spaces and weak-derivative definitions of Section 2.1 and
Appendix A.2–A.4 (`main.tex:123-143, 884-924`) of Nicole Hao, *Quantitative Sobolev Approximation
Bounds for Neural Operators with Empirical Validation on Burgers' Equation* (`arXiv:2605.08170v2`)
under standard Lean axioms:

* Square-integrable functions `L²(Ω)` and inner product `⟪f, g⟫ = ∫ x in Ω, f x * g x`.
* Multi-index weak partial derivatives `∂^α f` defined via integration by parts against smooth
  compactly supported test functions.
* Hilbert Sobolev spaces `H^s(Ω)` (`HilbertSobolevSpace Ω s`) equipped with the exact inner
  product `⟪f, g⟫_{H^s(Ω)} = ∑_{|α| ≤ s} ∫ x in Ω, ∂^α f x * ∂^α g x` and norm
  `‖f‖_{H^s(Ω)} = (∑_{|α| ≤ s} ∫ x in Ω, |∂^α f x|^2)^{1/2}`,
  together with the continuous order-lowering embedding `sobolevEmbedL : H^s(Ω) →L[ℝ] H^t(Ω)`
  (`t ≤ s`).

## Main declarations

* `Papers.arxiv_2605_08170.MultiIndex`, `MultiIndexLe`, `iteratedPartialDeriv`: multi-indices
  and iterated coordinate partial derivatives on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2605_08170.HasMultiIndexWeakDeriv`: multi-index weak partial derivative
  predicate on an open set `Ω`.
* `Papers.arxiv_2605_08170.l2_inner_eq_integral`: exact integral formula for `L²(Ω)` inner
  products.
* `Papers.arxiv_2605_08170.HilbertSobolevSpace`: the separable real Hilbert Sobolev space
  `H^s(Ω)` of order `s : ℕ`.
* `Papers.arxiv_2605_08170.sobolevEmbedL`: continuous restriction `H^s(Ω) →L[ℝ] H^t(Ω)` for
  `t ≤ s`.

## Source correspondence

* Appendix A.2–A.4 (, , ,
  `main.tex:884-924`): `HilbertSobolevSpace`, `HasMultiIndexWeakDeriv`, `l2_inner_eq_integral`.
* Section 2.1 (`Problem Setup`, `main.tex:123-143`): `HilbertSobolevSpace`,
  `HilbertSobolevSpace.norm_sq_eq_sum_integral`, `sobolevEmbedL`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: `L²(Ω)` Inner Product and Multi-Index Weak Derivatives -/

section WeakDerivatives

variable {d : ℕ}

/-- A multi-index `α = (α_1, ..., α_d) ∈ ℕ^d` in `d` spatial dimensions. -/
abbrev MultiIndex (d : ℕ) := Fin d → ℕ

/-- The total order `|α| = ∑_{i=1}^d α_i` of a multi-index `α : MultiIndex d`. -/
def multiIndexOrder (α : MultiIndex d) : ℕ := ∑ i : Fin d, α i

theorem multiIndexOrder_def (α : MultiIndex d) :
    multiIndexOrder α = ∑ i : Fin d, α i := by rfl

@[simp]
lemma multiIndexOrder_zero : multiIndexOrder (0 : MultiIndex d) = 0 := by
  simp [multiIndexOrder]

@[simp]
lemma multiIndexOrder_single (i : Fin d) :
    multiIndexOrder (Pi.single i 1 : MultiIndex d) = 1 := by
  simp [multiIndexOrder]

/-- The subtype of multi-indices `α : MultiIndex d` of order `|α| ≤ s`. -/
abbrev MultiIndexLe (d s : ℕ) := { α : MultiIndex d // multiIndexOrder α ≤ s }

/-- Finiteness instance for `MultiIndexLe d s`. -/
scoped instance instFintypeMultiIndexLe (d s : ℕ) : Fintype (MultiIndexLe d s) :=
  Fintype.ofEquiv { f : Fin d → Fin (s + 1) // multiIndexOrder (fun i ↦ (f i).val) ≤ s }
    { toFun := fun f ↦ ⟨fun i ↦ (f.1 i).val, f.2⟩
      invFun := fun α ↦
        ⟨fun i ↦ ⟨α.1 i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α.1 j)) (Finset.mem_univ i)).trans
            (by simpa [multiIndexOrder] using α.2))⟩,
          α.2⟩
      left_inv := fun f ↦ by ext i; rfl
      right_inv := fun α ↦ by ext i; rfl }

/-- The zero multi-index viewed in `MultiIndexLe d s`. -/
def zeroMultiIndexLe (d s : ℕ) : MultiIndexLe d s :=
  ⟨0, by simp⟩

@[simp]
lemma zeroMultiIndexLe_val (d s : ℕ) : (zeroMultiIndexLe d s).1 = 0 := by rfl

/-- Iterate the `i`-th coordinate directional derivative `k` times on `φ : E → ℝ`. -/
def iterCoordDeriv (i : Fin d) :
    ℕ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)
  | 0, φ => φ
  | k + 1, φ =>
      iterCoordDeriv i k (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single i (1 : ℝ)))

@[simp]
lemma iterCoordDeriv_zero (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    iterCoordDeriv i 0 φ = φ := by rfl

@[simp]
lemma iterCoordDeriv_succ (i : Fin d) (k : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    iterCoordDeriv i (k + 1) φ =
      iterCoordDeriv i k (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) := by rfl

/-- The iterated coordinate partial derivative `∂^α φ` of order `α : MultiIndex d`. -/
def iteratedPartialDeriv (α : MultiIndex d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (Finset.univ.sort (· ≤ ·)).foldl (fun acc i ↦ iterCoordDeriv i (α i) acc) φ

theorem iteratedPartialDeriv_def (α : MultiIndex d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    iteratedPartialDeriv α φ =
      (Finset.univ.sort (· ≤ ·)).foldl (fun acc i ↦ iterCoordDeriv i (α i) acc) φ := by rfl

@[simp]
lemma iteratedPartialDeriv_zero (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    iteratedPartialDeriv (0 : MultiIndex d) φ = φ := by
  have hfold : ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      l.foldl (fun acc i ↦ iterCoordDeriv i ((0 : MultiIndex d) i) acc) g = g := by
    intro l
    induction l with
    | nil => intro g; rfl
    | cons i tl ih =>
        intro g
        simp only [List.foldl_cons, iterCoordDeriv]
        exact ih g
  exact hfold _ φ

private lemma notMem_tsupport_zero {E : Type*} [TopologicalSpace E] {f : E → ℝ} {x : E}
    (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra h0
  exact hx (subset_tsupport f h0)

private lemma contDiff_iterCoordDeriv (i : Fin d) :
    ∀ (k : ℕ) {h : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iterCoordDeriv i k h)
  | 0, _, hh => hh
  | k + 1, h, hh => by
      apply contDiff_iterCoordDeriv i k
      have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x ↦ fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ))) :=
        (hh.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
      have heq : (fun x ↦ lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ))) =
          fun x ↦ fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ)) := by
        ext x
        exact (hh.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
      rwa [heq]

private lemma contDiff_iteratedPartialDeriv (α : MultiIndex d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedPartialDeriv α φ) := by
  have hfold : ∀ (l : List (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (l.foldl (fun acc i ↦ iterCoordDeriv i (α i) acc) g) := by
    intro l
    induction l with
    | nil => intro g hg; exact hg
    | cons i tl ih => intro g hg; exact ih (contDiff_iterCoordDeriv i (α i) hg)
  exact hfold _ hφ

private lemma tsupport_iterCoordDeriv_subset (i : Fin d) :
    ∀ (k : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport (iterCoordDeriv i k h) ⊆ tsupport h
  | 0, _ => Subset.rfl
  | k + 1, h => by
      refine (tsupport_iterCoordDeriv_subset i k _).trans ?_
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport h)
      by_contra hnx
      have hopen : IsOpen (tsupport h)ᶜ := (isClosed_tsupport h).isOpen_compl
      have hzero : EqOn h 0 (tsupport h)ᶜ := fun _ hy ↦ notMem_tsupport_zero hy
      have hderiv : lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
        rw [Filter.EventuallyEq.lineDeriv_eq
          (Filter.eventuallyEq_of_mem (hopen.mem_nhds hnx) hzero)]
        simp [lineDeriv]
      exact hx hderiv

private lemma tsupport_iteratedPartialDeriv_subset (α : MultiIndex d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (iteratedPartialDeriv α φ) ⊆ tsupport φ := by
  have hfold : ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport (l.foldl (fun acc i ↦ iterCoordDeriv i (α i) acc) g) ⊆ tsupport g := by
    intro l
    induction l with
    | nil => intro g; exact Subset.rfl
    | cons i tl ih =>
        intro g
        exact (ih _).trans (tsupport_iterCoordDeriv_subset i (α i) g)
  exact hfold _ φ

private lemma hasCompactSupport_iteratedPartialDeriv (α : MultiIndex d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (iteratedPartialDeriv α φ) :=
  IsCompact.of_isClosed_subset hφ.isCompact (isClosed_tsupport _)
    (tsupport_iteratedPartialDeriv_subset α φ)

private lemma integrable_mul_of_locallyIntegrableOn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    Integrable (fun x ↦ u x * ψ x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have h1 : IntegrableOn u (tsupport ψ) volume :=
    hu.integrableOn_compact_subset hψ_sub hψs.isCompact
  rcases hψs.isCompact.bddAbove_image hψc.continuousOn.norm with ⟨C, hC⟩
  have h2 : IntegrableOn (fun x ↦ u x * ψ x) (tsupport ψ) volume := by
    refine Integrable.mono' (h1.norm.const_mul (max C 0))
      (h1.aestronglyMeasurable.mul hψc.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    by_cases hx : x ∈ tsupport ψ
    · have hle : ‖ψ x‖ ≤ max C 0 := (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    · have hzero : ψ x = 0 := notMem_tsupport_zero hx
      rw [hzero, norm_zero, mul_zero]
      positivity
  have hsupp : Function.support (fun x ↦ u x * ψ x) ⊆ tsupport ψ := by
    intro x hx
    by_contra hnx
    have hzero : ψ x = 0 := notMem_tsupport_zero hnx
    exact hx (by simp [hzero])
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp h2).integrableOn

/-- **Weak Multi-Index Derivative**: on an open set `Ω ⊆ ℝ^d`, `w` is the
`α`-th weak partial derivative of `u` if both are locally integrable on `Ω` and satisfy
`∫_Ω u(x) ∂^α φ(x) dx = (-1)^{|α|} ∫_Ω w(x) φ(x) dx` for all test functions `φ ∈ 𝓓(Ω, ℝ)`. -/
def HasMultiIndexWeakDeriv (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α : MultiIndex d)
    (u w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    LocallyIntegrableOn w Ω volume ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u x * iteratedPartialDeriv α (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      (-1 : ℝ) ^ multiIndexOrder α *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x

theorem hasMultiIndexWeakDeriv_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α : MultiIndex d} {u w : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasMultiIndexWeakDeriv Ω α u w ↔
      LocallyIntegrableOn u Ω volume ∧
        LocallyIntegrableOn w Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            u x * iteratedPartialDeriv α (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
          (-1 : ℝ) ^ multiIndexOrder α *
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              w x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
  Iff.rfl

/-- Every locally integrable function is its own zero-order weak partial derivative. -/
lemma hasMultiIndexWeakDeriv_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LocallyIntegrableOn u Ω volume) :
    HasMultiIndexWeakDeriv Ω 0 u u := by
  refine ⟨hu, hu, fun φ ↦ ?_⟩
  simp

/-- Weak partial derivatives are additive. -/
lemma hasMultiIndexWeakDeriv_add {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : MultiIndex d}
    {u₁ u₂ w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : HasMultiIndexWeakDeriv Ω α u₁ w₁) (h₂ : HasMultiIndexWeakDeriv Ω α u₂ w₂) :
    HasMultiIndexWeakDeriv Ω α (u₁ + u₂) (w₁ + w₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ ↦ ?_⟩
  have hψc := (contDiff_iteratedPartialDeriv α φ.contDiff).continuous
  have hψs := hasCompactSupport_iteratedPartialDeriv α φ.hasCompactSupport
  have hψ_sub := (tsupport_iteratedPartialDeriv_subset α (φ : _ → ℝ)).trans φ.tsupport_subset
  have hint_u₁ := integrable_mul_of_locallyIntegrableOn h₁.1 hψc hψs hψ_sub
  have hint_u₂ := integrable_mul_of_locallyIntegrableOn h₂.1 hψc hψs hψ_sub
  have hint_w₁ := integrable_mul_of_locallyIntegrableOn h₁.2.1 φ.continuous
    φ.hasCompactSupport φ.tsupport_subset
  have hint_w₂ := integrable_mul_of_locallyIntegrableOn h₂.2.1 φ.continuous
    φ.hasCompactSupport φ.tsupport_subset
  have hl : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (u₁ + u₂) x * iteratedPartialDeriv α (φ : _ → ℝ) x =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u₁ x * iteratedPartialDeriv α (φ : _ → ℝ) x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u₂ x * iteratedPartialDeriv α (φ : _ → ℝ) x) := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add hint_u₁ hint_u₂
  have hr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (w₁ + w₂) x * (φ : _ → ℝ) x =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w₁ x * (φ : _ → ℝ) x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w₂ x * (φ : _ → ℝ) x) := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add hint_w₁ hint_w₂
  rw [hl, hr, h₁.2.2 φ, h₂.2.2 φ, mul_add]

/-- Weak partial derivatives commute with scalar multiplication. -/
lemma hasMultiIndexWeakDeriv_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : MultiIndex d}
    {u w : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (h : HasMultiIndexWeakDeriv Ω α u w) :
    HasMultiIndexWeakDeriv Ω α (c • u) (c • w) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ ↦ ?_⟩
  have hcu : (fun x ↦ (c • u) x * iteratedPartialDeriv α (φ : _ → ℝ) x) =
      fun x ↦ c * (u x * iteratedPartialDeriv α (φ : _ → ℝ) x) := by
    ext x; simp [mul_assoc]
  have hcw : (fun x ↦ (c • w) x * (φ : _ → ℝ) x) =
      fun x ↦ c * (w x * (φ : _ → ℝ) x) := by
    ext x; simp [mul_assoc]
  rw [hcu, integral_const_mul, hcw, integral_const_mul, h.2.2 φ]
  ring

/-- **Square-Integrable Inner Product**: in `L²(Ω)`, the inner product
satisfies `⟪f, g⟫ = ∫ x in Ω, f x * g x`. -/
theorem l2_inner_eq_integral {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪f, g⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [mul_comm]

/-! ### Section 2: Hilbert Sobolev Spaces `H^s(Ω)` -/

/-- Ambient `L²`-jet space `∏_{|α| ≤ s} L²(Ω)` carrying the Hilbert inner product
`⟪u, v⟫ = ∑_{|α| ≤ s} ⟪u_α, v_α⟫_{L²(Ω)}`. -/
abbrev SobolevJetAmbient (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :=
  PiLp 2 (fun _ : MultiIndexLe d s ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

private lemma locallyIntegrableOn_of_memLp_two {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    LocallyIntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℝ) Ω volume := by
  intro x hx
  rcases Metric.isOpen_iff.mp Ω.isOpen x hx with ⟨r, hr, hball⟩
  have hmem : Metric.closedBall x (r / 2) ∈ 𝓝[Ω] x :=
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr))
  have hsub : Metric.closedBall x (r / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hfin : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (Metric.closedBall x (r / 2)) < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
      (Metric.closedBall x (r / 2))) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin⟩
  have hint_res : IntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (Metric.closedBall x (r / 2)) (volume.restrict Ω) :=
    ((Lp.memLp u).restrict (Metric.closedBall x (r / 2))).integrable one_le_two
  have hint : IntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (Metric.closedBall x (r / 2)) volume := by
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset hsub] at hint_res
  exact ⟨Metric.closedBall x (r / 2), hmem, hint⟩

/-- The weak-derivative graph submodule cutting out `H^s(Ω)` inside `SobolevJetAmbient Ω s`. -/
def hilbertSobolevSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    Submodule ℝ (SobolevJetAmbient Ω s) where
  carrier := { u | ∀ α : MultiIndexLe d s,
    HasMultiIndexWeakDeriv Ω α.1 (u (zeroMultiIndexLe d s)) (u α) }
  zero_mem' α := by
    refine ⟨locallyIntegrableOn_of_memLp_two 0, locallyIntegrableOn_of_memLp_two 0, fun φ ↦ ?_⟩
    have h0 : ((0 : SobolevJetAmbient Ω s) α :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] 0 :=
      Lp.coeFn_zero _ _ _
    have h0' : ((0 : SobolevJetAmbient Ω s) (zeroMultiIndexLe d s) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] 0 :=
      Lp.coeFn_zero _ _ _
    have hl : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((0 : SobolevJetAmbient Ω s) (zeroMultiIndexLe d s) : EuclideanSpace ℝ (Fin d) → ℝ) x *
          iteratedPartialDeriv α.1 (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0'] with x hx
      rw [hx]; simp
    have hr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((0 : SobolevJetAmbient Ω s) α : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx
      rw [hx]; simp
    rw [hl, hr, mul_zero]
  add_mem' {u v} hu hv α := by
    have hsum : HasMultiIndexWeakDeriv Ω α.1
        ((u (zeroMultiIndexLe d s) : _ → ℝ) + (v (zeroMultiIndexLe d s) : _ → ℝ))
        ((u α : _ → ℝ) + (v α : _ → ℝ)) :=
      hasMultiIndexWeakDeriv_add (hu α) (hv α)
    refine ⟨locallyIntegrableOn_of_memLp_two _, locallyIntegrableOn_of_memLp_two _, fun φ ↦ ?_⟩
    have hae0 : ((u + v) (zeroMultiIndexLe d s) : _ → ℝ) =ᵐ[volume.restrict Ω]
        (u (zeroMultiIndexLe d s) : _ → ℝ) + (v (zeroMultiIndexLe d s) : _ → ℝ) :=
      Lp.coeFn_add _ _
    have haeα : ((u + v) α : _ → ℝ) =ᵐ[volume.restrict Ω]
        (u α : _ → ℝ) + (v α : _ → ℝ) :=
      Lp.coeFn_add _ _
    have hl : ∫ x in (Ω : Set _), ((u + v) (zeroMultiIndexLe d s) : _ → ℝ) x *
          iteratedPartialDeriv α.1 (φ : _ → ℝ) x =
        ∫ x in (Ω : Set _), ((u (zeroMultiIndexLe d s) : _ → ℝ) +
          (v (zeroMultiIndexLe d s) : _ → ℝ)) x * iteratedPartialDeriv α.1 (φ : _ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [hae0] with x hx
      rw [hx]
    have hr : ∫ x in (Ω : Set _), ((u + v) α : _ → ℝ) x * (φ : _ → ℝ) x =
        ∫ x in (Ω : Set _), ((u α : _ → ℝ) + (v α : _ → ℝ)) x * (φ : _ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [haeα] with x hx
      rw [hx]
    rw [hl, hr]
    exact hsum.2.2 φ
  smul_mem' c {u} hu α := by
    have hsm : HasMultiIndexWeakDeriv Ω α.1
        (c • (u (zeroMultiIndexLe d s) : _ → ℝ)) (c • (u α : _ → ℝ)) :=
      hasMultiIndexWeakDeriv_smul c (hu α)
    refine ⟨locallyIntegrableOn_of_memLp_two _, locallyIntegrableOn_of_memLp_two _, fun φ ↦ ?_⟩
    have hae0 : ((c • u) (zeroMultiIndexLe d s) : _ → ℝ) =ᵐ[volume.restrict Ω]
        c • (u (zeroMultiIndexLe d s) : _ → ℝ) :=
      Lp.coeFn_smul _ _
    have haeα : ((c • u) α : _ → ℝ) =ᵐ[volume.restrict Ω] c • (u α : _ → ℝ) :=
      Lp.coeFn_smul _ _
    have hl : ∫ x in (Ω : Set _), ((c • u) (zeroMultiIndexLe d s) : _ → ℝ) x *
          iteratedPartialDeriv α.1 (φ : _ → ℝ) x =
        ∫ x in (Ω : Set _), (c • (u (zeroMultiIndexLe d s) : _ → ℝ)) x *
          iteratedPartialDeriv α.1 (φ : _ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [hae0] with x hx
      rw [hx]
    have hr : ∫ x in (Ω : Set _), ((c • u) α : _ → ℝ) x * (φ : _ → ℝ) x =
        ∫ x in (Ω : Set _), (c • (u α : _ → ℝ)) x * (φ : _ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [haeα] with x hx
      rw [hx]
    rw [hl, hr]
    exact hsm.2.2 φ

private def testFunToLp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (hψc.memLp_of_hasCompactSupport hψs).toLp ψ

private lemma integral_mul_eq_l2_inner {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), v x * ψ x =
      ⟪v, testFunToLp hψc hψs⟫_ℝ := by
  rw [l2_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(hψc.memLp_of_hasCompactSupport hψs).coeFn_toLp] with x hx
  rw [testFunToLp, hx]

/-- `hilbertSobolevSubmodule Ω s` is closed in `SobolevJetAmbient Ω s`, so `H^s(Ω)` is a
complete separable real Hilbert space. -/
theorem isClosed_hilbertSobolevSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    IsClosed (hilbertSobolevSubmodule Ω s : Set (SobolevJetAmbient Ω s)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u_seq u hu_seq hu_lim α
  refine ⟨locallyIntegrableOn_of_memLp_two _, locallyIntegrableOn_of_memLp_two _, fun φ ↦ ?_⟩
  have hψc := (contDiff_iteratedPartialDeriv α.1 φ.contDiff).continuous
  have hψs := hasCompactSupport_iteratedPartialDeriv α.1 φ.hasCompactSupport
  have hlim0 : Tendsto (fun n ↦ u_seq n (zeroMultiIndexLe d s)) atTop
      (𝓝 (u (zeroMultiIndexLe d s))) :=
    (PiLp.continuous_apply 2 _ (zeroMultiIndexLe d s)).continuousAt.tendsto.comp hu_lim
  have hlimα : Tendsto (fun n ↦ u_seq n α) atTop (𝓝 (u α)) :=
    (PiLp.continuous_apply 2 _ α).continuousAt.tendsto.comp hu_lim
  have hcont_l : Continuous (fun v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ↦
      ⟪v, testFunToLp hψc hψs⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hcont_r : Continuous (fun v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ↦
      (-1 : ℝ) ^ multiIndexOrder α.1 * ⟪v, testFunToLp φ.continuous φ.hasCompactSupport⟫_ℝ) :=
    continuous_const.mul (continuous_id.inner continuous_const)
  have hseq_eq : ∀ n,
      ⟪u_seq n (zeroMultiIndexLe d s), testFunToLp hψc hψs⟫_ℝ =
      (-1 : ℝ) ^ multiIndexOrder α.1 *
        ⟪u_seq n α, testFunToLp φ.continuous φ.hasCompactSupport⟫_ℝ := fun n ↦ by
    rw [← integral_mul_eq_l2_inner, ← integral_mul_eq_l2_inner]
    exact (hu_seq n α).2.2 φ
  have hlhs := (hcont_l.continuousAt.tendsto.comp hlim0).congr fun n ↦ hseq_eq n
  have hrhs := hcont_r.continuousAt.tendsto.comp hlimα
  rw [integral_mul_eq_l2_inner _ hψc hψs,
    integral_mul_eq_l2_inner _ φ.continuous φ.hasCompactSupport]
  exact tendsto_nhds_unique hlhs hrhs

/-- **Hilbert Sobolev Space `H^s(Ω)`**: functions `f ∈ L²(Ω)` whose
weak partial derivatives `∂^α f` belong to `L²(Ω)` for all multi-indices `|α| ≤ s`. -/
def HilbertSobolevSpace (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) : Type :=
  ↥(hilbertSobolevSubmodule Ω s)

/-- Normed additive commutative group structure on `HilbertSobolevSpace Ω s`. -/
scoped instance instNormedAddCommGroupHilbertSobolevSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    NormedAddCommGroup (HilbertSobolevSpace Ω s) :=
  inferInstanceAs (NormedAddCommGroup ↥(hilbertSobolevSubmodule Ω s))

/-- Real inner-product space structure on `HilbertSobolevSpace Ω s`. -/
scoped instance instInnerProductSpaceHilbertSobolevSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    InnerProductSpace ℝ (HilbertSobolevSpace Ω s) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(hilbertSobolevSubmodule Ω s))

/-- Completeness of `HilbertSobolevSpace Ω s` as a closed subspace of `SobolevJetAmbient Ω s`. -/
scoped instance instCompleteSpaceHilbertSobolevSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    CompleteSpace (HilbertSobolevSpace Ω s) :=
  (isClosed_hilbertSobolevSubmodule Ω s).completeSpace_coe

/-- Separability of `HilbertSobolevSpace Ω s`. -/
scoped instance instSeparableSpaceHilbertSobolevSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    SeparableSpace (HilbertSobolevSpace Ω s) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have hsc_lp : SecondCountableTopology
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    MeasureTheory.Lp.SecondCountableTopology
  let e := PiLp.homeomorph 2 (fun _ : MultiIndexLe d s ↦
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  have hsc : SecondCountableTopology (SobolevJetAmbient Ω s) :=
    e.isInducing.secondCountableTopology
  have hsc_sub : SecondCountableTopology ↥(hilbertSobolevSubmodule Ω s) :=
    Subtype.secondCountableTopology _
  exact inferInstanceAs (SeparableSpace ↥(hilbertSobolevSubmodule Ω s))

/-- The underlying `L²(Ω)` function of `f ∈ H^s(Ω)`. -/
def HilbertSobolevSpace.value {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (f : HilbertSobolevSpace Ω s) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  f.1 (zeroMultiIndexLe d s)

/-- The `α`-th weak partial derivative `∂^α f ∈ L²(Ω)` of `f ∈ H^s(Ω)` for `|α| ≤ s`. -/
def HilbertSobolevSpace.weakDeriv {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (f : HilbertSobolevSpace Ω s) (α : MultiIndexLe d s) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  f.1 α

@[simp]
lemma HilbertSobolevSpace.weakDeriv_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (f : HilbertSobolevSpace Ω s) :
    f.weakDeriv (zeroMultiIndexLe d s) = f.value := by
  unfold HilbertSobolevSpace.weakDeriv HilbertSobolevSpace.value
  rfl

/-- Extensionality for `HilbertSobolevSpace Ω s`: elements with equal weak partial derivatives up
to order `s` are equal. -/
@[ext]
theorem HilbertSobolevSpace.ext {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    {f g : HilbertSobolevSpace Ω s}
    (h : ∀ α : MultiIndexLe d s, f.weakDeriv α = g.weakDeriv α) : f = g := by
  apply Subtype.ext
  apply PiLp.ext
  intro α
  exact h α

/-- **Sobolev Inner Product**:
`⟪f, g⟫_{H^s(Ω)} = ∑_{|α| ≤ s} ∫_Ω ∂^α f(x) ∂^α g(x) dx`. -/
theorem HilbertSobolevSpace.inner_eq_sum_integral
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ} (f g : HilbertSobolevSpace Ω s) :
    ⟪f, g⟫_ℝ = ∑ α : MultiIndexLe d s,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f.weakDeriv α x * g.weakDeriv α x := by
  change ⟪f.1, g.1⟫_ℝ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [l2_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards with x
  unfold HilbertSobolevSpace.weakDeriv
  ring

/-- **Sobolev Norm Squared (, Section 2.1)**:
`‖f‖_{H^s(Ω)}^2 = ∑_{|α| ≤ s} ∫_Ω |∂^α f(x)|^2 dx`. -/
theorem HilbertSobolevSpace.norm_sq_eq_sum_integral
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ} (f : HilbertSobolevSpace Ω s) :
    ‖f‖ ^ 2 = ∑ α : MultiIndexLe d s,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (f.weakDeriv α x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, HilbertSobolevSpace.inner_eq_sum_integral]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  refine integral_congr_ae ?_
  filter_upwards with x
  ring

/-- Continuous Sobolev embedding `H^s(Ω) →L[ℝ] H^t(Ω)` for `t ≤ s`. -/
def sobolevEmbedL {Ω : Opens (EuclideanSpace ℝ (Fin d))} {t s : ℕ} (hts : t ≤ s) :
    HilbertSobolevSpace Ω s →L[ℝ] HilbertSobolevSpace Ω t :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (⟨WithLp.toLp 2 (fun α : MultiIndexLe d t ↦ f.weakDeriv ⟨α.1, α.2.trans hts⟩),
          fun α ↦ f.2 ⟨α.1, α.2.trans hts⟩⟩ : HilbertSobolevSpace Ω t)
      map_add' := fun _ _ ↦ by ext α; rfl
      map_smul' := fun _ _ ↦ by ext α; rfl }
    1
    fun f ↦ by
      rw [one_mul]
      let g : HilbertSobolevSpace Ω t :=
        ⟨WithLp.toLp 2 (fun α : MultiIndexLe d t ↦ f.weakDeriv ⟨α.1, α.2.trans hts⟩),
          fun α ↦ f.2 ⟨α.1, α.2.trans hts⟩⟩
      change ‖g‖ ≤ ‖f‖
      have hsq : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have hg_sq : ‖g‖ ^ 2 = ∑ α : MultiIndexLe d t, ‖f.weakDeriv ⟨α.1, α.2.trans hts⟩‖ ^ 2 := by
          change ‖g.1‖ ^ 2 = _
          rw [PiLp.norm_sq_eq_of_L2]
        have hf_sq : ‖f‖ ^ 2 = ∑ β : MultiIndexLe d s, ‖f.weakDeriv β‖ ^ 2 := by
          change ‖f.1‖ ^ 2 = _
          rw [PiLp.norm_sq_eq_of_L2]
          rfl
        rw [hg_sq, hf_sq]
        let emb : MultiIndexLe d t ↪ MultiIndexLe d s :=
          ⟨fun α ↦ ⟨α.1, α.2.trans hts⟩, fun α β h ↦ by
            cases α; cases β; cases h; rfl⟩
        have hmap : ∑ α : MultiIndexLe d t, ‖f.weakDeriv ⟨α.1, α.2.trans hts⟩‖ ^ 2 =
            ∑ β ∈ Finset.univ.map emb, ‖f.weakDeriv β‖ ^ 2 := by
          rw [Finset.sum_map]
          rfl
        rw [hmap]
        exact Finset.sum_le_univ_sum_of_nonneg fun β ↦ sq_nonneg _
      nlinarith [norm_nonneg f, norm_nonneg g]

@[simp]
lemma sobolevEmbedL_value {Ω : Opens (EuclideanSpace ℝ (Fin d))} {t s : ℕ} (hts : t ≤ s)
    (f : HilbertSobolevSpace Ω s) :
    (sobolevEmbedL hts f).value = f.value := by
  unfold sobolevEmbedL HilbertSobolevSpace.value HilbertSobolevSpace.weakDeriv
  rfl

@[simp]
lemma sobolevEmbedL_weakDeriv {Ω : Opens (EuclideanSpace ℝ (Fin d))} {t s : ℕ} (hts : t ≤ s)
    (f : HilbertSobolevSpace Ω s) (α : MultiIndexLe d t) :
    (sobolevEmbedL hts f).weakDeriv α = f.weakDeriv ⟨α.1, α.2.trans hts⟩ := by rfl

/-- Contraction bound `‖sobolevEmbedL hts f‖ ≤ ‖f‖` for order-lowering Sobolev embeddings. -/
lemma norm_sobolevEmbedL_le {Ω : Opens (EuclideanSpace ℝ (Fin d))} {t s : ℕ} (hts : t ≤ s)
    (f : HilbertSobolevSpace Ω s) :
    ‖sobolevEmbedL hts f‖ ≤ ‖f‖ :=
  ((sobolevEmbedL hts).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Extract the weak partial derivative property of `f ∈ H^s(Ω)` for `|α| ≤ s`. -/
theorem HilbertSobolevSpace.hasMultiIndexWeakDeriv
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (f : HilbertSobolevSpace Ω s) (α : MultiIndexLe d s) :
    HasMultiIndexWeakDeriv Ω α.1 (f.value : _ → ℝ) (f.weakDeriv α : _ → ℝ) :=
  f.2 α

/-- Construct an element of `H^s(Ω)` from a family of `L²(Ω)` weak partial derivatives. -/
def HilbertSobolevSpace.mk {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (u : MultiIndexLe d s → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : ∀ α : MultiIndexLe d s,
      HasMultiIndexWeakDeriv Ω α.1 (u (zeroMultiIndexLe d s) : _ → ℝ) (u α : _ → ℝ)) :
    HilbertSobolevSpace Ω s :=
  ⟨WithLp.toLp 2 u, hu⟩

@[simp]
lemma HilbertSobolevSpace.weakDeriv_mk {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (u : MultiIndexLe d s → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : ∀ α : MultiIndexLe d s,
      HasMultiIndexWeakDeriv Ω α.1 (u (zeroMultiIndexLe d s) : _ → ℝ) (u α : _ → ℝ))
    (α : MultiIndexLe d s) :
    (HilbertSobolevSpace.mk u hu).weakDeriv α = u α := by rfl

@[simp]
lemma HilbertSobolevSpace.value_mk {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (u : MultiIndexLe d s → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : ∀ α : MultiIndexLe d s,
      HasMultiIndexWeakDeriv Ω α.1 (u (zeroMultiIndexLe d s) : _ → ℝ) (u α : _ → ℝ)) :
    (HilbertSobolevSpace.mk u hu).value = u (zeroMultiIndexLe d s) := by rfl

@[simp]
lemma HilbertSobolevSpace.value_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ} :
    (0 : HilbertSobolevSpace Ω s).value = 0 := by rfl

@[simp]
lemma HilbertSobolevSpace.value_add {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (f g : HilbertSobolevSpace Ω s) :
    (f + g).value = f.value + g.value := by rfl

@[simp]
lemma HilbertSobolevSpace.value_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (c : ℝ) (f : HilbertSobolevSpace Ω s) :
    (c • f).value = c • f.value := by rfl

@[simp]
lemma HilbertSobolevSpace.weakDeriv_add {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (f g : HilbertSobolevSpace Ω s) (α : MultiIndexLe d s) :
    (f + g).weakDeriv α = f.weakDeriv α + g.weakDeriv α := by rfl

@[simp]
lemma HilbertSobolevSpace.weakDeriv_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ}
    (c : ℝ) (f : HilbertSobolevSpace Ω s) (α : MultiIndexLe d s) :
    (c • f).weakDeriv α = c • f.weakDeriv α := by rfl

/-- Continuity of the canonical inclusion `HilbertSobolevSpace Ω s → L²(Ω)`. -/
theorem HilbertSobolevSpace.continuous_value
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    Continuous (HilbertSobolevSpace.value (Ω := Ω) (s := s)) :=
  (PiLp.continuous_apply 2 _ (zeroMultiIndexLe d s)).comp continuous_subtype_val

/-- Squared `H^s(Ω)` norm expressed as the sum of squared `L²(Ω)` weak-derivative norms. -/
theorem HilbertSobolevSpace.norm_sq_eq_sum_norm_sq
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {s : ℕ} (f : HilbertSobolevSpace Ω s) :
    ‖f‖ ^ 2 = ∑ α : MultiIndexLe d s, ‖f.weakDeriv α‖ ^ 2 := by
  change ‖f.1‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Open spatial domain `(0, 1) ⊂ ℝ^1` for the 1D Burgers equation (`Section 6.1`). -/
def unitIntervalOpen : Opens (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1}
  is_open' :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)

@[simp]
lemma mem_unitIntervalOpen_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitIntervalOpen ↔ 0 < x 0 ∧ x 0 < 1 :=
  Iff.rfl

/-- Bounded `H^1((0,1))`-ball `{u_0 ∈ H^1((0,1)) | ‖u_0‖_{H^1} ≤ R}` used for initial data in
Section 6.1. -/
def burgersInitBall (R : ℝ) : Set (HilbertSobolevSpace unitIntervalOpen 1) :=
  Metric.closedBall 0 R

theorem burgersInitBall_def (R : ℝ) :
    burgersInitBall R = Metric.closedBall 0 R := by
  rfl

@[simp]
lemma mem_burgersInitBall_iff {R : ℝ} (u : HilbertSobolevSpace unitIntervalOpen 1) :
    u ∈ burgersInitBall R ↔ ‖u‖ ≤ R := by
  simp [burgersInitBall, dist_zero_right]

/-- Default radius `R = 0.3` in Section 6.1 (`main.tex:430`). -/
def burgersDefaultRadius : ℝ := 3 / 10

theorem burgersDefaultRadius_def : burgersDefaultRadius = 3 / 10 := by
  rfl

end WeakDerivatives

end Papers.arxiv_2605_08170
