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

public import Papers.arxiv_2605_08170.SobolevFoundations
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Equivalence of `HilbertSobolevSpace Ω s` with `TauCeti.Wkp`, `L²(Ω)`, and `TauCeti.W1p`

This module establishes the weak-derivative bridge and topological/isometric equivalences between
`HilbertSobolevSpace Ω s` and `TauCeti.Wkp volume Ω 2 s` (`Section 2.1`, ,
, , `main.tex:123-143, 884-924` of `arXiv:2605.08170v2`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_08170.hasWeakLineDerivOn_single_iff_hasMultiIndexWeakDeriv`: equivalence
  between single-coordinate weak partial derivatives and directional weak derivatives.
* `Papers.arxiv_2605_08170.hilbertSobolevEquivWkp`: continuous linear equivalence
  `HilbertSobolevSpace Ω s ≃L[ℝ] TauCeti.Wkp volume Ω 2 s` preserving underlying `L²(Ω)` functions.
* `Papers.arxiv_2605_08170.hilbertSobolevZeroEquivL2`,
  `Papers.arxiv_2605_08170.hilbertSobolevOneEquivW1p`: linear isometric equivalences
  `HilbertSobolevSpace Ω 0 ≃ₗᵢ[ℝ] L²(Ω)` and
  `HilbertSobolevSpace Ω 1 ≃ₗᵢ[ℝ] TauCeti.W1p volume Ω 2`.

## Source correspondence

* Section 2.1 & Appendix A (, , ,
  `main.tex:123-143, 884-924`): `hasWeakLineDerivOn_single_iff_hasMultiIndexWeakDeriv`,
  `hilbertSobolevEquivWkp`, `hilbertSobolevZeroEquivL2`, `hilbertSobolevOneEquivW1p`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Partial Derivative Symmetry and Weak-Derivative Bridge -/

section WeakBridge

variable {d : ℕ}

private lemma notMem_tsupport_zero' {E : Type*} [TopologicalSpace E] {f : E → ℝ} {x : E}
    (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra h0
  exact hx (subset_tsupport f h0)

private lemma locallyIntegrableOn_of_memLp_two' {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    LocallyIntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℝ) Ω volume := by
  intro x hx
  rcases Metric.isOpen_iff.mp Ω.2 x hx with ⟨r, hr, hball⟩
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

private lemma contDiff_iterCoordDeriv' (i : Fin d) :
    ∀ (k : ℕ) {h : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iterCoordDeriv i k h)
  | 0, _, hh => by simpa only [iterCoordDeriv_zero] using hh
  | k + 1, h, hh => by
      rw [iterCoordDeriv_succ]
      apply contDiff_iterCoordDeriv' i k
      have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x ↦ fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ))) :=
        (hh.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
      have heq : (fun x ↦ lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ))) =
          fun x ↦ fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ)) := by
        ext x
        exact (hh.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
      rwa [heq]

private lemma tsupport_iterCoordDeriv_subset' (i : Fin d) :
    ∀ (k : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport (iterCoordDeriv i k h) ⊆ tsupport h
  | 0, _ => by simp only [iterCoordDeriv_zero, Subset.rfl]
  | k + 1, h => by
      rw [iterCoordDeriv_succ]
      refine (tsupport_iterCoordDeriv_subset' i k _).trans ?_
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport h)
      by_contra hnx
      have hopen : IsOpen (tsupport h)ᶜ := (isClosed_tsupport h).isOpen_compl
      have hzero : EqOn h 0 (tsupport h)ᶜ := fun _ hy ↦ notMem_tsupport_zero' hy
      have hderiv : lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
        rw [Filter.EventuallyEq.lineDeriv_eq
          (Filter.eventuallyEq_of_mem (hopen.mem_nhds hnx) hzero)]
        simp [lineDeriv]
      exact hx hderiv

private lemma contDiff_iteratedPartialDeriv' (α : MultiIndex d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedPartialDeriv α φ) := by
  rw [iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (l.foldl (fun acc i ↦ iterCoordDeriv i (α i) acc) g) := by
    intro l
    induction l with
    | nil => intro g hg; exact hg
    | cons i tl ih => intro g hg; exact ih (contDiff_iterCoordDeriv' i (α i) hg)
  exact hfold _ hφ

private lemma tsupport_iteratedPartialDeriv_subset' (α : MultiIndex d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (iteratedPartialDeriv α φ) ⊆ tsupport φ := by
  rw [iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      tsupport (l.foldl (fun acc i ↦ iterCoordDeriv i (α i) acc) g) ⊆ tsupport g := by
    intro l
    induction l with
    | nil => intro g; exact Subset.rfl
    | cons i tl ih =>
        intro g
        exact (ih _).trans (tsupport_iterCoordDeriv_subset' i (α i) g)
  exact hfold _ φ

private lemma hasCompactSupport_iteratedPartialDeriv' (α : MultiIndex d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (iteratedPartialDeriv α φ) :=
  IsCompact.of_isClosed_subset hφ.isCompact (isClosed_tsupport _)
    (tsupport_iteratedPartialDeriv_subset' α φ)

private def testFunPartialDeriv {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (α : MultiIndex d) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨iteratedPartialDeriv α (φ : EuclideanSpace ℝ (Fin d) → ℝ),
    contDiff_iteratedPartialDeriv' α φ.contDiff,
    hasCompactSupport_iteratedPartialDeriv' α φ.hasCompactSupport,
    (tsupport_iteratedPartialDeriv_subset' α (φ : EuclideanSpace ℝ (Fin d) → ℝ)).trans
      φ.tsupport_subset⟩

private lemma lineDeriv_lineDeriv_symm {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (v w x : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y v) x w =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y w) x v := by
  have heq : ∀ u : EuclideanSpace ℝ (Fin d),
      (fun y ↦ lineDeriv ℝ φ y u) = fun y ↦ fderiv ℝ φ y u := fun u ↦ by
    ext y
    exact (hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  have hclm : ∀ u z : EuclideanSpace ℝ (Fin d),
      lineDeriv ℝ (fun y ↦ fderiv ℝ φ y u) x z =
        fderiv ℝ (fderiv ℝ φ) x z u := fun u z ↦ by
    have hfd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp) x
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ φ y u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x hfd.hasFDerivAt
    rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv]
    rfl
  rw [heq v, heq w, hclm v w, hclm w v]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

private lemma lineDeriv_iterCoordDeriv_comm (i j : Fin d) :
    ∀ (k : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      (fun x ↦ lineDeriv ℝ (iterCoordDeriv i k φ) x (EuclideanSpace.single j (1 : ℝ))) =
        iterCoordDeriv i k (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single j (1 : ℝ)))
  | 0, _, _ => by simp only [iterCoordDeriv_zero]
  | k + 1, φ, hφ => by
      simp only [iterCoordDeriv_succ]
      have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single i (1 : ℝ))) := by
        have heq : (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single i (1 : ℝ))) =
            fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ)) := by
          ext y
          exact (hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
        rw [heq]
        exact (hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
      rw [lineDeriv_iterCoordDeriv_comm i j k hψ]
      congr 1
      ext y
      exact lineDeriv_lineDeriv_symm hφ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) y

private lemma iteratedPartialDeriv_add_single (α : MultiIndex d) (i : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    iteratedPartialDeriv (α + Pi.single i 1) φ =
      fun x ↦ lineDeriv ℝ (iteratedPartialDeriv α φ) x (EuclideanSpace.single i (1 : ℝ)) := by
  simp only [iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin d)) (hl : l.Nodup) (hi : i ∈ l)
      {ψ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      l.foldl (fun acc j ↦ iterCoordDeriv j ((α + Pi.single i 1 : MultiIndex d) j) acc) ψ =
        fun x ↦ lineDeriv ℝ (l.foldl (fun acc j ↦ iterCoordDeriv j (α j) acc) ψ) x
          (EuclideanSpace.single i (1 : ℝ)) := by
    intro l
    induction l with
    | nil => intro _ hi; simp at hi
    | cons j tl ih =>
        intro hl hi ψ hψ
        rw [List.nodup_cons] at hl
        simp only [List.foldl_cons]
        by_cases hji : j = i
        · subst hji
          have hrest : ∀ (m : List (Fin d)), (∀ b ∈ m, b ≠ j) →
              ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
              m.foldl (fun acc b ↦ iterCoordDeriv b ((α + Pi.single j 1 : MultiIndex d) b) acc)
                (fun x ↦ lineDeriv ℝ g x (EuclideanSpace.single j (1 : ℝ))) =
              fun x ↦ lineDeriv ℝ (m.foldl (fun acc b ↦ iterCoordDeriv b (α b) acc) g) x
                (EuclideanSpace.single j (1 : ℝ)) := by
            intro m
            induction m with
            | nil => intro _ _ _; rfl
            | cons b tl' ih' =>
                intro hne g hg
                have hbj : b ≠ j := hne b (List.mem_cons_self ..)
                have hval : (α + Pi.single j 1 : MultiIndex d) b = α b := by simp [hbj]
                simp only [List.foldl_cons, hval]
                rw [← lineDeriv_iterCoordDeriv_comm b j (α b) hg]
                exact ih' (fun c hc ↦ hne c (List.mem_cons_of_mem b hc))
                  (contDiff_iterCoordDeriv' b (α b) hg)
          have hval : (α + Pi.single j 1 : MultiIndex d) j = α j + 1 := by simp
          rw [hval, iterCoordDeriv_succ, ← lineDeriv_iterCoordDeriv_comm j j (α j) hψ]
          exact hrest tl (fun b hb hbj ↦ hl.1 (hbj ▸ hb)) (contDiff_iterCoordDeriv' j (α j) hψ)
        · have hval : (α + Pi.single i 1 : MultiIndex d) j = α j := by simp [hji]
          have hitl : i ∈ tl := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
          rw [hval]
          exact ih hl.2 hitl (contDiff_iterCoordDeriv' j (α j) hψ)
  exact hfold _ (Finset.sort_nodup _ _) ((Finset.mem_sort _).mpr (Finset.mem_univ i)) hφ

private lemma setIntegral_mul_lineDeriv_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : 𝓓(Ω, ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      u x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v =
    ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v • u x := by
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [mul_comm]

private lemma setIntegral_mul_testFun_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
    ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • w x := by
  rw [← TauCeti.setIntegral_smul_eq_integral_smul]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [mul_comm]

/-- Equivalence between single-coordinate weak partial derivatives and directional weak
derivatives along standard basis vectors `e_i = EuclideanSpace.single i 1`. -/
theorem hasWeakLineDerivOn_single_iff_hasMultiIndexWeakDeriv
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u w : EuclideanSpace ℝ (Fin d) → ℝ} (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume Ω u w (EuclideanSpace.single i (1 : ℝ)) ↔
      HasMultiIndexWeakDeriv Ω (Pi.single i 1) u w := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction, hasMultiIndexWeakDeriv_iff]
  refine ⟨fun ⟨_, hu, hw, hint⟩ ↦ ⟨hu, hw, fun φ ↦ ?_⟩,
    fun ⟨hu, hw, hint⟩ ↦ ⟨inferInstance, hu, hw, fun φ ↦ ?_⟩⟩
  · have hpart : iteratedPartialDeriv (Pi.single i 1) (φ : EuclideanSpace ℝ (Fin d) → ℝ) =
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ)) := by
      simpa using iteratedPartialDeriv_add_single (0 : MultiIndex d) i φ.contDiff
    rw [hpart, multiIndexOrder_single, pow_one, setIntegral_mul_lineDeriv_eq,
      setIntegral_mul_testFun_eq, hint φ]
    ring
  · have hpart : iteratedPartialDeriv (Pi.single i 1) (φ : EuclideanSpace ℝ (Fin d) → ℝ) =
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ)) := by
      simpa using iteratedPartialDeriv_add_single (0 : MultiIndex d) i φ.contDiff
    have hφ := hint φ
    rw [hpart, multiIndexOrder_single, pow_one, setIntegral_mul_lineDeriv_eq,
      setIntegral_mul_testFun_eq] at hφ
    linarith

private lemma multiIndexOrder_add_single (α : MultiIndex d) (i : Fin d) :
    multiIndexOrder (α + Pi.single i 1) = multiIndexOrder α + 1 := by
  rw [multiIndexOrder_def, multiIndexOrder_def]
  simp [Finset.sum_add_distrib]

private lemma hasMultiIndexWeakDeriv_add_single_of_step
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : MultiIndex d} {i : Fin d}
    {u u_i w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : TauCeti.HasWeakLineDerivOn volume Ω u u_i (EuclideanSpace.single i (1 : ℝ)))
    (hw : HasMultiIndexWeakDeriv Ω α u_i w) :
    HasMultiIndexWeakDeriv Ω (α + Pi.single i 1) u w := by
  rw [hasMultiIndexWeakDeriv_iff] at hw ⊢
  refine ⟨hu.locallyIntegrableOn, hw.2.1, fun φ ↦ ?_⟩
  let ψ : 𝓓(Ω, ℝ) := testFunPartialDeriv α φ
  have hl : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u x * iteratedPartialDeriv (α + Pi.single i 1) (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) • u x := by
    rw [← setIntegral_mul_lineDeriv_eq]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [iteratedPartialDeriv_add_single α i φ.contDiff]
    rfl
  have hr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u_i x * iteratedPartialDeriv α (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • u_i x :=
    setIntegral_mul_testFun_eq u_i ψ
  rw [hl, hu.integral_lineDeriv_smul_eq_neg_integral_smul ψ, ← hr, hw.2.2 φ,
    multiIndexOrder_add_single, pow_succ]
  ring

private lemma hasMultiIndexWeakDeriv_step_of_add_single
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : MultiIndex d} {i : Fin d}
    {u u_i w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : TauCeti.HasWeakLineDerivOn volume Ω u u_i (EuclideanSpace.single i (1 : ℝ)))
    (hw : HasMultiIndexWeakDeriv Ω (α + Pi.single i 1) u w) :
    HasMultiIndexWeakDeriv Ω α u_i w := by
  rw [hasMultiIndexWeakDeriv_iff] at hw ⊢
  refine ⟨hu.locallyIntegrableOn_deriv, hw.2.1, fun φ ↦ ?_⟩
  let ψ : 𝓓(Ω, ℝ) := testFunPartialDeriv α φ
  have hl : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u x * iteratedPartialDeriv (α + Pi.single i 1) (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) • u x := by
    rw [← setIntegral_mul_lineDeriv_eq]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [iteratedPartialDeriv_add_single α i φ.contDiff]
    rfl
  have hr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u_i x * iteratedPartialDeriv α (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ x, (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • u_i x :=
    setIntegral_mul_testFun_eq u_i ψ
  have hstep := hw.2.2 φ
  rw [hl, hu.integral_lineDeriv_smul_eq_neg_integral_smul ψ, ← hr,
    multiIndexOrder_add_single, pow_succ] at hstep
  linarith

private lemma lp_eq_of_hasMultiIndexWeakDeriv
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : MultiIndex d}
    {u w₁ w₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hw₁ : HasMultiIndexWeakDeriv Ω α (u : _ → ℝ) (w₁ : _ → ℝ))
    (hw₂ : HasMultiIndexWeakDeriv Ω α (u : _ → ℝ) (w₂ : _ → ℝ)) :
    w₁ = w₂ := by
  rw [hasMultiIndexWeakDeriv_iff] at hw₁ hw₂
  have hΩ_open : IsOpen (Ω : Set (EuclideanSpace ℝ (Fin d))) := Ω.2
  have key : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∫ x, φ x • ((w₁ : _ → ℝ) - (w₂ : _ → ℝ)) x = 0 := by
    intro φ hφ hφc hφs
    let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have heq_mul : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (w₁ : _ → ℝ) x * (Φ : _ → ℝ) x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (w₂ : _ → ℝ) x * (Φ : _ → ℝ) x := by
      have h12 := (hw₁.2.2 Φ).symm.trans (hw₂.2.2 Φ)
      have hne : ((-1 : ℝ) ^ multiIndexOrder α) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_left_cancel₀ hne h12
    have hi₁ : Integrable (fun x ↦ φ x • (w₁ : _ → ℝ) x) volume :=
      TestFunction.integrable_smul Φ hw₁.2.1
    have hi₂ : Integrable (fun x ↦ φ x • (w₂ : _ → ℝ) x) volume :=
      TestFunction.integrable_smul Φ hw₂.2.1
    have hsmul : ∫ x, φ x • (w₁ : _ → ℝ) x =
        ∫ x, φ x • (w₂ : _ → ℝ) x := by
      have h1 := setIntegral_mul_testFun_eq (w₁ : _ → ℝ) Φ
      have h2 := setIntegral_mul_testFun_eq (w₂ : _ → ℝ) Φ
      exact h1.symm.trans (heq_mul.trans h2)
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi₁ hi₂]
    exact sub_eq_zero.mpr hsmul
  have hzero := hΩ_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hw₁.2.1.sub hw₂.2.1) key
  have hzero' : (w₁ : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (w₂ : _ → ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ_open.measurableSet]
    filter_upwards [hzero] with x hx hxΩ
    exact sub_eq_zero.mp (hx hxΩ)
  exact Lp.ext hzero'

/-! ### Section 2: Equivalences with `TauCeti.Wkp`, `L²(Ω)`, and `TauCeti.W1p` -/

private lemma exists_wkp_value_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    ∀ (s : ℕ) (f : HilbertSobolevSpace Ω s),
      ∃ w : TauCeti.Wkp volume Ω 2 s, TauCeti.Wkp.value s w = f.value
  | 0, f => ⟨f.value, TauCeti.Wkp.value_zero f.value⟩
  | s + 1, f => by
      have hex : ∀ i : Fin d, ∃ w_i : TauCeti.Wkp volume Ω 2 s,
          TauCeti.HasWeakLineDerivOn volume Ω (f.value : _ → ℝ)
            (TauCeti.Wkp.value s w_i : _ → ℝ) (EuclideanSpace.basisFun (Fin d) ℝ i) := by
        intro i
        let u_i : MultiIndexLe d s →
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
          fun α ↦ f.weakDeriv ⟨α.1 + Pi.single i 1, by
            rw [multiIndexOrder_add_single]
            exact Nat.add_le_add_right α.2 1⟩
        have hstep_i : TauCeti.HasWeakLineDerivOn volume Ω (f.value : _ → ℝ)
            (u_i (zeroMultiIndexLe d s) : _ → ℝ) (EuclideanSpace.single i (1 : ℝ)) := by
          rw [hasWeakLineDerivOn_single_iff_hasMultiIndexWeakDeriv]
          have h0 : (zeroMultiIndexLe d s).1 + Pi.single i 1 = Pi.single i 1 := by simp
          have hf := f.hasMultiIndexWeakDeriv ⟨(zeroMultiIndexLe d s).1 + Pi.single i 1, by
            rw [multiIndexOrder_add_single]
            exact Nat.add_le_add_right (zeroMultiIndexLe d s).2 1⟩
          simpa [u_i, h0] using hf
        let d_i : HilbertSobolevSpace Ω s := HilbertSobolevSpace.mk u_i fun α ↦
          hasMultiIndexWeakDeriv_step_of_add_single hstep_i
            (f.hasMultiIndexWeakDeriv ⟨α.1 + Pi.single i 1, by
              rw [multiIndexOrder_add_single]
              exact Nat.add_le_add_right α.2 1⟩)
        obtain ⟨w_i, hw_i⟩ := exists_wkp_value_eq s d_i
        refine ⟨w_i, ?_⟩
        rw [hw_i, HilbertSobolevSpace.value_mk, EuclideanSpace.basisFun_apply]
        exact hstep_i
      choose w_dir hw_dir using hex
      obtain ⟨w, hw⟩ := TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn
        (EuclideanSpace.basisFun (Fin d) ℝ) f.value s (fun i ↦ ⟨w_dir i, hw_dir i⟩)
      exact ⟨w, hw⟩

private def toWkpFun (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (f : HilbertSobolevSpace Ω s) : TauCeti.Wkp volume Ω 2 s :=
  Classical.choose (exists_wkp_value_eq s f)

private lemma value_toWkpFun (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (f : HilbertSobolevSpace Ω s) :
    TauCeti.Wkp.value s (toWkpFun Ω s f) = f.value :=
  Classical.choose_spec (exists_wkp_value_eq s f)

private def toWkpCLM (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    HilbertSobolevSpace Ω s →L[ℝ] TauCeti.Wkp volume Ω 2 s :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g :=
      { toFun := toWkpFun Ω s
        map_add' := fun f₁ f₂ ↦ by
          apply TauCeti.Wkp.ext s
          rw [TauCeti.Wkp.value_add, value_toWkpFun, value_toWkpFun, value_toWkpFun,
            HilbertSobolevSpace.value_add]
        map_smul' := fun c f ↦ by
          apply TauCeti.Wkp.ext s
          rw [RingHom.id_apply, TauCeti.Wkp.value_smul, value_toWkpFun, value_toWkpFun,
            HilbertSobolevSpace.value_smul] })
    fun u f y huf huy ↦ by
      have hv1 : Tendsto (fun n ↦ (u n).value) atTop (𝓝 f.value) :=
        (HilbertSobolevSpace.continuous_value Ω s).continuousAt.tendsto.comp huf
      have hv2 : Tendsto (fun n ↦ TauCeti.Wkp.value s (toWkpFun Ω s (u n))) atTop
          (𝓝 (TauCeti.Wkp.value s y)) := by
        have hcomp := (TauCeti.Wkp.valueL s).continuous.continuousAt.tendsto.comp huy
        simpa only [Function.comp_def, LinearMap.coe_mk, AddHom.coe_mk,
          TauCeti.Wkp.valueL_apply] using hcomp
      have hv2' : Tendsto (fun n ↦ (u n).value) atTop (𝓝 (TauCeti.Wkp.value s y)) := by
        simpa only [value_toWkpFun] using hv2
      apply TauCeti.Wkp.ext s
      change TauCeti.Wkp.value s y = TauCeti.Wkp.value s (toWkpFun Ω s f)
      rw [value_toWkpFun]
      exact tendsto_nhds_unique hv2' hv1

private lemma toWkpCLM_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (f : HilbertSobolevSpace Ω s) :
    toWkpCLM Ω s f = toWkpFun Ω s f := by
  rw [toWkpCLM, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  rfl

private lemma exists_hasMultiIndexWeakDeriv_of_wkp {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    ∀ (s : ℕ) (w : TauCeti.Wkp volume Ω 2 s) (α : MultiIndexLe d s),
      ∃ g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        HasMultiIndexWeakDeriv Ω α.1 (TauCeti.Wkp.value s w : _ → ℝ) (g : _ → ℝ)
  | 0, w, α => by
      have hα0 : α.1 = 0 := by
        ext i
        have hle : α.1 i ≤ multiIndexOrder α.1 := by
          rw [multiIndexOrder_def]
          exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.eq_zero_of_le_zero (hle.trans α.2)
      refine ⟨TauCeti.Wkp.value 0 w, ?_⟩
      rw [hα0]
      exact hasMultiIndexWeakDeriv_zero (locallyIntegrableOn_of_memLp_two' _)
  | s + 1, w, α => by
      by_cases hle : multiIndexOrder α.1 ≤ s
      · obtain ⟨g, hg⟩ :=
          exists_hasMultiIndexWeakDeriv_of_wkp s (TauCeti.Wkp.lowerOrder s w) ⟨α.1, hle⟩
        refine ⟨g, ?_⟩
        simpa [TauCeti.Wkp.value_succ] using hg
      · have hord : multiIndexOrder α.1 = s + 1 := Nat.le_antisymm α.2 (Nat.not_le.mp hle)
        have hsum_ne : ∑ i : Fin d, α.1 i ≠ 0 := by
          rw [← multiIndexOrder_def, hord]
          exact Nat.succ_ne_zero s
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        let α' : MultiIndex d := fun j ↦ if j = i then α.1 j - 1 else α.1 j
        have hα'i : α' + Pi.single i 1 = α.1 := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [α', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
            exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
          · simp [α', hji]
        have hord' : multiIndexOrder α' ≤ s := by
          have h1 := multiIndexOrder_add_single α' i
          rw [hα'i, hord] at h1
          omega
        obtain ⟨d_i, hd_i⟩ :=
          TauCeti.Wkp.exists_hasWeakLineDerivOn_value s w (EuclideanSpace.single i (1 : ℝ))
        obtain ⟨g, hg⟩ := exists_hasMultiIndexWeakDeriv_of_wkp s d_i ⟨α', hord'⟩
        refine ⟨g, ?_⟩
        rw [← hα'i]
        exact hasMultiIndexWeakDeriv_add_single_of_step hd_i hg

private def ofWkpFun (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (w : TauCeti.Wkp volume Ω 2 s) : HilbertSobolevSpace Ω s :=
  HilbertSobolevSpace.mk
    (fun α ↦ if α = zeroMultiIndexLe d s then TauCeti.Wkp.value s w else
      Classical.choose (exists_hasMultiIndexWeakDeriv_of_wkp s w α))
    (fun α ↦ by
      simp only [↓reduceIte]
      by_cases hα : α = zeroMultiIndexLe d s
      · subst hα
        simp only [↓reduceIte, zeroMultiIndexLe_val]
        exact hasMultiIndexWeakDeriv_zero (locallyIntegrableOn_of_memLp_two' _)
      · simp only [hα, ↓reduceIte]
        exact Classical.choose_spec (exists_hasMultiIndexWeakDeriv_of_wkp s w α))

private lemma value_ofWkpFun (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (w : TauCeti.Wkp volume Ω 2 s) :
    (ofWkpFun Ω s w).value = TauCeti.Wkp.value s w := by
  simp [ofWkpFun]

private def toWkpLinearEquiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    HilbertSobolevSpace Ω s ≃ₗ[ℝ] TauCeti.Wkp volume Ω 2 s where
  toLinearMap := (toWkpCLM Ω s).toLinearMap
  invFun := ofWkpFun Ω s
  left_inv f := by
    apply HilbertSobolevSpace.ext
    intro α
    have hf := f.hasMultiIndexWeakDeriv α
    have hof := (ofWkpFun Ω s (toWkpCLM Ω s f)).hasMultiIndexWeakDeriv α
    rw [value_ofWkpFun, toWkpCLM_apply, value_toWkpFun] at hof
    exact lp_eq_of_hasMultiIndexWeakDeriv hof hf
  right_inv w := by
    apply TauCeti.Wkp.ext s
    rw [LinearMap.toFun_eq_coe, ContinuousLinearMap.coe_coe, toWkpCLM_apply,
      value_toWkpFun, value_ofWkpFun]

/-- Bundled continuous linear equivalence `H^s(Ω) ≃L[ℝ] W^{s,2}(Ω)` between the multi-index
Hilbert Sobolev space `HilbertSobolevSpace Ω s` and `TauCeti.Wkp volume Ω 2 s`. -/
def hilbertSobolevEquivWkp (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ) :
    HilbertSobolevSpace Ω s ≃L[ℝ] TauCeti.Wkp volume Ω 2 s :=
  (toWkpLinearEquiv Ω s).toContinuousLinearEquivOfContinuous (toWkpCLM Ω s).continuous

@[simp]
theorem hilbertSobolevEquivWkp_value (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (f : HilbertSobolevSpace Ω s) :
    TauCeti.Wkp.value s (hilbertSobolevEquivWkp Ω s f) = f.value := by
  change TauCeti.Wkp.value s (toWkpCLM Ω s f) = f.value
  rw [toWkpCLM_apply, value_toWkpFun]

@[simp]
theorem hilbertSobolevEquivWkp_symm_value (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℕ)
    (w : TauCeti.Wkp volume Ω 2 s) :
    ((hilbertSobolevEquivWkp Ω s).symm w).value = TauCeti.Wkp.value s w := by
  change (ofWkpFun Ω s w).value = TauCeti.Wkp.value s w
  exact value_ofWkpFun Ω s w

/-- Linear isometric equivalence `H^0(Ω) ≃ₗᵢ[ℝ] L²(Ω)`. -/
def hilbertSobolevZeroEquivL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HilbertSobolevSpace Ω 0 ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  LinearIsometryEquiv.mk (hilbertSobolevEquivWkp Ω 0).toLinearEquiv fun f ↦ by
    have hval : (hilbertSobolevEquivWkp Ω 0 f :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) = f.value := by
      rw [← TauCeti.Wkp.value_zero (hilbertSobolevEquivWkp Ω 0 f), hilbertSobolevEquivWkp_value]
    have hsq : ‖f‖ ^ 2 = ‖f.value‖ ^ 2 := by
      rw [f.norm_sq_eq_sum_norm_sq]
      have huniv : (Finset.univ : Finset (MultiIndexLe d 0)) = {zeroMultiIndexLe d 0} := by
        ext α
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i
        rw [zeroMultiIndexLe_val, Pi.zero_apply]
        have hle : α.1 i ≤ multiIndexOrder α.1 := by
          rw [multiIndexOrder_def]
          exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.eq_zero_of_le_zero (hle.trans α.2)
      rw [huniv, Finset.sum_singleton, HilbertSobolevSpace.weakDeriv_zero]
    have hnorm : ‖f.value‖ = ‖f‖ := by
      nlinarith [norm_nonneg f, norm_nonneg f.value]
    change ‖(hilbertSobolevEquivWkp Ω 0 f :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))‖ = ‖f‖
    rw [hval, hnorm]

/-- Linear isometric equivalence `H^1(Ω) ≃ₗᵢ[ℝ] TauCeti.W1p volume Ω 2`. -/
def hilbertSobolevOneEquivW1p (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HilbertSobolevSpace Ω 1 ≃ₗᵢ[ℝ] TauCeti.W1p volume Ω 2 :=
  LinearIsometryEquiv.mk (hilbertSobolevEquivWkp Ω 1).toLinearEquiv fun f ↦ by
    let u : TauCeti.W1p volume Ω 2 := hilbertSobolevEquivWkp Ω 1 f
    have hval : TauCeti.W1p.value u = f.value := by
      rw [← TauCeti.Wkp.value_one u]
      exact hilbertSobolevEquivWkp_value Ω 1 f
    have hderiv : ∀ i : Fin d,
        TauCeti.PDE.w1pPartialDerivL i u =
          f.weakDeriv ⟨Pi.single i 1, by simp⟩ := by
      intro i
      have hw1 : TauCeti.HasWeakLineDerivOn volume Ω (f.value : _ → ℝ)
          (TauCeti.PDE.w1pPartialDerivL i u : _ → ℝ) (EuclideanSpace.single i (1 : ℝ)) := by
        have hfd := (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn
          (EuclideanSpace.single i (1 : ℝ))
        have hfd' : TauCeti.HasWeakLineDerivOn volume Ω (f.value : _ → ℝ)
            (fun x ↦ ⟪TauCeti.W1p.gradient u x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
            (EuclideanSpace.single i (1 : ℝ)) := by
          refine hfd.congr_ae ?_
          rw [hval]
        refine hfd'.congr_ae_deriv ?_
        filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae i u] with x hx
        exact hx.symm
      have hw2 : TauCeti.HasWeakLineDerivOn volume Ω (f.value : _ → ℝ)
          (f.weakDeriv ⟨Pi.single i 1, by simp⟩ : _ → ℝ)
          (EuclideanSpace.single i (1 : ℝ)) := by
        rw [hasWeakLineDerivOn_single_iff_hasMultiIndexWeakDeriv]
        exact f.hasMultiIndexWeakDeriv ⟨Pi.single i 1, by simp⟩
      exact Lp.ext (hw1.ae_eq hw2)
    have hu_sq : ‖u‖ ^ 2 =
        ‖f.value‖ ^ 2 + ∑ i : Fin d, ‖f.weakDeriv ⟨Pi.single i 1, by simp⟩‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u, hval,
        ← TauCeti.PDE.sum_norm_sq_w1pPartialDerivL_eq u]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hderiv i]
    have hf_sq : ‖f‖ ^ 2 =
        ‖f.value‖ ^ 2 + ∑ i : Fin d, ‖f.weakDeriv ⟨Pi.single i 1, by simp⟩‖ ^ 2 := by
      rw [f.norm_sq_eq_sum_norm_sq]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (zeroMultiIndexLe d 1)),
        HilbertSobolevSpace.weakDeriv_zero]
      congr 1
      symm
      refine Finset.sum_bij
        (fun (i : Fin d) _ ↦ (⟨Pi.single i 1, by simp⟩ : MultiIndexLe d 1))
        ?_ ?_ ?_ ?_
      · intro i _
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0
        have h1 : (Pi.single i (1 : ℕ) : MultiIndex d) i = (zeroMultiIndexLe d 1).1 i :=
          congr_fun (Subtype.ext_iff.mp h0) i
        rw [zeroMultiIndexLe_val, Pi.zero_apply, Pi.single_eq_same] at h1
        exact one_ne_zero h1
      · intro i _ j _ hij
        have h1 : (Pi.single i (1 : ℕ) : MultiIndex d) i =
            (Pi.single j (1 : ℕ) : MultiIndex d) i :=
          congr_fun (Subtype.ext_iff.mp hij) i
        by_contra hne
        simp [Ne.symm hne] at h1
      · intro α hα
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hα
        have hsum_ne : ∑ i : Fin d, α.1 i ≠ 0 := by
          intro h0
          apply hα
          ext i
          rw [zeroMultiIndexLe_val, Pi.zero_apply]
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Nat.zero_le _)).mp h0 i
            (Finset.mem_univ i)
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        refine ⟨i, Finset.mem_univ i, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji
          have hord1 : multiIndexOrder α.1 = 1 := by
            have hpos : 0 < multiIndexOrder α.1 := by
              rw [multiIndexOrder_def]
              exact Nat.pos_of_ne_zero hsum_ne
            exact Nat.le_antisymm α.2 hpos
          have hle : α.1 j ≤ multiIndexOrder α.1 := by
            rw [multiIndexOrder_def]
            exact Finset.single_le_sum (fun m _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have hj1 : α.1 j = 1 := by omega
          simp [hj1]
        · have hsum_le : α.1 i + α.1 j ≤ multiIndexOrder α.1 := by
            rw [multiIndexOrder_def]
            exact Finset.add_le_sum (fun m _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              (Finset.mem_univ j) (Ne.symm hji)
          have hord := α.2
          have hj0 : α.1 j = 0 := by omega
          simp [Ne.symm hji, hj0]
      · intro _ _; rfl
    change ‖u‖ = ‖f‖
    nlinarith [norm_nonneg u, norm_nonneg f]

end WeakBridge

end Papers.arxiv_2605_08170
