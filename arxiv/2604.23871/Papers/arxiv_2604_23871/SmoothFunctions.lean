module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolaj M. Glazunov, "On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn
parameterization", arXiv:2604.23871, https://arxiv.org/abs/2604.23871. Original paper copyright
(c) 2026 Nikolaj M. Glazunov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth Functions and Iterated Coordinate Partial Derivatives (`arXiv:2604.23871`, §1.1)

Formalization of the smooth-function definitions of Section 1.1 of Nikolaj M. Glazunov,
*"On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn parameterization"*,
`arXiv:2604.23871` (lines 105–118).

## Main declarations

- **Partial derivatives**: `partialDeriv`, `partialDeriv_def`, `partialDeriv_eq_fderiv_single`.
- **Iterated continuous partial derivatives**: `HasContinuousPartialDerivsOn`,
  `hasContinuousPartialDerivsOn_zero`, `hasContinuousPartialDerivsOn_succ`.
- **Smoothness characterizations**: `contDiffOn_infty_iff_forall_hasContinuousPartialDerivsOn`,
  `contDiffOn_infty_euclidean_iff_coord`.

## Source correspondence

All references are to Section 1.1 of
`Revine_Functions_Preprint1_v2.tex` (`arXiv:2604.23871`):
- Smooth real functions via continuous partial derivatives of all orders (lines 107–112):
  `partialDeriv`, `HasContinuousPartialDerivsOn`,
  `contDiffOn_infty_iff_forall_hasContinuousPartialDerivsOn`.
- Componentwise smooth mappings into $\mathbb{R}^n$ (lines 114–118):
  `contDiffOn_infty_euclidean_iff_coord`.

## Formalization Notes

None (the minor notational typo `(f(x_1), ..., f(x_n))` on line 116 of
`Revine_Functions_Preprint1_v2.tex` for a vector-valued map is normalized silently).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2604_23871

/-- First-order coordinate partial derivative $\partial_j f(x)$ of $f : \mathbb{R}^n \to \mathbb{R}$
along the $j$-th standard basis direction. -/
def partialDeriv {n : ℕ} (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0

/-- Definitional unfolding of `partialDeriv`. -/
lemma partialDeriv_def {n : ℕ} (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv j f x = deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0 := rfl

/-- On a differentiable point, `partialDeriv j f x` equals the Fréchet derivative evaluated on the
$j$-th standard basis vector. -/
lemma partialDeriv_eq_fderiv_single {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    partialDeriv j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [partialDeriv_def]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single j (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
    simpa using hsmul.const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1))
      (fderiv ℝ f x (EuclideanSpace.single j 1)) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
      simpa using hf.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline
  exact hcomp.deriv

/-- Inductive predicate expressing that $f : \mathbb{R}^n \to \mathbb{R}$ has continuous coordinate
partial derivatives of all orders $\le k$ on $U$. -/
def HasContinuousPartialDerivsOn {n : ℕ} :
    ℕ → Set (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → Prop
  | 0, U, f => ContinuousOn f U
  | k + 1, U, f =>
      ContinuousOn f U ∧
        (∀ x ∈ U, ∀ j : Fin n,
          DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0) ∧
        (∀ j : Fin n, HasContinuousPartialDerivsOn k U (partialDeriv j f))

/-- Base-case unfolding of `HasContinuousPartialDerivsOn`. -/
@[simp]
lemma hasContinuousPartialDerivsOn_zero {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasContinuousPartialDerivsOn 0 U f ↔ ContinuousOn f U := Iff.rfl

/-- Step unfolding of `HasContinuousPartialDerivsOn`. -/
@[simp]
lemma hasContinuousPartialDerivsOn_succ {n : ℕ} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasContinuousPartialDerivsOn (k + 1) U f ↔
      ContinuousOn f U ∧
        (∀ x ∈ U, ∀ j : Fin n,
          DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0) ∧
        (∀ j : Fin n, HasContinuousPartialDerivsOn k U (partialDeriv j f)) := Iff.rfl

private lemma hasContinuousPartialDerivsOn_congr {n : ℕ} (k : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : Set.EqOn f g U) :
    HasContinuousPartialDerivsOn k U f ↔ HasContinuousPartialDerivsOn k U g := by
  induction k generalizing f g with
  | zero => exact continuousOn_congr hfg
  | succ k ih =>
    have hdiff_iff :
        (∀ x ∈ U, ∀ j : Fin n,
          DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0) ↔
        (∀ x ∈ U, ∀ j : Fin n,
          DifferentiableAt ℝ (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1)) 0) := by
      have h_eq : ∀ x ∈ U, ∀ j : Fin n,
          (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) =ᶠ[𝓝 0]
            (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1)) := by
        intro x hx j
        have hcont : ContinuousAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ)) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • EuclideanSpace.single j (1 : ℝ) ∈ U :=
          hcont.eventually (by simpa using hU.mem_nhds hx)
        filter_upwards [hmem] with t ht using hfg ht
      constructor
      · intro hf x hx j
        exact (hf x hx j).congr_of_eventuallyEq (h_eq x hx j).symm
      · intro hg x hx j
        exact (hg x hx j).congr_of_eventuallyEq (h_eq x hx j)
    have hpd_eq : ∀ j : Fin n, Set.EqOn (partialDeriv j f) (partialDeriv j g) U := by
      intro j x hx
      have hcont : ContinuousAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ)) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • EuclideanSpace.single j (1 : ℝ) ∈ U :=
        hcont.eventually (by simpa using hU.mem_nhds hx)
      exact Filter.EventuallyEq.deriv_eq (hmem.mono fun t ht ↦ hfg ht)
    exact and_congr (continuousOn_congr hfg)
      (and_congr hdiff_iff (forall_congr' fun j ↦ ih (hpd_eq j)))

private lemma hasContinuousPartialDerivsOn_of_contDiffOn {n : ℕ} (k : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ k f U) : HasContinuousPartialDerivsOn k U f := by
  induction k generalizing f with
  | zero => exact hf.continuousOn
  | succ k ih =>
    have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have hdiffU : DifferentiableOn ℝ f U := hf1.differentiableOn one_ne_zero
    have hdiff_slice : ∀ x ∈ U, ∀ j : Fin n,
        DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0 := by
      intro x hx j
      have hfx : DifferentiableAt ℝ f (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
        simpa using hdiffU.differentiableAt (hU.mem_nhds hx)
      have hline : DifferentiableAt ℝ (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ)) 0 :=
        (differentiableAt_id.smul_const _).const_add x
      exact hfx.comp (0 : ℝ) hline
    have hfderiv_cd : ContDiffOn ℝ k (fderiv ℝ f) U := by
      have hsucc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) f U := by
        simpa [Nat.cast_add, Nat.cast_one] using hf
      exact ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hsucc).2.2
    refine ⟨hf.continuousOn, hdiff_slice, fun j ↦ ?_⟩
    have hcd_j : ContDiffOn ℝ k (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1)) U :=
      hfderiv_cd.clm_apply contDiffOn_const
    have heq_j : Set.EqOn (partialDeriv j f)
        (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1)) U := fun x hx ↦
      partialDeriv_eq_fderiv_single (hdiffU.differentiableAt (hU.mem_nhds hx)) j
    exact (hasContinuousPartialDerivsOn_congr k hU heq_j).mpr (ih hcd_j)

private lemma hasFDerivAt_of_partialDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ x ∈ U, ∀ j : Fin n,
      DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1)) 0)
    (hcont : ∀ j : Fin n, ContinuousOn (partialDeriv j f) U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    HasFDerivAt f
      (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (partialDeriv j f x)) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (partialDeriv j f x)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun {c} hc ↦ ?_
  have hev_cont : ∀ j : Fin n, ∀ᶠ z in 𝓝 x, |partialDeriv j f z - partialDeriv j f x| ≤
      c / ((n : ℝ) + 1) := by
    intro j
    have hca : ContinuousAt (partialDeriv j f) x := (hcont j).continuousAt (hU.mem_nhds hx)
    exact (hca.tendsto.eventually
      (Metric.closedBall_mem_nhds (partialDeriv j f x)
        (by positivity : 0 < c / ((n : ℝ) + 1)))).mono
      fun z hz ↦ by simpa [Real.dist_eq] using hz
  have hev_all : ∀ᶠ z in 𝓝 x, z ∈ U ∧ ∀ j : Fin n,
      |partialDeriv j f z - partialDeriv j f x| ≤ c / ((n : ℝ) + 1) :=
    Filter.Eventually.and (hU.mem_nhds hx) (Filter.eventually_all.mpr hev_cont)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_all
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  let pts : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    x + WithLp.toLp 2 fun i : Fin n ↦ if (i : ℕ) < k then h i else 0
  have hpts_zero : pts 0 = x := by ext i; simp [pts]
  have hpts_n : pts n = x + h := by ext i; simp [pts]
  have hpts_step : ∀ (k : ℕ) (hk : k < n) (t : ℝ),
      pts k + t • EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ) =
        x + WithLp.toLp 2 fun i : Fin n ↦
          if (i : ℕ) < k then h i else if (i : ℕ) = k then t else 0 := by
    intro k hk t
    ext i
    simp only [pts, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_assoc]
    congr 1
    by_cases hlt : (i : ℕ) < k
    · have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ hlt.ne (congrArg Fin.val heq)
      simp [hlt, hne]
    · by_cases heq : (i : ℕ) = k
      · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
        subst hfin
        simp
      · have hne : i ≠ ⟨k, hk⟩ := fun heq' ↦ heq (congrArg Fin.val heq')
        simp [hlt, heq, hne]
  have hpts_ball : ∀ (k : ℕ) (hk : k < n) (t : ℝ), t ∈ Set.uIcc 0 (h ⟨k, hk⟩) →
      dist (pts k + t • EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ)) x < δ := by
    intro k hk t ht
    rw [hpts_step k hk t, dist_self_add_left]
    have ht_abs : |t| ≤ |h ⟨k, hk⟩| := by
      rcases Set.mem_uIcc.mp ht with ⟨ht0, hth⟩ | ⟨hth, ht0⟩
      · rw [abs_of_nonneg ht0, abs_of_nonneg (ht0.trans hth)]; exact hth
      · rw [abs_of_nonpos ht0, abs_of_nonpos (hth.trans ht0)]; exact neg_le_neg hth
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
      if (i : ℕ) < k then h i else if (i : ℕ) = k then t else 0
    have hsq : ‖v‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [v]
      split_ifs with hlt heq
      · exact le_rfl
      · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
        subst hfin
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_le_sq]
        simpa [abs_abs] using ht_abs
      · simp [sq_nonneg]
    have hlt_sq : ‖h‖ ^ 2 < δ ^ 2 := by
      rw [← abs_of_nonneg (norm_nonneg h), ← abs_of_pos hδ_pos] at hh
      exact sq_lt_sq.mpr hh
    rw [← abs_of_nonneg (norm_nonneg v), ← abs_of_pos hδ_pos]
    exact sq_lt_sq.mp (lt_of_le_of_lt hsq hlt_sq)
  have hstep_bound : ∀ (k : ℕ) (hk : k < n),
      |f (pts (k + 1)) - f (pts k) - h ⟨k, hk⟩ * partialDeriv ⟨k, hk⟩ f x| ≤
        ‖h‖ * (c / ((n : ℝ) + 1)) := by
    intro k hk
    let j : Fin n := ⟨k, hk⟩
    have hpts_succ : pts (k + 1) = pts k + h j • EuclideanSpace.single j (1 : ℝ) := by
      rw [hpts_step k hk (h j)]
      ext i
      simp only [pts, PiLp.add_apply]
      congr 1
      by_cases hlt : (i : ℕ) < k
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · by_cases heq : (i : ℕ) = k
        · have hfin : i = j := Fin.ext heq
          subst hfin
          simp [heq]
        · have hnot : ¬ (i : ℕ) < k + 1 := by omega
          simp [hlt, heq, hnot]
    rw [hpts_succ]
    by_cases hj0 : h j = 0
    · dsimp only [j] at hj0
      rw [hj0, zero_smul, add_zero, sub_self, zero_mul, sub_zero, abs_zero]
      exact mul_nonneg (norm_nonneg h) (by positivity)
    · let g : ℝ → ℝ := fun t ↦ f (pts k + t • EuclideanSpace.single j 1)
      have hg_deriv : ∀ t ∈ Set.uIcc 0 (h j),
          HasDerivAt g (partialDeriv j f (pts k + t • EuclideanSpace.single j 1)) t := by
        intro t ht
        have hzU : pts k + t • EuclideanSpace.single j 1 ∈ U :=
          (hδ_ball (hpts_ball k hk t ht)).1
        have hd0 : DifferentiableAt ℝ
            (fun s : ℝ ↦ f ((pts k + t • EuclideanSpace.single j 1) +
              s • EuclideanSpace.single j 1)) 0 := hdiff _ hzU j
        have hderiv0 : deriv (fun s : ℝ ↦ f ((pts k + t • EuclideanSpace.single j 1) +
            s • EuclideanSpace.single j 1)) 0 =
            partialDeriv j f (pts k + t • EuclideanSpace.single j 1) := rfl
        have hd0' : HasDerivAt (fun s : ℝ ↦ f ((pts k + t • EuclideanSpace.single j 1) +
            s • EuclideanSpace.single j 1))
            (partialDeriv j f (pts k + t • EuclideanSpace.single j 1)) (t - t) := by
          rw [sub_self, ← hderiv0]; exact hd0.hasDerivAt
        have hsub_t : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
        have hcomp := HasDerivAt.comp
          (h₂ := fun s : ℝ ↦ f ((pts k + t • EuclideanSpace.single j 1) +
            s • EuclideanSpace.single j 1))
          (h := fun s : ℝ ↦ s - t) t hd0' hsub_t
        have hEqFun : ((fun s : ℝ ↦ f ((pts k + t • EuclideanSpace.single j 1) +
            s • EuclideanSpace.single j 1)) ∘ fun s : ℝ ↦ s - t) = g := by
          ext s
          simp only [Function.comp_apply, g]
          congr 1
          rw [add_assoc, ← add_smul, add_sub_cancel]
        rw [hEqFun, mul_one] at hcomp
        exact hcomp
      rcases lt_trichotomy 0 (h j) with hj_pos | hj_eq | hj_neg
      · have hmem_u : ∀ t ∈ Set.Icc 0 (h j), t ∈ Set.uIcc 0 (h j) :=
          fun _ ht ↦ Set.mem_uIcc.mpr (Or.inl ht)
        obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ partialDeriv j f _)
          hj_pos (fun t ht ↦ (hg_deriv t (hmem_u t ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg_deriv t (hmem_u t (Set.Ioo_subset_Icc_self ht)))
        have hθ_u : θ ∈ Set.uIcc 0 (h j) := hmem_u θ (Set.Ioo_subset_Icc_self hθ)
        have hdif : f (pts k + h j • EuclideanSpace.single j 1) - f (pts k) =
            h j * partialDeriv j f (pts k + θ • EuclideanSpace.single j 1) := by
          have hs' : g (h j) - g 0 =
              h j * partialDeriv j f (pts k + θ • EuclideanSpace.single j 1) := by
            rw [eq_div_iff (sub_ne_zero.mpr hj_pos.ne')] at hslope
            simpa [sub_zero, mul_comm] using hslope.symm
          simpa [g] using hs'
        rw [hdif, ← mul_sub, abs_mul]
        have hbd := (hδ_ball (hpts_ball k hk θ hθ_u)).2 j
        have hnormj : |h j| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
        exact mul_le_mul hnormj hbd (abs_nonneg _) (norm_nonneg h)
      · exact False.elim (hj0 hj_eq.symm)
      · have hmem_u : ∀ t ∈ Set.Icc (h j) 0, t ∈ Set.uIcc 0 (h j) :=
          fun _ ht ↦ Set.mem_uIcc.mpr (Or.inr ht)
        obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ partialDeriv j f _)
          hj_neg (fun t ht ↦ (hg_deriv t (hmem_u t ht)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg_deriv t (hmem_u t (Set.Ioo_subset_Icc_self ht)))
        have hθ_u : θ ∈ Set.uIcc 0 (h j) := hmem_u θ (Set.Ioo_subset_Icc_self hθ)
        have hdif : f (pts k + h j • EuclideanSpace.single j 1) - f (pts k) =
            h j * partialDeriv j f (pts k + θ • EuclideanSpace.single j 1) := by
          have hs' : g 0 - g (h j) = (0 - h j) *
              partialDeriv j f (pts k + θ • EuclideanSpace.single j 1) := by
            rw [eq_div_iff (sub_ne_zero.mpr hj_neg.ne')] at hslope
            simpa [mul_comm] using hslope.symm
          have hg0 : g 0 - g (h j) = f (pts k) - f (pts k + h j • EuclideanSpace.single j 1) := by
            simp [g]
          linarith
        rw [hdif, ← mul_sub, abs_mul]
        have hbd := (hδ_ball (hpts_ball k hk θ hθ_u)).2 j
        have hnormj : |h j| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
        exact mul_le_mul hnormj hbd (abs_nonneg _) (norm_nonneg h)
  have hsum_L : L h = ∑ k ∈ Finset.range n,
      if hk : k < n then h ⟨k, hk⟩ * partialDeriv ⟨k, hk⟩ f x else 0 := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      if hk : k < n then h ⟨k, hk⟩ * partialDeriv ⟨k, hk⟩ f x else 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [j.isLt, ↓reduceDIte, Fin.eta]
    rfl
  have htele : f (x + h) - f x = ∑ k ∈ Finset.range n, (f (pts (k + 1)) - f (pts k)) := by
    rw [Finset.sum_range_sub (fun k ↦ f (pts k)) n, hpts_n, hpts_zero]
  rw [Real.norm_eq_abs, htele, hsum_L, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hfrac : c * ((n : ℝ) / ((n : ℝ) + 1)) ≤ c :=
    mul_le_of_le_one_right hc.le (div_le_one_of_le₀ (by linarith) (by positivity))
  calc ∑ k ∈ Finset.range n, |f (pts (k + 1)) - f (pts k) -
          if hk : k < n then h ⟨k, hk⟩ * partialDeriv ⟨k, hk⟩ f x else 0|
      ≤ ∑ _k ∈ Finset.range n, ‖h‖ * (c / ((n : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' : k < n := Finset.mem_range.mp hk
        simpa [hk'] using hstep_bound k hk'
    _ = (n : ℝ) * (‖h‖ * (c / ((n : ℝ) + 1))) := by simp
    _ = ‖h‖ * (c * ((n : ℝ) / ((n : ℝ) + 1))) := by ring
    _ ≤ ‖h‖ * c := mul_le_mul_of_nonneg_left hfrac (norm_nonneg h)
    _ = c * ‖h‖ := mul_comm _ _

private lemma contDiffOn_of_hasContinuousPartialDerivsOn {n : ℕ} (k : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasContinuousPartialDerivsOn k U f) : ContDiffOn ℝ k f U := by
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr hf
  | succ k ih =>
    rcases hf with ⟨_, hdiff, hpd⟩
    have hcont_pd : ∀ j : Fin n, ContinuousOn (partialDeriv j f) U := fun j ↦ by
      cases k with
      | zero => exact hpd j
      | succ k' => exact (hpd j).1
    have hhasF : ∀ x ∈ U, HasFDerivAt f
        (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (partialDeriv j f x)) x :=
      fun x hx ↦ hasFDerivAt_of_partialDeriv hU hdiff hcont_pd hx
    have hdiff_on : DifferentiableOn ℝ f U :=
      fun x hx ↦ (hhasF x hx).differentiableAt.differentiableWithinAt
    have hfderiv_cd : ContDiffOn ℝ k (fderiv ℝ f) U := by
      have hcd_sum : ContDiffOn ℝ k
          (fun x ↦ ∑ j : Fin n,
            (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (partialDeriv j f x)) U := by
        refine ContDiffOn.sum fun j _ ↦ ?_
        exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℝ
          (EuclideanSpace.proj (𝕜 := ℝ) j)).contDiff.comp_contDiffOn (ih (hpd j))
      exact hcd_sum.congr fun x hx ↦ (hhasF x hx).fderiv
    have hsucc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) f U :=
      (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
        ⟨hdiff_on, fun hk ↦ by simp at hk, hfderiv_cd⟩
    simpa [Nat.cast_add, Nat.cast_one] using hsucc

/-- On an open set $U \subseteq \mathbb{R}^n$, a real function $f$ is smooth (`ContDiffOn ℝ ∞ f U`)
if and only if it has continuous coordinate partial derivatives of all orders on $U$. -/
theorem contDiffOn_infty_iff_forall_hasContinuousPartialDerivsOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    ContDiffOn ℝ ∞ f U ↔ ∀ k : ℕ, HasContinuousPartialDerivsOn k U f := by
  constructor
  · intro hf k
    exact hasContinuousPartialDerivsOn_of_contDiffOn k hU
      (hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  · intro h
    rw [contDiffOn_infty]
    intro k
    exact contDiffOn_of_hasContinuousPartialDerivsOn k hU (h k)

/-- A map $f : \mathbb{R}^m \to \mathbb{R}^n$ is smooth on $U$ if and only if each coordinate
component $x \mapsto f(x)_i$ is smooth on $U$. -/
theorem contDiffOn_infty_euclidean_iff_coord {m n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    ContDiffOn ℝ ∞ f U ↔ ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x ↦ f x i) U := by
  constructor
  · intro hf i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hf
  · intro hcoord
    rw [← (EuclideanSpace.equiv (Fin n) ℝ).comp_contDiffOn_iff]
    exact contDiffOn_pi.mpr hcoord

end Papers.arxiv_2604_23871
