module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Hu, Y. Q. Ji, D. H. Liang, "On the
   Power Set of Quasinilpotent Operators in Banach Spaces", arXiv:2607.01614v1,
   https://arxiv.org/abs/2607.01614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Dilation

/-!
# Core Definitions for Power Sets of Quasinilpotent Operators and Uniform Multiplicity Infinity

This module defines the foundational objects for the formalization of *On the Power Set of
Quasinilpotent Operators in Banach Spaces* (`arXiv:2607.01614`, Hu--Ji--Liang):
* Quasinilpotent bounded linear operators (`spectrum ℂ T = {0}`), power indices $k_T(x)$, and
  the power set $\Lambda(T) = \{k_T(x) : x \neq 0\}$, along with basic remarks (bounds in $[0,1]$,
  scale invariance, dilation invariance, and similarity invariance) and the Douglas--Yang
  hyperinvariant subspace theorem.
* Right-closed subsets of $\mathbb{R}$ and right closures.
* Systems of matrix units in $\mathcal{B}(X)$ and Banach spaces of uniform multiplicity infinity
  (general, finite index $n$, and infinite index), together with isomorphism invariance.

## Main declarations

* `Papers.«arxiv-2607.01614».IsQuasinilpotentOp`, `Papers.«arxiv-2607.01614».powerIndex`,
  `Papers.«arxiv-2607.01614».powerSet`
* `Papers.«arxiv-2607.01614».IsQuasinilpotentOp.powerSet_subset_Icc`,
  `Papers.«arxiv-2607.01614».IsQuasinilpotentOp.powerIndex_smul`,
  `Papers.«arxiv-2607.01614».IsQuasinilpotentOp.powerSet_smul_op`,
  `Papers.«arxiv-2607.01614».IsQuasinilpotentOp.powerSet_conj_equiv`
* `Papers.«arxiv-2607.01614».hyperinvSubspace`,
  `Papers.«arxiv-2607.01614».hyperinvSubspaceSubmodule`,
  `Papers.«arxiv-2607.01614».hyperinvSubspace_invariant`,
  `Papers.«arxiv-2607.01614».exists_nontrivial_hyperinvariant_of_two_closed`
* `Papers.«arxiv-2607.01614».IsRightClosed`, `Papers.«arxiv-2607.01614».rightClosure`
* `Papers.«arxiv-2607.01614».MatrixUnitSystem`,
  `Papers.«arxiv-2607.01614».HasUniformMultiplicityInfinity`,
  `Papers.«arxiv-2607.01614».HasUniformMultiplicityInfinityOfFiniteIndex`,
  `Papers.«arxiv-2607.01614».HasUniformMultiplicityInfinityOfInfiniteIndex`

## Source correspondence

Compiled source: `PowerSet_BanachSpace.tex` (`arXiv:2607.01614`).
* Quasinilpotent operator (`L279`): `IsQuasinilpotentOp`.
* Power index & power set (`L286-291`): `powerIndex`, `powerSet`.
* Remarks (1)--(4) (`L292-308`): `norm_resolvent_apply_bounds`, `powerSet_subset_Icc`,
  `tendsto_norm_resolvent`, `powerIndex_smul`, `powerSet_eq_image_sphere`, `powerSet_smul_op`,
  `powerSet_conj_equiv`.
* `\label{pthy}` (`L313-320`): `hyperinvSubspace`, `hyperinvSubspaceSubmodule`,
  `hyperinvSubspace_invariant`, `exists_nontrivial_hyperinvariant_of_two_closed`.
* Right closed & right closure (`L326`, `L982`): `IsRightClosed`, `rightClosure`.
* `\label{I:uniform}` (`L356-371`) & indices (`L562-564`): `MatrixUnitSystem`,
  `HasUniformMultiplicityInfinity`, `HasUniformMultiplicityInfinityOfFiniteIndex`,
  `HasUniformMultiplicityInfinityOfInfiniteIndex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_01614

open Filter Set Topology
open scoped ENNReal NNReal

section Quasinilpotent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded linear operator `T` on a complex normed space is quasinilpotent if its spectrum
equals `{0}`. -/
def IsQuasinilpotentOp (T : X →L[ℂ] X) : Prop :=
  spectrum ℂ T = {0}

theorem isQuasinilpotentOp_def {T : X →L[ℂ] X} :
    IsQuasinilpotentOp T ↔ spectrum ℂ T = {0} := Iff.rfl

@[simp, grind =]
theorem isQuasinilpotentOp_iff {T : X →L[ℂ] X} :
    IsQuasinilpotentOp T ↔ spectrum ℂ T = {0} := Iff.rfl

/-- An operator with spectrum `{0}` forces the underlying space to be nontrivial. -/
theorem IsQuasinilpotentOp.nontrivial {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) :
    Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have h0 : (0 : ℂ) ∈ spectrum ℂ T := by rw [hT]; exact Set.mem_singleton 0
  rw [spectrum.mem_iff] at h0
  exact h0 (isUnit_of_subsingleton _)

/-- Every nonzero complex scalar lies in the resolvent set of a quasinilpotent operator. -/
theorem IsQuasinilpotentOp.mem_resolventSet {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {lam : ℂ} (hlam : lam ≠ 0) : lam ∈ resolventSet ℂ T := by
  rw [spectrum.mem_resolventSet_iff, ← spectrum.notMem_iff, hT, Set.mem_singleton_iff]
  exact hlam

/-- For `lam ≠ 0`, `lam • 1 - T` is a unit when `T` is quasinilpotent. -/
theorem IsQuasinilpotentOp.isUnit_sub {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {lam : ℂ} (hlam : lam ≠ 0) : IsUnit (algebraMap ℂ (X →L[ℂ] X) lam - T) :=
  hT.mem_resolventSet hlam

/-- For `lam ≠ 0`, `(lam • 1 - T) * resolvent T lam = 1`. -/
theorem IsQuasinilpotentOp.sub_mul_resolvent {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {lam : ℂ} (hlam : lam ≠ 0) :
    (algebraMap ℂ (X →L[ℂ] X) lam - T) * resolvent T lam = 1 := by
  rw [spectrum.resolvent_eq (hT.mem_resolventSet hlam)]
  exact (hT.isUnit_sub hlam).mul_val_inv

/-- For `lam ≠ 0`, `resolvent T lam * (lam • 1 - T) = 1`. -/
theorem IsQuasinilpotentOp.resolvent_mul_sub {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {lam : ℂ} (hlam : lam ≠ 0) :
    resolvent T lam * (algebraMap ℂ (X →L[ℂ] X) lam - T) = 1 := by
  rw [spectrum.resolvent_eq (hT.mem_resolventSet hlam)]
  exact (hT.isUnit_sub hlam).val_inv_mul

/-- Basic resolvent-vector norm sandwich for `lam ≠ 0` and any `x : X`:
`‖x‖ / (‖lam‖ + ‖T‖) ≤ ‖resolvent T lam x‖ ≤ ‖resolvent T lam‖ * ‖x‖`. -/
theorem IsQuasinilpotentOp.norm_resolvent_apply_bounds {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {lam : ℂ} (hlam : lam ≠ 0) (x : X) :
    ‖x‖ / (‖lam‖ + ‖T‖) ≤ ‖resolvent T lam x‖ ∧
      ‖resolvent T lam x‖ ≤ ‖resolvent T lam‖ * ‖x‖ := by
  refine ⟨?_, (resolvent T lam).le_opNorm x⟩
  have hpos : 0 < ‖lam‖ + ‖T‖ := by positivity
  rw [div_le_iff₀ hpos]
  have hx : x = (algebraMap ℂ (X →L[ℂ] X) lam - T) (resolvent T lam x) := by
    have h1 := congrArg (fun f : X →L[ℂ] X ↦ f x) (hT.sub_mul_resolvent hlam)
    simpa [mul_apply_eq_comp, one_apply_eq_self] using h1.symm
  calc ‖x‖ = ‖(algebraMap ℂ (X →L[ℂ] X) lam - T) (resolvent T lam x)‖ := by rw [← hx]
    _ = ‖lam • resolvent T lam x - T (resolvent T lam x)‖ := by
        simp [Algebra.algebraMap_eq_smul_one]
    _ ≤ ‖lam • resolvent T lam x‖ + ‖T (resolvent T lam x)‖ :=
        norm_sub_le _ _
    _ ≤ ‖lam‖ * ‖resolvent T lam x‖ + ‖T‖ * ‖resolvent T lam x‖ := by
        rw [norm_smul]; exact add_le_add le_rfl (T.le_opNorm _)
    _ = ‖resolvent T lam x‖ * (‖lam‖ + ‖T‖) := by ring

/-- For quasinilpotent `T`, `lam ≠ 0`, and `x ≠ 0`, `‖resolvent T lam x‖ > 0`. -/
theorem IsQuasinilpotentOp.norm_resolvent_apply_pos {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {lam : ℂ} (hlam : lam ≠ 0) {x : X} (hx : x ≠ 0) :
    0 < ‖resolvent T lam x‖ :=
  lt_of_lt_of_le
    (div_pos (norm_pos_iff.mpr hx)
      (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hlam) (norm_nonneg T)))
    (hT.norm_resolvent_apply_bounds hlam x).1

variable [CompleteSpace X]

/-- On a nontrivial complex Banach space, `spectrum ℂ T = {0}` is equivalent to `IsQuasinilpotent T`
(`gelfandRadius T = 0`). -/
theorem isQuasinilpotentOp_iff_isQuasinilpotent [Nontrivial X] {T : X →L[ℂ] X} :
    IsQuasinilpotentOp T ↔ IsQuasinilpotent T := by
  rw [isQuasinilpotentOp_def, isQuasinilpotent_iff_spectrum_subset_singleton_zero]
  constructor
  · intro h; rw [h]
  · intro h
    obtain ⟨z, hz⟩ := spectrum.nonempty T
    have hz0 : z = 0 := Set.mem_singleton_iff.mp (h hz)
    exact Set.Subset.antisymm h (Set.singleton_subset_iff.mpr (hz0 ▸ hz))

/-- Every quasinilpotent operator satisfies `IsQuasinilpotent T`. -/
theorem IsQuasinilpotentOp.isQuasinilpotent {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) :
    IsQuasinilpotent T := by
  have : Nontrivial X := hT.nontrivial
  exact isQuasinilpotentOp_iff_isQuasinilpotent.mp hT

/-- Lower bound `‖lam‖⁻¹ ≤ ‖resolvent T lam‖` for any quasinilpotent operator and `lam ≠ 0`. -/
theorem IsQuasinilpotentOp.inv_norm_le_norm_resolvent {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {lam : ℂ} (hlam : lam ≠ 0) :
    ‖lam‖⁻¹ ≤ ‖resolvent T lam‖ := by
  by_contra! hlt
  have hmul : ‖lam • resolvent T lam‖ < 1 := by
    rw [norm_smul]
    exact (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hlam)).trans_eq
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hlam))
  have hunit1 : IsUnit (1 - lam • resolvent T lam) :=
    isUnit_one_sub_of_norm_lt_one hmul
  have hid : 1 - lam • resolvent T lam = (-T) * resolvent T lam := by
    have h1 : (algebraMap ℂ (X →L[ℂ] X) lam - T) * resolvent T lam = 1 :=
      hT.sub_mul_resolvent hlam
    have h2 : algebraMap ℂ (X →L[ℂ] X) lam * resolvent T lam =
        lam • resolvent T lam := Algebra.smul_def lam (resolvent T lam)
    calc 1 - lam • resolvent T lam
        = (algebraMap ℂ (X →L[ℂ] X) lam - T) * resolvent T lam -
            algebraMap ℂ (X →L[ℂ] X) lam * resolvent T lam := by rw [h1, h2]
      _ = (-T) * resolvent T lam := by rw [sub_mul, neg_mul]; abel
  rw [hid] at hunit1
  have hcomm : Commute (-T) (resolvent T lam) := by
    have hc : Commute (algebraMap ℂ (X →L[ℂ] X) lam - T) (resolvent T lam) := by
      rw [Commute, SemiconjBy, hT.sub_mul_resolvent hlam, hT.resolvent_mul_sub hlam]
    have hcomm1 : Commute (algebraMap ℂ (X →L[ℂ] X) lam) (resolvent T lam) :=
      Algebra.commutes lam _
    simpa using (hc.sub_left hcomm1).neg_left
  have hunitT : IsUnit (-T) := (hcomm.isUnit_mul_iff.mp hunit1).1
  have h0 : (0 : ℂ) ∈ spectrum ℂ T := by rw [hT]; exact Set.mem_singleton 0
  rw [spectrum.mem_iff, map_zero, zero_sub] at h0
  exact h0 hunitT

/-- As `lam → 0` along `𝓝[≠] 0`, `‖resolvent T lam‖ → ∞`. -/
theorem IsQuasinilpotentOp.tendsto_norm_resolvent {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) :
    Tendsto (fun lam : ℂ ↦ ‖resolvent T lam‖) (𝓝[≠] 0) atTop := by
  refine Filter.tendsto_atTop_mono' (f₁ := fun lam : ℂ ↦ ‖lam‖⁻¹) (𝓝[≠] (0 : ℂ)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact hT.inv_norm_le_norm_resolvent hlam
  · exact tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero

end Quasinilpotent

section PowerSet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The Douglas--Yang power index $k_T(x)$ of a nonzero vector $x$ with respect to a
quasinilpotent operator $T$. -/
noncomputable def powerIndex (T : X →L[ℂ] X) (x : X) : ℝ :=
  limsup (fun lam : ℂ ↦
    Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖)
    (𝓝[≠] (0 : ℂ))

theorem powerIndex_def (T : X →L[ℂ] X) (x : X) :
    powerIndex T x = limsup (fun lam : ℂ ↦
      Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖)
      (𝓝[≠] (0 : ℂ)) := (rfl)

/-- The Douglas--Yang power set $\Lambda(T) = \{k_T(x) : x \neq 0\}$ of an operator `T`. -/
def powerSet (T : X →L[ℂ] X) : Set ℝ :=
  {k : ℝ | ∃ x : X, x ≠ 0 ∧ powerIndex T x = k}

theorem powerSet_def (T : X →L[ℂ] X) :
    powerSet T = {k : ℝ | ∃ x : X, x ≠ 0 ∧ powerIndex T x = k} := (rfl)

@[simp, grind =]
theorem mem_powerSet_iff {T : X →L[ℂ] X} {k : ℝ} :
    k ∈ powerSet T ↔ ∃ x : X, x ≠ 0 ∧ powerIndex T x = k := Iff.rfl

theorem powerIndex_mem_powerSet {T : X →L[ℂ] X} {x : X} (hx : x ≠ 0) :
    powerIndex T x ∈ powerSet T := ⟨x, hx, rfl⟩

private lemma limsup_add_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f g : ι → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hbu : l.IsBoundedUnder (· ≤ ·) g)
    (hbl : l.IsBoundedUnder (· ≥ ·) g) :
    limsup (fun x ↦ f x + g x) l = a + limsup g l := by
  obtain ⟨B, hB⟩ := hbu.eventually_le
  obtain ⟨b, hb⟩ := hbl.eventually_ge
  have hcob : l.IsCoboundedUnder (· ≤ ·) g := hbl.isCoboundedUnder_le
  have hbu_fg : l.IsBoundedUnder (· ≤ ·) (fun x ↦ f x + g x) := by
    refine Filter.isBoundedUnder_of_eventually_le (a := a + 1 + B) ?_
    filter_upwards [hf.eventually (eventually_le_nhds (lt_add_one a)), hB] with x hfx hgx
    linarith
  have hcob_fg : l.IsCoboundedUnder (· ≤ ·) (fun x ↦ f x + g x) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le l (x := a - 1 + b) ?_
    filter_upwards [hf.eventually (eventually_ge_nhds (sub_one_lt a)), hb] with x hfx hgx
    linarith
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 : ∀ᶠ x in l, f x + g x ≤ (a + ε) + g x := by
      filter_upwards [hf.eventually (eventually_le_nhds (by linarith : a < a + ε))] with x hfx
      linarith
    have h2 : l.IsBoundedUnder (· ≤ ·) (fun x ↦ (a + ε) + g x) :=
      Filter.isBoundedUnder_of_eventually_le (a := a + ε + B) (hB.mono fun x hx ↦ by linarith)
    have hcob2 : l.IsCoboundedUnder (· ≤ ·) (fun x ↦ (a + ε) + g x) :=
      Filter.isCoboundedUnder_le_of_eventually_le l (x := a + ε + b)
        (hb.mono fun x hx ↦ by linarith)
    have h3 : limsup (fun x ↦ (a + ε) + g x) l = (a + ε) + limsup g l := by
      let iso : ℝ ≃o ℝ := OrderIso.addLeft (a + ε)
      simpa [iso] using (iso.limsup_apply (f := l) (u := g) hbu hcob h2 hcob2).symm
    calc limsup (fun x ↦ f x + g x) l ≤ limsup (fun x ↦ (a + ε) + g x) l :=
          limsup_le_limsup h1 hcob_fg h2
      _ = a + limsup g l + ε := by rw [h3]; ring
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 : ∀ᶠ x in l, (a - ε) + g x ≤ f x + g x := by
      filter_upwards [hf.eventually (eventually_ge_nhds (by linarith : a - ε < a))] with x hfx
      linarith
    have hbu_c : l.IsBoundedUnder (· ≤ ·) (fun x ↦ (a - ε) + g x) :=
      Filter.isBoundedUnder_of_eventually_le (a := a - ε + B) (hB.mono fun x hx ↦ by linarith)
    have hcob_c : l.IsCoboundedUnder (· ≤ ·) (fun x ↦ (a - ε) + g x) :=
      Filter.isCoboundedUnder_le_of_eventually_le l (x := a - ε + b)
        (hb.mono fun x hx ↦ by linarith)
    have h3 : limsup (fun x ↦ (a - ε) + g x) l = (a - ε) + limsup g l := by
      let iso : ℝ ≃o ℝ := OrderIso.addLeft (a - ε)
      simpa [iso] using (iso.limsup_apply (f := l) (u := g) hbu hcob hbu_c hcob_c).symm
    have hle : (a - ε) + limsup g l ≤ limsup (fun x ↦ f x + g x) l := by
      rw [← h3]
      exact limsup_le_limsup h1 hcob_c hbu_fg
    linarith

private lemma limsup_div_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {n d g : ι → ℝ} (hndiff : Tendsto (fun x ↦ n x - g x) l (𝓝 0))
    (hd : Tendsto d l (𝓝 1)) (hbu : l.IsBoundedUnder (· ≤ ·) g)
    (hbl : l.IsBoundedUnder (· ≥ ·) g) :
    limsup (fun x ↦ n x / d x) l = limsup g l := by
  obtain ⟨B, hB⟩ := hbu.eventually_le
  obtain ⟨b, hb⟩ := hbl.eventually_ge
  have hgb : ∀ᶠ x in l, ‖g x‖ ≤ max |B| |b| := by
    filter_upwards [hB, hb] with x hxB hxb
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hxB.trans (le_trans (le_abs_self B) (le_max_left _ _))⟩
    calc -(max |B| |b|) ≤ -|b| := neg_le_neg (le_max_right _ _)
      _ ≤ b := neg_abs_le b
      _ ≤ g x := hxb
  have h1d : Tendsto (fun x ↦ 1 - d x) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  have hg1d : Tendsto (fun x ↦ g x * (1 - d x)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := max |B| |b| + 1
    have hM : 0 < M := by positivity
    filter_upwards [hgb, h1d.eventually (Metric.ball_mem_nhds 0 (div_pos hε hM))]
      with x hxg hx1d
    rw [Real.dist_eq, sub_zero] at hx1d
    rw [Real.dist_eq, sub_zero, abs_mul]
    calc |g x| * |1 - d x| ≤ M * |1 - d x| := by
          gcongr; exact hxg.trans (by linarith)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hx1d hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hratio_diff : Tendsto (fun x ↦ n x / d x - g x) l (𝓝 0) := by
    have heq : ∀ᶠ x in l, n x / d x - g x = ((n x - g x) + g x * (1 - d x)) / d x := by
      filter_upwards [hd.eventually_ne one_ne_zero] with x hdx
      field_simp
      ring
    have hnum : Tendsto (fun x ↦ (n x - g x) + g x * (1 - d x)) l (𝓝 0) := by
      simpa using hndiff.add hg1d
    have hdiv : Tendsto (fun x ↦ ((n x - g x) + g x * (1 - d x)) / d x) l (𝓝 (0 / 1)) :=
      hnum.div hd one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv.congr' (heq.mono fun _ h ↦ h.symm)
  have heq_fg : (fun x ↦ n x / d x) = (fun x ↦ (n x / d x - g x) + g x) := by
    ext x; ring
  rw [heq_fg, limsup_add_of_tendsto hratio_diff hbu hbl, zero_add]

variable [CompleteSpace X]

/-- Eventually along `𝓝[≠] 0`, `1 < ‖resolvent T lam‖` and `0 < Real.log ‖resolvent T lam‖`. -/
theorem IsQuasinilpotentOp.eventually_log_norm_resolvent_pos {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) :
    ∀ᶠ lam : ℂ in 𝓝[≠] 0, 1 < ‖resolvent T lam‖ ∧
      0 < Real.log ‖resolvent T lam‖ := by
  filter_upwards [hT.tendsto_norm_resolvent.eventually_gt_atTop 1] with lam hgt
  exact ⟨hgt, Real.log_pos hgt⟩

/-- For a quasinilpotent operator `T` and `x ≠ 0`, the resolvent-log ratio is eventually sandwiched
between `Real.log (‖x‖ / (1 + ‖T‖)) / Real.log ‖resolvent T lam‖` and
`1 + Real.log ‖x‖ / Real.log ‖resolvent T lam‖`. -/
theorem IsQuasinilpotentOp.eventually_ratio_bounds {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {x : X} (hx : x ≠ 0) :
    (∀ᶠ lam : ℂ in 𝓝[≠] 0,
      Real.log (‖x‖ / (1 + ‖T‖)) / Real.log ‖resolvent T lam‖ ≤
        Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖) ∧
    (∀ᶠ lam : ℂ in 𝓝[≠] 0,
      Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖ ≤
        1 + Real.log ‖x‖ / Real.log ‖resolvent T lam‖) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := hT.eventually_log_norm_resolvent_pos
  have hball : ∀ᶠ lam : ℂ in 𝓝[≠] 0, ‖lam‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with lam hlam
    simpa [Metric.mem_ball, dist_zero_right] using hlam
  have hne : ∀ᶠ lam : ℂ in 𝓝[≠] 0, lam ≠ 0 := self_mem_nhdsWithin
  refine ⟨?_, ?_⟩
  · filter_upwards [h1, hball, hne] with lam ⟨_, hlog⟩ _ hlam
    have hlowpos : 0 < ‖x‖ / (1 + ‖T‖) := div_pos hxpos (by positivity)
    have hbd : ‖x‖ / (1 + ‖T‖) ≤ ‖resolvent T lam x‖ := by
      calc ‖x‖ / (1 + ‖T‖) ≤ ‖x‖ / (‖lam‖ + ‖T‖) :=
            div_le_div_of_nonneg_left hxpos.le (by positivity) (by linarith)
        _ ≤ ‖resolvent T lam x‖ := (hT.norm_resolvent_apply_bounds hlam x).1
    exact div_le_div_of_nonneg_right (Real.log_le_log hlowpos hbd) hlog.le
  · filter_upwards [h1, hne] with lam ⟨hgt, hlog⟩ hlam
    have hbd := (hT.norm_resolvent_apply_bounds hlam x).2
    have hlow : 0 < ‖resolvent T lam x‖ :=
      lt_of_lt_of_le (div_pos hxpos (by positivity)) (hT.norm_resolvent_apply_bounds hlam x).1
    calc Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖
        ≤ Real.log (‖resolvent T lam‖ * ‖x‖) / Real.log ‖resolvent T lam‖ :=
          div_le_div_of_nonneg_right (Real.log_le_log hlow hbd) hlog.le
      _ = (Real.log ‖resolvent T lam‖ + Real.log ‖x‖) /
            Real.log ‖resolvent T lam‖ := by
          rw [Real.log_mul (zero_lt_one.trans hgt).ne' hxpos.ne']
      _ = 1 + Real.log ‖x‖ / Real.log ‖resolvent T lam‖ := by
          rw [add_div, div_self hlog.ne']

/-- For any constant `c : ℝ`, `c / Real.log ‖resolvent T lam‖ → 0` along `𝓝[≠] 0`. -/
theorem IsQuasinilpotentOp.tendsto_const_div_log_resolvent {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) (c : ℝ) :
    Tendsto (fun lam : ℂ ↦ c / Real.log ‖resolvent T lam‖) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hT.tendsto_norm_resolvent)

/-- The resolvent-log ratio is eventually bounded above and below for `x ≠ 0`. -/
theorem IsQuasinilpotentOp.isBoundedUnder_ratio {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {x : X} (hx : x ≠ 0) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun lam ↦
      Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖) ∧
    IsBoundedUnder (· ≥ ·) (𝓝[≠] (0 : ℂ)) (fun lam ↦
      Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖) := by
  obtain ⟨hlow, hupp⟩ := hT.eventually_ratio_bounds hx
  have h1 : Tendsto (fun lam : ℂ ↦ 1 + Real.log ‖x‖ / Real.log ‖resolvent T lam‖)
      (𝓝[≠] 0) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (hT.tendsto_const_div_log_resolvent _)
  have h0 := hT.tendsto_const_div_log_resolvent (Real.log (‖x‖ / (1 + ‖T‖)))
  refine ⟨?_, ?_⟩
  · refine Filter.isBoundedUnder_of_eventually_le (a := 2) ?_
    filter_upwards [hupp, h1.eventually (eventually_le_nhds (by norm_num : (1 + 0 : ℝ) < 2))]
      with lam hla hlb
    exact hla.trans hlb
  · refine Filter.isBoundedUnder_of_eventually_ge (a := -1) ?_
    filter_upwards [hlow, h0.eventually (eventually_ge_nhds (by norm_num : (-1 : ℝ) < 0))]
      with lam hla hlb
    exact hlb.trans hla

/-- Every power index of a nonzero vector is nonnegative. -/
theorem IsQuasinilpotentOp.powerIndex_nonneg {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {x : X} (hx : x ≠ 0) : 0 ≤ powerIndex T x := by
  have hbd := (hT.isBoundedUnder_ratio hx).1
  have hlow := (hT.eventually_ratio_bounds hx).1
  have h0 := hT.tendsto_const_div_log_resolvent (Real.log (‖x‖ / (1 + ‖T‖)))
  have hcob : (𝓝[≠] (0 : ℂ)).IsCoboundedUnder (· ≤ ·)
      (fun lam ↦ Real.log (‖x‖ / (1 + ‖T‖)) / Real.log ‖resolvent T lam‖) :=
    h0.isBoundedUnder_ge.isCoboundedUnder_le
  rw [powerIndex_def, ← h0.limsup_eq]
  exact limsup_le_limsup hlow hcob hbd

/-- Every power index of a nonzero vector is at most `1`. -/
theorem IsQuasinilpotentOp.powerIndex_le_one {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {x : X} (hx : x ≠ 0) : powerIndex T x ≤ 1 := by
  have hbd := (hT.isBoundedUnder_ratio hx).2
  have hupp := (hT.eventually_ratio_bounds hx).2
  have h1 : Tendsto (fun lam : ℂ ↦ 1 + Real.log ‖x‖ / Real.log ‖resolvent T lam‖)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hT.tendsto_const_div_log_resolvent _)
  rw [powerIndex_def, ← h1.limsup_eq]
  exact limsup_le_limsup hupp hbd.isCoboundedUnder_le h1.isBoundedUnder_le

/-- For every quasinilpotent operator `T`, `powerSet T ⊆ Set.Icc 0 1`. -/
theorem IsQuasinilpotentOp.powerSet_subset_Icc {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) :
    powerSet T ⊆ Set.Icc 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hT.powerIndex_nonneg hx, hT.powerIndex_le_one hx⟩

/-- Scalar invariance of the power index: `k_T(α • x) = k_T(x)` for `α ≠ 0` and `x ≠ 0`. -/
theorem IsQuasinilpotentOp.powerIndex_smul {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {α : ℂ} (hα : α ≠ 0) {x : X} (hx : x ≠ 0) :
    powerIndex T (α • x) = powerIndex T x := by
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hratio : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
      Real.log ‖resolvent T lam (α • x)‖ / Real.log ‖resolvent T lam‖ =
        Real.log ‖α‖ / Real.log ‖resolvent T lam‖ +
          Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖ := by
    filter_upwards [hT.eventually_log_norm_resolvent_pos, self_mem_nhdsWithin]
      with lam ⟨_, _⟩ hlam
    have hrx : 0 < ‖resolvent T lam x‖ := hT.norm_resolvent_apply_pos hlam hx
    rw [map_smul, norm_smul, Real.log_mul hαn.ne' hrx.ne', add_div]
  rw [powerIndex_def, limsup_congr hratio,
    limsup_add_of_tendsto (hT.tendsto_const_div_log_resolvent (Real.log ‖α‖))
      (hT.isBoundedUnder_ratio hx).1 (hT.isBoundedUnder_ratio hx).2, zero_add, powerIndex_def]

/-- The power set of a quasinilpotent operator is realized on unit vectors:
`Λ(T) = {k_T(x) : ‖x‖ = 1}`. -/
theorem IsQuasinilpotentOp.powerSet_eq_image_sphere {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) :
    powerSet T = {k : ℝ | ∃ x : X, ‖x‖ = 1 ∧ powerIndex T x = k} := by
  ext k
  simp only [mem_powerSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(‖x‖⁻¹ : ℂ) • x, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · exact hT.powerIndex_smul
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))) hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero), rfl⟩

omit [CompleteSpace X] in
/-- Quasinilpotence is invariant under nonzero scalar dilation. -/
theorem isQuasinilpotentOp_smul_iff {T : X →L[ℂ] X} {α : ℂ} (hα : α ≠ 0) :
    IsQuasinilpotentOp (α • T) ↔ IsQuasinilpotentOp T := by
  have hspec : spectrum ℂ (α • T) = (α • ·) '' spectrum ℂ T := by
    ext z
    simp only [spectrum.mem_iff, Set.mem_image, smul_eq_mul]
    constructor
    · intro hz
      refine ⟨z / α, ?_, mul_div_cancel₀ z hα⟩
      intro hu
      apply hz
      have hfac : algebraMap ℂ (X →L[ℂ] X) z - α • T =
          α • (algebraMap ℂ (X →L[ℂ] X) (z / α) - T) := by
        rw [smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          smul_smul, mul_div_cancel₀ z hα]
      rw [hfac]
      exact IsUnit.smul (Units.mk0 α hα) hu
    · rintro ⟨w, hw, rfl⟩ hu
      apply hw
      have hfac : algebraMap ℂ (X →L[ℂ] X) (α * w) - α • T =
          α • (algebraMap ℂ (X →L[ℂ] X) w - T) := by
        rw [smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      rw [hfac] at hu
      have hinv : IsUnit (α⁻¹ • (α • (algebraMap ℂ (X →L[ℂ] X) w - T))) :=
        IsUnit.smul (Units.mk0 α⁻¹ (inv_ne_zero hα)) hu
      simpa [smul_smul, inv_mul_cancel₀ hα] using hinv
  rw [isQuasinilpotentOp_def, isQuasinilpotentOp_def, hspec]
  constructor
  · intro h
    ext w
    have : α * w ∈ (α • ·) '' spectrum ℂ T ↔ α * w ∈ ({0} : Set ℂ) := by rw [h]
    simp only [Set.mem_image, smul_eq_mul, mul_eq_mul_left_iff, hα, or_false, exists_eq_right,
      Set.mem_singleton_iff, mul_eq_zero] at this
    simpa [Set.mem_singleton_iff] using this
  · intro h
    rw [h]
    simp

/-- For `α ≠ 0`, the power set is invariant under scalar dilation: `Λ(α • T) = Λ(T)`. -/
theorem IsQuasinilpotentOp.powerSet_smul_op {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {α : ℂ} (hα : α ≠ 0) : powerSet (α • T) = powerSet T := by
  have hαT : IsQuasinilpotentOp (α • T) := (isQuasinilpotentOp_smul_iff hα).mpr hT
  have hres : ∀ lam : ℂ, lam ≠ 0 →
      resolvent (α • T) lam = α⁻¹ • resolvent T (lam / α) := by
    intro lam hlam
    have hlam' : lam / α ≠ 0 := div_ne_zero hlam hα
    rw [spectrum.resolvent_eq (hαT.mem_resolventSet hlam),
      spectrum.resolvent_eq (hT.mem_resolventSet hlam')]
    set u := (hT.isUnit_sub hlam').unit
    have hfac : algebraMap ℂ (X →L[ℂ] X) lam - α • T =
        α • (algebraMap ℂ (X →L[ℂ] X) (lam / α) - T) := by
      rw [smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_smul, mul_div_cancel₀ lam hα]
    have hmul : (algebraMap ℂ (X →L[ℂ] X) lam - α • T) * (α⁻¹ • (↑u⁻¹ : X →L[ℂ] X)) = 1 := by
      rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hα, one_smul]; exact u.mul_inv
    have hmul2 : (α⁻¹ • (↑u⁻¹ : X →L[ℂ] X)) * (algebraMap ℂ (X →L[ℂ] X) lam - α • T) = 1 := by
      rw [hfac, smul_mul_smul_comm, inv_mul_cancel₀ hα, one_smul]; exact u.inv_mul
    let v : (X →L[ℂ] X)ˣ := ⟨algebraMap ℂ (X →L[ℂ] X) lam - α • T,
      α⁻¹ • (↑u⁻¹ : X →L[ℂ] X), hmul, hmul2⟩
    have hv_eq : v = (hαT.isUnit_sub hlam).unit := Units.ext rfl
    exact congrArg (fun w : (X →L[ℂ] X)ˣ ↦ (↑w⁻¹ : X →L[ℂ] X)) hv_eq.symm
  have hid_index : ∀ x : X, x ≠ 0 → powerIndex (α • T) x = powerIndex T x := by
    intro x hx
    have hαpos : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hα)
    let g : ℂ → ℝ := fun mu ↦
      Real.log ‖resolvent T mu x‖ / Real.log ‖resolvent T mu‖
    have hmap : Filter.map (fun lam : ℂ ↦ lam / α) (𝓝[≠] 0) = 𝓝[≠] 0 := by
      let h : ℂ ≃ₜ ℂ :=
        { toFun := fun z ↦ z / α
          invFun := fun z ↦ z * α
          left_inv := fun z ↦ div_mul_cancel₀ z hα
          right_inv := fun z ↦ mul_div_cancel_right₀ z hα
          continuous_toFun := continuous_id.div_const α
          continuous_invFun := continuous_id.mul_const α }
      have h0 : h 0 = 0 := zero_div α
      have hmap_nhds : Filter.map h (𝓝 (0 : ℂ)) = 𝓝 (0 : ℂ) := by
        have hm := h.map_nhds_eq (0 : ℂ)
        rw [h0] at hm
        exact hm
      have hfn : (fun lam : ℂ ↦ lam / α) = (h : ℂ → ℂ) := rfl
      calc Filter.map (fun lam : ℂ ↦ lam / α) (𝓝[≠] 0)
          = Filter.map h (𝓝 (0 : ℂ) ⊓ 𝓟 ({0}ᶜ)) := by rw [hfn]; rfl
        _ = Filter.map h (𝓝 0) ⊓ Filter.map h (𝓟 ({0}ᶜ)) := by
            rw [Filter.map_inf h.injective]
        _ = 𝓝 0 ⊓ 𝓟 (h '' ({0}ᶜ)) := by rw [hmap_nhds, Filter.map_principal]
        _ = 𝓝[≠] 0 := by
            congr 2; ext z
            change (∃ w ∈ ({0}ᶜ : Set ℂ), w / α = z) ↔ z ∈ ({0}ᶜ : Set ℂ)
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨w, hw, rfl⟩; exact div_ne_zero hw hα
            · intro hz; exact ⟨z * α, mul_ne_zero hz hα, mul_div_cancel_right₀ z hα⟩
    have hcomp : powerIndex T x = limsup (fun lam ↦ g (lam / α)) (𝓝[≠] 0) := by
      change limsup g (𝓝[≠] 0) = limsup (g ∘ (· / α)) (𝓝[≠] 0)
      nth_rw 1 [← hmap]
      exact (Filter.limsup_comp g (· / α) (𝓝[≠] 0)).symm
    have hg_tend : Tendsto (fun lam : ℂ ↦ Real.log ‖resolvent T (lam / α)‖)
        (𝓝[≠] 0) atTop := by
      have : (fun lam : ℂ ↦ Real.log ‖resolvent T (lam / α)‖) =
          (fun mu : ℂ ↦ Real.log ‖resolvent T mu‖) ∘ (· / α) := rfl
      rw [this]
      exact (Real.tendsto_log_atTop.comp hT.tendsto_norm_resolvent).comp
        (Tendsto.mono_left (le_of_eq hmap) tendsto_id)
    have hpos1 : ∀ᶠ lam : ℂ in 𝓝[≠] 0, 1 < ‖resolvent T (lam / α)‖ := by
      have := hT.tendsto_norm_resolvent.eventually_gt_atTop 1
      rw [← hmap, Filter.eventually_map] at this
      exact this
    have hdenom_tend : Tendsto (fun lam : ℂ ↦
        Real.log ‖resolvent (α • T) lam‖ /
          Real.log ‖resolvent T (lam / α)‖) (𝓝[≠] 0) (𝓝 1) := by
      have hev : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
          Real.log ‖resolvent (α • T) lam‖ /
            Real.log ‖resolvent T (lam / α)‖ =
            1 + Real.log ‖α⁻¹‖ / Real.log ‖resolvent T (lam / α)‖ := by
        filter_upwards [hpos1, self_mem_nhdsWithin] with lam hgt hlam
        have hlogp : 0 < Real.log ‖resolvent T (lam / α)‖ := Real.log_pos hgt
        rw [hres lam hlam, norm_smul, Real.log_mul hαpos.ne' (zero_lt_one.trans hgt).ne',
          add_div, div_self hlogp.ne', add_comm]
      have h0 : Tendsto (fun lam : ℂ ↦
          1 + Real.log ‖α⁻¹‖ / Real.log ‖resolvent T (lam / α)‖)
          (𝓝[≠] 0) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hg_tend)
      simpa using h0.congr' (hev.mono fun _ h ↦ h.symm)
    have hnum_diff : Tendsto (fun lam : ℂ ↦
        Real.log ‖resolvent (α • T) lam x‖ /
          Real.log ‖resolvent T (lam / α)‖ - g (lam / α)) (𝓝[≠] 0) (𝓝 0) := by
      have hev : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
          Real.log ‖resolvent (α • T) lam x‖ /
            Real.log ‖resolvent T (lam / α)‖ - g (lam / α) =
            Real.log ‖α⁻¹‖ / Real.log ‖resolvent T (lam / α)‖ := by
        filter_upwards [hpos1, self_mem_nhdsWithin] with lam hgt hlam
        have hrx : 0 < ‖resolvent T (lam / α) x‖ :=
          hT.norm_resolvent_apply_pos (div_ne_zero hlam hα) hx
        simp only [g, hres lam hlam, smul_apply, norm_smul,
          Real.log_mul hαpos.ne' hrx.ne', add_div]
        ring
      exact (tendsto_const_nhds.div_atTop hg_tend).congr' (hev.mono fun _ h ↦ h.symm)
    have hbu_g : (𝓝[≠] (0 : ℂ)).IsBoundedUnder (· ≤ ·) (fun lam ↦ g (lam / α)) := by
      rcases (hT.isBoundedUnder_ratio hx).1 with ⟨B, hB⟩
      refine ⟨B, ?_⟩
      rw [← hmap, Filter.eventually_map] at hB
      exact hB
    have hbl_g : (𝓝[≠] (0 : ℂ)).IsBoundedUnder (· ≥ ·) (fun lam ↦ g (lam / α)) := by
      rcases (hT.isBoundedUnder_ratio hx).2 with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      rw [← hmap, Filter.eventually_map] at hb
      exact hb
    have heq_main : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
        Real.log ‖resolvent (α • T) lam x‖ /
          Real.log ‖resolvent (α • T) lam‖ =
          (Real.log ‖resolvent (α • T) lam x‖ /
            Real.log ‖resolvent T (lam / α)‖) /
          (Real.log ‖resolvent (α • T) lam‖ /
            Real.log ‖resolvent T (lam / α)‖) := by
      filter_upwards [hg_tend.eventually_gt_atTop 0] with lam hlg
      rw [div_div_div_cancel_right₀ hlg.ne']
    rw [powerIndex_def, limsup_congr heq_main, hcomp]
    exact limsup_div_eq_of_tendsto hnum_diff hdenom_tend hbu_g hbl_g
  ext k
  simp only [mem_powerSet_iff]
  exact ⟨fun ⟨x, hx, hkx⟩ ↦ ⟨x, hx, (hid_index x hx).symm.trans hkx⟩,
    fun ⟨x, hx, hkx⟩ ↦ ⟨x, hx, (hid_index x hx).trans hkx⟩⟩

/-- Similarity invariance: if `e : X ≃L[ℂ] Y` conjugates `T` to `A = e ∘ T ∘ e⁻¹`, then `A` is
quasinilpotent iff `T` is, and `powerSet A = powerSet T`. -/
theorem isQuasinilpotentOp_conj_equiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {T : X →L[ℂ] X} {A : Y →L[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hconj : A = (e : X →L[ℂ] Y).comp (T.comp (e.symm : Y →L[ℂ] X))) :
    IsQuasinilpotentOp A ↔ IsQuasinilpotentOp T := by
  have hspec : spectrum ℂ A = spectrum ℂ T := by
    ext z
    simp only [spectrum.mem_iff]
    have hsub : algebraMap ℂ (Y →L[ℂ] Y) z - A =
        (e : X →L[ℂ] Y).comp
          ((algebraMap ℂ (X →L[ℂ] X) z - T).comp (e.symm : Y →L[ℂ] X)) := by
      ext y
      simp [hconj, Algebra.algebraMap_eq_smul_one]
    rw [hsub]
    constructor <;> intro h hu
    · apply h
      rw [ContinuousLinearMap.isUnit_iff_bijective] at hu ⊢
      exact e.bijective.comp (hu.comp e.symm.bijective)
    · apply h
      have hinv : (e.symm : Y →L[ℂ] X).comp
          (((e : X →L[ℂ] Y).comp
            ((algebraMap ℂ (X →L[ℂ] X) z - T).comp (e.symm : Y →L[ℂ] X))).comp
              (e : X →L[ℂ] Y)) = algebraMap ℂ (X →L[ℂ] X) z - T := by
        ext x; simp
      rw [← hinv]
      have hu1 : IsUnit ((e : X →L[ℂ] Y).comp
          ((algebraMap ℂ (X →L[ℂ] X) z - T).comp (e.symm : Y →L[ℂ] X))) := hu
      rw [ContinuousLinearMap.isUnit_iff_bijective] at hu1 ⊢
      exact (e.symm.bijective.comp (hu1.comp e.bijective))
  simp only [isQuasinilpotentOp_def, hspec]

/-- Similarity invariance of power sets: if `e : X ≃L[ℂ] Y` conjugates quasinilpotent `T` to `A`,
then `powerIndex A (e x) = powerIndex T x` and `powerSet A = powerSet T`. -/
theorem IsQuasinilpotentOp.powerSet_conj_equiv {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {A : Y →L[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hconj : A = (e : X →L[ℂ] Y).comp (T.comp (e.symm : Y →L[ℂ] X))) :
    (∀ x : X, x ≠ 0 → powerIndex A (e x) = powerIndex T x) ∧ powerSet A = powerSet T := by
  have hA : IsQuasinilpotentOp A := (isQuasinilpotentOp_conj_equiv e hconj).mpr hT
  have : Nontrivial X := hT.nontrivial
  have hres : ∀ lam : ℂ, lam ≠ 0 →
      resolvent A lam =
        (e : X →L[ℂ] Y).comp ((resolvent T lam).comp (e.symm : Y →L[ℂ] X)) := by
    intro lam hlam
    set R := (e : X →L[ℂ] Y).comp ((resolvent T lam).comp (e.symm : Y →L[ℂ] X))
    have hsub : algebraMap ℂ (Y →L[ℂ] Y) lam - A =
        (e : X →L[ℂ] Y).comp
          ((algebraMap ℂ (X →L[ℂ] X) lam - T).comp (e.symm : Y →L[ℂ] X)) := by
      ext y; simp [hconj, Algebra.algebraMap_eq_smul_one]
    have hmul1 : (algebraMap ℂ (Y →L[ℂ] Y) lam - A) * R = 1 := by
      ext y
      have h1 := congrArg (fun f : X →L[ℂ] X ↦ e (f (e.symm y))) (hT.sub_mul_resolvent hlam)
      simpa [hsub, R, mul_apply_eq_comp, one_apply_eq_self] using h1
    have hmul2 : R * (algebraMap ℂ (Y →L[ℂ] Y) lam - A) = 1 := by
      ext y
      have h1 := congrArg (fun f : X →L[ℂ] X ↦ e (f (e.symm y))) (hT.resolvent_mul_sub hlam)
      simpa [hsub, R, mul_apply_eq_comp, one_apply_eq_self] using h1
    rw [spectrum.resolvent_eq (hA.mem_resolventSet hlam)]
    let v : (Y →L[ℂ] Y)ˣ := ⟨algebraMap ℂ (Y →L[ℂ] Y) lam - A, R, hmul1, hmul2⟩
    have hv_eq : v = (hA.isUnit_sub hlam).unit := Units.ext rfl
    exact congrArg (fun w : (Y →L[ℂ] Y)ˣ ↦ (↑w⁻¹ : Y →L[ℂ] Y)) hv_eq.symm
  have he_pos : 0 < ‖(e : X →L[ℂ] Y)‖ := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    by_contra! hle
    have h0 : ‖(e : X →L[ℂ] Y)‖ = 0 := le_antisymm hle (norm_nonneg _)
    have h1 : e x₀ = 0 := norm_eq_zero.mp (le_antisymm (by
      calc ‖e x₀‖ ≤ ‖(e : X →L[ℂ] Y)‖ * ‖x₀‖ := (e : X →L[ℂ] Y).le_opNorm x₀
        _ = 0 := by rw [h0, zero_mul]) (norm_nonneg _))
    exact hx₀ (e.injective (by simpa using h1))
  have hes_pos : 0 < ‖(e.symm : Y →L[ℂ] X)‖ := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    by_contra! hle
    have h0 : ‖(e.symm : Y →L[ℂ] X)‖ = 0 := le_antisymm hle (norm_nonneg _)
    have h1 : e.symm (e x₀) = 0 := norm_eq_zero.mp (le_antisymm (by
      calc ‖e.symm (e x₀)‖ ≤ ‖(e.symm : Y →L[ℂ] X)‖ * ‖e x₀‖ :=
            (e.symm : Y →L[ℂ] X).le_opNorm _
        _ = 0 := by rw [h0, zero_mul]) (norm_nonneg _))
    exact hx₀ (by simpa using h1)
  have hlogT := Real.tendsto_log_atTop.comp hT.tendsto_norm_resolvent
  have hdenom_tend : Tendsto (fun lam : ℂ ↦
      Real.log ‖resolvent A lam‖ / Real.log ‖resolvent T lam‖)
      (𝓝[≠] 0) (𝓝 1) := by
    have hbounds : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
        1 + Real.log (‖(e : X →L[ℂ] Y)‖⁻¹ * ‖(e.symm : Y →L[ℂ] X)‖⁻¹) /
            Real.log ‖resolvent T lam‖ ≤
          Real.log ‖resolvent A lam‖ / Real.log ‖resolvent T lam‖ ∧
        Real.log ‖resolvent A lam‖ / Real.log ‖resolvent T lam‖ ≤
          1 + Real.log (‖(e : X →L[ℂ] Y)‖ * ‖(e.symm : Y →L[ℂ] X)‖) /
            Real.log ‖resolvent T lam‖ := by
      filter_upwards [hT.eventually_log_norm_resolvent_pos, self_mem_nhdsWithin]
        with lam ⟨hgt, hlog⟩ hlam
      have hRTpos : 0 < ‖resolvent T lam‖ := zero_lt_one.trans hgt
      have hupp : ‖resolvent A lam‖ ≤
          ‖(e : X →L[ℂ] Y)‖ * ‖(e.symm : Y →L[ℂ] X)‖ * ‖resolvent T lam‖ := by
        rw [hres lam hlam]
        calc ‖(e : X →L[ℂ] Y).comp ((resolvent T lam).comp (e.symm : Y →L[ℂ] X))‖
            ≤ ‖(e : X →L[ℂ] Y)‖ *
                ‖(resolvent T lam).comp (e.symm : Y →L[ℂ] X)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(e : X →L[ℂ] Y)‖ *
                (‖resolvent T lam‖ * ‖(e.symm : Y →L[ℂ] X)‖) := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖(e : X →L[ℂ] Y)‖ * ‖(e.symm : Y →L[ℂ] X)‖ * ‖resolvent T lam‖ := by
              ring
      have hT_eq : resolvent T lam =
          (e.symm : Y →L[ℂ] X).comp ((resolvent A lam).comp (e : X →L[ℂ] Y)) := by
        ext x
        simp [hres lam hlam]
      have hlow_raw : ‖resolvent T lam‖ ≤
          ‖(e.symm : Y →L[ℂ] X)‖ * ‖(e : X →L[ℂ] Y)‖ * ‖resolvent A lam‖ := by
        rw [hT_eq]
        calc ‖(e.symm : Y →L[ℂ] X).comp ((resolvent A lam).comp (e : X →L[ℂ] Y))‖
            ≤ ‖(e.symm : Y →L[ℂ] X)‖ *
                ‖(resolvent A lam).comp (e : X →L[ℂ] Y)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(e.symm : Y →L[ℂ] X)‖ *
                (‖resolvent A lam‖ * ‖(e : X →L[ℂ] Y)‖) := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖(e.symm : Y →L[ℂ] X)‖ * ‖(e : X →L[ℂ] Y)‖ * ‖resolvent A lam‖ := by
              ring
      have hlow : ‖(e : X →L[ℂ] Y)‖⁻¹ * ‖(e.symm : Y →L[ℂ] X)‖⁻¹ *
          ‖resolvent T lam‖ ≤ ‖resolvent A lam‖ := by
        have hposprod : 0 < ‖(e.symm : Y →L[ℂ] X)‖ * ‖(e : X →L[ℂ] Y)‖ := mul_pos hes_pos he_pos
        calc ‖(e : X →L[ℂ] Y)‖⁻¹ * ‖(e.symm : Y →L[ℂ] X)‖⁻¹ * ‖resolvent T lam‖
            = (‖(e.symm : Y →L[ℂ] X)‖ * ‖(e : X →L[ℂ] Y)‖)⁻¹ * ‖resolvent T lam‖ := by
              rw [mul_inv, mul_comm ‖(e : X →L[ℂ] Y)‖⁻¹]
          _ ≤ ‖resolvent A lam‖ := by
              rw [inv_mul_le_iff₀ hposprod]; exact hlow_raw
      have hRApos : 0 < ‖resolvent A lam‖ :=
        lt_of_lt_of_le (mul_pos (mul_pos (inv_pos.mpr he_pos) (inv_pos.mpr hes_pos)) hRTpos) hlow
      constructor
      · have := Real.log_le_log (mul_pos (mul_pos (inv_pos.mpr he_pos) (inv_pos.mpr hes_pos))
          hRTpos) hlow
        rw [Real.log_mul (mul_pos (inv_pos.mpr he_pos) (inv_pos.mpr hes_pos)).ne' hRTpos.ne']
          at this
        have := div_le_div_of_nonneg_right this hlog.le
        rwa [add_div, div_self hlog.ne', add_comm] at this
      · have := Real.log_le_log hRApos hupp
        rw [Real.log_mul (mul_pos he_pos hes_pos).ne' hRTpos.ne'] at this
        have := div_le_div_of_nonneg_right this hlog.le
        rwa [add_div, div_self hlog.ne', add_comm] at this
    have ht1 : Tendsto (fun lam : ℂ ↦
        1 + Real.log (‖(e : X →L[ℂ] Y)‖⁻¹ * ‖(e.symm : Y →L[ℂ] X)‖⁻¹) /
          Real.log ‖resolvent T lam‖) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hT.tendsto_const_div_log_resolvent _)
    have ht2 : Tendsto (fun lam : ℂ ↦
        1 + Real.log (‖(e : X →L[ℂ] Y)‖ * ‖(e.symm : Y →L[ℂ] X)‖) /
          Real.log ‖resolvent T lam‖) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hT.tendsto_const_div_log_resolvent _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht2
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  have hid_index : ∀ x : X, x ≠ 0 → powerIndex A (e x) = powerIndex T x := by
    intro x hx
    have hnum_diff : Tendsto (fun lam : ℂ ↦
        Real.log ‖resolvent A lam (e x)‖ / Real.log ‖resolvent T lam‖ -
          Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖)
        (𝓝[≠] 0) (𝓝 0) := by
      have hbounds : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
          Real.log ‖(e.symm : Y →L[ℂ] X)‖⁻¹ / Real.log ‖resolvent T lam‖ ≤
            Real.log ‖resolvent A lam (e x)‖ / Real.log ‖resolvent T lam‖ -
              Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖ ∧
          Real.log ‖resolvent A lam (e x)‖ / Real.log ‖resolvent T lam‖ -
              Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖ ≤
            Real.log ‖(e : X →L[ℂ] Y)‖ / Real.log ‖resolvent T lam‖ := by
        filter_upwards [hT.eventually_log_norm_resolvent_pos, self_mem_nhdsWithin]
          with lam ⟨_, hlog⟩ hlam
        have hrx : 0 < ‖resolvent T lam x‖ := hT.norm_resolvent_apply_pos hlam hx
        have heq : resolvent A lam (e x) = e (resolvent T lam x) := by
          simp [hres lam hlam]
        have hupp : ‖resolvent A lam (e x)‖ ≤
            ‖(e : X →L[ℂ] Y)‖ * ‖resolvent T lam x‖ := by
          rw [heq]; exact (e : X →L[ℂ] Y).le_opNorm _
        have hlow : ‖(e.symm : Y →L[ℂ] X)‖⁻¹ * ‖resolvent T lam x‖ ≤
            ‖resolvent A lam (e x)‖ := by
          rw [inv_mul_le_iff₀ hes_pos, heq]
          calc ‖resolvent T lam x‖
              = ‖e.symm (e (resolvent T lam x))‖ := by simp
            _ ≤ ‖(e.symm : Y →L[ℂ] X)‖ * ‖e (resolvent T lam x)‖ :=
                (e.symm : Y →L[ℂ] X).le_opNorm _
        have hAxpos : 0 < ‖resolvent A lam (e x)‖ :=
          lt_of_lt_of_le (mul_pos (inv_pos.mpr hes_pos) hrx) hlow
        constructor
        · have := Real.log_le_log (mul_pos (inv_pos.mpr hes_pos) hrx) hlow
          rw [Real.log_mul (inv_pos.mpr hes_pos).ne' hrx.ne'] at this
          have := div_le_div_of_nonneg_right this hlog.le
          rw [add_div] at this
          linarith
        · have := Real.log_le_log hAxpos hupp
          rw [Real.log_mul he_pos.ne' hrx.ne'] at this
          have := div_le_div_of_nonneg_right this hlog.le
          rw [add_div] at this
          linarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (hT.tendsto_const_div_log_resolvent _) (hT.tendsto_const_div_log_resolvent _)
        (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
    have heq_main : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
        Real.log ‖resolvent A lam (e x)‖ / Real.log ‖resolvent A lam‖ =
          (Real.log ‖resolvent A lam (e x)‖ / Real.log ‖resolvent T lam‖) /
            (Real.log ‖resolvent A lam‖ / Real.log ‖resolvent T lam‖) := by
      filter_upwards [hT.eventually_log_norm_resolvent_pos] with lam ⟨_, hlog⟩
      rw [div_div_div_cancel_right₀ hlog.ne']
    rw [powerIndex_def, limsup_congr heq_main]
    exact limsup_div_eq_of_tendsto hnum_diff hdenom_tend
      (hT.isBoundedUnder_ratio hx).1 (hT.isBoundedUnder_ratio hx).2
  refine ⟨hid_index, ?_⟩
  ext k
  simp only [mem_powerSet_iff]
  constructor
  · rintro ⟨y, hy, hky⟩
    refine ⟨e.symm y, fun h0 ↦ hy (by simpa using congrArg e h0), ?_⟩
    rw [← hid_index (e.symm y) (fun h0 ↦ hy (by simpa using congrArg e h0))]
    simpa using hky
  · rintro ⟨x, hx, hkx⟩
    exact ⟨e x, fun h0 ↦ hx (e.injective (by simpa using h0)), (hid_index x hx).trans hkx⟩

end PowerSet

section Hyperinvariant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The spectral power subspace $M_\tau = \{x \in X : k_T(x) \le \tau\} \cup \{0\}$. -/
def hyperinvSubspace (T : X →L[ℂ] X) (τ : ℝ) : Set X :=
  {x : X | x = 0 ∨ powerIndex T x ≤ τ}

theorem hyperinvSubspace_def (T : X →L[ℂ] X) (τ : ℝ) :
    hyperinvSubspace T τ = {x : X | x = 0 ∨ powerIndex T x ≤ τ} := (rfl)

@[simp, grind =]
theorem mem_hyperinvSubspace_iff {T : X →L[ℂ] X} {τ : ℝ} {x : X} :
    x ∈ hyperinvSubspace T τ ↔ x = 0 ∨ powerIndex T x ≤ τ := Iff.rfl

variable [CompleteSpace X]

/-- The power index satisfies the ultrametric triangle inequality `k_T(x + y) ≤ max (k_T x) (k_T y)`
whenever `x, y, x + y` are nonzero. -/
theorem IsQuasinilpotentOp.powerIndex_add_le {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    powerIndex T (x + y) ≤ max (powerIndex T x) (powerIndex T y) := by
  let f : ℂ → ℝ := fun lam ↦
    Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖
  let g : ℂ → ℝ := fun lam ↦
    Real.log ‖resolvent T lam y‖ / Real.log ‖resolvent T lam‖
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfx : ∀ᶠ lam : ℂ in 𝓝[≠] 0, f lam < powerIndex T x + ε / 2 := by
    rw [powerIndex_def]
    exact eventually_lt_of_limsup_lt (by rw [← powerIndex_def]; linarith)
      (hT.isBoundedUnder_ratio hx).1
  have hgy : ∀ᶠ lam : ℂ in 𝓝[≠] 0, g lam < powerIndex T y + ε / 2 := by
    rw [powerIndex_def]
    exact eventually_lt_of_limsup_lt (by rw [← powerIndex_def]; linarith)
      (hT.isBoundedUnder_ratio hy).1
  have hlog2 : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
      Real.log 2 / Real.log ‖resolvent T lam‖ < ε / 2 :=
    (hT.tendsto_const_div_log_resolvent (Real.log 2)).eventually (eventually_lt_nhds (by linarith))
  have hle : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
      Real.log ‖resolvent T lam (x + y)‖ / Real.log ‖resolvent T lam‖ ≤
        max (powerIndex T x) (powerIndex T y) + ε := by
    filter_upwards [hT.eventually_log_norm_resolvent_pos, self_mem_nhdsWithin,
      hfx, hgy, hlog2] with lam ⟨_, hlog⟩ hlam h1 h2 h3
    have hrx : 0 < ‖resolvent T lam x‖ := hT.norm_resolvent_apply_pos hlam hx
    have hry : 0 < ‖resolvent T lam y‖ := hT.norm_resolvent_apply_pos hlam hy
    have hrxy : 0 < ‖resolvent T lam (x + y)‖ := hT.norm_resolvent_apply_pos hlam hxy
    have hnorm : ‖resolvent T lam (x + y)‖ ≤
        2 * max ‖resolvent T lam x‖ ‖resolvent T lam y‖ := by
      rw [map_add]
      calc ‖resolvent T lam x + resolvent T lam y‖
          ≤ ‖resolvent T lam x‖ + ‖resolvent T lam y‖ := norm_add_le _ _
        _ ≤ max ‖resolvent T lam x‖ ‖resolvent T lam y‖ +
              max ‖resolvent T lam x‖ ‖resolvent T lam y‖ :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖resolvent T lam x‖ ‖resolvent T lam y‖ := by ring
    have hmaxpos : 0 < max ‖resolvent T lam x‖ ‖resolvent T lam y‖ :=
      lt_max_of_lt_left hrx
    have hlogle : Real.log ‖resolvent T lam (x + y)‖ ≤
        Real.log 2 + max (Real.log ‖resolvent T lam x‖)
          (Real.log ‖resolvent T lam y‖) := by
      calc Real.log ‖resolvent T lam (x + y)‖
          ≤ Real.log (2 * max ‖resolvent T lam x‖ ‖resolvent T lam y‖) :=
            Real.log_le_log hrxy hnorm
        _ = Real.log 2 + Real.log (max ‖resolvent T lam x‖
              ‖resolvent T lam y‖) := Real.log_mul two_ne_zero hmaxpos.ne'
        _ = Real.log 2 + max (Real.log ‖resolvent T lam x‖)
              (Real.log ‖resolvent T lam y‖) := by
            congr 1
            rcases le_total ‖resolvent T lam x‖ ‖resolvent T lam y‖ with hle | hle
            · rw [max_eq_right hle, max_eq_right (Real.log_le_log hrx hle)]
            · rw [max_eq_left hle, max_eq_left (Real.log_le_log hry hle)]
    have hdiv := div_le_div_of_nonneg_right hlogle hlog.le
    have hmax_div :
        max (Real.log ‖resolvent T lam x‖) (Real.log ‖resolvent T lam y‖) /
          Real.log ‖resolvent T lam‖ = max (f lam) (g lam) := by
      rcases le_total (Real.log ‖resolvent T lam x‖) (Real.log ‖resolvent T lam y‖) with
        hxy_le | hxy_le
      · rw [max_eq_right hxy_le, max_eq_right (div_le_div_of_nonneg_right hxy_le hlog.le)]
      · rw [max_eq_left hxy_le, max_eq_left (div_le_div_of_nonneg_right hxy_le hlog.le)]
    rw [add_div, hmax_div] at hdiv
    have hmax1 : max (f lam) (g lam) ≤ max (powerIndex T x) (powerIndex T y) + ε / 2 :=
      max_le (h1.le.trans (add_le_add (le_max_left _ _) le_rfl))
        (h2.le.trans (add_le_add (le_max_right _ _) le_rfl))
    calc Real.log ‖resolvent T lam (x + y)‖ / Real.log ‖resolvent T lam‖
        ≤ Real.log 2 / Real.log ‖resolvent T lam‖ + max (f lam) (g lam) := hdiv
      _ ≤ ε / 2 + (max (powerIndex T x) (powerIndex T y) + ε / 2) := add_le_add h3.le hmax1
      _ = max (powerIndex T x) (powerIndex T y) + ε := by ring
  rw [powerIndex_def]
  exact limsup_le_of_le (hT.isBoundedUnder_ratio hxy).2.isCoboundedUnder_le hle

/-- `hyperinvSubspace T τ` packaged as a linear `Submodule ℂ X`. -/
def hyperinvSubspaceSubmodule {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) (τ : ℝ) :
    Submodule ℂ X where
  carrier := hyperinvSubspace T τ
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by
    by_cases hx0 : x = 0
    · simpa [hx0] using hy
    · by_cases hy0 : y = 0
      · simpa [hy0] using hx
      · by_cases hxy0 : x + y = 0
        · exact Or.inl hxy0
        · refine Or.inr ?_
          rcases hx with rfl | hxt; · exact absurd rfl hx0
          rcases hy with rfl | hyt; · exact absurd rfl hy0
          exact (hT.powerIndex_add_le hx0 hy0 hxy0).trans (max_le hxt hyt)
  smul_mem' c x hx := by
    by_cases hc0 : c = 0
    · exact Or.inl (by simp [hc0])
    · by_cases hx0 : x = 0
      · exact Or.inl (by simp [hx0])
      · refine Or.inr ?_
        rcases hx with rfl | hxt; · exact absurd rfl hx0
        rwa [hT.powerIndex_smul hc0 hx0]

@[simp, grind =]
theorem coe_hyperinvSubspaceSubmodule {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T) (τ : ℝ) :
    (hyperinvSubspaceSubmodule hT τ : Set X) = hyperinvSubspace T τ := (rfl)

/-- If `A` commutes with `T`, then `k_T(A x) ≤ k_T(x)` and `A` leaves every `M_τ` invariant. -/
theorem IsQuasinilpotentOp.hyperinvSubspace_invariant {T : X →L[ℂ] X} (hT : IsQuasinilpotentOp T)
    (τ : ℝ) {A : X →L[ℂ] X} (hcomm : Commute A T) :
    ∀ x ∈ hyperinvSubspace T τ, A x ∈ hyperinvSubspace T τ := by
  intro x hx
  by_cases hAx : A x = 0
  · exact Or.inl hAx
  have hx0 : x ≠ 0 := fun h ↦ hAx (by simp [h])
  have hA0 : A ≠ 0 := fun h ↦ hAx (by simp [h])
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  rcases hx with rfl | hxt; · exact absurd rfl hx0
  refine Or.inr ?_
  have hcomm_res : ∀ lam : ℂ, lam ≠ 0 → Commute A (resolvent T lam) := by
    intro lam hlam
    have hc1 : Commute A (algebraMap ℂ (X →L[ℂ] X) lam - T) :=
      (Algebra.commute_algebraMap_right lam A).sub_right hcomm
    rw [spectrum.resolvent_eq (hT.mem_resolventSet hlam)]
    set u := (hT.mem_resolventSet hlam).unit
    have hc1' : Commute A (u : X →L[ℂ] X) := hc1
    rw [Commute, SemiconjBy]
    calc A * (↑u⁻¹ : X →L[ℂ] X)
        = (↑u⁻¹ : X →L[ℂ] X) * ((u : X →L[ℂ] X) * A) * (↑u⁻¹ : X →L[ℂ] X) := by
          rw [← mul_assoc (↑u⁻¹ : X →L[ℂ] X) (u : X →L[ℂ] X) A, u.inv_mul, one_mul]
      _ = (↑u⁻¹ : X →L[ℂ] X) * (A * (u : X →L[ℂ] X)) * (↑u⁻¹ : X →L[ℂ] X) := by
          rw [← hc1'.eq]
      _ = (↑u⁻¹ : X →L[ℂ] X) * A := by
          rw [mul_assoc, mul_assoc, u.mul_inv, mul_one]
  have hle : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
      Real.log ‖resolvent T lam (A x)‖ / Real.log ‖resolvent T lam‖ ≤
        Real.log ‖A‖ / Real.log ‖resolvent T lam‖ +
          Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖ := by
    filter_upwards [hT.eventually_log_norm_resolvent_pos, self_mem_nhdsWithin]
      with lam ⟨_, hlog⟩ hlam
    have hrx : 0 < ‖resolvent T lam x‖ := hT.norm_resolvent_apply_pos hlam hx0
    have hrAx : 0 < ‖resolvent T lam (A x)‖ := hT.norm_resolvent_apply_pos hlam hAx
    have hbd : ‖resolvent T lam (A x)‖ ≤ ‖A‖ * ‖resolvent T lam x‖ := by
      have heq : resolvent T lam (A x) = A (resolvent T lam x) := by
        simpa [mul_apply_eq_comp] using
          congrArg (fun f : X →L[ℂ] X ↦ f x) (hcomm_res lam hlam).symm
      rw [heq]
      exact A.le_opNorm _
    calc Real.log ‖resolvent T lam (A x)‖ / Real.log ‖resolvent T lam‖
        ≤ Real.log (‖A‖ * ‖resolvent T lam x‖) / Real.log ‖resolvent T lam‖ :=
          div_le_div_of_nonneg_right (Real.log_le_log hrAx hbd) hlog.le
      _ = Real.log ‖A‖ / Real.log ‖resolvent T lam‖ +
            Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖ := by
          rw [Real.log_mul hAnorm.ne' hrx.ne', add_div]
  have hcob : (𝓝[≠] (0 : ℂ)).IsCoboundedUnder (· ≤ ·) (fun lam ↦
      Real.log ‖resolvent T lam (A x)‖ / Real.log ‖resolvent T lam‖) :=
    (hT.isBoundedUnder_ratio hAx).2.isCoboundedUnder_le
  have hbu : (𝓝[≠] (0 : ℂ)).IsBoundedUnder (· ≤ ·) (fun lam ↦
      Real.log ‖A‖ / Real.log ‖resolvent T lam‖ +
        Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖) := by
    obtain ⟨B, hB⟩ := (hT.isBoundedUnder_ratio hx0).1.eventually_le
    refine Filter.isBoundedUnder_of_eventually_le (a := 1 + B) ?_
    filter_upwards [(hT.tendsto_const_div_log_resolvent (Real.log ‖A‖)).eventually
      (eventually_le_nhds zero_lt_one), hB] with lam h1 h2
    linarith
  calc powerIndex T (A x)
      ≤ limsup (fun lam ↦ Real.log ‖A‖ / Real.log ‖resolvent T lam‖ +
          Real.log ‖resolvent T lam x‖ / Real.log ‖resolvent T lam‖)
          (𝓝[≠] 0) := by rw [powerIndex_def]; exact limsup_le_limsup hle hcob hbu
    _ = 0 + powerIndex T x := limsup_add_of_tendsto (hT.tendsto_const_div_log_resolvent _)
          (hT.isBoundedUnder_ratio hx0).1 (hT.isBoundedUnder_ratio hx0).2
    _ = powerIndex T x := zero_add _
    _ ≤ τ := hxt

/-- Douglas--Yang hyperinvariant subspace criterion: if `Λ(T)` contains two distinct points
`τ₁ ≠ τ₂` with closed subspaces `M_{τ₁}` and `M_{τ₂}`, then `T` admits a nontrivial proper closed
hyperinvariant subspace. -/
theorem IsQuasinilpotentOp.exists_nontrivial_hyperinvariant_of_two_closed {T : X →L[ℂ] X}
    (hT : IsQuasinilpotentOp T) {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ powerSet T) (hτ₂ : τ₂ ∈ powerSet T)
    (hne : τ₁ ≠ τ₂) (hc₁ : IsClosed (hyperinvSubspace T τ₁))
    (hc₂ : IsClosed (hyperinvSubspace T τ₂)) :
    ∃ M : Submodule ℂ X,
      M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set X) ∧
      ∀ A : X →L[ℂ] X, Commute A T → ∀ x ∈ M, A x ∈ M := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hτ₁ with ⟨x₁, hx₁, hkx₁⟩
    rcases hτ₂ with ⟨x₂, hx₂, hkx₂⟩
    refine ⟨hyperinvSubspaceSubmodule hT τ₁, ?_, ?_, hc₁,
      fun A hA x hx ↦ hT.hyperinvSubspace_invariant τ₁ hA x hx⟩
    · intro hbot
      have hx₁_mem : x₁ ∈ hyperinvSubspaceSubmodule hT τ₁ := Or.inr hkx₁.le
      rw [hbot] at hx₁_mem
      exact hx₁ hx₁_mem
    · intro htop
      have hx₂_mem : x₂ ∈ hyperinvSubspaceSubmodule hT τ₁ := by rw [htop]; trivial
      rcases hx₂_mem with rfl | hle
      · exact hx₂ rfl
      · linarith
  · rcases hτ₁ with ⟨x₁, hx₁, hkx₁⟩
    rcases hτ₂ with ⟨x₂, hx₂, hkx₂⟩
    refine ⟨hyperinvSubspaceSubmodule hT τ₂, ?_, ?_, hc₂,
      fun A hA x hx ↦ hT.hyperinvSubspace_invariant τ₂ hA x hx⟩
    · intro hbot
      have hx₂_mem : x₂ ∈ hyperinvSubspaceSubmodule hT τ₂ := Or.inr hkx₂.le
      rw [hbot] at hx₂_mem
      exact hx₂ hx₂_mem
    · intro htop
      have hx₁_mem : x₁ ∈ hyperinvSubspaceSubmodule hT τ₂ := by rw [htop]; trivial
      rcases hx₁_mem with rfl | hle
      · exact hx₁ rfl
      · linarith

end Hyperinvariant

section RightClosed

/-- A subset `s ⊆ ℝ` is *right closed* if every nonempty bounded-above subset `E ⊆ s` has its
supremum `sSup E ∈ s`. -/
def IsRightClosed (s : Set ℝ) : Prop :=
  ∀ E : Set ℝ, E.Nonempty → BddAbove E → E ⊆ s → sSup E ∈ s

theorem isRightClosed_def (s : Set ℝ) :
    IsRightClosed s ↔ ∀ E : Set ℝ, E.Nonempty → BddAbove E → E ⊆ s → sSup E ∈ s := Iff.rfl

@[simp, grind =]
theorem isRightClosed_iff (s : Set ℝ) :
    IsRightClosed s ↔ ∀ E : Set ℝ, E.Nonempty → BddAbove E → E ⊆ s → sSup E ∈ s := Iff.rfl

/-- For subsets of `[0, 1]`, right closedness is equivalent to closure under suprema of all
nonempty subsets. -/
theorem isRightClosed_iff_of_subset_Icc {s : Set ℝ} (hs : s ⊆ Set.Icc 0 1) :
    IsRightClosed s ↔ ∀ E : Set ℝ, E.Nonempty → E ⊆ s → sSup E ∈ s :=
  ⟨fun h E hE hEs ↦ h E hE ⟨1, fun _ hx ↦ (hs (hEs hx)).2⟩ hEs,
    fun h E hE _ hEs ↦ h E hE hEs⟩

/-- The *right closure* of a subset `K ⊆ ℝ` is `{sSup E : E.Nonempty ∧ BddAbove E ∧ E ⊆ K}`. -/
def rightClosure (K : Set ℝ) : Set ℝ :=
  {x : ℝ | ∃ E : Set ℝ, E.Nonempty ∧ BddAbove E ∧ E ⊆ K ∧ sSup E = x}

theorem rightClosure_def (K : Set ℝ) :
    rightClosure K = {x : ℝ | ∃ E : Set ℝ, E.Nonempty ∧ BddAbove E ∧ E ⊆ K ∧ sSup E = x} := (rfl)

@[simp, grind =]
theorem mem_rightClosure_iff {K : Set ℝ} {x : ℝ} :
    x ∈ rightClosure K ↔ ∃ E : Set ℝ, E.Nonempty ∧ BddAbove E ∧ E ⊆ K ∧ sSup E = x := Iff.rfl

/-- Every set is contained in its right closure. -/
theorem subset_rightClosure (K : Set ℝ) : K ⊆ rightClosure K := by
  intro x hx
  exact ⟨{x}, Set.singleton_nonempty x, bddAbove_singleton, Set.singleton_subset_iff.mpr hx,
    csSup_singleton x⟩

/-- If `K ⊆ s` and `s` is right closed, then `rightClosure K ⊆ s`. -/
theorem rightClosure_subset_of_isRightClosed {K s : Set ℝ} (hKs : K ⊆ s)
    (hs : IsRightClosed s) : rightClosure K ⊆ s := by
  rintro x ⟨E, hE, hbdd, hEK, rfl⟩
  exact hs E hE hbdd (hEK.trans hKs)

end RightClosed

section MatrixUnits

/-- A system of matrix units $\{u_{j,k}\}_{j,k=0}^\infty$ in $\mathcal{B}(X)$: uniformly bounded
operators satisfying $u_{j,k} u_{l,m} = \delta_{kl} u_{j,m}$ and norm-convergent diagonal
resolution $x = \sum_{k=0}^\infty u_{k,k} x$. -/
@[ext]
structure MatrixUnitSystem (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The operator family $u_{j,k} \in \mathcal{B}(X)$. -/
  op : ℕ → ℕ → (X →L[ℂ] X)
  /-- Uniform operator-norm boundedness $\sup_{j,k} \|u_{j,k}\| < \infty$. -/
  bdd' : BddAbove (Set.range (fun p : ℕ × ℕ ↦ ‖op p.1 p.2‖))
  /-- Matrix unit multiplication identity $u_{j,k} u_{l,m} = \delta_{kl} u_{j,m}$. -/
  mul_eq' : ∀ j k l m : ℕ, (op j k).comp (op l m) = if k = l then op j m else 0
  /-- Strong resolution of the identity: $\sum_{k=0}^{N-1} u_{k,k} x \to x$ in norm. -/
  tendsto_sum_diag' : ∀ x : X,
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, op k k x) atTop (𝓝 x)

namespace MatrixUnitSystem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (u : MatrixUnitSystem X)

/-- Uniform operator norm bound $M = \sup_{j,k} \|u_{j,k}\|$ of a matrix unit system. -/
def bound : ℝ := ⨆ p : ℕ × ℕ, ‖u.op p.1 p.2‖

theorem bound_def : u.bound = ⨆ p : ℕ × ℕ, ‖u.op p.1 p.2‖ := (rfl)

/-- Every matrix unit operator has norm at most `u.bound`. -/
theorem norm_op_le_bound (j k : ℕ) : ‖u.op j k‖ ≤ u.bound :=
  le_ciSup u.bdd' (j, k)

theorem bound_nonneg : 0 ≤ u.bound :=
  (norm_nonneg _).trans (u.norm_op_le_bound 0 0)

/-- Composition formula for matrix units. -/
@[simp, grind =]
theorem op_comp (j k l m : ℕ) :
    (u.op j k).comp (u.op l m) = if k = l then u.op j m else 0 :=
  u.mul_eq' j k l m

/-- Application form of the matrix unit composition formula. -/
@[simp]
theorem op_op_apply (j k l m : ℕ) (x : X) :
    u.op j k (u.op l m x) = if k = l then u.op j m x else 0 := by
  have h := congrArg (fun f : X →L[ℂ] X ↦ f x) (u.op_comp j k l m)
  rw [ContinuousLinearMap.comp_apply] at h
  split_ifs with hkl
  · have hite : (if k = l then u.op j m else 0) = u.op j m := by simp [hkl]
    rw [hite] at h; exact h
  · have hite : (if k = l then u.op j m else 0) = 0 := by simp [hkl]
    rw [hite, zero_apply] at h; exact h

/-- Strong convergence of diagonal partial sums $\sum_{k=0}^{N-1} u_{k,k} x \to x$. -/
theorem tendsto_sum_diag (x : X) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u.op k k x) atTop (𝓝 x) :=
  u.tendsto_sum_diag' x

/-- Conditional `HasSum` version of the diagonal resolution of identity. -/
theorem hasSum_diag (x : X) :
    HasSum (fun k : ℕ ↦ u.op k k x) x (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  exact u.tendsto_sum_diag x

/-- For any nontrivial space `X`, `u.op 0 0 ≠ 0`, and hence `1 ≤ u.bound`. -/
theorem op_zero_zero_ne_zero [Nontrivial X] : u.op 0 0 ≠ 0 := by
  intro h0
  have hall : ∀ k : ℕ, u.op k k = 0 := fun k ↦ by
    have h1 := u.op_comp k 0 0 0
    simp only [↓reduceIte] at h1
    have h2 := u.op_comp k 0 0 k
    simp only [↓reduceIte] at h2
    rw [← h2, ← h1, ContinuousLinearMap.comp_assoc, h0, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have ht := u.tendsto_sum_diag x
  simp only [hall, zero_apply, Finset.sum_const_zero] at ht
  exact hx (tendsto_nhds_unique ht tendsto_const_nhds)

/-- On a nontrivial space, every `u.op j j ≠ 0` and `1 ≤ u.bound`. -/
theorem one_le_bound [Nontrivial X] : 1 ≤ u.bound := by
  have hne := u.op_zero_zero_ne_zero
  have hidem : (u.op 0 0).comp (u.op 0 0) = u.op 0 0 := by simp
  have hle : ‖u.op 0 0‖ ≤ ‖u.op 0 0‖ * ‖u.op 0 0‖ := by
    calc ‖u.op 0 0‖ = ‖(u.op 0 0).comp (u.op 0 0)‖ := by rw [hidem]
      _ ≤ ‖u.op 0 0‖ * ‖u.op 0 0‖ := ContinuousLinearMap.opNorm_comp_le _ _
  have hpos : 0 < ‖u.op 0 0‖ := norm_pos_iff.mpr hne
  have h1 : 1 ≤ ‖u.op 0 0‖ := le_of_mul_le_mul_right (by simpa using hle) hpos
  exact h1.trans (u.norm_op_le_bound 0 0)

/-- The range of `u.op k k` equals the kernel of `1 - u.op k k` and is therefore closed. -/
theorem range_op_diag_eq_ker (k : ℕ) :
    LinearMap.range (u.op k k).toLinearMap =
      LinearMap.ker (ContinuousLinearMap.id ℂ X - u.op k k).toLinearMap := by
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro hx
    exact ⟨x, hx.symm⟩

theorem isClosed_range_op_diag (k : ℕ) :
    IsClosed (LinearMap.range (u.op k k).toLinearMap : Set X) := by
  rw [u.range_op_diag_eq_ker k]
  exact (ContinuousLinearMap.id ℂ X - u.op k k).isClosed_ker

instance instCompleteSpaceRangeOpDiag [CompleteSpace X] (k : ℕ) :
    CompleteSpace (LinearMap.range (u.op k k).toLinearMap) :=
  (u.isClosed_range_op_diag k).completeSpace_coe

/-- The canonical isomorphism `range (u.op 0 0) ≃L[ℂ] range (u.op k k)` given by `u.op k 0`. -/
def rangeDiagEquiv (k : ℕ) :
    LinearMap.range (u.op 0 0).toLinearMap ≃L[ℂ] LinearMap.range (u.op k k).toLinearMap where
  toFun y := ⟨u.op k 0 y.1, ⟨u.op k 0 y.1, by simp⟩⟩
  invFun z := ⟨u.op 0 k z.1, ⟨u.op 0 k z.1, by simp⟩⟩
  left_inv y := by
    ext
    rcases y with ⟨_, ⟨x, rfl⟩⟩
    change u.op 0 k (u.op k 0 (u.op 0 0 x)) = u.op 0 0 x
    simp
  right_inv z := by
    ext
    rcases z with ⟨_, ⟨x, rfl⟩⟩
    change u.op k 0 (u.op 0 k (u.op k k x)) = u.op k k x
    simp
  map_add' y₁ y₂ := by ext; exact map_add (u.op k 0) y₁.1 y₂.1
  map_smul' c y := by ext; exact map_smul (u.op k 0) c y.1
  continuous_toFun :=
    ((u.op k 0).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((u.op 0 k).continuous.comp continuous_subtype_val).subtype_mk _

/-- Transporting a matrix unit system along a topological linear isomorphism `e : X ≃L[ℂ] Y`. -/
def congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) :
    MatrixUnitSystem Y where
  op j k := (e : X →L[ℂ] Y).comp ((u.op j k).comp (e.symm : Y →L[ℂ] X))
  bdd' := by
    refine ⟨‖(e : X →L[ℂ] Y)‖ * u.bound * ‖(e.symm : Y →L[ℂ] X)‖, ?_⟩
    rintro _ ⟨⟨j, k⟩, rfl⟩
    calc ‖(e : X →L[ℂ] Y).comp ((u.op j k).comp (e.symm : Y →L[ℂ] X))‖
        ≤ ‖(e : X →L[ℂ] Y)‖ * ‖(u.op j k).comp (e.symm : Y →L[ℂ] X)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(e : X →L[ℂ] Y)‖ * (‖u.op j k‖ * ‖(e.symm : Y →L[ℂ] X)‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(e : X →L[ℂ] Y)‖ * (u.bound * ‖(e.symm : Y →L[ℂ] X)‖) := by
          gcongr; exact u.norm_op_le_bound j k
      _ = ‖(e : X →L[ℂ] Y)‖ * u.bound * ‖(e.symm : Y →L[ℂ] X)‖ := by ring
  mul_eq' j k l m := by
    ext y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    split_ifs with hkl
    · simp [hkl]
    · simp [hkl]
  tendsto_sum_diag' y := by
    have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N,
        ((e : X →L[ℂ] Y).comp ((u.op k k).comp (e.symm : Y →L[ℂ] X))) y) =
        e (∑ k ∈ Finset.range N, u.op k k (e.symm y)) := by
      intro N; simp [map_sum]
    have ht : Tendsto (fun N : ℕ ↦ e (∑ k ∈ Finset.range N, u.op k k (e.symm y))) atTop (𝓝 y) := by
      have ht0 := (e.continuous.tendsto (e.symm y)).comp (u.tendsto_sum_diag (e.symm y))
      rwa [e.apply_symm_apply] at ht0
    exact ht.congr (fun N ↦ (hsum N).symm)

@[simp]
theorem congr_op_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y)
    (j k : ℕ) (y : Y) : (u.congr e).op j k y = e (u.op j k (e.symm y)) := by
  dsimp [congr]

/-- The `(0,0)`-range of `u.congr e` is linearly homeomorphic to `range (u.op 0 0)`. -/
def congrRangeEquiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) :
    LinearMap.range (u.op 0 0).toLinearMap ≃L[ℂ]
      LinearMap.range ((u.congr e).op 0 0).toLinearMap where
  toFun x := ⟨e x.1, ⟨e x.1, by rcases x with ⟨_, ⟨z, rfl⟩⟩; simp [congr_op_apply]⟩⟩
  invFun y := ⟨e.symm y.1, ⟨e.symm y.1, by rcases y with ⟨_, ⟨w, rfl⟩⟩; simp [congr_op_apply]⟩⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x₁ x₂ := by ext; exact map_add e x₁.1 x₂.1
  map_smul' c x := by ext; exact map_smul e c x.1
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

end MatrixUnitSystem

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- An infinite-dimensional complex Banach space `X` has *uniform multiplicity infinity* if
$\mathcal{B}(X)$ admits a system of matrix units $\{u_{j,k}\}_{j,k=0}^\infty$. -/
def HasUniformMultiplicityInfinity : Prop :=
  ¬ FiniteDimensional ℂ X ∧ Nonempty (MatrixUnitSystem X)

/-- `X` has *uniform multiplicity infinity of finite index `n`* if it is infinite-dimensional and
admits a matrix unit system with $\dim \mathrm{ran}\, u_{0,0} = n$. -/
def HasUniformMultiplicityInfinityOfFiniteIndex (n : ℕ) : Prop :=
  ¬ FiniteDimensional ℂ X ∧ ∃ u : MatrixUnitSystem X,
    FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range (u.op 0 0).toLinearMap) = n

/-- `X` has *uniform multiplicity infinity of infinite index* if it is infinite-dimensional and
admits a matrix unit system with $\dim \mathrm{ran}\, u_{0,0} = \infty$. -/
def HasUniformMultiplicityInfinityOfInfiniteIndex : Prop :=
  ¬ FiniteDimensional ℂ X ∧ ∃ u : MatrixUnitSystem X,
    ¬ FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap)

variable {X}

theorem hasUniformMultiplicityInfinity_def :
    HasUniformMultiplicityInfinity X ↔ ¬ FiniteDimensional ℂ X ∧ Nonempty (MatrixUnitSystem X) :=
  Iff.rfl

theorem hasUniformMultiplicityInfinityOfFiniteIndex_def (n : ℕ) :
    HasUniformMultiplicityInfinityOfFiniteIndex X n ↔
      ¬ FiniteDimensional ℂ X ∧ ∃ u : MatrixUnitSystem X,
        FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) ∧
          Module.finrank ℂ (LinearMap.range (u.op 0 0).toLinearMap) = n :=
  Iff.rfl

theorem hasUniformMultiplicityInfinityOfInfiniteIndex_def :
    HasUniformMultiplicityInfinityOfInfiniteIndex X ↔
      ¬ FiniteDimensional ℂ X ∧ ∃ u : MatrixUnitSystem X,
        ¬ FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) :=
  Iff.rfl

/-- Uniform multiplicity infinity of infinite index transfers along `X ≃L[ℂ] Y`. -/
theorem HasUniformMultiplicityInfinityOfInfiniteIndex.of_equiv {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (h : HasUniformMultiplicityInfinityOfInfiniteIndex X)
    (e : X ≃L[ℂ] Y) : HasUniformMultiplicityInfinityOfInfiniteIndex Y := by
  rcases h with ⟨hinf, ⟨u, hu⟩⟩
  refine ⟨fun hfin ↦ hinf ?_, ⟨u.congr e, fun hfin ↦ hu ?_⟩⟩
  · have : FiniteDimensional ℂ Y := hfin
    exact e.symm.toLinearEquiv.finiteDimensional
  · have : FiniteDimensional ℂ (LinearMap.range ((u.congr e).op 0 0).toLinearMap) := hfin
    exact (u.congrRangeEquiv e).symm.toLinearEquiv.finiteDimensional

/-- Equivalence of `HasUniformMultiplicityInfinityOfInfiniteIndex` under `X ≃L[ℂ] Y`. -/
theorem hasUniformMultiplicityInfinityOfInfiniteIndex_congr {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) :
    HasUniformMultiplicityInfinityOfInfiniteIndex X ↔
      HasUniformMultiplicityInfinityOfInfiniteIndex Y :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Equivalence of `HasUniformMultiplicityInfinityOfFiniteIndex` under `X ≃L[ℂ] Y`. -/
theorem hasUniformMultiplicityInfinityOfFiniteIndex_congr {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (n : ℕ) :
    HasUniformMultiplicityInfinityOfFiniteIndex X n ↔
      HasUniformMultiplicityInfinityOfFiniteIndex Y n := by
  constructor
  · rintro ⟨hinf, ⟨u, hfin, hdim⟩⟩
    refine ⟨fun hfinY ↦ hinf ?_, ⟨u.congr e, ?_, ?_⟩⟩
    · have : FiniteDimensional ℂ Y := hfinY
      exact e.symm.toLinearEquiv.finiteDimensional
    · have : FiniteDimensional ℂ (LinearMap.range (u.op 0 0).toLinearMap) := hfin
      exact (u.congrRangeEquiv e).toLinearEquiv.finiteDimensional
    · rw [← (u.congrRangeEquiv e).toLinearEquiv.finrank_eq, hdim]
  · rintro ⟨hinf, ⟨v, hfin, hdim⟩⟩
    refine ⟨fun hfinX ↦ hinf ?_, ⟨v.congr e.symm, ?_, ?_⟩⟩
    · have : FiniteDimensional ℂ X := hfinX
      exact e.toLinearEquiv.finiteDimensional
    · have : FiniteDimensional ℂ (LinearMap.range (v.op 0 0).toLinearMap) := hfin
      exact (v.congrRangeEquiv e.symm).toLinearEquiv.finiteDimensional
    · rw [← (v.congrRangeEquiv e.symm).toLinearEquiv.finrank_eq, hdim]

end MatrixUnits

end Papers.arxiv_2607_01614
