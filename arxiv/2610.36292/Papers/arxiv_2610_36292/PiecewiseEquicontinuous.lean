module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. L. O'Neil, F. M. Tangerman, J. J. P.
   Veerman, "Complete Expanding Interval Maps are Mixing", arXiv:2610.36292v1,
   https://arxiv.org/abs/2610.36292v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Piecewise Equicontinuous Families and Compactness on the Unit Interval

This module formalizes the function-space infrastructure on the unit interval `[0, 1]`
(`unitInterval`) used to prove mixing for complete expanding interval maps:
- Bounded functions (`IsBounded`) and the guarded supremum norm (`supNorm`) on `unitInterval → ℝ`.
- Continuity of ray indicator products (`continuous_indicator_Ici_of_eq_zero`,
  `continuous_indicator_Ioi_of_eq_zero`, `continuous_indicator_Iic_of_eq_zero`,
  `continuous_indicator_Iio_of_eq_zero`) and measurability of order-connected subsets
  (`measurableSet_of_ordConnected`).
- Piecewise constant finite-jump functions (`IsPiecewiseConstant`), including interval indicator
  functions, measurability, integrability, bounded variation, exact ray-atom decomposition, and
  decomposition of products with continuous functions.
- Pure jump functions (`IsPureJump`), uniform equicontinuity (`IsUniformlyEquicontinuous`), and
  piecewise equicontinuous families (`IsPiecewiseEquicontinuous`).
- The Arzelà–Ascoli compactness theorem for uniformly bounded piecewise equicontinuous families,
  together with a genuine unbounded counterexample showing uniform boundedness cannot be omitted.

## Main declarations

* `Papers.arxiv_2610_36292.IsBounded`, `Papers.arxiv_2610_36292.supNorm`: boundedness predicate
  and supremum norm on `unitInterval → ℝ`.
* `Papers.arxiv_2610_36292.measurableSet_of_ordConnected`: measurability of order-connected
  subsets of `unitInterval`.
* `Papers.arxiv_2610_36292.continuous_indicator_Ici_of_eq_zero`,
  `Papers.arxiv_2610_36292.continuous_indicator_Ioi_of_eq_zero`,
  `Papers.arxiv_2610_36292.continuous_indicator_Iic_of_eq_zero`,
  `Papers.arxiv_2610_36292.continuous_indicator_Iio_of_eq_zero`: continuity of ray indicators of
  continuous functions vanishing at the endpoint.
* `Papers.arxiv_2610_36292.IsPiecewiseConstant`: piecewise constant functions on finite partitions
  of `[0, 1]`, with `isPiecewiseConstant_indicator_ordConnected`,
  `IsPiecewiseConstant.exists_ray_decomp`, and `IsPiecewiseConstant.exists_mul_continuous_decomp`.
* `Papers.arxiv_2610_36292.IsPureJump`: countable summable ray-jump functions on `unitInterval`,
  with `not_isPureJump_coe` and `not_isPiecewiseConstant_coe`.
* `Papers.arxiv_2610_36292.IsUniformlyEquicontinuous`,
  `Papers.arxiv_2610_36292.IsPiecewiseEquicontinuous`: uniform equicontinuity and piecewise
  equicontinuous decompositions `f_n = j_n + h_n`.
* `Papers.arxiv_2610_36292.exists_subseq_tendstoUniformly_of_isPiecewiseEquicontinuous`:
  extraction of a uniformly convergent subsequence with continuous limit under uniform boundedness.
* `Papers.arxiv_2610_36292.arzela_unbounded_counterexample`: counterexample to subsequence
  convergence when uniform boundedness is omitted.

## Source correspondence

* `def:mix-densityclass` in `arXiv:2610.36292v1` (`Mixing.tex`, lines 123–132):
  `IsPureJump`, `IsUniformlyEquicontinuous`, `IsPiecewiseEquicontinuous`.
* `thm:mix-arzela` in `arXiv:2610.36292v1` (`Mixing.tex`, lines 156–189):
  `exists_subseq_tendstoUniformly_of_isPiecewiseEquicontinuous`.
* Finite-jump piecewise constant infrastructure for `prop:mix-modulus` and `prop:mix-decay`
  (`Mixing.tex`, lines 274–302): `IsPiecewiseConstant`, `IsPiecewiseConstant.exists_ray_decomp`,
  `IsPiecewiseConstant.exists_mul_continuous_decomp`, `isPiecewiseConstant_indicator_ordConnected`.

## Formalization notes

* In `arXiv:2610.36292v1`, the statement of `thm:mix-arzela` (`Mixing.tex`, lines 156–159) omits
  the hypothesis that the family `{f_n}` is uniformly bounded, although the proof explicitly invokes
  uniform boundedness at `Mixing.tex`, line 167 ("Since the $f_n$ are uniformly bounded...").
  `arzela_unbounded_counterexample` exhibits a piecewise equicontinuous family with genuine jump
  discontinuities at `1/2` of vanishing total variation that admits no uniformly (or even pointwise
  at `0`) convergent subsequence. `exists_subseq_tendstoUniformly_of_isPiecewiseEquicontinuous`
  makes the uniform boundedness hypothesis explicit.
-/

public section

open scoped BoundedContinuousFunction ENNReal NNReal Topology UniformConvergence
open Filter MeasureTheory Set

namespace Papers.arxiv_2610_36292

/-! ### Bounded functions and guarded supremum norm on `unitInterval` -/

/-- A real-valued function on `unitInterval` is bounded if its absolute value is uniformly bounded
above. -/
@[nolint defsWithUnderscore]
def IsBounded (f : unitInterval → ℝ) : Prop :=
  ∃ B : ℝ, ∀ x : unitInterval, |f x| ≤ B

/-- Definitional unfolding of `IsBounded`. -/
theorem isBounded_def (f : unitInterval → ℝ) :
    IsBounded f = ∃ B : ℝ, ∀ x : unitInterval, |f x| ≤ B := by
  rfl

/-- Characterization of `IsBounded`. -/
@[simp, grind =]
theorem isBounded_iff {f : unitInterval → ℝ} :
    IsBounded f ↔ ∃ B : ℝ, ∀ x : unitInterval, |f x| ≤ B :=
  Iff.rfl

private theorem bddAbove_range_abs {f : unitInterval → ℝ} (hf : IsBounded f) :
    BddAbove (Set.range fun x : unitInterval ↦ |f x|) :=
  let ⟨B, hB⟩ := hf; ⟨B, forall_mem_range.mpr hB⟩

/-- Every continuous function on `unitInterval` is bounded. -/
theorem IsBounded.continuous (g : C(unitInterval, ℝ)) : IsBounded g :=
  let ⟨B, hB⟩ := (isCompact_range (Continuous.abs g.continuous)).bddAbove; ⟨B, fun x ↦ hB ⟨x, rfl⟩⟩

/-- Constant functions on `unitInterval` are bounded. -/
theorem IsBounded.const (c : ℝ) : IsBounded (fun _ : unitInterval ↦ c) :=
  ⟨|c|, fun _ ↦ le_rfl⟩

/-- Bounded functions are closed under addition. -/
theorem IsBounded.add {f g : unitInterval → ℝ} (hf : IsBounded f) (hg : IsBounded g) :
    IsBounded (f + g) :=
  let ⟨Bf, hBf⟩ := hf; let ⟨Bg, hBg⟩ := hg
  ⟨Bf + Bg, fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (hBf x) (hBg x))⟩

/-- Bounded functions are closed under negation. -/
theorem IsBounded.neg {f : unitInterval → ℝ} (hf : IsBounded f) : IsBounded (-f) :=
  let ⟨B, hB⟩ := hf; ⟨B, fun x ↦ by simpa using hB x⟩

/-- Bounded functions are closed under subtraction. -/
theorem IsBounded.sub {f g : unitInterval → ℝ} (hf : IsBounded f) (hg : IsBounded g) :
    IsBounded (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Bounded functions are closed under scalar multiplication. -/
theorem IsBounded.smul (c : ℝ) {f : unitInterval → ℝ} (hf : IsBounded f) :
    IsBounded (c • f) :=
  let ⟨B, hB⟩ := hf
  ⟨|c| * B, fun x ↦ by
    simpa [Pi.smul_apply, abs_mul] using mul_le_mul_of_nonneg_left (hB x) (abs_nonneg c)⟩

/-- Bounded functions are closed under pointwise multiplication. -/
theorem IsBounded.mul {f g : unitInterval → ℝ} (hf : IsBounded f) (hg : IsBounded g) :
    IsBounded (f * g) := by
  rcases hf with ⟨Bf, hBf⟩; rcases hg with ⟨Bg, hBg⟩
  exact ⟨Bf * Bg, fun x ↦ (abs_mul (f x) (g x)).le.trans
    (mul_le_mul (hBf x) (hBg x) (abs_nonneg _) ((abs_nonneg (f 0)).trans (hBf 0)))⟩

/-- The supremum norm on `unitInterval → ℝ`, defined as the supremum of `|f x|` over
`x : unitInterval`. Guarded lemmas require `IsBounded f`. -/
@[nolint defsWithUnderscore]
noncomputable def supNorm (f : unitInterval → ℝ) : ℝ :=
  sSup (Set.range fun x : unitInterval ↦ |f x|)

/-- Definitional unfolding of `supNorm`. -/
theorem supNorm_def (f : unitInterval → ℝ) :
    supNorm f = sSup (Set.range fun x : unitInterval ↦ |f x|) := by rfl

/-- The supremum norm on `unitInterval → ℝ` is always nonnegative. -/
theorem supNorm_nonneg (f : unitInterval → ℝ) : 0 ≤ supNorm f :=
  Real.sSup_nonneg fun _ ⟨x, hx⟩ ↦ hx ▸ abs_nonneg (f x)

/-- Pointwise absolute values of a bounded function are bounded by `supNorm f`. -/
theorem abs_le_supNorm {f : unitInterval → ℝ} (hf : IsBounded f) (x : unitInterval) :
    |f x| ≤ supNorm f :=
  le_csSup (bddAbove_range_abs hf) ⟨x, rfl⟩

/-- For a bounded function `f` and `0 ≤ C`, `supNorm f ≤ C` holds if and only if `|f x| ≤ C`
for every `x : unitInterval`. -/
theorem supNorm_le_iff {f : unitInterval → ℝ} (hf : IsBounded f) {C : ℝ} (hC : 0 ≤ C) :
    supNorm f ≤ C ↔ ∀ x : unitInterval, |f x| ≤ C :=
  ⟨fun h x ↦ (abs_le_supNorm hf x).trans h, fun h ↦ Real.sSup_le (forall_mem_range.mpr h) hC⟩

/-- The supremum norm of the zero function is zero. -/
@[simp, grind =]
theorem supNorm_zero : supNorm 0 = 0 := by
  have h0 : IsBounded (0 : unitInterval → ℝ) := IsBounded.const 0
  exact le_antisymm ((supNorm_le_iff h0 le_rfl).mpr fun x ↦ by simp) (supNorm_nonneg 0)

/-- The supremum norm is invariant under negation. -/
theorem supNorm_neg (f : unitInterval → ℝ) : supNorm (-f) = supNorm f := by
  simp only [supNorm_def, Pi.neg_apply, abs_neg]

/-- Triangle inequality for `supNorm` on bounded functions. -/
theorem supNorm_add_le {f g : unitInterval → ℝ} (hf : IsBounded f) (hg : IsBounded g) :
    supNorm (f + g) ≤ supNorm f + supNorm g := by
  rw [supNorm_le_iff (hf.add hg) (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g))]
  exact fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (abs_le_supNorm hf x)
    (abs_le_supNorm hg x))

/-- Subtraction triangle inequality for `supNorm` on bounded functions. -/
theorem supNorm_sub_le {f g : unitInterval → ℝ} (hf : IsBounded f) (hg : IsBounded g) :
    supNorm (f - g) ≤ supNorm f + supNorm g :=
  sub_eq_add_neg f g ▸ supNorm_neg g ▸ supNorm_add_le hf hg.neg

/-- Homogeneity of `supNorm` under real scalar multiplication on bounded functions. -/
theorem supNorm_smul (c : ℝ) {f : unitInterval → ℝ} (hf : IsBounded f) :
    supNorm (c • f) = |c| * supNorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul ℝ f, supNorm_zero, abs_zero, zero_mul]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ((supNorm_le_iff (hf.smul c) (mul_nonneg (abs_nonneg c)
      (supNorm_nonneg f))).mpr fun x ↦ by
        simpa [Pi.smul_apply, abs_mul] using
          mul_le_mul_of_nonneg_left (abs_le_supNorm hf x) (abs_nonneg c)) ?_
    have hle : supNorm f ≤ supNorm (c • f) / |c| := by
      rw [supNorm_le_iff hf (div_nonneg (supNorm_nonneg _) hc_pos.le)]
      intro x; rw [le_div_iff₀ hc_pos, mul_comm]
      simpa [Pi.smul_apply, abs_mul] using abs_le_supNorm (hf.smul c) x
    rwa [le_div_iff₀ hc_pos, mul_comm] at hle

/-- Uniform convergence of a bounded sequence to a bounded limit on `unitInterval` is equivalent to
convergence to zero in `supNorm`. -/
theorem tendstoUniformly_iff_tendsto_supNorm {F : ℕ → unitInterval → ℝ} {g : unitInterval → ℝ}
    (hF : ∀ n, IsBounded (F n)) (hg : IsBounded g) :
    TendstoUniformly F g atTop ↔ Tendsto (fun n ↦ supNorm (F n - g)) atTop (𝓝 0) := by
  rw [Metric.tendstoUniformly_iff, Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨ε', hε'0, hε'⟩ := exists_between hε
    filter_upwards [h ε' hε'0] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)]
    refine lt_of_le_of_lt ((supNorm_le_iff ((hF n).sub hg) hε'0.le).mpr fun x ↦ ?_) hε'
    have hx := hn x
    rw [Real.dist_eq, abs_sub_comm] at hx
    exact hx.le
  · filter_upwards [h ε hε] with n hn x
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)] at hn
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_le_supNorm ((hF n).sub hg) x).trans_lt hn

/-! ### Continuity of ray indicator functions and measurability of order-connected sets -/

/-- Multiplying the closed upper ray indicator `1_{[c, 1]}` by a continuous function vanishing at
`c` yields a continuous function on `unitInterval`. -/
theorem continuous_indicator_Ici_of_eq_zero {c : unitInterval} {w : C(unitInterval, ℝ)}
    (hw : w c = 0) : Continuous ((Set.Ici c).indicator w) := by
  refine w.continuous.indicator fun x hx ↦ ?_
  rw [frontier_eq_closure_inter_closure, compl_Ici] at hx
  have h1 : c ≤ x := (isClosed_Ici (a := c)).closure_subset_iff.mpr Subset.rfl hx.1
  have h2 : x ≤ c := (isClosed_Iic (a := c)).closure_subset_iff.mpr Iio_subset_Iic_self hx.2
  exact le_antisymm h2 h1 ▸ hw

/-- Multiplying the open upper ray indicator `1_{(c, 1]}` by a continuous function vanishing at
`c` yields a continuous function on `unitInterval`. -/
theorem continuous_indicator_Ioi_of_eq_zero {c : unitInterval} {w : C(unitInterval, ℝ)}
    (hw : w c = 0) : Continuous ((Set.Ioi c).indicator w) := by
  refine w.continuous.indicator fun x hx ↦ ?_
  rw [frontier_eq_closure_inter_closure, compl_Ioi] at hx
  have h1 : c ≤ x := (isClosed_Ici (a := c)).closure_subset_iff.mpr Ioi_subset_Ici_self hx.1
  have h2 : x ≤ c := (isClosed_Iic (a := c)).closure_subset_iff.mpr Subset.rfl hx.2
  exact le_antisymm h2 h1 ▸ hw

/-- Multiplying the closed lower ray indicator `1_{[0, c]}` by a continuous function vanishing at
`c` yields a continuous function on `unitInterval`. -/
theorem continuous_indicator_Iic_of_eq_zero {c : unitInterval} {w : C(unitInterval, ℝ)}
    (hw : w c = 0) : Continuous ((Set.Iic c).indicator w) := by
  refine w.continuous.indicator fun x hx ↦ ?_
  rw [frontier_eq_closure_inter_closure, compl_Iic] at hx
  have h1 : x ≤ c := (isClosed_Iic (a := c)).closure_subset_iff.mpr Subset.rfl hx.1
  have h2 : c ≤ x := (isClosed_Ici (a := c)).closure_subset_iff.mpr Ioi_subset_Ici_self hx.2
  exact le_antisymm h1 h2 ▸ hw

/-- Multiplying the open lower ray indicator `1_{[0, c)}` by a continuous function vanishing at
`c` yields a continuous function on `unitInterval`. -/
theorem continuous_indicator_Iio_of_eq_zero {c : unitInterval} {w : C(unitInterval, ℝ)}
    (hw : w c = 0) : Continuous ((Set.Iio c).indicator w) := by
  refine w.continuous.indicator fun x hx ↦ ?_
  rw [frontier_eq_closure_inter_closure, compl_Iio] at hx
  have h1 : x ≤ c := (isClosed_Iic (a := c)).closure_subset_iff.mpr Iio_subset_Iic_self hx.1
  have h2 : c ≤ x := (isClosed_Ici (a := c)).closure_subset_iff.mpr Subset.rfl hx.2
  exact le_antisymm h1 h2 ▸ hw

private theorem ordConnected_Ioo_subset_and_subset_Icc {A : Set unitInterval}
    (hA : A.OrdConnected) (hne : A.Nonempty) :
    Set.Ioo (sInf A) (sSup A) ⊆ A ∧ A ⊆ Set.Icc (sInf A) (sSup A) := by
  have hb_below : BddBelow A := ⟨0, fun x _ ↦ x.2.1⟩
  have hb_above : BddAbove A := ⟨1, fun x _ ↦ x.2.2⟩
  refine ⟨fun x ⟨hax, hxb⟩ ↦ ?_, fun x hx ↦ ⟨csInf_le hb_below hx, le_csSup hb_above hx⟩⟩
  obtain ⟨u, huA, hux⟩ := (csInf_lt_iff hb_below hne).mp hax
  obtain ⟨v, hvA, hxv⟩ := (lt_csSup_iff hb_above hne).mp hxb
  exact hA.out huA hvA ⟨hux.le, hxv.le⟩

/-- Every order-connected subset (interval) of `unitInterval` is measurable. -/
theorem measurableSet_of_ordConnected {A : Set unitInterval} (hA : A.OrdConnected) :
    MeasurableSet A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact MeasurableSet.empty
  · obtain ⟨hIoo, hIcc⟩ := ordConnected_Ioo_subset_and_subset_Icc hA hne
    have hEq : A = Set.Ioo (sInf A) (sSup A) ∪ (A ∩ {sInf A, sSup A}) := by
      ext x
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun hx ↦ hIoo hx) And.left⟩
      rcases eq_or_lt_of_le (hIcc hx).1 with h1 | h1
      · exact Or.inr ⟨hx, Or.inl h1.symm⟩
      · rcases eq_or_lt_of_le (hIcc hx).2 with h2 | h2
        · exact Or.inr ⟨hx, Or.inr h2⟩
        · exact Or.inl ⟨h1, h2⟩
    rw [hEq]
    have hfin : (A ∩ {sInf A, sSup A}).Finite :=
      ((Set.finite_singleton _).insert _).subset inter_subset_right
    exact measurableSet_Ioo.union hfin.measurableSet

/-! ### Piecewise constant finite-jump functions -/

/-- A function `j : unitInterval → ℝ` is piecewise constant with finitely many jumps if there is a
strictly increasing partition `0 = t 0 < t 1 < ⋯ < t m = 1` such that `j` is constant on every open
subinterval `(t r, t (r + 1))`. -/
@[nolint defsWithUnderscore]
def IsPiecewiseConstant (j : unitInterval → ℝ) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (t : Fin (m + 1) → ℝ),
    t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t ∧
      ∀ r : Fin m, ∃ v : ℝ, ∀ x : unitInterval, (x : ℝ) ∈ Set.Ioo (t r.castSucc) (t r.succ) →
        j x = v

/-- Definitional unfolding of `IsPiecewiseConstant`. -/
theorem isPiecewiseConstant_def (j : unitInterval → ℝ) :
    IsPiecewiseConstant j =
      ∃ (m : ℕ) (_ : 0 < m) (t : Fin (m + 1) → ℝ),
        t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t ∧
          ∀ r : Fin m, ∃ v : ℝ, ∀ x : unitInterval, (x : ℝ) ∈ Set.Ioo (t r.castSucc) (t r.succ) →
            j x = v := by
  rfl

/-- Characterization of `IsPiecewiseConstant`. -/
@[simp, grind =]
theorem isPiecewiseConstant_iff {j : unitInterval → ℝ} :
    IsPiecewiseConstant j ↔
      ∃ (m : ℕ) (_ : 0 < m) (t : Fin (m + 1) → ℝ),
        t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t ∧
          ∀ r : Fin m, ∃ v : ℝ, ∀ x : unitInterval, (x : ℝ) ∈ Set.Ioo (t r.castSucc) (t r.succ) →
            j x = v :=
  Iff.rfl

private theorem partition_mem_unitInterval {m : ℕ} {t : Fin (m + 1) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last m) = 1) (hmono : StrictMono t) (i : Fin (m + 1)) :
    t i ∈ unitInterval :=
  ⟨ht0 ▸ hmono.monotone (Fin.zero_le i), ht1 ▸ hmono.monotone (Fin.le_last i)⟩

/-- Constant functions on `unitInterval` are piecewise constant. -/
theorem IsPiecewiseConstant.const (c : ℝ) : IsPiecewiseConstant (fun _ : unitInterval ↦ c) := by
  refine ⟨1, Nat.one_pos, ![0, 1], rfl, rfl, ?_, fun _ ↦ ⟨c, fun _ _ ↦ rfl⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The zero function on `unitInterval` is piecewise constant. -/
theorem IsPiecewiseConstant.zero : IsPiecewiseConstant (0 : unitInterval → ℝ) :=
  IsPiecewiseConstant.const 0

/-- Piecewise constant functions are closed under negation. -/
theorem IsPiecewiseConstant.neg {j : unitInterval → ℝ} (hj : IsPiecewiseConstant j) :
    IsPiecewiseConstant (-j) := by
  rcases hj with ⟨m, hm, t, ht0, ht1, hmono, hv⟩
  exact ⟨m, hm, t, ht0, ht1, hmono, fun r ↦
    let ⟨v, hvr⟩ := hv r; ⟨-v, fun x hx ↦ by simp [hvr x hx]⟩⟩

/-- Piecewise constant functions are closed under scalar multiplication. -/
theorem IsPiecewiseConstant.smul (c : ℝ) {j : unitInterval → ℝ} (hj : IsPiecewiseConstant j) :
    IsPiecewiseConstant (c • j) := by
  rcases hj with ⟨m, hm, t, ht0, ht1, hmono, hv⟩
  exact ⟨m, hm, t, ht0, ht1, hmono, fun r ↦
    let ⟨v, hvr⟩ := hv r; ⟨c * v, fun x hx ↦ by simp [Pi.smul_apply, hvr x hx]⟩⟩

/-- Construct a partition from a finite set of real numbers in `[0, 1]` containing `0` and `1`. -/
private theorem exists_strictMono_partition_of_finset (S : Finset ℝ)
    (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S) (hsub : ∀ z ∈ S, z ∈ unitInterval) :
    ∃ (m : ℕ) (_ : 0 < m) (t : Fin (m + 1) → ℝ),
      t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t ∧ Set.range t = (S : Set ℝ) := by
  have hcard2 : 2 ≤ S.card := by
    have hsub2 : ({0, 1} : Finset ℝ) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact h0
      · exact Finset.mem_singleton.mp hz1 ▸ h1
    simpa using Finset.card_le_card hsub2
  let m := S.card - 1
  have hm : 0 < m := by omega
  have hcard : S.card = m + 1 := by omega
  let e := S.orderEmbOfFin hcard
  refine ⟨m, hm, fun i ↦ e i, ?_, ?_, e.strictMono, S.range_orderEmbOfFin hcard⟩
  · refine le_antisymm ?_ (hsub _ (S.orderEmbOfFin_mem hcard 0)).1
    obtain ⟨i, hi⟩ : (0 : ℝ) ∈ Set.range e := S.range_orderEmbOfFin hcard ▸ h0
    exact hi ▸ e.monotone (Fin.zero_le i)
  · refine le_antisymm (hsub _ (S.orderEmbOfFin_mem hcard (Fin.last m))).2 ?_
    obtain ⟨i, hi⟩ : (1 : ℝ) ∈ Set.range e := S.range_orderEmbOfFin hcard ▸ h1
    exact hi ▸ e.monotone (Fin.le_last i)

private theorem mem_range_or_mem_Ioo_of_partition {m : ℕ}
    {s : Fin (m + 1) → ℝ} (hs0 : s 0 = 0) (hs1 : s (Fin.last m) = 1)
    {z : ℝ} (hz : z ∈ unitInterval) :
    z ∈ Set.range s ∨ ∃ q : Fin m, z ∈ Set.Ioo (s q.castSucc) (s q.succ) := by
  classical
  by_cases hmem : z ∈ Set.range s
  · exact Or.inl hmem
  · right
    let S_le : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ s i ≤ z)
    have hne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ hz.1⟩⟩
    let i_max := S_le.max' hne
    have hi_le : s i_max ≤ z := (Finset.mem_filter.mp (Finset.max'_mem S_le hne)).2
    have hi_lt : s i_max < z := lt_of_le_of_ne hi_le (fun h ↦ hmem ⟨i_max, h⟩)
    have hi_ne_last : i_max ≠ Fin.last m := by
      intro hlast
      rw [hlast, hs1] at hi_lt
      exact not_lt_of_ge hz.2 hi_lt
    let q : Fin m := ⟨i_max.val, Nat.lt_of_le_of_ne (Fin.is_le i_max)
      (fun hval ↦ hi_ne_last (Fin.ext hval))⟩
    have hq_eq : q.castSucc = i_max := Fin.ext rfl
    refine ⟨q, hq_eq ▸ hi_lt, ?_⟩
    by_contra hnotlt
    push Not at hnotlt
    have hle_max := Finset.le_max' S_le q.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotlt⟩)
    exact absurd (hq_eq ▸ hle_max) (not_le_of_gt q.castSucc_lt_succ)

private theorem subinterval_of_refinement {m n : ℕ}
    {s : Fin (m + 1) → ℝ} (hs0 : s 0 = 0) (hs1 : s (Fin.last m) = 1)
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (htmono : StrictMono t)
    (href : Set.range s ⊆ Set.range t) (r : Fin n) :
    ∃ q : Fin m, Set.Ioo (t r.castSucc) (t r.succ) ⊆ Set.Ioo (s q.castSucc) (s q.succ) := by
  have htr : t r.castSucc < t r.succ := htmono r.castSucc_lt_succ
  let mid : ℝ := (t r.castSucc + t r.succ) / 2
  have hmid_eq : mid = (t r.castSucc + t r.succ) / 2 := rfl
  have hmid_Ioo : mid ∈ Set.Ioo (t r.castSucc) (t r.succ) := ⟨by linarith, by linarith⟩
  have hmid_ui : mid ∈ unitInterval := by
    have h0 := partition_mem_unitInterval ht0 ht1 htmono r.castSucc
    have h1 := partition_mem_unitInterval ht0 ht1 htmono r.succ
    exact ⟨by linarith [h0.1, hmid_Ioo.1], by linarith [h1.2, hmid_Ioo.2]⟩
  have hmid_not_range_t : mid ∉ Set.range t := by
    rintro ⟨k, hk⟩
    rcases lt_or_ge k r.succ with hkr | hkr
    · linarith [htmono.monotone (Fin.le_castSucc_iff.mpr hkr), hmid_Ioo.1]
    · linarith [htmono.monotone hkr, hmid_Ioo.2]
  rcases mem_range_or_mem_Ioo_of_partition hs0 hs1 hmid_ui with hmem | ⟨q, hq⟩
  · exact absurd (href hmem) hmid_not_range_t
  · refine ⟨q, ?_⟩
    obtain ⟨k0, hk0⟩ := href ⟨q.castSucc, rfl⟩
    obtain ⟨k1, hk1⟩ := href ⟨q.succ, rfl⟩
    have hk0_le : k0 ≤ r.castSucc := by
      by_contra hgt
      push Not at hgt
      have hge : r.succ ≤ k0 :=
        Fin.le_iff_val_le_val.mpr (Fin.val_succ r ▸ Nat.add_one_le_iff.mpr (Fin.lt_def.mp hgt))
      linarith [htmono.monotone hge, hq.1, hmid_Ioo.2]
    have hk1_ge : r.succ ≤ k1 := by
      by_contra hlt
      push Not at hlt
      linarith [htmono.monotone (Fin.le_castSucc_iff.mpr hlt), hq.2, hmid_Ioo.1]
    exact Set.Ioo_subset_Ioo (hk0 ▸ htmono.monotone hk0_le) (hk1 ▸ htmono.monotone hk1_ge)

/-- Piecewise constant functions are closed under addition. -/
theorem IsPiecewiseConstant.add {j₁ j₂ : unitInterval → ℝ}
    (hj₁ : IsPiecewiseConstant j₁) (hj₂ : IsPiecewiseConstant j₂) :
    IsPiecewiseConstant (j₁ + j₂) := by
  classical
  rcases hj₁ with ⟨m₁, _, t₁, ht₁0, ht₁1, hmono₁, hv₁⟩
  rcases hj₂ with ⟨m₂, _, t₂, ht₂0, ht₂1, hmono₂, hv₂⟩
  let S : Finset ℝ := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  have h0 : (0 : ℝ) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht₁0⟩)
  have h1 : (1 : ℝ) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last m₁, Finset.mem_univ _, ht₁1⟩)
  have hsub : ∀ z ∈ S, z ∈ unitInterval := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hz | hz <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    · exact partition_mem_unitInterval ht₁0 ht₁1 hmono₁ i
    · exact partition_mem_unitInterval ht₂0 ht₂1 hmono₂ i
  obtain ⟨m, hm, t, ht0, ht1, hmono, hrange⟩ :=
    exists_strictMono_partition_of_finset S h0 h1 hsub
  have href₁ : Set.range t₁ ⊆ Set.range t := hrange ▸ fun _ ⟨i, hi⟩ ↦
    hi ▸ Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have href₂ : Set.range t₂ ⊆ Set.range t := hrange ▸ fun _ ⟨i, hi⟩ ↦
    hi ▸ Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine ⟨m, hm, t, ht0, ht1, hmono, fun r ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := subinterval_of_refinement ht₁0 ht₁1 ht0 ht1 hmono href₁ r
  obtain ⟨q₂, hq₂⟩ := subinterval_of_refinement ht₂0 ht₂1 ht0 ht1 hmono href₂ r
  obtain ⟨v₁, hv₁'⟩ := hv₁ q₁
  obtain ⟨v₂, hv₂'⟩ := hv₂ q₂
  exact ⟨v₁ + v₂, fun x hx ↦ by simp [hv₁' x (hq₁ hx), hv₂' x (hq₂ hx)]⟩

/-- Piecewise constant functions are closed under subtraction. -/
theorem IsPiecewiseConstant.sub {j₁ j₂ : unitInterval → ℝ}
    (hj₁ : IsPiecewiseConstant j₁) (hj₂ : IsPiecewiseConstant j₂) :
    IsPiecewiseConstant (j₁ - j₂) :=
  sub_eq_add_neg j₁ j₂ ▸ hj₁.add hj₂.neg

/-- Constant indicator functions of order-connected subsets (intervals) of `unitInterval` are
piecewise constant. -/
theorem isPiecewiseConstant_indicator_ordConnected {A : Set unitInterval}
    (hA : A.OrdConnected) (c : ℝ) :
    IsPiecewiseConstant (A.indicator fun _ ↦ c) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using IsPiecewiseConstant.zero
  · obtain ⟨hIoo, hIcc⟩ := ordConnected_Ioo_subset_and_subset_Icc hA hne
    let a : unitInterval := sInf A
    let b : unitInterval := sSup A
    let S : Finset ℝ := {0, 1, (a : ℝ), (b : ℝ)}
    have hsub : ∀ z ∈ S, z ∈ unitInterval := by
      intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact unitInterval.zero_mem
      · exact unitInterval.one_mem
      · exact a.2
      · exact b.2
    obtain ⟨m, hm, t, ht0, ht1, hmono, hrange⟩ :=
      exists_strictMono_partition_of_finset S (by simp [S]) (by simp [S]) hsub
    obtain ⟨ia, hia⟩ : (a : ℝ) ∈ Set.range t := by rw [hrange]; simp [S]
    obtain ⟨ib, hib⟩ : (b : ℝ) ∈ Set.range t := by rw [hrange]; simp [S]
    refine ⟨m, hm, t, ht0, ht1, hmono, fun r ↦ ?_⟩
    by_cases h_in : (a : ℝ) ≤ t r.castSucc ∧ t r.succ ≤ (b : ℝ)
    · exact ⟨c, fun x hx ↦ Set.indicator_of_mem
        (hIoo ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_lt h_in.1 hx.1),
          Subtype.coe_lt_coe.mp (lt_of_lt_of_le hx.2 h_in.2)⟩) _⟩
    · refine ⟨0, fun x hx ↦ Set.indicator_of_notMem (fun hxA ↦ ?_) _⟩
      have hxIcc := hIcc hxA
      rcases not_and_or.mp h_in with hna | hnb
      · push Not at hna
        have hia_ge : r.succ ≤ ia := by
          by_contra hlt; push Not at hlt
          linarith [hmono.monotone (Fin.le_castSucc_iff.mpr hlt)]
        exact not_le_of_gt (lt_of_lt_of_le hx.2 (hia ▸ hmono.monotone hia_ge))
          (Subtype.coe_le_coe.mpr hxIcc.1)
      · push Not at hnb
        have hib_le : ib ≤ r.castSucc := by
          by_contra hgt; push Not at hgt
          have hge : r.succ ≤ ib :=
            Fin.le_iff_val_le_val.mpr (Fin.val_succ r ▸ Nat.add_one_le_iff.mpr (Fin.lt_def.mp hgt))
          linarith [hmono.monotone hge]
        exact not_le_of_gt (lt_of_le_of_lt (hib ▸ hmono.monotone hib_le) hx.1)
          (Subtype.coe_le_coe.mpr hxIcc.2)

private theorem isPiecewiseConstant_ray_indicator (c : unitInterval) (closed : Bool) (α : ℝ) :
    IsPiecewiseConstant (fun x ↦ α * (if closed then Set.Ici c else Set.Ioi c).indicator 1 x) := by
  have hEq :
      (fun x ↦ α * (if closed then Set.Ici c else Set.Ioi c).indicator (1 : unitInterval → ℝ) x) =
        (if closed then Set.Ici c else Set.Ioi c).indicator (fun _ ↦ α) := by
    ext x
    by_cases hx : x ∈ (if closed then Set.Ici c else Set.Ioi c) <;> simp [hx]
  rw [hEq]
  cases closed
  · exact isPiecewiseConstant_indicator_ordConnected ordConnected_Ioi α
  · exact isPiecewiseConstant_indicator_ordConnected ordConnected_Ici α

private theorem eVariationOn_add_le (f g : unitInterval → ℝ) (s : Set unitInterval) :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc
    (∑ i ∈ Finset.range n, edist ((f + g) (u (i + 1))) ((f + g) (u i)))
      ≤ ∑ i ∈ Finset.range n,
          (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Pi.add_apply, edist_dist, Real.dist_eq, add_sub_add_comm]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
      add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private theorem eVariationOn_ray_indicator_le (c : unitInterval) (closed : Bool) (α : ℝ) :
    eVariationOn
      (fun x : unitInterval ↦
        α * (if closed then Set.Ici c else Set.Ioi c).indicator 1 x) Set.univ ≤
      ENNReal.ofReal |α| := by
  let g : unitInterval → ℝ := fun x ↦ (if closed then Set.Ici c else Set.Ioi c).indicator 1 x
  have hg_mono : MonotoneOn g Set.univ := by
    intro x _ y _ hxy
    dsimp only [g]
    cases closed <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hx : c < x
      · simp [Set.mem_Ioi.mpr hx, Set.mem_Ioi.mpr (lt_of_lt_of_le hx hxy)]
      · by_cases hy : c < y <;> simp [Set.mem_Ioi.not.mpr hx, hy]
    · by_cases hx : c ≤ x
      · simp [Set.mem_Ici.mpr hx, Set.mem_Ici.mpr (hx.trans hxy)]
      · by_cases hy : c ≤ y <;> simp [Set.mem_Ici.not.mpr hx, hy]
  have hg_var : eVariationOn g Set.univ ≤ 1 := by
    have hIcc : (Set.univ : Set unitInterval) = Set.univ ∩ Set.Icc 0 1 :=
      Set.ext fun x ↦ ⟨fun _ ↦ ⟨mem_univ _, x.2.1, x.2.2⟩, fun _ ↦ mem_univ _⟩
    rw [hIcc, hg_mono.eVariationOn_eq (mem_univ 0) (mem_univ 1)]
    have hg0 : 0 ≤ g 0 := by
      dsimp only [g]
      by_cases h0 : (0 : unitInterval) ∈ (if closed then Set.Ici c else Set.Ioi c) <;> simp [h0]
    have hg1 : g 1 ≤ 1 := by
      dsimp only [g]
      by_cases h1 : (1 : unitInterval) ∈ (if closed then Set.Ici c else Set.Ioi c) <;> simp [h1]
    simpa using ENNReal.ofReal_le_ofReal (by linarith : g 1 - g 0 ≤ 1)
  let C : ℝ≥0 := ⟨|α|, abs_nonneg α⟩
  have hlip : LipschitzWith C (fun y : ℝ ↦ α * y) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (α * x) (α * y) ≤ |α| * dist x y
    simp [Real.dist_eq, ← mul_sub, abs_mul]
  calc
    eVariationOn (fun x ↦ α * g x) Set.univ
      = eVariationOn ((fun y : ℝ ↦ α * y) ∘ g) Set.univ := rfl
    _ ≤ (C : ℝ≥0∞) * eVariationOn g Set.univ :=
      hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
    _ ≤ (C : ℝ≥0∞) * 1 := by gcongr
    _ = ENNReal.ofReal |α| := by rw [mul_one, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg α)]; rfl

private theorem eVariationOn_finset_sum_le {ι : Type*} (s : Finset ι)
    (F : ι → unitInterval → ℝ) :
    eVariationOn (fun x ↦ ∑ i ∈ s, F i x) Set.univ ≤
      ∑ i ∈ s, eVariationOn (F i) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ((fun _ : unitInterval ↦ (0 : ℝ)) '' Set.univ).Subsingleton := by
      rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩; rfl
    simp [eVariationOn.constant_on h0]
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + (fun x ↦ ∑ i ∈ s, F i x) :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha]
    exact (eVariationOn_add_le _ _ _).trans (add_le_add le_rfl ih)

private theorem isPiecewiseConstant_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → unitInterval → ℝ) (hF : ∀ i ∈ s, IsPiecewiseConstant (F i)) :
    IsPiecewiseConstant (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPiecewiseConstant.zero
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + (fun x ↦ ∑ i ∈ s, F i x) :=
      funext fun x ↦ Finset.sum_insert ha
    exact hEq ▸ (hF a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)))

/-- Every piecewise constant finite-jump function on `unitInterval` admits an exact finite
decomposition into closed and open upper ray indicators whose jump magnitudes sum to at most the
total variation `(eVariationOn j Set.univ).toReal`. -/
theorem IsPiecewiseConstant.exists_ray_decomp {j : unitInterval → ℝ}
    (hj : IsPiecewiseConstant j) :
    ∃ (k : ℕ) (α : Fin k → ℝ) (c : Fin k → unitInterval) (closed : Fin k → Bool),
      (∀ x : unitInterval,
        j x = j 0 + ∑ l : Fin k,
          α l * (if closed l then Set.Ici (c l) else Set.Ioi (c l)).indicator 1 x) ∧
      (∑ l : Fin k, |α l| ≤ (eVariationOn j Set.univ).toReal) := by
  classical
  rcases hj with ⟨m, hm, t, ht0, ht1, hmono, hv⟩
  choose v hv_spec using hv
  let tI : Fin (m + 1) → unitInterval := fun i ↦ ⟨t i, partition_mem_unitInterval ht0 ht1 hmono i⟩
  have htI0 : tI 0 = 0 := Subtype.ext ht0
  have htIlast : tI (Fin.last m) = 1 := Subtype.ext ht1
  let mid : Fin m → unitInterval := fun r ↦
    ⟨(t r.castSucc + t r.succ) / 2, by
      constructor <;> linarith [(tI r.castSucc).2.1, (tI r.succ).2.2, hmono r.castSucc_lt_succ]⟩
  have hmid_Ioo : ∀ r : Fin m, (mid r : ℝ) ∈ Set.Ioo (t r.castSucc) (t r.succ) := fun r ↦
    ⟨by change t r.castSucc < (t r.castSucc + t r.succ) / 2; linarith [hmono r.castSucc_lt_succ],
      by change (t r.castSucc + t r.succ) / 2 < t r.succ; linarith [hmono r.castSucc_lt_succ]⟩
  have hj_mid : ∀ r : Fin m, j (mid r) = v r := fun r ↦ hv_spec r (mid r) (hmid_Ioo r)
  let u : ℕ → unitInterval := fun l ↦
    if hl : l < 2 * m then
      if l % 2 = 0 then tI ⟨l / 2, by omega⟩ else mid ⟨l / 2, by omega⟩
    else 1
  have hu_mono : Monotone u := by
    refine monotone_nat_of_le_succ fun l ↦ ?_
    by_cases hl1 : l + 1 < 2 * m
    · have hl0 : l < 2 * m := by omega
      rcases Nat.mod_two_eq_zero_or_one l with hmod | hmod
      · have hmod1 : (l + 1) % 2 = 1 := by omega
        have hdiv : (l + 1) / 2 = l / 2 := by omega
        simp only [u, hl0, hl1, ↓reduceDIte, hmod, hmod1, one_ne_zero, ↓reduceIte, hdiv]
        exact Subtype.coe_le_coe.mp (hmid_Ioo ⟨l / 2, by omega⟩).1.le
      · have hmod1 : (l + 1) % 2 = 0 := by omega
        have hdiv : (l + 1) / 2 = l / 2 + 1 := by omega
        simp only [u, hl0, hl1, ↓reduceDIte, hmod, hmod1, one_ne_zero, ↓reduceIte]
        have hsucc :
            (⟨(l + 1) / 2, by omega⟩ : Fin (m + 1)) = (⟨l / 2, by omega⟩ : Fin m).succ :=
          Fin.ext hdiv
        exact hsucc ▸ Subtype.coe_le_coe.mp (hmid_Ioo ⟨l / 2, by omega⟩).2.le
    · have hu1 : u (l + 1) = 1 := dite_eq_right hl1
      rw [hu1]
      exact (u l).2.2
  let α : Fin (2 * m) → ℝ := fun l ↦ j (u (l.val + 1)) - j (u l.val)
  let c : Fin (2 * m) → unitInterval := fun l ↦
    tI ⟨(l.val + 1) / 2, by have := l.is_lt; omega⟩
  let closed : Fin (2 * m) → Bool := fun l ↦ decide (l.val % 2 = 1)
  have hpointwise : ∀ x : unitInterval,
      j x = j 0 + ∑ l : Fin (2 * m),
        α l * (if closed l then Set.Ici (c l) else Set.Ioi (c l)).indicator 1 x := by
    let Φ : ∀ l : ℕ, l ≤ 2 * m → unitInterval → ℝ := fun l _ x ↦
      if hl' : l < 2 * m then
        if x ∈ (if decide (l % 2 = 0) then Set.Ici (tI ⟨l / 2, by omega⟩)
          else Set.Ioi (tI ⟨l / 2, by omega⟩)) then j (u l) else j x
      else if x = 1 then j 1 else j x
    have hΦ_step : ∀ (x : unitInterval) (l : ℕ) (hl : l < 2 * m),
        α ⟨l, hl⟩ * (if closed ⟨l, hl⟩ then Set.Ici (c ⟨l, hl⟩) else Set.Ioi (c ⟨l, hl⟩)).indicator
          1 x = Φ (l + 1) (by omega) x - Φ l (by omega) x := by
      intro x l hl
      have hL1 : Φ (l + 1) (by omega) x =
          if x ∈ (if closed ⟨l, hl⟩ then Set.Ici (c ⟨l, hl⟩) else Set.Ioi (c ⟨l, hl⟩)) then
            j (u (l + 1)) else j x := by
        by_cases hl1 : l + 1 < 2 * m
        · have hdec : decide ((l + 1) % 2 = 0) = decide (l % 2 = 1) :=
            decide_eq_decide.mpr (by omega)
          simp only [Φ, hl1, ↓reduceDIte, closed, c, hdec]
        · have hmod1 : l % 2 = 1 := by omega
          have hdiv : (l + 1) / 2 = m := by omega
          have hc_one : c ⟨l, hl⟩ = 1 := by
            dsimp only [c]
            exact (Fin.ext hdiv : (⟨(l + 1) / 2, by omega⟩ : Fin (m + 1)) = Fin.last m) ▸ htIlast
          have hcl_true : closed ⟨l, hl⟩ = true := decide_eq_true hmod1
          have hu1 : u (l + 1) = 1 := dite_eq_right hl1
          have hIci1 : Set.Ici (1 : unitInterval) = {1} :=
            Set.ext fun y ↦ ⟨fun hy ↦ le_antisymm y.2.2 hy, fun hy ↦ hy ▸ le_rfl⟩
          simp only [Φ, hl1, ↓reduceDIte, hcl_true, ↓reduceIte, hc_one, hIci1, hu1,
            mem_singleton_iff]
      have hL0 : Φ l (by omega) x =
          if x ∈ (if decide (l % 2 = 0) then Set.Ici (tI ⟨l / 2, by omega⟩)
            else Set.Ioi (tI ⟨l / 2, by omega⟩)) then j (u l) else j x := dite_eq_left hl
      rw [hL1, hL0]
      rcases Nat.mod_two_eq_zero_or_one l with hmod | hmod
      · have hcl : closed ⟨l, hl⟩ = false := by
          dsimp only [closed]; exact decide_eq_false (by omega)
        have hdec0 : decide (l % 2 = 0) = true := decide_eq_true hmod
        have hdiv : (l + 1) / 2 = l / 2 := by omega
        have hc_eq : c ⟨l, hl⟩ = tI ⟨l / 2, by omega⟩ := by
          dsimp only [c]; congr 1; ext; exact hdiv
        simp only [α, hcl, hdec0, hc_eq, Bool.false_eq_true, ↓reduceIte]
        by_cases hx_gt : tI ⟨l / 2, by omega⟩ < x
        · have hm1 : x ∈ Set.Ioi (tI ⟨l / 2, by omega⟩) := hx_gt
          have hm2 : x ∈ Set.Ici (tI ⟨l / 2, by omega⟩) := hx_gt.le
          simp [hm1, hm2]
        · push Not at hx_gt
          have hm1 : x ∉ Set.Ioi (tI ⟨l / 2, by omega⟩) := not_lt.mpr hx_gt
          rcases eq_or_lt_of_le hx_gt with h_eq | hx_lt
          · have hu_eq : u l = x := by rw [h_eq]; simp [u, hl, hmod]
            have hm2 : x ∈ Set.Ici (tI ⟨l / 2, by omega⟩) := h_eq.ge
            simp [hm1, hm2, hu_eq]
          · have hm2 : x ∉ Set.Ici (tI ⟨l / 2, by omega⟩) := not_le.mpr hx_lt
            simp [hm1, hm2]
      · have hcl : closed ⟨l, hl⟩ = true := by
          dsimp only [closed]; exact decide_eq_true hmod
        have hdec0 : decide (l % 2 = 0) = false := decide_eq_false (by omega)
        have hdiv : (l + 1) / 2 = l / 2 + 1 := by omega
        let r : Fin m := ⟨l / 2, by omega⟩
        have hc_eq : c ⟨l, hl⟩ = tI r.succ := by dsimp only [c]; congr 1; ext; exact hdiv
        have ht_eq : tI ⟨l / 2, by omega⟩ = tI r.castSucc := rfl
        have hul : j (u l) = v r := by
          have : u l = mid r := by simp [u, hl, hmod, r]
          rw [this, hj_mid r]
        simp only [α, hcl, hdec0, hc_eq, ht_eq, ↓reduceIte, Bool.false_eq_true]
        by_cases hx_ge : tI r.succ ≤ x
        · have hm1 : x ∈ Set.Ici (tI r.succ) := hx_ge
          have hm2 : x ∈ Set.Ioi (tI r.castSucc) :=
            lt_of_lt_of_le (hmono r.castSucc_lt_succ) hx_ge
          simp [hm1, hm2]
        · push Not at hx_ge
          have hm1 : x ∉ Set.Ici (tI r.succ) := not_le.mpr hx_ge
          by_cases hx_gt : tI r.castSucc < x
          · have hm2 : x ∈ Set.Ioi (tI r.castSucc) := hx_gt
            have hjx : j x = v r := hv_spec r x ⟨hx_gt, hx_ge⟩
            simp [hm1, hm2, hul, hjx]
          · have hm2 : x ∉ Set.Ioi (tI r.castSucc) := hx_gt
            simp [hm1, hm2]
    have hsum_telescope : ∀ (x : unitInterval) (n : ℕ) (hn : n ≤ 2 * m),
        ∑ l : Fin n,
          α ⟨l.val, by omega⟩ *
            (if closed ⟨l.val, by omega⟩ then Set.Ici (c ⟨l.val, by omega⟩)
              else Set.Ioi (c ⟨l.val, by omega⟩)).indicator 1 x =
          Φ n hn x - Φ 0 (by omega) x := by
      intro x n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), hΦ_step x n (by omega)]
        ring
    intro x
    have htel := hsum_telescope x (2 * m) le_rfl
    have hΦ0 : Φ 0 (by omega) x = j 0 := by
      have h2m : 0 < 2 * m := by omega
      have h1 : Φ 0 (by omega) x = if x ∈ Set.Ici (tI 0) then j (u 0) else j x := by simp [Φ, h2m]
      have hx0 : x ∈ Set.Ici (tI 0) := htI0 ▸ x.2.1
      have hu0 : u 0 = 0 := by simp [u, h2m, htI0]
      rw [h1, ite_eq_left hx0, hu0]
    have hΦlast : Φ (2 * m) le_rfl x = j x := by
      have h1 : Φ (2 * m) le_rfl x = if x = 1 then j 1 else j x := dite_eq_right (lt_irrefl _)
      rw [h1]
      split_ifs with hx1
      · subst hx1; rfl
      · rfl
    linarith [show (∑ l : Fin (2 * m),
        α l * (if closed l then Set.Ici (c l) else Set.Ioi (c l)).indicator 1 x) =
        j x - j 0 by simpa [hΦ0, hΦlast] using htel]
  refine ⟨2 * m, α, c, closed, hpointwise, ?_⟩
  have hvar_lt_top : eVariationOn j Set.univ < ∞ := by
    let S_ray : unitInterval → ℝ := fun x ↦ ∑ l : Fin (2 * m),
        α l * (if closed l then Set.Ici (c l) else Set.Ioi (c l)).indicator 1 x
    have hj_eq : j = (fun _ ↦ j 0) + S_ray := funext hpointwise
    have hconst_var : eVariationOn (fun _ : unitInterval ↦ j 0) Set.univ = 0 := by
      apply eVariationOn.constant_on
      rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩
      rfl
    calc
      eVariationOn j Set.univ
        = eVariationOn ((fun _ ↦ j 0) + S_ray) Set.univ := congrArg (eVariationOn · Set.univ) hj_eq
      _ ≤ eVariationOn (fun _ : unitInterval ↦ j 0) Set.univ + eVariationOn S_ray Set.univ :=
        eVariationOn_add_le _ _ _
      _ = eVariationOn S_ray Set.univ := by rw [hconst_var, zero_add]
      _ ≤ ∑ l : Fin (2 * m), ENNReal.ofReal |α l| :=
        (eVariationOn_finset_sum_le Finset.univ _).trans
          (Finset.sum_le_sum fun l _ ↦ eVariationOn_ray_indicator_le (c l) (closed l) (α l))
      _ < ∞ := ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hsum_fin :
      (∑ l : Fin (2 * m), |α l|) =
        (∑ i ∈ Finset.range (2 * m), edist (j (u (i + 1))) (j (u i))).toReal := by
    rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]
  rw [hsum_fin]
  exact ENNReal.toReal_mono hvar_lt_top.ne (eVariationOn.sum_le hu_mono (fun _ ↦ mem_univ _))

/-- Every piecewise constant function on `unitInterval` has bounded variation on `Set.univ`. -/
theorem IsPiecewiseConstant.boundedVariationOn_univ {j : unitInterval → ℝ}
    (hj : IsPiecewiseConstant j) : BoundedVariationOn j Set.univ := by
  obtain ⟨k, α, c, closed, hdecomp, -⟩ := hj.exists_ray_decomp
  let S_ray : unitInterval → ℝ := fun x ↦ ∑ l : Fin k,
      α l * (if closed l then Set.Ici (c l) else Set.Ioi (c l)).indicator 1 x
  have hj_eq : j = (fun _ ↦ j 0) + S_ray := funext hdecomp
  have hconst_var : eVariationOn (fun _ : unitInterval ↦ j 0) Set.univ = 0 := by
    apply eVariationOn.constant_on
    rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩
    rfl
  refine ne_of_lt ?_
  calc
    eVariationOn j Set.univ
      = eVariationOn ((fun _ ↦ j 0) + S_ray) Set.univ := congrArg (eVariationOn · Set.univ) hj_eq
    _ ≤ eVariationOn (fun _ : unitInterval ↦ j 0) Set.univ + eVariationOn S_ray Set.univ :=
      eVariationOn_add_le _ _ _
    _ = eVariationOn S_ray Set.univ := by rw [hconst_var, zero_add]
    _ ≤ ∑ l : Fin k, ENNReal.ofReal |α l| :=
      (eVariationOn_finset_sum_le Finset.univ _).trans
        (Finset.sum_le_sum fun l _ ↦ eVariationOn_ray_indicator_le (c l) (closed l) (α l))
    _ < ∞ := ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Every piecewise constant function on `unitInterval` is bounded. -/
theorem IsPiecewiseConstant.isBounded {j : unitInterval → ℝ}
    (hj : IsPiecewiseConstant j) : IsBounded j := by
  have hbv := hj.boundedVariationOn_univ
  refine ⟨|j 0| + (eVariationOn j Set.univ).toReal, fun x ↦ ?_⟩
  have hdist : |j x - j 0| ≤ (eVariationOn j Set.univ).toReal :=
    Real.dist_eq (j x) (j 0) ▸ hbv.dist_le (mem_univ x) (mem_univ 0)
  linarith [abs_sub_abs_le_abs_sub (j x) (j 0)]

/-- Every piecewise constant function on `unitInterval` is measurable. -/
theorem IsPiecewiseConstant.measurable {j : unitInterval → ℝ}
    (hj : IsPiecewiseConstant j) : Measurable j :=
  hj.boundedVariationOn_univ.measurable

/-- Every piecewise constant function on `unitInterval` is integrable with respect to `volume`. -/
theorem IsPiecewiseConstant.integrable {j : unitInterval → ℝ}
    (hj : IsPiecewiseConstant j) : Integrable j volume :=
  hj.boundedVariationOn_univ.integrable

/-- The pointwise product of a piecewise constant function and a continuous function on
`unitInterval` decomposes as the sum of a piecewise constant function and a continuous function. -/
theorem IsPiecewiseConstant.exists_mul_continuous_decomp {j : unitInterval → ℝ}
    (hj : IsPiecewiseConstant j) (u : C(unitInterval, ℝ)) :
    ∃ (j' : unitInterval → ℝ) (h' : C(unitInterval, ℝ)),
      IsPiecewiseConstant j' ∧ ∀ x : unitInterval, j x * u x = j' x + h' x := by
  obtain ⟨k, α, c, closed, hdecomp, -⟩ := hj.exists_ray_decomp
  let R : Fin k → Set unitInterval := fun l ↦
    if closed l then Set.Ici (c l) else Set.Ioi (c l)
  let j' : unitInterval → ℝ := fun x ↦
    ∑ l : Fin k, (α l * u (c l)) * (R l).indicator 1 x
  let w : Fin k → C(unitInterval, ℝ) := fun l ↦ u - ContinuousMap.const unitInterval (u (c l))
  have hR_cont : ∀ l : Fin k, Continuous ((R l).indicator (w l)) := fun l ↦ by
    dsimp only [R]
    cases closed l
    · exact continuous_indicator_Ioi_of_eq_zero (sub_self (u (c l)))
    · exact continuous_indicator_Ici_of_eq_zero (sub_self (u (c l)))
  let h'_fun : unitInterval → ℝ := fun x ↦
    j 0 * u x + ∑ l : Fin k, α l * (R l).indicator (w l) x
  have hh'_cont : Continuous h'_fun := by
    refine (continuous_const.mul u.continuous).add ?_
    have : ∀ l ∈ (Finset.univ : Finset (Fin k)),
        Continuous (fun x ↦ α l * (R l).indicator (w l) x) :=
      fun l _ ↦ continuous_const.mul (hR_cont l)
    fun_prop
  refine ⟨j', ⟨h'_fun, hh'_cont⟩, isPiecewiseConstant_finset_sum Finset.univ _ fun l _ ↦
      isPiecewiseConstant_ray_indicator (c l) (closed l) (α l * u (c l)), fun x ↦ ?_⟩
  dsimp only [j', h'_fun, ContinuousMap.coe_mk]
  rw [hdecomp x, add_mul, Finset.sum_mul]
  have hterm : ∀ l : Fin k,
      α l * (R l).indicator 1 x * u x =
        α l * u (c l) * (R l).indicator 1 x + α l * (R l).indicator (w l) x := fun l ↦ by
    by_cases hx : x ∈ R l
    · simp only [hx, indicator_of_mem, Pi.one_apply, w, ContinuousMap.sub_apply,
        ContinuousMap.const_apply]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      ring
  have hsum : (∑ l : Fin k, α l * (R l).indicator 1 x * u x) =
      (∑ l : Fin k, α l * u (c l) * (R l).indicator 1 x) +
        ∑ l : Fin k, α l * (R l).indicator (w l) x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ hterm l
  rw [hsum]
  ring

/-! ### Pure jump functions, uniform equicontinuity, and piecewise equicontinuous families -/

/-- A function `j : unitInterval → ℝ` is a pure jump function if it can be represented as a
constant plus an absolutely summable countable series of closed and open upper ray jumps on
`unitInterval`. -/
@[nolint defsWithUnderscore]
def IsPureJump (j : unitInterval → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (α β : ℕ → ℝ) (c : ℕ → unitInterval),
    Summable (fun k ↦ |α k|) ∧ Summable (fun k ↦ |β k|) ∧
      ∀ x : unitInterval,
        j x = c₀ + (∑' k, α k * (Set.Ici (c k)).indicator 1 x) +
          (∑' k, β k * (Set.Ioi (c k)).indicator 1 x)

/-- Definitional unfolding of `IsPureJump`. -/
theorem isPureJump_def (j : unitInterval → ℝ) :
    IsPureJump j =
      ∃ (c₀ : ℝ) (α β : ℕ → ℝ) (c : ℕ → unitInterval),
        Summable (fun k ↦ |α k|) ∧ Summable (fun k ↦ |β k|) ∧
          ∀ x : unitInterval,
            j x = c₀ + (∑' k, α k * (Set.Ici (c k)).indicator 1 x) +
              (∑' k, β k * (Set.Ioi (c k)).indicator 1 x) := by
  rfl

/-- Characterization of `IsPureJump`. -/
@[simp, grind =]
theorem isPureJump_iff {j : unitInterval → ℝ} :
    IsPureJump j ↔
      ∃ (c₀ : ℝ) (α β : ℕ → ℝ) (c : ℕ → unitInterval),
        Summable (fun k ↦ |α k|) ∧ Summable (fun k ↦ |β k|) ∧
          ∀ x : unitInterval,
            j x = c₀ + (∑' k, α k * (Set.Ici (c k)).indicator 1 x) +
              (∑' k, β k * (Set.Ioi (c k)).indicator 1 x) :=
  Iff.rfl

private theorem summable_ray_series {γ : ℕ → ℝ} (hγ : Summable (fun k ↦ |γ k|))
    (s : ℕ → Set unitInterval) (x : unitInterval) :
    Summable (fun k ↦ γ k * (s k).indicator 1 x) :=
  Summable.of_norm_bounded hγ fun k ↦ by
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ s k <;> simp [hx]

private theorem eVariationOn_tsum_ray_le {γ : ℕ → ℝ} (hγ : Summable (fun k ↦ |γ k|))
    (c : ℕ → unitInterval) (closed : Bool) :
    eVariationOn
      (fun x : unitInterval ↦
        ∑' k, γ k * (if closed then Set.Ici (c k) else Set.Ioi (c k)).indicator 1 x)
      Set.univ ≤ ENNReal.ofReal (∑' k, |γ k|) := by
  let term : ℕ → unitInterval → ℝ := fun k x ↦
    γ k * (if closed then Set.Ici (c k) else Set.Ioi (c k)).indicator 1 x
  let F : ℕ → unitInterval → ℝ := fun N x ↦ ∑ k ∈ Finset.range N, term k x
  let f : unitInterval → ℝ := fun x ↦ ∑' k, term k x
  have hpt : ∀ x ∈ (Set.univ : Set unitInterval), Tendsto (fun N ↦ F N x) atTop (𝓝 (f x)) :=
    fun x _ ↦ (summable_ray_series hγ _ x).hasSum.tendsto_sum_nat
  have hF_var : ∀ N : ℕ, eVariationOn (F N) Set.univ ≤ ENNReal.ofReal (∑' k, |γ k|) := fun N ↦ calc
    eVariationOn (F N) Set.univ
      ≤ ∑ k ∈ Finset.range N, eVariationOn (term k) Set.univ :=
        eVariationOn_finset_sum_le (Finset.range N) term
    _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal |γ k| :=
        Finset.sum_le_sum fun k _ ↦ eVariationOn_ray_indicator_le (c k) closed (γ k)
    _ = ENNReal.ofReal (∑ k ∈ Finset.range N, |γ k|) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg (γ k)).symm
    _ ≤ ENNReal.ofReal (∑' k, |γ k|) :=
        ENNReal.ofReal_le_ofReal (hγ.sum_le_tsum (Finset.range N) fun k _ ↦ abs_nonneg (γ k))
  by_contra hgt
  push Not at hgt
  obtain ⟨N, hN⟩ := (eVariationOn.lowerSemicontinuous_aux hpt hgt).exists
  exact not_lt_of_ge (hF_var N) hN

/-- Every piecewise constant finite-jump function on `unitInterval` is a pure jump function. -/
theorem IsPiecewiseConstant.isPureJump {j : unitInterval → ℝ} (hj : IsPiecewiseConstant j) :
    IsPureJump j := by
  obtain ⟨k, α₀, c₀_pts, closed, hdecomp, -⟩ := hj.exists_ray_decomp
  let α : ℕ → ℝ := fun n ↦ if hn : n < k then if closed ⟨n, hn⟩ then α₀ ⟨n, hn⟩ else 0 else 0
  let β : ℕ → ℝ := fun n ↦ if hn : n < k then if closed ⟨n, hn⟩ then 0 else α₀ ⟨n, hn⟩ else 0
  let c : ℕ → unitInterval := fun n ↦ if hn : n < k then c₀_pts ⟨n, hn⟩ else 0
  have hα0 : ∀ n ∉ Finset.range k, |α n| = 0 := fun n hn ↦ by
    rw [Finset.mem_range] at hn; simp [α, hn]
  have hβ0 : ∀ n ∉ Finset.range k, |β n| = 0 := fun n hn ↦ by
    rw [Finset.mem_range] at hn; simp [β, hn]
  refine ⟨j 0, α, β, c, summable_of_ne_finset_zero hα0, summable_of_ne_finset_zero hβ0, fun x ↦ ?_⟩
  have hα_tsum : (∑' n, α n * (Set.Ici (c n)).indicator 1 x) =
      ∑ n ∈ Finset.range k, α n * (Set.Ici (c n)).indicator 1 x :=
    tsum_eq_sum fun n hn ↦ by rw [Finset.mem_range] at hn; simp [α, hn]
  have hβ_tsum : (∑' n, β n * (Set.Ioi (c n)).indicator 1 x) =
      ∑ n ∈ Finset.range k, β n * (Set.Ioi (c n)).indicator 1 x :=
    tsum_eq_sum fun n hn ↦ by rw [Finset.mem_range] at hn; simp [β, hn]
  rw [hα_tsum, hβ_tsum, add_assoc, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range, hdecomp x]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : l.val < k := l.is_lt
  have hfin : (⟨l.val, hl⟩ : Fin k) = l := Fin.ext rfl
  simp only [α, β, c, hl, ↓reduceDIte, hfin]
  cases closed l <;> simp

/-- Every pure jump function on `unitInterval` has bounded variation on `Set.univ`. -/
theorem IsPureJump.boundedVariationOn_univ {j : unitInterval → ℝ} (hj : IsPureJump j) :
    BoundedVariationOn j Set.univ := by
  rcases hj with ⟨c₀, α, β, c, hα, hβ, hj_eq⟩
  let Sα : unitInterval → ℝ := fun x ↦ ∑' k, α k * (Set.Ici (c k)).indicator 1 x
  let Sβ : unitInterval → ℝ := fun x ↦ ∑' k, β k * (Set.Ioi (c k)).indicator 1 x
  have hfun : j = ((fun _ ↦ c₀) + Sα) + Sβ := funext hj_eq
  have hconst_var : eVariationOn (fun _ : unitInterval ↦ c₀) Set.univ = 0 := by
    apply eVariationOn.constant_on
    rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩
    rfl
  refine ne_of_lt ?_
  calc
    eVariationOn j Set.univ
      = eVariationOn (((fun _ ↦ c₀) + Sα) + Sβ) Set.univ :=
          congrArg (eVariationOn · Set.univ) hfun
    _ ≤ eVariationOn ((fun _ ↦ c₀) + Sα) Set.univ + eVariationOn Sβ Set.univ :=
          eVariationOn_add_le _ _ _
    _ ≤ (eVariationOn (fun _ : unitInterval ↦ c₀) Set.univ + eVariationOn Sα Set.univ) +
          eVariationOn Sβ Set.univ := add_le_add (eVariationOn_add_le _ _ _) le_rfl
    _ = eVariationOn Sα Set.univ + eVariationOn Sβ Set.univ := by rw [hconst_var, zero_add]
    _ ≤ ENNReal.ofReal (∑' k, |α k|) + ENNReal.ofReal (∑' k, |β k|) :=
          add_le_add (eVariationOn_tsum_ray_le hα c true) (eVariationOn_tsum_ray_le hβ c false)
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- Every pure jump function on `unitInterval` is bounded. -/
theorem IsPureJump.isBounded {j : unitInterval → ℝ} (hj : IsPureJump j) : IsBounded j := by
  have hbv := hj.boundedVariationOn_univ
  refine ⟨|j 0| + (eVariationOn j Set.univ).toReal, fun x ↦ ?_⟩
  have hdist : |j x - j 0| ≤ (eVariationOn j Set.univ).toReal :=
    Real.dist_eq (j x) (j 0) ▸ hbv.dist_le (mem_univ x) (mem_univ 0)
  linarith [abs_sub_abs_le_abs_sub (j x) (j 0)]

private theorem sum_edist_le_eVariationOn_univ (f : unitInterval → ℝ) {m : ℕ}
    (u v : Fin m → unitInterval) (huv : ∀ r : Fin m, u r ≤ v r)
    (hnext : ∀ (r₁ r₂ : Fin m), r₁ < r₂ → v r₁ ≤ u r₂) :
    (∑ r : Fin m, edist (f (v r)) (f (u r))) ≤ eVariationOn f Set.univ := by
  let w : ℕ → unitInterval := fun l ↦
    if hl : l < 2 * m then
      if l % 2 = 0 then u ⟨l / 2, by omega⟩ else v ⟨l / 2, by omega⟩
    else 1
  have hw_mono : Monotone w := by
    refine monotone_nat_of_le_succ fun l ↦ ?_
    by_cases hl1 : l + 1 < 2 * m
    · have hl0 : l < 2 * m := by omega
      rcases Nat.mod_two_eq_zero_or_one l with hmod | hmod
      · have hmod1 : (l + 1) % 2 = 1 := by omega
        have hdiv : (l + 1) / 2 = l / 2 := by omega
        simp only [w, hl0, hl1, ↓reduceDIte, hmod, hmod1, one_ne_zero, ↓reduceIte, hdiv]
        exact huv ⟨l / 2, by omega⟩
      · have hmod1 : (l + 1) % 2 = 0 := by omega
        have hdiv : (l + 1) / 2 = l / 2 + 1 := by omega
        simp only [w, hl0, hl1, ↓reduceDIte, hmod, hmod1, one_ne_zero, ↓reduceIte]
        have hlt : (⟨l / 2, by omega⟩ : Fin m) < ⟨(l + 1) / 2, by omega⟩ :=
          Fin.lt_def.mpr (by change l / 2 < (l + 1) / 2; omega)
        exact hnext _ _ hlt
    · have hw1 : w (l + 1) = 1 := dite_eq_right hl1
      rw [hw1]
      exact (w l).2.2
  let emb : Fin m ↪ ℕ := ⟨fun r ↦ 2 * r.val, fun r₁ r₂ h ↦ Fin.ext (by dsimp at h; omega)⟩
  have hsub : Finset.univ.map emb ⊆ Finset.range (2 * m) := by
    intro l hl
    rcases Finset.mem_map.mp hl with ⟨r, -, rfl⟩
    rw [Finset.mem_range]
    change 2 * r.val < 2 * m
    have := r.is_lt
    omega
  calc
    (∑ r : Fin m, edist (f (v r)) (f (u r)))
      = ∑ r : Fin m, edist (f (w (emb r + 1))) (f (w (emb r))) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr0 : 2 * r.val < 2 * m := by have := r.is_lt; omega
          have hr1 : 2 * r.val + 1 < 2 * m := by have := r.is_lt; omega
          have hm0 : (2 * r.val) % 2 = 0 := by omega
          have hm1 : (2 * r.val + 1) % 2 = 1 := by omega
          have hd0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
          have hd1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
          have hw0 : w (emb r) = u r := by
            change w (2 * r.val) = u r
            simp only [w, hr0, ↓reduceDIte, hm0, ↓reduceIte, hd0]
          have hw1 : w (emb r + 1) = v r := by
            change w (2 * r.val + 1) = v r
            simp only [w, hr1, ↓reduceDIte, hm1, one_ne_zero, ↓reduceIte, hd1]
          rw [hw0, hw1]
    _ = ∑ l ∈ Finset.univ.map emb, edist (f (w (l + 1))) (f (w l)) :=
          (Finset.sum_map Finset.univ emb (fun l ↦ edist (f (w (l + 1))) (f (w l)))).symm
    _ ≤ ∑ l ∈ Finset.range (2 * m), edist (f (w (l + 1))) (f (w l)) :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ eVariationOn f Set.univ :=
          eVariationOn.sum_le hw_mono (fun _ ↦ mem_univ _)

/-- The canonical inclusion `Subtype.val : unitInterval → ℝ` (`x ↦ x`) is not a pure jump
function, confirming that `IsPureJump` is non-tautological on continuous functions of bounded
variation. -/
theorem not_isPureJump_coe : ¬ IsPureJump (Subtype.val : unitInterval → ℝ) := by
  classical
  rintro ⟨c₀, α, β, c, hα, hβ, h_eq⟩
  have htend : Tendsto (fun N ↦ ∑' k, (|α (k + N)| + |β (k + N)|)) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun k ↦ |α k| + |β k|)
  obtain ⟨N, hN_lt⟩ := ((tendsto_order.mp htend).2 (1 / 2) (by norm_num)).exists
  let S_N : unitInterval → ℝ := fun x ↦
    c₀ + ∑ k ∈ Finset.range N,
      (α k * (Set.Ici (c k)).indicator 1 x + β k * (Set.Ioi (c k)).indicator 1 x)
  let R_N : unitInterval → ℝ := fun x ↦
    (∑' k, α (k + N) * (Set.Ici (c (k + N))).indicator 1 x) +
      (∑' k, β (k + N) * (Set.Ioi (c (k + N))).indicator 1 x)
  have hsplit : ∀ x : unitInterval, (x : ℝ) = S_N x + R_N x := by
    intro x
    have hα_split :=
      ((summable_ray_series hα (fun k ↦ Set.Ici (c k)) x).sum_add_tsum_nat_add N).symm
    have hβ_split :=
      ((summable_ray_series hβ (fun k ↦ Set.Ioi (c k)) x).sum_add_tsum_nat_add N).symm
    rw [h_eq x, hα_split, hβ_split]
    dsimp only [S_N, R_N]
    rw [Finset.sum_add_distrib]
    ring
  have hR_var_enn : eVariationOn R_N Set.univ ≤
      ENNReal.ofReal (∑' k, (|α (k + N)| + |β (k + N)|)) := by
    let α' : ℕ → ℝ := fun k ↦ α (k + N)
    let β' : ℕ → ℝ := fun k ↦ β (k + N)
    let c' : ℕ → unitInterval := fun k ↦ c (k + N)
    have hα' : Summable (fun k ↦ |α' k|) := (summable_nat_add_iff N).mpr hα
    have hβ' : Summable (fun k ↦ |β' k|) := (summable_nat_add_iff N).mpr hβ
    calc
      eVariationOn R_N Set.univ
        ≤ eVariationOn (fun x ↦ ∑' k, α' k * (Set.Ici (c' k)).indicator 1 x) Set.univ +
            eVariationOn (fun x ↦ ∑' k, β' k * (Set.Ioi (c' k)).indicator 1 x) Set.univ :=
          eVariationOn_add_le _ _ _
      _ ≤ ENNReal.ofReal (∑' k, |α' k|) + ENNReal.ofReal (∑' k, |β' k|) :=
          add_le_add (eVariationOn_tsum_ray_le hα' c' true) (eVariationOn_tsum_ray_le hβ' c' false)
      _ = ENNReal.ofReal ((∑' k, |α' k|) + (∑' k, |β' k|)) :=
          (ENNReal.ofReal_add (tsum_nonneg fun _ ↦ abs_nonneg _)
            (tsum_nonneg fun _ ↦ abs_nonneg _)).symm
      _ = ENNReal.ofReal (∑' k, (|α' k| + |β' k|)) := by rw [← hα'.tsum_add hβ']
  let P : Finset ℝ := {0, 1} ∪ (Finset.range N).image (fun k ↦ (c k : ℝ))
  have hsubP : ∀ z ∈ P, z ∈ unitInterval := by
    intro z hz
    simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hz
    rcases hz with (rfl | rfl) | ⟨k, -, rfl⟩
    · exact unitInterval.zero_mem
    · exact unitInterval.one_mem
    · exact (c k).2
  obtain ⟨m, hm, p, hp0, hp1, hpmono, hprange⟩ :=
    exists_strictMono_partition_of_finset P (by simp [P]) (by simp [P]) hsubP
  have hS_const : ∀ (r : Fin m) {x y : unitInterval},
      (x : ℝ) ∈ Set.Ioo (p r.castSucc) (p r.succ) →
      (y : ℝ) ∈ Set.Ioo (p r.castSucc) (p r.succ) → S_N x = S_N y := by
    intro r x y hx hy
    dsimp only [S_N]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨ik, hik⟩ : (c k : ℝ) ∈ Set.range p :=
      hprange ▸ Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
    rcases lt_or_ge ik r.succ with hik_lt | hik_ge
    · have hik_le : p ik ≤ p r.castSucc := hpmono.monotone (Fin.le_castSucc_iff.mpr hik_lt)
      have hcx : c k < x := Subtype.coe_lt_coe.mp (hik ▸ lt_of_le_of_lt hik_le hx.1)
      have hcy : c k < y := Subtype.coe_lt_coe.mp (hik ▸ lt_of_le_of_lt hik_le hy.1)
      simp [Set.mem_Ici.mpr hcx.le, Set.mem_Ici.mpr hcy.le,
        Set.mem_Ioi.mpr hcx, Set.mem_Ioi.mpr hcy]
    · have hik_ge' : p r.succ ≤ p ik := hpmono.monotone hik_ge
      have hxc : x < c k := Subtype.coe_lt_coe.mp (hik ▸ lt_of_lt_of_le hx.2 hik_ge')
      have hyc : y < c k := Subtype.coe_lt_coe.mp (hik ▸ lt_of_lt_of_le hy.2 hik_ge')
      simp [Set.mem_Ici.not.mpr (not_le.mpr hxc), Set.mem_Ici.not.mpr (not_le.mpr hyc),
        Set.mem_Ioi.not.mpr (not_lt.mpr hxc.le), Set.mem_Ioi.not.mpr (not_lt.mpr hyc.le)]
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let min_gap : ℝ := Finset.univ.inf' hne_univ (fun r ↦ p r.succ - p r.castSucc)
  have hmin_gap_pos : 0 < min_gap :=
    (Finset.lt_inf'_iff hne_univ).mpr fun r _ ↦ sub_pos.mpr (hpmono r.castSucc_lt_succ)
  let δ : ℝ := min (min_gap / 3) (1 / (8 * (m : ℝ)))
  have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_gap : ∀ r : Fin m, 3 * δ ≤ p r.succ - p r.castSucc := fun r ↦ by
    linarith [min_le_left (min_gap / 3) (1 / (8 * (m : ℝ))),
      Finset.inf'_le (fun r : Fin m ↦ p r.succ - p r.castSucc) (Finset.mem_univ r)]
  let u : Fin m → unitInterval := fun r ↦
    ⟨p r.castSucc + δ, by
      constructor <;> linarith [(partition_mem_unitInterval hp0 hp1 hpmono r.castSucc).1,
        (partition_mem_unitInterval hp0 hp1 hpmono r.succ).2, hδ_gap r]⟩
  let v : Fin m → unitInterval := fun r ↦
    ⟨p r.succ - δ, by
      constructor <;> linarith [(partition_mem_unitInterval hp0 hp1 hpmono r.castSucc).1,
        (partition_mem_unitInterval hp0 hp1 hpmono r.succ).2, hδ_gap r]⟩
  have huv : ∀ r : Fin m, u r ≤ v r := fun r ↦ by
    change p r.castSucc + δ ≤ p r.succ - δ; linarith [hδ_gap r]
  have hnext : ∀ (r₁ r₂ : Fin m), r₁ < r₂ → v r₁ ≤ u r₂ := fun r₁ r₂ hr ↦ by
    change p r₁.succ - δ ≤ p r₂.castSucc + δ
    have hle_fin : r₁.succ ≤ r₂.castSucc :=
      Fin.le_iff_val_le_val.mpr (Fin.val_succ r₁ ▸ Fin.val_castSucc r₂ ▸
        Nat.add_one_le_iff.mpr (Fin.lt_def.mp hr))
    linarith [hpmono.monotone hle_fin]
  have hdiff_R : ∀ r : Fin m, (v r : ℝ) - (u r : ℝ) ≤ |R_N (v r) - R_N (u r)| := fun r ↦ by
    have hu_Ioo : (u r : ℝ) ∈ Set.Ioo (p r.castSucc) (p r.succ) :=
      ⟨by change p r.castSucc < p r.castSucc + δ; linarith,
       by change p r.castSucc + δ < p r.succ; linarith [hδ_gap r]⟩
    have hv_Ioo : (v r : ℝ) ∈ Set.Ioo (p r.castSucc) (p r.succ) :=
      ⟨by change p r.castSucc < p r.succ - δ; linarith [hδ_gap r],
       by change p r.succ - δ < p r.succ; linarith⟩
    have hsub_eq : (v r : ℝ) - (u r : ℝ) = R_N (v r) - R_N (u r) := by
      rw [hsplit (v r), hsplit (u r), hS_const r hu_Ioo hv_Ioo]; ring
    exact hsub_eq ▸ le_abs_self _
  have hsum_p : (∑ r : Fin m, (p r.succ - p r.castSucc)) = 1 := by
    have hrec : ∀ (k : ℕ) (hk : k ≤ m),
        (∑ i : Fin k, (p ⟨i.val + 1, by have := i.is_lt; omega⟩ -
          p ⟨i.val, by have := i.is_lt; omega⟩)) = p ⟨k, by omega⟩ - p 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring
    have hm_eq := hrec m le_rfl
    have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [hlast, hp1, hp0, sub_zero] at hm_eq
    exact hm_eq
  have hsum_vu : (∑ r : Fin m, ((v r : ℝ) - (u r : ℝ))) = 1 - 2 * (m : ℝ) * δ := by
    have hcongr : ∀ r : Fin m, (v r : ℝ) - (u r : ℝ) = (p r.succ - p r.castSucc) - 2 * δ :=
      fun r ↦ by change (p r.succ - δ) - (p r.castSucc + δ) = _; ring
    have h1 : (∑ r : Fin m, ((v r : ℝ) - (u r : ℝ))) =
        (∑ r : Fin m, (p r.succ - p r.castSucc)) - ∑ _r : Fin m, (2 * δ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ hcongr r
    rw [h1, hsum_p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h1_sub : (3 / 4 : ℝ) ≤ 1 - 2 * (m : ℝ) * δ := by
    have hmδ : (m : ℝ) * δ ≤ 1 / 8 := calc
      (m : ℝ) * δ ≤ (m : ℝ) * (1 / (8 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hm_pos_real.le
      _ = 1 / 8 := by field_simp
    linarith
  have hedist_real :
      ENNReal.ofReal (1 - 2 * (m : ℝ) * δ) ≤ ∑ r : Fin m, edist (R_N (v r)) (R_N (u r)) := by
    rw [← hsum_vu, ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ sub_nonneg.mpr (huv r))]
    exact Finset.sum_le_sum fun r _ ↦ by
      rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (hdiff_R r)
  have htotal :
      ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (∑' k, (|α (k + N)| + |β (k + N)|)) :=
    (ENNReal.ofReal_le_ofReal h1_sub).trans
      (hedist_real.trans ((sum_edist_le_eVariationOn_univ R_N u v huv hnext).trans hR_var_enn))
  have hreal_le : (3 / 4 : ℝ) ≤ ∑' k, (|α (k + N)| + |β (k + N)|) :=
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ by positivity)).mp htotal
  linarith

/-- The canonical inclusion `Subtype.val : unitInterval → ℝ` (`x ↦ x`) is not piecewise constant. -/
theorem not_isPiecewiseConstant_coe :
    ¬ IsPiecewiseConstant (Subtype.val : unitInterval → ℝ) :=
  fun h ↦ not_isPureJump_coe h.isPureJump

/-- A sequence of functions `h : ℕ → unitInterval → ℝ` is uniformly equicontinuous if all members
share a common global `ε`-`δ` modulus of continuity on `unitInterval`. -/
@[nolint defsWithUnderscore]
def IsUniformlyEquicontinuous (h : ℕ → unitInterval → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (x y : unitInterval), |(y : ℝ) - (x : ℝ)| < δ → |h n y - h n x| < ε

/-- Definitional unfolding of `IsUniformlyEquicontinuous`. -/
theorem isUniformlyEquicontinuous_def (h : ℕ → unitInterval → ℝ) :
    IsUniformlyEquicontinuous h =
      ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (x y : unitInterval),
        |(y : ℝ) - (x : ℝ)| < δ → |h n y - h n x| < ε := by
  rfl

/-- Characterization of `IsUniformlyEquicontinuous`. -/
@[simp, grind =]
theorem isUniformlyEquicontinuous_iff {h : ℕ → unitInterval → ℝ} :
    IsUniformlyEquicontinuous h ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (n : ℕ) (x y : unitInterval),
        |(y : ℝ) - (x : ℝ)| < δ → |h n y - h n x| < ε :=
  Iff.rfl

/-- Each member of a uniformly equicontinuous family on `unitInterval` is continuous. -/
theorem IsUniformlyEquicontinuous.continuous {h : ℕ → unitInterval → ℝ}
    (hh : IsUniformlyEquicontinuous h) (n : ℕ) : Continuous (h n) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hmod⟩ := hh ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hy
  rw [Real.dist_eq]
  exact hmod n x y hy

/-- A family of functions `f : ℕ → unitInterval → ℝ` with decomposition `f_n = j_n + h_n` is
piecewise equicontinuous if each `j_n` is a pure jump function of bounded variation with total
variation tending to `0` as `n → ∞`, and `h` is uniformly equicontinuous. -/
@[nolint defsWithUnderscore]
def IsPiecewiseEquicontinuous (f j h : ℕ → unitInterval → ℝ) : Prop :=
  (∀ n, f n = j n + h n) ∧
    (∀ n, IsPureJump (j n) ∧ BoundedVariationOn (j n) Set.univ) ∧
    Tendsto (fun n ↦ (eVariationOn (j n) Set.univ).toReal) atTop (𝓝 0) ∧
    IsUniformlyEquicontinuous h

/-- Definitional unfolding of `IsPiecewiseEquicontinuous`. -/
theorem isPiecewiseEquicontinuous_def (f j h : ℕ → unitInterval → ℝ) :
    IsPiecewiseEquicontinuous f j h =
      ((∀ n, f n = j n + h n) ∧
        (∀ n, IsPureJump (j n) ∧ BoundedVariationOn (j n) Set.univ) ∧
        Tendsto (fun n ↦ (eVariationOn (j n) Set.univ).toReal) atTop (𝓝 0) ∧
        IsUniformlyEquicontinuous h) := by
  rfl

/-- Characterization of `IsPiecewiseEquicontinuous`. -/
@[simp, grind =]
theorem isPiecewiseEquicontinuous_iff {f j h : ℕ → unitInterval → ℝ} :
    IsPiecewiseEquicontinuous f j h ↔
      (∀ n, f n = j n + h n) ∧
        (∀ n, IsPureJump (j n) ∧ BoundedVariationOn (j n) Set.univ) ∧
        Tendsto (fun n ↦ (eVariationOn (j n) Set.univ).toReal) atTop (𝓝 0) ∧
        IsUniformlyEquicontinuous h :=
  Iff.rfl

/-! ### Arzelà–Ascoli compactness for piecewise equicontinuous families and unbounded
counterexample -/

/-- Every uniformly bounded piecewise equicontinuous sequence on `unitInterval` admits a strictly
increasing subsequence converging uniformly to a continuous function. -/
theorem exists_subseq_tendstoUniformly_of_isPiecewiseEquicontinuous
    {f j h : ℕ → unitInterval → ℝ} (hf : IsPiecewiseEquicontinuous f j h)
    (hbdd : ∃ B : ℝ, ∀ (n : ℕ) (x : unitInterval), |f n x| ≤ B) :
    ∃ (g : C(unitInterval, ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ TendstoUniformly (f ∘ φ) g atTop := by
  rcases hf with ⟨hf_eq, hj_bv, hj_tendsto, hh_equi⟩
  rcases hbdd with ⟨B, hB⟩
  let j' : ℕ → unitInterval → ℝ := fun n x ↦ j n x - j n 0
  let h' : ℕ → unitInterval → ℝ := fun n x ↦ h n x + j n 0
  have hf_eq' : ∀ (n : ℕ) (x : unitInterval), f n x = j' n x + h' n x := fun n x ↦ by
    have hnx := congrFun (hf_eq n) x
    dsimp only [Pi.add_apply, j', h'] at hnx ⊢
    linarith
  have hj'_le : ∀ (n : ℕ) (x : unitInterval),
      |j' n x| ≤ (eVariationOn (j n) Set.univ).toReal := fun n x ↦
    Real.dist_eq (j n x) (j n 0) ▸ (hj_bv n).2.dist_le (mem_univ x) (mem_univ 0)
  have hvar_bdd : ∃ M : ℝ, ∀ n : ℕ, (eVariationOn (j n) Set.univ).toReal ≤ M := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hj_tendsto 1 zero_lt_one
    let S_init : Finset ℝ := (Finset.range N).image (fun n ↦ (eVariationOn (j n) Set.univ).toReal)
    let M : ℝ := max 1 (if hne : S_init.Nonempty then S_init.max' hne else 0)
    refine ⟨M, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
      exact h1.le.trans (le_max_left _ _)
    · push Not at hn
      have hmem : (eVariationOn (j n) Set.univ).toReal ∈ S_init :=
        Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩
      have hne : S_init.Nonempty := ⟨_, hmem⟩
      calc
        (eVariationOn (j n) Set.univ).toReal ≤ S_init.max' hne := Finset.le_max' S_init _ hmem
        _ ≤ if hne' : S_init.Nonempty then S_init.max' hne' else 0 := by simp [hne]
        _ ≤ M := le_max_right _ _
  obtain ⟨M, hM⟩ := hvar_bdd
  let K : ℝ := B + M
  have hh'_bdd : ∀ (n : ℕ) (x : unitInterval), |h' n x| ≤ K := fun n x ↦ by
    rw [show h' n x = f n x - j' n x by linarith [hf_eq' n x]]
    exact (abs_sub _ _).trans ((add_le_add (hB n x) (hj'_le n x)).trans (add_le_add le_rfl (hM n)))
  have hh'_equi : IsUniformlyEquicontinuous h' := fun ε hε ↦ by
    obtain ⟨δ, hδ, hmod⟩ := hh_equi ε hε
    exact ⟨δ, hδ, fun n x y hxy ↦ by
      rw [show h' n y - h' n x = h n y - h n x by dsimp [h']; ring]
      exact hmod n x y hxy⟩
  let H : ℕ → BoundedContinuousFunction unitInterval ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨h' n, hh'_equi.continuous n⟩
  let A : Set (BoundedContinuousFunction unitInterval ℝ) := Set.range H
  have hin_s : ∀ (F : BoundedContinuousFunction unitInterval ℝ) (x : unitInterval),
      F ∈ A → F x ∈ Set.Icc (-K) K := by
    rintro _ x ⟨n, rfl⟩
    exact abs_le.mp (hh'_bdd n x)
  have hA_equi : Equicontinuous (fun F : A ↦ (F.1 : unitInterval → ℝ)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := hh'_equi ε hε
    refine ⟨δ, hδ, fun y hy ⟨_, n, rfl⟩ ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hy
    change dist (h' n x₀) (h' n y) < ε
    rw [dist_comm, Real.dist_eq]
    exact hmod n x₀ y hy
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-K) K) isCompact_Icc A hin_s hA_equi
  have hmem_cl : ∀ n : ℕ, H n ∈ closure A := fun n ↦ subset_closure (mem_range_self n)
  obtain ⟨g_bcf, -, φ, hφ_mono, hφ_tendsto⟩ := hcomp.tendsto_subseq hmem_cl
  have hh'_sub : TendstoUniformly (h' ∘ φ) g_bcf atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_tendsto
  have hj'_sub : TendstoUniformly (j' ∘ φ) 0 atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hj_sub_tend := hj_tendsto.comp hφ_mono.tendsto_atTop
    filter_upwards [(tendsto_order.mp hj_sub_tend).2 ε hε] with k hk x
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
    exact (hj'_le (φ k) x).trans_lt hk
  refine ⟨g_bcf.toContinuousMap, φ, hφ_mono, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hj'_sub (ε / 2) hε2,
    Metric.tendstoUniformly_iff.mp hh'_sub (ε / 2) hε2] with k hjk hhk x
  have h1 := hjk x
  have h2 := hhk x
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at h1
  rw [Real.dist_eq] at h2 ⊢
  change |g_bcf x - f (φ k) x| < ε
  rw [hf_eq' (φ k) x]
  have htri : |g_bcf x - (j' (φ k) x + h' (φ k) x)| ≤
      |j' (φ k) x| + |g_bcf x - h' (φ k) x| := by
    rw [show g_bcf x - (j' (φ k) x + h' (φ k) x) =
        -(j' (φ k) x) + (g_bcf x - h' (φ k) x) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  change |j' (φ k) x| < ε / 2 at h1
  change |g_bcf x - h' (φ k) x| < ε / 2 at h2
  linarith

private noncomputable def halfPoint : unitInterval := ⟨1 / 2, by norm_num⟩

/-- Explicit pure-jump sequence for the unbounded counterexample: a jump of amplitude `(n + 1)⁻¹`
at `1 / 2 ∈ unitInterval`. -/
@[nolint defsWithUnderscore]
noncomputable def unboundedJumpSeq (n : ℕ) (x : unitInterval) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * (Set.Ici halfPoint).indicator 1 x

/-- Explicit uniformly equicontinuous sequence of constant functions `x ↦ (n : ℝ)` for the
unbounded counterexample. -/
@[nolint defsWithUnderscore]
def unboundedContSeq (n : ℕ) (_ : unitInterval) : ℝ :=
  (n : ℝ)

/-- Explicit unbounded piecewise equicontinuous sequence `f_n = j_n + h_n` with genuine jump
discontinuities at `1 / 2` and vanishing jump variation. -/
@[nolint defsWithUnderscore]
noncomputable def unboundedPiecewiseSeq : ℕ → unitInterval → ℝ :=
  unboundedJumpSeq + unboundedContSeq

/-- Counterexample showing that uniform boundedness cannot be omitted when extracting a uniformly
convergent subsequence from a piecewise equicontinuous family: `unboundedPiecewiseSeq` is
piecewise equicontinuous, has a genuine jump discontinuity at `1 / 2` for every `n`, and has no
subsequence converging pointwise at `0` (hence no uniformly convergent subsequence). -/
theorem arzela_unbounded_counterexample :
    let c_half : unitInterval := ⟨1 / 2, by norm_num⟩
    IsPiecewiseEquicontinuous unboundedPiecewiseSeq unboundedJumpSeq unboundedContSeq ∧
      (∀ n : ℕ,
        Tendsto (unboundedJumpSeq n) (𝓝[<] c_half) (𝓝 0) ∧
          Tendsto (unboundedJumpSeq n) (𝓝[>] c_half) (𝓝 (((n : ℝ) + 1)⁻¹)) ∧
          ((n : ℝ) + 1)⁻¹ ≠ 0) ∧
      (¬ ∃ (y : ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (fun k ↦ unboundedPiecewiseSeq (φ k) 0) atTop (𝓝 y)) ∧
      (¬ ∃ (g : C(unitInterval, ℝ)) (φ : ℕ → ℕ),
        StrictMono φ ∧ TendstoUniformly (unboundedPiecewiseSeq ∘ φ) g atTop) := by
  have hj_pc : ∀ n : ℕ, IsPiecewiseConstant (unboundedJumpSeq n) :=
    fun n ↦ isPiecewiseConstant_ray_indicator halfPoint true (((n : ℝ) + 1)⁻¹)
  have hpeq :
      IsPiecewiseEquicontinuous unboundedPiecewiseSeq unboundedJumpSeq unboundedContSeq := by
    refine ⟨fun _ ↦ rfl,
      fun n ↦ ⟨(hj_pc n).isPureJump, (hj_pc n).boundedVariationOn_univ⟩, ?_, ?_⟩
    · have hvar_le : ∀ n : ℕ,
          (eVariationOn (unboundedJumpSeq n) Set.univ).toReal ≤ ((n : ℝ) + 1)⁻¹ := fun n ↦ by
        have hev := eVariationOn_ray_indicator_le halfPoint true (((n : ℝ) + 1)⁻¹)
        have hpos : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hev
        rwa [abs_of_nonneg hpos, ENNReal.toReal_ofReal hpos] at h1
      have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hvar_le htend_inv
    · exact fun ε hε ↦ ⟨1, zero_lt_one, fun n _ _ _ ↦ by simpa [unboundedContSeq] using hε⟩
  have hjump : ∀ n : ℕ,
      Tendsto (unboundedJumpSeq n) (𝓝[<] halfPoint) (𝓝 0) ∧
        Tendsto (unboundedJumpSeq n) (𝓝[>] halfPoint) (𝓝 (((n : ℝ) + 1)⁻¹)) ∧
        ((n : ℝ) + 1)⁻¹ ≠ 0 := fun n ↦ by
    refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_,
      inv_ne_zero (by positivity)⟩
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < halfPoint)
      have hnot : x ∉ Set.Ici halfPoint := not_le.mpr hx
      rw [unboundedJumpSeq, indicator_of_notMem hnot, mul_zero]
    · filter_upwards [self_mem_nhdsWithin] with x (hx : halfPoint < x)
      have hmem : x ∈ Set.Ici halfPoint := le_of_lt hx
      rw [unboundedJumpSeq, indicator_of_mem hmem, Pi.one_apply, mul_one]
  have hno_pt : ¬ ∃ (y : ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ unboundedPiecewiseSeq (φ k) 0) atTop (𝓝 y) := by
    rintro ⟨y, φ, hφ_mono, htend⟩
    have h0_not : (0 : unitInterval) ∉ Set.Ici halfPoint := by
      change ¬ ((1 / 2 : ℝ) ≤ (0 : ℝ))
      norm_num
    have heval : (fun k ↦ unboundedPiecewiseSeq (φ k) 0) = fun k ↦ (φ k : ℝ) := by
      ext k
      dsimp only [unboundedPiecewiseSeq, Pi.add_apply, unboundedJumpSeq, unboundedContSeq]
      rw [indicator_of_notMem h0_not, mul_zero, zero_add]
    rw [heval] at htend
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) y htend
  refine ⟨hpeq, hjump, hno_pt, ?_⟩
  rintro ⟨g, φ, hφ_mono, hunif⟩
  exact hno_pt ⟨g 0, φ, hφ_mono, hunif.tendsto_at 0⟩

end Papers.arxiv_2610_36292
