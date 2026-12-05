module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Non-Archimedean
   Massera-Schaffer-Maligranda-Pecaric-Rajic Inequality", arXiv:2606.01740,
   https://arxiv.org/abs/2606.01740v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Ultra.Pi

import Mathlib.Algebra.BigOperators.Fin

/-!
# Non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić Inequality

This module formalizes the non-Archimedean Clarkson angle and upper bounds for finite sums of
norm-normalized vectors in non-Archimedean linear spaces over ultrametric valued fields under
standard Lean axioms.

Given a non-Archimedean valued field `K` (`[NormedField K] [IsUltrametricDist K]`) and a
non-Archimedean linear space `X` over `K` (`[NormedAddCommGroup X] [IsUltrametricDist X]
[NormedSpace K X]`), the paper studies vectors `x ∈ X \ {0}` whose real norm `‖x‖ : ℝ` belongs to
`K`. Note that any normed field `K` acting on an ultrametric normed space `X` containing a nonzero
vector automatically satisfies `IsUltrametricDist K` (`isUltrametricDist_of_normedSpace_ne_zero`),
so the inequalities below require `[IsUltrametricDist X]` alone without an extra `[IsUltrametricDist
K]` hypothesis. In type theory, set-theoretic membership `‖x‖ ∈ K ∩ ℝ` is represented canonically
via a common subfield `F` equipped with `[Field F] [Algebra F ℝ] [Algebra F K]`: whenever
`‖x‖ ∈ Set.range (algebraMap F ℝ)`, injectivity of `algebraMap F ℝ` determines a unique preimage in
`F`, which `normScalar F x` maps into `K` independently of the choice of subfield `F`. This
uniformly covers subfields of `ℝ` (`F = K` under `[Algebra K ℝ]`), `p`-adic fields (`F = ℚ` on
`ℚ_[p]`, where every norm lies in `ℚ`), and extensions of `ℝ` (`F = ℝ` under `[Algebra ℝ K]`).

We also establish general arbitrary-scalar ultrametric inequalities valid over any normed field
(including positive characteristic), sharpness of the bounds on equinorm families, the deduction of
the two-vector inequality from the `n`-vector inequality at `n = 2` via `![x, -y]`, and
unconditional specializations to finite-dimensional `p`-adic sup-normed spaces `ι → ℚ_[p]`.

## Main declarations

* `Papers.arxiv_2606_01740.isUltrametricDist_of_normedSpace_ne_zero`: automatic ultrametricity of
  a normed field acting on a nontrivial ultrametric normed space.
* `Papers.arxiv_2606_01740.norm_inv_smul_sub_le_left`,
  `Papers.arxiv_2606_01740.norm_inv_smul_sub_le_right`,
  `Papers.arxiv_2606_01740.norm_inv_smul_sub_le_min`: two-vector ultrametric bounds for
  `‖a⁻¹ • x - b⁻¹ • y‖` with arbitrary nonzero scalars `a, b : K`.
* `Papers.arxiv_2606_01740.norm_sum_inv_smul_le_of_mem`,
  `Papers.arxiv_2606_01740.norm_sum_inv_smul_le_inf`: finite-sum ultrametric bounds for
  `‖∑ j ∈ s, (a j)⁻¹ • x j‖` with arbitrary nonzero scalars `a j : K`.
* `Papers.arxiv_2606_01740.normScalar`: canonical transport of `‖x‖ : ℝ` into `K` along a common
  subfield `F`, with uniqueness and tower-invariance (`normScalar_tower`).
* `Papers.arxiv_2606_01740.nonarchClarksonAngle`: the non-Archimedean Clarkson angle
  `‖(normScalar F x)⁻¹ • x - (normScalar F y)⁻¹ • y‖` and its ultrametric properties.
* `Papers.arxiv_2606_01740.nonarchClarksonAngle_le_left`,
  `Papers.arxiv_2606_01740.nonarchClarksonAngle_le_right`,
  `Papers.arxiv_2606_01740.nonarch_massera_schaffer`,
  `Papers.arxiv_2606_01740.nonarch_massera_schaffer_subfield`: the non-Archimedean
  Massera–Schäffer inequality and its one-sided components.
* `Papers.arxiv_2606_01740.nonarch_pecaric_rajic_finset`,
  `Papers.arxiv_2606_01740.nonarch_massera_schaffer_maligranda_pecaric_rajic`,
  `Papers.arxiv_2606_01740.nonarch_massera_schaffer_maligranda_pecaric_rajic_Icc`,
  `Papers.arxiv_2606_01740.nonarch_massera_schaffer_maligranda_pecaric_rajic_subfield`: the
  non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality on general nonempty finite
  sets, `Fin n`, and `Finset.Icc 1 n`.
* `Papers.arxiv_2606_01740.nonarch_massera_schaffer_of_pecaric_rajic`: recovery of the
  two-vector inequality from the `n`-vector inequality at `n = 2` applied to `![x, -y]`.
* `Papers.arxiv_2606_01740.nonarch_massera_schaffer_eq_of_norm_eq`,
  `Papers.arxiv_2606_01740.nonarch_massera_schaffer_padic_pi`,
  `Papers.arxiv_2606_01740.nonarch_pecaric_rajic_padic_pi`: equinorm equality attainment and
  unconditional `p`-adic Banach space specializations on `ι → ℚ_[p]`.

## Source correspondence

Formalizes Section 2 of K. Mahesh Krishna, *Non-Archimedean
Massera-Schaffer-Maligranda-Pecaric-Rajic Inequality*, `arXiv:2606.01740v1`
(`MASSERA-SCHAFFER-MALIGRANDA.tex`, lines 131–212):

* Non-Archimedean valued field and linear space axioms (lines 133–145):
  `isUltrametricDist_of_normedSpace_ne_zero`.
* Non-Archimedean Clarkson angle definition (lines 145–148): `nonarchClarksonAngle`.
* Equation `\label{1}` (line 173): `norm_inv_smul_sub_le_left` and `nonarchClarksonAngle_le_left`.
* Equation `\label{2}` (line 177): `norm_inv_smul_sub_le_right` and `nonarchClarksonAngle_le_right`.
* Non-Archimedean Massera–Schäffer inequality (Theorem 2.1, lines 150–183):
  `norm_inv_smul_sub_le_min`, `nonarch_massera_schaffer`, and `nonarch_massera_schaffer_subfield`.
* Non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality (Theorem 2.2, lines
  185–212): `norm_sum_inv_smul_le_of_mem`, `norm_sum_inv_smul_le_inf`,
  `nonarch_pecaric_rajic_finset`, `nonarch_massera_schaffer_maligranda_pecaric_rajic`,
  `nonarch_massera_schaffer_maligranda_pecaric_rajic_Icc`, and
  `nonarch_massera_schaffer_maligranda_pecaric_rajic_subfield`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_01740

/-! ### General arbitrary-scalar ultrametric inequalities -/

section ArbitraryScalars

/-- Any normed field `K` acting on a nontrivial ultrametric normed space `X` (witnessed by a
nonzero vector `x : X`) automatically satisfies the ultrametric triangle inequality
`IsUltrametricDist K`. -/
theorem isUltrametricDist_of_normedSpace_ne_zero {K : Type*} [NormedField K]
    {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    {x : X} (hx : x ≠ 0) : IsUltrametricDist K := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b ↦ ?_
  refine le_of_mul_le_mul_right ?_ hx_pos
  calc
    ‖a + b‖ * ‖x‖ = ‖(a + b) • x‖ := (norm_smul (a + b) x).symm
    _ = ‖a • x + b • x‖ := by rw [add_smul]
    _ ≤ max ‖a • x‖ ‖b • x‖ := IsUltrametricDist.norm_add_le_max _ _
    _ = max (‖a‖ * ‖x‖) (‖b‖ * ‖x‖) := by rw [norm_smul, norm_smul]
    _ = max ‖a‖ ‖b‖ * ‖x‖ := (max_mul_of_nonneg ‖a‖ ‖b‖ hx_pos.le).symm

private lemma norm_sub_le_max_norm {G : Type*} [SeminormedAddGroup G] [IsUltrametricDist G]
    (u v : G) : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max u (-v)

private lemma inv_sub_inv_eq_inv_mul_one_sub_div {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) : a⁻¹ - b⁻¹ = a⁻¹ * (1 - a / b) := by
  rw [one_sub_div hb, inv_sub_inv ha hb, inv_mul_eq_div, div_div, mul_comm b a]

private lemma norm_inv_sub_inv_smul {K : Type*} [NormedField K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (y : X) :
    ‖(a⁻¹ - b⁻¹) • y‖ = (1 / ‖a‖) * (‖1 - a / b‖ * ‖y‖) := by
  rw [inv_sub_inv_eq_inv_mul_one_sub_div ha hb, norm_smul, norm_mul, norm_inv, one_div, mul_assoc]

variable {K : Type*} [NormedField K]
variable {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]

/-- Left-asymmetric ultrametric upper bound for `‖a⁻¹ • x - b⁻¹ • y‖` in a seminormed ultrametric
module over a normed field, valid for arbitrary nonzero scalars `a, b : K`. -/
theorem norm_inv_smul_sub_le_left {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (x y : X) :
    ‖a⁻¹ • x - b⁻¹ • y‖ ≤ (1 / ‖a‖) * max ‖x - y‖ (‖1 - a / b‖ * ‖y‖) := by
  calc
    ‖a⁻¹ • x - b⁻¹ • y‖ = ‖a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y‖ := by
      rw [smul_sub, sub_smul, sub_add_sub_cancel]
    _ ≤ max ‖a⁻¹ • (x - y)‖ ‖(a⁻¹ - b⁻¹) • y‖ :=
      IsUltrametricDist.norm_add_le_max _ _
    _ = max ((1 / ‖a‖) * ‖x - y‖) ((1 / ‖a‖) * (‖1 - a / b‖ * ‖y‖)) := by
      rw [norm_smul, norm_inv, ← one_div, norm_inv_sub_inv_smul ha hb y]
    _ = (1 / ‖a‖) * max ‖x - y‖ (‖1 - a / b‖ * ‖y‖) := by
      rw [← mul_max_of_nonneg _ _ (by positivity)]

/-- Right-asymmetric ultrametric upper bound for `‖a⁻¹ • x - b⁻¹ • y‖` in a seminormed ultrametric
module over a normed field, valid for arbitrary nonzero scalars `a, b : K`. -/
theorem norm_inv_smul_sub_le_right {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (x y : X) :
    ‖a⁻¹ • x - b⁻¹ • y‖ ≤ (1 / ‖b‖) * max ‖x - y‖ (‖1 - b / a‖ * ‖x‖) := by
  calc
    ‖a⁻¹ • x - b⁻¹ • y‖ = ‖b⁻¹ • y - a⁻¹ • x‖ := norm_sub_rev _ _
    _ ≤ (1 / ‖b‖) * max ‖y - x‖ (‖1 - b / a‖ * ‖x‖) := norm_inv_smul_sub_le_left hb ha y x
    _ = (1 / ‖b‖) * max ‖x - y‖ (‖1 - b / a‖ * ‖x‖) := by rw [norm_sub_rev y x]

/-- Symmetric ultrametric upper bound for `‖a⁻¹ • x - b⁻¹ • y‖` taking the minimum of the two
asymmetric bounds for nonzero scalars `a, b : K`. -/
theorem norm_inv_smul_sub_le_min {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (x y : X) :
    ‖a⁻¹ • x - b⁻¹ • y‖ ≤
      min ((1 / ‖a‖) * max ‖x - y‖ (‖1 - a / b‖ * ‖y‖))
        ((1 / ‖b‖) * max ‖x - y‖ (‖1 - b / a‖ * ‖x‖)) :=
  le_min (norm_inv_smul_sub_le_left ha hb x y) (norm_inv_smul_sub_le_right ha hb x y)

/-- Fixed-pivot ultrametric upper bound for a finite sum `‖∑ j ∈ s, (a j)⁻¹ • x j‖` with respect to
a chosen element `k ∈ s`, where `a j ≠ 0` for all `j ∈ s`. -/
theorem norm_sum_inv_smul_le_of_mem {ι : Type*} {s : Finset ι} {a : ι → K}
    (ha : ∀ j ∈ s, a j ≠ 0) (x : ι → X) {k : ι} (hk : k ∈ s) :
    ‖∑ j ∈ s, (a j)⁻¹ • x j‖ ≤
      (1 / ‖a k‖) * max ‖∑ j ∈ s, x j‖ (s.sup' ⟨k, hk⟩ fun j ↦ ‖1 - a k / a j‖ * ‖x j‖) := by
  have hak : a k ≠ 0 := ha k hk
  have hdecomp :
      ∑ j ∈ s, (a j)⁻¹ • x j =
        ∑ j ∈ s, (a k)⁻¹ • x j - ∑ j ∈ s, ((a k)⁻¹ - (a j)⁻¹) • x j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul, sub_sub_cancel]
  have hfirst : ‖∑ j ∈ s, (a k)⁻¹ • x j‖ = (1 / ‖a k‖) * ‖∑ j ∈ s, x j‖ := by
    rw [← Finset.smul_sum, norm_smul, norm_inv, one_div]
  have hsecond :
      ‖∑ j ∈ s, ((a k)⁻¹ - (a j)⁻¹) • x j‖ ≤
        (1 / ‖a k‖) * s.sup' ⟨k, hk⟩ (fun j ↦ ‖1 - a k / a j‖ * ‖x j‖) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨k, hk⟩ fun j hj ↦ ?_
    rw [norm_inv_sub_inv_smul hak (ha j hj) (x j)]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun i ↦ ‖1 - a k / a i‖ * ‖x i‖) hj) (by positivity)
  calc
    ‖∑ j ∈ s, (a j)⁻¹ • x j‖ =
        ‖∑ j ∈ s, (a k)⁻¹ • x j - ∑ j ∈ s, ((a k)⁻¹ - (a j)⁻¹) • x j‖ := by
      rw [hdecomp]
    _ ≤ max ‖∑ j ∈ s, (a k)⁻¹ • x j‖ ‖∑ j ∈ s, ((a k)⁻¹ - (a j)⁻¹) • x j‖ :=
      norm_sub_le_max_norm _ _
    _ ≤ max ((1 / ‖a k‖) * ‖∑ j ∈ s, x j‖)
          ((1 / ‖a k‖) * s.sup' ⟨k, hk⟩ (fun j ↦ ‖1 - a k / a j‖ * ‖x j‖)) := by
      rw [hfirst]
      exact max_le_max le_rfl hsecond
    _ = (1 / ‖a k‖) * max ‖∑ j ∈ s, x j‖ (s.sup' ⟨k, hk⟩ fun j ↦ ‖1 - a k / a j‖ * ‖x j‖) := by
      rw [← mul_max_of_nonneg _ _ (by positivity)]

/-- Ultrametric upper bound for a nonempty finite sum `‖∑ j ∈ s, (a j)⁻¹ • x j‖` minimizing over
all pivot indices `k ∈ s`, valid for arbitrary nonzero scalars `a j : K`. -/
theorem norm_sum_inv_smul_le_inf {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → K} (ha : ∀ j ∈ s, a j ≠ 0) (x : ι → X) :
    ‖∑ j ∈ s, (a j)⁻¹ • x j‖ ≤
      s.inf' hs fun k ↦
        (1 / ‖a k‖) * max ‖∑ j ∈ s, x j‖ (s.sup' hs fun j ↦ ‖1 - a k / a j‖ * ‖x j‖) :=
  (Finset.le_inf'_iff hs _).mpr fun _ hk ↦ norm_sum_inv_smul_le_of_mem ha x hk

end ArbitraryScalars

/-! ### Canonical subfield scalar-norm transport `normScalar` -/

section NormScalar

/-- Transports the real norm `‖x‖ : ℝ` of `x : X` into a semiring `K` along a common subfield `F`
equipped with `[Field F] [Algebra F ℝ] [Algebra F K]`. When `‖x‖` lies in
`Set.range (algebraMap F ℝ)`, injectivity of `algebraMap F ℝ` uniquely determines its preimage in
`F`, which is mapped into `K` via `algebraMap F K`; outside that range, `normScalar` returns `0`. -/
noncomputable def normScalar (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Algebra F K]
    {X : Type*} [Norm X] (x : X) : K := by
  classical
  exact if h : ‖x‖ ∈ Set.range (algebraMap F ℝ) then algebraMap F K h.choose else 0

/-- Unfolding characterization of `normScalar` in terms of `Set.range (algebraMap F ℝ)`. -/
theorem normScalar_def (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Algebra F K]
    {X : Type*} [Norm X] (x : X)
    [Decidable (‖x‖ ∈ Set.range (algebraMap F ℝ))] :
    normScalar F (K := K) x =
      if h : ‖x‖ ∈ Set.range (algebraMap F ℝ) then algebraMap F K h.choose else 0 := by
  unfold normScalar
  exact dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Every real norm `‖x‖` belonging to `Set.range (algebraMap F ℝ)` has a unique preimage in `F`. -/
theorem existsUnique_algebraMap_eq_norm (F : Type*) [Field F] [Algebra F ℝ]
    {X : Type*} [Norm X] {x : X} (hx : ‖x‖ ∈ Set.range (algebraMap F ℝ)) :
    ∃! c : F, algebraMap F ℝ c = ‖x‖ := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, hc, fun d hd ↦ (algebraMap F ℝ).injective (hd.trans hc.symm)⟩

/-- Whenever `c : F` satisfies `algebraMap F ℝ c = ‖x‖`, `normScalar F x` equals
`algebraMap F K c`. -/
theorem normScalar_eq_of_algebraMap {F : Type*} [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Algebra F K]
    {X : Type*} [Norm X] {x : X} {c : F} (hc : algebraMap F ℝ c = ‖x‖) :
    normScalar F (K := K) x = algebraMap F K c := by
  classical
  rw [normScalar_def]
  split_ifs with hx
  · congr 1
    exact (algebraMap F ℝ).injective (hx.choose_spec.trans hc.symm)
  · exact False.elim (hx ⟨c, hc⟩)

/-- When `‖x‖` does not lie in `Set.range (algebraMap F ℝ)`, `normScalar F x` evaluates to `0`. -/
theorem normScalar_of_notMem_range {F : Type*} [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Algebra F K]
    {X : Type*} [Norm X] {x : X} (hx : ‖x‖ ∉ Set.range (algebraMap F ℝ)) :
    normScalar F (K := K) x = 0 := by
  classical
  rw [normScalar_def]
  split_ifs
  rfl

/-- Vectors (possibly in distinct normed types) having equal real norms have equal `normScalar`
images in `K`. -/
theorem normScalar_congr_norm {F : Type*} [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Algebra F K]
    {X Y : Type*} [Norm X] [Norm Y] {x : X} {y : Y} (hxy : ‖x‖ = ‖y‖) :
    normScalar F (K := K) x = normScalar F (K := K) y := by
  by_cases hx : ‖x‖ ∈ Set.range (algebraMap F ℝ)
  · obtain ⟨c, hc⟩ := hx
    have hy : algebraMap F ℝ c = ‖y‖ := hc.trans hxy
    rw [normScalar_eq_of_algebraMap hc, normScalar_eq_of_algebraMap hy]
  · have hy : ‖y‖ ∉ Set.range (algebraMap F ℝ) := fun hyMem ↦ hx (hxy ▸ hyMem)
    rw [normScalar_of_notMem_range hx, normScalar_of_notMem_range hy]

/-- When `K` is itself a subfield of `ℝ` via `[Algebra K ℝ]` and `‖x‖ ∈ Set.range (algebraMap K ℝ)`,
mapping `normScalar K x` back into `ℝ` recovers `‖x‖`. -/
theorem algebraMap_normScalar_subfield {K : Type*} [Field K] [Algebra K ℝ]
    {X : Type*} [Norm X] {x : X} (hx : ‖x‖ ∈ Set.range (algebraMap K ℝ)) :
    algebraMap K ℝ (normScalar K (K := K) x) = ‖x‖ := by
  obtain ⟨c, hc⟩ := hx
  rw [normScalar_eq_of_algebraMap hc, Algebra.algebraMap_self, RingHom.id_apply, hc]

@[simp, grind =]
theorem normScalar_zero (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] :
    normScalar F (K := K) (0 : X) = 0 := by
  have h0 : algebraMap F ℝ 0 = ‖(0 : X)‖ := by simp
  rw [normScalar_eq_of_algebraMap h0, map_zero]

@[simp, grind =]
theorem normScalar_neg (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] (x : X) :
    normScalar F (K := K) (-x) = normScalar F (K := K) x :=
  normScalar_congr_norm (norm_neg x)

/-- For `‖x‖ ∈ Set.range (algebraMap F ℝ)` in a normed additive group `X` and a nontrivial
`F`-algebra `K`, `normScalar F x` vanishes if and only if `x = 0`. -/
theorem normScalar_eq_zero_iff {F : Type*} [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Nontrivial K] [Algebra F K]
    {X : Type*} [NormedAddCommGroup X] {x : X}
    (hx : ‖x‖ ∈ Set.range (algebraMap F ℝ)) :
    normScalar F (K := K) x = 0 ↔ x = 0 := by
  obtain ⟨c, hc⟩ := hx
  rw [normScalar_eq_of_algebraMap hc, map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective,
    ← map_eq_zero_iff (algebraMap F ℝ) (algebraMap F ℝ).injective, hc, norm_eq_zero]

/-- For a nonzero vector `x` with `‖x‖ ∈ Set.range (algebraMap F ℝ)` and a nontrivial `F`-algebra
`K`, `normScalar F x` is nonzero. -/
theorem normScalar_ne_zero {F : Type*} [Field F] [Algebra F ℝ]
    {K : Type*} [Semiring K] [Nontrivial K] [Algebra F K]
    {X : Type*} [NormedAddCommGroup X] {x : X}
    (hx : x ≠ 0) (hxK : ‖x‖ ∈ Set.range (algebraMap F ℝ)) :
    normScalar F (K := K) x ≠ 0 :=
  mt (normScalar_eq_zero_iff hxK).mp hx

/-- For a nonzero vector `x` with `‖x‖ ∈ Set.range (algebraMap F ℝ)` and a normed field `K`, the
valuation `‖normScalar F x‖` in `K` is strictly positive. -/
theorem norm_normScalar_pos {F : Type*} [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [NormedAddCommGroup X] {x : X}
    (hx : x ≠ 0) (hxK : ‖x‖ ∈ Set.range (algebraMap F ℝ)) :
    0 < ‖normScalar F (K := K) x‖ :=
  norm_pos_iff.mpr (normScalar_ne_zero hx hxK)

/-- Compatibility of `normScalar` with division along explicit preimages in `F`. -/
theorem normScalar_div_eq_of_algebraMap {F : Type*} [Field F] [Algebra F ℝ]
    {K : Type*} [DivisionRing K] [Algebra F K]
    {X : Type*} [Norm X] {x y : X} {cx cy : F}
    (hcx : algebraMap F ℝ cx = ‖x‖) (hcy : algebraMap F ℝ cy = ‖y‖) :
    normScalar F (K := K) x / normScalar F (K := K) y = algebraMap F K (cx / cy) := by
  rw [normScalar_eq_of_algebraMap hcx, normScalar_eq_of_algebraMap hcy, map_div₀]

/-- Subfield-choice invariance of `normScalar`: whenever `F₁ → F₂` is a compatible tower of
common subfields of `ℝ` and `K` and `‖x‖ ∈ Set.range (algebraMap F₁ ℝ)`, computing `normScalar`
through `F₂` agrees with computing `normScalar` through `F₁`. -/
theorem normScalar_tower {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra F₁ F₂]
    [Algebra F₁ ℝ] [Algebra F₂ ℝ] [IsScalarTower F₁ F₂ ℝ]
    {K : Type*} [Semiring K] [Algebra F₁ K] [Algebra F₂ K] [IsScalarTower F₁ F₂ K]
    {X : Type*} [Norm X] {x : X} (hx : ‖x‖ ∈ Set.range (algebraMap F₁ ℝ)) :
    normScalar F₂ (K := K) x = normScalar F₁ (K := K) x := by
  obtain ⟨c, hc⟩ := hx
  have hc₂ : algebraMap F₂ ℝ (algebraMap F₁ F₂ c) = ‖x‖ := by
    rw [← IsScalarTower.algebraMap_apply F₁ F₂ ℝ, hc]
  rw [normScalar_eq_of_algebraMap hc, normScalar_eq_of_algebraMap hc₂,
    ← IsScalarTower.algebraMap_apply F₁ F₂ K]

@[simp, grind =]
theorem normScalar_real {X : Type*} [Norm X] (x : X) :
    normScalar ℝ (K := ℝ) x = ‖x‖ :=
  normScalar_eq_of_algebraMap (c := ‖x‖) rfl

/-- Over any characteristic-zero division ring `K`, a vector whose real norm equals a rational
number `q : ℚ` has `normScalar ℚ x = (q : K)`. -/
theorem normScalar_rat_eq_ratCast {K : Type*} [DivisionRing K] [CharZero K]
    {X : Type*} [Norm X] {x : X} {q : ℚ} (hq : (q : ℝ) = ‖x‖) :
    normScalar ℚ (K := K) x = (q : K) := by
  have hq' : algebraMap ℚ ℝ q = ‖x‖ := by simpa using hq
  simpa using normScalar_eq_of_algebraMap (K := K) hq'

end NormScalar

/-! ### Non-Archimedean Clarkson angle -/

section ClarksonAngle

/-- The non-Archimedean Clarkson angle `‖(normScalar F x)⁻¹ • x - (normScalar F y)⁻¹ • y‖` between
two vectors `x, y : X` in a normed space `X` over a normed field `K`, transporting real norms into
`K` along the common subfield `F`. -/
noncomputable def nonarchClarksonAngle (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) : ℝ :=
  ‖(normScalar F (K := K) x)⁻¹ • x - (normScalar F (K := K) y)⁻¹ • y‖

/-- Definitional unfolding formula for `nonarchClarksonAngle`. -/
theorem nonarchClarksonAngle_def (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    nonarchClarksonAngle F (K := K) x y =
      ‖(normScalar F (K := K) x)⁻¹ • x - (normScalar F (K := K) y)⁻¹ • y‖ := by
  unfold nonarchClarksonAngle
  rfl

@[simp, grind =]
theorem nonarchClarksonAngle_self (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] (x : X) :
    nonarchClarksonAngle F (K := K) x x = 0 := by
  simp [nonarchClarksonAngle_def]

/-- Symmetry of the non-Archimedean Clarkson angle. -/
theorem nonarchClarksonAngle_comm (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    nonarchClarksonAngle F (K := K) x y = nonarchClarksonAngle F (K := K) y x := by
  rw [nonarchClarksonAngle_def, nonarchClarksonAngle_def, norm_sub_rev]

/-- Nonnegativity of the non-Archimedean Clarkson angle. -/
theorem nonarchClarksonAngle_nonneg (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    0 ≤ nonarchClarksonAngle F (K := K) x y :=
  norm_nonneg _

/-- Triangle inequality for the non-Archimedean Clarkson angle in any seminormed space over `K`. -/
theorem nonarchClarksonAngle_triangle (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] (x y z : X) :
    nonarchClarksonAngle F (K := K) x z ≤
      nonarchClarksonAngle F (K := K) x y + nonarchClarksonAngle F (K := K) y z := by
  rw [nonarchClarksonAngle_def, nonarchClarksonAngle_def, nonarchClarksonAngle_def,
    ← sub_add_sub_cancel ((normScalar F (K := K) x)⁻¹ • x)
      ((normScalar F (K := K) y)⁻¹ • y) ((normScalar F (K := K) z)⁻¹ • z)]
  exact norm_add_le _ _

/-- Strong (ultrametric) triangle inequality for `nonarchClarksonAngle` when `X` has an ultrametric
norm. -/
theorem nonarchClarksonAngle_ultrametric (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    (x y z : X) :
    nonarchClarksonAngle F (K := K) x z ≤
      max (nonarchClarksonAngle F (K := K) x y) (nonarchClarksonAngle F (K := K) y z) := by
  rw [nonarchClarksonAngle_def, nonarchClarksonAngle_def, nonarchClarksonAngle_def,
    ← sub_add_sub_cancel ((normScalar F (K := K) x)⁻¹ • x)
      ((normScalar F (K := K) y)⁻¹ • y) ((normScalar F (K := K) z)⁻¹ • z)]
  exact IsUltrametricDist.norm_add_le_max _ _

@[simp, grind =]
theorem nonarchClarksonAngle_neg_neg (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    nonarchClarksonAngle F (K := K) (-x) (-y) = nonarchClarksonAngle F (K := K) x y := by
  rw [nonarchClarksonAngle_def, nonarchClarksonAngle_def, normScalar_neg, normScalar_neg,
    smul_neg, smul_neg, neg_sub_neg, norm_sub_rev]

/-- Subfield-choice invariance of `nonarchClarksonAngle` along a tower `F₁ → F₂` of common
subfields of `ℝ` and `K`. -/
theorem nonarchClarksonAngle_tower {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra F₁ F₂]
    [Algebra F₁ ℝ] [Algebra F₂ ℝ] [IsScalarTower F₁ F₂ ℝ]
    {K : Type*} [NormedField K] [Algebra F₁ K] [Algebra F₂ K] [IsScalarTower F₁ F₂ K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] {x y : X}
    (hx : ‖x‖ ∈ Set.range (algebraMap F₁ ℝ)) (hy : ‖y‖ ∈ Set.range (algebraMap F₁ ℝ)) :
    nonarchClarksonAngle F₂ (K := K) x y = nonarchClarksonAngle F₁ (K := K) x y := by
  rw [nonarchClarksonAngle_def, nonarchClarksonAngle_def,
    normScalar_tower hx, normScalar_tower hy]

/-- Explicit formula for `nonarchClarksonAngle` when `x` and `y` have equal norms. -/
theorem nonarchClarksonAngle_eq_of_norm_eq (F : Type*) [Field F] [Algebra F ℝ]
    {K : Type*} [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X]
    {x y : X} (hxy : ‖x‖ = ‖y‖) :
    nonarchClarksonAngle F (K := K) x y =
      (1 / ‖normScalar F (K := K) x‖) * ‖x - y‖ := by
  rw [nonarchClarksonAngle_def, ← normScalar_congr_norm (K := K) hxy, ← smul_sub,
    norm_smul, norm_inv, one_div]

end ClarksonAngle

/-! ### Non-Archimedean Massera–Schäffer inequality -/

section MasseraSchaffer

variable {F K : Type*} [Field F] [Algebra F ℝ] [NormedField K] [Algebra F K]
variable {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]

/-- Left-asymmetric non-Archimedean Massera–Schäffer upper bound on `nonarchClarksonAngle F x y`
for nonzero vectors `x, y : X` whose norms lie in `Set.range (algebraMap F ℝ)`. -/
theorem nonarchClarksonAngle_le_left {x y : X} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxK : ‖x‖ ∈ Set.range (algebraMap F ℝ))
    (hyK : ‖y‖ ∈ Set.range (algebraMap F ℝ)) :
    nonarchClarksonAngle F (K := K) x y ≤
      (1 / ‖normScalar F (K := K) x‖) *
        max ‖x - y‖ (‖1 - normScalar F (K := K) x / normScalar F (K := K) y‖ * ‖y‖) :=
  norm_inv_smul_sub_le_left (normScalar_ne_zero hx hxK) (normScalar_ne_zero hy hyK) x y

/-- Right-asymmetric non-Archimedean Massera–Schäffer upper bound on `nonarchClarksonAngle F x y`
for nonzero vectors `x, y : X` whose norms lie in `Set.range (algebraMap F ℝ)`. -/
theorem nonarchClarksonAngle_le_right {x y : X} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxK : ‖x‖ ∈ Set.range (algebraMap F ℝ))
    (hyK : ‖y‖ ∈ Set.range (algebraMap F ℝ)) :
    nonarchClarksonAngle F (K := K) x y ≤
      (1 / ‖normScalar F (K := K) y‖) *
        max ‖x - y‖ (‖1 - normScalar F (K := K) y / normScalar F (K := K) x‖ * ‖x‖) :=
  norm_inv_smul_sub_le_right (normScalar_ne_zero hx hxK) (normScalar_ne_zero hy hyK) x y

/-- Non-Archimedean Massera–Schäffer inequality: upper bound on the non-Archimedean Clarkson angle
between two nonzero vectors `x, y` in a non-Archimedean linear space over `K` whose norms belong to
the common subfield `F`. -/
theorem nonarch_massera_schaffer {x y : X} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxK : ‖x‖ ∈ Set.range (algebraMap F ℝ))
    (hyK : ‖y‖ ∈ Set.range (algebraMap F ℝ)) :
    nonarchClarksonAngle F (K := K) x y ≤
      min
        ((1 / ‖normScalar F (K := K) x‖) *
          max ‖x - y‖ (‖1 - normScalar F (K := K) x / normScalar F (K := K) y‖ * ‖y‖))
        ((1 / ‖normScalar F (K := K) y‖) *
          max ‖x - y‖ (‖1 - normScalar F (K := K) y / normScalar F (K := K) x‖ * ‖x‖)) :=
  le_min (nonarchClarksonAngle_le_left hx hy hxK hyK)
    (nonarchClarksonAngle_le_right hx hy hxK hyK)

end MasseraSchaffer

/-- Sharpness of the non-Archimedean Massera–Schäffer bound on equinorm vectors: whenever
`‖x‖ = ‖y‖` for nonzero `x, y : X` with norm in `Set.range (algebraMap F ℝ)`, equality holds in
`nonarch_massera_schaffer`. -/
theorem nonarch_massera_schaffer_eq_of_norm_eq
    {F K : Type*} [Field F] [Algebra F ℝ] [NormedField K] [Algebra F K]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    {x y : X} (hx : x ≠ 0) (hxK : ‖x‖ ∈ Set.range (algebraMap F ℝ)) (hxy : ‖x‖ = ‖y‖) :
    nonarchClarksonAngle F (K := K) x y =
      min
        ((1 / ‖normScalar F (K := K) x‖) *
          max ‖x - y‖ (‖1 - normScalar F (K := K) x / normScalar F (K := K) y‖ * ‖y‖))
        ((1 / ‖normScalar F (K := K) y‖) *
          max ‖x - y‖ (‖1 - normScalar F (K := K) y / normScalar F (K := K) x‖ * ‖x‖)) := by
  have hns : normScalar F (K := K) y = normScalar F (K := K) x :=
    (normScalar_congr_norm hxy).symm
  have hne : normScalar F (K := K) x ≠ 0 := normScalar_ne_zero hx hxK
  rw [nonarchClarksonAngle_eq_of_norm_eq F hxy, hns, div_self hne, sub_self, norm_zero,
     zero_mul, zero_mul, max_eq_left (norm_nonneg (x - y)), min_self]

/-- Direct specialization of the non-Archimedean Massera–Schäffer inequality to normed fields `K`
acting on an ultrametric normed space `X` and equipped with `[Algebra K ℝ]` (`F = K`). -/
theorem nonarch_massera_schaffer_subfield
    {K : Type*} [NormedField K] [Algebra K ℝ]
    {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxK : ‖x‖ ∈ Set.range (algebraMap K ℝ))
    (hyK : ‖y‖ ∈ Set.range (algebraMap K ℝ)) :
    nonarchClarksonAngle K (K := K) x y ≤
      min
        ((1 / ‖normScalar K (K := K) x‖) *
          max ‖x - y‖ (‖1 - normScalar K (K := K) x / normScalar K (K := K) y‖ * ‖y‖))
        ((1 / ‖normScalar K (K := K) y‖) *
          max ‖x - y‖ (‖1 - normScalar K (K := K) y / normScalar K (K := K) x‖ * ‖x‖)) :=
  nonarch_massera_schaffer hx hy hxK hyK

/-! ### Non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality -/

section PecaricRajic

private lemma univ_sup'_fin_two (hs : (Finset.univ : Finset (Fin 2)).Nonempty) (f : Fin 2 → ℝ) :
    Finset.univ.sup' hs f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine Finset.sup'_le hs _ fun j _ ↦ ?_
    match j with
    | ⟨0, _⟩ => exact le_max_left (f 0) (f 1)
    | ⟨1, _⟩ => exact le_max_right (f 0) (f 1)
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

private lemma univ_inf'_fin_two (hs : (Finset.univ : Finset (Fin 2)).Nonempty) (f : Fin 2 → ℝ) :
    Finset.univ.inf' hs f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))
  · refine (Finset.le_inf'_iff hs f).mpr fun j _ ↦ ?_
    match j with
    | ⟨0, _⟩ => exact min_le_left (f 0) (f 1)
    | ⟨1, _⟩ => exact min_le_right (f 0) (f 1)

/-- Evaluating the two-term normalized sum on `![x, -y] : Fin 2 → X` recovers
`nonarchClarksonAngle F x y`. -/
theorem pecaric_rajic_pair_lhs {F K : Type*} [Field F] [Algebra F ℝ]
    [NormedField K] [Algebra F K]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    ‖∑ j : Fin 2, (normScalar F (K := K) (![x, -y] j))⁻¹ • (![x, -y] j)‖ =
      nonarchClarksonAngle F (K := K) x y := by
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    normScalar_neg, smul_neg, ← sub_eq_add_neg, nonarchClarksonAngle_def]

/-- Evaluating the `n = 2` non-Archimedean Pečarić–Rajić upper bound on `![x, -y] : Fin 2 → X`
recovers the exact minimum bound of the non-Archimedean Massera–Schäffer inequality. -/
theorem pecaric_rajic_pair_rhs {F K : Type*} [Field F] [Algebra F ℝ]
    [NormedField K] [Algebra F K]
    {X : Type*} [NormedAddCommGroup X]
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxK : ‖x‖ ∈ Set.range (algebraMap F ℝ))
    (hyK : ‖y‖ ∈ Set.range (algebraMap F ℝ)) :
    (Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp Nat.zero_lt_two)) fun k ↦
        (1 / ‖normScalar F (K := K) (![x, -y] k)‖) *
          max ‖∑ j : Fin 2, ![x, -y] j‖
            (Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp Nat.zero_lt_two)) fun j ↦
                ‖1 - normScalar F (K := K) (![x, -y] k) /
                  normScalar F (K := K) (![x, -y] j)‖ * ‖![x, -y] j‖)) =
      min
        ((1 / ‖normScalar F (K := K) x‖) *
          max ‖x - y‖ (‖1 - normScalar F (K := K) x / normScalar F (K := K) y‖ * ‖y‖))
        ((1 / ‖normScalar F (K := K) y‖) *
          max ‖x - y‖ (‖1 - normScalar F (K := K) y / normScalar F (K := K) x‖ * ‖x‖)) := by
  have hnx : normScalar F (K := K) x ≠ 0 := normScalar_ne_zero hx hxK
  have hny : normScalar F (K := K) y ≠ 0 := normScalar_ne_zero hy hyK
  have hsum : ‖∑ j : Fin 2, ![x, -y] j‖ = ‖x - y‖ := by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← sub_eq_add_neg]
  rw [univ_inf'_fin_two, univ_sup'_fin_two, univ_sup'_fin_two, hsum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, normScalar_neg, norm_neg,
    div_self hnx, div_self hny, sub_self, norm_zero, zero_mul]
  rw [max_eq_right (a := 0) (by positivity), max_eq_left (b := 0) (by positivity)]

variable {F K : Type*} [Field F] [Algebra F ℝ] [NormedField K] [Algebra F K]
variable {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]

/-- Fixed-pivot step of the non-Archimedean Pečarić–Rajić bound over a finite set `s` for a chosen
element `k ∈ s`. -/
theorem nonarch_pecaric_rajic_finset_of_mem {ι : Type*} {s : Finset ι} {x : ι → X}
    (hx : ∀ j ∈ s, x j ≠ 0) (hxK : ∀ j ∈ s, ‖x j‖ ∈ Set.range (algebraMap F ℝ))
    {k : ι} (hk : k ∈ s) :
    ‖∑ j ∈ s, (normScalar F (K := K) (x j))⁻¹ • x j‖ ≤
      (1 / ‖normScalar F (K := K) (x k)‖) *
        max ‖∑ j ∈ s, x j‖
          (s.sup' ⟨k, hk⟩ fun j ↦
            ‖1 - normScalar F (K := K) (x k) / normScalar F (K := K) (x j)‖ * ‖x j‖) :=
  norm_sum_inv_smul_le_of_mem (fun j hj ↦ normScalar_ne_zero (hx j hj) (hxK j hj)) x hk

/-- Non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality indexed over an arbitrary
nonempty `Finset`. -/
theorem nonarch_pecaric_rajic_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ j ∈ s, x j ≠ 0) (hxK : ∀ j ∈ s, ‖x j‖ ∈ Set.range (algebraMap F ℝ)) :
    ‖∑ j ∈ s, (normScalar F (K := K) (x j))⁻¹ • x j‖ ≤
      s.inf' hs fun k ↦
        (1 / ‖normScalar F (K := K) (x k)‖) *
          max ‖∑ j ∈ s, x j‖
            (s.sup' hs fun j ↦
              ‖1 - normScalar F (K := K) (x k) / normScalar F (K := K) (x j)‖ * ‖x j‖) :=
  norm_sum_inv_smul_le_inf hs (fun j hj ↦ normScalar_ne_zero (hx j hj) (hxK j hj)) x

/-- Non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality for `n` nonzero vectors
`x : Fin n → X` (`0 < n`) in a non-Archimedean linear space over `K` whose norms belong to the
common subfield `F`. -/
theorem nonarch_massera_schaffer_maligranda_pecaric_rajic {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (hx : ∀ j, x j ≠ 0) (hxK : ∀ j, ‖x j‖ ∈ Set.range (algebraMap F ℝ)) :
    ‖∑ j, (normScalar F (K := K) (x j))⁻¹ • x j‖ ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun k ↦
        (1 / ‖normScalar F (K := K) (x k)‖) *
          max ‖∑ j, x j‖
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
              fun j ↦
                ‖1 - normScalar F (K := K) (x k) / normScalar F (K := K) (x j)‖ * ‖x j‖) :=
  nonarch_pecaric_rajic_finset
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    (fun j _ ↦ hx j) (fun j _ ↦ hxK j)

/-- Non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality indexed over the integer
interval `1 ≤ j ≤ n` (`Finset.Icc 1 n`) for `1 ≤ n`. -/
theorem nonarch_massera_schaffer_maligranda_pecaric_rajic_Icc {n : ℕ} (hn : 1 ≤ n) (x : ℕ → X)
    (hx : ∀ j ∈ Finset.Icc 1 n, x j ≠ 0)
    (hxK : ∀ j ∈ Finset.Icc 1 n, ‖x j‖ ∈ Set.range (algebraMap F ℝ)) :
    ‖∑ j ∈ Finset.Icc 1 n, (normScalar F (K := K) (x j))⁻¹ • x j‖ ≤
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun k ↦
        (1 / ‖normScalar F (K := K) (x k)‖) *
          max ‖∑ j ∈ Finset.Icc 1 n, x j‖
            ((Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) fun j ↦
              ‖1 - normScalar F (K := K) (x k) / normScalar F (K := K) (x j)‖ * ‖x j‖) :=
  nonarch_pecaric_rajic_finset (Finset.nonempty_Icc.mpr hn) hx hxK

/-- Recovery of the two-vector non-Archimedean Massera–Schäffer inequality directly from the
`n`-vector non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality specialized to
`n = 2` and `![x, -y]`. -/
theorem nonarch_massera_schaffer_of_pecaric_rajic {x y : X} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxK : ‖x‖ ∈ Set.range (algebraMap F ℝ))
    (hyK : ‖y‖ ∈ Set.range (algebraMap F ℝ)) :
    nonarchClarksonAngle F (K := K) x y ≤
      min
        ((1 / ‖normScalar F (K := K) x‖) *
          max ‖x - y‖ (‖1 - normScalar F (K := K) x / normScalar F (K := K) y‖ * ‖y‖))
        ((1 / ‖normScalar F (K := K) y‖) *
          max ‖x - y‖ (‖1 - normScalar F (K := K) y / normScalar F (K := K) x‖ * ‖x‖)) := by
  have hv_ne : ∀ j : Fin 2, ![x, -y] j ≠ 0 :=
    Fin.cases hx (Fin.cases (neg_ne_zero.mpr hy) fun i ↦ i.elim0)
  have hv_mem : ∀ j : Fin 2, ‖![x, -y] j‖ ∈ Set.range (algebraMap F ℝ) :=
    Fin.cases hxK (Fin.cases (by simpa only [Matrix.cons_val_succ, Matrix.cons_val_zero,
      norm_neg] using hyK) fun i ↦ i.elim0)
  have h := nonarch_massera_schaffer_maligranda_pecaric_rajic (F := F) (K := K) Nat.zero_lt_two
    ![x, -y] hv_ne hv_mem
  rwa [pecaric_rajic_pair_lhs, pecaric_rajic_pair_rhs hx hy hxK hyK] at h

end PecaricRajic

/-- Direct specialization of the non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić
inequality on `Fin n` to normed fields `K` acting on an ultrametric normed space `X` and equipped
with `[Algebra K ℝ]` (`F = K`). -/
theorem nonarch_massera_schaffer_maligranda_pecaric_rajic_subfield
    {K : Type*} [NormedField K] [Algebra K ℝ]
    {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (hx : ∀ j, x j ≠ 0) (hxK : ∀ j, ‖x j‖ ∈ Set.range (algebraMap K ℝ)) :
    ‖∑ j, (normScalar K (K := K) (x j))⁻¹ • x j‖ ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun k ↦
        (1 / ‖normScalar K (K := K) (x k)‖) *
          max ‖∑ j, x j‖
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
              fun j ↦
                ‖1 - normScalar K (K := K) (x k) / normScalar K (K := K) (x j)‖ * ‖x j‖) :=
  nonarch_massera_schaffer_maligranda_pecaric_rajic hn x hx hxK

/-! ### Unconditional `p`-adic Banach space specializations -/

section PadicSpecialization

/-- Every element `q` of the `p`-adic field `ℚ_[p]` has rational real norm, so `‖q‖` lies in
`Set.range (algebraMap ℚ ℝ)`. -/
theorem norm_padic_mem_range_rat {p : ℕ} [Fact p.Prime] (q : ℚ_[p]) :
    ‖q‖ ∈ Set.range (algebraMap ℚ ℝ) :=
  ⟨padicNormE q, by simpa using Padic.padicNormE.is_norm q⟩

/-- On `ℚ_[p]`, `normScalar ℚ` sends every `q : ℚ_[p]` to `(padicNormE q : ℚ_[p])`. -/
theorem normScalar_padic {p : ℕ} [Fact p.Prime] (q : ℚ_[p]) :
    normScalar ℚ (K := ℚ_[p]) q = (padicNormE q : ℚ_[p]) :=
  normScalar_rat_eq_ratCast (Padic.padicNormE.is_norm q)

/-- Every vector `v` in the finite-dimensional `p`-adic sup-normed non-Archimedean linear space
`ι → ℚ_[p]` has real norm in `Set.range (algebraMap ℚ ℝ)`, discharging the scalar-membership
hypothesis unconditionally. -/
theorem norm_pi_padic_mem_range_rat {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (v : ι → ℚ_[p]) : ‖v‖ ∈ Set.range (algebraMap ℚ ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : ι ↦ ‖v j‖₊)
    have hnorm : ‖v‖ = ‖v i‖ := by
      have hsup : ‖v‖₊ = Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ‖v j‖₊) := by
        rw [Pi.nnNorm_def, Finset.sup'_eq_sup]
      exact congrArg NNReal.toReal (hsup.trans hi)
    rw [hnorm]
    exact norm_padic_mem_range_rat (v i)

/-- Unconditional non-Archimedean Massera–Schäffer inequality on the finite-dimensional `p`-adic
non-Archimedean linear space `ι → ℚ_[p]` for any prime `p` and finite index type `ι`. -/
theorem nonarch_massera_schaffer_padic_pi {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {x y : ι → ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    nonarchClarksonAngle ℚ (K := ℚ_[p]) x y ≤
      min
        ((1 / ‖normScalar ℚ (K := ℚ_[p]) x‖) *
          max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[p]) x / normScalar ℚ (K := ℚ_[p]) y‖ * ‖y‖))
        ((1 / ‖normScalar ℚ (K := ℚ_[p]) y‖) *
          max ‖x - y‖ (‖1 - normScalar ℚ (K := ℚ_[p]) y / normScalar ℚ (K := ℚ_[p]) x‖ * ‖x‖)) :=
  nonarch_massera_schaffer hx hy (norm_pi_padic_mem_range_rat x) (norm_pi_padic_mem_range_rat y)

/-- Unconditional non-Archimedean Massera–Schäffer–Maligranda–Pečarić–Rajić inequality on the
finite-dimensional `p`-adic non-Archimedean linear space `ι → ℚ_[p]` for any prime `p`, finite
index type `ι`, and `n` nonzero vectors (`0 < n`). -/
theorem nonarch_pecaric_rajic_padic_pi {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {n : ℕ} (hn : 0 < n) (x : Fin n → ι → ℚ_[p]) (hx : ∀ j, x j ≠ 0) :
    ‖∑ j, (normScalar ℚ (K := ℚ_[p]) (x j))⁻¹ • x j‖ ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun k ↦
        (1 / ‖normScalar ℚ (K := ℚ_[p]) (x k)‖) *
          max ‖∑ j, x j‖
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
              fun j ↦
                ‖1 - normScalar ℚ (K := ℚ_[p]) (x k) / normScalar ℚ (K := ℚ_[p]) (x j)‖ *
                  ‖x j‖) :=
  nonarch_massera_schaffer_maligranda_pecaric_rajic hn x hx
    (fun j ↦ norm_pi_padic_mem_range_rat (x j))

end PadicSpecialization

end Papers.arxiv_2606_01740
