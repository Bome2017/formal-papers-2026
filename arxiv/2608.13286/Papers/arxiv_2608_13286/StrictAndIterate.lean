module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hezekiah Seun Adewinbi, Oluwatosin Temitope
   Mewomo, "Fixed Point Theorems for Hardy--Rogers Type Multivalued Mappings in b-Metric
   Spaces", arXiv:2608.13286 (v2), https://arxiv.org/abs/2608.13286v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13286.HardyRogers

import Mathlib.Tactic

/-!
# Strict Fixed Points and $p$-Hardy--Rogers Multivalued and Single-Valued Mappings

This module formalizes Sections 4 and 5 of Adewinbi and Mewomo (`arXiv:2608.13286v2`) under
standard Lean axioms:

1. **Strict fixed points and uniqueness (Section 4)**:
   - `strictFixedPtSet_eq_fixedPtSet_eq_singleton` (Theorem 4.3): whenever a
     Hardy--Rogers multivalued mapping satisfies $a(t) + e(t) + f(t) < 1$ for all $t \ge 0$ and
     admits a strict fixed point $z \in \mathrm{SFix}(T)$ (`Function.IsStrictMultivaluedFixedPt`),
     we have $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{z\}$ (`Function.strictMultivaluedFixedPoints`,
     `Function.multivaluedFixedPoints`).
   - `exists_fixedPt_and_strictFixedPt_of_const_hardyRogers` (Corollary 4.4):
     constant-coefficient Hardy--Rogers existence and strict-fixed-point
     uniqueness without assuming $e < 1$ or $f < 1$ for existence.
   - `exists_fixedPt_and_strictFixedPt_of_symmetric_hardyRogers` (Corollary 4.10):
     constant-coefficient symmetric Hardy--Rogers existence and strict-fixed-point uniqueness.
2. **Multivalued $p$-th iterates and $p$-Hardy--Rogers mappings (Section 5)**:
   - Set-valued iterates `Function.setValuedIter` (Definition 5.1, from
     `PaperLib.Topology.FixedPoint.MultivaluedPicard`), commutation $T^p(Tz) = T(T^p z)$
     (`setValuedIter_iUnion_comm`), and preservation of fixed / strict fixed points
     (`isMultivaluedFixedPt_iterate`,
     `Function.IsStrictMultivaluedFixedPt.setValuedIter_eq_singleton`).
   - `example5_2Map` and its non-closed second iterate (Example 5.2).
   - `exists_fixedPt_iterate_hardyRogers`, `strictFixedPtSet_eq_fixedPtSet_of_iterate`, and
     `strictFixedPtSet_eq_fixedPtSet_of_iterate_of_sfix` (Theorem 5.3).
   - `remark5_4_sfix_iterate_not_sfix` (Remark 5.4).
   - `exists_fixedPt_iterate_const_hardyRogers` (Corollary 5.5) and
     `existsUnique_fixedPt_single_iterate_hardyRogers` (Corollary 5.6), with explicit non-vacuity
     witnesses on $(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$.

## Main declarations

- `strictFixedPtSet_eq_fixedPtSet_eq_singleton`,
  `exists_fixedPt_and_strictFixedPt_of_const_hardyRogers`,
  `exists_fixedPt_and_strictFixedPt_of_symmetric_hardyRogers`.
- `setValuedIter_iUnion_comm`, `isMultivaluedFixedPt_iterate` (using canonical
  `Function.multivaluedFixedPoints`, `Function.IsStrictMultivaluedFixedPt`,
  `Function.strictMultivaluedFixedPoints`, and `Function.setValuedIter`).
- `example5_2Map`, `example5_2Map_isNonemptyClosedMap`, `example5_2Map_iterate_two_at_two`,
  `example5_2Map_iterate_two_not_isNonemptyClosedMap`.
- `exists_fixedPt_iterate_hardyRogers`, `strictFixedPtSet_eq_fixedPtSet_of_iterate`,
  `strictFixedPtSet_eq_fixedPtSet_of_iterate_of_sfix`, `remark5_4_sfix_iterate_not_sfix`.
- `exists_fixedPt_iterate_const_hardyRogers`,
  `existsUnique_fixedPt_single_iterate_hardyRogers`.
- `witness_exists_fixedPt_iterate_const_hardyRogers`,
  `witness_existsUnique_fixedPt_single_iterate_hardyRogers`.

## Source correspondence

- `Adewinbi-Mewomo-04072026.tex`, Sections 4--5
  (`arXiv:2608.13286v2`):
  - Theorem 4.3: `strictFixedPtSet_eq_fixedPtSet_eq_singleton`.
  - Corollary 4.4:
    `exists_fixedPt_and_strictFixedPt_of_const_hardyRogers`.
  - Corollary 4.10: `exists_fixedPt_and_strictFixedPt_of_symmetric_hardyRogers`.
  - Definition 5.1: `Function.setValuedIter` (from
    `PaperLib.Topology.FixedPoint.MultivaluedPicard`), `setValuedIter_iUnion_comm`.
  - Example 5.2: `example5_2Map`, `example5_2Map_isNonemptyClosedMap`,
    `example5_2Map_iterate_two_at_two`, `example5_2Map_iterate_two_not_isNonemptyClosedMap`.
  - Theorem 5.3: `exists_fixedPt_iterate_hardyRogers`,
    `strictFixedPtSet_eq_fixedPtSet_of_iterate`,
    `strictFixedPtSet_eq_fixedPtSet_of_iterate_of_sfix`.
  - Remark 5.4: `remark5_4_sfix_iterate_not_sfix`.
  - Corollary 5.5: `exists_fixedPt_iterate_const_hardyRogers`.
  - Corollary 5.6: `existsUnique_fixedPt_single_iterate_hardyRogers`.

## Formalization Notes

- In Corollary 4.10, the side condition that $T$ is $h$-upper semicontinuous or
  $s a_2 + s a_3 < 1$ is needed for fixed-point existence in the first sentence, not only for the
  strict-fixed-point conclusion; in Corollary 5.5, the equality
  $\mathrm{SFix}(T) = \mathrm{Fix}(T)$ in the first sentence requires $a + e + f < 1$. See
  `Papers/arxiv_2608_13286/README.md` and `Papers/arxiv_2608_13286/Counterexamples.lean`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13286

section StrictFixedPoints

variable {X : Type*}

/-- Let $T : X \to \mathcal{C}(X)$ be a Hardy--Rogers type multivalued mapping with
$a(t) + e(t) + f(t) < 1$ for all $t \ge 0$. If $z \in \mathrm{SFix}(T)$ is a strict fixed point
($Tz = \{z\}$), then $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{z\}$. -/
theorem strictFixedPtSet_eq_fixedPtSet_eq_singleton {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {a b c e f : ℝ → ℝ} {T : X → Set X}
    (hHR : IsHardyRogersTypeWith s d a b c e f T)
    {z : X} (hz : Function.IsStrictMultivaluedFixedPt T z)
    (haef : ∀ t ≥ 0, a t + e t + f t < 1) :
    Function.strictMultivaluedFixedPoints T = {z} ∧
      Function.multivaluedFixedPoints T = {z} := by
  have hTz : T z = {z} := Function.isStrictMultivaluedFixedPt_iff.mp hz
  have hfix_sub : Function.multivaluedFixedPoints T ⊆ {z} := by
    intro w hw
    rw [mem_singleton_iff]
    by_contra hwz
    have hpos : 0 < d z w := hd.pos_of_ne (Ne.symm hwz)
    have ht : 0 ≤ d z w := hpos.le
    have hw_mem : w ∈ T w := Function.mem_multivaluedFixedPoints.mp hw
    have hDzTz : BMetric.ptSetDist d z (T z) = 0 := by
      simp [hTz, hd.self z]
    have hDwTw : BMetric.ptSetDist d w (T w) = 0 :=
      le_antisymm ((hd.ptSetDist_le_of_mem w hw_mem).trans_eq (hd.self w))
        (hd.ptSetDist_nonneg w (hHR.1 w).nonempty)
    have hDzTw : BMetric.ptSetDist d z (T w) ≤ d z w :=
      hd.ptSetDist_le_of_mem z hw_mem
    have hDwTz : BMetric.ptSetDist d w (T z) = d z w := by
      simp [hTz, hd.symm w z]
    have hD_le_H : ENNReal.ofReal (d z w) ≤ genHausdorffBDist d (T z) (T w) := by
      rw [genHausdorffBDist_symm, ← hDwTz]
      exact ofReal_ptSetDist_le_genHausdorffBDist hd (hHR.1 z).nonempty hw_mem
    have hineq_zw := hD_le_H.trans (hHR.2.2 z w)
    rcases hHR.2.1 (d z w) ht with ⟨ha0, _, _, _, _, _, he0, _, hf0, _, _⟩
    have hreal : d z w ≤ (a (d z w) + e (d z w) + f (d z w)) * d z w := by
      have h1 := (ENNReal.ofReal_le_ofReal_iff (by
        have h2 := mul_nonneg he0 (hd.ptSetDist_nonneg z (hHR.1 w).nonempty)
        have h3 := mul_nonneg hf0 (hd.ptSetDist_nonneg w (hHR.1 z).nonempty)
        rw [hDzTz, hDwTw]
        nlinarith)).mp hineq_zw
      rw [hDzTz, hDwTw, hDwTz] at h1
      nlinarith
    have haef_zw := haef (d z w) ht
    nlinarith
  have hsfix_eq : Function.strictMultivaluedFixedPoints T = {z} :=
    Subset.antisymm
      ((Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T).trans hfix_sub)
      (singleton_subset_iff.mpr
        (Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mpr hz))
  have hfix_eq : Function.multivaluedFixedPoints T = {z} :=
    Subset.antisymm hfix_sub
      (singleton_subset_iff.mpr
        (Function.mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt.mpr hz.isMultivaluedFixedPt))
  exact ⟨hsfix_eq, hfix_eq⟩

/-- Constant-coefficient Hardy--Rogers fixed-point and strict fixed-point theorem in complete
$b$-metric spaces: when nonnegative constants $a, b, c, e, f \ge 0$ satisfy
$a + b + c + 2s\min\{e, f\} < 1$ and $T : X \to \mathcal{C}(X)$ satisfies the constant-coefficient
Hardy--Rogers inequality together with $h$-upper semicontinuity, $sc + se < 1$, or $sb + sf < 1$,
$T$ admits a fixed point, and if additionally $a + e + f < 1$ and $z \in \mathrm{SFix}(T)$, then
$\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{z\}$. -/
theorem exists_fixedPt_and_strictFixedPt_of_const_hardyRogers [Nonempty X] {s : ℝ}
    {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hsum : a + b + c + 2 * s * min e f < 1) {T : X → Set X}
    (hT : IsNonemptyClosedMap d T)
    (hineq : ∀ x y : X,
      genHausdorffBDist d (T x) (T y) ≤
        ENNReal.ofReal
          (a * d x y + b * BMetric.ptSetDist d x (T x) +
            c * BMetric.ptSetDist d y (T y) +
            e * BMetric.ptSetDist d x (T y) +
            f * BMetric.ptSetDist d y (T x)))
    (hcond : IsHUpperSemicontinuous d T ∨ s * c + s * e < 1 ∨ s * b + s * f < 1) :
    (∃ w : X, Function.IsMultivaluedFixedPt T w) ∧
      (a + e + f < 1 → ∀ z : X, Function.IsStrictMultivaluedFixedPt T z →
        Function.strictMultivaluedFixedPoints T = {z} ∧
          Function.multivaluedFixedPoints T = {z}) := by
  have hex : ∃ w : X, Function.IsMultivaluedFixedPt T w :=
    exists_fixedPt_of_const_hardyRogers hd hcomp ha hb hc he hf hsum hT hineq hcond
  refine ⟨hex, fun haef z hz ↦ ?_⟩
  have hcoeff : IsHardyRogersCoeffs s
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e) (fun _ ↦ f) := by
    intro _ _
    have hsm0 : 0 ≤ s * min e f := mul_nonneg hd.s_nonneg (le_min he hf)
    exact ⟨ha, by linarith, hb, by linarith, hc, by linarith, he, by linarith, hf, by linarith,
      hsum⟩
  exact strictFixedPtSet_eq_fixedPtSet_eq_singleton hd ⟨hT, hcoeff, hineq⟩ hz (fun _ _ ↦ haef)

/-- Symmetric constant-coefficient Hardy--Rogers fixed-point and strict fixed-point theorem in
complete $b$-metric spaces: when $a, b, c \ge 0$ satisfy $a + 2b + 2cs < 1$ and
$T : X \to \mathcal{C}(X)$ satisfies
$H(Tx, Ty) \le a d(x, y) + b(D(x, Tx) + D(y, Ty)) + c(D(x, Ty) + D(y, Tx))$, together with
$h$-upper semicontinuity of $T$ or $sb + sc < 1$, then $T$ admits a fixed point, and for every
strict fixed point $z \in \mathrm{SFix}(T)$, $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{z\}$. -/
theorem exists_fixedPt_and_strictFixedPt_of_symmetric_hardyRogers [Nonempty X] {s : ℝ}
    {d : X → X → ℝ} (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + 2 * b + 2 * c * s < 1) {T : X → Set X}
    (hT : IsNonemptyClosedMap d T)
    (hineq : ∀ x y : X,
      genHausdorffBDist d (T x) (T y) ≤
        ENNReal.ofReal
          (a * d x y + b * (BMetric.ptSetDist d x (T x) + BMetric.ptSetDist d y (T y)) +
            c * (BMetric.ptSetDist d x (T y) + BMetric.ptSetDist d y (T x))))
    (hcond : IsHUpperSemicontinuous d T ∨ s * b + s * c < 1) :
    (∃ w : X, Function.IsMultivaluedFixedPt T w) ∧
      (∀ z : X, Function.IsStrictMultivaluedFixedPt T z →
        Function.strictMultivaluedFixedPoints T = {z} ∧
          Function.multivaluedFixedPoints T = {z}) := by
  have hc1 : c < 1 := by nlinarith [hd.one_le]
  have hsum_hr : a + b + b + 2 * s * min c c < 1 := by
    rw [min_self]
    linarith
  have hineq_hr : hardyRogersInequality d
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ c) T := by
    intro x y
    have heq : a * d x y + b * BMetric.ptSetDist d x (T x) + b * BMetric.ptSetDist d y (T y) +
        c * BMetric.ptSetDist d x (T y) + c * BMetric.ptSetDist d y (T x) =
        a * d x y + b * (BMetric.ptSetDist d x (T x) + BMetric.ptSetDist d y (T y)) +
          c * (BMetric.ptSetDist d x (T y) + BMetric.ptSetDist d y (T x)) := by ring
    rw [heq]
    exact hineq x y
  have hex : ∃ w : X, Function.IsMultivaluedFixedPt T w :=
    exists_fixedPt_of_const_hardyRogers hd hcomp ha hb hb hc hc hsum_hr hT
      hineq_hr (by
        rcases hcond with husc | hsbc
        · exact Or.inl husc
        · exact Or.inr (Or.inl hsbc))
  refine ⟨hex, fun z hz ↦ ?_⟩
  have hcoeff : IsHardyRogersCoeffs s
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ c) := by
    intro _ _
    have hsm0 : 0 ≤ s * min c c := mul_nonneg hd.s_nonneg (le_min hc hc)
    exact ⟨ha, by linarith, hb, by linarith, hb, by linarith, hc, hc1, hc, hc1, hsum_hr⟩
  refine strictFixedPtSet_eq_fixedPtSet_eq_singleton hd ⟨hT, hcoeff, hineq_hr⟩ hz ?_
  intro _ _
  nlinarith [hd.one_le]

end StrictFixedPoints

section MultivaluedIterates

variable {X : Type*}

/-- Commutation identity $\bigcup_{y \in T(x)} T^p(y) = \bigcup_{y \in T^p(x)} T(y)$ for
set-valued iterates. -/
theorem setValuedIter_iUnion_comm (T : X → Set X) :
    ∀ (p : ℕ) (x : X),
      (⋃ y ∈ T x, Function.setValuedIter T p y) = ⋃ y ∈ Function.setValuedIter T p x, T y
  | 0, x => by
      ext z
      simp [Function.setValuedIter_zero]
  | p + 1, x => by
      have ih := setValuedIter_iUnion_comm T p x
      ext z
      simp only [Function.setValuedIter_succ, mem_iUnion, exists_prop]
      have hmem (u : X) : (∃ y ∈ T x, u ∈ Function.setValuedIter T p y) ↔
          ∃ v ∈ Function.setValuedIter T p x, u ∈ T v := by
        simpa only [mem_iUnion, exists_prop] using Set.ext_iff.mp ih u
      constructor
      · rintro ⟨y, hy, u, hu, hzu⟩
        exact ⟨u, (hmem u).mp ⟨y, hy, hu⟩, hzu⟩
      · rintro ⟨u, hu, hzu⟩
        rcases (hmem u).mpr hu with ⟨y, hy, huy⟩
        exact ⟨y, hy, u, huy, hzu⟩

/-- Every fixed point of $T$ is a fixed point of $T^p$ for all $p \ge 1$. -/
theorem isMultivaluedFixedPt_iterate {T : X → Set X} {z : X}
    (hz : Function.IsMultivaluedFixedPt T z) :
    ∀ {p : ℕ}, 1 ≤ p → Function.IsMultivaluedFixedPt (Function.setValuedIter T p) z
  | 1, _ => by simpa [Function.setValuedIter_one] using hz
  | p + 2, _ => by
      rw [Function.isMultivaluedFixedPt_iff, Function.mem_setValuedIter_succ_iff]
      exact ⟨z, isMultivaluedFixedPt_iterate hz (by omega), hz⟩

/-- Multivalued mapping on $\mathbb{R}$ taking nonempty closed values whose second iterate fails
to be closed-valued: $T(2) = [0, 1]$, $T(0) = \{1\}$, $T(x) = \{x\}$ for $0 < x \le 1$, and
$T(x) = \{0\}$ otherwise. -/
noncomputable def example5_2Map (x : ℝ) : Set ℝ :=
  if x = 2 then Set.Icc 0 1
  else if x = 0 then {1}
  else if 0 < x ∧ x ≤ 1 then {x}
  else {0}

/-- Definitional unfolding of `example5_2Map`. -/
lemma example5_2Map_def :
    example5_2Map = fun x : ℝ ↦
      if x = 2 then Set.Icc 0 1
      else if x = 0 then {1}
      else if 0 < x ∧ x ≤ 1 then {x}
      else {0} := rfl

/-- Pointwise evaluation of `example5_2Map`. -/
@[simp]
lemma example5_2Map_apply (x : ℝ) :
    example5_2Map x =
      if x = 2 then Set.Icc 0 1
      else if x = 0 then {1}
      else if 0 < x ∧ x ≤ 1 then {x}
      else {0} := rfl

/-- `example5_2Map` maps every $x \in \mathbb{R}$ to a nonempty closed subset of $\mathbb{R}$. -/
theorem example5_2Map_isNonemptyClosedMap :
    IsNonemptyClosedMap (dist : ℝ → ℝ → ℝ) example5_2Map := by
  intro x
  rw [example5_2Map_apply]
  split_ifs
  · exact ⟨⟨0, by norm_num⟩, BMetric.isClosedSet_dist_iff.mpr isClosed_Icc⟩
  · exact isNonemptyClosedSet_singleton BMetric.isBMetric_dist 1
  · exact isNonemptyClosedSet_singleton BMetric.isBMetric_dist x
  · exact isNonemptyClosedSet_singleton BMetric.isBMetric_dist 0

/-- The second iterate of `example5_2Map` at $2$ is the half-open interval $(0, 1]$. -/
theorem example5_2Map_iterate_two_at_two :
    Function.setValuedIter example5_2Map 2 2 = Set.Ioc (0 : ℝ) 1 := by
  ext y
  simp only [Function.mem_setValuedIter_succ_iff, Function.setValuedIter_one,
    example5_2Map_apply, ↓reduceIte, mem_Ioc]
  constructor
  · rintro ⟨a, ⟨ha0, ha1⟩, hy⟩
    have ha2 : a ≠ 2 := by linarith
    simp only [ha2, ↓reduceIte] at hy
    by_cases h0 : a = 0
    · simp only [h0, ↓reduceIte, mem_singleton_iff] at hy
      subst hy; norm_num
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h0)
      simp only [h0, ha_pos, ha1, and_self, ↓reduceIte, mem_singleton_iff] at hy
      subst hy; exact ⟨ha_pos, ha1⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨y, ⟨hy0.le, hy1⟩, ?_⟩
    have hy2 : y ≠ 2 := by linarith
    have hy0' : y ≠ 0 := ne_of_gt hy0
    simp only [hy2, hy0', hy0, hy1, and_self, ↓reduceIte, mem_singleton_iff]

/-- The second iterate of `example5_2Map` fails to be closed-valued because $0$ is the limit of
the sequence $n \mapsto (n + 1)^{-1}$ in $(0, 1] = T^2(2)$ while $0 \notin (0, 1]$. -/
theorem example5_2Map_iterate_two_not_isNonemptyClosedMap :
    ¬ IsNonemptyClosedMap (dist : ℝ → ℝ → ℝ) (Function.setValuedIter example5_2Map 2) := by
  intro h
  have hcl : BMetric.IsClosedSet (dist : ℝ → ℝ → ℝ) (Set.Ioc (0 : ℝ) 1) := by
    rw [← example5_2Map_iterate_two_at_two]
    exact (h 2).isClosedSet
  have hseq := (BMetric.isBMetric_dist.isClosedSet_iff_seq.mp hcl)
    (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 0
    (fun n ↦ ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)⟩)
    (BMetric.convergesTo_dist_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat)
  exact lt_irrefl (0 : ℝ) hseq.1

/-- Fixed-point existence for a multivalued mapping whose $p$-th iterate $T^p$ is of
Hardy--Rogers type with uniform step ratio $\sup_{t \ge 0} \gamma(t) < 1$ on a complete
$b$-metric space $(X, d, s)$, assuming $T^p$ is $h$-upper semicontinuous,
$s \limsup_{t \to 0^+} (c(t) + e(t)) < 1$, or
$s \limsup_{t \to 0^+} (b(t) + f(t)) < 1$. -/
theorem exists_fixedPt_iterate_hardyRogers [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c e f : ℝ → ℝ} {T : X → Set X} {p : ℕ}
    (hHRp : IsHardyRogersTypeWith s d a b c e f (Function.setValuedIter T p))
    (hunif : ∃ γbar < 1, ∀ t ≥ 0, hardyRogersRatio s a b c e f t ≤ γbar)
    (hcond :
      IsHUpperSemicontinuous d (Function.setValuedIter T p) ∨
      s * limsup (fun t ↦ c t + e t) (𝓝[>] 0) < 1 ∨
      s * limsup (fun t ↦ b t + f t) (𝓝[>] 0) < 1) :
    ∃ z : X, Function.IsMultivaluedFixedPt (Function.setValuedIter T p) z :=
  exists_fixedPt_of_isUniformHardyRogersTypeWith hd hcomp hHRp hunif hcond

/-- Strict fixed-point uniqueness for $T$ and $T^p$: if $T^p$ satisfies the Hardy--Rogers
condition with $a(t) + e(t) + f(t) < 1$ for all $t \ge 0$ and $z \in \mathrm{SFix}(T^p)$ (in
particular whenever $z \in \mathrm{SFix}(T)$), then $\mathrm{SFix}(T^p) = \mathrm{Fix}(T^p) =
\{z\}$; and whenever $T(z)$ is a singleton (in particular whenever $z \in \mathrm{SFix}(T)$),
$\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{z\}$. -/
theorem strictFixedPtSet_eq_fixedPtSet_of_iterate {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {a b c e f : ℝ → ℝ} {T : X → Set X} {p : ℕ} (hp : 1 ≤ p)
    (hHRp : IsHardyRogersTypeWith s d a b c e f (Function.setValuedIter T p))
    (haef : ∀ t ≥ 0, a t + e t + f t < 1) :
    (∀ z : X, Function.IsStrictMultivaluedFixedPt (Function.setValuedIter T p) z →
      Function.strictMultivaluedFixedPoints (Function.setValuedIter T p) = {z} ∧
        Function.multivaluedFixedPoints (Function.setValuedIter T p) = {z}) ∧
    (∀ z : X, Function.IsStrictMultivaluedFixedPt (Function.setValuedIter T p) z →
      (∃ w : X, T z = {w}) →
      Function.strictMultivaluedFixedPoints T = {z} ∧
        Function.multivaluedFixedPoints T = {z}) := by
  have hTp : ∀ z : X, Function.IsStrictMultivaluedFixedPt (Function.setValuedIter T p) z →
      Function.strictMultivaluedFixedPoints (Function.setValuedIter T p) = {z} ∧
        Function.multivaluedFixedPoints (Function.setValuedIter T p) = {z} :=
    fun z hz ↦ strictFixedPtSet_eq_fixedPtSet_eq_singleton hd hHRp hz haef
  refine ⟨hTp, fun z hz ⟨w, hTz_eq⟩ ↦ ?_⟩
  have hw_sfix_Tp : Function.IsStrictMultivaluedFixedPt (Function.setValuedIter T p) w := by
    rw [Function.isStrictMultivaluedFixedPt_iff]
    have hUnion_L :
        (⋃ y ∈ T z, Function.setValuedIter T p y) = Function.setValuedIter T p w := by
      simp [hTz_eq]
    have hUnion_R : (⋃ y ∈ Function.setValuedIter T p z, T y) = {w} := by
      rw [Function.isStrictMultivaluedFixedPt_iff.mp hz]
      simp [hTz_eq]
    rw [← hUnion_L, setValuedIter_iUnion_comm, hUnion_R]
  have hw_mem : w ∈ Function.strictMultivaluedFixedPoints (Function.setValuedIter T p) :=
    Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mpr hw_sfix_Tp
  rw [(hTp z hz).1, mem_singleton_iff] at hw_mem
  subst hw_mem
  have hz_sfix_T : Function.IsStrictMultivaluedFixedPt T w :=
    Function.isStrictMultivaluedFixedPt_iff.mpr hTz_eq
  have hfixT_sub : Function.multivaluedFixedPoints T ⊆ {w} := by
    intro u hu
    have huTp : u ∈ Function.multivaluedFixedPoints (Function.setValuedIter T p) :=
      Function.mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt.mpr
        (isMultivaluedFixedPt_iterate
          (Function.mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt.mp hu) hp)
    rw [(hTp w hz).2] at huTp
    exact huTp
  refine ⟨Subset.antisymm
      ((Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T).trans hfixT_sub)
      (singleton_subset_iff.mpr
        (Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mpr
          hz_sfix_T)),
    Subset.antisymm hfixT_sub
      (singleton_subset_iff.mpr
        (Function.mem_multivaluedFixedPoints_iff_isMultivaluedFixedPt.mpr
          hz_sfix_T.isMultivaluedFixedPt))⟩

/-- If $T^p$ ($p \ge 1$) is a Hardy--Rogers type multivalued mapping with $a(t) + e(t) + f(t) < 1$
for all $t \ge 0$ and $z \in \mathrm{SFix}(T)$, then $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{z\}$.
-/
theorem strictFixedPtSet_eq_fixedPtSet_of_iterate_of_sfix {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) {a b c e f : ℝ → ℝ} {T : X → Set X} {p : ℕ} (hp : 1 ≤ p)
    (hHRp : IsHardyRogersTypeWith s d a b c e f (Function.setValuedIter T p))
    (haef : ∀ t ≥ 0, a t + e t + f t < 1)
    {z : X} (hz : Function.IsStrictMultivaluedFixedPt T z) :
    Function.strictMultivaluedFixedPoints T = {z} ∧
      Function.multivaluedFixedPoints T = {z} :=
  (strictFixedPtSet_eq_fixedPtSet_of_iterate hd hp hHRp haef).2 z
    (Function.isStrictMultivaluedFixedPt_iff.mpr (hz.setValuedIter_eq_singleton p))
    ⟨z, Function.isStrictMultivaluedFixedPt_iff.mp hz⟩

/-- Necessity of $\mathrm{SFix}(T) \neq \emptyset$ over $\mathrm{SFix}(T^p) \neq \emptyset$:
the swap map $x \mapsto \{x + 1\}$ on $\mathrm{Fin}\ 2$ with the discrete $b$-metric maps into
$\mathcal{C}(\mathrm{Fin}\ 2)$ and has $0 \in \mathrm{SFix}(T^2)$, yet $\mathrm{SFix}(T) =
\emptyset$. -/
theorem remark5_4_sfix_iterate_not_sfix :
    let T : Fin 2 → Set (Fin 2) := fun x ↦ ({x + 1} : Set (Fin 2))
    IsNonemptyClosedMap BMetric.discreteDist T ∧
      (0 : Fin 2) ∈ Function.strictMultivaluedFixedPoints (Function.setValuedIter T 2) ∧
      Function.strictMultivaluedFixedPoints T = ∅ := by
  intro T
  refine ⟨isNonemptyClosedMap_singleton (BMetric.isBMetric_one_discreteDist (Fin 2))
      (fun x : Fin 2 ↦ x + 1), ?_, ?_⟩
  · rw [Function.mem_strictMultivaluedFixedPoints]
    rw [Function.setValuedIter_singleton (fun x : Fin 2 ↦ x + 1) 2 0]
    rfl
  · ext x
    simp only [Function.mem_strictMultivaluedFixedPoints, mem_empty_iff_false, iff_false]
    intro h
    have hx : x + 1 = x := singleton_eq_singleton_iff.mp h
    fin_cases x <;> simp at hx

/-- Constant-coefficient $p$-Hardy--Rogers multivalued fixed-point and strict fixed-point theorem
in complete $b$-metric spaces. -/
theorem exists_fixedPt_iterate_const_hardyRogers [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (he1 : e < 1) (hf : 0 ≤ f) (hf1 : f < 1)
    (hsum : a + b + c + 2 * s * min e f < 1)
    {T : X → Set X} {p : ℕ} (hp : 1 ≤ p)
    (hTp : IsNonemptyClosedMap d (Function.setValuedIter T p))
    (hineq : ∀ x y : X,
      genHausdorffBDist d (Function.setValuedIter T p x) (Function.setValuedIter T p y) ≤
        ENNReal.ofReal
          (a * d x y + b * BMetric.ptSetDist d x (Function.setValuedIter T p x) +
            c * BMetric.ptSetDist d y (Function.setValuedIter T p y) +
            e * BMetric.ptSetDist d x (Function.setValuedIter T p y) +
            f * BMetric.ptSetDist d y (Function.setValuedIter T p x)))
    (hcond :
      IsHUpperSemicontinuous d (Function.setValuedIter T p) ∨
      s * c + s * e < 1 ∨
      s * b + s * f < 1) :
    (∃ z : X, Function.IsMultivaluedFixedPt (Function.setValuedIter T p) z) ∧
      (a + e + f < 1 → ∀ z : X, Function.IsStrictMultivaluedFixedPt T z →
        Function.strictMultivaluedFixedPoints T = {z} ∧
          Function.multivaluedFixedPoints T = {z}) := by
  have hex : ∃ z : X, Function.IsMultivaluedFixedPt (Function.setValuedIter T p) z :=
    exists_fixedPt_of_const_hardyRogers hd hcomp ha hb hc he hf hsum hTp hineq hcond
  refine ⟨hex, fun haef z hz ↦ ?_⟩
  have hcoeff : IsHardyRogersCoeffs s
      (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e) (fun _ ↦ f) := by
    intro _ _
    have hm0 : 0 ≤ min e f := le_min he hf
    have hsm0 : 0 ≤ s * min e f := mul_nonneg hd.s_nonneg hm0
    exact ⟨ha, by linarith, hb, by linarith, hc, by linarith, he, he1, hf, hf1, hsum⟩
  exact strictFixedPtSet_eq_fixedPtSet_of_iterate_of_sfix hd hp ⟨hTp, hcoeff, hineq⟩
    (fun _ _ ↦ haef) hz

private lemma convergesTo_iterate_of_seqContinuous {d : X → X → ℝ} {T : X → X}
    (hcont : ∀ (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
      BMetric.ConvergesTo d (fun n ↦ T (u n)) (T x)) :
    ∀ (p : ℕ) (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
      BMetric.ConvergesTo d (fun n ↦ T^[p] (u n)) (T^[p] x)
  | 0, _, _, hu => hu
  | p + 1, x, u, hu => by
      simpa only [Function.iterate_succ_apply'] using
        hcont (T^[p] x) (fun n ↦ T^[p] (u n))
          (convergesTo_iterate_of_seqContinuous hcont p x u hu)

/-- Single-valued $p$-Hardy--Rogers fixed-point existence and uniqueness theorem in complete
$b$-metric spaces. When $T : X \to X$, $p \ge 1$, and $T^p$ satisfies the single-valued
Hardy--Rogers inequality with admissible control functions $a, b, c, e, f : [0, \infty) \to [0, 1)$
satisfying $\sup_{t \ge 0} \gamma(t) < 1$ and $a(t) + e(t) + f(t) < 1$ for all $t \ge 0$, together
with sequential continuity of $T$, $s \limsup_{t \to 0^+} (c(t) + e(t)) < 1$, or
$s \limsup_{t \to 0^+} (b(t) + f(t)) < 1$, $T$ admits a unique fixed point in $X$. -/
theorem existsUnique_fixedPt_single_iterate_hardyRogers [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) (hcomp : BMetric.IsComplete d)
    {a b c e f : ℝ → ℝ} (hcoeff : IsHardyRogersCoeffs s a b c e f)
    (hunif : ∃ γbar < 1, ∀ t ≥ 0, hardyRogersRatio s a b c e f t ≤ γbar)
    (haef : ∀ t ≥ 0, a t + e t + f t < 1)
    {T : X → X} {p : ℕ} (hp : 1 ≤ p)
    (hineq : ∀ x y : X,
      d (T^[p] x) (T^[p] y) ≤
        a (d x y) * d x y + b (d x y) * d x (T^[p] x) + c (d x y) * d y (T^[p] y) +
          e (d x y) * d x (T^[p] y) + f (d x y) * d y (T^[p] x))
    (hcond :
      (∀ (x : X) (u : ℕ → X), BMetric.ConvergesTo d u x →
        BMetric.ConvergesTo d (fun n ↦ T (u n)) (T x)) ∨
      s * limsup (fun t ↦ c t + e t) (𝓝[>] 0) < 1 ∨
      s * limsup (fun t ↦ b t + f t) (𝓝[>] 0) < 1) :
    ∃! z : X, Function.IsFixedPt T z := by
  let S : X → Set X := fun x ↦ ({T x} : Set X)
  have hSp : Function.setValuedIter S p = fun x ↦ ({T^[p] x} : Set X) :=
    funext fun x ↦ Function.setValuedIter_singleton T p x
  have hSp_closed : IsNonemptyClosedMap d (Function.setValuedIter S p) := by
    rw [hSp]
    exact isNonemptyClosedMap_singleton hd (T^[p])
  have hSp_ineq : hardyRogersInequality d a b c e f (Function.setValuedIter S p) := by
    intro x y
    rw [hSp, genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton,
      BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton]
    exact ENNReal.ofReal_le_ofReal (hineq x y)
  have hHRp : IsHardyRogersTypeWith s d a b c e f (Function.setValuedIter S p) :=
    ⟨hSp_closed, hcoeff, hSp_ineq⟩
  have hSp_cond :
      IsHUpperSemicontinuous d (Function.setValuedIter S p) ∨
      s * limsup (fun t ↦ c t + e t) (𝓝[>] 0) < 1 ∨
      s * limsup (fun t ↦ b t + f t) (𝓝[>] 0) < 1 := by
    rcases hcond with hcont | hce | hbf
    · refine Or.inl ?_
      rw [hSp]
      intro x u hu
      have hconv : Tendsto (fun n ↦ d (T^[p] (u n)) (T^[p] x)) atTop (nhds 0) :=
        BMetric.convergesTo_iff.mp (convergesTo_iterate_of_seqContinuous hcont p x u hu)
      have hofReal :
          Tendsto (fun n ↦ ENNReal.ofReal (d (T^[p] (u n)) (T^[p] x))) atTop (nhds 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hconv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal
        (fun _ ↦ zero_le) (fun n ↦ ?_)
      simp [directedExcessEDist_def, ptSetEDist_def]
    · exact Or.inr (Or.inl hce)
    · exact Or.inr (Or.inr hbf)
  rcases exists_fixedPt_iterate_hardyRogers hd hcomp hHRp hunif hSp_cond with ⟨z, hzTp⟩
  have hz_sfix_Sp : Function.IsStrictMultivaluedFixedPt (Function.setValuedIter S p) z := by
    rw [hSp, Function.isStrictMultivaluedFixedPt_singleton_iff]
    rw [hSp, Function.isMultivaluedFixedPt_singleton_iff] at hzTp
    exact hzTp
  have huniq := (strictFixedPtSet_eq_fixedPtSet_of_iterate hd hp hHRp haef).2 z hz_sfix_Sp ⟨T z,
    rfl⟩
  have hz_fix : Function.IsFixedPt T z := by
    have hmem : z ∈ Function.strictMultivaluedFixedPoints S := by
      rw [huniq.1]
      exact mem_singleton z
    exact Function.isStrictMultivaluedFixedPt_singleton_iff.mp
      (Function.mem_strictMultivaluedFixedPoints_iff_isStrictMultivaluedFixedPt.mp hmem)
  refine ⟨z, hz_fix, fun w hw ↦ ?_⟩
  have hw_mem : w ∈ Function.multivaluedFixedPoints S := by
    rw [Function.mem_multivaluedFixedPoints]
    exact Function.isMultivaluedFixedPt_singleton_iff.mpr hw
  rw [huniq.2, mem_singleton_iff] at hw_mem
  exact hw_mem

end MultivaluedIterates

section NonVacuityWitnesses

/-- Non-vacuity witness for `exists_fixedPt_iterate_const_hardyRogers` on
$(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$ via $T(x) = \{x / 2\}$ with $p = 2$ and constant
coefficients $a = b = c = e = f = 1 / 16$. -/
theorem witness_exists_fixedPt_iterate_const_hardyRogers :
    let T : ℝ → Set ℝ := fun x ↦ {x / 2}
    let k : ℝ := 1 / 16
    IsNonemptyClosedMap BMetric.sqDist (Function.setValuedIter T 2) ∧
      (∀ x y : ℝ,
        genHausdorffBDist BMetric.sqDist (Function.setValuedIter T 2 x)
            (Function.setValuedIter T 2 y) ≤
          ENNReal.ofReal
            (k * BMetric.sqDist x y +
              k * BMetric.ptSetDist BMetric.sqDist x (Function.setValuedIter T 2 x) +
              k * BMetric.ptSetDist BMetric.sqDist y (Function.setValuedIter T 2 y) +
              k * BMetric.ptSetDist BMetric.sqDist x (Function.setValuedIter T 2 y) +
              k * BMetric.ptSetDist BMetric.sqDist y (Function.setValuedIter T 2 x))) ∧
      Function.IsStrictMultivaluedFixedPt T 0 ∧
      ((∃ z : ℝ, Function.IsMultivaluedFixedPt (Function.setValuedIter T 2) z) ∧
        (Function.strictMultivaluedFixedPoints T = {0} ∧
          Function.multivaluedFixedPoints T = {0})) := by
  intro T k
  have hd := BMetric.isBMetric_two_sqDist
  have hT2 :
      Function.setValuedIter T 2 = fun x : ℝ ↦ ({(fun u : ℝ ↦ u / 2)^[2] x} : Set ℝ) :=
    funext fun x ↦ Function.setValuedIter_singleton (fun u : ℝ ↦ u / 2) 2 x
  have hTp : IsNonemptyClosedMap BMetric.sqDist (Function.setValuedIter T 2) := by
    rw [hT2]; exact isNonemptyClosedMap_singleton hd _
  have hineq : ∀ x y : ℝ,
      genHausdorffBDist BMetric.sqDist (Function.setValuedIter T 2 x)
          (Function.setValuedIter T 2 y) ≤
        ENNReal.ofReal
          (k * BMetric.sqDist x y +
            k * BMetric.ptSetDist BMetric.sqDist x (Function.setValuedIter T 2 x) +
            k * BMetric.ptSetDist BMetric.sqDist y (Function.setValuedIter T 2 y) +
            k * BMetric.ptSetDist BMetric.sqDist x (Function.setValuedIter T 2 y) +
            k * BMetric.ptSetDist BMetric.sqDist y (Function.setValuedIter T 2 x)) := by
    intro x y
    rw [hT2, genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton,
      BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton, BMetric.ptSetDist_singleton]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnn1 := hd.nonneg x ((fun u : ℝ ↦ u / 2)^[2] x)
    have hnn2 := hd.nonneg y ((fun u : ℝ ↦ u / 2)^[2] y)
    have hnn3 := hd.nonneg x ((fun u : ℝ ↦ u / 2)^[2] y)
    have hnn4 := hd.nonneg y ((fun u : ℝ ↦ u / 2)^[2] x)
    have heq : BMetric.sqDist ((fun u : ℝ ↦ u / 2)^[2] x) ((fun u : ℝ ↦ u / 2)^[2] y) =
        k * BMetric.sqDist x y := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        BMetric.sqDist_apply, k]
      ring
    dsimp only [k] at hnn1 hnn2 hnn3 hnn4 ⊢
    nlinarith [heq]
  have h0 : Function.IsStrictMultivaluedFixedPt T 0 := by simp [T]
  have hres := exists_fixedPt_iterate_const_hardyRogers hd BMetric.isComplete_sqDist
    (a := k) (b := k) (c := k) (e := k) (f := k) (by norm_num [k]) (by norm_num [k])
    (by norm_num [k]) (by norm_num [k]) (by norm_num [k]) (by norm_num [k]) (by norm_num [k])
    (by rw [min_self]; norm_num [k]) (by norm_num : 1 ≤ 2) hTp hineq
    (Or.inr (Or.inl (by norm_num [k])))
  exact ⟨hTp, hineq, h0, hres.1, hres.2 (by norm_num [k]) 0 h0⟩

/-- Non-vacuity witness for `existsUnique_fixedPt_single_iterate_hardyRogers` on
$(\mathbb{R}, d(x, y) = |x - y|^2, s = 2)$ via $T(x) = x / 2$ with $p = 2$ and
distance-dependent coefficient $a(t) = \frac{1}{16} + \frac{1}{32(1 + t)}$,
$b = c = e = f \equiv 1 / 16$. -/
theorem witness_existsUnique_fixedPt_single_iterate_hardyRogers :
    let T : ℝ → ℝ := fun x ↦ x / 2
    let a : ℝ → ℝ := fun t ↦ 1 / 16 + 1 / (32 * (1 + t))
    let k : ℝ → ℝ := fun _ ↦ 1 / 16
    IsHardyRogersCoeffs 2 a k k k k ∧
      (∃ γbar < 1, ∀ t ≥ 0, hardyRogersRatio 2 a k k k k t ≤ γbar) ∧
      (∀ t ≥ 0, a t + k t + k t < 1) ∧
      (∀ x y : ℝ,
        BMetric.sqDist (T^[2] x) (T^[2] y) ≤
          a (BMetric.sqDist x y) * BMetric.sqDist x y +
            k (BMetric.sqDist x y) * BMetric.sqDist x (T^[2] x) +
            k (BMetric.sqDist x y) * BMetric.sqDist y (T^[2] y) +
            k (BMetric.sqDist x y) * BMetric.sqDist x (T^[2] y) +
            k (BMetric.sqDist x y) * BMetric.sqDist y (T^[2] x)) ∧
      (∀ (x : ℝ) (u : ℕ → ℝ), BMetric.ConvergesTo BMetric.sqDist u x →
        BMetric.ConvergesTo BMetric.sqDist (fun n ↦ T (u n)) (T x)) ∧
      ∃! z : ℝ, Function.IsFixedPt T z := by
  intro T a k
  have hd := BMetric.isBMetric_two_sqDist
  have ha_b : ∀ t ≥ 0, (1 / 16 : ℝ) ≤ a t ∧ a t ≤ 3 / 32 := fun t ht ↦ by
    have h1 : 0 < 32 * (1 + t) := by linarith
    have h2 : (1 : ℝ) / (32 * (1 + t)) ≤ 1 / 32 :=
      (div_le_div_iff₀ h1 (by norm_num)).mpr (by linarith)
    have h3 : (0 : ℝ) ≤ 1 / (32 * (1 + t)) := div_nonneg zero_le_one h1.le
    dsimp only [a]; constructor <;> linarith
  have hcoeff : IsHardyRogersCoeffs 2 a k k k k := fun t ht ↦ by
    rcases ha_b t ht with ⟨ha1, ha2⟩
    refine ⟨by linarith, by linarith, by norm_num [k], by norm_num [k], by norm_num [k],
      by norm_num [k], by norm_num [k], by norm_num [k], by norm_num [k], by norm_num [k], ?_⟩
    dsimp only [k]; rw [min_self]; linarith
  have hunif : ∃ γbar < 1, ∀ t ≥ 0, hardyRogersRatio 2 a k k k k t ≤ γbar := by
    refine ⟨9 / 26, by norm_num, fun t ht ↦ ?_⟩
    rcases ha_b t ht with ⟨_, ha2⟩
    rw [hardyRogersRatio_def]; simp only [le_refl, ↓reduceIte, k]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have haef : ∀ t ≥ 0, a t + k t + k t < 1 := fun t ht ↦ by
    rcases ha_b t ht with ⟨_, ha2⟩; dsimp only [k]; linarith
  have hineq : ∀ x y : ℝ,
      BMetric.sqDist (T^[2] x) (T^[2] y) ≤
        a (BMetric.sqDist x y) * BMetric.sqDist x y +
          k (BMetric.sqDist x y) * BMetric.sqDist x (T^[2] x) +
          k (BMetric.sqDist x y) * BMetric.sqDist y (T^[2] y) +
          k (BMetric.sqDist x y) * BMetric.sqDist x (T^[2] y) +
          k (BMetric.sqDist x y) * BMetric.sqDist y (T^[2] x) := fun x y ↦ by
    have hnn := hd.nonneg x y
    have ha1 := (ha_b _ hnn).1
    have hnn1 := hd.nonneg x (T^[2] x)
    have hnn2 := hd.nonneg y (T^[2] y)
    have hnn3 := hd.nonneg x (T^[2] y)
    have hnn4 := hd.nonneg y (T^[2] x)
    have heq : BMetric.sqDist (T^[2] x) (T^[2] y) = (1 / 16 : ℝ) * BMetric.sqDist x y := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        BMetric.sqDist_apply, T]
      ring
    dsimp only [k]
    nlinarith [heq]
  have hcont : ∀ (x : ℝ) (u : ℕ → ℝ), BMetric.ConvergesTo BMetric.sqDist u x →
      BMetric.ConvergesTo BMetric.sqDist (fun n ↦ T (u n)) (T x) := fun x u hu ↦ by
    have h := (BMetric.isLipschitzWith_sqDist_mul (2⁻¹ : ℝ)).convergesTo_comp hd.nonneg hu
    simpa only [T, div_eq_inv_mul] using h
  exact ⟨hcoeff, hunif, haef, hineq, hcont,
    existsUnique_fixedPt_single_iterate_hardyRogers hd BMetric.isComplete_sqDist hcoeff hunif haef
      (by norm_num : 1 ≤ 2) hineq (Or.inl hcont)⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_13286
