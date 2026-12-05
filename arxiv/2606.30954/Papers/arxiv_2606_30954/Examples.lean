module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mujahid Abbas, Alemayehu G. Negash, Meaza
   F. Bogale, "Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces",
   arXiv:2606.30954, https://arxiv.org/abs/2606.30954. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2606_30954.Definitions

import PaperLib.Topology.FixedPoint.Edelstein
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-!
# Concrete Finite and Identity Examples for MCPTs and Graphic Contractions

Formalization of the finite and identity examples and optimality remarks from
Abbas–Negash–Bogale (`arXiv:2606.30954`):

1. **Identity map (`ex:identity`)**: `id` on any $b$-metric space is a graphic contraction
   (`id_isGraphicContractionWith`, `id_isGraphicContraction`), whereas no iterate `id^[n]` is an
   MCPT whenever the space contains at least three pairwise distinct points (`not_isMCPT_id`,
   `not_isMCPT_iterate_id`).
2. **Three-point $s = 2$ $b$-metric MCPT that is not a graphic contraction (`ex:not_graphic`)**:
   `threePtBMetric` on `Fin 3` is a complete $b$-metric with $s = 2$ (failing $s = 1$), and
   `notGraphicMap` ($0 \mapsto 1 \mapsto 2 \mapsto 2$) is an MCPT with $q = 2 / 5$
   (`isMCPTWith_notGraphicMap`) but not a graphic contraction
   (`not_isGraphicContraction_notGraphicMap`).
3. **Optimality of the two-fixed-point upper bound (`rem:optimal_fixed`)**: `twoFixedMap`
   ($0 \mapsto 0$, $1 \mapsto 1$, $2 \mapsto 0$) on `(Fin 3, threePtBMetric)` is an MCPT with
   $q = 2 / 5$ possessing two distinct fixed points `{0, 1}` (`ncard_fixedPoints_twoFixedMap`).
4. **Three-point 2-cycle MCPT and parity of iterates (`ex:2cycle`, `ex:even_iterates`)**:
   `twoCycleMap` ($0 \mapsto 1 \mapsto 0$, $2 \mapsto 0$) on `(Fin 3, discreteThreeMetric)` is an
   MCPT with $q = 2 / 3$ (`isMCPTWith_twoCycleMap`) whose odd iterates fail to be graphic
   contractions (`not_isGraphicContraction_twoCycleMap_odd`) while every positive even iterate is
   a graphic contraction with constant $0$ (`isGraphicContractionWith_twoCycleMap_even`).

## Main declarations

- `Papers.arxiv_2606_30954.id_isGraphicContraction`,
  `Papers.arxiv_2606_30954.not_isMCPT_id`,
  `Papers.arxiv_2606_30954.not_isMCPT_iterate_id`.
- `Papers.arxiv_2606_30954.threePtBMetric`,
  `Papers.arxiv_2606_30954.isBMetric_two_threePtBMetric`,
  `Papers.arxiv_2606_30954.not_isBMetric_one_threePtBMetric`,
  `Papers.arxiv_2606_30954.isComplete_threePtBMetric`,
  `Papers.arxiv_2606_30954.notGraphicMap`,
  `Papers.arxiv_2606_30954.isMCPTWith_notGraphicMap`,
  `Papers.arxiv_2606_30954.not_isGraphicContraction_notGraphicMap`.
- `Papers.arxiv_2606_30954.twoFixedMap`,
  `Papers.arxiv_2606_30954.isMCPTWith_twoFixedMap`,
  `Papers.arxiv_2606_30954.ncard_fixedPoints_twoFixedMap`.
- `Papers.arxiv_2606_30954.discreteThreeMetric`,
  `Papers.arxiv_2606_30954.twoCycleMap`,
  `Papers.arxiv_2606_30954.isMCPTWith_twoCycleMap`,
  `Papers.arxiv_2606_30954.not_isGraphicContraction_twoCycleMap_odd`,
  `Papers.arxiv_2606_30954.isGraphicContractionWith_twoCycleMap_even`.

## Source correspondence

- `\label{ex:identity}`: `id_isGraphicContractionWith`, `id_isGraphicContraction`,
  `not_isMCPT_id`, `not_isMCPT_iterate_id`.
- `\label{ex:not_graphic}`: `threePtBMetric`, `isBMetric_two_threePtBMetric`,
  `not_isBMetric_one_threePtBMetric`, `isComplete_threePtBMetric`, `notGraphicMap`,
  `isMCPTWith_notGraphicMap`, `not_isGraphicContraction_notGraphicMap`.
- `\label{rem:optimal_fixed}`: `twoFixedMap`, `isMCPTWith_twoFixedMap`,
  `fixedPoints_twoFixedMap`, `ncard_fixedPoints_twoFixedMap`.
- `\label{ex:2cycle}` and `\label{ex:even_iterates}`: `discreteThreeMetric`,
  `isBMetric_one_discreteThreeMetric`, `isComplete_discreteThreeMetric`, `twoCycleMap`,
  `isMCPTWith_twoCycleMap`, `minimalPeriod_twoCycleMap_zero`, `minimalPeriod_twoCycleMap_one`,
  `not_isGraphicContraction_twoCycleMap_odd`, `isGraphicContractionWith_twoCycleMap_even`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_30954

open BMetric Function Set

/-! ### Example 1: Identity Mapping (`ex:identity`) -/

section IdentityExample

variable {X : Type*}

/-- On any $b$-metric space $(X, d)$, the identity map is a graphic contraction with every
parameter $q \in [0, 1)$. -/
theorem id_isGraphicContractionWith {s q : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : IsGraphicContractionWith d q id := by
  refine ⟨hq0, hq1, fun x ↦ ?_⟩
  simp [hd.self x]

/-- On any $b$-metric space $(X, d)$, the identity map is a graphic contraction. -/
theorem id_isGraphicContraction {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    IsGraphicContraction d id :=
  ⟨0, id_isGraphicContractionWith hd le_rfl zero_lt_one⟩

/-- On any $b$-metric space containing three pairwise distinct points, the identity map is not
an MCPT. -/
theorem not_isMCPT_id {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (h3 : ∃ x y z : X, x ≠ y ∧ y ≠ z ∧ x ≠ z) : ¬ IsMCPT d id := by
  rintro ⟨q, _, hq1, hbound⟩
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := h3
  have hle := hbound hxy hyz hxz
  simp only [id_eq] at hle
  have hpos : 0 < bTrianglePerimeter d x y z := bTrianglePerimeter_pos_of_ne_left hd hxy
  nlinarith

/-- On any $b$-metric space containing three pairwise distinct points, no iterate `id^[n]` is an
MCPT. -/
theorem not_isMCPT_iterate_id {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (h3 : ∃ x y z : X, x ≠ y ∧ y ≠ z ∧ x ≠ z) (n : ℕ) : ¬ IsMCPT d (id^[n]) := by
  rw [Function.iterate_id]
  exact not_isMCPT_id hd h3

end IdentityExample

/-! ### Example 2: Three-Point $s = 2$ MCPT That Is Not Graphic (`ex:not_graphic`) -/

section NotGraphicExample

/-- The three-point $b$-metric on `Fin 3` with $d(0, 2) = d(2, 0) = 3$ and
$d(0, 1) = d(1, 0) = d(1, 2) = d(2, 1) = 1$. -/
def threePtBMetric (x y : Fin 3) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 3
  else 1

/-- Definitional unfolding of `threePtBMetric`. -/
lemma threePtBMetric_def (x y : Fin 3) :
    threePtBMetric x y =
      if x = y then 0
      else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 3
      else 1 := rfl

/-- `threePtBMetric` is a $b$-metric on `Fin 3` with constant $s = 2$. -/
theorem isBMetric_two_threePtBMetric : IsBMetric 2 threePtBMetric := by
  refine isBMetric_iff.mpr ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [threePtBMetric_def]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [threePtBMetric_def]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [threePtBMetric_def]
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [threePtBMetric_def] <;> norm_num

/-- `threePtBMetric` violates the standard triangle inequality ($s = 1$) since
$d(0, 2) = 3 > 1 + 1 = d(0, 1) + d(1, 2)$. -/
theorem not_isBMetric_one_threePtBMetric : ¬ IsBMetric 1 threePtBMetric := by
  intro h
  have htri := h.triangle 0 2 1
  simp [threePtBMetric_def] at htri
  norm_num at htri

/-- `(Fin 3, threePtBMetric)` is a complete $b$-metric space (every Cauchy sequence is eventually
constant). -/
theorem isComplete_threePtBMetric : IsComplete threePtBMetric := by
  intro u hu
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  have hev : ∀ n ≥ N, u n = u N := by
    intro n hn
    have hlt := hN n hn N le_rfl
    generalize u n = a, u N = b at hlt ⊢
    fin_cases a <;> fin_cases b <;> simp_all [threePtBMetric_def]
  refine ⟨u N, ?_⟩
  rw [convergesTo_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  simp [hev n hn, threePtBMetric_def]

/-- The self-map $f : \mathrm{Fin}\ 3 \to \mathrm{Fin}\ 3$ sending $0 \mapsto 1$, $1 \mapsto 2$,
$2 \mapsto 2$. -/
def notGraphicMap : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 2

/-- Definitional unfolding of `notGraphicMap`. -/
lemma notGraphicMap_def (x : Fin 3) :
    notGraphicMap x = match x with | 0 => 1 | 1 => 2 | 2 => 2 := by
  fin_cases x <;> rfl

/-- `notGraphicMap` is an MCPT on `(Fin 3, threePtBMetric)` with constant $q = 2 / 5$. -/
theorem isMCPTWith_notGraphicMap :
    IsMCPTWith threePtBMetric (2 / 5) notGraphicMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [bTrianglePerimeter_apply, threePtBMetric_def, notGraphicMap_def] <;>
    norm_num

/-- `notGraphicMap` is not a graphic contraction on `(Fin 3, threePtBMetric)` since
$d(f(0), f^2(0)) = d(1, 2) = 1 = d(0, 1) = d(0, f(0))$. -/
theorem not_isGraphicContraction_notGraphicMap :
    ¬ IsGraphicContraction threePtBMetric notGraphicMap := by
  rintro ⟨q, _, hq1, hbound⟩
  have h0 := hbound 0
  simp [threePtBMetric_def, notGraphicMap_def] at h0
  linarith

/-! ### Remark on Optimal Fixed-Point Cardinality (`rem:optimal_fixed`) -/

/-- The self-map $g : \mathrm{Fin}\ 3 \to \mathrm{Fin}\ 3$ sending $0 \mapsto 0$, $1 \mapsto 1$,
$2 \mapsto 0$, illustrating an MCPT on `(Fin 3, threePtBMetric)` with two distinct fixed points. -/
def twoFixedMap : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0

/-- Definitional unfolding of `twoFixedMap`. -/
lemma twoFixedMap_def (x : Fin 3) :
    twoFixedMap x = match x with | 0 => 0 | 1 => 1 | 2 => 0 := by
  fin_cases x <;> rfl

/-- `twoFixedMap` is an MCPT on `(Fin 3, threePtBMetric)` with constant $q = 2 / 5$. -/
theorem isMCPTWith_twoFixedMap : IsMCPTWith threePtBMetric (2 / 5) twoFixedMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [bTrianglePerimeter_apply, threePtBMetric_def, twoFixedMap_def] <;>
    norm_num

/-- The fixed-point set of `twoFixedMap` is `{0, 1}`. -/
theorem fixedPoints_twoFixedMap : fixedPoints twoFixedMap = {0, 1} := by
  ext x
  fin_cases x <;> simp [IsFixedPt, twoFixedMap_def]

/-- `twoFixedMap` has exact fixed-point cardinality $2$, showing sharpness of the upper bound
$|\mathrm{Fix}(f)| \le 2$. -/
theorem ncard_fixedPoints_twoFixedMap : (fixedPoints twoFixedMap).ncard = 2 := by
  rw [fixedPoints_twoFixedMap, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]

end NotGraphicExample

/-! ### Examples 3 & 4: 2-Cycle MCPT and Odd vs Even Iterates (`ex:2cycle`, `ex:even_iterates`) -/

section TwoCycleExample

/-- The discrete metric on `Fin 3` ($d(x, y) = 0$ if $x = y$, $1$ otherwise). -/
def discreteThreeMetric (x y : Fin 3) : ℝ :=
  if x = y then 0 else 1

/-- Definitional unfolding of `discreteThreeMetric`. -/
lemma discreteThreeMetric_def (x y : Fin 3) :
    discreteThreeMetric x y = if x = y then 0 else 1 := rfl

/-- `discreteThreeMetric` is a metric (`IsBMetric 1`) on `Fin 3`. -/
theorem isBMetric_one_discreteThreeMetric : IsBMetric 1 discreteThreeMetric := by
  refine isBMetric_one_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [discreteThreeMetric_def]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [discreteThreeMetric_def]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [discreteThreeMetric_def]
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [discreteThreeMetric_def]

/-- `(Fin 3, discreteThreeMetric)` is a complete $b$-metric space. -/
theorem isComplete_discreteThreeMetric : IsComplete discreteThreeMetric := by
  intro u hu
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  have hev : ∀ n ≥ N, u n = u N := by
    intro n hn
    have hlt := hN n hn N le_rfl
    generalize u n = a, u N = b at hlt ⊢
    fin_cases a <;> fin_cases b <;> simp_all [discreteThreeMetric_def]
  refine ⟨u N, ?_⟩
  rw [convergesTo_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  simp [hev n hn, discreteThreeMetric_def]

/-- The 2-cycle self-map $f : \mathrm{Fin}\ 3 \to \mathrm{Fin}\ 3$ sending $0 \mapsto 1$,
$1 \mapsto 0$, $2 \mapsto 0$. -/
def twoCycleMap : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- Definitional unfolding of `twoCycleMap`. -/
lemma twoCycleMap_def (x : Fin 3) :
    twoCycleMap x = match x with | 0 => 1 | 1 => 0 | 2 => 0 := by
  fin_cases x <;> rfl

/-- `twoCycleMap` is an MCPT on `(Fin 3, discreteThreeMetric)` with constant $q = 2 / 3$. -/
theorem isMCPTWith_twoCycleMap : IsMCPTWith discreteThreeMetric (2 / 3) twoCycleMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [bTrianglePerimeter_apply, discreteThreeMetric_def, twoCycleMap_def] <;>
    norm_num

/-- Point `0` has prime period $2$ under `twoCycleMap`. -/
theorem minimalPeriod_twoCycleMap_zero : minimalPeriod twoCycleMap 0 = 2 := by
  rw [Function.minimalPeriod_eq_two_iff]
  decide

/-- Point `1` has prime period $2$ under `twoCycleMap`. -/
theorem minimalPeriod_twoCycleMap_one : minimalPeriod twoCycleMap 1 = 2 := by
  rw [Function.minimalPeriod_eq_two_iff]
  decide

private lemma twoCycleMap_iterate_two : twoCycleMap^[2] = fun x : Fin 3 ↦
    match x with | 0 => 0 | 1 => 1 | 2 => 1 := by
  ext x
  fin_cases x <;> decide

private lemma twoCycleMap_iterate_two_mul {n : ℕ} (hn : 0 < n) :
    twoCycleMap^[2 * n] = fun x : Fin 3 ↦ match x with | 0 => 0 | 1 => 1 | 2 => 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero =>
      simpa using twoCycleMap_iterate_two
  | succ k ih =>
      have hidx : 2 * (k + 1 + 1) = 2 + 2 * (k + 1) := by ring
      rw [hidx, Function.iterate_add, Function.comp_def, ih, twoCycleMap_iterate_two]
      ext x
      fin_cases x <;> decide

private lemma twoCycleMap_iterate_two_mul_add_one (n : ℕ) :
    twoCycleMap^[2 * n + 1] = twoCycleMap := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [add_comm, Function.iterate_add, Function.comp_def, twoCycleMap_iterate_two_mul hn]
    ext x
    fin_cases x <;> decide

/-- No odd iterate $f^{2n + 1}$ of `twoCycleMap` is a graphic contraction on
`(Fin 3, discreteThreeMetric)`. -/
theorem not_isGraphicContraction_twoCycleMap_odd (n : ℕ) :
    ¬ IsGraphicContraction discreteThreeMetric (twoCycleMap^[2 * n + 1]) := by
  rintro ⟨lam, _, hlam1, hbound⟩
  have h0 := hbound 0
  rw [twoCycleMap_iterate_two_mul_add_one n] at h0
  simp [discreteThreeMetric_def, twoCycleMap_def] at h0
  linarith

/-- Every positive even iterate $f^{2n}$ ($n \ge 1$) of `twoCycleMap` is a graphic contraction on
`(Fin 3, discreteThreeMetric)` with contraction constant $0$. -/
theorem isGraphicContractionWith_twoCycleMap_even {n : ℕ} (hn : 0 < n) :
    IsGraphicContractionWith discreteThreeMetric 0 (twoCycleMap^[2 * n]) := by
  refine ⟨le_rfl, zero_lt_one, fun x ↦ ?_⟩
  rw [twoCycleMap_iterate_two_mul hn]
  fin_cases x <;> simp [discreteThreeMetric_def]

end TwoCycleExample

end Papers.arxiv_2606_30954
