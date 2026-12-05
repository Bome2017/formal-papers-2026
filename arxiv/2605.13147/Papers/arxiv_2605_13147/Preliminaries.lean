module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, "On fixed point results in
   metric spaces for large triangle-perimeter contractions", arXiv:2605.13147,
   https://arxiv.org/abs/2605.13147v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.TrianglePerimeter
public import Mathlib.Topology.Instances.Nat

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Preliminaries on Large Contractions and Large Triangle-Perimeter Contractions

Formalization under standard Lean axioms of the preliminary definitions, fixed-point theorems,
structural remarks, hierarchy bridges, and concrete metric examples from Section 2 of Ovidiu
Popescu, *"On fixed point results in metric spaces for large triangle-perimeter contractions"*
(`arXiv:2605.13147v1`).

## Main declarations

- `Papers.arxiv_2605_13147.exists_three_pairwise_ne_of_three_le_card`,
  `Papers.arxiv_2605_13147.nonempty_of_three_le_card`: cardinality bridges for the standing
  three-point condition `3 ≤ ENat.card X`.
- `Papers.arxiv_2605_13147.IsLargeContraction`,
  `Papers.arxiv_2605_13147.isLargeContraction_of_forall_pos_exists_delta`,
  `Papers.arxiv_2605_13147.isLargeContraction_iff_forall_pos_exists_delta`,
  `Papers.arxiv_2605_13147.IsLargeContraction.of_contractingWith`,
  `Papers.arxiv_2605_13147.IsLargeContraction.cauchySeq_iterate_of_bdd_orbit`,
  `Papers.arxiv_2605_13147.IsLargeContraction.tendsto_iterate_of_bdd_orbit`,
  `Papers.arxiv_2605_13147.IsLargeContraction.existsUnique_isFixedPt_of_bdd_orbit`: Burton's
  large contractions, redundancy of strict contractivity on metric spaces, and Burton's bounded-
  orbit fixed-point theorem.
- `Papers.arxiv_2605_13147.petrov_exists_isFixedPt_and_ncard_le_two`,
  `Papers.arxiv_2605_13147.petrov_exists_isFixedPt_and_encard_le_two`,
  `Papers.arxiv_2605_13147.not_exists_isTrianglePerimeterContraction_forall_iterate_two_ne`:
  Petrov's fixed-point theorem on complete metric spaces with `3 ≤ ENat.card X` and refutation of
  the literal parenthetical condition `∀ x, T^[2] x ≠ x`.
- `IsLargeTrianglePerimeterContraction`, `div_three_le_max_dist`,
  `isLargeTrianglePerimeterContraction_of_forall_pos_exists_delta`,
  `isLargeTrianglePerimeterContraction_iff_forall_pos_exists_delta`,
  `IsLargeContraction.isLargeTrianglePerimeterContraction`,
  `IsTrianglePerimeterContractionWith.isLargeTrianglePerimeterContraction`,
  `isLargeTrianglePerimeterContraction_of_isTrianglePerimeterContraction`,
  `isLargeContraction_of_unrestricted_max_dist_bound` (in `Papers.arxiv_2605_13147`): large
  triangle-perimeter contractions, redundancy of condition (i), inclusion of both Burton's large
  contractions and Petrov's uniform triangle-perimeter contractions, and collapse to Burton's
  class if pairwise distinctness is omitted in condition (ii).
- `Papers.arxiv_2605_13147.mesmouliIcoMap`,
  `Papers.arxiv_2605_13147.isLargeContraction_mesmouliIcoMap`,
  `Papers.arxiv_2605_13147.isLargeTrianglePerimeterContraction_mesmouliIcoMap`,
  `Papers.arxiv_2605_13147.not_isTrianglePerimeterContraction_mesmouliIcoMap`: analysis of
  $T(x) = x / (1 + x)$ on $[0, 1)$.
- `Papers.arxiv_2605_13147.natHalfFloorMap`,
  `Papers.arxiv_2605_13147.not_isLargeContraction_natHalfFloorMap`,
  `Papers.arxiv_2605_13147.isTrianglePerimeterContractionWith_natHalfFloorMap`,
  `Papers.arxiv_2605_13147.isTrianglePerimeterContraction_natHalfFloorMap`,
  `Papers.arxiv_2605_13147.isLargeTrianglePerimeterContraction_natHalfFloorMap`: analysis of
  $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$.

## Source correspondence

- Source file: `Large_triangles.tex` (`arXiv:2605.13147v1`),
  Section 2 (lines 102–199).
- Definition 2.1 (lines 108–118): `IsLargeContraction`, `isLargeContraction_def`,
  `isLargeContraction_iff`, and basic nonexpansive/uniqueness projections.
- Theorem 2.1 (lines 120–124): `IsLargeContraction.cauchySeq_iterate_of_bdd_orbit`,
  `IsLargeContraction.tendsto_iterate_of_bdd_orbit`,
  `IsLargeContraction.existsUnique_isFixedPt_of_bdd_orbit`.
- Remark 2.1 (lines 126–128): `isLargeContraction_of_forall_pos_exists_delta`,
  `isLargeContraction_iff_forall_pos_exists_delta`.
- Definition 2.2 (lines 130–136): reused directly via `trianglePerimeter`,
  `IsTrianglePerimeterContractionWith`, and `IsTrianglePerimeterContraction` from
  `PaperLib.Topology.FixedPoint.TrianglePerimeter`.
- Theorem 2.2 (lines 139–141): `petrov_exists_isFixedPt_and_ncard_le_two`,
  `petrov_exists_isFixedPt_and_encard_le_two`, and parenthetical witness
  `not_exists_isTrianglePerimeterContraction_forall_iterate_two_ne`.
- Definition 2.3 (`\label{largeP}`, lines 145–155) and Remark 2.2 (lines 157–159):
  `IsLargeTrianglePerimeterContraction`, `div_three_le_max_dist`,
  `isLargeTrianglePerimeterContraction_of_forall_pos_exists_delta`,
  `isLargeTrianglePerimeterContraction_iff_forall_pos_exists_delta`,
  `IsLargeContraction.isLargeTrianglePerimeterContraction`,
  `IsTrianglePerimeterContractionWith.isLargeTrianglePerimeterContraction`,
  `isLargeTrianglePerimeterContraction_of_isTrianglePerimeterContraction`, and
  `isLargeContraction_of_unrestricted_max_dist_bound`.
- Note on Theorem 2.3 (lines 163–167): quoted false theorem of Mesmouli et al. (2026), refuted in
  Section 3 (`Papers/arxiv_2605_13147/MainResult.lean`).
- Example 2.1 (`\label{Ex2.1}`, lines 169–172) and Remark 2.3 (lines 174–178):
  `three_le_card_Ico_zero_one`, `mesmouliIcoMap`, `dist_mesmouliIcoMap_eq`,
  `dist_mesmouliIcoMap_le_div_one_add`, `isLargeContraction_mesmouliIcoMap`,
  `isLargeTrianglePerimeterContraction_mesmouliIcoMap`,
  `not_isTrianglePerimeterContraction_mesmouliIcoMap`.
- Example 2.2 (`\label{Ex2.2}`, lines 180–183) and Remark 2.4 (lines 185–198):
  `three_le_card_nat`, `natHalfFloorMap`, `coe_natHalfFloorMap_eq_floor`,
  `dist_natHalfFloorMap_two_one`, `not_isLargeContraction_natHalfFloorMap`,
  `isTrianglePerimeterContractionWith_natHalfFloorMap`,
  `isTrianglePerimeterContraction_natHalfFloorMap`,
  `isLargeTrianglePerimeterContraction_natHalfFloorMap`.

## Formalization Notes

1. **Theorem 2.2 parenthetical gloss (`arXiv:2605.13147v1`, line 140)**: The parenthetical
   explanation `(i.e. T^2 x ≠ x, for every x ∈ X)` of having no periodic points of prime period $2$
   also rules out fixed points ($Tp = p \implies T^2 p = p$). On any complete metric space with
   $|X| \ge 3$, no triangle-perimeter contraction can satisfy $\forall x, T^{[2]}(x) \ne x$, as
   certified by `not_exists_isTrianglePerimeterContraction_forall_iterate_two_ne`. Theorem 2.2 is
   formalized in `petrov_exists_isFixedPt_and_ncard_le_two` using prime-period-$2$ exclusion
   `∀ x, Function.minimalPeriod T x ≠ 2`.
2. **Definition 2.3 clauses (i) and (ii) (`arXiv:2605.13147v1`, lines 148–153)**: Clause (i) writes
   $P(Tx, Ty, Tz) \le \alpha P(x, y, z)$ with an unquantified symbol $\alpha$, whereas Remark 2.2
   (line 158) and all uses in Section 3 state strict pairwise-distinct perimeter decrease
   $P(Tx, Ty, Tz) < P(x, y, z)$. In addition, clause (ii) leaves tacit the requirement that
   $x, y, z$ be pairwise distinct; omitting pairwise distinctness forces $T$ to be a Burton large
   contraction upon setting $z = y$ (`isLargeContraction_of_unrestricted_max_dist_bound`).
3. **Example 2.2 (`arXiv:2605.13147v1`, lines 180–183)**: Example 2.2 restates the claim from
   Mesmouli et al. (2026) that $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$ fails Petrov's
   uniform condition; Remark 2.4 (lines 188–197) immediately disproves that claim with contraction
   constant $3 / 4$, formalized in `isTrianglePerimeterContractionWith_natHalfFloorMap`.
-/

@[expose] public section

namespace Papers.arxiv_2605_13147

open Set Filter Function
open scoped Topology NNReal

/-! ### Three-point cardinality bridges -/

/-- A type $X$ satisfies `3 ≤ ENat.card X` if and only if it contains three pairwise distinct
elements $x, y, z$. -/
theorem exists_three_pairwise_ne_of_three_le_card {X : Type*} :
    3 ≤ ENat.card X ↔ ∃ x y z : X, x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  rw [← Set.encard_univ]
  constructor
  · intro hcard
    by_contra hno
    push Not at hno
    have hle : (Set.univ : Set X).encard ≤ 2 :=
      encard_le_two_of_forall_eq_or_eq_or_eq fun x y z _ _ _ ↦ by
        by_cases hxy : x = y
        · exact Or.inl hxy
        · by_cases hyz : y = z
          · exact Or.inr (Or.inl hyz)
          · exact Or.inr (Or.inr (hno x y z hxy hyz))
    have hlt : (Set.univ : Set X).encard < 3 :=
      hle.trans_lt (by decide : (2 : ℕ∞) < 3)
    exact not_le_of_gt hlt hcard
  · rintro ⟨x, y, z, hxy, hyz, hxz⟩
    have hx_not_mem : x ∉ ({y, z} : Set X) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hxy, hxz⟩
    have hpair : ({y, z} : Set X).encard = 2 := Set.encard_pair hyz
    have htriple : ({x, y, z} : Set X).encard = 3 := by
      rw [Set.encard_insert_of_notMem hx_not_mem, hpair]
      rfl
    rw [← htriple]
    exact Set.encard_le_encard (Set.subset_univ _)

/-- Every type satisfying `3 ≤ ENat.card X` is nonempty. -/
theorem nonempty_of_three_le_card {X : Type*} (hcard : 3 ≤ ENat.card X) : Nonempty X := by
  obtain ⟨x, _, _, _⟩ := exists_three_pairwise_ne_of_three_le_card.mp hcard
  exact ⟨x⟩

/-! ### Burton's large contractions -/

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *large contraction* in the sense of
Burton (1996) if it is strictly contractive on distinct points ($d(Tx, Ty) < d(x, y)$ for $x \ne y$)
and for every $\varepsilon > 0$ there exists $\delta \in (0, 1)$ such that $d(x, y) \ge \varepsilon$
implies $d(Tx, Ty) \le \delta \, d(x, y)$. -/
def IsLargeContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  (∀ ⦃x y : X⦄, x ≠ y → dist (T x) (T y) < dist x y) ∧
    ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y : X⦄, ε ≤ dist x y → dist (T x) (T y) ≤ δ * dist x y

/-- Explicit definitional unfolding of `IsLargeContraction`. -/
lemma isLargeContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsLargeContraction T =
      ((∀ ⦃x y : X⦄, x ≠ y → dist (T x) (T y) < dist x y) ∧
        ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
          ∀ ⦃x y : X⦄, ε ≤ dist x y → dist (T x) (T y) ≤ δ * dist x y) :=
  rfl

/-- Equivalence characterization of `IsLargeContraction`. -/
@[simp, grind =]
lemma isLargeContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsLargeContraction T ↔
      (∀ ⦃x y : X⦄, x ≠ y → dist (T x) (T y) < dist x y) ∧
        ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
          ∀ ⦃x y : X⦄, ε ≤ dist x y → dist (T x) (T y) ≤ δ * dist x y :=
  Iff.rfl

/-- On a metric space, the uniform away-from-zero contraction condition alone implies strict
contractivity on distinct points and hence `IsLargeContraction`. -/
theorem isLargeContraction_of_forall_pos_exists_delta {X : Type*} [MetricSpace X] {T : X → X}
    (h : ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y : X⦄, ε ≤ dist x y → dist (T x) (T y) ≤ δ * dist x y) :
    IsLargeContraction T := by
  refine ⟨fun x y hxy ↦ ?_, h⟩
  have hd : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨δ, _, hδ₁, hbound⟩ := h (dist x y) hd
  calc dist (T x) (T y) ≤ δ * dist x y := hbound le_rfl
    _ < 1 * dist x y := mul_lt_mul_of_pos_right hδ₁ hd
    _ = dist x y := one_mul _

/-- On a metric space, `IsLargeContraction T` is equivalent to its second condition alone. -/
theorem isLargeContraction_iff_forall_pos_exists_delta {X : Type*} [MetricSpace X] {T : X → X} :
    IsLargeContraction T ↔
      ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ ⦃x y : X⦄, ε ≤ dist x y → dist (T x) (T y) ≤ δ * dist x y :=
  ⟨fun hT ↦ hT.2, isLargeContraction_of_forall_pos_exists_delta⟩

namespace IsLargeContraction

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- Every large contraction is Edelstein contractive ($d(Tx, Ty) < d(x, y)$ for $x \ne y$). -/
theorem isEdelsteinContractive (hT : IsLargeContraction T) : IsEdelsteinContractive T :=
  hT.1

/-- Strict distance contraction $d(Tx, Ty) < d(x, y)$ for distinct points $x \ne y$. -/
theorem dist_lt (hT : IsLargeContraction T) {x y : X} (hxy : x ≠ y) :
    dist (T x) (T y) < dist x y :=
  hT.1 hxy

/-- Every large contraction is nonexpansive: $d(Tx, Ty) \le d(x, y)$ for all $x, y \in X$. -/
theorem dist_le (hT : IsLargeContraction T) (x y : X) :
    dist (T x) (T y) ≤ dist x y :=
  hT.isEdelsteinContractive.dist_le x y

/-- Every large contraction is $1$-Lipschitz. -/
theorem lipschitzWith_one (hT : IsLargeContraction T) : LipschitzWith 1 T :=
  hT.isEdelsteinContractive.lipschitzWith_one

/-- Every large contraction is uniformly continuous. -/
theorem uniformContinuous (hT : IsLargeContraction T) : UniformContinuous T :=
  hT.isEdelsteinContractive.uniformContinuous

/-- Every large contraction is continuous. -/
theorem continuous (hT : IsLargeContraction T) : Continuous T :=
  hT.isEdelsteinContractive.continuous

/-- Extraction of the contraction factor $\delta \in (0, 1)$ at separation threshold
$\varepsilon > 0$. -/
theorem exists_delta (hT : IsLargeContraction T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y : X⦄, ε ≤ dist x y → dist (T x) (T y) ≤ δ * dist x y :=
  hT.2 ε hε

/-- A large contraction has at most one fixed point. -/
theorem eq_of_isFixedPt (hT : IsLargeContraction T) {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : x = y :=
  hT.isEdelsteinContractive.eq_of_isFixedPt hx hy

/-- The set of fixed points of a large contraction is a subsingleton. -/
theorem subsingleton_fixedPoints (hT : IsLargeContraction T) :
    (fixedPoints T).Subsingleton :=
  hT.isEdelsteinContractive.subsingleton_fixedPoints

private lemma dist_iterate_add_le_pow_mul (hT : IsLargeContraction T) {ε δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hbound : ∀ ⦃x y : X⦄, ε ≤ dist x y → dist (T x) (T y) ≤ δ * dist x y)
    (x₀ : X) (d : ℕ) :
    ∀ k : ℕ, ε ≤ dist (T^[d + k] x₀) (T^[k] x₀) →
      dist (T^[d + k] x₀) (T^[k] x₀) ≤ δ ^ k * dist (T^[d] x₀) x₀
  | 0, _ => by simp
  | k + 1, hε_succ => by
    have hstep_eq : dist (T^[d + (k + 1)] x₀) (T^[k + 1] x₀) =
        dist (T (T^[d + k] x₀)) (T (T^[k] x₀)) := by
      rw [← Nat.add_assoc, iterate_succ_apply', iterate_succ_apply']
    have hprev_ge : ε ≤ dist (T^[d + k] x₀) (T^[k] x₀) := by
      rw [hstep_eq] at hε_succ
      exact hε_succ.trans (hT.dist_le (T^[d + k] x₀) (T^[k] x₀))
    have hih : dist (T^[d + k] x₀) (T^[k] x₀) ≤ δ ^ k * dist (T^[d] x₀) x₀ :=
      dist_iterate_add_le_pow_mul hT hδ₀ hbound x₀ d k hprev_ge
    calc dist (T^[d + (k + 1)] x₀) (T^[k + 1] x₀)
        = dist (T (T^[d + k] x₀)) (T (T^[k] x₀)) := hstep_eq
      _ ≤ δ * dist (T^[d + k] x₀) (T^[k] x₀) := hbound hprev_ge
      _ ≤ δ * (δ ^ k * dist (T^[d] x₀) x₀) := mul_le_mul_of_nonneg_left hih hδ₀
      _ = δ ^ (k + 1) * dist (T^[d] x₀) x₀ := by rw [pow_succ', mul_assoc]

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- Every Banach contraction (`ContractingWith K T`) on a metric space is a large contraction. -/
theorem of_contractingWith {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T) :
    IsLargeContraction T := by
  refine isLargeContraction_of_forall_pos_exists_delta fun _ _ ↦ ?_
  refine ⟨max (K : ℝ) (1 / 2), ?_, max_lt (NNReal.coe_lt_one.mpr hT.1) (by norm_num),
    fun x y _ ↦ ?_⟩
  · exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right (K : ℝ) (1 / 2))
  · exact (hT.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left (K : ℝ) (1 / 2)) dist_nonneg)

/-- If a Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ of a large contraction on a metric space stays
within distance $L > 0$ of $x_0$ for all $n \ge 1$, then $(T^{[n]}(x_0))_{n \ge 0}$ is a Cauchy
sequence. -/
theorem cauchySeq_iterate_of_bdd_orbit {T : X → X} (hT : IsLargeContraction T) {x₀ : X} {L : ℝ}
    (hL : 0 < L) (hbdd : ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  by_contra hnot
  rw [Metric.cauchySeq_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  obtain ⟨δ, hδ₀, hδ₁, hbound⟩ := hT.exists_delta hε
  have hpow : Tendsto (fun k : ℕ ↦ δ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀.le hδ₁
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow (ε / L) (div_pos hε hL)
  obtain ⟨m, hmN, n, hnN, hmn⟩ := hfar N
  have hne : m ≠ n := by
    rintro rfl
    rw [dist_self] at hmn
    linarith
  let n' : ℕ := min m n
  let m' : ℕ := max m n
  have hn'N : N ≤ n' := le_min hmN hnN
  have hlt : n' < m' := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simpa only [n', m', min_eq_left hlt.le, max_eq_right hlt.le] using hlt
    · simpa only [n', m', min_eq_right hgt.le, max_eq_left hgt.le] using hgt
  have hdist_eq : dist (T^[m'] x₀) (T^[n'] x₀) = dist (T^[m] x₀) (T^[n] x₀) := by
    rcases le_total m n with hle | hge
    · simp only [n', m', min_eq_left hle, max_eq_right hle, dist_comm]
    · simp only [n', m', min_eq_right hge, max_eq_left hge]
  let d : ℕ := m' - n'
  have hd_ge : 1 ≤ d := by omega
  have hdn' : d + n' = m' := Nat.sub_add_cancel hlt.le
  have hε_dn' : ε ≤ dist (T^[d + n'] x₀) (T^[n'] x₀) := by
    rw [hdn', hdist_eq]
    exact hmn
  have hiter_le : dist (T^[d + n'] x₀) (T^[n'] x₀) ≤ δ ^ n' * dist (T^[d] x₀) x₀ :=
    hT.dist_iterate_add_le_pow_mul hδ₀.le hbound x₀ d n' hε_dn'
  have hd_bdd : dist (T^[d] x₀) x₀ ≤ L := by
    rw [dist_comm]
    exact hbdd d hd_ge
  have hδn'_lt : δ ^ n' < ε / L := by
    have hdist_pow : dist (δ ^ n') 0 < ε / L := hN n' hn'N
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hδ₀ n')] using hdist_pow
  have hprod_lt : δ ^ n' * L < ε := (lt_div_iff₀ hL).mp hδn'_lt
  have hprod_ge : ε ≤ δ ^ n' * L :=
    hε_dn'.trans (hiter_le.trans (mul_le_mul_of_nonneg_left hd_bdd (pow_nonneg hδ₀.le n')))
  linarith

/-- On a complete metric space, any bounded Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ of a large
contraction converges to a fixed point of $T$. -/
theorem tendsto_iterate_of_bdd_orbit [CompleteSpace X] {T : X → X} (hT : IsLargeContraction T)
    {x₀ : X} (hbdd : ∃ L > 0, ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨L, hL, hL_bdd⟩ := hbdd
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate_of_bdd_orbit hL hL_bdd)
  exact ⟨p, hT.isEdelsteinContractive.isFixedPt_of_tendsto_subseq strictMono_id hp, hp⟩

/-- **Burton's Fixed-Point Theorem (1996)**: every large contraction on a complete metric space
admitting a bounded Picard orbit possesses a unique fixed point. -/
theorem existsUnique_isFixedPt_of_bdd_orbit [CompleteSpace X] {T : X → X}
    (hT : IsLargeContraction T)
    (hbdd : ∃ x₀ : X, ∃ L > 0, ∀ n ≥ 1, dist x₀ (T^[n] x₀) ≤ L) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀, hbdd₀⟩ := hbdd
  obtain ⟨p, hp, _⟩ := hT.tendsto_iterate_of_bdd_orbit hbdd₀
  exact ⟨p, hp, fun q hq ↦ hT.eq_of_isFixedPt hq hp⟩

end Metric

end IsLargeContraction

/-! ### Petrov's triangle-perimeter fixed-point theorem and period-two parenthetical witness -/

/-- **Petrov's Fixed-Point Theorem (2023)** (`encard` form): on a complete metric space $X$ with
`3 ≤ ENat.card X`, every triangle-perimeter contraction without periodic points of minimal period
$2$ has at least one and at most two fixed points (`(fixedPoints T).encard ≤ 2`). -/
theorem petrov_exists_isFixedPt_and_encard_le_two {X : Type*} [MetricSpace X] [CompleteSpace X]
    {T : X → X} (hcard : 3 ≤ ENat.card X) (hT : IsTrianglePerimeterContraction T)
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).encard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_card hcard
  exact ⟨hT.exists_isFixedPt hper, hT.encard_fixedPoints_le_two⟩

/-- **Petrov's Fixed-Point Theorem (2023)** (`ncard` form): on a complete metric space $X$ with
`3 ≤ ENat.card X`, every triangle-perimeter contraction without periodic points of minimal period
$2$ has a fixed point and satisfies `(fixedPoints T).ncard ≤ 2`. -/
theorem petrov_exists_isFixedPt_and_ncard_le_two {X : Type*} [MetricSpace X] [CompleteSpace X]
    {T : X → X} (hcard : 3 ≤ ENat.card X) (hT : IsTrianglePerimeterContraction T)
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).ncard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_card hcard
  exact ⟨hT.exists_isFixedPt hper, hT.ncard_fixedPoints_le_two⟩

/-- Witness showing that replacing prime-period-$2$ exclusion by the literal condition
`∀ x, T^[2] x ≠ x` makes Petrov's hypotheses vacuous: on any complete metric space with
`3 ≤ ENat.card X`, no triangle-perimeter contraction satisfies `∀ x, T^[2] x ≠ x`, because any
such map has no periodic points of minimal period $2$ and therefore admits a fixed point $p$ with
$T^{[2]}(p) = p$. -/
theorem not_exists_isTrianglePerimeterContraction_forall_iterate_two_ne
    {X : Type*} [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X) :
    ¬ ∃ T : X → X, IsTrianglePerimeterContraction T ∧ ∀ x : X, (T^[2]) x ≠ x := by
  rintro ⟨T, hT, hne2⟩
  have hper : ∀ x : X, minimalPeriod T x ≠ 2 := fun x hx ↦
    hne2 x (by
      simpa only [iterate_succ_apply', iterate_zero_apply] using
        (Function.minimalPeriod_eq_two_iff.mp hx).1)
  obtain ⟨⟨p, hp⟩, _⟩ := petrov_exists_isFixedPt_and_ncard_le_two hcard hT hper
  exact hne2 p (hp.iterate 2)

/-! ### Large triangle-perimeter contractions and hierarchy bridges -/

/-- One third of the triangle perimeter is bounded above by the maximum side length:
$p(x, y, z) / 3 \le \max\{d(x, y), d(y, z), d(x, z)\}$. -/
theorem div_three_le_max_dist {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    trianglePerimeter x y z / 3 ≤ max (dist x y) (max (dist y z) (dist x z)) := by
  have h1 : dist x y ≤ max (dist x y) (max (dist y z) (dist x z)) := le_max_left _ _
  have h2 : dist y z ≤ max (dist x y) (max (dist y z) (dist x z)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : dist x z ≤ max (dist x y) (max (dist y z) (dist x z)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [trianglePerimeter_def]
  linarith

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *large triangle-perimeter
contraction* if (i) $p(Tx, Ty, Tz) < p(x, y, z)$ for all pairwise distinct $x, y, z \in X$, and
(ii) for every $\varepsilon > 0$ there exists $\delta \in (0, 1)$ such that for all pairwise
distinct $x, y, z \in X$ with $\max\{d(x, y), d(y, z), d(x, z)\} \ge \varepsilon$, one has
$p(Tx, Ty, Tz) \le \delta \, p(x, y, z)$. -/
def IsLargeTrianglePerimeterContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  (∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      trianglePerimeter (T x) (T y) (T z) < trianglePerimeter x y z) ∧
    ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
        ε ≤ max (dist x y) (max (dist y z) (dist x z)) →
          trianglePerimeter (T x) (T y) (T z) ≤ δ * trianglePerimeter x y z

/-- Explicit definitional unfolding of `IsLargeTrianglePerimeterContraction`. -/
lemma isLargeTrianglePerimeterContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsLargeTrianglePerimeterContraction T =
      ((∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          trianglePerimeter (T x) (T y) (T z) < trianglePerimeter x y z) ∧
        ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
          ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
            ε ≤ max (dist x y) (max (dist y z) (dist x z)) →
              trianglePerimeter (T x) (T y) (T z) ≤ δ * trianglePerimeter x y z) :=
  rfl

/-- Equivalence characterization of `IsLargeTrianglePerimeterContraction`. -/
@[simp, grind =]
lemma isLargeTrianglePerimeterContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsLargeTrianglePerimeterContraction T ↔
      (∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          trianglePerimeter (T x) (T y) (T z) < trianglePerimeter x y z) ∧
        ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
          ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
            ε ≤ max (dist x y) (max (dist y z) (dist x z)) →
              trianglePerimeter (T x) (T y) (T z) ≤ δ * trianglePerimeter x y z :=
  Iff.rfl

namespace IsLargeTrianglePerimeterContraction

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- Strict triangle-perimeter decrease $p(Tx, Ty, Tz) < p(x, y, z)$ on pairwise distinct triples
$x, y, z \in X$. -/
theorem trianglePerimeter_lt (hT : IsLargeTrianglePerimeterContraction T) {x y z : X}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    trianglePerimeter (T x) (T y) (T z) < trianglePerimeter x y z :=
  hT.1 hxy hyz hxz

/-- Extraction of the perimeter contraction factor $\delta \in (0, 1)$ at maximum-side threshold
$\varepsilon > 0$. -/
theorem exists_delta (hT : IsLargeTrianglePerimeterContraction T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
        ε ≤ max (dist x y) (max (dist y z) (dist x z)) →
          trianglePerimeter (T x) (T y) (T z) ≤ δ * trianglePerimeter x y z :=
  hT.2 ε hε

end IsLargeTrianglePerimeterContraction

/-- On a metric space, condition (ii) of `IsLargeTrianglePerimeterContraction` alone implies strict
perimeter decrease on pairwise distinct triples and hence `IsLargeTrianglePerimeterContraction`. -/
theorem isLargeTrianglePerimeterContraction_of_forall_pos_exists_delta
    {X : Type*} [MetricSpace X] {T : X → X}
    (h : ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
        ε ≤ max (dist x y) (max (dist y z) (dist x z)) →
          trianglePerimeter (T x) (T y) (T z) ≤ δ * trianglePerimeter x y z) :
    IsLargeTrianglePerimeterContraction T := by
  refine ⟨fun x y z hxy hyz hxz ↦ ?_, h⟩
  let m : ℝ := max (dist x y) (max (dist y z) (dist x z))
  have hm : 0 < m := (dist_pos.mpr hxy).trans_le (le_max_left _ _)
  have hp : 0 < trianglePerimeter x y z := trianglePerimeter_pos_of_ne_left hxy
  obtain ⟨δ, _, hδ₁, hbound⟩ := h m hm
  calc trianglePerimeter (T x) (T y) (T z)
      ≤ δ * trianglePerimeter x y z := hbound hxy hyz hxz le_rfl
    _ < 1 * trianglePerimeter x y z := mul_lt_mul_of_pos_right hδ₁ hp
    _ = trianglePerimeter x y z := one_mul _

/-- On a metric space, `IsLargeTrianglePerimeterContraction T` is equivalent to condition (ii)
alone. -/
theorem isLargeTrianglePerimeterContraction_iff_forall_pos_exists_delta
    {X : Type*} [MetricSpace X] {T : X → X} :
    IsLargeTrianglePerimeterContraction T ↔
      ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          ε ≤ max (dist x y) (max (dist y z) (dist x z)) →
            trianglePerimeter (T x) (T y) (T z) ≤ δ * trianglePerimeter x y z :=
  ⟨fun hT _ hε ↦ hT.exists_delta hε, isLargeTrianglePerimeterContraction_of_forall_pos_exists_delta⟩

/-- Every Burton large contraction on a metric space is a large triangle-perimeter contraction: if
$T$ contracts distances $\ge \varepsilon$ by $\delta_0 \in (0, 1)$, then the largest side of any
triangle of maximum side $\ge \varepsilon$ has length at least $\max\{\varepsilon, p(x, y, z) / 3\}$
and contracts by $\delta_0$, while the other two sides are nonexpansive, giving perimeter factor
$(2 + \delta_0) / 3 \in (0, 1)$. -/
theorem IsLargeContraction.isLargeTrianglePerimeterContraction {X : Type*} [MetricSpace X]
    {T : X → X} (hT : IsLargeContraction T) : IsLargeTrianglePerimeterContraction T := by
  refine isLargeTrianglePerimeterContraction_of_forall_pos_exists_delta fun ε hε ↦ ?_
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hδ₀_bound⟩ := hT.exists_delta hε
  refine ⟨(2 + δ₀) / 3, by linarith, by linarith, fun x y z _ _ _ hm ↦ ?_⟩
  let M : ℝ := max (dist x y) (max (dist y z) (dist x z))
  have hP3 : trianglePerimeter x y z / 3 ≤ M := div_three_le_max_dist x y z
  have h1mp : 0 ≤ 1 - δ₀ := sub_nonneg.mpr hδ₀_lt.le
  rcases max_choice (dist x y) (max (dist y z) (dist x z)) with hMxy | hMyz
  · have hMeq : M = dist x y := hMxy
    have hε_xy : ε ≤ dist x y := hMeq ▸ hm
    have hP_xy : trianglePerimeter x y z / 3 ≤ dist x y := hMeq ▸ hP3
    have hmul : (1 - δ₀) * (trianglePerimeter x y z / 3) ≤ (1 - δ₀) * dist x y :=
      mul_le_mul_of_nonneg_left hP_xy h1mp
    have hd1 : dist (T x) (T y) ≤ δ₀ * dist x y := hδ₀_bound hε_xy
    have hd2 : dist (T y) (T z) ≤ dist y z := hT.dist_le y z
    have hd3 : dist (T x) (T z) ≤ dist x z := hT.dist_le x z
    rw [trianglePerimeter_def] at hmul
    rw [trianglePerimeter_def, trianglePerimeter_def]
    linarith
  · rcases max_choice (dist y z) (dist x z) with hM_yz | hM_xz
    · have hMeq : M = dist y z := hMyz.trans hM_yz
      have hε_yz : ε ≤ dist y z := hMeq ▸ hm
      have hP_yz : trianglePerimeter x y z / 3 ≤ dist y z := hMeq ▸ hP3
      have hmul : (1 - δ₀) * (trianglePerimeter x y z / 3) ≤ (1 - δ₀) * dist y z :=
        mul_le_mul_of_nonneg_left hP_yz h1mp
      have hd1 : dist (T x) (T y) ≤ dist x y := hT.dist_le x y
      have hd2 : dist (T y) (T z) ≤ δ₀ * dist y z := hδ₀_bound hε_yz
      have hd3 : dist (T x) (T z) ≤ dist x z := hT.dist_le x z
      rw [trianglePerimeter_def] at hmul
      rw [trianglePerimeter_def, trianglePerimeter_def]
      linarith
    · have hMeq : M = dist x z := hMyz.trans hM_xz
      have hε_xz : ε ≤ dist x z := hMeq ▸ hm
      have hP_xz : trianglePerimeter x y z / 3 ≤ dist x z := hMeq ▸ hP3
      have hmul : (1 - δ₀) * (trianglePerimeter x y z / 3) ≤ (1 - δ₀) * dist x z :=
        mul_le_mul_of_nonneg_left hP_xz h1mp
      have hd1 : dist (T x) (T y) ≤ dist x y := hT.dist_le x y
      have hd2 : dist (T y) (T z) ≤ dist y z := hT.dist_le y z
      have hd3 : dist (T x) (T z) ≤ δ₀ * dist x z := hδ₀_bound hε_xz
      rw [trianglePerimeter_def] at hmul
      rw [trianglePerimeter_def, trianglePerimeter_def]
      linarith

/-- Every Petrov uniform triangle-perimeter contraction with constant $\alpha \in [0, 1)$ on a
metric space is a large triangle-perimeter contraction (taking $\delta = \max(\alpha, 1 / 2)$). -/
theorem IsTrianglePerimeterContractionWith.isLargeTrianglePerimeterContraction
    {X : Type*} [MetricSpace X] {α : ℝ} {T : X → X}
    (hT : IsTrianglePerimeterContractionWith α T) :
    IsLargeTrianglePerimeterContraction T := by
  refine isLargeTrianglePerimeterContraction_of_forall_pos_exists_delta fun _ _ ↦ ?_
  refine ⟨max α (1 / 2), ?_, max_lt hT.alpha_lt_one (by norm_num), fun x y z hxy hyz hxz _ ↦ ?_⟩
  · exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right α (1 / 2))
  · exact (hT.bound hxy hyz hxz).trans
      (mul_le_mul_of_nonneg_right (le_max_left α (1 / 2)) (trianglePerimeter_nonneg x y z))

/-- Every Petrov uniform triangle-perimeter contraction on a metric space satisfies
`IsLargeTrianglePerimeterContraction`. -/
theorem isLargeTrianglePerimeterContraction_of_isTrianglePerimeterContraction
    {X : Type*} [MetricSpace X] {T : X → X} (hT : IsTrianglePerimeterContraction T) :
    IsLargeTrianglePerimeterContraction T := by
  obtain ⟨_, hα⟩ := hT
  exact IsTrianglePerimeterContractionWith.isLargeTrianglePerimeterContraction hα

/-- Collapse witness: if condition (ii) of `IsLargeTrianglePerimeterContraction` is imposed on all
(not necessarily pairwise distinct) triples $x, y, z \in X$, then setting $z = y$ forces $T$ to be
a Burton large contraction. -/
theorem isLargeContraction_of_unrestricted_max_dist_bound {X : Type*} [MetricSpace X] {T : X → X}
    (h : ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ x y z : X, ε ≤ max (dist x y) (max (dist y z) (dist x z)) →
        trianglePerimeter (T x) (T y) (T z) ≤ δ * trianglePerimeter x y z) :
    IsLargeContraction T := by
  refine isLargeContraction_of_forall_pos_exists_delta fun ε hε ↦ ?_
  obtain ⟨δ, hδ₀, hδ₁, hbound⟩ := h ε hε
  refine ⟨δ, hδ₀, hδ₁, fun x y hxy ↦ ?_⟩
  have hmax : ε ≤ max (dist x y) (max (dist y y) (dist x y)) := hxy.trans (le_max_left _ _)
  have hperim : trianglePerimeter (T x) (T y) (T y) ≤ δ * trianglePerimeter x y y :=
    hbound x y y hmax
  simp only [trianglePerimeter_self_right] at hperim
  linarith

/-! ### Rational example $T(x) = x / (1 + x)$ on $[0, 1)$ -/

/-- The half-open interval $[0, 1) \subset \mathbb{R}$ has at least three elements
(`3 ≤ ENat.card (Set.Ico (0 : ℝ) 1)`). -/
theorem three_le_card_Ico_zero_one : 3 ≤ ENat.card (Set.Ico (0 : ℝ) 1) := by
  refine exists_three_pairwise_ne_of_three_le_card.mpr ?_
  refine ⟨⟨0, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩, ?_, ?_, ?_⟩ <;>
    (intro h; apply Subtype.ext_iff.mp at h; norm_num at h)

/-- Rational self-map $T(x) = \frac{x}{1 + x}$ on $[0, 1)$. -/
noncomputable def mesmouliIcoMap (x : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨x.1 / (1 + x.1), by
    have hx₀ : 0 ≤ x.1 := x.2.1
    have hden : 0 < 1 + x.1 := by linarith
    exact ⟨div_nonneg hx₀ hden.le, (div_lt_one hden).mpr (by linarith)⟩⟩

/-- Explicit definitional formula for `mesmouliIcoMap`. -/
lemma mesmouliIcoMap_def (x : Set.Ico (0 : ℝ) 1) :
    mesmouliIcoMap x =
      ⟨x.1 / (1 + x.1), by
        have hx₀ : 0 ≤ x.1 := x.2.1
        have hden : 0 < 1 + x.1 := by linarith
        exact ⟨div_nonneg hx₀ hden.le, (div_lt_one hden).mpr (by linarith)⟩⟩ :=
  rfl

/-- Underlying real value `(mesmouliIcoMap x : ℝ) = x.1 / (1 + x.1)`. -/
@[simp, grind =]
lemma coe_mesmouliIcoMap (x : Set.Ico (0 : ℝ) 1) :
    (mesmouliIcoMap x : ℝ) = x.1 / (1 + x.1) :=
  rfl

/-- Exact distance identity $d(Tx, Ty) = \frac{d(x, y)}{(1 + x)(1 + y)}$ for `mesmouliIcoMap` on
$[0, 1)$. -/
theorem dist_mesmouliIcoMap_eq (x y : Set.Ico (0 : ℝ) 1) :
    dist (mesmouliIcoMap x) (mesmouliIcoMap y) = dist x y / ((1 + x.1) * (1 + y.1)) := by
  have hx₀ : 0 ≤ x.1 := x.2.1
  have hy₀ : 0 ≤ y.1 := y.2.1
  have hx1 : 0 < 1 + x.1 := by linarith
  have hy1 : 0 < 1 + y.1 := by linarith
  have hprod : 0 < (1 + x.1) * (1 + y.1) := mul_pos hx1 hy1
  have hdiff : x.1 / (1 + x.1) - y.1 / (1 + y.1) = (x.1 - y.1) / ((1 + x.1) * (1 + y.1)) := by
    field_simp
    ring
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_mesmouliIcoMap, coe_mesmouliIcoMap, Real.dist_eq,
    Real.dist_eq, hdiff, abs_div, abs_of_pos hprod]

/-- Away-from-zero contraction bound for `mesmouliIcoMap`: if $\varepsilon > 0$ and
$d(x, y) \ge \varepsilon$, then $d(Tx, Ty) \le \frac{d(x, y)}{1 + \varepsilon}$. -/
theorem dist_mesmouliIcoMap_le_div_one_add {x y : Set.Ico (0 : ℝ) 1} {ε : ℝ}
    (hε : 0 < ε) (hxy : ε ≤ dist x y) :
    dist (mesmouliIcoMap x) (mesmouliIcoMap y) ≤ dist x y / (1 + ε) := by
  have hx₀ : 0 ≤ x.1 := x.2.1
  have hy₀ : 0 ≤ y.1 := y.2.1
  have habs : |x.1 - y.1| ≤ x.1 + y.1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxy' : ε ≤ |x.1 - y.1| := by simpa only [Subtype.dist_eq, Real.dist_eq] using hxy
  have hdenom : 1 + ε ≤ (1 + x.1) * (1 + y.1) := by nlinarith
  rw [dist_mesmouliIcoMap_eq]
  exact div_le_div_of_nonneg_left dist_nonneg (by linarith) hdenom

/-- The mapping $T(x) = x / (1 + x)$ on $[0, 1)$ is a Burton large contraction (with
$\delta(\varepsilon) = 1 / (1 + \varepsilon)$). -/
theorem isLargeContraction_mesmouliIcoMap : IsLargeContraction mesmouliIcoMap := by
  refine isLargeContraction_of_forall_pos_exists_delta fun ε hε ↦ ?_
  refine ⟨1 / (1 + ε), by positivity, (div_lt_one (by linarith)).mpr (by linarith),
    fun x y hxy ↦ ?_⟩
  calc dist (mesmouliIcoMap x) (mesmouliIcoMap y)
      ≤ dist x y / (1 + ε) := dist_mesmouliIcoMap_le_div_one_add hε hxy
    _ = 1 / (1 + ε) * dist x y := by ring

/-- The mapping $T(x) = x / (1 + x)$ on $[0, 1)$ is a large triangle-perimeter contraction. -/
theorem isLargeTrianglePerimeterContraction_mesmouliIcoMap :
    IsLargeTrianglePerimeterContraction mesmouliIcoMap :=
  isLargeContraction_mesmouliIcoMap.isLargeTrianglePerimeterContraction

/-- The mapping $T(x) = x / (1 + x)$ on $[0, 1)$ is not a uniform triangle-perimeter contraction in
the sense of Petrov, as seen along triples $(\varepsilon, 2\varepsilon, 3\varepsilon)$ for small
$\varepsilon > 0$. -/
theorem not_isTrianglePerimeterContraction_mesmouliIcoMap :
    ¬ IsTrianglePerimeterContraction mesmouliIcoMap := by
  rintro ⟨α, hα₀, hα₁, hbound⟩
  let ε : ℝ := (1 - α) / 6
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_le : ε ≤ 1 / 6 := by dsimp [ε]; linarith
  let x : Set.Ico (0 : ℝ) 1 := ⟨ε, ⟨hε_pos.le, by linarith⟩⟩
  let y : Set.Ico (0 : ℝ) 1 := ⟨2 * ε, ⟨by linarith, by linarith⟩⟩
  let z : Set.Ico (0 : ℝ) 1 := ⟨3 * ε, ⟨by linarith, by linarith⟩⟩
  have hxy : x ≠ y := fun h ↦ by
    have hv : ε = 2 * ε := Subtype.ext_iff.mp h
    linarith
  have hyz : y ≠ z := fun h ↦ by
    have hv : 2 * ε = 3 * ε := Subtype.ext_iff.mp h
    linarith
  have hxz : x ≠ z := fun h ↦ by
    have hv : ε = 3 * ε := Subtype.ext_iff.mp h
    linarith
  have hdx : dist x y = ε := by
    simp only [x, y, Subtype.dist_eq, Real.dist_eq]
    rw [abs_of_neg (by linarith)]
    ring
  have hdy : dist y z = ε := by
    simp only [y, z, Subtype.dist_eq, Real.dist_eq]
    rw [abs_of_neg (by linarith)]
    ring
  have hdz : dist x z = 2 * ε := by
    simp only [x, z, Subtype.dist_eq, Real.dist_eq]
    rw [abs_of_neg (by linarith)]
    ring
  have hP : trianglePerimeter x y z = 4 * ε := by
    rw [trianglePerimeter_def, hdx, hdy, hdz]
    ring
  have hd1 : 0 < 1 + ε := by linarith
  have hd2 : 0 < 1 + 2 * ε := by linarith
  have hd3 : 0 < 1 + 3 * ε := by linarith
  have hPT : trianglePerimeter (mesmouliIcoMap x) (mesmouliIcoMap y) (mesmouliIcoMap z) =
      (4 * ε) / ((1 + ε) * (1 + 3 * ε)) := by
    rw [trianglePerimeter_def, dist_mesmouliIcoMap_eq, dist_mesmouliIcoMap_eq,
      dist_mesmouliIcoMap_eq, hdx, hdy, hdz]
    simp only [x, y, z]
    field_simp
    ring
  have hle : (4 * ε) / ((1 + ε) * (1 + 3 * ε)) ≤ α * (4 * ε) := by
    rw [← hPT, ← hP]
    exact hbound hxy hyz hxz
  have hden_pos : 0 < (1 + ε) * (1 + 3 * ε) := mul_pos hd1 hd3
  have hmul : 4 * ε ≤ α * (4 * ε) * ((1 + ε) * (1 + 3 * ε)) := (div_le_iff₀ hden_pos).mp hle
  have h1 : 1 ≤ α * ((1 + ε) * (1 + 3 * ε)) := by
    have h4ε : 0 < 4 * ε := by linarith
    nlinarith
  have hq : (1 + ε) * (1 + 3 * ε) ≤ 1 + 5 * ε := by nlinarith
  have hlt : α * ((1 + ε) * (1 + 3 * ε)) < 1 := by
    have hε_def : 6 * ε = 1 - α := by dsimp [ε]; ring
    nlinarith
  linarith

/-! ### Floor-halving example $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$ -/

/-- The natural numbers $\mathbb{N}$ contain at least three elements (`3 ≤ ENat.card ℕ`). -/
theorem three_le_card_nat : 3 ≤ ENat.card ℕ :=
  exists_three_pairwise_ne_of_three_le_card.mpr ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- Floor-halving self-map $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$. -/
def natHalfFloorMap (n : ℕ) : ℕ :=
  n / 2

/-- Explicit definitional formula for `natHalfFloorMap`. -/
lemma natHalfFloorMap_def : natHalfFloorMap = fun n : ℕ ↦ n / 2 :=
  rfl

/-- Evaluation rule `natHalfFloorMap n = n / 2`. -/
@[simp, grind =]
lemma natHalfFloorMap_apply (n : ℕ) : natHalfFloorMap n = n / 2 :=
  rfl

/-- Equivalence between `natHalfFloorMap n` and the real floor $\lfloor n / 2 \rfloor \in
\mathbb{Z}$. -/
theorem coe_natHalfFloorMap_eq_floor (n : ℕ) :
    (natHalfFloorMap n : ℤ) = ⌊(n : ℝ) / 2⌋ := by
  rw [natHalfFloorMap_apply]
  symm
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hle : 2 * (n / 2) ≤ n := by omega
  have hlt : n < 2 * (n / 2) + 2 := by omega
  have hleR : ((2 * (n / 2) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  have hltR : (n : ℝ) < ((2 * (n / 2) + 2 : ℕ) : ℝ) := by exact_mod_cast hlt
  rw [Nat.cast_mul, Nat.cast_ofNat] at hleR
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hltR
  exact ⟨by linarith, by linarith⟩

/-- Non-contraction witness on adjacent pair $(2, 1)$: $d(T(2), T(1)) = 1 = d(2, 1)$. -/
theorem dist_natHalfFloorMap_two_one :
    dist (natHalfFloorMap 2) (natHalfFloorMap 1) = dist 2 1 := by
  rw [natHalfFloorMap_apply, natHalfFloorMap_apply, Nat.dist_eq, Nat.dist_eq]
  norm_num

/-- The mapping $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$ is not a Burton large contraction,
since $d(T(2), T(1)) = d(2, 1) = 1$. -/
theorem not_isLargeContraction_natHalfFloorMap : ¬ IsLargeContraction natHalfFloorMap := by
  intro hT
  have hlt : dist (natHalfFloorMap 2) (natHalfFloorMap 1) < dist 2 1 :=
    hT.dist_lt (by decide)
  rw [dist_natHalfFloorMap_two_one] at hlt
  exact lt_irrefl _ hlt

private lemma trianglePerimeter_nat_of_ge {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    trianglePerimeter a b c = 2 * ((a : ℝ) - (c : ℝ)) := by
  have hcbR : (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hcb
  have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  rw [trianglePerimeter_def, Nat.dist_eq, Nat.dist_eq, Nat.dist_eq,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

private lemma trianglePerimeter_natHalfFloorMap_le_of_gt {m n p : ℕ} (hpn : p < n)
    (hnm : n < m) :
    trianglePerimeter (natHalfFloorMap m) (natHalfFloorMap n) (natHalfFloorMap p) ≤
      (3 / 4 : ℝ) * trianglePerimeter m n p := by
  have hp_le_n : p / 2 ≤ n / 2 := by omega
  have hn_le_m : n / 2 ≤ m / 2 := by omega
  have hnat : 4 * (m / 2 - p / 2) ≤ 3 * (m - p) := by omega
  have hnatR : ((4 * (m / 2 - p / 2) : ℕ) : ℝ) ≤ ((3 * (m - p) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpm_le : p ≤ m := (hpn.trans hnm).le
  have hdiv_le : p / 2 ≤ m / 2 := hp_le_n.trans hn_le_m
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hdiv_le, Nat.cast_sub hpm_le] at hnatR
  push_cast at hnatR
  rw [natHalfFloorMap_apply, natHalfFloorMap_apply, natHalfFloorMap_apply,
    trianglePerimeter_nat_of_ge hp_le_n hn_le_m, trianglePerimeter_nat_of_ge hpn.le hnm.le]
  linarith

/-- Parity-analysis theorem: $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$ satisfies Petrov's
uniform triangle-perimeter contraction condition with constant $\alpha = 3 / 4$, refuting the
contrary claim quoted from Mesmouli et al. (2026). -/
theorem isTrianglePerimeterContractionWith_natHalfFloorMap :
    IsTrianglePerimeterContractionWith (3 / 4) natHalfFloorMap := by
  refine ⟨by norm_num, by norm_num, fun a b c hab hbc hac ↦ ?_⟩
  rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
  · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
    · rw [← trianglePerimeter_comm_outer (natHalfFloorMap a), ← trianglePerimeter_comm_outer a]
      exact trianglePerimeter_natHalfFloorMap_le_of_gt hab_lt hbc_lt
    · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · rw [← trianglePerimeter_rotate (natHalfFloorMap a), ← trianglePerimeter_rotate a]
        exact trianglePerimeter_natHalfFloorMap_le_of_gt hac_lt hcb_lt
      · rw [← trianglePerimeter_comm_left (natHalfFloorMap a), ← trianglePerimeter_comm_left a]
        exact trianglePerimeter_natHalfFloorMap_le_of_gt hca_lt hab_lt
  · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
    · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · rw [trianglePerimeter_rotate (natHalfFloorMap c), trianglePerimeter_rotate c]
        exact trianglePerimeter_natHalfFloorMap_le_of_gt hba_lt hac_lt
      · rw [← trianglePerimeter_comm_right (natHalfFloorMap a), ← trianglePerimeter_comm_right a]
        exact trianglePerimeter_natHalfFloorMap_le_of_gt hbc_lt hca_lt
    · exact trianglePerimeter_natHalfFloorMap_le_of_gt hcb_lt hba_lt

/-- The mapping $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$ is a uniform triangle-perimeter
contraction in the sense of Petrov. -/
theorem isTrianglePerimeterContraction_natHalfFloorMap :
    IsTrianglePerimeterContraction natHalfFloorMap :=
  isTrianglePerimeterContractionWith_natHalfFloorMap.isTrianglePerimeterContraction

/-- The mapping $T(n) = \lfloor n / 2 \rfloor$ on $\mathbb{N}$ is a large triangle-perimeter
contraction. -/
theorem isLargeTrianglePerimeterContraction_natHalfFloorMap :
    IsLargeTrianglePerimeterContraction natHalfFloorMap :=
  isLargeTrianglePerimeterContraction_of_isTrianglePerimeterContraction
    isTrianglePerimeterContraction_natHalfFloorMap

end Papers.arxiv_2605_13147
