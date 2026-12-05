module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavjeet Singh, Vinay Kumar, S. K. Katiyar,
   "Recurrent Histopolating Fractal Functions", arXiv:2609.32557,
   https://arxiv.org/abs/2609.32557v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2609_32557.Defs

/-!
# Bounded Recurrent Fractal Functions, Variable Scaling, and Collage Estimate

Formalizes the bounded Read–Bajraktarević operator and fixed-point theory from Section 3 of
`arXiv:2609.32557v1` (`RFH_Arxive.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- The bounded Read–Bajraktarević operator `T : B(I) → B(I)` on `BoundedOnInterval P`, its
  contraction property (`boundedRB_contractingWith`), and unique fixed point `boundedRFF`.
- Exact half-open self-referential equation (`boundedRFF_eq_of_mem_halfOpen`), necessary and
  sufficient right-endpoint join-up criterion (`boundedRFF_eq_all_iff`), and counterexample at
  interior right endpoints (`boundedRFF_right_endpoint_counterexample`).
- Variable scaling functions (`variableScalingRB_contractingWith`) and recurrent `α`-fractal
  analogue (`recurrentAlphaFractal_eq`).
- Uniform perturbation and fixed-point supremum bounds (`norm_boundedRFF_le`) and the recurrent
  collage error estimate (`recurrent_collage_bound`).

## Main declarations

- `Papers.arxiv_2609_32557.alphaInf`, `Papers.arxiv_2609_32557.boundedRB`,
  `Papers.arxiv_2609_32557.boundedRB_contractingWith`, `Papers.arxiv_2609_32557.boundedRFF`.
- `Papers.arxiv_2609_32557.boundedRFF_eq_of_mem_halfOpen`,
  `Papers.arxiv_2609_32557.boundedRFF_eq_all_iff`,
  `Papers.arxiv_2609_32557.boundedRFF_right_endpoint_counterexample`.
- `Papers.arxiv_2609_32557.variableScalingRB_contractingWith`,
  `Papers.arxiv_2609_32557.recurrentAlphaFractal_eq`.
- `Papers.arxiv_2609_32557.maxScaleA`, `Papers.arxiv_2609_32557.maxLipQ`,
  `Papers.arxiv_2609_32557.supPerturbQ`, `Papers.arxiv_2609_32557.norm_boundedRFF_le`,
  `Papers.arxiv_2609_32557.recurrent_collage_bound`.

## Source correspondence

Corresponds to `arXiv:2609.32557v1` (version tag `v1` inferred from `SOURCE_LICENSE.txt`
publication date `2026-09-26`; `arxiv_metadata.json` absent;
`RFH_Arxive.tex`), Section 3:
- `\label{bounded-rff}` and `\label{eq3.2}` (lines 403–415): `boundedRB_contractingWith`,
  `boundedRFF`, `boundedRFF_eq_of_mem_halfOpen`, `boundedRFF_eq_all_iff`,
  `boundedRFF_right_endpoint_counterexample`.
- Variable-scaling remark (lines 456–463): `variableScalingRB`, `variableScalingRB_contractingWith`.
- Recurrent `α`-fractal remark (lines 490–505): `recurrentAlphaFractal`, `recurrentAlphaFractal_eq`.
- `\label{thm:recurrent-collage}` (lines 722–733): `recurrent_collage_bound`.

## Formalization Notes

In `\label{bounded-rff}`, because `(Tg)(x)` is defined piecewise on the disjoint
half-open intervals `I_i^- = [x_{i-1}, x_i)` for `i < N` and `I_N = [x_{N-1}, x_N]`, the identity
`f(L_i(x)) = α_i f(x) + q_i(x)` holds unconditionally whenever `L_i(x) ∈ I_i^-` (i.e., on
`[x_{j(i)}, x_{l(i)})` for `i < N` and on all of `J_N` for `i = N`, proved in
`boundedRFF_eq_of_mem_halfOpen`), and holds at the right endpoint `x_{l(i)}` for `i < N` if and
only if the interior knot branch values agree (`boundedRFF_eq_all_iff`,
`boundedRFF_right_endpoint_counterexample`). See `README.md#formalization-notes`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2609_32557

/-! ### Bounded Read–Bajraktarević Operator and Fixed Point -/

/-- Supremum vertical scaling norm `|α|_∞ = max_{1 ≤ i ≤ N} |α_i|`. -/
@[expose] noncomputable def alphaInf {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩) fun i ↦ |α i|

lemma alphaInf_def {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ) :
    alphaInf P α =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩) fun i ↦ |α i| :=
  rfl

lemma alphaInf_nonneg {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ) :
    0 ≤ alphaInf P α :=
  (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |α i|) (Finset.mem_univ ⟨0, P.pos⟩))

lemma abs_le_alphaInf {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ) (i : Fin N) :
    |α i| ≤ alphaInf P α :=
  Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ i)

lemma alphaInf_lt_one {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) : alphaInf P α < 1 := by
  rw [alphaInf, Finset.sup'_lt_iff]; intro i _; exact hα i

/-- `|α|_∞` packaged as a nonnegative real `ℝ≥0`. -/
@[expose] noncomputable def alphaInfNNReal {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) : ℝ≥0 :=
  ⟨alphaInf P α, alphaInf_nonneg P α⟩

@[simp]
lemma coe_alphaInfNNReal {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ) :
    (alphaInfNNReal P α : ℝ) = alphaInf P α :=
  rfl

lemma alphaInfNNReal_lt_one {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) : alphaInfNNReal P α < 1 := by
  exact_mod_cast alphaInf_lt_one P hα

/-- Equivalence between componentwise boundedness of each `q_i : J_i → ℝ` and a uniform bound
across all `i : Fin N`. -/
theorem exists_uniform_bound_iff_forall_bounded {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) :
    (∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) ↔
      ∀ i : Fin N, Bornology.IsBounded (Set.range (q i)) := by
  constructor
  · rintro ⟨C, hC⟩ i
    rw [Metric.isBounded_range_iff]
    refine ⟨2 * max C 0, fun s t ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |q i s - q i t| ≤ |q i s| + |q i t| := abs_sub _ _
      _ ≤ max C 0 + max C 0 :=
          add_le_add ((hC i s).trans (le_max_left _ _)) ((hC i t).trans (le_max_left _ _))
      _ = 2 * max C 0 := by ring
  · intro h
    have hi : ∀ i : Fin N, ∃ Cᵢ : ℝ, ∀ t : P.recurrentDomain i, |q i t| ≤ Cᵢ := fun i ↦ by
      obtain ⟨Cᵢ, hCᵢ⟩ := (h i).exists_norm_le
      exact ⟨Cᵢ, fun t ↦ by simpa [Real.norm_eq_abs] using hCᵢ (q i t) ⟨t, rfl⟩⟩
    exact ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩) fun i ↦ (hi i).choose,
      fun i t ↦ ((hi i).choose_spec t).trans
        (Finset.le_sup' (fun j ↦ (hi j).choose) (Finset.mem_univ i))⟩

/-- The bounded Read–Bajraktarević operator `T : B(I) → B(I)` defined by
`(T g)(x) = α_i g(L_i⁻¹(x)) + q_i(L_i⁻¹(x))` for `x ∈ I_i^-`. -/
@[expose] noncomputable def boundedRB {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (g : BoundedOnInterval P) : BoundedOnInterval P :=
  let C := max (Classical.choose hq) 0
  mkBoundedOfBound
    (fun x ↦
      let i := P.branchIndex x.2
      let ht : P.domainMapInv i x.1 ∈ P.recurrentDomain i :=
        P.mapsTo_domainMapInv i (P.halfOpenSubInterval_subset_subInterval i
          (P.mem_halfOpenSubInterval_branchIndex x.2))
      α i * evalBounded g ⟨P.domainMapInv i x.1, P.recurrentDomain_subset_baseInterval i ht⟩ +
        q i ⟨P.domainMapInv i x.1, ht⟩)
    (alphaInf P α * ‖g‖ + C)
    fun x ↦ by
      have hC : ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C :=
        fun i t ↦ (Classical.choose_spec hq i t).trans (le_max_left _ _)
      dsimp only
      calc
        |α (P.branchIndex x.2) * evalBounded g _ + q (P.branchIndex x.2) _|
          ≤ |α (P.branchIndex x.2)| * |evalBounded g _| + |q (P.branchIndex x.2) _| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ alphaInf P α * ‖g‖ + C :=
          add_le_add (mul_le_mul (abs_le_alphaInf P α _) (abs_evalBounded_le g _)
            (abs_nonneg _) (alphaInf_nonneg P α)) (hC _ _)

/-- Pointwise evaluation of `boundedRB P α q hq g` at `x ∈ I`. -/
@[simp]
theorem evalBounded_boundedRB {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (g : BoundedOnInterval P) (x : P.baseInterval) :
    evalBounded (boundedRB P α q hq g) x =
      α (P.branchIndex x.2) * evalBounded g
        ⟨P.domainMapInv (P.branchIndex x.2) x.1,
          P.recurrentDomain_subset_baseInterval _ (P.mapsTo_domainMapInv _
            (P.halfOpenSubInterval_subset_subInterval _
              (P.mem_halfOpenSubInterval_branchIndex x.2)))⟩ +
      q (P.branchIndex x.2)
        ⟨P.domainMapInv (P.branchIndex x.2) x.1,
          P.mapsTo_domainMapInv _ (P.halfOpenSubInterval_subset_subInterval _
            (P.mem_halfOpenSubInterval_branchIndex x.2))⟩ :=
  rfl

/-- Branch formula for `boundedRB` on the `i`-th half-open partition interval `I_i^-`. -/
theorem evalBounded_boundedRB_of_mem {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (g : BoundedOnInterval P) {i : Fin N} {x : P.baseInterval}
    (hx : x.1 ∈ P.halfOpenSubInterval i) :
    evalBounded (boundedRB P α q hq g) x =
      α i * evalBounded g ⟨P.domainMapInv i x.1, P.recurrentDomain_subset_baseInterval i
        (P.mapsTo_domainMapInv i (P.halfOpenSubInterval_subset_subInterval i hx))⟩ +
      q i ⟨P.domainMapInv i x.1,
        P.mapsTo_domainMapInv i (P.halfOpenSubInterval_subset_subInterval i hx)⟩ := by
  have hi : P.branchIndex x.2 = i := P.branchIndex_eq_of_mem x.2 hx
  rw [evalBounded_boundedRB]; subst hi; rfl

/-- Evaluation of `boundedRB` at `L_i(t)` whenever `L_i(t) ∈ I_i^-`. -/
theorem evalBounded_boundedRB_domainMap {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (g : BoundedOnInterval P) {i : Fin N} (t : P.recurrentDomain i)
    (ht : P.domainMap i t.1 ∈ P.halfOpenSubInterval i) :
    evalBounded (boundedRB P α q hq g)
      ⟨P.domainMap i t.1, P.halfOpenSubInterval_subset_baseInterval i ht⟩ =
    α i * evalBounded g ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩ + q i t := by
  rw [evalBounded_boundedRB_of_mem P α q hq g ht]
  congr 2
  · congr 1; exact Subtype.ext (P.domainMapInv_domainMap i t.1)
  · exact Subtype.ext (P.domainMapInv_domainMap i t.1)

/-- The Read–Bajraktarević operator `boundedRB P α q hq` is a contraction on `B(I)` with factor
`|α|_∞ < 1` whenever `|α_i| < 1` for every `i`. -/
theorem boundedRB_contractingWith {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    ContractingWith (alphaInfNNReal P α) (boundedRB P α q hq) := by
  refine ⟨alphaInfNNReal_lt_one P hα, LipschitzWith.of_dist_le_mul fun g h ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, coe_alphaInfNNReal]
  refine norm_bounded_le_of_forall
    (mul_nonneg (alphaInf_nonneg P α) (norm_nonneg (g - h))) fun x ↦ ?_
  simp only [evalBounded_sub, evalBounded_boundedRB, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  exact mul_le_mul (abs_le_alphaInf P α _) (abs_evalBounded_le (g - h) _)
    (abs_nonneg _) (alphaInf_nonneg P α)

/-- The unique bounded recurrent fractal function `f ∈ B(I)` fixed by `boundedRB`. -/
noncomputable def boundedRFF {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    BoundedOnInterval P :=
  (boundedRB_contractingWith hα hq).fixedPoint (boundedRB P α q hq)

/-- `boundedRFF` is a fixed point of `boundedRB`. -/
theorem boundedRFF_isFixedPt {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    boundedRB P α q hq (boundedRFF hα hq) = boundedRFF hα hq :=
  (boundedRB_contractingWith hα hq).fixedPoint_isFixedPt

/-- Uniqueness of `boundedRFF` as a fixed point of `boundedRB` in `B(I)`. -/
theorem boundedRFF_unique {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    {g : BoundedOnInterval P} (hg : boundedRB P α q hq g = g) :
    g = boundedRFF hα hq :=
  (boundedRB_contractingWith hα hq).fixedPoint_unique hg

/-- Self-referential equation on `L_i⁻¹(I_i^-)`: for every `i` and every `t ∈ J_i` with
`L_i(t) ∈ I_i^-`, `f(L_i(t)) = α_i f(t) + q_i(t)`. -/
theorem boundedRFF_eq_of_mem_halfOpen {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (i : Fin N) (t : P.recurrentDomain i)
    (ht : P.domainMap i t.1 ∈ P.halfOpenSubInterval i) :
    evalBounded (boundedRFF hα hq)
      ⟨P.domainMap i t.1, P.halfOpenSubInterval_subset_baseInterval i ht⟩ =
    α i * evalBounded (boundedRFF hα hq) ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩ +
      q i t := by
  have hfix : evalBounded (boundedRB P α q hq (boundedRFF hα hq))
      ⟨P.domainMap i t.1, P.halfOpenSubInterval_subset_baseInterval i ht⟩ =
    evalBounded (boundedRFF hα hq)
      ⟨P.domainMap i t.1, P.halfOpenSubInterval_subset_baseInterval i ht⟩ := by
    rw [boundedRFF_isFixedPt]
  rw [← hfix]
  exact evalBounded_boundedRB_domainMap P α q hq (boundedRFF hα hq) t ht

/-- Exact necessary and sufficient condition for `f(L_i(t)) = α_i f(t) + q_i(t)` to hold for all
`i : Fin N` and all `t ∈ J_i` (including right endpoints `t = x_{l(i)}` for `i.val + 1 < N`):
the branch values at `x_{l(i)}` and `x_{j(i+1)}` agree at every interior knot `x_{i+1}`. -/
theorem boundedRFF_eq_all_iff {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    (∀ (i : Fin N) (t : P.recurrentDomain i),
      evalBounded (boundedRFF hα hq)
        ⟨P.domainMap i t.1, P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ =
      α i * evalBounded (boundedRFF hα hq) ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩ +
        q i t) ↔
    ∀ (i : Fin N) (hi : i.val + 1 < N),
      let iNext : Fin N := ⟨i.val + 1, hi⟩
      let tR : P.recurrentDomain i :=
        ⟨P.knot (P.domRight i), Set.right_mem_Icc.mpr (P.strictMono_knot.monotone (P.dom_lt i).le)⟩
      let tL : P.recurrentDomain iNext :=
        ⟨P.knot (P.domLeft iNext),
          Set.left_mem_Icc.mpr (P.strictMono_knot.monotone (P.dom_lt iNext).le)⟩
      α i * evalBounded (boundedRFF hα hq) ⟨tR.1, P.recurrentDomain_subset_baseInterval i tR.2⟩ +
        q i tR =
      α iNext * evalBounded (boundedRFF hα hq)
        ⟨tL.1, P.recurrentDomain_subset_baseInterval iNext tL.2⟩ + q iNext tL := by
  constructor
  · intro hall i hi
    dsimp only
    let iNext : Fin N := ⟨i.val + 1, hi⟩
    let tR : P.recurrentDomain i :=
      ⟨P.knot (P.domRight i), Set.right_mem_Icc.mpr (P.strictMono_knot.monotone (P.dom_lt i).le)⟩
    let tL : P.recurrentDomain iNext :=
      ⟨P.knot (P.domLeft iNext),
        Set.left_mem_Icc.mpr (P.strictMono_knot.monotone (P.dom_lt iNext).le)⟩
    have hsub : (⟨P.domainMap i tR.1,
        P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i tR.2)⟩ : P.baseInterval) =
      ⟨P.domainMap iNext tL.1,
        P.subInterval_subset_baseInterval iNext (P.mapsTo_domainMap iNext tL.2)⟩ := by
      apply Subtype.ext; dsimp only [tR, tL]
      rw [P.domainMap_right i, P.domainMap_left iNext]; rfl
    rw [← hall i tR, hsub, hall iNext tL]
  · intro hjoin i t
    by_cases hhalf : P.domainMap i t.1 ∈ P.halfOpenSubInterval i
    · exact boundedRFF_eq_of_mem_halfOpen hα hq i t hhalf
    · have hi : i.val + 1 < N := by
        by_contra hnot
        refine hhalf ?_
        rw [P.domainMap_mem_halfOpenSubInterval_iff i t.1, ite_eq_right hnot]; exact t.2
      have ht_eq : t.1 = P.knot (P.domRight i) := by
        refine le_antisymm t.2.2 ?_
        by_contra hlt; push Not at hlt; refine hhalf ?_
        rw [P.domainMap_mem_halfOpenSubInterval_iff i t.1, ite_eq_left hi, Set.mem_Ico]
        exact ⟨t.2.1, hlt⟩
      let iNext : Fin N := ⟨i.val + 1, hi⟩
      let tR : P.recurrentDomain i :=
        ⟨P.knot (P.domRight i), Set.right_mem_Icc.mpr (P.strictMono_knot.monotone (P.dom_lt i).le)⟩
      let tL : P.recurrentDomain iNext :=
        ⟨P.knot (P.domLeft iNext),
          Set.left_mem_Icc.mpr (P.strictMono_knot.monotone (P.dom_lt iNext).le)⟩
      have htR : t = tR := Subtype.ext ht_eq
      subst htR
      have hL_half : P.domainMap iNext tL.1 ∈ P.halfOpenSubInterval iNext := by
        dsimp only [tL]; rw [P.domainMap_left iNext]
        exact P.left_knot_mem_halfOpenSubInterval iNext
      have hsub : (⟨P.domainMap i tR.1,
          P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i tR.2)⟩ : P.baseInterval) =
        ⟨P.domainMap iNext tL.1, P.halfOpenSubInterval_subset_baseInterval iNext hL_half⟩ := by
        apply Subtype.ext; dsimp only [tR, tL]
        rw [P.domainMap_right i, P.domainMap_left iNext]; rfl
      rw [hsub, boundedRFF_eq_of_mem_halfOpen hα hq iNext tL hL_half]
      exact (hjoin i hi).symm

/-- Counterexample showing that without interior right-endpoint join-up, `f(L_i(t))` need not
equal `α_i f(t) + q_i(t)` at `t = x_{l(i)}`: on `N = 2`, `x = (0, 1/2, 1)`, `J_1 = J_2 = [0, 1]`,
`α_1 = α_2 = 0`, `q_1 = 0`, `q_2 = 1`, we have `f(L_1(1)) = f(1/2) = 1 ≠ 0 = α_1 f(1) + q_1(1)`. -/
theorem boundedRFF_right_endpoint_counterexample :
    ∃ (P : RecurrentPartition 2) (α : Fin 2 → ℝ) (q : ∀ i : Fin 2, P.recurrentDomain i → ℝ)
      (hα : ∀ i : Fin 2, |α i| < 1)
      (hq : ∃ C : ℝ, ∀ (i : Fin 2) (t : P.recurrentDomain i), |q i t| ≤ C)
      (t : P.recurrentDomain 0),
      evalBounded (boundedRFF hα hq)
        ⟨P.domainMap 0 t.1, P.subInterval_subset_baseInterval 0 (P.mapsTo_domainMap 0 t.2)⟩ ≠
      α 0 * evalBounded (boundedRFF hα hq) ⟨t.1, P.recurrentDomain_subset_baseInterval 0 t.2⟩ +
        q 0 t := by
  let P : RecurrentPartition 2 := {
    pos := by norm_num, knot := ![0, 1 / 2, 1],
    strictMono_knot := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num,
    domLeft := fun _ ↦ 0, domRight := fun _ ↦ 2, dom_lt := fun i ↦ by fin_cases i <;> decide,
    strict_contraction_length := fun i ↦ by fin_cases i <;> norm_num }
  let α : Fin 2 → ℝ := fun _ ↦ 0
  let q : ∀ i : Fin 2, P.recurrentDomain i → ℝ := fun i _ ↦ if i = 0 then 0 else 1
  have hα : ∀ i : Fin 2, |α i| < 1 := fun _ ↦ by simp [α]
  have hq : ∃ C : ℝ, ∀ (i : Fin 2) (t : P.recurrentDomain i), |q i t| ≤ C :=
    ⟨1, fun i _ ↦ by fin_cases i <;> simp [q]⟩
  have ht1 : (1 : ℝ) ∈ P.recurrentDomain 0 := by
    rw [P.recurrentDomain_def, Set.mem_Icc]; norm_num [P]
  have ht0 : (0 : ℝ) ∈ P.recurrentDomain 1 := by
    rw [P.recurrentDomain_def, Set.mem_Icc]; norm_num [P]
  refine ⟨P, α, q, hα, hq, ⟨1, ht1⟩, ?_⟩
  have hL0 : P.domainMap 0 1 = 1 / 2 := by
    rw [P.domainMap_def, P.scaleA_def, P.shiftB_def, P.stepSize_def, P.domainLength_def]
    norm_num [P]
  have hL1 : P.domainMap 1 0 = 1 / 2 := by
    rw [P.domainMap_def, P.scaleA_def, P.shiftB_def, P.stepSize_def, P.domainLength_def]
    norm_num [P]
  have hhalf1 : P.domainMap 1 0 ∈ P.halfOpenSubInterval 1 := by
    rw [hL1, P.halfOpenSubInterval_def]; norm_num [P]
  have hpt : (⟨P.domainMap 0 1,
      P.subInterval_subset_baseInterval 0 (P.mapsTo_domainMap 0 ht1)⟩ : P.baseInterval) =
    ⟨P.domainMap 1 0, P.halfOpenSubInterval_subset_baseInterval 1 hhalf1⟩ :=
    Subtype.ext (hL0.trans hL1.symm)
  rw [hpt, boundedRFF_eq_of_mem_halfOpen hα hq 1 ⟨0, ht0⟩ hhalf1]; simp [α, q]

/-! ### Variable Scaling Functions and Recurrent `α`-Fractal Analogue -/

/-- Supremum norm `‖α‖_∞ = sup_i sup_{t ∈ J_i} |α_i(t)|` for variable scaling functions. -/
@[expose] noncomputable def variableAlphaInf {N : ℕ} (P : RecurrentPartition N)
    (α : ∀ i : Fin N, P.recurrentDomain i → ℝ) : ℝ :=
  ⨆ i : Fin N, ⨆ t : P.recurrentDomain i, |α i t|

lemma abs_le_variableAlphaInf {N : ℕ} (P : RecurrentPartition N)
    (α : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hα_bdd : ∃ K : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |α i t| ≤ K)
    (i : Fin N) (t : P.recurrentDomain i) :
    |α i t| ≤ variableAlphaInf P α := by
  obtain ⟨K, hK⟩ := hα_bdd
  exact (le_ciSup ⟨K, by rintro _ ⟨s, rfl⟩; exact hK i s⟩ t).trans
    (le_ciSup ⟨K, by rintro _ ⟨j, rfl⟩; exact ciSup_le fun s ↦ hK j s⟩ i)

lemma variableAlphaInf_nonneg {N : ℕ} (P : RecurrentPartition N)
    (α : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hα_bdd : ∃ K : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |α i t| ≤ K) :
    0 ≤ variableAlphaInf P α :=
  (abs_nonneg _).trans (abs_le_variableAlphaInf P α hα_bdd ⟨0, P.pos⟩ (Classical.arbitrary _))

/-- Read–Bajraktarević operator with variable scaling functions `α_i : J_i → ℝ`. -/
@[expose] noncomputable def variableScalingRB {N : ℕ} (P : RecurrentPartition N)
    (α : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hα_bdd : ∃ K : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |α i t| ≤ K)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (g : BoundedOnInterval P) : BoundedOnInterval P :=
  let C := max (Classical.choose hq) 0
  mkBoundedOfBound
    (fun x ↦
      let i := P.branchIndex x.2
      let ht : P.domainMapInv i x.1 ∈ P.recurrentDomain i :=
        P.mapsTo_domainMapInv i (P.halfOpenSubInterval_subset_subInterval i
          (P.mem_halfOpenSubInterval_branchIndex x.2))
      α i ⟨P.domainMapInv i x.1, ht⟩ *
          evalBounded g ⟨P.domainMapInv i x.1, P.recurrentDomain_subset_baseInterval i ht⟩ +
        q i ⟨P.domainMapInv i x.1, ht⟩)
    (variableAlphaInf P α * ‖g‖ + C)
    fun x ↦ by
      have hC : ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C :=
        fun i t ↦ (Classical.choose_spec hq i t).trans (le_max_left _ _)
      dsimp only
      calc
        |α (P.branchIndex x.2) _ * evalBounded g _ + q (P.branchIndex x.2) _|
          ≤ |α (P.branchIndex x.2) _| * |evalBounded g _| + |q (P.branchIndex x.2) _| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ variableAlphaInf P α * ‖g‖ + C :=
          add_le_add (mul_le_mul (abs_le_variableAlphaInf P α hα_bdd _ _)
            (abs_evalBounded_le g _) (abs_nonneg _) (variableAlphaInf_nonneg P α hα_bdd))
            (hC _ _)

/-- `variableScalingRB` is a contraction on `B(I)` whenever `α_i` are uniformly bounded with
`sup_i sup_{t ∈ J_i} |α_i(t)| < 1`. -/
theorem variableScalingRB_contractingWith {N : ℕ} {P : RecurrentPartition N}
    {α : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα_bdd : ∃ K : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |α i t| ≤ K)
    (hα_lt : variableAlphaInf P α < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    ContractingWith ⟨variableAlphaInf P α, variableAlphaInf_nonneg P α hα_bdd⟩
      (variableScalingRB P α q hα_bdd hq) := by
  refine ⟨by exact_mod_cast hα_lt, LipschitzWith.of_dist_le_mul fun g h ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine norm_bounded_le_of_forall
    (mul_nonneg (variableAlphaInf_nonneg P α hα_bdd) (norm_nonneg (g - h))) fun x ↦ ?_
  simp only [evalBounded_sub, variableScalingRB, evalBounded_mkBoundedOfBound,
    add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  exact mul_le_mul (abs_le_variableAlphaInf P α hα_bdd _ _) (abs_evalBounded_le (g - h) _)
    (abs_nonneg _) (variableAlphaInf_nonneg P α hα_bdd)

/-- The `α`-fractal perturbation `q_i(t) = g(L_i(t)) - α_i b(t)` on `J_i`. -/
@[expose] noncomputable def alphaFractalPerturbation {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) (g b : BoundedOnInterval P) (i : Fin N) (t : P.recurrentDomain i) : ℝ :=
  evalBounded g
      ⟨P.domainMap i t.1, P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ -
    α i * evalBounded b ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩

lemma alphaFractalPerturbation_def {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (g b : BoundedOnInterval P) (i : Fin N) (t : P.recurrentDomain i) :
    alphaFractalPerturbation P α g b i t =
      evalBounded g
        ⟨P.domainMap i t.1, P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ -
      α i * evalBounded b ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩ :=
  rfl

lemma alphaFractalPerturbation_bounded {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (g b : BoundedOnInterval P) :
    ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i),
      |alphaFractalPerturbation P α g b i t| ≤ C := by
  refine ⟨‖g‖ + alphaInf P α * ‖b‖, fun i t ↦ ?_⟩
  rw [alphaFractalPerturbation_def]
  calc
    |evalBounded g ⟨P.domainMap i t.1, _⟩ - α i * evalBounded b ⟨t.1, _⟩|
      ≤ |evalBounded g ⟨P.domainMap i t.1, _⟩| + |α i| * |evalBounded b ⟨t.1, _⟩| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ ‖g‖ + alphaInf P α * ‖b‖ :=
        add_le_add (abs_evalBounded_le g _) (mul_le_mul (abs_le_alphaInf P α i)
          (abs_evalBounded_le b _) (abs_nonneg _) (alphaInf_nonneg P α))

/-- Recurrent `α`-fractal analogue `f^α` of `g ∈ B(I)` with base function `b ∈ B(I)`. -/
noncomputable def recurrentAlphaFractal {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (g b : BoundedOnInterval P) (hα : ∀ i : Fin N, |α i| < 1) : BoundedOnInterval P :=
  boundedRFF hα (alphaFractalPerturbation_bounded P α g b)

/-- Self-referential perturbation equation `f^α(L_i(t)) = g(L_i(t)) + α_i (f^α - b)(t)` for all
`t ∈ J_i` with `L_i(t) ∈ I_i^-`. -/
theorem recurrentAlphaFractal_eq {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (g b : BoundedOnInterval P) (hα : ∀ i : Fin N, |α i| < 1)
    (i : Fin N) (t : P.recurrentDomain i)
    (ht : P.domainMap i t.1 ∈ P.halfOpenSubInterval i) :
    evalBounded (recurrentAlphaFractal P α g b hα)
      ⟨P.domainMap i t.1, P.halfOpenSubInterval_subset_baseInterval i ht⟩ =
    evalBounded g ⟨P.domainMap i t.1, P.halfOpenSubInterval_subset_baseInterval i ht⟩ +
      α i * evalBounded (recurrentAlphaFractal P α g b hα - b)
        ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩ := by
  have heq := boundedRFF_eq_of_mem_halfOpen hα (alphaFractalPerturbation_bounded P α g b) i t ht
  rw [recurrentAlphaFractal, heq, alphaFractalPerturbation_def, evalBounded_sub]
  ring

/-! ### Uniform Perturbation Bounds and Recurrent Collage Estimate -/

/-- Maximum horizontal contraction factor `a = max_{1 ≤ i ≤ N} a_i`. -/
@[expose] noncomputable def maxScaleA {N : ℕ} (P : RecurrentPartition N) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩) fun i ↦ P.scaleA i

lemma scaleA_le_maxScaleA {N : ℕ} (P : RecurrentPartition N) (i : Fin N) :
    P.scaleA i ≤ maxScaleA P :=
  Finset.le_sup' (fun j ↦ P.scaleA j) (Finset.mem_univ i)

lemma maxScaleA_nonneg {N : ℕ} (P : RecurrentPartition N) : 0 ≤ maxScaleA P :=
  (P.scaleA_pos ⟨0, P.pos⟩).le.trans (scaleA_le_maxScaleA P ⟨0, P.pos⟩)

lemma maxScaleA_lt_one {N : ℕ} (P : RecurrentPartition N) : maxScaleA P < 1 := by
  rw [maxScaleA, Finset.sup'_lt_iff]
  exact fun i _ ↦ P.scaleA_lt_one i

/-- Maximum Lipschitz constant `Q = max_{1 ≤ i ≤ N} Q_i` of the vertical perturbations `q_i`. -/
@[expose] noncomputable def maxLipQ {N : ℕ} (P : RecurrentPartition N) (Q : Fin N → ℝ≥0) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩) fun i ↦ (Q i : ℝ)

lemma lipQ_le_maxLipQ {N : ℕ} (P : RecurrentPartition N) (Q : Fin N → ℝ≥0) (i : Fin N) :
    (Q i : ℝ) ≤ maxLipQ P Q :=
  Finset.le_sup' (fun j ↦ (Q j : ℝ)) (Finset.mem_univ i)

lemma maxLipQ_nonneg {N : ℕ} (P : RecurrentPartition N) (Q : Fin N → ℝ≥0) : 0 ≤ maxLipQ P Q :=
  (Q ⟨0, P.pos⟩).2.trans (lipQ_le_maxLipQ P Q ⟨0, P.pos⟩)

/-- Supremum vertical perturbation bound `q^* = max_{1 ≤ i ≤ N} sup_{t ∈ J_i} |q_i(t)|`. -/
@[expose] noncomputable def supPerturbQ {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩)
    fun i ↦ ⨆ t : P.recurrentDomain i, |q i t|

/-- Lipschitz continuity of each `q_i` on the compact interval `J_i` yields a uniform bound. -/
lemma exists_bound_of_lipschitzWith {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (Q : Fin N → ℝ≥0)
    (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i)) :
    ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C := by
  have hi_bdd : ∀ i : Fin N, ∃ Cᵢ : ℝ, ∀ t : P.recurrentDomain i, |q i t| ≤ Cᵢ := fun i ↦ by
    obtain ⟨Cᵢ, hCᵢ⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((hq_lip i).continuous.continuousOn)
    exact ⟨Cᵢ, fun t ↦ by simpa [Real.norm_eq_abs] using hCᵢ t (Set.mem_univ t)⟩
  exact ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.pos⟩⟩)
    fun i ↦ (hi_bdd i).choose, fun i t ↦
      ((hi_bdd i).choose_spec t).trans
        (Finset.le_sup' (fun j ↦ (hi_bdd j).choose) (Finset.mem_univ i))⟩

lemma abs_q_le_supPerturbQ {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hq_bdd : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (i : Fin N) (t : P.recurrentDomain i) :
    |q i t| ≤ supPerturbQ P q := by
  obtain ⟨C, hC⟩ := hq_bdd
  have hb : BddAbove (Set.range fun s : P.recurrentDomain i ↦ |q i s|) :=
    ⟨C, by rintro _ ⟨s, rfl⟩; exact hC i s⟩
  exact (le_ciSup hb t).trans (Finset.le_sup' (fun j ↦ ⨆ s, |q j s|) (Finset.mem_univ i))

lemma supPerturbQ_nonneg {N : ℕ} (P : RecurrentPartition N)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ)
    (hq_bdd : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    0 ≤ supPerturbQ P q :=
  (abs_nonneg _).trans (abs_q_le_supPerturbQ P q hq_bdd ⟨0, P.pos⟩ (Classical.arbitrary _))

/-- A priori supremum norm bound `‖f‖_∞ ≤ q^* / (1 - |α|_∞)` on `boundedRFF`. -/
theorem norm_boundedRFF_le {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_bdd : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) :
    ‖boundedRFF hα hq_bdd‖ ≤ supPerturbQ P q / (1 - alphaInf P α) := by
  have h1m : 0 < 1 - alphaInf P α := sub_pos.mpr (alphaInf_lt_one P hα)
  rw [le_div_iff₀ h1m]
  have hnorm : ‖boundedRFF hα hq_bdd‖ ≤
      alphaInf P α * ‖boundedRFF hα hq_bdd‖ + supPerturbQ P q := by
    refine norm_bounded_le_of_forall
      (add_nonneg (mul_nonneg (alphaInf_nonneg P α) (norm_nonneg _))
        (supPerturbQ_nonneg P q hq_bdd)) fun x ↦ ?_
    conv_lhs => rw [← boundedRFF_isFixedPt hα hq_bdd, evalBounded_boundedRB]
    calc
      |α (P.branchIndex x.2) * evalBounded (boundedRFF hα hq_bdd) _ +
          q (P.branchIndex x.2) _|
        ≤ |α (P.branchIndex x.2)| * |evalBounded (boundedRFF hα hq_bdd) _| +
            |q (P.branchIndex x.2) _| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ alphaInf P α * ‖boundedRFF hα hq_bdd‖ + supPerturbQ P q :=
          add_le_add (mul_le_mul (abs_le_alphaInf P α _) (abs_evalBounded_le _ _)
            (abs_nonneg _) (alphaInf_nonneg P α)) (abs_q_le_supPerturbQ P q hq_bdd _ _)
  linarith

/-- Recurrent collage error bound: if `Φ ∈ B(I)` satisfies `‖Φ - T Φ‖_∞ < ε`, then
`‖Φ - f‖_∞ < ε / (1 - |α|_∞)`. -/
theorem recurrent_collage_bound {N : ℕ} {P : RecurrentPartition N} {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C)
    (Φ : BoundedOnInterval P) {ε : ℝ} (hε : ‖Φ - boundedRB P α q hq Φ‖ < ε) :
    ‖Φ - boundedRFF hα hq‖ < ε / (1 - alphaInf P α) := by
  have h1m : 0 < 1 - alphaInf P α := sub_pos.mpr (alphaInf_lt_one P hα)
  have hle : ‖Φ - boundedRFF hα hq‖ ≤ ‖Φ - boundedRB P α q hq Φ‖ / (1 - alphaInf P α) := by
    simpa only [dist_eq_norm, coe_alphaInfNNReal] using
      (boundedRB_contractingWith hα hq).dist_le_of_fixedPoint Φ (boundedRFF_isFixedPt hα hq)
  exact hle.trans_lt ((div_lt_div_iff_of_pos_right h1m).mpr hε)

end Papers.arxiv_2609_32557
