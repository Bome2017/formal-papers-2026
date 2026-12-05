module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_18789.HFactorReduction
public import Papers.arxiv_2601_18789.SimplexCliqueFactor

/-!
# Uniformly Balanced $H$-Factors in Multicoloured Complete Graphs (`arXiv:2601.18789v1`)

This module completes the proofs of the main unit-sphere $H$-factor theorem, the explicit regular
simplex $H$-factor bound, the $k$-colouring discrepancy theorem, the affirmative resolution of
Hollom's uniform $H$-factor deviation question, the concluding open questions, and concrete
non-degenerate intended-domain instantiations from Agnijo Banerjee and Lawrence Hollom,
*Uniformly balanced $H$-factors in multicoloured complete graphs* (`arXiv:2601.18789v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_18789.exists_balanced_hFactor`,
  `Papers.arxiv_2601_18789.exists_balanced_hFactor_simplex`,
  `Papers.arxiv_2601_18789.exists_balanced_hFactor_of_isRegularUnitSimplex`:
  general unit-sphere $H$-factor existence (`‖factorSumVec c F‖ ≤ C + 2 * α / n`) and explicit
  regular `(d + 1)`-simplex constant `C = (8 d r) ^ ((8 d r) ^ (d + 1))`.
- `Papers.arxiv_2601_18789.exists_balanced_hFactor_of_isBalanced`,
  `Papers.arxiv_2601_18789.exists_const_balanced_hFactor_of_isBalanced`:
  uniformly balanced $H$-factors in balanced `k`-edge-coloured complete graphs $K_{nrk}$ with
  explicit $L^1$ deviation bound `C = (8 k r) ^ ((8 k r) ^ k)`.
- `Papers.arxiv_2601_18789.factorDeviation_eq_sum_sub_mul_of_isHFactor`,
  `Papers.arxiv_2601_18789.HasUniformBalancedFactorBound`,
  `Papers.arxiv_2601_18789.hasUniformBalancedFactorBound`:
  equivalence with the $nm$ deviation formula and affirmative resolution of Hollom's uniform
  $H$-factor deviation problem for all finite graphs $H$.
- `Papers.arxiv_2601_18789.BoundedDegreeBalancedCopyQuestion`,
  `Papers.arxiv_2601_18789.ContinuousSphereFactorBoundQuestion`,
  `Papers.arxiv_2601_18789.boundedDegreeBalancedCopyQuestion_zero`,
  `Papers.arxiv_2601_18789.continuousSphereFactorBoundQuestion_bot`:
  concluding open problems on bounded-degree spanning graphs and continuous $\mathbb{S}^{d-1}$
  palettes, together with their edgeless base cases.
- `Papers.arxiv_2601_18789.exists_isBalanced_top_fin_two_mul`,
  `Papers.arxiv_2601_18789.nonvacuity_triangle_factor_three_colors_fin_18`,
  `Papers.arxiv_2601_18789.nonvacuity_unit_sphere_simplex_fin_six`:
  intended-domain joint non-vacuity witnesses on multi-colour complete graphs ($K_{18}$ with $3$
  colours and $K_3$-factors, and $K_6$ with a regular triangle palette on $\mathbb{S}^1$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.18789v1`):
-  (lines 118–130) and  (lines 822–880):
  `Papers.arxiv_2601_18789.exists_balanced_hFactor`,
  `Papers.arxiv_2601_18789.exists_balanced_hFactor_simplex`,
  `Papers.arxiv_2601_18789.exists_balanced_hFactor_of_isRegularUnitSimplex`.
-  (lines 98–107) and  (lines 247–275):
  `Papers.arxiv_2601_18789.exists_balanced_hFactor_of_isBalanced`,
  `Papers.arxiv_2601_18789.exists_const_balanced_hFactor_of_isBalanced`.
-  (lines 157–161): exported upstream as
  `SimpleGraph.BalancedPerfectMatchingConjecture`
  (`PaperLib.Combinatorics.EdgeColoring.BalancedFactor`).
-  (lines 167–170) and
  (, lines 173–184):
  `Papers.arxiv_2601_18789.factorDeviation_eq_sum_sub_mul_of_isHFactor`,
  `Papers.arxiv_2601_18789.HasUniformBalancedFactorBound`,
  `Papers.arxiv_2601_18789.hasUniformBalancedFactorBound`.
-  (lines 896–904) and  (lines 908–912):
  `Papers.arxiv_2601_18789.BoundedDegreeBalancedCopyQuestion`,
  `Papers.arxiv_2601_18789.ContinuousSphereFactorBoundQuestion`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped InnerProductSpace

namespace Papers.arxiv_2601_18789

section UnitSphereMainTheorem

/-- Unit-sphere balanced $H$-factor theorem: for integers `k ≥ 2`, `r ≥ 2`, and a finite subset
`S ⊆ 𝕊^{d-1}` of cardinality `k`, there exists a constant `C ≥ 0` depending only on `S` and `r`
(specifically `C_{K_r} + 2 k^{r.choose 2} r! (r.choose 2)`) such that for every `r`-vertex graph
`H`, positive integer `n` (guarding division by `n`), host graph on `n * r` vertices, real `α`, and
`S`-valued edge colouring `c` with `‖factorSumVec c ⊤‖ ≤ α`, there exists an `H`-factor `F` of the
complete graph satisfying `‖factorSumVec c F‖ ≤ C + 2 * α / n`. -/
theorem exists_balanced_hFactor.{u, v} {d k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hScard : S.card = k)
    (hSsphere : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {W : Type v} [Fintype W] (H : SimpleGraph W), Fintype.card W = r →
        ∀ {V : Type u} [Fintype V] {n : ℕ} {α : ℝ}, 0 < n → Fintype.card V = n * r →
          ∀ c : TopEdgeLabeling V (EuclideanSpace ℝ (Fin d)), (∀ e, c e ∈ S) →
            ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α →
            ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
              ‖factorSumVec c F‖ ≤ C + 2 * α / (n : ℝ) := by
  classical
  obtain ⟨CK, hCK_nn, hCK⟩ := exists_balanced_clique_factor.{u} hk hr S hScard hSsphere
  let E_err : ℝ := 2 * (k : ℝ) ^ (r.choose 2) * (Nat.factorial r : ℝ) * (r.choose 2 : ℝ)
  let C : ℝ := CK + E_err
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {W} _ H hW {V} _ {n α} hn hV c hc hK ↦ ?_⟩
  let ratio : ℝ := (H.edgeSet.ncard : ℝ) / (r.choose 2 : ℝ)
  have hncard_le : H.edgeSet.ncard ≤ r.choose 2 := by
    rw [← coe_edgeFinset (G := H), Set.ncard_coe_finset, ← hW]
    exact H.card_edgeFinset_le_card_choose_two
  have hratio_le : ratio ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hncard_le) (Nat.cast_nonneg _)
  obtain ⟨F', hF', hF'_norm⟩ := hCK hn hV c hc hK
  have hS_card_le : (S : Set (EuclideanSpace ℝ (Fin d))).ncard ≤ k := by
    rw [Set.ncard_coe_finset, hScard]
  have hS_norm : ∀ x ∈ (S : Set (EuclideanSpace ℝ (Fin d))), ‖x‖ ≤ 1 := fun x hx ↦
    (mem_sphere_zero_iff_norm.mp (hSsphere hx)).le
  obtain ⟨F, hFH, -, -, havg, -⟩ :=
    exists_isHFactor_of_cliqueFactor_set hr hW hF' c S.finite_toSet hS_card_le hS_norm
      (fun e ↦ hc e)
  have hα_nn : 0 ≤ α := (norm_nonneg _).trans hK
  have hmul : ratio * ‖factorSumVec c F'‖ ≤ 1 * (CK + 2 * α / (n : ℝ)) :=
    mul_le_mul hratio_le hF'_norm (norm_nonneg _) (by positivity)
  refine ⟨F, hFH, ?_⟩
  calc
    ‖factorSumVec c F‖ ≤ ratio * ‖factorSumVec c F'‖ + E_err := havg
    _ ≤ 1 * (CK + 2 * α / (n : ℝ)) + E_err := by linarith
    _ = C + 2 * α / (n : ℝ) := by dsimp [C]; ring

/-- Explicit unit-sphere balanced $H$-factor theorem when `S` is the vertex set of a regular
`(d + 1)`-simplex on the unit sphere `𝕊^{d-1}` (`d ≥ 1`, `r ≥ 2`, `n ≥ 1`): there exists an
`H`-factor `F` satisfying `‖factorSumVec c F‖ ≤ (8 d r) ^ ((8 d r) ^ (d + 1)) + 2 * α / n`. -/
theorem exists_balanced_hFactor_simplex {V W : Type*} [Fintype V] [Fintype W]
    {d n r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) (hn : 0 < n)
    {H : SimpleGraph W} (hW : Fintype.card W = r)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hreg : s.Regular)
    (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) {α : ℝ} (hV : Fintype.card V = n * r)
    (c : TopEdgeLabeling V (EuclideanSpace ℝ (Fin d))) (hc : ∀ e, c e ∈ Set.range s.points)
    (hK : ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
      ‖factorSumVec c F‖ ≤ (8 * (d : ℝ) * r) ^ ((8 * d * r) ^ (d + 1)) + 2 * α / (n : ℝ) := by
  have hs := isRegularUnitSimplex_of_regular_mem_sphere hreg hsphere
  obtain ⟨F', hF', hF'_norm⟩ :=
    exists_balanced_clique_factor_simplex hd hr hn hreg hsphere hV c hc hK
  obtain ⟨F, hFH, -, hle⟩ :=
    exists_isHFactor_of_cliqueFactor_simplex hd hr hW hs hF' c hc hF'_norm
  exact ⟨F, hFH, hle⟩

/-- Convenience wrapper for `exists_balanced_hFactor_simplex` stated on `IsRegularUnitSimplex s`. -/
theorem exists_balanced_hFactor_of_isRegularUnitSimplex {V W : Type*} [Fintype V] [Fintype W]
    {d n r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) (hn : 0 < n)
    {H : SimpleGraph W} (hW : Fintype.card W = r)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    {α : ℝ} (hV : Fintype.card V = n * r)
    (c : TopEdgeLabeling V (EuclideanSpace ℝ (Fin d))) (hc : ∀ e, c e ∈ Set.range s.points)
    (hK : ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
      ‖factorSumVec c F‖ ≤ (8 * (d : ℝ) * r) ^ ((8 * d * r) ^ (d + 1)) + 2 * α / (n : ℝ) :=
  exists_balanced_hFactor_simplex hd hr hn hW hs.regular
    (range_subset_sphere_of_isRegularUnitSimplex hs) hV c hc hK

end UnitSphereMainTheorem

section BalancedKColouringMainTheorem

/-- Uniformly balanced $H$-factor theorem for balanced `k`-edge-colourings of complete graphs
(`k ≥ 2`, `r ≥ 2`): for every `r`-vertex graph `H`, integer `n : ℕ`, complete graph on `n * r * k`
vertices, and balanced `k`-edge-colouring `c : TopEdgeLabeling V (Fin k)`, there exists an
`H`-factor `F` of `⊤` whose $L^1$ colour-count deviation satisfies
`c.factorDeviation F ≤ (8 k r) ^ ((8 k r) ^ k)`. -/
theorem exists_balanced_hFactor_of_isBalanced {V W : Type*} [Fintype V] [Fintype W]
    {k n r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) {H : SimpleGraph W} (hW : Fintype.card W = r)
    (hV : Fintype.card V = n * r * k) (c : TopEdgeLabeling V (Fin k)) (hc : c.IsEdgeCountBalanced) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
      c.factorDeviation F ≤ (8 * (k : ℝ) * r) ^ ((8 * k * r) ^ k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_mul] at hV
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    refine ⟨⊥, isSpanningHFactor_bot_of_isEmpty _ _, ?_⟩
    have hdev : c.factorDeviation (⊥ : SimpleGraph V) = 0 := by
      rw [EdgeLabeling.factorDeviation_eq_zero_iff]
      intro i
      have hcnt : c.subgraphColorCount (⊥ : SimpleGraph V) i = 0 := by
        rw [EdgeLabeling.subgraphColorCount_def]
        simp
      rw [hcnt]
      simp
    rw [hdev]
    positivity
  · let d : ℕ := k - 1
    have hd : 1 ≤ d := by omega
    have : NeZero d := ⟨by omega⟩
    let s := standardRegularUnitSimplex d
    have hs : IsRegularUnitSimplex s := isRegularUnitSimplex_standardRegularUnitSimplex d
    let c' := simplexEmbeddedColoring c s hk
    have hK0 : ‖factorSumVec c' (⊤ : SimpleGraph V)‖ ≤ (0 : ℝ) := by
      rw [factorSumVec_top_simplexEmbeddedColoring_eq_zero hk hc hs, norm_zero]
    have hnk : 0 < n * k := Nat.mul_pos hn (by omega)
    have hV' : Fintype.card V = (n * k) * r := by
      rw [hV]
      ring
    obtain ⟨F, hFH, hF_norm⟩ := exists_balanced_hFactor_of_isRegularUnitSimplex hd hr hnk hW hs
      hV' c' (simplexEmbeddedColoring_mem_range c s hk) hK0
    rw [mul_zero, zero_div, add_zero] at hF_norm
    have hd_succ : d + 1 = k := by omega
    have hd_cast : (d : ℝ) = (k : ℝ) - 1 := by
      dsimp [d]
      exact_mod_cast Nat.cast_pred (by omega : 0 < k)
    rw [hd_succ, hd_cast] at hF_norm
    exact ⟨F, hFH,
      factorDeviation_le_explicit_const_of_norm_simplexEmbeddedColoring_le hk hr c hs F hF_norm⟩

/-- Existential-constant formulation of the uniformly balanced $H$-factor theorem for balanced
`k`-edge-colourings (`k ≥ 2`, `r ≥ 2`). -/
theorem exists_const_balanced_hFactor_of_isBalanced.{u, v} {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {W : Type v} [Fintype W] (H : SimpleGraph W), Fintype.card W = r →
        ∀ {V : Type u} [Fintype V] (n : ℕ), Fintype.card V = n * r * k →
          ∀ c : TopEdgeLabeling V (Fin k), c.IsEdgeCountBalanced →
            ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
              c.factorDeviation F ≤ C := by
  refine ⟨(8 * (k : ℝ) * r) ^ ((8 * k * r) ^ k), by positivity, ?_⟩
  intro W _ H hW V _ n hV c hc
  exact exists_balanced_hFactor_of_isBalanced hk hr hW hV c hc

end BalancedKColouringMainTheorem

section QuestionsAndProblems

/-- For an `H`-factor `F` of `K_{rnk}` (`k ≥ 1`, `|V| = |W| * n * k`, `m = H.edgeSet.ncard`), the
$L^1$ colour-count deviation `c.factorDeviation F` coincides with `∑ i, ||c⁻¹(i) ∩ F| - n * m|`. -/
theorem factorDeviation_eq_sum_sub_mul_of_isHFactor {V W : Type*} [Fintype V] [Fintype W]
    {n k : ℕ} (hk : 0 < k) (hV : Fintype.card V = Fintype.card W * n * k)
    (c : TopEdgeLabeling V (Fin k)) {F : SimpleGraph V} {H : SimpleGraph W}
    (hFH : (⊤ : SimpleGraph V).IsSpanningHFactor F H) :
    c.factorDeviation F =
      ∑ i : Fin k, |(c.subgraphColorCount F i : ℝ) - (n : ℝ) * (H.edgeSet.ncard : ℝ)| := by
  rw [c.factorDeviation_eq_of_isSpanningHFactor hFH, Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
    have hHbot : H = ⊥ := Subsingleton.elim _ _
    simp [hHbot]
  · rw [hV]
    push_cast
    have hWk : (Fintype.card W : ℝ) * (k : ℝ) ≠ 0 := by positivity
    have hnum : ((Fintype.card W : ℝ) * (n : ℝ) * (k : ℝ) * (H.edgeSet.ncard : ℝ)) =
        ((Fintype.card W : ℝ) * (k : ℝ)) * ((n : ℝ) * (H.edgeSet.ncard : ℝ)) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hWk]

/-- Property characterizing graphs `H` on `r = Fintype.card W` vertices that admit an integer bound
`h_H : ℤ → ℤ` uniformly bounding the minimum `H`-factor colour-count deviation in every balanced
`k`-edge-colouring of `K_{rnk}`. -/
def HasUniformBalancedFactorBound.{u} {W : Type*} [Fintype W] (H : SimpleGraph W) : Prop :=
  ∃ h_H : ℤ → ℤ, ∀ (n k : ℕ), 0 < k →
    ∀ {V : Type u} [Fintype V], Fintype.card V = Fintype.card W * n * k →
      ∀ c : TopEdgeLabeling V (Fin k), c.IsEdgeCountBalanced →
        ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
          c.factorDeviation F ≤ (h_H (k : ℤ) : ℝ)

/-- Definitional expansion of `HasUniformBalancedFactorBound`. -/
theorem hasUniformBalancedFactorBound_def.{u} {W : Type*} [Fintype W] (H : SimpleGraph W) :
    HasUniformBalancedFactorBound.{u} H =
      (∃ h_H : ℤ → ℤ, ∀ (n k : ℕ), 0 < k →
        ∀ {V : Type u} [Fintype V], Fintype.card V = Fintype.card W * n * k →
          ∀ c : TopEdgeLabeling V (Fin k), c.IsEdgeCountBalanced →
            ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
              c.factorDeviation F ≤ (h_H (k : ℤ) : ℝ)) := by
  rfl

/-- Logical characterization of `HasUniformBalancedFactorBound`. -/
@[simp, grind =]
theorem hasUniformBalancedFactorBound_iff.{u} {W : Type*} [Fintype W] {H : SimpleGraph W} :
    HasUniformBalancedFactorBound.{u} H ↔
      ∃ h_H : ℤ → ℤ, ∀ (n k : ℕ), 0 < k →
        ∀ {V : Type u} [Fintype V], Fintype.card V = Fintype.card W * n * k →
          ∀ c : TopEdgeLabeling V (Fin k), c.IsEdgeCountBalanced →
            ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F H ∧
              c.factorDeviation F ≤ (h_H (k : ℤ) : ℝ) := by
  rfl

/-- Affirmative resolution of Hollom's balanced $H$-factor question: every finite simple graph `H`
satisfies `HasUniformBalancedFactorBound H`. -/
theorem hasUniformBalancedFactorBound.{u} {W : Type*} [Fintype W] (H : SimpleGraph W) :
    HasUniformBalancedFactorBound.{u} H := by
  let r := Fintype.card W
  rw [hasUniformBalancedFactorBound_iff]
  refine ⟨fun k ↦ ↑((8 * k.toNat * r) ^ ((8 * k.toNat * r) ^ k.toNat)),
    fun n k hk {V} _ hV c hc ↦ ?_⟩
  dsimp only
  rw [Int.toNat_natCast]
  rcases lt_trichotomy r 1 with hr0 | hr1 | hr2
  · have hr_zero : r = 0 := by omega
    have hV0 : Fintype.card V = 0 := by
      dsimp [r] at hr_zero
      rw [hV, hr_zero, zero_mul, zero_mul]
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    refine ⟨⊥, isSpanningHFactor_bot_of_isEmpty _ _, ?_⟩
    have hdev : c.factorDeviation (⊥ : SimpleGraph V) = 0 := by
      rw [EdgeLabeling.factorDeviation_eq_zero_iff]
      intro i
      have hcnt : c.subgraphColorCount (⊥ : SimpleGraph V) i = 0 := by
        rw [EdgeLabeling.subgraphColorCount_def]
        simp
      rw [hcnt]
      simp
    rw [hdev]
    positivity
  · have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hH_bot : H = ⊥ := by
      ext x y
      simp only [bot_adj, iff_false]
      intro hxy
      exact hxy.ne (Subsingleton.elim x y)
    have hV_mul : Fintype.card V = (n * k) * Fintype.card W := by
      rw [hV]
      ring
    obtain ⟨F, hFH⟩ := hasHFactor_iff.mp (hasHFactor_top_of_card_mul_eq H hV_mul)
    have hF_ncard : F.edgeSet.ncard = 0 := by
      rw [ncard_edgeSet_eq_of_isSpanningHFactor hFH, hH_bot]
      simp
    have hdev : c.factorDeviation F = 0 := by
      rw [EdgeLabeling.factorDeviation_eq_zero_iff]
      intro i
      have hsum := c.sum_subgraphColorCount_eq_ncard (F := F) le_top
      rw [hF_ncard] at hsum
      have hi0 : c.subgraphColorCount F i = 0 :=
        Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      rw [hi0, hF_ncard]
      simp
    refine ⟨F, hFH, by rw [hdev]; positivity⟩
  · have hr_ge : 2 ≤ r := by omega
    by_cases hk1 : k = 1
    · subst hk1
      have hV_mul : Fintype.card V = n * Fintype.card W := by
        rw [hV]
        ring
      obtain ⟨F, hFH⟩ := hasHFactor_iff.mp (hasHFactor_top_of_card_mul_eq H hV_mul)
      have hdev : c.factorDeviation F = 0 :=
        c.factorDeviation_eq_zero_of_isSpanningHFactor_fin_one hFH
      refine ⟨F, hFH, by rw [hdev]; positivity⟩
    · have hk_ge : 2 ≤ k := by omega
      have hV' : Fintype.card V = n * r * k := by
        dsimp [r]
        rw [hV]
        ring
      obtain ⟨F, hFH, hdev⟩ :=
        exists_balanced_hFactor_of_isBalanced hk_ge hr_ge (rfl : Fintype.card W = r) hV' c hc
      refine ⟨F, hFH, hdev.trans_eq ?_⟩
      push_cast
      rfl

/-- Open question on uniformly balanced copies of bounded-degree spanning graphs (`k`, `d`, `Δ`;
note the source problem header also lists `r`, which does not appear in the body). -/
def BoundedDegreeBalancedCopyQuestion (k d Δ : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
      S.card = k → (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 →
      ∀ (c : TopEdgeLabeling (Fin n) (EuclideanSpace ℝ (Fin d))),
        (∀ e, c e ∈ S) → ‖factorSumVec c (⊤ : SimpleGraph (Fin n))‖ ≤ 1 →
        ∀ (H : SimpleGraph (Fin n)), (∀ v, (H.neighborSet v).ncard ≤ Δ) →
          ∃ f : Equiv.Perm (Fin n),
            ‖factorSumVec c (H.map f.toEmbedding)‖ ≤ C

/-- Definitional expansion of `BoundedDegreeBalancedCopyQuestion`. -/
theorem boundedDegreeBalancedCopyQuestion_def (k d Δ : ℕ) :
    BoundedDegreeBalancedCopyQuestion k d Δ =
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
          S.card = k → (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 →
          ∀ (c : TopEdgeLabeling (Fin n) (EuclideanSpace ℝ (Fin d))),
            (∀ e, c e ∈ S) → ‖factorSumVec c (⊤ : SimpleGraph (Fin n))‖ ≤ 1 →
            ∀ (H : SimpleGraph (Fin n)), (∀ v, (H.neighborSet v).ncard ≤ Δ) →
              ∃ f : Equiv.Perm (Fin n),
                ‖factorSumVec c (H.map f.toEmbedding)‖ ≤ C) := by
  rfl

/-- Logical characterization of `BoundedDegreeBalancedCopyQuestion`. -/
@[simp, grind =]
theorem boundedDegreeBalancedCopyQuestion_iff {k d Δ : ℕ} :
    BoundedDegreeBalancedCopyQuestion k d Δ ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))),
          S.card = k → (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 →
          ∀ (c : TopEdgeLabeling (Fin n) (EuclideanSpace ℝ (Fin d))),
            (∀ e, c e ∈ S) → ‖factorSumVec c (⊤ : SimpleGraph (Fin n))‖ ≤ 1 →
            ∀ (H : SimpleGraph (Fin n)), (∀ v, (H.neighborSet v).ncard ≤ Δ) →
              ∃ f : Equiv.Perm (Fin n),
                ‖factorSumVec c (H.map f.toEmbedding)‖ ≤ C := by
  rfl

/-- Base case `Δ = 0` of `BoundedDegreeBalancedCopyQuestion`: every graph of maximum degree `0` is
edgeless, so `C = 0` and the identity bijection work unconditionally. -/
theorem boundedDegreeBalancedCopyQuestion_zero (k d : ℕ) :
    BoundedDegreeBalancedCopyQuestion k d 0 := by
  rw [boundedDegreeBalancedCopyQuestion_iff]
  refine ⟨0, le_rfl, fun n _ _ _ c _ _ H hdeg ↦ ⟨Equiv.refl (Fin n), ?_⟩⟩
  have hH_bot : H = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hpos : 0 < (H.neighborSet u).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv⟩
    exact absurd (hdeg u) (by omega)
  have hmap_bot : H.map (Equiv.refl (Fin n)).toEmbedding = ⊥ := by
    ext u v
    simp [hH_bot]
  rw [hmap_bot, factorSumVec_eq_sum]
  simp

/-- Open question on uniform upper bounds for `H`-factor Euclidean colour sums under arbitrary
continuous unit-sphere colourings `c : E(K_{|W| * n}) → 𝕊^{d-1}` satisfying the global discrepancy
bound `‖factorSumVec c ⊤‖ ≤ α` without fixing a finite palette `S` in advance (the source prose
writes `E(H_{rn})` for the complete host graph `E(K_{rn})`). -/
def ContinuousSphereFactorBoundQuestion {W : Type*} [Fintype W] (d : ℕ) (H : SimpleGraph W) :
    Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (α : ℝ), 0 < n →
      ∀ (c : TopEdgeLabeling (Fin (Fintype.card W * n)) (EuclideanSpace ℝ (Fin d))),
        (∀ e, c e ∈ Metric.sphere 0 1) →
        ‖factorSumVec c (⊤ : SimpleGraph (Fin (Fintype.card W * n)))‖ ≤ α →
        ∃ F : SimpleGraph (Fin (Fintype.card W * n)),
          (⊤ : SimpleGraph (Fin (Fintype.card W * n))).IsSpanningHFactor F H ∧
          ‖factorSumVec c F‖ ≤ C + 2 * α / (n : ℝ)

/-- Definitional expansion of `ContinuousSphereFactorBoundQuestion`. -/
theorem continuousSphereFactorBoundQuestion_def {W : Type*} [Fintype W] (d : ℕ)
    (H : SimpleGraph W) :
    ContinuousSphereFactorBoundQuestion d H =
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (n : ℕ) (α : ℝ), 0 < n →
          ∀ (c : TopEdgeLabeling (Fin (Fintype.card W * n)) (EuclideanSpace ℝ (Fin d))),
            (∀ e, c e ∈ Metric.sphere 0 1) →
            ‖factorSumVec c (⊤ : SimpleGraph (Fin (Fintype.card W * n)))‖ ≤ α →
            ∃ F : SimpleGraph (Fin (Fintype.card W * n)),
              (⊤ : SimpleGraph (Fin (Fintype.card W * n))).IsSpanningHFactor F H ∧
              ‖factorSumVec c F‖ ≤ C + 2 * α / (n : ℝ)) := by
  rfl

/-- Logical characterization of `ContinuousSphereFactorBoundQuestion`. -/
@[simp, grind =]
theorem continuousSphereFactorBoundQuestion_iff {W : Type*} [Fintype W] {d : ℕ}
    {H : SimpleGraph W} :
    ContinuousSphereFactorBoundQuestion d H ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (n : ℕ) (α : ℝ), 0 < n →
          ∀ (c : TopEdgeLabeling (Fin (Fintype.card W * n)) (EuclideanSpace ℝ (Fin d))),
            (∀ e, c e ∈ Metric.sphere 0 1) →
            ‖factorSumVec c (⊤ : SimpleGraph (Fin (Fintype.card W * n)))‖ ≤ α →
            ∃ F : SimpleGraph (Fin (Fintype.card W * n)),
              (⊤ : SimpleGraph (Fin (Fintype.card W * n))).IsSpanningHFactor F H ∧
              ‖factorSumVec c F‖ ≤ C + 2 * α / (n : ℝ) := by
  rfl

/-- Base case `H = ⊥` of `ContinuousSphereFactorBoundQuestion`: an edgeless pattern graph admits an
edgeless factor `F = ⊥` with Euclidean colour sum `0 ≤ 0 + 2 * α / n`. -/
theorem continuousSphereFactorBoundQuestion_bot {W : Type*} [Fintype W] (d : ℕ) :
    ContinuousSphereFactorBoundQuestion d (⊥ : SimpleGraph W) := by
  rw [continuousSphereFactorBoundQuestion_iff]
  refine ⟨0, le_rfl, fun n α hn c _ hK ↦ ?_⟩
  have hα : 0 ≤ α := (norm_nonneg _).trans hK
  have hcard : Fintype.card (Fin (Fintype.card W * n)) = n * Fintype.card W := by
    rw [Fintype.card_fin, Nat.mul_comm]
  obtain ⟨F, hFH⟩ := hasHFactor_iff.mp (hasHFactor_top_of_card_mul_eq (⊥ : SimpleGraph W) hcard)
  have hF_ncard : F.edgeSet.ncard = 0 := by
    rw [ncard_edgeSet_eq_of_isSpanningHFactor hFH]
    simp
  have hF_empty : F.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hF_ncard
  have hF_bot : F = ⊥ := by
    ext u v
    rw [← mem_edgeSet, hF_empty]
    simp
  refine ⟨F, hFH, ?_⟩
  rw [hF_bot, factorSumVec_eq_sum]
  simp only [edgeFinset_bot, Finset.sum_empty, norm_zero, zero_add]
  positivity

end QuestionsAndProblems

section IntendedDomainNonVacuity

private lemma card_mod_fiber {k m : ℕ} (hk : 0 < k) (i : Fin k) :
    ((Finset.univ : Finset (Fin (k * m))).filter (fun t ↦ t.1 % k = i.1)).card = m := by
  let f : Fin m → Fin (k * m) := fun q ↦
    ⟨k * q.1 + i.1, by nlinarith [q.2, i.2]⟩
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    have hval := congrArg Fin.val h
    dsimp [f] at hval
    exact Fin.ext (Nat.mul_left_cancel hk (by omega))
  have hset : (Finset.univ : Finset (Fin (k * m))).filter (fun t ↦ t.1 % k = i.1) =
      Finset.univ.image f := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      have hdiv : t.1 / k < m := (Nat.div_lt_iff_lt_mul hk).mpr (by linarith [t.2])
      refine ⟨⟨t.1 / k, hdiv⟩, Fin.ext ?_⟩
      dsimp [f]
      have hmod := Nat.div_add_mod t.1 k
      omega
    · rintro ⟨q, rfl⟩
      dsimp [f]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- For every `k ≥ 1` and `r : ℕ`, the complete graph on `2 * r * k` vertices admits a genuinely
balanced `k`-edge-colouring in which each of the `k` colour classes contains exactly
`r * (2 * r * k - 1)` edges. -/
theorem exists_isBalanced_top_fin_two_mul {k r : ℕ} (hk : 1 ≤ k) :
    ∃ c : TopEdgeLabeling (Fin (2 * r * k)) (Fin k),
      c.IsEdgeCountBalanced ∧ ∀ i : Fin k,
        (c.labelGraph i).edgeSet.ncard = r * (2 * r * k - 1) := by
  classical
  let V := Fin (2 * r * k)
  let m := r * (2 * r * k - 1)
  have hcard_edges : Fintype.card (⊤ : SimpleGraph V).edgeSet = k * m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← coe_edgeFinset (G := (⊤ : SimpleGraph V)), Set.ncard_coe_finset,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
    have hmul : 2 * r * k * (2 * r * k - 1) = 2 * (k * m) := by
      dsimp [m]
      ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  let e_eq : (⊤ : SimpleGraph V).edgeSet ≃ Fin (k * m) := Fintype.equivFinOfCardEq hcard_edges
  let c : TopEdgeLabeling V (Fin k) :=
    EdgeLabeling.mk (fun u v huv ↦ ⟨(e_eq ⟨s(u, v), by simpa using huv⟩).1 % k,
      Nat.mod_lt _ hk⟩) (fun u v huv ↦ by simp [Sym2.eq_swap])
  have hcount : ∀ i : Fin k, (c.labelGraph i).edgeSet.ncard = m := fun i ↦ by
    rw [← coe_edgeFinset (G := c.labelGraph i), Set.ncard_coe_finset]
    let fib := (Finset.univ : Finset (Fin (k * m))).filter (fun t ↦ t.1 % k = i.1)
    let g : Fin (k * m) → Sym2 V := fun t ↦ (e_eq.symm t).1
    have hg_inj : Function.Injective g := Subtype.val_injective.comp e_eq.symm.injective
    have himg : (c.labelGraph i).edgeFinset = fib.image g := by
      ext e
      rw [mem_edgeFinset, Finset.mem_image]
      constructor
      · intro he
        induction e using Sym2.ind with | _ u v
        obtain ⟨huv, hcol⟩ := (EdgeLabeling.labelGraph_adj u v).mp he
        let e_sub : (⊤ : SimpleGraph V).edgeSet := ⟨s(u, v), huv⟩
        refine ⟨e_eq e_sub, ?_, by simp [g, e_sub]⟩
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
        have hget : c.get u v huv = i := hcol
        simp only [c, EdgeLabeling.get_mk] at hget
        exact congrArg Fin.val hget
      · rintro ⟨t, ht, rfl⟩
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases h_symm : e_eq.symm t with ⟨e₀, he₀⟩
        have hg_eq : g t = e₀ := by simp [g, h_symm]
        rw [hg_eq]
        induction e₀ using Sym2.ind with | _ u v
        have huv : (⊤ : SimpleGraph V).Adj u v := by simpa using he₀
        rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]
        refine ⟨huv, ?_⟩
        change c.get u v huv = i
        simp only [c, EdgeLabeling.get_mk]
        apply Fin.ext
        have heq : (⟨s(u, v), he₀⟩ : (⊤ : SimpleGraph V).edgeSet) = e_eq.symm t := h_symm.symm
        rw [heq, e_eq.apply_symm_apply]
        exact ht
    rw [himg, Finset.card_image_of_injective _ hg_inj, card_mod_fiber hk i]
  exact ⟨c, EdgeLabeling.isEdgeCountBalanced_iff.mpr fun i j ↦ (hcount i).trans (hcount j).symm,
    hcount⟩

/-- Concrete non-degenerate intended-domain instantiation for $3$-coloured $K_{18}$ (`k = 3`,
`r = 3`, `n = 2`) and triangle factors ($H = K_3$): there exists a balanced $3$-edge-colouring of
$K_{18}$ (with $51$ edges per colour) and a $K_3$-factor `F` satisfying the explicit uniform
deviation bound `(72 : ℝ) ^ (72 ^ 3)`. -/
theorem nonvacuity_triangle_factor_three_colors_fin_18 :
    ∃ (c : TopEdgeLabeling (Fin 18) (Fin 3)) (F : SimpleGraph (Fin 18)),
      c.IsEdgeCountBalanced ∧
      (∀ i : Fin 3, (c.labelGraph i).edgeSet.ncard = 51) ∧
      (⊤ : SimpleGraph (Fin 18)).IsSpanningHFactor F (⊤ : SimpleGraph (Fin 3)) ∧
      c.factorDeviation F ≤ (72 : ℝ) ^ (72 ^ 3) := by
  obtain ⟨c, hbal, hcnt⟩ := exists_isBalanced_top_fin_two_mul (k := 3) (r := 3) (by decide)
  obtain ⟨F, hFH, hdev⟩ := exists_balanced_hFactor_of_isBalanced (V := Fin (2 * 3 * 3))
    (W := Fin 3) (k := 3) (n := 2) (r := 3) (H := ⊤) (by decide) (by decide)
    (by simp) (by simp) c hbal
  norm_num at hdev
  exact ⟨c, F, hbal, hcnt, hFH, hdev⟩

/-- Concrete non-degenerate unit-sphere instantiation in `ℝ²` (`d = 2`, `k = 3`, `r = 3`, `n = 2`,
host graph $K_6$ with a regular triangle palette on `𝕊¹`), jointly inhabiting all hypotheses of
`exists_balanced_hFactor` and `exists_balanced_hFactor_simplex`. -/
theorem nonvacuity_unit_sphere_simplex_fin_six :
    ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
      (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (c : TopEdgeLabeling (Fin 6) (EuclideanSpace ℝ (Fin 2)))
      (F : SimpleGraph (Fin 6)),
      s.Regular ∧
      S.card = 3 ∧
      (S : Set (EuclideanSpace ℝ (Fin 2))) = Set.range s.points ∧
      (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.sphere 0 1 ∧
      (∀ e, c e ∈ S) ∧
      ‖factorSumVec c (⊤ : SimpleGraph (Fin 6))‖ = 0 ∧
      (⊤ : SimpleGraph (Fin 6)).IsSpanningHFactor F (⊤ : SimpleGraph (Fin 3)) ∧
      ‖factorSumVec c F‖ ≤ (48 : ℝ) ^ (48 ^ 3) := by
  classical
  let s := standardRegularUnitSimplex 2
  have hs : IsRegularUnitSimplex s := isRegularUnitSimplex_standardRegularUnitSimplex 2
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image s.points
  have hS_coe : (S : Set (EuclideanSpace ℝ (Fin 2))) = Set.range s.points := by
    simp [S]
  have hS_card : S.card = 3 := by
    rw [Finset.card_image_of_injective _ s.independent.injective, Finset.card_fin]
  have hS_sphere : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.sphere 0 1 := by
    rw [hS_coe]
    exact range_subset_sphere_of_isRegularUnitSimplex hs
  obtain ⟨c₀, hbal₀, -⟩ := exists_isBalanced_top_fin_two_mul (k := 3) (r := 1) (by decide)
  let c : TopEdgeLabeling (Fin 6) (EuclideanSpace ℝ (Fin 2)) :=
    simplexEmbeddedColoring c₀ s (by decide)
  have hcS : ∀ e, c e ∈ S := fun e ↦ by
    have hr := simplexEmbeddedColoring_mem_range c₀ s (by decide) e
    rwa [← Finset.mem_coe, hS_coe]
  have hzero : factorSumVec c (⊤ : SimpleGraph (Fin 6)) = 0 :=
    factorSumVec_top_simplexEmbeddedColoring_eq_zero (by decide) hbal₀ hs
  have hK0 : ‖factorSumVec c (⊤ : SimpleGraph (Fin 6))‖ ≤ (0 : ℝ) := by
    rw [hzero, norm_zero]
  obtain ⟨F, hFH, hF_norm⟩ := exists_balanced_hFactor_simplex (V := Fin 6) (W := Fin 3)
    (d := 2) (n := 2) (r := 3) (H := ⊤) (by decide) (by decide) (by decide) (by simp)
    hs.regular (range_subset_sphere_of_isRegularUnitSimplex hs) (by simp) c
    (simplexEmbeddedColoring_mem_range c₀ s (by decide)) hK0
  norm_num at hF_norm
  exact ⟨s, S, c, F, hs.regular, hS_card, hS_coe, hS_sphere, hcS, by rw [hzero, norm_zero],
    hFH, hF_norm⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2601_18789
