module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Calvo, Juan I. Montijano, Luis Rández, "On the order of Runge Kutta methods reusing last
stage", arXiv:2607.06788, https://arxiv.org/abs/2607.06788. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_06788.MethodFamilies

/-!
# Six-Stage Fifth-Order Dormand–Prince RKRLS Family, `DOPRI54`, and `New5`

Generic order-`5` reduction from Dormand–Prince simplifying assumptions (`D(1)`, `b_1 = 0`,
modified `C(2)` at stage `1`, `C(3)` away from stage `1`, quadrature exactness, and the
stage-`1` orthogonality relation), the 3-parameter `s = 6, p = 5` Dormand–Prince family
(`dopriFamilyTableau`), the order-`5` RKRLS subfamily (`b_0 = 0`), the classical `DOPRI54` method,
the exact rational order-`5` RKRLS witness `new5RationalTableau`, and exact/printed-decimal
analysis of the §4 `New5` test method.

## Main declarations

- `ButcherTableau.isOrder_five_of_dopri_conditions`: order-`5` sufficiency from Dormand–Prince
  simplifying assumptions.
- `lagrangeWeight5`, `dopriFamilyTableau`, `dopriFamilyTableau_weights_zero_eq`,
  `dopriFamilyTableau_isExplicit`, `dopriFamilyTableau_isNodeConsistent`,
  `dopriFamilyTableau_mulVec_nodes_apply`, `dopriFamilyTableau_mulVec_nodes_last`,
  `dopriFamilyTableau_lastRowVec_dot_nodes`, `dopriFamilyTableau_hasAdjointOrderOne`,
  `dopriFamilyTableau_isOrder_five`, `dopriFamilyTableau_isRKRLSOrder_three`,
  `not_dopriFamilyTableau_isRKRLSOrder_four`, `dopriFamilyTableau_subfamily_rkrlsOrder_five`.
- `dopri5Tableau`, `dopri5Tableau_eq_dopriFamily`, `dopri5Tableau_isExplicit`,
  `dopri5Tableau_isNodeConsistent`, `dopri5Tableau_isOrder_five`,
  `dopri5Tableau_isRKRLSOrder_three`, `not_dopri5Tableau_isRKRLSOrder_four`.
- `new5RationalTableau`, `new5RationalTableau_eq_dopriFamily`, `new5RationalTableau_isExplicit`,
  `new5RationalTableau_isNodeConsistent`, `new5RationalTableau_isOrder_five`,
  `new5RationalTableau_isRKRLSOrder_five`.
- `new5PaperC3`, `new5PaperC4`, `new5PaperC5`, `new5PaperExactTableau`,
  `new5PaperExactTableau_isExplicit`, `new5PaperExactTableau_isNodeConsistent`,
  `new5PaperExactTableau_isOrder_five`, `new5PaperExactTableau_isRKRLSOrder_five`,
  `abs_new5PaperExactTableau_node_four_lt`, `new5PaperPrintedTableau`,
  `new5PaperPrintedTableau_isOrder_five`, `new5PaperPrintedTableau_weights_zero_ne_zero`,
  `abs_new5PaperPrintedTableau_weights_zero_lt`,
  `not_new5PaperPrintedTableau_isRKRLSOrder_four`.

## Source correspondence

- `RK_ReusedStageV4.tex`:
  - §3.4 (lines 931–948): `ButcherTableau.isOrder_five_of_dopri_conditions`, `dopriFamilyTableau`,
    `dopriFamilyTableau_mulVec_nodes_apply`, `dopriFamilyTableau_hasAdjointOrderOne`,
    `dopriFamilyTableau_isOrder_five`, `dopriFamilyTableau_isRKRLSOrder_three`,
    `dopriFamilyTableau_subfamily_rkrlsOrder_five`, `dopri5Tableau`.
  - §4 (lines 950–975): `dopri5Tableau_isRKRLSOrder_three`, `not_dopri5Tableau_isRKRLSOrder_four`,
    `new5RationalTableau`, `new5PaperC3`, `new5PaperC4`, `new5PaperC5`, `new5PaperExactTableau`,
    `new5PaperPrintedTableau`.

## Formalization Notes

- §3.4 (line 939): writes `A c = c^2 / 2 - (c_2^2 / 2) e_1` instead of `e_2` (`e_1` in 0-indexed
  `Fin 6`, verified by `dopriFamilyTableau_mulVec_nodes_apply`).
- §4 (lines 966, 969–971): `New5` prints `p = 4` (typo for `p = 5`, matching §3.4 and line 974)
  and prints `c_5` to 38 decimal places, differing from the exact `b_1 = 0` root by `< 10^{-39}`
  (`abs_new5PaperExactTableau_node_four_lt`) and leaving `b_1 ≠ 0` at the printed decimal
  (`new5PaperPrintedTableau_weights_zero_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2607_06788

open _root_.ButcherTree _root_.ButcherTableau
open scoped Matrix

namespace ButcherTableau

section DopriOrderFive

/-- Generic order-`5` sufficiency for explicit Dormand–Prince-type tableaus: `D(1)`, `b₁ = 0`,
`C(2)` and `C(3)` away from stage `1`, quadrature exactness `Q(0), Q(2), Q(3), Q(4)`, and
`∑ i, b_i (1 - c_i) a_{i,1} = 0` imply `T.IsOrder 5`. -/
theorem isOrder_five_of_dopri_conditions {s : ℕ} {T : ButcherTableau s} (hs : 2 ≤ s)
    (hnc : T.IsNodeConsistent) (hD : T.HasAdjointOrderOne)
    (hb1 : T.weights ⟨1, hs⟩ = 0)
    (hc2 : ∀ i : Fin s, i.1 ≠ 1 → (T.matrix *ᵥ T.nodes) i = T.nodes i ^ 2 / 2)
    (hc3 : ∀ i : Fin s, i.1 ≠ 1 →
      (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i = T.nodes i ^ 3 / 3)
    (hQ0 : T.IsOrderOne)
    (hQ2 : (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3)
    (hQ3 : (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4)
    (hQ4 : (∑ i : Fin s, T.weights i * T.nodes i ^ 4) = 1 / 5)
    (hA1 : (∑ i : Fin s, T.weights i * (1 - T.nodes i) * T.matrix i ⟨1, hs⟩) = 0) :
    T.IsOrder 5 := by
  let idx1 : Fin s := ⟨1, hs⟩
  have hAc_mul : ∀ g : Fin s → ℝ,
      (∑ i : Fin s, T.weights i * g i * (T.matrix *ᵥ T.nodes) i) =
        ∑ i : Fin s, T.weights i * g i * (T.nodes i ^ 2 / 2) := fun g ↦
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i = idx1
      · subst hi; simp only [idx1, hb1, zero_mul]
      · rw [hc2 i (fun h ↦ hi (Fin.ext h))]
  have hAc2_mul : ∀ g : Fin s → ℝ,
      (∑ i : Fin s, T.weights i * g i * (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i) =
        ∑ i : Fin s, T.weights i * g i * (T.nodes i ^ 3 / 3) := fun g ↦
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i = idx1
      · subst hi; simp only [idx1, hb1, zero_mul]
      · rw [hc3 i (fun h ↦ hi (Fin.ext h))]
  have hdiff34 : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * T.nodes j ^ 3) = 1 / 20 := by
    have hs34 : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * T.nodes j ^ 3) =
        (∑ j : Fin s, T.weights j * T.nodes j ^ 3) -
          ∑ j : Fin s, T.weights j * T.nodes j ^ 4 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs34, hQ3, hQ4]; norm_num
  have hfork : (∑ i : Fin s, T.weights i * T.nodes i * (T.matrix *ᵥ T.nodes) i) = 1 / 8 := by
    rw [hAc_mul T.nodes]
    have hs : (∑ i : Fin s, T.weights i * T.nodes i * (T.nodes i ^ 2 / 2)) =
        (1 / 2) * ∑ i : Fin s, T.weights i * T.nodes i ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, hQ3]; norm_num
  have h2 := hD.isOrderTwo_of_isOrderOne hnc hQ0
  have h3 := hD.isOrderThree_of_isOrderTwo h2 hQ2
  have h4 := hD.isOrder_four_of_isOrderThree hnc h3 hQ3 hfork
  let k₁ : ℝ := (T.matrix *ᵥ T.nodes) idx1 - T.nodes idx1 ^ 2 / 2
  have hAc_full : ∀ j : Fin s,
      (T.matrix *ᵥ T.nodes) j = T.nodes j ^ 2 / 2 + (if j = idx1 then k₁ else 0) := fun j ↦ by
    by_cases hj : j = idx1
    · subst hj; simp [k₁]
    · simp [hj, hc2 j (fun h ↦ hj (Fin.ext h))]
  have hA2c : ∀ i : Fin s, (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i =
      (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i / 2 + k₁ * T.matrix i idx1 := fun i ↦ by
    have hm1 : (T.matrix *ᵥ (T.matrix *ᵥ T.nodes)) i =
        ∑ j : Fin s, T.matrix i j * (T.nodes j ^ 2 / 2 + (if j = idx1 then k₁ else 0)) := by
      change (∑ j : Fin s, T.matrix i j * (T.matrix *ᵥ T.nodes) j) = _
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hAc_full j]
    rw [hm1]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc', mul_comm k₁]
  have hA1_c : (∑ i : Fin s, T.weights i * T.nodes i * T.matrix i idx1) = 0 := by
    have hbA1 : (∑ i : Fin s, T.weights i * T.matrix i idx1) = 0 := by
      rw [hD idx1]; simp only [idx1, hb1, zero_mul]
    have hs : (∑ i : Fin s, T.weights i * T.nodes i * T.matrix i idx1) =
        (∑ i : Fin s, T.weights i * T.matrix i idx1) -
          ∑ i : Fin s, T.weights i * (1 - T.nodes i) * T.matrix i idx1 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, hbA1, hA1, sub_zero]
  rw [isOrder_five_iff hnc]
  refine ⟨h4, hQ4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAc_mul (fun i ↦ T.nodes i ^ 2)]
    have hs : (∑ i : Fin s, T.weights i * T.nodes i ^ 2 * (T.nodes i ^ 2 / 2)) =
        (1 / 2) * ∑ i : Fin s, T.weights i * T.nodes i ^ 4 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, hQ4]; norm_num
  · have hs1 : (∑ i : Fin s, T.weights i * (T.matrix *ᵥ T.nodes) i ^ 2) =
        ∑ i : Fin s, T.weights i * (T.nodes i ^ 2 / 2) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i = idx1
        · subst hi; simp only [idx1, hb1, zero_mul]
        · rw [hc2 i (fun h ↦ hi (Fin.ext h))]
    have hs2 : (∑ i : Fin s, T.weights i * (T.nodes i ^ 2 / 2) ^ 2) =
        (1 / 4) * ∑ i : Fin s, T.weights i * T.nodes i ^ 4 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs1, hs2, hQ4]; norm_num
  · rw [hAc2_mul T.nodes]
    have hs : (∑ i : Fin s, T.weights i * T.nodes i * (T.nodes i ^ 3 / 3)) =
        (1 / 3) * ∑ i : Fin s, T.weights i * T.nodes i ^ 4 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, hQ4]; norm_num
  · simp_rw [hA2c, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin s, T.weights i * T.nodes i *
          ((T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i / 2)) = 1 / 30 := by
      have hs : (∑ i : Fin s, T.weights i * T.nodes i *
            ((T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i / 2)) =
          (1 / 2) * ∑ i : Fin s,
            T.weights i * T.nodes i * (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs, hAc2_mul T.nodes]
      have hs' : (∑ i : Fin s, T.weights i * T.nodes i * (T.nodes i ^ 3 / 3)) =
          (1 / 3) * ∑ i : Fin s, T.weights i * T.nodes i ^ 4 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs', hQ4]; norm_num
    have h2 : (∑ i : Fin s, T.weights i * T.nodes i * (k₁ * T.matrix i idx1)) = 0 := by
      have hs : (∑ i : Fin s, T.weights i * T.nodes i * (k₁ * T.matrix i idx1)) =
          k₁ * ∑ i : Fin s, T.weights i * T.nodes i * T.matrix i idx1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hs, hA1_c, mul_zero]
    rw [h1, h2, add_zero]
  · rw [hD.sum_weights_mulVec, hdiff34]
  · rw [hD.sum_weights_mulVec]
    have hs1 : (∑ j : Fin s, T.weights j * (1 - T.nodes j) *
          (T.nodes j * (T.matrix *ᵥ T.nodes) j)) =
        ∑ j : Fin s, T.weights j * ((1 - T.nodes j) * T.nodes j) * (T.matrix *ᵥ T.nodes) j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, hAc_mul (fun j ↦ (1 - T.nodes j) * T.nodes j)]
    have hs2 : (∑ j : Fin s, T.weights j * ((1 - T.nodes j) * T.nodes j) *
          (T.nodes j ^ 2 / 2)) =
        (1 / 2) * ∑ j : Fin s, T.weights j * (1 - T.nodes j) * T.nodes j ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs2, hdiff34]; norm_num
  · rw [hD.sum_weights_mulVec, hAc2_mul (fun j ↦ 1 - T.nodes j)]
    have hs : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * (T.nodes j ^ 3 / 3)) =
        (1 / 3) * ∑ j : Fin s, T.weights j * (1 - T.nodes j) * T.nodes j ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs, hdiff34]; norm_num
  · rw [hD.sum_weights_mulVec]
    simp_rw [hA2c, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin s, T.weights j * (1 - T.nodes j) *
          ((T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2)) j / 2)) = 1 / 120 := by
      have hs : (∑ j : Fin s, T.weights j * (1 - T.nodes j) *
            ((T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2)) j / 2)) =
          (1 / 2) * ∑ j : Fin s, T.weights j * (1 - T.nodes j) *
            (T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2)) j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs, hAc2_mul (fun j ↦ 1 - T.nodes j)]
      have hs' : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * (T.nodes j ^ 3 / 3)) =
          (1 / 3) * ∑ j : Fin s, T.weights j * (1 - T.nodes j) * T.nodes j ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs', hdiff34]; norm_num
    have h2 : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * (k₁ * T.matrix j idx1)) = 0 := by
      have hs : (∑ j : Fin s, T.weights j * (1 - T.nodes j) * (k₁ * T.matrix j idx1)) =
          k₁ * ∑ j : Fin s, T.weights j * (1 - T.nodes j) * T.matrix j idx1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs, hA1, mul_zero]
    rw [h1, h2, add_zero]

end DopriOrderFive

end ButcherTableau

open ButcherTableau

section DopriHelpers

private lemma sum_univ_six (f : Fin 6 → ℝ) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = _; ring

/-- Quadrature weight `∫₀¹ L_x(t) dt` of the degree-3 Lagrange basis polynomial at node `x` over
`{x, y₁, y₂, y₃}` for 6-stage fifth-order Dormand–Prince methods (`b₁ = 0`). -/
noncomputable def lagrangeWeight5 (x y₁ y₂ y₃ : ℝ) : ℝ :=
  (1 / 5 - (y₁ + y₂ + y₃) / 4 + (y₁ * y₂ + y₂ * y₃ + y₁ * y₃) / 3 - y₁ * y₂ * y₃ / 2) /
    (x * (x - y₁) * (x - y₂) * (x - y₃))

lemma lagrangeWeight5_def (x y₁ y₂ y₃ : ℝ) : lagrangeWeight5 x y₁ y₂ y₃ =
    (1 / 5 - (y₁ + y₂ + y₃) / 4 + (y₁ * y₂ + y₂ * y₃ + y₁ * y₃) / 3 - y₁ * y₂ * y₃ / 2) /
      (x * (x - y₁) * (x - y₂) * (x - y₃)) := rfl

private lemma dopri_vandermonde_one (c₃ r₁ r₂ : ℝ) (hc3 : c₃ ≠ 0) :
    9 * (c₃ * r₁ - r₂) / (2 * c₃ ^ 2) * (2 / 3 * c₃) +
      (3 * r₂ - 2 * c₃ * r₁) / c₃ ^ 2 * c₃ = r₁ := by
  field_simp; ring

private lemma dopri_vandermonde_two (c₃ r₁ r₂ : ℝ) (hc3 : c₃ ≠ 0) :
    9 * (c₃ * r₁ - r₂) / (2 * c₃ ^ 2) * (2 / 3 * c₃) ^ 2 +
      (3 * r₂ - 2 * c₃ * r₁) / c₃ ^ 2 * c₃ ^ 2 = r₂ := by
  field_simp; ring

private lemma dopri_quad_identities {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0) (hc4 : c₄ ≠ 0)
    (hc5 : c₅ ≠ 0) (hc3_1 : c₃ ≠ 1) (hc4_1 : c₄ ≠ 1) (hc5_1 : c₅ ≠ 1)
    (h34 : c₃ ≠ c₄) (h35 : c₃ ≠ c₅) (h45 : c₄ ≠ c₅) :
    let b₂ := lagrangeWeight5 c₃ c₄ c₅ 1
    let b₃ := lagrangeWeight5 c₄ c₃ c₅ 1
    let b₄ := lagrangeWeight5 c₅ c₃ c₄ 1
    let b₅ := lagrangeWeight5 1 c₃ c₄ c₅
    b₂ * c₃ + b₃ * c₄ + b₄ * c₅ + b₅ = 1 / 2 ∧
      b₂ * c₃ ^ 2 + b₃ * c₄ ^ 2 + b₄ * c₅ ^ 2 + b₅ = 1 / 3 ∧
      b₂ * c₃ ^ 3 + b₃ * c₄ ^ 3 + b₄ * c₅ ^ 3 + b₅ = 1 / 4 ∧
      b₂ * c₃ ^ 4 + b₃ * c₄ ^ 4 + b₄ * c₅ ^ 4 + b₅ = 1 / 5 ∧
      1 - b₂ - b₃ - b₄ - b₅ =
        ((5 - 10 * c₃ - 10 * c₄ + 30 * c₃ * c₄) * c₅ -
          (3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄)) / (60 * c₃ * c₄ * c₅) := by
  intro b₂ b₃ b₄ b₅
  set d34 := c₃ - c₄; set d35 := c₃ - c₅; set d45 := c₄ - c₅
  set e3 := 1 - c₃; set e4 := 1 - c₄; set e5 := 1 - c₅
  have hd34 : d34 ≠ 0 := sub_ne_zero.mpr h34
  have hd35 : d35 ≠ 0 := sub_ne_zero.mpr h35
  have hd45 : d45 ≠ 0 := sub_ne_zero.mpr h45
  have he3 : e3 ≠ 0 := sub_ne_zero.mpr hc3_1.symm
  have he4 : e4 ≠ 0 := sub_ne_zero.mpr hc4_1.symm
  have he5 : e5 ≠ 0 := sub_ne_zero.mpr hc5_1.symm
  have hs1 : c₃ - 1 = -e3 := by dsimp only [e3]; ring
  have hs2 : c₄ - c₃ = -d34 := by dsimp only [d34]; ring
  have hs3 : c₄ - 1 = -e4 := by dsimp only [e4]; ring
  have hs4 : c₅ - c₃ = -d35 := by dsimp only [d35]; ring
  have hs5 : c₅ - c₄ = -d45 := by dsimp only [d45]; ring
  have hs6 : c₅ - 1 = -e5 := by dsimp only [e5]; ring
  have hb_rw :
      (b₂ = (1 / 5 - (c₄ + c₅ + 1) / 4 + (c₄ * c₅ + c₅ + c₄) / 3 - c₄ * c₅ / 2) /
          (c₃ * d34 * d35 * (-e3))) ∧
        (b₃ = (1 / 5 - (c₃ + c₅ + 1) / 4 + (c₃ * c₅ + c₅ + c₃) / 3 - c₃ * c₅ / 2) /
          (c₄ * (-d34) * d45 * (-e4))) ∧
        (b₄ = (1 / 5 - (c₃ + c₄ + 1) / 4 + (c₃ * c₄ + c₄ + c₃) / 3 - c₃ * c₄ / 2) /
          (c₅ * (-d35) * (-d45) * (-e5))) ∧
        (b₅ = (1 / 5 - (c₃ + c₄ + c₅) / 4 + (c₃ * c₄ + c₄ * c₅ + c₃ * c₅) / 3 -
            c₃ * c₄ * c₅ / 2) / (e3 * e4 * e5)) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [b₂, b₃, b₄, b₅, lagrangeWeight5] <;>
      simp only [mul_one, one_mul, hs1, hs2, hs3, hs4, hs5, hs6] <;> rfl
  rcases hb_rw with ⟨hb2_eq, hb3_eq, hb4_eq, hb5_eq⟩
  rw [hb2_eq, hb3_eq, hb4_eq, hb5_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (field_simp; dsimp only [d34, d35, d45, e3, e4, e5]; ring)

end DopriHelpers

section DopriFamily

/-- Three-parameter family of explicit 6-stage, order-5 Dormand–Prince Runge–Kutta tableaus
(`s = 6`, `p = 5`, `c₁ = 2 / 3 * c₃`, `c₅ = 1`, `b₁ = 0`, satisfying `D(1)` and modified `C(2)` at
stage `1`). -/
noncomputable def dopriFamilyTableau (c₃ c₄ c₅ : ℝ) : ButcherTableau 6 where
  matrix := Matrix.of fun i j ↦
    let b3 := lagrangeWeight5 c₄ c₃ c₅ 1
    let b4 := lagrangeWeight5 c₅ c₃ c₄ 1
    let b5 := lagrangeWeight5 1 c₃ c₄ c₅
    let a31 := 3 * c₄ ^ 2 * (3 * c₃ - 2 * c₄) / (4 * c₃ ^ 2)
    let a32 := (c₄ ^ 2 / 2 - a31 * ((2 / 3) * c₃)) / c₃
    let a43 := c₅ * (c₅ - c₃) * (c₅ - c₄) * (2 - 5 * c₃) /
      (2 * c₄ * (c₄ - c₃) * (3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄))
    let r41 := c₅ ^ 2 / 2 - a43 * c₄
    let r42 := c₅ ^ 3 / 3 - a43 * c₄ ^ 2
    let a41 := 9 * (c₃ * r41 - r42) / (2 * c₃ ^ 2)
    let a42 := (3 * r42 - 2 * c₃ * r41) / c₃ ^ 2
    let a54 := b4 * (1 - c₅) / b5
    let a53 := (b3 * (1 - c₄) - b4 * a43) / b5
    let r51 := 1 / 2 - a53 * c₄ - a54 * c₅
    let r52 := 1 / 3 - a53 * c₄ ^ 2 - a54 * c₅ ^ 2
    let a51 := 9 * (c₃ * r51 - r52) / (2 * c₃ ^ 2)
    let a52 := (3 * r52 - 2 * c₃ * r51) / c₃ ^ 2
    match i.1, j.1 with
    | 1, 0 => (2 / 3) * c₃
    | 2, 0 => c₃ / 4 | 2, 1 => (3 / 4) * c₃
    | 3, 0 => c₄ - a31 - a32 | 3, 1 => a31 | 3, 2 => a32
    | 4, 0 => c₅ - a41 - a42 - a43 | 4, 1 => a41 | 4, 2 => a42 | 4, 3 => a43
    | 5, 0 => 1 - a51 - a52 - a53 - a54 | 5, 1 => a51 | 5, 2 => a52 | 5, 3 => a53 | 5, 4 => a54
    | _, _ => 0
  weights := fun i ↦
    let b2 := lagrangeWeight5 c₃ c₄ c₅ 1
    let b3 := lagrangeWeight5 c₄ c₃ c₅ 1
    let b4 := lagrangeWeight5 c₅ c₃ c₄ 1
    let b5 := lagrangeWeight5 1 c₃ c₄ c₅
    match i.1 with | 0 => 1 - b2 - b3 - b4 - b5 | 1 => 0 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5
  nodes := fun i ↦ match i.1 with
    | 0 => 0 | 1 => (2 / 3) * c₃ | 2 => c₃ | 3 => c₄ | 4 => c₅ | _ => 1

lemma dopriFamilyTableau_def (c₃ c₄ c₅ : ℝ) : dopriFamilyTableau c₃ c₄ c₅ =
    ⟨(dopriFamilyTableau c₃ c₄ c₅).matrix, (dopriFamilyTableau c₃ c₄ c₅).weights,
      (dopriFamilyTableau c₃ c₄ c₅).nodes⟩ := rfl

@[simp, grind =] lemma dopriFamilyTableau_matrix_apply (c₃ c₄ c₅ : ℝ) (i j : Fin 6) :
    (dopriFamilyTableau c₃ c₄ c₅).matrix i j =
      let b3 := lagrangeWeight5 c₄ c₃ c₅ 1
      let b4 := lagrangeWeight5 c₅ c₃ c₄ 1
      let b5 := lagrangeWeight5 1 c₃ c₄ c₅
      let a31 := 3 * c₄ ^ 2 * (3 * c₃ - 2 * c₄) / (4 * c₃ ^ 2)
      let a32 := (c₄ ^ 2 / 2 - a31 * ((2 / 3) * c₃)) / c₃
      let a43 := c₅ * (c₅ - c₃) * (c₅ - c₄) * (2 - 5 * c₃) /
        (2 * c₄ * (c₄ - c₃) * (3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄))
      let r41 := c₅ ^ 2 / 2 - a43 * c₄
      let r42 := c₅ ^ 3 / 3 - a43 * c₄ ^ 2
      let a41 := 9 * (c₃ * r41 - r42) / (2 * c₃ ^ 2)
      let a42 := (3 * r42 - 2 * c₃ * r41) / c₃ ^ 2
      let a54 := b4 * (1 - c₅) / b5
      let a53 := (b3 * (1 - c₄) - b4 * a43) / b5
      let r51 := 1 / 2 - a53 * c₄ - a54 * c₅
      let r52 := 1 / 3 - a53 * c₄ ^ 2 - a54 * c₅ ^ 2
      let a51 := 9 * (c₃ * r51 - r52) / (2 * c₃ ^ 2)
      let a52 := (3 * r52 - 2 * c₃ * r51) / c₃ ^ 2
      match i.1, j.1 with
      | 1, 0 => (2 / 3) * c₃
      | 2, 0 => c₃ / 4 | 2, 1 => (3 / 4) * c₃
      | 3, 0 => c₄ - a31 - a32 | 3, 1 => a31 | 3, 2 => a32
      | 4, 0 => c₅ - a41 - a42 - a43 | 4, 1 => a41 | 4, 2 => a42 | 4, 3 => a43
      | 5, 0 => 1 - a51 - a52 - a53 - a54 | 5, 1 => a51 | 5, 2 => a52 | 5, 3 => a53
      | 5, 4 => a54 | _, _ => 0 := rfl

@[simp, grind =] lemma dopriFamilyTableau_weights_apply (c₃ c₄ c₅ : ℝ) (i : Fin 6) :
    (dopriFamilyTableau c₃ c₄ c₅).weights i =
      let b2 := lagrangeWeight5 c₃ c₄ c₅ 1
      let b3 := lagrangeWeight5 c₄ c₃ c₅ 1
      let b4 := lagrangeWeight5 c₅ c₃ c₄ 1
      let b5 := lagrangeWeight5 1 c₃ c₄ c₅
      match i.1 with
      | 0 => 1 - b2 - b3 - b4 - b5 | 1 => 0 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := rfl

@[simp, grind =] lemma dopriFamilyTableau_nodes_apply (c₃ c₄ c₅ : ℝ) (i : Fin 6) :
    (dopriFamilyTableau c₃ c₄ c₅).nodes i = match i.1 with
      | 0 => 0 | 1 => (2 / 3) * c₃ | 2 => c₃ | 3 => c₄ | 4 => c₅ | _ => 1 := rfl

/-- Closed-form expression for `(dopriFamilyTableau c₃ c₄ c₅).weights 0`. -/
theorem dopriFamilyTableau_weights_zero_eq {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0) (hc4 : c₄ ≠ 0)
    (hc5 : c₅ ≠ 0) (hc3_1 : c₃ ≠ 1) (hc4_1 : c₄ ≠ 1) (hc5_1 : c₅ ≠ 1)
    (h34 : c₃ ≠ c₄) (h35 : c₃ ≠ c₅) (h45 : c₄ ≠ c₅) :
    (dopriFamilyTableau c₃ c₄ c₅).weights 0 =
      ((5 - 10 * c₃ - 10 * c₄ + 30 * c₃ * c₄) * c₅ -
        (3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄)) / (60 * c₃ * c₄ * c₅) :=
  (dopri_quad_identities hc3 hc4 hc5 hc3_1 hc4_1 hc5_1 h34 h35 h45).2.2.2.2

/-- Every member of `dopriFamilyTableau` is explicit. -/
theorem dopriFamilyTableau_isExplicit (c₃ c₄ c₅ : ℝ) :
    (dopriFamilyTableau c₃ c₄ c₅).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

/-- Every member of `dopriFamilyTableau` is node-consistent. -/
theorem dopriFamilyTableau_isNodeConsistent (c₃ c₄ c₅ : ℝ) :
    (dopriFamilyTableau c₃ c₄ c₅).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [sum_univ_six]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk,
      dopriFamilyTableau_nodes_apply, dopriFamilyTableau_matrix_apply] <;>
    norm_num
  all_goals ring

private lemma dopriFamily_mulVec_nodes_sq_ge2 {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0)
    {i : Fin 6} (hi : i.1 ≠ 1) :
    ((dopriFamilyTableau c₃ c₄ c₅).matrix *ᵥ
      (fun j ↦ (dopriFamilyTableau c₃ c₄ c₅).nodes j ^ 2)) i =
      (dopriFamilyTableau c₃ c₄ c₅).nodes i ^ 3 / 3 := by
  fin_cases i
  · simp [Matrix.mulVec, dotProduct]
  · exact False.elim (hi rfl)
  · simp [Matrix.mulVec, dotProduct, sum_univ_six]; ring
  · simp [Matrix.mulVec, dotProduct, sum_univ_six]; field_simp; ring
  · simp only [Matrix.mulVec, dotProduct, sum_univ_six, dopriFamilyTableau_matrix_apply,
      dopriFamilyTableau_nodes_apply]
    norm_num
    rw [dopri_vandermonde_two c₃ _ _ hc3]; ring
  · simp only [Matrix.mulVec, dotProduct, sum_univ_six, dopriFamilyTableau_matrix_apply,
      dopriFamilyTableau_nodes_apply]
    norm_num
    rw [dopri_vandermonde_two c₃ _ _ hc3]; ring

/-- Modified `C(2)` for `dopriFamilyTableau` (§3.4 line 939 erratum: the defect occurs at `e_2`
= index `1`, not `e_1` = index `0`):
`(T.matrix *ᵥ T.nodes) i = T.nodes i ^ 2 / 2 - (T.nodes 1 ^ 2 / 2) * (if i.1 = 1 then 1 else 0)`. -/
theorem dopriFamilyTableau_mulVec_nodes_apply {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0) (i : Fin 6) :
    ((dopriFamilyTableau c₃ c₄ c₅).matrix *ᵥ (dopriFamilyTableau c₃ c₄ c₅).nodes) i =
      (dopriFamilyTableau c₃ c₄ c₅).nodes i ^ 2 / 2 -
        ((dopriFamilyTableau c₃ c₄ c₅).nodes 1 ^ 2 / 2) * (if i.1 = 1 then 1 else 0) := by
  fin_cases i
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, sum_univ_six]
  · simp [Matrix.mulVec, dotProduct, sum_univ_six]; ring
  · simp [Matrix.mulVec, dotProduct, sum_univ_six]; field_simp; ring
  · simp only [Matrix.mulVec, dotProduct, sum_univ_six, dopriFamilyTableau_matrix_apply,
      dopriFamilyTableau_nodes_apply]
    norm_num
    rw [dopri_vandermonde_one c₃ _ _ hc3]; ring
  · simp only [Matrix.mulVec, dotProduct, sum_univ_six, dopriFamilyTableau_matrix_apply,
      dopriFamilyTableau_nodes_apply]
    norm_num
    rw [dopri_vandermonde_one c₃ _ _ hc3]; ring

/-- Last-stage evaluation `(T.matrix *ᵥ T.nodes) 5 = 1 / 2` for `dopriFamilyTableau`. -/
theorem dopriFamilyTableau_mulVec_nodes_last {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0) :
    ((dopriFamilyTableau c₃ c₄ c₅).matrix *ᵥ (dopriFamilyTableau c₃ c₄ c₅).nodes) 5 = 1 / 2 := by
  rw [dopriFamilyTableau_mulVec_nodes_apply hc3 5]; norm_num

/-- Every `dopriFamilyTableau` satisfies `a^T c = 1 / 2`. -/
theorem dopriFamilyTableau_lastRowVec_dot_nodes {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0) :
    dotProduct (lastRowVec (dopriFamilyTableau c₃ c₄ c₅)) (dopriFamilyTableau c₃ c₄ c₅).nodes =
      1 / 2 := by
  have h : dotProduct (lastRowVec (dopriFamilyTableau c₃ c₄ c₅))
      (dopriFamilyTableau c₃ c₄ c₅).nodes =
      ((dopriFamilyTableau c₃ c₄ c₅).matrix *ᵥ (dopriFamilyTableau c₃ c₄ c₅).nodes) 5 := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ButcherTableau.lastRowVec_apply _ (by decide : 0 < 6)]
    rfl
  rw [h, dopriFamilyTableau_mulVec_nodes_last hc3]

/-- Under the 11 nondegeneracy conditions on `(c₃, c₄, c₅)`, `dopriFamilyTableau c₃ c₄ c₅`
satisfies Butcher's adjoint simplifying assumption `D(1)`. -/
theorem dopriFamilyTableau_hasAdjointOrderOne {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0) (hc4 : c₄ ≠ 0)
    (hc5 : c₅ ≠ 0) (hc3_1 : c₃ ≠ 1) (hc4_1 : c₄ ≠ 1) (hc5_1 : c₅ ≠ 1)
    (h34 : c₃ ≠ c₄) (h35 : c₃ ≠ c₅) (h45 : c₄ ≠ c₅)
    (hb5n : 1 / 5 - (c₃ + c₄ + c₅) / 4 + (c₃ * c₄ + c₄ * c₅ + c₃ * c₅) / 3 -
      c₃ * c₄ * c₅ / 2 ≠ 0) :
    (dopriFamilyTableau c₃ c₄ c₅).HasAdjointOrderOne := by
  let T := dopriFamilyTableau c₃ c₄ c₅
  have hQ := dopri_quad_identities hc3 hc4 hc5 hc3_1 hc4_1 hc5_1 h34 h35 h45
  have hb1 : T.weights 1 = 0 := rfl
  have hb5 : T.weights 5 ≠ 0 := by
    simp only [T, dopriFamilyTableau_weights_apply, lagrangeWeight5]
    norm_num
    exact ⟨hb5n, ⟨sub_ne_zero.mpr hc3_1.symm, sub_ne_zero.mpr hc4_1.symm⟩,
      sub_ne_zero.mpr hc5_1.symm⟩
  have hD5 : (∑ i : Fin 6, T.weights i * T.matrix i 5) = T.weights 5 * (1 - T.nodes 5) := by
    simp [T]
  have hD4 : (∑ i : Fin 6, T.weights i * T.matrix i 4) = T.weights 4 * (1 - T.nodes 4) := by
    rw [sum_univ_six]
    have h0 : T.matrix 0 4 = 0 := rfl
    have h1 : T.matrix 1 4 = 0 := rfl
    have h2 : T.matrix 2 4 = 0 := rfl
    have h3 : T.matrix 3 4 = 0 := rfl
    have h4 : T.matrix 4 4 = 0 := rfl
    have h5 : T.matrix 5 4 = T.weights 4 * (1 - T.nodes 4) / T.weights 5 := rfl
    rw [h0, h1, h2, h3, h4, h5]
    field_simp; ring
  have hD3 : (∑ i : Fin 6, T.weights i * T.matrix i 3) = T.weights 3 * (1 - T.nodes 3) := by
    rw [sum_univ_six]
    have h0 : T.matrix 0 3 = 0 := rfl
    have h1 : T.matrix 1 3 = 0 := rfl
    have h2 : T.matrix 2 3 = 0 := rfl
    have h3 : T.matrix 3 3 = 0 := rfl
    have h5 : T.matrix 5 3 =
        (T.weights 3 * (1 - T.nodes 3) - T.weights 4 * T.matrix 4 3) / T.weights 5 := rfl
    rw [h0, h1, h2, h3, h5]
    field_simp; ring
  let d : Fin 6 → ℝ := fun j ↦ (∑ i : Fin 6, T.weights i * T.matrix i j) -
    T.weights j * (1 - T.nodes j)
  have hd3 : d 3 = 0 := sub_eq_zero.mpr hD3
  have hd4 : d 4 = 0 := sub_eq_zero.mpr hD4
  have hd5 : d 5 = 0 := sub_eq_zero.mpr hD5
  have hQ0 : (∑ i : Fin 6, T.weights i) = 1 := by
    simp [T, sum_univ_six]; ring
  have hQ1 : (∑ i : Fin 6, T.weights i * T.nodes i) = 1 / 2 := by
    simpa [T, sum_univ_six, lagrangeWeight5] using hQ.1
  have hQ2 : (∑ i : Fin 6, T.weights i * T.nodes i ^ 2) = 1 / 3 := by
    simpa [T, sum_univ_six, lagrangeWeight5] using hQ.2.1
  have hQ3 : (∑ i : Fin 6, T.weights i * T.nodes i ^ 3) = 1 / 4 := by
    simpa [T, sum_univ_six, lagrangeWeight5] using hQ.2.2.1
  have hnc := dopriFamilyTableau_isNodeConsistent c₃ c₄ c₅
  have hsum0 : (∑ j : Fin 6, d j) = 0 := by
    have h1 : (∑ j : Fin 6, ∑ i : Fin 6, T.weights i * T.matrix i j) =
        ∑ i : Fin 6, T.weights i * T.nodes i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← ButcherTableau.isNodeConsistent_iff.mp hnc i]
    have h2 : (∑ j : Fin 6, T.weights j * (1 - T.nodes j)) =
        (∑ j : Fin 6, T.weights j) - ∑ j : Fin 6, T.weights j * T.nodes j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [d, Finset.sum_sub_distrib, h1, h2, hQ0, hQ1]; norm_num
  have hsum1 : (∑ j : Fin 6, d j * T.nodes j) = 0 := by
    have h1 : (∑ j : Fin 6, (∑ i : Fin 6, T.weights i * T.matrix i j) * T.nodes j) =
        ∑ i : Fin 6, T.weights i * (T.matrix *ᵥ T.nodes) i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have h1' : (∑ i : Fin 6, T.weights i * (T.matrix *ᵥ T.nodes) i) = 1 / 6 := by
      have hm : (∑ i : Fin 6, T.weights i * (T.matrix *ᵥ T.nodes) i) =
          (1 / 2) * ∑ i : Fin 6, T.weights i * T.nodes i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = 1
        · subst hi; simp [hb1]
        · have hi1 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
          rw [dopriFamilyTableau_mulVec_nodes_apply hc3 i]
          simp only [hi1, ↓reduceIte, mul_zero, sub_zero]
          ring
      rw [hm, hQ2]; norm_num
    have h2 : (∑ j : Fin 6, T.weights j * (1 - T.nodes j) * T.nodes j) = 1 / 6 := by
      have hs : (∑ j : Fin 6, T.weights j * (1 - T.nodes j) * T.nodes j) =
          (∑ j : Fin 6, T.weights j * T.nodes j) - ∑ j : Fin 6, T.weights j * T.nodes j ^ 2 := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs, hQ1, hQ2]; norm_num
    simp only [d, sub_mul, Finset.sum_sub_distrib, h1, h1', h2, sub_self]
  have hsum2 : (∑ j : Fin 6, d j * T.nodes j ^ 2) = 0 := by
    have h1 : (∑ j : Fin 6, (∑ i : Fin 6, T.weights i * T.matrix i j) * T.nodes j ^ 2) =
        ∑ i : Fin 6, T.weights i * (T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2)) i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have h1' : (∑ i : Fin 6, T.weights i * (T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2)) i) = 1 / 12 := by
      have hm : (∑ i : Fin 6, T.weights i * (T.matrix *ᵥ (fun k ↦ T.nodes k ^ 2)) i) =
          (1 / 3) * ∑ i : Fin 6, T.weights i * T.nodes i ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = 1
        · subst hi; simp [hb1]
        · rw [dopriFamily_mulVec_nodes_sq_ge2 hc3 (by fin_cases i <;> simp at hi ⊢)]
          ring
      rw [hm, hQ3]; norm_num
    have h2 : (∑ j : Fin 6, T.weights j * (1 - T.nodes j) * T.nodes j ^ 2) = 1 / 12 := by
      have hs : (∑ j : Fin 6, T.weights j * (1 - T.nodes j) * T.nodes j ^ 2) =
          (∑ j : Fin 6, T.weights j * T.nodes j ^ 2) -
            ∑ j : Fin 6, T.weights j * T.nodes j ^ 3 := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs, hQ2, hQ3]; norm_num
    simp only [d, sub_mul, Finset.sum_sub_distrib, h1, h1', h2, sub_self]
  rw [sum_univ_six, hd3, hd4, hd5] at hsum0 hsum1 hsum2
  have hc0 : T.nodes 0 = 0 := rfl
  have hc1 : T.nodes 1 = (2 / 3) * c₃ := rfl
  have hc2' : T.nodes 2 = c₃ := rfl
  rw [hc0, hc1, hc2'] at hsum1 hsum2
  simp only [mul_zero, zero_mul, add_zero, zero_add] at hsum0 hsum1 hsum2
  have hd12 : d 1 * ((2 / 3 * c₃) * (c₃ - 2 / 3 * c₃)) = 0 := by
    linear_combination c₃ * hsum1 - hsum2
  have hd1 : d 1 = 0 := by
    have hprod : (2 / 3 * c₃) * (c₃ - 2 / 3 * c₃) ≠ 0 := by
      rw [show (2 / 3 * c₃) * (c₃ - 2 / 3 * c₃) = 2 / 9 * c₃ ^ 2 by ring]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc3)
    exact (mul_eq_zero.mp hd12).resolve_right hprod
  have hd2 : d 2 = 0 := by
    rw [hd1, zero_mul, zero_add] at hsum1
    exact (mul_eq_zero.mp hsum1).resolve_right hc3
  have hd0 : d 0 = 0 := by linarith
  intro j
  fin_cases j
  · exact sub_eq_zero.mp hd0
  · exact sub_eq_zero.mp hd1
  · exact sub_eq_zero.mp hd2
  · exact hD3
  · exact hD4
  · exact hD5

/-- Under the 11 nondegeneracy conditions on `(c₃, c₄, c₅)`, `dopriFamilyTableau c₃ c₄ c₅` has
Butcher-tree order `5`. -/
theorem dopriFamilyTableau_isOrder_five {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0) (hc4 : c₄ ≠ 0)
    (hc5 : c₅ ≠ 0) (hc3_1 : c₃ ≠ 1) (hc4_1 : c₄ ≠ 1) (hc5_1 : c₅ ≠ 1)
    (h34 : c₃ ≠ c₄) (h35 : c₃ ≠ c₅) (h45 : c₄ ≠ c₅)
    (hp34 : 3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄ ≠ 0)
    (hb5n : 1 / 5 - (c₃ + c₄ + c₅) / 4 + (c₃ * c₄ + c₄ * c₅ + c₃ * c₅) / 3 -
      c₃ * c₄ * c₅ / 2 ≠ 0) :
    (dopriFamilyTableau c₃ c₄ c₅).IsOrder 5 := by
  let T := dopriFamilyTableau c₃ c₄ c₅
  have hQ := dopri_quad_identities hc3 hc4 hc5 hc3_1 hc4_1 hc5_1 h34 h35 h45
  have hnc := dopriFamilyTableau_isNodeConsistent c₃ c₄ c₅
  have hD := dopriFamilyTableau_hasAdjointOrderOne hc3 hc4 hc5 hc3_1 hc4_1 hc5_1
    h34 h35 h45 hb5n
  have hQ0 : T.IsOrderOne := by
    rw [ButcherTableau.isOrderOne_iff, sum_univ_six]; simp [T]; ring
  have hQ2 : (∑ i : Fin 6, T.weights i * T.nodes i ^ 2) = 1 / 3 := by
    simpa [T, sum_univ_six, lagrangeWeight5] using hQ.2.1
  have hQ3 : (∑ i : Fin 6, T.weights i * T.nodes i ^ 3) = 1 / 4 := by
    simpa [T, sum_univ_six, lagrangeWeight5] using hQ.2.2.1
  have hQ4 : (∑ i : Fin 6, T.weights i * T.nodes i ^ 4) = 1 / 5 := by
    simpa [T, sum_univ_six, lagrangeWeight5] using hQ.2.2.2.1
  have hA1 : (∑ i : Fin 6, T.weights i * (1 - T.nodes i) * T.matrix i ⟨1, by decide⟩) = 0 := by
    set d34 := c₃ - c₄; set d35 := c₃ - c₅; set d45 := c₄ - c₅
    set e3 := 1 - c₃; set e4 := 1 - c₄; set e5 := 1 - c₅
    set p34 := 3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄
    have hd34 : d34 ≠ 0 := sub_ne_zero.mpr h34
    have hd35 : d35 ≠ 0 := sub_ne_zero.mpr h35
    have hd45 : d45 ≠ 0 := sub_ne_zero.mpr h45
    have he3 : e3 ≠ 0 := sub_ne_zero.mpr hc3_1.symm
    have he4 : e4 ≠ 0 := sub_ne_zero.mpr hc4_1.symm
    have he5 : e5 ≠ 0 := sub_ne_zero.mpr hc5_1.symm
    have hp34' : p34 ≠ 0 := hp34
    have hs1 : c₃ - 1 = -e3 := by dsimp only [e3]; ring
    have hs2 : c₄ - c₃ = -d34 := by dsimp only [d34]; ring
    have hs3 : c₄ - 1 = -e4 := by dsimp only [e4]; ring
    have hs4 : c₅ - c₃ = -d35 := by dsimp only [d35]; ring
    have hs5 : c₅ - c₄ = -d45 := by dsimp only [d45]; ring
    have hs6 : c₅ - 1 = -e5 := by dsimp only [e5]; ring
    rw [sum_univ_six]
    simp only [T, dopriFamilyTableau_weights_apply, dopriFamilyTableau_nodes_apply,
      dopriFamilyTableau_matrix_apply, lagrangeWeight5]
    norm_num
    rw [hs1, hs2, hs3, hs4, hs5, hs6,
      show 1 - c₃ = e3 from rfl, show 1 - c₄ = e4 from rfl, show 1 - c₅ = e5 from rfl,
      show c₃ - c₄ = d34 from rfl, show c₃ - c₅ = d35 from rfl, show c₄ - c₅ = d45 from rfl,
      show 3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄ = p34 from rfl]
    field_simp; dsimp only [d34, d35, d45, e3, e4, e5, p34]; ring
  refine ButcherTableau.isOrder_five_of_dopri_conditions (by decide : 2 ≤ 6) hnc hD rfl
    (fun i hi ↦ by
      rw [dopriFamilyTableau_mulVec_nodes_apply hc3 i]
      simp only [hi, ↓reduceIte, mul_zero, sub_zero])
    (fun i hi ↦ dopriFamily_mulVec_nodes_sq_ge2 hc3 hi) hQ0 hQ2 hQ3 hQ4 hA1

/-- Every nondegenerate `dopriFamilyTableau c₃ c₄ c₅` has algebraic RKRLS order `3`. -/
theorem dopriFamilyTableau_isRKRLSOrder_three {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0) (hc4 : c₄ ≠ 0)
    (hc5 : c₅ ≠ 0) (hc3_1 : c₃ ≠ 1) (hc4_1 : c₄ ≠ 1) (hc5_1 : c₅ ≠ 1)
    (h34 : c₃ ≠ c₄) (h35 : c₃ ≠ c₅) (h45 : c₄ ≠ c₅)
    (hp34 : 3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄ ≠ 0)
    (hb5n : 1 / 5 - (c₃ + c₄ + c₅) / 4 + (c₃ * c₄ + c₄ * c₅ + c₃ * c₅) / 3 -
      c₃ * c₄ * c₅ / 2 ≠ 0) :
    IsRKRLSOrder (dopriFamilyTableau c₃ c₄ c₅) 3 := by
  have hcs : (dopriFamilyTableau c₃ c₄ c₅).nodes ⟨6 - 1, by decide⟩ = 1 := rfl
  rw [ButcherTableau.isRKRLSOrder_three_iff (dopriFamilyTableau_isNodeConsistent c₃ c₄ c₅) hcs]
  exact ⟨(dopriFamilyTableau_isOrder_five hc3 hc4 hc5 hc3_1 hc4_1 hc5_1
      h34 h35 h45 hp34 hb5n).mono (by omega),
    Or.inr (dopriFamilyTableau_lastRowVec_dot_nodes hc3)⟩

/-- Refutation of RKRLS order `4` for `dopriFamilyTableau` whenever `weights 0 ≠ 0` and
`matrix 5 1 ≠ 0` (since `a^T A c = 1 / 6 - 2 / 9 * c₃ ^ 2 * a_{5,1} ≠ 1 / 6`). -/
theorem not_dopriFamilyTableau_isRKRLSOrder_four {c₃ c₄ c₅ : ℝ} (hc3 : c₃ ≠ 0)
    (hw0 : (dopriFamilyTableau c₃ c₄ c₅).weights 0 ≠ 0)
    (ha51 : (dopriFamilyTableau c₃ c₄ c₅).matrix 5 1 ≠ 0) :
    ¬ IsRKRLSOrder (dopriFamilyTableau c₃ c₄ c₅) 4 := by
  let T := dopriFamilyTableau c₃ c₄ c₅
  have hcs : T.nodes ⟨6 - 1, by decide⟩ = 1 := rfl
  rw [ButcherTableau.isRKRLSOrder_four_iff (dopriFamilyTableau_isNodeConsistent c₃ c₄ c₅) hcs]
  rintro ⟨_, ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, haAc, _⟩⟩
  · exact hw0 h0
  · exact hw0 h0
  · have hAc_full : ∀ j : Fin 6, (T.matrix *ᵥ T.nodes) j =
        T.nodes j ^ 2 / 2 - (T.nodes 1 ^ 2 / 2) * (if j.1 = 1 then 1 else 0) :=
      fun j ↦ dopriFamilyTableau_mulVec_nodes_apply hc3 j
    have hsq5 : (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) 5 = 1 / 3 := by
      simpa [T] using dopriFamily_mulVec_nodes_sq_ge2 (c₃ := c₃) (c₄ := c₄) (c₅ := c₅)
        hc3 (i := 5) (by decide)
    have hdot : dotProduct (lastRowVec T) (T.matrix *ᵥ T.nodes) =
        1 / 6 - (T.nodes 1 ^ 2 / 2) * T.matrix 5 1 := by
      simp only [dotProduct, ButcherTableau.lastRowVec_apply T (by decide : 0 < 6)]
      simp_rw [hAc_full, mul_sub]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin 6, T.matrix ⟨6 - 1, by decide⟩ j * (T.nodes j ^ 2 / 2)) =
          (T.matrix *ᵥ (fun j ↦ T.nodes j ^ 2)) 5 / 2 := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [show (⟨6 - 1, by decide⟩ : Fin 6) = 5 from rfl]; ring
      have h2 : (∑ j : Fin 6, T.matrix ⟨6 - 1, by decide⟩ j *
            ((T.nodes 1 ^ 2 / 2) * (if j.1 = 1 then 1 else 0))) =
          (T.nodes 1 ^ 2 / 2) * T.matrix 5 1 := by
        rw [sum_univ_six]; simp [mul_comm]
      rw [h1, hsq5, h2]; norm_num
    rw [hdot] at haAc
    have hprod : (T.nodes 1 ^ 2 / 2) * T.matrix 5 1 = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hc1sq | h51
    · have hc1z : T.nodes 1 = 0 := by
        have hsq0 : T.nodes 1 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq0
      rw [show T = dopriFamilyTableau c₃ c₄ c₅ from rfl, dopriFamilyTableau_nodes_apply] at hc1z
      norm_num at hc1z
      apply hc3; linarith
    · exact ha51 h51

/-- Two-parameter `b₀ = 0` subfamily of `dopriFamilyTableau` (`c₅` chosen as the exact root of
`weights 0 = 0`), achieving algebraic RKRLS order `5`. -/
theorem dopriFamilyTableau_subfamily_rkrlsOrder_five {c₃ c₄ : ℝ} (hc3 : c₃ ≠ 0) (hc4 : c₄ ≠ 0)
    (hc3_1 : c₃ ≠ 1) (hc4_1 : c₄ ≠ 1) (h34 : c₃ ≠ c₄)
    (hp34 : 3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄ ≠ 0)
    (hden5 : 5 - 10 * c₃ - 10 * c₄ + 30 * c₃ * c₄ ≠ 0)
    (c₅ : ℝ)
    (hc5_eq : c₅ = (3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄) /
      (5 - 10 * c₃ - 10 * c₄ + 30 * c₃ * c₄))
    (hc5_1 : c₅ ≠ 1) (h35 : c₃ ≠ c₅) (h45 : c₄ ≠ c₅)
    (hb5n : 1 / 5 - (c₃ + c₄ + c₅) / 4 + (c₃ * c₄ + c₄ * c₅ + c₃ * c₅) / 3 -
      c₃ * c₄ * c₅ / 2 ≠ 0) :
    (dopriFamilyTableau c₃ c₄ c₅).weights 0 = 0 ∧
      ((dopriFamilyTableau c₃ c₄ c₅).weights ᵥ*
        (dopriFamilyTableau c₃ c₄ c₅).matrix) 0 = 0 ∧
      IsRKRLSOrder (dopriFamilyTableau c₃ c₄ c₅) 5 := by
  have hc5 : c₅ ≠ 0 := by rw [hc5_eq]; exact div_ne_zero hp34 hden5
  let T := dopriFamilyTableau c₃ c₄ c₅
  have hnc := dopriFamilyTableau_isNodeConsistent c₃ c₄ c₅
  have hD := dopriFamilyTableau_hasAdjointOrderOne hc3 hc4 hc5 hc3_1 hc4_1 hc5_1
    h34 h35 h45 hb5n
  have ho5 := dopriFamilyTableau_isOrder_five hc3 hc4 hc5 hc3_1 hc4_1 hc5_1
    h34 h35 h45 hp34 hb5n
  have hw0 : T.weights 0 = 0 := by
    set d5 := 5 - 10 * c₃ - 10 * c₄ + 30 * c₃ * c₄
    have hd5 : d5 ≠ 0 := hden5
    have hc5_eq' : c₅ = (3 - 5 * c₃ - 5 * c₄ + 10 * c₃ * c₄) / d5 := hc5_eq
    rw [show T = dopriFamilyTableau c₃ c₄ c₅ from rfl,
      dopriFamilyTableau_weights_zero_eq hc3 hc4 hc5 hc3_1 hc4_1 hc5_1 h34 h35 h45, hc5_eq']
    field_simp; dsimp only [d5]; ring
  have hwA0 : (T.weights ᵥ* T.matrix) 0 = 0 := by
    rw [HasAdjointOrderOne.vecMul_zero_of_nodes_zero hD rfl, hw0]
  have hcs : T.nodes ⟨6 - 1, by decide⟩ = 1 := rfl
  have hr5 : IsRKRLSOrder T 5 :=
    ButcherTableau.isRKRLSOrder_five_of hnc hcs le_rfl ho5 hw0 hwA0
      (dopriFamilyTableau_lastRowVec_dot_nodes hc3)
  exact ⟨hw0, hwA0, hr5⟩

end DopriFamily

section ConcreteFifthOrderMethods

/-- Classical 6-stage, order-5 Dormand–Prince tableau `DOPRI54`
(`c = (0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1)`). -/
noncomputable def dopri5Tableau : ButcherTableau 6 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 5
    | 2, 0 => 3 / 40 | 2, 1 => 9 / 40
    | 3, 0 => 44 / 45 | 3, 1 => -56 / 15 | 3, 2 => 32 / 9
    | 4, 0 => 19372 / 6561 | 4, 1 => -25360 / 2187 | 4, 2 => 64448 / 6561 | 4, 3 => -212 / 729
    | 5, 0 => 9017 / 3168 | 5, 1 => -355 / 33 | 5, 2 => 46732 / 5247
    | 5, 3 => 49 / 176 | 5, 4 => -5103 / 18656
    | _, _ => 0
  weights := fun i ↦ match i.1 with
    | 0 => 35 / 384 | 1 => 0 | 2 => 500 / 1113
    | 3 => 125 / 192 | 4 => -2187 / 6784 | _ => 11 / 84
  nodes := fun i ↦ match i.1 with
    | 0 => 0 | 1 => 1 / 5 | 2 => 3 / 10 | 3 => 4 / 5 | 4 => 8 / 9 | _ => 1

lemma dopri5Tableau_def : dopri5Tableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 5
        | 2, 0 => 3 / 40 | 2, 1 => 9 / 40
        | 3, 0 => 44 / 45 | 3, 1 => -56 / 15 | 3, 2 => 32 / 9
        | 4, 0 => 19372 / 6561 | 4, 1 => -25360 / 2187 | 4, 2 => 64448 / 6561
        | 4, 3 => -212 / 729
        | 5, 0 => 9017 / 3168 | 5, 1 => -355 / 33 | 5, 2 => 46732 / 5247
        | 5, 3 => 49 / 176 | 5, 4 => -5103 / 18656 | _, _ => 0,
      fun i ↦ match i.1 with
        | 0 => 35 / 384 | 1 => 0 | 2 => 500 / 1113
        | 3 => 125 / 192 | 4 => -2187 / 6784 | _ => 11 / 84,
      fun i ↦ match i.1 with
        | 0 => 0 | 1 => 1 / 5 | 2 => 3 / 10 | 3 => 4 / 5 | 4 => 8 / 9 | _ => 1⟩ := rfl

@[simp, grind =] lemma dopri5Tableau_matrix_apply (i j : Fin 6) :
    dopri5Tableau.matrix i j = match i.1, j.1 with
      | 1, 0 => 1 / 5
      | 2, 0 => 3 / 40 | 2, 1 => 9 / 40
      | 3, 0 => 44 / 45 | 3, 1 => -56 / 15 | 3, 2 => 32 / 9
      | 4, 0 => 19372 / 6561 | 4, 1 => -25360 / 2187 | 4, 2 => 64448 / 6561
      | 4, 3 => -212 / 729
      | 5, 0 => 9017 / 3168 | 5, 1 => -355 / 33 | 5, 2 => 46732 / 5247
      | 5, 3 => 49 / 176 | 5, 4 => -5103 / 18656 | _, _ => 0 := rfl

@[simp, grind =] lemma dopri5Tableau_weights_apply (i : Fin 6) :
    dopri5Tableau.weights i = match i.1 with
      | 0 => 35 / 384 | 1 => 0 | 2 => 500 / 1113
      | 3 => 125 / 192 | 4 => -2187 / 6784 | _ => 11 / 84 := rfl

@[simp, grind =] lemma dopri5Tableau_nodes_apply (i : Fin 6) :
    dopri5Tableau.nodes i = match i.1 with
      | 0 => 0 | 1 => 1 / 5 | 2 => 3 / 10 | 3 => 4 / 5 | 4 => 8 / 9 | _ => 1 := rfl

/-- `dopri5Tableau` is the `(3 / 10, 4 / 5, 8 / 9)` instance of `dopriFamilyTableau`. -/
theorem dopri5Tableau_eq_dopriFamily :
    dopri5Tableau = dopriFamilyTableau (3 / 10) (4 / 5) (8 / 9) := by
  ext i j
  · fin_cases i <;> fin_cases j <;> norm_num [lagrangeWeight5]
  · fin_cases i <;> norm_num [lagrangeWeight5]
  · fin_cases i <;> norm_num

/-- `dopri5Tableau` is explicit. -/
theorem dopri5Tableau_isExplicit : dopri5Tableau.IsExplicit := by
  rw [dopri5Tableau_eq_dopriFamily]; exact dopriFamilyTableau_isExplicit _ _ _

/-- `dopri5Tableau` is node-consistent. -/
theorem dopri5Tableau_isNodeConsistent : dopri5Tableau.IsNodeConsistent := by
  rw [dopri5Tableau_eq_dopriFamily]; exact dopriFamilyTableau_isNodeConsistent _ _ _

/-- `dopri5Tableau` has Butcher-tree order `5`. -/
theorem dopri5Tableau_isOrder_five : dopri5Tableau.IsOrder 5 := by
  rw [dopri5Tableau_eq_dopriFamily]
  exact dopriFamilyTableau_isOrder_five (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `dopri5Tableau` has algebraic RKRLS order `3`. -/
theorem dopri5Tableau_isRKRLSOrder_three : IsRKRLSOrder dopri5Tableau 3 := by
  rw [dopri5Tableau_eq_dopriFamily]
  exact dopriFamilyTableau_isRKRLSOrder_three (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `dopri5Tableau` does not have algebraic RKRLS order `4` (`b₀ = 35 / 384 ≠ 0`,
`a_{5,1} = -355 / 33 ≠ 0`). -/
theorem not_dopri5Tableau_isRKRLSOrder_four : ¬ IsRKRLSOrder dopri5Tableau 4 := by
  rw [dopri5Tableau_eq_dopriFamily]
  refine not_dopriFamilyTableau_isRKRLSOrder_four (by norm_num) ?_ ?_
  · rw [← dopri5Tableau_eq_dopriFamily]; norm_num
  · rw [← dopri5Tableau_eq_dopriFamily]; norm_num

/-- Exact rational 6-stage, order-5 RKRLS tableau (`c₃ = 1 / 5`, `c₄ = 3 / 5`, `c₅ = 1 / 3`,
`b₀ = 0`). -/
noncomputable def new5RationalTableau : ButcherTableau 6 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 2 / 15
    | 2, 0 => 1 / 20 | 2, 1 => 3 / 20
    | 3, 0 => 21 / 20 | 3, 1 => -81 / 20 | 3, 2 => 18 / 5
    | 4, 0 => 313 / 324 | 4, 1 => -125 / 36 | 4, 2 => 80 / 27 | 4, 3 => -10 / 81
    | 5, 0 => -237 / 92 | 5, 1 => 825 / 92 | 5, 2 => -110 / 23 | 5, 3 => 40 / 23
    | 5, 4 => -54 / 23
    | _, _ => 0
  weights := fun i ↦ match i.1 with
    | 0 => 0 | 1 => 0 | 2 => 125 / 192 | 3 => 125 / 192 | 4 => -27 / 64 | _ => 23 / 192
  nodes := fun i ↦ match i.1 with
    | 0 => 0 | 1 => 2 / 15 | 2 => 1 / 5 | 3 => 3 / 5 | 4 => 1 / 3 | _ => 1

lemma new5RationalTableau_def : new5RationalTableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 2 / 15
        | 2, 0 => 1 / 20 | 2, 1 => 3 / 20
        | 3, 0 => 21 / 20 | 3, 1 => -81 / 20 | 3, 2 => 18 / 5
        | 4, 0 => 313 / 324 | 4, 1 => -125 / 36 | 4, 2 => 80 / 27 | 4, 3 => -10 / 81
        | 5, 0 => -237 / 92 | 5, 1 => 825 / 92 | 5, 2 => -110 / 23 | 5, 3 => 40 / 23
        | 5, 4 => -54 / 23 | _, _ => 0,
      fun i ↦ match i.1 with
        | 0 => 0 | 1 => 0 | 2 => 125 / 192 | 3 => 125 / 192 | 4 => -27 / 64 | _ => 23 / 192,
      fun i ↦ match i.1 with
        | 0 => 0 | 1 => 2 / 15 | 2 => 1 / 5 | 3 => 3 / 5 | 4 => 1 / 3 | _ => 1⟩ := rfl

@[simp, grind =] lemma new5RationalTableau_matrix_apply (i j : Fin 6) :
    new5RationalTableau.matrix i j = match i.1, j.1 with
      | 1, 0 => 2 / 15
      | 2, 0 => 1 / 20 | 2, 1 => 3 / 20
      | 3, 0 => 21 / 20 | 3, 1 => -81 / 20 | 3, 2 => 18 / 5
      | 4, 0 => 313 / 324 | 4, 1 => -125 / 36 | 4, 2 => 80 / 27 | 4, 3 => -10 / 81
      | 5, 0 => -237 / 92 | 5, 1 => 825 / 92 | 5, 2 => -110 / 23 | 5, 3 => 40 / 23
      | 5, 4 => -54 / 23 | _, _ => 0 := rfl

@[simp, grind =] lemma new5RationalTableau_weights_apply (i : Fin 6) :
    new5RationalTableau.weights i = match i.1 with
      | 0 => 0 | 1 => 0 | 2 => 125 / 192 | 3 => 125 / 192 | 4 => -27 / 64 | _ => 23 / 192 := rfl

@[simp, grind =] lemma new5RationalTableau_nodes_apply (i : Fin 6) :
    new5RationalTableau.nodes i = match i.1 with
      | 0 => 0 | 1 => 2 / 15 | 2 => 1 / 5 | 3 => 3 / 5 | 4 => 1 / 3 | _ => 1 := rfl

/-- `new5RationalTableau` is the `(1 / 5, 3 / 5, 1 / 3)` instance of `dopriFamilyTableau`. -/
theorem new5RationalTableau_eq_dopriFamily :
    new5RationalTableau = dopriFamilyTableau (1 / 5) (3 / 5) (1 / 3) := by
  ext i j
  · fin_cases i <;> fin_cases j <;> norm_num [lagrangeWeight5]
  · fin_cases i <;> norm_num [lagrangeWeight5]
  · fin_cases i <;> norm_num

/-- `new5RationalTableau` is explicit. -/
theorem new5RationalTableau_isExplicit : new5RationalTableau.IsExplicit := by
  rw [new5RationalTableau_eq_dopriFamily]; exact dopriFamilyTableau_isExplicit _ _ _

/-- `new5RationalTableau` is node-consistent. -/
theorem new5RationalTableau_isNodeConsistent : new5RationalTableau.IsNodeConsistent := by
  rw [new5RationalTableau_eq_dopriFamily]; exact dopriFamilyTableau_isNodeConsistent _ _ _

/-- `new5RationalTableau` has Butcher-tree order `5`. -/
theorem new5RationalTableau_isOrder_five : new5RationalTableau.IsOrder 5 := by
  rw [new5RationalTableau_eq_dopriFamily]
  exact dopriFamilyTableau_isOrder_five (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `new5RationalTableau` has algebraic RKRLS order `5`. -/
theorem new5RationalTableau_isRKRLSOrder_five : IsRKRLSOrder new5RationalTableau 5 := by
  rw [new5RationalTableau_eq_dopriFamily]
  exact (dopriFamilyTableau_subfamily_rkrlsOrder_five (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2

/-- Exact 40-digit rational value of `c₃` printed for `New5` in §4 (line 969). -/
noncomputable def new5PaperC3 : ℝ :=
  1574989977372333627197954851966028754675 / 10 ^ 40

/-- Exact 40-digit rational value of `c₄` printed for `New5` in §4 (line 970). -/
noncomputable def new5PaperC4 : ℝ :=
  5649477718721229393448029991747476923492 / 10 ^ 40

/-- Exact 38-digit decimal rational value of `c₅` printed for `New5` in §4 (line 971). -/
noncomputable def new5PaperC5 : ℝ :=
  62386437635858023903237445638618758645 / 10 ^ 38

lemma new5PaperC3_def :
    new5PaperC3 = 1574989977372333627197954851966028754675 / 10 ^ 40 := rfl

lemma new5PaperC4_def :
    new5PaperC4 = 5649477718721229393448029991747476923492 / 10 ^ 40 := rfl

lemma new5PaperC5_def :
    new5PaperC5 = 62386437635858023903237445638618758645 / 10 ^ 38 := rfl

/-- Exact `b₁ = 0` companion of the §4 `New5` parameters `(new5PaperC3, new5PaperC4)`. -/
noncomputable def new5PaperExactTableau : ButcherTableau 6 :=
  dopriFamilyTableau new5PaperC3 new5PaperC4
    ((3 - 5 * new5PaperC3 - 5 * new5PaperC4 + 10 * new5PaperC3 * new5PaperC4) /
      (5 - 10 * new5PaperC3 - 10 * new5PaperC4 + 30 * new5PaperC3 * new5PaperC4))

lemma new5PaperExactTableau_def : new5PaperExactTableau =
    dopriFamilyTableau new5PaperC3 new5PaperC4
      ((3 - 5 * new5PaperC3 - 5 * new5PaperC4 + 10 * new5PaperC3 * new5PaperC4) /
        (5 - 10 * new5PaperC3 - 10 * new5PaperC4 + 30 * new5PaperC3 * new5PaperC4)) := rfl

private lemma new5Paper_params_ok :
    new5PaperC3 ≠ 0 ∧ new5PaperC4 ≠ 0 ∧ new5PaperC3 ≠ 1 ∧ new5PaperC4 ≠ 1 ∧
      new5PaperC3 ≠ new5PaperC4 ∧
      3 - 5 * new5PaperC3 - 5 * new5PaperC4 + 10 * new5PaperC3 * new5PaperC4 ≠ 0 ∧
      5 - 10 * new5PaperC3 - 10 * new5PaperC4 + 30 * new5PaperC3 * new5PaperC4 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [new5PaperC3_def, new5PaperC4_def]

/-- `new5PaperExactTableau` is explicit. -/
theorem new5PaperExactTableau_isExplicit : new5PaperExactTableau.IsExplicit :=
  dopriFamilyTableau_isExplicit _ _ _

/-- `new5PaperExactTableau` is node-consistent. -/
theorem new5PaperExactTableau_isNodeConsistent : new5PaperExactTableau.IsNodeConsistent :=
  dopriFamilyTableau_isNodeConsistent _ _ _

private lemma new5PaperExact_c5_ok :
    let c₅ := (3 - 5 * new5PaperC3 - 5 * new5PaperC4 + 10 * new5PaperC3 * new5PaperC4) /
      (5 - 10 * new5PaperC3 - 10 * new5PaperC4 + 30 * new5PaperC3 * new5PaperC4)
    c₅ ≠ 0 ∧ c₅ ≠ 1 ∧ new5PaperC3 ≠ c₅ ∧ new5PaperC4 ≠ c₅ ∧
      1 / 5 - (new5PaperC3 + new5PaperC4 + c₅) / 4 +
        (new5PaperC3 * new5PaperC4 + new5PaperC4 * c₅ + new5PaperC3 * c₅) / 3 -
        new5PaperC3 * new5PaperC4 * c₅ / 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [new5PaperC3_def, new5PaperC4_def]

/-- `new5PaperExactTableau` has Butcher-tree order `5`. -/
theorem new5PaperExactTableau_isOrder_five : new5PaperExactTableau.IsOrder 5 := by
  obtain ⟨hc3, hc4, hc3_1, hc4_1, h34, hp34, _⟩ := new5Paper_params_ok
  obtain ⟨hc5, hc5_1, h35, h45, hb5n⟩ := new5PaperExact_c5_ok
  exact dopriFamilyTableau_isOrder_five hc3 hc4 hc5 hc3_1 hc4_1 hc5_1
    h34 h35 h45 hp34 hb5n

/-- `new5PaperExactTableau` has algebraic RKRLS order `5`. -/
theorem new5PaperExactTableau_isRKRLSOrder_five : IsRKRLSOrder new5PaperExactTableau 5 := by
  obtain ⟨hc3, hc4, hc3_1, hc4_1, h34, hp34, hden5⟩ := new5Paper_params_ok
  obtain ⟨_, hc5_1, h35, h45, hb5n⟩ := new5PaperExact_c5_ok
  exact (dopriFamilyTableau_subfamily_rkrlsOrder_five hc3 hc4 hc3_1 hc4_1 h34 hp34 hden5
    _ rfl hc5_1 h35 h45 hb5n).2.2

/-- The exact `b₁ = 0` root `new5PaperExactTableau.nodes 4` agrees with the 38-digit printed
decimal `new5PaperC5` to within `10 ^ (-39 : ℤ)`. -/
theorem abs_new5PaperExactTableau_node_four_lt :
    |new5PaperExactTableau.nodes 4 - new5PaperC5| < (10 : ℝ) ^ (-39 : ℤ) := by
  rw [new5PaperExactTableau_def, dopriFamilyTableau_nodes_apply]
  norm_num [new5PaperC3_def, new5PaperC4_def, new5PaperC5_def]

/-- The literal 38-digit printed `New5` tableau `dopriFamilyTableau new5PaperC3 new5PaperC4
new5PaperC5` from §4 (lines 969–971). -/
noncomputable def new5PaperPrintedTableau : ButcherTableau 6 :=
  dopriFamilyTableau new5PaperC3 new5PaperC4 new5PaperC5

lemma new5PaperPrintedTableau_def :
    new5PaperPrintedTableau = dopriFamilyTableau new5PaperC3 new5PaperC4 new5PaperC5 := rfl

private lemma new5PaperPrinted_ok :
    new5PaperC5 ≠ 0 ∧ new5PaperC5 ≠ 1 ∧ new5PaperC3 ≠ new5PaperC5 ∧
      new5PaperC4 ≠ new5PaperC5 ∧
      1 / 5 - (new5PaperC3 + new5PaperC4 + new5PaperC5) / 4 +
        (new5PaperC3 * new5PaperC4 + new5PaperC4 * new5PaperC5 + new5PaperC3 * new5PaperC5) / 3 -
        new5PaperC3 * new5PaperC4 * new5PaperC5 / 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [new5PaperC3_def, new5PaperC4_def, new5PaperC5_def]

/-- `new5PaperPrintedTableau` has Butcher-tree order `5`. -/
theorem new5PaperPrintedTableau_isOrder_five : new5PaperPrintedTableau.IsOrder 5 := by
  obtain ⟨hc3, hc4, hc3_1, hc4_1, h34, hp34, _⟩ := new5Paper_params_ok
  obtain ⟨hc5, hc5_1, h35, h45, hb5n⟩ := new5PaperPrinted_ok
  exact dopriFamilyTableau_isOrder_five hc3 hc4 hc5 hc3_1 hc4_1 hc5_1
    h34 h35 h45 hp34 hb5n

/-- At the literal 38-digit truncated `new5PaperC5`, `b₀ ≠ 0`. -/
theorem new5PaperPrintedTableau_weights_zero_ne_zero :
    new5PaperPrintedTableau.weights 0 ≠ 0 := by
  obtain ⟨hc3, hc4, hc3_1, hc4_1, h34, _, _⟩ := new5Paper_params_ok
  obtain ⟨hc5, hc5_1, h35, h45, _⟩ := new5PaperPrinted_ok
  rw [new5PaperPrintedTableau_def,
    dopriFamilyTableau_weights_zero_eq hc3 hc4 hc5 hc3_1 hc4_1 hc5_1 h34 h35 h45]
  norm_num [new5PaperC3_def, new5PaperC4_def, new5PaperC5_def]

/-- At the literal 38-digit truncated `new5PaperC5`, `|b₀| < 10 ^ (-38 : ℤ)`. -/
theorem abs_new5PaperPrintedTableau_weights_zero_lt :
    |new5PaperPrintedTableau.weights 0| < (10 : ℝ) ^ (-38 : ℤ) := by
  obtain ⟨hc3, hc4, hc3_1, hc4_1, h34, _, _⟩ := new5Paper_params_ok
  obtain ⟨hc5, hc5_1, h35, h45, _⟩ := new5PaperPrinted_ok
  rw [new5PaperPrintedTableau_def,
    dopriFamilyTableau_weights_zero_eq hc3 hc4 hc5 hc3_1 hc4_1 hc5_1 h34 h35 h45]
  norm_num [new5PaperC3_def, new5PaperC4_def, new5PaperC5_def]

/-- At the literal 38-digit truncated `new5PaperC5`, `new5PaperPrintedTableau` fails algebraic
RKRLS order `4` (witnessing the need for exact `c₅` in `new5PaperExactTableau`). -/
theorem not_new5PaperPrintedTableau_isRKRLSOrder_four :
    ¬ IsRKRLSOrder new5PaperPrintedTableau 4 := by
  obtain ⟨hc3, _, _, _, _, _, _⟩ := new5Paper_params_ok
  refine not_dopriFamilyTableau_isRKRLSOrder_four hc3
    new5PaperPrintedTableau_weights_zero_ne_zero ?_
  rw [dopriFamilyTableau_matrix_apply]
  norm_num [lagrangeWeight5, new5PaperC3_def, new5PaperC4_def, new5PaperC5_def]

end ConcreteFifthOrderMethods

end Papers.arxiv_2607_06788
