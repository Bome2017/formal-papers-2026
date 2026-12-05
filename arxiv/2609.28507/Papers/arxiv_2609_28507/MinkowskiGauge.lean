module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congyi Luo, "A proof of the
   Athanasiadis-Chapoton ordinal-sum conjecture", arXiv:2609.28507v1,
   https://arxiv.org/abs/2609.28507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.PolarPreorder
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.Convex.Combination

/-!
# The Minkowski Functional of a Polar Preorder Polytope

This module formalizes Section 2 (together with the vector-norm conventions from Section 1.2) of
Congyi Luo, *A proof of the Athanasiadis–Chapoton ordinal-sum conjecture* (`arXiv:2609.28507v1`),
under standard Lean axioms.

For a finite nonempty preorder $(E, \le)$, we construct the spanning simplex inside the polar
preorder polytope $\mathcal{R}_\tau^\vee$, define the coordinatewise positive part $z_+$, the
$\ell_1$-norm $\|z\|_1$, and the least nonnegative order-reversing majorant $\widehat{z}$, prove
its level-set decomposition into indicator vectors of nonempty lower sets, and establish
\[
  \gamma_\tau(z) = \|z_+\|_\infty + \|\widehat{z} - z\|_1
\]
for the Minkowski functional $\gamma_\tau(z) = \inf \{ r \ge 0 : z \in r \mathcal{R}_\tau^\vee \}$,
along with $m \mathcal{R}_\tau^\vee = \{ z : \gamma_\tau(z) \le m \}$ ($m \ge 0$) and integrality
of dilation scales on $\mathbb{Z}^E$.

## Main declarations

- `Papers.arxiv_2609_28507.posPart`, `Papers.arxiv_2609_28507.l1Norm`: coordinatewise positive
  part $z_+ = (\max\{z_i, 0\})_i$ and finite $\ell_1$-norm $\|z\|_1 = \sum_{i \in E} |z_i|$, with
  sup-norm and scaling identities.
- `Papers.arxiv_2609_28507.polarPreorderSimplex`,
  `Papers.arxiv_2609_28507.polarPreorderSimplex_subset_polarPreorderPolytope`,
  `Papers.arxiv_2609_28507.affineIndependent_polarPreorderSimplex_vertices`,
  `Papers.arxiv_2609_28507.zero_mem_interior_polarPreorderSimplex`: the spanning simplex
  $S = \mathrm{conv}(\{-e_i : i \in E\} \cup \{\mathbf{1}_E\}) \subseteq \mathcal{R}_\tau^\vee$,
  affine independence of its $|E| + 1$ vertices, and interiority of the origin.
- `Papers.arxiv_2609_28507.orderReversingMajorant`,
  `Papers.arxiv_2609_28507.isLeast_orderReversingMajorant`,
  `Papers.arxiv_2609_28507.norm_orderReversingMajorant`,
  `Papers.arxiv_2609_28507.orderReversingMajorant_eq_of_antisymmRel`: the least nonnegative
  order-reversing majorant $\widehat{z}_i = \max_{j \ge i} z_j^+$, its minimality,
  $\|\widehat{z}\|_\infty = \|z_+\|_\infty$, and invariance across preorder equivalence classes.
- `Papers.arxiv_2609_28507.posLevels`, `Papers.arxiv_2609_28507.posLevelVal`,
  `Papers.arxiv_2609_28507.prevPosLevelVal`, `Papers.arxiv_2609_28507.levelOrderIdeal`,
  `Papers.arxiv_2609_28507.eq_sum_posLevels_orderIdealIndicator`,
  `Papers.arxiv_2609_28507.sum_posLevelGap_eq_norm`: strictly increasing positive level values of
  a nonnegative antitone vector $v$ and the decomposition
  $v = \sum_{k=1}^s (a_k - a_{k-1}) \mathbf{1}_{I_k}$ with total weight $\|v\|_\infty$.
- `Papers.arxiv_2609_28507.preorderGauge`, `Papers.arxiv_2609_28507.preorderGauge_eq_gauge`,
  `Papers.arxiv_2609_28507.preorderGauge_eq_norm_posPart_add_l1Norm`,
  `Papers.arxiv_2609_28507.smul_polarPreorderPolytope_eq_sublevel`,
  `Papers.arxiv_2609_28507.preorderIntScale`,
  `Papers.arxiv_2609_28507.preorderGauge_intCast_mem_nat`,
  `Papers.arxiv_2609_28507.mem_latticeSet_polarPreorderPolytope_iff`: the Minkowski functional
  $\gamma_\tau$, its closed norm formula, exact sublevel dilations, and nonnegative integer dilation
  scales on $\mathbb{Z}^E$.

## Source correspondence

- `sections/introduction.tex` (`arXiv:2609.28507v1`):
  - Lines 42–45: `Papers.arxiv_2609_28507.posPart`, `Papers.arxiv_2609_28507.posPart_def`,
    `Papers.arxiv_2609_28507.posPart_apply`, `Papers.arxiv_2609_28507.posPart_nonneg`,
    `Papers.arxiv_2609_28507.le_posPart`, `Papers.arxiv_2609_28507.posPart_zero`,
    `Papers.arxiv_2609_28507.posPart_smul_of_nonneg`,
    `Papers.arxiv_2609_28507.norm_posPart_of_isEmpty`,
    `Papers.arxiv_2609_28507.norm_posPart_eq_sup'`, `Papers.arxiv_2609_28507.l1Norm`,
    `Papers.arxiv_2609_28507.l1Norm_def`, `Papers.arxiv_2609_28507.l1Norm_nonneg`,
    `Papers.arxiv_2609_28507.l1Norm_zero`, `Papers.arxiv_2609_28507.l1Norm_eq_zero_iff`,
    `Papers.arxiv_2609_28507.l1Norm_smul_of_nonneg`, `Papers.arxiv_2609_28507.l1Norm_of_isEmpty`,
    `Papers.arxiv_2609_28507.l1Norm_of_nonneg`
  - Lines 68–71: `Papers.arxiv_2609_28507.preorderGauge`,
    `Papers.arxiv_2609_28507.preorderGauge_def`,
    `Papers.arxiv_2609_28507.bddBelow_preorderGauge_set`,
    `Papers.arxiv_2609_28507.preorderGauge_set_nonempty`,
    `Papers.arxiv_2609_28507.preorderGauge_zero`, `Papers.arxiv_2609_28507.preorderGauge_nonneg`,
    `Papers.arxiv_2609_28507.preorderGauge_eq_gauge`,
    `Papers.arxiv_2609_28507.preorderGauge_smul_of_nonneg`
- `sections/definitions.tex` (`arXiv:2609.28507v1`):
  - `\label{interior}`: `Papers.arxiv_2609_28507.polarPreorderSimplex`,
    `Papers.arxiv_2609_28507.polarPreorderSimplex_def`,
    `Papers.arxiv_2609_28507.polarPreorderSimplex_subset_polarPreorderPolytope`,
    `Papers.arxiv_2609_28507.affineIndependent_polarPreorderSimplex_vertices`,
    `Papers.arxiv_2609_28507.zero_mem_interior_polarPreorderSimplex`
- `sections/envelope.tex` (`arXiv:2609.28507v1`):
  - `\label{envelopedef}`, `\label{envelope}`, `\label{maxenvelope}`:
    `Papers.arxiv_2609_28507.orderReversingMajorant`,
    `Papers.arxiv_2609_28507.orderReversingMajorant_def`,
    `Papers.arxiv_2609_28507.orderReversingMajorant_apply`,
    `Papers.arxiv_2609_28507.orderReversingMajorant_zero`,
    `Papers.arxiv_2609_28507.orderReversingMajorant_smul_of_nonneg`,
    `Papers.arxiv_2609_28507.exists_intCast_orderReversingMajorant`,
    `Papers.arxiv_2609_28507.orderReversingMajorant_nonneg`,
    `Papers.arxiv_2609_28507.antitone_orderReversingMajorant`,
    `Papers.arxiv_2609_28507.le_orderReversingMajorant`,
    `Papers.arxiv_2609_28507.orderReversingMajorant_le_of_antitone`,
    `Papers.arxiv_2609_28507.isLeast_orderReversingMajorant`,
    `Papers.arxiv_2609_28507.norm_orderReversingMajorant`,
    `Papers.arxiv_2609_28507.orderReversingMajorant_eq_of_antisymmRel`
  - `\label{levels}`, `\label{leveldecomposition}`: `Papers.arxiv_2609_28507.posLevels`,
    `Papers.arxiv_2609_28507.posLevels_def`, `Papers.arxiv_2609_28507.mem_posLevels_iff`,
    `Papers.arxiv_2609_28507.posLevelVal`, `Papers.arxiv_2609_28507.posLevelVal_def`,
    `Papers.arxiv_2609_28507.prevPosLevelVal`, `Papers.arxiv_2609_28507.prevPosLevelVal_def`,
    `Papers.arxiv_2609_28507.levelOrderIdeal`, `Papers.arxiv_2609_28507.levelOrderIdeal_def`,
    `Papers.arxiv_2609_28507.mem_levelOrderIdeal`, `Papers.arxiv_2609_28507.posLevels_sorted_lt`,
    `Papers.arxiv_2609_28507.posLevels_pairwise_lt`,
    `Papers.arxiv_2609_28507.posLevels_eq_nil_iff`, `Papers.arxiv_2609_28507.posLevelGap_pos`,
    `Papers.arxiv_2609_28507.levelOrderIdeal_nonempty`,
    `Papers.arxiv_2609_28507.eq_sum_posLevels_orderIdealIndicator`,
    `Papers.arxiv_2609_28507.sum_posLevelGap_eq_norm`
- `sections/gauge.tex` (`arXiv:2609.28507v1`):
  - `\label{gauge}`, `\label{gdef}`, `\label{sublevel}`:
    `Papers.arxiv_2609_28507.preorderGauge_eq_norm_posPart_add_l1Norm`,
    `Papers.arxiv_2609_28507.smul_polarPreorderPolytope_eq_sublevel`,
    `Papers.arxiv_2609_28507.mem_polarPreorderPolytope_iff_preorderGauge_le_one`,
    `Papers.arxiv_2609_28507.preorderGauge_eq_zero_iff`,
    `Papers.arxiv_2609_28507.preorderIntScale`, `Papers.arxiv_2609_28507.preorderIntScale_def`,
    `Papers.arxiv_2609_28507.coe_preorderIntScale`,
    `Papers.arxiv_2609_28507.preorderGauge_intCast_mem_nat`,
    `Papers.arxiv_2609_28507.mem_latticeSet_polarPreorderPolytope_iff`,
    `Papers.arxiv_2609_28507.preorderGauge_fin_two_vs_dual_benchmark`,
    `Papers.arxiv_2609_28507.preorderIntScale_fin_two_benchmark`
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_28507

open Order LatticePolytope

/-! ### Coordinatewise positive part and $\ell_1$-norm -/

section Norms

/-- Coordinatewise positive part $z_+ = (\max\{z_i, 0\})_{i \in E}$ of $z \in \mathbb{R}^E$. -/
def posPart {E : Type*} (z : E → ℝ) : E → ℝ := fun i ↦ max (z i) 0
/-- Definitional characterization of `Order.posPart`. -/
theorem posPart_def {E : Type*} (z : E → ℝ) : posPart z = fun i ↦ max (z i) 0 := rfl
@[simp, grind =] lemma posPart_apply {E : Type*} (z : E → ℝ) (i : E) :
    posPart z i = max (z i) 0 := rfl

/-- The positive part `Order.posPart z` is coordinatewise nonnegative. -/
theorem posPart_nonneg {E : Type*} (z : E → ℝ) : 0 ≤ posPart z := fun i ↦ le_max_right (z i) 0
/-- Every vector is coordinatewise bounded above by `Order.posPart z`. -/
theorem le_posPart {E : Type*} (z : E → ℝ) : z ≤ posPart z := fun i ↦ le_max_left (z i) 0
/-- The positive part of the zero vector is zero. -/
@[simp] theorem posPart_zero {E : Type*} : posPart (0 : E → ℝ) = 0 := by funext i; simp

/-- Nonnegative scalar multiplication commutes with `Order.posPart`. -/
theorem posPart_smul_of_nonneg {E : Type*} {c : ℝ} (hc : 0 ≤ c) (z : E → ℝ) :
    posPart (c • z) = c • posPart z := funext fun i ↦ by
  simp only [posPart_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_max_of_nonneg (z i) 0 hc, mul_zero]

/-- On an empty index type, the sup norm of `Order.posPart z` is zero. -/
@[simp] theorem norm_posPart_of_isEmpty {E : Type*} [Fintype E] [IsEmpty E] (z : E → ℝ) :
    ‖posPart z‖ = 0 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ isEmptyElim i) (norm_nonneg _)

/-- On a finite nonempty index type, `‖posPart z‖` equals $\max_{i \in E} \max\{z_i, 0\}$. -/
theorem norm_posPart_eq_sup' {E : Type*} [Fintype E] [Nonempty E] (z : E → ℝ) :
    ‖posPart z‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (z i) 0) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [pi_norm_le_iff_of_nonempty]; intro i
    rw [Real.norm_of_nonneg (posPart_nonneg z i), posPart_apply]
    exact Finset.le_sup' (fun j ↦ max (z j) 0) (Finset.mem_univ i)
  · have h := norm_le_pi_norm (posPart z) i
    rwa [Real.norm_of_nonneg (posPart_nonneg z i), posPart_apply] at h

/-- The $\ell_1$-norm $\|z\|_1 = \sum_{i \in E} |z_i|$ of $z \in \mathbb{R}^E$. -/
def l1Norm {E : Type*} [Fintype E] (z : E → ℝ) : ℝ := ∑ i : E, |z i|
/-- Definitional characterization of `Order.l1Norm`. -/
theorem l1Norm_def {E : Type*} [Fintype E] (z : E → ℝ) : l1Norm z = ∑ i : E, |z i| := rfl
/-- The $\ell_1$-norm `Order.l1Norm z` is nonnegative. -/
theorem l1Norm_nonneg {E : Type*} [Fintype E] (z : E → ℝ) : 0 ≤ l1Norm z :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i)
/-- The $\ell_1$-norm of the zero vector is zero. -/
@[simp] theorem l1Norm_zero {E : Type*} [Fintype E] : l1Norm (0 : E → ℝ) = 0 := by simp [l1Norm_def]

/-- `Order.l1Norm z` vanishes if and only if $z = 0$. -/
theorem l1Norm_eq_zero_iff {E : Type*} [Fintype E] {z : E → ℝ} : l1Norm z = 0 ↔ z = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (z i))]
  exact ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp (h i (Finset.mem_univ i)), fun h i _ ↦ by simp [h]⟩

/-- Positive homogeneity of `Order.l1Norm` for nonnegative scalars. -/
theorem l1Norm_smul_of_nonneg {E : Type*} [Fintype E] {c : ℝ} (hc : 0 ≤ c) (z : E → ℝ) :
    l1Norm (c • z) = c * l1Norm z := by
  rw [l1Norm_def, l1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]

/-- On an empty ground set, `Order.l1Norm z` is zero. -/
@[simp] theorem l1Norm_of_isEmpty {E : Type*} [Fintype E] [IsEmpty E] (z : E → ℝ) :
    l1Norm z = 0 := by simp [l1Norm_def]
/-- For a coordinatewise nonnegative vector $z \ge 0$, `l1Norm z = ∑ i, z i`. -/
theorem l1Norm_of_nonneg {E : Type*} [Fintype E] {z : E → ℝ} (hz : 0 ≤ z) :
    l1Norm z = ∑ i : E, z i := by
  rw [l1Norm_def]; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hz i)

end Norms

/-! ### Spanning simplex inside the polar preorder polytope -/

section Simplex

/-- The spanning simplex $S = \mathrm{conv}(\{-e_i : i \in E\} \cup \{\mathbf{1}_E\})$. -/
noncomputable def polarPreorderSimplex (E : Type*) : Set (E → ℝ) :=
  convexHull ℝ ({v | ∃ i : E, v = negBasisVec i} ∪ {orderIdealIndicator (Set.univ : Set E)})
/-- Definitional characterization of `Order.polarPreorderSimplex`. -/
theorem polarPreorderSimplex_def (E : Type*) :
    polarPreorderSimplex E =
      convexHull ℝ ({v | ∃ i : E, v = negBasisVec i} ∪ {orderIdealIndicator (Set.univ : Set E)}) :=
  rfl

/-- For any nonempty preorder $E$, `Order.polarPreorderSimplex E` is contained in
`Order.polarPreorderPolytope E`. -/
theorem polarPreorderSimplex_subset_polarPreorderPolytope (E : Type*) [Preorder E] [Nonempty E] :
    polarPreorderSimplex E ⊆ polarPreorderPolytope E := by
  rw [polarPreorderSimplex_def, polarPreorderPolytope_of_nonempty]
  refine convexHull_mono fun v hv ↦ ?_
  rcases hv with ⟨i, rfl⟩ | rfl
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨⊤, by simp [Set.univ_nonempty], by simp⟩

/-- The $|E| + 1$ vertices of `Order.polarPreorderSimplex E`, indexed by `Option E` via
`none ↦ 1_E` and `some i ↦ -e_i`, are affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_polarPreorderSimplex_vertices (E : Type*) :
    AffineIndependent ℝ
      (Option.elim' (orderIdealIndicator (Set.univ : Set E)) (negBasisVec (E := E))) := by
  classical
  let p : Option E → (E → ℝ) :=
    Option.elim' (orderIdealIndicator (Set.univ : Set E)) (negBasisVec (E := E))
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p none]
  let eSome : E ≃ {o : Option E // o ≠ none} :=
    { toFun := fun i ↦ ⟨some i, Option.some_ne_none i⟩
      invFun := fun o ↦ o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨o, ho⟩ ↦ by cases o <;> [exact absurd rfl ho; rfl] }
  rw [← linearIndependent_equiv eSome, linearIndependent_iff']
  intro s g hg j hj
  let c : ℝ := ∑ i ∈ s, g i
  have hcoord : ∀ k ∈ s, g k = -c := fun k hk ↦ by
    have hk0 : (∑ i ∈ s, g i • (negBasisVec i - orderIdealIndicator (Set.univ : Set E))) k = 0 :=
      congrFun hg k
    rw [Finset.sum_apply] at hk0
    have hsplit : ∑ i ∈ s, (g i • (negBasisVec i - orderIdealIndicator (Set.univ : Set E))) k =
        ∑ i ∈ s, (-g i) + ∑ i ∈ s, if i = k then -g i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, Pi.sub_apply, orderIdealIndicator_univ, Pi.one_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; rw [negBasisVec_apply_self, ite_eq_left rfl]; ring
      · rw [negBasisVec_apply_of_ne (Ne.symm hik), ite_eq_right hik]; ring
    rw [hsplit, Finset.sum_neg_distrib, Finset.sum_ite_eq' s k, ite_eq_left hk] at hk0
    dsimp only [c] at hk0 ⊢; linarith
  have hsum : c = -(s.card : ℝ) * c := (Finset.sum_congr rfl hcoord).trans
    (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hc0 : c = 0 := by nlinarith [show (0 : ℝ) < (s.card : ℝ) + 1 by positivity]
  rw [hcoord j hj, hc0, neg_zero]

/-- For any finite ground set $E$, the origin $0 \in \mathbb{R}^E$ lies in the interior of
`Order.polarPreorderSimplex E`. -/
theorem zero_mem_interior_polarPreorderSimplex (E : Type*) [Finite E] :
    (0 : E → ℝ) ∈ interior (polarPreorderSimplex E) := by
  have := Fintype.ofFinite E
  let d : ℕ := Fintype.card E
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let ε : ℝ := 1 / (2 * ((d : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have h2d1ε : 2 * ((d : ℝ) + 1) * ε = 1 := by dsimp only [ε]; field_simp [hd1.ne']
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  have hy_coord : ∀ i : E, |y i| < ε := fun i ↦ by
    simpa [Real.dist_0_eq_abs] using (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hy) i
  let c₀ : ℝ := (1 + ∑ i : E, y i) / ((d : ℝ) + 1)
  have hsum_lower : -(d : ℝ) * ε ≤ ∑ i : E, y i :=
    (show -(d : ℝ) * ε = ∑ _i : E, (-ε) by simp [d]).trans_le
      (Finset.sum_le_sum fun i _ ↦ (abs_lt.mp (hy_coord i)).1.le)
  have hc₀_gt : ε < c₀ := by dsimp only [c₀]; rw [lt_div_iff₀ hd1]; nlinarith
  let w : Option E → ℝ := Option.elim' c₀ (fun i ↦ c₀ - y i)
  let z : Option E → (E → ℝ) :=
    Option.elim' (orderIdealIndicator (Set.univ : Set E)) (negBasisVec (E := E))
  have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option E)), 0 ≤ w o := by
    rintro (_ | i) _
    · exact (hε.trans hc₀_gt).le
    · change 0 ≤ c₀ - y i; linarith [(abs_lt.mp (hy_coord i)).2]
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option E)), w o = 1 := by
    rw [Fintype.sum_option]
    change c₀ + ∑ i : E, (c₀ - y i) = 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_div_cancel₀ (1 + ∑ i : E, y i) hd1.ne']
  have hz_mem : ∀ o ∈ (Finset.univ : Finset (Option E)), z o ∈ polarPreorderSimplex E := by
    rintro (_ | i) _ <;> rw [polarPreorderSimplex_def]
    · exact subset_convexHull ℝ _ (Or.inr rfl)
    · exact subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
  have hcomb_eq : ∑ o ∈ (Finset.univ : Finset (Option E)), w o • z o = y := funext fun j ↦ by
    rw [Finset.sum_apply, Fintype.sum_option]
    change c₀ * orderIdealIndicator (Set.univ : Set E) j +
      ∑ i : E, (c₀ - y i) * negBasisVec i j = y j
    rw [orderIdealIndicator_univ, Pi.one_apply, mul_one, Finset.sum_eq_single j]
    · rw [negBasisVec_apply_self]; ring
    · intro i _ hij; rw [negBasisVec_apply_of_ne hij.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [polarPreorderSimplex_def]
  exact hcomb_eq ▸ (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum hz_mem

end Simplex

/-! ### Least nonnegative order-reversing majorant and level decomposition -/

section Majorant

/-- The least nonnegative order-reversing majorant $\widehat{z} \in \mathbb{R}^E$ of $z$, defined at
each $i \in E$ by $\widehat{z}_i = \max_{j : i \le j} \max\{z_j, 0\}$. -/
noncomputable def orderReversingMajorant {E : Type*} [Preorder E] [Fintype E] (z : E → ℝ) :
    E → ℝ := by
  classical
  exact fun i ↦ (Finset.univ.filter fun j ↦ i ≤ j).sup'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun j ↦ max (z j) 0)

/-- Definitional characterization of `Order.orderReversingMajorant`. -/
theorem orderReversingMajorant_def {E : Type*} [Preorder E] [Fintype E] (z : E → ℝ) :
    orderReversingMajorant z = fun i ↦
      (@Finset.filter E (fun j ↦ i ≤ j) (Classical.decPred _) Finset.univ).sup'
        ⟨i, (@Finset.mem_filter E (fun j ↦ i ≤ j) (Classical.decPred _) Finset.univ i).mpr
          ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun j ↦ max (z j) 0) := rfl

/-- Coordinate evaluation of `Order.orderReversingMajorant`. -/
theorem orderReversingMajorant_apply {E : Type*} [Preorder E] [Fintype E] (z : E → ℝ) (i : E) :
    orderReversingMajorant z i =
      (@Finset.filter E (fun j ↦ i ≤ j) (Classical.decPred _) Finset.univ).sup'
        ⟨i, (@Finset.mem_filter E (fun j ↦ i ≤ j) (Classical.decPred _) Finset.univ i).mpr
          ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun j ↦ max (z j) 0) := rfl

private lemma posPart_le_orderReversingMajorant_of_le {E : Type*} [Preorder E] [Fintype E]
    {z : E → ℝ} {i j : E} (hij : i ≤ j) : posPart z j ≤ orderReversingMajorant z i := by
  rw [orderReversingMajorant_apply, posPart_apply]
  exact Finset.le_sup' (fun k ↦ max (z k) 0)
    ((@Finset.mem_filter E (fun k ↦ i ≤ k) (Classical.decPred _) Finset.univ j).mpr
      ⟨Finset.mem_univ j, hij⟩)

private lemma orderReversingMajorant_apply_le_iff {E : Type*} [Preorder E] [Fintype E]
    {z : E → ℝ} {i : E} {c : ℝ} :
    orderReversingMajorant z i ≤ c ↔ ∀ j : E, i ≤ j → posPart z j ≤ c := by
  rw [orderReversingMajorant_apply]
  refine (Finset.sup'_le_iff _ _).trans ⟨fun h j hij ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [posPart_apply]
    exact h j ((@Finset.mem_filter E (fun k ↦ i ≤ k) (Classical.decPred _) Finset.univ j).mpr
      ⟨Finset.mem_univ j, hij⟩)
  · simpa only [posPart_apply] using
      h j ((@Finset.mem_filter E (fun k ↦ i ≤ k) (Classical.decPred _) Finset.univ j).mp hj).2

private lemma exists_ge_eq_orderReversingMajorant {E : Type*} [Preorder E] [Fintype E]
    (z : E → ℝ) (i : E) : ∃ j : E, i ≤ j ∧ orderReversingMajorant z i = posPart z j := by
  rw [orderReversingMajorant_apply]
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup'
    ⟨i, (@Finset.mem_filter E (fun k ↦ i ≤ k) (Classical.decPred _) Finset.univ i).mpr
      ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun k ↦ max (z k) 0)
  exact ⟨j, ((@Finset.mem_filter E (fun k ↦ i ≤ k) (Classical.decPred _) Finset.univ j).mp hj).2,
    hsup⟩

/-- `Order.orderReversingMajorant` is coordinatewise nonnegative. -/
theorem orderReversingMajorant_nonneg {E : Type*} [Preorder E] [Fintype E] (z : E → ℝ) :
    0 ≤ orderReversingMajorant z :=
  fun i ↦ (posPart_nonneg z i).trans (posPart_le_orderReversingMajorant_of_le le_rfl)
/-- `Order.orderReversingMajorant z` is order-reversing (`Antitone`). -/
theorem antitone_orderReversingMajorant {E : Type*} [Preorder E] [Fintype E] (z : E → ℝ) :
    Antitone (orderReversingMajorant z) :=
  fun _ _ hij ↦ orderReversingMajorant_apply_le_iff.mpr fun _ hjk ↦
    posPart_le_orderReversingMajorant_of_le (hij.trans hjk)
/-- `Order.orderReversingMajorant z` coordinatewise dominates $z$. -/
theorem le_orderReversingMajorant {E : Type*} [Preorder E] [Fintype E] (z : E → ℝ) :
    z ≤ orderReversingMajorant z :=
  fun i ↦ (le_posPart z i).trans (posPart_le_orderReversingMajorant_of_le le_rfl)
/-- Minimality of `Order.orderReversingMajorant z`: any nonnegative antitone vector $v \ge z$
satisfies $\widehat{z} \le v$. -/
theorem orderReversingMajorant_le_of_antitone {E : Type*} [Preorder E] [Fintype E]
    {z v : E → ℝ} (hv0 : 0 ≤ v) (hvant : Antitone v) (hzv : z ≤ v) :
    orderReversingMajorant z ≤ v :=
  fun i ↦ orderReversingMajorant_apply_le_iff.mpr fun j hij ↦
    max_le ((hzv j).trans (hvant hij)) (hv0 i)
/-- `Order.orderReversingMajorant z` is the least element of the set of nonnegative order-reversing
vectors dominating $z$. -/
theorem isLeast_orderReversingMajorant {E : Type*} [Preorder E] [Fintype E] (z : E → ℝ) :
    IsLeast {v : E → ℝ | 0 ≤ v ∧ Antitone v ∧ z ≤ v} (orderReversingMajorant z) :=
  ⟨⟨orderReversingMajorant_nonneg z, antitone_orderReversingMajorant z,
    le_orderReversingMajorant z⟩,
   fun _ ⟨hv0, hvant, hzv⟩ ↦ orderReversingMajorant_le_of_antitone hv0 hvant hzv⟩
/-- The majorant of the zero vector is zero. -/
@[simp] theorem orderReversingMajorant_zero {E : Type*} [Preorder E] [Fintype E] :
    orderReversingMajorant (0 : E → ℝ) = 0 :=
  le_antisymm (orderReversingMajorant_le_of_antitone le_rfl antitone_const le_rfl)
    (orderReversingMajorant_nonneg 0)

/-- Nonnegative scalar multiplication commutes with `Order.orderReversingMajorant`. -/
theorem orderReversingMajorant_smul_of_nonneg {E : Type*} [Preorder E] [Fintype E]
    {c : ℝ} (hc : 0 ≤ c) (z : E → ℝ) :
    orderReversingMajorant (c • z) = c • orderReversingMajorant z := funext fun i ↦ by
  refine le_antisymm ?_ ?_
  · rw [orderReversingMajorant_apply_le_iff]; intro j hij
    rw [posPart_smul_of_nonneg hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (posPart_le_orderReversingMajorant_of_le hij) hc
  · obtain ⟨j, hij, hj⟩ := exists_ge_eq_orderReversingMajorant z i
    have hcj : c * posPart z j = posPart (c • z) j := by
      rw [posPart_smul_of_nonneg hc, Pi.smul_apply, smul_eq_mul]
    rw [Pi.smul_apply, smul_eq_mul, hj, hcj]; exact posPart_le_orderReversingMajorant_of_le hij

/-- On any integer input $z \in \mathbb{Z}^E$, `Order.orderReversingMajorant` takes nonnegative
integer values. -/
theorem exists_intCast_orderReversingMajorant {E : Type*} [Preorder E] [Fintype E] (z : E → ℤ) :
    ∃ w : E → ℤ, (∀ i, 0 ≤ w i) ∧
      orderReversingMajorant (LatticePolytope.intCast z) = LatticePolytope.intCast w := by
  choose j _ hj_eq using exists_ge_eq_orderReversingMajorant (LatticePolytope.intCast z)
  refine ⟨fun i ↦ max (z (j i)) 0, fun i ↦ le_max_right _ _, funext fun i ↦ ?_⟩
  rw [hj_eq i, posPart_apply, LatticePolytope.intCast_apply, LatticePolytope.intCast_apply]
  exact_mod_cast rfl

/-- The sup norm of `Order.orderReversingMajorant z` equals `‖posPart z‖`. -/
theorem norm_orderReversingMajorant {E : Type*} [Preorder E] [Fintype E] (z : E → ℝ) :
    ‖orderReversingMajorant z‖ = ‖posPart z‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
    rw [Real.norm_of_nonneg (orderReversingMajorant_nonneg z i),
      orderReversingMajorant_apply_le_iff]
    intro j _
    simpa only [Real.norm_of_nonneg (posPart_nonneg z j)] using norm_le_pi_norm (posPart z) j
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
    rw [Real.norm_of_nonneg (posPart_nonneg z i)]
    exact (posPart_le_orderReversingMajorant_of_le le_rfl).trans
      (by simpa only [Real.norm_of_nonneg (orderReversingMajorant_nonneg z i)] using
        norm_le_pi_norm (orderReversingMajorant z) i)

/-- Preorder-equivalent elements $i \sim_\tau j$ have equal majorant coordinates. -/
theorem orderReversingMajorant_eq_of_antisymmRel {E : Type*} [Preorder E] [Fintype E]
    {z : E → ℝ} {i j : E} (h : AntisymmRel (· ≤ ·) i j) :
    orderReversingMajorant z i = orderReversingMajorant z j :=
  le_antisymm (antitone_orderReversingMajorant z h.2) (antitone_orderReversingMajorant z h.1)

end Majorant

section LevelDecomposition

/-- Strictly increasing sorted list of distinct positive coordinate values of $v \in \mathbb{R}^E$.
-/
noncomputable def posLevels {E : Type*} [Fintype E] (v : E → ℝ) : List ℝ := by
  classical exact ((Finset.univ.image v).filter (0 < ·)).sort (· ≤ ·)
/-- Definitional characterization of `Order.posLevels`. -/
theorem posLevels_def {E : Type*} [Fintype E] (v : E → ℝ) :
    posLevels v =
      (@Finset.filter ℝ (0 < ·) (Classical.decPred _)
        (@Finset.image E ℝ (Classical.decEq ℝ) v Finset.univ)).sort (· ≤ ·) := rfl

/-- Membership in `Order.posLevels v`: $a \in \mathrm{posLevels}\,v$ iff $a > 0$ and $a = v_i$ for
some $i \in E$. -/
theorem mem_posLevels_iff {E : Type*} [Fintype E] {v : E → ℝ} {a : ℝ} :
    a ∈ posLevels v ↔ 0 < a ∧ ∃ i : E, v i = a := by
  classical
  simp only [posLevels, Finset.mem_sort, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact and_comm

/-- The $k$-th positive level value $a_k$ of $v \in \mathbb{R}^E$. -/
noncomputable def posLevelVal {E : Type*} [Fintype E] (v : E → ℝ)
    (k : Fin (posLevels v).length) : ℝ := (posLevels v).get k
/-- Definitional characterization of `Order.posLevelVal`. -/
theorem posLevelVal_def {E : Type*} [Fintype E] (v : E → ℝ) (k : Fin (posLevels v).length) :
    posLevelVal v k = (posLevels v).get k := rfl

/-- The preceding level value $a_{k-1}$ ($0$ when $k = 0$, and the $(k - 1)$-th entry otherwise). -/
noncomputable def prevPosLevelVal {E : Type*} [Fintype E] (v : E → ℝ)
    (k : Fin (posLevels v).length) : ℝ :=
  if h : k.val = 0 then 0 else (posLevels v).get ⟨k.val - 1, by omega⟩
/-- Definitional characterization of `Order.prevPosLevelVal`. -/
theorem prevPosLevelVal_def {E : Type*} [Fintype E] (v : E → ℝ) (k : Fin (posLevels v).length) :
    prevPosLevelVal v k =
      if h : k.val = 0 then 0 else (posLevels v).get ⟨k.val - 1, by omega⟩ := rfl

/-- Superlevel order ideal $I_a = \{i \in E : a \le v_i\}$ of an antitone vector $v$. -/
def levelOrderIdeal {E : Type*} [Preorder E] {v : E → ℝ} (hv : Antitone v) (a : ℝ) : LowerSet E :=
  ⟨{i : E | a ≤ v i}, fun _ _ hij hj ↦ hj.trans (hv hij)⟩
/-- Definitional characterization of `Order.levelOrderIdeal`. -/
theorem levelOrderIdeal_def {E : Type*} [Preorder E] {v : E → ℝ} (hv : Antitone v) (a : ℝ) :
    levelOrderIdeal hv a = ⟨{i : E | a ≤ v i}, fun _ _ hij hj ↦ hj.trans (hv hij)⟩ := rfl
@[simp, grind =] lemma mem_levelOrderIdeal {E : Type*} [Preorder E] {v : E → ℝ}
    {hv : Antitone v} {a : ℝ} {i : E} : i ∈ levelOrderIdeal hv a ↔ a ≤ v i := Iff.rfl

/-- The list `Order.posLevels v` is strictly increasing (`List.SortedLT`). -/
theorem posLevels_sorted_lt {E : Type*} [Fintype E] (v : E → ℝ) : (posLevels v).SortedLT := by
  classical exact Finset.sortedLT_sort _

/-- Pairwise strict-inequality form of `Order.posLevels_sorted_lt`. -/
theorem posLevels_pairwise_lt {E : Type*} [Fintype E] (v : E → ℝ) :
    (posLevels v).Pairwise (· < ·) := (posLevels_sorted_lt v).pairwise

/-- For a nonnegative vector $v \ge 0$, `Order.posLevels v` is empty if and only if $v = 0$. -/
theorem posLevels_eq_nil_iff {E : Type*} [Fintype E] {v : E → ℝ} (hv0 : 0 ≤ v) :
    posLevels v = [] ↔ v = 0 := by
  refine ⟨fun hnil ↦ funext fun i ↦ ?_, ?_⟩
  · rcases (show 0 ≤ v i from hv0 i).eq_or_lt with h0 | hpos
    · exact h0.symm
    · have hmem : v i ∈ posLevels v := mem_posLevels_iff.mpr ⟨hpos, i, rfl⟩
      rw [hnil] at hmem; cases hmem
  · rintro rfl; rw [List.eq_nil_iff_forall_not_mem]; rintro a ha
    rcases mem_posLevels_iff.mp ha with ⟨hpos, _, rfl⟩; exact lt_irrefl (0 : ℝ) hpos

/-- Every consecutive level increment $a_k - a_{k-1}$ of `Order.posLevels v` is strictly positive.
-/
theorem posLevelGap_pos {E : Type*} [Fintype E] (v : E → ℝ) (k : Fin (posLevels v).length) :
    0 < posLevelVal v k - prevPosLevelVal v k := by
  rw [posLevelVal_def, prevPosLevelVal_def]
  split_ifs with hk0
  · rw [sub_zero]; exact (mem_posLevels_iff.mp (List.get_mem (posLevels v) k)).1
  · exact sub_pos.mpr ((posLevels_sorted_lt v).strictMono_get (Fin.mk_lt_mk.mpr (by omega)))

/-- Each positive level order ideal $I_k = \{i \in E : v_i \ge a_k\}$ is nonempty. -/
theorem levelOrderIdeal_nonempty {E : Type*} [Preorder E] [Fintype E] {v : E → ℝ}
    (hvant : Antitone v) (k : Fin (posLevels v).length) :
    (levelOrderIdeal hvant (posLevelVal v k) : Set E).Nonempty := by
  obtain ⟨_, i, hi⟩ := mem_posLevels_iff.mp (List.get_mem (posLevels v) k)
  exact ⟨i, hi.ge⟩

private noncomputable def levelStepSeq {E : Type*} [Fintype E] (v : E → ℝ) (r : ℕ) : ℝ :=
  if _ : r = 0 then 0
  else if hlt : r - 1 < (posLevels v).length then (posLevels v).get ⟨r - 1, hlt⟩ else 0

private lemma levelStepSeq_zero {E : Type*} [Fintype E] (v : E → ℝ) : levelStepSeq v 0 = 0 :=
  dite_eq_left rfl

private lemma levelStepSeq_succ {E : Type*} [Fintype E] (v : E → ℝ) {r : ℕ}
    (hr : r < (posLevels v).length) : levelStepSeq v (r + 1) = posLevelVal v ⟨r, hr⟩ := by
  simp [levelStepSeq, posLevelVal_def, hr]

private lemma levelStepSeq_sub_eq_gap {E : Type*} [Fintype E] (v : E → ℝ)
    (k : Fin (posLevels v).length) :
    levelStepSeq v (k.val + 1) - levelStepSeq v k.val =
      posLevelVal v k - prevPosLevelVal v k := by
  rw [levelStepSeq_succ v k.isLt, prevPosLevelVal_def]
  have hmk : (⟨k.val, k.isLt⟩ : Fin (posLevels v).length) = k := rfl
  rw [hmk]
  by_cases hk0 : k.val = 0
  · rw [dite_eq_left hk0, hk0, levelStepSeq_zero]
  · have hlt : k.val - 1 < (posLevels v).length := by omega
    simp [levelStepSeq, hk0, hlt]

/-- Level decomposition of a nonnegative order-reversing vector $v \in \mathbb{R}^E$:
$v = \sum_{k} (a_k - a_{k-1}) \mathbf{1}_{I_k}$. -/
theorem eq_sum_posLevels_orderIdealIndicator {E : Type*} [Preorder E] [Fintype E]
    {v : E → ℝ} (hv0 : 0 ≤ v) (hvant : Antitone v) :
    v = ∑ k : Fin (posLevels v).length,
      (posLevelVal v k - prevPosLevelVal v k) •
        orderIdealIndicator (levelOrderIdeal hvant (posLevelVal v k) : Set E) := funext fun i ↦ by
  rw [Finset.sum_apply]
  rcases (show 0 ≤ v i from hv0 i).eq_or_lt with h0 | hpos
  · rw [← h0]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk_pos : 0 < posLevelVal v k := (mem_posLevels_iff.mp (List.get_mem (posLevels v) k)).1
    have hnot : i ∉ (levelOrderIdeal hvant (posLevelVal v k) : Set E) := by
      rw [SetLike.mem_coe, mem_levelOrderIdeal, ← h0]; linarith
    simp [hnot]
  · obtain ⟨l, hl⟩ := List.mem_iff_get.mp (mem_posLevels_iff.mpr ⟨hpos, i, rfl⟩)
    have hl' : posLevelVal v l = v i := hl
    have hterm : ∀ k : Fin (posLevels v).length,
        ((posLevelVal v k - prevPosLevelVal v k) •
          orderIdealIndicator (levelOrderIdeal hvant (posLevelVal v k) : Set E)) i =
          if k.val ≤ l.val then levelStepSeq v (k.val + 1) - levelStepSeq v k.val else 0 := by
      intro k
      have hiff : i ∈ levelOrderIdeal hvant (posLevelVal v k) ↔ k.val ≤ l.val := by
        rw [mem_levelOrderIdeal, ← hl', posLevelVal_def, posLevelVal_def,
          (posLevels_sorted_lt v).strictMono_get.le_iff_le]
        exact Fin.le_def
      by_cases hkl : k.val ≤ l.val
      · rw [Pi.smul_apply, orderIdealIndicator_apply_of_mem (hiff.mpr hkl), smul_eq_mul, mul_one,
          ite_eq_left hkl, levelStepSeq_sub_eq_gap]
      · rw [Pi.smul_apply, orderIdealIndicator_apply_of_notMem (mt hiff.mp hkl), smul_eq_mul,
          mul_zero, ite_eq_right hkl]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range
      (fun r ↦ if r ≤ l.val then levelStepSeq v (r + 1) - levelStepSeq v r else 0)
      (posLevels v).length, ← Finset.sum_filter]
    have hfilt : (Finset.range (posLevels v).length).filter (· ≤ l.val) =
        Finset.range (l.val + 1) := by ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.sum_range_sub (levelStepSeq v) (l.val + 1), levelStepSeq_succ v l.isLt,
      levelStepSeq_zero, sub_zero, hl']

/-- For any nonnegative vector $v \ge 0$, the telescoping sum of positive level increments equals
$\|v\|_\infty$. -/
theorem sum_posLevelGap_eq_norm {E : Type*} [Fintype E] {v : E → ℝ} (hv0 : 0 ≤ v) :
    ∑ k : Fin (posLevels v).length, (posLevelVal v k - prevPosLevelVal v k) = ‖v‖ := by
  by_cases hnil : posLevels v = []
  · have hvz : v = 0 := (posLevels_eq_nil_iff hv0).mp hnil
    have hlen : (posLevels v).length = 0 := by simp [hnil]
    subst hvz; rw [norm_zero]
    exact Finset.sum_eq_zero fun k _ ↦ (hlen ▸ k).elim0
  · have hlen_pos : 0 < (posLevels v).length := List.length_pos_iff.mpr hnil
    simp_rw [← levelStepSeq_sub_eq_gap]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ levelStepSeq v (r + 1) - levelStepSeq v r)
      (posLevels v).length]
    have hn : (posLevels v).length = ((posLevels v).length - 1) + 1 := by omega
    rw [hn, Finset.sum_range_sub (levelStepSeq v), levelStepSeq_succ v (by omega),
      levelStepSeq_zero, sub_zero]
    let last : Fin (posLevels v).length := ⟨(posLevels v).length - 1, by omega⟩
    change posLevelVal v last = ‖v‖
    obtain ⟨hlast_pos, i₀, hi₀⟩ := mem_posLevels_iff.mp (List.get_mem (posLevels v) last)
    refine le_antisymm ?_ ?_
    · have hnorm := norm_le_pi_norm v i₀
      rwa [Real.norm_of_nonneg (hv0 i₀), hi₀] at hnorm
    · rw [posLevelVal_def, pi_norm_le_iff_of_nonneg hlast_pos.le]; intro i
      rw [Real.norm_of_nonneg (hv0 i)]
      rcases (show 0 ≤ v i from hv0 i).eq_or_lt with h0 | hpos
      · linarith
      · obtain ⟨k, hk⟩ := List.mem_iff_get.mp (mem_posLevels_iff.mpr ⟨hpos, i, rfl⟩)
        rw [← hk]
        exact (posLevels_sorted_lt v).strictMono_get.monotone (Fin.mk_le_mk.mpr (by omega))

end LevelDecomposition

/-! ### Minkowski functional and integer dilation scales -/

section Gauge

/-- The Minkowski functional $\gamma_\tau(z) = \inf \{ r \ge 0 : z \in r \mathcal{R}_\tau^\vee \}$
of `Order.polarPreorderPolytope E`. -/
noncomputable def preorderGauge (E : Type*) [Preorder E] (z : E → ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ z ∈ r • polarPreorderPolytope E}
/-- Definitional characterization of `Order.preorderGauge`. -/
theorem preorderGauge_def (E : Type*) [Preorder E] (z : E → ℝ) :
    preorderGauge E z = sInf {r : ℝ | 0 ≤ r ∧ z ∈ r • polarPreorderPolytope E} := rfl

/-- The dilation-scale set in `Order.preorderGauge` is bounded below by $0$. -/
theorem bddBelow_preorderGauge_set (E : Type*) [Preorder E] (z : E → ℝ) :
    BddBelow {r : ℝ | 0 ≤ r ∧ z ∈ r • polarPreorderPolytope E} := ⟨0, fun _ hr ↦ hr.1⟩

/-- For any finite nonempty preorder $E$ and any $z \in \mathbb{R}^E$, there exists $r \ge 0$ such
that $z \in r \mathcal{R}_\tau^\vee$. -/
theorem preorderGauge_set_nonempty (E : Type*) [Preorder E] [Finite E] [Nonempty E] (z : E → ℝ) :
    {r : ℝ | 0 ≤ r ∧ z ∈ r • polarPreorderPolytope E}.Nonempty := by
  have habs : Absorbent ℝ (polarPreorderPolytope E) :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp (zero_mem_interior_polarPreorderPolytope E))
  obtain ⟨r, hr, hz⟩ := habs.gauge_set_nonempty (x := z); exact ⟨r, hr.le, hz⟩

/-- Evaluating `Order.preorderGauge E` at $0$ gives $0$. -/
@[simp] theorem preorderGauge_zero (E : Type*) [Preorder E] : preorderGauge E 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := polarPreorderPolytope_nonempty E
  exact le_antisymm
    (csInf_le (bddBelow_preorderGauge_set E 0) ⟨le_rfl, x₀, hx₀, zero_smul ℝ x₀⟩)
    (Real.sInf_nonneg fun _ hr ↦ hr.1)

/-- `Order.preorderGauge E` is nonnegative everywhere. -/
theorem preorderGauge_nonneg (E : Type*) [Preorder E] (z : E → ℝ) : 0 ≤ preorderGauge E z :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

/-- `Order.preorderGauge E` agrees with Mathlib's `gauge (polarPreorderPolytope E)`. -/
theorem preorderGauge_eq_gauge (E : Type*) [Preorder E] (z : E → ℝ) :
    preorderGauge E z = gauge (polarPreorderPolytope E) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [preorderGauge_zero, gauge_zero]
  · rw [preorderGauge_def, gauge_def]; congr 1; ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun ⟨hr, hmem⟩ ↦ ⟨hr.lt_of_ne' ?_, hmem⟩, fun ⟨hr, hmem⟩ ↦ ⟨hr.le, hmem⟩⟩
    rintro rfl; rcases hmem with ⟨x, _, h0⟩; exact hz (by simpa using h0.symm)

/-- Positive homogeneity of `Order.preorderGauge E` for nonnegative scalars $c \ge 0$. -/
theorem preorderGauge_smul_of_nonneg (E : Type*) [Preorder E]
    {c : ℝ} (hc : 0 ≤ c) (z : E → ℝ) :
    preorderGauge E (c • z) = c * preorderGauge E z := by
  rw [preorderGauge_eq_gauge, preorderGauge_eq_gauge, gauge_smul_of_nonneg hc, smul_eq_mul]

private noncomputable def gaugeRhs (E : Type*) [Preorder E] [Fintype E] (z : E → ℝ) : ℝ :=
  ‖posPart z‖ + l1Norm (orderReversingMajorant z - z)

private lemma gaugeRhs_nonneg (E : Type*) [Preorder E] [Fintype E] (z : E → ℝ) :
    0 ≤ gaugeRhs E z := add_nonneg (norm_nonneg _) (l1Norm_nonneg _)

private lemma gaugeRhs_smul_of_nonneg (E : Type*) [Preorder E] [Fintype E]
    {c : ℝ} (hc : 0 ≤ c) (z : E → ℝ) : gaugeRhs E (c • z) = c * gaugeRhs E z := by
  dsimp only [gaugeRhs]
  have hsub : orderReversingMajorant (c • z) - c • z = c • (orderReversingMajorant z - z) := by
    rw [orderReversingMajorant_smul_of_nonneg hc, smul_sub]
  rw [posPart_smul_of_nonneg hc, norm_smul, Real.norm_of_nonneg hc, hsub, l1Norm_smul_of_nonneg hc,
    mul_add]

private lemma gaugeRhs_eq_zero_iff (E : Type*) [Preorder E] [Fintype E] {z : E → ℝ} :
    gaugeRhs E z = 0 ↔ z = 0 := by
  dsimp only [gaugeRhs]
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp⟩
  have hp0 : ‖posPart z‖ = 0 :=
    le_antisymm (by linarith [l1Norm_nonneg (orderReversingMajorant z - z)]) (norm_nonneg _)
  have hl0 : l1Norm (orderReversingMajorant z - z) = 0 :=
    le_antisymm (by linarith [norm_nonneg (posPart z)]) (l1Norm_nonneg _)
  have hpos_eq : posPart z = 0 := norm_eq_zero.mp hp0
  have hmaj_eq : orderReversingMajorant z = z := sub_eq_zero.mp (l1Norm_eq_zero_iff.mp hl0)
  funext i
  have hle0 : z i ≤ 0 := by have := le_posPart z i; rwa [hpos_eq, Pi.zero_apply] at this
  have hge0 : 0 ≤ z i := by have := orderReversingMajorant_nonneg z i; rwa [hmaj_eq] at this
  exact le_antisymm hle0 hge0

private lemma mem_polarPreorderPolytope_iff_gaugeRhs_le_one (E : Type*) [Preorder E] [Fintype E]
    [Nonempty E] {z : E → ℝ} : z ∈ polarPreorderPolytope E ↔ gaugeRhs E z ≤ 1 := by
  constructor
  · have hgen : polarPreorderGenerators E ⊆ {x : E → ℝ | gaugeRhs E x ≤ 1} := by
      rintro v (⟨i, rfl⟩ | ⟨I, _, rfl⟩)
      · have hp : posPart (negBasisVec i) = 0 := funext fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [posPart_apply]
          · simp [posPart_apply, negBasisVec_apply_of_ne hji]
        have hmaj : orderReversingMajorant (negBasisVec i) = 0 := by
          refine le_antisymm (orderReversingMajorant_le_of_antitone le_rfl antitone_const ?_)
            (orderReversingMajorant_nonneg _)
          intro j; by_cases hji : j = i
          · subst hji; simp
          · simp [negBasisVec_apply_of_ne hji]
        have hl1 : l1Norm (0 - negBasisVec i) = 1 := by
          rw [l1Norm_def, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [negBasisVec_apply_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        change ‖posPart (negBasisVec i)‖ + l1Norm (orderReversingMajorant (negBasisVec i) -
          negBasisVec i) ≤ 1
        rw [hp, norm_zero, hmaj, hl1]; norm_num
      · let u := orderIdealIndicator (I : Set E)
        have hu0 : 0 ≤ u := fun j ↦ orderIdealIndicator_nonneg (I : Set E) j
        have huant : Antitone u := antitone_orderIdealIndicator I.lower
        have hmaj : orderReversingMajorant u = u :=
          le_antisymm (orderReversingMajorant_le_of_antitone hu0 huant le_rfl)
            (le_orderReversingMajorant u)
        have hp_le : ‖posPart u‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
          rw [Real.norm_of_nonneg (posPart_nonneg u j), posPart_apply,
            max_eq_left (show 0 ≤ u j from hu0 j)]
          exact orderIdealIndicator_le_one (I : Set E) j
        change ‖posPart u‖ + l1Norm (orderReversingMajorant u - u) ≤ 1
        rw [hmaj, sub_self, l1Norm_zero, add_zero]; exact hp_le
    have hconv : Convex ℝ {x : E → ℝ | gaugeRhs E x ≤ 1} := fun x hx y hy a b ha hb hab ↦ by
      change gaugeRhs E (a • x + b • y) ≤ 1
      change gaugeRhs E x ≤ 1 at hx; change gaugeRhs E y ≤ 1 at hy
      have hp_le : ‖posPart (a • x + b • y)‖ ≤ a * ‖posPart x‖ + b * ‖posPart y‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
        rw [Real.norm_of_nonneg (posPart_nonneg _ j), posPart_apply, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have hxj : max (x j) 0 ≤ ‖posPart x‖ := by
          have h := norm_le_pi_norm (posPart x) j
          rwa [Real.norm_of_nonneg (posPart_nonneg x j), posPart_apply] at h
        have hyj : max (y j) 0 ≤ ‖posPart y‖ := by
          have h := norm_le_pi_norm (posPart y) j
          rwa [Real.norm_of_nonneg (posPart_nonneg y j), posPart_apply] at h
        exact max_le (by nlinarith [le_max_left (x j) 0, le_max_left (y j) 0]) (by positivity)
      have hmaj_le : orderReversingMajorant (a • x + b • y) ≤
          a • orderReversingMajorant x + b • orderReversingMajorant y :=
        orderReversingMajorant_le_of_antitone
          (fun j ↦ add_nonneg (mul_nonneg ha (orderReversingMajorant_nonneg x j))
            (mul_nonneg hb (orderReversingMajorant_nonneg y j)))
          (fun _ _ hij ↦ add_le_add
            (mul_le_mul_of_nonneg_left (antitone_orderReversingMajorant x hij) ha)
            (mul_le_mul_of_nonneg_left (antitone_orderReversingMajorant y hij) hb))
          (fun j ↦ add_le_add
            (mul_le_mul_of_nonneg_left (le_orderReversingMajorant x j) ha)
            (mul_le_mul_of_nonneg_left (le_orderReversingMajorant y j) hb))
      have hl1_le : l1Norm (orderReversingMajorant (a • x + b • y) - (a • x + b • y)) ≤
          a * l1Norm (orderReversingMajorant x - x) +
            b * l1Norm (orderReversingMajorant y - y) := by
        rw [l1Norm_of_nonneg (show 0 ≤ orderReversingMajorant (a • x + b • y) - (a • x + b • y)
              from fun j ↦ sub_nonneg.mpr (le_orderReversingMajorant _ j)),
          l1Norm_of_nonneg (show 0 ≤ orderReversingMajorant x - x
              from fun j ↦ sub_nonneg.mpr (le_orderReversingMajorant x j)),
          l1Norm_of_nonneg (show 0 ≤ orderReversingMajorant y - y
              from fun j ↦ sub_nonneg.mpr (le_orderReversingMajorant y j)),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj := hmaj_le j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith
      dsimp only [gaugeRhs] at hx hy ⊢; nlinarith
    rw [polarPreorderPolytope_of_nonempty]
    exact fun hz ↦ convexHull_min hgen hconv hz
  · intro hrho
    let v : E → ℝ := orderReversingMajorant z
    have hv0 : 0 ≤ v := orderReversingMajorant_nonneg z
    have hvant : Antitone v := antitone_orderReversingMajorant z
    let idx := (Fin (posLevels v).length ⊕ E) ⊕ Unit
    let w : idx → ℝ := Sum.elim
      (Sum.elim (fun k ↦ posLevelVal v k - prevPosLevelVal v k) (fun i ↦ v i - z i))
      (fun _ ↦ 1 - gaugeRhs E z)
    let pts : idx → (E → ℝ) := Sum.elim
      (Sum.elim
        (fun k ↦ orderIdealIndicator (levelOrderIdeal hvant (posLevelVal v k) : Set E))
        (fun i ↦ negBasisVec i))
      (fun _ ↦ 0)
    have hw_nonneg : ∀ t ∈ (Finset.univ : Finset idx), 0 ≤ w t := by
      rintro ((k | i) | _) _
      · exact (posLevelGap_pos v k).le
      · exact sub_nonneg.mpr (le_orderReversingMajorant z i)
      · exact sub_nonneg.mpr hrho
    have hw_sum : ∑ t ∈ (Finset.univ : Finset idx), w t = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton]
      change (∑ k : Fin (posLevels v).length, (posLevelVal v k - prevPosLevelVal v k) +
        ∑ i : E, (v i - z i)) + (1 - gaugeRhs E z) = 1
      have hgap : ∑ k : Fin (posLevels v).length, (posLevelVal v k - prevPosLevelVal v k) =
          ‖posPart z‖ := by rw [sum_posLevelGap_eq_norm hv0, norm_orderReversingMajorant]
      have hl1 : ∑ i : E, (v i - z i) = l1Norm (v - z) :=
        (l1Norm_of_nonneg (show 0 ≤ v - z from fun i ↦
          sub_nonneg.mpr (le_orderReversingMajorant z i))).symm
      rw [hgap, hl1]; dsimp only [gaugeRhs, v]; ring
    have hpts_mem : ∀ t ∈ (Finset.univ : Finset idx), pts t ∈ polarPreorderPolytope E := by
      rintro ((k | i) | _) _
      · exact orderIdealIndicator_mem_polarPreorderPolytope (levelOrderIdeal_nonempty hvant k)
      · exact negBasisVec_mem_polarPreorderPolytope i
      · exact zero_mem_polarPreorderPolytope E
    have hcomb_eq : ∑ t ∈ (Finset.univ : Finset idx), w t • pts t = z := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton]
      change (∑ k : Fin (posLevels v).length,
          (posLevelVal v k - prevPosLevelVal v k) •
            orderIdealIndicator (levelOrderIdeal hvant (posLevelVal v k) : Set E) +
          ∑ i : E, (v i - z i) • negBasisVec i) + (1 - gaugeRhs E z) • (0 : E → ℝ) = z
      rw [← eq_sum_posLevels_orderIdealIndicator hv0 hvant, smul_zero, add_zero]
      funext j
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j]
      · rw [Pi.smul_apply, negBasisVec_apply_self, smul_eq_mul]; ring
      · intro i _ hij; rw [Pi.smul_apply, negBasisVec_apply_of_ne hij.symm, smul_eq_mul, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hcomb_eq ▸ (convex_polarPreorderPolytope E).sum_mem hw_nonneg hw_sum hpts_mem

private lemma mem_smul_polarPreorderPolytope_iff_gaugeRhs_le (E : Type*) [Preorder E] [Fintype E]
    [Nonempty E] {m : ℝ} (hm : 0 ≤ m) {z : E → ℝ} :
    z ∈ m • polarPreorderPolytope E ↔ gaugeRhs E z ≤ m := by
  rcases hm.eq_or_lt with rfl | hpos
  · refine ⟨?_, fun hle ↦ ?_⟩
    · rintro ⟨x, _, h0⟩
      have hz0 : z = 0 := by simpa using h0.symm
      rw [hz0, (gaugeRhs_eq_zero_iff E).mpr rfl]
    · have hz0 : z = 0 := (gaugeRhs_eq_zero_iff E).mp (le_antisymm hle (gaugeRhs_nonneg E z))
      subst hz0; obtain ⟨x₀, hx₀⟩ := polarPreorderPolytope_nonempty E
      exact ⟨x₀, hx₀, zero_smul ℝ x₀⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne', mem_polarPreorderPolytope_iff_gaugeRhs_le_one,
      gaugeRhs_smul_of_nonneg E (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos, mul_one]

/-- Closed norm formula for the Minkowski functional of `Order.polarPreorderPolytope E`:
$\gamma_\tau(z) = \|z_+\|_\infty + \|\widehat{z} - z\|_1$. -/
theorem preorderGauge_eq_norm_posPart_add_l1Norm (E : Type*) [Preorder E] [Fintype E] [Nonempty E]
    (z : E → ℝ) :
    preorderGauge E z = ‖posPart z‖ + l1Norm (orderReversingMajorant z - z) := by
  change preorderGauge E z = gaugeRhs E z
  rw [preorderGauge_def]
  have hset : {r : ℝ | 0 ≤ r ∧ z ∈ r • polarPreorderPolytope E} = Set.Ici (gaugeRhs E z) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun ⟨hr, hz⟩ ↦ (mem_smul_polarPreorderPolytope_iff_gaugeRhs_le E hr).mp hz,
      fun hle ↦ ⟨(gaugeRhs_nonneg E z).trans hle,
        (mem_smul_polarPreorderPolytope_iff_gaugeRhs_le E ((gaugeRhs_nonneg E z).trans hle)).mpr
          hle⟩⟩
  rw [hset, csInf_Ici]

/-- Sublevel-set characterization of nonnegative dilates of `Order.polarPreorderPolytope E`:
for every $m \ge 0$, $m \mathcal{R}_\tau^\vee = \{ z \in \mathbb{R}^E : \gamma_\tau(z) \le m \}$. -/
theorem smul_polarPreorderPolytope_eq_sublevel (E : Type*) [Preorder E] [Finite E] [Nonempty E]
    {m : ℝ} (hm : 0 ≤ m) :
    m • polarPreorderPolytope E = {z : E → ℝ | preorderGauge E z ≤ m} := by
  have := Fintype.ofFinite E
  ext z; change z ∈ m • polarPreorderPolytope E ↔ preorderGauge E z ≤ m
  rw [preorderGauge_eq_norm_posPart_add_l1Norm]
  exact mem_smul_polarPreorderPolytope_iff_gaugeRhs_le E hm

/-- Unit-ball characterization: $z \in \mathcal{R}_\tau^\vee \iff \gamma_\tau(z) \le 1$. -/
theorem mem_polarPreorderPolytope_iff_preorderGauge_le_one (E : Type*) [Preorder E] [Finite E]
    [Nonempty E] {z : E → ℝ} : z ∈ polarPreorderPolytope E ↔ preorderGauge E z ≤ 1 := by
  simpa only [one_smul, Set.mem_ofPred_eq] using
    Set.ext_iff.mp (smul_polarPreorderPolytope_eq_sublevel E zero_le_one) z

/-- Definite-zero property of `Order.preorderGauge E` on finite nonempty preorders:
$\gamma_\tau(z) = 0 \iff z = 0$. -/
theorem preorderGauge_eq_zero_iff (E : Type*) [Preorder E] [Finite E] [Nonempty E] {z : E → ℝ} :
    preorderGauge E z = 0 ↔ z = 0 := by
  have := Fintype.ofFinite E
  rw [preorderGauge_eq_norm_posPart_add_l1Norm]; exact gaugeRhs_eq_zero_iff E

/-- Nonnegative integer dilation scale of an integer lattice vector $z \in \mathbb{Z}^E$ with
respect to a finite preorder $E$. -/
noncomputable def preorderIntScale (E : Type*) [Preorder E] [Fintype E] (z : E → ℤ) : ℕ := by
  classical
  exact Finset.univ.sup (fun i ↦ (z i).toNat) +
    ∑ i : E,
      (Int.ofNat ((Finset.univ.filter fun j ↦ i ≤ j).sup'
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
          (fun j ↦ (z j).toNat)) - z i).toNat

/-- Definitional characterization of `Order.preorderIntScale`. -/
theorem preorderIntScale_def (E : Type*) [Preorder E] [Fintype E] (z : E → ℤ) :
    preorderIntScale E z =
      Finset.univ.sup (fun i ↦ (z i).toNat) +
        ∑ i : E,
          (Int.ofNat ((@Finset.filter E (fun j ↦ i ≤ j) (Classical.decPred _) Finset.univ).sup'
              ⟨i, (@Finset.mem_filter E (fun j ↦ i ≤ j) (Classical.decPred _) Finset.univ i).mpr
                ⟨Finset.mem_univ i, le_rfl⟩⟩
              (fun j ↦ (z j).toNat)) - z i).toNat := rfl

/-- On a finite nonempty preorder $E$, the real cast of `Order.preorderIntScale E z` coincides with
`Order.preorderGauge E (LatticePolytope.intCast z)`. -/
@[simp] theorem coe_preorderIntScale (E : Type*) [Preorder E] [Fintype E] [Nonempty E]
    (z : E → ℤ) :
    (preorderIntScale E z : ℝ) = preorderGauge E (LatticePolytope.intCast z) := by
  have htoNat_cast : ∀ n : ℤ, ((n.toNat : ℕ) : ℝ) = max (n : ℝ) 0 := fun n ↦ by
    rcases le_or_gt 0 n with hn | hn
    · rw [max_eq_left (by exact_mod_cast hn)]; exact_mod_cast Int.toNat_of_nonneg hn
    · rw [Int.toNat_of_nonpos hn.le, max_eq_right (by exact_mod_cast hn.le), Nat.cast_zero]
  have hsup_natCast : ∀ (t : Finset E) (ht : t.Nonempty) (g : E → ℕ),
      ((t.sup' ht g : ℕ) : ℝ) = t.sup' ht (fun j ↦ (g j : ℝ)) := fun t ht g ↦
    le_antisymm
      (by obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' ht g
          rw [heq]; exact Finset.le_sup' (fun k ↦ (g k : ℝ)) hj)
      (Finset.sup'_le ht _ fun j hj ↦ Nat.cast_le.mpr (Finset.le_sup' g hj))
  rw [preorderGauge_eq_norm_posPart_add_l1Norm, norm_posPart_eq_sup',
    l1Norm_of_nonneg (show 0 ≤ orderReversingMajorant (LatticePolytope.intCast z) -
      LatticePolytope.intCast z from fun i ↦ sub_nonneg.mpr (le_orderReversingMajorant _ i)),
    preorderIntScale_def, Nat.cast_add, Nat.cast_sum]
  congr 1
  · rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hsup_natCast]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    rw [htoNat_cast, LatticePolytope.intCast_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    let s := @Finset.filter E (fun j ↦ i ≤ j) (Classical.decPred _) Finset.univ
    have hmem_i : i ∈ s := (@Finset.mem_filter E (fun j ↦ i ≤ j) (Classical.decPred _)
      Finset.univ i).mpr ⟨Finset.mem_univ i, le_rfl⟩
    have hs : s.Nonempty := ⟨i, hmem_i⟩
    set M : ℕ := s.sup' hs (fun j ↦ (z j).toNat)
    have hzi_le : z i ≤ Int.ofNat M :=
      (Int.self_le_toNat (z i)).trans (Int.ofNat_le.mpr
        (Finset.le_sup' (fun j ↦ (z j).toNat) hmem_i))
    have hcast_diff : (((Int.ofNat M - z i).toNat : ℕ) : ℝ) = (M : ℝ) - (z i : ℝ) := by
      have h1 : (((Int.ofNat M - z i).toNat : ℕ) : ℤ) = (M : ℤ) - z i :=
        Int.toNat_of_nonneg (sub_nonneg.mpr hzi_le)
      exact_mod_cast h1
    have hsup_cast : (M : ℝ) = orderReversingMajorant (LatticePolytope.intCast z) i := by
      rw [orderReversingMajorant_apply, hsup_natCast s hs (fun j ↦ (z j).toNat)]
      refine Finset.sup'_congr hs rfl fun j _ ↦ ?_
      rw [htoNat_cast, LatticePolytope.intCast_apply]
    rw [Pi.sub_apply, hcast_diff, hsup_cast, LatticePolytope.intCast_apply]

/-- Integrality of dilation scales on $\mathbb{Z}^E$: for every $z \in \mathbb{Z}^E$,
$\gamma_\tau(z)$ belongs to $\mathbb{Z}_{\ge 0}$. -/
theorem preorderGauge_intCast_mem_nat (E : Type*) [Preorder E] [Finite E] [Nonempty E]
    (z : E → ℤ) : ∃ n : ℕ, preorderGauge E (LatticePolytope.intCast z) = (n : ℝ) := by
  have := Fintype.ofFinite E
  exact ⟨preorderIntScale E z, (coe_preorderIntScale E z).symm⟩

/-- Integer lattice-point membership in $m \mathcal{R}_\tau^\vee$ is governed by
`Order.preorderIntScale E z ≤ m`. -/
theorem mem_latticeSet_polarPreorderPolytope_iff (E : Type*) [Preorder E] [Fintype E] [Nonempty E]
    {m : ℕ} {z : E → ℤ} :
    z ∈ LatticePolytope.latticeSet (polarPreorderPolytope E) m ↔ preorderIntScale E z ≤ m := by
  rw [LatticePolytope.mem_latticeSet]
  change LatticePolytope.intCast z ∈ (m : ℝ) • polarPreorderPolytope E ↔ preorderIntScale E z ≤ m
  rw [smul_polarPreorderPolytope_eq_sublevel E (Nat.cast_nonneg m), Set.mem_ofPred_eq,
    ← coe_preorderIntScale, Nat.cast_le]

end Gauge

/-! ### Benchmark checks on `Fin 2` versus `(Fin 2)ᵒᵈ` -/

section Benchmark

/-- Real-gauge benchmark confirming orientation dependence on `Fin 2` vs `(Fin 2)ᵒᵈ` at
$z = (-2, 3)$: $\gamma_{\mathrm{Fin}\,2}(-2, 3) = 8 \ne 5 =
\gamma_{(\mathrm{Fin}\,2)^{\mathrm{op}}}(-2, 3)$. -/
theorem preorderGauge_fin_two_vs_dual_benchmark :
    preorderGauge (Fin 2) (LatticePolytope.intCast ![-2, 3]) = 8 ∧
      preorderGauge (Fin 2)ᵒᵈ
        (LatticePolytope.intCast (fun i ↦ (![-2, 3] : Fin 2 → ℤ) (OrderDual.ofDual i))) = 5 := by
  let zR : Fin 2 → ℝ := LatticePolytope.intCast ![-2, 3]
  have hnorm1 : ‖posPart zR‖ = 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [zR, posPart_apply, LatticePolytope.intCast_apply]
    · have h := norm_le_pi_norm (posPart zR) 1
      simpa [zR, posPart_apply, LatticePolytope.intCast_apply] using h
  have hmaj1 : orderReversingMajorant zR = fun _ ↦ 3 := by
    refine le_antisymm (orderReversingMajorant_le_of_antitone (fun _ ↦ by norm_num)
      antitone_const fun i ↦ ?_) fun i ↦ ?_
    · fin_cases i
      · simp [zR, LatticePolytope.intCast_apply]; norm_num
      · simp [zR, LatticePolytope.intCast_apply]
    · have h1 : (3 : ℝ) ≤ orderReversingMajorant zR 1 := by
        simpa [zR, LatticePolytope.intCast_apply] using le_orderReversingMajorant zR 1
      fin_cases i
      · exact h1.trans (antitone_orderReversingMajorant zR (by decide : (0 : Fin 2) ≤ 1))
      · exact h1
  let zD : (Fin 2)ᵒᵈ → ℝ :=
    LatticePolytope.intCast (fun i ↦ (![-2, 3] : Fin 2 → ℤ) (OrderDual.ofDual i))
  have hnorm2 : ‖posPart zD‖ = 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · rcases OrderDual.toDual.surjective i with ⟨k, rfl⟩
      fin_cases k <;> simp [zD, posPart_apply, LatticePolytope.intCast_apply]
    · have h := norm_le_pi_norm (posPart zD) (OrderDual.toDual 1)
      simpa [zD, posPart_apply, LatticePolytope.intCast_apply] using h
  let wD : (Fin 2)ᵒᵈ → ℝ := fun i ↦ (![0, 3] : Fin 2 → ℝ) (OrderDual.ofDual i)
  have hmaj2 : orderReversingMajorant zD = wD := by
    refine le_antisymm (orderReversingMajorant_le_of_antitone ?_ ?_ ?_) ?_
    · intro i; rcases OrderDual.toDual.surjective i with ⟨k, rfl⟩; fin_cases k <;> simp [wD]
    · intro i j hij
      rcases OrderDual.toDual.surjective i with ⟨ki, rfl⟩
      rcases OrderDual.toDual.surjective j with ⟨kj, rfl⟩
      change kj ≤ ki at hij; fin_cases ki <;> fin_cases kj <;> simp_all [wD]
    · intro i; rcases OrderDual.toDual.surjective i with ⟨k, rfl⟩
      fin_cases k <;> simp [zD, wD, LatticePolytope.intCast_apply]
    · intro i; rcases OrderDual.toDual.surjective i with ⟨k, rfl⟩; fin_cases k
      · have h0 := orderReversingMajorant_nonneg zD (OrderDual.toDual 0); simpa [wD] using h0
      · have h1 := le_orderReversingMajorant zD (OrderDual.toDual 1)
        simpa [zD, wD, LatticePolytope.intCast_apply] using h1
  constructor
  · rw [preorderGauge_eq_norm_posPart_add_l1Norm, hnorm1, hmaj1, l1Norm_def, Fin.sum_univ_two]
    simp [LatticePolytope.intCast_apply]; norm_num
  · rw [preorderGauge_eq_norm_posPart_add_l1Norm, hnorm2, hmaj2, l1Norm_def]
    have hsum : (∑ i : (Fin 2)ᵒᵈ, |(wD - zD) i|) = |(wD - zD) (OrderDual.toDual 0)| +
        |(wD - zD) (OrderDual.toDual 1)| :=
      (OrderDual.toDual.sum_comp (fun i : (Fin 2)ᵒᵈ ↦ |(wD - zD) i|)).symm.trans
        (Fin.sum_univ_two _)
    rw [hsum]; simp [wD, zD, LatticePolytope.intCast_apply]; norm_num

/-- Explicit integer-scale benchmark on `Fin 2` vs `(Fin 2)ᵒᵈ` at $z = (-2, 3)$:
$\gamma_{\mathrm{Fin}\,2}(-2, 3) = 8$ whereas $\gamma_{(\mathrm{Fin}\,2)^{\mathrm{op}}}(-2, 3) = 5$.
-/
theorem preorderIntScale_fin_two_benchmark :
    preorderIntScale (Fin 2) ![-2, 3] = 8 ∧
      preorderIntScale (Fin 2)ᵒᵈ (fun i ↦ (![-2, 3] : Fin 2 → ℤ) (OrderDual.ofDual i)) = 5 := by
  rcases preorderGauge_fin_two_vs_dual_benchmark with ⟨h1, h2⟩
  rw [← coe_preorderIntScale] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Benchmark

end Papers.arxiv_2609_28507
