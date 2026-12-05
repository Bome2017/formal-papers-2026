module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hofscheier, Vadym Kurylenko,
   Benjamin Nill, "A very ample lattice polytope with a non-unimodal $h^*$-vector",
   arXiv:2608.21507, https://arxiv.org/abs/2608.21507. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21507.HStarPolyQ

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Non-Unimodal $h^*$-Vector for $Q \times Q$

This module formalizes Theorem 1.3, the remark on the family $Q_a \times Q_a$ for
$a \in \{332, \dots, 338\}$, Conjecture 1.1, and Question 1.4 from `arXiv:2608.21507`.

## Main declarations

- `Papers.arxiv_2608_21507.extremePoints_prodPolytope`,
  `Papers.arxiv_2608_21507.card_extremePoints_prodPolytope`: extreme points of a Cartesian
  product of polytopes.
- `Papers.arxiv_2608_21507.prodSegFibrationHStarCoeff`,
  `Papers.arxiv_2608_21507.coeff_hStarPoly_prod_segFibration`: exact alternating-binomial
  formula for the $h^*$-coefficients of $Q_a \times Q_a$ in dimension $58$.
- `Papers.arxiv_2608_21507.theorem_1_3`: $Q \times Q$ is a $58$-dimensional very ample,
  non-IDP lattice polytope with $3600$ vertices and non-unimodal $h^*$-vector
  ($h^*_{25} = 1631347108606059869973 > h^*_{26} = 1627940480253228812568 <
  h^*_{27} = 1628167830322084291128$).
- `Papers.arxiv_2608_21507.not_hasUnimodalHStar_prod_segFibration_Icc`: failure of
  $h^*$-unimodality for $Q_a \times Q_a$ across $a \in \{332, \dots, 338\}$.
- `Papers.arxiv_2608_21507.not_forall_isVeryAmple_hasUnimodalHStar`: negative answer to
  Ferroni–Higashitani Question 3.9 over $\mathbb{R}^n$.
- `Papers.arxiv_2608_21507.hasUnimodalHStar_polytopeQ`,
  `Papers.arxiv_2608_21507.not_forall_prodPolytope_isVeryAmple_hasUnimodalHStar`:
  unimodality of $h^*(Q)$ and negative answer to Balletti Question 5.1(b).
- `Papers.arxiv_2608_21507.VeryAmpleUpperHalfNonUnimodalQuestion`: formal statement of
  Question 1.4.

## Source correspondence

- `main.tex` lines 142–151: Conjecture 1.1
  (`LatticePolytope.IDPUnimodalityConjecture`) and negative answer to Ferroni–Higashitani
  Question 3.9 (`not_forall_isVeryAmple_hasUnimodalHStar`).
- `main.tex` lines 192–208: Theorem 1.3.
- `main.tex` line 210: Remark on $a \in \{332, \dots, 338\}$.
- `main.tex` lines 107 and 212: Negative answer to Balletti
  Question 5.1(b) (`not_forall_prodPolytope_isVeryAmple_hasUnimodalHStar`).
- `main.tex` lines 214–216: Question 1.4.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise Polynomial

namespace Papers.arxiv_2608_21507

open LatticePolytope

section ProductExtremePoints

/-- The extreme points of the Cartesian product `prodPolytope P Q` are precisely the Cartesian
product of the extreme points of `P` and `Q`. -/
theorem extremePoints_prodPolytope {ι κ : Type*} (P : Set (ι → ℝ)) (Q : Set (κ → ℝ)) :
    (prodPolytope P Q).extremePoints ℝ = prodPolytope (P.extremePoints ℝ) (Q.extremePoints ℝ) := by
  ext z
  simp only [mem_extremePoints_iff_left, mem_prodPolytope]
  refine ⟨fun ⟨⟨hzP, hzQ⟩, hzext⟩ ↦ ⟨⟨hzP, fun x₁ hx₁ y₁ hy₁ hseg ↦ ?_⟩,
      ⟨hzQ, fun x₂ hx₂ y₂ hy₂ hseg ↦ ?_⟩⟩,
    fun ⟨⟨hzP, hz₁⟩, ⟨hzQ, hz₂⟩⟩ ↦ ⟨⟨hzP, hzQ⟩, fun x hx y hy hseg ↦ ?_⟩⟩
  · rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    let x : ι ⊕ κ → ℝ := Sum.elim x₁ (z ∘ Sum.inr)
    let y : ι ⊕ κ → ℝ := Sum.elim y₁ (z ∘ Sum.inr)
    have hx : x ∈ prodPolytope P Q := ⟨hx₁, hzQ⟩
    have hy : y ∈ prodPolytope P Q := ⟨hy₁, hzQ⟩
    have hxy : z ∈ openSegment ℝ x y := by
      refine ⟨a, b, ha, hb, hab, funext fun t ↦ ?_⟩
      cases t with
      | inl i => simpa [x, y] using congrFun hcomb i
      | inr j =>
        calc a * z (Sum.inr j) + b * z (Sum.inr j)
            = (a + b) * z (Sum.inr j) := by ring
          _ = z (Sum.inr j) := by rw [hab, one_mul]
    exact funext fun i ↦ congrFun (hzext x hx y hy hxy) (Sum.inl i)
  · rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    let x : ι ⊕ κ → ℝ := Sum.elim (z ∘ Sum.inl) x₂
    let y : ι ⊕ κ → ℝ := Sum.elim (z ∘ Sum.inl) y₂
    have hx : x ∈ prodPolytope P Q := ⟨hzP, hx₂⟩
    have hy : y ∈ prodPolytope P Q := ⟨hzP, hy₂⟩
    have hxy : z ∈ openSegment ℝ x y := by
      refine ⟨a, b, ha, hb, hab, funext fun t ↦ ?_⟩
      cases t with
      | inl i =>
        calc a * z (Sum.inl i) + b * z (Sum.inl i)
            = (a + b) * z (Sum.inl i) := by ring
          _ = z (Sum.inl i) := by rw [hab, one_mul]
      | inr j => simpa [x, y] using congrFun hcomb j
    exact funext fun j ↦ congrFun (hzext x hx y hy hxy) (Sum.inr j)
  · rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hseg₁ : z ∘ Sum.inl ∈ openSegment ℝ (x ∘ Sum.inl) (y ∘ Sum.inl) :=
      ⟨a, b, ha, hb, hab, funext fun i ↦ congrFun hcomb (Sum.inl i)⟩
    have hseg₂ : z ∘ Sum.inr ∈ openSegment ℝ (x ∘ Sum.inr) (y ∘ Sum.inr) :=
      ⟨a, b, ha, hb, hab, funext fun j ↦ congrFun hcomb (Sum.inr j)⟩
    have hx₁ := hz₁ (x ∘ Sum.inl) hx.1 (y ∘ Sum.inl) hy.1 hseg₁
    have hx₂ := hz₂ (x ∘ Sum.inr) hx.2 (y ∘ Sum.inr) hy.2 hseg₂
    funext t
    cases t with
    | inl i => exact congrFun hx₁ i
    | inr j => exact congrFun hx₂ j

/-- Cardinality of the extreme points of `prodPolytope P Q`. -/
theorem card_extremePoints_prodPolytope {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)} :
    Set.ncard ((prodPolytope P Q).extremePoints ℝ) =
      Set.ncard (P.extremePoints ℝ) * Set.ncard (Q.extremePoints ℝ) := by
  let e : (prodPolytope (P.extremePoints ℝ) (Q.extremePoints ℝ)) ≃
      (P.extremePoints ℝ) × (Q.extremePoints ℝ) :=
    { toFun := fun z ↦ (⟨z.1 ∘ Sum.inl, z.2.1⟩, ⟨z.1 ∘ Sum.inr, z.2.2⟩)
      invFun := fun p ↦ ⟨Sum.elim p.1.1 p.2.1, p.1.2, p.2.2⟩
      left_inv := fun z ↦ by ext t; cases t <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> rfl }
  rw [extremePoints_prodPolytope, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]

end ProductExtremePoints

section ProductHStar

/-- `prodPolytope (segFibration a) (segFibration a)` has a rational Ehrhart series. -/
theorem hasEhrhartRationalSeries_prod_segFibration (a : ℕ) :
    HasEhrhartRationalSeries (prodPolytope (segFibration a) (segFibration a)) :=
  (hasEhrhartRationalSeries_segFibration a).prodPolytope
    (segFibration_nonempty a) (segFibration_nonempty a)
    (isLatticePolytope_segFibration a).isBounded
    (isLatticePolytope_segFibration a).isBounded
    (hasEhrhartRationalSeries_segFibration a)

/-- Affine dimension of $Q_a \times Q_a$ is $29 + 29 = 58$. -/
theorem affineDim_prod_segFibration (a : ℕ) :
    affineDim (prodPolytope (segFibration a) (segFibration a)) = 58 := by
  rw [affineDim_prodPolytope (segFibration_nonempty a) (segFibration_nonempty a),
    affineDim_segFibration a]

/-- Ehrhart count of $Q_a \times Q_a$ at dilation $k$:
$\mathrm{ehr}_{Q_a \times Q_a}(k) = \mathrm{ehr}_{Q_a}(k)^2$. -/
theorem ehrCount_prod_segFibration (a k : ℕ) :
    ehrCount (prodPolytope (segFibration a) (segFibration a)) k =
      (((k + 1) * ((k + 29).choose 29 - (k + 14).choose 29) +
        a * (k + 14).choose 29)) ^ 2 := by
  rw [ehrCount_prodPolytope (isLatticePolytope_segFibration a).isBounded
    (isLatticePolytope_segFibration a).isBounded k, ehrCount_segFibration a k, sq]

/-- Computable alternating-binomial formula for the $r$-th $h^*$-coefficient of
$Q_a \times Q_a$ in dimension $58$:
$h^*_r(Q_a \times Q_a) = \sum_{m=0}^r (-1)^{r-m} \binom{59}{r-m} \mathrm{ehr}_{Q_a}(m)^2$. -/
def prodSegFibrationHStarCoeff (a r : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (r + 1),
    (-1 : ℤ) ^ (r - m) * ((59 : ℕ).choose (r - m) : ℤ) *
      (((m + 1) * ((m + 29).choose 29 - (m + 14).choose 29) +
        a * (m + 14).choose 29 : ℕ) : ℤ) ^ 2

/-- Definitional characterization of `prodSegFibrationHStarCoeff`. -/
theorem prodSegFibrationHStarCoeff_def (a r : ℕ) :
    prodSegFibrationHStarCoeff a r =
      ∑ m ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - m) * ((59 : ℕ).choose (r - m) : ℤ) *
          (((m + 1) * ((m + 29).choose 29 - (m + 14).choose 29) +
            a * (m + 14).choose 29 : ℕ) : ℤ) ^ 2 := by rfl

/-- Exact formula for the $r$-th coefficient of $h^*(Q_a \times Q_a; t)$. -/
theorem coeff_hStarPoly_prod_segFibration (a r : ℕ) :
    (hStarPoly (prodPolytope (segFibration a) (segFibration a))).coeff r =
      (prodSegFibrationHStarCoeff a r : ℝ) := by
  rw [coeff_hStarPoly_int_eq_sum_choose (hasEhrhartRationalSeries_prod_segFibration a) r,
    affineDim_prod_segFibration a, prodSegFibrationHStarCoeff_def]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ehrCount_prod_segFibration a m]
  push_cast
  ring

private lemma not_isUnimodalFin_of_valley {n : ℕ} {v : Fin n → ℝ} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    (hleft : v ⟨i, by omega⟩ < v ⟨i - 1, by omega⟩)
    (hright : v ⟨i, by omega⟩ < v ⟨i + 1, by omega⟩) :
    ¬ IsUnimodalFin v := by
  intro hunim
  rcases isUnimodalFin_iff.mp hunim with ⟨k, hk⟩
  by_cases hik : i ≤ k.1
  · have hmono := hk.mono_left (i := ⟨i - 1, by omega⟩) (j := ⟨i, by omega⟩)
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr hik)
    linarith
  · have hanti := hk.anti_right (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩)
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
    linarith

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

private lemma fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    simp only [fastChoose, ih]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def fastProdHStarCoeff (a r : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (r + 1),
    (-1 : ℤ) ^ (r - m) * (fastChoose 59 (r - m) : ℤ) *
      (((m + 1) * (fastChoose (m + 29) 29 - fastChoose (m + 14) 29) +
        a * fastChoose (m + 14) 29 : ℕ) : ℤ) ^ 2

private lemma fastProdHStarCoeff_eq (a r : ℕ) :
    fastProdHStarCoeff a r = prodSegFibrationHStarCoeff a r := by
  simp only [fastProdHStarCoeff, prodSegFibrationHStarCoeff_def, fastChoose_eq_choose]

private lemma prodSegFibrationHStarCoeff_332_25 :
    prodSegFibrationHStarCoeff 332 25 = 1631347108606059869973 := by
  rw [← fastProdHStarCoeff_eq]
  decide

private lemma prodSegFibrationHStarCoeff_332_26 :
    prodSegFibrationHStarCoeff 332 26 = 1627940480253228812568 := by
  rw [← fastProdHStarCoeff_eq]
  decide

private lemma prodSegFibrationHStarCoeff_332_27 :
    prodSegFibrationHStarCoeff 332 27 = 1628167830322084291128 := by
  rw [← fastProdHStarCoeff_eq]
  decide

/-- Exact value of $h^*_{25}(Q \times Q) = 1631347108606059869973$. -/
theorem hStar_prod_polytopeQ_coeff_25 :
    (hStarPoly (prodPolytope polytopeQ polytopeQ)).coeff 25 =
      1631347108606059869973 := by
  rw [polytopeQ_def, coeff_hStarPoly_prod_segFibration, prodSegFibrationHStarCoeff_332_25]
  norm_num

/-- Exact value of $h^*_{26}(Q \times Q) = 1627940480253228812568$. -/
theorem hStar_prod_polytopeQ_coeff_26 :
    (hStarPoly (prodPolytope polytopeQ polytopeQ)).coeff 26 =
      1627940480253228812568 := by
  rw [polytopeQ_def, coeff_hStarPoly_prod_segFibration, prodSegFibrationHStarCoeff_332_26]
  norm_num

/-- Exact value of $h^*_{27}(Q \times Q) = 1628167830322084291128$. -/
theorem hStar_prod_polytopeQ_coeff_27 :
    (hStarPoly (prodPolytope polytopeQ polytopeQ)).coeff 27 =
      1628167830322084291128 := by
  rw [polytopeQ_def, coeff_hStarPoly_prod_segFibration, prodSegFibrationHStarCoeff_332_27]
  norm_num

/-- $Q \times Q$ does not have a unimodal $h^*$-vector ($h^*_{25} > h^*_{26} < h^*_{27}$). -/
theorem not_hasUnimodalHStar_prod_polytopeQ :
    ¬ HasUnimodalHStar (prodPolytope polytopeQ polytopeQ) := by
  rw [hasUnimodalHStar_iff]
  have hdim : affineDim (prodPolytope polytopeQ polytopeQ) = 58 := by
    rw [polytopeQ_def]; exact affineDim_prod_segFibration 332
  refine not_isUnimodalFin_of_valley (i := 26) (by omega) (by rw [hdim]; omega) ?_ ?_
  · simp only [hStarVec_apply]
    rw [hStar_prod_polytopeQ_coeff_25, hStar_prod_polytopeQ_coeff_26]
    norm_num
  · simp only [hStarVec_apply]
    rw [hStar_prod_polytopeQ_coeff_26, hStar_prod_polytopeQ_coeff_27]
    norm_num

/-- **Theorem 1.3** (`arXiv:2608.21507`, lines 192–208):
$Q \times Q$ is a $58$-dimensional very ample, non-IDP lattice polytope with $3600$ vertices and
non-unimodal $h^*$-vector, with $h^*_{25} = 1631347108606059869973$,
$h^*_{26} = 1627940480253228812568$, and $h^*_{27} = 1628167830322084291128$. -/
theorem theorem_1_3 :
    IsLatticePolytope (prodPolytope polytopeQ polytopeQ) ∧
      affineDim (prodPolytope polytopeQ polytopeQ) = 58 ∧
      Set.ncard ((prodPolytope polytopeQ polytopeQ).extremePoints ℝ) = 3600 ∧
      IsVeryAmple (prodPolytope polytopeQ polytopeQ) ∧
      ¬ HasIDP (prodPolytope polytopeQ polytopeQ) ∧
      (∀ k : ℕ, ehrCount (prodPolytope polytopeQ polytopeQ) k = (ehrCount polytopeQ k) ^ 2) ∧
      (hStarPoly (prodPolytope polytopeQ polytopeQ)).coeff 25 = 1631347108606059869973 ∧
      (hStarPoly (prodPolytope polytopeQ polytopeQ)).coeff 26 = 1627940480253228812568 ∧
      (hStarPoly (prodPolytope polytopeQ polytopeQ)).coeff 27 = 1628167830322084291128 ∧
      ¬ HasUnimodalHStar (prodPolytope polytopeQ polytopeQ) := by
  have hQ : IsLatticePolytope polytopeQ ∧ affineDim polytopeQ = 29 ∧
      Set.ncard (polytopeQ.extremePoints ℝ) = 60 ∧ IsVeryAmple polytopeQ ∧
      ¬ HasIDP polytopeQ :=
    ⟨proposition_1_2.1, proposition_1_2.2.1, proposition_1_2.2.2.1,
      proposition_1_2.2.2.2.1, proposition_1_2.2.2.2.2.1⟩
  have hQlat0 : (latticeSet polytopeQ 1).Nonempty := by
    rw [polytopeQ_def]
    exact ⟨fibrationVert 332 0 false, mem_latticeSet_one_iff.mpr <| by
      rw [segFibration_def, fibrationVerts_def]
      exact intCast_mem_latticePolytope (Finset.mem_image.mpr
        ⟨((0 : Fin 30), false), Finset.mem_univ _, rfl⟩)⟩
  refine ⟨hQ.1.prodPolytope hQ.1, ?_, ?_, hQ.2.2.2.1.prodPolytope hQ.2.2.2.1,
    not_hasIDP_prodPolytope_left hQlat0 hQ.1 hQ.2.2.2.2, fun k ↦ ?_,
    hStar_prod_polytopeQ_coeff_25, hStar_prod_polytopeQ_coeff_26,
    hStar_prod_polytopeQ_coeff_27, not_hasUnimodalHStar_prod_polytopeQ⟩
  · rw [polytopeQ_def]; exact affineDim_prod_segFibration 332
  · rw [card_extremePoints_prodPolytope, hQ.2.2.1]
  · rw [ehrCount_prodPolytope hQ.1.isBounded hQ.1.isBounded k, sq]

private lemma prodSegFibrationHStarCoeff_dip_26 {a : ℕ}
    (h1 : fastProdHStarCoeff a 26 < fastProdHStarCoeff a 25)
    (h2 : fastProdHStarCoeff a 26 < fastProdHStarCoeff a 27) :
    ¬ HasUnimodalHStar (prodPolytope (segFibration a) (segFibration a)) := by
  rw [hasUnimodalHStar_iff]
  have hdim : affineDim (prodPolytope (segFibration a) (segFibration a)) = 58 :=
    affineDim_prod_segFibration a
  refine not_isUnimodalFin_of_valley (i := 26) (by omega) (by rw [hdim]; omega) ?_ ?_
  · simp only [hStarVec_apply, coeff_hStarPoly_prod_segFibration, ← fastProdHStarCoeff_eq]
    exact Int.cast_lt.mpr h1
  · simp only [hStarVec_apply, coeff_hStarPoly_prod_segFibration, ← fastProdHStarCoeff_eq]
    exact Int.cast_lt.mpr h2

/-- **Remark** (`arXiv:2608.21507`, line 210):
$h^*$-unimodality also fails for $Q_a \times Q_a$ when $a \in \{332, \dots, 338\}$. -/
theorem not_hasUnimodalHStar_prod_segFibration_Icc :
    ∀ a ∈ Finset.Icc 332 338,
      ¬ HasUnimodalHStar (prodPolytope (segFibration a) (segFibration a)) := by
  intro a ha
  fin_cases ha
  · exact prodSegFibrationHStarCoeff_dip_26 (by decide) (by decide)
  · exact prodSegFibrationHStarCoeff_dip_26 (by decide) (by decide)
  · exact prodSegFibrationHStarCoeff_dip_26 (by decide) (by decide)
  · exact prodSegFibrationHStarCoeff_dip_26 (by decide) (by decide)
  · exact prodSegFibrationHStarCoeff_dip_26 (by decide) (by decide)
  · exact prodSegFibrationHStarCoeff_dip_26 (by decide) (by decide)
  · exact prodSegFibrationHStarCoeff_dip_26 (by decide) (by decide)

end ProductHStar

section OpenQuestions

/-- **Corollary (Negative answer to Ferroni–Higashitani Question 3.9)**
(`arXiv:2608.21507`, lines 150–151): not every nonempty very ample lattice polytope
$P \subset \mathbb{R}^n$ has a unimodal $h^*$-vector. -/
theorem not_forall_isVeryAmple_hasUnimodalHStar :
    ¬ ∀ (n : ℕ) (P : Set (Fin n → ℝ)),
      P.Nonempty → IsVeryAmple P → HasUnimodalHStar P := by
  intro hall
  let e : Fin 31 ⊕ Fin 31 ≃ Fin 62 := finSumFinEquiv (m := 31) (n := 31)
  let P : Set (Fin 62 → ℝ) := reindexPolytope e (prodPolytope polytopeQ polytopeQ)
  have hQne : polytopeQ.Nonempty := by
    rw [polytopeQ_def]; exact segFibration_nonempty 332
  have hPne : P.Nonempty := reindexPolytope_nonempty e (prodPolytope_nonempty hQne hQne)
  have hPva : IsVeryAmple P := theorem_1_3.2.2.2.1.reindexPolytope e
  have hPunim : HasUnimodalHStar P := hall 62 P hPne hPva
  exact not_hasUnimodalHStar_prod_polytopeQ
    ((hasUnimodalHStar_reindexPolytope_iff e (prodPolytope polytopeQ polytopeQ)).mp hPunim)

/-- The polytope $Q$ itself has a unimodal $h^*$-vector
$(1, 30, \dots, 30, 346, 0, \dots, 0)$ (with mode at index $15$). -/
theorem hasUnimodalHStar_polytopeQ : HasUnimodalHStar polytopeQ := by
  have hdim : affineDim polytopeQ = 29 := proposition_1_2.2.1
  have hcoeff : ∀ r : ℕ, (hStarPoly polytopeQ).coeff r =
      if r = 0 then 1
      else if r ∈ Finset.Icc 1 14 then 30
      else if r = 15 then 346
      else 0 := fun r ↦ by
    rw [polytopeQ_def, hStarPoly_segFibration, coeff_expectedHStarPoly]
    norm_num
  have hle_left : ∀ a b : ℕ, a ≤ b → b ≤ 15 →
      (hStarPoly polytopeQ).coeff a ≤ (hStarPoly polytopeQ).coeff b := fun a b hab hb15 ↦ by
    rw [hcoeff a, hcoeff b]
    simp only [Finset.mem_Icc]
    split_ifs <;> norm_num <;> omega
  have hle_right : ∀ a b : ℕ, 15 ≤ a → a ≤ b →
      (hStarPoly polytopeQ).coeff b ≤ (hStarPoly polytopeQ).coeff a := fun a b ha15 hab ↦ by
    rw [hcoeff a, hcoeff b]
    simp only [Finset.mem_Icc]
    split_ifs <;> norm_num <;> omega
  rw [hasUnimodalHStar_iff, isUnimodalFin_iff]
  refine ⟨⟨15, by omega⟩, ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩⟩
  · simp only [hStarVec_apply]
    exact hle_left i.1 j.1 (Fin.mk_le_mk.mp hij) (Fin.mk_le_mk.mp hjk)
  · simp only [hStarVec_apply]
    exact hle_right i.1 j.1 (Fin.mk_le_mk.mp hki) (Fin.mk_le_mk.mp hij)

/-- **Corollary (Negative answer to Balletti Question 5.1(b))**
(`arXiv:2608.21507`, lines 107 and 212): the Cartesian product of two nonempty very ample
lattice polytopes (even with unimodal $h^*$-vectors) need not have a unimodal $h^*$-vector. -/
theorem not_forall_prodPolytope_isVeryAmple_hasUnimodalHStar :
    ¬ ∀ (n m : ℕ) (P : Set (Fin n → ℝ)) (Q : Set (Fin m → ℝ)),
      P.Nonempty → Q.Nonempty → IsVeryAmple P → IsVeryAmple Q →
      HasUnimodalHStar P → HasUnimodalHStar Q → HasUnimodalHStar (prodPolytope P Q) := by
  intro hall
  have hQne : polytopeQ.Nonempty := by
    rw [polytopeQ_def]; exact segFibration_nonempty 332
  exact not_hasUnimodalHStar_prod_polytopeQ
    (hall 31 31 polytopeQ polytopeQ hQne hQne proposition_1_2.2.2.2.1
      proposition_1_2.2.2.2.1 hasUnimodalHStar_polytopeQ hasUnimodalHStar_polytopeQ)

/-- **Question 1.4** (`arXiv:2608.21507`, lines 214–216):
Does there exist a $d$-dimensional very ample lattice polytope $P$ whose $h^*$-vector is
non-unimodal with a violation of unimodality at an index $i > d / 2$ (i.e., there exist
$0 \le j < i < k \le d$ with $d < 2 i$ and $h^*_i < h^*_j$, $h^*_i < h^*_k$)? -/
def VeryAmpleUpperHalfNonUnimodalQuestion : Prop :=
  ∃ (n : ℕ) (P : Set (Fin n → ℝ)),
    P.Nonempty ∧
    IsVeryAmple P ∧
    ¬ HasUnimodalHStar P ∧
    ∃ j i k : ℕ, j < i ∧ i < k ∧ k ≤ affineDim P ∧ affineDim P < 2 * i ∧
      (hStarPoly P).coeff i < (hStarPoly P).coeff j ∧
      (hStarPoly P).coeff i < (hStarPoly P).coeff k

/-- Definitional characterization of `VeryAmpleUpperHalfNonUnimodalQuestion`. -/
theorem veryAmpleUpperHalfNonUnimodalQuestion_def :
    VeryAmpleUpperHalfNonUnimodalQuestion =
      (∃ (n : ℕ) (P : Set (Fin n → ℝ)),
        P.Nonempty ∧
        IsVeryAmple P ∧
        ¬ HasUnimodalHStar P ∧
        ∃ j i k : ℕ, j < i ∧ i < k ∧ k ≤ affineDim P ∧ affineDim P < 2 * i ∧
          (hStarPoly P).coeff i < (hStarPoly P).coeff j ∧
          (hStarPoly P).coeff i < (hStarPoly P).coeff k) := by rfl

/-- Unfolding simp lemma for `VeryAmpleUpperHalfNonUnimodalQuestion`. -/
@[simp] lemma veryAmpleUpperHalfNonUnimodalQuestion_iff :
    VeryAmpleUpperHalfNonUnimodalQuestion ↔
      ∃ (n : ℕ) (P : Set (Fin n → ℝ)),
        P.Nonempty ∧
        IsVeryAmple P ∧
        ¬ HasUnimodalHStar P ∧
        ∃ j i k : ℕ, j < i ∧ i < k ∧ k ≤ affineDim P ∧ affineDim P < 2 * i ∧
          (hStarPoly P).coeff i < (hStarPoly P).coeff j ∧
          (hStarPoly P).coeff i < (hStarPoly P).coeff k := Iff.rfl

end OpenQuestions

end Papers.arxiv_2608_21507
