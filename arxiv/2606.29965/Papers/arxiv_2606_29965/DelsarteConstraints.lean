module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "A Delsarte Linear Programming
   Approach to the Erdős--Falconer Distance Problem over Finite Fields", arXiv:2606.29965,
   https://arxiv.org/abs/2606.29965v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29965.QuadraticGaussSums

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Delsarte Linear Programming Constraints on Quadratic-Form Association Schemes

This module formalizes the Delsarte linear programming inequalities on the dual level sets of a
nondegenerate quadratic form $Q$ over an odd-order finite field $F$, from Section 3 of
*A Delsarte Linear Programming Approach to the Erdős--Falconer Distance Problem over Finite
Fields* (`arXiv:2606.29965v1`), under standard Lean axioms.

Given a nondegenerate quadratic form $Q$ on $F^{2m}$ with symmetric matrix $A$, sign
$\varepsilon_Q = \eta(\det A)\eta(-1)^m \in \{\pm 1\}$, dual quadratic form
$Q^\perp(z) = \frac{1}{4} z^{\mathsf{T}} A^{-1} z$, and a subset $E \subseteq F^{2m}$ with inner
distribution $(a_0, (a_t)_{t \in T})$:
- Completing the square on $F^{2m}$ gives
  $\lambda Q^\perp(z) + w \cdot z = \lambda Q^\perp(z + 2 \lambda^{-1} A w) - \lambda^{-1} Q(w)$
  for every $\lambda \in F^\times$.
- Positivity of the Fourier mass $\sum_{Q^\perp(z) = s} |\widehat{E}(z)|^2 \ge 0$ on each nonzero
  dual level $s \in F^\times$ yields the MacWilliams / Delsarte eigenvalue constraint
  $$q^m + \varepsilon_Q \left(-1 - a_0 + \sum_{t \in T} K(st)\,a_t\right) \ge 0.$$
- When $\varepsilon_Q = -1$ (equivalently $\eta(\det A) = -\eta(-1)^m$), Fourier positivity on the
  zero dual level $Q^\perp(z) = 0$ yields $a_0 \le q^{m - 1} + |E|/q$.

## Main declarations

* `Papers.arxiv_2606_29965.dualQuadraticForm_complete_square`: completing-the-square identity
  relating $Q^\perp$ and $x^{\mathsf{T}} A x$.
* `Papers.arxiv_2606_29965.sum_nonzeroDistances_mul_innerDistVal_eq_sum_univ`: support reduction
  from `Fˣ` to `nonzeroDistances Q E` for linear functionals of `innerDistVal`.
* `Papers.arxiv_2606_29965.delsarte_dual_level_constraint`,
  `Papers.arxiv_2606_29965.delsarte_dual_level_constraint_transform`: nonzero dual-level
  Delsarte linear programming constraint in both `nonzeroDistances` and `kloostermanTransform`
  forms.
* `Papers.arxiv_2606_29965.formSign_toQuadraticForm'_eq_neg_one_iff`: equivalence between
  $\varepsilon_Q = -1$ and $\eta(\det A) = -\eta(-1)^m$.
* `Papers.arxiv_2606_29965.innerDistZero_le_pow_sub_one_of_formSign_eq_neg_one`,
  `Papers.arxiv_2606_29965.innerDistZero_le_of_formSign_eq_neg_one`: zero dual-level upper bound
  $a_0 \le q^{m - 1} + |E|/q$ when $\varepsilon_Q = -1$ (in both `ℕ`-power and `ℤ`-power forms).

## Source correspondence

* `main.tex` (`arXiv:2606.29965v1`):
  - Completing the square (`main.tex:731-738`): `dualQuadraticForm_complete_square`.
  - Proposition 3.1 (`\label{prop-lp-constraints}`, `main.tex:691-780`):
    `delsarte_dual_level_constraint`, `delsarte_dual_level_constraint_transform`.
  - Lemma 3.2 (`\label{lem-9}`, `main.tex:786-842`):
    `formSign_toQuadraticForm'_eq_neg_one_iff`,
    `innerDistZero_le_pow_sub_one_of_formSign_eq_neg_one`,
    `innerDistZero_le_of_formSign_eq_neg_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29965

open scoped Matrix

/-! ### 1. Completing the square and inner-distribution pair decomposition -/

section AlgebraicIdentities

private lemma dotProduct_mulVec_of_isSymm {F : Type*} [CommRing F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : M.IsSymm) (x y : Fin n → F) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : M j i = M i j := congrArg (fun N : Matrix (Fin n) (Fin n) F ↦ N i j) hM.eq
  rw [hji]
  ring

/-- Completing-the-square identity for the dual quadratic form
$Q^\perp(z) = \frac{1}{4} z^{\mathsf{T}} A^{-1} z$ of an invertible symmetric matrix $A$:
for every $r \in F^\times$ and $w, z \in F^n$,
$r Q^\perp(z) + w \cdot z = r Q^\perp(z + 2 r^{-1} A w) - r^{-1} w^{\mathsf{T}} A w$. -/
theorem dualQuadraticForm_complete_square {F : Type*} [Field F] {n : ℕ}
    (h2 : (2 : F) ≠ 0) {A : Matrix (Fin n) (Fin n) F} (hSym : A.IsSymm)
    (hDet : IsUnit A.det) (r : Fˣ) (w z : Fin n → F) :
    (r : F) * dualQuadraticForm A z + w ⬝ᵥ z =
      (r : F) * dualQuadraticForm A (z + ((2 : F) * (r : F)⁻¹) • (A *ᵥ w)) -
        (r : F)⁻¹ * A.toQuadraticForm' w := by
  have h4 : (4 : F) ≠ 0 := by
    have h22 : (4 : F) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2 h2
  have hr : (r : F) ≠ 0 := r.ne_zero
  have hInvSymm : (A⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSym.eq]
  set c : F := (2 : F) * (r : F)⁻¹
  set v : Fin n → F := c • (A *ᵥ w)
  have hAinv_v : A⁻¹ *ᵥ v = c • w := by
    simp only [v, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hDet, Matrix.one_mulVec]
  have hzv : z ⬝ᵥ (A⁻¹ *ᵥ v) = c * (w ⬝ᵥ z) := by
    rw [hAinv_v, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hvz : v ⬝ᵥ (A⁻¹ *ᵥ z) = c * (w ⬝ᵥ z) := by
    rw [dotProduct_mulVec_of_isSymm hInvSymm, hzv]
  have hvv : v ⬝ᵥ (A⁻¹ *ᵥ v) = c * c * (w ⬝ᵥ (A *ᵥ w)) := by
    rw [hAinv_v]
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (A *ᵥ w) w]
    ring
  rw [dualQuadraticForm_apply, dualQuadraticForm_apply,
    Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  rw [hzv, hvz, hvv]
  simp only [c]
  field_simp [h4, hr]
  ring

/-- Because `innerDistVal Q E t` vanishes outside `nonzeroDistances Q E`, any weighted sum
$\sum_{t \in T} f(t)\,a_t$ equals the full unit sum $\sum_{t \in F^\times} f(t)\,a_t$. -/
theorem sum_nonzeroDistances_mul_innerDistVal_eq_sum_univ {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype Fˣ] (Q : QuadraticForm F V) (E : Set V)
    (f : Fˣ → ℝ) :
    ∑ t ∈ nonzeroDistances Q E, f t * innerDistVal Q E t =
      ∑ t : Fˣ, f t * innerDistVal Q E t := by
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
  have hnot : ¬ 0 < innerDistVal Q E t := by
    simpa [mem_nonzeroDistances_iff] using ht
  have hzero : innerDistVal Q E t = 0 :=
    le_antisymm (le_of_not_gt hnot) (innerDistVal_nonneg Q E t)
  rw [hzero, mul_zero]

/-- Decomposes a double sum $\sum_{x, y \in E} g(Q(x - y))$ on a nonempty subset $E \subseteq V$
into diagonal, punctured zero-distance, and nonzero-distance fibers weighted by the inner
distribution $(a_0, (a_t)_{t \in T})$. -/
private theorem sum_pairs_eq_innerDist {F V : Type*} [Field F] [Fintype Fˣ]
    [AddCommGroup V] [Module F V] (Q : QuadraticForm F V)
    {E : Set V} (hE : E.Nonempty) [Fintype E] (g : F → ℝ) :
    (∑ x ∈ E.toFinset, ∑ y ∈ E.toFinset, g (Q (x - y))) =
      (E.ncard : ℝ) * (g 0 * (1 + innerDistZero Q E) +
        ∑ t ∈ nonzeroDistances Q E, g (t : F) * innerDistVal Q E t) := by
  classical
  have hEpos : (0 : ℝ) < (E.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite E)).mpr hE)
  have hEcard_nat : E.toFinset.card = E.ncard := by
    have hEfin_eq : (Set.toFinite E).toFinset = E.toFinset := by
      ext x
      simp
    rw [← hEfin_eq, ← Set.ncard_eq_toFinset_card E (Set.toFinite E)]
  let Sall : Finset (V × V) := E.toFinset ×ˢ E.toFinset
  let Sdiag : Finset (V × V) := Sall.filter fun p ↦ p.1 = p.2
  let S0 : Finset (V × V) := Sall.filter fun p ↦ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = 0
  let St (t : Fˣ) : Finset (V × V) := Sall.filter fun p ↦ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = (t : F)
  have hpart : Sall = Sdiag ∪ (S0 ∪ Finset.univ.biUnion St) := by
    ext ⟨x, y⟩
    simp only [Sall, Sdiag, S0, St, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hy⟩
      by_cases hxy : x = y
      · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
      · by_cases hq : Q (x - y) = 0
        · exact Or.inr (Or.inl ⟨⟨hx, hy⟩, hxy, hq⟩)
        · exact Or.inr (Or.inr ⟨Units.mk0 (Q (x - y)) hq, ⟨hx, hy⟩, hxy, rfl⟩)
    · rintro (⟨hxy, _⟩ | ⟨hxy, _, _⟩ | ⟨_, hxy, _, _⟩) <;> exact hxy
  have hdisj1 : Disjoint Sdiag (S0 ∪ Finset.univ.biUnion St) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Sdiag, Finset.mem_filter] at h1
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, S0, St] at h2
    rcases h2 with ⟨_, hne, _⟩ | ⟨_, _, hne, _⟩ <;> exact hne h1.2
  have hdisj2 : Disjoint S0 (Finset.univ.biUnion St) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [S0, Finset.mem_filter] at h1
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, St] at h2
    rcases h2 with ⟨t, _, _, ht⟩
    exact t.ne_zero (ht.symm.trans h1.2.2)
  have hdisj3 : ((Finset.univ : Finset Fˣ) : Set Fˣ).PairwiseDisjoint St := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [St, Finset.mem_filter] at h1 h2
    exact hne (Units.ext (h1.2.2.symm.trans h2.2.2))
  have hSdiag_card : (Sdiag.card : ℝ) = (E.ncard : ℝ) := by
    let diagEmb : V ↪ V × V := ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    have hbij : Sdiag = E.toFinset.map diagEmb := by
      ext ⟨x, y⟩
      simp only [Sdiag, Sall, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
        Set.mem_toFinset, diagEmb]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨z, hz, hzx⟩
        rcases Prod.ext_iff.mp hzx with ⟨rfl, rfl⟩
        exact ⟨⟨hz, hz⟩, rfl⟩
    rw [hbij, Finset.card_map, hEcard_nat]
  have hS0_card : (S0.card : ℝ) = (E.ncard : ℝ) * innerDistZero Q E := by
    have hncard : ({p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = 0} :
        Set (V × V)).ncard = S0.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext ⟨x, y⟩
      simp [S0, Sall, and_assoc]
    rw [innerDistZero_def, hncard, mul_div_cancel₀ _ hEpos.ne']
  have hSt_card (t : Fˣ) : ((St t).card : ℝ) = (E.ncard : ℝ) * innerDistVal Q E t := by
    have hncard : ({p : V × V | p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 ∧ Q (p.1 - p.2) = (t : F)} :
        Set (V × V)).ncard = (St t).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext ⟨x, y⟩
      simp [St, Sall, and_assoc]
    rw [innerDistVal_def, hncard, mul_div_cancel₀ _ hEpos.ne']
  have hsum_diag : (∑ p ∈ Sdiag, g (Q (p.1 - p.2))) = (E.ncard : ℝ) * g 0 := by
    calc
      (∑ p ∈ Sdiag, g (Q (p.1 - p.2))) = ∑ _p ∈ Sdiag, g 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2, sub_self, map_zero]
      _ = (Sdiag.card : ℝ) * g 0 := by simp
      _ = (E.ncard : ℝ) * g 0 := by rw [hSdiag_card]
  have hsum_S0 : (∑ p ∈ S0, g (Q (p.1 - p.2))) = (E.ncard : ℝ) * innerDistZero Q E * g 0 := by
    calc
      (∑ p ∈ S0, g (Q (p.1 - p.2))) = ∑ _p ∈ S0, g 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2.2]
      _ = (S0.card : ℝ) * g 0 := by simp
      _ = (E.ncard : ℝ) * innerDistZero Q E * g 0 := by rw [hS0_card]
  have hsum_St (t : Fˣ) :
      (∑ p ∈ St t, g (Q (p.1 - p.2))) = (E.ncard : ℝ) * (g (t : F) * innerDistVal Q E t) := by
    calc
      (∑ p ∈ St t, g (Q (p.1 - p.2))) = ∑ _p ∈ St t, g (t : F) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2.2]
      _ = ((St t).card : ℝ) * g (t : F) := by simp
      _ = (E.ncard : ℝ) * (g (t : F) * innerDistVal Q E t) := by rw [hSt_card t]; ring
  calc
    (∑ x ∈ E.toFinset, ∑ y ∈ E.toFinset, g (Q (x - y)))
        = ∑ p ∈ Sall, g (Q (p.1 - p.2)) := (Finset.sum_product' _ _ _).symm
    _ = (∑ p ∈ Sdiag, g (Q (p.1 - p.2))) +
          ((∑ p ∈ S0, g (Q (p.1 - p.2))) +
            ∑ t : Fˣ, ∑ p ∈ St t, g (Q (p.1 - p.2))) := by
        rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_biUnion hdisj3]
    _ = (E.ncard : ℝ) * g 0 +
          ((E.ncard : ℝ) * innerDistZero Q E * g 0 +
            ∑ t : Fˣ, (E.ncard : ℝ) * (g (t : F) * innerDistVal Q E t)) := by
        rw [hsum_diag, hsum_S0]
        simp_rw [hsum_St]
    _ = (E.ncard : ℝ) * (g 0 * (1 + innerDistZero Q E) +
          ∑ t : Fˣ, g (t : F) * innerDistVal Q E t) := by
        rw [← Finset.mul_sum]
        ring
    _ = (E.ncard : ℝ) * (g 0 * (1 + innerDistZero Q E) +
          ∑ t ∈ nonzeroDistances Q E, g (t : F) * innerDistVal Q E t) := by
        rw [sum_nonzeroDistances_mul_innerDistVal_eq_sum_univ Q E (fun t ↦ g (t : F))]

end AlgebraicIdentities

/-! ### 2. Unified dual-level Fourier positivity -/

section DualLevelFourier

private lemma addChar_map_sum_finset {F M ι : Type*} [AddCommMonoid F] [CommMonoid M]
    (χ : AddChar F M) (s : Finset ι) (f : ι → F) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
      simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma star_addChar_apply_neg {F : Type*} [Field F] [Finite F]
    (χ : AddChar F ℂ) (a : F) : star (χ a) = χ (-a) := by
  rw [RCLike.star_def, ← Complex.inv_eq_conj (χ.norm_apply a), ← χ.map_neg_eq_inv]

private lemma sum_addChar_dotProduct_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {χ : AddChar F ℂ} (hχ : χ ≠ 1) (w : Fin n → F) :
    (∑ z : Fin n → F, χ (w ⬝ᵥ z)) = if w = 0 then (Fintype.card F : ℂ) ^ n else 0 := by
  have hprim : χ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hχ
  have hprod :
      (∑ z : Fin n → F, χ (w ⬝ᵥ z)) = ∏ i : Fin n, ∑ a : F, χ (a * w i) := by
    calc
      (∑ z : Fin n → F, χ (w ⬝ᵥ z))
          = ∑ z : Fin n → F, ∏ i : Fin n, χ (z i * w i) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [dotProduct, ← addChar_map_sum_finset]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm (w i) (z i)
      _ = ∏ i : Fin n, ∑ a : F, χ (a * w i) :=
          (Fintype.prod_sum fun (i : Fin n) (a : F) ↦ χ (a * w i)).symm
  rw [hprod]
  split_ifs with hw
  · subst hw
    simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, w i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [AddChar.sum_mulShift (w i₀) hprim, hi₀]

/-- Master Fourier-positivity inequality on an arbitrary dual level set $Q^\perp(z) = u$:
for every nondegenerate quadratic form $Q$ on $F^{2m}$, nontrivial additive character $\chi$,
subset $E \subseteq F^{2m}$, and dual level $u \in F$,
$0 \le |E|\, q^{2m} + \varepsilon_Q\, q^m \mathrm{Re}\sum_{x, y \in E} \sum_{r \in F^\times}
\chi(-r u - r^{-1} Q(x - y))$. -/
private theorem dual_level_fourier_nonneg {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hQ : Q.Nondegenerate) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (E : Set (Fin (2 * m) → F)) (u : F) :
    0 ≤ (E.ncard : ℝ) * (Fintype.card F : ℝ) ^ (2 * m) +
      formSign Q * (Fintype.card F : ℝ) ^ m *
        (∑ x ∈ (Set.toFinite E).toFinset, ∑ y ∈ (Set.toFinite E).toFinset,
          (∑ r : Fˣ, χ (-(r : F) * u - (r : F)⁻¹ * Q (x - y))).re) := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  have hprim : χ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hχ
  let A : Matrix (Fin (2 * m)) (Fin (2 * m)) F := Q.toMatrix'
  have hSym : A.IsSymm := QuadraticForm.isSymm_toMatrix' Q
  have hDet : IsUnit A.det := isUnit_det_toMatrix'_of_nondegenerate hQ
  have hAQ : A.toQuadraticForm' = Q := toQuadraticForm'_toMatrix' Q
  have hDualNondegen : (dualQuadraticForm A).Nondegenerate :=
    dualQuadraticForm_nondegenerate hodd hSym hDet
  have hDualSign : formSign (dualQuadraticForm A) = formSign Q := by
    rw [formSign_dualQuadraticForm hodd hSym hDet, hAQ]
  let Efin : Finset (Fin (2 * m) → F) := (Set.toFinite E).toFinset
  have hEfin_card : Efin.card = E.ncard :=
    (Set.ncard_eq_toFinset_card E (Set.toFinite E)).symm
  let f : (Fin (2 * m) → F) → ℂ := fun z ↦ ∑ x ∈ Efin, χ (x ⬝ᵥ z)
  have hf_norm (z : Fin (2 * m) → F) :
      0 ≤ (f z * star (f z)).re := by
    simp only [Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hf_expand (z : Fin (2 * m) → F) :
      f z * star (f z) = ∑ x ∈ Efin, ∑ y ∈ Efin, χ ((x - y) ⬝ᵥ z) := by
    simp only [f, star_sum, star_addChar_apply_neg]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg]
  let levelSet : Finset (Fin (2 * m) → F) :=
    Finset.univ.filter fun z ↦ dualQuadraticForm A z = u
  have hmass_nonneg :
      0 ≤ ((Fintype.card F : ℂ) * ∑ z ∈ levelSet, f z * star (f z)).re := by
    have hre : ((Fintype.card F : ℂ) * ∑ z ∈ levelSet, f z * star (f z)).re =
        (Fintype.card F : ℝ) * ∑ z ∈ levelSet, (f z * star (f z)).re := by
      have hcast : ((Fintype.card F : ℝ) : ℂ) = (Fintype.card F : ℂ) := by norm_cast
      rw [← hcast, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hre]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun z _ ↦ hf_norm z)
  have horth (z : Fin (2 * m) → F) :
      (∑ r : F, χ (r * (dualQuadraticForm A z - u))) =
        if dualQuadraticForm A z = u then (Fintype.card F : ℂ) else 0 := by
    rw [AddChar.sum_mulShift (dualQuadraticForm A z - u) hprim, sub_eq_zero]
    split_ifs <;> simp
  have hdetect :
      (Fintype.card F : ℂ) * (∑ z ∈ levelSet, f z * star (f z)) =
        ∑ r : F, ∑ x ∈ Efin, ∑ y ∈ Efin,
          χ (-(r * u)) * ∑ z : Fin (2 * m) → F, χ (r * dualQuadraticForm A z + (x - y) ⬝ᵥ z) := by
    calc
      (Fintype.card F : ℂ) * (∑ z ∈ levelSet, f z * star (f z))
          = ∑ z : Fin (2 * m) → F,
              (if dualQuadraticForm A z = u then (Fintype.card F : ℂ) else 0) *
                (f z * star (f z)) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ z : Fin (2 * m) → F,
            (∑ r : F, χ (r * (dualQuadraticForm A z - u))) *
              (∑ x ∈ Efin, ∑ y ∈ Efin, χ ((x - y) ⬝ᵥ z)) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [horth z, hf_expand z]
      _ = ∑ r : F, ∑ x ∈ Efin, ∑ y ∈ Efin,
            χ (-(r * u)) *
              ∑ z : Fin (2 * m) → F, χ (r * dualQuadraticForm A z + (x - y) ⬝ᵥ z) := by
            calc
              (∑ z : Fin (2 * m) → F,
                  (∑ r : F, χ (r * (dualQuadraticForm A z - u))) *
                    (∑ x ∈ Efin, ∑ y ∈ Efin, χ ((x - y) ⬝ᵥ z)))
                  = ∑ z : Fin (2 * m) → F, ∑ r : F, ∑ x ∈ Efin, ∑ y ∈ Efin,
                      χ (-(r * u)) * χ (r * dualQuadraticForm A z + (x - y) ⬝ᵥ z) := by
                    refine Finset.sum_congr rfl fun z _ ↦ ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun r _ ↦ ?_
                    simp only [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
                    congr 1
                    ring
              _ = ∑ r : F, ∑ z : Fin (2 * m) → F, ∑ x ∈ Efin, ∑ y ∈ Efin,
                    χ (-(r * u)) * χ (r * dualQuadraticForm A z + (x - y) ⬝ᵥ z) :=
                  Finset.sum_comm
              _ = ∑ r : F, ∑ x ∈ Efin, ∑ y ∈ Efin,
                    χ (-(r * u)) *
                      ∑ z : Fin (2 * m) → F, χ (r * dualQuadraticForm A z + (x - y) ⬝ᵥ z) := by
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ ↦ ?_
                  rw [Finset.mul_sum]
  have hr0 :
      (∑ x ∈ Efin, ∑ y ∈ Efin,
          χ (-((0 : F) * u)) *
            ∑ z : Fin (2 * m) → F, χ ((0 : F) * dualQuadraticForm A z + (x - y) ⬝ᵥ z)) =
        (E.ncard : ℂ) * (Fintype.card F : ℂ) ^ (2 * m) := by
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, zero_add,
      sum_addChar_dotProduct_eq hχ, sub_eq_zero]
    have hinner (x : Fin (2 * m) → F) (hx : x ∈ Efin) :
        (∑ y ∈ Efin, if x = y then (Fintype.card F : ℂ) ^ (2 * m) else 0) =
          (Fintype.card F : ℂ) ^ (2 * m) := by
      rw [Finset.sum_ite_eq Efin x (fun _ ↦ (Fintype.card F : ℂ) ^ (2 * m)),
        ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot]
    calc
      (∑ x ∈ Efin, ∑ y ∈ Efin, if x = y then (Fintype.card F : ℂ) ^ (2 * m) else 0)
          = ∑ x ∈ Efin, (Fintype.card F : ℂ) ^ (2 * m) :=
            Finset.sum_congr rfl fun x hx ↦ hinner x hx
      _ = (Efin.card : ℂ) * (Fintype.card F : ℂ) ^ (2 * m) := by simp
      _ = (E.ncard : ℂ) * (Fintype.card F : ℂ) ^ (2 * m) := by rw [hEfin_card]
  have hrunit (r : Fˣ) (x y : Fin (2 * m) → F) :
      χ (-((r : F) * u)) *
          (∑ z : Fin (2 * m) → F, χ ((r : F) * dualQuadraticForm A z + (x - y) ⬝ᵥ z)) =
        ((formSign Q : ℂ) * (Fintype.card F : ℂ) ^ m) *
          χ (-(r : F) * u - (r : F)⁻¹ * Q (x - y)) := by
    let v : Fin (2 * m) → F := ((2 : F) * (r : F)⁻¹) • (A *ᵥ (x - y))
    have hcs (z : Fin (2 * m) → F) :
        χ ((r : F) * dualQuadraticForm A z + (x - y) ⬝ᵥ z) =
          χ (-((r : F)⁻¹ * Q (x - y))) * χ ((r : F) * dualQuadraticForm A (z + v)) := by
      rw [dualQuadraticForm_complete_square h2 hSym hDet r (x - y) z, hAQ, sub_eq_add_neg,
        add_comm, AddChar.map_add_eq_mul]
    have hshift_z :
        (∑ z : Fin (2 * m) → F, χ ((r : F) * dualQuadraticForm A (z + v))) =
          (formSign Q : ℂ) * (Fintype.card F : ℂ) ^ m := by
      have heq :
          (∑ z : Fin (2 * m) → F, χ ((r : F) * dualQuadraticForm A (z + v))) =
            ∑ z : Fin (2 * m) → F, χ ((r : F) * dualQuadraticForm A z) :=
        Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ ↦ rfl
      rw [heq, sum_addChar_quadraticForm hodd hDualNondegen hχ r, hDualSign]
    calc
      χ (-((r : F) * u)) *
          (∑ z : Fin (2 * m) → F, χ ((r : F) * dualQuadraticForm A z + (x - y) ⬝ᵥ z))
          = χ (-((r : F) * u)) *
              (χ (-((r : F)⁻¹ * Q (x - y))) *
                ∑ z : Fin (2 * m) → F, χ ((r : F) * dualQuadraticForm A (z + v))) := by
            simp_rw [hcs, ← Finset.mul_sum]
      _ = ((formSign Q : ℂ) * (Fintype.card F : ℂ) ^ m) *
            (χ (-((r : F) * u)) * χ (-((r : F)⁻¹ * Q (x - y)))) := by
            rw [hshift_z]
            ring
      _ = ((formSign Q : ℂ) * (Fintype.card F : ℂ) ^ m) *
            χ (-(r : F) * u - (r : F)⁻¹ * Q (x - y)) := by
            rw [← AddChar.map_add_eq_mul]
            congr 2
            ring
  have htotal :
      (Fintype.card F : ℂ) * (∑ z ∈ levelSet, f z * star (f z)) =
        ((E.ncard : ℝ) * (Fintype.card F : ℝ) ^ (2 * m) : ℝ) +
          ((formSign Q * (Fintype.card F : ℝ) ^ m : ℝ) : ℂ) *
            ∑ x ∈ Efin, ∑ y ∈ Efin, ∑ r : Fˣ, χ (-(r : F) * u - (r : F)⁻¹ * Q (x - y)) := by
    rw [hdetect, Fintype.sum_eq_zero_add_sum_units, hr0]
    congr 1
    · push_cast; rfl
    · calc
        (∑ r : Fˣ, ∑ x ∈ Efin, ∑ y ∈ Efin,
            χ (-((r : F) * u)) *
              ∑ z : Fin (2 * m) → F, χ ((r : F) * dualQuadraticForm A z + (x - y) ⬝ᵥ z))
            = ∑ r : Fˣ, ∑ x ∈ Efin, ∑ y ∈ Efin,
                ((formSign Q : ℂ) * (Fintype.card F : ℂ) ^ m) *
                  χ (-(r : F) * u - (r : F)⁻¹ * Q (x - y)) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦
                Finset.sum_congr rfl fun y _ ↦ hrunit r x y
        _ = ((formSign Q * (Fintype.card F : ℝ) ^ m : ℝ) : ℂ) *
              ∑ x ∈ Efin, ∑ y ∈ Efin, ∑ r : Fˣ, χ (-(r : F) * u - (r : F)⁻¹ * Q (x - y)) := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext x
                rw [Finset.sum_comm]
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
                Finset.sum_congr rfl fun r _ ↦ ?_
              push_cast
              rfl
  rw [htotal] at hmass_nonneg
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] using
    hmass_nonneg

end DualLevelFourier

/-! ### 3. Nonzero dual-level Delsarte linear programming constraints -/

section NonzeroDualLevel

private lemma sum_units_kloosterman_reindex {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (χ : AddChar F ℂ) (s : Fˣ) (d : F) :
    (∑ r : Fˣ, χ (-(r : F) * (s : F) - (r : F)⁻¹ * d)).re =
      kloostermanSumVal χ ((s : F) * d) := by
  let e : Fˣ ≃ Fˣ := (Equiv.mulRight s⁻¹).trans (Equiv.neg Fˣ)
  have hsum :
      (∑ r : Fˣ, χ (-(r : F) * (s : F) - (r : F)⁻¹ * d)) =
        AddChar.kloostermanSum χ 1 ((s : F) * d) := by
    rw [AddChar.kloostermanSum_def]
    refine (Fintype.sum_equiv e _ _ fun v ↦ ?_).symm
    have hev : ((e v : Fˣ) : F) = -((v : F) * (s : F)⁻¹) := by
      simp [e, Units.val_neg, Units.val_mul]
    have hs : (s : F) ≠ 0 := s.ne_zero
    have hv : (v : F) ≠ 0 := v.ne_zero
    rw [hev]
    congr 1
    push_cast
    field_simp [hs, hv]
    ring
  rw [hsum, kloostermanSumVal_def]

/-- Nonzero dual-level Delsarte linear programming constraint: for every nondegenerate quadratic
form $Q$ on $F^{2m}$ over an odd-order finite field $F$, nontrivial additive character $\chi$,
subset $E \subseteq F^{2m}$, and dual level $s \in F^\times$,
$0 \le |F|^m + \varepsilon_Q (-1 - a_0 + \sum_{t \in T} K(st)\,a_t)$. -/
theorem delsarte_dual_level_constraint {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hQ : Q.Nondegenerate) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (E : Set (Fin (2 * m) → F)) (s : Fˣ) :
    0 ≤ (Fintype.card F : ℝ) ^ m + formSign Q *
      (-1 - innerDistZero Q E +
        ∑ t ∈ nonzeroDistances Q E, kloostermanSumVal χ ((s : F) * (t : F)) *
          innerDistVal Q E t) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [innerDistZero_empty, sub_zero, nonzeroDistances_empty, Finset.sum_empty, add_zero,
      mul_neg, mul_one]
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by
      have hcard : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := F)
      exact one_le_pow₀ hcard
    rcases formSign_eq_one_or_neg_one hodd hQ with h | h <;> rw [h] <;> linarith
  · have hfourier := dual_level_fourier_nonneg hodd hQ hχ E (s : F)
    have hEfin : (Set.toFinite E).toFinset = E.toFinset := by
      ext x
      simp
    rw [hEfin] at hfourier
    simp_rw [sum_units_kloosterman_reindex χ s] at hfourier
    rw [sum_pairs_eq_innerDist Q hE (fun d ↦ kloostermanSumVal χ ((s : F) * d))] at hfourier
    have hk0 : kloostermanSumVal χ ((s : F) * 0) = -1 := by
      rw [mul_zero, kloostermanSumVal_def,
        AddChar.kloostermanSum_zero_right hχ (one_ne_zero : (1 : F) ≠ 0)]
      simp
    rw [hk0] at hfourier
    have hEpos : (0 : ℝ) < (E.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite E)).mpr hE)
    have hqm_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ m :=
      pow_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := F))) m
    have hprod_pos : (0 : ℝ) < (E.ncard : ℝ) * (Fintype.card F : ℝ) ^ m :=
      mul_pos hEpos hqm_pos
    have hfactor :
        (E.ncard : ℝ) * (Fintype.card F : ℝ) ^ (2 * m) +
            formSign Q * (Fintype.card F : ℝ) ^ m *
              ((E.ncard : ℝ) * (-1 * (1 + innerDistZero Q E) +
                ∑ t ∈ nonzeroDistances Q E,
                  kloostermanSumVal χ ((s : F) * (t : F)) * innerDistVal Q E t)) =
          ((Fintype.card F : ℝ) ^ m + formSign Q *
            (-1 - innerDistZero Q E +
              ∑ t ∈ nonzeroDistances Q E,
                kloostermanSumVal χ ((s : F) * (t : F)) * innerDistVal Q E t)) *
            ((E.ncard : ℝ) * (Fintype.card F : ℝ) ^ m) := by
      have h2m : (Fintype.card F : ℝ) ^ (2 * m) =
          (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ m := by ring
      rw [h2m]
      ring
    rw [hfactor] at hfourier
    exact nonneg_of_mul_nonneg_left hfourier hprod_pos

/-- Nonzero dual-level Delsarte linear programming constraint expressed directly via
`kloostermanTransform χ (innerDistVal Q E) s`. -/
theorem delsarte_dual_level_constraint_transform {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hQ : Q.Nondegenerate) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (E : Set (Fin (2 * m) → F)) (s : Fˣ) :
    0 ≤ (Fintype.card F : ℝ) ^ m + formSign Q *
      (-1 - innerDistZero Q E + kloostermanTransform χ (innerDistVal Q E) s) := by
  rw [kloostermanTransform_apply, ← sum_nonzeroDistances_mul_innerDistVal_eq_sum_univ]
  exact delsarte_dual_level_constraint hodd hQ hχ E s

end NonzeroDualLevel

/-! ### 4. Zero dual-level constraint when $\varepsilon_Q = -1$ -/

section ZeroDualLevel

/-- Equivalence between the negative-sign condition $\varepsilon_Q = -1$ for a symmetric matrix
quadratic form $Q(x) = x^{\mathsf{T}} A x$ on $F^{2m}$ and $\eta(\det A) = -\eta(-1)^m$. -/
theorem formSign_toQuadraticForm'_eq_neg_one_iff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hodd : Odd (Fintype.card F)) {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) F} (hSym : A.IsSymm) :
    formSign A.toQuadraticForm' = -1 ↔
      (quadraticChar F A.det : ℝ) = -(quadraticChar F (-1) : ℝ) ^ m := by
  rw [formSign_toQuadraticForm' hodd hSym]
  set y : ℝ := (quadraticChar F (-1) : ℝ) ^ m
  have hy2 : y * y = 1 := by
    have hsq : (quadraticChar F (-1) : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
    calc
      y * y = ((quadraticChar F (-1) : ℝ) ^ 2) ^ m := by simp [y]; ring
      _ = 1 := by rw [hsq, one_pow]
  constructor
  · intro h
    calc
      (quadraticChar F A.det : ℝ)
          = ((quadraticChar F A.det : ℝ) * y) * y := by rw [mul_assoc, hy2, mul_one]
      _ = -y := by rw [h, neg_one_mul]
  · intro h
    rw [h, neg_mul, hy2]

private lemma sum_units_zero_level_re {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (d : F) :
    (∑ r : Fˣ, χ (-(r : F) * 0 - (r : F)⁻¹ * d)).re =
      if d = 0 then (Fintype.card F : ℝ) - 1 else -1 := by
  simp only [mul_zero, zero_sub]
  split_ifs with hd
  · subst hd
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hcard : Fintype.card Fˣ = Fintype.card F - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
    rw [Complex.natCast_re, hcard, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · let e : Fˣ ≃ Fˣ := (Equiv.inv Fˣ).trans (Equiv.mulRight (Units.mk0 (-d) (neg_ne_zero.mpr hd)))
    have hsum : (∑ r : Fˣ, χ (-((r : F)⁻¹ * d))) = -1 := by
      have hbij : (∑ r : Fˣ, χ (-((r : F)⁻¹ * d))) = ∑ v : Fˣ, χ (v : F) := by
        refine Fintype.sum_equiv e _ _ fun r ↦ ?_
        have her : ((e r : Fˣ) : F) = -((r : F)⁻¹ * d) := by
          simp [e, Units.val_mul]
        rw [her]
      have hall : ∑ x : F, χ x = 0 := AddChar.sum_eq_zero_of_ne_one hχ
      rw [Fintype.sum_eq_zero_add_sum_units, AddChar.map_zero_eq_one] at hall
      rw [hbij]
      exact eq_neg_of_add_eq_zero_right hall
    rw [hsum]
    simp

/-- Zero dual-level upper bound on `innerDistZero` (`ℕ`-power form): when $\varepsilon_Q = -1$,
every subset $E \subseteq F^{2m}$ satisfies $a_0 \le |F|^{m - 1} + |E| / |F|$. -/
theorem innerDistZero_le_pow_sub_one_of_formSign_eq_neg_one {F : Type*} [Field F]
    [Fintype F] (hodd : Odd (Fintype.card F)) {m : ℕ}
    {Q : QuadraticForm F (Fin (2 * m) → F)} (hQ : Q.Nondegenerate)
    (hSign : formSign Q = -1) (E : Set (Fin (2 * m) → F)) :
    innerDistZero Q E ≤ (Fintype.card F : ℝ) ^ (m - 1) +
      (E.ncard : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have q_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  rcases E.eq_empty_or_nonempty with rfl | hE
  · rw [innerDistZero_empty]
    positivity
  · obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar F
    have hm : 1 ≤ m := one_le_of_formSign_eq_neg_one hodd hSign
    have hfourier := dual_level_fourier_nonneg hodd hQ hχ E 0
    have hEfin : (Set.toFinite E).toFinset = E.toFinset := by
      ext x
      simp
    rw [hEfin, hSign] at hfourier
    simp_rw [sum_units_zero_level_re hχ] at hfourier
    rw [sum_pairs_eq_innerDist Q hE
      (fun d : F ↦ if d = 0 then (Fintype.card F : ℝ) - 1 else -1)] at hfourier
    have hsumT :
        (∑ t ∈ nonzeroDistances Q E,
            (if (t : F) = 0 then (Fintype.card F : ℝ) - 1 else -1) * innerDistVal Q E t) =
          -((E.ncard : ℝ) - 1 - innerDistZero Q E) := by
      have hsimpl :
          (∑ t ∈ nonzeroDistances Q E,
              (if (t : F) = 0 then (Fintype.card F : ℝ) - 1 else -1) * innerDistVal Q E t) =
            -(∑ t ∈ nonzeroDistances Q E, innerDistVal Q E t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 t.ne_zero, neg_one_mul]
      have hpart := ncard_eq_one_add_innerDistZero_add_sum Q hE
      rw [hsimpl]
      linarith
    simp only [↓reduceIte] at hfourier
    rw [hsumT] at hfourier
    have hEpos : (0 : ℝ) < (E.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite E)).mpr hE)
    have hqm_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := pow_pos q_pos m
    have hprod_pos : (0 : ℝ) < (E.ncard : ℝ) * (Fintype.card F : ℝ) ^ m := mul_pos hEpos hqm_pos
    have hfactor :
        (E.ncard : ℝ) * (Fintype.card F : ℝ) ^ (2 * m) +
            -1 * (Fintype.card F : ℝ) ^ m *
              ((E.ncard : ℝ) * (((Fintype.card F : ℝ) - 1) * (1 + innerDistZero Q E) +
                -((E.ncard : ℝ) - 1 - innerDistZero Q E))) =
          ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) * (1 + innerDistZero Q E) +
            (E.ncard : ℝ)) * ((E.ncard : ℝ) * (Fintype.card F : ℝ) ^ m) := by
      have h2m : (Fintype.card F : ℝ) ^ (2 * m) =
          (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) ^ m := by ring
      rw [h2m]
      ring
    rw [hfactor] at hfourier
    have hlin : 0 ≤ (Fintype.card F : ℝ) ^ m -
        (Fintype.card F : ℝ) * (1 + innerDistZero Q E) + (E.ncard : ℝ) :=
      nonneg_of_mul_nonneg_left hfourier hprod_pos
    have hqm_split : (Fintype.card F : ℝ) ^ m =
        (Fintype.card F : ℝ) ^ (m - 1) * (Fintype.card F : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hExpand :
        ((Fintype.card F : ℝ) ^ (m - 1) + (E.ncard : ℝ) / (Fintype.card F : ℝ)) *
          (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ m + (E.ncard : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ q_pos.ne', hqm_split]
    have hmul_le :
        (1 + innerDistZero Q E) * (Fintype.card F : ℝ) ≤
          ((Fintype.card F : ℝ) ^ (m - 1) + (E.ncard : ℝ) / (Fintype.card F : ℝ)) *
            (Fintype.card F : ℝ) := by
      rw [hExpand]
      linarith
    have h1_add_le :
        1 + innerDistZero Q E ≤
          (Fintype.card F : ℝ) ^ (m - 1) + (E.ncard : ℝ) / (Fintype.card F : ℝ) :=
      le_of_mul_le_mul_right hmul_le q_pos
    linarith

/-- Zero dual-level upper bound on `innerDistZero` (`ℤ`-power form): when $\varepsilon_Q = -1$,
every subset $E \subseteq F^{2m}$ satisfies $a_0 \le |F|^{m - 1} + |E| / |F|$. -/
theorem innerDistZero_le_of_formSign_eq_neg_one {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} {Q : QuadraticForm F (Fin (2 * m) → F)}
    (hQ : Q.Nondegenerate) (hSign : formSign Q = -1) (E : Set (Fin (2 * m) → F)) :
    innerDistZero Q E ≤ (Fintype.card F : ℝ) ^ ((m : ℤ) - 1) +
      (E.ncard : ℝ) / (Fintype.card F : ℝ) := by
  have hm : 1 ≤ m := one_le_of_formSign_eq_neg_one hodd hSign
  have hzpow : (Fintype.card F : ℝ) ^ ((m : ℤ) - 1) = (Fintype.card F : ℝ) ^ (m - 1) := by
    have hsub : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_natCast]
  rw [hzpow]
  exact innerDistZero_le_pow_sub_one_of_formSign_eq_neg_one hodd hQ hSign E

end ZeroDualLevel

end Papers.arxiv_2606_29965
