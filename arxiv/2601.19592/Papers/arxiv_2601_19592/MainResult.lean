module

/- Source paper attribution (adapted work):
   Adapted from: Salvatore Tringali and Weihao Yan, "Torsion groups and the
   Bienvenu--Geroldinger conjecture", arXiv:2601.19592,
   https://arxiv.org/abs/2601.19592 (published in Bull. Lond. Math. Soc. 58 (2026),
   No. 7, e70439, DOI: 10.1112/blms.70439). Copyright (c) 2026 Salvatore Tringali
   and Weihao Yan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2601_19592.Order
public import Papers.arxiv_2601_19592.Pullback
public import Papers.arxiv_2601_19592.PullbackPowers
public import Papers.arxiv_2601_19592.TorsionMul

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum

/-!
# Multiplicativity of the Pullback and the Bienvenu--Geroldinger Conjecture for Torsion Groups

This module formalizes the second half of Section 4 and Section 5
(`04_properties_of_pullback.tex`) of Salvatore Tringali and Weihao Yan, "Torsion groups and the
Bienvenu--Geroldinger conjecture" (`arXiv:2601.19592`): multiplicativity of the pullback of an
isomorphism between reduced finitary power monoids on pairs of torsion elements in cancellative
monoids, and the positive resolution of the Bienvenu--Geroldinger problem for torsion groups,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19592.pullback_mul_of_sq_eq_one`: multiplicativity of the pullback on
  torsion elements $x, y$ in cancellative monoids when $x^2 = 1$ or $y^2 = 1$.
- `Papers.arxiv_2601_19592.pullback_mul_of_isTorsionElem`: multiplicativity of the pullback on
  arbitrary pairs of torsion elements in cancellative monoids.
- `Papers.arxiv_2601_19592.isTorsionMonoid_and_pullback_mul_of_isTorsionMonoid`,
  `Papers.arxiv_2601_19592.pullbackMulEquiv`,
  `Papers.arxiv_2601_19592.pullbackMulEquiv_def`,
  `Papers.arxiv_2601_19592.pullbackMulEquiv_toEquiv`,
  `Papers.arxiv_2601_19592.coe_pullbackMulEquiv`:
  for cancellative monoids $H$ and $K$ (at least one of which is torsion) and any isomorphism
  $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, both $H$ and
  $K$ are groups and the pullback upgrades to a monoid isomorphism $H \simeq^* K$.
- `Papers.arxiv_2601_19592.nonempty_mulEquiv_of_reducedFinPowerMonoid_mulEquiv`,
  `Papers.arxiv_2601_19592.reducedFinPowerMonoid_mulEquiv_iff_of_isMulTorsion`:
  positive resolution of the Bienvenu--Geroldinger conjecture for torsion groups: if $H$ and $K$
  are groups and at least one of them is torsion, then
  $\mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ if and only if
  $H \simeq^* K$.
- `Papers.arxiv_2601_19592.pullbackMulEquiv_refl_perm_fin_three`: intended-domain non-vacuity
  witness on the symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$.
- `Papers.arxiv_2601_19592.exists_torsion_sq_mul_sq_eq_one_not_torsion_mul`: witness in
  $\mathrm{GL}_2(\mathbb{Q})$ showing that two torsion elements with $x^2 y^2 = 1$ and
  $x^2 \ne 1 \ne y^2$ need not have torsion product $xy$.

## Source correspondence

- `04_properties_of_pullback.tex` (`arXiv:2601.19592`, Sections 4
  and 5):
  - Lemma 4.6: `Papers.arxiv_2601_19592.pullback_mul_of_sq_eq_one`.
  - Proposition 4.7:
    `Papers.arxiv_2601_19592.pullback_mul_of_isTorsionElem`.
  - Theorem 5.1:
    `Papers.arxiv_2601_19592.isTorsionMonoid_and_pullback_mul_of_isTorsionMonoid`,
    `Papers.arxiv_2601_19592.pullbackMulEquiv`.
  - Corollary 5.2:
    `Papers.arxiv_2601_19592.nonempty_mulEquiv_of_reducedFinPowerMonoid_mulEquiv`,
    `Papers.arxiv_2601_19592.reducedFinPowerMonoid_mulEquiv_iff_of_isMulTorsion`.

## Formalization Notes

See `Papers/arxiv_2601_19592/README.md` (`## Formalization Notes`) for a proof-step note regarding
Proposition 4.7; the statement itself holds unconditionally and is proved in
full here.
-/

public section

namespace Papers.arxiv_2601_19592

open ReducedFinPowerMonoid

/-! ### 1. Multiplicativity of the Pullback on Torsion Elements (Section 4) -/

section TorsionMultiplicativity

/-- If $H$ and $K$ are cancellative monoids, $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$, and $x, y \in H$ are torsion elements with $x^2 = 1_H$ or
$y^2 = 1_H$, then $\mathrm{pullback}(f)(xy) = \mathrm{pullback}(f)(x)\,\mathrm{pullback}(f)(y)$.
-/
theorem pullback_mul_of_sq_eq_one {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    {x y : H} (hx : IsTorsionElem x) (hy : IsTorsionElem y)
    (hsq : x ^ 2 = 1 ∨ y ^ 2 = 1) :
    pullback f (x * y) = pullback f x * pullback f y := by
  by_contra hne
  have hxy2 : x ^ 2 * y ^ 2 = 1 :=
    (pullback_mul_eq_or_sq_mul_sq_eq_one f hx hy).resolve_left hne
  have hx2 : x ^ 2 = 1 := by
    rcases hsq with hx2 | hy2
    · exact hx2
    · rwa [hy2, mul_one] at hxy2
  have hy2 : y ^ 2 = 1 := by
    rwa [hx2, one_mul] at hxy2
  have hpair_eq : pair x * pair (x * y) * pair y = pair x * pair y := by
    ext z
    simp only [mem_mul, mem_pair_iff]
    constructor
    · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        rw [ha, hb, hc]
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by rw [one_mul, one_mul]⟩
      · exact ⟨1, Or.inl rfl, y, Or.inr rfl, by rw [one_mul, one_mul, one_mul]⟩
      · exact ⟨x, Or.inr rfl, y, Or.inr rfl, by rw [one_mul, mul_one]⟩
      · refine ⟨x, Or.inr rfl, 1, Or.inl rfl, ?_⟩
        rw [one_mul, mul_assoc, ← sq, hy2, mul_one]
      · exact ⟨x, Or.inr rfl, 1, Or.inl rfl, by rw [mul_one, mul_one]⟩
      · exact ⟨x, Or.inr rfl, y, Or.inr rfl, by rw [mul_one]⟩
      · refine ⟨1, Or.inl rfl, y, Or.inr rfl, ?_⟩
        rw [mul_one, ← mul_assoc, ← sq, hx2, one_mul]
      · refine ⟨1, Or.inl rfl, 1, Or.inl rfl, ?_⟩
        rw [one_mul, ← mul_assoc, mul_assoc x x y, ← mul_assoc x x y, ← sq, hx2, one_mul,
          ← sq, hy2]
    · rintro ⟨a, ha, c, hc, rfl⟩
      exact ⟨a * 1, ⟨a, ha, 1, Or.inl rfl, rfl⟩, c, hc, by rw [mul_one]⟩
  have hpair_eqK : pair (pullback f x) * pair (pullback f (x * y)) * pair (pullback f y) =
      pair (pullback f x) * pair (pullback f y) := by
    simpa only [map_mul, map_pair_eq_pair_pullback] using congrArg f hpair_eq
  have hmem : pullback f (x * y) ∈ pair (pullback f x) * pair (pullback f y) := by
    rw [← hpair_eqK]
    exact mem_mul.mpr ⟨1 * pullback f (x * y),
      mem_mul.mpr ⟨1, mem_pair_iff.mpr (Or.inl rfl), pullback f (x * y),
        mem_pair_iff.mpr (Or.inr rfl), rfl⟩,
      1, mem_pair_iff.mpr (Or.inl rfl), by rw [one_mul, mul_one]⟩
  obtain ⟨u, hu, v, hv, huv⟩ := mem_mul.mp hmem
  rcases mem_pair_iff.mp hu with hu | hu <;> rcases mem_pair_iff.mp hv with hv | hv <;>
    rw [hu, hv] at huv
  · rw [one_mul] at huv
    have hxy1 : x * y = 1 := (pullback f).injective (huv.symm.trans (pullback_one f).symm)
    have hyx : y = x := by
      have : x * (x * y) = x * 1 := congrArg (x * ·) hxy1
      rwa [← mul_assoc, ← sq, hx2, one_mul, mul_one] at this
    apply hne
    rw [hyx, ← sq, pullback_pow, sq]
  · rw [one_mul] at huv
    have hxyy : x * y = y := (pullback f).injective huv.symm
    have hx1 : x = 1 := mul_right_cancel (hxyy.trans (one_mul y).symm)
    apply hne
    rw [hx1, one_mul, pullback_one, one_mul]
  · rw [mul_one] at huv
    have hxyx : x * y = x := (pullback f).injective huv.symm
    have hy1 : y = 1 := mul_left_cancel (hxyx.trans (mul_one x).symm)
    apply hne
    rw [hy1, mul_one, pullback_one, mul_one]
  · exact hne huv.symm

/-- If $H$ and $K$ are cancellative monoids, $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$, and $x, y \in H$ are torsion elements, then
$\mathrm{pullback}(f)(xy) = \mathrm{pullback}(f)(x)\,\mathrm{pullback}(f)(y)$. -/
theorem pullback_mul_of_isTorsionElem {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    {x y : H} (hx : IsTorsionElem x) (hy : IsTorsionElem y) :
    pullback f (x * y) = pullback f x * pullback f y := by
  by_contra hne
  have hxy2 : x ^ 2 * y ^ 2 = 1 :=
    (pullback_mul_eq_or_sq_mul_sq_eq_one f hx hy).resolve_left hne
  have hx2_ne : x ^ 2 ≠ 1 := fun hx2 ↦
    hne (pullback_mul_of_sq_eq_one f hx hy (Or.inl hx2))
  have hy2_ne : y ^ 2 ≠ 1 := fun hy2 ↦
    hne (pullback_mul_of_sq_eq_one f hx hy (Or.inr hy2))
  set n : ℕ := orderOf y
  have hy_fin : IsOfFinOrder y := hy.isOfFinOrder_of_isRegular (IsRegular.all y)
  have hn_pos : 0 < n := hy_fin.orderOf_pos
  have hyn : y ^ n = 1 := pow_orderOf_eq_one y
  have hbn : (pullback f y) ^ n = 1 := by rw [← pullback_pow, hyn, pullback_one]
  have hx2y : x * (x * y) = y ^ (n - 1) := by
    apply mul_right_cancel (b := y)
    rw [← mul_assoc, ← sq, mul_assoc, ← sq, hxy2, ← pow_succ, Nat.sub_add_cancel hn_pos, hyn]
  have hxy_inv : (x * y) * y ^ (n - 1) = x := by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn_pos, hyn, mul_one]
  have hpair_eq : pair (x * y) * pair (y ^ (n - 1)) = pair x * pair (x * y) := by
    ext z
    simp only [mem_mul, mem_pair_iff]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, rfl⟩
      · exact ⟨x, Or.inr rfl, x * y, Or.inr rfl, by rw [one_mul, hx2y]⟩
      · exact ⟨1, Or.inl rfl, x * y, Or.inr rfl, by rw [mul_one, one_mul]⟩
      · exact ⟨x, Or.inr rfl, 1, Or.inl rfl, by rw [mul_one, hxy_inv]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, rfl⟩
      · exact ⟨x * y, Or.inr rfl, 1, Or.inl rfl, by rw [one_mul, mul_one]⟩
      · exact ⟨x * y, Or.inr rfl, y ^ (n - 1), Or.inr rfl, by rw [mul_one, hxy_inv]⟩
      · exact ⟨1, Or.inl rfl, y ^ (n - 1), Or.inr rfl, by rw [one_mul, hx2y]⟩
  have hpair_eqK : pair (pullback f (x * y)) * pair ((pullback f y) ^ (n - 1)) =
      pair (pullback f x) * pair (pullback f (x * y)) := by
    simpa only [map_mul, map_pair_eq_pair_pullback, pullback_pow] using congrArg f hpair_eq
  have hmem : pullback f x ∈ pair (pullback f (x * y)) * pair ((pullback f y) ^ (n - 1)) := by
    rw [hpair_eqK]
    exact mem_mul.mpr ⟨pullback f x, mem_pair_iff.mpr (Or.inr rfl), 1,
      mem_pair_iff.mpr (Or.inl rfl), mul_one _⟩
  obtain ⟨u, hu, v, hv, huv⟩ := mem_mul.mp hmem
  rcases mem_pair_iff.mp hu with hu | hu <;> rcases mem_pair_iff.mp hv with hv | hv <;>
    rw [hu, hv] at huv
  · rw [one_mul] at huv
    have hx1 : x = 1 := (pullback f).injective (huv.symm.trans (pullback_one f).symm)
    exact hx2_ne (by rw [hx1, one_pow])
  · rw [one_mul, ← pullback_pow] at huv
    have hxy_n : x = y ^ (n - 1) := (pullback f).injective huv.symm
    have hxy1 : x * y = 1 := by
      rw [hxy_n, ← pow_succ, Nat.sub_add_cancel hn_pos, hyn]
    apply hne
    rw [hxy1, pullback_one, hxy_n, pullback_pow, ← pow_succ, Nat.sub_add_cancel hn_pos, hbn]
  · rw [mul_one] at huv
    have hxyx : x * y = x := (pullback f).injective huv
    have hy1 : y = 1 := mul_left_cancel (hxyx.trans (mul_one x).symm)
    exact hy2_ne (by rw [hy1, one_pow])
  · apply hne
    have := congrArg (· * pullback f y) huv
    rwa [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn_pos, hbn, mul_one] at this

end TorsionMultiplicativity

/-! ### 2. Main Theorem and Corollaries (Section 5) -/

section MainTheorem

/-- If $H$ and $K$ are cancellative monoids, at least one of which is torsion, and
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, then both $H$
and $K$ carry group structures extending their monoid structures and the pullback of $f$ is
multiplicative. -/
theorem isTorsionMonoid_and_pullback_mul_of_isTorsionMonoid {H K : Type*}
    [mH : Monoid H] [mK : Monoid K] [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (htors : IsTorsionMonoid H ∨ IsTorsionMonoid K) :
    (∃ gH : Group H, gH.toMonoid = mH) ∧ (∃ gK : Group K, gK.toMonoid = mK) ∧
      ∀ x y : H, pullback f (x * y) = pullback f x * pullback f y := by
  have hH : IsTorsionMonoid H :=
    htors.elim id (isTorsionMonoid_iff_of_mulEquiv f).mpr
  have hK : IsTorsionMonoid K :=
    (isTorsionMonoid_iff_of_mulEquiv f).mp hH
  refine ⟨⟨groupOfIsTorsionMonoid hH, groupOfIsTorsionMonoid_toMonoid hH⟩,
    ⟨groupOfIsTorsionMonoid hK, groupOfIsTorsionMonoid_toMonoid hK⟩, ?_⟩
  intro x y
  exact pullback_mul_of_isTorsionElem f (isTorsionMonoid_iff.mp hH x)
    (isTorsionMonoid_iff.mp hH y)

/-- If $H$ and $K$ are cancellative monoids, at least one of which is torsion, the pullback of an
isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$
upgrades to a multiplicative isomorphism $H \simeq^* K$. -/
noncomputable def pullbackMulEquiv {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (htors : IsTorsionMonoid H ∨ IsTorsionMonoid K) : H ≃* K :=
  { pullback f with
    map_mul' := (isTorsionMonoid_and_pullback_mul_of_isTorsionMonoid f htors).2.2 }

/-- Definitional unfolding of `Papers.arxiv_2601_19592.pullbackMulEquiv`. -/
lemma pullbackMulEquiv_def {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (htors : IsTorsionMonoid H ∨ IsTorsionMonoid K) :
    pullbackMulEquiv f htors =
      { pullback f with
        map_mul' := (isTorsionMonoid_and_pullback_mul_of_isTorsionMonoid f htors).2.2 } := by
  unfold pullbackMulEquiv; rfl

/-- The underlying equivalence of `pullbackMulEquiv f htors` is `pullback f`. -/
@[simp, grind =]
lemma pullbackMulEquiv_toEquiv {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (htors : IsTorsionMonoid H ∨ IsTorsionMonoid K) :
    (pullbackMulEquiv f htors : H ≃ K) = pullback f := by
  unfold pullbackMulEquiv; rfl

/-- Evaluating `pullbackMulEquiv f htors` agrees pointwise with `pullback f`. -/
@[simp, grind =]
lemma coe_pullbackMulEquiv {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (htors : IsTorsionMonoid H ∨ IsTorsionMonoid K) :
    (pullbackMulEquiv f htors : H → K) = pullback f := by
  unfold pullbackMulEquiv; rfl

/-- If $H$ and $K$ are groups, at least one of which is torsion, and
$\mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, then
$H \simeq^* K$. -/
theorem nonempty_mulEquiv_of_reducedFinPowerMonoid_mulEquiv {H K : Type*} [Group H] [Group K]
    (htors : IsMulTorsion H ∨ IsMulTorsion K)
    (hf : Nonempty (ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)) :
    Nonempty (H ≃* K) := by
  obtain ⟨f⟩ := hf
  have htors' : IsTorsionMonoid H ∨ IsTorsionMonoid K :=
    htors.imp isTorsionMonoid_iff_isMulTorsion.mpr
      isTorsionMonoid_iff_isMulTorsion.mpr
  exact ⟨pullbackMulEquiv f htors'⟩

/-- Positive resolution of the Bienvenu--Geroldinger problem for torsion groups: if $H$ and $K$
are groups, at least one of which is torsion, then
$\mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ if and only if
$H \simeq^* K$. -/
theorem reducedFinPowerMonoid_mulEquiv_iff_of_isMulTorsion {H K : Type*} [Group H] [Group K]
    (htors : IsMulTorsion H ∨ IsMulTorsion K) :
    Nonempty (ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) ↔ Nonempty (H ≃* K) :=
  ⟨nonempty_mulEquiv_of_reducedFinPowerMonoid_mulEquiv htors,
    fun ⟨e⟩ ↦ ⟨ReducedFinPowerMonoid.congr e⟩⟩

end MainTheorem

/-! ### 3. Intended-Domain Non-Vacuity and Proof-Step Witness -/

section Witnesses

/-- Intended-domain non-vacuity check on the non-abelian torsion group $S_3 =
\mathrm{Perm}(\mathrm{Fin}\,3)$: `pullbackMulEquiv` applies to $S_3$ and recovers the identity
isomorphism on $\mathrm{MulEquiv.refl}$. -/
theorem pullbackMulEquiv_refl_perm_fin_three :
    ∃ htors : IsTorsionMonoid (Equiv.Perm (Fin 3)) ∨
        IsTorsionMonoid (Equiv.Perm (Fin 3)),
      pullbackMulEquiv (MulEquiv.refl (ReducedFinPowerMonoid (Equiv.Perm (Fin 3)))) htors =
        MulEquiv.refl (Equiv.Perm (Fin 3)) := by
  have ht : IsTorsionMonoid (Equiv.Perm (Fin 3)) :=
    isTorsionMonoid_iff_isMulTorsion.mpr fun σ ↦ isOfFinOrder_of_finite σ
  refine ⟨Or.inl ht, MulEquiv.ext fun σ ↦ ?_⟩
  change pullback (MulEquiv.refl (ReducedFinPowerMonoid (Equiv.Perm (Fin 3)))) σ = σ
  rw [pullback_refl, Equiv.refl_apply]

/-- Proof-step witness in $\mathrm{GL}_2(\mathbb{Q})$: the matrices
$x = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$ and
$y = \bigl(\begin{smallmatrix} 0 & -2 \\ 1/2 & 0 \end{smallmatrix}\bigr)$ are torsion elements
satisfying $x^2 y^2 = 1$ and $x^2 \ne 1 \ne y^2$, yet their product
$xy = \mathrm{diag}(-1/2, -2)$ is not torsion. -/
theorem exists_torsion_sq_mul_sq_eq_one_not_torsion_mul :
    ∃ x y : Matrix.GeneralLinearGroup (Fin 2) ℚ,
      IsTorsionElem x ∧ IsTorsionElem y ∧
        x ^ 2 * y ^ 2 = 1 ∧ x ^ 2 ≠ 1 ∧ y ^ 2 ≠ 1 ∧ ¬ IsTorsionElem (x * y) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (-1 : ℚ) else if i = 1 ∧ j = 0 then (1 : ℚ) else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (-2 : ℚ) else if i = 1 ∧ j = 0 then ((1 : ℚ) / 2) else 0
  have hA2 : A * A = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hB2 : B * B = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  let x : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    ⟨A, -A, by rw [Matrix.mul_neg, hA2, neg_neg], by rw [Matrix.neg_mul, hA2, neg_neg]⟩
  let y : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    ⟨B, -B, by rw [Matrix.mul_neg, hB2, neg_neg], by rw [Matrix.neg_mul, hB2, neg_neg]⟩
  have hx2_val : ((x ^ 2 : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) = -1 := by
    rw [sq, Units.val_mul]
    exact hA2
  have hy2_val : ((y ^ 2 : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) = -1 := by
    rw [sq, Units.val_mul]
    exact hB2
  have hx4 : x ^ 4 = 1 := Units.ext (by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Units.val_mul, hx2_val, neg_mul_neg, one_mul,
      Units.val_one])
  have hy4 : y ^ 4 = 1 := Units.ext (by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Units.val_mul, hy2_val, neg_mul_neg, one_mul,
      Units.val_one])
  have hx_tor : IsTorsionElem x :=
    isTorsionElem_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, hx4⟩)
  have hy_tor : IsTorsionElem y :=
    isTorsionElem_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, hy4⟩)
  have hxy2 : x ^ 2 * y ^ 2 = 1 := Units.ext (by
    rw [Units.val_mul, hx2_val, hy2_val, neg_mul_neg, one_mul, Units.val_one])
  have hx2_ne : x ^ 2 ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) (congrArg Units.val h)
    rw [hx2_val, Units.val_one] at h00
    norm_num at h00
  have hy2_ne : y ^ 2 ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) (congrArg Units.val h)
    rw [hy2_val, Units.val_one] at h00
    norm_num at h00
  have hAB : A * B =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (-1 / 2 : ℚ) else (-2 : ℚ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]; norm_num
  have hAB_pow : ∀ k : ℕ, (A * B) ^ k =
      Matrix.diagonal (fun i : Fin 2 ↦ (if i = 0 then (-1 / 2 : ℚ) else (-2 : ℚ)) ^ k) := by
    intro k
    rw [hAB, Matrix.diagonal_pow]
    rfl
  have hnot_tor : ¬ IsTorsionElem (x * y) := by
    intro htor
    obtain ⟨k, hk_pos, hkk⟩ := (htor.isOfFinOrder_of_isRegular (IsRegular.all _)).exists_pow_eq_one
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 1) (congrArg Units.val hkk)
    rw [Units.val_pow_eq_pow_val, Units.val_mul] at h11
    change ((A * B) ^ k) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 at h11
    rw [hAB_pow] at h11
    simp only [Matrix.diagonal_apply_eq, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
      Matrix.one_apply_eq] at h11
    have hgt : (1 : ℚ) < |(-2 : ℚ) ^ k| := by
      rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
      exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hk_pos.ne'
    rw [h11, abs_one] at hgt
    exact lt_irrefl _ hgt
  exact ⟨x, y, hx_tor, hy_tor, hxy2, hx2_ne, hy2_ne, hnot_tor⟩

end Witnesses

end Papers.arxiv_2601_19592
