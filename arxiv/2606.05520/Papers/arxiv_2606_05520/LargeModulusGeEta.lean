module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05520.LargeModulusDyadic

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Large-Modulus Prime-Power Cohomology: Odd-Prime Case $\eta \le q$

This module formalizes the odd-prime case $\eta < r$ and $\eta \le q$ of Subsection 2.2 of
`arXiv:2606.05520v1`: the Case b) shear reduction, kernel characterizations, complete coset
representative families for both subcases $q' \le \beta$ and $q' > \beta$, and the explicit
abelian group structures of $H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$.
All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05520.shearCoeffB`, `Papers.arxiv_2606_05520.tildeT1B_subsec22_apply`,
  `Papers.arxiv_2606_05520.tildeT2B_subsec22_apply`,
  `Papers.arxiv_2606_05520.tildeSB_subsec22_apply`,
  `Papers.arxiv_2606_05520.natCard_tildeSB_range`,
  `Papers.arxiv_2606_05520.mem_ker_tildeB_subsec22_iff`: Case b) shear operators and kernel
  characterization when $\eta \le q$.
- `Papers.arxiv_2606_05520.paramSet22_ge_le`,
  `Papers.arxiv_2606_05520.prop_4_10_prime_ge_le`,
  `Papers.arxiv_2606_05520.h2ModelZp_ge_le_equiv`: complete coset representatives and cohomology
  group structure when $q' \le \beta$.
- `Papers.arxiv_2606_05520.paramSet22_ge_gt`,
  `Papers.arxiv_2606_05520.shearKerSet22_ge_gt`,
  `Papers.arxiv_2606_05520.kerTildeB_ge_gt_equiv`,
  `Papers.arxiv_2606_05520.natCard_kerTildeB_ge_gt`,
  `Papers.arxiv_2606_05520.rank_kerTildeB_ge_gt_le_two`,
  `Papers.arxiv_2606_05520.prop_4_10_prime_ge_gt`: shear-kernel invariants and complete coset
  representatives when $q' > \beta$.
- `Papers.arxiv_2606_05520.natCard_h2ModelZp_ge_gt`,
  `Papers.arxiv_2606_05520.exponent_h2ModelZp_ge_gt`,
  `Papers.arxiv_2606_05520.h2ModelZp_ge_gt_equiv`,
  `Papers.arxiv_2606_05520.h2ModelZp_ge_gt_paper_claim_false`,
  `Papers.arxiv_2606_05520.h2ModelZp_ge_gt_counterexample`: cardinality, exact exponent, sharp
  repaired abelian group isomorphism
  $H^2 \simeq \mathbb{Z}_{p^{q' + \eta - \beta}} \oplus \mathbb{Z}_{p^{\eta + \beta - r}}$,
  universal refutation of the source formula
  $\mathbb{Z}_{p^\eta} \oplus \mathbb{Z}_{p^{\eta + q' - r}}$, and concrete counterexample at
  $(p, \eta, r, a, b) = (3, 1, 2, 4, 3)$.

## Source correspondence

- `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`:
  - Theorem `\label{prop 4.10'}` Second Case (lines 1041–1057, 1126–1244) and Remark (lines
    1526–1529):
    `shearCoeffB`, `tildeT1B_subsec22_apply`, `tildeT2B_subsec22_apply`, `tildeSB_subsec22_apply`,
    `mem_ker_tildeB_subsec22_iff`, `prop_4_10_prime_ge_le`, `h2ModelZp_ge_le_equiv`,
    `kerTildeB_ge_gt_equiv`, `prop_4_10_prime_ge_gt`.
  - Theorem (lines 1561–1568) and First Case proof (lines 1594–1605): `natCard_h2ModelZp_ge_gt`,
    `exponent_h2ModelZp_ge_gt`, `h2ModelZp_ge_gt_equiv` (sharp repair),
    `h2ModelZp_ge_gt_paper_claim_false`, `h2ModelZp_ge_gt_counterexample`.

## Formalization Notes

In `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex` (lines 1565–1568 and proof lines
1594–1605, `arXiv:2606.05520v1`), for $p$ odd, $\eta < r$, $\eta \le q$, and $q' > \beta$, the
paper claims $H^2_{\blackdiamond, \Yleft}(H, I) \simeq \mathbb{Z}_{p^\eta} \oplus
\mathbb{Z}_{p^{\eta + q' - r}}$ (and that the group is never cyclic). In fact, for
$x = p^{r - q'} x'$ and $y = -p^{r + \beta - q' - \eta} k' x' + p^{r - \eta} y'$, the condition
$p^r \mid p^j y$ requires $j \ge q' + \eta - \beta - v_p(x')$, so the exact exponent is
$p^{q' + \eta - \beta} > p^\eta$ and the true isomorphism is
$H^2_{\blackdiamond, \Yleft}(H, I) \simeq \mathbb{Z}_{p^{q' + \eta - \beta}} \oplus
\mathbb{Z}_{p^{\eta + \beta - r}}$ (`h2ModelZp_ge_gt_equiv`). The paper's stated isomorphism fails
for every admissible tuple in this regime (`h2ModelZp_ge_gt_paper_claim_false`), with concrete
cyclic counterexample $(p, \eta, r, a, b) = (3, 1, 2, 4, 3)$ where
$H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_3, \mathbb{Z}_9) \simeq \mathbb{Z}_9 \not\simeq
\mathbb{Z}_3 \oplus \mathbb{Z}_3$ (`h2ModelZp_ge_gt_counterexample`).
-/

public section

namespace Papers.arxiv_2606_05520

private lemma pow_zmod_eq_zero_of_le {p r k : ℕ} (h : r ≤ k) :
    (p : ZMod (p ^ r)) ^ k = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p h

/-! ### Odd-prime case with $\eta < r$ and $\eta \le q$: shear reduction and kernel -/

/-- Canonical integer shear coefficient $c = (p^{q - \eta} k'').\mathrm{val} \in \mathbb{Z}$ for
the Case b) shear when $\eta \le q$. -/
noncomputable def shearCoeffB (p η r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) : ℤ :=
  (((p : ZMod (p ^ r)) ^ (qParam p r a b - η) *
    (kDoublePrimeUnit p r a b : ZMod (p ^ r))).val : ℤ)

/-- Definitional unfolding of `shearCoeffB`. -/
theorem shearCoeffB_def (p η r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    shearCoeffB p η r a b =
      (((p : ZMod (p ^ r)) ^ (qParam p r a b - η) *
        (kDoublePrimeUnit p r a b : ZMod (p ^ r))).val : ℤ) := by rfl

/-- Reduction of `shearCoeffB` modulo $p^r$. -/
@[simp, grind =]
theorem shearCoeffB_cast (p η r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    (shearCoeffB p η r a b : ZMod (p ^ r)) =
      (p : ZMod (p ^ r)) ^ (qParam p r a b - η) * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [shearCoeffB_def, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- When $\eta \le q$, `shearCoeffB` satisfies $ba + a - 1 = c \cdot p^\eta$. -/
theorem ba_add_a_sub_one_eq_shearCoeffB_mul {p η r : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    (hηq : η ≤ qParam p r a b) :
    b * a + a - 1 = (shearCoeffB p η r a b : ZMod (p ^ r)) * ((p ^ η : ℕ) : ZMod (p ^ r)) := by
  rw [ba_add_a_sub_one_eq, shearCoeffB_cast, Nat.cast_pow, mul_right_comm, ← pow_add,
    Nat.sub_add_cancel hηq]

/-- Divisibility $p^r \mid \binom{p^\eta}{l + 1} p^{q l}$ for $l \ge 1$ when $p$ is odd,
$r - \eta \le q$, and $\eta \le q$. -/
theorem pow_r_dvd_choose_mul_pow_q_mul {p η r q l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hrη : r - η ≤ q) (hηq : η ≤ q) (hl : 1 ≤ l) :
    p ^ r ∣ Nat.choose (p ^ η) (l + 1) * p ^ (q * l) := by
  rcases eq_or_lt_of_le hl with rfl | hl2
  · rcases Nat.eq_zero_or_pos η with rfl | _
    · simp
    · have hndvd2 : ¬ p ∣ 2 := fun h ↦ by
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | rfl
        · exact hp.ne_one h1
        · obtain ⟨k, hk⟩ := hodd; omega
      have hch : p ^ η ∣ Nat.choose (p ^ η) 2 := by
        simpa using remark_valuacion_de_p_en_combinatorio hp
          (w := 2) (w' := p ^ η) (t := 0) (t' := η) (v := 2) (v' := 1)
          (by simp) (by simp) hndvd2 hp.not_dvd_one (Nat.zero_le η)
      calc p ^ r ∣ p ^ (η + q) := pow_dvd_pow p (by omega)
        _ = p ^ η * p ^ q := pow_add p η q
        _ ∣ Nat.choose (p ^ η) 2 * p ^ (q * 1) := by
            rw [mul_one]; exact mul_dvd_mul_right hch (p ^ q)
  · have hge : r ≤ q * l :=
      le_trans (show r ≤ q * 2 by omega) (Nat.mul_le_mul_left q (by omega))
    exact dvd_mul_of_dvd_right (pow_dvd_pow p hge) _

/-- Simplified formula $\widetilde{T}_1(x, y) = bx + p^\eta y$ for the Case b) shear when
$\eta \le q$. -/
theorem tildeT1B_subsec22_apply {p η r : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) (hηq : η ≤ qParam p r a b)
    (x y : ZMod (p ^ r)) :
    tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b) (x, y) =
      b * x + (p : ZMod (p ^ r)) ^ η * y := by
  have hp : p.Prime := Fact.out
  rw [tildeT1B_eq_simplified ((isCyclicEndPair_mulEnd_iff hp a b).mpr hadm)
    (mulEnd_caseB_hyp_of_eq_mul (ba_add_a_sub_one_eq_shearCoeffB_mul hηq)),
    mulEnd_apply, nsmul_eq_mul, Nat.cast_pow]

/-- Simplified formula $\widetilde{S}(t) = (p^\eta t, 0)$ for the Case b) shear when
$\eta \le q$. -/
theorem tildeSB_subsec22_apply {p η r : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    (hηq : η ≤ qParam p r a b) (t : ZMod (p ^ r)) :
    tildeSB (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b) t =
      ((p : ZMod (p ^ r)) ^ η * t, 0) := by
  rw [tildeSB_apply (mulEnd_caseB_hyp_of_eq_mul (ba_add_a_sub_one_eq_shearCoeffB_mul hηq)),
    nsmul_eq_mul, Nat.cast_pow]

/-- Range of $\widetilde{S}$ under the Case b) shear equals $p^\eta \mathbb{Z}/p^r\mathbb{Z}
\times \{0\}$. -/
theorem tildeSB_subsec22_range_eq {p η r : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    (hηq : η ≤ qParam p r a b) :
    (tildeSB (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).range =
      (AddSubgroup.zmultiples ((p ^ η : ℕ) : ZMod (p ^ r))).prod ⊥ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  ext ⟨x, y⟩
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨t, ht⟩
    rw [tildeSB_subsec22_apply hηq, Prod.mk.injEq] at ht
    exact ⟨⟨(t.val : ℤ), by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_pow, mul_comm, ht.1]⟩, ht.2.symm⟩
  · rintro ⟨⟨n, hn⟩, rfl⟩
    exact ⟨(n : ZMod (p ^ r)), by
      rw [tildeSB_subsec22_apply hηq, Prod.mk.injEq]
      exact ⟨by rw [← hn, Nat.cast_pow, mul_comm], rfl⟩⟩

/-- Cardinality $|\mathrm{Im}(\widetilde{S})| = p^{r - \eta}$ under the Case b) shear. -/
theorem natCard_tildeSB_range {p η r : ℕ} [Fact p.Prime] (hηr : η < r) {a b : ZMod (p ^ r)}
    (hηq : η ≤ qParam p r a b) :
    Nat.card (tildeSB (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).range =
      p ^ (r - η) := by
  have hp : p.Prime := Fact.out
  rw [tildeSB_subsec22_range_eq hηq]
  let e : ↥((AddSubgroup.zmultiples ((p ^ η : ℕ) : ZMod (p ^ r))).prod
      (⊥ : AddSubgroup (ZMod (p ^ r)))) ≃
      ↥(AddSubgroup.zmultiples ((p ^ η : ℕ) : ZMod (p ^ r))) :=
    { toFun := fun v ↦ ⟨v.1.1, v.2.1⟩
      invFun := fun u ↦ ⟨(u.1, 0), ⟨u.2, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _, hy⟩ ↦ by
        change _ ∈ (⊥ : AddSubgroup (ZMod (p ^ r))) at hy
        rw [AddSubgroup.mem_bot] at hy; subst hy; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, ZMod.natCard_zmultiples_pow hp, min_eq_left hηr.le]

/-- Simplified formula $\widetilde{T}_2(x, y) = -bx + p^\eta c x + p^\eta y$ for the Case b) shear
when $p$ is odd, $\eta < r$, and $\eta \le q$. -/
theorem tildeT2B_subsec22_apply {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (x y : ZMod (p ^ r)) :
    tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b) (x, y) =
      -(b * x) + (p : ZMod (p ^ r)) ^ η * (shearCoeffB p η r a b : ZMod (p ^ r)) * x +
        (p : ZMod (p ^ r)) ^ η * y := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have hrηq : r - η ≤ qParam p r a b :=
    le_trans (remark_cond_si_q_lt_eta hp hreg hadm).1 (min_le_left _ _)
  rw [tildeT2B_eq_simplified ((isCyclicEndPair_mulEnd_iff hp a b).mpr hadm)
    (mulEnd_caseB_hyp_of_eq_mul (ba_add_a_sub_one_eq_shearCoeffB_mul hηq)),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (pow_pos hp.pos η))]
  have hrest : ∑ l ∈ (Finset.range (p ^ η)).erase 0,
      (Nat.choose (p ^ η) (l + 1) : ℤ) •
        (shearCoeffB p η r a b ^ l * ((p ^ η : ℕ) : ℤ) ^ l) •
          (y + shearCoeffB p η r a b • x) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl1 : 1 ≤ l := Nat.pos_of_ne_zero (Finset.mem_erase.mp hl).1
    simp only [zsmul_eq_mul, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Nat.cast_pow,
      shearCoeffB_cast]
    have hfac : ((p : ZMod (p ^ r)) ^ (qParam p r a b - η) *
          (kDoublePrimeUnit p r a b : ZMod (p ^ r))) ^ l * ((p : ZMod (p ^ r)) ^ η) ^ l =
        (p : ZMod (p ^ r)) ^ (qParam p r a b * l) *
          (kDoublePrimeUnit p r a b : ZMod (p ^ r)) ^ l := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_right_comm, ← pow_add, ← add_mul,
        Nat.sub_add_cancel hηq]
    have hzero : (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) *
        (p : ZMod (p ^ r)) ^ (qParam p r a b * l) = 0 := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact pow_r_dvd_choose_mul_pow_q_mul hp hodd hrηq hηq hl1
    rw [hfac]
    linear_combination ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) ^ l *
      (y + (p : ZMod (p ^ r)) ^ (qParam p r a b - η) *
        (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * x)) * hzero
  rw [hrest, add_zero]
  simp only [zero_add, Nat.choose_one_right, pow_zero, mul_one, zsmul_eq_mul, mulEnd_apply]
  push_cast; ring

/-- Kernel characterization in the odd-prime case $\eta \le q$:
$(x, y) \in \ker \widetilde{T}_1 \cap \ker \widetilde{T}_2$ if and only if
$x \in p^{r - q'} \mathbb{Z}/p^r\mathbb{Z}$ and $p^\eta y = -bx$. -/
theorem mem_ker_tildeB_subsec22_iff {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (x y : ZMod (p ^ r)) :
    (x, y) ∈ (tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
        (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker ↔
      x ∈ AddSubgroup.zmultiples ((p ^ (r - qPrimeParam p r a b) : ℕ) : ZMod (p ^ r)) ∧
        (p : ZMod (p ^ r)) ^ η * y = -(b * x) := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hba_sub : (p : ZMod (p ^ r)) ^ qPrimeParam p r a b *
      (kTriplePrimeUnit p r a b : ZMod (p ^ r)) =
      2 * b - (p : ZMod (p ^ r)) ^ η * (shearCoeffB p η r a b : ZMod (p ^ r)) := by
    rw [← ba_sub_a_add_one_eq, (remark_caso_eta_le_q hreg hadm hηq).2.2.2.1, shearCoeffB_cast,
      ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hηq]
  rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,
    tildeT1B_subsec22_apply hadm hηq, tildeT2B_subsec22_apply hodd hηr hadm hηq,
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _),
    ← ZMod.pow_mul_eq_zero_iff_le_pVal hp (Nat.sub_le r _), Nat.sub_sub_self hq'_le, Nat.cast_pow]
  have hunit_iff : (2 * b - (p : ZMod (p ^ r)) ^ η * (shearCoeffB p η r a b : ZMod (p ^ r))) * x =
      0 ↔ (p : ZMod (p ^ r)) ^ qPrimeParam p r a b * x = 0 := by
    rw [← hba_sub, mul_right_comm]
    exact (kTriplePrimeUnit p r a b).isUnit.mul_left_eq_zero
  rw [← hunit_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1 - h2, eq_neg_of_add_eq_zero_right h1⟩,
    fun ⟨h0, hy⟩ ↦ ⟨by rw [hy, add_neg_cancel], by linear_combination -h0 + hy⟩⟩

/-! ### Subcase $p$ odd, $\eta < r$, $\eta \le q$, and $q' \le \beta$ -/

/-- Parameter set of complete coset representatives for $p$ odd, $\eta < r$, $\eta \le q$, and
$q' \le \beta$. -/
def paramSet22_ge_le (p η r : ℕ) (a b : ZMod (p ^ r)) : Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  {v | ∃ z₁ z₂ : ℕ, z₁ < p ^ (η + qPrimeParam p r a b - r) ∧ z₂ < p ^ η ∧
    v = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
         (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r)))}

/-- Membership characterization for `paramSet22_ge_le`. -/
@[simp, grind =]
theorem mem_paramSet22_ge_le_iff {p η r : ℕ} {a b : ZMod (p ^ r)}
    {v : ZMod (p ^ r) × ZMod (p ^ r)} :
    v ∈ paramSet22_ge_le p η r a b ↔
      ∃ z₁ z₂ : ℕ, z₁ < p ^ (η + qPrimeParam p r a b - r) ∧ z₂ < p ^ η ∧
        v = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
             (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := by rfl

/-- In the odd-prime case $\eta \le q$ and $q' \le \beta$, the shear kernel splits as
$p^{r - q'} \mathbb{Z}/p^r\mathbb{Z} \times p^{r - \eta} \mathbb{Z}/p^r\mathbb{Z}$. -/
theorem ker_tildeB_ge_le_eq {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hq'β : qPrimeParam p r a b ≤ betaParam p r b) :
    (tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
        (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker =
      (AddSubgroup.zmultiples ((p ^ (r - qPrimeParam p r a b) : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ (r - η) : ℕ) : ZMod (p ^ r))) := by
  have hp : p.Prime := Fact.out
  ext ⟨x, y⟩
  rw [mem_ker_tildeB_subsec22_iff hodd hηr hadm hηq, AddSubgroup.mem_prod,
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r η),
    ← ZMod.pow_mul_eq_zero_iff_le_pVal hp (Nat.sub_le r η), Nat.sub_sub_self hηr.le]
  refine and_congr_right fun hx ↦ ?_
  rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _)] at hx
  have hbx : b * x = 0 := by
    rw [← ZMod.pVal_eq_r_iff hp, ZMod.pVal_mul_eq_min hp, ← betaParam_def]
    have := qPrimeParam_le_r hp a b; omega
  rw [hbx, neg_zero, Nat.cast_pow]

/-- Explicit additive group isomorphism $H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_{p^\eta},
\mathbb{Z}_{p^r}) \simeq \mathbb{Z}_{p^{\eta + q' - r}} \times \mathbb{Z}_{p^\eta}$ when $p$ is
odd, $\eta < r$, $\eta \le q$, and $q' \le \beta$. -/
noncomputable def h2ModelZp_ge_le_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hq'β : qPrimeParam p r a b ≤ betaParam p r b) :
    H2ModelZp p η r a b ≃+ ZMod (p ^ (η + qPrimeParam p r a b - r)) × ZMod (p ^ η) := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have hrηq' : r - η ≤ qPrimeParam p r a b :=
    le_trans (remark_cond_si_q_lt_eta hp hreg hadm).1
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hbot : (⊥ : AddSubgroup (ZMod (p ^ r))) =
      AddSubgroup.zmultiples ((p ^ r : ℕ) : ZMod (p ^ r)) := by
    rw [ZMod.natCast_self, AddSubgroup.zmultiples_zero_eq_bot]
  have hS : (tildeSB (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).range =
      (AddSubgroup.zmultiples ((p ^ η : ℕ) : ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ r : ℕ) : ZMod (p ^ r))) := by
    rw [tildeSB_subsec22_range_eq hηq, hbot]
  let e2 := quotientCongrSubgroupEq (ker_tildeB_ge_le_eq hodd hηr hadm hηq hq'β) hS
  let e3 := quotientZmultiplesProdAddEquiv hp (by omega : r - qPrimeParam p r a b ≤ η) hηr.le
    (Nat.sub_le r η) le_rfl
  have hsub1 : η - (r - qPrimeParam p r a b) = η + qPrimeParam p r a b - r := by omega
  have hsub2 : r - (r - η) = η := Nat.sub_sub_self hηr.le
  exact (PhiBBarEquiv (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).symm.trans
    (e2.trans (e3.trans (by rw [hsub1, hsub2])))

/-- Complete coset representative family when $p$ is odd, $\eta < r$, $\eta \le q$, and
$q' \le \beta$. -/
theorem prop_4_10_prime_ge_le {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hq'β : qPrimeParam p r a b ≤ betaParam p r b) :
    IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
      (paramSet22_ge_le p η r a b) := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have hrηq' : r - η ≤ qPrimeParam p r a b :=
    le_trans (remark_cond_si_q_lt_eta hp hreg hadm).1
      (le_trans (min_le_right _ _) (min_le_left _ _))
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hq'_le_q : qPrimeParam p r a b ≤ qParam p r a b := by
    by_cases hall : qParam p r a b = qPrimeParam p r a b ∧ qParam p r a b = betaParam p r b
    · omega
    · obtain ⟨_, htri, _⟩ := subsec22_trichotomy_of_not_all_eq hp hreg hadm hodd hall
      rcases htri with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hbot : (⊥ : AddSubgroup (ZMod (p ^ r))) =
      AddSubgroup.zmultiples ((p ^ r : ℕ) : ZMod (p ^ r)) := by
    rw [ZMod.natCast_self, AddSubgroup.zmultiples_zero_eq_bot]
  have hrep_shear : IsCompleteCosetRepSet
      ((tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
        (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker)
      (tildeSB (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).range
      (paramSet22_ge_le p η r a b) := by
    rw [ker_tildeB_ge_le_eq hodd hηr hadm hηq hq'β, tildeSB_subsec22_range_eq hηq, hbot]
    have h := isCompleteCosetRepSet_zmultiples_prod hp (by omega : r - qPrimeParam p r a b ≤ η)
      hηr.le (Nat.sub_le r η) le_rfl
    have hsub1 : η - (r - qPrimeParam p r a b) = η + qPrimeParam p r a b - r := by omega
    have hsub2 : r - (r - η) = η := Nat.sub_sub_self hηr.le
    rwa [hsub1, hsub2] at h
  have htrans := hrep_shear.map_PhiB
  rw [← T1Zp_def, ← T2Zp_def, ← SZp_def] at htrans
  have hexp : qParam p r a b - η + (r - qPrimeParam p r a b) =
      (r - η) + (qParam p r a b - qPrimeParam p r a b) := by omega
  have hshift_eq : ∀ z₁ : ℕ,
      (shearCoeffB p η r a b : ZMod (p ^ r)) *
        ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r))) =
      (p : ZMod (p ^ r)) ^ (r - η) *
        ((p : ZMod (p ^ r)) ^ (qParam p r a b - qPrimeParam p r a b) *
          (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r))) := fun z₁ ↦ by
    rw [shearCoeffB_cast]
    calc (p : ZMod (p ^ r)) ^ (qParam p r a b - η) * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) *
            ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)))
        = (p : ZMod (p ^ r)) ^ (qParam p r a b - η + (r - qPrimeParam p r a b)) *
            (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) := by rw [pow_add]; ring
      _ = _ := by rw [hexp, pow_add]; ring
  have himg : PhiB (ZMod (p ^ r)) (shearCoeffB p η r a b) '' paramSet22_ge_le p η r a b =
      paramSet22_ge_le p η r a b := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨_, ⟨z₁, z₂, hz₁, _, rfl⟩, hxy⟩
      rw [PhiB_apply, zsmul_eq_mul, hshift_eq, ← mul_add, Prod.mk.injEq] at hxy
      obtain ⟨z₂', hz₂', hy'⟩ := exists_lt_pow_of_le_pVal hp hηr.le (x := y)
        (by rw [← hxy.2, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega)
      exact ⟨z₁, z₂', hz₁, hz₂', Prod.ext hxy.1.symm hy'⟩
    · rintro ⟨z₁, z₂, hz₁, _, hxy⟩
      let s := (p : ZMod (p ^ r)) ^ (qParam p r a b - qPrimeParam p r a b) *
        (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r))
      obtain ⟨z₂', hz₂', hy0'⟩ := exists_lt_pow_of_le_pVal hp hηr.le
        (x := (p : ZMod (p ^ r)) ^ (r - η) * ((z₂ : ZMod (p ^ r)) - s))
        (by rw [ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega)
      refine ⟨((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂' : ZMod (p ^ r))), ⟨z₁, z₂', hz₁, hz₂', rfl⟩, ?_⟩
      rw [PhiB_apply, zsmul_eq_mul, hshift_eq, ← hy0', hxy]
      ext <;> [rfl; (dsimp [s]; ring)]
  rwa [himg] at htrans

/-! ### Subcase $p$ odd, $\eta < r$, $\eta \le q$, and $q' > \beta$ -/

/-- Parameter set of complete coset representatives for $p$ odd, $\eta < r$, $\eta \le q$, and
$q' > \beta$. -/
noncomputable def paramSet22_ge_gt (p η r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  {v | ∃ z₁ z₂ : ℕ, z₁ < p ^ (η + qPrimeParam p r a b - r) ∧ z₂ < p ^ η ∧
    v = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
         (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
           ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) - (kPrimeUnit p r b : ZMod (p ^ r))) *
             (z₁ : ZMod (p ^ r)) +
         (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r)))}

/-- Membership characterization for `paramSet22_ge_gt`. -/
@[simp, grind =]
theorem mem_paramSet22_ge_gt_iff {p η r : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    {v : ZMod (p ^ r) × ZMod (p ^ r)} :
    v ∈ paramSet22_ge_gt p η r a b ↔
      ∃ z₁ z₂ : ℕ, z₁ < p ^ (η + qPrimeParam p r a b - r) ∧ z₂ < p ^ η ∧
        v = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
             (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
               ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) - (kPrimeUnit p r b : ZMod (p ^ r))) *
                 (z₁ : ZMod (p ^ r)) +
             (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := by rfl

/-- Shear-coordinate representative set $K'$ for $p$ odd, $\eta < r$, $\eta \le q$, and
$q' > \beta$. -/
noncomputable def shearKerSet22_ge_gt (p η r : ℕ) [Fact p.Prime] (a b : ZMod (p ^ r)) :
    Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  {v | ∃ z₁ z₂ : ℕ, z₁ < p ^ (η + qPrimeParam p r a b - r) ∧ z₂ < p ^ η ∧
    v = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
         -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
           (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r))) +
         (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r)))}

/-- Membership characterization for `shearKerSet22_ge_gt`. -/
@[simp, grind =]
theorem mem_shearKerSet22_ge_gt_iff {p η r : ℕ} [Fact p.Prime] {a b : ZMod (p ^ r)}
    {v : ZMod (p ^ r) × ZMod (p ^ r)} :
    v ∈ shearKerSet22_ge_gt p η r a b ↔
      ∃ z₁ z₂ : ℕ, z₁ < p ^ (η + qPrimeParam p r a b - r) ∧ z₂ < p ^ η ∧
        v = ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
             -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
               (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r))) +
             (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := by rfl

/-- Valuation consequences when $p$ is odd, $\eta < r$, $\eta \le q$, and $q' > \beta$:
$a \ne 1$ and $q = \beta = r - \eta + u$. -/
theorem ge_gt_val_facts {p η r : ℕ} (hp : p.Prime) (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hβq' : betaParam p r b < qPrimeParam p r a b) :
    a ≠ 1 ∧ qParam p r a b = betaParam p r b ∧
      betaParam p r b = r - η + uParam22 p η r a := by
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  obtain ⟨ha, htri, _⟩ := subsec22_trichotomy_of_not_all_eq hp hreg hadm hodd (by omega)
  rcases htri with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨hqβ, hβm, _⟩ <;> [omega; omega; exact ⟨ha, hqβ, hβm⟩]

private noncomputable def kerTildeB_ge_gt_hom {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    ZMod (p ^ qPrimeParam p r a b) × ZMod (p ^ η) →+
      ↥((tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
          (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker) := by
  have hp : p.Prime := Fact.out
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  obtain ⟨_, hqβ, _⟩ := ge_gt_val_facts hp hodd hηr hadm hβq'
  let e : ℕ := r + betaParam p r b - qPrimeParam p r a b - η
  have he_add_η : η + e = r - qPrimeParam p r a b + betaParam p r b := by omega
  have he_add_q' : r ≤ e + qPrimeParam p r a b := by omega
  let K := (tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
    (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker
  let g₁v : ZMod (p ^ r) × ZMod (p ^ r) :=
    ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b),
     -((p : ZMod (p ^ r)) ^ e * (kPrimeUnit p r b : ZMod (p ^ r))))
  let g₂v : ZMod (p ^ r) × ZMod (p ^ r) := (0, (p : ZMod (p ^ r)) ^ (r - η))
  have hg₁_mem : g₁v ∈ K := by
    rw [mem_ker_tildeB_subsec22_iff hodd hηr hadm hηq]
    refine ⟨?_, ?_⟩
    · rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _), ZMod.pVal_pow hp]; omega
    · have hb := b_eq_pow_betaParam_mul_kPrimeUnit b
      calc (p : ZMod (p ^ r)) ^ η *
              (-((p : ZMod (p ^ r)) ^ e * (kPrimeUnit p r b : ZMod (p ^ r))))
          = -((p : ZMod (p ^ r)) ^ (η + e) * (kPrimeUnit p r b : ZMod (p ^ r))) := by
            rw [pow_add]; ring
        _ = -((p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r)) *
              (p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b)) := by rw [he_add_η, pow_add]; ring
        _ = -(b * (p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b)) := by rw [hb]
  have hg₂_mem : g₂v ∈ K := by
    rw [mem_ker_tildeB_subsec22_iff hodd hηr hadm hηq]
    exact ⟨AddSubgroup.zero_mem _, by
      rw [mul_zero, neg_zero, ← pow_add, Nat.add_sub_cancel' hηr.le, pow_zmod_eq_zero_of_le le_rfl]⟩
  let g₁ : ↥K := ⟨g₁v, hg₁_mem⟩
  let g₂ : ↥K := ⟨g₂v, hg₂_mem⟩
  have hord₁ : p ^ qPrimeParam p r a b • g₁ = 0 := by
    apply Subtype.ext; ext
    · change p ^ qPrimeParam p r a b • ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b)) = 0
      rw [nsmul_eq_mul, Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' hq'_le,
        pow_zmod_eq_zero_of_le le_rfl]
    · change p ^ qPrimeParam p r a b •
        (-((p : ZMod (p ^ r)) ^ e * (kPrimeUnit p r b : ZMod (p ^ r)))) = 0
      rw [nsmul_eq_mul, Nat.cast_pow, mul_neg, ← mul_assoc, ← pow_add, add_comm,
        pow_zmod_eq_zero_of_le he_add_q', zero_mul, neg_zero]
  have hord₂ : p ^ η • g₂ = 0 := by
    apply Subtype.ext; ext
    · change p ^ η • (0 : ZMod (p ^ r)) = 0; simp
    · change p ^ η • ((p : ZMod (p ^ r)) ^ (r - η)) = 0
      rw [nsmul_eq_mul, Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' hηr.le,
        pow_zmod_eq_zero_of_le le_rfl]
  exact (zmodHomOfNsmul (p ^ qPrimeParam p r a b) g₁ hord₁).coprod
    (zmodHomOfNsmul (p ^ η) g₂ hord₂)

private lemma kerTildeB_ge_gt_hom_apply {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b)
    (u : ZMod (p ^ qPrimeParam p r a b)) (v : ZMod (p ^ η)) :
    (kerTildeB_ge_gt_hom hodd hηr hadm hηq hβq' (u, v)).1 =
      ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (u.val : ZMod (p ^ r)),
       -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
         (kPrimeUnit p r b : ZMod (p ^ r)) * (u.val : ZMod (p ^ r))) +
       (p : ZMod (p ^ r)) ^ (r - η) * (v.val : ZMod (p ^ r))) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ qPrimeParam p r a b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold kerTildeB_ge_gt_hom
  simp only [AddMonoidHom.coprod_apply, zmodHomOfNsmul_apply, AddSubgroup.coe_add,
    AddSubgroup.coe_nsmul, Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul]
  ext <;> ring

private lemma kerTildeB_ge_gt_hom_bijective {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    Function.Bijective (kerTildeB_ge_gt_hom hodd hηr hadm hηq hβq') := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ qPrimeParam p r a b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  obtain ⟨_, hqβ, _⟩ := ge_gt_val_facts hp hodd hηr hadm hβq'
  let e : ℕ := r + betaParam p r b - qPrimeParam p r a b - η
  have he_add_η : η + e = r - qPrimeParam p r a b + betaParam p r b := by omega
  refine ⟨?_, ?_⟩
  · intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have hv := congrArg Subtype.val heq
    rw [kerTildeB_ge_gt_hom_apply, kerTildeB_ge_gt_hom_apply, Prod.mk.injEq] at hv
    have hu : u₁ = u₂ := by
      rw [← ZMod.natCast_zmod_val u₁, ← ZMod.natCast_zmod_val u₂,
        eq_of_pow_mul_natCast_eq hp hq'_le u₁.val_lt u₂.val_lt hv.1]
    subst hu
    have hveq := eq_of_pow_mul_natCast_eq hp hηr.le v₁.val_lt v₂.val_lt (add_left_cancel hv.2)
    exact Prod.ext rfl (by rw [← ZMod.natCast_zmod_val v₁, ← ZMod.natCast_zmod_val v₂, hveq])
  · rintro ⟨⟨x, y⟩, hxy⟩
    rw [mem_ker_tildeB_subsec22_iff hodd hηr hadm hηq] at hxy
    obtain ⟨u, hu, rfl⟩ := (mem_zmultiples_pow_iff_exists_lt hp (Nat.sub_le r _) x).mp hxy.1
    rw [Nat.sub_sub_self hq'_le] at hu
    have hy_shift : (p : ZMod (p ^ r)) ^ η *
        (y + (p : ZMod (p ^ r)) ^ e * (kPrimeUnit p r b : ZMod (p ^ r)) * (u : ZMod (p ^ r))) =
        0 := by
      have hb := b_eq_pow_betaParam_mul_kPrimeUnit b
      rw [mul_add, hxy.2]
      calc -(b * ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (u : ZMod (p ^ r)))) +
            (p : ZMod (p ^ r)) ^ η *
              ((p : ZMod (p ^ r)) ^ e * (kPrimeUnit p r b : ZMod (p ^ r)) * (u : ZMod (p ^ r)))
          = -((p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r)) *
              ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (u : ZMod (p ^ r)))) +
            (p : ZMod (p ^ r)) ^ (η + e) *
              (kPrimeUnit p r b : ZMod (p ^ r)) * (u : ZMod (p ^ r)) := by
            conv_rhs => rw [hb, pow_add]
            ring
        _ = 0 := by rw [he_add_η, pow_add]; ring
    obtain ⟨v, hv, hvy⟩ := exists_lt_pow_of_le_pVal hp hηr.le
      (x := y + (p : ZMod (p ^ r)) ^ e * (kPrimeUnit p r b : ZMod (p ^ r)) * (u : ZMod (p ^ r)))
      (by rw [← ZMod.pow_mul_eq_zero_iff_le_pVal hp (Nat.sub_le r η), Nat.sub_sub_self hηr.le,
            Nat.cast_pow]; exact hy_shift)
    refine ⟨((u : ZMod (p ^ qPrimeParam p r a b)), (v : ZMod (p ^ η))), Subtype.ext ?_⟩
    rw [kerTildeB_ge_gt_hom_apply, ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv]
    ext
    · rfl
    · rw [← hvy]; ring

/-- Explicit additive group isomorphism $\mathbb{Z}_{p^{q'}} \times \mathbb{Z}_{p^\eta} \simeq+
\ker \widetilde{T}_1 \cap \ker \widetilde{T}_2$ when $p$ is odd, $\eta < r$, $\eta \le q$, and
$q' > \beta$. -/
noncomputable def kerTildeB_ge_gt_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    ZMod (p ^ qPrimeParam p r a b) × ZMod (p ^ η) ≃+
      ↥((tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
          (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker) :=
  AddEquiv.ofBijective (kerTildeB_ge_gt_hom hodd hηr hadm hηq hβq')
    (kerTildeB_ge_gt_hom_bijective hodd hηr hadm hηq hβq')

/-- Pointwise evaluation formula for `kerTildeB_ge_gt_equiv`. -/
theorem kerTildeB_ge_gt_equiv_apply {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b)
    (u : ZMod (p ^ qPrimeParam p r a b)) (v : ZMod (p ^ η)) :
    (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq' (u, v)).1 =
      ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (u.val : ZMod (p ^ r)),
       -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
         (kPrimeUnit p r b : ZMod (p ^ r)) * (u.val : ZMod (p ^ r))) +
       (p : ZMod (p ^ r)) ^ (r - η) * (v.val : ZMod (p ^ r))) := by
  rw [kerTildeB_ge_gt_equiv, AddEquiv.ofBijective_apply]
  exact kerTildeB_ge_gt_hom_apply hodd hηr hadm hηq hβq' u v

/-- Explicit shear-kernel membership characterization (`pepito5'`) when $p$ is odd, $\eta < r$,
$\eta \le q$, and $q' > \beta$. -/
theorem mem_ker_tildeB_ge_gt_iff {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b)
    (x y : ZMod (p ^ r)) :
    (x, y) ∈ (tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
        (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker ↔
      ∃ x' y' : ℕ, x' < p ^ qPrimeParam p r a b ∧ y' < p ^ η ∧
        x = (p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (x' : ZMod (p ^ r)) ∧
        y = -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
              (kPrimeUnit p r b : ZMod (p ^ r)) * (x' : ZMod (p ^ r))) +
            (p : ZMod (p ^ r)) ^ (r - η) * (y' : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ qPrimeParam p r a b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let e := kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq'
  constructor
  · intro hxy
    obtain ⟨⟨u, v⟩, huv⟩ := e.surjective ⟨(x, y), hxy⟩
    have hval := congrArg Subtype.val huv
    rw [kerTildeB_ge_gt_equiv_apply, Prod.mk.injEq] at hval
    exact ⟨u.val, v.val, u.val_lt, v.val_lt, hval.1.symm, hval.2.symm⟩
  · rintro ⟨x', y', hx', hy', rfl, rfl⟩
    have h := (e ((x' : ZMod (p ^ qPrimeParam p r a b)), (y' : ZMod (p ^ η)))).2
    have hval := kerTildeB_ge_gt_equiv_apply hodd hηr hadm hηq hβq'
      (x' : ZMod (p ^ qPrimeParam p r a b)) (y' : ZMod (p ^ η))
    rw [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at hval
    rwa [← hval]

/-- Cardinality $|K| = p^{q' + \eta}$ of the shear kernel when $p$ is odd, $\eta < r$,
$\eta \le q$, and $q' > \beta$. -/
theorem natCard_kerTildeB_ge_gt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    Nat.card ↥((tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
        (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker) =
      p ^ (qPrimeParam p r a b + η) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ qPrimeParam p r a b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← Nat.card_congr (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq').toEquiv, Nat.card_prod,
    Nat.card_zmod, Nat.card_zmod, pow_add]

/-- The shear kernel $K$ has additive rank at most $2$ when $p$ is odd, $\eta < r$, $\eta \le q$,
and $q' > \beta$. -/
theorem rank_kerTildeB_ge_gt_le_two {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    AddGroup.rank ↥((tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
        (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker) ≤ 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact AddCommGroup.rank_le_two_of_surjective_prod_zmod
    (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq').toAddMonoidHom
    (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq').surjective

/-- Complete coset representative family in shear coordinates (`para despues0`) when $p$ is odd,
$\eta < r$, $\eta \le q$, and $q' > \beta$. -/
theorem shearKerSet22_ge_gt_isCompleteCosetRepSet {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    IsCompleteCosetRepSet
      ((tildeT1B (p ^ η) (mulEnd a) (shearCoeffB p η r a b)).ker ⊓
        (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).ker)
      (tildeSB (p ^ η) (mulEnd a) (mulEnd b) (shearCoeffB p η r a b)).range
      (shearKerSet22_ge_gt p η r a b) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hrηq' : r - η ≤ qPrimeParam p r a b :=
    le_trans (remark_cond_si_q_lt_eta hp hreg hadm).1
      (le_trans (min_le_right _ _) (min_le_left _ _))
  let c := shearCoeffB p η r a b
  let d := η + qPrimeParam p r a b - r
  have hd_le_q' : d ≤ qPrimeParam p r a b := by omega
  have hLK : (tildeSB (p ^ η) (mulEnd a) (mulEnd b) c).range ≤
      (tildeT1B (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) c).ker := by
    rintro _ ⟨t, rfl⟩
    rw [tildeSB_subsec22_apply hηq, mem_ker_tildeB_subsec22_iff hodd hηr hadm hηq]
    refine ⟨by rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _),
        ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]; omega, ?_⟩
    have hpb : (p : ZMod (p ^ r)) ^ η * b = 0 := by
      simpa [Nat.cast_pow] using (isAdmissiblePrimePowerPair_iff.mp hadm).2.1
    rw [mul_zero]; linear_combination t * hpb
  have hRK : shearKerSet22_ge_gt p η r a b ⊆
      ((tildeT1B (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) c).ker :
        Set _) := by
    rintro _ ⟨z₁, z₂, hz₁, hz₂, rfl⟩
    exact (mem_ker_tildeB_ge_gt_iff hodd hηr hadm hηq hβq' _ _).mpr
      ⟨z₁, z₂, lt_of_lt_of_le hz₁ (Nat.pow_le_pow_right hp.pos hd_le_q'), hz₂, rfl, rfl⟩
  have hcard_R : Nat.card (shearKerSet22_ge_gt p η r a b) = p ^ (d + η) := by
    let f : Fin (p ^ d) × Fin (p ^ η) → shearKerSet22_ge_gt p η r a b := fun ⟨z₁, z₂⟩ ↦
      ⟨((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁.1 : ZMod (p ^ r)),
        -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
          (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁.1 : ZMod (p ^ r))) +
        (p : ZMod (p ^ r)) ^ (r - η) * (z₂.1 : ZMod (p ^ r))),
       ⟨z₁.1, z₂.1, z₁.2, z₂.2, rfl⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, fun ⟨_, z₁, z₂, hz₁, hz₂, rfl⟩ ↦ ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), rfl⟩⟩
      rintro ⟨z₁, z₂⟩ ⟨w₁, w₂⟩ heq
      have hv := congrArg Subtype.val heq
      simp only [f, Prod.mk.injEq] at hv
      have hz₁eq : z₁ = w₁ := Fin.ext (eq_of_pow_mul_natCast_eq hp hq'_le
        (lt_of_lt_of_le z₁.2 (Nat.pow_le_pow_right hp.pos hd_le_q'))
        (lt_of_lt_of_le w₁.2 (Nat.pow_le_pow_right hp.pos hd_le_q')) hv.1)
      subst hz₁eq
      exact Prod.ext rfl (Fin.ext (eq_of_pow_mul_natCast_eq hp hηr.le z₂.2 w₂.2
        (add_left_cancel hv.2)))
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_fin, Nat.card_fin,
      pow_add]
  have hcard : Nat.card (shearKerSet22_ge_gt p η r a b) *
      Nat.card (tildeSB (p ^ η) (mulEnd a) (mulEnd b) c).range =
      Nat.card ↥((tildeT1B (p ^ η) (mulEnd a) c).ker ⊓
        (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) c).ker) := by
    rw [hcard_R, natCard_tildeSB_range hηr hηq, natCard_kerTildeB_ge_gt hodd hηr hadm hηq hβq',
      ← pow_add]
    congr 1; omega
  refine isCompleteCosetRepSet_of_card hLK hRK hcard ?_
  rintro _ ⟨z₁, z₂, hz₁, hz₂, rfl⟩ _ ⟨w₁, w₂, hw₁, hw₂, rfl⟩ hsub
  rw [tildeSB_subsec22_range_eq hηq, AddSubgroup.mem_prod, AddSubgroup.mem_bot, Prod.fst_sub,
    Prod.snd_sub, sub_eq_zero] at hsub
  have hz₁w₁ := eq_of_pow_mul_sub_mem_zmultiples hp (by omega : r - qPrimeParam p r a b ≤ η)
    hηr.le (by rwa [show η - (r - qPrimeParam p r a b) = d by omega])
    (by rwa [show η - (r - qPrimeParam p r a b) = d by omega]) hsub.1
  subst hz₁w₁
  have hz₂w₂ := eq_of_pow_mul_natCast_eq hp hηr.le hz₂ hw₂ (add_left_cancel hsub.2)
  subst hz₂w₂; rfl

/-- Complete coset representative family and valuation assertions when $p$ is odd, $\eta < r$,
$\eta \le q$, and $q' > \beta$. -/
theorem prop_4_10_prime_ge_gt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    a ≠ 1 ∧ qParam p r a b = betaParam p r b ∧
      IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) (SZp p η r a b).range
        (paramSet22_ge_gt p η r a b) := by
  have hp : p.Prime := Fact.out
  obtain ⟨ha, hqβ, _⟩ := ge_gt_val_facts hp hodd hηr hadm hβq'
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hexp : qParam p r a b - η + (r - qPrimeParam p r a b) =
      r + betaParam p r b - qPrimeParam p r a b - η := by omega
  have hphi : ∀ z₁ z₂ : ℕ,
      PhiB (ZMod (p ^ r)) (shearCoeffB p η r a b)
        ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
         -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
           (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r))) +
         (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) =
      ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁ : ZMod (p ^ r)),
       (p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
         ((kDoublePrimeUnit p r a b : ZMod (p ^ r)) - (kPrimeUnit p r b : ZMod (p ^ r))) *
           (z₁ : ZMod (p ^ r)) +
       (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r))) := fun z₁ z₂ ↦ by
    rw [PhiB_apply, zsmul_eq_mul, shearCoeffB_cast]
    ext
    · rfl
    · calc _ = -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
              (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r))) +
            (p : ZMod (p ^ r)) ^ (r - η) * (z₂ : ZMod (p ^ r)) +
            (p : ZMod (p ^ r)) ^ (qParam p r a b - η + (r - qPrimeParam p r a b)) *
              (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * (z₁ : ZMod (p ^ r)) := by
            rw [pow_add]; ring
        _ = _ := by rw [hexp]; ring
  refine ⟨ha, hqβ, ?_⟩
  have htrans := (shearKerSet22_ge_gt_isCompleteCosetRepSet hodd hηr hadm hηq hβq').map_PhiB
  rw [← T1Zp_def, ← T2Zp_def, ← SZp_def] at htrans
  have himg : PhiB (ZMod (p ^ r)) (shearCoeffB p η r a b) '' shearKerSet22_ge_gt p η r a b =
      paramSet22_ge_gt p η r a b := by
    ext v
    exact ⟨fun ⟨_, ⟨z₁, z₂, hz₁, hz₂, rfl⟩, hv⟩ ↦ ⟨z₁, z₂, hz₁, hz₂, hv.symm.trans (hphi z₁ z₂)⟩,
      fun ⟨z₁, z₂, hz₁, hz₂, hv⟩ ↦ ⟨_, ⟨z₁, z₂, hz₁, hz₂, rfl⟩, (hphi z₁ z₂).trans hv.symm⟩⟩
  rwa [himg] at htrans

/-! ### Group structure of $H^2$ when $p$ is odd, $\eta < r$, $\eta \le q$, and $q' > \beta$ -/

/-- Cardinality $|H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})| =
p^{q' + 2\eta - r}$ when $p$ is odd, $\eta < r$, $\eta \le q$, and $q' > \beta$. -/
theorem natCard_h2ModelZp_ge_gt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    Nat.card (H2ModelZp p η r a b) = p ^ (qPrimeParam p r a b + 2 * η - r) := by
  have hp : p.Prime := Fact.out
  have hreg : IsSubsec22Regime p η r := isSubsec22Regime_iff.mpr ⟨by omega, Or.inl ⟨hodd, hηr⟩⟩
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hrηq' : r - η ≤ qPrimeParam p r a b :=
    le_trans (remark_cond_si_q_lt_eta hp hreg hadm).1
      (le_trans (min_le_right _ _) (min_le_left _ _))
  let c := shearCoeffB p η r a b
  let ePhi := (PhiBBarEquiv (p ^ η) (mulEnd a) (mulEnd b) c).symm
  have hrep := shearKerSet22_ge_gt_isCompleteCosetRepSet hodd hηr hadm hηq hβq'
  rw [Nat.card_congr ePhi.toEquiv, ← Nat.card_congr hrep.equivQuotient]
  let d := η + qPrimeParam p r a b - r
  have hd_le_q' : d ≤ qPrimeParam p r a b := by omega
  let f : Fin (p ^ d) × Fin (p ^ η) → shearKerSet22_ge_gt p η r a b := fun ⟨z₁, z₂⟩ ↦
    ⟨((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (z₁.1 : ZMod (p ^ r)),
      -((p : ZMod (p ^ r)) ^ (r + betaParam p r b - qPrimeParam p r a b - η) *
        (kPrimeUnit p r b : ZMod (p ^ r)) * (z₁.1 : ZMod (p ^ r))) +
      (p : ZMod (p ^ r)) ^ (r - η) * (z₂.1 : ZMod (p ^ r))),
     ⟨z₁.1, z₂.1, z₁.2, z₂.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun ⟨_, z₁, z₂, hz₁, hz₂, rfl⟩ ↦ ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), rfl⟩⟩
    rintro ⟨z₁, z₂⟩ ⟨w₁, w₂⟩ heq
    have hv := congrArg Subtype.val heq
    simp only [f, Prod.mk.injEq] at hv
    have hz₁eq : z₁ = w₁ := Fin.ext (eq_of_pow_mul_natCast_eq hp hq'_le
      (lt_of_lt_of_le z₁.2 (Nat.pow_le_pow_right hp.pos hd_le_q'))
      (lt_of_lt_of_le w₁.2 (Nat.pow_le_pow_right hp.pos hd_le_q')) hv.1)
    subst hz₁eq
    exact Prod.ext rfl (Fin.ext (eq_of_pow_mul_natCast_eq hp hηr.le z₂.2 w₂.2
      (add_left_cancel hv.2)))
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_fin, Nat.card_fin,
    ← pow_add]
  congr 1; omega

private theorem h2ModelZp_ge_gt_structure_data {p η r : ℕ} [Fact p.Prime] (hodd : Odd p)
    (hηr : η < r) {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    AddMonoid.exponent (H2ModelZp p η r a b) = p ^ (qPrimeParam p r a b + η - betaParam p r b) ∧
      Nonempty (H2ModelZp p η r a b ≃+
        ZMod (p ^ (qPrimeParam p r a b + η - betaParam p r b)) ×
          ZMod (p ^ (η + betaParam p r b - r))) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  have hr_le_βη : r ≤ betaParam p r b + η :=
    le_trans ((remark_1_11_iff hp b).mp (isAdmissiblePrimePowerPair_iff.mp hadm).2)
      (min_le_right _ _)
  obtain ⟨_, hqβ, _⟩ := ge_gt_val_facts hp hodd hηr hadm hβq'
  let c := shearCoeffB p η r a b
  let K := (tildeT1B (p ^ η) (mulEnd a) c).ker ⊓ (tildeT2B (p ^ η) (mulEnd a) (mulEnd b) c).ker
  let L := (tildeSB (p ^ η) (mulEnd a) (mulEnd b) c).range
  let ePhi : H2ModelZp p η r a b ≃+ ↥K ⧸ L.comap K.subtype :=
    (PhiBBarEquiv (p ^ η) (mulEnd a) (mulEnd b) c).symm
  let M : ℕ := qPrimeParam p r a b + η - betaParam p r b
  let N : ℕ := qPrimeParam p r a b + 2 * η - r
  let eExp : ℕ := r + betaParam p r b - qPrimeParam p r a b - η
  have hM_pos : 1 ≤ M := by omega
  have hM_add_e : M + eExp = r := by omega
  have hN_sub_M : N - M = η + betaParam p r b - r := by omega
  have hnsmul_G : ∀ g : ↥K ⧸ L.comap K.subtype, p ^ M • g = 0 := by
    intro g
    rcases QuotientAddGroup.mk_surjective g with ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩
    change QuotientAddGroup.mk (p ^ M • (⟨(x, y), hxy⟩ : ↥K)) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
    change p ^ M • (x, y) ∈ L
    dsimp only [L]
    rw [tildeSB_subsec22_range_eq hηq, AddSubgroup.mem_prod, AddSubgroup.mem_bot]
    obtain ⟨x', y', _, _, rfl, rfl⟩ := (mem_ker_tildeB_ge_gt_iff hodd hηr hadm hηq hβq' x y).mp hxy
    refine ⟨?_, ?_⟩
    · change p ^ M • ((p : ZMod (p ^ r)) ^ (r - qPrimeParam p r a b) * (x' : ZMod (p ^ r))) ∈
        AddSubgroup.zmultiples ((p ^ η : ℕ) : ZMod (p ^ r))
      rw [ZMod.mem_zmultiples_pow_iff_le_pVal hp hηr.le, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
        ← pow_add, ZMod.pVal_mul_eq_min hp, ZMod.pVal_pow hp]
      omega
    · change p ^ M • (-((p : ZMod (p ^ r)) ^ eExp * (kPrimeUnit p r b : ZMod (p ^ r)) *
          (x' : ZMod (p ^ r))) + (p : ZMod (p ^ r)) ^ (r - η) * (y' : ZMod (p ^ r))) = 0
      rw [nsmul_eq_mul, Nat.cast_pow, mul_add, mul_neg, ← mul_assoc, ← mul_assoc, ← pow_add,
        hM_add_e, pow_zmod_eq_zero_of_le le_rfl, zero_mul, zero_mul, neg_zero, zero_add,
        ← mul_assoc, ← pow_add, pow_zmod_eq_zero_of_le (by omega : r ≤ M + (r - η)), zero_mul]
  have hq'_pos : 1 ≤ qPrimeParam p r a b := by omega
  have h1_lt_pq' : Fact (1 < p ^ qPrimeParam p r a b) :=
    ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  have : NeZero (p ^ η) := ⟨pow_ne_zero η hp.ne_zero⟩
  let g₀ : ↥K ⧸ L.comap K.subtype :=
    QuotientAddGroup.mk (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq' (1, 0))
  have hg₀_ord : addOrderOf g₀ = p ^ M := by
    have hdvd : addOrderOf g₀ ∣ p ^ M := addOrderOf_dvd_of_nsmul_eq_zero (hnsmul_G g₀)
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hkM, hordk⟩
    rcases eq_or_lt_of_le hkM with rfl | hklt
    · exact hordk
    · exfalso
      have hzero : p ^ (M - 1) • g₀ = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (hordk ▸ pow_dvd_pow p (by omega : k ≤ M - 1))
      change QuotientAddGroup.mk
        (p ^ (M - 1) • (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq' (1, 0))) = 0 at hzero
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype] at hzero
      change p ^ (M - 1) • (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq' (1, 0)).1 ∈ L at hzero
      dsimp only [L] at hzero
      rw [kerTildeB_ge_gt_equiv_apply, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero,
        mul_one, mul_one, mul_zero, add_zero, tildeSB_subsec22_range_eq hηq, AddSubgroup.mem_prod,
        AddSubgroup.mem_bot] at hzero
      have h2 : p ^ (M - 1) •
          (-((p : ZMod (p ^ r)) ^ eExp * (kPrimeUnit p r b : ZMod (p ^ r)))) = 0 := hzero.2
      rw [nsmul_eq_mul, Nat.cast_pow, mul_neg, ← mul_assoc, ← pow_add,
        show M - 1 + eExp = r - 1 by omega] at h2
      have hpv := congrArg (ZMod.pVal p r) h2
      rw [ZMod.pVal_neg hp, ZMod.pVal_pow_mul_unit hp (Nat.sub_le r 1), ZMod.pVal_zero] at hpv
      omega
  let f : ZMod (p ^ qPrimeParam p r a b) × ZMod (p ^ η) →+ H2ModelZp p η r a b :=
    ePhi.symm.toAddMonoidHom.comp
      ((QuotientAddGroup.mk' (L.comap K.subtype)).comp
        (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq').toAddMonoidHom)
  have hf_surj : Function.Surjective f :=
    ePhi.symm.surjective.comp
      (QuotientAddGroup.mk_surjective.comp
        (kerTildeB_ge_gt_equiv hodd hηr hadm hηq hβq').surjective)
  have hnsmul : ∀ g : H2ModelZp p η r a b, p ^ M • g = 0 := fun g ↦ by
    apply ePhi.injective
    rw [map_nsmul, map_zero, hnsmul_G]
  have hex : ∃ g : H2ModelZp p η r a b, addOrderOf g = p ^ M :=
    ⟨ePhi.symm g₀, by rw [ePhi.symm.addOrderOf_eq, hg₀_ord]⟩
  have hres := AddCommGroup.addEquiv_zmod_prime_pow_prod_of_surjective_prod_zmod hp f hf_surj
    (natCard_h2ModelZp_ge_gt hodd hηr hadm hηq hβq') hnsmul hex
  refine ⟨hres.1, ?_⟩
  rw [hN_sub_M] at hres
  exact hres.2.2

/-- Exact exponent $\exp(H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})) =
p^{q' + \eta - \beta}$ when $p$ is odd, $\eta < r$, $\eta \le q$, and $q' > \beta$. -/
theorem exponent_h2ModelZp_ge_gt {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    AddMonoid.exponent (H2ModelZp p η r a b) =
      p ^ (qPrimeParam p r a b + η - betaParam p r b) :=
  (h2ModelZp_ge_gt_structure_data hodd hηr hadm hηq hβq').1

/-- Sharp repaired abelian group isomorphism
$H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r}) \simeq
\mathbb{Z}_{p^{q' + \eta - \beta}} \oplus \mathbb{Z}_{p^{\eta + \beta - r}}$ when $p$ is odd,
$\eta < r$, $\eta \le q$, and $q' > \beta$. -/
noncomputable def h2ModelZp_ge_gt_equiv {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ (qPrimeParam p r a b + η - betaParam p r b)) ×
        ZMod (p ^ (η + betaParam p r b - r)) :=
  Classical.choice (h2ModelZp_ge_gt_structure_data hodd hηr hadm hηq hβq').2

/-- Universal refutation of the source formula
$H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r}) \simeq
\mathbb{Z}_{p^\eta} \oplus \mathbb{Z}_{p^{\eta + q' - r}}$ when $p$ is odd, $\eta < r$,
$\eta \le q$, and $q' > \beta$: the left-hand side has exponent $p^{q' + \eta - \beta} > p^\eta$,
whereas the right-hand side is annihilated by $p^\eta$. -/
theorem h2ModelZp_ge_gt_paper_claim_false {p η r : ℕ} [Fact p.Prime] (hodd : Odd p) (hηr : η < r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hηq : η ≤ qParam p r a b) (hβq' : betaParam p r b < qPrimeParam p r a b) :
    IsEmpty (H2ModelZp p η r a b ≃+
      ZMod (p ^ η) × ZMod (p ^ (η + qPrimeParam p r a b - r))) := by
  have hp : p.Prime := Fact.out
  have hq'_le : qPrimeParam p r a b ≤ r := qPrimeParam_le_r hp a b
  refine ⟨fun e ↦ ?_⟩
  have hann : ∀ g : H2ModelZp p η r a b, p ^ η • g = 0 := fun g ↦ by
    apply e.injective
    rw [map_nsmul, map_zero]
    ext
    · change p ^ η • (e g).1 = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · change p ^ η • (e g).2 = 0
      rw [nsmul_eq_mul]
      have h0 : ((p ^ η : ℕ) : ZMod (p ^ (η + qPrimeParam p r a b - r))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))
      rw [h0, zero_mul]
  have hdvd : AddMonoid.exponent (H2ModelZp p η r a b) ∣ p ^ η :=
    AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hann
  rw [exponent_h2ModelZp_ge_gt hodd hηr hadm hηq hβq',
    Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdvd
  omega

/-- Concrete genuine-carrier counterexample and joint non-vacuity witness at
$(p, \eta, r, a, b) = (3, 1, 2, 4, 3)$: all hypotheses of the odd-prime $\eta \le q < q'$,
$\beta < q'$ regime hold, $H^2_{\blackdiamond, \Yleft}(\mathbb{Z}_3, \mathbb{Z}_9) \simeq
\mathbb{Z}_9$ is cyclic, and it is not isomorphic to $\mathbb{Z}_3 \times \mathbb{Z}_3$. -/
theorem h2ModelZp_ge_gt_counterexample :
    Odd 3 ∧ 1 < 2 ∧ IsAdmissiblePrimePowerPair 3 1 2 (4 : ZMod (3 ^ 2)) 3 ∧
      1 ≤ qParam 3 2 (4 : ZMod (3 ^ 2)) 3 ∧
      betaParam 3 2 (3 : ZMod (3 ^ 2)) < qPrimeParam 3 2 (4 : ZMod (3 ^ 2)) 3 ∧
      Nonempty (H2ModelZp 3 1 2 (4 : ZMod (3 ^ 2)) 3 ≃+ ZMod 9) ∧
      IsEmpty (H2ModelZp 3 1 2 (4 : ZMod (3 ^ 2)) 3 ≃+ ZMod 3 × ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hηr : 1 < 2 := by omega
  have hadm : IsAdmissiblePrimePowerPair 3 1 2 (4 : ZMod (3 ^ 2)) 3 := by
    rw [isAdmissiblePrimePowerPair_iff]
    exact ⟨by decide, by decide, by decide⟩
  have hβ : betaParam 3 2 (3 : ZMod (3 ^ 2)) = 1 := by
    rw [betaParam_def, show (3 : ZMod (3 ^ 2)) =
      (3 : ZMod (3 ^ 2)) ^ 1 * ((1 : (ZMod (3 ^ 2))ˣ) : ZMod (3 ^ 2)) by decide]
    exact ZMod.pVal_pow_mul_unit (by decide) (by omega) 1
  have hq : qParam 3 2 (4 : ZMod (3 ^ 2)) 3 = 1 := by
    let u2 : (ZMod (3 ^ 2))ˣ := Units.mkOfMulEqOne 2 5 (by decide)
    rw [qParam_def, show (3 : ZMod (3 ^ 2)) * 4 + 4 - 1 =
      (3 : ZMod (3 ^ 2)) ^ 1 * (u2 : ZMod (3 ^ 2)) by decide]
    exact ZMod.pVal_pow_mul_unit (by decide) (by omega) u2
  have hq' : qPrimeParam 3 2 (4 : ZMod (3 ^ 2)) 3 = 2 := by
    rw [qPrimeParam_def, show (3 : ZMod (3 ^ 2)) * 4 - 4 + 1 = 0 by decide, ZMod.pVal_zero]
  have hηq : 1 ≤ qParam 3 2 (4 : ZMod (3 ^ 2)) 3 := by omega
  have hβq' : betaParam 3 2 (3 : ZMod (3 ^ 2)) < qPrimeParam 3 2 (4 : ZMod (3 ^ 2)) 3 := by omega
  have heq := h2ModelZp_ge_gt_equiv hodd hηr hadm hηq hβq'
  rw [hq', hβ] at heq
  have hcyc : H2ModelZp 3 1 2 (4 : ZMod (3 ^ 2)) 3 ≃+ ZMod 9 :=
    heq.trans (by
      have h1 : 3 ^ (2 + 1 - 1) = 9 := by norm_num
      have h2 : 3 ^ (1 + 1 - 2) = 1 := by norm_num
      rw [h1, h2]
      exact AddEquiv.prodUnique)
  have hfalse := h2ModelZp_ge_gt_paper_claim_false hodd hηr hadm hηq hβq'
  rw [hq'] at hfalse
  exact ⟨hodd, hηr, hadm, hηq, hβq', ⟨hcyc⟩, hfalse⟩

end Papers.arxiv_2606_05520
