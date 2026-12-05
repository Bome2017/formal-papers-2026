module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Nine-distance theorem and
   growth of best-approximation denominators", arXiv:2608.01443,
   https://arxiv.org/abs/2608.01443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01443.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.SumFree
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Sum-Free Sets in Binary Vector Spaces and Exponential Growth of Best Denominators

Formalization of Section 3 of Nikita Shulga, *Nine-distance theorem and growth of
best-approximation denominators* (`arXiv:2608.01443`):

- `card_le_two_pow_sub_one_of_no_three_zero_sum` and
  `eq_coset_codim_one_of_no_three_zero_sum_card_eq` (`lem:sum-free`): sharp half-space bound
  $|A| \le 2^{m - 1}$ and nonzero-coset rigidity for subsets
  $A \subset \mathbb{F}_2^m \setminus \{0\}$ with no three distinct elements summing to zero.
- `norm_sq_four_sign` (`lem:four-sign`): four-sign norm-squared identity in real inner-product
  spaces.
- `bestDen_growth`, `bestDen_refined_growth`, `bestDen_add_two_pow_ge_add`, and
  `two_mul_bestDenVal_lt_add_two_pow` (`thm:growth`, `eq:pairing-recurrence`,
  `eq:refined-growth`): the $2^d$-step best-denominator recurrence and pairing alternative.
- `exists_pos_mul_pow_le_bestDenVal_dim_one`, `exists_pos_mul_pow_le_bestDenVal_dim_ge_two`,
  `eventually_lt_bestDen_rpow`, and `liminf_bestDen_rpow_ge` (`cor:growth-rate`): exponential
  lower bounds and $\liminf$ growth rate $(1 + \sqrt{5})/2$ for $d = 1$ and $2^{1 / (2^d - 1)}$
  for $d \ge 2$.

## Main declarations

- `card_le_two_pow_sub_one_of_no_three_zero_sum`,
  `eq_coset_codim_one_of_no_three_zero_sum_card_eq` (`lem:sum-free`)
- `norm_sq_four_sign` (`lem:four-sign`)
- `bestDen_growth`, `bestDen_refined_growth`, `bestDen_add_two_pow_ge_add`,
  `two_mul_bestDenVal_lt_add_two_pow` (`thm:growth`, `eq:pairing-recurrence`,
  `eq:refined-growth`)
- `exists_pos_mul_pow_le_bestDenVal_dim_one`, `exists_pos_mul_pow_le_bestDenVal_dim_ge_two`,
  `eventually_lt_bestDen_rpow`, `liminf_bestDen_rpow_ge` (`cor:growth-rate`)

## Source correspondence

- `9distancesShulga.tex`:
  - Section 3 (`lem:sum-free`, `lem:four-sign`, `thm:growth`, `eq:pairing-recurrence`,
    `eq:refined-growth`, `cor:growth-rate`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01443

open Metric Module Set Submodule
open scoped RealInnerProductSpace

section SumFreeBinary

private lemma zmod2_add_self {m : ℕ} (x : Fin m → ZMod 2) : x + x = 0 := by
  ext i
  exact (by decide : ∀ c : ZMod 2, c + c = 0) (x i)

private lemma zmod2_neg_eq {m : ℕ} (x : Fin m → ZMod 2) : -x = x := by
  ext i
  exact (by decide : ∀ c : ZMod 2, -c = c) (x i)

private lemma isSumFree_of_no_three_zero_sum {m : ℕ} {A : Finset (Fin m → ZMod 2)}
    (h0 : (0 : Fin m → ZMod 2) ∉ A)
    (h3 : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0) :
    Set.IsSumFree (A : Set (Fin m → ZMod 2)) := by
  intro x hx y hy hxy
  have hxy' : x ≠ y := by
    rintro rfl
    rw [zmod2_add_self] at hxy
    exact h0 hxy
  have hyxy : y ≠ x + y := by
    intro h
    have hx0 : x = 0 := by
      have := congrArg (· - y) h
      simpa using this.symm
    exact h0 (hx0 ▸ hx)
  have hxxy : x ≠ x + y := by
    intro h
    have hy0 : y = 0 := by
      have := congrArg (· - x) h
      simpa using this.symm
    exact h0 (hy0 ▸ hy)
  exact h3 x hx y hy (x + y) hxy hxy' hyxy hxxy (zmod2_add_self (x + y))

private lemma fintype_card_fin_zmod2 (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  simp [ZMod.card]

private lemma quotient_eq_of_index_two {m : ℕ} {H : AddSubgroup (Fin m → ZMod 2)}
    (hidx : H.index = 2) {a x : Fin m → ZMod 2} (ha : a ∉ H) (hx : x ∉ H) :
    x - a ∈ H := by
  classical
  have hqcard : Fintype.card ((Fin m → ZMod 2) ⧸ H) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← H.index_eq_card, hidx]
  have hne_zero : ∀ z : Fin m → ZMod 2, z ∉ H →
      (QuotientAddGroup.mk z : (Fin m → ZMod 2) ⧸ H) ≠ 0 := by
    intro z hz h
    have hsub : -z + 0 ∈ H := QuotientAddGroup.eq.mp (by simpa using h)
    exact hz (by simpa using H.neg_mem hsub)
  have ha_ne := hne_zero a ha
  have hx_ne := hne_zero x hx
  have hq_eq : (QuotientAddGroup.mk x : (Fin m → ZMod 2) ⧸ H) = QuotientAddGroup.mk a := by
    by_contra hne
    let S : Finset ((Fin m → ZMod 2) ⧸ H) := {0, QuotientAddGroup.mk x, QuotientAddGroup.mk a}
    have hS_card : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hx_ne.symm, ha_ne.symm]),
        Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    have hS_le : S.card ≤ Fintype.card ((Fin m → ZMod 2) ⧸ H) := Finset.card_le_univ S
    omega
  have hsub : -x + a ∈ H := QuotientAddGroup.eq.mp hq_eq
  simpa [sub_eq_neg_add] using H.neg_mem hsub

/-- A subset of `(Fin m → ZMod 2) \ {0}` with no three distinct elements summing to zero has
cardinality at most `2 ^ (m - 1)` (`lem:sum-free`). -/
theorem card_le_two_pow_sub_one_of_no_three_zero_sum {m : ℕ} (hm : 1 ≤ m)
    {A : Finset (Fin m → ZMod 2)} (h0 : (0 : Fin m → ZMod 2) ∉ A)
    (h3 : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0) :
    A.card ≤ 2 ^ (m - 1) := by
  have hle := Finset.two_mul_card_le_card_of_isSumFree (isSumFree_of_no_three_zero_sum h0 h3)
  rw [fintype_card_fin_zmod2] at hle
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hpow] at hle
  omega

/-- Equality case of `lem:sum-free`: if a subset `A ⊆ (Fin m → ZMod 2) \ {0}` with no three
distinct elements summing to zero has cardinality `2 ^ (m - 1)`, then `A` is a nonzero coset
`{x | x - a ∈ H}` of a codimension-one `ZMod 2`-subspace `H`. -/
theorem eq_coset_codim_one_of_no_three_zero_sum_card_eq {m : ℕ} (hm : 1 ≤ m)
    {A : Finset (Fin m → ZMod 2)} (h0 : (0 : Fin m → ZMod 2) ∉ A)
    (h3 : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0)
    (hcard : A.card = 2 ^ (m - 1)) :
    ∃ (H : Submodule (ZMod 2) (Fin m → ZMod 2)) (a : Fin m → ZMod 2),
      Module.finrank (ZMod 2) H + 1 = m ∧ a ∉ H ∧
        (A : Set (Fin m → ZMod 2)) = {x | x - a ∈ H} := by
  classical
  have hsf := isSumFree_of_no_three_zero_sum h0 h3
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hcard2 : 2 * A.card = Fintype.card (Fin m → ZMod 2) := by
    rw [hcard, fintype_card_fin_zmod2, hpow]
  obtain ⟨H₀, hidx, hcompl⟩ :=
    Finset.isSumFree_and_two_mul_card_eq_card_iff.mp ⟨hsf, hcard2⟩
  let H : Submodule (ZMod 2) (Fin m → ZMod 2) :=
    { carrier := H₀
      add_mem' := H₀.add_mem
      zero_mem' := H₀.zero_mem
      smul_mem' := fun c x hx ↦ by
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
        · simp [H₀.zero_mem]
        · simpa using hx }
  have hrank : Module.finrank (ZMod 2) H + 1 = m := by
    have hmul := H₀.card_mul_index
    have hH_card : Nat.card H₀ = 2 ^ Module.finrank (ZMod 2) H := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := H)
      rw [ZMod.card, ← Nat.card_eq_fintype_card] at hc
      exact hc
    rw [hH_card, hidx, Nat.card_eq_fintype_card, fintype_card_fin_zmod2, ← pow_succ] at hmul
    exact Nat.pow_right_injective (by norm_num) hmul
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  obtain ⟨a, haA⟩ := hAne
  have haH : a ∉ H := by
    have hmem : a ∈ (A : Set (Fin m → ZMod 2)) := haA
    rw [hcompl] at hmem
    exact hmem
  refine ⟨H, a, hrank, haH, ?_⟩
  ext x
  constructor
  · intro hxA
    have hxH : x ∉ H₀ := by
      have hmem : x ∈ (A : Set (Fin m → ZMod 2)) := hxA
      rw [hcompl] at hmem
      exact hmem
    exact quotient_eq_of_index_two hidx haH hxH
  · intro hxa
    have hxa0 : x - a ∈ H₀ := hxa
    have hxH : x ∉ H₀ := fun hx ↦ haH (by
      have hmem : a ∈ H₀ := by simpa [sub_sub_cancel] using H₀.sub_mem hx hxa0
      exact hmem)
    change x ∈ (A : Set (Fin m → ZMod 2))
    rw [hcompl]
    exact hxH

end SumFreeBinary

section FourSignIdentity

/-- Four-sign norm-squared identity in a real inner-product space (`lem:four-sign`). -/
theorem norm_sq_four_sign {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b c : V) :
    ‖a + b - c‖ ^ 2 + ‖a - b + c‖ ^ 2 + ‖-a + b + c‖ ^ 2 + ‖a + b + c‖ ^ 2 =
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 := parallelogram_law_with_norm ℝ (a + b) c
  have h2 := parallelogram_law_with_norm ℝ (a - b) c
  have h3 := parallelogram_law_with_norm ℝ a b
  have hneg : ‖a - b - c‖ = ‖-a + b + c‖ := by
    rw [← norm_neg]
    congr 1
    abel
  rw [hneg] at h2
  linarith

end FourSignIdentity

section BestDenGrowth

private lemma bestDenVal_pos_of_isSome {V : Type*} [NormedAddCommGroup V]
    (L : Submodule ℤ V) (α : V) {i k : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hdef : (bestDen L α k).isSome) : 1 ≤ bestDenVal L α i := by
  have hi_some := bestDen_isSome_of_le hi1 hik hdef
  exact one_le_of_bestDen_eq_some hi1 ((bestDen_eq_some_bestDenVal_iff L α i).mpr hi_some)

private lemma bestDenVal_strictMono_of_isSome {V : Type*} [NormedAddCommGroup V]
    (L : Submodule ℤ V) (α : V) {i j k : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k)
    (hdef : (bestDen L α k).isSome) : bestDenVal L α i < bestDenVal L α j := by
  have hi_some := bestDen_isSome_of_le hi1 (hij.le.trans hjk) hdef
  have hj_some := bestDen_isSome_of_le (by omega : 1 ≤ j) hjk hdef
  exact bestDen_lt_of_lt hi1 hij
    ((bestDen_eq_some_bestDenVal_iff L α i).mpr hi_some)
    ((bestDen_eq_some_bestDenVal_iff L α j).mpr hj_some)

private lemma bestDenVal_mono_of_isSome {V : Type*} [NormedAddCommGroup V]
    (L : Submodule ℤ V) (α : V) {i j k : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hdef : (bestDen L α k).isSome) : bestDenVal L α i ≤ bestDenVal L α j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (bestDenVal_strictMono_of_isSome L α hi1 hlt hjk hdef).le

private lemma bestDenErr_strictAnti_of_isSome {V : Type*} [NormedAddCommGroup V]
    (L : Submodule ℤ V) (α : V) {i j k : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k)
    (hdef : (bestDen L α k).isSome) : bestDenErr L α j < bestDenErr L α i := by
  have hi_some := bestDen_isSome_of_le hi1 (hij.le.trans hjk) hdef
  have hj_some := bestDen_isSome_of_le (by omega : 1 ≤ j) hjk hdef
  rw [bestDenErr_def, bestDenErr_def]
  exact approxErr_bestDen_gt_of_lt hi1 hij
    ((bestDen_eq_some_bestDenVal_iff L α i).mpr hi_some)
    ((bestDen_eq_some_bestDenVal_iff L α j).mpr hj_some)

private lemma bestDenErr_le_approxErr_of_lt_succ {V : Type*} [NormedAddCommGroup V]
    (L : Submodule ℤ V) (α : V) {n q : ℕ} (hn1 : 1 ≤ n)
    (hdef : (bestDen L α (n + 1)).isSome) (hq1 : 1 ≤ q) (hqlt : q < bestDenVal L α (n + 1)) :
    bestDenErr L α n ≤ approxErr L α q := by
  have hn_some := bestDen_isSome_pred hn1 hdef
  have hqn : bestDen L α n = some (bestDenVal L α n) :=
    (bestDen_eq_some_bestDenVal_iff L α n).mpr hn_some
  have hqn1 : bestDen L α (n + 1) = some (bestDenVal L α (n + 1)) :=
    (bestDen_eq_some_bestDenVal_iff L α (n + 1)).mpr hdef
  rcases lt_trichotomy q (bestDenVal L α n) with hlt | rfl | hgt
  · exact (bestDenErr_lt_approxErr hn_some hq1 hlt).le
  · rw [bestDenErr_def]
  · exact (bestDen_succ_spec hn1 hqn hqn1).2.2 q hgt hqlt

private noncomputable def coordMod2 {V : Type*} [AddCommGroup V] (L : Submodule ℤ V)
    {d : ℕ} (b : Basis (Fin d) ℤ L) : ℤ × L →+ (Fin (d + 1) → ZMod 2) where
  toFun qp := Fin.cons (qp.1 : ZMod 2) (fun j ↦ (b.repr qp.2 j : ZMod 2))
  map_zero' := by
    ext k
    refine Fin.cases ?_ ?_ k <;> simp
  map_add' x y := by
    ext k
    refine Fin.cases ?_ ?_ k <;> simp

private lemma approxErr_half_le_of_coordMod2_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : Submodule ℤ V) (α : V) {d : ℕ} (b : Basis (Fin d) ℤ L)
    {q : ℤ} {p : L} (hq : q ≠ 0) (hmod : coordMod2 L b (q, p) = 0) :
    ∃ t : ℕ, 1 ≤ t ∧ 2 * t = q.natAbs ∧ 2 * approxErr L α t ≤ ‖q • α - (p : V)‖ := by
  have hq_mod : (q : ZMod 2) = 0 := by
    simpa [coordMod2] using congrFun hmod 0
  obtain ⟨q', hq'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hq_mod
  have hp_dvd : ∀ j : Fin d, (2 : ℤ) ∣ b.repr p j := fun j ↦ by
    have hj : (b.repr p j : ZMod 2) = 0 := by
      simpa [coordMod2] using congrFun hmod j.succ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (b.repr p j) 2).mp hj
  choose c hc using hp_dvd
  let p' : L := ∑ j : Fin d, c j • b j
  have hp' : (2 : ℤ) • p' = p := by
    calc (2 : ℤ) • p' = ∑ j : Fin d, (2 : ℤ) • (c j • b j) := by
          simp [p', Finset.smul_sum]
      _ = ∑ j : Fin d, b.repr p j • b j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, ← hc j]
      _ = p := b.sum_repr p
  have hq'_ne : q' ≠ 0 := fun h ↦ hq (by simp [hq', h])
  refine ⟨q'.natAbs, Int.natAbs_pos.mpr hq'_ne, ?_, ?_⟩
  · rw [hq', Int.natAbs_mul]; rfl
  · have hvec : q • α - (p : V) = (2 : ℝ) • (q' • α - (p' : V)) := by
      have hp'_coe : (p : V) = ((2 : ℕ) : ℤ) • (p' : V) := by
        simpa using congrArg Subtype.val hp'.symm
      rw [hq', hp'_coe, mul_zsmul, ← smul_sub, ← Int.cast_smul_eq_zsmul ℝ ((2 : ℕ) : ℤ)]
      norm_num
    have hnorm : ‖q • α - (p : V)‖ = 2 * ‖q' • α - (p' : V)‖ := by
      rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have herr := approxErr_natAbs_le L α q' (L.neg_mem p'.2)
    rw [← sub_eq_add_neg] at herr
    linarith

private lemma false_of_coordMod2_eq_zero_single {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : Submodule ℤ V) (α : V) {d : ℕ} (b : Basis (Fin d) ℤ L)
    {Q_i Q_1 : ℕ} {P_i : L} {r_i R : ℝ}
    (hQi_pos : 0 < Q_i) (hQi_lt : Q_i < 2 * Q_1)
    (hri_def : r_i = ‖(Q_i : ℤ) • α - (P_i : V)‖)
    (hri_lt : r_i < 2 * R)
    (hmod : coordMod2 L b (Q_i, P_i) = 0)
    (hbelow1 : ∀ q, 1 ≤ q → q < Q_1 → R ≤ approxErr L α q) : False := by
  obtain ⟨t, ht1, ht_eq, ht_err⟩ :=
    approxErr_half_le_of_coordMod2_eq_zero L α b (by omega : (Q_i : ℤ) ≠ 0) hmod
  have ht_lt : t < Q_1 := by omega
  have hR_le := hbelow1 t ht1 ht_lt
  rw [← hri_def] at ht_err
  linarith

private lemma false_of_coordMod2_pair_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : Submodule ℤ V) (α : V) {d : ℕ} (b : Basis (Fin d) ℤ L)
    {Q_i Q_j Q_1 : ℕ} {P_i P_j : L} {r_i r_j R : ℝ}
    (hQij : Q_i < Q_j) (hQj_lt : Q_j < 2 * Q_1)
    (hri_def : r_i = ‖(Q_i : ℤ) • α - (P_i : V)‖)
    (hrj_def : r_j = ‖(Q_j : ℤ) • α - (P_j : V)‖)
    (hri_le : r_i ≤ R) (hrj_lt : r_j < R)
    (heq : coordMod2 L b (Q_i, P_i) = coordMod2 L b (Q_j, P_j))
    (hbelow1 : ∀ q, 1 ≤ q → q < Q_1 → R ≤ approxErr L α q) : False := by
  have hmod : coordMod2 L b ((Q_j : ℤ) - Q_i, P_j - P_i) = 0 := by
    rw [show ((Q_j : ℤ) - Q_i, P_j - P_i) = ((Q_j : ℤ), P_j) - ((Q_i : ℤ), P_i) by rfl,
      map_sub, sub_eq_zero]
    exact heq.symm
  obtain ⟨t, ht1, ht_eq, ht_err⟩ :=
    approxErr_half_le_of_coordMod2_eq_zero L α b (by omega) hmod
  have ht_lt : t < Q_1 := by omega
  have hR_le := hbelow1 t ht1 ht_lt
  have htri : ‖((Q_j : ℤ) - Q_i) • α - ((P_j - P_i : L) : V)‖ ≤ r_j + r_i := by
    have hv : ((Q_j : ℤ) - Q_i) • α - ((P_j - P_i : L) : V) =
        ((Q_j : ℤ) • α - (P_j : V)) - ((Q_i : ℤ) • α - (P_i : V)) := by
      simp only [AddSubgroupClass.coe_sub, sub_zsmul]
      abel
    rw [hv]
    refine (norm_sub_le _ _).trans ?_
    rw [← hrj_def, ← hri_def]
  linarith

private lemma false_of_coordMod2_triple_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (L : Submodule ℤ V) (α : V) {d : ℕ} (b : Basis (Fin d) ℤ L)
    {Q_a Q_j Q_k Q_1 : ℕ} {P_a P_j P_k : L} {r_a r_j r_k R : ℝ}
    (hra_def : r_a = ‖(Q_a : ℤ) • α - (P_a : V)‖)
    (hrj_def : r_j = ‖(Q_j : ℤ) • α - (P_j : V)‖)
    (hrk_def : r_k = ‖(Q_k : ℤ) • α - (P_k : V)‖)
    (hra_le : r_a ≤ R) (hrj_lt : r_j < R)
    (h1_ne : (Q_a : ℤ) + (Q_j : ℤ) - (Q_k : ℤ) ≠ 0)
    (h1_bd : ((Q_a : ℤ) + (Q_j : ℤ) - (Q_k : ℤ)).natAbs < 2 * Q_1)
    (h2_pos : 0 < (Q_a : ℤ) - (Q_j : ℤ) + (Q_k : ℤ))
    (h2_bd : (Q_a : ℤ) - (Q_j : ℤ) + (Q_k : ℤ) < 2 * (Q_1 : ℤ))
    (h3_pos : 0 < -(Q_a : ℤ) + (Q_j : ℤ) + (Q_k : ℤ))
    (hsum : coordMod2 L b (Q_a, P_a) + coordMod2 L b (Q_j, P_j) +
      coordMod2 L b (Q_k, P_k) = 0)
    (hbelow1 : ∀ q, 1 ≤ q → q < Q_1 → R ≤ approxErr L α q)
    (hbelowk : ∀ q, 1 ≤ q → q < Q_k → r_k < approxErr L α q) : False := by
  let xa : V := (Q_a : ℤ) • α - (P_a : V)
  let xj : V := (Q_j : ℤ) • α - (P_j : V)
  let xk : V := (Q_k : ℤ) • α - (P_k : V)
  have hmod1 : coordMod2 L b ((Q_a : ℤ) + Q_j - Q_k, P_a + P_j - P_k) = 0 := by
    rw [show ((Q_a : ℤ) + Q_j - Q_k, P_a + P_j - P_k) =
      ((Q_a : ℤ), P_a) + ((Q_j : ℤ), P_j) - ((Q_k : ℤ), P_k) by rfl,
      map_sub, map_add, sub_eq_add_neg, zmod2_neg_eq]
    exact hsum
  have hmod2 : coordMod2 L b ((Q_a : ℤ) - Q_j + Q_k, P_a - P_j + P_k) = 0 := by
    rw [show ((Q_a : ℤ) - Q_j + Q_k, P_a - P_j + P_k) =
      ((Q_a : ℤ), P_a) - ((Q_j : ℤ), P_j) + ((Q_k : ℤ), P_k) by rfl,
      map_add, map_sub, sub_eq_add_neg, zmod2_neg_eq]
    exact hsum
  have hmod3 : coordMod2 L b (-(Q_a : ℤ) + Q_j + Q_k, -P_a + P_j + P_k) = 0 := by
    rw [show (-(Q_a : ℤ) + Q_j + Q_k, -P_a + P_j + P_k) =
      -((Q_a : ℤ), P_a) + ((Q_j : ℤ), P_j) + ((Q_k : ℤ), P_k) by rfl,
      map_add, map_add, map_neg, zmod2_neg_eq]
    exact hsum
  obtain ⟨t1, ht1_ge, ht1_eq, ht1_err⟩ :=
    approxErr_half_le_of_coordMod2_eq_zero L α b h1_ne hmod1
  obtain ⟨t2, ht2_ge, ht2_eq, ht2_err⟩ :=
    approxErr_half_le_of_coordMod2_eq_zero L α b h2_pos.ne' hmod2
  obtain ⟨t3, ht3_ge, ht3_eq, ht3_err⟩ :=
    approxErr_half_le_of_coordMod2_eq_zero L α b h3_pos.ne' hmod3
  have ht1_lt : t1 < Q_1 := by omega
  have ht2_lt : t2 < Q_1 := by
    have : ((Q_a : ℤ) - Q_j + Q_k).natAbs < 2 * Q_1 := by omega
    omega
  have ht3_lt : t3 < Q_k := by
    have : (-(Q_a : ℤ) + Q_j + Q_k).natAbs < 2 * Q_k := by omega
    omega
  have hx1_eq : ((Q_a : ℤ) + Q_j - Q_k) • α - ((P_a + P_j - P_k : L) : V) = xa + xj - xk := by
    simp only [xa, xj, xk, AddSubgroupClass.coe_sub, Submodule.coe_add, sub_zsmul, add_zsmul]
    abel
  have hx2_eq : ((Q_a : ℤ) - Q_j + Q_k) • α - ((P_a - P_j + P_k : L) : V) = xa - xj + xk := by
    simp only [xa, xj, xk, Submodule.coe_add, AddSubgroupClass.coe_sub, add_zsmul, sub_zsmul]
    abel
  have hx3_eq : (-(Q_a : ℤ) + Q_j + Q_k) • α - ((-P_a + P_j + P_k : L) : V) = -xa + xj + xk := by
    simp only [xa, xj, xk, Submodule.coe_add, Submodule.coe_neg, add_zsmul, neg_zsmul]
    abel
  have hnorm1 : 2 * R ≤ ‖xa + xj - xk‖ := by
    rw [← hx1_eq]
    exact le_trans (by linarith [hbelow1 t1 ht1_ge ht1_lt]) ht1_err
  have hnorm2 : 2 * R ≤ ‖xa - xj + xk‖ := by
    rw [← hx2_eq]
    exact le_trans (by linarith [hbelow1 t2 ht2_ge ht2_lt]) ht2_err
  have hnorm3 : 2 * r_k < ‖-xa + xj + xk‖ := by
    rw [← hx3_eq]
    exact lt_of_lt_of_le (by linarith [hbelowk t3 ht3_ge ht3_lt]) ht3_err
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg xj) (hrj_def ▸ hrj_lt)
  have hrk_nn : 0 ≤ r_k := hrk_def ▸ norm_nonneg _
  have hsq1 : 4 * R ^ 2 ≤ ‖xa + xj - xk‖ ^ 2 := by nlinarith
  have hsq2 : 4 * R ^ 2 ≤ ‖xa - xj + xk‖ ^ 2 := by nlinarith
  have hsq3 : 4 * r_k ^ 2 < ‖-xa + xj + xk‖ ^ 2 := by nlinarith
  have h4 := norm_sq_four_sign xa xj xk
  rw [← hra_def, ← hrj_def, ← hrk_def] at h4
  have hra2 : r_a ^ 2 ≤ R ^ 2 := by
    have hra_nn : 0 ≤ r_a := hra_def ▸ norm_nonneg _
    nlinarith
  have hrj2 : r_j ^ 2 < R ^ 2 := by
    have hrj_nn : 0 ≤ r_j := hrj_def ▸ norm_nonneg _
    nlinarith
  have hD_nn : 0 ≤ ‖xa + xj + xk‖ ^ 2 := sq_nonneg _
  linarith

private lemma mem_codim_one_submodule_of_not_mem_coset {d : ℕ}
    (H : Submodule (ZMod 2) (Fin (d + 1) → ZMod 2)) {a x : Fin (d + 1) → ZMod 2}
    (hrank : Module.finrank (ZMod 2) H + 1 = d + 1) (haH : a ∉ H)
    (hx_not : ¬ x - a ∈ H) : x ∈ H := by
  classical
  by_contra hxH
  have hidxH : H.toAddSubgroup.index = 2 := by
    have hmul := H.toAddSubgroup.card_mul_index
    have hH_card : Nat.card H.toAddSubgroup = 2 ^ d := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := H)
      have hfin : Module.finrank (ZMod 2) H = d := by omega
      rw [ZMod.card, hfin, ← Nat.card_eq_fintype_card] at hc
      exact hc
    rw [hH_card, Nat.card_eq_fintype_card, fintype_card_fin_zmod2] at hmul
    have hpow : 2 ^ d * H.toAddSubgroup.index = 2 ^ d * 2 := by
      simpa [pow_succ] using hmul
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hpow
  exact hx_not (quotient_eq_of_index_two hidxH haH hxH)

private lemma pair_partition_of_involution (S : Finset ℕ) (f : ℕ → ℕ)
    (hf_mem : ∀ i ∈ S, f i ∈ S) (hf_ne : ∀ i ∈ S, f i ≠ i)
    (hf_invol : ∀ i ∈ S, f (f i) = i) :
    let P : Finset (Finset ℕ) := S.image (fun i ↦ ({i, f i} : Finset ℕ))
    (∀ s ∈ P, s.card = 2) ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      P.biUnion id = S ∧ ∀ j k : ℕ, j < k → ({j, k} : Finset ℕ) ∈ P → k = f j := by
  intro P
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    exact Finset.card_pair (hf_ne i hi).symm
  · intro s₁ hs₁ s₂ hs₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hs₁ hs₂
    obtain ⟨i₁, hi₁, rfl⟩ := hs₁
    obtain ⟨i₂, hi₂, rfl⟩ := hs₂
    have hdis : Disjoint ({i₁, f i₁} : Finset ℕ) ({i₂, f i₂} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      apply hne
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · rw [h]
      · rw [h, hf_invol i₂ hi₂, Finset.pair_comm]
      · rw [← h, hf_invol i₁ hi₁, Finset.pair_comm]
      · have heq : i₁ = i₂ := by
          calc i₁ = f (f i₁) := (hf_invol i₁ hi₁).symm
            _ = f (f i₂) := by rw [h]
            _ = i₂ := hf_invol i₂ hi₂
        rw [heq]
    exact hdis
  · ext x
    simp only [P, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨s, ⟨i, hi, rfl⟩, hxs⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
      rcases hxs with rfl | rfl
      · exact hi
      · exact hf_mem i hi
    · intro hx
      exact ⟨{x, f x}, ⟨x, hx, rfl⟩, Finset.mem_insert_self _ _⟩
  · intro j k hjk hjkP
    rw [Finset.mem_image] at hjkP
    obtain ⟨i, hi, hpair⟩ := hjkP
    have hj_in : j ∈ ({i, f i} : Finset ℕ) := hpair ▸ Finset.mem_insert_self j {k}
    have hk_in : k ∈ ({i, f i} : Finset ℕ) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in hk_in
    rcases hj_in with rfl | rfl <;> rcases hk_in with h | h
    · omega
    · exact h
    · subst h; exact (hf_invol k hi).symm
    · omega

private lemma image_no_three_zero_sum_of_ordered {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset ℕ) (b : ℕ → G)
    (hord : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → b i + b j + b k ≠ 0) :
    ∀ x ∈ S.image b, ∀ y ∈ S.image b, ∀ z ∈ S.image b,
      x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0 := by
  intro x hx y hy z hz hxy hyz hxz hsum
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  have hij : i ≠ j := fun h ↦ hxy (congrArg b h)
  have hjk : j ≠ k := fun h ↦ hyz (congrArg b h)
  have hik : i ≠ k := fun h ↦ hxz (congrArg b h)
  rcases lt_trichotomy i j with hij_lt | hij_eq | hij_gt
  · rcases lt_trichotomy j k with hjk_lt | hjk_eq | hjk_gt
    · exact hord i hi j hj k hk hij_lt hjk_lt hsum
    · exact hjk hjk_eq
    · rcases lt_trichotomy i k with hik_lt | hik_eq | hik_gt
      · exact hord i hi k hk j hj hik_lt hjk_gt (by abel_nf at hsum ⊢; exact hsum)
      · exact hik hik_eq
      · exact hord k hk i hi j hj hik_gt hij_lt (by abel_nf at hsum ⊢; exact hsum)
  · exact hij hij_eq
  · rcases lt_trichotomy i k with hik_lt | hik_eq | hik_gt
    · exact hord j hj i hi k hk hij_gt hik_lt (by abel_nf at hsum ⊢; exact hsum)
    · exact hik hik_eq
    · rcases lt_trichotomy j k with hjk_lt | hjk_eq | hjk_gt
      · exact hord j hj k hk i hi hjk_lt hik_gt (by abel_nf at hsum ⊢; exact hsum)
      · exact hjk hjk_eq
      · exact hord k hk j hj i hi hjk_gt hij_gt (by abel_nf at hsum ⊢; exact hsum)

/-- Growth theorem for best simultaneous approximation denominators (`thm:growth`,
`eq:pairing-recurrence`): for `M = 2 ^ d` (where `d = Module.finrank ℝ V ≥ 1`), whenever `q_{n+M}`
is defined (`1 ≤ n`), either `2 * q_{n+1} ≤ q_{n+M}`, or `{1, ..., M}` partitions into disjoint
pairs `{j, k}` (`j < k`) satisfying `q_{n+k} = q_n + q_{n+j}`. -/
theorem bestDen_growth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {n : ℕ} (hn1 : 1 ≤ n)
    (hdef : (bestDen L α (n + 2 ^ Module.finrank ℝ V)).isSome) :
    2 * bestDenVal L α (n + 1) ≤ bestDenVal L α (n + 2 ^ Module.finrank ℝ V) ∨
      ∃ P : Finset (Finset ℕ), (∀ s ∈ P, s.card = 2) ∧
        (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        P.biUnion id = Finset.Icc 1 (2 ^ Module.finrank ℝ V) ∧
        ∀ j k : ℕ, j < k → ({j, k} : Finset ℕ) ∈ P →
          bestDenVal L α (n + k) = bestDenVal L α n + bestDenVal L α (n + j) := by
  classical
  let d : ℕ := Module.finrank ℝ V
  let M : ℕ := 2 ^ d
  have hdefM : (bestDen L α (n + M)).isSome := hdef
  let Q : ℕ → ℕ := fun i ↦ bestDenVal L α (n + i)
  change 2 * Q 1 ≤ Q M ∨
    ∃ P : Finset (Finset ℕ), (∀ s ∈ P, s.card = 2) ∧
      (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = Finset.Icc 1 M ∧
      ∀ j k : ℕ, j < k → ({j, k} : Finset ℕ) ∈ P → Q k = Q 0 + Q j
  by_cases halt : 2 * Q 1 ≤ Q M
  · exact Or.inl halt
  · right
    have hex : Q M < 2 * Q 1 := Nat.lt_of_not_ge halt
    let r : ℕ → ℝ := fun i ↦ bestDenErr L α (n + i)
    have hM_ge2 : 2 ≤ M := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      simpa [M, d] using this
    have hQ_pos : ∀ i ≤ M, 1 ≤ Q i := fun i hi ↦
      bestDenVal_pos_of_isSome L α (by omega) (by omega) hdefM
    have hQ_lt : ∀ {i j}, i < j → j ≤ M → Q i < Q j := fun hij hj ↦
      bestDenVal_strictMono_of_isSome L α (by omega) (by omega) (by omega) hdefM
    have hr_lt : ∀ {i j}, i < j → j ≤ M → r j < r i := fun hij hj ↦
      bestDenErr_strictAnti_of_isSome L α (by omega) (by omega) (by omega) hdefM
    have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ approxErr_nonneg L α (Q i)
    have hbelow1 : ∀ q, 1 ≤ q → q < Q 1 → r 0 ≤ approxErr L α q := fun q hq1 hqlt ↦
      bestDenErr_le_approxErr_of_lt_succ L α hn1
        (bestDen_isSome_of_le (by omega) (by omega) hdefM) hq1 hqlt
    have hbelowk : ∀ k ≤ M, ∀ q, 1 ≤ q → q < Q k → r k < approxErr L α q := fun k hk q hq1 hqlt ↦
      bestDenErr_lt_approxErr (bestDen_isSome_of_le (by omega) (by omega) hdefM) hq1 hqlt
    have hP_ex : ∀ i : ℕ, ∃ p : L, ‖(Q i : ℤ) • α - (p : V)‖ = r i := fun i ↦ by
      obtain ⟨p, hpL, hpeq⟩ := exists_mem_approxErr_eq L α (Q i)
      exact ⟨⟨p, hpL⟩, hpeq⟩
    choose P hP using hP_ex
    have : Module.Free ℤ L := ZLattice.module_free ℝ L
    let basisL : Basis (Fin d) ℤ L :=
      (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
        (by rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, Fintype.card_fin]))
    let b : ℕ → (Fin (d + 1) → ZMod 2) := fun i ↦ coordMod2 L basisL (Q i, P i)
    let S : Finset ℕ := Finset.Icc 1 M
    let A : Finset (Fin (d + 1) → ZMod 2) := S.image b
    have hR_pos : 0 < r 0 :=
      lt_of_le_of_lt (hr_nn 1) (hr_lt (by omega : 0 < 1) (by omega : 1 ≤ M))
    have hQi_lt2 : ∀ i ≤ M, Q i < 2 * Q 1 := fun i hi ↦ by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hex
      · exact (hQ_lt hlt le_rfl).trans hex
    have hb_ne_zero : ∀ i ∈ S, b i ≠ 0 := fun i hi hbi ↦ by
      have hi_mem := Finset.mem_Icc.mp hi
      exact false_of_coordMod2_eq_zero_single L α basisL (hQ_pos i hi_mem.2)
        (hQi_lt2 i hi_mem.2) (hP i).symm
        (by linarith [hr_lt (by omega : 0 < i) hi_mem.2, hR_pos]) hbi hbelow1
    have hb_inj : Set.InjOn b S := by
      intro i hi j hj hbij
      by_contra hne
      have hi_mem := Finset.mem_Icc.mp hi
      have hj_mem := Finset.mem_Icc.mp hj
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact false_of_coordMod2_pair_eq L α basisL (hQ_lt hij hj_mem.2) (hQi_lt2 j hj_mem.2)
          (hP i).symm (hP j).symm (hr_lt (by omega : 0 < i) hi_mem.2).le
          (hr_lt (by omega : 0 < j) hj_mem.2) hbij hbelow1
      · exact false_of_coordMod2_pair_eq L α basisL (hQ_lt hji hi_mem.2) (hQi_lt2 i hi_mem.2)
          (hP j).symm (hP i).symm (hr_lt (by omega : 0 < j) hj_mem.2).le
          (hr_lt (by omega : 0 < i) hi_mem.2) hbij.symm hbelow1
    have hA_zero : (0 : Fin (d + 1) → ZMod 2) ∉ A := by
      rintro h0
      obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp h0
      exact hb_ne_zero i hi hbi
    have h_ordered : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k →
        b i + b j + b k = 0 → False := fun i hi j hj k hk hij hjk hsum ↦ by
      have hi_mem := Finset.mem_Icc.mp hi
      have hj_mem := Finset.mem_Icc.mp hj
      have hk_mem := Finset.mem_Icc.mp hk
      have hQi : Q 1 ≤ Q i := by
        rcases eq_or_lt_of_le hi_mem.1 with rfl | hlt
        · exact le_rfl
        · exact (hQ_lt hlt hi_mem.2).le
      have hQj : Q 1 < Q j := hQ_lt (by omega : 1 < j) hj_mem.2
      have hQij : Q i < Q j := hQ_lt hij hj_mem.2
      have hQjk : Q j < Q k := hQ_lt hjk hk_mem.2
      have hQk : Q k < 2 * Q 1 := hQi_lt2 k hk_mem.2
      exact false_of_coordMod2_triple_eq_zero L α basisL
        (hP i).symm (hP j).symm (hP k).symm (hr_lt (by omega : 0 < i) hi_mem.2).le
        (hr_lt (by omega : 0 < j) hj_mem.2) (by omega) (by omega) (by omega) (by omega) (by omega)
        hsum hbelow1 (hbelowk k hk_mem.2)
    have hA_no3 : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0 :=
      image_no_three_zero_sum_of_ordered S b h_ordered
    have hA_card : A.card = 2 ^ d := by
      rw [Finset.card_image_of_injOn hb_inj, Nat.card_Icc]
      omega
    obtain ⟨H, a, hrank, haH, hA_coset⟩ :=
      eq_coset_codim_one_of_no_three_zero_sum_card_eq (by omega : 1 ≤ d + 1)
        hA_zero hA_no3 hA_card
    have hb0_ne : b 0 ≠ 0 := fun hb0 ↦ by
      have hQ0_lt1 : Q 0 < Q 1 := hQ_lt (by omega : 0 < 1) (by omega)
      have hQ1_pos : 1 ≤ Q 1 := hQ_pos 1 (by omega)
      exact false_of_coordMod2_eq_zero_single L α basisL (hQ_pos 0 (by omega))
        (by omega) (hP 0).symm (by linarith) hb0 hbelow1
    have hb0_not_A : b 0 ∉ A := fun hb0A ↦ by
      obtain ⟨i, hi, hbi0⟩ := Finset.mem_image.mp hb0A
      have hi_mem := Finset.mem_Icc.mp hi
      exact false_of_coordMod2_pair_eq L α basisL (hQ_lt (by omega : 0 < i) hi_mem.2)
        (hQi_lt2 i hi_mem.2) (hP 0).symm (hP i).symm le_rfl (hr_lt (by omega : 0 < i) hi_mem.2)
        hbi0.symm hbelow1
    have hb0_mem_H : b 0 ∈ H :=
      mem_codim_one_submodule_of_not_mem_coset H hrank haH
        (fun hmem ↦ hb0_not_A (by change b 0 ∈ (A : Set _); rw [hA_coset]; exact hmem))
    have hpair_ex : ∀ i : ℕ, i ∈ S → ∃ j ∈ S, b j = b i + b 0 := fun i hi ↦ by
      have hiA : b i ∈ (A : Set (Fin (d + 1) → ZMod 2)) := Finset.mem_image_of_mem b hi
      rw [hA_coset] at hiA
      have hadd_A : b i + b 0 ∈ A := by
        change b i + b 0 ∈ (A : Set (Fin (d + 1) → ZMod 2))
        rw [hA_coset]
        change (b i + b 0) - a ∈ H
        rw [show (b i + b 0) - a = (b i - a) + b 0 by abel]
        exact H.add_mem hiA hb0_mem_H
      exact Finset.mem_image.mp hadd_A
    let f : ℕ → ℕ := fun i ↦ if hi : i ∈ S then (hpair_ex i hi).choose else i
    have hf_mem : ∀ i ∈ S, f i ∈ S := fun i hi ↦ by
      dsimp only [f]; split_ifs; exact (hpair_ex i hi).choose_spec.1
    have hf_eq : ∀ i ∈ S, b (f i) = b i + b 0 := fun i hi ↦ by
      dsimp only [f]; split_ifs; exact (hpair_ex i hi).choose_spec.2
    have hf_ne : ∀ i ∈ S, f i ≠ i := fun i hi hfi ↦ hb0_ne (by
      have h := hf_eq i hi
      rw [hfi] at h
      have := congrArg (· - b i) h
      simpa using this.symm)
    have hf_invol : ∀ i ∈ S, f (f i) = i := fun i hi ↦ by
      have hfi_mem := hf_mem i hi
      have h1 := hf_eq (f i) hfi_mem
      rw [hf_eq i hi, add_assoc, zmod2_add_self (b 0), add_zero] at h1
      exact hb_inj (hf_mem (f i) hfi_mem) hi h1
    obtain ⟨hc2, hdisj, hunion, hpair_fn⟩ :=
      pair_partition_of_involution S f hf_mem hf_ne hf_invol
    refine ⟨S.image (fun i ↦ ({i, f i} : Finset ℕ)), hc2, hdisj, hunion, fun j k hjk hjkP ↦ ?_⟩
    have hbk : b k = b 0 + b j := by
      rw [hpair_fn j k hjk hjkP]
      have hjS : j ∈ S := by
        rw [← hunion]
        exact Finset.mem_biUnion.mpr ⟨{j, k}, hjkP, Finset.mem_insert_self j {k}⟩
      rw [hf_eq j hjS]
      exact add_comm (b j) (b 0)
    have hjS : j ∈ S := by
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨{j, k}, hjkP, Finset.mem_insert_self j {k}⟩
    have hkS : k ∈ S := by
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨{j, k}, hjkP, by simp⟩
    have hj_mem := Finset.mem_Icc.mp hjS
    have hk_mem := Finset.mem_Icc.mp hkS
    by_contra hQne
    have hQ0_pos : 1 ≤ Q 0 := hQ_pos 0 (by omega)
    have hQ0_lt1 : Q 0 < Q 1 := hQ_lt (by omega : 0 < 1) (by omega : 1 ≤ M)
    have hQ1_le_j : Q 1 ≤ Q j := by
      rcases eq_or_lt_of_le hj_mem.1 with rfl | hlt
      · exact le_rfl
      · exact (hQ_lt hlt hj_mem.2).le
    have hQ0_lt_j : Q 0 < Q j := hQ_lt (by omega : 0 < j) hj_mem.2
    have hQjk : Q j < Q k := hQ_lt hjk hk_mem.2
    have hQk_lt : Q k < 2 * Q 1 := hQi_lt2 k hk_mem.2
    have hsum : b 0 + b j + b k = 0 := by rw [← hbk, zmod2_add_self]
    exact false_of_coordMod2_triple_eq_zero L α basisL
      (hP 0).symm (hP j).symm (hP k).symm le_rfl (hr_lt (by omega : 0 < j) hj_mem.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hsum hbelow1 (hbelowk k hk_mem.2)

private lemma pair_eq_min_max {p : Finset ℕ} (hp : p.card = 2) :
    let hne : p.Nonempty := Finset.card_pos.mp (by omega)
    p.min' hne < p.max' hne ∧ p = {p.min' hne, p.max' hne} := by
  intro hne
  let j := p.min' hne
  let k := p.max' hne
  have hj_lt_k : j < k := by
    rcases eq_or_lt_of_le (Finset.min'_le p k (Finset.max'_mem p hne)) with heq | hlt
    · exfalso
      have hcard1 : p.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        have := Finset.min'_le p a ha; have := Finset.le_max' p a ha
        have := Finset.min'_le p b hb; have := Finset.le_max' p b hb
        omega
      omega
    · exact hlt
  refine ⟨hj_lt_k, Finset.eq_of_subset_of_card_le ?_ (by rw [hp, Finset.card_pair hj_lt_k.ne])⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases eq_or_lt_of_le (Finset.min'_le p x hx) with h1 | h1
  · exact Or.inl h1.symm
  · rcases eq_or_lt_of_le (Finset.le_max' p x hx) with h2 | h2
    · exact Or.inr h2
    · exfalso
      have h1' : j < x := h1
      have h2' : x < k := h2
      have hsub : ({j, x, k} : Finset ℕ) ⊆ p := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.min'_mem p hne
        · exact hx
        · exact Finset.max'_mem p hne
      have h3 : ({j, x, k} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h1'.ne, hj_lt_k.ne]),
          Finset.card_insert_of_notMem (by simp [h2'.ne]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      rw [h3, hp] at hle
      omega

private lemma pair_partition_smaller_card {M M2 : ℕ} (hM_eq : M = 2 * M2)
    (P : Finset (Finset ℕ)) (hcard : ∀ s ∈ P, s.card = 2)
    (hdisj : (P : Set (Finset ℕ)).PairwiseDisjoint id) (hunion : P.biUnion id = Finset.Icc 1 M)
    [DecidablePred (fun j ↦ ∃ k, j < k ∧ ({j, k} : Finset ℕ) ∈ P)] :
    ((Finset.Icc 1 M).filter (fun j ↦ ∃ k, j < k ∧ ({j, k} : Finset ℕ) ∈ P)).card = M2 := by
  have hP_card : P.card = M2 := by
    have hsum : (P.biUnion id).card = ∑ _p ∈ P, 2 := by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun p hp ↦ hcard p hp
    rw [hunion, Nat.card_Icc, Finset.sum_const, smul_eq_mul] at hsum
    omega
  rw [← hP_card]
  refine (Finset.card_bij
    (fun (p : Finset ℕ) hp ↦ p.min' (Finset.card_pos.mp (by rw [hcard p hp]; omega)))
    ?_ ?_ ?_).symm
  · intro p hp
    have hne : p.Nonempty := Finset.card_pos.mp (by rw [hcard p hp]; omega)
    obtain ⟨hj_lt_k, hp_eq⟩ := pair_eq_min_max (hcard p hp)
    have hj_mem : p.min' hne ∈ Finset.Icc 1 M := by
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.min'_mem p hne⟩
    exact Finset.mem_filter.mpr ⟨hj_mem, p.max' hne, hj_lt_k, hp_eq ▸ hp⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hdis : Disjoint p₁ p₂ := hdisj hp₁ hp₂ hne
    exact (Finset.disjoint_left.mp hdis) (Finset.min'_mem p₁ _) (heq ▸ Finset.min'_mem p₂ _)
  · intro j hj
    obtain ⟨_, k, hjk, hpair⟩ := Finset.mem_filter.mp hj
    refine ⟨{j, k}, hpair, le_antisymm (Finset.min'_le _ j (Finset.mem_insert_self j {k})) ?_⟩
    refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact hjk.le

/-- Refined `2 ^ d`-step growth inequality (`eq:refined-growth` in `thm:growth`). -/
theorem bestDen_refined_growth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {n : ℕ} (hn1 : 1 ≤ n)
    (hdef : (bestDen L α (n + 2 ^ Module.finrank ℝ V)).isSome) :
    min (2 * bestDenVal L α (n + 1))
        (bestDenVal L α n + bestDenVal L α (n + 2 ^ (Module.finrank ℝ V - 1))) ≤
      bestDenVal L α (n + 2 ^ Module.finrank ℝ V) ∧
    bestDenVal L α n + bestDenVal L α (n + 1) ≤
      min (2 * bestDenVal L α (n + 1))
        (bestDenVal L α n + bestDenVal L α (n + 2 ^ (Module.finrank ℝ V - 1))) ∧
    2 * bestDenVal L α n < bestDenVal L α n + bestDenVal L α (n + 1) := by
  classical
  let d : ℕ := Module.finrank ℝ V
  let M : ℕ := 2 ^ d
  let M2 : ℕ := 2 ^ (d - 1)
  have hdefM : (bestDen L α (n + M)).isSome := hdef
  have hd' : 1 ≤ d := hd
  have hM_eq : M = 2 * M2 := by
    change 2 ^ d = 2 * 2 ^ (d - 1)
    rw [← Nat.sub_add_cancel hd', pow_succ', Nat.sub_add_cancel hd']
  have hM2_pos : 1 ≤ M2 := Nat.one_le_pow _ _ (by norm_num)
  have hM2_le : M2 ≤ M := by omega
  have hQ0_lt1 : bestDenVal L α n < bestDenVal L α (n + 1) :=
    bestDenVal_strictMono_of_isSome L α hn1 (by omega) (by omega) hdefM
  have hQ1_le_M2 : bestDenVal L α (n + 1) ≤ bestDenVal L α (n + M2) :=
    bestDenVal_mono_of_isSome L α (by omega) (by omega) (by omega) hdefM
  change min (2 * bestDenVal L α (n + 1)) (bestDenVal L α n + bestDenVal L α (n + M2)) ≤
      bestDenVal L α (n + M) ∧
    bestDenVal L α n + bestDenVal L α (n + 1) ≤
      min (2 * bestDenVal L α (n + 1)) (bestDenVal L α n + bestDenVal L α (n + M2)) ∧
    2 * bestDenVal L α n < bestDenVal L α n + bestDenVal L α (n + 1)
  refine ⟨?_, le_min (by omega) (by omega), by omega⟩
  rcases bestDen_growth hd L α hn1 hdefM with h1 | ⟨P, hcard, hdisj, hunion, hrec⟩
  · exact (min_le_left _ _).trans h1
  · refine (min_le_right _ _).trans ?_
    change P.biUnion id = Finset.Icc 1 M at hunion
    have hM_mem : M ∈ P.biUnion id := by
      rw [hunion, Finset.mem_Icc]
      exact ⟨by omega, le_rfl⟩
    obtain ⟨pM, hpM, hMpM⟩ := Finset.mem_biUnion.mp hM_mem
    obtain ⟨u, v, huv, hpM_eq⟩ := Finset.card_eq_two.mp (hcard pM hpM)
    have hM_eq_uv : M = u ∨ M = v := by simpa [hpM_eq] using hMpM
    have hex_s : ∃ s : ℕ, s < M ∧ pM = {s, M} := by
      rcases hM_eq_uv with rfl | rfl
      · refine ⟨v, ?_, by rw [hpM_eq, Finset.pair_comm]⟩
        have hv_mem : v ∈ Finset.Icc 1 M := by
          rw [← hunion]
          exact Finset.mem_biUnion.mpr ⟨pM, hpM, by rw [hpM_eq]; simp⟩
        exact lt_of_le_of_ne (Finset.mem_Icc.mp hv_mem).2 huv.symm
      · refine ⟨u, ?_, hpM_eq⟩
        have hu_mem : u ∈ Finset.Icc 1 M := by
          rw [← hunion]
          exact Finset.mem_biUnion.mpr ⟨pM, hpM, by rw [hpM_eq]; simp⟩
        exact lt_of_le_of_ne (Finset.mem_Icc.mp hu_mem).2 huv
    obtain ⟨s, hMs, hpM_pair⟩ := hex_s
    have hQM : bestDenVal L α (n + M) = bestDenVal L α n + bestDenVal L α (n + s) :=
      hrec s M hMs (hpM_pair ▸ hpM)
    let smaller : Finset ℕ :=
      (Finset.Icc 1 M).filter (fun j ↦ ∃ k, j < k ∧ ({j, k} : Finset ℕ) ∈ P)
    have hsmaller_card : smaller.card = M2 :=
      pair_partition_smaller_card hM_eq P hcard hdisj hunion
    have hsmaller_sub : smaller ⊆ Finset.Icc 1 s := by
      intro j hj
      obtain ⟨hj_mem, k, hjk, hpair⟩ := Finset.mem_filter.mp hj
      have hk_mem : k ∈ Finset.Icc 1 M := by
        rw [← hunion]
        exact Finset.mem_biUnion.mpr ⟨{j, k}, hpair, by simp⟩
      have hk_le : k ≤ M := (Finset.mem_Icc.mp hk_mem).2
      have hj_le : j ≤ M := (Finset.mem_Icc.mp hj_mem).2
      have hQk_eq : bestDenVal L α (n + k) = bestDenVal L α n + bestDenVal L α (n + j) :=
        hrec j k hjk hpair
      have hQk_le : bestDenVal L α (n + k) ≤ bestDenVal L α (n + M) :=
        bestDenVal_mono_of_isSome L α (by omega) (by omega) (by omega) hdefM
      have hQj_le : bestDenVal L α (n + j) ≤ bestDenVal L α (n + s) := by omega
      have hj_le_s : j ≤ s := by
        by_contra hgt
        have hsj : s < j := lt_of_not_ge hgt
        have hs_mem : s ∈ Finset.Icc 1 M := by
          rw [← hunion]
          exact Finset.mem_biUnion.mpr ⟨pM, hpM, by rw [hpM_pair]; simp⟩
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem).1
        have := bestDenVal_strictMono_of_isSome L α
          (by omega) (by omega : n + s < n + j) (by omega) hdefM
        omega
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj_mem).1, hj_le_s⟩
    have hs_ge_M2 : M2 ≤ s := by
      have hcard_le := Finset.card_le_card hsmaller_sub
      rw [hsmaller_card, Nat.card_Icc] at hcard_le
      omega
    have hQM2_le : bestDenVal L α (n + M2) ≤ bestDenVal L α (n + s) :=
      bestDenVal_mono_of_isSome L α (by omega) (by omega) (by omega) hdefM
    omega

/-- Additive Fibonacci-like lower bound from `thm:growth` (`eq:refined-growth`):
`q_n + q_{n+1} ≤ q_{n + 2 ^ d}`. -/
theorem bestDen_add_two_pow_ge_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {n : ℕ} (hn1 : 1 ≤ n)
    (hdef : (bestDen L α (n + 2 ^ Module.finrank ℝ V)).isSome) :
    bestDenVal L α n + bestDenVal L α (n + 1) ≤ bestDenVal L α (n + 2 ^ Module.finrank ℝ V) :=
  let h := bestDen_refined_growth hd L α hn1 hdef
  h.2.1.trans h.1

/-- Strict doubling lower bound from `thm:growth` (`eq:refined-growth`):
`2 * q_n < q_{n + 2 ^ d}`. -/
theorem two_mul_bestDenVal_lt_add_two_pow {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {n : ℕ} (hn1 : 1 ≤ n)
    (hdef : (bestDen L α (n + 2 ^ Module.finrank ℝ V)).isSome) :
    2 * bestDenVal L α n < bestDenVal L α (n + 2 ^ Module.finrank ℝ V) :=
  let h := bestDen_refined_growth hd L α hn1 hdef
  h.2.2.trans_le (h.2.1.trans h.1)

end BestDenGrowth

section GrowthRate

/-- Exponential lower bound for an infinite sequence of best denominators in dimension `d = 1`
(`cor:growth-rate`): `q_n ≥ c * ((1 + √5) / 2) ^ n` for all `n ≥ 1`. -/
theorem exists_pos_mul_pow_le_bestDenVal_dim_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 1)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V)
    (hinf : ∀ n : ℕ, 1 ≤ n → (bestDen L α n).isSome) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * ((1 + Real.sqrt 5) / 2) ^ n ≤ (bestDenVal L α n : ℝ) := by
  let φ : ℝ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hq1_pos : (0 : ℝ) < bestDenVal L α 1 := by
    exact_mod_cast bestDenVal_pos_of_isSome L α le_rfl le_rfl (hinf 1 le_rfl)
  have hq2_pos : (0 : ℝ) < bestDenVal L α 2 := by
    exact_mod_cast bestDenVal_pos_of_isSome L α (by omega) le_rfl (hinf 2 (by omega))
  let c : ℝ := min ((bestDenVal L α 1 : ℝ) / φ) ((bestDenVal L α 2 : ℝ) / φ ^ 2)
  have hc_pos : 0 < c := lt_min (div_pos hq1_pos hφ_pos) (div_pos hq2_pos (pow_pos hφ_pos 2))
  have hc1 : c * φ ^ 1 ≤ (bestDenVal L α 1 : ℝ) := by
    rw [pow_one]
    exact (le_div_iff₀ hφ_pos).mp (min_le_left _ _)
  have hc2 : c * φ ^ 2 ≤ (bestDenVal L α 2 : ℝ) :=
    (le_div_iff₀ (pow_pos hφ_pos 2)).mp (min_le_right _ _)
  have hpair : ∀ n : ℕ, 1 ≤ n →
      c * φ ^ n ≤ (bestDenVal L α n : ℝ) ∧ c * φ ^ (n + 1) ≤ (bestDenVal L α (n + 1) : ℝ) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => exact ⟨hc1, hc2⟩
    | succ k hk ih =>
        refine ⟨ih.2, ?_⟩
        have hstep := bestDen_add_two_pow_ge_add (by omega : 1 ≤ Module.finrank ℝ V)
          L α hk (hinf (k + 2 ^ Module.finrank ℝ V) (Nat.le_add_right_of_le hk))
        rw [hdim, pow_one] at hstep
        have hstepR : (bestDenVal L α k : ℝ) + bestDenVal L α (k + 1) ≤
            bestDenVal L α (k + 2) := by exact_mod_cast hstep
        have hφ2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
        have hmul : c * φ ^ (k + 2) = c * φ ^ k + c * φ ^ (k + 1) := by
          calc c * φ ^ (k + 2) = c * φ ^ k * φ ^ 2 := by ring
            _ = c * φ ^ k * (φ + 1) := by rw [hφ2]
            _ = c * φ ^ k + c * φ ^ (k + 1) := by ring
        have : k + 1 + 1 = k + 2 := rfl
        rw [this, hmul]
        linarith [ih.1, ih.2]
  exact ⟨c, hc_pos, fun n hn ↦ (hpair n hn).1⟩

private lemma rpow_two_thirds_lt_goldenRatio :
    (2 : ℝ) ^ ((2 : ℝ) / 3) < (1 + Real.sqrt 5) / 2 := by
  have h1 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hφ2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h2 : ((1 + Real.sqrt 5) / 2) ^ (3 : ℕ) = 2 + Real.sqrt 5 := by
    change Real.goldenRatio ^ 3 = 2 + Real.sqrt 5
    calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
      _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [hφ2]
      _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
      _ = 2 * Real.goldenRatio + 1 := by rw [hφ2]; ring
      _ = 2 + Real.sqrt 5 := by simp [Real.goldenRatio]; ring
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) < ((1 + Real.sqrt 5) / 2) ^ (3 : ℕ) := by
    rw [h1, h2]
    linarith
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp hlt3

/-- Exponential lower bound for an infinite sequence of best denominators in dimension `d ≥ 2`
(`cor:growth-rate`): `q_n ≥ c * (2 ^ (1 / (2 ^ d - 1))) ^ n` for all `n ≥ 1`. -/
theorem exists_pos_mul_pow_le_bestDenVal_dim_ge_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : 2 ≤ Module.finrank ℝ V)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V)
    (hinf : ∀ n : ℕ, 1 ≤ n → (bestDen L α n).isSome) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * ((2 : ℝ) ^ (((2 ^ Module.finrank ℝ V - 1 : ℕ) : ℝ)⁻¹)) ^ n ≤
        (bestDenVal L α n : ℝ) := by
  let d : ℕ := Module.finrank ℝ V
  let M : ℕ := 2 ^ d
  let M2 : ℕ := 2 ^ (d - 1)
  let lam : ℝ := (2 : ℝ) ^ (((M - 1 : ℕ) : ℝ)⁻¹)
  have hM_ge4 : 4 ≤ M := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hdim
    simpa [M, d] using this
  have hM2_ge2 : 2 ≤ M2 := by
    have : 2 ^ 1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [M2] using this
  have hM_eq : M = 2 * M2 := by
    change 2 ^ d = 2 * 2 ^ (d - 1)
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam_pow : lam ^ (M - 1) = 2 := by
    dsimp [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hne : ((M - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : M - 1 ≠ 0)
    rw [inv_mul_cancel₀ hne, Real.rpow_one]
  have hlam_M_le : lam ^ M ≤ 1 + lam ^ M2 := by
    let y : ℝ := lam ^ M2
    have hy_eq : y = (2 : ℝ) ^ ((M2 : ℝ) / ((M - 1 : ℕ) : ℝ)) := by
      dsimp [y, lam]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), inv_mul_eq_div]
    have hexp_le : (M2 : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) / 3 := by
      have hpos : (0 : ℝ) < (M - 1 : ℕ) := by exact_mod_cast (by omega : 0 < M - 1)
      rw [div_le_div_iff₀ hpos (by norm_num)]
      have hnat : M2 * 3 ≤ 2 * (M - 1) := by omega
      exact_mod_cast hnat
    have hy_le : y ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hy_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hy_lt_φ : y < (1 + Real.sqrt 5) / 2 := hy_le.trans_lt rpow_two_thirds_lt_goldenRatio
    have hy_ge1 : 1 ≤ y := by
      rw [hy_eq]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    have h2y_lt : 2 * y - 1 < Real.sqrt 5 := by linarith
    have hsq : (2 * y - 1) ^ 2 < 5 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg 5]) h2y_lt
      simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] using this
    have hy2 : y ^ 2 ≤ 1 + y := by linarith
    have hM_sq : lam ^ M = y ^ 2 := by
      dsimp [y]
      rw [← pow_mul, mul_comm M2 2, ← hM_eq]
    rw [hM_sq]
    exact hy2
  let S : Finset ℕ := Finset.Icc 1 M
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let c : ℝ := S.inf' hS_ne fun j ↦ (bestDenVal L α j : ℝ) / lam ^ j
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hqj : (0 : ℝ) < bestDenVal L α j := by
      exact_mod_cast bestDenVal_pos_of_isSome L α hj1 le_rfl (hinf j hj1)
    exact div_pos hqj (pow_pos hlam_pos j)
  have hmain : ∀ k : ℕ, 1 ≤ k → c * lam ^ k ≤ (bestDenVal L α k : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk1
        by_cases hkM : k ≤ M
        · have hc_le : c ≤ (bestDenVal L α k : ℝ) / lam ^ k :=
            Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hk1, hkM⟩)
          exact (le_div_iff₀ (pow_pos hlam_pos k)).mp hc_le
        · have hk_gt : M < k := lt_of_not_ge hkM
          let n : ℕ := k - M
          have hn1 : 1 ≤ n := by omega
          have hkn : k = n + M := by omega
          have hdefM : (bestDen L α (n + 2 ^ Module.finrank ℝ V)).isSome :=
            hinf (n + M) (by omega)
          have hgrow := bestDen_refined_growth (by omega : 1 ≤ Module.finrank ℝ V)
            L α hn1 hdefM
          have hmin : min (2 * bestDenVal L α (n + 1))
              (bestDenVal L α n + bestDenVal L α (n + M2)) ≤ bestDenVal L α (n + M) := hgrow.1
          rw [hkn]
          rcases le_or_gt (2 * bestDenVal L α (n + 1))
              (bestDenVal L α n + bestDenVal L α (n + M2)) with hcase | hcase
          · have h1 : 2 * bestDenVal L α (n + 1) ≤ bestDenVal L α (n + M) := by
              simpa [min_eq_left hcase] using hmin
            have h1R : 2 * (bestDenVal L α (n + 1) : ℝ) ≤ bestDenVal L α (n + M) := by
              exact_mod_cast h1
            have ih1 := ih (n + 1) (by omega) (by omega)
            have hpow_eq : lam ^ (n + M) = 2 * lam ^ (n + 1) := by
              calc lam ^ (n + M) = lam ^ (n + 1 + (M - 1)) := by congr 1; omega
                _ = lam ^ (n + 1) * lam ^ (M - 1) := pow_add _ _ _
                _ = 2 * lam ^ (n + 1) := by rw [hlam_pow, mul_comm]
            rw [hpow_eq]
            linarith
          · have h2 : bestDenVal L α n + bestDenVal L α (n + M2) ≤ bestDenVal L α (n + M) := by
              simpa [min_eq_right hcase.le] using hmin
            have h2R : (bestDenVal L α n : ℝ) + bestDenVal L α (n + M2) ≤
                bestDenVal L α (n + M) := by exact_mod_cast h2
            have ih0 := ih n (by omega) hn1
            have ihM2 := ih (n + M2) (by omega) (by omega)
            calc c * lam ^ (n + M) = c * lam ^ n * lam ^ M := by rw [pow_add, mul_assoc]
              _ ≤ c * lam ^ n * (1 + lam ^ M2) :=
                  mul_le_mul_of_nonneg_left hlam_M_le
                    (mul_nonneg hc_pos.le (pow_nonneg hlam_pos.le n))
              _ = c * lam ^ n + c * lam ^ (n + M2) := by rw [pow_add]; ring
              _ ≤ (bestDenVal L α n : ℝ) + bestDenVal L α (n + M2) := add_le_add ih0 ihM2
              _ ≤ bestDenVal L α (n + M) := h2R
  exact ⟨c, hc_pos, hmain⟩

/-- Every real number strictly below the growth threshold is eventually bounded by
`q_n ^ (1 / n)` (`cor:growth-rate`). -/
theorem eventually_lt_bestDen_rpow {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (α : V)
    (hinf : ∀ n : ℕ, 1 ≤ n → (bestDen L α n).isSome) :
    ∀ r : ℝ, r < (if Module.finrank ℝ V = 1 then (1 + Real.sqrt 5) / 2
        else (2 : ℝ) ^ (((2 ^ Module.finrank ℝ V - 1 : ℕ) : ℝ)⁻¹)) →
      ∀ᶠ n in Filter.atTop, r ≤ (bestDenVal L α n : ℝ) ^ ((n : ℝ)⁻¹) := by
  let θ : ℝ := if Module.finrank ℝ V = 1 then (1 + Real.sqrt 5) / 2
    else (2 : ℝ) ^ (((2 ^ Module.finrank ℝ V - 1 : ℕ) : ℝ)⁻¹)
  have hθ_pos : 0 < θ := by
    by_cases h1 : Module.finrank ℝ V = 1
    · simpa [θ, h1] using Real.goldenRatio_pos
    · simpa [θ, h1] using Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hbound : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * θ ^ n ≤ (bestDenVal L α n : ℝ) := by
    by_cases h1 : Module.finrank ℝ V = 1
    · simpa [θ, h1] using exists_pos_mul_pow_le_bestDenVal_dim_one h1 L α hinf
    · simpa [θ, h1] using
        exists_pos_mul_pow_le_bestDenVal_dim_ge_two (by omega) L α hinf
  obtain ⟨c, hc_pos, hc⟩ := hbound
  have h_tendsto : Filter.Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹) * θ) Filter.atTop (nhds θ) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hc_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (1 : ℝ)) := by
      have ht := (Real.continuousAt_const_rpow (ne_of_gt hc_pos)).tendsto.comp hinv
      simpa only [Function.comp_def, Real.rpow_zero] using ht
    simpa using hc_tendsto.mul_const θ
  intro r hr
  have hev_lt : ∀ᶠ n : ℕ in Filter.atTop, r < c ^ ((n : ℝ)⁻¹) * θ :=
    h_tendsto.eventually (Ioi_mem_nhds hr)
  filter_upwards [hev_lt, Filter.eventually_ge_atTop 1] with n hn_lt hn1
  have hpow : c ^ ((n : ℝ)⁻¹) * θ = (c * θ ^ n) ^ ((n : ℝ)⁻¹) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.mul_rpow hc_pos.le (pow_nonneg hθ_pos.le n), ← Real.rpow_natCast θ n,
      ← Real.rpow_mul hθ_pos.le, mul_inv_cancel₀ hn_ne, Real.rpow_one]
  have hr_le : r ≤ (c * θ ^ n) ^ ((n : ℝ)⁻¹) := hpow ▸ hn_lt.le
  have hrpow_le : (c * θ ^ n) ^ ((n : ℝ)⁻¹) ≤ (bestDenVal L α n : ℝ) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_le_rpow (mul_nonneg hc_pos.le (pow_nonneg hθ_pos.le n)) (hc n hn1)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact hr_le.trans hrpow_le

/-- Growth-rate lower bound (`cor:growth-rate`): for an infinite sequence of best denominators,
the `EReal` `liminf` of `q_n ^ (1 / n)` is at least `(1 + √5) / 2` when `d = 1` and at least
`2 ^ (1 / (2 ^ d - 1))` when `d ≥ 2`. -/
theorem liminf_bestDen_rpow_ge {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (α : V)
    (hinf : ∀ n : ℕ, 1 ≤ n → (bestDen L α n).isSome) :
    ((if Module.finrank ℝ V = 1 then (1 + Real.sqrt 5) / 2
        else (2 : ℝ) ^ (((2 ^ Module.finrank ℝ V - 1 : ℕ) : ℝ)⁻¹) : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (((bestDenVal L α n : ℝ) ^ ((n : ℝ)⁻¹) : ℝ) : EReal))
        Filter.atTop := by
  let θ : ℝ := if Module.finrank ℝ V = 1 then (1 + Real.sqrt 5) / 2
    else (2 : ℝ) ^ (((2 ^ Module.finrank ℝ V - 1 : ℕ) : ℝ)⁻¹)
  refine (Filter.le_liminf_iff').mpr fun b hb ↦ ?_
  induction b with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
  | top => exact False.elim (not_top_lt hb)
  | coe r =>
      have hr : r < θ := EReal.coe_lt_coe_iff.mp hb
      filter_upwards [eventually_lt_bestDen_rpow hd L α hinf r hr] with n hn
      exact EReal.coe_le_coe_iff.mpr hn

end GrowthRate

end Papers.arxiv_2608_01443
