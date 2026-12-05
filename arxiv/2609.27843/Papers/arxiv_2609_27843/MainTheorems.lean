module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Paata Ivanisvili and Shengtong Zhang, "A proof of the
Holmes--Holroyd--Ramirez cyclic-product conjecture", arXiv:2609.27843 (v1),
https://arxiv.org/abs/2609.27843v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2609_27843/README.md. -/

public import Papers.arxiv_2609_27843.ConvAndComono
public import Papers.arxiv_2609_27843.LipschitzIsoperimetry

/-!
# Arc-Coverage Majorization, Window-Sum Majorization, and the Cyclic-Product Theorem

Assembly of the main results of Paata Ivanisvili and Shengtong Zhang, "A proof of the
Holmes--Holroyd--Ramirez cyclic-product conjecture" (`arXiv:2609.27843`):

1. **Arc-coverage majorization**: for any circular `s`-arc `I` and any `s`-element subset `B` of
   `ZMod m`, the coverage profile `coverage r I` majorizes `coverage r B`
   (`CyclicProduct.coverage_arc_majorizes`).
2. **Ky Fan dominance for cyclic window sums**: the greedy arrangement maximizes every Ky Fan sum
   `Φ_{r,s}` among all circular arrangements of an antitone sequence
   (`CyclicProduct.kyFanSum_le_greedySeq`), with equality at `s = 0` and `s = m`
   (`CyclicProduct.kyFanSum_self_eq`).
3. **Window-sum majorization and Karamata inequality**: the cyclic window sums of the greedy
   arrangement majorize those of any circular arrangement
   (`CyclicProduct.cyclicWindowSum_greedySeq_majorizes`,
   `CyclicProduct.decSort_cyclicWindowSum_majorizedBy_greedySeq`), so every convex function of the
   window sums is maximized by the greedy arrangement
   (`CyclicProduct.sum_convexOn_cyclicWindowSum_le_greedySeq`).
4. **Holmes--Holroyd--Ramirez cyclic-product theorem**: among all circular arrangements of a
   positive antitone sequence, the greedy arrangement maximizes every consecutive cyclic product
   sum `P_r` (`CyclicProduct.cyclicProdSum_le_greedySeq`), together with the tautological boundary
   identities at `r = 1` (`CyclicProduct.cyclicProdSum_one_eq`) and `r = m`
   (`CyclicProduct.cyclicProdSum_self_eq`) and a strict-inequality witness at `m = 8, r = 4`
   (`CyclicProduct.exists_strict_lt_cyclicProdSum_zmod8`).

## Main declarations

* `CyclicProduct.coverage_arc_majorizes`
* `CyclicProduct.kyFanSum_le_greedySeq`, `CyclicProduct.kyFanSum_self_eq`
* `CyclicProduct.cyclicWindowSum_greedySeq_majorizes`,
  `CyclicProduct.decSort_cyclicWindowSum_majorizedBy_greedySeq`,
  `CyclicProduct.sum_convexOn_cyclicWindowSum_le_greedySeq`
* `CyclicProduct.cyclicProdSum_le_greedySeq`, `CyclicProduct.cyclicProdSum_one_eq`,
  `CyclicProduct.cyclicProdSum_self_eq`
* `CyclicProduct.exists_strict_lt_cyclicProdSum_zmod8`

## Source correspondence

* `max_cyclic.tex`, Section 1 (`\label{thm:main}` and boundary cases
  `r ∈ {1, m}`): `CyclicProduct.cyclicProdSum_le_greedySeq`, `CyclicProduct.cyclicProdSum_one_eq`,
  `CyclicProduct.cyclicProdSum_self_eq`, `CyclicProduct.exists_strict_lt_cyclicProdSum_zmod8`.
* Section 2: `CyclicProduct.cyclicWindowSum_greedySeq_majorizes`,
  `CyclicProduct.decSort_cyclicWindowSum_majorizedBy_greedySeq`,
  `CyclicProduct.sum_convexOn_cyclicWindowSum_le_greedySeq`.
* Section 3 (`\label{thm:B}`, Ky Fan chain, and boundary cases `s ∈ {0, m}`):
  `CyclicProduct.coverage_arc_majorizes`, `CyclicProduct.kyFanSum_le_greedySeq`,
  `CyclicProduct.kyFanSum_self_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace CyclicProduct

/-! ### 1. Arc-coverage majorization -/

section CoverageMajorization

private lemma coverage_one_eq_ite {m : ℕ} (S : Finset (ZMod m)) (t : ZMod m) :
    coverage 1 S t = if t ∈ S then 1 else 0 := by
  have hwin : windowSet 1 t = {t} := by
    rw [windowSet_def, Finset.range_one, Finset.image_singleton, Nat.cast_zero, sub_zero]
  rw [coverage_def, hwin]
  by_cases ht : t ∈ S <;> simp [ht]

private lemma zmodMajorizes_coverage_one_of_card_eq {m : ℕ} [NeZero m]
    {I B : Finset (ZMod m)} (hcard : I.card = B.card) :
    ZModMajorizes (fun t ↦ (coverage 1 I t : ℝ)) (fun t ↦ (coverage 1 B t : ℝ)) := by
  classical
  have hcard_sub : Fintype.card {x : ZMod m // x ∈ B} = Fintype.card {x : ZMod m // x ∈ I} := by
    simp [hcard]
  have hcard_compl :
      Fintype.card {x : ZMod m // x ∉ B} = Fintype.card {x : ZMod m // x ∉ I} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_sub]
  let e₁ : {x : ZMod m // x ∈ B} ≃ {x : ZMod m // x ∈ I} := Fintype.equivOfCardEq hcard_sub
  let e₂ : {x : ZMod m // x ∉ B} ≃ {x : ZMod m // x ∉ I} := Fintype.equivOfCardEq hcard_compl
  let e : ZMod m ≃ ZMod m :=
    (Equiv.sumCompl (· ∈ B)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ I)))
  have hmem (t : ZMod m) : e t ∈ I ↔ t ∈ B := by
    by_cases ht : t ∈ B
    · simp [e, ht, (e₁ ⟨t, ht⟩).2]
    · simp [e, ht, (e₂ ⟨t, ht⟩).2]
  have hcomp : (fun t ↦ (coverage 1 B t : ℝ)) = (fun t ↦ (coverage 1 I t : ℝ)) ∘ e := by
    ext t
    rw [Function.comp_apply, coverage_one_eq_ite, coverage_one_eq_ite]
    by_cases ht : t ∈ B <;> simp [ht, (hmem t).mpr, (hmem t).not.mpr]
  rw [hcomp]
  exact (zmodMajorizes_comp_equiv_right _ _ e).mpr (ZModMajorizes.refl _)

/-- If `I` is a circular `s`-arc in `ZMod m` and `B` is any `s`-element subset of `ZMod m`, then
the coverage vector `coverage r I` majorizes `coverage r B` for every `1 ≤ r ≤ m`. -/
theorem coverage_arc_majorizes {m r s : ℕ} [NeZero m] (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {I B : Finset (ZMod m)} (hI : IsCircularArc s I) (hB : B.card = s) :
    ZModMajorizes (fun t ↦ (coverage r I t : ℝ)) (fun t ↦ (coverage r B t : ℝ)) := by
  have hIcard : I.card = s := ((isCircularArc_def s I).mp hI).1
  have hs : s ≤ m := hB ▸ (B.card_le_univ.trans_eq (ZMod.card m))
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [Finset.card_eq_zero.mp hIcard, Finset.card_eq_zero.mp hB]
    exact ZModMajorizes.refl _
  rcases eq_or_lt_of_le hs with hs_eq | hsm
  · rw [Finset.eq_univ_of_card I (hIcard.trans (hs_eq.trans (ZMod.card m).symm)),
      Finset.eq_univ_of_card B (hB.trans (hs_eq.trans (ZMod.card m).symm))]
    exact ZModMajorizes.refl _
  rcases eq_or_lt_of_le hr1 with rfl | hr1_lt
  · exact zmodMajorizes_coverage_one_of_card_eq (hIcard.trans hB.symm)
  rcases eq_or_lt_of_le hrm with hr_eq | hrm_lt
  · subst hr_eq
    have hwin (t : ZMod r) : windowSet r t = Finset.univ :=
      Finset.eq_univ_of_card _ ((card_windowSet_of_le le_rfl t).trans (ZMod.card r).symm)
    have heq : (fun t : ZMod r ↦ (coverage r B t : ℝ)) = fun t ↦ (coverage r I t : ℝ) := by
      ext t
      rw [coverage_def, coverage_def, hwin t, Finset.inter_univ, Finset.inter_univ, hB, hIcard]
    rw [heq]
    exact ZModMajorizes.refl _
  let μ : ℤ := max 0 ((s : ℤ) + r - m)
  let M : ℤ := min s r
  have hτ : IsSteepTrapezoid μ M (coverage r I) :=
    isSteepTrapezoid_coverage_of_isCircularArc hs0 hsm hr1_lt hrm_lt hI
  have hvBnd : ∀ t, μ ≤ coverage r B t ∧ coverage r B t ≤ M := fun t ↦
    ⟨by simpa only [μ, hB] using max_sub_le_coverage hrm B t,
      by simpa only [M, hB] using coverage_le_min hrm B t⟩
  have hsum : ∑ t : ZMod m, coverage r B t = ∑ t : ZMod m, coverage r I t := by
    rw [sum_coverage hrm B, hB, sum_coverage_of_isCircularArc hrm hI]
  exact lipschitz_isoperimetry hτ.lt hτ (isCircularLipOne_coverage r B) hvBnd hsum

end CoverageMajorization

/-! ### 2. Ky Fan dominance and window-sum majorization -/

section WindowSumMajorization

private lemma kyFanSum_le_greedySeq_of_le {m r s : ℕ} [NeZero m]
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hs : s ≤ m)
    {x : Fin m → ℝ} (hx : Antitone x) {b : ZMod m → ℝ} (hb : IsCircularArrangement x b) :
    kyFanSum r s b ≤ kyFanSum r s (greedySeq x) := by
  obtain ⟨B, hBcard, hBbound⟩ := kyFanSum_le_max_coverage_decSort hrm hs hb hx
  let I : Finset (ZMod m) := comonoArc m r s
  have hI : IsCircularArc s I := by
    rw [show I = circularArc s (-(((r + s - 1) / 2 : ℕ) : ZMod m)) from comonoArc_def m r s]
    exact isCircularArc_circularArc hs _
  have hIcard : I.card = s := ((isCircularArc_def s I).mp hI).1
  have hmaj : ZModMajorizes (fun t ↦ (coverage r I t : ℝ)) (fun t ↦ (coverage r B t : ℝ)) :=
    coverage_arc_majorizes hr1 hrm hI hBcard
  calc
    kyFanSum r s b
        ≤ ∑ i : Fin m, TauCeti.decSort (toFin (fun t ↦ (coverage r B t : ℝ))) i * x i := hBbound
    _ ≤ ∑ i : Fin m, TauCeti.decSort (toFin (fun t ↦ (coverage r I t : ℝ))) i * x i :=
          hmaj.sum_mul_decSort_le hx
    _ = ∑ t : ZMod m, (coverage r I t : ℝ) * greedySeq x t :=
          (sum_coverage_comonoArc_greedySeq hr1 hrm hs hx).symm
    _ = ∑ k ∈ I, cyclicWindowSum r (greedySeq x) k :=
          (sum_cyclicWindowSum_eq_sum_coverage hrm I (greedySeq x)).symm
    _ ≤ kyFanSum r s (greedySeq x) := by
          simpa only [hIcard] using sum_subset_cyclicWindowSum_le_kyFanSum r (greedySeq x) I

/-- For every `1 ≤ r ≤ m`, `s : ℕ`, antitone tuple `x : Fin m → ℝ`, and circular arrangement `b`
of `x`, the Ky Fan sum `Φ_{r,s}(b)` is at most `Φ_{r,s}(greedySeq x)`. -/
theorem kyFanSum_le_greedySeq {m r : ℕ} [NeZero m] (hr1 : 1 ≤ r) (hrm : r ≤ m) (s : ℕ)
    {x : Fin m → ℝ} (hx : Antitone x) {b : ZMod m → ℝ} (hb : IsCircularArrangement x b) :
    kyFanSum r s b ≤ kyFanSum r s (greedySeq x) := by
  have hmin (u : ZMod m → ℝ) : kyFanSum r s u = kyFanSum r (min s m) u := by
    rw [kyFanSum_def, kyFanSum_def, TauCeti.prefixSum_min]
  rw [hmin b, hmin (greedySeq x)]
  exact kyFanSum_le_greedySeq_of_le hr1 hrm (min_le_right s m) hx hb

/-- At the boundary `s = m`, the Ky Fan sum `Φ_{r,m}(b)` of any circular arrangement `b` of `x`
equals `r * ∑ i, x i`, independent of the arrangement. -/
theorem kyFanSum_self_eq {m : ℕ} [NeZero m] (r : ℕ) {x : Fin m → ℝ} {b : ZMod m → ℝ}
    (hb : IsCircularArrangement x b) :
    kyFanSum r m b = (r : ℝ) * ∑ i : Fin m, x i := by
  rw [kyFanSum_self, hb.sum_eq]

/-- For every `1 ≤ r ≤ m` and every circular arrangement `b` of an antitone tuple `x : Fin m → ℝ`,
the cyclic window sums of `greedySeq x` majorize the cyclic window sums of `b`. -/
theorem cyclicWindowSum_greedySeq_majorizes {m r : ℕ} [NeZero m] (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {x : Fin m → ℝ} (hx : Antitone x) {b : ZMod m → ℝ} (hb : IsCircularArrangement x b) :
    ZModMajorizes (cyclicWindowSum r (greedySeq x)) (cyclicWindowSum r b) := by
  rw [zmodMajorizes_decSort_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [← kyFanSum_def, ← kyFanSum_def]
    exact kyFanSum_le_greedySeq hr1 hrm s hx hb
  · rw [sum_cyclicWindowSum, sum_cyclicWindowSum, hb.sum_eq,
      (isCircularArrangement_greedySeq x).sum_eq]

/-- Decreasing-rearrangement form of window-sum majorization: for every `1 ≤ r ≤ m` and every
circular arrangement `b` of an antitone tuple `x : Fin m → ℝ`, `S^↓(b)` is majorized by
`S^↓(greedySeq x)`. -/
theorem decSort_cyclicWindowSum_majorizedBy_greedySeq {m r : ℕ} [NeZero m]
    (hr1 : 1 ≤ r) (hrm : r ≤ m) {x : Fin m → ℝ} (hx : Antitone x)
    {b : ZMod m → ℝ} (hb : IsCircularArrangement x b) :
    TauCeti.MajorizedBy (TauCeti.decSort (toFin (cyclicWindowSum r b)))
      (TauCeti.decSort (toFin (cyclicWindowSum r (greedySeq x)))) := by
  have hmaj := (cyclicWindowSum_greedySeq_majorizes hr1 hrm hx hb).majorizedBy
  rw [TauCeti.decSort_eq_comp_sortDesc, TauCeti.decSort_eq_comp_sortDesc]
  exact (hmaj.comp_perm_left _).comp_perm_right _

/-- By Karamata's inequality, for every `1 ≤ r ≤ m`, every circular arrangement `b` of an antitone
tuple `x : Fin m → ℝ`, and every convex function `φ : ℝ → ℝ`, summing `φ` over the cyclic window
sums of `b` is at most summing `φ` over the cyclic window sums of `greedySeq x`. -/
theorem sum_convexOn_cyclicWindowSum_le_greedySeq {m r : ℕ} [NeZero m]
    (hr1 : 1 ≤ r) (hrm : r ≤ m) {x : Fin m → ℝ} (hx : Antitone x)
    {b : ZMod m → ℝ} (hb : IsCircularArrangement x b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∑ k : ZMod m, φ (cyclicWindowSum r b k) ≤
      ∑ k : ZMod m, φ (cyclicWindowSum r (greedySeq x) k) := by
  have hmaj := (cyclicWindowSum_greedySeq_majorizes hr1 hrm hx hb).majorizedBy
  have hkar := hmaj.sum_comp_le_of_convexOn hφ (fun _ ↦ Set.mem_univ _)
  rw [← sum_toFin (fun k ↦ φ (cyclicWindowSum r b k)),
    ← sum_toFin (fun k ↦ φ (cyclicWindowSum r (greedySeq x) k))]
  simpa only [toFin_apply] using hkar

end WindowSumMajorization

/-! ### 3. The Holmes--Holroyd--Ramirez cyclic-product theorem and boundary cases -/

section CyclicProductTheorem

/-- Among all circular arrangements `z : ZMod m → ℝ` of a positive antitone tuple `a : Fin m → ℝ`,
the greedy circular-symmetric arrangement `greedySeq a` maximizes every consecutive cyclic product
sum `cyclicProdSum r` for `1 ≤ r ≤ m`. -/
theorem cyclicProdSum_le_greedySeq {m r : ℕ} [NeZero m] (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {a : Fin m → ℝ} (ha_anti : Antitone a) (ha_pos : ∀ i, 0 < a i)
    {z : ZMod m → ℝ} (hz : IsCircularArrangement a z) :
    cyclicProdSum r z ≤ cyclicProdSum r (greedySeq a) := by
  let x : Fin m → ℝ := Real.log ∘ a
  let b : ZMod m → ℝ := Real.log ∘ z
  have hx_anti : Antitone x := fun i j hij ↦ Real.log_le_log (ha_pos j) (ha_anti hij)
  have hb : IsCircularArrangement x b := hz.comp Real.log
  have hz_pos : ∀ t : ZMod m, 0 < z t := by
    obtain ⟨e, rfl⟩ := (isCircularArrangement_def a z).mp hz
    exact fun t ↦ ha_pos (e t)
  have hz_exp : z = fun t ↦ Real.exp (b t) := funext fun t ↦ (Real.exp_log (hz_pos t)).symm
  have hga_exp : greedySeq a = fun t ↦ Real.exp (greedySeq x t) :=
    funext fun t ↦ by
      rw [greedySeq_apply, greedySeq_apply]
      exact (Real.exp_log (ha_pos _)).symm
  rw [hz_exp, hga_exp, cyclicProdSum_eq_sum_exp_cyclicWindowSum,
    cyclicProdSum_eq_sum_exp_cyclicWindowSum]
  exact sum_convexOn_cyclicWindowSum_le_greedySeq hr1 hrm hx_anti hb convexOn_exp

/-- Tautological boundary case `r = 1`: `cyclicProdSum 1 z` equals `∑ i, a i` for every circular
arrangement `z` of `a`. -/
theorem cyclicProdSum_one_eq {m : ℕ} [NeZero m] {a : Fin m → ℝ} {z : ZMod m → ℝ}
    (hz : IsCircularArrangement a z) :
    cyclicProdSum 1 z = ∑ i : Fin m, a i := by
  rw [cyclicProdSum_def]
  simp_rw [Finset.prod_range_one, Nat.cast_zero, add_zero]
  exact hz.sum_eq

/-- Tautological boundary case `r = m`: `cyclicProdSum m z` equals `m * ∏ i, a i` for every
circular arrangement `z` of `a`. -/
theorem cyclicProdSum_self_eq {m : ℕ} [NeZero m] {a : Fin m → ℝ} {z : ZMod m → ℝ}
    (hz : IsCircularArrangement a z) :
    cyclicProdSum m z = (m : ℝ) * ∏ i : Fin m, a i := by
  have hprod (k : ZMod m) : ∏ j ∈ Finset.range m, z (k + (j : ZMod m)) = ∏ i : Fin m, a i := by
    rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ z (k + (j : ZMod m)))]
    have hcongr : ∏ j : Fin m, z (k + (j.val : ZMod m)) =
        ∏ j : Fin m, z (k + ZMod.finEquiv m j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        congr 2
        apply ZMod.val_injective
        rw [ZMod.val_natCast_of_lt j.isLt]
        rcases m with _ | n
        · exact (NeZero.ne 0 rfl).elim
        · rfl
    have hfin : ∏ j : Fin m, z (k + ZMod.finEquiv m j) = ∏ u : ZMod m, z (k + u) :=
      Equiv.prod_comp (ZMod.finEquiv m).toEquiv (fun u ↦ z (k + u))
    have hshift : ∏ u : ZMod m, z (k + u) = ∏ t : ZMod m, z t :=
      Equiv.prod_comp (Equiv.addLeft k) z
    rw [hcongr, hfin, hshift, hz.prod_eq]
  rw [cyclicProdSum_def]
  simp_rw [hprod, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

end CyclicProductTheorem

/-! ### 4. Non-vacuity and strict-inequality witness on `ZMod 8` -/

section Witnesses

/-- Non-degenerate intended-domain witness at `m = 8, r = 4` (the smallest modulus beyond `m ≤ 7`):
for `a = (8, 7, 6, 5, 4, 3, 2, 1)` and its identity circular arrangement `z`, all hypotheses of
`cyclicProdSum_le_greedySeq` hold and `cyclicProdSum 4 z = 3520 < 4455 = cyclicProdSum 4 a^G`. -/
theorem exists_strict_lt_cyclicProdSum_zmod8 :
    ∃ (a : Fin 8 → ℝ) (z : ZMod 8 → ℝ),
      Antitone a ∧ (∀ i, 0 < a i) ∧ IsCircularArrangement a z ∧
        cyclicProdSum 4 z = 3520 ∧ cyclicProdSum 4 (greedySeq a) = 4455 ∧
        cyclicProdSum 4 z < cyclicProdSum 4 (greedySeq a) := by
  let a : Fin 8 → ℝ := fun i ↦ (8 - (i.val : ℝ))
  let z : ZMod 8 → ℝ := a ∘ (ZMod.finEquiv 8).symm
  have ha_anti : Antitone a := fun i j hij ↦ by
    dsimp only [a]
    linarith [show (i.val : ℝ) ≤ j.val from Nat.cast_le.mpr hij]
  have ha_pos : ∀ i : Fin 8, 0 < a i := fun i ↦ by
    dsimp only [a]
    linarith [show (i.val : ℝ) < 8 from Nat.cast_lt.mpr i.isLt]
  have hz : IsCircularArrangement a z :=
    (isCircularArrangement_def a z).mpr ⟨(ZMod.finEquiv 8).symm.toEquiv, rfl⟩
  have hidx (i : Fin 8) (j : ℕ) :
      ZMod.finEquiv 8 i + (j : ZMod 8) =
        ZMod.finEquiv 8 ⟨(i.val + j) % 8, Nat.mod_lt _ (by decide)⟩ := by
    apply ZMod.val_injective
    have h1 : (ZMod.finEquiv 8 i).val = i.val := rfl
    have h2 : (ZMod.finEquiv 8 ⟨(i.val + j) % 8, Nat.mod_lt _ (by decide)⟩).val =
        (i.val + j) % 8 := rfl
    rw [ZMod.val_add, h1, ZMod.val_natCast, h2, Nat.add_mod_mod]
  have hshift (u : ZMod 8 → ℝ) :
      cyclicProdSum 4 u =
        ∑ i : Fin 8, ∏ j ∈ Finset.range 4,
          toFin u ⟨(i.val + j) % 8, Nat.mod_lt _ (by decide)⟩ := by
    rw [cyclicProdSum_def, ← sum_toFin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toFin_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hidx i j, toFin_apply]
  have hz_fin : toFin z = ![8, 7, 6, 5, 4, 3, 2, 1] := by
    ext i
    rw [toFin_apply]
    dsimp only [z, Function.comp_apply]
    rw [RingEquiv.symm_apply_apply]
    fin_cases i <;> norm_num [a]
  have hg_fin : toFin (greedySeq a) = ![8, 6, 4, 2, 1, 3, 5, 7] := by
    ext i
    rw [toFin_apply, greedySeq_apply, RingEquiv.symm_apply_apply]
    fin_cases i <;> norm_num [a, greedyPerm_def]
  have hz_sum : cyclicProdSum 4 z = 3520 := by
    rw [hshift z, hz_fin, Fin.sum_univ_eight]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have hg_sum : cyclicProdSum 4 (greedySeq a) = 4455 := by
    rw [hshift (greedySeq a), hg_fin, Fin.sum_univ_eight]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  exact ⟨a, z, ha_anti, ha_pos, hz, hz_sum, hg_sum, by linarith⟩

end Witnesses

end CyclicProduct
