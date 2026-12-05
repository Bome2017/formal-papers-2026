module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08405.Framework

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Poincaré Inequality on Weighted Graph Balls

Discrete weighted Jensen estimates and the local $\ell^p$-Poincaré inequality on closed graph balls
under bounded geometry `(G1)` and relative isoperimetry `(G3)` (`arXiv:2607.08405`), proved under
standard Lean axioms via weighted medians, discrete coarea/layer-cake summation, and Hölder
bootstrapping.

## Main declarations

- **Weighted Jensen inequalities**: `weighted_jensen_rpow`,
  `measureSet_mul_abs_weightedAvg_sub_rpow_le`.
- **Local Poincaré inequality**: `local_poincare`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 5.2: `weighted_jensen_rpow`,
  `measureSet_mul_abs_weightedAvg_sub_rpow_le`, `local_poincare` (omitting the standing
  connectedness hypothesis, which is not needed on closed metric balls).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

/-! ### Elementary Power and Weighted Jensen Lemmas -/

section ElementaryLemmas

private lemma conjExponent_eq_div {p : ℝ} (hp : 1 < p) : p.conjExponent = p / (p - 1) :=
  (Real.holderConjugate_iff_eq_conjExponent hp).mp (Real.HolderConjugate.conjExponent hp)

private lemma conjExponent_gt_one {p : ℝ} (hp : 1 < p) : 1 < p.conjExponent :=
  (Real.HolderConjugate.conjExponent hp).symm.lt

private lemma inv_add_inv_conjExponent {p : ℝ} (hp : 1 < p) : 1 / p + 1 / p.conjExponent = 1 := by
  simpa only [one_div] using (Real.HolderConjugate.conjExponent hp).inv_add_inv_eq_one

private lemma abs_posPart_sub_posPart_le (a b : ℝ) :
    |posPart a - posPart b| ≤ |a - b| := by
  rw [posPart_def, posPart_def]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith
  · simp [max_eq_left ha, max_eq_left hb]

private lemma add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hmax_nn : 0 ≤ max a b := le_max_of_le_left ha
  have h1 : a + b ≤ 2 * max a b := by
    have ha' : a ≤ max a b := le_max_left a b
    have hb' : b ≤ max a b := le_max_right a b
    linarith
  have h2 : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha q]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb q]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) h1 hq
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow (by norm_num) hmax_nn
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma abs_rpow_sub_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    |a ^ p - b ^ p| ≤ p * (a ^ (p - 1) + b ^ (p - 1)) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ p) (b ^ p), abs_sub_comm a b, add_comm (a ^ (p - 1))]
    exact this hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hp0 : 0 < p := by linarith
    have hp1 : 0 ≤ p - 1 := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc a b) :=
      (Real.continuous_rpow_const hp0.le).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * t ^ (p - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ha ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) hlt hcont hderiv
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hdiff_eq : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ hba.ne']
    have hc_le : c ^ (p - 1) ≤ a ^ (p - 1) + b ^ (p - 1) := by
      have hc1 : c ^ (p - 1) ≤ b ^ (p - 1) :=
        Real.rpow_le_rpow (ha.trans hc.1.le) hc.2.le hp1
      linarith [Real.rpow_nonneg ha (p - 1)]
    have hpow_le : a ^ p ≤ b ^ p := Real.rpow_le_rpow ha hab hp0.le
    rw [abs_sub_comm (a ^ p) (b ^ p), abs_of_nonneg (sub_nonneg.mpr hpow_le),
      abs_sub_comm a b, abs_of_nonneg hba.le, hdiff_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hp0.le) hba.le

/-- Discrete weighted Jensen inequality for $t \mapsto t^p$ ($p > 1$) on a finite set $A$ of
positive measure. -/
theorem weighted_jensen_rpow {V : Type*} {μ : V → ℝ} {A : Finset V}
    (hμ : ∀ x ∈ A, 0 ≤ μ x) (hμA : 0 < measureSet μ A) {p : ℝ} (hp : 1 < p)
    {g : V → ℝ} (hg : ∀ x ∈ A, 0 ≤ g x) :
    ((∑ x ∈ A, μ x * g x) / measureSet μ A) ^ p ≤
      (∑ x ∈ A, μ x * (g x) ^ p) / measureSet μ A := by
  classical
  let w : V → ℝ := fun x ↦ if x ∈ A then μ x else 0
  have hw : ∀ x, 0 ≤ w x := fun x ↦ by
    dsimp only [w]; split_ifs with hx <;> [exact hμ x hx; exact le_rfl]
  have hholder := sum_mul_le_lpNorm_mul (μ := w) (A := A) hp hw hg (fun _ _ ↦ zero_le_one)
  have hsum_eq : ∑ x ∈ A, w x * g x * 1 = ∑ x ∈ A, μ x * g x :=
    Finset.sum_congr rfl fun x hx ↦ by simp [w, hx]
  have hlp1 : lpNorm w A p g = (∑ x ∈ A, μ x * (g x) ^ p) ^ (1 / p) := by
    rw [lpNorm_def]; congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by simp [w, hx, abs_of_nonneg (hg x hx)]
  have hlp2 : lpNorm w A p.conjExponent (fun _ ↦ 1) =
      (measureSet μ A) ^ (1 / p.conjExponent) := by
    rw [lpNorm_def, measureSet_def]; congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by simp [w, hx]
  rw [hsum_eq, hlp1, hlp2] at hholder
  have hp0 : 0 < p := by linarith
  have hlhs_nn : 0 ≤ ∑ x ∈ A, μ x * g x :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hμ x hx) (hg x hx)
  have hpow := Real.rpow_le_rpow hlhs_nn hholder hp0.le
  have hS1_nn : 0 ≤ ∑ x ∈ A, μ x * (g x) ^ p :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg (hμ x hx) (Real.rpow_nonneg (hg x hx) p)
  rw [Real.mul_rpow (Real.rpow_nonneg hS1_nn _) (Real.rpow_nonneg hμA.le _),
    ← Real.rpow_mul hS1_nn, one_div_mul_cancel hp0.ne', Real.rpow_one, ← Real.rpow_mul hμA.le,
    show (1 / p.conjExponent) * p = p - 1 by
      rw [conjExponent_eq_div hp]; have hp1 : p - 1 ≠ 0 := by linarith
      field_simp [hp0.ne', hp1]] at hpow
  have hdiv := div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hμA.le p)
  rw [← Real.div_rpow hlhs_nn hμA.le] at hdiv
  refine hdiv.trans_eq ?_
  have hmp : (measureSet μ A) ^ (p - 1) / (measureSet μ A) ^ p = (measureSet μ A)⁻¹ := by
    rw [← Real.rpow_sub hμA, show p - 1 - p = -1 by ring, Real.rpow_neg_one]
  rw [mul_div_assoc, hmp, div_eq_mul_inv]

/-- Weighted $\ell^p$ deviation bound comparing a weighted average to an arbitrary scalar $c$
for $p > 1$. -/
theorem measureSet_mul_abs_weightedAvg_sub_rpow_le {V : Type*} {μ : V → ℝ} {A : Finset V}
    (hμ : ∀ x ∈ A, 0 ≤ μ x) (hμA : 0 < measureSet μ A) {p : ℝ} (hp : 1 < p) (u : V → ℝ)
    (c : ℝ) :
    measureSet μ A * |weightedAvg μ A u - c| ^ p ≤ ∑ x ∈ A, μ x * |u x - c| ^ p := by
  have hp0 : 0 < p := by linarith
  have hdiff : weightedAvg μ A u - c = (∑ x ∈ A, μ x * (u x - c)) / measureSet μ A := by
    rw [weightedAvg_def, measureSet_def]
    have hμA' : ∑ x ∈ A, μ x ≠ 0 := by simpa [measureSet_def] using hμA.ne'
    field_simp [hμA']
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have habs_le : |weightedAvg μ A u - c| ≤ (∑ x ∈ A, μ x * |u x - c|) / measureSet μ A := by
    rw [hdiff, abs_div, abs_of_pos hμA]
    refine div_le_div_of_nonneg_right ?_ hμA.le
    calc |∑ x ∈ A, μ x * (u x - c)|
        ≤ ∑ x ∈ A, |μ x * (u x - c)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ A, μ x * |u x - c| :=
          Finset.sum_congr rfl fun x hx ↦ by rw [abs_mul, abs_of_nonneg (hμ x hx)]
  have hle := (Real.rpow_le_rpow (abs_nonneg _) habs_le hp0.le).trans
    (weighted_jensen_rpow hμ hμA hp (g := fun x ↦ |u x - c|) fun _ _ ↦ abs_nonneg _)
  calc measureSet μ A * |weightedAvg μ A u - c| ^ p
      ≤ measureSet μ A * ((∑ x ∈ A, μ x * |u x - c| ^ p) / measureSet μ A) :=
        mul_le_mul_of_nonneg_left hle hμA.le
    _ = ∑ x ∈ A, μ x * |u x - c| ^ p := mul_div_cancel₀ _ hμA.ne'

private lemma ball_energy_nonneg {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableRel G.Adj] {ω : V → V → ℝ} {μ : V → ℝ} {C₀ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (B : Finset V) (u : V → ℝ) :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ hy ↦
    mul_nonneg ((inv_pos.mpr hG1.pos).le.trans (hG1.inv_le_weight (Finset.mem_filter.mp hy).2))
      (Real.rpow_nonneg (abs_nonneg _) p)

end ElementaryLemmas

/-! ### Local Poincaré Inequality -/

section LocalPoincare

private lemma exists_weighted_median {V : Type*} (B : Finset V) (hB : B.Nonempty)
    (μ : V → ℝ) (hμ : ∀ x ∈ B, 0 < μ x) (u : V → ℝ) :
    ∃ m : ℝ,
      (by classical exact measureSet μ (B.filter (m < u ·)) ≤ measureSet μ B / 2) ∧
      (by classical exact measureSet μ (B.filter (u · < m)) ≤ measureSet μ B / 2) := by
  classical
  have hμB : 0 < measureSet μ B := measureSet_pos_of_nonempty hB hμ
  let S : Finset ℝ := B.image u
  have hS : S.Nonempty := hB.image u
  let T : Finset ℝ := S.filter (fun t ↦ measureSet μ B / 2 ≤ measureSet μ (B.filter (u · ≤ t)))
  have hT : T.Nonempty := by
    refine ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, ?_⟩⟩
    have hfilt : B.filter (u · ≤ S.max' hS) = B := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hx ↦ Finset.le_max' S (u x) (Finset.mem_image_of_mem u hx)
    rw [hfilt]; linarith
  let m : ℝ := T.min' hT
  have hm_ge : measureSet μ B / 2 ≤ measureSet μ (B.filter (u · ≤ m)) :=
    (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
  refine ⟨m, ?_, ?_⟩
  · have hsdiff : B.filter (m < u ·) = B \ B.filter (u · ≤ m) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_le]
      exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, fun _ ↦ hlt⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩⟩
    rw [hsdiff, measureSet_sdiff μ (Finset.filter_subset _ B)]; linarith
  · rcases (B.filter (u · < m)).eq_empty_or_nonempty with hempty | hB'
    · rw [hempty, measureSet_empty]; linarith
    · let S' : Finset ℝ := (B.filter (u · < m)).image u
      let m' : ℝ := S'.max' (hB'.image u)
      obtain ⟨x₀, hx₀, hm'_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S' (hB'.image u))
      have hm'_S : m' ∈ S := by
        dsimp only [m']; rw [← hm'_eq]
        exact Finset.mem_image_of_mem u (Finset.mem_filter.mp hx₀).1
      have hm'_lt : m' < m := by
        dsimp only [m']; rw [← hm'_eq]; exact (Finset.mem_filter.mp hx₀).2
      have hm'_half : measureSet μ (B.filter (u · ≤ m')) < measureSet μ B / 2 := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hm'_lt
          (Finset.min'_le T m' (Finset.mem_filter.mpr ⟨hm'_S, hge⟩))
      have hsub : B.filter (u · < m) ⊆ B.filter (u · ≤ m') := fun y hy ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
          Finset.le_max' S' (u y) (Finset.mem_image_of_mem u hy)⟩
      exact (measureSet_mono hsub fun x hx ↦
        (hμ x (Finset.mem_filter.mp hx).1).le).trans hm'_half.le

private lemma tele_fin_rpow {n : ℕ} {v : Fin (n + 1) → ℝ} (hv0 : v 0 = 0) {p : ℝ} (hp0 : p ≠ 0) :
    ∀ k (hk : k < n + 1),
      ∑ i : Fin n, (if (i : ℕ) < k then v i.succ ^ p - v i.castSucc ^ p else 0) =
        v ⟨k, hk⟩ ^ p := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hv0' : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
    simp [hv0', hv0, Real.zero_rpow hp0]
  | succ k ih =>
    intro hk; have hk_lt : k < n := by omega
    have hsplit : ∀ i : Fin n,
        (if (i : ℕ) < k + 1 then v i.succ ^ p - v i.castSucc ^ p else 0) =
        (if (i : ℕ) < k then v i.succ ^ p - v i.castSucc ^ p else 0) +
        (if i = ⟨k, hk_lt⟩ then v i.succ ^ p - v i.castSucc ^ p else 0) := fun i ↦ by
      by_cases h1 : (i : ℕ) < k
      · have hne : i ≠ ⟨k, hk_lt⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        simp [h1, hne, show (i : ℕ) < k + 1 by omega]
      · by_cases h2 : i = ⟨k, hk_lt⟩
        · subst h2; simp
        · have hne : (i : ℕ) ≠ k := fun h ↦ h2 (Fin.ext h)
          simp [h1, h2, show ¬((i : ℕ) < k + 1) by omega]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [ih (by omega)]
    have hs1 : (⟨k, hk_lt⟩ : Fin n).succ = ⟨k + 1, hk⟩ := rfl
    have hs2 : (⟨k, hk_lt⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
    rw [hs1, hs2]; ring

private lemma tele_fin_interval_le {n : ℕ} {v : Fin (n + 1) → ℝ} (hv0 : v 0 = 0)
    {p : ℝ} (hp0 : p ≠ 0) (jx jy : Fin (n + 1)) :
    ∑ i : Fin n, (if (jy : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ) then
        v i.succ ^ p - v i.castSucc ^ p else 0) ≤ |v jx ^ p - v jy ^ p| := by
  rcases le_or_gt (jx : ℕ) (jy : ℕ) with hle | hlt
  · have hzero : ∑ i : Fin n, (if (jy : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ) then
        v i.succ ^ p - v i.castSucc ^ p else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [show ¬((jy : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ)) by omega]
    rw [hzero]; exact abs_nonneg _
  · have hpart : ∀ i : Fin n,
        (if (i : ℕ) < (jx : ℕ) then v i.succ ^ p - v i.castSucc ^ p else 0) =
        (if (i : ℕ) < (jy : ℕ) then v i.succ ^ p - v i.castSucc ^ p else 0) +
        (if (jy : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ) then
          v i.succ ^ p - v i.castSucc ^ p else 0) := fun i ↦ by
      by_cases h1 : (i : ℕ) < (jy : ℕ)
      · simp [h1, lt_trans h1 hlt]
      · by_cases h2 : (i : ℕ) < (jx : ℕ)
        · simp [h1, h2, Nat.le_of_not_lt h1]
        · simp [h1, h2]
    have htx := tele_fin_rpow hv0 hp0 jx.1 jx.2
    have hty := tele_fin_rpow hv0 hp0 jy.1 jy.2
    simp_rw [hpart, Finset.sum_add_distrib] at htx; rw [hty] at htx
    rw [show ∑ i : Fin n, (if (jy : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ) then
        v i.succ ^ p - v i.castSucc ^ p else 0) = v jx ^ p - v jy ^ p by linarith]
    exact le_abs_self _

private lemma layer_cake_finset_sum {V : Type*} (B : Finset V) (μ : V → ℝ) {p : ℝ} (hp : 1 < p)
    {f : V → ℝ} (hf_nn : ∀ x ∈ B, 0 ≤ f x) :
    ∃ (n : ℕ) (v : Fin (n + 1) → ℝ),
      StrictMono v ∧ v 0 = 0 ∧
      (∑ x ∈ B, μ x * f x ^ p =
        ∑ i : Fin n, (v i.succ ^ p - v i.castSucc ^ p) *
          measureSet μ (by classical exact B.filter (v i.succ ≤ f ·))) ∧
      (∀ (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → V → ℝ),
        (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → 0 ≤ ω x y) →
        ∑ i : Fin n, (v i.succ ^ p - v i.castSucc ^ p) *
          relEdgeBoundary G ω B (by classical exact B.filter (v i.succ ≤ f ·)) ≤
        ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |f x ^ p - f y ^ p|) := by
  classical
  have hp0 : 0 < p := by linarith
  let S : Finset ℝ := insert 0 (B.image f)
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  let n : ℕ := S.card - 1
  have hcard : S.card = n + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0S⟩)).symm
  let e : Fin (n + 1) ≃o S := S.orderIsoOfFin hcard
  let v : Fin (n + 1) → ℝ := fun i ↦ (e i : ℝ)
  have hv_strict : StrictMono v := fun _ _ hij ↦ e.strictMono hij
  have hv_nn : ∀ i : Fin (n + 1), 0 ≤ v i := fun i ↦ by
    rcases Finset.mem_insert.mp (e i).2 with h0 | him
    · exact h0.ge
    · obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp him
      dsimp only [v]; rw [← hfx]; exact hf_nn x hx
  have hv_zero : v 0 = 0 := by
    let j0 : Fin (n + 1) := e.symm ⟨0, h0S⟩
    have hj0 : v j0 = 0 := by simp [v, j0]
    exact le_antisymm (hj0 ▸ hv_strict.monotone (Fin.zero_le j0)) (hv_nn 0)
  have hv_mem : ∀ x ∈ B, ∃ j : Fin (n + 1), f x = v j := fun x hx ↦
    ⟨e.symm ⟨f x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hx)⟩, by simp [v]⟩
  have htele : ∀ j : Fin (n + 1),
      ∑ i : Fin n, (if v i.succ ≤ v j then v i.succ ^ p - v i.castSucc ^ p else 0) =
        v j ^ p := fun j ↦ by
    have hiff : ∀ i : Fin n, v i.succ ≤ v j ↔ (i : ℕ) < (j : ℕ) := fun i ↦ by
      rw [hv_strict.le_iff_le]
      change (i : ℕ) + 1 ≤ (j : ℕ) ↔ (i : ℕ) < (j : ℕ); omega
    simp_rw [hiff]; exact tele_fin_rpow hv_zero hp0.ne' j.1 j.2
  refine ⟨n, v, hv_strict, hv_zero, ?_, ?_⟩
  · have hstep1 : ∀ x ∈ B, μ x * f x ^ p =
        ∑ i : Fin n, if v i.succ ≤ f x then (v i.succ ^ p - v i.castSucc ^ p) * μ x else 0 := by
      intro x hx
      obtain ⟨j, hj⟩ := hv_mem x hx
      rw [hj, ← htele j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [measureSet_def, Finset.mul_sum, Finset.sum_filter]
  · intro G _ ω hω
    have hrhs_eq : ∀ i : Fin n,
        (v i.succ ^ p - v i.castSucc ^ p) * relEdgeBoundary G ω B (B.filter (v i.succ ≤ f ·)) =
        ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x),
          if v i.succ ≤ f x ∧ f y < v i.succ then
            (v i.succ ^ p - v i.castSucc ^ p) * ω x y else 0 := by
      intro i
      rw [relEdgeBoundary_eq_sum G ω B (B.filter (v i.succ ≤ f ·)), Finset.mul_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hfx : v i.succ ≤ f x
      · rw [show (if v i.succ ≤ f x then _ else _) =
            (v i.succ ^ p - v i.castSucc ^ p) *
              ∑ y ∈ (B \ B.filter (v i.succ ≤ f ·)).filter (G.Adj x), ω x y by simp [hfx]]
        have hsdiff : (B \ B.filter (v i.succ ≤ f ·)).filter (G.Adj x) =
            (B.filter (G.Adj x)).filter (fun y ↦ f y < v i.succ) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_le]; tauto
        rw [Finset.mul_sum, hsdiff, Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [hfx]
      · simp [hfx]
    rw [Finset.sum_congr rfl (fun i _ ↦ hrhs_eq i), Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
    have hpull : ∑ i : Fin n, (if v i.succ ≤ f x ∧ f y < v i.succ then
          (v i.succ ^ p - v i.castSucc ^ p) * ω x y else 0) =
        ω x y * ∑ i : Fin n, (if v i.succ ≤ f x ∧ f y < v i.succ then
          v i.succ ^ p - v i.castSucc ^ p else 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ (hω x hx y hyB (Finset.mem_filter.mp hy).2)
    obtain ⟨jx, hjx⟩ := hv_mem x hx; obtain ⟨jy, hjy⟩ := hv_mem y hyB; rw [hjx, hjy]
    have hcond : ∀ i : Fin n, (v i.succ ≤ v jx ∧ v jy < v i.succ) ↔
        (jy : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ) := fun i ↦ by
      rw [hv_strict.le_iff_le, hv_strict.lt_iff_lt]
      change ((i : ℕ) + 1 ≤ (jx : ℕ) ∧ (jy : ℕ) < (i : ℕ) + 1) ↔
        (jy : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (jx : ℕ); omega
    simp_rw [hcond]; exact tele_fin_interval_le hv_zero hp0.ne' jx jy

private lemma sum_edge_rpow_add_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableRel G.Adj] {ω : V → V → ℝ} {μ : V → ℝ} {C₀ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (B : Finset V) (f : V → ℝ)
    (hf_nn : ∀ x ∈ B, 0 ≤ f x) :
    ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * (f x ^ p + f y ^ p) ≤
      2 * C₀ ^ 3 * ∑ x ∈ B, μ x * f x ^ p := by
  have hC₀ : 0 < C₀ := hG1.pos
  have hdeg_wt : ∀ z : V, ∀ S : Finset V, (∀ w ∈ S, G.Adj z w) →
      ∀ φ : V → ℝ, (∀ w ∈ S, φ w ≤ C₀) → ∑ w ∈ S, φ w ≤ C₀ ^ 2 := fun z S hS φ hφ ↦
    calc ∑ w ∈ S, φ w
        ≤ ∑ _w ∈ S, C₀ := Finset.sum_le_sum hφ
      _ = (S.card : ℝ) * C₀ := by simp
      _ ≤ (G.degree z : ℝ) * C₀ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card fun w hw ↦
            (G.mem_neighborFinset z w).mpr (hS w hw)) hC₀.le
      _ ≤ C₀ * C₀ := mul_le_mul_of_nonneg_right (hG1.degree_le z) hC₀.le
      _ = C₀ ^ 2 := by ring
  have hC₀_mul : ∀ x ∈ B, C₀ ^ 2 * f x ^ p ≤ C₀ ^ 3 * (μ x * f x ^ p) := fun x hx ↦ by
    have h1 : 1 ≤ C₀ * μ x := by
      simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hC₀).mp (hG1.inv_le_measure x)
    calc C₀ ^ 2 * f x ^ p = C₀ ^ 2 * 1 * f x ^ p := by ring
      _ ≤ C₀ ^ 2 * (C₀ * μ x) * f x ^ p := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (sq_nonneg C₀)) (Real.rpow_nonneg (hf_nn x hx) p)
      _ = C₀ ^ 3 * (μ x * f x ^ p) := by ring
  have hsum_split :
      (∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * (f x ^ p + f y ^ p)) =
      (∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * f x ^ p) +
      (∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * f y ^ p) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  have h1 : ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * f x ^ p ≤
      C₀ ^ 3 * ∑ x ∈ B, μ x * f x ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x hx ↦ ?_; rw [← Finset.sum_mul]
    have hbd := hdeg_wt x (B.filter (G.Adj x)) (fun y hy ↦ (Finset.mem_filter.mp hy).2)
      (fun y ↦ ω x y) (fun y hy ↦ hG1.weight_le (Finset.mem_filter.mp hy).2)
    exact (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (hf_nn x hx) p)).trans (hC₀_mul x hx)
  have h2 : ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * f y ^ p ≤
      C₀ ^ 3 * ∑ x ∈ B, μ x * f x ^ p := by
    have hswap : (∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * f y ^ p) =
        ∑ y ∈ B, (∑ x ∈ B.filter (fun x ↦ G.Adj x y), ω x y) * f y ^ p := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    rw [hswap, Finset.mul_sum]; refine Finset.sum_le_sum fun y hy ↦ ?_
    have hbd := hdeg_wt y (B.filter (fun x ↦ G.Adj x y))
      (fun x hx ↦ (Finset.mem_filter.mp hx).2.symm)
      (fun x ↦ ω x y) (fun x hx ↦ hG1.weight_le (Finset.mem_filter.mp hx).2)
    exact (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (hf_nn y hy) p)).trans (hC₀_mul y hy)
  linarith [hsum_split]

private lemma local_poincare_holder_step {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableRel G.Adj] {ω : V → V → ℝ} {μ : V → ℝ} {C₀ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hp : 1 < p) (B : Finset V) (f : V → ℝ)
    (hf_nn : ∀ x ∈ B, 0 ≤ f x) :
    ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |f x ^ p - f y ^ p| ≤
      p * 2 ^ (1 + 1 / p.conjExponent) * (C₀ ^ 3) ^ (1 / p.conjExponent) *
        (∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |f y - f x| ^ p) ^ (1 / p) *
        (∑ x ∈ B, μ x * f x ^ p) ^ (1 / p.conjExponent) := by
  have hC₀ : 0 < C₀ := hG1.pos
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p.conjExponent := by linarith [conjExponent_gt_one hp]
  let M_p : ℝ := ∑ x ∈ B, μ x * f x ^ p
  let E_p : ℝ := ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |f y - f x| ^ p
  have hM_nn : 0 ≤ M_p := Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hG1.measure_pos x).le (Real.rpow_nonneg (hf_nn x hx) p)
  have hE_nn : 0 ≤ E_p := ball_energy_nonneg hG1 B f
  let E : Finset (V × V) := (B ×ˢ B).filter (fun e ↦ G.Adj e.1 e.2)
  have hsum_E : ∀ F : V → V → ℝ,
      ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), F x y = ∑ e ∈ E, F e.1 e.2 := by
    intro F
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_product' (s := B) (t := B) (f := fun x y ↦ if G.Adj x y then F x y else 0),
      Finset.sum_filter]
  let w : V × V → ℝ := fun e ↦ if G.Adj e.1 e.2 then ω e.1 e.2 else 0
  have hw_nn : ∀ e, 0 ≤ w e := fun e ↦ by
    dsimp only [w]; split_ifs with he
    · exact (inv_pos.mpr hC₀).le.trans (hG1.inv_le_weight he)
    · exact le_rfl
  have hω_nn : ∀ e ∈ E, 0 ≤ ω e.1 e.2 := fun e he ↦
    (inv_pos.mpr hC₀).le.trans (hG1.inv_le_weight (Finset.mem_filter.mp he).2)
  have hdiff_pow : ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |f x ^ p - f y ^ p| ≤
      p * ∑ e ∈ E, w e * |f e.2 - f e.1| * (f e.1 ^ (p - 1) + f e.2 ^ (p - 1)) := by
    rw [hsum_E, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have heB := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hadj := (Finset.mem_filter.mp he).2
    have hmul := mul_le_mul_of_nonneg_left
      (abs_rpow_sub_rpow_le (hf_nn e.1 heB.1) (hf_nn e.2 heB.2) hp) (hω_nn e he)
    refine hmul.trans_eq ?_
    rw [show w e = ω e.1 e.2 by simp [w, hadj], abs_sub_comm (f e.1) (f e.2)]
    ring
  have hG_nn : ∀ e ∈ E, 0 ≤ f e.1 ^ (p - 1) + f e.2 ^ (p - 1) := fun e he ↦ by
    have heB := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    exact add_nonneg (Real.rpow_nonneg (hf_nn e.1 heB.1) (p - 1))
      (Real.rpow_nonneg (hf_nn e.2 heB.2) (p - 1))
  have hholder := sum_mul_le_lpNorm_mul (μ := w) (A := E) hp hw_nn
    (f := fun e : V × V ↦ |f e.2 - f e.1|) (fun _ _ ↦ abs_nonneg _) hG_nn
  have hlp1_eq : lpNorm w E p (fun e ↦ |f e.2 - f e.1|) = E_p ^ (1 / p) := by
    rw [lpNorm_def]; congr 1; dsimp only [E_p]; rw [hsum_E]
    exact Finset.sum_congr rfl fun e he ↦ by simp [w, (Finset.mem_filter.mp he).2]
  have hsum_q : ∑ e ∈ E, w e * |f e.1 ^ (p - 1) + f e.2 ^ (p - 1)| ^ p.conjExponent ≤
      2 ^ (p.conjExponent + 1) * C₀ ^ 3 * M_p := by
    have h1 : ∀ e ∈ E, w e * |f e.1 ^ (p - 1) + f e.2 ^ (p - 1)| ^ p.conjExponent ≤
        2 ^ p.conjExponent * (ω e.1 e.2 * (f e.1 ^ p + f e.2 ^ p)) := by
      intro e he
      have heB := Finset.mem_product.mp (Finset.mem_filter.mp he).1
      have ha_nn : 0 ≤ f e.1 ^ (p - 1) := Real.rpow_nonneg (hf_nn e.1 heB.1) (p - 1)
      have hb_nn : 0 ≤ f e.2 ^ (p - 1) := Real.rpow_nonneg (hf_nn e.2 heB.2) (p - 1)
      rw [show w e = ω e.1 e.2 by simp [w, (Finset.mem_filter.mp he).2],
        abs_of_nonneg (add_nonneg ha_nn hb_nn)]
      have hadd := add_rpow_le_two_rpow_mul ha_nn hb_nn hq0.le
      rw [← Real.rpow_mul (hf_nn e.1 heB.1), ← Real.rpow_mul (hf_nn e.2 heB.2),
        conjExponent_eq_div hp, mul_div_cancel₀ _ (sub_ne_zero.mpr hp.ne'),
        ← conjExponent_eq_div hp] at hadd
      exact (mul_le_mul_of_nonneg_left hadd (hω_nn e he)).trans_eq (by ring)
    calc ∑ e ∈ E, w e * |f e.1 ^ (p - 1) + f e.2 ^ (p - 1)| ^ p.conjExponent
        ≤ ∑ e ∈ E, 2 ^ p.conjExponent * (ω e.1 e.2 * (f e.1 ^ p + f e.2 ^ p)) :=
          Finset.sum_le_sum h1
      _ = 2 ^ p.conjExponent * ∑ e ∈ E, ω e.1 e.2 * (f e.1 ^ p + f e.2 ^ p) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 ^ p.conjExponent * (2 * C₀ ^ 3 * M_p) := by
          rw [← hsum_E (fun x y ↦ ω x y * (f x ^ p + f y ^ p))]
          exact mul_le_mul_of_nonneg_left (sum_edge_rpow_add_le hG1 B f hf_nn) (by positivity)
      _ = 2 ^ (p.conjExponent + 1) * C₀ ^ 3 * M_p := by
          rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  have hlp2_le : lpNorm w E p.conjExponent (fun e ↦ f e.1 ^ (p - 1) + f e.2 ^ (p - 1)) ≤
      2 ^ (1 + 1 / p.conjExponent) * (C₀ ^ 3) ^ (1 / p.conjExponent) *
        M_p ^ (1 / p.conjExponent) := by
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun e _ ↦
      mul_nonneg (hw_nn e) (Real.rpow_nonneg (abs_nonneg _) _)) hsum_q (one_div_nonneg.mpr hq0.le)
    rw [← lpNorm_def] at hpow; refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) hM_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity),
      show (p.conjExponent + 1) * (1 / p.conjExponent) = 1 + 1 / p.conjExponent by
        field_simp [hq0.ne']]
  calc ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |f x ^ p - f y ^ p|
      ≤ p * ∑ e ∈ E, w e * |f e.2 - f e.1| * (f e.1 ^ (p - 1) + f e.2 ^ (p - 1)) := hdiff_pow
    _ ≤ p * (lpNorm w E p (fun e ↦ |f e.2 - f e.1|) *
          lpNorm w E p.conjExponent (fun e ↦ f e.1 ^ (p - 1) + f e.2 ^ (p - 1))) :=
        mul_le_mul_of_nonneg_left hholder hp0.le
    _ ≤ p * (E_p ^ (1 / p) *
          (2 ^ (1 + 1 / p.conjExponent) * (C₀ ^ 3) ^ (1 / p.conjExponent) *
            M_p ^ (1 / p.conjExponent))) := by
        rw [hlp1_eq]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlp2_le (Real.rpow_nonneg hE_nn _)) hp0.le
    _ = p * 2 ^ (1 + 1 / p.conjExponent) * (C₀ ^ 3) ^ (1 / p.conjExponent) *
          E_p ^ (1 / p) * M_p ^ (1 / p.conjExponent) := by ring

private lemma local_poincare_nonneg_half {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableRel G.Adj] {ω : V → V → ℝ} {μ : V → ℝ} {C₀ C₂ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG3 : HasRelIsoperimetry G ω μ C₂) (hp : 1 < p)
    {x₀ : V} {R : ℝ} (hR : 1 ≤ R) {f : V → ℝ}
    (hf_nn : ∀ x ∈ graphBall G x₀ R, 0 ≤ f x)
    (hf_half : measureSet μ (by classical exact (graphBall G x₀ R).filter (0 < f ·)) ≤
      measureSet μ (graphBall G x₀ R) / 2) :
    ∑ x ∈ graphBall G x₀ R, μ x * f x ^ p ≤
      (2 ^ (1 + 1 / p.conjExponent) * C₂ * p * (C₀ ^ 3) ^ (1 / p.conjExponent)) ^ p * R ^ p *
        ∑ x ∈ graphBall G x₀ R, ∑ y ∈ (graphBall G x₀ R).filter (G.Adj x),
          ω x y * |f y - f x| ^ p := by
  classical
  let B : Finset V := graphBall G x₀ R
  have hp0 : 0 < p := by linarith
  have hC₀ : 0 < C₀ := hG1.pos
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one hG3.one_le
  have hR0 : 0 < R := by linarith
  let M_p : ℝ := ∑ x ∈ B, μ x * f x ^ p
  let E_p : ℝ := ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |f y - f x| ^ p
  let A : ℝ := 2 ^ (1 + 1 / p.conjExponent) * C₂ * p * (C₀ ^ 3) ^ (1 / p.conjExponent)
  have hA : 0 < A := by positivity
  have hE_nn : 0 ≤ E_p := ball_energy_nonneg hG1 B f
  have hM_nn : 0 ≤ M_p := Finset.sum_nonneg fun x hx ↦
    mul_nonneg (hG1.measure_pos x).le (Real.rpow_nonneg (hf_nn x hx) p)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · change M_p ≤ _; rw [← hM0]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hA.le p) (Real.rpow_nonneg hR0.le p)) hE_nn
  obtain ⟨n, v, hv_strict, hv_zero, hlayer, hbdry⟩ := layer_cake_finset_sum B μ hp hf_nn
  have hμ_nn : ∀ x ∈ B, 0 ≤ μ x := fun x _ ↦ (hG1.measure_pos x).le
  have hstep1 : M_p ≤ C₂ * R * ∑ i : Fin n, (v i.succ ^ p - v i.castSucc ^ p) *
      relEdgeBoundary G ω B (B.filter (v i.succ ≤ f ·)) := by
    rw [show M_p = ∑ x ∈ B, μ x * f x ^ p from rfl, hlayer, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hvi_pos : 0 < v i.succ := hv_zero ▸ hv_strict i.succ_pos
    have hdiff_nn : 0 ≤ v i.succ ^ p - v i.castSucc ^ p := sub_nonneg.mpr
      (Real.rpow_le_rpow (hv_zero ▸ hv_strict.monotone (Fin.zero_le _))
        (hv_strict.monotone i.castSucc_le_succ) hp0.le)
    let A_i : Finset V := B.filter (v i.succ ≤ f ·)
    have hAi_sub : A_i ⊆ B.filter (0 < f ·) := fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        lt_of_lt_of_le hvi_pos (Finset.mem_filter.mp hx).2⟩
    have hAi_half : measureSet μ A_i ≤ measureSet μ B / 2 :=
      (measureSet_mono hAi_sub fun x hx ↦ hμ_nn x (Finset.mem_filter.mp hx).1).trans hf_half
    have hAi_compl : measureSet μ A_i ≤ measureSet μ (B \ A_i) := by
      rw [measureSet_sdiff μ (Finset.filter_subset _ B)]; linarith
    have hiso := hG3.min_measureSet_le hR (A := A_i) (Finset.filter_subset _ B)
    rw [min_eq_left hAi_compl] at hiso
    calc (v i.succ ^ p - v i.castSucc ^ p) * measureSet μ A_i
        ≤ (v i.succ ^ p - v i.castSucc ^ p) * (C₂ * R * relEdgeBoundary G ω B A_i) :=
          mul_le_mul_of_nonneg_left hiso hdiff_nn
      _ = C₂ * R * ((v i.succ ^ p - v i.castSucc ^ p) * relEdgeBoundary G ω B A_i) := by ring
  have hω_nn : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → 0 ≤ ω x y := fun _ _ _ _ hadj ↦
    (inv_pos.mpr hC₀).le.trans (hG1.inv_le_weight hadj)
  have hboot : M_p ≤ A * R * E_p ^ (1 / p) * M_p ^ (1 / p.conjExponent) := by
    have h1 := hstep1.trans (mul_le_mul_of_nonneg_left
      ((hbdry G ω hω_nn).trans (local_poincare_holder_step hG1 hp B f hf_nn))
      (mul_nonneg hC₂.le hR0.le))
    refine h1.trans_eq ?_; dsimp only [A, E_p, M_p]; ring
  have hM_factor : M_p = M_p ^ (1 / p) * M_p ^ (1 / p.conjExponent) := by
    rw [← Real.rpow_add hM_pos, inv_add_inv_conjExponent hp, Real.rpow_one]
  conv_lhs at hboot => rw [hM_factor]
  have hM_rpow_le :=
    le_of_mul_le_mul_right hboot (Real.rpow_pos_of_pos hM_pos (1 / p.conjExponent))
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hM_nn _) hM_rpow_le hp0.le
  rw [← Real.rpow_mul hM_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg hA.le hR0.le) (Real.rpow_nonneg hE_nn _),
    Real.mul_rpow hA.le hR0.le, ← Real.rpow_mul hE_nn, one_div_mul_cancel hp0.ne',
    Real.rpow_one] at hfinal
  exact hfinal

/-- Local $\ell^p$-Poincaré inequality under bounded geometry `(G1)` and relative isoperimetry
`(G3)`: for every $p > 1$, there exists a constant $C_P > 0$ depending only on $p$, $C_0$, and
$C_2$ such that on every closed ball $B(x_0, R)$ with $R \ge 1$ and every $u : V \to \mathbb{R}$,
$\sum_{x \in B(x_0, R)} \mu(x) |u(x) - u_{B(x_0, R)}|^p \le
C_P R^p \sum_{x \in B(x_0, R)} \sum_{y \in B(x_0, R),\, y \sim x} \omega_{xy} |u(y) - u(x)|^p$. -/
theorem local_poincare {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} {μ : V → ℝ} {C₀ C₂ p : ℝ} (hG1 : HasBoundedGeometry G ω μ C₀)
    (hG3 : HasRelIsoperimetry G ω μ C₂) (hp : 1 < p) :
    ∃ C_P > 0, ∀ (x₀ : V) (R : ℝ), 1 ≤ R → ∀ u : V → ℝ,
      ∑ x ∈ graphBall G x₀ R, μ x * |u x - weightedAvg μ (graphBall G x₀ R) u| ^ p ≤
        C_P * R ^ p * ballEdgeEnergy G ω p (graphBall G x₀ R) u := by
  have hp0 : 0 < p := by linarith
  have hC₀ : 0 < C₀ := hG1.pos
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one hG3.one_le
  let A : ℝ := 2 ^ (1 + 1 / p.conjExponent) * C₂ * p * (C₀ ^ 3) ^ (1 / p.conjExponent)
  have hA : 0 < A := by positivity
  let C_P : ℝ := 2 ^ (p + 1) * (2 * A ^ p)
  refine ⟨C_P, by positivity, fun x₀ R hR u ↦ ?_⟩
  classical
  rw [ballEdgeEnergy_eq_sum]
  let B : Finset V := graphBall G x₀ R
  have hB : B.Nonempty := ⟨x₀, self_mem_graphBall G x₀ (by linarith)⟩
  have hμ_pos : ∀ x ∈ B, 0 < μ x := fun x _ ↦ hG1.measure_pos x
  have hμ_nn : ∀ x ∈ B, 0 ≤ μ x := fun x _ ↦ (hG1.measure_pos x).le
  obtain ⟨m, hm_gt, hm_lt⟩ := exists_weighted_median B hB μ hμ_pos u
  let f : V → ℝ := fun x ↦ posPart (u x - m)
  let g : V → ℝ := fun x ↦ posPart (m - u x)
  have hf_filt : B.filter (0 < f ·) = B.filter (m < u ·) := Finset.filter_congr fun x _ ↦ by
    simp only [f, posPart_def, lt_max_iff, lt_irrefl, or_false, sub_pos]
  have hg_filt : B.filter (0 < g ·) = B.filter (u · < m) := Finset.filter_congr fun x _ ↦ by
    simp only [g, posPart_def, lt_max_iff, lt_irrefl, or_false, sub_pos]
  have hf_poinc := local_poincare_nonneg_half hG1 hG3 hp hR
    (fun _ _ ↦ posPart_nonneg _) (hf_filt ▸ hm_gt)
  have hg_poinc := local_poincare_nonneg_half hG1 hG3 hp hR
    (fun _ _ ↦ posPart_nonneg _) (hg_filt ▸ hm_lt)
  have hE_lip : ∀ h : V → ℝ, (∀ x y, |h y - h x| ≤ |u y - u x|) →
      ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |h y - h x| ^ p ≤
        ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p := fun h hlip ↦
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hlip x y) hp0.le)
      ((inv_pos.mpr hC₀).le.trans (hG1.inv_le_weight (Finset.mem_filter.mp hy).2))
  have hE_f := hE_lip f fun x y ↦ (abs_posPart_sub_posPart_le _ _).trans_eq (by ring_nf)
  have hE_g := hE_lip g fun x y ↦ (abs_posPart_sub_posPart_le _ _).trans_eq
    (by rw [show (m - u y) - (m - u x) = -(u y - u x) by ring, abs_neg])
  have hfg_abs : ∀ x : V, |u x - m| ^ p = f x ^ p + g x ^ p := fun x ↦ by
    dsimp only [f, g]; rcases le_total m (u x) with hle | hge
    · rw [posPart_eq_self (sub_nonneg.mpr hle), posPart_of_nonpos (sub_nonpos.mpr hle),
        abs_of_nonneg (sub_nonneg.mpr hle), Real.zero_rpow hp0.ne', add_zero]
    · rw [posPart_of_nonpos (sub_nonpos.mpr hge), posPart_eq_self (sub_nonneg.mpr hge),
        abs_of_nonpos (sub_nonpos.mpr hge), neg_sub, Real.zero_rpow hp0.ne', zero_add]
  have hm_bound : ∑ x ∈ B, μ x * |u x - m| ^ p ≤
      (2 * A ^ p) * R ^ p * ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p := by
    have hsplit : ∑ x ∈ B, μ x * |u x - m| ^ p =
        (∑ x ∈ B, μ x * f x ^ p) + ∑ x ∈ B, μ x * g x ^ p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hfg_abs x, mul_add]
    have h1 := hf_poinc.trans (mul_le_mul_of_nonneg_left hE_f (by positivity))
    have h2 := hg_poinc.trans (mul_le_mul_of_nonneg_left hE_g (by positivity))
    rw [hsplit]; linarith
  have hjensen := measureSet_mul_abs_weightedAvg_sub_rpow_le hμ_nn
    (measureSet_pos_of_nonempty hB hμ_pos) hp u m
  have havg_bound : ∑ x ∈ B, μ x * |u x - weightedAvg μ B u| ^ p ≤
      2 ^ (p + 1) * ∑ x ∈ B, μ x * |u x - m| ^ p := by
    have hterm : ∀ x ∈ B, |u x - weightedAvg μ B u| ^ p ≤
        2 ^ p * (|u x - m| ^ p + |weightedAvg μ B u - m| ^ p) := fun x _ ↦
      (Real.rpow_le_rpow (abs_nonneg _)
        (by rw [show u x - weightedAvg μ B u = (u x - m) - (weightedAvg μ B u - m) by ring]
            exact abs_sub _ _) hp0.le).trans
        (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hp0.le)
    calc ∑ x ∈ B, μ x * |u x - weightedAvg μ B u| ^ p
        ≤ ∑ x ∈ B, μ x * (2 ^ p * (|u x - m| ^ p + |weightedAvg μ B u - m| ^ p)) :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hterm x hx) (hμ_nn x hx)
      _ = 2 ^ p * ((∑ x ∈ B, μ x * |u x - m| ^ p) +
            measureSet μ B * |weightedAvg μ B u - m| ^ p) := by
          rw [measureSet_def, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ 2 ^ p * ((∑ x ∈ B, μ x * |u x - m| ^ p) + ∑ x ∈ B, μ x * |u x - m| ^ p) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hjensen) (by positivity)
      _ = 2 ^ (p + 1) * ∑ x ∈ B, μ x * |u x - m| ^ p := by
          rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  calc ∑ x ∈ B, μ x * |u x - weightedAvg μ B u| ^ p
      ≤ 2 ^ (p + 1) * ∑ x ∈ B, μ x * |u x - m| ^ p := havg_bound
    _ ≤ 2 ^ (p + 1) * ((2 * A ^ p) * R ^ p *
          ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p) :=
        mul_le_mul_of_nonneg_left hm_bound (by positivity)
    _ = C_P * R ^ p * ∑ x ∈ B, ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p := by
        dsimp only [C_P]; ring

end LocalPoincare

end Papers.arxiv_2607_08405
