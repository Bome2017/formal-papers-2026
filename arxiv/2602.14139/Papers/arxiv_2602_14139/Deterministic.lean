/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia,
   "Subgradient Gliding Method for Nonsmooth Convex Optimization", arXiv:2602.14139,
   https://arxiv.org/abs/2602.14139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14139.Defs

/-!
# Deterministic Convergence of the Subgradient Gliding Method (Sections 3 and 4)

Formalization of Sections 3 and 4 of Zhu–Zhang–Xia (*Subgradient Gliding Method for Nonsmooth
Convex Optimization*, `arXiv:2602.14139`) under standard Lean axioms: Theorems `\label{thm2}`,
and classical PSG specializations
`\label{PSG_special1}`, `\label{PSG_special2}`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open BigOperators Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2602_14139

/-! ### 1. Accessors and shared helpers -/

private lemma c2_mem {t : ℕ} {β : ℕ → ℝ} (h : ConditionC2 t β) {s : ℕ}
    (hs : s ∈ Finset.Icc 1 t) : 0 < β s ∧ β s < 1 := conditionC2_iff.mp h s hs
private lemma c2_le1 {t : ℕ} {β : ℕ → ℝ} (h : ConditionC2 t β) :
    ∀ s ∈ Finset.Icc 1 t, 0 < β s ∧ β s ≤ 1 := fun _ hs ↦ ⟨(c2_mem h hs).1, (c2_mem h hs).2.le⟩
private lemma c2p_pos {t : ℕ} {c : ℝ} {β : ℕ → ℝ} (h : ConditionC2Plus t c β) : 0 < c :=
  (conditionC2Plus_iff.mp h).1
private lemma c2p_mem {t : ℕ} {c : ℝ} {β : ℕ → ℝ} (h : ConditionC2Plus t c β) {s : ℕ}
    (hs : s ∈ Finset.Icc 1 t) : c ≤ β s ∧ β s < 1 := (conditionC2Plus_iff.mp h).2 s hs
private lemma c2p_le1 {t : ℕ} {c : ℝ} {β : ℕ → ℝ} (h : ConditionC2Plus t c β) :
    ∀ s ∈ Finset.Icc 1 t, c ≤ β s ∧ β s ≤ 1 := fun _ hs ↦ ⟨(c2p_mem h hs).1, (c2p_mem h hs).2.le⟩
private lemma mem_Icc_succ {t s : ℕ} (hs : s ∈ Finset.Icc 1 t) : s ∈ Finset.Icc 1 (t + 1) :=
  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hs).2⟩
private lemma mem_Icc_sub {a b t s : ℕ} (ha : 1 ≤ a) (hb : b ≤ t)
    (hs : s ∈ Finset.Icc a b) : s ∈ Finset.Icc 1 t :=
  Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans hb⟩
private lemma sup'_norm_nonneg {H : Type*} [SeminormedAddGroup H] {t : ℕ} (ht : 1 ≤ t)
    (g : ℕ → H) :
    0 ≤ (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖) :=
  (norm_nonneg (g 1)).trans (Finset.le_sup' (fun i ↦ ‖g i‖) (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))
private lemma c2p_interior {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Set H} {f : H → ℝ} {t : ℕ} {c : ℝ} {α β : ℕ → ℝ} {x y z g : ℕ → H}
    (hc : IsClosed X) (hv : Convex ℝ X) (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β)
    (htr : IsSubgradGlidingTraj X f t α β x y z g) :
    ∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X := fun _ hs ↦ htr.mem_interior_of_le hc hv hx1
  (fun _ h ↦ ((c2p_pos hC2p).trans_le (c2p_mem hC2p h).1).le) (fun _ h ↦ (c2p_mem hC2p h).2) hs
private lemma div_le_of_mul_le_sum {ι : Type*} {S : Finset ι} {w : ι → ℝ} {a W rhs : ℝ}
    (hW : 0 < W) (hW_le : W ≤ ∑ s ∈ S, w s) (hrhs : 0 ≤ rhs) (h : (∑ s ∈ S, w s) * a ≤ rhs) :
    a ≤ rhs / W := (le_or_gt a 0).elim (fun ha ↦ ha.trans (div_nonneg hrhs hW.le)) fun ha ↦
  (le_div_iff₀ hW).mpr
    (by simpa [mul_comm] using (mul_le_mul_of_nonneg_right hW_le ha.le).trans h)
private lemma best_iterate_div_le {ι : Type*} {S : Finset ι} (hne : S.Nonempty) {f w : ι → ℝ}
    {c0 W rhs : ℝ} (hw : ∀ s ∈ S, 0 ≤ w s) (hW : 0 < W) (hW_le : W ≤ ∑ s ∈ S, w s)
    (hrhs : 0 ≤ rhs) (hsum : ∑ s ∈ S, w s * (f s - c0) ≤ rhs) : S.inf' hne f - c0 ≤ rhs / W :=
  div_le_of_mul_le_sum hW hW_le hrhs <| by rw [Finset.sum_mul]; exact (Finset.sum_le_sum fun s hs ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_right (Finset.inf'_le f hs) c0) (hw s hs)).trans hsum
private lemma ergodic_and_best_of_sum_le {H : Type*} [AddCommGroup H] [Module ℝ H] {X : Set H}
    {f : H → ℝ} {t : ℕ} (ht : 1 ≤ t) {w : ℕ → ℝ} {x : ℕ → H} {xStar : H} {W rhs : ℝ}
    (hf : ConvexOn ℝ X f) (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) (hW : 0 < W)
    (hW_le : W ≤ ∑ s ∈ Finset.Icc 1 t, w s) (hx : ∀ s ∈ Finset.Icc 1 t, x s ∈ X)
    (hrhs : 0 ≤ rhs) (hsum : ∑ s ∈ Finset.Icc 1 t, w s * (f (x s) - f xStar) ≤ rhs) :
    (f (glidingErgodicAvg t w x) - f xStar ≤ rhs / W) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        rhs / W) := by
  refine ⟨div_le_of_mul_le_sum hW hW_le hrhs ?_,
    best_iterate_div_le (Finset.nonempty_Icc.mpr ht) hw hW hW_le hrhs hsum⟩
  set S := ∑ s ∈ Finset.Icc 1 t, w s; have hS : 0 < S := hW.trans_le hW_le
  have hj := mul_le_mul_of_nonneg_left (convexOn_glidingErgodicAvg_le hf hw hS hx) hS.le
  rw [← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul] at hj
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum; linarith
private lemma inner_sgm_step_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Set H} {xStar xs xnext ynext znext gs : H} {αs βs : ℝ}
    (hxStar : xStar ∈ X) (hy : ynext = xs - αs • gs)
    (hz : znext = Optimization.metricProj X ynext)
    (hx_next : xnext = (1 - βs) • xs + βs • znext) (hα : 0 < αs) (hβ0 : 0 < βs)
    (hβ1 : βs ≤ 1) : ⟪gs, xs - xStar⟫_ℝ ≤
      (2 * αs * βs)⁻¹ * (‖xs - xStar‖ ^ 2 - ‖xnext - xStar‖ ^ 2) + (αs / 2) * ‖gs‖ ^ 2 := by
  set u := xs - xStar; set v := znext - xStar
  have hy_sq : ‖ynext - xStar‖ ^ 2 = ‖u‖ ^ 2 - 2 * αs * ⟪gs, u⟫_ℝ + αs ^ 2 * ‖gs‖ ^ 2 := by
    rw [show ynext - xStar = u - αs • gs by rw [hy]; module, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg hα.le, real_inner_smul_right, real_inner_comm]; ring
  have hz_sq : ‖v‖ ^ 2 ≤ ‖ynext - xStar‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [v, hz, hy, Optimization.projSubgradStep_def] using
      Optimization.norm_projSubgradStep_sub_le αs gs xs hxStar) 2
  have hx_sq : ‖xnext - xStar‖ ^ 2 ≤ (1 - βs) * ‖u‖ ^ 2 + βs * ‖v‖ ^ 2 := by
    have h1 : ‖(1 - βs) • u + βs • v‖ ^ 2 = (1 - βs) ^ 2 * ‖u‖ ^ 2 +
        2 * (1 - βs) * βs * ⟪u, v⟫_ℝ + βs ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ1),
        Real.norm_of_nonneg hβ0.le, real_inner_smul_left, real_inner_smul_right]; ring
    rw [show xnext - xStar = (1 - βs) • u + βs • v by rw [hx_next]; module]
    nlinarith [norm_sub_sq_real u v,
      mul_nonneg (mul_nonneg hβ0.le (sub_nonneg.mpr hβ1)) (sq_nonneg ‖u - v‖)]
  have hm := mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hz_sq hβ0.le] :
    βs * (2 * αs * ⟪gs, u⟫_ℝ - αs ^ 2 * ‖gs‖ ^ 2) ≤ ‖u‖ ^ 2 - ‖xnext - xStar‖ ^ 2)
    (inv_nonneg.mpr (by positivity : 0 ≤ 2 * αs * βs))
  rw [show (2 * αs * βs)⁻¹ * (βs * (2 * αs * ⟪gs, u⟫_ℝ - αs ^ 2 * ‖gs‖ ^ 2)) =
    ⟪gs, u⟫_ℝ - (αs / 2) * ‖gs‖ ^ 2 by field_simp [hα.ne', hβ0.ne']] at hm; linarith
private lemma telescoping_weighted_norm_sq_bound {a b : ℕ} (hab : a ≤ b) {c d : ℕ → ℝ} {R : ℝ}
    (hc0 : 0 ≤ c a) (hc_mono : ∀ s ∈ Finset.Ico a b, c s ≤ c (s + 1))
    (hd_nn : ∀ s ∈ Finset.Icc a (b + 1), 0 ≤ d s) (hd_le : ∀ s ∈ Finset.Icc a b, d s ≤ R ^ 2) :
    ∑ s ∈ Finset.Icc a b, c s * (d s - d (s + 1)) ≤ R ^ 2 * c b := by
  have hind : ∀ k, a ≤ k → k ≤ b → 0 ≤ c k ∧
      ∑ s ∈ Finset.Icc a k, c s * (d s - d (s + 1)) ≤ R ^ 2 * c k - c k * d (k + 1) := by
    intro k hak; induction k, hak using Nat.le_induction with
    | base =>
      intro hkb; refine ⟨hc0, ?_⟩; rw [Finset.Icc_self, Finset.sum_singleton]
      linarith [mul_le_mul_of_nonneg_left (hd_le a (Finset.mem_Icc.mpr ⟨le_rfl, hkb⟩)) hc0]
    | succ m hm ih =>
      intro hkb; obtain ⟨hcm, ihm⟩ := ih (by omega)
      have hs := hc_mono m (Finset.mem_Ico.mpr ⟨hm, hkb⟩)
      have hd := mul_le_mul_of_nonneg_left
        (hd_le (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hkb⟩)) (sub_nonneg.mpr hs)
      rw [Finset.sum_Icc_succ_top (by omega)]; exact ⟨hcm.trans hs, by linarith⟩
  obtain ⟨hcb, hb⟩ := hind b hab le_rfl
  linarith [mul_nonneg hcb (hd_nn (b + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))]

section StepSums
variable {H : Type*} [NormedAddCommGroup H]
private lemma sqrt_succ_sub_one_pos {t : ℕ} (ht : 1 ≤ t) : 0 < Real.sqrt ((t : ℝ) + 1) - 1 := by
  linarith [Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one
    (by exact_mod_cast (by omega : 1 < t + 1) : (1 : ℝ) < (t : ℝ) + 1))]
private lemma normSubgradStep_pos {R : ℝ} (hR : 0 < R) {g : ℕ → H} {s : ℕ} (hs : 1 ≤ s)
    (hg : g s ≠ 0) : 0 < normSubgradStep R g s := by
  rw [normSubgradStep_def]; exact div_pos hR (mul_pos (norm_pos_iff.mpr hg)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)))
private lemma adaptiveSubgradG_pos {a : ℝ} (g : ℕ → H) (hg1 : 0 < ‖g 1‖) {s : ℕ} (hs : 1 ≤ s) :
    0 < adaptiveSubgradG a g s := by
  linarith [adaptiveSubgradG_one a g, adaptiveSubgradG_mono a g le_rfl hs]
private lemma adaptiveSubgradStep_pos {R a : ℝ} (hR : 0 < R) {g : ℕ → H} (hg1 : 0 < ‖g 1‖) {s : ℕ}
    (hs : 1 ≤ s) : 0 < adaptiveSubgradStep R a g s := by
  rw [adaptiveSubgradStep_def]; exact div_pos hR (mul_pos (adaptiveSubgradG_pos g hg1 hs)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _))
private lemma adaptiveStep_antitone_on {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) {g : ℕ → H}
    (hg1 : 0 < ‖g 1‖) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    adaptiveSubgradStep R a g j ≤ adaptiveSubgradStep R a g i := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  rw [adaptiveSubgradStep_def, adaptiveSubgradStep_def]
  exact div_le_div_of_nonneg_left hR.le (mul_pos (adaptiveSubgradG_pos g hg1 hi)
    (Real.rpow_pos_of_pos hi_pos _)) (mul_le_mul (adaptiveSubgradG_mono a g hi hij)
    (Real.rpow_le_rpow hi_pos.le (Nat.cast_le.mpr hij) (by linarith))
    (Real.rpow_nonneg hi_pos.le _) (adaptiveSubgradG_pos g hg1 (hi.trans hij)).le)
private lemma constSubgradStep_sum_le {t : ℕ} (ht : 1 ≤ t) {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {w : ℕ → ℝ} {g : ℕ → H} (hw1 : ∀ s ∈ Finset.Icc 1 t, w s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) : ∑ s ∈ Finset.Icc 1 t,
      w s * constSubgradStep R L t s / 2 * ‖g s‖ ^ 2 ≤ R * L * Real.sqrt t / 2 := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have hs_pos := Real.sqrt_pos.mpr ht_pos
  have hpt : ∀ s ∈ Finset.Icc 1 t,
      w s * constSubgradStep R L t s / 2 * ‖g s‖ ^ 2 ≤ R * L / (2 * Real.sqrt t) := fun s hs ↦ by
    rw [constSubgradStep_def]; exact (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw1 s hs) (by positivity)) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) (hg s hs) 2) (sq_nonneg _) (by positivity)).trans_eq
      (by field_simp [hL.ne', hs_pos.ne'])
  refine (Finset.sum_le_sum hpt).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul]
  field_simp [hs_pos.ne']; rw [Real.sq_sqrt ht_pos.le]
private lemma timeVaryingSubgradStep_sum_le {t : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {w : ℕ → ℝ} {g : ℕ → H} (hw1 : ∀ s ∈ Finset.Icc 1 t, w s ≤ 1)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) : ∑ s ∈ Finset.Icc 1 t,
      w s * timeVaryingSubgradStep R L s / 2 * ‖g s‖ ^ 2 ≤ R * L * Real.sqrt t := by
  have hpt : ∀ s ∈ Finset.Icc 1 t, w s * timeVaryingSubgradStep R L s / 2 * ‖g s‖ ^ 2 ≤
      (R * L / 2) * ((1 : ℝ) / Real.sqrt s) := fun s hs ↦ by
    have hss := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1)
    rw [timeVaryingSubgradStep_def]; exact (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw1 s hs) (by positivity)) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) (hg s hs) 2) (sq_nonneg _) (by positivity)).trans_eq
      (by field_simp [hL.ne', hss.ne'])
  linarith [(Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm,
    mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le_two_sqrt t) (by positivity : 0 ≤ R * L / 2)]
private lemma normSubgradStep_sum_ge {t : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {g : ℕ → H}
    (hg : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L) :
    2 * (R / L) * (Real.sqrt ((t : ℝ) + 1) - 1) ≤ ∑ s ∈ Finset.Icc 1 t, normSubgradStep R g s := by
  have hsum : (R / L) * ∑ s ∈ Finset.Icc 1 t, (1 : ℝ) / Real.sqrt s ≤
      ∑ s ∈ Finset.Icc 1 t, normSubgradStep R g s := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    have hss := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1)
    rw [normSubgradStep_def, show R / L * (1 / Real.sqrt s) = R / (L * Real.sqrt s) by ring]
    exact div_le_div_of_nonneg_left hR.le (mul_pos (norm_pos_iff.mpr (hg s hs).1) hss)
      (mul_le_mul_of_nonneg_right (hg s hs).2 hss.le)
  linarith [mul_le_mul_of_nonneg_left (two_mul_sqrt_succ_sub_one_le_sum_Icc_inv_sqrt t)
    (by positivity : 0 ≤ R / L)]
private lemma normSubgradStep_sq_sum_le {t : ℕ} (ht : 1 ≤ t) {R : ℝ} (g : ℕ → H)
    (hg : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0) : ∑ s ∈ Finset.Icc 1 t,
      normSubgradStep R g s * normSubgradStep R g s / 2 * ‖g s‖ ^ 2 ≤
        R ^ 2 * (1 + Real.log t) / 2 := by
  have hsum_eq : ∑ s ∈ Finset.Icc 1 t, normSubgradStep R g s * normSubgradStep R g s / 2 *
      ‖g s‖ ^ 2 = (R ^ 2 / 2) * ∑ s ∈ Finset.Icc 1 t, (1 : ℝ) / s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
    rw [normSubgradStep_def]; field_simp [(norm_pos_iff.mpr (hg s hs)).ne', hs_pos.ne',
      (Real.sqrt_pos.mpr hs_pos).ne']; rw [Real.sq_sqrt hs_pos.le]
  rw [hsum_eq]; nlinarith [sum_Icc_inv_le_one_add_log ht, sq_nonneg R]
end StepSums

/-! ### 2. One-step inequality and Theorem 3.1 -/

section Theorem31
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Key one-step inequality for SGM with convex objective `f` on `X` (`0 < β s ≤ 1`). -/
theorem sgm_one_step_ineq {X : Set H} {f : H → ℝ} {x y z g : ℕ → H} {α β : ℕ → ℝ} {xStar : H}
    {s : ℕ} (hxStar : xStar ∈ X) (hxs : x s ∈ X) (hg : g s ∈ Optimization.subdiffOn X f (x s))
    (hy : y (s + 1) = x s - α s • g s) (hz : z (s + 1) = Optimization.metricProj X (y (s + 1)))
    (hx_next : x (s + 1) = (1 - β s) • x s + β s • z (s + 1)) (hα : 0 < α s) (hβ0 : 0 < β s)
    (hβ1 : β s ≤ 1) : f (x s) - f xStar ≤ (2 * α s * β s)⁻¹ *
      (‖x s - xStar‖ ^ 2 - ‖x (s + 1) - xStar‖ ^ 2) + (α s / 2) * ‖g s‖ ^ 2 := by
  have hsub := (Optimization.mem_subdiffOn_iff hxs).mp hg xStar hxStar
  rw [← neg_sub (x s) xStar, inner_neg_right] at hsub
  exact (by linarith : f (x s) - f xStar ≤ ⟪g s, x s - xStar⟫_ℝ).trans
    (inner_sgm_step_le hxStar hy hz hx_next hα hβ0 hβ1)

/-- General weighted-sum bound for SGM over `a ≤ s ≤ b` (`1 ≤ a ≤ b ≤ t`), for `0 < β s ≤ 1`. -/
theorem sgm_convex_weighted_sum_of_le_one {X : Set H} {f : H → ℝ} {t : ℕ} {w α β : ℕ → ℝ}
    {x y z g : ℕ → H} {xStar : H} {R : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
    (htraj : IsSubgradGlidingTraj X f t α β x y z g) (hC1 : ConditionC1 t w α β)
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 < α s) (hβ : ∀ s ∈ Finset.Icc 1 t, 0 < β s ∧ β s ≤ 1)
    (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    ∑ s ∈ Finset.Icc a b, w s * (f (x s) - f xStar) ≤
      R ^ 2 * w b / (2 * α b * β b) + ∑ s ∈ Finset.Icc a b, w s * α s / 2 * ‖g s‖ ^ 2 := by
  obtain ⟨_, hg_tr, hy_tr, hz_tr, hx_tr⟩ := isSubgradGlidingTraj_iff.mp htraj
  have hx_mem : ∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ X :=
    fun _ hs ↦ htraj.mem_of_le hclosed hconv (fun _ h ↦ ⟨(hβ _ h).1.le, (hβ _ h).2⟩) hs
  have hsum_le : ∑ s ∈ Finset.Icc a b, w s * (f (x s) - f xStar) ≤ (∑ s ∈ Finset.Icc a b,
      (w s / (2 * α s * β s)) * (‖x s - xStar‖ ^ 2 - ‖x (s + 1) - xStar‖ ^ 2)) +
      ∑ s ∈ Finset.Icc a b, w s * α s / 2 * ‖g s‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs ↦ ?_; have hm := mem_Icc_sub ha hb hs
    exact (mul_le_mul_of_nonneg_left (sgm_one_step_ineq hxStar (hx_mem s (mem_Icc_succ hm))
      (hg_tr s hm) (hy_tr s hm) (hz_tr s hm) (hx_tr s hm) (hα s hm) (hβ s hm).1 (hβ s hm).2)
      (hw s hm)).trans_eq (by ring)
  have ha_mem : a ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ha, hab.trans hb⟩
  have htel := telescoping_weighted_norm_sq_bound hab (c := fun s ↦ w s / (2 * α s * β s))
    (d := fun s ↦ ‖x s - xStar‖ ^ 2) (R := R)
    (div_nonneg (hw a ha_mem) (by linarith [mul_pos (hα a ha_mem) (hβ a ha_mem).1]))
    (fun s hs ↦ by
      have hi := Finset.mem_Ico.mp hs
      simpa only [div_div, mul_comm _ (2 : ℝ), mul_assoc] using div_le_div_of_nonneg_right
        (conditionC1_iff.mp hC1 s (s + 1) (ha.trans hi.1) (Nat.le_succ s)
          ((Nat.succ_le_of_lt hi.2).trans hb)) zero_le_two)
    (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hX (x s) (hx_mem s (mem_Icc_succ (mem_Icc_sub ha hb hs)))) 2)
  linarith [htel, show R ^ 2 * (w b / (2 * α b * β b)) = R ^ 2 * w b / (2 * α b * β b) by ring]

/-- Theorem 3.1 (weighted-sum and interiority form). -/
theorem sgm_convex_weighted_sum {X : Set H} {f : H → ℝ} {t : ℕ} {w α β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {R : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (hx1 : x 1 ∈ interior X) (hC1 : ConditionC1 t w α β) (hC2 : ConditionC2 t β)
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 < α s) (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ t) : (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      ∑ s ∈ Finset.Icc a b, w s * (f (x s) - f xStar) ≤
        R ^ 2 * w b / (2 * α b * β b) + ∑ s ∈ Finset.Icc a b, w s * α s / 2 * ‖g s‖ ^ 2 :=
  ⟨fun _ hs ↦ htraj.mem_interior_of_le hclosed hconv hx1 (fun _ h ↦ (c2_mem hC2 h).1.le)
      (fun _ h ↦ (c2_mem hC2 h).2) hs, sgm_convex_weighted_sum_of_le_one hclosed hconv hxStar hX
      htraj hC1 hα (c2_le1 hC2) hw ha hab hb⟩

private lemma sgm_weighted_ergodic_and_best_of_le_one {X : Set H} {f : H → ℝ} {t : ℕ}
    {w α β : ℕ → ℝ} {x y z g : ℕ → H} {xStar : H} {R W rhs : ℝ} (hclosed : IsClosed X)
    (hf : ConvexOn ℝ X f) (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
    (htraj : IsSubgradGlidingTraj X f t α β x y z g) (hC1 : ConditionC1 t w α β)
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 < α s) (hβ : ∀ s ∈ Finset.Icc 1 t, 0 < β s ∧ β s ≤ 1)
    (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) (hW_pos : 0 < W) (hW_le : W ≤ ∑ s ∈ Finset.Icc 1 t, w s)
    (ht : 1 ≤ t) (hrhs : 0 ≤ rhs) (hbound :
      R ^ 2 * w t / (2 * α t * β t) + ∑ s ∈ Finset.Icc 1 t, w s * α s / 2 * ‖g s‖ ^ 2 ≤ rhs) :
    (f (glidingErgodicAvg t w x) - f xStar ≤ rhs / W) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        rhs / W) :=
  ergodic_and_best_of_sum_le ht hf hw hW_pos hW_le (fun _ hs ↦ htraj.mem_of_le hclosed hf.1
    (fun _ hk ↦ ⟨(hβ _ hk).1.le, (hβ _ hk).2⟩) (mem_Icc_succ hs)) hrhs
    ((sgm_convex_weighted_sum_of_le_one hclosed hf.1 hxStar hX htraj hC1 hα hβ hw
      le_rfl ht le_rfl).trans hbound)

/-- Theorem 3.1 (`\label{thm2}`, `\eqref{Convergence}`). -/
theorem thm2_sgm_convex {X : Set H} {f : H → ℝ} {t : ℕ} {w α β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {R : ℝ} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (hx1 : x 1 ∈ interior X) (hC1 : ConditionC1 t w α β) (hC2 : ConditionC2 t β)
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 < α s) (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s)
    (hw_sum : 0 < ∑ s ∈ Finset.Icc 1 t, w s) : (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t w x) - f xStar ≤ (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ *
        (R ^ 2 * w t / (2 * α t * β t) + ∑ s ∈ Finset.Icc 1 t, w s * α s / 2 * ‖g s‖ ^ 2) := by
  have ht : 1 ≤ t := by by_contra h0; have ht0 : t = 0 := (by omega); subst ht0; simp at hw_sum
  have htm : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
  have hrhs : 0 ≤ R ^ 2 * w t / (2 * α t * β t) + ∑ s ∈ Finset.Icc 1 t, w s * α s / 2 * ‖g s‖ ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg (sq_nonneg R) (hw t htm))
      (by linarith [mul_pos (hα t htm) (c2_mem hC2 htm).1])) (Finset.sum_nonneg fun s hs ↦
        mul_nonneg (div_nonneg (mul_nonneg (hw s hs) (hα s hs).le) zero_le_two) (sq_nonneg _))
  refine ⟨fun _ hs ↦ htraj.mem_interior_of_le hclosed hf.1 hx1 (fun _ h ↦ (c2_mem hC2 h).1.le)
    (fun _ h ↦ (c2_mem hC2 h).2) hs, ?_⟩
  rw [← div_eq_inv_mul]; exact (sgm_weighted_ergodic_and_best_of_le_one hclosed hf hxStar hX htraj
    hC1 hα (c2_le1 hC2) hw hw_sum le_rfl ht hrhs le_rfl).1

/-- Best-iterate tail variant of Theorem 3.1 over `1 ≤ a ≤ b ≤ t`. -/
theorem thm2_sgm_convex_best_tail {X : Set H} {f : H → ℝ} {t : ℕ} {w α β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {R : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (hx1 : x 1 ∈ interior X) (hC1 : ConditionC1 t w α β) (hC2 : ConditionC2 t β)
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 < α s) (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ t) (hw_sum : 0 < ∑ s ∈ Finset.Icc a b, w s) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      (Finset.Icc a b).inf' (Finset.nonempty_Icc.mpr hab) (fun s ↦ f (x s)) - f xStar ≤
        (∑ s ∈ Finset.Icc a b, w s)⁻¹ *
          (R ^ 2 * w b / (2 * α b * β b) + ∑ s ∈ Finset.Icc a b, w s * α s / 2 * ‖g s‖ ^ 2) := by
  obtain ⟨hint, hsum⟩ :=
    sgm_convex_weighted_sum hclosed hconv hxStar hX htraj hx1 hC1 hC2 hα hw ha hab hb
  have hbm : b ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ha.trans hab, hb⟩
  have hrhs_nn : 0 ≤ R ^ 2 * w b / (2 * α b * β b) +
      ∑ s ∈ Finset.Icc a b, w s * α s / 2 * ‖g s‖ ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg (sq_nonneg R) (hw b hbm))
      (by linarith [mul_pos (hα b hbm) (c2_mem hC2 hbm).1])) (Finset.sum_nonneg fun s hs ↦
        mul_nonneg (div_nonneg (mul_nonneg (hw s (mem_Icc_sub ha hb hs))
          (hα s (mem_Icc_sub ha hb hs)).le) zero_le_two) (sq_nonneg _))
  exact ⟨hint, (best_iterate_div_le (Finset.nonempty_Icc.mpr hab)
    (fun s hs ↦ hw s (mem_Icc_sub ha hb hs)) hw_sum le_rfl hrhs_nn hsum).trans_eq
    (div_eq_inv_mul _ _)⟩

/-- Best-iterate variant of Theorem 3.1 over the full horizon `1 ≤ s ≤ t`. -/
theorem thm2_sgm_convex_best {X : Set H} {f : H → ℝ} {t : ℕ} {w α β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {R : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (hx1 : x 1 ∈ interior X) (hC1 : ConditionC1 t w α β) (hC2 : ConditionC2 t β)
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 < α s) (hw : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s) (ht : 1 ≤ t)
    (hw_sum : 0 < ∑ s ∈ Finset.Icc 1 t, w s) : (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        (∑ s ∈ Finset.Icc 1 t, w s)⁻¹ *
          (R ^ 2 * w t / (2 * α t * β t) + ∑ s ∈ Finset.Icc 1 t, w s * α s / 2 * ‖g s‖ ^ 2) :=
  thm2_sgm_convex_best_tail hclosed hconv hxStar hX htraj hx1 hC1 hC2 hα hw le_rfl ht le_rfl hw_sum

end Theorem31

/-! ### 3. Theorem 3.2: gliding step-size design under classical PSG settings -/

section Theorem32Priv
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H} {xStar : H} {c R : ℝ}
  (ht : 1 ≤ t) (hc : 0 < c) (hR : 0 < R) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
  (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
  (hβ : ∀ s ∈ Finset.Icc 1 t, c ≤ β s ∧ β s ≤ 1)
include ht hc hR hclosed hf hxStar hX hβ

private lemma thm3_case1_rate_of_le_one {L : ℝ} (hL : 0 < L)
    (hC1 : ConditionC1 t (fun _ ↦ 1) (constSubgradStep R L t) β)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (constSubgradStep R L t) β x y z g) :
    f (glidingErgodicAvg t (fun _ ↦ 1) x) - f xStar ≤ R * L / (c * Real.sqrt t) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have hs_pos := Real.sqrt_pos.mpr ht_pos
  have htm : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
  have ht1 : R ^ 2 * 1 / (2 * constSubgradStep R L t t * β t) ≤ R * L * Real.sqrt t / (2 * c) := by
    rw [constSubgradStep_def, show R ^ 2 * 1 / (2 * (R / (L * Real.sqrt t)) * β t) =
      R * L * Real.sqrt t / (2 * β t) by
        field_simp [hR.ne', hL.ne', hs_pos.ne', (hc.trans_le (hβ t htm).1).ne']]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [(hβ t htm).1])
  have ht2 := (constSubgradStep_sum_le ht hR hL (fun _ _ ↦ le_rfl) hg).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [(hβ t htm).1.trans (hβ t htm).2] : 2 * c ≤ 2))
  refine (sgm_weighted_ergodic_and_best_of_le_one hclosed hf hxStar hX htraj hC1
    (fun _ _ ↦ by rw [constSubgradStep_def]; positivity)
    (fun s hs ↦ ⟨hc.trans_le (hβ s hs).1, (hβ s hs).2⟩) (fun _ _ ↦ zero_le_one) ht_pos
    (by simp [Nat.card_Icc]) ht (rhs := R * L * Real.sqrt t / c) (by positivity)
    ((add_le_add ht1 ht2).trans_eq (by ring))).1.trans_eq ?_
  field_simp [hc.ne', hs_pos.ne', ht_pos.ne']; rw [Real.sq_sqrt ht_pos.le]

private lemma thm3_ergodic_k_rate_of_le_one {α : ℕ → ℝ} {M k : ℝ} (hM : 0 < M) (hk : -1 ≤ k)
    (hC1 : ConditionC1 t (ergodicWeightK α k) α β) (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (U : ℕ → ℝ) (hαU : ∀ s, α s = R / U s) (hU_pos : ∀ s ∈ Finset.Icc 1 t, 0 < U s)
    (hU_le : ∀ s ∈ Finset.Icc 1 t, U s ≤ M * (s : ℝ) ^ (1 / 2 : ℝ))
    (hnorm_U : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ) ≤ U s)
    (hg_le : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ M) :
    f (glidingErgodicAvg t (ergodicWeightK α k) x) - f xStar ≤
      (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
        (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) * (R * M) := by
  have hα_pos : ∀ s ∈ Finset.Icc 1 t, 0 < α s :=
    fun s hs ↦ by rw [hαU]; exact div_pos hR (hU_pos s hs)
  have htm : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have hβt : 0 < β t := hc.trans_le (hβ t htm).1
  have hc1 : c ≤ 1 := (hβ t htm).1.trans (hβ t htm).2
  let D := ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2)
  let S := (t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)
  have hden_pos : 0 < D := Finset.sum_pos' (fun s _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) _)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, by simp⟩
  have hw_nn : ∀ s ∈ Finset.Icc 1 t, 0 ≤ ergodicWeightK α k s := fun s hs ↦ by
    have := (hα_pos s hs).le; rw [ergodicWeightK_def]; split_ifs <;> positivity
  have hS_nn : 0 ≤ S := add_nonneg (Real.rpow_nonneg ht_pos.le _)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  by_cases hk0 : k ≤ 0
  · have hw_eq : ∀ s ∈ Finset.Icc 1 t, ergodicWeightK α k s = (M / R) ^ k * (U s / M) ^ k :=
      fun s hs ↦ by
        rw [ergodicWeightK_of_le_zero _ hk0, hαU, one_div,
          ← Real.inv_rpow (div_pos hR (hU_pos s hs)).le, inv_div,
          ← Real.mul_rpow (div_pos hM hR).le (div_pos (hU_pos s hs) hM).le]
        congr 1; field_simp [hR.ne', hM.ne']
    have hW_le : (M / R) ^ k * D ≤ ∑ s ∈ Finset.Icc 1 t, ergodicWeightK α k s := by
      dsimp only [D]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
      rw [hw_eq s hs]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := Real.rpow_le_rpow_of_nonpos (div_pos (hU_pos s hs) hM)
        ((div_le_iff₀ hM).mpr ((hU_le s hs).trans_eq (mul_comm _ _))) hk0
      rwa [← Real.rpow_mul hs_pos.le, show (1 / 2 : ℝ) * k = k / 2 by ring] at h1
    have ht1 : R ^ 2 * ergodicWeightK α k t / (2 * α t * β t) ≤
        (M / R) ^ k * (R * M / (2 * c) * (t : ℝ) ^ ((k + 1) / 2)) := by
      have hUtM := div_pos (hU_pos t htm) hM
      have h1 := Real.rpow_le_rpow hUtM.le
        ((div_le_iff₀ hM).mpr ((hU_le t htm).trans_eq (mul_comm _ _))) (by linarith : 0 ≤ k + 1)
      rw [← Real.rpow_mul ht_pos.le, show (1 / 2 : ℝ) * (k + 1) = (k + 1) / 2 by ring] at h1
      rw [hw_eq t htm, show R ^ 2 * ((M / R) ^ k * (U t / M) ^ k) / (2 * α t * β t) =
          (M / R) ^ k * (R * M / (2 * β t) * (U t / M) ^ (k + 1)) by
        rw [hαU t, Real.rpow_add hUtM, Real.rpow_one]
        field_simp [hR.ne', hM.ne', (hU_pos t htm).ne', hβt.ne']]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by linarith [(hβ t htm).1] : 2 * c ≤ 2 * β t)) h1 (by positivity)
        (by positivity)) (by positivity)
    have ht2 : ∑ s ∈ Finset.Icc 1 t, ergodicWeightK α k s * α s / 2 * ‖g s‖ ^ 2 ≤
        (M / R) ^ k * (R * M / (2 * c) * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
      have hprod : (U s / M) ^ (k - 1) * (‖g s‖ / M) ^ 2 ≤ (s : ℝ) ^ ((k - 1) / 2) := by
        rcases eq_or_lt_of_le (norm_nonneg (g s)) with hg0 | hgs
        · rw [← hg0]; norm_num; positivity
        · have hgM := div_pos hgs hM
          have hpow := Real.rpow_le_rpow_of_nonpos
            (mul_pos hgM (Real.rpow_pos_of_pos hs_pos (1 / 2 : ℝ)))
            (show ‖g s‖ / M * (s : ℝ) ^ (1 / 2 : ℝ) ≤ U s / M by
              rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hnorm_U s hs) hM.le)
            (by linarith : k - 1 ≤ 0)
          rw [Real.mul_rpow hgM.le (by positivity), ← Real.rpow_mul hs_pos.le,
            show (1 / 2 : ℝ) * (k - 1) = (k - 1) / 2 by ring] at hpow
          have h1 : (‖g s‖ / M) ^ (k - 1) * (‖g s‖ / M) ^ 2 ≤ 1 := by
            rw [← Real.rpow_natCast (‖g s‖ / M) 2, ← Real.rpow_add hgM,
              show k - 1 + ((2 : ℕ) : ℝ) = k + 1 by push_cast; ring]
            exact Real.rpow_le_one hgM.le ((div_le_one hM).mpr (hg_le s hs)) (by linarith)
          exact ((mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans_eq (by ring)).trans
            ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (one_mul _))
      rw [hw_eq s hs, show (M / R) ^ k * (U s / M) ^ k * α s / 2 * ‖g s‖ ^ 2 =
          (M / R) ^ k * (R * M / 2 * ((U s / M) ^ (k - 1) * (‖g s‖ / M) ^ 2)) by
        rw [hαU s, Real.rpow_sub_one (div_pos (hU_pos s hs) hM).ne']
        field_simp [hR.ne', hM.ne', (hU_pos s hs).ne']]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [hc1] : 2 * c ≤ 2)) (by positivity))) (by positivity)
    exact (sgm_weighted_ergodic_and_best_of_le_one (W := (M / R) ^ k * D)
      (rhs := (M / R) ^ k * (R * M / (2 * c) * S)) hclosed hf hxStar hX htraj hC1 hα_pos
      (fun s hs ↦ ⟨hc.trans_le (hβ s hs).1, (hβ s hs).2⟩) hw_nn
      (mul_pos (by positivity) hden_pos) hW_le ht (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) hS_nn)) (by dsimp only [S]; linarith)).1.trans_eq
      (by dsimp only [D, S]; field_simp [(by positivity : 0 < (M / R) ^ k).ne', hc.ne',
        hden_pos.ne'])
  · have hw_eq : ∀ s, ergodicWeightK α k s = (s : ℝ) ^ (k / 2) :=
      fun s ↦ ergodicWeightK_of_pos α (lt_of_not_ge hk0) s
    have ht1 : R ^ 2 * ergodicWeightK α k t / (2 * α t * β t) ≤
        R * M / (2 * c) * (t : ℝ) ^ ((k + 1) / 2) := by
      rw [hw_eq t, show R ^ 2 * (t : ℝ) ^ (k / 2) / (2 * α t * β t) =
          R / (2 * β t) * ((t : ℝ) ^ (k / 2) * U t) by
        rw [hαU t]; field_simp [hR.ne', (hU_pos t htm).ne', hβt.ne']]
      have hpow : (t : ℝ) ^ (k / 2) * U t ≤ M * (t : ℝ) ^ ((k + 1) / 2) :=
        (mul_le_mul_of_nonneg_left (hU_le t htm) (by positivity)).trans_eq
          (by rw [mul_left_comm, ← Real.rpow_add ht_pos]; congr 2; ring)
      exact (mul_le_mul (div_le_div_of_nonneg_left hR.le (by positivity)
        (by linarith [(hβ t htm).1] : 2 * c ≤ 2 * β t)) hpow
        (mul_nonneg (by positivity) (hU_pos t htm).le) (by positivity)).trans_eq (by ring)
    have ht2 : ∑ s ∈ Finset.Icc 1 t, ergodicWeightK α k s * α s / 2 * ‖g s‖ ^ 2 ≤
        R * M / (2 * c) * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
      have hsq : ‖g s‖ ^ 2 / U s ≤ M * (s : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hs_pos.le, ← div_eq_mul_inv,
          div_le_div_iff₀ (hU_pos s hs) (Real.rpow_pos_of_pos hs_pos (1 / 2 : ℝ))]
        linarith [mul_le_mul (hg_le s hs) (hnorm_U s hs) (by positivity) hM.le]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
        (Real.rpow_nonneg hs_pos.le (k / 2))) (by positivity : 0 ≤ R / 2)
      rw [show R / 2 * ((s : ℝ) ^ (k / 2) * (M * (s : ℝ) ^ (-(1 / 2 : ℝ)))) =
          R * M / 2 * ((s : ℝ) ^ (k / 2) * (s : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
        ← Real.rpow_add hs_pos, show k / 2 + -(1 / 2 : ℝ) = (k - 1) / 2 by ring] at h1
      rw [hw_eq s, hαU s, show (s : ℝ) ^ (k / 2) * (R / U s) / 2 * ‖g s‖ ^ 2 =
          R / 2 * ((s : ℝ) ^ (k / 2) * (‖g s‖ ^ 2 / U s)) by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by linarith [hc1] : 2 * c ≤ 2)) (by positivity))
    exact (sgm_weighted_ergodic_and_best_of_le_one (W := D) (rhs := R * M / (2 * c) * S)
      hclosed hf hxStar hX htraj hC1 hα_pos (fun s hs ↦ ⟨hc.trans_le (hβ s hs).1, (hβ s hs).2⟩)
      hw_nn hden_pos (Finset.sum_le_sum fun s _ ↦ (hw_eq s).ge) ht
      (mul_nonneg (by positivity) hS_nn) (by dsimp only [S]; linarith)).1.trans_eq
      (by dsimp only [D, S]; field_simp [hc.ne', hden_pos.ne'])

private lemma thm3_case2_rate_of_le_one {L k : ℝ} (hL : 0 < L) (hk : -1 ≤ k) (hC1 : ConditionC1 t
      (ergodicWeightK (timeVaryingSubgradStep R L) k) (timeVaryingSubgradStep R L) β)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (timeVaryingSubgradStep R L) β x y z g) :
    f (glidingErgodicAvg t (ergodicWeightK (timeVaryingSubgradStep R L) k) x) - f xStar ≤
      (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
        (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) * (R * L) :=
  thm3_ergodic_k_rate_of_le_one ht hc hR hclosed hf hxStar hX hβ hL hk hC1 htraj
    (fun s ↦ L * (s : ℝ) ^ (1 / 2 : ℝ))
    (fun s ↦ by rw [timeVaryingSubgradStep_def, Real.sqrt_eq_rpow])
    (fun s hs ↦ mul_pos hL (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1) _))
    (fun _ _ ↦ le_rfl) (fun s hs ↦ mul_le_mul_of_nonneg_right (hg s hs) (by positivity)) hg

private lemma case3_rate_general {w : ℕ → ℝ} {c₀ c₁ L : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hcc : c₀ * c₁ = c) (hc₁_le : c₁ ≤ 1) (hL : 0 < L)
    (hC1 : ConditionC1 t w (normSubgradStep R g) β)
    (hg : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L)
    (hw_ge : ∀ s ∈ Finset.Icc 1 t, c₀ * normSubgradStep R g s ≤ w s)
    (hw_le : ∀ s ∈ Finset.Icc 1 t, w s ≤ normSubgradStep R g s)
    (ht1 : R ^ 2 * w t / (2 * normSubgradStep R g t * β t) ≤ R ^ 2 / (2 * c₁))
    (htraj : IsSubgradGlidingTraj X f t (normSubgradStep R g) β x y z g) :
    (f (glidingErgodicAvg t w x) - f xStar ≤
        (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1))) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1))) := by
  have hα_pos : ∀ s ∈ Finset.Icc 1 t, 0 < normSubgradStep R g s :=
    fun s hs ↦ normSubgradStep_pos hR (Finset.mem_Icc.mp hs).1 (hg s hs).1
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  have ht2 : ∑ s ∈ Finset.Icc 1 t, w s * normSubgradStep R g s / 2 * ‖g s‖ ^ 2 ≤
      R ^ 2 * (1 + Real.log t) / (2 * c₁) :=
    ((Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw_le s hs) (hα_pos s hs).le) zero_le_two) (sq_nonneg _)).trans
      (normSubgradStep_sq_sum_le (R := R) ht g fun s hs ↦ (hg s hs).1)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith : 2 * c₁ ≤ 2))
  have hden : 2 * c₀ * (R / L) * (Real.sqrt ((t : ℝ) + 1) - 1) ≤ ∑ s ∈ Finset.Icc 1 t, w s := by
    have h1 : c₀ * ∑ s ∈ Finset.Icc 1 t, normSubgradStep R g s ≤ ∑ s ∈ Finset.Icc 1 t, w s := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hw_ge
    linarith [mul_le_mul_of_nonneg_left (normSubgradStep_sum_ge hR hL hg) hc₀.le]
  have hboth := sgm_weighted_ergodic_and_best_of_le_one hclosed hf hxStar hX htraj hC1 hα_pos
    (fun s hs ↦ ⟨hc.trans_le (hβ s hs).1, (hβ s hs).2⟩)
    (fun s hs ↦ (mul_pos hc₀ (hα_pos s hs)).le.trans (hw_ge s hs))
    (mul_pos (by positivity) (sqrt_succ_sub_one_pos ht)) hden ht
    (rhs := R ^ 2 * (2 + Real.log t) / (2 * c₁)) (by positivity)
    ((add_le_add ht1 ht2).trans_eq (by ring))
  have heq : R ^ 2 * (2 + Real.log t) / (2 * c₁) /
      (2 * c₀ * (R / L) * (Real.sqrt ((t : ℝ) + 1) - 1)) =
      (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1)) := by
    rw [← hcc]; field_simp [hR.ne', hL.ne', hc₀.ne', hc₁.ne', (sqrt_succ_sub_one_pos ht).ne']; ring
  exact ⟨hboth.1.trans_eq heq, hboth.2.trans_eq heq⟩

private lemma thm3_case4_rate_of_le_one {a k : ℝ} (ha : a ∈ Set.Icc 0 1) (hk : -1 ≤ k)
    (hC1 : ConditionC1 t (ergodicWeightK (adaptiveSubgradStep R a g) k)
      (adaptiveSubgradStep R a g) β) (hg1 : 0 < ‖g 1‖)
    (htraj : IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g) :
    f (glidingErgodicAvg t (ergodicWeightK (adaptiveSubgradStep R a g) k) x) - f xStar ≤
      (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
        (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) *
        (R * (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)) :=
  thm3_ergodic_k_rate_of_le_one ht hc hR hclosed hf hxStar hX hβ
    (hg1.trans_le (Finset.le_sup' (s := Finset.Icc 1 t)
      (fun s ↦ ‖g s‖) (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))) hk hC1 htraj
    (fun s ↦ adaptiveSubgradG a g s * (s : ℝ) ^ (a / 2)) (adaptiveSubgradStep_def R a g)
    (fun s hs ↦ mul_pos (adaptiveSubgradG_pos g hg1 (Finset.mem_Icc.mp hs).1)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1) _))
    (fun s hs ↦ by
      have hs1 := (Finset.mem_Icc.mp hs).1; have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
      refine (mul_le_mul_of_nonneg_right (adaptiveSubgradG_le_of_le ha.2 g hs1 fun j hj ↦
        Finset.le_sup' (s := Finset.Icc 1 t) (fun i ↦ ‖g i‖)
          (mem_Icc_sub le_rfl (Finset.mem_Icc.mp hs).2 hj))
        (Real.rpow_nonneg hs_pos.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hs_pos]; congr 2; ring))
    (fun s hs ↦ by
      have hs1 := (Finset.mem_Icc.mp hs).1; have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
      rw [show (s : ℝ) ^ (1 / 2 : ℝ) = (s : ℝ) ^ ((1 - a) / 2) * (s : ℝ) ^ (a / 2) by
        rw [← Real.rpow_add hs_pos]; congr 1; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_adaptiveSubgradG a g hs1 le_rfl) (by positivity))
    (fun s hs ↦ Finset.le_sup' (fun i ↦ ‖g i‖) hs)

end Theorem32Priv

section Theorem32
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Theorem 3.2, Case (1) (`\label{thm3}`, `\eqref{WeakConvergence}`). -/
theorem thm3_case1_const {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {c R L : ℝ} (ht : 1 ≤ t) (hR : 0 < R) (hL : 0 < L) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β)
    (hC1 : ConditionC1 t (fun _ ↦ 1) (constSubgradStep R L t) β)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (constSubgradStep R L t) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t (fun _ ↦ 1) x) - f xStar ≤ R * L / (c * Real.sqrt t) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, thm3_case1_rate_of_le_one ht (c2p_pos hC2p) hR
    hclosed hf hxStar hX (c2p_le1 hC2p) hL hC1 hg htraj⟩

/-- Theorem 3.2, Case (2) (`\label{thm3}`, `\eqref{WeakConvergence1}`). -/
theorem thm3_case2_timeVarying {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {c R L k : ℝ} (ht : 1 ≤ t) (hR : 0 < R) (hL : 0 < L) (hk : -1 ≤ k)
    (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X)
    (hf : ConvexOn ℝ X f) (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β)
    (hC1 : ConditionC1 t (ergodicWeightK (timeVaryingSubgradStep R L) k)
      (timeVaryingSubgradStep R L) β) (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (timeVaryingSubgradStep R L) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t (ergodicWeightK (timeVaryingSubgradStep R L) k) x) - f xStar ≤
        (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) * (R * L) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, thm3_case2_rate_of_le_one ht (c2p_pos hC2p) hR
    hclosed hf hxStar hX (c2p_le1 hC2p) hL hk hC1 hg htraj⟩

/-- Theorem 3.2, Case (3) (`\label{thm3}`, `\eqref{WeakConvergence2}`). -/
theorem thm3_case3_normStep {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {c R L : ℝ} (ht : 1 ≤ t) (hR : 0 < R) (hL : 0 < L) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β)
    (hC1 : ConditionC1 t (normSubgradStep R g) (normSubgradStep R g) β)
    (hg : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (normSubgradStep R g) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t (normSubgradStep R g) x) - f xStar ≤
        (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1)) := by
  have htm : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
  refine ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, (case3_rate_general ht (c2p_pos hC2p) hR
    hclosed hf hxStar hX (c2p_le1 hC2p) one_pos (c2p_pos hC2p) (one_mul c)
    ((c2p_mem hC2p htm).1.trans (c2p_mem hC2p htm).2.le) hL hC1 hg
    (fun _ _ ↦ (one_mul _).le) (fun _ _ ↦ le_rfl) ?_ htraj).1⟩
  rw [show R ^ 2 * normSubgradStep R g t / (2 * normSubgradStep R g t * β t) = R ^ 2 / (2 * β t) by
    field_simp [(normSubgradStep_pos hR ht (hg t htm).1).ne',
      ((c2p_pos hC2p).trans_le (c2p_mem hC2p htm).1).ne']]
  exact div_le_div_of_nonneg_left (sq_nonneg R) (mul_pos zero_lt_two (c2p_pos hC2p))
    (by linarith [(c2p_mem hC2p htm).1])

/-- Theorem 3.2, Case (4) (`\label{thm3}`, `\eqref{WeakConvergence3}`). -/
theorem thm3_case4_adaptive {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {c R a k : ℝ} (ht : 1 ≤ t) (hR : 0 < R) (ha : a ∈ Set.Icc 0 1) (hk : -1 ≤ k)
    (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X)
    (hf : ConvexOn ℝ X f)
    (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β) (hC1 : ConditionC1 t
      (ergodicWeightK (adaptiveSubgradStep R a g) k) (adaptiveSubgradStep R a g) β)
    (hg1 : 0 < ‖g 1‖) (htraj : IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t (ergodicWeightK (adaptiveSubgradStep R a g) k) x) - f xStar ≤
        (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) *
          (R * (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, thm3_case4_rate_of_le_one ht (c2p_pos hC2p) hR
    hclosed hf hxStar hX (c2p_le1 hC2p) ha hk hC1 hg1 htraj⟩

/-- Combined statement of Theorem 3.2. -/
theorem thm3_gliding_design {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {xStar : H} {c R : ℝ}
    (ht : 1 ≤ t) (hR : 0 < R) (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
    (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hC2p : ConditionC2Plus t c β) :
    (∀ (L : ℝ) (x y z g : ℕ → H), 0 < L → x 1 ∈ interior X →
      ConditionC1 t (fun _ ↦ 1) (constSubgradStep R L t) β → (∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (constSubgradStep R L t) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        f (glidingErgodicAvg t (fun _ ↦ 1) x) - f xStar ≤ R * L / (c * Real.sqrt t)) ∧
    (∀ (L k : ℝ) (x y z g : ℕ → H), 0 < L → -1 ≤ k → x 1 ∈ interior X →
      ConditionC1 t (ergodicWeightK (timeVaryingSubgradStep R L) k) (timeVaryingSubgradStep R L) β →
      (∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (timeVaryingSubgradStep R L) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        f (glidingErgodicAvg t (ergodicWeightK (timeVaryingSubgradStep R L) k) x) - f xStar ≤
          (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
            (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) * (R * L)) ∧
    (∀ (L : ℝ) (x y z g : ℕ → H), 0 < L → x 1 ∈ interior X →
      ConditionC1 t (normSubgradStep R g) (normSubgradStep R g) β →
      (∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (normSubgradStep R g) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        f (glidingErgodicAvg t (normSubgradStep R g) x) - f xStar ≤
          (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1))) ∧
    (∀ (a k : ℝ) (x y z g : ℕ → H), a ∈ Set.Icc 0 1 → -1 ≤ k → x 1 ∈ interior X →
      ConditionC1 t (ergodicWeightK (adaptiveSubgradStep R a g) k) (adaptiveSubgradStep R a g) β →
      0 < ‖g 1‖ → IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        f (glidingErgodicAvg t (ergodicWeightK (adaptiveSubgradStep R a g) k) x) - f xStar ≤
          (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
            (2 * c * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) *
            (R * (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖))) :=
  ⟨fun _ _ _ _ _ hL hx1 hC1 hg ↦ thm3_case1_const ht hR hL hxStar hX hclosed hf hx1 hC2p hC1 hg,
    fun _ _ _ _ _ _ hL hk hx1 hC1 hg ↦
      thm3_case2_timeVarying ht hR hL hk hxStar hX hclosed hf hx1 hC2p hC1 hg,
    fun _ _ _ _ _ hL hx1 hC1 hg ↦ thm3_case3_normStep ht hR hL hxStar hX hclosed hf hx1 hC2p hC1 hg,
    fun _ _ _ _ _ _ ha hk hx1 hC1 hg1 ↦
      thm3_case4_adaptive ht hR ha hk hxStar hX hclosed hf hx1 hC2p hC1 hg1⟩

end Theorem32

/-- Any constant gliding step size `β ≡ β₀` with `0 < β₀ < 1` satisfies `(C2+)` with `c = β₀`. -/
theorem conditionC2Plus_const (t : ℕ) {β₀ : ℝ} (hβ0 : 0 < β₀) (hβ1 : β₀ < 1) :
    ConditionC2Plus t β₀ (fun _ ↦ β₀) := conditionC2Plus_iff.mpr ⟨hβ0, fun _ _ ↦ ⟨le_rfl, hβ1⟩⟩

private lemma conditionC1_const_of_antitone (t : ℕ) {β₀ k : ℝ} {α : ℕ → ℝ} (hβ0 : 0 < β₀)
    (hk : -1 ≤ k) (hα_pos : ∀ s ∈ Finset.Icc 1 t, 0 < α s)
    (hα_anti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ t → α j ≤ α i) :
    ConditionC1 t (ergodicWeightK α k) α (fun _ ↦ β₀) := by
  rw [conditionC1_iff]; intro i j hi hij hj
  have him := Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩
  have hjm := Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩
  by_cases hk0 : k ≤ 0
  · simp only [ergodicWeightK_of_le_zero _ hk0]
    have hid : ∀ x : ℝ, 0 < x → 1 / x ^ k / (x * β₀) = (x ^ (k + 1) * β₀)⁻¹ := fun x hx ↦ by
      rw [add_comm, Real.rpow_add hx, Real.rpow_one]
      field_simp [hx.ne', hβ0.ne', (Real.rpow_pos_of_pos hx k).ne']
    rw [hid _ (hα_pos i him), hid _ (hα_pos j hjm)]
    exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (hα_pos j hjm) _) hβ0)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hα_pos j hjm).le (hα_anti i j hi hij hj)
        (by linarith : 0 ≤ k + 1)) hβ0.le)
  · simp only [ergodicWeightK_of_pos _ (lt_of_not_ge hk0)]
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hij)
      (by linarith)) (mul_pos (hα_pos j hjm) hβ0)
      (mul_le_mul_of_nonneg_right (hα_anti i j hi hij hj) hβ0.le)

/-- Constant `β ≡ β₀` (`0 < β₀`) satisfies `(C1)` in Case (1) (`constSubgradStep`). -/
theorem conditionC1_const_gliding_case1 (t : ℕ) (β₀ R L : ℝ) :
    ConditionC1 t (fun _ ↦ 1) (constSubgradStep R L t) (fun _ ↦ β₀) :=
  conditionC1_iff.mpr fun _ _ _ _ _ ↦ by simp only [constSubgradStep_def, le_rfl]

/-- Constant `β ≡ β₀` (`0 < β₀`) satisfies `(C1)` in Case (2) (`timeVaryingSubgradStep`). -/
theorem conditionC1_const_gliding_case2 (t : ℕ) {β₀ R L k : ℝ} (hβ0 : 0 < β₀) (hR : 0 < R)
    (hL : 0 < L) (hk : -1 ≤ k) : ConditionC1 t (ergodicWeightK (timeVaryingSubgradStep R L) k)
      (timeVaryingSubgradStep R L) (fun _ ↦ β₀) :=
  conditionC1_const_of_antitone t hβ0 hk
    (fun s hs ↦ by
      have : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
      rw [timeVaryingSubgradStep_def]; positivity)
    (fun i _ hi hij _ ↦ by
      rw [timeVaryingSubgradStep_def, timeVaryingSubgradStep_def]
      exact div_le_div_of_nonneg_left hR.le (mul_pos hL (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi)))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)) hL.le))

/-- Constant `β ≡ β₀` (`0 < β₀`) satisfies `(C1)` in Case (3) (`normSubgradStep`). -/
theorem conditionC1_const_gliding_case3 {H : Type*} [NormedAddCommGroup H] (t : ℕ) {β₀ R : ℝ}
    (hβ0 : 0 < β₀) (hR : 0 < R) (g : ℕ → H) (hg_ne : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0) :
    ConditionC1 t (normSubgradStep R g) (normSubgradStep R g) (fun _ ↦ β₀) := by
  rw [conditionC1_iff]; intro i j hi hij hj
  rw [show normSubgradStep R g i / (normSubgradStep R g i * β₀) = β₀⁻¹ by field_simp
      [(normSubgradStep_pos hR hi (hg_ne i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩))).ne', hβ0.ne'],
    show normSubgradStep R g j / (normSubgradStep R g j * β₀) = β₀⁻¹ by field_simp
      [(normSubgradStep_pos hR (hi.trans hij) (hg_ne j (Finset.mem_Icc.mpr
        ⟨hi.trans hij, hj⟩))).ne', hβ0.ne']]

/-- Constant `β ≡ β₀` (`0 < β₀`) satisfies `(C1)` in Case (4) (`adaptiveSubgradStep`). -/
theorem conditionC1_const_gliding_case4 {H : Type*} [NormedAddCommGroup H] (t : ℕ) {β₀ R a k : ℝ}
    (hβ0 : 0 < β₀) (hR : 0 < R) (ha : 0 ≤ a) (hk : -1 ≤ k) (g : ℕ → H) (hg1 : 0 < ‖g 1‖) :
    ConditionC1 t (ergodicWeightK (adaptiveSubgradStep R a g) k) (adaptiveSubgradStep R a g)
      (fun _ ↦ β₀) :=
  conditionC1_const_of_antitone t hβ0 hk
    (fun _ hs ↦ adaptiveSubgradStep_pos hR hg1 (Finset.mem_Icc.mp hs).1)
    (fun _ _ hi hij _ ↦ adaptiveStep_antitone_on hR ha hg1 hi hij)

/-- Combined non-vacuity for `(C1)` with constant `β ≡ β₀` (`0 < β₀`) across all four cases. -/
theorem conditionC1_const_gliding {H : Type*} [NormedAddCommGroup H] (t : ℕ) {β₀ R L a k : ℝ}
    (hβ0 : 0 < β₀) (hR : 0 < R) (hL : 0 < L) (ha : 0 ≤ a) (hk : -1 ≤ k) (g : ℕ → H)
    (hg_ne : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0) (hg1 : 0 < ‖g 1‖) :
    ConditionC1 t (fun _ ↦ 1) (constSubgradStep R L t) (fun _ ↦ β₀) ∧
    ConditionC1 t (ergodicWeightK (timeVaryingSubgradStep R L) k)
      (timeVaryingSubgradStep R L) (fun _ ↦ β₀) ∧
    ConditionC1 t (normSubgradStep R g) (normSubgradStep R g) (fun _ ↦ β₀) ∧
    ConditionC1 t (ergodicWeightK (adaptiveSubgradStep R a g) k)
      (adaptiveSubgradStep R a g) (fun _ ↦ β₀) :=
  ⟨conditionC1_const_gliding_case1 t β₀ R L, conditionC1_const_gliding_case2 t hβ0 hR hL hk,
    conditionC1_const_gliding_case3 t hβ0 hR g hg_ne,
    conditionC1_const_gliding_case4 t hβ0 hR ha hk g hg1⟩

private def canonTrajX (X : Set ℝ) (α β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | s + 2 => (1 - β (s + 1)) • canonTrajX X α β (s + 1) +
      β (s + 1) • Optimization.metricProj X (canonTrajX X α β (s + 1) - α (s + 1) • 1)

private lemma canonTrajX_mem {X : Set ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (h0 : (0 : ℝ) ∈ X) (α β : ℕ → ℝ) (hβ : ∀ s, β s ∈ Set.Icc 0 1) (s : ℕ) :
    canonTrajX X α β s ∈ X := by
  induction s with
  | zero => exact h0
  | succ m ih => cases m with
    | zero => exact h0
    | succ k =>
      simpa only [canonTrajX, smul_eq_mul] using
        hconv ih (Optimization.metricProj_mem ⟨0, h0⟩ hclosed hconv _)
          (sub_nonneg.mpr (hβ (k + 1)).2) (hβ (k + 1)).1 (sub_add_cancel 1 _)

/-- Joint non-vacuity witness for Theorem 3.2 on `X = [-1, 1]`, `f = id`, `xStar = -1`. -/
theorem thm3_nonvacuity_witness (t : ℕ) (ht : 1 ≤ t) (a k : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hk : -1 ≤ k) :
    let X : Set ℝ := Set.Icc (-1) 1; let f : ℝ → ℝ := id
    let β : ℕ → ℝ := fun _ ↦ 1 / 2; let g : ℕ → ℝ := fun _ ↦ 1; let xStar : ℝ := -1
    IsClosed X ∧ ConvexOn ℝ X f ∧ xStar ∈ X ∧ (∀ z ∈ X, ‖z - xStar‖ ≤ 2) ∧
      ConditionC2Plus t (1 / 2) β ∧ (∀ α : ℕ → ℝ, ∃ x y z : ℕ → ℝ,
        x 1 ∈ interior X ∧ IsSubgradGlidingTraj X f t α β x y z g) ∧
      ConditionC1 t (fun _ ↦ 1) (constSubgradStep 2 1 t) β ∧
      ConditionC1 t (ergodicWeightK (timeVaryingSubgradStep 2 1) k)
        (timeVaryingSubgradStep 2 1) β ∧
      ConditionC1 t (normSubgradStep 2 g) (normSubgradStep 2 g) β ∧
      ConditionC1 t (ergodicWeightK (adaptiveSubgradStep 2 a g) k)
        (adaptiveSubgradStep 2 a g) β ∧
      (∃ x y z : ℕ → ℝ, x 1 ∈ interior X ∧
        IsSubgradGlidingTraj X f t (constSubgradStep 2 1 t) β x y z g ∧
        f (glidingErgodicAvg t (fun _ ↦ 1) x) - f xStar ≤ 2 * 1 / ((1 / 2) * Real.sqrt t)) := by
  dsimp only; have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hx1_int : (0 : ℝ) ∈ interior (Set.Icc (-1 : ℝ) 1) :=
    mem_interior.mpr ⟨Set.Ioo (-1) 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, by norm_num⟩
  obtain ⟨h1, h2, h3, h4⟩ := conditionC1_const_gliding t (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 2) zero_lt_one ha.1 hk (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_ne_zero)
    (by norm_num)
  have hX_bnd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖z - (-1 : ℝ)‖ ≤ 2 := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hz.1, hz.2]
  have hC2p : ConditionC2Plus t (1 / 2) (fun _ ↦ 1 / 2) :=
    conditionC2Plus_const t (by norm_num) (by norm_num)
  have hex : ∀ α : ℕ → ℝ, ∃ x y z : ℕ → ℝ,
      x 1 ∈ interior (Set.Icc (-1 : ℝ) 1) ∧
      IsSubgradGlidingTraj (Set.Icc (-1) 1) id t α (fun _ ↦ 1 / 2) x y z (fun _ ↦ 1) := by
    intro α
    let x := canonTrajX (Set.Icc (-1 : ℝ) 1) α (fun _ ↦ 1 / 2)
    refine ⟨x, fun s ↦ x (s - 1) - α (s - 1) • 1, fun s ↦ Optimization.metricProj
      (Set.Icc (-1) 1) (x (s - 1) - α (s - 1) • 1), hx1_int, isSubgradGlidingTraj_iff.mpr
      ⟨h0, fun s _ ↦ (Optimization.mem_subdiffOn_iff (canonTrajX_mem isClosed_Icc
        (convex_Icc (-1) 1) h0 α (fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) s)).mpr
        fun w _ ↦ by
          simp only [id_eq, RCLike.inner_apply, conj_trivial]; linarith,
       fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun s hs ↦ by
         obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hs).1
         simp only [x, Nat.add_sub_cancel]; rfl⟩⟩
  obtain ⟨xc, yc, zc, hxc_int, hxc_tr⟩ := hex (constSubgradStep 2 1 t)
  have hrate := (thm3_case1_const ht (by norm_num : (0 : ℝ) < 2) zero_lt_one (by norm_num) hX_bnd
    isClosed_Icc (convexOn_id (convex_Icc (-1) 1)) hxc_int hC2p h1 (fun _ _ ↦ by norm_num)
    hxc_tr).2
  exact ⟨isClosed_Icc, convexOn_id (convex_Icc (-1) 1), by norm_num, hX_bnd, hC2p, hex,
    h1, h2, h3, h4, ⟨xc, yc, zc, hxc_int, hxc_tr, hrate⟩⟩

/-! ### 4. Theorem 3.3: joint design eliminating (C1) -/

/-- Automatic `(C1)` for `constSubgradStep` with weak weights `w = β`. -/
theorem conditionC1_const_joint (t : ℕ) {R L : ℝ} {β : ℕ → ℝ} (hβ : ∀ s ∈ Finset.Icc 1 t, β s ≠ 0) :
    ConditionC1 t β (constSubgradStep R L t) β := by
  rw [conditionC1_iff]; intro i j hi hij hj; rw [constSubgradStep_def, constSubgradStep_def,
    div_mul_cancel_right₀ (hβ i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩)),
    div_mul_cancel_right₀ (hβ j (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩))]

/-- Automatic `(C1)` for `timeVaryingSubgradStep` with weak weights `w = β`. -/
theorem conditionC1_timeVarying_joint (t : ℕ) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) {β : ℕ → ℝ}
    (hβ : ∀ s ∈ Finset.Icc 1 t, β s ≠ 0) : ConditionC1 t β (timeVaryingSubgradStep R L) β := by
  rw [conditionC1_iff]; intro i j hi hij hj; rw [timeVaryingSubgradStep_def,
    timeVaryingSubgradStep_def,
    div_mul_cancel_right₀ (hβ i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩)),
    div_mul_cancel_right₀ (hβ j (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩)), inv_div, inv_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)) hL) hR

/-- Automatic `(C1)` for `normSubgradStep` with weak weights `w s = α s * β s`. -/
theorem conditionC1_normStep_joint {H : Type*} [NormedAddCommGroup H] (t : ℕ) {R : ℝ}
    (hR : R ≠ 0) (g : ℕ → H) {β : ℕ → ℝ} (hg : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0)
    (hβ : ∀ s ∈ Finset.Icc 1 t, β s ≠ 0) :
    ConditionC1 t (fun s ↦ normSubgradStep R g s * β s) (normSubgradStep R g) β := by
  rw [conditionC1_iff]; intro i j hi hij hj
  have hne : ∀ s ∈ Finset.Icc 1 t, normSubgradStep R g s ≠ 0 := fun s hs ↦ by
    rw [normSubgradStep_def]; exact div_ne_zero hR (mul_ne_zero (norm_ne_zero_iff.mpr (hg s hs))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1)).ne')
  rw [div_self (mul_ne_zero (hne i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩))
      (hβ i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩))),
    div_self (mul_ne_zero (hne j (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩))
      (hβ j (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩)))]

/-- Automatic `(C1)` for `adaptiveSubgradStep` (`0 ≤ a`, `0 < ‖g 1‖`) with weak weights `w = β`. -/
theorem conditionC1_adaptive_joint {H : Type*} [NormedAddCommGroup H] (t : ℕ) {R a : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (g : ℕ → H) (hg1 : 0 < ‖g 1‖) {β : ℕ → ℝ}
    (hβ : ∀ s ∈ Finset.Icc 1 t, β s ≠ 0) : ConditionC1 t β (adaptiveSubgradStep R a g) β := by
  rw [conditionC1_iff]; intro i j hi hij hj
  rw [div_mul_cancel_right₀ (hβ i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩)),
    div_mul_cancel_right₀ (hβ j (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩))]
  exact inv_anti₀ (adaptiveSubgradStep_pos hR hg1 (hi.trans hij))
    (adaptiveStep_antitone_on hR ha hg1 hi hij)

private lemma cor_joint_design_case4_tail_sum_le_of_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ}
    {x y z g : ℕ → H} {xStar : H} {c R a : ℝ} (hc : 0 < c) (hR : 0 < R) (ha : a ∈ Set.Icc 0 1)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hβ : ∀ s ∈ Finset.Icc 1 t, c ≤ β s ∧ β s ≤ 1)
    (hg1 : 0 < ‖g 1‖) (htraj : IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g)
    {N : ℕ} (hN : 1 ≤ N) (hNt : N ≤ t) : ∑ s ∈ Finset.Icc N t, β s * (f (x s) - f xStar) ≤
      (3 / 2 : ℝ) * R * Real.sqrt t *
        (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr (hN.trans hNt)) (fun s ↦ ‖g s‖) := by
  have ht : 1 ≤ t := hN.trans hNt; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let α := adaptiveSubgradStep R a g
  let M : ℝ := (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)
  have hα_pos : ∀ s ∈ Finset.Icc 1 t, 0 < α s :=
    fun s hs ↦ adaptiveSubgradStep_pos hR hg1 (Finset.mem_Icc.mp hs).1
  have hsum := sgm_convex_weighted_sum_of_le_one hclosed hconv hxStar hX htraj
    (conditionC1_adaptive_joint t hR ha.1 g hg1 fun s hs ↦ (hc.trans_le (hβ s hs).1).ne') hα_pos
    (fun s hs ↦ ⟨hc.trans_le (hβ s hs).1, (hβ s hs).2⟩) (fun s hs ↦ (hc.trans_le (hβ s hs).1).le)
    hN hNt le_rfl
  have hterm1 : R ^ 2 * β t / (2 * α t * β t) ≤ R * M * Real.sqrt t / 2 := by
    have hmul : adaptiveSubgradG a g t * (t : ℝ) ^ (a / 2) ≤ M * Real.sqrt t :=
      (mul_le_mul_of_nonneg_right (adaptiveSubgradG_le_of_le ha.2 g ht fun j hj ↦
        Finset.le_sup' (s := Finset.Icc 1 t) (fun i ↦ ‖g i‖) hj)
        (Real.rpow_nonneg ht_pos.le (a / 2))).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add ht_pos, Real.sqrt_eq_rpow]; congr 2; ring)
    rw [show R ^ 2 * β t / (2 * α t * β t) = R * (adaptiveSubgradG a g t * (t : ℝ) ^ (a / 2)) / 2 by
      change R ^ 2 * β t / (2 * adaptiveSubgradStep R a g t * β t) = _
      rw [adaptiveSubgradStep_def]; field_simp [hR.ne',
        (hc.trans_le (hβ t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)).1).ne',
        (adaptiveSubgradG_pos g hg1 ht).ne', (Real.rpow_pos_of_pos ht_pos (a / 2)).ne']]
    linarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ R / 2)]
  have hterm2 : ∑ s ∈ Finset.Icc N t, β s * α s / 2 * ‖g s‖ ^ 2 ≤ R * M * Real.sqrt t := by
    have hpt : ∀ s ∈ Finset.Icc N t,
        β s * α s / 2 * ‖g s‖ ^ 2 ≤ (R * M / 2) * ((1 : ℝ) / Real.sqrt s) := fun s hs ↦ by
      have hsi := mem_Icc_sub hN le_rfl hs; have hM_nn := sup'_norm_nonneg ht g
      have hprod := mul_le_mul (adaptiveSubgradStep_mul_norm_le (a := a) hR.le g
        (Finset.mem_Icc.mp hsi).1 (adaptiveSubgradG_pos g hg1 (Finset.mem_Icc.mp hsi).1))
        (show ‖g s‖ ≤ M from Finset.le_sup' (fun i ↦ ‖g i‖) hsi) (norm_nonneg _) (by positivity)
      exact ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hβ s hsi).2 (hα_pos s hsi).le) zero_le_two) (sq_nonneg _)).trans_eq (by ring)).trans
        ((div_le_div_of_nonneg_right hprod zero_le_two).trans_eq (by ring))
    have hM_nn := sup'_norm_nonneg ht g
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : ℕ ↦ (1 : ℝ) / Real.sqrt s)
      (Finset.Icc_subset_Icc hN (le_refl t)) fun _ _ _ ↦ by positivity
    linarith [(Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm,
      mul_le_mul_of_nonneg_left (hsub.trans (sum_Icc_inv_sqrt_le_two_sqrt t))
        (by positivity : 0 ≤ R * M / 2)]
  linarith

section JointHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H} {xStar : H} {c R : ℝ}
  (ht : 1 ≤ t) (hc : 0 < c) (hR : 0 < R) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
  (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
  (hβ : ∀ s ∈ Finset.Icc 1 t, c ≤ β s ∧ β s ≤ 1)
include ht hc hclosed hf hxStar hX hβ

private lemma cor_joint_beta_sqrt {α : ℕ → ℝ} {K : ℝ}
    (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (hC1 : ConditionC1 t β α β) (hα : ∀ s ∈ Finset.Icc 1 t, 0 < α s) (hK : 0 ≤ K) (hbound : R ^ 2 *
      β t / (2 * α t * β t) + ∑ s ∈ Finset.Icc 1 t, β s * α s / 2 * ‖g s‖ ^ 2 ≤ K * Real.sqrt t) :
    (f (glidingErgodicAvg t β x) - f xStar ≤ K / (c * Real.sqrt t)) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        K / (c * Real.sqrt t)) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have hs_pos := Real.sqrt_pos.mpr ht_pos
  have hboth := sgm_weighted_ergodic_and_best_of_le_one hclosed hf hxStar hX htraj hC1 hα
    (fun s hs ↦ ⟨hc.trans_le (hβ s hs).1, (hβ s hs).2⟩) (fun s hs ↦ (hc.trans_le (hβ s hs).1).le)
    (mul_pos hc ht_pos) (by simpa [Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul,
      mul_comm] using Finset.sum_le_sum fun s hs ↦ (hβ s hs).1) ht (by positivity) hbound
  have heq : K * Real.sqrt t / (c * (t : ℝ)) = K / (c * Real.sqrt t) := by
    field_simp [hc.ne', hs_pos.ne', ht_pos.ne']; rw [Real.sq_sqrt ht_pos.le]
  exact ⟨hboth.1.trans_eq heq, hboth.2.trans_eq heq⟩

include hR

private lemma cor_joint_design_case1_aux {L : ℝ} (hL : 0 < L)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (constSubgradStep R L t) β x y z g) :
    (f (glidingErgodicAvg t β x) - f xStar ≤ R * L / (c * Real.sqrt t)) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        R * L / (c * Real.sqrt t)) := by
  have hs_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have ht1 : R ^ 2 * β t / (2 * constSubgradStep R L t t * β t) = R * L * Real.sqrt t / 2 := by
    rw [constSubgradStep_def]; field_simp [hR.ne', hL.ne', hs_pos.ne',
      (hc.trans_le (hβ t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)).1).ne']
  exact cor_joint_beta_sqrt ht hc hclosed hf hxStar hX hβ htraj
    (conditionC1_const_joint t fun s hs ↦ (hc.trans_le (hβ s hs).1).ne')
    (fun _ _ ↦ by rw [constSubgradStep_def]; positivity) (by positivity)
    (by linarith [constSubgradStep_sum_le ht hR hL (fun s hs ↦ (hβ s hs).2) hg])

private lemma cor_joint_design_case2_aux {L : ℝ} (hL : 0 < L)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (timeVaryingSubgradStep R L) β x y z g) :
    (f (glidingErgodicAvg t β x) - f xStar ≤ 3 * R * L / (2 * c * Real.sqrt t)) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        3 * R * L / (2 * c * Real.sqrt t)) := by
  have hs_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have ht1 : R ^ 2 * β t / (2 * timeVaryingSubgradStep R L t * β t) = R * L * Real.sqrt t / 2 := by
    rw [timeVaryingSubgradStep_def]; field_simp [hR.ne', hL.ne', hs_pos.ne',
      (hc.trans_le (hβ t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)).1).ne']
  simpa only [show (3 / 2 : ℝ) * R * L / (c * Real.sqrt t) =
      3 * R * L / (2 * c * Real.sqrt t) by ring]
    using cor_joint_beta_sqrt ht hc hclosed hf hxStar hX hβ htraj
      (conditionC1_timeVarying_joint t hR.le hL.le fun s hs ↦ (hc.trans_le (hβ s hs).1).ne')
      (fun s hs ↦ by
        have : (0 : ℝ) < s := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs).1
        rw [timeVaryingSubgradStep_def]; positivity)
      (K := (3 / 2 : ℝ) * R * L) (by positivity)
      (by linarith [timeVaryingSubgradStep_sum_le hR hL (fun s hs ↦ (hβ s hs).2) hg])

private lemma cor_joint_design_case3_aux {L : ℝ} (hL : 0 < L)
    (hg : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (normSubgradStep R g) β x y z g) :
    (f (glidingErgodicAvg t (fun s ↦ normSubgradStep R g s * β s) x) - f xStar ≤
        (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1))) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1))) := by
  have htm : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
  have hα_pos : ∀ s ∈ Finset.Icc 1 t, 0 < normSubgradStep R g s :=
    fun s hs ↦ normSubgradStep_pos hR (Finset.mem_Icc.mp hs).1 (hg s hs).1
  refine case3_rate_general ht hc hR hclosed hf hxStar hX hβ hc one_pos (mul_one c) le_rfl hL
    (conditionC1_normStep_joint t hR.ne' g (fun s hs ↦ (hg s hs).1)
      fun s hs ↦ (hc.trans_le (hβ s hs).1).ne') hg
    (fun s hs ↦ (mul_le_mul_of_nonneg_right (hβ s hs).1 (hα_pos s hs).le).trans_eq (mul_comm _ _))
    (fun s hs ↦ mul_le_of_le_one_right (hα_pos s hs).le (hβ s hs).2) ?_ htraj
  rw [show R ^ 2 * (normSubgradStep R g t * β t) / (2 * normSubgradStep R g t * β t) =
    R ^ 2 / (2 * 1) by field_simp [(hα_pos t htm).ne', (hc.trans_le (hβ t htm).1).ne']]

private lemma cor_joint_design_case4_aux {a : ℝ} (ha : a ∈ Set.Icc 0 1) (hg1 : 0 < ‖g 1‖)
    (htraj : IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g) :
    (f (glidingErgodicAvg t β x) - f xStar ≤ 3 * R / (2 * c * Real.sqrt t) *
        (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        3 * R / (2 * c * Real.sqrt t) *
          (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht; have hM_nn := sup'_norm_nonneg ht g
  have hβ_lb : c * (t : ℝ) ≤ ∑ s ∈ Finset.Icc 1 t, β s := by
    simpa [Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum fun s hs ↦ (hβ s hs).1
  have hboth := ergodic_and_best_of_sum_le ht hf (fun s hs ↦ (hc.trans_le (hβ s hs).1).le)
    (mul_pos hc ht_pos) hβ_lb (fun _ hs ↦ htraj.mem_of_le hclosed hf.1
      (fun _ hk ↦ ⟨(hc.trans_le (hβ _ hk).1).le, (hβ _ hk).2⟩) (mem_Icc_succ hs))
    (by positivity) (cor_joint_design_case4_tail_sum_le_of_le_one hc hR ha hclosed hf.1 hxStar hX
      hβ hg1 htraj le_rfl ht)
  have heq : (3 / 2 : ℝ) * R * Real.sqrt t * (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht)
      (fun s ↦ ‖g s‖) / (c * (t : ℝ)) = 3 * R / (2 * c * Real.sqrt t) *
      (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖) := by
    field_simp [hc.ne', (Real.sqrt_pos.mpr ht_pos).ne', ht_pos.ne']
    rw [Real.sq_sqrt ht_pos.le]; ring
  exact ⟨hboth.1.trans_eq heq, hboth.2.trans_eq heq⟩

end JointHelpers

section Theorem33
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Theorem 3.3, Case (1) (`\label{cor:joint_design}`, `\eqref{WeakConvergence1pd}`). -/
theorem cor_joint_design_case1 {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {c R L : ℝ} (ht : 1 ≤ t) (hR : 0 < R) (hL : 0 < L) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (constSubgradStep R L t) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t β x) - f xStar ≤ R * L / (c * Real.sqrt t) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, (cor_joint_design_case1_aux ht (c2p_pos hC2p) hR
    hclosed hf hxStar hX (c2p_le1 hC2p) hL hg htraj).1⟩

/-- Theorem 3.3, Case (2) (`\label{cor:joint_design}`, `\eqref{WeakConvergence2pd}`). -/
theorem cor_joint_design_case2 {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {c R L : ℝ} (ht : 1 ≤ t) (hR : 0 < R) (hL : 0 < L) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β)
    (hg : ∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (timeVaryingSubgradStep R L) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t β x) - f xStar ≤ 3 * R * L / (2 * c * Real.sqrt t) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, (cor_joint_design_case2_aux ht (c2p_pos hC2p) hR
    hclosed hf hxStar hX (c2p_le1 hC2p) hL hg htraj).1⟩

/-- Theorem 3.3, Case (3) (`\label{cor:joint_design}`, `\eqref{WeakConvergence3pd}`). -/
theorem cor_joint_design_case3 {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {c R L : ℝ} (ht : 1 ≤ t) (hR : 0 < R) (hL : 0 < L) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β)
    (hg : ∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L)
    (htraj : IsSubgradGlidingTraj X f t (normSubgradStep R g) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t (fun s ↦ normSubgradStep R g s * β s) x) - f xStar ≤
        (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1)) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, (cor_joint_design_case3_aux ht (c2p_pos hC2p) hR
    hclosed hf hxStar hX (c2p_le1 hC2p) hL hg htraj).1⟩

/-- Theorem 3.3, Case (4) (`\label{cor:joint_design}`, `\eqref{WeakConvergence4pd}`). -/
theorem cor_joint_design_case4 {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {c R a : ℝ} (ht : 1 ≤ t) (hR : 0 < R) (ha : a ∈ Set.Icc 0 1) (hxStar : xStar ∈ X)
    (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hx1 : x 1 ∈ interior X) (hC2p : ConditionC2Plus t c β) (hg1 : 0 < ‖g 1‖)
    (htraj : IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧ f (glidingErgodicAvg t β x) - f xStar ≤
      3 * R / (2 * c * Real.sqrt t) *
        (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, (cor_joint_design_case4_aux ht (c2p_pos hC2p) hR
    hclosed hf hxStar hX (c2p_le1 hC2p) ha hg1 htraj).1⟩

/-- Combined statement of Theorem 3.3. -/
theorem cor_joint_design {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {xStar : H} {c R : ℝ}
    (ht : 1 ≤ t) (hR : 0 < R) (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
    (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hC2p : ConditionC2Plus t c β) :
    (∀ (L : ℝ) (x y z g : ℕ → H), 0 < L → x 1 ∈ interior X → (∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (constSubgradStep R L t) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        f (glidingErgodicAvg t β x) - f xStar ≤ R * L / (c * Real.sqrt t)) ∧
    (∀ (L : ℝ) (x y z g : ℕ → H), 0 < L → x 1 ∈ interior X → (∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (timeVaryingSubgradStep R L) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        f (glidingErgodicAvg t β x) - f xStar ≤ 3 * R * L / (2 * c * Real.sqrt t)) ∧
    (∀ (L : ℝ) (x y z g : ℕ → H), 0 < L → x 1 ∈ interior X →
      (∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (normSubgradStep R g) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        f (glidingErgodicAvg t (fun s ↦ normSubgradStep R g s * β s) x) - f xStar ≤
          (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1))) ∧
    (∀ (a : ℝ) (x y z g : ℕ → H), a ∈ Set.Icc 0 1 → x 1 ∈ interior X → 0 < ‖g 1‖ →
      IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧ f (glidingErgodicAvg t β x) - f xStar ≤
        3 * R / (2 * c * Real.sqrt t) *
          (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)) :=
  ⟨fun _ _ _ _ _ hL hx1 hg ↦ cor_joint_design_case1 ht hR hL hxStar hX hclosed hf hx1 hC2p hg,
    fun _ _ _ _ _ hL hx1 hg ↦ cor_joint_design_case2 ht hR hL hxStar hX hclosed hf hx1 hC2p hg,
    fun _ _ _ _ _ hL hx1 hg ↦ cor_joint_design_case3 ht hR hL hxStar hX hclosed hf hx1 hC2p hg,
    fun _ _ _ _ _ ha hx1 hg1 ↦ cor_joint_design_case4 ht hR ha hxStar hX hclosed hf hx1 hC2p hg1⟩

/-- Tail weighted-sum bound for Theorem 3.3, Case (4) (`1 ≤ N ≤ t`). -/
theorem cor_joint_design_case4_tail_weighted_sum {X : Set H} {f : H → ℝ} {t N : ℕ} {β : ℕ → ℝ}
    {x y z g : ℕ → H} {xStar : H} {c R a : ℝ} (hN : 1 ≤ N) (hNt : N ≤ t) (hR : 0 < R)
    (ha : a ∈ Set.Icc 0 1) (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hx1 : x 1 ∈ interior X)
    (hC2p : ConditionC2Plus t c β) (hg1 : 0 < ‖g 1‖)
    (htraj : IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      ∑ s ∈ Finset.Icc N t, β s * (f (x s) - f xStar) ≤ (3 / 2 : ℝ) * R * Real.sqrt t *
        (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr (hN.trans hNt)) (fun s ↦ ‖g s‖) :=
  ⟨c2p_interior hclosed hconv hx1 hC2p htraj, cor_joint_design_case4_tail_sum_le_of_le_one
    (c2p_pos hC2p) hR ha hclosed hconv hxStar hX (c2p_le1 hC2p) hg1 htraj hN hNt⟩

/-- Tail best-iterate bound for Theorem 3.3, Case (4) over `N ≤ s ≤ t`. -/
theorem cor_joint_design_case4_tail_best {X : Set H} {f : H → ℝ} {t N : ℕ} {β : ℕ → ℝ}
    {x y z g : ℕ → H} {xStar : H} {c R a : ℝ} (hN : 1 ≤ N) (hNt : N ≤ t) (hR : 0 < R)
    (ha : a ∈ Set.Icc 0 1) (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (hx1 : x 1 ∈ interior X)
    (hC2p : ConditionC2Plus t c β) (hg1 : 0 < ‖g 1‖)
    (htraj : IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g) :
    (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      (Finset.Icc N t).inf' (Finset.nonempty_Icc.mpr hNt) (fun s ↦ f (x s)) - f xStar ≤
        (3 * R * Real.sqrt t *
          (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr (hN.trans hNt)) (fun s ↦ ‖g s‖)) /
          (2 * c * ((t : ℝ) - (N : ℝ) + 1)) := by
  obtain ⟨hint, hsum⟩ :=
    cor_joint_design_case4_tail_weighted_sum hN hNt hR ha hxStar hX hclosed hconv hx1 hC2p hg1 htraj
  have htN : (0 : ℝ) < (t : ℝ) - (N : ℝ) + 1 := by
    have : (N : ℝ) ≤ t := Nat.cast_le.mpr hNt; linarith
  have hW_le : c * ((t : ℝ) - (N : ℝ) + 1) ≤ ∑ s ∈ Finset.Icc N t, β s := by
    have h := Finset.sum_le_sum fun s hs ↦ (c2p_mem hC2p (mem_Icc_sub hN le_rfl hs)).1
    rwa [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by omega : N ≤ t + 1),
      Nat.cast_add, Nat.cast_one, show (t : ℝ) + 1 - N = t - N + 1 by ring, mul_comm] at h
  have hM_nn := sup'_norm_nonneg (hN.trans hNt) g
  exact ⟨hint, (best_iterate_div_le (Finset.nonempty_Icc.mpr hNt)
    (fun s hs ↦ ((c2p_pos hC2p).trans_le (c2p_mem hC2p (mem_Icc_sub hN le_rfl hs)).1).le)
    (mul_pos (c2p_pos hC2p) htN) hW_le (by positivity) hsum).trans_eq
    (by field_simp [(c2p_pos hC2p).ne', htN.ne'])⟩

/-- Best-iterate variants (footnote to Theorem 3.3) for Cases (1)–(4) over `1 ≤ s ≤ t`. -/
theorem cor_joint_design_best {X : Set H} {f : H → ℝ} {t : ℕ} {β : ℕ → ℝ} {xStar : H} {c R : ℝ}
    (ht : 1 ≤ t) (hR : 0 < R) (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R)
    (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hC2p : ConditionC2Plus t c β) :
    (∀ (L : ℝ) (x y z g : ℕ → H), 0 < L → x 1 ∈ interior X → (∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (constSubgradStep R L t) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
          R * L / (c * Real.sqrt t)) ∧
    (∀ (L : ℝ) (x y z g : ℕ → H), 0 < L → x 1 ∈ interior X → (∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (timeVaryingSubgradStep R L) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
          3 * R * L / (2 * c * Real.sqrt t)) ∧
    (∀ (L : ℝ) (x y z g : ℕ → H), 0 < L → x 1 ∈ interior X →
      (∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L) →
      IsSubgradGlidingTraj X f t (normSubgradStep R g) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
          (2 * R * L + R * L * Real.log t) / (4 * c * (Real.sqrt (t + 1) - 1))) ∧
    (∀ (a : ℝ) (x y z g : ℕ → H), a ∈ Set.Icc 0 1 → x 1 ∈ interior X → 0 < ‖g 1‖ →
      IsSubgradGlidingTraj X f t (adaptiveSubgradStep R a g) β x y z g →
      (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
        (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
          3 * R / (2 * c * Real.sqrt t) *
            (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)) :=
  ⟨fun _ _ _ _ _ hL hx1 hg tr ↦ ⟨c2p_interior hclosed hf.1 hx1 hC2p tr, (cor_joint_design_case1_aux
      ht (c2p_pos hC2p) hR hclosed hf hxStar hX (c2p_le1 hC2p) hL hg tr).2⟩,
    fun _ _ _ _ _ hL hx1 hg tr ↦ ⟨c2p_interior hclosed hf.1 hx1 hC2p tr, (cor_joint_design_case2_aux
      ht (c2p_pos hC2p) hR hclosed hf hxStar hX (c2p_le1 hC2p) hL hg tr).2⟩,
    fun _ _ _ _ _ hL hx1 hg tr ↦ ⟨c2p_interior hclosed hf.1 hx1 hC2p tr, (cor_joint_design_case3_aux
      ht (c2p_pos hC2p) hR hclosed hf hxStar hX (c2p_le1 hC2p) hL hg tr).2⟩,
    fun _ _ _ _ _ ha hx1 hg1 tr ↦ ⟨c2p_interior hclosed hf.1 hx1 hC2p tr,
      (cor_joint_design_case4_aux ht (c2p_pos hC2p) hR hclosed hf hxStar hX (c2p_le1 hC2p)
        ha hg1 tr).2⟩⟩

end Theorem33

/-! ### 5. Corollary 3.1: classical PSG specialization -/

section Corollary31
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- SGM with `β ≡ 1` and global subgradients recovers `Optimization.IsProjSubgradTraj`. -/
theorem IsSubgradGlidingTraj.to_isProjSubgradTraj_of_hilbertSubdiff {X : Set H} {f : H → ℝ} {t : ℕ}
    {α : ℕ → ℝ} {x y z g : ℕ → H} (htraj : IsSubgradGlidingTraj X f t α (fun _ ↦ 1) x y z g)
    (hg : ∀ s ∈ Finset.Icc 1 t, g s ∈ Optimization.hilbertSubdiff f (x s)) :
    Optimization.IsProjSubgradTraj X f t α x g := by
  obtain ⟨hx1, _, hy_tr, hz_tr, hx_tr⟩ := isSubgradGlidingTraj_iff.mp htraj
  rw [Optimization.isProjSubgradTraj_iff]; refine ⟨hx1, hg, fun s hs ↦ ?_⟩
  rw [hx_tr s hs, hz_tr s hs, hy_tr s hs, Optimization.projSubgradStep_def]; simp

/-- Any classical `Optimization.IsProjSubgradTraj` lifts to `IsSubgradGlidingTraj` with `β ≡ 1`. -/
theorem isSubgradGlidingTraj_const_one_of_isProjSubgradTraj {X : Set H} {f : H → ℝ} {t : ℕ}
    {α : ℕ → ℝ} {x g : ℕ → H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : Optimization.IsProjSubgradTraj X f t α x g) :
    IsSubgradGlidingTraj X f t α (fun _ ↦ 1) x (fun s ↦ x (s - 1) - α (s - 1) • g (s - 1))
      (fun s ↦ Optimization.metricProj X (x (s - 1) - α (s - 1) • g (s - 1))) g := by
  rw [isSubgradGlidingTraj_iff]
  refine ⟨htraj.1, fun s hs ↦ Optimization.hilbertSubdiff_subset_subdiffOn
    (htraj.mem_of_le hclosed hconv (mem_Icc_succ hs)) (htraj.2.1 s hs),
    fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun s hs ↦ by simp [htraj.2.2 s hs, Optimization.projSubgradStep_def]⟩

/-- Equivalence of `IsSubgradGlidingTraj` (`β ≡ 1`) and `Optimization.IsProjSubgradTraj`. -/
theorem isSubgradGlidingTraj_const_one_iff {X : Set H} {f : H → ℝ} {t : ℕ} {α : ℕ → ℝ}
    {x y z g : ℕ → H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hg : ∀ s ∈ Finset.Icc 1 t, g s ∈ Optimization.hilbertSubdiff f (x s))
    (hy : ∀ s ∈ Finset.Icc 1 t, y (s + 1) = x s - α s • g s)
    (hz : ∀ s ∈ Finset.Icc 1 t, z (s + 1) = Optimization.metricProj X (y (s + 1))) :
    IsSubgradGlidingTraj X f t α (fun _ ↦ 1) x y z g ↔ Optimization.IsProjSubgradTraj X f t α x g :=
  ⟨fun h ↦ h.to_isProjSubgradTraj_of_hilbertSubdiff hg, fun h ↦ isSubgradGlidingTraj_iff.mpr
    ⟨h.1, fun s hs ↦ Optimization.hilbertSubdiff_subset_subdiffOn
        (h.mem_of_le hclosed hconv (mem_Icc_succ hs)) (hg s hs), hy, hz,
      fun s hs ↦ by rw [hz s hs, hy s hs, h.2.2 s hs, Optimization.projSubgradStep_def]; simp⟩⟩

/-- Corollary 3.1: `β ≡ 1` recovers classical PSG ergodic rates. -/
theorem psg_special1_rates {X : Set H} {f : H → ℝ} {t : ℕ} {xStar : H} {R : ℝ} (ht : 1 ≤ t)
    (hR : 0 < R) (hxStar : xStar ∈ X) (hX : ∀ z ∈ X, ‖z - xStar‖ ≤ R) (hclosed : IsClosed X)
    (hf : ConvexOn ℝ X f) :
    (∀ (L : ℝ) (x g : ℕ → H), 0 < L → (∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) →
      Optimization.IsProjSubgradTraj X f t (constSubgradStep R L t) x g →
      f (glidingErgodicAvg t (fun _ ↦ 1) x) - f xStar ≤ R * L / Real.sqrt t) ∧
    (∀ (L k : ℝ) (x g : ℕ → H), 0 < L → -1 ≤ k → (∀ s ∈ Finset.Icc 1 t, ‖g s‖ ≤ L) →
      Optimization.IsProjSubgradTraj X f t (timeVaryingSubgradStep R L) x g →
      f (glidingErgodicAvg t (ergodicWeightK (timeVaryingSubgradStep R L) k) x) - f xStar ≤
        (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) * (R * L) ∧
      f (glidingErgodicAvg t (fun _ ↦ 1) x) - f xStar ≤ 3 * R * L / (2 * Real.sqrt t)) ∧
    (∀ (L : ℝ) (x g : ℕ → H), 0 < L → (∀ s ∈ Finset.Icc 1 t, g s ≠ 0 ∧ ‖g s‖ ≤ L) →
      Optimization.IsProjSubgradTraj X f t (normSubgradStep R g) x g →
      f (glidingErgodicAvg t (normSubgradStep R g) x) - f xStar ≤
        (2 * R * L + R * L * Real.log t) / (4 * (Real.sqrt (t + 1) - 1))) ∧
    (∀ (a k : ℝ) (x g : ℕ → H), a ∈ Set.Icc 0 1 → -1 ≤ k → 0 < ‖g 1‖ →
      Optimization.IsProjSubgradTraj X f t (adaptiveSubgradStep R a g) x g →
      f (glidingErgodicAvg t (ergodicWeightK (adaptiveSubgradStep R a g) k) x) - f xStar ≤
        (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2))) *
          (R * (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)) ∧
      f (glidingErgodicAvg t (fun _ ↦ 1) x) - f xStar ≤ 3 * R / (2 * Real.sqrt t) *
        (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖)) := by
  have hβ1 : ∀ s ∈ Finset.Icc 1 t, (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  refine ⟨fun L x g hL hg tr ↦ ?_, fun L k x g hL hk hg tr ↦ ?_,
    fun L x g hL hg tr ↦ ?_, fun a k x g ha hk hg1 tr ↦ ?_⟩
  · simpa only [one_mul] using thm3_case1_rate_of_le_one ht zero_lt_one hR hclosed hf hxStar hX
      hβ1 hL (conditionC1_const_gliding_case1 t 1 R L) hg
      (isSubgradGlidingTraj_const_one_of_isProjSubgradTraj hclosed hf.1 tr)
  · have hl := isSubgradGlidingTraj_const_one_of_isProjSubgradTraj hclosed hf.1 tr
    exact ⟨by
      simpa only [mul_one] using thm3_case2_rate_of_le_one ht zero_lt_one hR hclosed hf hxStar hX
        hβ1 hL hk (conditionC1_const_gliding_case2 t zero_lt_one hR hL hk) hg hl,
      by
      simpa only [mul_one] using
        (cor_joint_design_case2_aux ht zero_lt_one hR hclosed hf hxStar hX hβ1 hL hg hl).1⟩
  · have hl := isSubgradGlidingTraj_const_one_of_isProjSubgradTraj hclosed hf.1 tr
    simpa only [mul_one] using (case3_rate_general ht zero_lt_one hR hclosed hf hxStar hX hβ1
      one_pos one_pos (one_mul 1) le_rfl hL
      (conditionC1_const_gliding_case3 t zero_lt_one hR g fun s hs ↦ (hg s hs).1) hg
      (fun _ _ ↦ (one_mul _).le) (fun _ _ ↦ le_rfl) (by
        rw [show R ^ 2 * normSubgradStep R g t / (2 * normSubgradStep R g t * 1) =
            R ^ 2 / (2 * 1) by
          field_simp [(normSubgradStep_pos hR ht (hg t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)).1).ne']])
      hl).1
  · have hl := isSubgradGlidingTraj_const_one_of_isProjSubgradTraj hclosed hf.1 tr
    exact ⟨by
      simpa only [mul_one] using thm3_case4_rate_of_le_one ht zero_lt_one hR hclosed hf hxStar hX
        hβ1 ha hk (conditionC1_const_gliding_case4 t zero_lt_one hR ha.1 hk g hg1) hg1 hl,
      by
      simpa only [mul_one] using
        (cor_joint_design_case4_aux ht zero_lt_one hR hclosed hf hxStar hX hβ1 ha hg1 hl).1⟩

end Corollary31

private lemma psg_Icc01_traj {f : ℝ → ℝ} {α g : ℕ → ℝ}
    (hsub : g 1 ∈ Optimization.hilbertSubdiff f (1 / 2)) (hy : 1 / 2 - α 1 * g 1 ≤ 0) :
    let X : Set ℝ := Set.Icc 0 1; let β : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → ℝ := fun s ↦ if s ≤ 1 then 1 / 2 else 0
    let y : ℕ → ℝ := fun s ↦ x (s - 1) - α (s - 1) * g (s - 1)
    let z : ℕ → ℝ := fun s ↦ Optimization.metricProj X (y s)
    (∀ s ∈ Finset.Icc 1 1, β s = 1) ∧ x 1 ∈ interior X ∧
      IsSubgradGlidingTraj X f 1 α β x y z g ∧ Optimization.IsProjSubgradTraj X f 1 α x g ∧
      x 2 ∉ interior X := by
  intro X β x y z
  have hproj : Optimization.metricProj X (1 / 2 - α 1 * g 1) = 0 :=
    ((Optimization.eq_metricProj_iff ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 1)).mpr
      ⟨by norm_num, fun w hw ↦ by
        simp only [sub_zero, RCLike.inner_apply, conj_trivial]; nlinarith [hw.1]⟩).symm
  have htraj : IsSubgradGlidingTraj X f 1 α β x y z g := by
    rw [isSubgradGlidingTraj_iff]
    refine ⟨by dsimp [x, X]; norm_num, fun s hs ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun s hs ↦ ?_⟩
    · obtain rfl : s = 1 := (by simpa using hs)
      exact Optimization.hilbertSubdiff_subset_subdiffOn (by dsimp [x, X]; norm_num) hsub
    · obtain rfl : s = 1 := (by simpa using hs)
      change (0 : ℝ) = (1 - 1) • (1 / 2 : ℝ) + 1 • Optimization.metricProj X (1 / 2 - α 1 * g 1)
      simp only [sub_self, zero_smul, zero_add, one_smul, hproj]
  refine ⟨fun _ _ ↦ rfl,
    mem_interior.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, by dsimp [x]; norm_num⟩,
    htraj, htraj.to_isProjSubgradTraj_of_hilbertSubdiff
      fun s hs ↦ by obtain rfl : s = 1 := (by simpa using hs); exact hsub,
    fun h ↦ by
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
      have hmem : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by linarith)]; linarith
      linarith [(hb hmem).1]⟩

/-- Counterexample for Corollary 3.1: when `β ≡ 1`, interiority can fail after one step. -/
theorem psg_special1_interior_counterexample :
    ∃ (X : Set ℝ) (f : ℝ → ℝ) (α β : ℕ → ℝ) (x y z g : ℕ → ℝ),
      IsClosed X ∧ ConvexOn ℝ X f ∧ (∀ s ∈ Finset.Icc 1 1, β s = 1) ∧
      x 1 ∈ interior X ∧ IsSubgradGlidingTraj X f 1 α β x y z g ∧
      Optimization.IsProjSubgradTraj X f 1 α x g ∧ x 2 ∉ interior X := by
  have h := psg_Icc01_traj (f := id) (α := constSubgradStep 1 1 1) (g := fun _ ↦ 1)
    (Optimization.mem_hilbertSubdiff_iff.mpr
      fun w ↦ by simp only [id_eq, RCLike.inner_apply, conj_trivial]; linarith)
    (by rw [constSubgradStep_def]; norm_num)
  exact ⟨_, id, _, _, _, _, _, _, isClosed_Icc, convexOn_id (convex_Icc 0 1), h.1, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### 6. Theorem 4.1 and Corollary 4.1 -/

section Section4
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma thm4_rate_and_best_of_le_one {X : Set H} {f : H → ℝ} {t : ℕ} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} {xStar : H} {μ c : ℝ} (ht : 1 ≤ t) (hμ : 0 < μ) (hclosed : IsClosed X)
    (hf : StrongConvexOn X μ f) (hxStar : xStar ∈ X) (hC3 : ConditionC3 t μ α β)
    (hβ : ∀ s ∈ Finset.Icc 1 t, c ≤ β s ∧ β s ≤ 1) (hc : 0 < c)
    (htraj : IsSubgradGlidingTraj X f t α β x y z g) :
    (f (glidingErgodicAvg t (fun s ↦ 2 * (s : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))) x) - f xStar ≤
        2 * ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖ ^ 2)) /
          (c * μ * ((t : ℝ) + 1))) ∧
      ((Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        2 * ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖ ^ 2)) /
          (c * μ * ((t : ℝ) + 1))) := by
  obtain ⟨_, hg_tr, hy_tr, hz_tr, hx_tr⟩ := isSubgradGlidingTraj_iff.mp htraj
  have hx_mem : ∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ X :=
    fun _ hs ↦ htraj.mem_of_le hclosed hf.1 (fun _ h ↦ ⟨(hc.trans_le (hβ _ h).1).le, (hβ _ h).2⟩) hs
  let T : ℕ → ℝ := fun s ↦ ((s : ℝ) - 1) * (s : ℝ) * ‖x s - xStar‖ ^ 2
  have hstep : ∀ s ∈ Finset.Icc 1 t,
      (s : ℝ) * (f (x s) - f xStar) ≤ (μ / 4) * (T s - T (s + 1)) + (c * μ)⁻¹ * ‖g s‖ ^ 2 :=
    fun s hs ↦ by
      have hβs : 0 < β s := hc.trans_le (hβ s hs).1; have hC3s := conditionC3_iff.mp hC3 s hs
      have hαs : 0 < α s := pos_of_mul_pos_left (by rw [hC3s]; positivity) hβs.le
      have hsub := strongConvexOn_subdiffOn_ineq hf (hx_mem s (mem_Icc_succ hs)) hxStar (hg_tr s hs)
      rw [norm_sub_rev xStar (x s), ← neg_sub (x s) xStar, inner_neg_right] at hsub
      have hgeo :=
        inner_sgm_step_le hxStar (hy_tr s hs) (hz_tr s hs) (hx_tr s hs) hαs hβs (hβ s hs).2
      rw [show (2 * α s * β s)⁻¹ = μ * ((s : ℝ) + 1) / 4 by
        rw [show 2 * α s * β s = 2 * (α s * β s) by ring, hC3s]
        field_simp [hμ.ne', (show (s : ℝ) + 1 ≠ 0 by positivity)]; ring] at hgeo
      have hα_le : (s : ℝ) * (α s / 2) ≤ (c * μ)⁻¹ := by
        rw [← one_div, le_div_iff₀ (mul_pos hc hμ)]
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hβ s hs).1 hμ.le)
          (mul_nonneg (Nat.cast_nonneg s) (half_pos hαs).le)
        have h2 : (s : ℝ) * (α s / 2) * (β s * μ) = (s : ℝ) / ((s : ℝ) + 1) := by
          rw [show (s : ℝ) * (α s / 2) * (β s * μ) = (s : ℝ) * (α s * β s) * μ / 2 by ring, hC3s]
          field_simp [hμ.ne', (show (s : ℝ) + 1 ≠ 0 by positivity)]
        linarith [(div_le_one (by positivity : (0 : ℝ) < s + 1)).mpr
          (by linarith : (s : ℝ) ≤ s + 1)]
      have htel_eq : (s : ℝ) * ((μ * ((s : ℝ) + 1) / 4 - μ / 2) * ‖x s - xStar‖ ^ 2 -
          (μ * ((s : ℝ) + 1) / 4) * ‖x (s + 1) - xStar‖ ^ 2) = (μ / 4) * (T s - T (s + 1)) := by
        dsimp [T]; push_cast; ring
      have h1 := mul_le_mul_of_nonneg_left (by linarith [hsub, hgeo] : f (x s) - f xStar ≤
        (μ * ((s : ℝ) + 1) / 4 - μ / 2) * ‖x s - xStar‖ ^ 2 -
        (μ * ((s : ℝ) + 1) / 4) * ‖x (s + 1) - xStar‖ ^ 2 + (α s / 2) * ‖g s‖ ^ 2)
        (Nat.cast_nonneg s)
      linarith [h1, htel_eq, show (s : ℝ) * (α s / 2 * ‖g s‖ ^ 2) ≤ (c * μ)⁻¹ * ‖g s‖ ^ 2 by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hα_le (sq_nonneg _)]
  have htel_sum : ∑ s ∈ Finset.Icc 1 t, (T s - T (s + 1)) = T 1 - T (t + 1) := (fun n : ℕ ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring :
      ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 n, (T s - T (s + 1)) = T 1 - T (n + 1)) t
  let M_sq := (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖ ^ 2)
  have hM_nn : 0 ≤ M_sq := (sq_nonneg ‖g 1‖).trans
    (Finset.le_sup' (s := Finset.Icc 1 t) (fun i ↦ ‖g i‖ ^ 2) (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))
  have hsum_g : ∑ s ∈ Finset.Icc 1 t, ‖g s‖ ^ 2 ≤ (t : ℝ) * M_sq := by
    simpa [Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul] using
      Finset.sum_le_sum fun s hs ↦ show ‖g s‖ ^ 2 ≤ M_sq from Finset.le_sup' (fun i ↦ ‖g i‖ ^ 2) hs
  have hT1 : T 1 = 0 := by dsimp [T]; norm_num
  have hTt1 : 0 ≤ T (t + 1) := by
    dsimp [T]; rw [show ((t + 1 : ℕ) : ℝ) - 1 = (t : ℝ) by push_cast; ring]; positivity
  have hsum_s : ∑ s ∈ Finset.Icc 1 t, (s : ℝ) * (f (x s) - f xStar) ≤ (t : ℝ) * M_sq / (c * μ) := by
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel_sum]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ μ / 4)
      (by linarith : T 1 - T (t + 1) ≤ 0), mul_le_mul_of_nonneg_left hsum_g
      (inv_nonneg.mpr (mul_pos hc hμ).le), show (c * μ)⁻¹ * ((t : ℝ) * M_sq) =
      (t : ℝ) * M_sq / (c * μ) by ring]
  let w : ℕ → ℝ := fun s ↦ 2 * (s : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsum_w :
      ∑ s ∈ Finset.Icc 1 t, w s * (f (x s) - f xStar) ≤ 2 * M_sq / (c * μ * ((t : ℝ) + 1)) := by
    rw [show ∑ s ∈ Finset.Icc 1 t, w s * (f (x s) - f xStar) = (2 / ((t : ℝ) * ((t : ℝ) + 1))) *
      ∑ s ∈ Finset.Icc 1 t, (s : ℝ) * (f (x s) - f xStar) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by dsimp [w]; ring]
    refine (mul_le_mul_of_nonneg_left hsum_s (by positivity)).trans_eq ?_
    field_simp [ht_pos.ne', (show (t : ℝ) + 1 ≠ 0 by positivity), hc.ne', hμ.ne']
  have hboth := ergodic_and_best_of_sum_le ht (w := w) (hf.convexOn fun _ ↦ by positivity)
    (fun s _ ↦ by dsimp [w]; positivity) zero_lt_one (sum_Icc_two_mul_div_eq_one ht).ge
    (fun s hs ↦ hx_mem s (mem_Icc_succ hs)) (by positivity) hsum_w
  exact ⟨hboth.1.trans_eq (div_one _), hboth.2.trans_eq (div_one _)⟩

/-- Theorem 4.1 (`\label{thm4}`, `\eqref{conver2}`). -/
theorem thm4_sgm_strongly_convex {X : Set H} {f : H → ℝ} {t : ℕ} {α β : ℕ → ℝ} {x y z g : ℕ → H}
    {xStar : H} {μ c : ℝ} (ht : 1 ≤ t) (hμ : 0 < μ) (hclosed : IsClosed X)
    (hf : StrongConvexOn X μ f) (hxStar : xStar ∈ X) (hC3 : ConditionC3 t μ α β)
    (hC2p : ConditionC2Plus t c β) (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (hx1 : x 1 ∈ interior X) : (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      f (glidingErgodicAvg t (fun s ↦ 2 * (s : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))) x) - f xStar ≤
        2 * ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖ ^ 2)) /
          (c * μ * ((t : ℝ) + 1)) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, (thm4_rate_and_best_of_le_one ht hμ hclosed hf hxStar
    hC3 (c2p_le1 hC2p) (c2p_pos hC2p) htraj).1⟩

/-- Best-iterate variant (footnote to Theorem 4.1) over `1 ≤ s ≤ t`. -/
theorem thm4_sgm_strongly_convex_best {X : Set H} {f : H → ℝ} {t : ℕ} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} {xStar : H} {μ c : ℝ} (ht : 1 ≤ t) (hμ : 0 < μ) (hclosed : IsClosed X)
    (hf : StrongConvexOn X μ f) (hxStar : xStar ∈ X) (hC3 : ConditionC3 t μ α β)
    (hC2p : ConditionC2Plus t c β) (htraj : IsSubgradGlidingTraj X f t α β x y z g)
    (hx1 : x 1 ∈ interior X) : (∀ s ∈ Finset.Icc 1 (t + 1), x s ∈ interior X) ∧
      (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr ht) (fun s ↦ f (x s)) - f xStar ≤
        2 * ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖ ^ 2)) /
          (c * μ * ((t : ℝ) + 1)) :=
  ⟨c2p_interior hclosed hf.1 hx1 hC2p htraj, (thm4_rate_and_best_of_le_one ht hμ hclosed hf hxStar
    hC3 (c2p_le1 hC2p) (c2p_pos hC2p) htraj).2⟩

/-- Corollary 4.1: `β ≡ 1` recovers strongly convex PSG `O(1/t)` rate. -/
theorem psg_special2_strongly_convex {X : Set H} {f : H → ℝ} {t : ℕ} {x g : ℕ → H} {xStar : H}
    {μ : ℝ} (ht : 1 ≤ t) (hμ : 0 < μ) (hclosed : IsClosed X) (hf : StrongConvexOn X μ f)
    (hxStar : xStar ∈ X)
    (htraj : Optimization.IsProjSubgradTraj X f t (psgStronglyConvexStep μ) x g) :
    f (glidingErgodicAvg t (fun s ↦ 2 * (s : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))) x) - f xStar ≤
      2 * ((Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht) (fun s ↦ ‖g s‖ ^ 2)) /
        (μ * ((t : ℝ) + 1)) := by
  have hC3 : ConditionC3 t μ (psgStronglyConvexStep μ) (fun _ ↦ 1) := by
    rw [conditionC3_iff]; intro s _; rw [psgStronglyConvexStep_def, mul_one]
  simpa only [one_mul] using (thm4_rate_and_best_of_le_one ht hμ hclosed hf hxStar hC3
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) zero_lt_one
    (isSubgradGlidingTraj_const_one_of_isProjSubgradTraj hclosed hf.1 htraj)).1

end Section4

/-- Counterexample for Corollary 4.1: `β ≡ 1` strongly convex PSG can leave `interior X`. -/
theorem psg_special2_interior_counterexample :
    ∃ (X : Set ℝ) (f : ℝ → ℝ) (μ : ℝ) (α β : ℕ → ℝ) (x y z g : ℕ → ℝ),
      0 < μ ∧ IsClosed X ∧ StrongConvexOn X μ f ∧ (∀ s ∈ Finset.Icc 1 1, β s = 1) ∧
      (∀ s ∈ Finset.Icc 1 1, α s = psgStronglyConvexStep μ s) ∧ x 1 ∈ interior X ∧
      IsSubgradGlidingTraj X f 1 α β x y z g ∧
      Optimization.IsProjSubgradTraj X f 1 α x g ∧ x 2 ∉ interior X := by
  let f : ℝ → ℝ := fun z ↦ z ^ 2
  have hf_sc : StrongConvexOn (Set.Icc (0 : ℝ) 1) 2 f :=
    ⟨convex_Icc 0 1, fun u _ v _ a b _ _ hab ↦ by
      simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have h1 : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 - a * b * (u - v) ^ 2 =
          (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) := by ring
      rw [hab, sub_self, zero_mul] at h1; nlinarith [h1]⟩
  have h := psg_Icc01_traj (f := f) (α := psgStronglyConvexStep 2)
    (g := fun s ↦ 2 * (if s ≤ 1 then (1 / 2 : ℝ) else 0)) (Optimization.mem_hilbertSubdiff_iff.mpr
      fun w ↦ by simp only [f, le_rfl, ↓reduceIte, RCLike.inner_apply, conj_trivial]
                 nlinarith [sq_nonneg (w - 1 / 2)])
    (by rw [psgStronglyConvexStep_def]; norm_num)
  exact ⟨_, f, 2, _, _, _, _, _, _, by norm_num, isClosed_Icc, hf_sc, h.1, fun _ _ ↦ rfl,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Papers.arxiv_2602_14139
