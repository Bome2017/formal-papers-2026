module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Levchenko, Olesia Zavarzina, "On the
   plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces",
   arXiv:2605.06622, https://arxiv.org/abs/2605.06622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06622.L1ExtremePoints

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Finite Linear Combinations of Inverse Basis Images on $S_{\ell_1}$

This module formalizes Lemmas 3.3 and 3.4 of Section 3 of Maksym Levchenko and Olesia Zavarzina,
*On the plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces*
(`arXiv:2605.06622`), proving the $\ell_1$ norm identity for finite linear combinations of
$\{F^{-1}(e_k)\}_{k \in \mathbb{N}}$ and showing that any non-expansive bijection
$F : S_{\ell_1} \to S_{\ell_1}$ maps normalized finite linear combinations of $\{F^{-1}(e_k)\}$
back to the corresponding combinations of $\{e_k\}$.

## Main declarations

- `Papers.arxiv_2605_06622.norm_sum_smul_symm_l1BasisSphere`: the $\ell_1$ norm of
  $\sum_{k \in s} a_k F^{-1}(e_k)$ equals $\sum_{k \in s} |a_k|$.
- `Papers.arxiv_2605_06622.map_sum_range_smul_symm_l1BasisSphere_of_nonneg`: preservation of
  non-negative finite convex combinations of $\{F^{-1}(e_k)\}_{k < N}$ under $F$.
- `Papers.arxiv_2605_06622.map_sum_range_smul_symm_l1BasisSphere`: preservation of arbitrary
  normalized finite linear combinations of $\{F^{-1}(e_k)\}_{k < N}$ under $F$.

## Source correspondence

- `SpheresPlasticity.tex`, Section 3:
  - `\label{l1lem3}`: `map_sum_range_smul_symm_l1BasisSphere_of_nonneg`.
  - `\label{l1lem4}`: `map_sum_range_smul_symm_l1BasisSphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### Finite Linear Combinations of Inverse Basis Images -/

private lemma exists_single_pm_symm_l1BasisSphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    ∃ (τ : ℕ → ℕ) (ε : ℕ → ℝ), Function.Injective τ ∧ (∀ k, |ε k| = 1) ∧
      ∀ k, (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1) =
          lp.single (E := fun _ : ℕ ↦ ℝ) 1 (τ k) (ε k) := by
  let e := Equiv.ofBijective F hbij
  have hex : ∀ k : ℕ, ∃ j : ℕ,
      (e.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1) =
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 j 1 ∨
      (e.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1) =
        -lp.single (E := fun _ : ℕ ↦ ℝ) 1 j 1 := fun k ↦ by
    have hm := (symm_mem_extremePoints_and_neg_of_bijective_nonexpansive_l1Sphere hbij hne
      (l1BasisSphere_mem_extremePoints k)).1
    rwa [extremePoints_closedBall_l1] at hm
  let τ : ℕ → ℕ := fun k ↦ Classical.choose (hex k)
  let ε : ℕ → ℝ := fun k ↦ (e.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1) (τ k)
  have hε_abs : ∀ k, |ε k| = 1 := fun k ↦ by
    dsimp only [ε]
    rcases Classical.choose_spec (hex k) with hpos | hneg
    · rw [hpos, lp.single_apply_self]; norm_num
    · rw [hneg, lp.coeFn_neg, Pi.neg_apply, lp.single_apply_self]; norm_num
  have hge_eq : ∀ k, (e.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1) =
      lp.single (E := fun _ : ℕ ↦ ℝ) 1 (τ k) (ε k) := fun k ↦ by
    dsimp only [ε]
    rcases Classical.choose_spec (hex k) with hpos | hneg
    · rw [hpos, lp.single_apply_self]
    · rw [hneg, lp.coeFn_neg, Pi.neg_apply, lp.single_apply_self, lp.single_neg]
  have hτ_inj : Function.Injective τ := by
    intro k j hkj
    have hk_eq := hge_eq k
    have hj_eq := hge_eq j
    rw [hkj] at hk_eq
    have hεk : ε k = 1 ∨ ε k = -1 := eq_or_eq_neg_of_abs_eq (hε_abs k)
    have hεj : ε j = 1 ∨ ε j = -1 := eq_or_eq_neg_of_abs_eq (hε_abs j)
    have hsame_or_neg :
        e.symm (l1BasisSphere k) = e.symm (l1BasisSphere j) ∨
          e.symm (l1BasisSphere k) = -e.symm (l1BasisSphere j) := by
      rcases hεk with hk1 | hk1 <;> rcases hεj with hj1 | hj1
      · left; apply Subtype.ext; rw [hk_eq, hj_eq, hk1, hj1]
      · right
        apply Subtype.ext
        rw [hk_eq, coe_neg_sphere, hj_eq, hk1, hj1, lp.single_neg, neg_neg]
      · right
        apply Subtype.ext
        rw [hk_eq, coe_neg_sphere, hj_eq, hk1, hj1, lp.single_neg]
      · left; apply Subtype.ext; rw [hk_eq, hj_eq, hk1, hj1]
    rcases hsame_or_neg with hsame | hneg
    · have hek : l1BasisSphere k = l1BasisSphere j := e.symm.injective hsame
      by_contra hne_kj
      have hcoord := congrArg (fun v : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 ↦
        (v : lp (fun _ : ℕ ↦ ℝ) 1) k) hek
      simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hne_kj] at hcoord
    · exfalso
      have hneg_symm := (symm_mem_extremePoints_and_neg_of_bijective_nonexpansive_l1Sphere hbij hne
        (l1BasisSphere_mem_extremePoints j)).2
      have hek : l1BasisSphere k = -l1BasisSphere j :=
        e.symm.injective (hneg.trans hneg_symm.symm)
      have hcoord := congrArg (fun v : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 ↦
        (v : lp (fun _ : ℕ ↦ ℝ) 1) k) hek
      by_cases hkj' : k = j
      · subst hkj'; simp at hcoord; linarith
      · simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hkj'] at hcoord
  exact ⟨τ, ε, hτ_inj, hε_abs, hge_eq⟩

/-- For any non-expansive bijection $F : S_{\ell_1} \to S_{\ell_1}$ and finite index set $s$,
the $\ell_1$ norm of $\sum_{k \in s} a_k F^{-1}(e_k)$ equals $\sum_{k \in s} |a_k|$. -/
theorem norm_sum_smul_symm_l1BasisSphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ k ∈ s, a k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1)‖ =
      ∑ k ∈ s, |a k| := by
  obtain ⟨τ, ε, hτ_inj, hε_abs, hge_eq⟩ := exists_single_pm_symm_l1BasisSphere hbij hne
  let b : ℕ → ℝ := Function.extend τ (fun k ↦ a k * ε k) 0
  have hb_apply : ∀ k : ℕ, b (τ k) = a k * ε k := fun k ↦ hτ_inj.extend_apply _ _ k
  have hsum_eq :
      ∑ k ∈ s, a k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1) =
        ∑ m ∈ s.image τ, lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (b m) := by
    rw [Finset.sum_image (fun k _ j _ h ↦ hτ_inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hge_eq k, ← lp.single_smul, smul_eq_mul, hb_apply k]
  rw [hsum_eq]
  have hn := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 1) (by simp) b (s.image τ)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hn
  rw [hn, Finset.sum_image (fun k _ j _ h ↦ hτ_inj h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hb_apply k, abs_mul, hε_abs k, mul_one]

private lemma le_apply_of_norm_sub_single_one_le_l1 {y : lp (fun _ : ℕ ↦ ℝ) 1} (hy : ‖y‖ = 1)
    {k : ℕ} {c : ℝ} (hc_pos : 0 < c)
    (hle : ‖y - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ ≤ 2 * (1 - c)) :
    c ≤ y k := by
  have hyk_abs : |y k| ≤ 1 := by
    have hk := lp.norm_apply_le_norm one_ne_zero y k
    rwa [Real.norm_eq_abs, hy] at hk
  have hsub1 : y k - 1 ≤ 0 := by
    have h1 := le_abs_self (y k)
    linarith
  have hnorm_eq : ‖y - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ = 2 - |y k| - y k := by
    rw [norm_sub_single_l1, hy, abs_of_nonpos hsub1]
    ring
  rw [hnorm_eq] at hle
  have hyk_nonneg : 0 ≤ y k := by
    by_contra! hneg
    rw [abs_of_neg hneg] at hle
    linarith
  rw [abs_of_nonneg hyk_nonneg] at hle
  linarith

private lemma sum_apply_finset_le_norm_l1 (u : lp (fun _ : ℕ ↦ ℝ) 1) (s : Finset ℕ) :
    ∑ k ∈ s, |u k| ≤ ‖u‖ := by
  have h := lp.sum_rpow_le_norm_rpow (p := 1) (by simp) u s
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h

private lemma sum_smul_l1BasisSphere_apply (s : Finset ℕ) (b : ℕ → ℝ) (j : ℕ) :
    (∑ k ∈ s, b k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1)) j =
      if j ∈ s then b j else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, coe_l1BasisSphere, lp.single_apply]
  by_cases hjs : j ∈ s
  · rw [ite_eq_left hjs, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hkj.symm]
    · intro hnot; exact (hnot hjs).elim
  · rw [ite_eq_right hjs]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hjk : j ≠ k := fun h ↦ hjs (h ▸ hk)
    simp [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]

private lemma map_sum_insert_smul_symm_l1BasisSphere_of_pos_lt_one
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {s : Finset ℕ} {m : ℕ} (hm : m ∉ s)
    (ih : ∀ (b : ℕ → ℝ) (hb_nonneg : ∀ k ∈ s, 0 ≤ b k) (hb_sum : ∑ k ∈ s, b k = 1),
      (F ⟨∑ k ∈ s, b k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
            Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1), by
          rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne,
            Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (hb_nonneg k hk), hb_sum]⟩ :
        lp (fun _ : ℕ ↦ ℝ) 1) =
        ∑ k ∈ s, b k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1))
    {a : ℕ → ℝ} (ha_nonneg : ∀ k ∈ insert m s, 0 ≤ a k)
    (ha_sum : ∑ k ∈ insert m s, a k = 1) (ham_pos : 0 < a m) (ham_lt1 : a m < 1) :
    (F ⟨∑ k ∈ insert m s, a k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
          Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1), by
        rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne,
          Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (ha_nonneg k hk), ha_sum]⟩ :
      lp (fun _ : ℕ ↦ ℝ) 1) =
      ∑ k ∈ insert m s, a k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) := by
  let e := Equiv.ofBijective F hbij
  let g : ℕ → Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := fun k ↦ e.symm (l1BasisSphere k)
  have hs_nonneg : ∀ k ∈ s, 0 ≤ a k := fun k hk ↦ ha_nonneg k (Finset.mem_insert_of_mem hk)
  have hsum_split : a m + ∑ k ∈ s, a k = 1 := by rwa [Finset.sum_insert hm] at ha_sum
  have h1m_pos : 0 < 1 - a m := sub_pos.mpr ham_lt1
  have hs_sum : ∑ k ∈ s, a k = 1 - a m := by linarith
  let a' : ℕ → ℝ := fun k ↦ a k / (1 - a m)
  have ha'_nonneg : ∀ k ∈ s, 0 ≤ a' k := fun k hk ↦ div_nonneg (hs_nonneg k hk) h1m_pos.le
  have ha'_sum : ∑ k ∈ s, a' k = 1 := by
    simp only [a', ← Finset.sum_div]; rw [hs_sum, div_self h1m_pos.ne']
  let x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
    ⟨∑ k ∈ insert m s, a k • (g k : lp (fun _ : ℕ ↦ ℝ) 1), by
      rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne,
        Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (ha_nonneg k hk), ha_sum]⟩
  let xtilde : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
    ⟨∑ k ∈ s, a' k • (g k : lp (fun _ : ℕ ↦ ℝ) 1), by
      rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne,
        Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (ha'_nonneg k hk), ha'_sum]⟩
  have hFxtilde : (F xtilde : lp (fun _ : ℕ ↦ ℝ) 1) =
      ∑ k ∈ s, a' k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) := ih a' ha'_nonneg ha'_sum
  let y : lp (fun _ : ℕ ↦ ℝ) 1 := F x
  have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (F x).2
  have hy_ge : ∀ k ∈ insert m s, 0 < a k → a k ≤ y k := by
    intro k hk hak_pos
    have hak_le1 : a k ≤ 1 := ha_sum ▸ Finset.single_le_sum ha_nonneg hk
    have hxg_eq : (x : lp (fun _ : ℕ ↦ ℝ) 1) - g k =
        ∑ j ∈ insert m s, (if j = k then a j - 1 else a j) • (g j : lp (fun _ : ℕ ↦ ℝ) 1) := by
      have hgk : (g k : lp (fun _ : ℕ ↦ ℝ) 1) =
          ∑ j ∈ insert m s, (if j = k then (1 : ℝ) else 0) • (g j : lp (fun _ : ℕ ↦ ℝ) 1) := by
        simp [hk]
      conv_lhs => rw [hgk]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [sub_smul]
    have hxg_norm : ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - g k‖ = 2 * (1 - a k) := by
      rw [hxg_eq, norm_sum_smul_symm_l1BasisSphere hbij hne]
      have hsum_abs : ∑ j ∈ insert m s, |if j = k then a j - 1 else a j| =
          ∑ j ∈ insert m s, (a j + if j = k then 1 - 2 * a k else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        split_ifs with hjk
        · subst hjk; rw [abs_of_nonpos (by linarith)]; ring
        · rw [abs_of_nonneg (ha_nonneg j hj), add_zero]
      rw [hsum_abs, Finset.sum_add_distrib, ha_sum]; simp [hk]; ring
    have hy_ek_le : ‖y - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1‖ ≤ 2 * (1 - a k) := by
      have h1 := hne x (g k)
      have hFgk : F (g k) = l1BasisSphere k := e.apply_symm_apply (l1BasisSphere k)
      rwa [hFgk, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
        coe_l1BasisSphere, hxg_norm] at h1
    exact le_apply_of_norm_sub_single_one_le_l1 hy_norm hak_pos hy_ek_le
  have hym_ge : a m ≤ y m := hy_ge m (Finset.mem_insert_self m s) ham_pos
  have hym_nonneg : 0 ≤ y m := ham_pos.le.trans hym_ge
  have hxxtilde_eq : (x : lp (fun _ : ℕ ↦ ℝ) 1) - xtilde =
      ∑ k ∈ insert m s, (if k = m then a m else a k - a' k) • (g k : lp (fun _ : ℕ ↦ ℝ) 1) := by
    change (∑ k ∈ insert m s, a k • (g k : lp (fun _ : ℕ ↦ ℝ) 1)) -
      (∑ k ∈ s, a' k • (g k : lp (fun _ : ℕ ↦ ℝ) 1)) = _
    rw [Finset.sum_insert hm, Finset.sum_insert hm, ite_eq_left rfl, add_sub_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
    simp [hkm, sub_smul]
  have hxxtilde_norm : ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - xtilde‖ = 2 * a m := by
    rw [hxxtilde_eq, norm_sum_smul_symm_l1BasisSphere hbij hne, Finset.sum_insert hm,
      ite_eq_left rfl, abs_of_pos ham_pos]
    have hs_diff :
        ∑ k ∈ s, |if k = m then a m else a k - a' k| = ∑ k ∈ s, (a' k - a k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      rw [ite_eq_right hkm]
      have hle_a' : a k ≤ a' k :=
        (le_div_iff₀ h1m_pos).mpr (by nlinarith [hs_nonneg k hk, ham_lt1])
      rw [abs_of_nonpos (sub_nonpos.mpr hle_a'), neg_sub]
    rw [hs_diff, Finset.sum_sub_distrib, ha'_sum, hs_sum]; ring
  have hy_xtilde_le : ‖y - (F xtilde : lp (fun _ : ℕ ↦ ℝ) 1)‖ ≤ 2 * a m := by
    have h1 := hne x xtilde
    rwa [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hxxtilde_norm] at h1
  have hFxtilde_apply : ∀ j : ℕ,
      (F xtilde : lp (fun _ : ℕ ↦ ℝ) 1) j = if j ∈ s then a' j else 0 := fun j ↦ by
    rw [hFxtilde, sum_smul_l1BasisSphere_apply]
  have hsum_diff_le : y m + ∑ k ∈ s, |y k - a' k| ≤ 2 * a m := by
    have h1 := sum_apply_finset_le_norm_l1 (y - (F xtilde : lp (fun _ : ℕ ↦ ℝ) 1)) (insert m s)
    rw [Finset.sum_insert hm] at h1
    have hm_term : |(y - (F xtilde : lp (fun _ : ℕ ↦ ℝ) 1)) m| = y m := by
      simp [hFxtilde_apply m, hm, abs_of_nonneg hym_nonneg]
    have hs_terms : ∑ k ∈ s, |(y - (F xtilde : lp (fun _ : ℕ ↦ ℝ) 1)) k| =
        ∑ k ∈ s, |y k - a' k| :=
      Finset.sum_congr rfl fun k hk ↦ by simp [hFxtilde_apply k, hk]
    linarith
  have hsum_y_le : y m + ∑ k ∈ s, |y k| ≤ 1 := by
    have h1 := sum_apply_finset_le_norm_l1 y (insert m s)
    rwa [Finset.sum_insert hm, abs_of_nonneg hym_nonneg, hy_norm] at h1
  have htri_s : 1 ≤ ∑ k ∈ s, |y k - a' k| + ∑ k ∈ s, |y k| := by
    rw [← ha'_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h1 : a' k = |a' k| := (abs_of_nonneg (ha'_nonneg k hk)).symm
    have h2 : |a' k| = |(a' k - y k) + y k| := by ring_nf
    have h3 : |(a' k - y k) + y k| ≤ |a' k - y k| + |y k| := abs_add_le _ _
    rw [abs_sub_comm] at h3; linarith
  have hym_eq : y m = a m := by linarith
  have hsum_y_ins : ∑ k ∈ insert m s, |y k| = 1 := by
    rw [Finset.sum_insert hm, abs_of_nonneg hym_nonneg]; linarith
  have hsum_y_s : ∑ k ∈ s, |y k| = 1 - a m := by linarith
  have hy_le_abs_s : ∀ k ∈ s, a k ≤ |y k| := fun k hk ↦ by
    by_cases hak0 : a k = 0
    · rw [hak0]; exact abs_nonneg _
    · exact (hy_ge k (Finset.mem_insert_of_mem hk)
        (lt_of_le_of_ne (hs_nonneg k hk) (Ne.symm hak0))).trans (le_abs_self _)
  have habs_eq_s : ∀ k ∈ s, a k = |y k| :=
    (Finset.sum_eq_sum_iff_of_le hy_le_abs_s).mp (hs_sum.trans hsum_y_s.symm)
  have hyk_eq_ins : ∀ k ∈ insert m s, y k = a k := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact hym_eq
    · by_cases hak0 : a k = 0
      · have h0 : |y k| = 0 := by rw [← habs_eq_s k hks, hak0]
        rw [abs_eq_zero.mp h0, hak0]
      · have hak_pos : 0 < a k := lt_of_le_of_ne (hs_nonneg k hks) (Ne.symm hak0)
        linarith [hy_ge k hk hak_pos, (le_abs_self (y k)).trans_eq (habs_eq_s k hks).symm]
  have hy_compl_zero :
      ‖y - ∑ k ∈ insert m s, lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (y k)‖ = 0 := by
    have hc := lp.norm_compl_sum_single (p := 1) (by simp) y (insert m s)
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at hc
    linarith
  have hy_eq_sum : y = ∑ k ∈ insert m s, lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (y k) :=
    sub_eq_zero.mp (norm_eq_zero.mp hy_compl_zero)
  change y = _
  rw [hy_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hyk_eq_ins k hk, coe_l1BasisSphere, ← lp.single_smul, smul_eq_mul, mul_one]

private lemma map_sum_smul_symm_l1BasisSphere_finset_nonneg
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    ∀ (s : Finset ℕ) (a : ℕ → ℝ) (ha_nonneg : ∀ k ∈ s, 0 ≤ a k)
      (ha_sum : ∑ k ∈ s, a k = 1),
      (F ⟨∑ k ∈ s, a k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
            Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1), by
          rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne]
          rw [Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (ha_nonneg k hk), ha_sum]⟩ :
        lp (fun _ : ℕ ↦ ℝ) 1) =
        ∑ k ∈ s, a k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) := by
  let e := Equiv.ofBijective F hbij
  let g : ℕ → Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := fun k ↦ e.symm (l1BasisSphere k)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a _ ha_sum
    simp at ha_sum
  | insert m s hm ih =>
    intro a ha_nonneg ha_sum
    have ham_nonneg : 0 ≤ a m := ha_nonneg m (Finset.mem_insert_self m s)
    have hs_nonneg : ∀ k ∈ s, 0 ≤ a k := fun k hk ↦ ha_nonneg k (Finset.mem_insert_of_mem hk)
    have hsum_split : a m + ∑ k ∈ s, a k = 1 := by rwa [Finset.sum_insert hm] at ha_sum
    by_cases ham0 : a m = 0
    · have hs_sum : ∑ k ∈ s, a k = 1 := by linarith
      have hx_eq : ∑ k ∈ insert m s, a k • (g k : lp (fun _ : ℕ ↦ ℝ) 1) =
          ∑ k ∈ s, a k • (g k : lp (fun _ : ℕ ↦ ℝ) 1) := by
        rw [Finset.sum_insert hm, ham0, zero_smul, zero_add]
      have hrhs_eq : ∑ k ∈ insert m s, a k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) =
          ∑ k ∈ s, a k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) := by
        rw [Finset.sum_insert hm, ham0, zero_smul, zero_add]
      have harg_eq :
          (⟨∑ k ∈ insert m s, a k • (g k : lp (fun _ : ℕ ↦ ℝ) 1), by
              rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne,
                Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (ha_nonneg k hk), ha_sum]⟩ :
            Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) =
          ⟨∑ k ∈ s, a k • (g k : lp (fun _ : ℕ ↦ ℝ) 1), by
              rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne,
                Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (hs_nonneg k hk), hs_sum]⟩ :=
        Subtype.ext hx_eq
      rw [harg_eq, hrhs_eq]
      exact ih a hs_nonneg hs_sum
    · by_cases ham1 : a m = 1
      · have hs_sum0 : ∑ k ∈ s, a k = 0 := by linarith
        have hs_zero : ∀ k ∈ s, a k = 0 := (Finset.sum_eq_zero_iff_of_nonneg hs_nonneg).mp hs_sum0
        have hx_eq : ∑ k ∈ insert m s, a k • (g k : lp (fun _ : ℕ ↦ ℝ) 1) = g m := by
          rw [Finset.sum_insert hm, ham1, one_smul,
            Finset.sum_eq_zero fun k hk ↦ by rw [hs_zero k hk, zero_smul], add_zero]
        have hrhs_eq :
            ∑ k ∈ insert m s, a k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) = l1BasisSphere m := by
          rw [Finset.sum_insert hm, ham1, one_smul,
            Finset.sum_eq_zero fun k hk ↦ by rw [hs_zero k hk, zero_smul], add_zero]
        have harg_eq :
            (⟨∑ k ∈ insert m s, a k • (g k : lp (fun _ : ℕ ↦ ℝ) 1), by
                rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne,
                  Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (ha_nonneg k hk), ha_sum]⟩ :
              Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) = g m := Subtype.ext hx_eq
        rw [harg_eq, hrhs_eq]
        exact congrArg Subtype.val (e.apply_symm_apply (l1BasisSphere m))
      · have ham_pos : 0 < a m := lt_of_le_of_ne ham_nonneg (Ne.symm ham0)
        have hs_nonneg_sum : 0 ≤ ∑ k ∈ s, a k := Finset.sum_nonneg hs_nonneg
        have ham_lt1 : a m < 1 := lt_of_le_of_ne (by linarith) ham1
        exact map_sum_insert_smul_symm_l1BasisSphere_of_pos_lt_one hbij hne hm ih
          ha_nonneg ha_sum ham_pos ham_lt1

/-- If $F : S_{\ell_1} \to S_{\ell_1}$ is a non-expansive bijection and $a_0, \dots, a_{N-1}$ are
non-negative real scalars with $\sum_{k=0}^{N-1} a_k = 1$, then
$F\left(\sum_{k=0}^{N-1} a_k F^{-1}(e_k)\right) = \sum_{k=0}^{N-1} a_k e_k$. -/
theorem map_sum_range_smul_symm_l1BasisSphere_of_nonneg
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (N : ℕ) {a : ℕ → ℝ} (ha_nonneg : ∀ k < N, 0 ≤ a k)
    (ha_sum : ∑ k ∈ Finset.range N, a k = 1) :
    (F ⟨∑ k ∈ Finset.range N, a k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
          Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1), by
        rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne]
        rw [Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (ha_nonneg k (Finset.mem_range.mp hk)),
          ha_sum]⟩ :
      lp (fun _ : ℕ ↦ ℝ) 1) =
      ∑ k ∈ Finset.range N, a k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) :=
  map_sum_smul_symm_l1BasisSphere_finset_nonneg hbij hne (Finset.range N) a
    (fun k hk ↦ ha_nonneg k (Finset.mem_range.mp hk)) ha_sum

/-- If $F : S_{\ell_1} \to S_{\ell_1}$ is a non-expansive bijection and $a_0, \dots, a_{N-1}$ are
real scalars with $\sum_{k=0}^{N-1} |a_k| = 1$, then
$F\left(\sum_{k=0}^{N-1} a_k F^{-1}(e_k)\right) = \sum_{k=0}^{N-1} a_k e_k$. -/
theorem map_sum_range_smul_symm_l1BasisSphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (N : ℕ) {a : ℕ → ℝ} (ha_sum : ∑ k ∈ Finset.range N, |a k| = 1) :
    (F ⟨∑ k ∈ Finset.range N, a k • (((Equiv.ofBijective F hbij).symm (l1BasisSphere k) :
          Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1), by
        rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne, ha_sum]⟩ :
      lp (fun _ : ℕ ↦ ℝ) 1) =
      ∑ k ∈ Finset.range N, a k • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) := by
  let eF := Equiv.ofBijective F hbij
  let dseq : ℕ → ℝ := fun k ↦ if k < N then (if 0 ≤ a k then 1 else -1) else 1
  have hd_abs : ∀ k : ℕ, |dseq k| = 1 := fun k ↦ by
    dsimp only [dseq]; split_ifs <;> norm_num
  have hd_sq : ∀ k : ℕ, dseq k * dseq k = 1 := fun k ↦ by
    dsimp only [dseq]; split_ifs <;> norm_num
  have hd_abs_mul : ∀ k < N, |a k| * dseq k = a k := fun k hk ↦ by
    dsimp only [dseq]
    rw [ite_eq_left hk]
    split_ifs with h0
    · rw [abs_of_nonneg h0, mul_one]
    · rw [abs_of_neg (not_le.mp h0), mul_neg, mul_one, neg_neg]
  let d : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨dseq, memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; simp [hd_abs k]⟩⟩
  have hd_apply : ∀ k : ℕ, d k = dseq k := fun _ ↦ rfl
  have hd_mul_self : d * d = 1 := by
    ext k
    exact hd_sq k
  let T : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := lp.diagonalCLM (p := 1) d
  have hTT : ∀ v : lp (fun _ : ℕ ↦ ℝ) 1, T (T v) = v := fun v ↦ by
    have hcomp := (lp.diagonalCLM_mul (p := 1) d d).symm
    rw [hd_mul_self, lp.diagonalCLM_one] at hcomp
    exact congrArg (fun L : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 ↦ L v) hcomp
  have hT_le : ∀ v : lp (fun _ : ℕ ↦ ℝ) 1, ‖T v‖ ≤ ‖v‖ := fun v ↦ by
    refine lp.norm_mono one_ne_zero fun k ↦ ?_
    dsimp only [T]
    rw [lp.diagonalCLM_apply, norm_mul, Real.norm_eq_abs (d k), hd_apply k, hd_abs k, one_mul]
  have hT_norm : ∀ v : lp (fun _ : ℕ ↦ ℝ) 1, ‖T v‖ = ‖v‖ := fun v ↦
    le_antisymm (hT_le v) (by simpa only [hTT v] using hT_le (T v))
  let Ttilde : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
    fun z ↦ ⟨T z, by rw [mem_sphere_zero_iff_norm, hT_norm, mem_sphere_zero_iff_norm.mp z.2]⟩
  have hTtilde_inv : Function.Involutive Ttilde := fun z ↦ Subtype.ext (hTT z)
  have hTtilde_dist : ∀ z w, dist (Ttilde z) (Ttilde w) = dist z w := fun z w ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖T z - T w‖ = ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - w‖
    rw [← map_sub, hT_norm]
  let G : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
    fun z ↦ Ttilde (F (Ttilde z))
  have hG_bij : Function.Bijective G :=
    hTtilde_inv.bijective.comp (hbij.comp hTtilde_inv.bijective)
  have hG_ne : ∀ z w, dist (G z) (G w) ≤ dist z w := fun z w ↦ by
    dsimp only [G]
    rw [hTtilde_dist, ← hTtilde_dist z w]
    exact hne (Ttilde z) (Ttilde w)
  let eG := Equiv.ofBijective G hG_bij
  have heG_symm : ∀ z, eG.symm z = Ttilde (eF.symm (Ttilde z)) := fun z ↦ by
    apply eG.injective
    change eG (eG.symm z) = G (Ttilde (eF.symm (Ttilde z)))
    rw [eG.apply_symm_apply]
    dsimp only [G]
    have hFeF : F (eF.symm (Ttilde z)) = Ttilde z := eF.apply_symm_apply (Ttilde z)
    rw [hTtilde_inv (eF.symm (Ttilde z)), hFeF, hTtilde_inv]
  have hterm : ∀ k < N,
      a k • (eF.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1) =
        T (|a k| • (eG.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1)) := by
    intro k hk
    rw [heG_symm, map_smul]
    change a k • (eF.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1) =
      |a k| • T (T (eF.symm (Ttilde (l1BasisSphere k)) : lp (fun _ : ℕ ↦ ℝ) 1))
    rw [hTT]
    by_cases ha0 : 0 ≤ a k
    · have hd1 : d k = 1 := by
        rw [hd_apply]; simp [dseq, hk, ha0]
      have hTe : Ttilde (l1BasisSphere k) = l1BasisSphere k := by
        apply Subtype.ext
        dsimp only [Ttilde, T]
        rw [coe_l1BasisSphere, lp.diagonalCLM_single, hd1, one_mul]
      rw [hTe, abs_of_nonneg ha0]
    · have hd_neg1 : d k = -1 := by
        rw [hd_apply]; simp [dseq, hk, ha0]
      have hTe : Ttilde (l1BasisSphere k) = -l1BasisSphere k := by
        apply Subtype.ext
        dsimp only [Ttilde, T]
        rw [coe_neg_sphere, coe_l1BasisSphere, lp.diagonalCLM_single, hd_neg1, neg_one_mul,
          lp.single_neg]
      have hsym_neg := (symm_mem_extremePoints_and_neg_of_bijective_nonexpansive_l1Sphere
        hbij hne (l1BasisSphere_mem_extremePoints k)).2
      rw [hTe, hsym_neg, coe_neg_sphere, smul_neg, abs_of_neg (not_le.mp ha0), neg_smul, neg_neg]
  have hsum_rel :
      ∑ k ∈ Finset.range N, a k • (eF.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1) =
        T (∑ k ∈ Finset.range N,
          |a k| • (eG.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_range.mp hk)
  let wG : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
    ⟨∑ k ∈ Finset.range N, |a k| • (eG.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1), by
      rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hG_bij hG_ne]
      simpa only [abs_abs] using ha_sum⟩
  have hGwG :
      (G wG : lp (fun _ : ℕ ↦ ℝ) 1) =
        ∑ k ∈ Finset.range N, |a k| • (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) :=
    map_sum_range_smul_symm_l1BasisSphere_of_nonneg hG_bij hG_ne N (fun k _ ↦ abs_nonneg _) ha_sum
  have harg :
      (⟨∑ k ∈ Finset.range N, a k • (eF.symm (l1BasisSphere k) : lp (fun _ : ℕ ↦ ℝ) 1), by
          rw [mem_sphere_zero_iff_norm, norm_sum_smul_symm_l1BasisSphere hbij hne, ha_sum]⟩ :
        Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) = Ttilde wG :=
    Subtype.ext hsum_rel
  have hFG : F (Ttilde wG) = Ttilde (G wG) := by
    dsimp only [G]
    rw [hTtilde_inv]
  rw [harg, hFG]
  change T (G wG : lp (fun _ : ℕ ↦ ℝ) 1) = _
  rw [hGwG, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  rw [map_smul, coe_l1BasisSphere]
  dsimp only [T]
  have hcoef : d k * 1 = dseq k := by rw [mul_one, hd_apply]
  rw [lp.diagonalCLM_single, hcoef, ← lp.single_smul, smul_eq_mul, hd_abs_mul k hkN]
  rw [← lp.single_smul, smul_eq_mul, mul_one]

end Papers.arxiv_2605_06622
