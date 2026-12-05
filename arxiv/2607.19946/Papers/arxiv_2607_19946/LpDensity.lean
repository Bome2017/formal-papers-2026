module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.LpBasics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Density of `sphereFamilyInterLp` for `1 ≤ p < ∞`

Constructive density proof for the `ℓ_p` sphere-intersection set
`sphereFamilyInterLp (ENNReal.ofReal q) X` supporting Claim 6 (`main.tex:480-493`) of Didin and
Voronov (2026), *"The chromatic number of Euclidean space with dense color classes"*
(`arXiv:2607.19946`):

- For `q = 1`: explicit closed-form telescoping inversion of a lower-triangular `±1` system
  (`sphere_inter_near_point_one`).
- For `1 < q`: Banach fixed-point theorem (`ContractingWith.fixedPoint`) on a small `ℓ_q`
  ball (`sphere_inter_near_point_gt_one`).

## Main declarations

- `Papers.arxiv_2607_19946.dense_sphereFamilyInterLp`

## Source correspondence

- `main.tex:480-493` (Claim 6): `dense_sphereFamilyInterLp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open scoped ENNReal NNReal

section LpDensity

private lemma sphere_inter_near_point_one {n : ℕ} (hn : 0 < n)
    {X : Fin n → Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hXd : ∀ j : Fin n, Dense (X j))
    (y : PiLp 1 (fun _ : Fin n ↦ ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Metric.ball y ε, w ∈ sphereFamilyInterLp 1 X := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let δ : ℝ := min (ε / (2 * (n : ℝ) ^ 2)) (1 / (4 * (n : ℝ) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_eps : δ ≤ ε / (2 * (n : ℝ) ^ 2) := min_le_left _ _
  have hδ_le_one : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := min_le_right _ _
  let sgn : Fin n → Fin n → ℝ := fun j i ↦ if i ≤ j then 1 else -1
  let e_vec : Fin n → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun j ↦
    WithLp.toLp 1 (fun i ↦ (1 / (n : ℝ)) * sgn j i)
  have hx_exists : ∀ j : Fin n,
      ∃ x ∈ X j, x ∈ Metric.ball (y - e_vec j) δ := fun j ↦ by
    obtain ⟨x, hx_b, hx_m⟩ :=
      (hXd j).inter_open_nonempty _ Metric.isOpen_ball ⟨_, Metric.mem_ball_self hδ_pos⟩
    exact ⟨x, hx_m, hx_b⟩
  choose x hx_mem hx_ball using hx_exists
  let Δ : Fin n → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun j ↦ x j - (y - e_vec j)
  have hΔ_lt : ∀ j : Fin n, ‖Δ j‖ < δ := fun j ↦ by
    simpa [Δ, Metric.mem_ball, dist_eq_norm] using hx_ball j
  have hΔ_coord : ∀ j i : Fin n, |Δ j i| < δ := fun j i ↦ by
    have hle : |Δ j i| ≤ ‖Δ j‖ := by
      have := PiLp.norm_apply_le (Δ j) i
      simpa [Real.norm_eq_abs] using this
    exact lt_of_le_of_lt hle (hΔ_lt j)
  let c : Fin n → ℝ := fun j ↦ ∑ i : Fin n, sgn j i * Δ j i
  have hc_lt : ∀ j : Fin n, |c j| < (n : ℝ) * δ := fun j ↦ by
    calc |c j| ≤ ∑ i : Fin n, |sgn j i * Δ j i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |Δ j i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul]
          dsimp only [sgn]
          split_ifs <;> simp
      _ < ∑ _i : Fin n, δ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          hΔ_coord j i
      _ = (n : ℝ) * δ := by simp
  let j0 : Fin n := ⟨0, hn⟩
  let jLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let ufun : Fin n → ℝ := fun i ↦
    if hi : i.1 = 0 then (c j0 + c jLast) / 2
    else (c i - c ⟨i.1 - 1, by omega⟩) / 2
  let u : PiLp 1 (fun _ : Fin n ↦ ℝ) := WithLp.toLp 1 ufun
  have hu_lt : ∀ i : Fin n, |u i| < (n : ℝ) * δ := by
    intro i
    change |ufun i| < (n : ℝ) * δ
    dsimp only [ufun]
    split_ifs with hi
    · have hc0 := abs_lt.mp (hc_lt j0)
      have hcL := abs_lt.mp (hc_lt jLast)
      rw [abs_lt]
      constructor <;> linarith
    · have hci := abs_lt.mp (hc_lt i)
      have hcp := abs_lt.mp (hc_lt ⟨i.1 - 1, by omega⟩)
      rw [abs_lt]
      constructor <;> linarith
  have hu_norm : ‖u‖ < ε := by
    have hp_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    rw [PiLp.norm_eq_sum hp_pos]
    simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, Real.norm_eq_abs]
    have hnδ : (n : ℝ) * ((n : ℝ) * δ) ≤ ε / 2 := by
      have h1 : (n : ℝ) ^ 2 * δ ≤ (n : ℝ) ^ 2 * (ε / (2 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hδ_le_eps (by positivity)
      have h2 : (n : ℝ) ^ 2 * (ε / (2 * (n : ℝ) ^ 2)) = ε / 2 := by
        field_simp [hn_pos.ne']
      linarith
    calc ∑ i : Fin n, |u i| < ∑ _i : Fin n, (n : ℝ) * δ :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hu_lt i
      _ = (n : ℝ) * ((n : ℝ) * δ) := by simp
      _ ≤ ε / 2 := hnδ
      _ < ε := half_lt_self hε
  have hprefix : ∀ (k : ℕ) (hk : k < n),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k), u i =
        (c ⟨k, hk⟩ + c jLast) / 2 := by
    intro k hk
    induction k with
    | zero =>
        have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ 0) = {j0} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, j0]
          omega
        rw [hfilt, Finset.sum_singleton]
        change ufun j0 = _
        simp [ufun, j0]
    | succ k ih =>
        have hk_lt : k < n := by omega
        let kSucc : Fin n := ⟨k + 1, hk⟩
        have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k + 1) =
            insert kSucc (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, kSucc]
          omega
        have hnot : kSucc ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k) := by
          simp [kSucc]
        rw [hfilt, Finset.sum_insert hnot, ih hk_lt]
        have hu_succ : u kSucc = (c kSucc - c ⟨k, hk_lt⟩) / 2 := by
          change ufun kSucc = _
          simp [ufun, kSucc]
        rw [hu_succ]
        ring
  have hsum_all : ∑ i : Fin n, u i = c jLast := by
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ n - 1) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have h := hprefix (n - 1) (Nat.sub_lt hn Nat.one_pos)
    rw [hfilt] at h
    change ∑ i : Fin n, u i = (c jLast + c jLast) / 2 at h
    linarith
  have hS_mul : ∀ j : Fin n, ∑ i : Fin n, sgn j i * u i = c j := by
    intro j
    have hpart : ∑ i : Fin n, sgn j i * u i =
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1), u i) - ∑ i : Fin n, u i := by
      have hsplit1 : ∑ i : Fin n, sgn j i * u i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ j.1), u i -
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 ≤ j.1), u i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 ≤ j.1)
          (fun i ↦ sgn j i * u i)]
        rw [sub_eq_add_neg]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hle : i ≤ j := (Finset.mem_filter.mp hi).2
          simp [sgn, hle]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hnle : ¬ i ≤ j := (Finset.mem_filter.mp hi).2
          simp [sgn, hnle]
      have hsplit2 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n ↦ i.1 ≤ j.1) u
      linarith
    rw [hpart, hprefix j.1 j.2, hsum_all]
    change 2 * ((c j + c jLast) / 2) - c jLast = c j
    ring
  refine ⟨y + u, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hu_norm
  · rw [mem_sphereFamilyInterLp_iff]
    intro j
    refine ⟨x j, hx_mem j, ?_⟩
    rw [_root_.dist_comm]
    have hdist_eq :
        Dist.dist (y + u) (x j) = 1 ↔ ∑ i : Fin n, |(y + u) i - x j i| ^ (1 : ℝ) = 1 := by
      have hp_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
      rw [PiLp.dist_eq_sum hp_pos]
      simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, Real.dist_eq]
    rw [hdist_eq]
    have hterm : ∀ i : Fin n, |(y + u) i - x j i| ^ (1 : ℝ) =
        1 / (n : ℝ) + sgn j i * (u i - Δ j i) := by
      intro i
      rw [Real.rpow_one]
      have hdiff : (y + u) i - x j i = (1 / (n : ℝ)) * sgn j i + (u i - Δ j i) := by
        have hΔi : Δ j i = x j i - (y i - (1 / (n : ℝ)) * sgn j i) := rfl
        have hpi : (y + u) i = y i + u i := rfl
        linarith
      have hsmall : |u i - Δ j i| < 1 / (n : ℝ) := by
        have h1 : |u i| < (n : ℝ) * δ := hu_lt i
        have h2 : |Δ j i| < δ := hΔ_coord j i
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hδn : ((n : ℝ) + 1) * δ ≤ 2 * (n : ℝ) * δ := by
          have : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right this hδ_pos.le
        have hbd : 2 * (n : ℝ) * δ ≤ 1 / (2 * (n : ℝ)) := by
          have h1' : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := hδ_le_one
          have h2' : 2 * (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) = 1 / (2 * (n : ℝ)) := by
            field_simp [hn_pos.ne']
            norm_num
          calc 2 * (n : ℝ) * δ ≤ 2 * (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left h1' (by positivity)
            _ = 1 / (2 * (n : ℝ)) := h2'
        have hhalf : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hn_pos]
          linarith
        calc |u i - Δ j i| ≤ |u i| + |Δ j i| := abs_sub _ _
          _ < (n : ℝ) * δ + δ := add_lt_add h1 h2
          _ = ((n : ℝ) + 1) * δ := by ring
          _ ≤ 2 * (n : ℝ) * δ := hδn
          _ ≤ 1 / (2 * (n : ℝ)) := hbd
          _ < 1 / (n : ℝ) := hhalf
      have hsgn_abs : |(y + u) i - x j i| = sgn j i * ((y + u) i - x j i) := by
        rw [hdiff]
        dsimp only [sgn]
        split_ifs with hle
        · rw [mul_one, one_mul, abs_of_pos]
          linarith [(abs_lt.mp hsmall).1]
        · rw [mul_neg_one, abs_of_neg (by linarith [(abs_lt.mp hsmall).2])]
          ring
      rw [hsgn_abs, hdiff, mul_add]
      have hsgn_sq : sgn j i * ((1 / (n : ℝ)) * sgn j i) = 1 / (n : ℝ) := by
        dsimp only [sgn]
        split_ifs <;> ring
      rw [hsgn_sq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hn_pos.ne', mul_sub, Finset.sum_sub_distrib]
    rw [hS_mul j]
    change 1 + (c j - c j) = 1
    ring

private lemma rpow_abs_sub_abs_le {q R : ℝ} (hq : 1 ≤ q) (hR : 0 ≤ R) {a b : ℝ}
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |(|a| ^ q - |b| ^ q)| ≤ q * R ^ (q - 1) * |a - b| := by
  let x : ℝ := min |a| |b|
  let y : ℝ := max |a| |b|
  rcases eq_or_lt_of_le (show x ≤ y from min_le_max) with hxy | hxy
  · have heq : |a| = |b| := by
      have hmin : min |a| |b| = max |a| |b| := hxy
      exact le_antisymm (le_trans (le_max_left _ _) (hmin.symm.le.trans (min_le_right _ _)))
        (le_trans (le_max_right _ _) (hmin.symm.le.trans (min_le_left _ _)))
    rw [heq, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hR _)) (abs_nonneg _)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc x y) :=
    fun t _ ↦ (Real.continuousAt_rpow_const t q (Or.inr (by linarith))).continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * t ^ (q - 1)) t :=
    fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q) (fun t ↦ q * t ^ (q - 1))
    hxy hcont hdiff
  have hc_nn : 0 ≤ c := le_trans (le_min (abs_nonneg a) (abs_nonneg b)) hc.1.le
  have hc_le : c ≤ R := le_trans hc.2.le (max_le ha hb)
  have hpow_le : c ^ (q - 1) ≤ R ^ (q - 1) :=
    Real.rpow_le_rpow hc_nn hc_le (sub_nonneg.mpr hq)
  have hval : |y ^ q - x ^ q| = q * c ^ (q - 1) * (y - x) := by
    have hsub : y ^ q - x ^ q = (q * c ^ (q - 1)) * (y - x) := by
      have hden : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      exact (div_eq_iff hden).mp hslope.symm
    rw [hsub, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hc_nn _))
      (sub_nonneg.mpr hxy.le))]
  have heq_abs : |(|a| ^ q - |b| ^ q)| = |y ^ q - x ^ q| := by
    dsimp only [x, y]
    rcases le_total |a| |b| with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hyx : y - x = |(|a| - |b|)| := by
    dsimp only [x, y]
    rcases le_total |a| |b| with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  calc |(|a| ^ q - |b| ^ q)| = |y ^ q - x ^ q| := heq_abs
    _ = q * c ^ (q - 1) * (y - x) := hval
    _ = q * c ^ (q - 1) * |(|a| - |b|)| := by rw [hyx]
    _ ≤ q * R ^ (q - 1) * |a - b| := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by linarith))
          (abs_abs_sub_abs_le a b) (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg hR _))

private lemma one_sub_rpow_inv_lip {q s₁ s₂ : ℝ} (hq : 1 < q)
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |(1 - s₁) ^ (1 / q) - (1 - s₂) ^ (1 / q)| ≤ 2 * |s₁ - s₂| := by
  let x : ℝ := min (1 - s₁) (1 - s₂)
  let y : ℝ := max (1 - s₁) (1 - s₂)
  rcases eq_or_lt_of_le (show x ≤ y from min_le_max) with hxy | hxy
  · have heq : s₁ = s₂ := by
      have hmin : min (1 - s₁) (1 - s₂) = max (1 - s₁) (1 - s₂) := hxy
      have h1 : 1 - s₁ = 1 - s₂ :=
        le_antisymm (le_trans (le_max_left _ _) (hmin.symm.le.trans (min_le_right _ _)))
          (le_trans (le_max_right _ _) (hmin.symm.le.trans (min_le_left _ _)))
      linarith
    rw [heq, sub_self, abs_zero]
    positivity
  have hx_ge : 1 / 2 ≤ x := le_min (by linarith [hs₁.2]) (by linarith [hs₂.2])
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / q)) (Set.Icc x y) :=
    fun t _ ↦ (Real.continuousAt_rpow_const t (1 / q) (Or.inr (by positivity))).continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x y,
      HasDerivAt (fun t : ℝ ↦ t ^ (1 / q)) ((1 / q) * t ^ (1 / q - 1)) t := by
    intro t ht
    refine Real.hasDerivAt_rpow_const (Or.inl ?_)
    linarith [hx_ge, ht.1]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / q))
    (fun t ↦ (1 / q) * t ^ (1 / q - 1)) hxy hcont hdiff
  have hc_ge : 1 / 2 ≤ c := le_trans hx_ge hc.1.le
  have hpow_le : c ^ (1 / q - 1) ≤ (1 / 2 : ℝ) ^ (1 / q - 1) := by
    refine Real.rpow_le_rpow_of_nonpos (by norm_num) hc_ge ?_
    have : 1 / q < 1 := div_lt_one (by linarith) |>.mpr hq
    linarith
  have htwo : (1 / 2 : ℝ) ^ (1 / q - 1) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    have hexp : -(1 / q - 1) ≤ 1 := by
      have : 0 < 1 / q := by positivity
      linarith
    calc (2 : ℝ) ^ (-(1 / q - 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 := Real.rpow_one 2
  have hcoef_le : (1 / q) * c ^ (1 / q - 1) ≤ 2 := by
    have h1q : 1 / q ≤ 1 := (div_le_one (by linarith)).mpr hq.le
    calc (1 / q) * c ^ (1 / q - 1) ≤ 1 * 2 :=
          mul_le_mul h1q (hpow_le.trans htwo) (Real.rpow_nonneg (by linarith) _) zero_le_one
      _ = 2 := one_mul 2
  have hval : |y ^ (1 / q) - x ^ (1 / q)| = ((1 / q) * c ^ (1 / q - 1)) * (y - x) := by
    have hsub : y ^ (1 / q) - x ^ (1 / q) = ((1 / q) * c ^ (1 / q - 1)) * (y - x) :=
      (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hslope.symm
    rw [hsub, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by linarith) _)) (sub_nonneg.mpr hxy.le))]
  have heq_abs : |(1 - s₁) ^ (1 / q) - (1 - s₂) ^ (1 / q)| = |y ^ (1 / q) - x ^ (1 / q)| := by
    dsimp only [x, y]
    rcases le_total (1 - s₁) (1 - s₂) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
    · rw [min_eq_right h, max_eq_left h]
  have hyx : y - x = |s₁ - s₂| := by
    dsimp only [x, y]
    rcases le_total (1 - s₁) (1 - s₂) with h | h
    · rw [min_eq_left h, max_eq_right h, show (1 - s₂) - (1 - s₁) = s₁ - s₂ by ring,
        abs_of_nonneg (by linarith)]
    · rw [min_eq_right h, max_eq_left h, show (1 - s₁) - (1 - s₂) = s₂ - s₁ by ring,
        abs_sub_comm, abs_of_nonneg (by linarith)]
  calc |(1 - s₁) ^ (1 / q) - (1 - s₂) ^ (1 / q)| = |y ^ (1 / q) - x ^ (1 / q)| := heq_abs
    _ = ((1 / q) * c ^ (1 / q - 1)) * (y - x) := hval
    _ ≤ 2 * |s₁ - s₂| := by
        rw [hyx]
        exact mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)

private lemma sphere_inter_near_point_gt_one {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 0 < n)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {X : Fin n → Set (PiLp (ENNReal.ofReal q) (fun _ : Fin n ↦ ℝ))}
    (hXd : ∀ j : Fin n, Dense (X j))
    (y : PiLp (ENNReal.ofReal q) (fun _ : Fin n ↦ ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Metric.ball y ε, w ∈ sphereFamilyInterLp (ENNReal.ofReal q) X := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let R₀ : ℝ := (1 / 2) * min (1 / 2) ((1 / (16 * q * (n : ℝ) ^ 2)) ^ (1 / (q - 1)))
  have hR₀_pos : 0 < R₀ := by positivity
  let r : ℝ := min (ε / 2) R₀
  have hr_pos : 0 < r := lt_min (by positivity) hR₀_pos
  have hr_lt_eps : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hr_le_R₀ : r ≤ R₀ := min_le_right _ _
  have h2r_le_half : 2 * r ≤ 1 / 2 := by
    have : 2 * R₀ ≤ 1 / 2 := by
      dsimp only [R₀]
      have hle : min (1 / 2) ((1 / (16 * q * (n : ℝ) ^ 2)) ^ (1 / (q - 1))) ≤ 1 / 2 :=
        min_le_left _ _
      linarith
    linarith
  have h2r_pow : (2 * r) ^ (q - 1) ≤ 1 / (16 * q * (n : ℝ) ^ 2) := by
    have h2r_le : 2 * r ≤ (1 / (16 * q * (n : ℝ) ^ 2)) ^ (1 / (q - 1)) := by
      have : 2 * R₀ ≤ (1 / (16 * q * (n : ℝ) ^ 2)) ^ (1 / (q - 1)) := by
        dsimp only [R₀]
        have hle := min_le_right (1 / 2) ((1 / (16 * q * (n : ℝ) ^ 2)) ^ (1 / (q - 1)))
        linarith
      linarith
    calc (2 * r) ^ (q - 1) ≤ ((1 / (16 * q * (n : ℝ) ^ 2)) ^ (1 / (q - 1))) ^ (q - 1) :=
          Real.rpow_le_rpow (by positivity) h2r_le hq1_pos.le
      _ = 1 / (16 * q * (n : ℝ) ^ 2) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq1_pos.ne', Real.rpow_one]
  let δ : ℝ := r / (4 * (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_r : δ ≤ r := by
    have h4n : (1 : ℝ) ≤ 4 * (n : ℝ) := by linarith
    exact div_le_self hr_pos.le h4n
  let p := ENNReal.ofReal q
  let hx_exists : ∀ j : Fin n,
      ∃ x ∈ X j, x ∈ Metric.ball (y + PiLp.single p j (1 : ℝ)) δ := fun j ↦ by
    obtain ⟨x, hx_b, hx_m⟩ :=
      (hXd j).inter_open_nonempty _ Metric.isOpen_ball ⟨_, Metric.mem_ball_self hδ_pos⟩
    exact ⟨x, hx_m, hx_b⟩
  choose x hx_mem hx_ball using hx_exists
  let Δ : Fin n → PiLp p (fun _ : Fin n ↦ ℝ) := fun j ↦ x j - (y + PiLp.single p j (1 : ℝ))
  have hΔ_lt : ∀ j : Fin n, ‖Δ j‖ < δ := fun j ↦ by
    simpa [Δ, Metric.mem_ball, dist_eq_norm] using hx_ball j
  have hΔ_le : ∀ j : Fin n, ‖Δ j‖ ≤ δ := fun j ↦ (hΔ_lt j).le
  let S : Fin n → PiLp p (fun _ : Fin n ↦ ℝ) → ℝ := fun j u ↦
    ∑ i ∈ Finset.univ.erase j, |u i - Δ j i| ^ q
  let G : PiLp p (fun _ : Fin n ↦ ℝ) → PiLp p (fun _ : Fin n ↦ ℝ) := fun u ↦
    WithLp.toLp p fun j : Fin n ↦ Δ j j + 1 - (1 - S j u) ^ (1 / q)
  let B : Set (PiLp p (fun _ : Fin n ↦ ℝ)) := Metric.closedBall 0 r
  have hcoord_le : ∀ u ∈ B, ∀ j i : Fin n, |u i - Δ j i| ≤ 2 * r := fun u hu j i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hu_i : |u i| ≤ r := by
      have := (PiLp.norm_apply_le u i).trans hu
      simpa [Real.norm_eq_abs] using this
    have hΔ_i : |Δ j i| ≤ δ := by
      have := (PiLp.norm_apply_le (Δ j) i).trans (hΔ_le j)
      simpa [Real.norm_eq_abs] using this
    calc |u i - Δ j i| ≤ |u i| + |Δ j i| := abs_sub _ _
      _ ≤ r + δ := add_le_add hu_i hΔ_i
      _ ≤ 2 * r := by linarith
  have hS_bound : ∀ u ∈ B, ∀ j : Fin n, S j u ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    intro u hu j
    refine ⟨Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _, ?_⟩
    have hcard : (Finset.univ.erase j : Finset (Fin n)).card ≤ n := by simp
    have hpow_le : (2 * r) ^ q = (2 * r) * (2 * r) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add (by positivity), Real.rpow_one]
    calc S j u ≤ ∑ _i ∈ Finset.univ.erase j, (2 * r) ^ q :=
          Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
            (hcoord_le u hu j i) hq_pos.le
      _ ≤ (n : ℝ) * (2 * r) ^ q := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (n : ℝ) * (2 * r) * (2 * r) ^ (q - 1) := by rw [hpow_le]; ring
      _ ≤ (n : ℝ) * (1 / 2) * (1 / (16 * q * (n : ℝ) ^ 2)) := by
          gcongr
      _ = 1 / (32 * q * (n : ℝ)) := by field_simp [hn_pos.ne', hq_pos.ne']; norm_num
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hn1, hq.le]
  have hS_le_r : ∀ u ∈ B, ∀ j : Fin n, S j u ≤ 2 * (n : ℝ) * (2 * r) ^ (q - 1) * r := by
    intro u hu j
    have hcard : (Finset.univ.erase j : Finset (Fin n)).card ≤ n := by simp
    have hpow_le : (2 * r) ^ q = (2 * r) * (2 * r) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add (by positivity), Real.rpow_one]
    calc S j u ≤ (n : ℝ) * (2 * r) ^ q := by
          refine (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
            (hcoord_le u hu j i) hq_pos.le).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * (n : ℝ) * (2 * r) ^ (q - 1) * r := by rw [hpow_le]; ring
  have hnorm_of_le : ∀ (w : PiLp p (fun _ : Fin n ↦ ℝ)) (M : ℝ), 0 ≤ M →
      (∀ j : Fin n, |w j| ≤ M) → ‖w‖ ≤ (n : ℝ) * M := by
    intro w M hM hw
    rw [piLp_norm_eq_sum_rpow hq.le]
    have hsum : ∑ i : Fin n, |w i| ^ q ≤ (n : ℝ) * M ^ q := by
      calc ∑ i : Fin n, |w i| ^ q ≤ ∑ _i : Fin n, M ^ q :=
            Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hw i) hq_pos.le
        _ = (n : ℝ) * M ^ q := by simp
    have hroot : (∑ i : Fin n, |w i| ^ q) ^ (1 / q) ≤ ((n : ℝ) * M ^ q) ^ (1 / q) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum
        (by positivity)
    have hmul : ((n : ℝ) * M ^ q) ^ (1 / q) = (n : ℝ) ^ (1 / q) * M := by
      rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg hM _),
        ← Real.rpow_mul hM, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hn_pow : (n : ℝ) ^ (1 / q) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (1 / q) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 ((div_le_one hq_pos).mpr hq.le)
        _ = (n : ℝ) := Real.rpow_one _
    exact hroot.trans (hmul ▸ mul_le_mul_of_nonneg_right hn_pow hM)
  have hG_maps : Set.MapsTo G B B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ j : Fin n, |G u j| ≤ r / (2 * (n : ℝ)) := by
      intro j
      have hΔj : |Δ j j| ≤ δ := by
        have := (PiLp.norm_apply_le (Δ j) j).trans (hΔ_le j)
        simpa [Real.norm_eq_abs] using this
      have hlip := one_sub_rpow_inv_lip hq (hS_bound u hu j)
        ⟨le_rfl, by norm_num⟩
      simp only [sub_zero, Real.one_rpow] at hlip
      have h1 : |1 - (1 - S j u) ^ (1 / q)| ≤ 2 * S j u := by
        simpa [abs_sub_comm, abs_of_nonneg (hS_bound u hu j).1] using hlip
      have h2 : 2 * S j u ≤ 4 * (n : ℝ) * (2 * r) ^ (q - 1) * r := by
        linarith [hS_le_r u hu j]
      have h3 : 4 * (n : ℝ) * (2 * r) ^ (q - 1) * r ≤ r / (4 * (n : ℝ)) := by
        calc 4 * (n : ℝ) * (2 * r) ^ (q - 1) * r
            ≤ 4 * (n : ℝ) * (1 / (16 * q * (n : ℝ) ^ 2)) * r := by
              gcongr
          _ = r / (4 * q * (n : ℝ)) := by field_simp [hn_pos.ne', hq_pos.ne']; norm_num
          _ ≤ r / (4 * (n : ℝ)) := by
              gcongr
              linarith
      have htri : |G u j| ≤ |Δ j j| + |1 - (1 - S j u) ^ (1 / q)| := by
        have hG_eq : G u j = Δ j j + (1 - (1 - S j u) ^ (1 / q)) := by
          change Δ j j + 1 - (1 - S j u) ^ (1 / q) = _
          ring
        rw [hG_eq]
        exact abs_add_le _ _
      have hsum : δ + r / (4 * (n : ℝ)) = r / (2 * (n : ℝ)) := by
        dsimp only [δ]
        ring
      linarith
    have hnr := hnorm_of_le (G u) (r / (2 * (n : ℝ))) (by positivity) hcoord
    have heq : (n : ℝ) * (r / (2 * (n : ℝ))) = r / 2 := by field_simp [hn_pos.ne']
    linarith
  have hG_lip : LipschitzOnWith (1 / 2 : NNReal) G B := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm]
    have hcoord : ∀ j : Fin n, |G u j - G v j| ≤ 2 * q * (n : ℝ) * (2 * r) ^ (q - 1) * ‖u - v‖ := by
      intro j
      have hlip := one_sub_rpow_inv_lip hq (hS_bound u hu j) (hS_bound v hv j)
      have hdiff : G u j - G v j = -((1 - S j u) ^ (1 / q) - (1 - S j v) ^ (1 / q)) := by
        change (Δ j j + 1 - (1 - S j u) ^ (1 / q)) - (Δ j j + 1 - (1 - S j v) ^ (1 / q)) = _
        ring
      rw [hdiff, abs_neg]
      have hSdiff : |S j u - S j v| ≤ q * (n : ℝ) * (2 * r) ^ (q - 1) * ‖u - v‖ := by
        have hsum_eq : S j u - S j v =
            ∑ i ∈ Finset.univ.erase j, (|u i - Δ j i| ^ q - |v i - Δ j i| ^ q) := by
          dsimp only [S]
          rw [Finset.sum_sub_distrib]
        rw [hsum_eq]
        have hterm : ∀ i : Fin n, |(|u i - Δ j i| ^ q - |v i - Δ j i| ^ q)| ≤
            q * (2 * r) ^ (q - 1) * ‖u - v‖ := fun i ↦ by
          have h1 := rpow_abs_sub_abs_le hq.le (by positivity) (hcoord_le u hu j i)
            (hcoord_le v hv j i)
          have h2 : |(u i - Δ j i) - (v i - Δ j i)| ≤ ‖u - v‖ := by
            rw [show (u i - Δ j i) - (v i - Δ j i) = (u - v) i by simp]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hcard : (Finset.univ.erase j : Finset (Fin n)).card ≤ n := by simp
        calc |∑ i ∈ Finset.univ.erase j, (|u i - Δ j i| ^ q - |v i - Δ j i| ^ q)|
            ≤ ∑ i ∈ Finset.univ.erase j, |(|u i - Δ j i| ^ q - |v i - Δ j i| ^ q)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.univ.erase j, q * (2 * r) ^ (q - 1) * ‖u - v‖ :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ ≤ (n : ℝ) * (q * (2 * r) ^ (q - 1) * ‖u - v‖) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = q * (n : ℝ) * (2 * r) ^ (q - 1) * ‖u - v‖ := by ring
      calc |(1 - S j u) ^ (1 / q) - (1 - S j v) ^ (1 / q)| ≤ 2 * |S j u - S j v| := hlip
        _ ≤ 2 * (q * (n : ℝ) * (2 * r) ^ (q - 1) * ‖u - v‖) := by gcongr
        _ = 2 * q * (n : ℝ) * (2 * r) ^ (q - 1) * ‖u - v‖ := by ring
    have hnorm_le := hnorm_of_le (G u - G v)
      (2 * q * (n : ℝ) * (2 * r) ^ (q - 1) * ‖u - v‖) (by positivity) hcoord
    calc ‖G u - G v‖ ≤ (n : ℝ) * (2 * q * (n : ℝ) * (2 * r) ^ (q - 1) * ‖u - v‖) := hnorm_le
      _ = 2 * q * (n : ℝ) ^ 2 * (2 * r) ^ (q - 1) * ‖u - v‖ := by ring
      _ ≤ 2 * q * (n : ℝ) ^ 2 * (1 / (16 * q * (n : ℝ) ^ 2)) * ‖u - v‖ := by gcongr
      _ = (1 / 8 : ℝ) * ‖u - v‖ := by field_simp [hn_pos.ne', hq_pos.ne']; ring
      _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by gcongr; norm_num
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace ↥B := hB_closed.completeSpace_coe
  have : Nonempty ↥B := ⟨⟨0, Metric.mem_closedBall_self hr_pos.le⟩⟩
  let Gsub : ↥B → ↥B := fun u ↦ ⟨G u.1, hG_maps u.2⟩
  have hGsub_contract : ContractingWith (1 / 2 : NNReal) Gsub := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    exact (lipschitzOnWith_iff_dist_le_mul.mp hG_lip) u.1 u.2 v.1 v.2
  let uStar : ↥B := hGsub_contract.fixedPoint Gsub
  have huStar_fix : G uStar.1 = uStar.1 :=
    congrArg Subtype.val hGsub_contract.fixedPoint_isFixedPt
  have huStar_norm : ‖uStar.1‖ ≤ r := by
    simpa [B, dist_zero_right] using Metric.mem_closedBall.mp uStar.2
  refine ⟨y + uStar.1, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt huStar_norm hr_lt_eps
  · rw [mem_sphereFamilyInterLp_iff]
    intro j
    refine ⟨x j, hx_mem j, ?_⟩
    rw [_root_.dist_comm, piLp_dist_eq_one_iff_rpow hq.le]
    have hdiff_eq : ∀ i : Fin n, (y + uStar.1) i - x j i =
        (uStar.1 i - Δ j i) - (if i = j then 1 else 0) := by
      intro i
      dsimp only [Δ]
      have hsi : (PiLp.single p j (1 : ℝ) : PiLp p (fun _ : Fin n ↦ ℝ)) i =
          if i = j then 1 else 0 := PiLp.single_apply p ℝ j (1 : ℝ) i
      simp only [PiLp.add_apply, PiLp.sub_apply, hsi]
      ring
    have hj_eq : uStar.1 j - Δ j j = 1 - (1 - S j uStar.1) ^ (1 / q) := by
      have hc := congrArg (fun v : PiLp p (fun _ : Fin n ↦ ℝ) ↦ v j) huStar_fix
      have hGc : G uStar.1 j = Δ j j + 1 - (1 - S j uStar.1) ^ (1 / q) := rfl
      linarith
    have hS_bd := hS_bound uStar.1 uStar.2 j
    have h1S_nn : 0 ≤ 1 - S j uStar.1 := by linarith [hS_bd.2]
    have hj_term : |(y + uStar.1) j - x j j| ^ q = 1 - S j uStar.1 := by
      rw [hdiff_eq j, ite_eq_left rfl, hj_eq]
      have hinner : (1 - (1 - S j uStar.1) ^ (1 / q)) - 1 = -((1 - S j uStar.1) ^ (1 / q)) := by
        ring
      rw [hinner, abs_neg, abs_of_nonneg (Real.rpow_nonneg h1S_nn _), ← Real.rpow_mul h1S_nn,
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ |(y + uStar.1) i - x j i| ^ q) (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j, |(y + uStar.1) i - x j i| ^ q = S j uStar.1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hdiff_eq i, ite_eq_right (Finset.ne_of_mem_erase hi), sub_zero]
    rw [← hsplit, hj_term, hrest]
    ring

/-- If `0 < n`, `1 ≤ q : ℝ`, and every `X j` is dense in `PiLp (ENNReal.ofReal q) (Fin n → ℝ)`,
then `sphereFamilyInterLp (ENNReal.ofReal q) X` is everywhere dense. -/
theorem dense_sphereFamilyInterLp {q : ℝ} (hq : 1 ≤ q) {n : ℕ} (hn : 0 < n)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {X : Fin n → Set (PiLp (ENNReal.ofReal q) (fun _ : Fin n ↦ ℝ))}
    (hXd : ∀ j : Fin n, Dense (X j)) :
    Dense (sphereFamilyInterLp (ENNReal.ofReal q) X) := by
  refine dense_iff_inter_open.mpr fun U hUo ⟨y, hyU⟩ ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo y hyU
  rcases eq_or_lt_of_le hq with rfl | hgt
  · let e : PiLp (ENNReal.ofReal (1 : ℝ)) (fun _ : Fin n ↦ ℝ) ≃ᵢ
        PiLp 1 (fun _ : Fin n ↦ ℝ) :=
      { toFun := fun v ↦ WithLp.toLp 1 (WithLp.ofLp v)
        invFun := fun v ↦ WithLp.toLp (ENNReal.ofReal (1 : ℝ)) (WithLp.ofLp v)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := fun u v ↦ by
          simp only [edist_dist]
          congr 1
          have h1 : (0 : ℝ) < (ENNReal.ofReal (1 : ℝ)).toReal := by norm_num
          have h2 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
          rw [PiLp.dist_eq_sum h1, PiLp.dist_eq_sum h2]
          simp }
    let X' : Fin n → Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) := fun j ↦ e '' X j
    have hX'_dense : ∀ j : Fin n, Dense (X' j) := fun j ↦ by
      have himg : X' j = e.symm ⁻¹' X j := by
        ext v
        exact ⟨fun ⟨u, hu, heq⟩ ↦ by simpa [← heq] using hu,
          fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
      rw [himg]
      exact (hXd j).preimage e.symm.toHomeomorph.isOpenMap
    obtain ⟨w', hw'_ball, hw'_mem⟩ := sphere_inter_near_point_one hn hX'_dense (e y) hε
    refine ⟨e.symm w', hball ?_, ?_⟩
    · rw [Metric.mem_ball, ← e.dist_eq (e.symm w') y, e.apply_symm_apply]
      exact hw'_ball
    · rw [mem_sphereFamilyInterLp_iff] at hw'_mem ⊢
      intro j
      obtain ⟨x', hx', hdx'⟩ := hw'_mem j
      obtain ⟨x, hx, rfl⟩ := hx'
      refine ⟨x, hx, ?_⟩
      rw [← e.dist_eq x (e.symm w'), e.apply_symm_apply]
      exact hdx'
  · obtain ⟨w, hw_ball, hw_mem⟩ := sphere_inter_near_point_gt_one hgt hn hXd y hε
    exact ⟨w, hball hw_ball, hw_mem⟩

end LpDensity

end Papers.arxiv_2607_19946
