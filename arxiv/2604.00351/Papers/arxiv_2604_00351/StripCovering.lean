module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00351.Defs
import Papers.arxiv_2604_00351.StripSplitting

/-!
# Angular Strip-Covering Measure Bound and Segment-Crossing Lemma

Proves the total angular interval covering bound for a distinguished three-element set outside
`omegaSet`, yielding a rotation separating all three points from `{z : ℂ | |z.im| ≤ 1}` and
deducing Lemma 3.5 (`lemIfNotAsteriskThenNoOppositeStrips`).

## Main declarations

- `Papers.arxiv_2604_00351.lemIfNotAsteriskThenNoOppositeStrips`: if a line segment between two
  points of a distinguished set intersects the closed unit disc, the set is splittable by a strip.

## Source correspondence

Formalizes Section 3 Lemma 3.5 (`\label{lemIfNotAsteriskThenNoOppositeStrips}`, lines 237–291) of
`Kukumber_4.tex` (`arXiv:2604.00351`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate

private theorem exists_third_of_encard_eq_three {α : Type*} {E : Set α} (hcard : E.encard = 3)
    {x y : α} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) :
    ∃ z ∈ E, z ≠ x ∧ z ≠ y ∧ E = {x, y, z} := by
  classical
  have hfin : E.Finite := Set.finite_of_encard_eq_coe (by rw [hcard]; rfl)
  let S : Finset α := hfin.toFinset
  have hScard : S.card = 3 :=
    Nat.cast_injective (R := ℕ∞) (by rw [← hfin.encard_eq_coe_toFinset_card, hcard]; rfl)
  have hxS : x ∈ S := hfin.mem_toFinset.mpr hx
  have hyS : y ∈ S := hfin.mem_toFinset.mpr hy
  have hcard1 : ((S.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩),
      Finset.card_erase_of_mem hxS, hScard]
  obtain ⟨z, hzRem⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase x).erase y).card)
  have hzEx := (Finset.mem_erase.mp hzRem).2
  have hzy := (Finset.mem_erase.mp hzRem).1
  have hzx := (Finset.mem_erase.mp hzEx).1
  have hzS := (Finset.mem_erase.mp hzEx).2
  have hSub : ({x, y, z} : Finset α) ⊆ S := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> first | exact hxS | exact hyS | exact hzS
  have hTcard : ({x, y, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
      Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
  have hEq := Finset.eq_of_subset_of_card_le hSub (by omega)
  refine ⟨z, hfin.mem_toFinset.mp hzS, hzx, hzy, ?_⟩
  have hSetEq : (({x, y, z} : Finset α) : Set α) = (S : Set α) :=
    congrArg (fun T : Finset α ↦ (T : Set α)) hEq
  simpa [S, hfin.coe_toFinset] using hSetEq.symm

private theorem div_circleExp_eq (z : ℂ) (t : ℝ) :
    z / (Circle.exp t : ℂ) = z * Complex.exp (-((t : ℂ) * Complex.I)) := by
  rw [div_eq_mul_inv, Circle.coe_exp, ← Complex.exp_neg]

/-! ### Lemma 3.5: Non-Crossing Property and Strip Cover Estimate -/

private theorem norm_ge_sqrt_five_of_notMem_omegaSet {z : ℂ} (hz : z ∉ omegaSet)
    (him : |(z / (((4 + 3 * Complex.I) / 5 : ℂ))).im| ≤ 1) : √5 ≤ ‖z‖ := by
  rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hz
  have h1 : 4 ≤ ‖z - 1‖ ^ 2 := by nlinarith [hz.1]
  have h2 : 4 ≤ ‖z - (-1)‖ ^ 2 := by nlinarith [hz.2]
  have hnorm1 : (z.re - 1) ^ 2 + z.im ^ 2 ≥ 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h1
    nlinarith
  have hnorm2 : (z.re + 1) ^ 2 + z.im ^ 2 ≥ 4 := by
    rw [sub_neg_eq_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero] at h2
    nlinarith
  have him_eq : (z / (((4 + 3 * Complex.I) / 5 : ℂ))).im = (4 * z.im - 3 * z.re) / 5 := by
    rw [Complex.div_im]; norm_num [Complex.normSq_apply]; ring
  rw [him_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), div_le_one (by norm_num)] at him
  have him_sq : (4 * z.im - 3 * z.re) ^ 2 ≤ 25 := by
    have := abs_le.mp him; nlinarith [this.1, this.2]
  have hsq5 : 5 ≤ z.re ^ 2 + z.im ^ 2 := by
    by_cases hre : 1 ≤ |z.re|
    · rcases le_total 0 z.re with h0 | h0 <;>
        [rw [abs_of_nonneg h0] at hre; rw [abs_of_nonpos h0] at hre] <;> nlinarith
    · push Not at hre; have hre_lt := abs_lt.mp hre
      have hre_sq : z.re ^ 2 < 1 := by nlinarith [hre_lt.1, hre_lt.2]
      have hy_ub : 16 * z.im ^ 2 ≤ (5 + 3 * |z.re|) ^ 2 := by
        have htri : |4 * z.im| ≤ |4 * z.im - 3 * z.re| + |3 * z.re| := calc
          |4 * z.im| = |(4 * z.im - 3 * z.re) + 3 * z.re| := by ring_nf
          _ ≤ |4 * z.im - 3 * z.re| + |3 * z.re| := abs_add_le _ _
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
        have h16 := pow_le_pow_left₀ (by positivity)
          (by linarith : 4 * |z.im| ≤ 5 + 3 * |z.re|) 2
        nlinarith [sq_abs z.im]
      have hy_lb : z.im ^ 2 ≥ 3 + 2 * |z.re| - z.re ^ 2 := by
        rcases le_total 0 z.re with h0 | h0 <;>
          [rw [abs_of_nonneg h0]; rw [abs_of_nonpos h0]] <;> nlinarith
      have hpoly : (1 - |z.re|) * (23 + 25 * |z.re|) > 0 :=
        mul_pos (by linarith) (by linarith [abs_nonneg z.re])
      nlinarith [sq_abs z.re]
  calc √5 ≤ √(‖z‖ ^ 2) := Real.sqrt_le_sqrt (by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; exact hsq5)
    _ = ‖z‖ := Real.sqrt_sq (norm_nonneg z)

private theorem not_mem_both_bands {z : ℂ} (hz : z ∉ omegaSet)
    (h1 : |(z / (((4 + 3 * Complex.I) / 5 : ℂ))).im| ≤ 1)
    (h2 : |(z * (((4 + 3 * Complex.I) / 5 : ℂ))).im| ≤ 1) : False := by
  have h3 := sqrt_three_le_norm_of_notMem_omegaSet hz
  have hsq3 : 3 ≤ z.re ^ 2 + z.im ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 3) h3 2
    rw [Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    linarith
  have him1 : (z / (((4 + 3 * Complex.I) / 5 : ℂ))).im = (4 * z.im - 3 * z.re) / 5 := by
    rw [Complex.div_im]; norm_num [Complex.normSq_apply]; ring
  have him2 : (z * (((4 + 3 * Complex.I) / 5 : ℂ))).im = (4 * z.im + 3 * z.re) / 5 := by
    simp [Complex.mul_im]; ring
  rw [him1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), div_le_one (by norm_num)] at h1
  rw [him2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), div_le_one (by norm_num)] at h2
  have hb1 := abs_le.mp h1; have hb2 := abs_le.mp h2
  nlinarith [sq_nonneg (4 * z.im - 3 * z.re), sq_nonneg (4 * z.im + 3 * z.re)]

private theorem arcsin_measure_bound :
    4 * Real.arcsin (1 / √3) + 8 * Real.arcsin (1 / √5) < 2 * Real.pi := by
  have hs5 : 1 ≤ √5 := (Real.lt_sqrt_of_sq_lt (by norm_num)).le
  have hr5_0 : 0 ≤ 1 / √5 := by positivity
  have hr5_1 : 1 / √5 ≤ 1 := (div_le_one (by positivity)).mpr hs5
  set α := Real.arcsin (1 / √5)
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr hr5_0
  have hαpi : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hcos2 : Real.cos (2 * α) = 3 / 5 := by
    rw [Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt (by nlinarith [hr5_0, hr5_1])]
    have hsq5 : (1 / √5) ^ 2 = 1 / 5 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have h2α_eq : 2 * α = Real.arccos (3 / 5) :=
    (Real.arccos_eq_of_eq_cos (by linarith) (by linarith) hcos2.symm).symm
  have hlt_cos : 1 / √3 < 3 / 5 := by
    have hsq : (1 / √3) ^ 2 < (3 / 5) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [sq_nonneg (3 / 5 - 1 / √3)]
  have harccos_lt : Real.arccos (3 / 5) < Real.arccos (1 / √3) :=
    Real.arccos_lt_arccos (by linarith [show (0 : ℝ) ≤ 1 / √3 by positivity]) hlt_cos (by norm_num)
  rw [← h2α_eq, Real.arccos_eq_pi_div_two_sub_arcsin] at harccos_lt; linarith

private theorem le_sum_length_of_Icc_subset_iUnion_Ioo_aux {ι : Type*} (a b : ι → ℝ) :
    ∀ (n : ℕ) (s : Finset ι), s.card = n → ∀ A B : ℝ, A ≤ B →
    Set.Icc A B ⊆ ⋃ i ∈ s, Set.Ioo (a i) (b i) → B - A ≤ ∑ i ∈ s, max (b i - a i) 0 := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard A B hAB hsub
    have hB : B ∈ ⋃ i ∈ s, Set.Ioo (a i) (b i) := hsub ⟨hAB, le_rfl⟩
    rw [Set.mem_iUnion₂] at hB; obtain ⟨i₀, hi₀, ha₀, hb₀⟩ := hB
    by_cases hA : a i₀ ≤ A
    · exact (le_max_of_le_left (by linarith)).trans
        (Finset.single_le_sum (fun i _ ↦ le_max_right _ _) hi₀)
    · push Not at hA
      have hsub' : Set.Icc A (a i₀) ⊆ ⋃ i ∈ s.erase i₀, Set.Ioo (a i) (b i) := fun x hx ↦ by
        have hxU := hsub ⟨hx.1, hx.2.trans ha₀.le⟩; rw [Set.mem_iUnion₂] at hxU ⊢
        obtain ⟨i, hi, hxi⟩ := hxU
        exact ⟨i, Finset.mem_erase.mpr ⟨fun h ↦ by subst h; linarith [hx.2, hxi.1], hi⟩, hxi⟩
      have hleft := ih _ (hcard ▸ Finset.card_erase_lt_of_mem hi₀) (s.erase i₀) rfl A
        (a i₀) hA.le hsub'
      have hright : B - a i₀ ≤ max (b i₀ - a i₀) 0 := le_max_of_le_left (by linarith)
      have hsum := Finset.sum_erase_add s (fun i ↦ max (b i - a i) 0) hi₀
      linarith

private theorem le_sum_length_of_Icc_subset_iUnion_Icc {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hsub : Set.Icc A B ⊆ ⋃ i ∈ s, Set.Icc (a i) (b i)) :
    B - A ≤ ∑ i ∈ s, max (b i - a i) 0 := by
  classical
  by_contra hlt; push Not at hlt
  let s' := s.filter (fun i ↦ a i ≤ b i)
  have hs'_le : ∀ i ∈ s', a i ≤ b i := fun i hi ↦
    (Finset.mem_filter.mp (show i ∈ s.filter (fun j ↦ a j ≤ b j) from hi)).2
  have hsub' : Set.Icc A B ⊆ ⋃ i ∈ s', Set.Icc (a i) (b i) := fun x hx ↦ by
    have hxU := hsub hx; rw [Set.mem_iUnion₂] at hxU ⊢; obtain ⟨i, hi, hxi⟩ := hxU
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hxi.1.trans hxi.2⟩, hxi⟩
  have hsum_eq : ∑ i ∈ s', (b i - a i) = ∑ i ∈ s, max (b i - a i) 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ a i ≤ b i)]
    have h0 : ∑ i ∈ s.filter (fun i ↦ ¬ a i ≤ b i), max (b i - a i) 0 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ max_eq_right (by linarith [(Finset.mem_filter.mp hi).2])
    have h1 : ∑ i ∈ s', max (b i - a i) 0 = ∑ i ∈ s', (b i - a i) :=
      Finset.sum_congr rfl fun i hi ↦ max_eq_left (by linarith [hs'_le i hi])
    rw [h1, h0, add_zero]
  let ε : ℝ := (B - A - ∑ i ∈ s, max (b i - a i) 0) / (2 * (s'.card + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hsubO : Set.Icc A B ⊆ ⋃ i ∈ s', Set.Ioo (a i - ε) (b i + ε) := fun x hx ↦ by
    have hxU := hsub' hx; rw [Set.mem_iUnion₂] at hxU ⊢; obtain ⟨i, hi, hlo, hhi⟩ := hxU
    exact ⟨i, hi, by linarith, by linarith⟩
  have hbound := le_sum_length_of_Icc_subset_iUnion_Ioo_aux (fun i ↦ a i - ε) (fun i ↦ b i + ε)
    s'.card s' rfl A B hAB hsubO
  have hsumO : ∑ i ∈ s', max ((b i + ε) - (a i - ε)) 0 =
      ∑ i ∈ s', (b i - a i) + (s'.card : ℝ) * (2 * ε) := by
    have hcongr : ∑ i ∈ s', max ((b i + ε) - (a i - ε)) 0 = ∑ i ∈ s', (b i - a i + 2 * ε) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [max_eq_left (by linarith [hs'_le i hi, hε])]; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsumO, hsum_eq] at hbound
  have hltε : (s'.card : ℝ) * (2 * ε) < B - A - ∑ i ∈ s, max (b i - a i) 0 := by
    calc (s'.card : ℝ) * (2 * ε)
        = ((s'.card : ℝ) / ((s'.card : ℝ) + 1)) * (B - A - ∑ i ∈ s, max (b i - a i) 0) := by
          dsimp [ε]; field_simp
      _ < 1 * (B - A - ∑ i ∈ s, max (b i - a i) 0) := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (lt_add_one _)) (sub_pos.mpr hlt)
      _ = B - A - ∑ i ∈ s, max (b i - a i) 0 := one_mul _
  linarith

private theorem exists_fin4_strip_cover {z : ℂ} (hz : √3 ≤ ‖z‖) :
    ∃ (lo hi : Fin 4 → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |(z / (Circle.exp t : ℂ)).im| ≤ 1 →
        ∃ m : Fin 4, t ∈ Set.Icc (lo m) (hi m)) ∧
      ∑ m : Fin 4, max (hi m - lo m) 0 = 4 * Real.arcsin (1 / ‖z‖) := by
  have hz1 : 1 < ‖z‖ := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le hz
  obtain ⟨t₀, ht₀_im, ht₀_re⟩ := exists_rot_pos_real (norm_pos_iff.mp (zero_lt_one.trans hz1))
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.pi_pos t₀ 0
  let s₀ : ℝ := t₀ + k • Real.pi
  have hs₀ : s₀ ∈ Set.Ico (0 : ℝ) Real.pi := by simpa [s₀] using hk
  let α : ℝ := Real.arcsin (1 / ‖z‖)
  have hα0 : 0 < α := Real.arcsin_pos.mpr (div_pos one_pos (zero_lt_one.trans hz1))
  have hα_lt : α < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (zero_lt_one.trans hz1)).mpr hz1)
  let lo : Fin 4 → ℝ := ![max (s₀ - Real.pi - α) 0, max (s₀ - α) 0,
    max (s₀ + Real.pi - α) 0, max (s₀ + 2 * Real.pi - α) 0]
  let hi : Fin 4 → ℝ := ![min (s₀ - Real.pi + α) (2 * Real.pi), min (s₀ + α) (2 * Real.pi),
    min (s₀ + Real.pi + α) (2 * Real.pi), min (s₀ + 2 * Real.pi + α) (2 * Real.pi)]
  refine ⟨lo, hi, ?_, ?_⟩
  · intro t ht hband
    rw [div_circleExp_eq, lemArcsin_i hz1 ht₀_im ht₀_re] at hband
    obtain ⟨n', hn'⟩ := hband; let n : ℤ := n' - k
    have hs_eq : t₀ + Real.pi * (n' : ℝ) = s₀ + Real.pi * (n : ℝ) := by
      dsimp [s₀, n]; rw [zsmul_eq_mul]; push_cast; ring
    rw [hs_eq] at hn'
    have hn_lo : (-1 : ℤ) ≤ n := by
      by_contra hlt; push Not at hlt
      have hle : (n : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hpi : Real.pi * (n : ℝ) ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
      linarith [ht.1, hn'.2, hs₀.2, hα_lt]
    have hn_hi : n ≤ 2 := by
      by_contra hlt; push Not at hlt
      have hge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt
      have hpi : 3 * Real.pi ≤ Real.pi * (n : ℝ) := by nlinarith [Real.pi_pos]
      linarith [ht.2, hn'.1, hs₀.1, hα_lt]
    rcases (show n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 by omega) with hn1 | hn2 | hn3 | hn4
    · rw [hn1] at hn'
      exact ⟨0, max_le (by linarith [hn'.1]) ht.1, le_min (by linarith [hn'.2]) ht.2⟩
    · rw [hn2] at hn'
      exact ⟨1, max_le (by linarith [hn'.1]) ht.1, le_min (by linarith [hn'.2]) ht.2⟩
    · rw [hn3] at hn'
      exact ⟨2, max_le (by linarith [hn'.1]) ht.1, le_min (by linarith [hn'.2]) ht.2⟩
    · rw [hn4] at hn'
      exact ⟨3, max_le (by linarith [hn'.1]) ht.1, le_min (by linarith [hn'.2]) ht.2⟩
  · rw [Fin.sum_univ_four]
    have hlo0 : lo 0 = 0 := max_eq_right (by linarith [hs₀.2, hα0])
    have hhi0 : hi 0 = s₀ - Real.pi + α :=
      min_eq_left (by linarith [hs₀.2, hα_lt, Real.pi_pos])
    have hlo1 : lo 1 = max (s₀ - α) 0 := rfl
    have hhi1 : hi 1 = s₀ + α := min_eq_left (by linarith [hs₀.2, hα_lt])
    have hlo2 : lo 2 = s₀ + Real.pi - α := max_eq_left (by linarith [hs₀.1, hα_lt])
    have hhi2 : hi 2 = min (s₀ + Real.pi + α) (2 * Real.pi) := rfl
    have hlo3 : lo 3 = s₀ + 2 * Real.pi - α := max_eq_left (by linarith [hs₀.1, hα_lt, Real.pi_pos])
    have hhi3 : hi 3 = 2 * Real.pi := min_eq_right (by linarith [hs₀.1, hα0])
    rw [hlo0, hhi0, hlo1, hhi1, hlo2, hhi2, hlo3, hhi3]
    have h13 : max (s₀ + α - max (s₀ - α) 0) 0 +
        max (2 * Real.pi - (s₀ + 2 * Real.pi - α)) 0 = 2 * α := by
      rcases le_total s₀ α with hle | hge
      · have hA : max (s₀ - α) 0 = 0 := max_eq_right (by linarith)
        rw [hA, sub_zero, max_eq_left (by linarith [hs₀.1, hα0]), max_eq_left (by linarith)]; ring
      · have hA : max (s₀ - α) 0 = s₀ - α := max_eq_left (by linarith)
        rw [hA, max_eq_left (by linarith [hα0]), max_eq_right (by linarith)]; ring
    have h02 : max (s₀ - Real.pi + α - 0) 0 +
        max (min (s₀ + Real.pi + α) (2 * Real.pi) - (s₀ + Real.pi - α)) 0 = 2 * α := by
      rcases le_total (s₀ + α) Real.pi with hle | hge
      · have hA : max (s₀ - Real.pi + α - 0) 0 = 0 := max_eq_right (by linarith)
        have hB : min (s₀ + Real.pi + α) (2 * Real.pi) = s₀ + Real.pi + α :=
          min_eq_left (by linarith)
        rw [hA, hB, max_eq_left (by linarith [hα0])]; ring
      · have hA : max (s₀ - Real.pi + α - 0) 0 = s₀ - Real.pi + α := by
          rw [sub_zero]; exact max_eq_left (by linarith)
        have hB : min (s₀ + Real.pi + α) (2 * Real.pi) = 2 * Real.pi := min_eq_right (by linarith)
        rw [hA, hB, max_eq_left (by linarith [hs₀.2, hα0])]; ring
    linarith

private theorem exists_circle_all_im_gt_one {E : Set ℂ} (hE : IsDistinguished E) :
    ∃ b : Circle, ∀ z ∈ E, 1 < |(z / (b : ℂ)).im| := by
  obtain ⟨hEcard, hEOm, _⟩ := (isDistinguished_def E).mp hE
  by_contra hAll; push Not at hAll
  let b₀Val : ℂ := (4 + 3 * Complex.I) / 5
  have hb₀Norm : b₀Val ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖b₀Val‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [b₀Val]; norm_num
    rcases sq_eq_one_iff.mp hsq with h | h <;> [exact h; linarith [norm_nonneg b₀Val]]
  let b₀ : Circle := ⟨b₀Val, hb₀Norm⟩
  obtain ⟨z₁, hz₁E, hz₁im⟩ := hAll b₀
  obtain ⟨z₂, hz₂E, hz₂im⟩ := hAll b₀⁻¹
  have hz₁_notOm : z₁ ∉ omegaSet := Set.disjoint_left.mp hEOm hz₁E
  have hz₂_notOm : z₂ ∉ omegaSet := Set.disjoint_left.mp hEOm hz₂E
  have hz₁_sq5 : √5 ≤ ‖z₁‖ := norm_ge_sqrt_five_of_notMem_omegaSet hz₁_notOm hz₁im
  have hz₂_im' : |(z₂ * (b₀ : ℂ)).im| ≤ 1 := by
    simpa [Circle.coe_inv, div_inv_eq_mul] using hz₂im
  have hz₂_sq5 : √5 ≤ ‖z₂‖ := by
    have hz₂_conj_notOm : conj z₂ ∉ omegaSet := fun hOm ↦ by
      apply hz₂_notOm; rw [mem_omegaSet] at hOm ⊢
      rcases hOm with h | h
      · left; have heq : conj z₂ - 1 = conj (z₂ - 1) := by simp
        rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at h
      · right; have heq : conj z₂ - (-1) = conj (z₂ - (-1)) := by simp
        rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at h
    have hz₂_conj_im : |(conj z₂ / (b₀ : ℂ)).im| ≤ 1 := by
      have heq : (conj z₂ / (b₀ : ℂ)).im = -(z₂ * (b₀ : ℂ)).im := by
        dsimp [b₀, b₀Val]; rw [Complex.div_im, Complex.mul_im]; simp [Complex.normSq_apply]; ring
      rwa [heq, abs_neg]
    simpa [Complex.norm_conj] using norm_ge_sqrt_five_of_notMem_omegaSet hz₂_conj_notOm hz₂_conj_im
  have hz12 : z₁ ≠ z₂ := fun h ↦ by subst h; exact not_mem_both_bands hz₁_notOm hz₁im hz₂_im'
  obtain ⟨z₃, hz₃E, _, _, hEq⟩ := exists_third_of_encard_eq_three hEcard hz₁E hz₂E hz12
  have hz₃_sq3 : √3 ≤ ‖z₃‖ :=
    sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm hz₃E)
  obtain ⟨lo₁, hi₁, hcov₁, hsum₁⟩ :=
    exists_fin4_strip_cover ((Real.sqrt_le_sqrt (by norm_num)).trans hz₁_sq5)
  obtain ⟨lo₂, hi₂, hcov₂, hsum₂⟩ :=
    exists_fin4_strip_cover ((Real.sqrt_le_sqrt (by norm_num)).trans hz₂_sq5)
  obtain ⟨lo₃, hi₃, hcov₃, hsum₃⟩ := exists_fin4_strip_cover hz₃_sq3
  let lo : Fin 3 × Fin 4 → ℝ := fun k ↦ match k.1 with | 0 => lo₁ k.2 | 1 => lo₂ k.2 | 2 => lo₃ k.2
  let hi : Fin 3 × Fin 4 → ℝ := fun k ↦ match k.1 with | 0 => hi₁ k.2 | 1 => hi₂ k.2 | 2 => hi₃ k.2
  have hSub : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin 3 × Fin 4)), Set.Icc (lo k) (hi k) := fun t ht ↦ by
    obtain ⟨z, hzE, hzim⟩ := hAll (Circle.exp t); rw [Set.mem_iUnion₂]
    have hzmem : z = z₁ ∨ z = z₂ ∨ z = z₃ := by
      simpa [hEq, Set.mem_insert_iff, Set.mem_singleton_iff] using hzE
    rcases hzmem with rfl | rfl | rfl
    · obtain ⟨m, hm⟩ := hcov₁ t ht hzim; exact ⟨(0, m), Finset.mem_univ _, hm⟩
    · obtain ⟨m, hm⟩ := hcov₂ t ht hzim; exact ⟨(1, m), Finset.mem_univ _, hm⟩
    · obtain ⟨m, hm⟩ := hcov₃ t ht hzim; exact ⟨(2, m), Finset.mem_univ _, hm⟩
  have hCover := le_sum_length_of_Icc_subset_iUnion_Icc Finset.univ lo hi
    (by linarith [Real.pi_pos]) hSub
  have hSumEq : ∑ k : Fin 3 × Fin 4, max (hi k - lo k) 0 =
      4 * Real.arcsin (1 / ‖z₁‖) + 4 * Real.arcsin (1 / ‖z₂‖) + 4 * Real.arcsin (1 / ‖z₃‖) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]; dsimp [lo, hi]; rw [hsum₁, hsum₂, hsum₃]
  have ha₁ := Real.arcsin_le_arcsin
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hz₁_sq5)
  have ha₂ := Real.arcsin_le_arcsin
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hz₂_sq5)
  have ha₃ := Real.arcsin_le_arcsin
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hz₃_sq3)
  linarith [arcsin_measure_bound]

private theorem convex_div_circle_im_lt (b : Circle) (c : ℝ) :
    Convex ℝ {u : ℂ | (u / (b : ℂ)).im < c} := fun x hx y hy s t hs ht hst ↦ by
  simp only [Set.mem_ofPred_eq, add_div, Complex.add_im, Complex.real_smul, mul_div_assoc,
    Complex.im_ofReal_mul] at hx hy ⊢
  rcases lt_or_eq_of_le hs with hs_pos | rfl
  · have h1 : s * (x / (b : ℂ)).im < s * c := mul_lt_mul_of_pos_left hx hs_pos
    have h2 : t * (y / (b : ℂ)).im ≤ t * c := mul_le_mul_of_nonneg_left hy.le ht
    linarith [show s * c + t * c = c by linear_combination c * hst]
  · simp only [zero_add] at hst; subst hst; linarith

private theorem convex_div_circle_im_gt (b : Circle) (c : ℝ) :
    Convex ℝ {u : ℂ | c < (u / (b : ℂ)).im} := fun x hx y hy s t hs ht hst ↦ by
  simp only [Set.mem_ofPred_eq, add_div, Complex.add_im, Complex.real_smul, mul_div_assoc,
    Complex.im_ofReal_mul] at hx hy ⊢
  rcases lt_or_eq_of_le hs with hs_pos | rfl
  · have h1 : s * c < s * (x / (b : ℂ)).im := mul_lt_mul_of_pos_left hx hs_pos
    have h2 : t * c ≤ t * (y / (b : ℂ)).im := mul_le_mul_of_nonneg_left hy.le ht
    linarith [show s * c + t * c = c by linear_combination c * hst]
  · simp only [zero_add] at hst; subst hst; linarith

/-- If the line segment between two points of a distinguished set intersects the closed unit disc,
then the set is splittable by a strip. -/
theorem lemIfNotAsteriskThenNoOppositeStrips {E : Set ℂ} (hE : IsDistinguished E)
    (hConv : ∃ w ∈ E, ∃ z ∈ E,
      (convexHull ℝ ({z, w} : Set ℂ) ∩ Metric.closedBall 0 1).Nonempty) :
    IsSplittableByStrip E := by
  have hEcard : E.encard = 3 := ((isDistinguished_def E).mp hE).1
  obtain ⟨b, hb⟩ := exists_circle_all_im_gt_one hE
  obtain ⟨w, hwE, z, hzE, p, hpConv, hpBall⟩ := hConv
  have hNormP : ‖p / (b : ℂ)‖ ≤ 1 := by
    rw [norm_div, Circle.norm_coe, div_one]
    simpa [Metric.mem_closedBall, dist_zero_right] using hpBall
  have hNotAllNeg : ∃ u ∈ E, 1 < (u / (b : ℂ)).im := by
    by_contra hno; push Not at hno
    have hlt : ∀ u ∈ E, (u / (b : ℂ)).im < -1 := fun u hu ↦ by
      have him := hb u hu
      have hne : (u / (b : ℂ)).im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at him; linarith
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rwa [abs_of_neg hneg, lt_neg] at him
      · linarith [abs_of_pos hpos ▸ him, hno u hu]
    have hSub : convexHull ℝ ({z, w} : Set ℂ) ⊆ {u : ℂ | (u / (b : ℂ)).im < -1} :=
      convexHull_min (fun u hu ↦ by rcases hu with rfl | rfl <;> [exact hlt _ hzE; exact hlt _ hwE])
        (convex_div_circle_im_lt b (-1))
    linarith [(abs_le.mp ((Complex.abs_im_le_norm (p / (b : ℂ))).trans hNormP)).1,
      show (p / (b : ℂ)).im < -1 from hSub hpConv]
  have hNotAllPos : ∃ u ∈ E, (u / (b : ℂ)).im < -1 := by
    by_contra hno; push Not at hno
    have hgt : ∀ u ∈ E, 1 < (u / (b : ℂ)).im := fun u hu ↦ by
      have him := hb u hu
      have hne : (u / (b : ℂ)).im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at him; linarith
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · linarith [abs_of_neg hneg ▸ him, hno u hu]
      · rwa [abs_of_pos hpos] at him
    have hSub : convexHull ℝ ({z, w} : Set ℂ) ⊆ {u : ℂ | 1 < (u / (b : ℂ)).im} :=
      convexHull_min (fun u hu ↦ by rcases hu with rfl | rfl <;> [exact hgt _ hzE; exact hgt _ hwE])
        (convex_div_circle_im_gt b 1)
    linarith [(abs_le.mp ((Complex.abs_im_le_norm (p / (b : ℂ))).trans hNormP)).2,
      show 1 < (p / (b : ℂ)).im from hSub hpConv]
  exact (isSplittableByStrip_def E).mpr ⟨hEcard, b, hb, hNotAllNeg, hNotAllPos⟩

end

end Papers.arxiv_2604_00351

end
