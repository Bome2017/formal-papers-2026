module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Discrete
   Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic
   Exposition", arXiv:2605.00006, https://arxiv.org/abs/2605.00006. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00006.Defs

import Papers.arxiv_2605_00006.BlockEngine
import Papers.arxiv_2605_00006.SigmaProperties
import Papers.arxiv_2605_00006.SmallCircleOptimality

/-!
# Model I: Exact Discrete Quantization on the Equator

This file formalizes Section 4, Appendix B (concrete smoothing example), and Appendix C.1 of
`arXiv:2605.00006` (`Revisioin2.tex`), giving the exact
circle-constrained order-2 quantization error and optimal codebooks for `N` uniformly spaced
support points on the equator of `S^2`.

All results are proved under standard Lean axioms without unfolding imported definitions.

## Main declarations

- `modelI_nondivisible_exact`: repaired exact formula for `constrainedQuantError equator
  (equatorSample N) n` for all `1 ≤ N` and `1 ≤ n`.
- `modelI_nondivisible_exists_optimal`, `modelI_nondivisible_exists_balanced_optimal`,
  `modelI_nondivisible_optimal_card_eq`: existence and balanced-block structure of optimal
  equatorial codebooks.
- `equatorRegularCodebook`, `modelI_divisible_exact`, `modelI_divisible_exact_inv_sq`,
  `modelI_divisible_optimal_codebook`: repaired divisible-case formula
  and attainment by evenly spaced equatorial codebooks.
- `modelI_eq_zero_of_le`, `modelI_sample_codebook_distortion_zero`, `modelI_one_exact`,
  `modelI_one_optimal_iff`, `modelI_one_pi_strict_suboptimal`: extreme-case consistency checks
  and exact `n = 1` optimal-codepoint characterization.
- `modelI_example_12_5`, `appendixB_smoothing_example_15_4`, `modelI_example_15_4`: worked
  examples (`N = 12, n = 5` and `N = 15, n = 4`).
-/

namespace Papers.arxiv_2605_00006

noncomputable section

public section

/-! ### Private auxiliary lemmas -/

private lemma equatorSample_eq_smallCircleSample (N : ℕ) :
    equatorSample N = smallCircleSample 0 N :=
  funext fun k ↦ by rw [equatorSample_def, smallCircleSample_def]

private lemma equator_nonempty : equator.Nonempty :=
  ⟨spherePoint 0 0, by rw [equator_def]; exact spherePoint_mem_smallCircle 0 0⟩

private lemma smallCircleBlockDist_zero_lat_of_le {N s : ℕ} (hN : 1 ≤ N) (hs : s ≤ N) :
    smallCircleBlockDist 0 (2 * Real.pi / (N : ℝ)) s =
      blockTotalDistEquator (2 * Real.pi / (N : ℝ)) s := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  apply smallCircleBlockDist_zero_lat (by positivity)
  rw [mul_div_assoc', div_le_iff₀ hNpos]
  have hsN : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs
  nlinarith [Real.pi_pos]

private lemma sum_padZero {M : Type*} [AddCommMonoid M] {m₀ n : ℕ} (hm : m₀ ≤ n)
    (f : ℕ → M) (hf0 : f 0 = 0) (len : Fin m₀ → ℕ) :
    ∑ i : Fin n, f (if h : (i : ℕ) < m₀ then len ⟨i, h⟩ else 0) =
      ∑ i : Fin m₀, f (len i) := by
  classical
  have hsub :
      ∑ i : Fin n, f (if h : (i : ℕ) < m₀ then len ⟨i, h⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m₀),
          f (if h : (i : ℕ) < m₀ then len ⟨i, h⟩ else 0) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi, hf0]
  rw [hsub]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j, lt_of_lt_of_le j.is_lt hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.is_lt⟩, Fin.ext rfl⟩)
    (fun i hi ↦ ?_)
  have hi' : (i : ℕ) < m₀ := (Finset.mem_filter.mp hi).2
  simp [hi']

private lemma sphereSetDist_singleton (q x : UnitSphere2) :
    Metric.sphereSetDist {q} x = Metric.sphericalDist x q := by
  obtain ⟨q', hq', hEq⟩ := Metric.exists_mem_sphereSetDist_eq (Finset.singleton_nonempty q) x
  rw [Finset.mem_singleton.mp hq'] at hEq
  exact hEq.symm

private lemma modelI_lower_bound_codebook {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {Q : Finset UnitSphere2} (hQ : Q.Nonempty) (hcard : Q.card ≤ n)
    (hsub : (↑Q : Set UnitSphere2) ⊆ equator) :
    (1 / (N : ℝ)) *
        (((n - N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n) +
          ((N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n + 1)) ≤
      discreteDistortion (equatorSample N) Q := by
  have hNpos : 0 < N := by omega
  have hΔpos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
  rw [equator_def] at hsub
  obtain ⟨m₀, start, len, θ, _, hm₀_card, hlen1, hlen_sum, _, _, _, hdist⟩ :=
    exists_cyclicBlock_partition_discreteDistortion
      (le_refl (0 : ℝ)) Real.pi_div_two_pos hNpos hQ hsub
  rw [equatorSample_eq_smallCircleSample, hdist]
  gcongr
  have hlen_le : ∀ i : Fin m₀, len i ≤ N := fun i ↦ by
    rw [← hlen_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hmid :
      ∑ i : Fin m₀, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (len i) ≤
        ∑ i : Fin m₀, ∑ j : Fin (len i),
          sigma 0 (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← smallCircleBlockDist_zero_lat_of_le hN (hlen_le i)]
    have hle := smallCircle_midpoint_le (le_refl (0 : ℝ)) Real.pi_div_two_pos
      (hlen1 i) (hlen_le i) (2 * Real.pi * (start i : ℝ) / (N : ℝ)) (θ i)
    refine le_trans hle (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    congr 2
    push_cast
    ring
  let b : Fin n → ℕ := fun i ↦ if h : (i : ℕ) < m₀ then len ⟨i, h⟩ else 0
  have hm₀_le : m₀ ≤ n := le_trans hm₀_card hcard
  have hb_sum : ∑ i : Fin n, b i = N := by
    simpa [b] using (sum_padZero hm₀_le (fun x : ℕ ↦ x) rfl len).trans hlen_sum
  have hb_cost :
      ∑ i : Fin n, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (b i) =
        ∑ i : Fin m₀, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (len i) :=
    sum_padZero hm₀_le (blockTotalDistEquator (2 * Real.pi / (N : ℝ)))
      (blockTotalDistEquator_zero _) len
  have hsmooth :=
    smoothing_min_sum hn (blockTotalDistEquator_strictDiscreteConvex hΔpos N) b hb_sum
  rw [hb_cost] at hsmooth
  exact le_trans hsmooth hmid

private lemma equator_prefix_midpoint_codebook {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (len : Fin m → ℕ) (hlen1 : ∀ i, 1 ≤ len i) (hsum : ∑ i, len i = N) :
    let start : Fin m → ℕ := fun i ↦
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r < i), len r
    let Q : Finset UnitSphere2 := Finset.univ.image (fun i : Fin m ↦
      spherePoint 0 (((start i : ℝ) + ((len i : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))))
    start ⟨0, by omega⟩ = 0 ∧
      (∀ (i : Fin m) (hi : (i : ℕ) + 1 < m), start ⟨(i : ℕ) + 1, hi⟩ = start i + len i) ∧
      (∀ i, start i + len i ≤ N) ∧
      Q.Nonempty ∧ Q.card = m ∧ (↑Q : Set UnitSphere2) ⊆ equator ∧
      discreteDistortion (equatorSample N) Q ≤
        (1 / (N : ℝ)) *
          ∑ i : Fin m, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (len i) := by
  classical
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let start : Fin m → ℕ := fun i ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r < i), len r
  let θ : Fin m → ℝ := fun i ↦
    ((start i : ℝ) + ((len i : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))
  let Q : Finset UnitSphere2 := Finset.univ.image (fun i : Fin m ↦ spherePoint 0 (θ i))
  have hstart0 : start ⟨0, by omega⟩ = 0 := by
    simp only [start]
    apply Finset.sum_eq_zero
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
    exact absurd hr (Nat.not_lt_zero _)
  have hstart_succ : ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m),
      start ⟨(i : ℕ) + 1, hi⟩ = start i + len i := fun i hi ↦ by
    have hfilt :
        Finset.univ.filter (fun r : Fin m ↦ r < ⟨(i : ℕ) + 1, hi⟩) =
          insert i (Finset.univ.filter (fun r : Fin m ↦ r < i)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun r : Fin m ↦ r < i) := by simp
    simp only [start, hfilt, Finset.sum_insert hnotmem, add_comm]
  have hstart_add : ∀ i : Fin m, start i + len i ≤ N := fun i ↦ by
    rw [← hsum, ← Finset.sum_singleton len i,
      ← Finset.sum_union (by simp [Finset.disjoint_singleton_right])]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have hstart_le : ∀ {i j : Fin m}, i < j → start i + len i ≤ start j := fun {i j} hij ↦ by
    rw [← Finset.sum_singleton len i,
      ← Finset.sum_union (by simp [Finset.disjoint_singleton_right])]
    refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hr ⊢
    rcases hr with hlt | rfl <;> [exact lt_trans hlt hij; exact hij]
  have hlen_le : ∀ i : Fin m, len i ≤ N := fun i ↦ by have := hstart_add i; omega
  have hdisj : ∀ i j : Fin m, i ≠ j →
      Disjoint (cyclicBlock N (start i) (len i) hNpos)
        (cyclicBlock N (start j) (len j) hNpos) := fun i j hij ↦ by
    rw [Finset.disjoint_left]
    intro r hri hrj
    obtain ⟨ji, hji, hei⟩ := mem_cyclicBlock.mp hri
    obtain ⟨jj, hjj, hej⟩ := mem_cyclicBlock.mp hrj
    rw [Nat.mod_eq_of_lt (by have := hstart_add i; omega)] at hei
    rw [Nat.mod_eq_of_lt (by have := hstart_add j; omega)] at hej
    rcases lt_or_gt_of_ne hij with hlt | hgt <;>
      [have := hstart_le hlt; have := hstart_le hgt] <;> omega
  have hcover :
      Finset.univ.biUnion (fun i : Fin m ↦ cyclicBlock N (start i) (len i) hNpos) =
        Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij, Fintype.card_fin,
      Finset.sum_congr rfl fun i _ ↦ card_cyclicBlock hNpos (hlen_le i), hsum]
  have hθ_range : ∀ i : Fin m, 0 ≤ θ i ∧ θ i < 2 * Real.pi := fun i ↦ by
    have h1 : (1 : ℝ) ≤ (len i : ℝ) := by exact_mod_cast hlen1 i
    have hadd : (start i : ℝ) + (len i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hstart_add i
    have hΔ : 0 < 2 * Real.pi / (N : ℝ) := by positivity
    constructor
    · exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (start i)]) hΔ.le
    · have hlt : (start i : ℝ) + ((len i : ℝ) - 1) / 2 < (N : ℝ) := by linarith
      calc
        θ i < (N : ℝ) * (2 * Real.pi / (N : ℝ)) := mul_lt_mul_of_pos_right hlt hΔ
        _ = 2 * Real.pi := by field_simp [hNposR.ne']
  have hθ_strict : StrictMono θ := fun i j hij ↦ by
    have hi1 : (1 : ℝ) ≤ (len i : ℝ) := by exact_mod_cast hlen1 i
    have hj1 : (1 : ℝ) ≤ (len j : ℝ) := by exact_mod_cast hlen1 j
    have hle : (start i : ℝ) + (len i : ℝ) ≤ (start j : ℝ) := by exact_mod_cast hstart_le hij
    have hΔ : 0 < 2 * Real.pi / (N : ℝ) := by positivity
    exact mul_lt_mul_of_pos_right (by linarith) hΔ
  have hinj : Function.Injective (fun i : Fin m ↦ spherePoint 0 (θ i)) := fun i j hij ↦ by
    obtain ⟨k, hk⟩ := (spherePoint_eq_iff (by simp : Real.cos 0 ≠ 0)).mp hij
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlt1 : (k : ℝ) < 1 := by
      have hi := hθ_range i
      have hj := hθ_range j
      nlinarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by
      have hi := hθ_range i
      have hj := hθ_range j
      nlinarith
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hlt1
      have h2 : -1 < k := by exact_mod_cast hgt1
      omega
    have hθeq : θ i = θ j := by
      rw [hk0, Int.cast_zero, zero_mul] at hk
      linarith
    exact hθ_strict.injective hθeq
  have hQcard : Q.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hmid :=
    discreteDistortion_midpointCodebook_le 0 hNpos hm le_rfl start len hlen_le hdisj hcover
  refine ⟨hstart0, hstart_succ, hstart_add, hmid.1, hQcard, ?_, ?_⟩
  · rw [equator_def]; exact hmid.2.2.1
  · rw [equatorSample_eq_smallCircleSample]
    refine le_trans hmid.2.2.2 (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ smallCircleBlockDist_zero_lat_of_le hN (hlen_le i)

private def balancedLen (N n : ℕ) (i : Fin n) : ℕ :=
  if (i : ℕ) < N % n then N / n + 1 else N / n

private lemma card_filter_lt_mod (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < N % n)).card = N % n := by
  have hmod : N % n < n := Nat.mod_lt N (by omega)
  calc
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < N % n)).card
        = (Finset.univ : Finset (Fin (N % n))).card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j, lt_trans j.is_lt hmod⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.is_lt⟩, Fin.ext rfl⟩)
    _ = N % n := by simp

private lemma balancedLen_props {N n : ℕ} (hn : 1 ≤ n) :
    (∀ i : Fin n, balancedLen N n i = N / n ∨ balancedLen N n i = N / n + 1) ∧
    (Finset.univ.filter (fun i : Fin n ↦ balancedLen N n i = N / n + 1)).card = N % n ∧
    (Finset.univ.filter (fun i : Fin n ↦ balancedLen N n i = N / n)).card = n - N % n ∧
    ∑ i : Fin n, balancedLen N n i = N := by
  have hmod : N % n < n := Nat.mod_lt N (by omega)
  have hbal : ∀ i : Fin n, balancedLen N n i = N / n ∨ balancedLen N n i = N / n + 1 := fun i ↦ by
    simp only [balancedLen]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hfilt1 :
      Finset.univ.filter (fun i : Fin n ↦ balancedLen N n i = N / n + 1) =
        Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < N % n) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, balancedLen]
    split_ifs with h <;> simp [h]
  have hfilt0 :
      Finset.univ.filter (fun i : Fin n ↦ balancedLen N n i = N / n) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < N % n) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, balancedLen]
    split_ifs with h <;> simp [h]
  have hcard1 :
      (Finset.univ.filter (fun i : Fin n ↦ balancedLen N n i = N / n + 1)).card = N % n := by
    rw [hfilt1, card_filter_lt_mod N hn]
  have hcard0 :
      (Finset.univ.filter (fun i : Fin n ↦ balancedLen N n i = N / n)).card = n - N % n := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ (i : ℕ) < N % n) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
      card_filter_lt_mod N hn] at htot
    rw [hfilt0]; omega
  have hsum : ∑ i : Fin n, balancedLen N n i = N := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ (i : ℕ) < N % n) (balancedLen N n)]
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < N % n), balancedLen N n i =
        (N % n) * (N / n + 1) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (by
          simp [balancedLen, (Finset.mem_filter.mp hi).2] : balancedLen N n i = N / n + 1)),
        Finset.sum_const, smul_eq_mul, card_filter_lt_mod N hn]
    have hs0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < N % n), balancedLen N n i =
        (n - N % n) * (N / n) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (by
          simp [balancedLen, (Finset.mem_filter.mp hi).2] : balancedLen N n i = N / n)),
        Finset.sum_const, smul_eq_mul, ← hfilt0, hcard0]
    rw [hs1, hs0, show (N % n) * (N / n + 1) + (n - N % n) * (N / n) =
        (N % n + (n - N % n)) * (N / n) + N % n by ring,
      Nat.add_sub_of_le hmod.le, Nat.div_add_mod]
  exact ⟨hbal, hcard1, hcard0, hsum⟩

/-! ### Section 1: Model I Non-Divisible Exact Error (`prop:nondivisible`, repaired) -/

/-- Exact circle-constrained quantization error for `N` uniformly spaced equatorial points and
codebook size `n` (non-divisible case, using the unnormalized total block distortion
`blockTotalDistEquator`). -/
theorem modelI_nondivisible_exact {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    constrainedQuantError equator (equatorSample N) n =
      (1 / (N : ℝ)) *
        (((n - N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n) +
          ((N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n + 1)) := by
  have hlo :
      (1 / (N : ℝ)) *
          (((n - N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n) +
            ((N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n + 1)) ≤
        constrainedQuantError equator (equatorSample N) n :=
    le_constrainedQuantError equator_nonempty hn fun Q hQ hcard hsub ↦
      modelI_lower_bound_codebook hN hn hQ hcard hsub
  have hhi :
      constrainedQuantError equator (equatorSample N) n ≤
        (1 / (N : ℝ)) *
          (((n - N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n) +
            ((N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n + 1)) := by
    by_cases hnN : n ≤ N
    · obtain ⟨hbal, _, _, hsum⟩ := balancedLen_props (N := N) hn
      have hlen1 : ∀ i : Fin n, 1 ≤ balancedLen N n i := fun i ↦ by
        have hq : 1 ≤ N / n := Nat.div_pos hnN (by omega)
        rcases hbal i with h | h <;> omega
      obtain ⟨_, _, _, hQne, hQcard, hQsub, hQdist⟩ :=
        equator_prefix_midpoint_codebook hN hn (balancedLen N n) hlen1 hsum
      have hΔpos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
      have hcost :
          ∑ i : Fin n, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (balancedLen N n i) =
            ((n - N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n) +
              ((N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n + 1) :=
        (smoothing_eq_iff hn (blockTotalDistEquator_strictDiscreteConvex hΔpos N) hsum).mpr hbal
      rw [hcost] at hQdist
      exact le_trans (constrainedQuantError_le hQne hQcard.le hQsub) hQdist
    · push Not at hnN
      have hdiv0 : N / n = 0 := Nat.div_eq_of_lt hnN
      have hmodN : N % n = N := Nat.mod_eq_of_lt hnN
      obtain ⟨_, _, _, hQne, hQcard, hQsub, hQdist⟩ :=
        equator_prefix_midpoint_codebook hN hN (fun _ : Fin N ↦ 1) (fun _ ↦ le_rfl) (by simp)
      simp only [blockTotalDistEquator_one, Finset.sum_const_zero, mul_zero] at hQdist
      simp only [hdiv0, hmodN, zero_add, blockTotalDistEquator_zero, blockTotalDistEquator_one,
        mul_zero, add_zero]
      exact le_trans (constrainedQuantError_le hQne (by omega) hQsub) hQdist
  exact le_antisymm hhi hlo

/-- Existence of an optimal balanced midpoint codebook of exact cardinality `n` when `1 ≤ n ≤ N`:
`Fin N` is partitioned into `n` contiguous blocks (`N % n` of size `N / n + 1` and `n - N % n` of
size `N / n`), each represented by its angular midpoint on the equator. -/
theorem modelI_nondivisible_exists_balanced_optimal {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (hnN : n ≤ N) :
    ∃ (start len : Fin n → ℕ) (Q : Finset UnitSphere2),
      start ⟨0, by omega⟩ = 0 ∧
      (∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), start ⟨(i : ℕ) + 1, hi⟩ = start i + len i) ∧
      (∀ i, start i + len i ≤ N) ∧
      Q = Finset.univ.image (fun i : Fin n ↦
        spherePoint 0 (((start i : ℝ) + ((len i : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)))) ∧
      Q.Nonempty ∧ Q.card = n ∧ (↑Q : Set UnitSphere2) ⊆ equator ∧
      (∑ i, len i = N) ∧
      (∀ i, len i = N / n ∨ len i = N / n + 1) ∧
      (Finset.univ.filter (fun i : Fin n ↦ len i = N / n + 1)).card = N % n ∧
      (Finset.univ.filter (fun i : Fin n ↦ len i = N / n)).card = n - N % n ∧
      discreteDistortion (equatorSample N) Q =
        constrainedQuantError equator (equatorSample N) n := by
  obtain ⟨hbal, hcard1, hcard0, hsum⟩ := balancedLen_props (N := N) hn
  have hlen1 : ∀ i : Fin n, 1 ≤ balancedLen N n i := fun i ↦ by
    have hq : 1 ≤ N / n := Nat.div_pos hnN (by omega)
    rcases hbal i with h | h <;> omega
  obtain ⟨hstart0, hstart_succ, hstart_add, hQne, hQcard, hQsub, hQdist⟩ :=
    equator_prefix_midpoint_codebook hN hn (balancedLen N n) hlen1 hsum
  have hΔpos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
  have hcost :
      ∑ i : Fin n, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (balancedLen N n i) =
        ((n - N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n) +
          ((N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n + 1) :=
    (smoothing_eq_iff hn (blockTotalDistEquator_strictDiscreteConvex hΔpos N) hsum).mpr hbal
  rw [hcost, ← modelI_nondivisible_exact hN hn] at hQdist
  have hQeq : discreteDistortion (equatorSample N) _ =
      constrainedQuantError equator (equatorSample N) n :=
    le_antisymm hQdist (constrainedQuantError_le hQne hQcard.le hQsub)
  exact ⟨_, balancedLen N n, _, hstart0, hstart_succ, hstart_add, rfl, hQne, hQcard, hQsub,
    hsum, hbal, hcard1, hcard0, hQeq⟩

/-- Existence of an admissible equatorial codebook attaining `constrainedQuantError equator
(equatorSample N) n` for all `1 ≤ N` and `1 ≤ n`. -/
theorem modelI_nondivisible_exists_optimal {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    ∃ Q : Finset UnitSphere2,
      Q.Nonempty ∧ Q.card ≤ n ∧ (↑Q : Set UnitSphere2) ⊆ equator ∧
      discreteDistortion (equatorSample N) Q =
        constrainedQuantError equator (equatorSample N) n := by
  by_cases hnN : n ≤ N
  · obtain ⟨_, _, Q, _, _, _, _, hQne, hQcard, hQsub, _, _, _, _, hQeq⟩ :=
      modelI_nondivisible_exists_balanced_optimal hN hn hnN
    exact ⟨Q, hQne, hQcard.le, hQsub, hQeq⟩
  · push Not at hnN
    obtain ⟨_, _, _, hQne, hQcard, hQsub, hQdist⟩ :=
      equator_prefix_midpoint_codebook hN hN (fun _ : Fin N ↦ 1) (fun _ ↦ le_rfl) (by simp)
    simp only [blockTotalDistEquator_one, Finset.sum_const_zero, mul_zero] at hQdist
    have hdiv0 : N / n = 0 := Nat.div_eq_of_lt hnN
    have hmodN : N % n = N := Nat.mod_eq_of_lt hnN
    have herr0 : constrainedQuantError equator (equatorSample N) n = 0 := by
      rw [modelI_nondivisible_exact hN hn, hdiv0, hmodN]
      simp
    refine ⟨_, hQne, by omega, hQsub, ?_⟩
    rw [herr0]
    exact le_antisymm hQdist (discreteDistortion_nonneg _ _)

/-- Whenever `1 ≤ n ≤ N`, every optimal equatorial codebook of cardinality at most `n` must use
all `n` codepoints (`Q.card = n`). -/
theorem modelI_nondivisible_optimal_card_eq {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hnN : n ≤ N)
    {Q : Finset UnitSphere2} (hQ : Q.Nonempty) (hcard : Q.card ≤ n)
    (hsub : (↑Q : Set UnitSphere2) ⊆ equator)
    (hopt : discreteDistortion (equatorSample N) Q =
      constrainedQuantError equator (equatorSample N) n) :
    Q.card = n := by
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hΔpos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
  rw [equator_def] at hsub
  obtain ⟨m₀, start, len, θ, _, hm₀_card, hlen1, hlen_sum, _, _, _, hdist⟩ :=
    exists_cyclicBlock_partition_discreteDistortion
      (le_refl (0 : ℝ)) Real.pi_div_two_pos hNpos hQ hsub
  rw [modelI_nondivisible_exact hN hn, equatorSample_eq_smallCircleSample, hdist] at hopt
  have hsum_eq :
      ∑ i : Fin m₀, ∑ j : Fin (len i),
        sigma 0 (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 =
        ((n - N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n) +
          ((N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n + 1) :=
    mul_left_cancel₀ (one_div_ne_zero hNposR.ne') hopt
  have hlen_le : ∀ i : Fin m₀, len i ≤ N := fun i ↦ by
    rw [← hlen_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hmid :
      ∑ i : Fin m₀, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (len i) ≤
        ∑ i : Fin m₀, ∑ j : Fin (len i),
          sigma 0 (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← smallCircleBlockDist_zero_lat_of_le hN (hlen_le i)]
    have hle := smallCircle_midpoint_le (le_refl (0 : ℝ)) Real.pi_div_two_pos
      (hlen1 i) (hlen_le i) (2 * Real.pi * (start i : ℝ) / (N : ℝ)) (θ i)
    refine le_trans hle (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    congr 2
    push_cast
    ring
  let b : Fin n → ℕ := fun i ↦ if h : (i : ℕ) < m₀ then len ⟨i, h⟩ else 0
  have hm₀_le : m₀ ≤ n := le_trans hm₀_card hcard
  have hb_sum : ∑ i : Fin n, b i = N := by
    simpa [b] using (sum_padZero hm₀_le (fun x : ℕ ↦ x) rfl len).trans hlen_sum
  have hb_cost :
      ∑ i : Fin n, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (b i) =
        ∑ i : Fin m₀, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (len i) :=
    sum_padZero hm₀_le (blockTotalDistEquator (2 * Real.pi / (N : ℝ)))
      (blockTotalDistEquator_zero _) len
  have hsmooth :=
    smoothing_min_sum hn (blockTotalDistEquator_strictDiscreteConvex hΔpos N) b hb_sum
  have hbeq :
      ∑ i : Fin n, blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (b i) =
        ((n - N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n) +
          ((N % n : ℕ) : ℝ) * blockTotalDistEquator (2 * Real.pi / (N : ℝ)) (N / n + 1) :=
    le_antisymm (hb_cost ▸ hsum_eq ▸ hmid) hsmooth
  have hbal :=
    (smoothing_eq_iff hn (blockTotalDistEquator_strictDiscreteConvex hΔpos N) hb_sum).mp hbeq
  by_contra hne
  have hm₀_lt : m₀ < n := by omega
  have hb0 : b ⟨m₀, hm₀_lt⟩ = 0 := by simp [b]
  have hq : 1 ≤ N / n := Nat.div_pos hnN (by omega)
  rcases hbal ⟨m₀, hm₀_lt⟩ with h | h <;> omega

/-! ### Section 2: Model I Divisible Case (`thm:divisible`, repaired) -/

/-- Evenly spaced `n`-point codebook on the equator with base longitude `θ₀`. -/
def equatorRegularCodebook (n : ℕ) (θ₀ : ℝ) : Finset UnitSphere2 :=
  Finset.univ.image (fun i : Fin n ↦ spherePoint 0 (θ₀ + 2 * Real.pi * (i : ℝ) / (n : ℝ)))

/-- Definitional equation for `equatorRegularCodebook`. -/
lemma equatorRegularCodebook_def (n : ℕ) (θ₀ : ℝ) :
    equatorRegularCodebook n θ₀ =
      Finset.univ.image (fun i : Fin n ↦ spherePoint 0 (θ₀ + 2 * Real.pi * (i : ℝ) / (n : ℝ))) := by
  rfl

/-- Membership characterization for `equatorRegularCodebook`. -/
@[simp]
theorem mem_equatorRegularCodebook {n : ℕ} {θ₀ : ℝ} {p : UnitSphere2} :
    p ∈ equatorRegularCodebook n θ₀ ↔
      ∃ i : Fin n, spherePoint 0 (θ₀ + 2 * Real.pi * (i : ℝ) / (n : ℝ)) = p := by
  rw [equatorRegularCodebook_def, Finset.mem_image]
  simp

/-- `equatorRegularCodebook n θ₀` is nonempty whenever `1 ≤ n`. -/
theorem equatorRegularCodebook_nonempty {n : ℕ} (hn : 1 ≤ n) (θ₀ : ℝ) :
    (equatorRegularCodebook n θ₀).Nonempty :=
  ⟨spherePoint 0 (θ₀ + 2 * Real.pi * ((⟨0, by omega⟩ : Fin n) : ℝ) / (n : ℝ)),
    mem_equatorRegularCodebook.mpr ⟨⟨0, by omega⟩, rfl⟩⟩

/-- Every point of `equatorRegularCodebook n θ₀` lies on the equator. -/
theorem equatorRegularCodebook_subset_equator (n : ℕ) (θ₀ : ℝ) :
    (↑(equatorRegularCodebook n θ₀) : Set UnitSphere2) ⊆ equator := by
  intro p hp
  obtain ⟨i, rfl⟩ := mem_equatorRegularCodebook.mp (Finset.mem_coe.mp hp)
  rw [equator_def]
  exact spherePoint_mem_smallCircle 0 _

/-- The `n` codepoints of `equatorRegularCodebook n θ₀` are pairwise distinct. -/
@[simp]
theorem equatorRegularCodebook_card (n : ℕ) (θ₀ : ℝ) :
    (equatorRegularCodebook n θ₀).card = n := by
  rw [equatorRegularCodebook_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
      intro h0; subst h0; exact Fin.elim0 i))
    obtain ⟨k, hk⟩ := (spherePoint_eq_iff (by simp : Real.cos 0 ≠ 0)).mp hij
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hdiff : ((i : ℝ) - (j : ℝ)) / (n : ℝ) = (k : ℝ) := by
      have hmul : (((i : ℝ) - (j : ℝ)) / (n : ℝ)) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
        calc
          (((i : ℝ) - (j : ℝ)) / (n : ℝ)) * (2 * Real.pi)
              = (θ₀ + 2 * Real.pi * (i : ℝ) / (n : ℝ)) -
                  (θ₀ + 2 * Real.pi * (j : ℝ) / (n : ℝ)) := by ring
          _ = (k : ℝ) * (2 * Real.pi) := hk
      exact mul_right_cancel₀ h2pi.ne' hmul
    have hi_lt : (i : ℝ) < (n : ℝ) := by exact_mod_cast i.is_lt
    have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast j.is_lt
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hlt1 : (k : ℝ) < 1 := by
      rw [← hdiff, div_lt_one hn_pos]; linarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by
      rw [← hdiff, lt_div_iff₀ hn_pos]; linarith
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hlt1
      have h2 : -1 < k := by exact_mod_cast hgt1
      omega
    rw [hk0, Int.cast_zero, div_eq_zero_iff] at hdiff
    have heq : (i : ℝ) = (j : ℝ) := by
      rcases hdiff with h | h
      · linarith
      · exact absurd h hn_pos.ne'
    exact Fin.ext (by exact_mod_cast heq)

/-- Exact circle-constrained quantization error in the divisible case `n ∣ N`:
`constrainedQuantError equator (equatorSample N) n = (π² / (3 N²)) ((N / n)² - 1)`. -/
theorem modelI_divisible_exact {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N) :
    constrainedQuantError equator (equatorSample N) n =
      (Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) * (((N : ℝ) / (n : ℝ)) ^ 2 - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [modelI_nondivisible_exact hN hn, Nat.mod_eq_zero_of_dvd hdvd, Nat.sub_zero, Nat.cast_zero,
    zero_mul, add_zero, blockTotalDistEquator_def, Nat.cast_div hdvd hn0]
  field_simp [hN0, hn0]
  ring

/-- Equivalent inverse-square form of `modelI_divisible_exact`, exhibiting the `n⁻²` decay rate. -/
theorem modelI_divisible_exact_inv_sq {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N) :
    constrainedQuantError equator (equatorSample N) n =
      (Real.pi ^ 2 / 3) * (1 / (n : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [modelI_divisible_exact hN hn hdvd]
  field_simp [hN0, hn0]

private lemma mod_add_eq_imp_eq {N s₀ x y : ℕ} (hx : x < N) (hy : y < N)
    (h : (s₀ + x) % N = (s₀ + y) % N) : x = y := by
  have hx' := Nat.div_add_mod (s₀ + x) N
  have hy' := Nat.div_add_mod (s₀ + y) N
  have hq : (s₀ + x) / N = (s₀ + y) / N := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : N * ((s₀ + x) / N + 1) ≤ N * ((s₀ + y) / N) := Nat.mul_le_mul_left N hlt
      have : N * ((s₀ + x) / N + 1) = N * ((s₀ + x) / N) + N := by ring
      omega
    · have : N * ((s₀ + y) / N + 1) ≤ N * ((s₀ + x) / N) := Nat.mul_le_mul_left N hgt
      have : N * ((s₀ + y) / N + 1) = N * ((s₀ + y) / N) + N := by ring
      omega
  rw [hq] at hx'
  omega

/-- Every midpoint-aligned evenly spaced equatorial codebook `equatorRegularCodebook n θ₀` with
`θ₀ = (s + (N / n - 1) / 2) (2π / N)` (`s : ℤ`) has cardinality `n`, lies on the equator, and
attains the exact divisible-case quantization error. -/
theorem modelI_divisible_optimal_codebook {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N)
    (s : ℤ) :
    let θ₀ : ℝ := ((s : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))
    let Q := equatorRegularCodebook n θ₀
    Q.Nonempty ∧ Q.card = n ∧ (↑Q : Set UnitSphere2) ⊆ equator ∧
      discreteDistortion (equatorSample N) Q =
        constrainedQuantError equator (equatorSample N) n := by
  intro θ₀ Q
  have hNpos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set m : ℕ := N / n
  have hnm : n * m = N := Nat.mul_div_cancel' hdvd
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, mul_zero] at hnm
    omega
  have hm_le : m ≤ N := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ n * m := Nat.mul_le_mul_right m hn
      _ = N := hnm
  set s₀ : ℕ := Int.toNat (s % (N : ℤ))
  have hs₀_eq : (s₀ : ℤ) = s % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg s (Int.natCast_ne_zero.mpr (by omega)))
  set q : ℤ := s / (N : ℤ)
  have hs_split : (s : ℝ) = (s₀ : ℝ) + (q : ℝ) * (N : ℝ) := by
    have hdiv : (N : ℤ) * q + (s₀ : ℤ) = s := by
      rw [hs₀_eq]; exact Int.mul_ediv_add_emod s (N : ℤ)
    have hdivR : ((N : ℤ) * q + (s₀ : ℤ) : ℤ) = s := hdiv
    have := congr_arg (Int.cast (R := ℝ)) hdivR
    push_cast at this
    linarith
  let start : Fin n → ℕ := fun i ↦ s₀ + (i : ℕ) * m
  have hdisj : ∀ i j : Fin n, i ≠ j →
      Disjoint (cyclicBlock N (start i) m hNpos) (cyclicBlock N (start j) m hNpos) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro r hri hrj
    obtain ⟨a, ha, hei⟩ := mem_cyclicBlock.mp hri
    obtain ⟨b, hb, hej⟩ := mem_cyclicBlock.mp hrj
    have hax : (i : ℕ) * m + a < N := by
      have h1 : ((i : ℕ) + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.is_lt
      have h2 : ((i : ℕ) + 1) * m = (i : ℕ) * m + m := by ring
      omega
    have hby : (j : ℕ) * m + b < N := by
      have h1 : ((j : ℕ) + 1) * m ≤ n * m := Nat.mul_le_mul_right m j.is_lt
      have h2 : ((j : ℕ) + 1) * m = (j : ℕ) * m + m := by ring
      omega
    have heq_mod : (s₀ + ((i : ℕ) * m + a)) % N = (s₀ + ((j : ℕ) * m + b)) % N := by
      simpa [start, Nat.add_assoc] using hei.trans hej.symm
    have hlin : (i : ℕ) * m + a = (j : ℕ) * m + b := mod_add_eq_imp_eq hax hby heq_mod
    have hij_val : (i : ℕ) = (j : ℕ) := by
      have h1 : (m * (i : ℕ) + a) / m = (i : ℕ) := by
        rw [Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt ha, add_zero]
      have h2 : (m * (j : ℕ) + b) / m = (j : ℕ) := by
        rw [Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hb, add_zero]
      rw [mul_comm m (i : ℕ), hlin, mul_comm (j : ℕ) m] at h1
      exact h1.symm.trans h2
    exact hij (Fin.ext hij_val)
  have hcover :
      Finset.univ.biUnion (fun i : Fin n ↦ cyclicBlock N (start i) m hNpos) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij, Fintype.card_fin,
      Finset.sum_congr rfl fun i _ ↦ card_cyclicBlock hNpos hm_le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hnm]
  have hmid :=
    discreteDistortion_midpointCodebook_le 0 hNpos hn le_rfl start (fun _ ↦ m)
      (fun _ ↦ hm_le) hdisj hcover
  have hQ_eq :
      Finset.univ.image (fun i : Fin n ↦
        spherePoint 0 (((start i : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)))) = Q := by
    rw [show Q = equatorRegularCodebook n θ₀ from rfl, equatorRegularCodebook_def]
    refine Finset.image_congr fun i _ ↦ ?_
    have hnmR : (n : ℝ) * (m : ℝ) = (N : ℝ) := by exact_mod_cast hnm
    have hang :
        θ₀ + 2 * Real.pi * (i : ℝ) / (n : ℝ) =
          ((start i : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) +
            (q : ℝ) * (2 * Real.pi) := by
      simp only [θ₀, start, Nat.cast_add, Nat.cast_mul, m]
      rw [hs_split]
      have hterm : (i : ℝ) * (m : ℝ) * (2 * Real.pi / (N : ℝ)) =
          2 * Real.pi * (i : ℝ) / (n : ℝ) := by
        field_simp [hN0, hn0]
        nlinarith [hnmR]
      have hqterm : (q : ℝ) * (N : ℝ) * (2 * Real.pi / (N : ℝ)) = (q : ℝ) * (2 * Real.pi) := by
        field_simp [hN0]
      linarith [show ((s₀ : ℝ) + (q : ℝ) * (N : ℝ) + ((m : ℝ) - 1) / 2) *
            (2 * Real.pi / (N : ℝ)) =
          ((s₀ : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) +
            (q : ℝ) * (N : ℝ) * (2 * Real.pi / (N : ℝ)) by ring,
        show ((s₀ : ℝ) + (i : ℝ) * (m : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) =
          ((s₀ : ℝ) + ((m : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) +
            (i : ℝ) * (m : ℝ) * (2 * Real.pi / (N : ℝ)) by ring]
    rw [hang, spherePoint_add_int_mul_two_pi]
  have hQne : Q.Nonempty := equatorRegularCodebook_nonempty hn θ₀
  have hQcard : Q.card = n := equatorRegularCodebook_card n θ₀
  have hQsub : (↑Q : Set UnitSphere2) ⊆ equator := equatorRegularCodebook_subset_equator n θ₀
  refine ⟨hQne, hQcard, hQsub, ?_⟩
  have hupper :
      discreteDistortion (equatorSample N) Q ≤
        constrainedQuantError equator (equatorSample N) n := by
    have hle := hmid.2.2.2
    rw [hQ_eq, ← equatorSample_eq_smallCircleSample] at hle
    refine le_trans hle (le_of_eq ?_)
    rw [modelI_nondivisible_exact hN hn, Nat.mod_eq_zero_of_dvd hdvd, Nat.sub_zero,
      Nat.cast_zero, zero_mul, add_zero]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      smallCircleBlockDist_zero_lat_of_le hN hm_le]
  exact le_antisymm hupper (constrainedQuantError_le hQne hQcard.le hQsub)

/-! ### Section 3: Extreme Cases (`n ≥ N` and `n = 1`) -/

/-- When `n ≥ N` (`1 ≤ N`), the equatorial quantization error vanishes identically. -/
theorem modelI_eq_zero_of_le {N n : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) :
    constrainedQuantError equator (equatorSample N) n = 0 := by
  rw [modelI_nondivisible_exact hN (by omega : 1 ≤ n)]
  rcases eq_or_lt_of_le hNn with rfl | hlt
  · simp [Nat.div_self (by omega : 0 < N)]
  · simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

/-- Taking all `N` sample points as the codebook achieves zero discrete distortion. -/
theorem modelI_sample_codebook_distortion_zero (N : ℕ) :
    discreteDistortion (equatorSample N) (Finset.univ.image (equatorSample N)) = 0 := by
  rw [discreteDistortion_def]
  have hzero : ∀ k : Fin N,
      Metric.sphereSetDist (Finset.univ.image (equatorSample N)) (equatorSample N k) = 0 := by
    intro k
    have hmem : equatorSample N k ∈ Finset.univ.image (equatorSample N) :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    have hle := Metric.sphereSetDist_le hmem (equatorSample N k)
    have hnn := Metric.sphereSetDist_nonneg (Finset.univ.image (equatorSample N))
      (equatorSample N k)
    have hself : Metric.sphericalDist (equatorSample N k) (equatorSample N k) = 0 := by
      rw [equatorSample_def, sphericalDist_spherePoint_same_lat, sub_self, sigma_zero_right]
    rw [hself] at hle
    exact le_antisymm hle hnn
  simp [hzero]

/-- Exact single-codepoint equatorial quantization error:
`constrainedQuantError equator (equatorSample N) 1 = (π² / 3) (1 - 1 / N²)`. -/
theorem modelI_one_exact {N : ℕ} (hN : 1 ≤ N) :
    constrainedQuantError equator (equatorSample N) 1 =
      (Real.pi ^ 2 / 3) * (1 - 1 / (N : ℝ) ^ 2) := by
  simpa using modelI_divisible_exact_inv_sq hN le_rfl (one_dvd N)

/-- Exact characterization of optimal single equatorial codepoints (`n = 1`): a point
`spherePoint 0 θ` attains `constrainedQuantError equator (equatorSample N) 1` iff `θ` is one of
the `N` full-arc midpoints `((N - 1) / 2 + k) (2π / N)` (`k : ℤ`), i.e., a sample point when `N`
is odd and an adjacent-sample midpoint when `N` is even. -/
theorem modelI_one_optimal_iff {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    discreteDistortion (equatorSample N) {spherePoint 0 θ} =
        constrainedQuantError equator (equatorSample N) 1 ↔
      ∃ k : ℤ, θ = (((N : ℝ) - 1) / 2 + (k : ℝ)) * (2 * Real.pi / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist :
      discreteDistortion (equatorSample N) {spherePoint 0 θ} =
        (1 / (N : ℝ)) *
          ∑ j : Fin N, sigma 0 (0 + (j : ℝ) * (2 * Real.pi / (N : ℝ)) - θ) ^ 2 := by
    rw [discreteDistortion_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sphereSetDist_singleton, equatorSample_def, sphericalDist_spherePoint_same_lat]
    congr 2
    ring
  have herr :
      constrainedQuantError equator (equatorSample N) 1 =
        (1 / (N : ℝ)) * smallCircleBlockDist 0 (2 * Real.pi / (N : ℝ)) N := by
    rw [modelI_nondivisible_exact hN le_rfl]
    simp only [Nat.mod_one, Nat.sub_zero, Nat.cast_one, one_mul, Nat.div_one, Nat.cast_zero,
      zero_mul, add_zero, smallCircleBlockDist_zero_lat_of_le hN le_rfl]
  rw [hdist, herr, mul_right_inj' (one_div_ne_zero hNpos.ne'),
    smallCircle_midpoint_eq_iff_full (le_refl (0 : ℝ)) Real.pi_div_two_pos hN 0 θ]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

/-- For every `N ≥ 1`, the equatorial point `spherePoint 0 π` is strictly suboptimal for `n = 1`. -/
theorem modelI_one_pi_strict_suboptimal {N : ℕ} (hN : 1 ≤ N) :
    constrainedQuantError equator (equatorSample N) 1 <
      discreteDistortion (equatorSample N) {spherePoint 0 Real.pi} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle :
      constrainedQuantError equator (equatorSample N) 1 ≤
        discreteDistortion (equatorSample N) {spherePoint 0 Real.pi} :=
    constrainedQuantError_le (Finset.singleton_nonempty _) le_rfl (by
      intro p hp
      rw [Finset.mem_coe.mp hp |> Finset.mem_singleton.mp, equator_def]
      exact spherePoint_mem_smallCircle 0 Real.pi)
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨k, hk⟩ := (modelI_one_optimal_iff hN Real.pi).mp heq.symm
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlin : (N : ℝ) = (N : ℝ) - 1 + 2 * (k : ℝ) := by
    have h1 := congr_arg (fun x : ℝ ↦ (N : ℝ) * x) hk
    field_simp [hNpos.ne', hpi] at h1
    linarith
  have h2k : (2 * k : ℤ) = 1 := by
    have hreal : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  omega

/-! ### Section 4: Worked Examples -/

/-- Exact equatorial quantization error for `N = 12` and `n = 5`:
`constrainedQuantError equator (equatorSample 12) 5 = 11 π² / 864`. -/
theorem modelI_example_12_5 :
    constrainedQuantError equator (equatorSample 12) 5 = 11 * Real.pi ^ 2 / 864 := by
  rw [modelI_nondivisible_exact (by decide) (by decide)]
  norm_num [blockTotalDistEquator_def]
  ring

/-- Concrete smoothing chain for `N = 15` and `n = 4`:
`(1, 4, 4, 6) → (2, 4, 4, 5) → (3, 4, 4, 4)` strictly decreases total block distortion at each
step for both `blockTotalDistEquator` and `paperBlockDist` whenever `Δ > 0`. -/
theorem appendixB_smoothing_example_15_4 {Δ : ℝ} (hΔ : 0 < Δ) :
    (blockTotalDistEquator Δ 3 + blockTotalDistEquator Δ 4 +
        blockTotalDistEquator Δ 4 + blockTotalDistEquator Δ 4 <
      blockTotalDistEquator Δ 2 + blockTotalDistEquator Δ 4 +
        blockTotalDistEquator Δ 4 + blockTotalDistEquator Δ 5 ∧
    blockTotalDistEquator Δ 2 + blockTotalDistEquator Δ 4 +
        blockTotalDistEquator Δ 4 + blockTotalDistEquator Δ 5 <
      blockTotalDistEquator Δ 1 + blockTotalDistEquator Δ 4 +
        blockTotalDistEquator Δ 4 + blockTotalDistEquator Δ 6) ∧
    (paperBlockDist Δ 3 + paperBlockDist Δ 4 +
        paperBlockDist Δ 4 + paperBlockDist Δ 4 <
      paperBlockDist Δ 2 + paperBlockDist Δ 4 +
        paperBlockDist Δ 4 + paperBlockDist Δ 5 ∧
    paperBlockDist Δ 2 + paperBlockDist Δ 4 +
        paperBlockDist Δ 4 + paperBlockDist Δ 5 <
      paperBlockDist Δ 1 + paperBlockDist Δ 4 +
        paperBlockDist Δ 4 + paperBlockDist Δ 6) := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  simp only [blockTotalDistEquator_def, paperBlockDist_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Exact equatorial quantization error for `N = 15` and `n = 4`:
`constrainedQuantError equator (equatorSample 15) 4 = 68 π² / 3375`. -/
theorem modelI_example_15_4 :
    constrainedQuantError equator (equatorSample 15) 4 = 68 * Real.pi ^ 2 / 3375 := by
  rw [modelI_nondivisible_exact (by decide) (by decide)]
  norm_num [blockTotalDistEquator_def]
  ring

end

end

end Papers.arxiv_2605_00006
