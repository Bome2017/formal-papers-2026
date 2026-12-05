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
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Block Distortion Engine, Discrete Smoothing, and Circular Voronoi Contiguity

This file formalizes the quadratic block-midpoint analysis (Section 3, Lemma `lem:block`), the
general discrete smoothing principle (Appendix B), circular geodesic angular distance, Voronoi
contiguity on latitude circles, upper-bound midpoint codebooks, the discrete second-difference
identity, and entrywise lattice dominance for `arXiv:2605.00006`.

All results are proved under standard Lean axioms without unfolding imported definitions from
`Papers.arxiv_2605_00006.Defs`.
-/

namespace Papers.arxiv_2605_00006

open scoped RealInnerProductSpace

noncomputable section

public section

/-! ### Section 1: Quadratic Block Distortion (Lemma `lem:block` parts (a)--(c)) -/

private lemma sum_fin_cast (m : ℕ) : ∑ j : Fin m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp [ih]; ring

private lemma sum_fin_cast_sq (m : ℕ) :
    ∑ j : Fin m, (j : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp [ih]; ring

/-- Total squared angular distortion of a block of `m` consecutive equally spaced longitudes
decomposes into the minimal block distortion `blockTotalDistEquator Δ m` plus `m` times the
squared offset of `θ` from the block midpoint. -/
theorem sum_block_sq_eq_blockTotalDistEquator_add (θ₀ Δ : ℝ) (m : ℕ) (θ : ℝ) :
    ∑ j : Fin m, (θ₀ + (j : ℝ) * Δ - θ) ^ 2 =
      blockTotalDistEquator Δ m + (m : ℝ) * (θ - (θ₀ + ((m : ℝ) - 1) * Δ / 2)) ^ 2 := by
  have hexp : ∀ j : Fin m, (θ₀ + (j : ℝ) * Δ - θ) ^ 2 =
      (θ₀ - θ) ^ 2 + 2 * (θ₀ - θ) * Δ * (j : ℝ) + Δ ^ 2 * (j : ℝ) ^ 2 := fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_fin_cast, sum_fin_cast_sq, blockTotalDistEquator_def]
  ring

/-- Centered quadratic normal form for the average squared deviation `blockAvgSq`. -/
theorem blockAvgSq_eq_min_add_sq (θ₀ Δ : ℝ) {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    blockAvgSq θ₀ Δ m θ =
      (Δ ^ 2 / 12) * ((m : ℝ) ^ 2 - 1) + (θ - (θ₀ + ((m : ℝ) - 1) * Δ / 2)) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [blockAvgSq_def, sum_block_sq_eq_blockTotalDistEquator_add, blockTotalDistEquator_def]
  field_simp [hm0]

/-- `blockAvgSq θ₀ Δ m` is strictly convex on `ℝ` for every `m ≥ 1`. -/
theorem strictConvexOn_blockAvgSq (θ₀ Δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    StrictConvexOn ℝ Set.univ (blockAvgSq θ₀ Δ m) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, blockAvgSq_eq_min_add_sq θ₀ Δ hm]
  set μ : ℝ := θ₀ + ((m : ℝ) - 1) * Δ / 2
  have hdiff : a * ((Δ ^ 2 / 12) * ((m : ℝ) ^ 2 - 1) + (x - μ) ^ 2) +
      b * ((Δ ^ 2 / 12) * ((m : ℝ) ^ 2 - 1) + (y - μ) ^ 2) -
      ((Δ ^ 2 / 12) * ((m : ℝ) ^ 2 - 1) + (a * x + b * y - μ) ^ 2) = a * b * (x - y) ^ 2 := by
    rw [show a = 1 - b by linarith]; ring
  have : 0 < a * b * (x - y) ^ 2 := by have := sub_ne_zero.mpr hxy; positivity
  linarith

/-- Minimal value of `blockAvgSq` at the block midpoint. -/
theorem blockAvgSq_midpoint_eq (θ₀ Δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    blockAvgSq θ₀ Δ m (θ₀ + ((m : ℝ) - 1) * Δ / 2) = (Δ ^ 2 / 12) * ((m : ℝ) ^ 2 - 1) := by
  rw [blockAvgSq_eq_min_add_sq θ₀ Δ hm]; ring

/-- The block midpoint minimizes `blockAvgSq θ₀ Δ m`. -/
theorem blockAvgSq_min_le (θ₀ Δ : ℝ) {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    blockAvgSq θ₀ Δ m (θ₀ + ((m : ℝ) - 1) * Δ / 2) ≤ blockAvgSq θ₀ Δ m θ := by
  rw [blockAvgSq_midpoint_eq θ₀ Δ hm, blockAvgSq_eq_min_add_sq θ₀ Δ hm]
  linarith [sq_nonneg (θ - (θ₀ + ((m : ℝ) - 1) * Δ / 2))]

/-- Uniqueness of the minimizer of `blockAvgSq θ₀ Δ m`. -/
theorem blockAvgSq_unique_min (θ₀ Δ : ℝ) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} :
    blockAvgSq θ₀ Δ m θ = blockAvgSq θ₀ Δ m (θ₀ + ((m : ℝ) - 1) * Δ / 2) ↔
      θ = θ₀ + ((m : ℝ) - 1) * Δ / 2 := by
  rw [blockAvgSq_eq_min_add_sq θ₀ Δ hm, blockAvgSq_midpoint_eq θ₀ Δ hm]
  exact ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h ↦ by rw [h]; ring⟩

/-! ### Section 2: General Discrete Smoothing Principle (Appendix B) -/

/-- Strict discrete convexity on `{0, ..., N}`: positive second difference at every interior
integer `1 ≤ s < N`. -/
def IsStrictlyDiscreteConvexOn (S : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ s, 1 ≤ s → s < N → 2 * S s < S (s + 1) + S (s - 1)

lemma isStrictlyDiscreteConvexOn_def (S : ℕ → ℝ) (N : ℕ) :
    IsStrictlyDiscreteConvexOn S N =
      ∀ s, 1 ≤ s → s < N → 2 * S s < S (s + 1) + S (s - 1) := by rfl

@[simp] theorem isStrictlyDiscreteConvexOn_iff (S : ℕ → ℝ) (N : ℕ) :
    IsStrictlyDiscreteConvexOn S N ↔
      ∀ s, 1 ≤ s → s < N → 2 * S s < S (s + 1) + S (s - 1) := by rfl

/-- Strict discrete convexity of the unnormalized equatorial block distortion
`blockTotalDistEquator Δ` for any positive spacing `Δ > 0`. -/
theorem blockTotalDistEquator_strictDiscreteConvex {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    IsStrictlyDiscreteConvexOn (blockTotalDistEquator Δ) N := by
  rw [isStrictlyDiscreteConvexOn_iff]; intro s hs _
  rw [blockTotalDistEquator_def, blockTotalDistEquator_def, blockTotalDistEquator_def,
    Nat.cast_add, Nat.cast_one, Nat.cast_sub hs, Nat.cast_one]
  have : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith [sq_pos_of_pos hΔ]

private lemma strictDiscreteConvex_diff_lt {S : ℕ → ℝ} {N : ℕ}
    (hS : IsStrictlyDiscreteConvexOn S N) {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hk₂ : k₂ < N) :
    S (k₁ + 1) - S k₁ < S (k₂ + 1) - S k₂ := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    have hstep : S (m + 1) - S m < S (m + 2) - S (m + 1) := by
      have h := (isStrictlyDiscreteConvexOn_iff S N).mp hS (m + 1) (by omega) hk₂
      rw [Nat.add_sub_cancel] at h; linarith
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact lt_trans (ih hlt (Nat.lt_of_succ_lt hk₂)) hstep
    · exact hstep

/-- Pairwise smoothing strictly reduces total cost whenever two block sizes differ by at least
`2`. -/
theorem smoothing_pair_strict {S : ℕ → ℝ} {N : ℕ} (hS : IsStrictlyDiscreteConvexOn S N)
    {a b : ℕ} (hbN : b ≤ N) (hab : a + 2 ≤ b) :
    S (a + 1) + S (b - 1) < S a + S b := by
  have hdiff := strictDiscreteConvex_diff_lt hS (by omega : a < b - 1) (by omega : b - 1 < N)
  rw [show b - 1 + 1 = b by omega] at hdiff; linarith

private lemma balanced_sum_eq {S : ℕ → ℝ} {N n : ℕ} {b : Fin n → ℕ}
    (hsum : ∑ i, b i = N) (hbal : ∀ i, b i = N / n ∨ b i = N / n + 1) :
    ∑ i, S (b i) =
      ((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) := by
  classical
  set A : Finset (Fin n) := Finset.univ.filter (fun i ↦ b i = N / n + 1)
  set B : Finset (Fin n) := Finset.univ.filter (fun i ↦ b i = N / n)
  have hcomp : Finset.univ.filter (fun i ↦ ¬ b i = N / n + 1) = B := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
    rcases hbal i with h | h <;> omega
  have hcard_add : A.card + B.card = n := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ b i = N / n + 1) (fun _ ↦ (1 : ℕ))
    rw [hcomp] at h1; simpa [A, B] using h1
  have hA_card : A.card = N % n := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      Finset.univ (fun i ↦ b i = N / n + 1) b).symm
    rw [hsum, hcomp, Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsplit
    change N = A.card * (N / n + 1) + B.card * (N / n) at hsplit
    have hdiv := Nat.div_add_mod N n
    have hmul : A.card * (N / n + 1) + B.card * (N / n) = n * (N / n) + A.card := by
      rw [show A.card * (N / n + 1) + B.card * (N / n) =
        (A.card + B.card) * (N / n) + A.card by ring, hcard_add]
    rw [hmul] at hsplit; omega
  have hB_card : B.card = n - N % n := by omega
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ b i = N / n + 1) (fun i ↦ S (b i))).symm, hcomp,
    Finset.sum_congr rfl fun i hi ↦ congr_arg S (Finset.mem_filter.mp hi).2,
    Finset.sum_congr rfl fun i hi ↦ congr_arg S (Finset.mem_filter.mp hi).2,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hA_card, hB_card, add_comm]

private lemma no_gap_implies_balanced {N n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℕ}
    (hsum : ∑ i, b i = N) (hno : ∀ i j, b j < b i + 2) :
    ∀ i, b i = N / n ∨ b i = N / n + 1 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ b ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set q := b i₀
  have hle : ∀ i, q ≤ b i := fun i ↦ hi₀ i (Finset.mem_univ i)
  have hup : ∀ i, b i ≤ q + 1 := fun i ↦ by have := hno i₀ i; omega
  have hsum_lo : n * q ≤ N := by
    rw [← hsum]; simpa [smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle i
  have hsum_hi : N ≤ n * (q + 1) := by
    rw [← hsum]; simpa [smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hup i
  rcases eq_or_lt_of_le hsum_hi with heq | hlt
  · have hq : N / n = q + 1 := by rw [heq, Nat.mul_div_right _ (by omega)]
    intro i; left; rw [hq]; by_contra hne_i
    have hlt_sum : ∑ j : Fin n, b j < ∑ _j : Fin n, (q + 1) :=
      Finset.sum_lt_sum (fun j _ ↦ hup j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hup i) hne_i⟩
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum; omega
  · have hq : N / n = q := by
      have hdiv := Nat.div_add_mod N n; have hmod := Nat.mod_lt N (by omega : 0 < n)
      have hge : q ≤ N / n := by
        by_contra hlt'; push Not at hlt'
        have := Nat.mul_le_mul_left n (show N / n + 1 ≤ q by omega)
        have : n * (N / n + 1) = n * (N / n) + n := by ring
        omega
      have hle' : N / n ≤ q := by
        by_contra hlt'; push Not at hlt'
        have := Nat.mul_le_mul_left n (show q + 1 ≤ N / n by omega); omega
      omega
    intro i; have := hle i; have := hup i; omega

private lemma smoothing_core {S : ℕ → ℝ} {B N n : ℕ} (hn : 1 ≤ n)
    (hS : IsStrictlyDiscreteConvexOn S B) :
    ∀ E : ℕ, ∀ b : Fin n → ℕ, (∑ i, (b i) ^ 2) = E →
      (∑ i, b i = N) → (∀ i, b i ≤ B) →
      (((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) ≤ ∑ i, S (b i)) ∧
      ((¬ ∀ i, b i = N / n ∨ b i = N / n + 1) →
        ((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) < ∑ i, S (b i)) := by
  classical
  intro E
  induction E using Nat.strongRecOn with
  | ind E ih =>
    intro b hE hsum hbound
    by_cases hgap : ∃ i j : Fin n, b i + 2 ≤ b j
    · rcases hgap with ⟨i, j, hij⟩
      have hne_ij : i ≠ j := by intro h; subst h; omega
      let b' : Fin n → ℕ := fun k ↦ if k = i then b i + 1 else if k = j then b j - 1 else b k
      have hpair : ∀ f : ℕ → ℝ,
          ∑ k : Fin n, f (b' k) - ∑ k : Fin n, f (b k) =
            (f (b i + 1) + f (b j - 1)) - (f (b i) + f (b j)) := fun f ↦ by
        have h1 : ∑ k : Fin n, (f (b' k) - f (b k)) =
            ∑ k ∈ ({i, j} : Finset (Fin n)), (f (b' k) - f (b k)) := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [b', hk.1, hk.2]
        rw [← Finset.sum_sub_distrib, h1, Finset.sum_pair hne_ij]
        simp only [b', ↓reduceIte, hne_ij.symm]; ring
      have hsub_cast : ((b j - 1 : ℕ) : ℝ) = (b j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b j), Nat.cast_one]
      have hsum' : ∑ k : Fin n, b' k = N := by
        have hp := hpair (fun x : ℕ ↦ (x : ℝ))
        simp only [← Nat.cast_sum] at hp
        rw [Nat.cast_add, Nat.cast_one, hsub_cast, hsum] at hp
        exact_mod_cast (show ((∑ k : Fin n, b' k : ℕ) : ℝ) = (N : ℝ) by linarith)
      have hbound' : ∀ k, b' k ≤ B := fun k ↦ by
        have := hbound j; simp only [b']; split_ifs <;> [omega; omega; exact hbound k]
      have hE' : ∑ k : Fin n, (b' k) ^ 2 < E := by
        have hp := hpair (fun x : ℕ ↦ (x : ℝ) ^ 2)
        have hs1 : ∑ k : Fin n, (b' k : ℝ) ^ 2 = ((∑ k : Fin n, (b' k) ^ 2 : ℕ) : ℝ) := by
          push_cast; rfl
        have hs2 : ∑ k : Fin n, (b k : ℝ) ^ 2 = ((∑ k : Fin n, (b k) ^ 2 : ℕ) : ℝ) := by
          push_cast; rfl
        rw [hs1, hs2, Nat.cast_add, Nat.cast_one, hsub_cast] at hp
        have hgapR : (b i : ℝ) + 2 ≤ (b j : ℝ) := by exact_mod_cast hij
        have hlt : ∑ k : Fin n, (b' k) ^ 2 < ∑ k : Fin n, (b k) ^ 2 := by
          exact_mod_cast (show ((∑ k : Fin n, (b' k) ^ 2 : ℕ) : ℝ) <
            ((∑ k : Fin n, (b k) ^ 2 : ℕ) : ℝ) by nlinarith)
        rwa [hE] at hlt
      have hS_lt : ∑ k : Fin n, S (b' k) < ∑ k : Fin n, S (b k) := by
        linarith [hpair S, smoothing_pair_strict hS (hbound j) hij]
      have hih := (ih _ hE' b' rfl hsum' hbound').1
      exact ⟨le_of_lt (lt_of_le_of_lt hih hS_lt), fun _ ↦ lt_of_le_of_lt hih hS_lt⟩
    · push Not at hgap
      have hbal := no_gap_implies_balanced hn hsum hgap
      have heq := balanced_sum_eq (S := S) hsum hbal
      exact ⟨le_of_eq heq.symm, fun hnot ↦ absurd hbal hnot⟩

/-- General discrete smoothing lower bound when every block size is bounded by `B`. -/
theorem smoothing_min_sum_of_le {S : ℕ → ℝ} {B N n : ℕ} (hn : 1 ≤ n)
    (hS : IsStrictlyDiscreteConvexOn S B) (b : Fin n → ℕ) (hsum : ∑ i, b i = N)
    (hbound : ∀ i, b i ≤ B) :
    ((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) ≤
      ∑ i, S (b i) :=
  (smoothing_core hn hS _ b rfl hsum hbound).1

/-- Equality characterization for discrete smoothing with upper bound `B`. -/
theorem smoothing_eq_iff_of_le {S : ℕ → ℝ} {B N n : ℕ} (hn : 1 ≤ n)
    (hS : IsStrictlyDiscreteConvexOn S B) {b : Fin n → ℕ} (hsum : ∑ i, b i = N)
    (hbound : ∀ i, b i ≤ B) :
    ∑ i, S (b i) =
      ((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) ↔
      ∀ i, b i = N / n ∨ b i = N / n + 1 :=
  ⟨fun heq ↦ by
    by_contra hnot; linarith [(smoothing_core hn hS _ b rfl hsum hbound).2 hnot],
   balanced_sum_eq hsum⟩

/-- Discrete smoothing principle (Appendix B): for any strictly discrete-convex block cost `S`
on `{0, ..., N}`, the total cost of any `n` block sizes summing to `N` is minimized by balanced
sizes `⌊N / n⌋` and `⌊N / n⌋ + 1`. -/
theorem smoothing_min_sum {S : ℕ → ℝ} {N n : ℕ} (hn : 1 ≤ n)
    (hS : IsStrictlyDiscreteConvexOn S N) (b : Fin n → ℕ) (hsum : ∑ i, b i = N) :
    ((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) ≤
      ∑ i, S (b i) :=
  smoothing_min_sum_of_le hn hS b hsum fun i ↦ by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Strict equality characterization in the discrete smoothing principle. -/
theorem smoothing_eq_iff {S : ℕ → ℝ} {N n : ℕ} (hn : 1 ≤ n)
    (hS : IsStrictlyDiscreteConvexOn S N) {b : Fin n → ℕ} (hsum : ∑ i, b i = N) :
    ∑ i, S (b i) =
      ((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) ↔
      ∀ i, b i = N / n ∨ b i = N / n + 1 :=
  smoothing_eq_iff_of_le hn hS hsum fun i ↦ by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Divisible specialization of the discrete smoothing lower bound (`n ∣ N`). -/
theorem smoothing_min_sum_dvd {S : ℕ → ℝ} {N n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ N)
    (hS : IsStrictlyDiscreteConvexOn S N) (b : Fin n → ℕ) (hsum : ∑ i, b i = N) :
    (n : ℝ) * S (N / n) ≤ ∑ i, S (b i) := by
  simpa [Nat.mod_eq_zero_of_dvd hdvd] using smoothing_min_sum hn hS b hsum

/-- Divisible specialization of equality in discrete smoothing (`n ∣ N`): equality holds iff
every block has exact size `N / n`. -/
theorem smoothing_eq_iff_dvd {S : ℕ → ℝ} {N n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ N)
    (hS : IsStrictlyDiscreteConvexOn S N) {b : Fin n → ℕ} (hsum : ∑ i, b i = N) :
    ∑ i, S (b i) = (n : ℝ) * S (N / n) ↔ ∀ i, b i = N / n := by
  have hiff := smoothing_eq_iff hn hS hsum
  simp only [Nat.mod_eq_zero_of_dvd hdvd, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at hiff
  rw [hiff]
  refine ⟨fun hbal i ↦ (hbal i).resolve_right fun hi ↦ ?_, fun h i ↦ Or.inl (h i)⟩
  have hdiv : n * (N / n) = N := Nat.mul_div_cancel' hdvd
  have hlt : ∑ _j : Fin n, (N / n) < ∑ j : Fin n, b j :=
    Finset.sum_lt_sum (fun j _ ↦ by rcases hbal j with hj | hj <;> omega)
      ⟨i, Finset.mem_univ i, by omega⟩
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

private def padTwoBlocks {k k₁ k₂ : ℕ}
    (b₁ : Fin k₁ → ℕ) (b₂ : Fin k₂ → ℕ) (r : Fin (2 * k)) : ℕ :=
  if h1 : (r : ℕ) < k₁ then b₁ ⟨r, h1⟩
  else if h2 : (r : ℕ) < k₁ + k₂ then b₂ ⟨(r : ℕ) - k₁, by omega⟩
  else 0

private lemma sum_padTwoBlocks {k k₁ k₂ : ℕ} (hk : k₁ + k₂ ≤ 2 * k)
    (b₁ : Fin k₁ → ℕ) (b₂ : Fin k₂ → ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ r : Fin (2 * k), f (padTwoBlocks b₁ b₂ r) =
      ∑ i : Fin k₁, f (b₁ i) + ∑ j : Fin k₂, f (b₂ j) := by
  classical
  set s₁ := Finset.univ.filter (fun r : Fin (2 * k) ↦ (r : ℕ) < k₁)
  set s₂ := Finset.univ.filter (fun r : Fin (2 * k) ↦ k₁ ≤ (r : ℕ) ∧ (r : ℕ) < k₁ + k₂)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hsub : ∑ r : Fin (2 * k), f (padTwoBlocks b₁ b₂ r) =
      ∑ r ∈ s₁ ∪ s₂, f (padTwoBlocks b₁ b₂ r) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    simp only [Finset.mem_union, s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp [padTwoBlocks, show ¬ (r : ℕ) < k₁ by omega, show ¬ (r : ℕ) < k₁ + k₂ by omega, hf0]
  rw [hsub, Finset.sum_union hdisj]; congr 1
  · symm; exact Finset.sum_nbij (fun i : Fin k₁ ↦ ⟨i, by omega⟩) (fun i _ ↦ by simp [s₁, i.is_lt])
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun i _ ↦ by simp [padTwoBlocks, i.is_lt])
  · symm; exact Finset.sum_nbij (fun j : Fin k₂ ↦ ⟨k₁ + j, by omega⟩)
      (fun j _ ↦ by simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
      (fun r hr ↦ by
        simp only [Finset.mem_coe, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨⟨(r : ℕ) - k₁, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
          Fin.ext (by dsimp; omega)⟩)
      (fun j _ ↦ by simp [padTwoBlocks, show ¬ k₁ + (j : ℕ) < k₁ by omega,
        show k₁ + (j : ℕ) < k₁ + k₂ by omega])

private lemma padTwoBlocks_sum_and_bound {M k k₁ k₂ : ℕ} (hk_sum : k₁ + k₂ ≤ 2 * k)
    {b₁ : Fin k₁ → ℕ} (hb₁ : ∑ i, b₁ i = M) {b₂ : Fin k₂ → ℕ} (hb₂ : ∑ j, b₂ j = M) :
    (∑ r : Fin (2 * k), padTwoBlocks b₁ b₂ r = 2 * M) ∧
    (∀ r : Fin (2 * k), padTwoBlocks b₁ b₂ r ≤ M) := by
  refine ⟨?_, fun r ↦ by
    simp only [padTwoBlocks]; split_ifs
    · rw [← hb₁]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    · rw [← hb₂]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    · exact Nat.zero_le M⟩
  have hR := sum_padTwoBlocks hk_sum b₁ b₂ (fun x : ℕ ↦ (x : ℝ)) Nat.cast_zero
  simp only [← Nat.cast_sum] at hR
  have : ∑ r : Fin (2 * k), padTwoBlocks b₁ b₂ r = ∑ i, b₁ i + ∑ j, b₂ j := by exact_mod_cast hR
  omega

/-- Model II two-circle doubling lower bound: combining two partitions of `M` points using
`k₁ + k₂ ≤ 2k` blocks with `k ∣ M` yields total cost at least `2 k S(M / k)`. -/
theorem smoothing_two_circle_min {S : ℕ → ℝ} {M k k₁ k₂ : ℕ}
    (hk : 1 ≤ k) (hdvd : k ∣ M) (hk_sum : k₁ + k₂ ≤ 2 * k)
    (hS : IsStrictlyDiscreteConvexOn S M) (hS0 : S 0 = 0)
    (b₁ : Fin k₁ → ℕ) (hb₁ : ∑ i, b₁ i = M)
    (b₂ : Fin k₂ → ℕ) (hb₂ : ∑ j, b₂ j = M) :
    2 * (k : ℝ) * S (M / k) ≤ ∑ i, S (b₁ i) + ∑ j, S (b₂ j) := by
  obtain ⟨hc_sum, hc_bound⟩ := padTwoBlocks_sum_and_bound hk_sum hb₁ hb₂
  have hmin := smoothing_min_sum_of_le (B := M) (N := 2 * M) (n := 2 * k)
    (by omega) hS (padTwoBlocks b₁ b₂) hc_sum hc_bound
  rw [Nat.mod_eq_zero_of_dvd (mul_dvd_mul_left 2 hdvd), Nat.mul_div_mul_left M k (by omega),
    sum_padTwoBlocks hk_sum b₁ b₂ S hS0] at hmin
  simpa using hmin

/-- Equality characterization in the Model II two-circle doubling principle: when `1 ≤ M`,
equality holds iff both circles receive exactly `k` blocks and every block has size `M / k`. -/
theorem smoothing_two_circle_eq_iff {S : ℕ → ℝ} {M k k₁ k₂ : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) (hk_sum : k₁ + k₂ ≤ 2 * k)
    (hS : IsStrictlyDiscreteConvexOn S M) (hS0 : S 0 = 0)
    {b₁ : Fin k₁ → ℕ} (hb₁ : ∑ i, b₁ i = M)
    {b₂ : Fin k₂ → ℕ} (hb₂ : ∑ j, b₂ j = M) :
    ∑ i, S (b₁ i) + ∑ j, S (b₂ j) = 2 * (k : ℝ) * S (M / k) ↔
      k₁ = k ∧ k₂ = k ∧ (∀ i, b₁ i = M / k) ∧ (∀ j, b₂ j = M / k) := by
  obtain ⟨hc_sum, hc_bound⟩ := padTwoBlocks_sum_and_bound hk_sum hb₁ hb₂
  have hdiv_pos : 0 < M / k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hmul_div : k * (M / k) = M := Nat.mul_div_cancel' hdvd
  constructor
  · intro heq
    have hiff := smoothing_eq_iff_of_le (B := M) (N := 2 * M) (n := 2 * k)
      (by omega) hS hc_sum hc_bound
    rw [Nat.mod_eq_zero_of_dvd (mul_dvd_mul_left 2 hdvd), Nat.mul_div_mul_left M k (by omega),
      sum_padTwoBlocks hk_sum b₁ b₂ S hS0] at hiff
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul,
      Nat.cast_ofNat] at hiff
    have hbal := hiff.mp heq
    have hce : ∀ r : Fin (2 * k), padTwoBlocks b₁ b₂ r = M / k := fun r ↦
      (hbal r).resolve_right fun hr ↦ by
        have hlt : ∑ _t : Fin (2 * k), (M / k) < ∑ t : Fin (2 * k), padTwoBlocks b₁ b₂ t :=
          Finset.sum_lt_sum (fun t _ ↦ by rcases hbal t with ht | ht <;> omega)
            ⟨r, Finset.mem_univ r, by omega⟩
        rw [hc_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
        have : 2 * k * (M / k) = 2 * M := by rw [mul_assoc, hmul_div]
        omega
    have h1_all : ∀ i : Fin k₁, b₁ i = M / k := fun i ↦ by
      simpa [padTwoBlocks, i.is_lt] using hce ⟨i, by omega⟩
    have h2_all : ∀ j : Fin k₂, b₂ j = M / k := fun j ↦ by
      simpa [padTwoBlocks, show ¬ k₁ + (j : ℕ) < k₁ by omega,
        show k₁ + (j : ℕ) < k₁ + k₂ by omega] using hce ⟨k₁ + j, by omega⟩
    have hcnt : ∀ {m : ℕ} {b : Fin m → ℕ}, ∑ i, b i = M → (∀ i, b i = M / k) → m = k :=
      fun {m b} hsb hall ↦ Nat.eq_of_mul_eq_mul_right hdiv_pos (by
        have hs : ∑ i : Fin m, b i = m * (M / k) := by
          rw [Finset.sum_congr rfl fun i _ ↦ hall i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        rw [← hs, hsb, hmul_div])
    exact ⟨hcnt hb₁ h1_all, hcnt hb₂ h2_all, h1_all, h2_all⟩
  · rintro ⟨hk1, hk2, h1, h2⟩
    have hsumS : ∀ {m : ℕ} {b : Fin m → ℕ}, m = k → (∀ i, b i = M / k) →
        ∑ i, S (b i) = (k : ℝ) * S (M / k) := fun hm hall ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦ congr_arg S (hall i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hm]
    rw [hsumS hk1 h1, hsumS hk2 h2]; ring

/-! ### Section 3: Circular Angular Distance and Monotonicity of `sigma` -/

/-- Canonical circular angular distance between longitudes `a` and `b` modulo `2π`. -/
def circleDist (a b : ℝ) : ℝ := Real.arccos (Real.cos (a - b))

lemma circleDist_def (a b : ℝ) : circleDist a b = Real.arccos (Real.cos (a - b)) := by rfl

/-- `circleDist` is always nonnegative. -/
theorem circleDist_nonneg (a b : ℝ) : 0 ≤ circleDist a b := Real.arccos_nonneg _

/-- `circleDist` is always at most `π`. -/
theorem circleDist_le_pi (a b : ℝ) : circleDist a b ≤ Real.pi := Real.arccos_le_pi _

/-- `circleDist` vanishes on the diagonal. -/
@[simp] theorem circleDist_self (a : ℝ) : circleDist a a = 0 := by
  rw [circleDist_def, sub_self, Real.cos_zero, Real.arccos_one]

/-- `circleDist` is symmetric. -/
theorem circleDist_comm (a b : ℝ) : circleDist a b = circleDist b a := by
  rw [circleDist_def, circleDist_def, ← Real.cos_neg, neg_sub]

/-- When `|a - b| ≤ π`, circular distance coincides with absolute difference. -/
theorem circleDist_eq_abs {a b : ℝ} (h : |a - b| ≤ Real.pi) : circleDist a b = |a - b| := by
  rw [circleDist_def, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h]

/-- Circular distance is always bounded above by absolute difference. -/
theorem circleDist_le_abs (a b : ℝ) : circleDist a b ≤ |a - b| := by
  by_cases h : |a - b| ≤ Real.pi
  · rw [circleDist_eq_abs h]
  · linarith [circleDist_le_pi a b]

/-- Periodicity of `circleDist` in its first argument by `2π`. -/
@[simp] theorem circleDist_add_two_pi_left (a b : ℝ) :
    circleDist (a + 2 * Real.pi) b = circleDist a b := by
  rw [circleDist_def, circleDist_def, add_sub_right_comm, Real.cos_add_two_pi]

/-- Periodicity of `circleDist` in its second argument by `2π`. -/
@[simp] theorem circleDist_add_two_pi_right (a b : ℝ) :
    circleDist a (b + 2 * Real.pi) = circleDist a b := by
  rw [circleDist_comm, circleDist_add_two_pi_left, circleDist_comm]

/-- Periodicity of `circleDist` in its first argument by integer multiples of `2π`. -/
theorem circleDist_add_int_mul_two_pi_left (a b : ℝ) (k : ℤ) :
    circleDist (a + (k : ℝ) * (2 * Real.pi)) b = circleDist a b := by
  rw [circleDist_def, circleDist_def, add_sub_right_comm, Real.cos_add_int_mul_two_pi]

/-- Periodicity of `circleDist` in its second argument by integer multiples of `2π`. -/
theorem circleDist_add_int_mul_two_pi_right (a b : ℝ) (k : ℤ) :
    circleDist a (b + (k : ℝ) * (2 * Real.pi)) = circleDist a b := by
  rw [circleDist_comm, circleDist_add_int_mul_two_pi_left, circleDist_comm]

/-- Two longitudes have zero circular distance iff they differ by an integer multiple of `2π`. -/
theorem circleDist_eq_zero_iff (a b : ℝ) :
    circleDist a b = 0 ↔ ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  rw [circleDist_def, Real.arccos_eq_zero]
  exact ⟨fun h ↦ let ⟨k, hk⟩ := (Real.cos_eq_one_iff (a - b)).mp (le_antisymm (Real.cos_le_one _) h)
    ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ by linarith [(Real.cos_eq_one_iff (a - b)).mpr ⟨k, hk.symm⟩]⟩

/-- Every longitudinal difference can be reduced to its circular distance in `sigma`. -/
theorem sigma_eq_sigma_circleDist (φ₀ a b : ℝ) :
    sigma φ₀ (a - b) = sigma φ₀ (circleDist a b) := by
  rw [sigma_def, sigma_def, circleDist_def,
    Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]

/-- On any non-polar latitude circle `φ₀ ∈ [0, π/2)`, `sigma φ₀` is strictly increasing on
`[0, π]`. -/
theorem sigma_strictMonoOn {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2) :
    StrictMonoOn (sigma φ₀) (Set.Icc 0 Real.pi) := by
  have hcos_sq : 0 < Real.cos φ₀ ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hπ⟩)
  intro x hx y hy hxy; rw [sigma_def, sigma_def]
  have hcos_lt : Real.cos y < Real.cos x := Real.strictAntiOn_cos hx hy hxy
  have h1 := Real.sin_sq_add_cos_sq φ₀
  refine Real.arccos_lt_arccos ?_ (by nlinarith) ?_
  · nlinarith [Real.neg_one_le_cos y, sq_nonneg (Real.sin φ₀), sq_nonneg (Real.cos φ₀)]
  · nlinarith [Real.cos_le_one x, sq_nonneg (Real.sin φ₀), sq_nonneg (Real.cos φ₀)]

/-- On `smallCircle φ₀` (`φ₀ ∈ [0, π/2)`), comparing geodesic distances is equivalent to
comparing circular angular distances. -/
theorem sigma_le_sigma_iff {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2) (a b c d : ℝ) :
    sigma φ₀ (a - b) ≤ sigma φ₀ (c - d) ↔ circleDist a b ≤ circleDist c d := by
  rw [sigma_eq_sigma_circleDist φ₀ a b, sigma_eq_sigma_circleDist φ₀ c d]
  exact (sigma_strictMonoOn h0 hπ).le_iff_le
    ⟨circleDist_nonneg a b, circleDist_le_pi a b⟩ ⟨circleDist_nonneg c d, circleDist_le_pi c d⟩

/-- Strict version of `sigma_le_sigma_iff`. -/
theorem sigma_lt_sigma_iff {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2) (a b c d : ℝ) :
    sigma φ₀ (a - b) < sigma φ₀ (c - d) ↔ circleDist a b < circleDist c d := by
  rw [sigma_eq_sigma_circleDist φ₀ a b, sigma_eq_sigma_circleDist φ₀ c d]
  exact (sigma_strictMonoOn h0 hπ).lt_iff_lt
    ⟨circleDist_nonneg a b, circleDist_le_pi a b⟩ ⟨circleDist_nonneg c d, circleDist_le_pi c d⟩

/-! ### Section 4: Cyclic Contiguous Blocks, Voronoi Contiguity (`lem:block` part (d)), and
Midpoint Upper Bound -/

/-- A cyclic contiguous block of `len` indices in `Fin N` starting at `start` (mod `N`). -/
def cyclicBlock (N start len : ℕ) (hN : 0 < N) : Finset (Fin N) :=
  (Finset.range len).image (fun j ↦ ⟨(start + j) % N, Nat.mod_lt _ hN⟩)

lemma cyclicBlock_def (N start len : ℕ) (hN : 0 < N) :
    cyclicBlock N start len hN =
      (Finset.range len).image (fun j ↦ ⟨(start + j) % N, Nat.mod_lt _ hN⟩) := by rfl

/-- Membership characterization for `cyclicBlock`. -/
theorem mem_cyclicBlock {N start len : ℕ} {hN : 0 < N} {r : Fin N} :
    r ∈ cyclicBlock N start len hN ↔ ∃ j < len, (start + j) % N = r.val := by
  rw [cyclicBlock_def, Finset.mem_image]
  exact ⟨fun ⟨j, hj, hr⟩ ↦ ⟨j, Finset.mem_range.mp hj, congr_arg Fin.val hr⟩,
    fun ⟨j, hj, hr⟩ ↦ ⟨j, Finset.mem_range.mpr hj, Fin.ext hr⟩⟩

@[simp] theorem cyclicBlock_zero (N start : ℕ) (hN : 0 < N) : cyclicBlock N start 0 hN = ∅ := by
  simp [cyclicBlock_def]

theorem cyclicBlock_full (N start : ℕ) (hN : 0 < N) :
    cyclicBlock N start N hN = Finset.univ := by
  ext r; simp only [mem_cyclicBlock, Finset.mem_univ, iff_true]
  refine ⟨(N + r.val - start % N) % N, Nat.mod_lt _ hN, ?_⟩
  have hlt : start % N < N := Nat.mod_lt start hN
  have h1 := Nat.add_mod start ((N + r.val - start % N) % N) N
  have h2 := Nat.add_mod (start % N) (N + r.val - start % N) N
  calc (start + (N + r.val - start % N) % N) % N
      = (start % N + (N + r.val - start % N)) % N := by rw [h1, h2, Nat.mod_mod, Nat.mod_mod]
    _ = (N + r.val) % N := by congr 1; omega
    _ = r.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt r.is_lt]

private lemma cyclicBlock_injOn {N start len : ℕ} (hN : 0 < N) (hlen : len ≤ N) :
    Set.InjOn (fun j : ℕ ↦ (⟨(start + j) % N, Nat.mod_lt _ hN⟩ : Fin N)) (Finset.range len) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have h1 : (start % N + j₁) % N = (start % N + j₂) % N := by
    simpa [Nat.add_mod] using congr_arg Fin.val heq
  have hlt : start % N < N := Nat.mod_lt _ hN
  have hq : ∀ j < N, (start % N + j) % N =
      if start % N + j < N then start % N + j else start % N + j - N := fun j hj ↦ by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · calc (start % N + j) % N = (N + (start % N + j - N)) % N := by congr 1; omega
        _ = start % N + j - N := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hq j₁ (by omega), hq j₂ (by omega)] at h1; split_ifs at h1 <;> omega

/-- Cardinality of a cyclic block of length `len ≤ N`. -/
theorem card_cyclicBlock {N start len : ℕ} (hN : 0 < N) (hlen : len ≤ N) :
    (cyclicBlock N start len hN).card = len := by
  rw [cyclicBlock_def, Finset.card_image_of_injOn (cyclicBlock_injOn hN hlen), Finset.card_range]

/-- Reindexing a sum over `cyclicBlock N start len hN` (for `len ≤ N`) to `Fin len`. -/
theorem sum_cyclicBlock {N start len : ℕ} (hN : 0 < N) (hlen : len ≤ N) (f : Fin N → ℝ) :
    ∑ r ∈ cyclicBlock N start len hN, f r =
      ∑ j : Fin len, f ⟨(start + (j : ℕ)) % N, Nat.mod_lt _ hN⟩ := by
  rw [cyclicBlock_def, Finset.sum_image (cyclicBlock_injOn hN hlen)]
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ f ⟨(start + j) % N, Nat.mod_lt _ hN⟩) len).symm

/-- Reducing a sample index modulo `N` does not change `sigma`. -/
theorem sigma_sample_mod (φ₀ : ℝ) {N : ℕ} (hN : 0 < N) (s : ℕ) (θ : ℝ) :
    sigma φ₀ (2 * Real.pi * ((s % N : ℕ) : ℝ) / (N : ℝ) - θ) =
      sigma φ₀ (2 * Real.pi * (s : ℝ) / (N : ℝ) - θ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set q : ℕ := s / N
  have hdiv : (s : ℝ) = (N : ℝ) * (q : ℝ) + ((s % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod s N).symm
  have harg : 2 * Real.pi * ((s % N : ℕ) : ℝ) / (N : ℝ) - θ =
      (2 * Real.pi * (s : ℝ) / (N : ℝ) - θ) + ((-(q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_neg, Int.cast_natCast, hdiv]; field_simp [hN0]; ring
  rw [harg, sigma_add_int_mul_two_pi]

private lemma mem_cyclicBlock_iff_int_interval {N : ℕ} (hN : 0 < N) (s_int e_int : ℤ) (r : Fin N) :
    (∃ m : ℤ, s_int ≤ (r : ℤ) + (N : ℤ) * m ∧ (r : ℤ) + (N : ℤ) * m < e_int) ↔
      r ∈ cyclicBlock N (s_int % (N : ℤ)).toNat (e_int - s_int).toNat hN := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  set start := (s_int % (N : ℤ)).toNat
  have hstart_cast : (start : ℤ) = s_int % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg s_int (ne_of_gt hNpos))
  rw [mem_cyclicBlock]
  constructor
  · rintro ⟨m, hlo, hhi⟩
    set jz : ℤ := (r : ℤ) + (N : ℤ) * m - s_int
    refine ⟨jz.toNat, by omega, ?_⟩
    have hj_cast : (jz.toNat : ℤ) = jz := Int.toNat_of_nonneg (by omega)
    have hmod_eq : ((start + jz.toNat : ℕ) : ℤ) % (N : ℤ) = (r : ℤ) := by
      calc ((start + jz.toNat : ℕ) : ℤ) % (N : ℤ)
          = (s_int % (N : ℤ) + jz) % (N : ℤ) := by rw [Nat.cast_add, hstart_cast, hj_cast]
        _ = (s_int + jz) % (N : ℤ) := by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        _ = ((r : ℤ) + (N : ℤ) * m) % (N : ℤ) := by congr 1; omega
        _ = (r : ℤ) := by
            rw [Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.is_lt)]
    exact_mod_cast hmod_eq
  · rintro ⟨j, hj, hmod⟩
    set z : ℤ := s_int + (j : ℤ)
    have hz_mod : z % (N : ℤ) = (r : ℤ) := by
      calc z % (N : ℤ)
          = ((start : ℤ) % (N : ℤ) + (j : ℤ) % (N : ℤ)) % (N : ℤ) := by
              rw [Int.add_emod, hstart_cast, Int.emod_emod]
        _ = (((start + j) % N : ℕ) : ℤ) := by rw [← Int.add_emod, ← Nat.cast_add, Int.natCast_emod]
        _ = (r : ℤ) := by exact_mod_cast hmod
    have hdiv := Int.mul_ediv_add_emod z (N : ℤ); rw [hz_mod] at hdiv
    exact ⟨z / (N : ℤ), by omega, by omega⟩

private lemma sample_scale_eq {N : ℕ} (hN : 0 < N) (r : Fin N) (m : ℤ) :
    (2 * Real.pi * (r : ℝ) / (N : ℝ) + (m : ℝ) * (2 * Real.pi)) * (N : ℝ) =
      ((r : ℝ) + (N : ℝ) * (m : ℝ)) * (2 * Real.pi) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hN0]

private lemma sample_Ico_eq_cyclicBlock {N : ℕ} (hN : 0 < N) {L R : ℝ}
    (hwidth : R - L ≤ 2 * Real.pi) :
    ∃ start len : ℕ, len ≤ N ∧ ∀ r : Fin N,
      (∃ m : ℤ, L ≤ 2 * Real.pi * (r : ℝ) / (N : ℝ) + (m : ℝ) * (2 * Real.pi) ∧
        2 * Real.pi * (r : ℝ) / (N : ℝ) + (m : ℝ) * (2 * Real.pi) < R) ↔
        r ∈ cyclicBlock N start len hN := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set a : ℝ := (N : ℝ) * L / (2 * Real.pi); set b : ℝ := (N : ℝ) * R / (2 * Real.pi)
  have hse : ⌈b⌉ ≤ ⌈a⌉ + (N : ℤ) := Int.ceil_le.mpr (by
    push_cast; have : b - a = (N : ℝ) * ((R - L) / (2 * Real.pi)) := by simp only [a, b]; ring
    nlinarith [(div_le_one h2pi).mpr hwidth, Int.le_ceil a])
  refine ⟨(⌈a⌉ % (N : ℤ)).toNat, (⌈b⌉ - ⌈a⌉).toNat, by omega, fun r ↦ ?_⟩
  rw [← mem_cyclicBlock_iff_int_interval hN ⌈a⌉ ⌈b⌉ r]
  refine exists_congr fun m ↦ and_congr ?_ ?_
  · rw [Int.ceil_le]; push_cast; simp only [a]; rw [div_le_iff₀ h2pi]
    constructor <;> intro h <;> nlinarith [sample_scale_eq hN r m]
  · rw [Int.lt_ceil]; push_cast; simp only [b]; rw [lt_div_iff₀ h2pi]
    constructor <;> intro h <;> nlinarith [sample_scale_eq hN r m]

private lemma sample_Icc_eq_cyclicBlock {N : ℕ} (hN : 0 < N) {L R : ℝ}
    (hwidth : R - L < 2 * Real.pi) :
    ∃ start len : ℕ, len ≤ N ∧ ∀ r : Fin N,
      (∃ m : ℤ, L ≤ 2 * Real.pi * (r : ℝ) / (N : ℝ) + (m : ℝ) * (2 * Real.pi) ∧
        2 * Real.pi * (r : ℝ) / (N : ℝ) + (m : ℝ) * (2 * Real.pi) ≤ R) ↔
        r ∈ cyclicBlock N start len hN := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set a : ℝ := (N : ℝ) * L / (2 * Real.pi); set b : ℝ := (N : ℝ) * R / (2 * Real.pi)
  have hse : ⌊b⌋ + 1 ≤ ⌈a⌉ + (N : ℤ) := by
    have : b - a = (N : ℝ) * ((R - L) / (2 * Real.pi)) := by simp only [a, b]; ring
    have hltZ : ⌊b⌋ < ⌈a⌉ + (N : ℤ) := by
      exact_mod_cast (show (⌊b⌋ : ℝ) < ((⌈a⌉ + (N : ℤ) : ℤ) : ℝ) by
        push_cast; nlinarith [(div_lt_one h2pi).mpr hwidth, Int.floor_le b, Int.le_ceil a])
    omega
  refine ⟨(⌈a⌉ % (N : ℤ)).toNat, (⌊b⌋ + 1 - ⌈a⌉).toNat, by omega, fun r ↦ ?_⟩
  rw [← mem_cyclicBlock_iff_int_interval hN ⌈a⌉ (⌊b⌋ + 1) r]
  refine exists_congr fun m ↦ and_congr ?_ ?_
  · rw [Int.ceil_le]; push_cast; simp only [a]; rw [div_le_iff₀ h2pi]
    constructor <;> intro h <;> nlinarith [sample_scale_eq hN r m]
  · rw [Int.lt_add_one_iff, Int.le_floor]; push_cast; simp only [b]; rw [le_div_iff₀ h2pi]
    constructor <;> intro h <;> nlinarith [sample_scale_eq hN r m]

private lemma cos_sub_le_cos_iff_mem_Icc {δ t : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2 * Real.pi)
    (ht0 : -Real.pi ≤ t) (ht1 : t ≤ Real.pi) :
    Real.cos (t - δ) ≤ Real.cos t ↔ t ∈ Set.Icc (δ / 2 - Real.pi) (δ / 2) := by
  have htrig : Real.cos t - Real.cos (t - δ) = 2 * Real.sin (δ / 2) * Real.sin (δ / 2 - t) := by
    have hA : Real.cos t = Real.cos (t - δ / 2) * Real.cos (δ / 2) -
        Real.sin (t - δ / 2) * Real.sin (δ / 2) := by
      conv_lhs => rw [show t = (t - δ / 2) + δ / 2 by ring, Real.cos_add]
    have hB : Real.cos (t - δ) = Real.cos (t - δ / 2) * Real.cos (δ / 2) +
        Real.sin (t - δ / 2) * Real.sin (δ / 2) := by
      conv_lhs => rw [show t - δ = (t - δ / 2) - δ / 2 by ring, Real.cos_sub]
    have hS : Real.sin (δ / 2 - t) = -Real.sin (t - δ / 2) := by
      rw [show δ / 2 - t = -(t - δ / 2) by ring, Real.sin_neg]
    rw [hA, hB, hS]; ring
  have hsin_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  constructor
  · intro hle
    have hsin_nn : 0 ≤ Real.sin (δ / 2 - t) := by nlinarith
    refine ⟨by by_contra hlt; push Not at hlt
               have hsp := Real.sin_pos_of_pos_of_lt_pi (x := (δ / 2 - t) - Real.pi)
                 (by linarith) (by linarith)
               rw [Real.sin_sub_pi] at hsp; linarith,
            by by_contra hlt; push Not at hlt
               have hsp := Real.sin_pos_of_pos_of_lt_pi (x := t - δ / 2) (by linarith) (by linarith)
               have : Real.sin (δ / 2 - t) = -Real.sin (t - δ / 2) := by
                 rw [← Real.sin_neg]; congr 1; ring
               linarith⟩
  · rintro ⟨hlo, hhi⟩
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := δ / 2 - t) (by linarith) (by linarith)
    nlinarith

private lemma exists_shift_mem_Ioc (x a : ℝ) :
    ∃ m : ℤ, a < x + (m : ℝ) * (2 * Real.pi) ∧ x + (m : ℝ) * (2 * Real.pi) ≤ a + 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨⌊(a - x) / (2 * Real.pi)⌋ + 1, ?_, ?_⟩
  · push_cast; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((a - x) / (2 * Real.pi)))]
  · push_cast; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((a - x) / (2 * Real.pi)))]

private lemma exists_shift_mem_Ico (x a : ℝ) :
    ∃ m : ℤ, a ≤ x + (m : ℝ) * (2 * Real.pi) ∧ x + (m : ℝ) * (2 * Real.pi) < a + 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨-⌊(x - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · push_cast; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((x - a) / (2 * Real.pi)))]
  · push_cast; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((x - a) / (2 * Real.pi)))]

private lemma exists_angle_Ico {φ₀ : ℝ} {p : UnitSphere2} (hp : p ∈ smallCircle φ₀) :
    ∃ α ∈ Set.Ico 0 (2 * Real.pi), spherePoint φ₀ α = p := by
  rw [smallCircle_def] at hp; rcases hp with ⟨θ, rfl⟩
  obtain ⟨m, hm0, hm1⟩ := exists_shift_mem_Ico θ 0
  exact ⟨θ + (m : ℝ) * (2 * Real.pi), ⟨hm0, by linarith⟩, spherePoint_add_int_mul_two_pi φ₀ θ m⟩

/-- Voronoi cell contiguity on a latitude circle (`lem:block` part (d)): for every codebook
`Q ⊆ smallCircle φ₀` (`φ₀ ∈ [0, π/2)`) and every codepoint `q ∈ Q`, the intersection of the
spherical Voronoi cell `Metric.sphericalVoronoiCell Q q` with the uniform `N`-point sample is a
single cyclic contiguous block (possibly empty). -/
theorem sphericalVoronoiCell_inter_sample_is_cyclicBlock
    {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N : ℕ} (hN : 0 < N) {Q : Finset UnitSphere2}
    (hsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀)
    {q : UnitSphere2} (hq : q ∈ Q) :
    ∃ start len : ℕ, len ≤ N ∧ ∀ r : Fin N,
      smallCircleSample φ₀ N r ∈ Metric.sphericalVoronoiCell Q q ↔
        r ∈ cyclicBlock N start len hN := by
  classical
  have hcos_sq : 0 < Real.cos φ₀ ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hπ⟩)
  obtain ⟨α, _, hq_eq⟩ := exists_angle_Ico (hsub hq)
  by_cases hQ1 : (Q.erase q).Nonempty
  · have hδ_ex : ∀ q' : UnitSphere2, q' ∈ Q.erase q →
        ∃ δ ∈ Set.Ioo 0 (2 * Real.pi), spherePoint φ₀ (α + δ) = q' := fun q' hq' ↦ by
      obtain ⟨β, _, hβ⟩ := exists_angle_Ico (hsub (Finset.mem_of_mem_erase hq'))
      obtain ⟨m, hm0, hm1⟩ := exists_shift_mem_Ico (β - α) 0
      set δ := (β - α) + (m : ℝ) * (2 * Real.pi)
      have hpt : spherePoint φ₀ (α + δ) = q' := by
        rw [show α + δ = β + (m : ℝ) * (2 * Real.pi) by ring, spherePoint_add_int_mul_two_pi, hβ]
      have hδpos : 0 < δ := lt_of_le_of_ne hm0 fun hzero ↦
        (Finset.mem_erase.mp hq').1 (by rw [← hpt, ← hzero, add_zero, hq_eq])
      exact ⟨δ, ⟨hδpos, by linarith⟩, hpt⟩
    choose δ hδ_mem hδ_eq using hδ_ex
    set L : ℝ := (Q.erase q).sup' hQ1 (fun x ↦ if h : x ∈ Q.erase q then δ x h / 2 - Real.pi else 0)
    set R : ℝ := (Q.erase q).inf' hQ1 (fun x ↦ if h : x ∈ Q.erase q then δ x h / 2 else 0)
    have hL_ge : ∀ (q' : UnitSphere2) (hq' : q' ∈ Q.erase q), δ q' hq' / 2 - Real.pi ≤ L :=
      fun q' hq' ↦ by
        have h := Finset.le_sup' (f := fun x ↦
          if h : x ∈ Q.erase q then δ x h / 2 - Real.pi else 0) hq'
        rwa [dite_eq_left hq'] at h
    have hR_le : ∀ (q' : UnitSphere2) (hq' : q' ∈ Q.erase q), R ≤ δ q' hq' / 2 :=
      fun q' hq' ↦ by
        have h := Finset.inf'_le (f := fun x ↦
          if h : x ∈ Q.erase q then δ x h / 2 else 0) hq'
        rwa [dite_eq_left hq'] at h
    have hL_gt : -Real.pi < L := by
      obtain ⟨q', hq'⟩ := hQ1; linarith [hL_ge q' hq', (hδ_mem q' hq').1]
    have hR_lt : R < Real.pi := by
      obtain ⟨q', hq'⟩ := hQ1; linarith [hR_le q' hq', (hδ_mem q' hq').2]
    obtain ⟨start, len, hlen, hblk⟩ :=
      sample_Icc_eq_cyclicBlock hN (L := α + L) (R := α + R) (by linarith)
    refine ⟨start, len, hlen, fun r ↦ ?_⟩
    rw [← hblk r, Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hq,
      smallCircleSample_def, ← hq_eq]
    set θr : ℝ := 2 * Real.pi * (r : ℝ) / (N : ℝ)
    have hcos_iff :
        (∀ y ∈ Q, ⟪(spherePoint φ₀ θr : EuclideanSpace ℝ (Fin 3)),
            (y : EuclideanSpace ℝ (Fin 3))⟫ ≤
          ⟪(spherePoint φ₀ θr : EuclideanSpace ℝ (Fin 3)),
            (spherePoint φ₀ α : EuclideanSpace ℝ (Fin 3))⟫) ↔
        ∀ (q' : UnitSphere2) (hq' : q' ∈ Q.erase q),
          Real.cos ((θr - α) - δ q' hq') ≤ Real.cos (θr - α) := by
      refine ⟨fun hall q' hq' ↦ ?_, fun hall y hy ↦ ?_⟩
      · have hle := hall q' (Finset.mem_of_mem_erase hq')
        rw [← hδ_eq q' hq', inner_spherePoint, inner_spherePoint,
          show θr - (α + δ q' hq') = (θr - α) - δ q' hq' by ring] at hle; nlinarith
      · by_cases hyq : y = q
        · rw [hyq, ← hq_eq]
        · have hy' : y ∈ Q.erase q := Finset.mem_erase.mpr ⟨hyq, hy⟩
          rw [← hδ_eq y hy', inner_spherePoint, inner_spherePoint,
            show θr - (α + δ y hy') = (θr - α) - δ y hy' by ring]; nlinarith [hall y hy']
    rw [hcos_iff]; constructor
    · intro hall
      obtain ⟨m, hm0, hm1⟩ := exists_shift_mem_Ioc (θr - α) (-Real.pi)
      set t := (θr - α) + (m : ℝ) * (2 * Real.pi)
      have hmem : ∀ (q' : UnitSphere2) (hq' : q' ∈ Q.erase q),
          t ∈ Set.Icc (δ q' hq' / 2 - Real.pi) (δ q' hq' / 2) := fun q' hq' ↦ by
        rw [← cos_sub_le_cos_iff_mem_Icc (hδ_mem q' hq').1 (hδ_mem q' hq').2
            (le_of_lt hm0) (by linarith),
          show t - δ q' hq' = ((θr - α) - δ q' hq') + (m : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
        exact hall q' hq'
      have hLle : L ≤ t := (Finset.sup'_le_iff _ _).mpr fun q' hq' ↦ by
        simpa [hq'] using (hmem q' hq').1
      have hRge : t ≤ R := (Finset.le_inf'_iff _ _).mpr fun q' hq' ↦ by
        simpa [hq'] using (hmem q' hq').2
      exact ⟨m, by linarith, by linarith⟩
    · rintro ⟨m, hlo, hhi⟩ q' hq'
      set t := (θr - α) + (m : ℝ) * (2 * Real.pi)
      have hcos := (cos_sub_le_cos_iff_mem_Icc (t := t) (hδ_mem q' hq').1 (hδ_mem q' hq').2
        (by linarith) (by linarith)).mpr ⟨by linarith [hL_ge q' hq'], by linarith [hR_le q' hq']⟩
      rwa [show t - δ q' hq' = ((θr - α) - δ q' hq') + (m : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi] at hcos
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ1
    refine ⟨0, N, le_refl N, fun r ↦ ?_⟩
    rw [cyclicBlock_full]; simp only [Finset.mem_univ, iff_true]
    rw [Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hq]; intro y hy
    by_cases hyq : y = q
    · rw [hyq]
    · exact absurd (hQ1 ▸ Finset.mem_erase.mpr ⟨hyq, hy⟩) (Finset.notMem_empty y)

private lemma voronoi_arc_optimal {k : ℕ} (hk : 2 ≤ k) (α : Fin k ↪o ℝ)
    (h0 : ∀ i, 0 ≤ α i) (h2 : ∀ i, α i < 2 * Real.pi) (i : Fin k)
    (prev next : ℝ)
    (hprev : prev = if h : 0 < (i : ℕ) then α ⟨(i : ℕ) - 1, by omega⟩
      else α ⟨k - 1, by omega⟩ - 2 * Real.pi)
    (hnext : next = if h : (i : ℕ) + 1 < k then α ⟨(i : ℕ) + 1, h⟩
      else α ⟨0, by omega⟩ + 2 * Real.pi)
    {x : ℝ} (hxL : (prev + α i) / 2 ≤ x) (hxR : x ≤ (α i + next) / 2)
    (j : Fin k) :
    circleDist x (α i) ≤ circleDist x (α j) := by
  obtain ⟨m, hm0, hm1⟩ := exists_shift_mem_Ioc (α j - x) (-Real.pi)
  set β : ℝ := α j + (m : ℝ) * (2 * Real.pi)
  have hcd_j : circleDist x (α j) = |x - β| := by
    rw [← circleDist_add_int_mul_two_pi_right x (α j) m]
    exact circleDist_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩)
  have htrich : β = α i ∨ β ≤ prev ∨ next ≤ β := by
    by_cases hm0' : m = 0
    · rw [show β = α j by simp [β, hm0']]
      rcases lt_trichotomy j i with hji | rfl | hij
      · right; left; have hi0 : 0 < (i : ℕ) := by omega
        rw [hprev]; simp only [hi0, ↓reduceDIte]
        exact α.monotone (show j ≤ ⟨(i : ℕ) - 1, by omega⟩ from by
          change (j : ℕ) ≤ (i : ℕ) - 1; omega)
      · exact Or.inl rfl
      · right; right; have hi1 : (i : ℕ) + 1 < k := by omega
        rw [hnext]; simp only [hi1, ↓reduceDIte]
        exact α.monotone (show ⟨(i : ℕ) + 1, hi1⟩ ≤ j from by
          change (i : ℕ) + 1 ≤ (j : ℕ); omega)
    · by_cases hmpos : 0 < m
      · right; right; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
        rw [hnext]; split_ifs with hi1
        · nlinarith [h2 ⟨(i : ℕ) + 1, hi1⟩, h0 j, Real.pi_pos]
        · nlinarith [α.monotone (show (⟨0, by omega⟩ : Fin k) ≤ j from Nat.zero_le (j : ℕ)),
            Real.pi_pos]
      · right; left; have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        rw [hprev]; split_ifs with hi0
        · nlinarith [h0 ⟨(i : ℕ) - 1, by omega⟩, h2 j, Real.pi_pos]
        · have := α.monotone (show j ≤ ⟨k - 1, by omega⟩ from by change (j : ℕ) ≤ k - 1; omega)
          nlinarith [Real.pi_pos]
  have habs_le : |x - α i| ≤ |x - β| := by
    rcases htrich with hEq | hle | hge
    · rw [hEq]
    · have hpa : prev < α i := by
        rw [hprev]; split_ifs with hi0
        · exact α.strictMono (show (⟨(i : ℕ) - 1, by omega⟩ : Fin k) < i from by
            change (i : ℕ) - 1 < (i : ℕ); omega)
        · linarith [h0 i, h2 ⟨k - 1, by omega⟩]
      rw [abs_of_nonneg (by linarith : 0 ≤ x - β), abs_le]; constructor <;> linarith
    · have han : α i < next := by
        rw [hnext]; split_ifs with hi1
        · exact α.strictMono (show i < (⟨(i : ℕ) + 1, hi1⟩ : Fin k) from by
            change (i : ℕ) < (i : ℕ) + 1; omega)
        · linarith [h0 ⟨0, by omega⟩, h2 i]
      rw [abs_sub_comm x β, abs_of_nonneg (by linarith : 0 ≤ β - x), abs_le]
      constructor <;> linarith
  exact le_trans (circleDist_le_abs x (α i)) (hcd_j ▸ habs_le)

/-- Voronoi Contiguity Partition Theorem (`lem:block` part (d)): for any nonempty codebook
`Q ⊆ smallCircle φ₀` (`φ₀ ∈ [0, π/2)`) and uniform `N`-point sample (`0 < N`), `Fin N` admits
a partition into `m` (`1 ≤ m ≤ Q.card`) pairwise disjoint nonempty cyclic contiguous blocks
with codepoint representatives `spherePoint φ₀ (θ i) ∈ Q` achieving exact `discreteDistortion`. -/
theorem exists_cyclicBlock_partition_discreteDistortion
    {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N : ℕ} (hN : 0 < N) {Q : Finset UnitSphere2}
    (hQ : Q.Nonempty) (hsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀) :
    ∃ (m : ℕ) (start len : Fin m → ℕ) (θ : Fin m → ℝ),
      1 ≤ m ∧ m ≤ Q.card ∧
      (∀ i, 1 ≤ len i) ∧ (∑ i, len i = N) ∧
      (∀ i j, i ≠ j → Disjoint (cyclicBlock N (start i) (len i) hN)
        (cyclicBlock N (start j) (len j) hN)) ∧
      (Finset.univ.biUnion (fun i : Fin m ↦ cyclicBlock N (start i) (len i) hN) =
        Finset.univ) ∧
      (∀ i, spherePoint φ₀ (θ i) ∈ Q) ∧
      discreteDistortion (smallCircleSample φ₀ N) Q =
        (1 / (N : ℝ)) * ∑ i : Fin m, ∑ j : Fin (len i),
          sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 := by
  classical
  choose ang hang_mem hang_eq using fun (q : UnitSphere2) (hq : q ∈ Q) ↦ exists_angle_Ico (hsub hq)
  set A : Finset ℝ := Q.attach.image (fun x ↦ ang x.1 x.2)
  have hA_card : A.card = Q.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro x _ y _ heq; dsimp only at heq
    exact Subtype.ext (by rw [← hang_eq x.1 x.2, ← hang_eq y.1 y.2, heq])
  set k : ℕ := Q.card; have hk_pos : 1 ≤ k := Finset.card_pos.mpr hQ
  set α : Fin k ↪o ℝ := A.orderEmbOfFin hA_card
  have hα_range : ∀ i : Fin k, α i ∈ Set.Ico 0 (2 * Real.pi) := fun i ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem A hA_card i)
    rw [← hx]; exact hang_mem x.1 x.2
  have hα_inQ : ∀ i : Fin k, spherePoint φ₀ (α i) ∈ Q := fun i ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem A hA_card i)
    rw [← hx, hang_eq x.1 x.2]; exact x.2
  have hQ_surj : ∀ q ∈ Q, ∃ j : Fin k, spherePoint φ₀ (α j) = q := fun q hq ↦ by
    have hrng : ang q hq ∈ Set.range α := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
    rcases hrng with ⟨j, hj⟩; exact ⟨j, by rw [hj, hang_eq q hq]⟩
  by_cases hk1 : k = 1
  · refine ⟨1, fun _ ↦ 0, fun _ ↦ N, fun _ ↦ α ⟨0, by omega⟩, le_refl 1, hk_pos,
      fun _ ↦ hN, by simp, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by simp [cyclicBlock_full], fun _ ↦ hα_inQ _, ?_⟩
    rw [discreteDistortion_def]; congr 1; simp only [Fin.sum_univ_one, Nat.zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
    obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (smallCircleSample φ₀ N r)
    obtain ⟨j, rfl⟩ := hQ_surj q hq
    rw [show j = ⟨0, by omega⟩ from Fin.ext (by omega),
      smallCircleSample_def, sphericalDist_spherePoint_same_lat] at hEq
    rw [smallCircleSample_def]; exact hEq.symm
  · have hk2 : 2 ≤ k := by omega
    let prev : Fin k → ℝ := fun i ↦
      if h : 0 < (i : ℕ) then α ⟨(i : ℕ) - 1, by omega⟩ else α ⟨k - 1, by omega⟩ - 2 * Real.pi
    let next : Fin k → ℝ := fun i ↦
      if h : (i : ℕ) + 1 < k then α ⟨(i : ℕ) + 1, h⟩ else α ⟨0, by omega⟩ + 2 * Real.pi
    let L : Fin k → ℝ := fun i ↦ (prev i + α i) / 2
    let R : Fin k → ℝ := fun i ↦ (α i + next i) / 2
    have hLR_adj : ∀ (i : Fin k) (hi : (i : ℕ) + 1 < k), R i = L ⟨(i : ℕ) + 1, hi⟩ :=
      fun i hi ↦ by
        simp only [R, L, next, prev, hi, show 0 < (i : ℕ) + 1 by omega, ↓reduceDIte,
          Nat.add_sub_cancel]
    have hR_last : R ⟨k - 1, by omega⟩ = L ⟨0, by omega⟩ + 2 * Real.pi := by
      simp only [R, L, next, prev, show ¬ (k - 1) + 1 < k by omega, show ¬ 0 < (0 : ℕ) by omega,
        ↓reduceDIte]; ring
    have hL_lt_R : ∀ i : Fin k, L i < R i := fun i ↦ by
      have hpa : prev i < α i := by
        simp only [prev]; split_ifs with hi0
        · exact α.strictMono (show (⟨(i : ℕ) - 1, by omega⟩ : Fin k) < i from by
            change (i : ℕ) - 1 < (i : ℕ); omega)
        · linarith [(hα_range i).1, (hα_range ⟨k - 1, by omega⟩).2]
      have han : α i < next i := by
        simp only [next]; split_ifs with hi1
        · exact α.strictMono (show i < (⟨(i : ℕ) + 1, hi1⟩ : Fin k) from by
            change (i : ℕ) < (i : ℕ) + 1; omega)
        · linarith [(hα_range ⟨0, by omega⟩).1, (hα_range i).2]
      simp only [L, R]; linarith
    have hL_mono : Monotone L := fun i j hij ↦ by
      have hind : ∀ d a : ℕ, (ha : a + d < k) → L ⟨a, by omega⟩ ≤ L ⟨a + d, ha⟩ := by
        intro d; induction d with
        | zero => intro a _; exact le_refl _
        | succ d ih =>
          intro a ha
          have had : a + d + 1 < k := by omega
          have hstep : L ⟨a + d, by omega⟩ ≤ L ⟨a + (d + 1), ha⟩ := by
            have hlt := le_of_lt (hL_lt_R ⟨a + d, by omega⟩)
            rw [hLR_adj ⟨a + d, by omega⟩ had] at hlt
            convert hlt using 2
          exact le_trans (ih a (by omega)) hstep
      have hd : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := by
        have : (i : ℕ) ≤ (j : ℕ) := hij; omega
      convert hind ((j : ℕ) - (i : ℕ)) (i : ℕ) (by omega) using 2; exact Fin.ext hd.symm
    have hR_le_end : ∀ i : Fin k, R i ≤ L ⟨0, by omega⟩ + 2 * Real.pi := fun i ↦ by
      by_cases hi : (i : ℕ) + 1 < k
      · rw [hLR_adj i hi]
        have := hL_mono (show (⟨(i : ℕ) + 1, hi⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from by
          change (i : ℕ) + 1 ≤ k - 1; omega)
        linarith [hL_lt_R ⟨k - 1, by omega⟩, hR_last]
      · have := i.is_lt
        rw [show i = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega), hR_last]
    have hL_ge_start : ∀ i : Fin k, L ⟨0, by omega⟩ ≤ L i := fun i ↦ hL_mono (Nat.zero_le _)
    have hR_le_L : ∀ {a b : Fin k}, a < b → R a ≤ L b := fun {a b} hab ↦ by
      have ha1 : (a : ℕ) + 1 < k := by omega
      rw [hLR_adj a ha1]
      exact hL_mono (show (⟨(a : ℕ) + 1, ha1⟩ : Fin k) ≤ b from by
        change (a : ℕ) + 1 ≤ (b : ℕ); omega)
    choose startRaw lenRaw hlenRaw_le hC_mem' using fun i : Fin k ↦
      sample_Ico_eq_cyclicBlock hN (L := L i) (R := R i) (by linarith [hL_ge_start i, hR_le_end i])
    let C : Fin k → Finset (Fin N) := fun i ↦ cyclicBlock N (startRaw i) (lenRaw i) hN
    have hC_mem : ∀ (i : Fin k) (r : Fin N), r ∈ C i ↔
        ∃ m : ℤ, L i ≤ 2 * Real.pi * (r : ℝ) / (N : ℝ) + (m : ℝ) * (2 * Real.pi) ∧
          2 * Real.pi * (r : ℝ) / (N : ℝ) + (m : ℝ) * (2 * Real.pi) < R i :=
      fun i r ↦ (hC_mem' i r).symm
    have hC_disj : ∀ i j : Fin k, i ≠ j → Disjoint (C i) (C j) := fun i j hij ↦ by
      rw [Finset.disjoint_left]; intro r hri hrj
      obtain ⟨mi, hmi0, hmi1⟩ := (hC_mem i r).mp hri
      obtain ⟨mj, hmj0, hmj1⟩ := (hC_mem j r).mp hrj
      set xi := 2 * Real.pi * (r : ℝ) / (N : ℝ) + (mi : ℝ) * (2 * Real.pi)
      set xj := 2 * Real.pi * (r : ℝ) / (N : ℝ) + (mj : ℝ) * (2 * Real.pi)
      have hm_eq : mi = mj := by
        have hdiff : ((mi - mj : ℤ) : ℝ) * (2 * Real.pi) = xi - xj := by
          push_cast; simp only [xi, xj]; ring
        have h2pi : 0 < 2 * Real.pi := by positivity
        have h1 : mi - mj < 1 := by exact_mod_cast (show ((mi - mj : ℤ) : ℝ) < 1 by
          nlinarith [hL_ge_start i, hR_le_end i, hL_ge_start j, hR_le_end j])
        have h2 : -1 < mi - mj := by exact_mod_cast (show (-1 : ℝ) < ((mi - mj : ℤ) : ℝ) by
          nlinarith [hL_ge_start i, hR_le_end i, hL_ge_start j, hR_le_end j])
        omega
      have hx_eq : xi = xj := by simp only [xi, xj, hm_eq]
      rcases lt_or_gt_of_ne hij with hlt | hgt <;> [linarith [hR_le_L hlt]; linarith [hR_le_L hgt]]
    have hC_cover : Finset.univ.biUnion C = Finset.univ := by
      ext r; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      obtain ⟨m, hm0, hm1⟩ :=
        exists_shift_mem_Ico (2 * Real.pi * (r : ℝ) / (N : ℝ)) (L ⟨0, by omega⟩)
      set x := 2 * Real.pi * (r : ℝ) / (N : ℝ) + (m : ℝ) * (2 * Real.pi)
      set S := Finset.univ.filter (fun i : Fin k ↦ L i ≤ x)
      have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩⟩
      set i₀ := S.max' hS_ne
      have hx_lt : x < R i₀ := by
        by_cases hi1 : (i₀ : ℕ) + 1 < k
        · rw [hLR_adj i₀ hi1]; by_contra hnot; push Not at hnot
          have hle := Finset.le_max' S ⟨(i₀ : ℕ) + 1, hi1⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
          change (i₀ : ℕ) + 1 ≤ (i₀ : ℕ) at hle; omega
        · have := i₀.is_lt
          rw [show i₀ = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega), hR_last]; exact hm1
      exact ⟨i₀, (hC_mem i₀ r).mpr ⟨m, (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, hx_lt⟩⟩
    have hC_opt : ∀ (i : Fin k) (r : Fin N), r ∈ C i →
        Metric.sphereSetDist Q (smallCircleSample φ₀ N r) =
          sigma φ₀ (2 * Real.pi * (r : ℝ) / (N : ℝ) - α i) := fun i r hr ↦ by
      obtain ⟨m, hm0, hm1⟩ := (hC_mem i r).mp hr
      set θr := 2 * Real.pi * (r : ℝ) / (N : ℝ)
      have hle := Metric.sphereSetDist_le (hα_inQ i) (smallCircleSample φ₀ N r)
      rw [smallCircleSample_def, sphericalDist_spherePoint_same_lat] at hle
      obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (smallCircleSample φ₀ N r)
      obtain ⟨j, rfl⟩ := hQ_surj q hq
      rw [smallCircleSample_def, sphericalDist_spherePoint_same_lat] at hEq
      have hcd : circleDist θr (α i) ≤ circleDist θr (α j) := by
        simpa [circleDist_add_int_mul_two_pi_left] using voronoi_arc_optimal hk2 α
          (fun t ↦ (hα_range t).1) (fun t ↦ (hα_range t).2) i (prev i) (next i)
          rfl rfl hm0 (le_of_lt hm1) j
      have hsig := (sigma_le_sigma_iff h0 hπ θr (α i) θr (α j)).mpr hcd
      rw [smallCircleSample_def]; linarith
    set I : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 0 < lenRaw i)
    set m : ℕ := I.card; set emb : Fin m ↪o Fin k := I.orderEmbOfFin rfl
    have hemb_mem : ∀ t : Fin m, emb t ∈ I := fun t ↦ Finset.orderEmbOfFin_mem I rfl t
    have hI_cover : Finset.univ.biUnion (fun t : Fin m ↦ C (emb t)) = Finset.univ := by
      rw [← hC_cover]; ext r; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨t, hr⟩ ↦ ⟨emb t, hr⟩, fun ⟨i, hr⟩ ↦ ?_⟩
      have hi_mem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra h0len
        simp [C, show lenRaw i = 0 by omega] at hr⟩
      have hrng : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi_mem
      rcases hrng with ⟨t, rfl⟩; exact ⟨t, hr⟩
    have hcard_sum : ∑ t : Fin m, lenRaw (emb t) = N := by
      have h1 := Finset.card_biUnion (s := (Finset.univ : Finset (Fin m)))
        (t := fun t ↦ C (emb t)) fun t₁ _ t₂ _ hne ↦
          hC_disj (emb t₁) (emb t₂) (fun h ↦ hne (emb.injective h))
      rw [hI_cover, Finset.card_univ, Fintype.card_fin,
        Finset.sum_congr rfl fun t _ ↦ card_cyclicBlock hN (hlenRaw_le (emb t))] at h1
      exact h1.symm
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : N = 0 := by
        rw [← hcard_sum]; exact Finset.sum_eq_zero fun t _ ↦ by have := t.is_lt; omega
      omega
    refine ⟨m, fun t ↦ startRaw (emb t), fun t ↦ lenRaw (emb t), fun t ↦ α (emb t),
      hm_pos, le_trans (Finset.card_le_univ I) (by simp [k]),
      fun t ↦ (Finset.mem_filter.mp (hemb_mem t)).2, hcard_sum,
      fun t₁ t₂ hne ↦ hC_disj (emb t₁) (emb t₂) (fun h ↦ hne (emb.injective h)),
      hI_cover, fun t ↦ hα_inQ (emb t), ?_⟩
    rw [discreteDistortion_def]; congr 1
    conv_lhs => rw [← hI_cover]
    rw [Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦
      hC_disj (emb t₁) (emb t₂) (fun h ↦ hne (emb.injective h))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_congr rfl (fun r hr ↦ by rw [hC_opt (emb t) r hr]),
      sum_cyclicBlock hN (hlenRaw_le (emb t))]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only; rw [sigma_sample_mod φ₀ hN]

/-- Midpoint codebook upper bound for any disjoint partition of `Fin N` into `m ≤ n` cyclic
contiguous blocks (`1 ≤ m`). -/
theorem discreteDistortion_midpointCodebook_le
    (φ₀ : ℝ) {N m n : ℕ} (hN : 0 < N) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (start len : Fin m → ℕ) (hlen : ∀ i, len i ≤ N)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cyclicBlock N (start i) (len i) hN)
      (cyclicBlock N (start j) (len j) hN))
    (hcover : Finset.univ.biUnion (fun i : Fin m ↦ cyclicBlock N (start i) (len i) hN) =
      Finset.univ) :
    let θ : Fin m → ℝ := fun i ↦
      ((start i : ℝ) + ((len i : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))
    let Q : Finset UnitSphere2 := Finset.univ.image (fun i : Fin m ↦ spherePoint φ₀ (θ i))
    Q.Nonempty ∧ Q.card ≤ n ∧ (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ ∧
      discreteDistortion (smallCircleSample φ₀ N) Q ≤
        (1 / (N : ℝ)) * ∑ i : Fin m, smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (len i) := by
  classical
  intro θ Q
  refine ⟨⟨spherePoint φ₀ (θ ⟨0, by omega⟩),
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩,
    le_trans Finset.card_image_le (by simpa using hmn),
    fun p hp ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨i, _, rfl⟩
      exact spherePoint_mem_smallCircle φ₀ (θ i), ?_⟩
  rw [discreteDistortion_def]; gcongr
  conv_lhs => rw [← hcover]
  rw [Finset.sum_biUnion fun i _ j _ hij ↦ hdisj i j hij]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sum_cyclicBlock hN (hlen i), smallCircleBlockDist_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hmemQ : spherePoint φ₀ (θ i) ∈ Q :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hle := Metric.sphereSetDist_le hmemQ
    (smallCircleSample φ₀ N ⟨(start i + (j : ℕ)) % N, Nat.mod_lt _ hN⟩)
  have hnn := Metric.sphereSetDist_nonneg Q
    (smallCircleSample φ₀ N ⟨(start i + (j : ℕ)) % N, Nat.mod_lt _ hN⟩)
  rw [smallCircleSample_def, sphericalDist_spherePoint_same_lat] at hle; dsimp only at hle
  rw [sigma_sample_mod φ₀ hN (start i + (j : ℕ)),
    show 2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i =
      ((j : ℝ) - ((len i : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) by
      simp only [θ, Nat.cast_add]; ring] at hle
  rw [smallCircleSample_def] at hnn ⊢; nlinarith

/-- Existence of an admissible small-circle codebook of cardinality `≤ n` achieving distortion
at most `(1 / N) ∑ i, smallCircleBlockDist φ₀ (2π / N) (len i)` for any sequence of `m` block
lengths (`1 ≤ m ≤ n`) summing to `N`. -/
theorem exists_codebook_le_sum_smallCircleBlockDist
    (φ₀ : ℝ) {N m n : ℕ} (hN : 0 < N) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (len : Fin m → ℕ) (hsum : ∑ i, len i = N) :
    ∃ Q : Finset UnitSphere2,
      Q.Nonempty ∧ Q.card ≤ n ∧ (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ ∧
      discreteDistortion (smallCircleSample φ₀ N) Q ≤
        (1 / (N : ℝ)) * ∑ i : Fin m, smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (len i) := by
  let start : Fin m → ℕ := fun i ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r < i), len r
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
  have hlen_le : ∀ i, len i ≤ N := fun i ↦ by have := hstart_add i; omega
  have hdisj : ∀ i j, i ≠ j → Disjoint (cyclicBlock N (start i) (len i) hN)
      (cyclicBlock N (start j) (len j) hN) := fun i j hij ↦ by
    rw [Finset.disjoint_left]; intro r hri hrj
    obtain ⟨ji, hji, hei⟩ := mem_cyclicBlock.mp hri
    obtain ⟨jj, hjj, hej⟩ := mem_cyclicBlock.mp hrj
    rw [Nat.mod_eq_of_lt (by have := hstart_add i; omega)] at hei
    rw [Nat.mod_eq_of_lt (by have := hstart_add j; omega)] at hej
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> [have := hstart_le hlt; have := hstart_le hgt] <;>
      omega
  have hcover : Finset.univ.biUnion (fun i : Fin m ↦ cyclicBlock N (start i) (len i) hN) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij, Fintype.card_fin,
      Finset.sum_congr rfl fun i _ ↦ card_cyclicBlock hN (hlen_le i), hsum]
  exact ⟨_, discreteDistortion_midpointCodebook_le φ₀ hN hm1 hmn start len hlen_le hdisj hcover⟩

/-! ### Section 5: Discrete Second-Difference Identity and Entrywise Lattice Dominance -/

/-- Block distortion cost for an angular loss `g` at spacing `Δ`, block size `s`, and midpoint
shift `u`. -/
def blockShiftCost (g : ℝ → ℝ) (Δ : ℝ) (s : ℕ) (u : ℝ) : ℝ :=
  ∑ j : Fin s, g (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u)

lemma blockShiftCost_def (g : ℝ → ℝ) (Δ : ℝ) (s : ℕ) (u : ℝ) :
    blockShiftCost g Δ s u = ∑ j : Fin s, g (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u) := by rfl

@[simp]
theorem blockShiftCost_zero (g : ℝ → ℝ) (Δ u : ℝ) : blockShiftCost g Δ 0 u = 0 := by
  simp [blockShiftCost_def]

/-- `smallCircleBlockDist` coincides with `blockShiftCost` at shift `0` for `t ↦ sigma φ₀ t ^ 2`. -/
theorem smallCircleBlockDist_eq_blockShiftCost (φ₀ Δ : ℝ) (s : ℕ) :
    smallCircleBlockDist φ₀ Δ s = blockShiftCost (fun t ↦ sigma φ₀ t ^ 2) Δ s 0 := by
  rw [smallCircleBlockDist_def, blockShiftCost_def]
  exact Finset.sum_congr rfl fun j _ ↦ by ring_nf

/-- For any even loss `g`, `blockShiftCost g Δ s` is an even function of the shift `u`. -/
theorem blockShiftCost_neg {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x) (Δ : ℝ) (s : ℕ) (u : ℝ) :
    blockShiftCost g Δ s (-u) = blockShiftCost g Δ s u := by
  rw [blockShiftCost_def, blockShiftCost_def]
  refine Finset.sum_nbij (fun j : Fin s ↦ ⟨s - 1 - (j : ℕ), by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    (fun b _ ↦ ⟨⟨s - 1 - (b : ℕ), by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      Fin.ext (by dsimp; omega)⟩) fun j _ ↦ ?_
  dsimp only; have hj := j.is_lt
  have hsub : ((s - 1 - (j : ℕ) : ℕ) : ℝ) = (s : ℝ) - 1 - (j : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub, show (((s : ℝ) - 1 - (j : ℝ)) - ((s : ℝ) - 1) / 2) * Δ - u =
    -((((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ - -u)) by ring, heven]

/-- Discrete second-difference identity for any even angular loss `g`:
`F(s + 1, 0) - 2 F(s, 0) + F(s - 1, 0) = 2 (F(s, Δ / 2) - F(s, 0))`. -/
theorem blockShiftCost_second_diff {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x) (Δ : ℝ) {s : ℕ}
    (hs : 1 ≤ s) :
    blockShiftCost g Δ (s + 1) 0 - 2 * blockShiftCost g Δ s 0 + blockShiftCost g Δ (s - 1) 0 =
      2 * (blockShiftCost g Δ s (Δ / 2) - blockShiftCost g Δ s 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hA : blockShiftCost g Δ (m + 1) (Δ / 2) =
      g (((m : ℝ) + 1) / 2 * Δ) + blockShiftCost g Δ m 0 := by
    rw [blockShiftCost_def, blockShiftCost_def, Fin.sum_univ_succ]; congr 1
    · simp only [Fin.val_zero]; push_cast
      rw [show ((0 : ℝ) - ((m : ℝ) + 1 - 1) / 2) * Δ - Δ / 2 = -(((m : ℝ) + 1) / 2 * Δ) by ring,
        heven]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_succ]; push_cast; congr 1; ring
  have hB : blockShiftCost g Δ (m + 1 + 1) 0 =
      2 * g (((m : ℝ) + 1) / 2 * Δ) + blockShiftCost g Δ m 0 := by
    rw [blockShiftCost_def, blockShiftCost_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : g ((((0 : Fin (m + 1 + 1)) : ℝ) - (((m + 1 + 1 : ℕ) : ℝ) - 1) / 2) * Δ - 0) =
        g (((m : ℝ) + 1) / 2 * Δ) := by
      simp only [Fin.val_zero]; push_cast
      rw [show ((0 : ℝ) - ((m : ℝ) + 1 + 1 - 1) / 2) * Δ - 0 = -(((m : ℝ) + 1) / 2 * Δ) by ring,
        heven]
    have hlast : g (((((Fin.last m).succ : Fin (m + 1 + 1)) : ℝ) -
        (((m + 1 + 1 : ℕ) : ℝ) - 1) / 2) * Δ - 0) = g (((m : ℝ) + 1) / 2 * Δ) := by
      simp only [Fin.val_succ, Fin.val_last]; push_cast; congr 1; ring
    have hmid : ∑ j : Fin m, g ((((j.castSucc.succ : Fin (m + 1 + 1)) : ℝ) -
          (((m + 1 + 1 : ℕ) : ℝ) - 1) / 2) * Δ - 0) =
        ∑ j : Fin m, g (((j : ℝ) - ((m : ℝ) - 1) / 2) * Δ - 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; congr 1; ring
    rw [h0, hlast, hmid]; ring
  linarith

private lemma periodic_add_int {g : ℝ → ℝ} (hper : ∀ x, g (x + 2 * Real.pi) = g x)
    (x : ℝ) (m : ℤ) : g (x + (m : ℝ) * (2 * Real.pi)) = g x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_natCast] at ih
    rw [show x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      (x + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hper, ih]
  | pred n ih =>
    have hsub : ∀ y, g (y - 2 * Real.pi) = g y := fun y ↦ by
      simpa using (hper (y - 2 * Real.pi)).symm
    rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
      (x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi by push_cast; ring, hsub, ih]

private lemma periodic_even_eq_circleDist {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x)
    (hper : ∀ x, g (x + 2 * Real.pi) = g x) (x : ℝ) : g x = g (circleDist x 0) := by
  obtain ⟨m, hm0, hm1⟩ := exists_shift_mem_Ioc x (-Real.pi)
  set y := x + (m : ℝ) * (2 * Real.pi)
  have hcd : circleDist x 0 = |y| := by
    rw [← circleDist_add_int_mul_two_pi_left x 0 m]
    simpa [y] using circleDist_eq_abs (a := y) (b := 0)
      (by rw [sub_zero, abs_le]; exact ⟨by linarith, by linarith⟩)
  rw [hcd, ← periodic_add_int hper x m]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, heven]

private def cyclicShift (N : ℕ) (hN : 0 < N) (k : ℤ) (r : Fin N) : Fin N :=
  ⟨(((r : ℤ) - k) % (N : ℤ)).toNat, by
    have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    have := Int.emod_nonneg ((r : ℤ) - k) (ne_of_gt hNpos)
    have := Int.emod_lt_of_pos ((r : ℤ) - k) hNpos; omega⟩

private lemma cyclicShift_injective (N : ℕ) (hN : 0 < N) (k : ℤ) :
    Function.Injective (cyclicShift N hN k) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  intro r₁ r₂ h
  have hval : ((cyclicShift N hN k r₁ : ℕ) : ℤ) = ((cyclicShift N hN k r₂ : ℕ) : ℤ) :=
    congr_arg (fun x : Fin N ↦ (x : ℤ)) h
  simp only [cyclicShift, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hNpos))] at hval
  have hmod : ∀ r : Fin N, (((r : ℤ) - k) % (N : ℤ) + k) % (N : ℤ) = (r : ℤ) := fun r ↦ by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.is_lt)]
  exact Fin.ext (by exact_mod_cast (show (r₁ : ℤ) = (r₂ : ℤ) by rw [← hmod r₁, hval, hmod r₂]))

private lemma blockShiftCost_shift_sdiff {g : ℝ → ℝ} (hper : ∀ x, g (x + 2 * Real.pi) = g x)
    {N s : ℕ} (hN : 0 < N) (hsN : s ≤ N) (u : ℝ) (k : ℤ) :
    let Δ := 2 * Real.pi / (N : ℝ)
    let f : Fin N → ℝ := fun r ↦ g (((r : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u)
    let A : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ (r : ℕ) < s)
    let B : Finset (Fin N) := A.image (cyclicShift N hN k)
    (A \ B).card = (B \ A).card ∧
      blockShiftCost g Δ s ((k : ℝ) * Δ + u) - blockShiftCost g Δ s u =
        ∑ r ∈ B \ A, f r - ∑ r ∈ A \ B, f r := by
  intro Δ f A B
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardB : B.card = A.card := Finset.card_image_of_injective A (cyclicShift_injective N hN k)
  have hcardA' : (A \ B).card + (A ∩ B).card = A.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hcardB' : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm A B, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hbij : ∀ F : Fin N → ℝ,
      ∑ j : Fin s, F ⟨j.val, lt_of_lt_of_le j.is_lt hsN⟩ = ∑ r ∈ A, F r := fun F ↦
    Finset.sum_nbij (fun j : Fin s ↦ ⟨j.val, lt_of_lt_of_le j.is_lt hsN⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.is_lt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  have hsumA : blockShiftCost g Δ s u = ∑ r ∈ A, f r := by rw [blockShiftCost_def, hbij f]
  have hsumB : blockShiftCost g Δ s ((k : ℝ) * Δ + u) = ∑ r ∈ B, f r := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ cyclicShift_injective N hN k h),
      ← hbij (fun r ↦ f (cyclicShift N hN k r)), blockShiftCost_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let q : ℤ := ((j : ℤ) - k) / (N : ℤ)
    have hdiv : ((cyclicShift N hN k ⟨j.val, lt_of_lt_of_le j.is_lt hsN⟩ : ℕ) : ℤ) =
        (j : ℤ) - k - (N : ℤ) * q := by
      have h1 : (N : ℤ) * q + ((j : ℤ) - k) % (N : ℤ) = (j : ℤ) - k :=
        Int.mul_ediv_add_emod ((j : ℤ) - k) (N : ℤ)
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg ((j : ℤ) - k) (ne_of_gt hNpos))
      change ((((j : ℤ) - k) % (N : ℤ)).toNat : ℤ) = _; omega
    have hcast : ((cyclicShift N hN k ⟨j.val, lt_of_lt_of_le j.is_lt hsN⟩ : ℕ) : ℝ) =
        (j : ℝ) - (k : ℝ) - (N : ℝ) * (q : ℝ) := by exact_mod_cast hdiv
    dsimp only [f]
    rw [hcast, show (((j : ℝ) - (k : ℝ) - (N : ℝ) * (q : ℝ)) - ((s : ℝ) - 1) / 2) * Δ - u =
        (((j : ℝ) - ((s : ℝ) - 1) / 2) * Δ - ((k : ℝ) * Δ + u)) +
          ((-q : ℤ) : ℝ) * (2 * Real.pi) by
        simp only [Δ, Int.cast_neg]; field_simp [hN0]; ring,
      periodic_add_int hper]
  have hsA : ∑ r ∈ A \ B, f r + ∑ r ∈ A ∩ B, f r = ∑ r ∈ A, f r := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hsB : ∑ r ∈ B \ A, f r + ∑ r ∈ A ∩ B, f r = ∑ r ∈ B, f r := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  exact ⟨by omega, by linarith⟩

private lemma circleDist_eq_min_two_pi {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2 * Real.pi) :
    circleDist x 0 = min x (2 * Real.pi - x) := by
  rcases le_or_gt x Real.pi with hle | hgt
  · rw [circleDist_eq_abs (by rw [sub_zero, abs_le]; exact ⟨by linarith, hle⟩),
      sub_zero, abs_of_nonneg h0, min_eq_left (by linarith)]
  · rw [← circleDist_add_int_mul_two_pi_left x 0 (-1),
      circleDist_eq_abs (by push_cast; rw [sub_zero, abs_le]; exact ⟨by linarith, by linarith⟩)]
    push_cast; rw [sub_zero, abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring

private lemma circleDist_zero_bounds_le {N s : ℕ} (hN : 0 < N) {u : ℝ}
    (huL : -(2 * Real.pi / (N : ℝ)) / 2 ≤ u) (huR : u ≤ (2 * Real.pi / (N : ℝ)) / 2) (r : Fin N) :
    let Δ := 2 * Real.pi / (N : ℝ); let x := ((r : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u
    let T := (s : ℝ) / 2 * Δ
    ((r : ℕ) < s → circleDist x 0 ≤ T) ∧ (s ≤ (r : ℕ) → T ≤ circleDist x 0) := by
  intro Δ x T; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hΔpos : 0 < Δ := div_pos (by positivity) hNpos
  have hNΔ : (N : ℝ) * Δ = 2 * Real.pi := by simp only [Δ]; field_simp [ne_of_gt hNpos]
  have hT0 : 0 ≤ T := by positivity
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · have : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hr
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    exact le_trans (by simpa using circleDist_le_abs x 0)
      (abs_le.mpr ⟨by dsimp only [x, T]; nlinarith, by dsimp only [x, T]; nlinarith⟩)
  · have : (s : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    have : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast r.is_lt
    have hlo : T ≤ x := by dsimp only [x, T]; nlinarith
    have hhi : x ≤ 2 * Real.pi - T := by dsimp only [x, T]; nlinarith
    rw [circleDist_eq_min_two_pi (by linarith) (by linarith)]; exact le_min hlo (by linarith)

private lemma circleDist_zero_bounds_lt {N s : ℕ} (hN : 0 < N) {u : ℝ}
    (huL : -(2 * Real.pi / (N : ℝ)) / 2 < u) (huR : u < (2 * Real.pi / (N : ℝ)) / 2) (r : Fin N) :
    let Δ := 2 * Real.pi / (N : ℝ); let x := ((r : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u
    let T := (s : ℝ) / 2 * Δ
    ((r : ℕ) < s → circleDist x 0 < T) ∧ (s ≤ (r : ℕ) → T < circleDist x 0) := by
  intro Δ x T; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hΔpos : 0 < Δ := div_pos (by positivity) hNpos
  have hNΔ : (N : ℝ) * Δ = 2 * Real.pi := by simp only [Δ]; field_simp [ne_of_gt hNpos]
  have hT0 : 0 ≤ T := by positivity
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · have : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hr
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    exact lt_of_le_of_lt (by simpa using circleDist_le_abs x 0)
      (abs_lt.mpr ⟨by dsimp only [x, T]; nlinarith, by dsimp only [x, T]; nlinarith⟩)
  · have : (s : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    have : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast r.is_lt
    have hlo : T < x := by dsimp only [x, T]; nlinarith
    have hhi : x < 2 * Real.pi - T := by dsimp only [x, T]; nlinarith
    rw [circleDist_eq_min_two_pi (by linarith) (by linarith)]; exact lt_min hlo (by linarith)

/-- Entrywise lattice dominance: for any `2π`-periodic even `g` monotone on `[0, π]`, shifting a
midpoint `u ∈ [-Δ/2, Δ/2]` by any integer multiple `k Δ` (`Δ = 2π / N`, `s ≤ N`) cannot reduce
`blockShiftCost`. -/
theorem blockShiftCost_le_shift {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x)
    (hper : ∀ x, g (x + 2 * Real.pi) = g x) (hmono : MonotoneOn g (Set.Icc 0 Real.pi))
    {N s : ℕ} (hN : 0 < N) (hsN : s ≤ N) {u : ℝ}
    (huL : -(2 * Real.pi / (N : ℝ)) / 2 ≤ u) (huR : u ≤ (2 * Real.pi / (N : ℝ)) / 2) (k : ℤ) :
    blockShiftCost g (2 * Real.pi / (N : ℝ)) s u ≤
      blockShiftCost g (2 * Real.pi / (N : ℝ)) s ((k : ℝ) * (2 * Real.pi / (N : ℝ)) + u) := by
  let Δ := 2 * Real.pi / (N : ℝ); let T := (s : ℝ) / 2 * Δ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hTmem : T ∈ Set.Icc 0 Real.pi := ⟨by positivity, by
    have hNΔ : (N : ℝ) * Δ = 2 * Real.pi := by simp only [Δ]; field_simp [ne_of_gt hNpos]
    have : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hsN
    have : 0 < Δ := div_pos (by positivity) hNpos; dsimp only [T]; nlinarith⟩
  obtain ⟨hcard, hdiff⟩ := blockShiftCost_shift_sdiff (g := g) hper hN hsN u k
  set f : Fin N → ℝ := fun r ↦ g (((r : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u)
  set A : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ (r : ℕ) < s)
  set B : Finset (Fin N) := A.image (cyclicShift N hN k)
  have hs1 : ∑ r ∈ A \ B, f r ≤ ((A \ B).card : ℝ) * g T :=
    (Finset.sum_le_sum (g := fun _ ↦ g T) fun r hr ↦ by
      dsimp only [f]; conv_lhs => rw [periodic_even_eq_circleDist heven hper]
      exact hmono ⟨circleDist_nonneg _ 0, circleDist_le_pi _ 0⟩ hTmem
        ((circleDist_zero_bounds_le hN huL huR r).1
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2)).trans_eq (by simp)
  have hs2 : ((B \ A).card : ℝ) * g T ≤ ∑ r ∈ B \ A, f r :=
    (by simp : ((B \ A).card : ℝ) * g T = ∑ _r ∈ B \ A, g T).trans_le
      (Finset.sum_le_sum fun r hr ↦ by
        dsimp only [f]; conv_rhs => rw [periodic_even_eq_circleDist heven hper]
        have hnot := (Finset.mem_sdiff.mp hr).2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact hmono hTmem ⟨circleDist_nonneg _ 0, circleDist_le_pi _ 0⟩
          ((circleDist_zero_bounds_le hN huL huR r).2 (by omega)))
  rw [hcard] at hs1; linarith

/-- Strict entrywise lattice dominance: when `g` is strictly increasing on `[0, π]`,
`1 ≤ s < N`, `u ∈ (-Δ/2, Δ/2)`, and `N ∤ k`, shifting by `k Δ` strictly increases
`blockShiftCost`. -/
theorem blockShiftCost_lt_shift {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x)
    (hper : ∀ x, g (x + 2 * Real.pi) = g x) (hmono : StrictMonoOn g (Set.Icc 0 Real.pi))
    {N s : ℕ} (hN : 0 < N) (hs1 : 1 ≤ s) (hsN : s < N) {u : ℝ}
    (huL : -(2 * Real.pi / (N : ℝ)) / 2 < u) (huR : u < (2 * Real.pi / (N : ℝ)) / 2)
    {k : ℤ} (hk : ¬ ((N : ℤ) ∣ k)) :
    blockShiftCost g (2 * Real.pi / (N : ℝ)) s u <
      blockShiftCost g (2 * Real.pi / (N : ℝ)) s ((k : ℝ) * (2 * Real.pi / (N : ℝ)) + u) := by
  let Δ := 2 * Real.pi / (N : ℝ); let T := (s : ℝ) / 2 * Δ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNposZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hTmem : T ∈ Set.Icc 0 Real.pi := ⟨by positivity, by
    have hNΔ : (N : ℝ) * Δ = 2 * Real.pi := by simp only [Δ]; field_simp [ne_of_gt hNpos]
    have : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt hsN)
    have : 0 < Δ := div_pos (by positivity) hNpos; dsimp only [T]; nlinarith⟩
  obtain ⟨hcard, hdiff⟩ := blockShiftCost_shift_sdiff (g := g) hper hN (le_of_lt hsN) u k
  set f : Fin N → ℝ := fun r ↦ g (((r : ℝ) - ((s : ℝ) - 1) / 2) * Δ - u)
  set A : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ (r : ℕ) < s)
  set B : Finset (Fin N) := A.image (cyclicShift N hN k)
  have hBA_ne : (B \ A).Nonempty := by
    have hk_mod_ne : k % (N : ℤ) ≠ 0 := fun h0 ↦ hk (Int.dvd_of_emod_eq_zero h0)
    have hk_mod_nn := Int.emod_nonneg k (ne_of_gt hNposZ)
    have hk_mod_lt := Int.emod_lt_of_pos k hNposZ
    set d : ℕ := (k % (N : ℤ)).toNat
    have hd_cast : (d : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg hk_mod_nn
    have hd_lt : d < N := by omega
    set r₀ : Fin N := ⟨min d s - 1, by omega⟩
    have hr₀A : r₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [r₀]; omega⟩
    refine ⟨cyclicShift N hN k r₀, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hr₀A, ?_⟩⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hmod_eq : ((r₀ : ℤ) - k) % (N : ℤ) = (r₀ : ℤ) - (d : ℤ) + (N : ℤ) := by
      have h1 : ((r₀ : ℤ) - k) % (N : ℤ) = ((r₀ : ℤ) - (d : ℤ) + (N : ℤ)) % (N : ℤ) := by
        rw [Int.sub_emod, ← hd_cast, Int.add_emod, Int.emod_self, add_zero, Int.emod_emod,
          Int.sub_emod, Int.emod_emod,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r₀.is_lt),
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hd_lt)]
      rw [h1]; exact Int.emod_eq_of_lt (by simp only [r₀]; omega) (by simp only [r₀]; omega)
    have hval : ((cyclicShift N hN k r₀ : ℕ) : ℤ) = (r₀ : ℤ) - (d : ℤ) + (N : ℤ) := by
      simp only [cyclicShift, hmod_eq]; exact Int.toNat_of_nonneg (by simp only [r₀]; omega)
    have : (s : ℤ) ≤ (r₀ : ℤ) - (d : ℤ) + (N : ℤ) := by simp only [r₀]; omega
    omega
  have hAB_ne : (A \ B).Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hBA_ne.card_pos)
  have hs1 : ∑ r ∈ A \ B, f r < ((A \ B).card : ℝ) * g T :=
    (Finset.sum_lt_sum_of_nonempty hAB_ne (g := fun _ ↦ g T) fun r hr ↦ by
      dsimp only [f]; conv_lhs => rw [periodic_even_eq_circleDist heven hper]
      exact hmono ⟨circleDist_nonneg _ 0, circleDist_le_pi _ 0⟩ hTmem
        ((circleDist_zero_bounds_lt hN huL huR r).1
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2)).trans_eq (by simp)
  have hs2 : ((B \ A).card : ℝ) * g T < ∑ r ∈ B \ A, f r :=
    (by simp : ((B \ A).card : ℝ) * g T = ∑ _r ∈ B \ A, g T).trans_lt
      (Finset.sum_lt_sum_of_nonempty hBA_ne fun r hr ↦ by
        dsimp only [f]; conv_rhs => rw [periodic_even_eq_circleDist heven hper]
        have hnot := (Finset.mem_sdiff.mp hr).2
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact hmono hTmem ⟨circleDist_nonneg _ 0, circleDist_le_pi _ 0⟩
          ((circleDist_zero_bounds_lt hN huL huR r).2 (by omega)))
  rw [hcard] at hs1; linarith

end

end

end Papers.arxiv_2605_00006
