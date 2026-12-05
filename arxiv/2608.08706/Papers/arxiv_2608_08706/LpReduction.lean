module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2608_08706.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08706.CappedDecomp
import Papers.arxiv_2608_08706.GreedySpanner
import Papers.arxiv_2608_08706.HopReduction
import Papers.arxiv_2608_08706.Mazur
import Papers.arxiv_2608_08706.TreeShortcutting

/-!
# Reduction from `ℓ_p`-Spanners to `ℓ_2`-Spanners (`arXiv:2608.08706`, Theorem 4.3)

This module proves **Theorem 4.3** (`\label{thm:lp-from-l2}`, `main.tex:546-549, 587-635`),
the Case-1 counterexample for the literal unbounded-`t` version of **Theorem 4.5**
(`main.tex:564-568`), and an unconditional non-vacuity witness discharging the `ℓ_2`-spanner
hypothesis via the classical greedy spanner and Moore bound:

* `not_lp_capped_decomp_unbounded_t`:
  Case-1 disproof on `{0, 1, …, n - 1} ⊂ ℓ_p^1` showing that Theorem 4.5 cannot hold for
  unbounded `t` without an upper bound `t = O(log n)`.
* `lp_spanner_from_l2_spanner` (**Theorem 4.3**):
  For every `2 < p < ∞`, if every finite `Y ⊂ ℓ_2` admits an `s(t)`-spanner with
  `≤ K₂ |Y|^{1 + 1 / t}` edges for all `t ≥ 1`, then for every `α ≥ 1`, every `n`-point
  `X ⊂ ℓ_p` (`n ≥ 2`) of aspect ratio `≤ n^α`, and every `t ≥ 1`, `X` admits an
  `O_p(t^{1/2 - 1/p} s(2 t))`-spanner with `O_{α, K₂}(n^{1 + 1 / t} (log n)^3)` edges.
  The proof holds unconditionally for all `t ≥ 1` by capping the decomposition parameter at
  `t' = min (2 t) (log₂ n)`.
* `nonvacuity_lp_from_l2`:
  Unconditional non-vacuity witness proving that the classical greedy `(2 ⌈t⌉₊ + 1)`-spanner
  satisfies the `ℓ_2` hypothesis with `K₂ = 2` (via the Moore bound), and instantiating
  `lp_spanner_from_l2_spanner` on `{0, 1, 2, 3} ⊂ ℓ_3^1`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_08706

/-! ### 1. Case-1 Disproof of Unbounded-`t` Theorem 4.5 -/

section UnboundedTCounterexample

/-- **Case-1 Disproof of Unbounded-`t` Theorem 4.5** (`main.tex:564-568`):
The literal statement of Theorem 4.5 without an upper bound `t = O(log n)` fails on the
`1`-dimensional grid `{0, 1, …, n - 1} ⊂ ℓ_p^1` for every `2 < p < ∞` and every `C > 0`. -/
theorem not_lp_capped_decomp_unbounded_t {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ) < p.toReal) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (X : Finset (PiLp p (fun _ : Fin d ↦ ℝ))),
      2 ≤ X.card → ∀ {t : ℝ}, 1 ≤ t →
      AdmitsCappedDecomp (X := X) (C * Real.sqrt t) ((X.card : ℝ) ^ (-(1 / t))) := by
  classical
  rintro ⟨C, hC, hAll⟩
  have hp_pos : 0 < p.toReal := by linarith
  let s : ℝ := max 2 (4 * (C + 3) ^ 3)
  have hs2 : 2 ≤ s := le_max_left _ _
  have hsC : 4 * (C + 3) ^ 3 ≤ s := le_max_right _ _
  have hs_pos : 0 < s := by linarith
  let t : ℝ := s ^ 4
  have ht1 : 1 ≤ t := by
    have : (2 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs2 4
    dsimp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hsqrt_t : Real.sqrt t = s ^ 2 := by
    dsimp only [t]
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s)]
  let n : ℕ := ⌈C * s ^ 2⌉₊ + 2
  have hCs2_pos : 0 < C * s ^ 2 := mul_pos hC (sq_pos_of_pos hs_pos)
  have hceil_pos : 1 ≤ ⌈C * s ^ 2⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.le_ceil (C * s ^ 2)
    rw [h0, Nat.cast_zero] at hle
    linarith)
  have hn3 : 3 ≤ n := by dsimp only [n]; omega
  let pt : ℕ → PiLp p (fun _ : Fin 1 ↦ ℝ) := fun k ↦ WithLp.toLp p (fun _ ↦ (k : ℝ))
  have hdist_pt : ∀ j k : ℕ, dist (pt j) (pt k) = |(j : ℝ) - (k : ℝ)| := fun j k ↦ by
    rw [dist_eq_norm, PiLp.norm_eq_sum hp_pos]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, pt,
      Real.norm_eq_abs, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hpt_inj : Function.Injective pt := fun j k h ↦ by
    have h0 : dist (pt j) (pt k) = 0 := by rw [h, dist_self]
    rw [hdist_pt, abs_eq_zero, sub_eq_zero] at h0
    exact_mod_cast h0
  let X : Finset (PiLp p (fun _ : Fin 1 ↦ ℝ)) := (Finset.range n).image pt
  have hX_card : X.card = n := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  let Δ : ℝ := (n : ℝ) - 2
  have hΔ_pos : 0 < Δ := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    dsimp only [Δ]; linarith
  have hAdmits := hAll 1 X (by omega) ht1
  obtain ⟨D, hD⟩ := admitsCappedDecomp_iff.mp hAdmits Δ hΔ_pos
  have : Fintype (Finpartition (Finset.univ : Finset X)) := Fintype.ofFinite _
  let v : Fin n → X := fun i ↦
    ⟨pt i.val, Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt)⟩
  -- Every partition `P ∈ D.support` must separate at least one adjacent pair `(v i, v (i + 1))`.
  have hsep : ∀ P ∈ D.support, ∃ i : Fin (n - 1),
      ¬ SamePart P (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) := by
    intro P hP
    by_contra hAllSame
    push Not at hAllSame
    have hchain : ∀ k : ℕ, (hk : k < n) → SamePart P (v ⟨0, by omega⟩) (v ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        obtain ⟨C₀, hC₀, hmem⟩ := P.exists_mem (Finset.mem_univ (v ⟨0, hk⟩))
        exact samePart_iff.mpr ⟨C₀, hC₀, hmem, hmem⟩
      | succ k ih =>
        intro hk
        exact samePart_trans (ih (by omega)) (hAllSame ⟨k, by omega⟩)
    have hend := hchain (n - 1) (by omega)
    obtain ⟨A, hA, h0A, hlastA⟩ := samePart_iff.mp hend
    have hle := isBoundedDiamPartition_iff.mp (hD.diam_le hP) A hA _ h0A _ hlastA
    have hdist_end : dist (v ⟨0, by omega⟩) (v ⟨n - 1, by omega⟩) = (n : ℝ) - 1 := by
      change dist (pt 0) (pt (n - 1)) = (n : ℝ) - 1
      rw [hdist_pt, Nat.cast_zero, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, zero_sub,
        abs_neg, abs_of_nonneg (by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith)]
    rw [hdist_end] at hle
    dsimp only [Δ] at hle
    linarith
  -- Sum `1 - samePartProb D (v i) (v (i + 1))` over all `n - 1` adjacent pairs.
  have hsum_ge_one : (1 : ℝ) ≤
      ∑ i : Fin (n - 1),
        (1 - samePartProb D (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩)) := by
    have hrew : ∑ i : Fin (n - 1),
          (1 - samePartProb D (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩)) =
        ∑ P : Finpartition (Finset.univ : Finset X),
          ∑ i : Fin (n - 1),
            if SamePart P (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) then 0
            else (D P).toReal := by
      calc
        ∑ i : Fin (n - 1),
            (1 - samePartProb D (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩))
            = ∑ i : Fin (n - 1), ∑ P : Finpartition (Finset.univ : Finset X),
                if SamePart P (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) then 0
                else (D P).toReal :=
          Finset.sum_congr rfl fun i _ ↦ one_sub_samePartProb_eq_sum D _ _
        _ = _ := Finset.sum_comm
    rw [hrew, ← sum_pmf_toReal_eq_one D]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    by_cases hP : P ∈ D.support
    · obtain ⟨i₀, hi₀⟩ := hsep P hP
      have hterm := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (n - 1))))
        (f := fun i : Fin (n - 1) ↦
          if SamePart P (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) then 0
          else (D P).toReal)
        (fun i _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
        (Finset.mem_univ i₀)
      simpa only [hi₀, ↓reduceIte] using hterm
    · have h0 : D P = 0 := by by_contra hne; exact hP hne
      simp only [h0, ENNReal.toReal_zero, ite_self, Finset.sum_const_zero, le_rfl]
  -- Every adjacent pair has distance `1 ≤ Δ / (C * √t)`, so its separation prob is `≤ 1 -
  -- n^{-1/t}`.
  have hadj_ub : ∀ i : Fin (n - 1),
      1 - samePartProb D (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) ≤
        1 - (n : ℝ) ^ (-(1 / t)) := by
    intro i
    have hdist1 : dist (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) = 1 := by
      change dist (pt i.val) (pt (i.val + 1)) = 1
      rw [hdist_pt, Nat.cast_add, Nat.cast_one]
      have : (i.val : ℝ) - ((i.val : ℝ) + 1) = -1 := by ring
      rw [this, abs_neg, abs_one]
    have hle_ratio : dist (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩) ≤
        Δ / (C * Real.sqrt t) := by
      rw [hdist1, one_le_div (by rw [hsqrt_t]; exact hCs2_pos), hsqrt_t]
      have hceil : C * s ^ 2 ≤ (⌈C * s ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hn_eq : Δ = (⌈C * s ^ 2⌉₊ : ℝ) := by
        dsimp only [Δ, n]; push_cast; ring
      linarith only [hceil, hn_eq]
    have hprob := hD.prob_ge hle_ratio
    rw [hX_card] at hprob
    linarith only [hprob]
  have hsum_ub : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (1 - (n : ℝ) ^ (-(1 / t))) := by
    calc
      (1 : ℝ) ≤ ∑ i : Fin (n - 1),
          (1 - samePartProb D (v ⟨i.val, by omega⟩) (v ⟨i.val + 1, by omega⟩)) := hsum_ge_one
      _ ≤ ∑ _i : Fin (n - 1), (1 - (n : ℝ) ^ (-(1 / t))) :=
        Finset.sum_le_sum fun i _ ↦ hadj_ub i
      _ = ((n - 1 : ℕ) : ℝ) * (1 - (n : ℝ) ^ (-(1 / t))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Derive `t ≤ n * log n`, contradicting `s = max 2 (4 (C + 3)^3)` and `t = s^4`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1sub : 1 - (n : ℝ) ^ (-(1 / t)) ≤ Real.log (n : ℝ) / t := by
    rw [Real.rpow_def_of_pos hn_pos]
    have hexp := Real.add_one_le_exp (-(Real.log (n : ℝ) / t))
    have harg : Real.log (n : ℝ) * -(1 / t) = -(Real.log (n : ℝ) / t) := by ring
    rw [harg]
    linarith only [hexp]
  have ht_le_nlogn : t ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have h1 : (1 : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) / t) := by
      calc
        (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (1 - (n : ℝ) ^ (-(1 / t))) := hsum_ub
        _ ≤ (n : ℝ) * (Real.log (n : ℝ) / t) :=
          mul_le_mul hnm1 h1sub
            (by
              have : (n : ℝ) ^ (-(1 / t)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
                  (neg_nonpos.mpr (by positivity))
              linarith)
            hn_pos.le
    rw [mul_div_assoc', one_le_div ht_pos] at h1
    exact h1
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_sq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
      rw [Real.log_pow]; norm_num
    have hle := Real.log_le_sub_one_of_pos hsq_pos
    linarith only [hlog_sq, hle]
  have hn_ub : (n : ℝ) ≤ (C + 3) * s ^ 2 := by
    have hlt : (⌈C * s ^ 2⌉₊ : ℝ) < C * s ^ 2 + 1 := Nat.ceil_lt_add_one hCs2_pos.le
    have hn_cast : (n : ℝ) = (⌈C * s ^ 2⌉₊ : ℝ) + 2 := by dsimp only [n]; push_cast; ring
    have hs2_ge1 : (1 : ℝ) ≤ s ^ 2 := by nlinarith only [hs2]
    nlinarith only [hlt, hn_cast, hs2_ge1]
  have ht_sq_le : t ^ 2 ≤ 4 * (n : ℝ) ^ 3 := by
    have h1 : t ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
      calc
        t ≤ (n : ℝ) * Real.log (n : ℝ) := ht_le_nlogn
        _ ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hlogn_le hn_pos.le
        _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
    have h2 : t ^ 2 ≤ (2 * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ ht_pos.le h1 2
    have h3 : (2 * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    linarith only [h2, h3]
  have hn3_le : 4 * (n : ℝ) ^ 3 ≤ s ^ 7 := by
    have h1 : (n : ℝ) ^ 3 ≤ ((C + 3) * s ^ 2) ^ 3 := pow_le_pow_left₀ hn_pos.le hn_ub 3
    have h2 : 4 * ((C + 3) * s ^ 2) ^ 3 = (4 * (C + 3) ^ 3) * s ^ 6 := by ring
    have h3 : (4 * (C + 3) ^ 3) * s ^ 6 ≤ s * s ^ 6 :=
      mul_le_mul_of_nonneg_right hsC (pow_nonneg hs_pos.le 6)
    have h4 : s * s ^ 6 = s ^ 7 := by ring
    linarith only [h1, h2, h3, h4]
  have hs7_lt : s ^ 7 < t ^ 2 := by
    have ht2 : t ^ 2 = s ^ 8 := by dsimp only [t]; ring
    have h7_pos : 0 < s ^ 7 := pow_pos hs_pos 7
    have hs8 : s ^ 8 = s * s ^ 7 := by ring
    nlinarith only [ht2, hs8, h7_pos, hs2]
  linarith only [ht_sq_le, hn3_le, hs7_lt]

end UnboundedTCounterexample

/-! ### 2. Deterministic Greedy Partition Cover & Walk Hölder Inequality -/

section CoverAndHolder

/-- Deterministic covering lemma via greedy averaging: given a `(τ, Δ, η)`-capped decomposition
`D` on an `n`-point metric space (`n ≥ 2`, `0 < η ≤ 1`), there exists a list `L` of at most
`⌊(2 / η) * log n⌋₊ + 1` partitions in `D.support` covering every pair `(x, y)` with
`dist x y ≤ Δ / τ`. -/
private lemma exists_partition_cover_of_capped {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] [Fintype X] (hX : 2 ≤ Fintype.card X)
    {D : PMF (Finpartition (Finset.univ : Finset X))} {τ Δ η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hD : IsCappedDecomp D τ Δ η) :
    ∃ L : List (Finpartition (Finset.univ : Finset X)),
      L.length ≤ ⌊(2 / η) * Real.log (Fintype.card X : ℝ)⌋₊ + 1 ∧
      (∀ P ∈ L, P ∈ D.support) ∧
      (∀ x y : X, dist x y ≤ Δ / τ → ∃ P ∈ L, SamePart P x y) := by
  classical
  have : Fintype (Finpartition (Finset.univ : Finset X)) := Fintype.ofFinite _
  let U₀ : Finset (X × X) := Finset.univ.filter fun p ↦ dist p.1 p.2 ≤ Δ / τ
  -- Single-step averaging: any subset `U ⊆ U₀` has a partition `P ∈ D.support` leaving
  -- at most `(1 - η) * |U|` uncovered pairs.
  have hstep : ∀ U : Finset (X × X), U ⊆ U₀ →
      ∃ P ∈ D.support,
        ((U.filter fun p ↦ ¬ SamePart P p.1 p.2).card : ℝ) ≤ (1 - η) * (U.card : ℝ) := by
    intro U hU
    have hexp : ∑ P : Finpartition (Finset.univ : Finset X),
          (D P).toReal * ((U.filter fun p ↦ ¬ SamePart P p.1 p.2).card : ℝ) ≤
        (1 - η) * (U.card : ℝ) := by
      have hrew : ∑ P : Finpartition (Finset.univ : Finset X),
            (D P).toReal * ((U.filter fun p ↦ ¬ SamePart P p.1 p.2).card : ℝ) =
          ∑ p ∈ U, (1 - samePartProb D p.1 p.2) := by
        calc
          ∑ P : Finpartition (Finset.univ : Finset X),
              (D P).toReal * ((U.filter fun p ↦ ¬ SamePart P p.1 p.2).card : ℝ)
              = ∑ P : Finpartition (Finset.univ : Finset X),
                  ∑ p ∈ U, if SamePart P p.1 p.2 then 0 else (D P).toReal := by
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            have hcard : ((U.filter fun p ↦ ¬ SamePart P p.1 p.2).card : ℝ) =
                ∑ p ∈ U, if SamePart P p.1 p.2 then (0 : ℝ) else 1 := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              by_cases h : SamePart P p.1 p.2 <;> simp [h]
            rw [hcard, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases h : SamePart P p.1 p.2 <;> simp [h]
          _ = ∑ p ∈ U, ∑ P : Finpartition (Finset.univ : Finset X),
                if SamePart P p.1 p.2 then 0 else (D P).toReal := Finset.sum_comm
          _ = ∑ p ∈ U, (1 - samePartProb D p.1 p.2) :=
            Finset.sum_congr rfl fun p _ ↦ (one_sub_samePartProb_eq_sum D p.1 p.2).symm
      rw [hrew]
      calc
        ∑ p ∈ U, (1 - samePartProb D p.1 p.2) ≤ ∑ _p ∈ U, (1 - η) :=
          Finset.sum_le_sum fun p hp ↦ by
            have hdist : dist p.1 p.2 ≤ Δ / τ := (Finset.mem_filter.mp (hU hp)).2
            linarith only [hD.prob_ge hdist]
        _ = (1 - η) * (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    by_contra hno
    push Not at hno
    have hsupp_ne : (Finset.univ.filter fun P ↦ P ∈ D.support).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero : ∑ P : Finpartition (Finset.univ : Finset X), (D P).toReal = 0 :=
        Finset.sum_eq_zero fun P _ ↦ by
          have hnot : P ∉ D.support := by
            intro hmem
            have : P ∈ Finset.univ.filter (fun Q ↦ Q ∈ D.support) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hemp] at this
            exact Finset.notMem_empty P this
          have hD0 : D P = 0 := by by_contra hne; exact hnot hne
          simp [hD0]
      linarith [sum_pmf_toReal_eq_one D]
    have hstrict : (1 - η) * (U.card : ℝ) <
        ∑ P : Finpartition (Finset.univ : Finset X),
          (D P).toReal * ((U.filter fun p ↦ ¬ SamePart P p.1 p.2).card : ℝ) := by
      have h1 : (1 - η) * (U.card : ℝ) =
          ∑ P : Finpartition (Finset.univ : Finset X), (D P).toReal * ((1 - η) * (U.card : ℝ)) := by
        rw [← Finset.sum_mul, sum_pmf_toReal_eq_one D, one_mul]
      rw [h1]
      refine Finset.sum_lt_sum (fun P _ ↦ ?_) ?_
      · by_cases hP : P ∈ D.support
        · exact mul_le_mul_of_nonneg_left (hno P hP).le ENNReal.toReal_nonneg
        · have hD0 : D P = 0 := by by_contra hne; exact hP hne
          simp [hD0]
      · obtain ⟨P₀, hP₀⟩ := hsupp_ne
        have hP₀' : P₀ ∈ D.support := (Finset.mem_filter.mp hP₀).2
        have hpos : 0 < (D P₀).toReal :=
          ENNReal.toReal_pos (fun h ↦ hP₀' h) (D.apply_ne_top P₀)
        exact ⟨P₀, Finset.mem_univ P₀, mul_lt_mul_of_pos_left (hno P₀ hP₀') hpos⟩
    linarith only [hexp, hstrict]
  -- Iterate `k` times, reducing uncovered pairs by `(1 - η)` per step.
  have hiter : ∀ k : ℕ, ∃ L : List (Finpartition (Finset.univ : Finset X)),
      L.length = k ∧ (∀ P ∈ L, P ∈ D.support) ∧
      ((U₀.filter fun p ↦ ∀ P ∈ L, ¬ SamePart P p.1 p.2).card : ℝ) ≤
        (1 - η) ^ k * (U₀.card : ℝ) := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, fun _ h ↦ by simp at h, by simp⟩
    | succ k ih =>
      obtain ⟨L, hLlen, hLsupp, hLcard⟩ := ih
      let U := U₀.filter fun p ↦ ∀ P ∈ L, ¬ SamePart P p.1 p.2
      obtain ⟨P, hPsupp, hPcard⟩ := hstep U (Finset.filter_subset _ _)
      refine ⟨P :: L, by simp [hLlen], ?_, ?_⟩
      · intro Q hQ
        simp only [List.mem_cons] at hQ
        rcases hQ with rfl | hQL
        · exact hPsupp
        · exact hLsupp Q hQL
      · have hfilt_eq : U₀.filter (fun p ↦ ∀ Q ∈ P :: L, ¬ SamePart Q p.1 p.2) =
            U.filter fun p ↦ ¬ SamePart P p.1 p.2 := by
          ext p
          simp only [U, Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
          tauto
        rw [hfilt_eq, pow_succ', mul_assoc]
        exact hPcard.trans (mul_le_mul_of_nonneg_left hLcard (by linarith only [hη1]))
  let k : ℕ := ⌊(2 / η) * Real.log (Fintype.card X : ℝ)⌋₊ + 1
  obtain ⟨L, hLlen, hLsupp, hLcard⟩ := hiter k
  refine ⟨L, hLlen.le, hLsupp, fun x y hxy ↦ ?_⟩
  have hU₀_card : (U₀.card : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 := by
    have h1 : U₀.card ≤ Fintype.card (X × X) := Finset.card_le_univ U₀
    rw [Fintype.card_prod, ← sq] at h1
    exact_mod_cast h1
  have h1sub_le : (1 - η) ^ k ≤ Real.exp (-(k : ℝ) * η) := by
    have hbase : 1 - η ≤ Real.exp (-η) := by linarith only [Real.add_one_le_exp (-η)]
    calc
      (1 - η) ^ k ≤ (Real.exp (-η)) ^ k := pow_le_pow_left₀ (by linarith only [hη1]) hbase k
      _ = Real.exp (-(k : ℝ) * η) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hn_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card X)
  have hnsq : (Fintype.card X : ℝ) ^ 2 = Real.exp (2 * Real.log (Fintype.card X : ℝ)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_two]
  have hk_gt : 2 * Real.log (Fintype.card X : ℝ) < (k : ℝ) * η := by
    have hlt : (2 / η) * Real.log (Fintype.card X : ℝ) < (k : ℝ) := by
      dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hlt hη0
    have hsimp : (2 / η) * Real.log (Fintype.card X : ℝ) * η =
        2 * Real.log (Fintype.card X : ℝ) := by field_simp [hη0.ne']
    linarith only [hmul, hsimp]
  have hlt1 : ((U₀.filter fun p ↦ ∀ P ∈ L, ¬ SamePart P p.1 p.2).card : ℝ) < 1 := by
    calc
      ((U₀.filter fun p ↦ ∀ P ∈ L, ¬ SamePart P p.1 p.2).card : ℝ)
          ≤ (1 - η) ^ k * (U₀.card : ℝ) := hLcard
      _ ≤ Real.exp (-(k : ℝ) * η) * (Fintype.card X : ℝ) ^ 2 :=
        mul_le_mul h1sub_le hU₀_card (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * Real.log (Fintype.card X : ℝ) - (k : ℝ) * η) := by
        rw [hnsq, ← Real.exp_add]; congr 1; ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [hk_gt])
      _ = 1 := Real.exp_zero
  have hzero : (U₀.filter fun p ↦ ∀ P ∈ L, ¬ SamePart P p.1 p.2).card = 0 := by
    have hnat : (U₀.filter fun p ↦ ∀ P ∈ L, ¬ SamePart P p.1 p.2).card < 1 := by
      exact_mod_cast hlt1
    omega
  by_contra hnone
  push Not at hnone
  have hmem : (x, y) ∈ U₀.filter fun p ↦ ∀ P ∈ L, ¬ SamePart P p.1 p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, hnone⟩
  have hpos := Finset.card_pos.mpr ⟨(x, y), hmem⟩
  omega

/-- Edge-by-edge `q`-th power weight sum along a walk. -/
private noncomputable def walkWeightPow {V : Type*} [PseudoMetricSpace V] {G : SimpleGraph V}
    (q : ℝ) {u v : V} (w : G.Walk u v) : ℝ :=
  ∑ i : Fin w.length, (dist (w.getVert i.val) (w.getVert (i.val + 1))) ^ q

private lemma walkWeight_eq_sum_getVert {V : Type*} [PseudoMetricSpace V] {G : SimpleGraph V}
    (f : V → V → ℝ) :
    ∀ {u v : V} (w : G.Walk u v),
      walkWeight f w = ∑ i : Fin w.length, f (w.getVert i.val) (w.getVert (i.val + 1))
  | _, _, .nil => by
    rw [walkWeight_nil]
    exact (Fin.sum_univ_zero _).symm
  | _, _, .cons h r => by
    rw [walkWeight_cons, SimpleGraph.Walk.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_cons_succ, zero_add]
    rw [walkWeight_eq_sum_getVert f r]

/-- Hölder's inequality for walk weights (`main.tex:614-617`): for `q > 1`,
`walkWeight dist w ≤ w.length ^ (1 - 1 / q) * (walkWeightPow q w) ^ (1 / q)`. -/
private lemma walkWeight_le_rpow_mul_walkWeightPow {V : Type*} [PseudoMetricSpace V]
    {G : SimpleGraph V} {q : ℝ} (hq : 1 < q) {u v : V} (w : G.Walk u v) :
    walkWeight dist w ≤ (w.length : ℝ) ^ (1 - 1 / q) * (walkWeightPow q w) ^ (1 / q) := by
  let r : ℝ := q / (q - 1)
  have hq0 : 0 < q := by linarith
  have hconj : r.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp only [r]; rw [one_lt_div (by linarith)]; linarith, ?_⟩
    dsimp only [r]; field_simp [hq0.ne', (by linarith : q - 1 ≠ 0)]; ring
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin w.length))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ dist (w.getVert i.val) (w.getVert (i.val + 1))) hconj
  have h1r : 1 / r = 1 - 1 / q := by
    dsimp only [r]; field_simp [hq0.ne', (by linarith : q - 1 ≠ 0)]
  rw [walkWeight_eq_sum_getVert]
  have hL : ∑ i : Fin w.length, dist (w.getVert i.val) (w.getVert (i.val + 1)) =
      ∑ i : Fin w.length, (1 : ℝ) * dist (w.getVert i.val) (w.getVert (i.val + 1)) := by
    refine Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm
  have hR1 : (∑ _i : Fin w.length, |(1 : ℝ)| ^ r) ^ (1 / r) = (w.length : ℝ) ^ (1 - 1 / q) := by
    simp only [abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, h1r]
  have hR2 : (∑ i : Fin w.length, |dist (w.getVert i.val) (w.getVert (i.val + 1))| ^ q) ^ (1 / q) =
      (walkWeightPow q w) ^ (1 / q) := by
    dsimp only [walkWeightPow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg dist_nonneg]
  rw [hL, ← hR1, ← hR2]
  exact hholder

end CoverAndHolder

/-! ### 3. Theorem 4.3: Reduction from `ℓ_p`-Spanners to `ℓ_2`-Spanners -/

section LpFromL2

/-- Pulling back a `SimpleGraph` along a bijection preserves `edgeSet.ncard`. -/
private lemma comap_equiv_edgeSet_ncard {α β : Type*}
    (e : α ≃ β) (G : SimpleGraph β) :
    (SimpleGraph.comap e G).edgeSet.ncard = G.edgeSet.ncard := by
  let eSym : Sym2 α ≃ Sym2 β :=
    { toFun := Sym2.map e
      invFun := Sym2.map e.symm
      left_inv := fun s ↦ by
        induction s using Sym2.ind with
        | _ a b => change s(e.symm (e a), e.symm (e b)) = s(a, b); simp
      right_inv := fun s ↦ by
        induction s using Sym2.ind with
        | _ a b => change s(e (e.symm a), e (e.symm b)) = s(a, b); simp }
  have hImg : eSym '' (SimpleGraph.comap e G).edgeSet = G.edgeSet := by
    ext s
    induction s using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet, eSym]
      constructor
      · rintro ⟨s', hs', hEq⟩
        induction s' using Sym2.ind with
        | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] at hs'
          change s(e a, e b) = s(u, v) at hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs'
          · exact hs'.symm
      · intro huv
        refine ⟨s(e.symm u, e.symm v), by simpa using huv, ?_⟩
        change s(e (e.symm u), e (e.symm v)) = s(u, v)
        simp
  rw [← hImg, Set.ncard_image_of_injective _ eSym.injective]

/-- Per-cluster Euclidean hop-spanner construction via Mazur embedding (`mazur_embedding`) and
hop reduction (`hop_reduction_ten`) for a single cluster `C ⊆ X` of diameter `≤ Δ`. -/
private lemma exists_cluster_mazur_hop_spanner {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ) < p.toReal)
    {s : ℝ → ℝ} (hs : ∀ {t : ℝ}, 1 ≤ t → 1 ≤ s t) {K₂ : ℝ} (hK₂ : 1 ≤ K₂)
    (hl2 : ∀ (d : ℕ) (Y : Finset (EuclideanSpace ℝ (Fin d))) {t : ℝ}, 1 ≤ t →
      ∃ G : SimpleGraph Y,
        IsGeometricSpanner G (s t) ∧
        (G.edgeSet.ncard : ℝ) ≤ K₂ * (Y.card : ℝ) ^ (1 + 1 / t))
    {d : ℕ} {X : Finset (PiLp p (fun _ : Fin d ↦ ℝ))} {t Δ : ℝ}
    (ht : 1 ≤ t) (hΔ : 0 < Δ)
    (C : Finset X) (hC2 : 2 ≤ C.card) (hdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ Δ) :
    ∃ G_C : SimpleGraph C,
      (G_C.edgeSet.ncard : ℝ) ≤
        120 * (C.card : ℝ) *
          (K₂ * (X.card : ℝ) ^ (1 / (2 * t)) + Real.log (X.card : ℝ)) ∧
      (∀ x y : C, ∃ w : G_C.Walk x y,
        w.length ≤ ⌊10 * s (2 * t)⌋₊ ∧
        (2 / p.toReal) * (2 * Δ) ^ (1 - p.toReal / 2) * walkWeightPow (p.toReal / 2) w ≤
          10 * s (2 * t) * dist x y) := by
  classical
  let n : ℕ := X.card
  have hCn : C.card ≤ n := by
    have : C.card ≤ Fintype.card X := Finset.card_le_univ C
    rwa [Fintype.card_coe] at this
  have h2t : 1 ≤ 2 * t := by linarith
  have hs2t : 1 ≤ s (2 * t) := hs h2t
  have hX2 : 2 ≤ n := hC2.trans hCn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Step 1: Apply the Mazur embedding to the ambient image `C_img ⊂ ℓ_p^d`.
  let C_img : Finset (PiLp p (fun _ : Fin d ↦ ℝ)) := C.image Subtype.val
  have hC_img_diam : ∀ u ∈ C_img, ∀ v ∈ C_img, dist u v ≤ Δ := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    exact hdiam a ha b hb
  obtain ⟨M₀, hM₀⟩ := mazur_embedding hp2 C_img hΔ hC_img_diam
  let M : C → EuclideanSpace ℝ (Fin d) := fun a ↦
    M₀ ⟨a.val.val, Finset.mem_image_of_mem _ a.property⟩
  have hM : ∀ a b : C,
      (2 / p.toReal) * (2 * Δ) ^ (1 - p.toReal / 2) * (dist a b) ^ (p.toReal / 2) ≤
        dist (M a) (M b) ∧ dist (M a) (M b) ≤ dist a b := fun a b ↦
    hM₀ ⟨a.val.val, Finset.mem_image_of_mem _ a.property⟩
      ⟨b.val.val, Finset.mem_image_of_mem _ b.property⟩
  have hM_inj : Function.Injective M := by
    intro a b hEq
    by_contra hne
    have hpos : 0 < dist a b := dist_pos.mpr hne
    have hlb := (hM a b).1
    rw [hEq, dist_self] at hlb
    have hpos_lb : 0 < (2 / p.toReal) * (2 * Δ) ^ (1 - p.toReal / 2) *
        (dist a b) ^ (p.toReal / 2) := by
      have hp_pos : 0 < p.toReal := by linarith
      positivity
    linarith only [hlb, hpos_lb]
  -- Step 2: Apply `hop_reduction_ten` to `Y := Finset.univ.image M ⊂ ℝ^d`.
  let Y : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image M
  let eCY : C ≃ Y :=
    Equiv.ofBijective (fun a ↦ ⟨M a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      ⟨fun a b h ↦ hM_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨a, -, rfl⟩
        exact ⟨a, rfl⟩⟩
  have hY_card : Fintype.card Y = C.card := by
    rw [← Fintype.card_congr eCY, Fintype.card_coe]
  let μ : ℝ := K₂ * (n : ℝ) ^ (1 / (2 * t))
  have hμ1 : 1 ≤ μ := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * t)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    nlinarith only [hK₂, h1]
  have hsub : ∀ Z : Finset Y, ∃ GZ : SimpleGraph Z,
      IsGeometricSpanner GZ (s (2 * t)) ∧ (GZ.edgeSet.ncard : ℝ) ≤ μ * (Z.card : ℝ) := by
    intro Z
    let Z' : Finset (EuclideanSpace ℝ (Fin d)) := Z.image Subtype.val
    let eZ : Z ≃ Z' :=
      Equiv.ofBijective (fun z ↦ ⟨z.val.val, Finset.mem_image_of_mem _ z.property⟩)
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext
            (congrArg (Subtype.val : Z' → EuclideanSpace ℝ (Fin d)) h)),
          fun ⟨u, hu⟩ ↦ by
            rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
            exact ⟨⟨z, hz⟩, rfl⟩⟩
    obtain ⟨G', hG'span, hG'edges⟩ := hl2 d Z' h2t
    let GZ : SimpleGraph Z := SimpleGraph.comap eZ G'
    refine ⟨GZ, ?_, ?_⟩
    · rw [isGeometricSpanner_iff_walk]
      intro a b
      obtain ⟨w', hw'⟩ := isGeometricSpanner_iff_walk.mp hG'span (eZ a) (eZ b)
      let f : G' →g GZ :=
        ⟨eZ.symm, fun {u v} huv ↦ by
          change G'.Adj (eZ (eZ.symm u)) (eZ (eZ.symm v))
          simpa using huv⟩
      let w : GZ.Walk a b := (w'.map f).copy (eZ.symm_apply_apply a) (eZ.symm_apply_apply b)
      refine ⟨w, ?_⟩
      have hcopy : ∀ {x y x' y' : Z} (r : GZ.Walk x y) (hx : x = x') (hy : y = y'),
          walkWeight dist (r.copy hx hy) = walkWeight dist r := by
        intro x y x' y' r hx hy; subst hx hy; rfl
      rw [hcopy, walkWeight_map]
      have hdist_f : ∀ u v : Z', dist (f u) (f v) = dist u v := fun u v ↦ by
        change dist (eZ.symm u).val.val (eZ.symm v).val.val = dist u.val v.val
        have hu : (eZ (eZ.symm u)).val = u.val := congrArg Subtype.val (eZ.apply_symm_apply u)
        have hv : (eZ (eZ.symm v)).val = v.val := congrArg Subtype.val (eZ.apply_symm_apply v)
        rw [← hu, ← hv]; rfl
      have hw_eq : walkWeight (fun u v ↦ dist (f u) (f v)) w' = walkWeight dist w' := by
        have hrec : ∀ {u v : Z'} (r : G'.Walk u v),
            walkWeight (fun a b ↦ dist (f a) (f b)) r = walkWeight dist r := by
          intro u v r
          induction r with
          | nil => simp
          | cons hadj r' ihr => simp only [walkWeight_cons, hdist_f]
        exact hrec w'
      rw [hw_eq]
      exact hw'
    · rw [comap_equiv_edgeSet_ncard eZ G']
      have hZcard : Z'.card = Z.card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]; exact (Fintype.card_congr eZ).symm
      rw [hZcard] at hG'edges
      refine hG'edges.trans ?_
      by_cases hZ0 : Z.card = 0
      · have hexp_ne : (1 + 1 / (2 * t) : ℝ) ≠ 0 := by positivity
        rw [hZ0, Nat.cast_zero, Real.zero_rpow hexp_ne]
        simp
      · have hZpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZ0)
        have hZ_le_n : (Z.card : ℝ) ≤ (n : ℝ) := by
          have h1 : Z.card ≤ Fintype.card Y := Finset.card_le_univ Z
          rw [hY_card] at h1
          exact_mod_cast h1.trans hCn
        have hpow : (Z.card : ℝ) ^ (1 + 1 / (2 * t)) =
            (Z.card : ℝ) * (Z.card : ℝ) ^ (1 / (2 * t)) := by
          rw [Real.rpow_add hZpos, Real.rpow_one]
        have hrpow_le : (Z.card : ℝ) ^ (1 / (2 * t)) ≤ (n : ℝ) ^ (1 / (2 * t)) :=
          Real.rpow_le_rpow hZpos.le hZ_le_n (by positivity)
        rw [hpow]
        dsimp only [μ]
        have hmul := mul_le_mul_of_nonneg_left hrpow_le
          (mul_nonneg (by linarith only [hK₂]) hZpos.le)
        linarith only [hmul]
  obtain ⟨HY, hHY_span, hHY_edges⟩ :=
    hop_reduction_ten (by omega : 2 ≤ Fintype.card Y) hs2t hμ1 hsub
  -- Step 3: Pull `HY` back to `C` along `eCY`.
  let G_C : SimpleGraph C := SimpleGraph.comap eCY HY
  refine ⟨G_C, ?_, ?_⟩
  · rw [comap_equiv_edgeSet_ncard eCY HY]
    rw [hY_card] at hHY_edges
    refine hHY_edges.trans ?_
    have hlog_le : Real.log (C.card : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < C.card)) (by exact_mod_cast hCn)
    have hCnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog_le, hCnn]
  · intro x y
    obtain ⟨wY, hwY_len, hwY_w⟩ := isHopGeometricSpanner_iff_walk.mp hHY_span (eCY x) (eCY y)
    let f : HY →g G_C :=
      ⟨eCY.symm, fun {u v} huv ↦ by
        change HY.Adj (eCY (eCY.symm u)) (eCY (eCY.symm v))
        simpa using huv⟩
    let w : G_C.Walk x y := (wY.map f).copy (eCY.symm_apply_apply x) (eCY.symm_apply_apply y)
    refine ⟨w, by simpa [w] using hwY_len, ?_⟩
    -- Compare `walkWeightPow (p / 2) w` with the Euclidean weight of `wY`.
    have hw_M_eq : walkWeight (fun a b : C ↦ dist (M a) (M b)) w = walkWeight dist wY := by
      have hcopy : ∀ {a b a' b' : C} (r : G_C.Walk a b) (ha : a = a') (hb : b = b'),
          walkWeight (fun u v : C ↦ dist (M u) (M v)) (r.copy ha hb) =
            walkWeight (fun u v : C ↦ dist (M u) (M v)) r := by
        intro a b a' b' r ha hb; subst ha hb; rfl
      rw [hcopy, walkWeight_map]
      have hdist_f : ∀ u v : Y, dist (M (f u)) (M (f v)) = dist u v := fun u v ↦ by
        have hu : M (eCY.symm u) = u.val := congrArg Subtype.val (eCY.apply_symm_apply u)
        have hv : M (eCY.symm v) = v.val := congrArg Subtype.val (eCY.apply_symm_apply v)
        change dist (M (eCY.symm u)) (M (eCY.symm v)) = dist u.val v.val
        rw [hu, hv]
      have hrec : ∀ {u v : Y} (r : HY.Walk u v),
          walkWeight (fun a b : Y ↦ dist (M (f a)) (M (f b))) r = walkWeight dist r := by
        intro u v r
        induction r with
        | nil => simp
        | cons hadj r' ihr => simp only [walkWeight_cons, hdist_f]
      exact hrec wY
    have hmazur_sum : (2 / p.toReal) * (2 * Δ) ^ (1 - p.toReal / 2) *
          walkWeightPow (p.toReal / 2) w ≤
        walkWeight (fun a b : C ↦ dist (M a) (M b)) w := by
      rw [walkWeight_eq_sum_getVert]
      dsimp only [walkWeightPow]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (hM (w.getVert i.val) (w.getVert (i.val + 1))).1
    have htop : walkWeight dist wY ≤ 10 * s (2 * t) * dist x y := by
      have hMxy : dist (eCY x) (eCY y) ≤ dist x y := (hM x y).2
      exact hwY_w.trans (mul_le_mul_of_nonneg_left hMxy (by linarith only [hs2t]))
    linarith only [hmazur_sum, hw_M_eq, htop]

/-- Pure real-algebra step combining Hölder's inequality and Mazur's lower bound on a walk
(`main.tex:600-634`). -/
private lemma mazur_holder_stretch_algebra {pr C_d t s₂t Δi d_xy l_real wp : ℝ}
    (hp2 : 2 < pr) (hCd : 0 < C_d) (ht : 1 ≤ t) (hs₂t : 1 ≤ s₂t) (hΔi : 0 < Δi)
    (hd : 0 < d_xy) (hl_nn : 0 ≤ l_real) (hwp_nn : 0 ≤ wp)
    (hl_le : l_real ≤ 10 * s₂t)
    (hwp_le : (2 / pr) * (2 * Δi) ^ (1 - pr / 2) * wp ≤ 10 * s₂t * d_xy)
    (h2Δ_le : 2 * Δi ≤ (4 * Real.sqrt 2 * C_d) * Real.sqrt t * d_xy) :
    l_real ^ (1 - 2 / pr) * wp ^ (2 / pr) ≤
      max 1 ((10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) *
        (4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr)) *
        t ^ (1 / 2 - 1 / pr) * s₂t * d_xy := by
  have hp_pos : 0 < pr := by linarith
  have hs_pos : 0 < s₂t := by linarith
  have h1sub_pos : 0 < 1 - 2 / pr := by
    have : 2 / pr < 1 := (div_lt_one hp_pos).mpr hp2
    linarith
  have hpow_ub : wp ≤ (5 * pr) * (2 * Δi) ^ (pr / 2 - 1) * s₂t * d_xy := by
    have hinv : ((2 / pr) * (2 * Δi) ^ (1 - pr / 2)) *
        ((pr / 2) * (2 * Δi) ^ (pr / 2 - 1)) = 1 := by
      have hDinv : (2 * Δi) ^ (1 - pr / 2) * (2 * Δi) ^ (pr / 2 - 1) = 1 := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      calc
        2 / pr * (2 * Δi) ^ (1 - pr / 2) * (pr / 2 * (2 * Δi) ^ (pr / 2 - 1))
            = (2 / pr * (pr / 2)) * ((2 * Δi) ^ (1 - pr / 2) * (2 * Δi) ^ (pr / 2 - 1)) := by
          ring
        _ = 1 * 1 := by rw [hDinv]; field_simp [hp_pos.ne']
        _ = 1 := one_mul 1
    have hmul := mul_le_mul_of_nonneg_left hwp_le
      (show 0 ≤ (pr / 2) * (2 * Δi) ^ (pr / 2 - 1) by positivity)
    have hL : (pr / 2) * (2 * Δi) ^ (pr / 2 - 1) *
          ((2 / pr) * (2 * Δi) ^ (1 - pr / 2) * wp) = wp := by
      calc
        _ = ((2 / pr) * (2 * Δi) ^ (1 - pr / 2) * ((pr / 2) * (2 * Δi) ^ (pr / 2 - 1))) * wp := by
          ring
        _ = wp := by rw [hinv, one_mul]
    have hR : (pr / 2) * (2 * Δi) ^ (pr / 2 - 1) * (10 * s₂t * d_xy) =
        (5 * pr) * (2 * Δi) ^ (pr / 2 - 1) * s₂t * d_xy := by ring
    rw [hL, hR] at hmul
    exact hmul
  have hterm1 : l_real ^ (1 - 2 / pr) ≤ (10 : ℝ) ^ (1 - 2 / pr) * s₂t ^ (1 - 2 / pr) := by
    rw [← Real.mul_rpow (by norm_num) hs_pos.le]
    exact Real.rpow_le_rpow hl_nn hl_le h1sub_pos.le
  have hterm2 : wp ^ (2 / pr) ≤
      (5 * pr) ^ (2 / pr) * (2 * Δi) ^ (1 - 2 / pr) * s₂t ^ (2 / pr) * d_xy ^ (2 / pr) := by
    have h1 := Real.rpow_le_rpow hwp_nn hpow_ub (by positivity : (0 : ℝ) ≤ 2 / pr)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (by positivity) hd.le,
      Real.mul_rpow (by positivity) hs_pos.le,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity)]
    congr 3
    field_simp [hp_pos.ne']
  have h2Δ_rpow : (2 * Δi) ^ (1 - 2 / pr) ≤
      (4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr) * t ^ (1 / 2 - 1 / pr) * d_xy ^ (1 - 2 / pr) := by
    have h1 := Real.rpow_le_rpow (by positivity) h2Δ_le h1sub_pos.le
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (by positivity) hd.le,
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg t),
      Real.sqrt_eq_rpow t, ← Real.rpow_mul (by linarith only [ht])]
    have hexp : (1 / 2 : ℝ) * (1 - 2 / pr) = 1 / 2 - 1 / pr := by
      field_simp [hp_pos.ne']
    rw [hexp]
  have hs_combine : s₂t ^ (1 - 2 / pr) * s₂t ^ (2 / pr) = s₂t := by
    rw [← Real.rpow_add hs_pos]; norm_num
  have hd_combine : d_xy ^ (1 - 2 / pr) * d_xy ^ (2 / pr) = d_xy := by
    rw [← Real.rpow_add hd]; norm_num
  have hC_s_ge : (10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) *
      (4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr) ≤
      max 1 ((10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) *
        (4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr)) := le_max_right _ _
  calc
    l_real ^ (1 - 2 / pr) * wp ^ (2 / pr)
        ≤ ((10 : ℝ) ^ (1 - 2 / pr) * s₂t ^ (1 - 2 / pr)) *
            ((5 * pr) ^ (2 / pr) * (2 * Δi) ^ (1 - 2 / pr) * s₂t ^ (2 / pr) * d_xy ^ (2 / pr)) :=
      mul_le_mul hterm1 hterm2 (Real.rpow_nonneg hwp_nn _) (by positivity)
    _ = (10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) *
          (s₂t ^ (1 - 2 / pr) * s₂t ^ (2 / pr)) *
          ((2 * Δi) ^ (1 - 2 / pr) * d_xy ^ (2 / pr)) := by ring
    _ = (10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) * s₂t *
          ((2 * Δi) ^ (1 - 2 / pr) * d_xy ^ (2 / pr)) := by rw [hs_combine]
    _ ≤ (10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) * s₂t *
          (((4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr) * t ^ (1 / 2 - 1 / pr) *
            d_xy ^ (1 - 2 / pr)) * d_xy ^ (2 / pr)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2Δ_rpow (by positivity)) (by positivity)
    _ = ((10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) *
          (4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr)) *
          t ^ (1 / 2 - 1 / pr) * s₂t * (d_xy ^ (1 - 2 / pr) * d_xy ^ (2 / pr)) := by ring
    _ = ((10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) *
          (4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr)) *
          t ^ (1 / 2 - 1 / pr) * s₂t * d_xy := by rw [hd_combine]
    _ ≤ max 1 ((10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) *
          (4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr)) *
          t ^ (1 / 2 - 1 / pr) * s₂t * d_xy := by
      have hfac : 0 ≤ t ^ (1 / 2 - 1 / pr) * s₂t * d_xy := by positivity
      have hmul := mul_le_mul_of_nonneg_right hC_s_ge hfac
      linarith only [hmul]

/-- **Theorem 4.3** (`main.tex:546-549, 587-635`):
Let `2 < p < ∞`. Suppose that for some function `s : ℝ → ℝ` (`s(t) ≥ 1` for `t ≥ 1`) and
constant `K₂ ≥ 1`, every finite `Y ⊂ ℓ_2^d` admits an `s(t)`-spanner with at most
`K₂ |Y|^{1 + 1 / t}` edges for every `t ≥ 1`. Then there exists a constant `C_s ≥ 1` depending
only on `p` such that, for every `α ≥ 1`, there exists `C_e ≥ 1` depending only on `α` and `K₂`
such that for every `d : ℕ`, every `n`-point `X ⊂ ℓ_p^d` (`n ≥ 2`) with aspect ratio `≤ n^α`,
and every `t ≥ 1`, `X` admits a `(C_s * t^{1/2 - 1/p} * s(2 t))`-spanner with at most
`C_e * n^{1 + 1 / t} * (log n)^3` edges. -/
theorem lp_spanner_from_l2_spanner {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : (2 : ℝ) < p.toReal)
    {s : ℝ → ℝ} (hs : ∀ {t : ℝ}, 1 ≤ t → 1 ≤ s t) {K₂ : ℝ} (hK₂ : 1 ≤ K₂)
    (hl2 : ∀ (d : ℕ) (Y : Finset (EuclideanSpace ℝ (Fin d))) {t : ℝ}, 1 ≤ t →
      ∃ G : SimpleGraph Y,
        IsGeometricSpanner G (s t) ∧
        (G.edgeSet.ncard : ℝ) ≤ K₂ * (Y.card : ℝ) ^ (1 + 1 / t)) :
    ∃ C_s ≥ (1 : ℝ), ∀ {α : ℝ}, 1 ≤ α → ∃ C_e ≥ (1 : ℝ),
      ∀ (d : ℕ) (X : Finset (PiLp p (fun _ : Fin d ↦ ℝ))) (hX : 2 ≤ X.card),
        aspectRatio (X := X) (by rwa [Fintype.card_coe]) ≤ (X.card : ℝ) ^ α →
        ∀ {t : ℝ}, 1 ≤ t →
          ∃ G : SimpleGraph X,
            IsGeometricSpanner G (C_s * t ^ (1 / 2 - 1 / p.toReal) * s (2 * t)) ∧
            (G.edgeSet.ncard : ℝ) ≤
              C_e * (X.card : ℝ) ^ (1 + 1 / t) * (Real.log (X.card : ℝ)) ^ 3 := by
  classical
  let pr : ℝ := p.toReal
  have hp_pos : 0 < pr := by linarith
  obtain ⟨C_d, hCd1, hCd⟩ := lp_capped_decomp hp2 (c := 2) (by norm_num)
  have hCd_pos : 0 < C_d := by linarith
  -- Stretch constant `C_s` depending only on `p`.
  let C_s : ℝ := max 1
    ((10 : ℝ) ^ (1 - 2 / pr) * (5 * pr) ^ (2 / pr) * (4 * Real.sqrt 2 * C_d) ^ (1 - 2 / pr))
  refine ⟨C_s, le_max_left _ _, fun {α} hα ↦ ⟨12960 * α * K₂, by nlinarith only [hα, hK₂], ?_⟩⟩
  intro d X hX hΦ t ht
  have hX' : 2 ≤ Fintype.card X := by rwa [Fintype.card_coe]
  let n : ℕ := X.card
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hX
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogb2_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
  -- Cap the decomposition parameter at `t' = min (2 t) (log₂ n) ∈ [1, 2 log n]`.
  let t' : ℝ := min (2 * t) (Real.logb 2 (n : ℝ))
  have ht'1 : 1 ≤ t' := le_min (by linarith) hlogb2_ge1
  have ht'_le_2t : t' ≤ 2 * t := min_le_left _ _
  have ht'_le_log : t' ≤ 2 * Real.log (n : ℝ) := by
    have h1 : t' ≤ Real.logb 2 (n : ℝ) := min_le_right _ _
    have h2 : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith only [hlog2_gt, hlogn_pos]
    linarith only [h1, h2]
  have ht'_pos : 0 < t' := by linarith
  have hn_rpow_t'_le : (n : ℝ) ^ (1 / t') ≤ 2 * (n : ℝ) ^ (1 / (2 * t)) := by
    by_cases hmin : 2 * t ≤ Real.logb 2 (n : ℝ)
    · have ht'_eq : t' = 2 * t := min_eq_left hmin
      rw [ht'_eq]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * t)) := by positivity
      linarith only [hnn]
    · push Not at hmin
      have ht'_eq : t' = Real.logb 2 (n : ℝ) := min_eq_right hmin.le
      rw [ht'_eq]
      have heq2 : (n : ℝ) ^ (1 / Real.logb 2 (n : ℝ)) = 2 := by
        rw [Real.rpow_def_of_pos hn_pos, Real.logb]
        have harg : Real.log (n : ℝ) * (1 / (Real.log (n : ℝ) / Real.log 2)) = Real.log 2 := by
          field_simp [hlogn_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
        rw [harg, Real.exp_log (by norm_num)]
      rw [heq2]
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * t)) :=
        Real.one_le_rpow (by linarith only [hn2]) (by positivity)
      linarith only [hge1]
  have hAdmits := hCd d X hX ht'1 ht'_le_log
  let τ : ℝ := C_d * Real.sqrt t'
  have hτ_pos : 0 < τ := mul_pos hCd_pos (Real.sqrt_pos.mpr ht'_pos)
  let η : ℝ := (n : ℝ) ^ (-(1 / t'))
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn_pos _
  have hη1 : η ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn2]) (neg_nonpos.mpr (by positivity))
  have hinv_η : 1 / η = (n : ℝ) ^ (1 / t') := by
    dsimp only [η]; rw [one_div, ← Real.rpow_neg hn_pos.le, neg_neg]
  let d₀ : ℝ := minPosDist hX'
  have hd₀ : 0 < d₀ := minPosDist_pos hX'
  let H : ℕ := ⌈α * Real.logb 2 (n : ℝ)⌉₊
  -- For each scale `i ∈ range (H + 1)`, pick a deterministic partition cover `cov i`.
  have hcov_ex : ∀ i : ℕ, ∃ L : List (Finpartition (Finset.univ : Finset X)),
      L.length ≤ ⌊(2 / η) * Real.log (n : ℝ)⌋₊ + 1 ∧
      (∀ P ∈ L, IsBoundedDiamPartition P (τ * ((2 : ℝ) ^ i * d₀))) ∧
      (∀ x y : X, dist x y ≤ (2 : ℝ) ^ i * d₀ → ∃ P ∈ L, SamePart P x y) := by
    intro i
    let Δi : ℝ := τ * ((2 : ℝ) ^ i * d₀)
    have hΔi : 0 < Δi := by positivity
    obtain ⟨Di, hDi⟩ := admitsCappedDecomp_iff.mp hAdmits Δi hΔi
    obtain ⟨L, hLlen, hLsupp, hLcov⟩ := exists_partition_cover_of_capped hX' hη0 hη1 hDi
    refine ⟨L, by simpa [Fintype.card_coe] using hLlen,
      fun P hP ↦ hDi.diam_le (hLsupp P hP), fun x y hxy ↦ hLcov x y ?_⟩
    have hdiv : Δi / τ = (2 : ℝ) ^ i * d₀ := by dsimp only [Δi]; field_simp [hτ_pos.ne']
    rwa [hdiv]
  let cov : ℕ → List (Finpartition (Finset.univ : Finset X)) := fun i ↦ (hcov_ex i).choose
  have hcov_len : ∀ i : ℕ, (cov i).length ≤ ⌊(2 / η) * Real.log (n : ℝ)⌋₊ + 1 :=
    fun i ↦ (hcov_ex i).choose_spec.1
  have hcov_diam : ∀ (i : ℕ) (P : Finpartition (Finset.univ : Finset X)),
      P ∈ cov i → IsBoundedDiamPartition P (τ * ((2 : ℝ) ^ i * d₀)) :=
    fun i ↦ (hcov_ex i).choose_spec.2.1
  have hcov_hit : ∀ (i : ℕ) (x y : X),
      dist x y ≤ (2 : ℝ) ^ i * d₀ → ∃ P ∈ cov i, SamePart P x y :=
    fun i ↦ (hcov_ex i).choose_spec.2.2
  -- Build the lifted cluster graph for every `(i, C)` with `C.card ≥ 2` and `diam(C) ≤ Δ_i`.
  let clusterGraph : ℕ → Finset X → SimpleGraph X := fun i C ↦
    if h : 2 ≤ C.card ∧ ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ τ * ((2 : ℝ) ^ i * d₀) then
      liftGraph C
        (exists_cluster_mazur_hop_spanner hp2 hs hK₂ hl2 ht (by positivity) C h.1 h.2).choose
    else ⊥
  have hcl_edges : ∀ (i : ℕ) (C : Finset X),
      ((clusterGraph i C).edgeSet.ncard : ℝ) ≤
        120 * (C.card : ℝ) * (K₂ * (n : ℝ) ^ (1 / (2 * t)) + Real.log (n : ℝ)) := by
    intro i C
    dsimp only [clusterGraph]
    split_ifs with h
    · let hsp := exists_cluster_mazur_hop_spanner hp2 hs hK₂ hl2 ht (by positivity) C h.1 h.2
      have h1 : ((liftGraph C hsp.choose).edgeSet.ncard : ℝ) ≤
          (hsp.choose.edgeSet.ncard : ℝ) := by
        exact_mod_cast liftGraph_edgeSet_ncard_le C hsp.choose
      exact h1.trans hsp.choose_spec.1
    · simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, Nat.cast_zero]
      positivity
  let partGraph : ℕ → Finpartition (Finset.univ : Finset X) → SimpleGraph X := fun i P ↦
    P.parts.sup (clusterGraph i)
  have hpart_edges : ∀ (i : ℕ) (P : Finpartition (Finset.univ : Finset X)),
      ((partGraph i P).edgeSet.ncard : ℝ) ≤
        360 * K₂ * (n : ℝ) ^ (1 + 1 / (2 * t)) * Real.log (n : ℝ) := by
    intro i P
    have hnat : (partGraph i P).edgeSet.ncard ≤
        ∑ C ∈ P.parts, (clusterGraph i C).edgeSet.ncard :=
      finset_sup_edgeSet_ncard_le P.parts (clusterGraph i)
    have hsum_card : ∑ C ∈ P.parts, C.card = n := by
      have h1 := P.sum_card_parts
      simpa only [Finset.card_univ, Fintype.card_coe] using h1
    have h1 : ((partGraph i P).edgeSet.ncard : ℝ) ≤
        120 * (n : ℝ) * (K₂ * (n : ℝ) ^ (1 / (2 * t)) + Real.log (n : ℝ)) := by
      calc
        ((partGraph i P).edgeSet.ncard : ℝ)
            ≤ ∑ C ∈ P.parts, ((clusterGraph i C).edgeSet.ncard : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ C ∈ P.parts,
              120 * (C.card : ℝ) * (K₂ * (n : ℝ) ^ (1 / (2 * t)) + Real.log (n : ℝ)) :=
          Finset.sum_le_sum fun C _ ↦ hcl_edges i C
        _ = 120 * (∑ C ∈ P.parts, (C.card : ℝ)) *
              (K₂ * (n : ℝ) ^ (1 / (2 * t)) + Real.log (n : ℝ)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        _ = 120 * (n : ℝ) * (K₂ * (n : ℝ) ^ (1 / (2 * t)) + Real.log (n : ℝ)) := by
          rw [← Nat.cast_sum, hsum_card]
    have hterm_le : K₂ * (n : ℝ) ^ (1 / (2 * t)) + Real.log (n : ℝ) ≤
        3 * K₂ * (n : ℝ) ^ (1 / (2 * t)) * Real.log (n : ℝ) := by
      have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * t)) :=
        Real.one_le_rpow (by linarith only [hn2]) (by positivity)
      have hA : K₂ * (n : ℝ) ^ (1 / (2 * t)) ≤
          2 * K₂ * (n : ℝ) ^ (1 / (2 * t)) * Real.log (n : ℝ) := by
        have hKnn : 0 ≤ K₂ * (n : ℝ) ^ (1 / (2 * t)) := by positivity
        nlinarith only [hKnn, hlog2_gt, hlogn_ge]
      have hB : Real.log (n : ℝ) ≤ K₂ * (n : ℝ) ^ (1 / (2 * t)) * Real.log (n : ℝ) := by
        have hK1 : 1 ≤ K₂ * (n : ℝ) ^ (1 / (2 * t)) := by nlinarith only [hK₂, hpow1]
        nlinarith only [hK1, hlogn_pos]
      linarith only [hA, hB]
    have hn_rpow : (n : ℝ) * (n : ℝ) ^ (1 / (2 * t)) = (n : ℝ) ^ (1 + 1 / (2 * t)) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    calc
      ((partGraph i P).edgeSet.ncard : ℝ)
          ≤ 120 * (n : ℝ) * (K₂ * (n : ℝ) ^ (1 / (2 * t)) + Real.log (n : ℝ)) := h1
      _ ≤ 120 * (n : ℝ) * (3 * K₂ * (n : ℝ) ^ (1 / (2 * t)) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hterm_le (by positivity)
      _ = 360 * K₂ * ((n : ℝ) * (n : ℝ) ^ (1 / (2 * t))) * Real.log (n : ℝ) := by ring
      _ = 360 * K₂ * (n : ℝ) ^ (1 + 1 / (2 * t)) * Real.log (n : ℝ) := by rw [hn_rpow]
  -- Union over all partitions in `cov i` and all scales `i ∈ range (H + 1)`.
  let levelGraph : ℕ → SimpleGraph X := fun i ↦ (cov i).toFinset.sup (partGraph i)
  let G : SimpleGraph X := (Finset.range (H + 1)).sup levelGraph
  refine ⟨G, ?_, ?_⟩
  · -- Stretch verification via Mazur + hop bound + Hölder (`main.tex:597-634`).
    rw [isGeometricSpanner_iff_walk]
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
      have hd_ge : d₀ ≤ dist x y := minPosDist_le_dist hX' hxy
      have hd_le : dist x y ≤ (n : ℝ) ^ α * d₀ := by
        have h1 := dist_le_aspectRatio_mul_minPosDist hX' x y
        exact h1.trans (mul_le_mul_of_nonneg_right hΦ hd₀.le)
      have hratio_ge1 : 1 ≤ dist x y / d₀ := (one_le_div hd₀).mpr hd_ge
      let i : ℕ := ⌈Real.logb 2 (dist x y / d₀)⌉₊
      have hi_le_H : i ≤ H := by
        refine Nat.ceil_mono ?_
        have h1 : Real.logb 2 (dist x y / d₀) ≤ Real.logb 2 ((n : ℝ) ^ α) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) ((div_le_iff₀ hd₀).mpr hd_le)
        rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at h1
      have hd_le_scale : dist x y ≤ (2 : ℝ) ^ i * d₀ := by
        have h1 : Real.logb 2 (dist x y / d₀) ≤ (i : ℝ) := Nat.le_ceil _
        have h2 : (2 : ℝ) ^ (Real.logb 2 (dist x y / d₀)) ≤ (2 : ℝ) ^ (i : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h2
        exact (div_le_iff₀ hd₀).mp h2
      have hscale_le_2d : (2 : ℝ) ^ i * d₀ ≤ 2 * dist x y := by
        by_cases hi0 : i = 0
        · rw [hi0, pow_zero, one_mul]; linarith only [hd_ge, hd_pos]
        · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          have hlog_nn : 0 ≤ Real.logb 2 (dist x y / d₀) :=
            Real.logb_nonneg (by norm_num) hratio_ge1
          have hlt : ((i - 1 : ℕ) : ℝ) < Real.logb 2 (dist x y / d₀) := by
            have h1 := Nat.ceil_lt_add_one hlog_nn
            have h2 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
            linarith only [h1, h2]
          have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at hpow
          have h2i : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega]
            rw [pow_succ]; ring
          have hdiv := (lt_div_iff₀ hd₀).mp hpow
          rw [h2i]
          linarith only [hdiv]
      obtain ⟨P, hPcov, hPsame⟩ := hcov_hit i x y hd_le_scale
      obtain ⟨C, hCP, hxC, hyC⟩ := samePart_iff.mp hPsame
      have hC2 : 2 ≤ C.card := by
        have hpair : ({x, y} : Finset X) ⊆ C := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card hpair
        rwa [Finset.card_pair hxy] at h2
      have hCdiam : ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ τ * ((2 : ℝ) ^ i * d₀) :=
        isBoundedDiamPartition_iff.mp (hcov_diam i P hPcov) C hCP
      let Δi : ℝ := τ * ((2 : ℝ) ^ i * d₀)
      have hΔi_pos : 0 < Δi := by positivity
      have hspec :=
        exists_cluster_mazur_hop_spanner hp2 hs hK₂ hl2 ht hΔi_pos C hC2 hCdiam
      let G_C : SimpleGraph C := hspec.choose
      obtain ⟨wC, hwC_len, hwC_pow⟩ := hspec.choose_spec.2 ⟨x, hxC⟩ ⟨y, hyC⟩
      have hGC_le_G : liftGraph C G_C ≤ G := by
        have h1 : liftGraph C G_C = clusterGraph i C := by
          dsimp only [clusterGraph]
          have hcond : 2 ≤ C.card ∧ ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ Δi := ⟨hC2, hCdiam⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
        have h2 : clusterGraph i C ≤ partGraph i P := Finset.le_sup (f := clusterGraph i) hCP
        have h3 : partGraph i P ≤ levelGraph i :=
          Finset.le_sup (f := partGraph i) (List.mem_toFinset.mpr hPcov)
        have h4 : levelGraph i ≤ G :=
          Finset.le_sup (f := levelGraph) (Finset.mem_range.mpr (by omega))
        exact h1 ▸ (h2.trans (h3.trans h4))
      obtain ⟨wG, -, hwG_eq⟩ := liftGraph_walk_of_le hGC_le_G hxC hyC wC
      refine ⟨wG, ?_⟩
      rw [hwG_eq]
      -- Apply Hölder + Mazur bound + `Δi ≤ 2 √2 C_d √t dist x y`.
      have hq_gt1 : (1 : ℝ) < pr / 2 := by dsimp only [pr]; linarith
      have hholder := walkWeight_le_rpow_mul_walkWeightPow hq_gt1 wC
      have h1divq : 1 / (pr / 2) = 2 / pr := by field_simp [hp_pos.ne']
      rw [h1divq] at hholder
      have hs2t_ge1 : 1 ≤ s (2 * t) := hs (by linarith)
      have hw_len_le : (wC.length : ℝ) ≤ 10 * s (2 * t) :=
        (Nat.cast_le.mpr hwC_len).trans (Nat.floor_le (by linarith only [hs2t_ge1]))
      have h2Δ_le : 2 * Δi ≤ (4 * Real.sqrt 2 * C_d) * Real.sqrt t * dist x y := by
        have hsq_le : Real.sqrt t' ≤ Real.sqrt 2 * Real.sqrt t := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt ht'_le_2t
        have h1 : 2 * Δi ≤ 2 * τ * (2 * dist x y) := by
          dsimp only [Δi]
          nlinarith only [hscale_le_2d, hτ_pos]
        dsimp only [τ] at h1
        have h2 : 4 * C_d * Real.sqrt t' * dist x y ≤
            4 * C_d * (Real.sqrt 2 * Real.sqrt t) * dist x y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hd_pos.le
        linarith only [h1, h2]
      have hwp_nn : 0 ≤ walkWeightPow (pr / 2) wC :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _
      have halg := mazur_holder_stretch_algebra hp2 hCd_pos ht hs2t_ge1 hΔi_pos hd_pos
        (Nat.cast_nonneg _) hwp_nn hw_len_le hwC_pow h2Δ_le
      exact hholder.trans halg
  · -- Edge count bound (`main.tex:590-595`): `≤ 12960 α K₂ n^{1 + 1/t} (log n)^3`.
    have hlevel_edges : ∀ i : ℕ, ((levelGraph i).edgeSet.ncard : ℝ) ≤
        2160 * K₂ * (n : ℝ) ^ (1 + 1 / t) * (Real.log (n : ℝ)) ^ 2 := by
      intro i
      have hnat : (levelGraph i).edgeSet.ncard ≤
          ∑ P ∈ (cov i).toFinset, (partGraph i P).edgeSet.ncard :=
        finset_sup_edgeSet_ncard_le (cov i).toFinset (partGraph i)
      have hlen_le : ((cov i).toFinset.card : ℝ) ≤
          6 * (n : ℝ) ^ (1 / (2 * t)) * Real.log (n : ℝ) := by
        have h1 : (cov i).toFinset.card ≤ (cov i).length := List.toFinset_card_le (cov i)
        have h2 : ((cov i).length : ℝ) ≤ (2 / η) * Real.log (n : ℝ) + 1 := by
          have hfl := Nat.floor_le (show 0 ≤ (2 / η) * Real.log (n : ℝ) by positivity)
          have hc : ((cov i).length : ℝ) ≤ (⌊(2 / η) * Real.log (n : ℝ)⌋₊ : ℝ) + 1 := by
            exact_mod_cast hcov_len i
          linarith only [hfl, hc]
        have h3 : (2 / η) * Real.log (n : ℝ) ≤
            4 * (n : ℝ) ^ (1 / (2 * t)) * Real.log (n : ℝ) := by
          have h2η : 2 / η = 2 * (n : ℝ) ^ (1 / t') := by rw [div_eq_mul_one_div, hinv_η]
          rw [h2η]
          nlinarith only [hn_rpow_t'_le, hlogn_pos]
        have h4 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / (2 * t)) * Real.log (n : ℝ) := by
          have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * t)) :=
            Real.one_le_rpow (by linarith only [hn2]) (by positivity)
          nlinarith only [hge1, hlog2_gt, hlogn_ge]
        have h1r : ((cov i).toFinset.card : ℝ) ≤ ((cov i).length : ℝ) := by exact_mod_cast h1
        linarith only [h1r, h2, h3, h4]
      have hpow_comb : (n : ℝ) ^ (1 / (2 * t)) * (n : ℝ) ^ (1 + 1 / (2 * t)) =
          (n : ℝ) ^ (1 + 1 / t) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; field_simp [(by linarith only [ht] : t ≠ 0)]; ring
      calc
        ((levelGraph i).edgeSet.ncard : ℝ)
            ≤ ∑ P ∈ (cov i).toFinset, ((partGraph i P).edgeSet.ncard : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ _P ∈ (cov i).toFinset,
              360 * K₂ * (n : ℝ) ^ (1 + 1 / (2 * t)) * Real.log (n : ℝ) :=
          Finset.sum_le_sum fun P _ ↦ hpart_edges i P
        _ = ((cov i).toFinset.card : ℝ) *
              (360 * K₂ * (n : ℝ) ^ (1 + 1 / (2 * t)) * Real.log (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * (n : ℝ) ^ (1 / (2 * t)) * Real.log (n : ℝ)) *
              (360 * K₂ * (n : ℝ) ^ (1 + 1 / (2 * t)) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hlen_le (by positivity)
        _ = 2160 * K₂ * ((n : ℝ) ^ (1 / (2 * t)) * (n : ℝ) ^ (1 + 1 / (2 * t))) *
              (Real.log (n : ℝ)) ^ 2 := by ring
        _ = 2160 * K₂ * (n : ℝ) ^ (1 + 1 / t) * (Real.log (n : ℝ)) ^ 2 := by rw [hpow_comb]
    have hH1_le : ((H + 1 : ℕ) : ℝ) ≤ 6 * α * Real.log (n : ℝ) := by
      have hceil : (H : ℝ) < α * Real.logb 2 (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by linarith))
      have hlogb : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith only [hlog2_gt, hlogn_pos]
      have h2le : (2 : ℝ) ≤ 4 * α * Real.log (n : ℝ) := by
        have : 1 ≤ 2 * Real.log (n : ℝ) := by linarith only [hlog2_gt, hlogn_ge]
        nlinarith only [this, hα]
      push_cast
      nlinarith only [hceil, hlogb, h2le, hα]
    have hG_nat : G.edgeSet.ncard ≤ ∑ i ∈ Finset.range (H + 1), (levelGraph i).edgeSet.ncard :=
      finset_sup_edgeSet_ncard_le (Finset.range (H + 1)) levelGraph
    calc
      (G.edgeSet.ncard : ℝ)
          ≤ ∑ i ∈ Finset.range (H + 1), ((levelGraph i).edgeSet.ncard : ℝ) := by
        exact_mod_cast hG_nat
      _ ≤ ∑ _i ∈ Finset.range (H + 1),
            2160 * K₂ * (n : ℝ) ^ (1 + 1 / t) * (Real.log (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hlevel_edges i
      _ = ((H + 1 : ℕ) : ℝ) *
            (2160 * K₂ * (n : ℝ) ^ (1 + 1 / t) * (Real.log (n : ℝ)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (6 * α * Real.log (n : ℝ)) *
            (2160 * K₂ * (n : ℝ) ^ (1 + 1 / t) * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hH1_le
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hK₂]))
            (Real.rpow_nonneg hn_pos.le _)) (sq_nonneg _))
      _ = 12960 * α * K₂ * (n : ℝ) ^ (1 + 1 / t) * (Real.log (n : ℝ)) ^ 3 := by ring

end LpFromL2

/-! ### 4. Unconditional Non-Vacuity Witness via Greedy Spanner and Moore Bound -/

section NonVacuity

/-- Unconditional non-vacuity witness for **Theorem 4.3** (`lp_spanner_from_l2_spanner`) on
`p = 3`, `α = 1`, `t = 1`, and the `4`-point set `{0, 1, 2, 3} ⊂ ℓ_3^1` (aspect ratio `3 ≤ 4^1`),
discharging the `ℓ_2`-spanner hypothesis unconditionally via the greedy spanner + Moore bound
(`s(t) = 2 ⌈t⌉₊ + 1`, `K₂ = 2`). -/
theorem nonvacuity_lp_from_l2 :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    let X : Finset (PiLp (3 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ)) :=
      (Finset.range 4).image fun k : ℕ ↦ WithLp.toLp (3 : ℝ≥0∞) (fun _ ↦ (k : ℝ))
    ∃ C_s ≥ (1 : ℝ), ∃ C_e ≥ (1 : ℝ), ∃ G : SimpleGraph X,
      IsGeometricSpanner G (C_s * (1 : ℝ) ^ (1 / 2 - 1 / (3 : ℝ≥0∞).toReal) * 5) ∧
      (G.edgeSet.ncard : ℝ) ≤ C_e * (4 : ℝ) ^ (1 + 1 / (1 : ℝ)) * (Real.log 4) ^ 3 := by
  classical
  intro _ X
  have hp2 : (2 : ℝ) < (3 : ℝ≥0∞).toReal := by norm_num
  let s : ℝ → ℝ := fun t ↦ 2 * (⌈t⌉₊ : ℝ) + 1
  have hs : ∀ {t : ℝ}, 1 ≤ t → 1 ≤ s t := fun {t} _ ↦ by
    dsimp only [s]; have : (0 : ℝ) ≤ (⌈t⌉₊ : ℝ) := Nat.cast_nonneg _; linarith
  have hl2 : ∀ (d : ℕ) (Y : Finset (EuclideanSpace ℝ (Fin d))) {t : ℝ}, 1 ≤ t →
      ∃ G : SimpleGraph Y,
        IsGeometricSpanner G (s t) ∧
        (G.edgeSet.ncard : ℝ) ≤ 2 * (Y.card : ℝ) ^ (1 + 1 / t) :=
    fun _ Y _ ht ↦ exists_greedy_spanner_moore Y ht
  obtain ⟨C_s, hCs, hMain⟩ := lp_spanner_from_l2_spanner (p := (3 : ℝ≥0∞)) hp2 hs
    (K₂ := 2) (by norm_num) hl2
  obtain ⟨C_e, hCe, hAlpha⟩ := hMain (α := 1) le_rfl
  let pt : ℕ → PiLp (3 : ℝ≥0∞) (fun _ : Fin 1 ↦ ℝ) :=
    fun k ↦ WithLp.toLp (3 : ℝ≥0∞) (fun _ ↦ (k : ℝ))
  have hdist_pt : ∀ j k : ℕ, dist (pt j) (pt k) = |(j : ℝ) - (k : ℝ)| := fun j k ↦ by
    have h3 : (0 : ℝ) < (3 : ℝ≥0∞).toReal := by norm_num
    rw [dist_eq_norm, PiLp.norm_eq_sum h3]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, pt,
      Real.norm_eq_abs, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel h3.ne', Real.rpow_one]
  have hpt_inj : Function.Injective pt := fun j k h ↦ by
    have h0 : dist (pt j) (pt k) = 0 := by rw [h, dist_self]
    rw [hdist_pt, abs_eq_zero, sub_eq_zero] at h0
    exact_mod_cast h0
  have hX_card : X.card = 4 := by
    change ((Finset.range 4).image pt).card = 4
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  have hX2 : 2 ≤ X.card := by omega
  have hΦ_le : aspectRatio (X := X) (by rwa [Fintype.card_coe]) ≤ (X.card : ℝ) ^ (1 : ℝ) := by
    have hX' : 2 ≤ Fintype.card X := by rwa [Fintype.card_coe]
    have hlb : ∀ u v : X, u ≠ v → (1 : ℝ) ≤ dist u v := by
      intro u v huv
      rcases Finset.mem_image.mp u.property with ⟨j, _, hj⟩
      rcases Finset.mem_image.mp v.property with ⟨k, _, hk⟩
      have hjk : j ≠ k := fun h ↦ huv (Subtype.ext (by rw [← hj, ← hk, h]))
      change 1 ≤ dist u.val v.val
      rw [← hj, ← hk, hdist_pt]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hub : ∀ u v : X, u ≠ v → dist u v ≤ 3 := by
      intro u v _
      rcases Finset.mem_image.mp u.property with ⟨j, hj, hju⟩
      rcases Finset.mem_image.mp v.property with ⟨k, hk, hkv⟩
      rw [Finset.mem_range] at hj hk
      change dist u.val v.val ≤ 3
      rw [← hju, ← hkv, hdist_pt]
      have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast (by omega : j ≤ 3)
      have hkr : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    have hle3 : aspectRatio hX' ≤ 3 / 1 := aspectRatio_le hX' (by norm_num) hlb hub
    conv_rhs => rw [hX_card, Real.rpow_one]
    exact hle3.trans (by norm_num)
  obtain ⟨G, hGspan, hGedges⟩ := hAlpha 1 X hX2 hΦ_le (t := 1) le_rfl
  have hs2 : s (2 * (1 : ℝ)) = 5 := by
    dsimp only [s]
    have hceil2 : ⌈(2 * 1 : ℝ)⌉₊ = 2 := by norm_num
    rw [hceil2]; norm_num
  rw [hs2] at hGspan
  rw [hX_card] at hGedges
  exact ⟨C_s, hCs, C_e, hCe, G, hGspan, hGedges⟩

end NonVacuity

end Papers.arxiv_2608_08706
