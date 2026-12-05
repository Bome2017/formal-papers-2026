module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Pfaffelhuber, "Optimal strategies in
   the all-heads coin game", arXiv:2604.22991, https://arxiv.org/abs/2604.22991. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22991.Game
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The All-Heads Coin Game: Deficit and First-Order Perturbation Near `p = 1 / 2`

This module defines the deficit $\Delta_{n, p} = \tfrac{1}{2} - w_{n, p}$ below the fair-coin
winning probability, derives its Bellman recursion and sign properties for $p < \tfrac{1}{2}$ and
$p > \tfrac{1}{2}$, defines the exact rational and real first-order perturbation coefficients
$c_n$, proves the first-order expansion $\Delta_{n, 1/2 - \delta} = c_n \delta + O(\delta^2)$ as
$\delta \to 0^+$, and evaluates $c_1, \dots, c_6$.

## Main declarations

- `Papers.arxiv_2604_22991.deficit`: the deficit $\Delta_{n, p} = 1 / 2 - w_{n, p}$, together with
  `deficit_zero`, `deficit_one`, `deficit_half`, `deficit_succ`, and `deficit_rec`.
- `Papers.arxiv_2604_22991.deficit_pos_of_lt_half`,
  `Papers.arxiv_2604_22991.deficit_neg_of_gt_half`: strict sign of the deficit away from
  $p = 1 / 2$.
- `Papers.arxiv_2604_22991.firstOrderCoeffRat`, `Papers.arxiv_2604_22991.firstOrderCoeff`:
  rational and real first-order perturbation coefficients $c_n$, with recursion lemmas
  `firstOrderCoeffRat_succ_succ`, `firstOrderCoeff_succ_succ`, and `firstOrderCoeff_rec`.
- `Papers.arxiv_2604_22991.deficit_first_order_bound`,
  `Papers.arxiv_2604_22991.deficit_first_order`: quantitative $O(\delta^2)$ error bound and
  asymptotic expansion $\Delta_{n, 1/2 - \delta} - c_n \delta = O(\delta^2)$ as $\delta \to 0^+$.
- `Papers.arxiv_2604_22991.firstOrderCoeff_two` through
  `Papers.arxiv_2604_22991.firstOrderCoeff_six` and
  `Papers.arxiv_2604_22991.firstOrderCoeff_small_chain`: exact rational values and chain
  inequalities $c_1 < c_2 < c_3 < c_4 < c_5$ and $c_6 < c_4$.

## Source correspondence

- `manuscript.tex` (`arXiv:2604.22991`):
  - Section 4.1: `\label{def:deficit}`, `\label{eq:delta-rec}`.
  - Section 4.2: `\label{prop:cn}`, `\label{ex:cn-small}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_22991

public section

open Filter Finset

private lemma sup'_const_sub {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : ℝ) (f : ι → ℝ) :
    s.sup' hs (fun m => c - f m) = c - s.inf' hs f := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun m hm => sub_le_sub_left (Finset.inf'_le f hm) c
  · rw [sub_le_comm]
    exact Finset.le_inf' _ _ fun m hm => sub_le_comm.mpr (Finset.le_sup' (fun r => c - f r) hm)

private lemma abs_inf'_sub_inf'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ)
    {B : ℝ} (h : ∀ k ∈ s, |f k - g k| ≤ B) :
    |s.inf' hs f - s.inf' hs g| ≤ B := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk, hgk⟩ := Finset.exists_mem_eq_inf' hs g
    have hfk : f k - g k ≤ B := (abs_sub_le_iff.mp (h k hk)).1
    have hinf : s.inf' hs f ≤ f k := Finset.inf'_le f hk
    linarith
  · obtain ⟨k, hk, hfk⟩ := Finset.exists_mem_eq_inf' hs f
    have hgk : g k - f k ≤ B := (abs_sub_le_iff.mp (h k hk)).2
    have hinf : s.inf' hs g ≤ g k := Finset.inf'_le g hk
    linarith

/-! ### Section 4.1: The deficit and its recursion -/

/-- The deficit $\Delta_{n, p} = \tfrac{1}{2} - w_{n, p}$ relative to the fair-coin winning
probability. -/
@[expose] noncomputable def deficit (n : ℕ) (p : ℝ) : ℝ :=
  1 / 2 - optWinProb n p

/-- Unfolding lemma for `deficit`. -/
theorem deficit_def (n : ℕ) (p : ℝ) : deficit n p = 1 / 2 - optWinProb n p :=
  rfl

/-- At `n = 0`, the convention `optWinProb 0 p = 1` gives `deficit 0 p = -1 / 2`. -/
@[simp]
theorem deficit_zero (p : ℝ) : deficit 0 p = -1 / 2 := by
  rw [deficit_def, optWinProb_zero]
  norm_num

/-- At `n = 1`, `optWinProb 1 p = p` gives `deficit 1 p = 1 / 2 - p`. -/
@[simp]
theorem deficit_one (p : ℝ) : deficit 1 p = 1 / 2 - p := by
  rw [deficit_def, optWinProb_one]

/-- At the fair coin `p = 1 / 2`, the deficit vanishes for every `n ≥ 1`. -/
theorem deficit_half (n : ℕ) (hn : 1 ≤ n) : deficit n (1 / 2) = 0 := by
  rw [deficit_def, optWinProb_half n hn, sub_self]

/-- Bellman recursion for `deficit` at `n + 1`. -/
theorem deficit_succ (n : ℕ) (p : ℝ) :
    deficit (n + 1) p =
      ((1 - p) ^ (n + 1) - p ^ (n + 1)) / 2 +
        ∑ j ∈ Finset.Icc 1 n,
          (Nat.choose (n + 1) j : ℝ) * p ^ (n + 1 - j) * (1 - p) ^ j *
            ((insert j (Finset.Icc j n)).inf' (Finset.insert_nonempty _ _)
              (fun m => deficit m p)) := by
  rw [deficit_def, optWinProb_succ]
  have hsup :
      ∀ j : ℕ,
        (insert j (Finset.Icc j n)).sup' (Finset.insert_nonempty _ _)
            (fun m => optWinProb m p) =
          1 / 2 -
            (insert j (Finset.Icc j n)).inf' (Finset.insert_nonempty _ _)
              (fun m => deficit m p) := by
    intro j
    have hfun : (fun m => optWinProb m p) = (fun m => 1 / 2 - deficit m p) := by
      ext m
      rw [deficit_def]
      ring
    rw [hfun, sup'_const_sub]
  have hsum :
      (∑ j ∈ Finset.Icc 1 n,
        (Nat.choose (n + 1) j : ℝ) * p ^ (n + 1 - j) * (1 - p) ^ j *
          ((insert j (Finset.Icc j n)).sup' (Finset.insert_nonempty _ _)
            (fun m => optWinProb m p))) =
      (1 / 2 : ℝ) *
          (∑ j ∈ Finset.Icc 1 n,
            (Nat.choose (n + 1) j : ℝ) * p ^ (n + 1 - j) * (1 - p) ^ j) -
        ∑ j ∈ Finset.Icc 1 n,
          (Nat.choose (n + 1) j : ℝ) * p ^ (n + 1 - j) * (1 - p) ^ j *
            ((insert j (Finset.Icc j n)).inf' (Finset.insert_nonempty _ _)
              (fun m => deficit m p)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsup j]
    ring
  have hbin := sum_Icc_choose_prob (n + 1) (by omega) p
  rw [Nat.add_sub_cancel] at hbin
  rw [hsum, hbin]
  ring

/-- Bellman recursion for `deficit` at any `n ≥ 1`. -/
theorem deficit_rec (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    deficit n p =
      ((1 - p) ^ n - p ^ n) / 2 +
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n j : ℝ) * p ^ (n - j) * (1 - p) ^ j *
            ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
              (fun m => deficit m p)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact deficit_succ m p

/-- For `0 < p < 1 / 2`, the deficit `deficit n p` is strictly positive for all `n ≥ 1`. -/
theorem deficit_pos_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (n : ℕ) (hn : 1 ≤ n) : 0 < deficit n p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [deficit_succ]
      have hplt : p < 1 - p := by linarith
      have hpow : p ^ (m + 1) < (1 - p) ^ (m + 1) :=
        pow_lt_pow_left₀ hplt hp0.le (Nat.succ_ne_zero m)
      have hfirst : 0 < ((1 - p) ^ (m + 1) - p ^ (m + 1)) / 2 := by linarith
      have hsum :
          0 ≤ ∑ j ∈ Finset.Icc 1 m,
            (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j *
              ((insert j (Finset.Icc j m)).inf' (Finset.insert_nonempty _ _)
                (fun r => deficit r p)) := by
        refine Finset.sum_nonneg fun j hj => ?_
        have hjm := Finset.mem_Icc.mp hj
        have hq0 : 0 < 1 - p := by linarith
        refine mul_nonneg (by positivity) ?_
        refine Finset.le_inf' _ _ fun r hr => ?_
        rcases Finset.mem_insert.mp hr with heq | hr'
        · rw [heq]
          exact (ih j (by omega) hjm.1).le
        · have hrm := Finset.mem_Icc.mp hr'
          exact (ih r (by omega) (by omega)).le
      linarith

/-- For `1 / 2 < p < 1`, the deficit `deficit n p` is strictly negative for all `n ≥ 1`. -/
theorem deficit_neg_of_gt_half {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 1 ≤ n) : deficit n p < 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [deficit_succ]
      have hq0 : 0 < 1 - p := by linarith
      have hqlt : 1 - p < p := by linarith
      have hpow : (1 - p) ^ (m + 1) < p ^ (m + 1) :=
        pow_lt_pow_left₀ hqlt hq0.le (Nat.succ_ne_zero m)
      have hfirst : ((1 - p) ^ (m + 1) - p ^ (m + 1)) / 2 < 0 := by linarith
      have hsum :
          (∑ j ∈ Finset.Icc 1 m,
            (Nat.choose (m + 1) j : ℝ) * p ^ (m + 1 - j) * (1 - p) ^ j *
              ((insert j (Finset.Icc j m)).inf' (Finset.insert_nonempty _ _)
                (fun r => deficit r p))) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hjm := Finset.mem_Icc.mp hj
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        have hinf :
            (insert j (Finset.Icc j m)).inf' (Finset.insert_nonempty _ _)
              (fun r => deficit r p) ≤ deficit j p :=
          Finset.inf'_le (fun r => deficit r p) (Finset.mem_insert_self j _)
        exact hinf.trans (ih j (by omega) hjm.1).le
      linarith

/-! ### Section 4.2: First-order perturbation expansion -/

/-- Exact rational first-order perturbation coefficient $c_n \in \mathbb{Q}$, defined by strong
recursion with $c_0 = 0$, $c_1 = 1$, and
$c_n = \frac{n}{2^{n-1}} + \frac{1}{2^n} \sum_{j=1}^{n-1} \binom{n}{j} \min_{j \le m \le n-1} c_m$
for $n \ge 2$. -/
def firstOrderCoeffRat : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      ((n + 2 : ℕ) : ℚ) / 2 ^ (n + 1) +
        (1 / 2 ^ (n + 2)) *
          ∑ j ∈ (Finset.Icc 1 (n + 1)).attach,
            ((Nat.choose (n + 2) j.1 : ℕ) : ℚ) *
              ((Finset.Icc j.1 (n + 1)).attach.inf'
                (Finset.attach_nonempty_iff.mpr
                  (Finset.nonempty_Icc.mpr (Finset.mem_Icc.mp j.2).2))
                (fun m => firstOrderCoeffRat m.1))
termination_by n => n
decreasing_by
  have hm := (Finset.mem_Icc.mp m.2).2
  omega

/-- Unfolded recursion for `firstOrderCoeffRat` at `n + 2`. -/
theorem firstOrderCoeffRat_succ_succ (n : ℕ) :
    firstOrderCoeffRat (n + 2) =
      ((n + 2 : ℕ) : ℚ) / 2 ^ (n + 1) +
        (1 / 2 ^ (n + 2)) *
          ∑ j ∈ Finset.Icc 1 (n + 1),
            ((Nat.choose (n + 2) j : ℕ) : ℚ) *
              ((insert j (Finset.Icc j (n + 1))).inf' (Finset.insert_nonempty _ _)
                firstOrderCoeffRat) := by
  rw [firstOrderCoeffRat]
  congr 1
  congr 1
  rw [← Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun j =>
    ((Nat.choose (n + 2) j : ℕ) : ℚ) *
      ((insert j (Finset.Icc j (n + 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeffRat))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.1 ≤ n + 1 := (Finset.mem_Icc.mp j.2).2
  congr 1
  have hins : insert j.1 (Finset.Icc j.1 (n + 1)) = Finset.Icc j.1 (n + 1) :=
    Finset.insert_eq_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩)
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun m hm => ?_
    have hm' : m ∈ Finset.Icc j.1 (n + 1) := hins ▸ hm
    exact Finset.inf'_le (fun r : { x // x ∈ Finset.Icc j.1 (n + 1) } => firstOrderCoeffRat r.1)
      (Finset.mem_attach _ ⟨m, hm'⟩)
  · refine Finset.le_inf' _ _ fun m _ => ?_
    exact Finset.inf'_le firstOrderCoeffRat (Finset.mem_insert_of_mem m.2)

/-- Real first-order perturbation coefficient $c_n \in \mathbb{R}$, defined as the cast of
`firstOrderCoeffRat n`. -/
@[expose] noncomputable def firstOrderCoeff (n : ℕ) : ℝ :=
  (firstOrderCoeffRat n : ℝ)

/-- Unfolding lemma for `firstOrderCoeff`. -/
theorem firstOrderCoeff_def (n : ℕ) : firstOrderCoeff n = (firstOrderCoeffRat n : ℝ) :=
  rfl

/-- At `n = 0`, `firstOrderCoeff 0 = 0`. -/
@[simp]
theorem firstOrderCoeff_zero : firstOrderCoeff 0 = 0 := by
  simp [firstOrderCoeff_def, firstOrderCoeffRat]

/-- At `n = 1`, `firstOrderCoeff 1 = 1`. -/
@[simp]
theorem firstOrderCoeff_one : firstOrderCoeff 1 = 1 := by
  simp [firstOrderCoeff_def, firstOrderCoeffRat]

private lemma rat_cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ((∑ i ∈ s, f i : ℚ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Rat.cast_add, ih, Finset.sum_insert ha]

/-- Recursion for `firstOrderCoeff` at `n + 2`. -/
theorem firstOrderCoeff_succ_succ (n : ℕ) :
    firstOrderCoeff (n + 2) =
      ((n + 2 : ℕ) : ℝ) / 2 ^ (n + 1) +
        (1 / 2 ^ (n + 2)) *
          ∑ j ∈ Finset.Icc 1 (n + 1),
            (Nat.choose (n + 2) j : ℝ) *
              ((insert j (Finset.Icc j (n + 1))).inf' (Finset.insert_nonempty _ _)
                firstOrderCoeff) := by
  rw [firstOrderCoeff_def, firstOrderCoeffRat_succ_succ]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one,
    Rat.cast_natCast, rat_cast_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.apply_inf'_eq_inf'_comp _ (Rat.cast : ℚ → ℝ)
    (fun _ _ => Rat.cast_mono.map_min)

/-- Recursion for `firstOrderCoeff` at any `n ≥ 2`. -/
theorem firstOrderCoeff_rec (n : ℕ) (hn : 2 ≤ n) :
    firstOrderCoeff n =
      (n : ℝ) / 2 ^ (n - 1) +
        (1 / 2 ^ n) *
          ∑ j ∈ Finset.Icc 1 (n - 1),
            (Nat.choose n j : ℝ) *
              ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                firstOrderCoeff) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact firstOrderCoeff_succ_succ m

private lemma abs_half_add_pow_sub_linear (m : ℕ) :
    ∃ K ≥ 0, ∀ δ : ℝ, |δ| ≤ 1 / 2 →
      |(1 / 2 + δ) ^ (m + 1) - (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ)| ≤
        K * δ ^ 2 := by
  induction m with
  | zero =>
      refine ⟨0, le_rfl, fun δ _ => ?_⟩
      have hzero : (1 / 2 + δ) ^ (0 + 1) - (1 / 2 ^ (0 + 1) + ((0 + 1 : ℕ) : ℝ) / 2 ^ 0 * δ) =
          0 := by
        norm_num
      rw [hzero, abs_zero]
      norm_num
  | succ m ih =>
      obtain ⟨K, hK0, hK⟩ := ih
      refine ⟨K + ((m + 1 : ℕ) : ℝ) / 2 ^ m, by positivity, fun δ hδ => ?_⟩
      have hhalf_abs : |1 / 2 + δ| ≤ 1 := by
        have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        linarith [abs_add_le (1 / 2 : ℝ) δ]
      have hid :
          (1 / 2 + δ) ^ (m + 2) - (1 / 2 ^ (m + 2) + ((m + 2 : ℕ) : ℝ) / 2 ^ (m + 1) * δ) =
            (1 / 2 + δ) *
                ((1 / 2 + δ) ^ (m + 1) -
                  (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ)) +
              ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ ^ 2 := by
        push_cast
        ring
      rw [hid]
      have h1 :
          |(1 / 2 + δ) *
              ((1 / 2 + δ) ^ (m + 1) -
                (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ))| ≤
            K * δ ^ 2 := by
        rw [abs_mul]
        calc
          |1 / 2 + δ| *
              |(1 / 2 + δ) ^ (m + 1) -
                (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ)|
            ≤ 1 * (K * δ ^ 2) :=
              mul_le_mul hhalf_abs (hK δ hδ) (abs_nonneg _) zero_le_one
          _ = K * δ ^ 2 := one_mul _
      have h2 : |((m + 1 : ℕ) : ℝ) / 2 ^ m * δ ^ 2| = ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ ^ 2 :=
        abs_of_nonneg (by positivity)
      calc
        |(1 / 2 + δ) *
              ((1 / 2 + δ) ^ (m + 1) -
                (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ)) +
            ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ ^ 2|
          ≤ |(1 / 2 + δ) *
              ((1 / 2 + δ) ^ (m + 1) -
                (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ))| +
            |((m + 1 : ℕ) : ℝ) / 2 ^ m * δ ^ 2| := abs_add_le _ _
        _ ≤ K * δ ^ 2 + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ ^ 2 := by linarith
        _ = (K + ((m + 1 : ℕ) : ℝ) / 2 ^ m) * δ ^ 2 := by ring

private lemma abs_half_diff_pow_sub_linear (n : ℕ) (hn : 1 ≤ n) :
    ∃ K ≥ 0, ∀ δ : ℝ, |δ| ≤ 1 / 2 →
      |((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 - (n : ℝ) / 2 ^ (n - 1) * δ| ≤ K * δ ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := abs_half_add_pow_sub_linear m
  refine ⟨K, hK0, fun δ hδ => ?_⟩
  have hneg : |-δ| ≤ 1 / 2 := by simpa using hδ
  have hplus := hK δ hδ
  have hminus := hK (-δ) hneg
  have hid :
      ((1 / 2 + δ) ^ (m + 1) - (1 / 2 - δ) ^ (m + 1)) / 2 -
          ((m + 1 : ℕ) : ℝ) / 2 ^ (m + 1 - 1) * δ =
        (((1 / 2 + δ) ^ (m + 1) -
            (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ)) -
          ((1 / 2 + (-δ)) ^ (m + 1) -
            (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * (-δ)))) / 2 := by
    rw [Nat.add_sub_cancel]
    ring
  rw [hid, abs_div, abs_two]
  have hsub :
      |((1 / 2 + δ) ^ (m + 1) - (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * δ)) -
          ((1 / 2 + (-δ)) ^ (m + 1) -
            (1 / 2 ^ (m + 1) + ((m + 1 : ℕ) : ℝ) / 2 ^ m * (-δ)))| ≤
        K * δ ^ 2 + K * (-δ) ^ 2 :=
    (abs_sub _ _).trans (add_le_add hplus hminus)
  have hsq : (-δ) ^ 2 = δ ^ 2 := by ring
  rw [hsq] at hsub
  linarith

private lemma abs_half_add_pow_sub_half_pow (k : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |(1 / 2 + δ) ^ k - 1 / 2 ^ k| ≤ k * |δ| := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hhalf_abs : |1 / 2 + δ| ≤ 1 := by
        have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        linarith [abs_add_le (1 / 2 : ℝ) δ]
      have hpow_le : (1 : ℝ) / 2 ^ k ≤ 1 := by
        have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        exact div_le_one_of_le₀ h1 (by positivity)
      have hid :
          (1 / 2 + δ) ^ (k + 1) - 1 / 2 ^ (k + 1) =
            (1 / 2 + δ) * ((1 / 2 + δ) ^ k - 1 / 2 ^ k) + (1 / 2 ^ k) * δ := by
        ring
      rw [hid]
      calc
        |(1 / 2 + δ) * ((1 / 2 + δ) ^ k - 1 / 2 ^ k) + (1 / 2 ^ k) * δ|
          ≤ |(1 / 2 + δ) * ((1 / 2 + δ) ^ k - 1 / 2 ^ k)| + |(1 / 2 ^ k) * δ| :=
            abs_add_le _ _
        _ = |1 / 2 + δ| * |(1 / 2 + δ) ^ k - 1 / 2 ^ k| + |1 / 2 ^ k| * |δ| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 * (k * |δ|) + 1 * |δ| := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hhalf_abs ih (abs_nonneg _) zero_le_one
            · exact mul_le_mul_of_nonneg_right
                ((abs_of_nonneg (by positivity)).le.trans hpow_le) (abs_nonneg _)
        _ = ((k + 1 : ℕ) : ℝ) * |δ| := by
            push_cast
            ring

private lemma abs_prob_weight_sub_half_pow (n j : ℕ) (hjn : j ≤ n) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |(1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j - 1 / 2 ^ n| ≤ n * |δ| := by
  have hneg : |-δ| ≤ 1 / 2 := by simpa using hδ
  have hhalf_abs : |1 / 2 + δ| ≤ 1 := by
    have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    linarith [abs_add_le (1 / 2 : ℝ) δ]
  have hqpow : |(1 / 2 + δ) ^ j| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hhalf_abs
  have hpow_le : (1 : ℝ) / 2 ^ (n - j) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 ^ (n - j) := one_le_pow₀ (by norm_num)
    exact div_le_one_of_le₀ h1 (by positivity)
  have h2n : (1 : ℝ) / 2 ^ n = (1 / 2 ^ (n - j)) * (1 / 2 ^ j) := by
    rw [← one_div_pow, ← one_div_pow, ← one_div_pow, ← pow_add, Nat.sub_add_cancel hjn]
  have hid :
      (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j - 1 / 2 ^ n =
        ((1 / 2 + (-δ)) ^ (n - j) - 1 / 2 ^ (n - j)) * (1 / 2 + δ) ^ j +
          (1 / 2 ^ (n - j)) * ((1 / 2 + δ) ^ j - 1 / 2 ^ j) := by
    rw [h2n]
    ring
  rw [hid]
  have h1 :
      |((1 / 2 + (-δ)) ^ (n - j) - 1 / 2 ^ (n - j)) * (1 / 2 + δ) ^ j| ≤
        ((n - j : ℕ) : ℝ) * |δ| := by
    rw [abs_mul]
    calc
      |(1 / 2 + (-δ)) ^ (n - j) - 1 / 2 ^ (n - j)| * |(1 / 2 + δ) ^ j|
        ≤ (((n - j : ℕ) : ℝ) * |-δ|) * 1 :=
          mul_le_mul (abs_half_add_pow_sub_half_pow (n - j) hneg) hqpow (abs_nonneg _)
            (by positivity)
      _ = ((n - j : ℕ) : ℝ) * |δ| := by rw [abs_neg, mul_one]
  have h2 :
      |(1 / 2 ^ (n - j)) * ((1 / 2 + δ) ^ j - 1 / 2 ^ j)| ≤ (j : ℝ) * |δ| := by
    rw [abs_mul]
    calc
      |(1 : ℝ) / 2 ^ (n - j)| * |(1 / 2 + δ) ^ j - 1 / 2 ^ j|
        ≤ 1 * ((j : ℝ) * |δ|) :=
          mul_le_mul ((abs_of_nonneg (by positivity)).le.trans hpow_le)
            (abs_half_add_pow_sub_half_pow j hδ) (abs_nonneg _) zero_le_one
      _ = (j : ℝ) * |δ| := one_mul _
  calc
    |((1 / 2 + (-δ)) ^ (n - j) - 1 / 2 ^ (n - j)) * (1 / 2 + δ) ^ j +
        (1 / 2 ^ (n - j)) * ((1 / 2 + δ) ^ j - 1 / 2 ^ j)|
      ≤ |((1 / 2 + (-δ)) ^ (n - j) - 1 / 2 ^ (n - j)) * (1 / 2 + δ) ^ j| +
          |(1 / 2 ^ (n - j)) * ((1 / 2 + δ) ^ j - 1 / 2 ^ j)| := abs_add_le _ _
    _ ≤ ((n - j : ℕ) : ℝ) * |δ| + (j : ℝ) * |δ| := add_le_add h1 h2
    _ = (n : ℝ) * |δ| := by
        rw [Nat.cast_sub hjn]
        ring

/-- Quantitative first-order Taylor bound for the deficit near `p = 1 / 2`: for every `n ≥ 1`,
there exists `C ≥ 0` such that `|deficit n (1 / 2 - δ) - firstOrderCoeff n * δ| ≤ C * δ ^ 2`
for all `0 < δ < 1 / 2`. -/
theorem deficit_first_order_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ C ≥ 0, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      |deficit n (1 / 2 - δ) - firstOrderCoeff n * δ| ≤ C * δ ^ 2 := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | hn2
      · refine ⟨0, le_rfl, fun δ _ _ => ?_⟩
        rw [deficit_one, firstOrderCoeff_one]
        have hzero : 1 / 2 - (1 / 2 - δ) - 1 * δ = 0 := by ring
        rw [hzero, abs_zero]
        norm_num
      · obtain ⟨K, hK0, hK⟩ := abs_half_diff_pow_sub_linear n hn
        have h_ih_set :
            ∀ k ∈ Finset.Icc 1 (n - 1),
              ∃ Ck ≥ 0, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
                |deficit k (1 / 2 - δ) - firstOrderCoeff k * δ| ≤ Ck * δ ^ 2 :=
          fun k hk => ih k (by have := (Finset.mem_Icc.mp hk).2; omega)
            (Finset.mem_Icc.mp hk).1
        choose Ck hCk0 hCk using fun k (hk : k ∈ Finset.Icc 1 (n - 1)) => h_ih_set k hk
        let Cih : ℝ := ∑ k ∈ (Finset.Icc 1 (n - 1)).attach, Ck k.1 k.2
        have hCih0 : 0 ≤ Cih := Finset.sum_nonneg fun k _ => hCk0 k.1 k.2
        have hCih_le :
            ∀ k (hk : k ∈ Finset.Icc 1 (n - 1)), Ck k hk ≤ Cih := by
          intro k hk
          exact Finset.single_le_sum (fun r _ => hCk0 r.1 r.2)
            (Finset.mem_attach (Finset.Icc 1 (n - 1)) ⟨k, hk⟩)
        let cMin : ℕ → ℝ := fun j =>
          (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _) firstOrderCoeff
        let C : ℝ :=
          K + ∑ j ∈ Finset.Icc 1 (n - 1),
            (Nat.choose n j : ℝ) * (Cih + (n : ℝ) * |cMin j|)
        have hC0 : 0 ≤ C := by
          refine add_nonneg hK0 (Finset.sum_nonneg fun j _ => ?_)
          exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hCih0 (by positivity))
        refine ⟨C, hC0, fun δ hδ0 hδhalf => ?_⟩
        have hδ_abs : |δ| ≤ 1 / 2 := by
          rw [abs_of_pos hδ0]
          exact hδhalf.le
        have hp0 : 0 < 1 / 2 - δ := by linarith
        have hp1 : 1 / 2 - δ < 1 := by linarith
        have hq0 : 0 < 1 - (1 / 2 - δ) := by linarith
        have hq1 : 1 - (1 / 2 - δ) < 1 := by linarith
        rw [deficit_rec n hn (1 / 2 - δ), firstOrderCoeff_rec n hn2]
        have h1m : 1 - (1 / 2 - δ) = 1 / 2 + δ := by ring
        rw [h1m]
        have hlin_id :
            ((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 - ((n : ℝ) / 2 ^ (n - 1)) * δ =
              ((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 - (n : ℝ) / 2 ^ (n - 1) * δ := by
          ring
        have hterm1 :
            |((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 - ((n : ℝ) / 2 ^ (n - 1)) * δ| ≤
              K * δ ^ 2 := by
          rw [hlin_id]
          exact hK δ hδ_abs
        have hsum_id :
            (∑ j ∈ Finset.Icc 1 (n - 1),
              (Nat.choose n j : ℝ) * (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                  (fun m => deficit m (1 / 2 - δ)))) -
            (1 / 2 ^ n) *
              (∑ j ∈ Finset.Icc 1 (n - 1),
                (Nat.choose n j : ℝ) * cMin j) * δ =
            ∑ j ∈ Finset.Icc 1 (n - 1),
              (Nat.choose n j : ℝ) *
                ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                    ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                      (fun m => deficit m (1 / 2 - δ))) -
                  (1 / 2 ^ n) * (cMin j * δ)) := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have hdiff_id :
            ((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 +
                (∑ j ∈ Finset.Icc 1 (n - 1),
                  (Nat.choose n j : ℝ) * (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                    ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                      (fun m => deficit m (1 / 2 - δ)))) -
              ((n : ℝ) / 2 ^ (n - 1) +
                (1 / 2 ^ n) *
                  ∑ j ∈ Finset.Icc 1 (n - 1),
                    (Nat.choose n j : ℝ) * cMin j) * δ =
            (((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 - ((n : ℝ) / 2 ^ (n - 1)) * δ) +
              ∑ j ∈ Finset.Icc 1 (n - 1),
                (Nat.choose n j : ℝ) *
                  ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                      ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                        (fun m => deficit m (1 / 2 - δ))) -
                    (1 / 2 ^ n) * (cMin j * δ)) := by
          rw [← hsum_id]
          ring
        have hterm2 :
            ∀ j ∈ Finset.Icc 1 (n - 1),
              |(1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                  ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                    (fun m => deficit m (1 / 2 - δ))) -
                (1 / 2 ^ n) * (cMin j * δ)| ≤
              (Cih + (n : ℝ) * |cMin j|) * δ ^ 2 := by
          intro j hj
          have hjm := Finset.mem_Icc.mp hj
          have hcmin_mul :
              cMin j * δ =
                (insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                  (fun m => firstOrderCoeff m * δ) :=
            Finset.apply_inf'_eq_inf'_comp _ (fun x : ℝ => x * δ)
              (fun _ _ => (monotone_mul_right_of_nonneg hδ0.le).map_min)
          have hinf_diff :
              |(insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                  (fun m => deficit m (1 / 2 - δ)) -
                cMin j * δ| ≤ Cih * δ ^ 2 := by
            rw [hcmin_mul]
            refine abs_inf'_sub_inf'_le _ _ _ fun k hk => ?_
            have hk_mem : k ∈ Finset.Icc 1 (n - 1) := by
              rcases Finset.mem_insert.mp hk with rfl | hk'
              · exact hj
              · have hkm := Finset.mem_Icc.mp hk'
                exact Finset.mem_Icc.mpr ⟨by omega, hkm.2⟩
            exact (hCk k hk_mem δ hδ0 hδhalf).trans
              (mul_le_mul_of_nonneg_right (hCih_le k hk_mem) (sq_nonneg δ))
          have hwt_nonneg : 0 ≤ (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j := by positivity
          have hwt_le : (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j ≤ 1 := by
            have hp_le : 1 / 2 - δ ≤ 1 := by linarith
            have hq_le : 1 / 2 + δ ≤ 1 := by linarith
            calc
              (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j ≤ 1 * 1 :=
                mul_le_mul (pow_le_one₀ hp0.le hp_le) (pow_le_one₀ (by linarith) hq_le)
                  (by positivity) zero_le_one
              _ = 1 := one_mul 1
          have hwt_diff :
              |(1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j - 1 / 2 ^ n| ≤ (n : ℝ) * δ := by
            simpa [abs_of_pos hδ0] using
              abs_prob_weight_sub_half_pow n j (by omega) hδ_abs
          have hsplit :
              (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                  ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                    (fun m => deficit m (1 / 2 - δ))) -
                (1 / 2 ^ n) * (cMin j * δ) =
              ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j) *
                  ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                    (fun m => deficit m (1 / 2 - δ)) - cMin j * δ) +
                ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j - 1 / 2 ^ n) * (cMin j * δ) := by
            ring
          rw [hsplit]
          have hpart1 :
              |((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j) *
                  ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                    (fun m => deficit m (1 / 2 - δ)) - cMin j * δ)| ≤
                Cih * δ ^ 2 := by
            rw [abs_mul, abs_of_nonneg hwt_nonneg]
            calc
              (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                  |(insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                    (fun m => deficit m (1 / 2 - δ)) - cMin j * δ|
                ≤ 1 * (Cih * δ ^ 2) :=
                  mul_le_mul hwt_le hinf_diff (abs_nonneg _) zero_le_one
              _ = Cih * δ ^ 2 := one_mul _
          have hpart2 :
              |((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j - 1 / 2 ^ n) * (cMin j * δ)| ≤
                (n : ℝ) * |cMin j| * δ ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos hδ0]
            calc
              |(1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j - 1 / 2 ^ n| * (|cMin j| * δ)
                ≤ ((n : ℝ) * δ) * (|cMin j| * δ) :=
                  mul_le_mul_of_nonneg_right hwt_diff (by positivity)
              _ = (n : ℝ) * |cMin j| * δ ^ 2 := by ring
          calc
            |((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j) *
                  ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                    (fun m => deficit m (1 / 2 - δ)) - cMin j * δ) +
                ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j - 1 / 2 ^ n) * (cMin j * δ)|
              ≤ |((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j) *
                    ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                      (fun m => deficit m (1 / 2 - δ)) - cMin j * δ)| +
                  |((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j - 1 / 2 ^ n) * (cMin j * δ)| :=
                abs_add_le _ _
            _ ≤ Cih * δ ^ 2 + (n : ℝ) * |cMin j| * δ ^ 2 := add_le_add hpart1 hpart2
            _ = (Cih + (n : ℝ) * |cMin j|) * δ ^ 2 := by ring
        have hsum_bound :
            |∑ j ∈ Finset.Icc 1 (n - 1),
              (Nat.choose n j : ℝ) *
                ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                    ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                      (fun m => deficit m (1 / 2 - δ))) -
                  (1 / 2 ^ n) * (cMin j * δ))| ≤
            (∑ j ∈ Finset.Icc 1 (n - 1),
              (Nat.choose n j : ℝ) * (Cih + (n : ℝ) * |cMin j|)) * δ ^ 2 := by
          have habs_sum :
              |∑ j ∈ Finset.Icc 1 (n - 1),
                (Nat.choose n j : ℝ) *
                  ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                      ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                        (fun m => deficit m (1 / 2 - δ))) -
                    (1 / 2 ^ n) * (cMin j * δ))| ≤
              ∑ j ∈ Finset.Icc 1 (n - 1),
                |(Nat.choose n j : ℝ) *
                  ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                      ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                        (fun m => deficit m (1 / 2 - δ))) -
                    (1 / 2 ^ n) * (cMin j * δ))| :=
            Finset.le_sum_of_subadditive abs abs_zero.le abs_add_le _ _
          refine habs_sum.trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, Nat.abs_cast]
          calc
            (Nat.choose n j : ℝ) *
                |(1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                    ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                      (fun m => deficit m (1 / 2 - δ))) -
                  (1 / 2 ^ n) * (cMin j * δ)|
              ≤ (Nat.choose n j : ℝ) * ((Cih + (n : ℝ) * |cMin j|) * δ ^ 2) :=
                mul_le_mul_of_nonneg_left (hterm2 j hj) (Nat.cast_nonneg _)
            _ = (Nat.choose n j : ℝ) * (Cih + (n : ℝ) * |cMin j|) * δ ^ 2 := by ring
        change
          |((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 +
              (∑ j ∈ Finset.Icc 1 (n - 1),
                (Nat.choose n j : ℝ) * (1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                  ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                    (fun m => deficit m (1 / 2 - δ)))) -
            ((n : ℝ) / 2 ^ (n - 1) +
              (1 / 2 ^ n) *
                ∑ j ∈ Finset.Icc 1 (n - 1),
                  (Nat.choose n j : ℝ) * cMin j) * δ| ≤
            C * δ ^ 2
        rw [hdiff_id]
        calc
          |(((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 - ((n : ℝ) / 2 ^ (n - 1)) * δ) +
              ∑ j ∈ Finset.Icc 1 (n - 1),
                (Nat.choose n j : ℝ) *
                  ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                      ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                        (fun m => deficit m (1 / 2 - δ))) -
                    (1 / 2 ^ n) * (cMin j * δ))|
            ≤ |((1 / 2 + δ) ^ n - (1 / 2 - δ) ^ n) / 2 - ((n : ℝ) / 2 ^ (n - 1)) * δ| +
                |∑ j ∈ Finset.Icc 1 (n - 1),
                  (Nat.choose n j : ℝ) *
                    ((1 / 2 - δ) ^ (n - j) * (1 / 2 + δ) ^ j *
                        ((insert j (Finset.Icc j (n - 1))).inf' (Finset.insert_nonempty _ _)
                          (fun m => deficit m (1 / 2 - δ))) -
                      (1 / 2 ^ n) * (cMin j * δ))| := abs_add_le _ _
          _ ≤ K * δ ^ 2 +
                (∑ j ∈ Finset.Icc 1 (n - 1),
                  (Nat.choose n j : ℝ) * (Cih + (n : ℝ) * |cMin j|)) * δ ^ 2 :=
              add_le_add hterm1 hsum_bound
          _ = C * δ ^ 2 := by ring

/-- First-order asymptotic expansion: for every `n ≥ 1`,
`deficit n (1 / 2 - δ) - firstOrderCoeff n * δ = O(δ ^ 2)` as `δ → 0⁺`. -/
theorem deficit_first_order (n : ℕ) (hn : 1 ≤ n) :
    (fun δ : ℝ => deficit n (1 / 2 - δ) - firstOrderCoeff n * δ) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun δ : ℝ => δ ^ 2) := by
  obtain ⟨C, _, hC⟩ := deficit_first_order_bound n hn
  refine Asymptotics.IsBigO.of_bound C ?_
  have hmem : Set.Ioi (0 : ℝ) ∩ Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  filter_upwards [hmem] with δ ⟨hδ0, hδhalf⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ)]
  exact hC δ hδ0 hδhalf

private lemma inf'_Icc_self (a : ℕ) (f : ℕ → ℚ) :
    (insert a (Finset.Icc a a)).inf' (Finset.insert_nonempty _ _) f = f a := by
  refine le_antisymm (Finset.inf'_le f (Finset.mem_insert_self _ _))
    (Finset.le_inf' _ _ fun x hx => ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact le_rfl
  · have hxa : x = a := by
      have := Finset.mem_Icc.mp hx'
      omega
    subst hxa
    exact le_rfl

private lemma inf'_Icc_step (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℚ) :
    (insert a (Finset.Icc a (b + 1))).inf' (Finset.insert_nonempty _ _) f =
      min (f a)
        ((insert (a + 1) (Finset.Icc (a + 1) (b + 1))).inf'
          (Finset.insert_nonempty _ _) f) := by
  refine le_antisymm ?_ ?_
  · refine le_min (Finset.inf'_le f (Finset.mem_insert_self _ _))
      (Finset.le_inf' _ _ fun x hx => Finset.inf'_le f ?_)
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · have := Finset.mem_Icc.mp hx'
      exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · refine Finset.le_inf' _ _ fun x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact min_le_left _ _
    · have hxm := Finset.mem_Icc.mp hx'
      rcases eq_or_lt_of_le hxm.1 with rfl | hlt
      · exact min_le_left _ _
      · refine (min_le_right _ _).trans (Finset.inf'_le f ?_)
        exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hxm.2⟩)

private lemma firstOrderCoeffRat_one : firstOrderCoeffRat 1 = 1 := by
  simp [firstOrderCoeffRat]

private lemma firstOrderCoeffRat_two : firstOrderCoeffRat 2 = 3 / 2 := by
  rw [firstOrderCoeffRat_succ_succ 0, Finset.Icc_self, Finset.sum_singleton,
    inf'_Icc_self, firstOrderCoeffRat_one]
  norm_num

private lemma firstOrderCoeffRat_three : firstOrderCoeffRat 3 = 27 / 16 := by
  rw [firstOrderCoeffRat_succ_succ 1, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, inf'_Icc_step 1 1 le_rfl, inf'_Icc_self]
  simp only [Nat.reduceAdd]
  have hc31 : Nat.choose 3 1 = 3 := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  rw [hc31, hc32, firstOrderCoeffRat_one, firstOrderCoeffRat_two]
  norm_num

private lemma firstOrderCoeffRat_four : firstOrderCoeffRat 4 = 111 / 64 := by
  rw [firstOrderCoeffRat_succ_succ 2, Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    inf'_Icc_step 1 2 (by omega), inf'_Icc_step 2 2 le_rfl, inf'_Icc_self]
  simp only [Nat.reduceAdd]
  have hc41 : Nat.choose 4 1 = 4 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc43 : Nat.choose 4 3 = 4 := by decide
  rw [hc41, hc42, hc43, firstOrderCoeffRat_one, firstOrderCoeffRat_two,
    firstOrderCoeffRat_three]
  norm_num

private lemma firstOrderCoeffRat_five : firstOrderCoeffRat 5 = 3555 / 2048 := by
  rw [firstOrderCoeffRat_succ_succ 3, Finset.sum_Icc_succ_top (by omega : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, inf'_Icc_step 1 3 (by omega),
    inf'_Icc_step 2 3 (by omega), inf'_Icc_step 3 3 le_rfl, inf'_Icc_self]
  simp only [Nat.reduceAdd]
  have hc51 : Nat.choose 5 1 = 5 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hc54 : Nat.choose 5 4 = 5 := by decide
  rw [hc51, hc52, hc53, hc54, firstOrderCoeffRat_one, firstOrderCoeffRat_two,
    firstOrderCoeffRat_three, firstOrderCoeffRat_four]
  norm_num

private lemma firstOrderCoeffRat_six : firstOrderCoeffRat 6 = 113337 / 65536 := by
  rw [firstOrderCoeffRat_succ_succ 4, Finset.sum_Icc_succ_top (by omega : 1 ≤ 5),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 4), Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    inf'_Icc_step 1 4 (by omega), inf'_Icc_step 2 4 (by omega),
    inf'_Icc_step 3 4 (by omega), inf'_Icc_step 4 4 le_rfl, inf'_Icc_self]
  simp only [Nat.reduceAdd]
  have hc61 : Nat.choose 6 1 = 6 := by decide
  have hc62 : Nat.choose 6 2 = 15 := by decide
  have hc63 : Nat.choose 6 3 = 20 := by decide
  have hc64 : Nat.choose 6 4 = 15 := by decide
  have hc65 : Nat.choose 6 5 = 6 := by decide
  rw [hc61, hc62, hc63, hc64, hc65, firstOrderCoeffRat_one, firstOrderCoeffRat_two,
    firstOrderCoeffRat_three, firstOrderCoeffRat_four, firstOrderCoeffRat_five]
  norm_num

/-- Exact value `firstOrderCoeff 2 = 3 / 2`. -/
theorem firstOrderCoeff_two : firstOrderCoeff 2 = 3 / 2 := by
  rw [firstOrderCoeff_def, firstOrderCoeffRat_two]
  norm_num

/-- Exact value `firstOrderCoeff 3 = 27 / 16`. -/
theorem firstOrderCoeff_three : firstOrderCoeff 3 = 27 / 16 := by
  rw [firstOrderCoeff_def, firstOrderCoeffRat_three]
  norm_num

/-- Exact value `firstOrderCoeff 4 = 111 / 64`. -/
theorem firstOrderCoeff_four : firstOrderCoeff 4 = 111 / 64 := by
  rw [firstOrderCoeff_def, firstOrderCoeffRat_four]
  norm_num

/-- Exact value `firstOrderCoeff 5 = 3555 / 2048`. -/
theorem firstOrderCoeff_five : firstOrderCoeff 5 = 3555 / 2048 := by
  rw [firstOrderCoeff_def, firstOrderCoeffRat_five]
  norm_num

/-- Exact value `firstOrderCoeff 6 = 113337 / 65536`. -/
theorem firstOrderCoeff_six : firstOrderCoeff 6 = 113337 / 65536 := by
  rw [firstOrderCoeff_def, firstOrderCoeffRat_six]
  norm_num

/-- Ordering of the first six perturbation coefficients:
`c_1 < c_2 < c_3 < c_4 < c_5` and `c_6 < c_4`. -/
theorem firstOrderCoeff_small_chain :
    firstOrderCoeff 1 < firstOrderCoeff 2 ∧
      firstOrderCoeff 2 < firstOrderCoeff 3 ∧
      firstOrderCoeff 3 < firstOrderCoeff 4 ∧
      firstOrderCoeff 4 < firstOrderCoeff 5 ∧
      firstOrderCoeff 6 < firstOrderCoeff 4 := by
  rw [firstOrderCoeff_one, firstOrderCoeff_two, firstOrderCoeff_three,
    firstOrderCoeff_four, firstOrderCoeff_five, firstOrderCoeff_six]
  norm_num

end

end Papers.arxiv_2604_22991
