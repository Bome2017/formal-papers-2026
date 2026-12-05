module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Thijs Eendebak, "A divisibility
   theorem for odd $J$-characteristics of two-level designs", arXiv:2607.09478,
   https://arxiv.org/abs/2607.09478v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2607_09478.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisibility of Odd $J$-Characteristics, Coordinate Projection, and Main Corollary

This module formalizes Sections 3 and 4 of Pieter Thijs Eendebak, *"A divisibility theorem for
odd $J$-characteristics of two-level designs"* (`arXiv:2607.09478v1` / `arXiv:2607.09478`).

## Main declarations

- `Papers.arxiv_2607_09478.two_pow_pred_mul_sub_neg_eq` and
  `Papers.arxiv_2607_09478.divisibility_top_odd_jChar`: parity-cancellation identity and the
  divisibility theorem $2^{n-1} \mid j_f([n])$ for odd $n$ when all proper odd-order
  $J$-characteristics vanish.
- `Papers.arxiv_2607_09478.abs_top_odd_jChar_ge_two_pow_pred`,
  `Papers.arxiv_2607_09478.sum_ge_two_pow_pred_of_nonneg`, and
  `Papers.arxiv_2607_09478.card_ge_two_pow_pred_of_top_odd_designJChar_ne_zero`: run-size lower
  bounds $|j_f([n])| \ge 2^{n-1}$ and $\sum_x f(x) \ge 2^{n-1}$.
- `Papers.arxiv_2607_09478.project`, `Papers.arxiv_2607_09478.jChar_project_map`, and
  `Papers.arxiv_2607_09478.jChar_project_subtype`: coordinate projection $\pi_s f$ onto
  $\{-1, +1\}^s$ and preservation of sub-characteristics $j_{\pi_s f}(u) = j_f(u)$ for
  $u \subseteq s$.
- `Papers.arxiv_2607_09478.minOddOrder`,
  `Papers.arxiv_2607_09478.run_bound_of_strength_three`,
  `Papers.arxiv_2607_09478.not_exists_strength_three_of_lt_256`,
  `Papers.arxiv_2607_09478.not_exists_strength_three_56_or_64`, and
  `Papers.arxiv_2607_09478.not_exists_evenOddDesign_56_or_64`: the $N \ge 2^{q-1} \ge 256$ bound
  for strength-$3$ designs with $J_5 \equiv J_7 \equiv 0$ and a nonzero odd-order characteristic,
  resolving the conjecture of Eendebak, Schoen, Vazquez, and Goos uniformly in $n$.

## Source correspondence

- Theorem `thm:divis` / Equations `eq:divhyp`, `eq:key` (`divisibility_arxiv.tex:143-169`):
  `two_pow_card_pred_mul_sub_neg_eq`, `two_pow_pred_mul_sub_neg_eq`,
  `two_pow_card_pred_dvd_jChar_univ`, `divisibility_top_odd_jChar`.
- Corollary `cor:runbound` (`divisibility_arxiv.tex:210-219`):
  `two_pow_card_pred_le_abs_jChar_univ`, `two_pow_card_pred_le_sum_of_nonneg`,
  `abs_top_odd_jChar_ge_two_pow_pred`, `sum_ge_two_pow_pred_of_nonneg`,
  `card_ge_two_pow_pred_of_top_odd_designJChar_ne_zero`.
- Equation `eq:projdef` (`divisibility_arxiv.tex:223-229`): `project`, `sum_project`.
- Lemma `lem:proj` (`divisibility_arxiv.tex:231-245`): `jChar_project_map`,
  `jChar_project_subtype`.
- Corollary `cor:main` / Equation `eq:mainbound` (`divisibility_arxiv.tex:247-272`):
  `minOddOrder`, `nine_le_minOddOrder`, `run_bound_of_strength_three`,
  `not_exists_strength_three_of_lt_256`, `not_exists_strength_three_56_or_64`,
  `not_exists_evenOddDesign_56_or_64`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_09478

/-! ### Section 3: The divisibility theorem and run-size bound -/

section DivisibilityTheorem

private lemma one_sub_neg_one_pow (k : ℕ) :
    (1 : ℤ) - (-1 : ℤ) ^ k = if Odd k then 2 else 0 := by
  split_ifs with hk
  · rw [hk.neg_one_pow]
    ring
  · rw [(Nat.not_odd_iff_even.mp hk).neg_one_pow]
    ring

/-- Subtracting the Walsh–Hadamard inversion identity at $-x$ from that at $x$ isolates the
odd-cardinality $J$-characteristics:
$2^{|\iota|}\,(f(x) - f(-x)) = 2 \sum_{|s|\text{ odd}} j_f(s)\,\chi_s(x)$. -/
theorem two_pow_card_mul_sub_neg_eq_two_mul_sum_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℤˣ) → ℤ) (x : ι → ℤˣ) :
    (2 : ℤ) ^ Fintype.card ι * (f x - f (-x)) =
      2 * ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ Odd s.card),
        jChar f s * (walshChar s x : ℤ) := by
  have hpos := two_pow_card_mul_apply_eq_sum_jChar f x
  have hneg := two_pow_card_mul_apply_eq_sum_jChar f (-x)
  calc
    (2 : ℤ) ^ Fintype.card ι * (f x - f (-x))
        = (2 : ℤ) ^ Fintype.card ι * f x - (2 : ℤ) ^ Fintype.card ι * f (-x) := mul_sub _ _ _
    _ = (∑ s : Finset ι, jChar f s * (walshChar s x : ℤ)) -
          ∑ s : Finset ι, jChar f s * (walshChar s (-x) : ℤ) := by rw [hpos, hneg]
    _ = ∑ s : Finset ι,
          jChar f s * ((1 : ℤ) - (-1 : ℤ) ^ s.card) * (walshChar s x : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [coe_walshChar_neg]
        ring
    _ = ∑ s : Finset ι,
          if Odd s.card then 2 * (jChar f s * (walshChar s x : ℤ)) else 0 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [one_sub_neg_one_pow]
        split_ifs <;> ring
    _ = 2 * ∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ Odd s.card),
          jChar f s * (walshChar s x : ℤ) := by
        rw [← Finset.sum_filter, Finset.mul_sum]

/-- Parity-cancellation identity over a finite factor set $\iota$ of odd cardinality: when every
proper odd-cardinality subset has $j_f(s) = 0$,
$2^{|\iota| - 1}\,(f(x) - f(-x)) = j_f(\iota)\,\chi_\iota(x)$. -/
theorem two_pow_card_pred_mul_sub_neg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Odd (Fintype.card ι)) (f : (ι → ℤˣ) → ℤ)
    (hodd : ∀ s : Finset ι, Odd s.card → s ≠ Finset.univ → jChar f s = 0) (x : ι → ℤˣ) :
    (2 : ℤ) ^ (Fintype.card ι - 1) * (f x - f (-x)) =
      jChar f Finset.univ * (walshChar Finset.univ x : ℤ) := by
  have h1 : 1 ≤ Fintype.card ι := hι.pos
  have huniv_odd : Odd (Finset.univ : Finset ι).card := by simpa using hι
  have hsum :
      (∑ s ∈ Finset.univ.filter (fun s : Finset ι ↦ Odd s.card),
        jChar f s * (walshChar s x : ℤ)) =
        jChar f Finset.univ * (walshChar Finset.univ x : ℤ) := by
    refine Finset.sum_eq_single Finset.univ ?_ ?_
    · intro s hs hne
      rw [Finset.mem_filter] at hs
      rw [hodd s hs.2 hne, zero_mul]
    · intro hmem
      have hin : (Finset.univ : Finset ι) ∈
          Finset.univ.filter (fun s : Finset ι ↦ Odd s.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv_odd⟩
      exact absurd hin hmem
  have h2 := two_pow_card_mul_sub_neg_eq_two_mul_sum_odd f x
  rw [hsum] at h2
  have hpow : (2 : ℤ) ^ Fintype.card ι = 2 * (2 : ℤ) ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  rw [hpow, mul_assoc] at h2
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2

/-- Parity-cancellation identity on $\{-1, +1\}^n$ for odd $n$: when every proper odd-cardinality
subset $s \subsetneq [n]$ satisfies $j_f(s) = 0$,
$2^{n-1}\,(f(x) - f(-x)) = j_f([n])\,\chi_{[n]}(x)$ for all $x \in \{-1, +1\}^n$. -/
theorem two_pow_pred_mul_sub_neg_eq {n : ℕ} (hn : Odd n) (f : (Fin n → ℤˣ) → ℤ)
    (hodd : ∀ s : Finset (Fin n), Odd s.card → s ≠ Finset.univ → jChar f s = 0)
    (x : Fin n → ℤˣ) :
    (2 : ℤ) ^ (n - 1) * (f x - f (-x)) =
      jChar f Finset.univ * (walshChar Finset.univ x : ℤ) := by
  simpa [Fintype.card_fin] using
    two_pow_card_pred_mul_sub_neg_eq (by simpa [Fintype.card_fin] using hn) f hodd x

/-- Divisibility of the top odd $J$-characteristic over any finite factor set $\iota$ of odd
cardinality: if $j_f(s) = 0$ for every proper odd-cardinality subset $s \subsetneq \iota$, then
$2^{|\iota| - 1} \mid j_f(\iota)$. -/
theorem two_pow_card_pred_dvd_jChar_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Odd (Fintype.card ι)) (f : (ι → ℤˣ) → ℤ)
    (hodd : ∀ s : Finset ι, Odd s.card → s ≠ Finset.univ → jChar f s = 0) :
    (2 : ℤ) ^ (Fintype.card ι - 1) ∣ jChar f Finset.univ := by
  refine ⟨f 1 - f (-1), ?_⟩
  have h := two_pow_card_pred_mul_sub_neg_eq hι f hodd 1
  simpa using h.symm

/-- Divisibility of the top odd $J$-characteristic on $\{-1, +1\}^n$: for odd $n$ and any
$f : \{-1, +1\}^n \to \mathbb{Z}$, if $j_f(s) = 0$ for every $s \subseteq [n]$ with $|s|$ odd and
$s \ne [n]$, then $2^{n-1} \mid j_f([n])$. -/
theorem divisibility_top_odd_jChar {n : ℕ} (hn : Odd n) (f : (Fin n → ℤˣ) → ℤ)
    (hodd : ∀ s : Finset (Fin n), Odd s.card → s ≠ Finset.univ → jChar f s = 0) :
    (2 : ℤ) ^ (n - 1) ∣ jChar f Finset.univ := by
  simpa [Fintype.card_fin] using
    two_pow_card_pred_dvd_jChar_univ (by simpa [Fintype.card_fin] using hn) f hodd

/-- Over any finite factor set $\iota$ of odd cardinality, if all proper odd-order
$J$-characteristics vanish and $j_f(\iota) \ne 0$, then $|j_f(\iota)| \ge 2^{|\iota| - 1}$. -/
theorem two_pow_card_pred_le_abs_jChar_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Odd (Fintype.card ι)) (f : (ι → ℤˣ) → ℤ)
    (hodd : ∀ s : Finset ι, Odd s.card → s ≠ Finset.univ → jChar f s = 0)
    (htop : jChar f Finset.univ ≠ 0) :
    (2 : ℤ) ^ (Fintype.card ι - 1) ≤ |jChar f Finset.univ| := by
  obtain ⟨k, hk⟩ := two_pow_card_pred_dvd_jChar_univ hι f hodd
  have hk_ne : k ≠ 0 := by
    rintro rfl
    exact htop (by simp [hk])
  have hk_abs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
  have hpow_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (Fintype.card ι - 1) := by positivity
  calc
    (2 : ℤ) ^ (Fintype.card ι - 1)
        = (2 : ℤ) ^ (Fintype.card ι - 1) * 1 := (mul_one _).symm
    _ ≤ (2 : ℤ) ^ (Fintype.card ι - 1) * |k| :=
        mul_le_mul_of_nonneg_left hk_abs hpow_nonneg
    _ = |(2 : ℤ) ^ (Fintype.card ι - 1) * k| := by
        rw [abs_mul, abs_of_nonneg hpow_nonneg]
    _ = |jChar f Finset.univ| := by rw [← hk]

/-- Over any finite factor set $\iota$ of odd cardinality, if $f \ge 0$, all proper odd-order
$J$-characteristics vanish, and $j_f(\iota) \ne 0$, then $\sum_x f(x) \ge 2^{|\iota| - 1}$. -/
theorem two_pow_card_pred_le_sum_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Odd (Fintype.card ι)) {f : (ι → ℤˣ) → ℤ} (hf : ∀ x, 0 ≤ f x)
    (hodd : ∀ s : Finset ι, Odd s.card → s ≠ Finset.univ → jChar f s = 0)
    (htop : jChar f Finset.univ ≠ 0) :
    (2 : ℤ) ^ (Fintype.card ι - 1) ≤ ∑ x : ι → ℤˣ, f x :=
  (two_pow_card_pred_le_abs_jChar_univ hι f hodd htop).trans (abs_jChar_le_sum hf Finset.univ)

/-- Lower bound on $|j_f([n])|$: for odd $n$, if $j_f(s) = 0$ for every proper odd-cardinality
subset $s \subsetneq [n]$ and $j_f([n]) \ne 0$, then $|j_f([n])| \ge 2^{n-1}$. -/
theorem abs_top_odd_jChar_ge_two_pow_pred {n : ℕ} (hn : Odd n) (f : (Fin n → ℤˣ) → ℤ)
    (hodd : ∀ s : Finset (Fin n), Odd s.card → s ≠ Finset.univ → jChar f s = 0)
    (htop : jChar f Finset.univ ≠ 0) :
    (2 : ℤ) ^ (n - 1) ≤ |jChar f Finset.univ| := by
  simpa [Fintype.card_fin] using
    two_pow_card_pred_le_abs_jChar_univ (by simpa [Fintype.card_fin] using hn) f hodd htop

/-- Run-size bound for non-negative multiplicity vectors on $\{-1, +1\}^n$: for odd $n$, if
$f \ge 0$, every proper odd-cardinality subset $s \subsetneq [n]$ has $j_f(s) = 0$, and
$j_f([n]) \ne 0$, then $\sum_x f(x) \ge 2^{n-1}$. -/
theorem sum_ge_two_pow_pred_of_nonneg {n : ℕ} (hn : Odd n) {f : (Fin n → ℤˣ) → ℤ}
    (hf : ∀ x, 0 ≤ f x)
    (hodd : ∀ s : Finset (Fin n), Odd s.card → s ≠ Finset.univ → jChar f s = 0)
    (htop : jChar f Finset.univ ≠ 0) :
    (2 : ℤ) ^ (n - 1) ≤ ∑ x : Fin n → ℤˣ, f x := by
  simpa [Fintype.card_fin] using
    two_pow_card_pred_le_sum_of_nonneg (by simpa [Fintype.card_fin] using hn) hf hodd htop

/-- Run-size bound for a two-level design $A$ on an odd number $n$ of factors: if all proper
odd-order $J$-characteristics vanish and $j_A([n]) \ne 0$, then $|A| \ge 2^{n-1}$. -/
theorem card_ge_two_pow_pred_of_top_odd_designJChar_ne_zero {n : ℕ} (hn : Odd n)
    (A : Multiset (Fin n → ℤˣ))
    (hodd : ∀ s : Finset (Fin n), Odd s.card → s ≠ Finset.univ → designJChar A s = 0)
    (htop : designJChar A Finset.univ ≠ 0) :
    2 ^ (n - 1) ≤ A.card := by
  have hZ : (2 : ℤ) ^ (n - 1) ≤ (A.card : ℤ) := by
    rw [← sum_rowMultiplicity]
    refine sum_ge_two_pow_pred_of_nonneg hn (rowMultiplicity_nonneg A) ?_ ?_
    · intro s hs hne
      rw [jChar_rowMultiplicity]
      exact hodd s hs hne
    · rw [jChar_rowMultiplicity]
      exact htop
  exact_mod_cast hZ

end DivisibilityTheorem

/-! ### Section 4: Coordinate projection and the main corollary -/

section ProjectionAndMainCorollary

/-- Coordinate projection $\pi_s f : \{-1, +1\}^s \to \mathbb{Z}$ obtained by summing $f(x)$ over
all runs $x \in \{-1, +1\}^\iota$ whose restriction $x_s$ equals $y$. -/
def project {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (f : (ι → ℤˣ) → ℤ) (y : s → ℤˣ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : ι → ℤˣ ↦ s.restrict x = y), f x

lemma project_def {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (f : (ι → ℤˣ) → ℤ) :
    project s f = fun y ↦ ∑ x ∈ Finset.univ.filter (fun x : ι → ℤˣ ↦ s.restrict x = y), f x := by
  rfl

@[simp, grind =]
lemma project_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (f : (ι → ℤˣ) → ℤ) (y : s → ℤˣ) :
    project s f y =
      ∑ x ∈ Finset.univ.filter (fun x : ι → ℤˣ ↦ s.restrict x = y), f x := by
  rfl

lemma project_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    {f : (ι → ℤˣ) → ℤ} (hf : ∀ x, 0 ≤ f x) (y : s → ℤˣ) :
    0 ≤ project s f y :=
  Finset.sum_nonneg fun x _ ↦ hf x

/-- Summing the projected multiplicity $\pi_s f$ over $\{-1, +1\}^s$ recovers $\sum_x f(x)$. -/
theorem sum_project {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (f : (ι → ℤˣ) → ℤ) :
    (∑ y : s → ℤˣ, project s f y) = ∑ x : ι → ℤˣ, f x := by
  simp only [project_apply]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f

private lemma walshChar_restrict {ι : Type*} (s : Finset ι) (u : Finset s) (x : ι → ℤˣ) :
    walshChar u (s.restrict x) =
      walshChar (u.map (Function.Embedding.subtype (· ∈ s))) x := by
  rw [walshChar_def, walshChar_def, Finset.prod_map]
  rfl

/-- Projection preserves sub-characteristics: for every $s \subseteq \iota$ and $u \subseteq s$
(indexed as `Finset s`), $j_{\pi_s f}(u) = j_f(u)$. -/
theorem jChar_project_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℤˣ) → ℤ) (s : Finset ι) (u : Finset s) :
    jChar (project s f) u =
      jChar f (u.map (Function.Embedding.subtype (· ∈ s))) := by
  calc
    jChar (project s f) u
        = ∑ y : s → ℤˣ,
            (∑ x ∈ Finset.univ.filter (fun x : ι → ℤˣ ↦ s.restrict x = y), f x) *
              (walshChar u y : ℤ) := by
          simp [jChar_def]
    _ = ∑ y : s → ℤˣ,
          ∑ x ∈ Finset.univ.filter (fun x : ι → ℤˣ ↦ s.restrict x = y),
            f x * (walshChar (u.map (Function.Embedding.subtype (· ∈ s))) x : ℤ) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        rw [← hx.2, walshChar_restrict]
    _ = ∑ x : ι → ℤˣ,
          f x * (walshChar (u.map (Function.Embedding.subtype (· ∈ s))) x : ℤ) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    _ = jChar f (u.map (Function.Embedding.subtype (· ∈ s))) := by
        rw [jChar_def]

/-- Projection preserves sub-characteristics on $\{-1, +1\}^n$: for every $s \subseteq [n]$ and
every $u \subseteq s$, $j_{\pi_s f}(u) = j_f(u)$. -/
theorem jChar_project_subtype {n : ℕ} (f : (Fin n → ℤˣ) → ℤ)
    (s u : Finset (Fin n)) (hu : u ⊆ s) :
    jChar (project s f) (u.subtype (· ∈ s)) = jChar f u := by
  rw [jChar_project_map]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨a, _, ha, hai⟩ ↦ hai ▸ ha, fun hi ↦ ⟨i, hu hi, hi, rfl⟩⟩

/-- The set of odd orders $q$ at which a two-level design $A$ carries a nonzero
$J$-characteristic. -/
def oddNonzeroOrders {n : ℕ} (A : Multiset (Fin n → ℤˣ)) : Set ℕ :=
  {q : ℕ | Odd q ∧ ∃ s : Finset (Fin n), s.card = q ∧ designJChar A s ≠ 0}

@[simp, grind =]
lemma mem_oddNonzeroOrders_iff {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (q : ℕ) :
    q ∈ oddNonzeroOrders A ↔
      Odd q ∧ ∃ s : Finset (Fin n), s.card = q ∧ designJChar A s ≠ 0 := by
  rfl

/-- The smallest odd order $q$ at which a two-level design $A$ has a nonzero
$J$-characteristic. -/
noncomputable def minOddOrder {n : ℕ} (A : Multiset (Fin n → ℤˣ)) : ℕ :=
  sInf (oddNonzeroOrders A)

lemma minOddOrder_def {n : ℕ} (A : Multiset (Fin n → ℤˣ)) :
    minOddOrder A = sInf (oddNonzeroOrders A) := by
  rfl

/-- When $A$ has at least one nonzero odd-order $J$-characteristic, `minOddOrder A` is itself odd
and is attained by some subset $s \subseteq [n]$ with $j_A(s) \ne 0$. -/
theorem minOddOrder_mem {n : ℕ} {A : Multiset (Fin n → ℤˣ)}
    (hodd : ∃ s : Finset (Fin n), Odd s.card ∧ designJChar A s ≠ 0) :
    Odd (minOddOrder A) ∧
      ∃ s : Finset (Fin n), s.card = minOddOrder A ∧ designJChar A s ≠ 0 := by
  obtain ⟨s, hs_odd, hs_ne⟩ := hodd
  have hne : (oddNonzeroOrders A).Nonempty := ⟨s.card, hs_odd, s, rfl, hs_ne⟩
  rw [minOddOrder_def]
  exact Nat.sInf_mem hne

/-- Every subset $s \subseteq [n]$ of odd cardinality with $j_A(s) \ne 0$ has
`|s| ≥ minOddOrder A`. -/
theorem minOddOrder_le {n : ℕ} {A : Multiset (Fin n → ℤˣ)} {s : Finset (Fin n)}
    (hs_odd : Odd s.card) (hs_ne : designJChar A s ≠ 0) :
    minOddOrder A ≤ s.card := by
  rw [minOddOrder_def]
  exact Nat.sInf_le ⟨hs_odd, s, rfl, hs_ne⟩

/-- Every odd-cardinality subset $u \subseteq [n]$ of cardinality strictly below `minOddOrder A`
has $j_A(u) = 0$. -/
theorem designJChar_eq_zero_of_odd_of_lt_minOddOrder {n : ℕ} {A : Multiset (Fin n → ℤˣ)}
    {u : Finset (Fin n)} (hu_odd : Odd u.card) (hlt : u.card < minOddOrder A) :
    designJChar A u = 0 := by
  by_contra hne
  exact not_le_of_gt hlt (minOddOrder_le hu_odd hne)

/-- Any strength-$3$ design with $J_5 \equiv J_7 \equiv 0$ and a nonzero odd-order
$J$-characteristic has `minOddOrder A ≥ 9`. -/
theorem nine_le_minOddOrder {n : ℕ} {A : Multiset (Fin n → ℤˣ)}
    (hstr : HasStrength A 3) (h5 : VanishesAtOrder A 5) (h7 : VanishesAtOrder A 7)
    (hodd : ∃ s : Finset (Fin n), Odd s.card ∧ designJChar A s ≠ 0) :
    9 ≤ minOddOrder A := by
  rw [hasStrength_iff_card] at hstr
  rw [vanishesAtOrder_iff] at h5 h7
  obtain ⟨hq_odd, s, hs_card, hs_ne⟩ := minOddOrder_mem hodd
  by_contra! hlt
  rcases hq_odd with ⟨k, hk⟩
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · exact hs_ne (hstr s (by omega) (by omega))
  · exact hs_ne (hstr s (by omega) (by omega))
  · exact hs_ne (h5 s (by omega))
  · exact hs_ne (h7 s (by omega))

/-- Main run-size bound for strength-$3$ designs: if $A$ is a two-level strength-$3$ design with
$J_5 \equiv J_7 \equiv 0$ and any nonzero odd-order $J$-characteristic, then
$|A| \ge 2^{q-1} \ge 2^8 = 256$, where $q = \mathrm{minOddOrder}\,A$ is the smallest odd order
with a nonzero characteristic. -/
theorem run_bound_of_strength_three {n : ℕ} (A : Multiset (Fin n → ℤˣ))
    (hstr : HasStrength A 3) (h5 : VanishesAtOrder A 5) (h7 : VanishesAtOrder A 7)
    (hodd : ∃ s : Finset (Fin n), Odd s.card ∧ designJChar A s ≠ 0) :
    256 ≤ 2 ^ (minOddOrder A - 1) ∧ 2 ^ (minOddOrder A - 1) ≤ A.card := by
  have hq9 : 9 ≤ minOddOrder A := nine_le_minOddOrder hstr h5 h7 hodd
  have h256 : 256 ≤ 2 ^ (minOddOrder A - 1) := by
    calc
      256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (minOddOrder A - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨h256, ?_⟩
  let f := rowMultiplicity A
  obtain ⟨hq_odd, s, hs_card, hs_ne⟩ := minOddOrder_mem hodd
  have hs_fintype_odd : Odd (Fintype.card s) := by
    simpa [Fintype.card_coe, hs_card] using hq_odd
  have hproj_odd :
      ∀ u : Finset s, Odd u.card → u ≠ Finset.univ → jChar (project s f) u = 0 := by
    intro u hu_odd hu_ne
    rw [jChar_project_map, jChar_rowMultiplicity]
    have hu_lt : u.card < minOddOrder A := by
      have hlt_s : u.card < (Finset.univ : Finset s).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hu_ne)
      simpa [Finset.card_univ, Fintype.card_coe, hs_card] using hlt_s
    exact designJChar_eq_zero_of_odd_of_lt_minOddOrder
      (by simpa using hu_odd) (by simpa using hu_lt)
  have huniv_map :
      (Finset.univ : Finset s).map (Function.Embedding.subtype (· ∈ s)) = s := by
    ext i
    simp
  have hproj_top : jChar (project s f) Finset.univ ≠ 0 := by
    rw [jChar_project_map, huniv_map, jChar_rowMultiplicity]
    exact hs_ne
  have hZ : (2 : ℤ) ^ (Fintype.card s - 1) ≤ ∑ y : s → ℤˣ, project s f y :=
    two_pow_card_pred_le_sum_of_nonneg hs_fintype_odd
      (project_nonneg s (rowMultiplicity_nonneg A)) hproj_odd hproj_top
  rw [sum_project, sum_rowMultiplicity, Fintype.card_coe, hs_card] at hZ
  exact_mod_cast hZ

/-- Uniform nonexistence below $256$ runs: for every number of factors $n$ and every $N < 256$,
no $N$-run two-level strength-$3$ design on $n$ factors satisfies $J_5 \equiv J_7 \equiv 0$ and
carries a nonzero odd-order $J$-characteristic. -/
theorem not_exists_strength_three_of_lt_256 (n N : ℕ) (hN : N < 256) :
    ¬ ∃ A : Multiset (Fin n → ℤˣ),
        A.card = N ∧ HasStrength A 3 ∧ VanishesAtOrder A 5 ∧ VanishesAtOrder A 7 ∧
          ∃ s : Finset (Fin n), Odd s.card ∧ designJChar A s ≠ 0 := by
  rintro ⟨A, rfl, hstr, h5, h7, hodd⟩
  obtain ⟨h256, hle⟩ := run_bound_of_strength_three A hstr h5 h7 hodd
  omega

/-- No $56$-run or $64$-run two-level strength-$3$ design on any number of factors $n$ satisfies
$J_5 \equiv J_7 \equiv 0$ and carries a nonzero odd-order $J$-characteristic. -/
theorem not_exists_strength_three_56_or_64 (n N : ℕ) (hN : N = 56 ∨ N = 64) :
    ¬ ∃ A : Multiset (Fin n → ℤˣ),
        A.card = N ∧ HasStrength A 3 ∧ VanishesAtOrder A 5 ∧ VanishesAtOrder A 7 ∧
          ∃ s : Finset (Fin n), Odd s.card ∧ designJChar A s ≠ 0 :=
  not_exists_strength_three_of_lt_256 n N (by omega)

/-- Resolution of the conjecture of Eendebak, Schoen, Vazquez, and Goos uniformly in $n$: for
$N \in \{56, 64\}$ and any number of factors $n$, no $N$-run strength-$3$ even–odd design
satisfies $J_5 \equiv J_7 \equiv 0$. -/
theorem not_exists_evenOddDesign_56_or_64 (n N : ℕ) (hN : N = 56 ∨ N = 64) :
    ¬ ∃ A : Multiset (Fin n → ℤˣ),
        A.card = N ∧ IsEvenOddDesign A ∧ VanishesAtOrder A 5 ∧ VanishesAtOrder A 7 := by
  rintro ⟨A, hcard, hevenOdd, h5, h7⟩
  rw [isEvenOddDesign_iff] at hevenOdd
  obtain ⟨hstr, _, hodd⟩ := hevenOdd
  exact not_exists_strength_three_56_or_64 n N hN ⟨A, hcard, hstr, h5, h7, hodd⟩

end ProjectionAndMainCorollary

end Papers.arxiv_2607_09478
