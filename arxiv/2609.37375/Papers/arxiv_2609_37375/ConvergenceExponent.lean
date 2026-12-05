module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2609_37375.Basic

/-!
# Convergence Exponent Calculus and Power-Law Asymptotics

This module formalizes the convergence exponent calculus for nonnegative bounded sequences
$a = (a_1, a_2, \dots)$,
$$\mathcal{E}(a) = \inf\Bigl\{p \ge 0 : \sum_{m \ge 1} a_m m^{-p} < \infty\Bigr\},$$
its partial-sum characterization $\mathcal{E}(a) = \limsup_{N \to \infty} (\log^+ \Sigma_N)/\log N$,
and its power-law profile formula for $a_m \asymp m^{-s}$ used in Sections 5, 6, and 7 of
Andrew Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of
Hilbert spaces"* (`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `convergenceExponent_nonneg`, `convergenceExponent_le_of_summable`,
  `summable_weighted_of_gt_convergenceExponent`, `convergenceExponent_le_one`,
  `convergenceExponent_eq_zero_of_summable`, `convergenceExponent_zero`,
  `convergenceExponent_const`, `convergenceExponent_mono`, `convergenceExponent_const_mul`,
  `convergenceExponent_add_le_max`, `convergenceExponent_add_eq_max`,
  `convergenceExponent_eq_of_eventuallyEq`: algebraic and order properties of $\mathcal{E}(a)$.
* `posLog`, `partialSum_le_mul_rpow_of_summable`, `summable_weighted_of_partialSum_le_rpow`,
  `convergenceExponent_eq_limsup_posLog_partialSum`: partial-sum limsup identity
  $\mathcal{E}(a) = \limsup_{N \to \infty} (\log^+ \Sigma_N) / \log N$.
* `convergenceExponent_rpow_neg`: exact summability and convergence-exponent evaluation for
  power-law profiles $a_m \asymp (m + 1)^{-s}$ ($s > 1$, $s = 1$, $0 \le s < 1$).

## Source correspondence

* Section 1, Equation `(5)` (line 135); Section 5; Section 6,
  Proposition 6.1; and Section 7, Proposition 7.1 (`\label{prop:dictionary}`,
  Equation `\eqref{eq:dictionary-exponent}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal BigOperators Topology

private def weightSet (a : ℕ → ℝ) : Set ℝ :=
  {p : ℝ | 0 ≤ p ∧ Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)}

private lemma bddBelow_weightSet (a : ℕ → ℝ) : BddBelow (weightSet a) := ⟨0, fun _ hp => hp.1⟩

private lemma one_le_cast_succ (m : ℕ) : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_pos m

private lemma cast_succ_pos (m : ℕ) : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) :=
  lt_of_lt_of_le zero_lt_one (one_le_cast_succ m)

private lemma rpow_neg_le_rpow_neg_of_le (m : ℕ) {q p : ℝ} (hqp : q ≤ p) :
    ((m + 1 : ℕ) : ℝ) ^ (-p) ≤ ((m + 1 : ℕ) : ℝ) ^ (-q) :=
  Real.rpow_le_rpow_of_exponent_le (one_le_cast_succ m) (neg_le_neg hqp)

private lemma rpow_neg_le_rpow_neg_of_base_le {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hp : 0 ≤ p) : y ^ (-p) ≤ x ^ (-p) := by
  rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le hx hxy)), Real.rpow_neg (le_of_lt hx)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx p) (Real.rpow_le_rpow (le_of_lt hx) hxy hp)

private lemma summable_cast_succ_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-p) :=
  (summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow (p := -p)).mpr (by linarith))

private lemma summable_weighted_of_gt_one {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hbdd : ∃ C, ∀ m, a m ≤ C) {p : ℝ} (hp : 1 < p) :
    Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
  rcases hbdd with ⟨C, hC⟩
  exact Summable.of_nonneg_of_le
    (fun m => mul_nonneg (ha m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _))
    (fun m => mul_le_mul_of_nonneg_right (hC m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _))
    ((summable_cast_succ_rpow_neg hp).mul_left C)

private lemma weightSet_nonempty {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (hbdd : ∃ C, ∀ m, a m ≤ C) :
    (weightSet a).Nonempty :=
  ⟨2, by norm_num, summable_weighted_of_gt_one ha hbdd (by norm_num)⟩

private lemma summable_weighted_mono_exponent {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {q p : ℝ}
    (hqp : q ≤ p) (hs : Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-q)) :
    Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p) :=
  Summable.of_nonneg_of_le
    (fun m => mul_nonneg (ha m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _))
    (fun m => mul_le_mul_of_nonneg_left (rpow_neg_le_rpow_neg_of_le m hqp) (ha m)) hs

/-- The convergence exponent of any sequence is nonnegative. -/
theorem convergenceExponent_nonneg (a : ℕ → ℝ) : 0 ≤ convergenceExponent a := by
  change 0 ≤ sInf (weightSet a)
  by_cases hne : (weightSet a).Nonempty
  · exact le_csInf hne fun p hp => hp.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- If $p \ge 0$ and $\sum_{m \ge 1} a_m m^{-p} < \infty$, then $\mathcal{E}(a) \le p$. -/
theorem convergenceExponent_le_of_summable {a : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hs : Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) :
    convergenceExponent a ≤ p := csInf_le (bddBelow_weightSet a) ⟨hp, hs⟩

/-- For a bounded nonnegative sequence $a$, any $p > \mathcal{E}(a)$ makes the weighted series
$\sum_{m \ge 1} a_m m^{-p}$ summable. -/
theorem summable_weighted_of_gt_convergenceExponent {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hbdd : ∃ C, ∀ m, a m ≤ C) {p : ℝ} (hp : convergenceExponent a < p) :
    Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
  obtain ⟨q, hq, hqp⟩ := exists_lt_of_csInf_lt (weightSet_nonempty ha hbdd) hp
  exact summable_weighted_mono_exponent ha (le_of_lt hqp) hq.2

/-- The convergence exponent of a bounded nonnegative sequence is at most $1$. -/
theorem convergenceExponent_le_one {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hbdd : ∃ C, ∀ m, a m ≤ C) : convergenceExponent a ≤ 1 :=
  le_of_forall_pos_le_add fun _ hε => convergenceExponent_le_of_summable (by linarith)
    (summable_weighted_of_gt_one ha hbdd (by linarith))

/-- If $\sum_m a_m < \infty$, then $\mathcal{E}(a) = 0$. -/
theorem convergenceExponent_eq_zero_of_summable {a : ℕ → ℝ} (hs : Summable a) :
    convergenceExponent a = 0 :=
  le_antisymm (convergenceExponent_le_of_summable le_rfl (by simpa using hs))
    (convergenceExponent_nonneg a)

/-- The convergence exponent of the identically zero sequence is $0$. -/
@[simp]
theorem convergenceExponent_zero : convergenceExponent (fun _ => (0 : ℝ)) = 0 :=
  convergenceExponent_eq_zero_of_summable summable_zero

/-- The convergence exponent of a positive constant sequence is $1$. -/
theorem convergenceExponent_const {c : ℝ} (hc : 0 < c) :
    convergenceExponent (fun _ => c) = 1 := by
  have ha : ∀ _ : ℕ, 0 ≤ c := fun _ => le_of_lt hc
  have hbdd : ∃ C, ∀ _ : ℕ, c ≤ C := ⟨c, fun _ => le_rfl⟩
  refine le_antisymm (convergenceExponent_le_one ha hbdd)
    (le_csInf (weightSet_nonempty ha hbdd) fun p hp => ?_)
  have hs : Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-p) := by
    simpa [inv_mul_cancel_left₀ (ne_of_gt hc)] using hp.2.mul_left c⁻¹
  have hlt : -p < -1 := (Real.summable_nat_rpow (p := -p)).mp ((summable_nat_add_iff 1).mp hs)
  linarith

/-- Monotonicity of the convergence exponent on bounded nonnegative sequences. -/
theorem convergenceExponent_mono {a b : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (hab : ∀ m, a m ≤ b m)
    (hbdd : ∃ C, ∀ m, b m ≤ C) : convergenceExponent a ≤ convergenceExponent b := by
  have hb : ∀ m, 0 ≤ b m := fun m => (ha m).trans (hab m)
  refine csInf_le_csInf (bddBelow_weightSet a) (weightSet_nonempty hb hbdd) fun p ⟨hp, hs⟩ => ?_
  exact ⟨hp, Summable.of_nonneg_of_le
    (fun m => mul_nonneg (ha m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _))
    (fun m => mul_le_mul_of_nonneg_right (hab m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _))
    hs⟩

/-- Scaling a sequence by a positive constant preserves its convergence exponent. -/
theorem convergenceExponent_const_mul {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    convergenceExponent (fun m => c * a m) = convergenceExponent a := by
  rw [convergenceExponent_def, convergenceExponent_def]
  congr 1; ext p; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · convert hs.mul_left c⁻¹ using 1; ext m
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul]
  · convert hs.mul_left c using 1; ext m; ring

/-- The convergence exponent of a sum of two bounded nonnegative sequences is at most the maximum
of their convergence exponents. -/
theorem convergenceExponent_add_le_max {a b : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m)
    (ha_bdd : ∃ C, ∀ m, a m ≤ C) (hb_bdd : ∃ C, ∀ m, b m ≤ C) :
    convergenceExponent (fun m => a m + b m) ≤
      max (convergenceExponent a) (convergenceExponent b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set p := max (convergenceExponent a) (convergenceExponent b) + ε
  have hpa : convergenceExponent a < p :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ hε)
  have hpb : convergenceExponent b < p :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ hε)
  have hsa := summable_weighted_of_gt_convergenceExponent ha ha_bdd hpa
  have hsb := summable_weighted_of_gt_convergenceExponent hb hb_bdd hpb
  refine convergenceExponent_le_of_summable
    (le_trans (convergenceExponent_nonneg a) (le_of_lt hpa)) ?_
  convert hsa.add hsb using 1; ext m; ring

/-- The convergence exponent of the sum of two bounded nonnegative sequences equals the maximum of
their convergence exponents. -/
theorem convergenceExponent_add_eq_max {a b : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (hb : ∀ m, 0 ≤ b m)
    (ha_bdd : ∃ C, ∀ m, a m ≤ C) (hb_bdd : ∃ C, ∀ m, b m ≤ C) :
    convergenceExponent (fun m => a m + b m) =
      max (convergenceExponent a) (convergenceExponent b) := by
  refine le_antisymm (convergenceExponent_add_le_max ha hb ha_bdd hb_bdd) ?_
  rcases ha_bdd with ⟨Ca, hCa⟩; rcases hb_bdd with ⟨Cb, hCb⟩
  have hab_bdd : ∃ C, ∀ m, a m + b m ≤ C := ⟨Ca + Cb, fun m => add_le_add (hCa m) (hCb m)⟩
  exact max_le (convergenceExponent_mono ha (fun m => le_add_of_nonneg_right (hb m)) hab_bdd)
    (convergenceExponent_mono hb (fun m => le_add_of_nonneg_left (ha m)) hab_bdd)

/-- Eventually equal sequences have the same convergence exponent. -/
theorem convergenceExponent_eq_of_eventuallyEq {a b : ℕ → ℝ} (h : a =ᶠ[Filter.atTop] b) :
    convergenceExponent a = convergenceExponent b := by
  rw [convergenceExponent_def, convergenceExponent_def]
  congr 1; ext p; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  have h_eq : (fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) =ᶠ[Filter.cofinite]
      (fun m : ℕ => b m * ((m + 1 : ℕ) : ℝ) ^ (-p)) := by
    rw [Nat.cofinite_eq_atTop]; exact h.mono fun m hm => by dsimp; rw [hm]
  exact ⟨fun hs => Summable.congr_cofinite hs h_eq,
    fun hs => Summable.congr_cofinite hs h_eq.symm⟩

/-- Positive part of the natural logarithm $\log^+ x = \max(0, \log x)$. -/
noncomputable def posLog (x : ℝ) : ℝ := max 0 (Real.log x)

theorem posLog_def (x : ℝ) : posLog x = max 0 (Real.log x) := rfl

@[simp]
theorem posLog_nonneg (x : ℝ) : 0 ≤ posLog x := le_max_left 0 (Real.log x)

theorem posLog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : posLog x ≤ posLog y :=
  max_le_max_left 0 (Real.log_le_log hx hxy)

theorem posLog_le_log_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) :
    posLog x ≤ Real.log y := by
  refine max_le (Real.log_nonneg hy) ?_
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simpa using Real.log_nonneg hy
  · exact Real.log_le_log hx_pos hxy

/-- If $a_m \ge 0$ and $\sum_{m \ge 1} a_m m^{-p} < \infty$ for $p \ge 0$, then the partial sums
satisfy $\Sigma_N \le M N^p$ for all $N \ge 1$. -/
theorem partialSum_le_mul_rpow_of_summable {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {p : ℝ} (hp : 0 ≤ p)
    (hs : Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) :
    ∃ M ≥ 0, ∀ N : ℕ, 1 ≤ N → (∑ m ∈ Finset.range N, a m) ≤ M * (N : ℝ) ^ p := by
  refine ⟨∑' m : ℕ, a m * ((m + 1 : ℕ) : ℝ) ^ (-p),
    tsum_nonneg fun m => mul_nonneg (ha m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _),
    fun N _ => ?_⟩
  have hterm : ∀ m ∈ Finset.range N,
      a m ≤ (a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) * (N : ℝ) ^ p := by
    intro m hm
    have hmN : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm)
    have hpow : ((m + 1 : ℕ) : ℝ) ^ p ≤ (N : ℝ) ^ p :=
      Real.rpow_le_rpow (le_of_lt (cast_succ_pos m)) hmN hp
    have hcancel : ((m + 1 : ℕ) : ℝ) ^ (-p) * ((m + 1 : ℕ) : ℝ) ^ p = 1 := by
      rw [← Real.rpow_add (cast_succ_pos m), neg_add_cancel, Real.rpow_zero]
    calc
      a m = (a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) * ((m + 1 : ℕ) : ℝ) ^ p := by
        rw [mul_assoc, hcancel, mul_one]
      _ ≤ (a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) * (N : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (ha m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _))
  calc
    ∑ m ∈ Finset.range N, a m
      ≤ ∑ m ∈ Finset.range N, (a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) * (N : ℝ) ^ p :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.range N, a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) * (N : ℝ) ^ p := by
        rw [← Finset.sum_mul]
    _ ≤ (∑' m : ℕ, a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) * (N : ℝ) ^ p := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) p)
        exact hs.sum_le_tsum (Finset.range N) fun m _ =>
          mul_nonneg (ha m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _)

private lemma dyadic_sum_decomposition (f : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range (2 ^ K - 1), f m =
      ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), f m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_range_add_sum_Ico f
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)) 1)).symm

/-- Conversely, if $a_m \ge 0$ and $\Sigma_N \le C N^q$ for all $N \ge 1$ with $q \ge 0$, then
$\sum_{m \ge 1} a_m m^{-p} < \infty$ for every $p > q$. -/
theorem summable_weighted_of_partialSum_le_rpow {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {q C : ℝ}
    (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hsum : ∀ N : ℕ, 1 ≤ N → (∑ m ∈ Finset.range N, a m) ≤ C * (N : ℝ) ^ q)
    {p : ℝ} (hp : q < p) :
    Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
  have hp0 : 0 ≤ p := le_trans hq (le_of_lt hp)
  set f : ℕ → ℝ := fun m => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)
  have hf_nonneg : ∀ m, 0 ≤ f m := fun m =>
    mul_nonneg (ha m) (Real.rpow_nonneg (le_of_lt (cast_succ_pos m)) _)
  set r : ℝ := (2 : ℝ) ^ (q - p)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable fun k : ℕ => C * (2 : ℝ) ^ q * r ^ k :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (C * (2 : ℝ) ^ q)
  have hblock : ∀ k : ℕ,
      (∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), f m) ≤ C * (2 : ℝ) ^ q * r ^ k := by
    intro k
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have hweight : ∀ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
        f m ≤ a m * ((2 ^ k : ℕ) : ℝ) ^ (-p) := by
      intro m hm
      have hm_ge : 2 ^ k ≤ m + 1 := by have := (Finset.mem_Ico.mp hm).1; omega
      exact mul_le_mul_of_nonneg_left
        (rpow_neg_le_rpow_neg_of_base_le hpow_pos (by exact_mod_cast hm_ge) hp0) (ha m)
    have hsub : Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1) ⊆ Finset.range (2 ^ (k + 1)) := by
      intro m hm; rw [Finset.mem_range]; have := (Finset.mem_Ico.mp hm).2; omega
    have hsum_a : (∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), a m) ≤
        C * ((2 ^ (k + 1) : ℕ) : ℝ) ^ q :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ha m)
        (hsum (2 ^ (k + 1)) (Nat.one_le_pow (k + 1) 2 (by norm_num)))
    have h2pow : ((2 ^ (k + 1) : ℕ) : ℝ) ^ q * ((2 ^ k : ℕ) : ℝ) ^ (-p) =
        (2 : ℝ) ^ q * r ^ k := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      have h1 : ((k + 1 : ℕ) : ℝ) * q = q + (k : ℝ) * q := by push_cast; ring
      rw [h1, Real.rpow_add (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
      have h3 : (k : ℝ) * q + (k : ℝ) * (-p) = (q - p) * (k : ℝ) := by ring
      rw [h3, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc
      ∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), f m
        ≤ ∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), a m * ((2 ^ k : ℕ) : ℝ) ^ (-p) :=
          Finset.sum_le_sum hweight
      _ = (∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), a m) * ((2 ^ k : ℕ) : ℝ) ^ (-p) := by
          rw [← Finset.sum_mul]
      _ ≤ (C * ((2 ^ (k + 1) : ℕ) : ℝ) ^ q) * ((2 ^ k : ℕ) : ℝ) ^ (-p) :=
          mul_le_mul_of_nonneg_right hsum_a (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = C * (((2 ^ (k + 1) : ℕ) : ℝ) ^ q * ((2 ^ k : ℕ) : ℝ) ^ (-p)) := by ring
      _ = C * (2 : ℝ) ^ q * r ^ k := by rw [h2pow]; ring
  refine summable_of_sum_range_le hf_nonneg (c := ∑' k : ℕ, C * (2 : ℝ) ^ q * r ^ k) fun n => ?_
  have hn : n ≤ 2 ^ n - 1 := by have := Nat.lt_two_pow_self (n := n); omega
  calc
    ∑ m ∈ Finset.range n, f m
      ≤ ∑ m ∈ Finset.range (2 ^ n - 1), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun m _ _ => hf_nonneg m
    _ = ∑ k ∈ Finset.range n, ∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), f m :=
        dyadic_sum_decomposition f n
    _ ≤ ∑ k ∈ Finset.range n, C * (2 : ℝ) ^ q * r ^ k := Finset.sum_le_sum fun k _ => hblock k
    _ ≤ ∑' k : ℕ, C * (2 : ℝ) ^ q * r ^ k :=
        hgeom.sum_le_tsum (Finset.range n) fun k _ =>
          mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) q)) (pow_nonneg hr_nonneg k)

/-- Partial-sum characterization of the convergence exponent (Equation `(13)` of `[LesTP]`):
for any bounded nonnegative sequence $a$,
$\mathcal{E}(a) = \limsup_{N \to \infty} (\log^+ \Sigma_N) / \log N$. -/
theorem convergenceExponent_eq_limsup_posLog_partialSum {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hbdd : ∃ C, ∀ m, a m ≤ C) :
    convergenceExponent a =
      Filter.limsup (fun N : ℕ => posLog (∑ m ∈ Finset.range N, a m) / Real.log (N : ℝ))
        Filter.atTop := by
  set u : ℕ → ℝ := fun N => posLog (∑ m ∈ Finset.range N, a m) / Real.log (N : ℝ)
  have hlog_pos : ∀ {N : ℕ}, 2 ≤ N → 0 < Real.log (N : ℝ) := fun hN =>
    Real.log_pos (by exact_mod_cast hN)
  have hu_nonneg : ∀ᶠ N in Filter.atTop, 0 ≤ u N :=
    Filter.eventually_atTop.mpr
      ⟨2, fun _ hN => div_nonneg (posLog_nonneg _) (le_of_lt (hlog_pos hN))⟩
  have hu_cobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop hu_nonneg
  rcases hbdd with ⟨C₀, hC₀⟩
  set C₁ : ℝ := max 1 C₀
  have hC₁_ge_one : 1 ≤ C₁ := le_max_left 1 C₀
  have hu_bdd : Filter.atTop.IsBoundedUnder (· ≤ ·) u := by
    refine ⟨Real.log C₁ / Real.log 2 + 1, ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hN)
    have hsum_le : (∑ m ∈ Finset.range N, a m) ≤ C₁ * (N : ℝ) := by
      calc
        ∑ m ∈ Finset.range N, a m ≤ ∑ _m ∈ Finset.range N, C₁ :=
          Finset.sum_le_sum fun m _ => le_trans (hC₀ m) (le_max_right 1 C₀)
        _ = C₁ * (N : ℝ) := by simp [mul_comm]
    have hCN_ge_one : 1 ≤ C₁ * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by norm_num) hN)
      nlinarith
    have hposLog : posLog (∑ m ∈ Finset.range N, a m) ≤ Real.log C₁ + Real.log (N : ℝ) := by
      rw [← Real.log_mul (by linarith) (ne_of_gt hN_pos)]
      exact posLog_le_log_of_le (Finset.sum_nonneg fun m _ => ha m) hsum_le hCN_ge_one
    have hdiv : Real.log C₁ / Real.log (N : ℝ) ≤ Real.log C₁ / Real.log 2 :=
      div_le_div_of_nonneg_left (Real.log_nonneg hC₁_ge_one) (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    calc
      u N ≤ (Real.log C₁ + Real.log (N : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hposLog (le_of_lt (hlog_pos hN))
      _ = Real.log C₁ / Real.log (N : ℝ) + 1 := by
        rw [add_div, div_self (ne_of_gt (hlog_pos hN))]
      _ ≤ Real.log C₁ / Real.log 2 + 1 := by linarith
  refine le_antisymm ?_ ?_
  · refine Filter.le_limsup_of_le hu_bdd fun b hb => ?_
    rcases Filter.eventually_atTop.mp hb with ⟨N₀, hN₀⟩
    set N₁ := max 2 N₀
    have hN₁_ge_two : 2 ≤ N₁ := le_max_left 2 N₀
    have hb_nonneg : 0 ≤ b :=
      le_trans (div_nonneg (posLog_nonneg _) (le_of_lt (hlog_pos hN₁_ge_two)))
        (hN₀ N₁ (le_max_right 2 N₀))
    set C₂ : ℝ := max 1 (∑ m ∈ Finset.range N₁, a m)
    have hC₂_nonneg : 0 ≤ C₂ := le_trans zero_le_one (le_max_left _ _)
    have hsum_bound : ∀ N : ℕ, 1 ≤ N → (∑ m ∈ Finset.range N, a m) ≤ C₂ * (N : ℝ) ^ b := by
      intro N hN
      by_cases hNN₁ : N < N₁
      · have h1 : (∑ m ∈ Finset.range N, a m) ≤ C₂ :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (le_of_lt hNN₁)) fun m _ _ => ha m) (le_max_right 1 _)
        have h2 : (1 : ℝ) ≤ (N : ℝ) ^ b := Real.one_le_rpow (by exact_mod_cast hN) hb_nonneg
        calc
          ∑ m ∈ Finset.range N, a m ≤ C₂ * 1 := by linarith
          _ ≤ C₂ * (N : ℝ) ^ b := mul_le_mul_of_nonneg_left h2 hC₂_nonneg
      · push Not at hNN₁
        have hN_ge_two : 2 ≤ N := le_trans hN₁_ge_two hNN₁
        have hposLog_le : posLog (∑ m ∈ Finset.range N, a m) ≤ b * Real.log (N : ℝ) :=
          (div_le_iff₀ (hlog_pos hN_ge_two)).mp (hN₀ N (le_trans (le_max_right 2 N₀) hNN₁))
        have hsum_le_rpow : (∑ m ∈ Finset.range N, a m) ≤ (N : ℝ) ^ b := by
          by_cases hsum_gt : 1 < ∑ m ∈ Finset.range N, a m
          · have hlog_le : Real.log (∑ m ∈ Finset.range N, a m) ≤ Real.log ((N : ℝ) ^ b) := by
              rw [Real.log_rpow (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hN_ge_two))]
              exact le_trans (le_max_right 0 _) hposLog_le
            exact (Real.log_le_log_iff (lt_trans zero_lt_one hsum_gt)
              (Real.rpow_pos_of_pos
                (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hN_ge_two)) b)).mp hlog_le
          · push Not at hsum_gt
            exact le_trans hsum_gt (Real.one_le_rpow (by exact_mod_cast hN) hb_nonneg)
        calc
          ∑ m ∈ Finset.range N, a m ≤ 1 * (N : ℝ) ^ b := by linarith
          _ ≤ C₂ * (N : ℝ) ^ b :=
            mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.rpow_nonneg (Nat.cast_nonneg N) b)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact convergenceExponent_le_of_summable (by linarith)
      (summable_weighted_of_partialSum_le_rpow ha hb_nonneg hC₂_nonneg hsum_bound
        (p := b + ε) (by linarith))
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    set p := convergenceExponent a + ε / 2
    have hp_gt : convergenceExponent a < p := lt_add_of_pos_right _ hε2
    have hp_nonneg : 0 ≤ p := le_trans (convergenceExponent_nonneg a) (le_of_lt hp_gt)
    have hs := summable_weighted_of_gt_convergenceExponent ha ⟨C₀, hC₀⟩ hp_gt
    rcases partialSum_le_mul_rpow_of_summable ha hp_nonneg hs with ⟨M₀, _, hM₀_bound⟩
    set M := max 1 M₀
    have hM_ge_one : 1 ≤ M := le_max_left 1 M₀
    refine le_trans (Filter.limsup_le_of_le hu_cobdd (a := p + ε / 2) ?_) (by dsimp [p]; linarith)
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (Real.exp (Real.log M / (ε / 2))) + 2, fun N hN => ?_⟩
    have hN_ge_two : 2 ≤ N := le_trans (Nat.le_add_left 2 _) hN
    have hN_ge_one : 1 ≤ N := le_trans (by norm_num) hN_ge_two
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hN_ge_two)
    have hsum_le : (∑ m ∈ Finset.range N, a m) ≤ M * (N : ℝ) ^ p :=
      le_trans (hM₀_bound N hN_ge_one)
        (mul_le_mul_of_nonneg_right (le_max_right 1 M₀) (Real.rpow_nonneg (Nat.cast_nonneg N) p))
    have hMN_ge_one : 1 ≤ M * (N : ℝ) ^ p := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast hN_ge_one) hp_nonneg
      nlinarith
    have hposLog : posLog (∑ m ∈ Finset.range N, a m) ≤ Real.log M + p * Real.log (N : ℝ) := by
      rw [← Real.log_rpow hN_pos,
        ← Real.log_mul (by linarith) (ne_of_gt (Real.rpow_pos_of_pos hN_pos p))]
      exact posLog_le_log_of_le (Finset.sum_nonneg fun m _ => ha m) hsum_le hMN_ge_one
    have hlogM_div : Real.log M / Real.log (N : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ (hlog_pos hN_ge_two)]
      have hN_exp : Real.exp (Real.log M / (ε / 2)) ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 2) hN)
      have hlog_le : Real.log M / (ε / 2) ≤ Real.log (N : ℝ) := by
        rw [← Real.log_exp (Real.log M / (ε / 2))]
        exact Real.log_le_log (Real.exp_pos _) hN_exp
      have := (div_le_iff₀ hε2).mp hlog_le; linarith
    calc
      u N ≤ (Real.log M + p * Real.log (N : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hposLog (le_of_lt (hlog_pos hN_ge_two))
      _ = Real.log M / Real.log (N : ℝ) + p := by
        rw [add_div, mul_div_cancel_right₀ p (ne_of_gt (hlog_pos hN_ge_two))]
      _ ≤ p + ε / 2 := by linarith

private lemma summable_weighted_iff_of_eventually_rpow_bounds {a : ℕ → ℝ} {s : ℝ}
    (ha : ∀ m, 0 ≤ a m) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hasymp : ∀ᶠ m : ℕ in atTop,
      c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ a m ∧ a m ≤ c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s))
    (p : ℝ) :
    Summable (fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) ↔ 1 < s + p := by
  rcases eventually_atTop.mp hasymp with ⟨M, hM⟩
  have h_rpow_mul : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) ^ (-s) * ((m + 1 : ℕ) : ℝ) ^ (-p) =
        ((m + 1 : ℕ) : ℝ) ^ (-(s + p)) := by
    intro m
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    rw [← Real.rpow_add hpos, neg_add]
  have h_pseries :
      Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(s + p))) ↔ 1 < s + p := by
    refine ⟨fun hs => ?_, fun hsp => ?_⟩
    · have hlt := (Real.summable_nat_rpow (p := -(s + p))).mp
        ((summable_nat_add_iff 1).mp hs)
      linarith
    · exact (summable_nat_add_iff 1).mpr
        ((Real.summable_nat_rpow (p := -(s + p))).mpr (by linarith))
  refine ⟨fun hs => h_pseries.mp ?_, fun hsp => ?_⟩
  · have hs_shift : Summable (fun m : ℕ =>
        a (m + M) * ((m + M + 1 : ℕ) : ℝ) ^ (-p)) :=
      (summable_nat_add_iff M).mpr hs
    have hlow_shift : Summable (fun m : ℕ =>
        c₁ * ((m + M + 1 : ℕ) : ℝ) ^ (-(s + p))) := by
      refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hs_shift
      · exact mul_nonneg hc₁.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · rw [← h_rpow_mul (m + M), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM (m + M) (Nat.le_add_left M m)).1
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hlow : Summable (fun m : ℕ => c₁ * ((m + 1 : ℕ) : ℝ) ^ (-(s + p))) :=
      (summable_nat_add_iff M).mp hlow_shift
    simpa [inv_mul_cancel_left₀ hc₁.ne'] using hlow.mul_left c₁⁻¹
  · have hup : Summable (fun m : ℕ => c₂ * ((m + 1 : ℕ) : ℝ) ^ (-(s + p))) :=
      (h_pseries.mpr hsp).mul_left c₂
    have hup_shift : Summable (fun m : ℕ =>
        c₂ * ((m + M + 1 : ℕ) : ℝ) ^ (-(s + p))) :=
      (summable_nat_add_iff M).mpr hup
    have hs_shift : Summable (fun m : ℕ =>
        a (m + M) * ((m + M + 1 : ℕ) : ℝ) ^ (-p)) := by
      refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hup_shift
      · exact mul_nonneg (ha (m + M)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · rw [← h_rpow_mul (m + M), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM (m + M) (Nat.le_add_left M m)).2
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact (summable_nat_add_iff M).mp hs_shift

/-- Power-law characterization of summability and the convergence exponent: for a bounded
nonnegative sequence $a_m \asymp (m + 1)^{-s}$ with $s \ge 0$:
* if $s > 1$, then $\sum_m a_m < \infty$ and $\mathcal{E}(a) = 0$;
* if $s = 1$, then $\sum_m a_m = \infty$ and $\mathcal{E}(a) = 0$;
* if $0 \le s < 1$, then $\sum_m a_m = \infty$ and $\mathcal{E}(a) = 1 - s$. -/
theorem convergenceExponent_rpow_neg {a : ℕ → ℝ} {s : ℝ}
    (ha : ∀ m, 0 ≤ a m) (hbdd : ∃ C, ∀ m, a m ≤ C)
    (hasymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ᶠ m : ℕ in atTop,
        c₁ * ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ a m ∧ a m ≤ c₂ * ((m + 1 : ℕ) : ℝ) ^ (-s)) :
    (1 < s → Summable a ∧ convergenceExponent a = 0) ∧
      (s = 1 → ¬ Summable a ∧ convergenceExponent a = 0) ∧
      (0 ≤ s ∧ s < 1 → ¬ Summable a ∧ convergenceExponent a = 1 - s) := by
  rcases hasymp with ⟨c₁, c₂, hc₁, _, hbounds⟩
  have hiff : ∀ p : ℝ,
      Summable (fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)) ↔ 1 < s + p :=
    summable_weighted_iff_of_eventually_rpow_bounds ha hc₁ hbounds
  have hiff0 : Summable a ↔ 1 < s := by
    have h0 := hiff 0
    simpa using h0
  refine ⟨fun hs1 => ?_, fun hs1 => ?_, fun ⟨hs0, hs1⟩ => ?_⟩
  · have hsum : Summable a := hiff0.mpr hs1
    exact ⟨hsum, convergenceExponent_eq_zero_of_summable hsum⟩
  · refine ⟨fun hsum => by linarith [hiff0.mp hsum], ?_⟩
    refine le_antisymm ?_ (convergenceExponent_nonneg a)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact convergenceExponent_le_of_summable hε.le ((hiff ε).mpr (by linarith))
  · refine ⟨fun hsum => by linarith [hiff0.mp hsum], ?_⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hp_nn : 0 ≤ 1 - s + ε := by linarith
      exact convergenceExponent_le_of_summable hp_nn ((hiff (1 - s + ε)).mpr (by linarith))
    · by_contra hlt
      push Not at hlt
      have hs_wt := summable_weighted_of_gt_convergenceExponent ha hbdd hlt
      have hgt := (hiff (1 - s)).mp hs_wt
      linarith

end Papers.arxiv_2609_37375
