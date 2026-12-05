module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2606_24972.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Lemmas

/-!
# Interior Denominator Preservation, Greedy Block Partition, and Block-Word Entropy

This module formalizes the interior-window analysis of `arXiv:2606.24972v4` under standard Lean
axioms:

1. Closed-form affine iteration of `stateWalk`, clearing of the $b$-primary denominator factor,
   preservation of the coprime denominator $q > 1$, the numerator recurrence
   $b^{g_j} r_{j-1} = q + r_j$, and the mean-gap bound $b^z \le 2 q$.
2. Dyadic bands $(D, Z)$, block scale $\ell_D = \lceil \log_b (4 D) \rceil$, logarithmic growth
   of $\ell_D$, the canonical greedy completed-block partition of an interior gap segment, and the
   retained-block span cover bound.
3. Counting of retained interior block words via partial-sum subsets, the vanishing block-entropy
   exponent $\tau(Z_0) \to 0$, and exact uniqueness of both endpoint states in a denominator band
   $[D, 2D)$.

## Main declarations

- `Papers.arxiv_2606_24972.stateWalkOffset`, `stateWalk_eq_pow_mul_sub_int`,
  `radicalPart_dvd_pow_log2`, `coprime_den_after_clearing`, `coprime_den_preserved_step`,
  `coprime_den_preserved_walk`.
- `Papers.arxiv_2606_24972.IsInteriorWalk`, `interior_step_num_recurrence`,
  `interior_walk_pow_mean_le_two_mul_den`.
- `Papers.arxiv_2606_24972.dyadicFloor`, `natDyadicFloor`, `blockScale`,
  `blockScale_le_mul_ceil_add`.
- `Papers.arxiv_2606_24972.spanSplit`, `BlockSegment`, `shiftBlockSegment`, `greedyBlocks`,
  `retainedBlocks`, `span_le_sixteen_mul_sum_retainedBlocks`.
- `Papers.arxiv_2606_24972.retainedBlockWordSet`, `blockEntropyExp`,
  `blockEntropyExp_tendsto_zero`, `card_retainedBlockWordSet_mul_blockScale_le`,
  `retainedBlockWord_determines_endpoints`.

## Source correspondence

- `EP260_v5.tex`, lines 613–726 (`arXiv:2606.24972v4`), covering
  equations `(8)` (`\label{eq:denrec}`), `(9)` (`\label{eq:qz}`), `(11)` (`\label{eq:ellbound}`),
  `(12)` (`\label{eq:blockspan}`), `(13)` (`\label{eq:cover}`), and Lemma 3.2
  (`\label{lem:blocks}`, `\label{eq:blockentropy}`).
-/

public section

namespace Papers.arxiv_2606_24972

/-! ### Affine walk closed form and coprime-denominator preservation -/

/-- Explicit integer offset $M_{\mathrm{gs}} \in \mathbb{Z}$ in the closed-form affine walk
identity
$\mathrm{stateWalk}(b, \mu, \mathrm{gs}) = b^{\mathrm{wordSpan}(\mathrm{gs})} \mu - M$. -/
def stateWalkOffset (b : ℕ) : List ℕ → ℤ
  | [] => 0
  | _ :: gs => (b : ℤ) ^ wordSpan gs + stateWalkOffset b gs

/-- Base value `stateWalkOffset b [] = 0`. -/
@[simp]
theorem stateWalkOffset_nil (b : ℕ) : stateWalkOffset b [] = 0 := by rfl

/-- Cons recurrence for `stateWalkOffset`. -/
@[simp]
theorem stateWalkOffset_cons (b g : ℕ) (gs : List ℕ) :
    stateWalkOffset b (g :: gs) = (b : ℤ) ^ wordSpan gs + stateWalkOffset b gs := by rfl

/-- Closed-form affine expression for `stateWalk b μ gs` with integer offset depending only on
`b` and `gs`. -/
theorem stateWalk_eq_pow_mul_sub_int (b : ℕ) (μ : ℚ) (gs : List ℕ) :
    stateWalk b μ gs = (b : ℚ) ^ wordSpan gs * μ - (stateWalkOffset b gs : ℚ) := by
  induction gs generalizing μ with
  | nil => rw [stateWalk_nil, wordSpan_nil, stateWalkOffset_nil]; ring
  | cons g gs ih =>
      rw [stateWalk_cons, ih, stateStep_def, wordSpan_cons, stateWalkOffset_cons, pow_add]
      push_cast; ring

private theorem dvd_of_mem_primeFactors_radicalPart {b n p : ℕ}
    (hp : p ∈ (Nat.radicalPart b n).primeFactors) : p ∣ b :=
  Nat.isRadicalSmooth_radicalPart b n p (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

/-- The $b$-primary part $q_b$ divides $b^t$ where $t = \sum_\ell v_\ell(q_b)$, with
$t \le \log_2 q_b$. -/
theorem radicalPart_dvd_pow_factorization_sum (b q_den : ℕ) :
    let q_b := Nat.radicalPart b q_den
    let t := q_b.factorization.sum (fun _ e ↦ e)
    q_b ∣ b ^ t ∧ (t : ℝ) ≤ Real.logb 2 (q_b : ℝ) := by
  intro q_b t
  have hqb_pos : 1 ≤ q_b := Nat.succ_le_of_lt (Nat.radicalPart_pos b q_den)
  have hfac_prod : ∏ p ∈ q_b.primeFactors, p ^ q_b.factorization p = q_b :=
    (Nat.prod_primeFactors_pow_factorization (Nat.one_le_iff_ne_zero.mp hqb_pos)).symm
  have ht_eq : t = ∑ p ∈ q_b.primeFactors, q_b.factorization p := by
    simp only [t, Finsupp.sum, Nat.support_factorization]
  have hdvd : q_b ∣ b ^ t := by
    rw [← hfac_prod, ht_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
      pow_dvd_pow_of_dvd (dvd_of_mem_primeFactors_radicalPart hp) _
  have h2pow : 2 ^ t ≤ q_b := by
    rw [← hfac_prod, ht_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun p hp ↦
      Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
  refine ⟨hdvd, (Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hqb_pos)).mpr ?_⟩
  rw [Real.rpow_natCast]; exact_mod_cast h2pow

/-- The $b$-primary part $q_b$ divides $b^{\lfloor \log_2 q_b \rfloor}$ with
$\lfloor \log_2 q_b \rfloor \le \log_2 q_b$. -/
theorem radicalPart_dvd_pow_log2 (b q_den : ℕ) :
    Nat.radicalPart b q_den ∣ b ^ Nat.log 2 (Nat.radicalPart b q_den) ∧
      (Nat.log 2 (Nat.radicalPart b q_den) : ℝ) ≤
        Real.logb 2 (Nat.radicalPart b q_den : ℝ) := by
  set q_b := Nat.radicalPart b q_den
  have hqb_pos : 1 ≤ q_b := Nat.succ_le_of_lt (Nat.radicalPart_pos b q_den)
  obtain ⟨hdvd, ht_le⟩ := radicalPart_dvd_pow_factorization_sum b q_den
  set t₀ := q_b.factorization.sum (fun _ e ↦ e)
  have hqbR : (0 : ℝ) < (q_b : ℝ) := by exact_mod_cast hqb_pos
  have h2t₀R := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hqbR).mp ht_le
  rw [Real.rpow_natCast] at h2t₀R
  have ht₀_log : t₀ ≤ Nat.log 2 q_b :=
    Nat.le_log_of_pow_le (by norm_num) (by exact_mod_cast h2t₀R)
  refine ⟨dvd_trans hdvd (Nat.pow_dvd_pow b ht₀_log),
    (Real.le_logb_iff_rpow_le (by norm_num) hqbR).mpr ?_⟩
  rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : q_b ≠ 0)

/-- Clearing the $b$-primary part $q_b$ of $\mu_0.\mathrm{den}$ along any walk whose span $h$
satisfies $q_b \mid b^h$ leaves reduced denominator equal to
`Nat.radicalCoprimePart b μ₀.den`. -/
theorem coprime_den_after_clearing (b : ℕ) (μ₀ : ℚ) (gs_clear : List ℕ)
    (hdvd : Nat.radicalPart b μ₀.den ∣ b ^ wordSpan gs_clear) :
    (stateWalk b μ₀ gs_clear).den = Nat.radicalCoprimePart b μ₀.den := by
  set q_b := Nat.radicalPart b μ₀.den
  set q := Nat.radicalCoprimePart b μ₀.den
  set h := wordSpan gs_clear
  set k := b ^ h / q_b
  have hqb_pos : 1 ≤ q_b := Nat.succ_le_of_lt (Nat.radicalPart_pos b μ₀.den)
  have hq_pos : 1 ≤ q := Nat.succ_le_of_lt (Nat.radicalCoprimePart_pos b μ₀.den)
  have hfac : q_b * q = μ₀.den := Nat.radicalPart_mul_radicalCoprimePart b μ₀.den_nz
  have hmul_k : q_b * k = b ^ h := Nat.mul_div_cancel' hdvd
  have hcop_kq : Nat.Coprime k q :=
    (((Nat.coprime_radicalCoprimePart b μ₀.den).pow_right h).coprime_dvd_right
      ⟨q_b, by linarith⟩).symm
  have hcop_num_q : Nat.Coprime μ₀.num.natAbs q :=
    μ₀.reduced.coprime_dvd_right ⟨q_b, by linarith⟩
  set N : ℤ := (k : ℤ) * μ₀.num - stateWalkOffset b gs_clear * (q : ℤ)
  have hcop_N : Nat.Coprime N.natAbs q := by
    have h1 : IsCoprime (k : ℤ) (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_kq)
    have h2 : IsCoprime μ₀.num (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_num_q)
    have h4 : IsCoprime N (q : ℤ) := by
      convert (h1.mul_left h2).add_mul_left_left (-stateWalkOffset b gs_clear) using 1
      dsimp only [N]; ring
    simpa using Int.isCoprime_iff_nat_coprime.mp h4
  have hwalk_eq : stateWalk b μ₀ gs_clear = (N : ℚ) / ((q : ℤ) : ℚ) := by
    rw [stateWalk_eq_pow_mul_sub_int]
    have hμ₀ : μ₀ = (μ₀.num : ℚ) / ((q_b : ℚ) * (q : ℚ)) := by
      conv_lhs => rw [← Rat.num_div_den μ₀]
      rw [← hfac]; push_cast; rfl
    have hbh : ((b : ℚ) ^ h) = (q_b : ℚ) * (k : ℚ) := by exact_mod_cast hmul_k.symm
    have hqb_ne : (q_b : ℚ) ≠ 0 := by exact_mod_cast (by omega : q_b ≠ 0)
    have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [hμ₀, hbh]; simp only [N]; push_cast; field_simp
  rw [hwalk_eq]
  exact_mod_cast Rat.den_div_eq_of_coprime (a := N) (b := (q : ℤ))
    (by exact_mod_cast hq_pos) (by simpa using hcop_N)

/-- If `μ.den` is coprime to `b`, then `stateWalk b μ gs` preserves `μ.den`. -/
theorem coprime_den_preserved_walk {b : ℕ} {μ : ℚ} (hcop : Nat.Coprime μ.den b) (gs : List ℕ) :
    (stateWalk b μ gs).den = μ.den := by
  have heq := Nat.eq_radicalPart_and_radicalCoprimePart_of_mul_eq μ.den_nz Nat.zero_lt_one
    (Nat.isRadicalSmooth_one b) hcop (one_mul _)
  have hdvd : Nat.radicalPart b μ.den ∣ b ^ wordSpan gs := by
    rw [← heq.1]; exact one_dvd _
  rw [coprime_den_after_clearing b μ gs hdvd, ← heq.2]

/-- If `μ.den` is coprime to `b`, then `stateStep b μ g` preserves `μ.den`. -/
theorem coprime_den_preserved_step {b : ℕ} {μ : ℚ} (hcop : Nat.Coprime μ.den b) (g : ℕ) :
    (stateStep b μ g).den = μ.den := by
  simpa only [stateWalk_cons, stateWalk_nil] using coprime_den_preserved_walk hcop [g]

/-- Every interior top-coefficient state has reduced denominator at least $2$. -/
theorem two_le_den_of_isInteriorState {b : ℕ} {μ : ℚ} (hb : 2 ≤ b) (hμ : IsInteriorState b μ) :
    2 ≤ μ.den := by
  rw [isInteriorState_iff] at hμ
  have hb1 : (1 : ℚ) ≤ ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ b - 1)
  have hμ_pos : 0 < μ := pos_of_mul_pos_right hμ.1 (by positivity)
  have hμ_lt1 : μ < 1 := by nlinarith [hμ.2]
  have hden_pos : 1 ≤ μ.den := Nat.one_le_iff_ne_zero.mpr μ.den_nz
  by_contra hlt
  have hnum_eq : (μ.num : ℚ) = μ := Rat.intCast_num_of_den_eq_one (by omega)
  rw [← hnum_eq] at hμ_pos hμ_lt1
  have h1 : 0 < μ.num := by exact_mod_cast hμ_pos
  have h2 : μ.num < 1 := by exact_mod_cast hμ_lt1
  omega

/-- Reduced numerator bounds $1 \le r < q / (b - 1)$ for an interior state $\mu = r / q$. -/
theorem num_bounds_of_isInteriorState {b : ℕ} {μ : ℚ} (hb : 2 ≤ b) (hμ : IsInteriorState b μ) :
    1 ≤ μ.num ∧ (μ.num : ℚ) < (μ.den : ℚ) / ((b - 1 : ℕ) : ℚ) := by
  rw [isInteriorState_iff] at hμ
  have hb1_pos : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
  have hμ_pos : 0 < μ := pos_of_mul_pos_right hμ.1 hb1_pos.le
  have hden_pos : (0 : ℚ) < (μ.den : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero μ.den_nz)
  refine ⟨by have := Rat.num_pos.mpr hμ_pos; omega, (lt_div_iff₀ hb1_pos).mpr ?_⟩
  calc
    (μ.num : ℚ) * ((b - 1 : ℕ) : ℚ) = (((b - 1 : ℕ) : ℚ) * μ) * (μ.den : ℚ) := by
      rw [← Rat.mul_den_eq_num μ]; ring
    _ < 1 * (μ.den : ℚ) := by gcongr; exact hμ.2
    _ = (μ.den : ℚ) := one_mul _

/-- Interior numerator recurrence $b^g r_{\mathrm{prev}} = q + r_{\mathrm{next}}$, numerator range
bounds, and single-gap bound $b^g < 2 q$ for consecutive interior states with coprime
denominator $q$. -/
theorem interior_step_num_recurrence {b g : ℕ} {μ_prev : ℚ} (hb : 2 ≤ b)
    (hprev : IsInteriorState b μ_prev) (hnext : IsInteriorState b (stateStep b μ_prev g))
    (hcop : Nat.Coprime μ_prev.den b) :
    1 ≤ μ_prev.num ∧
      (μ_prev.num : ℚ) < (μ_prev.den : ℚ) / ((b - 1 : ℕ) : ℚ) ∧
      1 ≤ (stateStep b μ_prev g).num ∧
      ((stateStep b μ_prev g).num : ℚ) < (μ_prev.den : ℚ) / ((b - 1 : ℕ) : ℚ) ∧
      (b : ℤ) ^ g * μ_prev.num = (μ_prev.den : ℤ) + (stateStep b μ_prev g).num ∧
      (b : ℝ) ^ g < 2 * (μ_prev.den : ℝ) := by
  have hden_eq : (stateStep b μ_prev g).den = μ_prev.den := coprime_den_preserved_step hcop g
  obtain ⟨hp1, hp2⟩ := num_bounds_of_isInteriorState hb hprev
  obtain ⟨hn1, hn2⟩ := num_bounds_of_isInteriorState hb hnext
  rw [hden_eq] at hn2
  have hrecQ : ((b : ℤ) ^ g * μ_prev.num : ℚ) =
      ((μ_prev.den : ℤ) + (stateStep b μ_prev g).num : ℚ) := by
    have hmul_next : stateStep b μ_prev g * (μ_prev.den : ℚ) =
        ((stateStep b μ_prev g).num : ℚ) := by
      simpa only [hden_eq] using Rat.mul_den_eq_num (stateStep b μ_prev g)
    conv_lhs at hmul_next => rw [stateStep_def]
    have hexp : ((b : ℚ) ^ g * μ_prev - 1) * (μ_prev.den : ℚ) =
        (b : ℚ) ^ g * (μ_prev * (μ_prev.den : ℚ)) - (μ_prev.den : ℚ) := by ring
    rw [hexp, Rat.mul_den_eq_num] at hmul_next
    push_cast; linarith
  have hrec : (b : ℤ) ^ g * μ_prev.num = (μ_prev.den : ℤ) + (stateStep b μ_prev g).num := by
    exact_mod_cast hrecQ
  refine ⟨hp1, hp2, hn1, hn2, hrec, ?_⟩
  have hbg_le : (b : ℤ) ^ g ≤ (μ_prev.den : ℤ) + (stateStep b μ_prev g).num :=
    (by have : 0 ≤ (b : ℤ) ^ g := pow_nonneg (by omega) g; nlinarith :
      (b : ℤ) ^ g ≤ (b : ℤ) ^ g * μ_prev.num).trans hrec.le
  have hbgQ : ((b : ℚ) ^ g) ≤ (μ_prev.den : ℚ) + ((stateStep b μ_prev g).num : ℚ) := by
    exact_mod_cast hbg_le
  have hdiv_le : (μ_prev.den : ℚ) / ((b - 1 : ℕ) : ℚ) ≤ (μ_prev.den : ℚ) :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ b - 1))
  exact_mod_cast (by linarith : ((b : ℚ) ^ g) < 2 * (μ_prev.den : ℚ))

/-- Predicate stating that $\mu$ and all intermediate and terminal states along `gs` satisfy
`IsInteriorState b`. -/
def IsInteriorWalk (b : ℕ) (μ : ℚ) : List ℕ → Prop
  | [] => IsInteriorState b μ
  | g :: gs => IsInteriorState b μ ∧ IsInteriorWalk b (stateStep b μ g) gs

/-- Base equivalence for `IsInteriorWalk` on `[]`. -/
@[simp]
theorem isInteriorWalk_nil_iff (b : ℕ) (μ : ℚ) :
    IsInteriorWalk b μ [] ↔ IsInteriorState b μ := by rfl

/-- Cons equivalence for `IsInteriorWalk`. -/
@[simp]
theorem isInteriorWalk_cons_iff (b : ℕ) (μ : ℚ) (g : ℕ) (gs : List ℕ) :
    IsInteriorWalk b μ (g :: gs) ↔
      IsInteriorState b μ ∧ IsInteriorWalk b (stateStep b μ g) gs := by rfl

/-- Initial state of an `IsInteriorWalk` is interior. -/
theorem IsInteriorWalk.head {b : ℕ} {μ : ℚ} {gs : List ℕ} (h : IsInteriorWalk b μ gs) :
    IsInteriorState b μ := by
  cases gs with
  | nil => exact h
  | cons _ _ => exact h.1

/-- Splitting equivalence for `IsInteriorWalk` across list concatenation. -/
@[simp]
theorem isInteriorWalk_append_iff (b : ℕ) (μ : ℚ) (gs₁ gs₂ : List ℕ) :
    IsInteriorWalk b μ (gs₁ ++ gs₂) ↔
      IsInteriorWalk b μ gs₁ ∧ IsInteriorWalk b (stateWalk b μ gs₁) gs₂ := by
  induction gs₁ generalizing μ with
  | nil =>
      simp only [List.nil_append, isInteriorWalk_nil_iff, stateWalk_nil]
      exact ⟨fun h ↦ ⟨h.head, h⟩, fun h ↦ h.2⟩
  | cons g gs₁ ih =>
      simp only [List.cons_append, isInteriorWalk_cons_iff, stateWalk_cons, ih, and_assoc]

/-- Terminal state of an `IsInteriorWalk` is interior. -/
theorem IsInteriorWalk.stateWalk_end {b : ℕ} {μ : ℚ} {gs : List ℕ} (h : IsInteriorWalk b μ gs) :
    IsInteriorState b (stateWalk b μ gs) :=
  ((isInteriorWalk_append_iff b μ gs []).mp (by simpa using h)).2

/-- Prefix characterization of `IsInteriorWalk`: every prefix walk ends in an interior state. -/
theorem isInteriorWalk_iff_forall_prefix (b : ℕ) (μ : ℚ) (gs : List ℕ) :
    IsInteriorWalk b μ gs ↔ ∀ p : List ℕ, p <+: gs → IsInteriorState b (stateWalk b μ p) := by
  constructor
  · rintro h p ⟨s, rfl⟩
    exact (((isInteriorWalk_append_iff b μ p s).mp h).1).stateWalk_end
  · induction gs generalizing μ with
    | nil => intro h; simpa using h [] List.nil_prefix
    | cons g gs ih =>
        intro h
        refine ⟨by simpa using h [] List.nil_prefix, ih (stateStep b μ g) fun p hp ↦ ?_⟩
        simpa only [stateWalk_cons] using h (g :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

/-- Along an interior walk `gs` of length $n \ge 1$ and span $G$ starting at $\mu$ with coprime
denominator $q = \mu.\mathrm{den}$, every gap $g \in \mathrm{gs}$ satisfies $b^g < 2 q$ and the
mean gap $z = G / n$ satisfies $b^z \le 2 q$. -/
theorem interior_walk_pow_mean_le_two_mul_den {b : ℕ} {μ : ℚ} {gs : List ℕ} (hb : 2 ≤ b)
    (hcop : Nat.Coprime μ.den b) (hwalk : IsInteriorWalk b μ gs) (hlen : 1 ≤ gs.length) :
    (∀ g ∈ gs, (b : ℝ) ^ g < 2 * (μ.den : ℝ)) ∧
      (b : ℝ) ^ ((wordSpan gs : ℝ) / (gs.length : ℝ)) ≤ 2 * (μ.den : ℝ) := by
  have hgap : ∀ {ν : ℚ} {ws : List ℕ}, Nat.Coprime ν.den b → IsInteriorWalk b ν ws →
      ∀ g ∈ ws, (b : ℝ) ^ g < 2 * (ν.den : ℝ) := by
    intro ν ws; induction ws generalizing ν with
    | nil => intro _ _ _ hg; cases hg
    | cons g₀ ws ih =>
        intro hcop' hw g hg
        rw [isInteriorWalk_cons_iff] at hw
        rcases List.mem_cons.mp hg with rfl | hg_rest
        · exact (interior_step_num_recurrence hb hw.1 hw.2.head hcop').2.2.2.2.2
        · have hden_step := coprime_den_preserved_step hcop' g₀
          have hlt := ih (by rwa [hden_step]) hw.2 g hg_rest
          rwa [hden_step] at hlt
  have hall := hgap hcop hwalk
  refine ⟨hall, ?_⟩
  have h2q_pos : (0 : ℝ) < 2 * (μ.den : ℝ) := by
    have := Nat.pos_of_ne_zero μ.den_nz; positivity
  have hprod : ∀ ws : List ℕ, (∀ g ∈ ws, (b : ℝ) ^ g < 2 * (μ.den : ℝ)) →
      (b : ℝ) ^ wordSpan ws ≤ (2 * (μ.den : ℝ)) ^ ws.length := by
    intro ws; induction ws with
    | nil => intro _; simp
    | cons g₀ ws ih =>
        intro hws; rw [wordSpan_cons, List.length_cons, pow_add, pow_succ']
        exact mul_le_mul (hws g₀ List.mem_cons_self).le
          (ih fun g hg ↦ hws g (List.mem_cons_of_mem _ hg)) (by positivity) h2q_pos.le
  have hn_pos : (0 : ℝ) < (gs.length : ℝ) := by exact_mod_cast hlen
  have hrpow := Real.rpow_le_rpow (by positivity) (hprod gs hall) (one_div_nonneg.mpr hn_pos.le)
  have hlhs : ((b : ℝ) ^ wordSpan gs) ^ ((1 : ℝ) / (gs.length : ℝ)) =
      (b : ℝ) ^ ((wordSpan gs : ℝ) / (gs.length : ℝ)) := by
    rw [← Real.rpow_natCast (b : ℝ) (wordSpan gs), ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hrhs : ((2 * (μ.den : ℝ)) ^ gs.length) ^ ((1 : ℝ) / (gs.length : ℝ)) =
      2 * (μ.den : ℝ) := by
    rw [← Real.rpow_natCast (2 * (μ.den : ℝ)) gs.length, ← Real.rpow_mul h2q_pos.le,
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  rwa [hlhs, hrhs] at hrpow

/-! ### Dyadic bands, block scale, and canonical greedy block partition -/

/-- Largest power of $2$ at most $x \ge 1$, defined as $2^{\lfloor \log_2 x \rfloor}$. -/
noncomputable def dyadicFloor (x : ℝ) : ℕ := 2 ^ Nat.floor (Real.logb 2 x)

/-- Unfolding lemma for `dyadicFloor`. -/
theorem dyadicFloor_def (x : ℝ) : dyadicFloor x = 2 ^ Nat.floor (Real.logb 2 x) := by rfl

/-- Every `dyadicFloor x` is a positive power of $2$. -/
theorem exists_eq_two_pow_dyadicFloor (x : ℝ) :
    1 ≤ dyadicFloor x ∧ ∃ k : ℕ, dyadicFloor x = 2 ^ k :=
  ⟨Nat.one_le_two_pow, ⟨Nat.floor (Real.logb 2 x), rfl⟩⟩

/-- Dyadic bracket $D \le x < 2 D$ for $x \ge 1$ with $D = \mathrm{dyadicFloor}(x)$. -/
theorem dyadicFloor_le_and_lt_two_mul {x : ℝ} (hx : 1 ≤ x) :
    (dyadicFloor x : ℝ) ≤ x ∧ x < 2 * (dyadicFloor x : ℝ) := by
  set k := Nat.floor (Real.logb 2 x)
  have hk_le : (k : ℝ) ≤ Real.logb 2 x := Nat.floor_le (Real.logb_nonneg (by norm_num) hx)
  have hk_lt : Real.logb 2 x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx_eq : (2 : ℝ) ^ Real.logb 2 x = x :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  rw [dyadicFloor_def]
  refine ⟨?_, ?_⟩
  · calc
      ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by simp
      _ ≤ (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_le_rpow_left_iff (by norm_num)).mpr hk_le
      _ = x := hx_eq
  · calc
      x = (2 : ℝ) ^ Real.logb 2 x := hx_eq.symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) := (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr hk_lt
      _ = 2 * ((2 ^ k : ℕ) : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]; push_cast; ring

/-- Largest power of $2$ at most a positive natural number $q$, defined as
$2^{\lfloor \log_2 q \rfloor}$. -/
def natDyadicFloor (q : ℕ) : ℕ := 2 ^ Nat.log 2 q

/-- Unfolding lemma for `natDyadicFloor`. -/
theorem natDyadicFloor_def (q : ℕ) : natDyadicFloor q = 2 ^ Nat.log 2 q := by rfl

/-- Dyadic bracket $D \le q < 2 D$ for $q \ge 1$ with $D = \mathrm{natDyadicFloor}(q)$. -/
theorem natDyadicFloor_le_and_lt_two_mul {q : ℕ} (hq : 1 ≤ q) :
    natDyadicFloor q ≤ q ∧ q < 2 * natDyadicFloor q := by
  rw [natDyadicFloor_def]
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
  exact ⟨Nat.pow_log_le_self 2 (by omega), by rwa [pow_succ'] at hlt⟩

/-- Compatibility $b^Z \le 4 D$ between dyadic bands $q < 2 D$ and $Z \le z$ when
$b^z \le 2 q$. -/
theorem pow_band_le_four_mul_dyadic {b q D Z : ℕ} {z : ℝ} (hb : 2 ≤ b) (hqD : q < 2 * D)
    (hZz : (Z : ℝ) ≤ z) (hbz : (b : ℝ) ^ z ≤ 2 * (q : ℝ)) :
    (b : ℝ) ^ Z ≤ 4 * (D : ℝ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hpow : (b : ℝ) ^ Z ≤ (b : ℝ) ^ z := by
    rw [← Real.rpow_natCast]; exact (Real.rpow_le_rpow_left_iff hb1).mpr hZz
  have hqR : (q : ℝ) < 2 * (D : ℝ) := by exact_mod_cast hqD
  linarith

/-- Block scale $\ell_D = \lceil \log_b (4 D) \rceil$ associated to denominator band $D$. -/
noncomputable def blockScale (b D : ℕ) : ℕ := Nat.ceil (Real.logb (b : ℝ) (4 * (D : ℝ)))

/-- Unfolding lemma for `blockScale`. -/
theorem blockScale_def (b D : ℕ) :
    blockScale b D = Nat.ceil (Real.logb (b : ℝ) (4 * (D : ℝ))) := by rfl

/-- Positivity $1 \le \ell_D$ and lower power bound $4 D \le b^{\ell_D}$ for $b \ge 2$ and
$D \ge 1$. -/
theorem blockScale_pos_and_four_mul_le_pow {b D : ℕ} (hb : 2 ≤ b) (hD : 1 ≤ D) :
    1 ≤ blockScale b D ∧ 4 * D ≤ b ^ blockScale b D := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have h4D : (1 : ℝ) < 4 * (D : ℝ) := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hpos : 1 ≤ blockScale b D := by
    rw [blockScale_def]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.logb_pos hb1 h4D)).ne'
  refine ⟨hpos, ?_⟩
  have hceil : Real.logb (b : ℝ) (4 * (D : ℝ)) ≤ (blockScale b D : ℝ) := Nat.le_ceil _
  have hrpow : 4 * (D : ℝ) ≤ (b : ℝ) ^ blockScale b D := by
    calc
      4 * (D : ℝ) = (b : ℝ) ^ Real.logb (b : ℝ) (4 * (D : ℝ)) :=
        (Real.rpow_logb (by positivity) hb1.ne' (by positivity)).symm
      _ ≤ (b : ℝ) ^ (blockScale b D : ℝ) := (Real.rpow_le_rpow_left_iff hb1).mpr hceil
      _ = (b : ℝ) ^ blockScale b D := Real.rpow_natCast _ _
  exact_mod_cast hrpow

/-- Every interior gap $g$ satisfying $b^g < 2 q$ in a band $q < 2 D$ obeys $g \le \ell_D$. -/
theorem le_blockScale_of_pow_lt_two_mul {b g q D : ℕ} (hb : 2 ≤ b) (hD : 1 ≤ D)
    (hpow : (b : ℝ) ^ g < 2 * (q : ℝ)) (hqD : q < 2 * D) :
    g ≤ blockScale b D := by
  have h4D : 4 * (D : ℝ) ≤ (b : ℝ) ^ blockScale b D := by
    exact_mod_cast (blockScale_pos_and_four_mul_le_pow hb hD).2
  have hqR : (q : ℝ) < 2 * (D : ℝ) := by exact_mod_cast hqD
  by_contra hgt
  have hle : (b : ℝ) ^ blockScale b D ≤ (b : ℝ) ^ g :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega)
  linarith

/-- Logarithmic upper bound $\ell_D \le s \lceil \log_b N \rceil + (\log_b (4 C_A) + 1)$ whenever
$D \le C_A W^s$ and $1 \le W \le N$. -/
theorem blockScale_le_mul_ceil_add {b D W N s : ℕ} {C_A : ℝ} (hb : 2 ≤ b) (hD : 1 ≤ D)
    (hW : 1 ≤ W) (hWN : W ≤ N) (hDC : (D : ℝ) ≤ C_A * (W : ℝ) ^ s) :
    (blockScale b D : ℝ) ≤
      (s : ℝ) * (Nat.ceil (Real.logb (b : ℝ) (N : ℝ)) : ℝ) +
        (Real.logb (b : ℝ) (4 * C_A) + 1) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hWNR : (W : ℝ) ≤ (N : ℝ) := by exact_mod_cast hWN
  have hWs_pos : (0 : ℝ) < (W : ℝ) ^ s := by
    have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    positivity
  have hCA_pos : 0 < C_A := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hWs_pos.le]
  have h4D_le : 4 * (D : ℝ) ≤ (4 * C_A) * (N : ℝ) ^ s :=
    (by linarith : 4 * (D : ℝ) ≤ (4 * C_A) * (W : ℝ) ^ s).trans (by gcongr)
  have hceil_lt : (blockScale b D : ℝ) ≤ Real.logb (b : ℝ) (4 * (D : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (Real.logb_nonneg hb1 (by linarith))).le
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_trans hW hWN)
  have hlog_le : Real.logb (b : ℝ) (4 * (D : ℝ)) ≤
      Real.logb (b : ℝ) (4 * C_A) + (s : ℝ) * Real.logb (b : ℝ) (N : ℝ) := by
    calc
      Real.logb (b : ℝ) (4 * (D : ℝ))
        ≤ Real.logb (b : ℝ) ((4 * C_A) * (N : ℝ) ^ s) :=
          Real.logb_le_logb_of_le hb1 (by positivity) h4D_le
      _ = Real.logb (b : ℝ) (4 * C_A) + (s : ℝ) * Real.logb (b : ℝ) (N : ℝ) := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  have hs_mul : (s : ℝ) * Real.logb (b : ℝ) (N : ℝ) ≤
      (s : ℝ) * (Nat.ceil (Real.logb (b : ℝ) (N : ℝ)) : ℝ) := by
    gcongr; exact Nat.le_ceil _
  linarith

/-- Splits `gs` into `(pref, suff)` where `pref` is the shortest initial segment whose `wordSpan`
reaches `target` when `target ≤ wordSpan gs` (and `(gs, [])` if `wordSpan gs < target`). -/
def spanSplit : ℕ → List ℕ → List ℕ × List ℕ
  | 0, gs => ([], gs)
  | _ + 1, [] => ([], [])
  | t + 1, g :: gs =>
      if t + 1 ≤ g then ([g], gs)
      else let p := spanSplit (t + 1 - g) gs; (g :: p.1, p.2)

@[simp]
theorem spanSplit_zero (gs : List ℕ) : spanSplit 0 gs = ([], gs) := by cases gs <;> rfl

@[simp]
theorem spanSplit_succ_nil (t : ℕ) : spanSplit (t + 1) [] = ([], []) := by rfl

/-- Recursive step of `spanSplit` on a positive target `t + 1` and non-empty word `g :: gs`. -/
theorem spanSplit_succ_cons (t g : ℕ) (gs : List ℕ) :
    spanSplit (t + 1) (g :: gs) =
      if t + 1 ≤ g then ([g], gs)
      else ((g :: (spanSplit (t + 1 - g) gs).1), (spanSplit (t + 1 - g) gs).2) := by rfl

/-- `spanSplit` always partitions `gs` as `pref ++ suff = gs`. -/
theorem spanSplit_append (target : ℕ) (gs : List ℕ) :
    (spanSplit target gs).1 ++ (spanSplit target gs).2 = gs := by
  induction gs generalizing target with
  | nil => cases target <;> rfl
  | cons g gs ih =>
      cases target with
      | zero => rfl
      | succ t =>
          simp only [spanSplit]
          split_ifs with h
          · rfl
          · simp only [List.cons_append, ih (t + 1 - g)]

/-- Lower bound `target ≤ wordSpan (spanSplit target gs).1` whenever `target ≤ wordSpan gs`. -/
theorem le_wordSpan_spanSplit_fst {target : ℕ} {gs : List ℕ} (h : target ≤ wordSpan gs) :
    target ≤ wordSpan (spanSplit target gs).1 := by
  induction gs generalizing target with
  | nil =>
      rw [wordSpan_nil] at h
      obtain rfl : target = 0 := by omega
      simp [spanSplit]
  | cons g gs ih =>
      cases target with
      | zero => exact Nat.zero_le _
      | succ t =>
          rw [wordSpan_cons] at h
          simp only [spanSplit]
          split_ifs with htg
          · simpa using htg
          · have hih := ih (target := t + 1 - g) (by omega)
            rw [wordSpan_cons]; omega

/-- Upper bound `wordSpan (spanSplit target gs).1 ≤ target + M` when all gaps in `gs` are at most
`M`. -/
theorem wordSpan_spanSplit_fst_le {target M : ℕ} {gs : List ℕ} (hM : ∀ g ∈ gs, g ≤ M) :
    wordSpan (spanSplit target gs).1 ≤ target + M := by
  induction gs generalizing target with
  | nil => cases target <;> simp [spanSplit]
  | cons g gs ih =>
      cases target with
      | zero => simp [spanSplit]
      | succ t =>
          have hgM : g ≤ M := hM g List.mem_cons_self
          have hgsM : ∀ x ∈ gs, x ≤ M := fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)
          simp only [spanSplit]
          split_ifs with htg
          · simp only [wordSpan_cons, wordSpan_nil]; omega
          · have hih := ih (target := t + 1 - g) hgsM
            rw [wordSpan_cons]; omega

/-- Strictly shorter suffix after extracting a nonempty prefix reaching `target ≥ 1`. -/
theorem length_spanSplit_snd_lt {target : ℕ} {gs : List ℕ} (ht : 1 ≤ target)
    (h : target ≤ wordSpan gs) :
    (spanSplit target gs).2.length < gs.length := by
  have hge := le_wordSpan_spanSplit_fst h
  have hne : (spanSplit target gs).1 ≠ [] := by
    intro hemp; rw [hemp, wordSpan_nil] at hge; omega
  have happ := congr_arg List.length (spanSplit_append target gs)
  rw [List.length_append] at happ
  have hpos : 1 ≤ (spanSplit target gs).1.length := List.length_pos_iff.mpr hne
  omega

/-- A completed block segment in the canonical greedy block partition of an interior gap word,
recording its gap word, start and end indices in the ambient segment, and remaining span. -/
structure BlockSegment where
  /-- Gap word of the completed block. -/
  word : List ℕ
  /-- Starting gap index offset in the ambient segment. -/
  startIdx : ℕ
  /-- Ending gap index offset `startIdx + word.length` in the ambient segment. -/
  endIdx : ℕ
  /-- Total span of the suffix remaining after this completed block. -/
  remSpan : ℕ
  deriving DecidableEq, Repr

/-- Shifts `startIdx` and `endIdx` of a `BlockSegment` forward by `k`. -/
def shiftBlockSegment (k : ℕ) (blk : BlockSegment) : BlockSegment :=
  { blk with startIdx := k + blk.startIdx, endIdx := k + blk.endIdx }

@[simp]
theorem word_shiftBlockSegment (k : ℕ) (blk : BlockSegment) :
    (shiftBlockSegment k blk).word = blk.word := by rfl

@[simp]
theorem startIdx_shiftBlockSegment (k : ℕ) (blk : BlockSegment) :
    (shiftBlockSegment k blk).startIdx = k + blk.startIdx := by rfl

@[simp]
theorem endIdx_shiftBlockSegment (k : ℕ) (blk : BlockSegment) :
    (shiftBlockSegment k blk).endIdx = k + blk.endIdx := by rfl

@[simp]
theorem remSpan_shiftBlockSegment (k : ℕ) (blk : BlockSegment) :
    (shiftBlockSegment k blk).remSpan = blk.remSpan := by rfl

private def greedyBlocksAux (target offset : ℕ) (gs : List ℕ) : List BlockSegment :=
  if _h : 1 ≤ target ∧ target ≤ wordSpan gs then
    let split := spanSplit target gs
    { word := split.1, startIdx := offset, endIdx := offset + split.1.length,
      remSpan := wordSpan split.2 } ::
      greedyBlocksAux target (offset + split.1.length) split.2
  else []
termination_by gs.length
decreasing_by exact length_spanSplit_snd_lt _h.1 _h.2

private theorem greedyBlocksAux_eq_map (target offset : ℕ) {gs : List ℕ} :
    greedyBlocksAux target offset gs =
      (greedyBlocksAux target 0 gs).map (shiftBlockSegment offset) := by
  induction hlen : gs.length using Nat.strongRecOn generalizing gs offset with
  | ind n ih =>
      rw [greedyBlocksAux.eq_def, greedyBlocksAux.eq_def]
      split_ifs with h
      · dsimp only
        have hlt : (spanSplit target gs).2.length < n := hlen ▸ length_spanSplit_snd_lt h.1 h.2
        rw [zero_add, List.map_cons,
          ih _ hlt (offset + (spanSplit target gs).1.length) rfl,
          ih _ hlt (spanSplit target gs).1.length rfl, List.map_map]
        congr 1
        refine List.map_congr_left fun blk _ ↦ ?_
        cases blk; simp [shiftBlockSegment, add_assoc]
      · rfl

/-- Canonical greedy partition of a gap list `gs` into completed blocks whose span first reaches
`target`, discarding the final incomplete suffix of span `< target`. -/
def greedyBlocks (target : ℕ) (gs : List ℕ) : List BlockSegment :=
  greedyBlocksAux target 0 gs

/-- `greedyBlocks target gs` is empty when `target = 0` or `wordSpan gs < target`. -/
theorem greedyBlocks_eq_nil_of_not {target : ℕ} {gs : List ℕ}
    (h : ¬ (1 ≤ target ∧ target ≤ wordSpan gs)) :
    greedyBlocks target gs = [] := by
  rw [greedyBlocks, greedyBlocksAux.eq_def]; split_ifs; rfl

/-- Recursive step of `greedyBlocks` when `1 ≤ target` and `target ≤ wordSpan gs`. -/
theorem greedyBlocks_eq_cons {target : ℕ} {gs : List ℕ} (ht : 1 ≤ target)
    (h : target ≤ wordSpan gs) :
    greedyBlocks target gs =
      { word := (spanSplit target gs).1, startIdx := 0,
        endIdx := (spanSplit target gs).1.length,
        remSpan := wordSpan (spanSplit target gs).2 } ::
        (greedyBlocks target (spanSplit target gs).2).map
          (shiftBlockSegment (spanSplit target gs).1.length) := by
  rw [greedyBlocks, greedyBlocksAux.eq_def]
  split_ifs with hc
  · dsimp only; rw [zero_add, greedyBlocksAux_eq_map, ← greedyBlocks]
  · exact absurd ⟨ht, h⟩ hc

/-- Discarded incomplete tail remaining after all completed greedy blocks of `gs`. -/
def incompleteTail (target : ℕ) (gs : List ℕ) : List ℕ :=
  if _h : 1 ≤ target ∧ target ≤ wordSpan gs then
    incompleteTail target (spanSplit target gs).2
  else gs
termination_by gs.length
decreasing_by exact length_spanSplit_snd_lt _h.1 _h.2

/-- Structural and slice invariants for every completed block in `greedyBlocks target gs`. -/
theorem mem_greedyBlocks_props {target : ℕ} {gs : List ℕ} {blk : BlockSegment}
    (hmem : blk ∈ greedyBlocks target gs) :
    1 ≤ target ∧
      blk.endIdx = blk.startIdx + blk.word.length ∧
      1 ≤ blk.word.length ∧
      blk.endIdx ≤ gs.length ∧
      gs.take blk.startIdx ++ blk.word ++ gs.drop blk.endIdx = gs ∧
      blk.remSpan = wordSpan (gs.drop blk.endIdx) ∧
      target ≤ wordSpan blk.word := by
  induction hlen : gs.length using Nat.strongRecOn generalizing gs blk with
  | ind n ih =>
      by_cases hc : 1 ≤ target ∧ target ≤ wordSpan gs
      · rw [greedyBlocks_eq_cons hc.1 hc.2, List.mem_cons] at hmem
        set p := (spanSplit target gs).1
        set s := (spanSplit target gs).2
        have hps : p ++ s = gs := spanSplit_append target gs
        have hp_ge : target ≤ wordSpan p := le_wordSpan_spanSplit_fst hc.2
        have hp_pos : 1 ≤ p.length := List.length_pos_iff.mpr fun hemp ↦ by
          rw [hemp, wordSpan_nil] at hp_ge; omega
        have hn_eq : p.length + s.length = n := by rw [← List.length_append, hps, hlen]
        rcases hmem with rfl | htail
        · dsimp only
          refine ⟨hc.1, by simp, hp_pos, by omega, ?_, ?_, hp_ge⟩
          · rw [← hps, List.take_zero, List.nil_append, List.drop_left]
          · rw [← hps, List.drop_left]
        · rcases List.mem_map.mp htail with ⟨blk', hblk', rfl⟩
          have hlt : s.length < n := hlen ▸ length_spanSplit_snd_lt hc.1 hc.2
          obtain ⟨ht1, hend, hwpos, hend_le, hslice, hrem, hspan⟩ := ih s.length hlt hblk' rfl
          dsimp only [shiftBlockSegment]
          have htake : gs.take (p.length + blk'.startIdx) = p ++ s.take blk'.startIdx := by
            rw [← hps, List.take_append, List.take_of_length_le (by omega),
              Nat.add_sub_cancel_left]
          have hdrop : gs.drop (p.length + blk'.endIdx) = s.drop blk'.endIdx := by
            rw [← hps, List.drop_append, List.drop_of_length_le (by omega),
              Nat.add_sub_cancel_left, List.nil_append]
          refine ⟨ht1, by omega, hwpos, by omega, ?_, by rw [hdrop, hrem], hspan⟩
          rw [htake, hdrop, List.append_assoc, List.append_assoc, ← List.append_assoc (s.take _),
            hslice, hps]
      · rw [greedyBlocks_eq_nil_of_not hc] at hmem; cases hmem

/-- Span bounds $3 \ell_D \le \mathrm{wordSpan}(B) \le 4 \ell_D$ and gap bounds for every
completed block in `greedyBlocks (3 * ellD) gs` when all gaps in `gs` lie in $[1, \ell_D]$. -/
theorem greedyBlocks_span_bounds {ellD : ℕ} {gs : List ℕ} {blk : BlockSegment}
    (hgs : ∀ g ∈ gs, 1 ≤ g ∧ g ≤ ellD) (hmem : blk ∈ greedyBlocks (3 * ellD) gs) :
    (∀ g ∈ blk.word, 1 ≤ g ∧ g ≤ ellD) ∧
      3 * ellD ≤ wordSpan blk.word ∧ wordSpan blk.word ≤ 4 * ellD := by
  induction hlen : gs.length using Nat.strongRecOn generalizing gs blk with
  | ind n ih =>
      by_cases hc : 1 ≤ 3 * ellD ∧ 3 * ellD ≤ wordSpan gs
      · rw [greedyBlocks_eq_cons hc.1 hc.2, List.mem_cons] at hmem
        have hps := spanSplit_append (3 * ellD) gs
        rcases hmem with rfl | htail
        · dsimp only
          have hle := wordSpan_spanSplit_fst_le (target := 3 * ellD) fun g hg ↦ (hgs g hg).2
          exact ⟨fun g hg ↦ hgs g (hps ▸ List.mem_append_left _ hg),
            le_wordSpan_spanSplit_fst hc.2, by omega⟩
        · rcases List.mem_map.mp htail with ⟨blk', hblk', rfl⟩
          have hlt := hlen ▸ length_spanSplit_snd_lt hc.1 hc.2
          simpa [shiftBlockSegment] using
            ih _ hlt (fun g hg ↦ hgs g (hps ▸ List.mem_append_right _ hg)) hblk' rfl
      · rw [greedyBlocks_eq_nil_of_not hc] at hmem; cases hmem

/-- Exact concatenation identity flattening all completed blocks and `incompleteTail`. -/
theorem flatten_greedyBlocks_append_incompleteTail (target : ℕ) (gs : List ℕ) :
    ((greedyBlocks target gs).map BlockSegment.word).flatten ++
      incompleteTail target gs = gs := by
  induction hlen : gs.length using Nat.strongRecOn generalizing gs with
  | ind n ih =>
      by_cases hc : 1 ≤ target ∧ target ≤ wordSpan gs
      · rw [greedyBlocks_eq_cons hc.1 hc.2, incompleteTail.eq_def]
        split_ifs
        have hlt := hlen ▸ length_spanSplit_snd_lt hc.1 hc.2
        have hmap : List.map BlockSegment.word
            (List.map (shiftBlockSegment (spanSplit target gs).1.length)
              (greedyBlocks target (spanSplit target gs).2)) =
            List.map BlockSegment.word (greedyBlocks target (spanSplit target gs).2) := by
          rw [List.map_map]; rfl
        rw [List.map_cons, List.flatten_cons, hmap, List.append_assoc,
          ih _ hlt _ rfl, spanSplit_append]
      · rw [greedyBlocks_eq_nil_of_not hc, incompleteTail.eq_def]
        split_ifs; rfl

/-- For `1 ≤ target`, `incompleteTail target gs` has span strictly below `target`. -/
theorem wordSpan_incompleteTail_lt {target : ℕ} (ht : 1 ≤ target) (gs : List ℕ) :
    wordSpan (incompleteTail target gs) < target := by
  induction hlen : gs.length using Nat.strongRecOn generalizing gs with
  | ind n ih =>
      rw [incompleteTail.eq_def]
      split_ifs with hc
      · exact ih _ (hlen ▸ length_spanSplit_snd_lt hc.1 hc.2) _ rfl
      · omega

private theorem wordSpan_flatten (ls : List (List ℕ)) :
    wordSpan ls.flatten = (ls.map wordSpan).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih => rw [List.flatten_cons, wordSpan_append, List.map_cons, List.sum_cons, ih]

/-- Exact span decomposition of `gs` into completed greedy blocks and `incompleteTail`, together
with `wordSpan gs - target ≤ ∑ wordSpan B` when `1 ≤ target`. -/
theorem sum_wordSpan_greedyBlocks_eq_and_ge {target : ℕ} (ht : 1 ≤ target) (gs : List ℕ) :
    ((greedyBlocks target gs).map (fun blk ↦ wordSpan blk.word)).sum +
        wordSpan (incompleteTail target gs) = wordSpan gs ∧
      wordSpan gs - target ≤
        ((greedyBlocks target gs).map (fun blk ↦ wordSpan blk.word)).sum := by
  have hcat := congr_arg wordSpan (flatten_greedyBlocks_append_incompleteTail target gs)
  rw [wordSpan_append, wordSpan_flatten, List.map_map] at hcat
  simp only [Function.comp_def] at hcat
  have htail := wordSpan_incompleteTail_lt ht gs
  exact ⟨hcat, by omega⟩

/-- Disjointness bound: total gap count across all completed blocks is at most `gs.length`. -/
theorem sum_length_greedyBlocks_le (target : ℕ) (gs : List ℕ) :
    ((greedyBlocks target gs).map (fun blk ↦ blk.word.length)).sum ≤ gs.length := by
  have hcat := congr_arg List.length (flatten_greedyBlocks_append_incompleteTail target gs)
  rw [List.length_append, List.length_flatten, List.map_map] at hcat
  simp only [Function.comp_def] at hcat
  omega

/-- Strict monotonicity of `endIdx` across `greedyBlocks target gs`. -/
theorem pairwise_lt_endIdx_greedyBlocks (target : ℕ) (gs : List ℕ) :
    ((greedyBlocks target gs).map BlockSegment.endIdx).Pairwise (· < ·) := by
  induction hlen : gs.length using Nat.strongRecOn generalizing gs with
  | ind n ih =>
      by_cases hc : 1 ≤ target ∧ target ≤ wordSpan gs
      · rw [greedyBlocks_eq_cons hc.1 hc.2, List.map_cons, List.pairwise_cons]
        have hlt := hlen ▸ length_spanSplit_snd_lt hc.1 hc.2
        refine ⟨fun y hy ↦ ?_, ?_⟩
        · rcases List.mem_map.mp hy with ⟨blk, hblk, rfl⟩
          rcases List.mem_map.mp hblk with ⟨blk', hblk', rfl⟩
          obtain ⟨_, hend, hwpos, _, _, _, _⟩ := mem_greedyBlocks_props hblk'
          dsimp only [shiftBlockSegment]; omega
        · rw [List.map_map]
          have hpair := ih _ hlt _ rfl
          have hmap_add :
              List.map (BlockSegment.endIdx ∘ shiftBlockSegment (spanSplit target gs).1.length)
                (greedyBlocks target (spanSplit target gs).2) =
                List.map (fun x ↦ (spanSplit target gs).1.length + x)
                  ((greedyBlocks target (spanSplit target gs).2).map BlockSegment.endIdx) := by
            rw [List.map_map]; rfl
          rw [hmap_add, List.pairwise_map]
          exact hpair.imp fun hxy ↦ by omega
      · rw [greedyBlocks_eq_nil_of_not hc]; exact List.Pairwise.nil

/-- Any two completed blocks in `greedyBlocks target gs` with the same `endIdx` are equal. -/
theorem eq_of_mem_greedyBlocks_of_endIdx_eq {target : ℕ} {gs : List ℕ}
    {b₁ b₂ : BlockSegment} (hb₁ : b₁ ∈ greedyBlocks target gs)
    (hb₂ : b₂ ∈ greedyBlocks target gs) (h : b₁.endIdx = b₂.endIdx) :
    b₁ = b₂ :=
  List.inj_on_of_nodup_map ((pairwise_lt_endIdx_greedyBlocks target gs).imp ne_of_lt) hb₁ hb₂ h

/-- Retention predicate on a completed block: remaining interior span at least `contReq` and gap
count at most $4 \cdot \mathrm{wordSpan}(B) / Z$. -/
def IsRetainedBlock (contReq Z : ℝ) (blk : BlockSegment) : Prop :=
  contReq ≤ (blk.remSpan : ℝ) ∧ (blk.word.length : ℝ) ≤ 4 * (wordSpan blk.word : ℝ) / Z

/-- Equivalence characterizing `IsRetainedBlock`. -/
@[simp]
theorem isRetainedBlock_iff (contReq Z : ℝ) (blk : BlockSegment) :
    IsRetainedBlock contReq Z blk ↔
      contReq ≤ (blk.remSpan : ℝ) ∧ (blk.word.length : ℝ) ≤ 4 * (wordSpan blk.word : ℝ) / Z := by
  rfl

/-- Standard interior continuation requirement $(\Lambda_{\mathrm{cont}} + s + 2) L$. -/
noncomputable def interiorContReq (d L : ℕ) : ℝ :=
  (contConst d + (triangularDim d : ℝ) + 2) * (L : ℝ)

/-- Unfolding lemma for `interiorContReq`. -/
theorem interiorContReq_def (d L : ℕ) :
    interiorContReq d L = (contConst d + (triangularDim d : ℝ) + 2) * (L : ℝ) := by rfl

/-- Nonnegativity of `interiorContReq d L`. -/
theorem interiorContReq_nonneg (d L : ℕ) : 0 ≤ interiorContReq d L := by
  rw [interiorContReq_def, contConst_def]; positivity

/-- Sublist of retained completed blocks in `greedyBlocks (3 * ellD) gs`. -/
noncomputable def retainedBlocks (ellD : ℕ) (contReq Z : ℝ) (gs : List ℕ) :
    List BlockSegment := by
  classical
  exact (greedyBlocks (3 * ellD) gs).filter (fun blk ↦ decide (IsRetainedBlock contReq Z blk))

/-- Membership characterization for `retainedBlocks`. -/
theorem mem_retainedBlocks_iff (ellD : ℕ) (contReq Z : ℝ) (gs : List ℕ) (blk : BlockSegment) :
    blk ∈ retainedBlocks ellD contReq Z gs ↔
      blk ∈ greedyBlocks (3 * ellD) gs ∧ IsRetainedBlock contReq Z blk := by
  classical simp [retainedBlocks]

/-- Every list `retainedBlocks ellD contReq Z gs` is duplicate-free. -/
theorem nodup_retainedBlocks (ellD : ℕ) (contReq Z : ℝ) (gs : List ℕ) :
    (retainedBlocks ellD contReq Z gs).Nodup := by
  classical
  have hnodup_map : ((greedyBlocks (3 * ellD) gs).map BlockSegment.endIdx).Nodup :=
    (pairwise_lt_endIdx_greedyBlocks (3 * ellD) gs).imp ne_of_lt
  exact (List.Nodup.of_map BlockSegment.endIdx hnodup_map).filter _

private theorem sum_map_filter_le {α : Type*} (f : α → ℕ) (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      split_ifs
      · rw [List.map_cons, List.sum_cons]; omega
      · omega

private theorem cast_sum_map {α : Type*} (f : α → ℕ) (l : List α) :
    ((l.map f).sum : ℝ) = (l.map (fun x ↦ (f x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem sum_mul_map_nat {α : Type*} (c : ℝ) (f : α → ℕ) (l : List α) :
    (l.map (fun x ↦ c * (f x : ℝ))).sum = c * ((l.map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; ring

private theorem sum_cont_loss_le {target M : ℕ} {contReq : ℝ} {gs : List ℕ}
    (hcont : 0 ≤ contReq) (hM : ∀ g ∈ gs, g ≤ M) :
    by
      classical
      exact ((((greedyBlocks target gs).filter
        (fun blk ↦ decide ((blk.remSpan : ℝ) < contReq))).map
          (fun blk ↦ wordSpan blk.word)).sum : ℝ) ≤ contReq + ((target + M : ℕ) : ℝ) := by
  classical
  induction hlen : gs.length using Nat.strongRecOn generalizing gs with
  | ind n ih =>
      by_cases hc : 1 ≤ target ∧ target ≤ wordSpan gs
      · rw [greedyBlocks_eq_cons hc.1 hc.2]
        set p := (spanSplit target gs).1
        set s := (spanSplit target gs).2
        have hps := spanSplit_append target gs
        have hsM : ∀ g ∈ s, g ≤ M := fun g hg ↦ hM g (hps ▸ List.mem_append_right _ hg)
        have hlt : s.length < n := hlen ▸ length_spanSplit_snd_lt hc.1 hc.2
        have hmap_sum :
            (((List.map (shiftBlockSegment p.length) (greedyBlocks target s)).filter
                (fun blk ↦ decide ((blk.remSpan : ℝ) < contReq))).map
                  (fun blk ↦ wordSpan blk.word)).sum =
              (((greedyBlocks target s).filter
                (fun blk ↦ decide ((blk.remSpan : ℝ) < contReq))).map
                  (fun blk ↦ wordSpan blk.word)).sum := by
          rw [List.filter_map, List.map_map]; rfl
        rw [List.filter_cons]
        split_ifs with hrem_b
        · have hrem : (wordSpan s : ℝ) < contReq := of_decide_eq_true hrem_b
          rw [List.map_cons, List.sum_cons, Nat.cast_add, hmap_sum]
          have hp_le : (wordSpan p : ℝ) ≤ ((target + M : ℕ) : ℝ) := by
            exact_mod_cast wordSpan_spanSplit_fst_le hM
          have hsub_le : ((((greedyBlocks target s).filter
              (fun blk ↦ decide ((blk.remSpan : ℝ) < contReq))).map
                (fun blk ↦ wordSpan blk.word)).sum : ℝ) ≤ (wordSpan s : ℝ) := by
            have h1 := sum_map_filter_le (fun blk : BlockSegment ↦ wordSpan blk.word)
              (fun blk ↦ decide ((blk.remSpan : ℝ) < contReq)) (greedyBlocks target s)
            have h2 := (sum_wordSpan_greedyBlocks_eq_and_ge hc.1 s).1
            exact Nat.cast_le.mpr (by omega)
          linarith
        · rw [hmap_sum]
          exact ih s.length hlt hsM rfl
      · rw [greedyBlocks_eq_nil_of_not hc]
        simp only [List.filter_nil, List.map_nil, List.sum_nil, Nat.cast_zero]; positivity

private theorem list_sum_nat_le_three_way {α : Type*} (f : α → ℕ)
    (P Q : α → Bool) (l : List α) :
    (l.map f).sum ≤
      ((l.filter (fun x ↦ P x && Q x)).map f).sum +
        ((l.filter (fun x ↦ !P x)).map f).sum +
        ((l.filter (fun x ↦ !Q x)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases P a <;> cases Q a <;> simp <;> omega

/-- Retained completed blocks account for at least half of `wordSpan gs` once the tail and
continuation losses are bounded by `wordSpan gs / 4` and `Z ≤ wordSpan gs / gs.length`. -/
theorem half_wordSpan_le_sum_retainedBlocks {ellD : ℕ} {contReq Z : ℝ} {gs : List ℕ}
    (hlen : 1 ≤ gs.length) (hgs : ∀ g ∈ gs, 1 ≤ g ∧ g ≤ ellD) (hZ_pos : 0 < Z)
    (hZ_le : Z ≤ (wordSpan gs : ℝ) / (gs.length : ℝ)) (hcont : 0 ≤ contReq)
    (hloss : 3 * (ellD : ℝ) + (contReq + 4 * (ellD : ℝ)) ≤ (wordSpan gs : ℝ) / 4) :
    (wordSpan gs : ℝ) / 2 ≤
      (((retainedBlocks ellD contReq Z gs).map (fun blk ↦ wordSpan blk.word)).sum : ℝ) := by
  classical
  have hellD_pos : 1 ≤ ellD := by
    cases gs with
    | nil => simp at hlen
    | cons g₀ _ => exact (hgs g₀ List.mem_cons_self).1.trans (hgs g₀ List.mem_cons_self).2
  have htarget_pos : 1 ≤ 3 * ellD := by omega
  set allBlks := greedyBlocks (3 * ellD) gs
  have hpartR : (wordSpan gs : ℝ) =
      ((allBlks.map (fun blk ↦ wordSpan blk.word)).sum : ℝ) +
        (wordSpan (incompleteTail (3 * ellD) gs) : ℝ) := by
    exact_mod_cast (sum_wordSpan_greedyBlocks_eq_and_ge htarget_pos gs).1.symm
  have htail_lt : (wordSpan (incompleteTail (3 * ellD) gs) : ℝ) ≤ 3 * (ellD : ℝ) := by
    exact_mod_cast (wordSpan_incompleteTail_lt htarget_pos gs).le
  let P : BlockSegment → Bool := fun blk ↦ decide (contReq ≤ (blk.remSpan : ℝ))
  let Q : BlockSegment → Bool :=
    fun blk ↦ decide ((blk.word.length : ℝ) ≤ 4 * (wordSpan blk.word : ℝ) / Z)
  have hsplit : ((allBlks.map (fun blk ↦ wordSpan blk.word)).sum : ℝ) ≤
      (((allBlks.filter (fun x ↦ P x && Q x)).map (fun blk ↦ wordSpan blk.word)).sum : ℝ) +
        (((allBlks.filter (fun x ↦ !P x)).map (fun blk ↦ wordSpan blk.word)).sum : ℝ) +
        (((allBlks.filter (fun x ↦ !Q x)).map (fun blk ↦ wordSpan blk.word)).sum : ℝ) := by
    exact_mod_cast list_sum_nat_le_three_way (fun blk ↦ wordSpan blk.word) P Q allBlks
  have hfilt_ret : allBlks.filter (fun x ↦ P x && Q x) = retainedBlocks ellD contReq Z gs := by
    refine List.filter_congr fun blk _ ↦ ?_
    simp only [P, Q, Bool.decide_and, isRetainedBlock_iff]
  have hfilt_notP : allBlks.filter (fun x ↦ !P x) =
      allBlks.filter (fun blk ↦ decide ((blk.remSpan : ℝ) < contReq)) := by
    refine List.filter_congr fun blk _ ↦ ?_
    by_cases h : contReq ≤ (blk.remSpan : ℝ)
    · have hlt : ¬ ((blk.remSpan : ℝ) < contReq) := not_lt.mpr h
      simp [P, h, hlt]
    · have hlt : (blk.remSpan : ℝ) < contReq := lt_of_not_ge h
      simp [P, h, hlt]
  have hlossP : (((allBlks.filter (fun x ↦ !P x)).map (fun blk ↦ wordSpan blk.word)).sum : ℝ) ≤
      contReq + 4 * (ellD : ℝ) := by
    rw [hfilt_notP]
    have h := sum_cont_loss_le (target := 3 * ellD) (M := ellD) hcont fun g hg ↦ (hgs g hg).2
    have h4 : ((3 * ellD + ellD : ℕ) : ℝ) = 4 * (ellD : ℝ) := by push_cast; ring
    rwa [h4] at h
  have hlossQ : (((allBlks.filter (fun x ↦ !Q x)).map (fun blk ↦ wordSpan blk.word)).sum : ℝ) ≤
      (wordSpan gs : ℝ) / 4 := by
    have hpt : (((allBlks.filter (fun x ↦ !Q x)).map
        (fun blk ↦ (wordSpan blk.word : ℝ))).sum) ≤
        (((allBlks.filter (fun x ↦ !Q x)).map
          (fun blk ↦ (Z / 4) * (blk.word.length : ℝ))).sum) := by
      refine List.sum_le_sum fun blk hblk ↦ ?_
      have hQfalse : ¬ ((blk.word.length : ℝ) ≤ 4 * (wordSpan blk.word : ℝ) / Z) := by
        simpa [Q] using (List.mem_filter.mp hblk).2
      push Not at hQfalse
      linarith [(div_lt_iff₀ hZ_pos).mp hQfalse]
    rw [← cast_sum_map, sum_mul_map_nat] at hpt
    set klen : ℕ := ((allBlks.filter (fun x ↦ !Q x)).map (fun blk ↦ blk.word.length)).sum
    have hlen_le : (klen : ℝ) ≤ (gs.length : ℝ) :=
      Nat.cast_le.mpr <|
        (sum_map_filter_le (fun blk : BlockSegment ↦ blk.word.length) _ allBlks).trans
          (sum_length_greedyBlocks_le (3 * ellD) gs)
    have hmul_le : (Z / 4) * (klen : ℝ) ≤ (Z / 4) * (gs.length : ℝ) :=
      mul_le_mul_of_nonneg_left hlen_le (by positivity)
    have hn_ne : (gs.length : ℝ) ≠ 0 := by exact_mod_cast (by omega : gs.length ≠ 0)
    have hZ_bound : (Z / 4) * (gs.length : ℝ) ≤ (wordSpan gs : ℝ) / 4 := by
      calc
        (Z / 4) * (gs.length : ℝ)
          ≤ (((wordSpan gs : ℝ) / (gs.length : ℝ)) / 4) * (gs.length : ℝ) := by gcongr
        _ = (wordSpan gs : ℝ) / 4 := by field_simp
    linarith
  rw [hfilt_ret] at hsplit
  linarith

/-- Span cover inequality $V_k \le 16 \sum_{B \text{ retained}} \mathrm{wordSpan}(B)$ when the
post-clearing interior segment `gs` satisfies $V_k / 8 \le \mathrm{wordSpan}(\mathrm{gs})$. -/
theorem span_le_sixteen_mul_sum_retainedBlocks {ellD : ℕ} {contReq Z Vk : ℝ} {gs : List ℕ}
    (hlen : 1 ≤ gs.length) (hgs : ∀ g ∈ gs, 1 ≤ g ∧ g ≤ ellD) (hZ_pos : 0 < Z)
    (hZ_le : Z ≤ (wordSpan gs : ℝ) / (gs.length : ℝ)) (hcont : 0 ≤ contReq)
    (hloss : 3 * (ellD : ℝ) + (contReq + 4 * (ellD : ℝ)) ≤ (wordSpan gs : ℝ) / 4)
    (hVk : Vk / 8 ≤ (wordSpan gs : ℝ)) :
    Vk ≤ 16 *
      (((retainedBlocks ellD contReq Z gs).map (fun blk ↦ wordSpan blk.word)).sum : ℝ) := by
  linarith [half_wordSpan_le_sum_retainedBlocks hlen hgs hZ_pos hZ_le hcont hloss]

/-! ### Interior block-word entropy and exact endpoint state uniqueness -/

private def posWordsOfLen : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | r + 1, M =>
      ((Finset.Icc 1 M) ×ˢ posWordsOfLen r M).map
        ⟨fun p ↦ p.1 :: p.2, fun _ _ h ↦ by injection h with h1 h2; exact Prod.ext h1 h2⟩

private theorem mem_posWordsOfLen_iff (r M : ℕ) (B : List ℕ) :
    B ∈ posWordsOfLen r M ↔ B.length = r ∧ ∀ g ∈ B, 1 ≤ g ∧ g ≤ M := by
  induction r generalizing B with
  | zero =>
      simp only [posWordsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun h ↦ h.1⟩
  | succ r ih =>
      cases B with
      | nil => simp [posWordsOfLen]
      | cons g gs =>
          simp only [posWordsOfLen, Finset.mem_map, Finset.mem_product, Finset.mem_Icc,
            List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
          constructor
          · rintro ⟨⟨a, tl⟩, ⟨ha, htl⟩, hinj⟩
            injection hinj with hga hgs; subst hga hgs
            exact ⟨(ih tl).mp htl |>.1, ha, (ih tl).mp htl |>.2⟩
          · rintro ⟨hlen, hg, hgs⟩
            exact ⟨⟨g, gs⟩, ⟨hg, (ih gs).mpr ⟨hlen, hgs⟩⟩, rfl⟩

/-- Finite set of admissible retained block words in dyadic bands $(D, Z)$: positive integer lists
`B` with $3 \ell_D \le \mathrm{wordSpan}(B) \le 4 \ell_D$ and
$|B| \le 4 \cdot \mathrm{wordSpan}(B) / Z$. -/
noncomputable def retainedBlockWordSet (b D Z : ℕ) : Finset (List ℕ) := by
  classical
  let K := 4 * blockScale b D
  exact ((Finset.range (K + 1)).biUnion (fun r ↦ posWordsOfLen r K)).filter (fun B ↦
    3 * blockScale b D ≤ wordSpan B ∧ wordSpan B ≤ K ∧
      (B.length : ℝ) ≤ 4 * (wordSpan B : ℝ) / (Z : ℝ))

private theorem length_le_wordSpan_of_pos {B : List ℕ} (hB : ∀ g ∈ B, 1 ≤ g) :
    B.length ≤ wordSpan B := by
  induction B with
  | nil => simp
  | cons g gs ih =>
      rw [List.length_cons, wordSpan_cons]
      have hg := hB g List.mem_cons_self
      have hgs := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
      omega

/-- Exact membership characterization for `retainedBlockWordSet b D Z`. -/
theorem mem_retainedBlockWordSet_iff (b D Z : ℕ) (B : List ℕ) :
    B ∈ retainedBlockWordSet b D Z ↔
      (∀ g ∈ B, 1 ≤ g) ∧
        3 * blockScale b D ≤ wordSpan B ∧
        wordSpan B ≤ 4 * blockScale b D ∧
        (B.length : ℝ) ≤ 4 * (wordSpan B : ℝ) / (Z : ℝ) := by
  classical
  simp only [retainedBlockWordSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_posWordsOfLen_iff]
  refine ⟨fun ⟨⟨_, _, _, hB⟩, h3, h4, hlen⟩ ↦ ⟨fun g hg ↦ (hB g hg).1, h3, h4, hlen⟩, ?_⟩
  rintro ⟨hpos, h3, h4, hlen⟩
  refine ⟨⟨B.length, ?_, rfl, fun g hg ↦ ⟨hpos g hg, ?_⟩⟩, h3, h4, hlen⟩
  · have := length_le_wordSpan_of_pos hpos; omega
  · have : g ≤ wordSpan B := by rw [wordSpan_def]; exact List.le_sum_of_mem hg
    omega

/-- Every block retained by `retainedBlocks (blockScale b D) contReq (Z : ℝ) gs` on a segment with
gaps in $[1, \ell_D]$ has its gap word in `retainedBlockWordSet b D Z`. -/
theorem word_mem_retainedBlockWordSet {b D Z : ℕ} {contReq : ℝ} {gs : List ℕ}
    {blk : BlockSegment} (hgs : ∀ g ∈ gs, 1 ≤ g ∧ g ≤ blockScale b D)
    (hmem : blk ∈ retainedBlocks (blockScale b D) contReq (Z : ℝ) gs) :
    blk.word ∈ retainedBlockWordSet b D Z := by
  rw [mem_retainedBlocks_iff] at hmem
  obtain ⟨hpos_le, h3, h4⟩ := greedyBlocks_span_bounds hgs hmem.1
  exact (mem_retainedBlockWordSet_iff b D Z blk.word).mpr
    ⟨fun g hg ↦ (hpos_le g hg).1, h3, h4, hmem.2.2⟩

private def partialSumFinset : List ℕ → Finset ℕ
  | [] => ∅
  | g :: gs => insert g ((partialSumFinset gs).map ⟨(g + ·), add_right_injective g⟩)

private theorem partialSumFinset_props {B : List ℕ} (hpos : ∀ g ∈ B, 1 ≤ g) :
    (∀ x ∈ partialSumFinset B, 1 ≤ x ∧ x ≤ wordSpan B) ∧
      (partialSumFinset B).card = B.length := by
  induction B with
  | nil => simp [partialSumFinset]
  | cons g gs ih =>
      have hg : 1 ≤ g := hpos g List.mem_cons_self
      obtain ⟨hmem_gs, hcard_gs⟩ := ih fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)
      have hg_notMem : g ∉ (partialSumFinset gs).map ⟨(g + ·), add_right_injective g⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro y hy _; have := (hmem_gs y hy).1; omega
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [partialSumFinset, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hx
        rw [wordSpan_cons]
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact ⟨hg, by omega⟩
        · have := hmem_gs y hy; omega
      · simp only [partialSumFinset, Finset.card_insert_of_notMem hg_notMem, Finset.card_map,
          hcard_gs, List.length_cons]

private theorem partialSumFinset_injOn :
    Set.InjOn partialSumFinset {B : List ℕ | ∀ g ∈ B, 1 ≤ g} := by
  intro B₁ hB₁ B₂ hB₂ heq
  induction B₁ generalizing B₂ with
  | nil =>
      cases B₂ with
      | nil => rfl
      | cons g₂ gs₂ =>
          simp only [partialSumFinset] at heq
          exact absurd (heq ▸ Finset.mem_insert_self g₂ _) (Finset.notMem_empty g₂)
  | cons g₁ gs₁ ih =>
      cases B₂ with
      | nil =>
          simp only [partialSumFinset] at heq
          exact absurd (heq ▸ Finset.mem_insert_self g₁ _) (Finset.notMem_empty g₁)
      | cons g₂ gs₂ =>
          have hle_all : ∀ g gs, ∀ z ∈ partialSumFinset (g :: gs), g ≤ z := by
            intro g gs z hz
            simp only [partialSumFinset, Finset.mem_insert, Finset.mem_map,
              Function.Embedding.coeFn_mk] at hz
            rcases hz with rfl | ⟨_, _, rfl⟩ <;> omega
          have hg_eq : g₁ = g₂ := le_antisymm
            (hle_all g₁ gs₁ g₂ (heq.symm ▸ Finset.mem_insert_self g₂ _))
            (hle_all g₂ gs₂ g₁ (heq ▸ Finset.mem_insert_self g₁ _))
          subst hg_eq
          have hnot : ∀ gs, (∀ x ∈ g₁ :: gs, 1 ≤ x) →
              g₁ ∉ (partialSumFinset gs).map ⟨(g₁ + ·), add_right_injective g₁⟩ := by
            intro gs hpos
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
            intro y hy _
            have := ((partialSumFinset_props fun x hx ↦
              hpos x (List.mem_cons_of_mem _ hx)).1 y hy).1
            omega
          have herase := congr_arg (fun S ↦ S.erase g₁) heq
          simp only [partialSumFinset, Finset.erase_insert (hnot gs₁ hB₁),
            Finset.erase_insert (hnot gs₂ hB₂)] at herase
          rw [ih (fun x hx ↦ hB₁ x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hB₂ x (List.mem_cons_of_mem _ hx)) (Finset.map_injective _ herase)]

private theorem sum_choose_le_exp_mul_div_pow {K R : ℕ} (hR_pos : 1 ≤ R) (hRK : R ≤ K) :
    (∑ r ∈ Finset.range (R + 1), (K.choose r : ℝ)) ≤
      (Real.exp 1 * (K : ℝ) / (R : ℝ)) ^ R := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (le_trans hR_pos hRK)
  have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  set t : ℝ := (R : ℝ) / (K : ℝ)
  have ht_pos : 0 < t := div_pos hR_posR hK_pos
  have ht_le_one : t ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hRK)
  have hmul : t ^ R * (∑ r ∈ Finset.range (R + 1), (K.choose r : ℝ)) ≤ Real.exp (R : ℝ) := by
    calc
      t ^ R * (∑ r ∈ Finset.range (R + 1), (K.choose r : ℝ))
        = ∑ r ∈ Finset.range (R + 1), (K.choose r : ℝ) * t ^ R := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ r ∈ Finset.range (R + 1), t ^ r * 1 ^ (K - r) * (K.choose r : ℝ) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_le : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hpow := pow_le_pow_of_le_one ht_pos.le ht_le_one hr_le
            simpa [mul_comm] using mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (K.choose r))
      _ ≤ ∑ r ∈ Finset.range (K + 1), t ^ r * 1 ^ (K - r) * (K.choose r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ by positivity
      _ = (t + 1) ^ K := (add_pow t 1 K).symm
      _ ≤ (Real.exp t) ^ K := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) K
      _ = Real.exp (R : ℝ) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [t]; field_simp
  have hexpR : Real.exp (R : ℝ) = (Real.exp 1) ^ R := by simp
  calc
    (∑ r ∈ Finset.range (R + 1), (K.choose r : ℝ))
      ≤ Real.exp (R : ℝ) / t ^ R := (le_div_iff₀' (pow_pos ht_pos R)).mpr hmul
    _ = (Real.exp 1 / t) ^ R := by rw [hexpR, ← div_pow]
    _ = (Real.exp 1 * (K : ℝ) / (R : ℝ)) ^ R := by congr 1; dsimp only [t]; field_simp

private theorem log_two_mul_div_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log (2 * y) / y ≤ Real.log (2 * x) / x := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  set a := 2 * x; set c := 2 * y
  have ha_pos : 0 < a := by linarith
  have hlog_a : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha_pos]; linarith [Real.exp_one_lt_three]
  set t := c / a
  have ht_ge1 : 1 ≤ t := (one_le_div ha_pos).mpr (by linarith)
  have ht_pos : 0 < t := by linarith
  have hc_eq : c = a * t := by dsimp only [t]; field_simp
  have hlog_t : Real.log t ≤ (t - 1) * Real.log a :=
    (Real.log_le_sub_one_of_pos ht_pos).trans (by nlinarith)
  have hmul : a * Real.log c ≤ c * Real.log a := by
    rw [hc_eq, Real.log_mul ha_pos.ne' ht_pos.ne']; nlinarith
  rw [div_le_div_iff₀ hy_pos hx_pos]; dsimp only [a, c] at hmul; linarith

/-- Explicit block-entropy exponent
$\tau(Z_0) = \frac{68}{\log b} \frac{\log(2 Z_0)}{Z_0}$ governing the cardinality of
`retainedBlockWordSet b D Z`. -/
noncomputable def blockEntropyExp (b Z₀ : ℕ) : ℝ :=
  (68 / Real.log (b : ℝ)) * (Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ))

/-- Unfolding lemma for `blockEntropyExp`. -/
theorem blockEntropyExp_def (b Z₀ : ℕ) :
    blockEntropyExp b Z₀ = (68 / Real.log (b : ℝ)) * (Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ)) := by
  rfl

/-- Strict positivity of `blockEntropyExp b Z₀` for $b \ge 2$ and $Z_0 \ge 1$. -/
theorem blockEntropyExp_pos {b Z₀ : ℕ} (hb : 2 ≤ b) (hZ₀ : 1 ≤ Z₀) :
    0 < blockEntropyExp b Z₀ := by
  rw [blockEntropyExp_def]
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have h2Z₀ : (1 : ℝ) < 2 * (Z₀ : ℝ) := by
    have : (1 : ℝ) ≤ (Z₀ : ℝ) := by exact_mod_cast hZ₀
    linarith
  have hlog2Z : 0 < Real.log (2 * (Z₀ : ℝ)) := Real.log_pos h2Z₀
  have hZ₀_pos : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast hZ₀
  positivity

/-- As $Z_0 \to \infty$, `blockEntropyExp b Z₀` tends to $0$. -/
theorem blockEntropyExp_tendsto_zero (b : ℕ) :
    Filter.Tendsto (blockEntropyExp b) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 / 2 : ℝ) 0 1 (by norm_num)
  have h2 : Filter.Tendsto (fun Z₀ : ℕ ↦ 2 * (Z₀ : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun Z₀ : ℕ ↦ Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ))
      Filter.atTop (nhds 0) :=
    (h1.comp h2).congr fun Z₀ ↦ by
      simp only [Function.comp_apply, pow_one, add_zero]; congr 1; ring
  have hfun : blockEntropyExp b =
      fun Z₀ : ℕ ↦ (68 / Real.log (b : ℝ)) * (Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ)) :=
    funext (blockEntropyExp_def b)
  rw [hfun]
  simpa only [mul_zero] using h3.const_mul (68 / Real.log (b : ℝ))

/-- Explicit uniform upper bound
`#retainedBlockWordSet b D Z * blockScale b D ≤ D ^ blockEntropyExp b Z₀` for $Z \ge Z_0 \ge 16$
and $b^Z \le 4 D$. -/
theorem card_retainedBlockWordSet_mul_blockScale_le_explicit {b Z₀ Z D : ℕ} (hb : 2 ≤ b)
    (hZ₀ : 16 ≤ Z₀) (hZZ₀ : Z₀ ≤ Z) (hD : 1 ≤ D) (hbZ : (b : ℝ) ^ Z ≤ 4 * (D : ℝ)) :
    ((retainedBlockWordSet b D Z).card : ℝ) * (blockScale b D : ℝ) ≤
      (D : ℝ) ^ blockEntropyExp b Z₀ := by
  set ℓ := blockScale b D; set K := 4 * ℓ
  have hZ16 : 16 ≤ Z := le_trans hZ₀ hZZ₀
  have hZ16R : (16 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ16
  have hZR_pos : (0 : ℝ) < (Z : ℝ) := by linarith
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  obtain ⟨hℓ_pos, h4D_pow⟩ := blockScale_pos_and_four_mul_le_pow hb hD
  have hZ_le_ℓ : Z ≤ ℓ := by
    have hpowR : (b : ℝ) ^ Z ≤ (b : ℝ) ^ ℓ := hbZ.trans (by exact_mod_cast h4D_pow)
    by_contra hgt; linarith [pow_lt_pow_right₀ hb1 (by omega : ℓ < Z)]
  have hD_ge4 : (4 : ℝ) ≤ (D : ℝ) := by
    have h2_16 : (65536 : ℝ) ≤ 4 * (D : ℝ) :=
      (by norm_num : (65536 : ℝ) ≤ (2 : ℝ) ^ 16).trans <|
        (pow_le_pow_right₀ (by norm_num) hZ16).trans <|
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) Z).trans hbZ
    linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hZ_le_logb : (Z : ℝ) ≤ Real.logb (b : ℝ) (4 * (D : ℝ)) := by
    refine (Real.le_logb_iff_rpow_le hb1 (by positivity)).mpr ?_; rwa [Real.rpow_natCast]
  have hℓ_le_logD : (ℓ : ℝ) ≤ (4 / Real.log (b : ℝ)) * Real.log (D : ℝ) := by
    have hceil : (ℓ : ℝ) ≤ Real.logb (b : ℝ) (4 * (D : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by linarith)).le
    have hsq : Real.logb (b : ℝ) (4 * (D : ℝ)) ≤ 2 * Real.logb (b : ℝ) (D : ℝ) := by
      calc
        Real.logb (b : ℝ) (4 * (D : ℝ))
          ≤ Real.logb (b : ℝ) ((D : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le hb1 (by positivity) (by nlinarith)
        _ = 2 * Real.logb (b : ℝ) (D : ℝ) := by rw [Real.logb_pow]; norm_num
    calc
      (ℓ : ℝ) ≤ 2 * Real.logb (b : ℝ) (4 * (D : ℝ)) := by linarith
      _ ≤ 4 * Real.logb (b : ℝ) (D : ℝ) := by linarith
      _ = (4 / Real.log (b : ℝ)) * Real.log (D : ℝ) := by rw [Real.logb]; ring
  set u : ℝ := 16 * (ℓ : ℝ) / (Z : ℝ)
  set R : ℕ := Nat.floor u
  have hu_ge16 : 16 ≤ u := by
    have hℓZ : (1 : ℝ) ≤ (ℓ : ℝ) / (Z : ℝ) :=
      (one_le_div hZR_pos).mpr (by exact_mod_cast hZ_le_ℓ)
    have hu_eq : u = 16 * ((ℓ : ℝ) / (Z : ℝ)) := mul_div_assoc _ _ _
    linarith
  have hu_le_ℓ : u ≤ (ℓ : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 16 * (ℓ : ℝ)) (by norm_num) hZ16R).trans
      (by ring_nf; rfl)
  have hR_pos : 1 ≤ R := Nat.le_floor (by norm_num; linarith)
  have hRK : R ≤ K :=
    Nat.floor_le_of_le (hu_le_ℓ.trans (by exact_mod_cast (by omega : ℓ ≤ 4 * ℓ)))
  have hR_ge_half : u / 2 ≤ (R : ℝ) := by linarith [Nat.sub_one_lt_floor u]
  have hR_le_u : (R : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hcard_le : (retainedBlockWordSet b D Z).card ≤
      ((Finset.range (R + 1)).biUnion (fun r ↦ (Finset.Icc 1 K).powersetCard r)).card := by
    refine Finset.card_le_card_of_injOn partialSumFinset (fun B hB ↦ ?_) ?_
    · rw [Finset.mem_coe, mem_retainedBlockWordSet_iff] at hB
      obtain ⟨hsub, hcard_eq⟩ := partialSumFinset_props hB.1
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨B.length, Finset.mem_range.mpr ?_,
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hcard_eq⟩⟩
      · have hBl_u : (B.length : ℝ) ≤ u := by
          have h4ℓ : (wordSpan B : ℝ) ≤ (K : ℝ) := by exact_mod_cast hB.2.2.1
          have h1 : 4 * (wordSpan B : ℝ) / (Z : ℝ) ≤ 4 * (K : ℝ) / (Z : ℝ) := by gcongr
          have h2 : 4 * (K : ℝ) / (Z : ℝ) = u := by simp only [K, u]; push_cast; ring
          linarith [hB.2.2.2]
        have : B.length ≤ R := Nat.le_floor hBl_u
        omega
      · exact Finset.mem_Icc.mpr ⟨(hsub x hx).1, (hsub x hx).2.trans hB.2.2.1⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [Finset.mem_coe, mem_retainedBlockWordSet_iff] at hB₁ hB₂
      exact partialSumFinset_injOn hB₁.1 hB₂.1 heq
  have hbiUnion_card :
      (((Finset.range (R + 1)).biUnion (fun r ↦ (Finset.Icc 1 K).powersetCard r)).card : ℝ) ≤
        ∑ r ∈ Finset.range (R + 1), (K.choose r : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le.trans_eq <| Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.card_powersetCard, Nat.card_Icc]; simp
  have hbase_le : Real.exp 1 * (K : ℝ) / (R : ℝ) ≤ 2 * (Z : ℝ) := by
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
    have hdiv : Real.exp 1 * (K : ℝ) / (R : ℝ) ≤ Real.exp 1 * (K : ℝ) / (u / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hR_ge_half
    have hsimp : Real.exp 1 * (K : ℝ) / (u / 2) = (Real.exp 1 / 2) * (Z : ℝ) := by
      simp only [K, u]; push_cast; field_simp; ring
    nlinarith [Real.exp_one_lt_three]
  have hlog2Z_nn : 0 ≤ Real.log (2 * (Z : ℝ)) := Real.log_nonneg (by linarith)
  have hcard_exp : ((retainedBlockWordSet b D Z).card : ℝ) ≤
      Real.exp (16 * (ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ))) := by
    calc
      ((retainedBlockWordSet b D Z).card : ℝ)
        ≤ (Real.exp 1 * (K : ℝ) / (R : ℝ)) ^ R :=
          ((Nat.cast_le.mpr hcard_le).trans hbiUnion_card).trans
            (sum_choose_le_exp_mul_div_pow hR_pos hRK)
      _ ≤ (2 * (Z : ℝ)) ^ R := pow_le_pow_left₀ (by positivity) hbase_le R
      _ = Real.exp ((R : ℝ) * Real.log (2 * (Z : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; ring_nf
      _ ≤ Real.exp (u * Real.log (2 * (Z : ℝ))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR_le_u hlog2Z_nn)
      _ = Real.exp (16 * (ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ))) := by
          congr 1; dsimp only [u]; ring
  have hℓ_exp : (ℓ : ℝ) ≤ Real.exp ((ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ))) := by
    have hanti := log_two_mul_div_antitone (x := (Z : ℝ)) (y := (ℓ : ℝ))
      (by linarith) (by exact_mod_cast hZ_le_ℓ)
    have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
    have hlog2ℓ : Real.log (2 * (ℓ : ℝ)) ≤ (ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hanti hℓR_pos.le
      have hlhs : (ℓ : ℝ) * (Real.log (2 * (ℓ : ℝ)) / (ℓ : ℝ)) = Real.log (2 * (ℓ : ℝ)) := by
        field_simp
      rwa [hlhs] at hmul
    calc
      (ℓ : ℝ) ≤ 2 * (ℓ : ℝ) := by linarith
      _ = Real.exp (Real.log (2 * (ℓ : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ))) := Real.exp_le_exp.mpr hlog2ℓ
  have hanti_Z₀ : Real.log (2 * (Z : ℝ)) / (Z : ℝ) ≤ Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ) :=
    log_two_mul_div_antitone (by exact_mod_cast (by omega : 2 ≤ Z₀)) (by exact_mod_cast hZZ₀)
  have hZ₀_ratio_nn : 0 ≤ Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * Z₀))) (Nat.cast_nonneg _)
  have hexp_bound : 17 * (ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ)) ≤
      blockEntropyExp b Z₀ * Real.log (D : ℝ) := by
    calc
      17 * (ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ))
        ≤ 17 * (ℓ : ℝ) * (Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hanti_Z₀ (by positivity)
      _ ≤ 17 * ((4 / Real.log (b : ℝ)) * Real.log (D : ℝ)) *
            (Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ)) := by gcongr
      _ = blockEntropyExp b Z₀ * Real.log (D : ℝ) := by rw [blockEntropyExp_def]; ring
  calc
    ((retainedBlockWordSet b D Z).card : ℝ) * (ℓ : ℝ)
      ≤ Real.exp (16 * (ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ))) *
          Real.exp ((ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ))) :=
        mul_le_mul hcard_exp hℓ_exp (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (17 * (ℓ : ℝ) * (Real.log (2 * (Z : ℝ)) / (Z : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (blockEntropyExp b Z₀ * Real.log (D : ℝ)) := Real.exp_le_exp.mpr hexp_bound
    _ = (D : ℝ) ^ blockEntropyExp b Z₀ := by rw [Real.rpow_def_of_pos hD_pos, mul_comm]

/-- Uniform block-word entropy bound: there exist $Z_{\min,0}$ and $C_{\mathrm{blk}} > 0$
depending only on $b$ such that
`#retainedBlockWordSet b D Z * blockScale b D ≤ C_blk * D ^ blockEntropyExp b Z₀`
whenever $Z \ge Z_0 \ge Z_{\min,0}$, $D \ge 1$, and $b^Z \le 4 D$. -/
theorem card_retainedBlockWordSet_mul_blockScale_le {b : ℕ} (hb : 2 ≤ b) :
    ∃ Z_min_0 : ℕ, ∃ C_blk : ℝ, 0 < C_blk ∧
      ∀ ⦃Z₀ Z D : ℕ⦄, Z_min_0 ≤ Z₀ → Z₀ ≤ Z → 1 ≤ D →
        (b : ℝ) ^ Z ≤ 4 * (D : ℝ) →
        ((retainedBlockWordSet b D Z).card : ℝ) * (blockScale b D : ℝ) ≤
          C_blk * (D : ℝ) ^ blockEntropyExp b Z₀ := by
  refine ⟨16, 1, one_pos, fun Z₀ Z D hZ₀ hZZ₀ hD hbZ ↦ ?_⟩
  rw [one_mul]
  exact card_retainedBlockWordSet_mul_blockScale_le_explicit hb hZ₀ hZZ₀ hD hbZ

/-- A block word `B` with `wordSpan B ≥ 3 * blockScale b D` and denominator band $[D, 2D)$
uniquely determine both the starting state and the ending state whenever the ending state is
interior. -/
theorem retainedBlockWord_determines_endpoints {b D : ℕ} {B : List ℕ} {μ₁ μ₂ : ℚ}
    (hb : 2 ≤ b) (hD : 1 ≤ D) (hB : 3 * blockScale b D ≤ wordSpan B)
    (hμ₁ : D ≤ μ₁.den ∧ μ₁.den < 2 * D) (hμ₂ : D ≤ μ₂.den ∧ μ₂.den < 2 * D)
    (hint₁ : IsInteriorState b (stateWalk b μ₁ B))
    (hint₂ : IsInteriorState b (stateWalk b μ₂ B)) :
    μ₁ = μ₂ ∧ stateWalk b μ₁ B = stateWalk b μ₂ B := by
  suffices h : μ₁ = μ₂ from ⟨h, congr_arg (fun μ ↦ stateWalk b μ B) h⟩
  by_contra hne
  set h := wordSpan B
  have h4D : 4 * D ≤ b ^ blockScale b D := (blockScale_pos_and_four_mul_le_pow hb hD).2
  have hpow_gt : μ₁.den * μ₂.den < b ^ h := by
    have hden_prod : μ₁.den * μ₂.den < 4 * D ^ 2 := by nlinarith [hμ₁.2, hμ₂.2]
    have hcube : 4 * D ^ 2 < (4 * D) ^ 3 := by nlinarith
    have hpow3 : (4 * D) ^ 3 ≤ b ^ (3 * blockScale b D) := by
      simpa only [← pow_mul, mul_comm 3] using Nat.pow_le_pow_left h4D 3
    have hpow_h : b ^ (3 * blockScale b D) ≤ b ^ h := Nat.pow_le_pow_right (by omega) hB
    omega
  rw [isInteriorState_iff] at hint₁ hint₂
  have hwalk_diff :
      ((b - 1 : ℕ) : ℚ) * stateWalk b μ₁ B - ((b - 1 : ℕ) : ℚ) * stateWalk b μ₂ B =
        ((b - 1 : ℕ) : ℚ) * (b : ℚ) ^ h * (μ₁ - μ₂) := by
    rw [stateWalk_eq_pow_mul_sub_int, stateWalk_eq_pow_mul_sub_int]; ring
  have habs_lt : |((b - 1 : ℕ) : ℚ) * (b : ℚ) ^ h * (μ₁ - μ₂)| < 1 := by
    rw [← hwalk_diff, abs_lt]; constructor <;> linarith
  have hb1_ge : (1 : ℚ) ≤ ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ b - 1)
  have habs_lt' : |(b : ℚ) ^ h * (μ₁ - μ₂)| < 1 := by
    have h1 := le_mul_of_one_le_left (abs_nonneg ((b : ℚ) ^ h * (μ₁ - μ₂))) hb1_ge
    have h2 : ((b - 1 : ℕ) : ℚ) * |(b : ℚ) ^ h * (μ₁ - μ₂)| =
        |((b - 1 : ℕ) : ℚ) * (b : ℚ) ^ h * (μ₁ - μ₂)| := by
      rw [mul_assoc ((b - 1 : ℕ) : ℚ) ((b : ℚ) ^ h), abs_mul ((b - 1 : ℕ) : ℚ),
        abs_of_nonneg (by positivity : (0 : ℚ) ≤ ((b - 1 : ℕ) : ℚ))]
    linarith
  set Δ : ℤ := μ₁.num * (μ₂.den : ℤ) - μ₂.num * (μ₁.den : ℤ)
  have hden1_pos : (0 : ℚ) < (μ₁.den : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero μ₁.den_nz)
  have hden2_pos : (0 : ℚ) < (μ₂.den : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero μ₂.den_nz)
  have hdiff_eq : μ₁ - μ₂ = (Δ : ℚ) / ((μ₁.den : ℚ) * (μ₂.den : ℚ)) := by
    conv_lhs => rw [← Rat.num_div_den μ₁, ← Rat.num_div_den μ₂]
    simp only [Δ]; push_cast; field_simp
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hne <| sub_eq_zero.mp (by rw [hdiff_eq, h0]; simp)
  have hΔ_abs : (1 : ℚ) ≤ |(Δ : ℚ)| := by exact_mod_cast Int.one_le_abs hΔ_ne
  have hbh_pos : (0 : ℚ) < (b : ℚ) ^ h := by positivity
  have hge_one : 1 ≤ |(b : ℚ) ^ h * (μ₁ - μ₂)| := by
    rw [hdiff_eq, mul_div_assoc', abs_div, abs_mul, abs_of_pos hbh_pos,
      abs_of_pos (mul_pos hden1_pos hden2_pos), one_le_div (mul_pos hden1_pos hden2_pos)]
    have hgtQ : (μ₁.den : ℚ) * (μ₂.den : ℚ) < (b : ℚ) ^ h := by exact_mod_cast hpow_gt
    nlinarith
  linarith

end Papers.arxiv_2606_24972
