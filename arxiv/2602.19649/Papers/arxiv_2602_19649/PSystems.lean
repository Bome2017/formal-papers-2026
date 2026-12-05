module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_19649.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 (Part 1): $P_2$-Systems, $P_3$-Systems, and Extremal Extent Lower Bounds

This module formalizes the combinatorial $P_2$-system and $P_3$-system framework of Section 4.1
(`main.tex:982-1379`) of Bathie, Huber, Lagarde, and Zemmari (`arXiv:2602.19649`):

- `extent`: Definition of $\|E\| = \sum_{(a, b) \in E} (b - a)$ (`main.tex:1007-1010`).
- `IsP2System`: Definition 8 (`\label{def:p2}`, `main.tex:987-992`).
- `IsP3System`: Definition 9 (`\label{def:p3}`, `main.tex:994-1001`).
- `claim_opt_p2_strong`, `claim_opt_p2`: Claim 12 (`\label{cl:opt_p2}`, `main.tex:1219-1224`).
- `prop_p2_strong`, `prop_p2`: Proposition 10 (`\label{prop:p2}`, `main.tex:1013-1017`).
- `prop_p3_nat`, `prop_p3`: Proposition 11 (`\label{prop:p3}`, `main.tex:1019-1022`).
-/

public section

namespace Papers.arxiv_2602_19649

/-! ## Definitions of `extent`, `IsP2System`, and `IsP3System` (`main.tex:987-1010`) -/

/-- **Extent** $\|E\| = \sum_{(a, b) \in E} (b - a)$ of a finite bracket set
$E \subseteq \mathbb{N}^2$ (`main.tex:1007-1010`). -/
@[expose] def extent (E : Finset (ℕ × ℕ)) : ℕ :=
  ∑ e ∈ E, (e.2 - e.1)

/-- Sum characterization of `extent`. -/
theorem extent_eq_sum (E : Finset (ℕ × ℕ)) : extent E = ∑ e ∈ E, (e.2 - e.1) := rfl

/-- Additivity of `extent` over disjoint bracket sets. -/
theorem extent_union_of_disjoint {E₁ E₂ : Finset (ℕ × ℕ)} (h : Disjoint E₁ E₂) :
    extent (E₁ ∪ E₂) = extent E₁ + extent E₂ :=
  Finset.sum_union h

/-- Monotonicity of `extent` under subset inclusion. -/
theorem extent_mono {E₁ E₂ : Finset (ℕ × ℕ)} (h : E₁ ⊆ E₂) :
    extent E₁ ≤ extent E₂ :=
  Finset.sum_le_sum_of_subset h

/-- **Definition 8 ($P_2$-system)** (`\label{def:p2}`, `main.tex:987-992`): $(E, \sigma)$ is a
$P_2$-system if every bracket $(a, b) \in E$ contains at least one marker $i \in \sigma$ with
$a \le i < b$. -/
@[expose] def IsP2System (E : Finset (ℕ × ℕ)) (σ : Finset ℕ) : Prop :=
  ∀ e ∈ E, ∃ i ∈ σ, e.1 ≤ i ∧ i < e.2

/-- **Definition 9 ($P_3$-system)** (`\label{def:p3}`, `main.tex:994-1001`): $(E, \sigma)$ is a
$P_3$-system if (i) every bracket $(a, b) \in E$ contains at least two markers $i < j$ in $\sigma$
with $a \le i < j < b$, and (ii) distinct brackets in $E$ have distinct left endpoints and distinct
right endpoints. -/
@[expose] def IsP3System (E : Finset (ℕ × ℕ)) (σ : Finset ℕ) : Prop :=
  (∀ e ∈ E, ∃ i ∈ σ, ∃ j ∈ σ, e.1 ≤ i ∧ i < j ∧ j < e.2) ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-! ## Arithmetic and finite-sum lemmas -/

/-- Algebraic rewrite $x^{3/2} = x \sqrt{x}$ for $x \ge 0$. -/
theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

/-- Twice the sum of `S.card` distinct positive natural numbers is at least
`S.card * (S.card + 1)`. -/
theorem sum_pos_finset_ge {S : Finset ℕ} (hpos : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  induction hn : S.card generalizing S with
  | zero => simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := S.max'_mem hne
    have hm_pos : 1 ≤ m := hpos m hm_mem
    let S' := S.erase m
    have hcard' : S'.card = k := by
      dsimp only [S']
      rw [Finset.card_erase_of_mem hm_mem, hn]
      rfl
    have hpos' : ∀ x ∈ S', 1 ≤ x := fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx)
    have h0_notMem : 0 ∉ S' := fun h0 ↦ by
      have := hpos' 0 h0
      omega
    have hsub : insert 0 S' ⊆ Finset.range m := by
      intro x hx
      rw [Finset.mem_range]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · omega
      · have hx_mem : x ∈ S := Finset.mem_of_mem_erase hx'
        have hx_ne : x ≠ m := Finset.ne_of_mem_erase hx'
        exact lt_of_le_of_ne (S.le_max' x hx_mem) hx_ne
    have hk_lt_m : k + 1 ≤ m := by
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem h0_notMem, hcard', Finset.card_range] at h1
    have hsum : ∑ x ∈ S, x = m + ∑ x ∈ S', x := (Finset.add_sum_erase S id hm_mem).symm
    have hih := ih hpos' hcard'
    rw [hsum]
    nlinarith

/-- Twice the sum of `S.card` distinct natural numbers is at least `S.card * (S.card - 1)`. -/
theorem sum_nonneg_finset_ge (S : Finset ℕ) :
    S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hcard_pos : 0 < S.card := Finset.card_pos.mpr hne
    let S' := S.image (· + 1)
    have hinj : Function.Injective (· + 1 : ℕ → ℕ) := fun a b (h : a + 1 = b + 1) ↦ by omega
    have hcard : S'.card = S.card := Finset.card_image_of_injective S hinj
    have hpos : ∀ y ∈ S', 1 ≤ y := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      omega
    have hsum : ∑ y ∈ S', y = (∑ x ∈ S, x) + S.card := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.sum_add_distrib, Finset.sum_const,
        smul_eq_mul, mul_one]
    have hge := sum_pos_finset_ge hpos
    rw [hcard, hsum] at hge
    obtain ⟨c, hc⟩ : ∃ c, S.card = c + 1 := ⟨S.card - 1, by omega⟩
    rw [hc] at hge ⊢
    simp only [Nat.add_sub_cancel]
    nlinarith

private theorem two_mul_sum_range_sub (K : ℕ) :
    2 * (∑ j ∈ Finset.range K, (K - j)) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hpoint : ∀ j ∈ Finset.range K, K + 1 - j = (K - j) + 1 := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      omega
    have hkk : K + 1 - K = 1 := by omega
    rw [Finset.sum_range_succ, hkk, Finset.sum_congr rfl hpoint,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    nlinarith

private theorem nat_mul_sqrt_step {m M : ℕ} (hM : 2 * (m + 1) ≤ (M + 1) * (M + 2)) :
    ((m + 1 : ℕ) : ℝ) * Real.sqrt (m + 1 : ℕ) ≤
      (m : ℝ) * Real.sqrt m + (2 * (M : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_one, Real.sqrt_one, mul_one, Nat.cast_zero, zero_mul, zero_add]
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  · set n : ℕ := m + 1
    have hn_ge2 : 2 ≤ n := by omega
    have hM_ge1 : 1 ≤ M := by nlinarith
    set x : ℝ := Real.sqrt n
    set y : ℝ := Real.sqrt m
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
    have hx_sq : x ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hy_sq : y ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have hnm : (m : ℝ) = (n : ℝ) - 1 := by
      dsimp only [n]
      push_cast
      ring
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    have hstep1 : (n : ℝ) * x - (m : ℝ) * y ≤ (3 / 2 : ℝ) * x := by
      have ha_nn : 0 ≤ y ^ 3 := by positivity
      have hb_nn : 0 ≤ x * ((n : ℝ) - 3 / 2) := mul_nonneg hx_nn (by linarith)
      have hsq_diff : (y ^ 3) ^ 2 - (x * ((n : ℝ) - 3 / 2)) ^ 2 = (3 / 4 : ℝ) * (n : ℝ) - 1 := by
        calc (y ^ 3) ^ 2 - (x * ((n : ℝ) - 3 / 2)) ^ 2
            = (y ^ 2) ^ 3 - x ^ 2 * ((n : ℝ) - 3 / 2) ^ 2 := by ring
          _ = ((n : ℝ) - 1) ^ 3 - (n : ℝ) * ((n : ℝ) - 3 / 2) ^ 2 := by rw [hy_sq, hnm, hx_sq]
          _ = (3 / 4 : ℝ) * (n : ℝ) - 1 := by ring
      have hdiff_pos : 0 < (y ^ 3) ^ 2 - (x * ((n : ℝ) - 3 / 2)) ^ 2 := by linarith
      have hab : x * ((n : ℝ) - 3 / 2) ≤ y ^ 3 := by nlinarith
      have hnx : x * ((n : ℝ) - 3 / 2) = (n : ℝ) * x - (3 / 2 : ℝ) * x := by ring
      have hy3 : y ^ 3 = (m : ℝ) * y := by
        calc y ^ 3 = y ^ 2 * y := by ring
          _ = (m : ℝ) * y := by rw [hy_sq]
      linarith
    have hstep2 : (3 / 2 : ℝ) * x ≤ 2 * (M : ℝ) + 1 := by
      have h2n : 2 * (n : ℝ) ≤ ((M : ℝ) + 1) * ((M : ℝ) + 2) := by exact_mod_cast hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      have hsq_le : ((3 / 2 : ℝ) * x) ^ 2 ≤ (2 * (M : ℝ) + 1) ^ 2 := by
        have h1 : ((3 / 2 : ℝ) * x) ^ 2 = (9 / 4 : ℝ) * (n : ℝ) := by
          calc ((3 / 2 : ℝ) * x) ^ 2 = (9 / 4 : ℝ) * x ^ 2 := by ring
            _ = (9 / 4 : ℝ) * (n : ℝ) := by rw [hx_sq]
        rw [h1]
        nlinarith
      have hpos_rhs : 0 ≤ 2 * (M : ℝ) + 1 := by positivity
      nlinarith
    linarith

/-! ## Claim 12 (`\label{cl:opt_p2}`, `main.tex:1219-1224`) -/

/-- Strengthened pebble-counting form of Claim 12: for any finite index set
`J` and weights `g : ℕ → ℕ` with `n = ∑ j ∈ J, g j`,
`n * √n ≤ ∑ j ∈ J, g j * (g j + 2 * j)` (constant `1/2`, $4\times$ stronger than `1/8`). -/
theorem claim_opt_p2_strong (J : Finset ℕ) (g : ℕ → ℕ) :
    ((∑ j ∈ J, g j : ℕ) : ℝ) * Real.sqrt (∑ j ∈ J, g j : ℕ) ≤
      ∑ j ∈ J, (g j : ℝ) * ((g j : ℝ) + 2 * (j : ℝ)) := by
  induction hn : (∑ j ∈ J, g j) generalizing g with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun j _ ↦ by positivity
  | succ m ih =>
    let J_pos := J.filter fun j ↦ 0 < g j
    have hJ_pos_ne : J_pos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j ∈ J, g j = 0 := by
        intro j hj
        by_contra hne0
        have hmem : j ∈ J_pos := Finset.mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero hne0⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty j hmem
      have h0 : ∑ j ∈ J, g j = 0 := Finset.sum_eq_zero hall0
      omega
    let score : ℕ → ℕ := fun j ↦ g j - 1 + j
    let M := (J_pos.image score).max' (hJ_pos_ne.image score)
    obtain ⟨jStar, hjStar_pos, hjStar_M⟩ :=
      Finset.mem_image.mp ((J_pos.image score).max'_mem (hJ_pos_ne.image score))
    have hjStar_J : jStar ∈ J := (Finset.mem_filter.mp hjStar_pos).1
    have hjStar_gt0 : 0 < g jStar := (Finset.mem_filter.mp hjStar_pos).2
    let g' : ℕ → ℕ := fun j ↦ if j = jStar then g j - 1 else g j
    have hsum_g' : ∑ j ∈ J, g' j = m := by
      have h1 : (∑ j ∈ J, g' j) + 1 = ∑ j ∈ J, g j := by
        rw [← Finset.add_sum_erase J g' hjStar_J, ← Finset.add_sum_erase J g hjStar_J]
        have heq_rest : ∑ j ∈ J.erase jStar, g' j = ∑ j ∈ J.erase jStar, g j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ jStar := Finset.ne_of_mem_erase hj
          simp [g', hne]
        simp only [g', ↓reduceIte, heq_rest]
        omega
      omega
    have hih := ih g' hsum_g'
    have hdiff_sum :
        (∑ j ∈ J, (g j : ℝ) * ((g j : ℝ) + 2 * (j : ℝ))) =
          (∑ j ∈ J, (g' j : ℝ) * ((g' j : ℝ) + 2 * (j : ℝ))) + (2 * (M : ℝ) + 1) := by
      rw [← Finset.add_sum_erase J (fun j ↦ (g j : ℝ) * ((g j : ℝ) + 2 * (j : ℝ))) hjStar_J,
        ← Finset.add_sum_erase J (fun j ↦ (g' j : ℝ) * ((g' j : ℝ) + 2 * (j : ℝ))) hjStar_J]
      have heq_rest :
          (∑ j ∈ J.erase jStar, (g j : ℝ) * ((g j : ℝ) + 2 * (j : ℝ))) =
            ∑ j ∈ J.erase jStar, (g' j : ℝ) * ((g' j : ℝ) + 2 * (j : ℝ)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ jStar := Finset.ne_of_mem_erase hj
        simp [g', hne]
      rw [heq_rest]
      have hg_star : (g jStar : ℝ) = (g' jStar : ℝ) + 1 := by
        simp only [g', ↓reduceIte]
        have : g jStar = (g jStar - 1) + 1 := by omega
        exact_mod_cast this
      have hM_star : (M : ℝ) = (g' jStar : ℝ) + (jStar : ℝ) := by
        have : M = (g jStar - 1) + jStar := hjStar_M.symm
        simp only [g', ↓reduceIte]
        exact_mod_cast this
      rw [hg_star, hM_star]
      ring
    have hpebble : 2 * (m + 1) ≤ (M + 1) * (M + 2) := by
      have hsub_range : J_pos ⊆ Finset.range (M + 1) := by
        intro j hj
        rw [Finset.mem_range]
        have hle : score j ≤ M :=
          (J_pos.image score).le_max' (score j) (Finset.mem_image_of_mem score hj)
        dsimp only [score] at hle
        omega
      have hle_each : ∀ j ∈ J_pos, g j ≤ M + 1 - j := by
        intro j hj
        have hle : score j ≤ M :=
          (J_pos.image score).le_max' (score j) (Finset.mem_image_of_mem score hj)
        have hpos_j : 0 < g j := (Finset.mem_filter.mp hj).2
        dsimp only [score] at hle
        omega
      have hsum_pos : ∑ j ∈ J, g j = ∑ j ∈ J_pos, g j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
        rw [Finset.mem_filter] at hnot
        have hle0 := not_and.mp hnot hj
        omega
      have hsum_le : m + 1 ≤ ∑ j ∈ Finset.range (M + 1), (M + 1 - j) := by
        calc m + 1 = ∑ j ∈ J, g j := hn.symm
          _ = ∑ j ∈ J_pos, g j := hsum_pos
          _ ≤ ∑ j ∈ J_pos, (M + 1 - j) := Finset.sum_le_sum hle_each
          _ ≤ ∑ j ∈ Finset.range (M + 1), (M + 1 - j) :=
              Finset.sum_le_sum_of_subset hsub_range
      have htwo := two_mul_sum_range_sub (M + 1)
      linarith
    have hstep := nat_mul_sqrt_step hpebble
    rw [hdiff_sum]
    linarith

/-- **Claim 12** (`\label{cl:opt_p2}`, `main.tex:1219-1224`): for any sequence $g : \mathbb{N} \to
\mathbb{N}$ supported on a finite set `J` with $\sum_{j \in J} g(j) = n$,
$$\sum_{j \in J} g(j) \left(\frac{g(j)}{2} + j\right) \ge \frac{n^{3/2}}{8}.$$ -/
theorem claim_opt_p2 (J : Finset ℕ) (g : ℕ → ℕ) {n : ℕ} (hn : ∑ j ∈ J, g j = n) :
    (n : ℝ) ^ (3 / 2 : ℝ) / 8 ≤
      ∑ j ∈ J, (g j : ℝ) * ((g j : ℝ) / 2 + (j : ℝ)) := by
  have hstrong := claim_opt_p2_strong J g
  rw [hn, ← rpow_three_halves (Nat.cast_nonneg n)] at hstrong
  have htwice :
      2 * (∑ j ∈ J, (g j : ℝ) * ((g j : ℝ) / 2 + (j : ℝ))) =
        ∑ j ∈ J, (g j : ℝ) * ((g j : ℝ) + 2 * (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hnn : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  linarith

/-! ## Proposition 10 (`\label{prop:p2}`, `main.tex:1013-1017`) -/

private theorem sum_mul_sqrt_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) * Real.sqrt (∑ i ∈ s, f i) ≤
      Real.sqrt s.card * ∑ i ∈ s, f i * Real.sqrt (f i) := by
  set S := ∑ i ∈ s, f i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]
    simp only [zero_mul]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hf i hi) (Real.sqrt_nonneg _))
  · let r : ι → ℝ := fun i ↦ Real.sqrt (Real.sqrt (f i))
    have hr2 : ∀ i ∈ s, r i ^ 2 = Real.sqrt (f i) := fun i _ ↦
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hr4 : ∀ i ∈ s, r i * r i ^ 3 = f i := fun i hi ↦ by
      calc r i * r i ^ 3 = (r i ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (f i)) ^ 2 := by rw [hr2 i hi]
        _ = f i := Real.sq_sqrt (hf i hi)
    have hr6 : ∀ i ∈ s, (r i ^ 3) ^ 2 = f i * Real.sqrt (f i) := fun i hi ↦ by
      calc (r i ^ 3) ^ 2 = (r i ^ 2) ^ 2 * r i ^ 2 := by ring
        _ = f i * Real.sqrt (f i) := by rw [hr2 i hi, Real.sq_sqrt (hf i hi)]
    have hcs1 : S ^ 2 ≤ (∑ i ∈ s, Real.sqrt (f i)) * (∑ i ∈ s, f i * Real.sqrt (f i)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq s r (fun i ↦ r i ^ 3)
      have hlhs : ∑ i ∈ s, r i * r i ^ 3 = S := Finset.sum_congr rfl hr4
      have hrhs1 : ∑ i ∈ s, r i ^ 2 = ∑ i ∈ s, Real.sqrt (f i) := Finset.sum_congr rfl hr2
      have hrhs2 : ∑ i ∈ s, (r i ^ 3) ^ 2 = ∑ i ∈ s, f i * Real.sqrt (f i) :=
        Finset.sum_congr rfl hr6
      rwa [hlhs, hrhs1, hrhs2] at h1
    have hcs2 : (∑ i ∈ s, Real.sqrt (f i)) ^ 2 ≤ (s.card : ℝ) * S := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (f i))
      have hlhs : ∑ i ∈ s, (1 : ℝ) * Real.sqrt (f i) = ∑ i ∈ s, Real.sqrt (f i) := by simp
      have hrhs1 : ∑ _i ∈ s, (1 : ℝ) ^ 2 = (s.card : ℝ) := by simp
      have hrhs2 : ∑ i ∈ s, (Real.sqrt (f i)) ^ 2 = S :=
        Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hf i hi)
      rwa [hlhs, hrhs1, hrhs2] at h2
    set T := ∑ i ∈ s, f i * Real.sqrt (f i)
    set U := ∑ i ∈ s, Real.sqrt (f i)
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hf i hi) (Real.sqrt_nonneg _)
    have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hS4 : S ^ 4 ≤ (s.card : ℝ) * S * T ^ 2 := by
      have hsq : S ^ 4 ≤ U ^ 2 * T ^ 2 := by
        have : S ^ 4 = (S ^ 2) ^ 2 := by ring
        rw [this]
        nlinarith
      nlinarith
    have hS3 : S ^ 3 ≤ (s.card : ℝ) * T ^ 2 := by nlinarith
    have hsq_goal : (S * Real.sqrt S) ^ 2 ≤ (Real.sqrt s.card * T) ^ 2 := by
      have h1 : (S * Real.sqrt S) ^ 2 = S ^ 3 := by
        calc (S * Real.sqrt S) ^ 2 = S ^ 2 * (Real.sqrt S) ^ 2 := by ring
          _ = S ^ 2 * S := by rw [Real.sq_sqrt hS_nn]
          _ = S ^ 3 := by ring
      have h2 : (Real.sqrt s.card * T) ^ 2 = (s.card : ℝ) * T ^ 2 := by
        calc (Real.sqrt s.card * T) ^ 2 = (Real.sqrt s.card) ^ 2 * T ^ 2 := by ring
          _ = (s.card : ℝ) * T ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [h1, h2]
      exact hS3
    have hgoal_rhs_nn : 0 ≤ Real.sqrt s.card * T := mul_nonneg (Real.sqrt_nonneg _) hT_nn
    nlinarith

/-- Strengthened division-free form of Proposition 10: for every $P_2$-system
$(E, \sigma)$, $|E|^{3/2} \le 2 \sqrt{|\sigma|} \, \|E\|$. -/
theorem prop_p2_strong {E : Finset (ℕ × ℕ)} {σ : Finset ℕ} (hP2 : IsP2System E σ) :
    (E.card : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * Real.sqrt σ.card * (extent E : ℝ) := by
  classical
  let marker : ℕ × ℕ → ℕ := fun e ↦ if h : e ∈ E then (hP2 e h).choose else 0
  have hmarker_spec : ∀ e (he : e ∈ E), marker e ∈ σ ∧ e.1 ≤ marker e ∧ marker e < e.2 := by
    intro e he
    simp only [marker, he, ↓reduceDIte]
    exact (hP2 e he).choose_spec
  have hmaps : ∀ e ∈ E, marker e ∈ σ := fun e he ↦ (hmarker_spec e he).1
  let fiber (i : ℕ) : Finset (ℕ × ℕ) := E.filter fun e ↦ marker e = i
  have hcard_sum : ∑ i ∈ σ, (fiber i).card = E.card := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hext_sum : ∑ i ∈ σ, (∑ e ∈ fiber i, (e.2 - e.1)) = extent E := by
    simpa [fiber, extent] using
      Finset.sum_fiberwise_of_maps_to hmaps (fun e ↦ e.2 - e.1)
  have hfiber_bound : ∀ i ∈ σ,
      ((fiber i).card : ℝ) * Real.sqrt (fiber i).card ≤
        2 * ((∑ e ∈ fiber i, (e.2 - e.1) : ℕ) : ℝ) := by
    intro i _hi
    let J := (fiber i).image fun e ↦ i - e.1
    let subf (j : ℕ) : Finset (ℕ × ℕ) := (fiber i).filter fun e ↦ i - e.1 = j
    have hmaps_j : ∀ e ∈ fiber i, i - e.1 ∈ J := fun e he ↦ Finset.mem_image_of_mem _ he
    have hcard_j : ∑ j ∈ J, (subf j).card = (fiber i).card := by
      simpa [subf] using (Finset.card_eq_sum_card_fiberwise hmaps_j).symm
    have hsum_j : ∑ j ∈ J, (∑ e ∈ subf j, (e.2 - e.1)) = ∑ e ∈ fiber i, (e.2 - e.1) := by
      simpa [subf] using Finset.sum_fiberwise_of_maps_to hmaps_j (fun e ↦ e.2 - e.1)
    have hsubf_bound : ∀ j ∈ J,
        (subf j).card * ((subf j).card + 2 * j) ≤ 2 * ∑ e ∈ subf j, (e.2 - e.1) := by
      intro j _hj
      let S := (subf j).image fun e ↦ e.2 - i
      have hinj : Set.InjOn (fun e : ℕ × ℕ ↦ e.2 - i) (subf j) := by
        intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe, subf, Finset.mem_filter, fiber] at he₁ he₂
        have h1 := hmarker_spec e₁ he₁.1.1
        have h2 := hmarker_spec e₂ he₂.1.1
        have hm1 : marker e₁ = i := he₁.1.2
        have hm2 : marker e₂ = i := he₂.1.2
        rw [hm1] at h1
        rw [hm2] at h2
        ext <;> dsimp only at heq <;> omega
      have hScard : S.card = (subf j).card := Finset.card_image_of_injOn hinj
      have hSpos : ∀ x ∈ S, 1 ≤ x := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        simp only [subf, Finset.mem_filter, fiber] at he
        have hm := hmarker_spec e he.1.1
        rw [he.1.2] at hm
        omega
      have hsplit_e : ∀ e ∈ subf j, e.2 - e.1 = j + (e.2 - i) := by
        intro e he
        simp only [subf, Finset.mem_filter, fiber] at he
        have hm := hmarker_spec e he.1.1
        rw [he.1.2] at hm
        omega
      have hsum_S : ∑ x ∈ S, x = ∑ e ∈ subf j, (e.2 - i) := Finset.sum_image hinj
      have hsum_e : ∑ e ∈ subf j, (e.2 - e.1) = (subf j).card * j + ∑ x ∈ S, x := by
        rw [Finset.sum_congr rfl hsplit_e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          hsum_S]
      have hpos_ge := sum_pos_finset_ge hSpos
      rw [hScard] at hpos_ge
      rw [hsum_e]
      nlinarith
    have hopt := claim_opt_p2_strong J (fun j ↦ (subf j).card)
    rw [hcard_j] at hopt
    have hsum_real :
        (∑ j ∈ J, ((subf j).card : ℝ) * (((subf j).card : ℝ) + 2 * (j : ℝ))) ≤
          2 * ((∑ e ∈ fiber i, (e.2 - e.1) : ℕ) : ℝ) := by
      rw [← hsum_j]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact_mod_cast hsubf_bound j hj
    exact hopt.trans hsum_real
  have hsum_fibers :
      (∑ i ∈ σ, ((fiber i).card : ℝ) * Real.sqrt (fiber i).card) ≤ 2 * (extent E : ℝ) := by
    calc ∑ i ∈ σ, ((fiber i).card : ℝ) * Real.sqrt (fiber i).card
        ≤ ∑ i ∈ σ, 2 * ((∑ e ∈ fiber i, (e.2 - e.1) : ℕ) : ℝ) :=
          Finset.sum_le_sum hfiber_bound
      _ = 2 * ((∑ i ∈ σ, ∑ e ∈ fiber i, (e.2 - e.1) : ℕ) : ℝ) := by
          push_cast
          rw [Finset.mul_sum]
      _ = 2 * (extent E : ℝ) := by rw [hext_sum]
  have hcs := sum_mul_sqrt_ge σ (fun i ↦ ((fiber i).card : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  have hcard_real : ∑ i ∈ σ, ((fiber i).card : ℝ) = (E.card : ℝ) := by exact_mod_cast hcard_sum
  rw [hcard_real] at hcs
  rw [rpow_three_halves (Nat.cast_nonneg E.card)]
  have hsqrt_nn : 0 ≤ Real.sqrt σ.card := Real.sqrt_nonneg _
  nlinarith

/-- **Proposition 10** (`\label{prop:p2}`, `main.tex:1013-1017`): for every $P_2$-system
$(E, \sigma)$,
$$\|E\| \ge \frac{|E|^{3/2}}{8 \sqrt{|\sigma|}}.$$ -/
theorem prop_p2 {E : Finset (ℕ × ℕ)} {σ : Finset ℕ} (hP2 : IsP2System E σ) :
    (E.card : ℝ) ^ (3 / 2 : ℝ) / (8 * Real.sqrt σ.card) ≤ (extent E : ℝ) := by
  by_cases hσ : σ = ∅
  · subst hσ
    have hE : E = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨i, hi, _⟩ := hP2 e he
      exact Finset.notMem_empty i hi
    subst hE
    norm_num [extent]
  · have hσ_pos : 0 < (σ.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hσ))
    have hdenom : 0 < 8 * Real.sqrt σ.card := by positivity
    rw [div_le_iff₀ hdenom]
    have hstrong := prop_p2_strong hP2
    have hnn : 0 ≤ Real.sqrt σ.card * (extent E : ℝ) := by positivity
    linarith

/-! ## Proposition 11 (`\label{prop:p3}`, `main.tex:1019-1022`) -/

/-- Exact natural-number form of Proposition 11: for every $P_3$-system
$(E, \sigma)$, $2 |E|^2 \le |\sigma| \cdot \|E\|$. -/
theorem prop_p3_nat {E : Finset (ℕ × ℕ)} {σ : Finset ℕ} (hP3 : IsP3System E σ) :
    2 * E.card ^ 2 ≤ σ.card * extent E := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · simp [extent]
  · obtain ⟨e₀, he₀⟩ := hE_ne
    obtain ⟨i₀, hi₀, j₀, hj₀, _, hij₀, _⟩ := hP3.1 e₀ he₀
    set k := σ.card
    let sList := σ.sort (· ≤ ·)
    have hs_len : sList.length = k := Finset.length_sort _
    have hs_strict : sList.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have hle : sList[a] ≤ sList[b] :=
        List.pairwise_iff_getElem.mp (σ.pairwise_sort (· ≤ ·)) a b ha hb hab
      have hne_ab : a ≠ b := ne_of_lt hab
      have hne : sList[a] ≠ sList[b] := fun heq ↦
        hne_ab (Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp (σ.sort_nodup (· ≤ ·)))
          (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq))
      omega
    have hs_mono : ∀ a b (ha : a < k) (hb : b < k), a < b →
        sList[a]'(by omega) < sList[b]'(by omega) := fun a b ha hb hab ↦
      List.pairwise_iff_getElem.mp hs_strict a b (by omega) (by omega) hab
    have hk_ge2 : 2 ≤ k := by
      have hsub : ({i₀, j₀} : Finset ℕ) ⊆ σ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hi₀
        · exact Finset.mem_singleton.mp hx' ▸ hj₀
      have hcard2 : ({i₀, j₀} : Finset ℕ).card = 2 :=
        Finset.card_pair (ne_of_lt hij₀)
      have := Finset.card_le_card hsub
      omega
    let cand (e : ℕ × ℕ) : Finset (Fin k) :=
      Finset.univ.filter fun r ↦ e.1 ≤ sList[r.1]'(by omega)
    have hcand_ne : ∀ e ∈ E, (cand e).Nonempty := by
      intro e he
      obtain ⟨i, hi, _, _, hai, _, _⟩ := hP3.1 e he
      have hi_mem : i ∈ sList := (σ.mem_sort (· ≤ ·)).mpr hi
      obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hi_mem
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩⟩
    let firstIdx (e : ℕ × ℕ) : ℕ :=
      if he : e ∈ E then ((cand e).min' (hcand_ne e he)).1 else 0
    have hfirst_spec : ∀ e (he : e ∈ E),
        ∃ (hr : firstIdx e + 1 < k),
          e.1 ≤ sList[firstIdx e]'(by omega) ∧
          sList[firstIdx e + 1]'(by omega) < e.2 ∧
          ∀ r' (hr' : r' < firstIdx e), sList[r']'(by omega) < e.1 := by
      intro e he
      let rMin : Fin k := (cand e).min' (hcand_ne e he)
      have hf_eq : firstIdx e = rMin.1 := by simp [firstIdx, he, rMin]
      obtain ⟨i, hi, j, hj, hai, hij, hjb⟩ := hP3.1 e he
      have hi_mem : i ∈ sList := (σ.mem_sort (· ≤ ·)).mpr hi
      have hj_mem : j ∈ sList := (σ.mem_sort (· ≤ ·)).mpr hj
      obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hi_mem
      obtain ⟨rj, hrj, rfl⟩ := List.mem_iff_getElem.mp hj_mem
      have hri_lt_rj : ri < rj := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
        · exact lt_irrefl _ hij
        · exact absurd (hs_mono rj ri (by omega) (by omega) hgt) (not_lt_of_gt hij)
      have hri_cand : (⟨ri, by omega⟩ : Fin k) ∈ cand e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩
      have hrMin_le : rMin.1 ≤ ri := Fin.le_def.mp ((cand e).min'_le _ hri_cand)
      have hr_lt_k : firstIdx e + 1 < k := by omega
      refine ⟨hr_lt_k, ?_, ?_, ?_⟩
      · have hmem := (cand e).min'_mem (hcand_ne e he)
        simpa only [cand, Finset.mem_filter, Finset.mem_univ, true_and, hf_eq] using hmem
      · rcases eq_or_lt_of_le (show firstIdx e + 1 ≤ rj by omega) with heq_rj | hlt_rj
        · simpa [heq_rj] using hjb
        · exact (hs_mono (firstIdx e + 1) rj hr_lt_k (by omega) hlt_rj).trans hjb
      · intro r' hr'
        by_contra hge
        have hle' : e.1 ≤ sList[r']'(by omega) := Nat.le_of_not_lt hge
        have hr'_cand : (⟨r', by omega⟩ : Fin k) ∈ cand e :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩
        have hmin_le : rMin.1 ≤ r' := Fin.le_def.mp ((cand e).min'_le _ hr'_cand)
        omega
    let fiber (r : ℕ) : Finset (ℕ × ℕ) := E.filter fun e ↦ firstIdx e = r
    let n (r : ℕ) : ℕ := if r < k - 1 then (fiber r).card else 0
    have hmaps_r : ∀ e ∈ E, firstIdx e ∈ Finset.range (k - 1) := by
      intro e he
      obtain ⟨hr, _⟩ := hfirst_spec e he
      rw [Finset.mem_range]
      omega
    have hsum_n : ∑ r ∈ Finset.range (k - 1), n r = E.card := by
      have h1 : ∑ r ∈ Finset.range (k - 1), (fiber r).card = E.card := by
        simpa [fiber] using (Finset.card_eq_sum_card_fiberwise hmaps_r).symm
      rw [← h1]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      simp [n, hr]
    have hext_r : ∑ r ∈ Finset.range (k - 1), (∑ e ∈ fiber r, (e.2 - e.1)) = extent E := by
      simpa [fiber, extent] using Finset.sum_fiberwise_of_maps_to hmaps_r (fun e ↦ e.2 - e.1)
    have hgap_ge : ∀ r (hr : r + 1 < k),
        n (r + 1) ≤ sList[r + 1]'(by omega) - sList[r]'(by omega) := by
      intro r hr
      by_cases hr1 : r + 1 < k - 1
      · simp only [n, hr1, ↓reduceIte]
        set sr := sList[r]'(by omega)
        set sr1 := sList[r + 1]'(by omega)
        let Lset := (fiber (r + 1)).image fun e ↦ e.1 - (sr + 1)
        have hinj : Set.InjOn (fun e : ℕ × ℕ ↦ e.1 - (sr + 1)) (fiber (r + 1)) := by
          intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_coe, fiber, Finset.mem_filter] at he₁ he₂
          obtain ⟨_, _, _, hlt1⟩ := hfirst_spec e₁ he₁.1
          obtain ⟨_, _, _, hlt2⟩ := hfirst_spec e₂ he₂.1
          have ha1 : sr < e₁.1 := hlt1 r (by omega)
          have ha2 : sr < e₂.1 := hlt2 r (by omega)
          have heq1 : e₁.1 = e₂.1 := by dsimp only at heq; omega
          by_contra hne_e
          exact (hP3.2 e₁ he₁.1 e₂ he₂.1 hne_e).1 heq1
        have hcardL : Lset.card = (fiber (r + 1)).card := Finset.card_image_of_injOn hinj
        have hsubL : Lset ⊆ Finset.range (sr1 - sr) := by
          intro x hx
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          simp only [fiber, Finset.mem_filter] at he
          obtain ⟨_, hle_sr1, _, hlt_prev⟩ := hfirst_spec e he.1
          have ha_gt : sr < e.1 := hlt_prev r (by omega)
          have ha_le : e.1 ≤ sr1 := by simpa [he.2] using hle_sr1
          rw [Finset.mem_range]
          omega
        have := Finset.card_le_card hsubL
        rwa [hcardL, Finset.card_range] at this
      · simp [n, hr1]
    have hfiber_ext : ∀ r ∈ Finset.range (k - 1),
        n r ^ 2 + n r * n (r + 1) ≤ ∑ e ∈ fiber r, (e.2 - e.1) := by
      intro r hr_mem
      rw [Finset.mem_range] at hr_mem
      have hr1_lt : r + 1 < k := by omega
      have hnr_eq : n r = (fiber r).card := by simp [n, hr_mem]
      set sr := sList[r]'(by omega)
      set sr1 := sList[r + 1]'(by omega)
      let S_right := (fiber r).image fun e ↦ e.2 - sr1
      let S_left := (fiber r).image fun e ↦ sr - e.1
      have hinj_R : Set.InjOn (fun e : ℕ × ℕ ↦ e.2 - sr1) (fiber r) := by
        intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe, fiber, Finset.mem_filter] at he₁ he₂
        obtain ⟨_, _, hb1, _⟩ := hfirst_spec e₁ he₁.1
        obtain ⟨_, _, hb2, _⟩ := hfirst_spec e₂ he₂.1
        have hgt1 : sr1 < e₁.2 := by simpa [he₁.2] using hb1
        have hgt2 : sr1 < e₂.2 := by simpa [he₂.2] using hb2
        have heq2 : e₁.2 = e₂.2 := by dsimp only at heq; omega
        by_contra hne_e
        exact (hP3.2 e₁ he₁.1 e₂ he₂.1 hne_e).2 heq2
      have hinj_L : Set.InjOn (fun e : ℕ × ℕ ↦ sr - e.1) (fiber r) := by
        intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe, fiber, Finset.mem_filter] at he₁ he₂
        obtain ⟨_, ha1, _, _⟩ := hfirst_spec e₁ he₁.1
        obtain ⟨_, ha2, _, _⟩ := hfirst_spec e₂ he₂.1
        have hle1 : e₁.1 ≤ sr := by simpa [he₁.2] using ha1
        have hle2 : e₂.1 ≤ sr := by simpa [he₂.2] using ha2
        have heq1 : e₁.1 = e₂.1 := by dsimp only at heq; omega
        by_contra hne_e
        exact (hP3.2 e₁ he₁.1 e₂ he₂.1 hne_e).1 heq1
      have hpos_R : ∀ x ∈ S_right, 1 ≤ x := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        simp only [fiber, Finset.mem_filter] at he
        obtain ⟨_, _, hb, _⟩ := hfirst_spec e he.1
        have hgt : sr1 < e.2 := by simpa [he.2] using hb
        omega
      have hR_ge := sum_pos_finset_ge hpos_R
      have hL_ge := sum_nonneg_finset_ge S_left
      rw [Finset.card_image_of_injOn hinj_R, Finset.sum_image hinj_R, ← hnr_eq] at hR_ge
      rw [Finset.card_image_of_injOn hinj_L, Finset.sum_image hinj_L, ← hnr_eq] at hL_ge
      have hsplit : ∀ e ∈ fiber r,
          e.2 - e.1 = (e.2 - sr1) + (sr1 - sr) + (sr - e.1) := by
        intro e he
        simp only [fiber, Finset.mem_filter] at he
        obtain ⟨_, ha, hb, _⟩ := hfirst_spec e he.1
        have hle : e.1 ≤ sr := by simpa [he.2] using ha
        have hgt : sr1 < e.2 := by simpa [he.2] using hb
        have hlt_s : sr < sr1 := hs_mono r (r + 1) (by omega) hr1_lt (by omega)
        omega
      have hsum_split :
          ∑ e ∈ fiber r, (e.2 - e.1) =
            (∑ e ∈ fiber r, (e.2 - sr1)) + n r * (sr1 - sr) + ∑ e ∈ fiber r, (sr - e.1) := by
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, smul_eq_mul, ← hnr_eq]
      have hgap := hgap_ge r hr1_lt
      rw [hsum_split]
      rcases Nat.eq_zero_or_pos (n r) with hz | hpos_nr
      · simp [hz]
      · obtain ⟨c, hc⟩ : ∃ c, n r = c + 1 := ⟨n r - 1, by omega⟩
        rw [hc] at hR_ge hL_ge ⊢
        simp only [Nat.add_sub_cancel] at hL_ge
        nlinarith
    have hsum_quad :
        ∑ r ∈ Finset.range (k - 1), (n r ^ 2 + n r * n (r + 1)) ≤ extent E := by
      rw [← hext_r]
      exact Finset.sum_le_sum hfiber_ext
    -- Apply Cauchy-Schwarz to `v : Finset.range k → ℝ` defined by `v 0 = n 0` and
    -- `v (r + 1) = n r + n (r + 1)`.
    let v : ℕ → ℝ := fun t ↦ if t = 0 then (n 0 : ℝ) else (n (t - 1) : ℝ) + (n t : ℝ)
    have hnk1 : n (k - 1) = 0 := by simp [n]
    have hk_split : k = (k - 1) + 1 := by omega
    have hv_sum : ∑ t ∈ Finset.range k, v t = 2 * (E.card : ℝ) := by
      have hshift :
          ∑ t ∈ Finset.range k, v t =
            v 0 + ∑ r ∈ Finset.range (k - 1), v (r + 1) := by
        conv_lhs => rw [hk_split, Finset.sum_range_succ']
        exact add_comm _ _
      have hv_succ : ∀ r ∈ Finset.range (k - 1), v (r + 1) = (n r : ℝ) + (n (r + 1) : ℝ) := by
        intro r _
        simp [v]
      rw [hshift, Finset.sum_congr rfl hv_succ, Finset.sum_add_distrib]
      have hshift2 :
          (n 0 : ℝ) + ∑ r ∈ Finset.range (k - 1), (n (r + 1) : ℝ) =
            (∑ r ∈ Finset.range (k - 1), (n r : ℝ)) + (n (k - 1) : ℝ) := by
        have h1 := Finset.sum_range_succ (fun r ↦ (n r : ℝ)) (k - 1)
        have h2 := Finset.sum_range_succ' (fun r ↦ (n r : ℝ)) (k - 1)
        linarith
      have hv0 : v 0 = (n 0 : ℝ) := by simp [v]
      have hsum_real : ∑ r ∈ Finset.range (k - 1), (n r : ℝ) = (E.card : ℝ) := by
        exact_mod_cast hsum_n
      rw [hnk1, Nat.cast_zero] at hshift2
      rw [hv0]
      linarith
    have hv_sq_sum :
        ∑ t ∈ Finset.range k, v t ^ 2 =
          2 * ((∑ r ∈ Finset.range (k - 1), (n r ^ 2 + n r * n (r + 1)) : ℕ) : ℝ) := by
      have hshift :
          ∑ t ∈ Finset.range k, v t ^ 2 =
            v 0 ^ 2 + ∑ r ∈ Finset.range (k - 1), v (r + 1) ^ 2 := by
        conv_lhs => rw [hk_split, Finset.sum_range_succ']
        exact add_comm _ _
      have hv_succ_sq : ∀ r ∈ Finset.range (k - 1),
          v (r + 1) ^ 2 =
            (n r : ℝ) ^ 2 + 2 * (n r : ℝ) * (n (r + 1) : ℝ) + (n (r + 1) : ℝ) ^ 2 := by
        intro r _
        simp only [v, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        ring
      rw [hshift, Finset.sum_congr rfl hv_succ_sq, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hshift2 :
          (n 0 : ℝ) ^ 2 + ∑ r ∈ Finset.range (k - 1), (n (r + 1) : ℝ) ^ 2 =
            (∑ r ∈ Finset.range (k - 1), (n r : ℝ) ^ 2) + (n (k - 1) : ℝ) ^ 2 := by
        have h1 := Finset.sum_range_succ (fun r ↦ (n r : ℝ) ^ 2) (k - 1)
        have h2 := Finset.sum_range_succ' (fun r ↦ (n r : ℝ) ^ 2) (k - 1)
        linarith
      have hv0 : v 0 ^ 2 = (n 0 : ℝ) ^ 2 := by simp [v]
      have hrhs_cast :
          2 * ((∑ r ∈ Finset.range (k - 1), (n r ^ 2 + n r * n (r + 1)) : ℕ) : ℝ) =
            2 * (∑ r ∈ Finset.range (k - 1), (n r : ℝ) ^ 2) +
              ∑ r ∈ Finset.range (k - 1), 2 * (n r : ℝ) * (n (r + 1) : ℝ) := by
        push_cast
        rw [Finset.sum_add_distrib, mul_add]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hv0, hrhs_cast]
      rw [hnk1, Nat.cast_zero] at hshift2
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ)) v
    have hlhs : ∑ t ∈ Finset.range k, (1 : ℝ) * v t = 2 * (E.card : ℝ) := by simp [hv_sum]
    have hrhs1 : ∑ _t ∈ Finset.range k, (1 : ℝ) ^ 2 = (k : ℝ) := by simp
    rw [hlhs, hrhs1, hv_sq_sum] at hcs
    have hext_le_real :
        ((∑ r ∈ Finset.range (k - 1), (n r ^ 2 + n r * n (r + 1)) : ℕ) : ℝ) ≤ (extent E : ℝ) := by
      exact_mod_cast hsum_quad
    have hreal : 2 * (E.card : ℝ) ^ 2 ≤ (k : ℝ) * (extent E : ℝ) := by nlinarith
    exact_mod_cast hreal

/-- **Proposition 11** (`\label{prop:p3}`, `main.tex:1019-1022`): for every $P_3$-system
$(E, \sigma)$,
$$\|E\| \ge 2 \frac{|E|^2}{|\sigma|}.$$ -/
theorem prop_p3 {E : Finset (ℕ × ℕ)} {σ : Finset ℕ} (hP3 : IsP3System E σ) :
    2 * ((E.card : ℝ) ^ 2 / (σ.card : ℝ)) ≤ (extent E : ℝ) := by
  by_cases hσ : σ = ∅
  · subst hσ
    have hE : E = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨i, hi, _⟩ := hP3.1 e he
      exact Finset.notMem_empty i hi
    subst hE
    norm_num [extent]
  · have hσ_pos : 0 < (σ.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hσ))
    rw [← mul_div_assoc, div_le_iff₀ hσ_pos, mul_comm (extent E : ℝ)]
    exact_mod_cast prop_p3_nat hP3

/-- Non-degenerate witness for `IsP2System` and `IsP3System` (`|E| = 2`, `|σ| = 3`). -/
theorem pSystem_nonvacuous :
    ∃ (E : Finset (ℕ × ℕ)) (σ : Finset ℕ),
      2 ≤ E.card ∧ IsP2System E σ ∧ IsP3System E σ ∧ extent E = 4 := by
  refine ⟨{(0, 2), (1, 3)}, {0, 1, 2}, by decide, ?_, ?_, by decide⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨0, by decide, by omega, by omega⟩
    · obtain rfl := Finset.mem_singleton.mp he'
      exact ⟨1, by decide, by omega, by omega⟩
  · refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact ⟨0, by decide, 1, by decide, by omega, by omega, by omega⟩
      · obtain rfl := Finset.mem_singleton.mp he'
        exact ⟨1, by decide, 2, by decide, by omega, by omega, by omega⟩
    · rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · exact absurd rfl hne
      · obtain rfl := Finset.mem_singleton.mp he₂'
        decide
      · obtain rfl := Finset.mem_singleton.mp he₁'
        decide
      · obtain rfl := Finset.mem_singleton.mp he₁'
        obtain rfl := Finset.mem_singleton.mp he₂'
        exact absurd rfl hne

end Papers.arxiv_2602_19649
