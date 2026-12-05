module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baby C. J., Kamalika Bhattacharjee,
   "Algebraic Characterization of Reversible First Degree Cellular Automata over
   $\mathbb{Z}_d$", arXiv:2603.05253, https://arxiv.org/abs/2603.05253. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05253.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Necessity of the Algebraic Reversibility Conditions for FDCAs

Proofs of Lemmas 1, 2, and 3
in Section 3 of Baby C. J. and Kamalika Bhattacharjee,
"Algebraic Characterization of Reversible First Degree Cellular Automata over $\mathbb{Z}_d$"
(`arXiv:2603.05253`).

## Strategy

For any prime divisor $p \mid d$, reversibility of an FDCA rule over $\mathbb{Z}_d$ descends
along the surjective ring homomorphism $\mathbb{Z}_d \twoheadrightarrow \mathbb{Z}_p$ to
reversibility over the prime field $\mathbb{F}_p = \mathbb{Z}_p$. Over $\mathbb{F}_p$:

1. Lattice size $n = 1$ forces $c_5 \ne 0$.
2. Lattice size $n = 2$ forces $c_1 = 0$ and $c_3 = 0$ by fiber-counting on the lines where the
   coefficient of $u_1$ (respectively $u_0$) vanishes.
3. Lattice size $n = 3$ then forces $c_0 = 0$ via an explicit colliding pair.
4. Lattice sizes $n = 3$ and $n = 4$ then force $c_2 = 0$ via explicit colliding pairs.
5. For the resulting linear rule, if $c_4 c_6 \ne 0$, the homogeneous recurrence
   $c_4 s_k + c_5 s_{k+1} + c_6 s_{k+2} = 0$ with $s_0 = 0, s_1 = 1$ is purely periodic in
   $\mathbb{F}_p \times \mathbb{F}_p$, yielding a period $T \ge 2$ with $s_T = 0$ and hence a
   nonzero kernel configuration at lattice size $n = T - 1$.

Combining all prime divisors $p \mid d$ yields Lemmas 1–3 over $\mathbb{Z}_d$.

## Main results

- `reversible_gcd_c5` and `lemma_c5`: Lemma 1.
- `lemma_c0_c1_c2_c3`: Lemma 2.
- `lemma_c4_c6`: Lemma 3.
- `satisfiesReversibilityConditions_of_isReversible`: combined necessity for Theorem 1.
-/

public section

namespace Papers.arxiv_2603_05253

/-! ### Prime-field necessity -/

/-- Over a prime field `ZMod p`, reversibility at lattice size `1` forces `c5 ≠ 0`. -/
theorem prime_c5_ne_zero {p : ℕ} [Fact p.Prime] {r : FDCARule p} (h1 : r.IsReversibleAt 1) :
    r.c5 ≠ 0 := by
  intro hc5
  have hcol : r.globalTransition 1 (fun _ ↦ 0) = r.globalTransition 1 (fun _ ↦ 1) := by
    funext i
    fin_cases i
    simp [FDCARule.globalTransition_one_zero, hc5]
  have heq : (fun _ : Fin 1 ↦ (0 : ZMod p)) = fun _ ↦ 1 := h1.injective hcol
  exact zero_ne_one (congrFun heq 0)

/-- Over a prime field `ZMod p`, reversibility at lattice size `2` forces `c1 = 0`. -/
theorem prime_c1_eq_zero {p : ℕ} [Fact p.Prime] {r : FDCARule p} (h2 : r.IsReversibleAt 2) :
    r.c1 = 0 := by
  by_contra hc1
  let a : ZMod p := -r.c5 * r.c1⁻¹
  have ha : r.c1 * a + r.c5 = 0 := by
    dsimp [a]
    field_simp [hc1]
    ring
  let f : ZMod p → ZMod p := fun t ↦ r.globalTransition 2 ![a, t] 0
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hft
    have hgt : r.globalTransition 2 ![a, t₁] = r.globalTransition 2 ![a, t₂] := by
      funext i
      fin_cases i
      · exact hft
      · simp only [FDCARule.globalTransition_two_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (t₁ - t₂) * ha
    have := congrFun (h2.injective hgt) 1
    simpa using this
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  let b : ZMod p := -r.c4 * r.c1⁻¹
  rcases hf_surj (r.globalTransition 2 ![a + 1, b] 0) with ⟨t, ht⟩
  have hgt : r.globalTransition 2 ![a, t] = r.globalTransition 2 ![a + 1, b] := by
    funext i
    fin_cases i
    · exact ht
    · simp only [FDCARule.globalTransition_two_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hb : r.c1 * b + r.c4 = 0 := by
        dsimp [b]
        field_simp [hc1]
        ring
      linear_combination (t - b) * ha - hb
  have h0 := congrFun (h2.injective hgt) 0
  simp only [Matrix.cons_val_zero] at h0
  have : (0 : ZMod p) = 1 := by linear_combination h0
  exact zero_ne_one this

/-- Over a prime field `ZMod p`, reversibility at lattice size `2` forces `c3 = 0`. -/
theorem prime_c3_eq_zero {p : ℕ} [Fact p.Prime] {r : FDCARule p} (h2 : r.IsReversibleAt 2) :
    r.c3 = 0 := by
  by_contra hc3
  let b : ZMod p := -r.c5 * r.c3⁻¹
  have hb : r.c3 * b + r.c5 = 0 := by
    dsimp [b]
    field_simp [hc3]
    ring
  let f : ZMod p → ZMod p := fun t ↦ r.globalTransition 2 ![t, b] 1
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hft
    have hgt : r.globalTransition 2 ![t₁, b] = r.globalTransition 2 ![t₂, b] := by
      funext i
      fin_cases i
      · simp only [FDCARule.globalTransition_two_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (t₁ - t₂) * hb
      · exact hft
    have := congrFun (h2.injective hgt) 0
    simpa using this
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  let a : ZMod p := -r.c6 * r.c3⁻¹
  rcases hf_surj (r.globalTransition 2 ![a, b + 1] 1) with ⟨t, ht⟩
  have hgt : r.globalTransition 2 ![t, b] = r.globalTransition 2 ![a, b + 1] := by
    funext i
    fin_cases i
    · simp only [FDCARule.globalTransition_two_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha : r.c3 * a + r.c6 = 0 := by
        dsimp [a]
        field_simp [hc3]
        ring
      linear_combination (t - a) * hb - ha
    · exact ht
  have h1 := congrFun (h2.injective hgt) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have : (0 : ZMod p) = 1 := by linear_combination h1
  exact zero_ne_one this

/-- Over a prime field `ZMod p`, reversibility at lattice sizes `1`, `2`, and `3` forces
`c0 = 0`. -/
theorem prime_c0_eq_zero {p : ℕ} [Fact p.Prime] {r : FDCARule p}
    (h1 : r.IsReversibleAt 1) (h2 : r.IsReversibleAt 2) (h3 : r.IsReversibleAt 3) :
    r.c0 = 0 := by
  have hc5 : r.c5 ≠ 0 := prime_c5_ne_zero h1
  have hc1 : r.c1 = 0 := prime_c1_eq_zero h2
  have hc3 : r.c3 = 0 := prime_c3_eq_zero h2
  by_contra hc0
  let α : ZMod p := -r.c5⁻¹ * r.c6
  let β : ZMod p := -r.c5⁻¹ * r.c4
  have hα : r.c5 * α + r.c6 = 0 := by
    dsimp [α]
    field_simp [hc5]
    ring
  have hβ : r.c4 + r.c5 * β = 0 := by
    dsimp [β]
    field_simp [hc5]
    ring
  let u2 : ZMod p := r.c0⁻¹ * (1 - r.c2 * β) - β
  have hu2 : r.c0 * (u2 + β) + r.c2 * β = 1 := by
    dsimp [u2]
    field_simp [hc0]
    ring
  let u0 : ZMod p := -(r.c0 * α * (u2 + β) + r.c2 * α * (u2 + β) + r.c4 * α + r.c5 + r.c6 * β)
  have hgt : r.globalTransition 3 ![u0, 0, u2] = r.globalTransition 3 ![u0 + α, 1, u2 + β] := by
    funext i
    fin_cases i
    · simp only [FDCARule.globalTransition_three_zero, hc3, zero_mul, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hα
    · simp only [FDCARule.globalTransition_three_one, hc1, hc3, zero_mul, add_zero, mul_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      have hu0 : u0 + (r.c0 * α * (u2 + β) + r.c2 * α * (u2 + β) +
          r.c4 * α + r.c5 + r.c6 * β) = 0 := by
        dsimp [u0]
        ring
      linear_combination -u0 * hu2 - hu0
    · simp only [FDCARule.globalTransition_three_two, hc1, zero_mul, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      linear_combination -hβ
  have hmid := congrFun (h3.injective hgt) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hmid
  exact zero_ne_one hmid

/-- Over a prime field `ZMod p`, reversibility at lattice sizes `1`, `2`, `3`, and `4` forces
`c2 = 0`. -/
theorem prime_c2_eq_zero {p : ℕ} [Fact p.Prime] {r : FDCARule p}
    (h1 : r.IsReversibleAt 1) (h2 : r.IsReversibleAt 2) (h3 : r.IsReversibleAt 3)
    (h4 : r.IsReversibleAt 4) : r.c2 = 0 := by
  have hc5 : r.c5 ≠ 0 := prime_c5_ne_zero h1
  have hc1 : r.c1 = 0 := prime_c1_eq_zero h2
  have hc3 : r.c3 = 0 := prime_c3_eq_zero h2
  have hc0 : r.c0 = 0 := prime_c0_eq_zero h1 h2 h3
  by_contra hc2
  by_cases hc4 : r.c4 ≠ 0
  · let α : ZMod p := -r.c5⁻¹ * r.c6
    let β : ZMod p := -r.c5⁻¹ * r.c4
    have hα : r.c5 * α + r.c6 = 0 := by
      dsimp [α]; field_simp [hc5]; ring
    have hβ : r.c4 + r.c5 * β = 0 := by
      dsimp [β]; field_simp [hc5]; ring
    have hβ_ne : β ≠ 0 := by
      dsimp [β]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc5)) hc4
    let K : ZMod p := r.c2 * α * β + r.c4 * α + r.c5 + r.c6 * β
    let u0 : ZMod p := -K * (r.c2 * β)⁻¹
    have hu0 : r.c2 * β * u0 + K = 0 := by
      dsimp [u0]
      have hne : r.c2 * β ≠ 0 := mul_ne_zero hc2 hβ_ne
      field_simp [hne]
      ring
    have hgt : r.globalTransition 3 ![u0, 0, 0] = r.globalTransition 3 ![u0 + α, 1, β] := by
      funext i
      fin_cases i
      · simp only [FDCARule.globalTransition_three_zero, hc3, zero_mul, zero_add,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -hα
      · simp only [FDCARule.globalTransition_three_one, hc0, hc1, hc3, zero_mul, add_zero, zero_add,
          mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        dsimp [K] at hu0
        linear_combination -hu0
      · simp only [FDCARule.globalTransition_three_two, hc1, zero_mul, zero_add,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_zero]
        linear_combination -hβ
    have hmid := congrFun (h3.injective hgt) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hmid
    exact zero_ne_one hmid
  · push Not at hc4
    by_cases hc6 : r.c6 ≠ 0
    · let α : ZMod p := -r.c5⁻¹ * r.c6
      have hα : r.c5 * α + r.c6 = 0 := by
        dsimp [α]; field_simp [hc5]; ring
      have hα_ne : α ≠ 0 := by
        dsimp [α]
        exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc5)) hc6
      let u2 : ZMod p := -(r.c5) * (r.c2 * α)⁻¹
      have hu2 : r.c2 * α * u2 + r.c5 = 0 := by
        dsimp [u2]
        have hne : r.c2 * α ≠ 0 := mul_ne_zero hc2 hα_ne
        field_simp [hne]
        ring
      have hgt : r.globalTransition 3 ![0, 0, u2] = r.globalTransition 3 ![α, 1, u2] := by
        funext i
        fin_cases i
        · simp only [FDCARule.globalTransition_three_zero, hc3, zero_mul, zero_add,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -hα
        · simp only [FDCARule.globalTransition_three_one, hc0, hc1, hc3, hc4, zero_mul, add_zero,
            zero_add, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
          linear_combination -hu2
        · simp only [FDCARule.globalTransition_three_two, hc1, hc4, zero_mul, zero_add,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hmid := congrFun (h3.injective hgt) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hmid
      exact zero_ne_one hmid
    · push Not at hc6
      let q : ZMod p := r.c5 * r.c5 * (r.c2 * r.c2)⁻¹
      have hq : r.c2 * r.c2 * q = r.c5 * r.c5 := by
        dsimp [q]
        have hne : r.c2 * r.c2 ≠ 0 := mul_ne_zero hc2 hc2
        field_simp [hne]
      let u : Fin 4 → ZMod p := ![1, 0, 0, q]
      let v : Fin 4 → ZMod p := ![1, -r.c2, r.c5, q]
      have hgt : r.globalTransition 4 u = r.globalTransition 4 v := by
        funext i
        rw [r.globalTransition_apply, r.globalTransition_apply,
          r.localRule_of_c2_c5 hc0 hc1 hc3 hc4 hc6, r.localRule_of_c2_c5 hc0 hc1 hc3 hc4 hc6]
        fin_cases i
        · rw [leftNeighbor_of_zero u rfl, leftNeighbor_of_zero v rfl]
          dsimp only [u, v]
          norm_num
        · rw [leftNeighbor_of_pos u (by decide), leftNeighbor_of_pos v (by decide),
            rightNeighbor_of_lt u (by decide), rightNeighbor_of_lt v (by decide)]
          dsimp only [u, v]
          norm_num
          ring
        · rw [leftNeighbor_of_pos u (by decide), leftNeighbor_of_pos v (by decide),
            rightNeighbor_of_lt u (by decide), rightNeighbor_of_lt v (by decide)]
          dsimp only [u, v]
          norm_num
          linear_combination -hq
        · rw [rightNeighbor_of_not_lt u (by decide), rightNeighbor_of_not_lt v (by decide)]
          dsimp only [u, v]
          norm_num
      have h2eq := congrFun (h4.injective hgt) 2
      simp only [u, v, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2eq
      exact hc5 h2eq.symm

/-- Over a prime field `ZMod p`, reversibility for all lattice sizes forces `c4 * c6 = 0`. -/
theorem prime_c4_mul_c6_eq_zero {p : ℕ} [Fact p.Prime] {r : FDCARule p}
    (hr : r.IsReversible) : r.c4 * r.c6 = 0 := by
  have hc5 : r.c5 ≠ 0 := prime_c5_ne_zero (hr.at 1)
  have hc1 : r.c1 = 0 := prime_c1_eq_zero (hr.at 2)
  have hc3 : r.c3 = 0 := prime_c3_eq_zero (hr.at 2)
  have hc0 : r.c0 = 0 := prime_c0_eq_zero (hr.at 1) (hr.at 2) (hr.at 3)
  have hc2 : r.c2 = 0 := prime_c2_eq_zero (hr.at 1) (hr.at 2) (hr.at 3) (hr.at 4)
  have hlin : r.IsLinear := (r.isLinear_iff).mpr ⟨hc0, hc1, hc2, hc3⟩
  by_contra h46
  have hc4 : r.c4 ≠ 0 := left_ne_zero_of_mul h46
  have hc6 : r.c6 ≠ 0 := right_ne_zero_of_mul h46
  let F : ZMod p × ZMod p → ZMod p × ZMod p :=
    fun ab ↦ (ab.2, -r.c6⁻¹ * (r.c4 * ab.1 + r.c5 * ab.2))
  have hFinj : Function.Injective F := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hF
    have hb : b₁ = b₂ := congrArg Prod.fst hF
    have h2 : -r.c6⁻¹ * (r.c4 * a₁ + r.c5 * b₁) = -r.c6⁻¹ * (r.c4 * a₂ + r.c5 * b₂) :=
      congrArg Prod.snd hF
    subst hb
    have h3 : r.c4 * a₁ + r.c5 * b₁ = r.c4 * a₂ + r.c5 * b₁ :=
      mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hc6)) h2
    have h4 : r.c4 * a₁ = r.c4 * a₂ := add_right_cancel h3
    exact Prod.ext (mul_left_cancel₀ hc4 h4) rfl
  rcases Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ F^[k] (0, 1)) with ⟨i, j, hij, heq⟩
  have hper : ∃ T : ℕ, 0 < T ∧ F^[T] (0, 1) = (0, 1) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      apply hFinj.iterate i
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq.symm
    · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
      apply hFinj.iterate j
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]
      exact heq
  rcases hper with ⟨T, hTpos, hFT⟩
  let s : ℕ → ZMod p := fun k ↦ (F^[k] (0, 1)).1
  have hs0 : s 0 = 0 := rfl
  have hs1 : s 1 = 1 := rfl
  have hs_snd : ∀ k, (F^[k] (0, 1)).2 = s (k + 1) := by
    intro k
    change (F^[k] (0, 1)).2 = (F^[k + 1] (0, 1)).1
    rw [Function.iterate_succ_apply']
  have hs_rec : ∀ k, r.c4 * s k + r.c5 * s (k + 1) + r.c6 * s (k + 2) = 0 := by
    intro k
    have hstep : s (k + 2) = -r.c6⁻¹ * (r.c4 * s k + r.c5 * s (k + 1)) := by
      rw [← hs_snd (k + 1), Function.iterate_succ_apply']
      dsimp [F]
      rw [hs_snd k]
    rw [hstep]
    field_simp [hc6]
    ring
  have hsT : s T = 0 := by
    dsimp [s]
    rw [hFT]
  have hT2 : 2 ≤ T := by
    rcases Nat.eq_or_lt_of_le hTpos with h1 | hgt
    · exfalso
      rw [← h1] at hsT
      exact one_ne_zero (hs1.symm.trans hsT)
    · exact hgt
  let n : ℕ := T - 1
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hT2
  let w : Fin n → ZMod p := fun k ↦ s (k.val + 1)
  have hgt : r.globalTransition n w = r.globalTransition n 0 := by
    funext i
    have hL : leftNeighbor w i = s i.val := by
      by_cases hi : 0 < i.val
      · rw [leftNeighbor_of_pos w hi]
        dsimp [w]
        congr 1
        omega
      · have hi0 : i.val = 0 := Nat.eq_zero_of_not_pos hi
        rw [leftNeighbor_of_zero w hi0, hi0, hs0]
    have hR : rightNeighbor w i = s (i.val + 2) := by
      by_cases hi : i.val + 1 < n
      · rw [rightNeighbor_of_lt w hi]
      · rw [rightNeighbor_of_not_lt w hi]
        have hiT : i.val + 2 = T := by omega
        rw [hiT, hsT]
    rw [r.globalTransition_apply, r.globalTransition_apply,
      r.localRule_of_isLinear hlin, r.localRule_of_isLinear hlin,
      hL, hR, leftNeighbor_zero_config, rightNeighbor_zero_config]
    simp only [Pi.zero_apply, mul_zero, add_zero, zero_add]
    have hrec := hs_rec i.val
    dsimp [w]
    linear_combination hrec
  have hw0 : w = 0 := (hr.at n).injective hgt
  have hw_first : w ⟨0, hn_pos⟩ = 0 := congrFun hw0 ⟨0, hn_pos⟩
  exact one_ne_zero (hs1.symm.trans hw_first)

/-! ### Lifting necessity from prime divisors to general $\mathbb{Z}_d$ -/

private lemma castHom_eq_zero_iff_prime_dvd {d p : ℕ} [NeZero d] (hp : p.Prime) (hpd : p ∣ d)
    (x : ZMod d) : ZMod.castHom hpd (ZMod p) x = 0 ↔ p ∣ x.val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  calc ZMod.castHom hpd (ZMod p) x = 0
      ↔ ZMod.castHom hpd (ZMod p) (x.val : ZMod d) = 0 := by rw [ZMod.natCast_zmod_val]
    _ ↔ (x.val : ZMod p) = 0 := by rw [map_natCast]
    _ ↔ p ∣ x.val := ZMod.natCast_eq_zero_iff x.val p

/-- **Lemma 1 (coprimality part)**: If an FDCA rule over $\mathbb{Z}_d$
($d \ge 1$) is reversible for all lattice sizes $n \in \mathbb{N}$, then $\gcd(c_5, d) = 1$. -/
theorem reversible_gcd_c5 {d : ℕ} [NeZero d] {r : FDCARule d} (hr : r.IsReversible) :
    Nat.gcd r.c5.val d = 1 := by
  by_contra hne
  let g := Nat.gcd r.c5.val d
  have hg_ne_one : g ≠ 1 := hne
  have hp : g.minFac.Prime := Nat.minFac_prime hg_ne_one
  have hpg : g.minFac ∣ g := Nat.minFac_dvd g
  have hpc5 : g.minFac ∣ r.c5.val := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpd : g.minFac ∣ d := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have : Fact g.minFac.Prime := ⟨hp⟩
  have hrevp : (r.map hpd).IsReversibleAt 1 := (hr.at 1).map
  have hne0 : (r.map hpd).c5 ≠ 0 := prime_c5_ne_zero hrevp
  exact hne0 ((castHom_eq_zero_iff_prime_dvd hp hpd r.c5).mpr hpc5)

/-- **Lemma 1**: If a $d$-state FDCA rule ($d \ge 2$) is reversible for all
lattice sizes $n \in \mathbb{N}$, then $\gcd(c_5, d) = 1$ and $c_5 \ne 0$ in $\mathbb{Z}_d$. -/
theorem lemma_c5 {d : ℕ} (hd : 2 ≤ d) {r : FDCARule d} (hr : r.IsReversible) :
    Nat.gcd r.c5.val d = 1 ∧ r.c5 ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  have hgcd : Nat.gcd r.c5.val d = 1 := reversible_gcd_c5 hr
  refine ⟨hgcd, ?_⟩
  intro hc5
  rw [hc5, ZMod.val_zero, Nat.gcd_zero_left] at hgcd
  omega

/-- **Lemma 2**: If an FDCA rule over $\mathbb{Z}_d$ ($d \ge 1$) is
reversible for all lattice sizes $n \in \mathbb{N}$, then $c_0, c_1, c_2, c_3 \equiv 0
\pmod{\mathrm{rad}(d)}$. -/
theorem lemma_c0_c1_c2_c3 {d : ℕ} [NeZero d] {r : FDCARule d} (hr : r.IsReversible) :
    radical d ∣ r.c0.val ∧ radical d ∣ r.c1.val ∧
      radical d ∣ r.c2.val ∧ radical d ∣ r.c3.val := by
  have hd : d ≠ 0 := NeZero.ne d
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [radical_dvd_iff_forall_prime_dvd hd]
    intro p hp hpd
    have : Fact p.Prime := ⟨hp⟩
    exact (castHom_eq_zero_iff_prime_dvd hp hpd r.c0).mp
      (prime_c0_eq_zero (hr.at 1).map (hr.at 2).map (hr.at 3).map)
  · rw [radical_dvd_iff_forall_prime_dvd hd]
    intro p hp hpd
    have : Fact p.Prime := ⟨hp⟩
    exact (castHom_eq_zero_iff_prime_dvd hp hpd r.c1).mp (prime_c1_eq_zero (hr.at 2).map)
  · rw [radical_dvd_iff_forall_prime_dvd hd]
    intro p hp hpd
    have : Fact p.Prime := ⟨hp⟩
    exact (castHom_eq_zero_iff_prime_dvd hp hpd r.c2).mp
      (prime_c2_eq_zero (hr.at 1).map (hr.at 2).map (hr.at 3).map (hr.at 4).map)
  · rw [radical_dvd_iff_forall_prime_dvd hd]
    intro p hp hpd
    have : Fact p.Prime := ⟨hp⟩
    exact (castHom_eq_zero_iff_prime_dvd hp hpd r.c3).mp (prime_c3_eq_zero (hr.at 2).map)

/-- **Lemma 3**: If an FDCA rule over $\mathbb{Z}_d$ ($d \ge 1$) is
reversible for all lattice sizes $n \in \mathbb{N}$, then
$c_4 \cdot c_6 \equiv 0 \pmod{\mathrm{rad}(d)}$. -/
theorem lemma_c4_c6 {d : ℕ} [NeZero d] {r : FDCARule d} (hr : r.IsReversible) :
    radical d ∣ r.c4.val * r.c6.val := by
  have hd : d ≠ 0 := NeZero.ne d
  rw [← radical_dvd_mul_val_iff, radical_dvd_iff_forall_prime_dvd hd]
  intro p hp hpd
  have : Fact p.Prime := ⟨hp⟩
  rw [← castHom_eq_zero_iff_prime_dvd hp hpd (r.c4 * r.c6), map_mul]
  exact prime_c4_mul_c6_eq_zero hr.map

/-- Combined necessity direction of Theorem 1: every reversible FDCA rule over $\mathbb{Z}_d$
($d \ge 1$) satisfies all three algebraic reversibility conditions. -/
theorem satisfiesReversibilityConditions_of_isReversible {d : ℕ} [NeZero d] {r : FDCARule d}
    (hr : r.IsReversible) : r.SatisfiesReversibilityConditions := by
  rcases lemma_c0_c1_c2_c3 hr with ⟨hc0, hc1, hc2, hc3⟩
  exact (r.satisfiesReversibilityConditions_iff).mpr
    ⟨reversible_gcd_c5 hr, hc0, hc1, hc2, hc3, lemma_c4_c6 hr⟩

end Papers.arxiv_2603_05253
