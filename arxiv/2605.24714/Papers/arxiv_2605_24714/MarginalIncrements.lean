module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zanni, Mohamad Assaad, Touraj
   Soleymani, "Age of Information Optimization for Status Updates in Integrated Sensing and
   Communication Systems", arXiv:2605.24714 (v1), https://arxiv.org/abs/2605.24714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24714.BellmanOperators

/-!
# Marginal Value Increments, Diagonal Recursion, and Increment Bounds (Lemmas 4–8)

This module formalizes Section 3.2.1 ("Marginal Value Increments") and Appendices A–E of the
single process-monitor analysis: the horizontal, diagonal, and vertical one-step increments
`A(b)`, `B(b)`, and `C(m, b)` of the optimal value function `V^*`, their sign and antitonicity
properties inherited from `V^* ∈ ℱ`, the uniform horizontal lower bound (Lemma 4), the uniform
local upper bound (Lemma 5), optimality of pure sensing on the diagonal (Lemma 6) and the
resulting diagonal recursion, the diagonal-to-horizontal gap bound (Lemma 7), and the vertical
increment bound `C(m, b) ≤ B(b + 1)` (Lemma 8).

## Main declarations

* `Papers.arxiv_2605_24714.horizIncA`, `Papers.arxiv_2605_24714.diagIncB`,
  `Papers.arxiv_2605_24714.vertIncC`: horizontal, diagonal, and vertical one-step increments
  `A(b)`, `B(b)`, and `C(m, b)` of `optVal p`.
* `Papers.arxiv_2605_24714.horizIncA_nonneg`, `Papers.arxiv_2605_24714.diagIncB_nonneg`,
  `Papers.arxiv_2605_24714.vertIncC_nonneg`,
  `Papers.arxiv_2605_24714.horizIncA_antitone`: nonnegativity and antitonicity from `V^* ∈ ℱ`.
* `Papers.arxiv_2605_24714.optVal_horizontal_lower_bound`,
  `Papers.arxiv_2605_24714.horizIncA_pos`: uniform horizontal lower bound (Lemma 4).
* `Papers.arxiv_2605_24714.optVal_local_upper_bound`, `Papers.arxiv_2605_24714.diagIncB_le`,
  `Papers.arxiv_2605_24714.horizIncA_le`, `Papers.arxiv_2605_24714.vertIncC_le`:
  uniform local upper bound `1 / (1 - γ)` on unit-step increments (Lemma 5).
* `Papers.arxiv_2605_24714.optQ_diagonal_le`, `Papers.arxiv_2605_24714.optPolicy_diagonal`,
  `Papers.arxiv_2605_24714.optVal_diagonal`,
  `Papers.arxiv_2605_24714.diagIncB_eq_recursion`: optimality of sensing on the diagonal
  (Lemma 6) and the diagonal recursion.
* `Papers.arxiv_2605_24714.diagIncB_sub_horizIncA_le`: upper bound on `B(b) - A(b)` (Lemma 7).
* `Papers.arxiv_2605_24714.vertIncCRaw`, `Papers.arxiv_2605_24714.supVertM`,
  `Papers.arxiv_2605_24714.vertIncC_le_diagIncB`: vertical increment bound `C(m, b) ≤ B(b + 1)`
  (Lemma 8).

## Source correspondence

* `Journal.tex` (`arXiv:2605.24714v1`):
  * Section 3.2.1, eqs. (8)–(10): `horizIncA`, `diagIncB`, `vertIncC`.
  * Lemma 4 (`\label{lemma:Vstar-horizontal-lower-bound}`, Appendix A):
    `optVal_horizontal_lower_bound`.
  * Lemma 5 (`\label{lemma:Vstar-local-upper-bound}`, Appendix B): `optVal_local_upper_bound`.
  * Lemma 6 (`\label{lemma:ordered-cost-diagonal-zero}`, Appendix C): `optQ_diagonal_le`,
    `optPolicy_diagonal`, `optVal_diagonal`.
  * Eq. (`\eqref{eq:ordered-cost-diagonal-recursion}`): `diagIncB_eq_recursion`.
  * Lemma 7 (`\label{lemma:ordered-cost-diagonal-gap}`, Appendix D):
    `diagIncB_sub_horizIncA_le`.
  * Lemma 8 (`\label{lemma:ordered-cost-vertical-bound}`, Appendix E): `vertIncC_le_diagIncB`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2605_24714

/-! ### Private Transition Helpers on Explicit Coordinate States -/

private lemma succState_mkState_sense (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    succState (ReachableState.mkState m b hb hbm) .sense =
      ReachableState.mkState (m + 1) 1 le_rfl (by omega) := by
  ext <;> rfl

private lemma succState_mkState_comm (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    succState (ReachableState.mkState m b hb hbm) .comm =
      ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl := by
  ext <;> rfl

private lemma succState_mkState_joint (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    succState (ReachableState.mkState m b hb hbm) .joint =
      ReachableState.mkState (b + 1) 1 le_rfl (by omega) := by
  ext <;> rfl

private lemma failState_mkState (m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    failState (ReachableState.mkState m b hb hbm) =
      ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega) := by
  ext <;> rfl

/-! ### Marginal Value Increments `A`, `B`, `C` and Class-`ℱ` Consequences -/

/-- Horizontal one-step increment `A(b) = V^*(b + 2, 1) - V^*(b + 1, 1)` of `optVal p`. -/
noncomputable def horizIncA (p : ISACParams) (b : ℕ) : ℝ :=
  optVal p (ReachableState.mkState (b + 2) 1 le_rfl (by omega)) -
    optVal p (ReachableState.mkState (b + 1) 1 le_rfl (by omega))

/-- Equational unfolding of `horizIncA`. -/
theorem horizIncA_def (p : ISACParams) (b : ℕ) :
    horizIncA p b =
      optVal p (ReachableState.mkState (b + 2) 1 le_rfl (by omega)) -
        optVal p (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) := rfl

@[simp, grind =]
theorem horizIncA_apply (p : ISACParams) (b : ℕ) :
    horizIncA p b =
      optVal p (ReachableState.mkState (b + 2) 1 le_rfl (by omega)) -
        optVal p (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) := rfl

/-- Diagonal one-step increment `B(b) = V^*(b + 1, b + 1) - V^*(b, b)` for `1 ≤ b`. -/
noncomputable def diagIncB (p : ISACParams) (b : ℕ) (hb : 1 ≤ b) : ℝ :=
  optVal p (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) -
    optVal p (ReachableState.mkState b b hb le_rfl)

/-- Equational unfolding of `diagIncB`. -/
theorem diagIncB_def (p : ISACParams) (b : ℕ) (hb : 1 ≤ b) :
    diagIncB p b hb =
      optVal p (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) -
        optVal p (ReachableState.mkState b b hb le_rfl) := rfl

@[simp, grind =]
theorem diagIncB_apply (p : ISACParams) (b : ℕ) (hb : 1 ≤ b) :
    diagIncB p b hb =
      optVal p (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) -
        optVal p (ReachableState.mkState b b hb le_rfl) := rfl

/-- Vertical one-step increment `C(m, b) = V^*(m + 1, b + 2) - V^*(m + 1, b + 1)`
for `1 ≤ b` and `b + 1 ≤ m`. -/
noncomputable def vertIncC (p : ISACParams) (m b : ℕ) (hb : 1 ≤ b) (hbm : b + 1 ≤ m) : ℝ :=
  optVal p (ReachableState.mkState (m + 1) (b + 2) (by omega) (by omega)) -
    optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))

/-- Equational unfolding of `vertIncC`. -/
theorem vertIncC_def (p : ISACParams) (m b : ℕ) (hb : 1 ≤ b) (hbm : b + 1 ≤ m) :
    vertIncC p m b hb hbm =
      optVal p (ReachableState.mkState (m + 1) (b + 2) (by omega) (by omega)) -
        optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega)) := rfl

@[simp, grind =]
theorem vertIncC_apply (p : ISACParams) (m b : ℕ) (hb : 1 ≤ b) (hbm : b + 1 ≤ m) :
    vertIncC p m b hb hbm =
      optVal p (ReachableState.mkState (m + 1) (b + 2) (by omega) (by omega)) -
        optVal p (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega)) := rfl

/-- Nonnegativity of `horizIncA p b` from coordinatewise monotonicity of `optVal p`. -/
theorem horizIncA_nonneg {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) :
    0 ≤ horizIncA p b := by
  rw [horizIncA_apply, sub_nonneg]
  exact (optVal_inClassF hp).1 (ReachableState.le_def.mpr ⟨by simp, le_rfl⟩)

/-- Nonnegativity of `diagIncB p b hb` from coordinatewise monotonicity of `optVal p`. -/
theorem diagIncB_nonneg {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) (hb : 1 ≤ b) :
    0 ≤ diagIncB p b hb := by
  rw [diagIncB_apply, sub_nonneg]
  exact (optVal_inClassF hp).1 (ReachableState.le_def.mpr ⟨by simp, by simp⟩)

/-- Nonnegativity of `vertIncC p m b hb hbm` from coordinatewise monotonicity of `optVal p`. -/
theorem vertIncC_nonneg {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) (hb : 1 ≤ b)
    (hbm : b + 1 ≤ m) :
    0 ≤ vertIncC p m b hb hbm := by
  rw [vertIncC_apply, sub_nonneg]
  exact (optVal_inClassF hp).1 (ReachableState.le_def.mpr ⟨le_rfl, by simp⟩)

/-- Antitonicity of `horizIncA p`: `b₁ ≤ b₂ → horizIncA p b₂ ≤ horizIncA p b₁`,
from rowwise discrete concavity of `optVal p` (Lemma 3). -/
theorem horizIncA_antitone {p : ISACParams} (hp : IsOrderedISAC p) {b₁ b₂ : ℕ} (h12 : b₁ ≤ b₂) :
    horizIncA p b₂ ≤ horizIncA p b₁ := by
  simpa only [horizIncA_apply] using
    (optVal_inClassF hp).2.diff_antitone le_rfl (by omega) (Nat.add_le_add_right h12 1)

/-! ### Uniform Horizontal Lower Bound (Lemma 4) -/

/-- Lemma 4 (`\label{lemma:Vstar-horizontal-lower-bound}`,
`\eqref{eq:Vstar-horizontal-lower-bound}`): every horizontal one-step increment of `optVal p`
satisfies `1 / (1 - γ + γ * lam₁) ≤ V^*(m + 1, b) - V^*(m, b)` for `1 ≤ b ≤ m`. -/
theorem optVal_horizontal_lower_bound {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ)
    (hb : 1 ≤ b) (hbm : b ≤ m) :
    1 / (1 - p.γ + p.γ * p.lam₁) ≤
      optVal p (ReachableState.mkState (m + 1) b hb (by omega)) -
        optVal p (ReachableState.mkState m b hb hbm) := by
  let ρ := canonicalRho p
  have hρ : 1 < ρ := one_lt_canonicalRho hp
  have hγρ : p.γ * ρ < 1 := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  let V0 : ProbabilityTheory.WeightedSupFun ReachableState (aoiWeight ρ) := 0
  let Vseq : ℕ → ReachableState → ℝ := fun n x ↦
    ((bellmanWeightedOp p hp ρ hρ)^[n] V0) x
  let r : ℝ := p.γ * (1 - p.lam₁)
  let L : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, r ^ k
  have hr0 : 0 ≤ r := mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₁_lt_one.le)
  have hr1 : r < 1 := by
    have h1lam : 1 - p.lam₁ < 1 := sub_lt_self 1 hp.lam₁_pos
    calc
      p.γ * (1 - p.lam₁) < p.γ * 1 := mul_lt_mul_of_pos_left h1lam hp.γ_pos
      _ = p.γ := mul_one p.γ
      _ < 1 := hp.γ_lt_one
  have hL_nn : ∀ n : ℕ, 0 ≤ L n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ pow_nonneg hr0 k
  have hL_succ : ∀ n : ℕ, L (n + 1) = 1 + r * L n := fun n ↦ by
    dsimp only [L]
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n, r * r ^ k = ∑ k ∈ Finset.range n, r ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ (pow_succ' r k).symm
    rw [hsum]
    ring
  have hiter : ∀ (n m b : ℕ) (hb : 1 ≤ b) (hbm : b ≤ m),
      L n ≤ Vseq n (ReachableState.mkState (m + 1) b hb (by omega)) -
        Vseq n (ReachableState.mkState m b hb hbm) := by
    intro n
    induction n with
    | zero =>
      intro m b hb hbm
      dsimp only [L, Vseq, V0]
      simp
    | succ n ih =>
      intro m b hb hbm
      let s := ReachableState.mkState m b hb hbm
      let s' := ReachableState.mkState (m + 1) b hb (by omega)
      have hstep : ∀ x : ReachableState, Vseq (n + 1) x = bellmanFun p (Vseq n) x := fun x ↦ by
        dsimp only [Vseq]
        rw [Function.iterate_succ_apply', bellmanWeightedOp_apply]
      rw [hstep s', hstep s, hL_succ n]
      obtain ⟨u, hu⟩ := exists_eq_bellmanFun p (Vseq n) s'
      have hle : bellmanFun p (Vseq n) s ≤ bellmanQ p (Vseq n) s u :=
        bellmanFun_le p (Vseq n) s u
      have hdiff_ge : bellmanQ p (Vseq n) s' u - bellmanQ p (Vseq n) s u ≤
          bellmanFun p (Vseq n) s' - bellmanFun p (Vseq n) s := by
        linarith
      refine le_trans ?_ hdiff_ge
      have hih1 : L n ≤ Vseq n (ReachableState.mkState (m + 2) 1 le_rfl (by omega)) -
          Vseq n (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) := by
        simpa only [Nat.add_assoc] using ih (m + 1) 1 le_rfl (by omega)
      have hihb : L n ≤ Vseq n (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)) -
          Vseq n (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega)) := by
        simpa only [Nat.add_assoc] using ih (m + 1) (b + 1) (by omega) (by omega)
      have hγ : 0 ≤ p.γ := hp.γ_pos.le
      have hLn : 0 ≤ L n := hL_nn n
      cases u
      · rw [bellmanQ_sense, bellmanQ_sense, succState_mkState_sense, succState_mkState_sense,
          failState_mkState, failState_mkState]
        simp only [s, s', ReachableState.αm_mkState, Nat.cast_add, Nat.cast_one]
        set d1 := Vseq n (ReachableState.mkState (m + 2) 1 le_rfl (by omega)) -
          Vseq n (ReachableState.mkState (m + 1) 1 le_rfl (by omega))
        set d2 := Vseq n (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)) -
          Vseq n (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))
        have hlam0 : 0 ≤ p.lam₀ := hp.lam₀_pos.le
        have h1lam0 : 0 ≤ 1 - p.lam₀ := sub_nonneg.mpr hp.lam₀_lt_one.le
        have hcomb : L n ≤ p.lam₀ * d1 + (1 - p.lam₀) * d2 := by nlinarith
        have hr_le : r ≤ p.γ := mul_le_of_le_one_right hγ (by linarith [hp.lam₁_pos])
        have hmul1 : r * L n ≤ p.γ * L n := mul_le_mul_of_nonneg_right hr_le hLn
        have hmul2 : p.γ * L n ≤ p.γ * (p.lam₀ * d1 + (1 - p.lam₀) * d2) :=
          mul_le_mul_of_nonneg_left hcomb hγ
        have hdiff :
            ((m : ℝ) + 1 + p.c₀ + p.γ * (p.lam₀ *
              Vseq n (ReachableState.mkState (m + 2) 1 le_rfl (by omega)) +
              (1 - p.lam₀) *
                Vseq n (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)))) -
            ((m : ℝ) + p.c₀ + p.γ * (p.lam₀ *
              Vseq n (ReachableState.mkState (m + 1) 1 le_rfl (by omega)) +
              (1 - p.lam₀) *
                Vseq n (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega)))) =
              1 + p.γ * (p.lam₀ * d1 + (1 - p.lam₀) * d2) := by
          dsimp only [d1, d2]
          ring
        linarith
      · rw [bellmanQ_comm, bellmanQ_comm, succState_mkState_comm, succState_mkState_comm,
          failState_mkState, failState_mkState]
        simp only [s, s', ReachableState.αm_mkState, Nat.cast_add, Nat.cast_one]
        set d2 := Vseq n (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)) -
          Vseq n (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))
        have hdiff :
            ((m : ℝ) + 1 + p.c₁ + p.γ * (p.lam₁ *
              Vseq n (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) +
              (1 - p.lam₁) *
                Vseq n (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)))) -
            ((m : ℝ) + p.c₁ + p.γ * (p.lam₁ *
              Vseq n (ReachableState.mkState (b + 1) (b + 1) (by omega) le_rfl) +
              (1 - p.lam₁) *
                Vseq n (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega)))) =
              1 + r * d2 := by
          dsimp only [r, d2]
          ring
        have hmul : r * L n ≤ r * d2 := mul_le_mul_of_nonneg_left hihb hr0
        linarith
      · rw [bellmanQ_joint, bellmanQ_joint, succState_mkState_joint, succState_mkState_joint,
          failState_mkState, failState_mkState]
        simp only [s, s', ReachableState.αm_mkState, Nat.cast_add, Nat.cast_one]
        set d2 := Vseq n (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)) -
          Vseq n (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega))
        have hdiff :
            ((m : ℝ) + 1 + p.c₂ + p.γ * (p.lam₂ *
              Vseq n (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) +
              (1 - p.lam₂) *
                Vseq n (ReachableState.mkState (m + 2) (b + 1) (by omega) (by omega)))) -
            ((m : ℝ) + p.c₂ + p.γ * (p.lam₂ *
              Vseq n (ReachableState.mkState (b + 1) 1 le_rfl (by omega)) +
              (1 - p.lam₂) *
                Vseq n (ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega)))) =
              1 + p.γ * (1 - p.lam₂) * d2 := by
          dsimp only [d2]
          ring
        have h1lam2 : 0 ≤ 1 - p.lam₂ := sub_nonneg.mpr hp.lam₂_lt_one.le
        have hle_lam : r ≤ p.γ * (1 - p.lam₂) :=
          mul_le_mul_of_nonneg_left (by linarith [hp.lam₂_le_lam₁]) hγ
        have hmul : r * L n ≤ p.γ * (1 - p.lam₂) * d2 :=
          mul_le_mul hle_lam hihb hLn (mul_nonneg hγ h1lam2)
        linarith
  have htend_V : Tendsto (fun n : ℕ ↦
      Vseq n (ReachableState.mkState (m + 1) b hb (by omega)) -
        Vseq n (ReachableState.mkState m b hb hbm)) atTop
      (𝓝 (optVal p (ReachableState.mkState (m + 1) b hb (by omega)) -
        optVal p (ReachableState.mkState m b hb hbm))) :=
    (tendsto_bellmanIterate_optVal hp hρ hγρ V0 _).sub
      (tendsto_bellmanIterate_optVal hp hρ hγρ V0 _)
  have htend_L : Tendsto L atTop (𝓝 (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat
  have hlim_eq : (1 - r)⁻¹ = 1 / (1 - p.γ + p.γ * p.lam₁) := by
    rw [inv_eq_one_div]
    dsimp only [r]
    ring_nf
  rw [← hlim_eq]
  exact le_of_tendsto_of_tendsto htend_L htend_V
    (Eventually.of_forall fun n ↦ hiter n m b hb hbm)

/-- Strict positivity `0 < horizIncA p b` for every `b : ℕ`. -/
theorem horizIncA_pos {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) :
    0 < horizIncA p b := by
  have hden : 0 < 1 - p.γ + p.γ * p.lam₁ :=
    add_pos hp.one_sub_γ_pos (mul_pos hp.γ_pos hp.lam₁_pos)
  have hpos : 0 < 1 / (1 - p.γ + p.γ * p.lam₁) := div_pos zero_lt_one hden
  have hlb := optVal_horizontal_lower_bound hp (b + 1) 1 le_rfl (by omega)
  rw [← horizIncA_apply] at hlb
  exact hpos.trans_le hlb

/-! ### Uniform Local Upper Bound (Lemma 5) -/

/-- Lemma 5 (`\label{lemma:Vstar-local-upper-bound}`, `\eqref{eq:Vstar-local-upper-bound}`):
for any `s, t ∈ 𝒮` with `0 ≤ t.αm - s.αm ≤ 1` and `0 ≤ t.αb - s.αb ≤ 1`,
`0 ≤ V^*(t) - V^*(s) ≤ 1 / (1 - γ)`. -/
theorem optVal_local_upper_bound {p : ISACParams} (hp : IsOrderedISAC p) {s t : ReachableState}
    (hm0 : s.αm ≤ t.αm) (hm1 : t.αm ≤ s.αm + 1) (hb0 : s.αb ≤ t.αb) (hb1 : t.αb ≤ s.αb + 1) :
    0 ≤ optVal p t - optVal p s ∧ optVal p t - optVal p s ≤ 1 / (1 - p.γ) := by
  refine ⟨sub_nonneg.mpr ((optVal_inClassF hp).1 (ReachableState.le_def.mpr ⟨hm0, hb0⟩)), ?_⟩
  let ρ := canonicalRho p
  have hρ : 1 < ρ := one_lt_canonicalRho hp
  have hγρ : p.γ * ρ < 1 := γ_mul_canonicalRho_lt_one hp
  let _ : IsPosWeight (aoiWeight ρ) := isPosWeight_aoiWeight (zero_lt_one.trans hρ)
  let V0 : ProbabilityTheory.WeightedSupFun ReachableState (aoiWeight ρ) := 0
  let Vseq : ℕ → ReachableState → ℝ := fun n x ↦
    ((bellmanWeightedOp p hp ρ hρ)^[n] V0) x
  let U : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, p.γ ^ k
  have hU_nn : ∀ n : ℕ, 0 ≤ U n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ pow_nonneg hp.γ_pos.le k
  have hU_succ : ∀ n : ℕ, U (n + 1) = 1 + p.γ * U n := fun n ↦ by
    dsimp only [U]
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n, p.γ * p.γ ^ k = ∑ k ∈ Finset.range n, p.γ ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ (pow_succ' p.γ k).symm
    rw [hsum]
    ring
  have hiter : ∀ (n : ℕ) {x y : ReachableState},
      x.αm ≤ y.αm → y.αm ≤ x.αm + 1 → x.αb ≤ y.αb → y.αb ≤ x.αb + 1 →
      Vseq n y - Vseq n x ≤ U n := by
    intro n
    induction n with
    | zero =>
      intro x y _ _ _ _
      dsimp only [U, Vseq, V0]
      simp
    | succ n ih =>
      intro x y hxm0 hxm1 hxb0 hxb1
      have hstep : ∀ z : ReachableState, Vseq (n + 1) z = bellmanFun p (Vseq n) z := fun z ↦ by
        dsimp only [Vseq]
        rw [Function.iterate_succ_apply', bellmanWeightedOp_apply]
      rw [hstep y, hstep x, hU_succ n]
      obtain ⟨u, hu⟩ := exists_eq_bellmanFun p (Vseq n) x
      have hle : bellmanFun p (Vseq n) y ≤ bellmanQ p (Vseq n) y u :=
        bellmanFun_le p (Vseq n) y u
      have hdiff_le : bellmanFun p (Vseq n) y - bellmanFun p (Vseq n) x ≤
          bellmanQ p (Vseq n) y u - bellmanQ p (Vseq n) x u := by
        linarith
      refine hdiff_le.trans ?_
      have hsucc : Vseq n (succState y u) - Vseq n (succState x u) ≤ U n := by
        cases u
        · exact ih (by simpa using hxm0) (by simpa using hxm1) (by simp) (by simp)
        · exact ih (by simpa using hxb0) (by simpa using hxb1)
            (by simpa using hxb0) (by simpa using hxb1)
        · exact ih (by simpa using hxb0) (by simpa using hxb1) (by simp) (by simp)
      have hfail : Vseq n (failState y) - Vseq n (failState x) ≤ U n :=
        ih (by simpa using hxm0) (by simpa using hxm1)
          (by simpa using hxb0) (by simpa using hxb1)
      have hcost : stageCost p y u - stageCost p x u ≤ 1 := by
        rw [stageCost_apply, stageCost_apply]
        have hym : (y.αm : ℝ) ≤ (x.αm : ℝ) + 1 := by exact_mod_cast hxm1
        linarith
      have hQdiff : bellmanQ p (Vseq n) y u - bellmanQ p (Vseq n) x u =
          (stageCost p y u - stageCost p x u) +
            p.γ * (p.actionProb u * (Vseq n (succState y u) - Vseq n (succState x u)) +
              (1 - p.actionProb u) * (Vseq n (failState y) - Vseq n (failState x))) := by
        simp only [bellmanQ_apply]
        ring
      have hprob0 : 0 ≤ p.actionProb u := hp.actionProb_nonneg u
      have hprob1 : 0 ≤ 1 - p.actionProb u := hp.one_sub_actionProb_nonneg u
      have hγ : 0 ≤ p.γ := hp.γ_pos.le
      have hcomb :
          p.actionProb u * (Vseq n (succState y u) - Vseq n (succState x u)) +
            (1 - p.actionProb u) * (Vseq n (failState y) - Vseq n (failState x)) ≤ U n := by
        have h1 := add_le_add (mul_le_mul_of_nonneg_left hsucc hprob0)
          (mul_le_mul_of_nonneg_left hfail hprob1)
        have h2 : p.actionProb u * U n + (1 - p.actionProb u) * U n = U n := by ring
        exact h1.trans_eq h2
      have hγmul := mul_le_mul_of_nonneg_left hcomb hγ
      rw [hQdiff]
      linarith
  have htend_V : Tendsto (fun n : ℕ ↦ Vseq n t - Vseq n s) atTop (𝓝 (optVal p t - optVal p s)) :=
    (tendsto_bellmanIterate_optVal hp hρ hγρ V0 t).sub
      (tendsto_bellmanIterate_optVal hp hρ hγρ V0 s)
  have htend_U : Tendsto U atTop (𝓝 (1 - p.γ)⁻¹) :=
    (hasSum_geometric_of_lt_one hp.γ_pos.le hp.γ_lt_one).tendsto_sum_nat
  rw [← inv_eq_one_div]
  exact le_of_tendsto_of_tendsto htend_V htend_U
    (Eventually.of_forall fun n ↦ hiter n hm0 hm1 hb0 hb1)

/-- Uniform upper bound `diagIncB p b hb ≤ 1 / (1 - p.γ)`. -/
theorem diagIncB_le {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) (hb : 1 ≤ b) :
    diagIncB p b hb ≤ 1 / (1 - p.γ) := by
  rw [diagIncB_apply]
  exact (optVal_local_upper_bound hp (by simp) (by simp) (by simp) (by simp)).2

/-- Uniform upper bound `horizIncA p b ≤ 1 / (1 - p.γ)`. -/
theorem horizIncA_le {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) :
    horizIncA p b ≤ 1 / (1 - p.γ) := by
  rw [horizIncA_apply]
  exact (optVal_local_upper_bound hp (by simp) (by simp) (by simp) (by simp)).2

/-- Uniform upper bound `vertIncC p m b hb hbm ≤ 1 / (1 - p.γ)`. -/
theorem vertIncC_le {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) (hb : 1 ≤ b)
    (hbm : b + 1 ≤ m) :
    vertIncC p m b hb hbm ≤ 1 / (1 - p.γ) := by
  rw [vertIncC_apply]
  exact (optVal_local_upper_bound hp (by simp) (by simp) (by simp) (by simp)).2

/-! ### Diagonal Optimality and Recursion (Lemma 6 and eq. (16)) -/

/-- Lemma 6: on every diagonal state `(a, a)` with
`1 ≤ a`, sensing achieves the minimum action-value among all three modes. -/
theorem optQ_diagonal_le {p : ISACParams} (hp : IsOrderedISAC p) (a : ℕ) (ha : 1 ≤ a) :
    let s := ReachableState.mkState a a ha le_rfl
    optQ p s .sense ≤ optQ p s .comm ∧ optQ p s .sense ≤ optQ p s .joint := by
  dsimp only
  let s := ReachableState.mkState a a ha le_rfl
  let s₁ := ReachableState.mkState (a + 1) 1 le_rfl (by omega)
  let s₂ := ReachableState.mkState (a + 1) (a + 1) (by omega) le_rfl
  have hs12 : optVal p s₁ ≤ optVal p s₂ :=
    (optVal_inClassF hp).1 (ReachableState.le_def.mpr ⟨le_rfl, by simp [s₁, s₂]⟩)
  have hsucc0 : succState s .sense = s₁ := by ext <;> rfl
  have hsucc1 : succState s .comm = s₂ := by ext <;> rfl
  have hsucc2 : succState s .joint = s₁ := by ext <;> rfl
  have hfail : failState s = s₂ := by ext <;> rfl
  rw [optQ_sense, optQ_comm, optQ_joint, hsucc0, hsucc1, hsucc2, hfail]
  have hc01 : p.c₀ ≤ p.c₁ := hp.c₀_le_c₁
  have hc02 : p.c₀ ≤ p.c₂ := hp.c₀_le_c₂
  have hVdiff : 0 ≤ optVal p s₂ - optVal p s₁ := sub_nonneg.mpr hs12
  have hterm01 : 0 ≤ p.γ * p.lam₀ * (optVal p s₂ - optVal p s₁) :=
    mul_nonneg (mul_nonneg hp.γ_pos.le hp.lam₀_pos.le) hVdiff
  have hterm02 : 0 ≤ p.γ * (p.lam₀ - p.lam₂) * (optVal p s₂ - optVal p s₁) :=
    mul_nonneg (mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₂_le_lam₀)) hVdiff
  have hdiff01 :
      ((s.αm : ℝ) + p.c₀ + p.γ * (p.lam₀ * optVal p s₁ + (1 - p.lam₀) * optVal p s₂)) -
        ((s.αm : ℝ) + p.c₁ + p.γ * (p.lam₁ * optVal p s₂ + (1 - p.lam₁) * optVal p s₂)) =
        (p.c₀ - p.c₁) - p.γ * p.lam₀ * (optVal p s₂ - optVal p s₁) := by
    ring
  have hdiff02 :
      ((s.αm : ℝ) + p.c₀ + p.γ * (p.lam₀ * optVal p s₁ + (1 - p.lam₀) * optVal p s₂)) -
        ((s.αm : ℝ) + p.c₂ + p.γ * (p.lam₂ * optVal p s₁ + (1 - p.lam₂) * optVal p s₂)) =
        (p.c₀ - p.c₂) - p.γ * (p.lam₀ - p.lam₂) * (optVal p s₂ - optVal p s₁) := by
    ring
  exact ⟨by linarith, by linarith⟩

/-- On every diagonal state `(a, a)` with `1 ≤ a`, the canonical greedy policy
selects `.sense`. -/
theorem optPolicy_diagonal {p : ISACParams} (hp : IsOrderedISAC p) (a : ℕ) (ha : 1 ≤ a) :
    optPolicy p (ReachableState.mkState a a ha le_rfl) = .sense :=
  (optPolicy_eq_sense_iff p _).mpr (optQ_diagonal_le hp a ha)

/-- On every diagonal state `(a, a)` with `1 ≤ a`, `V^*(a, a) = Q^*_0(a, a)`. -/
theorem optVal_diagonal {p : ISACParams} (hp : IsOrderedISAC p) (a : ℕ) (ha : 1 ≤ a) :
    optVal p (ReachableState.mkState a a ha le_rfl) =
      optQ p (ReachableState.mkState a a ha le_rfl) .sense := by
  rw [← optQ_optPolicy hp _, optPolicy_diagonal hp a ha]

/-- Diagonal recursion (`\eqref{eq:ordered-cost-diagonal-recursion}`):
`B(b) = 1 + γ * lam₀ * A(b) + γ * (1 - lam₀) * B(b + 1)` for `1 ≤ b`. -/
theorem diagIncB_eq_recursion {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) (hb : 1 ≤ b) :
    diagIncB p b hb =
      1 + p.γ * p.lam₀ * horizIncA p b + p.γ * (1 - p.lam₀) * diagIncB p (b + 1) (by omega) := by
  rw [diagIncB_apply, optVal_diagonal hp (b + 1) (by omega), optVal_diagonal hp b hb,
    optQ_sense, optQ_sense, succState_mkState_sense, succState_mkState_sense,
    failState_mkState, failState_mkState, horizIncA_apply, diagIncB_apply]
  simp only [ReachableState.αm_mkState, Nat.cast_add, Nat.cast_one]
  ring

/-! ### Diagonal-to-Horizontal Gap Bound (Lemma 7) -/

/-- Lemma 7 (`\label{lemma:ordered-cost-diagonal-gap}`, `\eqref{eq:ordered-cost-gap-bound}`):
for every `1 ≤ b`, `B(b) - A(b) ≤ (1 - (1 - γ) * A(b)) / (1 - γ + γ * lam₀) < 1 / (γ * lam₀)`. -/
theorem diagIncB_sub_horizIncA_le {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) (hb : 1 ≤ b) :
    diagIncB p b hb - horizIncA p b ≤
      (1 - (1 - p.γ) * horizIncA p b) / (1 - p.γ + p.γ * p.lam₀) ∧
      diagIncB p b hb - horizIncA p b < 1 / (p.γ * p.lam₀) := by
  let q : ℝ := p.γ * (1 - p.lam₀)
  have hq0 : 0 ≤ q := mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₀_lt_one.le)
  have hq1 : q < 1 := by
    have h1lam : 1 - p.lam₀ < 1 := sub_lt_self 1 hp.lam₀_pos
    calc
      p.γ * (1 - p.lam₀) < p.γ * 1 := mul_lt_mul_of_pos_left h1lam hp.γ_pos
      _ = p.γ := mul_one p.γ
      _ < 1 := hp.γ_lt_one
  have hrec_iter : ∀ n : ℕ,
      diagIncB p b hb =
        (∑ j ∈ Finset.range n, q ^ j * (1 + p.γ * p.lam₀ * horizIncA p (b + j))) +
          q ^ n * diagIncB p (b + n) (by omega) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, diagIncB_eq_recursion hp (b + n) (by omega)]
      have hpow : q ^ (n + 1) = q ^ n * q := pow_succ q n
      have hB_eq : diagIncB p (b + (n + 1)) (by omega) =
          diagIncB p (b + n + 1) (by omega) := by
        simp only [diagIncB_apply, Nat.add_assoc]
      rw [hB_eq, hpow]
      dsimp only [q]
      ring
  have hbound_n : ∀ n : ℕ,
      diagIncB p b hb ≤
        (1 + p.γ * p.lam₀ * horizIncA p b) * (∑ j ∈ Finset.range n, q ^ j) +
          q ^ n * (1 / (1 - p.γ)) := by
    intro n
    rw [hrec_iter n]
    have hsum_le : ∑ j ∈ Finset.range n, q ^ j * (1 + p.γ * p.lam₀ * horizIncA p (b + j)) ≤
        (1 + p.γ * p.lam₀ * horizIncA p b) * (∑ j ∈ Finset.range n, q ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hA : horizIncA p (b + j) ≤ horizIncA p b :=
        horizIncA_antitone hp (Nat.le_add_right b j)
      have hqj : 0 ≤ q ^ j := pow_nonneg hq0 j
      have hγlam0 : 0 ≤ p.γ * p.lam₀ := mul_nonneg hp.γ_pos.le hp.lam₀_pos.le
      calc
        q ^ j * (1 + p.γ * p.lam₀ * horizIncA p (b + j))
            ≤ q ^ j * (1 + p.γ * p.lam₀ * horizIncA p b) := by gcongr
        _ = (1 + p.γ * p.lam₀ * horizIncA p b) * q ^ j := mul_comm _ _
    have htail_le : q ^ n * diagIncB p (b + n) (by omega) ≤ q ^ n * (1 / (1 - p.γ)) :=
      mul_le_mul_of_nonneg_left (diagIncB_le hp (b + n) (by omega)) (pow_nonneg hq0 n)
    exact add_le_add hsum_le htail_le
  have htend_rhs : Tendsto (fun n : ℕ ↦
      (1 + p.γ * p.lam₀ * horizIncA p b) * (∑ j ∈ Finset.range n, q ^ j) +
        q ^ n * (1 / (1 - p.γ))) atTop
      (𝓝 ((1 + p.γ * p.lam₀ * horizIncA p b) * (1 - q)⁻¹ + 0 * (1 / (1 - p.γ)))) :=
    (tendsto_const_nhds.mul
      (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _)
  have hB_le : diagIncB p b hb ≤
      (1 + p.γ * p.lam₀ * horizIncA p b) / (1 - p.γ + p.γ * p.lam₀) := by
    have hle := ge_of_tendsto htend_rhs (Eventually.of_forall hbound_n)
    have hlim_eq : (1 + p.γ * p.lam₀ * horizIncA p b) * (1 - q)⁻¹ + 0 * (1 / (1 - p.γ)) =
        (1 + p.γ * p.lam₀ * horizIncA p b) / (1 - p.γ + p.γ * p.lam₀) := by
      rw [zero_mul, add_zero, ← div_eq_mul_inv]
      dsimp only [q]
      ring_nf
    exact hle.trans_eq hlim_eq
  have hden : 0 < 1 - p.γ + p.γ * p.lam₀ :=
    add_pos hp.one_sub_γ_pos (mul_pos hp.γ_pos hp.lam₀_pos)
  have hgap : diagIncB p b hb - horizIncA p b ≤
      (1 - (1 - p.γ) * horizIncA p b) / (1 - p.γ + p.γ * p.lam₀) := by
    have hid : (1 + p.γ * p.lam₀ * horizIncA p b) / (1 - p.γ + p.γ * p.lam₀) - horizIncA p b =
        (1 - (1 - p.γ) * horizIncA p b) / (1 - p.γ + p.γ * p.lam₀) := by
      field_simp [hden.ne']
      ring
    linarith
  refine ⟨hgap, ?_⟩
  have hAnn : 0 ≤ horizIncA p b := horizIncA_nonneg hp b
  have hnum : 1 - (1 - p.γ) * horizIncA p b ≤ 1 := by
    have hmul : 0 ≤ (1 - p.γ) * horizIncA p b := mul_nonneg hp.one_sub_γ_pos.le hAnn
    linarith
  have hfrac1 : (1 - (1 - p.γ) * horizIncA p b) / (1 - p.γ + p.γ * p.lam₀) ≤
      1 / (1 - p.γ + p.γ * p.lam₀) :=
    div_le_div_of_nonneg_right hnum hden.le
  have hγlam0 : 0 < p.γ * p.lam₀ := mul_pos hp.γ_pos hp.lam₀_pos
  have hden_lt : p.γ * p.lam₀ < 1 - p.γ + p.γ * p.lam₀ := by
    linarith [hp.one_sub_γ_pos]
  have hfrac2 : 1 / (1 - p.γ + p.γ * p.lam₀) < 1 / (p.γ * p.lam₀) :=
    one_div_lt_one_div_of_lt hγlam0 hden_lt
  exact hgap.trans_lt (hfrac1.trans_lt hfrac2)

/-! ### Vertical Increment Bound (Lemma 8) -/

/-- Totalized vertical one-step increment equal to `vertIncC p m b` when `1 ≤ b` and `b + 1 ≤ m`,
and `0` otherwise. -/
noncomputable def vertIncCRaw (p : ISACParams) (m b : ℕ) : ℝ :=
  if h : 1 ≤ b ∧ b + 1 ≤ m then vertIncC p m b h.1 h.2 else 0

/-- Equational unfolding of `vertIncCRaw`. -/
theorem vertIncCRaw_def (p : ISACParams) (m b : ℕ) :
    vertIncCRaw p m b = if h : 1 ≤ b ∧ b + 1 ≤ m then vertIncC p m b h.1 h.2 else 0 := rfl

/-- On the valid domain `1 ≤ b` and `b + 1 ≤ m`, `vertIncCRaw p m b` equals `vertIncC`. -/
theorem vertIncCRaw_eq_vertIncC {p : ISACParams} {m b : ℕ} (hb : 1 ≤ b) (hbm : b + 1 ≤ m) :
    vertIncCRaw p m b = vertIncC p m b hb hbm := by
  rw [vertIncCRaw_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hb, hbm⟩ h

/-- Nonnegativity of `vertIncCRaw p m b`. -/
theorem vertIncCRaw_nonneg {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) :
    0 ≤ vertIncCRaw p m b := by
  rw [vertIncCRaw_def]
  split_ifs with h
  · exact vertIncC_nonneg hp m b h.1 h.2
  · exact le_rfl

/-- Uniform upper bound `vertIncCRaw p m b ≤ 1 / (1 - p.γ)`. -/
theorem vertIncCRaw_le {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) :
    vertIncCRaw p m b ≤ 1 / (1 - p.γ) := by
  rw [vertIncCRaw_def]
  split_ifs with h
  · exact vertIncC_le hp m b h.1 h.2
  · exact div_nonneg zero_le_one hp.one_sub_γ_pos.le

private lemma bddAbove_vertIncCRaw {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦ vertIncCRaw p m b) :=
  ⟨1 / (1 - p.γ), by rintro _ ⟨m, rfl⟩; exact vertIncCRaw_le hp m b⟩

/-- Row-wise supremum `M(b) = sup_{m ≥ b + 1} C(m, b)` of the vertical one-step increments. -/
noncomputable def supVertM (p : ISACParams) (b : ℕ) : ℝ :=
  ⨆ m : ℕ, vertIncCRaw p m b

/-- Equational unfolding of `supVertM`. -/
theorem supVertM_def (p : ISACParams) (b : ℕ) :
    supVertM p b = ⨆ m : ℕ, vertIncCRaw p m b := rfl

/-- Nonnegativity `0 ≤ supVertM p b`. -/
theorem supVertM_nonneg {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) :
    0 ≤ supVertM p b :=
  (vertIncCRaw_nonneg hp 0 b).trans (le_ciSup (bddAbove_vertIncCRaw hp b) 0)

/-- Uniform upper bound `supVertM p b ≤ 1 / (1 - p.γ)`. -/
theorem supVertM_le {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ) :
    supVertM p b ≤ 1 / (1 - p.γ) :=
  ciSup_le fun m ↦ vertIncCRaw_le hp m b

private lemma vertIncC_le_supVertM {p : ISACParams} (hp : IsOrderedISAC p) {m b : ℕ}
    (hb : 1 ≤ b) (hbm : b + 1 ≤ m) :
    vertIncC p m b hb hbm ≤ supVertM p b := by
  rw [← vertIncCRaw_eq_vertIncC hb hbm]
  exact le_ciSup (bddAbove_vertIncCRaw hp b) m

private lemma supVertM_le_bellmanMax {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ)
    (hb : 1 ≤ b) :
    supVertM p b ≤
      max (p.γ * (1 - p.lam₀) * supVertM p (b + 1))
        (max (p.γ * p.lam₁ * diagIncB p (b + 2) (by omega) +
            p.γ * (1 - p.lam₁) * supVertM p (b + 1))
          (p.γ * p.lam₂ * horizIncA p (b + 1) +
            p.γ * (1 - p.lam₂) * supVertM p (b + 1))) := by
  have hM1 : 0 ≤ supVertM p (b + 1) := supVertM_nonneg hp (b + 1)
  have hRHS0 : 0 ≤ p.γ * (1 - p.lam₀) * supVertM p (b + 1) :=
    mul_nonneg (mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₀_lt_one.le)) hM1
  rw [supVertM_def]
  refine ciSup_le fun m ↦ ?_
  rw [vertIncCRaw_def]
  split_ifs with h
  · rcases h with ⟨hb', hbm⟩
    let s := ReachableState.mkState (m + 1) (b + 1) (by omega) (by omega)
    let t := ReachableState.mkState (m + 1) (b + 2) (by omega) (by omega)
    have hV_s : ∃ u : ISACAction, optVal p s = optQ p s u := by
      rw [← bellmanFun_optVal hp s]
      exact exists_eq_bellmanFun p (optVal p) s
    obtain ⟨u, hu⟩ := hV_s
    have ht_le : optVal p t ≤ optQ p t u := optVal_le_optQ hp t u
    have hC_le : vertIncC p m b hb' hbm ≤ optQ p t u - optQ p s u := by
      rw [vertIncC_apply]
      linarith
    refine hC_le.trans ?_
    have hC1 : vertIncC p (m + 1) (b + 1) (by omega) (by omega) ≤ supVertM p (b + 1) :=
      vertIncC_le_supVertM hp (by omega) (by omega)
    have hγ : 0 ≤ p.γ := hp.γ_pos.le
    cases u
    · have hQ0 : optQ p t .sense - optQ p s .sense =
          p.γ * (1 - p.lam₀) * vertIncC p (m + 1) (b + 1) (by omega) (by omega) := by
        rw [optQ_sense, optQ_sense, succState_mkState_sense, succState_mkState_sense,
          failState_mkState, failState_mkState, vertIncC_apply]
        simp only [s, t, ReachableState.αm_mkState]
        ring
      have hbound0 : optQ p t .sense - optQ p s .sense ≤
          p.γ * (1 - p.lam₀) * supVertM p (b + 1) := by
        rw [hQ0]
        exact mul_le_mul_of_nonneg_left hC1 (mul_nonneg hγ (sub_nonneg.mpr hp.lam₀_lt_one.le))
      exact hbound0.trans (le_max_left _ _)
    · have hQ1 : optQ p t .comm - optQ p s .comm =
          p.γ * p.lam₁ * diagIncB p (b + 2) (by omega) +
            p.γ * (1 - p.lam₁) * vertIncC p (m + 1) (b + 1) (by omega) (by omega) := by
        rw [optQ_comm, optQ_comm, succState_mkState_comm, succState_mkState_comm,
          failState_mkState, failState_mkState, diagIncB_apply, vertIncC_apply]
        simp only [s, t, ReachableState.αm_mkState]
        ring
      have hbound1 : optQ p t .comm - optQ p s .comm ≤
          p.γ * p.lam₁ * diagIncB p (b + 2) (by omega) +
            p.γ * (1 - p.lam₁) * supVertM p (b + 1) := by
        rw [hQ1]
        have h1lam1 : 0 ≤ 1 - p.lam₁ := sub_nonneg.mpr hp.lam₁_lt_one.le
        linarith [mul_le_mul_of_nonneg_left hC1 (mul_nonneg hγ h1lam1)]
      exact hbound1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hQ2 : optQ p t .joint - optQ p s .joint =
          p.γ * p.lam₂ * horizIncA p (b + 1) +
            p.γ * (1 - p.lam₂) * vertIncC p (m + 1) (b + 1) (by omega) (by omega) := by
        rw [optQ_joint, optQ_joint, succState_mkState_joint, succState_mkState_joint,
          failState_mkState, failState_mkState, horizIncA_apply, vertIncC_apply]
        simp only [s, t, ReachableState.αm_mkState]
        ring
      have hbound2 : optQ p t .joint - optQ p s .joint ≤
          p.γ * p.lam₂ * horizIncA p (b + 1) +
            p.γ * (1 - p.lam₂) * supVertM p (b + 1) := by
        rw [hQ2]
        have h1lam2 : 0 ≤ 1 - p.lam₂ := sub_nonneg.mpr hp.lam₂_lt_one.le
        linarith [mul_le_mul_of_nonneg_left hC1 (mul_nonneg hγ h1lam2)]
      exact hbound2.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact hRHS0.trans (le_max_left _ _)

private lemma supVertM_sub_diagIncB_step {p : ISACParams} (hp : IsOrderedISAC p) (b : ℕ)
    (hb : 1 ≤ b) :
    max (supVertM p b - diagIncB p (b + 1) (by omega)) 0 ≤
      (p.γ * (1 - p.lam₂)) *
        max (supVertM p (b + 1) - diagIncB p (b + 2) (by omega)) 0 := by
  let M₁ := supVertM p (b + 1)
  let B₁ := diagIncB p (b + 1) (by omega)
  let B₂ := diagIncB p (b + 2) (by omega)
  let A₁ := horizIncA p (b + 1)
  let A₂ := horizIncA p (b + 2)
  have hrec : B₁ = 1 + p.γ * p.lam₀ * A₁ + p.γ * (1 - p.lam₀) * B₂ :=
    diagIncB_eq_recursion hp (b + 1) (by omega)
  have hanti : A₂ ≤ A₁ := horizIncA_antitone hp (by omega)
  have hgap : B₂ - A₂ < 1 / (p.γ * p.lam₀) := (diagIncB_sub_horizIncA_le hp (b + 2) (by omega)).2
  have hBA : B₂ - A₁ < 1 / (p.γ * p.lam₀) := (sub_le_sub_left hanti B₂).trans_lt hgap
  have hγlam0 : 0 < p.γ * p.lam₀ := mul_pos hp.γ_pos hp.lam₀_pos
  have hterm0 : p.γ * (1 - p.lam₀) * M₁ - B₁ ≤ p.γ * (1 - p.lam₀) * (M₁ - B₂) := by
    have hA1 : 0 ≤ A₁ := horizIncA_nonneg hp (b + 1)
    have hbr : p.γ * (1 - p.lam₀) * B₂ - B₁ ≤ 0 := by
      rw [hrec]
      nlinarith
    linarith
  have hterm1 : p.γ * p.lam₁ * B₂ + p.γ * (1 - p.lam₁) * M₁ - B₁ ≤
      p.γ * (1 - p.lam₁) * (M₁ - B₂) := by
    have hmul : p.γ * p.lam₀ * (B₂ - A₁) < 1 := by
      have h1 : p.γ * p.lam₀ * (B₂ - A₁) < p.γ * p.lam₀ * (1 / (p.γ * p.lam₀)) :=
        mul_lt_mul_of_pos_left hBA hγlam0
      rwa [mul_one_div_cancel hγlam0.ne'] at h1
    have hbr : p.γ * B₂ - B₁ < 0 := by
      have hid : p.γ * B₂ - B₁ = -1 + p.γ * p.lam₀ * (B₂ - A₁) := by
        rw [hrec]
        ring
      linarith
    have hid : p.γ * p.lam₁ * B₂ + p.γ * (1 - p.lam₁) * M₁ - B₁ =
        p.γ * (1 - p.lam₁) * (M₁ - B₂) + (p.γ * B₂ - B₁) := by ring
    linarith
  have hterm2 : p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * M₁ - B₁ ≤
      p.γ * (1 - p.lam₂) * (M₁ - B₂) := by
    have hdiff_nn : 0 ≤ p.γ * (p.lam₀ - p.lam₂) :=
      mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₂_le_lam₀)
    have hmul : p.γ * (p.lam₀ - p.lam₂) * (B₂ - A₁) < 1 := by
      have h1 : p.γ * (p.lam₀ - p.lam₂) * (B₂ - A₁) ≤
          p.γ * (p.lam₀ - p.lam₂) * (1 / (p.γ * p.lam₀)) :=
        mul_le_mul_of_nonneg_left hBA.le hdiff_nn
      have h2 : p.γ * (p.lam₀ - p.lam₂) * (1 / (p.γ * p.lam₀)) =
          1 - p.lam₂ / p.lam₀ := by
        field_simp [hp.γ_pos.ne', hp.lam₀_pos.ne']
      have h3 : 0 < p.lam₂ / p.lam₀ := div_pos hp.lam₂_pos hp.lam₀_pos
      linarith
    have hbr : p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * B₂ - B₁ < 0 := by
      have hid : p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * B₂ - B₁ =
          -1 + p.γ * (p.lam₀ - p.lam₂) * (B₂ - A₁) := by
        rw [hrec]
        ring
      linarith
    have hid : p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * M₁ - B₁ =
        p.γ * (1 - p.lam₂) * (M₁ - B₂) +
          (p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * B₂ - B₁) := by ring
    linarith
  have hmax : supVertM p b - B₁ ≤
      (p.γ * (1 - p.lam₂)) * max (M₁ - B₂) 0 := by
    have hsub : supVertM p b ≤
        max (p.γ * (1 - p.lam₀) * M₁)
          (max (p.γ * p.lam₁ * B₂ + p.γ * (1 - p.lam₁) * M₁)
            (p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * M₁)) :=
      supVertM_le_bellmanMax hp b hb
    have hq0 : p.γ * (1 - p.lam₀) ≤ p.γ * (1 - p.lam₂) := by
      have h1 : 1 - p.lam₀ ≤ 1 - p.lam₂ := by linarith [hp.lam₂_le_lam₀]
      exact mul_le_mul_of_nonneg_left h1 hp.γ_pos.le
    have hq1 : p.γ * (1 - p.lam₁) ≤ p.γ * (1 - p.lam₂) := by
      have h1 : 1 - p.lam₁ ≤ 1 - p.lam₂ := by linarith [hp.lam₂_le_lam₁]
      exact mul_le_mul_of_nonneg_left h1 hp.γ_pos.le
    have hq0_nn : 0 ≤ p.γ * (1 - p.lam₀) :=
      mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₀_lt_one.le)
    have hq1_nn : 0 ≤ p.γ * (1 - p.lam₁) :=
      mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₁_lt_one.le)
    have hq2_nn : 0 ≤ p.γ * (1 - p.lam₂) :=
      mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₂_lt_one.le)
    have hpos_part : M₁ - B₂ ≤ max (M₁ - B₂) 0 := le_max_left _ _
    have h0' : p.γ * (1 - p.lam₀) * M₁ - B₁ ≤ p.γ * (1 - p.lam₂) * max (M₁ - B₂) 0 :=
      hterm0.trans ((mul_le_mul_of_nonneg_left hpos_part hq0_nn).trans
        (mul_le_mul_of_nonneg_right hq0 (le_max_right _ _)))
    have h1' : p.γ * p.lam₁ * B₂ + p.γ * (1 - p.lam₁) * M₁ - B₁ ≤
        p.γ * (1 - p.lam₂) * max (M₁ - B₂) 0 :=
      hterm1.trans ((mul_le_mul_of_nonneg_left hpos_part hq1_nn).trans
        (mul_le_mul_of_nonneg_right hq1 (le_max_right _ _)))
    have h2' : p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * M₁ - B₁ ≤
        p.γ * (1 - p.lam₂) * max (M₁ - B₂) 0 :=
      hterm2.trans (mul_le_mul_of_nonneg_left hpos_part hq2_nn)
    rcases max_cases (p.γ * (1 - p.lam₀) * M₁)
        (max (p.γ * p.lam₁ * B₂ + p.γ * (1 - p.lam₁) * M₁)
          (p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * M₁)) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · linarith
    · rcases max_cases (p.γ * p.lam₁ * B₂ + p.γ * (1 - p.lam₁) * M₁)
          (p.γ * p.lam₂ * A₁ + p.γ * (1 - p.lam₂) * M₁) with ⟨hm2_eq, _⟩ | ⟨hm2_eq, _⟩
      · linarith
      · linarith
  have hnonneg : 0 ≤ (p.γ * (1 - p.lam₂)) * max (M₁ - B₂) 0 :=
    mul_nonneg (mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₂_lt_one.le)) (le_max_right _ _)
  exact max_le hmax hnonneg

/-- Lemma 8: for every `1 ≤ b` and `b + 1 ≤ m`,
the vertical one-step increment `C(m, b)` is bounded above by `B(b + 1)`. -/
theorem vertIncC_le_diagIncB {p : ISACParams} (hp : IsOrderedISAC p) (m b : ℕ) (hb : 1 ≤ b)
    (hbm : b + 1 ≤ m) :
    vertIncC p m b hb hbm ≤ diagIncB p (b + 1) (by omega) := by
  let Y : ℕ → ℝ := fun k ↦
    max (supVertM p (k + 1) - diagIncB p (k + 2) (by omega)) 0
  let q : ℝ := p.γ * (1 - p.lam₂)
  have hq0 : 0 ≤ q := mul_nonneg hp.γ_pos.le (sub_nonneg.mpr hp.lam₂_lt_one.le)
  have hq1 : q < 1 := by
    have h1lam : 1 - p.lam₂ < 1 := sub_lt_self 1 hp.lam₂_pos
    calc
      p.γ * (1 - p.lam₂) < p.γ * 1 := mul_lt_mul_of_pos_left h1lam hp.γ_pos
      _ = p.γ := mul_one p.γ
      _ < 1 := hp.γ_lt_one
  have hY_step : ∀ k : ℕ, Y k ≤ q * Y (k + 1) := fun k ↦ by
    simpa only [Y, q, Nat.add_assoc] using supVertM_sub_diagIncB_step hp (k + 1) (by omega)
  have hY_iter : ∀ n k : ℕ, Y k ≤ q ^ n * Y (k + n) := by
    intro n
    induction n with
    | zero =>
      intro k
      simp
    | succ n ih =>
      intro k
      have hk := ih k
      have hkn := hY_step (k + n)
      have hpow : q ^ (n + 1) = q ^ n * q := pow_succ q n
      have hkn' : Y (k + n) ≤ q * Y (k + (n + 1)) := by
        simpa only [Nat.add_assoc] using hkn
      calc
        Y k ≤ q ^ n * Y (k + n) := hk
        _ ≤ q ^ n * (q * Y (k + (n + 1))) := mul_le_mul_of_nonneg_left hkn' (pow_nonneg hq0 n)
        _ = q ^ (n + 1) * Y (k + (n + 1)) := by
          dsimp only [q]
          rw [pow_succ]
          ring
  have hY_bdd : ∀ k : ℕ, Y k ≤ 1 / (1 - p.γ) := fun k ↦ by
    have hM := supVertM_le hp (k + 1)
    have hB := diagIncB_nonneg hp (k + 2) (by omega)
    have hpos : 0 ≤ 1 / (1 - p.γ) := div_nonneg zero_le_one hp.one_sub_γ_pos.le
    exact max_le (by linarith) hpos
  have hY_zero : ∀ k : ℕ, Y k = 0 := fun k ↦ by
    have hbound : ∀ n : ℕ, Y k ≤ q ^ n * (1 / (1 - p.γ)) := fun n ↦
      (hY_iter n k).trans (mul_le_mul_of_nonneg_left (hY_bdd (k + n)) (pow_nonneg hq0 n))
    have htend : Tendsto (fun n : ℕ ↦ q ^ n * (1 / (1 - p.γ))) atTop (𝓝 (0 * (1 / (1 - p.γ)))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
    rw [zero_mul] at htend
    have hle0 : Y k ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
    exact le_antisymm hle0 (le_max_right _ _)
  have hk0 := hY_zero (b - 1)
  have hb1 : b - 1 + 1 = b := by omega
  have hb2 : b - 1 + 2 = b + 1 := by omega
  have hM_le_B : supVertM p b ≤ diagIncB p (b + 1) (by omega) := by
    have hmax_le : supVertM p (b - 1 + 1) - diagIncB p (b - 1 + 2) (by omega) ≤ 0 := by
      have := le_max_left (supVertM p (b - 1 + 1) - diagIncB p (b - 1 + 2) (by omega)) 0
      linarith
    have hB_eq : diagIncB p (b - 1 + 2) (by omega) = diagIncB p (b + 1) (by omega) := by
      simp only [diagIncB_apply, hb2]
    rw [hb1, hB_eq] at hmax_le
    linarith
  exact (vertIncC_le_supVertM hp hb hbm).trans hM_le_B

end Papers.arxiv_2605_24714
