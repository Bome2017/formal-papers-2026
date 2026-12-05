module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2609_40291.EulerianProjector
public import Papers.arxiv_2609_40291.MuruaChainAndStarBase
public import Papers.arxiv_2609_40291.SolomonIdempotent
public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Star Bernoulli Murua Formula, Confirmed Erratum, and Wilson-Line Web Mixing Matrices

Building on `Papers.«arxiv-2609.40291».MuruaChainAndStarBase`, this module formalizes the
`n`-star Bernoulli Murua formula and confirmed erratum from Appendix `app:Murua-chain` (lines
4040–4048) together with the Wilson-line web exponentiation parallel from Section
`sec:wilson-webs` (lines 3569–3692) of `arXiv:2609.40291v1`, under standard Lean axioms:

- **`n`-star Murua coefficients, Bernoulli identities, and confirmed erratum**:
  Bernoulli formula `starMuruaBernoulli`, Pascal contraction `starMuruaBernoulli_add_succ`,
  universal Bernoulli binomial sum `sum_choose_bernoulli`, off-1 equality
  `sum_choose_bernoulli_of_ne_one`, explicit source-erratum disproof
  `sum_choose_bernoulli_one_ne`, star reflection `starMuruaBernoulli_sub`, sum rule
  `sum_choose_starMuruaBernoulli`, alternating zero-sum `sum_signed_starMuruaBernoulli_eq_zero`,
  and worked evaluations `starMuruaBernoulli_two` / `starMuruaBernoulli_three` matching
  `threeStarOut`, `fourStarOut`, and `fourStarOneFlip`.
- **Wilson-line web exponentiation parallel (`sec:wilson-webs`)**:
  descent-weighted poset functional `posetEulerianFunctional`, vertex labelling
  `graphPosetLabelling`, specialization `posetEulerianFunctional_graphPoset` to `GraphPoset g hg`,
  chain and star evaluations (`posetEulerianFunctional_directedChain`,
  `posetEulerianFunctional_star_examples`), web-mixing matrix `webMixingMatrix`, operator
  bridges to `eulerianProj` and `adjointEulerianProj`, idempotence `webMixingMatrix_sq` via
  `eulerianProj_idem`, and diagonal evaluation `webMixingMatrix_diag`.

## Main declarations

- `Papers.«arxiv-2609.40291».starMuruaBernoulli`,
  `Papers.«arxiv-2609.40291».starMuruaBernoulli_add_succ`,
  `Papers.«arxiv-2609.40291».sum_choose_bernoulli`,
  `Papers.«arxiv-2609.40291».sum_choose_bernoulli_of_ne_one`,
  `Papers.«arxiv-2609.40291».sum_choose_bernoulli_one_ne`,
  `Papers.«arxiv-2609.40291».starMuruaBernoulli_sub`,
  `Papers.«arxiv-2609.40291».sum_choose_starMuruaBernoulli`,
  `Papers.«arxiv-2609.40291».sum_signed_starMuruaBernoulli_eq_zero`,
  `Papers.«arxiv-2609.40291».starMuruaBernoulli_two`,
  `Papers.«arxiv-2609.40291».starMuruaBernoulli_three`.
- `Papers.«arxiv-2609.40291».posetEulerianFunctional`,
  `Papers.«arxiv-2609.40291».graphPosetLabelling`,
  `Papers.«arxiv-2609.40291».isLinearExtension_symm_graphPosetLabelling_iff`,
  `Papers.«arxiv-2609.40291».posetEulerianFunctional_graphPoset`,
  `Papers.«arxiv-2609.40291».posetEulerianFunctional_directedChain`,
  `Papers.«arxiv-2609.40291».posetEulerianFunctional_star_examples`,
  `Papers.«arxiv-2609.40291».webMixingMatrix`,
  `Papers.«arxiv-2609.40291».webMixingMatrix_vecMul_eq_eulerianProj`,
  `Papers.«arxiv-2609.40291».webMixingMatrix_mulVec_eq_adjointEulerianProj`,
  `Papers.«arxiv-2609.40291».webMixingMatrix_sq`,
  `Papers.«arxiv-2609.40291».webMixingMatrix_diag`.

## Source correspondence

- `arXiv:2609.40291v1`, Section `sec:wilson-webs` (`eq:web-poset`, `eq:murua-web-comparison`,
  lines 3569–3692) and Appendix `app:Murua-chain` (lines 4040–4048).

## Formalization notes

- `arXiv:2609.40291v1`, Appendix `app:Murua-chain` (line 4046): asserts
  `∑_{k=0}^n choose(n, k) B_k = B_n` without excluding `n = 1`. With standard Bernoulli numbers
  (`B_1 = -1/2`), `∑_{k=0}^1 choose(1, k) B_k = 1/2 ≠ -1/2 = B_1`
  (`sum_choose_bernoulli_one_ne`); the universal identity is `∑_{k=0}^n choose(n, k) B_k =
  (-1)^n B_n` (`sum_choose_bernoulli`), agreeing with `B_n` for `n ≠ 1`
  (`sum_choose_bernoulli_of_ne_one`).
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### `n`-star Bernoulli Murua formula, identities, and confirmed erratum -/

/-- Bernoulli formula for the `n`-star Murua coefficient with `k` flipped leaves:
`(-1)^(n + k) * ∑ j ∈ Finset.range (k + 1), choose k j * B_{n - k + j}`. -/
noncomputable def starMuruaBernoulli (R : Type*) [Field R] [CharZero R] (n k : ℕ) : R :=
  (-1 : R) ^ (n + k) *
    ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * Rat.castHom R (bernoulli (n - k + j))

/-- Unfolding characterization of `starMuruaBernoulli`. -/
lemma starMuruaBernoulli_def (R : Type*) [Field R] [CharZero R] (n k : ℕ) :
    starMuruaBernoulli R n k =
      (-1 : R) ^ (n + k) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : R) * (bernoulli (n - k + j) : R) := by
  simp [starMuruaBernoulli]

/-- Evaluation of `starMuruaBernoulli` using `algebraMap ℚ R` over characteristic zero. -/
lemma starMuruaBernoulli_eq_algebraMap (R : Type*) [Field R] [CharZero R] (n k : ℕ) :
    starMuruaBernoulli R n k =
      (-1 : R) ^ (n + k) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) * algebraMap ℚ R (bernoulli (n - k + j)) := by
  rfl

private lemma starMuruaBernoulli_eq_ratCast (R : Type*) [Field R] [CharZero R] (n k : ℕ) :
    starMuruaBernoulli R n k = ((starMuruaBernoulli ℚ n k : ℚ) : R) := by
  rw [starMuruaBernoulli_def, starMuruaBernoulli_def]
  push_cast
  rfl

private lemma star_pascal_rat {n k : ℕ} (hkn : k < n) :
    (∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℚ) * bernoulli (n - (k + 1) + j)) =
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * bernoulli (n - 1 - k + j)) +
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * bernoulli (n - k + j) := by
  rw [Finset.sum_range_succ' _ (k + 1), Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
  have hterm :
      (∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose (j + 1) : ℚ) * bernoulli (n - (k + 1) + (j + 1))) =
        (∑ j ∈ Finset.range (k + 1), (k.choose (j + 1) : ℚ) * bernoulli (n - 1 - k + (j + 1))) +
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * bernoulli (n - k + j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, add_mul,
      show n - (k + 1) + (j + 1) = n - 1 - k + (j + 1) by omega,
      show n - 1 - k + (j + 1) = n - k + j by omega]
    ring
  have hshift :
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * bernoulli (n - 1 - k + j)) =
        (∑ j ∈ Finset.range (k + 1), (k.choose (j + 1) : ℚ) * bernoulli (n - 1 - k + (j + 1))) +
          bernoulli (n - 1 - k) := by
    rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k]
    simp [Nat.choose_succ_self, Nat.sub_sub]
  rw [hterm, hshift]
  have hsub : n - (k + 1) = n - 1 - k := by omega
  rw [hsub]
  ring

/-- Pascal edge-contraction identity for `starMuruaBernoulli`: for `k < n`,
`starMuruaBernoulli R n k + starMuruaBernoulli R n (k + 1) = starMuruaBernoulli R (n - 1) k`. -/
theorem starMuruaBernoulli_add_succ (R : Type*) [Field R] [CharZero R] {n k : ℕ} (hkn : k < n) :
    starMuruaBernoulli R n k + starMuruaBernoulli R n (k + 1) =
      starMuruaBernoulli R (n - 1) k := by
  have hrat : starMuruaBernoulli ℚ n k + starMuruaBernoulli ℚ n (k + 1) =
      starMuruaBernoulli ℚ (n - 1) k := by
    rw [starMuruaBernoulli_def, starMuruaBernoulli_def, starMuruaBernoulli_def]
    simp only [Rat.cast_eq_id, id_eq]
    rw [star_pascal_rat hkn]
    have hpow1 : (-1 : ℚ) ^ (n + (k + 1)) = -((-1 : ℚ) ^ (n + k)) := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ]; ring
    have hpow2 : (-1 : ℚ) ^ ((n - 1) + k) = -((-1 : ℚ) ^ (n + k)) := by
      rw [show n + k = ((n - 1) + k) + 1 by omega, pow_succ]; ring
    rw [hpow1, hpow2]
    ring
  rw [starMuruaBernoulli_eq_ratCast R n k, starMuruaBernoulli_eq_ratCast R n (k + 1),
    starMuruaBernoulli_eq_ratCast R (n - 1) k]
  exact_mod_cast hrat

/-- Universal binomial-Bernoulli identity: for all `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * bernoulli k = (-1 : ℚ) ^ n * bernoulli n`. -/
theorem sum_choose_bernoulli (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * bernoulli k =
      (-1 : ℚ) ^ n * bernoulli n := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, sum_bernoulli]
  rcases n with _ | _ | m
  · simp
  · norm_num
  · have hne1 : m + 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, zero_add]
    rcases (m + 2).even_or_odd with heven | hodd
    · rw [heven.neg_one_pow, one_mul]
    · rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]

/-- Off-1 binomial-Bernoulli identity: for `n ≠ 1`,
`∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * bernoulli k = bernoulli n`. -/
theorem sum_choose_bernoulli_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * bernoulli k = bernoulli n := by
  rw [sum_choose_bernoulli]
  rcases n.even_or_odd with heven | hodd
  · rw [heven.neg_one_pow, one_mul]
  · have hgt : 1 < n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact absurd hodd (by decide)
      · omega
    rw [bernoulli_eq_zero_of_odd hodd hgt, mul_zero]

/-- Explicit value of the `n = 1` binomial-Bernoulli sum (`1 / 2`). -/
theorem sum_choose_bernoulli_one_eq :
    ∑ k ∈ Finset.range 2, ((1 : ℕ).choose k : ℚ) * bernoulli k = 1 / 2 := by
  norm_num [Finset.sum_range_succ]

/-- Source erratum refutation: the unrestricted binomial-Bernoulli identity
`∑ k ∈ Finset.range (n + 1), choose n k * B_k = B_n` fails at `n = 1` (`1 / 2 ≠ -1 / 2`). -/
theorem sum_choose_bernoulli_one_ne :
    ∑ k ∈ Finset.range 2, ((1 : ℕ).choose k : ℚ) * bernoulli k ≠ bernoulli 1 := by
  norm_num [Finset.sum_range_succ]

private lemma starMuruaBernoulli_rat_zero (n : ℕ) :
    starMuruaBernoulli ℚ n 0 = (-1 : ℚ) ^ n * bernoulli n := by
  simp [starMuruaBernoulli_def]

private lemma starMuruaBernoulli_rat_self (n : ℕ) :
    starMuruaBernoulli ℚ n n = starMuruaBernoulli ℚ n 0 := by
  rw [starMuruaBernoulli_def, starMuruaBernoulli_rat_zero]
  simp only [Rat.cast_eq_id, id_eq, Nat.sub_self, zero_add, ← two_mul, pow_mul]
  norm_num [sum_choose_bernoulli n]

private lemma starMuruaBernoulli_rat_sub :
    ∀ n k : ℕ, k ≤ n → starMuruaBernoulli ℚ n (n - k) = starMuruaBernoulli ℚ n k
  | n, 0, _ => by simp [starMuruaBernoulli_rat_self n]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    have ih_n := fun j (hj : j ≤ n) ↦ starMuruaBernoulli_rat_sub n j hj
    have ih_k := starMuruaBernoulli_rat_sub (n + 1) k (by omega)
    have hc1 := starMuruaBernoulli_add_succ ℚ (n := n + 1) (k := k) (by omega)
    have hc2 := starMuruaBernoulli_add_succ ℚ (n := n + 1) (k := n + 1 - (k + 1)) (by omega)
    have hsub0 : n + 1 - (k + 1) = n - k := by omega
    have hsub1 : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
    have hsub2 : n + 1 - 1 = n := rfl
    rw [hsub1, hsub2, hsub0] at hc2
    rw [hsub2] at hc1
    rw [hsub0]
    have ih_nk := ih_n k (by omega)
    linarith

/-- Reflection invariance of `starMuruaBernoulli` under global reversal `k ↦ n - k`. -/
theorem starMuruaBernoulli_sub (R : Type*) [Field R] [CharZero R] {n k : ℕ} (hk : k ≤ n) :
    starMuruaBernoulli R n (n - k) = starMuruaBernoulli R n k := by
  rw [starMuruaBernoulli_eq_ratCast R n (n - k), starMuruaBernoulli_eq_ratCast R n k,
    starMuruaBernoulli_rat_sub n k hk]

private lemma sum_choose_starMuruaBernoulli_rat :
    ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * starMuruaBernoulli ℚ n k = 1
  | 0 => by simp [starMuruaBernoulli_def]
  | n + 1 => by
    have ih := sum_choose_starMuruaBernoulli_rat n
    rw [Finset.sum_range_succ' _ (n + 1), Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose (k + 1) : ℚ) * starMuruaBernoulli ℚ (n + 1) (k + 1)) =
          (∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : ℚ) * starMuruaBernoulli ℚ (n + 1) (k + 1)) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℚ) * starMuruaBernoulli ℚ (n + 1) (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
      ring
    have hshift :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * starMuruaBernoulli ℚ (n + 1) k) =
          (∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : ℚ) * starMuruaBernoulli ℚ (n + 1) (k + 1)) +
            starMuruaBernoulli ℚ (n + 1) 0 := by
      rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
      simp [Nat.choose_succ_self]
    have hcomb :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * starMuruaBernoulli ℚ (n + 1) k) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℚ) * starMuruaBernoulli ℚ (n + 1) (k + 1) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * starMuruaBernoulli ℚ n k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [← mul_add, starMuruaBernoulli_add_succ ℚ (n := n + 1) (k := k) hk,
        Nat.add_sub_cancel]
    linarith

/-- Sum rule for `n`-star Murua coefficients:
`∑ k ∈ Finset.range (n + 1), choose n k * starMuruaBernoulli R n k = 1`. -/
theorem sum_choose_starMuruaBernoulli (R : Type*) [Field R] [CharZero R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * starMuruaBernoulli R n k = 1 := by
  simp only [starMuruaBernoulli_eq_ratCast R]
  exact_mod_cast sum_choose_starMuruaBernoulli_rat n

private lemma hockey_stick_sum (i m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (i + j).choose i = (i + m + 1).choose (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show i + (m + 1) = i + m + 1 by omega,
      Nat.choose_succ_succ' (i + m + 1) i, add_comm]

/-- Alternating sum rule (magic-identity projection) for `n`-star Murua coefficients:
for `1 ≤ n`, `∑ k ∈ Finset.range (n + 1), (-1)^k * starMuruaBernoulli R n k = 0`. -/
theorem sum_signed_starMuruaBernoulli_eq_zero (R : Type*) [Field R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * starMuruaBernoulli R n k = 0 := by
  have hrat : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * starMuruaBernoulli ℚ n k = 0 := by
    have hpow : ∀ k : ℕ, (-1 : ℚ) ^ k * (-1 : ℚ) ^ (n + k) = (-1 : ℚ) ^ n := fun k ↦ by
      rw [← pow_add, show k + (n + k) = n + 2 * k by omega, pow_add, pow_mul]
      norm_num
    have hterm :
        (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * starMuruaBernoulli ℚ n k) =
          (-1 : ℚ) ^ n * ∑ k ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * bernoulli (n - k + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [starMuruaBernoulli_def]
      simp only [Rat.cast_eq_id, id_eq]
      rw [← mul_assoc, hpow k]
    have hswap :
        (∑ k ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * bernoulli (n - k + j)) =
          ∑ i ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n - i + 1),
              (((i + j).choose i : ℕ) : ℚ) * bernoulli (n - i) := by
      rw [Finset.sum_sigma' (Finset.range (n + 1)) (fun k ↦ Finset.range (k + 1))
          (fun k j ↦ (k.choose j : ℚ) * bernoulli (n - k + j)),
        Finset.sum_sigma' (Finset.range (n + 1)) (fun i ↦ Finset.range (n - i + 1))
          (fun i j ↦ (((i + j).choose i : ℕ) : ℚ) * bernoulli (n - i))]
      refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
          ?_ ?_ ?_ ?_
      · intro p hp
        rcases p with ⟨k, j⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢
        dsimp only at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases p₁ with ⟨k₁, j₁⟩
        rcases p₂ with ⟨k₂, j₂⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        dsimp only at hp₁ hp₂ heq
        have hj : j₁ = j₂ := congr_arg Sigma.snd heq
        have hi : k₁ - j₁ = k₂ - j₂ := congr_arg Sigma.fst heq
        have hk : k₁ = k₂ := by omega
        subst hk hj
        rfl
      · intro p hp
        rcases p with ⟨i, j⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        dsimp only at hp
        refine ⟨(⟨i + j, j⟩ : Σ _ : ℕ, ℕ), ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
          dsimp only
          omega
        · simp
      · intro p hp
        rcases p with ⟨k, j⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        dsimp only at hp ⊢
        have hk : k - j + j = k := Nat.sub_add_cancel (by omega)
        have hbn : n - k + j = n - (k - j) := by omega
        rw [hk, hbn, Nat.choose_symm (by omega)]
    have hcoeff :
        (∑ i ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n - i + 1),
              (((i + j).choose i : ℕ) : ℚ) * bernoulli (n - i)) =
          ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℚ) * bernoulli m := by
      have hinner :
          (∑ i ∈ Finset.range (n + 1),
              ∑ j ∈ Finset.range (n - i + 1),
                (((i + j).choose i : ℕ) : ℚ) * bernoulli (n - i)) =
            ∑ i ∈ Finset.range (n + 1),
              ((n + 1).choose (n - i) : ℚ) * bernoulli (n - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [← Finset.sum_mul, ← Nat.cast_sum, hockey_stick_sum i (n - i),
          show i + (n - i) + 1 = n + 1 by omega, ← Nat.choose_symm (by omega : i + 1 ≤ n + 1),
          show n + 1 - (i + 1) = n - i by omega]
      rw [hinner]
      simpa using Finset.sum_range_reflect (fun m ↦ ((n + 1).choose m : ℚ) * bernoulli m) (n + 1)
    have hbern := sum_bernoulli (n + 1)
    have hne1 : n + 1 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at hbern
    rw [hterm, hswap, hcoeff, hbern, mul_zero]
  simp only [starMuruaBernoulli_eq_ratCast R]
  exact_mod_cast hrat

/-- Concrete values of `starMuruaBernoulli R 2 k` (`3`-vertex star, matching `1/6, 1/3, 1/6`). -/
theorem starMuruaBernoulli_two (R : Type*) [Field R] [CharZero R] :
    starMuruaBernoulli R 2 0 = 1 / 6 ∧
      starMuruaBernoulli R 2 1 = 1 / 3 ∧
      starMuruaBernoulli R 2 2 = 1 / 6 := by
  have hrat : starMuruaBernoulli ℚ 2 0 = 1 / 6 ∧
      starMuruaBernoulli ℚ 2 1 = 1 / 3 ∧
      starMuruaBernoulli ℚ 2 2 = 1 / 6 := by
    norm_num [starMuruaBernoulli_def, Finset.sum_range_succ]
  rw [starMuruaBernoulli_eq_ratCast R 2 0, starMuruaBernoulli_eq_ratCast R 2 1,
    starMuruaBernoulli_eq_ratCast R 2 2, hrat.1, hrat.2.1, hrat.2.2]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- Concrete values of `starMuruaBernoulli R 3 k` (`4`-vertex star, matching `fourStarOut = 0`
and `fourStarOneFlip = 1/6`). -/
theorem starMuruaBernoulli_three (R : Type*) [Field R] [CharZero R] :
    starMuruaBernoulli R 3 0 = 0 ∧
      starMuruaBernoulli R 3 1 = 1 / 6 ∧
      starMuruaBernoulli R 3 2 = 1 / 6 ∧
      starMuruaBernoulli R 3 3 = 0 := by
  have hrat : starMuruaBernoulli ℚ 3 0 = 0 ∧
      starMuruaBernoulli ℚ 3 1 = 1 / 6 ∧
      starMuruaBernoulli ℚ 3 2 = 1 / 6 ∧
      starMuruaBernoulli ℚ 3 3 = 0 := by
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
    norm_num [starMuruaBernoulli_def, Finset.sum_range_succ, hb3]
  rw [starMuruaBernoulli_eq_ratCast R 3 0, starMuruaBernoulli_eq_ratCast R 3 1,
    starMuruaBernoulli_eq_ratCast R 3 2, starMuruaBernoulli_eq_ratCast R 3 3,
    hrat.1, hrat.2.1, hrat.2.2.1, hrat.2.2.2]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Wilson-line web exponentiation parallel and mixing matrices -/

/-- Descent-weighted linear-extension functional `E(P)` of a finite poset `α` equipped with
bijective labelling `ℓ : α ≃ Fin (Fintype.card α)`. -/
noncomputable def posetEulerianFunctional (R : Type*) [Field R] [CharZero R] {α : Type*}
    [Fintype α] [PartialOrder α] (ℓ : α ≃ Fin (Fintype.card α)) : R :=
  let _ : Fintype {e : Fin (Fintype.card α) ≃ α // e.IsLinearExtension} := Fintype.ofFinite _
  ∑ e : {e : Fin (Fintype.card α) ≃ α // e.IsLinearExtension},
    eulerianWeight R (Fintype.card α) (Equiv.Perm.descentCount (e.1.trans ℓ))

/-- Unfolding characterization of `posetEulerianFunctional`. -/
lemma posetEulerianFunctional_def (R : Type*) [Field R] [CharZero R] {α : Type*} [Fintype α]
    [PartialOrder α] [inst : Fintype {e : Fin (Fintype.card α) ≃ α // e.IsLinearExtension}]
    (ℓ : α ≃ Fin (Fintype.card α)) :
    posetEulerianFunctional R ℓ =
      ∑ e : {e : Fin (Fintype.card α) ≃ α // e.IsLinearExtension},
        eulerianWeight R (Fintype.card α) (Equiv.Perm.descentCount (e.1.trans ℓ)) := by
  have h : inst = Fintype.ofFinite _ := Subsingleton.elim _ _
  subst h
  rfl

/-- Vertex labelling `GraphPoset g hg ≃ Fin (Fintype.card (GraphPoset g hg))` induced by a
reference permutation `γ : Equiv.Perm (Fin n)`. -/
def graphPosetLabelling {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic)
    (γ : Equiv.Perm (Fin n)) : GraphPoset g hg ≃ Fin (Fintype.card (GraphPoset g hg)) :=
  ((toGraphPoset g hg).symm.trans γ⁻¹).trans
    (Fin.castOrderIso (card_graphPoset g hg)).symm.toEquiv

/-- Unfolding characterization of `graphPosetLabelling`. -/
lemma graphPosetLabelling_def {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic)
    (γ : Equiv.Perm (Fin n)) :
    graphPosetLabelling g hg γ =
      ((toGraphPoset g hg).symm.trans γ⁻¹).trans
        (Fin.castOrderIso (card_graphPoset g hg)).symm.toEquiv := by
  rfl

/-- Forward application formula for `graphPosetLabelling`. -/
@[simp]
lemma graphPosetLabelling_apply {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic)
    (γ : Equiv.Perm (Fin n)) (x : GraphPoset g hg) :
    graphPosetLabelling g hg γ x =
      (Fin.castOrderIso (card_graphPoset g hg)).symm (γ⁻¹ ((toGraphPoset g hg).symm x)) := by
  rw [graphPosetLabelling_def]; rfl

/-- Inverse application formula for `graphPosetLabelling`. -/
@[simp]
lemma graphPosetLabelling_symm_apply {n : ℕ} (g : OrientedMultigraph n) (hg : g.IsAcyclic)
    (γ : Equiv.Perm (Fin n)) (i : Fin (Fintype.card (GraphPoset g hg))) :
    (graphPosetLabelling g hg γ).symm i =
      toGraphPoset g hg (γ (Fin.castOrderIso (card_graphPoset g hg) i)) := by
  rw [graphPosetLabelling_def]; rfl

/-- `graphPosetLabelling g hg γ` is a natural labelling of `GraphPoset g hg` (its inverse is a
linear extension) if and only if `γ ∈ linearExtensionFinset g`. -/
theorem isLinearExtension_symm_graphPosetLabelling_iff {n : ℕ} {g : OrientedMultigraph n}
    (hg : g.IsAcyclic) (γ : Equiv.Perm (Fin n)) :
    (graphPosetLabelling g hg γ).symm.IsLinearExtension ↔ γ ∈ linearExtensionFinset g := by
  rw [mem_linearExtensionFinset, isGraphLinearExtension_iff_isLinearExtension hg]
  let eFin := Fin.castOrderIso (card_graphPoset g hg)
  constructor
  · intro h i j hij
    have h1 := h (i := eFin.symm i) (j := eFin.symm j) (by simpa [eFin] using hij)
    exact eFin.monotone h1
  · intro h i j hij
    have h1 := h (by simpa [eFin] using hij)
    exact eFin.symm.monotone h1

private lemma descentCount_finCast_conj {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.descentCount
        ((Fin.castOrderIso h).toEquiv.trans (σ.trans (Fin.castOrderIso h).symm.toEquiv)) =
      σ.descentCount := by
  subst h
  rfl

/-- Specialization of `posetEulerianFunctional` to `GraphPoset g hg` under reference labelling
`γ`, matching the linear-extension Murua sum `∑ f ∈ linearExtensionFinset g, ...`. -/
theorem posetEulerianFunctional_graphPoset (R : Type*) [Field R] [CharZero R] {n : ℕ}
    {g : OrientedMultigraph n} (hg : g.IsAcyclic) (γ : Equiv.Perm (Fin n)) :
    posetEulerianFunctional R (graphPosetLabelling g hg γ) =
      ∑ f ∈ linearExtensionFinset g, eulerianWeight R n (γ⁻¹ * f).descentCount := by
  classical
  let hcard : Fintype.card (GraphPoset g hg) = n := card_graphPoset g hg
  let eFin : Fin (Fintype.card (GraphPoset g hg)) ≃o Fin n := Fin.castOrderIso hcard
  let φ : {f : Equiv.Perm (Fin n) // f ∈ linearExtensionFinset g} ≃
      {e : Fin (Fintype.card (GraphPoset g hg)) ≃ GraphPoset g hg // e.IsLinearExtension} :=
    { toFun := fun f ↦
        ⟨eFin.toEquiv.trans (f.1.trans (toGraphPoset g hg)), by
          have h1 := (isGraphLinearExtension_iff_isLinearExtension hg f.1).mp
            ((mem_linearExtensionFinset g f.1).mp f.2)
          rw [Equiv.isLinearExtension_iff_strictMono_symm] at h1 ⊢
          intro x y hxy
          exact eFin.symm.strictMono (h1 hxy)⟩
      invFun := fun e ↦
        ⟨eFin.symm.toEquiv.trans (e.1.trans (toGraphPoset g hg).symm), by
          rw [mem_linearExtensionFinset, isGraphLinearExtension_iff_isLinearExtension hg]
          have h2 : (eFin.symm.toEquiv.trans (e.1.trans (toGraphPoset g hg).symm)).trans
              (toGraphPoset g hg) = eFin.symm.toEquiv.trans e.1 := by
            ext k; simp
          rw [h2, Equiv.isLinearExtension_iff_strictMono_symm]
          have h1 := Equiv.isLinearExtension_iff_strictMono_symm.mp e.2
          intro x y hxy
          exact eFin.strictMono (h1 hxy)⟩
      left_inv := fun f ↦ by ext k; simp
      right_inv := fun e ↦ by ext k; simp }
  rw [posetEulerianFunctional_def, ← Fintype.sum_equiv φ
    (fun f ↦ eulerianWeight R n (γ⁻¹ * f.1).descentCount) _ (fun f ↦ ?_)]
  · rw [Finset.sum_coe_sort (linearExtensionFinset g)
      (fun f ↦ eulerianWeight R n (γ⁻¹ * f).descentCount)]
  · have hperm : ((φ f).1.trans (graphPosetLabelling g hg γ) :
          Equiv.Perm (Fin (Fintype.card (GraphPoset g hg)))) =
        eFin.toEquiv.trans ((γ⁻¹ * f.1).trans eFin.symm.toEquiv) := by
      ext k
      simp [φ, eFin, graphPosetLabelling_def, Equiv.Perm.mul_apply]
    rw [hperm, descentCount_finCast_conj hcard (γ⁻¹ * f.1), hcard]

/-- On the directed chain `directedChain m`, `posetEulerianFunctional` evaluates to
`chainMuruaClosed R (m + 1) 0 = 1 / (m + 1)`. -/
theorem posetEulerianFunctional_directedChain (R : Type*) [Field R] [CharZero R] (m : ℕ) :
    posetEulerianFunctional R
        (graphPosetLabelling (directedChain m) (isAcyclic_directedChain m) 1) =
      chainMuruaClosed R (m + 1) 0 := by
  rw [posetEulerianFunctional_graphPoset, linearExtensionFinset_directedChain,
    Finset.sum_singleton, inv_one, one_mul, Equiv.Perm.descentCount_perm_one,
    eulerianWeight_eq_neg_one_pow_mul_chainMuruaClosed, pow_zero, one_mul]

/-- Worked evaluation of `posetEulerianFunctional` on `threeStarOut`, `fourStarOut`, and
`fourStarOneFlip`, matching `starMuruaBernoulli` (`1/6`, `0`, `1/6`). -/
theorem posetEulerianFunctional_star_examples (R : Type*) [Field R] [CharZero R] :
    posetEulerianFunctional R
        (graphPosetLabelling threeStarOut isAcyclic_threeStarOut 1) =
      starMuruaBernoulli R 2 0 ∧
    posetEulerianFunctional R
        (graphPosetLabelling fourStarOut isAcyclic_fourStarOut 1) =
      starMuruaBernoulli R 3 0 ∧
    posetEulerianFunctional R
        (graphPosetLabelling fourStarOneFlip isAcyclic_fourStarOneFlip (Equiv.swap 0 1)) =
      starMuruaBernoulli R 3 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [posetEulerianFunctional_graphPoset, linearExtensionFinset_threeStarOut, Finset.sum_pair
      (fun h ↦ by have := congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 1) h; simp at this)]
    have h1 : (1⁻¹ * (1 : Equiv.Perm (Fin 3))).descentCount = 0 := by decide
    have h2 : (1⁻¹ * (Equiv.swap 1 2 : Equiv.Perm (Fin 3))).descentCount = 1 := by decide
    rw [h1, h2, eulerianWeight_def, eulerianWeight_def, (starMuruaBernoulli_two R).1]
    norm_num
  · rw [posetEulerianFunctional_graphPoset]
    have hp0 : ∀ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.decomposeFin ρ).1 = ρ 0 := fun ρ ↦ by
      conv_rhs =>
        rw [← Equiv.Perm.decomposeFin.symm_apply_apply ρ,
          ← Prod.mk.eta (p := Equiv.Perm.decomposeFin ρ),
          Equiv.Perm.decomposeFin_symm_apply_zero]
    let φ : {f : Equiv.Perm (Fin 4) // f ∈ linearExtensionFinset fourStarOut} ≃
        Equiv.Perm (Fin 3) :=
      { toFun := fun f ↦ (Equiv.Perm.decomposeFin f.1).2
        invFun := fun σ ↦
          ⟨Equiv.Perm.decomposeFin.symm (0, σ),
            (mem_linearExtensionFinset_fourStarOut _).mpr
              (Equiv.Perm.decomposeFin_symm_apply_zero 0 σ)⟩
        left_inv := fun ⟨ρ, hρ⟩ ↦ Subtype.ext <| by
          have h0 := (hp0 ρ).trans ((mem_linearExtensionFinset_fourStarOut ρ).mp hρ)
          calc Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin ρ).2)
              = Equiv.Perm.decomposeFin.symm
                  ((Equiv.Perm.decomposeFin ρ).1, (Equiv.Perm.decomposeFin ρ).2) := by rw [h0]
            _ = ρ := by simp
        right_inv := fun σ ↦ by simp }
    have hsum :
        (∑ f ∈ linearExtensionFinset fourStarOut, eulerianWeight R 4 (1⁻¹ * f).descentCount) =
          ∑ σ : Equiv.Perm (Fin 3),
            eulerianWeight R 4 (Equiv.Perm.decomposeFin.symm (0, σ)).descentCount := by
      rw [← Finset.sum_coe_sort (linearExtensionFinset fourStarOut)
        (fun f ↦ eulerianWeight R 4 (1⁻¹ * f).descentCount)]
      refine Fintype.sum_equiv φ
        (fun f ↦ eulerianWeight R 4 (1⁻¹ * f.1).descentCount)
        (fun σ ↦ eulerianWeight R 4 (Equiv.Perm.decomposeFin.symm (0, σ)).descentCount)
        fun ⟨ρ, hρ⟩ ↦ ?_
      have h0 := (hp0 ρ).trans ((mem_linearExtensionFinset_fourStarOut ρ).mp hρ)
      have hρ_eq : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin ρ).2) = ρ := by
        rw [← h0]; simp
      simp [φ, hρ_eq]
    rw [hsum, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.univ_unique, Finset.sum_singleton,
      Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1]
    let mkP (i : Fin 3) (j : Fin 2) : Equiv.Perm (Fin 4) :=
      Equiv.Perm.decomposeFin.symm
        (0, Equiv.Perm.decomposeFin.symm (i, Equiv.Perm.decomposeFin.symm (j, 1)))
    have hd : (mkP 0 0).descentCount = 0 ∧ (mkP 0 1).descentCount = 1 ∧
        (mkP 1 0).descentCount = 1 ∧ (mkP 1 1).descentCount = 1 ∧
        (mkP 2 0).descentCount = 2 ∧ (mkP 2 1).descentCount = 1 := by decide
    change (eulerianWeight R 4 (mkP 0 0).descentCount +
        eulerianWeight R 4 (mkP 0 1).descentCount) +
        (eulerianWeight R 4 (mkP 1 0).descentCount +
          eulerianWeight R 4 (mkP 1 1).descentCount) +
        (eulerianWeight R 4 (mkP 2 0).descentCount +
          eulerianWeight R 4 (mkP 2 1).descentCount) = _
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
      (starMuruaBernoulli_three R).1]
    simp only [eulerianWeight_def]
    norm_num
  · rw [posetEulerianFunctional_graphPoset, linearExtensionFinset_fourStarOneFlip,
      Finset.sum_pair (fun h ↦ by
        have := congr_arg (fun σ : Equiv.Perm (Fin 4) ↦ σ 2) h
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at this)]
    have h1 : ((Equiv.swap 0 1)⁻¹ * (Equiv.swap 0 1 : Equiv.Perm (Fin 4))).descentCount = 0 := by
      decide
    have h2 : ((Equiv.swap 0 1)⁻¹ *
        (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))).descentCount = 1 := by
      decide
    rw [h1, h2, eulerianWeight_def, eulerianWeight_def, (starMuruaBernoulli_three R).2.1]
    norm_num

/-- Wilson-line web-mixing matrix `R_{σ, τ} = (-1)^{d(σ⁻¹ τ)} / (n * choose (n - 1) d(σ⁻¹ τ))`
on `Equiv.Perm (Fin n)` (`0` at `n = 0`). -/
noncomputable def webMixingMatrix (R : Type*) [Field R] [CharZero R] (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) R :=
  Matrix.of fun σ τ ↦ if n = 0 then 0 else eulerianWeight R n (σ⁻¹ * τ).descentCount

/-- Unfolding characterization of `webMixingMatrix`. -/
lemma webMixingMatrix_def (R : Type*) [Field R] [CharZero R] (n : ℕ) :
    webMixingMatrix R n =
      Matrix.of fun σ τ ↦ if n = 0 then 0 else eulerianWeight R n (σ⁻¹ * τ).descentCount := by
  rfl

/-- Entrywise evaluation of `webMixingMatrix`. -/
@[simp]
lemma webMixingMatrix_apply (R : Type*) [Field R] [CharZero R] (n : ℕ)
    (σ τ : Equiv.Perm (Fin n)) :
    webMixingMatrix R n σ τ =
      if n = 0 then 0 else eulerianWeight R n (σ⁻¹ * τ).descentCount := by
  rfl

/-- At `n = 0`, `webMixingMatrix R 0` vanishes identically. -/
@[simp]
theorem webMixingMatrix_zero (R : Type*) [Field R] [CharZero R] :
    webMixingMatrix R 0 = 0 := by
  ext σ τ; simp

/-- At `n = 1`, `webMixingMatrix R 1` is the `1 × 1` identity matrix. -/
@[simp]
theorem webMixingMatrix_one (R : Type*) [Field R] [CharZero R] :
    webMixingMatrix R 1 = 1 := by
  ext σ τ
  have hσ : σ = 1 := Subsingleton.elim _ _
  have hτ : τ = 1 := Subsingleton.elim _ _
  subst hσ hτ
  simp

/-- Diagonal entries of `webMixingMatrix R n` equal `1 / n` for `1 ≤ n`. -/
theorem webMixingMatrix_diag (R : Type*) [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    webMixingMatrix R n σ σ = 1 / (n : R) := by
  have hn0 : n ≠ 0 := by omega
  rw [webMixingMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn0, inv_mul_cancel,
    Equiv.Perm.descentCount_perm_one, eulerianWeight_eq_neg_one_pow_mul_chainMuruaClosed,
    pow_zero, one_mul, chainMuruaClosed_zero R hn]

private lemma eulerianProj_wordOfPerm_eq_webMixingMatrix (R : Type*) [Field R] [CharZero R]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    eulerianProj (wordOfPerm R σ) =
      ∑ τ : Equiv.Perm (Fin n), webMixingMatrix R n σ τ • wordOfPerm R τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim σ 1]
  · rw [eulerianProj_wordOfPerm hn]
    have hn0 : n ≠ 0 := by omega
    rw [← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [webMixingMatrix_apply, hn0]

private lemma adjointEulerianProj_wordOfPerm_eq_webMixingMatrix (R : Type*) [Field R] [CharZero R]
    (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    adjointEulerianProj (wordOfPerm R τ) =
      ∑ σ : Equiv.Perm (Fin n), webMixingMatrix R n σ τ • wordOfPerm R σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim τ 1]
  · rw [adjointEulerianProj_wordOfPerm hn]
    have hn0 : n ≠ 0 := by omega
    let φ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun σ ↦ σ⁻¹ * τ
        invFun := fun ρ ↦ τ * ρ⁻¹
        left_inv := fun σ ↦ by simp
        right_inv := fun ρ ↦ by simp [mul_assoc] }
    rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [φ, webMixingMatrix_apply, hn0]

/-- Right multiplication `x ᵥ* webMixingMatrix R n` implements `eulerianProj` on the
multilinear subspace `E_n`. -/
theorem webMixingMatrix_vecMul_eq_eulerianProj (R : Type*) [Field R] [CharZero R] (n : ℕ)
    (x : Equiv.Perm (Fin n) → R) :
    (multilinearEquiv R n (Matrix.vecMul x (webMixingMatrix R n)) : FreeAlgebra R (Fin n)) =
      eulerianProj (multilinearEquiv R n x).1 := by
  rw [multilinearEquiv_apply_coe, multilinearEquiv_apply_coe, map_sum]
  simp_rw [Matrix.vecMul, dotProduct, map_smul, eulerianProj_wordOfPerm_eq_webMixingMatrix,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_smul

/-- Left multiplication `webMixingMatrix R n *ᵥ x` implements `adjointEulerianProj` on the
multilinear subspace `E_n`. -/
theorem webMixingMatrix_mulVec_eq_adjointEulerianProj (R : Type*) [Field R] [CharZero R] (n : ℕ)
    (x : Equiv.Perm (Fin n) → R) :
    (multilinearEquiv R n ((webMixingMatrix R n).mulVec x) : FreeAlgebra R (Fin n)) =
      adjointEulerianProj (multilinearEquiv R n x).1 := by
  rw [multilinearEquiv_apply_coe, multilinearEquiv_apply_coe, map_sum]
  simp_rw [Matrix.mulVec, dotProduct, map_smul, adjointEulerianProj_wordOfPerm_eq_webMixingMatrix,
    Finset.smul_sum, smul_smul, mul_comm (webMixingMatrix R n _ _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_smul

/-- Idempotence of the Wilson-line web-mixing matrix:
`(webMixingMatrix R n)^2 = webMixingMatrix R n` over any field of characteristic zero, deduced
directly from `eulerianProj_idem`. -/
theorem webMixingMatrix_sq (R : Type*) [Field R] [CharZero R] (n : ℕ) :
    webMixingMatrix R n ^ 2 = webMixingMatrix R n := by
  rw [sq]
  ext σ τ
  have hidem := congr_arg (wordPairing (wordOfPerm R τ)) (eulerianProj_idem (wordOfPerm R σ))
  rw [eulerianProj_wordOfPerm_eq_webMixingMatrix R n σ] at hidem
  have hlhs :
      wordPairing (wordOfPerm R τ)
          (eulerianProj (∑ μ : Equiv.Perm (Fin n), webMixingMatrix R n σ μ • wordOfPerm R μ)) =
        (webMixingMatrix R n * webMixingMatrix R n) σ τ := by
    rw [map_sum, Matrix.mul_apply]
    simp only [map_smul, eulerianProj_wordOfPerm_eq_webMixingMatrix, map_sum,
      wordPairing_wordOfPerm, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hrhs :
      wordPairing (wordOfPerm R τ)
          (∑ μ : Equiv.Perm (Fin n), webMixingMatrix R n σ μ • wordOfPerm R μ) =
        webMixingMatrix R n σ τ := by
    rw [map_sum]
    simp only [map_smul, wordPairing_wordOfPerm, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← hlhs, ← hrhs]
  exact hidem

end Papers.arxiv_2609_40291
