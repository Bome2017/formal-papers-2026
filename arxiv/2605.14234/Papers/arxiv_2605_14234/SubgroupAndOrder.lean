module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah MacAulay, "Group Theory of the
   Kolakoski Sequence", arXiv:2605.14234, https://arxiv.org/abs/2605.14234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14234.DihedralStructure

/-!
# The Inclusion `K_n^{p,q} ≤ J_n^{p,q}`, Conjecture 1, and Order of `J_n^{p,q}`

This module formalizes Sections 3.3 and 3.4 (order of `J_n^{p,q}`) of Noah MacAulay's preprint
*"Group Theory of the Kolakoski Sequence"* (`arXiv:2605.14234`):

1. **Element `y_n` and Theorem 2 (`K_n^{p,q} ≤ J_n^{p,q}`)**:
   - `yElem p q n : AutOp n` (`y_n = (0, [p]_{n-1}, [q]_{n-1})`), satisfying `[p]_n = y_n^p f_n`
     and `[q]_n = y_n^q f_n` where `f_n = flipRoot (n - 1)`.
   - `theorem2_mem_psiVal_deltaVal`: for `Odd (p + q)` and `1 ≤ n`,
     `y_n, [p]_n, [q]_n ∈ J_n^{p,q}`, `ψ_n(y_n) = 1`, `ψ_n([p]_n) = p`, `ψ_n([q]_n) = q`,
     `Δ_n(y_n) = (0, p - q)`, `Δ_n([p]_n) = (1, p(p - q))`, `Δ_n([q]_n) = (1, q(p - q))`.
   - `KGroup_le_JGroup`: `K_n^{p,q} ≤ J_n^{p,q}` for every `n : ℕ`.
   - `EqualSubgroupsConjecture` (Conjecture 1): `K_n^{p,q} = J_n^{p,q}` for positive `p, q` with
     `Odd (p + q)` and `1 ≤ n`, proved unconditionally at depths `n = 1, 2, 3`.
2. **Surjectivity of `Δ_n`, cardinality recurrence, and closed-form order**:
   - Lemma 3 (`deltaHom_surjective`): `Δ_n : J_n^{p,q} →* Dih (2 ^ (n / 2))` is surjective for
     `1 ≤ n`.
   - Lemma 4 (`natCard_JGroup_recurrence`):
     `|J_n| = 2 |J_{n-1}|^2 / |Dih (2 ^ ((n - 1) / 2))|` for `2 ≤ n`.
   - Corollary 2 (`natCard_JGroup_eq_two_pow_jGroupExp`, `natCard_JGroup_eq_two_pow_ceil`):
     `|J_n| = 2 ^ ⌈(2^n + 3n) / 6⌉` for `1 ≤ n`, with `jGroupExp_table` verifying `n = 1..12`.

## Main declarations

- `Papers.arxiv_2605_14234.yElem`,
  `Papers.arxiv_2605_14234.genP_eq_yElem_pow_mul_flipRoot`,
  `Papers.arxiv_2605_14234.genQ_eq_yElem_pow_mul_flipRoot`
- `Papers.arxiv_2605_14234.flipRoot_mem_JGroup`, `Papers.arxiv_2605_14234.yElem_mem_JGroup`,
  `Papers.arxiv_2605_14234.genP_mem_JGroup`, `Papers.arxiv_2605_14234.genQ_mem_JGroup`,
  `Papers.arxiv_2605_14234.theorem2_mem_psiVal_deltaVal`,
  `Papers.arxiv_2605_14234.KGroup_le_JGroup`
- `Papers.arxiv_2605_14234.EqualSubgroupsConjecture`,
  `Papers.arxiv_2605_14234.KGroup_eq_JGroup_one`,
  `Papers.arxiv_2605_14234.KGroup_eq_JGroup_two`,
  `Papers.arxiv_2605_14234.KGroup_eq_JGroup_three`
- `Papers.arxiv_2605_14234.deltaHom_surjective`,
  `Papers.arxiv_2605_14234.natCard_JGroup_mul_card_dih`,
  `Papers.arxiv_2605_14234.natCard_JGroup_recurrence`,
  `Papers.arxiv_2605_14234.jGroupExp`,
  `Papers.arxiv_2605_14234.natCard_JGroup_eq_two_pow_jGroupExp`,
  `Papers.arxiv_2605_14234.natCard_JGroup_eq_two_pow_ceil`,
  `Papers.arxiv_2605_14234.jGroupExp_table`,
  `Papers.arxiv_2605_14234.natCard_JGroup_table`

## Source correspondence

- `kolakoski.tex` (`arXiv:2605.14234`):
  - Section 3.3 Theorem 2 and Conjecture 1 (`\label{conj}`).
  - Section 3.4 Lemma 3, Lemma 4, Corollary 2, and the `log_2 |J_n|` values of the GAP
    comparison table for `n = 1..12`.
-/

@[expose] public section

namespace Papers.arxiv_2605_14234

/-! ### 1. The Element `y_n`, Pure Root Flip `f_n`, and Theorem 2 (`K_n ≤ J_n`) -/

section Theorem2

/-- Auxiliary element `y_n : AutOp n` (`kolakoski.tex` line 574), defined by `y_0 = 1` and
`y_{n+1} = (0, [p]_n, [q]_n)`. -/
def yElem (p q : ℕ) : (n : ℕ) → AutOp n
  | 0 => 1
  | n + 1 => wreathMkOp 0 (genP p q n) (genQ p q n)

@[simp, grind =]
theorem yElem_zero (p q : ℕ) : yElem p q 0 = 1 := rfl

@[simp, grind =]
theorem yElem_succ (p q n : ℕ) :
    yElem p q (n + 1) = wreathMkOp 0 (genP p q n) (genQ p q n) := rfl

@[grind =]
theorem rootFlip_yElem (p q n : ℕ) : rootFlip (yElem p q (n + 1)) = 0 := by simp

@[grind =]
theorem leftSub_yElem (p q n : ℕ) : leftSub (yElem p q (n + 1)) = genP p q n := by simp

@[grind =]
theorem rightSub_yElem (p q n : ℕ) : rightSub (yElem p q (n + 1)) = genQ p q n := by simp

@[grind =]
theorem yElem_one (p q : ℕ) : yElem p q 1 = 1 := by
  refine ext_op ?_ ?_ ?_ <;> simp

theorem yElem_pow (p q n k : ℕ) :
    yElem p q (n + 1) ^ k = wreathMkOp 0 (genP p q n ^ k) (genQ p q n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, yElem_succ, wreathMkOp_zero_mul, ← pow_succ, ← pow_succ]

/-- Generator `[p]_{n+1}` factors as `y_{n+1} ^ p * f_{n+1}`. -/
theorem genP_eq_yElem_pow_mul_flipRoot (p q n : ℕ) :
    genP p q (n + 1) = yElem p q (n + 1) ^ p * flipRoot n := by
  rw [yElem_pow, flipRoot_def, wreathMkOp_zero_mul, mul_one, mul_one, genP_succ]

/-- Generator `[q]_{n+1}` factors as `y_{n+1} ^ q * f_{n+1}`. -/
theorem genQ_eq_yElem_pow_mul_flipRoot (p q n : ℕ) :
    genQ p q (n + 1) = yElem p q (n + 1) ^ q * flipRoot n := by
  rw [yElem_pow, flipRoot_def, wreathMkOp_zero_mul, mul_one, mul_one, genQ_succ]

@[simp]
theorem psiVal_flipRoot (p q : ℕ) : ∀ n : ℕ, psiVal p q (n + 1) (flipRoot n) = 0
  | 0 => rfl
  | 1 => by simp [psiVal_two]
  | k + 2 => by
    by_cases hodd : Odd (k + 3)
    · rw [psiVal_odd hodd, leftSub_flipRoot, rightSub_flipRoot, psiVal_one_elem, add_zero,
        map_zero, zero_mul]
    · have heven : Even (k + 3) := Nat.not_odd_iff_even.mp hodd
      rcases k with _ | j
      · exact absurd heven (by decide)
      · rw [psiVal_even heven, leftSub_flipRoot, rightSub_flipRoot, leftSub_one, rootFlip_one,
          psiVal_one_elem]
        simp

@[simp]
theorem deltaVal_flipRoot (p q : ℕ) : ∀ n : ℕ, deltaVal p q (n + 1) (flipRoot n) = mkDih 1 0
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    by_cases hodd : Odd (k + 3)
    · rw [deltaVal_odd hodd, rootFlip_flipRoot, leftSub_flipRoot, rightSub_flipRoot,
        psiVal_one_elem, sub_self, map_zero]
    · have heven : Even (k + 3) := Nat.not_odd_iff_even.mp hodd
      rcases k with _ | j
      · exact absurd heven (by decide)
      · rw [deltaVal_even heven, rootFlip_flipRoot, rightSub_flipRoot, psiVal_flipRoot p q (j + 3),
          psiVal_one_elem, mul_zero, map_zero, map_zero, sub_self]

theorem flipRoot_mem_JGroup {p q : ℕ} (hpq : Odd (p + q)) :
    ∀ n : ℕ, flipRoot n ∈ JGroup p q hpq (n + 1)
  | 0 => trivial
  | 1 => by
    rw [mem_JGroup_iff, isInJ_two, leftSub_flipRoot, rightSub_flipRoot]
  | k + 2 => by
    rw [mem_JGroup_iff, isInJ_succ_three, leftSub_flipRoot, rightSub_flipRoot,
      deltaVal_one_elem, phiDih_one]
    exact ⟨(JGroup p q hpq (k + 2)).one_mem, (JGroup p q hpq (k + 2)).one_mem, rfl⟩

private lemma zmod2_eq_zero_or_one_local (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sub_odd_of_add_odd {p q : ℕ} (hpq : Odd (p + q)) :
    (p : ZMod 2) - (q : ZMod 2) = 1 := by
  have hpq2 : ((p + q : ℕ) : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hpq
    rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul,
      zero_add, Nat.cast_one]
  rcases zmod2_eq_zero_or_one_local (p : ZMod 2) with hp | hp <;>
    rcases zmod2_eq_zero_or_one_local (q : ZMod 2) with hq | hq
  · exfalso; simp [hp, hq] at hpq2
  · rw [hp, hq]; decide
  · rw [hp, hq]; decide
  · exfalso; simp [hp, hq] at hpq2

private lemma two_mul_p_add_q_sub {p q k : ℕ} :
    (2 : ZMod (2 ^ k)) * ((p : ZMod (2 ^ k)) * ((p : ZMod (2 ^ k)) + (q : ZMod (2 ^ k)))) -
        ((p + q : ℕ) : ZMod (2 ^ k)) * ((p : ZMod (2 ^ k)) - (q : ZMod (2 ^ k))) =
      ((p + q : ℕ) : ZMod (2 ^ k)) ^ 2 := by
  push_cast
  ring

private lemma zmodPowEq_natCast_local {a b : ℕ} (h : a = b) (m : ℕ) :
    zmodPowEq h (m : ZMod (2 ^ a)) = (m : ZMod (2 ^ b)) := by
  subst h; rfl

private lemma twiceCast_mul_add_eq {p q k : ℕ} :
    twiceCast (k := k)
        ((p : ZMod (2 ^ k)) * (p : ZMod (2 ^ k)) + (q : ZMod (2 ^ k)) * (p : ZMod (2 ^ k))) =
      2 * ((p : ZMod (2 ^ (k + 1))) * ((p : ZMod (2 ^ (k + 1))) + (q : ZMod (2 ^ (k + 1))))) := by
  have h1 : (p : ZMod (2 ^ k)) * (p : ZMod (2 ^ k)) + (q : ZMod (2 ^ k)) * (p : ZMod (2 ^ k)) =
      ((p * p + q * p : ℕ) : ZMod (2 ^ k)) := by
    push_cast; rfl
  rw [h1, twiceCast_natCast]
  push_cast
  ring

private lemma theorem2_aux {p q : ℕ} (hpq : Odd (p + q)) :
    ∀ n : ℕ,
      (yElem p q (n + 1) ∈ JGroup p q hpq (n + 1) ∧
        genP p q (n + 1) ∈ JGroup p q hpq (n + 1) ∧
        genQ p q (n + 1) ∈ JGroup p q hpq (n + 1)) ∧
      (psiVal p q (n + 1) (yElem p q (n + 1)) = 1 ∧
        psiVal p q (n + 1) (genP p q (n + 1)) = (p : ZMod (2 ^ ((n + 1) / 2))) ∧
        psiVal p q (n + 1) (genQ p q (n + 1)) = (q : ZMod (2 ^ ((n + 1) / 2)))) ∧
      (deltaVal p q (n + 1) (yElem p q (n + 1)) =
          mkDih 0 ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2)))) ∧
        deltaVal p q (n + 1) (genP p q (n + 1)) =
          mkDih 1 ((p : ZMod (2 ^ ((n + 1) / 2))) *
            ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2))))) ∧
        deltaVal p q (n + 1) (genQ p q (n + 1)) =
          mkDih 1 ((q : ZMod (2 ^ ((n + 1) / 2))) *
            ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2)))))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have derive_PQ :
        yElem p q (n + 1) ∈ JGroup p q hpq (n + 1) →
        psiVal p q (n + 1) (yElem p q (n + 1)) = 1 →
        deltaVal p q (n + 1) (yElem p q (n + 1)) =
          mkDih 0 ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2)))) →
        (yElem p q (n + 1) ∈ JGroup p q hpq (n + 1) ∧
          genP p q (n + 1) ∈ JGroup p q hpq (n + 1) ∧
          genQ p q (n + 1) ∈ JGroup p q hpq (n + 1)) ∧
        (psiVal p q (n + 1) (yElem p q (n + 1)) = 1 ∧
          psiVal p q (n + 1) (genP p q (n + 1)) = (p : ZMod (2 ^ ((n + 1) / 2))) ∧
          psiVal p q (n + 1) (genQ p q (n + 1)) = (q : ZMod (2 ^ ((n + 1) / 2)))) ∧
        (deltaVal p q (n + 1) (yElem p q (n + 1)) =
            mkDih 0 ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2)))) ∧
          deltaVal p q (n + 1) (genP p q (n + 1)) =
            mkDih 1 ((p : ZMod (2 ^ ((n + 1) / 2))) *
              ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2))))) ∧
          deltaVal p q (n + 1) (genQ p q (n + 1)) =
            mkDih 1 ((q : ZMod (2 ^ ((n + 1) / 2))) *
              ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2)))))) := by
      intro hyJ hyψ hyΔ
      have hfJ := flipRoot_mem_JGroup hpq n
      have hpJ : genP p q (n + 1) ∈ JGroup p q hpq (n + 1) := by
        rw [genP_eq_yElem_pow_mul_flipRoot]
        exact (JGroup p q hpq (n + 1)).mul_mem ((JGroup p q hpq (n + 1)).pow_mem hyJ p) hfJ
      have hqJ : genQ p q (n + 1) ∈ JGroup p q hpq (n + 1) := by
        rw [genQ_eq_yElem_pow_mul_flipRoot]
        exact (JGroup p q hpq (n + 1)).mul_mem ((JGroup p q hpq (n + 1)).pow_mem hyJ q) hfJ
      have hpψ : psiVal p q (n + 1) (genP p q (n + 1)) = (p : ZMod (2 ^ ((n + 1) / 2))) := by
        rw [genP_eq_yElem_pow_mul_flipRoot,
          psiVal_mul ((JGroup p q hpq (n + 1)).pow_mem hyJ p) hfJ,
          psiVal_pow hyJ p, hyψ, psiVal_flipRoot, mul_one, add_zero]
      have hqψ : psiVal p q (n + 1) (genQ p q (n + 1)) = (q : ZMod (2 ^ ((n + 1) / 2))) := by
        rw [genQ_eq_yElem_pow_mul_flipRoot,
          psiVal_mul ((JGroup p q hpq (n + 1)).pow_mem hyJ q) hfJ,
          psiVal_pow hyJ q, hyψ, psiVal_flipRoot, mul_one, add_zero]
      have hpowΔ : ∀ k : ℕ, deltaVal p q (n + 1) (yElem p q (n + 1) ^ k * flipRoot n) =
          mkDih 1 ((k : ZMod (2 ^ ((n + 1) / 2))) *
            ((p : ZMod (2 ^ ((n + 1) / 2))) - (q : ZMod (2 ^ ((n + 1) / 2))))) := by
        intro k
        have hd := deltaVal_mul ((JGroup p q hpq (n + 1)).pow_mem hyJ k) hfJ
        have hpow : deltaVal p q (n + 1) (yElem p q (n + 1) ^ k) =
            deltaVal p q (n + 1) (yElem p q (n + 1)) ^ k := by
          change deltaHom p q hpq (n + 1) (⟨yElem p q (n + 1), hyJ⟩ ^ k) = _
          rw [map_pow, deltaHom_apply]
        rw [hd, hpow, hyΔ, deltaVal_flipRoot, mkDih_zero_pow, mkDih_mul, ite_eq_left rfl,
          zero_add, add_zero]
      refine ⟨⟨hyJ, hpJ, hqJ⟩, ⟨hyψ, hpψ, hqψ⟩, ⟨hyΔ, ?_, ?_⟩⟩
      · rw [genP_eq_yElem_pow_mul_flipRoot]; exact hpowΔ p
      · rw [genQ_eq_yElem_pow_mul_flipRoot]; exact hpowΔ q
    rcases n with _ | _ | m
    · have : Subsingleton (ZMod (2 ^ ((0 + 1) / 2))) := by
        rw [show (0 + 1) / 2 = 0 from rfl, pow_zero]
        infer_instance
      refine derive_PQ trivial (Subsingleton.elim _ _) (ext_dih rfl (Subsingleton.elim _ _))
    · have hyJ : yElem p q 2 ∈ JGroup p q hpq 2 := by
        rw [mem_JGroup_iff, isInJ_two, leftSub_yElem, rightSub_yElem, genP_one, genQ_one]
      have hyψ : psiVal p q 2 (yElem p q 2) = 1 := by
        rw [psiVal_two, leftSub_yElem, genP_one, rootFlip_flipRoot, ite_eq_left rfl]
      have hyΔ : deltaVal p q 2 (yElem p q 2) =
          mkDih 0 ((p : ZMod (2 ^ (2 / 2))) - (q : ZMod (2 ^ (2 / 2)))) := by
        rw [deltaVal_two, rootFlip_yElem, hyψ]
        refine ext_dih rfl ?_
        simp only [dihX_mkDih]
        exact (sub_odd_of_add_odd hpq).symm
      exact derive_PQ hyJ hyψ hyΔ
    · have ih1 := ih (m + 1) (by omega)
      have hyJ : yElem p q (m + 3) ∈ JGroup p q hpq (m + 3) := by
        rw [mem_JGroup_iff, isInJ_succ_three, leftSub_yElem, rightSub_yElem]
        refine ⟨ih1.1.2.1, ih1.1.2.2, ?_⟩
        rw [ih1.2.2.2.1, ih1.2.2.2.2, phiDih_def]
        refine ext_dih rfl ?_
        simp only [dihX_mkDih, dihF_mkDih, ↓reduceIte]
        push_cast
        ring
      have hyψ : psiVal p q (m + 3) (yElem p q (m + 3)) = 1 := by
        by_cases hodd : Odd (m + 3)
        · rw [psiVal_odd hodd, leftSub_yElem, rightSub_yElem, ih1.2.1.2.1, ih1.2.1.2.2,
            ← Nat.cast_add, zmodPowEq_natCast_local]
          exact ZMod.mul_inv_of_unit _ (isUnit_sum_pow_two hpq ((m + 3) / 2))
        · have heven : Even (m + 3) := Nat.not_odd_iff_even.mp hodd
          rcases m with _ | k
          · exact absurd heven (by decide)
          · have ih2 := ih (k + 1) (by omega)
            rw [psiVal_even heven, leftSub_yElem, rightSub_yElem, leftSub_genP, leftSub_genQ,
              rootFlip_genP, ite_eq_left rfl]
            have hLL : psiVal p q (k + 2) (genP p q (k + 2) ^ p) =
                (p : ZMod (2 ^ ((k + 2) / 2))) * (p : ZMod (2 ^ ((k + 2) / 2))) := by
              rw [psiVal_pow ih2.1.2.1 p, ih2.2.1.2.1]
            have hRL : psiVal p q (k + 2) (genP p q (k + 2) ^ q) =
                (q : ZMod (2 ^ ((k + 2) / 2))) * (p : ZMod (2 ^ ((k + 2) / 2))) := by
              rw [psiVal_pow ih2.1.2.1 q, ih2.2.1.2.1]
            have hdiv : (k + 2) / 2 + 1 = (k + 4) / 2 := by
              have := Nat.even_iff.mp heven
              omega
            rw [hLL, hRL, twiceCast_mul_add_eq]
            have hcast2 : zmodPowEq hdiv
                (2 * ((p : ZMod (2 ^ ((k + 2) / 2 + 1))) *
                  ((p : ZMod (2 ^ ((k + 2) / 2 + 1))) + (q : ZMod (2 ^ ((k + 2) / 2 + 1)))))) =
                2 * ((p : ZMod (2 ^ ((k + 4) / 2))) *
                  ((p : ZMod (2 ^ ((k + 4) / 2))) + (q : ZMod (2 ^ ((k + 4) / 2))))) := by
              have hnat : 2 * ((p : ZMod (2 ^ ((k + 2) / 2 + 1))) *
                    ((p : ZMod (2 ^ ((k + 2) / 2 + 1))) +
                      (q : ZMod (2 ^ ((k + 2) / 2 + 1))))) =
                  ((2 * (p * (p + q)) : ℕ) : ZMod (2 ^ ((k + 2) / 2 + 1))) := by
                push_cast; rfl
              rw [hnat, zmodPowEq_natCast_local hdiv]
              push_cast; rfl
            rw [hcast2, two_mul_p_add_q_sub]
            exact ZMod.mul_inv_of_unit _ ((isUnit_sum_pow_two hpq ((k + 4) / 2)).pow 2)
      have hyΔ : deltaVal p q (m + 3) (yElem p q (m + 3)) =
          mkDih 0 ((p : ZMod (2 ^ ((m + 3) / 2))) - (q : ZMod (2 ^ ((m + 3) / 2)))) := by
        by_cases hodd : Odd (m + 3)
        · rw [deltaVal_odd hodd, rootFlip_yElem, leftSub_yElem, rightSub_yElem,
            ih1.2.1.2.1, ih1.2.1.2.2, map_sub, zmodPowEq_natCast_local, zmodPowEq_natCast_local]
        · have heven : Even (m + 3) := Nat.not_odd_iff_even.mp hodd
          rcases m with _ | k
          · exact absurd heven (by decide)
          · rw [deltaVal_even heven, rootFlip_yElem, rightSub_yElem, hyψ, mul_one,
              ih1.2.1.2.2, twiceCast_natCast]
            have heq : (k + 3) / 2 + 1 = (k + 4) / 2 := by
              have := Nat.even_iff.mp heven
              omega
            rw [zmodPowEq_natCast_local heq]
            refine ext_dih rfl ?_
            simp only [dihX_mkDih]
            push_cast
            ring
      exact derive_PQ hyJ hyψ hyΔ

theorem yElem_mem_JGroup {p q : ℕ} (hpq : Odd (p + q)) :
    ∀ {n : ℕ}, 1 ≤ n → yElem p q n ∈ JGroup p q hpq n
  | 0, hn => absurd hn (by omega)
  | m + 1, _ => (theorem2_aux hpq m).1.1

theorem genP_mem_JGroup {p q : ℕ} (hpq : Odd (p + q)) :
    ∀ n : ℕ, genP p q n ∈ JGroup p q hpq n
  | 0 => trivial
  | m + 1 => (theorem2_aux hpq m).1.2.1

theorem genQ_mem_JGroup {p q : ℕ} (hpq : Odd (p + q)) :
    ∀ n : ℕ, genQ p q n ∈ JGroup p q hpq n
  | 0 => trivial
  | m + 1 => (theorem2_aux hpq m).1.2.2

@[simp]
theorem psiVal_yElem {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    psiVal p q n (yElem p q n) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (theorem2_aux hpq m).2.1.1

@[simp]
theorem psiVal_genP {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    psiVal p q n (genP p q n) = (p : ZMod (2 ^ (n / 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (theorem2_aux hpq m).2.1.2.1

@[simp]
theorem psiVal_genQ {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    psiVal p q n (genQ p q n) = (q : ZMod (2 ^ (n / 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (theorem2_aux hpq m).2.1.2.2

@[simp]
theorem deltaVal_yElem {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    deltaVal p q n (yElem p q n) =
      mkDih 0 ((p : ZMod (2 ^ (n / 2))) - (q : ZMod (2 ^ (n / 2)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (theorem2_aux hpq m).2.2.1

@[simp]
theorem deltaVal_genP {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    deltaVal p q n (genP p q n) =
      mkDih 1 ((p : ZMod (2 ^ (n / 2))) *
        ((p : ZMod (2 ^ (n / 2))) - (q : ZMod (2 ^ (n / 2))))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (theorem2_aux hpq m).2.2.2.1

@[simp]
theorem deltaVal_genQ {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    deltaVal p q n (genQ p q n) =
      mkDih 1 ((q : ZMod (2 ^ (n / 2))) *
        ((p : ZMod (2 ^ (n / 2))) - (q : ZMod (2 ^ (n / 2))))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (theorem2_aux hpq m).2.2.2.2

/-- Theorem 2 (`kolakoski.tex` lines 576–586): for all `n ≥ 1` and `Odd (p + q)`,
`(a)` `y_n, [p]_n, [q]_n ∈ J_n^{p,q}`,
`(b)` `ψ_n(y_n) = 1`, `ψ_n([p]_n) = p`, `ψ_n([q]_n) = q`,
`(c)` `Δ_n(y_n) = (0, p - q)`, `Δ_n([p]_n) = (1, p(p - q))`, `Δ_n([q]_n) = (1, q(p - q))`. -/
theorem theorem2_mem_psiVal_deltaVal {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    (yElem p q n ∈ JGroup p q hpq n ∧
      genP p q n ∈ JGroup p q hpq n ∧
      genQ p q n ∈ JGroup p q hpq n) ∧
    (psiVal p q n (yElem p q n) = 1 ∧
      psiVal p q n (genP p q n) = (p : ZMod (2 ^ (n / 2))) ∧
      psiVal p q n (genQ p q n) = (q : ZMod (2 ^ (n / 2)))) ∧
    (deltaVal p q n (yElem p q n) =
        mkDih 0 ((p : ZMod (2 ^ (n / 2))) - (q : ZMod (2 ^ (n / 2)))) ∧
      deltaVal p q n (genP p q n) =
        mkDih 1 ((p : ZMod (2 ^ (n / 2))) *
          ((p : ZMod (2 ^ (n / 2))) - (q : ZMod (2 ^ (n / 2))))) ∧
      deltaVal p q n (genQ p q n) =
        mkDih 1 ((q : ZMod (2 ^ (n / 2))) *
          ((p : ZMod (2 ^ (n / 2))) - (q : ZMod (2 ^ (n / 2)))))) :=
  ⟨⟨yElem_mem_JGroup hpq hn, genP_mem_JGroup hpq n, genQ_mem_JGroup hpq n⟩,
    ⟨psiVal_yElem hpq hn, psiVal_genP hpq hn, psiVal_genQ hpq hn⟩,
    ⟨deltaVal_yElem hpq hn, deltaVal_genP hpq hn, deltaVal_genQ hpq hn⟩⟩

/-- Every transformation group `K_n^{p,q}` is a subgroup of `J_n^{p,q}` when `p + q` is odd. -/
theorem KGroup_le_JGroup (p q : ℕ) (hpq : Odd (p + q)) (n : ℕ) :
    KGroup p q n ≤ JGroup p q hpq n := by
  rw [KGroup_def, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact genP_mem_JGroup hpq n
  · exact genQ_mem_JGroup hpq n

end Theorem2

/-! ### 2. Conjecture 1 (`K_n^{p,q} = J_n^{p,q}`) and Small-Depth Equality -/

section EqualSubgroups

/-- Conjecture 1 (`\label{conj}`, `kolakoski.tex` line 611): for all positive integers `p, q`
with `p + q` odd and every `n ≥ 1`, `K_n^{p,q} = J_n^{p,q}`. -/
def EqualSubgroupsConjecture : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q → ∀ (hpq : Odd (p + q)) (n : ℕ), 1 ≤ n →
    KGroup p q n = JGroup p q hpq n

/-- Definitional unfolding of `EqualSubgroupsConjecture`. -/
theorem equalSubgroupsConjecture_def :
    EqualSubgroupsConjecture =
      (∀ (p q : ℕ), 0 < p → 0 < q → ∀ (hpq : Odd (p + q)) (n : ℕ), 1 ≤ n →
        KGroup p q n = JGroup p q hpq n) := rfl

/-- Equivalence characterization of `EqualSubgroupsConjecture`. -/
theorem equalSubgroupsConjecture_iff :
    EqualSubgroupsConjecture ↔
      ∀ (p q : ℕ), 0 < p → 0 < q → ∀ (hpq : Odd (p + q)) (n : ℕ), 1 ≤ n →
        KGroup p q n = JGroup p q hpq n := Iff.rfl

private lemma flipRoot_zero_pow_even {k : ℕ} (hk : Even k) : flipRoot 0 ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, pow_mul, flipRoot_sq, one_pow]

private lemma flipRoot_zero_pow_odd {k : ℕ} (hk : Odd k) : flipRoot 0 ^ k = flipRoot 0 := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_add, pow_one, pow_mul, flipRoot_sq, one_pow, one_mul]

private lemma odd_iff_not_even_add_odd {p q : ℕ} (hpq : Odd (p + q)) :
    (Even p → Odd q) ∧ (Odd p → Even q) := by
  obtain ⟨k, hk⟩ := hpq
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨k - a, ?_⟩
    omega
  · rintro ⟨a, ha⟩
    refine ⟨k - a, ?_⟩
    omega

private lemma genP_genQ_two_cases {p q : ℕ} (hpq : Odd (p + q)) :
    (genP p q 2 = wreathMkOp 1 (flipRoot 0) (flipRoot 0) ∧ genQ p q 2 = flipRoot 1) ∨
      (genP p q 2 = flipRoot 1 ∧ genQ p q 2 = wreathMkOp 1 (flipRoot 0) (flipRoot 0)) := by
  rw [genP_succ p q 1, genQ_succ p q 1, genP_one, genQ_one, flipRoot_def 1]
  rcases Nat.even_or_odd p with hp | hp
  · have hq : Odd q := (odd_iff_not_even_add_odd hpq).1 hp
    right
    rw [flipRoot_zero_pow_even hp, flipRoot_zero_pow_odd hq]
    exact ⟨rfl, rfl⟩
  · have hq : Even q := (odd_iff_not_even_add_odd hpq).2 hp
    left
    rw [flipRoot_zero_pow_odd hp, flipRoot_zero_pow_even hq]
    exact ⟨rfl, rfl⟩

private lemma autOp_one_eq_one_or_flipRoot (a : AutOp 1) : a = 1 ∨ a = flipRoot 0 := by
  rcases zmod2_eq_zero_or_one_local (rootFlip a) with h | h
  · left; exact ext_op h (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · right; exact ext_op h (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private lemma autOp_two_sq_eq_one_of_J {p q : ℕ} (hpq : Odd (p + q)) {a : AutOp 2}
    (ha : a ∈ JGroup p q hpq 2) : a ^ 2 = 1 := by
  rw [mem_JGroup_iff, isInJ_two] at ha
  have haL : leftSub a = 1 ∨ leftSub a = flipRoot 0 := autOp_one_eq_one_or_flipRoot (leftSub a)
  rw [sq]
  rcases zmod2_eq_zero_or_one_local (rootFlip a) with hf | hf <;>
    rcases haL with hL | hL
  · have ha1 : a = 1 := by refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← ha]
    rw [ha1, mul_one]
  · refine ext_op ?_ ?_ ?_
    · simp [hf]
    · rw [leftSub_mul_of_zero hf, hL, ← sq, flipRoot_sq, leftSub_one]
    · rw [rightSub_mul_of_zero hf, ← ha, hL, ← sq, flipRoot_sq, rightSub_one]
  · refine ext_op ?_ ?_ ?_
    · rw [rootFlip_mul, hf, rootFlip_one]; decide
    · rw [leftSub_mul_of_one hf, ← ha, hL, mul_one, leftSub_one]
    · rw [rightSub_mul_of_one hf, ← ha, hL, mul_one, rightSub_one]
  · refine ext_op ?_ ?_ ?_
    · rw [rootFlip_mul, hf, rootFlip_one]; decide
    · rw [leftSub_mul_of_one hf, ← ha, hL, ← sq, flipRoot_sq, leftSub_one]
    · rw [rightSub_mul_of_one hf, ← ha, hL, ← sq, flipRoot_sq, rightSub_one]

/-- Conjecture 1 holds unconditionally at depth `n = 1` for all `Odd (p + q)`. -/
theorem KGroup_eq_JGroup_one {p q : ℕ} (hpq : Odd (p + q)) :
    KGroup p q 1 = JGroup p q hpq 1 := by
  refine le_antisymm (KGroup_le_JGroup p q hpq 1) fun g _ ↦ ?_
  rcases autOp_one_eq_one_or_flipRoot g with rfl | rfl
  · exact (KGroup p q 1).one_mem
  · rw [← genP_one p q]
    exact genP_mem_KGroup p q 1

/-- Conjecture 1 holds unconditionally at depth `n = 2` for all `Odd (p + q)`. -/
theorem KGroup_eq_JGroup_two {p q : ℕ} (hpq : Odd (p + q)) :
    KGroup p q 2 = JGroup p q hpq 2 := by
  refine le_antisymm (KGroup_le_JGroup p q hpq 2) fun g hg ↦ ?_
  have hu : wreathMkOp 1 (flipRoot 0) (flipRoot 0) ∈ KGroup p q 2 := by
    rcases genP_genQ_two_cases hpq with ⟨hp, _⟩ | ⟨_, hq⟩
    · rw [← hp]; exact genP_mem_KGroup p q 2
    · rw [← hq]; exact genQ_mem_KGroup p q 2
  have hv : flipRoot 1 ∈ KGroup p q 2 := by
    rcases genP_genQ_two_cases hpq with ⟨_, hq⟩ | ⟨hp, _⟩
    · rw [← hq]; exact genQ_mem_KGroup p q 2
    · rw [← hp]; exact genP_mem_KGroup p q 2
  have huv : wreathMkOp 0 (flipRoot 0) (flipRoot 0) ∈ KGroup p q 2 := by
    have hmul : wreathMkOp 1 (flipRoot 0) (flipRoot 0) * flipRoot 1 =
        wreathMkOp 0 (flipRoot 0) (flipRoot 0) := by
      rw [flipRoot_def 1, wreathMkOp_one_mul, mul_one, show (1 + 1 : ZMod 2) = 0 by decide]
    rw [← hmul]
    exact (KGroup p q 2).mul_mem hu hv
  rw [mem_JGroup_iff, isInJ_two] at hg
  rcases zmod2_eq_zero_or_one_local (rootFlip g) with hf | hf <;>
    rcases autOp_one_eq_one_or_flipRoot (leftSub g) with hL | hL
  · have hg1 : g = 1 := by refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← hg]
    rw [hg1]; exact (KGroup p q 2).one_mem
  · have hguv : g = wreathMkOp 0 (flipRoot 0) (flipRoot 0) := by
      refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← hg]
    rw [hguv]; exact huv
  · have hgv : g = flipRoot 1 := by
      refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← hg]
    rw [hgv]; exact hv
  · have hgu : g = wreathMkOp 1 (flipRoot 0) (flipRoot 0) := by
      refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← hg]
    rw [hgu]; exact hu

private lemma j2_cases {p q : ℕ} (hpq : Odd (p + q)) {a : AutOp 2} (ha : a ∈ JGroup p q hpq 2) :
    a = 1 ∨ a = flipRoot 1 ∨ a = wreathMkOp 1 (flipRoot 0) (flipRoot 0) ∨
      a = wreathMkOp 0 (flipRoot 0) (flipRoot 0) := by
  rw [mem_JGroup_iff, isInJ_two] at ha
  rcases zmod2_eq_zero_or_one_local (rootFlip a) with hf | hf <;>
    rcases autOp_one_eq_one_or_flipRoot (leftSub a) with hL | hL
  · left; refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← ha]
  · right; right; right; refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← ha]
  · right; left; refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← ha]
  · right; right; left; refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, ← ha]

private lemma autOp_two_pow_of_odd {p q : ℕ} (hpq : Odd (p + q)) {a : AutOp 2}
    (ha : a ∈ JGroup p q hpq 2) {k : ℕ} (hk : Odd k) : a ^ k = a := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_add, pow_one, pow_mul, autOp_two_sq_eq_one_of_J hpq ha, one_pow, one_mul]

private lemma autOp_two_pow_of_even {p q : ℕ} (hpq : Odd (p + q)) {a : AutOp 2}
    (ha : a ∈ JGroup p q hpq 2) {k : ℕ} (hk : Even k) : a ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, pow_mul, autOp_two_sq_eq_one_of_J hpq ha, one_pow]

/-- Conjecture 1 holds unconditionally at depth `n = 3` for all `Odd (p + q)`. -/
theorem KGroup_eq_JGroup_three {p q : ℕ} (hpq : Odd (p + q)) :
    KGroup p q 3 = JGroup p q hpq 3 := by
  refine le_antisymm (KGroup_le_JGroup p q hpq 3) fun g hg ↦ ?_
  let u : AutOp 2 := wreathMkOp 1 (flipRoot 0) (flipRoot 0)
  let v : AutOp 2 := flipRoot 1
  have huJ : u ∈ JGroup p q hpq 2 := by
    rw [mem_JGroup_iff, isInJ_two]; simp [u]
  have hvJ : v ∈ JGroup p q hpq 2 := flipRoot_mem_JGroup hpq 1
  have huv_eq : u * v = wreathMkOp 0 (flipRoot 0) (flipRoot 0) := by
    dsimp only [u, v]
    rw [flipRoot_def 1, wreathMkOp_one_mul, mul_one, show (1 + 1 : ZMod 2) = 0 by decide]
  have hvu_eq : v * u = wreathMkOp 0 (flipRoot 0) (flipRoot 0) := by
    dsimp only [u, v]
    rw [flipRoot_def 1, wreathMkOp_one_mul, one_mul, show (1 + 1 : ZMod 2) = 0 by decide]
  have hfK : flipRoot 2 ∈ KGroup p q 3 := by
    rcases Nat.even_or_odd p with hp | hp
    · have hp3 : genP p q 3 = flipRoot 2 := by
        rw [genP_succ p q 2, autOp_two_pow_of_even hpq (genP_mem_JGroup hpq 2) hp,
          autOp_two_pow_of_even hpq (genQ_mem_JGroup hpq 2) hp, flipRoot_def 2]
      rw [← hp3]; exact genP_mem_KGroup p q 3
    · have hq : Even q := (odd_iff_not_even_add_odd hpq).2 hp
      have hq3 : genQ p q 3 = flipRoot 2 := by
        rw [genQ_succ p q 2, autOp_two_pow_of_even hpq (genP_mem_JGroup hpq 2) hq,
          autOp_two_pow_of_even hpq (genQ_mem_JGroup hpq 2) hq, flipRoot_def 2]
      rw [← hq3]; exact genQ_mem_KGroup p q 3
  have heK : wreathMkOp 1 u v ∈ KGroup p q 3 := by
    rcases Nat.even_or_odd p with hp | hp
    · have hq : Odd q := (odd_iff_not_even_add_odd hpq).1 hp
      have hp2 : genP p q 2 = v := by
        rw [genP_succ p q 1, genP_one, genQ_one, flipRoot_zero_pow_even hp, ← flipRoot_def 1]
      have hq2 : genQ p q 2 = u := by
        rw [genQ_succ p q 1, genP_one, genQ_one, flipRoot_zero_pow_odd hq]
      have hq3 : genQ p q 3 = wreathMkOp 1 v u := by
        rw [genQ_succ p q 2, hp2, hq2, autOp_two_pow_of_odd hpq hvJ hq,
          autOp_two_pow_of_odd hpq huJ hq]
      have hconj : flipRoot 2 * genQ p q 3 * flipRoot 2 = wreathMkOp 1 u v := by
        rw [hq3, flipRoot_def 2, wreathMkOp_one_mul, one_mul, one_mul,
          show (1 + 1 : ZMod 2) = 0 by decide, wreathMkOp_zero_mul, mul_one, mul_one]
      rw [← hconj]
      exact (KGroup p q 3).mul_mem ((KGroup p q 3).mul_mem hfK (genQ_mem_KGroup p q 3)) hfK
    · have hq : Even q := (odd_iff_not_even_add_odd hpq).2 hp
      have hp2 : genP p q 2 = u := by
        rw [genP_succ p q 1, genP_one, genQ_one, flipRoot_zero_pow_odd hp]
      have hq2 : genQ p q 2 = v := by
        rw [genQ_succ p q 1, genP_one, genQ_one, flipRoot_zero_pow_even hq, ← flipRoot_def 1]
      have hp3 : genP p q 3 = wreathMkOp 1 u v := by
        rw [genP_succ p q 2, hp2, hq2, autOp_two_pow_of_odd hpq huJ hp,
          autOp_two_pow_of_odd hpq hvJ hp]
      rw [← hp3]; exact genP_mem_KGroup p q 3
  have haK : wreathMkOp 0 u v ∈ KGroup p q 3 := by
    have ha : wreathMkOp 1 u v * flipRoot 2 = wreathMkOp 0 u v := by
      rw [flipRoot_def 2, wreathMkOp_one_mul, mul_one, mul_one, show (1 + 1 : ZMod 2) = 0 by decide]
    rw [← ha]; exact (KGroup p q 3).mul_mem heK hfK
  have hbK : wreathMkOp 0 v u ∈ KGroup p q 3 := by
    have hb : flipRoot 2 * wreathMkOp 1 u v = wreathMkOp 0 v u := by
      rw [flipRoot_def 2, wreathMkOp_one_mul, one_mul, one_mul, show (1 + 1 : ZMod 2) = 0 by decide]
    rw [← hb]; exact (KGroup p q 3).mul_mem hfK heK
  have hfbK : wreathMkOp 1 v u ∈ KGroup p q 3 := by
    have hfb : flipRoot 2 * wreathMkOp 0 u v = wreathMkOp 1 v u := by
      rw [flipRoot_def 2, wreathMkOp_one_mul, one_mul, one_mul, show (1 + 0 : ZMod 2) = 1 by decide]
    rw [← hfb]; exact (KGroup p q 3).mul_mem hfK haK
  have habK : wreathMkOp 0 (u * v) (u * v) ∈ KGroup p q 3 := by
    have hab : wreathMkOp 0 u v * wreathMkOp 0 v u = wreathMkOp 0 (u * v) (u * v) := by
      rw [wreathMkOp_zero_mul, huv_eq, hvu_eq]
    rw [← hab]; exact (KGroup p q 3).mul_mem haK hbK
  have hfabK : wreathMkOp 1 (u * v) (u * v) ∈ KGroup p q 3 := by
    have hfab : wreathMkOp 0 (u * v) (u * v) * flipRoot 2 = wreathMkOp 1 (u * v) (u * v) := by
      rw [flipRoot_def 2, wreathMkOp_zero_mul]
      simp
    rw [← hfab]; exact (KGroup p q 3).mul_mem habK hfK
  rw [mem_JGroup_iff, isInJ_succ_three] at hg
  rcases hg with ⟨hgL, hgR, hgΔ⟩
  change deltaVal p q 2 (leftSub g) = phiDih p q 2 (deltaVal p q 2 (rightSub g)) at hgΔ
  have hΔL1 : deltaVal p q 2 1 = mkDih 0 0 := deltaVal_one_elem p q 2
  have hΔLv : deltaVal p q 2 v = mkDih 1 0 := deltaVal_flipRoot p q 1
  have hΔLu : deltaVal p q 2 u = mkDih 1 1 := by
    rw [deltaVal_two]; refine ext_dih rfl ?_; simp [u, psiVal_two]
  have hΔLw : deltaVal p q 2 (wreathMkOp 0 (flipRoot 0) (flipRoot 0)) = mkDih 0 1 := by
    rw [← huv_eq, deltaVal_mul huJ hvJ, hΔLu, hΔLv, mkDih_mul]; decide
  have hphi00 : phiDih p q 2 (mkDih 0 0) = mkDih 0 0 := by
    refine ext_dih rfl ?_; simp
  have hphi01 : phiDih p q 2 (mkDih 0 1) = mkDih 0 1 := by
    refine ext_dih rfl ?_; simp
  have hphi10 : phiDih p q 2 (mkDih 1 0) = mkDih 1 1 := by
    refine ext_dih rfl ?_
    simp only [dihX_phiDih, dihF_mkDih, dihX_mkDih, ↓reduceIte, sub_zero]
    have hpq2 : ((p + q : ℕ) : ZMod 2) = 1 := by
      obtain ⟨t, ht⟩ := hpq
      rw [ht, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul,
        zero_add, Nat.cast_one]
    rw [hpq2, one_mul, sub_odd_of_add_odd hpq]
  have hphi11 : phiDih p q 2 (mkDih 1 1) = mkDih 1 0 := by
    have h := congrArg (phiDih p q 2) hphi10
    rw [phiDih_phiDih] at h
    exact h.symm
  have hcases := fun (x : AutOp 2) (hx : x ∈ JGroup p q hpq 2) ↦ j2_cases hpq hx
  have h01 : (mkDih 0 (0 : ZMod 2) : Dih 2) ≠ mkDih 0 1 := by decide
  have h10 : (mkDih 1 (0 : ZMod 2) : Dih 2) ≠ mkDih 1 1 := by decide
  have h01' : ∀ f : ZMod 2, (mkDih 0 (0 : ZMod 2) : Dih 2) ≠ mkDih 1 f := fun f h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (congrArg dihF h)
  have h01'' : ∀ f : ZMod 2, (mkDih 0 (1 : ZMod 2) : Dih 2) ≠ mkDih 1 f := fun f h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (congrArg dihF h)
  rcases hcases (leftSub g) hgL with hL | hL | hL | hL <;>
    rcases hcases (rightSub g) hgR with hR | hR | hR | hR <;>
    rw [hL, hR] at hgΔ
  · rcases zmod2_eq_zero_or_one_local (rootFlip g) with hf | hf
    · have hg_eq : g = 1 := by refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, hR]
      rw [hg_eq]; exact (KGroup p q 3).one_mem
    · have hg_eq : g = flipRoot 2 := by refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, hR]
      rw [hg_eq]; exact hfK
  · exact absurd hgΔ (by rw [hΔL1, hΔLv, hphi10]; exact h01' 1)
  · exact absurd hgΔ (by rw [hΔL1, hΔLu, hphi11]; exact h01' 0)
  · exact absurd hgΔ (by rw [hΔL1, hΔLw, hphi01]; exact h01)
  · exact absurd hgΔ (by rw [hΔLv, hΔL1, hphi00]; exact (h01' 0).symm)
  · exact absurd hgΔ (by rw [hΔLv, hphi10]; exact h10)
  · rcases zmod2_eq_zero_or_one_local (rootFlip g) with hf | hf
    · have hg_eq : g = wreathMkOp 0 v u := by refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, hR, v, u]
      rw [hg_eq]; exact hbK
    · have hg_eq : g = wreathMkOp 1 v u := by refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, hR, v, u]
      rw [hg_eq]; exact hfbK
  · exact absurd hgΔ (by rw [hΔLv, hΔLw, hphi01]; exact (h01'' 0).symm)
  · exact absurd hgΔ (by rw [hΔLu, hΔL1, hphi00]; exact (h01' 1).symm)
  · rcases zmod2_eq_zero_or_one_local (rootFlip g) with hf | hf
    · have hg_eq : g = wreathMkOp 0 u v := by refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, hR, v, u]
      rw [hg_eq]; exact haK
    · have hg_eq : g = wreathMkOp 1 u v := by refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, hR, v, u]
      rw [hg_eq]; exact heK
  · exact absurd hgΔ (by rw [hΔLu, hphi11]; exact h10.symm)
  · exact absurd hgΔ (by rw [hΔLu, hΔLw, hphi01]; exact (h01'' 1).symm)
  · exact absurd hgΔ (by rw [hΔLw, hΔL1, hphi00]; exact h01.symm)
  · exact absurd hgΔ (by rw [hΔLw, hΔLv, hphi10]; exact h01'' 1)
  · exact absurd hgΔ (by rw [hΔLw, hΔLu, hphi11]; exact h01'' 0)
  · rcases zmod2_eq_zero_or_one_local (rootFlip g) with hf | hf
    · have hg_eq : g = wreathMkOp 0 (u * v) (u * v) := by
        refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, hR, huv_eq]
      rw [hg_eq]; exact habK
    · have hg_eq : g = wreathMkOp 1 (u * v) (u * v) := by
        refine ext_op ?_ ?_ ?_ <;> simp [hf, hL, hR, huv_eq]
      rw [hg_eq]; exact hfabK

end EqualSubgroups

/-! ### 3. Surjectivity of `Δ_n`, Order Recurrence, and Exact Cardinality (Section 3.4) -/

section OrderOfJ

private lemma odd_abs_sub_of_odd_add {p q : ℕ} (hpq : Odd (p + q)) :
    (p ≤ q → Odd (q - p)) ∧ (q ≤ p → Odd (p - q)) := by
  obtain ⟨k, hk⟩ := hpq
  refine ⟨fun hpq_le ↦ ⟨k - p, by omega⟩, fun hqp_le ↦ ⟨k - q, by omega⟩⟩

private lemma isUnit_sub_pow_two {p q : ℕ} (hpq : Odd (p + q)) (k : ℕ) :
    IsUnit ((p : ZMod (2 ^ k)) - (q : ZMod (2 ^ k))) := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact Subsingleton.elim ((p : ZMod 1) - (q : ZMod 1)) 1 ▸ isUnit_one
  | succ k =>
    rcases le_total p q with hpq_le | hqp_le
    · have hodd : Odd (q - p) := (odd_abs_sub_of_odd_add hpq).1 hpq_le
      have hu : IsUnit ((q - p : ℕ) : ZMod (2 ^ (k + 1))) := by
        refine (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos k)).mpr ?_
        rintro ⟨t, ht⟩
        obtain ⟨m, hm⟩ := hodd
        omega
      have heq : (p : ZMod (2 ^ (k + 1))) - (q : ZMod (2 ^ (k + 1))) =
          -((q - p : ℕ) : ZMod (2 ^ (k + 1))) := by
        rw [Nat.cast_sub hpq_le]; ring
      rw [heq]
      exact hu.neg
    · have hodd : Odd (p - q) := (odd_abs_sub_of_odd_add hpq).2 hqp_le
      have hu : IsUnit ((p - q : ℕ) : ZMod (2 ^ (k + 1))) := by
        refine (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos k)).mpr ?_
        rintro ⟨t, ht⟩
        obtain ⟨m, hm⟩ := hodd
        omega
      rw [← Nat.cast_sub hqp_le]
      exact hu

/-- Lemma 3 (`kolakoski.tex` line 620): `Δ_n : J_n^{p,q} →* Dih (2 ^ (n / 2))` is surjective for
every `n ≥ 1` whenever `p + q` is odd. -/
theorem deltaHom_surjective {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (deltaHom p q hpq n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro d
  have : NeZero (2 ^ ((m + 1) / 2)) := ⟨pow_ne_zero _ (by decide)⟩
  let u : ZMod (2 ^ ((m + 1) / 2)) :=
    (p : ZMod (2 ^ ((m + 1) / 2))) - (q : ZMod (2 ^ ((m + 1) / 2)))
  have hu : IsUnit u := isUnit_sub_pow_two hpq ((m + 1) / 2)
  let v : ZMod (2 ^ ((m + 1) / 2)) := (hu.unit⁻¹ : (ZMod (2 ^ ((m + 1) / 2)))ˣ) * dihX d
  have hvu : v * u = dihX d := by
    dsimp only [v, u]
    rw [mul_comm _ (dihX d), mul_assoc, IsUnit.val_inv_mul, mul_one]
  let r : ℕ := v.val
  have hr : (r : ZMod (2 ^ ((m + 1) / 2))) = v := ZMod.natCast_zmod_val v
  let gy : JGroup p q hpq (m + 1) := ⟨yElem p q (m + 1), yElem_mem_JGroup hpq (by omega)⟩
  let gf : JGroup p q hpq (m + 1) := ⟨flipRoot m, flipRoot_mem_JGroup hpq m⟩
  have hΔyr : deltaHom p q hpq (m + 1) (gy ^ r) = mkDih 0 (dihX d) := by
    rw [map_pow, deltaHom_apply, deltaVal_yElem hpq (by omega), mkDih_zero_pow, hr, hvu]
  rcases zmod2_eq_zero_or_one_local (dihF d) with hf | hf
  · refine ⟨gy ^ r, ext_dih ?_ ?_⟩
    · simp [hΔyr, hf]
    · simp [hΔyr]
  · refine ⟨gy ^ r * gf, ext_dih ?_ ?_⟩
    · rw [map_mul, hΔyr, deltaHom_apply, deltaVal_flipRoot, mkDih_mul, ite_eq_left rfl,
        zero_add, dihF_mkDih, hf]
    · rw [map_mul, hΔyr, deltaHom_apply, deltaVal_flipRoot, mkDih_mul, ite_eq_left rfl,
        add_zero, dihX_mkDih]

private lemma natCard_Dih_pow (k : ℕ) : Nat.card (Dih (2 ^ k)) = 2 ^ (k + 1) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  rw [Nat.card_eq_fintype_card, card_dih, pow_succ']

private lemma natCard_JGroup_zero {p q : ℕ} (hpq : Odd (p + q)) :
    Nat.card (JGroup p q hpq 0) = 1 := by
  have : Subsingleton (JGroup p q hpq 0) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  exact Nat.card_unique

private lemma natCard_JGroup_one {p q : ℕ} (hpq : Odd (p + q)) :
    Nat.card (JGroup p q hpq 1) = 2 := by
  let e : JGroup p q hpq 1 ≃ ZMod 2 :=
    { toFun := fun g ↦ rootFlip g.1
      invFun := fun f ↦ ⟨if f = 0 then 1 else flipRoot 0, trivial⟩
      left_inv := fun g ↦ by
        rcases autOp_one_eq_one_or_flipRoot g.1 with hg | hg
        · exact Subtype.ext (by simp [hg])
        · exact Subtype.ext (by simp [hg])
      right_inv := fun f ↦ by
        rcases zmod2_eq_zero_or_one_local f with rfl | rfl
        · simp
        · simp [show (1 : ZMod 2) ≠ 0 by decide] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private lemma natCard_JGroup_two {p q : ℕ} (hpq : Odd (p + q)) :
    Nat.card (JGroup p q hpq 2) = 4 := by
  let e : JGroup p q hpq 2 ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun g ↦ (rootFlip g.1, rootFlip (leftSub g.1))
      invFun := fun p ↦
        ⟨wreathMkOp p.1 (if p.2 = 0 then 1 else flipRoot 0) (if p.2 = 0 then 1 else flipRoot 0),
          by rw [mem_JGroup_iff, isInJ_two]; simp⟩
      left_inv := fun g ↦ by
        have hg : leftSub g.1 = rightSub g.1 := (isInJ_two p q g.1).mp g.2
        rcases autOp_one_eq_one_or_flipRoot (leftSub g.1) with hL | hL
        · refine Subtype.ext (ext_op (by simp) ?_ ?_)
          · simp [hL]
          · simp [← hg, hL]
        · refine Subtype.ext (ext_op (by simp) ?_ ?_)
          · simp [hL, show (1 : ZMod 2) ≠ 0 by decide]
          · simp [← hg, hL, show (1 : ZMod 2) ≠ 0 by decide]
      right_inv := fun ⟨f, a⟩ ↦ by
        rcases zmod2_eq_zero_or_one_local a with rfl | rfl
        · simp
        · simp [show (1 : ZMod 2) ≠ 0 by decide] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

private lemma natCard_JGroup_eq_card_dih_mul_ker {p q m : ℕ} (hpq : Odd (p + q)) :
    Nat.card (JGroup p q hpq (m + 1)) =
      Nat.card (Dih (2 ^ ((m + 1) / 2))) *
        Nat.card (deltaHom p q hpq (m + 1)).ker := by
  let f := deltaHom p q hpq (m + 1)
  have hf : Function.Surjective f := deltaHom_surjective hpq (by omega)
  have : Fintype (JGroup p q hpq (m + 1)) := Fintype.ofFinite _
  have : Fintype (Dih (2 ^ ((m + 1) / 2))) := Fintype.ofFinite _
  have : Fintype f.ker := Fintype.ofFinite _
  let eFiber : ∀ d : Dih (2 ^ ((m + 1) / 2)), { g : JGroup p q hpq (m + 1) // f g = d } ≃ f.ker :=
    fun d ↦
      let x := (hf d).choose
      have hx : f x = d := (hf d).choose_spec
      { toFun := fun g ↦ ⟨x⁻¹ * g.1, by simp [MonoidHom.mem_ker, hx, g.2]⟩
        invFun := fun k ↦ ⟨x * k.1, by simp [hx, MonoidHom.mem_ker.mp k.2]⟩
        left_inv := fun g ↦ Subtype.ext (by simp)
        right_inv := fun k ↦ Subtype.ext (by simp) }
  let eTotal : JGroup p q hpq (m + 1) ≃
      Σ d : Dih (2 ^ ((m + 1) / 2)), { g : JGroup p q hpq (m + 1) // f g = d } :=
    { toFun := fun g ↦ ⟨f g, ⟨g, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨d, ⟨g, hg⟩⟩ ↦ by subst hg; rfl }
  have hcard : Fintype.card (JGroup p q hpq (m + 1)) =
      Fintype.card (Dih (2 ^ ((m + 1) / 2))) * Fintype.card f.ker := by
    rw [Fintype.card_congr eTotal, Fintype.card_sigma]
    have hconst : ∀ d : Dih (2 ^ ((m + 1) / 2)),
        Fintype.card { g : JGroup p q hpq (m + 1) // f g = d } = Fintype.card f.ker := fun d ↦
      Fintype.card_congr (eFiber d)
    simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simpa only [Nat.card_eq_fintype_card] using hcard

private lemma sigma_subtype_ext {α β : Type*} (f φ : α → β) {L₁ L₂ : α} (hL : L₁ = L₂)
    {R₁ : { R : α // f R = φ L₁ }} {R₂ : { R : α // f R = φ L₂ }} (hR : R₁.1 = R₂.1) :
    (⟨L₁, R₁⟩ : Σ L : α, { R : α // f R = φ L }) = ⟨L₂, R₂⟩ := by
  subst hL
  congr 1
  exact Subtype.ext hR

/-- Multiplicative form of Lemma 4 (`kolakoski.tex` line 628): for every `n ≥ 1`,
`|J_{n+1}| * |Dih (2 ^ (n / 2))| = 2 * |J_n|^2`. -/
theorem natCard_JGroup_mul_card_dih {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (JGroup p q hpq (n + 1)) * Nat.card (Dih (2 ^ (n / 2))) =
      2 * Nat.card (JGroup p q hpq n) ^ 2 := by
  rcases n with _ | _ | m
  · exact absurd hn (by omega)
  · rw [natCard_JGroup_two, natCard_JGroup_one, natCard_Dih_pow]
    decide
  · have hker : Nat.card (JGroup p q hpq (m + 2)) =
        Nat.card (Dih (2 ^ ((m + 2) / 2))) * Nat.card (deltaHom p q hpq (m + 2)).ker :=
      natCard_JGroup_eq_card_dih_mul_ker hpq
    let f := deltaHom p q hpq (m + 2)
    have hf : Function.Surjective f := deltaHom_surjective hpq (by omega)
    have : Fintype (JGroup p q hpq (m + 3)) := Fintype.ofFinite _
    have : Fintype (JGroup p q hpq (m + 2)) := Fintype.ofFinite _
    have : Fintype f.ker := Fintype.ofFinite _
    let e : JGroup p q hpq (m + 3) ≃
        ZMod 2 × Σ L : JGroup p q hpq (m + 2),
          { R : JGroup p q hpq (m + 2) //
            f R = phiDih p q (2 ^ ((m + 2) / 2)) (f L) } :=
      { toFun := fun g ↦
          ⟨rootFlip g.1,
            ⟨⟨leftSub g.1, g.2.1⟩,
              ⟨⟨rightSub g.1, g.2.2.1⟩, by
                have hΔ : deltaVal p q (m + 2) (leftSub g.1) =
                    phiDih p q (2 ^ ((m + 2) / 2)) (deltaVal p q (m + 2) (rightSub g.1)) :=
                  g.2.2.2
                have h := congrArg (phiDih p q (2 ^ ((m + 2) / 2))) hΔ
                rw [phiDih_phiDih] at h
                exact h.symm⟩⟩⟩
        invFun := fun x ↦
          ⟨wreathMkOp x.1 x.2.1.1 x.2.2.1.1, by
            rw [mem_JGroup_iff, isInJ_succ_three, leftSub_wreathMkOp, rightSub_wreathMkOp]
            refine ⟨x.2.1.2, x.2.2.1.2, ?_⟩
            have h : deltaVal p q (m + 2) x.2.2.1.1 =
                phiDih p q (2 ^ ((m + 2) / 2)) (deltaVal p q (m + 2) x.2.1.1) :=
              x.2.2.2
            have h' := congrArg (phiDih p q (2 ^ ((m + 2) / 2))) h
            rw [phiDih_phiDih] at h'
            exact h'.symm⟩
        left_inv := fun g ↦ Subtype.ext (wreathMkOp_eta g.1)
        right_inv := fun ⟨r, ⟨L, ⟨R, h⟩⟩⟩ ↦
          Prod.ext (rootFlip_wreathMkOp r L.1 R.1)
            (sigma_subtype_ext f (phiDih p q (2 ^ ((m + 2) / 2)) ∘ f)
              (Subtype.ext (leftSub_wreathMkOp r L.1 R.1))
              (Subtype.ext (rightSub_wreathMkOp r L.1 R.1))) }
    have hfiber : ∀ L : JGroup p q hpq (m + 2),
        Fintype.card { R : JGroup p q hpq (m + 2) //
          f R = phiDih p q (2 ^ ((m + 2) / 2)) (f L) } = Fintype.card f.ker := fun L ↦ by
      let d := phiDih p q (2 ^ ((m + 2) / 2)) (f L)
      let x := (hf d).choose
      have hx : f x = d := (hf d).choose_spec
      refine Fintype.card_congr
        { toFun := fun R ↦ ⟨x⁻¹ * R.1, by simp [MonoidHom.mem_ker, hx, d, R.2]⟩
          invFun := fun k ↦ ⟨x * k.1, by simp [hx, d, MonoidHom.mem_ker.mp k.2]⟩
          left_inv := fun _ ↦ Subtype.ext (by simp)
          right_inv := fun _ ↦ Subtype.ext (by simp) }
    have hcard3 : Nat.card (JGroup p q hpq (m + 3)) =
        2 * (Nat.card (JGroup p q hpq (m + 2)) * Nat.card f.ker) := by
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,
        Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card]
    rw [hcard3, pow_two]
    calc (2 * (Nat.card (JGroup p q hpq (m + 2)) * Nat.card f.ker)) *
          Nat.card (Dih (2 ^ ((m + 2) / 2)))
        = 2 * (Nat.card (JGroup p q hpq (m + 2)) *
            (Nat.card (Dih (2 ^ ((m + 2) / 2))) * Nat.card f.ker)) := by ring
      _ = 2 * (Nat.card (JGroup p q hpq (m + 2)) * Nat.card (JGroup p q hpq (m + 2))) := by
          rw [← hker]

/-- Lemma 4 (`kolakoski.tex` line 628): for every `n ≥ 2`,
`|J_n| = 2 |J_{n-1}|^2 / |D_{2^{⌊(n-1)/2⌋ + 1}}|`. -/
theorem natCard_JGroup_recurrence {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (JGroup p q hpq n) =
      2 * Nat.card (JGroup p q hpq (n - 1)) ^ 2 / Nat.card (Dih (2 ^ ((n - 1) / 2))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 from rfl]
  have hmul := natCard_JGroup_mul_card_dih hpq (n := m + 1) (by omega)
  have hpos : 0 < Nat.card (Dih (2 ^ ((m + 1) / 2))) := by
    rw [natCard_Dih_pow]
    exact Nat.pow_pos (by decide)
  rw [← hmul, Nat.mul_div_left _ hpos]

/-- Exponent `g(n)` in Corollary 2 (`kolakoski.tex` lines 639–642):
`(2^n + 3n + 1) / 6` for odd `n` and `(2^n + 3n + 2) / 6` for even `n`. -/
def jGroupExp (n : ℕ) : ℕ :=
  if Odd n then (2 ^ n + 3 * n + 1) / 6 else (2 ^ n + 3 * n + 2) / 6

@[simp] theorem jGroupExp_zero : jGroupExp 0 = 0 := by decide
@[simp] theorem jGroupExp_one : jGroupExp 1 = 1 := by decide
@[simp] theorem jGroupExp_two : jGroupExp 2 = 2 := by decide

private lemma six_dvd_jGroupExp_num {n : ℕ} (hn : 1 ≤ n) :
    (Odd n → 6 ∣ 2 ^ n + 3 * n + 1) ∧ (Even n → 6 ∣ 2 ^ n + 3 * n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · exact absurd hn (by omega)
    · exact ⟨fun _ ↦ by decide, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by decide⟩
    · have ihk := ih (k + 1) (by omega) (by omega)
      constructor
      · intro hodd
        have hodd_k : Odd (k + 1) := by
          obtain ⟨t, ht⟩ := hodd
          refine ⟨t - 1, ?_⟩
          omega
        obtain ⟨m, hm⟩ := ihk.1 hodd_k
        refine ⟨m + 2 ^ k + 1, ?_⟩
        have h2 : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      · intro heven
        have heven_k : Even (k + 1) := by
          obtain ⟨t, ht⟩ := heven
          refine ⟨t - 1, ?_⟩
          omega
        obtain ⟨m, hm⟩ := ihk.2 heven_k
        refine ⟨m + 2 ^ k + 1, ?_⟩
        have h2 : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega

theorem jGroupExp_eq_ceil {n : ℕ} (hn : 1 ≤ n) :
    jGroupExp n = (2 ^ n + 3 * n + 5) / 6 := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [jGroupExp, ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
    obtain ⟨m, hm⟩ := (six_dvd_jGroupExp_num hn).2 heven
    have h1 : 2 ^ n + 3 * n + 5 = 6 * m + 3 := by omega
    rw [hm, h1, Nat.mul_div_right _ (by decide), Nat.mul_add_div (by decide)]
    omega
  · rw [jGroupExp, ite_eq_left hodd]
    obtain ⟨m, hm⟩ := (six_dvd_jGroupExp_num hn).1 hodd
    have h1 : 2 ^ n + 3 * n + 5 = 6 * m + 4 := by omega
    rw [hm, h1, Nat.mul_div_right _ (by decide), Nat.mul_add_div (by decide)]
    omega

private lemma jGroupExp_succ {n : ℕ} (hn : 1 ≤ n) :
    jGroupExp (n + 1) + (n / 2 + 1) = 2 * jGroupExp n + 1 := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hodd' : Odd (n + 1) := Even.add_one heven
    obtain ⟨a, ha⟩ := (six_dvd_jGroupExp_num hn).2 heven
    obtain ⟨b, hb⟩ := (six_dvd_jGroupExp_num (by omega)).1 hodd'
    have hmod : n % 2 = 0 := Nat.even_iff.mp heven
    rw [jGroupExp, ite_eq_left hodd', jGroupExp, ite_eq_right (Nat.not_odd_iff_even.mpr heven),
      ha, hb, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    omega
  · have heven' : Even (n + 1) := Odd.add_one hodd
    obtain ⟨a, ha⟩ := (six_dvd_jGroupExp_num hn).1 hodd
    obtain ⟨b, hb⟩ := (six_dvd_jGroupExp_num (by omega)).2 heven'
    have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
    rw [jGroupExp, ite_eq_right (Nat.not_odd_iff_even.mpr heven'), jGroupExp, ite_eq_left hodd,
      ha, hb, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    omega

/-- Corollary 2 (`kolakoski.tex` lines 638–643): `|J_n^{p,q}| = 2 ^ g(n)` for every `n : ℕ`. -/
theorem natCard_JGroup_eq_two_pow_jGroupExp {p q : ℕ} (hpq : Odd (p + q)) (n : ℕ) :
    Nat.card (JGroup p q hpq n) = 2 ^ jGroupExp n := by
  induction n with
  | zero =>
    rw [natCard_JGroup_zero hpq, jGroupExp_zero, pow_zero]
  | succ n ih =>
    rcases n with _ | m
    · rw [natCard_JGroup_one hpq, jGroupExp_one, pow_one]
    · have hmul := natCard_JGroup_mul_card_dih hpq (n := m + 1) (by omega)
      rw [natCard_Dih_pow, ih, ← pow_mul, mul_comm (jGroupExp (m + 1)) 2, ← pow_succ',
        ← jGroupExp_succ (by omega : 1 ≤ m + 1)] at hmul
      conv_rhs at hmul => rw [pow_add]
      exact Nat.mul_right_cancel (Nat.pow_pos (a := 2) (by decide)) hmul

/-- Corollary 2 (ceiling form): for `n ≥ 1`, `|J_n^{p,q}| = 2 ^ ⌈(2^n + 3n) / 6⌉`. -/
theorem natCard_JGroup_eq_two_pow_ceil {p q : ℕ} (hpq : Odd (p + q)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (JGroup p q hpq n) = 2 ^ ((2 ^ n + 3 * n + 5) / 6) := by
  rw [natCard_JGroup_eq_two_pow_jGroupExp hpq n, jGroupExp_eq_ceil hn]

/-- Exact values of `log_2 |J_n^{p,q}|` for `n = 1..12` matching the table in Section 3.4
(`kolakoski.tex` lines 656–664). -/
theorem jGroupExp_table :
    List.ofFn (fun i : Fin 12 ↦ jGroupExp (i.1 + 1)) =
      [1, 2, 3, 5, 8, 14, 25, 47, 90, 176, 347, 689] := by
  decide

/-- Exact cardinalities `|J_n^{p,q}|` for `n = 1..12` matching the table in Section 3.4. -/
theorem natCard_JGroup_table {p q : ℕ} (hpq : Odd (p + q)) :
    List.ofFn (fun i : Fin 12 ↦ Nat.card (JGroup p q hpq (i.1 + 1))) =
      [2 ^ 1, 2 ^ 2, 2 ^ 3, 2 ^ 5, 2 ^ 8, 2 ^ 14, 2 ^ 25, 2 ^ 47, 2 ^ 90, 2 ^ 176,
        2 ^ 347, 2 ^ 689] := by
  have h : List.map (2 ^ ·) (List.ofFn fun i : Fin 12 ↦ jGroupExp (i.1 + 1)) =
      [2 ^ 1, 2 ^ 2, 2 ^ 3, 2 ^ 5, 2 ^ 8, 2 ^ 14, 2 ^ 25, 2 ^ 47, 2 ^ 90, 2 ^ 176,
        2 ^ 347, 2 ^ 689] := by
    rw [jGroupExp_table]
    rfl
  simpa only [List.map_ofFn, Function.comp_def, ← natCard_JGroup_eq_two_pow_jGroupExp hpq] using h

end OrderOfJ

end Papers.arxiv_2605_14234

end
