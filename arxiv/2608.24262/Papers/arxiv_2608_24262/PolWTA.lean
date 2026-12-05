module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24262.Defs
public import Papers.arxiv_2608_24262.NormalForms

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Separation of Polynomially Weighted Tree Automata and WATA

This module formalizes Example 4.2 (`ex:wata-vs-pol-wta`) and Proposition 4.3
(`prop:pol-wta-weaker`) of Olle Torstensson, *Weighted Alternating Tree Automata*
(`arXiv:2608.24262`, Section 4):

## Main definitions

- `exFactorialWATA`: the 2-state WATA over `monadicAlphabet` and `ℕ` recognizing
  `γ^n α ↦ n!` (Example 4.2).

## Main results

- `exFactorialWATA_lang`: `exFactorialWATA.lang (monadicTree n) = n.factorial`.
- `exFactorial_not_recPol`: `exFactorialWATA.lang ∉ Rec_pol(Σ_m, ℕ)`.
- `recPol_nat_ssubset_recAlt_nat`: `Rec_pol(ℕ) ⊂ Rec_alt(ℕ)`.
- `exists_commSemiring_recPol_ssubset_recAlt`: Proposition 4.3 (`prop:pol-wta-weaker`).
-/

public section

namespace Papers.arxiv_2608_24262

universe u q

/-! ### Example 4.2 (`ex:wata-vs-pol-wta`): The factorial WATA over `ℕ` -/

/-- The 2-state WATA over `monadicAlphabet` and `ℕ` from Example 4.2 (`ex:wata-vs-pol-wta`).
`false` represents `q_!` and `true` represents `q_+`. -/
noncomputable def exFactorialWATA : WATA monadicAlphabet.{u} Bool ℕ where
  init := MvPolynomial.X false
  delta q σ :=
    match q, σ with
    | false, ⟨false⟩ => 1
    | true, ⟨false⟩ => 0
    | false, ⟨true⟩ =>
      MvPolynomial.X (false, ⟨0, Nat.zero_lt_one⟩) +
        MvPolynomial.X (false, ⟨0, Nat.zero_lt_one⟩) *
          MvPolynomial.X (true, ⟨0, Nat.zero_lt_one⟩)
    | true, ⟨true⟩ => 1 + MvPolynomial.X (true, ⟨0, Nat.zero_lt_one⟩)

/-- Example 4.2 (`ex:wata-vs-pol-wta`): `L(γ^n α) = n!` for all `n : ℕ`. -/
theorem exFactorialWATA_lang (n : ℕ) :
    exFactorialWATA.{u}.lang (monadicTree n) = n.factorial := by
  have hd_f0 : exFactorialWATA.{u}.delta false monadicAlpha = 1 := rfl
  have hd_t0 : exFactorialWATA.{u}.delta true monadicAlpha = 0 := rfl
  have hd_f1 : exFactorialWATA.{u}.delta false monadicGamma =
      MvPolynomial.X (false, ⟨0, Nat.zero_lt_one⟩) +
        MvPolynomial.X (false, ⟨0, Nat.zero_lt_one⟩) *
          MvPolynomial.X (true, ⟨0, Nat.zero_lt_one⟩) := rfl
  have hd_t1 : exFactorialWATA.{u}.delta true monadicGamma =
      1 + MvPolynomial.X (true, ⟨0, Nat.zero_lt_one⟩) := rfl
  have hstate : ∀ m : ℕ,
      exFactorialWATA.{u}.evalState false (monadicTree m) = m.factorial ∧
      exFactorialWATA.{u}.evalState true (monadicTree m) = m := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [monadicTree_zero, WATA.evalState_node, hd_f0]; simp
      · rw [monadicTree_zero, WATA.evalState_node, hd_t0]; simp
    | succ m ih =>
      constructor
      · rw [monadicTree_succ, WATA.evalState_node, hd_f1, map_add, map_mul,
          MvPolynomial.eval_X, MvPolynomial.eval_X, ih.1, ih.2, Nat.factorial_succ]
        ring
      · rw [monadicTree_succ, WATA.evalState_node, hd_t1, map_add, map_one,
          MvPolynomial.eval_X, ih.2, Nat.add_comm]
  rw [WATA.lang_eq]
  have hinit : exFactorialWATA.{u}.init = MvPolynomial.X false := rfl
  rw [hinit, MvPolynomial.eval_X]
  exact (hstate n).1

/-! ### Growth lemmas for natural-number factorials vs. exponentials and double exponentials -/

private lemma pow_four_lt_two_pow (k : ℕ) : (k + 17) ^ 4 < 2 ^ (k + 17) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 18) ^ 4 ≤ 2 * (k + 17) ^ 4 := by
      let m := k + 17
      have hm : 17 ≤ m := by omega
      have hexp : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
      have h1 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
      have h2 : m ≤ m ^ 3 := le_trans (Nat.le_mul_of_pos_right m (by omega : 0 < m))
        (by
          calc m * m = m ^ 2 := (sq m).symm
            _ ≤ m ^ 2 * m := Nat.le_mul_of_pos_right _ (by omega)
            _ = m ^ 3 := (pow_succ m 2).symm)
      have h3 : m ^ 2 ≤ m ^ 3 := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have h4 : 15 * m ^ 3 ≤ m ^ 4 := by
        rw [pow_succ]
        calc 15 * m ^ 3 = m ^ 3 * 15 := mul_comm _ _
          _ ≤ m ^ 3 * m := Nat.mul_le_mul_left _ (by omega)
      have hsum : 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 ≤ 15 * m ^ 3 := by omega
      change (m + 1) ^ 4 ≤ 2 * m ^ 4
      omega
    have hpow : 2 ^ (k + 18) = 2 * 2 ^ (k + 17) := by rw [pow_succ']
    have heq : k + 1 + 17 = k + 18 := by omega
    rw [heq]
    omega

private lemma factorial_le_self_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (n + 1) ?_
    exact le_trans ih (Nat.pow_le_pow_left (Nat.le_succ n) n)

private lemma exists_pow_lt_factorial (C : ℕ) (hC : 1 ≤ C) :
    ∃ n : ℕ, C ^ (n + 1) < n.factorial := by
  let t : ℕ := C ^ (2 * C + 1)
  refine ⟨2 * C + t, ?_⟩
  have hfact : (2 * C) ^ t ≤ (2 * C + t).factorial := by
    clear hC
    induction t with
    | zero => exact Nat.factorial_pos _
    | succ s ih =>
      rw [pow_succ, show 2 * C + (s + 1) = (2 * C + s) + 1 by omega, Nat.factorial_succ,
        mul_comm (2 * C + s + 1)]
      exact Nat.mul_le_mul ih (by omega)
  have hlt : C ^ (2 * C + 1) < 2 ^ t := by
    change t < 2 ^ t
    exact Nat.lt_two_pow_self
  have hCt_pos : 0 < C ^ t := Nat.pow_pos (by omega)
  calc C ^ (2 * C + t + 1)
      = C ^ (2 * C + 1) * C ^ t := by
          rw [← pow_add]
          congr 1
          omega
    _ < 2 ^ t * C ^ t := Nat.mul_lt_mul_of_pos_right hlt hCt_pos
    _ = (2 * C) ^ t := (mul_pow 2 C t).symm
    _ ≤ (2 * C + t).factorial := hfact

private lemma pow_ge_self {x d : ℕ} (hd : 1 ≤ d) : x ≤ x ^ d := by
  cases x with
  | zero => exact Nat.zero_le _
  | succ m =>
    calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
      _ ≤ (m + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hd

private lemma sq_le_pow {x d : ℕ} (hd : 2 ≤ d) : x ^ 2 ≤ x ^ d := by
  cases x with
  | zero =>
    have hd0 : d ≠ 0 := by omega
    simp [zero_pow hd0]
  | succ m => exact Nat.pow_le_pow_right (Nat.succ_pos _) hd

/-! ### Example 4.2 & Proposition 4.3 (`prop:pol-wta-weaker`) -/

/-- Example 4.2 (`ex:wata-vs-pol-wta`): `γ^n α ↦ n!` is not recognized by any `pol-wta`
over `ℕ`. -/
theorem exFactorial_not_recPol :
    ¬ IsRecPol monadicAlphabet.{u} exFactorialWATA.{u}.lang := by
  classical
  rw [isRecPol_iff]
  rintro ⟨Q, hF, hN, A, hpol, hlang⟩
  rw [WATA.isPolWTA_iff, WATA.isInitialNormalized_iff] at hpol
  rcases hpol with ⟨⟨Q₀, hinit⟩, hmono⟩
  let f : Q → ℕ → ℕ := fun q n ↦ A.evalState q (monadicTree n)
  have hsum_fact : ∀ n : ℕ, ∑ q ∈ Q₀, f q n = n.factorial := by
    intro n
    have h1 := congrFun hlang (monadicTree n)
    rw [exFactorialWATA_lang, WATA.lang_eq, hinit, map_sum] at h1
    simpa [f] using h1
  -- Characterize each monomial in `A.delta q monadicGamma` using the `pol-wta` property.
  have hmono_form : ∀ (q : Q) (m : Q × Fin 1 →₀ ℕ),
      m ∈ (A.delta q monadicGamma).support →
      m = 0 ∨ ∃ (q' : Q) (d : ℕ), 1 ≤ d ∧ m = Finsupp.single (q', 0) d := by
    intro q m hm
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · right
      have hex : ∃ v : Q × Fin 1, m v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm0 (Finsupp.ext hall)
      rcases hex with ⟨⟨q', i⟩, hne⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      refine ⟨q', m (q', 0), Nat.pos_of_ne_zero hne, ?_⟩
      ext ⟨r, j⟩
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      rw [Finsupp.single_apply]
      by_cases hr : r = q'
      · subst hr; simp
      · have hzero : m (r, 0) = 0 := by
          by_contra hrne
          exact hr (hmono q monadicGamma m hm 0 r q' hrne hne)
        have hpair : (q', (0 : Fin 1)) ≠ (r, (0 : Fin 1)) := fun h ↦ hr (congrArg Prod.fst h).symm
        simp [hzero, hpair]
  -- Directed edge relation `Edge q q' d` (`x_{(q', 0)}^d` appears in `δ(q, γ)` with `d ≥ 1`).
  let Edge : Q → Q → ℕ → Prop := fun q q' d ↦
    1 ≤ d ∧ Finsupp.single (q', (0 : Fin 1)) d ∈ (A.delta q monadicGamma).support
  have hedge_ge : ∀ {q q' : Q} {d : ℕ}, Edge q q' d → ∀ n : ℕ, (f q' n) ^ d ≤ f q (n + 1) := by
    intro q q' d ⟨_, hm⟩ n
    change (f q' n) ^ d ≤ A.evalState q (monadicTree (n + 1))
    rw [monadicTree_succ, WATA.evalState_node, MvPolynomial.eval_eq']
    let m : Q × Fin 1 →₀ ℕ := Finsupp.single (q', 0) d
    have hcoeff : 1 ≤ (A.delta q monadicGamma).coeff m :=
      Nat.pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hm)
    have hprod : (∏ v : Q × Fin 1, (A.evalState v.1 (monadicTree n)) ^ (m v)) = (f q' n) ^ d := by
      rw [Finset.prod_eq_single (q', (0 : Fin 1))]
      · simp [m, f]
      · intro ⟨r, j⟩ _ hne
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        have hpair : (q', (0 : Fin 1)) ≠ (r, (0 : Fin 1)) := fun h ↦ hne h.symm
        simp [m, hpair]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsingle : (A.delta q monadicGamma).coeff m *
        (∏ v : Q × Fin 1, (A.evalState v.1 (monadicTree n)) ^ (m v)) ≤
        ∑ m' ∈ (A.delta q monadicGamma).support,
          (A.delta q monadicGamma).coeff m' *
            ∏ v : Q × Fin 1, (A.evalState v.1 (monadicTree n)) ^ (m' v) :=
      Finset.single_le_sum
        (f := fun m' ↦ (A.delta q monadicGamma).coeff m' *
          ∏ v : Q × Fin 1, (A.evalState v.1 (monadicTree n)) ^ (m' v))
        (fun _ _ ↦ Nat.zero_le _) hm
    calc (f q' n) ^ d = 1 * (f q' n) ^ d := (one_mul _).symm
      _ ≤ (A.delta q monadicGamma).coeff m * (f q' n) ^ d := Nat.mul_le_mul_right _ hcoeff
      _ = (A.delta q monadicGamma).coeff m *
            ∏ v : Q × Fin 1, (A.evalState v.1 (monadicTree n)) ^ (m v) := by rw [hprod]
      _ ≤ _ := hsingle
  let Step : Q → Q → Prop := fun q q' ↦ ∃ d : ℕ, Edge q q' d
  let Reach : Q → Q → Prop := Relation.ReflTransGen Step
  have hreach_ge : ∀ {q₁ q₂ : Q}, Reach q₁ q₂ → ∃ L : ℕ, ∀ n : ℕ, f q₂ n ≤ f q₁ (n + L) := by
    intro q₁ q₂ h
    induction h with
    | refl => exact ⟨0, fun n ↦ le_refl _⟩
    | tail _ hstep ih =>
      rcases ih with ⟨L, hL⟩
      rcases hstep with ⟨d, hd⟩
      refine ⟨L + 1, fun n ↦ ?_⟩
      calc f _ n ≤ (f _ n) ^ d := pow_ge_self hd.1
        _ ≤ f _ (n + 1) := hedge_ge hd n
        _ ≤ f q₁ ((n + 1) + L) := hL (n + 1)
        _ = f q₁ (n + (L + 1)) := by congr 1; omega
  let Active : Q → Prop := fun q ↦ ∃ q₀ ∈ Q₀, Reach q₀ q
  let QBig : Q → Prop := fun q ↦ Active q ∧ ∃ n : ℕ, 2 ≤ f q n
  -- Key claim: no state in `QBig` lies on a cycle containing an edge of degree `≥ 2`.
  have hno_super_cycle : ∀ {q₁ q₂ : Q} {d : ℕ},
      QBig q₁ → Edge q₁ q₂ d → Reach q₂ q₁ → d = 1 := by
    intro q₁ q₂ d ⟨⟨q₀, hq₀, hreach0⟩, ⟨n₀, hn₀⟩⟩ hedge hback
    by_contra hd1
    have hd2 : 2 ≤ d := by have := hedge.1; omega
    rcases hreach_ge hreach0 with ⟨L₀, hL₀⟩
    rcases hreach_ge hback with ⟨L₁, hL₁⟩
    let L : ℕ := L₁ + 1
    have hsq_step : ∀ n : ℕ, (f q₁ n) ^ 2 ≤ f q₁ (n + L) := by
      intro n
      calc (f q₁ n) ^ 2 ≤ (f q₁ n) ^ d := sq_le_pow hd2
        _ ≤ (f q₂ (n + L₁)) ^ d := Nat.pow_le_pow_left (hL₁ n) d
        _ ≤ f q₁ ((n + L₁) + 1) := hedge_ge hedge (n + L₁)
        _ = f q₁ (n + L) := by congr 1
    have hdouble : ∀ t : ℕ, 2 ^ (2 ^ t) ≤ f q₁ (n₀ + t * L) := by
      intro t
      induction t with
      | zero => simpa using hn₀
      | succ t ih =>
        calc 2 ^ (2 ^ (t + 1)) = (2 ^ (2 ^ t)) ^ 2 := by
              rw [← pow_mul, pow_succ, mul_comm]
          _ ≤ (f q₁ (n₀ + t * L)) ^ 2 := Nat.pow_le_pow_left ih 2
          _ ≤ f q₁ ((n₀ + t * L) + L) := hsq_step (n₀ + t * L)
          _ = f q₁ (n₀ + (t + 1) * L) := by
              congr 1
              rw [Nat.add_mul, one_mul, Nat.add_assoc]
    have hfact_ge : ∀ t : ℕ, 2 ^ (2 ^ t) ≤ (n₀ + t * L + L₀).factorial := by
      intro t
      have h1 : f q₁ (n₀ + t * L) ≤ f q₀ (n₀ + t * L + L₀) := hL₀ (n₀ + t * L)
      have h2 : f q₀ (n₀ + t * L + L₀) ≤ ∑ q ∈ Q₀, f q (n₀ + t * L + L₀) :=
        Finset.single_le_sum (f := fun q ↦ f q (n₀ + t * L + L₀))
          (fun _ _ ↦ Nat.zero_le _) hq₀
      rw [hsum_fact] at h2
      exact le_trans (hdouble t) (le_trans h1 h2)
    let B : ℕ := n₀ + L + L₀ + 1
    let t : ℕ := B + 17
    let N : ℕ := n₀ + t * L + L₀
    have hN_le : N ≤ B * t := by
      calc N = n₀ + L₀ + t * L := by omega
        _ ≤ B + L * t := by rw [mul_comm t L]; omega
        _ ≤ B + (B - 1) * t := by
            apply Nat.add_le_add_left
            exact Nat.mul_le_mul_right t (by omega)
        _ ≤ B * t := by
            calc B + (B - 1) * t ≤ 1 * t + (B - 1) * t := by
                  apply Nat.add_le_add_right
                  rw [one_mul]; omega
              _ = (1 + (B - 1)) * t := (Nat.add_mul 1 (B - 1) t).symm
              _ = B * t := by congr 1; omega
    have hM_le : B * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
    have hMM_lt : N * N < 2 ^ t := by
      calc N * N ≤ (B * t) * (B * t) := Nat.mul_le_mul hN_le hN_le
        _ ≤ (t * t) * (t * t) := Nat.mul_le_mul hM_le hM_le
        _ = t ^ 4 := by
            have h2 : t * t = t ^ 2 := (sq t).symm
            rw [h2, ← pow_add]
        _ < 2 ^ t := pow_four_lt_two_pow B
    have hN_lt : N.factorial < 2 ^ (2 ^ t) := by
      calc N.factorial ≤ N ^ N := factorial_le_self_pow N
        _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) N
        _ = 2 ^ (N * N) := (pow_mul 2 N N).symm
        _ < 2 ^ (2 ^ t) := Nat.pow_lt_pow_right (by decide : 1 < 2) hMM_lt
    exact not_lt_of_ge (hfact_ge t) hN_lt
  -- Now prove an exponential upper bound on all states in `QBig` by induction on SCC rank.
  let rank : Q → ℕ := fun q ↦ (Finset.univ.filter (fun r : Q ↦ Reach q r)).card
  let M : ℕ := 1 + Finset.univ.sup (fun q : Q ↦
    (A.delta q monadicGamma).support.sup (fun m ↦ (A.delta q monadicGamma).coeff m))
  let NTerms : ℕ := 1 + Finset.univ.sup (fun q : Q ↦ (A.delta q monadicGamma).support.card)
  let D : ℕ := max 1 (Finset.univ.sup (fun q : Q ↦
    (A.delta q monadicGamma).support.sup (fun m ↦
      Finset.univ.sup (fun v : Q × Fin 1 ↦ m v))))
  have hM_ge : ∀ (q : Q) (m : Q × Fin 1 →₀ ℕ),
      m ∈ (A.delta q monadicGamma).support → (A.delta q monadicGamma).coeff m ≤ M := by
    intro q m hm
    have h1 : (A.delta q monadicGamma).coeff m ≤
        (A.delta q monadicGamma).support.sup (fun m' ↦ (A.delta q monadicGamma).coeff m') :=
      Finset.le_sup (f := fun m' ↦ (A.delta q monadicGamma).coeff m') hm
    have h2 : (A.delta q monadicGamma).support.sup (fun m' ↦ (A.delta q monadicGamma).coeff m') ≤
        Finset.univ.sup (fun q' : Q ↦
          (A.delta q' monadicGamma).support.sup (fun m' ↦ (A.delta q' monadicGamma).coeff m')) :=
      Finset.le_sup (f := fun q' : Q ↦
        (A.delta q' monadicGamma).support.sup (fun m' ↦ (A.delta q' monadicGamma).coeff m'))
        (Finset.mem_univ q)
    exact le_trans (le_trans h1 h2) (Nat.le_add_left _ 1)
  have hNT_ge : ∀ q : Q, (A.delta q monadicGamma).support.card ≤ NTerms := by
    intro q
    have h1 : (A.delta q monadicGamma).support.card ≤
        Finset.univ.sup (fun q' : Q ↦ (A.delta q' monadicGamma).support.card) :=
      Finset.le_sup (f := fun q' : Q ↦ (A.delta q' monadicGamma).support.card) (Finset.mem_univ q)
    exact le_trans h1 (Nat.le_add_left _ 1)
  have hD_pos : 1 ≤ D := le_max_left 1 _
  have hD_ge : ∀ (q : Q) (m : Q × Fin 1 →₀ ℕ),
      m ∈ (A.delta q monadicGamma).support → ∀ v : Q × Fin 1, m v ≤ D := by
    intro q m hm v
    refine le_trans ?_ (le_max_right 1 _)
    have h1 : m v ≤ Finset.univ.sup (fun w : Q × Fin 1 ↦ m w) :=
      Finset.le_sup (f := fun w ↦ m w) (Finset.mem_univ v)
    have h2 : Finset.univ.sup (fun w : Q × Fin 1 ↦ m w) ≤
        (A.delta q monadicGamma).support.sup (fun m' ↦ Finset.univ.sup (fun w ↦ m' w)) :=
      Finset.le_sup (f := fun m' ↦ Finset.univ.sup (fun w ↦ m' w)) hm
    have h3 : (A.delta q monadicGamma).support.sup (fun m' ↦ Finset.univ.sup (fun w ↦ m' w)) ≤
        Finset.univ.sup (fun q' : Q ↦
          (A.delta q' monadicGamma).support.sup (fun m' ↦ Finset.univ.sup (fun w ↦ m' w))) :=
      Finset.le_sup (f := fun q' : Q ↦
        (A.delta q' monadicGamma).support.sup (fun m' ↦ Finset.univ.sup (fun w ↦ m' w)))
        (Finset.mem_univ q)
    exact le_trans h1 (le_trans h2 h3)
  have hexp_bound : ∀ k : ℕ, ∃ B : ℕ, 1 ≤ B ∧
      ∀ q : Q, QBig q → rank q ≤ k → ∀ n : ℕ, f q n ≤ B ^ (n + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, le_refl 1, fun q _ hrank _ ↦ ?_⟩
      exfalso
      have hpos : 0 < rank q :=
        Finset.card_pos.mpr
          ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, Relation.ReflTransGen.refl⟩⟩
      omega
    | succ k ih =>
      rcases ih with ⟨B₀, hB₀, hih⟩
      let Cinit : ℕ := 1 + Finset.univ.sup (fun q : Q ↦ f q 0)
      let B : ℕ := max Cinit ((NTerms * M + 1) * (B₀ ^ D))
      have hB_pos : 1 ≤ B := le_trans (by omega : 1 ≤ Cinit) (le_max_left _ _)
      have hB₀_le_BD : B₀ ^ D ≤ B := by
        calc B₀ ^ D = 1 * B₀ ^ D := (one_mul _).symm
          _ ≤ (NTerms * M + 1) * B₀ ^ D := Nat.mul_le_mul_right _ (by omega)
          _ ≤ B := le_max_right _ _
      have hB₀_le_B : B₀ ≤ B := le_trans (pow_ge_self hD_pos) hB₀_le_BD
      have hNTM_le_B : NTerms * M ≤ B := by
        have hBD_pos : 1 ≤ B₀ ^ D := Nat.one_le_pow D B₀ (by omega)
        calc NTerms * M ≤ NTerms * M + 1 := Nat.le_succ _
          _ = (NTerms * M + 1) * 1 := (mul_one _).symm
          _ ≤ (NTerms * M + 1) * B₀ ^ D := Nat.mul_le_mul_left _ hBD_pos
          _ ≤ B := le_max_right _ _
      have hstep_all : ∀ n : ℕ, ∀ q : Q, QBig q → rank q ≤ k + 1 → f q n ≤ B ^ (n + 1) := by
        intro n
        induction n with
        | zero =>
          intro q _ _
          have h0 : f q 0 ≤ Cinit :=
            le_trans (Finset.le_sup (f := fun q' : Q ↦ f q' 0) (Finset.mem_univ q))
              (Nat.le_add_left _ 1)
          rw [zero_add, pow_one]
          exact le_trans h0 (le_max_left _ _)
        | succ n ihn =>
          intro q hq hrank
          by_cases hlt : rank q ≤ k
          · exact le_trans (hih q hq hlt (n + 1)) (Nat.pow_le_pow_left hB₀_le_B _)
          · have hrk : rank q = k + 1 := by omega
            change A.evalState q (monadicTree (n + 1)) ≤ B ^ (n + 2)
            rw [monadicTree_succ, WATA.evalState_node, MvPolynomial.eval_eq']
            have hterm_le : ∀ m ∈ (A.delta q monadicGamma).support,
                (A.delta q monadicGamma).coeff m *
                  (∏ v : Q × Fin 1, (A.evalState v.1 (monadicTree n)) ^ (m v)) ≤
                  M * B ^ (n + 1) := by
              intro m hm
              have hc : (A.delta q monadicGamma).coeff m ≤ M := hM_ge q m hm
              rcases hmono_form q m hm with rfl | ⟨q', d, hd1, rfl⟩
              · have hprod1 : (∏ v : Q × Fin 1,
                    (A.evalState v.1 (monadicTree n)) ^ ((0 : Q × Fin 1 →₀ ℕ) v)) = 1 :=
                  Finset.prod_eq_one fun v _ ↦ by simp
                rw [hprod1, mul_one]
                exact le_trans hc (Nat.le_mul_of_pos_right M (Nat.pow_pos (by omega)))
              · have hprod : (∏ v : Q × Fin 1,
                    (A.evalState v.1 (monadicTree n)) ^
                      ((Finsupp.single (q', (0 : Fin 1)) d) v)) = (f q' n) ^ d := by
                  rw [Finset.prod_eq_single (q', (0 : Fin 1))]
                  · simp [f]
                  · intro ⟨r, j⟩ _ hne
                    have hj : j = 0 := Subsingleton.elim j 0
                    subst hj
                    have hpair : (q', (0 : Fin 1)) ≠ (r, (0 : Fin 1)) := fun h ↦ hne h.symm
                    simp [hpair]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hprod]
                refine Nat.mul_le_mul hc ?_
                have hedge : Edge q q' d := ⟨hd1, hm⟩
                have hact' : Active q' := by
                  rcases hq.1 with ⟨q₀, hq₀, hr₀⟩
                  exact ⟨q₀, hq₀, hr₀.tail ⟨d, hedge⟩⟩
                have hrank_le : rank q' ≤ rank q := by
                  refine Finset.card_le_card fun r hr ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                  exact Relation.ReflTransGen.head ⟨d, hedge⟩ hr
                by_cases hbig' : QBig q'
                · by_cases hlt' : rank q' ≤ k
                  · have hd_le : d ≤ D := by
                      have h1 := hD_ge q (Finsupp.single (q', 0) d) hm (q', 0)
                      simpa using h1
                    calc (f q' n) ^ d ≤ (B₀ ^ (n + 1)) ^ d :=
                          Nat.pow_le_pow_left (hih q' hbig' hlt' n) d
                      _ ≤ (B₀ ^ (n + 1)) ^ D :=
                          Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hd_le
                      _ = (B₀ ^ D) ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]
                      _ ≤ B ^ (n + 1) := Nat.pow_le_pow_left hB₀_le_BD (n + 1)
                  · have hreq : rank q' = rank q := by omega
                    have hsub : Finset.univ.filter (fun r : Q ↦ Reach q' r) ⊆
                        Finset.univ.filter (fun r : Q ↦ Reach q r) := by
                      intro r hr
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                      exact Relation.ReflTransGen.head ⟨d, hedge⟩ hr
                    have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hreq.symm)
                    have hback : Reach q' q := by
                      have hqmem : q ∈ Finset.univ.filter (fun r : Q ↦ Reach q r) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ q, Relation.ReflTransGen.refl⟩
                      rw [← heq_set, Finset.mem_filter] at hqmem
                      exact hqmem.2
                    have hd_eq : d = 1 := hno_super_cycle hq hedge hback
                    rw [hd_eq, pow_one]
                    exact ihn q' hbig' (by omega)
                · have hle1 : f q' n ≤ 1 := by
                    by_contra hgt
                    exact hbig' ⟨hact', ⟨n, by omega⟩⟩
                  calc (f q' n) ^ d ≤ 1 ^ d := Nat.pow_le_pow_left hle1 d
                    _ = 1 := one_pow d
                    _ ≤ B ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
            calc ∑ m ∈ (A.delta q monadicGamma).support,
                  (A.delta q monadicGamma).coeff m *
                    ∏ v : Q × Fin 1, (A.evalState v.1 (monadicTree n)) ^ (m v)
                ≤ ∑ _m ∈ (A.delta q monadicGamma).support, M * B ^ (n + 1) :=
                  Finset.sum_le_sum hterm_le
              _ = (A.delta q monadicGamma).support.card * (M * B ^ (n + 1)) := by simp
              _ ≤ NTerms * (M * B ^ (n + 1)) := Nat.mul_le_mul_right _ (hNT_ge q)
              _ = (NTerms * M) * B ^ (n + 1) := (mul_assoc _ _ _).symm
              _ ≤ B * B ^ (n + 1) := Nat.mul_le_mul_right _ hNTM_le_B
              _ = B ^ (n + 2) := (pow_succ' B (n + 1)).symm
      exact ⟨B, hB_pos, fun q hq hr n ↦ hstep_all n q hq hr⟩
  rcases hexp_bound (Fintype.card Q) with ⟨B, hB_pos, hB⟩
  let C : ℕ := (Fintype.card Q + 1) * B
  have hC_pos : 1 ≤ C := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hfact_le : ∀ n : ℕ, n.factorial ≤ C ^ (n + 1) := by
    intro n
    rw [← hsum_fact n]
    have hq_le : ∀ q ∈ Q₀, f q n ≤ B ^ (n + 1) := by
      intro q hq
      by_cases hbig : QBig q
      · exact hB q hbig (Finset.card_le_univ _) n
      · have hact : Active q := ⟨q, hq, Relation.ReflTransGen.refl⟩
        have hle1 : f q n ≤ 1 := by
          by_contra hgt
          exact hbig ⟨hact, ⟨n, by omega⟩⟩
        exact le_trans hle1 (Nat.one_le_pow _ _ (by omega))
    calc ∑ q ∈ Q₀, f q n ≤ ∑ _q ∈ Q₀, B ^ (n + 1) := Finset.sum_le_sum hq_le
      _ = Q₀.card * B ^ (n + 1) := by simp
      _ ≤ (Fintype.card Q + 1) * B ^ (n + 1) :=
          Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) (Nat.le_succ _))
      _ ≤ (Fintype.card Q + 1) ^ (n + 1) * B ^ (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero n) _)
      _ = C ^ (n + 1) := (mul_pow _ _ _).symm
  rcases exists_pow_lt_factorial C hC_pos with ⟨n, hn⟩
  exact not_lt_of_ge (hfact_le n) hn

/-- Strict inclusion `Rec_pol(ℕ) ⊂ Rec_alt(ℕ)` (Example 4.2 & Proposition 4.3). -/
theorem recPol_nat_ssubset_recAlt_nat :
    RecPol.{u, 0} ℕ ⊂ RecAlt.{u, 0} ℕ := by
  refine ⟨recPol_subset_recAlt ℕ, ?_⟩
  intro hsub
  have hmem : (⟨monadicAlphabet.{u}, exFactorialWATA.{u}.lang⟩ : WeightedTreeLang.{u, 0} ℕ) ∈
      RecAlt.{u, 0} ℕ :=
    (mem_recAlt_iff).mpr exFactorialWATA.{u}.isRecAlt_lang
  exact exFactorial_not_recPol ((mem_recPol_iff).mp (hsub hmem))

/-- Proposition 4.3 (`prop:pol-wta-weaker`): there exists a commutative semiring `K` such that
`Rec_pol(K) ⊂ Rec_alt(K)`. -/
theorem exists_commSemiring_recPol_ssubset_recAlt :
    ∃ (K : Type) (_ : CommSemiring K), RecPol.{u, 0} K ⊂ RecAlt.{u, 0} K :=
  ⟨ℕ, inferInstance, recPol_nat_ssubset_recAlt_nat⟩

end Papers.arxiv_2608_24262
