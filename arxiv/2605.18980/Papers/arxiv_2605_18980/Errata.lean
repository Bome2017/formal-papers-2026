module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18980.Defs
public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formal Disproofs and Counterexamples for Source Discrepancies (`arXiv:2605.18980v1`)

Machine-checked `sorry`-free counterexample theorems and joint non-vacuity witnesses under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for the discrepancies in
`main.tex`:

1. **Verbal definition of saturation** (`main.tex:546`): `erratum_saturation_verbal_def`.
2. **Quadratic-factor lemma `sec:cert-quadr-fact`** (`main.tex:1630-1638, 2738-2745`):
   `erratum_cert_quad_factor_disproof` and `erratum_cert_quad_factor_nonvacuous`.
3. **Raising-multiplicity proposition `sec:addit-constr-from-3`** (`main.tex:2771-2780`):
   `erratum_raise_mult_zero_n`, `erratum_raise_mult_lt_n`, and `erratum_raise_mult_lt_m`.
4. **Redundant-interval midpoint typo `sec:remov-redund-strictl-7`** (`main.tex:1371-1372, 1380`):
   `erratum_remove_between_midpoint_typo`.
5. **Algorithms 1 and 2 (`sec:addit-constr-from-4`, `sec:addit-constr-from-5`)**
   (`main.tex:998-1001, 1043-1056`): `erratum_alg1_negative_max`, `erratum_alg1_bound_root`,
   `erratum_alg2_const_zero_h`, and `erratum_alg2_even_extra_root`.
6. **Algorithms 5, 6, 7, and 8 edge cases**
   (`main.tex:1557, 1567-1568, 2318, 2365, 2419, 2428`): `erratum_alg5_loop_skips_zero`,
   `erratum_alg6_zero_top`, `erratum_alg8_N_zero`, `erratum_alg8_delta_bugs`, and
   `erratum_alg7_log_stall`.
7. **Worked-example arithmetic and set typos** (`main.tex:1135, 1141-1148, 1340-1351, 1577`):
   `erratum_example_compact_3`, `erratum_example_remove_disj_3`, and
   `erratum_example_remove_left_set`.

## Axioms

All declarations in this module depend solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Private Structural Helpers -/

section Helpers

private lemma eval_nonneg_of_isSumSq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {σ : R[X]} (hσ : IsSumSq σ) (x : R) : 0 ≤ σ.eval x := by
  induction hσ with
  | zero => simp
  | sq_add a _ ih =>
    rw [eval_add, eval_mul]
    exact add_nonneg (mul_self_nonneg _) ih

private lemma isSumSq_factor_sq_of_eval_eq_zero {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {σ : K[X]} (hσ : IsSumSq σ) {r : K} (hr : σ.eval r = 0) :
    ∃ q : K[X], IsSumSq q ∧ σ = (X - C r) ^ 2 * q := by
  induction hσ with
  | zero => exact ⟨0, .zero, by simp⟩
  | @sq_add a s hs ih =>
    have ha_nn : 0 ≤ a.eval r * a.eval r := mul_self_nonneg (a.eval r)
    have hs_nn : 0 ≤ s.eval r := eval_nonneg_of_isSumSq hs r
    rw [eval_add, eval_mul] at hr
    have ha_sq0 : a.eval r * a.eval r = 0 := by linarith
    have hs0 : s.eval r = 0 := by linarith
    have ha0 : a.eval r = 0 := mul_self_eq_zero.mp ha_sq0
    obtain ⟨b, hb⟩ := dvd_iff_isRoot.mpr ha0
    obtain ⟨q, hq_ss, hq_eq⟩ := ih hs0
    refine ⟨b * b + q, .sq_add b hq_ss, ?_⟩
    rw [hb, hq_eq]
    ring

private lemma odd_pow_nonneg_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} (hm : Odd m) {x : K} : 0 ≤ x ^ m ↔ 0 ≤ x := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_add, pow_one, pow_mul]
  constructor
  · intro h
    by_contra! hx
    have hsq : 0 < (x ^ 2) ^ k := pow_pos (sq_pos_of_ne_zero hx.ne) k
    exact (mul_neg_of_pos_of_neg hsq hx).not_ge h
  · intro hx
    exact mul_nonneg (pow_nonneg (sq_nonneg x) k) hx

private lemma odd_pow_nonpos_of_nonpos {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} (hm : Odd m) {x : K} (hx : x ≤ 0) : x ^ m ≤ 0 := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_add, pow_one, pow_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg x) k) hx

private lemma even_pow_nonneg_self {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (hn : Even n) (x : K) : 0 ≤ x ^ n := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, pow_mul]
  exact pow_nonneg (sq_nonneg x) k

private lemma uniBasicClosedSet_neg_add_two_mul_pow_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : ℕ} (ha : Odd a) (hb : Even b) (hb0 : 0 < b) :
    uniBasicClosedSet ({-(X + 2) * X ^ a * (X - 1) ^ b} : Set K[X]) =
      unionIcc ![(-2 : K), 1] ![0, 1] := by
  ext x
  simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, eval_mul, eval_neg,
    eval_add, eval_X, eval_ofNat, eval_pow, eval_sub, eval_one, mem_unionIcc_iff]
  have h1_iff : (∃ i : Fin 2, (![(-2 : K), 1] i) ≤ x ∧ x ≤ ![0, 1] i) ↔
      ((-2 : K) ≤ x ∧ x ≤ 0) ∨ x = 1 := by
    rw [Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr (le_antisymm h1.2 h1.1),
      fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr ⟨h1.ge, h1.le⟩⟩
  rw [h1_iff]
  rcases eq_or_ne x 1 with rfl | hx1
  · simp [hb0.ne']
  · have hxb_pos : 0 < (x - 1) ^ b := by
      obtain ⟨k, rfl⟩ := hb
      rw [← two_mul, pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx1)) k
    constructor
    · intro h
      have h1 : 0 ≤ -(x + 2) * x ^ a := nonneg_of_mul_nonneg_left h hxb_pos
      rcases lt_or_ge x (-2) with hlt | hge
      · have hpos : 0 < -(x + 2) := by linarith
        have hxa : x ^ a < 0 := by
          by_contra! hnn
          have hx0 : 0 ≤ x := (odd_pow_nonneg_iff ha).mp hnn
          linarith
        exfalso
        exact (mul_neg_of_pos_of_neg hpos hxa).not_ge h1
      · rcases le_or_gt x 0 with hle0 | hgt0
        · exact Or.inl ⟨hge, hle0⟩
        · have hneg : -(x + 2) < 0 := by linarith
          have hxa : 0 < x ^ a := pow_pos hgt0 a
          exfalso
          exact (mul_neg_of_neg_of_pos hneg hxa).not_ge h1
    · rintro (⟨h1, h2⟩ | rfl)
      · have hxa : x ^ a ≤ 0 := odd_pow_nonpos_of_nonpos ha h2
        have hmul : 0 ≤ -(x + 2) * x ^ a :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) hxa
        exact mul_nonneg hmul hxb_pos.le
      · exact False.elim (hx1 rfl)

private lemma isOrderedIntervalFamily_negTwoZero_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : IsOrderedIntervalFamily ![(-2 : K), 1] ![0, 1] := by
  rw [isOrderedIntervalFamily_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp_all

end Helpers

/-! ### 1. Verbal Definition of Saturation (`main.tex:546`) -/

section VerbalSaturation

/-- The literal intersection of all quadratic modules containing a quadratic module `Q` equals
`Q` itself. -/
theorem erratum_saturation_intersection_eq_self {R : Type*} [CommRing R] (Q : AddSubmonoid R)
    (hQ : Q.IsQuadraticModule) :
    (⨅ (M : AddSubmonoid R) (_ : M.IsQuadraticModule) (_ : Q ≤ M), M) = Q :=
  le_antisymm (iInf_le_of_le Q (iInf_le_of_le hQ (iInf_le _ le_rfl)))
    (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hQM ↦ hQM)

/-- **Verbal definition of saturation**: the intersection of all quadratic modules containing
a quadratic module `Q` trivially equals `Q`, whereas `Q := QM({X ^ 3})` over `ℝ[X]` is not
saturated: `X` is nonnegative on `uniBasicClosedSet {X ^ 3} = [0, ∞)` and hence lies in
`quadraticModuleSaturation Q`, yet `X ∉ Q`. -/
theorem erratum_saturation_verbal_def :
    (∀ {R : Type*} [CommRing R] (Q : AddSubmonoid R), Q.IsQuadraticModule →
      (⨅ (M : AddSubmonoid R) (_ : M.IsQuadraticModule) (_ : Q ≤ M), M) = Q) ∧
    (let Q : AddSubmonoid ℝ[X] := AddSubmonoid.quadraticModuleClosure ({X ^ 3} : Set ℝ[X])
    Q.IsQuadraticModule ∧
      uniBasicClosedSet ({X ^ 3} : Set ℝ[X]) = Set.Ici (0 : ℝ) ∧
      X ∈ quadraticModuleSaturation Q ∧
      X ∉ Q ∧
      quadraticModuleSaturation Q ≠
        ⨅ (M : AddSubmonoid ℝ[X]) (_ : M.IsQuadraticModule) (_ : Q ≤ M), M) := by
  refine ⟨fun Q hQ ↦ erratum_saturation_intersection_eq_self Q hQ, ?_⟩
  dsimp only
  let Q : AddSubmonoid ℝ[X] := AddSubmonoid.quadraticModuleClosure ({X ^ 3} : Set ℝ[X])
  have hQ : Q.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  have hS : uniBasicClosedSet ({X ^ 3} : Set ℝ[X]) = Set.Ici (0 : ℝ) := by
    ext x
    simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, eval_pow, eval_X,
      Set.mem_Ici]
    exact odd_pow_nonneg_iff (by decide : Odd 3)
  have hX_sat : X ∈ quadraticModuleSaturation Q := by
    have hsat := quadraticModuleSaturation_quadraticModuleClosure_eq ({X ^ 3} : Finset ℝ[X])
    rw [Finset.coe_singleton] at hsat
    have hmem : X ∈ (quadraticModuleSaturation Q : Set ℝ[X]) := by
      rw [show (quadraticModuleSaturation Q : Set ℝ[X]) = posSet (uniBasicClosedSet {X ^ 3})
        from hsat, mem_posSet_iff]
      intro x hx
      rw [hS, Set.mem_Ici] at hx
      simpa using hx
    exact SetLike.mem_coe.mp hmem
  have hX_not : X ∉ Q := by
    intro hmem
    dsimp only [Q] at hmem
    rw [← Finset.coe_singleton (X ^ 3 : ℝ[X]), mem_quadraticModuleClosure_finset_iff] at hmem
    obtain ⟨σ₀, σ, hσ₀, _, heq⟩ := hmem
    simp only [Finset.sum_singleton] at heq
    have hev0 : σ₀.eval 0 = 0 := by
      have h := congrArg (eval 0) heq
      simpa using h.symm
    obtain ⟨q, _, hq_eq⟩ := isSumSq_factor_sq_of_eval_eq_zero hσ₀ hev0
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 1) heq
    have hcσ₀ : σ₀.coeff 1 = 0 := by
      rw [hq_eq, C_0, sub_zero, mul_comm, coeff_mul_X_pow']
      simp
    have hcσ₁ : (σ (X ^ 3) * X ^ 3).coeff 1 = 0 := by
      rw [show (1 : ℕ) = 1 from rfl, coeff_mul_X_pow']
      simp
    rw [coeff_add, hcσ₀, hcσ₁, add_zero, coeff_X_one] at hcoeff
    exact one_ne_zero hcoeff
  have hne : quadraticModuleSaturation Q ≠
      ⨅ (M : AddSubmonoid ℝ[X]) (_ : M.IsQuadraticModule) (_ : Q ≤ M), M := by
    rw [erratum_saturation_intersection_eq_self Q hQ]
    intro heq
    exact hX_not (heq ▸ hX_sat)
  exact ⟨hQ, hS, hX_sat, hX_not, hne⟩

end VerbalSaturation

/-! ### 2. Quadratic-Factor Lemma (`sec:cert-quadr-fact`, `main.tex:1630-1638, 2738-2745`) -/

section CertQuadFactor

/-- **Disproof of `sec:cert-quadr-fact`**: over any ordered field `K`, for any
`a₀ ≤ b_i < c₁ ≤ c₂ < a₁ ≤ b_k` and any odd `m₁, m₂`, the point `c₁` lies in the basic closed
set of `{X - a₀, (X - b_i)(X - c₁)^m₁, (X - c₂)^m₂(X - a₁), -(X - b_k)}` while
`(X - b_i)(X - a₁)` evaluates strictly negatively at `c₁`, so `(X - b_i)(X - a₁)` never
belongs to the generated quadratic module. -/
theorem erratum_cert_quad_factor_disproof {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a₀ b_i c₁ c₂ a₁ b_k : K} (ha₀ : a₀ ≤ b_i) (hb_i : b_i < c₁)
    (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < a₁) (ha₁ : a₁ ≤ b_k) {m₁ m₂ : ℕ} (hm₁ : Odd m₁)
    (hm₂ : Odd m₂) :
    (X - C b_i) * (X - C a₁) ∉ AddSubmonoid.quadraticModuleClosure
      ({X - C a₀, (X - C b_i) * (X - C c₁) ^ m₁,
        (X - C c₂) ^ m₂ * (X - C a₁), -(X - C b_k)} : Set K[X]) := by
  intro hmem
  let G : Set K[X] := {X - C a₀, (X - C b_i) * (X - C c₁) ^ m₁,
    (X - C c₂) ^ m₂ * (X - C a₁), -(X - C b_k)}
  have hc₁_mem : c₁ ∈ uniBasicClosedSet G := by
    intro g hg
    rcases hg with rfl | rfl | rfl | rfl
    · simp only [eval_sub, eval_X, eval_C, sub_nonneg]; linarith
    · simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        zero_pow hm₁.pos.ne', mul_zero, le_rfl]
    · simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_nonneg_of_nonpos_of_nonpos
        (odd_pow_nonpos_of_nonpos hm₂ (sub_nonpos.mpr hc₁₂))
        (sub_nonpos.mpr (hc₁₂.trans hc₂.le))
    · simp only [eval_neg, eval_sub, eval_X, eval_C, neg_nonneg, sub_nonpos]
      exact (hc₁₂.trans hc₂.le).trans ha₁
  have hev := eval_nonneg_of_mem_quadraticModuleClosure hmem hc₁_mem
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
  have hneg : (c₁ - b_i) * (c₁ - a₁) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hb_i) (sub_neg.mpr (hc₁₂.trans_lt hc₂))
  exact hneg.not_ge hev

/-- Joint non-vacuity witness on `ℚ` for `erratum_cert_quad_factor_disproof` at
`(a₀, b_i, c₁, c₂, a₁, b_k, m₁, m₂) = (0, 1, 2, 3, 4, 5, 1, 1)`. -/
theorem erratum_cert_quad_factor_nonvacuous :
    (0 : ℚ) ≤ 1 ∧ (1 : ℚ) < 2 ∧ (2 : ℚ) ≤ 3 ∧ (3 : ℚ) < 4 ∧ (4 : ℚ) ≤ 5 ∧
      Odd 1 ∧ Odd 1 ∧
      (X - C (1 : ℚ)) * (X - C 4) ∉ AddSubmonoid.quadraticModuleClosure
        ({X - C (0 : ℚ), (X - C 1) * (X - C 2) ^ 1,
          (X - C 3) ^ 1 * (X - C 4), -(X - C 5)} : Set ℚ[X]) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide,
    erratum_cert_quad_factor_disproof (a₀ := (0 : ℚ)) (b_i := 1) (c₁ := 2) (c₂ := 3)
      (a₁ := 4) (b_k := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by decide)⟩

end CertQuadFactor

/-! ### 3. Raising Multiplicity (`sec:addit-constr-from-3`, `main.tex:2771-2780`) -/

section RaiseMultiplicity

private lemma raise_mult_setup {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : ℕ} (ha : Odd a) (hb : Even b) (hb0 : 0 < b) :
    IsOrderedIntervalFamily ![(-2 : K), 1] ![0, 1] ∧
      uniBasicClosedSet ({-(X + 2) * X ^ a * (X - 1) ^ b} : Set K[X]) =
        unionIcc ![(-2 : K), 1] ![0, 1] ∧
      ∀ x ∈ uniBasicClosedSet ({-(X + 2) * X ^ a * (X - 1) ^ b} : Set K[X]), |x| ≤ (2 : K) := by
  have hS := uniBasicClosedSet_neg_add_two_mul_pow_eq (K := K) ha hb hb0
  refine ⟨isOrderedIntervalFamily_negTwoZero_one, hS, fun x hx ↦ ?_⟩
  rw [hS] at hx
  rcases mem_unionIcc_iff.mp hx with ⟨i, hci, hdi⟩
  fin_cases i
  · rw [abs_le]; exact ⟨by simpa using hci, by simpa using hdi.trans (by norm_num)⟩
  · have hx1 : x = 1 := le_antisymm (by simpa using hdi) (by simpa using hci)
    subst hx1; norm_num

private lemma mul_pow_odd_ne_sumSq_add_mul_even {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {s r : K[X]} {a : K} (hs : s.eval a ≠ 0) :
    ∀ (k : ℕ) {σ₀ : K[X]}, IsSumSq σ₀ →
      s * (X - C a) ^ (2 * k + 1) ≠ σ₀ + r * (X - C a) ^ (2 * k + 2) := by
  intro k
  induction k with
  | zero =>
    intro σ₀ hσ₀ heq
    have heva : σ₀.eval a = 0 := by
      have h := congrArg (eval a) heq
      simpa using h.symm
    obtain ⟨q, _, hq_eq⟩ := isSumSq_factor_sq_of_eval_eq_zero hσ₀ heva
    have hpow : s * (X - C a) = ((X - C a) * (q + r)) * (X - C a) := by
      rw [pow_one] at heq
      rw [heq, hq_eq]; ring
    have hcancel : s = (X - C a) * (q + r) := mul_right_cancel₀ (X_sub_C_ne_zero a) hpow
    have ha := congrArg (eval a) hcancel
    simp [hs] at ha
  | succ k ih =>
    intro σ₀ hσ₀ heq
    have heva : σ₀.eval a = 0 := by
      have h := congrArg (eval a) heq
      simpa using h.symm
    obtain ⟨q, hq_ss, hq_eq⟩ := isSumSq_factor_sq_of_eval_eq_zero hσ₀ heva
    have hmul : (X - C a) ^ 2 * (s * (X - C a) ^ (2 * k + 1)) =
        (X - C a) ^ 2 * (q + r * (X - C a) ^ (2 * k + 2)) := by
      calc (X - C a) ^ 2 * (s * (X - C a) ^ (2 * k + 1))
          = s * (X - C a) ^ (2 * (k + 1) + 1) := by ring
        _ = σ₀ + r * (X - C a) ^ (2 * (k + 1) + 2) := heq
        _ = (X - C a) ^ 2 * (q + r * (X - C a) ^ (2 * k + 2)) := by
          rw [hq_eq]; ring
    have hdiv := mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero a)) hmul
    exact ih hq_ss hdiv

private lemma not_mem_qm_singleton_of_root_gap {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f q₀ s : K[X]} {a : K} (k : ℕ)
    (hf : f = q₀ * (X - C a) ^ (2 * k + 2)) (hs : s.eval a ≠ 0) :
    s * (X - C a) ^ (2 * k + 1) ∉ AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
  intro hmem
  rw [← Finset.coe_singleton f, mem_quadraticModuleClosure_finset_iff] at hmem
  obtain ⟨σ₀, σ, hσ₀, _, heq⟩ := hmem
  simp only [Finset.sum_singleton] at heq
  refine mul_pow_odd_ne_sumSq_add_mul_even (s := s) (r := σ f * q₀) (a := a) hs k hσ₀ ?_
  rw [heq, hf]; ring

/-- **Counterexample for `n = 0`**: `f = -(X + 2) * X * (X - 1) ^ 2` cuts out the bounded
ordered union `[-2, 0] ∪ [1, 1]` and is divisible by `X ^ 1 * (X - 1) ^ 0` (`Odd 1`, `Even 0`),
yet `X * (X - 1) ∉ QM({f})`. -/
theorem erratum_raise_mult_zero_n {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let f : K[X] := -(X + 2) * X * (X - 1) ^ 2
    let c : Fin 2 → K := ![-2, 1]; let d : Fin 2 → K := ![0, 1]
    IsOrderedIntervalFamily c d ∧ uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d ∧
      (∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ (2 : K)) ∧
      Odd 1 ∧ Even 0 ∧ (X - C (d 0)) ^ 1 * (X - C (c 1)) ^ 0 ∣ f ∧
      (X - C (d 0)) ^ 1 * (X - C (c 1)) ^ (0 + 1) ∉
        AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
  dsimp only
  let f : K[X] := -(X + 2) * X * (X - 1) ^ 2
  have hsetup := raise_mult_setup (K := K) (by decide : Odd 1) (by decide : Even 2)
    (by decide : 0 < 2)
  rw [show -(X + 2) * X ^ 1 * (X - 1) ^ 2 = f by simp [f]] at hsetup
  refine ⟨hsetup.1, hsetup.2.1, hsetup.2.2, by decide, by decide, ?_, ?_⟩
  · refine ⟨-(X + 2) * (X - 1) ^ 2, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, C_0, sub_zero,
      pow_one, pow_zero, mul_one]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, C_0, sub_zero,
      pow_one, C_1]
    simpa [f] using not_mem_qm_singleton_of_root_gap (K := K) (f := f) (q₀ := -(X + 2) * X)
      (s := X) (a := 1) 0 (by simp [f]) (by simp)

/-- **Counterexample for `0 < n < ord_{c₁}(f)`**: `f = -(X + 2) * X * (X - 1) ^ 4` cuts out
`[-2, 0] ∪ [1, 1]` and is divisible by `X ^ 1 * (X - 1) ^ 2`, yet
`X * (X - 1) ^ 3 ∉ QM({f})`. -/
theorem erratum_raise_mult_lt_n {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let f : K[X] := -(X + 2) * X * (X - 1) ^ 4
    let c : Fin 2 → K := ![-2, 1]; let d : Fin 2 → K := ![0, 1]
    IsOrderedIntervalFamily c d ∧ uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d ∧
      (∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ (2 : K)) ∧
      Odd 1 ∧ Even 2 ∧ (X - C (d 0)) ^ 1 * (X - C (c 1)) ^ 2 ∣ f ∧
      (X - C (d 0)) ^ 1 * (X - C (c 1)) ^ (2 + 1) ∉
        AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
  dsimp only
  let f : K[X] := -(X + 2) * X * (X - 1) ^ 4
  have hsetup := raise_mult_setup (K := K) (by decide : Odd 1) (by decide : Even 4)
    (by decide : 0 < 4)
  rw [show -(X + 2) * X ^ 1 * (X - 1) ^ 4 = f by simp [f]] at hsetup
  refine ⟨hsetup.1, hsetup.2.1, hsetup.2.2, by decide, by decide, ?_, ?_⟩
  · refine ⟨-(X + 2) * (X - 1) ^ 2, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, C_0, sub_zero,
      pow_one, C_1]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, C_0, sub_zero,
      pow_one, C_1]
    simpa [f] using not_mem_qm_singleton_of_root_gap (K := K) (f := f) (q₀ := -(X + 2) * X)
      (s := X) (a := 1) 1 (by simp [f]) (by simp)

/-- **Counterexample for `m < ord_{d₀}(f)`**: `f = -(X + 2) * X ^ 3 * (X - 1) ^ 2` cuts out
`[-2, 0] ∪ [1, 1]` and is divisible by `X ^ 1 * (X - 1) ^ 2`, yet
`X * (X - 1) ^ 3 ∉ QM({f})`. -/
theorem erratum_raise_mult_lt_m {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let f : K[X] := -(X + 2) * X ^ 3 * (X - 1) ^ 2
    let c : Fin 2 → K := ![-2, 1]; let d : Fin 2 → K := ![0, 1]
    IsOrderedIntervalFamily c d ∧ uniBasicClosedSet ({f} : Set K[X]) = unionIcc c d ∧
      (∀ x ∈ uniBasicClosedSet ({f} : Set K[X]), |x| ≤ (2 : K)) ∧
      Odd 1 ∧ Even 2 ∧ (X - C (d 0)) ^ 1 * (X - C (c 1)) ^ 2 ∣ f ∧
      (X - C (d 0)) ^ 1 * (X - C (c 1)) ^ (2 + 1) ∉
        AddSubmonoid.quadraticModuleClosure ({f} : Set K[X]) := by
  dsimp only
  let f : K[X] := -(X + 2) * X ^ 3 * (X - 1) ^ 2
  have hsetup := raise_mult_setup (K := K) (by decide : Odd 3) (by decide : Even 2)
    (by decide : 0 < 2)
  refine ⟨hsetup.1, hsetup.2.1, hsetup.2.2, by decide, by decide, ?_, ?_⟩
  · refine ⟨-(X + 2) * X ^ 2, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, C_0, sub_zero,
      pow_one, C_1]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, C_0, sub_zero,
      pow_one, C_1]
    have hg := not_mem_qm_singleton_of_root_gap (K := K) (f := f)
      (q₀ := -(X + 2) * X * (X - 1) ^ 2) (s := (X - 1) ^ 3) (a := 0) 0 (by simp [f]; ring)
      (by simp)
    rw [mul_comm] at hg
    simpa [f] using hg

end RaiseMultiplicity

/-! ### 4. Midpoint Typo in `sec:remov-redund-strictl-7` (`main.tex:1371-1372, 1380`) -/

section RemoveBetweenMidpointTypo

/-- **Counterexample to literal `sec:remov-redund-strictl-7`**: for
`f = -(X - 2)(X - 4)(X - 5)(X - 6)(X - 7)(X - 8)` with `S(f) = [2, 4] ∪ [5, 6] ∪ [7, 8]`,
both `4` and `7` are simple roots (`γ₁ = γ₂ = 2`), yet the literal formula
`p := (X - 4)^2 * (X - 7)^2 * (X - (5 - 4)/2) * (X - (7 - 6)/2)` is globally nonnegative on `ℝ`
and strictly positive on `[5, 6]`, so `f + C α * p > 0` on `[5, 6]` for every `α > 0`. -/
theorem erratum_remove_between_midpoint_typo :
    let f : ℝ[X] := -(X - 2) * (X - 4) * (X - 5) * (X - 6) * (X - 7) * (X - 8)
    let c : Fin 3 → ℝ := ![2, 5, 7]
    let d : Fin 3 → ℝ := ![4, 6, 8]
    let p : ℝ[X] := (X - 4) ^ 2 * (X - 7) ^ 2 *
      (X - C ((5 - 4) / 2)) * (X - C ((7 - 6) / 2))
    IsOrderedIntervalFamily c d ∧
      uniBasicClosedSet ({f} : Set ℝ[X]) = unionIcc c d ∧
      f.rootMultiplicity 4 = 1 ∧ f.rootMultiplicity 7 = 1 ∧
      (∀ x : ℝ, 0 ≤ p.eval x) ∧
      uniBasicClosedSet ({p} : Set ℝ[X]) = Set.univ ∧
      ∀ α : ℝ, 0 < α →
        (∀ x ∈ Set.Icc (5 : ℝ) 6, 0 < (f + C α * p).eval x) ∧
        Set.Icc (5 : ℝ) 6 ⊆ uniBasicClosedSet ({f + C α * p} : Set ℝ[X]) ∧
        ¬ Disjoint (uniBasicClosedSet ({f + C α * p} : Set ℝ[X])) (Set.Icc (5 : ℝ) 6) := by
  dsimp only
  let f : ℝ[X] := -(X - 2) * (X - 4) * (X - 5) * (X - 6) * (X - 7) * (X - 8)
  let c : Fin 3 → ℝ := ![2, 5, 7]
  let d : Fin 3 → ℝ := ![4, 6, 8]
  let p : ℝ[X] := (X - 4) ^ 2 * (X - 7) ^ 2 *
    (X - C ((5 - 4) / 2)) * (X - C ((7 - 6) / 2))
  have hord : IsOrderedIntervalFamily c d := by
    rw [isOrderedIntervalFamily_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> norm_num [c, d]
    · fin_cases i <;> fin_cases j <;> simp_all [c, d] <;> norm_num
  have hS : uniBasicClosedSet ({f} : Set ℝ[X]) = unionIcc c d := by
    ext x
    simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, mem_unionIcc_iff]
    have hIcc : (∃ i : Fin 3, c i ≤ x ∧ x ≤ d i) ↔
        (2 ≤ x ∧ x ≤ 4) ∨ (5 ≤ x ∧ x ≤ 6) ∨ (7 ≤ x ∧ x ≤ 8) := by
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> dsimp only [c, d] at hi <;> norm_num at hi <;> tauto
      · rintro (h | h | h)
        · exact ⟨0, by simpa [c, d] using h⟩
        · exact ⟨1, by simpa [c, d] using h⟩
        · exact ⟨2, by simpa [c, d] using h⟩
    rw [hIcc]
    have hev : f.eval x = -((x - 2) * (x - 4)) * ((x - 5) * (x - 6)) * ((x - 7) * (x - 8)) := by
      simp only [f, eval_mul, eval_neg, eval_sub, eval_X, eval_ofNat]; ring
    rw [hev]
    rcases lt_or_ge x 2 with h2 | h2
    · constructor
      · intro h
        have h1 : 0 < (x - 2) * (x - 4) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have h2' : 0 < (x - 5) * (x - 6) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have h3 : 0 < (x - 7) * (x - 8) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith [mul_pos (mul_pos h1 h2') h3]
      · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith
    · rcases le_or_gt x 4 with h4 | h4
      · refine ⟨fun _ ↦ Or.inl ⟨h2, h4⟩, fun _ ↦ ?_⟩
        have h1 : (x - 2) * (x - 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have h2' : 0 ≤ (x - 5) * (x - 6) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have h3 : 0 ≤ (x - 7) * (x - 8) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have hmul : -((x - 2) * (x - 4)) * ((x - 5) * (x - 6)) ≥ 0 :=
          mul_nonneg (by linarith) h2'
        exact mul_nonneg hmul h3
      · rcases lt_or_ge x 5 with h5 | h5
        · constructor
          · intro h
            have h1 : 0 < (x - 2) * (x - 4) := mul_pos (by linarith) (by linarith)
            have h2' : 0 < (x - 5) * (x - 6) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
            have h3 : 0 < (x - 7) * (x - 8) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
            linarith [mul_pos (mul_pos h1 h2') h3]
          · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith
        · rcases le_or_gt x 6 with h6 | h6
          · refine ⟨fun _ ↦ Or.inr (Or.inl ⟨h5, h6⟩), fun _ ↦ ?_⟩
            have h1 : 0 ≤ (x - 2) * (x - 4) := mul_nonneg (by linarith) (by linarith)
            have h2' : (x - 5) * (x - 6) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
            have h3 : 0 ≤ (x - 7) * (x - 8) :=
              mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
            have hmul : 0 ≤ -((x - 2) * (x - 4)) * ((x - 5) * (x - 6)) :=
              mul_nonneg_of_nonpos_of_nonpos (by linarith) h2'
            exact mul_nonneg hmul h3
          · rcases lt_or_ge x 7 with h7 | h7
            · constructor
              · intro h
                have h1 : 0 < (x - 2) * (x - 4) := mul_pos (by linarith) (by linarith)
                have h2' : 0 < (x - 5) * (x - 6) := mul_pos (by linarith) (by linarith)
                have h3 : 0 < (x - 7) * (x - 8) :=
                  mul_pos_of_neg_of_neg (by linarith) (by linarith)
                linarith [mul_pos (mul_pos h1 h2') h3]
              · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith
            · rcases le_or_gt x 8 with h8 | h8
              · refine ⟨fun _ ↦ Or.inr (Or.inr ⟨h7, h8⟩), fun _ ↦ ?_⟩
                have h1 : 0 ≤ (x - 2) * (x - 4) := mul_nonneg (by linarith) (by linarith)
                have h2' : 0 ≤ (x - 5) * (x - 6) := mul_nonneg (by linarith) (by linarith)
                have h3 : (x - 7) * (x - 8) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
                have hmul : -((x - 2) * (x - 4)) * ((x - 5) * (x - 6)) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith) h2'
                exact mul_nonneg_of_nonpos_of_nonpos hmul h3
              · constructor
                · intro h
                  have h1 : 0 < (x - 2) * (x - 4) := mul_pos (by linarith) (by linarith)
                  have h2' : 0 < (x - 5) * (x - 6) := mul_pos (by linarith) (by linarith)
                  have h3 : 0 < (x - 7) * (x - 8) := mul_pos (by linarith) (by linarith)
                  linarith [mul_pos (mul_pos h1 h2') h3]
                · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> linarith
  have hrm4 : f.rootMultiplicity 4 = 1 := by
    let q : ℝ[X] := -(X - 2) * (X - 5) * (X - 6) * (X - 7) * (X - 8)
    have hfac : f = (X - C 4) * q := by simp only [f, q, C_ofNat]; ring
    have hq4 : q.eval 4 ≠ 0 := by norm_num [q]
    have hq_ne : q ≠ 0 := fun h0 ↦ hq4 (by simp [h0])
    rw [hfac, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero 4) hq_ne),
      rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl),
      rootMultiplicity_eq_zero hq4, add_zero]
  have hrm7 : f.rootMultiplicity 7 = 1 := by
    let q : ℝ[X] := -(X - 2) * (X - 4) * (X - 5) * (X - 6) * (X - 8)
    have hfac : f = (X - C 7) * q := by simp only [f, q, C_ofNat]; ring
    have hq7 : q.eval 7 ≠ 0 := by norm_num [q]
    have hq_ne : q ≠ 0 := fun h0 ↦ hq7 (by simp [h0])
    rw [hfac, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero 7) hq_ne),
      rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl),
      rootMultiplicity_eq_zero hq7, add_zero]
  have hp_sq : p = ((X - 4) * (X - 7) * (X - C (1 / 2 : ℝ))) ^ 2 := by
    dsimp [p]; norm_num; ring
  have hp_nn : ∀ x : ℝ, 0 ≤ p.eval x := fun x ↦ by
    rw [hp_sq, eval_pow]; exact sq_nonneg _
  have hp_univ : uniBasicClosedSet ({p} : Set ℝ[X]) = Set.univ := by
    ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ mem_uniBasicClosedSet_iff.mpr fun g hg ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp hg with rfl
    exact hp_nn x
  refine ⟨hord, hS, hrm4, hrm7, hp_nn, hp_univ, fun α hα ↦ ?_⟩
  have hpos : ∀ x ∈ Set.Icc (5 : ℝ) 6, 0 < (f + C α * p).eval x := by
    intro x hx
    have hfx : 0 ≤ f.eval x := by
      have hxS : x ∈ uniBasicClosedSet ({f} : Set ℝ[X]) := by
        rw [hS, mem_unionIcc_iff]
        exact ⟨1, by simpa [c] using hx.1, by simpa [d] using hx.2⟩
      exact hxS f (Set.mem_singleton f)
    have hpx : 0 < p.eval x := by
      rw [hp_sq, eval_pow]
      refine sq_pos_of_ne_zero ?_
      simp only [eval_mul, eval_sub, eval_X, eval_ofNat, eval_C]
      have h1 : x - 4 ≠ 0 := by linarith [hx.1]
      have h2 : x - 7 ≠ 0 := by linarith [hx.2]
      have h3 : x - 1 / 2 ≠ 0 := by linarith [hx.1]
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    simp only [eval_add, eval_mul, eval_C]
    linarith [mul_pos hα hpx]
  have hsub : Set.Icc (5 : ℝ) 6 ⊆ uniBasicClosedSet ({f + C α * p} : Set ℝ[X]) := by
    intro x hx g hg
    rcases Set.mem_singleton_iff.mp hg with rfl
    exact (hpos x hx).le
  have hnd : ¬ Disjoint (uniBasicClosedSet ({f + C α * p} : Set ℝ[X])) (Set.Icc (5 : ℝ) 6) :=
    Set.not_disjoint_iff.mpr ⟨5, hsub ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  exact ⟨hpos, hsub, hnd⟩

end RemoveBetweenMidpointTypo

/-! ### 5. Algorithms 1 & 2 (`sec:addit-constr-from-4`, `sec:addit-constr-from-5`) -/

section Alg1And2Errata

/-- **Algorithm 1 negative maximum**: for `f = X - 10` and `bound = 0`,
`M = f'.rootCauchyBound = 1` and `I = [-1, 1]`, giving `ε₁ = max_I f = -9 < 0` and
`σ = 1 / ε₁ = -1 / 9 < 0`, violating `σ > 0` and `IsSumSq (C σ)`. -/
theorem erratum_alg1_negative_max :
    let f : ℝ[X] := X - 10
    let bound : ℝ := 0
    let M : ℝ := f.derivative.rootCauchyBound
    let I : Set ℝ := Set.Icc (-M) (max bound M)
    Odd f.natDegree ∧ 0 < f.leadingCoeff ∧
      M = 1 ∧ I = Set.Icc (-1 : ℝ) 1 ∧
      IsMaxOn (fun x : ℝ ↦ f.eval x) I 1 ∧ f.eval 1 = -9 ∧
      f.eval 1 < 0 ∧ (1 / f.eval 1) < 0 ∧ ¬ IsSumSq (C (1 / f.eval 1) : ℝ[X]) := by
  dsimp only
  let f : ℝ[X] := X - 10
  have hfx : f = X - C (10 : ℝ) := by simp [f, C_ofNat]
  have hderiv : f.derivative = 1 := by simp [f]
  have hM : f.derivative.rootCauchyBound = 1 := by
    rw [hderiv, rootCauchyBound_def, natDegree_one, Finset.range_zero, Finset.sum_empty, add_zero]
  have hdeg : f.natDegree = 1 := by rw [hfx, natDegree_X_sub_C]
  have hlc : f.leadingCoeff = 1 := by rw [hfx, (monic_X_sub_C (10 : ℝ)).leadingCoeff]
  have hI : Set.Icc (-f.derivative.rootCauchyBound) (max (0 : ℝ) f.derivative.rootCauchyBound) =
      Set.Icc (-1 : ℝ) 1 := by
    rw [hM]; norm_num
  have hmax : IsMaxOn (fun x : ℝ ↦ f.eval x)
      (Set.Icc (-f.derivative.rootCauchyBound) (max (0 : ℝ) f.derivative.rootCauchyBound)) 1 := by
    rw [hI]
    intro x hx
    change f.eval x ≤ f.eval 1
    simp only [hfx, eval_sub, eval_X, eval_C]
    linarith [hx.2]
  have hev1 : f.eval 1 = -9 := by simp only [hfx, eval_sub, eval_X, eval_C]; norm_num
  have hnss : ¬ IsSumSq (C (1 / f.eval 1) : ℝ[X]) := by
    intro hss
    have hnn := eval_nonneg_of_isSumSq hss 0
    rw [eval_C, hev1] at hnn
    norm_num at hnn
  exact ⟨show Odd f.natDegree by rw [hdeg]; decide, by rw [hlc]; exact one_pos, hM, hI, hmax,
    hev1, by rw [hev1]; norm_num, by rw [hev1]; norm_num, hnss⟩

/-- **Algorithm 1 root at `bound`**: for `f = (X + 1)(X - 2)(X - 4)` and `bound = 5`,
`M = f'.rootCauchyBound = 5`, `I = [-5, 5]`, and `max_I f = f(5) = 18`, so the unique real root
of `18 - f` is `α = 5 = bound` and `h(bound) = -(bound - 5) = 0`, violating strict positivity on
`(-∞, bound]`. -/
theorem erratum_alg1_bound_root :
    let f : ℝ[X] := (X + 1) * (X - 2) * (X - 4)
    let bound : ℝ := 5
    let M : ℝ := f.derivative.rootCauchyBound
    let I : Set ℝ := Set.Icc (-M) (max bound M)
    Odd f.natDegree ∧ 0 < f.leadingCoeff ∧
      M = 5 ∧ I = Set.Icc (-5 : ℝ) 5 ∧
      IsMaxOn (fun x : ℝ ↦ f.eval x) I 5 ∧ f.eval 5 = 18 ∧
      C (18 : ℝ) - f = -(X - C 5) * (X ^ 2 + 2) ∧
      (∀ x : ℝ, (C (18 : ℝ) - f).eval x = 0 ↔ x = 5) ∧
      (-(X - C (5 : ℝ)) : ℝ[X]).eval bound = 0 := by
  dsimp only
  let f : ℝ[X] := (X + 1) * (X - 2) * (X - 4)
  have hf_exp_raw : f = X ^ 3 - 5 * X ^ 2 + 2 * X + 8 := by simp only [f]; ring
  have hf_exp : f = X ^ 3 - C 5 * X ^ 2 + C 2 * X + C 8 := by
    rw [hf_exp_raw]; simp only [C_ofNat]
  have hderiv_raw : f.derivative = 3 * X ^ 2 - 10 * X + 2 := by
    rw [hf_exp_raw]
    simp only [derivative_add, derivative_sub, derivative_pow, derivative_mul, derivative_ofNat,
      derivative_X, zero_mul, add_zero, zero_add, Nat.cast_ofNat, C_ofNat]
    ring
  have hderiv : f.derivative = C 3 * X ^ 2 - C 10 * X + C 2 := by
    rw [hderiv_raw]; simp only [C_ofNat]
  have hd_deg : f.derivative.natDegree = 2 := by rw [hderiv_raw]; compute_degree!
  have hd_lc : f.derivative.leadingCoeff = 3 := by
    rw [leadingCoeff, hd_deg, hderiv]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hM : f.derivative.rootCauchyBound = 5 := by
    rw [rootCauchyBound_def, hd_deg, hd_lc, Finset.sum_range_succ, Finset.sum_range_one, hderiv]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hf_deg : f.natDegree = 3 := by rw [hf_exp_raw]; compute_degree!
  have hf_lc : f.leadingCoeff = 1 := by
    rw [leadingCoeff, hf_deg, hf_exp]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hI : Set.Icc (-f.derivative.rootCauchyBound) (max (5 : ℝ) f.derivative.rootCauchyBound) =
      Set.Icc (-5 : ℝ) 5 := by
    rw [hM]; norm_num
  have hfac : C (18 : ℝ) - f = -(X - C 5) * (X ^ 2 + 2) := by
    simp only [f, C_ofNat]; ring
  have hev5 : f.eval 5 = 18 := by norm_num [f]
  have hmax : IsMaxOn (fun x : ℝ ↦ f.eval x)
      (Set.Icc (-f.derivative.rootCauchyBound) (max (5 : ℝ) f.derivative.rootCauchyBound)) 5 := by
    rw [hI]
    intro x hx
    change f.eval x ≤ f.eval 5
    have hdiff : 18 - f.eval x = (5 - x) * (x ^ 2 + 2) := by
      have h := congrArg (eval x) hfac
      simpa using h
    have hnn : 0 ≤ 18 - f.eval x := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hx.2) (by positivity)
    linarith [hev5, hnn]
  have hroots : ∀ x : ℝ, (C (18 : ℝ) - f).eval x = 0 ↔ x = 5 := by
    intro x
    rw [hfac, eval_mul, eval_neg, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_X,
      eval_ofNat, mul_eq_zero, neg_eq_zero, sub_eq_zero]
    constructor
    · rintro (rfl | hx2)
      · rfl
      · exfalso; nlinarith [sq_nonneg x]
    · rintro rfl; exact Or.inl rfl
  exact ⟨show Odd f.natDegree by rw [hf_deg]; decide, by rw [hf_lc]; exact one_pos, hM, hI,
    hmax, hev5, hfac, hroots, by simp⟩

/-- **Algorithm 2 constant-polynomial zero `h`**: for `f = C 1`, returning `h = 0` yields
`uniBasicClosedSet {f * h} = Set.univ`, which is unbounded, and `h` fails strict positivity on any
nonempty set `S(G)`. -/
theorem erratum_alg2_const_zero_h :
    let f : ℝ[X] := C 1
    let h : ℝ[X] := 0
    Even f.natDegree ∧ 0 < f.leadingCoeff ∧ (∀ x : ℝ, 0 < f.eval x) ∧
      uniBasicClosedSet ({f * h} : Set ℝ[X]) = Set.univ ∧
      (¬ ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet ({f * h} : Set ℝ[X]), |x| ≤ B) ∧
      (∀ G : Set ℝ[X], (uniBasicClosedSet G).Nonempty →
        ¬ ∀ x ∈ uniBasicClosedSet G, 0 < h.eval x) := by
  dsimp only
  have hS : uniBasicClosedSet ({(C (1 : ℝ) : ℝ[X]) * 0} : Set ℝ[X]) = Set.univ := by
    ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ mem_uniBasicClosedSet_iff.mpr fun g hg ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp hg with rfl
    simp
  refine ⟨by simp, by simp, fun _ ↦ by simp, hS, ?_, fun G ⟨x, hx⟩ hh ↦ ?_⟩
  · rintro ⟨B, hB⟩
    have hle := hB (|B| + 1) (by rw [hS]; trivial)
    linarith [(abs_le.mp hle).2, le_abs_self B]
  · have hpos := hh x hx
    simp at hpos

/-- **Algorithm 2 extra real root at `ε₁ = max f`**: for `f = X ^ 4 - 4 * X ^ 2 + 4` on
`[-2, 2]`, `ε₁ := max_{[-2, 2]} f = 4` makes `4 - f = -X ^ 2 * (X + 2) * (X - 2)` vanish at
three distinct real roots `{-2, 0, 2}`, so the squarefree product
`h = -∏ r ∈ {-2, 0, 2}, (X - C r)` has odd degree `3`, leaves quotient `(4 - f) / h = X`
(not a sum of squares), and leaves `S(f * h)` unbounded. -/
theorem erratum_alg2_even_extra_root :
    let f : ℝ[X] := X ^ 4 - 4 * X ^ 2 + 4
    let h : ℝ[X] := -(∏ r ∈ ({-2, 0, 2} : Finset ℝ), (X - C r))
    Even f.natDegree ∧ 0 < f.leadingCoeff ∧
      IsMaxOn (fun x : ℝ ↦ f.eval x) (Set.Icc (-2 : ℝ) 2) 0 ∧ f.eval 0 = 4 ∧
      (∀ x : ℝ, (C (4 : ℝ) - f).eval x = 0 ↔ x ∈ ({-2, 0, 2} : Set ℝ)) ∧
      h = -(X + 2) * X * (X - 2) ∧ Odd h.natDegree ∧
      C (4 : ℝ) - f = h * X ∧
      (∀ q : ℝ[X], C (4 : ℝ) - f = h * q → q = X ∧ ¬ IsSumSq (C (1 / 4 : ℝ) * q)) ∧
      ¬ ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet ({f * h} : Set ℝ[X]), |x| ≤ B := by
  dsimp only
  let f : ℝ[X] := X ^ 4 - 4 * X ^ 2 + 4
  let h : ℝ[X] := -(∏ r ∈ ({-2, 0, 2} : Finset ℝ), (X - C r))
  have hf_deg : f.natDegree = 4 := by simp only [f]; compute_degree!
  have hf_c : f = X ^ 4 - C 4 * X ^ 2 + C 4 := by simp only [f, C_ofNat]
  have hf_lc : f.leadingCoeff = 1 := by
    rw [leadingCoeff, hf_deg, hf_c]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C]
    norm_num
  have hev0 : f.eval 0 = 4 := by norm_num [f]
  have hfac_eval : ∀ x : ℝ, (C (4 : ℝ) - f).eval x = -x ^ 2 * (x + 2) * (x - 2) := fun x ↦ by
    simp only [f, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_C]; ring
  have hmax : IsMaxOn (fun x : ℝ ↦ f.eval x) (Set.Icc (-2 : ℝ) 2) 0 := by
    intro x hx
    change f.eval x ≤ f.eval 0
    have hdiff : 4 - f.eval x = x ^ 2 * (4 - x ^ 2) := by
      have h1 := hfac_eval x
      simp only [eval_sub, eval_C] at h1
      linarith [show -x ^ 2 * (x + 2) * (x - 2) = x ^ 2 * (4 - x ^ 2) by ring]
    have hxsq : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hnn : 0 ≤ 4 - f.eval x := by
      rw [hdiff]; exact mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxsq)
    linarith [hev0, hnn]
  have hroots : ∀ x : ℝ, (C (4 : ℝ) - f).eval x = 0 ↔ x ∈ ({-2, 0, 2} : Set ℝ) := fun x ↦ by
    rw [hfac_eval]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      rcases mul_eq_zero.mp hz with hxy | hx2
      · rcases mul_eq_zero.mp hxy with hx0 | hx_add
        · right; left; exact sq_eq_zero_iff.mp (neg_eq_zero.mp hx0)
        · left; linarith
      · right; right; linarith
    · rintro (rfl | rfl | rfl) <;> norm_num
  have hh_eq : h = -(X + 2) * X * (X - 2) := by
    dsimp [h]
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]
    simp only [C_neg, C_0, C_ofNat]
    ring
  have hh_deg : h.natDegree = 3 := by rw [hh_eq]; compute_degree!
  have hh_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh_deg
  have hmul_X : C (4 : ℝ) - f = h * X := by rw [hh_eq]; simp only [f, C_ofNat]; ring
  have hquot : ∀ q : ℝ[X], C (4 : ℝ) - f = h * q → q = X ∧ ¬ IsSumSq (C (1 / 4 : ℝ) * q) := by
    intro q hq
    have hqx : q = X := (mul_left_cancel₀ hh_ne (hq.symm.trans hmul_X))
    refine ⟨hqx, fun hss ↦ ?_⟩
    have hnn := eval_nonneg_of_isSumSq hss (-1)
    rw [hqx, eval_mul, eval_C, eval_X] at hnn
    norm_num at hnn
  have hunbd : ¬ ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet ({f * h} : Set ℝ[X]), |x| ≤ B := by
    rintro ⟨B, hB⟩
    let x := -(|B| + 3)
    have hfx : 0 ≤ f.eval x := by
      have : f.eval x = (x ^ 2 - 2) ^ 2 := by
        simp only [f, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]; ring
      rw [this]; exact sq_nonneg _
    have hhx : 0 ≤ h.eval x := by
      rw [hh_eq, eval_mul, eval_mul, eval_neg, eval_add, eval_sub, eval_X, eval_ofNat]
      have hx1 : 0 < -(x + 2) := by dsimp [x]; linarith [abs_nonneg B]
      have hx2 : 0 < -x := by dsimp [x]; linarith [abs_nonneg B]
      have hx3 : 0 < -(x - 2) := by dsimp [x]; linarith [abs_nonneg B]
      have hpos : 0 < -(x + 2) * (-x) * -(x - 2) := mul_pos (mul_pos hx1 hx2) hx3
      linarith [show -(x + 2) * x * (x - 2) = -(x + 2) * (-x) * -(x - 2) by ring]
    have hx_mem : x ∈ uniBasicClosedSet ({f * h} : Set ℝ[X]) := by
      intro g hg
      rcases Set.mem_singleton_iff.mp hg with rfl
      rw [eval_mul]
      exact mul_nonneg hfx hhx
    have hle := hB x hx_mem
    have h1 := (abs_le.mp hle).1
    dsimp [x] at h1
    linarith [le_abs_self B, abs_nonneg B]
  exact ⟨show Even f.natDegree by rw [hf_deg]; decide, by rw [hf_lc]; exact one_pos, hmax, hev0,
    hroots, hh_eq, show Odd h.natDegree by rw [hh_deg]; decide, hmul_X, hquot, hunbd⟩

end Alg1And2Errata

/-! ### 6. Algorithms 5, 6, 7, and 8 Edge Cases (`main.tex:1557, 1567, 2318, 2365, 2419, 2428`) -/

section AppendixAndAlg5Errata

/-- **Algorithm 5 empty `i = 1..j` loop**: for `f = C 100 * (X + 4) * (X + 3) * (X + 1)`, the
basic closed set is `[-4, -3] ∪ [-1, ∞)` (`j = 0`), `ε = (-1 - (-3)) / 2 = 1`, `h = X + 2`,
`q = (X + 1)^2`, and the `for i = 1 to 0` loop is empty, keeping `α = 2`, which fails to make
`f + 2 * q * h < 0` on `(-∞, -1)` since it evaluates to `175 / 4 > 0` at `-7 / 2`. -/
theorem erratum_alg5_loop_skips_zero :
    let f : ℝ[X] := C 100 * (X + 4) * (X + 3) * (X + 1)
    let h : ℝ[X] := X + 2
    let q : ℝ[X] := (X + 1) ^ 2
    uniBasicClosedSet ({f} : Set ℝ[X]) = Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici (-1) ∧
      (Finset.Icc 1 0 = ∅) ∧
      0 < (f + C 2 * q * h).eval (-7 / 2 : ℝ) ∧
      (uniBasicClosedSet ({f + C 2 * q * h} : Set ℝ[X]) ∩ Set.Iio (-1 : ℝ)).Nonempty := by
  dsimp only
  let f : ℝ[X] := C 100 * (X + 4) * (X + 3) * (X + 1)
  let h : ℝ[X] := X + 2
  let q : ℝ[X] := (X + 1) ^ 2
  have hS : uniBasicClosedSet ({f} : Set ℝ[X]) = Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici (-1) := by
    ext x
    simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, eval_mul, eval_C,
      eval_add, eval_X, eval_ofNat, eval_one, Set.mem_union, Set.mem_Icc, Set.mem_Ici, f]
    rcases lt_or_ge x (-4) with h4 | h4
    · constructor
      · intro hf; exfalso
        have : 100 * (x + 4) * (x + 3) * (x + 1) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num)
            (by linarith)) (by linarith)) (by linarith)
        linarith
      · rintro (⟨_, _⟩ | _) <;> linarith
    · rcases le_or_gt x (-3) with h3 | h3
      · refine ⟨fun _ ↦ Or.inl ⟨h4, h3⟩, fun _ ↦ ?_⟩
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
      · rcases lt_or_ge x (-1) with h1 | h1
        · constructor
          · intro hf; exfalso
            have : 100 * (x + 4) * (x + 3) * (x + 1) < 0 :=
              mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
                (by linarith)
            linarith
          · rintro (⟨_, _⟩ | _) <;> linarith
        · refine ⟨fun _ ↦ Or.inr h1, fun _ ↦ ?_⟩
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
            (by linarith)
  have hev : (f + C 2 * q * h).eval (-7 / 2 : ℝ) = 175 / 4 := by norm_num [f, q, h]
  have hpos : 0 < (f + C 2 * q * h).eval (-7 / 2 : ℝ) := by rw [hev]; norm_num
  have hne : (uniBasicClosedSet ({f + C 2 * q * h} : Set ℝ[X]) ∩ Set.Iio (-1 : ℝ)).Nonempty :=
    ⟨-7 / 2, fun g hg ↦ by rcases Set.mem_singleton_iff.mp hg with rfl; exact hpos.le, by norm_num⟩
  exact ⟨hS, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), hpos, hne⟩

/-- **Algorithm 6 `ε_top = 0` edge case**: on `S = {0}` with `g = X`, `max_{x ∈ S} g(x) = 0`,
so `ε_top = ⌈0⌉ = 0` and `ε_curr = ε_top / 2 = 0`. -/
theorem erratum_alg6_zero_top :
    let S : Set ℝ := uniBasicClosedSet ({X, -X} : Set ℝ[X])
    let g : ℝ[X] := X
    S = {0} ∧ S.Nonempty ∧ (∃ B : ℝ, ∀ x ∈ S, |x| ≤ B) ∧ g ∈ posSet S ∧
      IsMaxOn (fun x : ℝ ↦ g.eval x) S 0 ∧ g.eval 0 = 0 ∧
      Nat.ceil (g.eval 0) = 0 ∧ Int.ceil (g.eval 0) = 0 ∧
      ((Nat.ceil (g.eval 0) : ℝ) / 2 = 0) := by
  dsimp only
  have hS : uniBasicClosedSet ({X, -X} : Set ℝ[X]) = {0} := by
    ext x
    simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, eval_X, eval_neg]
    exact ⟨fun h ↦ le_antisymm (by linarith) h.1, fun hx ↦ by subst hx; simp⟩
  refine ⟨hS, ⟨0, by rw [hS]; simp⟩,
    ⟨0, fun x hx ↦ by rw [hS] at hx; rcases Set.mem_singleton_iff.mp hx with rfl; simp⟩,
    mem_posSet_iff.mpr fun x hx ↦ by
      rw [hS] at hx; rcases Set.mem_singleton_iff.mp hx with rfl; simp,
    fun x hx ↦ ?_, by simp, by simp, by simp, by simp⟩
  change (X : ℝ[X]).eval x ≤ (X : ℝ[X]).eval 0
  rw [hS] at hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  simp

/-- **Algorithm 8 `N = 0` edge case**: for `G = {X, 1 - X}` (`S = [0, 1]`), `f = 2 * X + 1`,
`g = 1 + X`, `s = X`, and `t = 1 - 2 * X`, we have `1 = s * f + t * g` and
`L₁ = S ∩ S(-s) = {0} ≠ ∅`, yet `max_{L₁} (-s / g) = 0`, so `N = (1 + 1/100) * ⌈0⌉ = 0` and
`(s + C N * g).eval 0 = 0` (not `> 0` on `L₁`). -/
theorem erratum_alg8_N_zero :
    let G : Finset ℝ[X] := {X, 1 - X}
    let S : Set ℝ := uniBasicClosedSet (G : Set ℝ[X])
    let f : ℝ[X] := 2 * X + 1
    let g : ℝ[X] := 1 + X
    let s : ℝ[X] := X
    let t : ℝ[X] := 1 - 2 * X
    let L₁ : Set ℝ := S ∩ uniBasicClosedSet ({-s} : Set ℝ[X])
    S = Set.Icc (0 : ℝ) 1 ∧ f ∈ posSet S ∧ g ∈ posSet S ∧ 1 = s * f + t * g ∧
      L₁ = {0} ∧ L₁.Nonempty ∧
      IsMaxOn (fun x : ℝ ↦ (-s).eval x / g.eval x) L₁ 0 ∧
      (-s).eval 0 / g.eval 0 = 0 ∧
      let N : ℝ := (1 + 1 / 100 : ℝ) * (Nat.ceil ((-s).eval 0 / g.eval 0) : ℝ)
      N = 0 ∧ (s + C N * g).eval 0 = 0 := by
  dsimp only
  have hS : uniBasicClosedSet (({X, 1 - X} : Finset ℝ[X]) : Set ℝ[X]) = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_uniBasicClosedSet_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, eval_X, eval_sub,
      eval_one, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  have hf_pos : (2 * X + 1 : ℝ[X]) ∈
      posSet (uniBasicClosedSet (({X, 1 - X} : Finset ℝ[X]) : Set ℝ[X])) :=
    mem_posSet_iff.mpr fun x hx ↦ by
      rw [hS, Set.mem_Icc] at hx
      simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one]; linarith
  have hg_pos : (1 + X : ℝ[X]) ∈
      posSet (uniBasicClosedSet (({X, 1 - X} : Finset ℝ[X]) : Set ℝ[X])) :=
    mem_posSet_iff.mpr fun x hx ↦ by
      rw [hS, Set.mem_Icc] at hx
      simp only [eval_add, eval_one, eval_X]; linarith
  have hbez : (1 : ℝ[X]) = X * (2 * X + 1) + (1 - 2 * X) * (1 + X) := by ring
  have hL₁ : uniBasicClosedSet (({X, 1 - X} : Finset ℝ[X]) : Set ℝ[X]) ∩
      uniBasicClosedSet ({-X} : Set ℝ[X]) = {0} := by
    ext x
    simp only [Set.mem_inter_iff, hS, Set.mem_Icc, mem_uniBasicClosedSet_iff,
      Set.mem_singleton_iff, forall_eq, eval_neg, eval_X]
    exact ⟨fun ⟨⟨h0, _⟩, hneg⟩ ↦ le_antisymm (by linarith) h0, fun hx ↦ by subst hx; norm_num⟩
  refine ⟨hS, hf_pos, hg_pos, hbez, hL₁, ⟨0, by rw [hL₁]; simp⟩, ?_, by simp, ?_⟩
  · intro x hx
    change (-X : ℝ[X]).eval x / (1 + X).eval x ≤ (-X : ℝ[X]).eval 0 / (1 + X).eval 0
    rw [hL₁] at hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    simp
  · simp

/-- **Algorithm 8 `δ` edge cases**: (1) for `f = 1, g = 1` on `S = [0, 1]`,
`δ = 1 / ⌈1⌉ = 1` violates `δ * f * g < 1` at `0 ∈ S`; (2) for `f = X, g = 1 - X` on
`S = {0}`, `⌈max_S (f * g)⌉ = 0`, giving zero denominator. -/
theorem erratum_alg8_delta_bugs :
    (let S₁ : Set ℝ := uniBasicClosedSet ({X, 1 - X} : Set ℝ[X])
    let f₁ : ℝ[X] := 1
    let g₁ : ℝ[X] := 1
    S₁ = Set.Icc (0 : ℝ) 1 ∧ f₁ ∈ posSet S₁ ∧ g₁ ∈ posSet S₁ ∧ IsCoprime f₁ g₁ ∧
      IsMaxOn (fun x : ℝ ↦ (f₁ * g₁).eval x) S₁ 0 ∧ (f₁ * g₁).eval 0 = 1 ∧
      let δ₁ : ℝ := 1 / (Nat.ceil ((f₁ * g₁).eval 0) : ℝ)
      δ₁ = 1 ∧ (0 : ℝ) ∈ S₁ ∧ ¬ (δ₁ * f₁.eval 0 * g₁.eval 0 < 1)) ∧
    (let S₂ : Set ℝ := uniBasicClosedSet ({X, -X} : Set ℝ[X])
    let f₂ : ℝ[X] := X
    let g₂ : ℝ[X] := 1 - X
    S₂ = {0} ∧ f₂ ∈ posSet S₂ ∧ g₂ ∈ posSet S₂ ∧ IsCoprime f₂ g₂ ∧
      IsMaxOn (fun x : ℝ ↦ (f₂ * g₂).eval x) S₂ 0 ∧ (f₂ * g₂).eval 0 = 0 ∧
      Nat.ceil ((f₂ * g₂).eval 0) = 0 ∧ Int.ceil ((f₂ * g₂).eval 0) = 0) := by
  constructor
  · dsimp only
    have hS₁ : uniBasicClosedSet ({X, 1 - X} : Set ℝ[X]) = Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, eval_X, eval_sub, eval_one, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    refine ⟨hS₁, mem_posSet_iff.mpr fun _ _ ↦ by simp, mem_posSet_iff.mpr fun _ _ ↦ by simp,
      isCoprime_one_left,
      (fun x _ ↦ by change ((1 : ℝ[X]) * 1).eval x ≤ ((1 : ℝ[X]) * 1).eval 0; simp),
      by simp, ?_, by rw [hS₁]; norm_num, ?_⟩
    · norm_num
    · norm_num
  · dsimp only
    have hS₂ : uniBasicClosedSet ({X, -X} : Set ℝ[X]) = {0} := by
      ext x
      simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, eval_X, eval_neg]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (by linarith) h1, fun hx ↦ by subst hx; simp⟩
    refine ⟨hS₂,
      mem_posSet_iff.mpr fun x hx ↦ by
        rw [hS₂] at hx; rcases Set.mem_singleton_iff.mp hx with rfl; simp,
      mem_posSet_iff.mpr fun x hx ↦ by
        rw [hS₂] at hx; rcases Set.mem_singleton_iff.mp hx with rfl; simp,
      ⟨1, 1, by ring⟩, fun x hx ↦ ?_, by simp, by simp, by simp⟩
    change (X * (1 - X) : ℝ[X]).eval x ≤ (X * (1 - X) : ℝ[X]).eval 0
    rw [hS₂] at hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    simp

/-- **Algorithm 7 `log`-ratio ceiling stall**: when `(s₁ * f).eval x* = 2`,
`1 - ε * δ * f.eval x* = 1 / 2`, and `test = 1` (realized by `S = {0}`, `f = 1`, `g = C (1 / 2)`,
`s₁ = 2`, `t₁ = -2`, `δ = 1`, `ε = 1 / 2`, `x* = 0`), at `k = 1` we have
`value = 2 * (1 / 2) ^ 1 = 1` (so `¬ value < test`), and the update
`Nat.ceil (Real.log (test / 2) / Real.log (1 / 2))` equals `1 = k`, stalling indefinitely. -/
theorem erratum_alg7_log_stall :
    let S : Set ℝ := uniBasicClosedSet ({X, -X} : Set ℝ[X])
    let f : ℝ[X] := 1
    let g : ℝ[X] := C (1 / 2)
    let s₁ : ℝ[X] := 2
    let t₁ : ℝ[X] := -2
    let δ : ℝ := 1
    let ε : ℝ := 1 / 2
    S = {0} ∧ (1 : ℝ[X]) = s₁ * f + t₁ * g ∧
      f ∈ posSet S ∧ g ∈ posSet S ∧ s₁ ∈ posPlusSet S ∧ 0 < δ ∧
      (∀ x ∈ S, δ * f.eval x * g.eval x < 1) ∧
      0 < ε ∧ (∀ x ∈ S, g.eval x ≤ ε → 0 < f.eval x ∧ ε * δ * f.eval x < 1 ∧
        0 < ε * t₁.eval x + s₁.eval x * f.eval x) ∧
      (s₁ * f).eval 0 = 2 ∧ 1 - ε * δ * f.eval 0 = 1 / 2 ∧
      (C ε * t₁ + s₁ * f).eval 0 = 1 ∧
      ¬ ((s₁ * f * (1 - C (ε * δ) * f) ^ 1).eval 0 < (C ε * t₁ + s₁ * f).eval 0) ∧
      Nat.ceil (Real.log ((C ε * t₁ + s₁ * f).eval 0 / (s₁ * f).eval 0) /
        Real.log (1 - ε * δ * f.eval 0)) = 1 := by
  dsimp only
  have hS : uniBasicClosedSet ({X, -X} : Set ℝ[X]) = {0} := by
    ext x
    simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, eval_X, eval_neg]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (by linarith) h1, fun hx ↦ by subst hx; simp⟩
  have hbez : (1 : ℝ[X]) = 2 * 1 + (-2) * C (1 / 2 : ℝ) := by
    rw [show (2 : ℝ[X]) = C 2 by simp [C_ofNat],
      show (-C (2 : ℝ) : ℝ[X]) = C (-2) by simp,
      show (1 : ℝ[X]) = C 1 by simp, ← C_mul, ← C_mul, ← C_add]
    norm_num
  have hlog : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  refine ⟨hS, hbez, mem_posSet_iff.mpr fun _ _ ↦ by norm_num,
    mem_posSet_iff.mpr fun _ _ ↦ by norm_num, mem_posPlusSet_iff.mpr fun _ _ ↦ by norm_num,
    one_pos, fun _ _ ↦ by norm_num, by norm_num, fun _ _ _ ↦ by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have heq : (C (1 / 2 : ℝ) * (-2) + 2 * 1).eval 0 / (2 * (1 : ℝ[X])).eval 0 = 1 / 2 := by
    norm_num
  have heq2 : 1 - (1 / 2 : ℝ) * 1 * (1 : ℝ[X]).eval 0 = 1 / 2 := by norm_num
  rw [heq, heq2, div_self hlog]
  simp

end AppendixAndAlg5Errata

/-! ### 7. Worked-Example Typos (`main.tex:1135, 1340-1351, 1577`) -/

section WorkedExampleErrata

/-- **Compactification example typo**: for `G = {g₁, g₂, g₃}` with `uniBasicClosedSet G = ∅`,
the displayed certificate `ρ₀ + ρ₂ * g₂` equals `-(X - 5)`, not `-(X - 2)`. -/
theorem erratum_example_compact_3 :
    let g₁ : ℝ[X] := X - 1
    let g₂ : ℝ[X] := -(X + 2) * (X + 1) * (X - 2) * (X - 3)
    let g₃ : ℝ[X] := (X + 1) * (X - 4)
    let ρ₀ : ℝ[X] :=
      C (1616315 / 140311) *
        (C (-13168023 / 64652600) * X ^ 2 + C (469529 / 3232630) * X + 1) ^ 2 +
      C (146587437152 / 226786773965) *
        (C (-3674166724833 / 11726994972160) * X ^ 2 + X) ^ 2 +
      C (1304025475172613633 / 658170556615496704000) * X ^ 4
    let ρ₂ : ℝ[X] := C (76230 / 140311)
    uniBasicClosedSet ({g₁, g₂, g₃} : Set ℝ[X]) = ∅ ∧
      IsSumSq ρ₀ ∧ IsSumSq ρ₂ ∧
      ρ₀ + ρ₂ * g₂ = -(X - 5) ∧ ρ₀ + ρ₂ * g₂ ≠ -(X - 2) := by
  dsimp only
  let g₁ : ℝ[X] := X - 1
  let g₂ : ℝ[X] := -(X + 2) * (X + 1) * (X - 2) * (X - 3)
  let g₃ : ℝ[X] := (X + 1) * (X - 4)
  let c₁ : ℝ := 1616315 / 140311
  let a₁ : ℝ := -13168023 / 64652600
  let b₁ : ℝ := 469529 / 3232630
  let c₂ : ℝ := 146587437152 / 226786773965
  let a₂ : ℝ := -3674166724833 / 11726994972160
  let c₃ : ℝ := 1304025475172613633 / 658170556615496704000
  let c₂' : ℝ := 76230 / 140311
  let ρ₀ : ℝ[X] := C c₁ * (C a₁ * X ^ 2 + C b₁ * X + 1) ^ 2 +
    C c₂ * (C a₂ * X ^ 2 + X) ^ 2 + C c₃ * X ^ 4
  let ρ₂ : ℝ[X] := C c₂'
  have hS : uniBasicClosedSet ({g₁, g₂, g₃} : Set ℝ[X]) = ∅ := by
    ext x
    simp only [mem_uniBasicClosedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx2 hx3
    simp only [g₁, eval_sub, eval_X, eval_one, sub_nonneg] at hx1
    simp only [g₃, eval_mul, eval_add, eval_X, eval_one, eval_sub, eval_ofNat] at hx3
    have hx4 : 4 ≤ x := by
      have hpos : 0 < x + 1 := by linarith
      nlinarith
    simp only [g₂, eval_mul, eval_neg, eval_add, eval_sub, eval_X, eval_one, eval_ofNat] at hx2
    have hneg : -((x + 2) * (x + 1)) * (x - 2) * (x - 3) < 0 := by
      have h1 : 0 < (x + 2) * (x + 1) := mul_pos (by linarith) (by linarith)
      have h2 : 0 < x - 2 := by linarith
      have h3 : 0 < x - 3 := by linarith
      nlinarith
    linarith
  have hss_const : ∀ q : ℝ, 0 ≤ q → IsSumSq (C q : ℝ[X]) := fun q hq ↦ by
    obtain ⟨r, hr⟩ := IsSquare.of_nonneg hq
    exact (show C q = C r * C r by rw [← C_mul, ← hr]) ▸ (IsSquare.mul_self (C r)).isSumSq
  have hX4 : (X ^ 4 : ℝ[X]) = (X ^ 2) ^ 2 := by ring
  have hρ₀_ss : IsSumSq ρ₀ :=
    ((hss_const _ (by norm_num [c₁])).mul (IsSquare.sq _).isSumSq).add
      ((hss_const _ (by norm_num [c₂])).mul (IsSquare.sq _).isSumSq) |>.add
      (hX4 ▸ (hss_const _ (by norm_num [c₃])).mul (IsSquare.sq (X ^ 2)).isSumSq)
  have hρ₂_ss : IsSumSq ρ₂ := hss_const _ (by norm_num [c₂'])
  have hg₂_exp : g₂ = -X ^ 4 + 2 * X ^ 3 + 7 * X ^ 2 - 8 * X - 12 := by
    dsimp [g₂]; ring
  have hexp : ρ₀ + ρ₂ * g₂ =
      C (c₁ * a₁ ^ 2 + c₂ * a₂ ^ 2 + c₃ - c₂') * X ^ 4 +
      C (c₁ * (2 * a₁ * b₁) + c₂ * (2 * a₂) + 2 * c₂') * X ^ 3 +
      C (c₁ * (b₁ ^ 2 + 2 * a₁) + c₂ + 7 * c₂') * X ^ 2 +
      C (c₁ * (2 * b₁) - 8 * c₂') * X +
      C (c₁ - 12 * c₂') := by
    rw [hg₂_exp]
    dsimp only [ρ₀, ρ₂]
    simp only [map_add, map_sub, map_mul, map_pow, C_ofNat]
    ring
  have hc4 : c₁ * a₁ ^ 2 + c₂ * a₂ ^ 2 + c₃ - c₂' = 0 := by
    norm_num [c₁, a₁, c₂, a₂, c₃, c₂']
  have hc3 : c₁ * (2 * a₁ * b₁) + c₂ * (2 * a₂) + 2 * c₂' = 0 := by
    norm_num [c₁, a₁, b₁, c₂, a₂, c₂']
  have hc2 : c₁ * (b₁ ^ 2 + 2 * a₁) + c₂ + 7 * c₂' = 0 := by
    norm_num [c₁, a₁, b₁, c₂, c₂']
  have hc1 : c₁ * (2 * b₁) - 8 * c₂' = -1 := by
    norm_num [c₁, b₁, c₂']
  have hc0 : c₁ - 12 * c₂' = 5 := by
    norm_num [c₁, c₂']
  have hid : ρ₀ + ρ₂ * g₂ = -(X - 5) := by
    rw [hexp, hc4, hc3, hc2, hc1, hc0]
    simp only [C_0, zero_mul, zero_add, C_neg, C_1, C_ofNat]
    ring
  have hne : ρ₀ + ρ₂ * g₂ ≠ -(X - 2) := by
    intro heq
    have h0 := congrArg (eval 0) (hid.symm.trans heq)
    norm_num at h0
  exact ⟨hS, hρ₀_ss, hρ₂_ss, hid, hne⟩

/-- **Disjoint interval removal example typo**: for
`g₁ = -(X + 3)^2 * (X + 1) * (X - 1) * (X - 3)^4` and `g₂ = (X + 2) * (X - 2)`,
`lhs := g₁ + (5 / 196) * ((X + 3)^2 * (X - 3)^3)^2 * g₂` factors as
`(1 / 196) * (5 * (X^2 - 3)^2 + 44) * (X + 4) * (X + 3)^2 * (X - 3)^4 * (X - 4)`, which differs
from the displayed signed product, contains `(-∞, -4]` and `[4, ∞)` in its basic closed set
`uniBasicClosedSet {lhs}` (so the set is unbounded), and does not equal `[-4, -3] ∪ [3, 4]`. -/
theorem erratum_example_remove_disj_3 :
    let g₁ : ℝ[X] := -(X + 3) ^ 2 * (X + 1) * (X - 1) * (X - 3) ^ 4
    let g₂ : ℝ[X] := (X + 2) * (X - 2)
    let lhs : ℝ[X] := g₁ + C (5 / 196 : ℝ) * ((X + 3) ^ 2 * (X - 3) ^ 3) ^ 2 * g₂
    let rhs : ℝ[X] := C (89 / 196 : ℝ) *
      ((C (-793 / 3560 : ℝ) * X ^ 2 + 1) ^ 2 + C (193 / 20 : ℝ) * X ^ 2 +
        C (83151 / 142400 : ℝ) * (X ^ 2) ^ 2) *
      (-(X + 4) * (X + 3) ^ 2 * (X - 3) ^ 4 * (X - 4))
    lhs = C (1 / 196 : ℝ) * (5 * (X ^ 2 - 3) ^ 2 + 44) *
        (X + 4) * (X + 3) ^ 2 * (X - 3) ^ 4 * (X - 4) ∧
      lhs ≠ rhs ∧
      Set.Ici (4 : ℝ) ⊆ uniBasicClosedSet ({lhs} : Set ℝ[X]) ∧
      Set.Iic (-4 : ℝ) ⊆ uniBasicClosedSet ({lhs} : Set ℝ[X]) ∧
      (¬ ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet ({lhs} : Set ℝ[X]), |x| ≤ B) ∧
      uniBasicClosedSet ({lhs} : Set ℝ[X]) ≠ Set.Icc (-4 : ℝ) (-3) ∪ Set.Icc 3 4 := by
  dsimp only
  let g₁ : ℝ[X] := -(X + 3) ^ 2 * (X + 1) * (X - 1) * (X - 3) ^ 4
  let g₂ : ℝ[X] := (X + 2) * (X - 2)
  let lhs : ℝ[X] := g₁ + C (5 / 196 : ℝ) * ((X + 3) ^ 2 * (X - 3) ^ 3) ^ 2 * g₂
  let rhs : ℝ[X] := C (89 / 196 : ℝ) *
    ((C (-793 / 3560 : ℝ) * X ^ 2 + 1) ^ 2 + C (193 / 20 : ℝ) * X ^ 2 +
      C (83151 / 142400 : ℝ) * (X ^ 2) ^ 2) *
    (-(X + 4) * (X + 3) ^ 2 * (X - 3) ^ 4 * (X - 4))
  have hlhs_fac : lhs = C (1 / 196 : ℝ) * (5 * (X ^ 2 - 3) ^ 2 + 44) *
      (X + 4) * (X + 3) ^ 2 * (X - 3) ^ 4 * (X - 4) := by
    have h196 : C (1 / 196 : ℝ) * 196 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
    have h5 : C (5 / 196 : ℝ) = C (1 / 196 : ℝ) * 5 := by rw [← C_ofNat, ← C_mul]; norm_num
    dsimp only [lhs]
    rw [show g₁ = C (1 / 196 : ℝ) * 196 * g₁ by rw [h196, one_mul], h5]
    dsimp only [g₁, g₂]
    ring
  have hne_rhs : lhs ≠ rhs := by
    intro heq
    have h0 := congrArg (eval 0) heq
    norm_num [lhs, rhs, g₁, g₂] at h0
  have hIci : Set.Ici (4 : ℝ) ⊆ uniBasicClosedSet ({lhs} : Set ℝ[X]) := by
    intro x hx p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    rw [hlhs_fac]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X, eval_ofNat]
    have h4 : (4 : ℝ) ≤ x := hx
    have hpos1 : 0 ≤ (1 / 196 : ℝ) * (5 * (x ^ 2 - 3) ^ 2 + 44) := by positivity
    have hpos2 : 0 ≤ (x + 4) * (x + 3) ^ 2 * (x - 3) ^ 4 * (x - 4) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity))
        (by linarith)
    nlinarith
  have hIic : Set.Iic (-4 : ℝ) ⊆ uniBasicClosedSet ({lhs} : Set ℝ[X]) := by
    intro x hx p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    rw [hlhs_fac]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X, eval_ofNat]
    have h4 : x ≤ (-4 : ℝ) := hx
    have hpos1 : 0 ≤ (1 / 196 : ℝ) * (5 * (x ^ 2 - 3) ^ 2 + 44) := by positivity
    have hprod : 0 ≤ (x + 4) * (x - 4) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hsq : 0 ≤ (x + 3) ^ 2 * (x - 3) ^ 4 := by positivity
    have heq : (1 / 196 : ℝ) * (5 * (x ^ 2 - 3) ^ 2 + 44) * (x + 4) * (x + 3) ^ 2 *
        (x - 3) ^ 4 * (x - 4) =
        ((1 / 196 : ℝ) * (5 * (x ^ 2 - 3) ^ 2 + 44)) * ((x + 4) * (x - 4)) *
          ((x + 3) ^ 2 * (x - 3) ^ 4) := by ring
    rw [heq]
    exact mul_nonneg (mul_nonneg hpos1 hprod) hsq
  have hunbd : ¬ ∃ B : ℝ, ∀ x ∈ uniBasicClosedSet ({lhs} : Set ℝ[X]), |x| ≤ B := by
    rintro ⟨B, hB⟩
    have hx_mem : max 4 (|B| + 1) ∈ uniBasicClosedSet ({lhs} : Set ℝ[X]) :=
      hIci (le_max_left 4 (|B| + 1))
    have hle := hB (max 4 (|B| + 1)) hx_mem
    have hpos : 0 ≤ max 4 (|B| + 1) := le_trans (by norm_num) (le_max_left 4 (|B| + 1))
    rw [abs_of_nonneg hpos] at hle
    linarith [le_max_right 4 (|B| + 1), le_abs_self B]
  have hne_set : uniBasicClosedSet ({lhs} : Set ℝ[X]) ≠ Set.Icc (-4 : ℝ) (-3) ∪ Set.Icc 3 4 := by
    intro heq
    have h5 : (5 : ℝ) ∈ uniBasicClosedSet ({lhs} : Set ℝ[X]) := hIci (by norm_num)
    rw [heq] at h5
    rcases h5 with ⟨_, hle⟩ | ⟨_, hle⟩ <;> norm_num at hle
  exact ⟨hlhs_fac, hne_rhs, hIci, hIic, hunbd, hne_set⟩

/-- **Left interval removal example set typo**: for `g₁ = (X + 4) * (X + 3) * (X + 1)`, the
basic closed set is `[-4, -3] ∪ [-1, ∞)` rather than `[-4, -3] ∪ [1, ∞)` (witnessed by `-1`). -/
theorem erratum_example_remove_left_set :
    let g₁ : ℝ[X] := (X + 4) * (X + 3) * (X + 1)
    uniBasicClosedSet ({g₁} : Set ℝ[X]) = Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici (-1) ∧
      (-1 : ℝ) ∈ uniBasicClosedSet ({g₁} : Set ℝ[X]) ∧
      (-1 : ℝ) ∉ Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici (1 : ℝ) ∧
      uniBasicClosedSet ({g₁} : Set ℝ[X]) ≠ Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici 1 := by
  dsimp only
  have hS : uniBasicClosedSet ({(X + 4) * (X + 3) * (X + 1)} : Set ℝ[X]) =
      Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici (-1) := by
    ext x
    simp only [mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq, eval_mul, eval_add,
      eval_X, eval_ofNat, eval_one, Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    rcases lt_or_ge x (-4) with h4 | h4
    · constructor
      · intro h
        have hlt : (x + 4) * (x + 3) * (x + 1) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
        linarith
      · rintro (⟨_, _⟩ | _) <;> linarith
    · rcases le_or_gt x (-3) with h3 | h3
      · refine ⟨fun _ ↦ Or.inl ⟨h4, h3⟩, fun _ ↦ ?_⟩
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
      · rcases lt_or_ge x (-1) with h1 | h1
        · constructor
          · intro h
            have hlt : (x + 4) * (x + 3) * (x + 1) < 0 :=
              mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
            linarith
          · rintro (⟨_, _⟩ | _) <;> linarith
        · refine ⟨fun _ ↦ Or.inr h1, fun _ ↦ ?_⟩
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hmem : (-1 : ℝ) ∈ uniBasicClosedSet ({(X + 4) * (X + 3) * (X + 1)} : Set ℝ[X]) := by
    rw [hS]; exact Or.inr le_rfl
  have hnmem : (-1 : ℝ) ∉ Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici (1 : ℝ) := by
    rintro (⟨_, h⟩ | h) <;> norm_num at h
  have hne : uniBasicClosedSet ({(X + 4) * (X + 3) * (X + 1)} : Set ℝ[X]) ≠
      Set.Icc (-4 : ℝ) (-3) ∪ Set.Ici 1 := fun heq ↦ hnmem (heq ▸ hmem)
  exact ⟨hS, hmem, hnmem, hne⟩

end WorkedExampleErrata

end Papers.arxiv_2605_18980
