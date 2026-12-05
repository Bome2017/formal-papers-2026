module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Right edge rates
   of the zeros of $\widetildeΞ_n$ and $\widetildeΛ_n$", arXiv:2604.25970 (v1),
   https://arxiv.org/abs/2604.25970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25970.RealRootedness
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Right Edge Rates of the Zeros of $\widetilde{\Xi}_n$ and $\widetilde{\Lambda}_n$

This module formalizes Section 2 (The right edge rates), Section 3 (Interpretation), and the
normalized logarithmic gap definitions of Section 4 (Numerical illustration) of Luc Ramsès Talla
Waffo, *"Right edge rates of the zeros of $\widetilde{\Xi}_n$ and $\widetilde{\Lambda}_n$"*
(`arXiv:2604.25970v1`).

## Main declarations

* `Papers.arxiv_2604_25970.rightEdgeRateXi`, `Papers.arxiv_2604_25970.rightEdgeRateLambda`:
  the normalized logarithmic gaps
  $R^{(\Xi)}_n = (n - 1)^{-1} \log(1 - x^{(\Xi)}_{n-1, n})$ and
  $R^{(\Lambda)}_n = (n - 1)^{-1} \log(1 - x^{(\Lambda)}_{n-1, n})$ (Section 4).
* `Papers.arxiv_2604_25970.tendsto_rightEdgeRateLambda`,
  `Papers.arxiv_2604_25970.tendsto_rightEdgeRateXi`,
  `Papers.arxiv_2604_25970.right_edge_rate`,
  `Papers.arxiv_2604_25970.right_edge_rate_of_zeros`:
  **Theorem 2.1** (Eqs. (2.1)–(2.2)), proving
  $\lim_{n \to \infty} (n - 1)^{-1} \log(1 - x^{(\Lambda)}_{n-1, n}) = -\log 4$ and
  $\lim_{n \to \infty} (n - 1)^{-1} \log(1 - x^{(\Xi)}_{n-1, n}) = -\log 9$.
* `Papers.arxiv_2604_25970.one_sub_lambdaTildeZero_exp_rate`,
  `Papers.arxiv_2604_25970.one_sub_xiTildeZero_exp_rate`,
  `Papers.arxiv_2604_25970.coeff_one_typeA_isEquivalent`,
  `Papers.arxiv_2604_25970.coeff_one_typeB_isEquivalent`:
  exponential right-edge scale formulas and first-coefficient asymptotics (Section 3).

## Source correspondence

- `article5.tex` (`arXiv:2604.25970v1`):
  - Section 2, Theorem 2.1 (Eqs. (2.1)–(2.2)): `tendsto_rightEdgeRateLambda`,
    `tendsto_rightEdgeRateXi`, `right_edge_rate`, `right_edge_rate_of_zeros`.
  - Section 3 (Interpretation): `one_sub_lambdaTildeZero_exp_rate`,
    `one_sub_xiTildeZero_exp_rate`, `coeff_one_typeA_isEquivalent`,
    `coeff_one_typeB_isEquivalent`.
  - Section 4 (Numerical illustration): `rightEdgeRateXi`, `rightEdgeRateLambda`.

## Formalization notes

In `article5.tex` Section 3 (Interpretation, line 282), the prose writes
$[z] B_{2n-1}(z) \sim 9^n$, omitting the leading constant factor $1/3$ from
$[z] B_{2n-1}(z) = 3^{2n-1} - 2n = \frac{1}{3} \cdot 9^n - 2n$ (Lemma 1.3, Eq. (1.4)). This
constant factor does not affect Theorem 2.1, since
$(n - 1)^{-1} \log(3^{2n-1} - 2n) \to 2 \log 3 = \log 9$. Formalized faithfully as
`coeff_one_typeB_isEquivalent` with $(1 / 3) \cdot 9^n$.
-/

public section

open scoped Polynomial Asymptotics Topology
open Filter

namespace Papers.arxiv_2604_25970

/-! ### Normalized logarithmic gaps (Section 4) -/

section Definitions

/-- Normalized logarithmic gap $R^{(\Xi)}_n := \frac{1}{n - 1} \log(1 - x^{(\Xi)}_{n-1, n})$
(Section 4) for $n \ge 2$ (and $0$ for $n < 2$). -/
noncomputable def rightEdgeRateXi (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    Real.log (1 - xiTildeZero n ⟨n - 2, by omega⟩) / ((n : ℝ) - 1)
  else
    0

/-- Normalized logarithmic gap $R^{(\Lambda)}_n := \frac{1}{n - 1} \log(1 - x^{(\Lambda)}_{n-1, n})$
(Section 4) for $n \ge 2$ (and $0$ for $n < 2$). -/
noncomputable def rightEdgeRateLambda (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    Real.log (1 - lambdaTildeZero n ⟨n - 2, by omega⟩) / ((n : ℝ) - 1)
  else
    0

/-- Definitional formula for `rightEdgeRateXi n` when $n \ge 2$. -/
theorem rightEdgeRateXi_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    rightEdgeRateXi n = Real.log (1 - xiTildeZero n ⟨n - 2, by omega⟩) / ((n : ℝ) - 1) :=
  dite_eq_left hn

/-- Definitional formula for `rightEdgeRateLambda n` when $n \ge 2$. -/
theorem rightEdgeRateLambda_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    rightEdgeRateLambda n = Real.log (1 - lambdaTildeZero n ⟨n - 2, by omega⟩) / ((n : ℝ) - 1) :=
  dite_eq_left hn

end Definitions

/-! ### Elementary asymptotic helpers -/

section AsymptoticHelpers

private lemma tendsto_natCast_div_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) - 1)) atTop (nhds (1 + 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    exact tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  rw [add_zero] at h1
  refine h1.congr' ?_
  refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsub : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hsub]
  ring

private lemma tendsto_const_div_sub_one (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) - 1)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)

private lemma tendsto_two_mul_sub_one_div_sub_one :
    Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) - 1) / ((n : ℝ) - 1)) atTop (nhds 2) := by
  have h := (tendsto_natCast_div_sub_one.const_mul 2).sub (tendsto_const_div_sub_one 1)
  rw [mul_one, sub_zero] at h
  refine h.congr fun n ↦ ?_
  ring

private lemma tendsto_log_two_mul_sub_one_div :
    Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) - 1) / ((n : ℝ) - 1)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1))
      atTop (nhds 0) := by
    refine h1.comp ?_
    refine tendsto_atTop_add_const_right atTop (-1 : ℝ) ?_
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hmul := h2.mul tendsto_two_mul_sub_one_div_sub_one
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have h2n_ne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [h2n_ne]

private lemma four_pow_coeff_bounds {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * (4 : ℝ) ^ n ≤ (4 : ℝ) ^ n - 2 * (n : ℝ) - 1 ∧
      (4 : ℝ) ^ n - 2 * (n : ℝ) - 1 ≤ (4 : ℝ) ^ n := by
  have hlin : 4 * (n : ℝ) + 2 ≤ (4 : ℝ) ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h4_nonneg : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
      rw [Nat.cast_succ, pow_succ]
      nlinarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨by linarith, by linarith⟩

private lemma nine_pow_coeff_bounds {n : ℕ} (hn : 2 ≤ n) :
    (1 / 6 : ℝ) * (9 : ℝ) ^ n ≤ (3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ) ∧
      (3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ) ≤ (9 : ℝ) ^ n := by
  have hlin : 12 * (n : ℝ) ≤ (9 : ℝ) ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h9_nonneg : (0 : ℝ) ≤ (9 : ℝ) ^ k := by positivity
      rw [Nat.cast_succ, pow_succ]
      nlinarith
  have h3pow : (3 : ℝ) ^ (2 * n - 1) = (1 / 3 : ℝ) * (9 : ℝ) ^ n := by
    have hsplit : 2 * n = (2 * n - 1) + 1 := by omega
    have h9 : (9 : ℝ) ^ n = (3 : ℝ) ^ (2 * n) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [hsplit] at h9
    rw [h9, pow_succ']
    ring
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnine_nonneg : (0 : ℝ) ≤ (9 : ℝ) ^ n := by positivity
  exact ⟨by linarith, by linarith⟩

end AsymptoticHelpers

/-! ### Proof of Theorem 2.1 -/

section RightEdgeTheorem

private noncomputable def smallestRootMagA (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    -typeANegRoot n ⟨2 * n - 2, by omega⟩
  else
    0

private noncomputable def smallestRootMagB (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    -typeBNegRoot n ⟨2 * n - 2, by omega⟩
  else
    0

private lemma lambdaTildeZero_last_eq_invMobius {n : ℕ} (hn : 2 ≤ n) :
    lambdaTildeZero n ⟨n - 2, by omega⟩ = invMobiusTransform (smallestRootMagA n) := by
  rw [lambdaTildeZero_of_two_le hn]
  simp only [smallestRootMagA, dite_eq_left hn]
  congr 3
  ext
  simp
  omega

private lemma xiTildeZero_last_eq_invMobius {n : ℕ} (hn : 2 ≤ n) :
    xiTildeZero n ⟨n - 2, by omega⟩ = invMobiusTransform (smallestRootMagB n) := by
  rw [xiTildeZero_of_two_le hn]
  simp only [smallestRootMagB, dite_eq_left hn]
  congr 3
  ext
  simp
  omega

private lemma smallestRootMagA_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    smallestRootMagA n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < smallestRootMagA n := by
    simp only [smallestRootMagA, dite_eq_left hn]
    linarith [typeANegRoot_neg n ⟨2 * n - 2, by omega⟩]
  have hlt1 : smallestRootMagA n < 1 := by
    simp only [smallestRootMagA, dite_eq_left hn]
    have hmul := typeANegRoot_mul_rev hn1 ⟨2 * n - 2, by omega⟩
    have hrev_lt : (⟨0, by omega⟩ : Fin (2 * n - 1)) < ⟨2 * n - 2, by omega⟩ := by
      simp only [Fin.lt_def]; omega
    have hrev_eq : Fin.rev (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1)) = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [hrev_eq] at hmul
    have hmono := strictMono_typeANegRoot n hrev_lt
    nlinarith [typeANegRoot_neg n ⟨0, by omega⟩, typeANegRoot_neg n ⟨2 * n - 2, by omega⟩]
  exact ⟨hpos, hlt1⟩

private lemma smallestRootMagB_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    smallestRootMagB n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < smallestRootMagB n := by
    simp only [smallestRootMagB, dite_eq_left hn]
    linarith [typeBNegRoot_neg n ⟨2 * n - 2, by omega⟩]
  have hlt1 : smallestRootMagB n < 1 := by
    simp only [smallestRootMagB, dite_eq_left hn]
    have hmul := typeBNegRoot_mul_rev hn1 ⟨2 * n - 2, by omega⟩
    have hrev_lt : (⟨0, by omega⟩ : Fin (2 * n - 1)) < ⟨2 * n - 2, by omega⟩ := by
      simp only [Fin.lt_def]; omega
    have hrev_eq : Fin.rev (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1)) = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [hrev_eq] at hmul
    have hmono := strictMono_typeBNegRoot n hrev_lt
    nlinarith [typeBNegRoot_neg n ⟨0, by omega⟩, typeBNegRoot_neg n ⟨2 * n - 2, by omega⟩]
  exact ⟨hpos, hlt1⟩

private lemma roots_eq_neg_map_of_strictMono {P : ℝ[X]} (hne : P ≠ 0) {d : ℕ}
    (hdeg : P.natDegree = d) (hsplits : P.Splits) {r : Fin d → ℝ}
    (hmono : StrictMono r) (heval : ∀ i, P.eval (r i) = 0) :
    P.roots = (Finset.univ.val.map fun j : Fin d ↦ -r (Fin.rev j)).map Neg.neg := by
  have hsub : Finset.univ.val.map r ≤ P.roots := by
    have hnodup : (Finset.univ.val.map r).Nodup := Finset.univ.nodup.map hmono.injective
    refine (Multiset.le_iff_subset hnodup).mpr fun x hx ↦ ?_
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots hne).mpr (heval i)
  have hcard_roots : P.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdeg]
  have hroots_r : P.roots = Finset.univ.val.map r := by
    refine (Multiset.eq_of_le_of_card_le hsub ?_).symm
    rw [hcard_roots, Multiset.card_map, Finset.card_val, Finset.card_fin]
  rw [hroots_r, Multiset.map_map]
  have hcomp : (Neg.neg ∘ fun j : Fin d ↦ -r (Fin.rev j)) = r ∘ Fin.rev := by
    ext j
    simp
  rw [hcomp, ← Multiset.map_map]
  congr 1
  have hrev : (Finset.univ : Finset (Fin d)).map (Fin.revPerm (n := d)).toEmbedding = Finset.univ :=
    Finset.map_univ_equiv (Fin.revPerm (n := d))
  exact (congrArg Finset.val hrev).symm

private lemma smallestRootMagA_bounds {n : ℕ} (hn : 2 ≤ n) :
    ((4 : ℝ) ^ n - 2 * (n : ℝ) - 1)⁻¹ ≤ smallestRootMagA n ∧
      smallestRootMagA n ≤ (2 * (n : ℝ) - 1) / ((4 : ℝ) ^ n - 2 * (n : ℝ) - 1) := by
  have hn1 : 1 ≤ n := by omega
  have h2n1 : 1 ≤ 2 * n := by omega
  have hd : 1 ≤ 2 * n - 1 := by omega
  let a : Fin (2 * n - 1) → ℝ := fun j ↦ -typeANegRoot n (Fin.rev j)
  have ha0_eq : a ⟨0, hd⟩ = smallestRootMagA n := by
    simp only [a, smallestRootMagA, dite_eq_left hn]
    congr 2
  have ha_pos : ∀ j, 0 < a j := fun j ↦ by
    dsimp only [a]; linarith [typeANegRoot_neg n (Fin.rev j)]
  have ha_mono : Monotone a := by
    intro j₁ j₂ hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · dsimp only [a]
      linarith [strictMono_typeANegRoot n (Fin.rev_lt_rev.mpr hlt)]
  have hP0 : (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff 0 = 1 := by
    rw [Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℝ h2n1 0,
      Nat.eulerianNumber_zero_right, Nat.cast_one]
  obtain ⟨hsplits, _⟩ := hirzebruchEulerianPoly_splits h2n1
  have hdegA := Polynomial.natDegree_hirzebruchEulerianPoly ℝ h2n1
  have hneA : Polynomial.hirzebruchEulerianPoly ℝ (2 * n) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegA
    omega
  have hroots :
      (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).roots =
        (Finset.univ.val.map a).map Neg.neg :=
    roots_eq_neg_map_of_strictMono hneA hdegA
      hsplits (strictMono_typeANegRoot n) (eval_hirzebruchEulerianPoly_typeANegRoot hn1)
  obtain ⟨_, _, hlo, hhi⟩ := first_coeff_root_bounds hd ha_pos ha_mono hP0 hsplits hroots
  have hc1 : (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff 1 =
      (4 : ℝ) ^ n - 2 * (n : ℝ) - 1 := by
    rw [coeff_one_hirzebruchEulerianPoly]
    have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
      rw [pow_mul]
      norm_num
    push_cast
    linarith
  have hd_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [ha0_eq, hc1] at hlo hhi
  rw [hd_cast] at hhi
  exact ⟨hlo, hhi⟩

private lemma smallestRootMagB_bounds {n : ℕ} (hn : 2 ≤ n) :
    ((3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ))⁻¹ ≤ smallestRootMagB n ∧
      smallestRootMagB n ≤ (2 * (n : ℝ) - 1) / ((3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hd : 1 ≤ 2 * n - 1 := by omega
  let a : Fin (2 * n - 1) → ℝ := fun j ↦ -typeBNegRoot n (Fin.rev j)
  have ha0_eq : a ⟨0, hd⟩ = smallestRootMagB n := by
    simp only [a, smallestRootMagB, dite_eq_left hn]
    congr 2
  have ha_pos : ∀ j, 0 < a j := fun j ↦ by
    dsimp only [a]; linarith [typeBNegRoot_neg n (Fin.rev j)]
  have ha_mono : Monotone a := by
    intro j₁ j₂ hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · dsimp only [a]
      linarith [strictMono_typeBNegRoot n (Fin.rev_lt_rev.mpr hlt)]
  have hP0 : (typeBEulerianPoly ℝ (2 * n - 1)).coeff 0 = 1 := by
    rw [coeff_zero_typeBEulerianPoly]
  obtain ⟨hsplits, _⟩ := typeBEulerianPoly_splits (2 * n - 1)
  have hroots :
      (typeBEulerianPoly ℝ (2 * n - 1)).roots =
        (Finset.univ.val.map a).map Neg.neg :=
    roots_eq_neg_map_of_strictMono (typeBEulerianPoly_ne_zero (2 * n - 1))
      (natDegree_typeBEulerianPoly (2 * n - 1))
      hsplits (strictMono_typeBNegRoot n) (eval_typeBEulerianPoly_typeBNegRoot hn1)
  obtain ⟨_, _, hlo, hhi⟩ := first_coeff_root_bounds hd ha_pos ha_mono hP0 hsplits hroots
  have hc1 : (typeBEulerianPoly ℝ (2 * n - 1)).coeff 1 =
      (3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ) := by
    rw [coeff_one_typeBEulerianPoly, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hd_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [ha0_eq, hc1] at hlo hhi
  rw [hd_cast] at hhi
  exact ⟨hlo, hhi⟩

private lemma tendsto_smallestRootMagA :
    Tendsto smallestRootMagA atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (f := smallestRootMagA)
    (h := fun n : ℕ ↦ (2 * (n : ℝ) - 1) / ((1 / 2 : ℝ) * (4 : ℝ) ^ n)) ?_ ?_ ?_
  · have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / ((1 / 2 : ℝ) * (4 : ℝ) ^ n))
        atTop (nhds 0) := by
      have hp := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)
      simp only [pow_one] at hp
      have hp2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) / (4 : ℝ) ^ n)) atTop (nhds 0) := by
        simpa using hp.const_mul 2
      refine squeeze_zero' ?_ ?_ hp2
      · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
        have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        positivity
      · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
        have hrew : ((n : ℝ) - 1) / ((1 / 2 : ℝ) * (4 : ℝ) ^ n) =
            2 * (((n : ℝ) - 1) / (4 : ℝ) ^ n) := by ring
        rw [hrew]
        gcongr
        linarith
    have hmul := tendsto_two_mul_sub_one_div_sub_one.mul h2
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsub : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hsub]
  · exact (eventually_ge_atTop 2).mono fun n hn ↦ (smallestRootMagA_mem_Ioo hn).1.le
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hhi := (smallestRootMagA_bounds hn).2
    have h4 := (four_pow_coeff_bounds hn).1
    have hpos : 0 < (1 / 2 : ℝ) * (4 : ℝ) ^ n := by positivity
    have hnum_nonneg : 0 ≤ 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact le_trans hhi (div_le_div_of_nonneg_left hnum_nonneg hpos h4)

private lemma tendsto_smallestRootMagB :
    Tendsto smallestRootMagB atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (f := smallestRootMagB)
    (h := fun n : ℕ ↦ (2 * (n : ℝ) - 1) / ((1 / 6 : ℝ) * (9 : ℝ) ^ n)) ?_ ?_ ?_
  · have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / ((1 / 6 : ℝ) * (9 : ℝ) ^ n))
        atTop (nhds 0) := by
      have hp := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 9)
      simp only [pow_one] at hp
      have hp6 : Tendsto (fun n : ℕ ↦ 6 * ((n : ℝ) / (9 : ℝ) ^ n)) atTop (nhds 0) := by
        simpa using hp.const_mul 6
      refine squeeze_zero' ?_ ?_ hp6
      · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
        have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        positivity
      · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
        have h9pos : (0 : ℝ) < (9 : ℝ) ^ n := by positivity
        have hrew : ((n : ℝ) - 1) / ((1 / 6 : ℝ) * (9 : ℝ) ^ n) =
            6 * (((n : ℝ) - 1) / (9 : ℝ) ^ n) := by ring
        rw [hrew]
        gcongr
        linarith
    have hmul := tendsto_two_mul_sub_one_div_sub_one.mul h2
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsub : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hsub]
  · exact (eventually_ge_atTop 2).mono fun n hn ↦ (smallestRootMagB_mem_Ioo hn).1.le
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hhi := (smallestRootMagB_bounds hn).2
    have h9 := (nine_pow_coeff_bounds hn).1
    have hpos : 0 < (1 / 6 : ℝ) * (9 : ℝ) ^ n := by positivity
    have hnum_nonneg : 0 ≤ 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact le_trans hhi (div_le_div_of_nonneg_left hnum_nonneg hpos h9)

private lemma tendsto_log_smallestRootMagA_div :
    Tendsto (fun n : ℕ ↦ Real.log (smallestRootMagA n) / ((n : ℝ) - 1))
      atTop (nhds (-Real.log 4)) := by
  have hlo_lim :
      Tendsto (fun n : ℕ ↦ -(n : ℝ) * Real.log 4 / ((n : ℝ) - 1))
        atTop (nhds (-Real.log 4)) := by
    have h := tendsto_natCast_div_sub_one.mul_const (-Real.log 4)
    rw [one_mul] at h
    refine h.congr fun n ↦ ?_
    ring
  have hhi_lim :
      Tendsto (fun n : ℕ ↦
        (-((n : ℝ) * Real.log 4 - Real.log 2) + Real.log (2 * (n : ℝ) - 1)) / ((n : ℝ) - 1))
        atTop (nhds (-Real.log 4)) := by
    have h := ((tendsto_natCast_div_sub_one.mul_const (-Real.log 4)).add
      (tendsto_const_div_sub_one (Real.log 2))).add tendsto_log_two_mul_sub_one_div
    rw [one_mul, add_zero, add_zero] at h
    refine h.congr fun n ↦ ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsub_pos : 0 < (n : ℝ) - 1 := by linarith
    refine div_le_div_of_nonneg_right ?_ hsub_pos.le
    obtain ⟨h4lo, h4hi⟩ := four_pow_coeff_bounds hn
    have hpos_c : 0 < (4 : ℝ) ^ n - 2 * (n : ℝ) - 1 :=
      lt_of_lt_of_le (by positivity) h4lo
    have ha_lo := (smallestRootMagA_bounds hn).1
    have hlog1 : -Real.log ((4 : ℝ) ^ n - 2 * (n : ℝ) - 1) ≤ Real.log (smallestRootMagA n) := by
      have h := Real.log_le_log (inv_pos.mpr hpos_c) ha_lo
      rwa [Real.log_inv] at h
    have hlog2 : Real.log ((4 : ℝ) ^ n - 2 * (n : ℝ) - 1) ≤ (n : ℝ) * Real.log 4 := by
      have h := Real.log_le_log hpos_c h4hi
      rwa [Real.log_pow] at h
    linarith
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsub_pos : 0 < (n : ℝ) - 1 := by linarith
    refine div_le_div_of_nonneg_right ?_ hsub_pos.le
    obtain ⟨h4lo, _⟩ := four_pow_coeff_bounds hn
    have hpos_c : 0 < (4 : ℝ) ^ n - 2 * (n : ℝ) - 1 :=
      lt_of_lt_of_le (by positivity) h4lo
    have h2n_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
    have ha_hi := (smallestRootMagA_bounds hn).2
    have hlog1 : Real.log (smallestRootMagA n) ≤
        Real.log (2 * (n : ℝ) - 1) - Real.log ((4 : ℝ) ^ n - 2 * (n : ℝ) - 1) := by
      have h := Real.log_le_log (smallestRootMagA_mem_Ioo hn).1 ha_hi
      rwa [Real.log_div h2n_pos.ne' hpos_c.ne'] at h
    have hlog2 : (n : ℝ) * Real.log 4 - Real.log 2 ≤
        Real.log ((4 : ℝ) ^ n - 2 * (n : ℝ) - 1) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (4 : ℝ) ^ n) h4lo
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div, Real.log_inv] at h
      linarith
    linarith

private lemma tendsto_log_smallestRootMagB_div :
    Tendsto (fun n : ℕ ↦ Real.log (smallestRootMagB n) / ((n : ℝ) - 1))
      atTop (nhds (-Real.log 9)) := by
  have hlo_lim :
      Tendsto (fun n : ℕ ↦ -(n : ℝ) * Real.log 9 / ((n : ℝ) - 1))
        atTop (nhds (-Real.log 9)) := by
    have h := tendsto_natCast_div_sub_one.mul_const (-Real.log 9)
    rw [one_mul] at h
    refine h.congr fun n ↦ ?_
    ring
  have hhi_lim :
      Tendsto (fun n : ℕ ↦
        (-((n : ℝ) * Real.log 9 - Real.log 6) + Real.log (2 * (n : ℝ) - 1)) / ((n : ℝ) - 1))
        atTop (nhds (-Real.log 9)) := by
    have h := ((tendsto_natCast_div_sub_one.mul_const (-Real.log 9)).add
      (tendsto_const_div_sub_one (Real.log 6))).add tendsto_log_two_mul_sub_one_div
    rw [one_mul, add_zero, add_zero] at h
    refine h.congr fun n ↦ ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsub_pos : 0 < (n : ℝ) - 1 := by linarith
    refine div_le_div_of_nonneg_right ?_ hsub_pos.le
    obtain ⟨h9lo, h9hi⟩ := nine_pow_coeff_bounds hn
    have hpos_c : 0 < (3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ) :=
      lt_of_lt_of_le (by positivity) h9lo
    have ha_lo := (smallestRootMagB_bounds hn).1
    have hlog1 :
        -Real.log ((3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ)) ≤ Real.log (smallestRootMagB n) := by
      have h := Real.log_le_log (inv_pos.mpr hpos_c) ha_lo
      rwa [Real.log_inv] at h
    have hlog2 : Real.log ((3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ)) ≤ (n : ℝ) * Real.log 9 := by
      have h := Real.log_le_log hpos_c h9hi
      rwa [Real.log_pow] at h
    linarith
  · refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsub_pos : 0 < (n : ℝ) - 1 := by linarith
    refine div_le_div_of_nonneg_right ?_ hsub_pos.le
    obtain ⟨h9lo, _⟩ := nine_pow_coeff_bounds hn
    have hpos_c : 0 < (3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ) :=
      lt_of_lt_of_le (by positivity) h9lo
    have h2n_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
    have ha_hi := (smallestRootMagB_bounds hn).2
    have hlog1 : Real.log (smallestRootMagB n) ≤
        Real.log (2 * (n : ℝ) - 1) - Real.log ((3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ)) := by
      have h := Real.log_le_log (smallestRootMagB_mem_Ioo hn).1 ha_hi
      rwa [Real.log_div h2n_pos.ne' hpos_c.ne'] at h
    have hlog2 : (n : ℝ) * Real.log 9 - Real.log 6 ≤
        Real.log ((3 : ℝ) ^ (2 * n - 1) - 2 * (n : ℝ)) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 6 : ℝ) * (9 : ℝ) ^ n) h9lo
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div, Real.log_inv] at h
      linarith
    linarith

/-- **Theorem 2.1 (type A / $\widetilde{\Lambda}_n$)** (Section 2, Eq. (2.1)):
$$
  \lim_{n \to \infty} \frac{1}{n - 1} \log\bigl(1 - x^{(\Lambda)}_{n-1, n}\bigr) = -\log 4.
$$ -/
theorem tendsto_rightEdgeRateLambda :
    Tendsto rightEdgeRateLambda atTop (nhds (-Real.log 4)) := by
  have hlog1p : Tendsto (fun n : ℕ ↦ Real.log (1 + smallestRootMagA n)) atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_smallestRootMagA
    rw [add_zero] at h1
    simpa [Real.log_one] using h1.log one_ne_zero
  have hrem :
      Tendsto (fun n : ℕ ↦ (Real.log 4 - 2 * Real.log (1 + smallestRootMagA n)) / ((n : ℝ) - 1))
        atTop (nhds 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ Real.log 4 - 2 * Real.log (1 + smallestRootMagA n))
        atTop (nhds (Real.log 4)) := by
      simpa using tendsto_const_nhds.sub (hlog1p.const_mul 2)
    exact hnum.div_atTop
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have htot := tendsto_log_smallestRootMagA_div.add hrem
  rw [add_zero] at htot
  refine htot.congr' ?_
  refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
  rw [rightEdgeRateLambda_of_two_le hn, lambdaTildeZero_last_eq_invMobius hn]
  obtain ⟨ha_pos, ha_lt1⟩ := smallestRootMagA_mem_Ioo hn
  have h1a_pos : 0 < 1 + smallestRootMagA n := by linarith
  rw [one_sub_invMobiusTransform (by linarith),
    Real.log_div (by positivity) (pow_ne_zero 2 h1a_pos.ne'),
    Real.log_mul (by norm_num) ha_pos.ne',
    Real.log_pow]
  push_cast
  ring

/-- **Theorem 2.1 (type B / $\widetilde{\Xi}_n$)** (Section 2, Eq. (2.2)):
$$
  \lim_{n \to \infty} \frac{1}{n - 1} \log\bigl(1 - x^{(\Xi)}_{n-1, n}\bigr) = -\log 9.
$$ -/
theorem tendsto_rightEdgeRateXi :
    Tendsto rightEdgeRateXi atTop (nhds (-Real.log 9)) := by
  have hlog1p : Tendsto (fun n : ℕ ↦ Real.log (1 + smallestRootMagB n)) atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_smallestRootMagB
    rw [add_zero] at h1
    simpa [Real.log_one] using h1.log one_ne_zero
  have hrem :
      Tendsto (fun n : ℕ ↦ (Real.log 4 - 2 * Real.log (1 + smallestRootMagB n)) / ((n : ℝ) - 1))
        atTop (nhds 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ Real.log 4 - 2 * Real.log (1 + smallestRootMagB n))
        atTop (nhds (Real.log 4)) := by
      simpa using tendsto_const_nhds.sub (hlog1p.const_mul 2)
    exact hnum.div_atTop
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have htot := tendsto_log_smallestRootMagB_div.add hrem
  rw [add_zero] at htot
  refine htot.congr' ?_
  refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
  rw [rightEdgeRateXi_of_two_le hn, xiTildeZero_last_eq_invMobius hn]
  obtain ⟨ha_pos, ha_lt1⟩ := smallestRootMagB_mem_Ioo hn
  have h1a_pos : 0 < 1 + smallestRootMagB n := by linarith
  rw [one_sub_invMobiusTransform (by linarith),
    Real.log_div (by positivity) (pow_ne_zero 2 h1a_pos.ne'),
    Real.log_mul (by norm_num) ha_pos.ne',
    Real.log_pow]
  push_cast
  ring

/-- **Theorem 2.1 (combined statement)** (Section 2):
For the canonical ordered zeros $0 < x^{(\Xi)}_{1,n} < \cdots < x^{(\Xi)}_{n-1,n} < 1$ of
$\widetilde{\Xi}_n$ and $0 < x^{(\Lambda)}_{1,n} < \cdots < x^{(\Lambda)}_{n-1,n} < 1$ of
$\widetilde{\Lambda}_n$,
$$
  \lim_{n \to \infty} \frac{1}{n - 1} \log\bigl(1 - x^{(\Lambda)}_{n-1, n}\bigr) = -\log 4,
  \qquad
  \lim_{n \to \infty} \frac{1}{n - 1} \log\bigl(1 - x^{(\Xi)}_{n-1, n}\bigr) = -\log 9.
$$ -/
theorem right_edge_rate :
    Tendsto rightEdgeRateLambda atTop (nhds (-Real.log 4)) ∧
      Tendsto rightEdgeRateXi atTop (nhds (-Real.log 9)) :=
  ⟨tendsto_rightEdgeRateLambda, tendsto_rightEdgeRateXi⟩

private lemma eq_of_strictMono_subset_range {m : ℕ} {f g : Fin m → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (hsub : Set.range f ⊆ Set.range g) :
    f = g := by
  let φ : Fin m → Fin m := fun i ↦ Classical.choose (hsub ⟨i, rfl⟩)
  have hφ : ∀ i, g (φ i) = f i := fun i ↦ Classical.choose_spec (hsub ⟨i, rfl⟩)
  have hmono_idx : StrictMono φ := by
    intro i₁ i₂ hij
    by_contra hnot
    push Not at hnot
    have hle := hg.monotone hnot
    rw [hφ i₁, hφ i₂] at hle
    linarith [hf hij]
  let ψ : Fin m → Fin m := fun i ↦ Fin.rev (φ (Fin.rev i))
  have hψ_mono : StrictMono ψ := fun i₁ i₂ hij ↦
    Fin.rev_lt_rev.mpr (hmono_idx (Fin.rev_lt_rev.mpr hij))
  have hid : φ = id := by
    ext i
    have h1 : i ≤ φ i := StrictMono.id_le hmono_idx i
    have h2 : Fin.rev i ≤ ψ (Fin.rev i) := StrictMono.id_le hψ_mono (Fin.rev i)
    simp only [ψ, Fin.rev_rev] at h2
    have h2' : φ i ≤ i := Fin.rev_le_rev.mp h2
    exact congrArg Fin.val (le_antisymm h2' h1)
  ext i
  have h1 := hφ i
  rw [congrFun hid i, id_eq] at h1
  exact h1.symm

/-- **Theorem 2.1 (hypothesis-binder form)** (Section 2):
For *any* sequences $0 < x^{(\Xi)}_{1,n} < \cdots < x^{(\Xi)}_{n-1,n} < 1$ of zeros of
$\widetilde{\Xi}_n$ and $0 < x^{(\Lambda)}_{1,n} < \cdots < x^{(\Lambda)}_{n-1,n} < 1$ of
$\widetilde{\Lambda}_n$, the largest zeros $x^{(\Lambda)}_{n-1,n}$ and $x^{(\Xi)}_{n-1,n}$
satisfy
$$
  \lim_{n \to \infty} \frac{1}{n - 1} \log\bigl(1 - x^{(\Lambda)}_{n-1, n}\bigr) = -\log 4,
  \qquad
  \lim_{n \to \infty} \frac{1}{n - 1} \log\bigl(1 - x^{(\Xi)}_{n-1, n}\bigr) = -\log 9.
$$ -/
theorem right_edge_rate_of_zeros
    {xXi xLambda : ∀ n, Fin (n - 1) → ℝ}
    (hxXi_mono : ∀ n, 2 ≤ n → StrictMono (xXi n))
    (hxXi_eval : ∀ n, 2 ≤ n → ∀ k : Fin (n - 1), (xiTildePoly n).eval (xXi n k) = 0)
    (hxLambda_mono : ∀ n, 2 ≤ n → StrictMono (xLambda n))
    (hxLambda_eval : ∀ n, 2 ≤ n → ∀ k : Fin (n - 1),
      (lambdaTildePoly n).eval (xLambda n k) = 0) :
    Tendsto
        (fun n ↦ if _ : 2 ≤ n then
          Real.log (1 - xLambda n ⟨n - 2, by omega⟩) / ((n : ℝ) - 1) else 0)
        atTop (nhds (-Real.log 4)) ∧
      Tendsto
        (fun n ↦ if _ : 2 ≤ n then
          Real.log (1 - xXi n ⟨n - 2, by omega⟩) / ((n : ℝ) - 1) else 0)
        atTop (nhds (-Real.log 9)) := by
  have heqXi : ∀ n (hn : 2 ≤ n), xXi n = xiTildeZero n := by
    intro n hn
    obtain ⟨hdeg, _, _⟩ := xiTildePoly_splits_and_roots hn
    have hne : xiTildePoly n ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    refine eq_of_strictMono_subset_range (hxXi_mono n hn) (strictMono_xiTildeZero n) ?_
    rintro x ⟨k, rfl⟩
    rw [← (xiTildePoly_rootSet_eq hn).1, Polynomial.mem_rootSet]
    exact ⟨hne, hxXi_eval n hn k⟩
  have heqLambda : ∀ n (hn : 2 ≤ n), xLambda n = lambdaTildeZero n := by
    intro n hn
    obtain ⟨hdeg, _, _⟩ := lambdaTildePoly_splits_and_roots hn
    have hne : lambdaTildePoly n ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    refine eq_of_strictMono_subset_range (hxLambda_mono n hn) (strictMono_lambdaTildeZero n) ?_
    rintro x ⟨k, rfl⟩
    rw [← (lambdaTildePoly_rootSet_eq hn).1, Polynomial.mem_rootSet]
    exact ⟨hne, hxLambda_eval n hn k⟩
  refine ⟨?_, ?_⟩
  · refine tendsto_rightEdgeRateLambda.congr' ?_
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    dsimp only
    rw [rightEdgeRateLambda_of_two_le hn, dite_eq_left hn, heqLambda n hn]
  · refine tendsto_rightEdgeRateXi.congr' ?_
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    dsimp only
    rw [rightEdgeRateXi_of_two_le hn, dite_eq_left hn, heqXi n hn]

end RightEdgeTheorem

/-! ### Section 3 (Interpretation): Exponential scale corollaries -/

section Interpretation

/-- Section 3 (Interpretation):
$1 - x^{(\Lambda)}_{n-1,n} = \exp\bigl(-(\log 4 + o(1))(n - 1)\bigr)$ as $n \to \infty$. -/
theorem one_sub_lambdaTildeZero_exp_rate :
    ∃ eps : ℕ → ℝ, Tendsto eps atTop (nhds 0) ∧
      ∀ n (hn : 2 ≤ n),
        1 - lambdaTildeZero n ⟨n - 2, by omega⟩ =
          Real.exp (-((Real.log 4 + eps n) * ((n : ℝ) - 1))) := by
  refine ⟨fun n ↦ -rightEdgeRateLambda n - Real.log 4, ?_, ?_⟩
  · have h := tendsto_rightEdgeRateLambda.neg.sub_const (Real.log 4)
    simpa [sub_self] using h
  · intro n hn
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsub_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have hpos : 0 < 1 - lambdaTildeZero n ⟨n - 2, by omega⟩ := by
      linarith [(lambdaTildeZero_spec hn ⟨n - 2, by omega⟩).1.2]
    have harg :
        -((Real.log 4 + (-rightEdgeRateLambda n - Real.log 4)) * ((n : ℝ) - 1)) =
          Real.log (1 - lambdaTildeZero n ⟨n - 2, by omega⟩) := by
      rw [rightEdgeRateLambda_of_two_le hn]
      field_simp [hsub_ne]
      ring
    rw [harg, Real.exp_log hpos]

/-- Section 3 (Interpretation):
$1 - x^{(\Xi)}_{n-1,n} = \exp\bigl(-(\log 9 + o(1))(n - 1)\bigr)$ as $n \to \infty$. -/
theorem one_sub_xiTildeZero_exp_rate :
    ∃ eps : ℕ → ℝ, Tendsto eps atTop (nhds 0) ∧
      ∀ n (hn : 2 ≤ n),
        1 - xiTildeZero n ⟨n - 2, by omega⟩ =
          Real.exp (-((Real.log 9 + eps n) * ((n : ℝ) - 1))) := by
  refine ⟨fun n ↦ -rightEdgeRateXi n - Real.log 9, ?_, ?_⟩
  · have h := tendsto_rightEdgeRateXi.neg.sub_const (Real.log 9)
    simpa [sub_self] using h
  · intro n hn
    have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hsub_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have hpos : 0 < 1 - xiTildeZero n ⟨n - 2, by omega⟩ := by
      linarith [(xiTildeZero_spec hn ⟨n - 2, by omega⟩).1.2]
    have harg :
        -((Real.log 9 + (-rightEdgeRateXi n - Real.log 9)) * ((n : ℝ) - 1)) =
          Real.log (1 - xiTildeZero n ⟨n - 2, by omega⟩) := by
      rw [rightEdgeRateXi_of_two_le hn]
      field_simp [hsub_ne]
      ring
    rw [harg, Real.exp_log hpos]

/-- Section 3 (Interpretation):
$[z] A_{2n}(z) \sim 4^n$ as $n \to \infty$. -/
theorem coeff_one_typeA_isEquivalent :
    (fun n : ℕ ↦ (Polynomial.hirzebruchEulerianPoly ℝ (2 * n)).coeff 1) ~[atTop]
      (fun n : ℕ ↦ (4 : ℝ) ^ n) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h1 :
        Tendsto (fun n : ℕ ↦ 1 - (2 * (n : ℝ) + 1) / (4 : ℝ) ^ n)
          atTop (nhds (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hp := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)
      simp only [pow_one] at hp
      have hsum : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) / (4 : ℝ) ^ n) + (1 / 4 : ℝ) ^ n)
          atTop (nhds (2 * 0 + 0)) :=
        (hp.const_mul 2).add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [mul_zero, add_zero] at hsum
      refine hsum.congr fun n ↦ ?_
      have h4 : (1 / 4 : ℝ) ^ n = 1 / (4 : ℝ) ^ n := one_div_pow 4 n
      rw [h4]
      ring
    rw [sub_zero] at h1
    refine h1.congr' ?_
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [Pi.div_apply, coeff_one_hirzebruchEulerianPoly]
    have h2 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
      rw [pow_mul]
      norm_num
    push_cast
    rw [h2]
    field_simp [h4ne]
    ring
  · exact Eventually.of_forall fun n ↦ by positivity

/-- Section 3 (Interpretation):
$[z] B_{2n-1}(z) = 3^{2n-1} - 2n \sim \frac{1}{3} \cdot 9^n$ as $n \to \infty$ (including the
constant prefactor $1/3$ omitted in `article5.tex` line 282). -/
theorem coeff_one_typeB_isEquivalent :
    (fun n : ℕ ↦ (typeBEulerianPoly ℝ (2 * n - 1)).coeff 1) ~[atTop]
      (fun n : ℕ ↦ (1 / 3 : ℝ) * (9 : ℝ) ^ n) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h1 :
        Tendsto (fun n : ℕ ↦ 1 - 6 * ((n : ℝ) / (9 : ℝ) ^ n))
          atTop (nhds (1 - 6 * 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hp := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 9)
      simp only [pow_one] at hp
      exact hp.const_mul 6
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have h9ne : (9 : ℝ) ^ n ≠ 0 := by positivity
    rw [Pi.div_apply, coeff_one_typeBEulerianPoly, Nat.cast_sub (by omega)]
    have h3 : (3 : ℝ) ^ (2 * n - 1) = (1 / 3 : ℝ) * (9 : ℝ) ^ n := by
      have hsplit : 2 * n = (2 * n - 1) + 1 := by omega
      have h9 : (9 : ℝ) ^ n = (3 : ℝ) ^ (2 * n) := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [hsplit] at h9
      rw [h9, pow_succ']
      ring
    push_cast
    rw [h3]
    field_simp [h9ne]
    ring
  · exact Eventually.of_forall fun n ↦ by positivity

end Interpretation

/-! ### Non-vacuity and concrete degree-1 verification at $n = 2$ -/

section NonVacuity

/-- Concrete non-vacuity and small-$n$ check at $n = 2$:
$\widetilde{\Xi}_2$ and $\widetilde{\Lambda}_2$ both have degree $1$, split over $\mathbb{R}$,
and possess unique zeros in $(0, 1)$, while $[z] A_4(z) = 11$ and $[z] B_3(z) = 23$. -/
theorem nonvacuity_n_eq_two :
    (xiTildePoly 2).natDegree = 1 ∧
      (lambdaTildePoly 2).natDegree = 1 ∧
      xiTildeZero 2 ⟨0, by omega⟩ ∈ Set.Ioo (0 : ℝ) 1 ∧
      lambdaTildeZero 2 ⟨0, by omega⟩ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (Polynomial.hirzebruchEulerianPoly ℝ 4).coeff 1 = 11 ∧
      (typeBEulerianPoly ℝ 3).coeff 1 = 23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (xiTildePoly_splits_and_roots (by omega : 2 ≤ 2)).1
  · exact (lambdaTildePoly_splits_and_roots (by omega : 2 ≤ 2)).1
  · exact (xiTildeZero_spec (by omega : 2 ≤ 2) ⟨0, by omega⟩).1
  · exact (lambdaTildeZero_spec (by omega : 2 ≤ 2) ⟨0, by omega⟩).1
  · rw [coeff_one_hirzebruchEulerianPoly]; norm_num
  · rw [coeff_one_typeBEulerianPoly]; norm_num

end NonVacuity

end Papers.arxiv_2604_25970
