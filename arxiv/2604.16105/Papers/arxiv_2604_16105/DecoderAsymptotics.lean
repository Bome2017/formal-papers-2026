module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.DecoderComparison
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Asymptotics, Subcode $\mathcal{C}^\star$ Counting, and Tensor-Rank Bounds

This module completes the formalization of Subsections 5.2 and 5.4 (lines 1381–1429 and
1464–1532) of Eimear Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for Tensor
Codes"* (`arXiv:2604.16105v1`), building on `Papers.arxiv-2604.16105.DecoderComparison`:

1. **Proposition 5.3 & Table 1 Asymptotics**: `snSeq`, `t1Seq`, `t2Seq` matching `snNat`, `t1Nat`,
   `t2Nat`; Table 1 bounds `table1_roth_finrank_ge` and `~[atTop]` equivalences
   `t1Seq_isEquivalent`, `t2Seq_isEquivalent`, `roth_rank1_isEquivalent`, `roth_rank2_isEquivalent`
   (+ matrix forms `roth_rank1_matrix_isEquivalent`, `roth_rank2_matrix_isEquivalent`).
2. **Remark 5.4 Exact Count, Asymptotic, & Errata**: `natCard_cStarCorrectableErrs_rat`,
   `cStarCountSeq_isEquivalent`, `finrank_subcodeCStar_eq_rect`, `t1Seq_isLittleO_cStarCountSeq`
   ($q \ge 3$), `remark5_4_count_counterexample`, and
   `remark5_4_q2_asymptotic_counterexample` ($q = 2$).
3. **Corollary 5.7**: `cor5_6_minTensorRankDist` and simultaneous decodability `cor5_6_decoders` for
   Algorithms 1, 1', 2, and 4 up to $\lfloor (n - \mu - 1) / 2 \rfloor$.
4. **Proposition 5.9 + Errata**: Equation (18) `prop5_8_eq15` ($R \le n$), boundary counterexamples
   `prop5_8_counterexample`, `prop5_8_bigOmega` ($\Omega(q^{n R_n^2})$), and non-vacuity witness
   `exists_finiteField_family_and_prop5_8_witness`.
5. **Remark 5.10 & Interleaving**: exact equality `remark5_9_minTensorRankDist_eq_one`
   at $\mu = n - 1$ via trace products, and quadratic-vs-linear separation
   `natCard_fibreWeight3_le_ge`, `natCard_fibreWeight3_eq_ge`,
   `matrixTensorRank_le_isLittleO_fibreWeight3_eq`.

## Source correspondence

- Subsection 5.2 (lines 1381–1407, 1410–1429): Proposition 5.3, Table 1, and Remark 5.4.
- Subsection 5.4 (lines 1460–1532): Corollary 5.7, Proposition 5.9, Remark 5.10, and interleaving.

## Formalization Notes

- Remark 5.4 (lines 1410–1411, 1429): at $q = 2$, `cStarCountSeq 2 ~ (1 / 4) * t1Seq 2` rather
  than dominating $T_n^{(1)}$ (`remark5_4_q2_asymptotic_counterexample`), and replacing
  $(q^{n-2}-1)(q^n-1)^2$ by $q^{3n-2}$ overestimates finite-$n$ counts
  (`remark5_4_count_counterexample`).
- Proposition 5.9 (lines 1476–1485) requires $R_n \le n$ for Equation (18) and fails its
  $\mu_n \in \mathbb{N}$ hypothesis for $n \in \{2, 3, 4\}$ (`prop5_8_counterexample`).
-/

public section

open Filter Asymptotics
open scoped Matrix BigOperators Topology

namespace Papers.arxiv_2604_16105

/-! ### Shared Counting and Limit Helpers -/

section Helpers

private lemma natCard_subtype_or {α : Type*} [Finite α] (P Q : α → Prop)
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    Nat.card {x : α // P x ∨ Q x} = Nat.card {x : α // P x} + Nat.card {x : α // Q x} := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun x ↦ if h : P x.1 then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, x.2.resolve_left h⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
      left_inv := fun ⟨x, _⟩ ↦ by by_cases h : P x <;> simp [h]
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · simp [show ¬ P x from fun hp ↦ hdisj x ⟨hp, hx⟩] }

private lemma natCard_subtype_le_add {α : Type*} [Finite α] (P Q R : α → Prop)
    (hcov : ∀ x, P x → Q x ∨ R x) :
    Nat.card {x : α // P x} ≤ Nat.card {x : α // Q x} + Nat.card {x : α // R x} := by
  classical
  cases nonempty_fintype α
  let f : {x : α // P x} → {x : α // Q x} ⊕ {x : α // R x} := fun x ↦
    if hq : Q x.1 then Sum.inl ⟨x.1, hq⟩ else Sum.inr ⟨x.1, (hcov x.1 x.2).resolve_left hq⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    dsimp only [f] at hab
    by_cases ha : Q a.1 <;> by_cases hb : Q b.1 <;> simp only [ha, hb, ↓reduceDIte] at hab
    · exact Subtype.ext (by simpa using congrArg (Sum.elim Subtype.val Subtype.val) hab)
    · cases hab
    · cases hab
    · exact Subtype.ext (by simpa using congrArg (Sum.elim Subtype.val Subtype.val) hab)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sum] using Fintype.card_le_of_injective f hf

private lemma evalBilinear_finset_sum {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {ι : Type*} (s : Finset ι) (f : ι → BilinearizedPoly L) (x y : L) :
    evalBilinear F (∑ i ∈ s, f i) x y = ∑ i ∈ s, evalBilinear F (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, evalBilinear_add, LinearMap.add_apply, LinearMap.add_apply, ih,
      Finset.sum_insert ha]

private lemma tendsto_inv_pow_atTop {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q)))

private lemma tendsto_inv_pow_mul_atTop {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ (k * n)) atTop (𝓝 0) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have h0 : 0 ≤ ((q : ℝ)⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr (by linarith)) k
  have h1 : ((q : ℝ)⁻¹) ^ k < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hqR) hk
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).congr fun n ↦ by rw [← pow_mul]

private lemma tendsto_self_mul_inv_pow_atTop {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((q : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
  tendsto_self_mul_const_pow_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q)))

private lemma natCard_matrixTensorRank_le_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n : ℕ} (α : Module.Basis (Fin n) F L) (r : ℕ) :
    Nat.card {E : Matrix (Fin n) (Fin n) L // matrixTensorRank F E ≤ r} =
      Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ r} :=
  Nat.card_congr
    { toFun := fun E ↦ ⟨(tensorToMatrixEquiv α).symm E.1, by
        rw [← matrixTensorRank_eq_tensorRank3 α E.1]; exact E.2⟩
      invFun := fun Γ ↦ ⟨tensorToMatrixEquiv α Γ.1, by
        rw [matrixTensorRank_eq_tensorRank3 α, LinearEquiv.symm_apply_apply]; exact Γ.2⟩
      left_inv := fun E ↦ Subtype.ext ((tensorToMatrixEquiv α).apply_symm_apply E.1)
      right_inv := fun Γ ↦ Subtype.ext ((tensorToMatrixEquiv α).symm_apply_apply Γ.1) }

end Helpers

/-! ### Proposition 5.3 & Table 1 Asymptotics (lines 1381–1407) -/

section Proposition5_3Asymptotics

/-- Real-valued rank-$\le 1$ vector count $S_n = 1 + \frac{(q^n - 1)^2}{q - 1}$. -/
noncomputable def snSeq (q n : ℕ) : ℝ := 1 + ((q : ℝ) ^ n - 1) ^ 2 / ((q : ℝ) - 1)

theorem snSeq_def (q n : ℕ) : snSeq q n = 1 + ((q : ℝ) ^ n - 1) ^ 2 / ((q : ℝ) - 1) := by rfl

/-- Identification `(snNat q n : ℝ) = snSeq q n` for $q \ge 2$. -/
theorem snSeq_eq_snNat {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (snNat q n : ℝ) = snSeq q n := by
  have h1 := congrArg (Nat.cast : ℕ → ℝ) (qBinom_one_right_mul_sub_one q n)
  have hq1 : 1 ≤ q := by omega
  rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub (Nat.one_le_pow n q hq1), Nat.cast_pow,
    Nat.cast_one] at h1
  have hden : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  have hbin : ((qBinom q n 1 : ℕ) : ℝ) = ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1) :=
    (eq_div_iff hden).mpr h1
  rw [snNat_def, snSeq_def, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hq1, Nat.cast_one, hbin]
  field_simp

/-- Real-valued Algorithm 1 / 1' lower-bound sequence $T_n^{(1)} = S_n^n$. -/
noncomputable def t1Seq (q n : ℕ) : ℝ := snSeq q n ^ n

theorem t1Seq_def (q n : ℕ) : t1Seq q n = snSeq q n ^ n := by rfl

theorem t1Seq_eq_t1Nat {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : (t1Nat q n : ℝ) = t1Seq q n := by
  rw [t1Nat_def, t1Seq_def, Nat.cast_pow, snSeq_eq_snNat hq]

/-- Algorithm 2 lower-bound sequence $T_n^{(2)} = n S_n^{n-1}(q^{n^2} - S_n) + S_n^n$. -/
noncomputable def t2Seq (q n : ℕ) : ℝ :=
  (n : ℝ) * snSeq q n ^ (n - 1) * ((q : ℝ) ^ (n ^ 2) - snSeq q n) + snSeq q n ^ n

theorem t2Seq_def (q n : ℕ) :
    t2Seq q n = (n : ℝ) * snSeq q n ^ (n - 1) * ((q : ℝ) ^ (n ^ 2) - snSeq q n) +
      snSeq q n ^ n := by rfl

private lemma snSeq_le_pow_two_mul {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    snSeq q n ≤ (q : ℝ) ^ (2 * n) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [snSeq_def]
  have hdiv : ((q : ℝ) ^ n - 1) ^ 2 / ((q : ℝ) - 1) ≤ ((q : ℝ) ^ n - 1) ^ 2 :=
    div_le_self (sq_nonneg _) (by linarith)
  have hqn : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith)
  have hpow : 1 + ((q : ℝ) ^ n - 1) ^ 2 ≤ ((q : ℝ) ^ n) ^ 2 := by nlinarith
  rw [← pow_mul, mul_comm] at hpow; linarith

private lemma snNat_le_pow_sq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    snNat q n ≤ q ^ (n ^ 2) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rcases le_or_gt n 1 with hn1 | h
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · have hz := qBinom_one_right_mul_sub_one q 0
      simp only [pow_zero, Nat.sub_self, mul_eq_zero] at hz
      rcases hz with h0 | hq1
      · simp [snNat_def, h0]
      · omega
    · simp [snNat_def, qBinom_self]; omega
  · have h2 : 2 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n h
    have hpow : (q : ℝ) ^ (2 * n) ≤ (q : ℝ) ^ (n ^ 2) := pow_le_pow_right₀ (by linarith) h2
    have hcast : (snNat q n : ℝ) ≤ (q ^ (n ^ 2) : ℕ) := by
      rw [snSeq_eq_snNat hq, Nat.cast_pow]; exact (snSeq_le_pow_two_mul hq n).trans hpow
    exact_mod_cast hcast

theorem t2Seq_eq_t2Nat {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (t2Nat q n : ℝ) = t2Seq q n := by
  rw [t2Nat_def, t2Seq_def, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_sub (snNat_le_pow_sq hq n), Nat.cast_pow, snSeq_eq_snNat hq]

private lemma snSeq_ratio_sub_one {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    snSeq q n / ((q : ℝ) ^ (2 * n) / ((q : ℝ) - 1)) =
      1 - (2 - (q : ℝ) * ((q : ℝ)⁻¹) ^ n) * ((q : ℝ)⁻¹) ^ n := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hqm : (q : ℝ) - 1 ≠ 0 := by linarith
  rw [snSeq_def, show (q : ℝ) ^ (2 * n) = ((q : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm],
    inv_pow (q : ℝ) n]
  have hqn0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq0
  field_simp; ring

private lemma tendsto_snSeq_ratio_pow_sub_one {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (snSeq q n / ((q : ℝ) ^ (2 * n) / ((q : ℝ) - 1))) ^ (n - k))
      atTop (𝓝 1) := by
  let r : ℝ := (q : ℝ)⁻¹
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hqr_le : ∀ {n : ℕ}, 1 ≤ n → (q : ℝ) * r ^ n ≤ 1 := fun {n} hn ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr_le hn) (by linarith)).trans_eq
      (by simp [r, mul_inv_cancel₀ (by linarith : (q : ℝ) ≠ 0)])
  have hr_half : ∀ {n : ℕ}, 1 ≤ n → r ^ n ≤ 1 / 2 := fun {n} hn ↦
    (pow_le_pow_of_le_one hr0 hr_le hn).trans
      (by rw [pow_one, one_div]; exact inv_anti₀ (by norm_num) hqR)
  have hbounds : ∀ᶠ n : ℕ in atTop,
      1 - 2 * ((n : ℝ) * r ^ n) ≤ (snSeq q n / ((q : ℝ) ^ (2 * n) / ((q : ℝ) - 1))) ^ (n - k) ∧
      (snSeq q n / ((q : ℝ) ^ (2 * n) / ((q : ℝ) - 1))) ^ (n - k) ≤ 1 := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    rw [snSeq_ratio_sub_one hq n]
    have hqrn := hqr_le hn
    have hqr0 : 0 ≤ (q : ℝ) * r ^ n := by positivity
    have hprod_le : (2 - (q : ℝ) * r ^ n) * r ^ n ≤ 2 * r ^ n :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 n)
    have hbase_le : 1 - 2 * r ^ n ≤ 1 - (2 - (q : ℝ) * r ^ n) * r ^ n := by linarith
    have hbase_nonneg : 0 ≤ 1 - 2 * r ^ n := by linarith [hr_half hn]
    have hpow_mono := pow_le_pow_left₀ hbase_nonneg hbase_le (n - k)
    have hber : 1 - ((n - k : ℕ) : ℝ) * (2 * r ^ n) ≤ (1 - 2 * r ^ n) ^ (n - k) := by
      have hb := one_add_mul_le_pow
        (show (-2 : ℝ) ≤ -(2 * r ^ n) by linarith [hbase_nonneg]) (n - k)
      simpa only [sub_eq_add_neg, mul_neg, neg_mul] using hb
    have hnk : ((n - k : ℕ) : ℝ) * (2 * r ^ n) ≤ (n : ℝ) * (2 * r ^ n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) (by positivity)
    refine ⟨by linarith, pow_le_one₀ (by linarith) ?_⟩
    have : 0 ≤ (2 - (q : ℝ) * r ^ n) * r ^ n := mul_nonneg (by linarith) (pow_nonneg hr0 n)
    linarith
  have htend_lo : Tendsto (fun n : ℕ ↦ 1 - 2 * ((n : ℝ) * r ^ n)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_self_mul_inv_pow_atTop hq))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- **Proposition 5.3 / Table 1 (lines 1392, 1404)**: For fixed $q \ge 2$,
$$T_n^{(1)} = S_n^n \sim_{n \to \infty} \frac{q^{2n^2}}{(q - 1)^n}.$$ -/
theorem t1Seq_isEquivalent {q : ℕ} (hq : 2 ≤ q) :
    t1Seq q ~[atTop] fun n ↦ (q : ℝ) ^ (2 * n ^ 2) / ((q : ℝ) - 1) ^ n := by
  refine Asymptotics.isEquivalent_of_tendsto_one
    ((tendsto_snSeq_ratio_pow_sub_one hq 0).congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩))
  dsimp only [Pi.div_apply]
  rw [Nat.sub_zero, t1Seq_def, div_pow, div_pow, ← pow_mul, show 2 * n * n = 2 * n ^ 2 by ring]

/-- **Proposition 5.3 / Table 1 (lines 1392, 1405)**: For fixed $q \ge 2$,
$$T_n^{(2)} \sim_{n \to \infty} \frac{n q^{3n^2 - 2n}}{(q - 1)^{n - 1}}.$$ -/
theorem t2Seq_isEquivalent {q : ℕ} (hq : 2 ≤ q) :
    t2Seq q ~[atTop] fun n ↦ (n : ℝ) * (q : ℝ) ^ (3 * n ^ 2 - 2 * n) / ((q : ℝ) - 1) ^ (n - 1) := by
  have hS_pow : (fun n : ℕ ↦ snSeq q n ^ (n - 1)) ~[atTop]
      fun n : ℕ ↦ (q : ℝ) ^ (2 * n * (n - 1)) / ((q : ℝ) - 1) ^ (n - 1) :=
    Asymptotics.isEquivalent_of_tendsto_one
      ((tendsto_snSeq_ratio_pow_sub_one hq 1).congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by
        dsimp only [Pi.div_apply]; rw [div_pow, div_pow, ← pow_mul]⟩))
  have hmain : (fun n : ℕ ↦ (n : ℝ) * snSeq q n ^ (n - 1) * (q : ℝ) ^ (n ^ 2)) ~[atTop]
      fun n ↦ (n : ℝ) * (q : ℝ) ^ (3 * n ^ 2 - 2 * n) / ((q : ℝ) - 1) ^ (n - 1) := by
    have hmul := ((Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).mul hS_pow).mul
      (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (q : ℝ) ^ (n ^ 2)))
    refine hmul.congr_right (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Pi.mul_apply]; have hle : 2 * n ≤ 3 * n ^ 2 := by rw [sq]; nlinarith
    have hexp : 2 * n * (n - 1) + n ^ 2 = 3 * n ^ 2 - 2 * n := by zify [hn, hle]; ring
    rw [mul_div_assoc', div_mul_eq_mul_div, mul_assoc, ← pow_add, hexp]
  have hfactor : Tendsto (fun n : ℕ ↦
      t2Seq q n / ((n : ℝ) * snSeq q n ^ (n - 1) * (q : ℝ) ^ (n ^ 2))) atTop (𝓝 1) := by
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hsn_bound : ∀ {n : ℕ}, 3 ≤ n → snSeq q n / (q : ℝ) ^ (n ^ 2) ≤ ((q : ℝ)⁻¹) ^ n :=
      fun {n} hn ↦ by
        have hexp : 2 * n + n ≤ n ^ 2 := by rw [sq]; nlinarith
        calc snSeq q n / (q : ℝ) ^ (n ^ 2)
            ≤ (q : ℝ) ^ (2 * n) / (q : ℝ) ^ (n ^ 2) := by
              gcongr; exact snSeq_le_pow_two_mul hq n
          _ ≤ (q : ℝ) ^ (2 * n) / (q : ℝ) ^ (2 * n + n) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ (by linarith) hexp)
          _ = ((q : ℝ)⁻¹) ^ n := by
              rw [pow_add, div_mul_cancel_left₀ (pow_ne_zero _ (by linarith)), inv_pow]
    have htend_sn : Tendsto (fun n : ℕ ↦ snSeq q n / (q : ℝ) ^ (n ^ 2)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_pow_atTop hq)
        (eventually_atTop.mpr ⟨1, fun n _ ↦ div_nonneg
          (by rw [← snSeq_eq_snNat hq]; positivity) (by positivity)⟩)
        (eventually_atTop.mpr ⟨3, fun _ hn ↦ hsn_bound hn⟩)
    have htend_inv_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have htend_rhs : Tendsto (fun n : ℕ ↦
        1 - snSeq q n / (q : ℝ) ^ (n ^ 2) + (n : ℝ)⁻¹ * (snSeq q n / (q : ℝ) ^ (n ^ 2)))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub htend_sn).add (htend_inv_n.mul htend_sn)
    refine htend_rhs.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hsn_pos : (0 : ℝ) < snSeq q n := by
      rw [snSeq_def]
      linarith [div_nonneg (sq_nonneg ((q : ℝ) ^ n - 1)) (by linarith : 0 ≤ (q : ℝ) - 1)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsn_pow : snSeq q n ^ (n - 1) * snSeq q n = snSeq q n ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hsp : snSeq q n ^ (n - 1) ≠ 0 := pow_ne_zero _ hsn_pos.ne'
    have hqn2 : (q : ℝ) ^ (n ^ 2) ≠ 0 := pow_ne_zero _ (by linarith)
    dsimp only; rw [t2Seq_def, ← hsn_pow]; field_simp
  exact (Asymptotics.isEquivalent_of_tendsto_one hfactor).trans hmain

/-- **Proposition 5.3 / Table 1 (line 1392)**: For any finite field $F$ of order $q$, the number
of rank-$\le 1$ $3$-tensors in $(F^n)^{\otimes 3}$ satisfies
$$\left|\{\Gamma \in (F^n)^{\otimes 3} \mid \mathrm{trank}(\Gamma) \le 1\}\right|
\sim_{n \to \infty} \frac{q^{3n}}{(q - 1)^2}.$$ -/
theorem roth_rank1_isEquivalent {F : Type*} [Field F] [Fintype F] :
    (fun n : ℕ ↦ (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 1} : ℝ)) ~[atTop]
      fun n ↦ (Fintype.card F : ℝ) ^ (3 * n) / ((Fintype.card F : ℝ) - 1) ^ 2 := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let r : ℝ := (q : ℝ)⁻¹
  have ht : Tendsto (fun n : ℕ ↦ (1 - r ^ n) ^ 3 + ((q : ℝ) - 1) ^ 2 * r ^ (3 * n))
      atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow, mul_zero, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_pow_atTop hq)).pow 3).add
        ((tendsto_const_nhds (x := ((q : ℝ) - 1) ^ 2)).mul
          (tendsto_inv_pow_mul_atTop hq (by norm_num : 3 ≠ 0)))
  refine Asymptotics.isEquivalent_of_tendsto_one (ht.congr fun n ↦ ?_)
  have hreal : (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 1} : ℝ) =
      ((q : ℝ) ^ n - 1) ^ 3 / ((q : ℝ) - 1) ^ 2 + 1 := by
    simpa [q] using congrArg (Rat.cast (K := ℝ)) (natCard_tensorRank3_le_one_rat (F := F) n)
  have hq0 : (q : ℝ) ≠ 0 := (by linarith); have hqm : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqn0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq0
  dsimp only [Pi.div_apply]
  rw [hreal, show r ^ n = ((q : ℝ) ^ n)⁻¹ from inv_pow _ n,
    show r ^ (3 * n) = ((q : ℝ) ^ (3 * n))⁻¹ from inv_pow _ _,
    show (q : ℝ) ^ (3 * n) = ((q : ℝ) ^ n) ^ 3 by rw [← pow_mul, mul_comm]]
  field_simp; dsimp only [q]; ring

/-- **Proposition 5.3 / Table 1 (line 1392)**: For any finite field $F$ of order $q$, the number
of rank-$\le 2$ $3$-tensors in $(F^n)^{\otimes 3}$ (Equation (17)) satisfies
$$\left|\{\Gamma \in (F^n)^{\otimes 3} \mid \mathrm{trank}(\Gamma) \le 2\}\right|
\sim_{n \to \infty} \frac{(q + 1) q^{6n}}{2 (q - 1)^3 (q^2 - 1)}.$$ -/
theorem roth_rank2_isEquivalent {F : Type*} [Field F] [Fintype F] :
    (fun n : ℕ ↦ (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 2} : ℝ)) ~[atTop]
      fun n ↦ ((Fintype.card F : ℝ) + 1) * (Fintype.card F : ℝ) ^ (6 * n) /
        (2 * ((Fintype.card F : ℝ) - 1) ^ 3 * ((Fintype.card F : ℝ) ^ 2 - 1)) := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let r : ℝ := (q : ℝ)⁻¹
  have h1 : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) := tendsto_inv_pow_atTop hq
  have h3 : Tendsto (fun n : ℕ ↦ r ^ (3 * n)) atTop (𝓝 0) :=
    tendsto_inv_pow_mul_atTop hq (by norm_num : 3 ≠ 0)
  have h6 : Tendsto (fun n : ℕ ↦ r ^ (6 * n)) atTop (𝓝 0) :=
    tendsto_inv_pow_mul_atTop hq (by norm_num : 6 ≠ 0)
  have ht : Tendsto (fun n : ℕ ↦
      (1 - r ^ n) ^ 3 * (1 - (q : ℝ) * r ^ n) ^ 2 *
          ((1 - (q : ℝ) * r ^ n) + 6 * ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1)) * r ^ n) +
        2 * ((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) + 1) *
          ((1 - r ^ n) ^ 3 * r ^ (3 * n) + ((q : ℝ) - 1) ^ 2 * r ^ (6 * n)))
      atTop (𝓝 1) := by
    have hA : Tendsto (fun n : ℕ ↦ 1 - r ^ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h1
    have hB : Tendsto (fun n : ℕ ↦ 1 - (q : ℝ) * r ^ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
    have hC : Tendsto (fun n : ℕ ↦
        (1 - (q : ℝ) * r ^ n) + 6 * ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1)) * r ^ n)
        atTop (𝓝 1) := by simpa using hB.add (tendsto_const_nhds.mul h1)
    have hD : Tendsto (fun n : ℕ ↦
        (1 - r ^ n) ^ 3 * r ^ (3 * n) + ((q : ℝ) - 1) ^ 2 * r ^ (6 * n)) atTop (𝓝 0) := by
      simpa using ((hA.pow 3).mul h3).add (tendsto_const_nhds.mul h6)
    simpa using (((hA.pow 3).mul (hB.pow 2)).mul hC).add (tendsto_const_nhds.mul hD)
  refine Asymptotics.isEquivalent_of_tendsto_one
    (ht.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩))
  have hreal : (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 2} : ℝ) =
      (q : ℝ) * ((q : ℝ) ^ n - 1) ^ 3 * ((q : ℝ) ^ (n - 1) - 1) ^ 2 /
          (((q : ℝ) - 1) ^ 3 * ((q : ℝ) ^ 2 - 1)) *
          ((1 / 2 : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) + 1) * ((q : ℝ) ^ (n - 1) - 1) +
            3 * ((q : ℝ) - 1)) +
        ((q : ℝ) ^ n - 1) ^ 3 / ((q : ℝ) - 1) ^ 2 + 1 := by
    simpa [q] using congrArg (Rat.cast (K := ℝ)) (natCard_tensorRank3_le_two (F := F) hn)
  have hq0 : (q : ℝ) ≠ 0 := (by linarith); have hqm : (q : ℝ) - 1 ≠ 0 := (by linarith)
  have hqp : (q : ℝ) + 1 ≠ 0 := (by linarith); have hqsq : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hqn : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_add, pow_one, mul_comm]
  have hqm1 : (q : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hq0
  dsimp only [Pi.div_apply]
  rw [hreal, show r ^ n = ((q : ℝ) ^ n)⁻¹ from inv_pow _ n,
    show r ^ (3 * n) = ((q : ℝ) ^ (3 * n))⁻¹ from inv_pow _ _,
    show r ^ (6 * n) = ((q : ℝ) ^ (6 * n))⁻¹ from inv_pow _ _,
    show (q : ℝ) ^ (3 * n) = ((q : ℝ) ^ n) ^ 3 by rw [← pow_mul, mul_comm],
    show (q : ℝ) ^ (6 * n) = ((q : ℝ) ^ n) ^ 6 by rw [← pow_mul, mul_comm], hqn]
  field_simp; ring

/-- **Table 1 (line 1391)**: Dimension bounds for Roth's codes $\mathcal{C}(n, 5, 3; q)$ and
$\mathcal{C}(n, 3, 3; q)$ over $L$ ($n \ge 2$). -/
theorem table1_roth_finrank_ge {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : Module.Basis (Fin n) F L) :
    n ^ 2 - 10 ≤ Module.finrank L (evalRothCode α (rothSupport F n 5)) ∧
      Module.finrank L (evalRothCode α (rothSupport F n 3)) = n ^ 2 - 3 :=
  ⟨le_finrank_evalRothCode_rothSupport_five α,
    by rw [finrank_evalRothCode, (card_rothParityPairs_three hn).2]⟩

/-- **Table 1 matrix form (rank $\le 1$)**: For any family of degree-$n$ extensions $(L_n / F)$
with bases $\alpha_n$, $|\{E \in L_n^{n \times n} \mid \mathrm{trank}_F(E) \le 1\}| \sim
\frac{q^{3n}}{(q - 1)^2}$. -/
theorem roth_rank1_matrix_isEquivalent {F : Type*} [Field F] [Fintype F]
    (L : ℕ → Type*) [∀ n, Field (L n)] [∀ n, Algebra F (L n)]
    (α : ∀ n, [NeZero n] → Module.Basis (Fin n) F (L n)) :
    (fun n : ℕ ↦ (Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
        matrixTensorRank F E ≤ 1} : ℝ)) ~[atTop]
      fun n ↦ (Fintype.card F : ℝ) ^ (3 * n) / ((Fintype.card F : ℝ) - 1) ^ 2 :=
  (roth_rank1_isEquivalent (F := F)).congr_left (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have : NeZero n := ⟨by omega⟩; dsimp only
    rw [← natCard_matrixTensorRank_le_eq (α n) 1]⟩)

/-- **Table 1 matrix form (rank $\le 2$)**: For any family of degree-$n$ extensions $(L_n / F)$
with bases $\alpha_n$, $|\{E \in L_n^{n \times n} \mid \mathrm{trank}_F(E) \le 2\}| \sim
\frac{(q + 1) q^{6n}}{2 (q - 1)^3 (q^2 - 1)}$. -/
theorem roth_rank2_matrix_isEquivalent {F : Type*} [Field F] [Fintype F]
    (L : ℕ → Type*) [∀ n, Field (L n)] [∀ n, Algebra F (L n)]
    (α : ∀ n, [NeZero n] → Module.Basis (Fin n) F (L n)) :
    (fun n : ℕ ↦ (Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
        matrixTensorRank F E ≤ 2} : ℝ)) ~[atTop]
      fun n ↦ ((Fintype.card F : ℝ) + 1) * (Fintype.card F : ℝ) ^ (6 * n) /
        (2 * ((Fintype.card F : ℝ) - 1) ^ 3 * ((Fintype.card F : ℝ) ^ 2 - 1)) :=
  (roth_rank2_isEquivalent (F := F)).congr_left (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have : NeZero n := ⟨by omega⟩; dsimp only
    rw [← natCard_matrixTensorRank_le_eq (α n) 2]⟩)

end Proposition5_3Asymptotics

/-! ### Remark 5.4 Exact Count, Asymptotic, and Erratum (lines 1428–1429) -/

section Remark5_4Counting

private lemma cStar_split_unique {L : Type*} [Field L]
    {n : ℕ} (E₁ E₂ E₁' E₂' : Matrix (Fin n) (Fin n) L)
    (h1 : ∀ i₁ i₂ : Fin n, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → E₁ i₁ i₂ = 0)
    (h2 : ∀ p : Fin n × Fin n, p ∉ exclIndexSet n → E₂ p.1 p.2 = 0)
    (h1' : ∀ i₁ i₂ : Fin n, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → E₁' i₁ i₂ = 0)
    (h2' : ∀ p : Fin n × Fin n, p ∉ exclIndexSet n → E₂' p.1 p.2 = 0)
    (heq : E₁ + E₂ = E₁' + E₂') :
    E₁ = E₁' ∧ E₂ = E₂' := by
  have heqE₁ : E₁ = E₁' := by
    ext i₁ i₂
    by_cases hi : (i₁, i₂) ∈ exclIndexSet n
    · have hrow := (mem_exclIndexSet (i₁, i₂)).mp hi |>.elim Or.inr (fun ⟨h, _⟩ ↦ Or.inl h)
      rw [h1 i₁ i₂ hrow, h1' i₁ i₂ hrow]
    · have hval := congr_fun (congr_fun heq i₁) i₂
      simp only [Matrix.add_apply, h2 (i₁, i₂) hi, h2' (i₁, i₂) hi, add_zero] at hval
      exact hval
  subst heqE₁
  exact ⟨rfl, add_left_cancel heq⟩

/-- **Remark 5.4 exact count (line 1429)**: For $n \ge 4$, finite field $F$ of order $q$, and
$F$-basis $\alpha$ of $L$, the number of errors in `cStarCorrectableErrs n` equals
$$\left(1 + \frac{(q^{n-2} - 1)(q^n - 1)^2}{(q - 1)^2}\right) q^{n(2n - 3)}.$$ -/
theorem natCard_cStarCorrectableErrs_rat {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} (hn : 4 ≤ n) (α : Module.Basis (Fin n) F L) :
    (Nat.card (cStarCorrectableErrs (F := F) (L := L) n) : ℚ) =
      let q : ℚ := Fintype.card F
      (1 + (q ^ (n - 2) - 1) * (q ^ n - 1) ^ 2 / (q - 1) ^ 2) * q ^ (n * (2 * n - 3)) := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  let S1 := {E₁ : Matrix (Fin n) (Fin n) L //
    matrixTensorRank F E₁ ≤ 1 ∧ ∀ i₁ i₂ : Fin n, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → E₁ i₁ i₂ = 0}
  let S2 := {E₂ : Matrix (Fin n) (Fin n) L //
    ∀ p : Fin n × Fin n, p ∉ exclIndexSet n → E₂ p.1 p.2 = 0}
  have hmem_iff : ∀ E : Matrix (Fin n) (Fin n) L,
      E ∈ cStarCorrectableErrs (F := F) (L := L) n ↔
        ∃ E₁ E₂ : Matrix (Fin n) (Fin n) L,
          matrixTensorRank F E₁ ≤ 1 ∧
          (∀ i₁ i₂ : Fin n, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → E₁ i₁ i₂ = 0) ∧
          (∀ p : Fin n × Fin n, p ∉ exclIndexSet n → E₂ p.1 p.2 = 0) ∧
          E = E₁ + E₂ := fun E ↦ by rw [cStarCorrectableErrs_def]; rfl
  have hprod : Nat.card (cStarCorrectableErrs (F := F) (L := L) n) = Nat.card S1 * Nat.card S2 := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun E ↦
          let h := (hmem_iff E.1).mp E.2
          (⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩,
           ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.2.1⟩)
        invFun := fun p ↦
          ⟨p.1.1 + p.2.1, (hmem_iff _).mpr ⟨p.1.1, p.2.1, p.1.2.1, p.1.2.2, p.2.2, rfl⟩⟩
        left_inv := fun E ↦ by
          dsimp only
          set h := (hmem_iff E.1).mp E.2
          exact Subtype.ext (h.choose_spec.choose_spec.2.2.2).symm
        right_inv := fun ⟨⟨E₁, h1⟩, ⟨E₂, h2⟩⟩ ↦ by
          dsimp only
          set h := (hmem_iff (E₁ + E₂)).mp
            ((hmem_iff (E₁ + E₂)).mpr ⟨E₁, E₂, h1.1, h1.2, h2, rfl⟩)
          have hsp := cStar_split_unique h.choose h.choose_spec.choose E₁ E₂
            h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2.1 h1.2 h2
            h.choose_spec.choose_spec.2.2.2.symm
          exact Prod.ext (Subtype.ext hsp.1) (Subtype.ext hsp.2) }
  have hS1_eq : Nat.card S1 = Nat.card {Γ : Tensor3Rect (n - 2) n n F // rectTensorRank Γ ≤ 1} := by
    let phi : Matrix (Fin n) (Fin n) L → Tensor3Rect (n - 2) n n F := fun E₁ k i₂ i₃ ↦
      α.repr (E₁ ⟨k.1, by omega⟩ i₂) i₃
    let psi : Tensor3Rect (n - 2) n n F → Matrix (Fin n) (Fin n) L := fun Γ ↦
      Matrix.of fun i₁ i₂ ↦ if h : i₁.1 < n - 2 then ∑ i₃ : Fin n, Γ ⟨i₁.1, h⟩ i₂ i₃ • α i₃ else 0
    have hpsi_rows : ∀ Γ i₁ i₂, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → psi Γ i₁ i₂ = 0 := fun Γ i₁ i₂ hi ↦
      by simp only [psi, Matrix.of_apply]; split_ifs with h <;> [omega; rfl]
    have hpsi_rk : ∀ Γ : Tensor3Rect (n - 2) n n F,
        rectTensorRank Γ ≤ 1 → matrixTensorRank F (psi Γ) ≤ 1 := by
      intro Γ hΓ
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hΓ with h0 | h1
      · have hΓ0 : Γ = 0 := (rectTensorRank_eq_zero_iff Γ).mp h0
        have hM0 : psi Γ = 0 := by ext i₁ i₂; simp [psi, hΓ0]
        rw [hM0, matrixTensorRank_zero]; exact Nat.zero_le 1
      · obtain ⟨a, b, c, _, _, _, rfl⟩ := (rectTensorRank_eq_one_iff Γ).mp h1
        refine matrixTensorRank_le_of_hasMatrixTensorRankLe
          ⟨fun _ i₁ ↦ if h : i₁.1 < n - 2 then a ⟨i₁.1, h⟩ else 0,
           fun _ i₂ ↦ b i₂, fun _ ↦ ∑ i₃ : Fin n, c i₃ • α i₃, ?_⟩
        ext i₁ i₂
        simp only [psi, Matrix.of_apply, Matrix.sum_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, scaleBaseMatrix_apply, outerMatrix_apply]
        by_cases hlt : i₁.1 < n - 2
        · simp only [hlt, ↓reduceDIte, elementaryRectTensor_apply, Finset.smul_sum, smul_smul]
        · simp [hlt]
    have hphi_rk : ∀ E₁ : Matrix (Fin n) (Fin n) L, matrixTensorRank F E₁ ≤ 1 →
        (∀ i₁ i₂ : Fin n, (i₁.1 = n - 2 ∨ i₁.1 = n - 1) → E₁ i₁ i₂ = 0) →
        rectTensorRank (phi E₁) ≤ 1 := by
      intro E₁ hE1 _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hE1 with h0 | h1
      · have hE0 : E₁ = 0 := (matrixTensorRank_eq_zero_iff E₁).mp h0
        have hG0 : phi E₁ = 0 := by ext k i₂ i₃; simp [phi, hE0]
        rw [hG0, rectTensorRank_zero]; exact Nat.zero_le 1
      · obtain ⟨a, b, γ, hdec⟩ := h1 ▸ hasMatrixTensorRankLe_matrixTensorRank E₁
        refine rectTensorRank_le_of_hasRectTensorRankLe ((hasRectTensorRankLe_iff _ _).mpr
          ⟨fun _ k ↦ a 0 ⟨k.1, by omega⟩, fun _ ↦ b 0, fun _ ↦ α.repr (γ 0), ?_⟩)
        ext k i₂ i₃
        have hE := congr_fun (congr_fun hdec ⟨k.1, by omega⟩) i₂
        simp only [Matrix.sum_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, scaleBaseMatrix_apply, outerMatrix_apply] at hE
        simp only [phi, hE, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, elementaryRectTensor_apply]
    refine Nat.card_congr
      { toFun := fun E₁ ↦ ⟨phi E₁.1, hphi_rk E₁.1 E₁.2.1 E₁.2.2⟩
        invFun := fun Γ ↦ ⟨psi Γ.1, hpsi_rk Γ.1 Γ.2, hpsi_rows Γ.1⟩
        left_inv := fun E₁ ↦ Subtype.ext (by
          ext i₁ i₂
          simp only [psi, phi, Matrix.of_apply]
          by_cases hlt : i₁.1 < n - 2
          · simp only [hlt, ↓reduceDIte]; exact α.sum_repr (E₁.1 i₁ i₂)
          · simp only [hlt, ↓reduceDIte]; exact (E₁.2.2 i₁ i₂ (by omega)).symm)
        right_inv := fun Γ ↦ Subtype.ext (by
          ext k i₂ i₃
          simp only [phi, psi, Matrix.of_apply, k.2, ↓reduceDIte]
          rw [map_sum, Finset.sum_apply']
          simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
            Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]) }
  have hS1_rat : (Nat.card S1 : ℚ) =
      1 + ((Fintype.card F : ℚ) ^ (n - 2) - 1) * ((Fintype.card F : ℚ) ^ n - 1) ^ 2 /
        ((Fintype.card F : ℚ) - 1) ^ 2 := by
    rw [hS1_eq]
    have hpart : Nat.card {Γ : Tensor3Rect (n - 2) n n F // rectTensorRank Γ ≤ 1} =
        Nat.card {Γ : Tensor3Rect (n - 2) n n F // rectTensorRank Γ = 0} +
        Nat.card {Γ : Tensor3Rect (n - 2) n n F // rectTensorRank Γ = 1} := by
      have heq : Nat.card {Γ : Tensor3Rect (n - 2) n n F // rectTensorRank Γ ≤ 1} =
          Nat.card {Γ : Tensor3Rect (n - 2) n n F // rectTensorRank Γ = 0 ∨ rectTensorRank Γ = 1} :=
        Nat.card_congr
          { toFun := fun Γ ↦ ⟨Γ.1, Nat.le_one_iff_eq_zero_or_eq_one.mp Γ.2⟩
            invFun := fun Γ ↦ ⟨Γ.1, by rcases Γ.2 with h | h <;> omega⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact heq.trans (natCard_subtype_or _ _ fun _ ⟨h0, h1⟩ ↦ by omega)
    have h0_eq : Nat.card {Γ : Tensor3Rect (n - 2) n n F // rectTensorRank Γ = 0} = 1 := by
      rw [Nat.card_congr
        { toFun := fun _ ↦ (0 : Fin 1), invFun := fun _ ↦ ⟨0, rectTensorRank_zero⟩
          left_inv := fun Γ ↦ Subtype.ext ((rectTensorRank_eq_zero_iff Γ.1).mp Γ.2).symm
          right_inv := fun i ↦ Fin.ext (by omega) }, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hpart, h0_eq, Nat.cast_add, Nat.cast_one, natCard_rectTensorRank_eq_one_rat (n - 2) n n]
    ring
  have hS2_eq : Nat.card S2 = Fintype.card F ^ (n * (2 * n - 3)) := by
    have heq : Nat.card S2 = Nat.card (exclIndexSet n → L) :=
      Nat.card_congr
        { toFun := fun E p ↦ E.1 p.1.1 p.1.2
          invFun := fun y ↦ ⟨Matrix.of fun i₁ i₂ ↦
            if h : (i₁, i₂) ∈ exclIndexSet n then y ⟨(i₁, i₂), h⟩ else 0,
            fun p hp ↦ by
              simp only [Matrix.of_apply]
              split_ifs with h <;> [exact absurd (by simpa using h) hp; rfl]⟩
          left_inv := fun E ↦ Subtype.ext (by
            ext i₁ i₂; simp only [Matrix.of_apply]
            split_ifs with h <;> [rfl; exact (E.2 (i₁, i₂) h).symm])
          right_inv := fun y ↦ funext fun ⟨⟨i₁, i₂⟩, hi⟩ ↦ by
            simp only [Matrix.of_apply]; split_ifs; rfl }
    rw [heq, Nat.card_fun, Module.natCard_eq_pow_finrank (K := F) (V := L),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, card_exclIndexSet hn,
      Module.finrank_eq_card_basis α, Fintype.card_fin, ← pow_mul]
  rw [hprod, Nat.cast_mul, hS1_rat, hS2_eq, Nat.cast_pow]

/-- Real-valued exact cardinality sequence from Remark 5.4 (line 1429). -/
noncomputable def cStarCountSeq (q n : ℕ) : ℝ :=
  (1 + ((q : ℝ) ^ (n - 2) - 1) * ((q : ℝ) ^ n - 1) ^ 2 / ((q : ℝ) - 1) ^ 2) *
    (q : ℝ) ^ (n * (2 * n - 3))

theorem cStarCountSeq_def (q n : ℕ) : cStarCountSeq q n =
    (1 + ((q : ℝ) ^ (n - 2) - 1) * ((q : ℝ) ^ n - 1) ^ 2 / ((q : ℝ) - 1) ^ 2) *
      (q : ℝ) ^ (n * (2 * n - 3)) := by rfl

/-- **Remark 5.4 asymptotic (line 1429)**: For fixed $q \ge 2$,
$$\left(1 + \frac{(q^{n-2}-1)(q^n-1)^2}{(q-1)^2}\right) q^{n(2n-3)}
\sim_{n \to \infty} \frac{q^{2n^2 - 2}}{(q - 1)^2}.$$ -/
theorem cStarCountSeq_isEquivalent {q : ℕ} (hq : 2 ≤ q) :
    cStarCountSeq q ~[atTop] fun n ↦ (q : ℝ) ^ (2 * n ^ 2 - 2) / ((q : ℝ) - 1) ^ 2 := by
  let r : ℝ := (q : ℝ)⁻¹
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) := tendsto_inv_pow_atTop hq
  have h2 : Tendsto (fun n : ℕ ↦ r ^ (n - 2)) atTop (𝓝 0) :=
    h1.comp (tendsto_sub_atTop_nat 2)
  have h3 : Tendsto (fun n : ℕ ↦ r ^ (3 * n - 2)) atTop (𝓝 0) :=
    h1.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
  have ht : Tendsto (fun n : ℕ ↦
      (1 - r ^ (n - 2)) * (1 - r ^ n) ^ 2 + ((q : ℝ) - 1) ^ 2 * r ^ (3 * n - 2))
      atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow, mul_one, mul_zero, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h2).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2)).add
        ((tendsto_const_nhds (x := ((q : ℝ) - 1) ^ 2)).mul h3)
  refine Asymptotics.isEquivalent_of_tendsto_one
    (ht.congr' (eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩))
  have hq0 : (q : ℝ) ≠ 0 := (by linarith); have hqm : (q : ℝ) - 1 ≠ 0 := by linarith
  have hexp : n * (2 * n - 3) + (3 * n - 2) = 2 * n ^ 2 - 2 := by
    have : 2 ≤ 2 * n ^ 2 := by rw [sq]; nlinarith
    zify [show 3 ≤ 2 * n by omega, show 2 ≤ 3 * n by omega, this]; ring
  have hq3n2 : (q : ℝ) ^ (3 * n - 2) = (q : ℝ) ^ (n - 2) * ((q : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_add, show n - 2 + n * 2 = 3 * n - 2 by omega]
  have hexp2 : (q : ℝ) ^ (2 * n ^ 2 - 2) =
      (q : ℝ) ^ (n * (2 * n - 3)) * ((q : ℝ) ^ (n - 2) * ((q : ℝ) ^ n) ^ 2) := by
    rw [← hq3n2, ← pow_add, hexp]
  have hq2m : (q : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ hq0
  have hqn0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero _ hq0
  have hqn2 : (q : ℝ) ^ (n * (2 * n - 3)) ≠ 0 := pow_ne_zero _ hq0
  dsimp only [Pi.div_apply]
  rw [cStarCountSeq_def, hexp2, show r ^ n = ((q : ℝ) ^ n)⁻¹ from inv_pow _ n,
    show r ^ (n - 2) = ((q : ℝ) ^ (n - 2))⁻¹ from inv_pow _ _,
    show r ^ (3 * n - 2) = ((q : ℝ) ^ (3 * n - 2))⁻¹ from inv_pow _ _, hq3n2]
  field_simp; ring

/-- **Erratum in Remark 5.4 (line 1429)**: Replacing $(q^{n-2}-1)(q^n-1)^2$ by $q^{3n-2}$
overestimates the finite-$n$ error count: for $q = 2$ and $n = 4$,
`Nat.card (cStarCorrectableErrs 4) = 676 * 2 ^ 20 < 2 ^ 30 = 2 ^ (2 * 4 ^ 2 - 2) / (2 - 1) ^ 2`. -/
theorem remark5_4_count_counterexample {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] (hq : Fintype.card F = 2) (α : Module.Basis (Fin 4) F L) :
    (Nat.card (cStarCorrectableErrs (F := F) (L := L) 4) : ℚ) = 676 * (2 : ℚ) ^ 20 ∧
      (Nat.card (cStarCorrectableErrs (F := F) (L := L) 4) : ℚ) <
        (2 : ℚ) ^ (2 * 4 ^ 2 - 2) / ((2 : ℚ) - 1) ^ 2 := by
  have h := natCard_cStarCorrectableErrs_rat (F := F) (L := L) (n := 4) le_rfl α
  rw [hq] at h; exact ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩

/-- **Remark 5.4 (lines 1410–1411, 1427)**: For $n \ge 4$, $\mathcal{C}^\star$ and
$\mathcal{C}_\alpha(\llbracket 0, n - 1 \rrbracket \times \llbracket 0, n - 3 \rrbracket)$
have the same dimension $n^2 - 2n = n(n - 2)$, hence the same redundancy. -/
theorem finrank_subcodeCStar_eq_rect {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : 4 ≤ n) (α : Module.Basis (Fin n) F L) :
    Module.finrank L (subcodeCStar α) =
      Module.finrank L (evalRothCode α (finIic (n - 1) ×ˢ finIic (n - 3))) := by
  rw [finrank_subcodeCStar hn α, finrank_evalRothCode_rect_sub_three (by omega) α]
  zify [show 2 ≤ n by omega, show 2 * n ≤ n ^ 2 by rw [sq]; nlinarith]; ring

/-- **Remark 5.4 (lines 1410–1411, valid regime $q \ge 3$)**: For $q \ge 3$, the error-count
lower bound for $\mathcal{C}^\star$ strictly dominates $T_n^{(1)}$ asymptotically:
`t1Seq q =o[atTop] cStarCountSeq q`. -/
theorem t1Seq_isLittleO_cStarCountSeq {q : ℕ} (hq : 3 ≤ q) :
    t1Seq q =o[atTop] cStarCountSeq q := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := (by linarith); have hqm_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let u : ℕ → ℝ := fun n ↦ (q : ℝ) ^ (2 * n ^ 2) / ((q : ℝ) - 1) ^ n
  let v : ℕ → ℝ := fun n ↦ (q : ℝ) ^ (2 * n ^ 2 - 2) / ((q : ℝ) - 1) ^ 2
  have huv : u =o[atTop] v := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hq1_pos : (0 : ℝ) < ((q : ℝ) - 1)⁻¹ := inv_pos.mpr hqm_pos
    have hq1_lt : ((q : ℝ) - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have htend : Tendsto (fun n : ℕ ↦ (q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2 *
        (((q : ℝ) - 1)⁻¹) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq1_pos.le hq1_lt)
    refine ((htend.eventually (gt_mem_nhds hc)).and (eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)).mono
      fun n ⟨hlt, hn⟩ ↦ ?_
    have hv_pos : 0 < v n := div_pos (pow_pos hq_pos _) (sq_pos_of_pos hqm_pos)
    have hu_nn : 0 ≤ u n := div_nonneg (pow_nonneg hq_pos.le _) (pow_nonneg hqm_pos.le _)
    have hexp : (q : ℝ) ^ (2 * n ^ 2) = (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * n ^ 2 - 2) := by
      have h2 : 2 ≤ 2 * n ^ 2 := by rw [sq]; nlinarith
      rw [← pow_add, Nat.add_sub_cancel' h2]
    have hratio : u n = ((q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2 * (((q : ℝ) - 1)⁻¹) ^ n) * v n := by
      dsimp only [u, v]
      rw [hexp, inv_pow]
      have : (q : ℝ) ^ (2 * n ^ 2 - 2) ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have : ((q : ℝ) - 1) ^ n ≠ 0 := pow_ne_zero _ hqm_pos.ne'
      have : ((q : ℝ) - 1) ≠ 0 := hqm_pos.ne'; field_simp
    rw [Real.norm_of_nonneg hu_nn, Real.norm_of_nonneg hv_pos.le, hratio]
    exact mul_le_mul_of_nonneg_right hlt.le hv_pos.le
  exact ((t1Seq_isEquivalent (by omega)).isBigO.trans_isLittleO huv).trans_isBigO
    (cStarCountSeq_isEquivalent (by omega)).symm.isBigO

/-- **Erratum in Remark 5.4 (lines 1410–1411, failure at $q = 2$)**: Over $\mathbb{F}_2$, the
subcode $\mathcal{C}^\star$ lower bound satisfies `cStarCountSeq 2 ~[atTop] (1 / 4) * t1Seq 2`
rather than asymptotically dominating $T_n^{(1)}$: `cStarCountSeq 2 n < t1Seq 2 n` at $n = 4$ and
eventually as $n \to \infty$, and `¬ (t1Seq 2 =o[atTop] cStarCountSeq 2)`. -/
theorem remark5_4_q2_asymptotic_counterexample :
    cStarCountSeq 2 ~[atTop] (fun n ↦ (1 / 4 : ℝ) * t1Seq 2 n) ∧
      cStarCountSeq 2 4 < t1Seq 2 4 ∧
      (∀ᶠ n in atTop, cStarCountSeq 2 n < t1Seq 2 n) ∧
      ¬ (t1Seq 2 =o[atTop] cStarCountSeq 2) := by
  have ht1 : t1Seq 2 ~[atTop] fun n ↦ (2 : ℝ) ^ (2 * n ^ 2) :=
    (t1Seq_isEquivalent (by decide)).congr_right (Eventually.of_forall fun n ↦ by norm_num)
  have hcStar : cStarCountSeq 2 ~[atTop] fun n ↦ (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * n ^ 2) := by
    refine (cStarCountSeq_isEquivalent (by decide)).congr_right
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have h2 : 2 ≤ 2 * n ^ 2 := by rw [sq]; nlinarith
    have hpow : (2 : ℝ) ^ (2 * n ^ 2) = 4 * (2 : ℝ) ^ (2 * n ^ 2 - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' h2]
    norm_num; linarith
  have heq : cStarCountSeq 2 ~[atTop] fun n ↦ (1 / 4 : ℝ) * t1Seq 2 n :=
    hcStar.trans ((Asymptotics.IsEquivalent.refl (u := fun _ ↦ (1 / 4 : ℝ))).mul ht1.symm)
  have h4 : cStarCountSeq 2 4 < t1Seq 2 4 := by norm_num [cStarCountSeq_def, t1Seq_def, snSeq_def]
  have hev : ∀ᶠ n in atTop, cStarCountSeq 2 n < t1Seq 2 n := by
    refine (Asymptotics.isLittleO_iff.mp heq (by norm_num : (0 : ℝ) < 1 / 2)).mono fun n hn ↦ ?_
    have ht1_pos : 0 < t1Seq 2 n := by rw [t1Seq_def, snSeq_def]; positivity
    have hdiff : cStarCountSeq 2 n - (1 / 4 : ℝ) * t1Seq 2 n ≤
        (1 / 2 : ℝ) * ((1 / 4 : ℝ) * t1Seq 2 n) := by
      have h1 := le_abs_self (cStarCountSeq 2 n - (1 / 4 : ℝ) * t1Seq 2 n)
      rw [← Real.norm_eq_abs] at h1
      have hn' := hn.trans_eq
        (congrArg ((1 / 2 : ℝ) * ·) (Real.norm_of_nonneg (by positivity)))
      exact h1.trans hn'
    linarith
  refine ⟨heq, h4, hev, fun ho ↦ ?_⟩
  obtain ⟨n, hn1, hn2⟩ :=
    (hev.and (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1))).exists
  have ht_pos : 0 ≤ t1Seq 2 n := by rw [t1Seq_def, snSeq_def]; positivity
  have hc_pos : 0 ≤ cStarCountSeq 2 n := by
    rw [cStarCountSeq_def]
    have hsub : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 2) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact mul_nonneg (add_nonneg zero_le_one (div_nonneg
      (mul_nonneg hsub (sq_nonneg _)) (by norm_num))) (by positivity)
  rw [Real.norm_of_nonneg ht_pos, Real.norm_of_nonneg hc_pos, one_mul] at hn2; linarith

end Remark5_4Counting

/-! ### Subsection 5.4: Corollary 5.7, Proposition 5.9, Remark 5.10, and Interleaving -/

section Corollary5_6AndEq15

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Corollary 5.7, first part (line 1465)**: For $\mu \in \llbracket 0, n - 1 \rrbracket$,
$d_{\mathrm{trank}}(\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2)) \ge n - \mu$. -/
theorem cor5_6_minTensorRankDist [Fintype F] {n μ : ℕ} [NeZero n] (hμ : μ < n)
    (α : Module.Basis (Fin n) F L) :
    n - μ ≤ minTensorRankDist F (evalRothCode α (finIic μ ×ˢ finIic μ)) := by
  have hS : (finIic (n := n) μ ×ˢ finIic (n := n) μ).Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨(mem_finIic μ 0).mpr (Nat.zero_le _),
      (mem_finIic μ 0).mpr (Nat.zero_le _)⟩⟩
  have h := le_minTensorRankDist_evalRothCode α (finIic μ ×ˢ finIic μ) hS
  rwa [maxProj1_finIic_prod hμ μ, maxProj2_finIic_prod μ hμ, max_self] at h

private lemma exists_evalBilinear_of_mem_evalRothCode [Fintype F] {n μ : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {C : Matrix (Fin n) (Fin n) L}
    (hC : C ∈ evalRothCode α (finIic (n := n) μ ×ˢ finIic (n := n) μ)) :
    ∃ f : BilinearizedPoly L,
      f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ) ∧
      C = Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂) := by
  rw [evalRothCode_def, Submodule.mem_map] at hC
  obtain ⟨q, hq, hqC⟩ := hC
  change quotEvalEquiv α q = C at hqC
  let f : BilinearizedPoly L := ∑ p ∈ quotSupp q,
    Finsupp.single (p.1.1, p.2.1) ((quotBasis L n).repr q p)
  have hf_supp : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ) := fun s hs ↦ by
    have hq_supp := (mem_polyRothCode _ q).mp hq
    have hs' : s ∈ (quotSupp q).image (fun p : Fin n × Fin n ↦ (p.1.1, p.2.1)) := by
      by_contra hnot
      apply Finsupp.mem_support_iff.mp hs
      dsimp only [f]; rw [Finset.sum_apply']
      exact Finset.sum_eq_zero fun p hp ↦ by
        rw [Finsupp.single_apply, ite_eq_right_iff]
        exact fun hEq ↦ False.elim (hnot (Finset.mem_image.mpr ⟨p, hp, hEq⟩))
    rcases Finset.mem_image.mp hs' with ⟨p, hp, rfl⟩
    exact (mem_embedNat _ _).mpr ⟨p, hq_supp hp, rfl⟩
  have hq_eq : q = Submodule.Quotient.mk f := by
    conv_lhs => rw [← (quotBasis L n).sum_repr q]
    change _ = (subspaceUXY L n).mkQ f; dsimp only [f]; rw [map_sum]; symm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ by
      rw [Finsupp.notMem_support_iff.mp hp, Finsupp.single_zero, map_zero])]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change Submodule.Quotient.mk (Finsupp.single (p.1.1, p.2.1) ((quotBasis L n).repr q p)) = _
    conv_rhs =>
      rw [quotBasis_apply, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨f, hf_supp, ?_⟩
  ext i₁ i₂; dsimp only [Matrix.of_apply]; rw [← hqC, hq_eq, quotEvalEquiv_mk_apply]

/-- **Corollary 5.7, decoding part (lines 1465–1466)**: For $\mu < n$, any codeword $C \in
\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2)$, and any error $E$ with
$\mathrm{trank}_F(E) \le \lfloor \frac{n - \mu - 1}{2} \rfloor$, Algorithms 1, 1', 2, and
(when $\mu + 1 < n$) Algorithm 4 all recover $C$. -/
theorem cor5_6_decoders [Fintype F] {n μ : ℕ} [NeZero n] (hμ : μ < n)
    (α : Module.Basis (Fin n) F L) {C E : Matrix (Fin n) (Fin n) L}
    (hC : C ∈ evalRothCode α (finIic μ ×ˢ finIic μ))
    (hE : matrixTensorRank F E ≤ (n - μ - 1) / 2) :
    alg1ColDec α (finIic μ ×ˢ finIic μ) (C + E) = C ∧
      alg1RowDec α (finIic μ ×ˢ finIic μ) (C + E) = C ∧
      alg2TwoWayDec α μ μ (C + E) = C ∧
      (μ + 1 < n → algRadicalDec F α μ (C + E) = some C) := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  refine ⟨alg1ColDec_eq_of_max_vecRankWeight_le_product α hμ hC fun i₂ ↦
      (vecRankWeight_col_le_matrixTensorRank E i₂).trans hE,
    alg1RowDec_eq_of_max_vecRankWeight_le_product α μ hμ hC fun i₁ ↦
      (vecRankWeight_row_le_matrixTensorRank E i₁).trans hE,
    (mem_correctableErrsAlg2 α μ μ E).mp
      (correctableErrsAlg1_subset_correctableErrsAlg2 α μ μ
        ((mem_correctableErrsAlg1 α μ μ E).mpr fun _ hC' ↦
          alg1ColDec_eq_of_max_vecRankWeight_le_product α hμ hC' fun i₂ ↦
            (vecRankWeight_col_le_matrixTensorRank E i₂).trans hE)) C hC,
    fun hμ1 ↦ ?_⟩
  obtain ⟨f, hf, hCf⟩ := exists_evalBilinear_of_mem_evalRothCode α hC
  have hsum : sumSliceWeight F E ≤ n - μ - 1 := by
    rw [sumSliceWeight_def]
    have hfw := (fibreWeight3_le_matrixTensorRank E).trans hE
    have hss := (sliceWeight1_le_matrixTensorRank E).trans hE; omega
  rw [hCf]; exact algRadicalDec_eq_some hμ1 α hf hsum

private lemma finrank_prefixSpan {n t : ℕ} (ht : t ≤ n) (α : Module.Basis (Fin n) F L) :
    Module.finrank F (Submodule.span F
      (Set.range fun k : Fin t ↦ α ⟨k.1, lt_of_lt_of_le k.2 ht⟩)) = t :=
  (finrank_span_eq_card (α.linearIndependent.comp (fun k : Fin t ↦ ⟨k.1, lt_of_lt_of_le k.2 ht⟩)
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))).trans (Fintype.card_fin t)

/-- **Proposition 5.9, Equation (18) (line 1479, repaired condition $R \le n$)**: For any
$R \le n$ and $F$-basis $\alpha$ of $L$,
$$\left|\left\{E \in L^{n \times n} \;\middle|\; w_{\mathrm{ss}_1}(E) \le R,\;
w_{\mathrm{ss}_2}(E) \le n,\; w_{\mathrm{fs}_3}(E) \le R\right\}\right| \ge q^{n R^2}.$$ -/
theorem prop5_8_eq15 [Fintype F] {n R : ℕ} (hRn : R ≤ n) (α : Module.Basis (Fin n) F L) :
    Fintype.card F ^ (n * R ^ 2) ≤
      Nat.card {E : Matrix (Fin n) (Fin n) L //
        sliceWeight1 F E ≤ R ∧ sliceWeight2 F E ≤ n ∧ fibreWeight3 F E ≤ R} := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have _ : Finite L := Module.finite_of_finite F
  let W : Submodule F L :=
    Submodule.span F (Set.range fun k : Fin R ↦ α ⟨k.1, lt_of_lt_of_le k.2 hRn⟩)
  have hW_dim : Module.finrank F W = R := finrank_prefixSpan hRn α
  let mkM : (Fin R × Fin n → W) →
      {E : Matrix (Fin n) (Fin n) L //
        sliceWeight1 F E ≤ R ∧ sliceWeight2 F E ≤ n ∧ fibreWeight3 F E ≤ R} := fun f ↦
    let M : Matrix (Fin n) (Fin n) L := Matrix.of fun i₁ i₂ ↦
      if h : i₁.1 < R then (f (⟨i₁.1, h⟩, i₂) : L) else 0
    have hs1 : sliceWeight1 F M ≤ R := by
      rw [sliceWeight1_def, rowSpanSubmodule_def]
      let g : Fin R → (Fin n → L) := fun k ↦ M ⟨k.1, lt_of_lt_of_le k.2 hRn⟩
      have hsub : Submodule.span F (Set.range fun i₁ : Fin n ↦ M i₁) ≤
          Submodule.span F (Set.range g) := by
        rw [Submodule.span_le]; rintro _ ⟨i₁, rfl⟩
        by_cases h : i₁.1 < R
        · exact Submodule.subset_span ⟨⟨i₁.1, h⟩, rfl⟩
        · have hz : M i₁ = 0 := by ext i₂; simp [M, h]
          change M i₁ ∈ Submodule.span F (Set.range g); rw [hz]; exact Submodule.zero_mem _
      have _ : Module.Finite F (Submodule.span F (Set.range g)) :=
        Module.Finite.span_of_finite F (Set.finite_range g)
      exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (Set.range g)).trans
        (by rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp)))
    have hs2 : sliceWeight2 F M ≤ n := by
      rw [sliceWeight2_def, colSpanSubmodule_def]
      have _ : Module.Finite F (Submodule.span F (Set.range fun i₂ : Fin n ↦ fun i₁ ↦ M i₁ i₂)) :=
        Module.Finite.span_of_finite F (Set.finite_range _)
      exact (finrank_span_le_card (Set.range fun i₂ : Fin n ↦ fun i₁ ↦ M i₁ i₂)).trans
        (by rw [Set.toFinset_range]; exact le_trans Finset.card_image_le (by simp))
    have hfw : fibreWeight3 F M ≤ R := by
      rw [fibreWeight3_def]
      refine (Submodule.finrank_mono ?_).trans_eq hW_dim
      rw [entrySpan_def, Submodule.span_le]; rintro _ ⟨⟨i₁, i₂⟩, rfl⟩
      dsimp only [M, Matrix.of_apply]; split_ifs with h
      · exact (f (⟨i₁.1, h⟩, i₂)).2
      · exact W.zero_mem
    ⟨M, hs1, hs2, hfw⟩
  have hmkM_inj : Function.Injective mkM := fun f g hfg ↦ by
    ext ⟨k, i₂⟩
    simpa [mkM, k.2] using
      congr_fun (congr_fun (congrArg Subtype.val hfg) ⟨k.1, lt_of_lt_of_le k.2 hRn⟩) i₂
  have _ : Finite W := Subtype.finite
  have _ : Finite {E : Matrix (Fin n) (Fin n) L //
      sliceWeight1 F E ≤ R ∧ sliceWeight2 F E ≤ n ∧ fibreWeight3 F E ≤ R} := Subtype.finite
  have hle := Nat.card_le_card_of_injective mkM hmkM_inj
  have hdom : Nat.card (Fin R × Fin n → W) = Fintype.card F ^ (n * R ^ 2) := by
    rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := F) (V := W), hW_dim,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, show R * (R * n) = n * R ^ 2 by ring]
  rwa [hdom] at hle

end Corollary5_6AndEq15

section Prop5_8Asymptotics

/-- **Erratum in Proposition 5.9 (lines 1477–1480)**: (1) When $n \in \{2, 3, 4\}$ and $R \ge 2$,
$\lceil n - 1 - 2R \rceil < 0$, so no non-negative integer $\mu$ satisfies $\mu = n - 1 - 2R$;
(2) when $1 \le n < R$, $q^{n R^2} > |L^{n \times n}|$, contradicting Equation (18). -/
theorem prop5_8_counterexample :
    (∀ {n R : ℕ}, (n = 2 ∨ n = 3 ∨ n = 4) → 2 ≤ R →
      ¬ ∃ μ : ℕ, (μ : ℤ) = (n : ℤ) - 1 - 2 * (R : ℤ)) ∧
    (∀ {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {n R : ℕ},
      1 ≤ n → n < R → Module.finrank F L = n →
      Nat.card (Matrix (Fin n) (Fin n) L) < Fintype.card F ^ (n * R ^ 2)) := by
  refine ⟨fun {n R} hn hR ⟨μ, hμ⟩ ↦ by rcases hn with rfl | rfl | rfl <;> omega, ?_⟩
  intro F L _ _ _ _ n R hn hRn hdim
  have _ : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  have hcard : Nat.card (Matrix (Fin n) (Fin n) L) = Fintype.card F ^ (n ^ 3) := by
    rw [Nat.card_congr (Equiv.refl _), Module.natCard_eq_pow_finrank (K := F),
      Module.finrank_matrix, Fintype.card_fin, hdim, Nat.card_eq_fintype_card,
      show n * n * n = n ^ 3 by ring]
  rw [hcard]
  have hlt : n ^ 3 < n * R ^ 2 := by
    rw [show n ^ 3 = n * n ^ 2 by ring]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hRn (by norm_num)) hn
  exact Nat.pow_lt_pow_right Fintype.one_lt_card hlt

/-- **Proposition 5.9 (Equation (19), lines 1481–1519)**: For any family of degree-$n$ field
extensions $(L_n / F)$ with bases $\alpha_n$ and integer sequences $R_n, \mu_n$ satisfying
$R_n \ge \frac{3 + \sqrt{13}}{2}$ and $\mu_n = n - 1 - 2 R_n$ eventually as $n \to \infty$,
the number $\nu_n$ of errors of tensor-rank $> R_n$ corrected on all codewords of
$\mathcal{C}_{\alpha_n}(\llbracket 0, \mu_n \rrbracket^2)$ by Algorithm 4 satisfies
$\nu_n = \Omega(q^{n R_n^2})$. -/
theorem prop5_8_bigOmega {F : Type*} [Field F] [Fintype F]
    (L : ℕ → Type*) [∀ n, Field (L n)] [∀ n, Algebra F (L n)]
    (α : ∀ n, [NeZero n] → Module.Basis (Fin n) F (L n))
    (R μ : ℕ → ℕ)
    (hR_quad : ∀ᶠ n in atTop, (3 + Real.sqrt 13) / 2 ≤ (R n : ℝ))
    (hμ : ∀ᶠ n in atTop, (μ n : ℤ) = (n : ℤ) - 1 - 2 * (R n : ℤ)) :
    let ν : ℕ → ℕ := fun n ↦
      if h : 0 < n then
        have : NeZero n := ⟨h.ne'⟩
        Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
          R n < matrixTensorRank F E ∧
            ∀ C ∈ evalRothCode (α n) (finIic (μ n) ×ˢ finIic (μ n)),
              algRadicalDec F (α n) (μ n) (C + E) = some C}
      else 0
    (fun n ↦ (Fintype.card F : ℝ) ^ (n * (R n) ^ 2)) =O[atTop] (fun n ↦ (ν n : ℝ)) ∧
      ∃ C > 0, ∀ᶠ n in atTop, C * (Fintype.card F : ℝ) ^ (n * (R n) ^ 2) ≤ (ν n : ℝ) := by
  intro ν
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card; have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hR4 : ∀ᶠ n in atTop, 4 ≤ R n := hR_quad.mono fun n hn ↦ by
    by_contra hlt
    have hR3 : (R n : ℝ) ≤ 3 := by exact_mod_cast (show R n ≤ 3 by omega)
    have hsqrt : (3 : ℝ) < Real.sqrt 13 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hbound : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) * (q : ℝ) ^ (n * (R n) ^ 2) ≤ (ν n : ℝ) := by
    have hev : ∀ᶠ n in atTop, 4 ≤ R n ∧ (μ n : ℤ) = (n : ℤ) - 1 - 2 * (R n : ℤ) ∧ 2 ≤ n :=
      ((hR4.and hμ).and (eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩)).mono
        fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
    refine hev.mono fun n ⟨hRn, hμn, hn2⟩ ↦ ?_
    have hn0 : 0 < n := by omega
    have : NeZero n := ⟨hn0.ne'⟩
    have _ : FiniteDimensional F (L n) := Module.Finite.of_basis (α n)
    have _ : Finite (L n) := Module.finite_of_finite F
    have hcov : ∀ E : Matrix (Fin n) (Fin n) (L n),
        (sliceWeight1 F E ≤ R n ∧ sliceWeight2 F E ≤ n ∧ fibreWeight3 F E ≤ R n) →
        (R n < matrixTensorRank F E ∧
          ∀ C ∈ evalRothCode (α n) (finIic (μ n) ×ˢ finIic (μ n)),
            algRadicalDec F (α n) (μ n) (C + E) = some C) ∨
        matrixTensorRank F E ≤ R n := fun E hE ↦ by
      rcases lt_or_ge (R n) (matrixTensorRank F E) with hlt | hle
      · refine Or.inl ⟨hlt, fun C hC ↦ ?_⟩
        obtain ⟨f, hf, hCf⟩ := exists_evalBilinear_of_mem_evalRothCode (α n) hC
        have hsum : sumSliceWeight F E ≤ n - μ n - 1 := by
          rw [sumSliceWeight_def]
          have hmin := (min_le_left (sliceWeight1 F E) (sliceWeight2 F E)).trans hE.1; omega
        rw [hCf]; exact algRadicalDec_eq_some (by omega) (α n) hf hsum
      · exact Or.inr hle
    have hnat_le := natCard_subtype_le_add _ _ _ hcov
    have hEq15 : (q : ℝ) ^ (n * (R n) ^ 2) ≤
        (Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
          sliceWeight1 F E ≤ R n ∧ sliceWeight2 F E ≤ n ∧ fibreWeight3 F E ≤ R n} : ℝ) := by
      exact_mod_cast prop5_8_eq15 (by omega : R n ≤ n) (α n)
    have hqn : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith)
    have hB_pow : (Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
        matrixTensorRank F E ≤ R n} : ℝ) ≤ (q : ℝ) ^ (3 * n * R n) := by
      have hc : (Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
            matrixTensorRank F E ≤ R n} : ℝ) ≤
          ((q : ℝ) ^ n - 1) ^ (3 * R n) / ((q : ℝ) - 1) ^ (2 * R n) := by
        exact_mod_cast natCard_matrixTensorRank_le_rat_le (α n) hn2 (by omega : 2 ≤ R n)
      refine hc.trans ((div_le_self (pow_nonneg (by linarith) _)
        (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (q : ℝ) - 1))).trans ?_)
      calc ((q : ℝ) ^ n - 1) ^ (3 * R n)
          ≤ ((q : ℝ) ^ n) ^ (3 * R n) := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = (q : ℝ) ^ (3 * n * R n) := by rw [← pow_mul, show n * (3 * R n) = 3 * n * R n by ring]
    have hν_eq : ν n = Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
        R n < matrixTensorRank F E ∧
          ∀ C ∈ evalRothCode (α n) (finIic (μ n) ×ˢ finIic (μ n)),
            algRadicalDec F (α n) (μ n) (C + E) = some C} := by
      dsimp only [ν]; rw [dite_eq_left hn0]
    have hnat_R : (Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
        sliceWeight1 F E ≤ R n ∧ sliceWeight2 F E ≤ n ∧ fibreWeight3 F E ≤ R n} : ℝ) ≤
        (ν n : ℝ) + (Nat.card {E : Matrix (Fin n) (Fin n) (L n) //
          matrixTensorRank F E ≤ R n} : ℝ) := by
      rw [hν_eq]; exact_mod_cast hnat_le
    have hexp_gap : 3 * n * R n + 4 ≤ n * (R n) ^ 2 := by
      have hRsq : 3 * R n + 4 ≤ (R n) ^ 2 := by rw [sq]; nlinarith
      nlinarith [Nat.mul_le_mul_left n hRsq]
    have hB_half : (q : ℝ) ^ (3 * n * R n) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (n * (R n) ^ 2) := by
      have hq4 : (2 : ℝ) ≤ (q : ℝ) ^ 4 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hqR 4)
      have h1 : (q : ℝ) ^ (3 * n * R n) * 2 ≤ (q : ℝ) ^ (3 * n * R n) * (q : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hq4 (by positivity)
      have h2 : (q : ℝ) ^ (3 * n * R n) * (q : ℝ) ^ 4 ≤ (q : ℝ) ^ (n * (R n) ^ 2) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hexp_gap
      linarith
    linarith
  refine ⟨?_, 1 / 2, by norm_num, hbound⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, hbound.mono fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]; linarith

/-- Non-vacuity witness for `prop5_8_bigOmega`: for every finite field $F$, there exists a
family of degree-$n$ extensions $L_n / F$ (via `FiniteField.Extension`) with bases $\alpha_n$
satisfying the hypotheses of `prop5_8_bigOmega` (with $R_n = 4$ and $\mu_n = n - 9$). -/
theorem exists_finiteField_family_and_prop5_8_witness {F : Type*} [Field F] [Finite F] :
    ∃ (L : ℕ → Type) (_ : ∀ n, Field (L n)) (_ : ∀ n, Algebra F (L n))
      (_ : ∀ n, [NeZero n] → Module.Basis (Fin n) F (L n)) (R μ : ℕ → ℕ),
      (∀ᶠ n in atTop, (3 + Real.sqrt 13) / 2 ≤ (R n : ℝ)) ∧
      (∀ᶠ n in atTop, (μ n : ℤ) = (n : ℤ) - 1 - 2 * (R n : ℤ)) := by
  have : Fintype F := Fintype.ofFinite F
  have hchar : ¬ CharZero F := fun _ ↦
    Fintype.card_ne_zero (Nat.cast_eq_zero.mp (FiniteField.cast_card_eq_zero (K := F)))
  obtain ⟨p, hp_prime, hp_char⟩ := (CharP.exists' F).resolve_left hchar
  have : Fact p.Prime := hp_prime
  have : CharP F p := hp_char
  let L : ℕ → Type
    | 0 => FiniteField.Extension F p 1
    | n + 1 => FiniteField.Extension F p (n + 1)
  let instFld : ∀ n, Field (L n)
    | 0 => inferInstanceAs (Field (FiniteField.Extension F p 1))
    | n + 1 => inferInstanceAs (Field (FiniteField.Extension F p (n + 1)))
  let instAlg : ∀ n, Algebra F (L n)
    | 0 => inferInstanceAs (Algebra F (FiniteField.Extension F p 1))
    | n + 1 => inferInstanceAs (Algebra F (FiniteField.Extension F p (n + 1)))
  let α : ∀ n, [NeZero n] → Module.Basis (Fin n) F (L n) := fun n hne ↦ by
    cases n with
    | zero => exact absurd rfl hne.out
    | succ m =>
      exact Module.finBasisOfFinrankEq F (L (m + 1)) (FiniteField.finrank_extension F p (m + 1))
  refine ⟨L, instFld, instAlg, α, fun _ ↦ 4, fun n ↦ n - 9, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨0, fun _ _ ↦ ?_⟩
    have hsqrt : Real.sqrt 13 < 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · exact eventually_atTop.mpr ⟨9, fun n hn ↦ by dsimp only; omega⟩

end Prop5_8Asymptotics

section Remark5_9AndInterleaving

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Remark 5.10, ambient code identity (lines 1522–1524)**: For $n \ge 1$ and $\mu = n - 1$,
$\mathcal{C}_\alpha(\llbracket 0, n - 1 \rrbracket^2) = L^{n \times n}$. -/
theorem evalRothCode_full_eq_top [Fintype F] {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    evalRothCode α (finIic (n - 1) ×ˢ finIic (n - 1)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_evalRothCode, Finset.card_product, card_finIic (by omega),
    Nat.sub_add_cancel hn, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Evaluation matrix of $a \cdot \mathrm{Tr}_{L/F}(b X) \mathrm{Tr}_{L/F}(c Y)$ at
$(\alpha_{i_1}, \alpha_{i_2})$ (Remark 5.10, line 1523). -/
noncomputable def remark5_9_traceMat {n : ℕ} (α : Fin n → L) (a b c : L) :
    Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i₁ i₂ ↦
    a * algebraMap F L (Algebra.trace F L (b * α i₁)) *
      algebraMap F L (Algebra.trace F L (c * α i₂))

@[simp] lemma remark5_9_traceMat_apply {n : ℕ} (α : Fin n → L) (a b c : L) (i₁ i₂ : Fin n) :
    remark5_9_traceMat (F := F) α a b c i₁ i₂ =
      a * algebraMap F L (Algebra.trace F L (b * α i₁)) *
        algebraMap F L (Algebra.trace F L (c * α i₂)) := by rfl

/-- Polynomial correspondence of `remark5_9_traceMat` with the bilinearised $q$-polynomial
$a \mathrm{Tr}(b X) \mathrm{Tr}(c Y)$ (Remark 5.10, line 1523). -/
theorem remark5_9_traceMat_evalBilinear [Fintype F] {n : ℕ} (α : Module.Basis (Fin n) F L)
    (a b c : L) :
    let q : ℕ := Fintype.card F
    let P : BilinearizedPoly L := ∑ r₁ : Fin n, ∑ r₂ : Fin n,
      Finsupp.single (r₁.1, r₂.1) (a * b ^ (q ^ r₁.1) * c ^ (q ^ r₂.1))
    remark5_9_traceMat (F := F) (α : Fin n → L) a b c =
      Matrix.of fun i₁ i₂ ↦ evalBilinear F P (α i₁) (α i₂) := by
  intro q P; ext i₁ i₂
  rw [remark5_9_traceMat_apply, algebraMap_trace_eq_sum_pow_card_pow α,
    algebraMap_trace_eq_sum_pow_card_pow α]
  dsimp only [Matrix.of_apply, P]
  simp_rw [evalBilinear_finset_sum, evalBilinear_single, mul_pow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  dsimp only [q]; ring

/-- Every trace-product matrix $a\,\mathrm{Tr}(bX)\mathrm{Tr}(cY)$ has tensor-rank at most $1$
(Remark 5.10, line 1523). -/
theorem matrixTensorRank_remark5_9_traceMat_le_one {n : ℕ} (α : Fin n → L) (a b c : L) :
    matrixTensorRank F (remark5_9_traceMat (F := F) α a b c) ≤ 1 := by
  refine matrixTensorRank_le_of_hasMatrixTensorRankLe
    ⟨fun _ i₁ ↦ Algebra.trace F L (b * α i₁),
     fun _ i₂ ↦ Algebra.trace F L (c * α i₂), fun _ ↦ a, ?_⟩
  ext i₁ i₂
  simp only [remark5_9_traceMat_apply, Matrix.sum_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, scaleBaseMatrix_apply, outerMatrix_apply, Algebra.smul_def, map_mul]
  ring

/-- **Remark 5.10 (lines 1522–1524)**: For $n \ge 1$ and $\mu = n - 1$, the lower bound of
Corollary 5.7 is met with equality:
$$d_{\mathrm{trank}}(\mathcal{C}_\alpha(\llbracket 0, n - 1 \rrbracket^2)) = 1 = n - (n - 1).$$ -/
theorem remark5_9_minTensorRankDist_eq_one [Fintype F] {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    minTensorRankDist F (evalRothCode α (finIic (n - 1) ×ˢ finIic (n - 1))) = 1 := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hge := cor5_6_minTensorRankDist (by omega : n - 1 < n) α
  have hle : minTensorRankDist F (evalRothCode α (finIic (n - 1) ×ˢ finIic (n - 1))) ≤ 1 := by
    obtain ⟨x, hx⟩ := Algebra.trace_surjective F L 1
    have hex_i : ∃ i₀ : Fin n, Algebra.trace F L (x * α i₀) ≠ 0 := by
      by_contra h0; push Not at h0
      have h1 : Algebra.trace F L (x * 1) = 0 := by
        rw [← α.sum_repr 1, Finset.mul_sum, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, map_smul, h0 i, smul_zero]
      rw [mul_one, hx] at h1; exact one_ne_zero h1
    obtain ⟨i₀, hi₀⟩ := hex_i
    let M := remark5_9_traceMat (F := F) (α : Fin n → L) 1 x x
    have hM_mem : M ∈ evalRothCode α (finIic (n - 1) ×ˢ finIic (n - 1)) := by
      rw [evalRothCode_full_eq_top hn α]; trivial
    have hM_ne : M ≠ 0 := fun h0 ↦ by
      have h00 := congr_fun (congr_fun h0 i₀) i₀
      simp only [M, remark5_9_traceMat_apply, one_mul, Matrix.zero_apply,
        ← map_mul, map_eq_zero_iff (algebraMap F L) (RingHom.injective _)] at h00
      exact hi₀ (mul_self_eq_zero.mp h00)
    have hdist : minTensorRankDist F (evalRothCode α (finIic (n - 1) ×ˢ finIic (n - 1))) ≤
        matrixTensorRank F M := by
      rw [minTensorRankDist_def]
      exact Nat.sInf_le
        ⟨M, hM_mem, 0, Submodule.zero_mem _, hM_ne, by simp [matrixTensorRankDist_def]⟩
    exact hdist.trans (matrixTensorRank_remark5_9_traceMat_le_one (α : Fin n → L) 1 x x)
  omega

/-- **Subsection 5.4 interleaved rank-weight inequality (line 1527)**: For any error matrix
$E \in L^{n \times n}$ and flattening bijection $\sigma$,
$\mathrm{rank}_F(\hat{\sigma}(\psi(E))) = w_{\mathrm{fs}_3}(E) \le \mathrm{trank}_F(E)$. -/
theorem vecRankWeight_flatten_horizInterleavePsi_le_matrixTensorRank {n : ℕ}
    (σ : Fin (n * (n + n)) ≃ Fin n × Fin (n + n))
    (E : Matrix (Fin n) (Fin n) L) :
    vecRankWeight F (fun ℓ ↦ horizInterleavePsi (n := n) (L := L) E (σ ℓ).1 (σ ℓ).2) =
      fibreWeight3 F E ∧
    vecRankWeight F (fun ℓ ↦ horizInterleavePsi (n := n) (L := L) E (σ ℓ).1 (σ ℓ).2) ≤
      matrixTensorRank F E :=
  ⟨vecRankWeight_flatten_horizInterleavePsi (F := F) σ E,
    (vecRankWeight_flatten_horizInterleavePsi (F := F) σ E).symm ▸
      fibreWeight3_le_matrixTensorRank E⟩

/-- **Subsection 5.4 quadratic ball lower bound (line 1530)**: For $t \le n$ and any $F$-basis
$\alpha$ of $L$, $|\{E' \in L^{n \times n} \mid w_{\mathrm{fs}_3}(E') \le t\}| \ge q^{t n^2}$. -/
theorem natCard_fibreWeight3_le_ge [Fintype F] {n t : ℕ} (ht : t ≤ n)
    (α : Module.Basis (Fin n) F L) :
    Fintype.card F ^ (t * n ^ 2) ≤
      Nat.card {E' : Matrix (Fin n) (Fin n) L // fibreWeight3 F E' ≤ t} := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have _ : Finite L := Module.finite_of_finite F
  let W : Submodule F L :=
    Submodule.span F (Set.range fun k : Fin t ↦ α ⟨k.1, lt_of_lt_of_le k.2 ht⟩)
  have hW_dim : Module.finrank F W = t := finrank_prefixSpan ht α
  let mkM : (Fin n × Fin n → W) →
      {E' : Matrix (Fin n) (Fin n) L // fibreWeight3 F E' ≤ t} := fun f ↦
    ⟨Matrix.of fun i₁ i₂ ↦ (f (i₁, i₂) : L), by
      rw [fibreWeight3_def]
      refine (Submodule.finrank_mono ?_).trans_eq hW_dim
      rw [entrySpan_def, Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact (f (p.1, p.2)).2⟩
  have hmkM_inj : Function.Injective mkM := fun f g hfg ↦ by
    ext p; simpa [mkM] using congr_fun (congr_fun (congrArg Subtype.val hfg) p.1) p.2
  have _ : Finite W := Subtype.finite
  have _ : Finite {E' : Matrix (Fin n) (Fin n) L // fibreWeight3 F E' ≤ t} := Subtype.finite
  have hle := Nat.card_le_card_of_injective mkM hmkM_inj
  have hdom : Nat.card (Fin n × Fin n → W) = Fintype.card F ^ (t * n ^ 2) := by
    rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := F) (V := W), hW_dim,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      ← pow_mul, show t * (n * n) = t * n ^ 2 by ring]
  rwa [hdom] at hle

/-- **Subsection 5.4 quadratic sphere lower bound (line 1530)**: For $1 \le t \le n$ and any
$F$-basis $\alpha$ of $L$,
$$|\{E' \in L^{n \times n} \mid w_{\mathrm{fs}_3}(E') = t\}| \ge q^{t (n^2 - t)}.$$ -/
theorem natCard_fibreWeight3_eq_ge [Fintype F] {n t : ℕ} [NeZero n] (ht : t ≤ n)
    (α : Module.Basis (Fin n) F L) :
    Fintype.card F ^ (t * (n ^ 2 - t)) ≤
      Nat.card {E' : Matrix (Fin n) (Fin n) L // fibreWeight3 F E' = t} := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have _ : Finite L := Module.finite_of_finite F
  let b : Fin t → L := fun k ↦ α ⟨k.1, lt_of_lt_of_le k.2 ht⟩
  let W : Submodule F L := Submodule.span F (Set.range b)
  have hW_dim : Module.finrank F W = t := finrank_prefixSpan ht α
  let Rest := {p : Fin n × Fin n // ¬ (p.2 = 0 ∧ p.1.1 < t)}
  let mkM : (Rest → W) → {E' : Matrix (Fin n) (Fin n) L // fibreWeight3 F E' = t} := fun f ↦
    let M : Matrix (Fin n) (Fin n) L := Matrix.of fun i₁ i₂ ↦
      if h : i₂ = 0 ∧ i₁.1 < t then α i₁ else (f ⟨(i₁, i₂), h⟩ : L)
    have hsp : entrySpan F M = W := by
      refine le_antisymm ?_ ?_
      · rw [entrySpan_def, Submodule.span_le]; rintro _ ⟨⟨i₁, i₂⟩, rfl⟩
        dsimp only [M, Matrix.of_apply]; split_ifs with h
        · exact Submodule.subset_span ⟨⟨i₁.1, h.2⟩, rfl⟩
        · exact (f ⟨(i₁, i₂), h⟩).2
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        have hmem : M ⟨k.1, lt_of_lt_of_le k.2 ht⟩ 0 = b k := by
          simp [M, b, (⟨rfl, k.2⟩ : (0 : Fin n) = 0 ∧ (⟨k.1, lt_of_lt_of_le k.2 ht⟩ : Fin n).1 < t)]
        rw [← hmem, entrySpan_def]
        exact Submodule.subset_span ⟨(⟨k.1, lt_of_lt_of_le k.2 ht⟩, 0), rfl⟩
    ⟨M, by rw [fibreWeight3_def, hsp, hW_dim]⟩
  have hmkM_inj : Function.Injective mkM := fun f g hfg ↦ by
    ext ⟨⟨i₁, i₂⟩, hi⟩
    simpa [mkM, hi] using congr_fun (congr_fun (congrArg Subtype.val hfg) i₁) i₂
  have _ : Finite W := Subtype.finite
  have _ : Finite {E' : Matrix (Fin n) (Fin n) L // fibreWeight3 F E' = t} := Subtype.finite
  have hle := Nat.card_le_card_of_injective mkM hmkM_inj
  have hRest_card : Fintype.card Rest = n ^ 2 - t := by
    let P := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2 = 0 ∧ p.1.1 < t
    have hP_card : P.card = t :=
      (Finset.card_bij (fun p _ ↦ p.1.1)
        (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2)
        (fun p hp q hq heq ↦ Prod.ext (Fin.ext heq)
          ((Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm))
        fun k hk ↦ ⟨(⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) ht⟩, 0),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.mem_range.mp hk⟩, rfl⟩).trans
        (Finset.card_range t)
    have hRest_eq : Fintype.card Rest = ((Finset.univ : Finset (Fin n × Fin n)) \ P).card :=
      (Fintype.card_congr
        { toFun := fun p ↦ ⟨p.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [P] using p.2⟩⟩
          invFun := fun p ↦ ⟨p.1, by simpa [P] using (Finset.mem_sdiff.mp p.2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans (Fintype.card_coe _)
    rw [hRest_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hP_card, sq]
  have hdom : Nat.card (Rest → W) = Fintype.card F ^ (t * (n ^ 2 - t)) := by
    rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := F) (V := W), hW_dim,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hRest_card, ← pow_mul]
  rwa [hdom] at hle

end Remark5_9AndInterleaving

/-- **Subsection 5.4 asymptotic gap (line 1530)**: For any fixed $t \ge 1$ and family of
degree-$n$ extensions $(L_n / F)$ with bases $\alpha_n$, the number of $L_n^{n \times n}$ matrices
of tensor-rank at most $t$ is upper-bounded by $q^{3tn}$ and strictly $o(q^{t(n^2 - t)})$, hence
$o\bigl(|\{E' \mid w_{\mathrm{fs}_3}(E') = t\}|\bigr)$. -/
theorem matrixTensorRank_le_isLittleO_fibreWeight3_eq {F : Type*} [Field F] [Finite F]
    (L : ℕ → Type*) [∀ n, Field (L n)] [∀ n, Algebra F (L n)]
    (α : ∀ n, [NeZero n] → Module.Basis (Fin n) F (L n)) {t : ℕ} (ht : 1 ≤ t) :
    (fun n : ℕ ↦ (Nat.card {E' : Matrix (Fin n) (Fin n) (L n) //
        matrixTensorRank F E' ≤ t} : ℝ)) =o[atTop]
      fun n : ℕ ↦ (Nat.card {E' : Matrix (Fin n) (Fin n) (L n) //
        fibreWeight3 F E' = t} : ℝ) := by
  have : Fintype F := Fintype.ofFinite F
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hUB : ∀ᶠ n : ℕ in atTop,
      (Nat.card {E' : Matrix (Fin n) (Fin n) (L n) // matrixTensorRank F E' ≤ t} : ℝ) ≤
        (q : ℝ) ^ (3 * t * n) := by
    refine eventually_atTop.mpr ⟨max t 2, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right t 2) hn
    have : NeZero n := ⟨by omega⟩
    have hqn : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith)
    rcases eq_or_lt_of_le ht with rfl | ht2
    · rw [natCard_matrixTensorRank_le_eq (α n) 1]
      have hreal : (Nat.card {Γ : Tensor3 n F // tensorRank3 Γ ≤ 1} : ℝ) =
          ((q : ℝ) ^ n - 1) ^ 3 / ((q : ℝ) - 1) ^ 2 + 1 := by
        simpa [q] using congrArg (Rat.cast (K := ℝ)) (natCard_tensorRank3_le_one_rat (F := F) n)
      have hdiv : ((q : ℝ) ^ n - 1) ^ 3 / ((q : ℝ) - 1) ^ 2 ≤ ((q : ℝ) ^ n - 1) ^ 3 :=
        div_le_self (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (q : ℝ) - 1))
      have hcub : ((q : ℝ) ^ n - 1) ^ 3 + 1 ≤ ((q : ℝ) ^ n) ^ 3 := by nlinarith
      rw [← pow_mul, mul_comm] at hcub; rw [hreal, mul_one]; linarith
    · have hreal : (Nat.card {E' : Matrix (Fin n) (Fin n) (L n) //
          matrixTensorRank F E' ≤ t} : ℝ) ≤
          ((q : ℝ) ^ n - 1) ^ (3 * t) / ((q : ℝ) - 1) ^ (2 * t) := by
        exact_mod_cast natCard_matrixTensorRank_le_rat_le (α n) hn2 ht2
      refine hreal.trans ((div_le_self (pow_nonneg (by linarith) _)
        (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (q : ℝ) - 1))).trans ?_)
      calc ((q : ℝ) ^ n - 1) ^ (3 * t)
          ≤ ((q : ℝ) ^ n) ^ (3 * t) := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = (q : ℝ) ^ (3 * t * n) := by rw [← pow_mul, show n * (3 * t) = 3 * t * n by ring]
  have hLB : ∀ᶠ n : ℕ in atTop, (q : ℝ) ^ (t * (n ^ 2 - t)) ≤
      (Nat.card {E' : Matrix (Fin n) (Fin n) (L n) // fibreWeight3 F E' = t} : ℝ) := by
    refine eventually_atTop.mpr ⟨max t 1, fun n hn ↦ ?_⟩
    have : NeZero n := ⟨by omega⟩
    exact_mod_cast natCard_fibreWeight3_eq_ge (le_trans (le_max_left t 1) hn) (α n)
  have hgap : (fun n : ℕ ↦ (q : ℝ) ^ (3 * t * n)) =o[atTop]
      fun n : ℕ ↦ (q : ℝ) ^ (t * (n ^ 2 - t)) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    refine (((tendsto_inv_pow_atTop hq).eventually (gt_mem_nhds hc)).and
      (eventually_atTop.mpr ⟨t + 4, fun _ h ↦ h⟩)).mono fun n ⟨hinv, hn⟩ ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hexp : 3 * t * n + n ≤ t * (n ^ 2 - t) := by
      rw [Nat.mul_sub_left_distrib, ← sq]
      have h6 : t * ((t + 4) * n) ≤ t * n ^ 2 :=
        Nat.mul_le_mul_left t (by rw [sq]; exact Nat.mul_le_mul_right n hn)
      have h7 : t * t ≤ t * (t * n) := Nat.mul_le_mul_left t (Nat.le_mul_of_pos_right t (by omega))
      have h8 : n ≤ t * n := Nat.le_mul_of_pos_left n ht
      have h3 : 3 * t * n + n + t ^ 2 ≤ t * n ^ 2 := by rw [sq]; nlinarith
      omega
    have h1 : (q : ℝ) ^ (3 * t * n) * (q : ℝ) ^ n ≤ (q : ℝ) ^ (t * (n ^ 2 - t)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hexp
    have h2 : ((q : ℝ) ^ n)⁻¹ < c := by simpa [inv_pow] using hinv
    calc (q : ℝ) ^ (3 * t * n) = ((q : ℝ) ^ n)⁻¹ * ((q : ℝ) ^ (3 * t * n) * (q : ℝ) ^ n) := by
          field_simp
      _ ≤ c * (q : ℝ) ^ (t * (n ^ 2 - t)) := mul_le_mul h2.le h1 (by positivity) hc.le
  refine (Asymptotics.IsBigO.trans_isLittleO ?_ hgap).trans_isBigO ?_
  · exact Filter.Eventually.isBigO
      (hUB.mono fun _ hn ↦ by rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)])
  · exact Filter.Eventually.isBigO
      (hLB.mono fun _ hn ↦ by rwa [Real.norm_of_nonneg (by positivity)])

end Papers.arxiv_2604_16105
