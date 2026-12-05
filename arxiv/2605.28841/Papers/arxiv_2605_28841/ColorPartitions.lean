module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, "On
   Ramanujan's $q$-Continued Fractions of Order Thirty-Four and Sixty-Eight", arXiv:2605.28841,
   https://arxiv.org/abs/2605.28841. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28841.ThetaIdentities
public import PaperLib.Combinatorics.Enumerative.ColoredPartition

/-!
# Color Partition Identities from Order-68 Continued Fractions

Formalizes Section 4 of Sarkar--Fathima (arXiv:2605.28841), entirely under standard Lean axioms:

* Generating functions for $r$-color partitions and residue-restricted $r$-color partitions
  (`eq_4_1_genfun`, `example_two_color_three`, `eq_4_2_genfun`, `eq_4_3_genfun`), together with
  the symmetric $q$-Pochhammer shorthand `qPochPM` (Eq. (4.4)).
* Theta-to-$q$-product reductions for $Y_8(q)$ (`eq_4_5`, `eq_4_6`, `eq_4_7`, `eq_4_9`).
-/

public section

namespace Papers.arxiv_2605_28841

open QSeries QCalculus TauCeti Combinatorics Filter Topology

/-! ### 1. Symmetric $q$-Pochhammer shorthand (Eq. (4.4)) -/

/-- Symmetric $q$-Pochhammer product $(q^{r\pm}; q^t)_\infty := (q^r; q^t)_\infty
(q^{t - r}; q^t)_\infty$ (Eq. (4.4)). -/
noncomputable def qPochPM (q : ℂ) (r t : ℕ) : ℂ :=
  qPochhammerInf (q ^ r) (q ^ t) * qPochhammerInf (q ^ (t - r)) (q ^ t)

/-- Definitional unfolding of `qPochPM`. -/
lemma qPochPM_def (q : ℂ) (r t : ℕ) :
    qPochPM q r t = qPochhammerInf (q ^ r) (q ^ t) * qPochhammerInf (q ^ (t - r)) (q ^ t) := by
  rfl

/-! ### 2. Private arithmetic, periodic Euler product, and power-series helpers -/

private lemma norm_pow_lt_one_of_pos {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖z ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz hn.ne'

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) : qPochhammerInf (q ^ a) (q ^ b) ≠ 0 :=
  qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq hb)
    (norm_pow_lt_one_of_pos hq ha)

private lemma qPochPM_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {r t : ℕ} (hr : 0 < r) (hrt : r < t) :
    qPochPM q r t ≠ 0 := by
  rw [qPochPM_def]
  exact mul_ne_zero (qPochhammerInf_pow_ne_zero hq hr (by omega))
    (qPochhammerInf_pow_ne_zero hq (by omega) (by omega))

private lemma qPoch_68_ne0 {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : 0 < a := by norm_num) :
    qPochhammerInf (q ^ a) (q ^ 68) ≠ 0 :=
  qPochhammerInf_pow_ne_zero hq ha (by norm_num)

private lemma qPochPM_68_ne0 {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r := by norm_num) (hrt : r < 68 := by norm_num) :
    qPochPM q r 68 ≠ 0 :=
  qPochPM_ne_zero hq hr hrt

private lemma qPochhammerInf_even_odd_pow {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (hb : 0 < b) :
    qPochhammerInf (q ^ a) (q ^ b) =
      qPochhammerInf (q ^ a) (q ^ (2 * b)) * qPochhammerInf (q ^ (a + b)) (q ^ (2 * b)) := by
  have h := qPochhammerInf_eq_mul_even_odd (q ^ a) (norm_pow_lt_one_of_pos hq hb)
  have h2b : (q ^ b) ^ 2 = q ^ (2 * b) := by rw [← pow_mul, mul_comm]
  have hab : q ^ a * q ^ b = q ^ (a + b) := (pow_add q a b).symm
  rwa [h2b, hab] at h

private lemma qPochhammerInf_sq_pow {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (hb : 0 < b) :
    qPochhammerInf (q ^ (2 * a)) (q ^ (2 * b)) =
      qPochhammerInf (q ^ a) (q ^ b) * qPochhammerInf (-q ^ a) (q ^ b) := by
  have h := qPochhammerInf_sq_eq_mul_neg (q ^ a) (norm_pow_lt_one_of_pos hq hb)
  have h2a : (q ^ a) ^ 2 = q ^ (2 * a) := by rw [← pow_mul, mul_comm]
  have h2b : (q ^ b) ^ 2 = q ^ (2 * b) := by rw [← pow_mul, mul_comm]
  rwa [h2a, h2b] at h

private lemma qPochPM_16_34_eq {q : ℂ} (hq : ‖q‖ < 1) :
    qPochPM q 16 34 = qPochPM q 16 68 * qPochPM q 18 68 := by
  have h16 := qPochhammerInf_even_odd_pow hq 16 34 (by norm_num)
  have h18 := qPochhammerInf_even_odd_pow hq 18 34 (by norm_num)
  rw [qPochPM_def, qPochPM_def, qPochPM_def]; norm_num at h16 h18 ⊢; rw [h16, h18]; ring

private lemma qPochPM_1_34_eq {q : ℂ} (hq : ‖q‖ < 1) :
    qPochPM q 1 34 = qPochPM q 1 68 * qPochPM q 33 68 := by
  have h1 := qPochhammerInf_even_odd_pow hq 1 34 (by norm_num)
  have h33 := qPochhammerInf_even_odd_pow hq 33 34 (by norm_num)
  rw [qPochPM_def, qPochPM_def, qPochPM_def]; norm_num at h1 h33 ⊢; rw [h1, h33]; ring

private lemma qPochhammerInf_34_34_eq {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 34) (q ^ 34) =
      qPochhammerInf (q ^ 34) (q ^ 68) * qPochhammerInf (q ^ 68) (q ^ 68) := by
  simpa using qPochhammerInf_even_odd_pow hq 34 34 (by norm_num)

private lemma qPochhammerInf_17_34_eq {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 17) (q ^ 34) = qPochPM q 17 68 := by
  rw [qPochPM_def]; simpa using qPochhammerInf_even_odd_pow hq 17 34 (by norm_num)

private lemma qPochPM_34_68_eq (q : ℂ) :
    qPochPM q 34 68 = qPochhammerInf (q ^ 34) (q ^ 68) ^ 2 := by
  rw [qPochPM_def]; norm_num; ring

private lemma Y8_eq_qPochPM (q : ℂ) :
    Y8 q = q ^ 8 * (qPochPM q 1 68 / qPochPM q 33 68) := by
  change YVal 7 q = _
  rw [YVal_def, YStar_def, qPochPM_def, qPochPM_def]
  norm_num

private lemma ramanujanF_neg1_neg33 {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF (-q) (-q ^ 33) = qPochPM q 1 34 * qPochhammerInf (q ^ 34) (q ^ 34) := by
  have hab : (-q) * (-q ^ 33) = q ^ 34 := by rw [neg_mul_neg, ← pow_succ']
  have hq34 : ‖(-q) * (-q ^ 33)‖ < 1 := by rw [hab]; exact norm_pow_lt_one_of_pos hq (by norm_num)
  rw [ramanujanF_eq_qPochhammerInf hq34, hab, neg_neg, neg_neg, qPochPM_def]; simp

private lemma ramanujanPsi_34 {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsiAnalytic (q ^ 34) =
      qPochhammerInf (q ^ 68) (q ^ 68) / qPochhammerInf (q ^ 34) (q ^ 68) := by
  rw [ramanujanPsiAnalytic_eq_div_qPochhammerInf (norm_pow_lt_one_of_pos hq (by norm_num)),
    ← pow_mul]

private lemma periodic_eq_mod {m : ℕ} (hm : 0 < m) {α : ℕ → ℕ}
    (hper : ∀ k : ℕ, α (k + m) = α k) : ∀ k : ℕ, α k = α (k % m) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hkm : k < m
    · rw [Nat.mod_eq_of_lt hkm]
    · have hk : k = (k - m) + m := by omega
      conv_lhs => rw [hk]
      rw [hper (k - m), ih (k - m) (by omega), ← Nat.add_mod_right (k - m) m, ← hk]

private lemma periodic_add_mul {m : ℕ} {α : ℕ → ℕ}
    (hper : ∀ k : ℕ, α (k + m) = α k) (r j : ℕ) : α (j * m + r) = α r := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, add_right_comm, hper, ih]

private lemma hasPolyWeightGrowth_of_periodic {m : ℕ} (hm : 0 < m) {α : ℕ → ℕ}
    (hper : ∀ k : ℕ, α (k + m) = α k) : HasPolyWeightGrowth α := by
  rw [hasPolyWeightGrowth_iff]
  refine ⟨(Finset.range m).sup α, 0, fun k _ ↦ ?_⟩
  rw [pow_zero, mul_one, periodic_eq_mod hm hper k]
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt k hm))

private lemma prod_range_mul_eq_prod_prod {α : Type*} [CommMonoid α]
    (f : ℕ → α) (N m : ℕ) :
    (∏ k ∈ Finset.range (N * m), f k) =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range N, f (j * m + i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_range_succ _ N).symm

private lemma tendsto_range_mul_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ ↦ Finset.range (N * m)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup id + 1, fun N hN x hx ↦ Finset.mem_range.mpr ?_⟩
  have hxle : x ≤ s.sup id := Finset.le_sup (f := id) hx
  have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N hm
  omega

/-- Periodic Euler product identity linking `weightedPartitionCount α` to a finite product of
`TauCeti.qPochhammerInf` factors over residue classes modulo `m`. -/
private lemma tsum_weightedPartitionCount_periodic {m : ℕ} (hm : 0 < m)
    {α : ℕ → ℕ} (hper : ∀ k : ℕ, α (k + m) = α k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (weightedPartitionCount α n : ℂ) * q ^ n) =
      ∏ i ∈ Finset.range m, (qPochhammerInf (q ^ (i + 1)) (q ^ m))⁻¹ ^ α (i + 1) := by
  have hpoly : HasPolyWeightGrowth α := hasPolyWeightGrowth_of_periodic hm hper
  have hprod : HasProd (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹)
      (∑' n : ℕ, (weightedPartitionCount α n : ℂ) * q ^ n) :=
    hasProd_complex_weightedPartitionCount hpoly hq
  have ht1 : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range (N * m), ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹)
      atTop (nhds (∑' n : ℕ, (weightedPartitionCount α n : ℂ) * q ^ n)) :=
    hprod.comp (tendsto_range_mul_atTop hm)
  have hqm : ‖q ^ m‖ < 1 := norm_pow_lt_one_of_pos hq hm
  have ht2 : Tendsto
      (fun N : ℕ ↦ ∏ i ∈ Finset.range m, (qPochhammer (q ^ (i + 1)) (q ^ m) N)⁻¹ ^ α (i + 1))
      atTop
      (nhds (∏ i ∈ Finset.range m, (qPochhammerInf (q ^ (i + 1)) (q ^ m))⁻¹ ^ α (i + 1))) := by
    have hpt : ∀ i : ℕ,
        Tendsto (fun N : ℕ ↦ (qPochhammer (q ^ (i + 1)) (q ^ m) N)⁻¹ ^ α (i + 1))
          atTop (nhds ((qPochhammerInf (q ^ (i + 1)) (q ^ m))⁻¹ ^ α (i + 1))) := fun i ↦
      ((tendsto_qPochhammer hqm (q ^ (i + 1))).inv₀
        (qPochhammerInf_pow_ne_zero hq (Nat.succ_pos i) hm)).pow (α (i + 1))
    classical
    induction (Finset.range m) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hpt a).mul ih
  have heq : ∀ N : ℕ,
      (∏ k ∈ Finset.range (N * m), ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) =
        ∏ i ∈ Finset.range m, (qPochhammer (q ^ (i + 1)) (q ^ m) N)⁻¹ ^ α (i + 1) := by
    intro N
    rw [prod_range_mul_eq_prod_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [qPochhammer_def, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hα : α (j * m + i + 1) = α (i + 1) := by
      rw [add_assoc]; exact periodic_add_mul hper (i + 1) j
    have hpow : q ^ (j * m + i + 1) = q ^ (i + 1) * (q ^ m) ^ j := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hα, hpow, inv_pow]
  exact tendsto_nhds_unique (ht1.congr heq) ht2

private lemma succ_mod_ne_mod {i s m : ℕ} (hi : i < m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (hne : i ≠ s - 1) : (i + 1) % m ≠ s % m := by
  intro heq
  by_cases hsm' : s = m
  · rw [hsm', Nat.mod_self] at heq
    by_cases hlt : i + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · omega
  · have hs_lt : s < m := by omega
    rw [Nat.mod_eq_of_lt hs_lt] at heq
    by_cases hlt : i + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have hi1 : i + 1 = m := by omega
      rw [hi1, Nat.mod_self] at heq; omega

/-- Elementary coefficient uniqueness for complex power series converging absolutely on the open
unit disk: if `∑' n, a n * q ^ n = 0` for all `‖q‖ < 1`, then `a n = 0` for every `n`. -/
private lemma eq_zero_of_tsum_pow_eq_zero {a : ℕ → ℂ}
    (hsum : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖a n * q ^ n‖)
    (hzero : ∀ q : ℂ, ‖q‖ < 1 → (∑' n : ℕ, a n * q ^ n) = 0) :
    ∀ n : ℕ, a n = 0 := by
  have hshift : ∀ f : ℕ → ℂ,
      (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖f n * q ^ n‖) →
      (∀ q : ℂ, ‖q‖ < 1 → (∑' n : ℕ, f n * q ^ n) = 0) →
      f 0 = 0 ∧
        (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖f (n + 1) * q ^ n‖) ∧
        (∀ q : ℂ, ‖q‖ < 1 → (∑' n : ℕ, f (n + 1) * q ^ n) = 0) := by
    intro f hfs hfz
    have hf0 : f 0 = 0 := by
      have h0 := hfz 0 (by simp)
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])] at h0
      simpa using h0
    have hsum1 : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖f (n + 1) * q ^ n‖ := by
      intro q hq
      by_cases hq0 : q = 0
      · subst hq0
        exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
          simp only [Finset.mem_singleton] at hn; simp [zero_pow hn]
      · have hsh : Summable fun n : ℕ ↦ ‖f (n + 1) * q ^ (n + 1)‖ :=
          (summable_nat_add_iff 1).mpr (hfs q hq)
        refine (hsh.mul_left ‖q‖⁻¹).congr fun n ↦ ?_
        rw [pow_succ, ← mul_assoc, norm_mul, mul_comm ‖f (n + 1) * q ^ n‖ ‖q‖,
          ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0), one_mul]
    have hzero_ne : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → (∑' n : ℕ, f (n + 1) * q ^ n) = 0 := by
      intro q hq0 hq
      have h0 := hfz q hq
      rw [(hfs q hq).of_norm.tsum_eq_zero_add, hf0, zero_mul, zero_add] at h0
      have hfac : (∑' n : ℕ, f (n + 1) * q ^ (n + 1)) = q * ∑' n : ℕ, f (n + 1) * q ^ n := by
        rw [← tsum_mul_left]
        exact tsum_congr fun n ↦ by rw [pow_succ]; ring
      rw [hfac] at h0
      exact (mul_eq_zero.mp h0).resolve_left hq0
    have hf1 : f 1 = 0 := by
      by_contra hne
      have hpos : 0 < ‖f 1‖ := norm_pos_iff.mpr hne
      have hsh : Summable fun n : ℕ ↦ ‖f (n + 2) * (1 / 2 : ℂ) ^ (n + 1)‖ :=
        (summable_nat_add_iff 1).mpr (hsum1 (1 / 2 : ℂ) (by norm_num))
      set C : ℝ := ∑' n : ℕ, ‖f (n + 2) * (1 / 2 : ℂ) ^ (n + 1)‖
      have hC_nonneg : 0 ≤ C := tsum_nonneg fun _ ↦ norm_nonneg _
      set t : ℝ := min (1 / 2) (‖f 1‖ / (4 * (C + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos (by positivity))
      have ht_le : t ≤ 1 / 2 := min_le_left _ _
      have ht_le2 : t ≤ ‖f 1‖ / (4 * (C + 1)) := min_le_right _ _
      have hqnorm : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have hq1 : ‖(t : ℂ)‖ < 1 := by linarith
      have hz := hzero_ne (t : ℂ) (Complex.ofReal_ne_zero.mpr ht_pos.ne') hq1
      rw [(hsum1 (t : ℂ) hq1).of_norm.tsum_eq_zero_add, pow_zero, mul_one] at hz
      have hbound : ‖f 1‖ ≤ 2 * t * C := by
        rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
        have h1 : ‖∑' n : ℕ, f (n + 2) * (t : ℂ) ^ (n + 1)‖ ≤
            ∑' n : ℕ, ‖f (n + 2) * (t : ℂ) ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr (hsum1 (t : ℂ) hq1))
        have h2 : (∑' n : ℕ, ‖f (n + 2) * (t : ℂ) ^ (n + 1)‖) ≤
            ∑' n : ℕ, (2 * t) * ‖f (n + 2) * (1 / 2 : ℂ) ^ (n + 1)‖ := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_)
            ((summable_nat_add_iff 1).mpr (hsum1 (t : ℂ) hq1)) (hsh.mul_left (2 * t))
          rw [norm_mul, norm_pow, hqnorm, norm_mul, norm_pow,
            show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_succ', pow_succ']
          have hpow : t ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ ht_pos.le ht_le n
          have hmul : t * t ^ n ≤ t * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left hpow ht_pos.le
          have hnn : 0 ≤ ‖f (n + 2)‖ := norm_nonneg _
          nlinarith
        rw [tsum_mul_left] at h2
        exact h1.trans h2
      have hlt : 2 * t * C < ‖f 1‖ := by
        have h1 : 2 * t * C ≤ 2 * (‖f 1‖ / (4 * (C + 1))) * C := by gcongr
        have h2 : 2 * (‖f 1‖ / (4 * (C + 1))) * C = ‖f 1‖ * (C / (2 * (C + 1))) := by
          have hC1 : C + 1 ≠ 0 := by positivity
          field_simp [hC1]; ring
        have h3 : C / (2 * (C + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have h4 : ‖f 1‖ * (C / (2 * (C + 1))) < ‖f 1‖ * 1 := mul_lt_mul_of_pos_left h3 hpos
        linarith
      linarith
    refine ⟨hf0, hsum1, fun q hq ↦ ?_⟩
    by_cases hq0 : q = 0
    · subst hq0
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp [hf1]
    · exact hzero_ne q hq0 hq
  have hgen : ∀ k : ℕ,
      (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖a (n + k) * q ^ n‖) ∧
      (∀ q : ℂ, ‖q‖ < 1 → (∑' n : ℕ, a (n + k) * q ^ n) = 0) := by
    intro k
    induction k with
    | zero => simp only [add_zero]; exact ⟨hsum, hzero⟩
    | succ k ih =>
      have hs := hshift (fun n ↦ a (n + k)) ih.1 ih.2
      refine ⟨fun q hq ↦ (hs.2.1 q hq).congr fun n ↦ by rw [show n + 1 + k = n + (k + 1) by omega],
        fun q hq ↦ ?_⟩
      rw [← hs.2.2 q hq]
      exact tsum_congr fun n ↦ by rw [show n + 1 + k = n + (k + 1) by omega]
  intro n
  simpa using (hshift (fun m ↦ a (m + n)) (hgen n).1 (hgen n).2).1

/-! ### 3. Colored partition generating functions and examples (Eqs. (4.1)--(4.3)) -/

/-- Generating function for $r$-color partitions of $n$ (Eq. (4.1)):
$\sum_{n=0}^\infty C_r(n)\, q^n = (q; q)_\infty^{-r}$. -/
theorem eq_4_1_genfun (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (ColoredPartition (fun _ ↦ r) n) : ℂ) * q ^ n) =
      (qPochhammerInf q q)⁻¹ ^ r := by
  have h := tsum_weightedPartitionCount_periodic (m := 1) one_pos (α := fun _ ↦ r)
    (fun _ ↦ rfl) hq
  simp only [Finset.prod_range_one, pow_one] at h
  simpa [card_coloredPartition] using h

/-- The number of $2$-color partitions of $3$ is $C_2(3) = 10$ (Section 4 example). -/
theorem example_two_color_three : Fintype.card (ColoredPartition (fun _ ↦ 2) 3) = 10 := by
  rw [card_coloredPartition, weightedPartitionCount_const_two_three]

/-- Generating function for $r$-color partitions with parts congruent to $s \pmod m$ for
$1 \le s \le m$ (Eq. (4.2)): $\sum_{n=0}^\infty p(n)\, q^n = (q^s; q^m)_\infty^{-r}$. -/
theorem eq_4_2_genfun {s m : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        (Fintype.card (ColoredPartition (fun k ↦ if k % m = s % m then r else 0) n) : ℂ) *
          q ^ n) =
      (qPochhammerInf (q ^ s) (q ^ m))⁻¹ ^ r := by
  have hper : ∀ k : ℕ,
      (if (k + m) % m = s % m then r else 0) = if k % m = s % m then r else 0 := fun k ↦ by
    simp [Nat.add_mod_right]
  have h := tsum_weightedPartitionCount_periodic (by omega)
    (α := fun k ↦ if k % m = s % m then r else 0) hper hq
  have hprod :
      (∏ i ∈ Finset.range m,
          (qPochhammerInf (q ^ (i + 1)) (q ^ m))⁻¹ ^ (if (i + 1) % m = s % m then r else 0)) =
        (qPochhammerInf (q ^ s) (q ^ m))⁻¹ ^ r := by
    rw [Finset.prod_eq_single (s - 1)]
    · simp [show s - 1 + 1 = s by omega]
    · intro i hi hne
      simp [succ_mod_ne_mod (Finset.mem_range.mp hi) hs hsm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [tsum_congr fun n ↦ by rw [card_coloredPartition], h, hprod]

/-- Generating function for $r$-color partitions with parts congruent to $s_1$ or $s_2 \pmod m$
for distinct $1 \le s_1, s_2 \le m$ (Eq. (4.3)). -/
theorem eq_4_3_genfun {s₁ s₂ m : ℕ} (hs₁ : 1 ≤ s₁) (hs₁m : s₁ ≤ m)
    (hs₂ : 1 ≤ s₂) (hs₂m : s₂ ≤ m) (hne : s₁ ≠ s₂) (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
        (Fintype.card
            (ColoredPartition (fun k ↦ if k % m = s₁ % m ∨ k % m = s₂ % m then r else 0) n) : ℂ) *
          q ^ n) =
      (qPochhammerInf (q ^ s₁) (q ^ m) * qPochhammerInf (q ^ s₂) (q ^ m))⁻¹ ^ r := by
  have hper : ∀ k : ℕ,
      (if (k + m) % m = s₁ % m ∨ (k + m) % m = s₂ % m then r else 0) =
        if k % m = s₁ % m ∨ k % m = s₂ % m then r else 0 := fun k ↦ by
    simp [Nat.add_mod_right]
  have h := tsum_weightedPartitionCount_periodic (by omega)
    (α := fun k ↦ if k % m = s₁ % m ∨ k % m = s₂ % m then r else 0) hper hq
  let S : Finset ℕ := {s₁ - 1, s₂ - 1}
  have hSsub : S ⊆ Finset.range m := fun i hi ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by omega)
  have hprod :
      (∏ i ∈ Finset.range m,
          (qPochhammerInf (q ^ (i + 1)) (q ^ m))⁻¹ ^
            (if (i + 1) % m = s₁ % m ∨ (i + 1) % m = s₂ % m then r else 0)) =
        (qPochhammerInf (q ^ s₁) (q ^ m) * qPochhammerInf (q ^ s₂) (q ^ m))⁻¹ ^ r := by
    rw [← Finset.prod_subset hSsub]
    · have hne' : s₁ - 1 ≠ s₂ - 1 := by omega
      simp only [S, Finset.prod_insert (Finset.notMem_singleton.mpr hne'), Finset.prod_singleton]
      rw [show s₁ - 1 + 1 = s₁ by omega, show s₂ - 1 + 1 = s₂ by omega,
        ite_eq_left_iff.mpr (fun hc ↦ absurd (Or.inl rfl) hc),
        ite_eq_left_iff.mpr (fun hc ↦ absurd (Or.inr rfl) hc), mul_inv, mul_pow]
    · intro i hi hnot
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [succ_mod_ne_mod (Finset.mem_range.mp hi) hs₁ hs₁m hnot.1,
        succ_mod_ne_mod (Finset.mem_range.mp hi) hs₂ hs₂m hnot.2]
  rw [tsum_congr fun n ↦ by rw [card_coloredPartition], h, hprod]

/-! ### 4. Product reductions from `theorem_2_2_p` and `theorem_2_2_o` (Eqs. (4.5)--(4.7), (4.9)) -/

/-- Theta-product form of `theorem_2_2_p` (Eq. (4.5)). -/
theorem eq_4_5 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    qPochPM q 33 68 / (q ^ 8 * qPochPM q 1 68) -
        q ^ 8 * (qPochPM q 1 68 / qPochPM q 33 68) -
        (qPochPM q 16 34 * qPochhammerInf (q ^ 34) (q ^ 34) ^ 6) /
          (q ^ 8 * qPochPM q 1 34 * qPochhammerInf (q ^ 17) (q ^ 17) ^ 2 *
            qPochhammerInf (q ^ 68) (q ^ 68) ^ 4) = 0 := by
  have h22p := theorem_2_2_p hq0 hq1
  have hq34 : ‖q ^ 34‖ < 1 := norm_pow_lt_one_of_pos hq1 (by norm_num)
  have hphi : ramanujanPhi (q ^ 17) =
      qPochhammerInf (-q ^ 17) (q ^ 34) ^ 2 * qPochhammerInf (q ^ 34) (q ^ 34) := by
    rw [ramanujanPhi_def, ramanujanF_eq_qPochhammerInf (by rw [← pow_add]; exact hq34),
      ← pow_add, show (17 : ℕ) + 17 = 34 by norm_num]; ring
  have hf16 : ramanujanF (-q ^ 16) (-q ^ 18) =
      qPochPM q 16 34 * qPochhammerInf (q ^ 34) (q ^ 34) := by
    have hab : (-q ^ 16) * (-q ^ 18) = q ^ 34 := by rw [neg_mul_neg, ← pow_add]
    rw [ramanujanF_eq_qPochhammerInf (by rwa [hab]), hab, neg_neg, neg_neg, qPochPM_def]
  have hsq17 : qPochhammerInf (q ^ 34) (q ^ 68) =
      qPochhammerInf (q ^ 17) (q ^ 34) * qPochhammerInf (-q ^ 17) (q ^ 34) := by
    simpa using qPochhammerInf_sq_pow hq1 17 34 (by norm_num)
  have hev17 : qPochhammerInf (q ^ 17) (q ^ 17) =
      qPochhammerInf (q ^ 17) (q ^ 34) * qPochhammerInf (q ^ 34) (q ^ 34) := by
    simpa using qPochhammerInf_even_odd_pow hq1 17 17 (by norm_num)
  have hev34 := qPochhammerInf_34_34_eq hq1
  have hne_17 := qPochhammerInf_pow_ne_zero hq1 (a := 17) (b := 17) (by norm_num) (by norm_num)
  have hne_34 := qPochhammerInf_pow_ne_zero hq1 (a := 34) (b := 34) (by norm_num) (by norm_num)
  have hneg17 : qPochhammerInf (-q ^ 17) (q ^ 34) =
      qPochhammerInf (q ^ 34) (q ^ 34) ^ 2 /
        (qPochhammerInf (q ^ 17) (q ^ 17) * qPochhammerInf (q ^ 68) (q ^ 68)) := by
    refine eq_div_of_mul_eq (mul_ne_zero hne_17 (qPoch_68_ne0 hq1 (a := 68))) ?_
    calc qPochhammerInf (-q ^ 17) (q ^ 34) *
          (qPochhammerInf (q ^ 17) (q ^ 17) * qPochhammerInf (q ^ 68) (q ^ 68))
        = (qPochhammerInf (q ^ 17) (q ^ 34) * qPochhammerInf (-q ^ 17) (q ^ 34)) *
            qPochhammerInf (q ^ 68) (q ^ 68) * qPochhammerInf (q ^ 34) (q ^ 34) := by
              rw [hev17]; ring
      _ = (qPochhammerInf (q ^ 34) (q ^ 68) * qPochhammerInf (q ^ 68) (q ^ 68)) *
            qPochhammerInf (q ^ 34) (q ^ 34) := by rw [← hsq17]
      _ = qPochhammerInf (q ^ 34) (q ^ 34) ^ 2 := by rw [← hev34, sq]
  have hrhs : (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 16) (-q ^ 18)) /
      (q ^ 8 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q) (-q ^ 33)) =
      (qPochPM q 16 34 * qPochhammerInf (q ^ 34) (q ^ 34) ^ 6) /
        (q ^ 8 * qPochPM q 1 34 * qPochhammerInf (q ^ 17) (q ^ 17) ^ 2 *
          qPochhammerInf (q ^ 68) (q ^ 68) ^ 4) := by
    rw [hphi, hf16, ramanujanF_neg1_neg33 hq1, ramanujanPsi_34 hq1, hneg17]
    have hpsi_rel : qPochhammerInf (q ^ 68) (q ^ 68) / qPochhammerInf (q ^ 34) (q ^ 68) =
        qPochhammerInf (q ^ 68) (q ^ 68) ^ 2 / qPochhammerInf (q ^ 34) (q ^ 34) := by
      rw [hev34]; field_simp [qPoch_68_ne0 hq1 (a := 34), qPoch_68_ne0 hq1 (a := 68)]
    rw [hpsi_rel]
    field_simp [pow_ne_zero 8 hq0, qPochPM_ne_zero hq1 (r := 1) (t := 34) (by norm_num)
      (by norm_num), hne_17, hne_34, qPoch_68_ne0 hq1 (a := 68)]
  have hlhs : 1 / Y8 q - Y8 q =
      qPochPM q 33 68 / (q ^ 8 * qPochPM q 1 68) -
        q ^ 8 * (qPochPM q 1 68 / qPochPM q 33 68) := by
    rw [Y8_eq_qPochPM]
    field_simp [pow_ne_zero 8 hq0, qPochPM_68_ne0 hq1 (r := 1), qPochPM_68_ne0 hq1 (r := 33)]
  rw [hlhs, hrhs] at h22p
  exact sub_eq_zero.mpr h22p

/-- Base-$q^{68}$ reduction of Eq. (4.5) (Eq. (4.6)). -/
theorem eq_4_6 {q : ℂ} (hq : ‖q‖ < 1) :
    qPochPM q 33 68 / qPochPM q 1 68 -
        q ^ 16 * (qPochPM q 1 68 / qPochPM q 33 68) -
        (qPochPM q 16 68 * qPochPM q 18 68 * qPochPM q 34 68 ^ 2) /
          (qPochPM q 1 68 * qPochPM q 33 68 * qPochPM q 17 68 ^ 2) = 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [qPochPM_def]
  · have hmul := congrArg (q ^ 8 * ·) (eq_4_5 hq0 hq)
    simp only [mul_zero] at hmul
    have hev17a : qPochhammerInf (q ^ 17) (q ^ 17) =
        qPochhammerInf (q ^ 17) (q ^ 34) * qPochhammerInf (q ^ 34) (q ^ 34) := by
      simpa using qPochhammerInf_even_odd_pow hq 17 17 (by norm_num)
    rw [qPochPM_16_34_eq hq, qPochPM_1_34_eq hq, hev17a, qPochhammerInf_17_34_eq hq,
      qPochhammerInf_34_34_eq hq] at hmul
    rw [qPochPM_34_68_eq]
    have hsimp :
        q ^ 8 * (qPochPM q 33 68 / (q ^ 8 * qPochPM q 1 68) -
          q ^ 8 * (qPochPM q 1 68 / qPochPM q 33 68) -
          qPochPM q 16 68 * qPochPM q 18 68 *
            (qPochhammerInf (q ^ 34) (q ^ 68) * qPochhammerInf (q ^ 68) (q ^ 68)) ^ 6 /
            (q ^ 8 * (qPochPM q 1 68 * qPochPM q 33 68) *
              (qPochPM q 17 68 *
                (qPochhammerInf (q ^ 34) (q ^ 68) * qPochhammerInf (q ^ 68) (q ^ 68))) ^ 2 *
              qPochhammerInf (q ^ 68) (q ^ 68) ^ 4)) =
        qPochPM q 33 68 / qPochPM q 1 68 -
          q ^ 16 * (qPochPM q 1 68 / qPochPM q 33 68) -
          (qPochPM q 16 68 * qPochPM q 18 68 * (qPochhammerInf (q ^ 34) (q ^ 68) ^ 2) ^ 2) /
            (qPochPM q 1 68 * qPochPM q 33 68 * qPochPM q 17 68 ^ 2) := by
      field_simp [pow_ne_zero 8 hq0, qPochPM_68_ne0 hq (r := 1), qPochPM_68_ne0 hq (r := 33),
        qPochPM_68_ne0 hq (r := 17), qPoch_68_ne0 hq (a := 34), qPoch_68_ne0 hq (a := 68)]
    rwa [hsimp] at hmul

/-- Generating-function product identity for Theorem 4.1 (Eq. (4.7)). -/
theorem eq_4_7 {q : ℂ} (hq : ‖q‖ < 1) :
    1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 1 68 * qPochPM q 34 68) ^ 2) -
        q ^ 16 *
          (1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 33 68 * qPochPM q 34 68) ^ 2)) -
        1 / (qPochPM q 1 68 * qPochPM q 17 68 * qPochPM q 33 68) ^ 2 = 0 := by
  set D : ℂ :=
    qPochPM q 1 68 * qPochPM q 16 68 * qPochPM q 18 68 * qPochPM q 33 68 * qPochPM q 34 68 ^ 2
  have hdiv := congrArg (· / D) (eq_4_6 hq)
  simp only [zero_div] at hdiv
  have heq :
      (qPochPM q 33 68 / qPochPM q 1 68 -
          q ^ 16 * (qPochPM q 1 68 / qPochPM q 33 68) -
          (qPochPM q 16 68 * qPochPM q 18 68 * qPochPM q 34 68 ^ 2) /
            (qPochPM q 1 68 * qPochPM q 33 68 * qPochPM q 17 68 ^ 2)) / D =
      1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 1 68 * qPochPM q 34 68) ^ 2) -
        q ^ 16 *
          (1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 33 68 * qPochPM q 34 68) ^ 2)) -
        1 / (qPochPM q 1 68 * qPochPM q 17 68 * qPochPM q 33 68) ^ 2 := by
    simp only [D]
    field_simp [qPochPM_68_ne0 hq (r := 1), qPochPM_68_ne0 hq (r := 16),
      qPochPM_68_ne0 hq (r := 17), qPochPM_68_ne0 hq (r := 18),
      qPochPM_68_ne0 hq (r := 33), qPochPM_68_ne0 hq (r := 34)]
  rwa [heq] at hdiv

/-- Generating-function product identity for Theorem 4.2 (Eq. (4.9)). -/
theorem eq_4_9 {q : ℂ} (hq : ‖q‖ < 1) :
    1 / (qPochPM q 32 68 * qPochPM q 34 68 * (qPochPM q 1 68 * qPochPM q 17 68) ^ 2) +
        q ^ 16 *
          (1 / (qPochPM q 32 68 * qPochPM q 34 68 * (qPochPM q 17 68 * qPochPM q 33 68) ^ 2)) =
      1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 1 68 * qPochPM q 33 68) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [qPochPM_def]
  · have hq34 : ‖q ^ 34‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
    have hphi : ramanujanPhi (-q ^ 17) =
        qPochhammerInf (q ^ 17) (q ^ 34) ^ 2 * qPochhammerInf (q ^ 34) (q ^ 34) := by
      have hab : (-q ^ 17) * (-q ^ 17) = q ^ 34 := by rw [neg_mul_neg, ← pow_add]
      rw [ramanujanPhi_def, ramanujanF_eq_qPochhammerInf (by rwa [hab]), hab, neg_neg]; ring
    have hf16 : ramanujanF (q ^ 16) (q ^ 18) =
        qPochhammerInf (-q ^ 16) (q ^ 34) * qPochhammerInf (-q ^ 18) (q ^ 34) *
          qPochhammerInf (q ^ 34) (q ^ 34) := by
      have hab : q ^ 16 * q ^ 18 = q ^ 34 := by rw [← pow_add]
      rw [ramanujanF_eq_qPochhammerInf (by rwa [hab]), hab]
    have hsq16 : qPochhammerInf (q ^ 32) (q ^ 68) =
        qPochhammerInf (q ^ 16) (q ^ 34) * qPochhammerInf (-q ^ 16) (q ^ 34) := by
      simpa using qPochhammerInf_sq_pow hq 16 34 (by norm_num)
    have hsq18 : qPochhammerInf (q ^ 36) (q ^ 68) =
        qPochhammerInf (q ^ 18) (q ^ 34) * qPochhammerInf (-q ^ 18) (q ^ 34) := by
      simpa using qPochhammerInf_sq_pow hq 18 34 (by norm_num)
    have hne_16 := qPochhammerInf_pow_ne_zero hq (a := 16) (b := 34) (by norm_num) (by norm_num)
    have hne_18 := qPochhammerInf_pow_ne_zero hq (a := 18) (b := 34) (by norm_num) (by norm_num)
    have hneg16 : qPochhammerInf (-q ^ 16) (q ^ 34) =
        qPochhammerInf (q ^ 32) (q ^ 68) / qPochhammerInf (q ^ 16) (q ^ 34) :=
      eq_div_of_mul_eq hne_16 (by rw [mul_comm, ← hsq16])
    have hneg18 : qPochhammerInf (-q ^ 18) (q ^ 34) =
        qPochhammerInf (q ^ 36) (q ^ 68) / qPochhammerInf (q ^ 18) (q ^ 34) :=
      eq_div_of_mul_eq hne_18 (by rw [mul_comm, ← hsq18])
    have hp16_18 : qPochPM q 16 68 * qPochPM q 18 68 =
        qPochhammerInf (q ^ 16) (q ^ 34) * qPochhammerInf (q ^ 18) (q ^ 34) := by
      rw [← qPochPM_16_34_eq hq, qPochPM_def]
    have hbase :
        qPochPM q 33 68 / qPochPM q 1 68 +
          q ^ 16 * (qPochPM q 1 68 / qPochPM q 33 68) =
        (qPochPM q 17 68 ^ 2 * qPochPM q 32 68 * qPochPM q 34 68) /
          (qPochPM q 16 68 * qPochPM q 18 68 * qPochPM q 1 68 * qPochPM q 33 68) := by
      have hmul := congrArg (q ^ 8 * ·) (theorem_2_2_o hq0 hq)
      rw [Y8_eq_qPochPM, hphi, hf16, ramanujanF_neg1_neg33 hq, ramanujanPsi_34 hq,
        qPochhammerInf_17_34_eq hq, hneg16, hneg18, qPochPM_1_34_eq hq,
        qPochhammerInf_34_34_eq hq] at hmul
      rw [show qPochPM q 32 68 = qPochhammerInf (q ^ 32) (q ^ 68) *
          qPochhammerInf (q ^ 36) (q ^ 68) by rw [qPochPM_def], qPochPM_34_68_eq, hp16_18]
      have hl : q ^ 8 * (1 / (q ^ 8 * (qPochPM q 1 68 / qPochPM q 33 68)) +
          q ^ 8 * (qPochPM q 1 68 / qPochPM q 33 68)) =
          qPochPM q 33 68 / qPochPM q 1 68 + q ^ 16 * (qPochPM q 1 68 / qPochPM q 33 68) := by
        field_simp [pow_ne_zero 8 hq0, qPochPM_68_ne0 hq (r := 1), qPochPM_68_ne0 hq (r := 33)]
      have hr : q ^ 8 *
          ((qPochPM q 17 68 ^ 2 *
              (qPochhammerInf (q ^ 34) (q ^ 68) * qPochhammerInf (q ^ 68) (q ^ 68)) *
              (qPochhammerInf (q ^ 32) (q ^ 68) / qPochhammerInf (q ^ 16) (q ^ 34) *
                (qPochhammerInf (q ^ 36) (q ^ 68) / qPochhammerInf (q ^ 18) (q ^ 34)) *
                (qPochhammerInf (q ^ 34) (q ^ 68) * qPochhammerInf (q ^ 68) (q ^ 68)))) /
            (q ^ 8 * (qPochhammerInf (q ^ 68) (q ^ 68) / qPochhammerInf (q ^ 34) (q ^ 68)) *
              (qPochPM q 1 68 * qPochPM q 33 68 *
                (qPochhammerInf (q ^ 34) (q ^ 68) * qPochhammerInf (q ^ 68) (q ^ 68))))) =
          (qPochPM q 17 68 ^ 2 *
              (qPochhammerInf (q ^ 32) (q ^ 68) * qPochhammerInf (q ^ 36) (q ^ 68)) *
              qPochhammerInf (q ^ 34) (q ^ 68) ^ 2) /
            (qPochhammerInf (q ^ 16) (q ^ 34) * qPochhammerInf (q ^ 18) (q ^ 34) *
              qPochPM q 1 68 * qPochPM q 33 68) := by
        field_simp [pow_ne_zero 8 hq0, qPochPM_68_ne0 hq (r := 1), qPochPM_68_ne0 hq (r := 33),
          hne_16, hne_18, qPoch_68_ne0 hq (a := 34), qPoch_68_ne0 hq (a := 68)]
      rwa [hl, hr] at hmul
    set D : ℂ :=
      qPochPM q 1 68 * qPochPM q 33 68 * qPochPM q 32 68 * qPochPM q 34 68 * qPochPM q 17 68 ^ 2
    have hdiv := congrArg (· / D) hbase
    have hl' :
        (qPochPM q 33 68 / qPochPM q 1 68 +
            q ^ 16 * (qPochPM q 1 68 / qPochPM q 33 68)) / D =
          1 / (qPochPM q 32 68 * qPochPM q 34 68 * (qPochPM q 1 68 * qPochPM q 17 68) ^ 2) +
            q ^ 16 *
              (1 / (qPochPM q 32 68 * qPochPM q 34 68 *
                (qPochPM q 17 68 * qPochPM q 33 68) ^ 2)) := by
      simp only [D]
      field_simp [qPochPM_68_ne0 hq (r := 1), qPochPM_68_ne0 hq (r := 17),
        qPochPM_68_ne0 hq (r := 32), qPochPM_68_ne0 hq (r := 33), qPochPM_68_ne0 hq (r := 34)]
    have hr' :
        ((qPochPM q 17 68 ^ 2 * qPochPM q 32 68 * qPochPM q 34 68) /
            (qPochPM q 16 68 * qPochPM q 18 68 * qPochPM q 1 68 * qPochPM q 33 68)) / D =
          1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 1 68 * qPochPM q 33 68) ^ 2) := by
      simp only [D]
      field_simp [qPochPM_68_ne0 hq (r := 1), qPochPM_68_ne0 hq (r := 16),
        qPochPM_68_ne0 hq (r := 17), qPochPM_68_ne0 hq (r := 18),
        qPochPM_68_ne0 hq (r := 32), qPochPM_68_ne0 hq (r := 33), qPochPM_68_ne0 hq (r := 34)]
    rwa [hl', hr'] at hdiv

/-! ### 5. Generating functions for $D_1, D_2, D_3, K_1, K_2, K_3$ and shift helper -/

private lemma alphaD1_periodic (k : ℕ) : alphaD1 (k + 68) = alphaD1 k := by
  change (match (k + 68) % 68 with
    | 1 | 67 => 2 | 16 | 52 | 18 | 50 => 1 | 34 => 4 | _ => 0) = _
  rw [Nat.add_mod_right]; rfl

private lemma alphaD2_periodic (k : ℕ) : alphaD2 (k + 68) = alphaD2 k := by
  change (match (k + 68) % 68 with
    | 33 | 35 => 2 | 16 | 52 | 18 | 50 => 1 | 34 => 4 | _ => 0) = _
  rw [Nat.add_mod_right]; rfl

private lemma alphaD3_periodic (k : ℕ) : alphaD3 (k + 68) = alphaD3 k := by
  change (match (k + 68) % 68 with | 1 | 67 | 17 | 51 | 33 | 35 => 2 | _ => 0) = _
  rw [Nat.add_mod_right]; rfl

private lemma alphaK1_periodic (k : ℕ) : alphaK1 (k + 68) = alphaK1 k := by
  change (match (k + 68) % 68 with
    | 1 | 67 | 17 | 51 | 34 => 2 | 32 | 36 => 1 | _ => 0) = _
  rw [Nat.add_mod_right]; rfl

private lemma alphaK2_periodic (k : ℕ) : alphaK2 (k + 68) = alphaK2 k := by
  change (match (k + 68) % 68 with
    | 17 | 51 | 33 | 35 | 34 => 2 | 32 | 36 => 1 | _ => 0) = _
  rw [Nat.add_mod_right]; rfl

private lemma alphaK3_periodic (k : ℕ) : alphaK3 (k + 68) = alphaK3 k := by
  change (match (k + 68) % 68 with
    | 1 | 67 | 33 | 35 => 2 | 16 | 52 | 18 | 50 => 1 | _ => 0) = _
  rw [Nat.add_mod_right]; rfl

private lemma genfun_D1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D1 n : ℂ) * q ^ n) =
      1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 1 68 * qPochPM q 34 68) ^ 2) := by
  rw [tsum_congr fun n ↦ by rw [D1_eq_weighted],
    tsum_weightedPartitionCount_periodic (m := 68) (by norm_num) alphaD1_periodic hq]
  let S : Finset ℕ := {0, 15, 17, 33, 49, 51, 66}
  have hout : ∀ i ∈ Finset.range 68, i ∉ S → alphaD1 (i + 1) = 0 := by decide
  rw [← Finset.prod_subset (by decide : S ⊆ Finset.range 68)
    (fun i hi hnot ↦ by rw [hout i hi hnot, pow_zero])]
  simp only [S, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hv : alphaD1 1 = 2 ∧ alphaD1 16 = 1 ∧ alphaD1 18 = 1 ∧ alphaD1 34 = 4 ∧
      alphaD1 50 = 1 ∧ alphaD1 52 = 1 ∧ alphaD1 67 = 2 := by decide
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2,
    qPochPM_def, qPochPM_def, qPochPM_def, qPochPM_def]
  norm_num
  field_simp [qPoch_68_ne0 hq (a := 1), qPoch_68_ne0 hq (a := 16), qPoch_68_ne0 hq (a := 18),
    qPoch_68_ne0 hq (a := 34), qPoch_68_ne0 hq (a := 50), qPoch_68_ne0 hq (a := 52),
    qPoch_68_ne0 hq (a := 67)]

private lemma genfun_D2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D2 n : ℂ) * q ^ n) =
      1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 33 68 * qPochPM q 34 68) ^ 2) := by
  rw [tsum_congr fun n ↦ by rw [D2_eq_weighted],
    tsum_weightedPartitionCount_periodic (m := 68) (by norm_num) alphaD2_periodic hq]
  let S : Finset ℕ := {15, 17, 32, 33, 34, 49, 51}
  have hout : ∀ i ∈ Finset.range 68, i ∉ S → alphaD2 (i + 1) = 0 := by decide
  rw [← Finset.prod_subset (by decide : S ⊆ Finset.range 68)
    (fun i hi hnot ↦ by rw [hout i hi hnot, pow_zero])]
  simp only [S, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hv : alphaD2 16 = 1 ∧ alphaD2 18 = 1 ∧ alphaD2 33 = 2 ∧ alphaD2 34 = 4 ∧
      alphaD2 35 = 2 ∧ alphaD2 50 = 1 ∧ alphaD2 52 = 1 := by decide
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2,
    qPochPM_def, qPochPM_def, qPochPM_def, qPochPM_def]
  norm_num
  field_simp [qPoch_68_ne0 hq (a := 16), qPoch_68_ne0 hq (a := 18), qPoch_68_ne0 hq (a := 33),
    qPoch_68_ne0 hq (a := 34), qPoch_68_ne0 hq (a := 35), qPoch_68_ne0 hq (a := 50),
    qPoch_68_ne0 hq (a := 52)]

private lemma genfun_D3 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D3 n : ℂ) * q ^ n) =
      1 / (qPochPM q 1 68 * qPochPM q 17 68 * qPochPM q 33 68) ^ 2 := by
  rw [tsum_congr fun n ↦ by rw [D3_eq_weighted],
    tsum_weightedPartitionCount_periodic (m := 68) (by norm_num) alphaD3_periodic hq]
  let S : Finset ℕ := {0, 16, 32, 34, 50, 66}
  have hout : ∀ i ∈ Finset.range 68, i ∉ S → alphaD3 (i + 1) = 0 := by decide
  rw [← Finset.prod_subset (by decide : S ⊆ Finset.range 68)
    (fun i hi hnot ↦ by rw [hout i hi hnot, pow_zero])]
  simp only [S, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hv : alphaD3 1 = 2 ∧ alphaD3 17 = 2 ∧ alphaD3 33 = 2 ∧ alphaD3 35 = 2 ∧
      alphaD3 51 = 2 ∧ alphaD3 67 = 2 := by decide
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2,
    qPochPM_def, qPochPM_def, qPochPM_def]
  norm_num
  field_simp [qPoch_68_ne0 hq (a := 1), qPoch_68_ne0 hq (a := 17), qPoch_68_ne0 hq (a := 33),
    qPoch_68_ne0 hq (a := 35), qPoch_68_ne0 hq (a := 51), qPoch_68_ne0 hq (a := 67)]

private lemma genfun_K1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (K1 n : ℂ) * q ^ n) =
      1 / (qPochPM q 32 68 * qPochPM q 34 68 * (qPochPM q 1 68 * qPochPM q 17 68) ^ 2) := by
  rw [tsum_congr fun n ↦ by rw [K1_eq_weighted],
    tsum_weightedPartitionCount_periodic (m := 68) (by norm_num) alphaK1_periodic hq]
  let S : Finset ℕ := {0, 16, 31, 33, 35, 50, 66}
  have hout : ∀ i ∈ Finset.range 68, i ∉ S → alphaK1 (i + 1) = 0 := by decide
  rw [← Finset.prod_subset (by decide : S ⊆ Finset.range 68)
    (fun i hi hnot ↦ by rw [hout i hi hnot, pow_zero])]
  simp only [S, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hv : alphaK1 1 = 2 ∧ alphaK1 17 = 2 ∧ alphaK1 32 = 1 ∧ alphaK1 34 = 2 ∧
      alphaK1 36 = 1 ∧ alphaK1 51 = 2 ∧ alphaK1 67 = 2 := by decide
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2,
    qPochPM_def, qPochPM_def, qPochPM_def, qPochPM_def]
  norm_num
  field_simp [qPoch_68_ne0 hq (a := 1), qPoch_68_ne0 hq (a := 17), qPoch_68_ne0 hq (a := 32),
    qPoch_68_ne0 hq (a := 34), qPoch_68_ne0 hq (a := 36), qPoch_68_ne0 hq (a := 51),
    qPoch_68_ne0 hq (a := 67)]

private lemma genfun_K2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (K2 n : ℂ) * q ^ n) =
      1 / (qPochPM q 32 68 * qPochPM q 34 68 * (qPochPM q 17 68 * qPochPM q 33 68) ^ 2) := by
  rw [tsum_congr fun n ↦ by rw [K2_eq_weighted],
    tsum_weightedPartitionCount_periodic (m := 68) (by norm_num) alphaK2_periodic hq]
  let S : Finset ℕ := {16, 31, 32, 33, 34, 35, 50}
  have hout : ∀ i ∈ Finset.range 68, i ∉ S → alphaK2 (i + 1) = 0 := by decide
  rw [← Finset.prod_subset (by decide : S ⊆ Finset.range 68)
    (fun i hi hnot ↦ by rw [hout i hi hnot, pow_zero])]
  simp only [S, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hv : alphaK2 17 = 2 ∧ alphaK2 32 = 1 ∧ alphaK2 33 = 2 ∧ alphaK2 34 = 2 ∧
      alphaK2 35 = 2 ∧ alphaK2 36 = 1 ∧ alphaK2 51 = 2 := by decide
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2,
    qPochPM_def, qPochPM_def, qPochPM_def, qPochPM_def]
  norm_num
  field_simp [qPoch_68_ne0 hq (a := 17), qPoch_68_ne0 hq (a := 32), qPoch_68_ne0 hq (a := 33),
    qPoch_68_ne0 hq (a := 34), qPoch_68_ne0 hq (a := 35), qPoch_68_ne0 hq (a := 36),
    qPoch_68_ne0 hq (a := 51)]

private lemma genfun_K3 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (K3 n : ℂ) * q ^ n) =
      1 / (qPochPM q 16 68 * qPochPM q 18 68 * (qPochPM q 1 68 * qPochPM q 33 68) ^ 2) := by
  rw [tsum_congr fun n ↦ by rw [K3_eq_weighted],
    tsum_weightedPartitionCount_periodic (m := 68) (by norm_num) alphaK3_periodic hq]
  let S : Finset ℕ := {0, 15, 17, 32, 34, 49, 51, 66}
  have hout : ∀ i ∈ Finset.range 68, i ∉ S → alphaK3 (i + 1) = 0 := by decide
  rw [← Finset.prod_subset (by decide : S ⊆ Finset.range 68)
    (fun i hi hnot ↦ by rw [hout i hi hnot, pow_zero])]
  simp only [S, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hv : alphaK3 1 = 2 ∧ alphaK3 16 = 1 ∧ alphaK3 18 = 1 ∧ alphaK3 33 = 2 ∧
      alphaK3 35 = 2 ∧ alphaK3 50 = 1 ∧ alphaK3 52 = 1 ∧ alphaK3 67 = 2 := by decide
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2, qPochPM_def, qPochPM_def, qPochPM_def, qPochPM_def]
  norm_num
  field_simp [qPoch_68_ne0 hq (a := 1), qPoch_68_ne0 hq (a := 16), qPoch_68_ne0 hq (a := 18),
    qPoch_68_ne0 hq (a := 33), qPoch_68_ne0 hq (a := 35), qPoch_68_ne0 hq (a := 50),
    qPoch_68_ne0 hq (a := 52), qPoch_68_ne0 hq (a := 67)]

private lemma summable_norm_ite_shift {c : ℕ → ℂ} {q : ℂ} (k : ℕ)
    (hc : Summable fun n : ℕ ↦ ‖c n * q ^ n‖) :
    Summable fun n : ℕ ↦ ‖(if k ≤ n then c (n - k) else 0) * q ^ n‖ := by
  rw [← summable_nat_add_iff k]
  refine (hc.mul_left ‖q ^ k‖).congr fun n ↦ ?_
  rw [ite_eq_left_iff.mpr (fun hc' ↦ absurd (Nat.le_add_left k n) hc'), Nat.add_sub_cancel,
    pow_add, ← mul_assoc, norm_mul, norm_mul, norm_mul]; ring

private lemma pow_mul_tsum_eq_tsum_ite {c : ℕ → ℂ} {q : ℂ} (k : ℕ)
    (hc : Summable fun n : ℕ ↦ c n * q ^ n) :
    q ^ k * (∑' n : ℕ, c n * q ^ n) =
      ∑' n : ℕ, (if k ≤ n then c (n - k) else 0) * q ^ n := by
  let g : ℕ → ℂ := fun n ↦ (if k ≤ n then c (n - k) else 0) * q ^ n
  have hshift : (fun n : ℕ ↦ g (n + k)) = fun n ↦ q ^ k * (c n * q ^ n) := by
    ext n
    simp only [g, ite_eq_left_iff.mpr (fun hc' ↦ absurd (Nat.le_add_left k n) hc'),
      Nat.add_sub_cancel]
    rw [pow_add]; ring
  have hfin : (∑ i ∈ Finset.range k, g i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [g, Nat.not_le_of_lt (Finset.mem_range.mp hi)]
  have hhas : HasSum g (q ^ k * ∑' n : ℕ, c n * q ^ n) := by
    rw [← hasSum_nat_add_iff' k, hfin, sub_zero, hshift]
    exact hc.hasSum.mul_left (q ^ k)
  exact hhas.tsum_eq.symm

private lemma summable_norm_count_68 {f α : ℕ → ℕ}
    (hf : ∀ n, f n = weightedPartitionCount α n) (hper : ∀ k, α (k + 68) = α k)
    {q : ℂ} (hq : ‖q‖ < 1) : Summable fun k : ℕ ↦ ‖(f k : ℂ) * q ^ k‖ :=
  (summable_norm_complex_weightedPartitionCount_mul_pow
    (hasPolyWeightGrowth_of_periodic (m := 68) (by norm_num) hper) hq).congr fun k ↦ by rw [hf]

/-! ### 6. Theorem 4.1, Example 4.1, and $n = 34$ literal counterexample -/

/-- Generating-function identity for Theorem 4.1 (Eq. (4.8)):
$\sum_{n=0}^\infty D_1(n) q^n - q^{16} \sum_{n=0}^\infty D_2(n) q^n -
\sum_{n=0}^\infty D_3(n) q^n = 0$. -/
theorem eq_4_8 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (D1 n : ℂ) * q ^ n) - q ^ 16 * (∑' n : ℕ, (D2 n : ℂ) * q ^ n) -
      (∑' n : ℕ, (D3 n : ℂ) * q ^ n) = 0 := by
  rw [genfun_D1 hq, genfun_D2 hq, genfun_D3 hq]
  exact eq_4_7 hq

/-- Theorem 4.1 (repaired to match Eq. (4.7)): for all $n \ge 16$,
$D_1(n) = D_2(n - 16) + D_3(n)$. -/
theorem theorem_4_1 (n : ℕ) (hn : 16 ≤ n) : D1 n = D2 (n - 16) + D3 n := by
  let a : ℕ → ℂ := fun k ↦
    (D1 k : ℂ) - (if 16 ≤ k then (D2 (k - 16) : ℂ) else 0) - (D3 k : ℂ)
  have hsum_a : ∀ q : ℂ, ‖q‖ < 1 → Summable fun k : ℕ ↦ ‖a k * q ^ k‖ := fun q hq ↦ by
    have h1 := summable_norm_count_68 D1_eq_weighted alphaD1_periodic hq
    have h2 := summable_norm_ite_shift 16
      (summable_norm_count_68 D2_eq_weighted alphaD2_periodic hq)
    have h3 := summable_norm_count_68 D3_eq_weighted alphaD3_periodic hq
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ((h1.add h2).add h3)
    rw [show a k * q ^ k = ((D1 k : ℂ) * q ^ k -
        (if 16 ≤ k then (D2 (k - 16) : ℂ) else 0) * q ^ k) - (D3 k : ℂ) * q ^ k by
      simp only [a]; ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hzero_a : ∀ q : ℂ, ‖q‖ < 1 → (∑' k : ℕ, a k * q ^ k) = 0 := fun q hq ↦ by
    have hs1 := (summable_norm_count_68 D1_eq_weighted alphaD1_periodic hq).of_norm
    have hs2' := (summable_norm_count_68 D2_eq_weighted alphaD2_periodic hq)
    have hs2 := (summable_norm_ite_shift 16 hs2').of_norm
    have hs3 := (summable_norm_count_68 D3_eq_weighted alphaD3_periodic hq).of_norm
    rw [show (fun k : ℕ ↦ a k * q ^ k) = fun k ↦ ((D1 k : ℂ) * q ^ k -
        (if 16 ≤ k then (D2 (k - 16) : ℂ) else 0) * q ^ k) - (D3 k : ℂ) * q ^ k by
      ext k; simp only [a]; ring]
    rw [(hs1.sub hs2).tsum_sub hs3, hs1.tsum_sub hs2,
      ← pow_mul_tsum_eq_tsum_ite 16 hs2'.of_norm]
    exact eq_4_8 hq
  have han := eq_zero_of_tsum_pow_eq_zero hsum_a hzero_a n
  simp only [a, ite_eq_left_iff.mpr (fun hc ↦ absurd hn hc)] at han
  exact Nat.cast_injective (show (D1 n : ℂ) = ((D2 (n - 16) + D3 n : ℕ) : ℂ) by
    push_cast; linear_combination han)

/-- Integer-subtraction form of Theorem 4.1: for all $n \ge 16$,
$D_1(n) - D_2(n - 16) - D_3(n) = 0$. -/
theorem theorem_4_1_int (n : ℕ) (hn : 16 ≤ n) :
    (D1 n : ℤ) - D2 (n - 16) - D3 n = 0 := by
  have h := theorem_4_1 n hn; omega

/-- Example 4.1 at $n = 16$: $D_1(16) = 18$, $D_2(0) = 1$, and $D_3(16) = 17$. -/
theorem example_4_1 : D1 16 = 18 ∧ D2 0 = 1 ∧ D3 16 = 17 := by
  refine ⟨?_, D2_zero, ?_⟩
  · rw [D1_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  · rw [D3_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel

/-- Concrete $n = 34$ counterexample to the literal prose wording of Theorem 4.1 (which assigns
only $2$ colors instead of $4$ to parts $\equiv 34 \pmod{68}$):
$D_1^{\mathrm{lit}}(34) = 77$, $D_2^{\mathrm{lit}}(18) = 1$, $D_3(34) = 78$, so
$D_1^{\mathrm{lit}}(34) - D_2^{\mathrm{lit}}(18) - D_3(34) = -2$. -/
theorem theorem_4_1_literal_counterexample :
    D1Literal 34 = 77 ∧ D2Literal 18 = 1 ∧ D3 34 = 78 ∧
      (D1Literal 34 : ℤ) - D2Literal 18 - D3 34 = -2 := by
  have h1 : D1Literal 34 = 77 := by
    rw [D1Literal_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  have h2 : D2Literal 18 = 1 := by
    rw [D2Literal_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  have h3 : D3 34 = 78 := by
    rw [D3_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  exact ⟨h1, h2, h3, by omega⟩

/-- Disproof of the literal prose wording of Theorem 4.1 (witnessed at $n = 34$). -/
theorem theorem_4_1_literal_false :
    ¬ (∀ n : ℕ, 16 ≤ n → (D1Literal n : ℤ) - D2Literal (n - 16) - D3 n = 0) := by
  intro hall
  have h34 := hall 34 (by omega)
  have hce := theorem_4_1_literal_counterexample.2.2.2
  norm_num at h34; omega

/-! ### 7. Theorem 4.2, Example 4.2, and $n = 34$ literal counterexample -/

/-- Generating-function identity for Theorem 4.2 (Eq. (4.10)):
$\sum_{n=0}^\infty K_1(n) q^n + q^{16} \sum_{n=0}^\infty K_2(n) q^n =
\sum_{n=0}^\infty K_3(n) q^n$. -/
theorem eq_4_10 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (K1 n : ℂ) * q ^ n) + q ^ 16 * (∑' n : ℕ, (K2 n : ℂ) * q ^ n) =
      ∑' n : ℕ, (K3 n : ℂ) * q ^ n := by
  rw [genfun_K1 hq, genfun_K2 hq, genfun_K3 hq]
  exact eq_4_9 hq

/-- Theorem 4.2 (repaired to match Eq. (4.9)): for all $n \ge 16$,
$K_1(n) + K_2(n - 16) = K_3(n)$. -/
theorem theorem_4_2 (n : ℕ) (hn : 16 ≤ n) : K1 n + K2 (n - 16) = K3 n := by
  let a : ℕ → ℂ := fun k ↦
    (K1 k : ℂ) + (if 16 ≤ k then (K2 (k - 16) : ℂ) else 0) - (K3 k : ℂ)
  have hsum_a : ∀ q : ℂ, ‖q‖ < 1 → Summable fun k : ℕ ↦ ‖a k * q ^ k‖ := fun q hq ↦ by
    have h1 := summable_norm_count_68 K1_eq_weighted alphaK1_periodic hq
    have h2 := summable_norm_ite_shift 16
      (summable_norm_count_68 K2_eq_weighted alphaK2_periodic hq)
    have h3 := summable_norm_count_68 K3_eq_weighted alphaK3_periodic hq
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ((h1.add h2).add h3)
    rw [show a k * q ^ k = ((K1 k : ℂ) * q ^ k +
        (if 16 ≤ k then (K2 (k - 16) : ℂ) else 0) * q ^ k) - (K3 k : ℂ) * q ^ k by
      simp only [a]; ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hzero_a : ∀ q : ℂ, ‖q‖ < 1 → (∑' k : ℕ, a k * q ^ k) = 0 := fun q hq ↦ by
    have hs1 := (summable_norm_count_68 K1_eq_weighted alphaK1_periodic hq).of_norm
    have hs2' := (summable_norm_count_68 K2_eq_weighted alphaK2_periodic hq)
    have hs2 := (summable_norm_ite_shift 16 hs2').of_norm
    have hs3 := (summable_norm_count_68 K3_eq_weighted alphaK3_periodic hq).of_norm
    rw [show (fun k : ℕ ↦ a k * q ^ k) = fun k ↦ ((K1 k : ℂ) * q ^ k +
        (if 16 ≤ k then (K2 (k - 16) : ℂ) else 0) * q ^ k) - (K3 k : ℂ) * q ^ k by
      ext k; simp only [a]; ring]
    rw [(hs1.add hs2).tsum_sub hs3, hs1.tsum_add hs2,
      ← pow_mul_tsum_eq_tsum_ite 16 hs2'.of_norm]
    exact sub_eq_zero.mpr (eq_4_10 hq)
  have han := eq_zero_of_tsum_pow_eq_zero hsum_a hzero_a n
  simp only [a, ite_eq_left_iff.mpr (fun hc ↦ absurd hn hc)] at han
  exact Nat.cast_injective (show ((K1 n + K2 (n - 16) : ℕ) : ℂ) = (K3 n : ℂ) by
    push_cast; linear_combination han)

/-- Example 4.2 at $n = 18$: $K_1(18) = 23$, $K_2(2) = 0$, and $K_3(18) = 23$. -/
theorem example_4_2 : K1 18 = 23 ∧ K2 2 = 0 ∧ K3 18 = 23 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [K1_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  · rw [K2_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  · rw [K3_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel

/-- Concrete $n = 34$ counterexample to the literal prose wording of Theorem 4.2 (which assigns
only $1$ color instead of $2$ to parts $\equiv 34 \pmod{68}$):
$K_1^{\mathrm{lit}}(34) = 78$, $K_2^{\mathrm{lit}}(18) = 0$, $K_3(34) = 79$, so
$K_1^{\mathrm{lit}}(34) + K_2^{\mathrm{lit}}(18) \neq K_3(34)$. -/
theorem theorem_4_2_literal_counterexample :
    K1Literal 34 = 78 ∧ K2Literal 18 = 0 ∧ K3 34 = 79 ∧
      K1Literal 34 + K2Literal 18 ≠ K3 34 := by
  have h1 : K1Literal 34 = 78 := by
    rw [K1Literal_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  have h2 : K2Literal 18 = 0 := by
    rw [K2Literal_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  have h3 : K3 34 = 79 := by
    rw [K3_eq_weighted, ← weightedPartitionCompute_eq]; decide +kernel
  exact ⟨h1, h2, h3, by omega⟩

/-- Disproof of the literal prose wording of Theorem 4.2 (witnessed at $n = 34$). -/
theorem theorem_4_2_literal_false :
    ¬ (∀ n : ℕ, 16 ≤ n → K1Literal n + K2Literal (n - 16) = K3 n) := by
  intro hall
  have h34 := hall 34 (by omega)
  have hce := theorem_4_2_literal_counterexample.2.2.2
  norm_num at h34
  exact hce h34

end Papers.arxiv_2605_28841
