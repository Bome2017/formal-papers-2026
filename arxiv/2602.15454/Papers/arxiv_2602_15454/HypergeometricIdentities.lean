module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15454.AnalyticQSeries

/-!
# $q$-Hypergeometric Identities for $DE_{\ge k}(m)$ and $DE_k(m)$

Formalization of **Theorem 1 (`\ref{t1}`, `\eqref{t1e}`)** and **Theorem 2 (`\ref{t2}`,
`\eqref{t2e}`)** of Bardhan--Saikia (`arXiv:2602.15454`), proved on `{q : ℂ // ‖q‖ < 1}` by
expanding `(q; q)_{2n+k-1} = (q; q)_∞ / (q^{2n+k}; q)_∞`, applying the $q$-binomial theorem
`\eqref{ie3}`, interchanging the double summation via Fubini's theorem, and splitting the index
by parity.

## Main declarations

- `theorem_one`: Theorem 1 (`\ref{t1}`, `\eqref{t1e}`) expressing the generating function of
  $DE_{\ge k}(m)$ in terms of a ${}_2\phi_1$-type $q$-hypergeometric series.
- `theorem_two`: Theorem 2 (`\ref{t2}`, `\eqref{t2e}`) expressing the generating function of
  $DE_k(m)$ in terms of a $q$-hypergeometric series.
-/

@[expose] public section

namespace Papers.arxiv_2602_15454

private lemma norm_pow_lt_one' {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm

private lemma qPochhammerInf_real_pos_of_le {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < TauCeti.qPochhammerInf a r := by
  have ha_norm : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0]
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hne : TauCeti.qPochhammerInf a r ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr_norm ha_norm
  have hnn : 0 ≤ TauCeti.qPochhammerInf a r := by
    refine ge_of_tendsto' (TauCeti.tendsto_qPochhammer hr_norm a) fun n ↦ ?_
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_nonneg fun j _ ↦ ?_
    have hj : a * r ^ j ≤ 1 :=
      (mul_le_of_le_one_right ha0 (pow_le_one₀ hr0 hr1.le)).trans ha1.le
    linarith
  exact lt_of_le_of_ne hnn hne.symm

private lemma qPochhammerInf_real_le_norm_qPochhammer {a0 r0 : ℝ} (ha0 : 0 ≤ a0) (ha1 : a0 < 1)
    (hr0 : 0 ≤ r0) (hr1 : r0 < 1) {a q : ℂ} (ha : ‖a‖ ≤ a0) (hq : ‖q‖ ≤ r0) (n : ℕ) :
    TauCeti.qPochhammerInf a0 r0 ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hr_norm : ‖r0‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hantitone : Antitone (TauCeti.qPochhammer a0 r0) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hnn : 0 ≤ TauCeti.qPochhammer a0 r0 k := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_nonneg fun j _ ↦ ?_
      have hj : a0 * r0 ^ j ≤ 1 :=
        (mul_le_of_le_one_right ha0 (pow_le_one₀ hr0 hr1.le)).trans ha1.le
      linarith
    have hle1 : 1 - a0 * r0 ^ k ≤ 1 := by
      have : 0 ≤ a0 * r0 ^ k := by positivity
      linarith
    exact mul_le_of_le_one_right hnn hle1
  have h2 : TauCeti.qPochhammer a0 r0 n ≤ ‖TauCeti.qPochhammer a q n‖ := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, norm_mul]
      have hj : a0 * r0 ^ k ≤ 1 :=
        (mul_le_of_le_one_right ha0 (pow_le_one₀ hr0 hr1.le)).trans ha1.le
      have hle : 1 - a0 * r0 ^ k ≤ ‖1 - a * q ^ k‖ := by
        refine (norm_sub_norm_le 1 (a * q ^ k)).trans' ?_
        rw [norm_one, norm_mul, norm_pow]
        linarith [mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg q) hq k)
          (pow_nonneg (norm_nonneg q) k) ha0]
      exact mul_le_mul ih hle (by linarith) (norm_nonneg _)
  have h1 : TauCeti.qPochhammerInf a0 r0 ≤ TauCeti.qPochhammer a0 r0 n :=
    hantitone.le_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm a0) n
  exact h1.trans h2

private lemma qPochhammerInf_real_le_norm_qPochhammerInf {a0 r0 : ℝ} (ha0 : 0 ≤ a0) (ha1 : a0 < 1)
    (hr0 : 0 ≤ r0) (hr1 : r0 < 1) {a q : ℂ} (hq1 : ‖q‖ < 1) (ha : ‖a‖ ≤ a0) (hq : ‖q‖ ≤ r0) :
    TauCeti.qPochhammerInf a0 r0 ≤ ‖TauCeti.qPochhammerInf a q‖ :=
  ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq1 a).norm fun n ↦
    qPochhammerInf_real_le_norm_qPochhammer ha0 ha1 hr0 hr1 ha hq n

private lemma tsum_qPochhammer_two_mul_add_div_qPochhammer_four
    {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ,
      TauCeti.qPochhammer q q (2 * n + k - 1) * q ^ (s * n) /
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
      TauCeti.qPochhammerInf q q *
        ∑' m : ℕ,
          q ^ (m * k) /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + s)) (q ^ 4)) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one' hq (by decide)
  have hpos1 : 0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ :=
    qPochhammerInf_real_pos_of_le (norm_nonneg q) hq (norm_nonneg q) hq
  have hpos4 : 0 < TauCeti.qPochhammerInf ‖q ^ 4‖ ‖q ^ 4‖ :=
    qPochhammerInf_real_pos_of_le (norm_nonneg _) hq4 (norm_nonneg _) hq4
  have hterm : ∀ n : ℕ,
      TauCeti.qPochhammer q q (2 * n + k - 1) * q ^ (s * n) /
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) n =
      TauCeti.qPochhammerInf q q *
        ∑' m : ℕ,
          q ^ (s * n + (2 * n + k) * m) /
            (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n * TauCeti.qPochhammer q q m) := by
    intro n
    have hzn : ‖q ^ (2 * n + k)‖ < 1 := norm_pow_lt_one' hq (by omega)
    have hne_inf : TauCeti.qPochhammerInf (q ^ (2 * n + k)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hzn
    have hsplit : TauCeti.qPochhammer q q (2 * n + k - 1) =
        TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ (2 * n + k)) q := by
      refine eq_div_of_mul_eq hne_inf ?_
      have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (2 * n + k - 1)
      rw [← pow_succ', show (2 * n + k - 1) + 1 = 2 * n + k by omega] at hinf
      exact hinf.symm
    have hbin : (TauCeti.qPochhammerInf (q ^ (2 * n + k)) q)⁻¹ =
        ∑' m : ℕ, q ^ ((2 * n + k) * m) / TauCeti.qPochhammer q q m := by
      have hb := QCalculus.tsum_qBinomial (0 : ℂ) hq hzn
      simp only [zero_mul, TauCeti.qPochhammerInf_zero_left, TauCeti.qPochhammer_zero_left,
        ← pow_mul, div_eq_inv_mul, mul_one] at hb ⊢
      exact hb.symm
    rw [hsplit, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, hbin, ← tsum_mul_left, ← tsum_mul_right,
      ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [pow_add]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  have hsumm : Summable fun p : ℕ × ℕ ↦
      q ^ (s * p.1 + (2 * p.1 + k) * p.2) /
        (TauCeti.qPochhammer (q ^ 4) (q ^ 4) p.1 * TauCeti.qPochhammer q q p.2) := by
    refine Summable.of_norm ?_
    set C := (TauCeti.qPochhammerInf ‖q ^ 4‖ ‖q ^ 4‖ * TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹
    have hmaj : Summable fun p : ℕ × ℕ ↦ C * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) :=
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨n, m⟩ ↦ ?_) hmaj
    rw [norm_div, norm_mul, norm_pow]
    have hd4 : TauCeti.qPochhammerInf ‖q ^ 4‖ ‖q ^ 4‖ ≤
        ‖TauCeti.qPochhammer (q ^ 4) (q ^ 4) n‖ :=
      qPochhammerInf_real_le_norm_qPochhammer
        (norm_nonneg _) hq4 (norm_nonneg _) hq4 le_rfl le_rfl n
    have hd1 : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ ‖TauCeti.qPochhammer q q m‖ :=
      qPochhammerInf_real_le_norm_qPochhammer (norm_nonneg q) hq (norm_nonneg q) hq le_rfl le_rfl m
    have hpow : ‖q‖ ^ (s * n + (2 * n + k) * m) ≤ ‖q‖ ^ n * ‖q‖ ^ m := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖q‖ ^ (s * n + (2 * n + k) * m) /
          (‖TauCeti.qPochhammer (q ^ 4) (q ^ 4) n‖ * ‖TauCeti.qPochhammer q q m‖)
        ≤ (‖q‖ ^ n * ‖q‖ ^ m) /
            (TauCeti.qPochhammerInf ‖q ^ 4‖ ‖q ^ 4‖ * TauCeti.qPochhammerInf ‖q‖ ‖q‖) :=
          div_le_div₀ (by positivity) hpow (mul_pos hpos4 hpos1)
            (mul_le_mul hd4 hd1 hpos1.le (norm_nonneg _))
      _ = C * (‖q‖ ^ n * ‖q‖ ^ m) := by ring
  have hcomm := hsumm.tsum_comm'
    (fun b ↦ hsumm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)
    (fun c ↦ hsumm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)
  dsimp only [Function.comp_apply] at hcomm
  rw [← hcomm]
  refine tsum_congr fun m ↦ ?_
  have hzm : ‖q ^ (2 * m + s)‖ < 1 := norm_pow_lt_one' hq (by omega)
  have hbin := QCalculus.tsum_qBinomial (0 : ℂ) hq4 hzm
  simp only [zero_mul, TauCeti.qPochhammerInf_zero_left, TauCeti.qPochhammer_zero_left,
    ← pow_mul, div_eq_inv_mul, mul_one] at hbin
  have hrew : (∑' n : ℕ,
      q ^ (s * n + (2 * n + k) * m) /
        (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n * TauCeti.qPochhammer q q m)) =
      (q ^ (m * k) / TauCeti.qPochhammer q q m) *
        ∑' n : ℕ, (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)⁻¹ * q ^ ((2 * m + s) * n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show s * n + (2 * n + k) * m = m * k + (2 * m + s) * n by ring, pow_add]
    ring
  rw [hrew, hbin]
  ring

private lemma tsum_even_add_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' r : ℕ, f (2 * r)) + (∑' r : ℕ, f (2 * r + 1)) = ∑' m : ℕ, f m := by
  let eEven : ℕ ≃ ({m : ℕ | Even m} : Set ℕ) :=
    { toFun := fun r ↦ ⟨2 * r, even_two_mul r⟩
      invFun := fun m ↦ m.1 / 2
      left_inv := fun r ↦ by dsimp only; omega
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by obtain ⟨r, rfl⟩ := hm; dsimp only; omega) }
  let eOdd : ℕ ≃ (({m : ℕ | Even m} : Set ℕ)ᶜ : Set ℕ) :=
    { toFun := fun r ↦ ⟨2 * r + 1, by simp⟩
      invFun := fun m ↦ (m.1 - 1) / 2
      left_inv := fun r ↦ by dsimp only; omega
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.not_even_iff_odd] at hm
        obtain ⟨r, rfl⟩ := hm
        dsimp only
        omega) }
  have h1 : (∑' r : ℕ, f (2 * r)) = ∑' x : ({m : ℕ | Even m} : Set ℕ), f x.1 :=
    eEven.tsum_eq (fun x ↦ f x.1)
  have h2 : (∑' r : ℕ, f (2 * r + 1)) = ∑' x : (({m : ℕ | Even m} : Set ℕ)ᶜ : Set ℕ), f x.1 :=
    eOdd.tsum_eq (fun x ↦ f x.1)
  rw [h1, h2]
  exact hf.tsum_subtype_add_tsum_subtype_compl {m : ℕ | Even m}

/-- **Theorem 1 (`\ref{t1}`, `\eqref{t1e}`)** of Bardhan--Saikia: for `k ≥ 1` and `‖q‖ < 1`,
$$\sum_{m \ge 0} DE_{\ge k}(m) q^m =
  \frac{(q^4; q^4)_\infty (q; q)_{k - 1}}{(q; q)_\infty}
    \sum_{n \ge 0} \frac{(q^k; q^2)_n (q^{k + 1}; q^2)_n q^{2n}}{(q^4; q^4)_n} -
  \frac{(q^4; q^4)_\infty}{(1 + q) (q; q)_\infty} \cdot
    \frac{(q^2; q^2)_{k - 1}}{(-q^3; q^2)_{k - 1}}.$$ -/
theorem theorem_one {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (deGeCount k m : ℂ) * q ^ m) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * TauCeti.qPochhammer q q (k - 1) /
          TauCeti.qPochhammerInf q q) *
        (∑' n : ℕ,
          TauCeti.qPochhammer (q ^ k) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (k + 1)) (q ^ 2) n * q ^ (2 * n) /
            TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) -
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / ((1 + q) * TauCeti.qPochhammerInf q q)) *
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
          TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) (k - 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one' hq (by decide)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one' hq (by decide)
  have hq2k : ‖q ^ (2 * k)‖ < 1 := norm_pow_lt_one' hq (by omega)
  have hq1_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq2_inf_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hq4_inf_ne : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hq2_q4_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq2
  have hnegq_q2_ne : TauCeti.qPochhammerInf (-q) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])
  have h1pq_ne : 1 + q ≠ 0 := fun h ↦ by
    have : q = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one] at hq
    exact lt_irrefl 1 hq
  have hnegq3_fin_ne : TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) (k - 1) ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ h
    have hlt : ‖-(q ^ 3) * (q ^ 2) ^ j‖ < 1 := by
      rw [norm_mul, norm_neg, norm_pow, norm_pow]
      exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) 3)
        (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt
        (pow_lt_one₀ (norm_nonneg q) hq (by decide))
    rw [h, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hq2k_inf_ne : TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2k
  have hnum_eq : (∑' n : ℕ,
      TauCeti.qPochhammer (q ^ k) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (k + 1)) (q ^ 2) n * q ^ (2 * n) /
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) *
      TauCeti.qPochhammer q q (k - 1) =
      ∑' n : ℕ,
        TauCeti.qPochhammer q q (2 * n + k - 1) * q ^ (2 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n := by
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hadd := TauCeti.qPochhammer_add q q (k - 1) (2 * n)
    have htwo := QCalculus.qPochhammer_two_mul (q ^ k) q n
    rw [show q * q ^ (k - 1) = q ^ k by rw [← pow_succ', Nat.sub_add_cancel hk],
      show k - 1 + 2 * n = 2 * n + k - 1 by omega] at hadd
    rw [show q ^ k * q = q ^ (k + 1) by ring] at htwo
    rw [hadd, htwo]
    ring
  have hfub := tsum_qPochhammer_two_mul_add_div_qPochhammer_four hk (by decide : 1 ≤ 2) hq
  have hpos1 : 0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ :=
    qPochhammerInf_real_pos_of_le (norm_nonneg q) hq (norm_nonneg q) hq
  have hpos24 : 0 < TauCeti.qPochhammerInf ‖q ^ 2‖ ‖q ^ 4‖ :=
    qPochhammerInf_real_pos_of_le (norm_nonneg _) hq2 (norm_nonneg _) hq4
  have hsumm_m : Summable fun m : ℕ ↦
      q ^ (m * k) /
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + 2)) (q ^ 4)) := by
    refine Summable.of_norm ?_
    set C := (TauCeti.qPochhammerInf ‖q‖ ‖q‖ * TauCeti.qPochhammerInf ‖q ^ 2‖ ‖q ^ 4‖)⁻¹
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    rw [norm_div, norm_mul, norm_pow]
    have hd1 : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ ‖TauCeti.qPochhammer q q m‖ :=
      qPochhammerInf_real_le_norm_qPochhammer (norm_nonneg q) hq (norm_nonneg q) hq le_rfl le_rfl m
    have hd24 : TauCeti.qPochhammerInf ‖q ^ 2‖ ‖q ^ 4‖ ≤
        ‖TauCeti.qPochhammerInf (q ^ (2 * m + 2)) (q ^ 4)‖ :=
      qPochhammerInf_real_le_norm_qPochhammerInf (norm_nonneg _) hq2 (norm_nonneg _) hq4 hq4
        (by rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
        le_rfl
    have hpow : ‖q‖ ^ (m * k) ≤ ‖q‖ ^ m :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖q‖ ^ (m * k) /
          (‖TauCeti.qPochhammer q q m‖ * ‖TauCeti.qPochhammerInf (q ^ (2 * m + 2)) (q ^ 4)‖)
        ≤ ‖q‖ ^ m /
            (TauCeti.qPochhammerInf ‖q‖ ‖q‖ * TauCeti.qPochhammerInf ‖q ^ 2‖ ‖q ^ 4‖) :=
          div_le_div₀ (by positivity) hpow (mul_pos hpos1 hpos24)
            (mul_le_mul hd1 hd24 hpos24.le (norm_nonneg _))
      _ = C * ‖q‖ ^ m := by ring
  rw [← tsum_even_add_odd hsumm_m] at hfub
  have heven_part :
      (∑' r : ℕ,
        q ^ (2 * r * k) /
          (TauCeti.qPochhammer q q (2 * r) *
            TauCeti.qPochhammerInf (q ^ (2 * (2 * r) + 2)) (q ^ 4))) =
      TauCeti.qPochhammerInf (-(q ^ (2 * k + 1))) (q ^ 2) /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) *
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2)) := by
    have hrew : ∀ r : ℕ,
        q ^ (2 * r * k) /
          (TauCeti.qPochhammer q q (2 * r) *
            TauCeti.qPochhammerInf (q ^ (2 * (2 * r) + 2)) (q ^ 4)) =
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 4))⁻¹ *
          (TauCeti.qPochhammer (-q) (q ^ 2) r /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * (q ^ (2 * k)) ^ r) := by
      intro r
      have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq4 (q ^ 2) r
      rw [show q ^ 2 * (q ^ 4) ^ r = q ^ (2 * (2 * r) + 2) by
        rw [← pow_mul]; ring] at hinf
      have hsq := QCalculus.qPochhammer_sq_sq q (q ^ 2) r
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
      have htwo := QCalculus.qPochhammer_two_mul q q r
      rw [show q * q = q ^ 2 by ring] at htwo
      have hnegq_ne : TauCeti.qPochhammer (-q) (q ^ 2) r ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro j _ h
        have hlt : ‖-q * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_neg, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg q)
            (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt hq
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hq_q2_ne : TauCeti.qPochhammer q (q ^ 2) r ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro j _ h
        have hlt : ‖q * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg q)
            (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt hq
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      rw [hinf, hsq, htwo, ← pow_mul, show 2 * k * r = 2 * r * k by ring]
      field_simp [hq2_q4_ne, hq_q2_ne, hnegq_ne]
    simp_rw [hrew, tsum_mul_left]
    have hbin := QCalculus.tsum_qBinomial (-q) hq2 hq2k
    rw [hbin, show -q * q ^ (2 * k) = -(q ^ (2 * k + 1)) by ring]
    ring
  have hodd_part :
      (∑' r : ℕ,
        q ^ ((2 * r + 1) * k) /
          (TauCeti.qPochhammer q q (2 * r + 1) *
            TauCeti.qPochhammerInf (q ^ (2 * (2 * r + 1) + 2)) (q ^ 4))) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ *
        ∑' m : ℕ, (deGeCount k m : ℂ) * q ^ m := by
    have hrew : ∀ r : ℕ,
        q ^ ((2 * r + 1) * k) /
          (TauCeti.qPochhammer q q (2 * r + 1) *
            TauCeti.qPochhammerInf (q ^ (2 * (2 * r + 1) + 2)) (q ^ 4)) =
        (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) r * q ^ ((2 * r + 1) * k) /
            TauCeti.qPochhammer q (q ^ 2) (r + 1)) := by
      intro r
      have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq4 (q ^ 4) r
      rw [show q ^ 4 * (q ^ 4) ^ r = q ^ (2 * (2 * r + 1) + 2) by
        rw [← pow_mul]; ring] at hinf
      have hsq := QCalculus.qPochhammer_sq_sq (q ^ 2) (q ^ 2) r
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
      have htwo := QCalculus.qPochhammer_two_mul q q (r + 1)
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, TauCeti.qPochhammer_succ q q (2 * r + 1),
        show q * q ^ (2 * r + 1) = q ^ (2 * r + 2) by ring,
        show q * q = q ^ 2 by ring] at htwo
      have hq2_q2_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 r
      have hnegq2_ne : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) r ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro j _ h
        have hlt : ‖-(q ^ 2) * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_neg, norm_pow, norm_pow]
          exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) 2)
            (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt
            (pow_lt_one₀ (norm_nonneg q) hq (by decide))
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have h1mq2r_ne : 1 - q ^ (2 * r + 2) ≠ 0 := by
        intro h0
        have hlt : ‖q ^ (2 * r + 2)‖ < 1 := norm_pow_lt_one' hq (by omega)
        rw [← sub_eq_zero.mp h0] at hlt
        norm_num at hlt
      have hq_q2_ne : TauCeti.qPochhammer q (q ^ 2) (r + 1) ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro j _ h
        have hlt : ‖q * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg q)
            (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt hq
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      rw [hinf, hsq]
      have hodd_step : TauCeti.qPochhammer q q (2 * r + 1) =
          TauCeti.qPochhammer q (q ^ 2) (r + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) r := by
        apply mul_right_cancel₀ h1mq2r_ne
        calc TauCeti.qPochhammer q q (2 * r + 1) * (1 - q ^ (2 * r + 2))
            = TauCeti.qPochhammer q (q ^ 2) (r + 1) *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r + 1) := htwo
          _ = TauCeti.qPochhammer q (q ^ 2) (r + 1) *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * (1 - q ^ (2 * r + 2)) := by
              rw [TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) r, ← pow_mul]
              ring
      rw [hodd_step]
      field_simp [hq4_inf_ne, hq2_q2_ne, hq_q2_ne, hnegq2_ne]
    simp_rw [hrew, tsum_mul_left, tsum_deGeCount_mul_pow hk hq]
  have heven_simp :
      TauCeti.qPochhammerInf q q *
        (TauCeti.qPochhammerInf (-(q ^ (2 * k + 1))) (q ^ 2) /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) *
            TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2))) =
      (1 + q)⁻¹ *
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
          TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) (k - 1)) := by
    have h1 := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
    rw [show q * q = q ^ 2 by ring] at h1
    have h2 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
    have h3 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-q) k
    rw [← Nat.sub_add_cancel hk, TauCeti.qPochhammer_succ_left] at h3
    rw [sub_neg_eq_add,
      show -q * q ^ 2 = -(q ^ 3) by ring,
      show -q * (q ^ 2) ^ (k - 1 + 1) = -(q ^ (2 * k + 1)) by
        rw [Nat.sub_add_cancel hk, ← pow_mul]; ring] at h3
    have h4 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) (k - 1)
    rw [show q ^ 2 * (q ^ 2) ^ (k - 1) = q ^ (2 * k) by
      rw [← pow_mul, ← pow_add]; congr 1; omega] at h4
    have hq_q2_inf_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
    have hnegq2k1_inf_ne : TauCeti.qPochhammerInf (-(q ^ (2 * k + 1))) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_neg]; exact norm_pow_lt_one' hq (by omega))
    rw [h1, h2, h3, h4]
    field_simp [hq2_q4_ne, hnegq_q2_ne, h1pq_ne, hnegq3_fin_ne, hq2k_inf_ne,
      hq_q2_inf_ne, hnegq2k1_inf_ne]
  rw [heven_part, hodd_part, mul_add, heven_simp, ← hnum_eq] at hfub
  have hfin : (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
      ((∑' n : ℕ,
        TauCeti.qPochhammer (q ^ k) (q ^ 2) n *
          TauCeti.qPochhammer (q ^ (k + 1)) (q ^ 2) n * q ^ (2 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) *
        TauCeti.qPochhammer q q (k - 1)) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
        ((1 + q)⁻¹ *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) (k - 1)) +
          TauCeti.qPochhammerInf q q *
            ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ *
              ∑' m : ℕ, (deGeCount k m : ℂ) * q ^ m)) :=
    congrArg ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) * ·) hfub
  calc (∑' m : ℕ, (deGeCount k m : ℂ) * q ^ m)
      = (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
          ((1 + q)⁻¹ *
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
              TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) (k - 1)) +
            TauCeti.qPochhammerInf q q *
              ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ *
                ∑' m : ℕ, (deGeCount k m : ℂ) * q ^ m)) -
          (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / ((1 + q) * TauCeti.qPochhammerInf q q)) *
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
              TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) (k - 1)) := by
        field_simp [hq1_ne, hq4_inf_ne, h1pq_ne, hnegq3_fin_ne]
        ring
    _ = (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * TauCeti.qPochhammer q q (k - 1) /
            TauCeti.qPochhammerInf q q) *
          (∑' n : ℕ,
            TauCeti.qPochhammer (q ^ k) (q ^ 2) n *
              TauCeti.qPochhammer (q ^ (k + 1)) (q ^ 2) n * q ^ (2 * n) /
              TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) -
        (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / ((1 + q) * TauCeti.qPochhammerInf q q)) *
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) (k - 1)) := by
        rw [← hfin]; ring

/-- **Theorem 2 (`\ref{t2}`, `\eqref{t2e}`)** of Bardhan--Saikia: for `k ≥ 1` and `‖q‖ < 1`,
$$\sum_{m \ge 0} DE_k(m) q^m =
  \frac{q^k (q^4; q^4)_\infty}{(q; q)_\infty}
    \sum_{n \ge 0} \frac{(q; q)_{2n + k - 1} q^{4n}}{(q^4; q^4)_n} -
  \frac{(q^4; q^4)_\infty}{(q; q)_\infty} \cdot
    \frac{q^{2k} (q; q)_\infty}{(1 - q) (q^6; q^4)_\infty} \cdot
    \frac{(-q^{3 + 2k}; q^2)_\infty}{(q^{2k}; q^2)_\infty}.$$ -/
theorem theorem_two {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (deEqCount k m : ℂ) * q ^ m) =
      (q ^ k * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
        (∑' n : ℕ,
          TauCeti.qPochhammer q q (2 * n + k - 1) * q ^ (4 * n) /
            TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) -
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
        (q ^ (2 * k) * TauCeti.qPochhammerInf q q /
          ((1 - q) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 4))) *
        (TauCeti.qPochhammerInf (-(q ^ (3 + 2 * k))) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one' hq (by decide)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one' hq (by decide)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one' hq (by decide)
  have hq2k : ‖q ^ (2 * k)‖ < 1 := norm_pow_lt_one' hq (by omega)
  have hq1_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq4_inf_ne : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hq6_inf_ne : TauCeti.qPochhammerInf (q ^ 6) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq6
  have hq2k_inf_ne : TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2k
  have h1mq_ne : 1 - q ≠ 0 := fun h ↦ by
    have : q = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hq
    exact lt_irrefl 1 hq
  have hfub := tsum_qPochhammer_two_mul_add_div_qPochhammer_four hk (by decide : 1 ≤ 4) hq
  have hpos1 : 0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ :=
    qPochhammerInf_real_pos_of_le (norm_nonneg q) hq (norm_nonneg q) hq
  have hpos4 : 0 < TauCeti.qPochhammerInf ‖q ^ 4‖ ‖q ^ 4‖ :=
    qPochhammerInf_real_pos_of_le (norm_nonneg _) hq4 (norm_nonneg _) hq4
  have hsumm_m : Summable fun m : ℕ ↦
      q ^ (m * k) /
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + 4)) (q ^ 4)) := by
    refine Summable.of_norm ?_
    set C := (TauCeti.qPochhammerInf ‖q‖ ‖q‖ * TauCeti.qPochhammerInf ‖q ^ 4‖ ‖q ^ 4‖)⁻¹
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
    rw [norm_div, norm_mul, norm_pow]
    have hd1 : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ ‖TauCeti.qPochhammer q q m‖ :=
      qPochhammerInf_real_le_norm_qPochhammer (norm_nonneg q) hq (norm_nonneg q) hq le_rfl le_rfl m
    have hd4 : TauCeti.qPochhammerInf ‖q ^ 4‖ ‖q ^ 4‖ ≤
        ‖TauCeti.qPochhammerInf (q ^ (2 * m + 4)) (q ^ 4)‖ :=
      qPochhammerInf_real_le_norm_qPochhammerInf (norm_nonneg _) hq4 (norm_nonneg _) hq4 hq4
        (by rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
        le_rfl
    have hpow : ‖q‖ ^ (m * k) ≤ ‖q‖ ^ m :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    calc ‖q‖ ^ (m * k) /
          (‖TauCeti.qPochhammer q q m‖ * ‖TauCeti.qPochhammerInf (q ^ (2 * m + 4)) (q ^ 4)‖)
        ≤ ‖q‖ ^ m /
            (TauCeti.qPochhammerInf ‖q‖ ‖q‖ * TauCeti.qPochhammerInf ‖q ^ 4‖ ‖q ^ 4‖) :=
          div_le_div₀ (by positivity) hpow (mul_pos hpos1 hpos4)
            (mul_le_mul hd1 hd4 hpos4.le (norm_nonneg _))
      _ = C * ‖q‖ ^ m := by ring
  rw [← tsum_even_add_odd hsumm_m] at hfub
  have heven_part :
      (∑' r : ℕ,
        q ^ (2 * r * k) /
          (TauCeti.qPochhammer q q (2 * r) *
            TauCeti.qPochhammerInf (q ^ (2 * (2 * r) + 4)) (q ^ 4))) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ *
        ∑' r : ℕ,
          TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) r * q ^ (2 * r * k) /
            TauCeti.qPochhammer q (q ^ 2) r := by
    have hrew : ∀ r : ℕ,
        q ^ (2 * r * k) /
          (TauCeti.qPochhammer q q (2 * r) *
            TauCeti.qPochhammerInf (q ^ (2 * (2 * r) + 4)) (q ^ 4)) =
        (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) r * q ^ (2 * r * k) /
            TauCeti.qPochhammer q (q ^ 2) r) := by
      intro r
      have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq4 (q ^ 4) r
      rw [show q ^ 4 * (q ^ 4) ^ r = q ^ (2 * (2 * r) + 4) by
        rw [← pow_mul]; ring] at hinf
      have hsq := QCalculus.qPochhammer_sq_sq (q ^ 2) (q ^ 2) r
      rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
      have htwo := QCalculus.qPochhammer_two_mul q q r
      rw [show q * q = q ^ 2 by ring] at htwo
      have hq2_q2_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 r
      have hnegq2_ne : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) r ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro j _ h
        have hlt : ‖-(q ^ 2) * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_neg, norm_pow, norm_pow]
          exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) 2)
            (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt
            (pow_lt_one₀ (norm_nonneg q) hq (by decide))
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hq_q2_ne : TauCeti.qPochhammer q (q ^ 2) r ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro j _ h
        have hlt : ‖q * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg q)
            (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt hq
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      rw [hinf, hsq, htwo]
      field_simp [hq4_inf_ne, hq2_q2_ne, hq_q2_ne, hnegq2_ne]
    simp_rw [hrew, tsum_mul_left]
  have hodd_part :
      (∑' r : ℕ,
        q ^ ((2 * r + 1) * k) /
          (TauCeti.qPochhammer q q (2 * r + 1) *
            TauCeti.qPochhammerInf (q ^ (2 * (2 * r + 1) + 4)) (q ^ 4))) =
      (q ^ k / ((1 - q) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 4))) *
        (TauCeti.qPochhammerInf (-(q ^ (3 + 2 * k))) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2)) := by
    have hrew : ∀ r : ℕ,
        q ^ ((2 * r + 1) * k) /
          (TauCeti.qPochhammer q q (2 * r + 1) *
            TauCeti.qPochhammerInf (q ^ (2 * (2 * r + 1) + 4)) (q ^ 4)) =
        (q ^ k / ((1 - q) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 4))) *
          (TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) r /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * (q ^ (2 * k)) ^ r) := by
      intro r
      have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq4 (q ^ 6) r
      rw [show q ^ 6 * (q ^ 4) ^ r = q ^ (2 * (2 * r + 1) + 4) by
        rw [← pow_mul]; ring] at hinf
      have hsq := QCalculus.qPochhammer_sq_sq (q ^ 3) (q ^ 2) r
      rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsq
      have htwo := QCalculus.qPochhammer_two_mul q q (r + 1)
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, TauCeti.qPochhammer_succ q q (2 * r + 1),
        TauCeti.qPochhammer_succ_left q (q ^ 2) r,
        show q * q ^ (2 * r + 1) = q ^ (2 * r + 2) by ring,
        show q * q = q ^ 2 by ring,
        show q * q ^ 2 = q ^ 3 by ring] at htwo
      have hq2_q2_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 r
      have hnegq3_ne : TauCeti.qPochhammer (-(q ^ 3)) (q ^ 2) r ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro j _ h
        have hlt : ‖-(q ^ 3) * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_neg, norm_pow, norm_pow]
          exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) 3)
            (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt
            (pow_lt_one₀ (norm_nonneg q) hq (by decide))
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have h1mq2r_ne : 1 - q ^ (2 * r + 2) ≠ 0 := by
        intro h0
        have hlt : ‖q ^ (2 * r + 2)‖ < 1 := norm_pow_lt_one' hq (by omega)
        rw [← sub_eq_zero.mp h0] at hlt
        norm_num at hlt
      have hq3_q2_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 2) r ≠ 0 := by
        rw [TauCeti.qPochhammer_ne_zero_iff]
        intro j _ h
        have hlt : ‖q ^ 3 * (q ^ 2) ^ j‖ < 1 := by
          rw [norm_mul, norm_pow, norm_pow]
          exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) 3)
            (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt
            (pow_lt_one₀ (norm_nonneg q) hq (by decide))
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hodd_step : TauCeti.qPochhammer q q (2 * r + 1) =
          (1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) r *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) r := by
        apply mul_right_cancel₀ h1mq2r_ne
        calc TauCeti.qPochhammer q q (2 * r + 1) * (1 - q ^ (2 * r + 2))
            = (1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) r *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r + 1) := htwo
          _ = (1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) r *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * (1 - q ^ (2 * r + 2)) := by
              rw [TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) r, ← pow_mul]
              ring
      rw [hinf, hsq, hodd_step, ← pow_mul,
        show (2 * r + 1) * k = k + 2 * k * r by ring, pow_add]
      field_simp [hq6_inf_ne, hq2_q2_ne, hq3_q2_ne, h1mq_ne, hnegq3_ne]
    simp_rw [hrew, tsum_mul_left]
    have hbin := QCalculus.tsum_qBinomial (-(q ^ 3)) hq2 hq2k
    rw [hbin, show -(q ^ 3) * q ^ (2 * k) = -(q ^ (3 + 2 * k)) by
      rw [neg_mul, ← pow_add]]
  rw [heven_part, hodd_part, mul_add] at hfub
  have hde_eq : q ^ k * ∑' r : ℕ,
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) r * q ^ (2 * r * k) /
        TauCeti.qPochhammer q (q ^ 2) r =
      ∑' m : ℕ, (deEqCount k m : ℂ) * q ^ m := by
    rw [tsum_deEqCount_mul_pow hk hq, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [show (2 * r + 1) * k = k + 2 * r * k by ring, pow_add]
    ring
  have hfin : (q ^ k * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
      (∑' n : ℕ,
        TauCeti.qPochhammer q q (2 * n + k - 1) * q ^ (4 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
      (q ^ k * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
        (TauCeti.qPochhammerInf q q *
          ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ *
            ∑' r : ℕ,
              TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) r * q ^ (2 * r * k) /
                TauCeti.qPochhammer q (q ^ 2) r) +
          TauCeti.qPochhammerInf q q *
            ((q ^ k / ((1 - q) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 4))) *
              (TauCeti.qPochhammerInf (-(q ^ (3 + 2 * k))) (q ^ 2) /
                TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2)))) :=
    congrArg ((q ^ k * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) * ·)
      hfub
  have hfirst : (q ^ k * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
      (TauCeti.qPochhammerInf q q *
        ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))⁻¹ *
          ∑' r : ℕ,
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) r * q ^ (2 * r * k) /
              TauCeti.qPochhammer q (q ^ 2) r)) =
      ∑' m : ℕ, (deEqCount k m : ℂ) * q ^ m := by
    rw [← hde_eq]
    field_simp [hq1_ne, hq4_inf_ne]
  have hsecond : (q ^ k * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
      (TauCeti.qPochhammerInf q q *
        ((q ^ k / ((1 - q) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 4))) *
          (TauCeti.qPochhammerInf (-(q ^ (3 + 2 * k))) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2)))) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q) *
        (q ^ (2 * k) * TauCeti.qPochhammerInf q q /
          ((1 - q) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 4))) *
        (TauCeti.qPochhammerInf (-(q ^ (3 + 2 * k))) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * k)) (q ^ 2)) := by
    rw [show 2 * k = k + k by omega, pow_add]
    field_simp [hq1_ne, h1mq_ne, hq6_inf_ne, hq2k_inf_ne]
    ring
  rw [mul_add, hfirst, hsecond] at hfin
  linear_combination -hfin

end Papers.arxiv_2602_15454
