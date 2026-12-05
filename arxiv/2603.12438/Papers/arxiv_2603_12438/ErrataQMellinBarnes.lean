module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.QMellinBarnesBCD

/-!
# Counterexamples for Section 4 Source Discrepancies in `arXiv:2603.12438v1`

This module formalizes concrete counterexamples on genuine carriers under all standing domain
hypotheses for the Section 4 mathematical discrepancies in Taro Kimura, *"Determinantal formulas
for Sklyanin--Whittaker integrals"* (`arXiv:2603.12438v1`, `draft.v1.tex`) documented in
`Papers/arxiv_2603_12438/README.md`, verified under standard Lean axioms.

## Main declarations

* `erratum_thm4_3_A2_shift`: Theorem 4.3 (Eqs. (4.12)–(4.13)) omits the $(-1)^{n-1} q^{n/2}$ shift
  in $\varphi^{(\kappa)}_{A_{n-1},\alpha}$ (refuted against `qMellinBarnesSWA`).
* `erratum_thm4_5_B2_weight_zero`: Theorem 4.5 (Eqs. (4.21)–(4.22)) omits the Gaussian factor and
  raises the weight-$0$ infinite $q$-Pochhammer ratio to power $n$ instead of power $1$ (refuted
  against `qMellinBarnesSWBCD .B`).
* `erratum_eq4_23a_D2_exponent`: Eq. (4.23a) prints exponent $-(n-1)m_i$ instead of $-2(n-1)m_i$
  (refuted on `thetaQ_shift_typeD_prod`).
* `erratum_remark4_6_typo`: Remark 4.6 prints $C_n$ in place of $D_n$.
-/

public section

namespace Papers.arxiv_2603_12438

open Complex Filter Matrix Topology
open scoped BigOperators Real

private lemma det_mul_left_row {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Fin n → ℂ) :
    (Matrix.of fun i j ↦ c i * A i j).det = (∏ i : Fin n, c i) * (Matrix.of A).det := by
  rw [← Matrix.det_transpose (Matrix.of fun i j ↦ c i * A i j)]
  have ht : (Matrix.of fun i j ↦ c i * A i j)ᵀ =
      Matrix.of fun j i ↦ c i * (Matrix.of A)ᵀ j i := by ext j i; rfl
  rw [ht, Matrix.det_mul_row c (Matrix.of A)ᵀ, Matrix.det_transpose]

private lemma prod_cpow_add_nat {n : ℕ} (α : Fin n → ℂ) {z : ℂ} (hz : z ≠ 0) (m : Fin n → ℕ) :
    (∏ i : Fin n, z ^ (α i + (m i : ℂ))) =
      (∏ i : Fin n, z ^ (α i)) * z ^ (∑ i : Fin n, m i) := by
  rw [Finset.prod_congr rfl fun i _ ↦ by rw [Complex.cpow_add _ _ hz, Complex.cpow_natCast],
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma exists_delta_tsum_ne_zero {n : ℕ} (α : Fin n → ℂ) (c : (Fin n → ℕ) → ℂ)
    {R : ℝ} (hR : 0 < R) (hc0 : c 0 ≠ 0)
    (hsum : Summable (fun m : Fin n → ℕ ↦ ‖c m‖ * R ^ (∑ i : Fin n, m i))) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
      ∀ z : ℂ, ‖z‖ = δ →
        (∑' m : Fin n → ℕ, c m * ∏ i : Fin n, z ^ (α i + (m i : ℂ))) ≠ 0 := by
  let S : ℝ := ∑' m : Fin n → ℕ, ‖c m‖ * R ^ (∑ i : Fin n, m i)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  let δ : ℝ := min (R / 2) (R * ‖c 0‖ / (2 * (S + 1)))
  have hc0_pos : 0 < ‖c 0‖ := norm_pos_iff.mpr hc0
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_R : δ < R := (min_le_left _ _).trans_lt (by linarith)
  have hδS : (δ / R) * S < ‖c 0‖ := by
    have hdiv : δ / R ≤ ‖c 0‖ / (2 * (S + 1)) :=
      (div_le_iff₀ hR).mpr ((min_le_right _ _).trans_eq (by ring))
    have hS_lt : S / (S + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc (δ / R) * S ≤ (‖c 0‖ / (2 * (S + 1))) * S := mul_le_mul_of_nonneg_right hdiv hS_nn
      _ = (‖c 0‖ / 2) * (S / (S + 1)) := by field_simp
      _ < (‖c 0‖ / 2) * 1 := mul_lt_mul_of_pos_left hS_lt (by positivity)
      _ < ‖c 0‖ := by linarith
  refine ⟨δ, hδ_pos, hδ_lt_R, fun z hzδ ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hzδ ▸ hδ_pos.ne')
  have hrew : (∑' m : Fin n → ℕ, c m * ∏ i : Fin n, z ^ (α i + (m i : ℂ))) =
      (∏ i : Fin n, z ^ (α i)) * ∑' m : Fin n → ℕ, c m * z ^ (∑ i : Fin n, m i) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [prod_cpow_add_nat α hz0 m]; ring
  have hpre_ne : (∏ i : Fin n, z ^ (α i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (Complex.cpow_def_of_ne_zero hz0 (α i)).symm ▸ Complex.exp_ne_zero _
  rw [hrew]
  refine mul_ne_zero hpre_ne ?_
  let g : (Fin n → ℕ) → ℂ := fun m ↦ c m * z ^ (∑ i : Fin n, m i)
  let tail : (Fin n → ℕ) → ℂ := fun m ↦ if m = 0 then 0 else g m
  have htail_le : ∀ m : Fin n → ℕ, ‖tail m‖ ≤ (δ / R) * (‖c m‖ * R ^ (∑ i : Fin n, m i)) :=
    fun m ↦ by
      dsimp only [tail]; split_ifs with hm0
      · rw [norm_zero]; positivity
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm0
        have hpos : 1 ≤ ∑ i : Fin n, m i := (Nat.one_le_iff_ne_zero.mpr hi₀).trans
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
        have hpow_le : δ ^ (∑ i : Fin n, m i) ≤ (δ / R) * R ^ (∑ i : Fin n, m i) := by
          rw [show δ ^ (∑ i : Fin n, m i) =
              (δ / R) ^ (∑ i : Fin n, m i) * R ^ (∑ i : Fin n, m i) by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]]
          exact mul_le_mul_of_nonneg_right
            (pow_le_of_le_one (by positivity) ((div_le_one hR).mpr hδ_lt_R.le) (by omega))
            (pow_nonneg hR.le _)
        dsimp only [g]; rw [norm_mul, norm_pow, hzδ]
        calc ‖c m‖ * δ ^ (∑ i : Fin n, m i)
          _ ≤ ‖c m‖ * ((δ / R) * R ^ (∑ i : Fin n, m i)) :=
              mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
          _ = _ := by ring
  have hs_tail_norm : Summable (fun m : Fin n → ℕ ↦ ‖tail m‖) :=
    (hsum.mul_left (δ / R)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le
  have hhead_sum : Summable (fun m : Fin n → ℕ ↦ if m = 0 then c 0 else 0) :=
    summable_of_ne_finset_zero (s := ({0} : Finset (Fin n → ℕ))) fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm; simp [hm]
  have hsplit : ∀ m : Fin n → ℕ, g m = (if m = 0 then c 0 else 0) + tail m := fun m ↦ by
    dsimp only [tail]; split_ifs with hm0
    · subst hm0; simp [g]
    · rw [zero_add]
  have hsum_g : (∑' m : Fin n → ℕ, g m) = c 0 + ∑' m : Fin n → ℕ, tail m := by
    simp_rw [hsplit]
    rw [hhead_sum.tsum_add hs_tail_norm.of_norm, tsum_ite_eq]
  have htail_norm : ‖∑' m : Fin n → ℕ, tail m‖ < ‖c 0‖ :=
    (norm_tsum_le_tsum_norm hs_tail_norm).trans_lt
      ((hs_tail_norm.tsum_le_tsum htail_le (hsum.mul_left _)).trans_lt
        (by rw [tsum_mul_left]; exact hδS))
  rw [hsum_g]; intro heq
  have : ‖c 0‖ = ‖∑' m : Fin n → ℕ, tail m‖ := by rw [eq_neg_of_add_eq_zero_left heq, norm_neg]
  linarith

private lemma summable_pi_prod_of_nonneg {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf_nn : ∀ i k, 0 ≤ f i k) (hf : ∀ i : Fin n, Summable (f i)) :
    Summable (fun m : Fin n → ℕ ↦ ∏ i : Fin n, f i (m i)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact ⟨1, hasSum_single default fun b hb ↦ absurd (Subsingleton.elim b default) hb⟩
  | succ n ih =>
    have hpair := Summable.mul_of_nonneg (hf 0)
      (ih (fun i ↦ f i.succ) (fun i ↦ hf_nn i.succ) (fun i ↦ hf i.succ))
      (fun _ ↦ hf_nn 0 _) (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i.succ _)
    have heq : (fun p : ℕ × (Fin n → ℕ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) =
        (fun m : Fin (n + 1) → ℕ ↦ ∏ i : Fin (n + 1), f i (m i)) ∘
          (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)) := by
      ext ⟨k, m⟩; simp [Fin.prod_univ_succ]
    rw [heq] at hpair
    exact (Equiv.summable_iff (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ))).mp hpair

private lemma qPochhammerInf_ne_zero_of_interval {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hu0 : 0 < u) (hu : u < 1 ∨ (1 < u ∧ u * q < 1)) :
    TauCeti.qPochhammerInf (u : ℂ) (q : ℂ) ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero
    (by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1) fun k hk ↦ ?_
  have hre := congrArg Complex.re hk
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re] at hre
  rcases hu with hu1 | ⟨h1u, huq⟩
  · have : u * q ^ k ≤ u := mul_le_of_le_one_right hu0.le (pow_le_one₀ hq0.le hq1.le)
    linarith
  · cases k with
    | zero => simp only [pow_zero, mul_one] at hre; linarith
    | succ k' =>
      have : u * q ^ (k' + 1) ≤ u * q := by
        rw [pow_succ', ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)
      linarith

private lemma thetaQ_ne_zero_of_interval {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hu0 : 0 < u) (hu1 : u < 1 ∨ (1 < u ∧ u * q < 1))
    (hqu : q / u < 1 ∨ (1 < q / u ∧ (q / u) * q < 1)) :
    thetaQ (q : ℂ) (u : ℂ) ≠ 0 := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  rw [thetaQ_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq_norm, ← div_eq_mul_inv,
    ← Complex.ofReal_div]
  exact mul_ne_zero (qPochhammerInf_ne_zero_of_interval hq0 hq1 hu0 hu1)
    (qPochhammerInf_ne_zero_of_interval hq0 hq1 (div_pos hq0 hu0) hqu)


/-! ### 4. Section 4 (Eqs. 4.12–4.13, 4.21–4.22, 4.23a, Remark 4.6) -/

private lemma ofReal_pos_mul_cpow {x : ℝ} (hx : 0 < x) {y : ℂ} (hy : y ≠ 0) (s : ℂ) :
    ((x : ℂ) * y) ^ s = (x : ℂ) ^ s * y ^ s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have harg : (x : ℂ).arg + y.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg y, Complex.arg_le_pi y⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx0 hy), Complex.log_mul hx0 hy harg,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hx0,
    ← Complex.cpow_def_of_ne_zero hy]

private lemma cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (s : ℂ) : z ^ s ≠ 0 :=
  (Complex.cpow_def_of_ne_zero hz s).symm ▸ Complex.exp_ne_zero _

private lemma det_fin2_norm_le (A : Matrix (Fin 2) (Fin 2) ℂ) (row : Fin 2 → ℝ)
    (hrow : ∀ i j : Fin 2, ‖A i j‖ ≤ row i) : ‖A.det‖ ≤ 2 * row 0 * row 1 := by
  have hc0 : 0 ≤ row 0 := (norm_nonneg _).trans (hrow 0 0)
  rw [Matrix.det_fin_two]
  calc ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖
    _ ≤ ‖A 0 0‖ * ‖A 1 1‖ + ‖A 0 1‖ * ‖A 1 0‖ :=
        (norm_sub_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
    _ ≤ row 0 * row 1 + row 0 * row 1 :=
        add_le_add (mul_le_mul (hrow 0 0) (hrow 1 1) (norm_nonneg _) hc0)
          (mul_le_mul (hrow 0 1) (hrow 1 0) (norm_nonneg _) hc0)
    _ = 2 * row 0 * row 1 := by ring

private lemma det_tsum_factor_cpow {δ : ℝ} (L : Fin 2 → ℂ) (g : Fin 2 → ℕ → ℂ)
    (h : Fin 2 → Fin 2 → ℕ → ℂ)
    (hf_sum : ∀ i j : Fin 2,
      Summable fun k : ℕ ↦ ‖(δ : ℂ) ^ (L i + (k : ℂ)) * (g i k * h i j k)‖) :
    (Matrix.of fun i j : Fin 2 ↦
        ∑' k : ℕ, (δ : ℂ) ^ (L i + (k : ℂ)) * (g i k * h i j k)).det =
      ∑' m : Fin 2 → ℕ, (Matrix.of fun i j : Fin 2 ↦ g i (m i) * h i j (m i)).det *
        ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ)) := by
  let f : Fin 2 → Fin 2 → ℕ → ℂ := fun i j k ↦ (δ : ℂ) ^ (L i + (k : ℂ)) * (g i k * h i j k)
  rw [← tsum_pi_det_row_eq_det_tsum f hf_sum]
  refine tsum_congr fun m ↦ ?_
  have hrow : (Matrix.of fun i j : Fin 2 ↦ f i j (m i)) =
      Matrix.of fun i j : Fin 2 ↦ (δ : ℂ) ^ (L i + (m i : ℂ)) * (g i (m i) * h i j (m i)) := rfl
  rw [hrow, det_mul_left_row (fun i : Fin 2 ↦ (δ : ℂ) ^ (L i + (m i : ℂ))), Fin.prod_univ_two]
  ring

private lemma summable_coeff_mul_cpow_half (L : Fin 2 → ℂ) (c : (Fin 2 → ℕ) → ℂ)
    (φ : Fin 2 → ℕ → ℝ) (hφ_nn : ∀ i k, 0 ≤ φ i k) (hφ : ∀ i : Fin 2, Summable (φ i))
    {C : ℝ} (hbd : ∀ m : Fin 2 → ℕ,
      ‖c m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) ≤ C * ∏ i, φ i (m i))
    {δ : ℝ} (hδ0 : 0 < δ) (hδR : δ < 1 / 2) :
    Summable fun m : Fin 2 → ℕ ↦ c m * ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ)) := by
  have hprod := summable_pi_prod_of_nonneg φ hφ_nn hφ
  refine ((hprod.mul_left (‖(δ : ℂ) ^ L 0 * (δ : ℂ) ^ L 1‖ * C)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_).of_norm
  have hd0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  rw [norm_mul, prod_cpow_add_nat L hd0 m, norm_mul, Fin.prod_univ_two, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  calc ‖c m‖ * (‖(δ : ℂ) ^ L 0 * (δ : ℂ) ^ L 1‖ * δ ^ (∑ i : Fin 2, m i))
    _ ≤ ‖c m‖ * (‖(δ : ℂ) ^ L 0 * (δ : ℂ) ^ L 1‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i)) := by gcongr
    _ = ‖(δ : ℂ) ^ L 0 * (δ : ℂ) ^ L 1‖ * (‖c m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i)) := by ring
    _ ≤ ‖(δ : ℂ) ^ L 0 * (δ : ℂ) ^ L 1‖ * (C * ∏ i, φ i (m i)) :=
        mul_le_mul_of_nonneg_left (hbd m) (norm_nonneg _)
    _ = _ := by ring

private lemma thm4_3_phiTypeA_entry
    {q_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1)
    {a_re : Fin 2 → ℝ} (ha0 : ∀ β : Fin 2, 0 < a_re β)
    (I : Fin 2 ↪ Fin 2)
    (ha_inf : ∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) (q_re : ℂ) ≠ 0)
    (ha_inf_opp : ∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((q_re : ℂ) * (a_re (I i) : ℂ) / (a_re β : ℂ)) (q_re : ℂ) ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) {z u : ℂ} (hu0 : u ≠ 0)
    (harg : -z / (1 / 3 : ℂ) = (δ : ℂ) * u) (i : Fin 2) :
    let q : ℂ := (q_re : ℂ)
    let a : Fin 2 → ℂ := fun β ↦ (a_re β : ℂ)
    let L : ℂ := logQ q (a (I i))
    let g : ℕ → ℂ := fun k ↦
      q ^ ((2 : ℂ) / 2 * L ^ 2) * q ^ ((1 : ℂ) / 2 * L ^ 2) *
        phiSingleACoeff q a Fin.elim0 (I i) 1 k
    (phiTypeA 2 q (1 / 3) a Fin.elim0 (I i) 3 z =
        ∑' k : ℕ, (δ : ℂ) ^ (L + (k : ℂ)) * (g k * u ^ (L + (k : ℂ)))) ∧
      Summable fun k : ℕ ↦ ‖(δ : ℂ) ^ (L + (k : ℂ)) * (g k * u ^ (L + (k : ℂ)))‖ := by
  intro q a L g
  have hq_norm : ‖q‖ < 1 := by
    dsimp [q]; rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_log : Complex.log q ≠ 0 := log_ofReal_ne_zero_of_lt_one hq0 hq1
  have ha_ne0 : ∀ β : Fin 2, a β ≠ 0 := fun β ↦ Complex.ofReal_ne_zero.mpr (ha0 β).ne'
  have hd0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  let g₀ : ℂ := q ^ ((2 : ℂ) / 2 * L ^ 2) * q ^ ((1 : ℂ) / 2 * L ^ 2)
  refine ⟨?_, ?_⟩
  · rw [phiTypeA_def, show (3 : ℤ) - (2 : ℕ) = (1 : ℤ) by rfl, harg,
      phiSingleA_eq_tsum hq_norm hq_ne0 hq_log a Fin.elim0 (I i) 1 (mul_ne_zero hd0 hu0) ha_ne0
        (fun β hβ ↦ ha_inf i β hβ) (fun β hβ ↦ ha_inf_opp i β hβ), ← tsum_mul_left]
    exact tsum_congr fun k ↦ by dsimp only [g, L]; rw [ofReal_pos_mul_cpow hδ0 hu0]; ring
  · have hs := (summable_norm_pow_mul_phiSingleACoeff hq_norm hq_ne0 a Fin.elim0 (I i) 1
      (u * (δ : ℂ)) ha_ne0 (Or.inl (by norm_num))).mul_left (‖g₀ * u ^ L * (δ : ℂ) ^ L‖)
    refine hs.congr fun k ↦ ?_
    rw [Complex.cpow_add _ _ hu0, Complex.cpow_add _ _ hd0, Complex.cpow_natCast,
      Complex.cpow_natCast]
    simp only [g, g₀, norm_mul, norm_pow, mul_pow]; ring

/-- **Counterexample to Theorem 4.3 (Eqs. 4.12–4.13)**: for $n = 2$, $r = 2$, $s = 0$,
$q = 1/9$, $t = 1/3$ ($0 < \lVert q \rVert < \lVert t \rVert < 1$), $a = (1/3, 1/2)$, and
$\kappa = 3$ (satisfying all standing positivity, non-resonance, and convergence hypotheses of
Theorem 4.3), omitting the $(-1)^{n-1} q^{n/2}$ shift from $\varphi^{(\kappa)}_{A_1,\alpha}$
(printed Eq. 4.13) produces a different leading $z^{\sum_i \log_q a_i}$ coefficient whose ratio to
the true coefficient has norm $3^{\log_{1/9}(1/6)} > 1$, refuting printed Eq. (4.13) directly
against `qMellinBarnesSWA` at a positive real $z \in (0, 1)$. -/
theorem erratum_thm4_3_A2_shift :
    let q_re : ℝ := 1 / 9
    let t_re : ℝ := 1 / 3
    let q : ℂ := (q_re : ℂ)
    let t : ℂ := (-1 : ℂ) ^ (2 : ℕ) * (t_re : ℂ)
    let a_re : Fin 2 → ℝ := ![(1 / 3 : ℝ), (1 / 2 : ℝ)]
    let a : Fin 2 → ℂ := fun β ↦ (a_re β : ℂ)
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    let κ : ℤ := 3
    (0 < q_re ∧ q_re < 1 ∧ 0 < t_re ∧ (∀ β : Fin 2, 0 < a_re β) ∧
      (∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
        TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) q ≠ 0) ∧
      (∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
        TauCeti.qPochhammerInf (q * (a_re (I i) : ℂ) / (a_re β : ℂ)) q ≠ 0) ∧
      ((0 : ℤ) - 2 < κ - 2)) ∧
    (∃ z_re : ℝ, 0 < z_re ∧ z_re < 1 ∧
      qMellinBarnesSWA q t a b I κ (z_re : ℂ) ≠
        (thetaQ q (t * ∏ i : Fin 2, a (I i)) * ellipticVandermondeA q (fun i ↦ a (I i))) *
          (Matrix.of fun i j : Fin 2 ↦
            phiTypeA 2 q t a b (I i) κ ((z_re : ℂ) * q ^ (-(j.1 : ℤ)))).det) := by
  intro q_re t_re q t a_re a b I κ
  have hq0 : 0 < q_re := by norm_num
  have hq1 : q_re < 1 := by norm_num
  have hq_norm : ‖q‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have ha0 : ∀ β : Fin 2, 0 < a_re β := fun β ↦ by fin_cases β <;> dsimp [a_re] <;> norm_num
  have ha_ne0 : ∀ β : Fin 2, a β ≠ 0 := fun β ↦ Complex.ofReal_ne_zero.mpr (ha0 β).ne'
  have ha_inf : ∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) q ≠ 0 := fun i β hβ ↦ by
    have hne : β ≠ I i := Finset.ne_of_mem_erase hβ
    rw [← div_eq_mul_inv, ← Complex.ofReal_div]
    fin_cases i <;> fin_cases β
    · exact absurd rfl hne
    · dsimp [a_re, I]
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num)
        (Or.inr ⟨by norm_num, by norm_num [q_re]⟩)
    · dsimp [a_re, I]
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
    · exact absurd rfl hne
  have ha_inf_opp : ∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * (a_re (I i) : ℂ) / (a_re β : ℂ)) q ≠ 0 := fun i β hβ ↦ by
    have hne : β ≠ I i := Finset.ne_of_mem_erase hβ
    dsimp [q]; rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
    fin_cases i <;> fin_cases β
    · exact absurd rfl hne
    · dsimp [a_re, I, q_re]
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
    · dsimp [a_re, I, q_re]
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
    · exact absurd rfl hne
  refine ⟨⟨hq0, hq1, by norm_num, ha0, ha_inf, ha_inf_opp, by omega⟩, ?_⟩
  have ht_eq : t = (1 / 3 : ℂ) := by dsimp [t, t_re]; push_cast; norm_num
  have hC0_ne0 :
      thetaQ q (t * ∏ i : Fin 2, a (I i)) * ellipticVandermondeA q (fun i ↦ a (I i)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rw [ht_eq, Fin.prod_univ_two, show (1 / 3 : ℂ) * (a (I 0) * a (I 1)) = ((1 / 18 : ℝ) : ℂ) by
        simp [a, a_re, I]; norm_num]
      exact thetaQ_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
        (Or.inr ⟨by norm_num, by norm_num⟩)
    · rw [ellipticVandermondeA_def, Fin.prod_univ_two,
        show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
      simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
      refine mul_ne_zero (ha_ne0 1) ?_
      rw [show a (I 0) / a (I 1) = ((2 / 3 : ℝ) : ℂ) by simp [a, a_re, I]; norm_num]
      exact thetaQ_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
        (Or.inl (by norm_num))
  let L : Fin 2 → ℂ := fun i ↦ logQ q (a (I i))
  let uT : Fin 2 → ℂ := fun j ↦ ((1 / 3 : ℝ) * (9 : ℝ) ^ j.1 : ℝ)
  let uP : Fin 2 → ℂ := fun j ↦ ((-3 : ℝ) * (9 : ℝ) ^ j.1 : ℝ)
  have huT_ne0 : ∀ j : Fin 2, uT j ≠ 0 := fun j ↦
    Complex.ofReal_ne_zero.mpr (by dsimp [uT]; positivity)
  have huP_ne0 : ∀ j : Fin 2, uP j ≠ 0 := fun j ↦
    Complex.ofReal_ne_zero.mpr (by dsimp [uP]; linarith [(by positivity : (0 : ℝ) < 3 * 9 ^ j.1)])
  let g₀ : Fin 2 → ℂ := fun i ↦ q ^ ((2 : ℂ) / 2 * L i ^ 2) * q ^ ((1 : ℂ) / 2 * L i ^ 2)
  let g : Fin 2 → ℕ → ℂ := fun i m ↦ g₀ i * phiSingleACoeff q a b (I i) 1 m
  let P_pref : ℂ := ∏ i : Fin 2, ((-1 : ℂ) ^ (2 : ℕ) * q ^ ((2 : ℂ) / 2) / t) ^ L i
  have hP_val : P_pref = (1 / 3 : ℂ) ^ L 0 * (1 / 3 : ℂ) ^ L 1 := by
    have hbase : (-1 : ℂ) ^ (2 : ℕ) * q ^ ((2 : ℂ) / 2) / t = (1 / 3 : ℂ) := by
      rw [ht_eq, show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]; dsimp [q, q_re]; norm_num
    simp only [P_pref, Fin.prod_univ_two, hbase]
  have hP_ne0 : P_pref ≠ 0 := by
    rw [hP_val]; exact mul_ne_zero (cpow_ne_zero_of_ne_zero (by norm_num) _)
      (cpow_ne_zero_of_ne_zero (by norm_num) _)
  let cT : (Fin 2 → ℕ) → ℂ := fun m ↦
    P_pref⁻¹ * (Matrix.of fun i j : Fin 2 ↦ g i (m i) * (uT j) ^ (L i + (m i : ℂ))).det
  let cP : (Fin 2 → ℕ) → ℂ := fun m ↦
    (Matrix.of fun i j : Fin 2 ↦ g i (m i) * (uP j) ^ (L i + (m i : ℂ))).det
  have hu_pow : ∀ (base : ℂ) (hb : base ≠ 0) (u : Fin 2 → ℂ)
      (hu : ∀ j : Fin 2, u j = ((9 : ℝ) ^ j.1 : ℂ) * base) (i j : Fin 2),
      (u j) ^ L i = base ^ L i * (a (I i)) ^ (-(j.1 : ℤ)) := fun base hb u hu i j ↦ by
    have hq9 : ((9 : ℝ) ^ j.1 : ℂ) = ((q_re ^ (-(j.1 : ℤ)) : ℝ) : ℂ) := by
      dsimp [q_re]; rw [_root_.zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]; push_cast; rfl
    rw [hu j, hq9, ofReal_pos_mul_cpow (zpow_pos hq0 _) hb, mul_comm]
    congr 1; simpa [one_mul, Complex.one_cpow, L, q, a, I] using
      ofReal_mul_zpow_cpow_logQ hq0 hq1 (ha0 (I i)) (by norm_num : (0 : ℝ) < 1) (-(j.1 : ℤ))
  have huT_pow : ∀ i j : Fin 2, (uT j) ^ L i = (1 / 3 : ℂ) ^ L i * (a (I i)) ^ (-(j.1 : ℤ)) :=
    hu_pow (1 / 3) (by norm_num) uT (fun j ↦ by dsimp [uT]; push_cast; ring)
  have huP_pow : ∀ i j : Fin 2, (uP j) ^ L i = (-3 : ℂ) ^ L i * (a (I i)) ^ (-(j.1 : ℤ)) :=
    hu_pow (-3) (by norm_num) uP (fun j ↦ by dsimp [uP]; push_cast; ring)
  have hcT0_ne0 : cT 0 ≠ 0 := by
    dsimp only [cT]; simp only [Pi.zero_apply, Nat.cast_zero, add_zero, huT_pow]
    rw [show (Matrix.of fun i j : Fin 2 ↦
          g i 0 * ((1 / 3 : ℂ) ^ L i * (a (I i)) ^ (-(j.1 : ℤ)))) =
        Matrix.of fun i j : Fin 2 ↦ (g i 0 * (1 / 3 : ℂ) ^ L i) * (a (I i)) ^ (-(j.1 : ℤ)) by
      ext i j; ring, det_mul_left_row (fun i : Fin 2 ↦ g i 0 * (1 / 3 : ℂ) ^ L i)]
    have hg0 : ∀ i : Fin 2, g i 0 ≠ 0 := fun i ↦ by
      dsimp only [g, g₀, phiSingleACoeff_def]
      refine mul_ne_zero (mul_ne_zero (cpow_ne_zero_of_ne_zero hq_ne0 _)
        (cpow_ne_zero_of_ne_zero hq_ne0 _)) ?_
      simp only [show Nat.choose 0 2 = 0 by decide, Nat.cast_zero, mul_zero, neg_zero,
        one_mul, zpow_zero, TauCeti.qPochhammer_zero, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one]
      refine mul_ne_zero
        (div_ne_zero (by norm_num) (qPochhammerInf_ne_zero_of_interval hq0 hq1 hq0 (Or.inl hq1)))
        (div_ne_zero (by norm_num) ?_)
      rcases i with ⟨i, hi⟩
      interval_cases i
      · rw [show Finset.univ.erase (I ⟨0, hi⟩) = {1} by dsimp [I]; decide,
          Finset.prod_singleton]
        rw [show a 1 * (a (I ⟨0, hi⟩))⁻¹ = ((3 / 2 : ℝ) : ℂ) by simp [I, a, a_re]; norm_num]
        exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num)
          (Or.inr ⟨by norm_num, by norm_num [q_re]⟩)
      · rw [show Finset.univ.erase (I ⟨1, hi⟩) = {0} by dsimp [I]; decide,
          Finset.prod_singleton]
        rw [show a 0 * (a (I ⟨1, hi⟩))⁻¹ = ((2 / 3 : ℝ) : ℂ) by simp [I, a, a_re]; norm_num]
        exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
    have hdet_ne : (Matrix.of fun i j : Fin 2 ↦ (a (I i)) ^ (-(j.1 : ℤ))).det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [a, a_re, I]; norm_num
    exact mul_ne_zero (inv_ne_zero hP_ne0) (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (hg0 i) (cpow_ne_zero_of_ne_zero (by norm_num) _)) hdet_ne)
  have hc0_ne : cT 0 - cP 0 ≠ 0 := by
    have hrel : cP 0 = (-3 : ℂ) ^ (L 0 + L 1) * cT 0 := by
      dsimp only [cP, cT]; simp only [Pi.zero_apply, Nat.cast_zero, add_zero, huP_pow, huT_pow]
      rw [show (Matrix.of fun i j : Fin 2 ↦
            g i 0 * ((-3 : ℂ) ^ L i * (a (I i)) ^ (-(j.1 : ℤ)))) =
          Matrix.of fun i j : Fin 2 ↦ (g i 0 * (-3 : ℂ) ^ L i) * (a (I i)) ^ (-(j.1 : ℤ)) by
        ext i j; ring,
        show (Matrix.of fun i j : Fin 2 ↦
            g i 0 * ((1 / 3 : ℂ) ^ L i * (a (I i)) ^ (-(j.1 : ℤ)))) =
          Matrix.of fun i j : Fin 2 ↦ (g i 0 * (1 / 3 : ℂ) ^ L i) * (a (I i)) ^ (-(j.1 : ℤ)) by
        ext i j; ring,
        det_mul_left_row (fun i : Fin 2 ↦ g i 0 * (-3 : ℂ) ^ L i),
        det_mul_left_row (fun i : Fin 2 ↦ g i 0 * (1 / 3 : ℂ) ^ L i), hP_val,
        Fin.prod_univ_two, Fin.prod_univ_two, Complex.cpow_add _ _ (by norm_num : (-3 : ℂ) ≠ 0)]
      have hc00 := cpow_ne_zero_of_ne_zero (by norm_num : (1 / 3 : ℂ) ≠ 0) (L 0)
      have hc01 := cpow_ne_zero_of_ne_zero (by norm_num : (1 / 3 : ℂ) ≠ 0) (L 1)
      field_simp [hc00, hc01]
    have hpow_ne1 : (-3 : ℂ) ^ (L 0 + L 1) ≠ 1 := by
      have hL_real : ∀ i : Fin 2, L i = (((Real.log (a_re (I i)) / Real.log q_re : ℝ) : ℂ)) :=
        fun i ↦ by
          dsimp only [L, a, q]
          rw [logQ_def, ← Complex.ofReal_log (ha0 (I i)).le, ← Complex.ofReal_log hq0.le,
            ← Complex.ofReal_div]
      have hL_pos : 0 < Real.log (a_re (I 0)) / Real.log q_re +
          Real.log (a_re (I 1)) / Real.log q_re :=
        add_pos (div_pos_of_neg_of_neg (Real.log_neg (by norm_num [a_re, I])
          (by norm_num [a_re, I])) (Real.log_neg hq0 hq1))
          (div_pos_of_neg_of_neg (Real.log_neg (by norm_num [a_re, I])
            (by norm_num [a_re, I])) (Real.log_neg hq0 hq1))
      rw [hL_real 0, hL_real 1, ← Complex.ofReal_add]
      intro heq
      have hn := congrArg norm heq
      rw [Complex.norm_cpow_of_ne_zero (by norm_num) _, Complex.ofReal_im, mul_zero,
        Real.exp_zero, div_one, Complex.ofReal_re, norm_one,
        show ‖(-3 : ℂ)‖ = (3 : ℝ) by norm_num] at hn
      linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hL_pos]
    rw [hrel]; intro heq
    rcases mul_eq_zero.mp (by linear_combination heq : (1 - (-3 : ℂ) ^ (L 0 + L 1)) * cT 0 = 0) with
      h | h
    · exact hpow_ne1 (sub_eq_zero.mp h).symm
    · exact hcT0_ne0 h
  let φ : Fin 2 → ℕ → ℝ := fun i k ↦ ‖(27 / 2 : ℂ) ^ k * phiSingleACoeff q a b (I i) 1 k‖
  have hphi_sum : ∀ i : Fin 2, Summable (φ i) := fun i ↦
    summable_norm_pow_mul_phiSingleACoeff hq_norm hq_ne0 a b (I i) 1 (27 / 2) ha_ne0
      (Or.inl (by norm_num))
  let K : Fin 2 → ℝ := fun i ↦
    ‖g₀ i‖ * (max ‖(uT 0) ^ L i‖ ‖(uT 1) ^ L i‖ + max ‖(uP 0) ^ L i‖ ‖(uP 1) ^ L i‖)
  have hbd_TP : ∀ m : Fin 2 → ℕ,
      (‖cT m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) ≤
        (2 * ‖P_pref⁻¹‖ * K 0 * K 1) * ∏ i : Fin 2, φ i (m i)) ∧
      (‖cP m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) ≤
        (2 * K 0 * K 1) * ∏ i : Fin 2, φ i (m i)) := fun m ↦ by
    let row : Fin 2 → ℝ := fun i ↦ K i * ‖(27 : ℂ) ^ m i * phiSingleACoeff q a b (I i) 1 (m i)‖
    have hbd_entry : ∀ (u : Fin 2 → ℂ), (∀ j, u j ≠ 0) → (∀ j, ‖u j‖ ≤ 27) →
        (∀ i j, ‖u j ^ L i‖ ≤ max ‖(uT 0) ^ L i‖ ‖(uT 1) ^ L i‖ +
          max ‖(uP 0) ^ L i‖ ‖(uP 1) ^ L i‖) →
        ∀ i j : Fin 2, ‖g i (m i) * (u j) ^ (L i + (m i : ℂ))‖ ≤ row i :=
      fun u hu0 hu27 hk i j ↦ by
        rw [Complex.cpow_add _ _ (hu0 j), Complex.cpow_natCast, show g i (m i) =
            g₀ i * phiSingleACoeff q a b (I i) 1 (m i) by rfl]
        rw [show ‖g₀ i * phiSingleACoeff q a b (I i) 1 (m i) * ((u j) ^ L i * (u j) ^ m i)‖ =
            (‖g₀ i‖ * ‖(u j) ^ L i‖) * (‖u j‖ ^ m i * ‖phiSingleACoeff q a b (I i) 1 (m i)‖) by
          simp only [norm_mul, norm_pow]; ring]
        calc _ ≤ K i * (‖(27 : ℂ)‖ ^ m i * ‖phiSingleACoeff q a b (I i) 1 (m i)‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hk i j) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (by
                  rw [show ‖(27 : ℂ)‖ = (27 : ℝ) by norm_num]
                  exact pow_le_pow_left₀ (norm_nonneg _) (hu27 j) _) (norm_nonneg _))
                (by positivity) (by dsimp [K]; positivity)
          _ = row i := by simp only [row, norm_mul, norm_pow]
    have hrowT := hbd_entry uT huT_ne0
      (fun j ↦ by dsimp [uT]; rw [Complex.norm_real, Real.norm_eq_abs]; fin_cases j <;> norm_num)
      (fun i j ↦ by
        have hle : ‖(uT j) ^ L i‖ ≤ max ‖(uT 0) ^ L i‖ ‖(uT 1) ^ L i‖ := by
          fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
        linarith [le_max_left ‖(uP 0) ^ L i‖ ‖(uP 1) ^ L i‖, norm_nonneg ((uP 0) ^ L i)])
    have hrowP := hbd_entry uP huP_ne0
      (fun j ↦ by dsimp [uP]; rw [Complex.norm_real, Real.norm_eq_abs]; fin_cases j <;> norm_num)
      (fun i j ↦ by
        have hle : ‖(uP j) ^ L i‖ ≤ max ‖(uP 0) ^ L i‖ ‖(uP 1) ^ L i‖ := by
          fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
        linarith [le_max_left ‖(uT 0) ^ L i‖ ‖(uT 1) ^ L i‖, norm_nonneg ((uT 0) ^ L i)])
    have hhalf : ∀ i : Fin 2, row i * (1 / 2 : ℝ) ^ m i = K i * φ i (m i) := fun i ↦ by
      dsimp only [row, φ]; simp only [norm_mul, norm_pow, show ‖(27 : ℂ)‖ = (27 : ℝ) by norm_num,
        show ‖(27 / 2 : ℂ)‖ = (27 / 2 : ℝ) by norm_num,
        show (27 / 2 : ℝ) = 27 * (1 / 2) by norm_num, mul_pow]; ring
    refine ⟨?_, ?_⟩
    · calc ‖cT m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i)
        _ ≤ (‖P_pref⁻¹‖ * (2 * row 0 * row 1)) * ((1 / 2 : ℝ) ^ m 0 * (1 / 2 : ℝ) ^ m 1) := by
            dsimp only [cT]; rw [norm_mul, Fin.sum_univ_two, pow_add]
            gcongr; exact det_fin2_norm_le _ row hrowT
        _ = 2 * ‖P_pref⁻¹‖ * (row 0 * (1 / 2 : ℝ) ^ m 0) * (row 1 * (1 / 2 : ℝ) ^ m 1) := by ring
        _ = (2 * ‖P_pref⁻¹‖ * K 0 * K 1) * ∏ i : Fin 2, φ i (m i) := by
            rw [hhalf 0, hhalf 1, Fin.prod_univ_two]; ring
    · calc ‖cP m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i)
        _ ≤ (2 * row 0 * row 1) * ((1 / 2 : ℝ) ^ m 0 * (1 / 2 : ℝ) ^ m 1) := by
            rw [Fin.sum_univ_two, pow_add]; gcongr; exact det_fin2_norm_le _ row hrowP
        _ = 2 * (row 0 * (1 / 2 : ℝ) ^ m 0) * (row 1 * (1 / 2 : ℝ) ^ m 1) := by ring
        _ = (2 * K 0 * K 1) * ∏ i : Fin 2, φ i (m i) := by
            rw [hhalf 0, hhalf 1, Fin.prod_univ_two]; ring
  have hsum_coeff :
      Summable fun m : Fin 2 → ℕ ↦ ‖cT m - cP m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) :=
    ((summable_pi_prod_of_nonneg φ (fun _ _ ↦ norm_nonneg _) hphi_sum).mul_left
      (2 * (‖P_pref⁻¹‖ + 1) * K 0 * K 1)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
        have h1 := (hbd_TP m).1; have h2 := (hbd_TP m).2
        calc ‖cT m - cP m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i)
          _ ≤ (‖cT m‖ + ‖cP m‖) * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) := by
            gcongr; exact norm_sub_le _ _
          _ ≤ _ := by linarith
  obtain ⟨δ, hδ0, hδR, hne_sum⟩ := exists_delta_tsum_ne_zero L (fun m ↦ cT m - cP m)
    (by norm_num : (0 : ℝ) < 1 / 2) hc0_ne hsum_coeff
  refine ⟨δ, hδ0, by linarith, ?_⟩
  have hcas := qMellinBarnesSWA_eq_qCasoratian_of_pos hq0 hq1 (by norm_num : (0 : ℝ) < t_re)
    hδ0 a_re ha0 b I κ ha_inf ha_inf_opp (by omega)
  change P_pref * qMellinBarnesSWA q t a b I κ (δ : ℂ) =
    (thetaQ q (t * ∏ i : Fin 2, a (I i)) * ellipticVandermondeA q (fun i ↦ a (I i))) *
      (Matrix.of fun i j : Fin 2 ↦
        phiTypeA 2 q t a b (I i) κ
          ((-1 : ℂ) ^ (2 - 1) * q ^ ((2 : ℂ) / 2) * ((δ : ℂ) * q ^ (-(j.1 : ℤ))))).det at hcas
  have hq9 : ∀ j : Fin 2, (q : ℂ) ^ (-(j.1 : ℤ)) = ((9 : ℝ) ^ j.1 : ℂ) := fun j ↦ by
    dsimp [q, q_re]; rw [← Complex.ofReal_zpow, _root_.zpow_neg, zpow_natCast, one_div, inv_pow,
      inv_inv]; push_cast; rfl
  have hargT : ∀ j : Fin 2,
      -((-1 : ℂ) ^ (2 - 1) * q ^ ((2 : ℂ) / 2) * ((δ : ℂ) * q ^ (-(j.1 : ℤ)))) / (1 / 3 : ℂ) =
        (δ : ℂ) * uT j := fun j ↦ by
    rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one, hq9]; dsimp [q, q_re, uT]
    push_cast; ring
  have hargP : ∀ j : Fin 2, -((δ : ℂ) * q ^ (-(j.1 : ℤ))) / (1 / 3 : ℂ) = (δ : ℂ) * uP j :=
    fun j ↦ by rw [hq9]; dsimp [uP]; push_cast; ring
  have htrue_det :
      (Matrix.of fun i j : Fin 2 ↦
          phiTypeA 2 q t a b (I i) κ ((-1 : ℂ) ^ (2 - 1) * q ^ ((2 : ℂ) / 2) *
            ((δ : ℂ) * q ^ (-(j.1 : ℤ))))).det =
        ∑' m : Fin 2 → ℕ,
          (Matrix.of fun i j : Fin 2 ↦ g i (m i) * (uT j) ^ (L i + (m i : ℂ))).det *
            ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ)) := by
    rw [ht_eq]
    have he := fun i j ↦
      thm4_3_phiTypeA_entry hq0 hq1 ha0 I ha_inf ha_inf_opp hδ0 (huT_ne0 j) (hargT j) i
    have hcol : ∀ i j : Fin 2,
        phiTypeA 2 q (1 / 3 : ℂ) a b (I i) κ
            ((-1 : ℂ) ^ (2 - 1) * q ^ ((2 : ℂ) / 2) * ((δ : ℂ) * q ^ (-(j.1 : ℤ)))) =
          ∑' k : ℕ, (δ : ℂ) ^ (L i + (k : ℂ)) * (g i k * (uT j) ^ (L i + (k : ℂ))) :=
      fun i j ↦ (he i j).1
    simp_rw [hcol]
    exact det_tsum_factor_cpow L g (fun i j k ↦ (uT j) ^ (L i + (k : ℂ))) (fun i j ↦ (he i j).2)
  have hprint_det :
      (Matrix.of fun i j : Fin 2 ↦
          phiTypeA 2 q t a b (I i) κ ((δ : ℂ) * q ^ (-(j.1 : ℤ)))).det =
        ∑' m : Fin 2 → ℕ, cP m * ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ)) := by
    rw [ht_eq]
    have he := fun i j ↦
      thm4_3_phiTypeA_entry hq0 hq1 ha0 I ha_inf ha_inf_opp hδ0 (huP_ne0 j) (hargP j) i
    have hcol : ∀ i j : Fin 2,
        phiTypeA 2 q (1 / 3 : ℂ) a b (I i) κ ((δ : ℂ) * q ^ (-(j.1 : ℤ))) =
          ∑' k : ℕ, (δ : ℂ) ^ (L i + (k : ℂ)) * (g i k * (uP j) ^ (L i + (k : ℂ))) :=
      fun i j ↦ (he i j).1
    simp_rw [hcol]
    exact det_tsum_factor_cpow L g (fun i j k ↦ (uP j) ^ (L i + (k : ℂ))) (fun i j ↦ (he i j).2)
  have hLHS : qMellinBarnesSWA q t a b I κ (δ : ℂ) =
      (thetaQ q (t * ∏ i : Fin 2, a (I i)) * ellipticVandermondeA q (fun i ↦ a (I i))) *
        ∑' m : Fin 2 → ℕ, cT m * ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ)) := by
    rw [show qMellinBarnesSWA q t a b I κ (δ : ℂ) = P_pref⁻¹ * (P_pref *
        qMellinBarnesSWA q t a b I κ (δ : ℂ)) by rw [← mul_assoc, inv_mul_cancel₀ hP_ne0, one_mul],
      hcas, htrue_det, mul_left_comm, ← tsum_mul_left]
    congr 1; exact tsum_congr fun m ↦ by dsimp [cT]; ring
  have hsT := summable_coeff_mul_cpow_half L cT φ (fun _ _ ↦ norm_nonneg _) hphi_sum
    (fun m ↦ (hbd_TP m).1) hδ0 hδR
  have hsP := summable_coeff_mul_cpow_half L cP φ (fun _ _ ↦ norm_nonneg _) hphi_sum
    (fun m ↦ (hbd_TP m).2) hδ0 hδR
  intro heq; rw [hLHS, hprint_det] at heq
  have hdiff0 : (∑' m : Fin 2 → ℕ, (cT m - cP m) * ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ))) =
      0 := by
    simp_rw [sub_mul]; rw [hsT.tsum_sub hsP, mul_left_cancel₀ hC0_ne0 heq, sub_self]
  exact hne_sum (δ : ℂ) (by simp [Real.norm_of_nonneg hδ0.le]) hdiff0

private lemma summable_thm4_5_sub {q_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1)
    (a : Fin 2 → ℂ) (ha_ne0 : ∀ β : Fin 2, a β ≠ 0) {δ : ℝ} (hδ0 : 0 < δ)
    (I : Fin 2 ↪ Fin 2) (i j : Fin 2) (g₀ : ℂ) (sgn : ℕ → ℂ) (hsgn : ∀ k, ‖sgn k‖ = 1) :
    let q : ℂ := (q_re : ℂ)
    let L : ℂ := logQ q (a (I i))
    let qPowP : ℝ := q_re ^ ((2 : ℝ) - 1 / 2 - (j.1 : ℝ))
    let qPowM : ℝ := q_re ^ (-((2 : ℝ) - 1 / 2 - (j.1 : ℝ)))
    Summable fun k : ℕ ↦ ‖(δ : ℂ) ^ (L + (k : ℂ)) * ((g₀ * sgn k *
      phiSingleBCDCoeff q a Fin.elim0 (I i) 2 k) *
        ((qPowP : ℂ) ^ (L + (k : ℂ)) - (qPowM : ℂ) ^ (L + (k : ℂ))))‖ := by
  intro q L qPowP qPowM
  have hq_norm : ‖q‖ < 1 := by
    dsimp [q]; rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hp_pos : 0 < qPowP := Real.rpow_pos_of_pos hq0 _
  have hm_pos : 0 < qPowM := Real.rpow_pos_of_pos hq0 _
  have hp0 : (qPowP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  have hm0 : (qPowM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  have hd0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  have hp := (summable_norm_pow_mul_phiSingleBCDCoeff hq_norm hq_ne0 a Fin.elim0 (I i) 2
    ((qPowP : ℂ) * (δ : ℂ)) ha_ne0 (Or.inl (by norm_num))).mul_left
    (‖g₀ * (qPowP : ℂ) ^ L * (δ : ℂ) ^ L‖)
  have hm := (summable_norm_pow_mul_phiSingleBCDCoeff hq_norm hq_ne0 a Fin.elim0 (I i) 2
    ((qPowM : ℂ) * (δ : ℂ)) ha_ne0 (Or.inl (by norm_num))).mul_left
    (‖g₀ * (qPowM : ℂ) ^ L * (δ : ℂ) ^ L‖)
  refine (hp.add hm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hm0, Complex.cpow_add _ _ hd0,
    Complex.cpow_natCast, Complex.cpow_natCast, Complex.cpow_natCast]
  simp only [norm_mul, norm_pow, hsgn, mul_one, mul_pow, Complex.norm_real]
  calc ‖(δ : ℂ) ^ L‖ * ‖δ‖ ^ k * (‖g₀‖ * ‖phiSingleBCDCoeff q a Fin.elim0 (I i) 2 k‖ *
        ‖(qPowP : ℂ) ^ L * (qPowP : ℂ) ^ k - (qPowM : ℂ) ^ L * (qPowM : ℂ) ^ k‖)
    _ ≤ ‖(δ : ℂ) ^ L‖ * ‖δ‖ ^ k * (‖g₀‖ * ‖phiSingleBCDCoeff q a Fin.elim0 (I i) 2 k‖ *
          (‖(qPowP : ℂ) ^ L‖ * ‖qPowP‖ ^ k + ‖(qPowM : ℂ) ^ L‖ * ‖qPowM‖ ^ k)) := by
        gcongr
        exact (norm_sub_le _ _).trans (by simp only [norm_mul, norm_pow, Complex.norm_real]; rfl)
    _ = _ := by ring

private lemma thm4_5_phiBCD_sub
    {q_re : ℝ} (hq0 : 0 < q_re) (hq1 : q_re < 1)
    {a_re : Fin 2 → ℝ} (ha0 : ∀ β : Fin 2, 0 < a_re β)
    (I : Fin 2 ↪ Fin 2)
    (ha_inf_div : ∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) (q_re : ℂ) ≠ 0)
    (ha_inf_div_opp : ∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((q_re : ℂ) * (a_re (I i) : ℂ) / (a_re β : ℂ)) (q_re : ℂ) ≠ 0)
    (ha_inf_mul : ∀ (i β : Fin 2),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * (a_re (I i) : ℂ)) (q_re : ℂ) ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) (i j : Fin 2) :
    let q : ℂ := (q_re : ℂ)
    let a : Fin 2 → ℂ := fun β ↦ (a_re β : ℂ)
    let L : ℂ := logQ q (a (I i))
    let e : ℝ := (2 : ℝ) - 1 / 2 - (j.1 : ℝ)
    let qPowP : ℝ := q_re ^ e
    let qPowM : ℝ := q_re ^ (-e)
    let P₀ : ℂ := (∏ β : Fin 0, TauCeti.qPochhammerInf (Fin.elim0 β) q) /
      ∏ β : Fin 2, TauCeti.qPochhammerInf (a β) q
    let gT : ℕ → ℂ := fun k ↦
      a (I i) ^ (-(1 / 2 : ℂ)) * q ^ (((2 * (2 : ℤ) - 1 : ℤ) : ℂ) / 2 * L ^ 2) *
        q ^ (((5 - (2 * 2 - 1) : ℤ) : ℂ) / 2 * L ^ 2) *
        ((-1 : ℂ) ^ k * phiSingleBCDCoeff q a Fin.elim0 (I i) 2 k)
    let gP : ℕ → ℂ := fun k ↦
      a (I i) ^ (-(1 / 2 : ℂ)) * q ^ (((5 - (2 * 2 - 1) : ℤ) : ℂ) / 2 * L ^ 2) *
        phiSingleBCDCoeff q a Fin.elim0 (I i) 2 k
    (phiTypeBCDRepaired .B 2 q a Fin.elim0 (I i) 5 ((δ : ℂ) * q ^ ((2 : ℂ) - 1 / 2 - (j.1 : ℂ))) -
        phiTypeBCDRepaired .B 2 q a Fin.elim0 (I i) 5
          ((δ : ℂ) * q ^ (-((2 : ℂ) - 1 / 2 - (j.1 : ℂ)))) =
      ∑' k : ℕ, (δ : ℂ) ^ (L + (k : ℂ)) *
        (gT k * ((qPowP : ℂ) ^ (L + (k : ℂ)) - (qPowM : ℂ) ^ (L + (k : ℂ))))) ∧
      (Summable fun k : ℕ ↦ ‖(δ : ℂ) ^ (L + (k : ℂ)) *
        (gT k * ((qPowP : ℂ) ^ (L + (k : ℂ)) - (qPowM : ℂ) ^ (L + (k : ℂ))))‖) ∧
    (phiTypeBCD .B 2 q a Fin.elim0 (I i) 5 ((δ : ℂ) * q ^ ((2 : ℂ) - 1 / 2 - (j.1 : ℂ))) -
        phiTypeBCD .B 2 q a Fin.elim0 (I i) 5
          ((δ : ℂ) * q ^ (-((2 : ℂ) - 1 / 2 - (j.1 : ℂ)))) =
      P₀ * ∑' k : ℕ, (δ : ℂ) ^ (L + (k : ℂ)) *
        (gP k * ((qPowP : ℂ) ^ (L + (k : ℂ)) - (qPowM : ℂ) ^ (L + (k : ℂ))))) ∧
      Summable fun k : ℕ ↦ ‖(δ : ℂ) ^ (L + (k : ℂ)) *
        (gP k * ((qPowP : ℂ) ^ (L + (k : ℂ)) - (qPowM : ℂ) ^ (L + (k : ℂ))))‖ := by
  intro q a L e qPowP qPowM P₀ gT gP
  have hq_norm : ‖q‖ < 1 := by
    dsimp [q]; rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_log : Complex.log q ≠ 0 := log_ofReal_ne_zero_of_lt_one hq0 hq1
  have ha_ne0 : ∀ β : Fin 2, a β ≠ 0 := fun β ↦ Complex.ofReal_ne_zero.mpr (ha0 β).ne'
  have hp_pos : 0 < qPowP := Real.rpow_pos_of_pos hq0 _
  have hm_pos : 0 < qPowM := Real.rpow_pos_of_pos hq0 _
  have he_val : ((2 : ℂ) - 1 / 2 - (j.1 : ℂ)) = ((e : ℝ) : ℂ) := by dsimp [e]; push_cast; ring
  have hargP : (δ : ℂ) * q ^ ((e : ℝ) : ℂ) = ((δ * qPowP : ℝ) : ℂ) := by
    dsimp [qPowP, q]; rw [← Complex.ofReal_cpow hq0.le, ← Complex.ofReal_mul]
  have hargM : (δ : ℂ) * q ^ ((-e : ℝ) : ℂ) = ((δ * qPowM : ℝ) : ℂ) := by
    dsimp [qPowM, q]; rw [← Complex.ofReal_cpow hq0.le, ← Complex.ofReal_mul]
  let gT₀ : ℂ := a (I i) ^ (-(1 / 2 : ℂ)) * q ^ (((2 * (2 : ℤ) - 1 : ℤ) : ℂ) / 2 * L ^ 2) *
    q ^ (((5 - (2 * 2 - 1) : ℤ) : ℂ) / 2 * L ^ 2)
  let gP₀ : ℂ := a (I i) ^ (-(1 / 2 : ℂ)) * q ^ (((5 - (2 * 2 - 1) : ℤ) : ℂ) / 2 * L ^ 2)
  have hsT : Summable fun k : ℕ ↦ ‖(δ : ℂ) ^ (L + (k : ℂ)) *
      (gT k * ((qPowP : ℂ) ^ (L + (k : ℂ)) - (qPowM : ℂ) ^ (L + (k : ℂ))))‖ := by
    refine (summable_thm4_5_sub hq0 hq1 a ha_ne0 hδ0 I i j gT₀
      (fun k ↦ (-1 : ℂ) ^ k) (fun k ↦ by simp)).congr fun k ↦ ?_
    dsimp only [gT, gT₀, qPowP, qPowM, e]; congr 1; ring
  have hsP : Summable fun k : ℕ ↦ ‖(δ : ℂ) ^ (L + (k : ℂ)) *
      (gP k * ((qPowP : ℂ) ^ (L + (k : ℂ)) - (qPowM : ℂ) ^ (L + (k : ℂ))))‖ := by
    refine (summable_thm4_5_sub hq0 hq1 a ha_ne0 hδ0 I i j gP₀
      (fun _ ↦ 1) (fun _ ↦ by simp)).congr fun k ↦ ?_
    dsimp only [gP, gP₀, qPowP, qPowM, e]; congr 1; ring
  have hs_pm : ∀ (sgn : ℕ → ℂ) (hsgn : ∀ k, ‖sgn k‖ = 1) (u : ℝ) (hu : 0 < u),
      Summable fun k : ℕ ↦ sgn k * ((δ * u : ℝ) : ℂ) ^ (L + (k : ℂ)) *
        q ^ ((2 : ℂ) / 2 * L ^ 2) * phiSingleBCDCoeff q a Fin.elim0 (I i) 2 k :=
    fun sgn hsgn u hu ↦ by
      refine ((summable_norm_pow_mul_phiSingleBCDCoeff hq_norm hq_ne0 a Fin.elim0 (I i) 2
        ((δ * u : ℝ) : ℂ) ha_ne0 (Or.inl (by norm_num))).mul_left
        (‖((δ * u : ℝ) : ℂ) ^ L * q ^ ((2 : ℂ) / 2 * L ^ 2)‖)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) |>.of_norm
      have hdu0 : ((δ * u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hδ0 hu).ne'
      rw [Complex.cpow_add _ _ hdu0, Complex.cpow_natCast]
      simp only [norm_mul, norm_pow, hsgn, one_mul]; ring_nf; exact le_rfl
  have hk2 : (5 : ℤ) - (2 * ((2 : ℕ) : ℤ) - 1) = 2 := by norm_num
  refine ⟨?_, hsT, ?_, hsP⟩
  · rw [phiTypeBCDRepaired_def, phiTypeBCDRepaired_def]
    simp only [he_val, show -(e : ℂ) = ((-e : ℝ) : ℂ) by push_cast; ring, hargP, hargM, hk2,
      Int.cast_ofNat, show logQ q (a (I i)) = L from rfl]
    rw [← mul_sub, ← (hs_pm _ (fun k ↦ by simp) qPowP hp_pos).tsum_sub
      (hs_pm _ (fun k ↦ by simp) qPowM hm_pos), ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp only [gT, L]
    rw [ofReal_mul_cpow_of_pos hδ0 hp_pos, ofReal_mul_cpow_of_pos hδ0 hm_pos,
      show ((5 - (2 * 2 - 1) : ℤ) : ℂ) = 2 by norm_num]; ring
  · rw [phiTypeBCD_def, phiTypeBCD_def]
    simp only [he_val, show -(e : ℂ) = ((-e : ℝ) : ℂ) by push_cast; ring, hargP, hargM, hk2]
    have hdp0 : ((δ * qPowP : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hδ0 hp_pos).ne'
    have hdm0 : ((δ * qPowM : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hδ0 hm_pos).ne'
    have hs1 := hs_pm (fun _ ↦ 1) (fun _ ↦ by simp) qPowP hp_pos
    have hs2 := hs_pm (fun _ ↦ 1) (fun _ ↦ by simp) qPowM hm_pos
    simp only [one_mul] at hs1 hs2
    rw [phiSingleBCD_eq_tsum hq_norm hq_ne0 hq_log a Fin.elim0 (I i) 2 hdp0 ha_ne0
        (fun β hβ ↦ ha_inf_div i β hβ) (fun β hβ ↦ ha_inf_div_opp i β hβ)
        (fun β ↦ ha_inf_mul i β),
      phiSingleBCD_eq_tsum hq_norm hq_ne0 hq_log a Fin.elim0 (I i) 2 hdm0 ha_ne0
        (fun β hβ ↦ ha_inf_div i β hβ) (fun β hβ ↦ ha_inf_div_opp i β hβ)
        (fun β ↦ ha_inf_mul i β),
      show (∏ β : Fin 0, TauCeti.qPochhammerInf (Fin.elim0 β) q) /
        ∏ β : Fin 2, TauCeti.qPochhammerInf (a β) q = P₀ by rfl,
      show logQ q (a (I i)) = L from rfl,
      Int.cast_ofNat, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub, ← hs1.tsum_sub hs2,
      ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_; dsimp only [gP, L]
    rw [ofReal_mul_cpow_of_pos hδ0 hp_pos, ofReal_mul_cpow_of_pos hδ0 hm_pos,
      show ((5 - (2 * 2 - 1) : ℤ) : ℂ) = 2 by norm_num]; ring

private lemma norm_qPochhammerInf_fourth_lt_one (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    ‖TauCeti.qPochhammerInf (u : ℂ) (1 / 4 : ℂ)‖ < 1 := by
  have hbd := TauCeti.norm_qPochhammerInf_le (by norm_num : ‖(1 / 4 : ℂ)‖ < 1) (u : ℂ)
  have h1u : ‖(1 : ℂ) - (u : ℂ)‖ = 1 - u := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hq : ‖(1 / 4 : ℂ)‖ * ‖(u : ℂ)‖ / (1 - ‖(1 / 4 : ℂ)‖) = u / 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu0.le,
      show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]; ring
  have hexp := Real.exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ u / 3) (by linarith)
  have hle : (1 - u) * (1 / (1 - u / 3)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  rw [h1u, hq] at hbd; nlinarith

/-- **Counterexample to Theorem 4.5 (Eqs. 4.21–4.22, $G = B_2$)**: for $n = 2$, $r = 2$,
$s = 0$, $q = 1/4$, $a = (1/2, 1/3)$, and $\kappa = 5$ (satisfying all standing positivity,
non-resonance, and convergence hypotheses of Theorem 4.5), the weight-$0$ factor
$P_0 = ((1/2; 1/4)_\infty (1/3; 1/4)_\infty)^{-1}$ satisfies $\lVert P_0 \rVert > 1$ (so
$P_0 \neq 0, 1$ and $P_0^2 \neq P_0$), and placing $P_0$ inside $\varphi^{(\kappa)}_{B_2,\alpha}$
while omitting the Gaussian factor (printed Eq. 4.22) is refuted directly against
`qMellinBarnesSWBCD .B` at a positive real $z \in (0, 1)$. -/
theorem erratum_thm4_5_B2_weight_zero :
    let q_re : ℝ := 1 / 4
    let q : ℂ := (q_re : ℂ)
    let a_re : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 3 : ℝ)]
    let a : Fin 2 → ℂ := fun β ↦ (a_re β : ℂ)
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    let κ : ℤ := 5
    let P₀ : ℂ := (∏ β : Fin 0, TauCeti.qPochhammerInf (b β) q) /
      ∏ β : Fin 2, TauCeti.qPochhammerInf (a β) q
    (0 < q_re ∧ q_re < 1 ∧ (∀ β : Fin 2, 0 < a_re β) ∧
      (∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
        TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) q ≠ 0) ∧
      (∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
        TauCeti.qPochhammerInf (q * (a_re (I i) : ℂ) / (a_re β : ℂ)) q ≠ 0) ∧
      (∀ (i : Fin 2) (β : Fin 2),
        TauCeti.qPochhammerInf ((a_re β : ℂ) * (a_re (I i) : ℂ)) q ≠ 0) ∧
      ((0 : ℤ) - 2 < κ - (2 * 2 - 1))) ∧
    (P₀ ≠ 0 ∧ P₀ ≠ 1 ∧ P₀ ^ 2 ≠ P₀) ∧
    (∃ z_re : ℝ, 0 < z_re ∧ z_re < 1 ∧
      qMellinBarnesSWBCD .B q a b I κ (z_re : ℂ) ≠
        ellipticVandermondeB q (fun i ↦ a (I i)) *
          (Matrix.of fun i j : Fin 2 ↦
            phiTypeBCD .B 2 q a b (I i) κ ((z_re : ℂ) * q ^ ((2 : ℂ) - 1 / 2 - (j.1 : ℂ))) -
            phiTypeBCD .B 2 q a b (I i) κ
              ((z_re : ℂ) * q ^ (-((2 : ℂ) - 1 / 2 - (j.1 : ℂ))))).det) := by
  intro q_re q a_re a b I κ P₀
  have hq0 : 0 < q_re := by norm_num
  have hq1 : q_re < 1 := by norm_num
  have hq_norm : ‖q‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have ha0 : ∀ β : Fin 2, 0 < a_re β := fun β ↦ by fin_cases β <;> dsimp [a_re] <;> norm_num
  have ha_ne0 : ∀ β : Fin 2, a β ≠ 0 := fun β ↦ Complex.ofReal_ne_zero.mpr (ha0 β).ne'
  have ha_inf_div : ∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * ((a_re (I i) : ℂ))⁻¹) q ≠ 0 := fun i β hβ ↦ by
    have hne : β ≠ I i := Finset.ne_of_mem_erase hβ
    rw [← div_eq_mul_inv, ← Complex.ofReal_div]
    fin_cases i <;> fin_cases β
    · exact absurd rfl hne
    · dsimp [a_re, I]
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
    · dsimp [a_re, I]
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num)
        (Or.inr ⟨by norm_num, by norm_num [q_re]⟩)
    · exact absurd rfl hne
  have ha_inf_div_opp : ∀ i : Fin 2, ∀ β ∈ Finset.univ.erase (I i),
      TauCeti.qPochhammerInf (q * (a_re (I i) : ℂ) / (a_re β : ℂ)) q ≠ 0 := fun i β hβ ↦ by
    have hne : β ≠ I i := Finset.ne_of_mem_erase hβ
    dsimp [q]; rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
    fin_cases i <;> fin_cases β
    · exact absurd rfl hne
    · dsimp [a_re, I, q_re]
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
    · dsimp [a_re, I, q_re]
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
    · exact absurd rfl hne
  have ha_inf_mul : ∀ (i β : Fin 2),
      TauCeti.qPochhammerInf ((a_re β : ℂ) * (a_re (I i) : ℂ)) q ≠ 0 := fun i β ↦ by
    rw [← Complex.ofReal_mul]
    fin_cases i <;> fin_cases β <;> dsimp [a_re, I] <;>
      exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
  have hqp_prod_ne0 : (∏ β : Fin 2, TauCeti.qPochhammerInf (a β) q) ≠ 0 := by
    rw [Fin.prod_univ_two]; dsimp [a, a_re]
    exact mul_ne_zero
      (qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num)))
      (qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num)))
  have hP0_eq : P₀ =
      (TauCeti.qPochhammerInf (1 / 2 : ℂ) q * TauCeti.qPochhammerInf (1 / 3 : ℂ) q)⁻¹ := by
    simp [P₀, Fin.prod_univ_two, a, a_re]
  have hP0_gt1 : 1 < ‖P₀‖ := by
    have hq_val : q = (1 / 4 : ℂ) := by dsimp [q, q_re]; push_cast; rfl
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
    rw [hP0_eq, norm_inv, norm_mul, one_lt_inv₀ (by
      rw [← norm_mul]
      exact norm_pos_iff.mpr (by simpa [Fin.prod_univ_two, a, a_re] using hqp_prod_ne0))]
    rw [hq_val, h12, h13]
    calc ‖TauCeti.qPochhammerInf ((1 / 2 : ℝ) : ℂ) (1 / 4 : ℂ)‖ *
          ‖TauCeti.qPochhammerInf ((1 / 3 : ℝ) : ℂ) (1 / 4 : ℂ)‖
      _ ≤ ‖TauCeti.qPochhammerInf ((1 / 2 : ℝ) : ℂ) (1 / 4 : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left
            (norm_qPochhammerInf_fourth_lt_one (1 / 3) (by norm_num) (by norm_num)).le
            (norm_nonneg _)
      _ < 1 := by
          rw [mul_one]
          exact norm_qPochhammerInf_fourth_lt_one (1 / 2) (by norm_num) (by norm_num)
  have hP0_ne0 : P₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hP0_gt1; linarith
  have hP0_ne1 : P₀ ≠ 1 := fun h ↦ by rw [h, norm_one] at hP0_gt1; linarith
  have hP0_sq : P₀ ^ 2 ≠ P₀ := fun h ↦ by
    rcases mul_eq_zero.mp (by linear_combination h : P₀ * (P₀ - 1) = 0) with h0 | h1
    · exact hP0_ne0 h0
    · exact hP0_ne1 (sub_eq_zero.mp h1)
  refine ⟨⟨hq0, hq1, ha0, ha_inf_div, ha_inf_div_opp, ha_inf_mul, by omega⟩,
    ⟨hP0_ne0, hP0_ne1, hP0_sq⟩, ?_⟩
  have hVB_ne0 : ellipticVandermondeB q (fun i ↦ a (I i)) ≠ 0 := by
    rw [ellipticVandermondeB_def, Fin.prod_univ_two, Fin.prod_univ_two,
      show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
    refine mul_ne_zero (mul_ne_zero ?_ ?_)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero (ha_ne0 0)) ?_) ?_)
    · rw [show a (I 0) = ((1 / 2 : ℝ) : ℂ) by simp [I, a, a_re]]
      exact thetaQ_ne_zero_of_interval hq0 hq1 (by norm_num)
        (Or.inl (by norm_num)) (Or.inl (by norm_num [q_re]))
    · rw [show a (I 1) = ((1 / 3 : ℝ) : ℂ) by simp [I, a, a_re]]
      exact thetaQ_ne_zero_of_interval hq0 hq1 (by norm_num)
        (Or.inl (by norm_num)) (Or.inl (by norm_num [q_re]))
    · rw [show a (I 0) / a (I 1) = ((3 / 2 : ℝ) : ℂ) by simp [I, a, a_re]; norm_num]
      exact thetaQ_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩)
        (Or.inl (by norm_num [q_re]))
    · rw [show a (I 0) * a (I 1) = ((1 / 6 : ℝ) : ℂ) by simp [I, a, a_re]; norm_num]
      exact thetaQ_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
        (Or.inr ⟨by norm_num [q_re], by norm_num [q_re]⟩)
  let L : Fin 2 → ℂ := fun i ↦ logQ q (a (I i))
  let e : Fin 2 → ℝ := fun j ↦ (2 : ℝ) - 1 / 2 - (j.1 : ℝ)
  let qPowP : Fin 2 → ℝ := fun j ↦ q_re ^ (e j)
  let qPowM : Fin 2 → ℝ := fun j ↦ q_re ^ (-e j)
  have hqPow_pos : ∀ j : Fin 2, 0 < qPowP j ∧ 0 < qPowM j := fun j ↦
    ⟨Real.rpow_pos_of_pos hq0 _, Real.rpow_pos_of_pos hq0 _⟩
  have hqPow_le8 : ∀ j : Fin 2, qPowP j ≤ 8 ∧ qPowM j ≤ 8 := fun j ↦ by
    have h1 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    dsimp [qPowP, qPowM, e, q_re]
    rcases j with ⟨j, hj⟩
    interval_cases j
    · constructor
      · rw [show (2 : ℝ) - 1 / 2 - (↑(⟨0, hj⟩ : Fin 2).1 : ℝ) = (3 / 2 : ℝ) by norm_num, h1]
        norm_num
      · rw [show -((2 : ℝ) - 1 / 2 - (↑(⟨0, hj⟩ : Fin 2).1 : ℝ)) = -(3 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), h1]
        norm_num
    · constructor
      · rw [show (2 : ℝ) - 1 / 2 - (↑(⟨1, hj⟩ : Fin 2).1 : ℝ) = (1 / 2 : ℝ) by norm_num, h3]
        norm_num
      · rw [show -((2 : ℝ) - 1 / 2 - (↑(⟨1, hj⟩ : Fin 2).1 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), h3]
        norm_num
  let gT₀ : Fin 2 → ℂ := fun i ↦ a (I i) ^ (-(1 / 2 : ℂ)) *
    q ^ (((2 * (2 : ℤ) - 1 : ℤ) : ℂ) / 2 * L i ^ 2) *
    q ^ (((κ - (2 * 2 - 1) : ℤ) : ℂ) / 2 * L i ^ 2)
  let gP₀ : Fin 2 → ℂ := fun i ↦ a (I i) ^ (-(1 / 2 : ℂ)) *
    q ^ (((κ - (2 * 2 - 1) : ℤ) : ℂ) / 2 * L i ^ 2)
  let gT : Fin 2 → ℕ → ℂ := fun i k ↦ gT₀ i * ((-1 : ℂ) ^ k * phiSingleBCDCoeff q a b (I i) 2 k)
  let gP : Fin 2 → ℕ → ℂ := fun i k ↦ gP₀ i * phiSingleBCDCoeff q a b (I i) 2 k
  let cT : (Fin 2 → ℕ) → ℂ := fun m ↦
    (Matrix.of fun i j : Fin 2 ↦
      gT i (m i) * ((qPowP j : ℂ) ^ (L i + (m i : ℂ)) - (qPowM j : ℂ) ^ (L i + (m i : ℂ)))).det
  let cP : (Fin 2 → ℕ) → ℂ := fun m ↦
    P₀ * (Matrix.of fun i j : Fin 2 ↦
      gP i (m i) * ((qPowP j : ℂ) ^ (L i + (m i : ℂ)) - (qPowM j : ℂ) ^ (L i + (m i : ℂ)))).det
  have hqPow_L : ∀ i j : Fin 2,
      (qPowP j : ℂ) ^ L i - (qPowM j : ℂ) ^ L i = a (I i) ^ (e j : ℂ) - a (I i) ^ (-(e j : ℂ)) :=
    fun i j ↦ by
      have h1 := ofReal_mul_rpow_cpow_logQ hq0 hq1 (ha0 (I i)) (by norm_num : (0 : ℝ) < 1) (e j)
      have h2 := ofReal_mul_rpow_cpow_logQ hq0 hq1 (ha0 (I i)) (by norm_num : (0 : ℝ) < 1) (-e j)
      simp only [Complex.ofReal_one, one_mul, Complex.one_cpow] at h1 h2
      rw [← Complex.ofReal_cpow hq0.le] at h1 h2
      rw [Complex.ofReal_neg] at h2
      dsimp only [qPowP, qPowM, L, q, a]
      rw [h1, h2]
  have hcT0_ne0 : cT 0 ≠ 0 := by
    dsimp only [cT]; simp only [Pi.zero_apply, Nat.cast_zero, add_zero, hqPow_L]
    rw [det_mul_left_row (fun i : Fin 2 ↦ gT i 0)]
    have hg0 : ∀ i : Fin 2, gT i 0 ≠ 0 := fun i ↦ by
      dsimp only [gT, gT₀]
      rw [phiSingleBCDCoeff_def, phiSingleACoeff_def]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (cpow_ne_zero_of_ne_zero (ha_ne0 (I i)) _)
        (cpow_ne_zero_of_ne_zero hq_ne0 _)) (cpow_ne_zero_of_ne_zero hq_ne0 _))
        (mul_ne_zero (by norm_num) (mul_ne_zero ?_ ?_))
      · simp only [show Nat.choose 0 2 = 0 by decide, Nat.cast_zero, mul_zero, neg_zero,
          one_mul, zpow_zero, TauCeti.qPochhammer_zero, Finset.univ_eq_empty,
          Finset.prod_empty, mul_one]
        refine mul_ne_zero
          (div_ne_zero (by norm_num) (qPochhammerInf_ne_zero_of_interval hq0 hq1 hq0 (Or.inl hq1)))
          (div_ne_zero (by norm_num) ?_)
        rcases i with ⟨i, hi⟩
        interval_cases i
        · rw [show Finset.univ.erase (I ⟨0, hi⟩) = {1} by dsimp [I]; decide,
            Finset.prod_singleton]
          rw [show a 1 * (a (I ⟨0, hi⟩))⁻¹ = ((2 / 3 : ℝ) : ℂ) by
            simp [I, a, a_re]; norm_num]
          exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
        · rw [show Finset.univ.erase (I ⟨1, hi⟩) = {0} by dsimp [I]; decide,
            Finset.prod_singleton]
          rw [show a 0 * (a (I ⟨1, hi⟩))⁻¹ = ((3 / 2 : ℝ) : ℂ) by
            simp [I, a, a_re]; norm_num]
          exact qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num)
            (Or.inr ⟨by norm_num, by norm_num [q_re]⟩)
      · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_div, Fin.prod_univ_two, pow_zero,
          mul_one]
        refine inv_ne_zero ?_
        fin_cases i <;>
          · dsimp only [I, a]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            exact mul_ne_zero
              (qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num [a_re])
                (Or.inl (by norm_num [a_re])))
              (qPochhammerInf_ne_zero_of_interval hq0 hq1 (by norm_num [a_re])
                (Or.inl (by norm_num [a_re])))
    have hdet_ne :
        (Matrix.of fun i j : Fin 2 ↦ a (I i) ^ (e j : ℂ) - a (I i) ^ (-(e j : ℂ))).det ≠ 0 := by
      have hfac : ∀ i : Fin 2,
          (a (I i) ^ (e 0 : ℂ) - a (I i) ^ (-(e 0 : ℂ))) =
            a (I i) ^ (-(3 / 2 : ℂ)) * (a (I i) ^ 3 - 1) ∧
          (a (I i) ^ (e 1 : ℂ) - a (I i) ^ (-(e 1 : ℂ))) =
            a (I i) ^ (-(3 / 2 : ℂ)) * (a (I i) ^ 2 - a (I i)) := fun i ↦ by
        have h0 := ha_ne0 (I i)
        constructor
        · rw [show (e 0 : ℂ) = 3 / 2 by dsimp [e]; norm_num, mul_sub, mul_one,
            ← Complex.cpow_natCast (a (I i)) 3, ← Complex.cpow_add _ _ h0]
          norm_num
        · rw [show (e 1 : ℂ) = 1 / 2 by dsimp [e]; norm_num, mul_sub,
            ← Complex.cpow_natCast (a (I i)) 2, ← Complex.cpow_add _ _ h0,
            show a (I i) ^ (-(3 / 2 : ℂ)) * a (I i) =
              a (I i) ^ (-(3 / 2 : ℂ)) * a (I i) ^ (1 : ℂ) by rw [Complex.cpow_one],
            ← Complex.cpow_add _ _ h0]
          norm_num
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, (hfac 0).1, (hfac 0).2, (hfac 1).1,
        (hfac 1).2]
      rw [show (a (I 0) ^ (-(3 / 2 : ℂ)) * (a (I 0) ^ 3 - 1)) *
            (a (I 1) ^ (-(3 / 2 : ℂ)) * (a (I 1) ^ 2 - a (I 1))) -
          (a (I 0) ^ (-(3 / 2 : ℂ)) * (a (I 0) ^ 2 - a (I 0))) *
            (a (I 1) ^ (-(3 / 2 : ℂ)) * (a (I 1) ^ 3 - 1)) =
          (a (I 0) ^ (-(3 / 2 : ℂ)) * a (I 1) ^ (-(3 / 2 : ℂ))) *
            ((a (I 0) ^ 3 - 1) * (a (I 1) ^ 2 - a (I 1)) -
              (a (I 0) ^ 2 - a (I 0)) * (a (I 1) ^ 3 - 1)) by ring]
      refine mul_ne_zero (mul_ne_zero (cpow_ne_zero_of_ne_zero (ha_ne0 _) _)
        (cpow_ne_zero_of_ne_zero (ha_ne0 _) _)) ?_
      simp [a, a_re, I]; norm_num
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg0 i) hdet_ne
  have hc0_ne : cT 0 - cP 0 ≠ 0 := by
    let fac : ℂ := P₀ * q ^ (-(3 / 2 : ℂ) * (L 0 ^ 2 + L 1 ^ 2))
    have hrel : cP 0 = fac * cT 0 := by
      dsimp only [cP, cT]; simp only [Pi.zero_apply, Nat.cast_zero, add_zero, hqPow_L]
      rw [det_mul_left_row (fun i : Fin 2 ↦ gP i 0), det_mul_left_row (fun i : Fin 2 ↦ gT i 0),
        Fin.prod_univ_two, Fin.prod_univ_two]
      have hg_rel : ∀ i : Fin 2, gP i 0 = q ^ (-(3 / 2 : ℂ) * L i ^ 2) * gT i 0 := fun i ↦ by
        dsimp only [gP, gT, gP₀, gT₀]
        rw [show (((2 * (2 : ℤ) - 1 : ℤ) : ℂ) / 2 * L i ^ 2) = (3 / 2 : ℂ) * L i ^ 2 by
            push_cast; ring, pow_zero, one_mul]
        calc a (I i) ^ (-(1 / 2 : ℂ)) * q ^ (((κ - (2 * 2 - 1) : ℤ) : ℂ) / 2 * L i ^ 2) *
              phiSingleBCDCoeff q a b (I i) 2 0
          _ = (q ^ (-(3 / 2 : ℂ) * L i ^ 2) * q ^ ((3 / 2 : ℂ) * L i ^ 2)) *
                (a (I i) ^ (-(1 / 2 : ℂ)) * q ^ (((κ - (2 * 2 - 1) : ℤ) : ℂ) / 2 * L i ^ 2) *
                phiSingleBCDCoeff q a b (I i) 2 0) := by
              rw [← Complex.cpow_add _ _ hq_ne0,
                show -(3 / 2 : ℂ) * L i ^ 2 + (3 / 2 : ℂ) * L i ^ 2 = 0 by ring,
                Complex.cpow_zero, one_mul]
          _ = _ := by ring
      rw [hg_rel 0, hg_rel 1]; dsimp only [fac]; rw [mul_add, Complex.cpow_add _ _ hq_ne0]; ring
    have hfac_gt : 1 < ‖fac‖ := by
      have hL_real : ∀ i : Fin 2, L i = (((Real.log (a_re (I i)) / Real.log q_re : ℝ) : ℂ)) :=
        fun i ↦ by
          dsimp only [L, a, q]
          rw [logQ_def, ← Complex.ofReal_log (ha0 (I i)).le, ← Complex.ofReal_log hq0.le,
            ← Complex.ofReal_div]
      have hpow_ge : 1 ≤ ‖q ^ (-(3 / 2 : ℂ) * (L 0 ^ 2 + L 1 ^ 2))‖ := by
        rw [hL_real 0, hL_real 1,
          show -(3 / 2 : ℂ) * (↑(Real.log (a_re (I 0)) / Real.log q_re) ^ 2 +
              ↑(Real.log (a_re (I 1)) / Real.log q_re) ^ 2) =
            ((-(3 / 2 : ℝ) * ((Real.log (a_re (I 0)) / Real.log q_re) ^ 2 +
              (Real.log (a_re (I 1)) / Real.log q_re) ^ 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.ofReal_re, neg_mul,
          Real.rpow_neg hq0.le, one_le_inv₀ (Real.rpow_pos_of_pos hq0 _)]
        exact Real.rpow_le_one hq0.le hq1.le (by positivity)
      rw [show ‖fac‖ = ‖P₀‖ * ‖q ^ (-(3 / 2 : ℂ) * (L 0 ^ 2 + L 1 ^ 2))‖ by
        dsimp [fac]; rw [norm_mul]]
      nlinarith [norm_pos_iff.mpr hP0_ne0]
    rw [hrel]; intro heq
    rcases mul_eq_zero.mp (by linear_combination heq : (1 - fac) * cT 0 = 0) with h | h
    · have h1 : fac = 1 := (sub_eq_zero.mp h).symm
      rw [h1, norm_one] at hfac_gt; linarith
    · exact hcT0_ne0 h
  let φ : Fin 2 → ℕ → ℝ := fun i k ↦ ‖(4 : ℂ) ^ k * phiSingleBCDCoeff q a b (I i) 2 k‖
  have hphi_sum : ∀ i : Fin 2, Summable (φ i) := fun i ↦
    summable_norm_pow_mul_phiSingleBCDCoeff hq_norm hq_ne0 a b (I i) 2 4 ha_ne0
      (Or.inl (by norm_num))
  let K : Fin 2 → ℝ := fun i ↦
    (‖gT₀ i‖ + ‖gP₀ i‖) *
      (max ‖(qPowP 0 : ℂ) ^ L i‖ ‖(qPowP 1 : ℂ) ^ L i‖ +
        max ‖(qPowM 0 : ℂ) ^ L i‖ ‖(qPowM 1 : ℂ) ^ L i‖)
  have hbd_TP : ∀ m : Fin 2 → ℕ,
      (‖cT m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) ≤ (2 * K 0 * K 1) * ∏ i : Fin 2, φ i (m i)) ∧
      (‖cP m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) ≤
        (2 * ‖P₀‖ * K 0 * K 1) * ∏ i : Fin 2, φ i (m i)) := fun m ↦ by
    let row : Fin 2 → ℝ := fun i ↦ K i * ‖(8 : ℂ) ^ m i * phiSingleBCDCoeff q a b (I i) 2 (m i)‖
    have hqPow_term : ∀ (i j : Fin 2) (k : ℕ),
        ‖(qPowP j : ℂ) ^ (L i + (k : ℂ)) - (qPowM j : ℂ) ^ (L i + (k : ℂ))‖ ≤
          (max ‖(qPowP 0 : ℂ) ^ L i‖ ‖(qPowP 1 : ℂ) ^ L i‖ +
            max ‖(qPowM 0 : ℂ) ^ L i‖ ‖(qPowM 1 : ℂ) ^ L i‖) * (8 : ℝ) ^ k := fun i j k ↦ by
      have hp0 : (qPowP j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hqPow_pos j).1.ne'
      have hm0 : (qPowM j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hqPow_pos j).2.ne'
      rw [Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hm0, Complex.cpow_natCast,
        Complex.cpow_natCast]
      have hp_le : ‖(qPowP j : ℂ) ^ k‖ ≤ (8 : ℝ) ^ k := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hqPow_pos j).1.le]
        exact pow_le_pow_left₀ (hqPow_pos j).1.le (hqPow_le8 j).1 _
      have hm_le : ‖(qPowM j : ℂ) ^ k‖ ≤ (8 : ℝ) ^ k := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hqPow_pos j).2.le]
        exact pow_le_pow_left₀ (hqPow_pos j).2.le (hqPow_le8 j).2 _
      have hLP : ‖(qPowP j : ℂ) ^ L i‖ ≤ max ‖(qPowP 0 : ℂ) ^ L i‖ ‖(qPowP 1 : ℂ) ^ L i‖ := by
        fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
      have hLM : ‖(qPowM j : ℂ) ^ L i‖ ≤ max ‖(qPowM 0 : ℂ) ^ L i‖ ‖(qPowM 1 : ℂ) ^ L i‖ := by
        fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]
      calc ‖(qPowP j : ℂ) ^ L i * (qPowP j : ℂ) ^ k - (qPowM j : ℂ) ^ L i * (qPowM j : ℂ) ^ k‖
        _ ≤ ‖(qPowP j : ℂ) ^ L i‖ * ‖(qPowP j : ℂ) ^ k‖ +
              ‖(qPowM j : ℂ) ^ L i‖ * ‖(qPowM j : ℂ) ^ k‖ :=
            (norm_sub_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
        _ ≤ max ‖(qPowP 0 : ℂ) ^ L i‖ ‖(qPowP 1 : ℂ) ^ L i‖ * (8 : ℝ) ^ k +
              max ‖(qPowM 0 : ℂ) ^ L i‖ ‖(qPowM 1 : ℂ) ^ L i‖ * (8 : ℝ) ^ k :=
            add_le_add (mul_le_mul hLP hp_le (norm_nonneg _) (by positivity))
              (mul_le_mul hLM hm_le (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have hrowT : ∀ i j : Fin 2, ‖gT i (m i) * ((qPowP j : ℂ) ^ (L i + (m i : ℂ)) -
          (qPowM j : ℂ) ^ (L i + (m i : ℂ)))‖ ≤ row i := fun i j ↦ by
      have hgn : ‖gT i (m i)‖ = ‖gT₀ i‖ * ‖phiSingleBCDCoeff q a b (I i) 2 (m i)‖ := by
        calc ‖gT i (m i)‖
          _ = ‖gT₀ i‖ * ‖(-1 : ℂ) ^ m i * phiSingleBCDCoeff q a b (I i) 2 (m i)‖ :=
              norm_mul _ _
          _ = ‖gT₀ i‖ * ‖phiSingleBCDCoeff q a b (I i) 2 (m i)‖ := by
              congr 1; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      rw [norm_mul, hgn]
      calc (‖gT₀ i‖ * ‖phiSingleBCDCoeff q a b (I i) 2 (m i)‖) *
            ‖(qPowP j : ℂ) ^ (L i + (m i : ℂ)) - (qPowM j : ℂ) ^ (L i + (m i : ℂ))‖
        _ ≤ ((‖gT₀ i‖ + ‖gP₀ i‖) * ‖phiSingleBCDCoeff q a b (I i) 2 (m i)‖) *
              ((max ‖(qPowP 0 : ℂ) ^ L i‖ ‖(qPowP 1 : ℂ) ^ L i‖ +
                max ‖(qPowM 0 : ℂ) ^ L i‖ ‖(qPowM 1 : ℂ) ^ L i‖) * (8 : ℝ) ^ m i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (gP₀ i)])
              (norm_nonneg _)) (hqPow_term i j (m i)) (norm_nonneg _) (by positivity)
        _ = row i := by dsimp only [row, K]; simp only [norm_mul, norm_pow,
            show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num]; ring
    have hrowP : ∀ i j : Fin 2, ‖gP i (m i) * ((qPowP j : ℂ) ^ (L i + (m i : ℂ)) -
          (qPowM j : ℂ) ^ (L i + (m i : ℂ)))‖ ≤ row i := fun i j ↦ by
      dsimp only [gP]; rw [norm_mul, norm_mul]
      calc (‖gP₀ i‖ * ‖phiSingleBCDCoeff q a b (I i) 2 (m i)‖) *
            ‖(qPowP j : ℂ) ^ (L i + (m i : ℂ)) - (qPowM j : ℂ) ^ (L i + (m i : ℂ))‖
        _ ≤ ((‖gT₀ i‖ + ‖gP₀ i‖) * ‖phiSingleBCDCoeff q a b (I i) 2 (m i)‖) *
              ((max ‖(qPowP 0 : ℂ) ^ L i‖ ‖(qPowP 1 : ℂ) ^ L i‖ +
                max ‖(qPowM 0 : ℂ) ^ L i‖ ‖(qPowM 1 : ℂ) ^ L i‖) * (8 : ℝ) ^ m i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (gT₀ i)])
              (norm_nonneg _)) (hqPow_term i j (m i)) (norm_nonneg _) (by positivity)
        _ = row i := by dsimp only [row, K]; simp only [norm_mul, norm_pow,
            show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num]; ring
    have hhalf : ∀ i : Fin 2, row i * (1 / 2 : ℝ) ^ m i = K i * φ i (m i) := fun i ↦ by
      dsimp only [row, φ]; simp only [norm_mul, norm_pow, show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num,
        show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num, show (4 : ℝ) = 8 * (1 / 2) by norm_num, mul_pow]; ring
    refine ⟨?_, ?_⟩
    · calc ‖cT m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i)
        _ ≤ (2 * row 0 * row 1) * ((1 / 2 : ℝ) ^ m 0 * (1 / 2 : ℝ) ^ m 1) := by
            rw [Fin.sum_univ_two, pow_add]; gcongr; exact det_fin2_norm_le _ row hrowT
        _ = 2 * (row 0 * (1 / 2 : ℝ) ^ m 0) * (row 1 * (1 / 2 : ℝ) ^ m 1) := by ring
        _ = (2 * K 0 * K 1) * ∏ i : Fin 2, φ i (m i) := by
            rw [hhalf 0, hhalf 1, Fin.prod_univ_two]; ring
    · calc ‖cP m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i)
        _ ≤ (‖P₀‖ * (2 * row 0 * row 1)) * ((1 / 2 : ℝ) ^ m 0 * (1 / 2 : ℝ) ^ m 1) := by
            dsimp only [cP]; rw [norm_mul, Fin.sum_univ_two, pow_add]
            gcongr; exact det_fin2_norm_le _ row hrowP
        _ = 2 * ‖P₀‖ * (row 0 * (1 / 2 : ℝ) ^ m 0) * (row 1 * (1 / 2 : ℝ) ^ m 1) := by ring
        _ = (2 * ‖P₀‖ * K 0 * K 1) * ∏ i : Fin 2, φ i (m i) := by
            rw [hhalf 0, hhalf 1, Fin.prod_univ_two]; ring
  have hsum_coeff :
      Summable fun m : Fin 2 → ℕ ↦ ‖cT m - cP m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) :=
    ((summable_pi_prod_of_nonneg φ (fun _ _ ↦ norm_nonneg _) hphi_sum).mul_left
      (2 * (1 + ‖P₀‖) * K 0 * K 1)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
        have h1 := (hbd_TP m).1; have h2 := (hbd_TP m).2
        calc ‖cT m - cP m‖ * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i)
          _ ≤ (‖cT m‖ + ‖cP m‖) * (1 / 2 : ℝ) ^ (∑ i : Fin 2, m i) := by
            gcongr; exact norm_sub_le _ _
          _ ≤ _ := by linarith
  obtain ⟨δ, hδ0, hδR, hne_sum⟩ := exists_delta_tsum_ne_zero L (fun m ↦ cT m - cP m)
    (by norm_num : (0 : ℝ) < 1 / 2) hc0_ne hsum_coeff
  refine ⟨δ, hδ0, by linarith, ?_⟩
  have hcas := qMellinBarnesSWBCD_B_eq_qCasoratian_of_pos hq0 hq1 hδ0 a_re ha0 b I κ
    ha_inf_div ha_inf_div_opp ha_inf_mul (by omega)
  change qMellinBarnesSWBCD .B q a b I κ (δ : ℂ) =
    (P₀ * ellipticVandermondeB q (fun i ↦ a (I i))) *
      (Matrix.of fun i j : Fin 2 ↦
        phiTypeBCDRepaired .B 2 q a b (I i) κ ((δ : ℂ) * q ^ ((2 : ℂ) - 1 / 2 - (j.1 : ℂ))) -
        phiTypeBCDRepaired .B 2 q a b (I i) κ
          ((δ : ℂ) * q ^ (-((2 : ℂ) - 1 / 2 - (j.1 : ℂ))))).det at hcas
  have htrue_det :
      (Matrix.of fun i j : Fin 2 ↦
          phiTypeBCDRepaired .B 2 q a b (I i) κ ((δ : ℂ) * q ^ ((2 : ℂ) - 1 / 2 - (j.1 : ℂ))) -
          phiTypeBCDRepaired .B 2 q a b (I i) κ
            ((δ : ℂ) * q ^ (-((2 : ℂ) - 1 / 2 - (j.1 : ℂ))))).det =
        ∑' m : Fin 2 → ℕ, cT m * ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ)) := by
    have he := fun i j ↦
      thm4_5_phiBCD_sub hq0 hq1 ha0 I ha_inf_div ha_inf_div_opp ha_inf_mul hδ0 i j
    have hcol : ∀ i j : Fin 2,
        phiTypeBCDRepaired .B 2 q a b (I i) κ ((δ : ℂ) * q ^ ((2 : ℂ) - 1 / 2 - (j.1 : ℂ))) -
          phiTypeBCDRepaired .B 2 q a b (I i) κ
            ((δ : ℂ) * q ^ (-((2 : ℂ) - 1 / 2 - (j.1 : ℂ)))) =
        ∑' k : ℕ, (δ : ℂ) ^ (L i + (k : ℂ)) * (gT i k *
          ((qPowP j : ℂ) ^ (L i + (k : ℂ)) - (qPowM j : ℂ) ^ (L i + (k : ℂ)))) :=
      fun i j ↦ (he i j).1
    simp_rw [hcol]
    exact det_tsum_factor_cpow L gT
      (fun i j k ↦ (qPowP j : ℂ) ^ (L i + (k : ℂ)) - (qPowM j : ℂ) ^ (L i + (k : ℂ)))
      (fun i j ↦ (he i j).2.1)
  have hprint_det :
      ellipticVandermondeB q (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin 2 ↦
          phiTypeBCD .B 2 q a b (I i) κ ((δ : ℂ) * q ^ ((2 : ℂ) - 1 / 2 - (j.1 : ℂ))) -
          phiTypeBCD .B 2 q a b (I i) κ
            ((δ : ℂ) * q ^ (-((2 : ℂ) - 1 / 2 - (j.1 : ℂ))))).det =
      (P₀ * ellipticVandermondeB q (fun i ↦ a (I i))) *
        ∑' m : Fin 2 → ℕ, cP m * ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ)) := by
    have he := fun i j ↦
      thm4_5_phiBCD_sub hq0 hq1 ha0 I ha_inf_div ha_inf_div_opp ha_inf_mul hδ0 i j
    have hcol : ∀ i j : Fin 2,
        phiTypeBCD .B 2 q a b (I i) κ ((δ : ℂ) * q ^ ((2 : ℂ) - 1 / 2 - (j.1 : ℂ))) -
          phiTypeBCD .B 2 q a b (I i) κ
            ((δ : ℂ) * q ^ (-((2 : ℂ) - 1 / 2 - (j.1 : ℂ)))) =
        P₀ * ∑' k : ℕ, (δ : ℂ) ^ (L i + (k : ℂ)) * (gP i k *
          ((qPowP j : ℂ) ^ (L i + (k : ℂ)) - (qPowM j : ℂ) ^ (L i + (k : ℂ)))) :=
      fun i j ↦ (he i j).2.2.1
    simp_rw [hcol]
    rw [det_mul_left_row (fun _ : Fin 2 ↦ P₀), Fin.prod_univ_two,
      det_tsum_factor_cpow L gP
        (fun i j k ↦ (qPowP j : ℂ) ^ (L i + (k : ℂ)) - (qPowM j : ℂ) ^ (L i + (k : ℂ)))
        (fun i j ↦ (he i j).2.2.2)]
    rw [show (ellipticVandermondeB q fun i ↦ a (I i)) *
          ((P₀ * P₀) * ∑' m : Fin 2 → ℕ,
            (Matrix.of fun i j : Fin 2 ↦
              gP i (m i) * ((qPowP j : ℂ) ^ (L i + (m i : ℂ)) -
                (qPowM j : ℂ) ^ (L i + (m i : ℂ)))).det *
              ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ))) =
        (P₀ * ellipticVandermondeB q fun i ↦ a (I i)) *
          (P₀ * ∑' m : Fin 2 → ℕ,
            (Matrix.of fun i j : Fin 2 ↦
              gP i (m i) * ((qPowP j : ℂ) ^ (L i + (m i : ℂ)) -
                (qPowM j : ℂ) ^ (L i + (m i : ℂ)))).det *
              ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ))) by ring,
      ← tsum_mul_left]
    congr 1; exact tsum_congr fun m ↦ by dsimp [cP]; ring
  have hsT := summable_coeff_mul_cpow_half L cT φ (fun _ _ ↦ norm_nonneg _) hphi_sum
    (fun m ↦ (hbd_TP m).1) hδ0 hδR
  have hsP := summable_coeff_mul_cpow_half L cP φ (fun _ _ ↦ norm_nonneg _) hphi_sum
    (fun m ↦ (hbd_TP m).2) hδ0 hδR
  intro heq
  rw [hcas, htrue_det, hprint_det] at heq
  have hdiff0 : (∑' m : Fin 2 → ℕ, (cT m - cP m) * ∏ i : Fin 2, (δ : ℂ) ^ (L i + (m i : ℂ))) =
      0 := by
    simp_rw [sub_mul]; rw [hsT.tsum_sub hsP, mul_left_cancel₀ (mul_ne_zero hP0_ne0 hVB_ne0) heq,
      sub_self]
  exact hne_sum (δ : ℂ) (by simp [Real.norm_of_nonneg hδ0.le]) hdiff0

/-- **Counterexample to Eq. (4.23a)**: at $n = 2$, $q = 1/4$, $a = (1/2, 1/3)$ (so
$a_0 q^{1/2} = 1/4$), and $m = (1, 0)$, the true shift exponent $-2(n-1)m_0 = -2$ in
`thetaQ_shift_typeD_prod` yields $(a_0 q^{1/2})^{-2} = 16$, whereas the printed exponent
$-(n-1)m_0 = -1$ in Eq. (4.23a) yields $(a_0 q^{1/2})^{-1} = 4 \neq 16$, refuting the printed
Eq. (4.23a) product identity on `thetaQ` directly. -/
theorem erratum_eq4_23a_D2_exponent :
    let q : ℂ := 1 / 4
    let a : Fin 2 → ℂ := ![(1 / 2 : ℂ), (1 / 3 : ℂ)]
    let m : Fin 2 → ℕ := ![1, 0]
    (a 0 * q ^ ((1 : ℂ) / 2)) ^ (-(2 * ((2 : ℤ) - 1) * (1 : ℤ))) = 16 ∧
      (a 0 * q ^ ((1 : ℂ) / 2)) ^ (-(((2 : ℤ) - 1) * (1 : ℤ))) = 4 ∧
      (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i,
          (a i * q ^ m i)⁻¹ * thetaQ q (a i * q ^ m i / (a j * q ^ m j)) *
            thetaQ q (a i * q ^ m i * (a j * q ^ m j))) ≠
        ellipticVandermondeD q a *
          ∏ i : Fin 2, (a i * q ^ ((1 : ℂ) / 2)) ^ (-(((2 : ℤ) - 1) * (m i : ℤ))) *
            q ^ (-(2 * ((2 : ℤ) - 1) * ((m i).choose 2 : ℤ))) := by
  intro q a m
  have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hq_val : q = ((1 / 4 : ℝ) : ℂ) := by dsimp [q]; push_cast; rfl
  have ha0 : ∀ i : Fin 2, a i ≠ 0 := fun i ↦ by fin_cases i <;> simp [a]
  have hq_half : q ^ ((1 : ℂ) / 2) = 1 / 2 := by
    rw [show q = (((1 / 2 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) by dsimp [q]; push_cast; norm_num,
      ofReal_mul_cpow_of_pos (by norm_num) (by norm_num), ← Complex.cpow_add _ _ (by norm_num),
      show ((1 : ℂ) / 2 + (1 : ℂ) / 2) = 1 by norm_num, Complex.cpow_one]
    push_cast; norm_num
  have hbase : a 0 * q ^ ((1 : ℂ) / 2) = 1 / 4 := by rw [hq_half]; dsimp [a]; norm_num
  refine ⟨by rw [hbase]; norm_num, by rw [hbase]; norm_num, ?_⟩
  rw [thetaQ_shift_typeD_prod (by dsimp [q]; norm_num) (by dsimp [q]; norm_num) a ha0 m]
  have hV_ne0 : ellipticVandermondeD q a ≠ 0 := by
    rw [ellipticVandermondeD_def, Fin.prod_univ_two,
      show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (ha0 0)) ?_) ?_
    · rw [hq_val, show a 0 / a 1 = ((3 / 2 : ℝ) : ℂ) by simp [a]; norm_num]
      exact thetaQ_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩)
        (Or.inl (by norm_num))
    · rw [hq_val, show a 0 * a 1 = ((1 / 6 : ℝ) : ℂ) by simp [a]; norm_num]
      exact thetaQ_ne_zero_of_interval hq0 hq1 (by norm_num) (Or.inl (by norm_num))
        (Or.inr ⟨by norm_num, by norm_num⟩)
  simp only [Fin.prod_univ_two, m, Matrix.cons_val_zero, Matrix.cons_val_one,
    show Nat.choose 1 2 = 0 by decide, show Nat.choose 0 2 = 0 by decide,
    Nat.cast_zero, Nat.cast_one, mul_zero, neg_zero, zpow_zero, mul_one]
  rw [hbase]
  intro heq; have h2 := mul_left_cancel₀ hV_ne0 heq; norm_num at h2

/-- **Verification for Remark 4.6**: for $n = 3$, type $C_3$ has $\kappa$-shift
$2n + 2 = 8 = 2 h^\vee(C_3)$ (since $h^\vee(C_3) = 4$, so $2n + 2 \neq h^\vee(C_3)$), whereas
type $D_3$ has $\kappa$-shift $2n - 2 = 4 = h^\vee(D_3)$, confirming that Remark 4.6's prose list
"$G = A_{n-1}, B_n, C_n$" refers to "$G = A_{n-1}, B_n, D_n$". -/
theorem erratum_remark4_6_typo :
    dualCoxeterNumber .C 3 = 4 ∧
      (2 * (3 : ℤ) + 2 = 2 * (dualCoxeterNumber .C 3 : ℤ)) ∧
      (2 * (3 : ℤ) + 2 ≠ (dualCoxeterNumber .C 3 : ℤ)) ∧
      dualCoxeterNumber .D 3 = 4 ∧
      (2 * (3 : ℤ) - 2 = (dualCoxeterNumber .D 3 : ℤ)) := by
  simp [dualCoxeterNumber_def]

end Papers.arxiv_2603_12438
