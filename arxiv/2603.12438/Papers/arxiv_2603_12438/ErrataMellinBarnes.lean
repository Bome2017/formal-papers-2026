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

public import Papers.arxiv_2603_12438.MellinBarnesBCD

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Section 3 Source Discrepancies in `arXiv:2603.12438v1`

This module formalizes concrete counterexamples on genuine carriers under all standing domain
hypotheses for the Section 3 mathematical discrepancies in Taro Kimura, *"Determinantal formulas
for Sklyanin--Whittaker integrals"* (`arXiv:2603.12438v1`, `draft.v1.tex`) documented in
`Papers/arxiv_2603_12438/README.md`, verified under standard Lean axioms.

## Main declarations

* `erratum_thm3_2_sign_and_monodromy`, `erratum_thm3_2_monodromy_n3`: Theorem 3.2
  (Eqs. (3.11)–(3.12)) omits the $(-1)^{\binom{n}{2}}$ sign from swapping
  $a_{I(i)} - a_{I(j)}$ to $a_{I(j)} - a_{I(i)}$ and leaves branch monodromy
  $\prod_j \exp(2\pi\mathrm{i}\lfloor (n-1)/2 \rfloor a_{I(j)}) = 1$ implicit at $n \ge 3$
  (both refuted directly against `mellinBarnesSWA`).
* `erratum_thm3_4_B2_weight_zero`: Theorem 3.4 (Eqs. (3.21)–(3.22)) places the weight-$0$ Gamma
  ratio inside $\psi_{B_n,\alpha}$ (raising it to power $n$ instead of power $1$, refuted against
  `mellinBarnesSWBCD .B` on separated parameters $a = (1/4, 3/8)$).
-/

public section

namespace Papers.arxiv_2603_12438

open Complex Matrix
open scoped BigOperators

private lemma prod_cpow_add_nat {n : ℕ} (α : Fin n → ℂ) {z : ℂ} (hz : z ≠ 0) (m : Fin n → ℕ) :
    (∏ i : Fin n, z ^ (α i + (m i : ℂ))) =
      (∏ i : Fin n, z ^ (α i)) * z ^ (∑ i : Fin n, m i) := by
  calc (∏ i : Fin n, z ^ (α i + (m i : ℂ)))
    _ = ∏ i : Fin n, (z ^ (α i) * z ^ (m i)) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [Complex.cpow_add _ _ hz, Complex.cpow_natCast]
    _ = (∏ i : Fin n, z ^ (α i)) * ∏ i : Fin n, z ^ (m i) := Finset.prod_mul_distrib
    _ = (∏ i : Fin n, z ^ (α i)) * z ^ (∑ i : Fin n, m i) := by
        rw [Finset.prod_pow_eq_pow_sum]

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
  have hsum_g : (∑' m : Fin n → ℕ, g m) = c 0 + ∑' m : Fin n → ℕ, tail m := by
    have hsplit : ∀ m : Fin n → ℕ, g m = (if m = 0 then c 0 else 0) + tail m := fun m ↦ by
      dsimp only [tail]; split_ifs with hm0
      · subst hm0; simp [g]
      · ring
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


/-! ### 3. Theorems 3.2 and 3.4 (Eqs. 3.11–3.12, 3.21–3.22) -/

private lemma gamma_ne_zero_of_not_nonpos_int {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    Complex.Gamma (x : ℂ) ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hx m (Complex.ofReal_injective (by simpa using hm))

private lemma prod_range_add_one_eq_fact (m : ℕ) :
    (∏ k ∈ Finset.range m, ((k : ℝ) + 1)) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

private lemma summable_poly_mul_half_pow (d : ℕ) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ d * (1 / 2 : ℝ) ^ k := by
  have h1 : Summable fun k : ℕ ↦ (2 : ℝ) ^ d *
      ((k : ℝ) ^ d * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) :=
    ((summable_pow_mul_geometric_of_norm_lt_one d (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left _
  refine h1.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hpow : ((k : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * ((k : ℝ) ^ d + 1) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Nat.cast_zero, zero_add, one_pow]
      exact (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [pow_nonneg (le_refl (0 : ℝ)) d])).trans_eq' rfl
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      calc ((k : ℝ) + 1) ^ d ≤ (2 * (k : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (2 : ℝ) ^ d * (k : ℝ) ^ d := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ d * ((k : ℝ) ^ d + 1) := by gcongr; linarith
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by ring)

private lemma norm_gamma_add_nat_le {y : ℝ} (hy0 : -1 ≤ y) (hy1 : y ≤ 1)
    (hy_ne : ∀ k : ℕ, y + k ≠ 0) (m : ℕ) :
    ‖Complex.Gamma ((y : ℂ) + m)‖ ≤ (m.factorial : ℝ) * ‖Complex.Gamma (y : ℂ)‖ := by
  have hrec : ∀ k : ℕ, Complex.Gamma ((y : ℂ) + k) =
      (∏ j ∈ Finset.range k, ((y : ℂ) + j)) * Complex.Gamma (y : ℂ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        Complex.Gamma_add_one _ (by exact_mod_cast hy_ne k), ih, Finset.prod_range_succ]; ring
  rw [hrec m, norm_mul, norm_prod, ← prod_range_add_one_eq_fact m]
  refine mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_) (norm_nonneg _)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma norm_gamma_sub_nat_le {x : ℝ} (hx : x ≤ 1 / 2)
    (hx_ne : ∀ k : ℕ, x ≠ -(k : ℝ)) (hx_sub : ∀ k : ℕ, x - (k + 1) ≠ 0) (m : ℕ) :
    ‖Complex.Gamma ((x : ℂ) - m)‖ ≤ ‖Complex.Gamma (x : ℂ)‖ * 2 ^ m / (m.factorial : ℝ) := by
  have hGx : Complex.Gamma (x : ℂ) ≠ 0 := gamma_ne_zero_of_not_nonpos_int hx_ne
  have hrat := gamma_div_gamma_sub_nat m hGx fun k _ ↦ by exact_mod_cast hx_sub k
  have heval : ∀ n : ℕ, Polynomial.eval (1 - (x : ℂ)) (ascPochhammer ℂ n) =
      ∏ k ∈ Finset.range n, (1 - (x : ℂ) + k) := fun n ↦ by
    induction n with
    | zero => simp [ascPochhammer_zero]
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Finset.prod_range_succ]
      simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
  have hpe_ne : Polynomial.eval (1 - (x : ℂ)) (ascPochhammer ℂ m) ≠ 0 := by
    rw [heval m, Finset.prod_ne_zero_iff]; intro k _ h0
    have hr := congrArg Complex.re h0; simp at hr; linarith
  have hGm : Complex.Gamma ((x : ℂ) - m) ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at hrat; exact mul_ne_zero (pow_ne_zero m (by norm_num)) hpe_ne hrat.symm
  have hGeq : ‖Complex.Gamma ((x : ℂ) - m)‖ =
      ‖Complex.Gamma (x : ℂ)‖ / ‖Polynomial.eval (1 - (x : ℂ)) (ascPochhammer ℂ m)‖ := by
    have h2 := congrArg norm (show Complex.Gamma ((x : ℂ) - m) *
        ((-1 : ℂ) ^ m * Polynomial.eval (1 - (x : ℂ)) (ascPochhammer ℂ m)) =
        Complex.Gamma (x : ℂ) by rw [← hrat, mul_div_cancel₀ _ hGm])
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h2
    exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr hpe_ne) h2
  have hlb : (1 / 2 : ℝ) ^ m * (m.factorial : ℝ) ≤
      ‖Polynomial.eval (1 - (x : ℂ)) (ascPochhammer ℂ m)‖ := by
    rw [heval m, norm_prod, ← prod_range_add_one_eq_fact m]
    have hpow_prod : (1 / 2 : ℝ) ^ m = ∏ _k ∈ Finset.range m, (1 / 2 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [hGeq]
  calc ‖Complex.Gamma (x : ℂ)‖ / ‖Polynomial.eval (1 - (x : ℂ)) (ascPochhammer ℂ m)‖
    _ ≤ ‖Complex.Gamma (x : ℂ)‖ / ((1 / 2 : ℝ) ^ m * (m.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hlb
    _ = ‖Complex.Gamma (x : ℂ)‖ * 2 ^ m / (m.factorial : ℝ) := by
        rw [one_div, inv_pow, div_eq_mul_inv, mul_inv, inv_inv, ← div_eq_mul_inv]; ring

private lemma norm_gamma_inv_pair_add_le (u : ℂ) (k : ℤ) :
    ‖(Complex.Gamma (u + k))⁻¹ * (Complex.Gamma (-(u + k)))⁻¹‖ ≤
      ((‖u‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * u)‖ / Real.pi + 1)) * (‖(k : ℂ)‖ + 1) := by
  have h0 : ‖(Complex.Gamma (u + k))⁻¹ * (Complex.Gamma (-(u + k)))⁻¹‖ ≤
      (‖u‖ + ‖(k : ℂ)‖) * (‖Complex.sin ((Real.pi : ℂ) * u)‖ / Real.pi) := by
    rw [gamma_inv_mul_gamma_neg_inv (u + k),
      show (Real.pi : ℂ) * (u + k) = (Real.pi : ℂ) * u + k * (Real.pi : ℂ) by ring, sin_pi_add_int]
    simp only [norm_mul, norm_div, norm_neg, norm_zpow, norm_one, _root_.one_zpow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (div_nonneg (norm_nonneg _) Real.pi_pos.le)
  calc _ ≤ (‖u‖ + ‖(k : ℂ)‖) * (‖Complex.sin ((Real.pi : ℂ) * u)‖ / Real.pi) := h0
    _ ≤ ((‖u‖ + 1) * (‖(k : ℂ)‖ + 1)) * (‖Complex.sin ((Real.pi : ℂ) * u)‖ / Real.pi + 1) :=
        mul_le_mul (by nlinarith [norm_nonneg u, norm_nonneg (k : ℂ)]) (by linarith)
          (div_nonneg (norm_nonneg _) Real.pi_pos.le) (by positivity)
    _ = _ := by ring

private lemma prod_erase_pair {n : ℕ} (f : Fin n → Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (f i j * f j i) := by
  have hsplit : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_Iio, Finset.mem_Ioi] at h1 h2; exact lt_asymm h1 h2
  simp_rw [hsplit, fun i ↦ Finset.prod_union (hdisj i), Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨i, j⟩ hp ↦ by simpa using hp)
      (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
      (fun ⟨i, j⟩ hq ↦ ⟨⟨j, i⟩, by simpa using hq, rfl⟩) fun _ _ ↦ rfl
  rw [hswap, mul_comm]

private lemma mellinBarnesSWA_small_ne_zero {n : ℕ} (a_re : Fin n → ℝ)
    (ha_le : ∀ i j : Fin n, i ≠ j → a_re i - a_re j ≤ 1 / 2)
    (ha_int : ∀ i j : Fin n, i ≠ j → ∀ k : ℤ, a_re i - a_re j ≠ k) :
    ∃ z : ℂ, z.im < 0 ∧ ‖z‖ < 1 ∧
      mellinBarnesSWA (fun i ↦ (a_re i : ℂ)) Fin.elim0 (Function.Embedding.refl (Fin n)) z ≠ 0 := by
  let a : Fin n → ℂ := fun i ↦ (a_re i : ℂ)
  let b : Fin 0 → ℂ := Fin.elim0
  let I : Fin n ↪ Fin n := Function.Embedding.refl (Fin n)
  have ha : ∀ (i β : Fin n), β ≠ I i → ∀ k : ℤ, a (I i) - a β ≠ k := fun i β hβ k heq ↦
    ha_int i β hβ.symm k (Complex.ofReal_injective (by simpa [a, I] using heq))
  let c : (Fin n → ℕ) → ℂ := fun m ↦
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        (Complex.Gamma (a (I i) - (m i : ℂ) - (a (I j) - (m j : ℂ))))⁻¹) *
      ∏ i : Fin n, ((-1 : ℂ) ^ m i / (m i).factorial) *
        ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (a (I i) - a β - (m i : ℂ))) /
          ∏ β : Fin 0, Complex.Gamma (a (I i) - b β - (m i : ℂ)))
  have hc0 : c 0 ≠ 0 := by
    dsimp only [c, I]; simp only [Pi.zero_apply, Nat.cast_zero, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Finset.univ_eq_empty, Finset.prod_empty,
      Function.Embedding.refl_apply]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ inv_ne_zero ?_)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun β hβ ↦ ?_) <;>
      rw [← Complex.ofReal_sub]
    · exact gamma_ne_zero_of_not_nonpos_int fun k ↦ by
        simpa using ha_int i j (Finset.ne_of_mem_erase hj).symm (-(k : ℤ))
    · exact gamma_ne_zero_of_not_nonpos_int fun k ↦ by
        simpa using ha_int i β (Finset.ne_of_mem_erase hβ).symm (-(k : ℤ))
  let R : ℝ := (2 ^ (n + 1) : ℝ)⁻¹
  have hR : 0 < R := by positivity
  have hR1 : R < 1 := by
    dsimp [R]; rw [inv_lt_one_iff₀]; right; exact_mod_cast Nat.one_lt_two_pow (by omega)
  let M : ℝ := (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((‖a i - a j‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a i - a j))‖ / Real.pi + 1))) *
    (∏ i : Fin n, ∏ β ∈ Finset.univ.erase i, (‖Complex.Gamma (a i - a β)‖ + 1))
  have hbd : ∀ m : Fin n → ℕ, ‖c m‖ * R ^ (∑ i : Fin n, m i) ≤
      M * ∏ i : Fin n, (((m i : ℝ) + 1) ^ (2 * n) * (1 / 2 : ℝ) ^ m i) := fun m ↦ by
    have hpair :
        ‖∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            (Complex.Gamma (a (I i) - (m i : ℂ) - (a (I j) - (m j : ℂ))))⁻¹‖ ≤
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ((‖a i - a j‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a i - a j))‖ / Real.pi + 1))) *
            ∏ i : Fin n, ((m i : ℝ) + 1) ^ (2 * n) := by
      rw [prod_erase_pair, norm_prod]; simp_rw [norm_prod]
      have hsub : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
          ‖(Complex.Gamma (a (I i) - (m i : ℂ) - (a (I j) - (m j : ℂ))))⁻¹ *
              (Complex.Gamma (a (I j) - (m j : ℂ) - (a (I i) - (m i : ℂ))))⁻¹‖ ≤
            ((‖a i - a j‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a i - a j))‖ / Real.pi + 1)) *
              (((m i : ℝ) + 1) * ((m j : ℝ) + 1)) := fun i j _ ↦ by
        rw [show a (I j) - (m j : ℂ) - (a (I i) - (m i : ℂ)) =
            -(a (I i) - (m i : ℂ) - (a (I j) - (m j : ℂ))) by ring,
          show a (I i) - (m i : ℂ) - (a (I j) - (m j : ℂ)) =
            (a i - a j) + (((m j : ℤ) - (m i : ℤ) : ℤ) : ℂ) by
              simp only [I, Function.Embedding.refl_apply]; push_cast; ring]
        refine (norm_gamma_inv_pair_add_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Complex.norm_intCast]; push_cast
        have h1 : |(m j : ℝ) - (m i : ℝ)| ≤ (m j : ℝ) + (m i : ℝ) :=
          (abs_sub (m j : ℝ) (m i : ℝ)).trans (by
            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])
        nlinarith [(Nat.cast_nonneg (m i) : (0 : ℝ) ≤ m i), (Nat.cast_nonneg (m j) : (0 : ℝ) ≤ m j)]
      calc ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ‖(Complex.Gamma (a (I i) - (m i : ℂ) - (a (I j) - (m j : ℂ))))⁻¹ *
              (Complex.Gamma (a (I j) - (m j : ℂ) - (a (I i) - (m i : ℂ))))⁻¹‖
        _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (((‖a i - a j‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a i - a j))‖ / Real.pi + 1)) *
                (((m i : ℝ) + 1) * ((m j : ℝ) + 1))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (hsub i)
        _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                ((‖a i - a j‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a i - a j))‖ / Real.pi + 1))) *
              (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((m i : ℝ) + 1) * ((m j : ℝ) + 1))) := by
            simp_rw [← Finset.prod_mul_distrib]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle_univ : ∀ i : Fin n,
                (∏ j ∈ Finset.Ioi i, (((m i : ℝ) + 1) * ((m j : ℝ) + 1))) ≤
                  ∏ j : Fin n, (((m i : ℝ) + 1) * ((m j : ℝ) + 1)) := fun i ↦ by
              rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.Ioi i))]
              refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity) ?_
              have h1_le : ∀ s : Finset (Fin n),
                  (∀ j ∈ s, (1 : ℝ) ≤ ((m i : ℝ) + 1) * ((m j : ℝ) + 1)) →
                  1 ≤ ∏ j ∈ s, (((m i : ℝ) + 1) * ((m j : ℝ) + 1)) := fun s hs ↦ by
                classical
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha]
                  exact one_le_mul_of_one_le_of_one_le
                    (hs a (Finset.mem_insert_self a s))
                    (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
              refine h1_le _ fun j _ ↦ ?_
              have hi1 : (1 : ℝ) ≤ (m i : ℝ) + 1 := by
                linarith [(Nat.cast_nonneg (m i) : (0 : ℝ) ≤ m i)]
              have hj1 : (1 : ℝ) ≤ (m j : ℝ) + 1 := by
                linarith [(Nat.cast_nonneg (m j) : (0 : ℝ) ≤ m j)]
              nlinarith
            refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
              hle_univ i).trans_eq ?_
            simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hpp : ∀ k : ℕ, (∏ j : Fin n, ((m j : ℝ) + 1)) ^ k =
                ∏ j : Fin n, ((m j : ℝ) + 1) ^ k := fun k ↦ by
              induction k with
              | zero => simp
              | succ k ih => simp [pow_succ, ih, Finset.prod_mul_distrib]
            rw [hpp n, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, two_mul]
    have hnum :
        ‖∏ i : Fin n, ((-1 : ℂ) ^ m i / (m i).factorial) *
            ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (a (I i) - a β - (m i : ℂ))) /
              ∏ β : Fin 0, Complex.Gamma (a (I i) - b β - (m i : ℂ)))‖ ≤
          (∏ i : Fin n, ∏ β ∈ Finset.univ.erase i, (‖Complex.Gamma (a i - a β)‖ + 1)) *
            ∏ i : Fin n, (2 ^ n : ℝ) ^ m i := by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, div_one, norm_prod, norm_mul, norm_div,
        norm_pow, norm_neg, norm_one, one_pow, one_div, Complex.norm_natCast, I,
        Function.Embedding.refl_apply]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
      have hf1 : ((m i).factorial : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (m i))
      have hprod : (∏ β ∈ Finset.univ.erase i, ‖Complex.Gamma (a i - a β - (m i : ℂ))‖) ≤
          (∏ β ∈ Finset.univ.erase i, (‖Complex.Gamma (a i - a β)‖ + 1)) * (2 ^ n : ℝ) ^ m i := by
        have hprod1 : (∏ β ∈ Finset.univ.erase i, ‖Complex.Gamma (a i - a β - (m i : ℂ))‖) ≤
            ∏ β ∈ Finset.univ.erase i, ((‖Complex.Gamma (a i - a β)‖ + 1) * (2 : ℝ) ^ m i) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun β hβ ↦ ?_
          have hne : i ≠ β := (Finset.ne_of_mem_erase hβ).symm
          have hg := norm_gamma_sub_nat_le (ha_le i β hne)
            (fun k ↦ by simpa using ha_int i β hne (-(k : ℤ)))
            (fun k h0 ↦ ha_int i β hne ((k : ℤ) + 1) (by push_cast; linarith)) (m i)
          rw [Complex.ofReal_sub] at hg
          refine hg.trans ?_; rw [div_eq_mul_inv]
          calc ‖Complex.Gamma (a i - a β)‖ * 2 ^ m i * ((m i).factorial : ℝ)⁻¹
            _ ≤ ‖Complex.Gamma (a i - a β)‖ * 2 ^ m i * 1 :=
                mul_le_mul_of_nonneg_left hf1 (by positivity)
            _ ≤ (‖Complex.Gamma (a i - a β)‖ + 1) * 2 ^ m i := by rw [mul_one]; gcongr; linarith
        refine hprod1.trans ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← pow_mul, pow_mul']
        exact pow_le_pow_left₀ (by positivity)
          (mod_cast Nat.pow_le_pow_right (by norm_num) (Finset.card_erase_le.trans (by simp))) _
      exact (mul_le_mul hf1 hprod (by positivity) zero_le_one).trans_eq (one_mul _)
    calc ‖c m‖ * R ^ (∑ i : Fin n, m i)
      _ = ‖∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
              (Complex.Gamma (a (I i) - (m i : ℂ) - (a (I j) - (m j : ℂ))))⁻¹‖ *
            ‖∏ i : Fin n, ((-1 : ℂ) ^ m i / (m i).factorial) *
              ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (a (I i) - a β - (m i : ℂ))) /
                ∏ β : Fin 0, Complex.Gamma (a (I i) - b β - (m i : ℂ)))‖ *
            R ^ (∑ i : Fin n, m i) := by dsimp only [c]; rw [norm_mul]
      _ ≤ ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ((‖a i - a j‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a i - a j))‖ / Real.pi + 1))) *
              ∏ i : Fin n, ((m i : ℝ) + 1) ^ (2 * n)) *
            ((∏ i : Fin n, ∏ β ∈ Finset.univ.erase i, (‖Complex.Gamma (a i - a β)‖ + 1)) *
              ∏ i : Fin n, (2 ^ n : ℝ) ^ m i) *
            ∏ i : Fin n, R ^ m i := by
          rw [← Finset.prod_pow_eq_pow_sum (s := Finset.univ) (f := m) (a := R)]
          exact mul_le_mul (mul_le_mul hpair hnum
            (norm_nonneg _) (by positivity)) le_rfl (by positivity) (by positivity)
      _ = M * ((∏ i : Fin n, ((m i : ℝ) + 1) ^ (2 * n)) *
            (∏ i : Fin n, (2 ^ n : ℝ) ^ m i) * ∏ i : Fin n, R ^ m i) := by
          dsimp only [M]; ring
      _ = M * ∏ i : Fin n, (((m i : ℝ) + 1) ^ (2 * n) * ((2 ^ n : ℝ) * R) ^ m i) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]; ring
      _ = M * ∏ i : Fin n, (((m i : ℝ) + 1) ^ (2 * n) * (1 / 2 : ℝ) ^ m i) := by
          congr 2; ext i; congr 2; dsimp [R]; rw [pow_succ]; field_simp
  have hsum : Summable fun m : Fin n → ℕ ↦ ‖c m‖ * R ^ (∑ i : Fin n, m i) :=
    ((summable_pi_prod_of_nonneg _ (fun _ _ ↦ by positivity)
      fun _ ↦ summable_poly_mul_half_pow (2 * n)).mul_left M).of_nonneg_of_le
      (fun _ ↦ by positivity) hbd
  obtain ⟨δ, hδ0, hδR, hne⟩ := exists_delta_tsum_ne_zero (fun i ↦ -a (I i)) c hR hc0 hsum
  have hnorm : ‖-(δ : ℂ) * Complex.I‖ = δ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le, Complex.norm_I, mul_one]
  refine ⟨-(δ : ℂ) * Complex.I, by simp [hδ0], by rw [hnorm]; exact hδR.trans hR1, ?_⟩
  rw [mellinBarnesSWA_eq_tsum a b I
    (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hδ0.ne')) Complex.I_ne_zero) ha]
  have heq : (∑' m : Fin n → ℕ, (∏ i, ∏ j ∈ Finset.univ.erase i,
        (Complex.Gamma (a (I i) - (m i : ℂ) - (a (I j) - (m j : ℂ))))⁻¹) *
        ∏ i, (-(δ : ℂ) * Complex.I) ^ (-a (I i) + (m i : ℂ)) *
          ((-1 : ℂ) ^ m i / (m i).factorial) *
          ((∏ β ∈ Finset.univ.erase (I i), Complex.Gamma (a (I i) - a β - (m i : ℂ))) /
            ∏ β : Fin 0, Complex.Gamma (a (I i) - b β - (m i : ℂ)))) =
      ∑' m : Fin n → ℕ, c m * ∏ i : Fin n, (-(δ : ℂ) * Complex.I) ^ (-a (I i) + (m i : ℂ)) :=
    tsum_congr fun m ↦ by dsimp only [c]; simp_rw [mul_assoc, Finset.prod_mul_distrib]; ring
  rw [heq]; exact hne (-(δ : ℂ) * Complex.I) hnorm

/-- **Counterexample to Theorem 3.2 (Eq. 3.12)**: for $n = 2$, $r = 2$, $s = 0$, and
$a = (1/4, 3/4)$ (satisfying all standing non-integrality hypotheses of Theorem 3.2), the printed
prefactor $\prod_{1 \le i < j \le 2} \frac{\sin\pi(a_i - a_j)}{\pi} = -\frac{1}{\pi}$ has the
opposite sign from the true prefactor $\frac{\sin\pi(a_2 - a_1)}{\pi} = +\frac{1}{\pi}$,
refuting the printed Eq. (3.12) directly against `mellinBarnesSWA` at a point $z$ with
$\mathrm{Im}(z) < 0$ and $\lVert z \rVert < 1$. -/
theorem erratum_thm3_2_sign_and_monodromy :
    let a : Fin 2 → ℂ := ![(1 / 4 : ℂ), (3 / 4 : ℂ)]
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    (0 ≤ 2 ∧
      (∀ (i : Fin 2) (β : Fin 2), β ≠ I i → ∀ k : ℤ, a (I i) - a β ≠ k) ∧
      (∀ (i : Fin 2) (β : Fin 0) (k : ℕ), a (I i) - b β ≠ k)) ∧
    (Complex.sin ((Real.pi : ℂ) * (a 0 - a 1)) / (Real.pi : ℂ)) ≠
      (Complex.sin ((Real.pi : ℂ) * (a 1 - a 0)) / (Real.pi : ℂ)) ∧
    (∃ z : ℂ, z.im < 0 ∧ ‖z‖ < 1 ∧
      mellinBarnesSWA a b I z ≠
        (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i,
          Complex.sin ((Real.pi : ℂ) * (a (I i) - a (I j))) / (Real.pi : ℂ)) *
          (Matrix.of fun i j : Fin 2 ↦
            (Hypergeometric.eulerThetaOp^[i.1]) (psiTypeA 2 a b (I j)) z).det) := by
  intro a b I
  let a_re : Fin 2 → ℝ := ![(1 / 4 : ℝ), (3 / 4 : ℝ)]
  have ha_le : ∀ i j : Fin 2, i ≠ j → a_re i - a_re j ≤ 1 / 2 := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a_re] <;> norm_num
  have ha_int : ∀ i j : Fin 2, i ≠ j → ∀ k : ℤ, a_re i - a_re j ≠ k := fun i j h k heq ↦ by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact h rfl
    · dsimp only [a_re] at heq; norm_num at heq
      have : (2 * k : ℤ) = -1 := by
        exact_mod_cast (by push_cast; linarith : ((2 * k : ℤ) : ℝ) = -1)
      omega
    · dsimp only [a_re] at heq; norm_num at heq
      have : (2 * k : ℤ) = 1 := by
        exact_mod_cast (by push_cast; linarith : ((2 * k : ℤ) : ℝ) = 1)
      omega
    · exact h rfl
  have ha : ∀ (i β : Fin 2), β ≠ I i → ∀ k : ℤ, a (I i) - a β ≠ k := fun i β hβ k heq ↦
    ha_int i β hβ.symm k (Complex.ofReal_injective (by
      fin_cases i <;> fin_cases β <;> simp_all [a, a_re, I]))
  have hb : ∀ (i : Fin 2) (β : Fin 0) (k : ℕ), a (I i) - b β ≠ k := fun _ β _ ↦ Fin.elim0 β
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_print : Complex.sin ((Real.pi : ℂ) * (a 0 - a 1)) / (Real.pi : ℂ) =
      -(1 / (Real.pi : ℂ)) := by
    rw [show (Real.pi : ℂ) * (a 0 - a 1) = -((Real.pi : ℂ) / 2) by simp [a]; ring,
      Complex.sin_neg, Complex.sin_pi_div_two]; ring
  have hsin_true : Complex.sin ((Real.pi : ℂ) * (a 1 - a 0)) / (Real.pi : ℂ) =
      1 / (Real.pi : ℂ) := by
    rw [show (Real.pi : ℂ) * (a 1 - a 0) = (Real.pi : ℂ) / 2 by simp [a]; ring,
      Complex.sin_pi_div_two]
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * (a 0 - a 1)) / (Real.pi : ℂ) ≠
      Complex.sin ((Real.pi : ℂ) * (a 1 - a 0)) / (Real.pi : ℂ) := by
    rw [hsin_print, hsin_true]; intro heq
    exact div_ne_zero (by norm_num) hpi
      (by linear_combination sub_eq_zero.mpr heq : (-2 : ℂ) / Real.pi = 0)
  refine ⟨⟨by omega, ha, hb⟩, hsin_ne, ?_⟩
  obtain ⟨z, hzim, hznorm, hz_ne⟩ := mellinBarnesSWA_small_ne_zero a_re ha_le ha_int
  rw [show (fun i : Fin 2 ↦ (a_re i : ℂ)) = a from by
    ext i; fin_cases i <;> simp [a, a_re]] at hz_ne
  refine ⟨z, hzim, hznorm, fun heq ↦ ?_⟩
  have hwr := mellinBarnesSWA_eq_wronskian_of_any_rank (by omega : 0 ≤ 2) a b I hzim hznorm ha hb
  simp only [show (2 - 1) / 2 * 2 = 0 by decide, Nat.cast_zero, zero_mul, Complex.exp_zero,
    Finset.prod_const_one, one_mul, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide, Finset.prod_empty, mul_one, Finset.prod_singleton,
    I, Function.Embedding.refl_apply, hsin_true, hsin_print] at hwr heq
  have hdet0 : (Matrix.of fun i j : Fin 2 ↦
      (Hypergeometric.eulerThetaOp^[i.1]) (psiTypeA 2 a b j) z).det = 0 :=
    (mul_eq_zero.mp (by linear_combination heq - hwr :
      (2 / (Real.pi : ℂ)) * _ = 0)).resolve_left (div_ne_zero (by norm_num) hpi)
  rw [hdet0, mul_zero] at hwr; exact hz_ne hwr

private lemma exp_two_pi_mul_I_mul_ne_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) ≠ 1 := by
  rw [ne_eq, Complex.exp_eq_one_iff]; rintro ⟨k, hk⟩
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hk
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, mul_one] at him
  have hk_eq : (k : ℝ) = r := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : ((k : ℝ) - r) * (2 * Real.pi) = 0)).resolve_right
      (by positivity))
  have : (0 : ℤ) < k := by exact_mod_cast (hk_eq.symm ▸ h0)
  have : k < (1 : ℤ) := by exact_mod_cast (hk_eq.symm ▸ h1)
  omega

/-- **Monodromy comparison for Theorem 3.2 (Eqs. 3.11–3.12) at $n = 3$**: for
$a = (1/3, 1/6, 1/2)$, the product monodromy $\prod_{j=0}^2 \exp(2\pi\mathrm{i} a_j) = 1$ holds
even though $\exp(2\pi\mathrm{i} a_0) \neq 1$, and `mellinBarnesSWA a Fin.elim0 refl (-I/2)`
agrees with the unphased Wronskian RHS; whereas for $a' = (1/4, 1/6, 1/2)$ (satisfying all
standing non-integrality hypotheses of Theorem 3.2), $\prod_{j=0}^2 \exp(2\pi\mathrm{i} a'_j) \neq
1$ and `mellinBarnesSWA a' Fin.elim0 refl z` differs from the unphased Wronskian RHS at a point $z$
with $\mathrm{Im}(z) < 0$ and $\lVert z \rVert < 1$. -/
theorem erratum_thm3_2_monodromy_n3 :
    let a : Fin 3 → ℂ := ![(1 / 3 : ℂ), (1 / 6 : ℂ), (1 / 2 : ℂ)]
    let a' : Fin 3 → ℂ := ![(1 / 4 : ℂ), (1 / 6 : ℂ), (1 / 2 : ℂ)]
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 3 ↪ Fin 3 := Function.Embedding.refl (Fin 3)
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a 0) ≠ 1 ∧
      mellinBarnesSWA a b I (-Complex.I / 2) =
        (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
          Complex.sin ((Real.pi : ℂ) * (a (I j) - a (I i))) / (Real.pi : ℂ)) *
          (Matrix.of fun i j : Fin 3 ↦
            (Hypergeometric.eulerThetaOp^[i.1]) (psiTypeA 3 a b (I j)) (-Complex.I / 2)).det) ∧
    ((∀ (i β : Fin 3), β ≠ I i → ∀ k : ℤ, a' (I i) - a' β ≠ k) ∧
      (∀ (i : Fin 3) (β : Fin 0) (k : ℕ), a' (I i) - b β ≠ k) ∧
      (∏ j : Fin 3, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a' j)) ≠ 1 ∧
      ∃ z : ℂ, z.im < 0 ∧ ‖z‖ < 1 ∧
        mellinBarnesSWA a' b I z ≠
          (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
            Complex.sin ((Real.pi : ℂ) * (a' (I j) - a' (I i))) / (Real.pi : ℂ)) *
            (Matrix.of fun i j : Fin 3 ↦
              (Hypergeometric.eulerThetaOp^[i.1]) (psiTypeA 3 a' b (I j)) z).det) := by
  intro a a' b I
  have ha_pt : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a 0) ≠ 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * a 0 =
        2 * (Real.pi : ℂ) * Complex.I * ((1 / 3 : ℝ) : ℂ) by dsimp [a]; push_cast; ring]
    exact exp_two_pi_mul_I_mul_ne_one (by norm_num) (by norm_num)
  let a'_re : Fin 3 → ℝ := ![(1 / 4 : ℝ), (1 / 6 : ℝ), (1 / 2 : ℝ)]
  have ha'_le : ∀ i j : Fin 3, i ≠ j → a'_re i - a'_re j ≤ 1 / 2 := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a'_re] <;> norm_num
  have ha'_int : ∀ i j : Fin 3, i ≠ j → ∀ k : ℤ, a'_re i - a'_re j ≠ k := fun i j h k heq ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact h rfl
    · dsimp only [a'_re] at heq; norm_num at heq
      have : (12 * k : ℤ) = 1 := by
        exact_mod_cast (by push_cast; linarith : ((12 * k : ℤ) : ℝ) = 1)
      omega
    · dsimp only [a'_re] at heq; norm_num at heq
      have : (4 * k : ℤ) = -1 := by
        exact_mod_cast (by push_cast; linarith : ((4 * k : ℤ) : ℝ) = -1)
      omega
    · dsimp only [a'_re] at heq; norm_num at heq
      have : (12 * k : ℤ) = -1 := by
        exact_mod_cast (by push_cast; linarith : ((12 * k : ℤ) : ℝ) = -1)
      omega
    · exact h rfl
    · dsimp only [a'_re] at heq; norm_num at heq
      have : (3 * k : ℤ) = -1 := by
        exact_mod_cast (by push_cast; linarith : ((3 * k : ℤ) : ℝ) = -1)
      omega
    · dsimp only [a'_re] at heq; norm_num at heq
      have : (4 * k : ℤ) = 1 := by
        exact_mod_cast (by push_cast; linarith : ((4 * k : ℤ) : ℝ) = 1)
      omega
    · dsimp only [a'_re] at heq; norm_num at heq
      have : (3 * k : ℤ) = 1 := by
        exact_mod_cast (by push_cast; linarith : ((3 * k : ℤ) : ℝ) = 1)
      omega
    · exact h rfl
  have ha' : ∀ (i β : Fin 3), β ≠ I i → ∀ k : ℤ, a' (I i) - a' β ≠ k := fun i β hβ k heq ↦
    ha'_int i β hβ.symm k (Complex.ofReal_injective (by
      fin_cases i <;> fin_cases β <;> simp_all [a', a'_re, I]))
  have hb' : ∀ (i : Fin 3) (β : Fin 0) (k : ℕ), a' (I i) - b β ≠ k := fun _ β _ ↦ Fin.elim0 β
  have ha'_prod : (∏ j : Fin 3, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a' j)) ≠ 1 := by
    rw [← Complex.exp_sum, show (∑ j : Fin 3, 2 * (Real.pi : ℂ) * Complex.I * a' j) =
        2 * (Real.pi : ℂ) * Complex.I * ((11 / 12 : ℝ) : ℂ) by
      simp [Fin.sum_univ_three, a']; ring]
    exact exp_two_pi_mul_I_mul_ne_one (by norm_num) (by norm_num)
  refine ⟨⟨ha_pt, mellinBarnesSWA_eq_wronskian_nonvacuity_n3.2⟩, ha', hb', ha'_prod, ?_⟩
  obtain ⟨z, hzim, hznorm, hz_ne⟩ := mellinBarnesSWA_small_ne_zero a'_re ha'_le ha'_int
  rw [show (fun i : Fin 3 ↦ (a'_re i : ℂ)) = a' from by
    ext i; fin_cases i <;> simp [a', a'_re]] at hz_ne
  refine ⟨z, hzim, hznorm, fun heq ↦ ?_⟩
  have hwr := mellinBarnesSWA_eq_wronskian_of_any_rank (by omega : 0 ≤ 3) a' b I hzim hznorm ha' hb'
  simp only [show (3 - 1) / 2 * 2 = 2 by decide, Nat.cast_ofNat, I,
    Function.Embedding.refl_apply] at hwr heq
  rw [← heq] at hwr
  rcases mul_eq_zero.mp (by linear_combination hwr :
      ((∏ j : Fin 3, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a' j)) - 1) *
        mellinBarnesSWA a' b I z = 0) with h0 | h0
  · exact ha'_prod (sub_eq_zero.mp h0)
  · exact hz_ne h0

private lemma real_gamma_gt_third_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 / 3 < Real.Gamma x := by
  rw [Real.Gamma_eq_integral hx0]
  have hconv := Real.GammaIntegral_convergent hx0
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.exp (-t) * t ^ (x - 1) :=
    (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  have hm1 : (∫ t : ℝ in Set.Ioc 0 1, Real.exp (-t) * t ^ (x - 1)) ≤
      ∫ t : ℝ in Set.Ioi 0, Real.exp (-t) * t ^ (x - 1) :=
    MeasureTheory.setIntegral_mono_set hconv hnn
      (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
  have hm2 : (∫ _ : ℝ in Set.Ioc 0 1, Real.exp (-1)) ≤
      ∫ t : ℝ in Set.Ioc 0 1, Real.exp (-t) * t ^ (x - 1) :=
    MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (hs := by simp))
      (hconv.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ by
      have hle : t ^ (1 - x) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
      have hle' : 1 ≤ t ^ (x - 1) := by
        rw [show x - 1 = -(1 - x) by ring, Real.rpow_neg ht.1.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ht.1 _)).mpr hle
      nlinarith [Real.exp_le_exp.mpr (by linarith [ht.2] : -1 ≤ -t), Real.exp_pos (-1)]
  have hc_val : (∫ _ : ℝ in Set.Ioc 0 1, Real.exp (-1)) = Real.exp (-1) := by simp
  have hexp_gt : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  linarith

private lemma b2_coeff_zero_ne_zero :
    let a : Fin 2 → ℂ := ![(1 / 4 : ℂ), (3 / 8 : ℂ)]
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    rootGammaInvBCD .B (fun i ↦ a (I i) - (0 : ℂ)) *
      ∏ i : Fin 2, psiSingleBCDCoeff a b (I i) 0 ≠ 0 := by
  intro a b I
  have hgn : ∀ x : ℝ, ((-1 < x ∧ x < 0) ∨ 0 < x) → Complex.Gamma (x : ℂ) ≠ 0 := by
    intro x hx
    refine gamma_ne_zero_of_not_nonpos_int fun k h0 ↦ ?_
    rcases k with _ | k
    · simp at h0; rcases hx with ⟨_, hlt⟩ | hgt <;> linarith
    · simp at h0
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rcases hx with ⟨hlt, _⟩ | hgt <;> linarith
  dsimp only [I]
  rw [rootGammaInvBCD_def]
  simp only [sub_zero, Fin.prod_univ_two, Function.Embedding.refl_apply,
    psiSingleBCDCoeff_def, Finset.univ_eq_empty, Finset.prod_empty, div_one, pow_zero,
    Nat.factorial_zero, Nat.cast_one, one_mul, add_zero, Nat.cast_zero,
    show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide,
    show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide,
    Finset.prod_singleton, mul_one]
  rw [show a 0 = ((1 / 4 : ℝ) : ℂ) from by simp [a],
    show a 1 = ((3 / 8 : ℝ) : ℂ) from by simp [a]]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_sub, ← Complex.ofReal_add]
  repeat' first
    | refine mul_ne_zero ?_ ?_ | refine inv_ne_zero ?_ | exact hgn _ (by norm_num)

private lemma mul4_cubic_eq (A0 A1 Ad As x0 x1 : ℝ) :
    (A0 * x0) * (A1 * x1) * ((Ad * (x0 * x1)) * (As * (x0 * x1))) =
      (A0 * A1 * Ad * As) * (x0 ^ 3 * x1 ^ 3) := by
  ring

private lemma b2_term_algebra (Cr g01 g10 g00' g01' g10' g11' x0 x1 p0 p1 q0 q1 : ℝ) :
    (Cr * (x0 ^ 3 * x1 ^ 3)) *
        ((g01 * (g00' * g01') * p0) * (g10 * (g10' * g11') * p1)) * (q0 * q1) =
      (Cr * (g01 * g10 * (g00' * g01' * g10' * g11'))) *
        ((x0 ^ 3 * (p0 * q0)) * (x1 ^ 3 * (p1 * q1))) := by
  ring

private lemma b2_rootGammaInvBCD_norm_le (m : Fin 2 → ℕ) :
    let a : Fin 2 → ℂ := ![(1 / 4 : ℂ), (3 / 8 : ℂ)]
    let I : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    let C_root : ℝ :=
      ((‖a 0‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * a 0)‖ / Real.pi + 1)) *
      ((‖a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * a 1)‖ / Real.pi + 1)) *
      ((‖a 0 - a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a 0 - a 1))‖ / Real.pi + 1)) *
      ((‖a 0 + a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a 0 + a 1))‖ / Real.pi + 1))
    ‖rootGammaInvBCD .B (fun i ↦ a (I i) - (m i : ℂ))‖ ≤
      C_root * (((m 0 : ℝ) + 1) ^ 3 * ((m 1 : ℝ) + 1) ^ 3) := by
  intro a I C_root
  have hm0n : (0 : ℝ) ≤ m 0 := Nat.cast_nonneg _
  have hm1n : (0 : ℝ) ≤ m 1 := Nat.cast_nonneg _
  rw [rootGammaInvBCD_def]
  dsimp only [I, Function.Embedding.refl_apply]
  rw [Fin.prod_univ_two, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, Function.Embedding.refl_apply]
  rw [norm_mul, norm_mul]
  conv_lhs => rhs; rw [norm_mul]
  have hb0 : ‖(Complex.Gamma (a 0 - (m 0 : ℂ)))⁻¹ *
      (Complex.Gamma (-(a 0 - (m 0 : ℂ))))⁻¹‖ ≤
      ((‖a 0‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * a 0)‖ / Real.pi + 1)) *
        ((m 0 : ℝ) + 1) := by
    simpa [sub_eq_add_neg, Complex.norm_intCast] using
      norm_gamma_inv_pair_add_le (a 0) (-(m 0 : ℤ))
  have hb1 : ‖(Complex.Gamma (a 1 - (m 1 : ℂ)))⁻¹ *
      (Complex.Gamma (-(a 1 - (m 1 : ℂ))))⁻¹‖ ≤
      ((‖a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * a 1)‖ / Real.pi + 1)) *
        ((m 1 : ℝ) + 1) := by
    simpa [sub_eq_add_neg, Complex.norm_intCast] using
      norm_gamma_inv_pair_add_le (a 1) (-(m 1 : ℤ))
  have hbd_d : ‖(Complex.Gamma (a 0 - (m 0 : ℂ) - (a 1 - (m 1 : ℂ))))⁻¹ *
      (Complex.Gamma (a 1 - (m 1 : ℂ) - (a 0 - (m 0 : ℂ))))⁻¹‖ ≤
      ((‖a 0 - a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a 0 - a 1))‖ / Real.pi + 1)) *
        (((m 0 : ℝ) + 1) * ((m 1 : ℝ) + 1)) := by
    rw [show a 0 - (m 0 : ℂ) - (a 1 - (m 1 : ℂ)) =
        (a 0 - a 1) + (((m 1 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) by push_cast; ring,
      show a 1 - (m 1 : ℂ) - (a 0 - (m 0 : ℂ)) =
        -((a 0 - a 1) + (((m 1 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ)) by push_cast; ring]
    refine (norm_gamma_inv_pair_add_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Complex.norm_intCast]; push_cast
    have := (abs_sub (m 1 : ℝ) (m 0 : ℝ)).trans (by
      rw [abs_of_nonneg hm1n, abs_of_nonneg hm0n])
    nlinarith
  have hbd_s : ‖(Complex.Gamma (a 0 - (m 0 : ℂ) + (a 1 - (m 1 : ℂ))))⁻¹ *
      (Complex.Gamma (-(a 0 - (m 0 : ℂ)) - (a 1 - (m 1 : ℂ))))⁻¹‖ ≤
      ((‖a 0 + a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a 0 + a 1))‖ / Real.pi + 1)) *
        (((m 0 : ℝ) + 1) * ((m 1 : ℝ) + 1)) := by
    rw [show a 0 - (m 0 : ℂ) + (a 1 - (m 1 : ℂ)) =
        (a 0 + a 1) + (-((m 0 : ℤ) + (m 1 : ℤ)) : ℤ) by push_cast; ring,
      show -(a 0 - (m 0 : ℂ)) - (a 1 - (m 1 : ℂ)) =
        -((a 0 + a 1) + (-((m 0 : ℤ) + (m 1 : ℤ)) : ℤ)) by push_cast; ring]
    refine (norm_gamma_inv_pair_add_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Complex.norm_intCast]; push_cast
    rw [abs_neg, abs_of_nonneg (by linarith)]
    nlinarith
  exact (mul_le_mul (mul_le_mul hb0 hb1 (norm_nonneg _) (by positivity))
    (mul_le_mul hbd_d hbd_s (norm_nonneg _) (by positivity)) (by positivity)
    (by positivity)).trans_eq (mul4_cubic_eq _ _ _ _ _ _)

private lemma b2_psiSingleBCDCoeff_norm_le (m : Fin 2 → ℕ) (i : Fin 2) :
    let a : Fin 2 → ℂ := ![(1 / 4 : ℂ), (3 / 8 : ℂ)]
    let b : Fin 0 → ℂ := Fin.elim0
    ‖psiSingleBCDCoeff a b i (m i)‖ ≤
      ((∏ β ∈ Finset.univ.erase i, ‖Complex.Gamma (a i - a β)‖) *
        ∏ β : Fin 2, ‖Complex.Gamma (-a i - a β)‖) * (2 : ℝ) ^ m i := by
  intro a b
  simp only [psiSingleBCDCoeff_def, Finset.univ_eq_empty, Finset.prod_empty, norm_mul,
    norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, Complex.norm_natCast,
    Fin.prod_univ_two, mul_one, div_one]
  have hfact : (0 : ℝ) < ((m i).factorial : ℝ) := by positivity
  have hrow : ∀ {d x y : ℝ}, d ≤ 1 / 2 → (∀ k : ℕ, d ≠ -(k : ℝ)) →
      (∀ k : ℕ, d - (k + 1) ≠ 0) → -1 ≤ x → x ≤ 1 → (∀ k : ℕ, x + k ≠ 0) →
      -1 ≤ y → y ≤ 1 → (∀ k : ℕ, y + k ≠ 0) →
      ((m i).factorial : ℝ)⁻¹ * (‖Complex.Gamma ((d : ℂ) - (m i : ℂ))‖ *
        (‖Complex.Gamma ((x : ℂ) + (m i : ℂ))‖ * ‖Complex.Gamma ((y : ℂ) + (m i : ℂ))‖)) ≤
        (‖Complex.Gamma (d : ℂ)‖ *
          (‖Complex.Gamma (x : ℂ)‖ * ‖Complex.Gamma (y : ℂ)‖)) * (2 : ℝ) ^ m i :=
    fun {d x y} hd hdn hds hx0 hx1 hxn hy0 hy1 hyn ↦ by
      have h1 := norm_gamma_sub_nat_le hd hdn hds (m i)
      have h2 := norm_gamma_add_nat_le hx0 hx1 hxn (m i)
      have h3 := norm_gamma_add_nat_le hy0 hy1 hyn (m i)
      calc ((m i).factorial : ℝ)⁻¹ * (‖Complex.Gamma ((d : ℂ) - (m i : ℂ))‖ *
            (‖Complex.Gamma ((x : ℂ) + (m i : ℂ))‖ * ‖Complex.Gamma ((y : ℂ) + (m i : ℂ))‖))
        _ ≤ ((m i).factorial : ℝ)⁻¹ *
              ((‖Complex.Gamma (d : ℂ)‖ * 2 ^ m i / ((m i).factorial : ℝ)) *
              (((m i).factorial : ℝ) * ‖Complex.Gamma (x : ℂ)‖ *
                (((m i).factorial : ℝ) * ‖Complex.Gamma (y : ℂ)‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 (mul_le_mul h2 h3 (by positivity)
              (by positivity)) (by positivity) (by positivity)) (by positivity)
        _ = _ := by field_simp
  have hnat_ne : ∀ (r : ℝ), r < 0 → -1 < r → ∀ k : ℕ, r + (k : ℝ) ≠ 0 := by
    intro r hr0 hr1 k h0
    rcases k with _ | k
    · simp at h0; linarith
    · simp at h0; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide]
    simp only [Finset.prod_singleton]
    rw [show a 0 - a 1 = ((-1 / 8 : ℝ) : ℂ) by simp [a]; ring,
      show -a 0 - a 0 = ((-1 / 2 : ℝ) : ℂ) by simp [a]; ring,
      show -a 0 - a 1 = ((-5 / 8 : ℝ) : ℂ) by simp [a]; ring]
    refine hrow ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · norm_num
    · intro k h0; exact hnat_ne (-1 / 8) (by norm_num) (by norm_num) k (by linarith)
    · intro k; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · norm_num
    · norm_num
    · exact hnat_ne (-1 / 2) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
    · exact hnat_ne (-5 / 8) (by norm_num) (by norm_num)
  · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide]
    simp only [Finset.prod_singleton]
    rw [show a 1 - a 0 = ((1 / 8 : ℝ) : ℂ) by simp [a]; ring,
      show -a 1 - a 0 = ((-5 / 8 : ℝ) : ℂ) by simp [a]; ring,
      show -a 1 - a 1 = ((-3 / 4 : ℝ) : ℂ) by simp [a]; ring]
    refine hrow ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · norm_num
    · intro k; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · intro k; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · norm_num
    · norm_num
    · exact hnat_ne (-5 / 8) (by norm_num) (by norm_num)
    · norm_num
    · norm_num
    · exact hnat_ne (-3 / 4) (by norm_num) (by norm_num)

private lemma b2_small_ne_zero
    (ha_sub : ∀ (i β : Fin 2), β ≠ (Function.Embedding.refl (Fin 2)) i →
      ∀ k : ℤ, ![(1 / 4 : ℂ), (3 / 8 : ℂ)] ((Function.Embedding.refl (Fin 2)) i) -
        ![(1 / 4 : ℂ), (3 / 8 : ℂ)] β ≠ k)
    (ha_add : ∀ (i β : Fin 2) (k : ℕ),
      -![(1 / 4 : ℂ), (3 / 8 : ℂ)] ((Function.Embedding.refl (Fin 2)) i) -
        ![(1 / 4 : ℂ), (3 / 8 : ℂ)] β ≠ -(k : ℂ))
    (hG0_ne0 : ((∏ β : Fin 2, Complex.Gamma (-![(1 / 4 : ℂ), (3 / 8 : ℂ)] β)) /
      ∏ β : Fin 0, Complex.Gamma (-Fin.elim0 β)) ≠ 0) :
    let a : Fin 2 → ℂ := ![(1 / 4 : ℂ), (3 / 8 : ℂ)]
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    ∃ z : ℂ, z.im < 0 ∧ ‖z‖ < 1 ∧ mellinBarnesSWBCD .B a b I z ≠ 0 := by
  intro a b I
  let c : (Fin 2 → ℕ) → ℂ := fun m ↦
    rootGammaInvBCD .B (fun i ↦ a (I i) - (m i : ℂ)) *
      ∏ i : Fin 2, psiSingleBCDCoeff a b (I i) (m i)
  have hc0 : c 0 ≠ 0 := by
    simpa [c, a, b, I] using b2_coeff_zero_ne_zero
  let C_root : ℝ :=
    ((‖a 0‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * a 0)‖ / Real.pi + 1)) *
    ((‖a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * a 1)‖ / Real.pi + 1)) *
    ((‖a 0 - a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a 0 - a 1))‖ / Real.pi + 1)) *
    ((‖a 0 + a 1‖ + 1) * (‖Complex.sin ((Real.pi : ℂ) * (a 0 + a 1))‖ / Real.pi + 1))
  let C_num : ℝ :=
    (‖Complex.Gamma (a 0 - a 1)‖ * ‖Complex.Gamma (a 1 - a 0)‖) *
    (‖Complex.Gamma (-a 0 - a 0)‖ * ‖Complex.Gamma (-a 0 - a 1)‖ *
     ‖Complex.Gamma (-a 1 - a 0)‖ * ‖Complex.Gamma (-a 1 - a 1)‖)
  have hsum : Summable fun m : Fin 2 → ℕ ↦ ‖c m‖ * (1 / 4 : ℝ) ^ (∑ i : Fin 2, m i) := by
    have hbd : ∀ m : Fin 2 → ℕ, ‖c m‖ * (1 / 4 : ℝ) ^ (∑ i : Fin 2, m i) ≤
        (C_root * C_num) * ∏ i : Fin 2, (((m i : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ m i) := fun m ↦ by
      have hroot := b2_rootGammaInvBCD_norm_le m
      dsimp only at hroot
      have hpsi0 := b2_psiSingleBCDCoeff_norm_le m 0
      have hpsi1 := b2_psiSingleBCDCoeff_norm_le m 1
      dsimp only at hpsi0 hpsi1
      rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.prod_singleton,
        Fin.prod_univ_two] at hpsi0
      rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton,
        Fin.prod_univ_two] at hpsi1
      have hcm : ‖c m‖ * (1 / 4 : ℝ) ^ (∑ i : Fin 2, m i) =
          ‖rootGammaInvBCD .B (fun i ↦ a (I i) - (m i : ℂ))‖ *
            (‖psiSingleBCDCoeff a b 0 (m 0)‖ * ‖psiSingleBCDCoeff a b 1 (m 1)‖) *
            ((1 / 4 : ℝ) ^ m 0 * (1 / 4 : ℝ) ^ m 1) := by
        dsimp only [c]
        rw [norm_mul, Fin.prod_univ_two, norm_mul, Fin.sum_univ_two, pow_add,
          show I 0 = 0 from rfl, show I 1 = 1 from rfl]
      have h12 : ‖rootGammaInvBCD .B (fun i ↦ a (I i) - (m i : ℂ))‖ *
            (‖psiSingleBCDCoeff a b 0 (m 0)‖ * ‖psiSingleBCDCoeff a b 1 (m 1)‖) *
            ((1 / 4 : ℝ) ^ m 0 * (1 / 4 : ℝ) ^ m 1) ≤
          (C_root * (((m 0 : ℝ) + 1) ^ 3 * ((m 1 : ℝ) + 1) ^ 3)) *
            ((‖Complex.Gamma (a 0 - a 1)‖ *
                (‖Complex.Gamma (-a 0 - a 0)‖ * ‖Complex.Gamma (-a 0 - a 1)‖) *
                (2 : ℝ) ^ m 0) *
              (‖Complex.Gamma (a 1 - a 0)‖ *
                (‖Complex.Gamma (-a 1 - a 0)‖ * ‖Complex.Gamma (-a 1 - a 1)‖) *
                (2 : ℝ) ^ m 1)) *
            ((1 / 4 : ℝ) ^ m 0 * (1 / 4 : ℝ) ^ m 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hroot (mul_le_mul hpsi0 hpsi1 (norm_nonneg _) (by positivity))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))
          (by positivity)
      have h23 : (C_root * (((m 0 : ℝ) + 1) ^ 3 * ((m 1 : ℝ) + 1) ^ 3)) *
            ((‖Complex.Gamma (a 0 - a 1)‖ *
                (‖Complex.Gamma (-a 0 - a 0)‖ * ‖Complex.Gamma (-a 0 - a 1)‖) *
                (2 : ℝ) ^ m 0) *
              (‖Complex.Gamma (a 1 - a 0)‖ *
                (‖Complex.Gamma (-a 1 - a 0)‖ * ‖Complex.Gamma (-a 1 - a 1)‖) *
                (2 : ℝ) ^ m 1)) *
            ((1 / 4 : ℝ) ^ m 0 * (1 / 4 : ℝ) ^ m 1) =
          (C_root * C_num) * ∏ i : Fin 2, (((m i : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ m i) := by
        have h0 : (2 : ℝ) ^ m 0 * (1 / 4 : ℝ) ^ m 0 = (1 / 2 : ℝ) ^ m 0 := by
          rw [← mul_pow]; norm_num
        have h1 : (2 : ℝ) ^ m 1 * (1 / 4 : ℝ) ^ m 1 = (1 / 2 : ℝ) ^ m 1 := by
          rw [← mul_pow]; norm_num
        dsimp only [C_num]
        rw [Fin.prod_univ_two, ← h0, ← h1]
        exact b2_term_algebra _ _ _ _ _ _ _ _ _ _ _ _ _
      exact hcm.trans_le (h12.trans_eq h23)
    exact ((summable_pi_prod_of_nonneg (fun _ k ↦ ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k)
      (fun _ _ ↦ by positivity) fun _ ↦ summable_poly_mul_half_pow 3).mul_left
      (C_root * C_num)).of_nonneg_of_le (fun _ ↦ by positivity) hbd
  obtain ⟨δ, hδ0, hδR, hne⟩ := exists_delta_tsum_ne_zero (fun i ↦ -a (I i)) c
    (by norm_num : (0 : ℝ) < 1 / 4) hc0 hsum
  let z : ℂ := -(δ : ℂ) * Complex.I
  have hzim : z.im < 0 := by simp [z, hδ0]
  have hznorm : ‖z‖ < 1 := by rw [show ‖z‖ = δ by simp [z, Real.norm_of_nonneg hδ0.le]]; linarith
  refine ⟨z, hzim, hznorm, ?_⟩
  rw [mellinBarnesSWBCD_eq_tsum .B a b I (mul_ne_zero (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr hδ0.ne')) Complex.I_ne_zero) ha_sub ha_add]
  have hpref_ne : (((2 ^ 2 * Nat.factorial 2 : ℕ) : ℂ) / ↑(weylGroupOrder .B 2) *
      if ClassicalRootType.B = .B then
        (∏ β : Fin 2, Complex.Gamma (-a β)) / ∏ β : Fin 0, Complex.Gamma (-b β)
      else 1 : ℂ) ≠ 0 := by
    simp only [↓reduceIte]
    exact mul_ne_zero (div_ne_zero (by norm_num [Nat.factorial])
      (by simp [weylGroupOrder_def])) hG0_ne0
  have heq : (∑' m : Fin 2 → ℕ, rootGammaInvBCD .B (fun i ↦ a (I i) - (m i : ℂ)) *
        ∏ i : Fin 2, z ^ (-a (I i) + (m i : ℂ)) * psiSingleBCDCoeff a b (I i) (m i)) =
      ∑' m : Fin 2 → ℕ, c m * ∏ i : Fin 2, z ^ (-a (I i) + (m i : ℂ)) :=
    tsum_congr fun m ↦ by dsimp only [c]; simp_rw [Finset.prod_mul_distrib]; ring
  rw [heq]; exact mul_ne_zero hpref_ne (hne z (by simp [z, Real.norm_of_nonneg hδ0.le]))

/-- **Counterexample to Theorem 3.4 (Eqs. 3.21–3.22, $G = B_2$)**: for $n = 2$, $r = 2$,
$s = 0$, and $a = (1/4, 3/8)$ (satisfying all standing non-integrality hypotheses of Theorem 3.4),
the weight-$0$ Gamma factor $G_0 = \Gamma(-1/4)\Gamma(-3/8)$ satisfies $G_0 > 1$ (so
$G_0 \neq 0, \pm 1$ and $G_0^{n-1} \neq G_0^n$), refuting the printed Eq. (3.22) (where placing
$G_0$ inside $\psi_{B_2,\alpha}$ raises it to power $n = 2$ instead of power $1$) directly
against `mellinBarnesSWBCD .B` at a point $z$ with $\mathrm{Im}(z) < 0$ and
$\lVert z \rVert < 1$. -/
theorem erratum_thm3_4_B2_weight_zero :
    let a : Fin 2 → ℂ := ![(1 / 4 : ℂ), (3 / 8 : ℂ)]
    let b : Fin 0 → ℂ := Fin.elim0
    let I : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    let G₀ : ℂ := (∏ β : Fin 2, Complex.Gamma (-a β)) / ∏ β : Fin 0, Complex.Gamma (-b β)
    ((∀ (i β : Fin 2), β ≠ I i → ∀ k : ℤ, a (I i) - a β ≠ k) ∧
      (∀ (i : Fin 2) (β : Fin 0) (k : ℕ), a (I i) - b β ≠ k) ∧
      (∀ (i β : Fin 2) (k : ℕ), -a (I i) - a β ≠ -(k : ℂ)) ∧
      (∀ (i : Fin 2) (β : Fin 0) (k : ℕ), -a (I i) - b β ≠ -(k : ℂ))) ∧
    (G₀ ≠ 0 ∧ G₀ ≠ 1 ∧ G₀ ≠ -1 ∧ G₀ ^ (2 - 1) ≠ G₀ ^ 2) ∧
    (∃ z : ℂ, z.im < 0 ∧ ‖z‖ < 1 ∧
      mellinBarnesSWBCD .B a b I z ≠
        sinRootProdPos .B (fun i ↦ a (I i)) *
          (Matrix.of fun i j : Fin 2 ↦
            (Hypergeometric.eulerThetaOp^[2 * j.1 + 1])
              (psiTypeBCD .B a b (I i)) z).det ∧
      mellinBarnesSWBCD .B a b I z ≠
        ((-1 : ℂ) ^ (2 * (2 - 1) / 2) * sinRootProdPos .B (fun i ↦ a (I i))) *
          (Matrix.of fun i j : Fin 2 ↦
            (Hypergeometric.eulerThetaOp^[2 * j.1 + 1])
              (psiTypeBCD .B a b (I i)) z).det) := by
  intro a b I G₀
  have hnv := mellinBarnesSWBCD_B_eq_wronskian_nonvacuity
  have ha_sub := hnv.1.2.2.2.1; have hb_sub := hnv.1.2.2.2.2.1
  have ha_add := hnv.1.2.2.2.2.2.1; have hb_add := hnv.1.2.2.2.2.2.2
  have hG0_eq : G₀ = (((32 / 3 : ℝ) * Real.Gamma (3 / 4) * Real.Gamma (5 / 8) : ℝ) : ℂ) := by
    have h14 : Complex.Gamma (-(1 / 4 : ℂ)) = -4 * Complex.Gamma ((3 / 4 : ℝ) : ℂ) := by
      have h := Complex.Gamma_add_one (-(1 / 4 : ℂ)) (by norm_num)
      rw [show (-(1 / 4 : ℂ) + 1) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring] at h
      linear_combination 4 * h
    have h38 : Complex.Gamma (-(3 / 8 : ℂ)) = -(8 / 3 : ℂ) * Complex.Gamma ((5 / 8 : ℝ) : ℂ) := by
      have h := Complex.Gamma_add_one (-(3 / 8 : ℂ)) (by norm_num)
      rw [show (-(3 / 8 : ℂ) + 1) = ((5 / 8 : ℝ) : ℂ) by push_cast; ring] at h
      linear_combination (8 / 3 : ℂ) * h
    simp only [G₀, Fin.prod_univ_two, Finset.univ_eq_empty, a, Matrix.cons_val_zero,
      Matrix.cons_val_one, h14, h38, Complex.Gamma_ofReal]; push_cast; ring
  have hG0_gt : 1 < G₀.re := by
    rw [hG0_eq, Complex.ofReal_re]
    nlinarith [real_gamma_gt_third_of_Ioc (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num),
      real_gamma_gt_third_of_Ioc (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num)]
  have hG0_ne0 : G₀ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hG0_gt; linarith
  have hG0_ne1 : G₀ ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hG0_gt; linarith
  have hG0_ne_neg1 : G₀ ≠ -1 :=
    fun h ↦ by rw [h, Complex.neg_re, Complex.one_re] at hG0_gt; linarith
  have hG0_sq : G₀ ^ (2 - 1) ≠ G₀ ^ 2 := fun heq ↦ by
    rw [show 2 - 1 = 1 by rfl, pow_one] at heq
    rcases mul_eq_zero.mp (by linear_combination heq : G₀ * (1 - G₀) = 0) with h | h
    · exact hG0_ne0 h
    · exact hG0_ne1 (sub_eq_zero.mp h).symm
  refine ⟨⟨ha_sub, hb_sub, ha_add, hb_add⟩, ⟨hG0_ne0, hG0_ne1, hG0_ne_neg1, hG0_sq⟩, ?_⟩
  obtain ⟨z, hzim, hznorm, hz_ne⟩ := b2_small_ne_zero ha_sub ha_add hG0_ne0
  have hwr := mellinBarnesSWBCD_B_eq_wronskian (by omega : 1 ≤ 2) a b I hzim hznorm
    ha_sub hb_sub ha_add hb_add
  simp only [show 2 - 1 = 1 by rfl, pow_one, show 2 * (2 - 1) / 2 = 1 by rfl, neg_mul] at hwr
  have hwr' : G₀ * mellinBarnesSWBCD .B a b I z = -(sinRootProdPos .B (fun i ↦ a (I i)) *
      (Matrix.of fun i j : Fin 2 ↦
        (Hypergeometric.eulerThetaOp^[2 * j.1 + 1]) (psiTypeBCD .B a b (I i)) z).det) := by
    simpa [G₀] using hwr
  refine ⟨z, hzim, hznorm, ?_, ?_⟩
  · intro heq; rw [← heq] at hwr'
    rcases mul_eq_zero.mp (by linear_combination hwr' :
        (G₀ + 1) * mellinBarnesSWBCD .B a b I z = 0) with h | h
    · exact hG0_ne_neg1 (eq_neg_of_add_eq_zero_left h)
    · exact hz_ne h
  · intro heq
    have heq' : mellinBarnesSWBCD .B a b I z = -(sinRootProdPos .B (fun i ↦ a (I i)) *
        (Matrix.of fun i j : Fin 2 ↦
          (Hypergeometric.eulerThetaOp^[2 * j.1 + 1]) (psiTypeBCD .B a b (I i)) z).det) := by
      simpa [show 2 * (2 - 1) / 2 = 1 by rfl, neg_mul] using heq
    rw [← heq'] at hwr'
    rcases mul_eq_zero.mp (by linear_combination hwr' :
        (G₀ - 1) * mellinBarnesSWBCD .B a b I z = 0) with h | h
    · exact hG0_ne1 (sub_eq_zero.mp h)
    · exact hz_ne h

end Papers.arxiv_2603_12438
