module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.NumericsCVZ
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Zeta Tails and Table Bounds for `arXiv:2610.07214`

Internal helper module for `Papers.arxiv_2610_07214.Numerics`, proving prime-zeta tail upper
bounds, logarithm power-series approximations, and certified error bounds for the precomputed
tables `lzTable32Lit` and `pzTable32Lit` (`arXiv:2610.07214`).
-/

namespace Papers.arxiv_2610_07214.NumericsCVZ

public section

/-! ### Prime-Zeta Tails, Möbius Inversion, and Table Bounds -/

private lemma nat_mul_pow_sub_one_le :
    ∀ m : ℕ, 1 ≤ m → ∀ {x : ℝ}, 0 ≤ x → (m : ℝ) * x ^ (m - 1) ≤ (x + 1) ^ m - x ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro x _; simp
  | succ m hm ih =>
    intro x hx
    have h1 : (x + 1) ^ (m + 1) - x ^ (m + 1) = (x + 1) * ((x + 1) ^ m - x ^ m) + x ^ m := by ring
    have h2 := ih hx
    have h3 : (0 : ℝ) ≤ (m : ℝ) * x ^ (m - 1) := by positivity
    have h4 : x * ((m : ℝ) * x ^ (m - 1)) ≤ (x + 1) * ((x + 1) ^ m - x ^ m) :=
      mul_le_mul (by linarith) h2 h3 (by linarith)
    have h5 : x * ((m : ℝ) * x ^ (m - 1)) = (m : ℝ) * x ^ m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp [pow_succ]; ring
    rw [h1]; push_cast; linarith

private lemma tsum_nat_add_inv_pow_le {M s : ℕ} (hM : 2 ≤ M) (hs : 2 ≤ s) :
    ∑' n : ℕ, ((n + M : ℝ) ^ s)⁻¹ ≤ 1 / ((s - 1 : ℝ) * ((M - 1 : ℝ) ^ (s - 1))) := by
  have hsum : Summable (fun n : ℕ ↦ ((n + M : ℝ) ^ s)⁻¹) := by
    have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
    have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) := by
      simpa [Real.rpow_natCast] using (Real.summable_nat_rpow_inv.mpr hs1)
    simpa [Nat.cast_add] using (summable_nat_add_iff M).mpr h
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun u ↦ ?_
  let K : ℕ := u.sup id + 1
  have hu_sub : u ⊆ Finset.range K :=
    fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hs1_eq : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hterm : ∀ n : ℕ, ((n + M : ℝ) ^ s)⁻¹ ≤
      (1 / ((s : ℝ) - 1)) *
        (((n + M - 1 : ℝ) ^ (s - 1))⁻¹ - (((n + 1 : ℕ) + M - 1 : ℝ) ^ (s - 1))⁻¹) := by
    intro n
    set a : ℝ := (n + M - 1 : ℝ)
    have ha1 : 1 ≤ a := by
      have : (2 : ℝ) ≤ (n + M : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + M)
      linarith
    have ha_pos : 0 < a := by linarith
    have ha1_pos : 0 < a + 1 := by linarith
    have heq1 : (n + M : ℝ) = a + 1 := by simp [a]
    have heq2 : ((n + 1 : ℕ) + M - 1 : ℝ) = a + 1 := by simp [a]; ring
    rw [heq1, heq2]
    have hpow : ((s : ℝ) - 1) * a ^ (s - 2) ≤ (a + 1) ^ (s - 1) - a ^ (s - 1) := by
      have h0 := nat_mul_pow_sub_one_le (s - 1) (by omega) ha_pos.le
      rwa [hs1_eq, show s - 1 - 1 = s - 2 by omega] at h0
    have hmul1 :
        ((s : ℝ) - 1) * a ^ (s - 1) ≤ (a + 1) * ((a + 1) ^ (s - 1) - a ^ (s - 1)) := by
      have hsub_nonneg : 0 ≤ (a + 1) ^ (s - 1) - a ^ (s - 1) :=
        sub_nonneg_of_le (pow_le_pow_left₀ ha_pos.le (by linarith) _)
      have ha_eq : a * (((s : ℝ) - 1) * a ^ (s - 2)) = ((s : ℝ) - 1) * a ^ (s - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
        subst hk
        simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, pow_succ']
        ring
      calc ((s : ℝ) - 1) * a ^ (s - 1)
          = a * (((s : ℝ) - 1) * a ^ (s - 2)) := ha_eq.symm
        _ ≤ a * ((a + 1) ^ (s - 1) - a ^ (s - 1)) := mul_le_mul_of_nonneg_left hpow ha_pos.le
        _ ≤ (a + 1) * ((a + 1) ^ (s - 1) - a ^ (s - 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hsub_nonneg
    have hden_pos : 0 < ((s : ℝ) - 1) * a ^ (s - 1) * (a + 1) ^ s := by positivity
    have hlhs : ((a + 1) ^ s)⁻¹ =
        (((s : ℝ) - 1) * a ^ (s - 1)) / (((s : ℝ) - 1) * a ^ (s - 1) * (a + 1) ^ s) := by
      field_simp
    have hrhs : (1 / ((s : ℝ) - 1)) * ((a ^ (s - 1))⁻¹ - ((a + 1) ^ (s - 1))⁻¹) =
        ((a + 1) * ((a + 1) ^ (s - 1) - a ^ (s - 1))) /
          (((s : ℝ) - 1) * a ^ (s - 1) * (a + 1) ^ s) := by
      have hs_eq : (a + 1) ^ s = (a + 1) ^ (s - 1) * (a + 1) := by
        obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]
      field_simp
      rw [hs_eq]
      ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hmul1 hden_pos.le
  calc ∑ n ∈ u, ((n + M : ℝ) ^ s)⁻¹
      ≤ ∑ n ∈ Finset.range K, ((n + M : ℝ) ^ s)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun _ _ _ ↦ by positivity
    _ ≤ ∑ n ∈ Finset.range K, (1 / ((s : ℝ) - 1)) *
          (((n + M - 1 : ℝ) ^ (s - 1))⁻¹ - (((n + 1 : ℕ) + M - 1 : ℝ) ^ (s - 1))⁻¹) :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (1 / ((s : ℝ) - 1)) *
          (((0 + M - 1 : ℝ) ^ (s - 1))⁻¹ - ((K + M - 1 : ℝ) ^ (s - 1))⁻¹) := by
        rw [← Finset.mul_sum]
        have hsub_t : ∑ n ∈ Finset.range K,
            (((n + M - 1 : ℝ) ^ (s - 1))⁻¹ - (((n + 1 : ℕ) + M - 1 : ℝ) ^ (s - 1))⁻¹) =
            ((0 + M - 1 : ℝ) ^ (s - 1))⁻¹ - ((K + M - 1 : ℝ) ^ (s - 1))⁻¹ := by
          have h1 := Finset.sum_range_sub' (fun n : ℕ ↦ ((n + M - 1 : ℝ) ^ (s - 1))⁻¹) K
          simpa [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using h1
        rw [hsub_t]
    _ ≤ (1 / ((s : ℝ) - 1)) * ((M - 1 : ℝ) ^ (s - 1))⁻¹ := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hsub : ((0 + M - 1 : ℝ) ^ (s - 1))⁻¹ - ((K + M - 1 : ℝ) ^ (s - 1))⁻¹ ≤
            ((M - 1 : ℝ) ^ (s - 1))⁻¹ := by
          simp only [zero_add]
          exact sub_le_self _ (inv_nonneg.mpr (pow_nonneg (by linarith) _))
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 1 / (((s : ℝ) - 1) * ((M - 1 : ℝ) ^ (s - 1))) := by
        rw [one_div, one_div, ← mul_inv, mul_comm]

/-- Prime-zeta tail `P_{Q}(s) = \sum_{q \ge Q} q^{-s}` over primes `q \ge Q`. -/
@[expose] noncomputable def primeZetaTail (Q s : ℕ) : ℝ :=
  ∑' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, (q : ℝ)⁻¹ ^ s

lemma primeZetaTail_def (Q s : ℕ) :
    primeZetaTail Q s = ∑' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, (q : ℝ)⁻¹ ^ s := rfl

lemma summable_primeZetaTail {Q s : ℕ} (hs : 2 ≤ s) :
    Summable (fun q : {q : Nat.Primes // Q ≤ (q : ℕ)} ↦ (q : ℝ)⁻¹ ^ s) := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) := by
    simpa [Real.rpow_natCast] using (Real.summable_nat_rpow_inv.mpr hs1)
  have hinj : Function.Injective (fun q : {q : Nat.Primes // Q ≤ (q : ℕ)} ↦ (q : ℕ)) :=
    fun a b hab ↦ Subtype.ext (Subtype.ext hab)
  convert h.comp_injective hinj using 1
  ext q; simp

private lemma primeZetaTail_le {Q s : ℕ} (hQ : 2 ≤ Q) (hs : 2 ≤ s) :
    primeZetaTail Q s ≤ 1 / ((s - 1 : ℝ) * ((Q - 1 : ℝ) ^ (s - 1))) := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + Q : ℝ) ^ s)⁻¹) := by
    have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) := by
      simpa [Real.rpow_natCast] using (Real.summable_nat_rpow_inv.mpr hs1)
    simpa [Nat.cast_add] using (summable_nat_add_iff Q).mpr h
  let ι : {q : Nat.Primes // Q ≤ (q : ℕ)} → ℕ := fun q ↦ (q : ℕ) - Q
  have hinj : Function.Injective ι := by
    intro a b hab
    have ha : Q ≤ (a : ℕ) := a.2
    have hb : Q ≤ (b : ℕ) := b.2
    dsimp only [ι] at hab
    exact Subtype.ext (Subtype.ext (by omega))
  have hle : primeZetaTail Q s ≤ ∑' n : ℕ, ((n + Q : ℝ) ^ s)⁻¹ := by
    refine (summable_primeZetaTail hs).tsum_le_tsum_of_inj ι hinj
      (fun _ _ ↦ by positivity) (fun q ↦ ?_) hsum_nat
    have hq : ((ι q + Q : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel q.2
    simp only [ι]
    rw [← Nat.cast_add, hq, inv_pow]
  exact le_trans hle (tsum_nat_add_inv_pow_le hQ hs)

lemma primeZetaTail_200_le {s : ℕ} (hs : 2 ≤ s) :
    primeZetaTail 200 s ≤ 1 / ((s - 1 : ℝ) * (200 : ℝ) ^ (s - 1)) := by
  let e : {q : Nat.Primes // 200 ≤ (q : ℕ)} ≃ {q : Nat.Primes // 201 ≤ (q : ℕ)} :=
    Equiv.subtypeEquivRight fun q ↦
      ⟨fun h ↦ by have := prime_ge_211_of_ge_200 q.2 h; omega, fun h ↦ by omega⟩
  have heq : primeZetaTail 200 s = primeZetaTail 201 s := by
    rw [primeZetaTail_def, primeZetaTail_def]
    exact Equiv.tsum_eq e (fun q : {q : Nat.Primes // 201 ≤ (q : ℕ)} ↦ (q : ℝ)⁻¹ ^ s)
  rw [heq]
  have h := primeZetaTail_le (by omega : 2 ≤ 201) hs
  rwa [show ((201 : ℕ) : ℝ) - 1 = 200 by norm_num] at h

lemma rexp_tsum_log_one_sub_eq_tprod {α : Type*} {g : α → ℝ}
    (hg1 : ∀ q, g q < 1) (hg_sum : Summable g) :
    Real.exp (∑' q, Real.log (1 - g q)) = ∏' q, (1 - g q) := by
  have hpos : ∀ q, 0 < 1 - g q := fun q ↦ sub_pos.mpr (hg1 q)
  have hlog : Summable (fun q ↦ Real.log (1 - g q)) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg_sum.neg
  exact Real.rexp_tsum_eq_tprod hpos hlog

lemma abs_log_one_sub_add_sum_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (K : ℕ) :
    |-Real.log (1 - y) - ∑ i ∈ Finset.range K, y ^ (i + 1) / (i + 1 : ℝ)| ≤ 2 * y ^ (K + 1) := by
  have hy_abs : |y| < 1 := by rw [abs_of_nonneg hy0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hy_abs K
  rw [abs_of_nonneg hy0] at h
  have hneg : |-Real.log (1 - y) - ∑ i ∈ Finset.range K, y ^ (i + 1) / (i + 1 : ℝ)| =
      |Real.log (1 - y) + ∑ i ∈ Finset.range K, y ^ (i + 1) / (i + 1 : ℝ)| := by
    rw [← abs_neg]; congr 1; ring
  rw [hneg]
  rw [add_comm] at h
  have h1y : (1 : ℝ) / 2 ≤ 1 - y := by linarith
  calc |Real.log (1 - y) + ∑ i ∈ Finset.range K, y ^ (i + 1) / (i + 1 : ℝ)|
      ≤ y ^ (K + 1) / (1 - y) := h
    _ ≤ y ^ (K + 1) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h1y
    _ = 2 * y ^ (K + 1) := by ring

private noncomputable def zetaTail200 (s : ℕ) : ℝ :=
  zetaReal s * (primes200.map (fun p : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ s)).prod

private lemma zetaTail200_log_eq {s : ℕ} (hs : 2 ≤ s) :
    0 < zetaTail200 s ∧
      Real.log (zetaTail200 s) =
        ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, -Real.log (1 - (q : ℝ)⁻¹ ^ s) := by
  let f : ℕ → ℝ := fun p ↦ 1 - (p : ℝ)⁻¹ ^ s
  have hpos2 : ∀ q : {q : Nat.Primes // 2 ≤ (q : ℕ)}, 0 < f (q : ℕ) := by
    intro q
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.1.2.two_le
    exact sub_pos.mpr (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
      (by omega))
  have hg2 : Summable (fun q : {q : Nat.Primes // 2 ≤ (q : ℕ)} ↦ (q : ℝ)⁻¹ ^ s) :=
    summable_primeZetaTail hs
  have hlog2 : Summable (fun q : {q : Nat.Primes // 2 ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) := by
    simpa [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg2.neg
  have hsplit := tprod_primes_ge_eq_list_prod_mul_tprod (f := f) 2 200 (by omega) hpos2 hlog2
    primes200 primes200_nodup primes200_mem_iff
  have hfilt : primes200.filter (2 ≤ ·) = primes200 :=
    List.filter_eq_self.mpr fun p hp ↦ decide_eq_true ((primes200_mem_iff p).mp hp).1.two_le
  rw [hfilt] at hsplit
  let e : {q : Nat.Primes // 2 ≤ (q : ℕ)} ≃ Nat.Primes :=
    { toFun := fun q ↦ q.1
      invFun := fun q ↦ ⟨q, q.2.two_le⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq_tprod :
      (∏' q : {q : Nat.Primes // 2 ≤ (q : ℕ)}, f (q : ℕ)) =
        ∏' q : Nat.Primes, f (q : ℕ) :=
    Equiv.tprod_eq e (fun q : Nat.Primes ↦ f (q : ℕ))
  have hfull : (∏' q : {q : Nat.Primes // 2 ≤ (q : ℕ)}, f (q : ℕ)) = (zetaReal s)⁻¹ := by
    rw [heq_tprod, (hasProd_one_sub_inv_pow hs).tprod_eq]
  rw [hfull] at hsplit
  have hg1 : ∀ q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, (q : ℝ)⁻¹ ^ s < 1 := by
    intro q
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.1.2.two_le
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by omega)
  have hexp := rexp_tsum_log_one_sub_eq_tprod hg1 (summable_primeZetaTail hs)
  have hprod_eq : zetaTail200 s * Real.exp (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
      Real.log (1 - (q : ℝ)⁻¹ ^ s)) = 1 := by
    rw [hexp]
    calc zetaTail200 s * ∏' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, (1 - (q : ℝ)⁻¹ ^ s)
        = zetaReal s * ((primes200.map (fun p : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ s)).prod *
            ∏' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, (1 - (q : ℝ)⁻¹ ^ s)) := by
          simp only [zetaTail200]; ring
      _ = zetaReal s * (zetaReal s)⁻¹ := by rw [← hsplit]
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_zetaReal hs)))
  have hzt_pos : 0 < zetaTail200 s := by
    by_contra hle
    push Not at hle
    have : zetaTail200 s * Real.exp (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
        Real.log (1 - (q : ℝ)⁻¹ ^ s)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
    linarith
  have hzt_eq : zetaTail200 s = Real.exp (-∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
      Real.log (1 - (q : ℝ)⁻¹ ^ s)) := by
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left hprod_eq
  refine ⟨hzt_pos, ?_⟩
  rw [hzt_eq, Real.log_exp, ← tsum_neg]

private lemma zetaTail200_bounds {s : ℕ} (hs : 2 ≤ s) :
    0 ≤ Real.log (zetaTail200 s) ∧ Real.log (zetaTail200 s) ≤ 1 / 100 ∧
      0 ≤ zetaTail200 s - 1 ∧ zetaTail200 s - 1 ≤ 1 / 50 := by
  obtain ⟨hpos, hlog⟩ := zetaTail200_log_eq hs
  have hsum_log : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
      -Real.log (1 - (q : ℝ)⁻¹ ^ s)) := by
    have hg_sum : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦ (q : ℝ)⁻¹ ^ s) :=
      summable_primeZetaTail hs
    simpa [sub_eq_add_neg] using (Real.summable_log_one_add_of_summable hg_sum.neg).neg
  have hterm_nonneg : ∀ q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
      0 ≤ -Real.log (1 - (q : ℝ)⁻¹ ^ s) := by
    intro q
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.1.2.two_le
    have hq_pos : 0 < (q : ℝ)⁻¹ ^ s := by positivity
    have hq_lt1 : (q : ℝ)⁻¹ ^ s < 1 :=
      pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by omega)
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have hterm_le : ∀ q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
      -Real.log (1 - (q : ℝ)⁻¹ ^ s) ≤ 2 * (q : ℝ)⁻¹ ^ s := by
    intro q
    have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
    set y := (q : ℝ)⁻¹ ^ s
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 / 2 := by
      calc y ≤ (200 : ℝ)⁻¹ ^ 2 := by
            calc (q : ℝ)⁻¹ ^ s ≤ (q : ℝ)⁻¹ ^ 2 :=
                  pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hs
              _ ≤ (200 : ℝ)⁻¹ ^ 2 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    have habs := abs_log_one_sub_add_sum_le hy0 hy1 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.cast_zero, zero_add, div_one]
      at habs
    have h1 : -Real.log (1 - y) - y ≤ 2 * (y * y) := by
      simpa [sq] using (abs_le.mp habs).2
    have h2 : y * y ≤ (1 / 2) * y := mul_le_mul_of_nonneg_right hy1 hy0
    linarith
  have hlog0 : 0 ≤ Real.log (zetaTail200 s) := by
    rw [hlog]; exact tsum_nonneg hterm_nonneg
  have hlog_le : Real.log (zetaTail200 s) ≤ 1 / 100 := by
    rw [hlog]
    have h1 := hsum_log.tsum_le_tsum hterm_le ((summable_primeZetaTail hs).mul_left 2)
    rw [tsum_mul_left] at h1
    have hpz := primeZetaTail_200_le hs
    rw [primeZetaTail_def] at hpz
    have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hs1 : (1 : ℝ) ≤ (s : ℝ) - 1 := by linarith
    have h200 : (200 : ℝ) ≤ (200 : ℝ) ^ (s - 1) :=
      le_self_pow₀ (by norm_num) (by omega)
    have hpz' : (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, (q : ℝ)⁻¹ ^ s) ≤ 1 / 200 := by
      calc (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, (q : ℝ)⁻¹ ^ s)
          ≤ 1 / ((s - 1 : ℝ) * (200 : ℝ) ^ (s - 1)) := hpz
        _ ≤ 1 / (1 * 200) := by gcongr
        _ = 1 / 200 := by ring
    linarith
  have hzt_ge1 : 1 ≤ zetaTail200 s := by
    rw [← Real.exp_log hpos]
    exact Real.one_le_exp hlog0
  have hzt_le : zetaTail200 s - 1 ≤ 1 / 50 := by
    rw [← Real.exp_log hpos]
    have hexp := Real.exp_bound (x := Real.log (zetaTail200 s))
      (by rw [abs_of_nonneg hlog0]; linarith) zero_lt_one
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, Nat.succ_eq_add_one, Nat.factorial_one, mul_one, Nat.cast_add] at hexp
    rw [abs_of_nonneg hlog0] at hexp
    linarith [(abs_le.mp hexp).2]
  exact ⟨hlog0, hlog_le, sub_nonneg.mpr hzt_ge1, hzt_le⟩

private lemma prodEulerPrefixAux_bound {D : ℤ} (hD : 0 < D) (s : ℕ) :
    ∀ (l : List ℕ) (accReal : ℝ) (accInt : ℤ) (ε : ℝ),
      (∀ p ∈ l, 2 ≤ p) → 0 ≤ accInt → |accReal - (accInt : ℝ) / D| ≤ ε →
      0 ≤ prodEulerPrefixAux s l accInt ∧
      |accReal * (l.map (fun p : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ s)).prod -
        (prodEulerPrefixAux s l accInt : ℝ) / D| ≤ ε + (l.length : ℝ) / D
  | [], accReal, accInt, ε, _, h0, herr => by
    have hnil : prodEulerPrefixAux s [] accInt = accInt := rfl
    rw [hnil]
    simpa using ⟨h0, herr⟩
  | p :: ps, accReal, accInt, ε, hp, h0, herr => by
    have hcons : prodEulerPrefixAux s (p :: ps) accInt =
        prodEulerPrefixAux s ps (accInt - accInt / ((p : ℤ) ^ s)) := strictZ_eq _ _
    rw [hcons]
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp2 : 2 ≤ p := hp p List.mem_cons_self
    have hg : 0 < (p : ℤ) ^ s := by positivity
    have h1g : (1 : ℤ) ≤ (p : ℤ) ^ s := by omega
    obtain ⟨h0', _, herr'⟩ := prodSubDiv_step hD hg zero_le_one h1g h0 herr
    have hsub : (1 - ((1 : ℤ) : ℝ) / ((p : ℤ) ^ s : ℤ)) = 1 - (p : ℝ)⁻¹ ^ s := by
      simp [one_div]
    rw [hsub] at herr'
    obtain ⟨r0, rerr⟩ := prodEulerPrefixAux_bound hD s ps
      (accReal * (1 - (p : ℝ)⁻¹ ^ s)) (accInt - (accInt * 1) / ((p : ℤ) ^ s))
      (ε + 1 / D) (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) h0' (by simpa using herr')
    have h_eq1 : accInt - accInt * 1 / (p : ℤ) ^ s = accInt - accInt / (p : ℤ) ^ s := by
      simp
    rw [h_eq1] at r0 rerr
    rw [mul_assoc] at rerr
    refine ⟨r0, le_trans rerr ?_⟩
    have heq_eps : ε + 1 / (D : ℝ) + (ps.length : ℝ) / D = ε + ((ps.length : ℝ) + 1) / D := by
      ring
    exact le_of_eq heq_eps

private lemma lzTable32_approx {s : ℕ} (hs2 : 2 ≤ s) (hs32 : s ≤ 32) :
    |Real.log (zetaTail200 s) - (lzTable32Lit[s]?.getD 0 : ℝ) / scaleD| ≤
      2 * (10 ^ 56 : ℝ)⁻¹ := by
  have hD_val : scaleD = (10 : ℤ) ^ 65 := rfl
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by rw [hD_val]; norm_num
  have hD4 : 4 ≤ scaleD := by rw [hD_val]; norm_num
  set D := scaleD
  have hD_r : (D : ℝ) = (10 : ℝ) ^ 65 := by exact_mod_cast hD_val
  let qR := cvzQuotR 80 qList80Lit
  have hq_deg : qR.natDegree < 80 := cvzQuotR_natDegree_lt (by omega : 0 < 80) qList80Lit
  have heta_cvz := abs_etaReal_sub_iterInt_le (by omega : 0 < 80) hs2 qList80Lit
    qList80Lit_length checkQuot_80_all
  rw [cvzDenomZ_80_eq] at heta_cvz
  have hsum_quot : ∀ (k : ℕ) (cs : List ℤ),
      |(∑ i ∈ Finset.range cs.length, (cs[i]?.getD 0 : ℝ) / ((k + i + 1 : ℝ) ^ s)) -
        (sumQuotListZ D s k cs : ℝ) / D| ≤ (cs.length : ℝ) / D := by
    intro k cs
    rw [show sumQuotListZ D s k cs = sumQuotListAux D s k cs 0 from rfl]
    suffices h : ∀ (k : ℕ) (cs : List ℤ) (acc : ℤ),
        |(acc : ℝ) / D + (∑ i ∈ Finset.range cs.length,
          (cs[i]?.getD 0 : ℝ) / ((k + i + 1 : ℝ) ^ s)) -
          (sumQuotListAux D s k cs acc : ℝ) / D| ≤ (cs.length : ℝ) / D by
      simpa using h k cs 0
    intro k' cs'
    induction cs' generalizing k' with
    | nil =>
      intro acc
      have hnil : sumQuotListAux D s k' [] acc = acc := rfl
      rw [hnil]
      simp
    | cons c rest ih =>
      intro acc
      have hcons : sumQuotListAux D s k' (c :: rest) acc =
          sumQuotListAux D s (k' + 1) rest (acc + (c * D) / ((k' + 1 : ℤ) ^ (s : ℤ).toNat)) :=
        strictZ_eq _ _
      rw [hcons, Int.toNat_natCast]
      set b : ℤ := (k' + 1 : ℤ) ^ s
      have hb_pos : 0 < b := by positivity
      have hterm : |(c : ℝ) / ((k' + 1 : ℝ) ^ s) - ((c * D / b : ℤ) : ℝ) / D| ≤ 1 / D := by
        have heq : (c : ℝ) / ((k' + 1 : ℝ) ^ s) - ((c * D / b : ℤ) : ℝ) / D =
            (((c * D : ℤ) : ℝ) / b - ((c * D / b : ℤ) : ℝ)) / D := by
          simp only [b, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast,
            Int.cast_one]
          field_simp
        rw [heq, abs_div, abs_of_pos hD_pos]
        exact div_le_div_of_nonneg_right (abs_div_sub_intCast_ediv_le (c * D) b hb_pos) hD_pos.le
      have ih' := ih (k' + 1) (acc + (c * D) / b)
      rw [List.length_cons, Finset.sum_range_succ']
      have hsum_shift : (∑ x ∈ Finset.range rest.length,
          ((c :: rest)[x + 1]?.getD 0 : ℝ) / ((k' + (x + 1 : ℕ) + 1 : ℝ) ^ s)) =
          ∑ x ∈ Finset.range rest.length,
          (rest[x]?.getD 0 : ℝ) / (((k' + 1 : ℕ) + x + 1 : ℝ) ^ s) :=
        Finset.sum_congr rfl fun x _ ↦ by
          simp only [List.getElem?_cons_succ]
          congr 2; push_cast; ring
      rw [hsum_shift]
      simp only [List.getElem?_cons_zero, Option.getD_some, Nat.cast_zero, add_zero,
        Nat.cast_add, Nat.cast_one]
      push_cast at ih' ⊢
      have htri := abs_add_le
        (((acc + (c * D / b) : ℤ) : ℝ) / D +
          (∑ x ∈ Finset.range rest.length,
            (rest[x]?.getD 0 : ℝ) / (((k' : ℝ) + 1 + x + 1) ^ s)) -
          (sumQuotListAux D s (k' + 1) rest (acc + c * D / b) : ℝ) / D)
        ((c : ℝ) / ((k' + 1 : ℝ) ^ s) - ((c * D / b : ℤ) : ℝ) / D)
      have heq_comb : (((acc + (c * D / b) : ℤ) : ℝ) / D +
          (∑ x ∈ Finset.range rest.length,
            (rest[x]?.getD 0 : ℝ) / (((k' : ℝ) + 1 + x + 1) ^ s)) -
          (sumQuotListAux D s (k' + 1) rest (acc + c * D / b) : ℝ) / D) +
          ((c : ℝ) / ((k' + 1 : ℝ) ^ s) - ((c * D / b : ℤ) : ℝ) / D) =
          (acc : ℝ) / D + ((∑ x ∈ Finset.range rest.length,
            (rest[x]?.getD 0 : ℝ) / (((k' : ℝ) + 1 + x + 1) ^ s)) +
            (c : ℝ) / ((k' + 1 : ℝ) ^ s)) -
            (sumQuotListAux D s (k' + 1) rest (acc + c * D / b) : ℝ) / D := by
        simp only [Int.cast_add]; ring
      rw [heq_comb, Int.cast_add] at htri
      calc |(acc : ℝ) / D + ((∑ x ∈ Finset.range rest.length,
              (rest[x]?.getD 0 : ℝ) / (((k' : ℝ) + 1 + x + 1) ^ s)) +
              (c : ℝ) / ((k' + 1 : ℝ) ^ s)) -
              (sumQuotListAux D s (k' + 1) rest (acc + c * D / b) : ℝ) / D|
          ≤ |((acc : ℝ) + ((c * D / b : ℤ) : ℝ)) / D +
              (∑ x ∈ Finset.range rest.length,
                (rest[x]?.getD 0 : ℝ) / (((k' : ℝ) + 1 + x + 1) ^ s)) -
              (sumQuotListAux D s (k' + 1) rest (acc + c * D / b) : ℝ) / D| +
            |(c : ℝ) / ((k' + 1 : ℝ) ^ s) - ((c * D / b : ℤ) : ℝ) / D| := htri
        _ ≤ (rest.length : ℝ) / D + 1 / D := add_le_add ih' hterm
        _ = ((rest.length : ℝ) + 1) / D := by ring
  have hsq_eq : iterInt s qR = ∑ i ∈ Finset.range 80,
      (qList80Lit[i]?.getD 0 : ℝ) / ((0 + i + 1 : ℝ) ^ s) := by
    rw [iterInt_eq_sum_of_natDegree_lt hq_deg]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show qR = cvzQuotR 80 qList80Lit from rfl, cvzQuotR_coeff,
      ite_eq_left (Finset.mem_range.mp hi)]
    simp
  have hsq_err := hsum_quot 0 qList80Lit
  simp only [Nat.cast_zero] at hsq_err
  rw [qList80Lit_length, ← hsq_eq] at hsq_err
  set sqInt := sumQuotListZ D s 0 qList80Lit
  set etaInt := sqInt / cvzDenom80Lit
  have hd80_pos : (0 : ℤ) < cvzDenom80Lit := by decide
  have hd80_real : (0 : ℝ) < (cvzDenom80Lit : ℝ) := Int.cast_pos.mpr hd80_pos
  have heta_err : |etaReal s - (etaInt : ℝ) / D| ≤ 1 / (cvzDenom80Lit : ℝ) + 81 / (D : ℝ) := by
    have h1 : |iterInt s qR / (cvzDenom80Lit : ℝ) - (sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D)| ≤
        80 / ((cvzDenom80Lit : ℝ) * D) := by
      rw [show iterInt s qR / (cvzDenom80Lit : ℝ) - (sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D) =
          (iterInt s qR - (sqInt : ℝ) / D) / (cvzDenom80Lit : ℝ) by field_simp,
        abs_div, abs_of_pos hd80_real]
      exact (div_le_div_of_nonneg_right hsq_err hd80_real.le).trans_eq (by ring)
    have h2 : |(sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D) - (etaInt : ℝ) / D| ≤ 1 / (D : ℝ) := by
      rw [show (sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D) - (etaInt : ℝ) / D =
          ((sqInt : ℝ) / (cvzDenom80Lit : ℝ) - ((sqInt / cvzDenom80Lit : ℤ) : ℝ)) / D by
          simp only [etaInt]; field_simp,
        abs_div, abs_of_pos hD_pos]
      exact div_le_div_of_nonneg_right (abs_div_sub_intCast_ediv_le sqInt cvzDenom80Lit hd80_pos)
        hD_pos.le
    have h80 : 80 / ((cvzDenom80Lit : ℝ) * D) ≤ 80 / (D : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (cvzDenom80Lit : ℝ) := by exact_mod_cast (by omega : 1 ≤ cvzDenom80Lit)
      calc 80 / ((cvzDenom80Lit : ℝ) * D) ≤ 80 / (1 * D) := by gcongr
        _ = 80 / (D : ℝ) := by ring
    have htri1 := abs_add_le (etaReal s - iterInt s qR / (cvzDenom80Lit : ℝ))
      (iterInt s qR / (cvzDenom80Lit : ℝ) - (sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D))
    rw [sub_add_sub_cancel] at htri1
    have htri2 := abs_add_le (etaReal s - (sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D))
      ((sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D) - (etaInt : ℝ) / D)
    rw [sub_add_sub_cancel] at htri2
    calc |etaReal s - (etaInt : ℝ) / D|
        ≤ |etaReal s - (sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D)| +
            |(sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D) - (etaInt : ℝ) / D| := htri2
      _ ≤ (|etaReal s - iterInt s qR / (cvzDenom80Lit : ℝ)| +
            |iterInt s qR / (cvzDenom80Lit : ℝ) - (sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D)|) +
            |(sqInt : ℝ) / ((cvzDenom80Lit : ℝ) * D) - (etaInt : ℝ) / D| :=
          add_le_add htri1 le_rfl
      _ ≤ 1 / (cvzDenom80Lit : ℝ) + 80 / (D : ℝ) + 1 / (D : ℝ) := by
          linarith [heta_cvz, h1, h80, h2]
      _ = 1 / (cvzDenom80Lit : ℝ) + 81 / (D : ℝ) := by ring
  set den2 : ℤ := (2 : ℤ) ^ (s - 1) - 1
  have h2pow : (2 : ℤ) ≤ (2 : ℤ) ^ (s - 1) := le_self_pow₀ (by norm_num) (by omega : s - 1 ≠ 0)
  have hden2_pos : 0 < den2 := by omega
  have hden2_real : (0 : ℝ) < (den2 : ℝ) := Int.cast_pos.mpr hden2_pos
  set zetaInt := (etaInt * (2 : ℤ) ^ (s - 1)) / den2
  have hzeta_err : |zetaReal s - (zetaInt : ℝ) / D| ≤
      2 * (1 / (cvzDenom80Lit : ℝ) + 81 / (D : ℝ)) + 1 / (D : ℝ) := by
    have hzeta_eq : zetaReal s = (etaReal s * (2 : ℝ) ^ (s - 1)) / (den2 : ℝ) := by
      have hmul := one_sub_two_inv_mul_zetaReal hs2
      have hpow2 : (2 : ℝ) ^ (s - 1) ≠ 0 := by positivity
      have hden_eq : (1 - ((2 : ℝ) ^ (s - 1))⁻¹) * (2 : ℝ) ^ (s - 1) = (den2 : ℝ) := by
        simp only [den2, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
        rw [sub_mul, inv_mul_cancel₀ hpow2, one_mul]
      have hden_ne : (den2 : ℝ) ≠ 0 := hden2_real.ne'
      rw [← hmul, ← hden_eq]
      rw [show (1 - ((2 : ℝ) ^ (s - 1))⁻¹) * zetaReal s * (2 : ℝ) ^ (s - 1) =
          zetaReal s * ((1 - ((2 : ℝ) ^ (s - 1))⁻¹) * (2 : ℝ) ^ (s - 1)) by ring, hden_eq]
      field_simp [hden_ne]
    have h1 : |zetaReal s - ((etaInt * (2 : ℤ) ^ (s - 1) : ℤ) : ℝ) / ((den2 : ℝ) * D)| ≤
        2 * (1 / (cvzDenom80Lit : ℝ) + 81 / (D : ℝ)) := by
      rw [hzeta_eq, show (etaReal s * (2 : ℝ) ^ (s - 1)) / (den2 : ℝ) -
          ((etaInt * (2 : ℤ) ^ (s - 1) : ℤ) : ℝ) / ((den2 : ℝ) * D) =
          (etaReal s - (etaInt : ℝ) / D) * ((2 : ℝ) ^ (s - 1) / (den2 : ℝ)) by
          push_cast; field_simp,
        abs_mul]
      have hfac : |(2 : ℝ) ^ (s - 1) / (den2 : ℝ)| ≤ 2 := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hden2_real]
        have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by exact_mod_cast h2pow
        simp only [den2, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one]; linarith
      calc |etaReal s - (etaInt : ℝ) / D| * |(2 : ℝ) ^ (s - 1) / (den2 : ℝ)|
          ≤ (1 / (cvzDenom80Lit : ℝ) + 81 / (D : ℝ)) * 2 :=
            mul_le_mul heta_err hfac (abs_nonneg _) (by positivity)
        _ = 2 * (1 / (cvzDenom80Lit : ℝ) + 81 / (D : ℝ)) := by ring
    have h2 : |((etaInt * (2 : ℤ) ^ (s - 1) : ℤ) : ℝ) / ((den2 : ℝ) * D) - (zetaInt : ℝ) / D| ≤
        1 / (D : ℝ) := by
      rw [show ((etaInt * (2 : ℤ) ^ (s - 1) : ℤ) : ℝ) / ((den2 : ℝ) * D) - (zetaInt : ℝ) / D =
          (((etaInt * (2 : ℤ) ^ (s - 1) : ℤ) : ℝ) / (den2 : ℝ) - ((zetaInt : ℤ) : ℝ)) / D by
          field_simp,
        abs_div, abs_of_pos hD_pos]
      exact div_le_div_of_nonneg_right
        (abs_div_sub_intCast_ediv_le (etaInt * (2 : ℤ) ^ (s - 1)) den2 hden2_pos) hD_pos.le
    have htri := abs_add_le
      (zetaReal s - ((etaInt * (2 : ℤ) ^ (s - 1) : ℤ) : ℝ) / ((den2 : ℝ) * D))
      (((etaInt * (2 : ℤ) ^ (s - 1) : ℤ) : ℝ) / ((den2 : ℝ) * D) - (zetaInt : ℝ) / D)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hzetaInt_nonneg : 0 ≤ zetaInt := by
    have hnum_le : 2 * (1 / (cvzDenom80Lit : ℝ) + 81 / (D : ℝ)) + 1 / (D : ℝ) < 1 := by
      have : (10 ^ 60 : ℝ) ≤ (cvzDenom80Lit : ℝ) := by
        exact_mod_cast (by decide : 10 ^ 60 ≤ cvzDenom80Lit)
      have h1 : 1 / (cvzDenom80Lit : ℝ) ≤ 1 / (10 ^ 60 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) this
      rw [hD_r] at *; linarith
    have hz1 := one_le_zetaReal hs2
    have hab := (abs_le.mp hzeta_err).2
    have hpos_r : (0 : ℝ) < (zetaInt : ℝ) / D := by linarith
    by_contra hlt
    push Not at hlt
    have hnonpos : (zetaInt : ℝ) / D ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hlt.le) hD_pos.le
    linarith
  have hzeta_le2 : zetaReal s ≤ 2 := by
    have hz_split : zetaReal s = 1 + ∑' n : ℕ, ((n + 2 : ℝ) ^ s)⁻¹ := by
      rw [zetaReal_def, (summable_zetaReal hs2).tsum_eq_zero_add]
      simp only [CharP.cast_eq_zero, zero_add, one_pow, inv_one]
      congr 1; refine tsum_congr fun n ↦ ?_; push_cast; ring_nf
    have htail := tsum_nat_add_inv_pow_le (M := 2) (s := s) le_rfl hs2
    have hsr : (1 : ℝ) ≤ (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    have htail1 : ∑' n : ℕ, ((n + 2 : ℝ) ^ s)⁻¹ ≤ 1 := by
      calc ∑' n : ℕ, ((n + 2 : ℝ) ^ s)⁻¹
          ≤ 1 / ((s - 1 : ℝ) * (2 - 1 : ℝ) ^ (s - 1)) := htail
        _ = 1 / ((s : ℝ) - 1) := by norm_num
        _ ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one hsr
        _ = 1 := by norm_num
    linarith
  have hzeta_bd : |(zetaInt : ℝ) / D| ≤ 3 := by
    have hnum_le : 2 * (1 / (cvzDenom80Lit : ℝ) + 81 / (D : ℝ)) + 1 / (D : ℝ) < 1 := by
      have : (10 ^ 60 : ℝ) ≤ (cvzDenom80Lit : ℝ) := by
        exact_mod_cast (by decide : 10 ^ 60 ≤ cvzDenom80Lit)
      have h1 : 1 / (cvzDenom80Lit : ℝ) ≤ 1 / (10 ^ 60 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) this
      rw [hD_r] at *; linarith
    have hab1 := (abs_le.mp hzeta_err).1
    have h0 : 0 ≤ (zetaInt : ℝ) / D := div_nonneg (by exact_mod_cast hzetaInt_nonneg) hD_pos.le
    rw [abs_of_nonneg h0]
    linarith
  set prefReal := (primes200.map (fun p : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ s)).prod
  set prefInt := prodEulerPrefixZ D s primes200
  obtain ⟨_, hpref_err⟩ := prodEulerPrefixAux_bound (by rw [hD_val]; norm_num : 0 < D) s
    primes200 1 D 0 (fun p hp ↦ ((primes200_mem_iff p).mp hp).1.two_le)
    (by rw [hD_val]; norm_num) (by rw [div_self hD_pos.ne', sub_self, abs_zero])
  change |1 * prefReal - (prefInt : ℝ) / D| ≤ 0 + (primes200.length : ℝ) / D at hpref_err
  rw [one_mul, zero_add] at hpref_err
  have hpref_bd : |prefReal| ≤ 1 := by
    have hfac : ∀ p ∈ primes200, 0 ≤ 1 - (p : ℝ)⁻¹ ^ s ∧ 1 - (p : ℝ)⁻¹ ^ s ≤ 1 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast ((primes200_mem_iff p).mp hp).1.two_le
      have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ s := by positivity
      have h1 : (p : ℝ)⁻¹ ^ s ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
      exact ⟨by linarith, by linarith⟩
    have hlist : ∀ l : List ℕ, (∀ p ∈ l, 0 ≤ 1 - (p : ℝ)⁻¹ ^ s ∧ 1 - (p : ℝ)⁻¹ ^ s ≤ 1) →
        0 ≤ (l.map (fun p : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ s)).prod ∧
          (l.map (fun p : ℕ ↦ 1 - (p : ℝ)⁻¹ ^ s)).prod ≤ 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        obtain ⟨ha0, ha1⟩ := hl a List.mem_cons_self
        obtain ⟨ht0, ht1⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.prod_cons]
        exact ⟨mul_nonneg ha0 ht0,
          (mul_le_mul_of_nonneg_right ha1 ht0).trans (by simpa using ht1)⟩
    obtain ⟨hp0, hp1⟩ := hlist primes200 hfac
    rw [abs_of_nonneg hp0]
    exact hp1
  set ztInt := fpMul D zetaInt prefInt
  have hzt_err := abs_fpMul_sub_le (by rw [hD_val]; norm_num : 0 < D)
    hzeta_err hpref_err hzeta_bd hpref_bd
  have hzt_eq : zetaTail200 s = zetaReal s * prefReal := rfl
  rw [← hzt_eq] at hzt_err
  have hzt_num : |zetaTail200 s - (ztInt : ℝ) / D| ≤ (10 ^ 60 : ℝ)⁻¹ := by
    have hd80_ge : (8 * 10 ^ 60 : ℝ) ≤ (cvzDenom80Lit : ℝ) := by
      exact_mod_cast (by decide : 8 * 10 ^ 60 ≤ cvzDenom80Lit)
    have h1 : 1 / (cvzDenom80Lit : ℝ) ≤ 1 / (8 * 10 ^ 60 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hd80_ge
    have hlen : (primes200.length : ℝ) = 46 := by
      exact_mod_cast (by decide : primes200.length = 46)
    dsimp only [ztInt] at hzt_err ⊢
    rw [hlen, hD_r] at hzt_err
    rw [hD_r]
    norm_num at h1 hzt_err ⊢
    linarith
  obtain ⟨_, _, hx0, hx_le⟩ := zetaTail200_bounds hs2
  set x := zetaTail200 s - 1
  set u := ztInt - D
  have hu_err : |x - (u : ℝ) / D| ≤ (10 ^ 60 : ℝ)⁻¹ := by
    have hu_eq : x - (u : ℝ) / D = zetaTail200 s - (ztInt : ℝ) / D := by
      simp only [x, u, Int.cast_sub]
      field_simp
      ring
    rwa [hu_eq]
  have hx50 : |x| ≤ 1 / 50 := by rw [abs_of_nonneg hx0]; exact hx_le
  have hx_bd : |x| ≤ 1 / 2 := by linarith
  have hu_bd : |(u : ℝ) / D| ≤ 1 / 2 := by
    have hdiff : |(u : ℝ) / D - x| ≤ (10 ^ 60 : ℝ)⁻¹ := by rwa [abs_sub_comm]
    have htri := abs_add_le ((u : ℝ) / D - x) x
    rw [sub_add_cancel] at htri
    linarith
  let C : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (-1 : ℝ) ^ (m - 1) / (m : ℝ)
  have hc_err : ∀ k : ℕ, |(log1pCoeffZ D k : ℝ) / D - C k| ≤ 1 / D := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · have h0 : log1pCoeffZ D 0 = 0 := rfl
      rw [h0]
      simp only [C, ↓reduceIte, Int.cast_zero, zero_div, sub_zero, abs_zero]
      positivity
    · have hk_pos : 0 < (k : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hk_eq : log1pCoeffZ D k = ((-1 : ℤ) ^ (k - 1) * D) / (k : ℤ) := by
        change (if k = 0 then 0 else ((-1 : ℤ) ^ (k - 1) * D) / (k : ℤ)) = _
        exact ite_eq_right hk
      have heq : (log1pCoeffZ D k : ℝ) / D - C k =
          (((((-1 : ℤ) ^ (k - 1) * D) / (k : ℤ) : ℤ) : ℝ) -
            (((-1 : ℤ) ^ (k - 1) * D : ℤ) : ℝ) / (k : ℤ)) / D := by
        rw [hk_eq]
        simp only [C, hk, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_natCast]
        field_simp
      rw [heq, abs_div, abs_of_pos hD_pos, abs_sub_comm]
      exact div_le_div_of_nonneg_right
        (abs_div_sub_intCast_ediv_le ((-1 : ℤ) ^ (k - 1) * D) k hk_pos) hD_pos.le
  have hC_bd : ∀ k : ℕ, |C k| ≤ 1 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [C]
    · simp only [C, hk, ↓reduceIte, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk))
        (Nat.cast_nonneg k)
  have hpoly_err := abs_fpPoly_sub_le hD4 hc_err hC_bd (by positivity) hu_err hx_bd hu_bd 33
  have hlog_series : |Real.log (zetaTail200 s) - ∑ k ∈ Finset.range 33, C k * x ^ k| ≤
      2 * (1 / 50 : ℝ) ^ 33 := by
    have hlog_rem := Real.abs_log_sub_add_sum_range_le
      (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; linarith) 32
    have h1x : 1 - (-x) = zetaTail200 s := by simp [x]
    have hsum_eq : ∑ i ∈ Finset.range 32, (-x) ^ (i + 1) / (i + 1 : ℝ) =
        -∑ k ∈ Finset.range 33, C k * x ^ k := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [show C 0 = 0 from rfl, zero_mul, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show (-x) ^ (i + 1) = (-1 : ℝ) ^ (i + 1) * x ^ (i + 1) by ring, pow_succ']
      ring
    rw [h1x, hsum_eq, neg_add_eq_sub, abs_neg, abs_of_nonneg hx0] at hlog_rem
    have h150 : (1 : ℝ) / 2 ≤ 1 - x := by linarith
    calc |Real.log (zetaTail200 s) - ∑ k ∈ Finset.range 33, C k * x ^ k|
        ≤ x ^ 33 / (1 - x) := hlog_rem
      _ ≤ (1 / 50 : ℝ) ^ 33 / (1 / 2) := by
          gcongr
      _ = 2 * (1 / 50 : ℝ) ^ 33 := by ring
  have hlz_entry : lzTable32Lit[s]?.getD 0 = fpPoly D (log1pCoeffZ D) u 33 := by
    rw [lzTable32_getElem? s hs32]
    change (if s < 2 then 0 else _) = _
    rw [ite_eq_right (by omega : ¬ s < 2)]
  rw [hlz_entry]
  have htri := abs_add_le (Real.log (zetaTail200 s) - ∑ k ∈ Finset.range 33, C k * x ^ k)
    (∑ k ∈ Finset.range 33, C k * x ^ k - (fpPoly D (log1pCoeffZ D) u 33 : ℝ) / D)
  rw [abs_sub_comm (∑ k ∈ Finset.range 33, C k * x ^ k) _] at htri
  rw [hD_r] at hpoly_err htri ⊢
  norm_num at hlog_series hpoly_err htri ⊢
  linarith

lemma pzTable32_approx {s : ℕ} (hs2 : 2 ≤ s) (hs32 : s ≤ 32) :
    |primeZetaTail 200 s - (pzTable32Lit[s]?.getD 0 : ℝ) / scaleD| ≤
      (7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹ := by
  have hD_val : scaleD = (10 : ℤ) ^ 65 := rfl
  have hD_pos : (0 : ℝ) < (scaleD : ℝ) := by rw [hD_val]; norm_num
  set D := scaleD
  have hD_r : (D : ℝ) = (10 : ℝ) ^ 65 := by exact_mod_cast hD_val
  have hlog_approx : ∀ t : ℕ, 2 ≤ t → t ≤ 32 →
      |Real.log (zetaTail200 t) -
        ∑ k ∈ Finset.Icc 1 (32 / t), (1 / (k : ℝ)) * primeZetaTail 200 (k * t)| ≤
        2 * primeZetaTail 200 33 := by
    intro t ht2 ht32
    set K := 32 / t
    obtain ⟨_, hlog_eq⟩ := zetaTail200_log_eq ht2
    rw [hlog_eq]
    have hsum_log : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
        -Real.log (1 - (q : ℝ)⁻¹ ^ t)) := by
      simpa [sub_eq_add_neg] using
        (Real.summable_log_one_add_of_summable (summable_primeZetaTail ht2).neg).neg
    have hterm_sum : ∀ i ∈ Finset.range K,
        Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
          ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ)) := by
      intro i _
      have hkt : 2 ≤ (i + 1) * t := by nlinarith
      have heq : (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
          ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ)) =
          fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
            (1 / (i + 1 : ℝ)) * (q : ℝ)⁻¹ ^ ((i + 1) * t) := by
        ext q; rw [← pow_mul]; ring
      rw [heq]
      exact (summable_primeZetaTail hkt).mul_left _
    have hsum_fin : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
        ∑ i ∈ Finset.range K, ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ)) :=
      summable_sum hterm_sum
    have hswap : (∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
        ∑ i ∈ Finset.range K, ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ)) =
        ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * primeZetaTail 200 (k * t) := by
      rw [Summable.tsum_finsetSum hterm_sum]
      have hbij : ∑ i ∈ Finset.range K,
          ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ) =
          ∑ k ∈ Finset.Icc 1 K,
            ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, ((q : ℝ)⁻¹ ^ t) ^ k / (k : ℝ) := by
        refine Finset.sum_bij (fun i _ ↦ i + 1)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
          (fun a _ b _ hab ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
            by have := Finset.mem_Icc.mp hk; omega⟩)
          (fun i _ ↦ by simp)
      rw [hbij]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfn :
          (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦ ((q : ℝ)⁻¹ ^ t) ^ k / (k : ℝ)) =
            fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
              (1 / (k : ℝ)) * (q : ℝ)⁻¹ ^ (k * t) := by
        ext q; rw [← pow_mul, mul_comm t k]; ring
      rw [hfn, tsum_mul_left, primeZetaTail_def]
    rw [← hswap, ← hsum_log.tsum_sub hsum_fin]
    have hterm : ∀ q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
        |-Real.log (1 - (q : ℝ)⁻¹ ^ t) -
          ∑ i ∈ Finset.range K, ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ)| ≤
          2 * (q : ℝ)⁻¹ ^ 33 := by
      intro q
      have hq200 : (200 : ℝ) ≤ (q : ℝ) := by exact_mod_cast q.2
      set y := (q : ℝ)⁻¹ ^ t
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 / 2 := by
        calc y ≤ (q : ℝ)⁻¹ ^ 2 :=
              pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) ht2
          _ ≤ (200 : ℝ)⁻¹ ^ 2 := by gcongr
          _ ≤ 1 / 2 := by norm_num
      have habs := abs_log_one_sub_add_sum_le hy0 hy1 K
      have hkt33 : 33 ≤ (K + 1) * t := by
        have hlt : 32 < t * (32 / t + 1) := Nat.lt_mul_div_succ 32 (by omega)
        rw [Nat.mul_comm] at hlt
        exact hlt
      have hpow : y ^ (K + 1) ≤ (q : ℝ)⁻¹ ^ 33 := by
        rw [← pow_mul, mul_comm t (K + 1)]
        exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hkt33
      linarith
    have hsum_abs : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
        |-Real.log (1 - (q : ℝ)⁻¹ ^ t) -
          ∑ i ∈ Finset.range K, ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ)|) :=
      (hsum_log.sub hsum_fin).abs
    calc |∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
            (-Real.log (1 - (q : ℝ)⁻¹ ^ t) -
              ∑ i ∈ Finset.range K, ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ))|
        ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)},
            |-Real.log (1 - (q : ℝ)⁻¹ ^ t) -
              ∑ i ∈ Finset.range K, ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ)| := by
          have hnorm_sum : Summable (fun q : {q : Nat.Primes // 200 ≤ (q : ℕ)} ↦
              ‖-Real.log (1 - (q : ℝ)⁻¹ ^ t) -
                ∑ i ∈ Finset.range K, ((q : ℝ)⁻¹ ^ t) ^ (i + 1) / (i + 1 : ℝ)‖) := by
            simp_rw [Real.norm_eq_abs]
            exact hsum_abs
          have hle := norm_tsum_le_tsum_norm hnorm_sum
          simp_rw [Real.norm_eq_abs] at hle
          exact hle
      _ ≤ ∑' q : {q : Nat.Primes // 200 ≤ (q : ℕ)}, 2 * (q : ℝ)⁻¹ ^ 33 :=
          hsum_abs.tsum_le_tsum hterm ((summable_primeZetaTail (by omega : 2 ≤ 33)).mul_left 2)
      _ = 2 * primeZetaTail 200 33 := by rw [tsum_mul_left, primeZetaTail_def]
  have hmob_id : ∑ m ∈ Finset.Icc 1 (32 / s),
      ((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
        (∑ k ∈ Finset.Icc 1 (32 / (m * s)), (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) =
      primeZetaTail 200 s := by
    have hpull : ∑ m ∈ Finset.Icc 1 (32 / s),
        ((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
          (∑ k ∈ Finset.Icc 1 (32 / (m * s)), (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) =
        ∑ m ∈ Finset.Icc 1 (32 / s), ∑ k ∈ Finset.Icc 1 (32 / (m * s)),
          ((ArithmeticFunction.moebius m : ℝ) / ((m * k : ℕ) : ℝ)) *
            primeZetaTail 200 ((m * k) * s) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show k * (m * s) = (m * k) * s by ring]
      push_cast; ring
    rw [hpull]
    have hsig : (∑ m ∈ Finset.Icc 1 (32 / s), ∑ k ∈ Finset.Icc 1 (32 / (m * s)),
        ((ArithmeticFunction.moebius m : ℝ) / ((m * k : ℕ) : ℝ)) *
          primeZetaTail 200 ((m * k) * s)) =
        ∑ p ∈ (Finset.Icc 1 (32 / s)).sigma (fun m ↦ Finset.Icc 1 (32 / (m * s))),
          ((ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) *
            primeZetaTail 200 ((p.1 * p.2) * s) :=
      Finset.sum_sigma' (Finset.Icc 1 (32 / s)) (fun m ↦ Finset.Icc 1 (32 / (m * s)))
        fun m k ↦ ((ArithmeticFunction.moebius m : ℝ) / ((m * k : ℕ) : ℝ)) *
          primeZetaTail 200 ((m * k) * s)
    rw [hsig]
    have hbij : ∑ p ∈ (Finset.Icc 1 (32 / s)).sigma (fun m ↦ Finset.Icc 1 (32 / (m * s))),
        ((ArithmeticFunction.moebius p.1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) *
          primeZetaTail 200 ((p.1 * p.2) * s) =
        ∑ q ∈ (Finset.Icc 1 (32 / s)).sigma (fun n ↦ n.divisors),
          ((ArithmeticFunction.moebius q.2 : ℝ) / (q.1 : ℝ)) *
            primeZetaTail 200 (q.1 * s) := by
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨m, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨hm1, _⟩, ⟨hk1, hk2⟩⟩
        have hmk1 : 1 ≤ m * k := Nat.mul_pos hm1 hk1
        have hmks : (m * k) * s ≤ 32 := by
          have := Nat.le_div_iff_mul_le (by positivity : 0 < m * s) |>.mp hk2
          nlinarith
        have hmk_le : m * k ≤ 32 / s := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr hmks
        exact ⟨⟨hmk1, hmk_le⟩, Nat.mem_divisors.mpr ⟨⟨k, rfl⟩, by omega⟩⟩
      · rintro ⟨m1, k1⟩ hp1 ⟨m2, k2⟩ hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp1 hp2
        have hm_eq : m1 = m2 := congrArg Sigma.snd heq
        subst hm_eq
        have hmul_eq : m1 * k1 = m1 * k2 := congrArg Sigma.fst heq
        have hk_eq : k1 = k2 := Nat.eq_of_mul_eq_mul_left hp1.1.1 hmul_eq
        subst hk_eq; rfl
      · rintro ⟨n, d⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
        rcases hq with ⟨⟨hn1, hn2⟩, ⟨hdvd, _⟩⟩
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdvd, by omega⟩)
        set k := n / d
        have hdk : d * k = n := Nat.mul_div_cancel' hdvd
        have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd1
        have hk2 : k ≤ 32 / (d * s) := by
          refine (Nat.le_div_iff_mul_le (by positivity : 0 < d * s)).mpr ?_
          have hns : n * s ≤ 32 := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mp hn2
          calc k * (d * s) = (d * k) * s := by ring
            _ = n * s := by rw [hdk]
            _ ≤ 32 := hns
        refine ⟨⟨d, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, ?_⟩,
          Finset.mem_Icc.mpr ⟨hk1, hk2⟩⟩, Sigma.ext hdk (by simp)⟩
        exact le_trans (Nat.le_mul_of_pos_right d hk1) (hdk ▸ hn2)
      · rintro ⟨m, k⟩ _; simp
    rw [hbij, ← Finset.sum_sigma' (Finset.Icc 1 (32 / s)) (fun n ↦ n.divisors)
      (fun n d ↦ ((ArithmeticFunction.moebius d : ℝ) / (n : ℝ)) * primeZetaTail 200 (n * s))]
    have hdiv_sum : ∀ n ∈ Finset.Icc 1 (32 / s),
        (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℝ) / (n : ℝ)) *
          primeZetaTail 200 (n * s)) =
        if n = 1 then primeZetaTail 200 s else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [← Finset.sum_mul, ← Finset.sum_div]
      have hmob_z : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
        have h1 : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d =
            (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n :=
          (ArithmeticFunction.coe_mul_zeta_apply).symm
        rw [h1, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      have hmob_r : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
          if n = 1 then 1 else 0 := by exact_mod_cast hmob_z
      rw [hmob_r]
      split_ifs with h
      · subst h; simp
      · simp
    rw [Finset.sum_congr rfl hdiv_sum]
    have h1_mem : 1 ∈ Finset.Icc 1 (32 / s) :=
      Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by omega)⟩
    rw [Finset.sum_eq_single 1 (fun n _ hn ↦ ite_eq_right hn) (fun h ↦ absurd h1_mem h),
      ite_eq_left rfl]
  have hpz_entry : pzTable32Lit[s]?.getD 0 = primeZetaTailFromTableZ 32 s lzTable32Lit := by
    rw [pzTable32_getElem? s hs32]
    change (if s < 2 then 0 else primeZetaTailFromTableZ 32 s lzTable32Lit) = _
    exact ite_eq_right (by omega : ¬ s < 2)
  rw [hpz_entry, show primeZetaTailFromTableZ 32 s lzTable32Lit = sumInt (fun m ↦
      if m = 0 then 0 else (moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ))
      (32 / s + 1) from rfl,
    sumInt_eq, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero]
  have hsum_icc : ∑ x ∈ Finset.range (32 / s),
      ((moebiusNat (x + 1) * (lzTable32Lit[(x + 1) * s]?.getD 0)) / ((x + 1 : ℕ) : ℤ) : ℤ) =
      ∑ m ∈ Finset.Icc 1 (32 / s),
        ((moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ) : ℤ) := by
    refine Finset.sum_bij (fun x _ ↦ x + 1)
      (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
      (fun a _ b _ hab ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
        by have := Finset.mem_Icc.mp hm; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_icc, ← hmob_id]
  push_cast
  rw [Finset.sum_div]
  have hterm_diff : ∀ m ∈ Finset.Icc 1 (32 / s),
      |((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
          (∑ k ∈ Finset.Icc 1 (32 / (m * s)), (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) -
        (((moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ) : ℤ) : ℝ) / D| ≤
        2 * primeZetaTail 200 33 + 2 * (10 ^ 56 : ℝ)⁻¹ + 1 / D := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ 32 / s := (Finset.mem_Icc.mp hm).2
    have hms_ge : 2 ≤ m * s := by nlinarith
    have hms_le : m * s ≤ 32 :=
      le_trans (Nat.mul_le_mul_right s hm_le) (Nat.div_mul_le_self 32 s)
    have h1 := hlog_approx (m * s) hms_ge hms_le
    have h2 := lzTable32_approx hms_ge hms_le
    have hmob_abs : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
      by_cases hsf : Squarefree m
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmob_m_le : |(ArithmeticFunction.moebius m : ℝ) / (m : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hm_pos]
      exact div_le_one_of_le₀ (le_trans hmob_abs (by exact_mod_cast hm1)) hm_pos.le
    have ha : |((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
        ((∑ k ∈ Finset.Icc 1 (32 / (m * s)), (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) -
          (lzTable32Lit[m * s]?.getD 0 : ℝ) / D)| ≤
        2 * primeZetaTail 200 33 + 2 * (10 ^ 56 : ℝ)⁻¹ := by
      rw [abs_mul]
      have hdiff_s : |(∑ k ∈ Finset.Icc 1 (32 / (m * s)),
            (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) -
            (lzTable32Lit[m * s]?.getD 0 : ℝ) / D| ≤
          2 * primeZetaTail 200 33 + 2 * (10 ^ 56 : ℝ)⁻¹ := by
        have htri := abs_add_le
          ((∑ k ∈ Finset.Icc 1 (32 / (m * s)),
            (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) - Real.log (zetaTail200 (m * s)))
          (Real.log (zetaTail200 (m * s)) - (lzTable32Lit[m * s]?.getD 0 : ℝ) / D)
        rw [abs_sub_comm _ (Real.log (zetaTail200 (m * s))), sub_add_sub_cancel] at htri
        linarith
      exact (mul_le_of_le_one_left (abs_nonneg _) hmob_m_le).trans hdiff_s
    have hb : |((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
          ((lzTable32Lit[m * s]?.getD 0 : ℝ) / D) -
        (((moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ) : ℤ) : ℝ) / D| ≤ 1 / D := by
      rw [moebiusNat_eq]
      set num : ℤ := ArithmeticFunction.moebius m * (lzTable32Lit[m * s]?.getD 0)
      have heq : ((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
          ((lzTable32Lit[m * s]?.getD 0 : ℝ) / D) -
          ((num / (m : ℤ) : ℤ) : ℝ) / D =
          ((num : ℝ) / (m : ℤ) - ((num / (m : ℤ) : ℤ) : ℝ)) / D := by
        simp only [num, Int.cast_mul, Int.cast_natCast]; field_simp
      rw [heq, abs_div, abs_of_pos hD_pos]
      exact div_le_div_of_nonneg_right
        (abs_div_sub_intCast_ediv_le num (m : ℤ) (Int.natCast_pos.mpr (by omega))) hD_pos.le
    have heq_sub :
        ((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
            (∑ k ∈ Finset.Icc 1 (32 / (m * s)), (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) -
          (((moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ) : ℤ) : ℝ) / D =
        ((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
            ((∑ k ∈ Finset.Icc 1 (32 / (m * s)),
                (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) -
              (lzTable32Lit[m * s]?.getD 0 : ℝ) / D) +
          (((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
              ((lzTable32Lit[m * s]?.getD 0 : ℝ) / D) -
            (((moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ) : ℤ) : ℝ) / D) := by
      ring
    rw [heq_sub]
    exact (abs_add_le _ _).trans (by linarith [ha, hb])
  calc |∑ m ∈ Finset.Icc 1 (32 / s),
          ((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
            (∑ k ∈ Finset.Icc 1 (32 / (m * s)), (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) -
        ∑ m ∈ Finset.Icc 1 (32 / s),
          (((moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ) : ℤ) : ℝ) / D|
      = |∑ m ∈ Finset.Icc 1 (32 / s),
          (((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
            (∑ k ∈ Finset.Icc 1 (32 / (m * s)), (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) -
          (((moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ) : ℤ) : ℝ) / D)| := by
        rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ m ∈ Finset.Icc 1 (32 / s),
          |((ArithmeticFunction.moebius m : ℝ) / (m : ℝ)) *
            (∑ k ∈ Finset.Icc 1 (32 / (m * s)), (1 / (k : ℝ)) * primeZetaTail 200 (k * (m * s))) -
          (((moebiusNat m * (lzTable32Lit[m * s]?.getD 0)) / (m : ℤ) : ℤ) : ℝ) / D| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 (32 / s), (2 * primeZetaTail 200 33 + 2 * (10 ^ 56 : ℝ)⁻¹ + 1 / D) :=
        Finset.sum_le_sum hterm_diff
    _ = ((32 / s : ℕ) : ℝ) * (2 * primeZetaTail 200 33 + 2 * (10 ^ 56 : ℝ)⁻¹ + 1 / D) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ 16 * (2 * (1 / ((33 - 1 : ℝ) * (200 : ℝ) ^ (33 - 1))) + 2 * (10 ^ 56 : ℝ)⁻¹ + 1 / D) := by
        have h32s : ((32 / s : ℕ) : ℝ) ≤ 16 := by
          exact_mod_cast (Nat.div_le_div_left hs2 (by omega))
        have hpz33 : primeZetaTail 200 33 ≤ 1 / ((33 - 1 : ℝ) * (200 : ℝ) ^ (33 - 1)) := by
          simpa using primeZetaTail_200_le (by omega : 2 ≤ 33)
        have hpz0 : 0 ≤ primeZetaTail 200 33 := tsum_nonneg fun _ ↦ by positivity
        have hpos_rhs : 0 ≤ 2 * primeZetaTail 200 33 + 2 * (10 ^ 56 : ℝ)⁻¹ + 1 / D := by
          positivity
        exact mul_le_mul h32s (by linarith) hpos_rhs (by norm_num)
    _ ≤ (7 / 2 : ℝ) * (10 ^ 55 : ℝ)⁻¹ := by
        rw [hD_r]
        norm_num

end

end Papers.arxiv_2610_07214.NumericsCVZ
