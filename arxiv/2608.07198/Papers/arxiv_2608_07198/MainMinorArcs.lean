module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2608_07198.DivisorTools
public import Papers.arxiv_2608_07198.DyadicEstimates
public import Papers.arxiv_2608_07198.FractionalDivisor

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2608_07198.HeathBrownIdentity

/-!
# Common Multilinear Estimate, Main Minor-Arc Theorems, and Möbius Bound

Formalizes Sections 4.1, 4.4, and 4.5 and Section 1.2 (`thm:main`, `cor:minor`, `thm:mu`) of
Nicolas Robles, "Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).
-/
public section
namespace Papers.arxiv_2608_07198
open Finset ArithmeticFunction
local notation "e(" t ")" => CircleMethod.stdExp t
local notation "ζℂ" => (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
local notation "dI" => dyadicInterval
local notation "dP" => dyadicParam
local notation "lg" => Real.log
local notation "rt" => Real.sqrt
private noncomputable abbrev mB (x : ℝ) (q : ℕ) : ℝ :=
  x / rt (q : ℝ) + x ^ ((4 : ℝ) / 5) + rt (x * (q : ℝ))
private noncomputable abbrev dR (f : ArithmeticFunction ℂ) (k : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n ∈ dI k then f n else 0, by
    simp [show 0 ∉ dI k from fun h ↦ by have := mem_dyadicInterval_pos h; omega]⟩
private lemma one_lt_lg {x : ℝ} (hx : 3 ≤ x) : 1 < lg x := (Real.log_exp 1).symm.trans_lt
  (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
private lemma lg2x_le {x : ℝ} (hx : 3 ≤ x) : lg (2 * x) ≤ 2 * lg x := by
  have := one_lt_lg hx; rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_two_lt_d9]
private lemma arith_sum_apply {ι : Type*} (s : Finset ι) (g : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ s, g i) n = ∑ i ∈ s, g i n := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert _ _ hat ih => simp [sum_insert hat, ih]
private lemma rpow_split {x a b : ℝ} (hx : 0 < x) (hab : a + b = 1) : x ^ a * x ^ b = x := by
  rw [← Real.rpow_add hx, hab, Real.rpow_one]
private lemma prod_dP_nn {ι : Type*} (T : Finset ι) (κ : ι → ℕ) : 0 ≤ ∏ i ∈ T, dP (κ i) :=
  prod_nonneg fun i _ ↦ (dyadicParam_pos (κ i)).le
private lemma x45_le_mB {x : ℝ} {q : ℕ} (hx : 0 ≤ x) : x ^ ((4 : ℝ) / 5) ≤ mB x q := by
  dsimp only [mB]; linarith [div_nonneg hx (Real.sqrt_nonneg (q : ℝ)), Real.sqrt_nonneg (x * q)]
private lemma mem_da_pos {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ n.divisorsAntidiagonal) :
    1 ≤ p.1 ∧ 1 ≤ p.2 := by
  rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨h, h0⟩; rw [← h] at h0
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul h0), Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)⟩
/-- Common multilinear exponential sum (`eq:common-sum`). -/
noncomputable def multilinearExpSum (J L : ℕ) (c : ArithmeticFunction ℂ) (x α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (ζℂ ^ J * c ^ L) n * e((n : ℝ) * α)
/-- Definitional equality for `multilinearExpSum`. -/
theorem multilinearExpSum_def (J L : ℕ) (c : ArithmeticFunction ℂ) (x α : ℝ) :
    multilinearExpSum J L c x α = ∑ n ∈ Icc 1 ⌊x⌋₊, (ζℂ ^ J * c ^ L) n * e((n : ℝ) * α) := by rfl
private lemma pow_arith_apply (f : ArithmeticFunction ℂ) (B K : ℕ) {n : ℕ} (hn1 : 1 ≤ n)
    (hf : ∀ m, B < m → m ≤ n → f m = 0) : (f ^ K) n = ∑ t ∈ (Fintype.piFinset fun _ : Fin K ↦
      Icc 1 B).filter (fun t ↦ ∏ i, t i = n), ∏ i : Fin K, f (t i) := by
  induction K generalizing n with
  | zero =>
    rw [pow_zero, show (Fintype.piFinset fun _ : Fin 0 ↦ Icc 1 B) = {Fin.elim0} by
      ext t; simp [funext_iff], filter_singleton]
    rcases eq_or_ne n 1 with rfl | h1 <;> simp [one_apply_ne, Ne.symm, *]
  | succ K ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply, ← sum_subset (filter_subset (·.2 ≤ B) _)
      (fun p hp hn ↦ by
        have ⟨_, _⟩ := mem_da_pos hp; have := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [hf p.2 (Nat.lt_of_not_ge fun h ↦ hn (mem_filter.mpr ⟨hp, h⟩)) (by nlinarith),
          mul_zero]),
      show ∑ p ∈ n.divisorsAntidiagonal.filter (·.2 ≤ B), (f ^ K) p.1 * f p.2 = ∑ q ∈
        (n.divisorsAntidiagonal.filter (·.2 ≤ B)).sigma (fun p ↦ (Fintype.piFinset fun _ : Fin K ↦
          Icc 1 B).filter (fun t' ↦ ∏ i, t' i = p.1)), (∏ i : Fin K, f (q.2 i)) * f q.1.2 by
        rw [sum_sigma]; exact sum_congr rfl fun p hp ↦ by
          have hp' := (mem_filter.mp hp).1; have ⟨h1, _⟩ := mem_da_pos hp'
          have := (Nat.mem_divisorsAntidiagonal.mp hp').1
          rw [ih h1 (fun m h₁ h₂ ↦ hf m h₁ (by nlinarith)), sum_mul]]
    refine sum_nbij' (fun q ↦ Fin.snoc (α := fun _ ↦ ℕ) q.2 q.1.2) (fun t ↦ ⟨(∏ i : Fin K,
      t i.castSucc, t (Fin.last K)), fun i ↦ t i.castSucc⟩) (fun ⟨⟨_, b⟩, t'⟩ hq ↦ by
        have ⟨_, hb1⟩ := mem_da_pos (mem_filter.mp (mem_sigma.mp hq).1).1
        simp only [mem_sigma, Nat.mem_divisorsAntidiagonal, mem_filter, Fintype.mem_piFinset,
          mem_Icc] at hq ⊢; rcases hq with ⟨⟨⟨hab, _⟩, hbB⟩, ht', hprod'⟩
        exact ⟨fun i ↦ Fin.lastCases (by simp [hb1, hbB]) (fun j ↦ by simpa using ht' j) i,
          by rw [Fin.prod_univ_castSucc]; simp [hprod', hab]⟩) (fun t ht ↦ by
        simp only [mem_sigma, Nat.mem_divisorsAntidiagonal, mem_filter, Fintype.mem_piFinset,
          mem_Icc] at ht ⊢
        exact ⟨⟨⟨by rw [← Fin.prod_univ_castSucc]; exact ht.2, by omega⟩, (ht.1 (Fin.last K)).2⟩,
          ⟨fun i ↦ ht.1 i.castSucc, trivial⟩⟩)
      (fun ⟨⟨_, _⟩, _⟩ hq ↦ by simp only [mem_sigma, mem_filter] at hq; ext <;> simp [hq.2.2])
      (fun _ _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i)
      (fun ⟨⟨_, _⟩, _⟩ _ ↦ by rw [Fin.prod_univ_castSucc]; simp)
/-- Tuple expansion of `multilinearExpSum` (`eq:common-sum`). -/
theorem multilinearExpSum_eq_sum_tuples (J L : ℕ) (c : ArithmeticFunction ℂ) {x V : ℝ}
    (hc : ∀ n : ℕ, V < (n : ℝ) → c n = 0) (α : ℝ) : multilinearExpSum J L c x α = ∑ p ∈
      ((Fintype.piFinset (fun _ : Fin J ↦ Icc 1 ⌊x⌋₊)) ×ˢ (Fintype.piFinset (fun _ : Fin L ↦
        Icc 1 ⌊V⌋₊))).filter (fun p ↦ (∏ i : Fin J, p.1 i) * (∏ j : Fin L, p.2 j) ≤ ⌊x⌋₊),
      (∏ j : Fin L, c (p.2 j)) * e((((∏ i : Fin J, p.1 i) * (∏ j : Fin L, p.2 j) : ℕ) : ℝ) * α)
    := by
  let P₁ := Fintype.piFinset fun _ : Fin J ↦ Icc 1 ⌊x⌋₊
  let P₂ := Fintype.piFinset fun _ : Fin L ↦ Icc 1 ⌊V⌋₊
  rw [multilinearExpSum_def, ← sum_fiberwise_of_maps_to (g := fun p : (Fin J → ℕ) × (Fin L → ℕ) ↦
    (∏ i, p.1 i) * (∏ j, p.2 j)) (t := Icc 1 ⌊x⌋₊) (fun p hp ↦ by
      simp only [mem_filter, mem_product, Fintype.mem_piFinset, mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos (Finset.one_le_prod fun i _ ↦ (hp.1.1 i).1)
        (Finset.one_le_prod fun j _ ↦ (hp.1.2 j).1), hp.2⟩)]
  refine sum_congr rfl fun n hn ↦ ?_; rcases mem_Icc.mp hn with ⟨hn1, hnx⟩
  rw [ArithmeticFunction.mul_apply, sum_mul, show ∑ d ∈ n.divisorsAntidiagonal, (ζℂ ^ J) d.1 *
      (c ^ L) d.2 * e((n : ℝ) * α) = ∑ q ∈ n.divisorsAntidiagonal.sigma (fun d ↦ P₁.filter
        (fun s ↦ ∏ i, s i = d.1) ×ˢ P₂.filter (fun r ↦ ∏ j, r j = d.2)), (∏ j, c (q.2.2 j)) *
        e((((∏ i, q.2.1 i) * (∏ j, q.2.2 j) : ℕ) : ℝ) * α) by
      rw [sum_sigma]; exact sum_congr rfl fun d hd ↦ by
        have ⟨hd1, hd2⟩ := mem_da_pos hd; have hprod := (Nat.mem_divisorsAntidiagonal.mp hd).1
        rw [pow_arith_apply ζℂ ⌊x⌋₊ J hd1 (fun m hm1 hm2 ↦ by nlinarith),
          pow_arith_apply c ⌊V⌋₊ L hd2 (fun m hm _ ↦
            hc m ((Nat.lt_floor_add_one V).trans_le (by exact_mod_cast hm))),
          sum_congr rfl fun s hs ↦ prod_eq_one fun i _ ↦ by
            have := (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hs).1 i)).1
            simp [zeta_apply_ne (by omega : s i ≠ 0)],
          sum_mul_sum, sum_mul, sum_congr rfl fun _ _ ↦ sum_mul _ _ _, ← sum_product']
        exact sum_congr rfl fun p hp ↦ by
          simp only [mem_product, mem_filter] at hp; rw [one_mul, hp.1.2, hp.2.2, hprod]]
  refine sum_nbij' (fun q ↦ q.2) (fun p ↦ ⟨(∏ i, p.1 i, ∏ j, p.2 j), p⟩) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq ↦
    by simp only [mem_sigma, Nat.mem_divisorsAntidiagonal, mem_product, mem_filter] at hq ⊢
       exact ⟨⟨⟨hq.2.1.1, hq.2.2.1⟩, by rw [hq.2.1.2, hq.2.2.2, hq.1.1]; exact hnx⟩,
         by rw [hq.2.1.2, hq.2.2.2, hq.1.1]⟩) (fun p hp ↦ by
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal, mem_product, mem_filter] at hp ⊢
      exact ⟨⟨hp.2, by omega⟩, ⟨hp.1.1.1, trivial⟩, ⟨hp.1.1.2, trivial⟩⟩)
    (fun ⟨⟨_, _⟩, _⟩ hq ↦ by
      simp only [mem_sigma, mem_product, mem_filter] at hq; ext <;> simp [hq.2.1.2, hq.2.2.2])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Divisor-function bound $\bigl\|(\prod_{i \in I} f_i)(m)\bigr\| \le \tau_{|I|}(m)$. -/
theorem norm_prod_arith_le_tauFunc {ι : Type*} (I : Finset ι) (f : ι → ArithmeticFunction ℂ)
    (hf : ∀ i ∈ I, ∀ n : ℕ, ‖f i n‖ ≤ 1) (m : ℕ) : ‖(∏ i ∈ I, f i) m‖ ≤ (tauFunc I.card m : ℝ) := by
  classical induction I using Finset.induction_on generalizing m with
  | empty => rw [prod_empty, card_empty, tauFunc_zero]
             rcases eq_or_ne m 1 with rfl | hm <;> simp [one_apply_ne, *]
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, tauFunc_succ, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, Nat.cast_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ by
      have ⟨h1, _⟩ := mem_da_pos hp
      rw [norm_mul, Nat.cast_mul, zeta_apply_ne (by omega : p.1 ≠ 0), Nat.cast_one]
      simpa using mul_le_mul (hf a (mem_insert_self a s) p.1)
        (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) p.2) (norm_nonneg _) zero_le_one)
/-- Divisor-function bound with uniform fold cap $K \ge |I|$. -/
theorem norm_prod_arith_le_tauFunc_of_card_le {ι : Type*} {K : ℕ} (I : Finset ι) (hIK : I.card ≤ K)
    (f : ι → ArithmeticFunction ℂ) (hf : ∀ i ∈ I, ∀ n : ℕ, ‖f i n‖ ≤ 1) (m : ℕ) :
    ‖(∏ i ∈ I, f i) m‖ ≤ (tauFunc K m : ℝ) :=
  (norm_prod_arith_le_tauFunc I f hf m).trans (by exact_mod_cast tauFunc_mono hIK m)
/-- Upper support bound for a Dirichlet convolution product. -/
theorem prod_arith_eq_zero_of_gt {ι : Type*} (I : Finset ι) (f : ι → ArithmeticFunction ℂ)
    (B : ι → ℝ) (hB : ∀ i ∈ I, 0 ≤ B i) (hf : ∀ i ∈ I, ∀ n : ℕ, B i < (n : ℝ) → f i n = 0)
    {m : ℕ} (hm : ∏ i ∈ I, B i < (m : ℝ)) : (∏ i ∈ I, f i) m = 0 := by
  classical induction I using Finset.induction_on generalizing m with
  | empty => rw [prod_empty] at hm ⊢; exact one_apply_ne fun h1 ↦ by subst h1; norm_num at hm
  | insert a s ha ih =>
    rw [prod_insert ha] at hm ⊢; rw [ArithmeticFunction.mul_apply]; exact sum_eq_zero fun p hp ↦ by
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1; by_cases h1 : B a < (p.1 : ℝ)
      · rw [hf a (mem_insert_self a s) p.1 h1, zero_mul]
      · push Not at h1
        rw [ih (fun i hi ↦ hB i (mem_insert_of_mem hi)) (fun i hi ↦ hf i (mem_insert_of_mem hi))
          (by by_contra! hle; have := mul_le_mul h1 hle (Nat.cast_nonneg _)
                (hB a (mem_insert_self a s)); linarith [show (p.1 : ℝ) * p.2 = m by
                  exact_mod_cast hprod]), mul_zero]
/-- Specialization of `prod_arith_eq_zero_of_gt` to factors supported on `dyadicInterval (κ i)`. -/
theorem prod_arith_dyadic_eq_zero_of_gt {ι : Type*} (I : Finset ι) (κ : ι → ℕ)
    (f : ι → ArithmeticFunction ℂ) (hf : ∀ i ∈ I, ∀ n : ℕ, n ∉ dI (κ i) → f i n = 0)
    {m : ℕ} (hm : ∏ i ∈ I, (2 * dP (κ i)) < (m : ℝ)) : (∏ i ∈ I, f i) m = 0 :=
  prod_arith_eq_zero_of_gt I f (fun i ↦ 2 * dP (κ i)) (fun i _ ↦ by
    linarith [dyadicParam_pos (κ i)]) (fun i hi n hn ↦ hf i hi n fun hmem ↦ by
    linarith [(mem_dyadicInterval_bounds hmem).2]) hm
/-- Explicit logarithmic exponent for `prop_common_multilinear`. -/
noncomputable def multilinearLogExp (J L : ℕ) : ℝ :=
  max (typeIMsLogExp (J + L)) (typeIIDivisorLogExp (J + L)) + ((J + L : ℕ) : ℝ)
/-- Definitional equality for `multilinearLogExp`. -/
theorem multilinearLogExp_def (J L : ℕ) : multilinearLogExp J L =
    max (typeIMsLogExp (J + L)) (typeIIDivisorLogExp (J + L)) + ((J + L : ℕ) : ℝ) := by rfl
private lemma multilinearLogExp_mono {J₁ L₁ J₂ L₂ : ℕ} (h : J₁ + L₁ ≤ J₂ + L₂) :
    multilinearLogExp J₁ L₁ ≤ multilinearLogExp J₂ L₂ := by
  simp only [multilinearLogExp_def, typeIMsLogExp_def, typeIIDivisorLogExp_def]
  have hR : ((J₁ + L₁ : ℕ) : ℝ) ≤ ((J₂ + L₂ : ℕ) : ℝ) := by exact_mod_cast h
  exact add_le_add (max_le_max (by nlinarith)
    (max_le_max (pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2) (by linarith))) hR
private lemma prod_arith_dyadic_eq_zero_of_le {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    (κ : ι → ℕ) (f : ι → ArithmeticFunction ℂ) {m : ℕ} (hm : (m : ℝ) ≤ ∏ i ∈ I, dP (κ i)) :
    (∏ i ∈ I, dR (f i) (κ i)) m = 0 := by
  classical induction I using Finset.induction_on generalizing m with
  | empty => exact False.elim (not_nonempty_empty hI)
  | insert a s ha ih =>
    have h0 : ∀ n : ℕ, (n : ℝ) ≤ dP (κ a) → dR (f a) (κ a) n = 0 := fun n hn ↦ by
      change (if n ∈ dI (κ a) then f a n else 0) = 0; rw [ite_eq_right]
      exact fun hmem ↦ by linarith [(mem_dyadicInterval_bounds hmem).1]
    rcases eq_empty_or_nonempty s with rfl | hs
    · simpa [prod_singleton] using h0 m (by simpa [prod_singleton] using hm)
    · rw [prod_insert ha] at hm ⊢; rw [ArithmeticFunction.mul_apply]; exact sum_eq_zero fun p h ↦ by
        have hpr := (Nat.mem_divisorsAntidiagonal.mp h).1; by_cases h1 : (p.1 : ℝ) ≤ dP (κ a)
        · rw [h0 p.1 h1, zero_mul]
        · push Not at h1; rw [ih hs (by
            by_contra! hgt; have := mul_lt_mul'' h1 hgt (dyadicParam_pos (κ a)).le (prod_dP_nn s κ)
            linarith [show (p.1 : ℝ) * p.2 = m by exact_mod_cast hpr]), mul_zero]
private lemma sum_norm_prod_le {ι : Type*} (I : Finset ι) (h : ι → ArithmeticFunction ℂ) {M : ℕ}
    (hM : 1 ≤ M) : ∑ n ∈ Icc 1 M, ‖(∏ i ∈ I, h i) n‖ ≤ ∏ i ∈ I, ∑ m ∈ Icc 1 M, ‖h i m‖ := by
  classical induction I using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, sum_eq_single 1 (fun _ _ hn1 ↦ by simp [one_apply_ne hn1])
      (fun hnot ↦ False.elim (hnot (mem_Icc.mpr ⟨le_rfl, hM⟩)))]; simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sum_nonneg fun _ _ ↦ norm_nonneg _))
    refine ((show ∑ n ∈ Icc 1 M, ‖(h a * ∏ i ∈ s, h i) n‖ ≤ ∑ q ∈ (Icc 1 M).sigma
        (fun n ↦ n.divisorsAntidiagonal), ‖h a q.2.1‖ * ‖(∏ i ∈ s, h i) q.2.2‖ by
      rw [sum_sigma]; exact sum_le_sum fun n _ ↦ by
        rw [ArithmeticFunction.mul_apply]
        exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ by rw [norm_mul]))).trans ?_
    rw [sum_mul_sum, ← sum_product' (s := Icc 1 M) (t := Icc 1 M), ← sum_image (f := fun p : ℕ × ℕ ↦
      ‖h a p.1‖ * ‖(∏ i ∈ s, h i) p.2‖) (g := fun q : Σ _ : ℕ, ℕ × ℕ ↦ q.2)
      fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ by
        simp only [mem_coe, mem_sigma, Nat.mem_divisorsAntidiagonal] at h₁ h₂
        dsimp only at heq; subst heq; cases h₁.2.1.symm.trans h₂.2.1; rfl]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
    rcases mem_image.mp hp with ⟨⟨_, _⟩, hm, rfl⟩; rcases mem_sigma.mp hm with ⟨h1, h2⟩
    have ⟨ha1, ha2⟩ := mem_da_pos h2
    have := (Nat.mem_divisorsAntidiagonal.mp h2).1; have := (mem_Icc.mp h1).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha1, by nlinarith⟩, mem_Icc.mpr ⟨ha2, by nlinarith⟩⟩
private lemma dyadic_reduce_triv {K : ℕ} (f : Fin K → ArithmeticFunction ℂ)
    (hf : ∀ i n, ‖f i n‖ ≤ 1) (κ : Fin K → ℕ) {x : ℝ} (hx : 1 ≤ x) (α : ℝ) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, (∏ i : Fin K, dR (f i) (κ i)) n * e((n : ℝ) * α)‖ ≤
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (∏ i ∈ univ.filter (fun i ↦ κ i ≠ 0), dR (f i) (κ i)) n * e((n : ℝ) * α)‖
    ∧ ‖∑ n ∈ Icc 1 ⌊x⌋₊, (∏ i ∈ univ.filter (fun i ↦ κ i ≠ 0), dR (f i) (κ i)) n * e((n : ℝ) * α)‖ ≤
      ∏ i ∈ univ.filter (fun i ↦ κ i ≠ 0), dP (κ i) := by
  classical let h : Fin K → ArithmeticFunction ℂ := fun i ↦ dR (f i) (κ i)
  let S₁ := univ.filter (fun i : Fin K ↦ κ i ≠ 0); let S₀ := univ.filter (fun i : Fin K ↦ κ i = 0)
  have hS₀ : ∀ T : Finset (Fin K), (∀ i ∈ T, κ i = 0) →
      ∏ i ∈ T, h i = (∏ i ∈ T, f i 1) • (1 : ArithmeticFunction ℂ) := fun T ↦
    Finset.induction_on T (fun _ ↦ by simp) fun a t hat ih hT ↦ by
      have ha0 : h a = f a 1 • (1 : ArithmeticFunction ℂ) := by
        ext n; simp only [h, hT a (mem_insert_self _ _), dR, dyadicInterval_zero, smul_apply,
          smul_eq_mul, mem_singleton]; rcases eq_or_ne n 1 with rfl | h1 <;> simp [one_apply_ne, *]
      rw [prod_insert hat, prod_insert hat, ih fun i hi ↦ hT i (mem_insert_of_mem hi), ha0,
        smul_mul_smul_comm, one_mul]
  refine ⟨?_, ((norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ by
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one])).trans ((sum_norm_prod_le S₁ h
      (Nat.floor_pos.mpr hx)).trans (Finset.prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦
      norm_nonneg _) fun i hi ↦ ?_))⟩
  · have hps : ∏ i : Fin K, h i = (∏ i ∈ S₀, f i 1) • (∏ i ∈ S₁, h i) := by
      rw [show (univ : Finset (Fin K)) = S₀ ∪ S₁ by ext i; simp [S₀, S₁, em],
        prod_union (disjoint_filter.mpr fun _ _ h0 h1 ↦ h1 h0),
        hS₀ S₀ fun i hi ↦ (mem_filter.mp hi).2, smul_mul_assoc, one_mul]
    rw [hps, show ∑ n ∈ Icc 1 ⌊x⌋₊, ((∏ i ∈ S₀, f i 1) • (∏ i ∈ S₁, h i)) n * e((n : ℝ) * α) =
        (∏ i ∈ S₀, f i 1) * ∑ n ∈ Icc 1 ⌊x⌋₊, (∏ i ∈ S₁, h i) n * e((n : ℝ) * α) by
      rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by
        change ((∏ i ∈ S₀, f i 1) * (∏ i ∈ S₁, h i) n) * _ = _; ring, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hf i 1))
  · exact (((show ∑ m ∈ Icc 1 ⌊x⌋₊, ‖h i m‖ ≤ ∑ m ∈ (Icc 1 ⌊x⌋₊).filter (· ∈ dI (κ i)), (1 : ℝ) by
      rw [sum_filter]; exact sum_le_sum fun m _ ↦ by
        change ‖if m ∈ dI (κ i) then f i m else 0‖ ≤ _; split_ifs <;> [exact hf i m; simp]).trans_eq
      (by rw [sum_const, nsmul_eq_mul, mul_one])).trans (Nat.cast_le.mpr (card_le_card fun m hm ↦
      (mem_filter.mp hm).2))).trans_eq (by simp [dyadicInterval_card, dyadicParam_def,
        (mem_filter.mp hi).2])
private lemma sum_conv_dyadicZeta_eq_typeI (A : ArithmeticFunction ℂ) {x R₀ α : ℝ}
    (hAsupp : ∀ m : ℕ, R₀ < (m : ℝ) → A m = 0) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (A * dR ζℂ k₀) n * e((n : ℝ) * α) = ∑ m ∈ Icc 1 ⌊R₀⌋₊, A m *
      ∑ ℓ ∈ Icc (2 ^ (k₀ - 1) + 1) (min (2 ^ k₀) (⌊x⌋₊ / m)), e(((m * ℓ : ℕ) : ℝ) * α) := by
  let g := dR ζℂ k₀
  rw [show ∑ n ∈ Icc 1 ⌊x⌋₊, (A * g) n * e((n : ℝ) * α) = ∑ p ∈ (Icc 1 ⌊x⌋₊).sigma (fun n ↦
      n.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ ⌊R₀⌋₊ ∧ p.2 ∈ dI k₀)),
      A p.2.1 * e(((p.2.1 * p.2.2 : ℕ) : ℝ) * α) by
    rw [sum_sigma]; refine sum_congr rfl fun n _ ↦ ?_
    rw [ArithmeticFunction.mul_apply, sum_mul, sum_congr rfl (g := fun p ↦ A p.1 * g p.2 *
      e(((p.1 * p.2 : ℕ) : ℝ) * α)) fun p hp ↦ by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]]; symm
    refine (sum_congr rfl fun p hp ↦ ?_).trans (sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_)
    · have hp2 := (mem_filter.mp hp).2.2; change _ = A p.1 * (if p.2 ∈ dI k₀ then ζℂ p.2 else 0) * _
      simp [hp2, zeta_apply_ne (Nat.pos_iff_ne_zero.mp (mem_dyadicInterval_pos hp2))]
    · by_cases h1 : p.1 ≤ ⌊R₀⌋₊
      · change A p.1 * (if p.2 ∈ dI k₀ then ζℂ p.2 else 0) * _ = 0
        simp [show p.2 ∉ dI k₀ from fun hm ↦ hnot (mem_filter.mpr ⟨hp, h1, hm⟩)]
      · simp [hAsupp p.1 ((Nat.lt_floor_add_one R₀).trans_le
          (by exact_mod_cast Nat.lt_of_not_ge h1))],
    show ∑ m ∈ Icc 1 ⌊R₀⌋₊, A m * ∑ ℓ ∈ Icc (2 ^ (k₀ - 1) + 1) (min (2 ^ k₀) (⌊x⌋₊ / m)),
        e(((m * ℓ : ℕ) : ℝ) * α) = ∑ q ∈ (Icc 1 ⌊R₀⌋₊).sigma (fun m ↦ Icc (2 ^ (k₀ - 1) + 1)
          (min (2 ^ k₀) (⌊x⌋₊ / m))), A q.1 * e(((q.1 * q.2 : ℕ) : ℝ) * α) by
      rw [sum_sigma]; exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _]
  refine sum_nbij' (fun p ↦ ⟨p.2.1, p.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩) (fun ⟨_, ⟨m, ℓ⟩⟩ hp ↦
    by have hm1 : 1 ≤ m := (mem_da_pos (mem_filter.mp (mem_sigma.mp hp).2).1).1
       simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisorsAntidiagonal, dyadicInterval_def,
         show k₀ ≠ 0 by omega, ↓reduceIte, mem_Ioc] at hp ⊢
       rcases hp with ⟨⟨_, hnx⟩, ⟨⟨hpr, _⟩, hmR, hℓ⟩⟩
       exact ⟨⟨hm1, hmR⟩, by omega, le_min hℓ.2 ((Nat.le_div_iff_mul_le hm1).mpr
         (by rw [mul_comm]; omega))⟩) (fun ⟨m, ℓ⟩ hq ↦ by
      simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisorsAntidiagonal, dyadicInterval_def,
        show k₀ ≠ 0 by omega, ↓reduceIte, mem_Ioc] at hq ⊢; rcases hq with ⟨⟨hm1, hmR⟩, hlo, hhi⟩
      have hp : 0 < m * ℓ := Nat.mul_pos hm1 (Nat.lt_of_lt_of_le (Nat.succ_pos _) hlo)
      exact ⟨⟨hp, by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp (hhi.trans (min_le_right _ _))⟩,
        ⟨trivial, hp.ne'⟩, hmR, by have := hhi.trans (min_le_left _ _); omega⟩)
    (fun _ hp ↦ by simp only [mem_sigma, mem_filter, Nat.mem_divisorsAntidiagonal] at hp
                   ext <;> simp [hp.2.1.1]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private lemma exists_typeI_zeta_bound {K : ℕ} (hK : 1 ≤ K) :
    ∃ C_I : ℝ, 0 < C_I ∧ ∀ (x α : ℝ) (r : ℤ) (q k₀ : ℕ) (A : ArithmeticFunction ℂ),
      3 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → (2 : ℝ) ^ K * x ^ ((7 : ℝ) / 10) ≤ x → 1 ≤ k₀ →
      IsCoprime r (q : ℤ) → |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (2 : ℝ) ^ K * x ^ ((7 : ℝ) / 10) → ‖A m‖ ≤ (tauFunc K m : ℝ)) →
      (∀ m : ℕ, (2 : ℝ) ^ K * x ^ ((7 : ℝ) / 10) < (m : ℝ) → A m = 0) →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (A * dR ζℂ k₀) n * e((n : ℝ) * α)‖ ≤
        C_I * mB x q * (lg (2 * x)) ^ typeIMsLogExp K := by
  obtain ⟨C₁, hC₁, hI_ms⟩ := lem_typeI_ms hK; obtain ⟨C₂, C', hC₂, hC', hI_pw⟩ := lem_typeI_pw hK
  have hlog3 : 1 < lg 3 := one_lt_lg le_rfl
  let B₁ := max 1 (Real.exp (C' * lg (Real.exp (Real.exp (20 * C'))) / lg (lg 3)))
  refine ⟨max (C₁ * (1 + (2 : ℝ) ^ ((K : ℝ) / 2))) (C₂ * (2 + (2 : ℝ) ^ K) * (B₁ * 40)),
    by positivity, fun x α r q k₀ A hx hq hqx hR₀x hk₀ hcop hα hAt hAs ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  set L2 := lg (2 * x); have hL2 : 1 < L2 := one_lt_lg (by linarith)
  set R₀ : ℝ := (2 : ℝ) ^ K * x ^ ((7 : ℝ) / 10)
  have hR₀_lo : (1 / 2 : ℝ) ≤ R₀ := by
    dsimp only [R₀]; nlinarith [one_le_pow₀ (n := K) (one_le_two : (1 : ℝ) ≤ 2),
      Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (by norm_num : (0 : ℝ) ≤ 7 / 10)]
  have hI_int : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ R₀ → 1 ≤ 2 ^ (k₀ - 1) + 1 ∧
      ((min (2 ^ k₀) (⌊x⌋₊ / m) : ℕ) : ℝ) ≤ x / (m : ℝ) := fun m _ _ ↦ ⟨Nat.le_add_left 1 _,
    ((Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le).trans
      (div_le_div_of_nonneg_right (Nat.floor_le hx0.le) (by positivity))⟩
  rw [sum_conv_dyadicZeta_eq_typeI A hAs hk₀]
  by_cases hqo : (q : ℝ) ≤ x ^ ((3 : ℝ) / 10) ∨ x ^ ((7 : ℝ) / 10) ≤ (q : ℝ)
  · have hms := hI_ms x R₀ α r q A (fun _ ↦ 2 ^ (k₀ - 1) + 1) (fun m ↦ min (2 ^ k₀) (⌊x⌋₊ / m))
      hx hq hqx hR₀_lo hR₀x hcop hα hAt hI_int
    have hmid : rt (x * R₀) ≤ (2 : ℝ) ^ ((K : ℝ) / 2) * (x / rt (q : ℝ) + rt (x * q)) := by
      rw [show rt (x * R₀) = (2 : ℝ) ^ ((K : ℝ) / 2) * x ^ ((17 : ℝ) / 20) by
        dsimp only [R₀]; rw [show x * ((2 : ℝ) ^ K * x ^ ((7 : ℝ) / 10)) = (2 : ℝ) ^ K *
          (x ^ (1 : ℝ) * x ^ ((7 : ℝ) / 10)) by simp; ring, ← Real.rpow_add hx0,
          Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hx0.le]; congr 2 <;> [ring; norm_num]]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases hqo with hlo | hhi
      · linarith [Real.sqrt_nonneg (x * q), (show x ^ ((17 : ℝ) / 20) = x / x ^ ((3 : ℝ) / 20) by
          rw [eq_div_iff (Real.rpow_pos_of_pos hx0 _).ne', rpow_split hx0 (by norm_num)]).trans_le
          (div_le_div_of_nonneg_left hx0.le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)) (by
            rw [Real.sqrt_eq_rpow]; exact (Real.rpow_le_rpow (by positivity) hlo
              (by norm_num)).trans_eq (by rw [← Real.rpow_mul hx0.le]; congr 1; norm_num)))]
      · linarith [div_nonneg hx0.le (Real.sqrt_nonneg (q : ℝ)),
          (show x ^ ((17 : ℝ) / 20) = rt (x * x ^ ((7 : ℝ) / 10)) by
            rw [Real.sqrt_eq_rpow, show x * x ^ ((7 : ℝ) / 10) = x ^ (1 : ℝ) * x ^ ((7 : ℝ) / 10)
              by simp, ← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]; congr 1; norm_num).trans_le
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhi hx0.le))]
    have hsum : x / rt (q : ℝ) + rt (x * R₀) + rt (x * q) ≤ (1 + (2 : ℝ) ^ ((K : ℝ) / 2)) *
        mB x q := by dsimp only [mB]; nlinarith [Real.rpow_nonneg hx0.le ((4 : ℝ) / 5),
        Real.rpow_nonneg zero_le_two ((K : ℝ) / 2)]
    have : 0 ≤ L2 ^ typeIMsLogExp K := by positivity
    have : 0 ≤ mB x q := by positivity
    exact (hms.trans (by gcongr)).trans ((by ring : C₁ * ((1 + (2 : ℝ) ^ ((K : ℝ) / 2)) * mB x q) *
      L2 ^ typeIMsLogExp K = C₁ * (1 + (2 : ℝ) ^ ((K : ℝ) / 2)) * mB x q * L2 ^ typeIMsLogExp K
      ).trans_le (by gcongr; exact le_max_left _ _))
  · push Not at hqo; rcases hqo with ⟨hgt, _⟩; set E := Real.exp (C' * lg x / lg (lg x))
    have hpw := hI_pw x R₀ α r q A (fun _ ↦ 2 ^ (k₀ - 1) + 1) (fun m ↦ min (2 ^ k₀) (⌊x⌋₊ / m))
      hx hq hqx hR₀_lo hR₀x hcop hα hAt hI_int
    have hmid : x / (q : ℝ) + R₀ + (q : ℝ) ≤ (2 + (2 : ℝ) ^ K) * x ^ ((7 : ℝ) / 10) := by
      dsimp only [R₀]; linarith [show x / (q : ℝ) ≤ x ^ ((7 : ℝ) / 10) from
        (div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos hx0 _) hgt.le).trans_eq (by
          rw [div_eq_iff (Real.rpow_pos_of_pos hx0 _).ne', rpow_split hx0 (by norm_num)])]
    have hlog2x : L2 ≤ 40 * x ^ ((1 : ℝ) / 20) := by
      linarith [lg2x_le hx, show (1 / 20 : ℝ) * lg x ≤ x ^ ((1 : ℝ) / 20) by
        rw [Real.rpow_def_of_pos hx0]; linarith [Real.add_one_le_exp (lg x * (1 / 20))]]
    have hexp : E ≤ B₁ * x ^ ((1 : ℝ) / 20) := by
      by_cases hxX : Real.exp (Real.exp (20 * C')) ≤ x
      · have hdiv : C' * lg x / lg (lg x) ≤ (1 / 20 : ℝ) * lg x := by
          rw [div_le_iff₀ (Real.log_pos (hlog3.trans_le (Real.log_le_log (by norm_num) hx)))]
          nlinarith [show 20 * C' ≤ lg (lg x) by
            simpa using Real.log_le_log (Real.exp_pos _) (by
              simpa using Real.log_le_log (Real.exp_pos _) hxX),
            Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
        exact ((Real.exp_le_exp.mpr hdiv).trans_eq (by rw [Real.rpow_def_of_pos hx0, mul_comm])
          ).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      · push Not at hxX
        exact ((Real.exp_le_exp.mpr (div_le_div₀ (mul_nonneg hC'.le (Real.log_nonneg
            (Real.one_le_exp (Real.exp_pos (20 * C')).le))) (mul_le_mul_of_nonneg_left
            (Real.log_le_log hx0 hxX.le) hC'.le) (Real.log_pos hlog3) (Real.log_le_log (by linarith)
            (Real.log_le_log (by norm_num) hx)))).trans (le_max_right _ _)).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by norm_num)))
    have hE2 : E * L2 ≤ B₁ * 40 * x ^ ((1 : ℝ) / 10) := (mul_le_mul hexp hlog2x
      (Real.log_nonneg (by linarith)) (by positivity)).trans_eq (by
        rw [show (B₁ * x ^ ((1 : ℝ) / 20)) * (40 * x ^ ((1 : ℝ) / 20)) = B₁ * 40 *
          (x ^ ((1 : ℝ) / 20) * x ^ ((1 : ℝ) / 20)) by ring, ← Real.rpow_add hx0]; norm_num)
    exact ((hpw.trans ((by ring : C₂ * E * (x / q + R₀ + q) * L2 = C₂ * (E * L2) * (x / q + R₀ + q)
        ).trans_le ((mul_le_mul (mul_le_mul_of_nonneg_left hE2 hC₂.le) hmid
          (by dsimp [R₀]; positivity) (by positivity)).trans_eq (by
          rw [show C₂ * (B₁ * 40 * x ^ ((1 : ℝ) / 10)) * ((2 + (2 : ℝ) ^ K) * x ^ ((7 : ℝ) / 10)) =
            C₂ * (2 + (2 : ℝ) ^ K) * (B₁ * 40) * (x ^ ((1 : ℝ) / 10) * x ^ ((7 : ℝ) / 10)) by ring,
            ← Real.rpow_add hx0]; congr 2; norm_num)))).trans
      (mul_le_mul (le_max_right _ _) (x45_le_mB hx0.le) (by positivity) (by positivity))).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hL2.le (by rw [typeIMsLogExp_def]; positivity)))
private lemma dyadic_decomp_sum {K : ℕ} (f : Fin K → ArithmeticFunction ℂ) {x : ℝ} (hx : 0 ≤ x)
    (α : ℝ) : ∑ n ∈ Icc 1 ⌊x⌋₊, (∏ i : Fin K, f i) n * e((n : ℝ) * α) = ∑ κ ∈ Fintype.piFinset
      (fun _ : Fin K ↦ range (Nat.log 2 ⌊x⌋₊ + 2)), ∑ n ∈ Icc 1 ⌊x⌋₊,
        (∏ i : Fin K, dR (f i) (κ i)) n * e((n : ℝ) * α) := by
  classical
  have hpeq : ∀ (I : Finset (Fin K)) (g : Fin K → ArithmeticFunction ℂ), (∀ i ∈ I, ∀ m : ℕ,
      (m : ℝ) ≤ x → f i m = g i m) → ∀ m : ℕ, (m : ℝ) ≤ x → (∏ i ∈ I, f i) m = (∏ i ∈ I, g i) m :=
    fun I g ↦ Finset.induction_on I (fun _ _ _ ↦ by simp) fun a s ha ih hfg m hm ↦ by
      rw [prod_insert ha, prod_insert ha, mul_apply_eq_of_eq_on_le
        (ih fun i hi ↦ hfg i (mem_insert_of_mem hi)) hm, mul_comm (f a), mul_comm (g a)]
      exact mul_apply_eq_of_eq_on_le (hfg a (mem_insert_self a s)) hm
  rw [sum_congr rfl fun n hn ↦ show (∏ i : Fin K, f i) n * e((n : ℝ) * α) = ∑ κ ∈ Fintype.piFinset
      (fun _ : Fin K ↦ range (Nat.log 2 ⌊x⌋₊ + 2)), (∏ i : Fin K, dR (f i) (κ i)) n *
        e((n : ℝ) * α) by
    rw [hpeq univ (fun i ↦ ∑ k ∈ range (Nat.log 2 ⌊x⌋₊ + 2), dR (f i) k) (fun i _ m hm ↦ by
        rw [arith_sum_apply]; rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · obtain ⟨k₀, ⟨_, hkm⟩, hku⟩ :=
            existsUnique_dyadicInterval (Nat.pos_of_ne_zero hm0) (Nat.le_floor hm)
          symm; rw [sum_eq_single k₀ (fun k hk hne ↦ by
              change (if m ∈ dI k then f i m else 0) = 0; rw [ite_eq_right]
              exact fun h ↦ hne (hku k ⟨by have := mem_range.mp hk; omega, h⟩))
            (fun hnot ↦ False.elim (hnot (mem_range.mpr (by omega))))]; simp [dR, hkm])
      n ((Nat.le_floor_iff hx).mp (mem_Icc.mp hn).2), Finset.prod_univ_sum, arith_sum_apply,
      sum_mul], sum_comm]
/-- Common multilinear exponential sum estimate (`prop:common-multilinear`). -/
theorem prop_common_multilinear {J L : ℕ} (hJL : 1 ≤ J + L) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ) (c : ArithmeticFunction ℂ), 3 ≤ x → 1 ≤ q →
      IsCoprime r (q : ℤ) → |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      (∀ n : ℕ, x ^ ((1 : ℝ) / 5) < (n : ℝ) → c n = 0) → (∀ n : ℕ, ‖c n‖ ≤ 1) →
      ‖multilinearExpSum J L c x α‖ ≤ M * (x / rt (q : ℝ) + x ^ ((4 : ℝ) / 5) + rt (x * (q : ℝ))) *
        (lg (2 * x)) ^ multilinearLogExp J L := by
  classical set K : ℕ := J + L
  obtain ⟨C_triv, hCt, htau_m⟩ := exists_sum_tauFunc_le K hJL
  obtain ⟨C_dy, hCd, hdy_c⟩ := card_dyadic_choices_le K
  obtain ⟨C_II, hC2, hII_w⟩ :=
    cor_typeII_divisor_window hJL (D₀ := (2 : ℝ) ^ K) (one_le_pow₀ one_le_two)
  obtain ⟨C_I, hC1, htypeI⟩ := exists_typeI_zeta_bound hJL
  let C_p : ℝ := max (max ((2 : ℝ) ^ K) C_II) C_I
  refine ⟨max C_triv (C_dy * C_p), by positivity, fun x α r q c hx hq hcop hα hcs hcn ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  set L2 := lg (2 * x); have hL2 : 1 < L2 := one_lt_lg (by linarith)
  have hB : 0 ≤ mB x q := by positivity
  let f : Fin K → ArithmeticFunction ℂ := Fin.append (fun _ ↦ ζℂ) (fun _ ↦ c)
  have hf_p : ∏ i : Fin K, f i = ζℂ ^ J * c ^ L := by
    rw [Fin.prod_univ_add]; simp [f, Fin.append_left, Fin.append_right]
  have hf_n : ∀ i : Fin K, ∀ n : ℕ, ‖f i n‖ ≤ 1 := fun i n ↦ Fin.addCases (fun _ ↦ by
      simp only [f, Fin.append_left]; rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*])
    (fun _ ↦ by simp only [f, Fin.append_right]; exact hcn n) i
  by_cases hqx : x < (q : ℝ)
  · have hlog_le : L2 ^ (K - 1) ≤ L2 ^ multilinearLogExp J L := by
      rw [← Real.rpow_natCast, multilinearLogExp_def]
      refine Real.rpow_le_rpow_of_exponent_le hL2.le ?_
      linarith [le_trans (show 0 ≤ typeIMsLogExp (J + L) by rw [typeIMsLogExp_def]; positivity)
        (le_max_left _ (typeIIDivisorLogExp (J + L))),
        show ((K - 1 : ℕ) : ℝ) ≤ ((J + L : ℕ) : ℝ) by exact_mod_cast Nat.sub_le K 1]
    have hx_le : x ≤ mB x q := by
      dsimp only [mB]; linarith [(Real.sqrt_sq hx0.le).symm.trans_le (Real.sqrt_le_sqrt
        (by nlinarith : x ^ 2 ≤ x * q)), div_nonneg hx0.le (Real.sqrt_nonneg (q : ℝ)),
        Real.rpow_nonneg hx0.le ((4 : ℝ) / 5)]
    rw [multilinearExpSum_def, ← hf_p]
    exact (((norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ by
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
      simpa using norm_prod_arith_le_tauFunc univ f (fun i _ ↦ hf_n i) n)).trans (htau_m x
      (by linarith))).trans (mul_le_mul (mul_le_mul (le_max_left _ _) hx_le hx0.le (by positivity))
      hlog_le (by positivity) (by positivity))
  push Not at hqx; set E_p : ℝ := max (typeIMsLogExp K) (typeIIDivisorLogExp K)
  have hlogE1 : 1 ≤ L2 ^ E_p := Real.one_le_rpow hL2.le
    (le_trans (by rw [typeIMsLogExp_def]; positivity) (le_max_left _ _))
  have hpiece : ∀ κ : Fin K → ℕ, ‖∑ n ∈ Icc 1 ⌊x⌋₊, (∏ i : Fin K, dR (f i) (κ i)) n *
      e((n : ℝ) * α)‖ ≤ C_p * mB x q * L2 ^ E_p := fun κ ↦ by
    let h : Fin K → ArithmeticFunction ℂ := fun i ↦ dR (f i) (κ i)
    have hhn : ∀ i n, ‖h i n‖ ≤ 1 := fun i n ↦ by
      change ‖if n ∈ dI (κ i) then f i n else 0‖ ≤ 1; split_ifs <;> [exact hf_n i n; simp]
    let S₁ : Finset (Fin K) := univ.filter (fun i ↦ κ i ≠ 0)
    have hred := dyadic_reduce_triv f hf_n κ (x := x) (by linarith) α; refine hred.1.trans ?_
    have h45 : ∀ {v : ℝ}, v ≤ (2 : ℝ) ^ K * x ^ ((4 : ℝ) / 5) → v ≤ C_p * mB x q * L2 ^ E_p :=
      fun hv ↦ (hv.trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (x45_le_mB hx0.le)
        (by positivity) (by positivity))).trans (le_mul_of_one_le_right (by positivity) hlogE1)
    set P : ℝ := ∏ i ∈ S₁, dP (κ i)
    rcases eq_empty_or_nonempty S₁ with hS₁e | hS₁ne
    · refine h45 (hred.2.trans ?_); change P ≤ _; rw [show P = 1 by dsimp only [P]; simp [hS₁e]]
      nlinarith [one_le_pow₀ (n := K) (one_le_two : (1 : ℝ) ≤ 2),
        Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    by_cases hPs : P ≤ x ^ ((4 : ℝ) / 5)
    · exact h45 (hred.2.trans (hPs.trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ one_le_two))))
    push Not at hPs; by_cases hPh : x < P
    · rw [sum_eq_zero fun n hn ↦ by rw [prod_arith_dyadic_eq_zero_of_le hS₁ne κ f
        (((Nat.le_floor_iff hx0.le).mp (mem_Icc.mp hn).2).trans hPh.le), zero_mul], norm_zero]
      positivity
    push Not at hPh; let eS := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
    let Nv : Fin S₁.card → ℝ := fun j ↦ dP (κ (eS j).1)
    have hNp : ∏ j : Fin S₁.card, Nv j = P := (Fintype.prod_equiv eS (fun j ↦ dP (κ (eS j).1))
      (fun x ↦ dP (κ x.1)) fun _ ↦ rfl).trans (Finset.prod_coe_sort S₁ (fun i ↦ dP (κ i)))
    have hS₁c : S₁.card ≤ K := by simpa using card_le_univ S₁
    have h2le : ∀ T : Finset (Fin K), T.card ≤ K → ∏ i ∈ T, (2 * dP (κ i)) ≤ (2 : ℝ) ^ K *
        ∏ i ∈ T, dP (κ i) := fun T hT ↦ by
      rw [prod_mul_distrib, prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hT) (prod_dP_nn T κ)
    have htau : ∀ T : Finset (Fin K), T.card ≤ K → ∀ m, ‖(∏ i ∈ T, h i) m‖ ≤ (tauFunc K m : ℝ) :=
      fun T hT ↦ norm_prod_arith_le_tauFunc_of_card_le T hT h fun i _ ↦ hhn i
    have hsupp : ∀ (T : Finset (Fin K)) {m : ℕ}, ∏ i ∈ T, (2 * dP (κ i)) < (m : ℝ) →
        (∏ i ∈ T, h i) m = 0 := fun T _ hm ↦
      prod_arith_dyadic_eq_zero_of_gt T κ h (fun i _ n hn ↦ by simp [h, dR, hn]) hm
    rcases lem_window hx (fun j ↦ dyadicParam_ge_one (Nat.pos_of_ne_zero
      (mem_filter.mp (eS j).2).2)) (hNp.symm ▸ hPs) (hNp.symm ▸ hPh) with
      ⟨I₀, _, hlo, hhi⟩ | ⟨j₀, hgt, hcmp⟩
    · let I : Finset (Fin K) := I₀.image (fun j ↦ (eS j).1)
      have hIs : I ⊆ S₁ := fun i hi ↦ by rcases mem_image.mp hi with ⟨j, _, rfl⟩; exact (eS j).2
      have hIp : ∏ i ∈ I, dP (κ i) = ∏ j ∈ I₀, Nv j :=
        prod_image fun a _ b _ heq ↦ eS.injective (Subtype.ext heq)
      have hcl : ∏ i ∈ S₁ \ I, dP (κ i) ≤ x ^ ((3 : ℝ) / 5) := le_of_mul_le_mul_left
        (a := x ^ ((2 : ℝ) / 5)) (by rw [rpow_split hx0 (by norm_num)]; exact
          ((mul_le_mul_of_nonneg_right (hIp.symm ▸ hlo.le) (prod_dP_nn (S₁ \ I) κ)).trans_eq
            (by rw [mul_comm, prod_sdiff hIs])).trans hPh) (Real.rpow_pos_of_pos hx0 _)
      have hIc := (card_le_card hIs).trans hS₁c
      have hCc := (card_le_card (s := S₁ \ I) sdiff_subset).trans hS₁c
      rw [show ∏ i ∈ S₁, h i = (∏ i ∈ I, h i) * (∏ i ∈ S₁ \ I, h i) by
        rw [mul_comm, prod_sdiff hIs]]
      exact (hII_w x (∏ i ∈ I, (2 * dP (κ i))) (∏ i ∈ S₁ \ I, (2 * dP (κ i))) α r q
        (∏ i ∈ I, h i) (∏ i ∈ S₁ \ I, h i) hx ((hIp.symm ▸ hlo.le).trans (Finset.prod_le_prod₀
          (fun i _ ↦ (dyadicParam_pos (κ i)).le) fun i _ ↦ by linarith [dyadicParam_pos (κ i)]))
        ((h2le I hIc).trans (mul_le_mul_of_nonneg_left (hIp.symm ▸ hhi) (by positivity)))
        (prod_nonneg fun i _ ↦ by linarith [dyadicParam_pos (κ i)]) ((h2le (S₁ \ I) hCc).trans
          (mul_le_mul_of_nonneg_left hcl (by positivity))) ((by rw [mul_comm, prod_sdiff hIs] :
          (∏ i ∈ I, 2 * dP (κ i)) * ∏ i ∈ S₁ \ I, 2 * dP (κ i) = ∏ i ∈ S₁, 2 * dP (κ i)).trans_le
          ((h2le S₁ hS₁c).trans (mul_le_mul_of_nonneg_left hPh (by positivity)))) hq hcop hα
        (htau I hIc) (htau (S₁ \ I) hCc) (fun _ ↦ hsupp I) (fun _ ↦ hsupp (S₁ \ I))).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hB)
          (Real.rpow_le_rpow_of_exponent_le hL2.le (le_max_right _ _))
          (by positivity) (by positivity))
    · let i₀ : Fin K := (eS j₀).1; have hi₀ : i₀ ∈ S₁ := (eS j₀).2
      have her : ∏ i ∈ S₁.erase i₀, dP (κ i) < x ^ ((7 : ℝ) / 10) := (mul_left_cancel₀
        (dyadicParam_pos (κ i₀)).ne' ((mul_prod_erase S₁ (fun i ↦ dP (κ i)) hi₀).trans
          ((mul_prod_erase univ Nv (mem_univ j₀)).trans hNp).symm)).trans_lt hcmp
      by_cases hzeta : (i₀ : ℕ) < J
      · by_cases hRx : x < (2 : ℝ) ^ K * x ^ ((7 : ℝ) / 10)
        · refine h45 (hred.2.trans (hPh.trans (by
            conv_lhs => rw [← rpow_split hx0 (a := (1 : ℝ) / 5) (b := (4 : ℝ) / 5) (by norm_num)]
            exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by norm_num : (1 : ℝ) / 5 ≤ 3 / 10)).trans (lt_of_mul_lt_mul_right
              (a := x ^ ((7 : ℝ) / 10)) (by rwa [rpow_split hx0 (by norm_num)])
              (by positivity)).le) (by positivity))))
        push Not at hRx; set A : ArithmeticFunction ℂ := ∏ i ∈ S₁.erase i₀, h i
        have hEc := (card_le_card (erase_subset i₀ S₁)).trans hS₁c
        rw [show ∏ i ∈ S₁, h i = A * dR ζℂ (κ i₀) by
          rw [mul_comm, ← show f i₀ = ζℂ by
            rw [show i₀ = Fin.castAdd L ⟨i₀.1, hzeta⟩ from Fin.ext rfl]
            exact Fin.append_left _ _ _]
          exact (mul_prod_erase S₁ h hi₀).symm]
        exact (htypeI x α r q (κ i₀) A hx hq hqx hRx (Nat.pos_of_ne_zero (mem_filter.mp hi₀).2)
          hcop hα (fun m _ _ ↦ htau _ hEc m) (fun m hm ↦ hsupp _ (lt_of_le_of_lt ((h2le _ hEc
            ).trans (mul_le_mul_of_nonneg_left her.le (by positivity))) hm))).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)
            (Real.rpow_le_rpow_of_exponent_le hL2.le (le_max_left _ _))
            (by positivity) (by positivity))
      · rw [prod_eq_zero hi₀ (show h i₀ = 0 by
          ext n; change (if n ∈ dI (κ i₀) then f i₀ n else 0) = 0; rw [show f i₀ = c by
            rw [show i₀ = Fin.natAdd J ⟨i₀.1 - J, by omega⟩ from Fin.ext (by simp; omega)]
            exact Fin.append_right _ _ _]; split_ifs with hmem
          · exact hcs n (((Real.rpow_lt_rpow_of_exponent_lt (by linarith)
              (by norm_num : (1 : ℝ) / 5 < 3 / 10)).trans hgt).trans
              (mem_dyadicInterval_bounds hmem).1)
          · rfl)]; simp only [zero_apply, zero_mul, sum_const_zero, norm_zero]; positivity
  rw [multilinearExpSum_def, ← hf_p, dyadic_decomp_sum f hx0.le α]
  have hcard : ((Fintype.piFinset (fun _ : Fin K ↦ range (Nat.log 2 ⌊x⌋₊ + 2))).card : ℝ) ≤
      C_dy * L2 ^ K := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_range, Nat.cast_pow]
    exact hdy_c x hx
  exact ((((norm_sum_le _ _).trans (sum_le_sum fun κ _ ↦ hpiece κ)).trans_eq
    (by rw [sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    ).trans ((show (C_dy * L2 ^ K) * (C_p * mB x q * L2 ^ E_p) = (C_dy * C_p) * mB x q *
      L2 ^ multilinearLogExp J L by
        rw [multilinearLogExp_def, Real.rpow_add (by linarith), Real.rpow_natCast]
        dsimp only [E_p, K]; ring).trans_le (by gcongr; exact le_max_right _ _))
/-- Explicit logarithmic exponent $C(a, b) > 0$ for `thm_main` and `cor_minor`. -/
noncomputable def mainLogExp (a b : ℕ) : ℝ :=
  max (multilinearLogExp (4 * a) (4 * b + 1)) (multilinearLogExp (1 + 4 * (b - a)) (4 * b + 1))
/-- Definitional equality for `mainLogExp`. -/
theorem mainLogExp_def (a b : ℕ) : mainLogExp a b =
    max (multilinearLogExp (4 * a) (4 * b + 1))
      (multilinearLogExp (1 + 4 * (b - a)) (4 * b + 1)) := by rfl
/-- Strict positivity of `mainLogExp a b` for all $a, b \in \mathbb{N}$. -/
theorem mainLogExp_pos (a b : ℕ) : 0 < mainLogExp a b := by
  rw [mainLogExp_def]; refine lt_of_lt_of_le ?_ (le_max_left _ _); rw [multilinearLogExp_def]
  linarith [show 0 < typeIMsLogExp (4 * a + (4 * b + 1)) by rw [typeIMsLogExp_def]; positivity,
    le_max_left (typeIMsLogExp (4 * a + (4 * b + 1))) (typeIIDivisorLogExp (4 * a + (4 * b + 1))),
    Nat.cast_nonneg (α := ℝ) (4 * a + (4 * b + 1))]
private lemma sum_five_multilinear_le (g : ArithmeticFunction ℂ) (J L : Fin 5 → ℕ) (w : Fin 5 → ℝ)
    (E : ℝ) (hJL : ∀ m, 1 ≤ J m + L m) (hE : ∀ m, multilinearLogExp (J m) (L m) ≤ E)
    (c_fn : ℝ → ArithmeticFunction ℂ) (hpt : ∀ (x : ℝ), 3 ≤ x → ∀ n ∈ Icc 1 ⌊x⌋₊,
      g n = (∑ m : Fin 5, (w m : ℂ) • (ζℂ ^ J m * (c_fn x) ^ L m)) n)
    (hcs : ∀ (x : ℝ), 3 ≤ x → ∀ n : ℕ, x ^ ((1 : ℝ) / 5) < (n : ℝ) → c_fn x n = 0)
    (hcn : ∀ (x : ℝ), 3 ≤ x → ∀ n : ℕ, ‖c_fn x n‖ ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ), 3 ≤ x → 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, g n * e((n : ℝ) * α)‖ ≤ M * mB x q * (lg (2 * x)) ^ E := by
  choose M_fn hM_pos hM_bound using fun m : Fin 5 ↦ prop_common_multilinear (hJL m)
  refine ⟨1 + ∑ m : Fin 5, |w m| * M_fn m, by
    linarith [sum_nonneg fun m (_ : m ∈ univ) ↦ mul_nonneg (abs_nonneg (w m)) (hM_pos m).le],
    fun x α r q hx hq hcop hα ↦ ?_⟩
  set L2 := lg (2 * x); have hL2 : 1 < L2 := one_lt_lg (by linarith)
  have hB : 0 ≤ mB x q := by positivity
  rw [show ∑ n ∈ Icc 1 ⌊x⌋₊, g n * e((n : ℝ) * α) = ∑ m : Fin 5, (w m : ℂ) *
      multilinearExpSum (J m) (L m) (c_fn x) x α by
    rw [sum_congr rfl fun n hn ↦ by rw [hpt x hx n hn, arith_sum_apply, sum_mul], sum_comm]
    exact sum_congr rfl fun m _ ↦ by
      rw [multilinearExpSum_def, mul_sum]; exact sum_congr rfl fun n _ ↦ by
        change ((w m : ℂ) * (ζℂ ^ J m * (c_fn x) ^ L m) n) * _ = _; ring]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
      ((hM_bound m x α r q (c_fn x) hx hq hcop hα (hcs x hx) (hcn x hx)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL2.le (hE m))
          (mul_nonneg (hM_pos m).le hB))) (abs_nonneg _))).trans
    ((show ∑ m : Fin 5, |w m| * (M_fn m * mB x q * L2 ^ E) = (∑ m : Fin 5, |w m| * M_fn m) *
        mB x q * L2 ^ E by rw [sum_mul, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB) (by positivity)))
private lemma norm_trunc_genDiv_le {u v : ℕ} (huv : u ≤ v) (hb : 1 ≤ v) (V : ℝ) (n : ℕ) :
    ‖truncArith (generalizedDivisor ((-(u : ℝ) / (v : ℝ) : ℝ) : ℂ)) V n‖ ≤ 1 := by
  rw [truncArith_def]; split_ifs
  · refine norm_generalizedDivisor_le_one ?_ n; have hv : (0 : ℝ) < v := by positivity
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg u), abs_of_pos hv]
    exact (div_le_one hv).mpr (by exact_mod_cast huv)
  · simp
private lemma hb_mem_bound {x : ℝ} (hx : 3 ≤ x) {n : ℕ} (hn : n ∈ Icc 1 ⌊x⌋₊) :
    (n : ℝ) ≤ (x ^ ((1 : ℝ) / 5)) ^ 5 := (show (x ^ ((1 : ℝ) / 5)) ^ 5 = x by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num).symm ▸
    (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hn).2
/-- Negative-exponent case of Theorem `thm:main` (`eq:main`) for $1 \le a < b$. -/
theorem thm_main_neg {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ), 3 ≤ x → 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 → ‖expSum ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖ ≤
        M * (x / rt (q : ℝ) + x ^ ((4 : ℝ) / 5) + rt (x * (q : ℝ))) *
          (lg (2 * x)) ^ mainLogExp a b := by
  simpa only [← expSum_def] using sum_five_multilinear_le
    (generalizedDivisor ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ)) (fun m ↦ a * m.1) (fun m ↦ b * m.1 + 1)
    (fun m ↦ hbLambda b m.1) (mainLogExp a b) (fun _ ↦ by omega)
    (fun m ↦ (multilinearLogExp_mono (by
      nlinarith [Nat.mul_le_mul_left a (Nat.lt_succ_iff.mp m.2),
        Nat.mul_le_mul_left b (Nat.lt_succ_iff.mp m.2)])).trans (le_max_left _ _))
    (fun x ↦ truncArith (generalizedDivisor ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ)) (x ^ ((1 : ℝ) / 5)))
    (fun x hx _ hn ↦ (prop_negative_identity ha hab.le (V := x ^ ((1 : ℝ) / 5))
      (Real.one_le_rpow (by linarith) (by norm_num)) (hb_mem_bound hx hn)).trans
      (by rw [← Fin.sum_univ_eq_sum_range]))
    (fun _ _ _ ↦ truncArith_apply_of_gt _) (fun _ _ ↦ norm_trunc_genDiv_le hab.le (by omega) _)
/-- Positive-exponent case of Theorem `thm:main` (`eq:main`) for $1 \le a < b$. -/
theorem thm_main_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ), 3 ≤ x → 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 → ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖ ≤
        M * (x / rt (q : ℝ) + x ^ ((4 : ℝ) / 5) + rt (x * (q : ℝ))) *
          (lg (2 * x)) ^ mainLogExp a b := by
  simpa only [← expSum_def] using sum_five_multilinear_le
    (generalizedDivisor (((a : ℝ) / (b : ℝ) : ℝ) : ℂ)) (fun m ↦ 1 + (b - a) * m.1)
    (fun m ↦ b * m.1 + 1) (fun m ↦ hbLambda b m.1) (mainLogExp a b) (fun _ ↦ by omega)
    (fun m ↦ (multilinearLogExp_mono (by
      nlinarith [Nat.mul_le_mul_left (b - a) (Nat.lt_succ_iff.mp m.2),
        Nat.mul_le_mul_left b (Nat.lt_succ_iff.mp m.2)])).trans (le_max_right _ _))
    (fun x ↦ truncArith (generalizedDivisor ((-((b - a : ℕ) : ℝ) / (b : ℝ) : ℝ) : ℂ))
      (x ^ ((1 : ℝ) / 5)))
    (fun x hx _ hn ↦ (heathBrown_positive_identity ha hab (V := x ^ ((1 : ℝ) / 5))
      (Real.one_le_rpow (by linarith) (by norm_num)) (hb_mem_bound hx hn)).trans
      (by rw [← Fin.sum_univ_eq_sum_range]))
    (fun _ _ _ ↦ truncArith_apply_of_gt _)
    (fun _ _ ↦ norm_trunc_genDiv_le (Nat.sub_le b a) (by omega) _)
/-- Combined main minor-arc estimate (`thm:main`, `eq:main`) for both signs $\pm a/b$. -/
theorem thm_main {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ), 3 ≤ x → 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖ ≤ M * (x / rt (q : ℝ) + x ^ ((4 : ℝ) / 5) +
          rt (x * (q : ℝ))) * (lg (2 * x)) ^ mainLogExp a b ∧
      ‖expSum ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖ ≤ M * (x / rt (q : ℝ) + x ^ ((4 : ℝ) / 5) +
          rt (x * (q : ℝ))) * (lg (2 * x)) ^ mainLogExp a b := by
  obtain ⟨M₁, hM₁, hpos⟩ := thm_main_pos ha hab; obtain ⟨M₂, hM₂, hneg⟩ := thm_main_neg ha hab
  refine ⟨max M₁ M₂, by positivity, fun x α r q hx hq hcop hα ↦ ?_⟩
  have : 0 ≤ (lg (2 * x)) ^ mainLogExp a b := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have : 0 ≤ mB x q := by positivity
  exact ⟨(hpos x α r q hx hq hcop hα).trans (by gcongr; exact le_max_left _ _),
    (hneg x α r q hx hq hcop hα).trans (by gcongr; exact le_max_right _ _)⟩
private lemma rat_abs_pos_lt_one_decompose {z : ℚ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    1 ≤ z.num.natAbs ∧ z.num.natAbs < z.den ∧ ((z : ℝ) = (z.num.natAbs : ℝ) / (z.den : ℝ) ∨
      (z : ℝ) = (-(z.num.natAbs : ℝ)) / (z.den : ℝ)) := by
  have hd : (0 : ℝ) < z.den := Nat.cast_pos.mpr z.pos
  have hc : (z : ℝ) = (z.num : ℝ) / (z.den : ℝ) := Rat.cast_def z
  refine ⟨Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (abs_pos.mp hz0)), by
    have : |(z : ℝ)| < 1 := by exact_mod_cast hz1
    rw [hc, abs_div, abs_of_pos hd, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
      div_lt_one hd] at this; exact_mod_cast this, ?_⟩
  rcases le_or_gt 0 z.num with h | h
  · left; rw [hc, show (z.num : ℝ) = z.num.natAbs by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]]
  · right; rw [hc, show (z.num : ℝ) = -(z.num.natAbs : ℝ) by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h.le, Int.cast_neg, neg_neg]]
/-- Main minor-arc estimate (`thm:main`) for any rational $z \in \mathbb{Q}$ with $0 < |z| < 1$. -/
theorem thm_main_rat {z : ℚ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ), 3 ≤ x → 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 → ‖expSum ((z : ℝ) : ℂ) x α‖ ≤ M * (x / rt (q : ℝ) +
        x ^ ((4 : ℝ) / 5) + rt (x * (q : ℝ))) * (lg (2 * x)) ^ mainLogExp z.num.natAbs z.den := by
  obtain ⟨ha, hab, hs⟩ := rat_abs_pos_lt_one_decompose hz0 hz1
  obtain ⟨M, hM, hm⟩ := thm_main ha hab; refine ⟨M, hM, fun x α r q hx hq hcop hα ↦ ?_⟩
  rcases hs with h | h <;> rw [h] <;> [exact (hm x α r q hx hq hcop hα).1;
    exact (hm x α r q hx hq hcop hα).2]
/-- Minor-arc logarithmic-saving corollary (`cor:minor`) for $1 \le a < b$ and $A > 0$. -/
theorem cor_minor {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) {A : ℝ} (hA : 0 < A) :
    ∃ x₀ M : ℝ, 3 ≤ x₀ ∧ 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ), x₀ ≤ x → 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 → (lg x) ^ (2 * A + 2 * mainLogExp a b) ≤ (q : ℝ) →
      (q : ℝ) ≤ x / (lg x) ^ (2 * A + 2 * mainLogExp a b) →
      ‖expSum (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖ ≤ M * x / (lg x) ^ A ∧
      ‖expSum ((-(a : ℝ) / (b : ℝ) : ℝ) : ℂ) x α‖ ≤ M * x / (lg x) ^ A := by
  obtain ⟨M₀, hM₀, hmain⟩ := thm_main ha hab
  set C := mainLogExp a b; have hC : 0 < C := mainLogExp_pos a b
  set p := A + C; have hp : 0 < p := add_pos hA hC
  refine ⟨max 3 (Real.exp (100 * p ^ 2)), 3 * M₀ * (2 : ℝ) ^ C, le_max_left _ _, by positivity,
    fun x α r q hx hq hcop hα hq_lo hq_hi ↦ ?_⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx; have hx_pos : 0 < x := by linarith
  set L := lg x; have hL : 0 < L := Real.log_pos (by linarith)
  have hlog : (lg (2 * x)) ^ C ≤ (2 : ℝ) ^ C * L ^ C := (Real.rpow_le_rpow (Real.log_nonneg
    (by linarith)) (lg2x_le hx3) hC.le).trans_eq (Real.mul_rpow zero_le_two hL.le)
  have hdiv : x / L ^ p * L ^ C = x / L ^ A := by
    dsimp only [p]; rw [Real.rpow_add hL, div_mul_eq_mul_div,
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hL _).ne']
  have ht1 : x / rt (q : ℝ) * L ^ C ≤ x / L ^ A := (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hL _) (by
      rw [Real.sqrt_eq_rpow]
      exact (show L ^ p = (L ^ (2 * A + 2 * C)) ^ ((1 : ℝ) / 2) by
        rw [← Real.rpow_mul hL.le]; congr 1; dsimp only [p]; ring).trans_le
        (Real.rpow_le_rpow (by positivity) hq_lo (by norm_num)))) (by positivity)).trans_eq hdiv
  have ht3 : rt (x * (q : ℝ)) * L ^ C ≤ x / L ^ A := (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt (by
      show x * (q : ℝ) ≤ (x / L ^ p) ^ 2
      rw [div_pow, ← Real.rpow_natCast (L ^ p) 2, ← Real.rpow_mul hL.le,
        show p * ((2 : ℕ) : ℝ) = 2 * A + 2 * C by dsimp only [p]; push_cast; ring, sq,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hq_hi hx_pos.le)).trans_eq (Real.sqrt_sq (by positivity)))
    (by positivity)).trans_eq hdiv
  have ht2 : x ^ ((4 : ℝ) / 5) * L ^ C ≤ x / L ^ A := by
    have hu : 100 * p ^ 2 ≤ L := by
      simpa using Real.log_le_log (Real.exp_pos _) ((le_max_right 3 _).trans hx)
    have hle : L ≤ Real.exp (L / (5 * p)) := by
      have hsq := pow_le_pow_left₀ (by positivity) (show L / (10 * p) ≤ Real.exp (L / (10 * p)) by
        linarith [Real.add_one_le_exp (L / (10 * p))]) 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (L / (10 * p)) = L / (5 * p) by
        push_cast; field_simp; ring, div_pow, show (10 * p) ^ 2 = 100 * p ^ 2 by ring] at hsq
      exact ((le_div_iff₀ (by positivity)).mpr (by rw [sq]; nlinarith)).trans hsq
    have hLp : L ^ p ≤ x ^ ((1 : ℝ) / 5) := (Real.rpow_le_rpow hL.le hle hp.le).trans_eq (by
      rw [← Real.exp_mul, show L / (5 * p) * p = L / 5 by field_simp,
        Real.rpow_def_of_pos hx_pos]; dsimp only [L]; congr 1; ring)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL _), mul_assoc, ← Real.rpow_add hL, add_comm C A]
    exact (mul_le_mul_of_nonneg_left hLp (by positivity)).trans_eq (rpow_split hx_pos (by norm_num))
  have hc : M₀ * mB x q * (lg (2 * x)) ^ C ≤ 3 * M₀ * (2 : ℝ) ^ C * x / L ^ A :=
    ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (show mB x q * L ^ C ≤ 3 * (x / L ^ A) by
        dsimp only [mB]; rw [add_mul, add_mul]; linarith)
        (by positivity : 0 ≤ M₀ * (2 : ℝ) ^ C)).trans_eq (by ring))
  obtain ⟨hpos, hneg⟩ := hmain x α r q hx3 hq hcop hα; exact ⟨hpos.trans hc, hneg.trans hc⟩
/-- Minor-arc logarithmic-saving corollary (`cor:minor`) for nonzero rational $z \in (-1, 1)$. -/
theorem cor_minor_rat {z : ℚ} (hz0 : 0 < |z|) (hz1 : |z| < 1) {A : ℝ} (hA : 0 < A) :
    ∃ x₀ M : ℝ, 3 ≤ x₀ ∧ 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ), x₀ ≤ x → 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      (lg x) ^ (2 * A + 2 * mainLogExp z.num.natAbs z.den) ≤ (q : ℝ) →
      (q : ℝ) ≤ x / (lg x) ^ (2 * A + 2 * mainLogExp z.num.natAbs z.den) →
      ‖expSum ((z : ℝ) : ℂ) x α‖ ≤ M * x / (lg x) ^ A := by
  obtain ⟨ha, hab, hs⟩ := rat_abs_pos_lt_one_decompose hz0 hz1
  obtain ⟨x₀, M, hx₀, hM, hc⟩ := cor_minor ha hab hA
  refine ⟨x₀, M, hx₀, hM, fun x α r q hx hq hcop hα hlo hhi ↦ ?_⟩
  rcases hs with h | h <;> rw [h] <;> [exact (hc x α r q hx hq hcop hα hlo hhi).1;
    exact (hc x α r q hx hq hcop hα hlo hhi).2]
/-- Explicit absolute logarithmic exponent $C_0 > 0$ for Theorem `thm:mu`. -/
noncomputable def muLogExp : ℝ := multilinearLogExp 4 5
/-- Definitional equality for `muLogExp`. -/
theorem muLogExp_def : muLogExp = multilinearLogExp 4 5 := by rfl
/-- Endpoint minor-arc exponential sum bound for the Möbius function (`thm:mu`). -/
theorem thm_mu :
    ∃ M : ℝ, 0 < M ∧ ∀ (x α : ℝ) (r : ℤ) (q : ℕ), 3 ≤ x → 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 → ‖∑ n ∈ Icc 1 ⌊x⌋₊,
          ((moebius n : ℤ) : ℂ) * e((n : ℝ) * α)‖ ≤
        M * (x / rt (q : ℝ) + x ^ ((4 : ℝ) / 5) + rt (x * (q : ℝ))) * (lg x) ^ muLogExp := by
  have hdiv : generalizedDivisor ((-(1 : ℕ) / (1 : ℕ) : ℝ) : ℂ) =
      (moebius : ArithmeticFunction ℂ) := by norm_num
  obtain ⟨M₀, hM₀, hbound⟩ := sum_five_multilinear_le (moebius : ArithmeticFunction ℂ)
    (fun m ↦ m.1) (fun m ↦ m.1 + 1) (fun m ↦ hbLambda 1 m.1) muLogExp (fun _ ↦ by omega)
    (fun m ↦ by rw [muLogExp_def]; exact multilinearLogExp_mono (by have := m.2; omega))
    (fun x ↦ truncArith (moebius : ArithmeticFunction ℂ) (x ^ ((1 : ℝ) / 5)))
    (fun x hx _ hn ↦ by
      simpa [hdiv, ← Fin.sum_univ_eq_sum_range] using prop_negative_identity (h := 1) (b := 1)
        le_rfl le_rfl (V := x ^ ((1 : ℝ) / 5)) (Real.one_le_rpow (by linarith) (by norm_num))
        (hb_mem_bound hx hn))
    (fun _ _ _ ↦ truncArith_apply_of_gt _)
    (fun _ _ n ↦ by simpa [hdiv] using norm_trunc_genDiv_le (u := 1) (v := 1) le_rfl le_rfl _ n)
  have hnn : 0 ≤ muLogExp := by
    rw [muLogExp_def, multilinearLogExp_def]
    linarith [le_trans (show 0 ≤ typeIMsLogExp (4 + 5) by rw [typeIMsLogExp_def]; positivity)
      (le_max_left _ (typeIIDivisorLogExp (4 + 5))), Nat.cast_nonneg (α := ℝ) (4 + 5)]
  exact ⟨M₀ * (2 : ℝ) ^ muLogExp, by positivity, fun x α r q hx hq hcop hα ↦
    ((hbound x α r q hx hq hcop hα).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (lg2x_le hx) hnn).trans_eq
        (Real.mul_rpow zero_le_two (Real.log_nonneg (by linarith)))) (by positivity))).trans_eq
      (by ring)⟩
end Papers.arxiv_2608_07198
