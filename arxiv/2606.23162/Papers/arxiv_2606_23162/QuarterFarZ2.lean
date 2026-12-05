module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.MonomialGroup
import Papers.arxiv_2606_23162.MonomialGroupStruct
import Papers.arxiv_2606_23162.QuarterFarZ4
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp `1 / 4`-Farness for `ℤ_2^{2m-1}` vs Non-Isomorphic Abelian Groups (Intro Theorem 1.4)

Proves `z2Odd_vs_nonIso_abelian_quarter_far` and `z2Odd_vs_evenRank_quarter_far` using
`fourier_agreement_bound` and elementary trigonometric bounds on `∑ |cos(2πj/d)|`.

## Main results

* `z2Odd_vs_nonIso_abelian_quarter_far`: `1 / 4`-farness for `ℤ_2^{2m-1}` vs non-isomorphic
  abelian groups of order `2^{2m-1}`.
* `z2Odd_vs_evenRank_quarter_far`: `ℤ_2^{2m-1}` is `1 / 4`-far from `evenRankClass`.
-/

public section

namespace Papers.arxiv_2606_23162

open Finset

/-- Partitioning a finset by a predicate and its negation preserves total cardinality. -/
private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-! ### Sharp `1 / 4`-Farness for `ℤ_2^{2m-1}` vs Non-Isomorphic Abelian Groups (Intro Thm 1.4) -/

/-- Exact trigonometric bound: for every `d` divisible by `4` (`d > 0`),
`∑_{j : Fin d} |cos (2π j / d)| ≤ (2 / 3) * d`. -/
private theorem sum_abs_cos_zmod_le {d : ℕ} (hd : 4 ∣ d) (hd_pos : 0 < d) :
    (∑ j : Fin d, |Real.cos (2 * Real.pi * (j.val : ℝ) / (d : ℝ))|) ≤ (2 / 3 : ℝ) * (d : ℝ) := by
  obtain ⟨k, rfl⟩ := hd
  have hk_pos : 0 < k := by omega
  let θ : ℝ := Real.pi / (4 * (k : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp only [θ]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hquad :
      (∑ j : Fin (4 * k), |Real.cos (2 * Real.pi * (j.val : ℝ) / ((4 * k : ℕ) : ℝ))|) =
        4 * (∑ r : Fin k, Real.cos (2 * (r.val : ℝ) * θ)) - 2 := by
    let e4 : Fin (4 * k) ≃ Fin 4 × Fin k := finProdFinEquiv.symm
    rw [← Equiv.sum_comp e4.symm, Fintype.sum_prod_type]
    have hval_e4 : ∀ (q : Fin 4) (r : Fin k), (e4.symm (q, r)).val = q.val * k + r.val := by
      intro q r; simp [e4]; ring
    have hangle : ∀ (q : Fin 4) (r : Fin k),
        2 * Real.pi * ((e4.symm (q, r)).val : ℝ) / ((4 * k : ℕ) : ℝ) =
          (q.val : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ := by
      intro q r; rw [hval_e4]; dsimp only [θ]; push_cast
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
      field_simp; ring
    simp_rw [hangle]
    rw [Fin.sum_univ_four]
    have hcos_nn : ∀ r : Fin k, 0 ≤ Real.cos (2 * (r.val : ℝ) * θ) := by
      intro r
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have : 0 ≤ 2 * (r.val : ℝ) * θ := by positivity
        linarith [Real.pi_pos]
      · dsimp only [θ]
        have hr : (r.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt r.isLt
        have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        rw [show 2 * (r.val : ℝ) * (Real.pi / (4 * (k : ℝ))) =
            ((r.val : ℝ) / (k : ℝ)) * (Real.pi / 2) by field_simp; ring]
        have hdiv : (r.val : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_posR).mpr hr
        nlinarith [Real.pi_pos]
    have hsin_nn : ∀ r : Fin k, 0 ≤ Real.sin (2 * (r.val : ℝ) * θ) := by
      intro r
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      dsimp only [θ]
      have hr : (r.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt r.isLt
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      rw [show 2 * (r.val : ℝ) * (Real.pi / (4 * (k : ℝ))) =
          ((r.val : ℝ) / (k : ℝ)) * (Real.pi / 2) by field_simp; ring]
      have hdiv : (r.val : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_posR).mpr hr
      nlinarith [Real.pi_pos]
    have hq0 : (∑ r : Fin k, |Real.cos ((0 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ)|) =
        ∑ r : Fin k, Real.cos (2 * (r.val : ℝ) * θ) :=
      Finset.sum_congr rfl fun r _ => by rw [zero_mul, zero_add, abs_of_nonneg (hcos_nn r)]
    have hq1 : (∑ r : Fin k, |Real.cos ((1 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ)|) =
        ∑ r : Fin k, Real.sin (2 * (r.val : ℝ) * θ) :=
      Finset.sum_congr rfl fun r _ => by
        rw [one_mul, add_comm, Real.cos_add_pi_div_two, abs_neg, abs_of_nonneg (hsin_nn r)]
    have hq2 : (∑ r : Fin k, |Real.cos ((2 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ)|) =
        ∑ r : Fin k, Real.cos (2 * (r.val : ℝ) * θ) :=
      Finset.sum_congr rfl fun r _ => by
        rw [show (2 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ = 2 * (r.val : ℝ) * θ + Real.pi by
          ring, Real.cos_add_pi, abs_neg, abs_of_nonneg (hcos_nn r)]
    have hq3 : (∑ r : Fin k, |Real.cos ((3 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ)|) =
        ∑ r : Fin k, Real.sin (2 * (r.val : ℝ) * θ) :=
      Finset.sum_congr rfl fun r _ => by
        rw [show (3 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ =
            (2 * (r.val : ℝ) * θ + Real.pi / 2) + Real.pi by ring,
          Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg, abs_of_nonneg (hsin_nn r)]
    have hsin_eq_cos : (∑ r : Fin k, Real.sin (2 * (r.val : ℝ) * θ)) =
        (∑ r : Fin k, Real.cos (2 * (r.val : ℝ) * θ)) - 1 := by
      have h0_mem : (⟨0, hk_pos⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem]
      simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, Real.cos_zero, zero_add]
      have hbij_sum :
          (∑ r ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, hk_pos⟩,
            Real.sin (2 * (r.val : ℝ) * θ)) =
          ∑ r ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, hk_pos⟩,
            Real.cos (2 * (r.val : ℝ) * θ) := by
        refine Finset.sum_bij (fun r hr => ⟨k - r.val, by
            have hne : r ≠ ⟨0, hk_pos⟩ := (Finset.mem_erase.mp hr).1
            have : r.val ≠ 0 := fun h => hne (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro r hr
          have hlt := r.isLt
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
          have hv : k - r.val = 0 := congrArg Fin.val h
          omega
        · intro r₁ _ r₂ _ hEq
          have hv : k - r₁.val = k - r₂.val := congrArg Fin.val hEq
          have := r₁.isLt; have := r₂.isLt; exact Fin.ext (by omega)
        · intro r hr
          have hne : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
          have hlt := r.isLt
          refine ⟨⟨k - r.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
          have hv : k - r.val = 0 := congrArg Fin.val h
          omega
        · intro r _
          have hsub : ((k - r.val : ℕ) : ℝ) = (k : ℝ) - (r.val : ℝ) :=
            Nat.cast_sub (le_of_lt r.isLt)
          change Real.sin (2 * (r.val : ℝ) * θ) = Real.cos (2 * ((k - r.val : ℕ) : ℝ) * θ)
          rw [hsub]
          have harg : 2 * ((k : ℝ) - (r.val : ℝ)) * θ = Real.pi / 2 - 2 * (r.val : ℝ) * θ := by
            dsimp only [θ]
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
            field_simp; ring
          rw [harg, Real.cos_pi_div_two_sub]
      rw [hbij_sum]; ring
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    change (∑ r : Fin k, |Real.cos ((0 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ)|) +
      (∑ r : Fin k, |Real.cos ((1 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ)|) +
      (∑ r : Fin k, |Real.cos ((2 : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ)|) +
      (∑ r : Fin k, |Real.cos (((3 : Fin 4).val : ℝ) * (Real.pi / 2) + 2 * (r.val : ℝ) * θ)|) = _
    have h3val : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
    rw [h3val, hq0, hq1, hq2, hq3, hsin_eq_cos]; ring
  have htele : 2 * Real.sin θ * (∑ r : Fin k, Real.cos (2 * (r.val : ℝ) * θ)) =
      Real.cos θ + Real.sin θ := by
    have hstep : ∀ n : ℕ, 2 * Real.sin θ * (∑ r ∈ Finset.range n, Real.cos (2 * (r : ℝ) * θ)) =
        Real.sin ((2 * (n : ℝ) - 1) * θ) + Real.sin θ := by
      intro n
      induction n with
      | zero => simp [Real.sin_neg]
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hprod_to_sum : 2 * Real.sin θ * Real.cos (2 * (n : ℝ) * θ) =
            Real.sin ((2 * ((n + 1 : ℕ) : ℝ) - 1) * θ) - Real.sin ((2 * (n : ℝ) - 1) * θ) := by
          have ha : (2 * ((n + 1 : ℕ) : ℝ) - 1) * θ = 2 * (n : ℝ) * θ + θ := by push_cast; ring
          have hb : (2 * (n : ℝ) - 1) * θ = 2 * (n : ℝ) * θ - θ := by ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        linarith
    rw [Fin.sum_univ_eq_sum_range (fun r => Real.cos (2 * (r : ℝ) * θ)) k, hstep k]
    have harg : (2 * (k : ℝ) - 1) * θ = Real.pi / 2 - θ := by
      dsimp only [θ]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
      field_simp; ring
    rw [harg, Real.sin_pi_div_two_sub]
  have hsum_exact :
      (∑ j : Fin (4 * k), |Real.cos (2 * Real.pi * (j.val : ℝ) / ((4 * k : ℕ) : ℝ))|) =
        2 * Real.cos θ / Real.sin θ := by
    rw [hquad, eq_div_iff (ne_of_gt hsin_pos)]
    linarith
  rw [hsum_exact, div_le_iff₀ hsin_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have htan : θ ≤ Real.tan θ := Real.le_tan hθ_pos.le hθ_lt
  have hθ_cos_le_sin : θ * Real.cos θ ≤ Real.sin θ := by
    rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos] at htan
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h4kθ : ((4 * k : ℕ) : ℝ) * θ = Real.pi := by
    dsimp only [θ]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
    push_cast; field_simp
  have hmul : 2 * (θ * Real.cos θ) ≤ (2 / 3 : ℝ) * Real.pi * Real.sin θ := by nlinarith
  have hstep2 : (2 * Real.cos θ) * θ ≤ ((2 / 3 : ℝ) * ((4 * k : ℕ) : ℝ) * Real.sin θ) * θ := by
    calc (2 * Real.cos θ) * θ = 2 * (θ * Real.cos θ) := by ring
      _ ≤ (2 / 3 : ℝ) * Real.pi * Real.sin θ := hmul
      _ = ((2 / 3 : ℝ) * ((4 * k : ℕ) : ℝ) * Real.sin θ) * θ := by rw [← h4kθ]; ring
  exact le_of_mul_le_mul_right hstep2 hθ_pos

/-- Exact sum for `d = 4`: `∑_{j : Fin 4} |cos (2π j / 4)| = 2`. -/
private theorem sum_abs_cos_four :
    (∑ j : Fin 4, |Real.cos (2 * Real.pi * (j.val : ℝ) / 4)|) = 2 := by
  rw [Fin.sum_univ_four]
  have h0 : 2 * Real.pi * ((0 : Fin 4).val : ℝ) / 4 = 0 := by norm_num
  have h1 : 2 * Real.pi * ((1 : Fin 4).val : ℝ) / 4 = Real.pi / 2 := by norm_num; ring
  have h2 : 2 * Real.pi * ((2 : Fin 4).val : ℝ) / 4 = Real.pi := by norm_num; ring
  have h3 : 2 * Real.pi * ((3 : Fin 4).val : ℝ) / 4 = Real.pi / 2 + Real.pi := by norm_num; ring
  rw [h0, h1, h2, h3, Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, Real.cos_add_pi,
    Real.cos_pi_div_two]
  norm_num

/-- Standard character table on a finite product of cyclic groups `∀ i : Fin r, ZMod (n i)`. -/
private noncomputable def piZModChar {r : ℕ} (n : Fin r → ℕ)
    (a x : ∀ i : Fin r, ZMod (n i)) : ℂ :=
  ∏ i : Fin r,
    Complex.exp (2 * Real.pi * Complex.I * (((a i).val * (x i).val : ℕ) : ℂ) / (n i : ℂ))

/-- Equidistribution bound for `∑ x, |(piZModChar n a x).re|` when `n i` are powers of `2` and
`2 * a ≠ 0` (so `addOrderOf a` is a multiple of `4`). -/
private theorem piZModChar_real_sum_bound {r M : ℕ} {n : Fin r → ℕ}
    (hn1 : ∀ i : Fin r, 1 < n i) [∀ i : Fin r, NeZero (n i)]
    (hprod : ∏ i : Fin r, n i = 2 ^ M)
    (hψ_add : ∀ a x y, piZModChar n a (x + y) = piZModChar n a x * piZModChar n a y)
    (hψ_sym : ∀ a x, piZModChar n a x = piZModChar n x a)
    (hψ_zero : ∀ x, piZModChar n 0 x = 1)
    (hψ_orthog : ∀ a, (∑ x, piZModChar n a x) =
      if a = 0 then (Fintype.card (∀ i, ZMod (n i)) : ℂ) else 0)
    (a : ∀ i : Fin r, ZMod (n i)) (hex_i : ∃ i₀ : Fin r, 2 * a i₀ ≠ 0) :
    (∑ x : ∀ i : Fin r, ZMod (n i), |(piZModChar n a x).re|) ≤
      (if addOrderOf a = 4 then (1 / 2 : ℝ) else (2 / 3 : ℝ)) * ((2 ^ M : ℕ) : ℝ) := by
  classical
  let ι := Fin r
  let A := ∀ i : ι, ZMod (n i)
  let N : ℕ := 2 ^ M
  have hcardA : Fintype.card A = N := by
    change Fintype.card (∀ i : Fin r, ZMod (n i)) = 2 ^ M
    rw [Fintype.card_pi, Finset.prod_congr rfl fun i _ => ZMod.card (n i), hprod]
  let ψ := piZModChar n
  have hψ_add' : ∀ a x y : A, ψ a (x + y) = ψ a x * ψ a y := hψ_add
  have hψ_sym' : ∀ a x : A, ψ a x = ψ x a := hψ_sym
  have hψ_zero' : ∀ x : A, ψ 0 x = 1 := hψ_zero
  have hψ_orthog' : ∀ a : A, (∑ x : A, ψ a x) = if a = 0 then (Fintype.card A : ℂ) else 0 :=
    hψ_orthog
  set d : ℕ := addOrderOf a with hd_def
  have hd_pos : 0 < d := (isOfFinAddOrder_of_finite a).addOrderOf_pos
  have hd_dvd_N : d ∣ N := by rw [← hcardA]; exact addOrderOf_dvd_card (x := a)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd_N
  have hd_ge4 : 4 ∣ d := by
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hd_le2 : d ∣ 2 := by rw [hk]; exact pow_dvd_pow 2 (by omega : k ≤ 1)
      have h2a : 2 • a = 0 := by
        obtain ⟨q, hq⟩ := hd_le2
        have h1 : 2 • a = q • (d • a) := by rw [← mul_nsmul', mul_comm, ← hq]
        rw [h1, addOrderOf_nsmul_eq_zero, smul_zero]
      obtain ⟨i₀, hi₀⟩ := hex_i
      have h2i : (2 : ℕ) • a i₀ = 0 := congrFun h2a i₀
      rw [nsmul_eq_mul, Nat.cast_ofNat] at h2i
      exact hi₀ h2i
    rw [hk]; exact pow_dvd_pow 2 hk2
  have hψ_nsmul : ∀ (t : ℕ) (x : A), ψ (t • a) x = (ψ a x) ^ t := by
    intro t x
    induction t with
    | zero => rw [zero_smul, pow_zero, hψ_zero']
    | succ t ih =>
      rw [succ_nsmul, hψ_sym' (t • a + a) x, hψ_add', hψ_sym' x (t • a), hψ_sym' x a, ih, pow_succ]
  have hψ_d : ∀ x : A, (ψ a x) ^ d = 1 := fun x => by
    rw [← hψ_nsmul, addOrderOf_nsmul_eq_zero, hψ_zero']
  let ζ (u : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) / (d : ℂ))
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hζ_inj : ∀ r₁ r₂ : Fin d, ζ r₁.val = ζ r₂.val → r₁ = r₂ := by
    intro r₁ r₂ hEq
    have hdiv_eq :
        Complex.exp (2 * Real.pi * Complex.I * ((r₁.val : ℤ) - (r₂.val : ℤ)) / (d : ℂ)) = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((r₁.val : ℤ) - (r₂.val : ℤ)) / (d : ℂ) =
          2 * Real.pi * Complex.I * (r₁.val : ℂ) / (d : ℂ) -
          2 * Real.pi * Complex.I * (r₂.val : ℂ) / (d : ℂ) := by push_cast; ring
      rw [harg, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      exact hEq
    rw [Complex.exp_eq_one_iff] at hdiv_eq
    obtain ⟨q, hq⟩ := hdiv_eq
    have hEq1 : (((r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ℂ) / (d : ℂ) = (q : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc (2 * Real.pi * Complex.I) * ((((r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ℂ) / (d : ℂ))
          = 2 * Real.pi * Complex.I * ((r₁.val : ℤ) - (r₂.val : ℤ)) / (d : ℂ) := by push_cast; ring
        _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
        _ = _ := by ring
    have hZ : (r₁.val : ℤ) - (r₂.val : ℤ) = q * (d : ℤ) := by
      have hC : (((r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ℂ) = (q : ℂ) * (d : ℂ) := by
        rwa [div_eq_iff hd_ne] at hEq1
      exact_mod_cast hC
    have h1 := r₁.isLt; have h2 := r₂.isLt
    have hq0 : q = 0 := by nlinarith
    have hval_eq : (r₁.val : ℤ) = (r₂.val : ℤ) := by nlinarith
    exact Fin.ext (by exact_mod_cast hval_eq)
  have hζ_mem : ∀ x : A, ∃ u : Fin d, ψ a x = ζ u.val := by
    intro x
    let Mx : ℕ := ∑ i : ι, (N / n i) * ((a i).val * (x i).val)
    have hN_pos : 0 < N := by positivity
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    have hψ_Mx : ψ a x = Complex.exp (2 * Real.pi * Complex.I * (Mx : ℂ) / (N : ℂ)) := by
      simp only [ψ, piZModChar, ← Complex.exp_sum]
      congr 1
      simp only [Mx, Nat.cast_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hni_dvd : n i ∣ N := by
        change n i ∣ 2 ^ M
        rw [← hprod]; exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
      have hni_ne : (n i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn1 i; omega)
      have hmul_div : ((N / n i : ℕ) : ℂ) * (n i : ℂ) = (N : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel hni_dvd
      push_cast
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hni_ne hN_ne]
      calc 2 * Real.pi * Complex.I * ((a i).val * (x i).val) * (N : ℂ)
          = 2 * Real.pi * Complex.I * ((a i).val * (x i).val) *
              (((N / n i : ℕ) : ℂ) * (n i : ℂ)) := by rw [hmul_div]
        _ = 2 * Real.pi * Complex.I * (((N / n i : ℕ) : ℂ) * ((a i).val * (x i).val)) *
              (n i : ℂ) := by ring
    have hpow1 : Complex.exp (2 * Real.pi * Complex.I * ((d * Mx : ℕ) : ℂ) / (N : ℂ)) = 1 := by
      have h1 := hψ_d x
      rw [hψ_Mx, ← Complex.exp_nat_mul] at h1
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I * (Mx : ℂ) / (N : ℂ)) =
          2 * Real.pi * Complex.I * ((d * Mx : ℕ) : ℂ) / (N : ℂ) := by push_cast; ring
      rwa [← harg]
    rw [Complex.exp_eq_one_iff] at hpow1
    obtain ⟨q, hq⟩ := hpow1
    have hEq1 : (((d * Mx : ℕ) : ℂ) / (N : ℂ)) = (q : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc (2 * Real.pi * Complex.I) * (((d * Mx : ℕ) : ℂ) / (N : ℂ))
          = 2 * Real.pi * Complex.I * ((d * Mx : ℕ) : ℂ) / (N : ℂ) := by ring
        _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
        _ = _ := by ring
    have hZ : ((d * Mx : ℕ) : ℤ) = q * (N : ℤ) := by
      have hC : ((d * Mx : ℕ) : ℂ) = (q : ℂ) * (N : ℂ) := by rwa [div_eq_iff hN_ne] at hEq1
      exact_mod_cast hC
    obtain ⟨Q, hQ⟩ := hd_dvd_N
    have hQ_pos : 0 < Q := by
      by_contra h0; have : Q = 0 := by omega
      rw [this, mul_zero] at hQ; omega
    have hq_nn : 0 ≤ q := by nlinarith
    lift q to ℕ using hq_nn
    have hMx_eq : Mx = q * Q := by
      have hNat : d * Mx = q * (d * Q) := by rw [← hQ]; exact_mod_cast hZ
      have : d * Mx = d * (q * Q) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
    refine ⟨⟨q % d, Nat.mod_lt q hd_pos⟩, ?_⟩
    rw [hψ_Mx]
    have harg : 2 * Real.pi * Complex.I * (Mx : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * ((q % d : ℕ) : ℂ) / (d : ℂ) +
          (((q / d : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hMx_eq, hQ]
      have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ_pos)
      have hdm : (q : ℂ) = (d : ℂ) * ((q / d : ℕ) : ℂ) + ((q % d : ℕ) : ℂ) := by
        exact_mod_cast (Nat.div_add_mod q d).symm
      rw [Nat.cast_mul, Nat.cast_mul, Int.cast_natCast, hdm]
      field_simp; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfiber_card : ∀ u : Fin d,
      (Finset.univ.filter fun x : A => ψ a x = ζ u.val).card = N / d := by
    intro u
    have hsum_ind : ∀ x : A,
        (∑ t : Fin d, (ψ a x) ^ t.val * (ζ u.val) ^ (d - t.val)) =
          if ψ a x = ζ u.val then (d : ℂ) else 0 := by
      intro x
      obtain ⟨s, hs⟩ := hζ_mem x
      rw [hs]
      have hterm : ∀ t : Fin d,
          (ζ s.val) ^ t.val * (ζ u.val) ^ (d - t.val) =
            Complex.exp (2 * Real.pi * Complex.I * (((s.val : ℤ) - (u.val : ℤ)) : ℂ) / (d : ℂ)) ^
              t.val := by
        intro t
        have hζd : (ζ u.val) ^ d = 1 := by
          dsimp only [ζ]; rw [← Complex.exp_nat_mul]
          have harg : (d : ℂ) * (2 * Real.pi * Complex.I * (u.val : ℂ) / (d : ℂ)) =
              ((u.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        have hpow_sub : (ζ u.val) ^ (d - t.val) = (ζ u.val) ^ (-(t.val : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          exact eq_inv_of_mul_eq_one_left
            (by rw [← pow_add, Nat.sub_add_cancel (le_of_lt t.isLt), hζd])
        rw [hpow_sub, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow]
        congr 1
        dsimp only [ζ]
        rw [← Complex.exp_sub]
        congr 1; push_cast; ring
      simp_rw [hterm]
      by_cases hsr : s = u
      · subst hsr
        simp only [sub_self, mul_zero, zero_div, Complex.exp_zero, one_pow,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ite_true]
      · have hne : ζ s.val ≠ ζ u.val := fun h => hsr (hζ_inj s u h)
        simp only [hne, ↓reduceIte]
        set ω := Complex.exp (2 * Real.pi * Complex.I * (((s.val : ℤ) - (u.val : ℤ)) : ℂ) / (d : ℂ))
        have hω_ne1 : ω ≠ 1 := by
          intro h1
          have hdiv : ζ s.val / ζ u.val = 1 := by
            dsimp only [ζ]; rw [← Complex.exp_sub]
            convert h1 using 2; push_cast; ring
          exact hne ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hdiv)
        have hω_d : ω ^ d = 1 := by
          dsimp only [ω]; rw [← Complex.exp_nat_mul]
          have harg : (d : ℂ) *
              (2 * Real.pi * Complex.I * (((s.val : ℤ) - (u.val : ℤ)) : ℂ) / (d : ℂ)) =
              (((s.val : ℤ) - (u.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j) d]
        have hgeom := mul_geom_sum ω d
        rw [hω_d, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne1)
    have hdouble :
        ((Finset.univ.filter fun x : A => ψ a x = ζ u.val).card : ℂ) * (d : ℂ) = (N : ℂ) := by
      have hL : ((Finset.univ.filter fun x : A => ψ a x = ζ u.val).card : ℂ) * (d : ℂ) =
          ∑ x : A, (if ψ a x = ζ u.val then (d : ℂ) else 0) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hL]
      simp_rw [← hsum_ind]
      rw [Finset.sum_comm]
      have hzero_term : ∀ t : Fin d,
          (∑ x : A, (ψ a x) ^ t.val * (ζ u.val) ^ (d - t.val)) =
            if t.val = 0 then (N : ℂ) else 0 := by
        intro t
        rw [← Finset.sum_mul]
        have hsum_t : (∑ x : A, (ψ a x) ^ t.val) = ∑ x : A, ψ (t.val • a) x :=
          Finset.sum_congr rfl fun x _ => (hψ_nsmul t.val x).symm
        rw [hsum_t, hψ_orthog']
        by_cases ht0 : t.val = 0
        · have hta0 : t.val • a = 0 := by rw [ht0, zero_smul]
          have hζd : (ζ u.val) ^ (d - t.val) = 1 := by
            rw [ht0, Nat.sub_zero]; dsimp only [ζ]; rw [← Complex.exp_nat_mul]
            have harg : (d : ℂ) * (2 * Real.pi * Complex.I * (u.val : ℂ) / (d : ℂ)) =
                ((u.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp
            rw [harg, Complex.exp_int_mul_two_pi_mul_I]
          rw [hta0, hζd, hcardA]
          simp [ht0]
        · have hta_ne0 : t.val • a ≠ 0 := fun h0 => by
            have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
            have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdvd
            have hlt := t.isLt
            omega
          simp only [ht0, hta_ne0, ↓reduceIte, zero_mul]
      simp_rw [hzero_term]
      have h0_mem : (⟨0, hd_pos⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
      · simp
      · intro t _ hne
        have htne : t.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [htne]
      · intro h; exact absurd h0_mem h
    have hNat : (Finset.univ.filter fun x : A => ψ a x = ζ u.val).card * d = N := by
      exact_mod_cast hdouble
    rw [← hNat, Nat.mul_div_cancel _ hd_pos]
  have hsum_part : (∑ x : A, |(ψ a x).re|) =
      ((N / d : ℕ) : ℝ) * ∑ u : Fin d, |Real.cos (2 * Real.pi * (u.val : ℝ) / (d : ℝ))| := by
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset (Fin d)))
      (g := fun x => Classical.choose (hζ_mem x))
      (f := fun x => |(ψ a x).re|) (fun _ _ => Finset.mem_univ _)
    rw [← hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hfib_eq : (Finset.univ.filter fun x : A => Classical.choose (hζ_mem x) = u) =
        Finset.univ.filter fun x : A => ψ a x = ζ u.val := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      have hspec := Classical.choose_spec (hζ_mem x)
      exact ⟨fun h => by rw [hspec, h], fun h => hζ_inj _ _ (hspec.symm.trans h)⟩
    rw [hfib_eq]
    have hcongr : ∀ x ∈ (Finset.univ.filter fun x : A => ψ a x = ζ u.val),
        |(ψ a x).re| = |Real.cos (2 * Real.pi * (u.val : ℝ) / (d : ℝ))| := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
      have harg : 2 * Real.pi * Complex.I * (u.val : ℂ) / (d : ℂ) =
          ((2 * Real.pi * (u.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp only [ζ, harg, Complex.exp_ofReal_mul_I_re]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfiber_card u, nsmul_eq_mul]
  rw [hsum_part]
  have hNd_mul : ((N / d : ℕ) : ℝ) * (d : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd_dvd_N
  split_ifs with hd4
  · have hd_eq4 : d = 4 := hd4
    rw [hd_eq4]
    have h4 := sum_abs_cos_four
    have : (∑ u : Fin 4, |Real.cos (2 * Real.pi * (u.val : ℝ) / ((4 : ℕ) : ℝ))|) = 2 := by
      simpa only [Nat.cast_ofNat] using h4
    rw [this]
    rw [hd_eq4] at hNd_mul
    linarith [show ((N / 4 : ℕ) : ℝ) * 4 = (N : ℝ) by simpa using hNd_mul]
  · have hle := sum_abs_cos_zmod_le hd_ge4 hd_pos
    have hnn : (0 : ℝ) ≤ ((N / d : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((N / d : ℕ) : ℝ) * ∑ u : Fin d, |Real.cos (2 * Real.pi * (u.val : ℝ) / (d : ℝ))|
        ≤ ((N / d : ℕ) : ℝ) * ((2 / 3 : ℝ) * (d : ℝ)) := mul_le_mul_of_nonneg_left hle hnn
      _ = (2 / 3 : ℝ) * (((N / d : ℕ) : ℝ) * (d : ℝ)) := by ring
      _ = (2 / 3 : ℝ) * (N : ℝ) := by rw [hNd_mul]

/-- **Sharp `1 / 4`-Farness for `ℤ_2^{2m-1}` vs any non-isomorphic abelian group of order
`2^{2m-1}`** (supporting Intro Theorem 1.4 for all `ε < 1 / 4`, `main.tex:98`):
for every `m ≥ 1`, every finite abelian group `B` of cardinality `2^{2m-1}` not isomorphic to
`Fin (2 * m - 1) → Multiplicative (ZMod 2)` satisfies `dist(B, ℤ_2^{2m-1}) ≥ 1 / 4`. -/
theorem z2Odd_vs_nonIso_abelian_quarter_far {m : ℕ} (hm : 1 ≤ m)
    {B : Type*} [Fintype B] [CommGroup B]
    (hcardB : Fintype.card B = 2 ^ (2 * m - 1))
    (hnoniso : IsEmpty (B ≃* (Fin (2 * m - 1) → Multiplicative (ZMod 2))))
    (f : B ≃ (Fin (2 * m - 1) → Multiplicative (ZMod 2))) :
    (1 / 4 : ℝ) * ((2 ^ (2 * m - 1) : ℕ) : ℝ) ^ 2 ≤
      ((Finset.univ.filter fun p : B × B => f (p.1 * p.2) ≠ f p.1 * f p.2).card : ℝ) := by
  classical
  obtain ⟨r, n, hn2, _, ⟨eB⟩⟩ := commGroup_equiv_prod_zmod_of_finite B
  let ι := Fin r
  have hn1 : ∀ i : ι, 1 < n i := fun i => by have := hn2 i; omega
  let _ : ∀ i : ι, NeZero (n i) := fun i => ⟨by have := hn1 i; omega⟩
  let A := ∀ i : ι, ZMod (n i)
  let eqBA : B ≃ A := eB.toEquiv.trans (Equiv.piCongrRight fun _ => Multiplicative.toAdd)
  let g : A ≃ (Fin (2 * m - 1) → ZMod 2) :=
    eqBA.symm.trans (f.trans (Equiv.piCongrRight fun _ => Multiplicative.toAdd))
  have hg_count :
      (Finset.univ.filter fun p : B × B => f (p.1 * p.2) ≠ f p.1 * f p.2).card =
      (Finset.univ.filter fun p : A × A => g (p.1 + p.2) ≠ g p.1 + g p.2).card := by
    refine Finset.card_bij (fun p _ => (eqBA p.1, eqBA p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      intro hEq; apply hp
      have heq_add : eqBA (p.1 * p.2) = eqBA p.1 + eqBA p.2 := by
        ext i; simp [eqBA, map_mul]; rfl
      rw [← heq_add] at hEq
      ext j
      apply Multiplicative.toAdd.injective
      have hj := congrFun hEq j
      have hl : g (eqBA (p.1 * p.2)) j = Multiplicative.toAdd (f (p.1 * p.2) j) := by
        simp [g]
      have hr : (g (eqBA p.1) + g (eqBA p.2)) j =
          Multiplicative.toAdd (f p.1 j) + Multiplicative.toAdd (f p.2 j) := by
        simp [g]
      rw [hl, hr] at hj
      rw [Pi.mul_apply, toAdd_mul]
      exact hj
    · intro p₁ _ p₂ _ hEq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact Prod.ext (eqBA.injective h1) (eqBA.injective h2)
    · intro q hq
      refine ⟨(eqBA.symm q.1, eqBA.symm q.2), ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      intro hEq; apply hq
      have heq_add : eqBA (eqBA.symm q.1 * eqBA.symm q.2) = q.1 + q.2 := by
        ext i; simp [eqBA, map_mul]; rfl
      ext j
      have hj := congrArg (fun x => Multiplicative.toAdd (x j)) hEq
      simp only [Pi.mul_apply, toAdd_mul] at hj
      have h1 : g (q.1 + q.2) j = Multiplicative.toAdd (f (eqBA.symm q.1 * eqBA.symm q.2) j) := by
        rw [← heq_add]; simp [g]
      have h2 : (g q.1 + g q.2) j =
          Multiplicative.toAdd (f (eqBA.symm q.1) j) +
            Multiplicative.toAdd (f (eqBA.symm q.2) j) := by
        simp [g]
      rw [h1, h2, hj]
  rw [hg_count]
  set N : ℕ := 2 ^ (2 * m - 1) with hN_def
  have hcardA : Fintype.card A = N := by rw [← Fintype.card_congr eqBA, hcardB]
  have hprod_n : ∏ i : ι, n i = N := by
    have := hcardA
    rwa [Fintype.card_pi, Finset.prod_congr rfl fun i _ => ZMod.card (n i)] at this
  have hn_pow2 : ∀ i : ι, ∃ e : ℕ, 1 ≤ e ∧ n i = 2 ^ e := by
    intro i
    have hdvd : n i ∣ 2 ^ (2 * m - 1) := by
      rw [← hN_def, ← hprod_n]; exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have he1 : 1 ≤ e := by
      by_contra h0; have : e = 0 := by omega
      rw [this, pow_zero] at he; have := hn1 i; omega
    exact ⟨e, he1, he⟩
  have hex4 : ∃ i₀ : ι, 4 ∣ n i₀ := by
    by_contra hall
    push Not at hall
    have hall2 : ∀ i : ι, n i = 2 := by
      intro i; obtain ⟨e, he1, he⟩ := hn_pow2 i
      have he_le1 : e ≤ 1 := by
        by_contra hge; apply hall i; rw [he]; exact pow_dvd_pow 2 (by omega : 2 ≤ e)
      have : e = 1 := by omega
      rw [he, this, pow_one]
    have hcard_ι : Fintype.card ι = 2 * m - 1 := by
      have h2 : 2 ^ Fintype.card ι = 2 ^ (2 * m - 1) := by
        calc 2 ^ Fintype.card ι = ∏ _i : ι, 2 := by rw [Finset.prod_const, Finset.card_univ]
          _ = ∏ i : ι, n i := Finset.prod_congr rfl fun i _ => (hall2 i).symm
          _ = 2 ^ (2 * m - 1) := hprod_n
      exact Nat.pow_right_injective (by decide : 1 < 2) h2
    let eι : ι ≃ Fin (2 * m - 1) := Fintype.equivFinOfCardEq hcard_ι
    let iso1 : (∀ i : ι, Multiplicative (ZMod (n i))) ≃* (ι → Multiplicative (ZMod 2)) :=
      MulEquiv.piCongrRight fun i =>
        { toEquiv := Multiplicative.ofAdd.symm.trans
            ((ZMod.ringEquivCongr (hall2 i)).toAddEquiv.toEquiv.trans Multiplicative.ofAdd)
          map_mul' := fun x y => by
            change Multiplicative.ofAdd ((ZMod.ringEquivCongr (hall2 i))
                (Multiplicative.toAdd (x * y))) =
              Multiplicative.ofAdd ((ZMod.ringEquivCongr (hall2 i)) (Multiplicative.toAdd x)) *
              Multiplicative.ofAdd ((ZMod.ringEquivCongr (hall2 i)) (Multiplicative.toAdd y))
            rw [toAdd_mul, map_add, ofAdd_add] }
    let iso2 : (ι → Multiplicative (ZMod 2)) ≃* (Fin (2 * m - 1) → Multiplicative (ZMod 2)) :=
      { toEquiv := Equiv.arrowCongr eι (Equiv.refl _)
        map_mul' := fun _ _ => rfl }
    exact hnoniso.false ((eB.trans iso1).trans iso2)
  -- Concrete character table ψ on A.
  let ψ : A → A → ℂ := piZModChar n
  have hψ_add : ∀ a x y : A, ψ a (x + y) = ψ a x * ψ a y := by
    intro a x y
    simp only [ψ, piZModChar, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Complex.exp_add]
    have hmod : ((a i).val * ((x + y) i).val : ℤ) ≡
        ((a i).val * (x i).val + (a i).val * (y i).val : ℤ) [ZMOD (n i : ℤ)] := by
      have hcast : (((a i).val * ((x + y) i).val : ℕ) : ZMod (n i)) =
          (((a i).val * (x i).val + (a i).val * (y i).val : ℕ) : ZMod (n i)) := by
        push_cast; simp only [ZMod.natCast_zmod_val]; change a i * (x i + y i) = _; ring
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hcast)
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hdiff : (2 * Real.pi * Complex.I * (((a i).val * ((x + y) i).val : ℕ) : ℂ) / (n i : ℂ)) =
        (2 * Real.pi * Complex.I * (((a i).val * (x i).val : ℕ) : ℂ) / (n i : ℂ) +
         2 * Real.pi * Complex.I * (((a i).val * (y i).val : ℕ) : ℂ) / (n i : ℂ)) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      have hni : (n i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn1 i; omega)
      have hqC : (((a i).val * ((x + y) i).val : ℕ) : ℂ) =
          (((a i).val * (x i).val : ℕ) : ℂ) + (((a i).val * (y i).val : ℕ) : ℂ) +
            (n i : ℂ) * (q : ℂ) := by
        have hq' : (((a i).val * ((x + y) i).val : ℕ) : ℤ) =
            (((a i).val * (x i).val : ℕ) : ℤ) + (((a i).val * (y i).val : ℕ) : ℤ) +
              (n i : ℤ) * q := by push_cast at hq ⊢; linarith
        exact_mod_cast hq'
      rw [hqC]; field_simp
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hψ_normSq : ∀ a x : A, Complex.normSq (ψ a x) = 1 := by
    intro a x
    simp only [ψ, piZModChar, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have harg : 2 * Real.pi * Complex.I * (((a i).val * (x i).val : ℕ) : ℂ) / (n i : ℂ) =
        ((2 * Real.pi * (((a i).val * (x i).val : ℕ) : ℝ) / (n i : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (((a i).val * (x i).val : ℕ) : ℝ) / (n i : ℝ))]
  have hψ_sym : ∀ a x : A, ψ a x = ψ x a := fun a x => by
    simp only [ψ, piZModChar]
    refine Finset.prod_congr rfl fun i _ => by rw [mul_comm (a i).val (x i).val]
  have hψ_zero : ∀ x : A, ψ 0 x = 1 := fun x =>
    Finset.prod_eq_one fun i _ => by
      change Complex.exp (2 * Real.pi * Complex.I *
        (((0 : ZMod (n i)).val * (x i).val : ℕ) : ℂ) / (n i : ℂ)) = 1
      simp
  have hψ_conj : ∀ a x : A, starRingEnd ℂ (ψ a x) = ψ (-a) x := by
    intro a x
    have h1 : ψ a x * ψ (-a) x = 1 := by
      rw [hψ_sym a x, hψ_sym (-a) x, ← hψ_add, add_neg_cancel, hψ_sym, hψ_zero]
    have hmul : ψ a x * starRingEnd ℂ (ψ a x) = 1 := by
      rw [Complex.mul_conj, hψ_normSq, Complex.ofReal_one]
    have hne : ψ a x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul.trans h1.symm)
  have hψ_orthog : ∀ a : A, (∑ x : A, ψ a x) = if a = 0 then (Fintype.card A : ℂ) else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp only [ite_true, hψ_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · simp only [ha, ↓reduceIte]
      have hps : (∑ x : A, ψ a x) =
          ∏ i : ι, ∑ c : ZMod (n i),
            Complex.exp (2 * Real.pi * Complex.I * (((a i).val * c.val : ℕ) : ℂ) / (n i : ℂ)) := by
        let F : (i : ι) → ZMod (n i) → ℂ := fun i c =>
          Complex.exp (2 * Real.pi * Complex.I * (((a i).val * c.val : ℕ) : ℂ) / (n i : ℂ))
        exact (Fintype.prod_sum F).symm
      rw [hps]
      have hex : ∃ i₀ : ι, a i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact ha (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a i₀).val : ℂ) / (n i₀ : ℂ))
      have hω_pow : ∀ c : ZMod (n i₀),
          Complex.exp (2 * Real.pi * Complex.I * (((a i₀).val * c.val : ℕ) : ℂ) / (n i₀ : ℂ)) =
            ω ^ c.val := by
        intro c; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      simp_rw [hω_pow]
      have hsum_range : (∑ c : ZMod (n i₀), ω ^ c.val) = ∑ k ∈ Finset.range (n i₀), ω ^ k := by
        have hval : ∀ {M : ℕ} [NeZero M] (c : Fin M),
            ((ZMod.finEquiv M).toEquiv c).val = c.val := by
          rintro (_ | k) _ c
          · exact absurd rfl (NeZero.ne 0)
          · rfl
        have hfin : (∑ c : Fin (n i₀), ω ^ c.val) = ∑ c : ZMod (n i₀), ω ^ c.val :=
          Fintype.sum_equiv (ZMod.finEquiv (n i₀)).toEquiv (fun c : Fin (n i₀) => ω ^ c.val)
            (fun c : ZMod (n i₀) => ω ^ c.val) fun c => by rw [hval]
        rw [← hfin, Fin.sum_univ_eq_sum_range]
      rw [hsum_range]
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hni_ne : (n i₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn1 i₀; omega)
        have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have heq : ((a i₀).val : ℂ) / (n i₀ : ℂ) = (k : ℂ) := by
          have : (2 * Real.pi * Complex.I) * (((a i₀).val : ℂ) / (n i₀ : ℂ)) =
              (2 * Real.pi * Complex.I) * (k : ℂ) := by
            calc _ = 2 * Real.pi * Complex.I * ((a i₀).val : ℂ) / (n i₀ : ℂ) := by ring
              _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
              _ = _ := by ring
          exact mul_left_cancel₀ h2pi_ne this
        have hdiv : ((a i₀).val : ℤ) = k * (n i₀ : ℤ) := by
          have hC' : ((a i₀).val : ℂ) = (k : ℂ) * (n i₀ : ℂ) := by rwa [div_eq_iff hni_ne] at heq
          exact_mod_cast hC'
        have hlt : (a i₀).val < n i₀ := ZMod.val_lt _
        have hne0 : (a i₀).val ≠ 0 := fun h => hi₀ ((ZMod.val_eq_zero _).mp h)
        have hpos_a : (0 : ℤ) < ((a i₀).val : ℤ) := by omega
        have hlt_a : ((a i₀).val : ℤ) < (n i₀ : ℤ) := by omega
        have hpos_n : (0 : ℤ) < (n i₀ : ℤ) := by omega
        have hk0 : k ≤ 0 ∨ 1 ≤ k := by omega
        rcases hk0 with hk_le | hk_ge <;> nlinarith
      have hω_n : ω ^ (n i₀) = 1 := by
        rw [← Complex.exp_nat_mul]
        have hni_ne : (n i₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn1 i₀; omega)
        have harg : (n i₀ : ℂ) * (2 * Real.pi * Complex.I * ((a i₀).val : ℂ) / (n i₀ : ℂ)) =
            (((a i₀).val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hgeom := mul_geom_sum ω (n i₀)
      rw [hω_n, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne1)
  -- Subgroup S₂ = {a : A | ∀ i, 2 * a i = 0} has size 2^|ι|.
  let S₂ : Finset A := Finset.univ.filter fun a => ∀ i : ι, 2 * a i = 0
  have hS₂_card : S₂.card = 2 ^ Fintype.card ι := by
    have hbij : S₂.card = Fintype.card (ι → Fin 2) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun a _ => fun i => ⟨if a i = 0 then 0 else 1, by split_ifs <;> decide⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a₁ h₁ a₂ h₂ hEq
        have ha₁ := (Finset.mem_filter.mp h₁).2
        have ha₂ := (Finset.mem_filter.mp h₂).2
        ext i
        have hi := congrArg Fin.val (congrFun hEq i)
        obtain ⟨e, he1, he⟩ := hn_pow2 i
        have huniq : ∀ x : ZMod (n i), 2 * x = 0 → x = 0 ∨ x = ((n i / 2 : ℕ) : ZMod (n i)) := by
          intro x hx
          have hv : (2 * x.val) % n i = 0 := by
            have := congrArg ZMod.val hx
            rw [ZMod.val_mul, ZMod.val_zero] at this
            have h2v : (2 : ZMod (n i)).val = 2 % n i := @ZMod.val_natCast (n i) 2
            rw [h2v, Nat.mod_mul_mod] at this
            exact this
          have hlt := ZMod.val_lt x
          have h2dvd : 2 ∣ n i := by rw [he]; exact dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hv
          have hq2 : q = 0 ∨ q = 1 := by
            have hlt2 : n i * q < 2 * n i := by omega
            have hqlt : q < 2 := by nlinarith
            omega
          rcases hq2 with rfl | rfl
          · left; exact (ZMod.val_eq_zero x).mp (by omega)
          · right; apply ZMod.val_injective (n i); rw [ZMod.val_natCast_of_lt (by omega)]; omega
        have hne_half : ((n i / 2 : ℕ) : ZMod (n i)) ≠ 0 := by
          intro hz; have := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (by have := hn1 i; omega), ZMod.val_zero] at this
          have := hn1 i; omega
        rcases huniq (a₁ i) (ha₁ i) with h1 | h1 <;> rcases huniq (a₂ i) (ha₂ i) with h2 | h2
        · rw [h1, h2]
        · simp [h1, h2, hne_half] at hi
        · simp [h1, h2, hne_half] at hi
        · rw [h1, h2]
      · intro bits _
        refine ⟨fun i => if (bits i).val = 0 then 0 else ((n i / 2 : ℕ) : ZMod (n i)), ?_, ?_⟩
        · simp only [S₂, mem_filter, mem_univ, true_and]
          intro i; split_ifs
          · simp
          · obtain ⟨e, he1, he⟩ := hn_pow2 i
            have h2mul : 2 * (n i / 2) = n i :=
              Nat.mul_div_cancel' (by rw [he]; exact dvd_pow_self 2 (by omega))
            have hcast : (2 : ZMod (n i)) * ((n i / 2 : ℕ) : ZMod (n i)) =
                ((2 * (n i / 2) : ℕ) : ZMod (n i)) := by push_cast; rfl
            rw [hcast, h2mul, ZMod.natCast_self]
        · ext i
          change (if (if (bits i).val = 0 then (0 : ZMod (n i)) else ((n i / 2 : ℕ) : ZMod (n i)))
              = 0 then 0 else 1) = (bits i).val
          have hlt := (bits i).isLt
          have hne0 : ((n i / 2 : ℕ) : ZMod (n i)) ≠ 0 := by
            intro hz; have := congrArg ZMod.val hz
            rw [ZMod.val_natCast_of_lt (by have := hn1 i; omega), ZMod.val_zero] at this
            have := hn1 i; omega
          by_cases h0 : (bits i).val = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte, hne0]; omega
    rw [hbij, Fintype.card_fun, Fintype.card_fin]
  -- Exact bound on ∑_x |(ψ a x).re| for a ∉ S₂ via equidistribution on d-th roots of unity.
  have hreal_bound : ∀ (a : A), a ∉ S₂ →
      (∑ x : A, |(ψ a x).re|) ≤
        (if addOrderOf a = 4 then (1 / 2 : ℝ) else (2 / 3 : ℝ)) * (N : ℝ) := by
    intro a ha
    have hex_i : ∃ i₀ : ι, 2 * a i₀ ≠ 0 := by
      simp only [S₂, mem_filter, mem_univ, true_and, not_forall] at ha; exact ha
    exact piZModChar_real_sum_bound hn1 hprod_n hψ_add hψ_sym hψ_zero hψ_orthog a hex_i
  -- Compare Fintype.card ι with 2m - 2:
  -- Every n i ≥ 2 and some n i₀ ≥ 4, so 2^(|ι|+1) ≤ ∏ n i = 2^(2m-1), i.e., |ι| ≤ 2m-2.
  obtain ⟨i₀, hi₀4⟩ := hex4
  have hcard_ι_le : Fintype.card ι ≤ 2 * m - 2 := by
    have hpow_le : 2 ^ (Fintype.card ι + 1) ≤ 2 ^ (2 * m - 1) := by
      rw [← hN_def, ← hprod_n]
      have h1 : ∏ i : ι, (if i = i₀ then 4 else 2) ≤ ∏ i : ι, n i := by
        refine Finset.prod_le_prod fun i _ => ?_
        split_ifs with hi
        · subst hi; exact Nat.le_of_dvd (by have := hn1 i; omega) hi₀4
        · have := hn1 i; omega
      have h2 : (∏ i : ι, (if i = i₀ then 4 else 2)) = 2 ^ (Fintype.card ι + 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        simp only [ite_true]
        have hrest : (∏ i ∈ (Finset.univ : Finset ι).erase i₀, (if i = i₀ then 4 else 2)) =
            2 ^ (Fintype.card ι - 1) := by
          have hcon : ∀ i ∈ (Finset.univ : Finset ι).erase i₀, (if i = i₀ then 4 else 2) = 2 :=
            fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [Finset.prod_congr rfl hcon, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
        rw [hrest]
        have hpos_ι : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
        calc 4 * 2 ^ (Fintype.card ι - 1) = 2 ^ 2 * 2 ^ (Fintype.card ι - 1) := by norm_num
          _ = 2 ^ (2 + (Fintype.card ι - 1)) := (pow_add 2 2 _).symm
          _ = 2 ^ (Fintype.card ι + 1) := by congr 1; omega
      omega
    have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
    omega
  -- Uniform fiber size L = 1 for bijection g : A ≃ (Fin (2 * m - 1) → ZMod 2).
  have hg_fiber : ∀ z : Fin (2 * m - 1) → ZMod 2,
      (Finset.univ.filter fun x : A => g x = z).card = 1 := by
    intro z
    have hsub : (Finset.univ.filter fun x : A => g x = z) = {g.symm z} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => by rw [← h, g.symm_apply_apply], fun h => by rw [h, g.apply_symm_apply]⟩
    rw [hsub, Finset.card_singleton]
  have h1N : 1 * 2 ^ (2 * m - 1) = Fintype.card A := by rw [one_mul, hcardA, hN_def]
  -- Case split on |ι| = 2m - 2 vs |ι| ≤ 2m - 3!
  have hagree_g :
      ((Finset.univ.filter fun p : A × A => g (p.1 + p.2) = g p.1 + g p.2).card : ℝ) ≤
        (3 / 4 : ℝ) * (N : ℝ) ^ 2 := by
    by_cases hcase : Fintype.card ι = 2 * m - 2
    · -- Every n i ≤ 4 (specifically n i₀ = 4 and all other n i = 2), so every a ∉ S₂ has order 4!
      have hall_le4 : ∀ i : ι, n i ∣ 4 := by
        intro i
        obtain ⟨e, he1, he⟩ := hn_pow2 i
        by_contra hnot
        have h8 : 8 ∣ n i := by
          have : 3 ≤ e := by
            by_contra hlt
            apply hnot; rw [he]; exact pow_dvd_pow 2 (by omega : e ≤ 2)
          rw [he]; exact pow_dvd_pow 2 this
        have hbig : 2 ^ (Fintype.card ι + 2) ≤ 2 ^ (2 * m - 1) := by
          rw [← hN_def, ← hprod_n]
          have h1 : ∏ j : ι, (if j = i then 8 else 2) ≤ ∏ j : ι, n j := by
            refine Finset.prod_le_prod fun j _ => ?_
            split_ifs with hj
            · subst hj; exact Nat.le_of_dvd (by have := hn1 j; omega) h8
            · have := hn1 j; omega
          have h2 : (∏ j : ι, (if j = i then 8 else 2)) = 2 ^ (Fintype.card ι + 2) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            simp only [ite_true]
            have hrest : (∏ j ∈ (Finset.univ : Finset ι).erase i, (if j = i then 8 else 2)) =
                2 ^ (Fintype.card ι - 1) := by
              have hcon : ∀ j ∈ (Finset.univ : Finset ι).erase i, (if j = i then 8 else 2) = 2 :=
                fun j hj => by simp [(Finset.mem_erase.mp hj).1]
              rw [Finset.prod_congr rfl hcon, Finset.prod_const,
                Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
            rw [hrest]
            have hpos_ι : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
            calc 8 * 2 ^ (Fintype.card ι - 1) = 2 ^ 3 * 2 ^ (Fintype.card ι - 1) := by norm_num
              _ = 2 ^ (3 + (Fintype.card ι - 1)) := (pow_add 2 3 _).symm
              _ = 2 ^ (Fintype.card ι + 2) := by congr 1; omega
          omega
        have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbig
        omega
      have hord4 : ∀ a : A, a ∉ S₂ → addOrderOf a = 4 := by
        intro a ha
        have h4a : 4 • a = 0 := by
          ext i
          change (4 : ℕ) • a i = 0
          rw [nsmul_eq_mul]
          obtain ⟨q, hq⟩ := hall_le4 i
          have h4z : ((4 : ℕ) : ZMod (n i)) = 0 := by
            rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
          rw [h4z, zero_mul]
        have hdvd4 : addOrderOf a ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4a
        have hne1 : addOrderOf a ≠ 1 := by
          intro h1
          have ha0 : a = 0 := by
            have := addOrderOf_nsmul_eq_zero a
            rwa [h1, one_nsmul] at this
          apply ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          rw [ha0]; exact mul_zero 2
        have hne2 : addOrderOf a ≠ 2 := by
          intro h2
          have h2a : 2 • a = 0 := by
            have := addOrderOf_nsmul_eq_zero a
            rwa [h2] at this
          apply ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          have h2i : (2 : ℕ) • a i = 0 := congrFun h2a i
          rwa [nsmul_eq_mul, Nat.cast_ofNat] at h2i
        have hpos := (isOfFinAddOrder_of_finite a).addOrderOf_pos
        have hle4 := Nat.le_of_dvd (by decide : 0 < 4) hdvd4
        have hcases :
            addOrderOf a = 1 ∨ addOrderOf a = 2 ∨ addOrderOf a = 3 ∨ addOrderOf a = 4 := by
          omega
        rcases hcases with h | h | h | h
        · exact absurd h hne1
        · exact absurd h hne2
        · rw [h] at hdvd4; norm_num at hdvd4
        · exact h
      have hbd : ∀ a : A, a ∉ S₂ →
          (∑ x : A, |(ψ a x).re|) ≤ (1 / 2 : ℝ) * (Fintype.card A : ℝ) := by
        intro a ha
        have h := hreal_bound a ha
        rw [hord4 a ha] at h
        simpa only [ite_true, hcardA] using h
      have hF := fourier_agreement_bound ψ hψ_add hψ_sym hψ_conj hψ_normSq hψ_orthog
        g hg_fiber h1N S₂ (by norm_num : (1 / 2 : ℝ) ≤ 1) hbd
      rw [hS₂_card, hcase, hcardA] at hF
      have hratio : ((2 ^ (2 * m - 2) : ℕ) : ℝ) / (2 ^ (2 * m - 1) : ℝ) = 1 / 2 := by
        have h1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
        rw [h1, pow_succ]
        push_cast
        have hpos : (2 : ℝ) ^ (2 * m - 2) ≠ 0 := by positivity
        field_simp
      rw [hratio] at hF
      linarith
    · -- |ι| ≤ 2m - 3, so |S₂| / 2^(2m-1) ≤ 1/4, and c = 2/3 gives 2/3 + (1/3)(1/4) = 3/4!
      have hle3 : Fintype.card ι ≤ 2 * m - 3 := by omega
      have hbd : ∀ a : A, a ∉ S₂ →
          (∑ x : A, |(ψ a x).re|) ≤ (2 / 3 : ℝ) * (Fintype.card A : ℝ) := by
        intro a ha
        have h := hreal_bound a ha
        rw [hcardA]
        split_ifs at h
        · have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
          linarith
        · exact h
      have hF := fourier_agreement_bound ψ hψ_add hψ_sym hψ_conj hψ_normSq hψ_orthog
        g hg_fiber h1N S₂ (by norm_num : (2 / 3 : ℝ) ≤ 1) hbd
      rw [hS₂_card, hcardA] at hF
      have hratio : ((2 ^ Fintype.card ι : ℕ) : ℝ) / (2 ^ (2 * m - 1) : ℝ) ≤ 1 / 4 := by
        have hpow_le : 2 ^ Fintype.card ι * 4 ≤ 2 ^ (2 * m - 1) := by
          calc 2 ^ Fintype.card ι * 4 = 2 ^ (Fintype.card ι + 2) := by
                rw [pow_add]; norm_num
            _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hR : ((2 ^ Fintype.card ι : ℕ) : ℝ) * 4 ≤ (2 ^ (2 * m - 1) : ℝ) := by
          exact_mod_cast hpow_le
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hsq_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
      have hcoef : (2 / 3 : ℝ) + (1 - 2 / 3) * (((2 ^ Fintype.card ι : ℕ) : ℝ) /
          (2 ^ (2 * m - 1) : ℝ)) ≤ 3 / 4 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hsq_nn
      exact hF.trans hmul
  have hpart :
      (Finset.univ.filter fun p : A × A => g (p.1 + p.2) = g p.1 + g p.2).card +
      (Finset.univ.filter fun p : A × A => g (p.1 + p.2) ≠ g p.1 + g p.2).card = N ^ 2 := by
    rw [card_filter_add_not, Finset.card_univ, Fintype.card_prod, hcardA, sq]
  have hpartR :
      ((Finset.univ.filter fun p : A × A => g (p.1 + p.2) = g p.1 + g p.2).card : ℝ) +
      ((Finset.univ.filter fun p : A × A => g (p.1 + p.2) ≠ g p.1 + g p.2).card : ℝ) =
        (N : ℝ) ^ 2 := by exact_mod_cast hpart
  linarith

/-- Corollary: for any labeling `e : ℤ_2^{2m-1} ≃ Fin (2^{2m-1})`, the transported group operation
is `1 / 4`-far from `evenRankClass` for every `m ≥ 1` (used in Introduction Theorem 1.4 and
`Theorem \ref{lb04}`). -/
theorem z2Odd_vs_evenRank_quarter_far {m : ℕ} (hm : 1 ≤ m)
    (e : (Fin (2 * m - 1) → Multiplicative (ZMod 2)) ≃ Fin (2 ^ (2 * m - 1))) :
    IsFarFromClass evenRankClass (transportOp (fun x y => x * y) e) (1 / 4 : ℝ) := by
  classical
  rw [isFarFromClass_iff]
  intro op' hop'
  obtain ⟨gB, hmul, heven0⟩ := inClass_iff.mp hop'
  have hcardB : Fintype.card (OnGroup gB) = 2 ^ (2 * m - 1) := by
    rw [Fintype.card_congr (onGroupEquiv gB), Fintype.card_fin]
  have hInG : InClassGroup evenRankClass (OnGroup gB) := by
    rw [inClassGroup_iff]
    let eCard : OnGroup gB ≃ Fin (Fintype.card (OnGroup gB)) :=
      (onGroupEquiv gB).trans (Fin.castOrderIso hcardB.symm).toEquiv
    refine ⟨transportCommGroup eCard, ⟨transportCommMulEquiv eCard⟩, ?_⟩
    exact isIsoClosed_evenRankClass.of_mulEquiv gB (transportCommGroup eCard)
      (transportCommMulEquiv eCard) heven0
  have heven : Even (groupRank (OnGroup gB)) := inClassGroup_evenRankClass_iff.mp hInG
  have hnoniso : IsEmpty (OnGroup gB ≃* (Fin (2 * m - 1) → Multiplicative (ZMod 2))) := by
    refine ⟨fun iso => ?_⟩
    have hrank_eq : groupRank (OnGroup gB) =
        groupRank (Fin (2 * m - 1) → Multiplicative (ZMod 2)) :=
      groupRank_congr iso
    have hrank_odd : groupRank (Fin (2 * m - 1) → Multiplicative (ZMod 2)) = 2 * m - 1 := by
      have hdvd : ∀ (_i : Fin (2 * m - 1)), 0 < 2 * m - 1 → 2 ∣ 2 := fun _ _ => dvd_refl 2
      have hge2 : ∀ _i : Fin (2 * m - 1), 2 ≤ 2 := fun _ => le_rfl
      exact groupRank_prod_zmod_of_dvd (fun _ : Fin (2 * m - 1) => 2) hge2 hdvd
    rw [hrank_eq, hrank_odd] at heven
    obtain ⟨r, hr⟩ := heven
    omega
  let f : OnGroup gB ≃ (Fin (2 * m - 1) → Multiplicative (ZMod 2)) :=
    (onGroupEquiv gB).trans e.symm
  have hf_apply : ∀ x : OnGroup gB, f x = e.symm x.val := fun x => by
    simp only [f, Equiv.trans_apply, onGroupEquiv_apply]
  have hfar := @z2Odd_vs_nonIso_abelian_quarter_far m hm (OnGroup gB) _ _ hcardB hnoniso f
  rw [isFarFromOp_iff, hammingDist_eq_card_filter, Fintype.card_fin]
  have hset : (Finset.univ.filter fun p : Fin (2 ^ (2 * m - 1)) × Fin (2 ^ (2 * m - 1)) =>
        transportOp (fun x y => x * y) e p.1 p.2 ≠ op' p.1 p.2).card =
      (Finset.univ.filter fun p : OnGroup gB × OnGroup gB =>
        f (p.1 * p.2) ≠ f p.1 * f p.2).card := by
    refine Finset.card_bij (fun p _ => (⟨p.1⟩, ⟨p.2⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      intro hEq
      apply hp
      have h1 : e (e.symm p.1 * e.symm p.2) = gB.mul p.1 p.2 := by
        have h2 := congrArg e hEq
        rw [hf_apply, hf_apply, hf_apply, onGroup_mul_val, Equiv.apply_symm_apply] at h2
        exact h2.symm
      rw [transportOp_apply, ← hmul]
      exact h1
    · intro p₁ _ p₂ _ hEq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact Prod.ext (congrArg OnGroup.val h1) (congrArg OnGroup.val h2)
    · intro q hq
      refine ⟨(q.1.val, q.2.val), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      intro hEq
      apply hq
      rw [transportOp_apply, ← hmul] at hEq
      have h1 := congrArg e.symm hEq
      rw [Equiv.symm_apply_apply] at h1
      rw [hf_apply, hf_apply, hf_apply, onGroup_mul_val]
      exact h1.symm
  rw [hset]
  exact hfar

end Papers.arxiv_2606_23162
