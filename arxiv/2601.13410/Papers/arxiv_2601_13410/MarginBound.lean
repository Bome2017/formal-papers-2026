module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13410.SVMFormulation
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hilbert SVM Margin Bounds (Lemma 3.1 Repair and Disproof)

Formalizes the sharp repaired upper bound for Lemma 3.1 (`max-margin`, Section 3.1) of Acharya,
Gezalyan, and Mount, *Classifiers in High Dimensional Hilbert Metrics* (`arXiv:2601.13410`),
together with a disproof of the paper's literal `O(B + log d)` claim (`main.tex:342–344`).

## Main definitions

* `Papers.arxiv_2601_13410.IsBBitRat`, `Papers.arxiv_2601_13410.IsNonzeroBBitRat`: `B`-bit
  rational representation of input coordinates (Section 3.1).

## Main results

* `Papers.arxiv_2601_13410.bBitRat_eval_bounds`: sharp `2^(-(2d + 1) B)` lower and
  `(d + 1) 2^(2 B)` upper bounds on positive affine evaluations of `B`-bit rational inputs.
* `Papers.arxiv_2601_13410.max_margin_repaired_bound`: sharp repaired upper bound
  `γ ≤ (1 / 2) log (d + 1) + ((2 d + 3) / 2) B log 2 = O(d B)` for Lemma 3.1 (`max-margin`).
* `Papers.arxiv_2601_13410.max_margin_literal_O_B_add_log_d_false`: disproof of the literal
  `O(B + log d)` claim of Lemma 3.1 (`main.tex:342–344`) via an explicit family of nonzero
  `B`-bit rational SVM instances achieving `γ = Ω(d B)`.
-/

public section

namespace Papers.arxiv_2601_13410

open Set Real Finset
open scoped RealInnerProductSpace

variable {d m nPos nNeg : ℕ}

/-! ### Lemma 3.1 (`max-margin`): Sharp Repaired `O(d B)` Bound and Disproof of `O(B + log d)` -/

/-- A real number is a `B`-bit rational if it equals `a / b` for integers `a, b` with
`|a| ≤ 2^B` and `1 ≤ |b| ≤ 2^B` (allowing zero numerators). -/
@[expose] def IsBBitRat (B : ℕ) (x : ℝ) : Prop :=
  ∃ (a b : ℤ), |a| ≤ (2 ^ B : ℕ) ∧ 1 ≤ |b| ∧ |b| ≤ (2 ^ B : ℕ) ∧ x = (a : ℝ) / (b : ℝ)

/-- Strict `B`-bit rational with nonzero numerator and denominator (`1 ≤ |a|, |b| ≤ 2^B`),
matching the literal phrasing "a fraction of two nonzero `B`-bit integers" (Section 3.1,
line 325). -/
@[expose] def IsNonzeroBBitRat (B : ℕ) (x : ℝ) : Prop :=
  ∃ (a b : ℤ), 1 ≤ |a| ∧ |a| ≤ (2 ^ B : ℕ) ∧ 1 ≤ |b| ∧ |b| ≤ (2 ^ B : ℕ) ∧
    x = (a : ℝ) / (b : ℝ)

theorem IsNonzeroBBitRat.isBBitRat {B : ℕ} {x : ℝ} (h : IsNonzeroBBitRat B x) :
    IsBBitRat B x := by
  rcases h with ⟨a, b, _, ha, hb1, hb2, rfl⟩
  exact ⟨a, b, ha, hb1, hb2, rfl⟩

/-- Upper and lower bounds on a positive affine evaluation `⟪w, p⟫ + c > 0` when all coordinates
of `w`, `p`, and `c` are `B`-bit rationals:
`2^(-(2d + 1) B) ≤ ⟪w, p⟫ + c ≤ (d + 1) * 2^(2 B)`. -/
theorem bBitRat_eval_bounds {B : ℕ} {L : Hyperplane d} {p : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ t : Fin d, IsBBitRat B (L.normal t)) (hc : IsBBitRat B L.offset)
    (hp : ∀ t : Fin d, IsBBitRat B (p t)) (hpos : 0 < L.eval p) :
    ((2 : ℝ) ^ ((2 * d + 1) * B))⁻¹ ≤ L.eval p ∧
      L.eval p ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) := by
  choose aw bw haw hbw1 hbw2 hweq using hw
  choose ap bp hap hbp1 hbp2 hpeq using hp
  obtain ⟨ac, bc, hac, hbc1, hbc2, hceq⟩ := hc
  have h2B : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
  have hterm_le (t : Fin d) : |L.normal t * p t| ≤ (2 : ℝ) ^ (2 * B) := by
    rw [hweq t, hpeq t, abs_mul, abs_div, abs_div]
    have hbw1' : (1 : ℝ) ≤ |(bw t : ℝ)| := by exact_mod_cast hbw1 t
    have hbp1' : (1 : ℝ) ≤ |(bp t : ℝ)| := by exact_mod_cast hbp1 t
    have haw' : |(aw t : ℝ)| ≤ (2 : ℝ) ^ B := by exact_mod_cast haw t
    have hap' : |(ap t : ℝ)| ≤ (2 : ℝ) ^ B := by exact_mod_cast hap t
    have h1 : |(aw t : ℝ)| / |(bw t : ℝ)| ≤ (2 : ℝ) ^ B :=
      (div_le_self (abs_nonneg _) hbw1').trans haw'
    have h2 : |(ap t : ℝ)| / |(bp t : ℝ)| ≤ (2 : ℝ) ^ B :=
      (div_le_self (abs_nonneg _) hbp1').trans hap'
    calc |(aw t : ℝ)| / |(bw t : ℝ)| * (|(ap t : ℝ)| / |(bp t : ℝ)|)
        ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ B := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * B) := by rw [two_mul, pow_add]
  have hc_le : |L.offset| ≤ (2 : ℝ) ^ (2 * B) := by
    rw [hceq, abs_div]
    have hbc1' : (1 : ℝ) ≤ |(bc : ℝ)| := by exact_mod_cast hbc1
    have hac' : |(ac : ℝ)| ≤ (2 : ℝ) ^ B := by exact_mod_cast hac
    calc |(ac : ℝ)| / |(bc : ℝ)| ≤ (2 : ℝ) ^ B := (div_le_self (abs_nonneg _) hbc1').trans hac'
      _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ B := le_mul_of_one_le_right (by positivity) h2B
      _ = (2 : ℝ) ^ (2 * B) := by rw [two_mul, pow_add]
  -- Upper bound
  have hupper : L.eval p ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) := by
    have hinner : ⟪L.normal, p⟫ = ∑ t : Fin d, L.normal t * p t := by
      rw [← dotProduct_eq_inner]; rfl
    have habs : |L.eval p| ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) := by
      rw [Hyperplane.eval_eq, hinner]
      calc |∑ t : Fin d, L.normal t * p t + L.offset|
          ≤ |∑ t : Fin d, L.normal t * p t| + |L.offset| := abs_add_le _ _
        _ ≤ (∑ t : Fin d, |L.normal t * p t|) + |L.offset| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (∑ _t : Fin d, (2 : ℝ) ^ (2 * B)) + (2 : ℝ) ^ (2 * B) :=
            add_le_add (Finset.sum_le_sum fun t _ => hterm_le t) hc_le
        _ = (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    exact (le_abs_self _).trans habs
  -- Lower bound via integer common denominator `D = |bc| * ∏ t, |bw t| * |bp t|`.
  set D : ℤ := |bc| * ∏ t : Fin d, (|bw t| * |bp t|)
  have hD_pos : (0 : ℤ) < D := by
    refine mul_pos (by linarith) (Finset.prod_pos fun t _ => mul_pos (by linarith [hbw1 t])
      (by linarith [hbp1 t]))
  have hD_le : (D : ℝ) ≤ (2 : ℝ) ^ ((2 * d + 1) * B) := by
    have hD_int : D ≤ ((2 ^ ((2 * d + 1) * B) : ℕ) : ℤ) := by
      have hprod : ∏ t : Fin d, (|bw t| * |bp t|) ≤ ((2 ^ (2 * d * B) : ℕ) : ℤ) := by
        have h1 : ∏ t : Fin d, (|bw t| * |bp t|) ≤
            ∏ _t : Fin d, (((2 ^ B : ℕ) : ℤ) * ((2 ^ B : ℕ) : ℤ)) := by
          gcongr with t _
          · exact hbw2 t
          · exact hbp2 t
        refine h1.trans_eq ?_
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast
        rw [← pow_add, ← pow_mul]
        congr 1
        ring
      calc D = |bc| * ∏ t : Fin d, (|bw t| * |bp t|) := rfl
        _ ≤ ((2 ^ B : ℕ) : ℤ) * ((2 ^ (2 * d * B) : ℕ) : ℤ) :=
            mul_le_mul hbc2 hprod (Finset.prod_nonneg fun t _ =>
              mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
        _ = ((2 ^ ((2 * d + 1) * B) : ℕ) : ℤ) := by
            push_cast
            rw [← pow_add]
            congr 1
            ring
    exact_mod_cast hD_int
  have hD_mul_int : ∃ z : ℤ, (z : ℝ) = (D : ℝ) * L.eval p := by
    have hdiv_term (t : Fin d) : (bw t * bp t) ∣ D := by
      have h1 : (bw t * bp t) ∣ (|bw t| * |bp t|) := by
        rcases abs_choice (bw t) with hw' | hw' <;> rcases abs_choice (bp t) with hp' | hp' <;>
          simp [hw', hp']
      exact h1.trans ((Finset.dvd_prod_of_mem (fun k : Fin d => |bw k| * |bp k|)
        (Finset.mem_univ t)).trans (dvd_mul_left _ _))
    have hdiv_c : bc ∣ D :=
      (by rcases abs_choice bc with h | h <;> simp [h] : bc ∣ |bc|).trans (dvd_mul_right _ _)
    choose qt hqt using hdiv_term
    obtain ⟨qc, hqc⟩ := hdiv_c
    refine ⟨(∑ t : Fin d, aw t * ap t * qt t) + ac * qc, ?_⟩
    have hinner : ⟪L.normal, p⟫ = ∑ t : Fin d, L.normal t * p t := by
      rw [← dotProduct_eq_inner]; rfl
    rw [Hyperplane.eval_eq, hinner, mul_add, Finset.mul_sum]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [hweq t, hpeq t]
      have hqtR : (D : ℝ) = (bw t : ℝ) * (bp t : ℝ) * (qt t : ℝ) := by exact_mod_cast hqt t
      have hbw0 : (bw t : ℝ) ≠ 0 := by
        have := hbw1 t
        exact_mod_cast (abs_pos.mp (by linarith) : bw t ≠ 0)
      have hbp0 : (bp t : ℝ) ≠ 0 := by
        have := hbp1 t
        exact_mod_cast (abs_pos.mp (by linarith) : bp t ≠ 0)
      rw [hqtR]
      field_simp [hbw0, hbp0]
    · rw [hceq]
      have hqcR : (D : ℝ) = (bc : ℝ) * (qc : ℝ) := by exact_mod_cast hqc
      have hbc0 : (bc : ℝ) ≠ 0 := by
        exact_mod_cast (abs_pos.mp (by linarith) : bc ≠ 0)
      rw [hqcR]
      field_simp [hbc0]
  obtain ⟨z, hz⟩ := hD_mul_int
  have hz_pos : (0 : ℤ) < z := by
    have h1 : (0 : ℝ) < (z : ℝ) := by
      rw [hz]
      exact mul_pos (by exact_mod_cast hD_pos) hpos
    exact_mod_cast h1
  have hz_ge_one : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hz_pos)
  have hlower : ((2 : ℝ) ^ ((2 * d + 1) * B))⁻¹ ≤ L.eval p := by
    have h1 : 1 ≤ (D : ℝ) * L.eval p := hz ▸ hz_ge_one
    have h2 : (D : ℝ) * L.eval p ≤ (2 : ℝ) ^ ((2 * d + 1) * B) * L.eval p :=
      mul_le_mul_of_nonneg_right hD_le hpos.le
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  exact ⟨hlower, hupper⟩

/-- **Sharp repaired Lemma 3.1 (`max-margin`)**: for any `B`-bit rational Hilbert SVM instance
with size parameters `(d, n, m, B)` and nonempty `P⁺, P⁻ ⊆ int(Ω)`, every separating hyperplane
achieves margin `γ ≤ (1 / 2) log (d + 1) + ((2 d + 3) / 2) B log 2 = O(d B)`. -/
theorem max_margin_repaired_bound (Ω : PolytopeDomain d m) (hm : 0 < m)
    {B : ℕ} {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)}
    {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg)
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    (hPlanes_w : ∀ l : Fin m, ∀ t : Fin d, IsBBitRat B ((Ω.planes l).normal t))
    (hPlanes_c : ∀ l : Fin m, IsBBitRat B (Ω.planes l).offset)
    (hPos_rat : ∀ i : Fin nPos, ∀ t : Fin d, IsBBitRat B (pPos i t))
    (hNeg_rat : ∀ j : Fin nNeg, ∀ t : Fin d, IsBBitRat B (pNeg j t))
    {K : Hyperplane d} {γ : ℝ} (hγ : AchievesMargin Ω pPos pNeg K γ) :
    γ ≤ (1 / 2) * Real.log (d + 1 : ℝ) + ((2 * d + 3 : ℝ) / 2) * (B : ℝ) * Real.log 2 := by
  let i₀ : Fin nPos := ⟨0, hnPos⟩
  let j₀ : Fin nNeg := ⟨0, hnNeg⟩
  have h2γ := two_mul_margin_le_hilbertDist Ω hm hPos hNeg hγ i₀ j₀
  rw [Ω.hilbertDist_eq_birkhoff_eval hm (hNeg j₀) (hPos i₀)] at h2γ
  have hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩
  have hsup : Finset.univ.sup' hne2 (fun jk : Fin m × Fin m =>
      Real.log (((Ω.planes jk.1).eval (pNeg j₀) / (Ω.planes jk.1).eval (pPos i₀)) *
        ((Ω.planes jk.2).eval (pPos i₀) / (Ω.planes jk.2).eval (pNeg j₀)))) ≤
      2 * Real.log (d + 1 : ℝ) + (4 * d + 6 : ℝ) * (B : ℝ) * Real.log 2 := by
    refine Finset.sup'_le hne2 _ fun jk _ => ?_
    have hp1 : 0 < (Ω.planes jk.1).eval (pNeg j₀) := (Ω.mem_interior_carrier_iff.mp (hNeg j₀)) jk.1
    have hq1 : 0 < (Ω.planes jk.1).eval (pPos i₀) := (Ω.mem_interior_carrier_iff.mp (hPos i₀)) jk.1
    have hp2 : 0 < (Ω.planes jk.2).eval (pPos i₀) := (Ω.mem_interior_carrier_iff.mp (hPos i₀)) jk.2
    have hq2 : 0 < (Ω.planes jk.2).eval (pNeg j₀) := (Ω.mem_interior_carrier_iff.mp (hNeg j₀)) jk.2
    have hb_p1 := (bBitRat_eval_bounds (hPlanes_w jk.1) (hPlanes_c jk.1) (hNeg_rat j₀) hp1).2
    have hb_q1 := (bBitRat_eval_bounds (hPlanes_w jk.1) (hPlanes_c jk.1) (hPos_rat i₀) hq1).1
    have hb_p2 := (bBitRat_eval_bounds (hPlanes_w jk.2) (hPlanes_c jk.2) (hPos_rat i₀) hp2).2
    have hb_q2 := (bBitRat_eval_bounds (hPlanes_w jk.2) (hPlanes_c jk.2) (hNeg_rat j₀) hq2).1
    have hratio1 : (Ω.planes jk.1).eval (pNeg j₀) / (Ω.planes jk.1).eval (pPos i₀) ≤
        (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B) := by
      rw [div_le_iff₀ hq1]
      have hinv : 1 ≤ (2 : ℝ) ^ ((2 * d + 1) * B) * (Ω.planes jk.1).eval (pPos i₀) := by
        have := (inv_le_iff_one_le_mul₀ (by positivity)).mp hb_q1
        linarith
      calc (Ω.planes jk.1).eval (pNeg j₀) ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) := hb_p1
        _ = (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * 1 := (mul_one _).symm
        _ ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) *
              ((2 : ℝ) ^ ((2 * d + 1) * B) * (Ω.planes jk.1).eval (pPos i₀)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B) *
              (Ω.planes jk.1).eval (pPos i₀) := by ring
    have hratio2 : (Ω.planes jk.2).eval (pPos i₀) / (Ω.planes jk.2).eval (pNeg j₀) ≤
        (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B) := by
      rw [div_le_iff₀ hq2]
      have hinv : 1 ≤ (2 : ℝ) ^ ((2 * d + 1) * B) * (Ω.planes jk.2).eval (pNeg j₀) := by
        have := (inv_le_iff_one_le_mul₀ (by positivity)).mp hb_q2
        linarith
      calc (Ω.planes jk.2).eval (pPos i₀) ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) := hb_p2
        _ = (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * 1 := (mul_one _).symm
        _ ≤ (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) *
              ((2 : ℝ) ^ ((2 * d + 1) * B) * (Ω.planes jk.2).eval (pNeg j₀)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B) *
              (Ω.planes jk.2).eval (pNeg j₀) := by ring
    have hprod : ((Ω.planes jk.1).eval (pNeg j₀) / (Ω.planes jk.1).eval (pPos i₀)) *
        ((Ω.planes jk.2).eval (pPos i₀) / (Ω.planes jk.2).eval (pNeg j₀)) ≤
        ((d + 1 : ℝ) ^ 2) * (2 : ℝ) ^ ((4 * d + 6) * B) := by
      calc _ ≤ ((d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B)) *
              ((d + 1 : ℝ) * (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B)) :=
            mul_le_mul hratio1 hratio2 (div_nonneg hp2.le hq2.le) (by positivity)
        _ = ((d + 1 : ℝ) ^ 2) * ((2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B) *
              ((2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ ((2 * d + 1) * B))) := by ring
        _ = ((d + 1 : ℝ) ^ 2) * (2 : ℝ) ^ ((4 * d + 6) * B) := by
            congr 1
            simp only [← pow_add]
            congr 1
            ring
    calc Real.log (((Ω.planes jk.1).eval (pNeg j₀) / (Ω.planes jk.1).eval (pPos i₀)) *
            ((Ω.planes jk.2).eval (pPos i₀) / (Ω.planes jk.2).eval (pNeg j₀)))
        ≤ Real.log (((d + 1 : ℝ) ^ 2) * (2 : ℝ) ^ ((4 * d + 6) * B)) :=
          Real.log_le_log (mul_pos (div_pos hp1 hq1) (div_pos hp2 hq2)) hprod
      _ = 2 * Real.log (d + 1 : ℝ) + (4 * d + 6 : ℝ) * (B : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
  linarith

/-- Helper: given `d ≥ 2` and `d` pairwise coprime integers `b k ≥ 2`, there exist numerators
`1 ≤ a k < b k` and an integer `1 ≤ M ≤ d - 1` such that `∑ k, (a k : ℝ) / b k - M = 1 / ∏ b k`. -/
private theorem exists_crt_unit_fraction {d : ℕ} (hd : 2 ≤ d) {b : Fin d → ℕ}
    (hb2 : ∀ k, 2 ≤ b k) (hcop : Pairwise fun j k => Nat.Coprime (b j) (b k)) :
    ∃ (a : Fin d → ℕ) (M : ℕ), (∀ k, 1 ≤ a k ∧ a k < b k) ∧ 1 ≤ M ∧ M < d ∧
      (∑ k : Fin d, (a k : ℝ) / (b k : ℝ)) - (M : ℝ) = (∏ k : Fin d, (b k : ℝ))⁻¹ := by
  set N : ℕ := ∏ k : Fin d, b k
  have hN_pos : 0 < N := Finset.prod_pos fun k _ => by have := hb2 k; omega
  let P : Fin d → ℕ := fun k => ∏ j ∈ Finset.univ.erase k, b j
  have hPk_mul (k : Fin d) : b k * P k = N :=
    Finset.mul_prod_erase Finset.univ b (Finset.mem_univ k)
  have hcop_P (k : Fin d) : Nat.Coprime (P k) (b k) :=
    Nat.Coprime.prod_left fun j hj => hcop (Finset.ne_of_mem_erase hj)
  -- Solve `a k * P k ≡ 1 [MOD b k]` with `1 ≤ a k < b k`.
  have ha_ex (k : Fin d) : ∃ ak : ℕ, 1 ≤ ak ∧ ak < b k ∧ ak * P k ≡ 1 [MOD b k] := by
    have : NeZero (b k) := ⟨by have := hb2 k; omega⟩
    let u : ZMod (b k) := ((P k : ZMod (b k)))⁻¹
    have hu_mul : u * (P k : ZMod (b k)) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_eq_gcd (P k) |>.trans (by
        rw [ZMod.val_natCast, (Nat.mod_modEq (P k) (b k)).gcd_eq,
          (hcop_P k).gcd_eq_one, Nat.cast_one])
    refine ⟨u.val, ?_, u.val_lt, ?_⟩
    · by_contra h0
      have huv : u.val = 0 := by omega
      have hu0 : u = 0 := (ZMod.val_eq_zero u).mp huv
      rw [hu0, zero_mul] at hu_mul
      have h10 : (0 : ZMod (b k)) = 1 := hu_mul
      have hnt : Nontrivial (ZMod (b k)) := ZMod.nontrivial_iff.mpr (by have := hb2 k; omega)
      exact zero_ne_one h10
    · rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [ZMod.natCast_zmod_val, hu_mul]
  choose a ha1 halt hamod using ha_ex
  set S : ℕ := ∑ k : Fin d, a k * P k
  have hS_mod (j : Fin d) : S ≡ 1 [MOD b j] := by
    have hsplit : S = a j * P j + ∑ k ∈ Finset.univ.erase j, a k * P k :=
      (Finset.add_sum_erase Finset.univ (fun k => a k * P k) (Finset.mem_univ j)).symm
    have hdvd : b j ∣ ∑ k ∈ Finset.univ.erase j, a k * P k := by
      refine Finset.dvd_sum fun k hk => ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem b (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)) _
    rw [hsplit]
    have hzero : (∑ k ∈ Finset.univ.erase j, a k * P k) ≡ 0 [MOD b j] :=
      Nat.modEq_zero_iff_dvd.mpr hdvd
    simpa using (hamod j).add hzero
  -- By pairwise coprimality, `N ∣ (S - 1)`.
  have hS_ge1 : 1 ≤ S := by
    have hk0 : Fin d := ⟨0, by omega⟩
    have hP0 : 1 ≤ P hk0 := Finset.one_le_prod fun j _ => by have := hb2 j; omega
    have hterm : 1 ≤ a hk0 * P hk0 := Nat.mul_pos (ha1 hk0) hP0
    exact hterm.trans (Finset.single_le_sum (f := fun k => a k * P k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ hk0))
  have hNdvd : N ∣ S - 1 := by
    have hdvd_each : ∀ j ∈ (Finset.univ : Finset (Fin d)), b j ∣ S - 1 := by
      intro j _
      exact (Nat.modEq_iff_dvd' hS_ge1).mp (hS_mod j).symm
    have hprod_dvd : ∀ s : Finset (Fin d), (∀ j ∈ s, b j ∣ S - 1) → (∏ j ∈ s, b j) ∣ S - 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha]
        have hcop_as : Nat.Coprime (b a) (∏ j ∈ s, b j) :=
          Nat.Coprime.prod_right fun j hj => hcop (fun heq => ha (heq ▸ hj))
        exact hcop_as.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact hprod_dvd Finset.univ hdvd_each
  obtain ⟨M, hM⟩ := hNdvd
  have hS_eq : S = M * N + 1 := by
    have h1 : S = (S - 1) + 1 := by omega
    rw [h1, hM, mul_comm]
  have hsum_real : (∑ k : Fin d, (a k : ℝ) / (b k : ℝ)) = (S : ℝ) / (N : ℝ) := by
    have hNposR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    rw [eq_div_iff hNposR.ne', Finset.sum_mul]
    simp only [S, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbk : (b k : ℝ) ≠ 0 := by exact_mod_cast (show b k ≠ 0 by have := hb2 k; omega)
    have hmul : (b k : ℝ) * (P k : ℝ) = (N : ℝ) := by exact_mod_cast hPk_mul k
    rw [← hmul]
    field_simp [hbk]
  have hsum_lt_d : (∑ k : Fin d, (a k : ℝ) / (b k : ℝ)) < d := by
    have hlt_one (k : Fin d) : (a k : ℝ) / (b k : ℝ) < 1 :=
      (div_lt_one (by exact_mod_cast (show 0 < b k by have := hb2 k; omega))).mpr
        (by exact_mod_cast halt k)
    calc ∑ k : Fin d, (a k : ℝ) / (b k : ℝ)
        < ∑ _k : Fin d, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun k _ => hlt_one k
      _ = d := by simp
  have hsum_gt_inv : (N : ℝ)⁻¹ < ∑ k : Fin d, (a k : ℝ) / (b k : ℝ) := by
    let k0 : Fin d := ⟨0, by omega⟩
    let k1 : Fin d := ⟨1, by omega⟩
    have h01 : k0 ≠ k1 := by intro h; simp [k0, k1] at h
    have hP0_ge2 : (2 : ℝ) ≤ (P k0 : ℝ) := by
      have hdvd : b k1 ∣ P k0 :=
        Finset.dvd_prod_of_mem b (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ k1⟩)
      have hP0_pos : 0 < P k0 := Finset.prod_pos fun j _ => by have := hb2 j; omega
      have hle := Nat.le_of_dvd hP0_pos hdvd
      exact_mod_cast (hb2 k1).trans hle
    have hterm0 : (N : ℝ)⁻¹ < (a k0 : ℝ) / (b k0 : ℝ) := by
      have hbk0 : (0 : ℝ) < b k0 := by exact_mod_cast (show 0 < b k0 by have := hb2 k0; omega)
      have hNposR : (0 : ℝ) < N := by exact_mod_cast hN_pos
      have hmul : (b k0 : ℝ) * (P k0 : ℝ) = (N : ℝ) := by exact_mod_cast hPk_mul k0
      rw [inv_lt_comm₀ hNposR (div_pos (by exact_mod_cast ha1 k0) hbk0), inv_div,
        div_lt_iff₀ (by exact_mod_cast ha1 k0)]
      have ha1R : (1 : ℝ) ≤ a k0 := by exact_mod_cast ha1 k0
      nlinarith
    exact hterm0.trans_le (Finset.single_le_sum (f := fun k => (a k : ℝ) / (b k : ℝ))
      (fun k _ => by positivity) (Finset.mem_univ k0))
  have hreal_eq : (∑ k : Fin d, (a k : ℝ) / (b k : ℝ)) - (M : ℝ) = (N : ℝ)⁻¹ := by
    rw [hsum_real, hS_eq]
    have hNposR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    push_cast
    field_simp [hNposR.ne']
    ring
  have hM1 : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero, sub_zero] at hreal_eq
    linarith
  have hMd : M < d := by
    have hNposR : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hN_pos)
    have hMR : (M : ℝ) < d := by linarith
    exact_mod_cast hMR
  have hN_cast : (∏ k : Fin d, (b k : ℝ)) = (N : ℝ) := by simp [N]
  exact ⟨a, M, fun k => ⟨ha1 k, halt k⟩, hM1, hMd, hN_cast ▸ hreal_eq⟩

/-- Helper for `max_margin_literal_O_B_add_log_d_false`: given coprime-product CRT data `(a, b, M)`
with `∑ a_k / b_k - M = (∏ b_k)⁻¹`, builds the `B`-bit polytope `Ω ⊆ ℝ^d` (`m = 1 + 2 d`) and
separating hyperplane `K` achieving Hilbert margin `(1 / 4) * log (∏ b_k)`. -/
private theorem exists_crt_polytope_margin {d B : ℕ} (hd2 : 2 ≤ d)
    (h2B_gt_4d : 4 * d + 6 ≤ 2 ^ B)
    {a b : Fin d → ℕ} {M : ℕ}
    (hb2 : ∀ k, 2 ≤ b k) (hb_lt : ∀ k, b k < 2 ^ B)
    (ha_rng : ∀ k, 1 ≤ a k ∧ a k < b k) (hM1 : 1 ≤ M) (hMd : M ≤ d)
    (hcrt : ∑ k : Fin d, (a k : ℝ) / (b k : ℝ) - (M : ℝ) = (∏ k : Fin d, (b k : ℝ))⁻¹) :
    ∃ (Ω : PolytopeDomain d (1 + d + d))
      (pPos pNeg : Fin 1 → EuclideanSpace ℝ (Fin d)) (K : Hyperplane d),
      (∀ i, pPos i ∈ interior Ω.carrier) ∧
      (∀ j, pNeg j ∈ interior Ω.carrier) ∧
      (∀ l : Fin (1 + d + d), ∀ t : Fin d, IsNonzeroBBitRat B ((Ω.planes l).normal t)) ∧
      (∀ l : Fin (1 + d + d), IsNonzeroBBitRat B (Ω.planes l).offset) ∧
      (∀ i : Fin 1, ∀ t : Fin d, IsNonzeroBBitRat B (pPos i t)) ∧
      (∀ j : Fin 1, ∀ t : Fin d, IsNonzeroBBitRat B (pNeg j t)) ∧
      AchievesMargin Ω pPos pNeg K ((1 / 4) * Real.log (∏ k : Fin d, (b k : ℝ))) := by
  -- Construct `2 * d + 1` bounding hyperplanes, ALL with nonzero `B`-bit rational entries.
  let w0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k : Fin d => (a k : ℝ) / (b k : ℝ)
  have hw0_ne : w0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x ⟨0, by omega⟩) h
    simp only [w0, PiLp.zero_apply] at h0
    have hpos : 0 < (a ⟨0, by omega⟩ : ℝ) / (b ⟨0, by omega⟩ : ℝ) :=
      div_pos (by exact_mod_cast (ha_rng ⟨0, by omega⟩).1)
        (by exact_mod_cast (show 0 < b ⟨0, by omega⟩ by have := hb2 ⟨0, by omega⟩; omega))
    linarith
  let L0 : Hyperplane d := ⟨w0, -(M : ℝ), hw0_ne⟩
  let wk : Fin d → EuclideanSpace ℝ (Fin d) := fun k =>
    WithLp.toLp 2 fun t : Fin d => if t = k then (1 : ℝ) else 1 / (4 * (d : ℝ))
  have hwk_ne (k : Fin d) : wk k ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x k) h
    simp [wk] at h0
  let Lpos : Fin d → Hyperplane d := fun k => ⟨wk k, 1, hwk_ne k⟩
  let Lneg : Fin d → Hyperplane d := fun k => ⟨-wk k, 5, neg_ne_zero.mpr (hwk_ne k)⟩
  let planes : Fin (1 + d + d) → Hyperplane d := fun idx =>
    if h0 : idx.val = 0 then L0
    else if h1 : idx.val < 1 + d then Lpos ⟨idx.val - 1, by omega⟩
    else Lneg ⟨idx.val - (1 + d), by omega⟩
  -- Define `p_- = (1, ..., 1)` and `p_+ = (2, ..., 2)`.
  let pNegPt : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ => (1 : ℝ)
  let pPosPt : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ => (2 : ℝ)
  have hL0_neg : L0.eval pNegPt = (∏ k : Fin d, (b k : ℝ))⁻¹ := by
    rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]
    simp only [L0, w0, pNegPt, dotProduct, mul_one, ← sub_eq_add_neg]
    exact hcrt
  have hL0_pos : L0.eval pPosPt = (M : ℝ) + 2 * (∏ k : Fin d, (b k : ℝ))⁻¹ := by
    rw [Hyperplane.eval_eq, ← dotProduct_eq_inner]
    simp only [L0, w0, pPosPt, dotProduct]
    have h2 : (∑ k : Fin d, (a k : ℝ) / (b k : ℝ) * 2) =
        2 * ∑ k : Fin d, (a k : ℝ) / (b k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
    linarith
  have hwk_eval (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      ⟪wk k, x⟫ = (1 - 1 / (4 * (d : ℝ))) * x k + (1 / (4 * (d : ℝ))) * ∑ t : Fin d, x t := by
    rw [← dotProduct_eq_inner]
    simp only [wk, dotProduct]
    have hsplit : ∑ t : Fin d, (if t = k then (1 : ℝ) else 1 / (4 * (d : ℝ))) * x t =
        (1 - 1 / (4 * (d : ℝ))) * x k + ∑ t : Fin d, (1 / (4 * (d : ℝ))) * x t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ (fun t => (1 / (4 * (d : ℝ))) * x t) (Finset.mem_univ k)]
      simp only [↓reduceIte, one_mul]
      have hcongr : ∑ t ∈ Finset.univ.erase k,
          (if t = k then (1 : ℝ) else 1 / (4 * (d : ℝ))) * x t =
          ∑ t ∈ Finset.univ.erase k, (1 / (4 * (d : ℝ))) * x t :=
        Finset.sum_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
      rw [hcongr]
      ring
    rw [hsplit, Finset.mul_sum]
  have hLpos_neg (k : Fin d) : (Lpos k).eval pNegPt = 2 + ((d : ℝ) - 1) / (4 * (d : ℝ)) := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [Lpos, Hyperplane.eval_eq, hwk_eval, pNegPt, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hdR]; ring
  have hLneg_neg (k : Fin d) : (Lneg k).eval pNegPt = 4 - ((d : ℝ) - 1) / (4 * (d : ℝ)) := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [Lneg, Hyperplane.eval_eq, inner_neg_left, hwk_eval, pNegPt, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hdR]; ring
  have hLpos_pos (k : Fin d) : (Lpos k).eval pPosPt = 3 + ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [Lpos, Hyperplane.eval_eq, hwk_eval, pPosPt, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hdR]; ring
  have hLneg_pos (k : Fin d) : (Lneg k).eval pPosPt = 3 - ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp only [Lneg, Hyperplane.eval_eq, inner_neg_left, hwk_eval, pPosPt, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hdR]; ring
  have hprod_pos : 0 < ∏ k : Fin d, (b k : ℝ) :=
    Finset.prod_pos fun k _ => by exact_mod_cast (show 0 < b k by have := hb2 k; omega)
  have hpNeg_mem : pNegPt ∈ ⋂ idx : Fin (1 + d + d), (planes idx).posHalfSpace := by
    rw [mem_iInter]
    intro idx
    rw [(planes idx).mem_posHalfSpace_iff]
    dsimp only [planes]
    split_ifs with h0 h1
    · rw [hL0_neg]; exact inv_pos.mpr hprod_pos
    · rw [hLpos_neg]
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      have hq : 0 ≤ ((d : ℝ) - 1) / (4 * (d : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
    · rw [hLneg_neg]
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      have hq : ((d : ℝ) - 1) / (4 * (d : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      linarith
  have hpPos_mem : pPosPt ∈ ⋂ idx : Fin (1 + d + d), (planes idx).posHalfSpace := by
    rw [mem_iInter]
    intro idx
    rw [(planes idx).mem_posHalfSpace_iff]
    dsimp only [planes]
    split_ifs with h0 h1
    · rw [hL0_pos]
      have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      have hinv : 0 < (∏ k : Fin d, (b k : ℝ))⁻¹ := inv_pos.mpr hprod_pos
      linarith
    · rw [hLpos_pos]
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      have hq : 0 ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
    · rw [hLneg_pos]
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      have hq : ((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      linarith
  -- Boundedness of `Ω`: `-1 ≤ ⟪wk k, x⟫ ≤ 5` for all `k` implies `|x k| ≤ 10`.
  have hbdd :
      Bornology.IsBounded (closure (⋂ idx : Fin (1 + d + d), (planes idx).posHalfSpace)) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := 10 * (d : ℝ))).subset ?_
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [mem_iInter] at hx
    have hbox (k : Fin d) : -1 ≤ ⟪wk k, x⟫ ∧ ⟪wk k, x⟫ ≤ 5 := by
      have hp1 : 0 < (planes ⟨1 + k.val, by omega⟩).eval x :=
        (planes ⟨1 + k.val, by omega⟩).mem_posHalfSpace_iff.mp (hx ⟨1 + k.val, by omega⟩)
      have hp2 : 0 < (planes ⟨1 + d + k.val, by omega⟩).eval x :=
        (planes ⟨1 + d + k.val, by omega⟩).mem_posHalfSpace_iff.mp (hx ⟨1 + d + k.val, by omega⟩)
      have heq1 : planes ⟨1 + k.val, by omega⟩ = Lpos k := by
        simp only [planes, show 1 + k.val ≠ 0 by omega, show 1 + k.val < 1 + d by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left]
      have heq2 : planes ⟨1 + d + k.val, by omega⟩ = Lneg k := by
        simp only [planes, show 1 + d + k.val ≠ 0 by omega,
          show ¬(1 + d + k.val < 1 + d) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [heq1] at hp1
      rw [heq2] at hp2
      simp only [Lpos, Lneg, Hyperplane.eval_eq, inner_neg_left] at hp1 hp2
      constructor <;> linarith
    have hsum_y :
        ∑ k : Fin d, ⟪wk k, x⟫ = (1 + ((d : ℝ) - 1) / (4 * (d : ℝ))) * ∑ t : Fin d, x t := by
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      calc ∑ k : Fin d, ⟪wk k, x⟫
          = ∑ k : Fin d, ((1 - 1 / (4 * (d : ℝ))) * x k +
              (1 / (4 * (d : ℝ))) * ∑ t : Fin d, x t) :=
            Finset.sum_congr rfl fun k _ => hwk_eval k x
        _ = (1 - 1 / (4 * (d : ℝ))) * (∑ k : Fin d, x k) +
              (d : ℝ) * ((1 / (4 * (d : ℝ))) * ∑ t : Fin d, x t) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (1 + ((d : ℝ) - 1) / (4 * (d : ℝ))) * ∑ t : Fin d, x t := by
            field_simp [hdR]; ring
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hcoef_ge1 : (1 : ℝ) ≤ 1 + ((d : ℝ) - 1) / (4 * (d : ℝ)) := by
      have : 0 ≤ ((d : ℝ) - 1) / (4 * (d : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
    have habs_sum : |∑ t : Fin d, x t| ≤ 5 * (d : ℝ) := by
      have h1 : |∑ k : Fin d, ⟪wk k, x⟫| ≤ 5 * (d : ℝ) := by
        calc |∑ k : Fin d, ⟪wk k, x⟫| ≤ ∑ k : Fin d, |⟪wk k, x⟫| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin d, (5 : ℝ) := Finset.sum_le_sum fun k _ =>
              abs_le.mpr ⟨by linarith [(hbox k).1], (hbox k).2⟩
          _ = 5 * (d : ℝ) := by simp [mul_comm]
      rw [hsum_y, abs_mul, abs_of_pos (by linarith)] at h1
      nlinarith [abs_nonneg (∑ t : Fin d, x t)]
    have hcoord (k : Fin d) : |x k| ≤ 10 := by
      have hk := hwk_eval k x
      have h1 : |⟪wk k, x⟫| ≤ 5 := abs_le.mpr ⟨by linarith [(hbox k).1], (hbox k).2⟩
      have h2 : |(1 / (4 * (d : ℝ))) * ∑ t : Fin d, x t| ≤ 5 / 4 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (d : ℝ)))]
        have : 1 / (4 * (d : ℝ)) * (5 * (d : ℝ)) = 5 / 4 := by
          field_simp [(by linarith : (d : ℝ) ≠ 0)]
        nlinarith [show (0 : ℝ) < 1 / (4 * (d : ℝ)) by positivity]
      have h3 : (1 - 1 / (4 * (d : ℝ))) * |x k| ≤ 25 / 4 := by
        have hpos_c : 0 < 1 - 1 / (4 * (d : ℝ)) := by
          have : 1 / (4 * (d : ℝ)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        rw [← abs_of_pos hpos_c, ← abs_mul]
        have heq : (1 - 1 / (4 * (d : ℝ))) * x k =
            ⟪wk k, x⟫ - (1 / (4 * (d : ℝ))) * ∑ t : Fin d, x t := by linarith
        rw [heq]
        linarith [abs_sub ⟪wk k, x⟫ ((1 / (4 * (d : ℝ))) * ∑ t : Fin d, x t)]
      have hc_ge : (3 / 4 : ℝ) ≤ 1 - 1 / (4 * (d : ℝ)) := by
        have : 1 / (4 * (d : ℝ)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      nlinarith [abs_nonneg (x k)]
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin d, ‖x k‖ ^ 2 ≤ (10 * (d : ℝ)) ^ 2 := by
      calc ∑ k : Fin d, ‖x k‖ ^ 2 ≤ ∑ _k : Fin d, (10 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun k _ => by
              rw [Real.norm_eq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (x k), hcoord k]) (hcoord k)
        _ = (d : ℝ) * 100 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
        _ ≤ (10 * (d : ℝ)) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  let Ω : PolytopeDomain d (1 + d + d) := ⟨planes, ⟨pNegPt, hpNeg_mem⟩, hbdd⟩
  have hpNeg_int : pNegPt ∈ interior Ω.carrier := by
    rw [Ω.interior_carrier_eq_openInter, Ω.openInter_eq]; exact hpNeg_mem
  have hpPos_int : pPosPt ∈ interior Ω.carrier := by
    rw [Ω.interior_carrier_eq_openInter, Ω.openInter_eq]; exact hpPos_mem
  -- Separating hyperplane `K : L0(x) = α`, where `α = √(L0(p_-) * L0(p_+))`.
  set α : ℝ := Real.sqrt (L0.eval pNegPt * L0.eval pPosPt)
  have hL0_neg_pos : 0 < L0.eval pNegPt := by rw [hL0_neg]; exact inv_pos.mpr hprod_pos
  have hL0_pos_pos : 0 < L0.eval pPosPt := by
    rw [hL0_pos]
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have h2 : 0 < (∏ k : Fin d, (b k : ℝ))⁻¹ := inv_pos.mpr hprod_pos
    linarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (mul_pos hL0_neg_pos hL0_pos_pos)
  have hL0_lt : L0.eval pNegPt < L0.eval pPosPt := by
    rw [hL0_neg, hL0_pos]
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have h2 : 0 < (∏ k : Fin d, (b k : ℝ))⁻¹ := inv_pos.mpr hprod_pos
    linarith
  let K : Hyperplane d := ⟨w0, -(M : ℝ) - α, hw0_ne⟩
  have hK_eval (x : EuclideanSpace ℝ (Fin d)) : K.eval x = L0.eval x - α := by
    simp only [K, L0, Hyperplane.eval_eq]; ring
  set N : ℝ := ∏ k : Fin d, (b k : ℝ)
  set γ : ℝ := (1 / 4) * Real.log N
  -- Check that `K` achieves margin `γ`.
  have hmargin : AchievesMargin Ω (fun _ : Fin 1 => pPosPt) (fun _ : Fin 1 => pNegPt) K γ := by
    have hKpos : 0 < K.eval pPosPt := by
      rw [hK_eval, sub_pos]
      have hsq : α ^ 2 < (L0.eval pPosPt) ^ 2 := by
        rw [Real.sq_sqrt (mul_pos hL0_neg_pos hL0_pos_pos).le]
        nlinarith only [hL0_pos_pos, hL0_lt]
      nlinarith only [hsq, hα_pos, hL0_pos_pos]
    have hKneg : K.eval pNegPt < 0 := by
      rw [hK_eval, sub_lt_zero]
      have hsq : (L0.eval pNegPt) ^ 2 < α ^ 2 := by
        rw [Real.sq_sqrt (mul_pos hL0_neg_pos hL0_pos_pos).le]
        nlinarith only [hL0_neg_pos, hL0_lt]
      nlinarith only [hsq, hα_pos, hL0_neg_pos]
    obtain ⟨_, _, _, hz⟩ := exists_crossing_on_segment Ω hpPos_int hpNeg_int
      (K.mem_posHalfSpace_iff.mpr hKpos) (K.mem_negHalfSpace_iff.mpr hKneg)
    have hne : (K.zeroSet ∩ interior Ω.carrier).Nonempty := ⟨_, hz⟩
    have hm_pos : 0 < 1 + d + d := by omega
    have hratio_ge : Real.sqrt N ≤ α / L0.eval pNegPt ∧ Real.sqrt N ≤ L0.eval pPosPt / α := by
      have hprod_ge : N ≤ L0.eval pPosPt / L0.eval pNegPt := by
        rw [hL0_pos, hL0_neg, div_inv_eq_mul]
        have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        have h2 : 0 < N⁻¹ := inv_pos.mpr hprod_pos
        have h3 : N * N⁻¹ = 1 := mul_inv_cancel₀ hprod_pos.ne'
        nlinarith only [h1, h2, h3, hprod_pos]
      have heq1 : α / L0.eval pNegPt = Real.sqrt (L0.eval pPosPt / L0.eval pNegPt) := by
        rw [Real.sqrt_div hL0_pos_pos.le,
          show α = Real.sqrt (L0.eval pNegPt) * Real.sqrt (L0.eval pPosPt)
            from Real.sqrt_mul hL0_neg_pos.le _,
          div_eq_div_iff hL0_neg_pos.ne' (Real.sqrt_pos.mpr hL0_neg_pos).ne']
        have hsq := Real.mul_self_sqrt hL0_neg_pos.le
        linear_combination Real.sqrt (L0.eval pPosPt) * hsq
      have heq2 : L0.eval pPosPt / α = Real.sqrt (L0.eval pPosPt / L0.eval pNegPt) := by
        have hα_mul : α = Real.sqrt (L0.eval pNegPt) * Real.sqrt (L0.eval pPosPt) :=
          Real.sqrt_mul hL0_neg_pos.le _
        rw [Real.sqrt_div hL0_pos_pos.le, hα_mul,
          div_eq_div_iff
            (mul_pos (Real.sqrt_pos.mpr hL0_neg_pos) (Real.sqrt_pos.mpr hL0_pos_pos)).ne'
            (Real.sqrt_pos.mpr hL0_neg_pos).ne']
        have hsq := Real.mul_self_sqrt hL0_pos_pos.le
        linear_combination -Real.sqrt (L0.eval pNegPt) * hsq
      exact ⟨heq1 ▸ Real.sqrt_le_sqrt hprod_ge, heq2 ▸ Real.sqrt_le_sqrt hprod_ge⟩
    have hsum6 (x : EuclideanSpace ℝ (Fin d)) :
        (Ω.planes ⟨1, by omega⟩).eval x + (Ω.planes ⟨1 + d, by omega⟩).eval x = 6 := by
      have heq1 : Ω.planes ⟨1, by omega⟩ = Lpos ⟨0, by omega⟩ := by
        simp only [Ω, planes, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) < 1 + d by omega,
          ↓reduceDIte, Nat.sub_self]
      have heq2 : Ω.planes ⟨1 + d, by omega⟩ = Lneg ⟨0, by omega⟩ := by
        simp only [Ω, planes, show 1 + d ≠ 0 by omega, show ¬(1 + d < 1 + d) by omega,
          ↓reduceDIte, Nat.sub_self]
      rw [heq1, heq2]
      simp only [Lpos, Lneg, Hyperplane.eval_eq, inner_neg_left]
      ring
    refine ⟨⟨fun _ => K.mem_posHalfSpace_iff.mpr hKpos, fun _ => K.mem_negHalfSpace_iff.mpr hKneg⟩,
      fun _ => Ω.le_hilbertDistToHyperplane hne ?_,
      fun _ => Ω.le_hilbertDistToHyperplane hne ?_⟩
    · rintro x ⟨hxK, hx⟩
      rw [Ω.hilbertDist_comm, Ω.hilbertDist_eq_birkhoff_eval hm_pos hpPos_int hx]
      have hx_L0 : L0.eval x = α := by
        have h0 : K.eval x = 0 := K.mem_zeroSet_iff.mp hxK
        rw [hK_eval] at h0; linarith
      have hx' := Ω.mem_interior_carrier_iff.mp hx
      have hp' := Ω.mem_interior_carrier_iff.mp hpPos_int
      have hidx0 : Ω.planes ⟨0, hm_pos⟩ = L0 := by simp [Ω, planes]
      -- Pick `k ∈ {1, 1 + d}` with `f_k(x) ≥ f_k(p_+)`.
      have hk_ex : ∃ k : Fin (1 + d + d), (Ω.planes k).eval pPosPt ≤ (Ω.planes k).eval x := by
        by_cases h : (Ω.planes ⟨1, by omega⟩).eval pPosPt ≤ (Ω.planes ⟨1, by omega⟩).eval x
        · exact ⟨⟨1, by omega⟩, h⟩
        · refine ⟨⟨1 + d, by omega⟩, ?_⟩
          linarith [hsum6 x, hsum6 pPosPt]
      obtain ⟨k, hk⟩ := hk_ex
      have hle_sup := Finset.le_sup' (f := fun jk : Fin (1 + d + d) × Fin (1 + d + d) =>
        Real.log (((Ω.planes jk.1).eval pPosPt / (Ω.planes jk.1).eval x) *
          ((Ω.planes jk.2).eval x / (Ω.planes jk.2).eval pPosPt)))
        (Finset.mem_univ (⟨0, hm_pos⟩, k))
      have hge_sqrt : Real.sqrt N ≤
          ((Ω.planes ⟨0, hm_pos⟩).eval pPosPt / (Ω.planes ⟨0, hm_pos⟩).eval x) *
            ((Ω.planes k).eval x / (Ω.planes k).eval pPosPt) := by
        rw [hidx0, hx_L0]
        calc Real.sqrt N ≤ L0.eval pPosPt / α := hratio_ge.2
          _ = (L0.eval pPosPt / α) * 1 := (mul_one _).symm
          _ ≤ (L0.eval pPosPt / α) * ((Ω.planes k).eval x / (Ω.planes k).eval pPosPt) :=
              mul_le_mul_of_nonneg_left ((one_le_div (hp' k)).mpr hk)
                (div_nonneg hL0_pos_pos.le hα_pos.le)
      have hlog : (1 / 2) * Real.log N ≤
          Real.log (((Ω.planes ⟨0, hm_pos⟩).eval pPosPt / (Ω.planes ⟨0, hm_pos⟩).eval x) *
            ((Ω.planes k).eval x / (Ω.planes k).eval pPosPt)) := by
        rw [show (1 / 2 : ℝ) * Real.log N = Real.log N / 2 by ring, ← Real.log_sqrt hprod_pos.le]
        exact Real.log_le_log (Real.sqrt_pos.mpr hprod_pos) hge_sqrt
      have hγ_def : γ = (1 / 4) * Real.log N := rfl
      linarith only [hle_sup, hlog, hγ_def]
    · rintro x ⟨hxK, hx⟩
      rw [Ω.hilbertDist_comm, Ω.hilbertDist_eq_birkhoff_eval hm_pos hpNeg_int hx]
      have hx_L0 : L0.eval x = α := by
        have h0 : K.eval x = 0 := K.mem_zeroSet_iff.mp hxK
        rw [hK_eval] at h0; linarith only [h0]
      have hx' := Ω.mem_interior_carrier_iff.mp hx
      have hp' := Ω.mem_interior_carrier_iff.mp hpNeg_int
      have hidx0 : Ω.planes ⟨0, hm_pos⟩ = L0 := by simp [Ω, planes]
      -- Pick `j ∈ {1, 1 + d}` with `f_j(x) ≤ f_j(p_-)`.
      have hj_ex : ∃ j : Fin (1 + d + d), (Ω.planes j).eval x ≤ (Ω.planes j).eval pNegPt := by
        by_cases h : (Ω.planes ⟨1, by omega⟩).eval x ≤ (Ω.planes ⟨1, by omega⟩).eval pNegPt
        · exact ⟨⟨1, by omega⟩, h⟩
        · refine ⟨⟨1 + d, by omega⟩, ?_⟩
          linarith only [h, hsum6 x, hsum6 pNegPt]
      obtain ⟨j, hj⟩ := hj_ex
      have hle_sup := Finset.le_sup' (f := fun jk : Fin (1 + d + d) × Fin (1 + d + d) =>
        Real.log (((Ω.planes jk.1).eval pNegPt / (Ω.planes jk.1).eval x) *
          ((Ω.planes jk.2).eval x / (Ω.planes jk.2).eval pNegPt)))
        (Finset.mem_univ (j, ⟨0, hm_pos⟩))
      have hge_sqrt : Real.sqrt N ≤
          ((Ω.planes j).eval pNegPt / (Ω.planes j).eval x) *
            ((Ω.planes ⟨0, hm_pos⟩).eval x / (Ω.planes ⟨0, hm_pos⟩).eval pNegPt) := by
        rw [hidx0, hx_L0]
        calc Real.sqrt N ≤ α / L0.eval pNegPt := hratio_ge.1
          _ = 1 * (α / L0.eval pNegPt) := (one_mul _).symm
          _ ≤ ((Ω.planes j).eval pNegPt / (Ω.planes j).eval x) * (α / L0.eval pNegPt) :=
              mul_le_mul_of_nonneg_right ((one_le_div (hx' j)).mpr hj)
                (div_nonneg hα_pos.le hL0_neg_pos.le)
      have hlog : (1 / 2) * Real.log N ≤
          Real.log (((Ω.planes j).eval pNegPt / (Ω.planes j).eval x) *
            ((Ω.planes ⟨0, hm_pos⟩).eval x / (Ω.planes ⟨0, hm_pos⟩).eval pNegPt)) := by
        rw [show (1 / 2 : ℝ) * Real.log N = Real.log N / 2 by ring, ← Real.log_sqrt hprod_pos.le]
        exact Real.log_le_log (Real.sqrt_pos.mpr hprod_pos) hge_sqrt
      have hγ_def : γ = (1 / 4) * Real.log N := rfl
      linarith only [hle_sup, hlog, hγ_def]
  -- Helper for nonzero `B`-bit rationals.
  have hnz_int (z : ℤ) (h1 : 1 ≤ |z|) (h2 : |z| ≤ (2 ^ B : ℕ)) :
      IsNonzeroBBitRat B (z : ℝ) :=
    ⟨z, 1, h1, h2, by norm_num, by exact_mod_cast Nat.one_le_two_pow, by simp⟩
  have h1_le_2B : (1 : ℤ) ≤ ((2 ^ B : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have h4d_le_2B : ((4 * d : ℕ) : ℤ) ≤ ((2 ^ B : ℕ) : ℤ) := by
    exact_mod_cast (show 4 * d ≤ 2 ^ B by omega)
  have hnz_inv4d : IsNonzeroBBitRat B (1 / (4 * (d : ℝ))) :=
    ⟨1, (4 * d : ℕ), by norm_num, by simpa only [abs_one] using h1_le_2B,
      by exact_mod_cast (show 1 ≤ 4 * d by omega),
      by simpa only [Int.abs_natCast] using h4d_le_2B, by push_cast; rfl⟩
  have hnz_neg_inv4d : IsNonzeroBBitRat B (-(1 / (4 * (d : ℝ)))) :=
    ⟨-1, (4 * d : ℕ), by norm_num, by simpa only [abs_neg, abs_one] using h1_le_2B,
      by exact_mod_cast (show 1 ≤ 4 * d by omega),
      by simpa only [Int.abs_natCast] using h4d_le_2B, by push_cast; ring⟩
  refine ⟨Ω, fun _ => pPosPt, fun _ => pNegPt, K,
    fun _ => hpPos_int, fun _ => hpNeg_int, ?_, ?_, ?_, ?_, hmargin⟩
  · intro idx t
    dsimp only [Ω, planes]
    split_ifs with h0 h1
    · refine ⟨(a t : ℤ), (b t : ℤ), ?_, ?_, ?_, ?_, by rfl⟩
      · exact_mod_cast (ha_rng t).1
      · exact_mod_cast ((ha_rng t).2.trans (hb_lt t)).le
      · have := hb2 t; exact_mod_cast (show 1 ≤ b t by omega)
      · exact_mod_cast (hb_lt t).le
    · dsimp only [Lpos, wk]
      split_ifs
      · simpa using hnz_int 1 (by norm_num) (by simpa only [abs_one] using h1_le_2B)
      · exact hnz_inv4d
    · dsimp only [Lneg, wk, PiLp.neg_apply]
      split_ifs
      · simpa using hnz_int (-1) (by norm_num) (by simpa only [abs_neg, abs_one] using h1_le_2B)
      · exact hnz_neg_inv4d
  · intro idx
    dsimp only [Ω, planes]
    split_ifs with h0 h1
    · simpa [L0] using hnz_int (-(M : ℤ))
        (by rw [abs_neg, Int.abs_natCast]; exact_mod_cast hM1)
        (by rw [abs_neg, Int.abs_natCast]; exact_mod_cast (show M ≤ 2 ^ B by omega))
    · simpa using hnz_int 1 (by norm_num) (by simpa only [abs_one] using h1_le_2B)
    · simpa using hnz_int 5 (by norm_num) (by norm_num; exact_mod_cast (show 5 ≤ 2 ^ B by omega))
  · intro _ _
    simpa [pPosPt] using hnz_int 2 (by norm_num)
      (by norm_num; exact_mod_cast (show 2 ≤ 2 ^ B by omega))
  · intro _ _
    simpa [pNegPt] using hnz_int 1 (by norm_num) (by simpa only [abs_one] using h1_le_2B)

/-- **Source note disproof of literal Lemma 3.1 (`max-margin`, `main.tex:342–344`)**:
for every constant `C : ℝ`, there exist dimensions `(d, m, B)` and a valid bounded
full-dimensional polytope `Ω` in `ℝ^d` with interior points `pPos, pNeg` whose coordinates and
hyperplane coefficients are ALL nonzero `B`-bit rationals (`IsNonzeroBBitRat B`), together with
a separating hyperplane `K` achieving Hilbert margin `γ > C * (B + log d)` (in fact
`γ = Ω(d B)`). -/
theorem max_margin_literal_O_B_add_log_d_false :
    ∀ C : ℝ, ∃ (d m B : ℕ) (Ω : PolytopeDomain d m)
      (pPos pNeg : Fin 1 → EuclideanSpace ℝ (Fin d)) (K : Hyperplane d) (γ : ℝ),
      2 ≤ d ∧ 1 ≤ B ∧
      (∀ i, pPos i ∈ interior Ω.carrier) ∧
      (∀ j, pNeg j ∈ interior Ω.carrier) ∧
      (∀ l : Fin m, ∀ t : Fin d, IsNonzeroBBitRat B ((Ω.planes l).normal t)) ∧
      (∀ l : Fin m, IsNonzeroBBitRat B (Ω.planes l).offset) ∧
      (∀ i : Fin 1, ∀ t : Fin d, IsNonzeroBBitRat B (pPos i t)) ∧
      (∀ j : Fin 1, ∀ t : Fin d, IsNonzeroBBitRat B (pNeg j t)) ∧
      AchievesMargin Ω pPos pNeg K γ ∧
      C * ((B : ℝ) + Real.log (d : ℝ)) < γ := by
  intro C
  set d : ℕ := max 2 (Nat.ceil (32 * (max C 0 + 1)))
  have hd2 : 2 ≤ d := le_max_left _ _
  have hd_large : 32 * (max C 0 + 1) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  let q : Fin d → ℕ := fun k => Nat.nth Nat.Prime k.val
  have hq_prime (k : Fin d) : Nat.Prime (q k) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k.val
  have hq_inj : Function.Injective q := fun j k h =>
    Fin.ext ((Nat.nth_injective Nat.infinite_setOfPred_prime) h)
  set Q : ℕ := Finset.univ.sup q
  set hB : ℕ := max (Nat.clog 2 (Q + 2) + 1) (Nat.clog 2 (4 * d + 6) + 1)
  set B : ℕ := 2 * hB
  have hB1 : 1 ≤ B := by omega
  have h2hB_gt_q (k : Fin d) : q k < 2 ^ hB := by
    have h1 : q k ≤ Q := Finset.le_sup (Finset.mem_univ k)
    have h2 : Q + 2 ≤ 2 ^ Nat.clog 2 (Q + 2) := Nat.le_pow_clog (by norm_num) (Q + 2)
    have h3 : 2 ^ Nat.clog 2 (Q + 2) ≤ 2 ^ hB :=
      Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.le_succ _) (le_max_left _ _))
    omega
  have h2B_gt_4d : 4 * d + 6 ≤ 2 ^ B := by
    have h1 : 4 * d + 6 ≤ 2 ^ Nat.clog 2 (4 * d + 6) := Nat.le_pow_clog (by norm_num) _
    have h2 : 2 ^ Nat.clog 2 (4 * d + 6) ≤ 2 ^ B :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact h1.trans h2
  have hb_ex (k : Fin d) : ∃ e : ℕ, 1 ≤ e ∧ 2 ^ hB ≤ q k ^ e ∧ q k ^ e < 2 ^ B := by
    set e := Nat.log (q k) (2 ^ B - 1)
    have hqk2 : 2 ≤ q k := (hq_prime k).two_le
    have h2B2 : 2 ≤ 2 ^ B := Nat.le_self_pow (by omega) 2
    have hpow_le : q k ^ e ≤ 2 ^ B - 1 := Nat.pow_log_le_self (q k) (by omega)
    have hpow_lt : 2 ^ B - 1 < q k ^ (e + 1) :=
      Nat.lt_pow_succ_log_self (hq_prime k).one_lt (2 ^ B - 1)
    have hpow_lt_2B : q k ^ e < 2 ^ B := by omega
    have h2B_eq : 2 ^ B = 2 ^ hB * 2 ^ hB := by rw [← pow_add]; congr 1; omega
    have hge : 2 ^ hB ≤ q k ^ e := by
      by_contra hlt
      push Not at hlt
      have h1 : q k ^ (e + 1) = q k ^ e * q k := pow_succ _ _
      have h2 : q k ^ e * q k ≤ (2 ^ hB - 1) * (2 ^ hB - 1) :=
        Nat.mul_le_mul (by omega) (by have := h2hB_gt_q k; omega)
      have h3 : (2 ^ hB - 1) * (2 ^ hB - 1) ≤ 2 ^ B - 1 := by
        have hpos : 1 ≤ 2 ^ hB := Nat.one_le_two_pow
        have h2B_eqZ : ((2 ^ B : ℕ) : ℤ) = ((2 ^ hB : ℕ) : ℤ) * ((2 ^ hB : ℕ) : ℤ) := by
          exact_mod_cast h2B_eq
        zify [hpos, show 1 ≤ 2 ^ B from Nat.one_le_two_pow]
        nlinarith [h2B_eqZ]
      omega
    have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at hge
      have : 2 ≤ 2 ^ hB := Nat.le_self_pow (by omega) 2
      omega
    exact ⟨e, he1, hge, hpow_lt_2B⟩
  choose e he1 hb_ge hb_lt using hb_ex
  let b : Fin d → ℕ := fun k => q k ^ e k
  have hb2 (k : Fin d) : 2 ≤ b k := (Nat.le_self_pow (by omega) 2).trans (hb_ge k)
  have hcop : Pairwise fun j k => Nat.Coprime (b j) (b k) := fun j k hjk =>
    ((Nat.coprime_primes (hq_prime j) (hq_prime k)).mpr (fun h => hjk (hq_inj h))).pow _ _
  obtain ⟨a, M, ha_rng, hM1, hMd, hcrt⟩ := exists_crt_unit_fraction hd2 hb2 hcop
  obtain ⟨Ω, pPos, pNeg, K, hpPos_int, hpNeg_int, hnorm, hoff, hpPos_rat, hpNeg_rat, hmargin⟩ :=
    exists_crt_polytope_margin hd2 h2B_gt_4d hb2 hb_lt ha_rng hM1 hMd.le hcrt
  set N : ℝ := ∏ k : Fin d, (b k : ℝ)
  set γ : ℝ := (1 / 4) * Real.log N
  have hN_ge : (2 : ℝ) ^ (d * hB) ≤ N := by
    calc (2 : ℝ) ^ (d * hB) = ∏ _k : Fin d, (2 : ℝ) ^ hB := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      _ ≤ ∏ k : Fin d, (b k : ℝ) := by
          gcongr with k _
          exact_mod_cast hb_ge k
  have hlogN : (d : ℝ) * (hB : ℝ) * Real.log 2 ≤ Real.log N := by
    have h1 := Real.log_le_log (by positivity) hN_ge
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have hlog_d_lt_B : Real.log (d : ℝ) < (B : ℝ) := by
    have h1 : (d : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast (show d < 2 ^ B by omega)
    have h2 : Real.log (d : ℝ) < (B : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) h1
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1e := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith only [h1e]
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB1
    nlinarith only [h2, hlog2_lt1, hB_pos]
  have hγ_gt : C * ((B : ℝ) + Real.log (d : ℝ)) < γ := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hneg := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      rw [Real.exp_neg] at hneg
      have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
      have hinv : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by linarith only [hneg]
      have hmul := mul_lt_mul_of_pos_right hinv hpos
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith only [hmul]
    have hγ_lo : (d : ℝ) * (B : ℝ) / 16 < γ := by
      have hB_eq : (B : ℝ) = 2 * (hB : ℝ) := by exact_mod_cast rfl
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hhB_pos : (0 : ℝ) < hB := by exact_mod_cast (show 0 < hB by omega)
      have hγ_def : γ = (1 / 4) * Real.log N := rfl
      have h1 : (d : ℝ) * (hB : ℝ) * (1 / 2) < (d : ℝ) * (hB : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_left hlog2_gt (mul_pos hd_pos hhB_pos)
      have h2 : (d : ℝ) * (B : ℝ) / 4 = (d : ℝ) * (hB : ℝ) * (1 / 2) := by
        rw [hB_eq]; ring
      linarith only [hlogN, h1, h2, hγ_def]
    have hC_le : C * ((B : ℝ) + Real.log (d : ℝ)) ≤ (max C 0 + 1) * (2 * (B : ℝ)) := by
      have h1 : (B : ℝ) + Real.log (d : ℝ) ≤ 2 * (B : ℝ) := by linarith only [hlog_d_lt_B]
      have h2 : 0 ≤ (B : ℝ) + Real.log (d : ℝ) := by
        have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
        positivity
      calc C * ((B : ℝ) + Real.log (d : ℝ)) ≤ (max C 0 + 1) * ((B : ℝ) + Real.log (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [le_max_left C 0]) h2
        _ ≤ (max C 0 + 1) * (2 * (B : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith only [le_max_right C 0])
    have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB1
    nlinarith only [hγ_lo, hC_le, hd_large, hB_pos]
  exact ⟨d, 1 + d + d, B, Ω, pPos, pNeg, K, γ, hd2, hB1, hpPos_int, hpNeg_int,
    hnorm, hoff, hpPos_rat, hpNeg_rat, hmargin, hγ_gt⟩

end Papers.arxiv_2601_13410
