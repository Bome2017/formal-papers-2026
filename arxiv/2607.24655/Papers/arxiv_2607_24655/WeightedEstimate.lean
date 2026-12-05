module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fornal, Yu-Chen Sun, "On the problem of
   large gcd for disjoint residue classes", arXiv:2607.24655, https://arxiv.org/abs/2607.24655.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24655.Defs
public import Papers.arxiv_2607_24655.StructuralLemma
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Fourier Positivity and Weighted Partition Bound

This module formalizes the Möbius AM-QM positivity lemma via discrete Fourier analysis on
`ZMod s`, defines the weighted pairwise gcd sum `weightedGcdSum`, establishes matching quadratic
lower and logarithmic upper bounds on `weightedGcdSum`, and deduces both explicit and uniform
versions of the weighted partition estimate `weighted_partition_bound`. All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_24655.residueBlockSum`: sum of a real sequence over indices modulo `r`.
- `Papers.arxiv_2607_24655.mobius_am_qm`: nonnegativity of the Möbius-weighted block-sum
  quadratic form.
- `Papers.arxiv_2607_24655.weightedGcdSum`: weighted pairwise gcd sum over a divisor class `C`.
- `Papers.arxiv_2607_24655.partitionKi_sq_le_weightedGcdSum`,
  `Papers.arxiv_2607_24655.weightedGcdSum_le`: lower and upper bounds on `weightedGcdSum`.
- `Papers.arxiv_2607_24655.weighted_partition_bound_explicit`,
  `Papers.arxiv_2607_24655.weighted_partition_bound`: weighted partition upper bound.
-/

public section

namespace Papers.arxiv_2607_24655

section FourierPositivity

/-- Sum of `x k` over indices `k ∈ [0, s)` congruent to `j` modulo `r`. -/
def residueBlockSum (s r : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range s).filter (fun k ↦ k % r = j % r), x k

/-- Definitional equality for `residueBlockSum`. -/
theorem residueBlockSum_def (s r : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    residueBlockSum s r x j =
      ∑ k ∈ (Finset.range s).filter (fun k ↦ k % r = j % r), x k := by rw [residueBlockSum]

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) : ∑ j : ZMod N, g j.val = ∑ j ∈ Finset.range N, g j := by
  refine Finset.sum_bij (fun j _ ↦ j.val)
    (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
    (fun _ _ _ _ h ↦ ZMod.val_injective N h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨(m : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj hnorm]

private lemma zmod_parseval_sq {r : ℕ} [NeZero r] (a : ZMod r → ℂ) :
    ∑ ℓ : ZMod r, ‖ZMod.dft a ℓ‖ ^ 2 = (r : ℝ) * ∑ j : ZMod r, ‖a j‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hC : (∑ ℓ : ZMod r, ((‖ZMod.dft a ℓ‖ ^ 2 : ℝ) : ℂ)) =
      ((r : ℝ) : ℂ) * ∑ j : ZMod r, ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm, ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, star_stdAddChar, neg_neg,
      Finset.sum_mul_sum]
    conv_lhs => arg 2; ext ℓ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    calc ∑ j₂ : ZMod r, ∑ ℓ : ZMod r, ∑ j₁ : ZMod r,
          ZMod.stdAddChar (-(j₁ * ℓ)) * a j₁ * (ZMod.stdAddChar (j₂ * ℓ) * starRingEnd ℂ (a j₂))
        = ∑ j₂ : ZMod r, ∑ j₁ : ZMod r, a j₁ * starRingEnd ℂ (a j₂) *
            ∑ ℓ : ZMod r, ZMod.stdAddChar (ℓ * (j₂ - j₁)) := by
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          have hmul : ZMod.stdAddChar (-(j₁ * ℓ)) * ZMod.stdAddChar (j₂ * ℓ) =
              ZMod.stdAddChar (ℓ * (j₂ - j₁)) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          rw [← hmul]; ring
      _ = ∑ j₂ : ZMod r, ∑ j₁ : ZMod r, a j₁ * starRingEnd ℂ (a j₂) *
            (if j₂ - j₁ = 0 then ((r : ℝ) : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [AddChar.sum_mulShift (j₂ - j₁) (ZMod.isPrimitive_stdAddChar r), ZMod.card r]; simp
      _ = ((r : ℝ) : ℂ) * ∑ j : ZMod r, a j * starRingEnd ℂ (a j) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          have hite : ∀ j₂ : ZMod r,
              a j₁ * starRingEnd ℂ (a j₂) * (if j₂ - j₁ = 0 then ((r : ℝ) : ℂ) else 0) =
                if j₂ = j₁ then ((r : ℝ) : ℂ) * (a j₁ * starRingEnd ℂ (a j₁)) else 0 := fun j₂ ↦
            if h : j₂ = j₁ then by subst h; simp [mul_comm] else by simp [h, sub_ne_zero.mpr h]
          simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hC)

private lemma dft_residueBlockSum {s e r : ℕ} [NeZero s] [NeZero r] (her : e * r = s)
    (he_pos : 0 < e) (x : ℕ → ℝ) (ℓ : ZMod r) :
    ZMod.dft (fun j : ZMod r ↦ (residueBlockSum s r x j.val : ℂ)) ℓ =
      ZMod.dft (fun u : ZMod s ↦ (x u.val : ℂ)) ((ℓ.val * e : ℕ) : ZMod s) := by
  have hr_pos : 0 < r := NeZero.pos r
  rw [ZMod.dft_apply, ZMod.dft_apply]
  have hfib :
      ∑ j : ZMod r, ZMod.stdAddChar (-(j * ℓ)) • (residueBlockSum s r x j.val : ℂ) =
        ∑ j : ZMod r, ∑ k ∈ (Finset.range s).filter (fun k : ℕ ↦ (k : ZMod r) = j),
          ZMod.stdAddChar (-((k : ZMod r) * ℓ)) * (x k : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, residueBlockSum_def, Complex.ofReal_sum, Finset.mul_sum]
    have hfilt : (Finset.range s).filter (fun k : ℕ ↦ k % r = j.val % r) =
        (Finset.range s).filter (fun k : ℕ ↦ (k : ZMod r) = j) := by
      ext k
      simp only [Finset.mem_filter, and_congr_right_iff, Nat.mod_eq_of_lt (ZMod.val_lt j)]
      exact fun _ ↦ ⟨fun hk ↦ ZMod.val_injective r (by rw [ZMod.val_natCast, hk]),
        fun hk ↦ by rw [← hk, ZMod.val_natCast]⟩
    rw [hfilt]; exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hfib, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  have hchar : ∀ k : ℕ, ZMod.stdAddChar (-((k : ZMod r) * ℓ)) =
      ZMod.stdAddChar (-((k : ZMod s) * ((ℓ.val * e : ℕ) : ZMod s))) := fun k ↦ by
    have h1 : -((k : ZMod r) * ℓ) = ((-((k : ℤ) * (ℓ.val : ℤ)) : ℤ) : ZMod r) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have h2 : -((k : ZMod s) * ((ℓ.val * e : ℕ) : ZMod s)) =
        ((-((k : ℤ) * (ℓ.val : ℤ) * (e : ℤ)) : ℤ) : ZMod s) := by push_cast; ring
    rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    have hs_eq : (s : ℂ) = (e : ℂ) * (r : ℂ) := by exact_mod_cast her.symm
    have heC : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    congr 1; rw [hs_eq]; push_cast; field_simp
  simp_rw [hchar]
  symm
  calc ∑ u : ZMod s, ZMod.stdAddChar (-(u * ((ℓ.val * e : ℕ) : ZMod s))) • (x u.val : ℂ)
      = ∑ u : ZMod s, ZMod.stdAddChar
          (-((u.val : ZMod s) * ((ℓ.val * e : ℕ) : ZMod s))) * (x u.val : ℂ) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [smul_eq_mul, ZMod.natCast_zmod_val]
    _ = ∑ k ∈ Finset.range s,
          ZMod.stdAddChar (-((k : ZMod s) * ((ℓ.val * e : ℕ) : ZMod s))) * (x k : ℂ) :=
        sum_zmod_eq_sum_range fun k : ℕ ↦
          ZMod.stdAddChar (-((k : ZMod s) * ((ℓ.val * e : ℕ) : ZMod s))) * (x k : ℂ)

private lemma sum_moebius_divisors_real (n : ℕ) :
    ∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℝ) = if n = 1 then 1 else 0 := by
  have hz : ∑ e ∈ n.divisors, ArithmeticFunction.moebius e = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  exact_mod_cast hz

private lemma sum_divisors_mul_sum_range_div {s : ℕ} (hs : 1 ≤ s) (g : ℕ → ℝ) :
    ∑ e ∈ s.divisors, (ArithmeticFunction.moebius e : ℝ) *
        ∑ ℓ ∈ Finset.range (s / e), g (ℓ * e) =
      ∑ t ∈ Finset.range s,
        g t * ∑ e ∈ (Nat.gcd s t).divisors, (ArithmeticFunction.moebius e : ℝ) := by
  have hs0 : s ≠ 0 := by omega
  have hstep : ∀ e ∈ s.divisors,
      ∑ ℓ ∈ Finset.range (s / e), g (ℓ * e) = ∑ t ∈ Finset.range s, if e ∣ t then g t else 0 := by
    intro e he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have her : e * (s / e) = s := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ * e) ?_ (fun _ _ _ _ h ↦ mul_right_cancel₀ he_pos.ne' h)
      ?_ (fun _ _ ↦ rfl)
    · intro ℓ hℓ
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_left e ℓ⟩
      have := Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hℓ) he_pos
      rwa [mul_comm (s / e) e, her] at this
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_range, het⟩
      refine ⟨t / e, Finset.mem_range.mpr ?_, Nat.div_mul_cancel het⟩
      exact Nat.lt_of_mul_lt_mul_right (by
        rw [Nat.div_mul_cancel het, mul_comm (s / e) e, her]
        exact Finset.mem_range.mp ht_range)
  calc
    ∑ e ∈ s.divisors, (ArithmeticFunction.moebius e : ℝ) * ∑ ℓ ∈ Finset.range (s / e), g (ℓ * e)
        = ∑ e ∈ s.divisors, ∑ t ∈ Finset.range s,
            if e ∣ t then (ArithmeticFunction.moebius e : ℝ) * g t else 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [hstep e he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : e ∣ t <;> simp [h]
    _ = ∑ t ∈ Finset.range s, ∑ e ∈ s.divisors,
          if e ∣ t then (ArithmeticFunction.moebius e : ℝ) * g t else 0 := Finset.sum_comm
    _ = ∑ t ∈ Finset.range s,
          g t * ∑ e ∈ (Nat.gcd s t).divisors, (ArithmeticFunction.moebius e : ℝ) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hgcd0 : Nat.gcd s t ≠ 0 := (Nat.gcd_pos_of_pos_left t (by omega)).ne'
      have hfilt : s.divisors.filter (fun e ↦ e ∣ t) = (Nat.gcd s t).divisors := by
        ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hs0, hgcd0,
          ne_eq, not_false_eq_true, and_true]
      rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _

/-- Möbius AM-QM positivity lemma: for `1 ≤ s` and any sequence `x : ℕ → ℝ`, the
Möbius-weighted quadratic form of residue block sums is nonnegative. -/
theorem mobius_am_qm {s : ℕ} (hs : 1 ≤ s) (x : ℕ → ℝ) :
    0 ≤ ∑ e ∈ s.divisors, (ArithmeticFunction.moebius e : ℝ) * ((s / e : ℕ) : ℝ) *
      ∑ j ∈ Finset.range (s / e), (residueBlockSum s (s / e) x j) ^ 2 := by
  have : NeZero s := ⟨by omega⟩
  let xHat : ZMod s → ℂ := ZMod.dft fun u : ZMod s ↦ (x u.val : ℂ)
  have he_term : ∀ e ∈ s.divisors,
      ((s / e : ℕ) : ℝ) * ∑ j ∈ Finset.range (s / e), (residueBlockSum s (s / e) x j) ^ 2 =
        ∑ ℓ ∈ Finset.range (s / e), ‖xHat ((ℓ * e : ℕ) : ZMod s)‖ ^ 2 := by
    intro e he
    have hr_pos : 0 < s / e := Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he)) (Nat.pos_of_mem_divisors he)
    have : NeZero (s / e) := ⟨hr_pos.ne'⟩
    have hsum_j : ∑ j : ZMod (s / e), ‖(residueBlockSum s (s / e) x j.val : ℂ)‖ ^ 2 =
        ∑ j ∈ Finset.range (s / e), (residueBlockSum s (s / e) x j) ^ 2 := by
      simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact sum_zmod_eq_sum_range fun j ↦ (residueBlockSum s (s / e) x j) ^ 2
    have hsum_l : ∑ ℓ : ZMod (s / e),
          ‖ZMod.dft (fun j : ZMod (s / e) ↦ (residueBlockSum s (s / e) x j.val : ℂ)) ℓ‖ ^ 2 =
        ∑ ℓ ∈ Finset.range (s / e), ‖xHat ((ℓ * e : ℕ) : ZMod s)‖ ^ 2 := by
      have her := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
      simp_rw [dft_residueBlockSum her (Nat.pos_of_mem_divisors he) x]
      exact sum_zmod_eq_sum_range fun ℓ ↦ ‖xHat ((ℓ * e : ℕ) : ZMod s)‖ ^ 2
    rw [← hsum_j, ← hsum_l]
    exact (zmod_parseval_sq (fun j : ZMod (s / e) ↦ (residueBlockSum s (s / e) x j.val : ℂ))).symm
  have hrewrite :
      ∑ e ∈ s.divisors, (ArithmeticFunction.moebius e : ℝ) * ((s / e : ℕ) : ℝ) *
          ∑ j ∈ Finset.range (s / e), (residueBlockSum s (s / e) x j) ^ 2 =
        ∑ t ∈ Finset.range s, ‖xHat (t : ZMod s)‖ ^ 2 *
          ∑ e ∈ (Nat.gcd s t).divisors, (ArithmeticFunction.moebius e : ℝ) := by
    calc _ = ∑ e ∈ s.divisors, (ArithmeticFunction.moebius e : ℝ) *
            ∑ ℓ ∈ Finset.range (s / e), ‖xHat ((ℓ * e : ℕ) : ZMod s)‖ ^ 2 :=
          Finset.sum_congr rfl fun e he ↦ by rw [mul_assoc, he_term e he]
      _ = _ := sum_divisors_mul_sum_range_div hs fun t ↦ ‖xHat (t : ZMod s)‖ ^ 2
  rw [hrewrite]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  rw [sum_moebius_divisors_real]
  split_ifs <;> positivity

end FourierPositivity

section WeightedGcdLowerBound

/-- Weighted pairwise gcd sum over a subset `C ⊆ Finset.Icc 1 d`. -/
noncomputable def weightedGcdSum {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ)
    (C : Finset ℕ) : ℝ :=
  ∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
    if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
      vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0

/-- Definitional equality for `weightedGcdSum`. -/
theorem weightedGcdSum_def {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ) (C : Finset ℕ) :
    weightedGcdSum f d C =
      ∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
        if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
          vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0 := by
  rw [weightedGcdSum]

private def resMod (r : ℕ) (z : ℤ) : ℕ := (z % (r : ℤ)).toNat

private lemma resMod_lt {r : ℕ} (hr : 0 < r) (z : ℤ) : resMod r z < r := by
  have hrZ : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr
  exact Int.ofNat_lt.mp (by
    rw [resMod, Int.toNat_of_nonneg (Int.emod_nonneg z hrZ.ne')]; exact Int.emod_lt_of_pos z hrZ)

private lemma natCast_resMod {r : ℕ} (hr : 0 < r) (z : ℤ) : (resMod r z : ℤ) = z % (r : ℤ) := by
  rw [resMod, Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hr).ne')]

private lemma resMod_eq_iff_dvd {r : ℕ} (hr : 0 < r) (z₁ z₂ : ℤ) :
    resMod r z₁ = resMod r z₂ ↔ (r : ℤ) ∣ z₁ - z₂ := by
  refine ⟨fun h ↦ Int.modEq_iff_dvd.mp ?_, fun hdvd ↦ ?_⟩
  · have hmod : z₁ % (r : ℤ) = z₂ % (r : ℤ) := by
      rw [← natCast_resMod hr z₁, ← natCast_resMod hr z₂, h]
    exact hmod.symm
  · rw [resMod, resMod, (Int.modEq_iff_dvd.mpr hdvd).symm]

private lemma resMod_mod_of_dvd {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (hrq : r ∣ q) (z : ℤ) :
    resMod q z % r = resMod r z := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod, natCast_resMod hq z, natCast_resMod hr z]
  exact Int.emod_emod_of_dvd z (Int.natCast_dvd_natCast.mpr hrq)

private lemma ite_dvd_mul_gcd_eq_sum_moebius {d n m : ℕ} (hn : n ∈ Finset.Icc 1 d)
    (_hm : m ∈ Finset.Icc 1 d) (a : ℤ) :
    (if (Nat.gcd n m : ℤ) ∣ a then (Nat.gcd n m : ℝ) else 0) =
      ∑ q ∈ Finset.Icc 1 d, ∑ e ∈ q.divisors,
        if (q ∣ n ∧ q ∣ m) ∧ ((q / e : ℕ) : ℤ) ∣ a then
          (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) else 0 := by
  set g := Nat.gcd n m
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left m (by omega)
  have hgd : g ≤ d := le_trans (Nat.gcd_le_left m (by omega)) (Finset.mem_Icc.mp hn).2
  have hg0 : g ≠ 0 := by omega
  have hIcc_eq :
      (∑ q ∈ Finset.Icc 1 d, ∑ e ∈ q.divisors,
          if (q ∣ n ∧ q ∣ m) ∧ ((q / e : ℕ) : ℤ) ∣ a then
            (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) else 0) =
        ∑ q ∈ g.divisors, ∑ e ∈ q.divisors,
          if ((q / e : ℕ) : ℤ) ∣ a then
            (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) else 0 := by
    have hsub : g.divisors ⊆ Finset.Icc 1 d := fun q hq ↦ Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hq,
        le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hq)) hgd⟩
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun e _ ↦ by
        simp [Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hq)]
    · intro q _ hqnot
      exact Finset.sum_eq_zero fun e _ ↦ by
        have hndvd : ¬ (q ∣ n ∧ q ∣ m) := fun hnm ↦
          hqnot (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hnm.1 hnm.2, hg0⟩)
        simp [hndvd]
  have hswap_q :
      (∑ q ∈ g.divisors, ∑ e ∈ q.divisors, if ((q / e : ℕ) : ℤ) ∣ a then
          (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) else 0) =
        ∑ r ∈ g.divisors, ∑ q ∈ g.divisors with r ∣ q,
          if (r : ℤ) ∣ a then (ArithmeticFunction.moebius (q / r) : ℝ) * (r : ℝ) else 0 := by
    have h1 : ∀ q ∈ g.divisors,
        (∑ e ∈ q.divisors, if ((q / e : ℕ) : ℤ) ∣ a then
            (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) else 0) =
          ∑ r ∈ g.divisors, if r ∣ q then
            if (r : ℤ) ∣ a then (ArithmeticFunction.moebius (q / r) : ℝ) * (r : ℝ) else 0 else 0 :=
      fun q hq ↦ by
        have hqg := Nat.dvd_of_mem_divisors hq; have hqpos := Nat.pos_of_mem_divisors hq
        conv_rhs => rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ ↦ q / e) ?_ ?_ ?_ (fun e he ↦ by
          rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hqpos.ne'])
        · exact fun e he ↦ Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans
            (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he)) hqg, hg0⟩,
            Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he)⟩
        · intro e₁ he₁ e₂ he₂ heq
          rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors he₁) hqpos.ne',
            ← Nat.div_div_self (Nat.dvd_of_mem_divisors he₂) hqpos.ne', heq]
        · exact fun r hr ↦ ⟨q / r, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd
            (Finset.mem_filter.mp hr).2, hqpos.ne'⟩,
            Nat.div_div_self (Finset.mem_filter.mp hr).2 hqpos.ne'⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_filter]
  have hsum_e : ∀ r ∈ g.divisors,
      (∑ q ∈ g.divisors with r ∣ q,
          if (r : ℤ) ∣ a then (ArithmeticFunction.moebius (q / r) : ℝ) * (r : ℝ) else 0) =
        (if (r : ℤ) ∣ a then (r : ℝ) else 0) *
          ∑ e ∈ (g / r).divisors, (ArithmeticFunction.moebius e : ℝ) := fun r hr ↦ by
    have hrg := Nat.dvd_of_mem_divisors hr; have hrpos := Nat.pos_of_mem_divisors hr
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun q _ ↦ q / r) ?_ ?_ ?_ (fun _ _ ↦ by split_ifs <;> simp [mul_comm])
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqg, hrq⟩
      exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_right hrpos).mp
        (by rw [Nat.div_mul_cancel hrq, Nat.div_mul_cancel hrg]; exact Nat.dvd_of_mem_divisors hqg),
        (Nat.div_pos (Nat.le_of_dvd (by omega) hrg) hrpos).ne'⟩
    · exact fun q₁ hq₁ q₂ hq₂ heq ↦ by
        rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hq₁).2,
          ← Nat.div_mul_cancel (Finset.mem_filter.mp hq₂).2, heq]
    · exact fun e he ↦ ⟨e * r, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨by rw [← Nat.div_mul_cancel hrg]
            exact Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) r,
          hg0⟩, dvd_mul_left r e⟩, Nat.mul_div_cancel e hrpos⟩
  rw [hIcc_eq, hswap_q, Finset.sum_congr rfl hsum_e]
  have hsingle : ∀ r ∈ g.divisors,
      (if (r : ℤ) ∣ a then (r : ℝ) else 0) *
          ∑ e ∈ (g / r).divisors, (ArithmeticFunction.moebius e : ℝ) =
        if r = g then (if (g : ℤ) ∣ a then (g : ℝ) else 0) else 0 := fun r hr ↦ by
    rw [sum_moebius_divisors_real]
    by_cases hreq : r = g
    · subst hreq; rw [Nat.div_self hg1]; simp
    · have hne1 : g / r ≠ 1 := fun h1 ↦ by
        have := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hr)
        rw [h1, one_mul] at this
        exact hreq this
      simp [hreq, hne1]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
  simp [Nat.mem_divisors.mpr ⟨dvd_rfl, hg0⟩]

private lemma residueBlockSum_weighted {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (C : Finset ℕ) {q e : ℕ} (hq : q ∈ Finset.Icc 1 d) (he : e ∈ q.divisors)
    {j : ℕ} (hj : j ∈ Finset.range (q / e)) :
    let r := q / e
    let c : ℕ → ℝ := fun u ↦ ∑ n ∈ C with q ∣ n, ∑ v : Fin k,
      if resMod q (f v).residue = u then vertexWeightAt f d v n else 0
    residueBlockSum q r c j = ∑ n ∈ C with q ∣ n, ∑ v : Fin k,
      if resMod r (f v).residue = j then vertexWeightAt f d v n else 0 := by
  intro r c
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hr_pos : 0 < r :=
    Nat.div_pos (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors he)) (Nat.pos_of_mem_divisors he)
  have hrq : r ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he)
  rw [residueBlockSum_def]; simp_rw [c]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hu_lt : resMod q (f v).residue ∈ Finset.range q :=
    Finset.mem_range.mpr (resMod_lt hq1 (f v).residue)
  have hj_mod : j % r = j := Nat.mod_eq_of_lt (Finset.mem_range.mp hj)
  have hsum : (∑ u ∈ (Finset.range q).filter (fun u ↦ u % r = j % r),
      if resMod q (f v).residue = u then vertexWeightAt f d v n else 0) =
      if resMod q (f v).residue ∈ (Finset.range q).filter (fun u ↦ u % r = j % r) then
        vertexWeightAt f d v n else 0 := by
    simp_rw [show ∀ u : ℕ, (if resMod q (f v).residue = u then vertexWeightAt f d v n else 0) =
        if u = resMod q (f v).residue then vertexWeightAt f d v n else 0 from
      fun u ↦ by simp only [eq_comm]]
    exact Finset.sum_ite_eq' _ _ _
  rw [hsum]
  simp only [Finset.mem_filter, hu_lt, true_and, hj_mod,
    resMod_mod_of_dvd hr_pos hq1 hrq (f v).residue]

private lemma sum_qe_term_eq_blockSum {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (C : Finset ℕ) {q e : ℕ} (hq : q ∈ Finset.Icc 1 d) (he : e ∈ q.divisors) :
    let r := q / e
    let c : ℕ → ℝ := fun u ↦ ∑ n ∈ C with q ∣ n, ∑ v : Fin k,
      if resMod q (f v).residue = u then vertexWeightAt f d v n else 0
    (∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
        if (q ∣ n ∧ q ∣ m) ∧ ((q / e : ℕ) : ℤ) ∣ (f v₁).residue - (f v₂).residue then
          (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) *
            vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0) =
      (ArithmeticFunction.moebius e : ℝ) * (r : ℝ) *
        ∑ j ∈ Finset.range r, (residueBlockSum q r c j) ^ 2 := by
  intro r c
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hr_pos : 0 < r :=
    Nat.div_pos (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors he)) (Nat.pos_of_mem_divisors he)
  have hfactor :
      (∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
          if (q ∣ n ∧ q ∣ m) ∧ (r : ℤ) ∣ (f v₁).residue - (f v₂).residue then
            (ArithmeticFunction.moebius e : ℝ) * (r : ℝ) *
              vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0) =
        (ArithmeticFunction.moebius e : ℝ) * (r : ℝ) *
          ∑ n ∈ C with q ∣ n, ∑ m ∈ C with q ∣ m, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
            if (r : ℤ) ∣ (f v₁).residue - (f v₂).residue then
              vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0 := by
    symm; simp_rw [Finset.sum_filter]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hqn : q ∣ n
    · simp only [hqn, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hqm : q ∣ m
      · simp only [hqm, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
        exact Finset.sum_congr rfl fun v₂ _ ↦ by
          by_cases hd : (r : ℤ) ∣ (f v₁).residue - (f v₂).residue <;>
            simp [hd, mul_assoc]
      · simp [hqm]
    · simp [hqn]
  rw [hfactor]; congr 1; symm
  calc ∑ j ∈ Finset.range r, (residueBlockSum q r c j) ^ 2
      = ∑ j ∈ Finset.range r,
          (∑ n ∈ C with q ∣ n, ∑ v₁ : Fin k,
            if resMod r (f v₁).residue = j then vertexWeightAt f d v₁ n else 0) *
          (∑ m ∈ C with q ∣ m, ∑ v₂ : Fin k,
            if resMod r (f v₂).residue = j then vertexWeightAt f d v₂ m else 0) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [residueBlockSum_weighted f C hq he hj, sq]
    _ = ∑ j ∈ Finset.range r, ∑ n ∈ C with q ∣ n, ∑ m ∈ C with q ∣ m,
          ∑ v₁ : Fin k, ∑ v₂ : Fin k,
            if resMod r (f v₁).residue = j ∧ resMod r (f v₂).residue = j then
              vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
        by_cases h1 : resMod r (f v₁).residue = j <;>
          by_cases h2 : resMod r (f v₂).residue = j <;> simp [h1, h2]
    _ = ∑ n ∈ C with q ∣ n, ∑ m ∈ C with q ∣ m, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
          ∑ j ∈ Finset.range r,
            if resMod r (f v₁).residue = j ∧ resMod r (f v₂).residue = j then
              vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_comm
    _ = ∑ n ∈ C with q ∣ n, ∑ m ∈ C with q ∣ m, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
          if (r : ℤ) ∣ (f v₁).residue - (f v₂).residue then
            vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0 := by
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦
          Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
        simp only [← resMod_eq_iff_dvd hr_pos]
        by_cases hres : resMod r (f v₁).residue = resMod r (f v₂).residue
        · have hlt2 : resMod r (f v₂).residue ∈ Finset.range r :=
            Finset.mem_range.mpr (resMod_lt hr_pos _)
          simp_rw [show ∀ j : ℕ,
              (if resMod r (f v₁).residue = j ∧ resMod r (f v₂).residue = j then
                  vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0) =
                if j = resMod r (f v₁).residue then
                  vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0 from
            fun j ↦ by rw [← hres]; simp [eq_comm]]
          rw [Finset.sum_ite_eq']
          simp only [hres, hlt2, ↓reduceIte]
        · simp only [hres, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by
            have : ¬ (resMod r (f v₁).residue = j ∧ resMod r (f v₂).residue = j) :=
              fun ⟨h1, h2⟩ ↦ hres (h1.trans h2.symm)
            simp [this]

private lemma sum4_comm {α β γ δ ε : Type*} (A : Finset α) (B : Finset β) (G : Finset γ)
    (D : Finset δ) (E : Finset ε) (F : α → β → γ → δ → ε → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ g ∈ G, ∑ d ∈ D, ∑ x ∈ E, F a b g d x) =
      ∑ x ∈ E, ∑ a ∈ A, ∑ b ∈ B, ∑ g ∈ G, ∑ d ∈ D, F a b g d x := by
  have h1 : ∀ a b g, (∑ d ∈ D, ∑ x ∈ E, F a b g d x) = ∑ x ∈ E, ∑ d ∈ D, F a b g d x :=
    fun _ _ _ ↦ Finset.sum_comm
  have h2 : ∀ a b, (∑ g ∈ G, ∑ x ∈ E, ∑ d ∈ D, F a b g d x) =
      ∑ x ∈ E, ∑ g ∈ G, ∑ d ∈ D, F a b g d x := fun _ _ ↦ Finset.sum_comm
  have h3 : ∀ a, (∑ b ∈ B, ∑ x ∈ E, ∑ g ∈ G, ∑ d ∈ D, F a b g d x) =
      ∑ x ∈ E, ∑ b ∈ B, ∑ g ∈ G, ∑ d ∈ D, F a b g d x := fun _ ↦ Finset.sum_comm
  simp_rw [h1, h2, h3]; exact Finset.sum_comm

/-- Quadratic lower bound on `weightedGcdSum`: `(partitionKi f d C) ^ 2 ≤ weightedGcdSum f d C`. -/
theorem partitionKi_sq_le_weightedGcdSum {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (hd : 1 ≤ d) {C : Finset ℕ} (hCIcc : C ⊆ Finset.Icc 1 d) :
    (partitionKi f d C) ^ 2 ≤ weightedGcdSum f d C := by
  let c : ℕ → ℕ → ℝ := fun q u ↦ ∑ n ∈ C with q ∣ n, ∑ v : Fin k,
    if resMod q (f v).residue = u then vertexWeightAt f d v n else 0
  let qTerm : ℕ → ℝ := fun q ↦
    ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) *
      ∑ j ∈ Finset.range (q / e), (residueBlockSum q (q / e) (c q) j) ^ 2
  have hdecomp : weightedGcdSum f d C = ∑ q ∈ Finset.Icc 1 d, qTerm q := by
    rw [weightedGcdSum_def]
    calc (∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
          if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
            vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0)
        = ∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
            ∑ q ∈ Finset.Icc 1 d, ∑ e ∈ q.divisors,
              if (q ∣ n ∧ q ∣ m) ∧ ((q / e : ℕ) : ℤ) ∣ (f v₁).residue - (f v₂).residue then
                (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) *
                  vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0 := by
          refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦
            Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
          have hfac : (if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
              vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0) =
              vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m *
                (if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
                  (Nat.gcd n m : ℝ) else 0) := by split_ifs <;> ring
          rw [hfac, ite_dvd_mul_gcd_eq_sum_moebius (hCIcc hn) (hCIcc hm), Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      _ = ∑ q ∈ Finset.Icc 1 d, ∑ e ∈ q.divisors, ∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
            if (q ∣ n ∧ q ∣ m) ∧ ((q / e : ℕ) : ℤ) ∣ (f v₁).residue - (f v₂).residue then
              (ArithmeticFunction.moebius e : ℝ) * ((q / e : ℕ) : ℝ) *
                vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m else 0 := by
          rw [sum4_comm]
          exact Finset.sum_congr rfl fun q _ ↦ sum4_comm C C Finset.univ Finset.univ q.divisors _
      _ = ∑ q ∈ Finset.Icc 1 d, qTerm q := Finset.sum_congr rfl fun q hq ↦
          Finset.sum_congr rfl fun e he ↦ sum_qe_term_eq_blockSum f C hq he
  have hq1 : qTerm 1 = (partitionKi f d C) ^ 2 := by
    have hc1 : residueBlockSum 1 1 (c 1) 0 = partitionKi f d C := by
      rw [residueBlockSum_def, partitionKi_def]
      simp only [Finset.range_one, Nat.mod_one, Finset.filter_true, Finset.sum_singleton, c]
      rw [Finset.filter_true_of_mem fun n _ ↦ one_dvd n]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        simp [Nat.lt_one_iff.mp (resMod_lt Nat.zero_lt_one (f v).residue)]
    simp [qTerm, hc1]
  rw [hdecomp, ← hq1]
  exact Finset.single_le_sum (fun q hq ↦ mobius_am_qm (Finset.mem_Icc.mp hq).1 (c q))
    (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)

end WeightedGcdLowerBound

section WeightedGcdUpperBound

private lemma cardDistinctFactors_add_one_le {d m : ℕ} (hd : 2 ≤ d) (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    ((ArithmeticFunction.cardDistinctFactors m + 1 : ℕ) : ℝ) ≤
      (2 / Real.log 2) * Real.log (d : ℝ) := by
  have h2pow : 2 ^ m.primeFactors.card ≤ m := by
    calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at h2pow
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2powR : (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors m ≤ (d : ℝ) := by
    exact_mod_cast le_trans h2pow hmd
  have homega : (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤ Real.log (d : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa [Real.log_pow] using Real.log_le_log (by positivity) h2powR)
  have hone : 1 ≤ Real.log (d : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa using Real.log_le_log (by norm_num) (by exact_mod_cast hd))
  calc ((ArithmeticFunction.cardDistinctFactors m + 1 : ℕ) : ℝ)
      = (ArithmeticFunction.cardDistinctFactors m : ℝ) + 1 := by push_cast; ring
    _ ≤ Real.log (d : ℝ) / Real.log 2 + Real.log (d : ℝ) / Real.log 2 := add_le_add homega hone
    _ = (2 / Real.log 2) * Real.log (d : ℝ) := by ring

private lemma ne_gcd_of_disjoint_of_dvd_sub {k : ℕ} {f : Fin k → Int.CongruenceClass}
    (hdisj : Pairwise fun i j ↦ (f i).Disjoint (f j)) {v₁ v₂ : Fin k} (hne : v₁ ≠ v₂)
    {n m : ℕ} (hdvd : (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue) :
    Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m := fun heq ↦
  (Int.CongruenceClass.disjoint_iff_not_modEq_gcd _ _).mp (hdisj hne)
    (Int.modEq_iff_dvd.mpr (heq ▸ hdvd)).symm

private lemma weightedGcdSum_diag_le {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (hd : 2 ≤ d) {C : Finset ℕ} (hCIcc : C ⊆ Finset.Icc 1 d) :
    (∑ n ∈ C, ∑ m ∈ C, ∑ v : Fin k,
        if (Nat.gcd n m : ℤ) ∣ (f v).residue - (f v).residue then
          vertexWeightAt f d v n * vertexWeightAt f d v m * (Nat.gcd n m : ℝ) else 0) ≤
      (1 / Real.log 2) * partitionKi f d C * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) := by
  have hCpos : ∀ x ∈ C, 1 ≤ x := fun x hx ↦ (Finset.mem_Icc.mp (hCIcc hx)).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep :
      (∑ n ∈ C, ∑ m ∈ C, ∑ v : Fin k,
          if (Nat.gcd n m : ℤ) ∣ (f v).residue - (f v).residue then
            vertexWeightAt f d v n * vertexWeightAt f d v m * (Nat.gcd n m : ℝ) else 0) ≤
        partitionKi f d C * ((d : ℝ) * partitionTi d C) := by
    calc _ ≤ ∑ n ∈ C, ∑ m ∈ C, ∑ v : Fin k, vertexWeightAt f d v n * (Nat.gcd n m : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦
            Finset.sum_le_sum fun v _ ↦ ?_
          simp only [sub_self, dvd_zero, ↓reduceIte]
          simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (vertexWeightAt_le_one f d v m) (vertexWeightAt_nonneg f d v n)) (Nat.cast_nonneg _)
      _ = ∑ n ∈ C, (∑ v : Fin k, vertexWeightAt f d v n) * (∑ m ∈ C, (Nat.gcd n m : ℝ)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ n ∈ C, (∑ v : Fin k, vertexWeightAt f d v n) * ((d : ℝ) * partitionTi d C) :=
          Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
            (sum_gcd_left_le_mul_partitionTi hCpos (by omega) hn)
            (Finset.sum_nonneg fun v _ ↦ vertexWeightAt_nonneg f d v n)
      _ = _ := by rw [← Finset.sum_mul, ← partitionKi_def]
  have hone : 1 ≤ (1 / Real.log 2) * Real.log (d : ℝ) := by
    rw [one_div, inv_mul_eq_div, one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hnonneg : 0 ≤ partitionKi f d C * ((d : ℝ) * partitionTi d C) :=
    mul_nonneg (partitionKi_nonneg f d C) (mul_nonneg (Nat.cast_nonneg d) (partitionTi_nonneg d C))
  calc _ ≤ (partitionKi f d C * ((d : ℝ) * partitionTi d C)) *
          ((1 / Real.log 2) * Real.log (d : ℝ)) :=
        le_trans hstep (by simpa using mul_le_mul_of_nonneg_left hone hnonneg)
    _ = _ := by ring

private lemma nonexceptional_half_sq_le {k : ℕ} (f : Fin k → Int.CongruenceClass) {d n m : ℕ}
    (hd : 2 ≤ d) (A B Kn Km Sn₁ Sm₁ : Finset (Fin k))
    (hAKn : A ⊆ Kn) (hASn : A ⊆ Kn \ Sn₁) (hBSm : B ⊆ Km \ Sm₁)
    (hKn_sum : ∑ v₁ ∈ Kn, vertexWeight f d v₁ = ∑ v₁ : Fin k, vertexWeightAt f d v₁ n)
    (hv_bound : ∀ v₁ ∈ Kn \ Sn₁,
      (((Km \ Sm₁).filter fun w ↦
          w ≠ v₁ ∧ Nat.gcd (f v₁).modulus (f w).modulus ≠ Nat.gcd m n).card : ℝ) *
        vertexWeight f d v₁ ≤ Real.log (d : ℝ) / Real.log 2) :
    (∑ v₁ ∈ A, ∑ v₂ ∈ B,
        if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
          (vertexWeight f d v₁ ^ 2 / 2) * (Nat.gcd n m : ℝ) else 0) ≤
      (Real.log (d : ℝ) / (2 * Real.log 2)) *
        (∑ v₁ : Fin k, vertexWeightAt f d v₁ n) * (Nat.gcd n m : ℝ) := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hterm : ∀ v₁ ∈ A,
      (∑ v₂ ∈ B, if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
          (vertexWeight f d v₁ ^ 2 / 2) * (Nat.gcd n m : ℝ) else 0) ≤
        (Real.log (d : ℝ) / (2 * Real.log 2)) * vertexWeight f d v₁ * (Nat.gcd n m : ℝ) := by
    intro v₁ hv₁
    have hsub_filt :
        (B.filter fun v₂ ↦ v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m) ⊆
          (Km \ Sm₁).filter fun w ↦
            w ≠ v₁ ∧ Nat.gcd (f v₁).modulus (f w).modulus ≠ Nat.gcd m n := fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨hwB, hne, hgcdne⟩
      exact Finset.mem_filter.mpr
        ⟨hBSm hwB, hne.symm, by simpa [Nat.gcd_comm n m] using hgcdne⟩
    have hcard : ((B.filter fun v₂ ↦
        v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m).card : ℝ) ≤
        ((Km \ Sm₁).filter fun w ↦
          w ≠ v₁ ∧ Nat.gcd (f v₁).modulus (f w).modulus ≠ Nat.gcd m n).card := by
      exact_mod_cast Finset.card_le_card hsub_filt
    have hr_le := le_trans (mul_le_mul_of_nonneg_right hcard (vertexWeight_nonneg f d v₁))
      (hv_bound v₁ (hASn hv₁))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc _ = (((B.filter fun v₂ ↦ v₁ ≠ v₂ ∧
            Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m).card : ℝ) *
            vertexWeight f d v₁) * (vertexWeight f d v₁ / 2 * (Nat.gcd n m : ℝ)) := by ring
      _ ≤ (Real.log (d : ℝ) / Real.log 2) * (vertexWeight f d v₁ / 2 * (Nat.gcd n m : ℝ)) :=
        mul_le_mul_of_nonneg_right hr_le
          (mul_nonneg (div_nonneg (vertexWeight_nonneg f d v₁) (by norm_num)) (Nat.cast_nonneg _))
      _ = _ := by ring
  calc _ ≤ ∑ v₁ ∈ A, (Real.log (d : ℝ) / (2 * Real.log 2)) *
          vertexWeight f d v₁ * (Nat.gcd n m : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ v₁ ∈ Kn, (Real.log (d : ℝ) / (2 * Real.log 2)) *
          vertexWeight f d v₁ * (Nat.gcd n m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hAKn fun v₁ _ _ ↦
          mul_nonneg (mul_nonneg (div_nonneg hlogd (by positivity))
            (vertexWeight_nonneg f d v₁)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hKn_sum]

private lemma weightedGcdSum_offDiag_pair_le {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ v : Fin k, 0 < (f v).modulus) {d : ℕ} (hd : 2 ≤ d)
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {n m : ℕ} (hn : n ∈ Finset.Icc 1 d) (hm : m ∈ Finset.Icc 1 d) :
    (∑ v₁ ∈ maximalDivisorVertices f d n, ∑ v₂ ∈ maximalDivisorVertices f d m,
        if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
          vertexWeight f d v₁ * vertexWeight f d v₂ * (Nat.gcd n m : ℝ) else 0) ≤
      ((9 / (2 * Real.log 2)) * Real.log (d : ℝ) * (∑ v₁ : Fin k, vertexWeightAt f d v₁ n) +
        (9 / (2 * Real.log 2)) * Real.log (d : ℝ) * (∑ v₂ : Fin k, vertexWeightAt f d v₂ m)) *
      (Nat.gcd n m : ℝ) := by
  obtain ⟨Sm₁, Sn₁, hSm₁, hSn₁, hcSm₁, hcSn₁, hv₁_bound⟩ :=
    relative_structural_decomposition f hpos (by omega) hgcd hm hn
  obtain ⟨Sn₂, Sm₂, hSn₂, hSm₂, hcSn₂, hcSm₂, hv₂_bound⟩ :=
    relative_structural_decomposition f hpos (by omega) hgcd hn hm
  set Kn := maximalDivisorVertices f d n; set Km := maximalDivisorVertices f d m
  set Sm := Sm₁ ∪ Sm₂; set Sn := Sn₁ ∪ Sn₂
  have hSm : Sm ⊆ Km := Finset.union_subset hSm₁ hSm₂
  have hSn : Sn ⊆ Kn := Finset.union_subset hSn₁ hSn₂
  have hSm_card : (Sm.card : ℝ) ≤ (4 / Real.log 2) * Real.log (d : ℝ) := by
    have hreal : (Sm.card : ℝ) ≤ ((ArithmeticFunction.cardDistinctFactors n + 1 : ℕ) : ℝ) +
        ((ArithmeticFunction.cardDistinctFactors n + 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_union_le Sm₁ Sm₂) (Nat.add_le_add hcSm₁ hcSm₂)
    have hω := cardDistinctFactors_add_one_le hd (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    calc (Sm.card : ℝ) ≤ (2 / Real.log 2) * Real.log (d : ℝ) +
          (2 / Real.log 2) * Real.log (d : ℝ) := le_trans hreal (add_le_add hω hω)
      _ = _ := by ring
  have hSn_card : (Sn.card : ℝ) ≤ (4 / Real.log 2) * Real.log (d : ℝ) := by
    have hreal : (Sn.card : ℝ) ≤ ((ArithmeticFunction.cardDistinctFactors m + 1 : ℕ) : ℝ) +
        ((ArithmeticFunction.cardDistinctFactors m + 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Finset.card_union_le Sn₁ Sn₂) (Nat.add_le_add hcSn₁ hcSn₂)
    have hω := cardDistinctFactors_add_one_le hd (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
    calc (Sn.card : ℝ) ≤ (2 / Real.log 2) * Real.log (d : ℝ) +
          (2 / Real.log 2) * Real.log (d : ℝ) := le_trans hreal (add_le_add hω hω)
      _ = _ := by ring
  let g : Fin k → Fin k → ℝ := fun v₁ v₂ ↦
    if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
      vertexWeight f d v₁ * vertexWeight f d v₂ * (Nat.gcd n m : ℝ) else 0
  have hg_nn : ∀ v₁ v₂, 0 ≤ g v₁ v₂ := fun v₁ v₂ ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (mul_nonneg (vertexWeight_nonneg f d v₁) (vertexWeight_nonneg f d v₂))
        (Nat.cast_nonneg _)
    · exact le_rfl
  have hsplit : (∑ v₁ ∈ Kn, ∑ v₂ ∈ Km, g v₁ v₂) =
      (∑ v₁ ∈ Sn, ∑ v₂ ∈ Km, g v₁ v₂) + (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Sm, g v₁ v₂) +
        (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Km \ Sm, g v₁ v₂) := by
    rw [← Finset.sum_sdiff hSn, add_comm (∑ v₁ ∈ Kn \ Sn, _)]
    have hinner : (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Km, g v₁ v₂) =
        (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Sm, g v₁ v₂) + (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Km \ Sm, g v₁ v₂) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v₁ _ ↦ by rw [← Finset.sum_sdiff hSm, add_comm]
    rw [hinner, add_assoc]
  have hKm_sum : ∑ v₂ ∈ Km, vertexWeight f d v₂ = ∑ v₂ : Fin k, vertexWeightAt f d v₂ m := by
    rw [← sum_maximalDivisorVertices_vertexWeightAt_eq]
    exact Finset.sum_congr rfl fun v₂ hv₂ ↦ (vertexWeightAt_of_mem hv₂).symm
  have hKn_sum : ∑ v₁ ∈ Kn, vertexWeight f d v₁ = ∑ v₁ : Fin k, vertexWeightAt f d v₁ n := by
    rw [← sum_maximalDivisorVertices_vertexWeightAt_eq]
    exact Finset.sum_congr rfl fun v₁ hv₁ ↦ (vertexWeightAt_of_mem hv₁).symm
  have hpart1 : (∑ v₁ ∈ Sn, ∑ v₂ ∈ Km, g v₁ v₂) ≤
      (4 / Real.log 2) * Real.log (d : ℝ) *
        (∑ v₂ : Fin k, vertexWeightAt f d v₂ m) * (Nat.gcd n m : ℝ) := by
    calc ∑ v₁ ∈ Sn, ∑ v₂ ∈ Km, g v₁ v₂
        ≤ ∑ _v₁ ∈ Sn, ∑ v₂ ∈ Km, vertexWeight f d v₂ * (Nat.gcd n m : ℝ) :=
          Finset.sum_le_sum fun v₁ _ ↦ Finset.sum_le_sum fun v₂ _ ↦ by
            dsimp only [g]; split_ifs
            · simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (vertexWeight_le_one f d v₁) (vertexWeight_nonneg f d v₂)) (Nat.cast_nonneg _)
            · exact mul_nonneg (vertexWeight_nonneg f d v₂) (Nat.cast_nonneg _)
      _ = (Sn.card : ℝ) * (∑ v₂ : Fin k, vertexWeightAt f d v₂ m) * (Nat.gcd n m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hKm_sum]; ring
      _ ≤ _ := by
          have : 0 ≤ ∑ v₂ : Fin k, vertexWeightAt f d v₂ m :=
            Finset.sum_nonneg fun v₂ _ ↦ vertexWeightAt_nonneg f d v₂ m
          gcongr
  have hpart2 : (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Sm, g v₁ v₂) ≤
      (4 / Real.log 2) * Real.log (d : ℝ) *
        (∑ v₁ : Fin k, vertexWeightAt f d v₁ n) * (Nat.gcd n m : ℝ) := by
    calc ∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Sm, g v₁ v₂
        ≤ ∑ v₁ ∈ Kn, ∑ v₂ ∈ Sm, g v₁ v₂ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ hg_nn _ _
      _ ≤ ∑ v₁ ∈ Kn, ∑ _v₂ ∈ Sm, vertexWeight f d v₁ * (Nat.gcd n m : ℝ) :=
          Finset.sum_le_sum fun v₁ _ ↦ Finset.sum_le_sum fun v₂ _ ↦ by
            dsimp only [g]; split_ifs
            · simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (vertexWeight_le_one f d v₂) (vertexWeight_nonneg f d v₁)) (Nat.cast_nonneg _)
            · exact mul_nonneg (vertexWeight_nonneg f d v₁) (Nat.cast_nonneg _)
      _ = (Sm.card : ℝ) * (∑ v₁ : Fin k, vertexWeightAt f d v₁ n) * (Nat.gcd n m : ℝ) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          rw [← Finset.sum_mul, ← Finset.mul_sum, hKn_sum]
      _ ≤ _ := by
          have : 0 ≤ ∑ v₁ : Fin k, vertexWeightAt f d v₁ n :=
            Finset.sum_nonneg fun v₁ _ ↦ vertexWeightAt_nonneg f d v₁ n
          gcongr
  have hamgm :
      (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Km \ Sm, g v₁ v₂) ≤
        (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Km \ Sm,
          if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
            (vertexWeight f d v₁ ^ 2 / 2) * (Nat.gcd n m : ℝ) else 0) +
        (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Km \ Sm,
          if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
            (vertexWeight f d v₂ ^ 2 / 2) * (Nat.gcd n m : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v₁ _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v₂ _ ↦ ?_; dsimp only [g]; split_ifs
    · have hsq : 2 * vertexWeight f d v₁ * vertexWeight f d v₂ ≤
          vertexWeight f d v₁ ^ 2 + vertexWeight f d v₂ ^ 2 := two_mul_le_add_sq _ _
      have hhalf : vertexWeight f d v₁ * vertexWeight f d v₂ ≤
          vertexWeight f d v₁ ^ 2 / 2 + vertexWeight f d v₂ ^ 2 / 2 := by linarith
      calc vertexWeight f d v₁ * vertexWeight f d v₂ * (Nat.gcd n m : ℝ)
          ≤ (vertexWeight f d v₁ ^ 2 / 2 + vertexWeight f d v₂ ^ 2 / 2) * (Nat.gcd n m : ℝ) := by
            gcongr
        _ = _ := by ring
    · simp
  have hhalf1 := nonexceptional_half_sq_le f hd (Kn \ Sn) (Km \ Sm) Kn Km Sn₁ Sm₁
    Finset.sdiff_subset (Finset.sdiff_subset_sdiff_right Kn Finset.subset_union_left)
    (Finset.sdiff_subset_sdiff_right Km Finset.subset_union_left)
    hKn_sum (fun v₁ hv₁ ↦ (hv₁_bound v₁ hv₁).2)
  have hhalf2 :
      (∑ v₁ ∈ Kn \ Sn, ∑ v₂ ∈ Km \ Sm,
          if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
            (vertexWeight f d v₂ ^ 2 / 2) * (Nat.gcd n m : ℝ) else 0) ≤
        (Real.log (d : ℝ) / (2 * Real.log 2)) *
          (∑ v₂ : Fin k, vertexWeightAt f d v₂ m) * (Nat.gcd n m : ℝ) := by
    rw [Finset.sum_comm]
    have hsum_eq :
        (∑ v₂ ∈ Km \ Sm, ∑ v₁ ∈ Kn \ Sn,
            if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
              (vertexWeight f d v₂ ^ 2 / 2) * (Nat.gcd n m : ℝ) else 0) =
          ∑ v₂ ∈ Km \ Sm, ∑ v₁ ∈ Kn \ Sn,
            if v₂ ≠ v₁ ∧ Nat.gcd (f v₂).modulus (f v₁).modulus ≠ Nat.gcd m n then
              (vertexWeight f d v₂ ^ 2 / 2) * (Nat.gcd m n : ℝ) else 0 :=
      Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ by
        simp only [@ne_comm _ v₁ v₂, Nat.gcd_comm (f v₁).modulus (f v₂).modulus, Nat.gcd_comm n m]
    rw [hsum_eq, Nat.gcd_comm n m]
    exact nonexceptional_half_sq_le f hd (Km \ Sm) (Kn \ Sn) Km Kn Sm₂ Sn₂
      Finset.sdiff_subset (Finset.sdiff_subset_sdiff_right Km Finset.subset_union_right)
      (Finset.sdiff_subset_sdiff_right Kn Finset.subset_union_right)
      hKm_sum (fun v₂ hv₂ ↦ (hv₂_bound v₂ hv₂).2)
  have hpart3 := le_trans hamgm (add_le_add hhalf1 hhalf2)
  calc ∑ v₁ ∈ Kn, ∑ v₂ ∈ Km, g v₁ v₂
      ≤ (4 / Real.log 2) * Real.log (d : ℝ) * (∑ v₂ : Fin k, vertexWeightAt f d v₂ m) *
          (Nat.gcd n m : ℝ) +
        (4 / Real.log 2) * Real.log (d : ℝ) * (∑ v₁ : Fin k, vertexWeightAt f d v₁ n) *
          (Nat.gcd n m : ℝ) +
        ((Real.log (d : ℝ) / (2 * Real.log 2)) * (∑ v₁ : Fin k, vertexWeightAt f d v₁ n) *
            (Nat.gcd n m : ℝ) +
          (Real.log (d : ℝ) / (2 * Real.log 2)) * (∑ v₂ : Fin k, vertexWeightAt f d v₂ m) *
            (Nat.gcd n m : ℝ)) := by
        rw [hsplit]; exact add_le_add (add_le_add hpart1 hpart2) hpart3
    _ = _ := by ring

end WeightedGcdUpperBound

section MainTheorems

/-- Upper bound on `weightedGcdSum` in terms of `partitionKi`, `partitionTi`, `d`, and `log d`. -/
theorem weightedGcdSum_le {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ v : Fin k, 0 < (f v).modulus)
    (hdisj : Pairwise fun i j ↦ (f i).Disjoint (f j))
    {d : ℕ} (hd : 2 ≤ d)
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {C : Finset ℕ} (hCIcc : C ⊆ Finset.Icc 1 d) :
    weightedGcdSum f d C ≤
      (10 / Real.log 2) * partitionKi f d C * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) := by
  have hCpos : ∀ x ∈ C, 1 ≤ x := fun x hx ↦ (Finset.mem_Icc.mp (hCIcc hx)).1
  rw [weightedGcdSum_def]
  have hsplit :
      (∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
          if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
            vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0) =
        (∑ n ∈ C, ∑ m ∈ C, ∑ v : Fin k,
          if (Nat.gcd n m : ℤ) ∣ (f v).residue - (f v).residue then
            vertexWeightAt f d v n * vertexWeightAt f d v m * (Nat.gcd n m : ℝ) else 0) +
        (∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k,
          if v₁ ≠ v₂ then
            if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
              vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0
          else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    have hdiag : (if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₁).residue then
        vertexWeightAt f d v₁ n * vertexWeightAt f d v₁ m * (Nat.gcd n m : ℝ) else 0) =
        ∑ v₂ : Fin k, if v₁ = v₂ then
          if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
            vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0
        else 0 := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdiag, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v₂ _ ↦ by by_cases h : v₁ = v₂ <;> simp [h]
  have hoff_pair : ∀ n ∈ C, ∀ m ∈ C,
      (∑ v₁ : Fin k, ∑ v₂ : Fin k, if v₁ ≠ v₂ then
          if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
            vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0 else 0) ≤
        (9 / (2 * Real.log 2)) * Real.log (d : ℝ) *
          ((∑ v₁ : Fin k, vertexWeightAt f d v₁ n) * (Nat.gcd n m : ℝ)) +
        (9 / (2 * Real.log 2)) * Real.log (d : ℝ) *
          ((∑ v₂ : Fin k, vertexWeightAt f d v₂ m) * (Nat.gcd n m : ℝ)) := by
    intro n hn m hm
    have hsub :
        (∑ v₁ : Fin k, ∑ v₂ : Fin k, if v₁ ≠ v₂ then
            if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
              vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0 else 0) =
          ∑ v₁ ∈ maximalDivisorVertices f d n, ∑ v₂ ∈ maximalDivisorVertices f d m,
            if v₁ ≠ v₂ then if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
              vertexWeight f d v₁ * vertexWeight f d v₂ * (Nat.gcd n m : ℝ) else 0 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (maximalDivisorVertices f d n))]
      · refine Finset.sum_congr rfl fun v₁ hv₁ ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ (maximalDivisorVertices f d m))]
        · exact Finset.sum_congr rfl fun v₂ hv₂ ↦ by
            rw [vertexWeightAt_of_mem hv₁, vertexWeightAt_of_mem hv₂]
        · intro v₂ _ hv₂; simp [vertexWeightAt_of_not_mem hv₂]
      · intro v₁ _ hv₁
        exact Finset.sum_eq_zero fun v₂ _ ↦ by simp [vertexWeightAt_of_not_mem hv₁]
    have hreduce :
        (∑ v₁ ∈ maximalDivisorVertices f d n, ∑ v₂ ∈ maximalDivisorVertices f d m,
            if v₁ ≠ v₂ then if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
              vertexWeight f d v₁ * vertexWeight f d v₂ * (Nat.gcd n m : ℝ) else 0 else 0) ≤
          ∑ v₁ ∈ maximalDivisorVertices f d n, ∑ v₂ ∈ maximalDivisorVertices f d m,
            if v₁ ≠ v₂ ∧ Nat.gcd (f v₁).modulus (f v₂).modulus ≠ Nat.gcd n m then
              vertexWeight f d v₁ * vertexWeight f d v₂ * (Nat.gcd n m : ℝ) else 0 := by
      refine Finset.sum_le_sum fun v₁ _ ↦ Finset.sum_le_sum fun v₂ _ ↦ ?_
      split_ifs with hne hdvd hcond
      · rfl
      · exact absurd ⟨hne, ne_gcd_of_disjoint_of_dvd_sub hdisj hne hdvd⟩ hcond
      · exact mul_nonneg (mul_nonneg (vertexWeight_nonneg f d v₁) (vertexWeight_nonneg f d v₂))
          (Nat.cast_nonneg _)
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (vertexWeight_nonneg f d v₁) (vertexWeight_nonneg f d v₂))
          (Nat.cast_nonneg _)
      · exact le_rfl
    calc _ ≤ _ := le_trans (hsub ▸ hreduce)
          (weightedGcdSum_offDiag_pair_le f hpos hd hgcd (hCIcc hn) (hCIcc hm))
      _ = _ := by ring
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hconst_nn : 0 ≤ (9 / (2 * Real.log 2)) * Real.log (d : ℝ) := by positivity
  have hsumA :
      (∑ n ∈ C, ∑ m ∈ C, (9 / (2 * Real.log 2)) * Real.log (d : ℝ) *
          ((∑ v₁ : Fin k, vertexWeightAt f d v₁ n) * (Nat.gcd n m : ℝ))) ≤
        (9 / (2 * Real.log 2)) * partitionKi f d C * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) :=
    calc _ = (9 / (2 * Real.log 2)) * Real.log (d : ℝ) *
            ∑ n ∈ C, (∑ v₁ : Fin k, vertexWeightAt f d v₁ n) * ∑ m ∈ C, (Nat.gcd n m : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ (9 / (2 * Real.log 2)) * Real.log (d : ℝ) *
            ∑ n ∈ C, (∑ v₁ : Fin k, vertexWeightAt f d v₁ n) * ((d : ℝ) * partitionTi d C) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
            (sum_gcd_left_le_mul_partitionTi hCpos (by omega) hn)
            (Finset.sum_nonneg fun v₁ _ ↦ vertexWeightAt_nonneg f d v₁ n)) hconst_nn
      _ = _ := by rw [← Finset.sum_mul, ← partitionKi_def]; ring
  have hsumB :
      (∑ n ∈ C, ∑ m ∈ C, (9 / (2 * Real.log 2)) * Real.log (d : ℝ) *
          ((∑ v₂ : Fin k, vertexWeightAt f d v₂ m) * (Nat.gcd n m : ℝ))) ≤
        (9 / (2 * Real.log 2)) * partitionKi f d C * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) :=
    calc _ = (9 / (2 * Real.log 2)) * Real.log (d : ℝ) *
            ∑ m ∈ C, (∑ v₂ : Fin k, vertexWeightAt f d v₂ m) * ∑ n ∈ C, (Nat.gcd n m : ℝ) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ (9 / (2 * Real.log 2)) * Real.log (d : ℝ) *
            ∑ m ∈ C, (∑ v₂ : Fin k, vertexWeightAt f d v₂ m) * ((d : ℝ) * partitionTi d C) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
            (sum_gcd_le_mul_partitionTi hCpos (by omega) hm)
            (Finset.sum_nonneg fun v₂ _ ↦ vertexWeightAt_nonneg f d v₂ m)) hconst_nn
      _ = _ := by rw [← Finset.sum_mul, ← partitionKi_def]; ring
  have hoff_sum :
      (∑ n ∈ C, ∑ m ∈ C, ∑ v₁ : Fin k, ∑ v₂ : Fin k, if v₁ ≠ v₂ then
          if (Nat.gcd n m : ℤ) ∣ (f v₁).residue - (f v₂).residue then
            vertexWeightAt f d v₁ n * vertexWeightAt f d v₂ m * (Nat.gcd n m : ℝ) else 0 else 0) ≤
        (9 / Real.log 2) * partitionKi f d C * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) := by
    have h1 := Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun m hm ↦ hoff_pair n hn m hm
    simp_rw [Finset.sum_add_distrib] at h1
    calc _ ≤ (9 / (2 * Real.log 2)) * partitionKi f d C * (d : ℝ) * partitionTi d C *
            Real.log (d : ℝ) +
          (9 / (2 * Real.log 2)) * partitionKi f d C * (d : ℝ) * partitionTi d C *
            Real.log (d : ℝ) := le_trans h1 (add_le_add hsumA hsumB)
      _ = _ := by ring
  calc _ ≤ (1 / Real.log 2) * partitionKi f d C * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) +
          (9 / Real.log 2) * partitionKi f d C * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) := by
        rw [hsplit]; exact add_le_add (weightedGcdSum_diag_le f hd hCIcc) hoff_sum
    _ = _ := by ring

/-- Explicit-constant weighted partition bound for any subset `C ⊆ Finset.Icc 1 d`. -/
theorem weighted_partition_bound_explicit {k : ℕ} (f : Fin k → Int.CongruenceClass)
    (hpos : ∀ v : Fin k, 0 < (f v).modulus)
    (hdisj : Pairwise fun i j ↦ (f i).Disjoint (f j))
    {d : ℕ} (hd : 2 ≤ d)
    (hgcd : ∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d)
    {C : Finset ℕ} (hCIcc : C ⊆ Finset.Icc 1 d) :
    partitionKi f d C ≤ (10 / Real.log 2) * (d : ℝ) * partitionTi d C * Real.log (d : ℝ) := by
  rcases eq_or_lt_of_le (partitionKi_nonneg f d C) with hK0 | hKpos
  · rw [← hK0]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hT : 0 ≤ partitionTi d C := partitionTi_nonneg d C
    positivity
  · have hsq : partitionKi f d C * partitionKi f d C ≤ partitionKi f d C *
        ((10 / Real.log 2) * (d : ℝ) * partitionTi d C * Real.log (d : ℝ)) := by
      have hlow := partitionKi_sq_le_weightedGcdSum f (by omega) hCIcc
      have hup := weightedGcdSum_le f hpos hdisj hd hgcd hCIcc
      nlinarith [le_trans hlow hup]
    exact le_of_mul_le_mul_left hsq hKpos

/-- Uniform-constant weighted partition bound over any pairwise disjoint partition of
`Finset.Icc 1 d`. -/
theorem weighted_partition_bound {ι : Type*} :
    ∃ Cconst : ℝ, 0 < Cconst ∧
      ∀ {k : ℕ} (f : Fin k → Int.CongruenceClass),
        (∀ v : Fin k, 0 < (f v).modulus) →
        Pairwise (fun i j ↦ (f i).Disjoint (f j)) →
        ∀ {d : ℕ}, 2 ≤ d →
        (∀ v₁ v₂ : Fin k, v₁ ≠ v₂ → Nat.gcd (f v₁).modulus (f v₂).modulus ≤ d) →
        ∀ (I : Finset ι) (C : ι → Finset ℕ),
          (I : Set ι).PairwiseDisjoint C → I.biUnion C = Finset.Icc 1 d →
          ∀ i ∈ I,
            partitionKi f d (C i) ≤
              Cconst * (d : ℝ) * partitionTi d (C i) * Real.log (d : ℝ) := by
  refine ⟨10 / Real.log 2, div_pos (by norm_num) (Real.log_pos (by norm_num)),
    fun {k} f hpos hdisj {d} hd hgcd I C _ hcov i hi ↦ ?_⟩
  exact weighted_partition_bound_explicit f hpos hdisj hd hgcd
    (hcov ▸ Finset.subset_biUnion_of_mem C hi)

end MainTheorems

end Papers.arxiv_2607_24655
