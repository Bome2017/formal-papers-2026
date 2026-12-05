module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo and
   Chanatip Sujsuntinukul, "Asymptotic areas between powers of sine and cosine curves",
   arXiv:2607.24489 (v1), https://arxiv.org/abs/2607.24489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_24489.Defs
public import Papers.arxiv_2607_24489.TrigSums

import Mathlib.Topology.Algebra.Order.Archimedean
import Papers.arxiv_2607_24489.AsymptoticLimits
import Papers.arxiv_2607_24489.HarmonicIntegrals
import Papers.arxiv_2607_24489.SumRecurrences
import Papers.arxiv_2607_24489.ZeroSplitting

/-!
# Explicit Asymptotic Area Formulas and Recurrences on `[0, 1 / 2]`

This module formalizes the Moore-Osgood extension from rational parameters in `(0, 1 / 2)` to
all real `ρ ∈ [0, 1 / 2]`, together with the closed-form evaluations and two-step recurrences
for the asymptotic areas $I_{n,\rho}$ and $J_{n,\rho}$ on `[0, 1 / 2]` under standard Lean
axioms.

## Main declarations

* `tendsto_sinAreaSeq_of_rat_dense`, `tendsto_cosAreaSeq_of_rat_dense`: Moore-Osgood extension
  of asymptotic area formulas from rational parameters in `(0, 1 / 2)` to arbitrary real
  `ρ ∈ (0, 1 / 2)`.
* `tendsto_sinAreaSeq_odd`, `tendsto_cosAreaSeq_odd`, `tendsto_sinAreaSeq_even`,
  `tendsto_cosAreaSeq_even`: convergence of `sinAreaSeq` and `cosAreaSeq` on `[0, 1 / 2]` to
  their closed-form trigonometric sums.
* `asympSinArea_odd`, `asympCosArea_odd`, `asympSinArea_even`, `asympCosArea_even`: explicit
  closed-form values of $I_{n,\rho}$ and $J_{n,\rho}$ for $\rho \in [0, 1/2]$.
* `asympSinArea_odd_rec`, `asympCosArea_odd_rec`, `asympSinArea_even_rec`,
  `asympCosArea_even_rec`: recursive formulas for $I_{n,\rho}$ and $J_{n,\rho}$ when $n \ge 3$
  and $\rho \in [0, 1/2]$.

## Source correspondence

Formalized from `arXiv:2607.24489v1`:

*  (and Section 3): `asympSinArea_odd`, `asympCosArea_odd`,
  `asympSinArea_even`, `asympCosArea_even`.
*  (and Section 4): `asympSinArea_odd_rec`, `asympCosArea_odd_rec`,
  `asympSinArea_even_rec`, `asympCosArea_even_rec`.
* Section 7 rational-to-irrational extension: `tendsto_sinAreaSeq_of_rat_dense`,
  `tendsto_cosAreaSeq_of_rat_dense`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24489

open Filter Topology
open scoped BigOperators

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 7: Rational-to-real extension via the Moore-Osgood theorem -/

private lemma exists_rat_seq_mem_Ioo_tendsto {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ qs : ℕ → ℚ, (∀ j, ((qs j : ℚ) : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
      Tendsto (fun j ↦ ((qs j : ℚ) : ℝ)) atTop (𝓝 ρ) := by
  rcases hρ with ⟨hρ0, hρ1⟩
  have hchoose : ∀ j : ℕ, ∃ q : ℚ,
      ((q : ℚ) : ℝ) ∈ Set.Ioo (max 0 (ρ - 1 / ((j : ℝ) + 1)))
        (min (1 / 2) (ρ + 1 / ((j : ℝ) + 1))) := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hlt : max 0 (ρ - 1 / ((j : ℝ) + 1)) < min (1 / 2) (ρ + 1 / ((j : ℝ) + 1)) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact ⟨q, hq1, hq2⟩
  choose qs hqs using hchoose
  refine ⟨qs, fun j ↦ ⟨lt_of_le_of_lt (le_max_left _ _) (hqs j).1,
    lt_of_lt_of_le (hqs j).2 (min_le_left _ _)⟩, ?_⟩
  have hinv : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlow : Tendsto (fun j : ℕ ↦ ρ - 1 / ((j : ℝ) + 1)) atTop (𝓝 ρ) := by
    simpa using tendsto_const_nhds.sub hinv
  have hhigh : Tendsto (fun j : ℕ ↦ ρ + 1 / ((j : ℝ) + 1)) atTop (𝓝 ρ) := by
    simpa using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun j ↦ ?_) (fun j ↦ ?_)
  · exact le_trans (le_max_right _ _) (le_of_lt (hqs j).1)
  · exact le_trans (le_of_lt (hqs j).2) (min_le_right _ _)

/-- Moore-Osgood extension for `sinAreaSeq`: if `k ↦ sinAreaSeq n k q` converges to `F q` for
every rational `q ∈ (0, 1 / 2)` and `F` is continuous at `ρ ∈ (0, 1 / 2)`, then
`k ↦ sinAreaSeq n k ρ` converges to `F ρ`. -/
theorem tendsto_sinAreaSeq_of_rat_dense (n : ℕ) {F : ℝ → ℝ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hF : ContinuousAt F ρ)
    (hrat : ∀ q : ℚ, ((q : ℚ) : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k q) Filter.atTop (𝓝 (F q))) :
    Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) Filter.atTop (𝓝 (F ρ)) := by
  obtain ⟨qs, hqs_mem, hqs_lim⟩ := exists_rat_seq_mem_Ioo_tendsto hρ
  have hunif := tendstoUniformly_sinAreaSeq_of_tendsto n hqs_lim
  have hc : ∀ᶠ j in atTop, Tendsto (fun k ↦ sinAreaSeq n k (qs j)) atTop (𝓝 (F (qs j))) :=
    Filter.Eventually.of_forall fun j ↦ hrat (qs j) (hqs_mem j)
  obtain ⟨L, hbL, hcL, _⟩ := moore_osgood hunif hc
  have hFL : Tendsto (fun j ↦ F (qs j)) atTop (𝓝 (F ρ)) := hF.tendsto.comp hqs_lim
  rwa [tendsto_nhds_unique hcL hFL] at hbL

/-- Moore-Osgood extension for `cosAreaSeq`: if `k ↦ cosAreaSeq n k q` converges to `F q` for
every rational `q ∈ (0, 1 / 2)` and `F` is continuous at `ρ ∈ (0, 1 / 2)`, then
`k ↦ cosAreaSeq n k ρ` converges to `F ρ`. -/
theorem tendsto_cosAreaSeq_of_rat_dense (n : ℕ) {F : ℝ → ℝ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hF : ContinuousAt F ρ)
    (hrat : ∀ q : ℚ, ((q : ℚ) : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k q) Filter.atTop (𝓝 (F q))) :
    Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) Filter.atTop (𝓝 (F ρ)) := by
  obtain ⟨qs, hqs_mem, hqs_lim⟩ := exists_rat_seq_mem_Ioo_tendsto hρ
  have hunif := tendstoUniformly_cosAreaSeq_of_tendsto n hqs_lim
  have hc : ∀ᶠ j in atTop, Tendsto (fun k ↦ cosAreaSeq n k (qs j)) atTop (𝓝 (F (qs j))) :=
    Filter.Eventually.of_forall fun j ↦ hrat (qs j) (hqs_mem j)
  obtain ⟨L, hbL, hcL, _⟩ := moore_osgood hunif hc
  have hFL : Tendsto (fun j ↦ F (qs j)) atTop (𝓝 (F ρ)) := hF.tendsto.comp hqs_lim
  rwa [tendsto_nhds_unique hcL hFL] at hbL

/-! ### Section 3 & Theorem 1.1: Explicit values on `[0, 1 / 2]` -/

private lemma two_zpow_rel {n : ℕ} (hn1 : 1 ≤ n) :
    (2 : ℝ) ^ (n - 1) = 4 * (2 : ℝ) ^ ((n : ℤ) - 3) ∧
      (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ ((n : ℤ) - 2) ∧
      (2 : ℝ) ^ (n - 1) = 8 * (2 : ℝ) ^ ((n : ℤ) - 4) ∧
      (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ ((n : ℤ) - 1) := by
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Int.ofNat_sub hn1
  have hz1 : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ ((n : ℤ) - 1) := by
    rw [← zpow_natCast, hcast]
  refine ⟨?_, ?_, ?_, hz1⟩
  · rw [hz1, show (n : ℤ) - 1 = ((n : ℤ) - 3) + 2 by ring, zpow_add₀ two_ne_zero]; ring
  · rw [hz1, show (n : ℤ) - 1 = ((n : ℤ) - 2) + 1 by ring, zpow_add₀ two_ne_zero]; ring
  · rw [hz1, show (n : ℤ) - 1 = ((n : ℤ) - 4) + 3 by ring, zpow_add₀ two_ne_zero]; ring

private lemma tendsto_sinAreaSeq_odd_Ioc {n : ℕ} (hn : Odd n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) atTop (𝓝 (sinAreaFormulaOdd n ρ)) := by
  have hzero := tendsto_sinAreaSeq_sub_sum_odd hn hρ
  have hsum : Tendsto (fun k : ℕ ↦
      (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) *
            ∑ l ∈ Finset.Icc (1 : ℤ) ⌊ρ * ((k : ℝ) - 1) / 2⌋,
              ((∫ x in (2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
                    ((2 * (l : ℝ) - 1) * Real.pi / ((k : ℝ) + 1)),
                  sinHarmDiff (n - 2 * m) k x) -
                ∫ x in ((2 * (l : ℝ) - 1) * Real.pi / ((k : ℝ) + 1))..
                    (2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1)),
                  sinHarmDiff (n - 2 * m) k x))
      atTop (𝓝 ((-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) *
            (4 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
                Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) -
              2 * ρ / ((n - 2 * m : ℕ) : ℝ) *
                Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)))) := by
    refine (tendsto_sum_finset _ fun m hm ↦ ?_).const_mul _
    obtain ⟨r, hr⟩ := hn
    have hj_odd : Odd (n - 2 * m) := ⟨r - m, by simp only [Finset.mem_Iic] at hm; omega⟩
    simpa only [add_zero] using
      (tendsto_sum_sinHarmDiff_odd hj_odd hρ.1 0).const_mul ((-1 : ℝ) ^ m * (n.choose m : ℝ))
  have hlim := hzero.add hsum
  rw [zero_add] at hlim
  have heq : (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
      ∑ m ∈ Finset.Iic ((n - 1) / 2),
        (-1 : ℝ) ^ m * (n.choose m : ℝ) *
          (4 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
              Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) -
            2 * ρ / ((n - 2 * m : ℕ) : ℝ) *
              Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)) =
      sinAreaFormulaOdd n ρ := by
    have hn1 : 1 ≤ n := by obtain ⟨r, rfl⟩ := hn; omega
    obtain ⟨h23, h22, _, _⟩ := two_zpow_rel hn1
    have hpow_neg : (-1 : ℝ) ^ ((n + 1) / 2) = -((-1 : ℝ) ^ ((n - 1) / 2)) := by
      obtain ⟨r, rfl⟩ := hn
      rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega,
        show (2 * r + 1 - 1) / 2 = r by omega, pow_succ]; ring
    have hrel : (2 : ℝ) ^ ((n : ℤ) - 2) = 2 * (2 : ℝ) ^ ((n : ℤ) - 3) := by linarith
    have h23_ne : (2 : ℝ) ^ ((n : ℤ) - 3) ≠ 0 := zpow_ne_zero _ two_ne_zero
    rw [sinAreaFormulaOdd_def, h23, hrel, hpow_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : 2 * m ≤ n := by obtain ⟨r, rfl⟩ := hn; simp only [Finset.mem_Iic] at hm; omega
    rw [Nat.cast_sub hm_le]
    push_cast
    rw [show ρ * ((n : ℝ) - 2 * (m : ℝ)) * Real.pi =
      ((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi by ring]
    field_simp [h23_ne, Real.pi_ne_zero]
    ring
  rw [heq] at hlim
  exact hlim.congr fun k ↦ by ring

private lemma tendsto_cosAreaSeq_odd_Ioc {n : ℕ} (hn : Odd n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) atTop (𝓝 (cosAreaFormulaOdd n ρ)) := by
  have hzero := tendsto_cosAreaSeq_sub_sum_odd hn hρ
  have hsum : Tendsto (fun k : ℕ ↦
      1 / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) *
            ∑ l ∈ Finset.Icc (1 : ℤ) ⌊ρ * ((k : ℝ) - 1) / 2⌋,
              ((∫ x in (2 * (l : ℝ) * Real.pi / ((k : ℝ) + 1))..
                    (2 * (l : ℝ) * Real.pi / ((k : ℝ) - 1)),
                  cosHarmDiff (n - 2 * m) k x) -
                ∫ x in (2 * ((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
                    (2 * (l : ℝ) * Real.pi / ((k : ℝ) + 1)),
                  cosHarmDiff (n - 2 * m) k x))
      atTop (𝓝 (1 / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) *
            (4 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
                (1 - Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)) -
              (2 * ρ - 1) / ((n - 2 * m : ℕ) : ℝ) *
                Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)))) := by
    refine (tendsto_sum_finset _ fun m hm ↦ ?_).const_mul _
    obtain ⟨r, hr⟩ := hn
    have hj_pos : 0 < n - 2 * m := by simp only [Finset.mem_Iic] at hm; omega
    simpa only [add_zero] using
      (tendsto_sum_cosHarmDiff_two_mul hj_pos hρ.1 0).const_mul (n.choose m : ℝ)
  have hlim := hzero.add hsum
  rw [zero_add] at hlim
  have heq : 1 / (2 : ℝ) ^ (n - 1) *
      ∑ m ∈ Finset.Iic ((n - 1) / 2),
        (n.choose m : ℝ) *
          (4 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
              (1 - Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)) -
            (2 * ρ - 1) / ((n - 2 * m : ℕ) : ℝ) *
              Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)) =
      cosAreaFormulaOdd n ρ := by
    have hn1 : 1 ≤ n := by obtain ⟨r, rfl⟩ := hn; omega
    obtain ⟨h23, _, _, h21⟩ := two_zpow_rel hn1
    have hrel : (2 : ℝ) ^ ((n : ℤ) - 1) = 4 * (2 : ℝ) ^ ((n : ℤ) - 3) := by linarith
    have h23_ne : (2 : ℝ) ^ ((n : ℤ) - 3) ≠ 0 := zpow_ne_zero _ two_ne_zero
    rw [cosAreaFormulaOdd_def, h21, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : 2 * m ≤ n := by obtain ⟨r, rfl⟩ := hn; simp only [Finset.mem_Iic] at hm; omega
    rw [Nat.cast_sub hm_le]
    push_cast
    rw [show ρ * ((n : ℝ) - 2 * (m : ℝ)) * Real.pi =
      ((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi by ring, hrel]
    field_simp [h23_ne, Real.pi_ne_zero]
  rw [heq] at hlim
  exact hlim.congr fun k ↦ by ring

private lemma even_harm_term_eq {n m : ℕ} (hn1 : 1 ≤ n) (hm : 2 * m ≤ n) (ρ : ℝ) :
    1 / (2 : ℝ) ^ (n - 1) *
        ((4 * ρ - 1) / ((n - 2 * m : ℕ) : ℝ) *
            Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) +
          8 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
            (Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) - 1)) =
      (4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) *
          (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
            ((n : ℝ) - 2 * (m : ℝ))) -
        1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
          ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
            ((n : ℝ) - 2 * (m : ℝ)) ^ 2) := by
  obtain ⟨_, _, h24, h21⟩ := two_zpow_rel hn1
  have hrel : (2 : ℝ) ^ ((n : ℤ) - 1) = 8 * (2 : ℝ) ^ ((n : ℤ) - 4) := by linarith
  have h24_ne : (2 : ℝ) ^ ((n : ℤ) - 4) ≠ 0 := zpow_ne_zero _ two_ne_zero
  rw [h21, hrel, Nat.cast_sub hm]
  push_cast
  rw [show ρ * ((n : ℝ) - 2 * (m : ℝ)) * Real.pi =
    ((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi by ring]
  field_simp [h24_ne, Real.pi_ne_zero]
  ring

private lemma tendsto_sinAreaSeq_even_Ioc {n : ℕ} (hn₀ : 0 < n) (hn : Even n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) atTop (𝓝 (sinAreaFormulaEven n ρ)) := by
  have hzero := tendsto_sinAreaSeq_sub_sum_even hn₀ hn hρ
  have hsum : Tendsto (fun k : ℕ ↦
      (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 2) / 2),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) *
            ∑ l ∈ Finset.Icc (1 : ℤ) ⌊ρ * ((k : ℝ) - 1)⌋,
              ((∫ x in (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
                    ((l : ℝ) * Real.pi / ((k : ℝ) + 1)),
                  cosHarmDiff (n - 2 * m) k x) -
                ∫ x in ((l : ℝ) * Real.pi / ((k : ℝ) + 1))..
                    ((l : ℝ) * Real.pi / ((k : ℝ) - 1)),
                  cosHarmDiff (n - 2 * m) k x))
      atTop (𝓝 ((-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 2) / 2),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) *
            ((4 * ρ - 1) / ((n - 2 * m : ℕ) : ℝ) *
                Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) +
              8 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
                (Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) - 1)))) := by
    refine (tendsto_sum_finset _ fun m hm ↦ ?_).const_mul _
    obtain ⟨r, hr⟩ := hn
    have hj_pos : 0 < n - 2 * m := by simp only [Finset.mem_Iic] at hm; omega
    have hj_even : Even (n - 2 * m) := ⟨r - m, by simp only [Finset.mem_Iic] at hm; omega⟩
    simpa only [add_zero] using
      (tendsto_sum_cosHarmDiff_even hj_pos hj_even hρ.1 0).const_mul
        ((-1 : ℝ) ^ m * (n.choose m : ℝ))
  have hlim := hzero.add hsum
  rw [zero_add] at hlim
  have heq : (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ (n - 1) *
      ∑ m ∈ Finset.Iic ((n - 2) / 2),
        (-1 : ℝ) ^ m * (n.choose m : ℝ) *
          ((4 * ρ - 1) / ((n - 2 * m : ℕ) : ℝ) *
              Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) +
            8 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
              (Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) - 1)) =
      sinAreaFormulaEven n ρ := by
    have hpow_neg : (-1 : ℝ) ^ ((n - 2) / 2) = -((-1 : ℝ) ^ (n / 2)) := by
      obtain ⟨r, rfl⟩ := hn
      rw [show (r + r) / 2 = r by omega, show (r + r - 2) / 2 = r - 1 by omega,
        show (-1 : ℝ) ^ r = (-1 : ℝ) ^ ((r - 1) + 1) by congr 1; omega, pow_succ]; ring
    rw [sinAreaFormulaEven_def, hpow_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : 2 * m ≤ n := by simp only [Finset.mem_Iic] at hm; omega
    linear_combination (-1 : ℝ) ^ (n / 2) * (-1 : ℝ) ^ m * (n.choose m : ℝ) *
      even_harm_term_eq (by omega) hm_le ρ
  rw [heq] at hlim
  exact hlim.congr fun k ↦ by ring

private lemma tendsto_cosAreaSeq_even_Ioc {n : ℕ} (hn₀ : 0 < n) (hn : Even n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) atTop (𝓝 (cosAreaFormulaEven n ρ)) := by
  have hzero := tendsto_cosAreaSeq_sub_sum_even hn₀ hn hρ
  have hsum : Tendsto (fun k : ℕ ↦
      1 / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 2) / 2),
          (n.choose m : ℝ) *
            ∑ l ∈ Finset.Icc (1 : ℤ) ⌊ρ * ((k : ℝ) - 1)⌋,
              ((∫ x in ((l : ℝ) * Real.pi / ((k : ℝ) + 1))..
                    ((l : ℝ) * Real.pi / ((k : ℝ) - 1)),
                  cosHarmDiff (n - 2 * m) k x) -
                ∫ x in (((l : ℝ) - 1) * Real.pi / ((k : ℝ) - 1))..
                    ((l : ℝ) * Real.pi / ((k : ℝ) + 1)),
                  cosHarmDiff (n - 2 * m) k x))
      atTop (𝓝 (1 / (2 : ℝ) ^ (n - 1) *
        ∑ m ∈ Finset.Iic ((n - 2) / 2),
          (n.choose m : ℝ) *
            (-((4 * ρ - 1) / ((n - 2 * m : ℕ) : ℝ) *
                Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) +
              8 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
                (Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) - 1))))) := by
    refine (tendsto_sum_finset _ fun m hm ↦ ?_).const_mul _
    obtain ⟨r, hr⟩ := hn
    have hj_pos : 0 < n - 2 * m := by simp only [Finset.mem_Iic] at hm; omega
    have hj_even : Even (n - 2 * m) := ⟨r - m, by simp only [Finset.mem_Iic] at hm; omega⟩
    have hneg := (tendsto_sum_cosHarmDiff_even hj_pos hj_even hρ.1 0).neg
    refine (hneg.const_mul (n.choose m : ℝ)).congr fun k ↦ ?_
    rw [add_zero, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hlim := hzero.add hsum
  rw [zero_add] at hlim
  have heq : 1 / (2 : ℝ) ^ (n - 1) *
      ∑ m ∈ Finset.Iic ((n - 2) / 2),
        (n.choose m : ℝ) *
          (-((4 * ρ - 1) / ((n - 2 * m : ℕ) : ℝ) *
              Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) +
            8 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
              (Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) - 1))) =
      cosAreaFormulaEven n ρ := by
    rw [cosAreaFormulaEven_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : 2 * m ≤ n := by simp only [Finset.mem_Iic] at hm; omega
    linear_combination -(n.choose m : ℝ) * even_harm_term_eq (by omega) hm_le ρ
  rw [heq] at hlim
  exact hlim.congr fun k ↦ by ring

/-- Convergence of `sinAreaSeq n k ρ` to `sinAreaFormulaOdd n ρ` for odd `n` and
`ρ ∈ [0, 1 / 2]` (extending rational `ρ ∈ (0, 1 / 2)` via `tendsto_sinAreaSeq_of_rat_dense`). -/
theorem tendsto_sinAreaSeq_odd {n : ℕ} (hn : Odd n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) Filter.atTop (𝓝 (sinAreaFormulaOdd n ρ)) := by
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · simp
  · rcases eq_or_lt_of_le hρ.2 with rfl | hlt
    · exact tendsto_sinAreaSeq_odd_Ioc hn ⟨hpos, le_rfl⟩
    · exact tendsto_sinAreaSeq_of_rat_dense n ⟨hpos, hlt⟩
        (continuous_sinAreaFormulaOdd n).continuousAt
        (fun q hq ↦ tendsto_sinAreaSeq_odd_Ioc hn ⟨hq.1, le_of_lt hq.2⟩)

/-- Convergence of `cosAreaSeq n k ρ` to `cosAreaFormulaOdd n ρ` for odd `n` and
`ρ ∈ [0, 1 / 2]` (extending rational `ρ ∈ (0, 1 / 2)` via `tendsto_cosAreaSeq_of_rat_dense`). -/
theorem tendsto_cosAreaSeq_odd {n : ℕ} (hn : Odd n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) Filter.atTop (𝓝 (cosAreaFormulaOdd n ρ)) := by
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · simp
  · rcases eq_or_lt_of_le hρ.2 with rfl | hlt
    · exact tendsto_cosAreaSeq_odd_Ioc hn ⟨hpos, le_rfl⟩
    · exact tendsto_cosAreaSeq_of_rat_dense n ⟨hpos, hlt⟩
        (continuous_cosAreaFormulaOdd n).continuousAt
        (fun q hq ↦ tendsto_cosAreaSeq_odd_Ioc hn ⟨hq.1, le_of_lt hq.2⟩)

/-- Convergence of `sinAreaSeq n k ρ` to `sinAreaFormulaEven n ρ` for positive even `n` and
`ρ ∈ [0, 1 / 2]` (extending rational `ρ ∈ (0, 1 / 2)` via `tendsto_sinAreaSeq_of_rat_dense`). -/
theorem tendsto_sinAreaSeq_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) Filter.atTop (𝓝 (sinAreaFormulaEven n ρ)) := by
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · simp
  · rcases eq_or_lt_of_le hρ.2 with rfl | hlt
    · exact tendsto_sinAreaSeq_even_Ioc hn₀ hn ⟨hpos, le_rfl⟩
    · exact tendsto_sinAreaSeq_of_rat_dense n ⟨hpos, hlt⟩
        (continuous_sinAreaFormulaEven n).continuousAt
        (fun q hq ↦ tendsto_sinAreaSeq_even_Ioc hn₀ hn ⟨hq.1, le_of_lt hq.2⟩)

/-- Convergence of `cosAreaSeq n k ρ` to `cosAreaFormulaEven n ρ` for positive even `n` and
`ρ ∈ [0, 1 / 2]` (extending rational `ρ ∈ (0, 1 / 2)` via `tendsto_cosAreaSeq_of_rat_dense`). -/
theorem tendsto_cosAreaSeq_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) Filter.atTop (𝓝 (cosAreaFormulaEven n ρ)) := by
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · simp
  · rcases eq_or_lt_of_le hρ.2 with rfl | hlt
    · exact tendsto_cosAreaSeq_even_Ioc hn₀ hn ⟨hpos, le_rfl⟩
    · exact tendsto_cosAreaSeq_of_rat_dense n ⟨hpos, hlt⟩
        (continuous_cosAreaFormulaEven n).continuousAt
        (fun q hq ↦ tendsto_cosAreaSeq_even_Ioc hn₀ hn ⟨hq.1, le_of_lt hq.2⟩)

/-- Explicit value of the asymptotic sine area $I_{n,\rho}$ for odd $n$ and $\rho \in [0, 1/2]$.
-/
theorem asympSinArea_odd {n : ℕ} (hn : Odd n) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    asympSinArea n ρ =
      (-1 : ℝ) ^ ((n - 1) / 2) / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ)) ^ 2) +
        (-1 : ℝ) ^ ((n + 1) / 2) * (ρ / (2 : ℝ) ^ ((n : ℤ) - 2)) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              (Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ))) := by
  rw [asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_odd hn hρ), sinAreaFormulaOdd_def]

/-- Explicit value of the asymptotic cosine area $J_{n,\rho}$ for odd $n$ and
$\rho \in [0, 1/2]$. -/
theorem asympCosArea_odd {n : ℕ} (hn : Odd n) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    asympCosArea n ρ =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 3) * Real.pi) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (n.choose m : ℝ) *
              ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
                ((n : ℝ) - 2 * (m : ℝ)) ^ 2) -
        (2 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) *
          ∑ m ∈ Finset.Iic ((n - 1) / 2),
            (n.choose m : ℝ) *
              (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ))) := by
  rw [asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_odd hn hρ), cosAreaFormulaOdd_def]

/-- Explicit value of the asymptotic sine area $I_{n,\rho}$ for positive even $n$ and
$\rho \in [0, 1/2]$. -/
theorem asympSinArea_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    asympSinArea n ρ =
      (-1 : ℝ) ^ ((n - 2) / 2) / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
                ((n : ℝ) - 2 * (m : ℝ)) ^ 2) +
        (-1 : ℝ) ^ (n / 2) * ((4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1)) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) *
              (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ))) := by
  rw [asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_even hn₀ hn hρ), sinAreaFormulaEven_def]

/-- Explicit value of the asymptotic cosine area $J_{n,\rho}$ for positive even $n$ and
$\rho \in [0, 1/2]$. -/
theorem asympCosArea_even {n : ℕ} (hn₀ : 0 < n) (hn : Even n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    asympCosArea n ρ =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (n.choose m : ℝ) *
              ((1 - Real.cos (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi)) /
                ((n : ℝ) - 2 * (m : ℝ)) ^ 2) -
        (4 * ρ - 1) / (2 : ℝ) ^ ((n : ℤ) - 1) *
          ∑ m ∈ Finset.Iic ((n - 2) / 2),
            (n.choose m : ℝ) *
              (Real.sin (((n : ℝ) - 2 * (m : ℝ)) * ρ * Real.pi) /
                ((n : ℝ) - 2 * (m : ℝ))) := by
  rw [asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_even hn₀ hn hρ), cosAreaFormulaEven_def]

/-! ### Section 4 & Theorem 1.2: Recursive formulas on `[0, 1 / 2]` -/

/-- Recursive formula for $I_{n,\rho}$ when $n \ge 3$ is odd and $\rho \in [0, 1/2]$. -/
theorem asympSinArea_odd_rec {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    asympSinArea n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * asympSinArea (n - 2) ρ +
        4 / (Real.pi * (n : ℝ) ^ 2) * Real.sin (ρ * Real.pi) ^ n -
        2 * ρ / (n : ℝ) * Real.sin (ρ * Real.pi) ^ (n - 1) * Real.cos (ρ * Real.pi) := by
  have hn2 : Odd (n - 2) := by obtain ⟨r, rfl⟩ := hn; exact ⟨r - 1, by omega⟩
  rw [asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_odd hn hρ),
    asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_odd hn2 hρ)]
  exact sinAreaFormulaOdd_rec hn hn3 ρ

/-- Recursive formula for $J_{n,\rho}$ when $n \ge 3$ is odd and $\rho \in [0, 1/2]$. -/
theorem asympCosArea_odd_rec {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    asympCosArea n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * asympCosArea (n - 2) ρ +
        4 / (Real.pi * (n : ℝ) ^ 2) * (1 - Real.cos (ρ * Real.pi) ^ n) -
        (2 * ρ - 1) / (n : ℝ) * Real.cos (ρ * Real.pi) ^ (n - 1) * Real.sin (ρ * Real.pi) := by
  have hn2 : Odd (n - 2) := by obtain ⟨r, rfl⟩ := hn; exact ⟨r - 1, by omega⟩
  rw [asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_odd hn hρ),
    asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_odd hn2 hρ)]
  exact cosAreaFormulaOdd_rec hn hn3 ρ

/-- Recursive formula for $I_{n,\rho}$ when $n \ge 3$ is even and $\rho \in [0, 1/2]$. -/
theorem asympSinArea_even_rec {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    asympSinArea n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * asympSinArea (n - 2) ρ +
        8 / (Real.pi * (n : ℝ) ^ 2) * Real.sin (ρ * Real.pi) ^ n -
        (4 * ρ - 1) / (n : ℝ) * Real.sin (ρ * Real.pi) ^ (n - 1) * Real.cos (ρ * Real.pi) := by
  have hn2_pos : 0 < n - 2 := by omega
  have hn2 : Even (n - 2) := by obtain ⟨r, rfl⟩ := hn; exact ⟨r - 1, by omega⟩
  rw [asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_even (by omega) hn hρ),
    asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_even hn2_pos hn2 hρ)]
  exact sinAreaFormulaEven_rec hn hn3 ρ

/-- Recursive formula for $J_{n,\rho}$ when $n \ge 3$ is even and $\rho \in [0, 1/2]$. -/
theorem asympCosArea_even_rec {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    asympCosArea n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * asympCosArea (n - 2) ρ +
        8 / (Real.pi * (n : ℝ) ^ 2) * (1 - Real.cos (ρ * Real.pi) ^ n) -
        (4 * ρ - 1) / (n : ℝ) * Real.cos (ρ * Real.pi) ^ (n - 1) * Real.sin (ρ * Real.pi) := by
  have hn2_pos : 0 < n - 2 := by omega
  have hn2 : Even (n - 2) := by obtain ⟨r, rfl⟩ := hn; exact ⟨r - 1, by omega⟩
  rw [asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_even (by omega) hn hρ),
    asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_even hn2_pos hn2 hρ)]
  exact cosAreaFormulaEven_rec hn hn3 ρ

end Papers.arxiv_2607_24489

end
