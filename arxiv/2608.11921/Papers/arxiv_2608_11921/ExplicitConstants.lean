module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao, "Products of
   Two Integers Avoiding Perfect Powers", arXiv:2608.11921 (2026-08-12 source),
   https://arxiv.org/abs/2608.11921. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.SquarefreeBox
public import Papers.arxiv_2608_11921.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Explicit Asymptotic Constants for Cubes and Fourth Powers

Formalization of the main asymptotic constant $C_d$ (`\eqref{eq:Cd}`), the explicit polytope,
Jacobian, and Euler product evaluations for $d = 3$ and $d = 4$ (Sections 5.1–5.2), and the
rigorous seven-digit decimal enclosures in Corollaries 1.3 and 1.4 of Quan-Hui Yang and Lilu
Zhao, *Products of Two Integers Avoiding Perfect Powers*
(`arXiv:2608.11921`).

## Main declarations
- **Main asymptotic constant**: `mainAsympConst`, `mainAsympConst_def`, `mainAsympConst_pos`.
- **Cubes ($d = 3$)**: `twoHeightPolytope_three_eq`,
  `euclideanHausdorffMeasure_twoHeightPolytope_three`, `twoHeightJacobian_three`,
  `alphaConst_three`, `mainAsympConst_three`, `mainAsympConst_three_bounds`.
- **Fourth powers ($d = 4$)**: `twoHeightPolytope_four_eq`,
  `euclideanHausdorffMeasure_twoHeightPolytope_four`, `twoHeightJacobian_four`,
  `alphaConst_four`, `mainAsympConst_four`, `mainAsympConst_four_bounds`.

## Source correspondence
- Section 1 (`lines 184–235`): `\eqref{eq:Cd}`, `\label{cor:d4}`.
- Section 5.1 (`lines 827–841`): `twoHeightPolytope_three_eq`,
  `euclideanHausdorffMeasure_twoHeightPolytope_three`, `twoHeightJacobian_three`,
  `alphaConst_three`, `mainAsympConst_three`.
- Section 5.2 (`lines 843–858`): `twoHeightPolytope_four_eq`,
  `euclideanHausdorffMeasure_twoHeightPolytope_four`, `twoHeightJacobian_four`,
  `alphaConst_four`, `mainAsympConst_four`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11921

open MeasureTheory

/-- The leading asymptotic constant
$C_d = \frac{\pi^2}{12}\,\alpha_d\,\Delta_{d-1}$ from `(1.9)` (`\eqref{eq:Cd}`). -/
noncomputable def mainAsympConst (d : ℕ) : ℝ :=
  (Real.pi ^ 2 / 12) * alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1)

/-- Explicit unfolding formula for `mainAsympConst`. -/
theorem mainAsympConst_def (d : ℕ) :
    mainAsympConst d =
      (Real.pi ^ 2 / 12) * alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1) := rfl

/-- For `3 ≤ d`, the main asymptotic constant `mainAsympConst d` is strictly positive. -/
theorem mainAsympConst_pos {d : ℕ} (hd : 3 ≤ d) : 0 < mainAsympConst d :=
  mul_pos (mul_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)) (alphaConst_pos hd))
    (EulerProduct.squarefreeBoxDelta_pos (d - 1))

private lemma mem_twoHeightPolytope_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin (d - 1))} :
    y ∈ twoHeightPolytope d ↔
      (∀ j, 0 ≤ y j) ∧ (∑ j : Fin (d - 1), (j.1 + 1 : ℝ) * y j = 1) ∧
        (∑ j : Fin (d - 1), ((d : ℝ) - (j.1 + 1 : ℝ)) * y j = 1) := Iff.rfl

private lemma twoHeightJacobian_eq (d : ℕ) :
    twoHeightJacobian d =
      (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ) - 1) * √(((d : ℝ) - 2) / 12) := rfl

private lemma alphaConst_eq (d : ℕ) :
    alphaConst d =
      (twoHeightJacobian d)⁻¹ * (d : ℝ) ^ 2 *
        (μHE[d - 3] (twoHeightPolytope d)).toReal := rfl

/-! ### Section 5.1: Explicit Evaluation for Cubes (`d = 3`) -/

section Cubes

/-- For `d = 3`, the two-height polytope $\mathcal{P}_3$ is the singleton `{(1 / 3, 1 / 3)}`. -/
theorem twoHeightPolytope_three_eq :
    twoHeightPolytope 3 = {WithLp.toLp 2 ![1 / 3, 1 / 3]} := by
  ext y
  rw [mem_twoHeightPolytope_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    rw [Fin.sum_univ_two] at h1 h2
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, one_mul, Fin.val_one, Nat.cast_one,
      Nat.cast_ofNat] at h1 h2
    ext i; fin_cases i <;> (dsimp; linarith)
  · rintro rfl
    refine ⟨fun j ↦ by fin_cases j <;> norm_num, ?_, ?_⟩ <;> (rw [Fin.sum_univ_two]; norm_num)

/-- For `d = 3`, the `0`-dimensional Euclidean Hausdorff measure of $\mathcal{P}_3$ is `1`. -/
theorem euclideanHausdorffMeasure_twoHeightPolytope_three :
    μHE[3 - 3] (twoHeightPolytope 3) = 1 := by
  rw [Nat.sub_self, Measure.euclideanHausdorffMeasure_zero, twoHeightPolytope_three_eq,
    Measure.hausdorffMeasure_zero_singleton]

/-- For `d = 3`, the Jacobian factor $J_3$ equals `3`. -/
theorem twoHeightJacobian_three : twoHeightJacobian 3 = 3 := by
  rw [twoHeightJacobian_eq, show ((3 : ℕ) : ℝ) = 3 by norm_num]
  have hpow : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * √3 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : √(((3 : ℝ) - 2) / 12) = 1 / (2 * √3) := by
    rw [show ((3 : ℝ) - 2) / 12 = (1 / (2 * √3)) ^ 2 by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hpow, hsq]
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h3]; norm_num

/-- For `d = 3`, the geometric constant $\alpha_3$ equals `3`. -/
theorem alphaConst_three : alphaConst 3 = 3 := by
  rw [alphaConst_eq, twoHeightJacobian_three, euclideanHausdorffMeasure_twoHeightPolytope_three]
  norm_num

/-- Explicit Euler-product formula for $C_3$ (Section 5.1 and Corollary 1.3):
$C_3 = \frac{\pi^2}{4} \prod_p \bigl(1 - \frac{3}{p^2} + \frac{2}{p^3}\bigr)$. -/
theorem mainAsympConst_three :
    mainAsympConst 3 =
      (Real.pi ^ 2 / 4) * ∏' p : Nat.Primes, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) := by
  rw [mainAsympConst_def, alphaConst_three, show (3 - 1 : ℕ) = 2 from rfl,
    EulerProduct.squarefreeBoxDelta_two_eq]
  ring

end Cubes

/-! ### Section 5.2: Explicit Evaluation for Fourth Powers (`d = 4`) -/

section FourthPowers

/-- For `d = 4`, the two-height polytope $\mathcal{P}_4$ is the Euclidean line segment joining
`(0, 1 / 2, 0)` and `(1 / 4, 0, 1 / 4)`. -/
theorem twoHeightPolytope_four_eq :
    twoHeightPolytope 4 =
      segment ℝ (WithLp.toLp 2 ![0, 1 / 2, 0]) (WithLp.toLp 2 ![1 / 4, 0, 1 / 4]) := by
  ext y
  rw [mem_twoHeightPolytope_iff, segment_eq_image]
  constructor
  · rintro ⟨hnn, h1, h2⟩
    rw [Fin.sum_univ_three] at h1 h2
    simp only [Fin.isValue, Fin.val_zero, CharP.cast_eq_zero, zero_add, one_mul, Fin.val_one,
      Nat.cast_one, Fin.val_two, Nat.cast_ofNat] at h1 h2
    have hy2 : y 2 = y 0 := by linarith
    have hy1 : y 1 = 1 / 2 - 2 * y 0 := by linarith
    refine ⟨4 * y 0, ⟨by linarith [hnn 0], by linarith [hnn 1]⟩, ?_⟩
    ext i; fin_cases i <;> simp [hy1, hy2] <;> ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨fun j ↦ by fin_cases j <;> simp <;> linarith, ?_, ?_⟩ <;>
      (rw [Fin.sum_univ_three]; simp; ring)

/-- For `d = 4`, the `1`-dimensional Euclidean Hausdorff measure of $\mathcal{P}_4$ is
`ENNReal.ofReal (√6 / 4)`. -/
theorem euclideanHausdorffMeasure_twoHeightPolytope_four :
    μHE[4 - 3] (twoHeightPolytope 4) = ENNReal.ofReal (√6 / 4) := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / 2, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 0, 1 / 4]
  rw [show (4 - 3 : ℕ) = 1 from rfl, Measure.euclideanHausdorffMeasure_one,
    twoHeightPolytope_four_eq, hausdorffMeasure_segment, edist_dist]
  congr 1
  rw [dist_eq_norm_sub, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖(p₀ - p₁).ofLp i‖ ^ 2 = (√6 / 4) ^ 2 := by
    rw [Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num)]; simp [p₀, p₁]; norm_num
  rw [hsum, Real.sqrt_sq (by positivity)]

/-- For `d = 4`, the Jacobian factor $J_4$ equals `4 * √6`. -/
theorem twoHeightJacobian_four : twoHeightJacobian 4 = 4 * √6 := by
  rw [twoHeightJacobian_eq, show ((4 : ℕ) : ℝ) = 4 by norm_num]
  have hpow : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq : √(((4 : ℝ) - 2) / 12) = √6 / 6 := by
    rw [show ((4 : ℝ) - 2) / 12 = (√6 / 6) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
  rw [hpow, hsq]; ring

/-- For `d = 4`, the geometric constant $\alpha_4$ equals `1`. -/
theorem alphaConst_four : alphaConst 4 = 1 := by
  rw [alphaConst_eq, twoHeightJacobian_four, euclideanHausdorffMeasure_twoHeightPolytope_four,
    ENNReal.toReal_ofReal (by positivity)]
  have h6 : (√6 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h6]; norm_num

/-- Explicit Euler-product formula for $C_4$ (Section 5.2 and Corollary 1.4):
$C_4 = \frac{\pi^2}{12}
\prod_p \bigl(1 - \frac{6}{p^2} + \frac{8}{p^3} - \frac{3}{p^4}\bigr)$. -/
theorem mainAsympConst_four :
    mainAsympConst 4 =
      (Real.pi ^ 2 / 12) *
        ∏' p : Nat.Primes, (1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4) := by
  rw [mainAsympConst_def, alphaConst_four, show (4 - 1 : ℕ) = 3 from rfl,
    EulerProduct.squarefreeBoxDelta_three_eq]
  ring

end FourthPowers

/-! ### Numerical Enclosures for $C_3$ and $C_4$ (Corollaries 1.3 and 1.4) -/

section NumericalEnclosures

open Finset Filter
open scoped Topology

private noncomputable def zetaVal (s : ℕ) : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s

private lemma zetaVal_two : zetaVal 2 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

private lemma zetaVal_four : zetaVal 4 = Real.pi ^ 4 / 90 := hasSum_zeta_four.tsum_eq

private lemma summable_zetaVal {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) :=
  Real.summable_one_div_nat_pow.mpr (by omega)

private lemma zetaVal_pos {s : ℕ} (hs : 2 ≤ s) : 0 < zetaVal s := by
  have hle : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ s ≤ zetaVal s :=
    (summable_zetaVal hs).le_tsum 1 fun _ _ ↦ by positivity
  linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) ^ s = 1 by norm_num]

private lemma prime_factor_one_sub_inv_pow_pos {s : ℕ} (hs : 1 ≤ s) (p : Nat.Primes) :
    0 < 1 - 1 / (p : ℝ) ^ s := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  have hpow : (2 : ℝ) ≤ (p : ℝ) ^ s := le_trans hp2 (le_self_pow₀ (by linarith) (by omega))
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow]

private lemma hasProd_one_sub_inv_pow {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ s) (zetaVal s)⁻¹ := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n ↦ 1 / (n : ℝ) ^ s
      map_zero' := by simp [zero_pow (by omega : s ≠ 0)]
      map_one' := by simp
      map_mul' := fun m n ↦ by push_cast; rw [mul_pow, one_div_mul_one_div] }
  have hnorm : Summable (fun n : ℕ ↦ ‖f n‖) :=
    (summable_zetaVal hs).congr fun n ↦ by
      change 1 / (n : ℝ) ^ s = ‖1 / (n : ℝ) ^ s‖
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have heuler := EulerProduct.eulerProduct_completely_multiplicative_hasProd hnorm
  have hinv := heuler.inv₀ (show (∑' n : ℕ, f n) ≠ 0 from (zetaVal_pos hs).ne')
  exact hinv.congr_fun fun p ↦ by simp [f]

private def primesLoList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
private def primesHiList : List ℕ := [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma primesLo_prime {q : ℕ} (hq : q ∈ primesLoList) : q.Prime := by
  have hall : ∀ n ∈ primesLoList, n.Prime := by decide
  exact hall q hq

private lemma primesHi_prime {q : ℕ} (hq : q ∈ primesHiList) : q.Prime := by
  have hall : ∀ n ∈ primesHiList, n.Prime := by decide
  exact hall q hq

private noncomputable def finsetPrimesOf (S : Finset ℕ) : Finset Nat.Primes :=
  (S.subtype Nat.Prime).map
    ⟨fun q ↦ ⟨q.1, q.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h)⟩

private lemma mem_finsetPrimesOf_iff {S : Finset ℕ} {p : Nat.Primes} :
    p ∈ finsetPrimesOf S ↔ (p : ℕ) ∈ S := by
  rw [finsetPrimesOf, Finset.mem_map]
  constructor
  · rintro ⟨q, hq, hEq⟩
    have hq' : (q : ℕ) ∈ S := Finset.mem_subtype.mp hq
    exact (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) hEq) ▸ hq'
  · intro hp
    exact ⟨⟨p.1, p.2⟩, Finset.mem_subtype.mpr hp, rfl⟩

private lemma prod_finsetPrimesOf_eq {S : Finset ℕ} (hS : ∀ n ∈ S, n.Prime) (g : ℕ → ℝ) :
    (∏ p ∈ finsetPrimesOf S, g p) = ∏ n ∈ S, g n := by
  refine prod_bij (fun p _ ↦ (p : ℕ)) (fun p hp ↦ mem_finsetPrimesOf_iff.mp hp)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun n hn ↦ ⟨⟨n, hS n hn⟩, mem_finsetPrimesOf_iff.mpr hn, rfl⟩) (fun _ _ ↦ rfl)

private lemma mem_primesBelow_101_iff {n : ℕ} :
    n ∈ (101 : ℕ).primesBelow ↔ n ∈ primesLoList ++ primesHiList := by
  rw [Nat.mem_primesBelow]
  constructor
  · rintro ⟨hn, hp⟩
    have hmem : ∀ m < 101, m.Prime → m ∈ primesLoList ++ primesHiList := by
      intro m hm hmp
      rcases Nat.eq_or_lt_of_le (Nat.Prime.two_le hmp) with rfl | _
      · decide
      · by_cases hm50 : m < 50
        · interval_cases m <;> first
            | decide
            | exact absurd hmp (by decide)
        · interval_cases m <;> first
            | decide
            | exact absurd hmp (by decide)
    exact hmem n hn hp
  · intro hn
    have hall : ∀ m ∈ primesLoList ++ primesHiList, m < 101 ∧ m.Prime := by decide
    exact hall n hn

private lemma primesBelow_101_eq_finset :
    (101 : ℕ).primesBelow = primesLoList.toFinset ∪ primesHiList.toFinset := by
  ext n
  rw [mem_primesBelow_101_iff, Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
    List.mem_append]

private def TailPrime : Type := {p : Nat.Primes // 100 < (p : ℕ)}

private lemma tprod_primes_split_100 {g : ℕ → ℝ}
    (hg_summ : Summable (fun p : Nat.Primes ↦ ‖1 - g p‖)) :
    Multipliable (fun p : TailPrime ↦ g p.1) ∧
    (∏' p : Nat.Primes, g p) = (∏ p ∈ (101 : ℕ).primesBelow, g p) * ∏' p : TailPrime, g p.1 := by
  have hg_mul : Multipliable (fun p : Nat.Primes ↦ g p) :=
    (multipliable_one_sub_of_summable hg_summ).congr fun p ↦ by ring
  let primes100 : Finset Nat.Primes := finsetPrimesOf (101 : ℕ).primesBelow
  have hmem100 : ∀ p : Nat.Primes, p ∈ primes100 ↔ (p : ℕ) ≤ 100 := fun p ↦ by
    rw [mem_finsetPrimesOf_iff, Nat.mem_primesBelow]
    exact ⟨fun ⟨hlt, _⟩ ↦ by omega, fun hle ↦ ⟨by omega, p.2⟩⟩
  let gT : Nat.Primes → ℝ := fun p ↦ if 100 < (p : ℕ) then g p else 1
  have hgT_sub : Summable (fun p : Nat.Primes ↦ ‖1 - gT p‖) :=
    hg_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      dsimp only [gT]; split_ifs
      · exact le_rfl
      · simp
  have hgT_mul : Multipliable gT :=
    (multipliable_one_sub_of_summable hgT_sub).congr fun p ↦ by
      dsimp only [gT]; split_ifs <;> ring
  have hsupp_T : Function.mulSupport gT ⊆ {p : Nat.Primes | 100 < (p : ℕ)} := fun p hp ↦ by
    change gT p ≠ 1 at hp
    by_contra hle
    exact hp (ite_eq_right hle)
  have hsub_mul : Multipliable (fun p : TailPrime ↦ g p.1) := by
    have h1 : Multipliable (fun p : TailPrime ↦ gT p.1) :=
      ((hasProd_subtype_iff_of_mulSupport_subset hsupp_T).mpr hgT_mul.hasProd).multipliable
    exact h1.congr fun p ↦ by dsimp only [gT]; exact ite_eq_left p.2
  refine ⟨hsub_mul, ?_⟩
  let g_fin : Nat.Primes → ℝ := fun p ↦ if p ∈ primes100 then g p else 1
  have hsupp_fin : Function.mulSupport g_fin ⊆ (primes100 : Set Nat.Primes) := fun p hp ↦ by
    change g_fin p ≠ 1 at hp
    by_contra hn
    exact hp (ite_eq_right hn)
  have hg_fin_sub : HasProd (fun p : ↑(primes100 : Set Nat.Primes) ↦ g_fin p.1)
      (∏ p ∈ primes100, g p) :=
    (primes100.hasProd (fun p : Nat.Primes ↦ g p)).congr_fun fun p ↦ by
      dsimp only [g_fin]; exact ite_eq_left p.2
  have hg_fin_prod : HasProd g_fin (∏ p ∈ primes100, g p) :=
    (hasProd_subtype_iff_of_mulSupport_subset hsupp_fin).mp hg_fin_sub
  have hgT_prod : HasProd gT (∏' p : TailPrime, g p.1) := by
    have hcon : HasProd (fun p : TailPrime ↦ gT p.1) (∏' p : TailPrime, g p.1) :=
      hsub_mul.hasProd.congr_fun fun p ↦ by dsimp only [gT]; rw [ite_eq_left p.2]
    exact (hasProd_subtype_iff_of_mulSupport_subset hsupp_T).mp hcon
  have hmul_eq : (fun p : Nat.Primes ↦ g_fin p * gT p) = (fun p : Nat.Primes ↦ g p) := by
    ext p
    dsimp only [g_fin, gT]
    by_cases hp : (p : ℕ) ≤ 100
    · rw [ite_eq_left ((hmem100 p).mpr hp), ite_eq_right (Nat.not_lt.mpr hp), mul_one]
    · rw [ite_eq_right (mt (hmem100 p).mp hp), ite_eq_left (Nat.lt_of_not_ge hp), one_mul]
  have hprod := hg_fin_prod.mul hgT_prod
  rw [hmul_eq] at hprod
  have hprod_fin : (∏ p ∈ primes100, g p) = ∏ p ∈ (101 : ℕ).primesBelow, g p :=
    prod_finsetPrimesOf_eq (fun _ h ↦ (Nat.mem_primesBelow.mp h).2) g
  have heq_tprod : (∏' p : Nat.Primes, g p) = (∏ p ∈ primes100, g p) * ∏' p : TailPrime, g p.1 :=
    hg_mul.hasProd.unique hprod
  exact heq_tprod.trans (congrArg (· * _) hprod_fin)

private lemma tprod_tail_one_sub_inv_pow {s : ℕ} (hs : 2 ≤ s) :
    (∏' p : TailPrime, (1 - 1 / (p.1 : ℝ) ^ s)) =
      (zetaVal s * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ s))⁻¹ := by
  let g : ℕ → ℝ := fun n ↦ 1 - 1 / (n : ℝ) ^ s
  have hg_summ : Summable (fun p : Nat.Primes ↦ ‖1 - g p‖) := by
    refine ((summable_zetaVal hs).comp_injective Nat.Primes.coe_nat_injective).congr fun p ↦ ?_
    dsimp only [Function.comp_apply, g]
    rw [sub_sub_cancel, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsp : (∏' p : Nat.Primes, g p) =
      (∏ p ∈ (101 : ℕ).primesBelow, g p) * ∏' p : TailPrime, g p.1 :=
    (tprod_primes_split_100 hg_summ).2
  have hz : (∏' p : Nat.Primes, g p) = (zetaVal s)⁻¹ :=
    (hasProd_one_sub_inv_pow hs).tprod_eq
  have hz_pos : 0 < zetaVal s := zetaVal_pos hs
  have hmul : (∏' p : TailPrime, g p.1) *
      (zetaVal s * ∏ p ∈ (101 : ℕ).primesBelow, g p) = 1 := by
    calc (∏' p : TailPrime, g p.1) * (zetaVal s * ∏ p ∈ (101 : ℕ).primesBelow, g p)
        = zetaVal s * ((∏ p ∈ (101 : ℕ).primesBelow, g p) * ∏' p : TailPrime, g p.1) := by ring
      _ = zetaVal s * (∏' p : Nat.Primes, g p) := by rw [← hsp]
      _ = zetaVal s * (zetaVal s)⁻¹ := by rw [hz]
      _ = 1 := mul_inv_cancel₀ hz_pos.ne'
  exact eq_inv_of_mul_eq_one_left hmul

/-! #### Binomial & Rational Remainder Inequalities for Tail Primes $p > 100$ -/

private lemma binom_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∀ k : ℕ, 1 - (k : ℝ) * u ≤ (1 - u) ^ k) ∧
    (∀ k : ℕ, (1 - u) ^ k ≤ 1 - (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2) ∧
    (∀ k : ℕ,
      1 - (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2 -
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * u ^ 3 ≤ (1 - u) ^ k) := by
  have h1 : ∀ k : ℕ, 1 - (k : ℝ) * u ≤ (1 - u) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - u by linarith)
      have hku : 0 ≤ (k : ℝ) * u ^ 2 := by positivity
      have hid : (1 - (k : ℝ) * u) * (1 - u) - (1 - ((k + 1 : ℕ) : ℝ) * u) = (k : ℝ) * u ^ 2 := by
        push_cast; ring
      rw [pow_succ]; linarith
  have h2 : ∀ k : ℕ, (1 - u) ^ k ≤ 1 - (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2 :=
    fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - u by linarith)
        have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 3 := by
          rcases k with _ | k
          · simp
          · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
        have hid : (1 - ((k + 1 : ℕ) : ℝ) * u +
              ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * u ^ 2) -
            (1 - (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2) * (1 - u) =
            (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 3 := by push_cast; ring
        rw [pow_succ]; linarith
  refine ⟨h1, h2, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - u by linarith)
    have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * u ^ 4 := by
      rcases k with _ | _ | k
      · simp
      · simp
      · have hk2 : (2 : ℝ) ≤ (k + 1 + 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
        have hsub1 : (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) - 1 := by linarith
        have hsub2 : (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) - 2 := by linarith
        positivity
    have hid : (1 - (k : ℝ) * u + (k : ℝ) * ((k : ℝ) - 1) / 2 * u ^ 2 -
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * u ^ 3) * (1 - u) -
        (1 - ((k + 1 : ℕ) : ℝ) * u + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * u ^ 2 -
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) / 6 * u ^ 3) =
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * u ^ 4 := by push_cast; ring
    have hpow4 : (1 - u) ^ (k + 1) = (1 - u) ^ k * (1 - u) := pow_succ (1 - u) k
    have hsq : u * u = u ^ 2 := by ring
    nlinarith [hm, hnn, hid, hpow4, hsq]

private noncomputable def resFactorThree (p : Nat.Primes) : ℝ :=
  (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) * (1 - 1 / (p : ℝ) ^ 3) ^ 2 /
    ((1 - 1 / (p : ℝ) ^ 2) ^ 3 * (1 - 1 / (p : ℝ) ^ 4) ^ 3)

private noncomputable def resFactorFour (p : Nat.Primes) : ℝ :=
  (1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4) * (1 - 1 / (p : ℝ) ^ 3) ^ 8 /
    ((1 - 1 / (p : ℝ) ^ 2) ^ 6 * (1 - 1 / (p : ℝ) ^ 4) ^ 18)

private lemma resFactorThree_tail_bounds {p : Nat.Primes} (hp : 100 < (p : ℕ)) :
    1 ≤ resFactorThree p ∧ 1 - (resFactorThree p)⁻¹ ≤ 6 / (p : ℝ) ^ 5 := by
  let y : ℝ := (p : ℝ)
  have hy100 : (100 : ℝ) ≤ y := Nat.cast_le.mpr hp.le
  have hy0 : 0 < y := by linarith
  let t : ℝ := y - 100
  have ht : 0 ≤ t := by linarith
  have hy_eq : y = t + 100 := by dsimp only [t]; ring
  have hy3_ge : (1 : ℝ) ≤ y ^ 3 := one_le_pow₀ (by linarith)
  have hy4_ge : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ (by linarith)
  obtain ⟨hb1_4, hb2_4, _⟩ := binom_sub_bounds (show (0 : ℝ) ≤ 1 / y ^ 4 by positivity)
    (div_le_one_of_le₀ hy4_ge (by positivity))
  obtain ⟨hb1_3, _, _⟩ := binom_sub_bounds (show (0 : ℝ) ≤ 1 / y ^ 3 by positivity)
    (div_le_one_of_le₀ hy3_ge (by positivity))
  have hden_pos : 0 < (1 - 1 / y ^ 2) ^ 3 * (1 - 1 / y ^ 4) ^ 3 :=
    mul_pos (pow_pos (prime_factor_one_sub_inv_pow_pos (by omega) p) 3)
      (pow_pos (prime_factor_one_sub_inv_pow_pos (by omega) p) 3)
  let N_lo : ℝ := (1 - 3 / y ^ 2 + 2 / y ^ 3) * (1 - 2 / y ^ 3)
  let N_hi : ℝ := (1 - 3 / y ^ 2 + 2 / y ^ 3) * (1 - 1 / y ^ 3) ^ 2
  let D_lo : ℝ := (1 - 1 / y ^ 2) ^ 3 * (1 - 3 / y ^ 4)
  let D_hi : ℝ := (1 - 3 / y ^ 2 + 3 / y ^ 4) * (1 - 3 / y ^ 4 + 3 / y ^ 8)
  have hf_nn : 0 ≤ 1 - 3 / y ^ 2 + 2 / y ^ 3 := by
    have hid : (1 - 3 / y ^ 2 + 2 / y ^ 3) * y ^ 3 =
        t ^ 3 + 300 * t ^ 2 + 29997 * t + 999702 := by rw [hy_eq]; field_simp; ring
    have hpos : 0 ≤ t ^ 3 + 300 * t ^ 2 + 29997 * t + 999702 := by positivity
    nlinarith [pow_pos hy0 3]
  have hN_lo : N_lo ≤ N_hi := by
    refine mul_le_mul_of_nonneg_left ?_ hf_nn
    convert hb1_3 2 using 1; push_cast; ring
  have hD_lo : D_lo ≤ (1 - 1 / y ^ 2) ^ 3 * (1 - 1 / y ^ 4) ^ 3 := by
    refine mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (prime_factor_one_sub_inv_pow_pos (by omega) p).le 3)
    convert hb1_4 3 using 1; push_cast; ring
  have hD_hi : (1 - 1 / y ^ 2) ^ 3 * (1 - 1 / y ^ 4) ^ 3 ≤ D_hi := by
    have ha : (1 - 1 / y ^ 2) ^ 3 ≤ 1 - 3 / y ^ 2 + 3 / y ^ 4 := by
      have : 1 - 3 / y ^ 2 + 3 / y ^ 4 - (1 - 1 / y ^ 2) ^ 3 = 1 / y ^ 6 := by field_simp; ring
      linarith [show (0 : ℝ) ≤ 1 / y ^ 6 by positivity]
    have hb : (1 - 1 / y ^ 4) ^ 3 ≤ 1 - 3 / y ^ 4 + 3 / y ^ 8 := by
      convert hb2_4 3 using 1; push_cast; ring
    exact mul_le_mul ha hb (pow_nonneg (prime_factor_one_sub_inv_pow_pos (by omega) p).le 3)
      (le_trans (pow_nonneg (prime_factor_one_sub_inv_pow_pos (by omega) p).le 3) ha)
  have h1 : D_hi ≤ N_lo := by
    suffices h : 0 ≤ (N_lo - D_hi) * y ^ 12 by nlinarith [pow_pos hy0 12]
    have hid : (N_lo - D_hi) * y ^ 12 =
        6 * t ^ 7 + 4187 * t ^ 6 + 1252200 * t ^ 5 + 208050006 * t ^ 4 +
          20740002400 * t ^ 3 + 1240500360009 * t ^ 2 + 41220024001800 * t +
          587000600089991 := by
      dsimp only [N_lo, D_hi]; rw [hy_eq]; field_simp; ring
    rw [hid]; positivity
  have hN_hi_pos : 0 < N_hi := lt_of_lt_of_le (lt_of_lt_of_le hden_pos hD_hi) (h1.trans hN_lo)
  have h2 : N_hi - D_lo ≤ 6 / y ^ 5 * N_lo := by
    suffices h : 0 ≤ (6 / y ^ 5 * N_lo - (N_hi - D_lo)) * y ^ 11 by nlinarith [pow_pos hy0 11]
    have hid : (6 / y ^ 5 * N_lo - (N_hi - D_lo)) * y ^ 11 =
        11 * t ^ 5 + 5482 * t ^ 4 + 1092794 * t ^ 3 + 108918198 * t ^ 2 +
          5427819639 * t + 108193983876 := by
      dsimp only [N_lo, N_hi, D_lo]; rw [hy_eq]; field_simp; ring
    rw [hid]; positivity
  constructor
  · rw [resFactorThree, one_le_div hden_pos]
    exact hD_hi.trans (h1.trans hN_lo)
  · have hinv : 1 - (resFactorThree p)⁻¹ =
        (N_hi - (1 - 1 / y ^ 2) ^ 3 * (1 - 1 / y ^ 4) ^ 3) / N_hi := by
      dsimp only [resFactorThree, N_hi, y]
      rw [inv_div, one_sub_div hN_hi_pos.ne']
    rw [hinv, div_le_iff₀ hN_hi_pos]
    linarith [mul_le_mul_of_nonneg_left hN_lo (show (0 : ℝ) ≤ 6 / y ^ 5 by positivity)]

private lemma resFactorFour_poly_bounds {y : ℝ} (hy100 : 100 ≤ y) :
    (1 - 6 / y ^ 2 + 15 / y ^ 4) * (1 - 18 / y ^ 4 + 153 / y ^ 8) ≤
      (1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3) ∧
    (1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3 + 28 / y ^ 6) -
      (1 - 6 / y ^ 2 + 15 / y ^ 4 - 20 / y ^ 6) * (1 - 18 / y ^ 4) ≤
      48 / y ^ 5 * ((1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3)) := by
  have hy0 : 0 < y := by linarith
  let t : ℝ := y - 100
  have ht : 0 ≤ t := by linarith
  have hy_eq : y = t + 100 := by dsimp only [t]; ring
  constructor
  · suffices h : 0 ≤ ((1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3) -
        (1 - 6 / y ^ 2 + 15 / y ^ 4) * (1 - 18 / y ^ 4 + 153 / y ^ 8)) * y ^ 12 by
      nlinarith [pow_pos hy0 12]
    have hid : ((1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3) -
        (1 - 6 / y ^ 2 + 15 / y ^ 4) * (1 - 18 / y ^ 4 + 153 / y ^ 8)) * y ^ 12 =
        48 * t ^ 7 + 33428 * t ^ 6 + 9976824 * t ^ 5 + 1654212117 * t ^ 4 +
          164562446800 * t ^ 3 + 9822247020918 * t ^ 2 + 325692468183600 * t +
          4628251709177705 := by rw [hy_eq]; field_simp; ring
    rw [hid]; positivity
  · suffices h : 0 ≤ (48 / y ^ 5 * ((1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3)) -
        ((1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3 + 28 / y ^ 6) -
          (1 - 6 / y ^ 2 + 15 / y ^ 4 - 20 / y ^ 6) * (1 - 18 / y ^ 4))) * y ^ 12 by
      nlinarith [pow_pos hy0 12]
    have hid : (48 / y ^ 5 * ((1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3)) -
        ((1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3 + 28 / y ^ 6) -
          (1 - 6 / y ^ 2 + 15 / y ^ 4 - 20 / y ^ 6) * (1 - 18 / y ^ 4))) * y ^ 12 =
        124 * t ^ 6 + 74088 * t ^ 5 + 18443898 * t ^ 4 + 2448758832 * t ^ 3 +
          182873772348 * t ^ 2 + 7283581506528 * t + 120869459173952 := by
      rw [hy_eq]; field_simp; ring
    rw [hid]; positivity

private lemma resFactorFour_tail_bounds {p : Nat.Primes} (hp : 100 < (p : ℕ)) :
    1 ≤ resFactorFour p ∧ 1 - (resFactorFour p)⁻¹ ≤ 48 / (p : ℝ) ^ 5 := by
  let y : ℝ := (p : ℝ)
  have hy100 : (100 : ℝ) ≤ y := Nat.cast_le.mpr hp.le
  have hy0 : 0 < y := by linarith
  have hy2_ge : (1 : ℝ) ≤ y ^ 2 := one_le_pow₀ (by linarith)
  have hy3_ge : (1 : ℝ) ≤ y ^ 3 := one_le_pow₀ (by linarith)
  have hy4_ge18 : (18 : ℝ) ≤ y ^ 4 := by
    have : (100 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy100 4
    linarith
  obtain ⟨_, hb2_2, hb3_2⟩ := binom_sub_bounds (show (0 : ℝ) ≤ 1 / y ^ 2 by positivity)
    (div_le_one_of_le₀ hy2_ge (by positivity))
  obtain ⟨hb1_3, hb2_3, _⟩ := binom_sub_bounds (show (0 : ℝ) ≤ 1 / y ^ 3 by positivity)
    (div_le_one_of_le₀ hy3_ge (by positivity))
  obtain ⟨hb1_4, hb2_4, _⟩ := binom_sub_bounds (show (0 : ℝ) ≤ 1 / y ^ 4 by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
  have hden_pos : 0 < (1 - 1 / y ^ 2) ^ 6 * (1 - 1 / y ^ 4) ^ 18 :=
    mul_pos (pow_pos (prime_factor_one_sub_inv_pow_pos (by omega) p) 6)
      (pow_pos (prime_factor_one_sub_inv_pow_pos (by omega) p) 18)
  have hf_nn : 0 ≤ 1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4 := by
    have h6 : 6 / y ^ 2 ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith)
    have h3 : 3 / y ^ 4 ≤ 3 / 18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy4_ge18
    have h8 : (0 : ℝ) ≤ 8 / y ^ 3 := by positivity
    linarith
  have hN_lo : (1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3) ≤
      (1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 1 / y ^ 3) ^ 8 := by
    refine mul_le_mul_of_nonneg_left ?_ hf_nn
    convert hb1_3 8 using 1; push_cast; ring
  have hN_hi : (1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 1 / y ^ 3) ^ 8 ≤
      (1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 8 / y ^ 3 + 28 / y ^ 6) := by
    refine mul_le_mul_of_nonneg_left ?_ hf_nn
    convert hb2_3 8 using 1; push_cast; ring
  have hD_lo : (1 - 6 / y ^ 2 + 15 / y ^ 4 - 20 / y ^ 6) * (1 - 18 / y ^ 4) ≤
      (1 - 1 / y ^ 2) ^ 6 * (1 - 1 / y ^ 4) ^ 18 := by
    have ha : 1 - 6 / y ^ 2 + 15 / y ^ 4 - 20 / y ^ 6 ≤ (1 - 1 / y ^ 2) ^ 6 := by
      convert hb3_2 6 using 1; push_cast; ring
    have hb : 1 - 18 / y ^ 4 ≤ (1 - 1 / y ^ 4) ^ 18 := by
      convert hb1_4 18 using 1; push_cast; ring
    have hb_nn : 0 ≤ 1 - 18 / y ^ 4 :=
      sub_nonneg.mpr (div_le_one_of_le₀ hy4_ge18 (by positivity))
    exact mul_le_mul ha hb hb_nn (pow_nonneg (prime_factor_one_sub_inv_pow_pos (by omega) p).le 6)
  have hD_hi : (1 - 1 / y ^ 2) ^ 6 * (1 - 1 / y ^ 4) ^ 18 ≤
      (1 - 6 / y ^ 2 + 15 / y ^ 4) * (1 - 18 / y ^ 4 + 153 / y ^ 8) := by
    have ha : (1 - 1 / y ^ 2) ^ 6 ≤ 1 - 6 / y ^ 2 + 15 / y ^ 4 := by
      convert hb2_2 6 using 1; push_cast; ring
    have hb : (1 - 1 / y ^ 4) ^ 18 ≤ 1 - 18 / y ^ 4 + 153 / y ^ 8 := by
      convert hb2_4 18 using 1; push_cast; ring
    exact mul_le_mul ha hb (pow_nonneg (prime_factor_one_sub_inv_pow_pos (by omega) p).le 18)
      (le_trans (pow_nonneg (prime_factor_one_sub_inv_pow_pos (by omega) p).le 6) ha)
  obtain ⟨hp1, hp2⟩ := resFactorFour_poly_bounds hy100
  have hnum_pos : 0 < (1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 1 / y ^ 3) ^ 8 :=
    lt_of_lt_of_le (lt_of_lt_of_le hden_pos hD_hi) (hp1.trans hN_lo)
  constructor
  · rw [resFactorFour, one_le_div hden_pos]
    exact hD_hi.trans (hp1.trans hN_lo)
  · set Num := (1 - 6 / y ^ 2 + 8 / y ^ 3 - 3 / y ^ 4) * (1 - 1 / y ^ 3) ^ 8
    have hinv : 1 - (resFactorFour p)⁻¹ =
        (Num - (1 - 1 / y ^ 2) ^ 6 * (1 - 1 / y ^ 4) ^ 18) / Num := by
      dsimp only [resFactorFour, Num, y]
      rw [inv_div, one_sub_div hnum_pos.ne']
    rw [hinv, div_le_iff₀ hnum_pos]
    linarith [mul_le_mul_of_nonneg_left hN_lo (show (0 : ℝ) ≤ 48 / y ^ 5 by positivity)]

/-! #### Telescoping Tail Bounds for $\zeta(3)$ and $\sum_{n > 100} n^{-5}$ -/

private lemma one_div_pow_five_le_sub {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ^ 5 ≤ 1 / (4 * ((n : ℝ) - 1) ^ 4) - 1 / (4 * (n : ℝ) ^ 4) := by
  let x : ℝ := (n : ℝ)
  have hx2 : (2 : ℝ) ≤ x := Nat.cast_le.mpr hn
  let u : ℝ := x - 2
  have hu : 0 ≤ u := by linarith
  have hx_eq : x = u + 2 := by dsimp only [u]; ring
  have hxm1 : 0 < x - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hden : 0 < 4 * (x - 1) ^ 4 * x ^ 5 := by positivity
  suffices h : 0 ≤ (1 / (4 * (x - 1) ^ 4) - 1 / (4 * x ^ 4) - 1 / x ^ 5) *
      (4 * (x - 1) ^ 4 * x ^ 5) by nlinarith
  have hid : (1 / (4 * (x - 1) ^ 4) - 1 / (4 * x ^ 4) - 1 / x ^ 5) *
      (4 * (x - 1) ^ 4 * x ^ 5) =
      10 * u ^ 3 + 40 * u ^ 2 + 55 * u + 26 := by
    field_simp [hxm1.ne', hx0.ne']
    rw [hx_eq]
    ring
  rw [hid]; positivity

private lemma tsum_nat_gt_inv_pow_five_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 5) ≤ 1 / (4 * (N : ℝ) ^ 4) := by
  have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 5) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_zetaVal (by omega))
  refine hsum.tsum_le_of_sum_range_le fun M ↦ ?_
  have htel : ∀ m : ℕ, ∑ k ∈ range m,
      (1 / (4 * ((k + N : ℕ) : ℝ) ^ 4) - 1 / (4 * ((k + N + 1 : ℕ) : ℝ) ^ 4)) =
      1 / (4 * (N : ℝ) ^ 4) - 1 / (4 * ((m + N : ℕ) : ℝ) ^ 4) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have hle : ∑ k ∈ range M, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 5 ≤
      ∑ k ∈ range M,
        (1 / (4 * ((k + N : ℕ) : ℝ) ^ 4) - 1 / (4 * ((k + N + 1 : ℕ) : ℝ) ^ 4)) := by
    refine sum_le_sum fun k _ ↦ ?_
    have hstep := one_div_pow_five_le_sub (n := k + (N + 1)) (by omega)
    convert hstep using 3; push_cast; ring
  rw [htel M] at hle
  linarith [show (0 : ℝ) ≤ 1 / (4 * ((M + N : ℕ) : ℝ) ^ 4) by positivity]

private lemma sum_tailPrime_inv_pow_five_le (s : Finset TailPrime) :
    (∑ p ∈ s, 1 / ((p.1 : ℝ) ^ 5)) ≤ 1 / (4 * (100 : ℝ) ^ 4) := by
  let emb : TailPrime → ℕ := fun p ↦ (p.1 : ℕ) - 101
  have hemb_inj : Set.InjOn emb s := fun p₁ _ p₂ _ hEq ↦ by
    have h1 : 100 < (p₁.1 : ℕ) := p₁.2
    have h2 : 100 < (p₂.1 : ℕ) := p₂.2
    dsimp only [emb] at hEq
    exact Subtype.ext (Subtype.ext (by omega))
  have hsum_eq : (∑ p ∈ s, 1 / ((p.1 : ℝ) ^ 5)) =
      ∑ k ∈ s.image emb, (1 : ℝ) / ((k + 101 : ℕ) : ℝ) ^ 5 := by
    rw [sum_image hemb_inj]
    refine sum_congr rfl fun p _ ↦ ?_
    have h1 : 100 < (p.1 : ℕ) := p.2
    rw [show emb p + 101 = (p.1 : ℕ) by dsimp only [emb]; omega]
  rw [hsum_eq]
  have hsumm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 101 : ℕ) : ℝ) ^ 5) :=
    (summable_nat_add_iff 101).mpr (summable_zetaVal (by omega))
  exact (hsumm.sum_le_tsum (s.image emb) fun _ _ ↦ by positivity).trans
    (tsum_nat_gt_inv_pow_five_le 100 (by omega))

private lemma one_sub_sum_le_prod_one_sub {α : Type*} (s : Finset α) {a : α → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hx := ha x (mem_insert_self x s)
    have hs : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi ↦ (hs i hi).1
    rw [sum_insert hxs, prod_insert hxs]
    have hmul := mul_le_mul_of_nonneg_left (ih hs) (show 0 ≤ 1 - a x by linarith)
    nlinarith [mul_nonneg hx.1 hsum_nn]

private lemma tprod_tail_resFactor_bounds {r : Nat.Primes → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hC_small : C * (1 / (4 * (100 : ℝ) ^ 4)) < 1)
    (hr : ∀ p : Nat.Primes, 100 < (p : ℕ) → 1 ≤ r p ∧ 1 - (r p)⁻¹ ≤ C / (p : ℝ) ^ 5)
    (hmul : Multipliable (fun p : TailPrime ↦ r p.1)) :
    1 ≤ (∏' p : TailPrime, r p.1) ∧
      (∏' p : TailPrime, r p.1) ≤ (1 - C * (1 / (4 * (100 : ℝ) ^ 4)))⁻¹ := by
  refine ⟨le_hasProd_of_le_prod hmul.hasProd fun s ↦ one_le_prod₀ fun p _ ↦ (hr p.1 p.2).1, ?_⟩
  refine hmul.tprod_le_of_prod_le fun s ↦ ?_
  let a : TailPrime → ℝ := fun p ↦ 1 - (r p.1)⁻¹
  have ha : ∀ p ∈ s, 0 ≤ a p ∧ a p ≤ 1 := fun p _ ↦ by
    have h1 := (hr p.1 p.2).1
    have hinv_pos : 0 < (r p.1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one h1)
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h1), by linarith⟩
  have hsum_le : ∑ p ∈ s, a p ≤ C * (1 / (4 * (100 : ℝ) ^ 4)) := by
    calc ∑ p ∈ s, a p
        ≤ ∑ p ∈ s, C * (1 / ((p.1 : ℝ) ^ 5)) :=
          sum_le_sum fun p _ ↦ by simpa [a, div_eq_mul_inv] using (hr p.1 p.2).2
      _ = C * ∑ p ∈ s, 1 / ((p.1 : ℝ) ^ 5) := (mul_sum _ _ _).symm
      _ ≤ C * (1 / (4 * (100 : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left (sum_tailPrime_inv_pow_five_le s) hC
  have hprod_inv : (∏ p ∈ s, r p.1)⁻¹ = ∏ p ∈ s, (1 - a p) := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun _ _ ↦ by simp [a]
  have hprod_pos : 0 < ∏ p ∈ s, r p.1 :=
    prod_pos fun p _ ↦ lt_of_lt_of_le zero_lt_one (hr p.1 p.2).1
  have hden_pos : 0 < 1 - C * (1 / (4 * (100 : ℝ) ^ 4)) := by linarith
  have hlow : 1 - C * (1 / (4 * (100 : ℝ) ^ 4)) ≤ (∏ p ∈ s, r p.1)⁻¹ := by
    rw [hprod_inv]
    linarith [one_sub_sum_le_prod_one_sub s ha]
  exact (le_inv_comm₀ hden_pos hprod_pos).mp hlow

/-! #### Enclosures for $\zeta(2)$, $\zeta(3)$, $\zeta(4)$, and Finite Prime Products -/

private lemma zetaVal_two_four_bounds :
    (1.64493406684822 < zetaVal 2 ∧ zetaVal 2 < 1.64493406684823) ∧
    (1.08232323371113 < zetaVal 4 ∧ zetaVal 4 < 1.08232323371114) := by
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  rw [zetaVal_two, zetaVal_four]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hsq : 3.14159265358979323846 ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ hpi_lo (by norm_num) two_ne_zero
    linarith
  · have hsq : Real.pi ^ 2 < 3.14159265358979323847 ^ 2 :=
      pow_lt_pow_left₀ hpi_hi hpi_nn two_ne_zero
    linarith
  · have hp4 : 3.14159265358979323846 ^ 4 < Real.pi ^ 4 :=
      pow_lt_pow_left₀ hpi_lo (by norm_num) (by omega)
    linarith
  · have hp4 : Real.pi ^ 4 < 3.14159265358979323847 ^ 4 :=
      pow_lt_pow_left₀ hpi_hi hpi_nn (by omega)
    linarith

private lemma cube_inv_telescoping_step {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (1 / (2 * ((n : ℝ) - 1 / 2) ^ 2) - 1 / (2 * ((n : ℝ) + 1 / 2) ^ 2)) - 1 / (n : ℝ) ^ 3 ∧
      (1 / (2 * ((n : ℝ) - 1 / 2) ^ 2) - 1 / (2 * ((n : ℝ) + 1 / 2) ^ 2)) - 1 / (n : ℝ) ^ 3 ≤
        1 / (8 * ((n : ℝ) - 1) ^ 4) - 1 / (8 * (n : ℝ) ^ 4) := by
  let x : ℝ := (n : ℝ)
  have hx2 : (2 : ℝ) ≤ x := Nat.cast_le.mpr hn
  let u : ℝ := x - 2
  have hu : 0 ≤ u := by linarith
  have hx_eq : x = u + 2 := by dsimp only [u]; ring
  have h1 : 2 * (x - 1 / 2) ^ 2 = (2 * x - 1) ^ 2 / 2 := by ring
  have h2 : 2 * (x + 1 / 2) ^ 2 = (2 * x + 1) ^ 2 / 2 := by ring
  have hd1 : 2 * x - 1 ≠ 0 := by linarith
  have hd2 : 2 * x + 1 ≠ 0 := by linarith
  have hd3 : x ≠ 0 := by linarith
  have hdiff : 1 / (2 * (x - 1 / 2) ^ 2) - 1 / (2 * (x + 1 / 2) ^ 2) - 1 / x ^ 3 =
      (8 * u ^ 2 + 32 * u + 31) / ((2 * x - 1) ^ 2 * (2 * x + 1) ^ 2 * x ^ 3) := by
    rw [h1, h2]
    field_simp [pow_ne_zero 2 hd1, pow_ne_zero 2 hd2, pow_ne_zero 3 hd3]
    rw [hx_eq]; ring
  rw [hdiff]
  have hd_l : 0 < (2 * x - 1) ^ 2 * (2 * x + 1) ^ 2 * x ^ 3 :=
    mul_pos (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)) (pow_pos (by linarith) 3)
  constructor
  · exact div_nonneg (by positivity) hd_l.le
  · have hd_r : 0 < 8 * (x - 1) ^ 4 * x ^ 4 :=
      mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4)) (pow_pos (by linarith) 4)
    have hrhs : 1 / (8 * (x - 1) ^ 4) - 1 / (8 * x ^ 4) =
        (x ^ 4 - (x - 1) ^ 4) / (8 * (x - 1) ^ 4 * x ^ 4) := by
      have hxm1 : x - 1 ≠ 0 := by linarith
      field_simp [pow_ne_zero 4 hxm1, pow_ne_zero 4 hd3]
    rw [hrhs, div_le_div_iff₀ hd_l hd_r]
    have hid : (x ^ 4 - (x - 1) ^ 4) * ((2 * x - 1) ^ 2 * (2 * x + 1) ^ 2 * x ^ 3) -
        (8 * u ^ 2 + 32 * u + 31) * (8 * (x - 1) ^ 4 * x ^ 4) =
        x ^ 3 * (160 * u ^ 6 + 1576 * u ^ 5 + 6416 * u ^ 4 + 13844 * u ^ 3 +
          16730 * u ^ 2 + 10756 * u + 2879) := by rw [hx_eq]; ring
    have hpos : 0 ≤ x ^ 3 * (160 * u ^ 6 + 1576 * u ^ 5 + 6416 * u ^ 4 + 13844 * u ^ 3 +
        16730 * u ^ 2 + 10756 * u + 2879) :=
      mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
    linarith

private lemma zetaVal_three_tail_bounds :
    1 / (2 * (80.5 : ℝ) ^ 2) - 1 / (8 * (80 : ℝ) ^ 4) ≤
      ∑' k : ℕ, (1 : ℝ) / ((k + 81 : ℕ) : ℝ) ^ 3 ∧
    (∑' k : ℕ, (1 : ℝ) / ((k + 81 : ℕ) : ℝ) ^ 3) ≤ 1 / (2 * (80.5 : ℝ) ^ 2) := by
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k + 81 : ℕ) : ℝ) ^ 3
  let g : ℕ → ℝ := fun k ↦
    1 / (2 * (((k + 81 : ℕ) : ℝ) - 1 / 2) ^ 2) - 1 / (2 * (((k + 81 : ℕ) : ℝ) + 1 / 2) ^ 2)
  let e : ℕ → ℝ := fun k ↦
    1 / (8 * (((k + 81 : ℕ) : ℝ) - 1) ^ 4) - 1 / (8 * ((k + 81 : ℕ) : ℝ) ^ 4)
  have hf_sum : Summable f := (summable_nat_add_iff 81).mpr (summable_zetaVal (by omega))
  have hg_tel : ∀ M : ℕ, ∑ k ∈ range M, g k =
      1 / (2 * (80.5 : ℝ) ^ 2) - 1 / (2 * (((M + 80 : ℕ) : ℝ) + 1 / 2) ^ 2) := fun M ↦ by
    induction M with
    | zero => simp [g]; norm_num
    | succ M ih => rw [sum_range_succ, ih]; dsimp only [g]; push_cast; ring
  have he_tel : ∀ M : ℕ, ∑ k ∈ range M, e k =
      1 / (8 * (80 : ℝ) ^ 4) - 1 / (8 * ((M + 80 : ℕ) : ℝ) ^ 4) := fun M ↦ by
    induction M with
    | zero => simp [e]
    | succ M ih => rw [sum_range_succ, ih]; dsimp only [e]; push_cast; ring
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun M : ℕ ↦ 1 / (2 * (80.5 : ℝ) ^ 2) -
        1 / (2 * (((M + 80 : ℕ) : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 (1 / (2 * (80.5 : ℝ) ^ 2))) := by
      have h0 : Tendsto (fun M : ℕ ↦ 1 / (2 * (((M + 80 : ℕ) : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ by positivity) (fun M ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hM1 : ((M : ℝ) + 1) ≤ 2 * (((M + 80 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M]
        exact one_div_le_one_div_of_le (by positivity) hM1
      simpa using tendsto_const_nhds.sub h0
    refine le_of_tendsto (hlim.sub_const (1 / (8 * (80 : ℝ) ^ 4))) ?_
    filter_upwards with M
    have hfg : ∑ k ∈ range M, (g k - e k) ≤ ∑ k ∈ range M, f k :=
      sum_le_sum fun k _ ↦ by
        have := (cube_inv_telescoping_step (n := k + 81) (by omega)).2
        dsimp only [f, g, e]; linarith
    have hpart : ∑ k ∈ range M, f k ≤ ∑' k : ℕ, f k :=
      hf_sum.sum_le_tsum (range M) fun _ _ ↦ by dsimp only [f]; positivity
    rw [sum_sub_distrib, hg_tel M, he_tel M] at hfg
    linarith [show (0 : ℝ) ≤ 1 / (8 * ((M + 80 : ℕ) : ℝ) ^ 4) by positivity]
  · refine hf_sum.tsum_le_of_sum_range_le fun M ↦ ?_
    have hfg : ∑ k ∈ range M, f k ≤ ∑ k ∈ range M, g k :=
      sum_le_sum fun k _ ↦ by
        have := (cube_inv_telescoping_step (n := k + 81) (by omega)).1
        dsimp only [f, g]; linarith
    rw [hg_tel M] at hfg
    linarith [show (0 : ℝ) ≤ 1 / (2 * (((M + 80 : ℕ) : ℝ) + 1 / 2) ^ 2) by positivity]

private lemma zetaVal_three_bounds :
    1.202056903 < zetaVal 3 ∧ zetaVal 3 < 1.2020569062 := by
  have hsum := summable_zetaVal (s := 3) (by omega)
  have hsplit := (hsum.sum_add_tsum_nat_add 81).symm
  change zetaVal 3 = (∑ n ∈ range 81, (1 : ℝ) / (n : ℝ) ^ 3) +
    ∑' k : ℕ, (1 : ℝ) / ((k + 81 : ℕ) : ℝ) ^ 3 at hsplit
  have hrange : (∑ n ∈ range 81, (1 : ℝ) / (n : ℝ) ^ 3) =
      (∑ k ∈ range 40, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3) +
        ∑ k ∈ range 40, (1 : ℝ) / ((k + 41 : ℕ) : ℝ) ^ 3 := by
    have h1 := sum_range_add (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) 1 80
    have h2 := sum_range_add (fun k : ℕ ↦ (1 : ℝ) / ((1 + k : ℕ) : ℝ) ^ 3) 40 40
    simp only [show 1 + 80 = 81 from rfl, show 40 + 40 = 80 from rfl, sum_range_one, Nat.cast_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_add] at h1 h2
    rw [h1, h2]
    congr 1
  have hs1 : 1.20175211802367 < (∑ k ∈ range 40, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3) ∧
      (∑ k ∈ range 40, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3) < 1.20175211802368 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hs2 : 0.00022763059521 < (∑ k ∈ range 40, (1 : ℝ) / ((k + 41 : ℕ) : ℝ) ^ 3) ∧
      (∑ k ∈ range 40, (1 : ℝ) / ((k + 41 : ℕ) : ℝ) ^ 3) < 0.00022763059522 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  obtain ⟨ht_lo, ht_hi⟩ := zetaVal_three_tail_bounds
  rw [hsplit, hrange]
  constructor <;> linarith

private lemma primesBelow_101_split (g : ℕ → ℝ) :
    (∏ p ∈ (101 : ℕ).primesBelow, g p) =
      (primesLoList.map g).prod * (primesHiList.map g).prod := by
  have hdisj : Disjoint primesLoList.toFinset primesHiList.toFinset := by decide
  rw [primesBelow_101_eq_finset, prod_union hdisj,
    List.prod_toFinset _ (by decide : primesLoList.Nodup),
    List.prod_toFinset _ (by decide : primesHiList.Nodup)]

private lemma finite_prime_prod_bounds :
    (0.61089578931798 * 0.99695191233753 <
        ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 2) ∧
      (∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 2)) <
        0.61089578931799 * 0.99695191233754) ∧
    (0.83196005379394 * 0.99994681950981 <
        ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 3) ∧
      (∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 3)) <
        0.83196005379395 * 0.99994681950982) ∧
    (0.92393937260223 * 0.99999902291430 <
        ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 4) ∧
      (∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 4)) <
        0.92393937260224 * 0.99999902291431) ∧
    (0.29093282783965 * 0.99098618388258 <
        ∏ p ∈ (101 : ℕ).primesBelow, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) ∧
      (∏ p ∈ (101 : ℕ).primesBelow, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3)) <
        0.29093282783966 * 0.99098618388259) ∧
    (0.11823370144406 * 0.98225166057315 <
        ∏ p ∈ (101 : ℕ).primesBelow, (1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4) ∧
      (∏ p ∈ (101 : ℕ).primesBelow, (1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4)) <
        0.11823370144407 * 0.98225166057316) := by
  let g4 : ℕ → ℝ := fun p ↦ 1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4
  have ha2_lo : 0.61089578931798 < (primesLoList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 2).prod ∧
      (primesLoList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 2).prod < 0.61089578931799 := by
    simp only [primesLoList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have ha2_hi : 0.99695191233753 < (primesHiList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 2).prod ∧
      (primesHiList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 2).prod < 0.99695191233754 := by
    simp only [primesHiList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have ha3_lo : 0.83196005379394 < (primesLoList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 3).prod ∧
      (primesLoList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 3).prod < 0.83196005379395 := by
    simp only [primesLoList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have ha3_hi : 0.99994681950981 < (primesHiList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 3).prod ∧
      (primesHiList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 3).prod < 0.99994681950982 := by
    simp only [primesHiList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have ha4_lo : 0.92393937260223 < (primesLoList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 4).prod ∧
      (primesLoList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 4).prod < 0.92393937260224 := by
    simp only [primesLoList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have ha4_hi : 0.99999902291430 < (primesHiList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 4).prod ∧
      (primesHiList.map fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 4).prod < 0.99999902291431 := by
    simp only [primesHiList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hf3_lo : 0.29093282783965 <
        (primesLoList.map fun p : ℕ ↦ 1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3).prod ∧
      (primesLoList.map fun p : ℕ ↦ 1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3).prod <
        0.29093282783966 := by
    simp only [primesLoList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hf3_hi : 0.99098618388258 <
        (primesHiList.map fun p : ℕ ↦ 1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3).prod ∧
      (primesHiList.map fun p : ℕ ↦ 1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3).prod <
        0.99098618388259 := by
    simp only [primesHiList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hf4_lo : 0.11823370144406 < (primesLoList.map g4).prod ∧
      (primesLoList.map g4).prod < 0.11823370144407 := by
    simp only [primesLoList, g4, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num
  have hf4_hi : 0.98225166057315 < (primesHiList.map g4).prod ∧
      (primesHiList.map g4).prod < 0.98225166057316 := by
    simp only [primesHiList, g4, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num
  simp only [primesBelow_101_split]
  exact ⟨⟨mul_lt_mul'' ha2_lo.1 ha2_hi.1 (by norm_num) (by norm_num),
      mul_lt_mul'' ha2_lo.2 ha2_hi.2 (by linarith) (by linarith)⟩,
    ⟨mul_lt_mul'' ha3_lo.1 ha3_hi.1 (by norm_num) (by norm_num),
      mul_lt_mul'' ha3_lo.2 ha3_hi.2 (by linarith) (by linarith)⟩,
    ⟨mul_lt_mul'' ha4_lo.1 ha4_hi.1 (by norm_num) (by norm_num),
      mul_lt_mul'' ha4_lo.2 ha4_hi.2 (by linarith) (by linarith)⟩,
    ⟨mul_lt_mul'' hf3_lo.1 hf3_hi.1 (by norm_num) (by norm_num),
      mul_lt_mul'' hf3_lo.2 hf3_hi.2 (by linarith) (by linarith)⟩,
    ⟨mul_lt_mul'' hf4_lo.1 hf4_hi.1 (by norm_num) (by norm_num),
      mul_lt_mul'' hf4_lo.2 hf4_hi.2 (by linarith) (by linarith)⟩⟩

private lemma tail_zeta_prod_bounds :
    let u₂ := zetaVal 2 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 2)
    let u₃ := zetaVal 3 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 3)
    let u₄ := zetaVal 4 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 4)
    (1.001820322769 < u₂ ∧ u₂ < 1.001820322770) ∧
    (1.0000101418 < u₃ ∧ u₃ < 1.0000101445) ∧
    (1.000000072421 < u₄ ∧ u₄ < 1.000000072422) := by
  obtain ⟨hz2, hz4⟩ := zetaVal_two_four_bounds
  have hz3 := zetaVal_three_bounds
  obtain ⟨ha2, ha3, ha4, _, _⟩ := finite_prime_prod_bounds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt (by norm_num) (mul_lt_mul'' hz2.1 ha2.1 (by norm_num) (by norm_num))
  · exact lt_of_lt_of_le (mul_lt_mul'' hz2.2 ha2.2 (by linarith) (by linarith)) (by norm_num)
  · exact lt_of_le_of_lt (by norm_num) (mul_lt_mul'' hz3.1 ha3.1 (by norm_num) (by norm_num))
  · exact lt_of_lt_of_le (mul_lt_mul'' hz3.2 ha3.2 (by linarith) (by linarith)) (by norm_num)
  · exact lt_of_le_of_lt (by norm_num) (mul_lt_mul'' hz4.1 ha4.1 (by norm_num) (by norm_num))
  · exact lt_of_lt_of_le (mul_lt_mul'' hz4.2 ha4.2 (by linarith) (by linarith)) (by norm_num)

private lemma tail_euler_ratio_identity {f : ℕ → ℝ} {r : Nat.Primes → ℝ}
    (hf_summ : Summable (fun p : Nat.Primes ↦ ‖1 - f p‖)) {a b c : ℕ}
    (hr_def : ∀ p : Nat.Primes, r p = f p * (1 - 1 / (p : ℝ) ^ 3) ^ b /
      ((1 - 1 / (p : ℝ) ^ 2) ^ a * (1 - 1 / (p : ℝ) ^ 4) ^ c)) :
    let u₂ := zetaVal 2 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 2)
    let u₃ := zetaVal 3 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 3)
    let u₄ := zetaVal 4 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 4)
    Multipliable (fun p : TailPrime ↦ r p.1) ∧
      (∏' p : TailPrime, f (p.1 : ℕ)) = u₃ ^ b / (u₂ ^ a * u₄ ^ c) * ∏' p : TailPrime, r p.1 := by
  set u₂ := zetaVal 2 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 2)
  set u₃ := zetaVal 3 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 3)
  set u₄ := zetaVal 4 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 4)
  obtain ⟨hu2, hu3, hu4⟩ := tail_zeta_prod_bounds
  have hu2_pos : 0 < u₂ := by linarith [hu2.1]
  have hu3_pos : 0 < u₃ := by linarith [hu3.1]
  have hu4_pos : 0 < u₄ := by linarith [hu4.1]
  have hm_f : Multipliable (fun p : TailPrime ↦ f (p.1 : ℕ)) := (tprod_primes_split_100 hf_summ).1
  have hm_s : ∀ s : ℕ, 2 ≤ s → Multipliable (fun p : TailPrime ↦ 1 - 1 / (p.1 : ℝ) ^ s) :=
    fun s hs ↦ (tprod_primes_split_100 (g := fun p ↦ 1 - 1 / (p : ℝ) ^ s) (by
      refine ((summable_zetaVal hs).comp_injective Nat.Primes.coe_nat_injective).congr fun p ↦ ?_
      dsimp only [Function.comp_apply]
      rw [sub_sub_cancel, Real.norm_eq_abs, abs_of_nonneg (by positivity)])).1
  have hm2 := hm_s 2 (by omega)
  have hm3 := hm_s 3 (by omega)
  have hm4 := hm_s 4 (by omega)
  have ht2 : (∏' p : TailPrime, (1 - 1 / (p.1 : ℝ) ^ 2)) = u₂⁻¹ :=
    tprod_tail_one_sub_inv_pow (by omega)
  have ht3 : (∏' p : TailPrime, (1 - 1 / (p.1 : ℝ) ^ 3)) = u₃⁻¹ :=
    tprod_tail_one_sub_inv_pow (by omega)
  have ht4 : (∏' p : TailPrime, (1 - 1 / (p.1 : ℝ) ^ 4)) = u₄⁻¹ :=
    tprod_tail_one_sub_inv_pow (by omega)
  have hm_den : Multipliable (fun p : TailPrime ↦
      (1 - 1 / (p.1 : ℝ) ^ 2) ^ a * (1 - 1 / (p.1 : ℝ) ^ 4) ^ c) :=
    (hm2.pow a).mul (hm4.pow c)
  have hden_val : (∏' p : TailPrime,
      ((1 - 1 / (p.1 : ℝ) ^ 2) ^ a * (1 - 1 / (p.1 : ℝ) ^ 4) ^ c)) =
      (u₂⁻¹) ^ a * (u₄⁻¹) ^ c := by
    rw [(hm2.pow a).tprod_mul (hm4.pow c), hm2.tprod_pow a, hm4.tprod_pow c, ht2, ht4]
  have hden_ne : (∏' p : TailPrime,
      ((1 - 1 / (p.1 : ℝ) ^ 2) ^ a * (1 - 1 / (p.1 : ℝ) ^ 4) ^ c)) ≠ 0 := by
    rw [hden_val]; positivity
  have hm_num : Multipliable (fun p : TailPrime ↦ f (p.1 : ℕ) * (1 - 1 / (p.1 : ℝ) ^ 3) ^ b) :=
    hm_f.mul (hm3.pow b)
  have hm_res : Multipliable (fun p : TailPrime ↦ r p.1) :=
    (hm_num.div₀ hm_den hden_ne).congr fun p ↦ (hr_def p.1).symm
  refine ⟨hm_res, ?_⟩
  have hR_eq : (∏' p : TailPrime, r p.1) =
      (∏' p : TailPrime, f (p.1 : ℕ)) * (u₃⁻¹) ^ b / ((u₂⁻¹) ^ a * (u₄⁻¹) ^ c) := by
    rw [tprod_congr fun p : TailPrime ↦ hr_def p.1,
      hm_num.tprod_div₀ hm_den hden_ne,
      hm_f.tprod_mul (hm3.pow b), hm3.tprod_pow b, ht3, hden_val]
  rw [hR_eq]
  have hinv_u₂ : (u₂⁻¹) ^ a = (u₂ ^ a)⁻¹ := inv_pow u₂ a
  have hinv_u₃ : (u₃⁻¹) ^ b = (u₃ ^ b)⁻¹ := inv_pow u₃ b
  have hinv_u₄ : (u₄⁻¹) ^ c = (u₄ ^ c)⁻¹ := inv_pow u₄ c
  rw [hinv_u₂, hinv_u₃, hinv_u₄]
  field_simp [hu2_pos.ne', hu3_pos.ne', hu4_pos.ne']

/-- Rigorous seven-digit decimal enclosure for $C_3$ (Corollary 1.3):
`0.7075209 < mainAsympConst 3 ∧ mainAsympConst 3 < 0.7075210`. -/
theorem mainAsympConst_three_bounds :
    0.7075209 < mainAsympConst 3 ∧ mainAsympConst 3 < 0.7075210 := by
  let f : ℕ → ℝ := fun p ↦ 1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3
  have hf_summ : Summable (fun p : Nat.Primes ↦ ‖1 - f p‖) := by
    have hs2 : Summable (fun p : Nat.Primes ↦ (5 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
      ((summable_zetaVal (s := 2) (by omega)).comp_injective
        Nat.Primes.coe_nat_injective).mul_left 5
    refine hs2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hdiff : 1 - f p = 3 / (p : ℝ) ^ 2 - 2 / (p : ℝ) ^ 3 := by dsimp only [f]; ring
    rw [hdiff, Real.norm_eq_abs, abs_le]
    have h2_le : 2 / (p : ℝ) ^ 3 ≤ 2 / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h3 : 3 / (p : ℝ) ^ 2 = 3 * (1 / (p : ℝ) ^ 2) := by ring
    have h2' : 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
    have h2nn : 0 ≤ 2 / (p : ℝ) ^ 3 := by positivity
    have h1nn : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
    rw [h3]; rw [h2'] at h2_le
    constructor <;> linarith
  obtain ⟨hm_res, htail_eq⟩ :=
    tail_euler_ratio_identity (f := f) (r := resFactorThree) hf_summ (a := 3) (b := 2) (c := 3)
      (fun _ ↦ rfl)
  obtain ⟨hR_lo, hR_hi⟩ := tprod_tail_resFactor_bounds (by norm_num) (by norm_num)
    (fun _ hp ↦ resFactorThree_tail_bounds hp) hm_res
  set u₂ := zetaVal 2 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 2)
  set u₃ := zetaVal 3 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 3)
  set u₄ := zetaVal 4 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 4)
  set F₃ := ∏ p ∈ (101 : ℕ).primesBelow, f p
  set R := ∏' p : TailPrime, resFactorThree p.1
  have hpi : Real.pi ^ 2 / 4 = 3 / 2 * zetaVal 2 := by rw [zetaVal_two]; ring
  have hsplit := (tprod_primes_split_100 hf_summ).2
  have hC3 : mainAsympConst 3 = (3 / 2 * zetaVal 2) * F₃ * (u₃ ^ 2 / (u₂ ^ 3 * u₄ ^ 3)) * R := by
    rw [mainAsympConst_three, hpi, show (∏' p : Nat.Primes, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3))
      = ∏' p : Nat.Primes, f p from rfl, hsplit, htail_eq]
    ring
  obtain ⟨hu2, hu3, hu4⟩ := tail_zeta_prod_bounds
  obtain ⟨hz2, _⟩ := zetaVal_two_four_bounds
  obtain ⟨_, _, _, hf3, _⟩ := finite_prime_prod_bounds
  have hu2_pos : 0 < u₂ := by linarith [hu2.1]
  have hu3_pos : 0 < u₃ := by linarith [hu3.1]
  have hu4_pos : 0 < u₄ := by linarith [hu4.1]
  have hF3_pos : 0 < F₃ := lt_trans (by norm_num) hf3.1
  have hz2_pos : 0 < zetaVal 2 := by linarith [hz2.1]
  rw [hC3]
  constructor
  · have hnum : (3 / 2 * (1.64493406684822 : ℝ)) * (0.29093282783965 * 0.99098618388258) *
        1.0000101418 ^ 2 < (3 / 2 * zetaVal 2) * F₃ * u₃ ^ 2 :=
      mul_lt_mul'' (mul_lt_mul'' (by linarith) hf3.1 (by norm_num) (by norm_num))
        (pow_lt_pow_left₀ hu3.1 (by norm_num) two_ne_zero) (by norm_num) (by positivity)
    have hden : u₂ ^ 3 * u₄ ^ 3 < (1.001820322770 : ℝ) ^ 3 * 1.000000072422 ^ 3 :=
      mul_lt_mul'' (pow_lt_pow_left₀ hu2.2 hu2_pos.le (by omega))
        (pow_lt_pow_left₀ hu4.2 hu4_pos.le (by omega)) (by positivity) (by positivity)
    have hdiv : ((3 / 2 * (1.64493406684822 : ℝ)) * (0.29093282783965 * 0.99098618388258) *
        1.0000101418 ^ 2) / ((1.001820322770 : ℝ) ^ 3 * 1.000000072422 ^ 3) <
        (3 / 2 * zetaVal 2) * F₃ * (u₃ ^ 2 / (u₂ ^ 3 * u₄ ^ 3)) := by
      rw [← mul_div_assoc]; exact div_lt_div₀ hnum hden.le (by positivity) (by positivity)
    have hbase : (0.7075209 : ℝ) <
        ((3 / 2 * (1.64493406684822 : ℝ)) * (0.29093282783965 * 0.99098618388258) *
          1.0000101418 ^ 2) / ((1.001820322770 : ℝ) ^ 3 * 1.000000072422 ^ 3) := by norm_num
    exact lt_of_lt_of_le (hbase.trans hdiv) (le_mul_of_one_le_right (by positivity) hR_lo)
  · have hnum : (3 / 2 * zetaVal 2) * F₃ * u₃ ^ 2 <
        (3 / 2 * (1.64493406684823 : ℝ)) * (0.29093282783966 * 0.99098618388259) *
          1.0000101445 ^ 2 :=
      mul_lt_mul'' (mul_lt_mul'' (by linarith) hf3.2 (by positivity) hF3_pos.le)
        (pow_lt_pow_left₀ hu3.2 hu3_pos.le two_ne_zero) (by positivity) (by positivity)
    have hden : (1.001820322769 : ℝ) ^ 3 * 1.000000072421 ^ 3 < u₂ ^ 3 * u₄ ^ 3 :=
      mul_lt_mul'' (pow_lt_pow_left₀ hu2.1 (by norm_num) (by omega))
        (pow_lt_pow_left₀ hu4.1 (by norm_num) (by omega)) (by norm_num) (by norm_num)
    have hdiv : (3 / 2 * zetaVal 2) * F₃ * (u₃ ^ 2 / (u₂ ^ 3 * u₄ ^ 3)) <
        ((3 / 2 * (1.64493406684823 : ℝ)) * (0.29093282783966 * 0.99098618388259) *
          1.0000101445 ^ 2) / ((1.001820322769 : ℝ) ^ 3 * 1.000000072421 ^ 3) := by
      rw [← mul_div_assoc]; exact div_lt_div₀ hnum hden.le (by norm_num) (by norm_num)
    have hmulR := mul_le_mul hdiv.le hR_hi (by linarith [hR_lo]) (by norm_num)
    exact lt_of_le_of_lt hmulR (by norm_num)

/-- Rigorous seven-digit decimal enclosure for $C_4$ (Corollary 1.4):
`0.0944883 < mainAsympConst 4 ∧ mainAsympConst 4 < 0.0944884`. -/
theorem mainAsympConst_four_bounds :
    0.0944883 < mainAsympConst 4 ∧ mainAsympConst 4 < 0.0944884 := by
  let f : ℕ → ℝ := fun p ↦ 1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4
  have hf_summ : Summable (fun p : Nat.Primes ↦ ‖1 - f p‖) := by
    have hs2 : Summable (fun p : Nat.Primes ↦ (17 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
      ((summable_zetaVal (s := 2) (by omega)).comp_injective
        Nat.Primes.coe_nat_injective).mul_left 17
    refine hs2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
    have hdiff : 1 - f p = 6 / (p : ℝ) ^ 2 - 8 / (p : ℝ) ^ 3 + 3 / (p : ℝ) ^ 4 := by
      dsimp only [f]; ring
    rw [hdiff, Real.norm_eq_abs, abs_le]
    have h3_le : 8 / (p : ℝ) ^ 3 ≤ 8 / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hp3 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
      have hp2_sq : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by nlinarith
      nlinarith
    have h4_le : 3 / (p : ℝ) ^ 4 ≤ 3 / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hp3
    have h6 : 6 / (p : ℝ) ^ 2 = 6 * (1 / (p : ℝ) ^ 2) := by ring
    have h8 : 8 / (p : ℝ) ^ 2 = 8 * (1 / (p : ℝ) ^ 2) := by ring
    have h3' : 3 / (p : ℝ) ^ 2 = 3 * (1 / (p : ℝ) ^ 2) := by ring
    have h3nn : 0 ≤ 8 / (p : ℝ) ^ 3 := by positivity
    have h4nn : 0 ≤ 3 / (p : ℝ) ^ 4 := by positivity
    have h1nn : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
    rw [h6] at *; rw [h8] at h3_le; rw [h3'] at h4_le
    constructor <;> linarith
  obtain ⟨hm_res, htail_eq⟩ :=
    tail_euler_ratio_identity (f := f) (r := resFactorFour) hf_summ (a := 6) (b := 8) (c := 18)
      (fun _ ↦ rfl)
  obtain ⟨hR_lo, hR_hi⟩ := tprod_tail_resFactor_bounds (by norm_num) (by norm_num)
    (fun _ hp ↦ resFactorFour_tail_bounds hp) hm_res
  set u₂ := zetaVal 2 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 2)
  set u₃ := zetaVal 3 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 3)
  set u₄ := zetaVal 4 * ∏ p ∈ (101 : ℕ).primesBelow, (1 - 1 / (p : ℝ) ^ 4)
  set F₄ := ∏ p ∈ (101 : ℕ).primesBelow, f p
  set R := ∏' p : TailPrime, resFactorFour p.1
  have hpi : Real.pi ^ 2 / 12 = 1 / 2 * zetaVal 2 := by rw [zetaVal_two]; ring
  have hsplit := (tprod_primes_split_100 hf_summ).2
  have hC4 : mainAsympConst 4 = (1 / 2 * zetaVal 2) * F₄ * (u₃ ^ 8 / (u₂ ^ 6 * u₄ ^ 18)) * R := by
    rw [mainAsympConst_four, hpi, show (∏' p : Nat.Primes,
      (1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4)) =
      ∏' p : Nat.Primes, f p from rfl, hsplit, htail_eq]
    ring
  obtain ⟨hu2, hu3, hu4⟩ := tail_zeta_prod_bounds
  obtain ⟨hz2, _⟩ := zetaVal_two_four_bounds
  obtain ⟨_, _, _, _, hf4⟩ := finite_prime_prod_bounds
  have hu2_pos : 0 < u₂ := by linarith [hu2.1]
  have hu3_pos : 0 < u₃ := by linarith [hu3.1]
  have hu4_pos : 0 < u₄ := by linarith [hu4.1]
  have hF4_pos : 0 < F₄ := lt_trans (by norm_num) hf4.1
  have hz2_pos : 0 < zetaVal 2 := by linarith [hz2.1]
  have hu4_6_lo : (1.00000043452 : ℝ) < u₄ ^ 6 :=
    lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ hu4.1 (by norm_num) (by omega))
  have hu4_6_hi : u₄ ^ 6 < (1.00000043454 : ℝ) :=
    lt_of_lt_of_le (pow_lt_pow_left₀ hu4.2 hu4_pos.le (by omega)) (by norm_num)
  have hu4_18 : u₄ ^ 18 = (u₄ ^ 6) ^ 3 := by ring
  rw [hC4, hu4_18]
  constructor
  · have hnum : (1 / 2 * (1.64493406684822 : ℝ)) * (0.11823370144406 * 0.98225166057315) *
        1.0000101418 ^ 8 < (1 / 2 * zetaVal 2) * F₄ * u₃ ^ 8 :=
      mul_lt_mul'' (mul_lt_mul'' (by linarith) hf4.1 (by norm_num) (by norm_num))
        (pow_lt_pow_left₀ hu3.1 (by norm_num) (by omega)) (by norm_num) (by positivity)
    have hden : u₂ ^ 6 * (u₄ ^ 6) ^ 3 < (1.001820322770 : ℝ) ^ 6 * 1.00000043454 ^ 3 :=
      mul_lt_mul'' (pow_lt_pow_left₀ hu2.2 hu2_pos.le (by omega))
        (pow_lt_pow_left₀ hu4_6_hi (by positivity) (by omega)) (by positivity) (by positivity)
    have hdiv : ((1 / 2 * (1.64493406684822 : ℝ)) * (0.11823370144406 * 0.98225166057315) *
        1.0000101418 ^ 8) / ((1.001820322770 : ℝ) ^ 6 * 1.00000043454 ^ 3) <
        (1 / 2 * zetaVal 2) * F₄ * (u₃ ^ 8 / (u₂ ^ 6 * (u₄ ^ 6) ^ 3)) := by
      rw [← mul_div_assoc]; exact div_lt_div₀ hnum hden.le (by positivity) (by positivity)
    have hbase : (0.0944883 : ℝ) <
        ((1 / 2 * (1.64493406684822 : ℝ)) * (0.11823370144406 * 0.98225166057315) *
          1.0000101418 ^ 8) / ((1.001820322770 : ℝ) ^ 6 * 1.00000043454 ^ 3) := by norm_num
    exact lt_of_lt_of_le (hbase.trans hdiv) (le_mul_of_one_le_right (by positivity) hR_lo)
  · have hnum : (1 / 2 * zetaVal 2) * F₄ * u₃ ^ 8 <
        (1 / 2 * (1.64493406684823 : ℝ)) * (0.11823370144407 * 0.98225166057316) *
          1.0000101445 ^ 8 :=
      mul_lt_mul'' (mul_lt_mul'' (by linarith) hf4.2 (by positivity) hF4_pos.le)
        (pow_lt_pow_left₀ hu3.2 hu3_pos.le (by omega)) (by positivity) (by positivity)
    have hden : (1.001820322769 : ℝ) ^ 6 * 1.00000043452 ^ 3 < u₂ ^ 6 * (u₄ ^ 6) ^ 3 :=
      mul_lt_mul'' (pow_lt_pow_left₀ hu2.1 (by norm_num) (by omega))
        (pow_lt_pow_left₀ hu4_6_lo (by norm_num) (by omega)) (by norm_num) (by norm_num)
    have hdiv : (1 / 2 * zetaVal 2) * F₄ * (u₃ ^ 8 / (u₂ ^ 6 * (u₄ ^ 6) ^ 3)) <
        ((1 / 2 * (1.64493406684823 : ℝ)) * (0.11823370144407 * 0.98225166057316) *
          1.0000101445 ^ 8) / ((1.001820322769 : ℝ) ^ 6 * 1.00000043452 ^ 3) := by
      rw [← mul_div_assoc]; exact div_lt_div₀ hnum hden.le (by norm_num) (by norm_num)
    have hmulR := mul_le_mul hdiv.le hR_hi (by linarith [hR_lo]) (by norm_num)
    exact lt_of_le_of_lt hmulR (by norm_num)

end NumericalEnclosures

end Papers.arxiv_2608_11921
