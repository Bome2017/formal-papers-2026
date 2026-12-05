module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Nine-distance theorem and
   growth of best-approximation denominators", arXiv:2608.01443,
   https://arxiv.org/abs/2608.01443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01443.Defs
public import Papers.arxiv_2608_01443.StrictKissingAndDistances
public import PaperLib.Geometry.SpherePacking.KissingNumber

import PaperLib.Geometry.SpherePacking.DelsarteBound
import PaperLib.Geometry.SpherePacking.DensestLattice
import PaperLib.Geometry.SpherePacking.GegenbauerDelsarte
import PaperLib.Geometry.SpherePacking.KabatyanskiiLevenshtein
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparison of Bounds: Exact Dimensions 8 and 24 and Asymptotic 0.401 Bound

Formalization of Section 6 of Nikita Shulga, *Nine-distance theorem and growth of
best-approximation denominators* (`arXiv:2608.01443`), establishing the sharp strict kissing
bounds in dimensions `8` and `24`, the exact kissing number `196560` in dimension `24`, the
resulting nearest-neighbour distance bounds `g_N ≤ 240` (`d = 8`) and `g_N ≤ 196560` (`d = 24`),
and the literal Kabatiansky–Levenshtein asymptotic `0.401` bound
`g_N ≤ 1 + 2^{0.401 d (1 + o(1))}`.

## Main declarations

- `strictKissingNumber_eight_le`, `numNearestNeighborDists_eight_le`: $\sigma_8^> \le 239$ and
  $g_N(\alpha, \mathcal{L}) \le 240$ in dimension `8`.
- `kissingNumber_twentyFour_eq`, `strictKissingNumber_twentyFour_le`,
  `numNearestNeighborDists_twentyFour_le`: $\sigma_{24} = 196560$, $\sigma_{24}^> \le 196559$, and
  $g_N(\alpha, \mathcal{L}) \le 196560$ in dimension `24`.
- `eventually_strictKissingNumber_le_two_pow`, `exists_tendsto_zero_strictKissingNumber_le`,
  `exists_tendsto_zero_numNearestNeighborDists_le`: asymptotic bound
  $\sigma_d^> \le 2^{0.401 d}$ for large $d$ and uniform $1 + o(1)$ bounds
  $g_N(\alpha, \mathcal{L}) \le 1 + \sigma_d^> \le 1 + 2^{0.401 d (1 + \varepsilon_d)}$.

## Source correspondence

- `9distancesShulga.tex`:
  - Section 6 (`eq:kissing-distance-bound`, lines 1183–1202):
    `strictKissingNumber_eight_le`, `numNearestNeighborDists_eight_le`,
    `kissingNumber_twentyFour_eq`, `strictKissingNumber_twentyFour_le`,
    `numNearestNeighborDists_twentyFour_le`, `eventually_strictKissingNumber_le_two_pow`,
    `exists_tendsto_zero_strictKissingNumber_le`,
    `exists_tendsto_zero_numNearestNeighborDists_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01443

open Filter Metric Module Set Submodule
open scoped InnerProductSpace

section DelsarteEquality

private theorem traceFreePoly_eval_eq (d k : ℕ) (t : ℝ) :
    (EuclideanGeometry.traceFreePoly d k).eval t =
      ∑ r ∈ Finset.range (k / 2 + 1),
        EuclideanGeometry.traceFreeCoeff d k r * ((Nat.factorial k : ℝ) /
          ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ)) *
          t ^ (k - 2 * r) := by
  rw [EuclideanGeometry.traceFreePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : 2 * r ≤ (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have := Finset.mem_range.mp hr
    omega
  have hmul := EuclideanGeometry.mul_card_partialMatchings r (Finset.univ : Finset (Fin k)) hr_le
  rw [Finset.card_univ, Fintype.card_fin] at hmul
  have hmul_r : ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) *
      ((EuclideanGeometry.partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) =
      (Nat.factorial k : ℝ) := by
    exact_mod_cast hmul
  have hcard :
      ((EuclideanGeometry.partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ) =
        (Nat.factorial k : ℝ) /
          ((2 ^ r * Nat.factorial r * Nat.factorial (k - 2 * r) : ℕ) : ℝ) :=
    eq_div_of_mul_eq (by positivity) (by linarith)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hcard]

private theorem delsarte_equality_elimination {d m : ℕ} (hd : 2 ≤ d)
    (c : Fin (m + 1) → ℝ) (hc0 : 0 < c 0) (hc : ∀ k, 0 ≤ c k)
    (f : ℝ → ℝ) (hf_eq : ∀ t : ℝ, ∑ k : Fin (m + 1), c k *
      (EuclideanGeometry.normalizedTraceFreePoly d k.val).eval t = f t)
    (hf_le : ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2), f t ≤ 0)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hnorm : ∀ u ∈ F, ‖u‖ = 1)
    (hinner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 2)
    (hcard_eq : (F.card : ℝ) = f 1 / c 0) :
    (∀ k : Fin (m + 1), k ≠ 0 → 0 < c k →
      ∑ u ∈ F, ∑ v ∈ F,
        (EuclideanGeometry.normalizedTraceFreePoly d k.val).eval ⟪u, v⟫_ℝ = 0) ∧
    (∀ u ∈ F, ∀ v ∈ F, u ≠ v → f ⟪u, v⟫_ℝ = 0) := by
  let S : Fin (m + 1) → ℝ := fun k ↦
    ∑ u ∈ F, ∑ v ∈ F, (EuclideanGeometry.normalizedTraceFreePoly d k.val).eval ⟪u, v⟫_ℝ
  have hS_nn : ∀ k : Fin (m + 1), 0 ≤ S k := fun k ↦ by
    have h := EuclideanGeometry.sum_normalizedTraceFreePoly_nonneg hd k.val F (fun _ ↦ 1) id hnorm
    simpa [S] using h
  have hS0 : S 0 = (F.card : ℝ) ^ 2 := by
    have h0 : ∀ t : ℝ, (EuclideanGeometry.normalizedTraceFreePoly d 0).eval t = 1 := fun t ↦ by
      simp [EuclideanGeometry.normalizedTraceFreePoly_def, EuclideanGeometry.traceFreePoly_def]
    simp [S, h0, sq]
  have hsum_eq : ∑ k : Fin (m + 1), c k * S k = ∑ u ∈ F, ∑ v ∈ F, f ⟪u, v⟫_ℝ := by
    simp_rw [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ hf_eq ⟪u, v⟫_ℝ
  have hLHS : ∑ k : Fin (m + 1), c k * S k =
      c 0 * (F.card : ℝ) ^ 2 + ∑ k ∈ Finset.univ.erase 0, c k * S k := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ c k * S k) (Finset.mem_univ 0), hS0]
  have hRHS_pt : ∀ u ∈ F, ∑ v ∈ F, f ⟪u, v⟫_ℝ = f 1 + ∑ v ∈ F.erase u, f ⟪u, v⟫_ℝ :=
    fun u hu ↦ by
      rw [← Finset.add_sum_erase F (fun v ↦ f ⟪u, v⟫_ℝ) hu,
        show ⟪u, u⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hnorm u hu, one_pow]]
  have hRHS : ∑ u ∈ F, ∑ v ∈ F, f ⟪u, v⟫_ℝ =
      (F.card : ℝ) * f 1 + ∑ u ∈ F, ∑ v ∈ F.erase u, f ⟪u, v⟫_ℝ := by
    rw [Finset.sum_congr rfl hRHS_pt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hdiag : c 0 * (F.card : ℝ) ^ 2 = (F.card : ℝ) * f 1 := by
    rw [hcard_eq]
    field_simp [hc0.ne']
  have hrem_eq : ∑ k ∈ Finset.univ.erase 0, c k * S k =
      ∑ u ∈ F, ∑ v ∈ F.erase u, f ⟪u, v⟫_ℝ := by
    linarith
  have hterm_nn : ∀ k ∈ Finset.univ.erase 0, 0 ≤ c k * S k := fun k _ ↦
    mul_nonneg (hc k) (hS_nn k)
  have hoff_le : ∀ u ∈ F, ∀ v ∈ F.erase u, f ⟪u, v⟫_ℝ ≤ 0 := fun u hu v hv ↦ by
    have hvF := Finset.mem_of_mem_erase hv
    have habs := abs_real_inner_le_norm u v
    rw [hnorm u hu, hnorm v hvF, mul_one] at habs
    exact hf_le ⟪u, v⟫_ℝ ⟨(abs_le.mp habs).1, hinner u hu v hvF (Finset.mem_erase.mp hv).1.symm⟩
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase 0, c k * S k := Finset.sum_nonneg hterm_nn
  have hsum_np : ∑ u ∈ F, ∑ v ∈ F.erase u, f ⟪u, v⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun u hu ↦ Finset.sum_nonpos fun v hv ↦ hoff_le u hu v hv
  have hLHS_zero : ∑ k ∈ Finset.univ.erase 0, c k * S k = 0 := by linarith
  have hRHS_zero : ∑ u ∈ F, ∑ v ∈ F.erase u, f ⟪u, v⟫_ℝ = 0 := by linarith
  constructor
  · intro k hk0 hck
    have hckS : c k * S k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hLHS_zero k
        (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩)
    exact (mul_eq_zero.mp hckS).resolve_left hck.ne'
  · intro u hu v hv huv
    have hneg_zero : ∑ x ∈ F, (-∑ y ∈ F.erase x, f ⟪x, y⟫_ℝ) = 0 := by
      simp [Finset.sum_neg_distrib, hRHS_zero]
    have hneg_u : -∑ y ∈ F.erase u, f ⟪u, y⟫_ℝ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
        neg_nonneg.mpr (Finset.sum_nonpos fun y hy ↦ hoff_le x hx y hy)).mp hneg_zero u hu
    have hneg_uv : ∑ y ∈ F.erase u, (-f ⟪u, y⟫_ℝ) = 0 := by
      simpa [Finset.sum_neg_distrib] using hneg_u
    have hneg_val := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
      neg_nonneg.mpr (hoff_le u hu y hy)).mp hneg_uv v (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
    linarith

end DelsarteEquality

section DimensionEight

private noncomputable def c8 : Fin 7 → ℝ :=
  ![3 / 320, 3 / 40, 15 / 64, 39 / 80, 399 / 640, 9 / 16, 33 / 128]

private noncomputable def f8 (t : ℝ) : ℝ :=
  (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 * (t - 1 / 2)

private lemma c8_pos (k : Fin 7) : 0 < c8 k := by
  fin_cases k <;> norm_num [c8]

private lemma f8_eq_sum (t : ℝ) :
    ∑ k : Fin 7, c8 k * (EuclideanGeometry.normalizedTraceFreePoly 8 k.val).eval t = f8 t := by
  rw [Fin.sum_univ_seven]
  simp only [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul,
    Polynomial.eval_C, traceFreePoly_eval_eq, EuclideanGeometry.traceFreeCoeff_def, c8, f8]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma f8_nonpos {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (1 / 2)) : f8 t ≤ 0 := by
  dsimp only [f8]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)) (sq_nonneg _))
    (by linarith [ht.2])

/-- In dimension `8`, every `240`-point unit spherical code with pairwise inner products `≤ 1 / 2`
realizes inner product `1 / 2` on some pair, hence `strictKissingNumber 8 ≤ 239` (§6). -/
theorem strictKissingNumber_eight_le : strictKissingNumber 8 ≤ 239 := by
  by_contra! hgt
  obtain ⟨C, hC_fin, hC_card, hC⟩ := exists_isStrictSphericalCode_ncard_eq_strictKissingNumber 8
  rw [isStrictSphericalCode_iff] at hC
  let F : Finset (EuclideanSpace ℝ (Fin 8)) := hC_fin.toFinset
  have hF_norm : ∀ u ∈ F, ‖u‖ = 1 := fun u hu ↦ hC.1 u (hC_fin.mem_toFinset.mp hu)
  have hF_lt : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ < 1 / 2 := fun u hu v hv huv ↦
    hC.2 (hC_fin.mem_toFinset.mp hu) (hC_fin.mem_toFinset.mp hv) huv
  have hF_le_inner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 2 := fun u hu v hv huv ↦
    (hF_lt u hu v hv huv).le
  have hF_le_card : F.card ≤ 240 := by
    have hbd := EuclideanGeometry.card_le_of_delsarte_poly (d := 8) (m := 6) (by norm_num) c8
      (c8_pos 0) (fun k ↦ (c8_pos k).le) f8 f8_eq_sum (fun _ ht ↦ f8_nonpos ht)
      F hF_norm hF_le_inner
    have hval : f8 1 / c8 0 = 240 := by norm_num [f8, c8]
    rw [hval] at hbd
    exact_mod_cast hbd
  have hF_ge_card : 240 ≤ F.card := by
    have hcard : F.card = strictKissingNumber 8 := by
      rw [← Set.ncard_coe_finset, hC_fin.coe_toFinset, hC_card]
    omega
  have hF_eq : F.card = 240 := le_antisymm hF_le_card hF_ge_card
  have hF_real : (F.card : ℝ) = f8 1 / c8 0 := by
    rw [hF_eq]
    norm_num [f8, c8]
  have hf_zero := (delsarte_equality_elimination (by norm_num : 2 ≤ 8) c8 (c8_pos 0)
    (fun k ↦ (c8_pos k).le) f8 f8_eq_sum (fun _ ht ↦ f8_nonpos ht)
    F hF_norm hF_le_inner hF_real).2
  have hF_nonpos : (F : Set (EuclideanSpace ℝ (Fin 8))).Pairwise fun u v ↦ ⟪u, v⟫_ℝ ≤ 0 := by
    intro u hu v hv huv
    have hfz := hf_zero u hu v hv huv
    have hlt := hF_lt u hu v hv huv
    dsimp only [f8] at hfz
    have hne : ⟪u, v⟫_ℝ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hprod0 : (⟪u, v⟫_ℝ + 1) * (⟪u, v⟫_ℝ + 1 / 2) ^ 2 * ⟪u, v⟫_ℝ ^ 2 = 0 :=
      (mul_eq_zero.mp hfz).resolve_right hne
    rcases mul_eq_zero.mp hprod0 with h12 | h0
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · linarith
      · have hsq : ⟪u, v⟫_ℝ + 1 / 2 = 0 := sq_eq_zero_iff.mp h2
        linarith
    · have hsq : ⟪u, v⟫_ℝ = 0 := sq_eq_zero_iff.mp h0
      linarith
  have hrankin := EuclideanGeometry.spherical_code_ncard_le_two_mul_of_inner_nonpos
    (by decide : 2 ≤ 8) F.finite_toSet hF_norm hF_nonpos
  rw [Set.ncard_coe_finset, hF_eq] at hrankin
  omega

/-- In dimension `8`, any full-rank lattice and target point have at most `240` distinct
nearest-neighbour distances `g_N(α, L) ≤ 240` (§6, `9distancesShulga.tex:1187–1188`). -/
theorem numNearestNeighborDists_eight_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 8)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N : ℕ} (hN : 2 ≤ N) :
    numNearestNeighborDists L α N ≤ 240 := by
  have h := numNearestNeighborDists_le_strictKissingNumber_add_one (by omega) L α hN
  rw [hdim] at h
  exact h.trans (Nat.add_le_add_right strictKissingNumber_eight_le 1)

end DimensionEight

section DimensionTwentyFour

private lemma normTF24_0 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 0).eval t = 1 := by
  simp [EuclideanGeometry.normalizedTraceFreePoly_def, EuclideanGeometry.traceFreePoly_def]

private lemma normTF24_1 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 1).eval t = t := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]

private lemma normTF24_2 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 2).eval t = 24 / 23 * t ^ 2 - 1 / 23 := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma normTF24_3 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 3).eval t =
      26 / 23 * t ^ 3 - 3 / 23 * t := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma normTF24_4 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 4).eval t =
      728 / 575 * t ^ 4 - 156 / 575 * t ^ 2 + 3 / 575 := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma normTF24_5 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 5).eval t =
      168 / 115 * t ^ 5 - 56 / 115 * t ^ 3 + 3 / 115 * t := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma normTF24_6 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 6).eval t =
      1792 / 1035 * t ^ 6 - 56 / 69 * t ^ 4 + 28 / 345 * t ^ 2 - 1 / 1035 := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma normTF24_7 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 7).eval t =
      2176 / 1035 * t ^ 7 - 448 / 345 * t ^ 5 + 14 / 69 * t ^ 3 - 7 / 1035 * t := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma normTF24_8 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 8).eval t =
      8704 / 3335 * t ^ 8 - 60928 / 30015 * t ^ 6 + 896 / 2001 * t ^ 4 -
        56 / 2001 * t ^ 2 + 7 / 30015 := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma normTF24_9 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 9).eval t =
      165376 / 50025 * t ^ 9 - 52224 / 16675 * t ^ 7 + 15232 / 16675 * t ^ 5 -
        896 / 10005 * t ^ 3 + 7 / 3335 * t := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private lemma normTF24_10 (t : ℝ) :
    (EuclideanGeometry.normalizedTraceFreePoly 24 10).eval t =
      1323008 / 310155 * t ^ 10 - 496128 / 103385 * t ^ 8 + 182784 / 103385 * t ^ 6 -
        15232 / 62031 * t ^ 4 + 224 / 20677 * t ^ 2 - 7 / 103385 := by
  rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    traceFreePoly_eval_eq, traceFreePoly_eval_eq]
  simp only [EuclideanGeometry.traceFreeCoeff_def]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring

private noncomputable def c24 : Fin 11 → ℝ :=
  ![15 / 1490944, 45 / 186368, 3795 / 1949696, 10005 / 905216, 3983025 / 101384192,
    56235 / 487424, 2040905 / 8716288, 270135 / 661504, 16675 / 34816,
    150075 / 330752, 310155 / 1323008]

private noncomputable def f24 (t : ℝ) : ℝ :=
  (t + 1) * (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 * (t - 1 / 2)

private lemma c24_pos (k : Fin 11) : 0 < c24 k := by
  fin_cases k <;> norm_num [c24]

private lemma f24_eq_sum (t : ℝ) :
    ∑ k : Fin 11, c24 k * (EuclideanGeometry.normalizedTraceFreePoly 24 k.val).eval t =
      f24 t := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.isValue]
  norm_num [c24, f24, normTF24_0, normTF24_1, normTF24_2, normTF24_3, normTF24_4,
    normTF24_5, normTF24_6, normTF24_7, normTF24_8, normTF24_9, normTF24_10]
  ring

private lemma f24_nonpos {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (1 / 2)) : f24 t ≤ 0 := by
  dsimp only [f24]
  have h1 : 0 ≤ (t + 1) * (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith [ht.2])

/-- **Exact Kissing Number in Dimension 24**: `EuclideanGeometry.kissingNumber 24 = 196560`,
proved from the degree-10 Delsarte polynomial upper bound and the `196560` minimal vectors of
`TauCeti.euclideanLeechLattice`. -/
theorem kissingNumber_twentyFour_eq : EuclideanGeometry.kissingNumber 24 = 196560 := by
  refine le_antisymm ?_ ?_
  · refine EuclideanGeometry.kissingNumber_le_of_unitSphere fun F hnorm hinner ↦ ?_
    have hbd := EuclideanGeometry.card_le_of_delsarte_poly (d := 24) (m := 10) (by norm_num) c24
      (c24_pos 0) (fun k ↦ (c24_pos k).le) f24 f24_eq_sum (fun _ ht ↦ f24_nonpos ht)
      F hnorm hinner
    have hval : f24 1 / c24 0 = 196560 := by norm_num [f24, c24]
    rw [hval] at hbd
    exact_mod_cast hbd
  · have hkiss := TauCeti.isKissingConfiguration_contactNeighbors_euclideanLeechLattice
    have hdeg := TauCeti.contactDegree_euclideanLeechLattice_zero
    rw [EuclideanGeometry.contactDegree_def] at hdeg
    exact hdeg ▸ hkiss.ncard_le_kissingNumber

private noncomputable def aQ24 : Fin 6 → ℝ :=
  ![11 / 3328, 29 / 728, 391 / 1792, 851 / 1248, 1725 / 1456, 115 / 168]

private noncomputable def Q24 (t : ℝ) : ℝ :=
  (t + 1) * (t + 1 / 2) * (t + 1 / 4) * t * (t - 1 / 4)

private lemma Q24_eq_sum (t : ℝ) :
    ∑ k : Fin 6, aQ24 k * (EuclideanGeometry.normalizedTraceFreePoly 24 k.val).eval t =
      Q24 t := by
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.isValue]
  norm_num [aQ24, Q24, normTF24_0, normTF24_1, normTF24_2, normTF24_3, normTF24_4, normTF24_5]
  ring

/-- In dimension `24`, every `196560`-point unit spherical code with pairwise inner products
`≤ 1 / 2` realizes inner product `1 / 2` on some pair, hence `strictKissingNumber 24 ≤ 196559`
(§6). -/
theorem strictKissingNumber_twentyFour_le : strictKissingNumber 24 ≤ 196559 := by
  by_contra! hgt
  obtain ⟨C, hC_fin, hC_card, hC⟩ := exists_isStrictSphericalCode_ncard_eq_strictKissingNumber 24
  rw [isStrictSphericalCode_iff] at hC
  let F : Finset (EuclideanSpace ℝ (Fin 24)) := hC_fin.toFinset
  have hF_norm : ∀ u ∈ F, ‖u‖ = 1 := fun u hu ↦ hC.1 u (hC_fin.mem_toFinset.mp hu)
  have hF_lt : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ < 1 / 2 := fun u hu v hv huv ↦
    hC.2 (hC_fin.mem_toFinset.mp hu) (hC_fin.mem_toFinset.mp hv) huv
  have hF_le_inner : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ⟪u, v⟫_ℝ ≤ 1 / 2 := fun u hu v hv huv ↦
    (hF_lt u hu v hv huv).le
  have hF_card_eq_strict : F.card = strictKissingNumber 24 := by
    rw [← Set.ncard_coe_finset, hC_fin.coe_toFinset, hC_card]
  have hle_kiss : strictKissingNumber 24 ≤ 196560 :=
    kissingNumber_twentyFour_eq ▸ strictKissingNumber_le_kissingNumber 24
  have hF_eq : F.card = 196560 := by omega
  have hF_real : (F.card : ℝ) = f24 1 / c24 0 := by
    rw [hF_eq]
    norm_num [f24, c24]
  obtain ⟨hS_zero, hf_zero⟩ := delsarte_equality_elimination (by norm_num : 2 ≤ 24) c24
    (c24_pos 0) (fun k ↦ (c24_pos k).le) f24 f24_eq_sum (fun _ ht ↦ f24_nonpos ht)
    F hF_norm hF_le_inner hF_real
  have hQ_off : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Q24 ⟪u, v⟫_ℝ = 0 := fun u hu v hv huv ↦ by
    have hfz := hf_zero u hu v hv huv
    have hlt := hF_lt u hu v hv huv
    have hid : (⟪u, v⟫_ℝ + 1) * f24 ⟪u, v⟫_ℝ = Q24 ⟪u, v⟫_ℝ ^ 2 * (⟪u, v⟫_ℝ - 1 / 2) := by
      dsimp only [f24, Q24]
      ring
    rw [hfz, mul_zero] at hid
    have hsq0 : Q24 ⟪u, v⟫_ℝ ^ 2 = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_right (sub_ne_zero.mpr hlt.ne)
    exact sq_eq_zero_iff.mp hsq0
  have hsum_Q_diag : ∑ u ∈ F, ∑ v ∈ F, Q24 ⟪u, v⟫_ℝ = (F.card : ℝ) * Q24 1 := by
    have hpt : ∀ u ∈ F, ∑ v ∈ F, Q24 ⟪u, v⟫_ℝ = Q24 1 := fun u hu ↦ by
      rw [← Finset.add_sum_erase F (fun v ↦ Q24 ⟪u, v⟫_ℝ) hu,
        show ⟪u, u⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hF_norm u hu, one_pow]]
      have hoff : ∑ v ∈ F.erase u, Q24 ⟪u, v⟫_ℝ = 0 := Finset.sum_eq_zero fun v hv ↦
        hQ_off u hu v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm
      rw [hoff, add_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hsum_Q_poly : ∑ u ∈ F, ∑ v ∈ F, Q24 ⟪u, v⟫_ℝ = aQ24 0 * (F.card : ℝ) ^ 2 := by
    have hexp : ∑ u ∈ F, ∑ v ∈ F, Q24 ⟪u, v⟫_ℝ =
        ∑ k : Fin 6, aQ24 k *
          ∑ u ∈ F, ∑ v ∈ F,
            (EuclideanGeometry.normalizedTraceFreePoly 24 k.val).eval ⟪u, v⟫_ℝ := by
      calc ∑ u ∈ F, ∑ v ∈ F, Q24 ⟪u, v⟫_ℝ
          = ∑ u ∈ F, ∑ v ∈ F, ∑ k : Fin 6,
              aQ24 k * (EuclideanGeometry.normalizedTraceFreePoly 24 k.val).eval ⟪u, v⟫_ℝ :=
            Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun v _ ↦ (Q24_eq_sum ⟪u, v⟫_ℝ).symm
        _ = ∑ u ∈ F, ∑ k : Fin 6, ∑ v ∈ F,
              aQ24 k * (EuclideanGeometry.normalizedTraceFreePoly 24 k.val).eval ⟪u, v⟫_ℝ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin 6, ∑ u ∈ F, ∑ v ∈ F,
              aQ24 k * (EuclideanGeometry.normalizedTraceFreePoly 24 k.val).eval ⟪u, v⟫_ℝ :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [Finset.mul_sum]
    rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    have h0 : ∀ t : ℝ, (EuclideanGeometry.normalizedTraceFreePoly 24 0).eval t = 1 := fun t ↦ by
      simp [EuclideanGeometry.normalizedTraceFreePoly_def, EuclideanGeometry.traceFreePoly_def]
    have hk0 : aQ24 0 *
        ∑ u ∈ F, ∑ v ∈ F, (EuclideanGeometry.normalizedTraceFreePoly 24 0).eval ⟪u, v⟫_ℝ =
        aQ24 0 * (F.card : ℝ) ^ 2 := by
      simp [h0, sq]
    have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin 6), aQ24 k *
        ∑ u ∈ F, ∑ v ∈ F,
          (EuclideanGeometry.normalizedTraceFreePoly 24 k.val).eval ⟪u, v⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
        let k' : Fin 11 := ⟨k.val, by omega⟩
        have hk'_ne : k' ≠ 0 := fun h ↦
          hk_ne (Fin.ext (by simpa [k'] using congrArg Fin.val h))
        rw [hS_zero k' hk'_ne (c24_pos k'), mul_zero]
    simp only [Fin.val_zero]
    rw [hk0, hrest, add_zero]
  have hcontr : aQ24 0 * (F.card : ℝ) ^ 2 = (F.card : ℝ) * Q24 1 :=
    hsum_Q_poly.symm.trans hsum_Q_diag
  rw [hF_eq] at hcontr
  norm_num [aQ24, Q24] at hcontr

/-- In dimension `24`, any full-rank lattice and target point have at most `196560` distinct
nearest-neighbour distances `g_N(α, L) ≤ 196560` (§6, `9distancesShulga.tex:1192–1193`). -/
theorem numNearestNeighborDists_twentyFour_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 24)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N : ℕ} (hN : 2 ≤ N) :
    numNearestNeighborDists L α N ≤ 196560 := by
  have h := numNearestNeighborDists_le_strictKissingNumber_add_one (by omega) L α hN
  rw [hdim] at h
  exact h.trans (Nat.add_le_add_right strictKissingNumber_twentyFour_le 1)

end DimensionTwentyFour

section KabatianskyLevenshteinSharp

private lemma half_mul_log_twelve_div_eleven_le_sharp :
    (1 / 2 : ℝ) * Real.log (12 / 11 : ℝ) ≤ (0.062766 : ℝ) * Real.log 2 := by
  have hlog_inv : Real.log (12 / 11 : ℝ) = -Real.log (1 - (1 / 12 : ℝ)) := by
    rw [show (12 / 11 : ℝ) = (1 - (1 / 12 : ℝ))⁻¹ by norm_num, Real.log_inv]
  have habs := Real.abs_log_sub_add_sum_range_le (x := (1 / 12 : ℝ)) (by norm_num) 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at habs
  have hlo := (abs_le.mp habs).1
  norm_num at hlo
  rw [hlog_inv]
  linarith [Real.log_two_gt_d9]

private lemma five_elevenths_lt_largestRoot_of_large {n : ℕ} (hn : 3 * 10 ^ 10 ≤ n) :
    (5 / 11 : ℝ) < Polynomial.sphericalGegenbauerLargestRoot n ((10 * n) / 163) := by
  set k : ℕ := (10 * n) / 163
  set m : ℕ := 50000
  have hkm : m + 2 ≤ k := by dsimp [k, m]; omega
  have hk1 : 1 ≤ k := by omega
  let v : Fin k → ℝ := fun i ↦ if k - m ≤ i.1 then 1 else 0
  have hv_sq : ∑ i : Fin k, v i ^ 2 = (m : ℝ) := by
    have hsq : ∀ i : Fin k, v i ^ 2 = if k - m ≤ i.1 then 1 else 0 := fun i ↦ by
      dsimp [v]; split_ifs <;> norm_num
    simp_rw [hsq]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter (fun i : Fin k ↦ k - m ≤ i.1)).image Fin.val =
        Finset.Ico (k - m) k := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨x, hx, hxa⟩ ↦ ⟨hxa ▸ hx, hxa ▸ x.2⟩, fun ha ↦ ⟨⟨a, ha.2⟩, ha.1, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico,
      show k - (k - m) = m by omega]
  have hb_lo : ∀ j : ℕ, k - m ≤ j → j < k - 1 →
      (22728 / 100000 : ℝ) ≤ Polynomial.sphericalGegenbauerRecB n (j + 1) :=
    fun j hj_lo _ ↦ by
      rw [Polynomial.sphericalGegenbauerRecB_of_pos n (by omega),
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22728 / 100000)]
      apply Real.sqrt_le_sqrt
      set x : ℝ := ((j + 1 : ℕ) : ℝ)
      set x₀ : ℝ := (10 / 163 : ℝ) * (n : ℝ) - 50000
      have hnR : (3 * 10 ^ 10 : ℝ) ≤ n := by exact_mod_cast hn
      have hx0_pos : 0 < x₀ := by dsimp [x₀]; linarith
      have hx_ge : x₀ ≤ x := by
        have hnat : 10 * n ≤ 163 * (j + 1 + 50000) := by dsimp [k, m] at hj_lo ⊢; omega
        have hreal : 10 * (n : ℝ) ≤ 163 * ((j : ℝ) + 1 + 50000) := by exact_mod_cast hnat
        dsimp only [x, x₀]; push_cast; linarith
      have hden_x : 0 < (2 * x + (n : ℝ) - 4) * (2 * x + (n : ℝ) - 2) :=
        mul_pos (by linarith) (by linarith)
      have hden_x0 : 0 < (2 * x₀ + (n : ℝ) - 4) * (2 * x₀ + (n : ℝ) - 2) :=
        mul_pos (by linarith) (by linarith)
      have hmono :
          x₀ * (x₀ + (n : ℝ) - 3) / ((2 * x₀ + (n : ℝ) - 4) * (2 * x₀ + (n : ℝ) - 2)) ≤
            x * (x + (n : ℝ) - 3) / ((2 * x + (n : ℝ) - 4) * (2 * x + (n : ℝ) - 2)) := by
        rw [div_le_div_iff₀ hden_x0 hden_x]
        have hdiff : x * (x + (n : ℝ) - 3) * ((2 * x₀ + (n : ℝ) - 4) * (2 * x₀ + (n : ℝ) - 2)) -
            x₀ * (x₀ + (n : ℝ) - 3) * ((2 * x + (n : ℝ) - 4) * (2 * x + (n : ℝ) - 2)) =
            ((n : ℝ) - 4) * ((n : ℝ) - 2) * (x - x₀) * (x + x₀ + (n : ℝ) - 3) := by ring
        have hnn : 0 ≤ ((n : ℝ) - 4) * ((n : ℝ) - 2) * (x - x₀) * (x + x₀ + (n : ℝ) - 3) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
            (by linarith)
        linarith
      refine le_trans ((le_div_iff₀ hden_x0).mpr ?_) hmono
      set t : ℝ := (n : ℝ) - 3 * 10 ^ 10
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have hquad : x₀ * (x₀ + (n : ℝ) - 3) -
          (22728 / 100000 : ℝ) ^ 2 * ((2 * x₀ + (n : ℝ) - 4) * (2 * x₀ + (n : ℝ) - 2)) =
          (13370591 / 4151406250000 : ℝ) * t ^ 2 +
            (308674363088372847 / 2075703125000 : ℝ) * t +
            (810867264981673579124960111 / 518925781250 : ℝ) := by dsimp [x₀, t]; ring
      linarith [show (0 : ℝ) ≤ (13370591 / 4151406250000 : ℝ) * t ^ 2 +
        (308674363088372847 / 2075703125000 : ℝ) * t +
        (810867264981673579124960111 / 518925781250 : ℝ) by positivity]
  have hnum_lo : 2 * ((m - 1 : ℕ) : ℝ) * (22728 / 100000 : ℝ) ≤
      2 * ∑ j : Fin (k - 1),
        Polynomial.sphericalGegenbauerRecB n (j.1 + 1) * v ⟨j.1, by omega⟩ *
          v ⟨j.1 + 1, by omega⟩ := by
    let S := Finset.univ.filter (fun j : Fin (k - 1) ↦ k - m ≤ j.1)
    have hnonneg : ∀ j ∈ Finset.univ, j ∉ S →
        0 ≤ Polynomial.sphericalGegenbauerRecB n (j.1 + 1) * v ⟨j.1, by omega⟩ *
          v ⟨j.1 + 1, by omega⟩ :=
      fun j _ _ ↦ by
        have hb :=
          (Polynomial.sphericalGegenbauerRecB_pos (by omega : 3 ≤ n) (j := j.1 + 1) (by omega)).le
        have hv1 : 0 ≤ v ⟨j.1, by omega⟩ := by dsimp [v]; split_ifs <;> norm_num
        have hv2 : 0 ≤ v ⟨j.1 + 1, by omega⟩ := by dsimp [v]; split_ifs <;> norm_num
        positivity
    have hcard_S : S.card = m - 1 := by
      have hbij : S.image Fin.val = Finset.Ico (k - m) (k - 1) := by
        ext a
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨x, hx, hxa⟩ ↦ ⟨hxa ▸ hx, hxa ▸ x.2⟩, fun ha ↦ ⟨⟨a, ha.2⟩, ha.1, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
      omega
    have hS : ((m - 1 : ℕ) : ℝ) * (22728 / 100000 : ℝ) ≤
        ∑ j ∈ S, Polynomial.sphericalGegenbauerRecB n (j.1 + 1) * v ⟨j.1, by omega⟩ *
          v ⟨j.1 + 1, by omega⟩ := by
      rw [← hcard_S, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : k - m ≤ j.1 := (Finset.mem_filter.mp hj).2
      have hj2 : k - m ≤ j.1 + 1 := by omega
      have hvj : v ⟨j.1, by omega⟩ = 1 := by dsimp only [v]; split_ifs; rfl
      have hvj1 : v ⟨j.1 + 1, by omega⟩ = 1 := by dsimp only [v]; split_ifs; rfl
      rw [hvj, hvj1, mul_one, mul_one]
      exact hb_lo j.1 hj1 j.2
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) hnonneg]
  have hray := Polynomial.rayleigh_le_sphericalGegenbauerLargestRoot (by omega : 3 ≤ n) hk1 v
    (by rw [hv_sq]; dsimp [m]; norm_num)
  rw [hv_sq] at hray
  have hstrict : (5 / 11 : ℝ) < 2 * ((m - 1 : ℕ) : ℝ) * (22728 / 100000 : ℝ) / (m : ℝ) := by
    dsimp [m]; norm_num
  exact hstrict.trans_le
    ((div_le_div_of_nonneg_right hnum_lo (by dsimp [m]; norm_num)).trans hray)

private lemma log_kl_entropy_bound :
    Real.log (173 / 163 : ℝ) + (10 / 163 : ℝ) * Real.log (173 / 10 : ℝ) ≤
      (0.33822 : ℝ) * Real.log 2 := by
  have h1 : Real.log (173 / 163 : ℝ) ≤ 0.059543 := by
    have heq : (173 / 163 : ℝ) = 1 - (-10 / 163 : ℝ) := by norm_num
    have habs := Real.abs_log_sub_add_sum_range_le (x := (-10 / 163 : ℝ)) (by norm_num) 4
    rw [← heq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at habs
    have hhi := (abs_le.mp habs).2
    norm_num at hhi
    linarith
  have h2 : Real.log (173 / 160 : ℝ) ≤ 0.078123 := by
    have heq : (173 / 160 : ℝ) = 1 - (-13 / 160 : ℝ) := by norm_num
    have habs := Real.abs_log_sub_add_sum_range_le (x := (-13 / 160 : ℝ)) (by norm_num) 4
    rw [← heq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at habs
    have hhi := (abs_le.mp habs).2
    norm_num at hhi
    linarith
  have h173 : Real.log (173 / 10 : ℝ) = 4 * Real.log 2 + Real.log (173 / 160 : ℝ) := by
    rw [show (173 / 10 : ℝ) = (2 : ℝ) ^ 4 * (173 / 160 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    rfl
  rw [h173]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma eventually_sphericalCodeMaxCard_five_elevenths_le_sharp :
    ∀ᶠ n : ℕ in Filter.atTop,
      (EuclideanGeometry.sphericalCodeMaxCard n (5 / 11) : ℝ) ≤
        (2 : ℝ) ^ ((0.338221 : ℝ) * (n : ℝ)) := by
  refine Filter.eventually_atTop.mpr ⟨3 * 10 ^ 10, fun n hn ↦ ?_⟩
  obtain ⟨C_set, hfin, hcard, hcode⟩ :=
    EuclideanGeometry.exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard n
      (by norm_num : (5 / 11 : ℝ) < 1)
  rw [← hcard]
  set k : ℕ := (10 * n) / 163
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hroot_hi : Polynomial.sphericalGegenbauerLargestRoot n (k + 1) ≤ 2 / 3 := by
    have h := Polynomial.sphericalGegenbauerLargestRoot_le_two_mul_max (by omega : 3 ≤ n)
      (k := k + 1) (by omega) (M := 1 / 3) (by norm_num) fun j _ hjk ↦
        Polynomial.sphericalGegenbauerRecB_le_one_third (by omega) (by dsimp [k] at hjk; omega)
    linarith
  have hkl :=
    EuclideanGeometry.kabatyanskii_levenshtein_ncard_le_of_root_bounds (by omega : 4 ≤ n)
      hk1 (five_elevenths_lt_largestRoot_of_large hn).le hroot_hi hfin hcode.1 hcode.2
  set ρ : ℝ := 10 / 163
  have hρ_pos : 0 < ρ := by dsimp [ρ]; norm_num
  have h1ρ_pos : 0 < 1 + ρ := by dsimp [ρ]; norm_num
  have hbinom : ((n + k).choose (k + 1) : ℝ) * ρ ^ (k + 1) ≤ (1 + ρ) ^ (n + k) := by
    rw [add_comm 1 ρ, add_pow ρ 1 (n + k)]
    rw [← show ρ ^ (k + 1) * (1 : ℝ) ^ (n + k - (k + 1)) * ((n + k).choose (k + 1) : ℝ) =
      ((n + k).choose (k + 1) : ℝ) * ρ ^ (k + 1) by rw [one_pow]; ring]
    exact Finset.single_le_sum
      (f := fun m ↦ ρ ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  have hchoose_le : 6 * ((n + k).choose (k + 1) : ℝ) ≤
      (6 / ρ) * ((1 + ρ) ^ n * ((1 + ρ) / ρ) ^ k) :=
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hρ_pos (k + 1))).mpr hbinom)
      (by norm_num)).trans_eq (by
        rw [pow_add (1 + ρ) n k, pow_succ ρ k, div_pow (1 + ρ) ρ k]
        field_simp [hρ_pos.ne', (pow_pos hρ_pos k).ne'])
  have hk_le : (k : ℝ) ≤ ρ * (n : ℝ) := by
    dsimp only [ρ]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 163)]
    exact_mod_cast (show k * 163 ≤ 10 * n by dsimp [k]; omega)
  have hrpow_k : ((1 + ρ) / ρ) ^ k ≤ ((1 + ρ) / ρ) ^ (ρ * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by dsimp [ρ]; norm_num) hk_le
  have hpref : 6 / ρ ≤ (2 : ℝ) ^ (7 : ℝ) := by dsimp [ρ]; norm_num
  have hexp_eq : (1 + ρ) ^ n * ((1 + ρ) / ρ) ^ (ρ * (n : ℝ)) =
      Real.exp ((n : ℝ) * (Real.log (1 + ρ) + ρ * Real.log ((1 + ρ) / ρ))) := by
    rw [← Real.rpow_natCast (1 + ρ) n, Real.rpow_def_of_pos h1ρ_pos,
      Real.rpow_def_of_pos (div_pos h1ρ_pos hρ_pos), ← Real.exp_add]
    congr 1
    ring
  have hexp_le : Real.exp ((n : ℝ) * (Real.log (1 + ρ) + ρ * Real.log ((1 + ρ) / ρ))) ≤
      (2 : ℝ) ^ ((0.33822 : ℝ) * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    rw [show (1 + ρ) / ρ = (173 / 10 : ℝ) by dsimp [ρ]; norm_num,
      show 1 + ρ = (173 / 163 : ℝ) by dsimp [ρ]; norm_num]
    exact (mul_le_mul_of_nonneg_left log_kl_entropy_bound (Nat.cast_nonneg n)).trans_eq (by ring)
  have hnR : (3 * 10 ^ 10 : ℝ) ≤ n := by exact_mod_cast hn
  calc (C_set.ncard : ℝ)
      ≤ 6 * ((n + k).choose (k + 1) : ℝ) := hkl
    _ ≤ (6 / ρ) * ((1 + ρ) ^ n * ((1 + ρ) / ρ) ^ k) := hchoose_le
    _ ≤ (2 : ℝ) ^ (7 : ℝ) * ((1 + ρ) ^ n * ((1 + ρ) / ρ) ^ (ρ * (n : ℝ))) :=
        mul_le_mul hpref (mul_le_mul_of_nonneg_left hrpow_k (by positivity))
          (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ ((0.33822 : ℝ) * (n : ℝ)) := by
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (2 : ℝ) ^ (7 + (0.33822 : ℝ) * (n : ℝ)) := (Real.rpow_add two_pos _ _).symm
    _ ≤ (2 : ℝ) ^ ((0.338221 : ℝ) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma eventually_mul_natCast_le_two_rpow {M δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in Filter.atTop, M * (d : ℝ) ≤ (2 : ℝ) ^ (δ * (d : ℝ)) := by
  set c : ℝ := δ * Real.log 2
  have hc : 0 < c := mul_pos hδ (Real.log_pos one_lt_two)
  refine Filter.eventually_atTop.mpr ⟨⌈2 * max M 0 / c ^ 2⌉₊, fun d hd ↦ ?_⟩
  have hd_ge : 2 * max M 0 / c ^ 2 ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hMd : M * (d : ℝ) ≤ (c * (d : ℝ)) ^ 2 / 2 := by
    have hmax : max M 0 ≤ c ^ 2 * (d : ℝ) / 2 := by
      have h := (div_le_iff₀ (pow_pos hc 2)).mp hd_ge
      linarith
    have hle : M * (d : ℝ) ≤ max M 0 * (d : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left M 0) (Nat.cast_nonneg d)
    linarith [mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg d),
      show max M 0 * (d : ℝ) ≤ c ^ 2 * (d : ℝ) / 2 * (d : ℝ) from
        mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg d),
      show c ^ 2 * (d : ℝ) / 2 * (d : ℝ) = (c * (d : ℝ)) ^ 2 / 2 by ring]
  have hexp : 1 + c * (d : ℝ) + (c * (d : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (d : ℝ)) :=
    Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (Nat.cast_nonneg d))
  rw [Real.rpow_def_of_pos two_pos,
    show Real.log 2 * (δ * (d : ℝ)) = c * (d : ℝ) by dsimp [c]; ring]
  linarith [mul_nonneg hc.le (Nat.cast_nonneg d)]

private lemma capVolume_inv_sqrt_twelve_lower {d : ℕ} (hd : 1 ≤ d) :
    (Real.exp (-1) / (4 * Real.sqrt (2 * Real.pi)) * (11 / 12 : ℝ) ^ (1 / 2 : ℝ)) *
        ((11 / 12 : ℝ) ^ ((d : ℝ) / 2) / (d : ℝ)) ≤
      Metric.capVolume d (1 / Real.sqrt 12) := by
  have hs_gt : (1 : ℝ) < Real.sqrt 12 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht_mem : (1 / Real.sqrt 12 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos one_pos (lt_trans zero_lt_one hs_gt)).le,
      ((div_lt_one (lt_trans zero_lt_one hs_gt)).mpr hs_gt).le⟩
  have hasymp := (Metric.capVolume_asymp hd ht_mem).1
  have hsq12 : (1 / Real.sqrt 12 : ℝ) ^ 2 = 1 / 12 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  rw [hsq12, show (1 : ℝ) - 1 / 12 = 11 / 12 by norm_num] at hasymp
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hden_le : (1 / Real.sqrt 12 : ℝ) * Real.sqrt d + 1 ≤ 2 * (d : ℝ) := by
    nlinarith [ht_mem.1, ht_mem.2, Real.sqrt_nonneg d]
  have hden_pos : 0 < (1 / Real.sqrt 12 : ℝ) * Real.sqrt d + 1 := by
    nlinarith [ht_mem.1, Real.sqrt_nonneg d]
  have hrpow_split : (11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) =
      (11 / 12 : ℝ) ^ (1 / 2 : ℝ) * (11 / 12 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [show ((d : ℝ) + 1) / 2 = (1 / 2 : ℝ) + (d : ℝ) / 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 11 / 12)]
  have hdiv : (11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) / (2 * (d : ℝ)) ≤
      (11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) / ((1 / Real.sqrt 12 : ℝ) * Real.sqrt d + 1) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  refine le_trans ?_ hasymp
  calc (Real.exp (-1) / (4 * Real.sqrt (2 * Real.pi)) * (11 / 12 : ℝ) ^ (1 / 2 : ℝ)) *
          ((11 / 12 : ℝ) ^ ((d : ℝ) / 2) / (d : ℝ))
      = (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
          ((11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) / (2 * (d : ℝ))) := by
        rw [hrpow_split]
        ring
    _ ≤ (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
          ((11 / 12 : ℝ) ^ (((d : ℝ) + 1) / 2) / ((1 / Real.sqrt 12 : ℝ) * Real.sqrt d + 1)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)

private lemma twelve_div_eleven_half_rpow_le_sharp (d : ℕ) :
    (12 / 11 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((0.062766 : ℝ) * (d : ℝ)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 12 / 11), Real.rpow_def_of_pos two_pos]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_right half_mul_log_twelve_div_eleven_le_sharp (Nat.cast_nonneg d)
  linarith [show Real.log (12 / 11 : ℝ) * ((d : ℝ) / 2) =
      ((1 / 2 : ℝ) * Real.log (12 / 11 : ℝ)) * (d : ℝ) by ring,
    show Real.log 2 * ((0.062766 : ℝ) * (d : ℝ)) =
      ((0.062766 : ℝ) * Real.log 2) * (d : ℝ) by ring]

private lemma eventually_kissingNumber_le_two_pow_sharp :
    ∀ᶠ d in Filter.atTop,
      (EuclideanGeometry.kissingNumber d : ℝ) ≤ (2 : ℝ) ^ ((0.401 : ℝ) * (d : ℝ)) := by
  set c₀ : ℝ := Real.exp (-1) / (4 * Real.sqrt (2 * Real.pi)) * (11 / 12 : ℝ) ^ (1 / 2 : ℝ)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  set M : ℝ := c₀⁻¹ * (2 : ℝ) ^ (0.338221 : ℝ)
  have hcode_shift : ∀ᶠ d : ℕ in Filter.atTop,
      (EuclideanGeometry.sphericalCodeMaxCard (d + 1) (5 / 11) : ℝ) ≤
        (2 : ℝ) ^ ((0.338221 : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
    (Filter.tendsto_add_atTop_nat 1).eventually
      eventually_sphericalCodeMaxCard_five_elevenths_le_sharp
  filter_upwards [Filter.eventually_ge_atTop 1, hcode_shift,
    eventually_mul_natCast_le_two_rpow (M := M) (by norm_num : (0 : ℝ) < 0.000013)]
    with d hd hcode hpoly
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcap_lo := capVolume_inv_sqrt_twelve_lower hd
  have hmul : (EuclideanGeometry.kissingNumber d : ℝ) *
      (c₀ * ((11 / 12 : ℝ) ^ ((d : ℝ) / 2) / (d : ℝ))) ≤
      (EuclideanGeometry.sphericalCodeMaxCard (d + 1) (5 / 11) : ℝ) :=
    (mul_le_mul_of_nonneg_left hcap_lo (Nat.cast_nonneg _)).trans
      (EuclideanGeometry.kissingNumber_mul_capVolume_inv_sqrt_twelve_le hd)
  have hpos_fac : 0 < c₀ * ((11 / 12 : ℝ) ^ ((d : ℝ) / 2) / (d : ℝ)) := by positivity
  have hinv_rpow : ((11 / 12 : ℝ) ^ ((d : ℝ) / 2))⁻¹ = (12 / 11 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 11 / 12)]
    norm_num
  have hstep1 : (EuclideanGeometry.kissingNumber d : ℝ) ≤
      (M * (d : ℝ)) * (2 : ℝ) ^ ((0.338221 : ℝ) * (d : ℝ)) * (12 / 11 : ℝ) ^ ((d : ℝ) / 2) := by
    have hdiv := (le_div_iff₀ hpos_fac).mpr (hmul.trans hcode)
    have hsplit_code : (2 : ℝ) ^ ((0.338221 : ℝ) * ((d + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (0.338221 : ℝ) * (2 : ℝ) ^ ((0.338221 : ℝ) * (d : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one,
        show (0.338221 : ℝ) * ((d : ℝ) + 1) = (0.338221 : ℝ) + (0.338221 : ℝ) * (d : ℝ) by ring,
        Real.rpow_add two_pos]
    refine hdiv.trans_eq ?_
    rw [hsplit_code, div_eq_mul_inv, mul_inv, inv_div, div_eq_mul_inv, hinv_rpow]
    dsimp only [M]
    ring
  calc (EuclideanGeometry.kissingNumber d : ℝ)
      ≤ (M * (d : ℝ)) * (2 : ℝ) ^ ((0.338221 : ℝ) * (d : ℝ)) * (12 / 11 : ℝ) ^ ((d : ℝ) / 2) :=
        hstep1
    _ ≤ (2 : ℝ) ^ ((0.000013 : ℝ) * (d : ℝ)) * (2 : ℝ) ^ ((0.338221 : ℝ) * (d : ℝ)) *
          (2 : ℝ) ^ ((0.062766 : ℝ) * (d : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpoly (by positivity))
          (twelve_div_eleven_half_rpow_le_sharp d) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((0.401 : ℝ) * (d : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring

/-- Sharp Kabatiansky–Levenshtein asymptotic bound for the strict kissing number: eventually for
all sufficiently large dimensions `d`, `strictKissingNumber d ≤ 2 ^ (0.401 * d)`
(§6, `9distancesShulga.tex:1195–1202`). -/
theorem eventually_strictKissingNumber_le_two_pow :
    ∀ᶠ d in Filter.atTop,
      (strictKissingNumber d : ℝ) ≤ (2 : ℝ) ^ ((0.401 : ℝ) * (d : ℝ)) := by
  filter_upwards [eventually_kissingNumber_le_two_pow_sharp] with d hd
  have hle : (strictKissingNumber d : ℝ) ≤ (EuclideanGeometry.kissingNumber d : ℝ) :=
    Nat.cast_le.mpr (strictKissingNumber_le_kissingNumber d)
  exact hle.trans hd

/-- Global `1 + o(1)` Kabatiansky–Levenshtein upper bound on `strictKissingNumber d` valid for all
dimensions `d ≥ 1` (§6, `9distancesShulga.tex:1195–1202`). -/
theorem exists_tendsto_zero_strictKissingNumber_le :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      (∀ d, 0 ≤ ε d) ∧
      ∀ d : ℕ, 1 ≤ d →
        (strictKissingNumber d : ℝ) ≤ (2 : ℝ) ^ ((0.401 : ℝ) * (d : ℝ) * (1 + ε d)) := by
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp eventually_strictKissingNumber_le_two_pow
  let ε : ℕ → ℝ := fun d ↦ if d < D₀ then 4 else 0
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨D₀, fun d hd ↦ by
      simp [ε, not_lt.mpr hd]⟩
  have hε_nonneg : ∀ d : ℕ, 0 ≤ ε d := fun d ↦ by dsimp only [ε]; split_ifs <;> norm_num
  refine ⟨ε, hε_tendsto, hε_nonneg, fun d hd ↦ ?_⟩
  dsimp only [ε]
  split_ifs with hlt
  · have hs_le : (strictKissingNumber d : ℝ) ≤ (EuclideanGeometry.kissingNumber d : ℝ) :=
      Nat.cast_le.mpr (strictKissingNumber_le_kissingNumber d)
    have hk_le : (EuclideanGeometry.kissingNumber d : ℝ) ≤ (3 : ℝ) ^ d := by
      exact_mod_cast EuclideanGeometry.kissingNumber_le_three_pow d
    have h34 : (3 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have h4_eq : (4 : ℝ) ^ d = (2 : ℝ) ^ ((2 : ℝ) * (d : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) d,
        ← Real.rpow_mul two_pos.le]
    have hexp : (2 : ℝ) * (d : ℝ) ≤ (0.401 : ℝ) * (d : ℝ) * (1 + 4) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact hs_le.trans (hk_le.trans (h34.trans (h4_eq ▸
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp)))
  · rw [add_zero, mul_one]
    exact hD₀ d (not_lt.mp hlt)

/-- Global `1 + o(1)` Kabatiansky–Levenshtein upper bound on the number of distinct
nearest-neighbour distances `g_N(α, L) ≤ 1 + 2^{0.401 d (1 + o(1))}` valid in every positive
dimension `d = Module.finrank ℝ V ≥ 1` (§6, `9distancesShulga.tex:1195–1202`). -/
theorem exists_tendsto_zero_numNearestNeighborDists_le.{u} :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      (∀ d, 0 ≤ ε d) ∧
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
        1 ≤ Module.finrank ℝ V →
        ∀ (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N : ℕ},
          2 ≤ N →
          (numNearestNeighborDists L α N : ℝ) ≤
            1 + (2 : ℝ) ^ ((0.401 : ℝ) * (Module.finrank ℝ V : ℝ) *
              (1 + ε (Module.finrank ℝ V))) := by
  obtain ⟨ε, hε_tendsto, hε_nonneg, hε⟩ := exists_tendsto_zero_strictKissingNumber_le
  refine ⟨ε, hε_tendsto, hε_nonneg, fun {V} _ _ _ hd L _ _ α {N} hN ↦ ?_⟩
  have h1 : (numNearestNeighborDists L α N : ℝ) ≤
      1 + (strictKissingNumber (Module.finrank ℝ V) : ℝ) := by
    have hn := numNearestNeighborDists_le_strictKissingNumber_add_one hd L α hN
    have hnR : (numNearestNeighborDists L α N : ℝ) ≤
        ((strictKissingNumber (Module.finrank ℝ V) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hn
    push_cast at hnR
    linarith
  exact h1.trans (add_le_add le_rfl (hε (Module.finrank ℝ V) hd))

end KabatianskyLevenshteinSharp

end Papers.arxiv_2608_01443
