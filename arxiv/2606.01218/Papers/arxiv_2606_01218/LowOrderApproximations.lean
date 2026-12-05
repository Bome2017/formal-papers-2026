module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Gates, "Finite-Resolution
   Information from Collision Statistics", arXiv:2606.01218 (v1),
   https://arxiv.org/abs/2606.01218v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2606_01218.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Low-Order Collision Approximations, Interpolation Error, and Population Analysis

Formalization under standard Lean axioms of Section 3
and the binary symmetric channel population analysis of Section 7.1 of Alexander J. Gates,
*Finite-Resolution Information from Collision Statistics*, `arXiv:2606.01218v1`.

## Main declarations

- **Low-order explicit formulas (§3.1 & §3.3)**:
  `collisionEntropyApprox_zero`, `collisionEntropyApprox_one`,
  `collisionEntropyApprox_one_eq_neg_log`, `collisionEntropyApprox_two`,
  `collisionEntropyApprox_two_eq_log_collisionProb`, `collisionEntropyApprox_three`,
  `collisionEntropyApprox_three_eq_log_collisionProb`, `collisionEntropyApprox_four`,
  `collisionEntropyApprox_four_eq_log_collisionProb`, `collisionMutualInfoApprox_zero`,
  `collisionMutualInfoApprox_one`, `collisionMutualInfoApprox_one_eq_log_collisionProb`,
  `collisionMutualInfoApprox_two`, `collisionMutualInfoApprox_two_eq_log_collisionProb`,
  `collisionMutualInfoApprox_three`, `collisionMutualInfoApprox_three_eq_log_collisionProb`,
  `collisionMutualInfoApprox_four`.
- **Cauchy–Rolle interpolation remainder, entropy error, mutual-information error, and path
  analyticity (§3.2 & §3.3)**:
  `exists_eval_one_sub_pathInterpPoly_eq`, `abs_eval_one_sub_pathInterpPoly_le`,
  `abs_eval_one_sub_pathInterpPoly_le_sSup`,
  `exists_shannonEntropy_sub_collisionEntropyApprox_eq`,
  `abs_shannonEntropy_sub_collisionEntropyApprox_le`,
  `abs_shannonEntropy_sub_collisionEntropyApprox_le_sSup`,
  `abs_shannonEntropy_sub_collisionEntropyApprox_two_le`,
  `abs_shannonEntropy_sub_collisionEntropyApprox_two_le_sSup`,
  `abs_shannonEntropy_sub_collisionEntropyApprox_three_le`,
  `abs_shannonEntropy_sub_collisionEntropyApprox_three_le_sSup`,
  `exists_mutualInfo_sub_collisionMutualInfoApprox_eq`,
  `abs_mutualInfo_sub_collisionMutualInfoApprox_le`,
  `abs_mutualInfo_sub_collisionMutualInfoApprox_le_sSup`,
  `analyticOnNhd_renyiEntropy_Ioi`, `contDiffOn_renyiEntropy`,
  `analyticOnNhd_renyiContrast_Ioi`, `contDiffOn_renyiContrast`.
- **Independence baseline (§3.4)**:
  `map_fst_prod`, `map_snd_prod`, `collisionProb_prod`, `shannonEntropy_prod`,
  `renyiEntropy_prod`, `renyiContrast_prod`, `mutualInfo_prod`,
  `collisionEntropyApprox_prod`, `collisionMutualInfoApprox_prod`.
- **Binary symmetric channel population analysis and non-vacuity witnesses (§7.1)**:
  `bscPMF`, `bscPMF_def`, `bscPMF_apply`, `bscPMF_apply_of_eq`, `bscPMF_apply_of_ne`,
  `map_fst_bscPMF`, `map_snd_bscPMF`, `mutualInfo_bscPMF_zero`,
  `collisionMutualInfoApprox_bscPMF_zero`, `bscPMF_half_eq_prod`, `mutualInfo_bscPMF_half`,
  `collisionMutualInfoApprox_bscPMF_half`, `collisionProb_uniformFintype`,
  `shannonEntropy_uniformFintype`, `renyiEntropy_uniformFintype`,
  `contDiffOn_renyiEntropy_uniformFintype`, `collisionEntropyApprox_uniformFintype`,
  `collisionEntropyApprox_uniformFintype_eq_shannonEntropy`, `nonuniformBoolPMF`,
  `collisionEntropyApprox_one_lt_shannonEntropy_nonuniformBoolPMF`,
  `shannonEntropy_nonuniformBoolPMF_ne_collisionEntropyApprox_one`,
  `exists_pmf_bool_shannonEntropy_ne_collisionEntropyApprox_one`.

## Source correspondence

- `Gates_collisionapprox_05_08_26.tex`:
  - §3.1 (lines 749–760): `collisionEntropyApprox_one`, `collisionEntropyApprox_one_eq_neg_log`,
    `collisionEntropyApprox_two`, `collisionEntropyApprox_two_eq_log_collisionProb`,
    `collisionEntropyApprox_three`, `collisionEntropyApprox_three_eq_log_collisionProb`.
  - §3.2, Theorem 1 (`\label{thm:entropy-interpolation}`, lines 766–829):
    `exists_eval_one_sub_pathInterpPoly_eq`, `abs_eval_one_sub_pathInterpPoly_le`,
    `abs_eval_one_sub_pathInterpPoly_le_sSup`,
    `exists_shannonEntropy_sub_collisionEntropyApprox_eq`,
    `abs_shannonEntropy_sub_collisionEntropyApprox_le`,
    `abs_shannonEntropy_sub_collisionEntropyApprox_le_sSup`,
    `abs_shannonEntropy_sub_collisionEntropyApprox_two_le`,
    `abs_shannonEntropy_sub_collisionEntropyApprox_three_le`,
    `analyticOnNhd_renyiEntropy_Ioi`, `contDiffOn_renyiEntropy`.
  - §3.3, Corollary 1 (`\label{cor:mi-interpolation}`, lines 908–947):
    `collisionMutualInfoApprox_one`, `collisionMutualInfoApprox_two`,
    `collisionMutualInfoApprox_three`, `exists_mutualInfo_sub_collisionMutualInfoApprox_eq`,
    `abs_mutualInfo_sub_collisionMutualInfoApprox_le`,
    `abs_mutualInfo_sub_collisionMutualInfoApprox_le_sSup`,
    `analyticOnNhd_renyiContrast_Ioi`, `contDiffOn_renyiContrast`.
  - §3.4 (lines 985–1025): `map_fst_prod`, `map_snd_prod`, `collisionProb_prod`,
    `shannonEntropy_prod`, `renyiEntropy_prod`, `renyiContrast_prod`, `mutualInfo_prod`,
    `collisionEntropyApprox_prod`, `collisionMutualInfoApprox_prod`.
  - §7.1 (`\label{sec:population-approximation-error}`, lines 1840–1901): `bscPMF`,
    `map_fst_bscPMF`, `map_snd_bscPMF`, `mutualInfo_bscPMF_zero`,
    `collisionMutualInfoApprox_bscPMF_zero`, `mutualInfo_bscPMF_half`,
    `collisionMutualInfoApprox_bscPMF_half`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2606_01218

variable {X Y : Type*}

/-! ### 1. Low-Order Explicit Formulas (§3.1 & §3.3) -/

section LowOrderFormulas

/-- At order $r = 0$, the collision entropy approximation vanishes. -/
@[simp, grind =] theorem collisionEntropyApprox_zero [Fintype X] (P : PMF X) :
    collisionEntropyApprox 0 P = 0 := by simp [collisionEntropyApprox_def, entropyInterpPoly_def]

/-- First-order collision approximation to Shannon entropy: $\widetilde{H}_1(P) = H_2(P)$. -/
theorem collisionEntropyApprox_one [Fintype X] (P : PMF X) :
    collisionEntropyApprox 1 P = renyiEntropy 2 P := by
  rw [collisionEntropyApprox_eq_sum_renyiEntropy, show Finset.Icc (1 : ℕ) 1 = {1} by decide,
    Finset.sum_singleton]; norm_num

/-- First-order collision approximation to Shannon entropy in terms of the pair collision
probability: $\widetilde{H}_1(P) = -\log C_2(P)$. -/
theorem collisionEntropyApprox_one_eq_neg_log [Fintype X] (P : PMF X) :
    collisionEntropyApprox 1 P = -Real.log (collisionProb 2 P) := by
  rw [collisionEntropyApprox_one, renyiEntropy_two]

/-- Second-order (pair–triplet) collision approximation to Shannon entropy:
$\widetilde{H}_2(P) = 2 H_2(P) - H_3(P)$. -/
theorem collisionEntropyApprox_two [Fintype X] (P : PMF X) :
    collisionEntropyApprox 2 P = 2 * renyiEntropy 2 P - renyiEntropy 3 P := by
  rw [collisionEntropyApprox_eq_sum_renyiEntropy, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    Finset.sum_pair (by decide)]; norm_num; ring

/-- Second-order (pair–triplet) collision approximation to Shannon entropy in terms of pair and
triplet collision probabilities: $\widetilde{H}_2(P) = -2 \log C_2(P) + \frac{1}{2} \log C_3(P)$. -/
theorem collisionEntropyApprox_two_eq_log_collisionProb [Fintype X] (P : PMF X) :
    collisionEntropyApprox 2 P =
      -2 * Real.log (collisionProb 2 P) + (1 / 2 : ℝ) * Real.log (collisionProb 3 P) := by
  rw [collisionEntropyApprox_two, renyiEntropy_two,
    renyiEntropy_of_ne_one (by norm_num : (3 : ℝ) ≠ 1)]; ring

/-- Third-order (pair–triplet–quartet) collision approximation to Shannon entropy:
$\widetilde{H}_3(P) = 3 H_2(P) - 3 H_3(P) + H_4(P)$. -/
theorem collisionEntropyApprox_three [Fintype X] (P : PMF X) :
    collisionEntropyApprox 3 P =
      3 * renyiEntropy 2 P - 3 * renyiEntropy 3 P + renyiEntropy 4 P := by
  rw [collisionEntropyApprox_eq_sum_renyiEntropy,
    show Finset.Icc (1 : ℕ) 3 = insert 1 ({2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num; ring

/-- Third-order collision entropy approximation in terms of collision probabilities up to order $4$:
$\widetilde{H}_3(P) = -3 \log C_2(P) + \frac{3}{2} \log C_3(P) - \frac{1}{3} \log C_4(P)$. -/
theorem collisionEntropyApprox_three_eq_log_collisionProb [Fintype X] (P : PMF X) :
    collisionEntropyApprox 3 P =
      -3 * Real.log (collisionProb 2 P) + (3 / 2 : ℝ) * Real.log (collisionProb 3 P) -
        (1 / 3 : ℝ) * Real.log (collisionProb 4 P) := by
  rw [collisionEntropyApprox_three, renyiEntropy_two,
    renyiEntropy_of_ne_one (by norm_num : (3 : ℝ) ≠ 1),
    renyiEntropy_of_ne_one (by norm_num : (4 : ℝ) ≠ 1)]; ring

/-- Fourth-order collision approximation to Shannon entropy:
$\widetilde{H}_4(P) = 4 H_2(P) - 6 H_3(P) + 4 H_4(P) - H_5(P)$. -/
theorem collisionEntropyApprox_four [Fintype X] (P : PMF X) :
    collisionEntropyApprox 4 P =
      4 * renyiEntropy 2 P - 6 * renyiEntropy 3 P + 4 * renyiEntropy 4 P - renyiEntropy 5 P := by
  rw [collisionEntropyApprox_eq_sum_renyiEntropy,
    show Finset.Icc (1 : ℕ) 4 = insert 1 (insert 2 ({3, 4} : Finset ℕ)) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show Nat.choose 4 2 = 6 by decide]; norm_num; ring

/-- Fourth-order collision approximation to Shannon entropy in terms of collision probabilities up
to order $5$: $\widetilde{H}_4(P) = -4 \log C_2(P) + 3 \log C_3(P) - \frac{4}{3} \log C_4(P) +
\frac{1}{4} \log C_5(P)$. -/
theorem collisionEntropyApprox_four_eq_log_collisionProb [Fintype X] (P : PMF X) :
    collisionEntropyApprox 4 P =
      -4 * Real.log (collisionProb 2 P) + 3 * Real.log (collisionProb 3 P) -
        (4 / 3 : ℝ) * Real.log (collisionProb 4 P) +
        (1 / 4 : ℝ) * Real.log (collisionProb 5 P) := by
  rw [collisionEntropyApprox_four, renyiEntropy_two,
    renyiEntropy_of_ne_one (by norm_num : (3 : ℝ) ≠ 1),
    renyiEntropy_of_ne_one (by norm_num : (4 : ℝ) ≠ 1),
    renyiEntropy_of_ne_one (by norm_num : (5 : ℝ) ≠ 1)]; ring

/-- At order $r = 0$, the collision mutual-information approximation vanishes. -/
@[simp, grind =] theorem collisionMutualInfoApprox_zero [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    collisionMutualInfoApprox 0 P = 0 := by simp [collisionMutualInfoApprox_def]

/-- First-order collision mutual-information approximation: $\widetilde{I}_1(X; Y) = K_2(X; Y)$. -/
theorem collisionMutualInfoApprox_one [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    collisionMutualInfoApprox 1 P = renyiContrast 2 P := by
  rw [collisionMutualInfoApprox_eq_sum_renyiContrast,
    show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton]; norm_num

/-- First-order collision approximation to mutual information in terms of pair collision
probabilities: $\widetilde{I}_1(X; Y) = -[\log C_2(X) + \log C_2(Y) - \log C_2(X, Y)]$. -/
theorem collisionMutualInfoApprox_one_eq_log_collisionProb [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) :
    collisionMutualInfoApprox 1 P =
      -(Real.log (collisionProb 2 (P.map Prod.fst)) +
        Real.log (collisionProb 2 (P.map Prod.snd)) - Real.log (collisionProb 2 P)) := by
  rw [collisionMutualInfoApprox_one, renyiContrast_of_ne_one (by norm_num : (2 : ℝ) ≠ 1)]; ring

/-- Second-order (pair–triplet) collision approximation to mutual information:
$\widetilde{I}_2(X; Y) = 2 K_2(X; Y) - K_3(X; Y)$. -/
theorem collisionMutualInfoApprox_two [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    collisionMutualInfoApprox 2 P = 2 * renyiContrast 2 P - renyiContrast 3 P := by
  rw [collisionMutualInfoApprox_eq_sum_renyiContrast,
    show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]; norm_num; ring

/-- Second-order collision approximation to mutual information in terms of marginal and joint pair
and triplet collision probabilities. -/
theorem collisionMutualInfoApprox_two_eq_log_collisionProb [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) :
    collisionMutualInfoApprox 2 P =
      -2 * (Real.log (collisionProb 2 (P.map Prod.fst)) +
          Real.log (collisionProb 2 (P.map Prod.snd)) - Real.log (collisionProb 2 P)) +
        (1 / 2 : ℝ) * (Real.log (collisionProb 3 (P.map Prod.fst)) +
          Real.log (collisionProb 3 (P.map Prod.snd)) - Real.log (collisionProb 3 P)) := by
  rw [collisionMutualInfoApprox_two, renyiContrast_of_ne_one (by norm_num : (2 : ℝ) ≠ 1),
    renyiContrast_of_ne_one (by norm_num : (3 : ℝ) ≠ 1)]; ring

/-- Third-order (pair–triplet–quartet) collision approximation to mutual information:
$\widetilde{I}_3(X; Y) = 3 K_2(X; Y) - 3 K_3(X; Y) + K_4(X; Y)$. -/
theorem collisionMutualInfoApprox_three [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    collisionMutualInfoApprox 3 P =
      3 * renyiContrast 2 P - 3 * renyiContrast 3 P + renyiContrast 4 P := by
  rw [collisionMutualInfoApprox_eq_sum_renyiContrast,
    show Finset.Icc (1 : ℕ) 3 = insert 1 ({2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num; ring

/-- Third-order collision approximation to mutual information in terms of marginal and joint
collision probabilities up to order $4$. -/
theorem collisionMutualInfoApprox_three_eq_log_collisionProb [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) :
    collisionMutualInfoApprox 3 P =
      -3 * (Real.log (collisionProb 2 (P.map Prod.fst)) +
          Real.log (collisionProb 2 (P.map Prod.snd)) - Real.log (collisionProb 2 P)) +
        (3 / 2 : ℝ) * (Real.log (collisionProb 3 (P.map Prod.fst)) +
          Real.log (collisionProb 3 (P.map Prod.snd)) - Real.log (collisionProb 3 P)) -
        (1 / 3 : ℝ) * (Real.log (collisionProb 4 (P.map Prod.fst)) +
          Real.log (collisionProb 4 (P.map Prod.snd)) - Real.log (collisionProb 4 P)) := by
  rw [collisionMutualInfoApprox_three, renyiContrast_of_ne_one (by norm_num : (2 : ℝ) ≠ 1),
    renyiContrast_of_ne_one (by norm_num : (3 : ℝ) ≠ 1),
    renyiContrast_of_ne_one (by norm_num : (4 : ℝ) ≠ 1)]; ring

/-- Fourth-order collision approximation to mutual information:
$\widetilde{I}_4(X; Y) = 4 K_2(X; Y) - 6 K_3(X; Y) + 4 K_4(X; Y) - K_5(X; Y)$. -/
theorem collisionMutualInfoApprox_four [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    collisionMutualInfoApprox 4 P =
      4 * renyiContrast 2 P - 6 * renyiContrast 3 P + 4 * renyiContrast 4 P -
        renyiContrast 5 P := by
  rw [collisionMutualInfoApprox_eq_sum_renyiContrast,
    show Finset.Icc (1 : ℕ) 4 = insert 1 (insert 2 ({3, 4} : Finset ℕ)) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show Nat.choose 4 2 = 6 by decide]; norm_num; ring

end LowOrderFormulas

/-! ### 2. Cauchy–Rolle Interpolation Remainder, Theorem 1, and Corollary 1 (§3.2 & §3.3) -/

section InterpolationError

private theorem poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

private theorem exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros {a b : ℝ} (hab : a < b) :
    ∀ {k : ℕ} {g : ℝ → ℝ}, ContDiffOn ℝ (k + 1) g (Set.Icc a b) →
      ∀ (x : Fin (k + 2) → ℝ), StrictMono x → (∀ i, x i ∈ Set.Icc a b) → (∀ i, g (x i) = 0) →
        ∃ c ∈ Set.Ioo a b, iteratedDerivWithin (k + 1) g (Set.Icc a b) c = 0
  | 0, g, hg, x, hx_mono, hx_mem, hx_zero => by
      have h01 : (0 : Fin 2) < 1 := by decide
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero (hx_mono h01)
        (hg.continuousOn.mono (Set.Icc_subset_Icc (hx_mem 0).1 (hx_mem 1).2))
        ((hx_zero 0).trans (hx_zero 1).symm)
      have hc_Ioo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_lt (hx_mem 0).1 hc_mem.1, lt_of_lt_of_le hc_mem.2 (hx_mem 1).2⟩
      refine ⟨c, hc_Ioo, ?_⟩
      rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2),
        hc_deriv]
  | k + 1, g, hg, x, hx_mono, hx_mem, hx_zero => by
      have hrolle : ∀ i : Fin (k + 2),
          ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv g y = 0 := fun i ↦
        exists_deriv_eq_zero (hx_mono Fin.castSucc_lt_succ)
          (hg.continuousOn.mono (Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2))
          ((hx_zero i.castSucc).trans (hx_zero i.succ).symm)
      choose y hy_mem hy_deriv using hrolle
      have hy_mono : StrictMono y := fun i j hij ↦
        (hy_mem i).2.trans
          ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
      have hy_Ioo : ∀ i, y i ∈ Set.Ioo a b := fun i ↦
        ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hy_mem i).1,
         lt_of_lt_of_le (hy_mem i).2 (hx_mem i.succ).2⟩
      have hy_zero : ∀ i, derivWithin g (Set.Icc a b) (y i) = 0 := fun i ↦ by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hy_Ioo i).1 (hy_Ioo i).2), hy_deriv i]
      obtain ⟨c, hc_mem, hc_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros hab
        (hg.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast)) y hy_mono
        (fun i ↦ Set.Ioo_subset_Icc_self (hy_Ioo i)) hy_zero
      exact ⟨c, hc_mem, by rwa [iteratedDerivWithin_succ']⟩

private theorem iteratedDerivWithin_poly_eval {a b : ℝ} (hab : a < b) (k : ℕ) (p : ℝ[X])
    {c : ℝ} (hc : c ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun s ↦ p.eval s) (Set.Icc a b) c =
      (Polynomial.derivative^[k] p).eval c := by
  induction k generalizing p c with
  | zero => simp
  | succ k ih =>
      rw [iteratedDerivWithin_succ']
      have hcongr : Set.EqOn (derivWithin (fun s ↦ p.eval s) (Set.Icc a b))
          (fun s ↦ p.derivative.eval s) (Set.Icc a b) := fun s hs ↦
        ((Polynomial.hasDerivAt p s).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s hs)
      rw [iteratedDerivWithin_congr hcongr hc, ih p.derivative hc, Function.iterate_succ_apply]

private theorem iterate_derivative_prod_X_sub_C_eval {r : ℕ} (ξ : Fin r → ℝ) (c : ℝ) :
    (Polynomial.derivative^[r]
        (∏ j : Fin r, (Polynomial.X - Polynomial.C (ξ j)))).eval c =
      (r.factorial : ℝ) := by
  set ω : ℝ[X] := ∏ j : Fin r, (Polynomial.X - Polynomial.C (ξ j))
  have hmonic : ω.Monic := Polynomial.monic_prod_X_sub_C ξ Finset.univ
  have hdeg : ω.natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (ξ j))]; simp
  have hconst : (Polynomial.derivative^[r] ω).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative ω r).trans (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hconst, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, nsmul_eq_mul, mul_one]

private lemma prod_fin_one_sub_add_two (r : ℕ) :
    (∏ j : Fin r, (1 - ((j : ℕ) + 2 : ℝ))) = (-1 : ℝ) ^ r * (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Nat.factorial_succ, pow_succ]; push_cast; ring

/-- Exact Cauchy–Rolle Lagrange extrapolation remainder at $\alpha = 1$: for $r \ge 1$ and any
function $h : \mathbb{R} \to \mathbb{R}$ that is $r$ times continuously differentiable on
$[1, r + 1]$, there exists $\xi \in (1, r + 1)$ such that
$h(1) - L_{r-1}(1) = (-1)^r h^{(r)}(\xi)$, where $L_{r-1} = \mathrm{pathInterpPoly}\,r\,h$ is the
degree-$(r - 1)$ polynomial interpolating $h$ at $\alpha = 2, 3, \ldots, r + 1$. -/
theorem exists_eval_one_sub_pathInterpPoly_eq {r : ℕ} (hr : 1 ≤ r) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ r h (Set.Icc 1 ((r : ℝ) + 1))) :
    ∃ ξ ∈ Set.Ioo (1 : ℝ) ((r : ℝ) + 1),
      h 1 - (pathInterpPoly r h).eval 1 = (-1 : ℝ) ^ r * iteratedDeriv r h ξ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hab : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    linarith
  set p : ℝ[X] := pathInterpPoly (k + 1) h
  let node : Fin (k + 1) → ℝ := fun j ↦ ((j : ℕ) + 2 : ℝ)
  set ω : ℝ[X] := ∏ j : Fin (k + 1), (Polynomial.X - Polynomial.C (node j))
  have hω_eval : ∀ s, ω.eval s = ∏ j : Fin (k + 1), (s - node j) := fun s ↦ by
    simp [ω, Polynomial.eval_prod]
  have hω_one : ω.eval 1 = (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
    rw [hω_eval]; exact prod_fin_one_sub_add_two (k + 1)
  let g : ℝ → ℝ := fun s ↦ (h s - p.eval s) * ω.eval 1 - (h 1 - p.eval 1) * ω.eval s
  let x : Fin (k + 2) → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ)
  have hx_mono : StrictMono x := fun i j hij ↦ by
    dsimp [x]; linarith [show ((i : ℕ) : ℝ) < (j : ℕ) from Nat.cast_lt.mpr hij]
  have hx_mem : ∀ i : Fin (k + 2), x i ∈ Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1) := fun i ↦ by
    refine ⟨by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)], ?_⟩
    dsimp [x]; linarith [show ((i : ℕ) : ℝ) ≤ (k + 1 : ℕ) from
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)]
  have hx_zero : ∀ i : Fin (k + 2), g (x i) = 0 := fun i ↦ by
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hx1 : x i = 1 := by dsimp [x]; rw [hi0]; ring
      simp [g, hx1]
    · let j : Fin (k + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hxj : x i = node j := by dsimp [x, node, j]; rw [Nat.cast_sub hipos]; ring
      have hpj : p.eval (node j) = h (node j) := eval_pathInterpPoly_node h j
      have hωj : ω.eval (node j) = 0 := by
        rw [hω_eval]; exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
      simp [g, hxj, hpj, hωj]
  have hg_smooth : ContDiffOn ℝ (k + 1) g (Set.Icc 1 (((k + 1 : ℕ) : ℝ) + 1)) :=
    ((hh.sub (poly_eval_contDiff p _).contDiffOn).mul contDiffOn_const).sub
      (contDiffOn_const.mul (poly_eval_contDiff ω _).contDiffOn)
  obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros hab
    hg_smooth x hx_mono hx_mem hx_zero
  have hξ_Icc : ξ ∈ Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1) := Set.Ioo_subset_Icc_self hξ_Ioo
  have hu : UniqueDiffOn ℝ (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) := uniqueDiffOn_Icc hab
  have hp_cd : ContDiffWithinAt ℝ (k + 1) (fun s ↦ p.eval s)
      (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ :=
    (poly_eval_contDiff p _).contDiffWithinAt
  have hω_cd : ContDiffWithinAt ℝ (k + 1) (fun s ↦ ω.eval s)
      (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ :=
    (poly_eval_contDiff ω _).contDiffWithinAt
  have hsub_hp : iteratedDerivWithin (k + 1) (fun s ↦ h s - p.eval s)
      (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ =
      iteratedDerivWithin (k + 1) h (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ -
        iteratedDerivWithin (k + 1) (fun s ↦ p.eval s)
          (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ :=
    iteratedDerivWithin_sub hξ_Icc hu (hh ξ hξ_Icc) hp_cd
  have hp_deg : p.natDegree < k + 1 := by
    have hlt : p.degree < ((k + 1 : ℕ) : WithBot ℕ) := degree_pathInterpPoly_lt (k + 1) h
    rcases eq_or_ne p 0 with hp0 | hp0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hlt; exact WithBot.coe_lt_coe.mp hlt
  have h1 : iteratedDerivWithin (k + 1) g (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ =
      iteratedDerivWithin (k + 1) (fun s ↦ (h s - p.eval s) * ω.eval 1)
        (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ -
      iteratedDerivWithin (k + 1) (fun s ↦ (h 1 - p.eval 1) * ω.eval s)
        (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ :=
    iteratedDerivWithin_sub hξ_Icc hu (((hh ξ hξ_Icc).sub hp_cd).mul contDiffWithinAt_const)
      (contDiffWithinAt_const.mul hω_cd)
  rw [h1, iteratedDerivWithin_mul_const_field, iteratedDerivWithin_const_mul_field, hsub_hp,
    iteratedDerivWithin_poly_eval hab (k + 1) p hξ_Icc,
    iteratedDerivWithin_poly_eval hab (k + 1) ω hξ_Icc,
    Polynomial.iterate_derivative_eq_zero hp_deg, Polynomial.eval_zero, sub_zero,
    iterate_derivative_prod_X_sub_C_eval, hω_one, sub_eq_zero] at hξ_zero
  have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  have hwithin_eq :
      iteratedDerivWithin (k + 1) h (Set.Icc (1 : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) ξ =
        iteratedDeriv (k + 1) h ξ :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      ((hh ξ hξ_Icc).contDiffAt (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)) hξ_Icc
  refine ⟨ξ, hξ_Ioo, ?_⟩
  apply mul_right_cancel₀ hfac_ne
  rw [← hwithin_eq]; linarith

/-- Uniform derivative bound for the Lagrange extrapolation error at $\alpha = 1$: if
$|h^{(r)}(\alpha)| \le B$ for all $\alpha \in [1, r + 1]$, then
$|h(1) - L_{r-1}(1)| \le B$. -/
theorem abs_eval_one_sub_pathInterpPoly_le {r : ℕ} (hr : 1 ≤ r) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ r h (Set.Icc 1 ((r : ℝ) + 1))) {B : ℝ}
    (hB : ∀ α ∈ Set.Icc (1 : ℝ) ((r : ℝ) + 1), |iteratedDeriv r h α| ≤ B) :
    |h 1 - (pathInterpPoly r h).eval 1| ≤ B := by
  obtain ⟨ξ, hξ, hEq⟩ := exists_eval_one_sub_pathInterpPoly_eq hr hh
  rw [hEq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hB ξ (Set.Ioo_subset_Icc_self hξ)

private theorem bddAbove_abs_iteratedDeriv_image_Icc {r : ℕ} (hr : 1 ≤ r) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ r h (Set.Icc 1 ((r : ℝ) + 1))) :
    BddAbove ((fun α ↦ |iteratedDeriv r h α|) '' Set.Icc (1 : ℝ) ((r : ℝ) + 1)) := by
  have hab : (1 : ℝ) < (r : ℝ) + 1 := by
    have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    linarith
  have hu : UniqueDiffOn ℝ (Set.Icc (1 : ℝ) ((r : ℝ) + 1)) := uniqueDiffOn_Icc hab
  have hcont : ContinuousOn
      (fun α ↦ |iteratedDerivWithin r h (Set.Icc (1 : ℝ) ((r : ℝ) + 1)) α|)
      (Set.Icc (1 : ℝ) ((r : ℝ) + 1)) :=
    (hh.continuousOn_iteratedDerivWithin le_rfl hu).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨max M (max |iteratedDeriv r h 1| |iteratedDeriv r h ((r : ℝ) + 1)|), ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  rcases eq_or_lt_of_le hα.1 with rfl | h1
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · rcases eq_or_lt_of_le hα.2 with rfl | h2
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · have hEq : iteratedDerivWithin r h (Set.Icc (1 : ℝ) ((r : ℝ) + 1)) α =
          iteratedDeriv r h α :=
        iteratedDerivWithin_eq_iteratedDeriv hu
          ((hh α hα).contDiffAt (Icc_mem_nhds h1 h2)) hα
      dsimp only
      rw [← hEq]
      exact (hM ⟨α, hα, rfl⟩).trans (le_max_left _ _)

/-- Supremum form of the Lagrange extrapolation error bound at $\alpha = 1$:
$|h(1) - L_{r-1}(1)| \le \sup_{\alpha \in [1, r + 1]} |h^{(r)}(\alpha)|$. -/
theorem abs_eval_one_sub_pathInterpPoly_le_sSup {r : ℕ} (hr : 1 ≤ r) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ r h (Set.Icc 1 ((r : ℝ) + 1))) :
    |h 1 - (pathInterpPoly r h).eval 1| ≤
      sSup ((fun α ↦ |iteratedDeriv r h α|) '' Set.Icc (1 : ℝ) ((r : ℝ) + 1)) :=
  abs_eval_one_sub_pathInterpPoly_le hr hh fun α hα ↦
    le_csSup (bddAbove_abs_iteratedDeriv_image_Icc hr hh) ⟨α, hα, rfl⟩

/-- **Interpolation error from low-order collision entropies (exact remainder form)**: if the
Rényi entropy path $h(\alpha) = H_\alpha(P)$ is $r$ times continuously differentiable on
$[1, r + 1]$ ($r \ge 1$), then there exists $\xi \in (1, r + 1)$ such that
$H(P) - \widetilde{H}_r(P) = (-1)^r h^{(r)}(\xi)$. -/
theorem exists_shannonEntropy_sub_collisionEntropyApprox_eq [Fintype X] {r : ℕ} (hr : 1 ≤ r)
    (P : PMF X) (hh : ContDiffOn ℝ r (fun α ↦ renyiEntropy α P) (Set.Icc 1 ((r : ℝ) + 1))) :
    ∃ ξ ∈ Set.Ioo (1 : ℝ) ((r : ℝ) + 1),
      shannonEntropy P - collisionEntropyApprox r P =
        (-1 : ℝ) ^ r * iteratedDeriv r (fun α ↦ renyiEntropy α P) ξ := by
  simpa only [renyiEntropy_one, collisionEntropyApprox_def, entropyInterpPoly_def] using
    exists_eval_one_sub_pathInterpPoly_eq hr hh

/-- **Interpolation error from low-order collision entropies (uniform bound form)**: if
$h(\alpha) = H_\alpha(P)$ is $r$ times continuously differentiable on $[1, r + 1]$ ($r \ge 1$) and
$|h^{(r)}(\alpha)| \le B$ for all $\alpha \in [1, r + 1]$, then
$|H(P) - \widetilde{H}_r(P)| \le B$. -/
theorem abs_shannonEntropy_sub_collisionEntropyApprox_le [Fintype X] {r : ℕ} (hr : 1 ≤ r)
    (P : PMF X) (hh : ContDiffOn ℝ r (fun α ↦ renyiEntropy α P) (Set.Icc 1 ((r : ℝ) + 1)))
    {B : ℝ}
    (hB : ∀ α ∈ Set.Icc (1 : ℝ) ((r : ℝ) + 1),
      |iteratedDeriv r (fun β ↦ renyiEntropy β P) α| ≤ B) :
    |shannonEntropy P - collisionEntropyApprox r P| ≤ B := by
  simpa only [renyiEntropy_one, collisionEntropyApprox_def, entropyInterpPoly_def] using
    abs_eval_one_sub_pathInterpPoly_le hr hh hB

/-- **Interpolation error from low-order collision entropies (supremum bound form)**: if
$h(\alpha) = H_\alpha(P)$ is $r$ times continuously differentiable on $[1, r + 1]$ ($r \ge 1$),
then $|H(P) - \widetilde{H}_r(P)| \le \sup_{\alpha \in [1, r + 1]} |h^{(r)}(\alpha)|$. -/
theorem abs_shannonEntropy_sub_collisionEntropyApprox_le_sSup [Fintype X] {r : ℕ} (hr : 1 ≤ r)
    (P : PMF X) (hh : ContDiffOn ℝ r (fun α ↦ renyiEntropy α P) (Set.Icc 1 ((r : ℝ) + 1))) :
    |shannonEntropy P - collisionEntropyApprox r P| ≤
      sSup ((fun α ↦ |iteratedDeriv r (fun β ↦ renyiEntropy β P) α|) ''
        Set.Icc (1 : ℝ) ((r : ℝ) + 1)) := by
  simpa only [renyiEntropy_one, collisionEntropyApprox_def, entropyInterpPoly_def] using
    abs_eval_one_sub_pathInterpPoly_le_sSup hr hh

/-- Pair–triplet ($r = 2$) interpolation error bound: if $h(\alpha) = H_\alpha(P)$ is twice
continuously differentiable on $[1, 3]$ and $|h''(\alpha)| \le B$ on $[1, 3]$, then
$|H(P) - \widetilde{H}_2(P)| \le B$. -/
theorem abs_shannonEntropy_sub_collisionEntropyApprox_two_le [Fintype X] (P : PMF X)
    (hh : ContDiffOn ℝ (2 : ℕ) (fun α ↦ renyiEntropy α P) (Set.Icc 1 3)) {B : ℝ}
    (hB : ∀ α ∈ Set.Icc (1 : ℝ) 3, |iteratedDeriv 2 (fun β ↦ renyiEntropy β P) α| ≤ B) :
    |shannonEntropy P - collisionEntropyApprox 2 P| ≤ B := by
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  exact abs_shannonEntropy_sub_collisionEntropyApprox_le (by decide : 1 ≤ 2) P
    (by simpa only [h3] using hh) (by simpa only [h3] using hB)

/-- Pair–triplet ($r = 2$) supremum interpolation error bound:
$|H(P) - \widetilde{H}_2(P)| \le \sup_{\alpha \in [1, 3]} |h''(\alpha)|$. -/
theorem abs_shannonEntropy_sub_collisionEntropyApprox_two_le_sSup [Fintype X] (P : PMF X)
    (hh : ContDiffOn ℝ (2 : ℕ) (fun α ↦ renyiEntropy α P) (Set.Icc 1 3)) :
    |shannonEntropy P - collisionEntropyApprox 2 P| ≤
      sSup ((fun α ↦ |iteratedDeriv 2 (fun β ↦ renyiEntropy β P) α|) '' Set.Icc (1 : ℝ) 3) := by
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  simpa only [h3] using
    abs_shannonEntropy_sub_collisionEntropyApprox_le_sSup (by decide : 1 ≤ 2) P
      (by simpa only [h3] using hh)

/-- Pair–triplet–quartet ($r = 3$) interpolation error bound: if $h(\alpha) = H_\alpha(P)$ is three
times continuously differentiable on $[1, 4]$ and $|h^{(3)}(\alpha)| \le B$ on $[1, 4]$, then
$|H(P) - \widetilde{H}_3(P)| \le B$. -/
theorem abs_shannonEntropy_sub_collisionEntropyApprox_three_le [Fintype X] (P : PMF X)
    (hh : ContDiffOn ℝ (3 : ℕ) (fun α ↦ renyiEntropy α P) (Set.Icc 1 4)) {B : ℝ}
    (hB : ∀ α ∈ Set.Icc (1 : ℝ) 4, |iteratedDeriv 3 (fun β ↦ renyiEntropy β P) α| ≤ B) :
    |shannonEntropy P - collisionEntropyApprox 3 P| ≤ B := by
  have h4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  exact abs_shannonEntropy_sub_collisionEntropyApprox_le (by decide : 1 ≤ 3) P
    (by simpa only [h4] using hh) (by simpa only [h4] using hB)

/-- Pair–triplet–quartet ($r = 3$) supremum interpolation error bound:
$|H(P) - \widetilde{H}_3(P)| \le \sup_{\alpha \in [1, 4]} |h^{(3)}(\alpha)|$. -/
theorem abs_shannonEntropy_sub_collisionEntropyApprox_three_le_sSup [Fintype X] (P : PMF X)
    (hh : ContDiffOn ℝ (3 : ℕ) (fun α ↦ renyiEntropy α P) (Set.Icc 1 4)) :
    |shannonEntropy P - collisionEntropyApprox 3 P| ≤
      sSup ((fun α ↦ |iteratedDeriv 3 (fun β ↦ renyiEntropy β P) α|) '' Set.Icc (1 : ℝ) 4) := by
  have h4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  simpa only [h4] using
    abs_shannonEntropy_sub_collisionEntropyApprox_le_sSup (by decide : 1 ≤ 3) P
      (by simpa only [h4] using hh)

/-- **Interpolation error for low-order collision mutual information (exact remainder form)**: if
the Rényi contrast path $g(\alpha) = K_\alpha(X; Y)$ is $r$ times continuously differentiable on
$[1, r + 1]$ ($r \ge 1$), then there exists $\xi \in (1, r + 1)$ such that
$I(X; Y) - \widetilde{I}_r(X; Y) = (-1)^r g^{(r)}(\xi)$. -/
theorem exists_mutualInfo_sub_collisionMutualInfoApprox_eq [Fintype X] [Fintype Y] {r : ℕ}
    (hr : 1 ≤ r) (P : PMF (X × Y))
    (hg : ContDiffOn ℝ r (fun α ↦ renyiContrast α P) (Set.Icc 1 ((r : ℝ) + 1))) :
    ∃ ξ ∈ Set.Ioo (1 : ℝ) ((r : ℝ) + 1),
      mutualInfo P - collisionMutualInfoApprox r P =
        (-1 : ℝ) ^ r * iteratedDeriv r (fun α ↦ renyiContrast α P) ξ := by
  simpa only [renyiContrast_one, ← collisionMutualInfoApprox_eq_eval_pathInterpPoly] using
    exists_eval_one_sub_pathInterpPoly_eq hr hg

/-- **Interpolation error for low-order collision mutual information (uniform bound form)**: if
$g(\alpha) = K_\alpha(X; Y)$ is $r$ times continuously differentiable on $[1, r + 1]$ ($r \ge 1$)
and $|g^{(r)}(\alpha)| \le B$ on $[1, r + 1]$, then $|I(X; Y) - \widetilde{I}_r(X; Y)| \le B$. -/
theorem abs_mutualInfo_sub_collisionMutualInfoApprox_le [Fintype X] [Fintype Y] {r : ℕ}
    (hr : 1 ≤ r) (P : PMF (X × Y))
    (hg : ContDiffOn ℝ r (fun α ↦ renyiContrast α P) (Set.Icc 1 ((r : ℝ) + 1))) {B : ℝ}
    (hB : ∀ α ∈ Set.Icc (1 : ℝ) ((r : ℝ) + 1),
      |iteratedDeriv r (fun β ↦ renyiContrast β P) α| ≤ B) :
    |mutualInfo P - collisionMutualInfoApprox r P| ≤ B := by
  simpa only [renyiContrast_one, ← collisionMutualInfoApprox_eq_eval_pathInterpPoly] using
    abs_eval_one_sub_pathInterpPoly_le hr hg hB

/-- **Interpolation error for low-order collision mutual information (supremum bound form)**: if
$g(\alpha) = K_\alpha(X; Y)$ is $r$ times continuously differentiable on $[1, r + 1]$ ($r \ge 1$),
then $|I(X; Y) - \widetilde{I}_r(X; Y)| \le \sup_{\alpha \in [1, r + 1]} |g^{(r)}(\alpha)|$. -/
theorem abs_mutualInfo_sub_collisionMutualInfoApprox_le_sSup [Fintype X] [Fintype Y] {r : ℕ}
    (hr : 1 ≤ r) (P : PMF (X × Y))
    (hg : ContDiffOn ℝ r (fun α ↦ renyiContrast α P) (Set.Icc 1 ((r : ℝ) + 1))) :
    |mutualInfo P - collisionMutualInfoApprox r P| ≤
      sSup ((fun α ↦ |iteratedDeriv r (fun β ↦ renyiContrast β P) α|) ''
        Set.Icc (1 : ℝ) ((r : ℝ) + 1)) := by
  simpa only [renyiContrast_one, ← collisionMutualInfoApprox_eq_eval_pathInterpPoly] using
    abs_eval_one_sub_pathInterpPoly_le_sSup hr hg

/-- For every discrete distribution `P : PMF X` on a finite alphabet, the Rényi entropy path
$\alpha \mapsto H_\alpha(P)$ is real-analytic on $(0, \infty)$. -/
theorem analyticOnNhd_renyiEntropy_Ioi [Fintype X] (P : PMF X) :
    AnalyticOnNhd ℝ (fun α ↦ renyiEntropy α P) (Set.Ioi 0) := by
  classical
  let S : Finset X := Finset.univ.filter fun x : X ↦ (P x).toReal ≠ 0
  let g : ℝ → ℝ := fun α ↦ ∑ x ∈ S, Real.exp (α * Real.log (P x).toReal)
  have hg_pos : ∀ α : ℝ, 0 < g α := fun α ↦ by
    obtain ⟨a, ha⟩ := P.support_nonempty
    have ha_pos : 0 < (P a).toReal :=
      ENNReal.toReal_pos ((P.mem_support_iff a).mp ha) (P.apply_ne_top a)
    have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_pos.ne'⟩
    exact (Real.exp_pos _).trans_le <|
      Finset.single_le_sum (fun x _ ↦ (Real.exp_pos _).le) ha_mem
  have hg_eq : ∀ {α : ℝ}, 0 < α → g α = collisionProb α P := fun {α} hα ↦ by
    rw [collisionProb_def]
    calc ∑ x ∈ S, Real.exp (α * Real.log (P x).toReal)
        = ∑ x ∈ S, (P x).toReal ^ α := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : (P x).toReal ≠ 0 := (Finset.mem_filter.mp hx).2
          have hpos : 0 < (P x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg hne.symm
          rw [Real.rpow_def_of_pos hpos, mul_comm]
      _ = ∑ x : X, (P x).toReal ^ α := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
          have h0 : (P x).toReal = 0 := by
            by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
          rw [h0, Real.zero_rpow hα.ne']
  have hg_an : AnalyticOnNhd ℝ g Set.univ :=
    Finset.analyticOnNhd_fun_sum S fun x _ ↦
      (analyticOnNhd_id.mul analyticOnNhd_const).rexp
  have hlog_an : AnalyticOnNhd ℝ (fun α ↦ Real.log (g α)) Set.univ :=
    hg_an.log fun α _ ↦ hg_pos α
  have hdslope_an : AnalyticOnNhd ℝ (fun α ↦ -dslope (fun β ↦ Real.log (g β)) 1 α) Set.univ :=
    (hlog_an.dslope 1).neg
  have hderiv_g : HasDerivAt (fun β ↦ Real.log (g β)) (-shannonEntropy P) 1 := by
    refine (hasDerivAt_log_collisionProb_one P).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with β hβ
    rw [hg_eq hβ]
  refine (hdslope_an.mono (Set.subset_univ _)).congr isOpen_Ioi fun α hα ↦ ?_
  by_cases h1 : α = 1
  · subst h1
    rw [dslope_same, hderiv_g.deriv, neg_neg, renyiEntropy_one]
  · rw [dslope_of_ne _ h1, slope_def_field, hg_eq hα, hg_eq zero_lt_one, collisionProb_one,
      Real.log_one, sub_zero, renyiEntropy_of_ne_one h1]
    rw [show 1 - α = -(α - 1) by ring, inv_neg, div_eq_inv_mul, neg_mul]

/-- For every discrete distribution `P : PMF X` on a finite alphabet and every order
$r \in \mathbb{N}$, the Rényi entropy path $\alpha \mapsto H_\alpha(P)$ is $C^r$ on
$[1, r + 1]$. -/
theorem contDiffOn_renyiEntropy [Fintype X] (r : ℕ) (P : PMF X) :
    ContDiffOn ℝ r (fun α ↦ renyiEntropy α P) (Set.Icc 1 ((r : ℝ) + 1)) :=
  ((analyticOnNhd_renyiEntropy_Ioi P).contDiffOn_of_completeSpace (n := r)).mono fun _ hα ↦
    zero_lt_one.trans_le hα.1

/-- For every joint distribution `P : PMF (X × Y)` on finite alphabets, the Rényi entropy contrast
path $\alpha \mapsto K_\alpha(X; Y)$ is real-analytic on $(0, \infty)$. -/
theorem analyticOnNhd_renyiContrast_Ioi [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    AnalyticOnNhd ℝ (fun α ↦ renyiContrast α P) (Set.Ioi 0) := by
  simpa only [renyiContrast_def, Pi.sub_def, Pi.add_def] using
    ((analyticOnNhd_renyiEntropy_Ioi (P.map Prod.fst)).add
      (analyticOnNhd_renyiEntropy_Ioi (P.map Prod.snd))).sub (analyticOnNhd_renyiEntropy_Ioi P)

/-- For every joint distribution `P : PMF (X × Y)` on finite alphabets and every order
$r \in \mathbb{N}$, the Rényi entropy contrast path $\alpha \mapsto K_\alpha(X; Y)$ is $C^r$ on
$[1, r + 1]$. -/
theorem contDiffOn_renyiContrast [Fintype X] [Fintype Y] (r : ℕ) (P : PMF (X × Y)) :
    ContDiffOn ℝ r (fun α ↦ renyiContrast α P) (Set.Icc 1 ((r : ℝ) + 1)) := by
  simpa only [renyiContrast_def] using
    ((contDiffOn_renyiEntropy r (P.map Prod.fst)).add
      (contDiffOn_renyiEntropy r (P.map Prod.snd))).sub (contDiffOn_renyiEntropy r P)

end InterpolationError

/-! ### 3. Independence Baseline (§3.4) -/

section IndependenceBaseline

/-- The first marginal of an independent product distribution `PX.prod PY` is `PX`. -/
@[simp, grind =] theorem map_fst_prod (PX : PMF X) (PY : PMF Y) :
    (PX.prod PY).map Prod.fst = PX := by
  rw [PMF.map_fst_eq_iff]; intro x; simp [ENNReal.tsum_mul_left]

/-- The second marginal of an independent product distribution `PX.prod PY` is `PY`. -/
@[simp, grind =] theorem map_snd_prod (PX : PMF X) (PY : PMF Y) :
    (PX.prod PY).map Prod.snd = PY := by
  rw [PMF.map_snd_eq_iff]; intro y; simp [ENNReal.tsum_mul_right]

/-- Multiplicativity of the order-$\alpha$ collision probability under statistical independence:
$C_\alpha(P_X \otimes P_Y) = C_\alpha(P_X) C_\alpha(P_Y)$. -/
theorem collisionProb_prod [Fintype X] [Fintype Y] (α : ℝ) (PX : PMF X) (PY : PMF Y) :
    collisionProb α (PX.prod PY) = collisionProb α PX * collisionProb α PY := by
  rw [collisionProb_def, collisionProb_def, collisionProb_def, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.prod_apply, ENNReal.toReal_mul, Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]

/-- Additivity of Shannon entropy under statistical independence:
$H(P_X \otimes P_Y) = H(P_X) + H(P_Y)$. -/
theorem shannonEntropy_prod [Fintype X] [Fintype Y] (PX : PMF X) (PY : PMF Y) :
    shannonEntropy (PX.prod PY) = shannonEntropy PX + shannonEntropy PY := by
  have hterm : ∀ (x : X) (y : Y),
      ((PX.prod PY) (x, y)).toReal * Real.log ((PX.prod PY) (x, y)).toReal =
        (PY y).toReal * ((PX x).toReal * Real.log (PX x).toReal) +
          (PX x).toReal * ((PY y).toReal * Real.log (PY y).toReal) := fun x y ↦ by
    rw [PMF.prod_apply, ENNReal.toReal_mul]
    by_cases hx : (PX x).toReal = 0
    · simp [hx]
    by_cases hy : (PY y).toReal = 0
    · simp [hy]
    rw [Real.log_mul hx hy]; ring
  rw [shannonEntropy_eq_neg_sum, shannonEntropy_eq_neg_sum, shannonEntropy_eq_neg_sum,
    Fintype.sum_prod_type]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]; ring

/-- Additivity of Rényi entropy of order $\alpha > 0$ under statistical independence:
$H_\alpha(P_X \otimes P_Y) = H_\alpha(P_X) + H_\alpha(P_Y)$. -/
theorem renyiEntropy_prod [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 < α) (PX : PMF X) (PY : PMF Y) :
    renyiEntropy α (PX.prod PY) = renyiEntropy α PX + renyiEntropy α PY := by
  by_cases h1 : α = 1
  · subst h1; simp [shannonEntropy_prod]
  · rw [renyiEntropy_of_ne_one h1, renyiEntropy_of_ne_one h1, renyiEntropy_of_ne_one h1,
      collisionProb_prod, Real.log_mul (collisionProb_pos hα PX).ne' (collisionProb_pos hα PY).ne',
      mul_add]

/-- Exact vanishing of the Rényi entropy contrast $K_\alpha(X; Y)$ of order $\alpha > 0$ under
statistical independence $P_{XY} = P_X \otimes P_Y$. -/
@[simp, grind =] theorem renyiContrast_prod [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 < α)
    (PX : PMF X) (PY : PMF Y) : renyiContrast α (PX.prod PY) = 0 := by
  rw [renyiContrast_def, map_fst_prod, map_snd_prod, renyiEntropy_prod hα, sub_self]

/-- Exact vanishing of Shannon mutual information under statistical independence
$P_{XY} = P_X \otimes P_Y$. -/
@[simp, grind =] theorem mutualInfo_prod [Fintype X] [Fintype Y] (PX : PMF X) (PY : PMF Y) :
    mutualInfo (PX.prod PY) = 0 := by rw [← renyiContrast_one, renyiContrast_prod zero_lt_one]

/-- Additivity of the order-$r$ collision entropy approximation under statistical independence:
$\widetilde{H}_r(P_X \otimes P_Y) = \widetilde{H}_r(P_X) + \widetilde{H}_r(P_Y)$. -/
theorem collisionEntropyApprox_prod [Fintype X] [Fintype Y] (r : ℕ) (PX : PMF X) (PY : PMF Y) :
    collisionEntropyApprox r (PX.prod PY) =
      collisionEntropyApprox r PX + collisionEntropyApprox r PY := by
  rw [collisionEntropyApprox_eq_sum_renyiEntropy, collisionEntropyApprox_eq_sum_renyiEntropy,
    collisionEntropyApprox_eq_sum_renyiEntropy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [renyiEntropy_prod (by positivity : (0 : ℝ) < (j : ℝ) + 1), mul_add]

/-- Independence baseline for the order-$r$ collision mutual-information approximation:
if $X$ and $Y$ are independent ($P_{XY} = P_X \otimes P_Y$), then $\widetilde{I}_r(X; Y) = 0$
for every approximation order $r \in \mathbb{N}$. -/
@[simp, grind =] theorem collisionMutualInfoApprox_prod [Fintype X] [Fintype Y] (r : ℕ)
    (PX : PMF X) (PY : PMF Y) : collisionMutualInfoApprox r (PX.prod PY) = 0 := by
  rw [collisionMutualInfoApprox_def, map_fst_prod, map_snd_prod, collisionEntropyApprox_prod,
    sub_self]

end IndependenceBaseline

/-! ### 4. Binary Symmetric Channel Population Analysis and Non-Vacuity Witnesses (§7.1) -/

section BinarySymmetricChannelAndWitnesses

private lemma toReal_uniformFintype_apply [Fintype X] [Nonempty X] (x : X) :
    (PMF.uniformFintype X x).toReal = (Fintype.card X : ℝ)⁻¹ := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- For the uniform distribution `PMF.uniformFintype X` on a finite nonempty alphabet $X$,
$C_\alpha(\mathrm{Unif}(X)) = |X|^{1 - \alpha}$ for every real order $\alpha \in \mathbb{R}$. -/
theorem collisionProb_uniformFintype [Fintype X] [Nonempty X] (α : ℝ) :
    collisionProb α (PMF.uniformFintype X) = (Fintype.card X : ℝ) ^ (1 - α) := by
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [collisionProb_def]
  simp_rw [toReal_uniformFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le]
  have hmul : (Fintype.card X : ℝ) * (Fintype.card X : ℝ) ^ (-α) =
      (Fintype.card X : ℝ) ^ (1 : ℝ) * (Fintype.card X : ℝ) ^ (-α) := by rw [Real.rpow_one]
  rw [hmul, ← Real.rpow_add hcard_pos, sub_eq_add_neg]

/-- The Shannon entropy of the uniform distribution `PMF.uniformFintype X` on a finite nonempty
alphabet $X$ equals $\log |X|$. -/
@[simp, grind =] theorem shannonEntropy_uniformFintype [Fintype X] [Nonempty X] :
    shannonEntropy (PMF.uniformFintype X) = Real.log (Fintype.card X : ℝ) := by
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shannonEntropy_eq_neg_sum]
  simp_rw [toReal_uniformFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.log_inv]
  field_simp [hcard_ne]

/-- The Rényi entropy of order $\alpha \in \mathbb{R}$ of the uniform distribution
`PMF.uniformFintype X` on a finite nonempty alphabet $X$ equals $\log |X|$. -/
@[simp, grind =] theorem renyiEntropy_uniformFintype [Fintype X] [Nonempty X] (α : ℝ) :
    renyiEntropy α (PMF.uniformFintype X) = Real.log (Fintype.card X : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  by_cases h1 : α = 1
  · subst h1; simp
  · have hsub_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [renyiEntropy_of_ne_one h1, collisionProb_uniformFintype, Real.log_rpow hcard_pos,
      inv_mul_cancel_left₀ hsub_ne]

/-- Intended-domain smoothness witness for the Rényi entropy path: on `PMF.uniformFintype X`,
$\alpha \mapsto H_\alpha(\mathrm{Unif}(X))$ is $C^r$ on $[1, r + 1]$ for every
$r \in \mathbb{N}$. -/
theorem contDiffOn_renyiEntropy_uniformFintype [Fintype X] [Nonempty X] (r : ℕ) :
    ContDiffOn ℝ r (fun α ↦ renyiEntropy α (PMF.uniformFintype X)) (Set.Icc 1 ((r : ℝ) + 1)) := by
  simp_rw [renyiEntropy_uniformFintype]; exact contDiffOn_const

/-- For every approximation order $r \ge 1$, the order-$r$ collision entropy approximation on
`PMF.uniformFintype X` is exact and equals $\log |X|$. -/
theorem collisionEntropyApprox_uniformFintype [Fintype X] [Nonempty X] {r : ℕ} (hr : 1 ≤ r) :
    collisionEntropyApprox r (PMF.uniformFintype X) = Real.log (Fintype.card X : ℝ) := by
  obtain ⟨ξ, _, hEq⟩ := exists_shannonEntropy_sub_collisionEntropyApprox_eq hr
    (PMF.uniformFintype X) (contDiffOn_renyiEntropy_uniformFintype r)
  simp_rw [renyiEntropy_uniformFintype, shannonEntropy_uniformFintype] at hEq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [iteratedDeriv_succ', deriv_const', show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl,
    iteratedDeriv_const_zero, mul_zero, sub_eq_zero] at hEq
  exact hEq.symm

/-- On the uniform distribution `PMF.uniformFintype X`, $\widetilde{H}_r$ agrees exactly with the
Shannon entropy $H(\mathrm{Unif}(X))$ for every $r \ge 1$. -/
theorem collisionEntropyApprox_uniformFintype_eq_shannonEntropy [Fintype X] [Nonempty X] {r : ℕ}
    (hr : 1 ≤ r) :
    collisionEntropyApprox r (PMF.uniformFintype X) = shannonEntropy (PMF.uniformFintype X) := by
  rw [collisionEntropyApprox_uniformFintype hr, shannonEntropy_uniformFintype]

private lemma bsc_sum_eq_one (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∑ z : Bool × Bool, ENNReal.ofReal (if z.1 = z.2 then (1 - ε) / 2 else ε / 2)) = 1 := by
  have h1 : 0 ≤ (1 - ε) / 2 := by linarith
  have h2 : 0 ≤ ε / 2 := by linarith
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add h2 h1,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf; exact ENNReal.ofReal_one

/-- Joint distribution $P_{XY}$ of the binary symmetric channel on `Bool × Bool` with input
$X \sim \mathrm{Bernoulli}(1/2)$ and crossover noise probability $\epsilon \in [0, 1]$, assigning
mass $(1 - \epsilon)/2$ when $x = y$ and $\epsilon / 2$ when $x \neq y$. -/
noncomputable def bscPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z : Bool × Bool ↦ ENNReal.ofReal (if z.1 = z.2 then (1 - ε) / 2 else ε / 2))
    (by exact bsc_sum_eq_one ε hε0 hε1)

/-- Definitional unfolding of `bscPMF`. -/
lemma bscPMF_def (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    bscPMF ε hε0 hε1 =
      PMF.ofFintype (fun z : Bool × Bool ↦
        ENNReal.ofReal (if z.1 = z.2 then (1 - ε) / 2 else ε / 2))
        (by exact bsc_sum_eq_one ε hε0 hε1) := rfl

/-- Pointwise evaluation of `bscPMF`. -/
@[simp, grind =] lemma bscPMF_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : Bool × Bool) :
    bscPMF ε hε0 hε1 z = ENNReal.ofReal (if z.1 = z.2 then (1 - ε) / 2 else ε / 2) := rfl

/-- On the diagonal $z_1 = z_2$, `bscPMF ε hε0 hε1 z` equals $\mathrm{ofReal}((1 - \epsilon)/2)$. -/
theorem bscPMF_apply_of_eq (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {z : Bool × Bool} (hz : z.1 = z.2) :
    bscPMF ε hε0 hε1 z = ENNReal.ofReal ((1 - ε) / 2) := by simp [bscPMF_apply, hz]

/-- Off the diagonal $z_1 \neq z_2$, `bscPMF ε hε0 hε1 z` equals $\mathrm{ofReal}(\epsilon / 2)$. -/
theorem bscPMF_apply_of_ne (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {z : Bool × Bool} (hz : z.1 ≠ z.2) :
    bscPMF ε hε0 hε1 z = ENNReal.ofReal (ε / 2) := by simp [bscPMF_apply, hz]

/-- The first marginal $P_X$ of the binary symmetric channel `bscPMF ε hε0 hε1` is the uniform
distribution on `Bool`. -/
@[simp, grind =] theorem map_fst_bscPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bscPMF ε hε0 hε1).map Prod.fst = PMF.uniformFintype Bool := by
  have h1 : 0 ≤ (1 - ε) / 2 := by linarith
  have h2 : 0 ≤ ε / 2 := by linarith
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [PMF.map_fst_eq_iff_fintype]; intro b
  rw [Fintype.sum_bool, PMF.uniformFintype_apply, Fintype.card_bool]
  cases b
  · simp only [bscPMF_apply, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add h2 h1]; ring_nf; exact hhalf
  · simp only [bscPMF_apply, Bool.true_eq_false, ↓reduceIte]
    rw [← ENNReal.ofReal_add h1 h2]; ring_nf; exact hhalf

/-- The second marginal $P_Y$ of the binary symmetric channel `bscPMF ε hε0 hε1` is the uniform
distribution on `Bool`. -/
@[simp, grind =] theorem map_snd_bscPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bscPMF ε hε0 hε1).map Prod.snd = PMF.uniformFintype Bool := by
  have h1 : 0 ≤ (1 - ε) / 2 := by linarith
  have h2 : 0 ≤ ε / 2 := by linarith
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  rw [PMF.map_snd_eq_iff_fintype]; intro b
  rw [Fintype.sum_bool, PMF.uniformFintype_apply, Fintype.card_bool]
  cases b
  · simp only [bscPMF_apply, Bool.true_eq_false, ↓reduceIte]
    rw [← ENNReal.ofReal_add h2 h1]; ring_nf; exact hhalf
  · simp only [bscPMF_apply, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add h1 h2]; ring_nf; exact hhalf

/-- At noise level $\epsilon = 0$ (perfect deterministic dependence $Y = X$), the joint collision
probability of `bscPMF 0` is $2^{1 - \alpha}$ for every $\alpha > 0$. -/
theorem collisionProb_bscPMF_zero {α : ℝ} (hα : 0 < α) :
    collisionProb α (bscPMF 0 le_rfl zero_le_one) = (2 : ℝ) ^ (1 - α) := by
  rw [collisionProb_def, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [bscPMF_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, sub_zero, zero_div,
    ENNReal.ofReal_zero, ENNReal.toReal_zero, Real.zero_rpow hα.ne', add_zero, zero_add,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc ((1 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α)
      = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ)⁻¹) ^ α := by rw [Real.rpow_one, one_div]; ring
    _ = (2 : ℝ) ^ (1 - α) := by
      rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
        sub_eq_add_neg]

/-- At noise level $\epsilon = 0$, the joint Shannon entropy of `bscPMF 0` equals $\log 2$. -/
theorem shannonEntropy_bscPMF_zero :
    shannonEntropy (bscPMF 0 le_rfl zero_le_one) = Real.log 2 := by
  rw [shannonEntropy_eq_neg_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [bscPMF_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, sub_zero, zero_div,
    ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_mul, add_zero, zero_add,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [one_div, Real.log_inv]; ring

/-- At noise level $\epsilon = 0$, the joint Rényi entropy of `bscPMF 0` equals $\log 2$ for every
order $\alpha > 0$. -/
theorem renyiEntropy_bscPMF_zero {α : ℝ} (hα : 0 < α) :
    renyiEntropy α (bscPMF 0 le_rfl zero_le_one) = Real.log 2 := by
  by_cases h1 : α = 1
  · subst h1; simp [shannonEntropy_bscPMF_zero]
  · have hsub_ne : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [renyiEntropy_of_ne_one h1, collisionProb_bscPMF_zero hα, Real.log_rpow zero_lt_two,
      inv_mul_cancel_left₀ hsub_ne]

/-- At noise level $\epsilon = 0$, the Rényi entropy contrast $K_\alpha(X; Y)$ of `bscPMF 0` equals
$\log 2$ for every order $\alpha > 0$. -/
theorem renyiContrast_bscPMF_zero {α : ℝ} (hα : 0 < α) :
    renyiContrast α (bscPMF 0 le_rfl zero_le_one) = Real.log 2 := by
  rw [renyiContrast_def, map_fst_bscPMF, map_snd_bscPMF, renyiEntropy_uniformFintype,
    Fintype.card_bool, Nat.cast_ofNat, renyiEntropy_bscPMF_zero hα]; ring

/-- At the deterministic endpoint $\epsilon = 0$, the Shannon mutual information of the binary
symmetric channel equals $\log 2$. -/
theorem mutualInfo_bscPMF_zero :
    mutualInfo (bscPMF 0 le_rfl zero_le_one) = Real.log 2 := by
  rw [← renyiContrast_one, renyiContrast_bscPMF_zero zero_lt_one]

/-- At the deterministic endpoint $\epsilon = 0$, the order-$r$ collision mutual-information
approximation $\widetilde{I}_r(X; Y)$ is exact and equals $\log 2$ for every $r \ge 1$. -/
theorem collisionMutualInfoApprox_bscPMF_zero {r : ℕ} (hr : 1 ≤ r) :
    collisionMutualInfoApprox r (bscPMF 0 le_rfl zero_le_one) = Real.log 2 := by
  have hg : ContDiffOn ℝ r (fun α ↦ renyiContrast α (bscPMF 0 le_rfl zero_le_one))
      (Set.Icc 1 ((r : ℝ) + 1)) :=
    (contDiffOn_const (c := Real.log 2)).congr fun α hα ↦
      renyiContrast_bscPMF_zero (zero_lt_one.trans_le hα.1)
  obtain ⟨ξ, hξ, hEq⟩ := exists_mutualInfo_sub_collisionMutualInfoApprox_eq hr
    (bscPMF 0 le_rfl zero_le_one) hg
  have hderiv : iteratedDeriv r (fun α ↦ renyiContrast α (bscPMF 0 le_rfl zero_le_one)) ξ = 0 := by
    have hev : (fun α ↦ renyiContrast α (bscPMF 0 le_rfl zero_le_one)) =ᶠ[nhds ξ]
        fun _ ↦ Real.log 2 := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hξ.1)] with α hα
      exact renyiContrast_bscPMF_zero hα
    rw [hev.iteratedDeriv_eq]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [iteratedDeriv_succ', deriv_const', show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl,
      iteratedDeriv_const_zero]
  rw [mutualInfo_bscPMF_zero, hderiv, mul_zero, sub_eq_zero] at hEq; exact hEq.symm

/-- At noise level $\epsilon = 1 / 2$, the binary symmetric channel joint distribution factors as
the independent product of two uniform Bernoulli distributions. -/
theorem bscPMF_half_eq_prod :
    bscPMF (1 / 2) (by norm_num) (by norm_num) =
      (PMF.uniformFintype Bool).prod (PMF.uniformFintype Bool) := by
  ext ⟨b₁, b₂⟩
  rw [bscPMF_apply, PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]
  have hquarter : ENNReal.ofReal (1 / 4 : ℝ) = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  split_ifs
  · rw [show (1 - 1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, hquarter]
  · rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, hquarter]

/-- At the independent endpoint $\epsilon = 1 / 2$, the Shannon mutual information of the binary
symmetric channel vanishes. -/
theorem mutualInfo_bscPMF_half :
    mutualInfo (bscPMF (1 / 2) (by norm_num) (by norm_num)) = 0 := by
  rw [bscPMF_half_eq_prod, mutualInfo_prod]

/-- At the independent endpoint $\epsilon = 1 / 2$, the order-$r$ collision mutual-information
approximation $\widetilde{I}_r(X; Y)$ is exact and vanishes for every order $r \in \mathbb{N}$. -/
theorem collisionMutualInfoApprox_bscPMF_half (r : ℕ) :
    collisionMutualInfoApprox r (bscPMF (1 / 2) (by norm_num) (by norm_num)) = 0 := by
  rw [bscPMF_half_eq_prod, collisionMutualInfoApprox_prod]

private lemma nonuniformBool_sum_eq_one :
    (∑ b : Bool, ENNReal.ofReal (if b then (2 / 3 : ℝ) else 1 / 3)) = 1 := by
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- Non-uniform Bernoulli distribution on `Bool` with masses $P(\mathrm{true}) = 2/3$ and
$P(\mathrm{false}) = 1/3$, witnessing genuinely non-zero low-order collision interpolation error. -/
noncomputable def nonuniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then (2 / 3 : ℝ) else 1 / 3))
    (by exact nonuniformBool_sum_eq_one)

/-- Pointwise evaluation of `nonuniformBoolPMF`. -/
@[simp, grind =] lemma nonuniformBoolPMF_apply (b : Bool) :
    nonuniformBoolPMF b = ENNReal.ofReal (if b then (2 / 3 : ℝ) else 1 / 3) := rfl

/-- The Shannon entropy of `nonuniformBoolPMF` equals $\frac{1}{3} \log(27 / 4)$. -/
theorem shannonEntropy_nonuniformBoolPMF :
    shannonEntropy nonuniformBoolPMF = (1 / 3 : ℝ) * Real.log (27 / 4) := by
  rw [shannonEntropy_eq_neg_sum, Fintype.sum_bool]
  simp only [nonuniformBoolPMF_apply, ↓reduceIte, Bool.false_eq_true,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hlog23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hlog274 : Real.log (27 / 4 : ℝ) = 3 * Real.log 3 - 2 * Real.log 2 := by
    rw [show (27 / 4 : ℝ) = (3 : ℝ) ^ (3 : ℕ) / (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; rfl
  rw [hlog23, hlog13, hlog274]; ring

/-- The first-order collision entropy approximation $\widetilde{H}_1 = H_2$ of `nonuniformBoolPMF`
equals $\frac{1}{3} \log(729 / 125)$. -/
theorem collisionEntropyApprox_one_nonuniformBoolPMF :
    collisionEntropyApprox 1 nonuniformBoolPMF = (1 / 3 : ℝ) * Real.log (729 / 125) := by
  rw [collisionEntropyApprox_one_eq_neg_log, collisionProb_def, Fintype.sum_bool]
  simp only [nonuniformBoolPMF_apply, ↓reduceIte, Bool.false_eq_true,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hsum : (2 / 3 : ℝ) ^ (2 : ℝ) + (1 / 3 : ℝ) ^ (2 : ℝ) = (5 / 9 : ℝ) := by norm_num
  have hlog : -Real.log (5 / 9 : ℝ) = (1 / 3 : ℝ) * Real.log (729 / 125) := by
    rw [show (5 / 9 : ℝ) = (9 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
      show (729 / 125 : ℝ) = (9 / 5 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [hsum, hlog]

/-- Strict underestimation $\widetilde{H}_1(P) < H(P)$ on `nonuniformBoolPMF`. -/
theorem collisionEntropyApprox_one_lt_shannonEntropy_nonuniformBoolPMF :
    collisionEntropyApprox 1 nonuniformBoolPMF < shannonEntropy nonuniformBoolPMF := by
  rw [collisionEntropyApprox_one_nonuniformBoolPMF, shannonEntropy_nonuniformBoolPMF]
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 729 / 125)
    (by norm_num : (729 / 125 : ℝ) < 27 / 4)]

/-- Non-vanishing deterministic interpolation error on `nonuniformBoolPMF`:
$H(P) \neq \widetilde{H}_1(P)$. -/
theorem shannonEntropy_nonuniformBoolPMF_ne_collisionEntropyApprox_one :
    shannonEntropy nonuniformBoolPMF ≠ collisionEntropyApprox 1 nonuniformBoolPMF :=
  collisionEntropyApprox_one_lt_shannonEntropy_nonuniformBoolPMF.ne'

/-- Witness that low-order collision entropy approximation retains strictly positive population
interpolation error on non-uniform distributions. -/
theorem exists_pmf_bool_shannonEntropy_ne_collisionEntropyApprox_one :
    ∃ P : PMF Bool, shannonEntropy P ≠ collisionEntropyApprox 1 P :=
  ⟨nonuniformBoolPMF, shannonEntropy_nonuniformBoolPMF_ne_collisionEntropyApprox_one⟩

end BinarySymmetricChannelAndWitnesses

end Papers.arxiv_2606_01218
