/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19529.Defs
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Block Markov Chain Construction and Mixing Rate (Section 4.1, Appendix A.2)

This module formalizes Steps 1–2 of the minimax lower bound proof in Nakul, Muthukumar, and
Pananjady (`arXiv:2609.19529v1`, Section 4.1 & Appendix A.2):

- The spike-and-uniform family `spikeUniformDist k q` (`π_q`) on `Fin (k + 1)` and its i.i.d.
  surprise probability `iidSurpriseProb k m q` (`\mathcal{S}_{\mathrm{iid}}(m; q)`), together with
  the exact product-measure identity (`iidSurpriseProb_eq_measureReal`) and closed form (`eq:Siid`).
- `lemma_rate_q` (`lemma:rate_q`): for `1/2 ≤ q < p ≤ 3/4` and `1 ≤ m ≤ n`,
  `iidSurpriseProb (16 * n) m q - iidSurpriseProb (16 * n) m p ≥ 9 / 10 * (p - q)`.
- The block-length counter Markov chain (`blockMarkovMatrix`, `blockMarkovDist`,
  `blockMarkovKernel`, `blockMarkovLaw`) on `Fin (k + 1) × Fin ℓ` (`ℓ ≥ 2`).
- `lemma_block_mc` (`lemma:block_MC`): stochasticity, explicit stationary distribution
  `μ_q(y, r) = π_q(y) · 2(ℓ - r)/(ℓ(ℓ + 1))` (with `r : Fin ℓ` indexing remaining length
  `r.1 + 1`), primitivity, irreducibility, aperiodicity, and `mixingTime ≤ ℓ`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators Matrix

noncomputable section

namespace Papers.arxiv_2609_19529

/-! ### 1. Spike-and-Uniform Distribution and I.I.D. Surprise Separation (`lemma:rate_q`) -/

section SpikeUniform

/-- Spike-and-uniform distribution `π_q` on `Fin (k + 1)` placing mass `q` on `0` and `(1 - q) / k`
on each of `{1, ..., k}`. -/
def spikeUniformDist (k : ℕ) (q : ℝ) (y : Fin (k + 1)) : ℝ :=
  if y.1 = 0 then q else (1 - q) / (k : ℝ)

lemma spikeUniformDist_def (k : ℕ) (q : ℝ) (y : Fin (k + 1)) :
    spikeUniformDist k q y = if y.1 = 0 then q else (1 - q) / (k : ℝ) := by rfl

lemma spikeUniformDist_zero (k : ℕ) (q : ℝ) :
    spikeUniformDist k q ⟨0, Nat.succ_pos k⟩ = q := by
  simp [spikeUniformDist]

lemma spikeUniformDist_of_ne_zero {k : ℕ} {q : ℝ} {y : Fin (k + 1)} (hy : y.1 ≠ 0) :
    spikeUniformDist k q y = (1 - q) / (k : ℝ) := by
  simp [spikeUniformDist, hy]

lemma spikeUniformDist_nonneg {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : Fin (k + 1)) :
    0 ≤ spikeUniformDist k q y := by
  dsimp only [spikeUniformDist]
  split_ifs
  · exact hq0
  · exact div_nonneg (sub_nonneg.mpr hq1) (Nat.cast_nonneg k)

lemma spikeUniformDist_pos {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (y : Fin (k + 1)) : 0 < spikeUniformDist k q y := by
  dsimp only [spikeUniformDist]
  split_ifs
  · exact hq0
  · exact div_pos (sub_pos.mpr hq1) (by exact_mod_cast hk)

lemma spikeUniformDist_sum_eq_one {k : ℕ} (hk : 1 ≤ k) (q : ℝ) :
    ∑ y : Fin (k + 1), spikeUniformDist k q y = 1 := by
  let y0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1)))
    (spikeUniformDist k q) (Finset.mem_univ y0)
  have hrest : ∀ y ∈ (Finset.univ : Finset (Fin (k + 1))).erase y0,
      spikeUniformDist k q y = (1 - q) / (k : ℝ) := fun y hy ↦
    spikeUniformDist_of_ne_zero fun h ↦ Finset.ne_of_mem_erase hy (Fin.ext h)
  have hcard : ((Finset.univ : Finset (Fin (k + 1))).erase y0).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y0), Finset.card_univ, Fintype.card_fin]
    omega
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [← hsplit, spikeUniformDist_zero, Finset.sum_congr rfl hrest, Finset.sum_const, hcard,
    nsmul_eq_mul, mul_div_cancel₀ _ hk_ne]
  ring

lemma isProbDist_spikeUniformDist {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbDist (spikeUniformDist k q) := by
  rw [isProbDist_iff]
  exact ⟨spikeUniformDist_nonneg hq0 hq1, spikeUniformDist_sum_eq_one hk q⟩

/-- I.I.D. surprise probability `S_iid(m; q) = ∑ y, π_q(y) (1 - π_q(y))^m` for `m + 1` i.i.d.
draws from `π_q`. -/
def iidSurpriseProb (k m : ℕ) (q : ℝ) : ℝ :=
  ∑ y : Fin (k + 1), spikeUniformDist k q y * (1 - spikeUniformDist k q y) ^ m

lemma iidSurpriseProb_def (k m : ℕ) (q : ℝ) :
    iidSurpriseProb k m q =
      ∑ y : Fin (k + 1), spikeUniformDist k q y * (1 - spikeUniformDist k q y) ^ m := by rfl

lemma iidSurpriseProb_zero {k : ℕ} (hk : 1 ≤ k) (q : ℝ) : iidSurpriseProb k 0 q = 1 := by
  simp only [iidSurpriseProb, pow_zero, mul_one]
  exact spikeUniformDist_sum_eq_one hk q

/-- Explicit formula (Eq. `eq:Siid`): `S_iid(m; q) = q (1 - q)^m + (1 - q) (1 - (1 - q) / k)^m`. -/
lemma iidSurpriseProb_eq_explicit {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (q : ℝ) :
    iidSurpriseProb k m q =
      q * (1 - q) ^ m + (1 - q) * (1 - (1 - q) / (k : ℝ)) ^ m := by
  let y0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1)))
    (fun y ↦ spikeUniformDist k q y * (1 - spikeUniformDist k q y) ^ m) (Finset.mem_univ y0)
  have hrest : ∀ y ∈ (Finset.univ : Finset (Fin (k + 1))).erase y0,
      spikeUniformDist k q y * (1 - spikeUniformDist k q y) ^ m =
        ((1 - q) / (k : ℝ)) * (1 - (1 - q) / (k : ℝ)) ^ m := fun y hy ↦ by
    rw [spikeUniformDist_of_ne_zero fun h ↦ Finset.ne_of_mem_erase hy (Fin.ext h)]
  have hcard : ((Finset.univ : Finset (Fin (k + 1))).erase y0).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y0), Finset.card_univ, Fintype.card_fin]
    omega
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [iidSurpriseProb, ← hsplit, spikeUniformDist_zero, Finset.sum_congr rfl hrest,
    Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hk_ne]

/-- Product-measure identity: under `m + 1` i.i.d. draws from `π_q`, the probability that
`Y_{m+1} ∉ {Y_1, ..., Y_m}` equals `iidSurpriseProb k m q`. -/
lemma iidSurpriseProb_eq_measureReal {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (Measure.pi fun _ : Fin (m + 1) ↦
        (isProbDist_spikeUniformDist hk hq0 hq1).toPMF.toMeasure).real
        {y : Fin (m + 1) → Fin (k + 1) | ∀ i : Fin m, y i.castSucc ≠ y (Fin.last m)} =
      iidSurpriseProb k m q := by
  let μ₀ : Measure (Fin (k + 1)) := (isProbDist_spikeUniformDist hk hq0 hq1).toPMF.toMeasure
  let P : Measure (Fin (m + 1) → Fin (k + 1)) := Measure.pi fun _ ↦ μ₀
  let rect (a : Fin (k + 1)) : Fin (m + 1) → Set (Fin (k + 1)) := fun j ↦
    if j = Fin.last m then {a} else {a}ᶜ
  let E (a : Fin (k + 1)) : Set (Fin (m + 1) → Fin (k + 1)) := Set.univ.pi (rect a)
  have hE_eq : {y : Fin (m + 1) → Fin (k + 1) | ∀ i : Fin m, y i.castSucc ≠ y (Fin.last m)} =
      ⋃ a : Fin (k + 1), E a := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Set.mem_pi, Set.mem_univ, true_implies, rect]
    constructor
    · intro hy
      refine ⟨y (Fin.last m), fun j ↦ ?_⟩
      split_ifs with hj
      · rw [hj]; rfl
      · rcases Fin.lt_last_iff_ne_last.mpr hj with hlt
        exact hy ⟨j.1, hlt⟩
    · rintro ⟨a, ha⟩ i
      have hlast : y (Fin.last m) = a := by simpa using ha (Fin.last m)
      have hi : y i.castSucc ≠ a := by
        have := ha i.castSucc
        rw [ite_eq_right (Fin.castSucc_lt_last i).ne] at this
        exact this
      rwa [hlast]
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro y ha hb
    have h1 : y (Fin.last m) = a := by simpa [E, rect] using ha (Fin.last m)
    have h2 : y (Fin.last m) = b := by simpa [E, rect] using hb (Fin.last m)
    exact hab (h1.symm.trans h2)
  have hmeasE : ∀ a : Fin (k + 1), MeasurableSet (E a) := fun a ↦
    MeasurableSet.univ_pi fun _ ↦ (Set.toFinite _).measurableSet
  rw [hE_eq]
  change P.real (⋃ a : Fin (k + 1), E a) = iidSurpriseProb k m q
  rw [measureReal_def, measure_iUnion hdisj hmeasE, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ measure_ne_top P (E a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpi : P (E a) = ∏ j : Fin (m + 1), μ₀ (rect a j) := Measure.pi_pi _ _
  have hprod : ∏ j : Fin (m + 1), μ₀ (rect a j) =
      (∏ _i : Fin m, μ₀ ({a}ᶜ)) * μ₀ {a} := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [rect]
      rw [ite_eq_right (Fin.castSucc_lt_last i).ne]
    · dsimp only [rect]
      rw [ite_eq_left rfl]
  have ha_real : (μ₀ {a}).toReal = spikeUniformDist k q a := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply,
      ENNReal.toReal_ofReal (spikeUniformDist_nonneg hq0 hq1 a)]
  have hac_real : (μ₀ ({a}ᶜ)).toReal = 1 - spikeUniformDist k q a := by
    have := measureReal_compl (μ := μ₀) (measurableSet_singleton a)
    rw [probReal_univ] at this
    simp only [measureReal_def] at this
    rwa [ha_real] at this
  rw [hpi, hprod, ENNReal.toReal_mul, ENNReal.toReal_prod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hac_real, ha_real, mul_comm]

/-- Lemma `lemma:rate_q`: for `1/2 ≤ q < p ≤ 3/4` and `1 ≤ m ≤ n`,
`S_iid(m; q) - S_iid(m; p) ≥ 9 / 10 * (p - q)` (with alphabet parameter `k = 16 * n`). -/
lemma lemma_rate_q {n m : ℕ} {q p : ℝ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hq : 1 / 2 ≤ q) (hqp : q < p) (hp : p ≤ 3 / 4) :
    (9 / 10 : ℝ) * (p - q) ≤ iidSurpriseProb (16 * n) m q - iidSurpriseProb (16 * n) m p := by
  let k : ℕ := 16 * n
  have hk : 1 ≤ k := by omega
  let g : ℝ → ℝ := fun x ↦ x * (1 - x) ^ m + (1 - x) * (1 - (1 - x) / (k : ℝ)) ^ m
  let g' : ℝ → ℝ := fun x ↦
    (1 - x) ^ (m - 1) * (1 - (m + 1 : ℝ) * x) -
      (1 - (1 - x) / (k : ℝ)) ^ (m - 1) * (1 - (m + 1 : ℝ) * (1 - x) / (k : ℝ))
  have hg_eq : ∀ x : ℝ, iidSurpriseProb k m x = g x := fun x ↦
    iidSurpriseProb_eq_explicit hk m x
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t) ^ m)
        ((1 - x) ^ (m - 1) * (1 - (m + 1 : ℝ) * x)) x := by
      have hm_eq : (1 - x) ^ m = (1 - x) ^ (m - 1) * (1 - x) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      refine ((hasDerivAt_id x).mul (((hasDerivAt_id x).const_sub (1 : ℝ)).pow m)).congr_deriv ?_
      change 1 * (1 - x) ^ m + x * ((m : ℝ) * (1 - x) ^ (m - 1) * (-1)) =
        (1 - x) ^ (m - 1) * (1 - (m + 1 : ℝ) * x)
      rw [hm_eq]; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * (1 - (1 - t) / (k : ℝ)) ^ m)
        (-((1 - (1 - x) / (k : ℝ)) ^ (m - 1) *
          (1 - (m + 1 : ℝ) * (1 - x) / (k : ℝ)))) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hinner : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) / (k : ℝ)) (1 / (k : ℝ)) x :=
        ((((hasDerivAt_id x).const_sub (1 : ℝ)).div_const (k : ℝ)).const_sub
          (1 : ℝ)).congr_deriv (by ring)
      have hm_eq : (1 - (1 - x) / (k : ℝ)) ^ m =
          (1 - (1 - x) / (k : ℝ)) ^ (m - 1) * (1 - (1 - x) / (k : ℝ)) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      refine (hlin.mul (hinner.pow m)).congr_deriv ?_
      change -1 * (1 - (1 - x) / (k : ℝ)) ^ m +
          (1 - x) * ((m : ℝ) * (1 - (1 - x) / (k : ℝ)) ^ (m - 1) * (1 / (k : ℝ))) =
        -((1 - (1 - x) / (k : ℝ)) ^ (m - 1) * (1 - (m + 1 : ℝ) * (1 - x) / (k : ℝ)))
      rw [hm_eq]; ring
    exact hd1.add hd2
  have hslope := exists_hasDerivAt_eq_slope g g' hqp
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hderiv x)
  obtain ⟨c, ⟨hcq, hcp⟩, hc_eq⟩ := hslope
  have hc_lo : 1 / 2 ≤ c := by linarith
  have hc_hi : c ≤ 3 / 4 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_eq : (k : ℝ) = 16 * (n : ℝ) := by push_cast [k]; rfl
  have h1c_pos : 0 ≤ 1 - c := by linarith
  have h1c_le : 1 - c ≤ 1 / 2 := by linarith
  have hterm1 : (1 - c) ^ (m - 1) * (1 - (m + 1 : ℝ) * c) ≤ 0 := by
    have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hneg : 1 - (m + 1 : ℝ) * c ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h1c_pos _) hneg
  have hratio_le : (1 - c) / (k : ℝ) ≤ 1 / 32 := by
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hk_eq, div_le_iff₀ (by positivity)]
    nlinarith
  have hber : (31 / 32 : ℝ) ≤ (1 - (1 - c) / (k : ℝ)) ^ (m - 1) := by
    have hge_neg2 : (-2 : ℝ) ≤ -((1 - c) / (k : ℝ)) := by
      have : 0 ≤ (1 - c) / (k : ℝ) := div_nonneg h1c_pos hk_pos.le
      linarith
    have h1 := one_add_mul_le_pow hge_neg2 (m - 1)
    have hlin : (31 / 32 : ℝ) ≤ 1 + ((m - 1 : ℕ) : ℝ) * (-((1 - c) / (k : ℝ))) := by
      have hm_le_n : ((m - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m - 1 ≤ n)
      have hmul : ((m - 1 : ℕ) : ℝ) * ((1 - c) / (k : ℝ)) ≤ 1 / 32 := by
        rw [hk_eq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [h1c_pos, h1c_le, hm_le_n]
      linarith
    calc (31 / 32 : ℝ) ≤ 1 + ((m - 1 : ℕ) : ℝ) * (-((1 - c) / (k : ℝ))) := hlin
      _ ≤ (1 + (-((1 - c) / (k : ℝ)))) ^ (m - 1) := h1
      _ = (1 - (1 - c) / (k : ℝ)) ^ (m - 1) := by ring_nf
  have hfac2 : (15 / 16 : ℝ) ≤ 1 - (m + 1 : ℝ) * (1 - c) / (k : ℝ) := by
    have hm_le_n : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnum : (m + 1 : ℝ) * (1 - c) ≤ n := by nlinarith
    have hdiv : (m + 1 : ℝ) * (1 - c) / (k : ℝ) ≤ 1 / 16 := by
      rw [hk_eq, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hprod_ge : (9 / 10 : ℝ) ≤
      (1 - (1 - c) / (k : ℝ)) ^ (m - 1) * (1 - (m + 1 : ℝ) * (1 - c) / (k : ℝ)) := by
    have h1 : (31 / 32 : ℝ) * (15 / 16) ≤
        (1 - (1 - c) / (k : ℝ)) ^ (m - 1) * (1 - (m + 1 : ℝ) * (1 - c) / (k : ℝ)) :=
      mul_le_mul hber hfac2 (by norm_num) (by positivity)
    linarith
  have hg'_le : g' c ≤ -(9 / 10 : ℝ) := by dsimp only [g']; linarith
  have hdiff_pq : 0 < p - q := sub_pos.mpr hqp
  rw [hg_eq q, hg_eq p]
  have hdiv_le : (g p - g q) / (p - q) ≤ -(9 / 10 : ℝ) := hc_eq ▸ hg'_le
  rw [div_le_iff₀ hdiff_pq] at hdiv_le
  linarith

end SpikeUniform

/-! ### 2. Block-Length Counter Markov Chain (`lemma:block_MC`) -/

section BlockMarkovChain

/-- Stationary distribution of the remaining block-length counter `r : Fin ℓ` (representing
`L = r.1 + 1 ∈ {1, ..., ℓ}`), namely `α_r = 2(ℓ - r) / (ℓ(ℓ + 1))`. -/
def blockCounterStationary (ℓ : ℕ) (r : Fin ℓ) : ℝ :=
  2 * ((ℓ - r.1 : ℕ) : ℝ) / ((ℓ * (ℓ + 1) : ℕ) : ℝ)

lemma blockCounterStationary_def (ℓ : ℕ) (r : Fin ℓ) :
    blockCounterStationary ℓ r =
      2 * ((ℓ - r.1 : ℕ) : ℝ) / ((ℓ * (ℓ + 1) : ℕ) : ℝ) := by rfl

lemma blockCounterStationary_nonneg (ℓ : ℕ) (r : Fin ℓ) :
    0 ≤ blockCounterStationary ℓ r := by
  dsimp only [blockCounterStationary]; positivity

lemma blockCounterStationary_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    blockCounterStationary ℓ ⟨0, hℓ⟩ = 2 / ((ℓ + 1 : ℕ) : ℝ) := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  dsimp only [blockCounterStationary]
  rw [Nat.sub_zero]
  push_cast
  field_simp [hℓ0]

private lemma two_mul_sum_fin_sub (ℓ : ℕ) :
    2 * ∑ r : Fin ℓ, (ℓ - r.1) = ℓ * (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [Nat.mul_add, ih]
    ring

lemma isProbDist_blockCounterStationary {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsProbDist (blockCounterStationary ℓ) := by
  rw [isProbDist_iff]
  refine ⟨blockCounterStationary_nonneg ℓ, ?_⟩
  simp only [blockCounterStationary, ← Finset.sum_div, ← Finset.mul_sum]
  have hnum : 2 * ∑ r : Fin ℓ, ((ℓ - r.1 : ℕ) : ℝ) = ((ℓ * (ℓ + 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_sum_fin_sub ℓ
  have hden : ((ℓ * (ℓ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hnum, div_self hden]

/-- Stationary joint distribution `μ_q(y, r) = π_q(y) α_r` on `Fin (k + 1) × Fin ℓ`. -/
def blockMarkovDist (k ℓ : ℕ) (q : ℝ) (x : Fin (k + 1) × Fin ℓ) : ℝ :=
  spikeUniformDist k q x.1 * blockCounterStationary ℓ x.2

lemma blockMarkovDist_def (k ℓ : ℕ) (q : ℝ) (x : Fin (k + 1) × Fin ℓ) :
    blockMarkovDist k ℓ q x = spikeUniformDist k q x.1 * blockCounterStationary ℓ x.2 := by rfl

lemma isProbDist_blockMarkovDist {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbDist (blockMarkovDist k ℓ q) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ mul_nonneg (spikeUniformDist_nonneg hq0 hq1 x.1)
      (blockCounterStationary_nonneg ℓ x.2), ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ y : Fin (k + 1),
      ∑ r : Fin ℓ, blockMarkovDist k ℓ q (y, r) = spikeUniformDist k q y := fun y ↦ by
    simp_rw [blockMarkovDist, ← Finset.mul_sum,
      (isProbDist_blockCounterStationary hℓ).sum_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun y _ ↦ hrow y]
  exact spikeUniformDist_sum_eq_one hk q

/-- Transition matrix `P_q` of the block-length counter Markov chain on `Fin (k + 1) × Fin ℓ`:
when `r = 0` (`L = 1`), draws a fresh `(y', r')` from `π_q ⊗ Unif(Fin ℓ)`; when `r > 0`,
transitions deterministically to `(y, r - 1)`. -/
def blockMarkovMatrix (k ℓ : ℕ) (q : ℝ) :
    Matrix (Fin (k + 1) × Fin ℓ) (Fin (k + 1) × Fin ℓ) ℝ :=
  fun x x' ↦
    if x.2.1 = 0 then spikeUniformDist k q x'.1 * (ℓ : ℝ)⁻¹
    else if x'.1 = x.1 ∧ x'.2.1 + 1 = x.2.1 then 1 else 0

lemma blockMarkovMatrix_def (k ℓ : ℕ) (q : ℝ) (x x' : Fin (k + 1) × Fin ℓ) :
    blockMarkovMatrix k ℓ q x x' =
      if x.2.1 = 0 then spikeUniformDist k q x'.1 * (ℓ : ℝ)⁻¹
      else if x'.1 = x.1 ∧ x'.2.1 + 1 = x.2.1 then 1 else 0 := by rfl

lemma isStochasticMatrix_blockMarkovMatrix {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsStochasticMatrix (blockMarkovMatrix k ℓ q) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x x' ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [blockMarkovMatrix]
    split_ifs
    · exact mul_nonneg (spikeUniformDist_nonneg hq0 hq1 x'.1) (by positivity)
    · positivity
    · positivity
  · rw [Fintype.sum_prod_type]
    by_cases hx0 : x.2.1 = 0
    · have hrow : ∀ y : Fin (k + 1), ∑ r : Fin ℓ, blockMarkovMatrix k ℓ q x (y, r) =
          spikeUniformDist k q y := fun y ↦ by
        have hterm : ∀ r : Fin ℓ,
            blockMarkovMatrix k ℓ q x (y, r) = spikeUniformDist k q y * (ℓ : ℝ)⁻¹ :=
          fun r ↦ by dsimp only [blockMarkovMatrix]; rw [ite_eq_left hx0]
        rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_left_comm]
        have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
        rw [mul_inv_cancel₀ hℓ0, mul_one]
      rw [Finset.sum_congr rfl fun y _ ↦ hrow y]
      exact spikeUniformDist_sum_eq_one hk q
    · let r' : Fin ℓ := ⟨x.2.1 - 1, by omega⟩
      have heq_sum : ∀ y : Fin (k + 1), ∑ s : Fin ℓ, blockMarkovMatrix k ℓ q x (y, s) =
          if y = x.1 then 1 else 0 := fun y ↦ by
        by_cases hy : y = x.1
        · rw [ite_eq_left hy, Finset.sum_eq_single r']
          · dsimp only [blockMarkovMatrix]
            rw [ite_eq_right hx0, ite_eq_left ⟨hy, by dsimp [r']; omega⟩]
          · intro s _ hs
            dsimp only [blockMarkovMatrix]
            rw [ite_eq_right hx0, ite_eq_right]
            rintro ⟨_, hsr⟩
            exact hs (Fin.ext (by dsimp [r']; omega))
          · intro h; exact absurd (Finset.mem_univ r') h
        · rw [ite_eq_right hy]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          dsimp only [blockMarkovMatrix]
          rw [ite_eq_right hx0]
          exact ite_eq_right fun h ↦ hy h.1
      simp_rw [heq_sum]
      simp

lemma isStationaryMeasure_blockMarkovMatrix {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ) :
    IsStationaryMeasure (blockMarkovMatrix k ℓ q) (blockMarkovDist k ℓ q) := by
  rw [isStationaryMeasure_iff]
  ext ⟨y', r'⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, blockMarkovDist]
  let r0 : Fin ℓ := ⟨0, hℓ⟩
  have hsplit_inner : ∀ y : Fin (k + 1),
      ∑ s : Fin ℓ, spikeUniformDist k q y * blockCounterStationary ℓ s *
          blockMarkovMatrix k ℓ q (y, s) (y', r') =
        spikeUniformDist k q y * blockCounterStationary ℓ r0 *
            (spikeUniformDist k q y' * (ℓ : ℝ)⁻¹) +
          ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
            spikeUniformDist k q y * blockCounterStationary ℓ s *
              (if y' = y ∧ r'.1 + 1 = s.1 then (1 : ℝ) else 0) := fun y ↦ by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin ℓ)) _ (Finset.mem_univ r0)]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun s hs ↦ ?_)
    have hne : s.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hs (Fin.ext h)
    dsimp only [blockMarkovMatrix]
    rw [ite_eq_right hne]
  simp_rw [hsplit_inner, Finset.sum_add_distrib]
  have hfirst : ∑ y : Fin (k + 1), spikeUniformDist k q y * blockCounterStationary ℓ r0 *
        (spikeUniformDist k q y' * (ℓ : ℝ)⁻¹) =
      spikeUniformDist k q y' * (2 / ((ℓ * (ℓ + 1) : ℕ) : ℝ)) := by
    have hsum_y : ∑ y : Fin (k + 1), spikeUniformDist k q y = 1 :=
      spikeUniformDist_sum_eq_one hk q
    calc ∑ y : Fin (k + 1), spikeUniformDist k q y * blockCounterStationary ℓ r0 *
            (spikeUniformDist k q y' * (ℓ : ℝ)⁻¹)
        = (∑ y : Fin (k + 1), spikeUniformDist k q y) *
            (blockCounterStationary ℓ r0 * (spikeUniformDist k q y' * (ℓ : ℝ)⁻¹)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = blockCounterStationary ℓ r0 * (spikeUniformDist k q y' * (ℓ : ℝ)⁻¹) := by
          rw [hsum_y, one_mul]
      _ = spikeUniformDist k q y' * (2 / ((ℓ * (ℓ + 1) : ℕ) : ℝ)) := by
          rw [blockCounterStationary_zero hℓ]
          have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
          have hℓ1 : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hℓ0, hℓ1]
  have hsecond :
      ∑ y : Fin (k + 1), ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
          spikeUniformDist k q y * blockCounterStationary ℓ s *
            (if y' = y ∧ r'.1 + 1 = s.1 then (1 : ℝ) else 0) =
        spikeUniformDist k q y' *
          ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
            blockCounterStationary ℓ s * (if r'.1 + 1 = s.1 then (1 : ℝ) else 0) := by
    have hy_term : ∀ y : Fin (k + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
            spikeUniformDist k q y * blockCounterStationary ℓ s *
              (if y' = y ∧ r'.1 + 1 = s.1 then (1 : ℝ) else 0) =
          if y = y' then
            spikeUniformDist k q y' * ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
              blockCounterStationary ℓ s * (if r'.1 + 1 = s.1 then (1 : ℝ) else 0)
          else 0 := fun y ↦ by
      by_cases hy : y = y'
      · subst hy
        rw [ite_eq_left rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [true_and, mul_assoc]
      · rw [ite_eq_right hy]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : ¬ (y' = y ∧ r'.1 + 1 = s.1) := fun h ↦ hy h.1.symm
        simp [hne]
    simp_rw [hy_term]
    simp
  rw [hfirst, hsecond, ← mul_add]
  congr 1
  by_cases hlt : r'.1 + 1 < ℓ
  · let s₁ : Fin ℓ := ⟨r'.1 + 1, hlt⟩
    have hs₁_er : s₁ ∈ (Finset.univ : Finset (Fin ℓ)).erase r0 :=
      Finset.mem_erase.mpr ⟨fun h ↦ by simp [s₁, r0, Fin.ext_iff] at h, Finset.mem_univ _⟩
    have hsum_s : ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
        blockCounterStationary ℓ s * (if r'.1 + 1 = s.1 then (1 : ℝ) else 0) =
        blockCounterStationary ℓ s₁ := by
      rw [Finset.sum_eq_single s₁]
      · simp [s₁]
      · intro s _ hs; rw [ite_eq_right fun h ↦ hs (Fin.ext (by simp [s₁, h])), mul_zero]
      · intro h; exact absurd hs₁_er h
    rw [hsum_s]
    have hnum : ((ℓ - s₁.1 : ℕ) : ℝ) + 1 = ((ℓ - r'.1 : ℕ) : ℝ) := by
      have h1 : (ℓ - s₁.1) + 1 = ℓ - r'.1 := by dsimp [s₁]; omega
      exact_mod_cast h1
    dsimp only [blockCounterStationary]
    have hden : ((ℓ * (ℓ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← hnum]
    field_simp [hden]
    ring
  · have hr_eq : r'.1 = ℓ - 1 := by omega
    have hsum0 : ∑ s ∈ (Finset.univ : Finset (Fin ℓ)).erase r0,
        blockCounterStationary ℓ s * (if r'.1 + 1 = s.1 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : r'.1 + 1 ≠ s.1 := by omega
      simp [hne]
    have hnum : ((ℓ - r'.1 : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : ℓ - r'.1 = 1)
    rw [hsum0, add_zero]
    dsimp only [blockCounterStationary]
    rw [hnum]
    ring

/-- Row-stochastic nonnegative matrix for the block-length counter Markov chain. -/
def blockMarkovRowStoch (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Matrix.rowStochastic ℝ≥0 (Fin (k + 1) × Fin ℓ) :=
  let M : Matrix (Fin (k + 1) × Fin ℓ) (Fin (k + 1) × Fin ℓ) ℝ≥0 := fun p p' ↦
    ⟨blockMarkovMatrix k ℓ q p p',
      (isStochasticMatrix_blockMarkovMatrix hk hℓ hq0 hq1).nonneg p p'⟩
  ⟨M, Matrix.mem_rowStochastic.mpr ⟨fun _ _ ↦ zero_le, funext fun p ↦ by
    apply NNReal.coe_injective
    calc ((M *ᵥ 1) p : ℝ)
        = ∑ i : Fin (k + 1) × Fin ℓ, (M p i : ℝ) * 1 := by
          simp [Matrix.mulVec, dotProduct]
      _ = ∑ i : Fin (k + 1) × Fin ℓ, blockMarkovMatrix k ℓ q p i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_one]; rfl
      _ = 1 := (isStochasticMatrix_blockMarkovMatrix hk hℓ hq0 hq1).row_sum p
      _ = ((1 : (Fin (k + 1) × Fin ℓ) → ℝ≥0) p : ℝ) := by simp⟩⟩

/-- Markov kernel of the block-length counter chain on `Fin (k + 1) × Fin ℓ`. -/
def blockMarkovKernel (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Kernel (Fin (k + 1) × Fin ℓ) (Fin (k + 1) × Fin ℓ) :=
  Matrix.rowStochastic.toKernel (blockMarkovRowStoch k ℓ hk hℓ q hq0 hq1)

instance instIsMarkovKernel_blockMarkovKernel (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsMarkovKernel (blockMarkovKernel k ℓ hk hℓ q hq0 hq1) := by
  dsimp only [blockMarkovKernel]; infer_instance

lemma blockMarkovKernel_apply_singleton {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x x' : Fin (k + 1) × Fin ℓ) :
    blockMarkovKernel k ℓ hk hℓ q hq0 hq1 x {x'} =
      ENNReal.ofReal (blockMarkovMatrix k ℓ q x x') := by
  rw [blockMarkovKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_blockMarkovMatrix hk hℓ hq0 hq1).nonneg x x')]
  rfl

/-- Stationary Markov chain law on `ℕ → Fin (k + 1) × Fin ℓ` for parameter `q`. -/
def blockMarkovLaw (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Measure (ℕ → Fin (k + 1) × Fin ℓ) :=
  TauCeti.Probability.markovChainLaw
    (isProbDist_blockMarkovDist hk hℓ hq0 hq1).toPMF.toMeasure
    (blockMarkovKernel k ℓ hk hℓ q hq0 hq1)

lemma blockMarkovLaw_def (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    blockMarkovLaw k ℓ hk hℓ q hq0 hq1 =
      TauCeti.Probability.markovChainLaw
        (isProbDist_blockMarkovDist hk hℓ hq0 hq1).toPMF.toMeasure
        (blockMarkovKernel k ℓ hk hℓ q hq0 hq1) := by rfl

instance instIsProbabilityMeasure_blockMarkovLaw (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (blockMarkovLaw k ℓ hk hℓ q hq0 hq1) := by
  dsimp only [blockMarkovLaw]; infer_instance

lemma blockMarkovKernel_invariant (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (blockMarkovKernel k ℓ hk hℓ q hq0 hq1).Invariant
      (isProbDist_blockMarkovDist hk hℓ hq0 hq1).toPMF.toMeasure := by
  rw [blockMarkovKernel, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  funext p'
  apply NNReal.coe_injective
  have hq_nn : ∀ p,
      ((ENNReal.ofReal (blockMarkovDist k ℓ q p)).toNNReal : ℝ) = blockMarkovDist k ℓ q p :=
    fun p ↦ ENNReal.toReal_ofReal
      (mul_nonneg (spikeUniformDist_nonneg hq0 hq1 p.1) (blockCounterStationary_nonneg ℓ p.2))
  have hstat := congrFun
    ((isStationaryMeasure_iff _ _).mp (isStationaryMeasure_blockMarkovMatrix hk hℓ q)) p'
  rw [Matrix.vecMul, dotProduct, NNReal.coe_sum]
  calc ∑ i : Fin (k + 1) × Fin ℓ,
        ((((isProbDist_blockMarkovDist hk hℓ hq0 hq1).toPMF i).toNNReal *
          (blockMarkovRowStoch k ℓ hk hℓ q hq0 hq1).1 i p' : ℝ≥0) : ℝ)
      = ∑ i : Fin (k + 1) × Fin ℓ, blockMarkovDist k ℓ q i * blockMarkovMatrix k ℓ q i p' := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [NNReal.coe_mul, IsProbDist.toPMF_apply, hq_nn i]
        rfl
    _ = blockMarkovDist k ℓ q p' := hstat
    _ = (((isProbDist_blockMarkovDist hk hℓ hq0 hq1).toPMF p').toNNReal : ℝ) := by
        rw [IsProbDist.toPMF_apply, hq_nn p']

lemma isStationaryProcess_blockMarkov (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsStationaryProcess (fun t (ω : ℕ → Fin (k + 1) × Fin ℓ) ↦ ω t)
      (blockMarkovLaw k ℓ hk hℓ q hq0 hq1) :=
  (isStationaryProcess_markovChainLaw_iff _ _).mpr
    (blockMarkovKernel_invariant k ℓ hk hℓ q hq0 hq1)

private lemma blockMarkovMatrix_pow_selfLoop_pos {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (y : Fin (k + 1)) (d : ℕ) :
    0 < (blockMarkovMatrix k ℓ q ^ d) (y, ⟨0, hℓ⟩) (y, ⟨0, hℓ⟩) := by
  have hnonneg := (isStochasticMatrix_blockMarkovMatrix hk hℓ hq0.le hq1.le).nonneg
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : 0 < blockMarkovMatrix k ℓ q (y, ⟨0, hℓ⟩) (y, ⟨0, hℓ⟩) := by
      dsimp only [blockMarkovMatrix]
      rw [ite_eq_left (rfl : (⟨0, hℓ⟩ : Fin ℓ).1 = 0)]
      exact mul_pos (spikeUniformDist_pos hk hq0 hq1 y) (by positivity)
    exact Matrix.pow_apply_add_pos_of_pos hnonneg ih (by simpa using hstep)

private lemma blockMarkovMatrix_pow_toReset_pos {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : Fin (k + 1)) :
    ∀ (d : ℕ) (r : Fin ℓ), r.1 = d →
      0 < (blockMarkovMatrix k ℓ q ^ d) (y, r) (y, ⟨0, hℓ⟩) := by
  have hnonneg := (isStochasticMatrix_blockMarkovMatrix hk hℓ hq0 hq1).nonneg
  intro d
  induction d with
  | zero =>
    intro r hr
    have hreq : r = ⟨0, hℓ⟩ := Fin.ext hr
    subst hreq
    simp
  | succ d ih =>
    intro r hr
    let r' : Fin ℓ := ⟨d, by omega⟩
    have hstep : 0 < blockMarkovMatrix k ℓ q (y, r) (y, r') := by
      have hne0 : r.1 ≠ 0 := by omega
      dsimp only [blockMarkovMatrix]
      rw [ite_eq_right hne0, ite_eq_left ⟨rfl, by dsimp [r']; omega⟩]
      norm_num
    rw [show d + 1 = 1 + d by omega]
    exact Matrix.pow_apply_add_pos_of_pos hnonneg (by simpa using hstep) (ih r' rfl)

lemma blockMarkovMatrix_pow_pos_of_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : ℓ ≤ m)
    (x x' : Fin (k + 1) × Fin ℓ) :
    0 < (blockMarkovMatrix k ℓ q ^ m) x x' := by
  have hnonneg := (isStochasticMatrix_blockMarkovMatrix hk hℓ hq0.le hq1.le).nonneg
  let r0 : Fin ℓ := ⟨0, hℓ⟩
  have h1 := blockMarkovMatrix_pow_toReset_pos hk hℓ hq0.le hq1.le x.1 x.2.1 x.2 rfl
  have hlt : x.2.1 < m := lt_of_lt_of_le x.2.isLt hm
  have h2 := blockMarkovMatrix_pow_selfLoop_pos hk hℓ hq0 hq1 x.1 (m - x.2.1 - 1)
  have h3 : 0 < (blockMarkovMatrix k ℓ q ^ 1) (x.1, r0) x' := by
    rw [pow_one]
    dsimp only [blockMarkovMatrix]
    rw [ite_eq_left (rfl : r0.1 = 0)]
    exact mul_pos (spikeUniformDist_pos hk hq0 hq1 x'.1) (by positivity)
  have h12 := Matrix.pow_apply_add_pos_of_pos hnonneg h1 h2
  have hm_eq : x.2.1 + (m - x.2.1 - 1) + 1 = m := by omega
  rw [← hm_eq]
  exact Matrix.pow_apply_add_pos_of_pos hnonneg h12 h3

lemma isPrimitive_blockMarkovMatrix {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (blockMarkovMatrix k ℓ q).IsPrimitive :=
  ⟨(isStochasticMatrix_blockMarkovMatrix hk hℓ hq0.le hq1.le).nonneg,
    ℓ, hℓ, blockMarkovMatrix_pow_pos_of_le hk hℓ hq0 hq1 le_rfl⟩

private lemma blockMarkovMatrix_pow_row_reset {k ℓ : ℕ} (q : ℝ) :
    ∀ (j : ℕ) (x : Fin (k + 1) × Fin ℓ), x.2.1 = j →
      (blockMarkovMatrix k ℓ q ^ (j + 1)) x =
        fun x' ↦ spikeUniformDist k q x'.1 * (ℓ : ℝ)⁻¹ := by
  intro j
  induction j with
  | zero =>
    intro x hx
    ext x'
    rw [pow_one]
    dsimp only [blockMarkovMatrix]
    rw [ite_eq_left hx]
  | succ j ih =>
    intro x hx
    ext x'
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    let x₁ : Fin (k + 1) × Fin ℓ := (x.1, ⟨j, by omega⟩)
    have hrow : ∀ y : Fin (k + 1), ∑ s : Fin ℓ,
        blockMarkovMatrix k ℓ q x (y, s) *
          (blockMarkovMatrix k ℓ q ^ (j + 1)) (y, s) x' =
        if y = x.1 then
          (blockMarkovMatrix k ℓ q ^ (j + 1)) x₁ x'
        else 0 := fun y ↦ by
      by_cases hy : y = x.1
      · rw [ite_eq_left hy, Finset.sum_eq_single x₁.2]
        · have hm : blockMarkovMatrix k ℓ q x (y, x₁.2) = 1 := by
            dsimp only [blockMarkovMatrix]
            rw [ite_eq_right (by omega : x.2.1 ≠ 0),
              ite_eq_left ⟨hy, by dsimp [x₁]; omega⟩]
          rw [hm, one_mul, show (y, x₁.2) = x₁ from Prod.ext hy rfl]
        · intro s _ hs
          have hm : blockMarkovMatrix k ℓ q x (y, s) = 0 := by
            dsimp only [blockMarkovMatrix]
            rw [ite_eq_right (by omega : x.2.1 ≠ 0), ite_eq_right]
            rintro ⟨_, hsr⟩
            exact hs (Fin.ext (by dsimp [x₁]; omega))
          rw [hm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ x₁.2) h
      · rw [ite_eq_right hy]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hm : blockMarkovMatrix k ℓ q x (y, s) = 0 := by
          dsimp only [blockMarkovMatrix]
          rw [ite_eq_right (by omega : x.2.1 ≠ 0), ite_eq_right]
          exact fun h ↦ hy h.1
        rw [hm, zero_mul]
    simp_rw [hrow]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x.1), ih x₁ rfl]

private lemma sum_abs_two_mul_add_one_sub (n : ℕ) :
    ∑ r : Fin n, |(2 * (r.1 : ℤ) + 1 - (n : ℤ))| = ((n * n / 2 : ℕ) : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have hlt := ih n (by omega)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      have hfirst :
          |(2 * ((0 : Fin (n + 1)).castSucc.1 : ℤ) + 1 - ((n + 2 : ℕ) : ℤ))| =
            (n : ℤ) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_zero]
        rw [abs_of_nonpos (by omega)]
        omega
      have hlast :
          |(2 * ((Fin.last (n + 1)).1 : ℤ) + 1 - ((n + 2 : ℕ) : ℤ))| =
            (n : ℤ) + 1 := by
        simp only [Fin.val_last]
        rw [abs_of_nonneg (by omega)]
        omega
      have hmid : ∑ i : Fin n,
          |(2 * (i.succ.castSucc.1 : ℤ) + 1 - ((n + 2 : ℕ) : ℤ))| =
          ∑ i : Fin n, |(2 * (i.1 : ℤ) + 1 - (n : ℤ))| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        simp only [Fin.val_castSucc, Fin.val_succ]
        push_cast
        ring
      rw [hfirst, hmid, hlt, hlast]
      have hnat : (n + 1) + (n * n / 2) + (n + 1) = (n + 2) * (n + 2) / 2 := by
        have hsq : (n + 2) * (n + 2) = 2 * (2 * (n + 1)) + n * n := by ring
        omega
      exact_mod_cast hnat

/-- Lemma `lemma:block_MC`: for every `ℓ ≥ 2` and `q ∈ [1/2, 3/4]` (indeed any `q ∈ (0, 1)` and
`1 ≤ k`), the block Markov chain is finite-state, stationary for `μ_q = blockMarkovDist k ℓ q`,
primitive (hence irreducible and aperiodic), and has mixing time
`P_q.mixingTime μ_q (1 / 4) ≤ ℓ`. -/
lemma lemma_block_mc {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsStochasticMatrix (blockMarkovMatrix k ℓ q) ∧
    IsProbDist (blockMarkovDist k ℓ q) ∧
    IsStationaryMeasure (blockMarkovMatrix k ℓ q) (blockMarkovDist k ℓ q) ∧
    (blockMarkovMatrix k ℓ q).IsPrimitive ∧
    (blockMarkovMatrix k ℓ q).IsIrreducible ∧
    (blockMarkovMatrix k ℓ q).IsAperiodic ∧
    (blockMarkovMatrix k ℓ q).mixingTime (blockMarkovDist k ℓ q) (1 / 4) ≤ ℓ := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hstoch := isStochasticMatrix_blockMarkovMatrix hk hℓ1 hq0.le hq1.le
  have hprob := isProbDist_blockMarkovDist hk hℓ1 hq0.le hq1.le
  have hstat := isStationaryMeasure_blockMarkovMatrix hk hℓ1 q
  have hprim := isPrimitive_blockMarkovMatrix hk hℓ1 hq0 hq1
  obtain ⟨hirr, hap⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hprim
  refine ⟨hstoch, hprob, hstat, hprim, hirr, hap, ?_⟩
  let P := blockMarkovMatrix k ℓ q
  let μ := blockMarkovDist k ℓ q
  let ν : Fin (k + 1) × Fin ℓ → ℝ := fun x ↦ spikeUniformDist k q x.1 * (ℓ : ℝ)⁻¹
  have hreset_tv : tvDistVec ν μ < 1 / 4 := by
    rw [tvDistVec_apply, Fintype.sum_prod_type]
    have hfactor : ∀ y : Fin (k + 1), ∑ r : Fin ℓ, |ν (y, r) - μ (y, r)| =
        spikeUniformDist k q y *
          ∑ r : Fin ℓ, |(ℓ : ℝ)⁻¹ - blockCounterStationary ℓ r| := fun y ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpy : 0 ≤ spikeUniformDist k q y := spikeUniformDist_nonneg hq0.le hq1.le y
      dsimp only [ν, μ, blockMarkovDist]
      rw [← mul_sub, abs_mul, abs_of_nonneg hpy]
    simp_rw [hfactor, ← Finset.sum_mul, spikeUniformDist_sum_eq_one hk q, one_mul]
    have hterm : ∀ r : Fin ℓ, |(ℓ : ℝ)⁻¹ - blockCounterStationary ℓ r| =
        |(2 * (r.1 : ℝ) + 1 - (ℓ : ℝ))| / ((ℓ * (ℓ + 1) : ℕ) : ℝ) := fun r ↦ by
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by positivity
      have hden_pos : (0 : ℝ) < ((ℓ * (ℓ + 1) : ℕ) : ℝ) := by positivity
      have hsub : (ℓ : ℝ)⁻¹ - blockCounterStationary ℓ r =
          (2 * (r.1 : ℝ) + 1 - (ℓ : ℝ)) / ((ℓ * (ℓ + 1) : ℕ) : ℝ) := by
        dsimp only [blockCounterStationary]
        have hcast : ((ℓ - r.1 : ℕ) : ℝ) = (ℓ : ℝ) - (r.1 : ℝ) :=
          Nat.cast_sub r.isLt.le
        rw [hcast]
        push_cast
        field_simp [hℓ0]
        ring
      rw [hsub, abs_div, abs_of_pos hden_pos]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.sum_div]
    have hsum_abs : ∑ r : Fin ℓ, |2 * (r.1 : ℝ) + 1 - (ℓ : ℝ)| =
        ((ℓ * ℓ / 2 : ℕ) : ℝ) := by
      have hcast : ∑ r : Fin ℓ, |2 * (r.1 : ℝ) + 1 - (ℓ : ℝ)| =
          ((∑ r : Fin ℓ, |(2 * (r.1 : ℤ) + 1 - (ℓ : ℤ))| : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        norm_cast
      rw [hcast, sum_abs_two_mul_add_one_sub ℓ, Int.cast_natCast]
    rw [hsum_abs]
    have hnat_div : ((ℓ * ℓ / 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) * (ℓ : ℝ) / 2 := by
      have h1 : (ℓ * ℓ / 2) * 2 ≤ ℓ * ℓ := Nat.div_mul_le_self (ℓ * ℓ) 2
      have h2 : (((ℓ * ℓ / 2 : ℕ) : ℝ)) * 2 ≤ (ℓ : ℝ) * (ℓ : ℝ) := by exact_mod_cast h1
      linarith
    have hden_pos : (0 : ℝ) < ((ℓ * (ℓ + 1) : ℕ) : ℝ) := by positivity
    calc (1 / 2 : ℝ) * (((ℓ * ℓ / 2 : ℕ) : ℝ) / ((ℓ * (ℓ + 1) : ℕ) : ℝ))
        ≤ (1 / 2 : ℝ) * (((ℓ : ℝ) * (ℓ : ℝ) / 2) / ((ℓ * (ℓ + 1) : ℕ) : ℝ)) := by
          gcongr
      _ < 1 / 4 := by
          have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
          push_cast
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hrow_tv : ∀ x : Fin (k + 1) × Fin ℓ, tvDistVec ((P ^ ℓ) x) μ ≤ 1 / 4 := fun x ↦ by
    let d := ℓ - (x.2.1 + 1)
    have hm_eq : (x.2.1 + 1) + d = ℓ := by have := x.2.isLt; omega
    have hpow_eq : (P ^ ℓ) x = ν ᵥ* P ^ d := by
      ext z
      rw [show P ^ ℓ = P ^ ((x.2.1 + 1) + d) from congrArg (P ^ ·) hm_eq.symm,
        pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct]
      have hr := blockMarkovMatrix_pow_row_reset (k := k) (ℓ := ℓ) q x.2.1 x rfl
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show (P ^ (x.2.1 + 1)) x w = ν w from congrFun hr w]
    have hcontr : tvDistVec (ν ᵥ* P ^ d) μ ≤ tvDistVec ν μ := by
      have hst_d : μ ᵥ* P ^ d = μ := (isStationaryMeasure_iff _ _).mp (hstat.pow d)
      have hpow_st := hstoch.pow d
      calc tvDistVec (ν ᵥ* P ^ d) μ
          = tvDistVec (ν ᵥ* P ^ d) (μ ᵥ* P ^ d) := by rw [hst_d]
        _ ≤ tvDistVec ν μ := hpow_st.tvDistVec_vecMul_le ν μ
    exact ((hpow_eq ▸ hcontr).trans hreset_tv.le)
  have : Nonempty (Fin (k + 1) × Fin ℓ) := ⟨⟨⟨0, Nat.succ_pos k⟩, ⟨0, hℓ1⟩⟩⟩
  refine Matrix.mixingTime_le_of_le ?_
  rw [Matrix.maxTvDist_eq_sup']
  exact Finset.sup'_le _ _ fun x _ ↦ hrow_tv x

end BlockMarkovChain

end Papers.arxiv_2609_19529
