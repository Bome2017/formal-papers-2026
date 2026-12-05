module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Domains, Special-Function Inversions, and Asymptotic Objectives for Weighted UEP

This module formalizes the simplex domains, Lambert-$W$ inversions of $\psi(y) = y^2 e^{-y}$,
outage thresholds, and asymptotic PDS/ORA objective functionals from Sections I--IV of
Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading Channel"*
(`arXiv:2602.24225v2`).

## Main declarations

* `Papers.arxiv_2602_24225.IsImportanceVec`, `IsNormalizedImportanceVec`, `residualPower`,
  `snrRatio`, `probSimplex`, `intSimplex`, `pdsPosSimplex`, `pdsTransformedSimplex`: importance
  weight vectors, residual power fractions $\beta_i$, threshold-to-average SNR ratio $\theta$,
  standard probability simplex $\Delta^{K-1}$ (via `Convexity.StdSimplex`), integer-grid simplex
  $\Delta_n^{K-1}$, non-negative margin simplex $\Delta_+^{K-1}$, and transformed simplex
  $\mathcal{S}_K$.
* `Papers.arxiv_2602_24225.psi`, `psiLowerRoot`, `psiUpperRoot`, `psi_eq_iff_of_mem_Ioo`:
  unimodal function $\psi(y) = y^2 e^{-y}$ and its two-branch Lambert-$W$ inversions via
  `Real.lambertW` ($W_0$) and `Real.lambertWNeg` ($W_{-1}$).
* `Papers.arxiv_2602_24225.pdsThreshold`, `erealExpNegDiv`, `pdsAsympPrefixObj`, `pdsAsympObj`,
  `pdsLayerGain`, `pdsTransformedObj`, `oraLayerGain`, `oraAsympObj`: outage thresholds $\tau_i$
  and asymptotic objectives for the PDS and ORA schemes.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section II: `\label{sum_convention}`, `\label{fh}`.
  - Section III: `\label{deftau}`, `\label{b3}`.
  - Section IV: `\label{aa1}`, `\label{maxORA}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter Real Set
open scoped BigOperators Topology

/-! ### 1. Importance vectors, simplex domains, residual power, and SNR ratio -/

section Domains

/-- Strictly decreasing positive importance vector $d_1 > d_2 > \dots > d_K > 0$ on `Fin K`. -/
def IsImportanceVec {K : ℕ} (d : Fin K → ℝ) : Prop :=
  StrictAnti d ∧ ∀ i, 0 < d i

theorem isImportanceVec_def {K : ℕ} (d : Fin K → ℝ) :
    IsImportanceVec d = (StrictAnti d ∧ ∀ i, 0 < d i) := rfl

@[simp, grind =]
theorem isImportanceVec_iff {K : ℕ} (d : Fin K → ℝ) :
    IsImportanceVec d ↔ StrictAnti d ∧ ∀ i, 0 < d i := Iff.rfl

theorem IsImportanceVec.strictAnti {K : ℕ} {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    StrictAnti d := hd.1

theorem IsImportanceVec.pos {K : ℕ} {d : Fin K → ℝ} (hd : IsImportanceVec d) (i : Fin K) :
    0 < d i := hd.2 i

theorem IsImportanceVec.nonneg {K : ℕ} {d : Fin K → ℝ} (hd : IsImportanceVec d) (i : Fin K) :
    0 ≤ d i := (hd.pos i).le

/-- Normalized importance vector satisfying $d_1 > \dots > d_K > 0$ and $\sum_{i=1}^K d_i = 1$. -/
def IsNormalizedImportanceVec {K : ℕ} (d : Fin K → ℝ) : Prop :=
  IsImportanceVec d ∧ ∑ i, d i = 1

theorem isNormalizedImportanceVec_def {K : ℕ} (d : Fin K → ℝ) :
    IsNormalizedImportanceVec d = (IsImportanceVec d ∧ ∑ i, d i = 1) := rfl

@[simp, grind =]
theorem isNormalizedImportanceVec_iff {K : ℕ} (d : Fin K → ℝ) :
    IsNormalizedImportanceVec d ↔ IsImportanceVec d ∧ ∑ i, d i = 1 := Iff.rfl

/-- Residual power fraction $\beta_i = \sum_{j > i} \alpha_j$ in undecoded lower layers. -/
def residualPower {K : ℕ} (α : Fin K → ℝ) (i : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (i < ·), α j

theorem residualPower_def {K : ℕ} (α : Fin K → ℝ) (i : Fin K) :
    residualPower α i = ∑ j ∈ Finset.univ.filter (i < ·), α j := rfl

@[simp]
theorem residualPower_last {K : ℕ} (α : Fin (K + 1) → ℝ) :
    residualPower α (Fin.last K) = 0 := by
  rw [residualPower_def]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact absurd hj (not_lt_of_ge (Fin.le_last j))

theorem residualPower_step {K : ℕ} (α : Fin K → ℝ) {i i' : Fin K} (hii' : i'.1 = i.1 + 1) :
    residualPower α i = α i' + residualPower α i' := by
  rw [residualPower_def, residualPower_def]
  have hmem : i' ∈ Finset.univ.filter (i < ·) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  apply Finset.sum_congr
  · ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨hne, hlt⟩
      have hne' : j.1 ≠ i'.1 := fun h ↦ hne (Fin.ext h)
      omega
    · intro hlt
      exact ⟨fun h ↦ by subst h; omega, by omega⟩
  · intro _ _; rfl

theorem residualPower_nonneg {K : ℕ} {α : Fin K → ℝ} (hα : ∀ j, 0 ≤ α j) (i : Fin K) :
    0 ≤ residualPower α i :=
  Finset.sum_nonneg fun j _ ↦ hα j

/-- Threshold-to-average SNR ratio $\theta = \frac{2^R - 1}{P \sigma^2}$. -/
def snrRatio (R P σSq : ℝ) : ℝ :=
  ((2 : ℝ) ^ R - 1) / (P * σSq)

theorem snrRatio_def (R P σSq : ℝ) :
    snrRatio R P σSq = ((2 : ℝ) ^ R - 1) / (P * σSq) := rfl

theorem snrRatio_pos {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) :
    0 < snrRatio R P σSq := by
  rw [snrRatio_def]
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)) (mul_pos hP hσ)

/-- Standard probability simplex $\Delta^{K-1} \subseteq \mathbb{R}^K$, represented canonically
as the set of weight vectors of `Convexity.StdSimplex ℝ (Fin K)`. -/
abbrev probSimplex (K : ℕ) : Set (Fin K → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin K) ↦ ⇑t.weights

theorem mem_probSimplex_iff {K : ℕ} {α : Fin K → ℝ} :
    α ∈ probSimplex K ↔ (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

theorem convex_probSimplex (K : ℕ) : Convex ℝ (probSimplex K) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin K)

theorem isCompact_probSimplex (K : ℕ) : IsCompact (probSimplex K) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).continuous

theorem probSimplex_nonempty {K : ℕ} (hK : 0 < K) : (probSimplex K).Nonempty :=
  ⟨_, ⟨Convexity.StdSimplex.single ⟨0, hK⟩, rfl⟩⟩

theorem le_one_of_mem_probSimplex {K : ℕ} {α : Fin K → ℝ} (hα : α ∈ probSimplex K) (i : Fin K) :
    α i ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hα
  exact hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)

/-- Integer-grid resource-allocation simplex $\Delta_n^{K-1}$ for ORA (`main.tex:1272`). -/
def intSimplex (n K : ℕ) : Set (Fin K → ℝ) :=
  {w ∈ probSimplex K | ∀ i, ∃ k : ℤ, w i * (n : ℝ) = (k : ℝ)}

theorem intSimplex_def (n K : ℕ) :
    intSimplex n K = {w ∈ probSimplex K | ∀ i, ∃ k : ℤ, w i * (n : ℝ) = (k : ℝ)} := rfl

@[simp, grind =]
theorem mem_intSimplex_iff {n K : ℕ} {w : Fin K → ℝ} :
    w ∈ intSimplex n K ↔ w ∈ probSimplex K ∧ ∀ i, ∃ k : ℤ, w i * (n : ℝ) = (k : ℝ) :=
  Iff.rfl

theorem mem_intSimplex_iff_nat {n K : ℕ} {w : Fin K → ℝ} :
    w ∈ intSimplex n K ↔ w ∈ probSimplex K ∧ ∀ i, ∃ k : ℕ, w i * (n : ℝ) = (k : ℝ) := by
  refine and_congr_right fun hw ↦ forall_congr' fun i ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, by
    simpa using hk⟩⟩
  obtain ⟨hw_nn, _⟩ := mem_probSimplex_iff.mp hw
  have hnn : (0 : ℝ) ≤ (z : ℝ) := hz ▸ mul_nonneg (hw_nn i) (Nat.cast_nonneg n)
  have hz0 : 0 ≤ z := by exact_mod_cast hnn
  exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]⟩

/-- Non-negative margin subset $\Delta_+^{K-1}$ of the standard simplex (`main.tex:889`). -/
def pdsPosSimplex (R : ℝ) (K : ℕ) : Set (Fin K → ℝ) :=
  {α ∈ probSimplex K | ∀ i, 0 ≤ α i - ((2 : ℝ) ^ R - 1) * residualPower α i}

theorem pdsPosSimplex_def (R : ℝ) (K : ℕ) :
    pdsPosSimplex R K =
      {α ∈ probSimplex K | ∀ i, 0 ≤ α i - ((2 : ℝ) ^ R - 1) * residualPower α i} := rfl

@[simp, grind =]
theorem mem_pdsPosSimplex_iff {R : ℝ} {K : ℕ} {α : Fin K → ℝ} :
    α ∈ pdsPosSimplex R K ↔
      α ∈ probSimplex K ∧ ∀ i, 0 ≤ α i - ((2 : ℝ) ^ R - 1) * residualPower α i :=
  Iff.rfl

/-- Transformed PDS feasible simplex $\mathcal{S}_K$. -/
def pdsTransformedSimplex (R : ℝ) (K : ℕ) : Set (Fin K → ℝ) :=
  {x : Fin K → ℝ | (∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i = 1) ∧ ∀ j, 0 ≤ x j}

theorem pdsTransformedSimplex_def (R : ℝ) (K : ℕ) :
    pdsTransformedSimplex R K =
      {x : Fin K → ℝ | (∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i = 1) ∧ ∀ j, 0 ≤ x j} := rfl

@[simp, grind =]
theorem mem_pdsTransformedSimplex_iff {R : ℝ} {K : ℕ} {x : Fin K → ℝ} :
    x ∈ pdsTransformedSimplex R K ↔
      (∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i = 1) ∧ ∀ j, 0 ≤ x j := Iff.rfl

theorem le_one_of_mem_pdsTransformedSimplex {R : ℝ} {K : ℕ} {x : Fin K → ℝ} (hR : 0 ≤ R)
    (hx : x ∈ pdsTransformedSimplex R K) (i : Fin K) : x i ≤ 1 := by
  have hpow : 1 ≤ ((2 : ℝ) ^ R) ^ (i : ℕ) :=
    one_le_pow₀ (Real.one_le_rpow (by norm_num) hR)
  have hterm : x i ≤ ((2 : ℝ) ^ R) ^ (i : ℕ) * x i := by
    nlinarith [hx.2 i]
  have hsum : ((2 : ℝ) ^ R) ^ (i : ℕ) * x i ≤ ∑ j : Fin K, ((2 : ℝ) ^ R) ^ (j : ℕ) * x j :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (pow_nonneg (Real.rpow_nonneg zero_le_two R) _) (hx.2 j))
      (Finset.mem_univ i)
  linarith [hx.1]

theorem isCompact_pdsTransformedSimplex {R : ℝ} (hR : 0 ≤ R) (K : ℕ) :
    IsCompact (pdsTransformedSimplex R K) := by
  have hsub : pdsTransformedSimplex R K ⊆ Set.pi Set.univ fun _ : Fin K ↦ Set.Icc 0 1 := by
    intro x hx i _
    exact ⟨hx.2 i, le_one_of_mem_pdsTransformedSimplex hR hx i⟩
  have heq : pdsTransformedSimplex R K =
      {x : Fin K → ℝ | ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i = 1} ∩
        ⋂ j : Fin K, {x : Fin K → ℝ | 0 ≤ x j} := by
    ext x
    simp [mem_pdsTransformedSimplex_iff]
  have hclosed : IsClosed (pdsTransformedSimplex R K) := by
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

end Domains

/-! ### 2. Unimodal function $\psi(y) = y^2 e^{-y}$ and Lambert $W$ root branches -/

section PsiLambert

/-- The unimodal function $\psi(y) = y^2 e^{-y}$ from Section II. -/
def psi (y : ℝ) : ℝ :=
  y ^ 2 * Real.exp (-y)

theorem psi_def (y : ℝ) : psi y = y ^ 2 * Real.exp (-y) := rfl

@[simp, grind =]
theorem psi_zero : psi 0 = 0 := by simp [psi_def]

@[simp]
theorem psi_two : psi 2 = 4 * Real.exp (-2) := by
  rw [psi_def]
  norm_num

theorem psi_nonneg (y : ℝ) : 0 ≤ psi y :=
  mul_nonneg (sq_nonneg y) (Real.exp_pos (-y)).le

theorem psi_pos {y : ℝ} (hy : y ≠ 0) : 0 < psi y :=
  mul_pos (sq_pos_of_ne_zero hy) (Real.exp_pos (-y))

theorem continuous_psi : Continuous psi := by
  rw [show psi = fun y : ℝ ↦ y ^ 2 * Real.exp (-y) from rfl]
  fun_prop

theorem hasDerivAt_psi (y : ℝ) :
    HasDerivAt psi (y * Real.exp (-y) * (2 - y)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    have hm := (hasDerivAt_id' y).mul (hasDerivAt_id' y)
    have hf : ((fun t : ℝ ↦ t) * fun t : ℝ ↦ t) = fun t : ℝ ↦ t ^ 2 := by ext t; dsimp; ring
    have hv : 1 * y + y * 1 = 2 * y := by ring
    rwa [hf, hv] at hm
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_neg y).exp
  have hmul := h1.mul h2
  have hfun : (fun t : ℝ ↦ t ^ 2) * (fun t : ℝ ↦ Real.exp (-t)) = psi := rfl
  have hval : 2 * y * Real.exp (-y) + y ^ 2 * (-Real.exp (-y)) = y * Real.exp (-y) * (2 - y) := by
    ring
  rwa [hfun, hval] at hmul

theorem strictMonoOn_psi_Icc : StrictMonoOn psi (Icc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 2) continuous_psi.continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [(hasDerivAt_psi y).deriv]
  exact mul_pos (mul_pos hy.1 (Real.exp_pos (-y))) (by linarith [hy.2])

theorem strictAntiOn_psi_Ici : StrictAntiOn psi (Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 2) continuous_psi.continuousOn fun y hy ↦ ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_psi y).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith [mem_Ioi.mp hy]) (Real.exp_pos (-y)))
    (by linarith [mem_Ioi.mp hy])

theorem psi_le_four_mul_exp_neg_two {y : ℝ} (hy : 0 ≤ y) :
    psi y ≤ 4 * Real.exp (-2) := by
  rw [← psi_two]
  rcases le_or_gt y 2 with hle | hgt
  · exact strictMonoOn_psi_Icc.monotoneOn ⟨hy, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · exact strictAntiOn_psi_Ici.antitoneOn le_rfl hgt.le hgt.le

theorem psi_lt_four_mul_exp_neg_two {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ 2) :
    psi y < 4 * Real.exp (-2) := by
  rw [← psi_two]
  rcases lt_trichotomy y 2 with hlt | rfl | hgt
  · exact strictMonoOn_psi_Icc ⟨hy, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
  · exact absurd rfl hne
  · exact strictAntiOn_psi_Ici le_rfl hgt.le hgt

theorem tendsto_psi_atTop : Tendsto psi atTop (𝓝 0) :=
  Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2

/-- Principal-branch root $y^-(c) = -2 W_0(-\sqrt{c}/2) \in (0, 2]$ of $\psi(y) = c$. -/
def psiLowerRoot (c : ℝ) : ℝ :=
  -2 * Real.lambertW (-Real.sqrt c / 2)

theorem psiLowerRoot_def (c : ℝ) :
    psiLowerRoot c = -2 * Real.lambertW (-Real.sqrt c / 2) := rfl

/-- Secondary-branch root $y^+(c) = -2 W_{-1}(-\sqrt{c}/2) \in [2, \infty)$ of $\psi(y) = c$. -/
def psiUpperRoot (c : ℝ) : ℝ :=
  -2 * Real.lambertWNeg (-Real.sqrt c / 2)

theorem psiUpperRoot_def (c : ℝ) :
    psiUpperRoot c = -2 * Real.lambertWNeg (-Real.sqrt c / 2) := rfl

private lemma neg_sqrt_div_two_ge {c : ℝ} (hc : c ≤ 4 * Real.exp (-2)) :
    -Real.exp (-1) ≤ -Real.sqrt c / 2 := by
  have h4 : Real.sqrt (4 * Real.exp (-2)) = 2 * Real.exp (-1) := by
    have hsq : 4 * Real.exp (-2) = (2 * Real.exp (-1)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hle : Real.sqrt c ≤ 2 * Real.exp (-1) := h4 ▸ Real.sqrt_le_sqrt hc
  linarith

private lemma neg_sqrt_div_two_gt {c : ℝ} (hc : c < 4 * Real.exp (-2)) :
    -Real.exp (-1) < -Real.sqrt c / 2 := by
  rcases le_or_gt c 0 with hc0 | hcpos
  · rw [Real.sqrt_eq_zero_of_nonpos hc0]
    simpa using neg_lt_zero.mpr (Real.exp_pos (-1))
  · have h4 : Real.sqrt (4 * Real.exp (-2)) = 2 * Real.exp (-1) := by
      have hsq : 4 * Real.exp (-2) = (2 * Real.exp (-1)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hlt : Real.sqrt c < 2 * Real.exp (-1) :=
      h4 ▸ Real.sqrt_lt_sqrt hcpos.le hc
    linarith

@[simp]
theorem psiLowerRoot_four_mul_exp_neg_two :
    psiLowerRoot (4 * Real.exp (-2)) = 2 := by
  have hsq : Real.sqrt (4 * Real.exp (-2)) = 2 * Real.exp (-1) := by
    rw [show 4 * Real.exp (-2) = (2 * Real.exp (-1)) ^ 2 by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num, Real.sqrt_sq (by positivity)]
  rw [psiLowerRoot_def, hsq, show -(2 * Real.exp (-1)) / 2 = -Real.exp (-1) by ring,
    Real.lambertW_neg_exp_neg_one]
  ring

@[simp]
theorem psiUpperRoot_four_mul_exp_neg_two :
    psiUpperRoot (4 * Real.exp (-2)) = 2 := by
  have hsq : Real.sqrt (4 * Real.exp (-2)) = 2 * Real.exp (-1) := by
    rw [show 4 * Real.exp (-2) = (2 * Real.exp (-1)) ^ 2 by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num, Real.sqrt_sq (by positivity)]
  rw [psiUpperRoot_def, hsq, show -(2 * Real.exp (-1)) / 2 = -Real.exp (-1) by ring,
    Real.lambertWNeg_neg_exp_neg_one]
  ring

theorem psiLowerRoot_pos {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 4 * Real.exp (-2)) :
    0 < psiLowerRoot c := by
  rw [psiLowerRoot_def]
  have harg_neg : -Real.sqrt c / 2 < 0 := by
    have := Real.sqrt_pos.mpr hc0
    linarith
  have harg_ge := neg_sqrt_div_two_ge hc
  have hW_neg : Real.lambertW (-Real.sqrt c / 2) < 0 := by
    by_contra hnn
    push Not at hnn
    have := (Real.lambertW_nonneg_iff harg_ge).mp hnn
    linarith
  linarith

theorem psiLowerRoot_le_two {c : ℝ} (hc : c ≤ 4 * Real.exp (-2)) :
    psiLowerRoot c ≤ 2 := by
  rw [psiLowerRoot_def]
  linarith [Real.lambertW_ge_neg_one (neg_sqrt_div_two_ge hc)]

theorem psiLowerRoot_lt_two {c : ℝ} (hc : c < 4 * Real.exp (-2)) :
    psiLowerRoot c < 2 := by
  rw [psiLowerRoot_def]
  linarith [Real.lambertW_neg_one_lt (neg_sqrt_div_two_gt hc)]

theorem two_le_psiUpperRoot {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 4 * Real.exp (-2)) :
    2 ≤ psiUpperRoot c := by
  rw [psiUpperRoot_def]
  have harg_neg : -Real.sqrt c / 2 < 0 := by linarith [Real.sqrt_pos.mpr hc0]
  linarith [Real.lambertWNeg_le_neg_one (neg_sqrt_div_two_ge hc) harg_neg]

theorem two_lt_psiUpperRoot {c : ℝ} (hc0 : 0 < c) (hc : c < 4 * Real.exp (-2)) :
    2 < psiUpperRoot c := by
  rw [psiUpperRoot_def]
  have harg_neg : -Real.sqrt c / 2 < 0 := by linarith [Real.sqrt_pos.mpr hc0]
  linarith [Real.lambertWNeg_lt_neg_one (neg_sqrt_div_two_gt hc) harg_neg]

theorem psi_psiLowerRoot {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 4 * Real.exp (-2)) :
    psi (psiLowerRoot c) = c := by
  rw [psi_def, psiLowerRoot_def]
  have hw := Real.lambertW_mul_exp (neg_sqrt_div_two_ge hc)
  set w := Real.lambertW (-Real.sqrt c / 2)
  have hexp : Real.exp (-(-2 * w)) = (Real.exp w) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq : (-2 * w) ^ 2 * Real.exp (-(-2 * w)) = 4 * (w * Real.exp w) ^ 2 := by
    rw [hexp]
    ring
  rw [hsq, hw]
  calc 4 * (-Real.sqrt c / 2) ^ 2 = (Real.sqrt c) ^ 2 := by ring
    _ = c := Real.sq_sqrt hc0

theorem psi_psiUpperRoot {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 4 * Real.exp (-2)) :
    psi (psiUpperRoot c) = c := by
  rw [psi_def, psiUpperRoot_def]
  have harg_neg : -Real.sqrt c / 2 < 0 := by linarith [Real.sqrt_pos.mpr hc0]
  have hw := Real.lambertWNeg_mul_exp (neg_sqrt_div_two_ge hc) harg_neg
  set w := Real.lambertWNeg (-Real.sqrt c / 2)
  have hexp : Real.exp (-(-2 * w)) = (Real.exp w) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq : (-2 * w) ^ 2 * Real.exp (-(-2 * w)) = 4 * (w * Real.exp w) ^ 2 := by
    rw [hexp]
    ring
  rw [hsq, hw]
  calc 4 * (-Real.sqrt c / 2) ^ 2 = (Real.sqrt c) ^ 2 := by ring
    _ = c := Real.sq_sqrt hc0.le

/-- Exact characterization of positive solutions to $\psi(y) = c$ for $c \in (0, 4 e^{-2})$ via
the principal and secondary Lambert $W$ branches. -/
theorem psi_eq_iff_of_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc : c < 4 * Real.exp (-2))
    {y : ℝ} (hy : 0 < y) :
    psi y = c ↔ y = psiLowerRoot c ∨ y = psiUpperRoot c := by
  constructor
  · intro hpsi
    have hw_eq : (-y / 2) * Real.exp (-y / 2) = -Real.sqrt c / 2 := by
      have hexp : Real.exp (-y) = (Real.exp (-y / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hsq : ((-y / 2) * Real.exp (-y / 2)) ^ 2 = (-Real.sqrt c / 2) ^ 2 := by
        calc ((-y / 2) * Real.exp (-y / 2)) ^ 2
            = (y ^ 2 * Real.exp (-y)) / 4 := by rw [hexp]; ring
          _ = c / 4 := by rw [← psi_def, hpsi]
          _ = (-Real.sqrt c / 2) ^ 2 := by
              rw [show (-Real.sqrt c / 2) ^ 2 = (Real.sqrt c) ^ 2 / 4 by ring, Real.sq_sqrt hc0.le]
      have hneg1 : (-y / 2) * Real.exp (-y / 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
      have hneg2 : -Real.sqrt c / 2 < 0 := by linarith [Real.sqrt_pos.mpr hc0]
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
    have harg_gt := neg_sqrt_div_two_gt hc
    have harg_neg : -Real.sqrt c / 2 < 0 := by linarith [Real.sqrt_pos.mpr hc0]
    rcases (Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt harg_gt harg_neg (-y / 2)).mp hw_eq with
      hW | hWN
    · left; rw [psiLowerRoot_def]; linarith
    · right; rw [psiUpperRoot_def]; linarith
  · rintro (rfl | rfl)
    · exact psi_psiLowerRoot hc0.le hc.le
    · exact psi_psiUpperRoot hc0 hc.le

theorem strictMonoOn_psiLowerRoot :
    StrictMonoOn psiLowerRoot (Icc 0 (4 * Real.exp (-2))) := by
  intro a ha b hb hab
  have hsq : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.1 hab
  have harg : -Real.sqrt b / 2 < -Real.sqrt a / 2 := by linarith
  have hW := Real.lambertW_strictMonoOn (neg_sqrt_div_two_ge hb.2) (neg_sqrt_div_two_ge ha.2) harg
  rw [psiLowerRoot_def, psiLowerRoot_def]
  linarith

theorem continuousOn_psiLowerRoot :
    ContinuousOn psiLowerRoot (Icc 0 (4 * Real.exp (-2))) := by
  rw [show psiLowerRoot = fun c : ℝ ↦ -2 * Real.lambertW (-Real.sqrt c / 2) from rfl]
  refine continuousOn_const.mul (Real.continuousOn_lambertW.comp ?_ ?_)
  · exact (continuous_sqrt.neg.div_const 2).continuousOn
  · intro c hc; exact neg_sqrt_div_two_ge hc.2

theorem strictAntiOn_psiUpperRoot :
    StrictAntiOn psiUpperRoot (Ioc 0 (4 * Real.exp (-2))) := by
  intro a ha b hb hab
  have hsq : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.1.le hab
  have harg : -Real.sqrt b / 2 < -Real.sqrt a / 2 := by linarith
  have hW := Real.lambertWNeg_strictAntiOn
    ⟨neg_sqrt_div_two_ge hb.2, by linarith [Real.sqrt_pos.mpr hb.1]⟩
    ⟨neg_sqrt_div_two_ge ha.2, by linarith [Real.sqrt_pos.mpr ha.1]⟩ harg
  rw [psiUpperRoot_def, psiUpperRoot_def]
  linarith

theorem continuousOn_psiUpperRoot :
    ContinuousOn psiUpperRoot (Ioc 0 (4 * Real.exp (-2))) := by
  rw [show psiUpperRoot = fun c : ℝ ↦ -2 * Real.lambertWNeg (-Real.sqrt c / 2) from rfl]
  refine continuousOn_const.mul (Real.continuousOn_lambertWNeg.comp ?_ ?_)
  · exact (continuous_sqrt.neg.div_const 2).continuousOn
  · intro c hc
    exact ⟨neg_sqrt_div_two_ge hc.2, by linarith [Real.sqrt_pos.mpr hc.1]⟩

end PsiLambert

/-! ### 3. PDS and ORA asymptotic thresholds and objective functions -/

section AsymptoticObjectives

/-- Layer-$i$ outage threshold $\tau_i \in \mathrm{EReal}$ for PDS. -/
def pdsThreshold {K : ℕ} (P R : ℝ) (α : Fin K → ℝ) (i : Fin K) : EReal :=
  if 0 < α i - ((2 : ℝ) ^ R - 1) * residualPower α i then
    ((((2 : ℝ) ^ R - 1) / (P * (α i - ((2 : ℝ) ^ R - 1) * residualPower α i)) : ℝ) : EReal)
  else ⊤

theorem pdsThreshold_def {K : ℕ} (P R : ℝ) (α : Fin K → ℝ) (i : Fin K) :
    pdsThreshold P R α i =
      if 0 < α i - ((2 : ℝ) ^ R - 1) * residualPower α i then
        ((((2 : ℝ) ^ R - 1) / (P * (α i - ((2 : ℝ) ^ R - 1) * residualPower α i)) : ℝ) : EReal)
      else ⊤ := rfl

theorem pdsThreshold_eq_top_iff {K : ℕ} {P R : ℝ} {α : Fin K → ℝ} {i : Fin K} :
    pdsThreshold P R α i = ⊤ ↔ α i - ((2 : ℝ) ^ R - 1) * residualPower α i ≤ 0 := by
  rw [pdsThreshold_def]
  split_ifs with h
  · simp [EReal.coe_ne_top, not_le.mpr h]
  · simp [not_lt.mp h]

theorem pdsThreshold_lt_top_iff {K : ℕ} {P R : ℝ} {α : Fin K → ℝ} {i : Fin K} :
    pdsThreshold P R α i < ⊤ ↔ 0 < α i - ((2 : ℝ) ^ R - 1) * residualPower α i := by
  rw [lt_top_iff_ne_top, Ne, pdsThreshold_eq_top_iff, not_le]

/-- Extended exponential outage survival $\exp(-t / \sigma^2)$ for $t \in \mathrm{EReal}$ (vanishing
at $t = \top$). -/
def erealExpNegDiv (t : EReal) (σSq : ℝ) : ℝ :=
  match t with
  | ⊤ => 0
  | ⊥ => 0
  | (x : ℝ) => Real.exp (-x / σSq)

theorem erealExpNegDiv_def (t : EReal) (σSq : ℝ) :
    erealExpNegDiv t σSq =
      match t with
      | ⊤ => 0
      | ⊥ => 0
      | (x : ℝ) => Real.exp (-x / σSq) := rfl

@[simp, grind =]
theorem erealExpNegDiv_top (σSq : ℝ) : erealExpNegDiv ⊤ σSq = 0 := rfl

@[simp, grind =]
theorem erealExpNegDiv_coe (x σSq : ℝ) :
    erealExpNegDiv (x : EReal) σSq = Real.exp (-x / σSq) := rfl

theorem erealExpNegDiv_nonneg (t : EReal) (σSq : ℝ) : 0 ≤ erealExpNegDiv t σSq := by
  cases t with
  | bot => exact le_rfl
  | top => exact le_rfl
  | coe x => exact (Real.exp_pos _).le

theorem antitoneOn_erealExpNegDiv {σSq : ℝ} (hσ : 0 < σSq) :
    AntitoneOn (fun t : EReal ↦ erealExpNegDiv t σSq) (Ici (0 : EReal)) := by
  intro a ha b hb hab
  cases a with
  | bot => exact absurd ha (by simp)
  | top =>
    have : b = ⊤ := top_le_iff.mp hab
    subst this; exact le_rfl
  | coe x =>
    cases b with
    | bot => exact absurd hb (by simp)
    | top => exact (Real.exp_pos _).le
    | coe y =>
      simp only [erealExpNegDiv_coe]
      have hxy : x ≤ y := EReal.coe_le_coe_iff.mp hab
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (neg_le_neg hxy) hσ.le

/-- Prefix maximum $\max_{j \le i} \tau_j$ in `EReal`. -/
def prefixMaxThreshold {K : ℕ} (P R : ℝ) (α : Fin K → ℝ) (i : Fin K) : EReal :=
  (Finset.univ.filter (· ≤ i)).sup' ⟨i, by simp⟩ (pdsThreshold P R α)

theorem prefixMaxThreshold_def {K : ℕ} (P R : ℝ) (α : Fin K → ℝ) (i : Fin K) :
    prefixMaxThreshold P R α i =
      (Finset.univ.filter (· ≤ i)).sup' ⟨i, by simp⟩ (pdsThreshold P R α) := rfl

theorem le_prefixMaxThreshold_self {K : ℕ} (P R : ℝ) (α : Fin K → ℝ) (i : Fin K) :
    pdsThreshold P R α i ≤ prefixMaxThreshold P R α i :=
  Finset.le_sup' (pdsThreshold P R α) (by simp)

/-- Asymptotic PDS objective with prefix-maximum thresholds:
$\sum_{i=1}^K \exp(-\max\{\tau_1, \dots, \tau_i\} / \sigma^2) d_i$. -/
def pdsAsympPrefixObj {K : ℕ} (P R σSq : ℝ) (d α : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, erealExpNegDiv (prefixMaxThreshold P R α i) σSq * d i

theorem pdsAsympPrefixObj_def {K : ℕ} (P R σSq : ℝ) (d α : Fin K → ℝ) :
    pdsAsympPrefixObj P R σSq d α =
      ∑ i : Fin K, erealExpNegDiv (prefixMaxThreshold P R α i) σSq * d i := rfl

/-- Un-maxed asymptotic PDS objective:
$\sum_{i=1}^K \exp(-\tau_i / \sigma^2) d_i$. -/
def pdsAsympObj {K : ℕ} (P R σSq : ℝ) (d α : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, erealExpNegDiv (pdsThreshold P R α i) σSq * d i

theorem pdsAsympObj_def {K : ℕ} (P R σSq : ℝ) (d α : Fin K → ℝ) :
    pdsAsympObj P R σSq d α =
      ∑ i : Fin K, erealExpNegDiv (pdsThreshold P R α i) σSq * d i := rfl

/-- Single-layer transformed PDS gain $g(x) = \exp(-\theta / x)$ for $x > 0$ and $0$ for $x \le
0$. -/
def pdsLayerGain (θ x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-θ / x) else 0

theorem pdsLayerGain_def (θ x : ℝ) :
    pdsLayerGain θ x = if 0 < x then Real.exp (-θ / x) else 0 := rfl

@[simp, grind =]
theorem pdsLayerGain_of_nonpos {θ x : ℝ} (hx : x ≤ 0) : pdsLayerGain θ x = 0 := by
  rw [pdsLayerGain_def]
  split_ifs
  · linarith
  · rfl

theorem pdsLayerGain_of_pos {θ x : ℝ} (hx : 0 < x) :
    pdsLayerGain θ x = Real.exp (-θ / x) := by
  rw [pdsLayerGain_def]
  split_ifs
  rfl

theorem pdsLayerGain_nonneg (θ x : ℝ) : 0 ≤ pdsLayerGain θ x := by
  rw [pdsLayerGain_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem continuous_pdsLayerGain {θ : ℝ} (hθ : 0 < θ) : Continuous (pdsLayerGain θ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ (pdsLayerGain_of_nonpos hy.le).symm)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hpos : Tendsto (fun y : ℝ ↦ Real.exp (-θ / y)) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun y : ℝ ↦ -θ * y⁻¹) (𝓝[>] 0) atBot :=
        (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hθ)).mpr tendsto_inv_nhdsGT_zero
      refine (Real.tendsto_exp_atBot.comp hdiv).congr fun y ↦ ?_
      dsimp
      rw [neg_div, div_eq_mul_inv, neg_mul]
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpos ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases le_or_gt y 0 with hy0 | hy0
    · simpa [pdsLayerGain_of_nonpos hy0, pdsLayerGain_of_nonpos le_rfl] using hε
    · simpa [pdsLayerGain_of_pos hy0, pdsLayerGain_of_nonpos le_rfl] using hball hy0 hy
  · have hc : ContinuousAt (fun y : ℝ ↦ Real.exp (-θ / y)) x :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hx.ne')
    exact hc.congr (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
      (pdsLayerGain_of_pos hy).symm)

/-- Transformed PDS asymptotic objective $G(\vec{x}) = \sum_{i=1}^K g(x_i) d_i$. -/
def pdsTransformedObj {K : ℕ} (θ : ℝ) (d x : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, pdsLayerGain θ (x i) * d i

theorem pdsTransformedObj_def {K : ℕ} (θ : ℝ) (d x : Fin K → ℝ) :
    pdsTransformedObj θ d x = ∑ i : Fin K, pdsLayerGain θ (x i) * d i := rfl

theorem continuous_pdsTransformedObj {K : ℕ} {θ : ℝ} (hθ : 0 < θ) (d : Fin K → ℝ) :
    Continuous (pdsTransformedObj θ d) := by
  have hterm : ∀ i : Fin K, Continuous (fun x : Fin K → ℝ ↦ pdsLayerGain θ (x i) * d i) :=
    fun i ↦ ((continuous_pdsLayerGain hθ).comp (continuous_apply i)).mul continuous_const
  rw [show pdsTransformedObj θ d =
      fun x : Fin K → ℝ ↦ ∑ i : Fin K, pdsLayerGain θ (x i) * d i from rfl]
  fun_prop

/-- Single-layer ORA asymptotic gain $t(v) = \exp(-\frac{2^{R/v} - 1}{2^R - 1}\theta)$ for $v > 0$
and $0$ for $v \le 0$ (`main.tex:1328`). -/
def oraLayerGain (R θ v : ℝ) : ℝ :=
  if 0 < v then Real.exp (-(((2 : ℝ) ^ (R / v) - 1) / ((2 : ℝ) ^ R - 1)) * θ) else 0

theorem oraLayerGain_def (R θ v : ℝ) :
    oraLayerGain R θ v =
      if 0 < v then Real.exp (-(((2 : ℝ) ^ (R / v) - 1) / ((2 : ℝ) ^ R - 1)) * θ) else 0 := rfl

@[simp, grind =]
theorem oraLayerGain_of_nonpos {R θ v : ℝ} (hv : v ≤ 0) : oraLayerGain R θ v = 0 := by
  rw [oraLayerGain_def]
  split_ifs
  · linarith
  · rfl

theorem oraLayerGain_of_pos {R θ v : ℝ} (hv : 0 < v) :
    oraLayerGain R θ v = Real.exp (-(((2 : ℝ) ^ (R / v) - 1) / ((2 : ℝ) ^ R - 1)) * θ) := by
  rw [oraLayerGain_def]
  split_ifs
  rfl

theorem oraLayerGain_nonneg (R θ v : ℝ) : 0 ≤ oraLayerGain R θ v := by
  rw [oraLayerGain_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem continuous_oraLayerGain {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    Continuous (oraLayerGain R θ) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) v).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hv) fun y hy ↦ (oraLayerGain_of_nonpos hy.le).symm)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hden_pos : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
    have hdiv_top : Tendsto (fun y : ℝ ↦ R * y⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_const_mul_atTop_iff_pos tendsto_inv_nhdsGT_zero).mpr hR
    have hrpow_top : Tendsto (fun y : ℝ ↦ (2 : ℝ) ^ (R / y)) (𝓝[>] 0) atTop := by
      refine ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hdiv_top).congr fun y ↦ ?_
      dsimp
      rw [div_eq_mul_inv]
    have hlin_bot : Tendsto (fun y : ℝ ↦
        -(((2 : ℝ) ^ (R / y) - 1) / ((2 : ℝ) ^ R - 1)) * θ) (𝓝[>] 0) atBot := by
      have h1 : Tendsto (fun y : ℝ ↦ ((2 : ℝ) ^ (R / y) - 1) * (θ / ((2 : ℝ) ^ R - 1)))
          (𝓝[>] 0) atTop :=
        (hrpow_top.atTop_add tendsto_const_nhds).atTop_mul_const (div_pos hθ hden_pos)
      refine (tendsto_neg_atTop_atBot.comp h1).congr fun y ↦ ?_
      dsimp
      ring
    have hpos : Tendsto (fun y : ℝ ↦
        Real.exp (-(((2 : ℝ) ^ (R / y) - 1) / ((2 : ℝ) ^ R - 1)) * θ)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin_bot
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpos ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases le_or_gt y 0 with hy0 | hy0
    · simpa [oraLayerGain_of_nonpos hy0, oraLayerGain_of_nonpos le_rfl] using hε
    · simpa [oraLayerGain_of_pos hy0, oraLayerGain_of_nonpos le_rfl] using hball hy0 hy
  · have hc : ContinuousAt (fun y : ℝ ↦
        Real.exp (-(((2 : ℝ) ^ (R / y) - 1) / ((2 : ℝ) ^ R - 1)) * θ)) v := by
      have hr : ContinuousAt (fun y : ℝ ↦ (2 : ℝ) ^ (R / y)) v :=
        (Real.continuousAt_const_rpow (by norm_num)).comp
          (continuousAt_const.div continuousAt_id hv.ne')
      exact Real.continuous_exp.continuousAt.comp
        ((((hr.sub continuousAt_const).div_const _).neg).mul continuousAt_const)
    exact hc.congr (Filter.eventually_of_mem (Ioi_mem_nhds hv) fun y hy ↦
      (oraLayerGain_of_pos hy).symm)

/-- Asymptotic ORA objective $T(\vec{v}) = \sum_{i=1}^K t(v_i) d_i$. -/
def oraAsympObj {K : ℕ} (R θ : ℝ) (d v : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, oraLayerGain R θ (v i) * d i

theorem oraAsympObj_def {K : ℕ} (R θ : ℝ) (d v : Fin K → ℝ) :
    oraAsympObj R θ d v = ∑ i : Fin K, oraLayerGain R θ (v i) * d i := rfl

theorem continuous_oraAsympObj {K : ℕ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (d : Fin K → ℝ) :
    Continuous (oraAsympObj R θ d) := by
  have hterm : ∀ i : Fin K, Continuous (fun v : Fin K → ℝ ↦ oraLayerGain R θ (v i) * d i) :=
    fun i ↦ ((continuous_oraLayerGain hR hθ).comp (continuous_apply i)).mul continuous_const
  rw [show oraAsympObj R θ d =
      fun v : Fin K → ℝ ↦ ∑ i : Fin K, oraLayerGain R θ (v i) * d i from rfl]
  fun_prop

end AsymptoticObjectives

end Papers.arxiv_2602_24225
