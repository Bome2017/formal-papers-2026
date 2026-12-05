module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22073.VarianceAsymptotics
public import Papers.arxiv_2610_22073.ScaleDecomposition

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Tail Estimates for Scale Components (Propositions 2.7 and 2.8, part 1)

Formalizes the finite-Rademacher tail bounds of Section 2.1 of `arXiv:2610.22073`:

- `rademacher_finset_tail`, `rademacher_finset_integral_sq`, `rademacher_finset_integral_cexp_mul`,
  `rademacher_finset_sixth_moment_le`, `rademacher_finset_tail_of_le`: Hoeffding tail, variance,
  characteristic function, and sixth-moment bounds for finite Rademacher combinations indexed by
  `Finset ((k : ℕ) × ℕ)`.
- `prop_small_and_large` (**Proposition 2.7**, `\label{prop: small and large}`): super-polynomial
  tail decay `o(n⁻²)` for `|I(n) + III(n)|` at scales `√n · b_n` with `b_n √(log₂ log₂ n) → ∞`.
- `prop_middle_tail` (**Proposition 2.8**, part 1, `\label{prop: middle}`): super-polynomial
  tail decay `o(n⁻²)` for `|II(n) - ∑_{j=1}^n Z_j|` at scales `√n · b_n` with
  `b_n √(log₂ log₂ n / lg₃ n) → ∞`.

## Main declarations

- `Papers.«arxiv-2610.22073».rademacher_finset_tail`
- `Papers.«arxiv-2610.22073».rademacher_finset_tail_of_le`
- `Papers.«arxiv-2610.22073».rademacher_finset_integral_sq`
- `Papers.«arxiv-2610.22073».rademacher_finset_integral_cexp_mul`
- `Papers.«arxiv-2610.22073».rademacher_finset_sixth_moment_le`
- `Papers.«arxiv-2610.22073».prop_small_and_large`
- `Papers.«arxiv-2610.22073».prop_middle_tail`

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 2.1 Proposition 2.7 (lines 290–398): `prop_small_and_large`.
- Section 2.1 Proposition 2.8, first claim (lines 298–484): `prop_middle_tail`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_22073

/-! ### 1. Finite Rademacher Linear Combinations on `KosloffVolnyRademacherFamily` -/

section RademacherFinset

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

private lemma rademacher_finset_indep_and_rad
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    (s : Finset (Σ _ : ℕ, ℕ)) (hs : ∀ p ∈ s, p.2 ≤ 2 * dSeq p.1 + pSeq p.1) :
    iIndepFun (fun p : s ↦ fam.hBar p.1.1 ∘ T^[p.1.2]) μ ∧
      ∀ p : s, IsRademacher (fun x ↦ fam.hBar p.1.1 (T^[p.1.2] x)) μ :=
  ⟨fam.iIndepFun_of_injOn s Sigma.fst Sigma.snd hs
    (fun p₁ _ p₂ _ h ↦ by rcases p₁ with ⟨k₁, j₁⟩; rcases p₂ with ⟨k₂, j₂⟩; cases h; rfl),
   fun p ↦ fam.isRademacher_shift hT p.1.1 p.1.2⟩

private lemma rademacher_finset_sum_coe_sort
    (fam : KosloffVolnyRademacherFamily T μ) (s : Finset (Σ _ : ℕ, ℕ))
    (w : (Σ _ : ℕ, ℕ) → ℝ) (x : X) :
    (∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) =
      ∑ p : s, w p.1 * fam.hBar p.1.1 (T^[p.1.2] x) :=
  (Finset.sum_coe_sort s (fun p ↦ w p * fam.hBar p.1 (T^[p.2] x))).symm

lemma rademacher_finset_tail [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    (s : Finset (Σ _ : ℕ, ℕ)) (hs : ∀ p ∈ s, p.2 ≤ 2 * dSeq p.1 + pSeq p.1)
    (w : (Σ _ : ℕ, ℕ) → ℝ) {t : ℝ} (ht : 0 < t) :
    μ {x | t < |∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ∑ p ∈ s, w p ^ 2))) := by
  obtain ⟨hind, hrad⟩ := rademacher_finset_indep_and_rad fam hT s hs
  have hw_eq : (∑ p ∈ s, w p ^ 2) = ∑ p : s, w p.1 ^ 2 :=
    (Finset.sum_coe_sort s (fun p ↦ w p ^ 2)).symm
  simp_rw [rademacher_finset_sum_coe_sort fam s w, hw_eq]
  exact hoeffding_rademacher_sum hind (fun p _ ↦ hrad p) (fun p : s ↦ w p.1) ht

lemma rademacher_finset_integral_sq [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    (s : Finset (Σ _ : ℕ, ℕ)) (hs : ∀ p ∈ s, p.2 ≤ 2 * dSeq p.1 + pSeq p.1)
    (w : (Σ _ : ℕ, ℕ) → ℝ) :
    ∫ x, (∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) ^ 2 ∂μ = ∑ p ∈ s, w p ^ 2 := by
  obtain ⟨hind, hrad⟩ := rademacher_finset_indep_and_rad fam hT s hs
  have hw_eq : (∑ p ∈ s, w p ^ 2) = ∑ p : s, w p.1 ^ 2 :=
    (Finset.sum_coe_sort s (fun p ↦ w p ^ 2)).symm
  simp_rw [rademacher_finset_sum_coe_sort fam s w, hw_eq]
  exact integral_sq_sum_rademacher hind (fun p _ ↦ hrad p) (fun p : s ↦ w p.1)

lemma rademacher_finset_integral_cexp_mul
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    (s : Finset (Σ _ : ℕ, ℕ)) (hs : ∀ p ∈ s, p.2 ≤ 2 * dSeq p.1 + pSeq p.1)
    (w : (Σ _ : ℕ, ℕ) → ℝ) (t : ℝ) :
    ∫ x, Complex.exp (Complex.I * ((∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) * t : ℝ)) ∂μ =
      ∏ p ∈ s, (Real.cos (w p * t) : ℂ) := by
  obtain ⟨hind, hrad⟩ := rademacher_finset_indep_and_rad fam hT s hs
  have hprod_eq : (∏ p ∈ s, (Real.cos (w p * t) : ℂ)) =
      ∏ p : s, (Real.cos (w p.1 * t) : ℂ) :=
    (Finset.prod_coe_sort s (fun p ↦ (Real.cos (w p * t) : ℂ))).symm
  have hcexp : ∀ x,
      Complex.exp (Complex.I * ((∑ p : s, w p.1 * fam.hBar p.1.1 (T^[p.1.2] x)) * t : ℝ)) =
        Complex.exp (Complex.I * ↑t * ↑(∑ p : s, w p.1 * fam.hBar p.1.1 (T^[p.1.2] x))) := by
    intro x; congr 1; push_cast; ring
  simp_rw [rademacher_finset_sum_coe_sort fam s w, hprod_eq, hcexp]
  exact integral_cexp_sum_rademacher hind (fun p _ ↦ hrad p) (fun p : s ↦ w p.1) t

private lemma sixth_moment_rademacher_fintype_le {ι : Type*} [Fintype ι]
    [IsProbabilityMeasure μ] {Y : ι → X → ℝ} (hind : iIndepFun Y μ)
    (hrad : ∀ i, IsRademacher (Y i) μ) (w : ι → ℝ) :
    ∫ x, (∑ i : ι, w i * Y i x) ^ 6 ∂μ ≤ 15 * (∑ i : ι, w i ^ 2) ^ 3 := by
  have habs6 : ∀ y : ℝ, y ^ (6 : ℕ) = |y| ^ 6 := fun y ↦ by
    have : (6 : ℕ) = 2 * 3 := rfl
    rw [this, pow_mul, ← sq_abs, ← pow_mul]
  have hfun6 : (fun x ↦ (∑ i : ι, w i * Y i x) ^ 6) =
      (fun x ↦ |∑ i : ι, w i * Y i x| ^ 6) :=
    funext fun x ↦ habs6 _
  rw [hfun6]
  exact sixth_moment_rademacher_sum_le hind (fun i _ ↦ hrad i) w

lemma rademacher_finset_sixth_moment_le [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    (s : Finset (Σ _ : ℕ, ℕ)) (hs : ∀ p ∈ s, p.2 ≤ 2 * dSeq p.1 + pSeq p.1)
    (w : (Σ _ : ℕ, ℕ) → ℝ) :
    ∫ x, (∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) ^ 6 ∂μ ≤
      15 * (∑ p ∈ s, w p ^ 2) ^ 3 := by
  obtain ⟨hind, hrad⟩ := rademacher_finset_indep_and_rad fam hT s hs
  have hw_eq : (∑ p ∈ s, w p ^ 2) = ∑ p : s, w p.1 ^ 2 :=
    (Finset.sum_coe_sort s (fun p ↦ w p ^ 2)).symm
  simp_rw [rademacher_finset_sum_coe_sort fam s w, hw_eq]
  exact sixth_moment_rademacher_fintype_le hind hrad (fun p : s ↦ w p.1)

/-- Tail bound for a finite Rademacher linear combination under any variance upper bound
`V' > 0`. -/
lemma rademacher_finset_tail_of_le [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    (s : Finset (Σ _ : ℕ, ℕ)) (hs : ∀ p ∈ s, p.2 ≤ 2 * dSeq p.1 + pSeq p.1)
    (w : (Σ _ : ℕ, ℕ) → ℝ) {V' t : ℝ} (ht : 0 < t) (_hV' : 0 < V')
    (hvar : ∑ p ∈ s, w p ^ 2 ≤ V') :
    μ {x | t < |∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * V'))) := by
  by_cases hV0 : ∑ p ∈ s, w p ^ 2 = 0
  · have hw0 : ∀ p ∈ s, w p = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ sq_nonneg (w p))] at hV0
      intro p hp; exact sq_eq_zero_iff.mp (hV0 p hp)
    have hemp : {x | t < |∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)|} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [Finset.sum_eq_zero (fun p hp ↦ by simp [hw0 p hp]), abs_zero]
      exact ht.le
    rw [hemp, measure_empty]
    simp
  · have hV_pos : 0 < ∑ p ∈ s, w p ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun p _ ↦ sq_nonneg (w p)) (Ne.symm hV0)
    refine (rademacher_finset_tail fam hT s hs w ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : t ^ 2 / (2 * V') ≤ t ^ 2 / (2 * ∑ p ∈ s, w p ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    have hexp_le : -t ^ 2 / (2 * ∑ p ∈ s, w p ^ 2) ≤ -t ^ 2 / (2 * V') := by
      rw [neg_div, neg_div]
      exact neg_le_neg hdiv
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

end RademacherFinset

/-! ### 2. Proposition 2.7: Tail Bounds for `I(n)` and `III(n)` -/

section SmallAndLarge

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

private noncomputable def highScaleWeight (n k j : ℕ) : ℝ :=
  if j ≤ n - 1 then (j : ℝ) * alphaSeq k
  else if j ≤ pSeq k then (n : ℝ) * alphaSeq k
  else ((n + pSeq k - j : ℕ) : ℝ) * alphaSeq k

private lemma highScaleWeight_sq_le {n k j : ℕ} (hk : 2 ≤ k)
    (hj : j ∈ Finset.Icc 1 (n + pSeq k - 1)) :
    (highScaleWeight n k j) ^ 2 ≤ ((n : ℝ) * alphaSeq k) ^ 2 := by
  rw [Finset.mem_Icc] at hj
  have ha_nn : 0 ≤ alphaSeq k := by
    rw [alphaSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    positivity
  have hw_nonneg : 0 ≤ highScaleWeight n k j := by
    dsimp [highScaleWeight]; split_ifs <;> positivity
  have hw_le : highScaleWeight n k j ≤ (n : ℝ) * alphaSeq k := by
    dsimp [highScaleWeight]
    split_ifs with h1 h2
    · refine mul_le_mul_of_nonneg_right ?_ ha_nn
      exact_mod_cast (show j ≤ n by omega)
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_right ?_ ha_nn
      exact_mod_cast (show n + pSeq k - j ≤ n by omega)
  exact pow_le_pow_left₀ hw_nonneg hw_le 2

private lemma fiberwise_sum_image {α β : Type*} [DecidableEq β]
    (s : Finset α) (φ : α → β) (wBase : α → ℝ) (g : β → ℝ) :
    ∑ p ∈ s.image φ, (∑ q ∈ s.filter (fun q ↦ φ q = p), wBase q) * g p =
      ∑ q ∈ s, wBase q * g (φ q) := by
  have hfib : ∑ p ∈ s.image φ, (∑ q ∈ s.filter (fun q ↦ φ q = p), wBase q) * g p =
      ∑ p ∈ s.image φ, ∑ q ∈ s.filter (fun q ↦ φ q = p), wBase q * g (φ q) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2]
  rw [hfib, Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem φ hq)
    (fun q ↦ wBase q * g (φ q))]

private lemma partITrunc_tail_le :
    ∃ (C_I : ℝ) (N_I : ℕ), 0 < C_I ∧ 16 ≤ N_I ∧
      ∀ {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
        (fam : KosloffVolnyRademacherFamily T μ), MeasurePreserving T μ μ →
        ∀ {n K : ℕ}, N_I ≤ n → ∀ {t : ℝ}, 0 < t →
        μ {x | t < |partITrunc fam T n K x|} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
            (2 * (C_I * (n : ℝ) / (log2 n * log2 (log2 n)))))) := by
  obtain ⟨C_hi, N_hi, hChi_pos, hChi⟩ := high_scale_coeff_sum_le
  refine ⟨8 * C_hi, max 16 N_hi, by positivity, le_max_left _ _, ?_⟩
  intro X _ T μ _ fam hT n K hn t ht
  have hn16 : 16 ≤ n := (le_max_left 16 N_hi).trans hn
  have hn_hi : N_hi ≤ n := (le_max_right 16 N_hi).trans hn
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  let sK : Finset ℕ := (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k)
  let sBase := sK.sigma (fun k ↦ (Finset.Icc 1 (n + pSeq k - 1)) ×ˢ ({false, true} : Finset Bool))
  let φ : ((k : ℕ) × ℕ × Bool) → (k : ℕ) × ℕ :=
    fun q ↦ ⟨q.1, if q.2.2 then q.2.1 + dSeq q.1 else q.2.1⟩
  let wBase : ((k : ℕ) × ℕ × Bool) → ℝ :=
    fun q ↦ if q.2.2 then -highScaleWeight n q.1 q.2.1 else highScaleWeight n q.1 q.2.1
  let w : ((k : ℕ) × ℕ) → ℝ :=
    fun p ↦ ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q
  have hpart_eq : ∀ x, partITrunc fam T n K x =
      ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) := by
    intro x
    have hsum_img : ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) =
        ∑ q ∈ sBase, wBase q * fam.hBar q.1 (T^[if q.2.2 then q.2.1 + dSeq q.1 else q.2.1] x) :=
      fiberwise_sum_image sBase φ wBase (fun p ↦ fam.hBar p.1 (T^[p.2] x))
    rw [hsum_img, partITrunc_def]
    dsimp [sBase, sK]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [birkhoffSum_specialTerm_of_lt_pSeq fam T hk.1.1 hk.2 x, Finset.sum_product]
    have hsplit_Icc : Finset.Icc 1 (n + pSeq k - 1) =
        (Finset.Icc 1 (n - 1) ∪ Finset.Icc n (pSeq k)) ∪
          Finset.Icc (pSeq k + 1) (n + pSeq k - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsplit_Icc,
      Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_union] at hj1 hj2; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc] at hj1 hj2; omega)]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hj_le : j ≤ n - 1 := hj.2
        simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
          Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, highScaleWeight,
          hj_le]
        ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hj_not_le : ¬ (j ≤ n - 1) := by omega
        have hj_le_p : j ≤ pSeq k := hj.2
        simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
          Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, highScaleWeight,
          hj_not_le, hj_le_p]
        ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_not_le1 : ¬ (j ≤ n - 1) := by omega
      have hj_not_le2 : ¬ (j ≤ pSeq k) := by omega
      simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
        Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, highScaleWeight,
        hj_not_le1, hj_not_le2]
      ring
  have hs_bnd : ∀ p ∈ sBase.image φ, p.2 ≤ 2 * dSeq p.1 + pSeq p.1 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [sBase, Finset.mem_sigma, sK, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_product] at hq
    have hp_lt_d : pSeq q.1 < dSeq q.1 := pSeq_lt_dSeq hq.1.1.1
    dsimp [φ]
    split_ifs <;> omega
  have hvar : ∑ p ∈ sBase.image φ, w p ^ 2 ≤
      (8 * C_hi) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have hw_sq : ∑ p ∈ sBase.image φ, w p ^ 2 ≤ 2 * ∑ q ∈ sBase, wBase q ^ 2 := by
      have hfib_le : ∀ p ∈ sBase.image φ,
          w p ^ 2 ≤ 2 * ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q ^ 2 := by
        intro p _
        dsimp [w]
        let F := sBase.filter (fun q ↦ φ q = p)
        let a : (k : ℕ) × ℕ × Bool := ⟨p.1, p.2, false⟩
        let b : (k : ℕ) × ℕ × Bool := ⟨p.1, p.2 - dSeq p.1, true⟩
        have hsub2 : F ⊆ ({a, b} : Finset ((k : ℕ) × ℕ × Bool)) := by
          intro q hq
          have hφq : φ q = p := (Finset.mem_filter.mp hq).2
          have hk_eq : q.1 = p.1 := congrArg (fun r : (k : ℕ) × ℕ ↦ r.1) hφq
          have ht_eq : (if q.2.2 then q.2.1 + dSeq q.1 else q.2.1) = p.2 :=
            congrArg (fun r : (k : ℕ) × ℕ ↦ r.2) hφq
          rcases q with ⟨k', j', b'⟩
          dsimp only at hk_eq ht_eq
          subst hk_eq
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases b'
          · simp only [Bool.false_eq_true, ite_false] at ht_eq
            subst ht_eq; exact Or.inl rfl
          · simp only [ite_true] at ht_eq
            have hj_eq : j' = p.2 - dSeq p.1 := by omega
            subst hj_eq; exact Or.inr rfl
        let g : ((k : ℕ) × ℕ × Bool) → ℝ := fun q ↦ if q ∈ F then wBase q else 0
        have hab : a ≠ b := by
          intro h; have := congrArg (fun r : (k : ℕ) × ℕ × Bool ↦ r.2.2) h; simp [a, b] at this
        have hsum_F : ∑ q ∈ F, wBase q = g a + g b := by
          have h1 : ∑ q ∈ F, wBase q = ∑ q ∈ ({a, b} : Finset ((k : ℕ) × ℕ × Bool)), g q := by
            rw [← Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun q hq ↦ ?_
              simp [g, hq]
            · intro q _ hq
              simp [g, hq]
          rw [h1, Finset.sum_pair hab]
        have hsum_F_sq : ∑ q ∈ F, wBase q ^ 2 = g a ^ 2 + g b ^ 2 := by
          have h1 : ∑ q ∈ F, wBase q ^ 2 =
              ∑ q ∈ ({a, b} : Finset ((k : ℕ) × ℕ × Bool)), g q ^ 2 := by
            rw [← Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun q hq ↦ ?_
              simp [g, hq]
            · intro q _ hq
              simp [g, hq]
          rw [h1, Finset.sum_pair hab]
        rw [hsum_F, hsum_F_sq]
        nlinarith [sq_nonneg (g a - g b)]
      calc ∑ p ∈ sBase.image φ, w p ^ 2
          ≤ ∑ p ∈ sBase.image φ,
              2 * ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q ^ 2 :=
            Finset.sum_le_sum hfib_le
        _ = 2 * ∑ p ∈ sBase.image φ,
              ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q ^ 2 := by
            rw [← Finset.mul_sum]
        _ = 2 * ∑ q ∈ sBase, wBase q ^ 2 := by
            rw [Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem φ hq)]
    refine hw_sq.trans ?_
    dsimp [sBase, sK]
    rw [Finset.sum_sigma]
    have hk_le : ∀ k ∈ (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k),
        ∑ x ∈ Finset.Icc 1 (n + pSeq k - 1) ×ˢ ({false, true} : Finset Bool), wBase ⟨k, x⟩ ^ 2 ≤
          4 * (n : ℝ) ^ 2 * ((pSeq k : ℝ) * alphaSeq k ^ 2) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.sum_product]
      have hinner : ∑ j ∈ Finset.Icc 1 (n + pSeq k - 1),
          ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨k, j, b⟩ ^ 2 ≤
          ∑ _ ∈ Finset.Icc 1 (n + pSeq k - 1), 2 * ((n : ℝ) * alphaSeq k) ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
          Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, neg_sq]
        have hsq := highScaleWeight_sq_le hk.1.1 hj
        linarith
      calc ∑ j ∈ Finset.Icc 1 (n + pSeq k - 1),
              ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨k, j, b⟩ ^ 2
          ≤ ∑ _ ∈ Finset.Icc 1 (n + pSeq k - 1), 2 * ((n : ℝ) * alphaSeq k) ^ 2 := hinner
        _ = ((Finset.Icc 1 (n + pSeq k - 1)).card : ℝ) * (2 * ((n : ℝ) * alphaSeq k) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (pSeq k : ℝ)) * (2 * ((n : ℝ) * alphaSeq k) ^ 2) := by
            have hcard_le : ((Finset.Icc 1 (n + pSeq k - 1)).card : ℝ) ≤ 2 * (pSeq k : ℝ) := by
              simp only [Nat.card_Icc]
              exact_mod_cast (show n + pSeq k - 1 + 1 - 1 ≤ 2 * pSeq k by omega)
            gcongr
        _ = 4 * (n : ℝ) ^ 2 * ((pSeq k : ℝ) * alphaSeq k ^ 2) := by ring
    calc 2 * ∑ k ∈ (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k),
            ∑ x ∈ Finset.Icc 1 (n + pSeq k - 1) ×ˢ ({false, true} : Finset Bool), wBase ⟨k, x⟩ ^ 2
        ≤ 2 * ∑ k ∈ (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k),
            4 * (n : ℝ) ^ 2 * ((pSeq k : ℝ) * alphaSeq k ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_le) (by norm_num)
      _ = 8 * (n : ℝ) ^ 2 *
            ∑ k ∈ (Finset.Icc 2 K).filter (fun k ↦ n < pSeq k), (pSeq k : ℝ) * alphaSeq k ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 8 * (n : ℝ) ^ 2 * (C_hi / ((n : ℝ) * log2 n * log2 (log2 n))) := by
          gcongr; exact hChi n hn_hi K
      _ = (8 * C_hi) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
          have hn0 : (n : ℝ) ≠ 0 := by linarith
          field_simp [hn0]
  have hset_eq : {x | t < |partITrunc fam T n K x|} =
      {x | t < |∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x)|} := by
    ext x; simp [hpart_eq x]
  rw [hset_eq]
  exact rademacher_finset_tail_of_le fam hT (sBase.image φ) hs_bnd w ht (by positivity) hvar

private lemma partI_tail_le :
    ∃ (C_I : ℝ) (N_I : ℕ), 0 < C_I ∧ 16 ≤ N_I ∧
      ∀ {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
        (fam : KosloffVolnyRademacherFamily T μ), MeasurePreserving T μ μ →
        ∀ {n : ℕ}, N_I ≤ n → ∀ {t : ℝ}, 0 < t →
        μ {x | t < |partI fam T n x|} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
            (2 * (C_I * (n : ℝ) / (log2 n * log2 (log2 n)))))) := by
  obtain ⟨C_I, N_I, hCI_pos, hNI16, htrunc⟩ := partITrunc_tail_le
  refine ⟨C_I, N_I, hCI_pos, hNI16, ?_⟩
  intro X _ T μ _ fam hT n hn t ht
  let g : ℕ → X → ℝ := fun k x ↦ if 2 ≤ k then specialTerm fam T k x else 0
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    dsimp [g]; split_ifs
    · exact measurable_specialTerm fam hT.measurable k
    · exact measurable_const
  have hg_sum : (∑' k, eLpNorm (g k) 2 μ) ≠ ∞ :=
    tsum_eLpNorm_specialTerm_ne_top fam hT
  have hlint_lt : ∫⁻ x, ∑' k, ‖g k x‖ₑ ∂μ < ∞ := by
    rw [lintegral_tsum (fun k ↦ (hg_meas k).eNorm.aemeasurable)]
    have hle : ∀ k, ∫⁻ x, ‖g k x‖ₑ ∂μ ≤ eLpNorm (g k) 2 μ := fun k ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hg_meas k).aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (tsum_le_tsum hle).trans_lt (lt_top_iff_ne_top.mpr hg_sum)
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun k ↦ g k x) := by
    have hae_lt : ∀ᵐ x ∂μ, (∑' k, ‖g k x‖ₑ) < ∞ :=
      ae_lt_top (Measurable.tsum fun k ↦ (hg_meas k).eNorm) hlint_lt.ne
    filter_upwards [hae_lt] with x hx
    have hsum_norm : Summable (fun k ↦ (‖g k x‖ₑ).toReal) := ENNReal.summable_toReal hx.ne
    have heq_norm : (fun k ↦ (‖g k x‖ₑ).toReal) = fun k ↦ ‖g k x‖ := by
      ext k; exact toReal_eNorm (g k x)
    rw [heq_norm] at hsum_norm
    exact hsum_norm.of_norm
  have hae_all : ∀ᵐ x ∂μ, ∀ m ∈ Finset.range n, Summable (fun k ↦ g k (T^[m] x)) :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun m _ ↦
      (hT.iterate m).quasiMeasurePreserving.ae hae_sum
  have hae_lim : ∀ᵐ x ∂μ,
      Tendsto (fun K : ℕ ↦ partITrunc fam T n K x) atTop (nhds (partI fam T n x)) := by
    filter_upwards [hae_all] with x hx
    have hsum_b : Summable (fun k ↦ birkhoffSum (g k) T n x) := by
      simp_rw [birkhoffSum_def]
      suffices ∀ s : Finset ℕ, (∀ m ∈ s, Summable (fun k ↦ g k (T^[m] x))) →
          Summable (fun k ↦ ∑ m ∈ s, g k (T^[m] x)) from this (Finset.range n) hx
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
        simp_rw [Finset.sum_insert hm]
        exact (hs m (Finset.mem_insert_self m s)).add
          (ih fun m' hm' ↦ hs m' (Finset.mem_insert_of_mem hm'))
    have hsum_I : Summable (fun k : ℕ ↦
        if 2 ≤ k ∧ n < pSeq k then birkhoffSum (specialTerm fam T k) T n x else 0) := by
      refine hsum_b.norm.of_norm_bounded_eventually ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop 2] with k hk2
      by_cases hnp : n < pSeq k <;> simp [g, hk2, hnp]
    have hlim : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1),
        if 2 ≤ k ∧ n < pSeq k then birkhoffSum (specialTerm fam T k) T n x else 0)
        atTop (nhds (partI fam T n x)) :=
      (hsum_I.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have heq_fn : (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1),
        if 2 ≤ k ∧ n < pSeq k then birkhoffSum (specialTerm fam T k) T n x else 0) =
        fun K : ℕ ↦ partITrunc fam T n K x := by
      ext K
      rw [partITrunc_def, ← Finset.sum_filter]
      refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk.2.1, by omega⟩, hk.2.2⟩
      · rw [Finset.mem_filter, Finset.mem_Icc] at hk
        exact False.elim (hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ⟨hk.1.1, hk.2⟩⟩))
    rwa [heq_fn] at hlim
  let E : ℕ → Set X := fun K ↦ {x | t < |partITrunc fam T n K x|}
  let F : ℕ → Set X := fun K₀ ↦ ⋂ K ≥ K₀, E K
  have hsub_ae : {x | t < |partI fam T n x|} ≤ᵐ[μ] ⋃ K₀ : ℕ, F K₀ := by
    filter_upwards [hae_lim] with x hx hxt
    have hcont := continuous_abs.continuousAt.tendsto.comp hx
    have hev : ∀ᶠ K in atTop, t < |partITrunc fam T n K x| :=
      hcont.eventually (Ioi_mem_nhds hxt)
    rw [eventually_atTop] at hev
    rcases hev with ⟨K₀, hK₀⟩
    exact mem_iUnion.mpr ⟨K₀, mem_iInter₂.mpr fun K hK ↦ hK₀ K hK⟩
  have hF_mono : Monotone F := fun a b hab ↦
    iInter₂_mono' fun K hK ↦ ⟨K, le_trans hab hK, Subset.rfl⟩
  have hF_le : ∀ K₀ : ℕ, μ (F K₀) ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
        (2 * (C_I * (n : ℝ) / (log2 n * log2 (log2 n)))))) := fun K₀ ↦
    (measure_mono (iInter₂_subset K₀ (le_rfl : K₀ ≤ K₀))).trans (htrunc fam hT hn ht)
  calc μ {x | t < |partI fam T n x|}
      ≤ μ (⋃ K₀ : ℕ, F K₀) := measure_mono_ae hsub_ae
    _ = ⨆ K₀ : ℕ, μ (F K₀) := hF_mono.measure_iUnion
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
          (2 * (C_I * (n : ℝ) / (log2 n * log2 (log2 n)))))) := iSup_le hF_le

private noncomputable def partIIIGen (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    (n : ℕ) (x : X) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n), gBlock fam T k x

private lemma measurable_partIIIGen (fam : KosloffVolnyRademacherFamily T μ)
    (hT : Measurable T) (n : ℕ) : Measurable (partIIIGen fam T n) := by
  unfold partIIIGen
  simp_rw [gBlock_def, blockSum_def, fBar_def]
  refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact measurable_const.mul ((fam.measurable_hBar k).comp ((hT.iterate i).comp (hT.iterate j)))

private lemma partIIIGen_tail_le :
    ∃ (C_III : ℝ) (N_III : ℕ), 0 < C_III ∧ 16 ≤ N_III ∧
      ∀ {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
        (fam : KosloffVolnyRademacherFamily T μ), MeasurePreserving T μ μ →
        ∀ {n : ℕ}, N_III ≤ n → ∀ {t : ℝ}, 0 < t →
        μ {x | t < |partIIIGen fam T n x|} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
            (2 * (C_III * (n : ℝ) / (log2 n * log2 (log2 n)))))) := by
  obtain ⟨C_lo, N_lo, hClo_pos, hClo⟩ := low_scale_coeff_sum_le
  refine ⟨2 * C_lo, max 16 N_lo, by positivity, le_max_left _ _, ?_⟩
  intro X _ T μ _ fam hT n hn t ht
  have hn16 : 16 ≤ n := (le_max_left 16 N_lo).trans hn
  have hn_lo : N_lo ≤ n := (le_max_right 16 N_lo).trans hn
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  let sK : Finset ℕ := (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n)
  let sBase : Finset ((k : ℕ) × ℕ) :=
    sK.sigma (fun k ↦ Finset.Icc 1 (dSeq k + pSeq k - 1))
  let w : ((k : ℕ) × ℕ) → ℝ := fun p ↦
    alphaSeq p.1 * (((Finset.Icc 1 (pSeq p.1) ×ˢ Finset.range (dSeq p.1)).filter
      (fun q ↦ q.1 + q.2 = p.2)).card : ℝ)
  have hpart_eq : ∀ x, partIIIGen fam T n x =
      ∑ p ∈ sBase, w p * fam.hBar p.1 (T^[p.2] x) := by
    intro x
    unfold partIIIGen
    dsimp [sBase, sK, w]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact gBlock_eq_fiber_sum fam T k x
  have hs_bnd : ∀ p ∈ sBase, p.2 ≤ 2 * dSeq p.1 + pSeq p.1 := by
    intro p hp
    simp only [sBase, Finset.mem_sigma, sK, Finset.mem_filter, Finset.mem_Icc] at hp
    omega
  have hvar : ∑ p ∈ sBase, w p ^ 2 ≤
      (2 * C_lo) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    dsimp [sBase, sK]
    rw [Finset.sum_sigma]
    have hk_le : ∀ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n),
        ∑ l ∈ Finset.Icc 1 (dSeq k + pSeq k - 1), w ⟨k, l⟩ ^ 2 ≤
          2 * (dSeq k : ℝ) * aSeq k ^ 2 := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have ha_nn : 0 ≤ alphaSeq k := by
        rw [alphaSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk.1.1 h)]
        positivity
      have hterm : ∀ l ∈ Finset.Icc 1 (dSeq k + pSeq k - 1), w ⟨k, l⟩ ^ 2 ≤ aSeq k ^ 2 := by
        intro l _
        dsimp [w]
        have hfib_le : (((Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k)).filter
            (fun q ↦ q.1 + q.2 = l)).card : ℝ) ≤ (pSeq k : ℝ) := by
          exact_mod_cast fiber_card_gBlock_le k l
        have hw_le : alphaSeq k * (((Finset.Icc 1 (pSeq k) ×ˢ Finset.range (dSeq k)).filter
            (fun q ↦ q.1 + q.2 = l)).card : ℝ) ≤ aSeq k := by
          rw [aSeq_def, mul_comm (pSeq k : ℝ)]
          exact mul_le_mul_of_nonneg_left hfib_le ha_nn
        exact pow_le_pow_left₀ (by positivity) hw_le 2
      calc ∑ l ∈ Finset.Icc 1 (dSeq k + pSeq k - 1), w ⟨k, l⟩ ^ 2
          ≤ ∑ _ ∈ Finset.Icc 1 (dSeq k + pSeq k - 1), aSeq k ^ 2 := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 1 (dSeq k + pSeq k - 1)).card : ℝ) * aSeq k ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (dSeq k : ℝ)) * aSeq k ^ 2 := by
            have hp_lt_d : pSeq k < dSeq k := pSeq_lt_dSeq hk.1.1
            have hcard_le : ((Finset.Icc 1 (dSeq k + pSeq k - 1)).card : ℝ) ≤
                2 * (dSeq k : ℝ) := by
              simp only [Nat.card_Icc]
              exact_mod_cast (show dSeq k + pSeq k - 1 + 1 - 1 ≤ 2 * dSeq k by omega)
            gcongr
    calc ∑ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n),
            ∑ l ∈ Finset.Icc 1 (dSeq k + pSeq k - 1), w ⟨k, l⟩ ^ 2
        ≤ ∑ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n), 2 * (dSeq k : ℝ) * aSeq k ^ 2 :=
          Finset.sum_le_sum hk_le
      _ = 2 * ∑ k ∈ (Finset.Icc 2 n).filter (fun k ↦ dSeq k < n), (dSeq k : ℝ) * aSeq k ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * (C_lo * (n : ℝ) / (log2 n * log2 (log2 n))) := by
          gcongr; exact hClo n hn_lo
      _ = (2 * C_lo) * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
  have hset_eq : {x | t < |partIIIGen fam T n x|} =
      {x | t < |∑ p ∈ sBase, w p * fam.hBar p.1 (T^[p.2] x)|} := by
    ext x; simp [hpart_eq x]
  rw [hset_eq]
  exact rademacher_finset_tail_of_le fam hT sBase hs_bnd w ht (by positivity) hvar

private lemma partIII_tail_le :
    ∃ (C_III : ℝ) (N_III : ℕ), 0 < C_III ∧ 16 ≤ N_III ∧
      ∀ {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
        (fam : KosloffVolnyRademacherFamily T μ), MeasurePreserving T μ μ →
        ∀ {n : ℕ}, N_III ≤ n → ∀ {t : ℝ}, 0 < t →
        μ {x | t < |partIII fam T n x|} ≤
          ENNReal.ofReal (4 * Real.exp (-(t / 2) ^ 2 /
            (2 * (C_III * (n : ℝ) / (log2 n * log2 (log2 n)))))) := by
  obtain ⟨C_III, N_III, hC_pos, hN16, hgen⟩ := partIIIGen_tail_le
  refine ⟨C_III, N_III, hC_pos, hN16, ?_⟩
  intro X _ T μ _ fam hT n hn t ht
  have hsub : {x | t < |partIII fam T n x|} ⊆
      {x | t / 2 < |partIIIGen fam T n x|} ∪
      {x | t / 2 < |partIIIGen fam T n (T^[n] x)|} := by
    intro x hx
    rw [mem_ofPred_eq, partIII_eq_sum_gBlock_sub] at hx
    change t < |partIIIGen fam T n x - partIIIGen fam T n (T^[n] x)| at hx
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    have htri := abs_sub_le (partIIIGen fam T n x) 0 (partIIIGen fam T n (T^[n] x))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    linarith [hnot.1, hnot.2]
  have hshift_meas : μ {x | t / 2 < |partIIIGen fam T n (T^[n] x)|} =
      μ {x | t / 2 < |partIIIGen fam T n x|} := by
    have hmeas_set : MeasurableSet {x | t / 2 < |partIIIGen fam T n x|} :=
      measurableSet_lt measurable_const (measurable_partIIIGen fam hT.measurable n).norm
    have hpre : (T^[n]) ⁻¹' {x | t / 2 < |partIIIGen fam T n x|} =
        {x | t / 2 < |partIIIGen fam T n (T^[n] x)|} := rfl
    rw [← hpre, (hT.iterate n).measure_preimage hmeas_set.nullMeasurableSet]
  have ht2 : 0 < t / 2 := half_pos ht
  calc μ {x | t < |partIII fam T n x|}
      ≤ μ ({x | t / 2 < |partIIIGen fam T n x|} ∪
          {x | t / 2 < |partIIIGen fam T n (T^[n] x)|}) := measure_mono hsub
    _ ≤ μ {x | t / 2 < |partIIIGen fam T n x|} +
          μ {x | t / 2 < |partIIIGen fam T n (T^[n] x)|} := measure_union_le _ _
    _ = 2 * μ {x | t / 2 < |partIIIGen fam T n x|} := by rw [hshift_meas, two_mul]
    _ ≤ 2 * ENNReal.ofReal (2 * Real.exp (-(t / 2) ^ 2 /
          (2 * (C_III * (n : ℝ) / (log2 n * log2 (log2 n)))))) :=
        mul_le_mul_of_nonneg_left (hgen fam hT hn ht2) (by norm_num)
    _ = ENNReal.ofReal (4 * Real.exp (-(t / 2) ^ 2 /
          (2 * (C_III * (n : ℝ) / (log2 n * log2 (log2 n)))))) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

private lemma tendsto_sq_mul_exp_neg_log2_atTop {c : ℝ} (hc : 0 < c)
    {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-c * g n * log2 n)) atTop (nhds 0) := by
  have hev_g : ∀ᶠ n : ℕ in atTop, 4 / (c * Real.log 2) ≤ g n :=
    hg.eventually (eventually_ge_atTop (4 / (c * Real.log 2)))
  have hev_n : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * Real.exp (-c * g n * log2 n) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hev_g, hev_n] with n hgn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_nn : 0 ≤ log2 n := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hcg : 4 ≤ c * g n * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_left hgn (mul_nonneg hc.le log_two_pos.le)
      have h2 : c * Real.log 2 * (4 / (c * Real.log 2)) = 4 := by
        field_simp [hc.ne', log_two_ne_zero]
      linarith
    have hexp_le : -c * g n * log2 n ≤ -4 * Real.log n := by
      have hlog_eq : log2 n * Real.log 2 = Real.log n :=
        div_mul_cancel₀ _ log_two_ne_zero
      have hcg_nn : 0 ≤ c * g n := by
        have hpos_div : 0 < 4 / (c * Real.log 2) := div_pos (by norm_num) (mul_pos hc log_two_pos)
        nlinarith
      have hcg_ge4 : 4 ≤ c * g n := by nlinarith [log_two_lt_one]
      have hlog_le : Real.log n ≤ log2 n := by
        rw [← hlog_eq]; nlinarith [log_two_lt_one]
      nlinarith
    have hreal_exp : Real.exp (-c * g n * log2 n) ≤ ((n : ℝ) ^ 4)⁻¹ := by
      calc Real.exp (-c * g n * log2 n) ≤ Real.exp (-4 * Real.log n) :=
            Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (-(Real.log ((n : ℝ) ^ 4))) := by
            congr 1; rw [Real.log_pow]; push_cast; ring
        _ = ((n : ℝ) ^ 4)⁻¹ := by rw [Real.exp_neg, Real.exp_log (pow_pos hn_pos 4)]
    calc (n : ℝ) ^ 2 * Real.exp (-c * g n * log2 n)
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_left hreal_exp (sq_nonneg _)
      _ = ((n : ℝ) ^ 2)⁻¹ := by field_simp [hn_pos.ne']
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend
    (Eventually.of_forall fun _ ↦ by positivity) hbound

/-- **Proposition 2.7** (`\label{prop: small and large}`, Section 2.1, lines 290–398):
for any positive sequence `b_n` with `b_n √(log₂ log₂ n) → ∞`,
`μ(|I(n) + III(n)| ≥ √n · b_n / 2) = o(n⁻²)`. -/
theorem prop_small_and_large [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {b : ℕ → ℝ} (hb_pos : ∀ᶠ n in atTop, 0 < b n)
    (hb_lim : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n))) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 *
        (μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|}).toReal)
      atTop (nhds 0) := by
  obtain ⟨C_I, N_I, hCI_pos, hNI16, hI⟩ := partI_tail_le
  obtain ⟨C_III, N_III, hCIII_pos, hNIII16, hIII⟩ := partIII_tail_le
  let c₁ : ℝ := 1 / (50 * C_I)
  let c₃ : ℝ := 1 / (200 * C_III)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; positivity
  have htend_sq : Tendsto (fun n : ℕ ↦ (b n) ^ 2 * log2 (log2 n)) atTop atTop := by
    have hpow := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hb_lim
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 0 ≤ log2 (log2 n) := log2_nonneg (by linarith)
    dsimp [Function.comp]
    rw [mul_pow, Real.sq_sqrt hloglogn]
  have ht1 := (tendsto_sq_mul_exp_neg_log2_atTop hc₁_pos htend_sq).const_mul 2
  have ht3 := (tendsto_sq_mul_exp_neg_log2_atTop hc₃_pos htend_sq).const_mul 4
  simp only [mul_zero] at ht1 ht3
  have hsum_lim : Tendsto (fun n : ℕ ↦
      2 * ((n : ℝ) ^ 2 * Real.exp (-c₁ * ((b n) ^ 2 * log2 (log2 n)) * log2 n)) +
      4 * ((n : ℝ) ^ 2 * Real.exp (-c₃ * ((b n) ^ 2 * log2 (log2 n)) * log2 n)))
      atTop (nhds 0) := by
    simpa using ht1.add ht3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hb_pos, eventually_ge_atTop (max N_I N_III)] with n hbn hn
  have hnI : N_I ≤ n := (le_max_left _ _).trans hn
  have hnIII : N_III ≤ n := (le_max_right _ _).trans hn
  have hn16 : 16 ≤ n := hNI16.trans hnI
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  let t : ℝ := (Real.sqrt n * b n) / 5
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hsub : {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|} ⊆
      {x | t < |partI fam T n x|} ∪ {x | t < |partIII fam T n x|} := by
    intro x hx
    rw [mem_ofPred_eq] at hx
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    have htri := abs_add_le (partI fam T n x) (partIII fam T n x)
    have ht_def : t = (Real.sqrt n * b n) / 5 := rfl
    linarith [hnot.1, hnot.2, ht_def]
  have hm_le : (μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|}).toReal ≤
      2 * Real.exp (-c₁ * ((b n) ^ 2 * log2 (log2 n)) * log2 n) +
      4 * Real.exp (-c₃ * ((b n) ^ 2 * log2 (log2 n)) * log2 n) := by
    have h1 := hI fam hT hnI ht_pos
    have h3 := hIII fam hT hnIII ht_pos
    have hexp1 : -t ^ 2 / (2 * (C_I * (n : ℝ) / (log2 n * log2 (log2 n)))) =
        -c₁ * ((b n) ^ 2 * log2 (log2 n)) * log2 n := by
      dsimp [t, c₁]
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hCI_pos.ne', hn_pos.ne', (by linarith : log2 n ≠ 0),
        (by linarith : log2 (log2 n) ≠ 0)]
      ring
    have hexp3 : -(t / 2) ^ 2 / (2 * (C_III * (n : ℝ) / (log2 n * log2 (log2 n)))) =
        -c₃ * ((b n) ^ 2 * log2 (log2 n)) * log2 n := by
      dsimp [t, c₃]
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hCIII_pos.ne', hn_pos.ne', (by linarith : log2 n ≠ 0),
        (by linarith : log2 (log2 n) ≠ 0)]
      ring
    rw [hexp1] at h1
    rw [hexp3] at h3
    have hunion :
        μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|} ≤
          μ {x | t < |partI fam T n x|} + μ {x | t < |partIII fam T n x|} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hfin1 : μ {x | t < |partI fam T n x|} ≠ ∞ := @measure_ne_top X _ μ _ _
    have hfin3 : μ {x | t < |partIII fam T n x|} ≠ ∞ := @measure_ne_top X _ μ _ _
    calc (μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|}).toReal
        ≤ (μ {x | t < |partI fam T n x|} + μ {x | t < |partIII fam T n x|}).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin3⟩) hunion
      _ = (μ {x | t < |partI fam T n x|}).toReal + (μ {x | t < |partIII fam T n x|}).toReal :=
          ENNReal.toReal_add hfin1 hfin3
      _ ≤ 2 * Real.exp (-c₁ * ((b n) ^ 2 * log2 (log2 n)) * log2 n) +
          4 * Real.exp (-c₃ * ((b n) ^ 2 * log2 (log2 n)) * log2 n) := by
          gcongr
          · exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
          · exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  calc (n : ℝ) ^ 2 *
        (μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|}).toReal
      ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-c₁ * ((b n) ^ 2 * log2 (log2 n)) * log2 n) +
          4 * Real.exp (-c₃ * ((b n) ^ 2 * log2 (log2 n)) * log2 n)) :=
        mul_le_mul_of_nonneg_left hm_le (sq_nonneg _)
    _ = 2 * ((n : ℝ) ^ 2 * Real.exp (-c₁ * ((b n) ^ 2 * log2 (log2 n)) * log2 n)) +
        4 * ((n : ℝ) ^ 2 * Real.exp (-c₃ * ((b n) ^ 2 * log2 (log2 n)) * log2 n)) := by ring

end SmallAndLarge
/-! ### 3. Proposition 2.8: Middle-Scale Tail, Asymptotic Normality, and Sixth Moment -/

section MiddleScale

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

lemma k_le_add_one_of_pSeq_le {n k : ℕ} (hn : 256 ≤ n) (hp : pSeq k ≤ n) :
    k ≤ n + 1 := by
  have hlt := (pSeq_le_iff.mp hp).le
  have hn_real : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h256_4 : ((4 : ℝ) ^ (4 : ℕ)) = 256 := by norm_num
  have hq_ge4 : (4 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hlog_le_q : log2 ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
    have h4 : log2 (((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) = log2 ((n : ℝ) + 1) / 4 := by
      rw [log2_rpow_base h1pos]; ring
    have hpos14 : 0 < ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos h1pos _
    have hself : ((n : ℝ) + 1) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) := by
      set x : ℝ := ((n : ℝ) + 1) ^ ((1 : ℝ) / 4)
      set y : ℝ := x * Real.log 2
      have hy : 0 ≤ y := mul_nonneg hpos14.le log_two_pos.le
      have hsum := Real.sum_le_exp_of_nonneg hy 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
        div_one, zero_add] at hsum
      have hcomm : Real.log 2 * x = y := mul_comm _ _
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x, hcomm]
      have hmul : 2 * x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
      have hsq : 4 * x ^ 2 ≤ 9 * y ^ 2 := by nlinarith
      nlinarith [sq_nonneg (2 * x - 3)]
    have hlog := log2_le_log2 hpos14 hself
    rw [log2_rpow, h4] at hlog
    linarith
  have hq_sq : (((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1pos.le]
    congr 1; norm_num
  have hlog_sq : (log2 ((n : ℝ) + 1)) ^ 2 ≤ (n : ℝ) + 1 := by
    have hpos0 : 0 ≤ log2 ((n : ℝ) + 1) := log2_nonneg (by linarith)
    calc (log2 ((n : ℝ) + 1)) ^ 2
        ≤ (4 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
      _ ≤ (((n : ℝ) + 1) ^ ((1 : ℝ) / 4) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2 := by
          gcongr
      _ = ((((n : ℝ) + 1) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((n : ℝ) + 1)) ^ 2 := by rw [hq_sq]
      _ = (n : ℝ) + 1 := Real.sq_sqrt h1pos.le
  have hk_real : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hk_real

private lemma partX_tail_le :
    ∃ (C_X : ℝ) (N_X : ℕ), 0 < C_X ∧ 256 ≤ N_X ∧
      ∀ {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
        (fam : KosloffVolnyRademacherFamily T μ), MeasurePreserving T μ μ →
        ∀ {n : ℕ}, N_X ≤ n → ∀ {t : ℝ}, 0 < t →
        μ {x | t < |partX fam T n x|} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
            (2 * (C_X * (n : ℝ) / (log2 n * log2 (log2 n)))))) := by
  obtain ⟨C_b, N_b, hCb_pos, hCb⟩ := middle_boundary_coeff_sum_le
  refine ⟨8 * C_b, max 256 N_b, by positivity, le_max_left _ _, ?_⟩
  intro X _ T μ _ fam hT n hn t ht
  have hn256 : 256 ≤ n := (le_max_left 256 N_b).trans hn
  have hn_b : N_b ≤ n := (le_max_right 256 N_b).trans hn
  have hn_real : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
  have hlogn : 4 ≤ log2 n := by
    rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) (by linarith)
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  let sK : Finset ℕ := (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k)
  let sInner : ℕ → Finset (ℕ × Bool) := fun k ↦
    ((Finset.Icc 1 (pSeq k - 1)) ∪ (Finset.Icc (n + 1) (n + pSeq k - 1))) ×ˢ
      ({false, true} : Finset Bool)
  let sBase := sK.sigma sInner
  let φ : ((k : ℕ) × ℕ × Bool) → (k : ℕ) × ℕ :=
    fun q ↦ ⟨q.1, if q.2.2 then q.2.1 + dSeq q.1 else q.2.1⟩
  let wRaw : ℕ → ℕ → ℝ := fun k j ↦
    if j ≤ pSeq k - 1 then (j : ℝ) * alphaSeq k
    else ((n + pSeq k - j : ℕ) : ℝ) * alphaSeq k
  let wBase : ((k : ℕ) × ℕ × Bool) → ℝ :=
    fun q ↦ if q.2.2 then -wRaw q.1 q.2.1 else wRaw q.1 q.2.1
  let w : ((k : ℕ) × ℕ) → ℝ :=
    fun p ↦ ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q
  have hpart_eq : ∀ x, partX fam T n x =
      ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) := by
    intro x
    have hsum_img : ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) =
        ∑ q ∈ sBase, wBase q * fam.hBar q.1 (T^[if q.2.2 then q.2.1 + dSeq q.1 else q.2.1] x) :=
      fiberwise_sum_image sBase φ wBase (fun p ↦ fam.hBar p.1 (T^[p.2] x))
    rw [hsum_img, partX_def]
    dsimp [sBase, sK, sInner]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hp1 : 1 ≤ pSeq k := pSeq_pos hk.1.1
    rw [Finset.sum_product, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Icc] at hj1 hj2; omega)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_le : j ≤ pSeq k - 1 := hj.2
      simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
        Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, wRaw, hj_le]
      ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_not_le : ¬ (j ≤ pSeq k - 1) := by omega
      simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
        Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, wRaw, hj_not_le]
      ring
  have hs_bnd : ∀ p ∈ sBase.image φ, p.2 ≤ 2 * dSeq p.1 + pSeq p.1 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [sBase, Finset.mem_sigma, sK, Finset.mem_filter, Finset.mem_Icc,
      sInner, Finset.mem_product, Finset.mem_union] at hq
    dsimp [φ]
    rcases hq.2.1 with h | h <;> split_ifs <;> omega
  have hvar : ∑ p ∈ sBase.image φ, w p ^ 2 ≤
      (8 * C_b) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have hw_sq : ∑ p ∈ sBase.image φ, w p ^ 2 ≤ 2 * ∑ q ∈ sBase, wBase q ^ 2 := by
      have hfib_le : ∀ p ∈ sBase.image φ,
          w p ^ 2 ≤ 2 * ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q ^ 2 := by
        intro p _
        dsimp [w]
        let F := sBase.filter (fun q ↦ φ q = p)
        let a : (k : ℕ) × ℕ × Bool := ⟨p.1, p.2, false⟩
        let b : (k : ℕ) × ℕ × Bool := ⟨p.1, p.2 - dSeq p.1, true⟩
        have hsub2 : F ⊆ ({a, b} : Finset ((k : ℕ) × ℕ × Bool)) := by
          intro q hq
          have hφq : φ q = p := (Finset.mem_filter.mp hq).2
          have hk_eq : q.1 = p.1 := congrArg (fun r : (k : ℕ) × ℕ ↦ r.1) hφq
          have ht_eq : (if q.2.2 then q.2.1 + dSeq q.1 else q.2.1) = p.2 :=
            congrArg (fun r : (k : ℕ) × ℕ ↦ r.2) hφq
          rcases q with ⟨k', j', b'⟩
          dsimp only at hk_eq ht_eq
          subst hk_eq
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases b'
          · simp only [Bool.false_eq_true, ite_false] at ht_eq
            subst ht_eq; exact Or.inl rfl
          · simp only [ite_true] at ht_eq
            have hj_eq : j' = p.2 - dSeq p.1 := by omega
            subst hj_eq; exact Or.inr rfl
        let g : ((k : ℕ) × ℕ × Bool) → ℝ := fun q ↦ if q ∈ F then wBase q else 0
        have hab : a ≠ b := by
          intro h; have := congrArg (fun r : (k : ℕ) × ℕ × Bool ↦ r.2.2) h; simp [a, b] at this
        have hsum_F : ∑ q ∈ F, wBase q = g a + g b := by
          have h1 : ∑ q ∈ F, wBase q = ∑ q ∈ ({a, b} : Finset ((k : ℕ) × ℕ × Bool)), g q := by
            rw [← Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun q hq ↦ ?_
              simp [g, hq]
            · intro q _ hq
              simp [g, hq]
          rw [h1, Finset.sum_pair hab]
        have hsum_F_sq : ∑ q ∈ F, wBase q ^ 2 = g a ^ 2 + g b ^ 2 := by
          have h1 : ∑ q ∈ F, wBase q ^ 2 =
              ∑ q ∈ ({a, b} : Finset ((k : ℕ) × ℕ × Bool)), g q ^ 2 := by
            rw [← Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun q hq ↦ ?_
              simp [g, hq]
            · intro q _ hq
              simp [g, hq]
          rw [h1, Finset.sum_pair hab]
        rw [hsum_F, hsum_F_sq]
        nlinarith [sq_nonneg (g a - g b)]
      calc ∑ p ∈ sBase.image φ, w p ^ 2
          ≤ ∑ p ∈ sBase.image φ,
              2 * ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q ^ 2 :=
            Finset.sum_le_sum hfib_le
        _ = 2 * ∑ p ∈ sBase.image φ,
              ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q ^ 2 := by
            rw [← Finset.mul_sum]
        _ = 2 * ∑ q ∈ sBase, wBase q ^ 2 := by
            rw [Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem φ hq)]
    refine hw_sq.trans ?_
    dsimp [sBase, sK, sInner]
    rw [Finset.sum_sigma]
    have hk_le : ∀ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
        ∑ x ∈ ((Finset.Icc 1 (pSeq k - 1)) ∪ (Finset.Icc (n + 1) (n + pSeq k - 1))) ×ˢ
            ({false, true} : Finset Bool), wBase ⟨k, x⟩ ^ 2 ≤
          4 * ((pSeq k : ℝ) * aSeq k ^ 2) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have ha_nn : 0 ≤ alphaSeq k := by
        rw [alphaSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk.1.1 h)]
        positivity
      rw [Finset.sum_product, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_Icc] at hj1 hj2; omega)]
      have h1 : ∑ j ∈ Finset.Icc 1 (pSeq k - 1),
          ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨k, j, b⟩ ^ 2 ≤
          2 * ((pSeq k : ℝ) * aSeq k ^ 2) := by
        have hitem : ∀ j ∈ Finset.Icc 1 (pSeq k - 1),
            ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨k, j, b⟩ ^ 2 ≤ 2 * aSeq k ^ 2 := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          have hj_le : j ≤ pSeq k - 1 := hj.2
          simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
            Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, neg_sq, wRaw,
            hj_le]
          have hw_le : (j : ℝ) * alphaSeq k ≤ aSeq k := by
            rw [aSeq_def]
            refine mul_le_mul_of_nonneg_right ?_ ha_nn
            exact_mod_cast (show j ≤ pSeq k by omega)
          have hsq := pow_le_pow_left₀ (by positivity) hw_le 2
          linarith
        calc ∑ j ∈ Finset.Icc 1 (pSeq k - 1),
                ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨k, j, b⟩ ^ 2
            ≤ ∑ _ ∈ Finset.Icc 1 (pSeq k - 1), 2 * aSeq k ^ 2 := Finset.sum_le_sum hitem
          _ = ((Finset.Icc 1 (pSeq k - 1)).card : ℝ) * (2 * aSeq k ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (pSeq k : ℝ) * (2 * aSeq k ^ 2) := by
              have hcard_le : ((Finset.Icc 1 (pSeq k - 1)).card : ℝ) ≤ (pSeq k : ℝ) := by
                simp only [Nat.card_Icc]; exact_mod_cast (show pSeq k - 1 + 1 - 1 ≤ pSeq k by omega)
              gcongr
          _ = 2 * ((pSeq k : ℝ) * aSeq k ^ 2) := by ring
      have h2 : ∑ j ∈ Finset.Icc (n + 1) (n + pSeq k - 1),
          ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨k, j, b⟩ ^ 2 ≤
          2 * ((pSeq k : ℝ) * aSeq k ^ 2) := by
        have hitem : ∀ j ∈ Finset.Icc (n + 1) (n + pSeq k - 1),
            ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨k, j, b⟩ ^ 2 ≤ 2 * aSeq k ^ 2 := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          have hj_not_le : ¬ (j ≤ pSeq k - 1) := by omega
          simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
            Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, neg_sq, wRaw,
            hj_not_le]
          have hw_le : ((n + pSeq k - j : ℕ) : ℝ) * alphaSeq k ≤ aSeq k := by
            rw [aSeq_def]
            refine mul_le_mul_of_nonneg_right ?_ ha_nn
            exact_mod_cast (show n + pSeq k - j ≤ pSeq k by omega)
          have hsq := pow_le_pow_left₀ (by positivity) hw_le 2
          linarith
        calc ∑ j ∈ Finset.Icc (n + 1) (n + pSeq k - 1),
                ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨k, j, b⟩ ^ 2
            ≤ ∑ _ ∈ Finset.Icc (n + 1) (n + pSeq k - 1), 2 * aSeq k ^ 2 := Finset.sum_le_sum hitem
          _ = ((Finset.Icc (n + 1) (n + pSeq k - 1)).card : ℝ) * (2 * aSeq k ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (pSeq k : ℝ) * (2 * aSeq k ^ 2) := by
              have hcard_le : ((Finset.Icc (n + 1) (n + pSeq k - 1)).card : ℝ) ≤ (pSeq k : ℝ) := by
                simp only [Nat.card_Icc]
                exact_mod_cast (show n + pSeq k - 1 + 1 - (n + 1) ≤ pSeq k by omega)
              gcongr
          _ = 2 * ((pSeq k : ℝ) * aSeq k ^ 2) := by ring
      linarith
    have hsubK : (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k) ⊆
        (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨hk.1.1, k_le_add_one_of_pSeq_le hn256 hk.2.1⟩, hk.2⟩
    calc 2 * ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
            ∑ x ∈ ((Finset.Icc 1 (pSeq k - 1)) ∪ (Finset.Icc (n + 1) (n + pSeq k - 1))) ×ˢ
              ({false, true} : Finset Bool), wBase ⟨k, x⟩ ^ 2
        ≤ 2 * ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
            4 * ((pSeq k : ℝ) * aSeq k ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_le) (by norm_num)
      _ ≤ 2 * ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
            4 * ((pSeq k : ℝ) * aSeq k ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsubK (fun _ _ _ ↦ by positivity)) (by norm_num)
      _ = 8 * ∑ k ∈ (Finset.Icc 2 (n + 1)).filter (fun k ↦ pSeq k ≤ n ∧ n ≤ dSeq k),
            (pSeq k : ℝ) * aSeq k ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ 8 * (C_b * (n : ℝ) / (log2 n * log2 (log2 n))) := by gcongr; exact hCb n hn_b
      _ = (8 * C_b) * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
  have hset_eq : {x | t < |partX fam T n x|} =
      {x | t < |∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x)|} := by
    ext x; simp [hpart_eq x]
  rw [hset_eq]
  exact rademacher_finset_tail_of_le fam hT (sBase.image φ) hs_bnd w ht (by positivity) hvar

private lemma partY_tail_le :
    ∃ (C_Y : ℝ) (N_Y : ℕ), 0 < C_Y ∧ 1048576 ≤ N_Y ∧
      ∀ {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
        (fam : KosloffVolnyRademacherFamily T μ), MeasurePreserving T μ μ →
        ∀ {n : ℕ}, N_Y ≤ n → ∀ {t : ℝ}, 0 < t →
        μ {x | t < |partY fam T n x|} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 /
            (2 * (C_Y * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)))))) := by
  obtain ⟨C_o, N_o, hCo_pos, hCo⟩ := middle_overlap_coeff_sum_le
  refine ⟨2 * C_o, max 1048576 N_o, by positivity, le_max_left _ _, ?_⟩
  intro X _ T μ _ fam hT n hn t ht
  have hn_big : 1048576 ≤ n := (le_max_left 1048576 N_o).trans hn
  have hn_o : N_o ≤ n := (le_max_right 1048576 N_o).trans hn
  have hn256 : 256 ≤ n := le_trans (by norm_num) hn_big
  have hn_real : (1048576 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hlog2_base : log2 1048576 = 20 := by
    have : (1048576 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [this, log2_pow]; norm_num
  have hlogn : 20 ≤ log2 n := by rw [← hlog2_base]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 4 ≤ log2 (log2 n) := by
    have hlog2_16 : log2 16 = 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    rw [← hlog2_16]; exact log2_le_log2 (by norm_num) (by linarith)
  have hlg3n : 1 ≤ lg3 n := by
    rw [← lg3_sixteen]
    exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) (by linarith)
  let sBase := (Finset.Icc 1 n).sigma fun j ↦
    ((Finset.Icc 2 (kUpperBound n)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n)) ×ˢ
      ({false, true} : Finset Bool)
  let φ : ((j : ℕ) × ℕ × Bool) → (k : ℕ) × ℕ :=
    fun q ↦ ⟨q.2.1, if q.2.2 then q.1 + dSeq q.2.1 else q.1⟩
  have hφ_inj : Set.InjOn φ sBase := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, sBase, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      Finset.mem_filter] at hq₁ hq₂
    have hk_eq : q₁.2.1 = q₂.2.1 := congrArg (fun p : (k : ℕ) × ℕ ↦ p.1) heq
    have ht_eq : (if q₁.2.2 then q₁.1 + dSeq q₁.2.1 else q₁.1) =
        (if q₂.2.2 then q₂.1 + dSeq q₂.2.1 else q₂.1) :=
      congrArg (fun p : (k : ℕ) × ℕ ↦ p.2) heq
    have hp_lt_d : pSeq q₁.2.1 < dSeq q₁.2.1 := pSeq_lt_dSeq hq₁.2.1.1.1
    rcases q₁ with ⟨j₁, k₁, b₁⟩
    rcases q₂ with ⟨j₂, k₂, b₂⟩
    dsimp only at hk_eq ht_eq hq₁ hq₂ hp_lt_d
    subst hk_eq
    cases b₁ <;> cases b₂ <;> simp only [ite_true, Bool.false_eq_true, ite_false] at ht_eq
    · subst ht_eq; rfl
    · omega
    · omega
    · have hj_eq : j₁ = j₂ := by omega
      subst hj_eq; rfl
  let wBase : ((j : ℕ) × ℕ × Bool) → ℝ :=
    fun q ↦ if q.2.2 then -aSeq q.2.1 else aSeq q.2.1
  let w : ((k : ℕ) × ℕ) → ℝ :=
    fun p ↦ ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q
  have hpart_eq : ∀ x, partY fam T n x =
      ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) := by
    intro x
    have hsum_img : ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) =
        ∑ q ∈ sBase, wBase q * fam.hBar q.2.1 (T^[if q.2.2 then q.1 + dSeq q.2.1 else q.1] x) :=
      fiberwise_sum_image sBase φ wBase (fun p ↦ fam.hBar p.1 (T^[p.2] x))
    rw [hsum_img, partY_eq_overlap_sum]
    dsimp [sBase]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hs_bnd : ∀ p ∈ sBase.image φ, p.2 ≤ 2 * dSeq p.1 + pSeq p.1 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [sBase, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      Finset.mem_filter] at hq
    dsimp [φ]
    split_ifs <;> omega
  have hvar : ∑ p ∈ sBase.image φ, w p ^ 2 ≤
      (2 * C_o) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by
    have hw_sq : ∑ p ∈ sBase.image φ, w p ^ 2 = ∑ q ∈ sBase, wBase q ^ 2 := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hfilt : sBase.filter (fun q' ↦ φ q' = φ q) = {q} := by
        ext q'
        constructor
        · intro h
          rw [Finset.mem_filter] at h
          rw [Finset.mem_singleton]
          exact hφ_inj (Finset.mem_coe.mpr h.1) (Finset.mem_coe.mpr hq) h.2
        · intro h
          rw [Finset.mem_singleton] at h
          subst h
          exact Finset.mem_filter.mpr ⟨hq, rfl⟩
      simp [w, hfilt]
    rw [hw_sq]
    dsimp [sBase]
    rw [Finset.sum_sigma]
    have hj_le : ∀ j ∈ Finset.Icc 1 n,
        ∑ x ∈ ((Finset.Icc 2 (kUpperBound n)).filter
            (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n)) ×ˢ
            ({false, true} : Finset Bool), wBase ⟨j, x⟩ ^ 2 ≤
          2 * ∑ k ∈ (Finset.Icc 2 (n + 1)).filter
            (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n), aSeq k ^ 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.sum_product]
      have hsubK : (Finset.Icc 2 (kUpperBound n)).filter
            (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n) ⊆
          (Finset.Icc 2 (n + 1)).filter
            (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨hk.1.1, k_le_add_one_of_pSeq_le hn256 (hk.2.1.trans hj.2)⟩, hk.2⟩
      calc ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter
              (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n),
              ∑ b ∈ ({false, true} : Finset Bool), wBase ⟨j, k, b⟩ ^ 2
          = ∑ k ∈ (Finset.Icc 2 (kUpperBound n)).filter
              (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n), 2 * aSeq k ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
                Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, neg_sq]
              ring
        _ ≤ ∑ k ∈ (Finset.Icc 2 (n + 1)).filter
              (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n), 2 * aSeq k ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubK (fun _ _ _ ↦ by positivity)
        _ = 2 * ∑ k ∈ (Finset.Icc 2 (n + 1)).filter
              (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n), aSeq k ^ 2 := by
            rw [← Finset.mul_sum]
    calc ∑ j ∈ Finset.Icc 1 n,
            ∑ x ∈ ((Finset.Icc 2 (kUpperBound n)).filter
                (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n)) ×ˢ
                ({false, true} : Finset Bool), wBase ⟨j, x⟩ ^ 2
        ≤ ∑ j ∈ Finset.Icc 1 n,
            2 * ∑ k ∈ (Finset.Icc 2 (n + 1)).filter
              (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n), aSeq k ^ 2 :=
          Finset.sum_le_sum hj_le
      _ = 2 * ∑ j ∈ Finset.Icc 1 n,
            ∑ k ∈ (Finset.Icc 2 (n + 1)).filter
              (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k ∧ dSeq k < n), aSeq k ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (C_o * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n))) := by gcongr; exact hCo n hn_o
      _ = (2 * C_o) * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)) := by ring
  have hset_eq : {x | t < |partY fam T n x|} =
      {x | t < |∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x)|} := by
    ext x; simp [hpart_eq x]
  rw [hset_eq]
  exact rademacher_finset_tail_of_le fam hT (sBase.image φ) hs_bnd w ht (by positivity) hvar

/-- **Proposition 2.8 (part 1)** (`\label{prop: middle}`, Section 2.1, lines 298–484):
for any positive sequence `b_n` with `b_n √(log₂ log₂ n / lg₃ n) → ∞`,
`μ(|II(n) - ∑_{j=1}^n Z_j| > √n · b_n / 2) = o(n⁻²)`. -/
theorem prop_middle_tail [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {b : ℕ → ℝ} (hb_pos : ∀ᶠ n in atTop, 0 < b n)
    (hb_lim : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n) / lg3 n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ 2 *
        (μ {x | (Real.sqrt n * b n) / 2 <
          |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal)
      atTop (nhds 0) := by
  obtain ⟨C_X, N_X, hCX_pos, hNX256, hX⟩ := partX_tail_le
  obtain ⟨C_Y, N_Y, hCY_pos, hNYbig, hY⟩ := partY_tail_le
  let cX : ℝ := 1 / (32 * C_X)
  let cY : ℝ := 1 / (32 * C_Y)
  have hcX_pos : 0 < cX := by dsimp [cX]; positivity
  have hcY_pos : 0 < cY := by dsimp [cY]; positivity
  have htend_Y : Tendsto (fun n : ℕ ↦ (b n) ^ 2 * (log2 (log2 n) / lg3 n)) atTop atTop := by
    have hpow := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hb_lim
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    have hlg3n : 1 ≤ lg3 n := by
      rw [← lg3_sixteen]
      exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) (by linarith)
    dsimp [Function.comp]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have htend_X : Tendsto (fun n : ℕ ↦ (b n) ^ 2 * log2 (log2 n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ htend_Y
    filter_upwards [eventually_ge_atTop 16] with n hn16
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    have hlg3n : 1 ≤ lg3 n := by
      rw [← lg3_sixteen]
      exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) (by linarith)
    have hdiv : log2 (log2 n) / lg3 n ≤ log2 (log2 n) := div_le_self (by linarith) hlg3n
    exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
  have ht1 := (tendsto_sq_mul_exp_neg_log2_atTop hcX_pos htend_X).const_mul 2
  have ht2 := (tendsto_sq_mul_exp_neg_log2_atTop hcY_pos htend_Y).const_mul 2
  simp only [mul_zero] at ht1 ht2
  have hsum_lim : Tendsto (fun n : ℕ ↦
      2 * ((n : ℝ) ^ 2 * Real.exp (-cX * ((b n) ^ 2 * log2 (log2 n)) * log2 n)) +
      2 * ((n : ℝ) ^ 2 * Real.exp (-cY * ((b n) ^ 2 * (log2 (log2 n) / lg3 n)) * log2 n)))
      atTop (nhds 0) := by
    simpa using ht1.add ht2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hb_pos, eventually_ge_atTop (max N_X N_Y)] with n hbn hn
  have hnX : N_X ≤ n := (le_max_left _ _).trans hn
  have hnY : N_Y ≤ n := (le_max_right _ _).trans hn
  have hn_big : 1048576 ≤ n := hNYbig.trans hnY
  have hn_real : (1048576 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2_base : log2 1048576 = 20 := by
    have : (1048576 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [this, log2_pow]; norm_num
  have hlogn : 20 ≤ log2 n := by rw [← hlog2_base]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 4 ≤ log2 (log2 n) := by
    have hlog2_16 : log2 16 = 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    rw [← hlog2_16]; exact log2_le_log2 (by norm_num) (by linarith)
  have hlg3n : 1 ≤ lg3 n := by
    rw [← lg3_sixteen]
    exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) (by linarith)
  let t : ℝ := (Real.sqrt n * b n) / 4
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hsub : {x | (Real.sqrt n * b n) / 2 <
        |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ⊆
      {x | t < |partX fam T n x|} ∪ {x | t < |partY fam T n x|} := by
    intro x hx
    rw [mem_ofPred_eq, partII_sub_sum_indepZ_eq] at hx
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    have htri := abs_sub_le (partX fam T n x) 0 (partY fam T n x)
    simp only [sub_zero, zero_sub, abs_neg] at htri
    dsimp [t] at hnot
    linarith [hnot.1, hnot.2]
  have hm_le : (μ {x | (Real.sqrt n * b n) / 2 <
        |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal ≤
      2 * Real.exp (-cX * ((b n) ^ 2 * log2 (log2 n)) * log2 n) +
      2 * Real.exp (-cY * ((b n) ^ 2 * (log2 (log2 n) / lg3 n)) * log2 n) := by
    have h1 := hX fam hT hnX ht_pos
    have h2 := hY fam hT hnY ht_pos
    have hexpX : -t ^ 2 / (2 * (C_X * (n : ℝ) / (log2 n * log2 (log2 n)))) =
        -cX * ((b n) ^ 2 * log2 (log2 n)) * log2 n := by
      dsimp [t, cX]
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hCX_pos.ne', hn_pos.ne', (by linarith : log2 n ≠ 0),
        (by linarith : log2 (log2 n) ≠ 0)]
      ring
    have hexpY : -t ^ 2 / (2 * (C_Y * (n : ℝ) * lg3 n / (log2 n * log2 (log2 n)))) =
        -cY * ((b n) ^ 2 * (log2 (log2 n) / lg3 n)) * log2 n := by
      dsimp [t, cY]
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hCY_pos.ne', hn_pos.ne', (by linarith : log2 n ≠ 0),
        (by linarith : log2 (log2 n) ≠ 0), (by linarith : lg3 n ≠ 0)]
      ring
    rw [hexpX] at h1
    rw [hexpY] at h2
    have hunion : μ {x | (Real.sqrt n * b n) / 2 <
          |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ≤
        μ {x | t < |partX fam T n x|} + μ {x | t < |partY fam T n x|} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hfin1 : μ {x | t < |partX fam T n x|} ≠ ∞ := @measure_ne_top _ _ μ _ _
    have hfin2 : μ {x | t < |partY fam T n x|} ≠ ∞ := @measure_ne_top _ _ μ _ _
    calc (μ {x | (Real.sqrt n * b n) / 2 <
            |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal
        ≤ (μ {x | t < |partX fam T n x|} + μ {x | t < |partY fam T n x|}).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hunion
      _ = (μ {x | t < |partX fam T n x|}).toReal + (μ {x | t < |partY fam T n x|}).toReal :=
          ENNReal.toReal_add hfin1 hfin2
      _ ≤ 2 * Real.exp (-cX * ((b n) ^ 2 * log2 (log2 n)) * log2 n) +
          2 * Real.exp (-cY * ((b n) ^ 2 * (log2 (log2 n) / lg3 n)) * log2 n) := by
          gcongr
          · exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
          · exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  calc (n : ℝ) ^ 2 *
        (μ {x | (Real.sqrt n * b n) / 2 <
          |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal
      ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-cX * ((b n) ^ 2 * log2 (log2 n)) * log2 n) +
          2 * Real.exp (-cY * ((b n) ^ 2 * (log2 (log2 n) / lg3 n)) * log2 n)) :=
        mul_le_mul_of_nonneg_left hm_le (sq_nonneg _)
    _ = 2 * ((n : ℝ) ^ 2 * Real.exp (-cX * ((b n) ^ 2 * log2 (log2 n)) * log2 n)) +
        2 * ((n : ℝ) ^ 2 * Real.exp (-cY * ((b n) ^ 2 * (log2 (log2 n) / lg3 n)) * log2 n)) := by
        ring

end MiddleScale

end Papers.arxiv_2610_22073

end
