module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreelakshmi N, Saparya Suresh, Sudheesh K.
   Kattumannil, "Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices",
   arXiv:2603.17327 (v1), https://arxiv.org/abs/2603.17327. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17327.EmpiricalLikelihood
public import Papers.arxiv_2603_17327.JackknifeEL
public import Papers.arxiv_2603_17327.SSTInference
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Profile EL and Jackknife EL Wilks Theorems for the SST Index (Theorems 7 and 8)

This module formalizes the repaired profile empirical likelihood Wilks theorem (Theorem 7) and
the jackknife empirical likelihood Wilks theorem (Theorem 8) for the Sen--Shorrocks--Thon (SST)
poverty index $S_h$.

## Main declarations

- `sstELScoreFn`, `sstEmpiricalELScoreFn`, `sstELNumVar`, `sstELDenomMoment`:
  repaired estimating function
  $M_{\mathrm{rep}}(x, S_h) = 2(z - x)(1 - F(x))\mathbf{1}_{x \le z} - z S_h$,
  empirical score $\widehat{M}(X_i, S_h)$, and asymptotic variance constants
  $\sigma_{3,\mathrm{SST}}^2 = z^2 \cdot 4\sigma_2^2$ and
  $\sigma_{4,\mathrm{SST}}^2 = \mathbb{E}[M_{\mathrm{rep}}(X, S_h)^2]$.
- `avg_sstEmpiricalELScoreFn_eq_of_injective`: exact pairwise coupling identity
  $n^{-1}\sum_{i=1}^n \widehat{M}(X_i, S_h) = \frac{n - 1}{n} z \widehat{S}_h - z S_h$.
- `tendstoInDistribution_sstProfileEL_scaled_chiSquared`: repaired Theorem 7 profile empirical
  likelihood asymptotics
  $J_1(S_h) \xrightarrow{d} (\sigma_{3,\mathrm{SST}}^2 / \sigma_{4,\mathrm{SST}}^2)\chi^2_1$.
- `sstJELKernel`, `sstJELPseudoValues`, `tendstoInDistribution_sstJEL_chiSquared`: Theorem 8
  jackknife empirical likelihood Wilks limit $J_2(S_h) \xrightarrow{d} \chi^2_1$.

## Source correspondence

Corresponds to `Final_04_March.tex`, Subsections 3.2--3.3 and
Theorems 7 and 8.

## Formalization notes

See `README.md#formalization-notes` (Item 4) and `Papers/arxiv-2603.17327/Counterexamples.lean`:
in Theorem 7 (lines 483--497), $M(X_i, S_h)$ omits the indicator
$\mathbf{1}_{X_i \le z}$ (giving nonzero expectation whenever $F(z) < 1$), and even with
$\mathbf{1}_{X_i \le z}$ restored, plugging in $F_n$ yields a scaled limit
$(\sigma_{3,\mathrm{SST}}^2 / \sigma_{4,\mathrm{SST}}^2)\chi^2_1$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_17327

/-! ### 4. Repaired Profile EL and JEL Wilks Theorems for the SST Index (Theorems 7 and 8) -/

section SSTELAndJEL

/-- Repaired population estimating function for the SST index:
$M_{\mathrm{rep}}(x, S_h) = 2(z - x)(1 - F(x))\mathbf{1}_{x \le z} - z S_h$. -/
def sstELScoreFn (μ : Measure ℝ) (z S_h x : ℝ) : ℝ :=
  (if x ≤ z then 2 * (z - x) * (1 - cdf μ x) else 0) - z * S_h

lemma sstELScoreFn_def (μ : Measure ℝ) (z S_h x : ℝ) :
    sstELScoreFn μ z S_h x =
      (if x ≤ z then 2 * (z - x) * (1 - cdf μ x) else 0) - z * S_h := rfl

/-- Repaired numerator asymptotic variance
$\sigma_{3,\mathrm{SST}}^2 = z^2 \cdot 4\sigma_2^2 = 4 z^2 \mathrm{Var}(g_2(X))$
for the profile EL statistic of the SST index, reflecting the exact identity
$n^{-1}\sum_{i=1}^n \widehat{M}(X_i, S_h) = \frac{n-1}{n} z \widehat{S}_h - z S_h$. -/
noncomputable def sstELNumVar (μ : Measure ℝ) (z : ℝ) : ℝ :=
  z ^ 2 * sstAsympVar μ z

lemma sstELNumVar_def (μ : Measure ℝ) (z : ℝ) :
    sstELNumVar μ z = z ^ 2 * sstAsympVar μ z := rfl

/-- Denominator limit $\sigma_{4,\mathrm{SST}}^2 = \mathbb{E}[M_{\mathrm{rep}}(X, S_h)^2]$ for
the profile EL statistic of the SST index. -/
noncomputable def sstELDenomMoment (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ x : ℝ, (sstELScoreFn μ z (sstIndex μ z) x) ^ 2 ∂μ

lemma sstELDenomMoment_def (μ : Measure ℝ) (z : ℝ) :
    sstELDenomMoment μ z = ∫ x : ℝ, (sstELScoreFn μ z (sstIndex μ z) x) ^ 2 ∂μ := rfl

/-- Empirical profile estimating score using the empirical CDF $F_n$:
$\widehat{M}(X_i, S_h) = 2(z - X_i)(1 - F_n(X_i))\mathbf{1}_{X_i \le z} - z S_h$. -/
def sstEmpiricalELScoreFn (z S_h : ℝ) {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (if x i ≤ z then 2 * (z - x i) * (1 - empiricalCdfOfFintype x (x i)) else 0) - z * S_h

/-- **Exact pairwise coupling identity** for $\widehat{M}(X_i, S_h)$: whenever $n \ge 2$ and
$X_0, \dots, X_{n-1}$ are pairwise distinct,
$$n^{-1}\sum_{i=0}^{n-1} \widehat{M}(X_i, S_h) = \frac{n - 1}{n} z \widehat{S}_h - z S_h.$$ -/
theorem avg_sstEmpiricalELScoreFn_eq_of_injective {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {z : ℝ} (hz : z ≠ 0) (S_h : ℝ) {x : Fin n → ℝ} (hx : Function.Injective x) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n, sstEmpiricalELScoreFn z S_h x i =
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * z * sstEstimator z x - z * S_h := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hone_sub_cdf (i : Fin n) :
      1 - empiricalCdfOfFintype x (x i) =
        ((n : ℝ)⁻¹) * ∑ j : Fin n, if x i < x j then (1 : ℝ) else 0 := by
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hone : (1 : ℝ) = ((n : ℝ)⁻¹) * ∑ _ : Fin n, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hn_ne]
    rw [hone, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    by_cases h1 : x j ≤ x i
    · have : ¬ (x i < x j) := not_lt.mpr h1
      simp [h1, this]
    · have : x i < x j := lt_of_not_ge h1
      simp [h1, this]
  have hsum_m : ∑ i : Fin n, sstEmpiricalELScoreFn z S_h x i =
      (2 * ((n : ℝ)⁻¹)) *
          ∑ i : Fin n, ∑ j : Fin n, (if x i ≤ z ∧ x i < x j then z - x i else 0) -
        (n : ℝ) * (z * S_h) := by
    have hterm (i : Fin n) :
        sstEmpiricalELScoreFn z S_h x i =
          (2 * ((n : ℝ)⁻¹)) *
              ∑ j : Fin n, (if x i ≤ z ∧ x i < x j then z - x i else 0) - z * S_h := by
      dsimp only [sstEmpiricalELScoreFn]
      by_cases hiz : x i ≤ z
      · rw [hone_sub_cdf i]
        simp only [hiz, ↓reduceIte, true_and]
        have hs : ∑ j : Fin n, (z - x i) * (((n : ℝ)⁻¹) *
            if x i < x j then (1 : ℝ) else 0) =
            ((n : ℝ)⁻¹) * ∑ j : Fin n, (if x i < x j then z - x i else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        simp only [← Finset.mul_sum] at hs
        linear_combination 2 * hs
      · simp only [hiz, ↓reduceIte, false_and, Finset.sum_const_zero, mul_zero, zero_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hpair_sum :
      ∑ i : Fin n, ∑ j : Fin n, (if x i ≤ z ∧ x i < x j then z - x i else 0) =
        ∑ e : Fin 2 ↪o Fin n, z * sstKernel z (x ∘ e) := by
    have hdiag :
        ∑ i : Fin n, ∑ j : Fin n, (if x i ≤ z ∧ x i < x j then z - x i else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (if x p.1 ≤ z ∧ x p.1 < x p.2 then z - x p.1 else 0) := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 = p.2 <;> simp [hp]
    rw [hdiag]
    have hsplit_ord :
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    rw [hsplit_ord, Finset.sum_union hdisj]
    have hswap :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
          (if x p.1 ≤ z ∧ x p.1 < x p.2 then z - x p.1 else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (if x p.2 ≤ z ∧ x p.2 < x p.1 then z - x p.2 else 0) := by
      refine Finset.sum_bij (fun p _ ↦ Prod.swap p)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun _ _ _ _ hEq ↦ Prod.swap_injective hEq)
        (fun p hp ↦ ⟨Prod.swap p, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp,
          Prod.swap_swap p⟩)
        (fun _ _ ↦ rfl)
    rw [hswap, ← Finset.sum_add_distrib]
    let pairEmb (p : Fin n × Fin n) (hlt : p.1 < p.2) : Fin 2 ↪o Fin n :=
      OrderEmbedding.ofStrictMono ![p.1, p.2] (fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | exact hlt)
    refine Finset.sum_bij
      (fun (p : Fin n × Fin n)
          (hp : p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)) ↦
        pairEmb p (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ hEq ↦ Prod.ext
        (DFunLike.congr_fun hEq 0) (DFunLike.congr_fun hEq 1))
      (fun e _ ↦ ⟨(e 0, e 1),
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, e.strictMono (by decide : (0 : Fin 2) < 1)⟩,
        DFunLike.ext _ _ fun a ↦ by fin_cases a <;> rfl⟩)
      (fun p hp ↦ by
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hne : x p.1 ≠ x p.2 := hx.ne hlt.ne
        have he0 : pairEmb p hlt 0 = p.1 := rfl
        have he1 : pairEmb p hlt 1 = p.2 := rfl
        simp only [sstKernel_def, Function.comp_apply, he0, he1]
        rcases lt_or_gt_of_ne hne with h12 | h21
        · have hmin : min (x p.1) (x p.2) = x p.1 := min_eq_left h12.le
          rw [hmin]
          by_cases h1z : x p.1 ≤ z
          · have hnot : ¬ (x p.2 ≤ z ∧ x p.2 < x p.1) := fun h ↦ lt_asymm h12 h.2
            simp [h1z, h12, hnot]
            field_simp [hz]
          · have hnot : ¬ (x p.2 ≤ z ∧ x p.2 < x p.1) := fun h ↦ lt_asymm h12 h.2
            simp [h1z, hnot]
        · have hmin : min (x p.1) (x p.2) = x p.2 := min_eq_right h21.le
          rw [hmin]
          by_cases h2z : x p.2 ≤ z
          · have hnot : ¬ (x p.1 ≤ z ∧ x p.1 < x p.2) := fun h ↦ lt_asymm h21 h.2
            simp [h2z, h21, hnot]
            field_simp [hz]
          · have hnot : ¬ (x p.1 ≤ z ∧ x p.1 < x p.2) := fun h ↦ lt_asymm h21 h.2
            simp [h2z, hnot])
  have hU_sum : ∑ e : Fin 2 ↪o Fin n, z * sstKernel z (x ∘ e) =
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2) * z * sstEstimator z x := by
    rw [← Finset.mul_sum, sstEstimator_def, empiricalUStat_def]
    have hch : (((n.choose 2 : ℕ) : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
      have : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hcast : (((n.choose 2 : ℕ) : ℝ)) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    rw [hch]
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne, hn1_ne]
  rw [hsum_m, hpair_sum, hU_sum]
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne, hn1_ne]

private lemma ae_injective_pi_sst (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ μ), Function.Injective x := by
  let πn := Measure.pi fun _ : Fin n ↦ μ
  have hpair_null (i j : Fin n) (hij : i ≠ j) : πn {x : Fin n → ℝ | x i = x j} = 0 := by
    let e : Fin 2 ↪ Fin n :=
      ⟨![i, j], fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd hab hij | exact absurd hab hij.symm⟩
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e
    have hmp2 := measurePreserving_finTwoArrow μ
    have hdiag_null : (Measure.pi fun _ : Fin 2 ↦ μ) {y : Fin 2 → ℝ | y 0 = y 1} = 0 := by
      have hpre2 : MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.1 = p.2} =
          {y : Fin 2 → ℝ | y 0 = y 1} := rfl
      rw [← hpre2, hmp2.measure_preimage
        (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet,
        Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
      refine ae_of_all _ fun a ↦ ?_
      have hpre_mk : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := by
        ext b; simp [eq_comm]
      dsimp only
      rw [hpre_mk]
      exact measure_singleton a
    have hpre_e : (fun x : Fin n → ℝ ↦ x ∘ e) ⁻¹' {y : Fin 2 → ℝ | y 0 = y 1} =
        {x : Fin n → ℝ | x i = x j} := rfl
    dsimp only [πn]
    rw [← hpre_e]
    exact (hmp.measure_preimage
      (measurableSet_eq_fun
        (measurable_pi_apply 0) (measurable_pi_apply 1)).nullMeasurableSet).trans
      hdiag_null
  have hall : ∀ᵐ x ∂πn, ∀ p ∈ ({p : Fin n × Fin n | p.1 ≠ p.2} : Set (Fin n × Fin n)),
      x p.1 ≠ x p.2 := by
    rw [ae_ball_iff (Set.toFinite _).countable]
    intro p hp
    rw [ae_iff]; push Not
    exact hpair_null p.1 p.2 hp
  filter_upwards [hall] with x hx i j hxy
  by_contra hij
  exact hx (i, j) hij hxy

private lemma tendsto_measureReal_ge_of_tendsto_ae_sst {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ n, Measurable (Z n))
    (hZ_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ Z n ω}) atTop (𝓝 0) := by
  let B : ℕ → Set Ω := fun n ↦ ⋃ k ≥ n, {ω | δ ≤ Z k ω}
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le measurable_const (hZ_meas k)
  have hB_anti : Antitone B := by
    intro m n hmn ω hω
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨k, hk, hzk⟩ := hω
    exact ⟨k, hmn.trans hk, hzk⟩
  have hinter_sub : (⋂ n, B n) ⊆ {ω | ¬ Tendsto (fun n ↦ Z n ω) atTop (𝓝 0)} := by
    intro ω hω ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) δ hδ)
    have hωN := Set.mem_iInter.mp hω N
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hωN
    obtain ⟨k, hk, hzk⟩ := hωN
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero] at hlt
    linarith [(le_abs_self (Z k ω)).trans_lt hlt]
  have hinter_null : P (⋂ n, B n) = 0 :=
    measure_mono_null hinter_sub (ae_iff.mp hZ_ae)
  have hB_tendsto : Tendsto (fun n ↦ P (B n)) atTop (𝓝 0) :=
    hinter_null ▸ tendsto_measure_iInter_atTop
      (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti ⟨0, measure_ne_top P _⟩
  have hB_real : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_real
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_
  exact Set.subset_iUnion_of_subset n (Set.subset_iUnion_of_subset le_rfl Set.Subset.rfl)

private lemma tendsto_prob_ksDist_ge_sst (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun (n : ℕ) ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)})
      atTop (𝓝 0) := by
  have hind_inf : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
  have hgc_ae := tendsto_sSup_abs_empiricalCdf_sub_cdf_ae
    (fun i : ℕ ↦ measurable_pi_apply i)
    (fun i : ℕ ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).map_eq)
    (fun _ _ hij ↦ hind_inf.indepFun hij)
  have hks_meas (m : ℕ) [NeZero m] :
      Measurable (fun x : Fin m → ℝ ↦
        sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)) := by
    have hfun : (fun x : Fin m → ℝ ↦
        sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)) =
        fun x : Fin m → ℝ ↦
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) μ := by
      funext x; rw [kolmogorovSmirnovDist_def]; rfl
    rw [hfun]
    exact measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype μ
  have h0 : Tendsto (fun k : ℕ ↦
      (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {ω : ℕ → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦
            |empiricalCdf (fun i ↦ ω i) k t - cdf μ t|)}) atTop (𝓝 0) :=
    tendsto_measureReal_ge_of_tendsto_ae_sst (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun k ↦ by
        have h_eq : (fun ω : ℕ → ℝ ↦
            sSup (Set.range fun t : ℝ ↦
              |empiricalCdf (fun i ↦ ω i) k t - cdf μ t|)) =
            fun ω : ℕ → ℝ ↦
              sSup (Set.range fun t : ℝ ↦
                |empiricalCdfOfFintype (fun i : Fin (k + 1) ↦ ω i.1) t - cdf μ t|) := by
          funext ω
          simp only [empiricalCdf_eq_empiricalCdfOfFintype]
        rw [h_eq]
        exact (hks_meas (k + 1)).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
      hgc_ae hδ
  have h_eq_fn : (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)}) =
      (fun k : ℕ ↦
        (Measure.infinitePi fun _ : ℕ ↦ μ).real
          {ω : ℕ → ℝ | δ ≤
            sSup (Set.range fun t : ℝ ↦
              |empiricalCdf (fun i ↦ ω i) k t - cdf μ t|)}) := by
    funext n
    have hind_fin : iIndepFun (fun (i : Fin (n + 1)) (ω : ℕ → ℝ) ↦ ω i.1)
        (Measure.infinitePi fun _ : ℕ ↦ μ) :=
      hind_inf.precomp (g := fun i : Fin (n + 1) ↦ i.1) (fun _ _ h ↦ Fin.ext h)
    have hmap_fin : (Measure.infinitePi fun _ : ℕ ↦ μ).map
        (fun (ω : ℕ → ℝ) (i : Fin (n + 1)) ↦ ω i.1) = Measure.pi fun _ : Fin (n + 1) ↦ μ := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map
        (fun i : Fin (n + 1) ↦ (measurable_pi_apply i.1).aemeasurable)).1 hind_fin]
      congr 1; funext i; exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) i.1
    have hmp : MeasurePreserving (fun (ω : ℕ → ℝ) (i : Fin (n + 1)) ↦ ω i.1)
        (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
      ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1, hmap_fin⟩
    have hpre : (fun (ω : ℕ → ℝ) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹'
        {x : Fin (n + 1) → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)} =
        {ω : ℕ → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦
            |empiricalCdf (fun i ↦ ω i) n t - cdf μ t|)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, empiricalCdf_eq_empiricalCdfOfFintype]
    rw [← hpre, hmp.measureReal_preimage
      ((measurableSet_le measurable_const (hks_meas (n + 1))).nullMeasurableSet)]
  rw [h_eq_fn]
  exact h0

private lemma tendsto_prob_sstEmpScore_sq_sub_ge
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) {z S_h : ℝ} (hz : 0 < z) (hS_nn : 0 ≤ S_h)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → ℝ | ε ≤
          |((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), (sstEmpiricalELScoreFn z S_h x i) ^ 2 -
            ∫ a : ℝ, (sstELScoreFn μ z S_h a) ^ 2 ∂μ|})
      atTop (𝓝 0) := by
  have hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a := by
    rw [ae_iff]
    exact measure_mono_null (fun a (ha : ¬ 0 ≤ a) ↦ by simp only [Set.mem_Iic]; linarith) hpos
  let C := 2 * z + z * S_h
  have hC_pos : 0 < C := by positivity
  have hscore_meas : Measurable (sstELScoreFn μ z S_h) := by
    unfold sstELScoreFn
    have h1 : Measurable (fun x : ℝ ↦ z - x) := measurable_const.sub measurable_id
    have h2 : Measurable (fun x : ℝ ↦ 1 - cdf μ x) :=
      measurable_const.sub (monotone_cdf μ).measurable
    exact (Measurable.ite measurableSet_Iic ((h1.const_mul 2).mul h2) measurable_const).sub
      measurable_const
  have hscore_ae_bdd : ∀ᵐ a ∂μ, |sstELScoreFn μ z S_h a| ≤ C := by
    filter_upwards [hpos_ae] with a ha0
    unfold sstELScoreFn
    split_ifs with haz
    · have h1 := cdf_nonneg μ a
      have h2 := cdf_le_one μ a
      rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  have hsq_mem2 : MemLp (fun a : ℝ ↦ (sstELScoreFn μ z S_h a) ^ 2) 2 μ :=
    memLp_of_bounded (a := 0) (b := C ^ 2)
      (by
        filter_upwards [hscore_ae_bdd] with a ha
        refine Set.mem_Icc.mpr ⟨sq_nonneg _, ?_⟩
        have h2 : |sstELScoreFn μ z S_h a| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rwa [sq_abs] at h2)
      (hscore_meas.pow_const 2).aestronglyMeasurable 2
  let m2 := ∫ a : ℝ, (sstELScoreFn μ z S_h a) ^ 2 ∂μ
  let V0 := Var[fun a : ℝ ↦ (sstELScoreFn μ z S_h a) ^ 2; μ]
  let δ_gc := ε / (8 * C * z + 1)
  have hδ_gc_pos : 0 < δ_gc := by positivity
  have hgc_prob := tendsto_prob_ksDist_ge_sst μ hδ_gc_pos
  rw [Metric.tendsto_nhds] at hgc_prob ⊢
  intro η hη
  have hgc_ev := hgc_prob (η / 2) (half_pos hη)
  have hwlln_ev : ∀ᶠ n in atTop,
      (V0 / (ε / 2) ^ 2) * (((n + 1 : ℕ) : ℝ)⁻¹) < η / 2 := by
    have ht0 := (tendsto_const_nhds (x := V0 / (ε / 2) ^ 2)).mul
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at ht0
    exact ht0.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hwlln_ev, hgc_ev] with n hlt h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h2 ⊢
  let πn := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h1 : πn.real {x : Fin (n + 1) → ℝ | ε / 2 ≤
      |((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2 - m2|} < η / 2 := by
    have hvar_sum : Var[fun x : Fin (n + 1) → ℝ ↦
        ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2; πn] = ((n + 1 : ℕ) : ℝ) * V0 := by
      have hfun : (fun x : Fin (n + 1) → ℝ ↦
          ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2) =
          ∑ i : Fin (n + 1), fun x : Fin (n + 1) → ℝ ↦ (sstELScoreFn μ z S_h (x i)) ^ 2 := by
        ext x; simp
      rw [hfun, variance_sum_pi (fun _ : Fin (n + 1) ↦ hsq_mem2), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmean_sum : ∫ x : Fin (n + 1) → ℝ,
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2 ∂πn = m2 := by
      dsimp only [πn]
      rw [integral_const_mul,
        integral_finsetSum (f := fun i (x : Fin (n + 1) → ℝ) ↦ (sstELScoreFn μ z S_h (x i)) ^ 2)
          Finset.univ fun i _ ↦ MemLp.integrable one_le_two
            (hsq_mem2.comp_measurePreserving (measurePreserving_eval _ i))]
      have heval (i : Fin (n + 1)) :
          ∫ x : Fin (n + 1) → ℝ, (sstELScoreFn μ z S_h (x i)) ^ 2
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) = m2 := by
        have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i
        have h1' : ∫ x : Fin (n + 1) → ℝ, (sstELScoreFn μ z S_h (x i)) ^ 2
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
            ∫ a : ℝ, (sstELScoreFn μ z S_h a) ^ 2
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ).map (Function.eval i) :=
          (integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact (hscore_meas.pow_const 2).aestronglyMeasurable)).symm
        rw [h1', hmp.map_eq]
      simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hcheb_enn := ProbabilityTheory.meas_ge_le_variance_div_sq
      (X := fun x : Fin (n + 1) → ℝ ↦
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2)
      ((memLp_finsetSum Finset.univ fun i _ ↦
        hsq_mem2.comp_measurePreserving (measurePreserving_eval _ i)).const_mul _)
      (half_pos hε)
    have hcheb : πn.real {x : Fin (n + 1) → ℝ | ε / 2 ≤
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2 - m2|} ≤
        Var[fun x : Fin (n + 1) → ℝ ↦
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2; πn] /
          (ε / 2) ^ 2 := by
      rw [← hmean_sum]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    rw [variance_const_mul, hvar_sum] at hcheb
    have hlim_eq : ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * (((n + 1 : ℕ) : ℝ) * V0)) / (ε / 2) ^ 2 =
        (V0 / (ε / 2) ^ 2) * (((n + 1 : ℕ) : ℝ)⁻¹) := by
      field_simp [hn_pos.ne']
    rw [hlim_eq] at hcheb
    exact hcheb.trans_lt hlt
  have hae_pos : ∀ᵐ x ∂πn, ∀ i : Fin (n + 1), 0 ≤ x i := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i).quasiMeasurePreserving.ae hpos_ae
  have hunion :
      {x : Fin (n + 1) → ℝ | ε ≤
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstEmpiricalELScoreFn z S_h x i) ^ 2 - m2|} ⊆
      {x : Fin (n + 1) → ℝ | ε / 2 ≤
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2 - m2|} ∪
      {x : Fin (n + 1) → ℝ | δ_gc ≤
        sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)} ∪
      {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    by_contra! hnot
    obtain ⟨⟨h1', h2'⟩, hxpos⟩ := hnot
    have hsup_bdd : BddAbove (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨t, rfl⟩
      have ha1 := empiricalCdfOfFintype_nonneg x t
      have ha2 := empiricalCdfOfFintype_le_one x t
      have ha3 := cdf_nonneg μ t
      have ha4 := cdf_le_one μ t
      rw [abs_le]; constructor <;> linarith
    have hsq : ∀ u v : ℝ, |u| ≤ C → |v| ≤ C → |u - v| ≤ 2 * z * δ_gc →
        |u ^ 2 - v ^ 2| < ε / 2 := by
      intro u v hu hv huv
      have huv_sum : |u + v| ≤ 2 * C := (abs_add_le u v).trans (by linarith)
      have hprod : |u - v| * |u + v| ≤ (2 * z * δ_gc) * (2 * C) :=
        mul_le_mul huv huv_sum (abs_nonneg _) (by positivity)
      have hlt_eps : (2 * z * δ_gc) * (2 * C) < ε / 2 := by
        dsimp [δ_gc]
        have hden_pos : 0 < 8 * C * z + 1 := by positivity
        rw [show (2 * z * (ε / (8 * C * z + 1))) * (2 * C) =
          ε * (4 * C * z) / (8 * C * z + 1) by ring, div_lt_div_iff₀ hden_pos (by norm_num)]
        nlinarith [mul_pos hC_pos hz]
      rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
      linarith
    have hterm_diff (i : Fin (n + 1)) :
        |(sstEmpiricalELScoreFn z S_h x i) ^ 2 - (sstELScoreFn μ z S_h (x i)) ^ 2| < ε / 2 := by
      unfold sstEmpiricalELScoreFn sstELScoreFn
      by_cases hiz : x i ≤ z
      · simp only [hiz, ↓reduceIte]
        have ha_bdd : |2 * (z - x i) * (1 - empiricalCdfOfFintype x (x i)) - z * S_h| ≤ C := by
          have ha1 := empiricalCdfOfFintype_nonneg x (x i)
          have ha2 := empiricalCdfOfFintype_le_one x (x i)
          rw [abs_le]; constructor <;> nlinarith [hxpos i]
        have hb_bdd : |2 * (z - x i) * (1 - cdf μ (x i)) - z * S_h| ≤ C := by
          have hb1 := cdf_nonneg μ (x i)
          have hb2 := cdf_le_one μ (x i)
          rw [abs_le]; constructor <;> nlinarith [hxpos i]
        have hdxi : |empiricalCdfOfFintype x (x i) - cdf μ (x i)| ≤ δ_gc :=
          (le_csSup hsup_bdd ⟨x i, rfl⟩).trans h2'.le
        have hlin_diff :
            |(2 * (z - x i) * (1 - empiricalCdfOfFintype x (x i)) - z * S_h) -
              (2 * (z - x i) * (1 - cdf μ (x i)) - z * S_h)| ≤ 2 * z * δ_gc := by
          have heq :
              (2 * (z - x i) * (1 - empiricalCdfOfFintype x (x i)) - z * S_h) -
                (2 * (z - x i) * (1 - cdf μ (x i)) - z * S_h) =
              -2 * (z - x i) * (empiricalCdfOfFintype x (x i) - cdf μ (x i)) := by ring
          rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (by linarith)]
          nlinarith [hxpos i]
        exact hsq _ _ ha_bdd hb_bdd hlin_diff
      · simp [hiz, half_pos hε]
    have havg_diff :
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstEmpiricalELScoreFn z S_h x i) ^ 2 -
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2| < ε / 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc ((n + 1 : ℕ) : ℝ)⁻¹ *
              |∑ i : Fin (n + 1),
                ((sstEmpiricalELScoreFn z S_h x i) ^ 2 - (sstELScoreFn μ z S_h (x i)) ^ 2)|
            ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
                ∑ i : Fin (n + 1),
                  |(sstEmpiricalELScoreFn z S_h x i) ^ 2 - (sstELScoreFn μ z S_h (x i)) ^ 2| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ < ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (n + 1), (ε / 2) :=
              mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty
                Finset.univ_nonempty fun i _ ↦ hterm_diff i) (inv_pos.mpr hn_pos)
        _ = ε / 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    linarith [abs_sub_le
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstEmpiricalELScoreFn z S_h x i) ^ 2)
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2) m2]
  have hnull_neg : πn.real {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i} = 0 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff]; left
    rw [ae_iff] at hae_pos; exact hae_pos
  have hu1 := measureReal_union_le (μ := πn)
    ({x : Fin (n + 1) → ℝ | ε / 2 ≤
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2 - m2|} ∪
    {x : Fin (n + 1) → ℝ | δ_gc ≤
      sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)})
    {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i}
  have hu2 := measureReal_union_le (μ := πn)
    {x : Fin (n + 1) → ℝ | ε / 2 ≤
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (sstELScoreFn μ z S_h (x i)) ^ 2 - m2|}
    {x : Fin (n + 1) → ℝ | δ_gc ≤
      sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)}
  have hmono := measureReal_mono (μ := πn) hunion
  dsimp only [πn, m2] at hmono h1 hu1 hu2 ⊢
  linarith

private lemma tendsto_prob_max_sstEmpScore_ge
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) {z S_h : ℝ} (hz : 0 < z) (hS_nn : 0 ≤ S_h)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → ℝ | ∃ i : Fin (n + 1),
          ε * Real.sqrt (n + 1 : ℕ) ≤ |sstEmpiricalELScoreFn z S_h x i|})
      atTop (𝓝 0) := by
  have hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a := by
    rw [ae_iff]
    exact measure_mono_null (fun a (ha : ¬ 0 ≤ a) ↦ by simp only [Set.mem_Iic]; linarith) hpos
  let C := 2 * z + z * S_h
  rw [Metric.tendsto_nhds]
  intro η hη
  have hsqrt_tendsto :
      Tendsto (fun n : ℕ ↦ ε * Real.sqrt (n + 1 : ℕ)) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)).const_mul_atTop hε
  filter_upwards [hsqrt_tendsto.eventually_gt_atTop C] with n hC
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let πn := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hae_pos : ∀ᵐ x ∂πn, ∀ i : Fin (n + 1), 0 ≤ x i := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i).quasiMeasurePreserving.ae hpos_ae
  have hsub : {x : Fin (n + 1) → ℝ | ∃ i : Fin (n + 1),
      ε * Real.sqrt (n + 1 : ℕ) ≤ |sstEmpiricalELScoreFn z S_h x i|} ⊆
      {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i} := by
    intro x ⟨i, hi⟩ hxpos
    have hWi : |sstEmpiricalELScoreFn z S_h x i| ≤ C := by
      unfold sstEmpiricalELScoreFn
      split_ifs with hiz
      · have h1 := empiricalCdfOfFintype_nonneg x (x i)
        have h2 := empiricalCdfOfFintype_le_one x (x i)
        rw [abs_le]; constructor <;> nlinarith [hxpos i]
      · rw [abs_le]; constructor <;> nlinarith
    linarith
  have hzero : πn.real {x : Fin (n + 1) → ℝ | ∃ i : Fin (n + 1),
      ε * Real.sqrt (n + 1 : ℕ) ≤ |sstEmpiricalELScoreFn z S_h x i|} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    calc πn.real {x : Fin (n + 1) → ℝ | ∃ i : Fin (n + 1),
            ε * Real.sqrt (n + 1 : ℕ) ≤ |sstEmpiricalELScoreFn z S_h x i|}
          ≤ πn.real {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i} :=
            measureReal_mono hsub
      _ = 0 := by
          rw [Measure.real, ENNReal.toReal_eq_zero_iff]; left
          rw [ae_iff] at hae_pos; exact hae_pos
  rw [hzero]; exact hη

/-- **Theorem 7 (Repaired profile empirical likelihood Wilks theorem for $S_h$,
`\label{thm_sstel}`)**:
for an atomless probability measure $\mu$ on $\mathbb{R}$ supported on $(0, \infty)$ with
$z > 0$, $\sigma_{3,\mathrm{SST}}^2 = \mathrm{sstELNumVar}\,\mu\,z > 0$, and
$\sigma_{4,\mathrm{SST}}^2 = \mathrm{sstELDenomMoment}\,\mu\,z > 0$,
$$J_1(S_h) \xrightarrow{d} \frac{\sigma_{3,\mathrm{SST}}^2}{\sigma_{4,\mathrm{SST}}^2}\chi^2_1.$$ -/
theorem tendstoInDistribution_sstProfileEL_scaled_chiSquared
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z)
    (hs3_pos : 0 < sstELNumVar μ z) (hs4_pos : 0 < sstELDenomMoment μ z) :
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦
        elLogRatio (sstEmpiricalELScoreFn z (sstIndex μ z) x))
      atTop
      (fun y : ℝ ↦ (sstELNumVar μ z / sstELDenomMoment μ z) * y)
      (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a := by
    rw [ae_iff]
    exact measure_mono_null (fun a (ha : ¬ 0 ≤ a) ↦ by simp only [Set.mem_Iic]; linarith) hpos
  let S_h := sstIndex μ z
  have hS_nn : 0 ≤ S_h := by
    dsimp [S_h]; rw [sstIndex_def]
    refine mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_)
    have h1 : x / z ≤ 1 := (div_le_one hz).mpr hx.2
    exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (cdf_le_one μ x))
  have hvar_proj_pos : 0 < Var[sstProj1 μ z; μ] := by
    rw [sstELNumVar_def, sstAsympVar_def] at hs3_pos
    have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz
    have h4v : 0 < 4 * Var[sstProj1 μ z; μ] := pos_of_mul_pos_right hs3_pos hz2.le
    linarith
  let W (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
    if h : 0 < n then
      have : NeZero n := ⟨h.ne'⟩
      sstEmpiricalELScoreFn z S_h x i
    else 0
  have hW_meas (n : ℕ) (i : Fin n) :
      AEMeasurable (fun x : Fin n → ℝ ↦ W n x i) (Measure.pi fun _ : Fin n ↦ μ) := by
    have hn_pos : 0 < n := Fin.pos i
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hW_eq : (fun x : Fin n → ℝ ↦ W n x i) =
        fun x : Fin n → ℝ ↦ sstEmpiricalELScoreFn z S_h x i := by
      funext x; simp [W, hn_pos]
    rw [hW_eq]
    unfold sstEmpiricalELScoreFn
    have hecdf_xi :
        Measurable (fun x : Fin n → ℝ ↦ empiricalCdfOfFintype x (x i)) := by
      simp_rw [empiricalCdfOfFintype_apply]
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator
          (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))).const_mul _
    have h1 : Measurable (fun x : Fin n → ℝ ↦ z - x i) :=
      measurable_const.sub (measurable_pi_apply i)
    have h2 : Measurable (fun x : Fin n → ℝ ↦ 1 - empiricalCdfOfFintype x (x i)) :=
      measurable_const.sub hecdf_xi
    exact ((Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      ((h1.const_mul 2).mul h2) measurable_const).sub measurable_const).aemeasurable
  let τ₁ := Real.sqrt (sstELNumVar μ z)
  let τ₂ := Real.sqrt (sstELDenomMoment μ z)
  have hτ₁ : 0 < τ₁ := Real.sqrt_pos.mpr hs3_pos
  have hτ₂ : 0 < τ₂ := Real.sqrt_pos.mpr hs4_pos
  have hsq3 : τ₁ ^ 2 = sstELNumVar μ z := Real.sq_sqrt hs3_pos.le
  have hsq4 : τ₂ ^ 2 = sstELDenomMoment μ z := Real.sq_sqrt hs4_pos.le
  have hratio_eq : (fun y : ℝ ↦ (τ₁ ^ 2 / τ₂ ^ 2) * y) =
      (fun y : ℝ ↦ (sstELNumVar μ z / sstELDenomMoment μ z) * y) := by
    rw [hsq3, hsq4]
  rw [← hratio_eq]
  have : IsProbabilityMeasure (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩
  have hmain : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ elLogRatio (W n x))
      atTop (fun y : ℝ ↦ (τ₁ ^ 2 / τ₂ ^ 2) * y)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) := by
    refine tendstoInDistribution_elLogRatio_scaled_chiSquared (W := W) hW_meas hτ₁ hτ₂
      ?_ ?_ ?_
    · -- Numerator CLT: `√n * (n⁻¹ ∑_i M̂(X_i, S_h)) → N(0, z^2 * sstAsympVar μ z)`
      have hvar_nn : 0 ≤ sstAsympVar μ z := mul_nonneg (by norm_num) (variance_nonneg _ _)
      let v0 : ℝ≥0 := ⟨sstAsympVar μ z, hvar_nn⟩
      let v1 : ℝ≥0 := ⟨τ₁ ^ 2, sq_nonneg τ₁⟩
      have : IsProbabilityMeasure (gaussianReal 0 v0) :=
        ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v0
      have hclt_base : TendstoInDistribution
          (fun (n : ℕ) (x : Fin n → ℝ) ↦ Real.sqrt n * (sstEstimator z x - sstIndex μ z))
          atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
          (gaussianReal 0 v0) :=
        tendstoInDistribution_sstEstimator_normal μ hpos hz hvar_proj_pos
      let mulZ : ℝ → ℝ := fun x ↦ z * x
      have hmulZ_cont : Continuous mulZ := Continuous.mul continuous_const continuous_id
      have hclt_scaled := hclt_base.continuous_comp hmulZ_cont
      have hgauss_map : (gaussianReal 0 v0).map mulZ = gaussianReal 0 v1 := by
        dsimp only [mulZ]
        rw [gaussianReal_map_const_mul z, mul_zero]
        congr 1
        apply Subtype.ext
        change z ^ 2 * sstAsympVar μ z = τ₁ ^ 2
        rw [hsq3, sstELNumVar_def]
      have hpm_eq :
          (⟨(gaussianReal 0 v0).map (mulZ ∘ id), by infer_instance⟩ :
            ProbabilityMeasure ℝ) =
          ⟨(gaussianReal 0 v1).map (id : ℝ → ℝ), by infer_instance⟩ := by
        apply Subtype.ext
        exact hgauss_map.trans Measure.map_id.symm
      have hclt_z : TendstoInDistribution
          (fun (n : ℕ) (x : Fin n → ℝ) ↦
            z * (Real.sqrt n * (sstEstimator z x - S_h)))
          atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
          (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) := by
        refine ⟨hclt_scaled.forall_aemeasurable, by fun_prop, ?_⟩
        have ht := hclt_scaled.tendsto
        dsimp only [mulZ, S_h, v1] at ht hpm_eq ⊢
        exact hpm_eq ▸ ht
      refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_z
        (fun n ↦ ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          hW_meas n i).const_mul _).const_mul _)
        fun ε hε ↦ ?_
      rw [Metric.tendsto_nhds]
      intro η hη
      have hsqrt_t : Tendsto (fun n : ℕ ↦ ε * Real.sqrt n) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
      filter_upwards [eventually_ge_atTop 2, hsqrt_t.eventually_gt_atTop z] with n hn hzn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have : NeZero n := ⟨by omega⟩
      let πn := Measure.pi fun _ : Fin n ↦ μ
      have hae_pos : ∀ᵐ x ∂πn, ∀ i : Fin n, 0 ≤ x i := by
        rw [ae_all_iff]; intro i
        exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hpos_ae
      have hae_lt : ∀ᵐ x ∂πn, dist
          (Real.sqrt n * (((n : ℝ)⁻¹) * ∑ i : Fin n, W n x i))
          (z * (Real.sqrt n * (sstEstimator z x - S_h))) < ε := by
        filter_upwards [ae_injective_pi_sst μ n, hae_pos] with x hx_inj hxpos
        have hW_eval : ∑ i : Fin n, W n x i =
            ∑ i : Fin n, sstEmpiricalELScoreFn z S_h x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [W, Nat.pos_of_ne_zero (NeZero.ne n)]
        have havg := avg_sstEmpiricalELScoreFn_eq_of_injective hn hz.ne' S_h hx_inj
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have hm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          simpa using Nat.cast_sub (by omega : 1 ≤ n)
        have hm1_div : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) = 1 - (n : ℝ)⁻¹ := by
          rw [hm1_cast, sub_div, div_self hn_pos.ne', one_div]
        have hsq_inv : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
          calc Real.sqrt n * (n : ℝ)⁻¹ = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
                rw [Real.mul_self_sqrt hn_pos.le]
            _ = (Real.sqrt n)⁻¹ := by
                rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqn_pos.ne', one_mul]
        have hdiff : Real.sqrt n * (((n : ℝ)⁻¹) * ∑ i : Fin n, W n x i) -
            z * (Real.sqrt n * (sstEstimator z x - S_h)) =
            -(z * sstEstimator z x) / Real.sqrt n := by
          rw [hW_eval, havg, hm1_div]
          rw [div_eq_mul_inv, ← hsq_inv]
          ring
        rw [Real.dist_eq, hdiff, abs_div, abs_neg, abs_of_pos hsqn_pos, div_lt_iff₀ hsqn_pos]
        have hSh_nn : 0 ≤ sstEstimator z x := by
          rw [sstEstimator_def, empiricalUStat_def]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦
            (sstKernel_bounds hz (hxpos (e 0)) (hxpos (e 1))).1)
        have hSh_le : sstEstimator z x ≤ 1 := by
          rw [sstEstimator_def, empiricalUStat_def]
          have hch_ne : ((n.choose 2 : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
          calc (((n.choose 2 : ℕ) : ℝ)⁻¹) * ∑ e : Fin 2 ↪o Fin n, sstKernel z (x ∘ e)
                ≤ (((n.choose 2 : ℕ) : ℝ)⁻¹) * ∑ _ : Fin 2 ↪o Fin n, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
                    (sstKernel_bounds hz (hxpos (e 0)) (hxpos (e 1))).2)
                    (by positivity)
              _ = 1 := by
                  simp [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul,
                    inv_mul_cancel₀ hch_ne]
        rw [abs_of_nonneg (mul_nonneg hz.le hSh_nn)]
        nlinarith
      have hemp_null : πn.real
          {x : Fin n → ℝ | ε ≤ dist
            (Real.sqrt n * (((n : ℝ)⁻¹) * ∑ i : Fin n, W n x i))
            (z * (Real.sqrt n * (sstEstimator z x - S_h)))} = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff]; left
        rw [ae_iff] at hae_lt
        exact measure_mono_null (fun _ hx ↦ not_lt.mpr hx) hae_lt
      rw [hemp_null]; exact hη
    · -- Denominator convergence in probability
      intro ε hε
      rw [hsq4, sstELDenomMoment_def]
      have hs := tendsto_prob_sstEmpScore_sq_sub_ge μ hpos hz hS_nn hε
      rw [Metric.tendsto_nhds] at hs ⊢
      intro η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hs η hη)
      refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hW_sq : {x : Fin (m + 1) → ℝ | ε ≤ |((m + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (m + 1), (W (m + 1) x i) ^ 2 -
          ∫ a : ℝ, (sstELScoreFn μ z S_h a) ^ 2 ∂μ|} =
        {x : Fin (m + 1) → ℝ | ε ≤ |((m + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (m + 1), (sstEmpiricalELScoreFn z S_h x i) ^ 2 -
          ∫ a : ℝ, (sstELScoreFn μ z S_h a) ^ 2 ∂μ|} := by
        ext x; simp [W]
      rw [hW_sq]
      exact hN m (by omega)
    · -- Maximum score vanishing
      intro ε hε
      have hs := tendsto_prob_max_sstEmpScore_ge μ hpos hz hS_nn hε
      rw [Metric.tendsto_nhds] at hs ⊢
      intro η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hs η hη)
      refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hW_max : {x : Fin (m + 1) → ℝ | ∃ i : Fin (m + 1),
          ε * Real.sqrt (m + 1 : ℕ) ≤ |W (m + 1) x i|} =
        {x : Fin (m + 1) → ℝ | ∃ i : Fin (m + 1),
          ε * Real.sqrt (m + 1 : ℕ) ≤ |sstEmpiricalELScoreFn z S_h x i|} := by
        ext x; simp [W]
      rw [hW_max]
      exact hN m (by omega)
  refine ⟨fun n ↦ (measurable_elLogRatio (n + 1)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr (hW_meas (n + 1))), hmain.aemeasurable_limit, ?_⟩
  exact (hmain.tendsto.comp (tendsto_add_atTop_nat 1)).congr fun m ↦
    Subtype.ext (Measure.map_congr (ae_of_all _ fun x ↦ by dsimp only [W, S_h]; simp))

/-- Clamped centered symmetric kernel $\psi_3(\max(0, y_1), \max(0, y_2)) - S_h$ for the SST
jackknife empirical likelihood estimating equation (Eq. (25)). -/
noncomputable def sstJELKernel (z S_h : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  sstKernel z ![max 0 (y 0), max 0 (y 1)] - S_h

/-- Delete-one jackknife pseudo-values $\widehat{Q}_k = n\widehat{S}_h -
(n - 1)\widehat{S}_{h, n-1, k} - S_h$ for the SST index (Eq. (25)). -/
noncomputable def sstJELPseudoValues (z S_h : ℝ) {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  uStat2PseudoValues (sstJELKernel z S_h) x

lemma sstJELPseudoValues_def (z S_h : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    sstJELPseudoValues z S_h x = uStat2PseudoValues (sstJELKernel z S_h) x := rfl

/-- On non-negative observations, `sstJELPseudoValues z S_h x k` equals
`uStat2PseudoValues (sstKernel z) x k - S_h` (Eq. (25)). -/
lemma sstJELPseudoValues_eq_sub {z S_h : ℝ} {m : ℕ} {x : Fin (m + 3) → ℝ}
    (hx : ∀ i, 0 ≤ x i) (k : Fin (m + 3)) :
    sstJELPseudoValues z S_h x k = uStat2PseudoValues (sstKernel z) x k - S_h := by
  have heq : ∀ (r : ℕ) (w : Fin (r + 2) → ℝ), (∀ i, 0 ≤ w i) →
      empiricalUStat 2 (sstJELKernel z S_h) w = empiricalUStat 2 (sstKernel z) w - S_h := by
    intro r w hw
    rw [empiricalUStat_def, empiricalUStat_def]
    have hcard : (((r + 2).choose 2 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hsum : ∑ e : Fin 2 ↪o Fin (r + 2), sstJELKernel z S_h (w ∘ e) =
        ∑ e : Fin 2 ↪o Fin (r + 2), (sstKernel z (w ∘ e) - S_h) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hvec : ![w (e 0), w (e 1)] = w ∘ e := by
        funext i; fin_cases i <;> rfl
      simp [sstJELKernel, max_eq_right (hw (e 0)), max_eq_right (hw (e 1)), hvec]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_orderEmbedding_fin (d := 2) (n := r + 2), nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hcard]
  rw [sstJELPseudoValues_def, uStat2PseudoValues_succ, uStat2PseudoValues_succ,
    heq (m + 1) x hx, heq m (k.removeNth x) (fun i ↦ hx (k.succAbove i))]
  push_cast
  ring

/-- **Theorem 8 (Jackknife empirical likelihood Wilks theorem for $S_h$, `\label{thm:sstjel}`)**:
for any atomless probability measure $\mu$ on $\mathbb{R}$ supported on $(0, \infty)$ and $z > 0$
with $\sigma_g^2 = \mathrm{Var}(g_2(X)) > 0$,
$$J_2(S_h) \xrightarrow{d} \chi^2_1.$$ -/
theorem tendstoInDistribution_sstJEL_chiSquared
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z)
    (hvar_pos : 0 < Var[sstProj1 μ z; μ]) :
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ elLogRatio (sstJELPseudoValues z (sstIndex μ z) x))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let S_h := sstIndex μ z
  have h0_ae : ∀ᵐ a ∂μ, 0 < a := by
    rw [ae_iff]; simpa [not_lt, Set.Iic_def] using hpos
  have h0_nn : ∀ᵐ a ∂μ, 0 ≤ a := h0_ae.mono fun _ h ↦ h.le
  let π2 := Measure.pi fun _ : Fin 2 ↦ μ
  have hae_eq : sstJELKernel z S_h =ᵐ[π2] fun y : Fin 2 → ℝ ↦ sstKernel z y - S_h := by
    have hae0 : ∀ᵐ y ∂π2, 0 ≤ y 0 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae h0_nn
    have hae1 : ∀ᵐ y ∂π2, 0 ≤ y 1 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae h0_nn
    filter_upwards [hae0, hae1] with y h0 h1
    have hvec : ![max 0 (y 0), max 0 (y 1)] = y := by
      funext i; fin_cases i <;> simp [max_eq_right h0, max_eq_right h1]
    simp [sstJELKernel, hvec]
  have hae_b : ∀ᵐ y ∂π2, 0 ≤ sstKernel z y ∧ sstKernel z y ≤ 1 := by
    have hae0 : ∀ᵐ y ∂π2, 0 ≤ y 0 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae h0_nn
    have hae1 : ∀ᵐ y ∂π2, 0 ≤ y 1 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae h0_nn
    filter_upwards [hae0, hae1] with y h0 h1 using sstKernel_bounds hz h0 h1
  have hS_bounds : 0 ≤ S_h ∧ S_h ≤ 1 := by
    have hmean_eq : S_h = ∫ y, sstKernel z y ∂π2 := (sstKernel_mean_eq_sstIndex μ hpos hz).symm
    refine ⟨?_, ?_⟩
    · rw [hmean_eq]; exact integral_nonneg_of_ae (hae_b.mono fun _ h ↦ h.1)
    · rw [hmean_eq]
      calc ∫ y, sstKernel z y ∂π2 ≤ ∫ _ : Fin 2 → ℝ, (1 : ℝ) ∂π2 := by
            refine integral_mono_ae ?_ (integrable_const 1) (hae_b.mono fun _ h ↦ h.2)
            exact (memLp_of_bounded (a := -1) (b := 1)
              (hae_b.mono fun _ h ↦ ⟨by linarith [h.1], h.2⟩)
              (measurable_sstKernel z).aestronglyMeasurable 2).integrable one_le_two
        _ = 1 := by simp
  have hh_meas : Measurable (sstJELKernel z S_h) := by
    unfold sstJELKernel
    have hclamp : Measurable (fun y : Fin 2 → ℝ ↦ ![max 0 (y 0), max 0 (y 1)]) :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const.max (measurable_pi_apply 0)
        · exact measurable_const.max (measurable_pi_apply 1)
    exact ((measurable_sstKernel z).comp hclamp).sub measurable_const
  have hh_sym : IsSymmetricKernel (sstJELKernel z S_h) := by
    intro σ y
    dsimp [sstJELKernel]
    have hperm_vec : ![max 0 (y (σ 0)), max 0 (y (σ 1))] =
        ![max 0 (y 0), max 0 (y 1)] ∘ σ := by
      funext i
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by generalize σ 0 = j; fin_cases j <;> simp
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by generalize σ 1 = j; fin_cases j <;> simp
      have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      fin_cases i <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
    rw [hperm_vec, isSymmetricKernel_sstKernel z σ]
  have hM : ∀ y : Fin 2 → ℝ, |sstJELKernel z S_h y| ≤ 2 := by
    intro y
    unfold sstJELKernel
    have hb := sstKernel_bounds (y := ![max 0 (y 0), max 0 (y 1)])
      hz (le_max_left 0 (y 0)) (le_max_left 0 (y 1))
    rw [abs_le]; constructor <;> linarith [hb.1, hb.2, hS_bounds.1, hS_bounds.2]
  have hmean : uStatMean μ (sstJELKernel z S_h) = 0 := by
    rw [uStatMean_def, integral_congr_ae hae_eq]
    have hint : Integrable (sstKernel z) π2 :=
      (memLp_of_bounded (a := -1) (b := 1)
        (hae_b.mono fun _ h ↦ ⟨by linarith [h.1], h.2⟩)
        (measurable_sstKernel z).aestronglyMeasurable 2).integrable one_le_two
    rw [integral_sub hint (integrable_const S_h), sstKernel_mean_eq_sstIndex μ hpos hz,
      integral_const, probReal_univ, one_smul]
    simp [S_h]
  have hproj_ae : uStatProj1 μ (sstJELKernel z S_h) =ᵐ[μ]
      fun x : ℝ ↦ sstProj1 μ z x - S_h := by
    filter_upwards [h0_ae] with x hx
    rw [uStatProj1_eq_integral_finCons, hmean, sub_zero]
    have hcons (u : Fin 1 → ℝ) :
        sstJELKernel z S_h (Fin.cons x u) =
          sstJELKernel z S_h ![x, MeasurableEquiv.funUnique (Fin 1) ℝ u] := by
      congr 1; funext i; fin_cases i <;> rfl
    simp_rw [hcons]
    have hint_eq := (measurePreserving_funUnique μ (Fin 1)).integral_comp'
      (g := fun y : ℝ ↦ sstJELKernel z S_h ![x, y])
    erw [hint_eq]
    have hae_y : (fun y : ℝ ↦ sstJELKernel z S_h ![x, y]) =ᵐ[μ]
        fun y : ℝ ↦ sstKernel z ![x, y] - S_h := by
      filter_upwards [h0_nn] with y hy
      have hvec : ![max 0 x, max 0 y] = ![x, y] := by
        funext i; fin_cases i <;> simp [max_eq_right hx.le, max_eq_right hy]
      simp [sstJELKernel, hvec]
    rw [integral_congr_ae hae_y]
    have hvec_meas : Measurable (fun y : ℝ ↦ (![x, y] : Fin 2 → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const
        · exact measurable_id
    have hint_y : Integrable (fun y : ℝ ↦ sstKernel z ![x, y]) μ :=
      (memLp_of_bounded (a := -1) (b := 1)
        (h0_nn.mono fun y hy ↦ abs_le.mp (abs_sstKernel_le (y := ![x, y]) hz hx.le hy))
        ((measurable_sstKernel z).comp hvec_meas).aestronglyMeasurable 2).integrable one_le_two
    have hproj1 := uStatProj1_sstKernel_eq μ hpos hz hx
    rw [uStatProj1_eq_integral_finCons, uStatMean_def,
      sstKernel_mean_eq_sstIndex μ hpos hz] at hproj1
    have hcons' (u : Fin 1 → ℝ) :
        sstKernel z (Fin.cons x u) =
          sstKernel z ![MeasurableEquiv.funUnique (Fin 1) ℝ u, x] := by
      have heq : Fin.cons x u = ![u 0, x] ∘ Equiv.swap 0 1 := by
        funext i; fin_cases i <;> rfl
      rw [heq, isSymmetricKernel_sstKernel z (Equiv.swap 0 1)]
      rfl
    simp_rw [hcons'] at hproj1
    have hint_eq' := (measurePreserving_funUnique μ (Fin 1)).integral_comp'
      (g := fun y : ℝ ↦ sstKernel z ![y, x])
    erw [hint_eq'] at hproj1
    have hswap_y (y : ℝ) : sstKernel z ![y, x] = sstKernel z ![x, y] := by
      have heq : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 := by
        funext i; fin_cases i <;> rfl
      rw [heq, isSymmetricKernel_sstKernel z (Equiv.swap 0 1)]
    simp_rw [hswap_y] at hproj1
    rw [integral_sub hint_y (integrable_const S_h), integral_const, probReal_univ, one_smul]
    calc (∫ a : ℝ, sstKernel z ![x, a] ∂μ) - S_h
          = (∫ y : ℝ, sstKernel z ![x, y] ∂μ - sstIndex μ z) := by dsimp only [S_h]
      _ = sstProj1 μ z x - sstIndex μ z := hproj1
      _ = sstProj1 μ z x - S_h := by dsimp only [S_h]
  have hvar_u_pos : 0 < Var[uStatProj1 μ (sstJELKernel z S_h); μ] := by
    rw [variance_congr hproj_ae, variance_sub_const]
    · exact hvar_pos
    · exact (measurable_sstProj1 μ z).aestronglyMeasurable
  exact tendstoInDistribution_jelLogRatio_uStat2_chiSquared
    μ hh_meas hh_sym zero_lt_two hM hmean hvar_u_pos

end SSTELAndJEL

end Papers.arxiv_2603_17327
