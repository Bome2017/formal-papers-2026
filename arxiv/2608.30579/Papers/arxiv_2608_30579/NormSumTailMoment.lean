module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.NormSumKernels

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Uniform Tail Second Moments for Gaussian-Smoothed Normalized Sums

Uniform integrability / uniform tail second-moment envelope for Gaussian-smoothed normalized sums
`piNormSumKernel κ n y ∗ 𝒩(0, t)` and `normSum ξ n + G` given `covarVec η n`, proved directly
under standard Lean axioms via truncation and fourth-moment bounds (`arXiv:2608.30579v1`, Section 4,
Eqs. (4.15)–(4.17)).

## Main declarations

- `Papers.«arxiv-2608.30579».exists_uniform_tailSecondMoment_piNormSumKernel_conv_gaussianReal`:
  kernel-level uniform tail second-moment envelope for `piNormSumKernel κ n y ∗ 𝒩(0, t)`.
- `Papers.«arxiv-2608.30579».exists_uniform_tailSecondMoment_normSum_add_gaussianReal`:
  random-variable uniform tail second-moment bound for `normSum ξ n + G` given `covarVec η n`.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 4 (`\label{sec:proof}`), Eqs. (4.15)–(4.17).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Uniform tail second moment for Gaussian-smoothed normalized sums -/

section UniformTailSecondMoment

private lemma pi_prod_map_arrowProd {ι α β : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (γ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    (Measure.pi fun _ : ι ↦ μ.prod γ).map (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
      (Measure.pi fun _ : ι ↦ μ).prod (Measure.pi fun _ : ι ↦ γ) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : ι ↦ μ.prod γ).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  refine ext_prod_pi (by simp) fun A B hA hB ↦ ?_
  rw [e.map_apply, show e ⁻¹' ((Set.univ.pi A) ×ˢ (Set.univ.pi B)) =
      Set.univ.pi fun i : ι ↦ A i ×ˢ B i by
      ext q; simp [e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        Set.mem_pi, forall_and],
    Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod (A i) (B i)

private lemma memLp_normSum {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W : ℕ → Ω' → ℝ} (hW : ∀ k, MemLp (W k) 2 P') (n : ℕ) : MemLp (normSum W n) 2 P' := by
  rw [show normSum W n = fun x ↦ (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, W i) x from
    by ext ω; simp [normSum_def]]
  exact (memLp_finsetSum' (Finset.range n) fun i _ ↦ hW i).const_mul (Real.sqrt n)⁻¹

private lemma normSum_gaussianReal_eq (v : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map
        (fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i) = gaussianReal 0 v := by
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map
      (fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_map_mul_comp (by fun_prop),
    iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)), Finset.prod_apply,
    Finset.prod_congr rfl fun i _ ↦ by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) i).map_eq,
        charFun_gaussianReal],
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul,
    charFun_gaussianReal]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring

private lemma integral_sum_range_pow_four_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : ℕ → Ω' → ℝ} (hU_m : ∀ i, Measurable (U i))
    (hU_ind : iIndepFun U P') {C : ℝ} (hC : 0 ≤ C) (hU_bd : ∀ i ω, |U i ω| ≤ C)
    (hU_mean : ∀ i, ∫ ω, U i ω ∂P' = 0) :
    ∀ n : ℕ,
      (∫ ω, (∑ i ∈ Finset.range n, U i ω) ^ 2 ∂P' ≤ (n : ℝ) * C ^ 2) ∧
      (∫ ω, (∑ i ∈ Finset.range n, U i ω) ^ 4 ∂P' ≤ 3 * (n : ℝ) ^ 2 * C ^ 4)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨ih2, ih4⟩ := integral_sum_range_pow_four_le hU_m hU_ind hC hU_bd hU_mean n
    let s : Ω' → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, U i ω; let u : Ω' → ℝ := U n
    have hs_m : Measurable s := Finset.measurable_sum _ fun i _ ↦ hU_m i
    have hs_bd (ω : Ω') : |s ω| ≤ (n : ℝ) * C := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hU_bd i ω).trans_eq (by simp))
    have hpow_int {a b : ℕ} : Integrable (fun ω ↦ s ω ^ a * u ω ^ b) P' :=
      Integrable.of_bound ((hs_m.pow_const a).mul ((hU_m n).pow_const b)).aestronglyMeasurable
        (((n : ℝ) * C) ^ a * C ^ b) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hs_bd ω) a)
            (pow_le_pow_left₀ (abs_nonneg _) (hU_bd n ω) b) (by positivity) (by positivity))
    have hadd {f g : Ω' → ℝ} (hf : Integrable f P') (hg : Integrable g P') :
        Integrable (fun ω ↦ f ω + g ω) P' := hf.add hg
    have hs_mean : ∫ ω, s ω ∂P' = 0 := by
      rw [integral_finsetSum _ fun i _ ↦ Integrable.of_bound (hU_m i).aestronglyMeasurable C
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hU_bd i ω)]
      simp [hU_mean]
    have hind_su : IndepFun s u P' := (show (∑ j ∈ Finset.range n, U j) = s by ext ω; simp [s]) ▸
      hU_ind.indepFun_sum_range_succ hU_m n
    have hcross (a b : ℕ) : ∫ ω, s ω ^ a * u ω ^ b ∂P' =
        (∫ ω, s ω ^ a ∂P') * (∫ ω, u ω ^ b ∂P') :=
      (hind_su.comp (by fun_prop : Measurable fun x : ℝ ↦ x ^ a)
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ b)).integral_fun_mul_eq_mul_integral
        (hs_m.pow_const a).aestronglyMeasurable ((hU_m n).pow_const b).aestronglyMeasurable
    have hx1 : ∫ ω, s ω * u ω ∂P' = 0 := by simpa [u, hU_mean n] using hcross 1 1
    have hx31 : ∫ ω, s ω ^ 3 * u ω ∂P' = 0 := by simpa [u, hU_mean n] using hcross 3 1
    have hx13 : ∫ ω, s ω * u ω ^ 3 ∂P' = 0 := by simpa [hs_mean] using hcross 1 3
    have hu_le (k : ℕ) (hk : Even k) : ∫ ω, u ω ^ k ∂P' ≤ C ^ k :=
      (integral_mono (by simpa using hpow_int (a := 0) (b := k)) (integrable_const _) fun ω ↦ by
        rw [← hk.pow_abs (u ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_bd n ω) k).trans_eq
        (by simp)
    have hstep2 : ∫ ω, (s ω + u ω) ^ 2 ∂P' ≤ ((n + 1 : ℕ) : ℝ) * C ^ 2 := by
      have ha20 : Integrable (fun ω ↦ s ω ^ 2) P' := by simpa using hpow_int (a := 2) (b := 0)
      have ha11 : Integrable (fun ω ↦ 2 * (s ω * u ω)) P' := by
        simpa using (hpow_int (a := 1) (b := 1)).const_mul 2
      rw [show (fun ω ↦ (s ω + u ω) ^ 2) = fun ω ↦ (s ω ^ 2 + 2 * (s ω * u ω)) + u ω ^ 2 from
          by ext ω; ring,
        integral_add (hadd ha20 ha11) (by simpa using hpow_int (a := 0) (b := 2)),
        integral_add ha20 ha11, integral_const_mul, hx1, mul_zero, add_zero]
      push_cast; linarith [hu_le 2 even_two]
    have hstep4 : ∫ ω, (s ω + u ω) ^ 4 ∂P' ≤ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 * C ^ 4 := by
      have hb40 : Integrable (fun ω ↦ s ω ^ 4) P' := by simpa using hpow_int (a := 4) (b := 0)
      have hb31 : Integrable (fun ω ↦ 4 * (s ω ^ 3 * u ω)) P' := by
        simpa using (hpow_int (a := 3) (b := 1)).const_mul 4
      have hb13 : Integrable (fun ω ↦ 4 * (s ω * u ω ^ 3)) P' := by
        simpa using (hpow_int (a := 1) (b := 3)).const_mul 4
      have hb04 : Integrable (fun ω ↦ u ω ^ 4) P' := by simpa using hpow_int (a := 0) (b := 4)
      rw [show (fun ω ↦ (s ω + u ω) ^ 4) = fun ω ↦ ((s ω ^ 4 + 4 * (s ω ^ 3 * u ω)) +
            6 * (s ω ^ 2 * u ω ^ 2)) + (4 * (s ω * u ω ^ 3) + u ω ^ 4) from by ext ω; ring,
        integral_add (hadd (hadd hb40 hb31) ((hpow_int (a := 2) (b := 2)).const_mul 6))
          (hadd hb13 hb04),
        integral_add (hadd hb40 hb31) ((hpow_int (a := 2) (b := 2)).const_mul 6),
        integral_add hb40 hb31, integral_add hb13 hb04, integral_const_mul, integral_const_mul,
        integral_const_mul, hx31, hx13, hcross 2 2]
      have h6 := mul_le_mul ih2 (hu_le 2 even_two) (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity)
      push_cast; nlinarith [pow_nonneg hC 4, hu_le 4 (by decide)]
    exact ⟨by simpa [s, u, Finset.sum_range_succ] using hstep2,
      by simpa [s, u, Finset.sum_range_succ] using hstep4⟩

private lemma integral_normSum_sq_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : ℕ → Ω' → ℝ} (hW_ind : iIndepFun W P')
    (hW_mem2 : ∀ k, MemLp (W k) 2 P') (hW_mean : ∀ k, ∫ ω, W k ω ∂P' = 0)
    (hW_sq_eq : ∀ k, ∫ ω, (W k ω) ^ 2 ∂P' = ∫ ω, (W 0 ω) ^ 2 ∂P')
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (normSum W n ω) ^ 2 ∂P' = ∫ ω, (W 0 ω) ^ 2 ∂P' := by
  have hns_mean : ∫ ω, normSum W n ω ∂P' = 0 := by
    simp only [normSum_def]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hW_mem2 i).integrable one_le_two]
    simp [hW_mean]
  have hvar_eq : ∫ ω, (normSum W n ω) ^ 2 ∂P' = Var[normSum W n; P'] := by
    rw [variance_eq_integral (memLp_normSum hW_mem2 n).aemeasurable]
    change _ = ∫ ω, (normSum W n ω - ∫ ω', normSum W n ω' ∂P') ^ 2 ∂P'; simp [hns_mean]
  have hvar_i (i : ℕ) : Var[W i; P'] = ∫ ω, (W 0 ω) ^ 2 ∂P' := by
    rw [variance_eq_integral (hW_mem2 i).aemeasurable]
    change ∫ ω, (W i ω - ∫ ω', W i ω' ∂P') ^ 2 ∂P' = _; simp [hW_mean i, hW_sq_eq i]
  rw [hvar_eq]; change Var[fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, W i ω; P'] = _
  rw [variance_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    show (fun ω ↦ ∑ i ∈ Finset.range n, W i ω) = ∑ i ∈ Finset.range n, W i by ext ω; simp,
    IndepFun.variance_sum (fun i _ ↦ hW_mem2 i) (fun i _ j _ hij ↦ hW_ind.indepFun hij)]
  simp_rw [hvar_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

private lemma tail_sq_le_of_fourth_moment {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω' → ℝ} (hZ_m : ∀ k, Measurable (Z k))
    (hZ_ind : iIndepFun Z P') (hZ_law : ∀ k, P'.map (Z k) = P'.map (Z 0))
    (hZ_mem2 : ∀ k, MemLp (Z k) 2 P') (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P' = 0)
    (hZ_sq_eq : ∀ k, ∫ ω, (Z k ω) ^ 2 ∂P' = ∫ ω, (Z 0 ω) ^ 2 ∂P')
    {n : ℕ} (hn : 1 ≤ n) {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) :
    ∫ ω in {ω : Ω' | R ≤ |normSum Z n ω|}, (normSum Z n ω) ^ 2 ∂P' ≤
      96 * M ^ 4 / R + 2 * (∫ ω, (Z 0 ω) ^ 2 ∂P') / R +
        2 * tailSecondMoment (P'.map (Z 0)) M := by
  have hR_pos : 0 < R := by linarith
  let trunc : ℝ → ℝ := fun x ↦ if |x| ≤ M then x else 0
  have htrunc_m : Measurable trunc := Measurable.ite
    (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const
  have htrunc_bd (x : ℝ) : |trunc x| ≤ M := by
    dsimp only [trunc]; split_ifs with h <;> simp [h, hM]
  have htrunc_int (k : ℕ) : Integrable (fun ω ↦ trunc (Z k ω)) P' :=
    Integrable.of_bound (htrunc_m.comp (hZ_m k)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using htrunc_bd (Z k ω))
  let c : ℝ := ∫ ω, trunc (Z 0 ω) ∂P'
  have hc_bd : |c| ≤ M := (norm_integral_le_integral_norm _).trans ((integral_mono
    (htrunc_int 0).norm (integrable_const M) fun ω ↦ by
      simpa [Real.norm_eq_abs] using htrunc_bd (Z 0 ω)).trans_eq (by simp))
  let U : ℕ → Ω' → ℝ := fun k ω ↦ trunc (Z k ω) - c
  let V : ℕ → Ω' → ℝ := fun k ω ↦ Z k ω - U k ω
  have hU_m (k : ℕ) : Measurable (U k) := (htrunc_m.comp (hZ_m k)).sub measurable_const
  have hV_ind : iIndepFun V P' := hZ_ind.comp (fun _ x ↦ x - (trunc x - c))
    (fun _ ↦ measurable_id.sub (htrunc_m.sub measurable_const))
  have hU_bd (k : ℕ) (ω : Ω') : |U k ω| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [htrunc_bd (Z k ω), hc_bd])
  have hU_mean (k : ℕ) : ∫ ω, U k ω ∂P' = 0 := by
    have hmap (j : ℕ) : ∫ ω, trunc (Z j ω) ∂P' = ∫ x, trunc x ∂(P'.map (Z j)) :=
      (integral_map (hZ_m j).aemeasurable htrunc_m.aestronglyMeasurable).symm
    simp only [U]; rw [integral_sub (htrunc_int k) (integrable_const c), hmap k, hZ_law k,
      ← hmap 0, integral_const, probReal_univ, one_smul, sub_self]
  have hU_mem2 (k : ℕ) : MemLp (U k) 2 P' :=
    MemLp.of_bound (hU_m k).aestronglyMeasurable (2 * M) (ae_of_all _ fun ω ↦ hU_bd k ω)
  have hV_mem2 (k : ℕ) : MemLp (V k) 2 P' := (hZ_mem2 k).sub (hU_mem2 k)
  have hV_mean (k : ℕ) : ∫ ω, V k ω ∂P' = 0 := by
    simp only [V]; rw [integral_sub ((hZ_mem2 k).integrable one_le_two)
      ((hU_mem2 k).integrable one_le_two), hZ_mean k, hU_mean k, sub_zero]
  have hV_sq_eq (k : ℕ) : ∫ ω, (V k ω) ^ 2 ∂P' = ∫ ω, (V 0 ω) ^ 2 ∂P' := by
    have hmap (j : ℕ) : ∫ ω, (V j ω) ^ 2 ∂P' = ∫ x, (x - (trunc x - c)) ^ 2 ∂(P'.map (Z j)) :=
      (integral_map (hZ_m j).aemeasurable
        ((measurable_id.sub (htrunc_m.sub measurable_const)).pow_const
          2).aestronglyMeasurable).symm
    rw [hmap k, hZ_law k, ← hmap 0]
  have hU4_bd : ∫ ω, (normSum U n ω) ^ 4 ∂P' ≤ 48 * M ^ 4 := by
    have h4 := (integral_sum_range_pow_four_le hU_m
      (hZ_ind.comp (fun _ x ↦ trunc x - c) fun _ ↦ htrunc_m.sub measurable_const)
      (by linarith) hU_bd hU_mean n).2
    rw [show (fun ω ↦ (normSum U n ω) ^ 4) = fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
        (∑ i ∈ Finset.range n, U i ω) ^ 4 from by
      ext ω; rw [normSum_def, mul_pow, inv_pow, show (Real.sqrt n) ^ 4 = (n : ℝ) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]]; ring,
      integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq
      (by field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring)
  have hV2_bd : ∫ ω, (normSum V n ω) ^ 2 ∂P' ≤ tailSecondMoment (P'.map (Z 0)) M := by
    rw [integral_normSum_sq_eq hV_ind hV_mem2 hV_mean hV_sq_eq hn]
    let d : Ω' → ℝ := fun ω ↦ Z 0 ω - trunc (Z 0 ω)
    have hd_mem2 : MemLp d 2 P' := (hZ_mem2 0).sub (MemLp.of_bound
      (htrunc_m.comp (hZ_m 0)).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using htrunc_bd (Z 0 ω)))
    have hadd {f g : Ω' → ℝ} (hf : Integrable f P') (hg : Integrable g P') :
        Integrable (fun ω ↦ f ω + g ω) P' := hf.add hg
    have hV0_le_d2 : ∫ ω, (V 0 ω) ^ 2 ∂P' ≤ ∫ ω, (d ω) ^ 2 ∂P' := by
      rw [show (fun ω ↦ (V 0 ω) ^ 2) = fun ω ↦ ((d ω) ^ 2 + 2 * c * d ω) + c ^ 2 from
          by ext ω; simp only [V, U, d]; ring,
        integral_add (hadd hd_mem2.integrable_sq
          ((hd_mem2.integrable one_le_two).const_mul (2 * c))) (integrable_const _),
        integral_add hd_mem2.integrable_sq ((hd_mem2.integrable one_le_two).const_mul (2 * c)),
        integral_const_mul, integral_sub ((hZ_mem2 0).integrable one_le_two) (htrunc_int 0),
        hZ_mean 0, zero_sub, integral_const, probReal_univ, one_smul]
      linarith [sq_nonneg c]
    have htail : MeasurableSet {ω : Ω' | M ≤ |Z 0 ω|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hZ_m 0))
    have hd2_le : ∫ ω, (d ω) ^ 2 ∂P' ≤ ∫ ω in {ω : Ω' | M ≤ |Z 0 ω|}, (Z 0 ω) ^ 2 ∂P' := by
      rw [← integral_indicator htail]
      refine integral_mono hd_mem2.integrable_sq ((hZ_mem2 0).integrable_sq.indicator htail)
        fun ω ↦ ?_
      dsimp only [d, trunc]; split_ifs with h
      · simpa using Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
      · rw [sub_zero, Set.indicator_of_mem (not_le.mp h).le]
    refine hV0_le_d2.trans (hd2_le.trans_eq ?_)
    rw [← rvTailSecondMoment_eq_tailSecondMoment_map (hZ_m 0).aemeasurable M,
      rvTailSecondMoment_def, hZ_mean 0]; simp
  let A : Set Ω' := {ω : Ω' | R ≤ |normSum Z n ω|}
  have hA_m : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_normSum hZ_m n))
  have hZ_ns_mem2 := memLp_normSum hZ_mem2 n; have hV_ns_mem2 := memLp_normSum hV_mem2 n
  have hU_ns_4_int : Integrable (fun ω ↦ (normSum U n ω) ^ 4) P' := by
    refine Integrable.of_bound ((measurable_normSum hU_m n).pow_const 4).aestronglyMeasurable
      (((Real.sqrt n)⁻¹ * ((n : ℝ) * (2 * M))) ^ 4) (ae_of_all _ fun ω ↦ ?_)
    have hbd : |normSum U n ω| ≤ (Real.sqrt n)⁻¹ * ((n : ℝ) * (2 * M)) := by
      rw [normSum_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hU_bd i ω).trans_eq (by simp))) (by positivity)
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hbd 4
  have hcheb : P'.real A ≤ (∫ ω, (Z 0 ω) ^ 2 ∂P') / R ^ 2 := by
    rw [← integral_normSum_sq_eq hZ_ind hZ_mem2 hZ_mean hZ_sq_eq hn,
      le_div_iff₀ (sq_pos_of_pos hR_pos)]
    calc P'.real A * R ^ 2 = ∫ _ in A, R ^ 2 ∂P' := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω in A, (normSum Z n ω) ^ 2 ∂P' := setIntegral_mono_on
          (integrable_const _).integrableOn hZ_ns_mem2.integrable_sq.integrableOn hA_m
          fun ω hω ↦ by rw [← sq_abs (normSum Z n ω)]; exact pow_le_pow_left₀ hR_pos.le hω 2
      _ ≤ ∫ ω, (normSum Z n ω) ^ 2 ∂P' :=
          setIntegral_le_integral hZ_ns_mem2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hpt (ω : Ω') :
      (normSum Z n ω) ^ 2 ≤ 2 * ((normSum U n ω) ^ 4 / R) + 2 * R + 2 * (normSum V n ω) ^ 2 := by
    have hsplit : normSum Z n ω = normSum U n ω + normSum V n ω := by
      simp only [normSum_def, V, U, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (normSum Z n ω) ^ 2 ≤ 2 * (normSum U n ω) ^ 2 + 2 * (normSum V n ω) ^ 2 := by
      rw [hsplit]; nlinarith [sq_nonneg (normSum U n ω - normSum V n ω)]
    have h2 : (normSum U n ω) ^ 2 ≤ (normSum U n ω) ^ 4 / R + R := by
      rw [← mul_le_mul_iff_right₀ hR_pos, mul_add, mul_div_cancel₀ _ hR_pos.ne']
      nlinarith [sq_nonneg ((normSum U n ω) ^ 2 - R)]
    linarith
  have hiU : Integrable (fun ω ↦ 2 * ((normSum U n ω) ^ 4 / R)) P' :=
    (hU_ns_4_int.div_const R).const_mul 2
  have hi12 : Integrable (fun ω ↦ 2 * ((normSum U n ω) ^ 4 / R) + 2 * R) P' :=
    hiU.add (integrable_const (2 * R))
  have hiV : Integrable (fun ω ↦ 2 * (normSum V n ω) ^ 2) P' :=
    hV_ns_mem2.integrable_sq.const_mul 2
  calc ∫ ω in A, (normSum Z n ω) ^ 2 ∂P'
    _ ≤ ∫ ω in A, (2 * ((normSum U n ω) ^ 4 / R) + 2 * R + 2 * (normSum V n ω) ^ 2) ∂P' :=
        setIntegral_mono_on hZ_ns_mem2.integrable_sq.integrableOn (hi12.add hiV).integrableOn hA_m
          fun ω _ ↦ hpt ω
    _ = (∫ ω in A, 2 * ((normSum U n ω) ^ 4 / R) ∂P') + (∫ ω in A, 2 * R ∂P') +
          (∫ ω in A, 2 * (normSum V n ω) ^ 2 ∂P') := by
        rw [integral_add hi12.integrableOn hiV.integrableOn,
          integral_add hiU.integrableOn (integrable_const (2 * R)).integrableOn]
    _ ≤ (∫ ω, 2 * ((normSum U n ω) ^ 4 / R) ∂P') + 2 * R * P'.real A +
          (∫ ω, 2 * (normSum V n ω) ^ 2 ∂P') := add_le_add (add_le_add
        (setIntegral_le_integral hiU (ae_of_all _ fun _ ↦ by positivity))
        (by rw [setIntegral_const, smul_eq_mul]; ring_nf; rfl))
        (setIntegral_le_integral hiV (ae_of_all _ fun _ ↦ by positivity))
    _ ≤ 96 * M ^ 4 / R + 2 * (∫ ω, (Z 0 ω) ^ 2 ∂P') / R +
          2 * tailSecondMoment (P'.map (Z 0)) M := by
        rw [integral_const_mul, integral_div, integral_const_mul]
        have h1 : 2 * ((∫ ω, (normSum U n ω) ^ 4 ∂P') / R) ≤ 96 * M ^ 4 / R :=
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hU4_bd hR_pos.le)
            zero_le_two).trans_eq (by ring)
        have h2 : 2 * R * P'.real A ≤ 2 * (∫ ω, (Z 0 ω) ^ 2 ∂P') / R :=
          (mul_le_mul_of_nonneg_left hcheb (by positivity)).trans_eq (by field_simp [hR_pos.ne'])
        linarith [mul_le_mul_of_nonneg_left hV2_bd zero_le_two]

private lemma mean_piNormSumKernel_conv_gaussianReal {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] (v : ℝ≥0) (n : ℕ) {y : Fin n → 𝓨}
    (hy : ∀ i : Fin n, MemLp id 2 (κ (y i))) (hp_mem2 : MemLp id 2 (piNormSumKernel κ n y)) :
    ∫ z, z ∂(piNormSumKernel κ n y ∗ gaussianReal 0 v) =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, ∫ x, x ∂(κ (y i)) := by
  have hi1 : Integrable (fun x : ℝ ↦ x) (piNormSumKernel κ n y) := hp_mem2.integrable one_le_two
  have hi2 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
  rw [Measure.conv, integral_map measurable_add.aemeasurable aestronglyMeasurable_id
      (f := fun z : ℝ ↦ z),
    integral_add (hi1.comp_fst (gaussianReal 0 v)) (hi2.comp_snd (piNormSumKernel κ n y)),
    integral_prod_fst_prob hi1, integral_prod_snd_prob hi2, integral_id_gaussianReal, add_zero,
    piNormSumKernel_apply,
    integral_map (by fun_prop) aestronglyMeasurable_id (f := fun x : ℝ ↦ x), integral_const_mul]
  congr 1
  refine (integral_finsetSum Finset.univ fun i _ ↦ ((hy i).comp_measurePreserving
    (measurePreserving_eval (fun j : Fin n ↦ κ (y j)) i)).integrable one_le_two).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← (measurePreserving_eval (fun j : Fin n ↦ κ (y j)) i).map_eq]
  exact (integral_map (measurable_pi_apply i).aemeasurable
    (by fun_prop : Measurable fun x : ℝ ↦ x).aestronglyMeasurable).symm

private lemma tailSecondMoment_piNormSumKernel_conv_gaussianReal {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] (t : ℝ) (n : ℕ) {y : Fin n → 𝓨}
    (hy : ∀ i : Fin n, MemLp id 2 (κ (y i))) (hp_mem2 : MemLp id 2 (piNormSumKernel κ n y))
    (m₀ : 𝓨 → ℝ) (hm₀_eq : ∀ z, m₀ z = ∫ x, x ∂(κ z)) (R : ℝ) :
    let γ := gaussianReal 0 t.toNNReal
    let μ := (Real.sqrt n)⁻¹ * ∑ i : Fin n, m₀ (y i)
    tailSecondMoment (piNormSumKernel κ n y ∗ γ) R =
      ∫ x, ∫ g, (if R ≤ |x - μ + g| then (x - μ + g) ^ 2 else 0) ∂γ
        ∂(piNormSumKernel κ n y) := by
  intro γ μ
  have hmean : ∫ z, z ∂(piNormSumKernel κ n y ∗ γ) = μ := by
    rw [mean_piNormSumKernel_conv_gaussianReal κ t.toNNReal n hy hp_mem2]; simp [μ, hm₀_eq]
  have hprod_mem2 : MemLp (fun p : ℝ × ℝ ↦ (p.1 + p.2) - μ) 2 ((piNormSumKernel κ n y).prod γ) :=
    ((hp_mem2.comp_measurePreserving measurePreserving_fst).add
      ((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
        measurePreserving_snd)).sub (memLp_const _)
  let G : ℝ × ℝ → ℝ := fun p ↦ if R ≤ |p.1 - μ + p.2| then (p.1 - μ + p.2) ^ 2 else 0
  have hG_m : Measurable G := Measurable.ite (measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_fst.sub measurable_const).add measurable_snd)))
    (((measurable_fst.sub measurable_const).add measurable_snd).pow_const 2) measurable_const
  have hG_int : Integrable G ((piNormSumKernel κ n y).prod γ) := by
    refine hprod_mem2.integrable_sq.mono' hG_m.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [G]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sub_add_eq_add_sub]
    · rw [norm_zero]; exact sq_nonneg _
  have hm_set : MeasurableSet {x : ℝ | R ≤ |x - μ|} := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  rw [tailSecondMoment_def, hmean, ← integral_prod _ hG_int, ← integral_indicator hm_set,
    Measure.conv, integral_map (by fun_prop : Measurable fun x : ℝ × ℝ ↦ x.1 + x.2).aemeasurable
      ((by fun_prop : Measurable fun x : ℝ ↦ (x - μ) ^ 2).indicator hm_set).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only [G]; rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq, sub_add_eq_add_sub]

private lemma condTailSecondMoment_piNormSumKernel_conv_gaussianReal_eq
    {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ]
    (ν₀ : Measure 𝓨) [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) {t : ℝ}
    {n : ℕ} (hn : 1 ≤ n) (R : ℝ) (m₀ : 𝓨 → ℝ) (hm₀ : Measurable m₀)
    (hm₀_eq : ∀ y, m₀ y = ∫ x, x ∂(κ y))
    (P_prod : Measure (ℕ → (𝓨 × ℝ) × ℝ))
    (hP_prod : P_prod = Measure.infinitePi fun _ : ℕ ↦ (ν₀ ⊗ₘ κ).prod (gaussianReal 0 t.toNNReal))
    (Z : ℕ → (ℕ → (𝓨 × ℝ) × ℝ) → ℝ)
    (hZ_eq : ∀ k ω, Z k ω = (ω k).1.2 - m₀ (ω k).1.1 + (ω k).2)
    (hZ_m : ∀ k, Measurable (Z k)) (hZ_mem2 : ∀ k, MemLp (Z k) 2 P_prod) :
    ∫ y : Fin n → 𝓨, tailSecondMoment (piNormSumKernel κ n y ∗ gaussianReal 0 t.toNNReal) R
        ∂(Measure.pi fun _ : Fin n ↦ ν₀) =
      ∫ ω in {ω | R ≤ |normSum Z n ω|}, (normSum Z n ω) ^ 2 ∂P_prod := by
  set γ := gaussianReal 0 t.toNNReal
  have _ : IsProbabilityMeasure P_prod := by rw [hP_prod]; infer_instance
  set ν_n := Measure.pi fun _ : Fin n ↦ ν₀
  let proj_n : (ℕ → (𝓨 × ℝ) × ℝ) → (Fin n → (𝓨 × ℝ) × ℝ) := fun ω i ↦ ω i.1
  let e₁ := MeasurableEquiv.arrowProdEquivProdArrow (𝓨 × ℝ) ℝ (Fin n)
  let e₂ := (MeasurableEquiv.arrowProdEquivProdArrow 𝓨 ℝ (Fin n)).prodCongr
    (MeasurableEquiv.refl (Fin n → ℝ))
  let s : (Fin n → ℝ) → ℝ := fun x ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i
  let s_map : ((Fin n → 𝓨) × (Fin n → ℝ)) × (Fin n → ℝ) → ((Fin n → 𝓨) × ℝ) × ℝ :=
    Prod.map (Prod.map id s) s
  let Φ : (ℕ → (𝓨 × ℝ) × ℝ) → ((Fin n → 𝓨) × ℝ) × ℝ := s_map ∘ e₂ ∘ e₁ ∘ proj_n
  have hs_m : Measurable s := by fun_prop
  have hm_p : Measurable proj_n := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hm_s : Measurable s_map := (measurable_id.prodMap hs_m).prodMap hs_m
  have hΦ_m : Measurable Φ := hm_s.comp (e₂.measurable.comp (e₁.measurable.comp hm_p))
  have hmap_Φ : P_prod.map Φ = (ν_n ⊗ₘ piNormSumKernel κ n).prod γ := by
    have h0 : P_prod.map proj_n = Measure.pi fun _ : Fin n ↦ (ν₀ ⊗ₘ κ).prod γ := by
      rw [hP_prod, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
        Measure.infinitePi_eq_pi]
    have h2' : ((Measure.pi fun _ : Fin n ↦ ν₀ ⊗ₘ κ).prod (Measure.pi fun _ : Fin n ↦ γ)).map
        e₂ = (ν_n ⊗ₘ piFinKernel κ n).prod (Measure.pi fun _ : Fin n ↦ γ) := by
      have he₂ := (MeasurableEquiv.arrowProdEquivProdArrow 𝓨 ℝ (Fin n)).measurable
      rw [show (e₂ : _ → _) = Prod.map (MeasurableEquiv.arrowProdEquivProdArrow 𝓨 ℝ (Fin n)) id
          from rfl, ← Measure.map_prod_map _ _ he₂ measurable_id, Measure.map_id,
        pi_compProd_map_arrowProd ν₀ κ n]
    have h3 : ((ν_n ⊗ₘ piFinKernel κ n).prod (Measure.pi fun _ : Fin n ↦ γ)).map s_map =
        (ν_n ⊗ₘ piNormSumKernel κ n).prod γ := by
      rw [← Measure.map_prod_map _ _ (measurable_id.prodMap hs_m) hs_m,
        ← Measure.compProd_map hs_m, piNormSumKernel_def, normSum_gaussianReal_eq t.toNNReal hn]
    dsimp only [Φ]
    rw [← Measure.map_map hm_s (e₂.measurable.comp (e₁.measurable.comp hm_p)),
      ← Measure.map_map e₂.measurable (e₁.measurable.comp hm_p),
      ← Measure.map_map e₁.measurable hm_p, h0, pi_prod_map_arrowProd (ν₀ ⊗ₘ κ) γ, h2', h3]
  let μ_fin : (Fin n → 𝓨) → ℝ := fun y ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, m₀ (y i)
  let Ψ : ((Fin n → 𝓨) × ℝ) × ℝ → ℝ := fun p ↦ p.1.2 - μ_fin p.1.1 + p.2
  have hΨ_m : Measurable Ψ := by fun_prop
  have hΨΦ (ω : ℕ → (𝓨 × ℝ) × ℝ) : Ψ (Φ ω) = normSum Z n ω := by
    change s (fun i ↦ (ω i.1).1.2) - μ_fin (fun i ↦ (ω i.1).1.1) + s (fun i ↦ (ω i.1).2) =
      normSum Z n ω
    simp only [s, μ_fin, normSum_def]; rw [← Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω)]
    simp_rw [hZ_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  let F : ((Fin n → 𝓨) × ℝ) × ℝ → ℝ := fun p ↦ if R ≤ |Ψ p| then (Ψ p) ^ 2 else 0
  have hF_m : Measurable F := Measurable.ite (measurableSet_le measurable_const
    (continuous_abs.measurable.comp hΨ_m)) (hΨ_m.pow_const 2) measurable_const
  have hF_int : Integrable F ((ν_n ⊗ₘ piNormSumKernel κ n).prod γ) := by
    rw [← hmap_Φ]
    refine (integrable_map_measure hF_m.aestronglyMeasurable hΦ_m.aemeasurable).mpr
      ((memLp_normSum hZ_mem2 n).integrable_sq.mono' (hF_m.comp hΦ_m).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_))
    dsimp only [F, Function.comp_apply]; split_ifs
    · rw [hΨΦ ω, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · rw [norm_zero]; exact sq_nonneg _
  have hset_Z : MeasurableSet {ω : ℕ → (𝓨 × ℝ) × ℝ | R ≤ |normSum Z n ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_normSum hZ_m n))
  have hrhs_eq : (∫ ω in {ω | R ≤ |normSum Z n ω|}, (normSum Z n ω) ^ 2 ∂P_prod) =
      ∫ y : Fin n → 𝓨, ∫ x : ℝ, ∫ g : ℝ, F ((y, x), g) ∂γ ∂(piNormSumKernel κ n y) ∂ν_n := by
    rw [← integral_indicator hset_Z, show Set.indicator {ω | R ≤ |normSum Z n ω|}
        (fun ω ↦ (normSum Z n ω) ^ 2) = fun ω ↦ F (Φ ω) from funext fun ω ↦ by
      dsimp only [F]; rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq, hΨΦ ω],
      ← integral_map hΦ_m.aemeasurable hF_m.aestronglyMeasurable, hmap_Φ,
      integral_prod _ hF_int, Measure.integral_compProd hF_int.integral_prod_left]
  have hae_coord : ∀ᵐ y ∂ν_n, ∀ i : Fin n, MemLp id 2 (κ (y i)) := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).quasiMeasurePreserving.ae h2
  rw [integral_congr_ae (by
    filter_upwards [hae_coord, ae_memLp_id_two_piNormSumKernel κ h2 n] with y hy2 hy_mem2
    exact tailSecondMoment_piNormSumKernel_conv_gaussianReal κ t n hy2 hy_mem2 m₀ hm₀_eq R),
    ← hrhs_eq]

/-- Kernel-level uniform tail second-moment bound for `piNormSumKernel κ n y ∗ 𝒩(0, t)`
without requiring `StandardBorelSpace` or `Nonempty` on `𝓨`. -/
theorem exists_uniform_tailSecondMoment_piNormSumKernel_conv_gaussianReal
    {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ]
    (ν₀ : Measure 𝓨) [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y))
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀)
    {t : ℝ} (ht : 0 < t) :
    ∃ l : ℝ → ℝ, Tendsto l atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 ≤ R →
        (∫ y : Fin n → 𝓨, tailSecondMoment (piNormSumKernel κ n y ∗ gaussianReal 0 t.toNNReal) R
          ∂(Measure.pi fun _ : Fin n ↦ ν₀)) ≤ l R := by
  have _ := ht
  set γ := gaussianReal 0 t.toNNReal
  set μ₁ := (ν₀ ⊗ₘ κ).prod γ; set P_prod := Measure.infinitePi fun _ : ℕ ↦ μ₁
  set m₀ : 𝓨 → ℝ := fun y ↦ ∫ x, x ∂(κ y)
  let Z₀ : (𝓨 × ℝ) × ℝ → ℝ := fun q ↦ q.1.2 - m₀ q.1.1 + q.2
  let Z : ℕ → (ℕ → (𝓨 × ℝ) × ℝ) → ℝ := fun k ω ↦ Z₀ (ω k)
  have hm₀ : Measurable m₀ := measurable_condMean κ; have hZ₀_m : Measurable Z₀ := by fun_prop
  have hZ_m (k : ℕ) : Measurable (Z k) := hZ₀_m.comp (measurable_pi_apply k)
  have hZ_ind : iIndepFun Z P_prod := iIndepFun_infinitePi fun _ ↦ hZ₀_m
  have hZ_law (k : ℕ) : P_prod.map (Z k) = P_prod.map (Z 0) := by
    have hmap (j : ℕ) : P_prod.map (Z j) = μ₁.map Z₀ := by
      rw [show Z j = Z₀ ∘ fun ω ↦ ω j from rfl, ← Measure.map_map hZ₀_m (measurable_pi_apply j),
        (measurePreserving_eval_infinitePi (fun _ ↦ μ₁) j).map_eq]
    rw [hmap k, hmap 0]
  have hdiff_mem2 : MemLp (fun p : 𝓨 × ℝ ↦ p.2 - m₀ p.1) 2 (ν₀ ⊗ₘ κ) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    rw [Measure.integrable_compProd_iff (by fun_prop)]
    refine ⟨h2.mono fun y hy ↦ by simpa using (hy.sub (memLp_const (m₀ y))).integrable_sq, ?_⟩
    simpa [Real.norm_eq_abs, abs_sq, variance_eq_integral measurable_id.aemeasurable] using
      hvar_int
  have hZ_mem2 (k : ℕ) : MemLp (Z k) 2 P_prod :=
    ((hdiff_mem2.comp_measurePreserving measurePreserving_fst).add
      ((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
        measurePreserving_snd)).comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ ↦ μ₁) k)
  have hZ0_mean : ∫ ω, Z 0 ω ∂P_prod = 0 := by
    have hdiff_mean : ∫ p : 𝓨 × ℝ, (p.2 - m₀ p.1) ∂(ν₀ ⊗ₘ κ) = 0 := by
      rw [Measure.integral_compProd (hdiff_mem2.integrable one_le_two)]
      refine integral_eq_zero_of_ae (h2.mono fun y hy ↦ ?_)
      change ∫ x, (x - m₀ y) ∂(κ y) = 0
      rw [integral_sub (show Integrable (fun x : ℝ ↦ x) (κ y) from hy.integrable one_le_two)
        (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    have h1 := hdiff_mem2.integrable one_le_two
    have h2' : Integrable (fun x : ℝ ↦ x) γ :=
      (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
    change ∫ ω, Z₀ (ω 0) ∂P_prod = 0
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hZ₀_m.aestronglyMeasurable,
      (measurePreserving_eval_infinitePi (fun _ ↦ μ₁) 0).map_eq,
      integral_add (h1.comp_fst γ) (h2'.comp_snd (ν₀ ⊗ₘ κ)),
      integral_prod_fst_prob h1, integral_prod_snd_prob h2', hdiff_mean,
      integral_id_gaussianReal, add_zero]
  have hZ_mean (k : ℕ) : ∫ ω, Z k ω ∂P_prod = 0 := by
    have h (j : ℕ) : ∫ ω, Z j ω ∂P_prod = ∫ x, x ∂(P_prod.map (Z j)) :=
      (integral_map (hZ_m j).aemeasurable aestronglyMeasurable_id (f := fun x : ℝ ↦ x)).symm
    rw [h k, hZ_law k, ← h 0, hZ0_mean]
  have hZ_sq_eq (k : ℕ) : ∫ ω, (Z k ω) ^ 2 ∂P_prod = ∫ ω, (Z 0 ω) ^ 2 ∂P_prod := by
    have h (j : ℕ) : ∫ ω, (Z j ω) ^ 2 ∂P_prod = ∫ x : ℝ, x ^ 2 ∂(P_prod.map (Z j)) :=
      (integral_map (hZ_m j).aemeasurable (by fun_prop) (f := fun x : ℝ ↦ x ^ 2)).symm
    rw [h k, hZ_law k, ← h 0]
  set σ₂ : ℝ := ∫ ω, (Z 0 ω) ^ 2 ∂P_prod
  let M : ℝ → ℝ := fun R ↦ Real.sqrt (Real.sqrt (Real.sqrt R))
  let l : ℝ → ℝ := fun R ↦ if R < 1 then σ₂ else
    96 / Real.sqrt R + 2 * σ₂ / R + 2 * tailSecondMoment (P_prod.map (Z 0)) (M R)
  refine ⟨l, ?_, fun n hn R _ ↦ ?_⟩
  · have hM_top : Tendsto M atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)
    have hZ_map_mem2 : MemLp id 2 (P_prod.map (Z 0)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id (hZ_m 0).aemeasurable).mpr (hZ_mem2 0)
    have hsum : Tendsto (fun R : ℝ ↦ 96 / Real.sqrt R + 2 * σ₂ / R +
        2 * tailSecondMoment (P_prod.map (Z 0)) (M R)) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (96 : ℝ))).div_atTop Real.tendsto_sqrt_atTop).add
        ((tendsto_const_nhds (x := 2 * σ₂)).div_atTop tendsto_id)).add
        (((tendsto_tailSecondMoment_atTop_zero hZ_map_mem2).comp hM_top).const_mul 2)
    refine hsum.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; simp [l, not_lt.mpr hR])
  · rw [condTailSecondMoment_piNormSumKernel_conv_gaussianReal_eq κ ν₀ h2 hn R m₀ hm₀
      (fun _ ↦ rfl) P_prod rfl Z (fun _ _ ↦ rfl) hZ_m hZ_mem2]
    change ∫ ω in {ω | R ≤ |normSum Z n ω|}, (normSum Z n ω) ^ 2 ∂P_prod ≤ l R
    by_cases hR : R < 1
    · simp only [l, hR, ↓reduceIte]
      exact (setIntegral_le_integral (memLp_normSum hZ_mem2 n).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq
        (integral_normSum_sq_eq hZ_ind hZ_mem2 hZ_mean hZ_sq_eq hn)
    · have hR_ge : 1 ≤ R := not_lt.mp hR; have hR_pos : 0 < R := by linarith
      simp only [l, hR, ↓reduceIte]
      have hM4 : (M R) ^ 4 = Real.sqrt R := by
        dsimp only [M]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
      have h96 : 96 * (M R) ^ 4 / R = 96 / Real.sqrt R := by
        calc 96 * (M R) ^ 4 / R = 96 * Real.sqrt R / (Real.sqrt R * Real.sqrt R) := by
              rw [hM4, Real.mul_self_sqrt hR_pos.le]
          _ = 96 / Real.sqrt R := by field_simp [(Real.sqrt_pos.mpr hR_pos).ne']
      rw [← h96]
      exact tail_sq_le_of_fourth_moment hZ_m hZ_ind hZ_law hZ_mem2 hZ_mean hZ_sq_eq hn
        (Real.sqrt_nonneg _) hR_ge

/-- Section 4, Eqs. (4.15)–(4.17): uniform tail second-moment bound for Gaussian-smoothed
normalized sums `normSum ξ n + G`. -/
theorem exists_uniform_tailSecondMoment_normSum_add_gaussianReal
    {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} {η : ℕ → Ω → 𝓨} {G : Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ i, Measurable (η i)) (hG : Measurable G)
    (hind : iIndepFun (fun i ω ↦ (η i ω, ξ i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (η i ω, ξ i ω)) = P.map (fun ω ↦ (η 0 ω, ξ 0 ω)))
    (hG_indep : IndepFun G (fun ω ↦ (fun i ↦ ξ i ω, fun i ↦ η i ω)) P)
    (h2 : ∀ᵐ y ∂(P.map (η 0)), MemLp id 2 (condDistrib (ξ 0) (η 0) P y))
    (hvar_int : Integrable (fun y ↦ Var[id; condDistrib (ξ 0) (η 0) P y]) (P.map (η 0)))
    {t : ℝ} (ht : 0 < t) (hG_law : P.map G = gaussianReal 0 t.toNNReal) :
    ∃ l : ℝ → ℝ, Tendsto l atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 ≤ R →
        condTailSecondMomentRV (fun ω ↦ normSum ξ n ω + G ω) (covarVec η n) P R ≤ l R := by
  have _ : IsProbabilityMeasure (P.map (η 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hη 0).aemeasurable).mpr inferInstance
  obtain ⟨l, hl_lim, hbd⟩ := exists_uniform_tailSecondMoment_piNormSumKernel_conv_gaussianReal
    (condDistrib (ξ 0) (η 0) P) (P.map (η 0)) h2 hvar_int ht
  refine ⟨l, hl_lim, fun n hn R hR ↦ ?_⟩
  have hae_add := condDistrib_add_gaussianReal_ae (measurable_normSum hξ n)
    (measurable_covarVec hη n) hG (indepFun_gaussian_normSum_covarVec hG_indep n) hG_law
  have hae_ns := condDistrib_normSum_ae hξ hη hind hident n
  rw [map_covarVec_eq_pi_of_pairs hξ hη hind hident n] at hae_add hae_ns
  rw [condTailSecondMomentRV_def, condTailSecondMoment_def,
    map_covarVec_eq_pi_of_pairs hξ hη hind hident n, integral_congr_ae (by
      filter_upwards [hae_add, hae_ns] with y hy_add hy_ns
      rw [hy_add, hy_ns])]
  exact hbd n hn R hR

end UniformTailSecondMoment

end Papers.arxiv_2608_30579
