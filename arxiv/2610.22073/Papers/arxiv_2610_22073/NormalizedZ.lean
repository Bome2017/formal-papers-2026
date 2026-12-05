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

public import Papers.arxiv_2610_22073.CouplingLemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance-Normalized Sequence `V_j` and Approximation Remainder `A_n` (Section 3)

Formalizes the variance-normalization and Rademacher remainder estimates of Section 3 of
`arXiv:2610.22073`:

- `normZ`, `measurable_normZ`, `normZ_of_lt_four`, `iIndepFun_normZ`, `normZ_integral_eq_zero`,
  `normZ_integral_sq`, `normZ_memLp_six`, `normZ_sixth_moment_sum_le`:
  the normalized independent sequence `V_j = (σ / ‖Z_j‖₂) Z_j` for `j ≥ 4` (`0` for `j < 4`),
  with variance `σ²` and linear sixth-moment growth `∑_{j=4}^n E[V_j⁶] ≤ C n` (lines 563–574).
- `approxRem`, `approxRem_tail_bound`:
  the Rademacher approximation remainder `A_n = ∑_{j=1}^n (Z_j - V_j)` and its Hoeffding tail
  bound `μ(|A_n| > √n b_n / 2) ≤ C / n²` (lines 585–605).

## Main declarations

- `Papers.«arxiv-2610.22073».normZ`
- `Papers.«arxiv-2610.22073».measurable_normZ`
- `Papers.«arxiv-2610.22073».normZ_of_lt_four`
- `Papers.«arxiv-2610.22073».iIndepFun_normZ`
- `Papers.«arxiv-2610.22073».normZ_integral_eq_zero`
- `Papers.«arxiv-2610.22073».normZ_integral_sq`
- `Papers.«arxiv-2610.22073».normZ_memLp_six`
- `Papers.«arxiv-2610.22073».normZ_sixth_moment_sum_le`
- `Papers.«arxiv-2610.22073».approxRem`
- `Papers.«arxiv-2610.22073».approxRem_tail_bound`

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 3, lines 563–574: `normZ`, `normZ_sixth_moment_sum_le`.
- Section 3, lines 585–605, equations `\eqref{eq: last rad trick}` and `\eqref{eq: Z and V}`:
  `approxRem`, `approxRem_tail_bound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_22073

universe u

/-! ### 1. Variance-Normalized Sequence `V_j` and Sixth-Moment Bound -/

section NormalizedZ

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- Variance-normalized independent sequence `V_j := (σ / ‖Z_j‖₂) Z_j` for `j ≥ 4`, and `0` for
`j < 4` (Section 3, line 565). -/
noncomputable def normZ (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (μ : Measure X)
    (j : ℕ) (x : X) : ℝ :=
  if 4 ≤ j then
    (sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) * indepZ fam T j x
  else 0

lemma measurable_normZ (fam : KosloffVolnyRademacherFamily T μ) (hT : Measurable T) (j : ℕ) :
    Measurable (normZ fam T μ j) := by
  unfold normZ
  split_ifs
  · exact (measurable_indepZ fam hT j).const_mul _
  · exact measurable_const

lemma normZ_of_lt_four (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (μ : Measure X)
    {j : ℕ} (hj : j < 4) (x : X) :
    normZ fam T μ j x = 0 := by
  simp [normZ, not_le.mpr hj]

lemma iIndepFun_normZ [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : Measurable T) :
    iIndepFun (normZ fam T μ) μ := by
  let g : ℕ → ℝ → ℝ := fun j r ↦
    if 4 ≤ j then (sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) * r else 0
  have hg : ∀ j, Measurable (g j) := by
    intro j; dsimp [g]; split_ifs
    · exact measurable_const_mul _
    · exact measurable_const
  have hcomp : normZ fam T μ = fun j x ↦ g j (indepZ fam T j x) := by
    ext j x; simp [normZ, g]
  rw [hcomp]
  exact (iIndepFun_indepZ fam hT).comp g hg

lemma normZ_integral_eq_zero [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) (j : ℕ) :
    ∫ x, normZ fam T μ j x ∂μ = 0 := by
  unfold normZ
  split_ifs
  · rw [integral_const_mul]
    obtain ⟨s, w, hs_bnd, _, hZ_eq, _⟩ := indepZ_eq_rademacher_finset fam T j
    simp_rw [hZ_eq]
    have hsum : ∀ t : Finset (Σ _ : ℕ, ℕ),
        Integrable (fun x ↦ ∑ p ∈ t, w p * fam.hBar p.1 (T^[p.2] x)) μ ∧
        ∫ x, ∑ p ∈ t, w p * fam.hBar p.1 (T^[p.2] x) ∂μ = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        exact ⟨integrable_zero _ _ _, by simp⟩
      | insert a t ha ih =>
        have ha_rad := fam.isRademacher_shift hT a.1 a.2
        have ha_int : Integrable (fun x ↦ w a * fam.hBar a.1 (T^[a.2] x)) μ :=
          ha_rad.integrable.const_mul _
        obtain ⟨ht_int, ht_zero⟩ := ih
        simp_rw [Finset.sum_insert ha]
        refine ⟨ha_int.add ht_int, ?_⟩
        rw [integral_add ha_int ht_int, integral_const_mul, ha_rad.integral_eq_zero,
          mul_zero, zero_add, ht_zero]
    rw [(hsum s).2, mul_zero]
  · simp

lemma normZ_integral_sq [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {j : ℕ} (hj : 4 ≤ j) :
    ∫ x, (normZ fam T μ j x) ^ 2 ∂μ = sigmaSq := by
  simp only [normZ, hj, ite_true]
  have hpos := integral_sq_indepZ_pos fam hT hj
  have hmul : ∀ x, ((sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) *
      indepZ fam T j x) ^ 2 =
      (sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 2 *
        (indepZ fam T j x) ^ 2 := fun x ↦ by ring
  simp_rw [hmul, integral_const_mul]
  rw [div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne', sigma_sq]

lemma normZ_memLp_six [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) (j : ℕ) :
    MemLp (normZ fam T μ j) 6 μ := by
  obtain ⟨s, w, _, _, hZ_eq, _⟩ := indepZ_eq_rademacher_finset fam T j
  have hZ_lp : MemLp (indepZ fam T j) 6 μ := by
    have heq : indepZ fam T j = fun x ↦ ∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x) :=
      funext hZ_eq
    rw [heq]
    have hsum : ∀ t : Finset (Σ _ : ℕ, ℕ),
        MemLp (fun x ↦ ∑ p ∈ t, w p * fam.hBar p.1 (T^[p.2] x)) 6 μ := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simp
      | insert a t ha ih =>
        have ha_lp : MemLp (fun x ↦ w a * fam.hBar a.1 (T^[a.2] x)) 6 μ :=
          (fam.isRademacher_shift hT a.1 a.2).memLp.const_mul _
        simp_rw [Finset.sum_insert ha]
        exact ha_lp.add ih
    exact hsum s
  unfold normZ
  split_ifs
  · exact hZ_lp.const_mul _
  · exact memLp_const 0

/-- Linear growth of the sixth-moment partial sums of `V_j` (Section 3, lines 569–574):
there exists `C > 0` such that `∑_{j=4}^n E[V_j⁶] ≤ C n` for all `n ≥ 4`. -/
theorem normZ_sixth_moment_sum_le [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      ∑ j ∈ Finset.Icc 4 n, ∫ x, (normZ fam T μ j x) ^ 6 ∂μ ≤ C * (n : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := bddAbove_sixth_moment_indepZ fam hT
  have hev_var : ∀ᶠ j : ℕ in atTop, sigmaSq / 2 ≤ ∫ x, (indepZ fam T j x) ^ 2 ∂μ :=
    (tendsto_integral_sq_indepZ fam hT).eventually
      (eventually_ge_nhds (by linarith [sigmaSq_pos]))
  rw [eventually_atTop] at hev_var
  rcases hev_var with ⟨N, hN⟩
  let S_init := (Finset.Icc 4 (max N 4)).image (fun j ↦ ∫ x, (indepZ fam T j x) ^ 2 ∂μ)
  have hS_ne : S_init.Nonempty := by
    refine ⟨∫ x, (indepZ fam T 4 x) ^ 2 ∂μ, Finset.mem_image.mpr ⟨4, ?_, rfl⟩⟩
    exact Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 4⟩
  let v₀ : ℝ := S_init.min' hS_ne
  have hv₀_pos : 0 < v₀ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact integral_sq_indepZ_pos fam hT (Finset.mem_Icc.mp hj).1
  let c₀ : ℝ := min (sigmaSq / 2) v₀
  have hc₀_pos : 0 < c₀ := lt_min (by linarith [sigmaSq_pos]) hv₀_pos
  have hvar_lower : ∀ j : ℕ, 4 ≤ j → c₀ ≤ ∫ x, (indepZ fam T j x) ^ 2 ∂μ := by
    intro j hj
    by_cases hjN : N ≤ j
    · exact (min_le_left _ _).trans (hN j hjN)
    · have hj_mem : ∫ x, (indepZ fam T j x) ^ 2 ∂μ ∈ S_init :=
        Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, by omega⟩, rfl⟩
      exact (min_le_right _ _).trans (Finset.min'_le _ _ hj_mem)
  refine ⟨(sigma ^ 6 / c₀ ^ 3) * (C₁ * sigma ^ 6), by positivity [sigma_pos], fun n hn ↦ ?_⟩
  have hterm : ∀ j ∈ Finset.Icc 4 n,
      ∫ x, (normZ fam T μ j x) ^ 6 ∂μ ≤ (sigma ^ 6 / c₀ ^ 3) * (C₁ * sigma ^ 6) := by
    intro j hj
    have hj4 : 4 ≤ j := (Finset.mem_Icc.mp hj).1
    simp only [normZ, hj4, ite_true]
    have hpow6 : ∀ x, ((sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) *
        indepZ fam T j x) ^ 6 =
        (sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 6 *
          (indepZ fam T j x) ^ 6 := fun x ↦ by ring
    simp_rw [hpow6, integral_const_mul]
    have hv_ge : c₀ ≤ ∫ y, (indepZ fam T j y) ^ 2 ∂μ := hvar_lower j hj4
    have hv_pos : 0 < ∫ y, (indepZ fam T j y) ^ 2 ∂μ := lt_of_lt_of_le hc₀_pos hv_ge
    have hsqrt6 : (Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 6 =
        (∫ y, (indepZ fam T j y) ^ 2 ∂μ) ^ 3 := by
      calc (Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 6
          = ((Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 2) ^ 3 := by ring
        _ = (∫ y, (indepZ fam T j y) ^ 2 ∂μ) ^ 3 := by rw [Real.sq_sqrt hv_pos.le]
    have hcoeff_le : (sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 6 ≤
        sigma ^ 6 / c₀ ^ 3 := by
      rw [div_pow, hsqrt6]
      exact div_le_div_of_nonneg_left (by positivity [sigma_pos]) (by positivity)
        (pow_le_pow_left₀ hc₀_pos.le hv_ge 3)
    have hint_nn : 0 ≤ ∫ x, (indepZ fam T j x) ^ 6 ∂μ :=
      integral_nonneg fun x ↦ by positivity
    calc (sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 6 *
            ∫ x, (indepZ fam T j x) ^ 6 ∂μ
        ≤ (sigma ^ 6 / c₀ ^ 3) * ∫ x, (indepZ fam T j x) ^ 6 ∂μ :=
          mul_le_mul_of_nonneg_right hcoeff_le hint_nn
      _ ≤ (sigma ^ 6 / c₀ ^ 3) * (C₁ * sigma ^ 6) :=
          mul_le_mul_of_nonneg_left (hC₁ j) (by positivity [sigma_pos])
  calc ∑ j ∈ Finset.Icc 4 n, ∫ x, (normZ fam T μ j x) ^ 6 ∂μ
      ≤ ∑ _j ∈ Finset.Icc 4 n, ((sigma ^ 6 / c₀ ^ 3) * (C₁ * sigma ^ 6)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 4 n).card : ℝ) * ((sigma ^ 6 / c₀ ^ 3) * (C₁ * sigma ^ 6)) := by
        simp
    _ ≤ (n : ℝ) * ((sigma ^ 6 / c₀ ^ 3) * (C₁ * sigma ^ 6)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity [sigma_pos])
        have hcard : (Finset.Icc 4 n).card ≤ n := by rw [Nat.card_Icc]; omega
        exact_mod_cast hcard
    _ = ((sigma ^ 6 / c₀ ^ 3) * (C₁ * sigma ^ 6)) * (n : ℝ) := by ring

end NormalizedZ

/-! ### 2. Approximation Remainder `A_n = ∑_{j=1}^n (Z_j - V_j)` and Tail Bound -/

section ApproxRemainder

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- Approximation remainder `A_n := ∑_{j=1}^n Z_j - ∑_{j=1}^n V_j` (Section 3, line 587). -/
noncomputable def approxRem (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (μ : Measure X)
    (n : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x - ∑ j ∈ Finset.Icc 1 n, normZ fam T μ j x

private noncomputable def diffCoeff (fam : KosloffVolnyRademacherFamily T μ) (T : X → X)
    (μ : Measure X) (j : ℕ) : ℝ :=
  if 4 ≤ j then 1 - sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ) else 1

private lemma indepZ_sub_normZ_eq_diffCoeff (fam : KosloffVolnyRademacherFamily T μ)
    (T : X → X) (μ : Measure X) (j : ℕ) (x : X) :
    indepZ fam T j x - normZ fam T μ j x = diffCoeff fam T μ j * indepZ fam T j x := by
  unfold normZ diffCoeff
  split_ifs <;> ring

private lemma approxRem_eq_rademacher_finset [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ (s : Finset (Σ _ : ℕ, ℕ)) (w : (Σ _ : ℕ, ℕ) → ℝ),
      (∀ p ∈ s, p.2 ≤ 2 * dSeq p.1 + pSeq p.1) ∧
      (∑ p ∈ s, w p ^ 2 =
        ∑ j ∈ Finset.Icc 1 3, ∫ y, (indepZ fam T j y) ^ 2 ∂μ +
          ∑ j ∈ Finset.Icc 4 n,
            (Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ) - sigma) ^ 2) ∧
      (∀ x, approxRem fam T μ n x = ∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) := by
  let sCell : ℕ → Finset (ℕ × Bool) := fun j ↦ (kWindow j) ×ˢ (Finset.univ : Finset Bool)
  let φ : (Σ _ : ℕ, ℕ × Bool) → Σ _ : ℕ, ℕ :=
    fun q ↦ ⟨q.2.1, if q.2.2 then q.1 + dSeq q.2.1 else q.1⟩
  let dom : Finset (Σ _ : ℕ, ℕ × Bool) := (Finset.Icc 1 n).sigma sCell
  have hφ_inj : Set.InjOn φ dom := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, dom, Finset.mem_sigma, sCell, Finset.mem_product, kWindow_def,
      Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
    have hk_eq : q₁.2.1 = q₂.2.1 := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.1) heq
    have ht_eq : (if q₁.2.2 then q₁.1 + dSeq q₁.2.1 else q₁.1) =
        (if q₂.2.2 then q₂.1 + dSeq q₂.2.1 else q₂.1) := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2) heq
    have hd_pos : 0 < dSeq q₁.2.1 := dSeq_pos q₁.2.1
    rcases q₁ with ⟨j₁, k₁, b₁⟩; rcases q₂ with ⟨j₂, k₂, b₂⟩
    dsimp only at hk_eq ht_eq; subst hk_eq
    cases b₁ <;> cases b₂ <;> simp only [ite_true, Bool.false_eq_true, ite_false] at ht_eq
    · subst ht_eq; rfl
    · dsimp only at hq₁ hq₂ hd_pos; omega
    · dsimp only at hq₁ hq₂ hd_pos; omega
    · have hj_eq : j₁ = j₂ := by omega
      subst hj_eq; rfl
  let wCell : (Σ _ : ℕ, ℕ × Bool) → ℝ :=
    fun q ↦ diffCoeff fam T μ q.1 * (if q.2.2 then -aSeq q.2.1 else aSeq q.2.1)
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun p ↦ ∑ q ∈ dom.filter (fun q ↦ φ q = p), wCell q
  have hfilt : ∀ q ∈ dom, dom.filter (fun q' ↦ φ q' = φ q) = {q} := by
    intro q hq; ext q'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h ↦ hφ_inj (Finset.mem_coe.mpr h.1) (Finset.mem_coe.mpr hq) h.2, ?_⟩
    rintro rfl; exact ⟨hq, rfl⟩
  refine ⟨dom.image φ, w, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [dom, Finset.mem_sigma, sCell, Finset.mem_product, kWindow_def, Finset.mem_filter,
      Finset.mem_Icc] at hq
    have hp_pos : 0 < pSeq q.2.1 := pSeq_pos hq.2.1.1.1
    dsimp [φ]; split_ifs <;> omega
  · have hsum_w2 : ∑ p ∈ dom.image φ, w p ^ 2 = ∑ q ∈ dom, wCell q ^ 2 := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun q hq ↦ by simp [w, hfilt q hq]
    rw [hsum_w2]
    have hsigma : ∑ q ∈ dom, wCell q ^ 2 =
        ∑ j ∈ Finset.Icc 1 n, diffCoeff fam T μ j ^ 2 *
          (∫ y, (indepZ fam T j y) ^ 2 ∂μ) := by
      dsimp [dom]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [indepZ_integral_sq fam hT j]
      dsimp [sCell, wCell]
      rw [Finset.sum_product]
      have hinner : ∀ k ∈ kWindow j,
          ∑ b : Bool,
            (diffCoeff fam T μ j * (if b then -aSeq k else aSeq k)) ^ 2 =
          diffCoeff fam T μ j ^ 2 * (2 * aSeq k ^ 2) := by
        intro k _
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        ring
      calc ∑ k ∈ kWindow j, ∑ b : Bool,
              (diffCoeff fam T μ j * (if b then -aSeq k else aSeq k)) ^ 2
          = ∑ k ∈ kWindow j, diffCoeff fam T μ j ^ 2 * (2 * aSeq k ^ 2) :=
              Finset.sum_congr rfl hinner
        _ = diffCoeff fam T μ j ^ 2 * (2 * ∑ k ∈ kWindow j, aSeq k ^ 2) := by
              simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
    rw [hsigma]
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 n) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj4 : ¬ 4 ≤ j := by have := (Finset.mem_Icc.mp hj).2; omega
      simp [diffCoeff, hj4]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj4 : 4 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpos := integral_sq_indepZ_pos fam hT hj4
      simp only [diffCoeff, hj4, ite_true]
      calc (1 - sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 2 *
              ∫ y, (indepZ fam T j y) ^ 2 ∂μ
          = (1 - sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 2 *
              (Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) ^ 2 := by
            rw [Real.sq_sqrt hpos.le]
        _ = (Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ) - sigma) ^ 2 := by
            field_simp [hpos.ne']
  · intro x
    dsimp [approxRem]
    rw [← Finset.sum_sub_distrib]
    simp_rw [indepZ_sub_normZ_eq_diffCoeff]
    have hsum_w : ∑ p ∈ dom.image φ, w p * fam.hBar p.1 (T^[p.2] x) =
        ∑ q ∈ dom, wCell q * fam.hBar (φ q).1 (T^[(φ q).2] x) := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun q hq ↦ by simp [w, hfilt q hq]
    rw [hsum_w]
    dsimp [dom]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [indepZ_eq_sum_aSeq fam T j x, Finset.mul_sum]
    dsimp [sCell, wCell, φ]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [Finset.sum_pair (by decide)]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

private lemma log2_le_self {x : ℝ} (hx : 0 ≤ x) : log2 x ≤ x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [log2_def]
  · have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hx_pos)
    have h2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx_pos.ne' two_ne_zero
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have h4 : Real.log x ≤ Real.log 2 * x := by
      have : (2 / 3 : ℝ) * x ≤ Real.log 2 * x :=
        mul_le_mul_of_nonneg_right two_thirds_lt_log_two.le hx_pos.le
      linarith
    rw [log2_def]
    exact (div_le_iff₀ log_two_pos).mpr (by linarith)

/-- **Tail bound for `A_n = ∑_{j=1}^n (Z_j - V_j)`** (Section 3, equations
`\eqref{eq: last rad trick}` and `\eqref{eq: Z and V}`, lines 591–604): for every sequence `b_n`
with `b_n > 0` eventually and `b_n √(log₂ log₂ n) → ∞`, there exist `C > 0` and `N ∈ ℕ` such that
for all `n > N`, `μ(|A_n| > √n · b_n / 2) ≤ C / n²`. -/
theorem approxRem_tail_bound [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {b : ℕ → ℝ} (hb_pos : ∀ᶠ n : ℕ in atTop, 0 < b n)
    (hb_scale : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n))) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N < n →
      μ {x | Real.sqrt n * b n / 2 < |approxRem fam T μ n x|} ≤
        ENNReal.ofReal (C / (n : ℝ) ^ 2) := by
  obtain ⟨C₂, N₂_var, hC₂_pos, hC₂⟩ := sum_norm_indepZ_sub_sigma_sq_le fam hT
  let C_init : ℝ := ∑ j ∈ Finset.Icc 1 3, ∫ y, (indepZ fam T j y) ^ 2 ∂μ
  have hC_init_nn : 0 ≤ C_init :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun y ↦ sq_nonneg _
  let C_tot : ℝ := 4 * C_init + C₂
  have hC_tot_pos : 0 < C_tot := by linarith
  have hsq_lim : Tendsto (fun n : ℕ ↦ b n ^ 2 * log2 (log2 n)) atTop atTop := by
    rw [tendsto_atTop] at hb_scale ⊢
    intro B
    have hB' := hb_scale (max (Real.sqrt (max B 0)) 1)
    rw [eventually_atTop] at hB'
    rcases hB' with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨max N 16, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    have h1 := hN n hnN
    have hpos1 : 0 ≤ max (Real.sqrt (max B 0)) 1 := by positivity
    have hmul : (max (Real.sqrt (max B 0)) 1) ^ 2 ≤
        (b n * Real.sqrt (log2 (log2 n))) ^ 2 := by nlinarith
    have hsq_id : (b n * Real.sqrt (log2 (log2 n))) ^ 2 = b n ^ 2 * log2 (log2 n) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hmax_ge : B ≤ (max (Real.sqrt (max B 0)) 1) ^ 2 := by
      calc B ≤ max B 0 := le_max_left B 0
        _ = (Real.sqrt (max B 0)) ^ 2 := (Real.sq_sqrt (le_max_right B 0)).symm
        _ ≤ (max (Real.sqrt (max B 0)) 1) ^ 2 := by
            have := le_max_left (Real.sqrt (max B 0)) 1
            nlinarith [Real.sqrt_nonneg (max B 0)]
    linarith
  have hev_large : ∀ᶠ n : ℕ in atTop, 16 * C_tot * Real.log 2 ≤ b n ^ 2 * log2 (log2 n) :=
    hsq_lim.eventually (eventually_ge_atTop (16 * C_tot * Real.log 2))
  rw [eventually_atTop] at hb_pos hev_large
  rcases hb_pos with ⟨N₁, hN₁⟩
  rcases hev_large with ⟨N₂, hN₂⟩
  refine ⟨2, by norm_num, max (max (max N₁ N₂) N₂_var) 16, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn.le
  have hn2 : N₂ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _) |>.trans hn.le
  have hn2v : N₂_var ≤ n := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hn.le
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn.le
  have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
  obtain ⟨s, w, hs_bnd, hw_sq, hA_eq⟩ := approxRem_eq_rademacher_finset fam hT (by omega : 3 ≤ n)
  have hS_bound : ∑ p ∈ s, w p ^ 2 ≤ C_tot * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    rw [hw_sq]
    have hprod_le : log2 n * log2 (log2 n) ≤ 4 * (n : ℝ) := by
      have hs_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hs_one : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
      have hlog_sq : log2 n = 2 * log2 (Real.sqrt (n : ℝ)) := by
        have hsq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        calc log2 n = log2 (Real.sqrt (n : ℝ) ^ 2) := by rw [← hsq]
          _ = 2 * log2 (Real.sqrt (n : ℝ)) := by
              rw [log2_def, log2_def, Real.log_pow]; push_cast; ring
      have hlog_sqrt_le : log2 (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := log2_le_self hs_nn
      have hlog_sqrt_nn : 0 ≤ log2 (Real.sqrt (n : ℝ)) := log2_nonneg hs_one
      have hloglog_le : log2 (log2 n) ≤ log2 n := log2_le_self (by linarith)
      calc log2 n * log2 (log2 n)
          ≤ log2 n * log2 n := mul_le_mul_of_nonneg_left hloglog_le (by linarith)
        _ = 4 * (log2 (Real.sqrt (n : ℝ))) ^ 2 := by rw [hlog_sq]; ring
        _ ≤ 4 * (Real.sqrt (n : ℝ)) ^ 2 := by gcongr
        _ = 4 * (n : ℝ) := by rw [Real.sq_sqrt (by linarith)]
    have hinit_le : C_init ≤ 4 * C_init * (n : ℝ) / (log2 n * log2 (log2 n)) := by
      rw [le_div_iff₀ (by positivity)]
      calc C_init * (log2 n * log2 (log2 n))
          ≤ C_init * (4 * (n : ℝ)) := mul_le_mul_of_nonneg_left hprod_le hC_init_nn
        _ = 4 * C_init * (n : ℝ) := by ring
    have htail_le := hC₂ n hn2v
    calc C_init + ∑ j ∈ Finset.Icc 4 n,
            (Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ) - sigma) ^ 2
        ≤ 4 * C_init * (n : ℝ) / (log2 n * log2 (log2 n)) +
            C₂ * (n : ℝ) / (log2 n * log2 (log2 n)) := add_le_add hinit_le htail_le
      _ = C_tot * (n : ℝ) / (log2 n * log2 (log2 n)) := by dsimp [C_tot]; ring
  have hS_pos : 0 < C_tot * (n : ℝ) / (log2 n * log2 (log2 n)) := by positivity
  have htail := rademacher_finset_tail fam hT s hs_bnd w
    (by positivity [hN₁ n hn1] : 0 < Real.sqrt n * b n / 2)
  have hset : {x | Real.sqrt n * b n / 2 < |approxRem fam T μ n x|} =
      {x | Real.sqrt n * b n / 2 < |∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)|} := by
    ext x; simp [hA_eq x]
  rw [hset]
  rcases (Finset.sum_nonneg fun p (_ : p ∈ s) ↦ sq_nonneg (w p)).eq_or_lt with h0 | hpos_sum
  · have hw0 : ∀ p ∈ s, w p = 0 := fun p hp ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg (w q)).mp h0.symm p hp)
    have hzero_sum : ∀ x, ∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x) = 0 := fun x ↦
      Finset.sum_eq_zero fun p hp ↦ by simp [hw0 p hp]
    have hemp : {x | Real.sqrt n * b n / 2 < |∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)|} = ∅ := by
      ext x
      have hb_pos_n : 0 < Real.sqrt n * b n / 2 := by positivity [hN₁ n hn1]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero_sum x,
        abs_zero]
      exact hb_pos_n.le
    rw [hemp, measure_empty]
    exact bot_le
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp_mono : Real.exp (-(Real.sqrt n * b n / 2) ^ 2 / (2 * ∑ p ∈ s, w p ^ 2)) ≤
      Real.exp (-(Real.sqrt n * b n / 2) ^ 2 /
        (2 * (C_tot * (n : ℝ) / (log2 n * log2 (log2 n))))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hS_bound (by norm_num))
  have hexp_arg : (Real.sqrt n * b n / 2) ^ 2 /
      (2 * (C_tot * (n : ℝ) / (log2 n * log2 (log2 n)))) =
      (b n ^ 2 * log2 (log2 n)) / (8 * C_tot) * log2 n := by
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
    calc (Real.sqrt n * b n / 2) ^ 2 /
            (2 * (C_tot * (n : ℝ) / (log2 n * log2 (log2 n))))
        = (Real.sqrt n ^ 2 * b n ^ 2 / 4) /
            (2 * (C_tot * (n : ℝ) / (log2 n * log2 (log2 n)))) := by ring
      _ = ((n : ℝ) * b n ^ 2 / 4) /
            (2 * (C_tot * (n : ℝ) / (log2 n * log2 (log2 n)))) := by rw [hsq]
      _ = (b n ^ 2 * log2 (log2 n)) / (8 * C_tot) * log2 n := by
            field_simp [hC_tot_pos.ne', (by linarith : (n : ℝ) ≠ 0),
              (by linarith : log2 n ≠ 0), (by linarith : log2 (log2 n) ≠ 0)]
            ring
  have hlog_ge : 2 * Real.log (n : ℝ) ≤
      (b n ^ 2 * log2 (log2 n)) / (8 * C_tot) * log2 n := by
    have h1 : 2 * Real.log 2 ≤ (b n ^ 2 * log2 (log2 n)) / (8 * C_tot) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hN₂ n hn2]
    have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ log2 n)
    have hlog2_id : Real.log 2 * log2 n = Real.log (n : ℝ) := by
      rw [log2_def]; exact mul_div_cancel₀ _ log_two_pos.ne'
    linarith
  have hexp_le : Real.exp (-((b n ^ 2 * log2 (log2 n)) / (8 * C_tot) * log2 n)) ≤
      (n : ℝ)⁻¹ ^ 2 := by
    calc Real.exp (-((b n ^ 2 * log2 (log2 n)) / (8 * C_tot) * log2 n))
        ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (n : ℝ)))⁻¹ ^ 2 := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ = (n : ℝ)⁻¹ ^ 2 := by rw [Real.exp_log (by linarith)]
  have hneg : -(Real.sqrt n * b n / 2) ^ 2 /
      (2 * (C_tot * (n : ℝ) / (log2 n * log2 (log2 n)))) =
      -((b n ^ 2 * log2 (log2 n)) / (8 * C_tot) * log2 n) := by
    rw [neg_div, hexp_arg]
  calc 2 * Real.exp (-(Real.sqrt n * b n / 2) ^ 2 / (2 * ∑ p ∈ s, w p ^ 2))
      ≤ 2 * Real.exp (-(Real.sqrt n * b n / 2) ^ 2 /
          (2 * (C_tot * (n : ℝ) / (log2 n * log2 (log2 n))))) :=
        mul_le_mul_of_nonneg_left hexp_mono (by norm_num)
    _ = 2 * Real.exp (-((b n ^ 2 * log2 (log2 n)) / (8 * C_tot) * log2 n)) := by rw [hneg]
    _ ≤ 2 * ((n : ℝ)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 2 / (n : ℝ) ^ 2 := by rw [inv_pow, div_eq_mul_inv]

end ApproxRemainder

end Papers.arxiv_2610_22073
