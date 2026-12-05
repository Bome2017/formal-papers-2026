module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06363.Symmetrization
public import PaperLib.Probability.Martingale.Concentration
public import PaperLib.Probability.Concentration.Bennett

import Mathlib.Probability.Martingale.Centering

/-!
# Reverse Martingale Concentration for Symmetrized Sequential Excess Loss (`arXiv:2608.06363v1`)

Formalization of the Bernstein binomial error tail (`\eqref{eq:binomial-bound}`), the
backward-revealed permutation filtration and conditional reverse martingale
(`\eqref{eq:reverse-mean-bound}`, `\eqref{eq:reverse-second-moment}`,
`\eqref{eq:reverse-freedman}`), and the reverse martingale concentration bound
(`\Cref{lem:reverse}`, `\eqref{eq:reverse-bound}`) from Section 3.2 of
*An Optimal Agnostic PAC Algorithm* (`arXiv:2608.06363v1`).

## Main declarations

- `Papers.arxiv_2608_06363.measureReal_empErrCount_two_mul_le`: Bernstein upper tail bound
  `\eqref{eq:binomial-bound}` on the empirical error count over `2 * k` i.i.d. observations.
- `Papers.arxiv_2608_06363.measureReal_max_sum_seqExcessLoss_le`: reverse martingale concentration
  bound (`\Cref{lem:reverse}`, `\eqref{eq:reverse-bound}`) for the positive part of the sum of
  sequential excess loss increments `seqExcessLoss`.

## Source correspondence

Corresponds to Section 3.2 (`\Cref{lem:reverse}`, `\eqref{eq:reverse-bound}`, lines 734–756 and
proof lines 824–1038) of `main.tex` (`arXiv:2608.06363v1`).

## Formalization Notes

None.
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_06363

public section

/-! ### 1. Bernstein Binomial Error Tail (`\eqref{eq:binomial-bound}`) -/

section BinomialTail

private lemma empErrCount_cast_eq_sum {𝒳 : Type*} {m : ℕ}
    (S : Fin m → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    (empErrCount S h : ℝ) = ∑ i : Fin m, if h (S i).1 ≠ (S i).2 then (1 : ℝ) else 0 := by
  classical
  rw [empErrCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma bernstein_binom_quad_ineq {kl bδ : ℝ} (hkl : 0 ≤ kl) (hbδ : 0 ≤ bδ) :
    bδ * ((14 / 3) * kl + 2 * bδ) ≤ (kl + 3 * bδ) ^ 2 := by
  have h1 : 0 ≤ kl ^ 2 := sq_nonneg kl
  have h2 : 0 ≤ kl * bδ := mul_nonneg hkl hbδ
  have h3 : 0 ≤ bδ ^ 2 := sq_nonneg bδ
  nlinarith

/-- **Bernstein binomial error tail (`\eqref{eq:binomial-bound}`)**: for `1 ≤ k`, `2 * k` i.i.d.
observations `W_i` with law `P`, a measurable classifier `h`, and `δ ∈ (0, 1)`, with probability
at least `1 - δ`,
$k^{-1} \sum_{i=1}^{2k} \mathbf{1}\{h(X_i) \ne Y_i\} \le 3(L(h) + \log(1/\delta)/k)$. -/
theorem measureReal_empErrCount_two_mul_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {k : ℕ} (hk : 1 ≤ k) {h : 𝒳 → ℤˣ} (hh : Measurable h)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : iIndepFun W μ) (hW_law : ∀ i, μ.map (W i) = P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω |
      (k : ℝ)⁻¹ * (empErrCount (fun i ↦ W i ω) h : ℝ) ≤
        3 * (binaryRisk P h + Real.log (1 / δ) / k)} := by
  classical
  let L : ℝ := binaryRisk P h
  have hL0 : 0 ≤ L := binaryRisk_nonneg P h
  have hL1 : L ≤ 1 := binaryRisk_le_one P h
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let E : Set (𝒳 × ℤˣ) := {z : 𝒳 × ℤˣ | h z.1 ≠ z.2}
  have hE : MeasurableSet E := measurableSet_units_int_ne (hh.comp measurable_fst) measurable_snd
  let g : 𝒳 × ℤˣ → ℝ := fun z ↦ (if h z.1 ≠ z.2 then (1 : ℝ) else 0) - L
  have hg_meas : Measurable g :=
    (Measurable.ite hE measurable_const measurable_const).sub measurable_const
  have hg_abs : ∀ z, |g z| ≤ 1 := fun z ↦ by
    dsimp only [g]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hg_le_one : ∀ z, g z ≤ 1 := fun z ↦ by dsimp only [g]; split_ifs <;> linarith
  let X : Fin (2 * k) → Ω → ℝ := fun i ω ↦ g (W i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hg_meas.comp (hW_meas i)
  have hX_indep : iIndepFun X μ := hW_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hX_L2 : ∀ i ∈ (Finset.univ : Finset (Fin (2 * k))), MemLp (X i) 2 μ := fun i _ ↦
    MemLp.of_bound (hX_meas i).aestronglyMeasurable 1
      (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_abs (W i ω))
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin (2 * k))), μ[X i] = 0 := fun i _ ↦ by
    change ∫ ω, g (W i ω) ∂μ = 0
    rw [← integral_map (hW_meas i).aemeasurable hg_meas.aestronglyMeasurable, hW_law i]
    have hint1 : Integrable (fun z : 𝒳 × ℤˣ ↦ if h z.1 ≠ z.2 then (1 : ℝ) else 0) P :=
      Integrable.of_bound (Measurable.ite hE measurable_const measurable_const).aestronglyMeasurable
        1 (ae_of_all P fun z ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    rw [integral_sub hint1 (integrable_const L), ← binaryRisk_eq_integral P hh, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hup : ∀ i ∈ (Finset.univ : Finset (Fin (2 * k))), ∀ᵐ ω ∂μ, X i ω ≤ 1 := fun i _ ↦
    ae_of_all μ fun ω ↦ hg_le_one (W i ω)
  have hvar_each : ∀ i : Fin (2 * k), ∫ ω, X i ω ^ 2 ∂μ = L * (1 - L) := fun i ↦ by
    change ∫ ω, (g (W i ω)) ^ 2 ∂μ = L * (1 - L)
    rw [← integral_map (hW_meas i).aemeasurable (hg_meas.pow_const 2).aestronglyMeasurable,
      hW_law i]
    have hsq_eq : (fun z : 𝒳 × ℤˣ ↦ (g z) ^ 2) =
        fun z ↦ (1 - 2 * L) * (if h z.1 ≠ z.2 then (1 : ℝ) else 0) + L ^ 2 := by
      ext z; dsimp only [g]; split_ifs <;> ring
    have hint1 : Integrable (fun z : 𝒳 × ℤˣ ↦
        (1 - 2 * L) * (if h z.1 ≠ z.2 then (1 : ℝ) else 0)) P :=
      (Integrable.of_bound
        (Measurable.ite hE measurable_const measurable_const).aestronglyMeasurable
        1 (ae_of_all P fun z ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)).const_mul _
    rw [hsq_eq, integral_add hint1 (integrable_const (L ^ 2)), integral_const_mul,
      ← binaryRisk_eq_integral P hh, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  let v : ℝ := ∑ i : Fin (2 * k), ∫ ω, X i ω ^ 2 ∂μ
  have hv_eq : v = 2 * (k : ℝ) * (L * (1 - L)) := by
    dsimp only [v]; simp_rw [hvar_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hv_le : v ≤ 2 * (k : ℝ) * L := by
    rw [hv_eq]; have h1 : L * (1 - L) ≤ L * 1 := mul_le_mul_of_nonneg_left (by linarith) hL0
    nlinarith
  let bδ : ℝ := Real.log (1 / δ)
  have hbδ_pos : 0 < bδ := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let ε : ℝ := (k : ℝ) * L + 3 * bδ
  have hε_pos : 0 < ε := by dsimp only [ε]; nlinarith
  have hsum_eq : ∀ ω, ∑ i : Fin (2 * k), X i ω =
      (empErrCount (fun i ↦ W i ω) h : ℝ) - 2 * (k : ℝ) * L := fun ω ↦ by
    simp only [X, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, empErrCount_cast_eq_sum]; push_cast; ring
  let good : Set Ω := {ω | (k : ℝ)⁻¹ * (empErrCount (fun i ↦ W i ω) h : ℝ) ≤ 3 * (L + bδ / k)}
  let bad : Set Ω := {ω | ε ≤ ∑ i : Fin (2 * k), X i ω}
  have hcompl_sub : goodᶜ ⊆ bad := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_le] at hω
    have hmul : 3 * (k : ℝ) * (L + bδ / k) < (empErrCount (fun i ↦ W i ω) h : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hω hk_pos; rw [mul_inv_cancel_left₀ hk_pos.ne'] at h1
      linarith
    have hkb : (k : ℝ) * (bδ / k) = bδ := mul_div_cancel₀ bδ hk_pos.ne'
    simp only [bad, Set.mem_ofPred_eq, hsum_eq, ε]
    have h3 : 3 * (k : ℝ) * (L + bδ / k) = 3 * (k : ℝ) * L + 3 * bδ := by
      calc 3 * (k : ℝ) * (L + bδ / k) = 3 * (k : ℝ) * L + 3 * ((k : ℝ) * (bδ / k)) := by ring
        _ = 3 * (k : ℝ) * L + 3 * bδ := by rw [hkb]
    linarith
  have hbad_le : μ.real bad ≤ δ := by
    rcases eq_or_lt_of_le (show 0 ≤ v by rw [hv_eq]; positivity) with hv0 | hv_pos
    · exact (hX_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        hX_L2 hv0.symm hε_pos).trans_le hδ0.le
    · refine ((hX_indep.measureReal_sum_ge_le_exp_bennettRate (s := Finset.univ)
        (b := 1) (ε := ε) hX_L2 hmean hup zero_lt_one hv_pos hε_pos.le).trans
        (exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one hv_pos hε_pos.le)).trans ?_
      have hden_pos : 0 < 2 * (v + 1 * ε / 3) := by linarith
      have hexp_le : -ε ^ 2 / (2 * (v + 1 * ε / 3)) ≤ -bδ := by
        rw [div_le_iff₀ hden_pos, neg_mul, neg_le_neg_iff]
        have h1 : 2 * (v + 1 * ε / 3) ≤ (14 / 3) * ((k : ℝ) * L) + 2 * bδ := by
          dsimp only [ε]; linarith
        exact (mul_le_mul_of_nonneg_left h1 hbδ_pos.le).trans
          (bernstein_binom_quad_ineq (mul_nonneg hk_pos.le hL0) hbδ_pos.le)
      calc Real.exp (-ε ^ 2 / (2 * (v + 1 * ε / 3))) ≤ Real.exp (-bδ) := Real.exp_le_exp.mpr hexp_le
        _ = δ := by dsimp only [bδ]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  have huniv : (1 : ℝ) ≤ μ.real good + μ.real bad := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (good ∪ goodᶜ) := measureReal_mono fun _ _ ↦ em _
      _ ≤ μ.real good + μ.real goodᶜ := measureReal_union_le good goodᶜ
      _ ≤ μ.real good + μ.real bad := add_le_add le_rfl (measureReal_mono (μ := μ) hcompl_sub)
  linarith

end BinomialTail

/-! ### 2. Backward Permutation Filtration and Conditional Reverse Martingale -/

section ReversePermutationMartingale

private structure PermSample (k : ℕ) where perm : Equiv.Perm (Fin (2 * k))
private instance (k : ℕ) : MeasurableSpace (PermSample k) := ⊤
private instance (k : ℕ) : MeasurableSingletonClass (PermSample k) := ⟨fun _ ↦ trivial⟩
private instance (k : ℕ) : Nonempty (PermSample k) := ⟨⟨1⟩⟩
private instance (k : ℕ) : Fintype (PermSample k) :=
  Fintype.ofEquiv (Equiv.Perm (Fin (2 * k)))
    ⟨PermSample.mk, PermSample.perm, fun _ ↦ rfl, fun _ ↦ rfl⟩
private def permUnif (k : ℕ) : Measure (PermSample k) :=
  (Fintype.card (PermSample k) : ℝ≥0∞)⁻¹ • Measure.count
private lemma permUnif_singleton (k : ℕ) (σ : PermSample k) :
    permUnif k {σ} = (Fintype.card (PermSample k) : ℝ≥0∞)⁻¹ := by
  rw [permUnif, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
private lemma permUnif_singleton_pos (k : ℕ) (σ : PermSample k) : 0 < permUnif k {σ} := by
  rw [permUnif_singleton, ENNReal.inv_pos]; exact ENNReal.natCast_ne_top _
private instance (k : ℕ) : IsProbabilityMeasure (permUnif k) := by
  refine ⟨?_⟩
  rw [permUnif, smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card]
  norm_cast; exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

private def revealIdx (k n : ℕ) : Set (Fin (2 * k)) := {x : Fin (2 * k) | 2 * k ≤ x.1 + n}
private def revealMap (k n : ℕ) (σ : PermSample k) : revealIdx k n → Fin (2 * k) :=
  fun x ↦ σ.perm x.1
private def revFiltration (k : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (PermSample k)) where
  seq n := MeasurableSpace.comap (revealMap k n) ⊤
  mono' n m hnm := by
    let incl : revealIdx k n → revealIdx k m :=
      fun x ↦ ⟨x.1, by have hx := x.2; dsimp [revealIdx] at hx ⊢; omega⟩
    have hcomp : revealMap k n = (fun f : revealIdx k m → Fin (2 * k) ↦ f ∘ incl) ∘
        revealMap k m := rfl
    change MeasurableSpace.comap (revealMap k n) ⊤ ≤ MeasurableSpace.comap (revealMap k m) ⊤
    rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
  le' _ := le_top

private def extendPerm {k m : ℕ} (hm : m ≤ 2 * k) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (2 * k)) where
  toFun x := if hx : x.1 < m then ⟨(τ ⟨x.1, hx⟩).1, by omega⟩ else x
  invFun x := if hx : x.1 < m then ⟨(τ.symm ⟨x.1, hx⟩).1, by omega⟩ else x
  left_inv x := by
    by_cases hx : x.1 < m
    · have hτ : (τ ⟨x.1, hx⟩).1 < m := (τ ⟨x.1, hx⟩).isLt; simp [hx, hτ]
    · simp [hx]
  right_inv x := by
    by_cases hx : x.1 < m
    · have hτ : (τ.symm ⟨x.1, hx⟩).1 < m := (τ.symm ⟨x.1, hx⟩).isLt; simp [hx, hτ]
    · simp [hx]

private lemma extendPerm_apply_lt {k m : ℕ} (hm : m ≤ 2 * k) (τ : Equiv.Perm (Fin m))
    {x : Fin (2 * k)} (hx : x.1 < m) : extendPerm hm τ x = ⟨(τ ⟨x.1, hx⟩).1, by omega⟩ := by
  simp [extendPerm, hx]
private lemma extendPerm_apply_ge {k m : ℕ} (hm : m ≤ 2 * k) (τ : Equiv.Perm (Fin m))
    {x : Fin (2 * k)} (hx : m ≤ x.1) : extendPerm hm τ x = x := by
  simp [extendPerm, not_lt.mpr hx]

private lemma revealMap_mul_extendPerm {k n : ℕ} (hn : n ≤ 2 * k)
    (σ₀ : PermSample k) (τ : Equiv.Perm (Fin (2 * k - n))) :
    revealMap k n ⟨σ₀.perm * extendPerm (by omega : 2 * k - n ≤ 2 * k) τ⟩ = revealMap k n σ₀ := by
  ext x; have hx : 2 * k - n ≤ x.1.1 := by have := x.2; dsimp [revealIdx] at this; omega
  simp [revealMap, Equiv.Perm.mul_apply, extendPerm_apply_ge _ τ hx]

private lemma exists_extendPerm_of_revealMap_eq {k n : ℕ} (hn : n ≤ 2 * k)
    {σ₀ σ : PermSample k} (heq : revealMap k n σ = revealMap k n σ₀) :
    ∃ τ : Equiv.Perm (Fin (2 * k - n)),
      σ = ⟨σ₀.perm * extendPerm (by omega : 2 * k - n ≤ 2 * k) τ⟩ := by
  let m : ℕ := 2 * k - n; have hm : m ≤ 2 * k := by omega
  let α : Equiv.Perm (Fin (2 * k)) := σ₀.perm.symm * σ.perm
  have hα_ge : ∀ x : Fin (2 * k), m ≤ x.1 → α x = x := fun x hx ↦ by
    have hx_mem : x ∈ revealIdx k n := by dsimp [revealIdx]; omega
    have hσx : σ.perm x = σ₀.perm x := by
      change revealMap k n σ ⟨x, hx_mem⟩ = revealMap k n σ₀ ⟨x, hx_mem⟩; rw [heq]
    simp [α, Equiv.Perm.mul_apply, hσx]
  have hα_lt : ∀ j : Fin m, (α ⟨j.1, by omega⟩).1 < m := fun j ↦ by
    by_contra hge; push Not at hge
    have hfix := hα_ge ⟨(α ⟨j.1, by omega⟩).1, (α ⟨j.1, by omega⟩).isLt⟩ hge
    have hval : (α ⟨j.1, by omega⟩).1 = j.1 := congrArg Fin.val (α.injective hfix); omega
  let τ : Equiv.Perm (Fin m) :=
    { toFun := fun j ↦ ⟨(α ⟨j.1, by omega⟩).1, hα_lt j⟩
      invFun := fun j ↦ ⟨(α.symm ⟨j.1, by omega⟩).1, by
        by_contra hge; push Not at hge
        have hfix := hα_ge ⟨(α.symm ⟨j.1, by omega⟩).1, (α.symm ⟨j.1, by omega⟩).isLt⟩ hge
        have h1 : α ⟨(α.symm ⟨j.1, by omega⟩).1, _⟩ = ⟨j.1, by omega⟩ := α.apply_symm_apply _
        rw [hfix] at h1; have hval : (α.symm ⟨j.1, by omega⟩).1 = j.1 := congrArg Fin.val h1; omega⟩
      left_inv := fun j ↦ by ext; dsimp only; exact congrArg Fin.val (α.symm_apply_apply _)
      right_inv := fun j ↦ by ext; dsimp only; exact congrArg Fin.val (α.apply_symm_apply _) }
  refine ⟨τ, ?_⟩; rcases σ with ⟨p⟩; congr 1; ext x; simp only [Equiv.Perm.mul_apply]
  by_cases hx : x.1 < m
  · rw [extendPerm_apply_lt hm τ hx]
    have hsub : (⟨(τ ⟨x.1, hx⟩).1, by omega⟩ : Fin (2 * k)) = α x := by ext; rfl
    rw [hsub]; simp [α, Equiv.Perm.mul_apply]
  · rw [extendPerm_apply_ge hm τ (not_lt.mp hx)]
    have hx_mem : x ∈ revealIdx k n := by dsimp [revealIdx]; omega
    have hmap : revealMap k n ⟨p⟩ ⟨x, hx_mem⟩ = revealMap k n σ₀ ⟨x, hx_mem⟩ := by rw [heq]
    exact congrArg Fin.val hmap

private lemma setIntegral_permUnif {k : ℕ} (s : Set (PermSample k))
    [DecidablePred (· ∈ s)] (f : PermSample k → ℝ) :
    ∫ σ in s, f σ ∂(permUnif k) =
      ((Fintype.card (PermSample k) : ℝ))⁻¹ *
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ σ ∈ s), f σ := by
  rw [← integral_indicator (by trivial), integral_fintype Integrable.of_finite]
  have hunif : ∀ σ : PermSample k,
      (permUnif k).real {σ} = ((Fintype.card (PermSample k) : ℝ))⁻¹ := fun σ ↦ by
    rw [Measure.real, permUnif_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [smul_eq_mul, hunif, ← Finset.mul_sum]
  congr 1; simp [Set.indicator_apply, Finset.sum_ite]

private lemma condExp_revFiltration_apply {k n : ℕ} (hn : n ≤ 2 * k)
    (f : PermSample k → ℝ) (σ₀ : PermSample k) :
    (permUnif k)[f | revFiltration k n] σ₀ =
      ((Fintype.card (Equiv.Perm (Fin (2 * k - n))) : ℝ))⁻¹ *
        ∑ τ : Equiv.Perm (Fin (2 * k - n)),
          f ⟨σ₀.perm * extendPerm (by omega : 2 * k - n ≤ 2 * k) τ⟩ := by
  classical
  let m : ℕ := 2 * k - n; have hm : m ≤ 2 * k := by omega
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let g : PermSample k → ℝ := fun σ ↦ N⁻¹ * ∑ τ : Equiv.Perm (Fin m), f ⟨σ.perm * extendPerm hm τ⟩
  have hg_congr : ∀ σ₁ σ₂, revealMap k n σ₁ = revealMap k n σ₂ → g σ₁ = g σ₂ := by
    intro σ₁ σ₂ heq; obtain ⟨α, rfl⟩ := exists_extendPerm_of_revealMap_eq hn heq
    dsimp only [g]; congr 1
    have hmul : ∀ τ : Equiv.Perm (Fin m),
        extendPerm hm α * extendPerm hm τ = extendPerm hm (α * τ) := fun τ ↦ by
      ext x; by_cases hx : x.1 < m
      · have hτ : (τ ⟨x.1, hx⟩).1 < m := (τ ⟨x.1, hx⟩).isLt
        simp [Equiv.Perm.mul_apply, extendPerm_apply_lt hm, hx, hτ]
      · simp [Equiv.Perm.mul_apply, extendPerm_apply_ge hm, not_lt.mp hx]
    simp_rw [mul_assoc, hmul]
    exact Equiv.sum_comp (Equiv.mulLeft α) (fun τ ↦ f ⟨σ₂.perm * extendPerm hm τ⟩)
  have hg_meas : StronglyMeasurable[revFiltration k n] g := by
    let q : (revealIdx k n → Fin (2 * k)) → ℝ := fun y ↦
      if hy : ∃ σ, revealMap k n σ = y then g hy.choose else 0
    have hgq : g = q ∘ revealMap k n := by
      ext σ; have hex : ∃ σ', revealMap k n σ' = revealMap k n σ := ⟨σ, rfl⟩
      dsimp only [Function.comp_apply, q]; simp only [hex, ↓reduceDIte]
      exact hg_congr σ hex.choose hex.choose_spec.symm
    rw [hgq]; exact (measurable_from_top.comp (comap_measurable (revealMap k n))).stronglyMeasurable
  have hae : (permUnif k)[f | revFiltration k n] =ᵐ[permUnif k] g := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq le_top Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
      hg_meas.aestronglyMeasurable).symm
    obtain ⟨t, _, rfl⟩ := hs
    rw [setIntegral_permUnif, setIntegral_permUnif]; congr 1
    let S : Finset (PermSample k) := Finset.univ.filter (fun σ ↦ σ ∈ revealMap k n ⁻¹' t)
    have hS_mul : ∀ τ : Equiv.Perm (Fin m),
        ∀ σ ∈ S, (⟨σ.perm * extendPerm hm τ⟩ : PermSample k) ∈ S := fun τ σ hσ ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at hσ ⊢
      rwa [revealMap_mul_extendPerm hn]
    have hinv : ∀ τ : Equiv.Perm (Fin m), (extendPerm hm τ)⁻¹ = extendPerm hm τ⁻¹ := fun τ ↦ by
      refine Equiv.ext fun x ↦ ?_; rw [Equiv.Perm.inv_eq_iff_eq]
      by_cases hx : x.1 < m
      · simp [extendPerm_apply_lt hm, hx]
      · simp [extendPerm_apply_ge hm, not_lt.mp hx]
    calc ∑ σ ∈ S, g σ
        = N⁻¹ * ∑ τ : Equiv.Perm (Fin m), ∑ σ ∈ S, f ⟨σ.perm * extendPerm hm τ⟩ := by
          dsimp only [g]; rw [← Finset.mul_sum, Finset.sum_comm]
      _ = N⁻¹ * ∑ _τ : Equiv.Perm (Fin m), ∑ σ ∈ S, f σ := by
          congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
          exact Finset.sum_bij (fun σ _ ↦ (⟨σ.perm * extendPerm hm τ⟩ : PermSample k)) (hS_mul τ)
            (fun a _ b _ heq ↦ by
              rcases a with ⟨pa⟩; rcases b with ⟨pb⟩; congr 1
              exact mul_right_cancel (congrArg PermSample.perm heq))
            (fun σ' hσ' ↦ ⟨⟨σ'.perm * (extendPerm hm τ)⁻¹⟩, by
              rw [hinv]; exact hS_mul τ⁻¹ σ' hσ', by rcases σ' with ⟨p'⟩; simp⟩)
            (fun _ _ ↦ rfl)
      _ = ∑ σ ∈ S, f σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
  by_contra hne
  exact (permUnif_singleton_pos k σ₀).ne'
    (measure_mono_null (fun x hx ↦ by cases hx; exact hne) (ae_iff.mp hae))

private lemma perm_avg_last_eq {m' : ℕ} (g : Fin (m' + 1) → ℝ) :
    ((Fintype.card (Equiv.Perm (Fin (m' + 1))) : ℝ))⁻¹ *
        ∑ τ : Equiv.Perm (Fin (m' + 1)), g (τ (Fin.last m')) =
      ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), g i := by
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin (m' + 1))) : ℝ)
  let M : ℝ := ((m' + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos; have hM_pos : 0 < M := by positivity
  let fiber : Fin (m' + 1) → Finset (Equiv.Perm (Fin (m' + 1))) :=
    fun i ↦ Finset.univ.filter fun τ ↦ τ (Fin.last m') = i
  have hcard_eq : ∀ i : Fin (m' + 1), (fiber i).card = (fiber (Fin.last m')).card := fun i ↦
    Finset.card_bij (fun τ _ ↦ Equiv.swap i (Fin.last m') * τ)
      (fun τ hτ ↦ by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ])
      (fun _ _ _ _ heq ↦ mul_left_cancel heq)
      (fun τ' hτ' ↦ ⟨Equiv.swap i (Fin.last m') * τ', by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ' ⊢
        simp [Equiv.Perm.mul_apply, hτ'], by simp [← mul_assoc]⟩)
  have hsum_part : ∑ τ : Equiv.Perm (Fin (m' + 1)), g (τ (Fin.last m')) =
      ∑ i : Fin (m' + 1), ∑ _τ ∈ fiber i, g i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ ↦ τ (Fin.last m')) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun τ hτ ↦
      by rw [(Finset.mem_filter.mp hτ).2]
  have hsum_card : N = M * ((fiber (Fin.last m')).card : ℝ) := by
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin (m' + 1)))).card =
        ∑ i : Fin (m' + 1), (fiber i).card :=
      Finset.card_eq_sum_card_fiberwise
        (f := fun τ : Equiv.Perm (Fin (m' + 1)) ↦ τ (Fin.last m'))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have h2 : N = ∑ i : Fin (m' + 1), ((fiber i).card : ℝ) := by
      dsimp only [N]; rw [← Finset.card_univ, h1, Nat.cast_sum]
    rw [h2]; simp_rw [hcard_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_part]; simp_rw [Finset.sum_const, hcard_eq, nsmul_eq_mul]; rw [← Finset.mul_sum]
  change N⁻¹ * _ = M⁻¹ * _; rw [hsum_card]
  have hc_pos : (0 : ℝ) < (fiber (Fin.last m')).card := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := by
      rw [hsum_card]; nlinarith [Nat.cast_nonneg (α := ℝ) (fiber (Fin.last m')).card]
    linarith
  field_simp [hM_pos.ne', hc_pos.ne']

private def finCastPerm {a b : ℕ} (h : a = b) (τ : Equiv.Perm (Fin a)) : Equiv.Perm (Fin b) :=
  Equiv.permCongr (finCongr h) τ
private lemma finCastPerm_apply_val {a b : ℕ} (h : a = b) (τ : Equiv.Perm (Fin a)) (i : Fin b) :
    (finCastPerm h τ i).1 = (τ (finCongr h.symm i)).1 := by simp [finCastPerm]

private def looInc {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {m' : ℕ}
    (S₀ : Fin (m' + 1) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) (i : Fin (m' + 1)) : ℝ :=
  |symmLooScore d ℋ (S₀ ∘ i.succAbove) (S₀ i).1 - (((S₀ i).2 : ℤ) : ℝ)| / 2 -
    (if h (S₀ i).1 ≠ (S₀ i).2 then (1 : ℝ) else 0)

private lemma seqExcessLoss_mul_extendPerm {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ))
    {k n : ℕ} (hn : n < k) (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ)
    (σ₀ : PermSample k) (τ : Equiv.Perm (Fin (2 * k - n))) :
    let r : Fin k := ⟨k - 1 - n, by omega⟩
    let m' : ℕ := k + r.1
    let hm : m' + 1 = 2 * k - n := by dsimp [m', r]; omega
    let S₀ : Fin (m' + 1) → 𝒳 × ℤˣ := fun j ↦ w (σ₀.perm ⟨j.1, by omega⟩)
    seqExcessLoss d ℋ r (w ∘ ⇑(σ₀.perm * extendPerm (by omega : 2 * k - n ≤ 2 * k) τ)) h =
      looInc d ℋ S₀ h (finCastPerm hm.symm τ (Fin.last m')) := by
  intro r m' hm S₀
  let τ' : Equiv.Perm (Fin (m' + 1)) := finCastPerm hm.symm τ
  rw [seqExcessLoss_def, looInc, heldOutIdx2k_def, samplePrefix2k_def]
  have hheld_idx : (⟨k + r.1, by have := r.isLt; omega⟩ : Fin (2 * k)).1 < 2 * k - n := by
    dsimp [m', r]; omega
  have hheld : (w ∘ ⇑(σ₀.perm * extendPerm (by omega : 2 * k - n ≤ 2 * k) τ))
      ⟨k + r.1, by have := r.isLt; omega⟩ = S₀ (τ' (Fin.last m')) := by
    simp only [Function.comp_apply, Equiv.Perm.mul_apply,
      extendPerm_apply_lt (by omega : 2 * k - n ≤ 2 * k) τ hheld_idx, S₀]; congr 2
  simp only [hheld]; congr 2
  let i : Fin (m' + 1) := τ' (Fin.last m')
  let f : Fin m' → Fin (m' + 1) := fun a ↦ τ' (Fin.castSucc a)
  have hf_ne : ∀ a : Fin m', f a ≠ i := fun a heq ↦ Fin.castSucc_ne_last a (τ'.injective heq)
  have hf_inj : Function.Injective f := fun a b hab ↦ Fin.castSucc_injective m' (τ'.injective hab)
  have hex_perm : ∀ a : Fin m', ∃ b : Fin m', i.succAbove b = f a := fun a ↦
    Fin.exists_succAbove_eq (hf_ne a)
  let ρ : Equiv.Perm (Fin m') := Equiv.ofBijective (fun a ↦ (hex_perm a).choose)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      have h1 : i.succAbove (hex_perm a).choose = i.succAbove (hex_perm b).choose :=
        congrArg i.succAbove hab
      rw [(hex_perm a).choose_spec, (hex_perm b).choose_spec] at h1; exact hf_inj h1, rfl⟩)
  have hpref : (fun a ↦ (w ∘ ⇑(σ₀.perm * extendPerm (by omega : 2 * k - n ≤ 2 * k) τ))
      (prefixIdx2k r a)) = (S₀ ∘ i.succAbove) ∘ ρ := by
    funext a; rw [prefixIdx2k_def]
    have ha_lt : (⟨a.1, by have := r.isLt; omega⟩ : Fin (2 * k)).1 < 2 * k - n := by
      dsimp only; have := a.isLt; dsimp [r] at this; omega
    simp only [Function.comp_apply, Equiv.Perm.mul_apply,
      extendPerm_apply_lt (by omega : 2 * k - n ≤ 2 * k) τ ha_lt, S₀, ρ,
      Equiv.ofBijective_apply, (hex_perm a).choose_spec]; congr 2
  rw [hpref]
  exact congrArg (fun q ↦ |q - (((S₀ i).2 : ℤ) : ℝ)|)
    (symmLooScore_comp_equiv d ℋ (S₀ ∘ i.succAbove) ρ (S₀ i).1)

private lemma empErrCount_sub_le {𝒳 : Type*} {m n : ℕ} (w : Fin n → 𝒳 × ℤˣ)
    (h : 𝒳 → ℤˣ) (ι : Fin m ↪ Fin n) : empErrCount (fun j ↦ w (ι j)) h ≤ empErrCount w h := by
  classical
  rw [empErrCount_def, empErrCount_def]
  exact Finset.card_le_card_of_injOn (fun j ↦ ι j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ heq ↦ ι.injective heq)

private lemma looInc_mean_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d k m' : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkm : k ≤ m' + 1)
    (hvc : HasBinaryVCDimLe ℋ d) (w : Fin (2 * k) → 𝒳 × ℤˣ)
    (S₀ : Fin (m' + 1) → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ}
    (hS₀_err : empErrCount S₀ h ≤ empErrCount w h) (hh_mem : h ∈ ℋ) :
    ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), looInc d ℋ S₀ h i ≤
      120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k + 7202 * (d : ℝ) / k := by
  let M : ℝ := ((m' + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkM : (k : ℝ) ≤ M := Nat.cast_le.mpr hkm; have hM_pos : 0 < M := lt_of_lt_of_le hk_pos hkM
  have hsym := symmLooScore_sum_half_abs_le hℋ hd hvc S₀
  have hm_cast : (m' : ℝ) + 1 = M := by dsimp only [M]; push_cast; ring
  have hm_nat : ((m' + 1 : ℕ) : ℝ) = M := rfl
  rw [hm_cast, hm_nat] at hsym
  have hsum_split : M⁻¹ * ∑ i : Fin (m' + 1), looInc d ℋ S₀ h i =
      (1 / (2 * M)) * ∑ i : Fin (m' + 1),
        |symmLooScore d ℋ (S₀ ∘ i.succAbove) (S₀ i).1 - (((S₀ i).2 : ℤ) : ℝ)| -
        empBinaryRisk S₀ h := by
    simp only [looInc, Finset.sum_sub_distrib, mul_sub]; congr 1
    · rw [← Finset.sum_div, ← mul_div_assoc]; ring
    · rw [empBinaryRisk_eq_mul_empErrCount, empErrCount_cast_eq_sum]
  have hmin_le : empMinBinaryRisk ℋ S₀ ≤ empBinaryRisk S₀ h := empMinBinaryRisk_le S₀ hh_mem
  have her_w : empMinBinaryRisk ℋ S₀ ≤ M⁻¹ * (empErrCount w h : ℝ) := by
    refine hmin_le.trans ?_; rw [empBinaryRisk_eq_mul_empErrCount]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS₀_err) (inv_nonneg.mpr hM_pos.le)
  have hsqrt_le : √((d : ℝ) * empMinBinaryRisk ℋ S₀ / M) ≤
      √((d : ℝ) * (empErrCount w h : ℝ)) / k := by
    have h1 : (d : ℝ) * empMinBinaryRisk ℋ S₀ / M ≤
        ((d : ℝ) * (empErrCount w h : ℝ)) / M ^ 2 := by
      calc (d : ℝ) * empMinBinaryRisk ℋ S₀ / M
          ≤ (d : ℝ) * (M⁻¹ * (empErrCount w h : ℝ)) / M :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left her_w (Nat.cast_nonneg d))
              hM_pos.le
        _ = ((d : ℝ) * (empErrCount w h : ℝ)) / M ^ 2 := by field_simp [hM_pos.ne']
    calc √((d : ℝ) * empMinBinaryRisk ℋ S₀ / M)
        ≤ √(((d : ℝ) * (empErrCount w h : ℝ)) / M ^ 2) := Real.sqrt_le_sqrt h1
      _ = √((d : ℝ) * (empErrCount w h : ℝ)) / √(M ^ 2) := Real.sqrt_div (by positivity) (M ^ 2)
      _ = √((d : ℝ) * (empErrCount w h : ℝ)) / M := by rw [Real.sqrt_sq hM_pos.le]
      _ ≤ √((d : ℝ) * (empErrCount w h : ℝ)) / k := by gcongr
  have h120 : 120 * √((d : ℝ) * empMinBinaryRisk ℋ S₀ / M) ≤
      120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k := by
    calc 120 * √((d : ℝ) * empMinBinaryRisk ℋ S₀ / M)
        ≤ 120 * (√((d : ℝ) * (empErrCount w h : ℝ)) / k) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = 120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k := by ring
  have hd_div : 7202 * (d : ℝ) / M ≤ 7202 * (d : ℝ) / k :=
    div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 7202 * (d : ℝ) by positivity) hk_pos hkM
  change M⁻¹ * _ ≤ _; linarith

private lemma looInc_sq_mean_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d k m' : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkm : k ≤ m' + 1)
    (hvc : HasBinaryVCDimLe ℋ d) (w : Fin (2 * k) → 𝒳 × ℤˣ)
    (S₀ : Fin (m' + 1) → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ}
    (hS₀_err : empErrCount S₀ h ≤ empErrCount w h) (hh_mem : h ∈ ℋ) :
    ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), (looInc d ℋ S₀ h i) ^ 2 ≤
      2 * (empErrCount w h : ℝ) / k +
        120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k + 7202 * (d : ℝ) / k := by
  let M : ℝ := ((m' + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkM : (k : ℝ) ≤ M := Nat.cast_le.mpr hkm; have hM_pos : 0 < M := lt_of_lt_of_le hk_pos hkM
  have hpt_sq : ∀ i : Fin (m' + 1), (looInc d ℋ S₀ h i) ^ 2 ≤
      looInc d ℋ S₀ h i + 2 * (if h (S₀ i).1 ≠ (S₀ i).2 then (1 : ℝ) else 0) := fun i ↦ by
    let a : ℝ := |symmLooScore d ℋ (S₀ ∘ i.succAbove) (S₀ i).1 - (((S₀ i).2 : ℤ) : ℝ)| / 2
    let b : ℝ := if h (S₀ i).1 ≠ (S₀ i).2 then (1 : ℝ) else 0
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have ha1 : a ≤ 1 := by
      dsimp only [a]; rw [div_le_one (by norm_num), abs_le]
      have hq := symmLooScore_mem_Icc d ℋ (S₀ ∘ i.succAbove) (S₀ i).1
      rcases Int.units_eq_one_or (S₀ i).2 with hz | hz <;> simp only [hz] <;>
        constructor <;> norm_num <;> linarith [hq.1, hq.2]
    change (a - b) ^ 2 ≤ a - b + 2 * b; dsimp only [b]; split_ifs <;> nlinarith
  have hsum_le : M⁻¹ * ∑ i : Fin (m' + 1), (looInc d ℋ S₀ h i) ^ 2 ≤
      M⁻¹ * ∑ i : Fin (m' + 1), looInc d ℋ S₀ h i + 2 * (M⁻¹ * (empErrCount S₀ h : ℝ)) := by
    calc M⁻¹ * ∑ i : Fin (m' + 1), (looInc d ℋ S₀ h i) ^ 2
        ≤ M⁻¹ * ∑ i : Fin (m' + 1),
            (looInc d ℋ S₀ h i + 2 * (if h (S₀ i).1 ≠ (S₀ i).2 then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt_sq i)
            (inv_nonneg.mpr hM_pos.le)
      _ = M⁻¹ * ∑ i : Fin (m' + 1), looInc d ℋ S₀ h i + 2 * (M⁻¹ * (empErrCount S₀ h : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, empErrCount_cast_eq_sum]; ring
  have herr_le : 2 * (M⁻¹ * (empErrCount S₀ h : ℝ)) ≤ 2 * (empErrCount w h : ℝ) / k := by
    have h1 : M⁻¹ * (empErrCount S₀ h : ℝ) ≤ (empErrCount w h : ℝ) / k := by
      calc M⁻¹ * (empErrCount S₀ h : ℝ)
          ≤ M⁻¹ * (empErrCount w h : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS₀_err) (inv_nonneg.mpr hM_pos.le)
        _ = (empErrCount w h : ℝ) / M := by rw [div_eq_inv_mul]
        _ ≤ (empErrCount w h : ℝ) / k := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos hkM
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 zero_le_two
  have hmean := looInc_mean_le hℋ hd hk hkm hvc w S₀ hS₀_err hh_mem
  change M⁻¹ * _ ≤ _; linarith

private lemma deterministic_rate_algebra {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {L E bδ : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) (hbδ : 0 < bδ)
    (hbin : (k : ℝ)⁻¹ * E ≤ 3 * (L + bδ / k)) :
    let R : ℝ := √(L * ((d : ℝ) + bδ) / k) + ((d : ℝ) + bδ) / k
    120 * √((d : ℝ) * E) / k + 7202 * (d : ℝ) / k ≤ 8000 * R := by
  intro R
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hdk_le : (d : ℝ) / k ≤ R := by
    have h1 : (d : ℝ) / k ≤ ((d : ℝ) + bδ) / k := div_le_div_of_nonneg_right (by linarith) hk_pos.le
    dsimp only [R]; linarith [Real.sqrt_nonneg (L * ((d : ℝ) + bδ) / k)]
  have hLdk_le : L * ((d : ℝ) / k) ≤ R ^ 2 := by
    have h1 : L * ((d : ℝ) / k) ≤ L * ((d : ℝ) + bδ) / k := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hL) hk_pos.le
    have h2 : L * ((d : ℝ) + bδ) / k = (√(L * ((d : ℝ) + bδ) / k)) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    have h3 : √(L * ((d : ℝ) + bδ) / k) ≤ R := by
      dsimp only [R]; linarith [div_nonneg (by positivity : 0 ≤ (d : ℝ) + bδ) hk_pos.le]
    nlinarith [Real.sqrt_nonneg (L * ((d : ℝ) + bδ) / k)]
  have hE_le : E ≤ 3 * (k : ℝ) * (L + bδ / k) := by
    have h1 := mul_le_mul_of_nonneg_left hbin hk_pos.le; rw [mul_inv_cancel_left₀ hk_pos.ne'] at h1
    linarith
  have hdE_le : (d : ℝ) * E / (k : ℝ) ^ 2 ≤ 6 * R ^ 2 := by
    have h1 : (d : ℝ) * E / (k : ℝ) ^ 2 ≤
        (d : ℝ) * (3 * (k : ℝ) * (L + bδ / k)) / (k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le hd_pos.le) (sq_nonneg _)
    have h2 : (d : ℝ) * (3 * (k : ℝ) * (L + bδ / k)) / (k : ℝ) ^ 2 =
        3 * (L * ((d : ℝ) / k) + ((d : ℝ) / k) * (bδ / k)) := by field_simp [hk_pos.ne']
    have h3 : ((d : ℝ) / k) * (bδ / k) ≤ R ^ 2 := by
      have hbk : bδ / k ≤ R := by
        have h1' : bδ / k ≤ ((d : ℝ) + bδ) / k :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
        dsimp only [R]; linarith [Real.sqrt_nonneg (L * ((d : ℝ) + bδ) / k)]
      nlinarith [div_nonneg hd_pos.le hk_pos.le, div_nonneg hbδ.le hk_pos.le]
    linarith
  have hsqrt_le : √((d : ℝ) * E) / k ≤ 3 * R := by
    calc √((d : ℝ) * E) / k = √((d : ℝ) * E) / √((k : ℝ) ^ 2) := by rw [Real.sqrt_sq hk_pos.le]
      _ = √((d : ℝ) * E / (k : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ ≤ √(6 * R ^ 2) := Real.sqrt_le_sqrt hdE_le
      _ ≤ √(9 * R ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 * R := by rw [show (9 : ℝ) * R ^ 2 = (3 * R) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h120 : 120 * √((d : ℝ) * E) / k ≤ 360 * R := by
    calc 120 * √((d : ℝ) * E) / k = 120 * (√((d : ℝ) * E) / k) := by ring
      _ ≤ 120 * (3 * R) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = 360 * R := by ring
  have h7202 : 7202 * (d : ℝ) / k ≤ 7202 * R := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdk_le (by norm_num)
  linarith

private def revInc {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) (j : ℕ) (σ : PermSample k) : ℝ :=
  if hj : j < k then seqExcessLoss d ℋ ⟨k - 1 - j, by omega⟩ (w ∘ σ.perm) h else 0
private def revCumSum {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) (n : ℕ) (σ : PermSample k) : ℝ :=
  ∑ j ∈ Finset.range n, revInc d ℋ w h j σ

private lemma stronglyAdapted_revCumSum {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    StronglyAdapted (revFiltration k) (revCumSum d ℋ w h) := fun n ↦ by
  classical
  have hA_eq : revCumSum d ℋ w h n = ∑ j ∈ Finset.range n, revInc d ℋ w h j := by
    ext σ; simp [revCumSum]
  rw [hA_eq]; refine Finset.stronglyMeasurable_sum (Finset.range n) fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  by_cases hjk : j < k
  · let rj : Fin k := ⟨k - 1 - j, by omega⟩
    have hfn : revInc d ℋ w h j = fun σ : PermSample k ↦ seqExcessLoss d ℋ rj (w ∘ σ.perm) h := by
      ext σ; simp [revInc, hjk, rj]
    rw [hfn]
    let q : (revealIdx k (j + 1) → Fin (2 * k)) → ℝ := fun y ↦
      if hy : ∃ σ : PermSample k, revealMap k (j + 1) σ = y then
        seqExcessLoss d ℋ rj (w ∘ hy.choose.perm) h
      else 0
    have hcongr : ∀ σ₁ σ₂ : PermSample k, revealMap k (j + 1) σ₁ = revealMap k (j + 1) σ₂ →
        seqExcessLoss d ℋ rj (w ∘ σ₁.perm) h = seqExcessLoss d ℋ rj (w ∘ σ₂.perm) h := by
      intro σ₁ σ₂ heq
      have hrev_eq : ∀ x : Fin (2 * k), 2 * k ≤ x.1 + (j + 1) → σ₁.perm x = σ₂.perm x :=
        fun x hx ↦ by
          have hx_mem : x ∈ revealIdx k (j + 1) := hx
          change revealMap k (j + 1) σ₁ ⟨x, hx_mem⟩ = revealMap k (j + 1) σ₂ ⟨x, hx_mem⟩; rw [heq]
      simp only [seqExcessLoss_def, heldOutIdx2k_def, samplePrefix2k_def, prefixIdx2k_def,
        Function.comp_apply]
      have hheld : σ₁.perm ⟨k + rj.1, by have := rj.isLt; omega⟩ =
          σ₂.perm ⟨k + rj.1, by have := rj.isLt; omega⟩ := hrev_eq _ (by dsimp [rj]; omega)
      have hb_lt : ∀ a : Fin (k + rj.1),
          (σ₂.perm.symm (σ₁.perm ⟨a.1, by have := rj.isLt; omega⟩)).1 < k + rj.1 := fun a ↦ by
        by_contra hge; push Not at hge; have ha_lt := a.isLt
        have heq1 := hrev_eq (σ₂.perm.symm (σ₁.perm ⟨a.1, by have := rj.isLt; omega⟩))
          (by dsimp [rj] at ha_lt hge ⊢; omega)
        rw [Equiv.apply_symm_apply] at heq1
        have hinj := congrArg Fin.val (σ₁.perm.injective heq1.symm)
        dsimp only at hinj; dsimp [rj] at ha_lt hge; omega
      let ρ : Equiv.Perm (Fin (k + rj.1)) :=
        { toFun := fun a ↦ ⟨(σ₂.perm.symm (σ₁.perm ⟨a.1, by have := rj.isLt; omega⟩)).1, hb_lt a⟩
          invFun := fun b ↦ ⟨(σ₁.perm.symm (σ₂.perm ⟨b.1, by have := rj.isLt; omega⟩)).1, by
            by_contra hge; push Not at hge; have hb_isLt := b.isLt
            have heq1 := hrev_eq (σ₁.perm.symm (σ₂.perm ⟨b.1, by have := rj.isLt; omega⟩))
              (by dsimp [rj] at hb_isLt hge ⊢; omega)
            rw [Equiv.apply_symm_apply] at heq1
            have hinj := congrArg Fin.val (σ₂.perm.injective heq1)
            dsimp only at hinj; dsimp [rj] at hb_isLt hge; omega⟩
          left_inv := fun a ↦ by
            ext; dsimp only
            have hpx : (⟨(σ₂.perm.symm (σ₁.perm ⟨a.1, by have := rj.isLt; omega⟩)).1,
                by have := rj.isLt; omega⟩ : Fin (2 * k)) =
                σ₂.perm.symm (σ₁.perm ⟨a.1, by have := rj.isLt; omega⟩) := by ext; rfl
            rw [hpx, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          right_inv := fun b ↦ by
            ext; dsimp only
            have hpx : (⟨(σ₁.perm.symm (σ₂.perm ⟨b.1, by have := rj.isLt; omega⟩)).1,
                by have := rj.isLt; omega⟩ : Fin (2 * k)) =
                σ₁.perm.symm (σ₂.perm ⟨b.1, by have := rj.isLt; omega⟩) := by ext; rfl
            rw [hpx, Equiv.apply_symm_apply, Equiv.symm_apply_apply] }
      have hpref : (fun i ↦ w (σ₁.perm ⟨i.1, by have := rj.isLt; omega⟩)) =
          (fun i ↦ w (σ₂.perm ⟨i.1, by have := rj.isLt; omega⟩)) ∘ ρ := by
        funext a; simp only [Function.comp_apply]
        have hpx : (⟨(ρ a).1, by have := rj.isLt; omega⟩ : Fin (2 * k)) =
            σ₂.perm.symm (σ₁.perm ⟨a.1, by have := rj.isLt; omega⟩) := by ext; rfl
        rw [hpx, Equiv.apply_symm_apply]
      rw [hheld, hpref]
      exact congrArg
        (fun q ↦ |q - (((w (σ₂.perm ⟨k + rj.1, by have := rj.isLt; omega⟩)).2 : ℤ) : ℝ)| / 2 -
          if h (w (σ₂.perm ⟨k + rj.1, by have := rj.isLt; omega⟩)).1 ≠
            (w (σ₂.perm ⟨k + rj.1, by have := rj.isLt; omega⟩)).2 then 1 else 0)
        (symmLooScore_comp_equiv d ℋ
          (fun i ↦ w (σ₂.perm ⟨i.1, by have := rj.isLt; omega⟩)) ρ
          (w (σ₂.perm ⟨k + rj.1, by have := rj.isLt; omega⟩)).1)
    have hcomp : (fun σ : PermSample k ↦ seqExcessLoss d ℋ rj (w ∘ σ.perm) h) =
        q ∘ revealMap k (j + 1) := by
      ext σ
      have hex : ∃ σ' : PermSample k, revealMap k (j + 1) σ' = revealMap k (j + 1) σ := ⟨σ, rfl⟩
      dsimp only [Function.comp_apply, q]; simp only [hex, ↓reduceDIte]
      exact hcongr σ hex.choose hex.choose_spec.symm
    rw [hcomp]
    exact (measurable_from_top.comp
      (comap_measurable (revealMap k (j + 1)))).stronglyMeasurable.mono ((revFiltration k).mono hj)
  · have hfn : revInc d ℋ w h j = 0 := by ext σ; simp [revInc, hjk]
    rw [hfn]; exact stronglyMeasurable_zero

private lemma condExp_revInc_lt {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ))
    {k j : ℕ} (hj : j < k) (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) (σ₀ : PermSample k) :
    let r : Fin k := ⟨k - 1 - j, by omega⟩
    let m' : ℕ := k + r.1
    let S₀ : Fin (m' + 1) → 𝒳 × ℤˣ := fun a ↦ w (σ₀.perm ⟨a.1, by omega⟩)
    (permUnif k)[revInc d ℋ w h j | revFiltration k j] σ₀ =
      ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), looInc d ℋ S₀ h i := by
  intro r m' S₀; have hm : m' + 1 = 2 * k - j := by dsimp [m', r]; omega
  rw [condExp_revFiltration_apply (by omega : j ≤ 2 * k)]
  have hinc_eq : revInc d ℋ w h j = fun σ : PermSample k ↦ seqExcessLoss d ℋ r (w ∘ σ.perm) h := by
    ext σ; simp [revInc, hj, r]
  rw [hinc_eq]; dsimp only
  let ePerm : Equiv.Perm (Fin (2 * k - j)) ≃ Equiv.Perm (Fin (m' + 1)) :=
    Equiv.permCongr (finCongr hm.symm)
  have hsum : ∑ τ : Equiv.Perm (Fin (2 * k - j)),
      seqExcessLoss d ℋ r (w ∘ ⇑(σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ)) h =
      ∑ τ' : Equiv.Perm (Fin (m' + 1)), looInc d ℋ S₀ h (τ' (Fin.last m')) := by
    calc ∑ τ : Equiv.Perm (Fin (2 * k - j)),
          seqExcessLoss d ℋ r (w ∘ ⇑(σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ)) h
        = ∑ τ : Equiv.Perm (Fin (2 * k - j)),
            looInc d ℋ S₀ h (finCastPerm hm.symm τ (Fin.last m')) :=
          Finset.sum_congr rfl fun τ _ ↦ seqExcessLoss_mul_extendPerm d ℋ hj w h σ₀ τ
      _ = ∑ τ' : Equiv.Perm (Fin (m' + 1)),
            looInc d ℋ S₀ h (finCastPerm hm.symm (ePerm.symm τ') (Fin.last m')) :=
          (Equiv.sum_comp ePerm.symm _).symm
      _ = ∑ τ' : Equiv.Perm (Fin (m' + 1)), looInc d ℋ S₀ h (τ' (Fin.last m')) :=
          Finset.sum_congr rfl fun τ' _ ↦ by
            have hτ'_eq : finCastPerm hm.symm (ePerm.symm τ') = τ' := Equiv.apply_symm_apply _ τ'
            rw [hτ'_eq]
  rw [Fintype.card_congr ePerm, hsum]; exact perm_avg_last_eq (looInc d ℋ S₀ h)

private lemma condExp_revInc_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hvc : HasBinaryVCDimLe ℋ d)
    (w : Fin (2 * k) → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh_mem : h ∈ ℋ)
    (j : ℕ) (σ₀ : PermSample k) :
    (permUnif k)[revInc d ℋ w h j | revFiltration k j] σ₀ ≤
      120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k + 7202 * (d : ℝ) / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hj : j < k
  · rw [condExp_revInc_lt d ℋ hj w h σ₀]
    let r : Fin k := ⟨k - 1 - j, by omega⟩; let m' : ℕ := k + r.1
    let S₀ : Fin (m' + 1) → 𝒳 × ℤˣ := fun a ↦ w (σ₀.perm ⟨a.1, by omega⟩)
    let ι : Fin (m' + 1) ↪ Fin (2 * k) :=
      ⟨fun a ↦ σ₀.perm ⟨a.1, by omega⟩, fun a b hab ↦
        Fin.ext (congrArg (Fin.val : Fin (2 * k) → ℕ) (σ₀.perm.injective hab))⟩
    exact looInc_mean_le hℋ hd hk (by omega) hvc w S₀ (empErrCount_sub_le w h ι) hh_mem
  · have hfn : revInc d ℋ w h j = 0 := by ext σ; simp [revInc, hj]
    rw [hfn, condExp_zero, Pi.zero_apply]; positivity

private lemma predictablePart_revCumSum_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hvc : HasBinaryVCDimLe ℋ d)
    (w : Fin (2 * k) → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh_mem : h ∈ ℋ) (σ₀ : PermSample k) :
    predictablePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k) k σ₀ ≤
      120 * √((d : ℝ) * (empErrCount w h : ℝ)) + 7202 * (d : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiff : ∀ j : ℕ, revCumSum d ℋ w h (j + 1) - revCumSum d ℋ w h j = revInc d ℋ w h j := by
    intro j; ext σ; simp only [revCumSum, Finset.sum_range_succ, Pi.sub_apply, add_sub_cancel_left]
  rw [predictablePart]; simp_rw [hdiff, Finset.sum_apply]
  calc ∑ j ∈ Finset.range k, (permUnif k)[revInc d ℋ w h j | revFiltration k j] σ₀
      ≤ ∑ _j ∈ Finset.range k,
          (120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k + 7202 * (d : ℝ) / k) :=
        Finset.sum_le_sum fun j _ ↦ condExp_revInc_le hℋ hd hk hvc w hh_mem j σ₀
    _ = (k : ℝ) * (120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k + 7202 * (d : ℝ) / k) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 120 * √((d : ℝ) * (empErrCount w h : ℝ)) + 7202 * (d : ℝ) := by field_simp [hk_pos.ne']

private lemma abs_revInc_le_one {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) (j : ℕ) (σ : PermSample k) :
    |revInc d ℋ w h j σ| ≤ 1 := by
  by_cases hj : j < k
  · simp only [revInc, hj, ↓reduceDIte, abs_le]
    exact seqExcessLoss_mem_Icc d ℋ ⟨k - 1 - j, by omega⟩ (w ∘ σ.perm) h
  · simp [revInc, hj]

private lemma martingalePart_revCumSum_sub_eq {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) (j : ℕ) (σ : PermSample k) :
    martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k) (j + 1) σ -
      martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k) j σ =
      revInc d ℋ w h j σ - (permUnif k)[revInc d ℋ w h j | revFiltration k j] σ := by
  have hdiff : revCumSum d ℋ w h (j + 1) - revCumSum d ℋ w h j = revInc d ℋ w h j := by
    ext σ'; simp only [revCumSum, Finset.sum_range_succ, Pi.sub_apply, add_sub_cancel_left]
  have hdiff_σ : revCumSum d ℋ w h (j + 1) σ - revCumSum d ℋ w h j σ = revInc d ℋ w h j σ :=
    congrFun hdiff σ
  simp only [martingalePart, Pi.sub_apply, predictablePart_add_one, Pi.add_apply, hdiff]; linarith

private lemma abs_martingalePart_revCumSum_sub_le {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) (j : ℕ) (σ : PermSample k) :
    |martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k) (j + 1) σ -
      martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k) j σ| ≤ 2 := by
  rw [martingalePart_revCumSum_sub_eq]
  have h1 : |revInc d ℋ w h j σ| ≤ 1 := abs_revInc_le_one d ℋ w h j σ
  have h2 : |(permUnif k)[revInc d ℋ w h j | revFiltration k j] σ| ≤ 1 := by
    by_cases hj : j ≤ 2 * k
    · rw [condExp_revFiltration_apply hj]
      let m : ℕ := 2 * k - j; let N : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
      have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      calc |N⁻¹ * ∑ τ : Equiv.Perm (Fin m), revInc d ℋ w h j ⟨σ.perm * extendPerm (by omega) τ⟩|
          = N⁻¹ * |∑ τ : Equiv.Perm (Fin m),
              revInc d ℋ w h j ⟨σ.perm * extendPerm (by omega) τ⟩| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        _ ≤ N⁻¹ * ∑ τ : Equiv.Perm (Fin m), |revInc d ℋ w h j ⟨σ.perm * extendPerm (by omega) τ⟩| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ N⁻¹ * ∑ _τ : Equiv.Perm (Fin m), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ abs_revInc_le_one d ℋ w h j _)
              (inv_nonneg.mpr hN_pos.le)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hN_pos.ne']
    · have hjk : ¬(j < k) := by omega
      have hfn : revInc d ℋ w h j = 0 := by ext σ'; simp [revInc, hjk]
      rw [hfn, condExp_zero, Pi.zero_apply, abs_zero]; exact zero_le_one
  calc |revInc d ℋ w h j σ - (permUnif k)[revInc d ℋ w h j | revFiltration k j] σ|
      ≤ |revInc d ℋ w h j σ| + |(permUnif k)[revInc d ℋ w h j | revFiltration k j] σ| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private lemma condExp_martingalePart_inc_sq_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hvc : HasBinaryVCDimLe ℋ d)
    (w : Fin (2 * k) → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh_mem : h ∈ ℋ)
    (j : ℕ) (σ₀ : PermSample k) :
    (permUnif k)[fun σ ↦ ‖martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k)
      (j + 1) σ - martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k) j σ‖ ^ 2 |
      revFiltration k j] σ₀ ≤
      2 * (empErrCount w h : ℝ) / k +
        120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k + 7202 * (d : ℝ) / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp_rw [Real.norm_eq_abs, sq_abs, martingalePart_revCumSum_sub_eq]
  by_cases hj : j < k
  · rw [condExp_revFiltration_apply (by omega : j ≤ 2 * k)]
    let r : Fin k := ⟨k - 1 - j, by omega⟩; let m' : ℕ := k + r.1
    have hm : m' + 1 = 2 * k - j := by dsimp [m', r]; omega
    let S₀ : Fin (m' + 1) → 𝒳 × ℤˣ := fun a ↦ w (σ₀.perm ⟨a.1, by omega⟩)
    let c : ℝ := (permUnif k)[revInc d ℋ w h j | revFiltration k j] σ₀
    have hc_const : ∀ τ : Equiv.Perm (Fin (2 * k - j)),
        (permUnif k)[revInc d ℋ w h j | revFiltration k j]
          ⟨σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ⟩ = c := fun τ ↦ by
      dsimp only [c]
      rw [condExp_revFiltration_apply (by omega : j ≤ 2 * k),
        condExp_revFiltration_apply (by omega : j ≤ 2 * k)]; congr 1
      have hmul : ∀ α : Equiv.Perm (Fin (2 * k - j)),
          extendPerm (by omega : 2 * k - j ≤ 2 * k) τ *
            extendPerm (by omega : 2 * k - j ≤ 2 * k) α =
          extendPerm (by omega : 2 * k - j ≤ 2 * k) (τ * α) := fun α ↦ by
        ext x; by_cases hx : x.1 < 2 * k - j
        · have hα : (α ⟨x.1, hx⟩).1 < 2 * k - j := (α ⟨x.1, hx⟩).isLt
          simp [Equiv.Perm.mul_apply, extendPerm_apply_lt _ _, hx, hα]
        · simp [Equiv.Perm.mul_apply, extendPerm_apply_ge _ _, not_lt.mp hx]
      simp_rw [mul_assoc, hmul]
      exact Equiv.sum_comp (Equiv.mulLeft τ)
        (fun α ↦ revInc d ℋ w h j ⟨σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) α⟩)
    have hterm : ∀ τ : Equiv.Perm (Fin (2 * k - j)),
        (revInc d ℋ w h j ⟨σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ⟩ -
          (permUnif k)[revInc d ℋ w h j | revFiltration k j]
            ⟨σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ⟩) ^ 2 =
          (looInc d ℋ S₀ h (finCastPerm hm.symm τ (Fin.last m')) - c) ^ 2 := fun τ ↦ by
      rw [hc_const τ]; congr 1
      have hinc : revInc d ℋ w h j ⟨σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ⟩ =
          seqExcessLoss d ℋ r
            (w ∘ ⇑(σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ)) h := by
        simp only [revInc, hj, ↓reduceDIte]; rfl
      rw [hinc]; have heq := seqExcessLoss_mul_extendPerm d ℋ hj w h σ₀ τ
      dsimp only [r, m', S₀] at heq ⊢; exact congrArg (· - c) heq
    let ePerm : Equiv.Perm (Fin (2 * k - j)) ≃ Equiv.Perm (Fin (m' + 1)) :=
      Equiv.permCongr (finCongr hm.symm)
    have hsum_perm : ∑ τ : Equiv.Perm (Fin (2 * k - j)),
        (revInc d ℋ w h j ⟨σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ⟩ -
          (permUnif k)[revInc d ℋ w h j | revFiltration k j]
            ⟨σ₀.perm * extendPerm (by omega : 2 * k - j ≤ 2 * k) τ⟩) ^ 2 =
        ∑ τ' : Equiv.Perm (Fin (m' + 1)), (looInc d ℋ S₀ h (τ' (Fin.last m')) - c) ^ 2 := by
      calc _ = ∑ τ : Equiv.Perm (Fin (2 * k - j)),
              (looInc d ℋ S₀ h (finCastPerm hm.symm τ (Fin.last m')) - c) ^ 2 :=
            Finset.sum_congr rfl fun τ _ ↦ hterm τ
        _ = ∑ τ' : Equiv.Perm (Fin (m' + 1)),
              (looInc d ℋ S₀ h (finCastPerm hm.symm (ePerm.symm τ') (Fin.last m')) - c) ^ 2 :=
            (Equiv.sum_comp ePerm.symm _).symm
        _ = ∑ τ' : Equiv.Perm (Fin (m' + 1)), (looInc d ℋ S₀ h (τ' (Fin.last m')) - c) ^ 2 :=
            Finset.sum_congr rfl fun τ' _ ↦ by
              have hτ'_eq : finCastPerm hm.symm (ePerm.symm τ') = τ' := Equiv.apply_symm_apply _ τ'
              rw [hτ'_eq]
    rw [Fintype.card_congr ePerm, hsum_perm,
      perm_avg_last_eq (fun i : Fin (m' + 1) ↦ (looInc d ℋ S₀ h i - c) ^ 2)]
    let M : ℝ := ((m' + 1 : ℕ) : ℝ); have hM_pos : 0 < M := by positivity
    have hc_eq : c = M⁻¹ * ∑ i : Fin (m' + 1), looInc d ℋ S₀ h i :=
      condExp_revInc_lt d ℋ hj w h σ₀
    have hsum_x : ∑ i : Fin (m' + 1), looInc d ℋ S₀ h i = M * c := by
      rw [hc_eq, mul_inv_cancel_left₀ hM_pos.ne']
    have hvar_id : ∑ i : Fin (m' + 1), (looInc d ℋ S₀ h i - c) ^ 2 =
        (∑ i : Fin (m' + 1), (looInc d ℋ S₀ h i) ^ 2) - M * c ^ 2 := by
      have hexp : ∀ i : Fin (m' + 1), (looInc d ℋ S₀ h i - c) ^ 2 =
          (looInc d ℋ S₀ h i) ^ 2 - 2 * c * looInc d ℋ S₀ h i + c ^ 2 := fun i ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_x]; change _ - 2 * c * (M * c) + M * c ^ 2 = _; ring
    have hvar_le : M⁻¹ * ∑ i : Fin (m' + 1), (looInc d ℋ S₀ h i - c) ^ 2 ≤
        M⁻¹ * ∑ i : Fin (m' + 1), (looInc d ℋ S₀ h i) ^ 2 := by
      rw [hvar_id]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c]) (inv_nonneg.mpr hM_pos.le)
    let ι : Fin (m' + 1) ↪ Fin (2 * k) :=
      ⟨fun a ↦ σ₀.perm ⟨a.1, by omega⟩, fun a b hab ↦
        Fin.ext (congrArg (Fin.val : Fin (2 * k) → ℕ) (σ₀.perm.injective hab))⟩
    exact hvar_le.trans (looInc_sq_mean_le hℋ hd hk (by omega) hvc w S₀
      (empErrCount_sub_le w h ι) hh_mem)
  · have hfn : revInc d ℋ w h j = 0 := by ext σ; simp [revInc, hj]
    have hzero : (fun σ : PermSample k ↦
        (revInc d ℋ w h j σ - (permUnif k)[revInc d ℋ w h j | revFiltration k j] σ) ^ 2) = 0 := by
      ext σ; simp [hfn]
    rw [hzero, condExp_zero, Pi.zero_apply]; positivity

private lemma predictableQuadVariation_revMartingale_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)}
    (hℋ : ℋ.Nonempty) {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hvc : HasBinaryVCDimLe ℋ d)
    (w : Fin (2 * k) → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh_mem : h ∈ ℋ) (σ₀ : PermSample k) :
    predictableQuadVariation
      (martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k))
      (revFiltration k) (permUnif k) k σ₀ ≤
      2 * (empErrCount w h : ℝ) +
        120 * √((d : ℝ) * (empErrCount w h : ℝ)) + 7202 * (d : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [predictableQuadVariation_def]
  calc ∑ j ∈ Finset.range k,
        (permUnif k)[fun σ ↦ ‖martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k)
          (j + 1) σ - martingalePart (revCumSum d ℋ w h) (revFiltration k) (permUnif k) j σ‖ ^ 2 |
          revFiltration k j] σ₀
      ≤ ∑ _j ∈ Finset.range k,
          (2 * (empErrCount w h : ℝ) / k +
            120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k + 7202 * (d : ℝ) / k) :=
        Finset.sum_le_sum fun j _ ↦ condExp_martingalePart_inc_sq_le hℋ hd hk hvc w hh_mem j σ₀
    _ = (k : ℝ) * (2 * (empErrCount w h : ℝ) / k +
          120 * √((d : ℝ) * (empErrCount w h : ℝ)) / k + 7202 * (d : ℝ) / k) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 2 * (empErrCount w h : ℝ) +
          120 * √((d : ℝ) * (empErrCount w h : ℝ)) + 7202 * (d : ℝ) := by field_simp [hk_pos.ne']

private lemma freedman_rate_algebra {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {L E bδ : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) (hbδ : 0 < bδ)
    (hbin : (k : ℝ)⁻¹ * E ≤ 3 * (L + bδ / k)) :
    let R : ℝ := √(L * ((d : ℝ) + bδ) / k) + ((d : ℝ) + bδ) / k
    let V₀ : ℝ := 2 * E + 120 * √((d : ℝ) * E) + 7202 * (d : ℝ)
    let ε : ℝ := √(2 * V₀ * bδ) + (4 / 3) * bδ
    (k : ℝ)⁻¹ * (ε + 120 * √((d : ℝ) * E) + 7202 * (d : ℝ)) ≤ 8200 * R := by
  intro R V₀ ε
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hdet := deterministic_rate_algebra hd hk hL hE hbδ hbin; dsimp only at hdet
  have hbk_le : bδ / k ≤ R := by
    have h1 : bδ / k ≤ ((d : ℝ) + bδ) / k := div_le_div_of_nonneg_right (by linarith) hk_pos.le
    dsimp only [R]; linarith [Real.sqrt_nonneg (L * ((d : ℝ) + bδ) / k)]
  have hLbk_le : L * (bδ / k) ≤ R ^ 2 := by
    have h1 : L * (bδ / k) ≤ L * ((d : ℝ) + bδ) / k := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hL) hk_pos.le
    have h2 : L * ((d : ℝ) + bδ) / k = (√(L * ((d : ℝ) + bδ) / k)) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    have h3 : √(L * ((d : ℝ) + bδ) / k) ≤ R := by
      dsimp only [R]; linarith [div_nonneg (by positivity : 0 ≤ (d : ℝ) + bδ) hk_pos.le]
    nlinarith [Real.sqrt_nonneg (L * ((d : ℝ) + bδ) / k)]
  have hV_div : V₀ / k ≤ 6 * L + 6 * (bδ / k) + 8000 * R := by
    have hE_div : E / k ≤ 3 * L + 3 * (bδ / k) := by rw [div_eq_inv_mul]; linarith
    have hV_split : V₀ / k = 2 * (E / k) + (120 * √((d : ℝ) * E) / k + 7202 * (d : ℝ) / k) := by
      dsimp only [V₀]; ring
    linarith
  have hprod_le : 2 * (V₀ / k) * (bδ / k) ≤ (127 * R) ^ 2 := by
    have h1 : 2 * (V₀ / k) * (bδ / k) ≤ 2 * (6 * L + 6 * (bδ / k) + 8000 * R) * (bδ / k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_div zero_le_two)
        (div_nonneg hbδ.le hk_pos.le)
    have h2 : 2 * (6 * L + 6 * (bδ / k) + 8000 * R) * (bδ / k) =
        12 * (L * (bδ / k)) + 12 * (bδ / k) ^ 2 + 16000 * (R * (bδ / k)) := by ring
    have h3 : (bδ / k) ^ 2 ≤ R ^ 2 := by nlinarith [div_nonneg hbδ.le hk_pos.le]
    have h4 : R * (bδ / k) ≤ R ^ 2 := by nlinarith [div_nonneg hbδ.le hk_pos.le]
    have hsq127 : (127 * R) ^ 2 = 16129 * R ^ 2 := by ring
    have hR2_nn : 0 ≤ R ^ 2 := sq_nonneg R
    linarith
  have hε_div : (k : ℝ)⁻¹ * ε ≤ 129 * R := by
    have h1 : (k : ℝ)⁻¹ * ε = √(2 * (V₀ / k) * (bδ / k)) + (4 / 3) * (bδ / k) := by
      dsimp only [ε]
      have hsq : √(2 * V₀ * bδ) / k = √(2 * (V₀ / k) * (bδ / k)) := by
        calc √(2 * V₀ * bδ) / k = √(2 * V₀ * bδ) / √((k : ℝ) ^ 2) := by rw [Real.sqrt_sq hk_pos.le]
          _ = √(2 * V₀ * bδ / (k : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
          _ = √(2 * (V₀ / k) * (bδ / k)) := by congr 1; field_simp [hk_pos.ne']
      calc (k : ℝ)⁻¹ * (√(2 * V₀ * bδ) + 4 / 3 * bδ)
          = √(2 * V₀ * bδ) / k + (4 / 3) * (bδ / k) := by ring
        _ = √(2 * (V₀ / k) * (bδ / k)) + (4 / 3) * (bδ / k) := by rw [hsq]
    have h2 : √(2 * (V₀ / k) * (bδ / k)) ≤ 127 * R := by
      calc √(2 * (V₀ / k) * (bδ / k)) ≤ √((127 * R) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = 127 * R := Real.sqrt_sq (by linarith)
    linarith
  have htail_div : (k : ℝ)⁻¹ * (120 * √((d : ℝ) * E) + 7202 * (d : ℝ)) ≤ 8000 * R := by
    have heq : (k : ℝ)⁻¹ * (120 * √((d : ℝ) * E) + 7202 * (d : ℝ)) =
        120 * √((d : ℝ) * E) / k + 7202 * (d : ℝ) / k := by ring
    linarith
  calc (k : ℝ)⁻¹ * (ε + 120 * √((d : ℝ) * E) + 7202 * (d : ℝ))
      = (k : ℝ)⁻¹ * ε + (k : ℝ)⁻¹ * (120 * √((d : ℝ) * E) + 7202 * (d : ℝ)) := by ring
    _ ≤ 129 * R + 8000 * R := add_le_add hε_div htail_div
    _ ≤ 8200 * R := by linarith

private lemma revCumSum_k_eq_sum_fin {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (w : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) (σ : PermSample k) :
    revCumSum d ℋ w h k σ = ∑ r : Fin k, seqExcessLoss d ℋ r (w ∘ σ.perm) h := by
  rw [revCumSum]
  refine Finset.sum_bij (fun j hj ↦ (⟨k - 1 - j, by rw [Finset.mem_range] at hj; omega⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb heq ↦ by
      rw [Finset.mem_range] at ha hb
      have h1 : k - 1 - a = k - 1 - b := congrArg Fin.val heq; omega)
    (fun r _ ↦ ⟨k - 1 - r.1, Finset.mem_range.mpr (by omega), by ext; dsimp only; omega⟩)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; simp [revInc, hj])

private lemma permUnif_reverse_freedman_bound {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hvc : HasBinaryVCDimLe ℋ d)
    (w : Fin (2 * k) → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh_mem : h ∈ ℋ)
    {L δ : ℝ} (hL : 0 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbin : (k : ℝ)⁻¹ * (empErrCount w h : ℝ) ≤ 3 * (L + Real.log (1 / δ) / k)) :
    1 - δ ≤ (permUnif k).real {σ : PermSample k |
      (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (w ∘ σ.perm) h) 0 ≤
        8200 * (√(L * ((d : ℝ) + Real.log (1 / δ)) / k) +
          ((d : ℝ) + Real.log (1 / δ)) / k)} := by
  let A := revCumSum d ℋ w h; let M := martingalePart A (revFiltration k) (permUnif k)
  have hM : Martingale M (revFiltration k) (permUnif k) :=
    martingale_martingalePart (stronglyAdapted_revCumSum d ℋ w h) (fun _ ↦ Integrable.of_finite)
  have hM0 : M 0 =ᵐ[permUnif k] 0 := ae_of_all _ fun σ ↦ by simp [M, A, revCumSum]
  have hL2 : ∀ n, MemLp (M n) 2 (permUnif k) := fun n ↦
    MemLp.of_bound Integrable.of_finite.aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun σ ↦ ‖M n σ‖)
      (ae_of_all _ fun σ ↦ Finset.le_sup' (fun σ' ↦ ‖M n σ'‖) (Finset.mem_univ σ))
  have hb : ∀ j, ∀ᵐ σ ∂(permUnif k), M (j + 1) σ - M j σ ≤ 2 := fun j ↦
    ae_of_all _ fun σ ↦ (le_abs_self _).trans (abs_martingalePart_revCumSum_sub_le d ℋ w h j σ)
  let E : ℝ := (empErrCount w h : ℝ); let bδ : ℝ := Real.log (1 / δ)
  have hbδ : 0 < bδ := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let V₀ : ℝ := 2 * E + 120 * √((d : ℝ) * E) + 7202 * (d : ℝ)
  have hV₀_pos : 0 < V₀ := by dsimp only [V₀]; positivity
  let ε : ℝ := √(2 * V₀ * bδ) + (4 / 3) * bδ
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hfreedman := hM.supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
    hM0 hL2 zero_le_two hb hε_nn hV₀_pos
  have hexp_le : Real.exp (-ε ^ 2 / (2 * (V₀ + 2 * ε / 3))) ≤ δ := by
    have hden_pos : 0 < 2 * (V₀ + 2 * ε / 3) := by linarith
    have hexp1 : -ε ^ 2 / (2 * (V₀ + 2 * ε / 3)) ≤ -bδ := by
      rw [div_le_iff₀ hden_pos, neg_mul, neg_le_neg_iff]
      have hsq : ε ^ 2 = 2 * V₀ * bδ + (8 / 3) * bδ * √(2 * V₀ * bδ) + (16 / 9) * bδ ^ 2 := by
        dsimp only [ε]
        calc (√(2 * V₀ * bδ) + 4 / 3 * bδ) ^ 2
            = (√(2 * V₀ * bδ)) ^ 2 + (8 / 3) * bδ * √(2 * V₀ * bδ) + (16 / 9) * bδ ^ 2 := by ring
          _ = 2 * V₀ * bδ + (8 / 3) * bδ * √(2 * V₀ * bδ) + (16 / 9) * bδ ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]
      have hlin : 2 * (V₀ + 2 * ε / 3) * bδ =
          2 * V₀ * bδ + (4 / 3) * bδ * √(2 * V₀ * bδ) + (16 / 9) * bδ ^ 2 := by dsimp only [ε]; ring
      have hsqrt_nn : 0 ≤ bδ * √(2 * V₀ * bδ) := mul_nonneg hbδ.le (Real.sqrt_nonneg _)
      linarith
    calc Real.exp (-ε ^ 2 / (2 * (V₀ + 2 * ε / 3))) ≤ Real.exp (-bδ) := Real.exp_le_exp.mpr hexp1
      _ = δ := by dsimp only [bδ]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  let R : ℝ := √(L * ((d : ℝ) + bδ) / k) + ((d : ℝ) + bδ) / k
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  let good : Set (PermSample k) := {σ |
    (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (w ∘ σ.perm) h) 0 ≤ 8200 * R}
  let bad : Set (PermSample k) :=
    {σ | ∃ n : ℕ, ε ≤ M n σ ∧
      predictableQuadVariation M (revFiltration k) (permUnif k) n σ ≤ V₀}
  have hsub : goodᶜ ⊆ bad := fun σ hσ ↦ by
    simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_le] at hσ
    refine ⟨k, ?_, predictableQuadVariation_revMartingale_le hℋ hd hk hvc w hh_mem σ⟩
    by_contra hlt; push Not at hlt
    have hA_eq : A k σ = M k σ + predictablePart A (revFiltration k) (permUnif k) k σ := by
      simp [M, martingalePart]
    have hA_le : A k σ ≤ ε + 120 * √((d : ℝ) * E) + 7202 * (d : ℝ) := by
      have hpp := predictablePart_revCumSum_le hℋ hd hk hvc w hh_mem σ; dsimp only [A, E]; linarith
    have hrate := freedman_rate_algebra hd hk hL (Nat.cast_nonneg _) hbδ hbin; dsimp only at hrate
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hdiv_le : (k : ℝ)⁻¹ * A k σ ≤ 8200 * R :=
      (mul_le_mul_of_nonneg_left hA_le (inv_nonneg.mpr hk_pos.le)).trans hrate
    rw [(revCumSum_k_eq_sum_fin d ℋ w h σ).symm] at hσ
    have hmax_le : (k : ℝ)⁻¹ * max (A k σ) 0 ≤ 8200 * R := by
      by_cases hA0 : 0 ≤ A k σ
      · rwa [max_eq_left hA0]
      · rw [max_eq_right (not_le.mp hA0).le, mul_zero]; positivity
    linarith
  have huniv : (1 : ℝ) ≤ (permUnif k).real good + (permUnif k).real bad := by
    calc (1 : ℝ) = (permUnif k).real Set.univ := probReal_univ.symm
      _ ≤ (permUnif k).real (good ∪ goodᶜ) := measureReal_mono fun _ _ ↦ em _
      _ ≤ (permUnif k).real good + (permUnif k).real goodᶜ := measureReal_union_le good goodᶜ
      _ ≤ (permUnif k).real good + (permUnif k).real bad :=
          add_le_add le_rfl (measureReal_mono (μ := permUnif k) hsub)
  have hbad_le : (permUnif k).real bad ≤ δ := hfreedman.trans hexp_le
  change 1 - δ ≤ (permUnif k).real good; linarith

end ReversePermutationMartingale

/-! ### 3. Reverse Martingale Concentration Bound (`\Cref{lem:reverse}`) -/

section MainTheorem

private lemma map_pi_eq_measure_pi
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Fin m → Ω → 𝒳 × ℤˣ) (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : iIndepFun W μ) (hW_law : ∀ i, μ.map (W i) = P) :
    μ.map (fun ω (i : Fin m) ↦ W i ω) = Measure.pi (fun _ : Fin m ↦ P) := by
  have h1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hW_meas i).aemeasurable).mp hW_indep
  simpa only [hW_law] using h1

private lemma measure_map_comp_equiv
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Fin m → Ω → 𝒳 × ℤˣ) (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : iIndepFun W μ) (hW_law : ∀ i, μ.map (W i) = P)
    (σ : Equiv.Perm (Fin m)) {S : Set (Fin m → 𝒳 × ℤˣ)} (hS : MeasurableSet S) :
    μ {ω | (fun i ↦ W (σ i) ω) ∈ S} = μ {ω | (fun i ↦ W i ω) ∈ S} := by
  let e : (Fin m → 𝒳 × ℤˣ) ≃ᵐ (Fin m → 𝒳 × ℤˣ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ 𝒳 × ℤˣ) σ.symm
  have hcomp : (fun ω (i : Fin m) ↦ W (σ i) ω) = e ∘ (fun ω (i : Fin m) ↦ W i ω) := by
    funext ω i
    simp [Function.comp_apply, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hW_pi : Measurable (fun ω (i : Fin m) ↦ W i ω) := Measurable.of_eval hW_meas
  have hmap_eq : μ.map (fun ω (i : Fin m) ↦ W (σ i) ω) = μ.map (fun ω (i : Fin m) ↦ W i ω) := by
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hW_pi.aemeasurable,
      map_pi_eq_measure_pi P μ W hW_meas hW_indep hW_law]
    exact Measure.pi_map_piCongrLeft σ.symm (fun _ : Fin m ↦ P)
  have h1 := Measure.map_apply (μ := μ) (Measurable.of_eval fun i ↦ hW_meas (σ i)) hS
  have h2 := Measure.map_apply (μ := μ) hW_pi hS
  change μ ((fun ω (i : Fin m) ↦ W (σ i) ω) ⁻¹' S) = μ ((fun ω (i : Fin m) ↦ W i ω) ⁻¹' S)
  rw [← h1, ← h2, hmap_eq]

/-- **Reverse martingale concentration bound (`\Cref{lem:reverse}`, `\eqref{eq:reverse-bound}`)**:
for `1 ≤ d`, `1 ≤ k`, a nonempty VC class `ℋ` of VC dimension at most `d` with countable trace,
`h ∈ ℋ`, `2 * k` i.i.d. observations `Z_i` with law `P`, and `0 < δ ≤ 1 / 3`, with probability at
least `1 - 2 * δ`, the positive part of the average sequential excess loss satisfies
$\frac{1}{k} \max\{\sum_{r=1}^k \Delta_r(h), 0\} \le
8200 \left(\sqrt{\frac{L(h)(d + \log(1/\delta))}{k}} + \frac{d + \log(1/\delta)}{k}\right)$. -/
theorem measureReal_max_sum_seqExcessLoss_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (hvc : HasBinaryVCDimLe ℋ d)
    {k : ℕ} (hk : 1 ≤ k) {h : 𝒳 → ℤˣ} (hh_mem : h ∈ ℋ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin (2 * k) → Ω → 𝒳 × ℤˣ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ) (hZ_law : ∀ i, μ.map (Z i) = P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    1 - 2 * δ ≤ μ.real {ω |
      (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r (fun i ↦ Z i ω) h) 0 ≤
        8200 * (√(binaryRisk P h * ((d : ℝ) + Real.log (1 / δ)) / k) +
          ((d : ℝ) + Real.log (1 / δ)) / k)} := by
  have hδ_lt1 : δ < 1 := by linarith
  let L : ℝ := binaryRisk P h; let bδ : ℝ := Real.log (1 / δ)
  let B : ℝ := 8200 * (√(L * ((d : ℝ) + bδ) / k) + ((d : ℝ) + bδ) / k)
  let S : Set (Fin (2 * k) → 𝒳 × ℤˣ) :=
    {w | (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r w h) 0 ≤ B}
  have hS_meas : MeasurableSet S := by
    have hfn : Measurable (fun w : Fin (2 * k) → 𝒳 × ℤˣ ↦
        (k : ℝ)⁻¹ * max (∑ r : Fin k, seqExcessLoss d ℋ r w h) 0) :=
      measurable_const.mul ((Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_seqExcessLoss d hℋ_meas htr r (hℋ_meas h hh_mem)).max measurable_const)
    exact measurableSet_le hfn measurable_const
  let G_bin : Set Ω :=
    {ω | (k : ℝ)⁻¹ * (empErrCount (fun i ↦ Z i ω) h : ℝ) ≤ 3 * (L + bδ / k)}
  have hG_bin_meas : MeasurableSet G_bin := by
    have herr_eq : (fun ω ↦ (empErrCount (fun i ↦ Z i ω) h : ℝ)) =
        fun ω ↦ ∑ i : Fin (2 * k), if h (Z i ω).1 ≠ (Z i ω).2 then (1 : ℝ) else 0 :=
      funext fun ω ↦ empErrCount_cast_eq_sum (fun i ↦ Z i ω) h
    have herr_meas : Measurable (fun ω ↦ (empErrCount (fun i ↦ Z i ω) h : ℝ)) := by
      rw [herr_eq]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_
        measurable_const measurable_const
      exact measurableSet_units_int_ne
        ((hℋ_meas h hh_mem).comp (measurable_fst.comp (hZ_meas i)))
        (measurable_snd.comp (hZ_meas i))
    exact measurableSet_le (measurable_const.mul herr_meas) measurable_const
  let ν : Measure (PermSample k) := permUnif k
  let G_rev : Set (Ω × PermSample k) := {p | (fun i ↦ Z (p.2.perm i) p.1) ∈ S}
  have hG_rev_meas : MeasurableSet G_rev := by
    have hmap : Measurable (fun p : Ω × PermSample k ↦
        fun i : Fin (2 * k) ↦ Z (p.2.perm i) p.1) :=
      Measurable.of_eval fun i ↦
        measurable_from_prod_countable_left
          (f := fun p : Ω × PermSample k ↦ Z (p.2.perm i) p.1)
          (fun σ : PermSample k ↦ hZ_meas (σ.perm i))
    exact hS_meas.preimage hmap
  have hslice_ω : ∀ ω ∈ G_bin,
      ENNReal.ofReal (1 - δ) ≤ ν {σ : PermSample k | (ω, σ) ∈ G_rev} := by
    intro ω hω
    have hreal := permUnif_reverse_freedman_bound hℋ hd hk hvc (fun i ↦ Z i ω) hh_mem
      (binaryRisk_nonneg P h) hδ0 hδ_lt1 hω
    have hof := ENNReal.ofReal_le_ofReal hreal; rwa [ofReal_measureReal] at hof
  have hprod_ge : ENNReal.ofReal (1 - δ) * μ G_bin ≤ (μ.prod ν) G_rev := by
    rw [Measure.prod_apply hG_rev_meas]
    calc ENNReal.ofReal (1 - δ) * μ G_bin
        = ∫⁻ _ω in G_bin, ENNReal.ofReal (1 - δ) ∂μ := (setLIntegral_const G_bin _).symm
      _ ≤ ∫⁻ ω in G_bin, ν {σ | (ω, σ) ∈ G_rev} ∂μ :=
          setLIntegral_mono' hG_bin_meas hslice_ω
      _ ≤ ∫⁻ ω, ν {σ | (ω, σ) ∈ G_rev} ∂μ := setLIntegral_le_lintegral G_bin _
  have hprod_eq : (μ.prod ν) G_rev = μ {ω | (fun i ↦ Z i ω) ∈ S} := by
    rw [Measure.prod_apply_symm hG_rev_meas]
    have hslice_σ : ∀ σ : PermSample k,
        μ ((Prod.mk · σ) ⁻¹' G_rev) = μ {ω | (fun i ↦ Z i ω) ∈ S} := fun σ ↦
      measure_map_comp_equiv P μ Z hZ_meas hZ_indep hZ_law σ.perm hS_meas
    simp_rw [hslice_σ, lintegral_const, measure_univ, mul_one]
  rw [hprod_eq] at hprod_ge
  have hreal_ge : (1 - δ) * μ.real G_bin ≤ μ.real {ω | (fun i ↦ Z i ω) ∈ S} := by
    have hto := ENNReal.toReal_mono (measure_ne_top μ _) hprod_ge
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hto
  have hbin_ge : 1 - δ ≤ μ.real G_bin :=
    measureReal_empErrCount_two_mul_le P hk (hℋ_meas h hh_mem) μ Z
      hZ_meas hZ_indep hZ_law hδ0 hδ_lt1
  have hsq_ge : 1 - 2 * δ ≤ (1 - δ) * (1 - δ) := by nlinarith
  have hmul_ge : (1 - δ) * (1 - δ) ≤ (1 - δ) * μ.real G_bin :=
    mul_le_mul_of_nonneg_left hbin_ge (by linarith)
  exact hsq_ge.trans (hmul_ge.trans hreal_ge)

end MainTheorem

end

end Papers.arxiv_2608_06363
