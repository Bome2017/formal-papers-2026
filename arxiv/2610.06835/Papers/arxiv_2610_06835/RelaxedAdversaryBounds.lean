module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06835.RelaxedAdversary

/-!
# Relaxed Distributional Adversary Method: Comparison and PSD Repair (Section 6.1.2)

This file formalizes Section 6.1.2 of *Distributional Quantum Query Complexity*
(Ben-David & Ebtehaj, arXiv:2610.06835):

- `adv_ge_radv_func` and `adv_ge_radv_decision`: lower bounding `Adv` by `rAdv`.
- `radv_psd_repair` (`lem:radv-psd-repair`): repairing a relaxed Hermitian target into a pair of
  Gram matrices `(Ĵ, Ψ̂)` preserving `distGamma2` and controlling fidelity to `(J, A_f)`.
- `canConvert_retarget_from_allOnes`: retargeting a state-conversion algorithm to start from `J`.
- `radv_upperbound` (`prop:radv-upperbound`) and `radv_query_comparison_func` /
  `radv_query_comparison_decision` (`cor:radv-query-comparison`): algorithmic upper bound and
  two-sided comparison with distributional quantum query complexity.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix Cslib.Quantum

namespace Papers.arxiv_2610_06835

public section

/-! ### Elementary Jensen inequality for `t ↦ 1 / √t` -/

private lemma inv_sqrt_expectation_le {Dom : Type*} [Fintype Dom]
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {d : Dom → ℝ} (hd : ∀ x, 0 < d x) :
    1 / Real.sqrt (∑ x : Dom, μ x * d x) ≤ ∑ x : Dom, μ x / Real.sqrt (d x) := by
  set A : ℝ := ∑ x : Dom, μ x / Real.sqrt (d x)
  set B : ℝ := ∑ x : Dom, μ x * d x
  have hA_pos : 0 < A := by
    have hex : ∃ x₀ : Dom, 0 < μ x₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ x : Dom, μ x = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (hμ.1 x)
      linarith [hμ.2]
    obtain ⟨x₀, hx₀⟩ := hex
    have hterm : 0 < μ x₀ / Real.sqrt (d x₀) :=
      div_pos hx₀ (Real.sqrt_pos.mpr (hd x₀))
    have hle : μ x₀ / Real.sqrt (d x₀) ≤ A :=
      Finset.single_le_sum (fun x _ => div_nonneg (hμ.1 x) (Real.sqrt_nonneg _))
        (Finset.mem_univ x₀)
    linarith
  have hB_pos : 0 < B := by
    have hex : ∃ x₀ : Dom, 0 < μ x₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ x : Dom, μ x = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (hμ.1 x)
      linarith [hμ.2]
    obtain ⟨x₀, hx₀⟩ := hex
    have hle : μ x₀ * d x₀ ≤ B :=
      Finset.single_le_sum (fun x _ => mul_nonneg (hμ.1 x) (le_of_lt (hd x)))
        (Finset.mem_univ x₀)
    linarith [mul_pos hx₀ (hd x₀)]
  have hamgm : ∀ (s u : ℝ), 0 < s → 0 < u → 3 ≤ 2 * (1 / (s * u)) + s ^ 2 * u ^ 2 := by
    intro s u hs hu
    set t : ℝ := s * u
    have ht : 0 < t := mul_pos hs hu
    have h1 : 0 ≤ (t - 1) ^ 2 * (t + 2) := by nlinarith
    have h2 : 3 * t ≤ 2 + t ^ 3 := by linarith
    have h3 : (3 : ℝ) ≤ (2 + t ^ 3) / t := (le_div_iff₀ ht).mpr h2
    have h4 : (2 + t ^ 3) / t = 2 * (1 / (s * u)) + s ^ 2 * u ^ 2 := by
      simp only [t]; field_simp
    linarith
  set s : ℝ := (A / B) ^ ((1 : ℝ) / 3)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hA_pos hB_pos) _
  have hsum_ineq : 3 ≤ 2 * (1 / s) * A + s ^ 2 * B := by
    have hpt : ∀ x : Dom, 3 * μ x ≤
        μ x * (2 * (1 / (s * Real.sqrt (d x))) + s ^ 2 * d x) := fun x => by
      have hu : 0 < Real.sqrt (d x) := Real.sqrt_pos.mpr (hd x)
      have h := hamgm s (Real.sqrt (d x)) hs_pos hu
      rw [Real.sq_sqrt (le_of_lt (hd x))] at h
      nlinarith [hμ.1 x]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    have hL : ∑ x : Dom, 3 * μ x = 3 := by rw [← Finset.mul_sum, hμ.2, mul_one]
    have hR : ∑ x : Dom, μ x * (2 * (1 / (s * Real.sqrt (d x))) + s ^ 2 * d x) =
        2 * (1 / s) * A + s ^ 2 * B := by
      have hexp : ∀ x : Dom,
          μ x * (2 * (1 / (s * Real.sqrt (d x))) + s ^ 2 * d x) =
            2 * (1 / s) * (μ x / Real.sqrt (d x)) + s ^ 2 * (μ x * d x) := fun x => by
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    linarith
  have hs3 : s ^ 3 = A / B := by
    have h1 : s ^ 3 = ((A / B) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by norm_cast
    rw [h1, ← Real.rpow_mul (le_of_lt (div_pos hA_pos hB_pos))]
    norm_num
  have hterm_eq : 2 * (1 / s) * A + s ^ 2 * B = 3 * (s ^ 2 * B) := by
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hB_ne : B ≠ 0 := ne_of_gt hB_pos
    have hA_eq : A = s ^ 3 * B := by rw [hs3]; field_simp
    rw [hA_eq]; field_simp; ring
  have hs2B_ge : 1 ≤ s ^ 2 * B := by linarith
  have hcube : 1 ≤ (s ^ 2 * B) ^ 3 := by
    have h1 : (1 : ℝ) ^ 3 ≤ (s ^ 2 * B) ^ 3 := pow_le_pow_left₀ zero_le_one hs2B_ge 3
    simpa using h1
  have hA2B : 1 ≤ A ^ 2 * B := by
    have heq : (s ^ 2 * B) ^ 3 = A ^ 2 * B := by
      have hB_ne : B ≠ 0 := ne_of_gt hB_pos
      calc (s ^ 2 * B) ^ 3 = (s ^ 3) ^ 2 * B ^ 3 := by ring
        _ = (A / B) ^ 2 * B ^ 3 := by rw [hs3]
        _ = A ^ 2 * B := by field_simp
    linarith
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos)]
  have hsq : (1 : ℝ) ^ 2 ≤ (A * Real.sqrt B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hB_pos)]; linarith
  nlinarith [mul_nonneg (le_of_lt hA_pos) (Real.sqrt_nonneg B)]

/-! ### Comparing `distAdv` and `relaxedAdv` (Section 6.1.2) -/

section Comparison

variable {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Section 6.1.2 Proposition (functional case): for `0 ≤ ε ≤ 1/16`,
`rAdv_{4 √ε}^μ(f) / 2 ≤ Adv_ε^μ(f)`. -/
theorem adv_ge_radv_func [Fintype Ω] [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 16) :
    relaxedAdv inp f μ (4 * Real.sqrt ε) / 2 ≤ distAdv inp (fun x => {f x}) μ ε := by
  have hne : (validGramSet (fun x => {f x}) μ ε).Nonempty :=
    ⟨funcAgreeMat f, funcAgreeMat_mem_validGramSet f hμ hε0⟩
  obtain ⟨Ψ, hΨ_mem, hΨ_eq⟩ := distAdv_attained hinj hμ hne
  let Ψhat : Matrix Dom Dom ℂ := funcAgreeMat f + Ψ ⊙ funcDisagreeMat f
  have hΨhat_mem : Ψhat ∈ relaxedTargetSet f μ (4 * Real.sqrt ε) := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (funcAgreeMat_isGramMatrix f).1.isHermitian
      have h2 : (Ψ ⊙ funcDisagreeMat f).IsHermitian := by
        ext x y
        have hΨh := congr_fun (congr_fun hΨ_mem.1.1.isHermitian.eq x) y
        simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, funcDisagreeMat_apply,
          ] at hΨh ⊢
        by_cases h : f x = f y
        · rw [h]; simp
        · have h' : f y ≠ f x := Ne.symm h
          simp [h, h', hΨh]
      exact h1.add h2
    · ext x y
      simp only [Ψhat, Matrix.hadamard_apply, Matrix.add_apply, funcAgreeMat_apply,
        funcDisagreeMat_apply
        ]
      by_cases h : f x = f y <;> simp [h]
    · have heq : Ψhat ⊙ funcDisagreeMat f ⊙ distProj μ = Ψ ⊙ funcDisagreeMat f ⊙ distProj μ := by
        ext x y
        simp only [Ψhat, Matrix.hadamard_apply, Matrix.add_apply, funcAgreeMat_apply,
          funcDisagreeMat_apply
          ]
        by_cases h : f x = f y <;> simp [h]
      rw [heq]
      exact traceNorm_funcDisagree_le hμ (by linarith) hΨ_mem
  have hsub_eq : allOnes Dom - Ψhat = (allOnes Dom - Ψ) ⊙ funcDisagreeMat f := by
    ext x y
    simp only [Ψhat, Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply, allOnes_apply,
      funcAgreeMat_apply, funcDisagreeMat_apply]
    by_cases h : f x = f y <;> simp [h]
  have hdiag : ∀ x, (allOnes Dom - Ψ) x x = 0 := fun x => by simp [allOnes_apply, hΨ_mem.1.2 x]
  have hcov : FiltersCoverSupport μ (allOnes Dom - Ψ) (disagreeMat inp) := fun x y _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj hdiag x y h
  have hradv_le : relaxedAdv inp f μ (4 * Real.sqrt ε) ≤ 2 * distAdv inp (fun x => {f x}) μ ε := by
    calc relaxedAdv inp f μ (4 * Real.sqrt ε)
        ≤ distGamma2 μ (allOnes Dom - Ψhat) (disagreeMat inp) :=
          relaxedAdv_le_of_mem hinj hμ hΨhat_mem
      _ = distGamma2 μ ((allOnes Dom - Ψ) ⊙ funcDisagreeMat f) (disagreeMat inp) := by
          rw [hsub_eq]
      _ ≤ distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) * gamma2 (funcDisagreeMat f) :=
          distGamma2_hadamard_le hμ hcov
      _ ≤ distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) * 2 :=
          mul_le_mul_of_nonneg_left (gamma2_funcDisagreeMat_le_two f)
            (distGamma2_nonneg hμ hcov)
      _ = 2 * distAdv inp (fun x => {f x}) μ ε := by rw [hΨ_eq, mul_comm]
  linarith

/-- Section 6.1.2 Proposition (decision case): for `0 ≤ ε < 1/2`,
`rAdv_{2 √(ε(1-ε))}^μ(g) ≤ Adv_ε^μ(g)`. -/
theorem adv_ge_radv_decision
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (g : Dom → Bool) {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    relaxedAdv inp g μ (2 * Real.sqrt (ε * (1 - ε))) ≤ distAdv inp (fun x => {g x}) μ ε := by
  have hne : (validGramSet (fun x => {g x}) μ ε).Nonempty :=
    ⟨funcAgreeMat g, funcAgreeMat_mem_validGramSet g hμ hε0⟩
  obtain ⟨Ψ, hΨ_mem, hΨ_eq⟩ := distAdv_attained hinj hμ hne
  let Ψhat : Matrix Dom Dom ℂ := funcAgreeMat g + Ψ ⊙ funcDisagreeMat g
  have hΨhat_mem : Ψhat ∈ relaxedTargetSet g μ (2 * Real.sqrt (ε * (1 - ε))) := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (funcAgreeMat_isGramMatrix g).1.isHermitian
      have h2 : (Ψ ⊙ funcDisagreeMat g).IsHermitian := by
        ext x y
        have hΨh := congr_fun (congr_fun hΨ_mem.1.1.isHermitian.eq x) y
        simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, funcDisagreeMat_apply,
          ] at hΨh ⊢
        by_cases h : g x = g y
        · rw [h]; simp
        · have h' : g y ≠ g x := Ne.symm h
          simp [h, h', hΨh]
      exact h1.add h2
    · ext x y
      simp only [Ψhat, Matrix.hadamard_apply, Matrix.add_apply, funcAgreeMat_apply,
        funcDisagreeMat_apply
        ]
      by_cases h : g x = g y <;> simp [h]
    · have heq : Ψhat ⊙ funcDisagreeMat g ⊙ distProj μ = Ψ ⊙ funcDisagreeMat g ⊙ distProj μ := by
        ext x y
        simp only [Ψhat, Matrix.hadamard_apply, Matrix.add_apply, funcAgreeMat_apply,
          funcDisagreeMat_apply
          ]
        by_cases h : g x = g y <;> simp [h]
      rw [heq]
      exact traceNorm_decision_disagree_le hμ hε0 (le_of_lt hε1) hΨ_mem
  have hsub_eq : allOnes Dom - Ψhat = (allOnes Dom - Ψ) ⊙ funcDisagreeMat g := by
    ext x y
    simp only [Ψhat, Matrix.sub_apply, Matrix.add_apply, Matrix.hadamard_apply, allOnes_apply,
      funcAgreeMat_apply, funcDisagreeMat_apply]
    by_cases h : g x = g y <;> simp [h]
  have hdiag : ∀ x, (allOnes Dom - Ψ) x x = 0 := fun x => by simp [allOnes_apply, hΨ_mem.1.2 x]
  have hcov : FiltersCoverSupport μ (allOnes Dom - Ψ) (disagreeMat inp) := fun x y _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj hdiag x y h
  calc relaxedAdv inp g μ (2 * Real.sqrt (ε * (1 - ε)))
      ≤ distGamma2 μ (allOnes Dom - Ψhat) (disagreeMat inp) :=
        relaxedAdv_le_of_mem hinj hμ hΨhat_mem
    _ = distGamma2 μ ((allOnes Dom - Ψ) ⊙ funcDisagreeMat g) (disagreeMat inp) := by
        rw [hsub_eq]
    _ ≤ distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) * gamma2 (funcDisagreeMat g) :=
        distGamma2_hadamard_le hμ hcov
    _ ≤ distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) * 1 :=
        mul_le_mul_of_nonneg_left (gamma2_decision_disagreeMat_le_one g)
          (distGamma2_nonneg hμ hcov)
    _ = distAdv inp (fun x => {g x}) μ ε := by rw [mul_one, hΨ_eq]

/-! ### PSD repair lemma (`lem:radv-psd-repair`) -/

/-- Lemma 6.5 (`lem:radv-psd-repair`): any relaxed Hermitian target `Ψ ∈ R_δ^μ(f)` can be
repaired into a pair of Gram matrices `(Ĵ, Ψ̂)` with
`F(Ĵ ⊙ |μ⟩⟨μ|, J ⊙ |μ⟩⟨μ|) ≥ 1 / √(1 + δ/2)`, `F(Ψ̂ ⊙ |μ⟩⟨μ|, A_f ⊙ |μ⟩⟨μ|) ≥ 1 / √(1 + δ/2)`,
and `distGamma2 μ (Ĵ - Ψ̂) ≤ distGamma2 μ (J - Ψ)`. -/
theorem radv_psd_repair [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) {δ : ℝ} (_hδ : 0 ≤ δ)
    {Ψ : Matrix Dom Dom ℂ} (hΨ : Ψ ∈ relaxedTargetSet f μ δ) :
    ∃ Jhat Ψhat : Matrix Dom Dom ℂ,
      IsGramMatrix Jhat ∧ IsGramMatrix Ψhat ∧
      1 / Real.sqrt (1 + δ / 2) ≤
        rootFidelity (Jhat ⊙ distProj μ) (allOnes Dom ⊙ distProj μ) ∧
      1 / Real.sqrt (1 + δ / 2) ≤
        rootFidelity (Ψhat ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ) ∧
      distGamma2 μ (Jhat - Ψhat) (disagreeMat inp) ≤
        distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := by
  classical
  let Ψs : Matrix Dom Dom ℂ := maskToSupp f μ Ψ
  have hΨs : Ψs ∈ relaxedTargetSetSupp f μ δ := maskToSupp_mem_supp f hμ hΨ
  let Hμ : Matrix Dom Dom ℂ := Ψs ⊙ funcDisagreeMat f ⊙ distProj μ
  have hHμ_herm : Hμ.IsHermitian := by
    ext x y
    have h0 := congr_fun (congr_fun hΨs.1.1.eq x) y
    simp only [Matrix.conjTranspose_apply, Hμ, Matrix.hadamard_apply, funcDisagreeMat_apply,
      distProj_apply] at h0 ⊢
    by_cases h : f x = f y
    · rw [h]; simp
    · have h' : f y ≠ f x := Ne.symm h
      simp only [ne_eq, h, h', not_false_eq_true, ↓reduceIte, mul_one, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, h0]
      ring
  obtain ⟨Pμ, Qμ, hPμ_psd, hQμ_psd, hPQ_sub, hPQ_tr⟩ := exists_jordan_decomposition hHμ_herm
  have hPQ_diag : ∀ x : Dom, Pμ x x = Qμ x x := fun x => by
    have h0 := congr_fun (congr_fun hPQ_sub x) x
    simp only [Hμ, Matrix.hadamard_apply, funcDisagreeMat_apply,
      Matrix.sub_apply] at h0
    simp at h0
    exact sub_eq_zero.mp h0.symm
  have hQμ_tr_re : Qμ.trace.re ≤ δ / 2 := by
    have htr_eq : Pμ.trace = Qμ.trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact Finset.sum_congr rfl fun x _ => hPQ_diag x
    have hadd : (Pμ + Qμ).trace.re = 2 * Qμ.trace.re := by
      rw [Matrix.trace_add, Complex.add_re, htr_eq]; ring
    linarith [hΨs.1.2.2]
  let invμ : Matrix Dom Dom ℂ := Matrix.of fun x y =>
    (if 0 < μ x then (((1 / Real.sqrt (μ x) : ℝ) : ℂ)) else 0) *
    (if 0 < μ y then (((1 / Real.sqrt (μ y) : ℝ) : ℂ)) else 0)
  have hinvμ_psd : invμ.PosSemidef := by
    let v : Dom → ℂ := fun x => if 0 < μ x then (((1 / Real.sqrt (μ x) : ℝ) : ℂ)) else 0
    have heq : invμ = Matrix.vecMulVec v (star v) := by
      ext x y
      simp only [invμ, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, v]
      by_cases hx : 0 < μ x <;> by_cases hy : 0 < μ y <;>
        simp [hx, hy, Complex.conj_ofReal]
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  let Hp : Matrix Dom Dom ℂ := Pμ ⊙ invμ
  let Hm : Matrix Dom Dom ℂ := Qμ ⊙ invμ
  have hHp_psd : Hp.PosSemidef := hPμ_psd.hadamard hinvμ_psd
  have hHm_psd : Hm.PosSemidef := hQμ_psd.hadamard hinvμ_psd
  have hH_decomp : Ψs ⊙ funcDisagreeMat f = Hp - Hm := by
    ext x y
    have hsub := congr_fun (congr_fun hPQ_sub x) y
    simp only [Hμ, Matrix.sub_apply, Matrix.hadamard_apply] at hsub
    simp only [Hp, Hm, Matrix.sub_apply, Matrix.hadamard_apply, invμ, Matrix.of_apply]
    by_cases hf : f x = f y
    · simp only [funcDisagreeMat_apply] at hsub ⊢
      rw [hf] at hsub ⊢
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, one_div, Complex.ofReal_inv,
        mul_ite, ite_mul, zero_mul] at hsub ⊢
      have hpeq : Pμ x y = Qμ x y := sub_eq_zero.mp hsub.symm
      rw [hpeq]; ring
    · by_cases hpos : 0 < μ x ∧ 0 < μ y
      · have hsx : (Real.sqrt (μ x) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos.1))
        have hsy : (Real.sqrt (μ y) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos.2))
        simp only [hpos.1, hpos.2, ↓reduceIte]
        have h1 : Pμ x y - Qμ x y = Ψs x y * funcDisagreeMat f x y *
            ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ y) : ℂ)) := by
          simpa [distProj_apply] using hsub.symm
        calc Ψs x y * funcDisagreeMat f x y
            = (Ψs x y * funcDisagreeMat f x y * ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ y) : ℂ))) *
                (((1 / Real.sqrt (μ x) : ℝ) : ℂ) * ((1 / Real.sqrt (μ y) : ℝ) : ℂ)) := by
              push_cast; field_simp
          _ = (Pμ x y - Qμ x y) *
                (((1 / Real.sqrt (μ x) : ℝ) : ℂ) * ((1 / Real.sqrt (μ y) : ℝ) : ℂ)) := by
              rw [h1]
          _ = Pμ x y * (((1 / Real.sqrt (μ x) : ℝ) : ℂ) * ((1 / Real.sqrt (μ y) : ℝ) : ℂ)) -
              Qμ x y * (((1 / Real.sqrt (μ x) : ℝ) : ℂ) * ((1 / Real.sqrt (μ y) : ℝ) : ℂ)) := by
              ring
      · have h0 : μ x = 0 ∨ μ y = 0 := by
          by_cases hx : 0 < μ x
          · right; exact le_antisymm (not_lt.mp fun hy => hpos ⟨hx, hy⟩) (hμ.1 y)
          · left; exact le_antisymm (not_lt.mp hx) (hμ.1 x)
        have hΨs0 : Ψs x y = 0 := hΨs.2 x y hf h0
        rcases h0 with hx | hy
        · simp [hΨs0, hx]
        · simp [hΨs0, hy]
  have hHm_diag_eq : ∀ x : Dom, Hm x x = Hp x x := fun x => by
    simp [Hp, Hm, Matrix.hadamard_apply, hPQ_diag x]
  have hHm_diag_nn : ∀ x : Dom, 0 ≤ (Hm x x).re := fun x =>
    (Complex.nonneg_iff.mp (hHm_psd.diag_nonneg (i := x))).1
  have hHm_diag_im : ∀ x : Dom, (Hm x x).im = 0 := fun x =>
    (Complex.nonneg_iff.mp (hHm_psd.diag_nonneg (i := x))).2.symm
  have hHm_tr_le : ∑ x : Dom, μ x * (Hm x x).re ≤ δ / 2 := by
    have hsum_eq : ∑ x : Dom, μ x * (Hm x x).re ≤ Qμ.trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hQnn : 0 ≤ (Qμ x x).re := (Complex.nonneg_iff.mp (hQμ_psd.diag_nonneg (i := x))).1
      by_cases hx : 0 < μ x
      · simp only [Matrix.diag, Hm, Matrix.hadamard_apply, invμ, Matrix.of_apply, hx, ↓reduceIte]
        have hmul : (((1 / Real.sqrt (μ x) : ℝ) : ℂ)) * (((1 / Real.sqrt (μ x) : ℝ) : ℂ)) =
            (((1 / μ x : ℝ) : ℂ)) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hx)]
        rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hx_ne : μ x ≠ 0 := ne_of_gt hx
        have : μ x * ((Qμ x x).re * (1 / μ x)) = (Qμ x x).re := by field_simp
        linarith
      · have hx0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ.1 x)
        simp only [Matrix.diag, hx0, zero_mul]
        exact hQnn
    exact hsum_eq.trans hQμ_tr_re
  let d : Dom → ℝ := fun x => 1 + (Hm x x).re
  have hd_ge : ∀ x : Dom, 1 ≤ d x := fun x => by dsimp only [d]; linarith [hHm_diag_nn x]
  have hd_pos : ∀ x : Dom, 0 < d x := fun x => lt_of_lt_of_le zero_lt_one (hd_ge x)
  let Dmat : Matrix Dom Dom ℂ := Matrix.of fun x y =>
    (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (((1 / Real.sqrt (d y) : ℝ) : ℂ))
  have hDmat_psd : Dmat.PosSemidef := by
    let v : Dom → ℂ := fun x => (((1 / Real.sqrt (d x) : ℝ) : ℂ))
    have heq : Dmat = Matrix.vecMulVec v (star v) := by
      ext x y; simp [Dmat, Matrix.vecMulVec_apply, v, Complex.conj_ofReal]
    rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star v
  let Jhat : Matrix Dom Dom ℂ := (allOnes Dom + Hm) ⊙ Dmat
  let Ψhat : Matrix Dom Dom ℂ := (funcAgreeMat f + Hp) ⊙ Dmat
  have hJhat_gram : IsGramMatrix Jhat := by
    refine ⟨(allOnes_posSemidef.add hHm_psd).hadamard hDmat_psd, fun x => ?_⟩
    simp only [Jhat, Matrix.hadamard_apply, Matrix.add_apply, allOnes_apply, Dmat, Matrix.of_apply]
    have hHmx : Hm x x = ((Hm x x).re : ℂ) := Complex.ext rfl (hHm_diag_im x)
    rw [hHmx, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    have h1 : (1 + (Hm x x).re) * (1 / Real.sqrt (d x) * (1 / Real.sqrt (d x))) = 1 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt (hd_pos x))]
      have hd_ne : d x ≠ 0 := ne_of_gt (hd_pos x)
      dsimp only [d] at hd_ne ⊢; field_simp
    rw [h1, Complex.ofReal_one]
  have hΨhat_gram : IsGramMatrix Ψhat := by
    refine ⟨((funcAgreeMat_isGramMatrix f).1.add hHp_psd).hadamard hDmat_psd, fun x => ?_⟩
    simp only [Ψhat, Matrix.hadamard_apply, Matrix.add_apply, (funcAgreeMat_isGramMatrix f).2 x,
      ← hHm_diag_eq x, Dmat, Matrix.of_apply]
    have hHmx : Hm x x = ((Hm x x).re : ℂ) := Complex.ext rfl (hHm_diag_im x)
    rw [hHmx, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    have h1 : (1 + (Hm x x).re) * (1 / Real.sqrt (d x) * (1 / Real.sqrt (d x))) = 1 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt (hd_pos x))]
      have hd_ne : d x ≠ 0 := ne_of_gt (hd_pos x)
      dsimp only [d] at hd_ne ⊢; field_simp
    rw [h1, Complex.ofReal_one]
  have hfidel_repair : ∀ (G H : Matrix Dom Dom ℂ),
      IsGramMatrix G → H.PosSemidef → (∀ x, H x x = Hm x x) →
      1 / Real.sqrt (1 + δ / 2) ≤
        rootFidelity (((G + H) ⊙ Dmat) ⊙ distProj μ) (G ⊙ distProj μ) := by
    intro G H hG hH hH_diag
    obtain ⟨gvec, hgvec⟩ := exists_gram_vectors hG.1
    obtain ⟨hvec, hhvec⟩ := exists_gram_vectors hH
    let φ : Dom → EuclideanSpace ℂ (Dom ⊕ Dom) := fun x =>
      WithLp.toLp 2 fun p => match p with
        | Sum.inl b => (Real.sqrt (μ x) : ℂ) * (gvec x).ofLp b
        | Sum.inr _ => 0
    let ψ : Dom → EuclideanSpace ℂ (Dom ⊕ Dom) := fun x =>
      WithLp.toLp 2 fun p => match p with
        | Sum.inl b => (Real.sqrt (μ x) : ℂ) * (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (gvec x).ofLp b
        | Sum.inr b => (Real.sqrt (μ x) : ℂ) * (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (hvec x).ofLp b
    have hampφ : ampMat φ * (ampMat φ)ᴴ = (G ⊙ distProj μ)ᵀ := by
      ext x y
      rw [ampMat_mul_conjTranspose_apply, inner_eq_star_dotProduct_left]
      simp only [dotProduct, Pi.star_apply, Fintype.sum_sum_type, φ, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.transpose_apply, Matrix.hadamard_apply,
        distProj_apply]
      have hsum : ∑ b : Dom, star ((Real.sqrt (μ y) : ℂ) * (gvec y).ofLp b) *
            ((Real.sqrt (μ x) : ℂ) * (gvec x).ofLp b) =
          (Real.sqrt (μ y) : ℂ) * (Real.sqrt (μ x) : ℂ) * inner ℂ (gvec y) (gvec x) := by
        rw [inner_eq_star_dotProduct_left, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [hsum, hgvec y x]; ring
    have hampψ : ampMat ψ * (ampMat ψ)ᴴ = (((G + H) ⊙ Dmat) ⊙ distProj μ)ᵀ := by
      ext x y
      rw [ampMat_mul_conjTranspose_apply, inner_eq_star_dotProduct_left]
      simp only [dotProduct, Pi.star_apply, Fintype.sum_sum_type, ψ, Matrix.transpose_apply,
        Matrix.hadamard_apply, Matrix.add_apply, Dmat, Matrix.of_apply, distProj_apply]
      have h1 : ∑ b : Dom,
            star ((Real.sqrt (μ y) : ℂ) * (((1 / Real.sqrt (d y) : ℝ) : ℂ)) * (gvec y).ofLp b) *
            ((Real.sqrt (μ x) : ℂ) * (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (gvec x).ofLp b) =
          (Real.sqrt (μ y) : ℂ) * (Real.sqrt (μ x) : ℂ) *
            (((1 / Real.sqrt (d y) : ℝ) : ℂ) * ((1 / Real.sqrt (d x) : ℝ) : ℂ)) *
            inner ℂ (gvec y) (gvec x) := by
        rw [inner_eq_star_dotProduct_left, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      have h2 : ∑ b : Dom,
            star ((Real.sqrt (μ y) : ℂ) * (((1 / Real.sqrt (d y) : ℝ) : ℂ)) * (hvec y).ofLp b) *
            ((Real.sqrt (μ x) : ℂ) * (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (hvec x).ofLp b) =
          (Real.sqrt (μ y) : ℂ) * (Real.sqrt (μ x) : ℂ) *
            (((1 / Real.sqrt (d y) : ℝ) : ℂ) * ((1 / Real.sqrt (d x) : ℝ) : ℂ)) *
            inner ℂ (hvec y) (hvec x) := by
        rw [inner_eq_star_dotProduct_left, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      rw [h1, h2, hgvec y x, hhvec y x]; ring
    have hinner_eq : ∑ x : Dom, inner ℂ (φ x) (ψ x) =
        ((∑ x : Dom, μ x / Real.sqrt (d x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_eq_star_dotProduct_left]
      simp only [dotProduct, Pi.star_apply, Fintype.sum_sum_type, φ, ψ, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hsum : ∑ b : Dom, star ((Real.sqrt (μ x) : ℂ) * (gvec x).ofLp b) *
            ((Real.sqrt (μ x) : ℂ) * (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (gvec x).ofLp b) =
          (μ x : ℂ) * (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * inner ℂ (gvec x) (gvec x) := by
        rw [inner_eq_star_dotProduct_left, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (μ x) : ℝ) : ℂ) * ((Real.sqrt (μ x) : ℝ) : ℂ) = (μ x : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 x)]
        calc (Real.sqrt (μ x) : ℂ) * (starRingEnd ℂ) ((gvec x).ofLp b) *
              ((Real.sqrt (μ x) : ℂ) * (((1 / Real.sqrt (d x) : ℝ) : ℂ)) * (gvec x).ofLp b)
            = ((Real.sqrt (μ x) : ℂ) * (Real.sqrt (μ x) : ℂ)) *
                (((1 / Real.sqrt (d x) : ℝ) : ℂ)) *
                ((starRingEnd ℂ) ((gvec x).ofLp b) * (gvec x).ofLp b) := by ring
          _ = (μ x : ℂ) * (((1 / Real.sqrt (d x) : ℝ) : ℂ)) *
                ((starRingEnd ℂ) ((gvec x).ofLp b) * (gvec x).ofLp b) := by rw [hsq]
      rw [hsum, hgvec x x, hG.2 x, mul_one, ← Complex.ofReal_mul, mul_one_div]
    have huhl := uhlmann_inner_le ψ φ
    rw [hampψ, hampφ,
      rootFidelity_transpose (((hG.1.add hH).hadamard hDmat_psd).hadamard (distProj_posSemidef μ))
        (hG.1.hadamard (distProj_posSemidef μ)),
      hinner_eq, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => div_nonneg (hμ.1 x) (Real.sqrt_nonneg _))]
      at huhl
    have hEd_le : ∑ x : Dom, μ x * d x ≤ 1 + δ / 2 := by
      have hexp : ∑ x : Dom, μ x * d x = (∑ x : Dom, μ x) + ∑ x : Dom, μ x * (Hm x x).re := by
        simp only [d, mul_add, mul_one, Finset.sum_add_distrib]
      rw [hexp, hμ.2]
      linarith
    have hEd_pos : 0 < ∑ x : Dom, μ x * d x := by
      have h1 : (1 : ℝ) ≤ ∑ x : Dom, μ x * d x := by
        rw [← hμ.2]
        refine Finset.sum_le_sum fun x _ => ?_
        have := mul_le_mul_of_nonneg_left (hd_ge x) (hμ.1 x)
        linarith
      linarith
    calc 1 / Real.sqrt (1 + δ / 2)
        ≤ 1 / Real.sqrt (∑ x : Dom, μ x * d x) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr hEd_pos) (Real.sqrt_le_sqrt hEd_le)
      _ ≤ ∑ x : Dom, μ x / Real.sqrt (d x) := inv_sqrt_expectation_le hμ hd_pos
      _ ≤ rootFidelity (((G + H) ⊙ Dmat) ⊙ distProj μ) (G ⊙ distProj μ) := huhl
  have hdiff_eq : Jhat - Ψhat = (allOnes Dom - Ψs) ⊙ Dmat := by
    have hΨs_eq : Ψs = funcAgreeMat f + (Hp - Hm) := by
      rw [← hH_decomp]
      ext x y
      have h1 := congr_fun (congr_fun hΨs.1.2.1 x) y
      simp only [Matrix.add_apply, Matrix.hadamard_apply, funcAgreeMat_apply, funcDisagreeMat_apply,
        ] at h1 ⊢
      by_cases hf : f x = f y
      · simp only [hf, ↓reduceIte, mul_one, ne_eq, not_true_eq_false, mul_zero, add_zero] at h1 ⊢
        exact h1
      · simp [hf]
    ext x y
    have h1 := congr_fun (congr_fun hΨs_eq x) y
    simp only [Jhat, Ψhat, Matrix.sub_apply, Matrix.hadamard_apply, Matrix.add_apply] at h1 ⊢
    rw [h1]; ring
  have hdiag_s : ∀ x, (allOnes Dom - Ψs) x x = 0 := fun x => by
    have h1 := congr_fun (congr_fun hΨs.1.2.1 x) x
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
      mul_one] at h1
    simp [allOnes_apply, h1]
  have hcov_s : FiltersCoverSupport μ (allOnes Dom - Ψs) (disagreeMat inp) := fun x y _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj hdiag_s x y h
  have hgamma_le : distGamma2 μ (Jhat - Ψhat) (disagreeMat inp) ≤
      distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := by
    calc distGamma2 μ (Jhat - Ψhat) (disagreeMat inp)
        = distGamma2 μ ((allOnes Dom - Ψs) ⊙ Dmat) (disagreeMat inp) := by rw [hdiff_eq]
      _ ≤ distGamma2 μ (allOnes Dom - Ψs) (disagreeMat inp) * gamma2 Dmat :=
          distGamma2_hadamard_le hμ hcov_s
      _ ≤ distGamma2 μ (allOnes Dom - Ψs) (disagreeMat inp) * 1 :=
          mul_le_mul_of_nonneg_left (gamma2_invSqrt_le_one d hd_ge)
            (distGamma2_nonneg hμ hcov_s)
      _ = distGamma2 μ (allOnes Dom - Ψs) (disagreeMat inp) := mul_one _
      _ = distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) :=
          distGamma2_maskToSupp_eq hinj f hμ hΨ.2.1
  exact ⟨Jhat, Ψhat, hJhat_gram, hΨhat_gram,
    hfidel_repair (allOnes Dom) Hm allOnes_isGramMatrix hHm_psd (fun _ => rfl),
    hfidel_repair (funcAgreeMat f) Hp (funcAgreeMat_isGramMatrix f) hHp_psd
      (fun x => (hHm_diag_eq x).symm),
    hgamma_le⟩

/-! ### Running a state-conversion algorithm from `J` (`prop:radv-upperbound`) -/

/-- Running the same `T`-query algorithm that converts `Φ → Ψ'` starting instead from the
all-ones Gram matrix `J` yields a Gram matrix `Ψ''` with `CanConvert inp J Ψ'' T` and
`F(Ψ'' ⊙ |μ⟩⟨μ|, Ψ' ⊙ |μ⟩⟨μ|) ≥ F(J ⊙ |μ⟩⟨μ|, Φ ⊙ |μ⟩⟨μ|)`. -/
lemma canConvert_retarget_from_allOnes [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} {μ : Dom → ℝ} (_hμ : IsProbDist μ)
    {Φ Ψ' : Matrix Dom Dom ℂ} (hΦ : IsGramMatrix Φ) (hΨ' : IsGramMatrix Ψ') {T : ℕ}
    (hConv : CanConvert inp Φ Ψ' T) :
    ∃ Ψ'' : Matrix Dom Dom ℂ, IsGramMatrix Ψ'' ∧ CanConvert inp (allOnes Dom) Ψ'' T ∧
      rootFidelity (allOnes Dom ⊙ distProj μ) (Φ ⊙ distProj μ) ≤
        rootFidelity (Ψ'' ⊙ distProj μ) (Ψ' ⊙ distProj μ) := by
  classical
  rcases hConv with ⟨d, alg, φ, hφ_gram, hψ'_gram⟩
  let β := Option ι × Fin (d + 1)
  let e0 : EuclideanSpace ℂ β := WithLp.toLp 2 fun p => if p = (none, 0) then (1 : ℂ) else 0
  have he0_norm : inner ℂ e0 e0 = 1 := by
    rw [inner_eq_star_dotProduct_left, dotProduct]
    rw [Finset.sum_eq_single ((none, 0) : β)]
    · simp [e0]
    · intro p _ hp; simp [e0, hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let ψ0 : Dom → EuclideanSpace ℂ β := fun x => (Real.sqrt (μ x) : ℂ) • e0
  let φ0 : Dom → EuclideanSpace ℂ β := fun x => (Real.sqrt (μ x) : ℂ) • φ x
  have hampψ0 : ampMat ψ0 * (ampMat ψ0)ᴴ = (allOnes Dom ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply, inner_smul_left, inner_smul_right, he0_norm]
    simp [Complex.conj_ofReal, allOnes_apply, distProj_apply, mul_comm]
  have hampφ0 : ampMat φ0 * (ampMat φ0)ᴴ = (Φ ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply, inner_smul_left, inner_smul_right, hφ_gram y x]
    simp [Complex.conj_ofReal, distProj_apply]; ring
  obtain ⟨W, hW_unit, hW_eq⟩ := uhlmann_exists_unitary ψ0 φ0
  rw [hampψ0, hampφ0,
    rootFidelity_transpose (allOnes_posSemidef.hadamard (distProj_posSemidef μ))
      (hΦ.1.hadamard (distProj_posSemidef μ))] at hW_eq
  let v0 : EuclideanSpace ℂ β := applyMat W e0
  have hW_inner : ∀ u v : EuclideanSpace ℂ β, inner ℂ (applyMat W u) (applyMat W v) =
      inner ℂ u v := fun u v => by
    rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
    change star (W *ᵥ u.ofLp) ⬝ᵥ (W *ᵥ v.ofLp) = star u.ofLp ⬝ᵥ v.ofLp
    have hWW : Wᴴ * W = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hW_unit
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hWW, Matrix.vecMul_one]
  let ψfinal : Dom → EuclideanSpace ℂ β := fun x => applyMat (alg.totalUnitary x) v0
  let Ψ'' : Matrix Dom Dom ℂ := Matrix.of fun x y => inner ℂ (ψfinal x) (ψfinal y)
  have hU_inner : ∀ (x : Dom) (u v : EuclideanSpace ℂ β),
      inner ℂ (applyMat (alg.totalUnitary x) u) (applyMat (alg.totalUnitary x) v) =
        inner ℂ u v := fun x u v => by
    rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
    change star (alg.totalUnitary x *ᵥ u.ofLp) ⬝ᵥ (alg.totalUnitary x *ᵥ v.ofLp) =
      star u.ofLp ⬝ᵥ v.ofLp
    have hUU : (alg.totalUnitary x)ᴴ * alg.totalUnitary x = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp (alg.totalUnitary_mem_unitaryGroup x)
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
  have hΨ''_gram : IsGramMatrix Ψ'' := by
    refine ⟨?_, fun x => ?_⟩
    · have hM : Ψ'' = ((ampMat ψfinal) * (ampMat ψfinal)ᴴ)ᵀ := by
        ext x y; rw [Matrix.transpose_apply, ampMat_mul_conjTranspose_apply]; rfl
      rw [hM]
      have hpsd : (ampMat ψfinal * (ampMat ψfinal)ᴴ).PosSemidef := by
        simpa [Matrix.conjTranspose_conjTranspose] using
          Matrix.posSemidef_conjTranspose_mul_self (ampMat ψfinal)ᴴ
      exact hpsd.transpose
    · simp only [Ψ'', Matrix.of_apply, ψfinal, hU_inner, v0, hW_inner, he0_norm]
  have hv0_norm : inner ℂ v0 v0 = 1 := by rw [hW_inner, he0_norm]
  have hConv'' : CanConvert inp (allOnes Dom) Ψ'' T :=
    ⟨d, alg, fun _ => v0, fun _ _ => by rw [hv0_norm]; simp [allOnes_apply], fun _ _ => rfl⟩
  let ψT : Dom → EuclideanSpace ℂ β := fun x => (Real.sqrt (μ x) : ℂ) • ψfinal x
  let φT : Dom → EuclideanSpace ℂ β := fun x =>
    (Real.sqrt (μ x) : ℂ) • applyMat (alg.totalUnitary x) (φ x)
  have hampψT : ampMat ψT * (ampMat ψT)ᴴ = (Ψ'' ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply, inner_smul_left, inner_smul_right]
    simp [Ψ'', Complex.conj_ofReal, distProj_apply]; ring
  have hampφT : ampMat φT * (ampMat φT)ᴴ = (Ψ' ⊙ distProj μ)ᵀ := by
    ext x y
    rw [ampMat_mul_conjTranspose_apply, inner_smul_left, inner_smul_right, hψ'_gram y x]
    simp [Complex.conj_ofReal, distProj_apply]; ring
  have hinner_pres : ∀ x : Dom, inner ℂ (φT x) (ψT x) = inner ℂ (φ0 x) (applyMat W (ψ0 x)) := by
    intro x
    have hsmulW : applyMat W (ψ0 x) = (Real.sqrt (μ x) : ℂ) • v0 := by
      ext b
      change (W *ᵥ ((Real.sqrt (μ x) : ℂ) • e0.ofLp)) b =
        (Real.sqrt (μ x) : ℂ) * (W *ᵥ e0.ofLp) b
      rw [Matrix.mulVec_smul]; rfl
    rw [hsmulW]
    simp only [φT, ψT, φ0, ψfinal, inner_smul_left, inner_smul_right, hU_inner]
  have huhl := uhlmann_inner_le ψT φT
  rw [hampψT, hampφT,
    rootFidelity_transpose (hΨ''_gram.1.hadamard (distProj_posSemidef μ))
      (hΨ'.1.hadamard (distProj_posSemidef μ))] at huhl
  simp_rw [hinner_pres] at huhl
  rw [hW_eq] at huhl
  exact ⟨Ψ'', hΨ''_gram, hConv'', huhl⟩

/-- Proposition 6.4 (`prop:radv-upperbound`): for `δ ∈ (0, 1)` and `η ∈ (0, 1]` with
`(2 + η) * δ < 1`, there is a quantum algorithm computing `f` with error at most `(2 + η) * δ`
using at most `64 * rAdv_δ^μ(f) / (η^2 * δ)` queries, and
`Adv_{(2 + η) δ}^μ(f) ≤ 2 * Q_{(2 + η) δ}^μ(f) ≤ 128 * rAdv_δ^μ(f) / (η^2 * δ)`. -/
theorem radv_upperbound [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hprod : (2 + η) * δ < 1) :
    let ε' : ℝ := (2 + η) * δ
    ∃ T : ℕ, ComputesWithError inp (fun x => {f x}) μ ε' T ∧
      (T : ℝ) ≤ 64 * relaxedAdv inp f μ δ / (η ^ 2 * δ) ∧
      distAdv inp (fun x => {f x}) μ ε' ≤
        2 * (distQueryComplexity inp (fun x => {f x}) μ ε' : ℝ) ∧
      (distQueryComplexity inp (fun x => {f x}) μ ε' : ℝ) ≤
        64 * relaxedAdv inp f μ δ / (η ^ 2 * δ) := by
  intro ε'
  obtain ⟨_, _, _, _, Ψ, hΨ_supp, hΨ_eq⟩ := radv_compact_restriction hinj f hμ (le_of_lt hδ0)
  obtain ⟨Jhat, Ψhat, hJhat, hΨhat, hFJ, hFA, hgamma⟩ :=
    radv_psd_repair hinj f hμ (le_of_lt hδ0) hΨ_supp.1
  let α : ℝ := 1 - η ^ 2 * δ / 32
  have hη2δ : η ^ 2 * δ < 1 := by nlinarith
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by
    have hpos : 0 < η ^ 2 * δ / 32 := by positivity
    dsimp only [α]; linarith
  obtain ⟨Ψtilde, hΨtilde_gram, hF_tilde, T, hConv, hT_le, _⟩ :=
    distalg_from_avggamma2 hinj hμ hJhat hΨhat hα0 hα1
  obtain ⟨Ψtt, hΨtt_gram, hConv_tt, hF_tt⟩ :=
    canConvert_retarget_from_allOnes hμ hJhat hΨtilde_gram hConv
  have hρ_tt : IsDensityMatrix (Ψtt ⊙ distProj μ) :=
    isGramMatrix_hadamard_distProj_isDensityMatrix hΨtt_gram hμ
  have hρ_tilde : IsDensityMatrix (Ψtilde ⊙ distProj μ) :=
    isGramMatrix_hadamard_distProj_isDensityMatrix hΨtilde_gram hμ
  have hρ_hat : IsDensityMatrix (Ψhat ⊙ distProj μ) :=
    isGramMatrix_hadamard_distProj_isDensityMatrix hΨhat hμ
  have hρ_Af : IsDensityMatrix (funcAgreeMat f ⊙ distProj μ) :=
    isGramMatrix_hadamard_distProj_isDensityMatrix (funcAgreeMat_isGramMatrix f) hμ
  have htri1 := purifiedDistance_triangle hρ_tt hρ_tilde hρ_hat
  have htri2 := purifiedDistance_triangle hρ_tt hρ_hat hρ_Af
  have hpd_tt : purifiedDistance (Ψtt ⊙ distProj μ) (Ψtilde ⊙ distProj μ) ≤
      Real.sqrt (δ / (2 + δ)) := by
    have hF_ge : 1 / Real.sqrt (1 + δ / 2) ≤
        rootFidelity (Ψtt ⊙ distProj μ) (Ψtilde ⊙ distProj μ) := by
      calc 1 / Real.sqrt (1 + δ / 2)
          ≤ rootFidelity (Jhat ⊙ distProj μ) (allOnes Dom ⊙ distProj μ) := hFJ
        _ = rootFidelity (allOnes Dom ⊙ distProj μ) (Jhat ⊙ distProj μ) := rootFidelity_symm _ _
        _ ≤ rootFidelity (Ψtt ⊙ distProj μ) (Ψtilde ⊙ distProj μ) := hF_tt
    have hsq : 1 / (1 + δ / 2) ≤
        rootFidelity (Ψtt ⊙ distProj μ) (Ψtilde ⊙ distProj μ) ^ 2 := by
      have h1 : (1 / Real.sqrt (1 + δ / 2)) ^ 2 = 1 / (1 + δ / 2) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      rw [← h1]
      exact pow_le_pow_left₀ (by positivity) hF_ge 2
    have hsub : 1 - rootFidelity (Ψtt ⊙ distProj μ) (Ψtilde ⊙ distProj μ) ^ 2 ≤ δ / (2 + δ) := by
      have h1 : 1 - 1 / (1 + δ / 2) = δ / (2 + δ) := by field_simp; ring
      linarith
    exact Real.sqrt_le_sqrt hsub
  have hpd_hat : purifiedDistance (Ψhat ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ) ≤
      Real.sqrt (δ / (2 + δ)) := by
    have hsq : 1 / (1 + δ / 2) ≤
        rootFidelity (Ψhat ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ) ^ 2 := by
      have h1 : (1 / Real.sqrt (1 + δ / 2)) ^ 2 = 1 / (1 + δ / 2) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      rw [← h1]
      exact pow_le_pow_left₀ (by positivity) hFA 2
    have hsub : 1 - rootFidelity (Ψhat ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ) ^ 2 ≤
        δ / (2 + δ) := by
      have h1 : 1 - 1 / (1 + δ / 2) = δ / (2 + δ) := by field_simp; ring
      linarith
    exact Real.sqrt_le_sqrt hsub
  have hpd_tilde : purifiedDistance (Ψtilde ⊙ distProj μ) (Ψhat ⊙ distProj μ) ≤
      Real.sqrt δ * (η / 4) := by
    have hsq : α ^ 2 ≤ rootFidelity (Ψtilde ⊙ distProj μ) (Ψhat ⊙ distProj μ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hα0) hF_tilde 2
    have h1 : 1 - α ^ 2 ≤ 2 * (1 - α) := by nlinarith
    have h2 : 2 * (1 - α) = (Real.sqrt δ * (η / 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hδ0)]
      dsimp only [α]; ring
    have hsub : 1 - rootFidelity (Ψtilde ⊙ distProj μ) (Ψhat ⊙ distProj μ) ^ 2 ≤
        (Real.sqrt δ * (η / 4)) ^ 2 := by linarith
    calc purifiedDistance (Ψtilde ⊙ distProj μ) (Ψhat ⊙ distProj μ)
        ≤ Real.sqrt ((Real.sqrt δ * (η / 4)) ^ 2) := Real.sqrt_le_sqrt hsub
      _ = Real.sqrt δ * (η / 4) := Real.sqrt_sq (by positivity)
  have h2sqrt : 2 * Real.sqrt (δ / (2 + δ)) ≤ Real.sqrt (2 * δ) := by
    have hsq : (2 * Real.sqrt (δ / (2 + δ))) ^ 2 ≤ (Real.sqrt (2 * δ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hpos : 0 < 2 + δ := by linarith
      rw [show (2 : ℝ) ^ 2 * (δ / (2 + δ)) = 4 * δ / (2 + δ) by ring, div_le_iff₀ hpos]
      nlinarith
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
  have hsum_le : Real.sqrt (2 * δ) + Real.sqrt δ * (η / 4) ≤ Real.sqrt ε' := by
    have hsq : (Real.sqrt (2 * δ) + Real.sqrt δ * (η / 4)) ^ 2 ≤ (Real.sqrt ε') ^ 2 := by
      rw [Real.sq_sqrt (by dsimp only [ε']; positivity)]
      have h1 : Real.sqrt (2 * δ) = Real.sqrt 2 * Real.sqrt δ := Real.sqrt_mul (by norm_num) δ
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
        have : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [hsq2]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      rw [h1]
      have hfact : (Real.sqrt 2 * Real.sqrt δ + Real.sqrt δ * (η / 4)) ^ 2 =
          δ * (Real.sqrt 2 + η / 4) ^ 2 := by
        rw [show Real.sqrt 2 * Real.sqrt δ + Real.sqrt δ * (η / 4) =
          Real.sqrt δ * (Real.sqrt 2 + η / 4) by ring, mul_pow, Real.sq_sqrt (le_of_lt hδ0)]
      rw [hfact]
      dsimp only [ε']
      have hcoef : (Real.sqrt 2 + η / 4) ^ 2 ≤ 2 + η := by
        nlinarith [sq_nonneg η, hrt2, hsq2]
      nlinarith
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
  have hpd_final : purifiedDistance (Ψtt ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ) ≤
      Real.sqrt ε' := by
    linarith
  have hF_final : Real.sqrt (1 - ε') ≤
      rootFidelity (funcAgreeMat f ⊙ distProj μ) (Ψtt ⊙ distProj μ) := by
    have hsq1 : 1 - rootFidelity (Ψtt ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ) ^ 2 ≤ ε' := by
      have hF_le1 := rootFidelity_le_one hρ_tt hρ_Af
      have hF_nn := rootFidelity_nonneg (Ψtt ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ)
      have h1 : (purifiedDistance (Ψtt ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ)) ^ 2 ≤
          (Real.sqrt ε') ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpd_final 2
      rw [purifiedDistance_def, Real.sq_sqrt (by nlinarith),
        Real.sq_sqrt (by dsimp only [ε']; positivity)] at h1
      exact h1
    rw [rootFidelity_symm]
    have hF_nn := rootFidelity_nonneg (Ψtt ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ)
    have h2 : 1 - ε' ≤ rootFidelity (Ψtt ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ) ^ 2 := by
      linarith
    exact Real.sqrt_le_iff.mpr ⟨hF_nn, h2⟩
  have hAg_wit : funcAgreeMat f ∈ witnessSet (fun x => {f x}) μ := by
    rw [mem_witnessSet_func_iff]
    refine ⟨(funcAgreeMat_isGramMatrix f).1, ?_, hρ_Af.2⟩
    ext x y
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, funcDisagreeMat_apply,
      Matrix.zero_apply]
    by_cases h : f x = f y <;> simp [h]
  have hΨtt_valid : Ψtt ∈ validGramSet (fun x => {f x}) μ ε' :=
    ⟨hΨtt_gram, funcAgreeMat f, hAg_wit, hF_final⟩
  have hComp : ComputesWithError inp (fun x => {f x}) μ ε' T :=
    (computesWithError_iff_exists_validGram hμ hprod T).mpr ⟨Ψtt, hΨtt_valid, hConv_tt⟩
  have hT_bound : (T : ℝ) ≤ 64 * relaxedAdv inp f μ δ / (η ^ 2 * δ) := by
    have hcoef : 2 / (1 - α) = 64 / (η ^ 2 * δ) := by
      dsimp only [α]
      have hne : η ^ 2 * δ ≠ 0 := by positivity
      field_simp; ring
    calc (T : ℝ)
        ≤ (2 / (1 - α)) * distGamma2 μ (Jhat - Ψhat) (disagreeMat inp) := hT_le
      _ ≤ (2 / (1 - α)) * distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) :=
          mul_le_mul_of_nonneg_left hgamma (by positivity)
      _ = (64 / (η ^ 2 * δ)) * relaxedAdv inp f μ δ := by rw [hcoef, hΨ_eq]
      _ = 64 * relaxedAdv inp f μ δ / (η ^ 2 * δ) := by ring
  have hQ_le_T : (distQueryComplexity inp (fun x => {f x}) μ ε' : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast Nat.sInf_le (show T ∈ {T' : ℕ | ComputesWithError inp (fun x => {f x}) μ ε' T'}
      from hComp)
  have hAdv_le_2Q : distAdv inp (fun x => {f x}) μ ε' ≤
      2 * (distQueryComplexity inp (fun x => {f x}) μ ε' : ℝ) := by
    have h := adv_lowerbound hinj hμ hprod ⟨T, hComp⟩
    linarith
  exact ⟨T, hComp, hT_bound, hAdv_le_2Q, hQ_le_T.trans hT_bound⟩

/-- Corollary 6.6 (`cor:radv-query-comparison`, functional case): explicit-constant comparison
between `relaxedAdv` and `distQueryComplexity` for `0 < ε ≤ 1/16`. -/
theorem radv_query_comparison_func [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    relaxedAdv inp f μ (4 * Real.sqrt ε) / 4 ≤
      (distQueryComplexity inp (fun x => {f x}) μ ε : ℝ) ∧
    (distQueryComplexity inp (fun x => {f x}) μ ε : ℝ) ≤
      192 * relaxedAdv inp f μ (ε / 3) / ε := by
  have hup := radv_upperbound hinj f hμ (δ := ε / 3) (η := 1) (by linarith) zero_lt_one le_rfl
    (by linarith)
  have hε_eq : (2 + 1 : ℝ) * (ε / 3) = ε := by ring
  rw [hε_eq] at hup
  rcases hup with ⟨T, hComp, _, _, hQ_le⟩
  have hlow1 := adv_ge_radv_func hinj f hμ (le_of_lt hε0) hε1
  have hlow2 := adv_lowerbound hinj hμ (by linarith) ⟨T, hComp⟩
  refine ⟨by linarith, ?_⟩
  have hrw : 64 * relaxedAdv inp f μ (ε / 3) / (1 ^ 2 * (ε / 3)) =
      192 * relaxedAdv inp f μ (ε / 3) / ε := by
    have hne : ε ≠ 0 := ne_of_gt hε0
    field_simp; ring
  linarith

/-- Corollary 6.6 (`cor:radv-query-comparison`, decision case): explicit-constant comparison
between `relaxedAdv` and `distQueryComplexity` for `0 < ε < 1/2`. -/
theorem radv_query_comparison_decision [Fintype ι] [DecidableEq ι]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (g : Dom → Bool) {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    relaxedAdv inp g μ (2 * Real.sqrt (ε * (1 - ε))) / 2 ≤
      (distQueryComplexity inp (fun x => {g x}) μ ε : ℝ) ∧
    (distQueryComplexity inp (fun x => {g x}) μ ε : ℝ) ≤
      192 * relaxedAdv inp g μ (ε / 3) / ε := by
  have hup := radv_upperbound hinj g hμ (δ := ε / 3) (η := 1) (by linarith) zero_lt_one le_rfl
    (by linarith)
  have hε_eq : (2 + 1 : ℝ) * (ε / 3) = ε := by ring
  rw [hε_eq] at hup
  rcases hup with ⟨T, hComp, _, _, hQ_le⟩
  have hlow1 := adv_ge_radv_decision hinj g hμ (le_of_lt hε0) hε1
  have hlow2 := adv_lowerbound hinj hμ (by linarith) ⟨T, hComp⟩
  refine ⟨by linarith, ?_⟩
  have hrw : 64 * relaxedAdv inp g μ (ε / 3) / (1 ^ 2 * (ε / 3)) =
      192 * relaxedAdv inp g μ (ε / 3) / ε := by
    have hne : ε ≠ 0 := ne_of_gt hε0
    field_simp; ring
  linarith

end Comparison

end

end Papers.arxiv_2610_06835
