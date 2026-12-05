module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, "Sharp Bohr-Rogosinski radii for Schwarz functions and Euler operators in
   C^n", arXiv:2601.06630v1, https://arxiv.org/abs/2601.06630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06630.Basic
public import Papers.arxiv_2601_06630.BohrRogosinski
public import Papers.arxiv_2601_06630.ConvexBohrRogosinski
public import Papers.arxiv_2601_06630.EulerOperatorBohr
public import Papers.arxiv_2601_06630.AreaBohr

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Errata Counterexamples for arXiv:2601.06630v1

Compiling Lean 4 counterexamples on genuine canonical carriers for all verified mathematical
discrepancies in M. B. Ahamed, S. Majumder, and N. Sarkar, *"Sharp Bohr-Rogosinski radii for
Schwarz functions and Euler operators in $\mathbb{C}^n$"* (`arXiv:2601.06630v1`,
`Ahamed+Majumder+Sarkar_6.tex`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `standing_hypotheses_nonvacuous`: non-degenerate joint non-vacuity witness for
  `Complex.IsPolydiscStrictSchur n`, `Complex.IsPolydiscSchur n`, and `IsPolydiscSchwarzClass n m`
  for all `1 ≤ n` and `1 ≤ m`.
* `erratum_lem3_alpha_zero`, `erratum_lem2_lem5_alpha_zero`: missing `α ≠ 0` hypothesis in
  Lemmas 3.2, 3.3, and 3.5.
* `erratum_domain_lem3`, `erratum_domain_th21`, `erratum_domain_cor41`: literal domain mismatch
  `|f z| ≤ 1` on `ball 0 (1 / n)` versus `ball 0 1` in Section 2.
* `erratum_th21_not_sharp`, `erratum_th22_cor41_not_sharp`, `erratum_th23_not_sharp`,
  `erratum_th24_not_sharp`, `erratum_th25_not_sharp`: failure of claimed sharpness for `2 ≤ n`.
* `erratum_th22_multiple_of_N`, `erratum_th22_multiple_of_N_witness`: failure of sharpness in
  Theorem 2.2 when `2 ≤ N` due to `i * N` degree skipping.
* `erratum_th25_not_sharp_lt_one`: failure of sharpness in Theorem 2.5 for `t ∈ (0, 1)`.
* `erratum_th23_missing_t`, `erratum_th23_t_eq_one_no_root_in_Ioo`,
  `erratum_th23_rho_one_sign`: Theorem 2.3 missing `t` factor, `t = 1` root claim, and `ρ(1)`
  sign error.
* `erratum_th24_not_sharp_lt_half`: failure of sharpness of `eulerStarRadius` for `λ ∈ (0, 1 / 2)`
  even at `n = 1`.
* `erratum_th22_scaling_typo`, `erratum_th25_scaling_typo`, `erratum_th25_series_denom_typo`,
  `erratum_th25_psi_one_third_typo`: scaling and proof-algebra discrepancies in Theorems 2.2
  and 2.5.
* `erratum_theoremB_partOne`, `erratum_theoremB_partTwo`: Section 1 Theorem B `(1 - r ^ 2)` vs
  `(1 - r) ^ 2` misquotation.
-/

public section

open Filter Finset Function Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2601_06630

/-! ### Private Helpers -/

section Helpers

private lemma isCompleteReinhardt_unitPolydisc' (n : ℕ) :
    Complex.IsCompleteReinhardt (ball (0 : Fin n → ℂ) 1) := by
  rw [Complex.isCompleteReinhardt_iff]
  intro u v hu huv
  rcases eq_or_ne n 0 with rfl | _
  · rw [Subsingleton.elim v u]; exact hu
  · rw [mem_ball, dist_pi_lt_iff zero_lt_one] at hu ⊢
    intro i
    simpa [dist_zero_right] using (huv i).trans_lt (by simpa [dist_zero_right] using hu i)

private lemma holomorphicTaylorCoeff_eq_of_sum {n : ℕ} {S : Finset (MultiIndex n)}
    {c : MultiIndex n → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : Fin n → ℂ) 1))
    (hc0 : ∀ α, α ∉ S → c α = 0)
    (hsum : ∀ z : Fin n → ℂ, f z = ∑ α ∈ S, (∏ j : Fin n, z j ^ α j) • c α) :
    Complex.holomorphicTaylorCoeff f 0 = c := by
  have hball := isCompleteReinhardt_unitPolydisc' n
  have huniq := Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
    (nonempty_ball.mpr zero_lt_one) isOpen_ball hball hf
  refine huniq.unique
    (fun z hz ↦ Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      isOpen_ball hball hf hz)
    (fun z _ ↦ ?_)
  rw [hsum z]
  exact hasSum_sum_of_ne_finset_zero fun α hα ↦ by simp [hc0 α hα]

private lemma rootOfUnity_ortho {m : ℕ} (hm : 0 < m) (j₁ j₂ : Fin m) :
    ∑ k : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * (j₁.val * k.val : ℕ) / m) *
        starRingEnd ℂ
          (Complex.exp (2 * Real.pi * Complex.I * (j₂.val * k.val : ℕ) / m)) =
      if j₁ = j₂ then (m : ℂ) else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let ξ : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ) / m)
  have hterm : ∀ k : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * (j₁.val * k.val : ℕ) / m) *
        starRingEnd ℂ
          (Complex.exp (2 * Real.pi * Complex.I * (j₂.val * k.val : ℕ) / m)) =
        ξ ^ k.val := fun k ↦ by
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  simp_rw [hterm]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, ξ, sub_self, Int.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hj]
    have hξm : ξ ^ m = 1 := by
      dsimp [ξ]
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I *
          (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ) / m) =
          (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hm0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hξ_ne : ξ ≠ 1 := by
      intro h1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero
      have hsub_c : (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ) = (((m : ℤ) * q : ℤ) : ℂ) := by
        apply mul_right_cancel₀ h2pi
        have hq' : 2 * Real.pi * Complex.I * (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ) =
            (q : ℂ) * (2 * Real.pi * Complex.I) * m := by
          calc 2 * Real.pi * Complex.I * (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ)
              = (2 * Real.pi * Complex.I * (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ) / m) * m := by
                field_simp [hm0]
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) * m := by rw [hq]
        calc (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * (((j₁.val : ℤ) - j₂.val : ℤ) : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) * m := hq'
          _ = (((m : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      have hsub_z : (j₁.val : ℤ) - j₂.val = (m : ℤ) * q := by exact_mod_cast hsub_c
      have hq0 : q = 0 := by nlinarith [j₁.isLt, j₂.isLt]
      have hveq : j₁.val = j₂.val := by rw [hq0, mul_zero] at hsub_z; omega
      exact hj (Fin.ext hveq)
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ξ ^ k) m]
    have hmul := geom_sum_mul ξ m
    rw [hξm, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hξ_ne)

end Helpers

/-! ### Section 1: Missing `α ≠ 0` in Lemmas 3.2, 3.3, and 3.5 -/

section AlphaZero

/-- Counterexample for Lemma 3.3 (`\label{Lem3}`, L382-387) at `α = 0`: the constant map
`f ≡ 3 / 4` satisfies `Complex.IsPolydiscStrictSchur n f`, yet `1 - ‖f 0‖ ^ 2 = 7 / 16 < 3 / 4`. -/
theorem erratum_lem3_alpha_zero (n : ℕ) :
    ∃ f : (Fin n → ℂ) → ℂ,
      Complex.IsPolydiscStrictSchur n f ∧
        1 - ‖f 0‖ ^ 2 < ‖Complex.holomorphicTaylorCoeff f 0 0‖ :=
  ⟨fun _ ↦ (3 / 4 : ℂ),
    Complex.isPolydiscStrictSchur_iff.mpr ⟨differentiableOn_const _, fun _ _ ↦ by norm_num⟩,
    Complex.norm_holomorphicTaylorCoeff_const_three_fourths_zero n⟩

/-- Direct refutation of Lemma 3.3 (`\label{Lem3}`, L382-387) without the hypothesis `α ≠ 0`. -/
theorem erratum_lem3_alpha_zero_false (n : ℕ) :
    ¬ (∀ f : (Fin n → ℂ) → ℂ, Complex.IsPolydiscStrictSchur n f →
      ‖Complex.holomorphicTaylorCoeff f 0 0‖ ≤ 1 - ‖f 0‖ ^ 2) := by
  intro h
  obtain ⟨f, hf, hlt⟩ := erratum_lem3_alpha_zero n
  exact hlt.not_ge (h f hf)

/-- Counterexample for Lemmas 3.2 and 3.5 (`\label{Lem2}`, L374-379, L397-402)
at `α = 0`: for `f ≡ 3 / 4`, `Complex.IsPolydiscStrictSchur n f` holds, yet at `z = 0` and
`α = 0` the inequality fails (`7 / 16 < 3 / 4`). -/
theorem erratum_lem2_lem5_alpha_zero (n : ℕ) :
    ∃ f : (Fin n → ℂ) → ℂ, ∃ z ∈ ball (0 : Fin n → ℂ) 1,
      Complex.IsPolydiscStrictSchur n f ∧
        (MultiIndex.factorial (0 : MultiIndex n) : ℝ) *
          ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ MultiIndex.degree (0 : MultiIndex n)) *
          (1 + ‖z‖) ^ (MultiIndex.degree (0 : MultiIndex n) -
            (Finset.univ.filter fun j : Fin n ↦ (0 : MultiIndex n) j ≠ 0).card) <
          ‖partialDerivVec ℂ 0 f z‖ :=
  ⟨fun _ ↦ (3 / 4 : ℂ), 0, mem_ball_self zero_lt_one,
    Complex.isPolydiscStrictSchur_iff.mpr ⟨differentiableOn_const _, fun _ _ ↦ by norm_num⟩,
    Complex.norm_partialDerivVec_const_three_fourths_zero n⟩

end AlphaZero

/-! ### Section 2: Domain Mismatch (`|f z| ≤ 1` on `ball 0 (1 / n)` vs `ball 0 1`) -/

section DomainMismatch

/-- Counterexample to the literal domain statement of Lemma 3.3 under `|f z| ≤ 1` only on
`ball 0 (1 / 2)` (`n = 2`): `f(z) = 2 * z 0` is entire and satisfies `‖f z‖ ≤ 1` on
`ball 0 (1 / 2)`, yet `‖holomorphicTaylorCoeff f 0 (Pi.single 0 1)‖ = 2 > 1 = 1 - ‖f 0‖ ^ 2`. -/
theorem erratum_domain_lem3 :
    ∃ f : (Fin 2 → ℂ) → ℂ,
      DifferentiableOn ℂ f (ball (0 : Fin 2 → ℂ) 1) ∧
        (∀ z ∈ ball (0 : Fin 2 → ℂ) (1 / 2), ‖f z‖ ≤ 1) ∧
        1 - ‖f 0‖ ^ 2 < ‖Complex.holomorphicTaylorCoeff f 0 (Pi.single 0 1)‖ := by
  let f : (Fin 2 → ℂ) → ℂ := fun z ↦ 2 * z 0
  have hf_diff : DifferentiableOn ℂ f (ball (0 : Fin 2 → ℂ) 1) :=
    ((differentiable_apply 0).const_mul 2).differentiableOn
  have hf_bnd : ∀ z ∈ ball (0 : Fin 2 → ℂ) (1 / 2), ‖f z‖ ≤ 1 := fun z hz ↦ by
    have hz0 : ‖z 0‖ < 1 / 2 := (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)
    have hnorm : ‖f z‖ = 2 * ‖z 0‖ := by
      dsimp [f]
      rw [norm_mul, Complex.norm_ofNat]
    linarith
  let α₀ : MultiIndex 2 := Pi.single 0 1
  let c : MultiIndex 2 → ℂ := fun α ↦ if α = α₀ then 2 else 0
  have hsum : ∀ z : Fin 2 → ℂ, f z = ∑ α ∈ ({α₀} : Finset (MultiIndex 2)),
      (∏ j : Fin 2, z j ^ α j) • c α := fun z ↦ by
    rw [Finset.sum_singleton, smul_eq_mul, Fin.prod_univ_two]
    simp [f, α₀, c, mul_comm]
  have hc_eq := holomorphicTaylorCoeff_eq_of_sum hf_diff
    (fun α hα ↦ by rw [Finset.mem_singleton] at hα; exact ite_eq_right hα) hsum
  refine ⟨f, hf_diff, hf_bnd, ?_⟩
  rw [hc_eq]
  have h0 : f 0 = 0 := by simp [f]
  have hc0 : c (Pi.single 0 1) = 2 := by simp [c, α₀]
  rw [h0, hc0]
  norm_num

/-- Direct refutation of the literal `ball 0 (1 / n)` domain hypothesis for Lemma 3.3 (`n = 2`). -/
theorem erratum_domain_lem3_false :
    ¬ (∀ f : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ f (ball (0 : Fin 2 → ℂ) 1) →
      (∀ z ∈ ball (0 : Fin 2 → ℂ) (1 / 2), ‖f z‖ ≤ 1) →
        ‖Complex.holomorphicTaylorCoeff f 0 (Pi.single 0 1)‖ ≤ 1 - ‖f 0‖ ^ 2) := by
  intro h
  obtain ⟨f, hf_diff, hf_bnd, hlt⟩ := erratum_domain_lem3
  exact hlt.not_ge (h f hf_diff hf_bnd)

private lemma erratum_domain_th21_aux (m : ℕ) (hm : 0 < m) :
    ∃ (f : (Fin (m + m) → ℂ) → ℂ) (z : Fin (m + m) → ℂ),
      DifferentiableOn ℂ f (ball (0 : Fin (m + m) → ℂ) 1) ∧
        (∀ w ∈ ball (0 : Fin (m + m) → ℂ) (1 / (m + m : ℝ)), ‖f w‖ ≤ 1) ∧
        z ∈ ball (0 : Fin (m + m) → ℂ) (1 / (m + m : ℝ)) ∧
        ‖z‖ = 1 / (3 * (m + m : ℝ)) ∧
        bohrSum f z = Real.sqrt m / 9 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hM_pos : 0 < (m : ℝ) * Real.sqrt m := mul_pos hm_pos hs_pos
  let M : ℝ := (m : ℝ) * Real.sqrt m
  let ω : Fin m → Fin m → ℂ :=
    fun j k ↦ Complex.exp (2 * Real.pi * Complex.I * (j.val * k.val : ℕ) / m)
  let f : (Fin (m + m) → ℂ) → ℂ := fun w ↦ (1 / (M : ℂ)) *
    ∑ j : Fin m, ∑ k : Fin m, ω j k * (((m + m : ℕ) : ℂ) * w (Fin.castAdd m j)) *
      (((m + m : ℕ) : ℂ) * w (Fin.natAdd m k))
  have hf_diff : DifferentiableOn ℂ f (ball (0 : Fin (m + m) → ℂ) 1) := by
    refine Differentiable.differentiableOn ?_
    refine (Differentiable.fun_sum fun j _ ↦ Differentiable.fun_sum fun k _ ↦ ?_).const_mul _
    exact (((differentiable_apply (Fin.castAdd m j)).const_mul _).const_mul (ω j k)).mul
      ((differentiable_apply (Fin.natAdd m k)).const_mul _)
  have hf_bnd : ∀ w ∈ ball (0 : Fin (m + m) → ℂ) (1 / (m + m : ℝ)), ‖f w‖ ≤ 1 := fun w hw ↦ by
    let u : Fin m → ℂ := fun j ↦ ((m + m : ℕ) : ℂ) * w (Fin.castAdd m j)
    let v : Fin m → ℂ := fun k ↦ ((m + m : ℕ) : ℂ) * w (Fin.natAdd m k)
    let y : Fin m → ℂ := fun k ↦ ∑ j : Fin m, ω j k * u j
    have hmm_pos : (0 : ℝ) < (m + m : ℝ) := by linarith
    have hu_le : ∀ j : Fin m, ‖u j‖ ≤ 1 := fun j ↦ by
      have hlt : ‖w (Fin.castAdd m j)‖ < 1 / (m + m : ℝ) :=
        (norm_le_pi_norm w _).trans_lt (mem_ball_zero_iff.mp hw)
      dsimp [u]
      rw [norm_mul, Complex.norm_natCast, Nat.cast_add]
      exact ((mul_lt_mul_of_pos_left hlt hmm_pos).trans_eq (mul_one_div_cancel hmm_pos.ne')).le
    have hv_le : ∀ k : Fin m, ‖v k‖ ≤ 1 := fun k ↦ by
      have hlt : ‖w (Fin.natAdd m k)‖ < 1 / (m + m : ℝ) :=
        (norm_le_pi_norm w _).trans_lt (mem_ball_zero_iff.mp hw)
      dsimp [v]
      rw [norm_mul, Complex.norm_natCast, Nat.cast_add]
      exact ((mul_lt_mul_of_pos_left hlt hmm_pos).trans_eq (mul_one_div_cancel hmm_pos.ne')).le
    have hy_parseval : ∑ k : Fin m, ‖y k‖ ^ 2 = (m : ℝ) * ∑ j : Fin m, ‖u j‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
      have hsq_c : ∀ a : ℂ, ((‖a‖ ^ 2 : ℝ) : ℂ) = a * starRingEnd ℂ a := fun a ↦ by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [hsq_c, y, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : (∑ j₁ : Fin m, ∑ k : Fin m, ∑ j₂ : Fin m,
          ω j₁ k * u j₁ * (starRingEnd ℂ (ω j₂ k) * starRingEnd ℂ (u j₂))) =
          ∑ j₁ : Fin m, ∑ j₂ : Fin m, (u j₁ * starRingEnd ℂ (u j₂)) *
            ∑ k : Fin m, ω j₁ k * starRingEnd ℂ (ω j₂ k) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hinner]
      have hdiag : (∑ j₁ : Fin m, ∑ j₂ : Fin m, (u j₁ * starRingEnd ℂ (u j₂)) *
          ∑ k : Fin m, ω j₁ k * starRingEnd ℂ (ω j₂ k)) =
          ∑ j₁ : Fin m, (m : ℂ) * (u j₁ * starRingEnd ℂ (u j₁)) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_eq_single j₁]
        · rw [show (∑ k : Fin m, ω j₁ k * starRingEnd ℂ (ω j₁ k)) = (m : ℂ) from
            (rootOfUnity_ortho hm j₁ j₁).trans (ite_eq_left rfl)]
          ring
        · intro j₂ _ hj₂
          rw [show (∑ k : Fin m, ω j₁ k * starRingEnd ℂ (ω j₂ k)) = 0 from
            (rootOfUnity_ortho hm j₁ j₂).trans (ite_eq_right hj₂.symm), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
      rw [hdiag, ← Finset.mul_sum]
    have hu_sum : ∑ j : Fin m, ‖u j‖ ^ 2 ≤ m := by
      calc ∑ j : Fin m, ‖u j‖ ^ 2
          ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have := hu_le j; have := norm_nonneg (u j); nlinarith
        _ = m := by simp
    have hv_sum : ∑ k : Fin m, ‖v k‖ ^ 2 ≤ m := by
      calc ∑ k : Fin m, ‖v k‖ ^ 2
          ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            have := hv_le k; have := norm_nonneg (v k); nlinarith
        _ = m := by simp
    have hsum_rew : (∑ j : Fin m, ∑ k : Fin m, ω j k * u j * v k) =
        ∑ k : Fin m, y k * v k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [y]; rw [Finset.sum_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin m ↦ ‖y k‖)
      (fun k : Fin m ↦ ‖v k‖)
    have hsq_le : (∑ k : Fin m, ‖y k‖ * ‖v k‖) ^ 2 ≤ M ^ 2 := by
      calc (∑ k : Fin m, ‖y k‖ * ‖v k‖) ^ 2
          ≤ (∑ k : Fin m, ‖y k‖ ^ 2) * (∑ k : Fin m, ‖v k‖ ^ 2) := hcs
        _ ≤ ((m : ℝ) * m) * m := by
            rw [hy_parseval]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hu_sum hm_pos.le) hv_sum
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = M ^ 2 := by
            dsimp [M]
            rw [mul_pow, Real.sq_sqrt hm_pos.le]
            ring
    have hsum_norm : ‖∑ k : Fin m, y k * v k‖ ≤ M := by
      calc ‖∑ k : Fin m, y k * v k‖
          ≤ ∑ k : Fin m, ‖y k‖ * ‖v k‖ := (norm_sum_le _ _).trans_eq <|
            Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
        _ ≤ M := le_of_sq_le_sq hsq_le hM_pos.le
    have hf_eq : f w = (1 / (M : ℂ)) * ∑ k : Fin m, y k * v k := by
      dsimp [f]; rw [← hsum_rew]
    rw [hf_eq, norm_mul, one_div, norm_inv, Complex.norm_of_nonneg hM_pos.le, ← div_eq_inv_mul]
    exact (div_le_one hM_pos).mpr hsum_norm
  let β : Fin m → Fin m → MultiIndex (m + m) :=
    fun j k ↦ Pi.single (Fin.castAdd m j) 1 + Pi.single (Fin.natAdd m k) 1
  have hlt_idx : ∀ j k : Fin m, Fin.castAdd m j ≠ Fin.natAdd m k := fun j k hne ↦ by
    have hv := congrArg Fin.val hne
    rw [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hβ_inj : Injective (fun p : Fin m × Fin m ↦ β p.1 p.2) := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
    have hj : j₁ = j₂ := by
      by_contra hne
      have hjne : Fin.castAdd m j₁ ≠ Fin.castAdd m j₂ := fun h' ↦ hne <| by
        have hv := congrArg Fin.val h'
        rw [Fin.val_castAdd, Fin.val_castAdd] at hv
        exact Fin.ext hv
      have h1 := congrFun h (Fin.castAdd m j₁)
      change ((Pi.single (Fin.castAdd m j₁) 1 + Pi.single (Fin.natAdd m k₁) 1 :
          MultiIndex (m + m)) (Fin.castAdd m j₁)) =
        ((Pi.single (Fin.castAdd m j₂) 1 + Pi.single (Fin.natAdd m k₂) 1 :
          MultiIndex (m + m)) (Fin.castAdd m j₁)) at h1
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (hlt_idx j₁ k₁),
        Pi.single_eq_of_ne hjne,
        Pi.single_eq_of_ne (hlt_idx j₁ k₂)] at h1
      omega
    have hk : k₁ = k₂ := by
      by_contra hne
      have hkne : Fin.natAdd m k₁ ≠ Fin.natAdd m k₂ := fun h' ↦ hne <| by
        have hv := congrArg Fin.val h'
        rw [Fin.val_natAdd, Fin.val_natAdd] at hv
        exact Fin.ext (by omega)
      have h1 := congrFun h (Fin.natAdd m k₁)
      change ((Pi.single (Fin.castAdd m j₁) 1 + Pi.single (Fin.natAdd m k₁) 1 :
          MultiIndex (m + m)) (Fin.natAdd m k₁)) =
        ((Pi.single (Fin.castAdd m j₂) 1 + Pi.single (Fin.natAdd m k₂) 1 :
          MultiIndex (m + m)) (Fin.natAdd m k₁)) at h1
      rw [Pi.add_apply, Pi.add_apply,
        Pi.single_eq_of_ne (hlt_idx j₁ k₁).symm, Pi.single_eq_same,
        Pi.single_eq_of_ne (hlt_idx j₂ k₁).symm,
        Pi.single_eq_of_ne hkne] at h1
      omega
    exact Prod.ext hj hk
  have hβ_mem : ∀ j k : Fin m, β j k ∈ Complex.degreeEqFinset (m + m) 2 := fun j k ↦ by
    rw [Complex.mem_degreeEqFinset_iff]
    dsimp [β]
    rw [MultiIndex.degree_add, MultiIndex.degree_single, MultiIndex.degree_single]
  let A : ℝ := ((m + m : ℕ) : ℝ) ^ 2 / M
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let c : MultiIndex (m + m) → ℂ := fun α ↦
    ∑ j : Fin m, ∑ k : Fin m, if α = β j k then (A : ℂ) * ω j k else 0
  have hc_deg : ∀ α, α ∉ Complex.degreeEqFinset (m + m) 2 → c α = 0 := fun α hα ↦ by
    dsimp [c]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    exact ite_eq_right fun (heq : α = β j k) ↦ hα (heq ▸ hβ_mem j k)
  have hf_sum : ∀ w : Fin (m + m) → ℂ,
      f w = ∑ α ∈ Complex.degreeEqFinset (m + m) 2, (∏ i : Fin (m + m), w i ^ α i) • c α :=
    fun w ↦ by
      have hprod_β : ∀ j k : Fin m,
          (∏ i : Fin (m + m), w i ^ (β j k i)) = w (Fin.castAdd m j) * w (Fin.natAdd m k) :=
        fun j k ↦ by
          have hmon : (∏ i : Fin (m + m), w i ^ (β j k i)) = MultiIndex.monomial w (β j k) := rfl
          rw [hmon, show β j k = Pi.single (Fin.castAdd m j) 1 + Pi.single (Fin.natAdd m k) 1
            from rfl, MultiIndex.monomial_add_right, MultiIndex.monomial_single,
            MultiIndex.monomial_single, pow_one, pow_one]
      have hinner : ∀ j k : Fin m,
          (∑ α ∈ Complex.degreeEqFinset (m + m) 2,
            if α = β j k then (∏ i : Fin (m + m), w i ^ α i) * ((A : ℂ) * ω j k) else 0) =
            (A : ℂ) * ω j k * w (Fin.castAdd m j) * w (Fin.natAdd m k) := fun j k ↦ by
        rw [Finset.sum_ite_eq', ite_eq_left (hβ_mem j k), hprod_β j k]
        ring
      have hcomm1 : (∑ j : Fin m, ∑ k : Fin m, ∑ α ∈ Complex.degreeEqFinset (m + m) 2,
            if α = β j k then (∏ i : Fin (m + m), w i ^ α i) * ((A : ℂ) * ω j k) else 0) =
          ∑ j : Fin m, ∑ α ∈ Complex.degreeEqFinset (m + m) 2, ∑ k : Fin m,
            if α = β j k then (∏ i : Fin (m + m), w i ^ α i) * ((A : ℂ) * ω j k) else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      calc f w
          = ∑ j : Fin m, ∑ k : Fin m,
              (A : ℂ) * ω j k * w (Fin.castAdd m j) * w (Fin.natAdd m k) := by
            dsimp [f, A]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast
            ring
        _ = ∑ j : Fin m, ∑ k : Fin m, ∑ α ∈ Complex.degreeEqFinset (m + m) 2,
              if α = β j k then (∏ i : Fin (m + m), w i ^ α i) * ((A : ℂ) * ω j k) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (hinner j k).symm
        _ = ∑ j : Fin m, ∑ α ∈ Complex.degreeEqFinset (m + m) 2, ∑ k : Fin m,
              if α = β j k then (∏ i : Fin (m + m), w i ^ α i) * ((A : ℂ) * ω j k) else 0 :=
            hcomm1
        _ = ∑ α ∈ Complex.degreeEqFinset (m + m) 2, ∑ j : Fin m, ∑ k : Fin m,
              if α = β j k then (∏ i : Fin (m + m), w i ^ α i) * ((A : ℂ) * ω j k) else 0 :=
            Finset.sum_comm
        _ = ∑ α ∈ Complex.degreeEqFinset (m + m) 2, (∏ i : Fin (m + m), w i ^ α i) • c α := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            simp only [c, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]
  have hc_eq := holomorphicTaylorCoeff_eq_of_sum hf_diff hc_deg hf_sum
  have h2m_pos : (0 : ℝ) < (m + m : ℝ) := by linarith
  let r₀ : ℝ := 1 / (3 * (m + m : ℝ))
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  let z : Fin (m + m) → ℂ := fun _ ↦ (r₀ : ℂ)
  have : Nonempty (Fin (m + m)) := ⟨⟨0, by omega⟩⟩
  have hz_norm : ‖z‖ = r₀ := by
    dsimp [z]
    rw [pi_norm_const, Complex.norm_of_nonneg hr₀_pos.le]
  have hz_mem : z ∈ ball (0 : Fin (m + m) → ℂ) (1 / (m + m : ℝ)) := by
    rw [mem_ball_zero_iff, hz_norm]
    exact one_div_lt_one_div_of_lt h2m_pos (by linarith)
  have hbs : bohrSum f z = Real.sqrt m / 9 := by
    rw [bohrSum_apply, hc_eq]
    have hzero_k : ∀ k : ℕ, k ≠ 2 →
        (∑ α ∈ Complex.degreeEqFinset (m + m) k, ‖c α‖ * ∏ i : Fin (m + m), ‖z i‖ ^ α i) = 0 :=
      fun k hk ↦ Finset.sum_eq_zero fun α hα ↦ by
        have hnot : α ∉ Complex.degreeEqFinset (m + m) 2 := fun h2 ↦
          hk ((Complex.mem_degreeEqFinset_iff.mp hα).symm.trans
            (Complex.mem_degreeEqFinset_iff.mp h2))
        rw [hc_deg α hnot, norm_zero, zero_mul]
    rw [tsum_eq_single 2 hzero_k]
    classical
    let T : Finset (MultiIndex (m + m)) :=
      Finset.univ.image (fun p : Fin m × Fin m ↦ β p.1 p.2)
    have hT_sub : T ⊆ Complex.degreeEqFinset (m + m) 2 := fun α hα ↦ by
      rcases Finset.mem_image.mp hα with ⟨⟨j, k⟩, _, rfl⟩
      exact hβ_mem j k
    have hzero_off : ∀ α ∈ Complex.degreeEqFinset (m + m) 2, α ∉ T →
        ‖c α‖ * ∏ i : Fin (m + m), ‖z i‖ ^ α i = 0 := fun α _ hαT ↦ by
      have hc0 : c α = 0 := by
        dsimp [c]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        exact ite_eq_right fun heq ↦
          hαT (Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, heq.symm⟩)
      rw [hc0, norm_zero, zero_mul]
    rw [← Finset.sum_subset hT_sub hzero_off]
    change ∑ α ∈ Finset.univ.image (fun p : Fin m × Fin m ↦ β p.1 p.2),
        ‖c α‖ * ∏ i : Fin (m + m), ‖z i‖ ^ α i = Real.sqrt m / 9
    rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hβ_inj h)]
    have hterm : ∀ p : Fin m × Fin m,
        ‖c (β p.1 p.2)‖ * ∏ i : Fin (m + m), ‖z i‖ ^ (β p.1 p.2 i) = A * r₀ ^ 2 :=
      fun ⟨j, k⟩ ↦ by
        have hc_val : c (β j k) = (A : ℂ) * ω j k := by
          dsimp [c]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro k' _ hk'
              exact ite_eq_right fun (h : β j k = β j k') ↦
                hk' (congrArg Prod.snd (hβ_inj (a₁ := (j, k)) (a₂ := (j, k')) h)).symm
            · intro hk'; exact absurd (Finset.mem_univ k) hk'
          · intro j' _ hj'
            refine Finset.sum_eq_zero fun k' _ ↦ ?_
            exact ite_eq_right fun (h : β j k = β j' k') ↦
              hj' (congrArg Prod.fst (hβ_inj (a₁ := (j, k)) (a₂ := (j', k')) h)).symm
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        have hω_norm : ‖ω j k‖ = 1 := by
          dsimp [ω]
          rw [show (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / m) =
            ((2 * Real.pi * ((j.val * k.val : ℕ) : ℝ) / m : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hc_norm : ‖c (β j k)‖ = A := by
          rw [hc_val, norm_mul, hω_norm, mul_one, Complex.norm_of_nonneg hA_pos.le]
        have hprod_norm : (∏ i : Fin (m + m), ‖z i‖ ^ (β j k i)) = r₀ ^ 2 := by
          have hz_c : ∀ i : Fin (m + m), ‖z i‖ = r₀ := fun _ ↦ by
            dsimp [z]; exact Complex.norm_of_nonneg hr₀_pos.le
          simp_rw [hz_c, Finset.prod_pow_eq_pow_sum, ← MultiIndex.degree_def]
          rw [Complex.mem_degreeEqFinset_iff.mp (hβ_mem j k)]
        rw [hc_norm, hprod_norm]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [A, M, r₀]
    rw [Nat.cast_mul, Nat.cast_add]
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hm_pos.ne', hs_pos.ne', h2m_pos.ne']
    nlinarith [hsq]
  exact ⟨f, z, hf_diff, hf_bnd, hz_mem, hz_norm, hbs⟩

/-- Counterexample to the literal domain statement of Theorem 2.1 (`L259`) in dimension `n = 200`:
an explicit entire bipartite DFT quadratic form `f` satisfies `‖f w‖ ≤ 1` on `ball 0 (1 / 200)`,
yet at `z = fun _ ↦ 1 / 600` (`‖z‖ = 1 / (3 * 200)`), `bohrSum f z = 10 / 9 > 1`. -/
theorem erratum_domain_th21 :
    ∃ (f : (Fin 200 → ℂ) → ℂ) (z : Fin 200 → ℂ),
      DifferentiableOn ℂ f (ball (0 : Fin 200 → ℂ) 1) ∧
        (∀ w ∈ ball (0 : Fin 200 → ℂ) (1 / 200), ‖f w‖ ≤ 1) ∧
        z ∈ ball (0 : Fin 200 → ℂ) (1 / 200) ∧
        ‖z‖ = 1 / (3 * (200 : ℝ)) ∧
        bohrSum f z = 10 / 9 ∧
        1 < bohrSum f z := by
  obtain ⟨f, z, h1, h2, h3, h4, h5⟩ := erratum_domain_th21_aux 100 (by norm_num)
  have h10 : Real.sqrt (100 : ℕ) = 10 := by
    rw [Nat.cast_ofNat, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbs : bohrSum f z = 10 / 9 := by rw [h5, h10]
  refine ⟨f, z, h1, ?_, ?_, ?_, hbs, by linarith⟩
  · simpa [show (100 : ℝ) + 100 = 200 by norm_num] using h2
  · simpa [show (100 : ℝ) + 100 = 200 by norm_num] using h3
  · simpa [show (100 : ℝ) + 100 = 200 by norm_num] using h4

/-- Counterexample to the literal domain statement of Corollary 4.1 (`L295-298`) under
`|f z| ≤ 1` only on `ball 0 (1 / 2)` (`n = 2, m = 1, N = 1`): an explicit univariate polynomial
in `2 * z 0` is entire, satisfies `‖f w‖ ≤ 1` on `ball 0 (1 / 2)`, yet at
`z = (-(137 / 1000), 0)` (`‖z‖ ≤ bohrRogosinskiRadius 1 2 1`),
`1 < bohrRogosinskiSum f (fun w i ↦ w i ^ 1) 1 z`. -/
theorem erratum_domain_cor41 :
    ∃ (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ),
      DifferentiableOn ℂ f (ball (0 : Fin 2 → ℂ) 1) ∧
        (∀ w ∈ ball (0 : Fin 2 → ℂ) (1 / 2), ‖f w‖ ≤ 1) ∧
        z ∈ ball (0 : Fin 2 → ℂ) (1 / 2) ∧
        ‖z‖ ≤ bohrRogosinskiRadius 1 2 1 ∧
        1 < bohrRogosinskiSum f (fun w i ↦ w i ^ 1) 1 z := by
  let a : ℝ := 4 / 5
  let J : ℕ := 30
  let M : ℝ := 1 + (1 + a) * a ^ J
  have ha_mem : a ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num [a], by norm_num [a]⟩
  have ha_abs : |a| < 1 := by norm_num [a]
  have hM_pos : 0 < M := by dsimp [M, a]; positivity
  let f : (Fin 2 → ℂ) → ℂ := fun w ↦ (1 / (M : ℂ)) *
    ((a : ℂ) - ((1 - a ^ 2 : ℝ) : ℂ) *
      ∑ j ∈ Finset.range J, (a : ℂ) ^ j * (2 * w 0) ^ (j + 1))
  have hf_diff : DifferentiableOn ℂ f (ball (0 : Fin 2 → ℂ) 1) := by
    refine Differentiable.differentiableOn ?_
    refine ((differentiable_const _).sub ((Differentiable.fun_sum fun j _ ↦
      (((differentiable_apply 0).const_mul 2).pow (j + 1)).const_mul _).const_mul _)).const_mul _
  have hpoly_id : ∀ ζ : ℂ, 1 - (a : ℂ) * ζ ≠ 0 →
      (a : ℂ) - ((1 - a ^ 2 : ℝ) : ℂ) * ∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ ^ (j + 1) =
        Complex.bohrExtremal a ζ +
          ((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ J * ζ ^ (J + 1) / (1 - (a : ℂ) * ζ) := by
    intro ζ hden
    have hgeom : (∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ ^ (j + 1)) * (1 - (a : ℂ) * ζ) =
        ζ * (1 - (a : ℂ) ^ J * ζ ^ J) := by
      have h1 : (∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ ^ (j + 1)) =
          ζ * ∑ j ∈ Finset.range J, ((a : ℂ) * ζ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, pow_succ']
        ring
      rw [h1, mul_assoc, ← neg_sub ((a : ℂ) * ζ) 1, mul_neg, mul_neg, geom_sum_mul ((a : ℂ) * ζ) J,
        mul_pow]
      ring
    apply mul_right_cancel₀ hden
    rw [add_mul, div_mul_cancel₀ _ hden, Complex.bohrExtremal_apply, div_mul_cancel₀ _ hden,
      sub_mul, mul_assoc, hgeom]
    push_cast
    ring
  have hf_bnd : ∀ w ∈ ball (0 : Fin 2 → ℂ) (1 / 2), ‖f w‖ ≤ 1 := fun w hw ↦ by
    let ζ : ℂ := 2 * w 0
    have hζ_lt : ‖ζ‖ < 1 := by
      have hw0 : ‖w 0‖ < 1 / 2 := (norm_le_pi_norm w 0).trans_lt (mem_ball_zero_iff.mp hw)
      dsimp [ζ]; rw [norm_mul, Complex.norm_ofNat]; linarith
    have hden_pos : 0 < 1 - a := by norm_num [a]
    have hden_ge : 1 - a ≤ ‖1 - (a : ℂ) * ζ‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) ((a : ℂ) * ζ)
      have haz : ‖(a : ℂ) * ζ‖ ≤ a := by
        rw [norm_mul, Complex.norm_of_nonneg ha_mem.1]
        exact mul_le_of_le_one_right ha_mem.1 hζ_lt.le
      rw [norm_one] at h1
      linarith
    have hden_ne : 1 - (a : ℂ) * ζ ≠ 0 :=
      norm_ne_zero_iff.mp (lt_of_lt_of_le hden_pos hden_ge).ne'
    have hbe_lt : ‖Complex.bohrExtremal a ζ‖ < 1 :=
      (Complex.isUnitDiscSelfMap_bohrExtremal ha_abs).norm_lt_one (mem_ball_zero_iff.mpr hζ_lt)
    have hrem_le : ‖((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ J * ζ ^ (J + 1) / (1 - (a : ℂ) * ζ)‖ ≤
        (1 + a) * a ^ J := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg (by norm_num [a]),
        norm_pow, Complex.norm_of_nonneg ha_mem.1, norm_pow]
      have hnum_le : (1 - a ^ 2) * a ^ J * ‖ζ‖ ^ (J + 1) ≤ (1 - a ^ 2) * a ^ J :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hζ_lt.le)
      calc (1 - a ^ 2) * a ^ J * ‖ζ‖ ^ (J + 1) / ‖1 - (a : ℂ) * ζ‖
          ≤ (1 - a ^ 2) * a ^ J / (1 - a) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
        _ = (1 + a) * a ^ J := by
            have hid : 1 - a ^ 2 = (1 + a) * (1 - a) := by ring
            rw [hid, mul_assoc, mul_comm (1 - a), ← mul_assoc, mul_div_cancel_right₀ _ hden_pos.ne']
    have hpoly_le : ‖(a : ℂ) - ((1 - a ^ 2 : ℝ) : ℂ) *
        ∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ ^ (j + 1)‖ ≤ M := by
      rw [hpoly_id ζ hden_ne]
      have htri := norm_add_le (Complex.bohrExtremal a ζ)
        (((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ J * ζ ^ (J + 1) / (1 - (a : ℂ) * ζ))
      have hM_def : M = 1 + (1 + a) * a ^ J := rfl
      linarith
    change ‖(1 / (M : ℂ)) * ((a : ℂ) - ((1 - a ^ 2 : ℝ) : ℂ) *
        ∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ ^ (j + 1))‖ ≤ 1
    rw [norm_mul, show ‖(1 / (M : ℂ))‖ = 1 / M by
      rw [one_div, norm_inv, Complex.norm_of_nonneg hM_pos.le, one_div]]
    calc (1 / M) * ‖(a : ℂ) - ((1 - a ^ 2 : ℝ) : ℂ) *
          ∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ ^ (j + 1)‖
        ≤ (1 / M) * M := mul_le_mul_of_nonneg_left hpoly_le (by positivity)
      _ = 1 := one_div_mul_cancel hM_pos.ne'
  let S : Finset (MultiIndex 2) := (Finset.range (J + 1)).image (fun k ↦ Pi.single 0 k)
  let c : MultiIndex 2 → ℂ := fun α ↦
    if α 1 = 0 ∧ α 0 ≤ J then
      (if α 0 = 0 then ((a / M : ℝ) : ℂ)
        else -(((1 - a ^ 2) * a ^ (α 0 - 1) * 2 ^ (α 0) / M : ℝ) : ℂ))
    else 0
  have hc0 : ∀ α, α ∉ S → c α = 0 := fun α hα ↦ by
    dsimp [c]
    by_cases h : α 1 = 0 ∧ α 0 ≤ J
    · exfalso
      apply hα
      refine Finset.mem_image.mpr ⟨α 0, Finset.mem_range.mpr (Nat.lt_succ_of_le h.2), ?_⟩
      ext i; fin_cases i
      · simp
      · simp [h.1]
    · exact ite_eq_right h
  have hsingle_inj : Injective (fun k : ℕ ↦ (Pi.single 0 k : MultiIndex 2)) := fun k₁ k₂ h ↦ by
    simpa using congrFun h 0
  have hf_sum : ∀ w : Fin 2 → ℂ, f w = ∑ α ∈ S, (∏ j : Fin 2, w j ^ α j) • c α := fun w ↦ by
    dsimp [S]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hsingle_inj h), Finset.sum_range_succ']
    have h0_term : (∏ j : Fin 2, w j ^ (Pi.single 0 0 : MultiIndex 2) j) • c (Pi.single 0 0) =
        ((a / M : ℝ) : ℂ) := by
      simp [c]
    have hk_term : ∀ j ∈ Finset.range J,
        (∏ i : Fin 2, w i ^ (Pi.single 0 (j + 1) : MultiIndex 2) i) • c (Pi.single 0 (j + 1)) =
          -((1 / (M : ℂ)) * (((1 - a ^ 2 : ℝ) : ℂ) * ((a : ℂ) ^ j * (2 * w 0) ^ (j + 1)))) :=
      fun j hj ↦ by
        have hj1 : j + 1 ≤ J := Finset.mem_range.mp hj
        have hc_val : c (Pi.single 0 (j + 1)) =
            -(((1 - a ^ 2) * a ^ j * 2 ^ (j + 1) / M : ℝ) : ℂ) := by
          dsimp [c]
          have hcond : (Pi.single 0 (j + 1) : MultiIndex 2) 1 = 0 ∧
              (Pi.single 0 (j + 1) : MultiIndex 2) 0 ≤ J := by
            simp [hj1]
          rw [ite_eq_left hcond]
          simp
        rw [Fin.prod_univ_two, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), pow_zero,
          mul_one, hc_val, smul_eq_mul, mul_pow]
        push_cast
        ring
    simp_rw [smul_eq_mul] at h0_term hk_term ⊢
    rw [h0_term, Finset.sum_congr rfl hk_term, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, add_comm]
    dsimp [f]
    push_cast
    ring
  have hc_eq := holomorphicTaylorCoeff_eq_of_sum hf_diff hc0 hf_sum
  let r : ℝ := 137 / 1000
  let z : Fin 2 → ℂ := fun i ↦ if i = 0 then -(r : ℂ) else 0
  have hz_norm : ‖z‖ = r := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num [r])).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp [z, Real.norm_of_nonneg (by norm_num [r] : 0 ≤ r)]
      · simp [z]; norm_num [r]
    · have h0 : ‖z 0‖ = r := by simp [z, Real.norm_of_nonneg (by norm_num [r] : 0 ≤ r)]
      exact h0.symm.le.trans (norm_le_pi_norm z 0)
  have hz_mem : z ∈ ball (0 : Fin 2 → ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num [r]
  have hz_le_R : ‖z‖ ≤ bohrRogosinskiRadius 1 2 1 := by
    rw [hz_norm]
    have hpsi_neg : psiBohrRogosinski 1 2 1 r < 0 := by
      rw [psiBohrRogosinski_apply]; norm_num [r]
    by_contra hlt
    push Not at hlt
    exact absurd hlt.le (not_le_of_gt <| by
      have hpos := psiBohrRogosinski_pos_of_gt le_rfl (by omega) le_rfl hlt
      linarith)
  have hfz_lb : (a + 2 * r) / (1 + 2 * a * r) / M -
      (1 - a ^ 2) * a ^ J * (1 / 2) ^ (J + 1) / ((1 + 2 * a * r) * M) ≤ ‖f z‖ := by
    let ζ₀ : ℂ := 2 * z 0
    have hζ₀ : ζ₀ = -((2 * r : ℝ) : ℂ) := by
      dsimp [ζ₀, z]; push_cast; ring
    have hden_val : 1 - (a : ℂ) * ζ₀ = ((1 + 2 * a * r : ℝ) : ℂ) := by
      rw [hζ₀]; push_cast; ring
    have hden_pos : 0 < 1 + 2 * a * r := by norm_num [a, r]
    have hden_ne : 1 - (a : ℂ) * ζ₀ ≠ 0 := by
      rw [hden_val]; exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hbe_val : Complex.bohrExtremal a ζ₀ = (((a + 2 * r) / (1 + 2 * a * r) : ℝ) : ℂ) := by
      rw [Complex.bohrExtremal_apply, hζ₀]
      push_cast
      ring
    have hbe_norm : ‖Complex.bohrExtremal a ζ₀‖ = (a + 2 * r) / (1 + 2 * a * r) := by
      rw [hbe_val, Complex.norm_of_nonneg (by norm_num [a, r])]
    have hrem_ub : ‖((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ J * ζ₀ ^ (J + 1) /
        (1 - (a : ℂ) * ζ₀)‖ ≤
        (1 - a ^ 2) * a ^ J * (1 / 2) ^ (J + 1) / (1 + 2 * a * r) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg (by norm_num [a]),
        norm_pow, Complex.norm_of_nonneg ha_mem.1, norm_pow, hden_val,
        Complex.norm_of_nonneg hden_pos.le, hζ₀, norm_neg,
        Complex.norm_of_nonneg (by norm_num [r])]
      have h2r_le : 2 * r ≤ 1 / 2 := by norm_num [r]
      have hpow : (2 * r) ^ (J + 1) ≤ (1 / 2 : ℝ) ^ (J + 1) :=
        pow_le_pow_left₀ (by norm_num [r]) h2r_le _
      gcongr
    have hpoly_lb : (a + 2 * r) / (1 + 2 * a * r) -
        (1 - a ^ 2) * a ^ J * (1 / 2) ^ (J + 1) / (1 + 2 * a * r) ≤
        ‖(a : ℂ) - ((1 - a ^ 2 : ℝ) : ℂ) *
          ∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ₀ ^ (j + 1)‖ := by
      rw [hpoly_id ζ₀ hden_ne]
      have hsub := norm_sub_norm_le (Complex.bohrExtremal a ζ₀)
        (-(((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ J * ζ₀ ^ (J + 1) / (1 - (a : ℂ) * ζ₀)))
      rw [sub_neg_eq_add, norm_neg, hbe_norm] at hsub
      linarith
    have hfz_eq : f z = (1 / (M : ℂ)) * ((a : ℂ) - ((1 - a ^ 2 : ℝ) : ℂ) *
        ∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ₀ ^ (j + 1)) := rfl
    rw [hfz_eq, norm_mul, show ‖(1 / (M : ℂ))‖ = 1 / M by
      rw [one_div, norm_inv, Complex.norm_of_nonneg hM_pos.le, one_div]]
    calc (a + 2 * r) / (1 + 2 * a * r) / M -
          (1 - a ^ 2) * a ^ J * (1 / 2) ^ (J + 1) / ((1 + 2 * a * r) * M)
        = (1 / M) * ((a + 2 * r) / (1 + 2 * a * r) -
            (1 - a ^ 2) * a ^ J * (1 / 2) ^ (J + 1) / (1 + 2 * a * r)) := by ring
      _ ≤ (1 / M) * ‖(a : ℂ) - ((1 - a ^ 2 : ℝ) : ℂ) *
            ∑ j ∈ Finset.range J, (a : ℂ) ^ j * ζ₀ ^ (j + 1)‖ :=
          mul_le_mul_of_nonneg_left hpoly_lb (by positivity)
  have htail_eq :
      (∑' i : ℕ, ∑ α ∈ Complex.degreeEqFinset 2 ((i + 1) * 1),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 2, ‖z j‖ ^ α j) =
        ((1 - a ^ 2) * (2 * r) / M) * ((1 - (a * (2 * r)) ^ J) / (1 - a * (2 * r))) := by
    rw [hc_eq]
    have hslice : ∀ k : ℕ,
        (∑ α ∈ Complex.degreeEqFinset 2 ((k + 1) * 1),
          ‖c α‖ * ∏ j : Fin 2, ‖z j‖ ^ α j) =
          if k < J then ((1 - a ^ 2) * (2 * r) / M) * (a * (2 * r)) ^ k else 0 := fun k ↦ by
      rw [mul_one]
      let α₁ : MultiIndex 2 := Pi.single 0 (k + 1)
      have hα₁_mem : α₁ ∈ Complex.degreeEqFinset 2 (k + 1) := by
        rw [Complex.mem_degreeEqFinset_iff]; simp [α₁]
      rw [Finset.sum_eq_single α₁]
      · have hprod : (∏ j : Fin 2, ‖z j‖ ^ α₁ j) = r ^ (k + 1) := by
          rw [Fin.prod_univ_two]
          simp [α₁, z, Real.norm_of_nonneg (by norm_num [r] : 0 ≤ r)]
        rw [hprod]
        split_ifs with hk
        · have hc_val : c α₁ = -(((1 - a ^ 2) * a ^ k * 2 ^ (k + 1) / M : ℝ) : ℂ) := by
            dsimp [c, α₁]
            have hcond : (Pi.single 0 (k + 1) : MultiIndex 2) 1 = 0 ∧
                (Pi.single 0 (k + 1) : MultiIndex 2) 0 ≤ J := by
              simp; omega
            rw [ite_eq_left hcond]
            simp
          rw [hc_val, norm_neg, Complex.norm_of_nonneg (by positivity)]
          rw [pow_succ r k, pow_succ (2 : ℝ) k, mul_pow, mul_pow]
          ring
        · have hc_val : c α₁ = 0 := by
            dsimp [c, α₁]
            exact ite_eq_right (by simp; omega)
          rw [hc_val, norm_zero, zero_mul]
      · intro α hα hne
        have hα1 : α 1 ≠ 0 := fun h0 ↦ by
          have hdeg : α 0 + α 1 = k + 1 := by
            simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
              Complex.mem_degreeEqFinset_iff.mp hα
          apply hne
          ext i; fin_cases i <;> simp [α₁, h0, show α 0 = k + 1 by omega]
        have hz1 : ‖z 1‖ ^ α 1 = 0 := by simp [z, zero_pow hα1]
        rw [Fin.prod_univ_two, hz1, mul_zero, mul_zero]
      · intro hnot; exact absurd hα₁_mem hnot
    simp_rw [hslice]
    rw [tsum_eq_sum (s := Finset.range J) fun k hk ↦ ite_eq_right (by simpa using hk)]
    have hcongr : ∑ k ∈ Finset.range J,
        (if k < J then ((1 - a ^ 2) * (2 * r) / M) * (a * (2 * r)) ^ k else 0) =
        ((1 - a ^ 2) * (2 * r) / M) * ∑ k ∈ Finset.range J, (a * (2 * r)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact ite_eq_left (Finset.mem_range.mp hk)
    rw [hcongr, geom_sum_eq (by norm_num [a, r])]
    rw [← neg_sub (1 : ℝ) (a * (2 * r)), ← neg_sub (1 : ℝ) ((a * (2 * r)) ^ J), neg_div_neg_eq]
  have hpow_ar : (a * (2 * r)) ^ J ≤ (1 / 2 : ℝ) ^ J :=
    pow_le_pow_left₀ (by norm_num [a, r]) (by norm_num [a, r]) J
  have htail_lb : ((1 - a ^ 2) * (2 * r) / M) * ((1 - (1 / 2 : ℝ) ^ J) / (1 - a * (2 * r))) ≤
      ((1 - a ^ 2) * (2 * r) / M) * ((1 - (a * (2 * r)) ^ J) / (1 - a * (2 * r))) := by
    have h1 : 0 ≤ (1 - a ^ 2) * (2 * r) / M := by positivity
    have h2 : 0 < 1 - a * (2 * r) := by norm_num [a, r]
    gcongr
  have hnum_gt : (1 : ℝ) < ((a + 2 * r) / (1 + 2 * a * r) -
      (1 - a ^ 2) * a ^ J * (1 / 2) ^ (J + 1) / (1 + 2 * a * r) +
      (1 - a ^ 2) * (2 * r) * ((1 - (1 / 2 : ℝ) ^ J) / (1 - a * (2 * r)))) / M := by
    dsimp [M, a, r, J]
    norm_num
  have hsum_gt : 1 < bohrRogosinskiSum f (fun w i ↦ w i ^ 1) 1 z := by
    rw [bohrRogosinskiSum_apply, show (fun i : Fin 2 ↦ z i ^ 1) = z from
      funext fun i ↦ pow_one (z i)]
    rw [htail_eq]
    have hle1 : ((a + 2 * r) / (1 + 2 * a * r) -
        (1 - a ^ 2) * a ^ J * (1 / 2) ^ (J + 1) / (1 + 2 * a * r) +
        (1 - a ^ 2) * (2 * r) * ((1 - (1 / 2 : ℝ) ^ J) / (1 - a * (2 * r)))) / M =
        ((a + 2 * r) / (1 + 2 * a * r) / M -
          (1 - a ^ 2) * a ^ J * (1 / 2) ^ (J + 1) / ((1 + 2 * a * r) * M)) +
        ((1 - a ^ 2) * (2 * r) / M) * ((1 - (1 / 2 : ℝ) ^ J) / (1 - a * (2 * r))) := by ring
    linarith
  exact ⟨f, z, hf_diff, hf_bnd, hz_mem, hz_le_R, hsum_gt⟩

end DomainMismatch

/-! ### Section 3: Non-Sharpness for `n ≥ 2`, `N ≥ 2`, and `t ∈ (0, 1)` -/

section NonSharpness

/-- Failure of claimed sharpness of `1 / (3 * n)` in Theorem 2.1 (`L263`) for `2 ≤ n`. -/
theorem erratum_th21_not_sharp {n : ℕ} (hn : 2 ≤ n) :
    1 / (3 * (n : ℝ)) < 1 / (3 * Real.sqrt n) ∧
      ∀ (f : (Fin n → ℂ) → ℂ), Complex.IsPolydiscSchur n f →
        ∀ z : Fin n → ℂ, ‖z‖ ≤ 1 / (3 * Real.sqrt n) → bohrSum f z ≤ 1 :=
  not_sharp_one_div_three_mul_nat hn

/-- Direct refutation of Theorem 2.1's sharpness claim (`L263`) for `2 ≤ n`: it is false that
every radius `r ∈ (1 / (3 * n), 1)` admits a polydisc Schur map with `bohrSum f z > 1` on
`‖z‖ ≤ r`. -/
theorem erratum_th21_sharpness_false {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ r : ℝ, 1 / (3 * (n : ℝ)) < r → r < 1 →
      ∃ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
        Complex.IsPolydiscSchur n f ∧ ‖z‖ ≤ r ∧ 1 < bohrSum f z) := by
  intro hsharp
  have ⟨hlt, hle⟩ := erratum_th21_not_sharp hn
  have hsq : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hr_lt : 1 / (3 * Real.sqrt n) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨f, z, hf, hz, hgt⟩ := hsharp (1 / (3 * Real.sqrt n)) hlt hr_lt
  exact hgt.not_ge (hle f hf z hz)

/-- Failure of claimed sharpness of `bohrRogosinskiRadius m n N` in Theorem 2.2 (`L279`) and
Corollary 4.1 (`L301`) for `2 ≤ n`. -/
theorem erratum_th22_cor41_not_sharp {m n N : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hN : 1 ≤ N) :
    ∃ R' : ℝ, bohrRogosinskiRadius m n N < R' ∧ R' < 1 / Real.sqrt n ∧
      ∀ (f : (Fin n → ℂ) → ℂ) (ω : (Fin n → ℂ) → (Fin n → ℂ)),
        Complex.IsPolydiscSchur n f → IsPolydiscSchwarzClass n m ω →
        ∀ z : Fin n → ℂ, ‖z‖ ≤ R' →
          bohrRogosinskiTailSum f ω N z ≤ 1 ∧ bohrRogosinskiSum f ω N z ≤ 1 :=
  not_sharp_bohrRogosinskiRadius_of_two_le_dim hm hn hN

/-- Direct refutation of the sharpness claim of Theorem 2.2 (`L279`) and Corollary 4.1 (`L301`)
for `2 ≤ n`. -/
theorem erratum_th22_sharpness_false {m n N : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hN : 1 ≤ N) :
    ¬ (∀ r : ℝ, bohrRogosinskiRadius m n N < r → r < 1 →
      ∃ (f : (Fin n → ℂ) → ℂ) (ω : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ),
        Complex.IsPolydiscSchur n f ∧ IsPolydiscSchwarzClass n m ω ∧
          ‖z‖ ≤ r ∧ 1 < bohrRogosinskiSum f ω N z) := by
  intro hsharp
  obtain ⟨R', hlt, hR'_lt, hle⟩ := erratum_th22_cor41_not_sharp hm hn hN
  have hsq : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hR'_lt1 : R' < 1 := hR'_lt.trans_le (div_le_one_of_le₀ hsq (by positivity))
  obtain ⟨f, ω, z, hf, hω, hz, hgt⟩ := hsharp R' hlt hR'_lt1
  exact hgt.not_ge (hle f ω hf hω z hz).2

/-- Failure of claimed sharpness of `convexBohrRadius m n t / n` in Theorem 2.3 (`L316`) for
`2 ≤ n`. -/
theorem erratum_th23_not_sharp {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ R : ℝ, convexBohrRadius m n t / (n : ℝ) < R ∧ R < 1 ∧
      ∀ {f : (Fin n → ℂ) → ℂ} {ω : (Fin n → ℂ) → (Fin n → ℂ)},
        Complex.IsPolydiscSchur n f → IsPolydiscSchwarzClass n m ω →
        ∀ {z : Fin n → ℂ}, ‖z‖ ≤ R → convexBohrRogosinskiSum f ω t z ≤ 1 :=
  not_sharp_convexBohrRadius_of_two_le_dim hm hn ht

/-- Direct refutation of the sharpness claim of Theorem 2.3 (`L316`) for `2 ≤ n`. -/
theorem erratum_th23_sharpness_false {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ¬ (∀ r : ℝ, convexBohrRadius m n t / (n : ℝ) < r → r < 1 →
      ∃ (f : (Fin n → ℂ) → ℂ) (ω : (Fin n → ℂ) → (Fin n → ℂ)) (z : Fin n → ℂ),
        Complex.IsPolydiscSchur n f ∧ IsPolydiscSchwarzClass n m ω ∧
          ‖z‖ ≤ r ∧ 1 < convexBohrRogosinskiSum f ω t z) := by
  intro hsharp
  obtain ⟨R, hlt, hR_lt1, hle⟩ := erratum_th23_not_sharp hm hn ht
  obtain ⟨f, ω, z, hf, hω, hz, hgt⟩ := hsharp R hlt hR_lt1
  exact hgt.not_ge (hle hf hω hz)

/-- Failure of claimed sharpness of `eulerXiRadius lam / n` in Theorem 2.4 (`L327-335`) for
`2 ≤ n`. -/
theorem erratum_th24_not_sharp {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    ∃ r ∈ Set.Ioo (eulerXiRadius lam) 1,
      ∀ f : (Fin n → ℂ) → ℂ, Complex.IsPolydiscSchur n f →
        ∀ z : Fin n → ℂ, (n : ℝ) * ‖z‖ ≤ r → eulerBohrSum f lam z ≤ 1 :=
  not_sharp_eulerXiRadius_of_two_le_dim hn hlam

/-- Direct refutation of the sharpness claim of Theorem 2.4 (`L327-335`) for `2 ≤ n`. -/
theorem erratum_th24_sharpness_false {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    ¬ (∀ r : ℝ, eulerXiRadius lam < r → r < 1 →
      ∃ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
        Complex.IsPolydiscSchur n f ∧ (n : ℝ) * ‖z‖ ≤ r ∧ 1 < eulerBohrSum f lam z) := by
  intro hsharp
  obtain ⟨r, hr, hle⟩ := erratum_th24_not_sharp hn hlam
  obtain ⟨f, z, hf, hz, hgt⟩ := hsharp r hr.1 hr.2
  exact hgt.not_ge (hle f hf z hz)

/-- Failure of claimed sharpness of `areaBohrRadius t / n` in Theorem 2.5 (`L345-357`) for
`2 ≤ n`. -/
theorem erratum_th25_not_sharp {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ R : ℝ, areaBohrRadius t / (n : ℝ) < R ∧ R < 1 ∧
      ∀ {f : (Fin n → ℂ) → ℂ}, Complex.IsPolydiscSchur n f →
        ∀ {z : Fin n → ℂ}, ‖z‖ ≤ R → areaBohrSum f t z ≤ 1 :=
  not_sharp_areaBohrRadius_of_two_le_dim hn ht

/-- Direct refutation of the sharpness claim of Theorem 2.5 (`L345-357`) for `2 ≤ n`. -/
theorem erratum_th25_sharpness_false {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ (∀ r : ℝ, areaBohrRadius t / (n : ℝ) < r → r < 1 →
      ∃ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
        Complex.IsPolydiscSchur n f ∧ ‖z‖ ≤ r ∧ 1 < areaBohrSum f t z) := by
  intro hsharp
  obtain ⟨R, hlt, hR_lt1, hle⟩ := erratum_th25_not_sharp hn ht
  obtain ⟨f, z, hf, hz, hgt⟩ := hsharp R hlt hR_lt1
  exact hgt.not_ge (hle hf hz)

/-- Failure of claimed sharpness of `bohrRogosinskiRadius m 1 N` in Theorem 2.2 (`L279`) and
Corollary 4.1 (`L301`) for `2 ≤ N`, even at `n = 1`, due to summing only multiples of `N`. -/
theorem erratum_th22_multiple_of_N {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) :
    ∃ R' : ℝ, bohrRogosinskiRadius m 1 N < R' ∧ R' < 1 ∧
      2 * R' ^ N * (1 + R' ^ m) - (1 - R' ^ N) * (1 - R' ^ m) = 0 ∧
      ∀ (f : (Fin 1 → ℂ) → ℂ) (ω : (Fin 1 → ℂ) → (Fin 1 → ℂ)),
        Complex.IsPolydiscSchur 1 f → IsPolydiscSchwarzClass 1 m ω →
        ∀ z : Fin 1 → ℂ, ‖z‖ ≤ R' → bohrRogosinskiSum f ω N z ≤ 1 :=
  not_sharp_bohrRogosinskiRadius_of_two_le_N hm hN

/-- Explicit numerical witness for `erratum_th22_multiple_of_N` at `m = 1, n = 1, N = 2`:
`bohrRogosinskiRadius 1 1 2 < 2 / 5`, yet `bohrRogosinskiSum f ω 2 z ≤ 1` holds for every
`f ∈ IsPolydiscSchur 1`, `ω ∈ IsPolydiscSchwarzClass 1 1`, and `‖z‖ ≤ 2 / 5`. -/
theorem erratum_th22_multiple_of_N_witness :
    bohrRogosinskiRadius 1 1 2 < 2 / 5 ∧
      ∀ (f : (Fin 1 → ℂ) → ℂ) (ω : (Fin 1 → ℂ) → (Fin 1 → ℂ)),
        Complex.IsPolydiscSchur 1 f → IsPolydiscSchwarzClass 1 1 ω →
        ∀ z : Fin 1 → ℂ, ‖z‖ ≤ 2 / 5 → bohrRogosinskiSum f ω 2 z ≤ 1 := by
  have hlt : bohrRogosinskiRadius 1 1 2 < 2 / 5 := by
    have hpsi : 0 < psiBohrRogosinski 1 1 2 (2 / 5) := by
      rw [psiBohrRogosinski_apply]; norm_num
    by_contra hle
    push Not at hle
    exact absurd (psiBohrRogosinski_nonpos_of_le le_rfl le_rfl (by omega)
      (by norm_num) hle) hpsi.not_ge
  refine ⟨hlt, fun f ω hf hω z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hz_ball : z ∈ ball (0 : Fin 1 → ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hω_le : ‖f (ω z)‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
    refine (hf.norm_le_add_div_one_add_mul (hω.mapsTo_ball le_rfl hz_ball)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hωz : ‖ω z‖ ≤ ‖z‖ := by simpa using hω.norm_le_pow hz_ball
    nlinarith [mul_nonneg (by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)] :
      0 ≤ 1 - ‖f 0‖ ^ 2) (sub_nonneg.mpr hωz)]
  have htail_le :
      (∑' i : ℕ, ∑ α ∈ Complex.degreeEqFinset 1 ((i + 1) * 2),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j) ≤
        (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
    have hterm : ∀ i : ℕ,
        (∑ α ∈ Complex.degreeEqFinset 1 ((i + 1) * 2),
          ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j) ≤
          ((1 - ‖f 0‖ ^ 2) * ‖z‖ ^ 2) * (‖z‖ ^ 2) ^ i := fun i ↦ by
      have hs := degreeSlice_norm_le hf (k := (i + 1) * 2) (by omega) z
      rw [Nat.cast_one, one_mul] at hs
      refine hs.trans_eq ?_
      rw [Nat.add_mul, one_mul, add_comm (i * 2) 2, pow_add, mul_comm i 2, pow_mul, mul_assoc]
    have hq1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have hgeom : Summable fun i : ℕ ↦ ((1 - ‖f 0‖ ^ 2) * ‖z‖ ^ 2) * (‖z‖ ^ 2) ^ i :=
      (summable_geometric_of_lt_one (sq_nonneg _) hq1).mul_left _
    have hs : Summable fun i : ℕ ↦ ∑ α ∈ Complex.degreeEqFinset 1 ((i + 1) * 2),
        ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j :=
      hgeom.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hterm
    calc (∑' i : ℕ, ∑ α ∈ Complex.degreeEqFinset 1 ((i + 1) * 2),
            ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j)
        ≤ ∑' i : ℕ, ((1 - ‖f 0‖ ^ 2) * ‖z‖ ^ 2) * (‖z‖ ^ 2) ^ i :=
          hs.tsum_le_tsum hterm hgeom
      _ = (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hq1, div_eq_mul_inv]
  let x : ℝ := ‖f 0‖
  let u : ℝ := ‖z‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hf.norm_apply_zero_le_one
  have hu0 : 0 ≤ u := norm_nonneg _
  have hu25 : u ≤ 2 / 5 := hz
  have hg : 2 * u ^ 2 * (1 + u) - (1 - u ^ 2) * (1 - u) ≤ 0 := by
    have hcube : 2 * u ^ 2 * (1 + u) - (1 - u ^ 2) * (1 - u) ≤
        2 * (2 / 5 : ℝ) ^ 2 * (1 + 2 / 5) - (1 - (2 / 5 : ℝ) ^ 2) * (1 - 2 / 5) := by
      have hu2 : u ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by nlinarith
      have hu3 : u ^ 3 ≤ (2 / 5 : ℝ) ^ 3 := by nlinarith
      linarith [show 2 * u ^ 2 * (1 + u) - (1 - u ^ 2) * (1 - u) =
        u ^ 3 + 3 * u ^ 2 + u - 1 by ring]
    linarith [show 2 * (2 / 5 : ℝ) ^ 2 * (1 + 2 / 5) -
      (1 - (2 / 5 : ℝ) ^ 2) * (1 - 2 / 5) = -(7 / 125 : ℝ) by norm_num]
  have hd1 : 0 < 1 + x * u := by positivity
  have hd2 : 0 < 1 - u ^ 2 := by nlinarith
  have hid : (x + u) / (1 + x * u) + (1 - x ^ 2) * u ^ 2 / (1 - u ^ 2) - 1 =
      (1 - x) * ((1 + x) * u ^ 2 * (1 + x * u) - (1 - u ^ 2) * (1 - u)) /
        ((1 + x * u) * (1 - u ^ 2)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  have hfac : (1 + x) * u ^ 2 * (1 + x * u) - (1 - u ^ 2) * (1 - u) ≤
      2 * u ^ 2 * (1 + u) - (1 - u ^ 2) * (1 - u) := by
    nlinarith [mul_le_mul (by linarith : 1 + x ≤ 2) (by nlinarith : 1 + x * u ≤ 1 + u)
      (by positivity) zero_le_two]
  have hbound : (x + u) / (1 + x * u) + (1 - x ^ 2) * u ^ 2 / (1 - u ^ 2) ≤ 1 := by
    linarith [div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) (hfac.trans hg)) (mul_pos hd1 hd2).le]
  rw [bohrRogosinskiSum_apply]
  change ‖f (ω z)‖ + ∑' i : ℕ, ∑ α ∈ Complex.degreeEqFinset 1 ((i + 1) * 2),
      ‖Complex.holomorphicTaylorCoeff f 0 α‖ * ∏ j : Fin 1, ‖z j‖ ^ α j ≤ 1
  linarith

/-- Failure of claimed sharpness of `areaBohrRadius t` in Theorem 2.5 for `t ∈ (0, 1)`,
including `n = 1`. -/
theorem erratum_th25_not_sharp_lt_one {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ R : ℝ, areaBohrRadius t < R ∧ R < 1 ∧
      ∀ {f : (Fin n → ℂ) → ℂ}, Complex.IsPolydiscSchur n f →
        ∀ {z : Fin n → ℂ}, (n : ℝ) * ‖z‖ ≤ R → areaBohrSum f t z ≤ 1 :=
  not_sharp_areaBohrRadius_of_lt_one hn ht

end NonSharpness

/-! ### Section 4: Theorem 2.3 Missing `t`, `t = 1` Root Claim, and `ρ(1)` Sign Error -/

section Theorem23Errata

/-- Counterexample for Theorem 2.3 (`L309`) when the factor `t` before `|f(ω(z))|` is omitted:
for `f ≡ 3 / 4`, `ω(z) = z`, `t = 1 / 2`, and `z = 0`, we obtain
`‖f(ω z)‖ + (1 - t) * bohrSum f z = 9 / 8 > 1`. -/
theorem erratum_th23_missing_t :
    ∃ (f : (Fin 1 → ℂ) → ℂ) (ω : (Fin 1 → ℂ) → (Fin 1 → ℂ)) (t : ℝ) (z : Fin 1 → ℂ),
      Complex.IsPolydiscStrictSchur 1 f ∧
        IsPolydiscSchwarzClass 1 1 ω ∧
        t ∈ Set.Ico (0 : ℝ) 1 ∧
        z ∈ ball (0 : Fin 1 → ℂ) 1 ∧
        (1 : ℝ) * ‖z‖ ≤ convexBohrRadius 1 1 t ∧
        1 < ‖f (ω z)‖ + (1 - t) * bohrSum f z := by
  let f : (Fin 1 → ℂ) → ℂ := fun _ ↦ (3 / 4 : ℂ)
  let ω : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun w i ↦ w i ^ 1
  have hf : Complex.IsPolydiscStrictSchur 1 f :=
    Complex.isPolydiscStrictSchur_iff.mpr ⟨differentiableOn_const _, fun _ _ ↦ by norm_num⟩
  have hω : IsPolydiscSchwarzClass 1 1 ω := isPolydiscSchwarzClass_pow 1 1
  have hR_pos : 0 < convexBohrRadius 1 1 (1 / 2) :=
    (convexBohrRadius_mem_Ioo le_rfl le_rfl ⟨by norm_num, by norm_num⟩).1
  have hbs : bohrSum f 0 = 3 / 4 := by
    rw [bohrSum_finOne hf.differentiableOn 0, Pi.zero_apply, norm_zero, Complex.bohrMajorant_zero]
    norm_num [f]
  refine ⟨f, ω, 1 / 2, 0, hf, hω, ⟨by norm_num, by norm_num⟩, mem_ball_self zero_lt_one,
    by simpa using hR_pos.le, ?_⟩
  rw [hbs]
  have hnorm : ‖f (ω 0)‖ = 3 / 4 := by norm_num [f]
  rw [hnorm]
  norm_num

/-- Refutation of L600's claim that `convexBohrPoly m n 1` has a root in `(0, 1)`: for all
`1 ≤ m` and `1 ≤ n`, `convexBohrPoly m n 1 ρ > 0` on `(0, 1)` and `convexBohrRadius m n 1 = 1`. -/
theorem erratum_th23_t_eq_one_no_root_in_Ioo {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, 0 < convexBohrPoly m n 1 ρ) ∧ convexBohrRadius m n 1 = 1 := by
  refine ⟨fun ρ hρ ↦ ?_, convexBohrRadius_one hn⟩
  rw [convexBohrPoly_one_eq]
  exact mul_pos (sub_pos.mpr hρ.2) (sub_pos.mpr
    ((pow_lt_one₀ hρ.1.le hρ.2 (by omega)).trans_le (one_le_pow₀ (by exact_mod_cast hn))))

/-- Counterexample for the `ρ(1)` sign error in Theorem 2.3 (`L642`): at `m = 1, n = 1, t = 0`,
`ρ = 1 / 2 > R_{1,1,0} = 1 / 3`, the formula in L642 evaluates to `-9 / 4 < 0` whereas the true
`-convexBohrPoly 1 1 0 (1 / 2)` is `+3 / 4 > 0`. -/
theorem erratum_th23_rho_one_sign :
    ((3 - 4 * (0 : ℝ)) * (1 / 2 : ℝ) ^ (1 + 1) - (1 - 2 * 0) * (1 / 2) ^ 1 +
        (2 * 0 - 3) * ((1 : ℕ) : ℝ) ^ (1 - 1) * (1 / 2) - ((1 : ℕ) : ℝ) ^ (1 - 1) = -9 / 4) ∧
      -convexBohrPoly 1 1 0 (1 / 2) = 3 / 4 ∧
      ((3 - 4 * (0 : ℝ)) * (1 / 2 : ℝ) ^ (1 + 1) - (1 - 2 * 0) * (1 / 2) ^ 1 +
          (2 * 0 - 3) * ((1 : ℕ) : ℝ) ^ (1 - 1) * (1 / 2) - ((1 : ℕ) : ℝ) ^ (1 - 1) ≠
        -convexBohrPoly 1 1 0 (1 / 2)) := by
  rw [convexBohrPoly_finOne_one]
  norm_num

end Theorem23Errata

/-! ### Section 5: Theorem 2.4 & Theorem E Sharpness Failure for `λ ∈ (0, 1 / 2)` -/

section EulerSharpnessErratum

/-- Concrete counterexample for Theorem 2.4 (`L332`), Theorem E (`L179`), and `L776` at
`lam = 1 / 4`, `n = 1`: `eulerStarRadius < 7 / 20 < eulerXiRadius (1 / 4)`, and both
`eulerBohrSum f (1 / 4) z ≤ 1` (for all `IsPolydiscSchur 1 f`) and the 1D Theorem E inequality
(for all `IsUnitDiscSelfMap g`) hold at `‖z‖ ≤ 7 / 20`. -/
theorem erratum_th24_not_sharp_lt_half :
    eulerStarRadius < 7 / 20 ∧
      7 / 20 < eulerXiRadius (1 / 4) ∧
      (∀ f : (Fin 1 → ℂ) → ℂ, Complex.IsPolydiscSchur 1 f →
        ∀ z : Fin 1 → ℂ, ‖z‖ ≤ 7 / 20 → eulerBohrSum f (1 / 4) z ≤ 1) ∧
      (∀ g : ℂ → ℂ, Complex.IsUnitDiscSelfMap g →
        ∀ z : ℂ, ‖z‖ ≤ 7 / 20 →
          ‖g z‖ + ‖deriv g z‖ * ‖z‖ +
            (1 / 4 : ℝ) * ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + 2)‖ * ‖z‖ ^ (k + 2) ≤ 1) := by
  have hs_lt : eulerStarRadius < 7 / 20 := by
    linarith [eulerStarRadius_bounds.2]
  have hsqrt : (7 / 20 : ℝ) < Real.sqrt 2 - 1 := by
    have h : (27 / 20 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hlt_xi : 7 / 20 < eulerXiRadius (1 / 4) := by
    have hneg : eulerXiPoly (1 / 4) (7 / 20) < 0 := by
      rw [eulerXiPoly_apply]; norm_num
    by_contra hle
    push Not at hle
    have hxi_mem := eulerXiRadius_mem_Ioo (by norm_num : (0 : ℝ) < 1 / 4)
    have hmono := (eulerXiPoly_strictMonoOn (by norm_num : (0 : ℝ) < 1 / 4)).monotoneOn
      ⟨hxi_mem.1.le, hxi_mem.2.le⟩ ⟨by norm_num, hsqrt.le⟩ hle
    rw [eulerXiPoly_eq_zero (by norm_num)] at hmono
    linarith
  refine ⟨hs_lt, hlt_xi, fun f hf z hz ↦ ?_, fun g hg z hz ↦ ?_⟩
  · exact eulerBohrSum_le_one hf le_rfl (by norm_num)
      (by rw [Nat.cast_one, one_mul]; exact hz.trans hlt_xi.le)
  · exact theoremE_finOne hg (by norm_num) (hz.trans hlt_xi.le)

end EulerSharpnessErratum

/-! ### Section 6: Scaling Typos and Theorem 2.5 Proof Algebra Typos -/

section ScalingAndAlgebraTypos

/-- Scaling typo in Theorem 2.2 (`L273`, `n * r ≤ R_{m,n,N}` vs `r ≤ R_{m,n,N}`): at
`n = 2, m = 1, N = 1`, `bohrRogosinskiRadius 1 2 1 / 2 < bohrRogosinskiRadius 1 2 1`, yet
`bohrRogosinskiSum f ω 1 z ≤ 1` holds up to `‖z‖ ≤ bohrRogosinskiRadius 1 2 1`. -/
theorem erratum_th22_scaling_typo :
    bohrRogosinskiRadius 1 2 1 / 2 < bohrRogosinskiRadius 1 2 1 ∧
      ∀ (f : (Fin 2 → ℂ) → ℂ) (ω : (Fin 2 → ℂ) → (Fin 2 → ℂ)),
        Complex.IsPolydiscSchur 2 f → IsPolydiscSchwarzClass 2 1 ω →
        ∀ z : Fin 2 → ℂ, ‖z‖ ≤ bohrRogosinskiRadius 1 2 1 →
          bohrRogosinskiSum f ω 1 z ≤ 1 :=
  ⟨half_lt_self (bohrRogosinskiRadius_mem_Ioo le_rfl (by omega) le_rfl).1,
    fun _ _ hf hω _ hz ↦ bohrRogosinskiSum_le_one le_rfl (by omega) le_rfl hf hω hz⟩

/-- Scaling typo in Theorem 2.5 (`L355`, `1 / (3 * n)` inside `n * r ≤ \tilde R_{n,t}`): at
`n = 2, t = 1`, `areaBohrRadiusPaper 2 1 = 1 / 6 < 1 / 3 = areaBohrRadius 1`, yet
`areaBohrSum f 1 z ≤ 1` holds for all `f ∈ IsPolydiscSchur 2` whenever `2 * ‖z‖ ≤ 1 / 3`. -/
theorem erratum_th25_scaling_typo :
    areaBohrRadiusPaper 2 1 = 1 / 6 ∧
      areaBohrRadius 1 = 1 / 3 ∧
      areaBohrRadiusPaper 2 1 < areaBohrRadius 1 ∧
      ∀ f : (Fin 2 → ℂ) → ℂ, Complex.IsPolydiscSchur 2 f →
        ∀ z : Fin 2 → ℂ, (2 : ℝ) * ‖z‖ ≤ 1 / 3 → areaBohrSum f 1 z ≤ 1 := by
  have hp : areaBohrRadiusPaper 2 1 = 1 / 6 := by
    classical
    rw [areaBohrRadiusPaper_apply, ite_eq_right (by norm_num)]
    norm_num
  exact ⟨hp, areaBohrRadius_one,
    areaBohrRadiusPaper_lt_areaBohrRadius (by omega) (by norm_num),
    fun f hf z hz ↦ areaBohrSum_le_one (by omega) ⟨zero_lt_one, le_rfl⟩ hf
      (by rw [areaBohrRadius_one]; exact_mod_cast hz)⟩

/-- Proof algebra typo in Theorem 2.5 (`L787, L796`, denominator `(1 - n * r) ^ 2` instead of
`(1 - (n * r) ^ 2) ^ 2`): at `n = 1, r = 1 / 2`, the true geometric-derivative sum gives
`4 / 9 ≠ 1`. -/
theorem erratum_th25_series_denom_typo :
    (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 4 / 9 ∧
      (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2 = 1 ∧
      (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) ^ 2 ≠ (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2 := by
  norm_num

/-- Proof algebra typo in Theorem 2.5 (`L827, L831, L842`, `4 / 3 - 17 / 27 * t` vs
`4 / 3 - 68 / 27 * t`): at `t = 1`, `4 / 3 - 17 / 27 * 1 > 0` whereas `areaBohrPoly 1 (1 / 3) < 0`.
-/
theorem erratum_th25_psi_one_third_typo :
    0 < (4 / 3 : ℝ) - 17 / 27 * (1 : ℝ) ∧ areaBohrPoly 1 (1 / 3) < 0 := by
  rw [areaBohrPoly_one_third]
  norm_num

end ScalingAndAlgebraTypos

/-! ### Section 7: Section 1 Theorem B Misquotation (`(1 - r ^ 2)` vs `(1 - r) ^ 2`) -/

section TheoremBMisquotation

/-- Counterexample to the literal equation `2 * (1 + r) * r ^ N - (1 - r ^ 2) = 0` in Section 1
Theorem B (`L126`) at `N = 1, r = 3 / 10`: the misquoted expression is negative (`-13 / 100 < 0`),
yet `bohrRogosinskiRadius 1 1 1 < 3 / 10` so a unit-disc self-map exceeds `1`. -/
theorem erratum_theoremB_partOne :
    2 * (1 + (3 / 10 : ℝ)) * (3 / 10 : ℝ) ^ 1 - (1 - (3 / 10 : ℝ) ^ 2) < 0 ∧
      ∃ (g : ℂ → ℂ) (z : ℂ), Complex.IsUnitDiscSelfMap g ∧ ‖z‖ = 3 / 10 ∧
        1 < ‖g z‖ + ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + 1)‖ * (3 / 10 : ℝ) ^ (k + 1) := by
  have hrR : bohrRogosinskiRadius 1 1 1 < 3 / 10 := by
    have hpsi : 0 < psiBohrRogosinski 1 1 1 (3 / 10) := by
      rw [psiBohrRogosinski_one_finOne]; norm_num
    by_contra hle
    push Not at hle
    exact absurd (psiBohrRogosinski_nonpos_of_le le_rfl le_rfl le_rfl (by norm_num) hle)
      hpsi.not_ge
  obtain ⟨g, hg, z, hz, hlt⟩ := theoremB_partOne_finOne_sharp le_rfl hrR (by norm_num)
  exact ⟨by norm_num, g, z, hg, hz, hlt⟩

/-- Counterexample to the literal equation `(1 + r) * r ^ N - (1 - r ^ 2) = 0` in Section 1
Theorem B (`L130`) at `N = 1, r = 2 / 5`: the misquoted expression is negative (`-7 / 25 < 0`),
yet `bohrRogosinskiSqRadius 1 = 1 / 3 < 2 / 5` so a unit-disc self-map exceeds `1`. -/
theorem erratum_theoremB_partTwo :
    (1 + (2 / 5 : ℝ)) * (2 / 5 : ℝ) ^ 1 - (1 - (2 / 5 : ℝ) ^ 2) < 0 ∧
      ∃ (g : ℂ → ℂ) (z : ℂ), Complex.IsUnitDiscSelfMap g ∧ ‖z‖ = 2 / 5 ∧
        1 < ‖g z‖ ^ 2 +
          ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + 1)‖ * (2 / 5 : ℝ) ^ (k + 1) := by
  have hrR : bohrRogosinskiSqRadius 1 < 2 / 5 := by
    rw [bohrRogosinskiSqRadius_one]; norm_num
  obtain ⟨g, hg, z, hz, hlt⟩ := theoremB_partTwo_finOne_sharp le_rfl hrR (by norm_num)
  exact ⟨by norm_num, g, z, hg, hz, hlt⟩

end TheoremBMisquotation

/-! ### Section 8: Non-Degenerate Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity of the standing polydisc hypotheses across all dimensions `1 ≤ n` and
vanishing orders `1 ≤ m`: the explicit non-constant linear map `f z = (1 / 2) * z₀` and power map
`ω z i = (z i) ^ m` jointly inhabit `Complex.IsPolydiscStrictSchur n`,
`Complex.IsPolydiscSchur n`, and `IsPolydiscSchwarzClass n m` at the interior point
`z₀ = (1 / 2, ..., 1 / 2) ∈ ball 0 1`, with `f z₀ ≠ f 0`, `ω 0 = 0`, `ω z₀ ∈ ball 0 1`, and
`ω z₀ ≠ 0`. -/
theorem standing_hypotheses_nonvacuous {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (f : (Fin n → ℂ) → ℂ) (ω : (Fin n → ℂ) → (Fin n → ℂ)) (z₀ : Fin n → ℂ),
      z₀ ∈ ball (0 : Fin n → ℂ) 1 ∧
        Complex.IsPolydiscStrictSchur n f ∧
        Complex.IsPolydiscSchur n f ∧
        f z₀ ≠ f 0 ∧
        IsPolydiscSchwarzClass n m ω ∧
        ω 0 = 0 ∧
        ω z₀ ∈ ball (0 : Fin n → ℂ) 1 ∧
        ω z₀ ≠ 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let f : (Fin n → ℂ) → ℂ := fun z ↦ (1 / 2 : ℂ) * z i₀
  let ω : (Fin n → ℂ) → (Fin n → ℂ) := fun z i ↦ z i ^ m
  let z₀ : Fin n → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hz₀ : z₀ ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro _
    norm_num [z₀]
  have hf_strict : Complex.IsPolydiscStrictSchur n f := by
    rw [Complex.isPolydiscStrictSchur_iff]
    refine ⟨((differentiable_const _).mul (differentiable_apply i₀)).differentiableOn,
      fun z hz ↦ ?_⟩
    have hzi : ‖z i₀‖ < 1 := (norm_le_pi_norm z i₀).trans_lt (mem_ball_zero_iff.mp hz)
    have hnorm : ‖f z‖ = (1 / 2 : ℝ) * ‖z i₀‖ := by
      dsimp [f]; rw [norm_mul]; norm_num
    linarith
  have hf_schur : Complex.IsPolydiscSchur n f :=
    Complex.isPolydiscSchur_iff.mpr
      ⟨hf_strict.differentiableOn, fun z hz ↦ (hf_strict.norm_lt_one hz).le⟩
  have hf_ne : f z₀ ≠ f 0 := by norm_num [f, z₀]
  have hω : IsPolydiscSchwarzClass n m ω := isPolydiscSchwarzClass_pow n m
  have hω0 : ω 0 = 0 := funext fun _ ↦ by simp [ω, zero_pow (by omega : m ≠ 0)]
  have hω_ball : ω z₀ ∈ ball (0 : Fin n → ℂ) 1 := hω.mapsTo_ball hm hz₀
  have hω_ne : ω z₀ ≠ 0 := by
    intro h
    have h0 := congrFun h i₀
    simp [ω, z₀] at h0
  exact ⟨f, ω, z₀, hz₀, hf_strict, hf_schur, hf_ne, hω, hω0, hω_ball, hω_ne⟩

end NonVacuity

end Papers.arxiv_2601_06630
