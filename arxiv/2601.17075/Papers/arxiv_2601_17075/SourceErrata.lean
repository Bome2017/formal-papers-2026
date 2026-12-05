module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17075.ClassificationSummary

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Exact Group Order Verification

Formalizes compiling Lean 4 counterexamples and repaired verifications for four minor
typographical discrepancies in the compiled LaTeX source of Shayne Waldron, *The quaternionic
systems of imprimitivity for the reflection groups of rank two* (`arXiv:2601.17075`):

## Main declarations

* `erratum_G2121_infinite_systems`: Introduction (line 495) prints `$G(2,1,2,1)$` in place of
  `$G(2,1,1,2)$` as the unique 5-system group; in fact `$G(2,1,2,1)$` has infinitely many systems
  while `$G(2,1,1,2)$` has exactly 5.
* `erratum_octGen1_not_mem_waldronI`: Section 5 (line 1932) writes `$(1 + i)/\sqrt{2}$` in place
  of `$i$` (from Table `TOIDngroups-table`, line 897) in the displayed generators of
  `$\mathcal{I}$`; since every element of `$\mathcal{I}$` has coordinates in
  `$\mathbb{Q}(\sqrt{5})$` and `$\sqrt{2} \notin \mathbb{Q}(\sqrt{5})$`,
  `$(1 + i)/\sqrt{2} \notin \mathcal{I}$`.
* `icosGen3Typo`, `erratum_icosGen3Typo_mul_icosGen1_infinite_order`,
  `erratum_icosGen3Typo_not_mem_waldronI`, `erratum_re_icosGen3Typo_jkDiag`: Section 5
  (lines 2109–2114) prints `$(1 + \sigma j + \tau k)/2$` in place of Table `TOIDngroups-table`'s
  `$(i + \sigma j + \tau k)/2$` and omits `$\sqrt{2}$` from the denominator of `$\Re(\beta q)$`.
  The printed quaternion generates an infinite-order product with `$(\tau + \sigma i - j)/2$` and
  hence does not lie in `$\mathcal{I}$`, while both quaternions yield
  `$\Re(\beta \cdot \alpha (j - k)/\sqrt{2}) = \alpha(\tau - \sigma)/(2\sqrt{2})$`.
* `natCard_grpO_OO`, `natCard_grpO_OO_ne_4068`: Table `WalTayTOI` (line 2260) prints `4068` for
  `$|G_{\mathcal{O}}(\mathcal{O}, \mathcal{O})|$`, whereas the exact order is
  `$2 \cdot 48^2 = 4608$` (matching Table `TOIDngroups-table`, line 890).

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Introduction (line 495), Section 5 (lines 1932, 2109–2114), Table `WalTayTOI` (line 2260).
  - See `README.md#formalization-notes` for full documentation.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2601_17075

section SourceErrata

/-- **Erratum 1 counterexample (Introduction, line 495)**: The paper prints "five (one case
$G(2,1,2,1)$)" in place of $G(2,1,1,2)$. In fact $G(2,1,2,1)$ has infinitely many systems of
imprimitivity, whereas $G(2,1,1,2)$ has exactly $5$. -/
theorem erratum_G2121_infinite_systems :
    (1, 2, 1) ∈ lambdaIndexSet 2 ∧
    Set.Infinite {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem (quatDicyclicGroup 2 1 2 1) S} ∧
    Nat.card {S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])) |
      IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2) S} = 5 := by
  have hmem : (1, 2, 1) ∈ lambdaIndexSet 2 := by decide
  refine ⟨hmem, ?_, natCard_quatDicyclicGroup_2112_systems⟩
  refine infinite_systems_of_smul_unit Quaternion.unitK fun α h1 h2 ↦ ?_
  by_cases hα0 : α = 0
  · subst hα0; rw [zero_smul]
    exact (quatDicyclicGroup_systems_iff (by norm_num) hmem _).mpr (Or.inl rfl)
  by_cases hα1 : α = 1
  · subst hα1; rw [one_smul]
    exact (quatDicyclicGroup_systems_iff (by norm_num) hmem _).mpr
      (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩))
  · exact (quatDicyclicGroup_systems_iff (by norm_num) hmem _).mpr
      (Or.inr (Or.inr (Or.inr ⟨⟨α, h1, lt_of_le_of_ne h2 hα1, hα0, rfl⟩, rfl, rfl, rfl⟩)))

private lemma sqrt2_not_in_Q_sqrt5 (a b : ℚ) : Real.sqrt 2 ≠ (a : ℝ) + (b : ℝ) * Real.sqrt 5 := by
  intro h
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : (2 : ℝ) = ((a : ℝ) ^ 2 + 5 * (b : ℝ) ^ 2) + (2 * (a : ℝ) * (b : ℝ)) * Real.sqrt 5 := by
    have := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [h2] at this
    calc (2 : ℝ) = ((a : ℝ) + (b : ℝ) * Real.sqrt 5) ^ 2 := this
      _ = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 * (Real.sqrt 5) ^ 2 + 2 * (a : ℝ) * (b : ℝ) * Real.sqrt 5 := by
        ring
      _ = ((a : ℝ) ^ 2 + 5 * (b : ℝ) ^ 2) + (2 * (a : ℝ) * (b : ℝ)) * Real.sqrt 5 := by
        rw [h5]; ring
  have hab0 : a * b = 0 := by
    by_contra hne
    have habR : (a : ℝ) * (b : ℝ) ≠ 0 := by
      have : ((a * b : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      simpa using this
    have hneR : (2 * (a : ℝ) * (b : ℝ)) ≠ 0 := by
      intro hz; apply habR; linarith
    have hrat : Real.sqrt 5 = (((2 - (a ^ 2 + 5 * b ^ 2)) / (2 * a * b) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hneR]
      linarith
    exact (irrational_sqrt_ofNat_iff.mpr (by
      intro ⟨k, hk⟩
      have hk3 : k ≤ 2 := by nlinarith
      interval_cases k <;> norm_num at hk)).ne_rat _ hrat
  rcases mul_eq_zero.mp hab0 with rfl | rfl
  · simp only [Rat.cast_zero, zero_add] at h
    have hb0 : b ≠ 0 := fun hb ↦ by
      rw [hb, Rat.cast_zero, zero_mul] at h
      exact (Real.sqrt_pos.mpr (by norm_num)).ne' h
    have h10 : Real.sqrt 10 = ((5 * b : ℚ) : ℝ) := by
      have hmul : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      rw [← hmul, h]
      push_cast
      calc (b : ℝ) * Real.sqrt 5 * Real.sqrt 5 = (b : ℝ) * (Real.sqrt 5) ^ 2 := by ring
        _ = 5 * (b : ℝ) := by rw [h5]; ring
    exact (irrational_sqrt_ofNat_iff.mpr (by
      intro ⟨k, hk⟩
      have hk4 : k ≤ 3 := by nlinarith
      interval_cases k <;> norm_num at hk)).ne_rat _ h10
  · simp only [Rat.cast_zero, zero_mul, add_zero] at h
    exact irrational_sqrt_two.ne_rat a h

/-- **Erratum 2 counterexample (Section 5, line 1932)**: The displayed definition of $\mathcal{I}$
replaces $i$ by $(1 + i)/\sqrt{2} = \mathrm{octGen1}$, whereas Table `TOIDngroups-table` (line 897)
uses $i$. Since every element of $\mathcal{I} = \mathrm{waldronI}$ has coordinates in
$\mathbb{Q}(\sqrt{5})$ while $\Re((1+i)/\sqrt{2}) = \sqrt{2}/2 \notin \mathbb{Q}(\sqrt{5})$, we
have $(1 + i)/\sqrt{2} \notin \mathcal{I}$, so the two generating sets define different subgroups.
-/
theorem erratum_octGen1_not_mem_waldronI :
    octGen1 ∉ waldronI ∧
    Subgroup.closure ({octGen1, hurwitzGen, icosGen1} : Set (unitary ℍ[ℝ])) ≠ waldronI := by
  let inQ5 : ℝ → Prop := fun x ↦ ∃ a b : ℚ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 5
  have hQ5_add {x y : ℝ} (hx : inQ5 x) (hy : inQ5 y) : inQ5 (x + y) := by
    rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  have hQ5_sub {x y : ℝ} (hx : inQ5 x) (hy : inQ5 y) : inQ5 (x - y) := by
    rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ - a₂, b₁ - b₂, by push_cast; ring⟩
  have hQ5_neg {x : ℝ} (hx : inQ5 x) : inQ5 (-x) := by
    rcases hx with ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩
  have hQ5_mul {x y : ℝ} (hx : inQ5 x) (hy : inQ5 y) : inQ5 (x * y) := by
    rcases hx with ⟨a₁, b₁, rfl⟩; rcases hy with ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ + 5 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    push_cast
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc ((a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt 5) * ((a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt 5)
        = (a₁ : ℝ) * (a₂ : ℝ) + (b₁ : ℝ) * (b₂ : ℝ) * (Real.sqrt 5) ^ 2 +
            ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * Real.sqrt 5 := by ring
      _ = (a₁ : ℝ) * (a₂ : ℝ) + 5 * (b₁ : ℝ) * (b₂ : ℝ) +
            ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * Real.sqrt 5 := by rw [h5]; ring
  have hQ5_rat (q : ℚ) : inQ5 (q : ℝ) := ⟨q, 0, by simp⟩
  let qInQ5 : unitary ℍ[ℝ] → Prop := fun u ↦
    inQ5 (u : ℍ[ℝ]).re ∧ inQ5 (u : ℍ[ℝ]).imI ∧ inQ5 (u : ℍ[ℝ]).imJ ∧ inQ5 (u : ℍ[ℝ]).imK
  have hmem_Q5 : ∀ u ∈ waldronI, qInQ5 u := by
    intro u hu
    change u ∈ Subgroup.closure _ at hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨by simpa using hQ5_rat 0, by simpa using hQ5_rat 1, by simpa using hQ5_rat 0,
          by simpa using hQ5_rat 0⟩
      · exact ⟨by simpa using hQ5_rat (1 / 2), by simpa using hQ5_rat (1 / 2),
          by simpa using hQ5_rat (1 / 2), by simpa using hQ5_rat (1 / 2)⟩
      · refine ⟨⟨1 / 4, 1 / 4, ?_⟩, ⟨1 / 4, -1 / 4, ?_⟩, by simpa using hQ5_rat (-1 / 2),
          by simpa using hQ5_rat 0⟩
        · simp only [coe_icosGen1, tauReal_def]; push_cast; ring
        · simp only [coe_icosGen1, sigmaReal_def, tauReal_def]; push_cast; ring
    | one =>
      exact ⟨by simpa using hQ5_rat 1, by simpa using hQ5_rat 0, by simpa using hQ5_rat 0,
        by simpa using hQ5_rat 0⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨xr, xi, xj, xk⟩; rcases hy with ⟨yr, yi, yj, yk⟩
      simp only [qInQ5, Submonoid.coe_mul, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]
      exact ⟨hQ5_sub (hQ5_sub (hQ5_sub (hQ5_mul xr yr) (hQ5_mul xi yi)) (hQ5_mul xj yj))
          (hQ5_mul xk yk),
        hQ5_sub (hQ5_add (hQ5_add (hQ5_mul xr yi) (hQ5_mul xi yr)) (hQ5_mul xj yk))
          (hQ5_mul xk yj),
        hQ5_add (hQ5_add (hQ5_sub (hQ5_mul xr yj) (hQ5_mul xi yk)) (hQ5_mul xj yr))
          (hQ5_mul xk yi),
        hQ5_add (hQ5_sub (hQ5_add (hQ5_mul xr yk) (hQ5_mul xi yj)) (hQ5_mul xj yi))
          (hQ5_mul xk yr)⟩
    | inv x _ hx =>
      rcases hx with ⟨xr, xi, xj, xk⟩
      simp only [qInQ5, ← Unitary.star_eq_inv, Unitary.coe_star, Quaternion.re_star,
        Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
      exact ⟨xr, hQ5_neg xi, hQ5_neg xj, hQ5_neg xk⟩
  have hnot : octGen1 ∉ waldronI := by
    intro hmem
    obtain ⟨a, b, hab⟩ := (hmem_Q5 octGen1 hmem).1
    simp only [coe_octGen1] at hab
    exact sqrt2_not_in_Q_sqrt5 (2 * a) (2 * b) (by push_cast; linarith)
  refine ⟨hnot, fun heq ↦ hnot ?_⟩
  rw [← heq]; exact Subgroup.subset_closure (by simp)

/-- The unit quaternion $\beta_{\mathrm{typo}} = (1 + \sigma j + \tau k)/2$ printed on line 2109
of `systems-imprimitivity.tex` in place of `icosGen2` $= (i + \sigma j + \tau k)/2$. -/
noncomputable def icosGen3Typo : unitary ℍ[ℝ] :=
  ⟨⟨1 / 2, 0, sigmaReal / 2, tauReal / 2⟩,
    (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
      simp only [Quaternion.normSq_def', tauReal_def, sigmaReal_def]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)])⟩

private def chebOddSeq : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => chebOddSeq (n + 1) - 4 * chebOddSeq n

private lemma chebOddSeq_odd : ∀ k : ℕ, 1 ≤ k → chebOddSeq k % 2 = 1 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have hprev := ih (m + 2) (by omega) (by omega)
      change (chebOddSeq (m + 2) - 4 * chebOddSeq (m + 1)) % 2 = 1
      omega

/-- **Erratum 3 counterexample (Section 5, lines 2109–2114)**: Although
$\beta_{\mathrm{typo}} = (1 + \sigma j + \tau k)/2$ has unit norm, the product
$\beta_{\mathrm{typo}} \cdot (\tau + \sigma i - j)/2$ has real part $1/4$ and therefore has
infinite order. Consequently $\beta_{\mathrm{typo}} \notin \mathcal{I}$ (since $|\mathcal{I}| =
120$). -/
theorem erratum_icosGen3Typo_mul_icosGen1_infinite_order :
    ∀ k : ℕ, 1 ≤ k → (icosGen3Typo * icosGen1) ^ k ≠ 1 := by
  set q : unitary ℍ[ℝ] := icosGen3Typo * icosGen1
  have hq_re : (q : ℍ[ℝ]).re = 1 / 4 := by
    simp only [q, Submonoid.coe_mul, icosGen3Typo, coe_icosGen1, Quaternion.re_mul,
      tauReal_def, sigmaReal_def]
    ring
  have hq_sq : (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = ((1 / 2 : ℝ) : ℍ[ℝ]) * (q : ℍ[ℝ]) - 1 := by
    have hsum : (q : ℍ[ℝ]) + star (q : ℍ[ℝ]) = ((1 / 2 : ℝ) : ℍ[ℝ]) := by
      ext <;>
        simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
          Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
          Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, hq_re] <;>
        ring
    have hmul : star (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := q.2.1
    have h1 : ((q : ℍ[ℝ]) + star (q : ℍ[ℝ])) * (q : ℍ[ℝ]) =
        ((1 / 2 : ℝ) : ℍ[ℝ]) * (q : ℍ[ℝ]) := congrArg (· * (q : ℍ[ℝ])) hsum
    rw [add_mul, hmul] at h1
    exact eq_sub_of_add_eq h1
  have hre_pow : ∀ k : ℕ, ((q ^ k : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
      (chebOddSeq k : ℝ) / (2 : ℝ) ^ (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simp [chebOddSeq]
      | 1 => simp [chebOddSeq, hq_re]; norm_num
      | m + 2 =>
        have hstep : ((q ^ (m + 2) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
            ((1 / 2 : ℝ) : ℍ[ℝ]) * ((q ^ (m + 1) : unitary ℍ[ℝ]) : ℍ[ℝ]) -
              ((q ^ m : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
          rw [pow_succ, pow_succ, Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc, hq_sq,
            mul_sub, mul_one, ← mul_assoc]
          have hcomm : ((q ^ m : unitary ℍ[ℝ]) : ℍ[ℝ]) * ((1 / 2 : ℝ) : ℍ[ℝ]) =
              ((1 / 2 : ℝ) : ℍ[ℝ]) * ((q ^ m : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
            ext <;>
              simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
                Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
                Quaternion.imK_coe] <;>
              ring
          rw [hcomm, mul_assoc, ← Submonoid.coe_mul, ← pow_succ]
        have hre := congrArg QuaternionAlgebra.re hstep
        simp only [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_coe, Quaternion.imI_coe,
          Quaternion.imJ_coe, Quaternion.imK_coe, zero_mul, sub_zero] at hre
        rw [hre, ih (m + 1) (by omega), ih m (by omega)]
        simp only [chebOddSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        have hpow_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        rw [show m + 2 + 1 = (m + 1) + 2 by omega, show m + 1 + 1 = (m + 1) + 1 by omega,
          pow_succ, pow_succ, pow_succ]
        field_simp [hpow_ne]
        ring
  intro k hk hpow1
  have hre1 : ((q ^ k : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 1 := by rw [hpow1]; simp
  rw [hre_pow k] at hre1
  have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hintR : (chebOddSeq k : ℝ) = ((2 ^ (k + 1) : ℤ) : ℝ) := by
    have := (div_eq_iff h2ne).mp hre1
    push_cast
    linarith
  have hint : chebOddSeq k = (2 : ℤ) ^ (k + 1) := Int.cast_injective hintR
  have hodd := chebOddSeq_odd k hk
  rw [hint, pow_succ] at hodd
  omega

/-- Consequently $\beta_{\mathrm{typo}} = (1 + \sigma j + \tau k)/2 \notin \mathcal{I}$. -/
theorem erratum_icosGen3Typo_not_mem_waldronI : icosGen3Typo ∉ waldronI := by
  intro hmem
  have hprod : icosGen3Typo * icosGen1 ∈ waldronI :=
    mul_mem hmem (Subgroup.subset_closure (by simp))
  have _ : Finite waldronI := Nat.finite_of_card_ne_zero (by rw [natCard_waldronI]; norm_num)
  obtain ⟨k, hk_pos, hk_pow⟩ :=
    (isOfFinOrder_of_finite (⟨icosGen3Typo * icosGen1, hprod⟩ : waldronI)).exists_pow_eq_one
  have hval : (icosGen3Typo * icosGen1) ^ k = 1 := congrArg Subtype.val hk_pow
  exact erratum_icosGen3Typo_mul_icosGen1_infinite_order k hk_pos hval

/-- **Erratum 3 (line 2113 real-part formula)**: Both $\beta_{\mathrm{typo}}$ and the intended
Table-`TOIDngroups-table` generator $\beta = \mathrm{icosGen2} = (i + \sigma j + \tau k)/2$ give
$\Re(\beta \cdot \alpha (j - k)/\sqrt{2}) = \alpha (\tau - \sigma)/(2\sqrt{2})$ (the displayed
equation on line 2113 omits the factor $\sqrt{2}$ in the denominator, though non-vanishing for
$\alpha \ne 0$ still holds). -/
theorem erratum_re_icosGen3Typo_jkDiag (α : ℝ) :
    ((icosGen3Typo : ℍ[ℝ]) * (α • (jkDiag : ℍ[ℝ]))).re =
      α * (tauReal - sigmaReal) / (2 * Real.sqrt 2) ∧
    ((icosGen2 : ℍ[ℝ]) * (α • (jkDiag : ℍ[ℝ]))).re =
      α * (tauReal - sigmaReal) / (2 * Real.sqrt 2) ∧
    (α ≠ 0 → α * (tauReal - sigmaReal) / (2 * Real.sqrt 2) ≠
      α * (tauReal - sigmaReal) / 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : ((icosGen3Typo : ℍ[ℝ]) * (α • (jkDiag : ℍ[ℝ]))).re =
      α * (tauReal - sigmaReal) / (2 * Real.sqrt 2) := by
    simp only [icosGen3Typo, coe_jkDiag, Quaternion.re_mul, Quaternion.re_smul,
      Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
    rw [eq_div_iff (by positivity)]
    calc (1 / 2 * (α * 0) - 0 * (α * 0) - sigmaReal / 2 * (α * (Real.sqrt 2 / 2)) -
            tauReal / 2 * (α * (-Real.sqrt 2 / 2))) * (2 * Real.sqrt 2)
        = α * (tauReal - sigmaReal) * ((Real.sqrt 2) ^ 2 / 2) := by ring
      _ = α * (tauReal - sigmaReal) := by rw [hsq2]; ring
  have h2 : ((icosGen2 : ℍ[ℝ]) * (α • (jkDiag : ℍ[ℝ]))).re =
      α * (tauReal - sigmaReal) / (2 * Real.sqrt 2) := by
    simp only [coe_icosGen2, coe_jkDiag, Quaternion.re_mul, Quaternion.re_smul,
      Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
    rw [eq_div_iff (by positivity)]
    calc (0 * (α * 0) - 1 / 2 * (α * 0) - sigmaReal / 2 * (α * (Real.sqrt 2 / 2)) -
            tauReal / 2 * (α * (-Real.sqrt 2 / 2))) * (2 * Real.sqrt 2)
        = α * (tauReal - sigmaReal) * ((Real.sqrt 2) ^ 2 / 2) := by ring
      _ = α * (tauReal - sigmaReal) := by rw [hsq2]; ring
  refine ⟨h1, h2, fun hα heq ↦ ?_⟩
  have hdiff : tauReal - sigmaReal ≠ 0 := by
    rw [tauReal_sub_sigmaReal]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnum : α * (tauReal - sigmaReal) ≠ 0 := mul_ne_zero hα hdiff
  have h1' := congrArg (· * (2 * Real.sqrt 2)) heq
  have hne2 : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hne2] at h1'
  have hmul : α * (tauReal - sigmaReal) * 1 = α * (tauReal - sigmaReal) * Real.sqrt 2 := by
    calc α * (tauReal - sigmaReal) * 1
        = α * (tauReal - sigmaReal) := by ring
      _ = α * (tauReal - sigmaReal) / 2 * (2 * Real.sqrt 2) := h1'
      _ = α * (tauReal - sigmaReal) * Real.sqrt 2 := by ring
  have h1eq : (1 : ℝ) = Real.sqrt 2 := mul_left_cancel₀ hnum hmul
  nlinarith [hsq2]

private def diagU (a b : unitary ℍ[ℝ]) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary (mat2 (a : ℍ[ℝ]) 0 0 (b : ℍ[ℝ])) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_mul,
      mat2_one]
    simp [a.2.1, a.2.2, b.2.1, b.2.2])

/-- **Erratum 4 verification (Table `WalTayTOI`, line 2260)**:
$|G_{\mathcal{O}}(\mathcal{O}, \mathcal{O})| = 2 \cdot 48^2 = 4608$ (matching Table
`TOIDngroups-table`, line 890), whereas Table `WalTayTOI` (line 2260) prints the digit-transposed
value `4068`. -/
theorem natCard_grpO_OO : Nat.card grpO_OO = 4608 := by
  have hdiag_mul (a₁ b₁ a₂ b₂ : unitary ℍ[ℝ]) :
      diagU a₁ b₁ * diagU a₂ b₂ = diagU (a₁ * a₂) (b₁ * b₂) := by
    apply Units.ext
    simp only [diagU, Units.val_mul, val_unitOfUnitary, mat2_mul, Submonoid.coe_mul]
    exact mat2_ext (by simp) (by simp) (by simp) (by simp)
  have hdiag_inv (a b : unitary ℍ[ℝ]) : (diagU a b)⁻¹ = diagU a⁻¹ b⁻¹ := by
    apply Units.ext
    simp only [diagU, val_inv_unitOfUnitary, val_unitOfUnitary, mat2_conjTranspose,
      ← Unitary.star_eq_inv, Unitary.coe_star]
    exact mat2_ext rfl (by simp) (by simp) rfl
  have hdiag_one : diagU 1 1 = 1 := by
    apply Units.ext
    simp only [diagU, val_unitOfUnitary, OneMemClass.coe_one, Units.val_one, mat2_one]
  have hswap1_mem : swapRefl 1 ∈ grpO_OO := by
    rw [grpO_OO_def]; exact Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩)
  have hswaph_mem : swapRefl hurwitzGen ∈ grpO_OO := by
    rw [grpO_OO_def]; exact Subgroup.subset_closure (Or.inl ⟨hurwitzGen, by simp, rfl⟩)
  have hdiago1_mem : diagU octGen1 1 ∈ grpO_OO := by
    have heq : diagU octGen1 1 = diagRefl octGen1 := by
      apply Units.ext; simp [diagU, val_diagRefl]
    rw [heq, grpO_OO_def]; exact Subgroup.subset_closure (Or.inr ⟨octGen1, by simp, rfl⟩)
  have hconj_swap (c a b : unitary ℍ[ℝ]) :
      swapRefl c * diagU a b * swapRefl c = diagU (c * b * c⁻¹) (c⁻¹ * a * c) := by
    apply Units.ext
    simp only [diagU, Units.val_mul, val_swapRefl, val_unitOfUnitary, mat2_mul,
      Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    exact mat2_ext (by simp [mul_assoc]) (by simp) (by simp) (by simp [mul_assoc])
  have hdiago2_mem : diagU octGen2 1 ∈ grpO_OO := by
    have h1o1 : diagU 1 octGen1 ∈ grpO_OO := by
      have hc := hconj_swap 1 octGen1 1
      simp only [one_mul, inv_one, mul_one] at hc
      rw [← hc]; exact mul_mem (mul_mem hswap1_mem hdiago1_mem) hswap1_mem
    have hho : hurwitzGen * octGen1 * hurwitzGen⁻¹ = octGen2 := by
      apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [coe_hurwitzGen, coe_octGen1, coe_octGen2] <;> ring
    have hc := hconj_swap hurwitzGen 1 octGen1
    simp only [mul_one, inv_mul_cancel, hho] at hc
    rw [← hc]; exact mul_mem (mul_mem hswaph_mem h1o1) hswaph_mem
  have hdiagh_mem : diagU hurwitzGen 1 ∈ grpO_OO := by
    have hmul : octGen1 * octGen2 = hurwitzGen := by
      apply Subtype.ext; rw [Submonoid.coe_mul]
      ext <;>
        (simp only [coe_octGen1, coe_octGen2, coe_hurwitzGen, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
         nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
    rw [← hmul, show (1 : unitary ℍ[ℝ]) = 1 * 1 by simp, ← hdiag_mul]
    exact mul_mem hdiago1_mem hdiago2_mem
  have hdiag_left_mem : ∀ a ∈ waldronO, diagU a 1 ∈ grpO_OO := by
    intro a ha
    change a ∈ Subgroup.closure _ at ha
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact hdiago1_mem
      · exact hdiago2_mem
      · exact hdiagh_mem
    | one => rw [hdiag_one]; exact one_mem _
    | mul x y _ _ ihx ihy =>
      have : diagU (x * y) 1 = diagU x 1 * diagU y 1 := by rw [hdiag_mul, mul_one]
      rw [this]; exact mul_mem ihx ihy
    | inv x _ ihx =>
      have : diagU x⁻¹ 1 = (diagU x 1)⁻¹ := by rw [hdiag_inv, inv_one]
      rw [this]; exact inv_mem ihx
  have hdiag_mem : ∀ a ∈ waldronO, ∀ b ∈ waldronO, diagU a b ∈ grpO_OO := by
    intro a ha b hb
    have hb1 : diagU 1 b ∈ grpO_OO := by
      have hc := hconj_swap 1 b 1
      simp only [one_mul, inv_one, mul_one] at hc
      rw [← hc]; exact mul_mem (mul_mem hswap1_mem (hdiag_left_mem b hb)) hswap1_mem
    have : diagU a b = diagU a 1 * diagU 1 b := by rw [hdiag_mul, mul_one, one_mul]
    rw [this]; exact mul_mem (hdiag_left_mem a ha) hb1
  have hmem_iff : ∀ g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ,
      g ∈ grpO_OO ↔
        (∃ a ∈ waldronO, ∃ b ∈ waldronO, g = diagU a b) ∨
        (∃ a ∈ waldronO, ∃ b ∈ waldronO, g = diagU a b * swapRefl 1) := by
    intro g
    constructor
    · intro hg
      rw [grpO_OO_def, imprimitiveReflGroup_def] at hg
      have ho1_O : octGen1 ∈ waldronO := Subgroup.subset_closure (by simp)
      have hh_O : hurwitzGen ∈ waldronO := Subgroup.subset_closure (by simp)
      have hswap_diag (a b : unitary ℍ[ℝ]) :
          swapRefl 1 * diagU a b = diagU b a * swapRefl 1 := by
        apply Units.ext
        simp only [diagU, Units.val_mul, val_swapRefl, val_unitOfUnitary, mat2_mul]
        exact mat2_ext (by simp) (by simp) (by simp) (by simp)
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨c, hc, rfl⟩ | ⟨h, hh, rfl⟩
        · right
          have hcO : c ∈ waldronO := by rcases hc with rfl | rfl; exacts [one_mem _, hh_O]
          refine ⟨c, hcO, c⁻¹, inv_mem hcO, ?_⟩
          apply Units.ext
          simp only [diagU, Units.val_mul, val_swapRefl, val_unitOfUnitary, mat2_mul,
            ← Unitary.star_eq_inv, Unitary.coe_star]
          exact mat2_ext (by simp) (by simp) (by simp) (by simp)
        · left
          simp only [Set.mem_singleton_iff] at hh; subst hh
          exact ⟨octGen1, ho1_O, 1, one_mem _, by apply Units.ext; simp [diagU, val_diagRefl]⟩
      | one => exact Or.inl ⟨1, one_mem _, 1, one_mem _, hdiag_one.symm⟩
      | mul x y _ _ ihx ihy =>
        rcases ihx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩ | ⟨a₁, ha₁, b₁, hb₁, rfl⟩ <;>
          rcases ihy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩ | ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        · exact Or.inl ⟨a₁ * a₂, mul_mem ha₁ ha₂, b₁ * b₂, mul_mem hb₁ hb₂, hdiag_mul _ _ _ _⟩
        · exact Or.inr ⟨a₁ * a₂, mul_mem ha₁ ha₂, b₁ * b₂, mul_mem hb₁ hb₂, by
            rw [← mul_assoc, hdiag_mul]⟩
        · exact Or.inr ⟨a₁ * b₂, mul_mem ha₁ hb₂, b₁ * a₂, mul_mem hb₁ ha₂, by
            rw [mul_assoc, hswap_diag, ← mul_assoc, hdiag_mul]⟩
        · exact Or.inl ⟨a₁ * b₂, mul_mem ha₁ hb₂, b₁ * a₂, mul_mem hb₁ ha₂, by
            rw [mul_assoc, ← mul_assoc (swapRefl 1), hswap_diag, mul_assoc, swapRefl_mul_self,
              mul_one, hdiag_mul]⟩
      | inv x _ ihx =>
        rcases ihx with ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
        · exact Or.inl ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, hdiag_inv a b⟩
        · exact Or.inr ⟨b⁻¹, inv_mem hb, a⁻¹, inv_mem ha, by
            rw [mul_inv_rev, swapRefl_inv, hdiag_inv, hswap_diag]⟩
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
      · exact hdiag_mem a ha b hb
      · exact mul_mem (hdiag_mem a ha b hb) hswap1_mem
  let toFun : Bool × waldronO × waldronO → grpO_OO := fun
    | (false, a, b) => ⟨diagU a.1 b.1, hdiag_mem a.1 a.2 b.1 b.2⟩
    | (true, a, b) => ⟨diagU a.1 b.1 * swapRefl 1, mul_mem (hdiag_mem a.1 a.2 b.1 b.2) hswap1_mem⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · rintro ⟨t₁, a₁, b₁⟩ ⟨t₂, a₂, b₂⟩ h
      have hval := congrArg (fun x : grpO_OO ↦ x.1.1) h
      cases t₁ <;> cases t₂
      · simp only [toFun, diagU, val_unitOfUnitary] at hval
        have ha : (a₁.1 : ℍ[ℝ]) = (a₂.1 : ℍ[ℝ]) := by
          simpa using congrFun (congrFun hval 0) 0
        have hb : (b₁.1 : ℍ[ℝ]) = (b₂.1 : ℍ[ℝ]) := by
          simpa using congrFun (congrFun hval 1) 1
        exact Prod.ext rfl (Prod.ext (Subtype.ext (Subtype.ext ha)) (Subtype.ext (Subtype.ext hb)))
      · exfalso
        simp only [toFun, diagU, Units.val_mul, val_unitOfUnitary, val_swapRefl, mat2_mul] at hval
        have h00 : (a₁.1 : ℍ[ℝ]) = 0 := by simpa using congrFun (congrFun hval 0) 0
        have hns := (Quaternion.mem_unitary_iff_normSq_eq_one _).mp a₁.1.2
        rw [h00, map_zero] at hns; norm_num at hns
      · exfalso
        simp only [toFun, diagU, Units.val_mul, val_unitOfUnitary, val_swapRefl, mat2_mul] at hval
        have h00 : (0 : ℍ[ℝ]) = (a₂.1 : ℍ[ℝ]) := by simpa using congrFun (congrFun hval 0) 0
        have hns := (Quaternion.mem_unitary_iff_normSq_eq_one _).mp a₂.1.2
        rw [← h00, map_zero] at hns; norm_num at hns
      · simp only [toFun, diagU, Units.val_mul, val_unitOfUnitary, val_swapRefl, mat2_mul] at hval
        have ha : (a₁.1 : ℍ[ℝ]) = (a₂.1 : ℍ[ℝ]) := by
          simpa using congrFun (congrFun hval 0) 1
        have hb : (b₁.1 : ℍ[ℝ]) = (b₂.1 : ℍ[ℝ]) := by
          simpa using congrFun (congrFun hval 1) 0
        exact Prod.ext rfl (Prod.ext (Subtype.ext (Subtype.ext ha)) (Subtype.ext (Subtype.ext hb)))
    · rintro ⟨g, hg⟩
      rcases (hmem_iff g).mp hg with ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · exact ⟨(false, ⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      · exact ⟨(true, ⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective toFun hbij), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, natCard_waldronO]

/-- Table `WalTayTOI` (line 2260) prints `4068` for $|G_{\mathcal{O}}(\mathcal{O}, \mathcal{O})|$,
whereas the true order is `4608` (as given in Table `TOIDngroups-table`, line 890). -/
theorem natCard_grpO_OO_ne_4068 : Nat.card grpO_OO ≠ 4068 := by
  rw [natCard_grpO_OO]; norm_num

end SourceErrata

end Papers.arxiv_2601_17075
end
