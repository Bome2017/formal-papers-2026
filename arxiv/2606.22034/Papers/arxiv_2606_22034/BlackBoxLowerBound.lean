module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Auditing
   Combinatorial Randomness from Finite Transcripts", arXiv:2606.22034 (v1),
   https://arxiv.org/abs/2606.22034v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22034.AuditModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Theorem 1: Black-Box Audit Lower Bound and Benchmark Sparse-Uniformity Radii

This module formalizes the minimax lower bound of Theorem 1 (via Paninski's paired-bin
perturbation construction on `PMF (DrawSpace m k)` and `transcriptMeasure`) together with the
benchmark non-auditability radius calculations from Section 3 of Faruk Alpay and Levent Sarioglu,
*"Auditing Combinatorial Randomness from Finite Transcripts"* (`arXiv:2606.22034v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22034.separatedAltClass`: the $\varepsilon$-separated alternative class
  $\mathcal{P}_\varepsilon = \{P \in \mathrm{PMF}(\Omega_{m,k}) : \mathrm{TV}(P, U) \ge
  \varepsilon\}$.
* `Papers.arxiv_2606_22034.paninskiLaw`, `Papers.arxiv_2606_22034.tvDist_paninskiLaw_uniform`,
  `Papers.arxiv_2606_22034.paninskiLaw_mem_separatedAltClass`: Paninski's paired-bin perturbation
  family $P_z \in \mathrm{PMF}(\Omega_{m,k})$ at exact total variation distance $\varepsilon$ from
  $U$.
* `Papers.arxiv_2606_22034.auditLowerBoundConst`,
  `Papers.arxiv_2606_22034.auditLowerBoundConst_pos`,
  `Papers.arxiv_2606_22034.black_box_audit_lower_bound`,
  `Papers.arxiv_2606_22034.black_box_audit_lower_bound_of_le_third`,
  `Papers.arxiv_2606_22034.arbAltRadius_le_of_uniform_audit`: Theorem 1 minimax lower bound
  $n \ge c_{\mathrm{audit}}(\alpha, \beta) \sqrt{\binom{m}{k}} / \varepsilon^2$ for any
  level-$\alpha$ transcript auditor with uniform power $1 - \beta$ over $\mathcal{P}_\varepsilon$.
* `Papers.arxiv_2606_22034.arbAltRadius_euromillions_1956_bounds`,
  `Papers.arxiv_2606_22034.arbAltRadius_lotto_6_49_2300_bounds`,
  `Papers.arxiv_2606_22034.arbAltRadius_lotto_6_90_1000_bounds`: benchmark sparse-uniformity
  radii for $5/50$, $6/49$, and $6/90$ lottery transcript lengths.

## Source correspondence

* `main.tex` (`arXiv:2606.22034v1`):
  * Section 3, Theorem 1 (lines 176–196): `separatedAltClass`, `paninskiLaw`,
    `tvDist_paninskiLaw_uniform`, `auditLowerBoundConst`, `black_box_audit_lower_bound`,
    `black_box_audit_lower_bound_of_le_third`.
  * Section 3, benchmark sparse-uniformity calculations (lines 198–204):
    `arbAltRadius_le_of_uniform_audit`, `arbAltRadius_euromillions_1956_bounds`,
    `arbAltRadius_lotto_6_49_2300_bounds`, `arbAltRadius_lotto_6_90_1000_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22034

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### 1. Separated alternative class $\mathcal{P}_\varepsilon$ -/

/-- The $\varepsilon$-separated alternative class
$\mathcal{P}_\varepsilon = \{P : \mathrm{TV}(P, U) \ge \varepsilon\}$ of source draw laws on
$\Omega_{m,k}$ at total variation distance at least $\varepsilon$ from the uniform law $U$. -/
def separatedAltClass {m k : ℕ} (hkm : k ≤ m) (ε : ℝ) : Set (PMF (DrawSpace m k)) :=
  { P : PMF (DrawSpace m k) | ε ≤ drawTvDist P (uniformDrawLaw m k hkm) }

/-- Definitional unfolding of `separatedAltClass`. -/
theorem separatedAltClass_def {m k : ℕ} (hkm : k ≤ m) (ε : ℝ) :
    separatedAltClass hkm ε =
      { P : PMF (DrawSpace m k) | ε ≤ drawTvDist P (uniformDrawLaw m k hkm) } := by
  rfl

@[simp, grind =]
theorem mem_separatedAltClass_iff {m k : ℕ} (hkm : k ≤ m) (ε : ℝ) (P : PMF (DrawSpace m k)) :
    P ∈ separatedAltClass hkm ε ↔ ε ≤ drawTvDist P (uniformDrawLaw m k hkm) :=
  Iff.rfl

/-- `separatedAltClass hkm ε` is antitone in the separation radius $\varepsilon$. -/
theorem separatedAltClass_antitone {m k : ℕ} (hkm : k ≤ m) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    separatedAltClass hkm ε₂ ⊆ separatedAltClass hkm ε₁ :=
  fun _ hP ↦ le_trans hε hP

/-! ### 2. Paninski's paired-bin perturbation family on $\Omega_{m,k}$ -/

/-- Canonical enumeration of the draw space $\Omega_{m,k}$ by `Fin (Nat.choose m k)`. -/
noncomputable def enumDraw (m k : ℕ) : DrawSpace m k ≃ Fin (Nat.choose m k) :=
  Fintype.equivOfCardEq (by rw [card_drawSpace, Fintype.card_fin])

/-- Rademacher sign $\pm 1 \in \mathbb{R}$ associated with a Boolean bit. -/
def paninskiSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `paninskiSign`. -/
theorem paninskiSign_def (b : Bool) : paninskiSign b = if b then 1 else -1 := by rfl

@[simp, grind =]
theorem abs_paninskiSign (b : Bool) : |paninskiSign b| = 1 := by
  cases b <;> simp [paninskiSign]

@[simp, grind =]
theorem paninskiSign_sq (b : Bool) : paninskiSign b ^ 2 = 1 := by
  cases b <;> simp [paninskiSign]

@[simp, grind =]
theorem paninskiSign_mul_self (b : Bool) : paninskiSign b * paninskiSign b = 1 := by
  cases b <;> simp [paninskiSign]

/-- Signed paired-bin perturbation $\delta_z(i)$ on bin index $i \in \mathbb{N}$ across $M$
disjoint bin pairs $\{2j, 2j+1\}$ ($0 \le j < M$). -/
noncomputable def paninskiPerturb {M : ℕ} (ε : ℝ) (z : Fin M → Bool) (i : ℕ) : ℝ :=
  if h : i < 2 * M then
    (if i % 2 = 0 then (1 : ℝ) else -1) * paninskiSign (z ⟨i / 2, by omega⟩) * (ε / (M : ℝ))
  else
    0

/-- Definitional unfolding of `paninskiPerturb`. -/
theorem paninskiPerturb_def {M : ℕ} (ε : ℝ) (z : Fin M → Bool) (i : ℕ) :
    paninskiPerturb ε z i =
      if h : i < 2 * M then
        (if i % 2 = 0 then (1 : ℝ) else -1) * paninskiSign (z ⟨i / 2, by omega⟩) * (ε / (M : ℝ))
      else
        0 := by
  rfl

@[simp]
theorem paninskiPerturb_two_mul {M : ℕ} (ε : ℝ) (z : Fin M → Bool) (j : Fin M) :
    paninskiPerturb ε z (2 * j.val) = paninskiSign (z j) * (ε / (M : ℝ)) := by
  have hj : 2 * j.val < 2 * M := by omega
  have hmod : (2 * j.val) % 2 = 0 := Nat.mul_mod_right 2 j.val
  have hdiv : (⟨(2 * j.val) / 2, by omega⟩ : Fin M) = j := by
    ext; dsimp; omega
  simp only [paninskiPerturb_def, hj, ↓reduceDIte, hmod, ↓reduceIte, one_mul, hdiv]

@[simp]
theorem paninskiPerturb_two_mul_add_one {M : ℕ} (ε : ℝ) (z : Fin M → Bool) (j : Fin M) :
    paninskiPerturb ε z (2 * j.val + 1) = -(paninskiSign (z j) * (ε / (M : ℝ))) := by
  have hj : 2 * j.val + 1 < 2 * M := by omega
  have hmod : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin M) = j := by
    ext; dsimp; omega
  simp only [paninskiPerturb_def, hj, ↓reduceDIte, hmod, ↓reduceIte, neg_mul, one_mul, hdiv]

theorem paninskiPerturb_of_le {M : ℕ} (ε : ℝ) (z : Fin M → Bool) {i : ℕ} (hi : 2 * M ≤ i) :
    paninskiPerturb ε z i = 0 := by
  have hnot : ¬ i < 2 * M := not_lt.mpr hi
  simp [paninskiPerturb_def, hnot]

theorem abs_paninskiPerturb_le {M : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (z : Fin M → Bool) (i : ℕ) :
    |paninskiPerturb ε z i| ≤ ε / (M : ℝ) := by
  rw [paninskiPerturb_def]
  split_ifs with h hmod
  · rw [one_mul, abs_mul, abs_paninskiSign, one_mul,
      abs_of_nonneg (div_nonneg hε (Nat.cast_nonneg M))]
  · rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_paninskiSign, one_mul,
      abs_of_nonneg (div_nonneg hε (Nat.cast_nonneg M))]
  · rw [abs_zero]
    exact div_nonneg hε (Nat.cast_nonneg M)

private theorem sum_range_two_mul (M : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * M), F i = ∑ j ∈ Finset.range M, (F (2 * j) + F (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private theorem sum_drawSpace_eq_sum_pairs {m k : ℕ} (F : ℕ → ℝ)
    (hF : ∀ i, 2 * (Nat.choose m k / 2) ≤ i → F i = 0) :
    ∑ S : DrawSpace m k, F (enumDraw m k S).val =
      ∑ j : Fin (Nat.choose m k / 2), (F (2 * j.val) + F (2 * j.val + 1)) := by
  rw [Fintype.sum_equiv (enumDraw m k) _ (fun i : Fin (Nat.choose m k) ↦ F i.val) (fun _ ↦ rfl),
    Fin.sum_univ_eq_sum_range F (Nat.choose m k)]
  have hNM : Nat.choose m k = 2 * (Nat.choose m k / 2) ∨
      Nat.choose m k = 2 * (Nat.choose m k / 2) + 1 := by omega
  have hrange : ∑ i ∈ Finset.range (Nat.choose m k), F i =
      ∑ i ∈ Finset.range (2 * (Nat.choose m k / 2)), F i := by
    rcases hNM with hEq | hEq
    · conv_lhs => rw [hEq]
    · conv_lhs => rw [hEq]
      rw [Finset.sum_range_succ, hF (2 * (Nat.choose m k / 2)) le_rfl, add_zero]
  rw [hrange, sum_range_two_mul,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ F (2 * j) + F (2 * j + 1)) (Nat.choose m k / 2)]

/-- The paired-bin perturbations sum to zero over $\Omega_{m,k}$. -/
@[simp]
theorem sum_paninskiPerturb (m k : ℕ) (ε : ℝ) (z : Fin (Nat.choose m k / 2) → Bool) :
    ∑ S : DrawSpace m k, paninskiPerturb ε z (enumDraw m k S).val = 0 := by
  rw [sum_drawSpace_eq_sum_pairs _ (fun _ hi ↦ paninskiPerturb_of_le ε z hi)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [paninskiPerturb_two_mul, paninskiPerturb_two_mul_add_one, add_neg_cancel]

/-- **Paninski's paired-bin perturbation law $P_z$**: for $2 \le \binom{m}{k}$,
$0 \le \varepsilon \le \lfloor \binom{m}{k} / 2 \rfloor / \binom{m}{k}$, and any sign assignment
$z \in \{\pm 1\}^{\lfloor \binom{m}{k} / 2 \rfloor}$, $P_z \in \mathrm{PMF}(\Omega_{m,k})$
perturbs each of the $M = \lfloor \binom{m}{k} / 2 \rfloor$ draw pairs by $\pm \varepsilon / M$
around the uniform mass $\binom{m}{k}^{-1}$. -/
noncomputable def paninskiLaw {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (z : Fin (Nat.choose m k / 2) → Bool) : PMF (DrawSpace m k) :=
  pmfOfReal
    (fun S ↦ (Nat.choose m k : ℝ)⁻¹ + paninskiPerturb ε z (enumDraw m k S).val)
    (fun S ↦ by
      have hM_pos : (0 : ℝ) < ((Nat.choose m k / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : ε / ((Nat.choose m k / 2 : ℕ) : ℝ) ≤ (Nat.choose m k : ℝ)⁻¹ := by
        rw [div_le_iff₀ hM_pos, inv_mul_eq_div]
        exact hεM
      have habs := le_trans (abs_paninskiPerturb_le hε0 z (enumDraw m k S).val) hdiv
      linarith [(abs_le.mp habs).1])
    (by
      rw [Finset.sum_add_distrib, sum_paninskiPerturb, add_zero, Finset.sum_const,
        Finset.card_univ, card_drawSpace, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne')])

@[simp, grind =]
theorem paninskiLaw_apply {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (z : Fin (Nat.choose m k / 2) → Bool) (S : DrawSpace m k) :
    paninskiLaw hkm hN ε hε0 hεM z S =
      ENNReal.ofReal ((Nat.choose m k : ℝ)⁻¹ + paninskiPerturb ε z (enumDraw m k S).val) :=
  pmfOfReal_apply _ _ _ S

theorem paninskiLaw_apply_toReal {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (z : Fin (Nat.choose m k / 2) → Bool) (S : DrawSpace m k) :
    (paninskiLaw hkm hN ε hε0 hεM z S).toReal =
      (Nat.choose m k : ℝ)⁻¹ + paninskiPerturb ε z (enumDraw m k S).val :=
  pmfOfReal_apply_toReal _ _ _ S

/-- Every Paninski perturbation law $P_z$ lies at exact total variation distance $\varepsilon$
from the uniform draw law $U$. -/
@[simp, grind =]
theorem tvDist_paninskiLaw_uniform {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (z : Fin (Nat.choose m k / 2) → Bool) :
    drawTvDist (paninskiLaw hkm hN ε hε0 hεM z) (uniformDrawLaw m k hkm) = ε := by
  rw [drawTvDist_eq_half_sum_abs]
  have hsub : ∀ S : DrawSpace m k,
      |(paninskiLaw hkm hN ε hε0 hεM z S).toReal - (uniformDrawLaw m k hkm S).toReal| =
        |paninskiPerturb ε z (enumDraw m k S).val| := fun S ↦ by
    rw [paninskiLaw_apply_toReal, uniformDrawLaw_apply_toReal, add_sub_cancel_left]
  simp_rw [hsub]
  rw [sum_drawSpace_eq_sum_pairs (fun i ↦ |paninskiPerturb ε z i|) (fun i hi ↦ by
    rw [paninskiPerturb_of_le ε z hi, abs_zero])]
  have hM_ne : ((Nat.choose m k / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hεM_nonneg : 0 ≤ ε / ((Nat.choose m k / 2 : ℕ) : ℝ) :=
    div_nonneg hε0 (Nat.cast_nonneg _)
  have hpair : ∀ j : Fin (Nat.choose m k / 2),
      |paninskiPerturb ε z (2 * j.val)| + |paninskiPerturb ε z (2 * j.val + 1)| =
        2 * (ε / ((Nat.choose m k / 2 : ℕ) : ℝ)) := fun j ↦ by
    rw [paninskiPerturb_two_mul, paninskiPerturb_two_mul_add_one, abs_neg, abs_mul,
      abs_paninskiSign, one_mul, abs_of_nonneg hεM_nonneg]
    ring
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM_ne]

/-- Every Paninski perturbation law $P_z$ belongs to the $\varepsilon$-separated alternative class
$\mathcal{P}_\varepsilon$. -/
theorem paninskiLaw_mem_separatedAltClass {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (z : Fin (Nat.choose m k / 2) → Bool) :
    paninskiLaw hkm hN ε hε0 hεM z ∈ separatedAltClass hkm ε := by
  rw [mem_separatedAltClass_iff, tvDist_paninskiLaw_uniform]

/-- Rescaled inner product $\sum_{S \in \Omega_{m,k}} \binom{m}{k} P_z(S) P_{z'}(S)$ between two
Paninski laws $P_z$ and $P_{z'}$. -/
theorem sum_choose_mul_paninskiLaw_mul {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (z z' : Fin (Nat.choose m k / 2) → Bool) :
    ∑ S : DrawSpace m k,
      (Nat.choose m k : ℝ) *
        ((paninskiLaw hkm hN ε hε0 hεM z S).toReal *
          (paninskiLaw hkm hN ε hε0 hεM z' S).toReal) =
      1 + (2 * (Nat.choose m k : ℝ) * ε ^ 2 / ((Nat.choose m k / 2 : ℕ) : ℝ) ^ 2) *
        ∑ j : Fin (Nat.choose m k / 2), paninskiSign (z j) * paninskiSign (z' j) := by
  have hN_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexpand : ∀ S : DrawSpace m k,
      (Nat.choose m k : ℝ) *
        ((paninskiLaw hkm hN ε hε0 hεM z S).toReal *
          (paninskiLaw hkm hN ε hε0 hεM z' S).toReal) =
        (Nat.choose m k : ℝ)⁻¹ + paninskiPerturb ε z (enumDraw m k S).val +
          paninskiPerturb ε z' (enumDraw m k S).val +
          (Nat.choose m k : ℝ) * (paninskiPerturb ε z (enumDraw m k S).val *
            paninskiPerturb ε z' (enumDraw m k S).val) := fun S ↦ by
    rw [paninskiLaw_apply_toReal, paninskiLaw_apply_toReal]
    field_simp [hN_ne]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, sum_paninskiPerturb, add_zero, ← Finset.mul_sum]
  have hunif : ∑ _ : DrawSpace m k, (Nat.choose m k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_drawSpace, nsmul_eq_mul,
      mul_inv_cancel₀ hN_ne]
  rw [hunif]
  have hquad := sum_drawSpace_eq_sum_pairs
    (fun i ↦ paninskiPerturb ε z i * paninskiPerturb ε z' i)
    (fun i hi ↦ by rw [paninskiPerturb_of_le ε z hi, zero_mul])
  rw [hquad]
  have hpair : ∀ j : Fin (Nat.choose m k / 2),
      paninskiPerturb ε z (2 * j.val) * paninskiPerturb ε z' (2 * j.val) +
        paninskiPerturb ε z (2 * j.val + 1) * paninskiPerturb ε z' (2 * j.val + 1) =
        (2 * ε ^ 2 / ((Nat.choose m k / 2 : ℕ) : ℝ) ^ 2) *
          (paninskiSign (z j) * paninskiSign (z' j)) := fun j ↦ by
    rw [paninskiPerturb_two_mul, paninskiPerturb_two_mul,
      paninskiPerturb_two_mul_add_one, paninskiPerturb_two_mul_add_one]
    ring
  simp_rw [hpair, ← Finset.mul_sum]
  ring

/-! ### 3. Mixture second-moment bound and Theorem 1 (Black-box audit lower bound) -/

/-- Uniform mixture transcript weight
$\bar{w}(\omega) = 2^{-M} \sum_{z \in \{\pm 1\}^M} P_z^n(\{\omega\})$ across the $2^M$ Paninski
perturbation laws. -/
noncomputable def paninskiMixtureWeight {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (n : ℕ) (ω : Transcript m k n) : ℝ :=
  ((2 : ℝ) ^ (Nat.choose m k / 2))⁻¹ *
    ∑ z : Fin (Nat.choose m k / 2) → Bool,
      (transcriptMeasure (paninskiLaw hkm hN ε hε0 hεM z) n).real {ω}

/-- Definitional unfolding of `paninskiMixtureWeight`. -/
theorem paninskiMixtureWeight_def {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (n : ℕ) (ω : Transcript m k n) :
    paninskiMixtureWeight hkm hN ε hε0 hεM n ω =
      ((2 : ℝ) ^ (Nat.choose m k / 2))⁻¹ *
        ∑ z : Fin (Nat.choose m k / 2) → Bool,
          (transcriptMeasure (paninskiLaw hkm hN ε hε0 hεM z) n).real {ω} := by
  rfl

private theorem card_signVec (M : ℕ) : Fintype.card (Fin M → Bool) = 2 ^ M := by
  simp

private theorem sum_transcriptMeasure_real_singleton {m k n : ℕ} (P : PMF (DrawSpace m k)) :
    ∑ ω : Transcript m k n, (transcriptMeasure P n).real {ω} = 1 := by
  simp_rw [transcriptMeasure_real_singleton]
  exact sum_transcriptWeight_toReal P

private theorem uniformDrawLaw_transcriptMeasure_real_singleton {m k n : ℕ} (hkm : k ≤ m)
    (ω : Transcript m k n) :
    (transcriptMeasure (uniformDrawLaw m k hkm) n).real {ω} = ((Nat.choose m k : ℝ)⁻¹) ^ n := by
  rw [transcriptMeasure_real_singleton]
  simp

/-- The mixture transcript weights `paninskiMixtureWeight` sum to $1$ over $\Omega_{m,k}^n$. -/
@[simp, grind =]
theorem sum_paninskiMixtureWeight {m k : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ)) (n : ℕ) :
    ∑ ω : Transcript m k n, paninskiMixtureWeight hkm hN ε hε0 hεM n ω = 1 := by
  simp only [paninskiMixtureWeight_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_transcriptMeasure_real_singleton, Finset.sum_const, Finset.card_univ,
    card_signVec, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel₀ (by positivity)

private theorem card_transcript (m k n : ℕ) :
    Fintype.card (Transcript m k n) = Nat.choose m k ^ n := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_drawSpace]

private theorem cauchy_schwarz_paninskiMixtureWeight {m k n : ℕ}
    (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ)) :
    (∑ ω : Transcript m k n,
      |paninskiMixtureWeight hkm hN ε hε0 hεM n ω -
        (transcriptMeasure (uniformDrawLaw m k hkm) n).real {ω}|) ^ 2 ≤
      (Nat.choose m k : ℝ) ^ n *
        (∑ ω : Transcript m k n, paninskiMixtureWeight hkm hN ε hε0 hεM n ω ^ 2) - 1 := by
  set w := paninskiMixtureWeight hkm hN ε hε0 hεM n
  set c := (((Nat.choose m k : ℝ)⁻¹) ^ n)
  have hN_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNc : (Nat.choose m k : ℝ) ^ n * c = 1 := by
    dsimp [c]
    rw [← mul_pow, mul_inv_cancel₀ hN_ne, one_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Transcript m k n))
    (fun _ ↦ (1 : ℝ)) (fun ω ↦ |w ω - c|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, card_transcript,
    nsmul_eq_mul, Nat.cast_pow, sq_abs] at hcs
  have hexp : (Nat.choose m k : ℝ) ^ n * ∑ ω : Transcript m k n, (w ω - c) ^ 2 =
      (Nat.choose m k : ℝ) ^ n * (∑ ω : Transcript m k n, w ω ^ 2) - 1 := by
    have hsum : ∑ ω : Transcript m k n, (w ω - c) ^ 2 =
        (∑ ω : Transcript m k n, w ω ^ 2) - 2 * c * (∑ ω : Transcript m k n, w ω) +
          (Nat.choose m k : ℝ) ^ n * c ^ 2 := by
      calc ∑ ω : Transcript m k n, (w ω - c) ^ 2
          = ∑ ω : Transcript m k n, (w ω ^ 2 - 2 * c * w ω + c ^ 2) :=
            Finset.sum_congr rfl fun ω _ ↦ by ring
        _ = (∑ ω : Transcript m k n, w ω ^ 2) - 2 * c * (∑ ω : Transcript m k n, w ω) +
              (Nat.choose m k : ℝ) ^ n * c ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, card_transcript, nsmul_eq_mul, Nat.cast_pow]
    rw [hsum, sum_paninskiMixtureWeight]
    calc (Nat.choose m k : ℝ) ^ n *
          ((∑ ω : Transcript m k n, w ω ^ 2) - 2 * c * 1 + (Nat.choose m k : ℝ) ^ n * c ^ 2)
        = (Nat.choose m k : ℝ) ^ n * (∑ ω : Transcript m k n, w ω ^ 2) -
            2 * ((Nat.choose m k : ℝ) ^ n * c) +
            ((Nat.choose m k : ℝ) ^ n * c) ^ 2 := by ring
      _ = (Nat.choose m k : ℝ) ^ n * (∑ ω : Transcript m k n, w ω ^ 2) - 1 := by
          rw [hNc]; ring
  rw [← hexp]
  simpa [uniformDrawLaw_transcriptMeasure_real_singleton, c] using hcs

private theorem rejectionProb_eq_sum_real_singleton {m k n : ℕ}
    (A : TranscriptAuditor m k n) (P : PMF (DrawSpace m k)) :
    rejectionProb A P =
      ∑ ω : Transcript m k n, (transcriptMeasure P n).real {ω} * A ω := by
  rw [rejectionProb_def, integral_transcriptMeasure]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [transcriptMeasure_real_singleton]

private theorem four_mul_sq_le_paninski_second_moment {m k n : ℕ}
    (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (A : TranscriptAuditor m k n) {α β : ℝ} (hαβ : α + β ≤ 1)
    (hlevel : IsLevelAuditor hkm A α)
    (hpower : ∀ P ∈ separatedAltClass hkm ε, 1 - β ≤ rejectionProb A P) :
    4 * (1 - α - β) ^ 2 ≤
      (Nat.choose m k : ℝ) ^ n *
        (∑ ω : Transcript m k n, paninskiMixtureWeight hkm hN ε hε0 hεM n ω ^ 2) - 1 := by
  set w := paninskiMixtureWeight hkm hN ε hε0 hεM n
  set U := uniformDrawLaw m k hkm
  have hmix_pow : 1 - β ≤ ∑ ω : Transcript m k n, w ω * A ω := by
    dsimp [w]
    simp only [paninskiMixtureWeight_def, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    have heach : ∀ z : Fin (Nat.choose m k / 2) → Bool,
        ((2 : ℝ) ^ (Nat.choose m k / 2))⁻¹ * (1 - β) ≤
          ∑ x : Transcript m k n,
            ((2 : ℝ) ^ (Nat.choose m k / 2))⁻¹ *
              ((transcriptMeasure (paninskiLaw hkm hN ε hε0 hεM z) n).real {x} * A x) :=
      fun z ↦ by
        rw [← Finset.mul_sum, ← rejectionProb_eq_sum_real_singleton]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hpower _ (paninskiLaw_mem_separatedAltClass hkm hN ε hε0 hεM z)
    refine le_trans ?_ (Finset.sum_le_sum fun z _ ↦ heach z)
    rw [Finset.sum_const, Finset.card_univ, card_signVec, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hU_level : ∑ ω : Transcript m k n, (transcriptMeasure U n).real {ω} * A ω ≤ α := by
    rw [← rejectionProb_eq_sum_real_singleton]
    exact (isLevelAuditor_iff hkm A α).mp hlevel
  have hdiff : 1 - α - β ≤
      (1 / 2 : ℝ) * ∑ ω : Transcript m k n, |w ω - (transcriptMeasure U n).real {ω}| := by
    have h1 : 1 - α - β ≤
        (∑ ω : Transcript m k n, w ω * A ω) -
          (∑ ω : Transcript m k n, (transcriptMeasure U n).real {ω} * A ω) := by linarith
    exact le_trans h1 (sum_sub_mul_rejectProb_le_half_sum_abs A w
      (fun ω ↦ (transcriptMeasure U n).real {ω})
      (sum_paninskiMixtureWeight hkm hN ε hε0 hεM n)
      (sum_transcriptMeasure_real_singleton U))
  have h2 : 2 * (1 - α - β) ≤
      ∑ ω : Transcript m k n, |w ω - (transcriptMeasure U n).real {ω}| := by
    linarith
  have hsq : 4 * (1 - α - β) ^ 2 ≤
      (∑ ω : Transcript m k n, |w ω - (transcriptMeasure U n).real {ω}|) ^ 2 := by
    have hnonneg : 0 ≤ 2 * (1 - α - β) := by linarith
    calc 4 * (1 - α - β) ^ 2 = (2 * (1 - α - β)) ^ 2 := by ring
      _ ≤ (∑ ω : Transcript m k n, |w ω - (transcriptMeasure U n).real {ω}|) ^ 2 :=
          pow_le_pow_left₀ hnonneg h2 2
  exact le_trans hsq (cauchy_schwarz_paninskiMixtureWeight hkm hN ε hε0 hεM)

private theorem sum_transcript_paninskiLaw_mul {m k n : ℕ}
    (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (z z' : Fin (Nat.choose m k / 2) → Bool) :
    (Nat.choose m k : ℝ) ^ n *
      ∑ ω : Transcript m k n,
        (transcriptMeasure (paninskiLaw hkm hN ε hε0 hεM z) n).real {ω} *
          (transcriptMeasure (paninskiLaw hkm hN ε hε0 hεM z') n).real {ω} =
      (∑ S : DrawSpace m k,
        (Nat.choose m k : ℝ) *
          ((paninskiLaw hkm hN ε hε0 hεM z S).toReal *
            (paninskiLaw hkm hN ε hε0 hεM z' S).toReal)) ^ n := by
  set Pz := paninskiLaw hkm hN ε hε0 hεM z
  set Pz' := paninskiLaw hkm hN ε hε0 hεM z'
  have hpow : (Nat.choose m k : ℝ) ^ n = ∏ _ : Fin n, (Nat.choose m k : ℝ) := by simp
  rw [hpow, Finset.mul_sum]
  have hterm : ∀ ω : Transcript m k n,
      (∏ _ : Fin n, (Nat.choose m k : ℝ)) *
        ((transcriptMeasure Pz n).real {ω} * (transcriptMeasure Pz' n).real {ω}) =
        ∏ i : Fin n, ((Nat.choose m k : ℝ) * ((Pz (ω i)).toReal * (Pz' (ω i)).toReal)) :=
    fun ω ↦ by
      simp only [transcriptMeasure_real_singleton, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (S : DrawSpace m k) ↦
    (Nat.choose m k : ℝ) * ((Pz S).toReal * (Pz' S).toReal))]
  simp

private theorem sum_bool_exp_paninskiSign_mul (t : ℝ) (b' : Bool) :
    ∑ b : Bool, Real.exp (t * (paninskiSign b * paninskiSign b')) =
      2 * Real.cosh t := by
  rw [Real.cosh_eq]
  cases b' <;> simp [paninskiSign] <;> linarith

private theorem sum_signVec_exp_paninskiSign (M : ℕ) (t : ℝ) (z' : Fin M → Bool) :
    ∑ z : Fin M → Bool,
      Real.exp (∑ j : Fin M, t * (paninskiSign (z j) * paninskiSign (z' j))) =
      (2 * Real.cosh t) ^ M := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum
    (fun (j : Fin M) (b : Bool) ↦ Real.exp (t * (paninskiSign b * paninskiSign (z' j))))]
  simp_rw [sum_bool_exp_paninskiSign_mul]
  simp

private theorem paninski_second_moment_le_exp {m k : ℕ} (n : ℕ)
    (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ)) :
    (Nat.choose m k : ℝ) ^ n *
      (∑ ω : Transcript m k n, paninskiMixtureWeight hkm hN ε hε0 hεM n ω ^ 2) ≤
      Real.exp (54 * (n : ℝ) ^ 2 * ε ^ 4 / (Nat.choose m k : ℝ)) := by
  let N := Nat.choose m k
  let M := Nat.choose m k / 2
  let c := ((2 : ℝ) ^ M)⁻¹
  let lam := (n : ℝ) * (2 * (N : ℝ) * ε ^ 2 / (M : ℝ) ^ 2)
  have hfactor : (N : ℝ) ^ n *
      (∑ ω : Transcript m k n, paninskiMixtureWeight hkm hN ε hε0 hεM n ω ^ 2) =
      c ^ 2 * ∑ z : Fin M → Bool, ∑ z' : Fin M → Bool,
        (∑ S : DrawSpace m k,
          (N : ℝ) *
            ((paninskiLaw hkm hN ε hε0 hεM z S).toReal *
              (paninskiLaw hkm hN ε hε0 hεM z' S).toReal)) ^ n := by
    have hsq : ∀ ω : Transcript m k n,
        paninskiMixtureWeight hkm hN ε hε0 hεM n ω ^ 2 =
          c ^ 2 * ∑ z : Fin M → Bool, ∑ z' : Fin M → Bool,
            (transcriptMeasure (paninskiLaw hkm hN ε hε0 hεM z) n).real {ω} *
              (transcriptMeasure (paninskiLaw hkm hN ε hε0 hεM z') n).real {ω} := fun ω ↦ by
      dsimp [c, M]
      rw [paninskiMixtureWeight_def, mul_pow, sq (∑ z, _), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hsq]
    rw [← Finset.mul_sum, mul_left_comm ((N : ℝ) ^ n) (c ^ 2)]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    rw [← Finset.mul_sum, sum_transcript_paninskiLaw_mul]
  rw [hfactor]
  have hle_exp : ∀ z z' : Fin M → Bool,
      (∑ S : DrawSpace m k,
        (N : ℝ) *
          ((paninskiLaw hkm hN ε hε0 hεM z S).toReal *
            (paninskiLaw hkm hN ε hε0 hεM z' S).toReal)) ^ n ≤
        Real.exp (∑ j : Fin M, lam * (paninskiSign (z j) * paninskiSign (z' j))) := fun z z' ↦ by
    have hnonneg : 0 ≤ ∑ S : DrawSpace m k,
        (N : ℝ) * ((paninskiLaw hkm hN ε hε0 hεM z S).toReal *
          (paninskiLaw hkm hN ε hε0 hεM z' S).toReal) :=
      Finset.sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg N)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [sum_choose_mul_paninskiLaw_mul] at hnonneg ⊢
    set u := (2 * (N : ℝ) * ε ^ 2 / (M : ℝ) ^ 2) *
      ∑ j : Fin M, paninskiSign (z j) * paninskiSign (z' j)
    have hu : 1 + u ≤ Real.exp u := by
      rw [add_comm]
      exact Real.add_one_le_exp u
    calc (1 + u) ^ n
        ≤ (Real.exp u) ^ n := pow_le_pow_left₀ hnonneg hu n
      _ = Real.exp ((n : ℝ) * u) := (Real.exp_nat_mul u n).symm
      _ = Real.exp (∑ j : Fin M, lam * (paninskiSign (z j) * paninskiSign (z' j))) := by
          congr 1
          dsimp [lam, u]
          rw [← Finset.mul_sum]
          ring
  have hsum_le : c ^ 2 * ∑ z : Fin M → Bool, ∑ z' : Fin M → Bool,
        (∑ S : DrawSpace m k,
          (N : ℝ) *
            ((paninskiLaw hkm hN ε hε0 hεM z S).toReal *
              (paninskiLaw hkm hN ε hε0 hεM z' S).toReal)) ^ n ≤
      (Real.cosh lam) ^ M := by
    have h1 : ∑ z : Fin M → Bool, ∑ z' : Fin M → Bool,
        (∑ S : DrawSpace m k,
          (N : ℝ) *
            ((paninskiLaw hkm hN ε hε0 hεM z S).toReal *
              (paninskiLaw hkm hN ε hε0 hεM z' S).toReal)) ^ n ≤
        ∑ z' : Fin M → Bool, ∑ z : Fin M → Bool,
          Real.exp (∑ j : Fin M, lam * (paninskiSign (z j) * paninskiSign (z' j))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z' _ ↦ Finset.sum_le_sum fun z _ ↦ hle_exp z z'
    have h2 : ∑ z' : Fin M → Bool, ∑ z : Fin M → Bool,
        Real.exp (∑ j : Fin M, lam * (paninskiSign (z j) * paninskiSign (z' j))) =
        ((2 : ℝ) ^ M) ^ 2 * (Real.cosh lam) ^ M := by
      simp_rw [sum_signVec_exp_paninskiSign, Finset.sum_const, Finset.card_univ, card_signVec,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring
    calc c ^ 2 * ∑ z : Fin M → Bool, ∑ z' : Fin M → Bool, _
        ≤ c ^ 2 * (((2 : ℝ) ^ M) ^ 2 * (Real.cosh lam) ^ M) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
      _ = (Real.cosh lam) ^ M := by
          dsimp [c]
          rw [inv_pow, inv_mul_cancel_left₀ (by positivity)]
  refine le_trans hsum_le ?_
  have hcosh_pos : 0 ≤ Real.cosh lam := (Real.cosh_pos lam).le
  have hcosh : (Real.cosh lam) ^ M ≤ Real.exp ((M : ℝ) * (lam ^ 2 / 2)) := by
    calc (Real.cosh lam) ^ M
        ≤ (Real.exp (lam ^ 2 / 2)) ^ M :=
          pow_le_pow_left₀ hcosh_pos (Real.cosh_le_exp_half_sq lam) M
      _ = Real.exp ((M : ℝ) * (lam ^ 2 / 2)) := (Real.exp_nat_mul (lam ^ 2 / 2) M).symm
  refine le_trans hcosh (Real.exp_le_exp.mpr ?_)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNM3 : (N : ℝ) ≤ 3 * (M : ℝ) := by
    exact_mod_cast (by omega : N ≤ 3 * M)
  have hM_ge : (N : ℝ) / 3 ≤ (M : ℝ) := by linarith
  have hM3 : ((N : ℝ) / 3) ^ 3 ≤ (M : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hM_ge 3
  have hexp_eq : (M : ℝ) * (lam ^ 2 / 2) =
      (2 * (n : ℝ) ^ 2 * (N : ℝ) ^ 2 * ε ^ 4) / (M : ℝ) ^ 3 := by
    dsimp [lam]
    field_simp [hM_pos.ne']
  rw [hexp_eq]
  calc (2 * (n : ℝ) ^ 2 * (N : ℝ) ^ 2 * ε ^ 4) / (M : ℝ) ^ 3
      ≤ (2 * (n : ℝ) ^ 2 * (N : ℝ) ^ 2 * ε ^ 4) / ((N : ℝ) / 3) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM3
    _ = 54 * (n : ℝ) ^ 2 * ε ^ 4 / (N : ℝ) := by
        field_simp [hN_pos.ne']
        ring

/-- Explicit minimax constant
$c_{\mathrm{audit}}(\alpha, \beta) = \sqrt{\frac{1}{54} \log(1 + 4(1 - \alpha - \beta)^2)}$
in Theorem 1. -/
noncomputable def auditLowerBoundConst (α β : ℝ) : ℝ :=
  Real.sqrt (Real.log (1 + 4 * (1 - α - β) ^ 2) / 54)

/-- Definitional unfolding of `auditLowerBoundConst`. -/
theorem auditLowerBoundConst_def (α β : ℝ) :
    auditLowerBoundConst α β = Real.sqrt (Real.log (1 + 4 * (1 - α - β) ^ 2) / 54) := by
  rfl

/-- `auditLowerBoundConst α β` is always nonnegative. -/
theorem auditLowerBoundConst_nonneg (α β : ℝ) : 0 ≤ auditLowerBoundConst α β :=
  Real.sqrt_nonneg _

/-- Whenever $\alpha + \beta < 1$ (in particular for all $\alpha, \beta \in (0, 1/2)$), the minimax
constant $c_{\mathrm{audit}}(\alpha, \beta)$ is strictly positive. -/
theorem auditLowerBoundConst_pos {α β : ℝ} (hαβ : α + β < 1) :
    0 < auditLowerBoundConst α β := by
  rw [auditLowerBoundConst_def]
  refine Real.sqrt_pos.mpr (div_pos ?_ (by norm_num))
  refine Real.log_pos ?_
  have hsub : 0 < 1 - α - β := by linarith
  have hsq : 0 < 4 * (1 - α - β) ^ 2 := by positivity
  linarith

/-- **Theorem 1 (Black-box audit lower bound)**: Fix error levels $\alpha, \beta$ with
$\alpha + \beta \le 1$ (in particular any $\alpha, \beta \in (0, 1/2)$), $2 \le \binom{m}{k}$,
and $0 < \varepsilon \le \lfloor \binom{m}{k} / 2 \rfloor / \binom{m}{k}$. If a level-$\alpha$
transcript auditor $A$ on $\Omega_{m,k}^n$ achieves rejection probability at least $1 - \beta$
uniformly over all $P \in \mathcal{P}_\varepsilon$, then
$$n \ge c_{\mathrm{audit}}(\alpha, \beta) \frac{\sqrt{\binom{m}{k}}}{\varepsilon^2}.$$ -/
theorem black_box_audit_lower_bound {m k n : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    {α β ε : ℝ} (hαβ : α + β ≤ 1) (hε0 : 0 < ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (A : TranscriptAuditor m k n) (hlevel : IsLevelAuditor hkm A α)
    (hpower : ∀ P ∈ separatedAltClass hkm ε, 1 - β ≤ rejectionProb A P) :
    auditLowerBoundConst α β * (Real.sqrt (Nat.choose m k : ℝ) / ε ^ 2) ≤ (n : ℝ) := by
  let N := Nat.choose m k
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have h1 := four_mul_sq_le_paninski_second_moment hkm hN ε hε0.le hεM A hαβ hlevel hpower
  have h2 := paninski_second_moment_le_exp n hkm hN ε hε0.le hεM
  have hexp : 1 + 4 * (1 - α - β) ^ 2 ≤ Real.exp (54 * (n : ℝ) ^ 2 * ε ^ 4 / (N : ℝ)) := by
    linarith
  have h1le : 1 ≤ 1 + 4 * (1 - α - β) ^ 2 := by
    linarith [sq_nonneg (1 - α - β)]
  have hlog : Real.log (1 + 4 * (1 - α - β) ^ 2) ≤ 54 * (n : ℝ) ^ 2 * ε ^ 4 / (N : ℝ) := by
    rw [← Real.log_exp (54 * (n : ℝ) ^ 2 * ε ^ 4 / (N : ℝ))]
    exact Real.log_le_log (by linarith) hexp
  have hsq : (Real.log (1 + 4 * (1 - α - β) ^ 2) / 54) * (N : ℝ) ≤ ((n : ℝ) * ε ^ 2) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    have hlog' := (le_div_iff₀ hN_pos).mp hlog
    linarith [show 54 * (n : ℝ) ^ 2 * ε ^ 4 = ((n : ℝ) * ε ^ 2) ^ 2 * 54 by ring]
  have hsqrt : auditLowerBoundConst α β * Real.sqrt (N : ℝ) ≤ (n : ℝ) * ε ^ 2 := by
    rw [auditLowerBoundConst_def, ← Real.sqrt_mul (div_nonneg (Real.log_nonneg h1le)
      (by norm_num))]
    calc Real.sqrt (Real.log (1 + 4 * (1 - α - β) ^ 2) / 54 * (N : ℝ))
        ≤ Real.sqrt (((n : ℝ) * ε ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (n : ℝ) * ε ^ 2 := Real.sqrt_sq (by positivity)
  rwa [mul_div_assoc', div_le_iff₀ hε2_pos]

/-- Uniform-range form of Theorem 1: for every $2 \le \binom{m}{k}$, $\alpha + \beta < 1$, and
$0 < \varepsilon \le 1/3$, we have $c_{\mathrm{audit}}(\alpha, \beta) > 0$ and every
level-$\alpha$ auditor with uniform power $1 - \beta$ over $\mathcal{P}_\varepsilon$ requires
$n \ge c_{\mathrm{audit}}(\alpha, \beta) \sqrt{\binom{m}{k}} / \varepsilon^2$. -/
theorem black_box_audit_lower_bound_of_le_third {m k n : ℕ} (hkm : k ≤ m)
    (hN : 2 ≤ Nat.choose m k) {α β ε : ℝ} (hαβ : α + β < 1) (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (A : TranscriptAuditor m k n) (hlevel : IsLevelAuditor hkm A α)
    (hpower : ∀ P ∈ separatedAltClass hkm ε, 1 - β ≤ rejectionProb A P) :
    0 < auditLowerBoundConst α β ∧
      auditLowerBoundConst α β * (Real.sqrt (Nat.choose m k : ℝ) / ε ^ 2) ≤ (n : ℝ) := by
  have hN_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthird : (1 / 3 : ℝ) ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hN_pos]
    have hnat : Nat.choose m k ≤ 3 * (Nat.choose m k / 2) := by omega
    have hreal : (Nat.choose m k : ℝ) ≤ 3 * ((Nat.choose m k / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  exact ⟨auditLowerBoundConst_pos hαβ,
    black_box_audit_lower_bound hkm hN hαβ.le hε0 (le_trans hε3 hthird) A hlevel hpower⟩

/-- Separation-radius reformulation of Theorem 1 in terms of the arbitrary-alternative radius
$\varepsilon_{\mathrm{arb}}(m, k, n) = (\sqrt{\binom{m}{k}} / n)^{1/2}$: for $n > 0$, any
level-$\alpha$ auditor with uniform power $1 - \beta$ over $\mathcal{P}_\varepsilon$ requires
$\varepsilon \ge \sqrt{c_{\mathrm{audit}}(\alpha, \beta)} \cdot
\varepsilon_{\mathrm{arb}}(m, k, n)$. -/
theorem arbAltRadius_le_of_uniform_audit {m k n : ℕ} (hkm : k ≤ m) (hN : 2 ≤ Nat.choose m k)
    (hn : 0 < n) {α β ε : ℝ} (hαβ : α + β ≤ 1) (hε0 : 0 < ε)
    (hεM : ε ≤ ((Nat.choose m k / 2 : ℕ) : ℝ) / (Nat.choose m k : ℝ))
    (A : TranscriptAuditor m k n) (hlevel : IsLevelAuditor hkm A α)
    (hpower : ∀ P ∈ separatedAltClass hkm ε, 1 - β ≤ rejectionProb A P) :
    Real.sqrt (auditLowerBoundConst α β) * arbAltRadius m k n ≤ ε := by
  have hbound := black_box_audit_lower_bound hkm hN hαβ hε0 hεM A hlevel hpower
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hsq : auditLowerBoundConst α β * arbAltRadius m k n ^ 2 ≤ ε ^ 2 := by
    rw [arbAltRadius_sq, mul_div_assoc', div_le_iff₀ hn_pos]
    have hbound' :
        auditLowerBoundConst α β * Real.sqrt (Nat.choose m k : ℝ) ≤ (n : ℝ) * ε ^ 2 := by
      rwa [mul_div_assoc', div_le_iff₀ hε2_pos] at hbound
    linarith
  calc Real.sqrt (auditLowerBoundConst α β) * arbAltRadius m k n
      = Real.sqrt (auditLowerBoundConst α β * arbAltRadius m k n ^ 2) := by
        rw [Real.sqrt_mul (auditLowerBoundConst_nonneg α β),
          Real.sqrt_sq (arbAltRadius_nonneg m k n)]
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ε := Real.sqrt_sq hε0.le

/-! ### 4. Benchmark lottery sparse-uniformity radii (Section 3, lines 198–204) -/

/-- For the EuroMillions $5/50$ main-number format ($m = 50, k = 5$) at transcript length
$n = 1{,}956$, the constant-one sparse-uniformity radius satisfies
$0.862 < \varepsilon_{\mathrm{arb}}(50, 5, 1956) < 0.864$ ($\approx 0.863$). -/
theorem arbAltRadius_euromillions_1956_bounds :
    (862 / 1000 : ℝ) < arbAltRadius 50 5 1956 ∧ arbAltRadius 50 5 1956 < (864 / 1000 : ℝ) := by
  rw [arbAltRadius_def]
  have hchoose : (Nat.choose 50 5 : ℝ) = 2118760 := by
    exact_mod_cast (by decide : Nat.choose 50 5 = 2118760)
  rw [hchoose]
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num

/-- For the $6/49$ lottery format ($m = 49, k = 6$) at transcript length $n = 2{,}300$, the
constant-one sparse-uniformity radius satisfies
$1.274 < \varepsilon_{\mathrm{arb}}(49, 6, 2300) < 1.276$ ($\approx 1.275 > 1$), exceeding the
maximal total variation distance $1$. -/
theorem arbAltRadius_lotto_6_49_2300_bounds :
    (1274 / 1000 : ℝ) < arbAltRadius 49 6 2300 ∧ arbAltRadius 49 6 2300 < (1276 / 1000 : ℝ) := by
  rw [arbAltRadius_def]
  have hchoose : (Nat.choose 49 6 : ℝ) = 13983816 := by
    exact_mod_cast (by decide : Nat.choose 49 6 = 13983816)
  rw [hchoose]
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num

/-- For the $6/90$ lottery format ($m = 90, k = 6$) at transcript length $n = 1{,}000$, the
constant-one sparse-uniformity radius satisfies
$4.994 < \varepsilon_{\mathrm{arb}}(90, 6, 1000) < 4.996$ ($\approx 4.995 > 1$), far outside the
$[0, 1]$ range of total variation. -/
theorem arbAltRadius_lotto_6_90_1000_bounds :
    (4994 / 1000 : ℝ) < arbAltRadius 90 6 1000 ∧ arbAltRadius 90 6 1000 < (4996 / 1000 : ℝ) := by
  rw [arbAltRadius_def]
  have hchoose : (Nat.choose 90 6 : ℝ) = 622614630 := by
    exact_mod_cast (by decide : Nat.choose 90 6 = 622614630)
  rw [hchoose]
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num

end Papers.arxiv_2606_22034
