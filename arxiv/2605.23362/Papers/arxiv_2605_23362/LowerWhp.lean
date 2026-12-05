module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23362.BetaPerturbation
public import Papers.arxiv_2605_23362.KnownUpper

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.MeanInequalities

/-!
# High-Probability Minimax Lower Bound (Theorem 5.1 & Appendix C)

Formalizes Section 5.1 (`005Lower.tex`) and Appendix C (`903Proof-Lower-whp.tex`) of
`arXiv:2605.23362v1` under standard Lean axioms:

1. **Optimal hard instance**: `infimum_hard_lt_two` (`1 ≤ p < 2`) and
   `infimum_hard_ge_two` (`2 ≤ p`).
2. **Error-probability optimization**:
   `binaryKLDiv_ge_mul_log_inv_sub_log_two` and `infimum_p_lower_bound`.
3. **High-probability local minimax lower bound**:
   `lower_bound_whp` (with explicit universal constants `whpLowerConst1 = whpLowerConst2 = 365`)
   and `lower_bound_whp_exists`.

## Source correspondence

- `005Lower.tex`: Theorem 5.1.
- `903Proof-Lower-whp.tex`: Lemma C.2, Eqn. (3), and Appendix C.3.

## Proof repair (boundary and midpoint overlap)

In `903Proof-Lower-whp.tex`, Case I compares `s⋆` and `s` at `‖s - s⋆‖_p = 2 ε_p` using closed
`ε_p`-balls (intersecting at `(s + s⋆) / 2`), and Case II compares `s⋆ + 2 ε_p e_k` whose `ℓ_∞`
separation is `2 ε_p` rather than `> 2 ε_p`. We repair the proof without weakening Theorem 5.1 by
testing midpoint-disjoint symmetric pairs `s ± Δ` of norm `(3 / 2) * ε_p ≤ 2 * ε_p` (dense from
`infimum_hard_lt_two` for `1 ≤ p < 2`, and 1-sparse `± (3 / 2) ε_p e_k` per coordinate for
`2 ≤ p`), whose closed `ε_p`-balls are disjoint for every `p ∈ [1, ∞]`.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Lemma C.2: Optimal hard instance -/

private lemma norm_toLp_piSingle {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin K) (a : ℝ) :
    ‖WithLp.toLp p (Pi.single k a : Fin K → ℝ)‖ = |a| := by
  rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs]

private lemma real_rpow_sum_le_sum_rpow {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    (∑ i ∈ S, f i) ^ s ≤ ∑ i ∈ S, (f i) ^ s := by
  rcases (Finset.sum_nonneg hf).eq_or_lt with h0 | hpos
  · have hzero : ∀ i ∈ S, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp h0.symm
    rw [← h0, Real.zero_rpow hs₀.ne']
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hs₀.ne']).ge
  · let T : ℝ := ∑ i ∈ S, f i
    have hsum_le : 1 ≤ ∑ i ∈ S, (f i / T) ^ s := by
      calc (1 : ℝ) = ∑ i ∈ S, f i / T := by rw [← Finset.sum_div, div_self hpos.ne']
        _ ≤ ∑ i ∈ S, (f i / T) ^ s := Finset.sum_le_sum fun i hi ↦ by
            have hle : f i / T ≤ 1 := (div_le_one hpos).mpr (Finset.single_le_sum hf hi)
            rcases (div_nonneg (hf i hi) hpos.le).eq_or_lt with hz | hgt
            · rw [← hz, Real.zero_rpow hs₀.ne']
            · exact (Real.rpow_one _).symm.trans_le
                (Real.rpow_le_rpow_of_exponent_ge hgt hle hs₁)
    refine (one_le_div (Real.rpow_pos_of_pos hpos s)).mp (hsum_le.trans_eq ?_)
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Real.div_rpow (hf i hi) hpos.le]

/-- **Lemma C.2, Case I (`\label{lem:infimum-hard}`, `1 ≤ p < 2`)**: Hölder lower bound and dense
explicit optimizer on the `ℓ_p`-sphere of radius `2 * ε`. -/
theorem infimum_hard_lt_two {K : ℕ} [NeZero K] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (s₀ : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let V₀ : ℝ := (4 * ε ^ 2) /
      (∑ k : Fin K, (w k) ^ (-(p.toReal / (2 - p.toReal)))) ^ ((2 - p.toReal) / p.toReal);
    let Δ : Fin K → ℝ := fun k ↦
      2 * ε * (w k) ^ (-(1 / (2 - p.toReal))) /
        (∑ k' : Fin K, (w k') ^ (-(p.toReal / (2 - p.toReal)))) ^ (1 / p.toReal);
    (∀ s : Fin K → ℝ, 2 * ε ≤ ‖WithLp.toLp p (s - s₀)‖ →
      V₀ ≤ ∑ k : Fin K, w k * (s k - s₀ k) ^ 2) ∧
    (‖WithLp.toLp p Δ‖ = 2 * ε ∧ (∀ k, 0 ≤ Δ k) ∧ ∑ k : Fin K, w k * (Δ k) ^ 2 = V₀) := by
  have hp_top : p ≠ ⊤ := ne_of_lt (hp2.trans_le le_top)
  let r : ℝ := p.toReal
  have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hp_top hp1
  have hr2 : r < 2 := by simpa [r] using ENNReal.toReal_strict_mono (by simp) hp2
  have hr_pos : 0 < r := by linarith
  have h2r_pos : 0 < 2 - r := sub_pos.mpr hr2
  let S : ℝ := ∑ k : Fin K, (w k) ^ (-(r / (2 - r)))
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hw k) _) Finset.univ_nonempty
  dsimp only
  refine ⟨fun s hs ↦ ?_, ?_, fun k ↦ div_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (hw k).le _)) (Real.rpow_nonneg hS_pos.le _), ?_⟩
  · let α : ℝ := 2 / r
    let β : ℝ := 2 / (2 - r)
    have hconj : α.HolderConjugate β :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_div hr_pos).mpr hr2, by dsimp [α, β]; field_simp; ring⟩
    let f : Fin K → ℝ := fun k ↦ (w k * (s k - s₀ k) ^ 2) ^ (r / 2)
    let g : Fin K → ℝ := fun k ↦ (w k) ^ (-(r / 2))
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := g) hconj
      (fun k _ ↦ Real.rpow_nonneg (mul_nonneg (hw k).le (sq_nonneg _)) _)
      (fun k _ ↦ Real.rpow_nonneg (hw k).le _)
    have hfg : ∀ k, f k * g k = |s k - s₀ k| ^ r := fun k ↦ by
      dsimp [f, g]
      rw [Real.mul_rpow (hw k).le (sq_nonneg _), mul_assoc, mul_comm ((_ ^ 2) ^ _), ← mul_assoc,
        ← Real.rpow_add (hw k), add_neg_cancel, Real.rpow_zero, one_mul, ← sq_abs,
        ← Real.rpow_natCast |s k - s₀ k| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    have hfα : ∀ k, (f k) ^ α = w k * (s k - s₀ k) ^ 2 := fun k ↦ by
      dsimp [f, α]
      rw [← Real.rpow_mul (mul_nonneg (hw k).le (sq_nonneg _)),
        show r / 2 * (2 / r) = 1 by field_simp, Real.rpow_one]
    have hgβ : ∀ k, (g k) ^ β = (w k) ^ (-(r / (2 - r))) := fun k ↦ by
      dsimp [g, β]; rw [← Real.rpow_mul (hw k).le]; congr 1; ring
    simp_rw [hfg, hfα, hgβ] at hhold
    have hnorm_sq : 4 * ε ^ 2 ≤ (∑ k : Fin K, |s k - s₀ k| ^ r) ^ (2 / r) := by
      have h1 : 2 * ε ≤ (∑ k : Fin K, |s k - s₀ k| ^ r) ^ (1 / r) := by
        simpa [PiLp.norm_eq_sum hr_pos, Real.norm_eq_abs, r] using hs
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.rpow_natCast ((∑ k : Fin K, _) ^ (1 / r)) 2,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        show 1 / r * ((2 : ℕ) : ℝ) = 2 / r by push_cast; ring] at h2
      linarith [show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
    have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hhold (show 0 ≤ 2 / r by positivity)
    rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hw _).le (sq_nonneg _)) _) (Real.rpow_nonneg hS_pos.le _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw _).le (sq_nonneg _)),
      ← Real.rpow_mul hS_pos.le, show 1 / α * (2 / r) = 1 by dsimp [α]; field_simp,
      show 1 / β * (2 / r) = (2 - r) / r by dsimp [β]; field_simp, Real.rpow_one] at hrpow
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)).mpr (hnorm_sq.trans hrpow)
  · rw [PiLp.norm_eq_sum hr_pos]
    change (∑ k : Fin K, ‖2 * ε * (w k) ^ (-(1 / (2 - r))) / S ^ (1 / r)‖ ^ r) ^ (1 / r) = 2 * ε
    have hterm : ∀ k : Fin K, ‖2 * ε * (w k) ^ (-(1 / (2 - r))) / S ^ (1 / r)‖ ^ r =
        (2 * ε) ^ r * (w k) ^ (-(r / (2 - r))) / S := fun k ↦ by
      have hnn : 0 ≤ 2 * ε * (w k) ^ (-(1 / (2 - r))) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (hw k).le _)
      rw [Real.norm_of_nonneg (div_nonneg hnn (Real.rpow_nonneg hS_pos.le _)),
        Real.div_rpow hnn (Real.rpow_nonneg hS_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (hw k).le _),
        ← Real.rpow_mul (hw k).le, ← Real.rpow_mul hS_pos.le,
        show -(1 / (2 - r)) * r = -(r / (2 - r)) by ring,
        show 1 / r * r = 1 by field_simp, Real.rpow_one]
    simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
    change ((2 * ε) ^ r * S / S) ^ (1 / r) = 2 * ε
    rw [mul_div_cancel_right₀ _ hS_pos.ne', ← Real.rpow_mul (by positivity),
      show r * (1 / r) = 1 by field_simp, Real.rpow_one]
  · change ∑ k : Fin K, w k * (2 * ε * (w k) ^ (-(1 / (2 - r))) / S ^ (1 / r)) ^ 2 =
      4 * ε ^ 2 / S ^ ((2 - r) / r)
    have hterm : ∀ k : Fin K, w k * (2 * ε * (w k) ^ (-(1 / (2 - r))) / S ^ (1 / r)) ^ 2 =
        (4 * ε ^ 2 / S ^ (2 / r)) * (w k) ^ (-(r / (2 - r))) := fun k ↦ by
      rw [div_pow, mul_pow, ← Real.rpow_natCast ((w k) ^ _) 2,
        ← Real.rpow_mul (hw k).le, ← Real.rpow_natCast (S ^ _) 2, ← Real.rpow_mul hS_pos.le]
      have hw_exp : w k * (w k) ^ (-(1 / (2 - r)) * ((2 : ℕ) : ℝ)) =
          (w k) ^ (-(r / (2 - r))) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (w k)]
        rw [← Real.rpow_add (hw k)]; congr 1; push_cast; field_simp; ring
      rw [show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring,
        show 1 / r * ((2 : ℕ) : ℝ) = 2 / r by push_cast; ring,
        mul_div_assoc', mul_left_comm, hw_exp]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (4 * ε ^ 2 / S ^ (2 / r)) * S = 4 * ε ^ 2 / S ^ ((2 - r) / r)
    rw [div_mul_eq_mul_div, div_eq_div_iff (Real.rpow_pos_of_pos hS_pos _).ne'
      (Real.rpow_pos_of_pos hS_pos _).ne', mul_assoc (4 * ε ^ 2)]
    congr 1
    calc S * S ^ ((2 - r) / r) = S ^ (1 : ℝ) * S ^ ((2 - r) / r) := by rw [Real.rpow_one]
      _ = S ^ (2 / r) := by rw [← Real.rpow_add hS_pos]; congr 1; field_simp; ring

/-- **Lemma C.2, Case II (`\label{lem:infimum-hard}`, `2 ≤ p ≤ ∞`)**: `ℓ_2`-domination lower bound
and 1-sparse explicit optimizer on the `ℓ_p`-sphere of radius `2 * ε`. -/
theorem infimum_hard_ge_two {K : ℕ} [NeZero K] {p : ℝ≥0∞} (hp : 2 ≤ p)
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (s₀ : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∀ s : Fin K → ℝ, 2 * ε ≤ ‖WithLp.toLp p (s - s₀)‖ →
      4 * ε ^ 2 * Finset.univ.inf' Finset.univ_nonempty w ≤
        ∑ k : Fin K, w k * (s k - s₀ k) ^ 2) ∧
    (∃ k₀ : Fin K, w k₀ = Finset.univ.inf' Finset.univ_nonempty w ∧
      let Δ : Fin K → ℝ := Pi.single k₀ (2 * ε);
      ‖WithLp.toLp p Δ‖ = 2 * ε ∧ ∑ k : Fin K, w k * (Δ k) ^ 2 = 4 * ε ^ 2 * w k₀) := by
  have _ : Fact (1 ≤ p) := ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp⟩
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · let m : ℝ := Finset.univ.inf' Finset.univ_nonempty w
    have h_l2 : 4 * ε ^ 2 ≤ ∑ k : Fin K, (s k - s₀ k) ^ 2 := by
      have hsq : 4 * ε ^ 2 ≤ ‖WithLp.toLp p (s - s₀)‖ ^ 2 := by
        linarith [pow_le_pow_left₀ (by positivity) hs 2]
      refine hsq.trans ?_
      by_cases htop : p = ⊤
      · subst htop
        rw [PiLp.norm_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]
        obtain ⟨k₀, _, hk₀⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin K ↦ ‖(s - s₀) k‖)
        rw [hk₀, Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
      · have hr2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
        have hr_pos : 0 < p.toReal := by linarith
        rw [PiLp.norm_eq_sum hr_pos, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          show 1 / p.toReal * ((2 : ℕ) : ℝ) = 2 / p.toReal by push_cast; ring]
        refine (real_rpow_sum_le_sum_rpow Finset.univ (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (by positivity) ((div_le_one hr_pos).mpr hr2)).trans_eq ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, ← Real.rpow_mul (abs_nonneg _),
          show p.toReal * (2 / p.toReal) = ((2 : ℕ) : ℝ) by push_cast; field_simp,
          Real.rpow_natCast, sq_abs]
        rfl
    calc 4 * ε ^ 2 * m ≤ (∑ k : Fin K, (s k - s₀ k) ^ 2) * m :=
          mul_le_mul_of_nonneg_right h_l2 (Finset.le_inf' _ _ fun k _ ↦ (hw k).le)
      _ = ∑ k : Fin K, m * (s k - s₀ k) ^ 2 := by rw [Finset.sum_mul]; simp_rw [mul_comm]
      _ ≤ ∑ k : Fin K, w k * (s k - s₀ k) ^ 2 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ k)) (sq_nonneg _)
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    refine ⟨k₀, hk₀.symm, ?_, ?_⟩
    · rw [norm_toLp_piSingle, abs_of_pos (by positivity)]
    · rw [Finset.sum_eq_single k₀]
      · simp; ring
      · intro k _ hk; simp [hk]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk

/-! ### 2. Binary KL lower bound and Eqn. (3) -/

private lemma neg_log_two_le_mul_log_add {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    -Real.log 2 ≤ u * Real.log u + (1 - u) * Real.log (1 - u) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases hu.1.eq_or_lt with rfl | hu0; · simp [hlog2]
  rcases hu.2.eq_or_lt with rfl | hu1; · simp [hlog2]
  have h1u0 : 0 < 1 - u := sub_pos.mpr hu1
  have hb1 : u * Real.log (1 / (2 * u)) ≤ 1 / 2 - u :=
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hu0.le).trans_eq
      (by field_simp [hu0.ne'])
  have hb2 : (1 - u) * Real.log (1 / (2 * (1 - u))) ≤ 1 / 2 - (1 - u) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) h1u0.le).trans_eq
      (by field_simp [h1u0.ne'])
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hu0.ne'] at hb1
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1u0.ne'] at hb2
  linarith

private lemma two_le_log_inv_of_le_exp_neg_two {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) :
    2 ≤ Real.log (1 / δ) := by
  have hle : Real.exp 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ.1, ← le_div_iff₀' (Real.exp_pos 2), one_div, ← Real.exp_neg]
    exact hδ.2
  simpa using Real.log_le_log (Real.exp_pos 2) hle

/-- **Binary KL lower bound (`903Proof-Lower-whp.tex:294`)**: for `u ∈ [0, 1]` and `δ ∈ (0, 1)`,
`(1 - u) * log (1 / δ) - log 2 ≤ binaryKLDiv u (1 - δ)`. -/
theorem binaryKLDiv_ge_mul_log_inv_sub_log_two {u δ : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    (1 - u) * Real.log (1 / δ) - Real.log 2 ≤ binaryKLDiv u (1 - δ) := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hlog1δ : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1δ_pos.le (by linarith [hδ.1])
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [binaryKLDiv_def, sub_sub_cancel]
  rcases hu.1.eq_or_lt with rfl | hu0; · simp; linarith
  rcases hu.2.eq_or_lt with rfl | hu1
  · simp only [sub_self, zero_div, Real.log_zero, mul_zero, add_zero, one_mul, zero_mul, zero_sub]
    have hdiv : 1 ≤ 1 / (1 - δ) := (one_le_div h1δ_pos).mpr (by linarith [hδ.1])
    linarith [Real.log_nonneg hdiv]
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  rw [Real.log_div hu0.ne' h1δ_pos.ne', Real.log_div h1u_pos.ne' hδ.1.ne',
    show Real.log (1 - u) - Real.log δ = Real.log (1 - u) + Real.log (1 / δ) by
      rw [one_div, Real.log_inv]; ring]
  have hneg : 0 ≤ -u * Real.log (1 - δ) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [hu.1]) hlog1δ
  linarith [neg_log_two_le_mul_log_add hu]

/-- **Eqn. (3) lower bound (`\label{eqn:infimum-p}`, `903Proof-Lower-whp.tex:179-180, 292-304`)**:
for nonnegative weights `g`, error rate `δ ∈ (0, e⁻²]`, and `∑ k, p k ≤ δ`,
`(1 / 2 - e⁻²) * (∑ k, g k) * log (1 / δ) ≤ ∑ k, g k * binaryKLDiv (p k) (1 - δ)`. -/
theorem infimum_p_lower_bound {K : ℕ} {g p : Fin K → ℝ} {δ : ℝ}
    (hg : ∀ k, 0 ≤ g k) (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2)))
    (hp_mem : ∀ k, p k ∈ Icc (0 : ℝ) 1) (hp_sum : ∑ k : Fin K, p k ≤ δ) :
    (1 / 2 - Real.exp (-2)) * (∑ k : Fin K, g k) * Real.log (1 / δ) ≤
      ∑ k : Fin K, g k * binaryKLDiv (p k) (1 - δ) := by
  let G : ℝ := ∑ k : Fin K, g k
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun k _ ↦ hg k
  have hδ_Ioo : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := two_le_log_inv_of_le_exp_neg_two hδ
  have hlog2_le : Real.log 2 ≤ (1 / 2) * Real.log (1 / δ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hstep1 : ∑ k : Fin K, g k * ((1 - p k) * Real.log (1 / δ) - Real.log 2) ≤
      ∑ k : Fin K, g k * binaryKLDiv (p k) (1 - δ) := Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (binaryKLDiv_ge_mul_log_inv_sub_log_two (hp_mem k) hδ_Ioo) (hg k)
  have hid : ∑ k : Fin K, g k * ((1 - p k) * Real.log (1 / δ) - Real.log 2) =
      (G - ∑ k : Fin K, g k * p k) * Real.log (1 / δ) - G * Real.log 2 := by
    trans ∑ k : Fin K, (g k * Real.log (1 / δ) - g k * p k * Real.log (1 / δ) - g k * Real.log 2)
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp [G]; ring
  have hcross : ∑ k : Fin K, g k * p k ≤ G * δ :=
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hg j) (Finset.mem_univ k)) (hp_mem k).1).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hp_sum hG_nn)
  have hsub : (1 - Real.exp (-2)) * Real.log (1 / δ) ≤ (1 - δ) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (by linarith [hδ.2]) (by linarith)
  calc (1 / 2 - Real.exp (-2)) * G * Real.log (1 / δ)
      = G * ((1 / 2 - Real.exp (-2)) * Real.log (1 / δ)) := by ring
    _ ≤ G * ((1 - δ) * Real.log (1 / δ) - Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hG_nn
    _ = (G - G * δ) * Real.log (1 / δ) - G * Real.log 2 := by ring
    _ ≤ (G - ∑ k : Fin K, g k * p k) * Real.log (1 / δ) - G * Real.log 2 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hcross G) (by linarith)) _
    _ ≤ ∑ k : Fin K, g k * binaryKLDiv (p k) (1 - δ) := hid ▸ hstep1

/-! ### 3. Theorem 5.1: High-probability minimax lower bound -/

/-- Explicit universal constant `C₁ = 365 > 0` in `lower_bound_whp` for `1 ≤ p < 2`. -/
def whpLowerConst1 : ℝ := 365
lemma whpLowerConst1_def : whpLowerConst1 = 365 := by rfl
lemma whpLowerConst1_pos : 0 < whpLowerConst1 := by norm_num [whpLowerConst1]

/-- Explicit universal constant `C₂ = 365 > 0` in `lower_bound_whp` for `2 ≤ p ≤ ∞`. -/
def whpLowerConst2 : ℝ := 365
lemma whpLowerConst2_def : whpLowerConst2 = 365 := by rfl
lemma whpLowerConst2_pos : 0 < whpLowerConst2 := by norm_num [whpLowerConst2]

private lemma binaryKLDiv_antitone_left {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₂b : a₂ ≤ b) (hb : b < 1) : binaryKLDiv a₂ b ≤ binaryKLDiv a₁ b := by
  rcases ha₁₂.eq_or_lt with rfl | hlt; · exact le_rfl
  have ha₂_pos : 0 < a₂ := ha₁.trans_lt hlt
  have ha₂_lt1 : a₂ < 1 := ha₂b.trans_lt hb
  have hb_pos : 0 < b := ha₂_pos.trans_le ha₂b
  have h1a₂_pos : 0 < 1 - a₂ := sub_pos.mpr ha₂_lt1
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb
  have hdiv1 : a₁ * Real.log (a₁ / b) = a₁ * Real.log (a₁ / a₂) + a₁ * Real.log (a₂ / b) := by
    rcases ha₁.eq_or_lt with rfl | ha₁_pos; · simp
    rw [← mul_add, ← Real.log_mul (div_pos ha₁_pos ha₂_pos).ne' (div_pos ha₂_pos hb_pos).ne',
      div_mul_div_cancel₀ ha₂_pos.ne']
  have hdiv2 : (1 - a₁) * Real.log ((1 - a₁) / (1 - b)) =
      (1 - a₁) * Real.log ((1 - a₁) / (1 - a₂)) + (1 - a₁) * Real.log ((1 - a₂) / (1 - b)) := by
    have h1a₁_pos : 0 < 1 - a₁ := by linarith
    rw [← mul_add, ← Real.log_mul (div_pos h1a₁_pos h1a₂_pos).ne'
      (div_pos h1a₂_pos h1b_pos).ne', div_mul_div_cancel₀ h1a₂_pos.ne']
  have hid : binaryKLDiv a₁ b - binaryKLDiv a₂ b =
      binaryKLDiv a₁ a₂ + (a₂ - a₁) * (Real.log ((1 - a₂) / (1 - b)) - Real.log (a₂ / b)) := by
    simp only [binaryKLDiv_def, hdiv1, hdiv2]; ring
  have hkl_nn := binaryKLDiv_nonneg ⟨ha₁, hlt.le.trans ha₂_lt1.le⟩ ⟨ha₂_pos, ha₂_lt1⟩
  have hlog1 : Real.log (a₂ / b) ≤ 0 :=
    Real.log_nonpos (div_nonneg ha₂_pos.le hb_pos.le) ((div_le_one hb_pos).mpr ha₂b)
  have hlog2 : 0 ≤ Real.log ((1 - a₂) / (1 - b)) :=
    Real.log_nonneg ((one_le_div h1b_pos).mpr (by linarith))
  linarith [add_nonneg hkl_nn
    (mul_nonneg (sub_nonneg.mpr ha₁₂) (sub_nonneg.mpr (hlog1.trans hlog2)))]

private lemma binaryKLDiv_mono_right {c b₁ b₂ : ℝ} (hc : 0 ≤ c) (hcb₁ : c ≤ b₁) (hb₁ : 0 < b₁)
    (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ < 1) : binaryKLDiv c b₁ ≤ binaryKLDiv c b₂ := by
  have hb₂_pos : 0 < b₂ := hb₁.trans_le hb₁₂
  have h1b₁_pos : 0 < 1 - b₁ := sub_pos.mpr (hb₁₂.trans_lt hb₂)
  have h1b₂_pos : 0 < 1 - b₂ := sub_pos.mpr hb₂
  have h1c_nn : 0 ≤ 1 - c := by linarith
  have hdiff1 : c * Real.log (c / b₂) - c * Real.log (c / b₁) = c * Real.log (b₁ / b₂) := by
    rcases hc.eq_or_lt with rfl | hc_pos; · simp
    rw [Real.log_div hc_pos.ne' hb₂_pos.ne', Real.log_div hc_pos.ne' hb₁.ne',
      Real.log_div hb₁.ne' hb₂_pos.ne']; ring
  have hdiff2 : (1 - c) * Real.log ((1 - c) / (1 - b₂)) -
      (1 - c) * Real.log ((1 - c) / (1 - b₁)) = (1 - c) * Real.log ((1 - b₁) / (1 - b₂)) := by
    rcases h1c_nn.eq_or_lt with h1c0 | h1c_pos; · simp [← h1c0]
    rw [Real.log_div h1c_pos.ne' h1b₂_pos.ne', Real.log_div h1c_pos.ne' h1b₁_pos.ne',
      Real.log_div h1b₁_pos.ne' h1b₂_pos.ne']; ring
  have hlog_ge1 : 1 - b₂ / b₁ ≤ Real.log (b₁ / b₂) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb₂_pos hb₁)
    rw [Real.log_div hb₂_pos.ne' hb₁.ne'] at h; rw [Real.log_div hb₁.ne' hb₂_pos.ne']; linarith
  have hlog_ge2 : 1 - (1 - b₂) / (1 - b₁) ≤ Real.log ((1 - b₁) / (1 - b₂)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h1b₂_pos h1b₁_pos)
    rw [Real.log_div h1b₂_pos.ne' h1b₁_pos.ne'] at h
    rw [Real.log_div h1b₁_pos.ne' h1b₂_pos.ne']; linarith
  have hlin : c * (1 - b₂ / b₁) + (1 - c) * (1 - (1 - b₂) / (1 - b₁)) =
      (b₂ - b₁) * (b₁ - c) / (b₁ * (1 - b₁)) := by field_simp [hb₁.ne', h1b₁_pos.ne']; ring
  have hrhs_nn : 0 ≤ (b₂ - b₁) * (b₁ - c) / (b₁ * (1 - b₁)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hb₁₂) (sub_nonneg.mpr hcb₁)) (mul_pos hb₁ h1b₁_pos).le
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hlog_ge1 hc)
    (mul_le_mul_of_nonneg_left hlog_ge2 h1c_nn)
  simp only [binaryKLDiv_def]; linarith

private lemma exp_neg_two_lt_half : Real.exp (-2) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

private lemma log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  have hexp : (8 / 3 : ℝ) ≤ Real.exp 1 :=
    (show (8 / 3 : ℝ) = ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) by
      simp [Finset.sum_range_succ]; norm_num) ▸ Real.sum_le_exp_of_nonneg zero_le_one 4
  have hpow : (2 : ℝ) ^ 4 < Real.exp 3 := by
    calc (2 : ℝ) ^ 4 < (8 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith

private lemma binaryKLDiv_half_one_sub_le_event {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {E : Set Ω}
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) (hkl : klDiv P₁ P₂ ≠ ⊤)
    (hE : MeasurableSet E) (hP₁ : P₁.real E ≤ 1 / 2) (hP₂ : 1 - δ ≤ P₂.real E) :
    binaryKLDiv (1 / 2) (1 - δ) ≤ (klDiv P₁ P₂).toReal := by
  have hδ_half : δ < 1 / 2 := hδ.2.trans_lt exp_neg_two_lt_half
  have hP₂_lt1 : P₂.real E < 1 := by
    by_contra hge
    have hP₂_compl : P₂ Eᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top P₂ Eᶜ)).mp (by
      rw [probReal_compl_eq_one_sub hE, le_antisymm measureReal_le_one (not_lt.mp hge), sub_self])
    have hP₁_compl : P₁ Eᶜ = 0 := (klDiv_ne_top_iff.mp hkl).1 hP₂_compl
    have hP₁_eq1 : P₁.real E = 1 := by
      have hmr : P₁.real Eᶜ = 0 := by simp [measureReal_def, hP₁_compl]
      linarith [probReal_compl_eq_one_sub (μ := P₁) hE]
    linarith
  exact (binaryKLDiv_mono_right (by norm_num) (by linarith) (by linarith) hP₂ hP₂_lt1).trans
    ((binaryKLDiv_antitone_left measureReal_nonneg hP₁ (by linarith) hP₂_lt1).trans
      (binaryKLDiv_event_le_toReal_klDiv hE ⟨by linarith, hP₂_lt1⟩ hkl))

private lemma binaryKLDiv_one_sub_le_log_inv {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) :
    binaryKLDiv (1 - δ) δ ≤ Real.log (1 / δ) := by
  have hδ_half : δ < 1 / 2 := hδ.2.trans_lt exp_neg_two_lt_half
  have hlog : Real.log ((1 - δ) / δ) ≤ Real.log (1 / δ) := Real.log_le_log
    (div_pos (by linarith) hδ.1) (div_le_div_of_nonneg_right (by linarith [hδ.1]) hδ.1.le)
  rw [binaryKLDiv_def, sub_sub_cancel, show δ / (1 - δ) = ((1 - δ) / δ)⁻¹ by rw [inv_div],
    Real.log_inv, show (1 - δ) * Real.log ((1 - δ) / δ) + δ * (-Real.log ((1 - δ) / δ)) =
      (1 - 2 * δ) * Real.log ((1 - δ) / δ) by ring]
  exact (mul_le_mul (by linarith [hδ.1]) hlog
    (Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith))) zero_le_one).trans_eq (one_mul _)

private lemma log_inv_le_eight_mul_binaryKLDiv_half {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) :
    Real.log (1 / δ) ≤ 8 * binaryKLDiv (1 / 2) (1 - δ) := by
  have hδ_Ioo : δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hδ.1, hδ.2.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  have hlb := binaryKLDiv_ge_mul_log_inv_sub_log_two
    (u := 1 / 2) (by constructor <;> norm_num) hδ_Ioo
  linarith [two_le_log_inv_of_le_exp_neg_two hδ, log_two_lt_three_quarters]

private lemma measurableSet_ball {K J T : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (s' : Fin K → ℝ)
    (ε_p : ℝ) :
    MeasurableSet {ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - s')‖ ≤ ε_p} := by
  have hcont : Continuous (fun v : Fin K → ℝ ↦ ‖WithLp.toLp p (v - s')‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp p _).comp (continuous_id.sub continuous_const))
  exact measurableSet_le (hcont.measurable.comp measurable_snd) measurable_const

private lemma disjoint_ball_pm {K J T : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {s Δ : Fin K → ℝ}
    {ε_p : ℝ} (hε : 0 < ε_p) (hnorm : ‖WithLp.toLp p Δ‖ = (3 / 2) * ε_p) :
    Disjoint
      {ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - (s + Δ))‖ ≤ ε_p}
      {ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - (s - Δ))‖ ≤ ε_p} := by
  refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
  simp only [Set.mem_ofPred_eq] at h1 h2
  have hdiff : WithLp.toLp p ((2 : ℝ) • Δ) =
      WithLp.toLp p (ω.2 - (s - Δ)) - WithLp.toLp p (ω.2 - (s + Δ)) := by ext k; simp; ring
  have htri := norm_sub_le (WithLp.toLp p (ω.2 - (s - Δ))) (WithLp.toLp p (ω.2 - (s + Δ)))
  rw [← hdiff, show WithLp.toLp p ((2 : ℝ) • Δ) = (2 : ℝ) • WithLp.toLp p Δ from rfl,
    norm_smul, Real.norm_of_nonneg (by norm_num), hnorm] at htri
  linarith

private lemma klDiv_pair_bound {K J T : ℕ} [NeZero K] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R B δ ε_p : ℝ} {s Δ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {alg : SequentialAlgorithm K J T}
    (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) (hs : ∀ k, s k ∈ Ioo 0 R)
    (hσ_pos : ∀ k j, 0 < σ k j) (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s k) ^ 2 / 2)
    (hε_pos : 0 < ε_p)
    (hε_le : ε_p ≤ (Finset.univ.inf' Finset.univ_nonempty (betaRadius R s)) / 8)
    (hΔ_norm : ‖WithLp.toLp p Δ‖ = (3 / 2) * ε_p)
    (halg : ∀ s' : Fin K → ℝ, ‖WithLp.toLp p (s' - s)‖ ≤ 2 * ε_p →
      IsBoundedBudgetEfficient R alg s' σ c p B δ ε_p) :
    binaryKLDiv (1 / 2) (1 - δ) ≤ (71485 / 3528) * ∑ k : Fin K,
      (∑ j : Fin J, (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg (betaPerturbEnv R s σ 0))) /
        (σ k j) ^ 2) * (Δ k) ^ 2 := by
  let ν₀ := betaPerturbEnv R s σ 0
  let P₀ := runMeasure alg ν₀
  have _ := (isBoundedScoreEnv_betaPerturbEnv_zero hs hσ_pos hσ_le).isProbabilityMeasure
  let E_pos : Set (Hist K J T × (Fin K → ℝ)) := {ω | ‖WithLp.toLp p (ω.2 - (s + Δ))‖ ≤ ε_p}
  let E_neg : Set (Hist K J T × (Fin K → ℝ)) := {ω | ‖WithLp.toLp p (ω.2 - (s - Δ))‖ ≤ ε_p}
  have hsum_le : P₀.real E_pos + P₀.real E_neg ≤ 1 := by
    rw [← measureReal_union (disjoint_ball_pm p hε_pos hΔ_norm) (measurableSet_ball p (s - Δ) ε_p)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have habs : ∀ k, |Δ k| ≤ betaRadius R s k / 4 := fun k ↦ by
    have hr : 0 < betaRadius R s k := betaRadius_pos_iff.mpr (hs k)
    have hk_coord : |Δ k| ≤ (3 / 2) * ε_p :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (WithLp.toLp p Δ) k)).trans hΔ_norm.le
    have hε_k : ε_p ≤ betaRadius R s k / 8 :=
      hε_le.trans (div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (by norm_num))
    linarith
  have hchoice : ∃ Δ' : Fin K → ℝ,
      (∀ k, |Δ' k| ≤ betaRadius R s k / 4) ∧ (∀ k, (Δ' k) ^ 2 = (Δ k) ^ 2) ∧
      ‖WithLp.toLp p ((s + Δ') - s)‖ ≤ 2 * ε_p ∧
      P₀.real {ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - (s + Δ'))‖ ≤ ε_p} ≤ 1 / 2 := by
    by_cases hp : P₀.real E_pos ≤ 1 / 2
    · exact ⟨Δ, habs, fun _ ↦ rfl, by rw [add_sub_cancel_left, hΔ_norm]; linarith, hp⟩
    · refine ⟨-Δ, fun k ↦ by simpa using habs k, fun k ↦ by simp, ?_, ?_⟩
      · rw [add_sub_cancel_left, show ‖WithLp.toLp p (-Δ)‖ = ‖WithLp.toLp p Δ‖ from
          norm_neg (WithLp.toLp p Δ), hΔ_norm]; linarith
      · rw [← sub_eq_add_neg]; exact (by linarith : P₀.real E_neg ≤ 1 / 2)
  rcases hchoice with ⟨Δ', hΔ'_4, hΔ'_sq, hΔ'_ball, hP₀_le⟩
  have hΔ'_2 : ∀ k, |Δ' k| ≤ betaRadius R s k / 2 := fun k ↦ by
    have hr : 0 < betaRadius R s k := betaRadius_pos_iff.mpr (hs k); linarith [hΔ'_4 k]
  let ν' := betaPerturbEnv R s σ Δ'
  have hν' := isBoundedScoreEnv_betaPerturbEnv hs hσ_pos hσ_le hΔ'_2
  have _ := hν'.isProbabilityMeasure
  have hP'_ge : 1 - δ ≤
      (runMeasure alg ν').real {ω | ‖WithLp.toLp p (ω.2 - (s + Δ'))‖ ≤ ε_p} :=
    (isEnvBudgetEfficient_iff.mp
      (isBoundedBudgetEfficient_iff.mp (halg (s + Δ') hΔ'_ball) ν' hν')).1
  have hkl_coord : ∀ k j, klDiv (ν₀ k j) (ν' k j) ≠ ⊤ := fun k j ↦
    klDiv_betaPerturbEnv_zero_left_ne_top (hs k) (hσ_pos k j) (hσ_le k j) (hΔ'_2 k)
  have hkl_le := binaryKLDiv_half_one_sub_le_event hδ (klDiv_runMeasure_ne_top alg hkl_coord)
    (measurableSet_ball p (s + Δ') ε_p) hP₀_le hP'_ge
  have hrun_le := toReal_klDiv_runMeasure_le_of_coord_le alg (σ := σ) (Δ := Δ')
    (C := 71485 / 3528) hkl_coord fun k j ↦
      (le_max_left _ _).trans (max_toReal_klDiv_betaPerturbEnv_zero_le_quarter
        (hs k) (hσ_pos k j) (hσ_le k j) (hΔ'_4 k))
  refine hkl_le.trans (hrun_le.trans_eq ?_)
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hΔ'_sq k]

/-- **Theorem 5.1 (`\label{thm:lower-bound-whp}`, `005Lower.tex:13-22`)**: high-probability local
minimax lower bound for any `(B, δ, ℓ_p)`-budget efficient algorithm with error rate
`ε_p ∈ (0, R_min / 8]` across the `2 ε_p`-neighborhood of `s`, with explicit universal constants
`whpLowerConst1 = whpLowerConst2 = 365`. -/
theorem lower_bound_whp {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R B δ ε_p : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {alg : SequentialAlgorithm K J T}
    (_hR : 0 < R) (hB : 0 < B) (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2)))
    (hs : ∀ k, s k ∈ Ioo 0 R) (hσ_pos : ∀ k j, 0 < σ k j)
    (hσ_le : ∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s k) ^ 2 / 2) (hc : ∀ j, 0 < c j)
    (hε_pos : 0 < ε_p)
    (hε_le : ε_p ≤ (Finset.univ.inf' Finset.univ_nonempty (betaRadius R s)) / 8)
    (halg : ∀ s' : Fin K → ℝ, ‖WithLp.toLp p (s' - s)‖ ≤ 2 * ε_p →
      IsBoundedBudgetEfficient R alg s' σ c p B δ ε_p) :
    (p < 2 → √(binaryKLDiv (1 - δ) δ / (whpLowerConst1 * B) *
      optimalAllocObj (dualWhpIndex p) σ c) ≤ ε_p) ∧
    (2 ≤ p → √(Real.log (1 / δ) / (whpLowerConst2 * B) *
      optimalAllocObj ⊤ σ c) ≤ ε_p) := by
  let ν₀ := betaPerturbEnv R s σ 0
  have hν₀ := isBoundedScoreEnv_betaPerturbEnv_zero hs hσ_pos hσ_le
  have _ := hν₀.isProbabilityMeasure
  have hs_ball : ‖WithLp.toLp p (s - s)‖ ≤ 2 * ε_p := by
    rw [sub_self, show WithLp.toLp p (0 : Fin K → ℝ) = 0 from rfl, norm_zero]; positivity
  have hbudget : ∑ k : Fin K, ∑ j : Fin J,
      c j * (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₀)) ≤ B :=
    expected_pullCount_cost_pairs_le_of_ae_runMeasure
      (isEnvBudgetEfficient_iff.mp (isBoundedBudgetEfficient_iff.mp (halg s hs_ball) ν₀ hν₀)).2
  let w : Fin K → ℝ := fun k ↦ ∑ j : Fin J,
    (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₀)) / (σ k j) ^ 2
  have hδ_half : δ < 1 / 2 := hδ.2.trans_lt exp_neg_two_lt_half
  have hbkl_pos : 0 < binaryKLDiv (1 / 2) (1 - δ) :=
    (binaryKLDiv_pos_iff (by constructor <;> norm_num) ⟨by linarith, by linarith [hδ.1]⟩).mpr
      (by linarith)
  have hcoord : ∀ k : Fin K, binaryKLDiv (1 / 2) (1 - δ) ≤
      (71485 / 3528) * (9 / 4 * ε_p ^ 2 * w k) := fun k ↦ by
    have hsingle := klDiv_pair_bound (Δ := Pi.single k ((3 / 2 : ℝ) * ε_p))
      hδ hs hσ_pos hσ_le hε_pos hε_le
      (by rw [norm_toLp_piSingle, abs_of_pos (by positivity)]) halg
    have hsum_k : ∑ k' : Fin K,
        w k' * (Pi.single k ((3 / 2 : ℝ) * ε_p) : Fin K → ℝ) k' ^ 2 =
          9 / 4 * ε_p ^ 2 * w k := by
      rw [Finset.sum_eq_single k]; · simp; ring
      · intro k' _ hk'; simp [hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rwa [hsum_k] at hsingle
  refine ⟨fun hp2 ↦ ?_, fun hp2 ↦ ?_⟩
  · have hw_pos : ∀ k, 0 < w k := fun k ↦
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦
        div_nonneg (integral_pullCount_nonneg _ k j) (sq_nonneg _)) fun h0 ↦ by
        have hk := hcoord k
        rw [← h0, mul_zero, mul_zero] at hk
        linarith
    let ε' : ℝ := (3 / 4) * ε_p
    obtain ⟨_, hΔ_norm, _, hΔ_eq⟩ :=
      infimum_hard_lt_two (Fact.out : 1 ≤ p) hp2 hw_pos s (by positivity : 0 < ε')
    set r : ℝ := p.toReal
    set S : ℝ := ∑ k : Fin K, (w k) ^ (-(r / (2 - r)))
    set Δ : Fin K → ℝ := fun k ↦ 2 * ε' * (w k) ^ (-(1 / (2 - r))) / S ^ (1 / r)
    have hpair := klDiv_pair_bound (Δ := Δ) hδ hs hσ_pos hσ_le hε_pos hε_le
      (hΔ_norm.trans (by dsimp [ε']; ring)) halg
    rw [hΔ_eq] at hpair
    have hp_top : p ≠ ⊤ := ne_of_lt (hp2.trans_le le_top)
    have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    have hr2 : r < 2 := by simpa [r] using ENNReal.toReal_strict_mono (by simp) hp2
    have hr_pos : 0 < r := by linarith
    have h2r_pos : 0 < 2 - r := sub_pos.mpr hr2
    let q : ℝ := 2 * r / (2 - r)
    have hq_ge2 : 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ h2r_pos]; linarith
    have hdual_ge1 : 1 ≤ dualWhpIndex p := by
      rw [dualWhpIndex_def]; exact ENNReal.one_le_ofReal.mpr (by linarith)
    have hdual_top : dualWhpIndex p ≠ ⊤ := by rw [dualWhpIndex_def]; exact ENNReal.ofReal_ne_top
    have hdual_toReal : (dualWhpIndex p).toReal = q := by
      rw [dualWhpIndex_def, ENNReal.toReal_ofReal (by positivity)]
    let ω : Fin K → Fin J → ℝ := fun k j ↦
      c j * (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₀)) / B
    have hω_pos : ∀ k, ∃ j, 0 < ω k j := fun k ↦ by
      by_contra hno; push Not at hno
      have hle0 : w k ≤ 0 := (Finset.sum_eq_zero fun j _ ↦ by
        have h0 : ω k j = 0 := le_antisymm (hno j)
          (div_nonneg (mul_nonneg (hc j).le (integral_pullCount_nonneg _ k j)) hB.le)
        have hi0 : ∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₀) = 0 := by
          simpa [ω, (hc j).ne', hB.ne'] using h0
        rw [hi0, zero_div]).le
      exact (hw_pos k).not_ge hle0
    have hinfo_eq : ∀ k, queryInfo σ c ω k = w k / B := fun k ↦ by
      rw [queryInfo_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [ω]; field_simp [(hc j).ne', hB.ne']
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hw_pos k) _) Finset.univ_nonempty
    have halloc_eq : allocObjective (dualWhpIndex p) σ c ω = B * S ^ ((2 - r) / r) := by
      rw [allocObjective_eq_rpow_sum hdual_ge1 hdual_top
        (fun k ↦ by rw [hinfo_eq k]; exact div_nonneg (hw_pos k).le hB.le), hdual_toReal]
      have hterm : ∀ k : Fin K, (queryInfo σ c ω k) ^ (-q / 2) =
          B ^ (r / (2 - r)) * (w k) ^ (-(r / (2 - r))) := fun k ↦ by
        rw [hinfo_eq k, div_eq_mul_inv, Real.mul_rpow (hw_pos k).le (inv_nonneg.mpr hB.le),
          Real.inv_rpow hB.le, ← Real.rpow_neg hB.le, mul_comm]
        congr 1 <;> congr 1 <;> [dsimp [q] ; dsimp [q]] <;> field_simp
      simp_rw [hterm, ← Finset.mul_sum]
      change (B ^ (r / (2 - r)) * S) ^ (2 / q) = B * S ^ ((2 - r) / r)
      rw [Real.mul_rpow (Real.rpow_nonneg hB.le _) hS_pos.le, ← Real.rpow_mul hB.le,
        show r / (2 - r) * (2 / q) = 1 by dsimp [q]; field_simp, Real.rpow_one,
        show 2 / q = (2 - r) / r by dsimp [q]; field_simp]
    have hopt_div : optimalAllocObj (dualWhpIndex p) σ c / B ≤ S ^ ((2 - r) / r) :=
      (div_le_iff₀ hB).mpr <| by
        rw [mul_comm, ← halloc_eq]
        exact @optimalAllocObj_le_allocObjective K J _ _ (dualWhpIndex p) ⟨hdual_ge1⟩ σ c ω
          hσ_pos hc (mem_knapsackSimplex_iff.mpr ⟨fun k j ↦
            div_nonneg (mul_nonneg (hc j).le (integral_pullCount_nonneg _ k j)) hB.le,
            by simp_rw [ω, ← Finset.sum_div]; exact (div_le_one hB).mpr hbudget⟩) hω_pos
    have hS_pow_pos : 0 < S ^ ((2 - r) / r) := Real.rpow_pos_of_pos hS_pos _
    have hkl_mul : binaryKLDiv (1 / 2) (1 - δ) * S ^ ((2 - r) / r) ≤
        (71485 / 3528) * (9 / 4 * ε_p ^ 2) := (le_div_iff₀ hS_pow_pos).mp <|
      hpair.trans_eq (by rw [show 4 * ε' ^ 2 = 9 / 4 * ε_p ^ 2 by dsimp [ε']; ring, mul_div_assoc'])
    have h1 := mul_le_mul ((binaryKLDiv_one_sub_le_log_inv hδ).trans
        (log_inv_le_eight_mul_binaryKLDiv_half hδ)) hopt_div
      (div_nonneg (optimalAllocObj_pos _ hσ_pos hc).le hB.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hkl_mul (by norm_num : (0 : ℝ) ≤ 8)
    have hmain : binaryKLDiv (1 - δ) δ * (optimalAllocObj (dualWhpIndex p) σ c / B) ≤
        whpLowerConst1 * ε_p ^ 2 := by rw [whpLowerConst1_def]; nlinarith [sq_nonneg ε_p]
    refine Real.sqrt_le_iff.mpr ⟨hε_pos.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos whpLowerConst1_pos hB)]
    have hmainB := mul_le_mul_of_nonneg_right hmain hB.le
    rw [mul_assoc, div_mul_cancel₀ _ hB.ne'] at hmainB
    linarith [show whpLowerConst1 * ε_p ^ 2 * B = ε_p ^ 2 * (whpLowerConst1 * B) by ring]
  · have hsum_gw : ∑ k : Fin K, minCostVar σ c k * w k ≤ B := hbudget.trans' <| by
      simp_rw [w, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_div_assoc, mul_comm (minCostVar σ c k), mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (sq_pos_of_pos (hσ_pos k j))).mpr (minCostVar_le σ c k j))
        (integral_pullCount_nonneg _ k j)
    have hsum_ineq : Real.log (1 / δ) * optimalAllocObj ⊤ σ c ≤ whpLowerConst2 * ε_p ^ 2 * B := by
      have h1 : (8 * binaryKLDiv (1 / 2) (1 - δ)) * ∑ k : Fin K, minCostVar σ c k ≤
          (71485 / 196) * ε_p ^ 2 * ∑ k : Fin K, minCostVar σ c k * w k := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [mul_comm _ (minCostVar σ c k), ← mul_assoc _ (minCostVar σ c k),
          mul_comm _ (minCostVar σ c k), mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith [hcoord k]) (minCostVar_pos hσ_pos hc k).le
      have h2 := (mul_le_mul_of_nonneg_right (log_inv_le_eight_mul_binaryKLDiv_half hδ)
        (Finset.sum_nonneg fun k _ ↦ (minCostVar_pos hσ_pos hc k).le)).trans
        (h1.trans (mul_le_mul_of_nonneg_left hsum_gw (by positivity)))
      rw [optimalAllocObj_top, whpLowerConst2_def]
      exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε_p]) hB.le)
    refine Real.sqrt_le_iff.mpr ⟨hε_pos.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos whpLowerConst2_pos hB)]
    linarith [show whpLowerConst2 * ε_p ^ 2 * B = ε_p ^ 2 * (whpLowerConst2 * B) by ring]

/-- Existential-constant form of Theorem 5.1 (`\label{thm:lower-bound-whp}`,
`005Lower.tex:13-22`). -/
theorem lower_bound_whp_exists :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
        {R B δ ε_p : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
        {alg : SequentialAlgorithm K J T},
        0 < R → 0 < B → δ ∈ Ioc (0 : ℝ) (Real.exp (-2)) →
        (∀ k, s k ∈ Ioo 0 R) → (∀ k j, 0 < σ k j) →
        (∀ k j, (σ k j) ^ 2 ≤ (betaRadius R s k) ^ 2 / 2) → (∀ j, 0 < c j) →
        0 < ε_p → ε_p ≤ (Finset.univ.inf' Finset.univ_nonempty (betaRadius R s)) / 8 →
        (∀ s' : Fin K → ℝ, ‖WithLp.toLp p (s' - s)‖ ≤ 2 * ε_p →
          IsBoundedBudgetEfficient R alg s' σ c p B δ ε_p) →
        (p < 2 → √(binaryKLDiv (1 - δ) δ / (C₁ * B) *
          optimalAllocObj (dualWhpIndex p) σ c) ≤ ε_p) ∧
        (2 ≤ p → √(Real.log (1 / δ) / (C₂ * B) *
          optimalAllocObj ⊤ σ c) ≤ ε_p) :=
  ⟨whpLowerConst1, whpLowerConst1_pos, whpLowerConst2, whpLowerConst2_pos, lower_bound_whp⟩

end Papers.arxiv_2605_23362
