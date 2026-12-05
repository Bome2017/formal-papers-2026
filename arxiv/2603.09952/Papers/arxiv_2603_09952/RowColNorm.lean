module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruihan Xu, Jiajin Li, and Yiping Lu, "On the Width Scaling of Neural Optimizers Under Matrix
Operator Norms I: Row/Column Normalization and Hyperparameter Transfer", arXiv:2603.09952 (v1),
https://arxiv.org/abs/2603.09952. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_09952/README.md. -/

public import Papers.arxiv_2603_09952.OperatorNorms
public import Papers.arxiv_2603_09952.SignAndMuon

import Mathlib.Analysis.MeanInequalities

/-!
# Row and Column Normalization Steepest Descent (`arXiv:2603.09952v1`)

Formalization of the column- and row-norm characterizations of `1 → q`, `1 → (q, mean)`, and
`p → ∞` operator norms, together with the closed-form steepest-ascent and steepest-descent
directions `colnorm` and `rownorm`.

## Main declarations

- `opNorm_one_q_eq_sup`, `lpToMeanOpNorm_one_q_eq_sup`, `opNorm_p_top_eq_sup`: column-norm and
  row-norm characterizations of `‖D‖_{1 → q}`, `‖D‖_{1 → (q, mean)}`, and `‖D‖_{p → ∞}` (using
  `ENNReal.conjExponent`).
- `colnorm`, `opNorm_one_q_colnorm_le`, `frobInner_colnorm_eq`, `colnorm_steepest_ascent`,
  `neg_colnorm_steepest_descent`: column-wise steepest ascent and descent under `1 → q`
  (`\label{proposition:rowcolnorm}` (i)).
- `rownorm`, `opNorm_p_top_rownorm_le`, `frobInner_rownorm_eq`, `rownorm_steepest_ascent`,
  `neg_rownorm_steepest_descent`: row-wise steepest ascent and descent under `p → ∞`
  (`\label{proposition:rowcolnorm}` (ii)).

## Source correspondence

- `\label{proposition:rowcolnorm}`: `colnorm`, `rownorm`, `opNorm_one_q_eq_sup`,
  `opNorm_p_top_eq_sup`, `colnorm_steepest_ascent`, `rownorm_steepest_ascent`,
  `neg_colnorm_steepest_descent`, `neg_rownorm_steepest_descent`
- Section `\label{section:adaptation}`: `lpToMeanOpNorm_one_q_eq_sup`
-/

public section

open Filter Finset Matrix
open scoped ENNReal

namespace Papers.arxiv_2603_09952

section RowColNorm

private theorem mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

private theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos]

private theorem norm_toLp_congr {p q : ℝ≥0∞} (hpq : p = q) {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp p x‖ = ‖WithLp.toLp q x‖ := by
  subst hpq
  rfl

private theorem one_le_conjExponent (p : ℝ≥0∞) : 1 ≤ p.conjExponent := by
  rw [ENNReal.conjExponent]
  exact le_self_add

private theorem conjExponent_top : (⊤ : ℝ≥0∞).conjExponent = 1 := by
  have : (⊤ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
  exact ENNReal.HolderConjugate.conjExponent_eq

private theorem conjExponent_one : (1 : ℝ≥0∞).conjExponent = ⊤ := by
  have : (1 : ℝ≥0∞).HolderConjugate ⊤ := ENNReal.HolderConjugate.one_top
  exact ENNReal.HolderConjugate.conjExponent_eq

private theorem conjExponent_ofReal {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal (p / (p - 1)) := by
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  exact ENNReal.HolderConjugate.conjExponent_eq

private theorem conjExponent_of_ne {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤) (hp1 : p ≠ 1) :
    p.conjExponent = ENNReal.ofReal (p.toReal / (p.toReal - 1)) := by
  have hp_gt : 1 < p.toReal :=
    (ENNReal.toReal_strict_mono hpTop (lt_of_le_of_ne hp (Ne.symm hp1))).trans_eq'
      ENNReal.toReal_one
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpTop
  rw [← hp_ofReal, conjExponent_ofReal hp_gt, hp_ofReal]

private theorem abs_sum_mul_le_piLp_conj {p : ℝ≥0∞} (hp : 1 ≤ p)
    {n : ℕ} (u v : Fin n → ℝ) :
    |∑ j : Fin n, u j * v j| ≤
      ‖WithLp.toLp p.conjExponent u‖ * ‖WithLp.toLp p v‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ p.conjExponent) := ⟨one_le_conjExponent p⟩
  rcases eq_or_ne p ⊤ with rfl | hpTop
  · rw [norm_toLp_congr conjExponent_top u, PiLp.norm_eq_sum (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    calc |∑ j : Fin n, u j * v j|
        ≤ ∑ j : Fin n, |u j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |u j| * |v j| := by simp [abs_mul]
      _ ≤ ∑ j : Fin n, |u j| * ‖WithLp.toLp (p := ⊤) v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) v) j
      _ = (∑ j : Fin n, |u j|) * ‖WithLp.toLp (p := ⊤) v‖ := (Finset.sum_mul _ _ _).symm
  · rcases eq_or_ne p 1 with rfl | hp1
    · rw [norm_toLp_congr conjExponent_one u,
        PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      calc |∑ j : Fin n, u j * v j|
          ≤ ∑ j : Fin n, |u j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |u j| * |v j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin n, ‖WithLp.toLp (p := ⊤) u‖ * |v j| := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            simpa using PiLp.norm_apply_le (WithLp.toLp (p := ⊤) u) j
        _ = ‖WithLp.toLp (p := ⊤) u‖ * ∑ j : Fin n, |v j| := (Finset.mul_sum _ _ _).symm
    · have hconj : p.conjExponent = ENNReal.ofReal (p.toReal / (p.toReal - 1)) :=
        conjExponent_of_ne hp hpTop hp1
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hp_gt : 1 < p.toReal :=
        (ENNReal.toReal_strict_mono hpTop (lt_of_le_of_ne hp (Ne.symm hp1))).trans_eq'
          ENNReal.toReal_one
      have hc : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
        Real.HolderConjugate.conjExponent hp_gt
      set pStar : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
      have hpStar_ge : 1 ≤ pStar := ENNReal.one_le_ofReal.mpr hc.symm.lt.le
      have hpStarTop : pStar ≠ ⊤ := ENNReal.ofReal_ne_top
      have hpStar0 : pStar ≠ 0 := (zero_lt_one.trans_le hpStar_ge).ne'
      have hpStar_real : pStar.toReal = p.toReal / (p.toReal - 1) :=
        ENNReal.toReal_ofReal hc.symm.nonneg
      have : Fact (1 ≤ pStar) := ⟨hpStar_ge⟩
      rw [norm_toLp_congr hconj u, PiLp.norm_eq_sum (ENNReal.toReal_pos hpStar0 hpStarTop),
        PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hpTop)]
      calc |∑ j : Fin n, u j * v j|
          ≤ ∑ j : Fin n, |u j| * |v j| := by
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ u j * v j) Finset.univ
        _ ≤ (∑ j : Fin n, |u j| ^ pStar.toReal) ^ (1 / pStar.toReal) *
              (∑ j : Fin n, |v j| ^ p.toReal) ^ (1 / p.toReal) := by
            have hhol := Real.inner_le_Lp_mul_Lq Finset.univ
              (fun j : Fin n ↦ |u j|) (fun j : Fin n ↦ |v j|)
              (hpStar_real ▸ hc.symm)
            simpa using hhol

private theorem exists_unit_piLp_sum_mul_eq {p : ℝ≥0∞} (hp : 1 ≤ p)
    {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    ∃ v : Fin n → ℝ, ‖WithLp.toLp p v‖ ≤ 1 ∧
      ∑ j : Fin n, u j * v j = ‖WithLp.toLp p.conjExponent u‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ p.conjExponent) := ⟨one_le_conjExponent p⟩
  rcases eq_or_ne p ⊤ with rfl | hpTop
  · rw [norm_toLp_congr conjExponent_top u]
    refine ⟨fun j ↦ Real.sign (u j), ?_, ?_⟩
    · rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun j ↦ abs_sign_le_one (u j)
    · rw [PiLp.norm_eq_sum (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      exact Finset.sum_congr rfl fun j _ ↦ mul_sign_self (u j)
  · rcases eq_or_ne p 1 with rfl | hp1
    · rw [norm_toLp_congr conjExponent_one u]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
        (fun j : Fin n ↦ |u j|)
      refine ⟨Pi.single j₀ (Real.sign (u j₀)), ?_, ?_⟩
      · rw [PiLp.norm_eq_sum (by norm_num)]
        simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
        calc ∑ j : Fin n, |(Pi.single j₀ (Real.sign (u j₀)) : Fin n → ℝ) j|
            = |Real.sign (u j₀)| := by
              rw [Finset.sum_eq_single j₀]
              · simp
              · intro j _ hj
                simp [Pi.single_eq_of_ne hj]
              · simp
          _ ≤ 1 := abs_sign_le_one (u j₀)
      · have hsup : ‖WithLp.toLp (p := ⊤) u‖ = |u j₀| := by
          rw [PiLp.norm_eq_ciSup]
          apply le_antisymm
          · refine ciSup_le fun j ↦ ?_
            rw [← hj₀]
            exact Finset.le_sup' (fun k : Fin n ↦ |u k|) (Finset.mem_univ j)
          · exact le_ciSup
              (Finite.bddAbove_range (fun i ↦ ‖(WithLp.toLp (p := ⊤) u).ofLp i‖)) j₀
        rw [hsup, Finset.sum_eq_single j₀]
        · simp [mul_sign_self]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
    · have hconj : p.conjExponent = ENNReal.ofReal (p.toReal / (p.toReal - 1)) :=
        conjExponent_of_ne hp hpTop hp1
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hp_gt : 1 < p.toReal :=
        (ENNReal.toReal_strict_mono hpTop (lt_of_le_of_ne hp (Ne.symm hp1))).trans_eq'
          ENNReal.toReal_one
      have hc : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
        Real.HolderConjugate.conjExponent hp_gt
      set pStar : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
      have hpStar_ge : 1 ≤ pStar := ENNReal.one_le_ofReal.mpr hc.symm.lt.le
      have hpStarTop : pStar ≠ ⊤ := ENNReal.ofReal_ne_top
      have hpStar0 : pStar ≠ 0 := (zero_lt_one.trans_le hpStar_ge).ne'
      have hpStar_real : pStar.toReal = p.toReal / (p.toReal - 1) :=
        ENNReal.toReal_ofReal hc.symm.nonneg
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
      have hpStar_pos : 0 < pStar.toReal := ENNReal.toReal_pos hpStar0 hpStarTop
      have hsub_pos : 0 < pStar.toReal - 1 := by
        rw [hpStar_real]
        have h1 : 1 < p.toReal / (p.toReal - 1) := hc.symm.lt
        linarith
      have : Fact (1 ≤ pStar) := ⟨hpStar_ge⟩
      rw [norm_toLp_congr hconj u]
      by_cases hu0 : WithLp.toLp pStar u = 0
      · refine ⟨0, by simp, ?_⟩
        rw [hu0, norm_zero]
        simp
      · set M := ‖WithLp.toLp pStar u‖
        have hM_pos : 0 < M := norm_pos_iff.mpr hu0
        have hM_sum : M = (∑ j : Fin n, |u j| ^ pStar.toReal) ^ (1 / pStar.toReal) := by
          dsimp [M]
          rw [PiLp.norm_eq_sum hpStar_pos]
          simp
        have hexp_eq : (pStar.toReal - 1) * p.toReal = pStar.toReal := by
          rw [hpStar_real]
          have hne : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt.ne'
          field_simp [hne]
          ring
        refine ⟨fun j ↦ Real.sign (u j) * |u j| ^ (pStar.toReal - 1) / M ^ (pStar.toReal - 1),
          ?_, ?_⟩
        · rw [PiLp.norm_eq_sum hp_pos]
          have hterm : ∀ j : Fin n,
              |Real.sign (u j) * |u j| ^ (pStar.toReal - 1) / M ^ (pStar.toReal - 1)| ^
                  p.toReal =
              |u j| ^ pStar.toReal / M ^ pStar.toReal := fun j ↦ by
            by_cases huj : u j = 0
            · simp [huj, hsub_pos.ne', hp_pos.ne', hpStar_pos.ne']
            · have habs_sign : |Real.sign (u j)| = 1 := by
                rcases lt_trichotomy (u j) 0 with hneg | h0 | hpos'
                · simp [Real.sign_of_neg hneg]
                · exact absurd h0 huj
                · simp [Real.sign_of_pos hpos']
              have hnum_nonneg : 0 ≤ |u j| ^ (pStar.toReal - 1) :=
                Real.rpow_nonneg (abs_nonneg _) _
              have hden_nonneg : 0 ≤ M ^ (pStar.toReal - 1) :=
                Real.rpow_nonneg hM_pos.le _
              rw [abs_div, abs_mul, habs_sign, one_mul, abs_of_nonneg hnum_nonneg,
                abs_of_nonneg hden_nonneg,
                Real.div_rpow hnum_nonneg hden_nonneg,
                ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hM_pos.le, hexp_eq]
          simp only [Real.norm_eq_abs]
          simp_rw [hterm, ← Finset.sum_div]
          have hsum_eq : (∑ j : Fin n, |u j| ^ pStar.toReal) = M ^ pStar.toReal := by
            rw [hM_sum, ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦
              Real.rpow_nonneg (abs_nonneg _) _)), one_div_mul_cancel hpStar_pos.ne',
              Real.rpow_one]
          rw [hsum_eq, div_self (Real.rpow_pos_of_pos hM_pos _).ne', Real.one_rpow]
        · have hterm : ∀ j : Fin n,
              u j * (Real.sign (u j) * |u j| ^ (pStar.toReal - 1) / M ^ (pStar.toReal - 1)) =
              |u j| ^ pStar.toReal / M ^ (pStar.toReal - 1) := fun j ↦ by
            by_cases huj : u j = 0
            · simp [huj, hpStar_pos.ne']
            · calc u j * (Real.sign (u j) * |u j| ^ (pStar.toReal - 1) / M ^ (pStar.toReal - 1))
                  = (u j * Real.sign (u j)) * |u j| ^ (pStar.toReal - 1) /
                      M ^ (pStar.toReal - 1) := by ring
                _ = |u j| ^ (1 : ℝ) * |u j| ^ (pStar.toReal - 1) /
                      M ^ (pStar.toReal - 1) := by rw [mul_sign_self, Real.rpow_one]
                _ = |u j| ^ (1 + (pStar.toReal - 1)) / M ^ (pStar.toReal - 1) := by
                    rw [← Real.rpow_add (abs_pos.mpr huj)]
                _ = |u j| ^ pStar.toReal / M ^ (pStar.toReal - 1) := by ring_nf
          simp_rw [hterm, ← Finset.sum_div]
          have hsum_eq : (∑ j : Fin n, |u j| ^ pStar.toReal) = M ^ pStar.toReal := by
            rw [hM_sum, ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦
              Real.rpow_nonneg (abs_nonneg _) _)), one_div_mul_cancel hpStar_pos.ne',
              Real.rpow_one]
          rw [hsum_eq, ← Real.rpow_sub hM_pos]
          ring_nf
          rw [Real.rpow_one]

theorem opNorm_one_q_le_iff (q : ℝ≥0∞) [Fact (1 ≤ q)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M) :
    opNorm 1 q D ≤ M ↔ ∀ c : Fin n, ‖WithLp.toLp q (fun r ↦ D r c)‖ ≤ M := by
  constructor
  · intro h c
    have hx := opNorm_mul_vec_le 1 q D (Pi.single c (1 : ℝ))
    have h1 : ‖WithLp.toLp (p := 1) (Pi.single c (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
      rw [PiLp.norm_eq_sum (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    have h2 : D *ᵥ (Pi.single c (1 : ℝ) : Fin n → ℝ) = fun r ↦ D r c := by
      ext r
      simp [Matrix.mulVec_single]
    rw [h1, mul_one, h2] at hx
    exact hx.trans h
  · intro h
    refine opNorm_le_of_forall 1 q D hM fun x ↦ ?_
    have hexp : WithLp.toLp q (D *ᵥ x) =
        ∑ c : Fin n, x c • WithLp.toLp q (fun r ↦ D r c) := by
      ext r
      simp only [Matrix.mulVec, dotProduct]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [ih, mul_comm (D r a)]
    rw [hexp]
    calc ‖∑ c : Fin n, x c • WithLp.toLp q (fun r ↦ D r c)‖
        ≤ ∑ c : Fin n, ‖x c • WithLp.toLp q (fun r ↦ D r c)‖ := norm_sum_le _ _
      _ = ∑ c : Fin n, |x c| * ‖WithLp.toLp q (fun r ↦ D r c)‖ := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ c : Fin n, |x c| * M :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (h c) (abs_nonneg _)
      _ = M * ∑ c : Fin n, |x c| := by rw [← Finset.sum_mul, mul_comm]
      _ = M * ‖WithLp.toLp (p := 1) x‖ := by
          rw [PiLp.norm_eq_sum (by norm_num)]
          simp

/-- Column-norm characterization of `‖D‖_{1 → q}`. -/
theorem opNorm_one_q_eq_sup (q : ℝ≥0∞) [Fact (1 ≤ q)] {m n : ℕ} [NeZero n]
    (D : Matrix (Fin m) (Fin n) ℝ) :
    opNorm 1 q D = Finset.univ.sup' Finset.univ_nonempty
      (fun c : Fin n ↦ ‖WithLp.toLp q (fun r ↦ D r c)‖) := by
  set S := Finset.univ.sup' Finset.univ_nonempty (fun c : Fin n ↦ ‖WithLp.toLp q (fun r ↦ D r c)‖)
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨c, _⟩ := Finset.univ_nonempty (α := Fin n)
    exact (norm_nonneg _).trans (Finset.le_sup'
      (fun c : Fin n ↦ ‖WithLp.toLp q (fun r ↦ D r c)‖) (Finset.mem_univ c))
  apply le_antisymm
  · rw [opNorm_one_q_le_iff q D hS_nonneg]
    intro c
    exact Finset.le_sup' (fun c : Fin n ↦ ‖WithLp.toLp q (fun r ↦ D r c)‖) (Finset.mem_univ c)
  · refine Finset.sup'_le _ _ fun c _ ↦ ?_
    exact (opNorm_one_q_le_iff q D (opNorm_nonneg 1 q D)).mp le_rfl c

theorem opNorm_p_top_le_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M) :
    opNorm p ⊤ D ≤ M ↔
      ∀ r : Fin m, ‖WithLp.toLp p.conjExponent (D r)‖ ≤ M := by
  have hp : 1 ≤ p := Fact.out
  have : Fact (1 ≤ p.conjExponent) := ⟨one_le_conjExponent p⟩
  constructor
  · intro h r
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : (WithLp.toLp p.conjExponent (D r) :
          PiLp p.conjExponent (fun _ : Fin 0 ↦ ℝ)) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact hM
    · have : NeZero n := ⟨hn⟩
      obtain ⟨v, hv_norm, hv_sum⟩ := exists_unit_piLp_sum_mul_eq hp (D r)
      have hx := opNorm_mul_vec_le p ⊤ D v
      have hr : (D *ᵥ v) r ≤ ‖WithLp.toLp (p := ⊤) (D *ᵥ v)‖ := by
        have hle := PiLp.norm_apply_le (WithLp.toLp (p := ⊤) (D *ᵥ v)) r
        exact (le_abs_self _).trans (by simpa using hle)
      have hmul : opNorm p ⊤ D * ‖WithLp.toLp p v‖ ≤ M * 1 :=
        mul_le_mul h hv_norm (norm_nonneg _) hM
      calc ‖WithLp.toLp p.conjExponent (D r)‖
          = (D *ᵥ v) r := hv_sum.symm
        _ ≤ ‖WithLp.toLp (p := ⊤) (D *ᵥ v)‖ := hr
        _ ≤ opNorm p ⊤ D * ‖WithLp.toLp p v‖ := hx
        _ ≤ M * 1 := hmul
        _ = M := mul_one M
  · intro h
    refine opNorm_le_of_forall p ⊤ D hM fun x ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : (WithLp.toLp (p := ⊤) (D *ᵥ x) : PiLp ⊤ (fun _ : Fin 0 ↦ ℝ)) = 0 :=
        Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact mul_nonneg hM (norm_nonneg _)
    · have h_ne : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun r ↦ ?_
      calc ‖(WithLp.toLp (p := ⊤) (D *ᵥ x)).ofLp r‖
          = |∑ j : Fin n, D r j * x j| := rfl
        _ ≤ ‖WithLp.toLp p.conjExponent (D r)‖ * ‖WithLp.toLp p x‖ :=
            abs_sum_mul_le_piLp_conj hp (D r) x
        _ ≤ M * ‖WithLp.toLp p x‖ := mul_le_mul_of_nonneg_right (h r) (norm_nonneg _)

/-- Row-norm characterization of `‖D‖_{p → ∞}`. -/
theorem opNorm_p_top_eq_sup (p : ℝ≥0∞) [Fact (1 ≤ p)] {m n : ℕ} [NeZero m]
    (D : Matrix (Fin m) (Fin n) ℝ) :
    opNorm p ⊤ D = Finset.univ.sup' Finset.univ_nonempty
      (fun r : Fin m ↦ ‖WithLp.toLp p.conjExponent (D r)‖) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨one_le_conjExponent p⟩
  set S := Finset.univ.sup' Finset.univ_nonempty
    (fun r : Fin m ↦ ‖WithLp.toLp p.conjExponent (D r)‖)
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨r, _⟩ := Finset.univ_nonempty (α := Fin m)
    exact (norm_nonneg _).trans (Finset.le_sup'
      (fun r : Fin m ↦ ‖WithLp.toLp p.conjExponent (D r)‖) (Finset.mem_univ r))
  apply le_antisymm
  · rw [opNorm_p_top_le_iff p D hS_nonneg]
    intro r
    exact Finset.le_sup'
      (fun r : Fin m ↦ ‖WithLp.toLp p.conjExponent (D r)‖) (Finset.mem_univ r)
  · refine Finset.sup'_le _ _ fun r _ ↦ ?_
    exact (opNorm_p_top_le_iff p D (opNorm_nonneg p ⊤ D)).mp le_rfl r

/-- Column-wise normalization operator `colnorm_q(G)` for `1 < q`. -/
noncomputable def colnorm (q : ℝ) {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let qStar := q / (q - 1)
  Matrix.of fun r c ↦
    Real.sign (G r c) * |G r c| ^ (qStar - 1) /
      ‖WithLp.toLp (ENNReal.ofReal qStar) (fun i ↦ G i c)‖ ^ (qStar - 1)

theorem colnorm_def (q : ℝ) {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    colnorm q G =
      Matrix.of fun r c ↦
        Real.sign (G r c) * |G r c| ^ (q / (q - 1) - 1) /
          ‖WithLp.toLp (ENNReal.ofReal (q / (q - 1))) (fun i ↦ G i c)‖ ^
            (q / (q - 1) - 1) := by rfl

@[simp]
theorem colnorm_apply (q : ℝ) {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m) (c : Fin n) :
    colnorm q G r c =
      Real.sign (G r c) * |G r c| ^ (q / (q - 1) - 1) /
        ‖WithLp.toLp (ENNReal.ofReal (q / (q - 1))) (fun i ↦ G i c)‖ ^
          (q / (q - 1) - 1) := by rfl

theorem opNorm_one_q_colnorm_le {q : ℝ} (hq : 1 < q)
    {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    opNorm 1 (ENNReal.ofReal q) (colnorm q G) ≤ 1 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  rw [opNorm_one_q_le_iff (ENNReal.ofReal q) (colnorm q G) zero_le_one]
  intro c
  set qStar : ℝ := q / (q - 1)
  have hc : q.HolderConjugate qStar := Real.HolderConjugate.conjExponent hq
  have hqStar_gt : 1 < qStar := hc.symm.lt
  have hqStar_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal qStar := ENNReal.one_le_ofReal.mpr hqStar_gt.le
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal qStar) := ⟨hqStar_ge⟩
  have hsub_pos : 0 < qStar - 1 := sub_pos.mpr hqStar_gt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqStar_pos : 0 < qStar := zero_lt_one.trans hqStar_gt
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hqStar_real : (ENNReal.ofReal qStar).toReal = qStar := ENNReal.toReal_ofReal hqStar_pos.le
  by_cases hcol : WithLp.toLp (ENNReal.ofReal qStar) (fun i ↦ G i c) = 0
  · have hzero : WithLp.toLp (ENNReal.ofReal q) (fun r ↦ colnorm q G r c) = 0 := by
      ext r
      have hr : G r c = 0 := congrArg (fun v ↦ v.ofLp r) hcol
      simp [colnorm_apply, hr, (show q / (q - 1) - 1 ≠ 0 from hsub_pos.ne')]
    rw [hzero, norm_zero]
    exact zero_le_one
  · set M := ‖WithLp.toLp (ENNReal.ofReal qStar) (fun i ↦ G i c)‖
    have hM_pos : 0 < M := norm_pos_iff.mpr hcol
    have hM_sum : M = (∑ i : Fin m, |G i c| ^ qStar) ^ (1 / qStar) := by
      dsimp [M]
      rw [PiLp.norm_eq_sum (by simpa [hqStar_real] using hqStar_pos)]
      simp [hqStar_real]
    have hexp_eq : (qStar - 1) * q = qStar := by
      dsimp [qStar]
      have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
      field_simp [hne]
      ring
    rw [PiLp.norm_eq_sum (by simpa [hq_real] using hq_pos)]
    simp only [hq_real, Real.norm_eq_abs]
    have hterm : ∀ r : Fin m, |colnorm q G r c| ^ q = |G r c| ^ qStar / M ^ qStar := fun r ↦ by
      rw [colnorm_apply]
      change |Real.sign (G r c) * |G r c| ^ (qStar - 1) / M ^ (qStar - 1)| ^ q =
        |G r c| ^ qStar / M ^ qStar
      by_cases hgr : G r c = 0
      · simp [hgr, hsub_pos.ne', hq_pos.ne', hqStar_pos.ne']
      · have habs_sign : |Real.sign (G r c)| = 1 := by
          rcases lt_trichotomy (G r c) 0 with hneg | h0 | hpos'
          · simp [Real.sign_of_neg hneg]
          · exact absurd h0 hgr
          · simp [Real.sign_of_pos hpos']
        have hnum_nonneg : 0 ≤ |G r c| ^ (qStar - 1) := Real.rpow_nonneg (abs_nonneg _) _
        have hden_nonneg : 0 ≤ M ^ (qStar - 1) := Real.rpow_nonneg hM_pos.le _
        rw [abs_div, abs_mul, habs_sign, one_mul, abs_of_nonneg hnum_nonneg,
          abs_of_nonneg hden_nonneg, Real.div_rpow hnum_nonneg hden_nonneg,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hM_pos.le, hexp_eq]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum_eq : (∑ r : Fin m, |G r c| ^ qStar) = M ^ qStar := by
      rw [hM_sum, ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)), one_div_mul_cancel hqStar_pos.ne', Real.rpow_one]
    rw [hsum_eq, div_self (Real.rpow_pos_of_pos hM_pos _).ne', Real.one_rpow]

theorem frobInner_colnorm_eq {q : ℝ} (hq : 1 < q) {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobInner G (colnorm q G) =
      ∑ c : Fin n, ‖WithLp.toLp (ENNReal.ofReal (q / (q - 1))) (fun r ↦ G r c)‖ := by
  set qStarReal : ℝ := q / (q - 1)
  have hc : q.HolderConjugate qStarReal := Real.HolderConjugate.conjExponent hq
  have hqStar_gt : 1 < qStarReal := hc.symm.lt
  have hqStar_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal qStarReal := ENNReal.one_le_ofReal.mpr hqStar_gt.le
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal qStarReal) := ⟨hqStar_ge⟩
  have hqStar_pos : 0 < qStarReal := zero_lt_one.trans hqStar_gt
  have hqStar_real : (ENNReal.ofReal qStarReal).toReal = qStarReal :=
    ENNReal.toReal_ofReal hqStar_pos.le
  rw [Matrix.frobInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hcol : WithLp.toLp (ENNReal.ofReal qStarReal) (fun r ↦ G r c) = 0
  · rw [hcol, norm_zero]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr : G r c = 0 := congrArg (fun v ↦ v.ofLp r) hcol
    simp [hr]
  · set M := ‖WithLp.toLp (ENNReal.ofReal qStarReal) (fun r ↦ G r c)‖
    have hM_pos : 0 < M := norm_pos_iff.mpr hcol
    have hM_sum : M = (∑ r : Fin m, |G r c| ^ qStarReal) ^ (1 / qStarReal) := by
      dsimp [M]
      rw [PiLp.norm_eq_sum (by simpa [hqStar_real] using hqStar_pos)]
      simp [hqStar_real]
    have hterm : ∀ r : Fin m, G r c * colnorm q G r c =
        |G r c| ^ qStarReal / M ^ (qStarReal - 1) := fun r ↦ by
      rw [colnorm_apply]
      change G r c * (Real.sign (G r c) * |G r c| ^ (qStarReal - 1) / M ^ (qStarReal - 1)) =
        |G r c| ^ qStarReal / M ^ (qStarReal - 1)
      by_cases hgr : G r c = 0
      · simp [hgr, hqStar_pos.ne']
      · calc G r c * (Real.sign (G r c) * |G r c| ^ (qStarReal - 1) / M ^ (qStarReal - 1))
            = (G r c * Real.sign (G r c)) * |G r c| ^ (qStarReal - 1) /
                M ^ (qStarReal - 1) := by ring
          _ = |G r c| ^ (1 : ℝ) * |G r c| ^ (qStarReal - 1) / M ^ (qStarReal - 1) := by
              rw [mul_sign_self, Real.rpow_one]
          _ = |G r c| ^ (1 + (qStarReal - 1)) / M ^ (qStarReal - 1) := by
              rw [← Real.rpow_add (abs_pos.mpr hgr)]
          _ = |G r c| ^ qStarReal / M ^ (qStarReal - 1) := by ring_nf
    simp_rw [hterm, ← Finset.sum_div]
    have hsum_eq : (∑ r : Fin m, |G r c| ^ qStarReal) = M ^ qStarReal := by
      rw [hM_sum, ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)), one_div_mul_cancel hqStar_pos.ne', Real.rpow_one]
    rw [hsum_eq, ← Real.rpow_sub hM_pos]
    ring_nf
    rw [Real.rpow_one]

/-- Steepest-ascent optimality of `colnorm q G` under `‖·‖_{1 → q}`. -/
theorem colnorm_steepest_ascent (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    {m n : ℕ} (G D : Matrix (Fin m) (Fin n) ℝ)
    (hD : opNorm 1 (ENNReal.ofReal q) D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (colnorm q G) := by
  have hq_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := Fact.out
  have hcols := (opNorm_one_q_le_iff (ENNReal.ofReal q) D zero_le_one).mp hD
  have hconj_eq := conjExponent_ofReal hq
  have hc : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / (q - 1))) :=
    ⟨ENNReal.one_le_ofReal.mpr hc.symm.lt.le⟩
  rw [frobInner_colnorm_eq hq G, Matrix.frobInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  calc ∑ r : Fin m, G r c * D r c
      ≤ |∑ r : Fin m, G r c * D r c| := le_abs_self _
    _ ≤ ‖WithLp.toLp (ENNReal.ofReal q).conjExponent (fun r ↦ G r c)‖ *
          ‖WithLp.toLp (ENNReal.ofReal q) (fun r ↦ D r c)‖ :=
        abs_sum_mul_le_piLp_conj hq_ge (fun r ↦ G r c) (fun r ↦ D r c)
    _ = ‖WithLp.toLp (ENNReal.ofReal (q / (q - 1))) (fun r ↦ G r c)‖ *
          ‖WithLp.toLp (ENNReal.ofReal q) (fun r ↦ D r c)‖ := by
        rw [norm_toLp_congr hconj_eq]
    _ ≤ ‖WithLp.toLp (ENNReal.ofReal (q / (q - 1))) (fun r ↦ G r c)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hcols c)
          (norm_nonneg (WithLp.toLp (ENNReal.ofReal (q / (q - 1))) (fun r ↦ G r c)))
    _ = ‖WithLp.toLp (ENNReal.ofReal (q / (q - 1))) (fun r ↦ G r c)‖ := mul_one _

/-- Steepest-descent optimality of `-colnorm q G` under `‖·‖_{1 → q}`. -/
theorem neg_colnorm_steepest_descent (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q)
    {m n : ℕ} (G D : Matrix (Fin m) (Fin n) ℝ)
    (hD : opNorm 1 (ENNReal.ofReal q) D ≤ 1) :
    Matrix.frobInner G (-colnorm q G) ≤ Matrix.frobInner G D := by
  have hneg : opNorm 1 (ENNReal.ofReal q) (-D) ≤ 1 := by
    rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]
    exact hD
  have h1 := colnorm_steepest_ascent q hq G (-D) hneg
  rw [Matrix.frobInner_neg_right] at h1 ⊢
  linarith

/-- Row-wise normalization operator `rownorm_p(G)` for `1 ≤ p`. -/
noncomputable def rownorm (p : ℝ) {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    Real.sign (G r c) * |G r c| ^ (p - 1) /
      ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖ ^ (p - 1)

theorem rownorm_def (p : ℝ) {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    rownorm p G =
      Matrix.of fun r c ↦
        Real.sign (G r c) * |G r c| ^ (p - 1) /
          ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖ ^ (p - 1) := by rfl

@[simp]
theorem rownorm_apply (p : ℝ) {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m) (c : Fin n) :
    rownorm p G r c =
      Real.sign (G r c) * |G r c| ^ (p - 1) /
        ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖ ^ (p - 1) := by rfl

theorem opNorm_p_top_rownorm_le {p : ℝ} (hp : 1 ≤ p)
    {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    opNorm (ENNReal.ofReal p) ⊤ (rownorm p G) ≤ 1 := by
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp_ge⟩
  have : Fact (1 ≤ (ENNReal.ofReal p).conjExponent) := ⟨one_le_conjExponent _⟩
  rw [opNorm_p_top_le_iff (ENNReal.ofReal p) (rownorm p G) zero_le_one]
  intro r
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have hconj1 : (ENNReal.ofReal 1).conjExponent = ⊤ := by
      simpa using conjExponent_one
    rw [norm_toLp_congr hconj1]
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : (WithLp.toLp (p := ⊤) (rownorm 1 G r) :
          PiLp ⊤ (fun _ : Fin 0 ↦ ℝ)) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact zero_le_one
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun c ↦ ?_
      change |rownorm 1 G r c| ≤ 1
      rw [rownorm_apply]
      simp only [sub_self, Real.rpow_zero, mul_one, div_one]
      exact abs_sign_le_one (G r c)
  · have hconj_eq := conjExponent_ofReal hp_gt
    set pStar : ℝ := p / (p - 1)
    have hc : p.HolderConjugate pStar := Real.HolderConjugate.conjExponent hp_gt
    have hpStar_gt : 1 < pStar := hc.symm.lt
    have hp_pos : 0 < p := zero_lt_one.trans hp_gt
    have hpStar_pos : 0 < pStar := zero_lt_one.trans hpStar_gt
    have hsub_pos : 0 < p - 1 := sub_pos.mpr hp_gt
    have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
    have hpStar_real : (ENNReal.ofReal pStar).toReal = pStar :=
      ENNReal.toReal_ofReal hpStar_pos.le
    have hpStar_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal pStar := ENNReal.one_le_ofReal.mpr hpStar_gt.le
    have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal pStar) := ⟨hpStar_ge⟩
    rw [norm_toLp_congr hconj_eq]
    by_cases hrow : WithLp.toLp (ENNReal.ofReal p) (G r) = 0
    · have hzero : WithLp.toLp (ENNReal.ofReal pStar) (rownorm p G r) = 0 := by
        ext c
        have hc0 : G r c = 0 := congrArg (fun v ↦ v.ofLp c) hrow
        simp [rownorm_apply, hc0, hsub_pos.ne']
      rw [hzero, norm_zero]
      exact zero_le_one
    · set M := ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖
      have hM_pos : 0 < M := norm_pos_iff.mpr hrow
      have hM_sum : M = (∑ c : Fin n, |G r c| ^ p) ^ (1 / p) := by
        dsimp [M]
        rw [PiLp.norm_eq_sum (by simpa [hp_real] using hp_pos)]
        simp [hp_real]
      have hexp_eq : (p - 1) * pStar = p := by
        dsimp [pStar]
        have hne : p - 1 ≠ 0 := sub_ne_zero.mpr hp_gt.ne'
        field_simp [hne]
      rw [PiLp.norm_eq_sum (by simpa [hpStar_real] using hpStar_pos)]
      simp only [hpStar_real, Real.norm_eq_abs]
      have hterm : ∀ c : Fin n, |rownorm p G r c| ^ pStar = |G r c| ^ p / M ^ p := fun c ↦ by
        rw [rownorm_apply]
        change |Real.sign (G r c) * |G r c| ^ (p - 1) / M ^ (p - 1)| ^ pStar =
          |G r c| ^ p / M ^ p
        by_cases hgr : G r c = 0
        · simp [hgr, hsub_pos.ne', hp_pos.ne', hpStar_pos.ne']
        · have habs_sign : |Real.sign (G r c)| = 1 := by
            rcases lt_trichotomy (G r c) 0 with hneg | h0 | hpos'
            · simp [Real.sign_of_neg hneg]
            · exact absurd h0 hgr
            · simp [Real.sign_of_pos hpos']
          have hnum_nonneg : 0 ≤ |G r c| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg _) _
          have hden_nonneg : 0 ≤ M ^ (p - 1) := Real.rpow_nonneg hM_pos.le _
          rw [abs_div, abs_mul, habs_sign, one_mul, abs_of_nonneg hnum_nonneg,
            abs_of_nonneg hden_nonneg, Real.div_rpow hnum_nonneg hden_nonneg,
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hM_pos.le, hexp_eq]
      simp_rw [hterm, ← Finset.sum_div]
      have hsum_eq : (∑ c : Fin n, |G r c| ^ p) = M ^ p := by
        rw [hM_sum, ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [hsum_eq, div_self (Real.rpow_pos_of_pos hM_pos _).ne', Real.one_rpow]

theorem frobInner_rownorm_eq {p : ℝ} (hp : 1 ≤ p)
    {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobInner G (rownorm p G) =
      ∑ r : Fin m, ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [Matrix.frobInner_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrow : WithLp.toLp (ENNReal.ofReal p) (G r) = 0
  · rw [hrow, norm_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hc0 : G r c = 0 := congrArg (fun v ↦ v.ofLp c) hrow
    simp [hc0]
  · set M := ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖
    have hM_pos : 0 < M := norm_pos_iff.mpr hrow
    have hM_sum : M = (∑ c : Fin n, |G r c| ^ p) ^ (1 / p) := by
      dsimp [M]
      rw [PiLp.norm_eq_sum (by simpa [hp_real] using hp_pos)]
      simp [hp_real]
    have hterm : ∀ c : Fin n, G r c * rownorm p G r c =
        |G r c| ^ p / M ^ (p - 1) := fun c ↦ by
      rw [rownorm_apply]
      change G r c * (Real.sign (G r c) * |G r c| ^ (p - 1) / M ^ (p - 1)) =
        |G r c| ^ p / M ^ (p - 1)
      by_cases hgr : G r c = 0
      · simp [hgr, hp_pos.ne']
      · calc G r c * (Real.sign (G r c) * |G r c| ^ (p - 1) / M ^ (p - 1))
            = (G r c * Real.sign (G r c)) * |G r c| ^ (p - 1) / M ^ (p - 1) := by ring
          _ = |G r c| ^ (1 : ℝ) * |G r c| ^ (p - 1) / M ^ (p - 1) := by
              rw [mul_sign_self, Real.rpow_one]
          _ = |G r c| ^ (1 + (p - 1)) / M ^ (p - 1) := by
              rw [← Real.rpow_add (abs_pos.mpr hgr)]
          _ = |G r c| ^ p / M ^ (p - 1) := by ring_nf
    simp_rw [hterm, ← Finset.sum_div]
    have hsum_eq : (∑ c : Fin n, |G r c| ^ p) = M ^ p := by
      rw [hM_sum, ← Real.rpow_mul (Finset.sum_nonneg (fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hsum_eq, ← Real.rpow_sub hM_pos]
    ring_nf
    rw [Real.rpow_one]

/-- Steepest-ascent optimality of `rownorm p G` under `‖·‖_{p → ∞}`. -/
theorem rownorm_steepest_ascent (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {m n : ℕ} (G D : Matrix (Fin m) (Fin n) ℝ)
    (hD : opNorm (ENNReal.ofReal p) ⊤ D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (rownorm p G) := by
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mp hp_ge
  have hrows := (opNorm_p_top_le_iff (ENNReal.ofReal p) D zero_le_one).mp hD
  rw [frobInner_rownorm_eq hp G, Matrix.frobInner_eq_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  calc ∑ c : Fin n, G r c * D r c
      = ∑ c : Fin n, D r c * G r c := Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    _ ≤ |∑ c : Fin n, D r c * G r c| := le_abs_self _
    _ ≤ ‖WithLp.toLp (ENNReal.ofReal p).conjExponent (D r)‖ *
          ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖ :=
        abs_sum_mul_le_piLp_conj hp_ge (D r) (G r)
    _ ≤ 1 * ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖ :=
        mul_le_mul_of_nonneg_right (hrows r) (norm_nonneg _)
    _ = ‖WithLp.toLp (ENNReal.ofReal p) (G r)‖ := one_mul _

/-- Steepest-descent optimality of `-rownorm p G` under `‖·‖_{p → ∞}`. -/
theorem neg_rownorm_steepest_descent (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {m n : ℕ} (G D : Matrix (Fin m) (Fin n) ℝ)
    (hD : opNorm (ENNReal.ofReal p) ⊤ D ≤ 1) :
    Matrix.frobInner G (-rownorm p G) ≤ Matrix.frobInner G D := by
  have hneg : opNorm (ENNReal.ofReal p) ⊤ (-D) ≤ 1 := by
    rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]
    exact hD
  have h1 := rownorm_steepest_ascent p G (-D) hneg
  rw [Matrix.frobInner_neg_right] at h1 ⊢
  linarith

/-- Column-norm characterization of the embedding operator norm `‖D‖_{1 → (q, mean)}`: `‖D‖_{1 →
(q, mean)} = max_c ‖D_{:, c}‖_{(q, mean)}`. -/
theorem lpToMeanOpNorm_one_q_eq_sup (q : ℝ≥0∞) [Fact (1 ≤ q)] {m n : ℕ} [NeZero m] [NeZero n]
    (D : Matrix (Fin m) (Fin n) ℝ) :
    lpToMeanOpNorm 1 q D =
      Finset.univ.sup' Finset.univ_nonempty (fun c : Fin n ↦ ‖toMeanLp q (fun r ↦ D r c)‖) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  set α : ℝ := (m : ℝ) ^ (-(q.toReal)⁻¹)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hm _
  rw [lpToMeanOpNorm_eq_rpow_mul_opNorm 1 q D, opNorm_one_q_eq_sup q D]
  apply le_antisymm
  · rw [← le_div_iff₀' hα_pos]
    refine Finset.sup'_le _ _ fun c _ ↦ ?_
    rw [le_div_iff₀' hα_pos, ← norm_toMeanLp_eq_mul_piLp q (fun r ↦ D r c)]
    exact Finset.le_sup' (fun c' : Fin n ↦ ‖toMeanLp q (fun r ↦ D r c')‖) (Finset.mem_univ c)
  · refine Finset.sup'_le _ _ fun c _ ↦ ?_
    rw [norm_toMeanLp_eq_mul_piLp q (fun r ↦ D r c)]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun c' : Fin n ↦ ‖WithLp.toLp q (fun r ↦ D r c')‖) (Finset.mem_univ c))
      hα_pos.le

end RowColNorm

end Papers.arxiv_2603_09952
