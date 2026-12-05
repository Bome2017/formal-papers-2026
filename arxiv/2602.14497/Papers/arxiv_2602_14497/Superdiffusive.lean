module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, Mark Sellke, "On
   Anti-Confinement Estimates for Self-Repelling Random Walks", arXiv:2602.14497,
   https://arxiv.org/abs/2602.14497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14497.LongRange
public import Papers.arxiv_2602_14497.Model

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# General-Step Long-Range Superdiffusive Behavior

This module completes the formalization of `\label{thm:long_range_superdiffusive_behavior}` from
Tobias Schmidt and Mark Sellke, "On Anti-Confinement Estimates for Self-Repelling Random Walks"
(`arXiv:2602.14497`), proving the uniform-in-`\alpha` superdiffusive lower bound
`C * T ^ (1 + cCrit) ≤ E[‖x_T‖ ^ 2]` for **every** symmetric, compactly supported single-coordinate
step distribution `ν ≠ Measure.dirac 0` and **all** couplings `alphaStar c ≤ α` (`C > 0`
independent of `α` and `T`):

1. `Papers.arxiv_2602_14497.long_range_1d_quad_rademacher_pos`: for any `β₀ > 0` and
   `c ∈ (0, cCrit)`, a single constant `C > 0` gives `C * T ^ (1 + cCrit) ≤ E[(x_T)^2]` for all
   `β₀ ≤ β` and `T ≥ 1`. For large `T`, configurations `φ ∈ {±1}^T` with `|x_T(φ)| ≤ T / 2` incur an
   energy gap `Ω(β₀ T^{3 - c})` relative to the aligned configuration `φ ≡ 1`, beating entropy
   `T * log 2` because `3 - c > 2`; smaller horizons `1 ≤ T < T₀` are bounded via GKS monotonicity
   over the untitled walk variance `T`.
2. `Papers.arxiv_2602_14497.long_range_superdiffusive_behavior`: the full statement of
   `\label{thm:long_range_superdiffusive_behavior}` for arbitrary symmetric, compactly supported
   `ν ≠ Measure.dirac 0`, all `1 ≤ d`, `1 ≤ k`, `c ∈ (0, cCrit)`, and `alphaStar c ≤ α` with
   `C > 0` uniform in `α` and `T`.
3. `Papers.arxiv_2602_14497.long_range_superdiffusive_behavior_wells_dyadic`: the direct
   dyadic-recursion counterpart under Wells' rescaling `a ^ (-(2 * k)) * alphaStar c ≤ α`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_14497

private lemma isCompact_support_rademacherMeasure' :
    IsCompact TauCeti.Probability.rademacherMeasure.support := by
  rw [← scaledRademacherMeasure_one]
  exact isCompact_support_scaledRademacherMeasure 1

private lemma ae_pm_one_pi_rademacher (T : ℕ) :
    ∀ᵐ φ ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure),
      ∀ r : Fin T, φ r = 1 ∨ φ r = -1 := by
  rw [ae_all_iff]
  intro r
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval (μ := fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) r).map_eq

private lemma pi_rademacher_singleton_ones (T : ℕ) :
    (Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)).real
      {(fun _ : Fin T ↦ (1 : ℝ))} = (1 / 2 : ℝ) ^ T := by
  have hset : {(fun _ : Fin T ↦ (1 : ℝ))} = Set.univ.pi (fun _ : Fin T ↦ {(1 : ℝ)}) := by
    ext φ
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left, funext_iff]
  have hsing : TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = (1 / 2 : ℝ≥0∞) := by
    rw [TauCeti.Probability.rademacherMeasure_singleton]
    norm_num
  rw [Measure.real, hset, Measure.pi_pi]
  simp only [hsing, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma integral_pi_rademacher_walkEndpoint1D_sq (T : ℕ) :
    ∫ φ : Fin T → ℝ, (walkEndpoint1D φ) ^ 2
      ∂Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure) = (T : ℝ) := by
  let P_T := Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
  have hint_prod : ∀ r s : Fin T, Integrable (fun φ : Fin T → ℝ ↦ φ r * φ s) P_T := by
    intro r s
    exact (isGKSMonomialConeFun_mul (isGKSMonomialConeFun_proj r)
      (isGKSMonomialConeFun_proj s)).isGKSConeFun.integrable_of_isCompact_support
      (fun _ ↦ isCompact_support_rademacherMeasure')
  have hexpand : ∀ φ : Fin T → ℝ,
      (walkEndpoint1D φ) ^ 2 = ∑ r : Fin T, ∑ s : Fin T, φ r * φ s := fun φ ↦ by
    rw [walkEndpoint1D_apply, sq, Finset.sum_mul_sum]
  simp_rw [hexpand]
  change (∫ φ : Fin T → ℝ, ∑ r : Fin T, ∑ s : Fin T, φ r * φ s ∂P_T) = (T : ℝ)
  rw [MeasureTheory.integral_finsetSum Finset.univ fun r _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun s _ ↦ hint_prod r s]
  have hinner : ∀ r : Fin T,
      (∫ φ : Fin T → ℝ, ∑ s : Fin T, φ r * φ s ∂P_T) = 1 := by
    intro r
    rw [MeasureTheory.integral_finsetSum Finset.univ fun s _ ↦ hint_prod r s]
    rw [Finset.sum_eq_single r]
    · have hmul_sq : (∫ φ : Fin T → ℝ, φ r * φ r ∂P_T) = ∫ φ : Fin T → ℝ, (1 : ℝ) ∂P_T := by
        refine integral_congr_ae ?_
        filter_upwards [ae_pm_one_pi_rademacher T] with φ hφ
        rcases hφ r with h | h <;> simp [h]
      rw [hmul_sq, MeasureTheory.integral_const, probReal_univ, one_smul]
    · intro s _ hsr
      have hfactor : (fun φ : Fin T → ℝ ↦ φ r * φ s) =
          fun φ ↦ ∏ t : Fin T, (if t = r then φ t else if t = s then φ t else 1) := by
        ext φ
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase r) _
          (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)]
        have hsr' : (s = r) = False := eq_false hsr
        simp only [↓reduceIte, hsr']
        have hrest : (∏ t ∈ (Finset.univ.erase r).erase s,
            if t = r then φ t else if t = s then φ t else 1) = 1 := by
          refine Finset.prod_eq_one fun t ht ↦ ?_
          have hts : t ≠ s := (Finset.mem_erase.mp ht).1
          have htr : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [htr, hts]
        rw [hrest, mul_one]
      dsimp only [P_T]
      rw [hfactor, integral_fintype_prod_eq_prod (f := fun t x ↦
        if t = r then x else if t = s then x else 1)]
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      simp only [↓reduceIte]
      rw [TauCeti.Probability.integral_rademacherMeasure]
      norm_num
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp [hinner]

private lemma card_filter_Ico_fin {T i j : ℕ} (_hij : i ≤ j) (hj : j ≤ T) :
    (Finset.univ.filter (fun r : Fin T ↦ i ≤ (r : ℕ) ∧ (r : ℕ) < j)).card = j - i := by
  rw [← Nat.card_Ico i j]
  refine Finset.card_nbij (fun r : Fin T ↦ (r : ℕ)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr hr)
  · intro r₁ _ r₂ _ h
    exact Fin.ext h
  · intro m hm
    rcases Finset.mem_Ico.mp (Finset.mem_coe.mp hm) with ⟨hm1, hm2⟩
    exact ⟨⟨m, hm2.trans_le hj⟩,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hm2⟩), rfl⟩

private lemma abs_walkDisp1D_le_sub_of_pm_one {T : ℕ} {φ : Fin T → ℝ}
    (hφ : ∀ r : Fin T, φ r = 1 ∨ φ r = -1) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) :
    |walkDisp1D φ i j| ≤ ((j - i : ℕ) : ℝ) := by
  rw [walkDisp1D_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r : Fin T,
      |if i ≤ (r : ℕ) ∧ (r : ℕ) < j then φ r else 0| =
        if i ≤ (r : ℕ) ∧ (r : ℕ) < j then (1 : ℝ) else 0 := fun r ↦ by
    split_ifs
    · rcases hφ r with h | h <;> simp [h]
    · simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_filter_Ico_fin hij hj, le_rfl]

private lemma longRangeHamiltonian1D_sub_le_of_pm_one {β₀ c : ℝ} (hβ₀ : 0 ≤ β₀)
    (hc : c ∈ Set.Ioo 0 cCrit) {T : ℕ} (hT : 32 ≤ T) {φ : Fin T → ℝ}
    (hφ : ∀ r : Fin T, φ r = 1 ∨ φ r = -1) (hsum : |walkEndpoint1D φ| ≤ (T : ℝ) / 2) :
    longRangeHamiltonian1D β₀ 2 (1 + c) T φ ≤
      longRangeHamiltonian1D β₀ 2 (1 + c) T (fun _ ↦ 1) -
        (3 * β₀ / 8192) * (T : ℝ) ^ (3 - c) := by
  let σ₁ : Fin T → ℝ := fun _ ↦ 1
  let term : (Fin T → ℝ) → Fin (T + 1) × Fin (T + 1) → ℝ := fun ψ p ↦
    |walkDisp1D ψ p.1 p.2| ^ (2 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c)
  have hσ₁_disp : ∀ p ∈ timePairs T,
      |walkDisp1D σ₁ p.1 p.2| = (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) := fun p hp ↦ by
    have hij : (p.1 : ℕ) ≤ (p.2 : ℕ) := (Fin.lt_def.mp (mem_timePairs.mp hp)).le
    have hj : (p.2 : ℕ) ≤ T := Nat.lt_succ_iff.mp p.2.2
    rw [walkDisp1D_apply, ← Finset.sum_filter]
    simp only [σ₁, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_Ico_fin hij hj,
      Nat.abs_cast]
  have hterm_le : ∀ p ∈ timePairs T, term φ p ≤ term σ₁ p := fun p hp ↦ by
    have hij : (p.1 : ℕ) ≤ (p.2 : ℕ) := (Fin.lt_def.mp (mem_timePairs.mp hp)).le
    have hj : (p.2 : ℕ) ≤ T := Nat.lt_succ_iff.mp p.2.2
    have hlt : (p.1 : ℕ) < (p.2 : ℕ) := Fin.lt_def.mp (mem_timePairs.mp hp)
    have hden_pos : 0 < (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) := by
      refine Real.rpow_pos_of_pos ?_ _
      exact_mod_cast Nat.sub_pos_of_lt hlt
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have habs : |walkDisp1D φ p.1 p.2| ≤ |walkDisp1D σ₁ p.1 p.2| := by
      rw [hσ₁_disp p hp]
      exact abs_walkDisp1D_le_sub_of_pm_one hφ hij hj
    exact Real.rpow_le_rpow (abs_nonneg _) habs zero_le_two
  let k : ℕ := T / 16
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hT_le_32k : (T : ℝ) ≤ 32 * (k : ℝ) := by
    have hk_nat : T ≤ 32 * k := by dsimp only [k]; omega
    exact_mod_cast hk_nat
  let fPair : Fin k × Fin k → Fin (T + 1) × Fin (T + 1) := fun ab ↦
    (⟨ab.1.1, by omega⟩, ⟨T - ab.2.1, by omega⟩)
  let S_good : Finset (Fin (T + 1) × Fin (T + 1)) := Finset.univ.image fPair
  have hfPair_inj : Function.Injective fPair := by
    intro ab₁ ab₂ h
    have h1 := congrArg (fun p : Fin (T + 1) × Fin (T + 1) ↦ (p.1 : ℕ)) h
    have h2 := congrArg (fun p : Fin (T + 1) × Fin (T + 1) ↦ (p.2 : ℕ)) h
    dsimp only [fPair] at h1 h2
    have ha₂ : ab₂.2.1 < T := by have := ab₂.2.2; omega
    have ha₁ : ab₁.2.1 < T := by have := ab₁.2.2; omega
    ext <;> omega
  have hS_sub : S_good ⊆ timePairs T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨ab, _, rfl⟩
    rw [mem_timePairs, Fin.lt_def]
    dsimp only [fPair]
    have ha1 := ab.1.2
    have ha2 := ab.2.2
    omega
  have hS_card : S_good.card = k * k := by
    rw [Finset.card_image_of_injective Finset.univ hfPair_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hgood_gap : ∀ p ∈ S_good,
      (3 / 8 : ℝ) * (T : ℝ) ^ (1 - c) ≤ term σ₁ p - term φ p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨ab, _, rfl⟩
    have ha1 := ab.1.2
    have ha2 := ab.2.2
    set p₀ := fPair ab
    have hp₀_mem : p₀ ∈ timePairs T := hS_sub hp
    have hij : (p₀.1 : ℕ) ≤ (p₀.2 : ℕ) := by dsimp [p₀, fPair]; omega
    have hj : (p₀.2 : ℕ) ≤ T := by dsimp [p₀, fPair]; omega
    have hlag_ge_nat : T - 2 * k ≤ (p₀.2 : ℕ) - (p₀.1 : ℕ) := by dsimp [p₀, fPair]; omega
    have h2k_le : ((2 * k : ℕ) : ℝ) ≤ (T : ℝ) / 8 := by
      have hnat : 8 * (2 * k) ≤ T := by dsimp [k]; omega
      have hreal : (8 : ℝ) * ((2 * k : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hnat
      linarith
    have hlag_ge : (7 / 8 : ℝ) * (T : ℝ) ≤ (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) := by
      have hsub : T ≤ (p₀.2 : ℕ) - (p₀.1 : ℕ) + 2 * k := by omega
      have hsub_r : (T : ℝ) ≤ (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) + ((2 * k : ℕ) : ℝ) := by
        exact_mod_cast hsub
      linarith
    have hlag_le : (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) ≤ (T : ℝ) := by
      have hsub_le : (p₀.2 : ℕ) - (p₀.1 : ℕ) ≤ T := by omega
      exact_mod_cast hsub_le
    have hlag_pos : 0 < (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) := by
      have : (7 / 8 : ℝ) * (T : ℝ) > 0 := by positivity
      linarith
    have hout : |walkEndpoint1D φ - walkDisp1D φ p₀.1 p₀.2| ≤ (T : ℝ) / 8 := by
      have hdiff_eq : walkEndpoint1D φ - walkDisp1D φ p₀.1 p₀.2 =
          ∑ r ∈ Finset.univ.filter
              (fun r : Fin T ↦ ¬ ((p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ))),
            φ r := by
        rw [walkEndpoint1D_apply, walkDisp1D_apply,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun r : Fin T ↦ (p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ))]
        have hfilt : (∑ r ∈ Finset.univ.filter
            (fun r : Fin T ↦ (p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ)), φ r) =
            ∑ r : Fin T, if (p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ) then φ r else 0 := by
          rw [Finset.sum_filter]
        linarith
      rw [hdiff_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : (∑ r ∈ Finset.univ.filter
            (fun r : Fin T ↦ ¬ ((p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ))), |φ r|) =
          ((Finset.univ.filter
            (fun r : Fin T ↦ ¬ ((p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ)))).card : ℝ) := by
        have hconst : ∀ r : Fin T, |φ r| = 1 := fun r ↦ by
          rcases hφ r with h | h <;> simp [h]
        simp_rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      have hcard_tot :=
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
          (p := fun r : Fin T ↦ (p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ))
      rw [Finset.card_univ, Fintype.card_fin, card_filter_Ico_fin hij hj] at hcard_tot
      have hcard_le : (Finset.univ.filter
          (fun r : Fin T ↦ ¬ ((p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ)))).card ≤ 2 * k := by
        omega
      have hcard_r : ((Finset.univ.filter
          (fun r : Fin T ↦ ¬ ((p₀.1 : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) < (p₀.2 : ℕ)))).card : ℝ) ≤
          ((2 * k : ℕ) : ℝ) := by exact_mod_cast hcard_le
      exact hcard_r.trans h2k_le
    have hdisp_le : |walkDisp1D φ p₀.1 p₀.2| ≤ (5 / 8 : ℝ) * (T : ℝ) := by
      have htri : |walkDisp1D φ p₀.1 p₀.2| ≤
          |walkEndpoint1D φ| + |walkEndpoint1D φ - walkDisp1D φ p₀.1 p₀.2| := by
        have hsub : walkDisp1D φ p₀.1 p₀.2 =
            walkEndpoint1D φ - (walkEndpoint1D φ - walkDisp1D φ p₀.1 p₀.2) := by ring
        nth_rw 1 [hsub]
        exact abs_sub (walkEndpoint1D φ) (walkEndpoint1D φ - walkDisp1D φ p₀.1 p₀.2)
      linarith
    have hnum_ge : (3 / 8 : ℝ) * (T : ℝ) ^ 2 ≤
        |walkDisp1D σ₁ p₀.1 p₀.2| ^ (2 : ℝ) - |walkDisp1D φ p₀.1 p₀.2| ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        hσ₁_disp p₀ hp₀_mem]
      have hsq1 : ((7 / 8 : ℝ) * (T : ℝ)) ^ 2 ≤ (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlag_ge 2
      have hsq2 : |walkDisp1D φ p₀.1 p₀.2| ^ 2 ≤ ((5 / 8 : ℝ) * (T : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdisp_le 2
      linarith
    have hden_le : (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) ≤ (T : ℝ) ^ (1 + c) :=
      Real.rpow_le_rpow hlag_pos.le hlag_le (by linarith [hc.1])
    have hden_pos : 0 < (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) :=
      Real.rpow_pos_of_pos hlag_pos _
    have hTden_pos : 0 < (T : ℝ) ^ (1 + c) := Real.rpow_pos_of_pos hT_pos _
    have hdiv1 : ((3 / 8 : ℝ) * (T : ℝ) ^ 2) / (T : ℝ) ^ (1 + c) ≤
        ((3 / 8 : ℝ) * (T : ℝ) ^ 2) / (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hdiv2 : ((3 / 8 : ℝ) * (T : ℝ) ^ 2) / (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) ≤
        (|walkDisp1D σ₁ p₀.1 p₀.2| ^ (2 : ℝ) - |walkDisp1D φ p₀.1 p₀.2| ^ (2 : ℝ)) /
          (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) :=
      div_le_div_of_nonneg_right hnum_ge hden_pos.le
    have hpow_simp : ((3 / 8 : ℝ) * (T : ℝ) ^ 2) / (T : ℝ) ^ (1 + c) =
        (3 / 8 : ℝ) * (T : ℝ) ^ (1 - c) := by
      have hr2 : (T : ℝ) ^ 2 = (T : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (T : ℝ) 2).symm
      rw [mul_div_assoc, hr2, ← Real.rpow_sub hT_pos, show (2 : ℝ) - (1 + c) = 1 - c by ring]
    have hterm_eq : term σ₁ p₀ - term φ p₀ =
        (|walkDisp1D σ₁ p₀.1 p₀.2| ^ (2 : ℝ) - |walkDisp1D φ p₀.1 p₀.2| ^ (2 : ℝ)) /
          (((p₀.2 : ℕ) - (p₀.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) := by
      dsimp only [term]
      ring
    linarith [hdiv1.trans hdiv2]
  have hsum_diff : (k * k : ℝ) * ((3 / 8 : ℝ) * (T : ℝ) ^ (1 - c)) ≤
      ∑ p ∈ timePairs T, (term σ₁ p - term φ p) := by
    rw [← Finset.sum_sdiff hS_sub]
    have hrest_nonneg : 0 ≤ ∑ p ∈ timePairs T \ S_good, (term σ₁ p - term φ p) :=
      Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr (hterm_le p (Finset.sdiff_subset hp))
    have hgood_sum : (k * k : ℝ) * ((3 / 8 : ℝ) * (T : ℝ) ^ (1 - c)) ≤
        ∑ p ∈ S_good, (term σ₁ p - term φ p) := by
      calc (k * k : ℝ) * ((3 / 8 : ℝ) * (T : ℝ) ^ (1 - c))
          = (S_good.card : ℝ) * ((3 / 8 : ℝ) * (T : ℝ) ^ (1 - c)) := by
              rw [hS_card, Nat.cast_mul]
        _ = ∑ _ ∈ S_good, (3 / 8 : ℝ) * (T : ℝ) ^ (1 - c) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S_good, (term σ₁ p - term φ p) := Finset.sum_le_sum hgood_gap
    linarith
  have hk2_lb : (T : ℝ) ^ 2 / 1024 ≤ (k * k : ℝ) := by
    have hk_lb : (T : ℝ) / 32 ≤ (k : ℝ) := by linarith
    calc (T : ℝ) ^ 2 / 1024 = ((T : ℝ) / 32) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk_lb 2
      _ = (k * k : ℝ) := by ring
  have hgap : (3 * β₀ / 8192) * (T : ℝ) ^ (3 - c) ≤
      longRangeHamiltonian1D β₀ 2 (1 + c) T σ₁ - longRangeHamiltonian1D β₀ 2 (1 + c) T φ := by
    rw [longRangeHamiltonian1D_apply, longRangeHamiltonian1D_apply, ← mul_sub,
      ← Finset.sum_sub_distrib]
    have hpow_comb : (T : ℝ) ^ 2 * (T : ℝ) ^ (1 - c) = (T : ℝ) ^ (3 - c) := by
      rw [← Real.rpow_natCast (T : ℝ) 2, ← Real.rpow_add hT_pos,
        show ((2 : ℕ) : ℝ) + (1 - c) = 3 - c by ring]
    have h1 : ((T : ℝ) ^ 2 / 1024) * ((3 / 8 : ℝ) * (T : ℝ) ^ (1 - c)) ≤
        (k * k : ℝ) * ((3 / 8 : ℝ) * (T : ℝ) ^ (1 - c)) :=
      mul_le_mul_of_nonneg_right hk2_lb
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hT_pos.le (1 - c)))
    have h2 : (3 / 8192 : ℝ) * (T : ℝ) ^ (3 - c) ≤
        ∑ p ∈ timePairs T, (term σ₁ p - term φ p) := by
      calc (3 / 8192 : ℝ) * (T : ℝ) ^ (3 - c)
          = ((T : ℝ) ^ 2 / 1024) * ((3 / 8 : ℝ) * (T : ℝ) ^ (1 - c)) := by
              rw [← hpow_comb]; ring
        _ ≤ (k * k : ℝ) * ((3 / 8 : ℝ) * (T : ℝ) ^ (1 - c)) := h1
        _ ≤ ∑ p ∈ timePairs T, (term σ₁ p - term φ p) := hsum_diff
    have hmul := mul_le_mul_of_nonneg_left h2 hβ₀
    calc (3 * β₀ / 8192) * (T : ℝ) ^ (3 - c)
        = β₀ * ((3 / 8192 : ℝ) * (T : ℝ) ^ (3 - c)) := by ring
      _ ≤ β₀ * ∑ p ∈ timePairs T, (term σ₁ p - term φ p) := hmul
      _ = β₀ * ∑ p ∈ timePairs T,
            (|walkDisp1D σ₁ p.1 p.2| ^ (2 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c) -
              |walkDisp1D φ p.1 p.2| ^ (2 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ (1 + c)) := by
            rfl
  linarith

private lemma long_range_1d_quad_rademacher_pos_at {β₀ c : ℝ} (hβ₀ : 0 < β₀)
    (hc : c ∈ Set.Ioo 0 cCrit) :
    ∃ C > 0, ∀ T : ℕ, 1 ≤ T → C * (T : ℝ) ^ (1 + cCrit) ≤
      ∫ φ, (walkEndpoint1D φ) ^ 2
        ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure β₀ 2 (1 + c) T := by
  let δ : ℝ := 3 * β₀ / 8192
  have hδ : 0 < δ := by positivity
  have hc1 : c < 1 := lt_trans hc.2 cCrit_mem_Ioo.2
  have h2c : 0 < 2 - c := by linarith
  have htend : Filter.Tendsto (fun T : ℕ ↦ δ * (T : ℝ) ^ (2 - c)) Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop hδ ?_
    exact (tendsto_rpow_atTop h2c).comp tendsto_natCast_atTop_atTop
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (2 * Real.log 2))
  let T₀ : ℕ := max 32 T₁
  have hT₀_ge32 : 32 ≤ T₀ := le_max_left 32 T₁
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := by positivity
  let C : ℝ := min (1 / 8 : ℝ) ((T₀ : ℝ) ^ (-cCrit))
  have hC_pos : 0 < C := lt_min (by norm_num) (Real.rpow_pos_of_pos hT₀_pos _)
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  let P_T := Measure.pi (fun _ : Fin T ↦ TauCeti.Probability.rademacherMeasure)
  let H_T := longRangeHamiltonian1D β₀ 2 (1 + c) T
  let μ_T := longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure β₀ 2 (1 + c) T
  have hH_cone : IsGKSMonomialConeFun H_T := by
    dsimp only [H_T]
    simpa only [Nat.mul_one, Nat.cast_ofNat] using
      isGKSMonomialConeFun_longRangeHamiltonian1D_even hβ₀.le 1 (1 + c) T
  have hprob : IsProbabilityMeasure μ_T := by
    dsimp only [μ_T]
    rw [longRangeWalkMeasure1D_def]
    exact isProbabilityMeasure_gksTiltMeasure (fun _ ↦ isCompact_support_rademacherMeasure')
      hH_cone.isGKSConeFun
  by_cases hT_big : T₀ ≤ T
  · have hT32 : 32 ≤ T := le_trans hT₀_ge32 hT_big
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have hδT : 2 * Real.log 2 ≤ δ * (T : ℝ) ^ (2 - c) :=
      hT₁ T (le_trans (le_max_right 32 T₁) hT_big)
    let σ₁ : Fin T → ℝ := fun _ ↦ 1
    let Z : ℝ := ∫ y, Real.exp (H_T y) ∂P_T
    have hZ_int : Integrable (fun y ↦ Real.exp (H_T y)) P_T :=
      hH_cone.isGKSConeFun.integrable_exp_of_isCompact_support
        (fun _ ↦ isCompact_support_rademacherMeasure')
    have hZ_lb : (1 / 2 : ℝ) ^ T * Real.exp (H_T σ₁) ≤ Z := by
      have hset_int : (1 / 2 : ℝ) ^ T * Real.exp (H_T σ₁) =
          ∫ y in ({σ₁} : Set (Fin T → ℝ)), Real.exp (H_T y) ∂P_T := by
        calc (1 / 2 : ℝ) ^ T * Real.exp (H_T σ₁)
            = ∫ _ in ({σ₁} : Set (Fin T → ℝ)), Real.exp (H_T σ₁) ∂P_T := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, pi_rademacher_singleton_ones T]
          _ = ∫ y in ({σ₁} : Set (Fin T → ℝ)), Real.exp (H_T y) ∂P_T :=
                setIntegral_congr_fun (measurableSet_singleton σ₁) fun y hy ↦ by
                  rw [Set.mem_singleton_iff.mp hy]
      rw [hset_int]
      exact setIntegral_le_integral hZ_int (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
    have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) hZ_lb
    let E_small : Set (Fin T → ℝ) := {φ | |walkEndpoint1D φ| ≤ (T : ℝ) / 2}
    have hEnd_meas : Measurable (walkEndpoint1D (T := T)) := by
      rw [show (walkEndpoint1D (T := T)) = fun φ : Fin T → ℝ ↦ ∑ r : Fin T, φ r from
        funext walkEndpoint1D_apply]
      exact Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r
    have hE_meas : MeasurableSet E_small :=
      (continuous_abs.measurable.comp hEnd_meas) measurableSet_Iic
    have hμ_small_eq : μ_T.real E_small =
        (∫ φ, E_small.indicator (fun _ ↦ (1 : ℝ)) φ * Real.exp (H_T φ) ∂P_T) / Z := by
      dsimp only [μ_T, H_T, P_T, Z]
      rw [← integral_indicator_one hE_meas, longRangeWalkMeasure1D_def, integral_gksTiltMeasure]
      rfl
    have hae_bad : ∀ᵐ φ ∂P_T,
        E_small.indicator (fun _ ↦ (1 : ℝ)) φ * Real.exp (H_T φ) ≤
          Real.exp (H_T σ₁ - δ * (T : ℝ) ^ (3 - c)) := by
      filter_upwards [ae_pm_one_pi_rademacher T] with φ hφ
      by_cases hmem : φ ∈ E_small
      · rw [Set.indicator_of_mem hmem, one_mul, Real.exp_le_exp]
        exact longRangeHamiltonian1D_sub_le_of_pm_one hβ₀.le hc hT32 hφ hmem
      · rw [Set.indicator_of_notMem hmem, zero_mul]
        exact (Real.exp_pos _).le
    have hnum_ub : (∫ φ, E_small.indicator (fun _ ↦ (1 : ℝ)) φ * Real.exp (H_T φ) ∂P_T) ≤
        Real.exp (H_T σ₁ - δ * (T : ℝ) ^ (3 - c)) := by
      have hint_lhs :
          Integrable (fun φ ↦ E_small.indicator (fun _ ↦ (1 : ℝ)) φ * Real.exp (H_T φ)) P_T := by
        rw [show (fun φ ↦ E_small.indicator (fun _ ↦ (1 : ℝ)) φ * Real.exp (H_T φ)) =
            E_small.indicator (fun φ ↦ Real.exp (H_T φ)) by
          ext φ; by_cases h : φ ∈ E_small <;> simp [h]]
        exact hZ_int.indicator hE_meas
      refine (integral_mono_ae hint_lhs (integrable_const _) hae_bad).trans ?_
      rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    have hsmall_le_half : μ_T.real E_small ≤ 1 / 2 := by
      have hdiv_le : (∫ φ, E_small.indicator (fun _ ↦ (1 : ℝ)) φ * Real.exp (H_T φ) ∂P_T) / Z ≤
          Real.exp (H_T σ₁ - δ * (T : ℝ) ^ (3 - c)) / ((1 / 2 : ℝ) ^ T * Real.exp (H_T σ₁)) :=
        div_le_div₀ (Real.exp_pos _).le hnum_ub (by positivity) hZ_lb
      have hexp_simp : Real.exp (H_T σ₁ - δ * (T : ℝ) ^ (3 - c)) /
            ((1 / 2 : ℝ) ^ T * Real.exp (H_T σ₁)) =
          Real.exp ((T : ℝ) * Real.log 2 - δ * (T : ℝ) ^ (3 - c)) := by
        have h2pow : ((1 / 2 : ℝ) ^ T)⁻¹ = Real.exp ((T : ℝ) * Real.log 2) := by
          rw [one_div, inv_pow, inv_inv, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two,
            mul_comm]
        rw [sub_eq_add_neg, Real.exp_add, mul_comm ((1 / 2 : ℝ) ^ T) (Real.exp (H_T σ₁)),
          mul_div_mul_left _ _ (Real.exp_pos _).ne', div_eq_mul_inv, h2pow, ← Real.exp_add]
        ring_nf
      have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have hlog_pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have hpow_mul : (T : ℝ) * (T : ℝ) ^ (2 - c) = (T : ℝ) ^ (3 - c) := by
        rw [show (T : ℝ) * (T : ℝ) ^ (2 - c) = (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (2 - c) by
          rw [Real.rpow_one], ← Real.rpow_add hT_pos, show (1 : ℝ) + (2 - c) = 3 - c by ring]
      have hexp_arg : (T : ℝ) * Real.log 2 - δ * (T : ℝ) ^ (3 - c) ≤ -Real.log 2 := by
        have hmul : (T : ℝ) * (2 * Real.log 2) ≤ δ * ((T : ℝ) * (T : ℝ) ^ (2 - c)) := by
          calc (T : ℝ) * (2 * Real.log 2) ≤ (T : ℝ) * (δ * (T : ℝ) ^ (2 - c)) :=
                mul_le_mul_of_nonneg_left hδT hT_pos.le
            _ = δ * ((T : ℝ) * (T : ℝ) ^ (2 - c)) := by ring
        rw [hpow_mul] at hmul
        nlinarith [mul_le_mul_of_nonneg_right hT_one hlog_pos]
      rw [hμ_small_eq]
      calc (∫ φ, E_small.indicator (fun _ ↦ (1 : ℝ)) φ * Real.exp (H_T φ) ∂P_T) / Z
          ≤ Real.exp (H_T σ₁ - δ * (T : ℝ) ^ (3 - c)) / ((1 / 2 : ℝ) ^ T * Real.exp (H_T σ₁)) :=
            hdiv_le
        _ = Real.exp ((T : ℝ) * Real.log 2 - δ * (T : ℝ) ^ (3 - c)) := hexp_simp
        _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hexp_arg
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    have hbig_ge_half : (1 / 2 : ℝ) ≤ μ_T.real E_smallᶜ := by
      rw [MeasureTheory.probReal_compl_eq_one_sub hE_meas]
      linarith
    have hint_sq : Integrable (fun φ : Fin T → ℝ ↦ (walkEndpoint1D φ) ^ 2) μ_T := by
      have hae_pi : ∀ᵐ φ ∂P_T, ‖(walkEndpoint1D φ) ^ 2‖ ≤ (T : ℝ) ^ 2 := by
        filter_upwards [ae_pm_one_pi_rademacher T] with φ hφ
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [walkEndpoint1D_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∀ r : Fin T, |φ r| = 1 := fun r ↦ by rcases hφ r with h | h <;> simp [h]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          le_rfl]
      have hae_mu : ∀ᵐ φ ∂μ_T, ‖(walkEndpoint1D φ) ^ 2‖ ≤ (T : ℝ) ^ 2 := by
        dsimp only [μ_T]
        rw [longRangeWalkMeasure1D_def, gksTiltMeasure_def]
        exact withDensity_absolutelyContinuous _ _ hae_pi
      exact Integrable.of_bound (hEnd_meas.pow_const 2).aestronglyMeasurable ((T : ℝ) ^ 2) hae_mu
    have hbig_bound : (1 / 8 : ℝ) * (T : ℝ) ^ 2 ≤ ∫ φ, (walkEndpoint1D φ) ^ 2 ∂μ_T := by
      have h_ind := integral_mono ((integrable_const ((T : ℝ) ^ 2 / 4)).indicator hE_meas.compl)
        hint_sq fun φ ↦ by
        by_cases hmem : φ ∈ E_smallᶜ
        · rw [Set.indicator_of_mem hmem]
          have hgt : (T : ℝ) / 2 < |walkEndpoint1D φ| := lt_of_not_ge hmem
          have hsq : ((T : ℝ) / 2) ^ 2 ≤ (walkEndpoint1D φ) ^ 2 := by
            rw [← sq_abs (walkEndpoint1D φ)]
            exact pow_le_pow_left₀ (by positivity) hgt.le 2
          linarith
        · rw [Set.indicator_of_notMem hmem]
          exact sq_nonneg _
      rw [integral_indicator hE_meas.compl, MeasureTheory.setIntegral_const, smul_eq_mul] at h_ind
      have hmul :=
        mul_le_mul_of_nonneg_right hbig_ge_half (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ 2 / 4)
      linarith
    have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hrpow_le : (T : ℝ) ^ (1 + cCrit) ≤ (T : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (T : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hT_one (by linarith [cCrit_mem_Ioo.2] : 1 + cCrit ≤ 2)
    calc C * (T : ℝ) ^ (1 + cCrit)
        ≤ (1 / 8 : ℝ) * (T : ℝ) ^ (1 + cCrit) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hT_pos.le _)
      _ ≤ (1 / 8 : ℝ) * (T : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
      _ ≤ ∫ φ, (walkEndpoint1D φ) ^ 2 ∂μ_T := hbig_bound
  · have hT_lt : T < T₀ := lt_of_not_ge hT_big
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have hT_le_T₀ : (T : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT_lt.le
    have hge_pi : (T : ℝ) ≤ ∫ φ, (walkEndpoint1D φ) ^ 2 ∂μ_T := by
      dsimp only [μ_T]
      rw [← integral_pi_rademacher_walkEndpoint1D_sq T, longRangeWalkMeasure1D_def]
      exact gksTiltMeasure_expect_ge_pi (fun _ ↦ isCompact_support_rademacherMeasure')
        hH_cone.isGKSConeFun
        (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).isGKSConeFun
    have hpow_le : (T : ℝ) ^ cCrit ≤ (T₀ : ℝ) ^ cCrit :=
      Real.rpow_le_rpow hT_pos.le hT_le_T₀ cCrit_mem_Ioo.1.le
    have hsplit : (T : ℝ) ^ (1 + cCrit) = (T : ℝ) * (T : ℝ) ^ cCrit := by
      rw [Real.rpow_add hT_pos, Real.rpow_one]
    have hmul_le : (T₀ : ℝ) ^ (-cCrit) * (T : ℝ) ^ (1 + cCrit) ≤ (T : ℝ) := by
      rw [hsplit, Real.rpow_neg hT₀_pos.le, ← mul_assoc, mul_comm ((T₀ : ℝ) ^ cCrit)⁻¹ (T : ℝ),
        mul_assoc]
      calc (T : ℝ) * (((T₀ : ℝ) ^ cCrit)⁻¹ * (T : ℝ) ^ cCrit)
          ≤ (T : ℝ) * (((T₀ : ℝ) ^ cCrit)⁻¹ * (T₀ : ℝ) ^ cCrit) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr (Real.rpow_nonneg hT₀_pos.le _)))
              hT_pos.le
        _ = (T : ℝ) := by
            rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hT₀_pos _).ne', mul_one]
    calc C * (T : ℝ) ^ (1 + cCrit)
        ≤ (T₀ : ℝ) ^ (-cCrit) * (T : ℝ) ^ (1 + cCrit) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hT_pos.le _)
      _ ≤ (T : ℝ) := hmul_le
      _ ≤ ∫ φ, (walkEndpoint1D φ) ^ 2 ∂μ_T := hge_pi

/-- **Uniform 1D quadratic superdiffusive lower bound for arbitrary positive coupling**: for every
positive lower coupling threshold `0 < β₀` and decay offset `c ∈ (0, cCrit)`, there exists a single
constant `C > 0` holding uniformly for all `β₀ ≤ β` and `T ≥ 1` such that
`C * T ^ (1 + cCrit) ≤ E[(walkEndpoint1D φ) ^ 2]` under
`longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure β 2 (1 + c) T`. -/
theorem long_range_1d_quad_rademacher_pos {β₀ c : ℝ} (hβ₀ : 0 < β₀) (hc : c ∈ Set.Ioo 0 cCrit) :
    ∃ C > 0, ∀ {β : ℝ}, β₀ ≤ β → ∀ T : ℕ, 1 ≤ T → C * (T : ℝ) ^ (1 + cCrit) ≤
      ∫ φ, (walkEndpoint1D φ) ^ 2
        ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure β 2 (1 + c) T := by
  obtain ⟨C, hC_pos, hbase⟩ := long_range_1d_quad_rademacher_pos_at hβ₀ hc
  refine ⟨C, hC_pos, fun {β} hβ T hT ↦ (hbase T hT).trans ?_⟩
  have hH₁ : IsGKSMonomialConeFun (longRangeHamiltonian1D β₀ 2 (1 + c) T) := by
    simpa using isGKSMonomialConeFun_longRangeHamiltonian1D_even hβ₀.le 1 (1 + c) T
  have hHdiff : IsGKSMonomialConeFun
      (fun φ ↦ longRangeHamiltonian1D β 2 (1 + c) T φ -
        longRangeHamiltonian1D β₀ 2 (1 + c) T φ) := by
    have heq : (fun φ ↦ longRangeHamiltonian1D β 2 (1 + c) T φ -
          longRangeHamiltonian1D β₀ 2 (1 + c) T φ) =
        longRangeHamiltonian1D (β - β₀) 2 (1 + c) T := by
      ext φ; simp only [longRangeHamiltonian1D_apply]; ring
    rw [heq]
    simpa using isGKSMonomialConeFun_longRangeHamiltonian1D_even (sub_nonneg.mpr hβ) 1 (1 + c) T
  rw [longRangeWalkMeasure1D_def, longRangeWalkMeasure1D_def]
  exact gksTiltMeasure_expect_mono (fun _ ↦ isCompact_support_rademacherMeasure')
    hH₁.isGKSConeFun hHdiff.isGKSConeFun
    (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).isGKSConeFun

private lemma integral_longRange1D_scaledRademacher (a : ℝ) (ha : 0 < a) (α : ℝ) (hα : 0 ≤ α)
    (k : ℕ) (ξ : ℝ) (T : ℕ) :
    ∫ ψ, (walkEndpoint1D ψ) ^ 2
        ∂longRangeWalkMeasure1D (scaledRademacherMeasure a) α ((2 * k : ℕ) : ℝ) ξ T =
      a ^ 2 * ∫ σ, (walkEndpoint1D σ) ^ 2
        ∂longRangeWalkMeasure1D TauCeti.Probability.rademacherMeasure (α * a ^ (2 * k))
          ((2 * k : ℕ) : ℝ) ξ T := by
  rw [longRangeWalkMeasure1D_def, longRangeWalkMeasure1D_def,
    integral_gksTiltMeasure_scaledRademacher a
      (isGKSMonomialConeFun_longRangeHamiltonian1D_even hα k ξ T).measurable
      (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2).measurable]
  have hH_scale : (fun σ : Fin T → ℝ ↦
      longRangeHamiltonian1D α ((2 * k : ℕ) : ℝ) ξ T (fun r ↦ a * σ r)) =
      longRangeHamiltonian1D (α * a ^ (2 * k)) ((2 * k : ℕ) : ℝ) ξ T := by
    ext σ
    simp only [longRangeHamiltonian1D_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hdisp_scale : walkDisp1D (fun r ↦ a * σ r) p.1 p.2 = a * walkDisp1D σ p.1 p.2 := by
      simp only [walkDisp1D_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
    rw [hdisp_scale, abs_mul, abs_of_pos ha, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
    ring
  rw [hH_scale, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
  have hend_scale : walkEndpoint1D (fun r ↦ a * σ r) = a * walkEndpoint1D σ := by
    simp only [walkEndpoint1D_apply, Finset.mul_sum]
  dsimp only
  rw [hend_scale, mul_pow]

/-- **Superdiffusive behavior for long-range self-repelling product random walks**: for any
symmetric, compactly supported single-coordinate probability measure `ν ≠ Measure.dirac 0`,
dimension `1 ≤ d`, even interaction exponent `γ = 2 * k` (`1 ≤ k`), and decay offset
`c ∈ (0, cCrit)` (`ξ = k + c`), there exists a constant `C > 0` holding uniformly for all
`alphaStar c ≤ α` and all horizons `T ≥ 1` such that
`C * T ^ (1 + cCrit) ≤ E[‖x_T‖ ^ 2]` under `longRangeWalkMeasure ν α (2 * k) (k + c) T d`. -/
theorem long_range_superdiffusive_behavior {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) :
    ∃ C > 0, ∀ {α : ℝ}, alphaStar c ≤ α → ∀ T : ℕ, 1 ≤ T → C * (T : ℝ) ^ (1 + cCrit) ≤
      ∫ φ, ‖walkEndpoint φ‖ ^ 2
        ∂longRangeWalkMeasure ν α ((2 * k : ℕ) : ℝ) ((k : ℝ) + c) T d := by
  obtain ⟨a, ha, hwells⟩ := wells_inequality_longRangeWalk hsupp hne
  let β₀ : ℝ := alphaStar c * a ^ (2 * k)
  have hβ₀ : 0 < β₀ := mul_pos (alphaStar_pos hc) (pow_pos ha (2 * k))
  obtain ⟨C₀, hC₀_pos, h1d⟩ := long_range_1d_quad_rademacher_pos hβ₀ hc
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨(d : ℝ) * (a ^ 2 * C₀), mul_pos hd_pos (mul_pos (sq_pos_of_pos ha) hC₀_pos),
    fun {α} hα T hT ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le (alphaStar_pos hc) hα
  have hβ : β₀ ≤ α * a ^ (2 * k) := mul_le_mul_of_nonneg_right hα (pow_nonneg ha.le _)
  have h1 := mul_le_mul_of_nonneg_left
    ((h1d hβ T hT).trans (gamma_two_suffices hk (mul_nonneg hα_pos.le (pow_nonneg ha.le _)) c T))
    (sq_nonneg a)
  rw [← integral_longRange1D_scaledRademacher a ha α hα_pos.le k ((k : ℝ) + c) T] at h1
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (hwells hα_pos.le k ((k : ℝ) + c) T)) hd_pos.le
  linarith [oneDim_suffices_longRange hsupp hα_pos.le k ((k : ℝ) + c) T d,
    show (d : ℝ) * (a ^ 2 * C₀) * (T : ℝ) ^ (1 + cCrit) =
      (d : ℝ) * (a ^ 2 * (C₀ * (T : ℝ) ^ (1 + cCrit))) by ring]

/-- **Dyadic-recursion superdiffusive bound with Wells rescaling**: for any symmetric, compactly
supported single-coordinate probability measure `ν ≠ Measure.dirac 0`, dimension `1 ≤ d`, and
decay offset `c ∈ (0, cCrit)`, there exist a Wells scale `a > 0` and a constant `C > 0`
(uniform in `k ≥ 1`, `α`, and `T ≥ 1`) such that whenever `1 ≤ k` and
`a ^ (-(2 * k : ℝ)) * alphaStar c ≤ α`, `C * T ^ (1 + cCrit) ≤ E[‖x_T‖ ^ 2]` under
`longRangeWalkMeasure ν α (2 * k) (k + c) T d`. -/
theorem long_range_superdiffusive_behavior_wells_dyadic {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0)
    {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : c ∈ Set.Ioo 0 cCrit) :
    ∃ a > 0, ∃ C > 0, ∀ {k : ℕ}, 1 ≤ k → ∀ {α : ℝ}, a ^ (-(2 * k : ℝ)) * alphaStar c ≤ α →
      ∀ T : ℕ, 1 ≤ T → C * (T : ℝ) ^ (1 + cCrit) ≤
        ∫ φ, ‖walkEndpoint φ‖ ^ 2
          ∂longRangeWalkMeasure ν α ((2 * k : ℕ) : ℝ) ((k : ℝ) + c) T d := by
  obtain ⟨a, ha, hwells⟩ := wells_inequality_longRangeWalk hsupp hne
  obtain ⟨C₀, hC₀_pos, h1d⟩ := long_range_superdiffusive_behavior_1d_quad hc
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨a, ha, (d : ℝ) * (a ^ 2 * C₀), mul_pos hd_pos (mul_pos (sq_pos_of_pos ha) hC₀_pos),
    fun {k} hk {α} hα T hT ↦ ?_⟩
  have hpow_pos : 0 < a ^ (2 * k) := pow_pos ha (2 * k)
  have hinv_eq : a ^ (-(2 * k : ℝ)) = (a ^ (2 * k))⁻¹ := by
    rw [Real.rpow_neg ha.le]; norm_cast
  have hα_eff : alphaStar c ≤ α * a ^ (2 * k) := by
    rw [hinv_eq] at hα
    exact le_trans
      (by rw [mul_comm _ (alphaStar c), mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one])
      (mul_le_mul_of_nonneg_right hα hpow_pos.le)
  have hα_pos : 0 < α :=
    lt_of_lt_of_le (mul_pos (by rw [hinv_eq]; positivity) (alphaStar_pos hc)) hα
  have h1 := mul_le_mul_of_nonneg_left
    ((h1d hα_eff T hT).trans (gamma_two_suffices hk (mul_nonneg hα_pos.le hpow_pos.le) c T))
    (sq_nonneg a)
  rw [← integral_longRange1D_scaledRademacher a ha α hα_pos.le k ((k : ℝ) + c) T] at h1
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (hwells hα_pos.le k ((k : ℝ) + c) T)) hd_pos.le
  linarith [oneDim_suffices_longRange hsupp hα_pos.le k ((k : ℝ) + c) T d,
    show (d : ℝ) * (a ^ 2 * C₀) * (T : ℝ) ^ (1 + cCrit) =
      (d : ℝ) * (a ^ 2 * (C₀ * (T : ℝ) ^ (1 + cCrit))) by ring]

end Papers.arxiv_2602_14497
