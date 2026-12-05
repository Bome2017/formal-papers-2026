module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02298.Defs
public import Papers.arxiv_2605_02298.Fig2GridBounds
import Mathlib.Tactic

/-!
# Figures 1–2 Concrete Permuton, Pattern Densities, and Exact `D_8(μ) = 1/8` Evaluation

This module constructs the concrete mixture permuton `μ` depicted in Figure 1 and Figure 2 of
Balázs Maga, *On the approximation of permutons* — placing mass `1/2` along the lower-left
diagonal segment `{(t, t) : t ∈ [0, 1/2]}` and mass `1/2` uniformly on the upper-right square
`[1/2, 1]^2` — together with the Introduction pattern-density examples (`t(132, 15342) = 5/10`
and `t(132, μ) = 5/24`) and the concrete `8 × 8` permutations `π = 12348765` and `π' = 12345768`
depicted in Figure 2. All declarations are proved under standard Lean axioms.

In addition to verifying the discrepancy `1/8` on the TikZ green rectangle `[1/2, 3/4]^2` and the
larger discrepancy `5/32 > 1/8` on `[1/16, 3/4]^2` for `π = 12348765`, we prove the exact
evaluations `d_□(μ, μ_{π'}) = 1/8` and `D_8(μ) = 1/8 ≠ 3/32`, repairing the caption claims
`d_□(μ, π̂) = 1/8` and `D_8(μ) = 3/32`.

## Main declarations

* `Papers.«arxiv-2605.02298».fig1Measure` / `fig1Permuton`: the concrete Figure 1 & Figure 2
  mixture permuton `μ = (1/2) μ_diag + (1/2) μ_indep` on `[0, 1]^2`.
* `Papers.«arxiv-2605.02298».fig1Permuton_real_rect`: closed-form rectangle mass formula for
  `fig1Permuton`.
* `Papers.«arxiv-2605.02298».fig2Pi`: the Figure 2 permutation `π = 12348765`
  (`Equiv.Perm (Fin 8)`).
* `Papers.«arxiv-2605.02298».fig2_tikzGreenRect_discrepancy_eq`: exact discrepancy `1/8` on the
  Figure 2 TikZ green rectangle `[1/2, 3/4]^2`.
* `Papers.«arxiv-2605.02298».fig2_greenRect_discrepancy_eq`: exact discrepancy `5/32` on the
  extended rectangle `[1/16, 3/4]^2`, whence `d_□(μ, μ_π) > 1/8` (`fig2_pi_rectDist_gt`).
* `Papers.«arxiv-2605.02298».fig2_piPrime_rectDist_eq`: exact evaluation `d_□(μ, μ_{π'}) = 1/8`.
* `Papers.«arxiv-2605.02298».permApproxError_eight_fig1Permuton_eq`: exact evaluation
  `D_8(fig1Permuton) = 1/8`.
* `Papers.«arxiv-2605.02298».permApproxError_eight_fig1Permuton_ne`: `D_8(fig1Permuton) ≠ 3/32`.
* `Papers.«arxiv-2605.02298».patternDensity_132_15342` and
  `Papers.«arxiv-2605.02298».sampledPermLaw_fig1Permuton_132`: Introduction pattern-density
  evaluations `t(132, 15342) = 5/10` and `t(132, fig1Permuton) = 5/24`.

## Source correspondence

* Section 1 & Figure 1 (`t(132, 15342) = 5/10`, `t(132, μ) = 5/24`) -> `fig1Measure`,
  `fig1Permuton`, `fig1Permuton_real_rect`, `patternDensity_132_15342`,
  `sampledPermLaw_fig1Permuton_132`
* Figure 2 (`π = 12348765`, `π' = 12345768`) -> `fig2Pi`, `fig2PiPrime`,
  `fig2_tikzGreenRect_discrepancy_eq`, `fig2_greenRect_discrepancy_eq`, `fig2_pi_rectDist_gt`,
  `fig2_piPrime_rectDist_eq`, `permApproxError_eight_fig1Permuton_eq`

## Formalization notes

* **Figure 2 caption (`arXiv:2605.02298v1`, Section 1.1, p. 3)**:
  1. For `π = 12348765`, while the TikZ green rectangle `[1/2, 3/4]^2` has discrepancy `1/8`
     (`fig2_tikzGreenRect_discrepancy_eq`), the extended rectangle `[1/16, 3/4]^2` has `μ`-mass
     `9/16` and `π̂`-mass `13/32`, giving discrepancy `5/32 > 1/8` (`fig2_greenRect_discrepancy_eq`,
     `fig2_pi_rectDist_gt`).
  2. For `π' = 12345768`, the caption states `D_8(μ) = 3/32`. On `[5/8, 7/8]^2`, `fig1Permuton` has
     mass `1/8` while `π̂'` has mass `2/8 = 1/4`, giving discrepancy `1/8`; moreover every
     `σ ∈ S_8` satisfies `d_□(fig1Permuton, σ̂) ≥ 1/8`, so `d_□(μ, π̂') = D_8(μ) = 1/8`
     (`fig2_piPrime_rectDist_eq`, `permApproxError_eight_fig1Permuton_eq`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2605_02298

/-- Underlying measure of the mixture permuton `μ`: mass `1/2` pushed forward from
`unitUniformMeasure` along `u ↦ (u/2, u/2)` on `[0, 1/2]^2`, plus mass `1/2` pushed forward from
`Permuton.indep` along `(x, y) ↦ (1/2 + x/2, 1/2 + y/2)` on `[1/2, 1]^2`. -/
noncomputable def fig1Measure : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / 2 : ℝ) •
      (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ (u / 2, u / 2))) +
    ENNReal.ofReal (1 / 2 : ℝ) •
      (ProbabilityTheory.Permuton.indep.toMeasure.map
        (fun p : ℝ × ℝ ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2)))

/-- Definitional unfolding of `fig1Measure`. -/
theorem fig1Measure_def :
    fig1Measure =
      ENNReal.ofReal (1 / 2 : ℝ) •
          (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ (u / 2, u / 2))) +
        ENNReal.ofReal (1 / 2 : ℝ) •
          (ProbabilityTheory.Permuton.indep.toMeasure.map
            (fun p : ℝ × ℝ ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2))) := by
  rfl

private lemma finset_sum_measure_apply_ex {ι : Type*} {α : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma half_smul_halves_eq_unitUniform :
    ENNReal.ofReal (1 / 2 : ℝ) •
        (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ u / 2)) +
      ENNReal.ofReal (1 / 2 : ℝ) •
        (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ 1 / 2 + u / 2)) =
      ProbabilityTheory.unitUniformMeasure := by
  let idPerm : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  let ν0 := ProbabilityTheory.Permuton.indep
  have hperm := ProbabilityTheory.isPermuton_iff.mp
    (isPermuton_rescaledPermMeasure idPerm (fun _ ↦ ν0))
  have hfst : (rescaledPermMeasure idPerm (fun _ ↦ ν0)).fst =
      ENNReal.ofReal (1 / 2 : ℝ) •
          (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ u / 2)) +
        ENNReal.ofReal (1 / 2 : ℝ) •
          (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ 1 / 2 + u / 2)) := by
    ext s hs
    rw [Measure.fst, Measure.map_apply measurable_fst hs, rescaledPermMeasure_def,
      finset_sum_measure_apply_ex, Fin.sum_univ_two, add_apply, smul_apply, smul_apply,
      smul_apply, smul_apply]
    have hp (i : Fin 2) :
        (ν0.toMeasure.map (fun p : ℝ × ℝ ↦
          (((i : ℝ) + p.1) / (2 : ℕ), (((idPerm i : ℕ) : ℝ) + p.2) / (2 : ℕ))))
          (Prod.fst ⁻¹' s) =
          (ProbabilityTheory.unitUniformMeasure.map
            (fun u : ℝ ↦ ((i : ℝ) + u) / 2)) s := by
      rw [Measure.map_apply (by fun_prop) (measurable_fst hs),
        Measure.map_apply (by fun_prop) hs]
      have hpre :
          (fun p : ℝ × ℝ ↦
            (((i : ℝ) + p.1) / (2 : ℕ), (((idPerm i : ℕ) : ℝ) + p.2) / (2 : ℕ))) ⁻¹'
              (Prod.fst ⁻¹' s) =
          Prod.fst ⁻¹' ((fun u : ℝ ↦ ((i : ℝ) + u) / 2) ⁻¹' s) := by
        ext ⟨x, y⟩
        norm_num
      rw [hpre, ← Measure.map_apply measurable_fst (hs.preimage (by fun_prop))]
      change ν0.toMeasure.fst _ = _
      rw [ν0.fst_toMeasure]
    have hmap1 : (fun u : ℝ ↦ (1 + u) / 2) = fun u : ℝ ↦ 1 / 2 + u / 2 := by ext u; ring
    have hhalf_coe : ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf_coe, hp 0, hp 1]
    norm_num [hmap1]
  rw [← hfst, hperm.1]

/-- `fig1Measure` is a permuton (`IsPermuton`). -/
theorem isPermuton_fig1Measure : ProbabilityTheory.IsPermuton fig1Measure := by
  rw [ProbabilityTheory.isPermuton_iff]
  have hf1 : Measurable (fun u : ℝ ↦ (u / 2, u / 2)) := by fun_prop
  have hf2 : Measurable (fun p : ℝ × ℝ ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2)) := by fun_prop
  have hhalf := half_smul_halves_eq_unitUniform
  have hfst : fig1Measure.fst = ProbabilityTheory.unitUniformMeasure := by
    refine Eq.trans ?_ hhalf
    ext s hs
    rw [Measure.fst, fig1Measure_def, Measure.map_apply measurable_fst hs,
      add_apply, smul_apply, smul_apply,
      Measure.map_apply hf1 (measurable_fst hs),
      Measure.map_apply hf2 (measurable_fst hs),
      add_apply, smul_apply, smul_apply,
      Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs]
    have hpre2 : (fun p : ℝ × ℝ ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2)) ⁻¹' (Prod.fst ⁻¹' s) =
        Prod.fst ⁻¹' ((fun u : ℝ ↦ 1 / 2 + u / 2) ⁻¹' s) := rfl
    rw [hpre2, ← Measure.map_apply measurable_fst (hs.preimage (by fun_prop))]
    change _ + ENNReal.ofReal (1 / 2) • ProbabilityTheory.Permuton.indep.toMeasure.fst _ = _
    rw [ProbabilityTheory.Permuton.fst_toMeasure]
    rfl
  have hsnd : fig1Measure.snd = ProbabilityTheory.unitUniformMeasure := by
    refine Eq.trans ?_ hhalf
    ext s hs
    rw [Measure.snd, fig1Measure_def, Measure.map_apply measurable_snd hs,
      add_apply, smul_apply, smul_apply,
      Measure.map_apply hf1 (measurable_snd hs),
      Measure.map_apply hf2 (measurable_snd hs),
      add_apply, smul_apply, smul_apply,
      Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs]
    have hpre2 : (fun p : ℝ × ℝ ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2)) ⁻¹' (Prod.snd ⁻¹' s) =
        Prod.snd ⁻¹' ((fun u : ℝ ↦ 1 / 2 + u / 2) ⁻¹' s) := rfl
    rw [hpre2, ← Measure.map_apply measurable_snd (hs.preimage (by fun_prop))]
    change _ + ENNReal.ofReal (1 / 2) • ProbabilityTheory.Permuton.indep.toMeasure.snd _ = _
    rw [ProbabilityTheory.Permuton.snd_toMeasure]
    rfl
  exact ⟨hfst, hsnd⟩

/-- Concrete mixture permuton `μ` placing mass `1/2` on the diagonal segment
`{(t, t) : t ∈ [0, 1/2]}` and mass `1/2` uniformly on `[1/2, 1]^2`. -/
noncomputable def fig1Permuton : ProbabilityTheory.Permuton where
  toMeasure := fig1Measure
  isPermuton' := isPermuton_fig1Measure

/-- Definitional unfolding of `fig1Permuton`. -/
@[simp, grind =]
theorem toMeasure_fig1Permuton : fig1Permuton.toMeasure = fig1Measure := by rfl

private lemma unitUniformMeasure_real_Icc (a b : ℝ) :
    ProbabilityTheory.unitUniformMeasure.real (Set.Icc a b) =
      max 0 (min b 1 - max a 0) := by
  rw [measureReal_def, ProbabilityTheory.unitUniformMeasure_def,
    Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (max a 0) (min b 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]
    tauto
  rw [hinter, Real.volume_Icc]
  rcases le_total (max a 0) (min b 1) with h | h
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h)]
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h), ENNReal.toReal_zero,
      max_eq_left (sub_nonpos.mpr h)]

private lemma diag_piece_real_rect {a b c d : ℝ} :
    (ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ (u / 2, u / 2))).real
        (Set.Icc a b ×ˢ Set.Icc c d) =
      2 * max 0 (min (min b d) (1 / 2) - max (max a c) 0) := by
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Icc.prod measurableSet_Icc)]
  have hpre : (fun u : ℝ ↦ (u / 2, u / 2)) ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) =
      Set.Icc (2 * max a c) (2 * min b d) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
      have hac : max a c ≤ u / 2 := max_le ha hc
      have hbd : u / 2 ≤ min b d := le_min hb hd
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hac, hbd⟩
      have ha : 2 * a ≤ u := (mul_le_mul_of_nonneg_left (le_max_left a c) (by norm_num)).trans hac
      have hc : 2 * c ≤ u := (mul_le_mul_of_nonneg_left (le_max_right a c) (by norm_num)).trans hac
      have hb : u ≤ 2 * b := hbd.trans (mul_le_mul_of_nonneg_left (min_le_left b d) (by norm_num))
      have hd : u ≤ 2 * d := hbd.trans (mul_le_mul_of_nonneg_left (min_le_right b d) (by norm_num))
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hpre, unitUniformMeasure_real_Icc]
  have hmax : max (2 * max a c) 0 = 2 * max (max a c) 0 := by
    rcases le_total (max a c) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_right (by linarith), mul_zero]
    · rw [max_eq_left h0, max_eq_left (by linarith)]
  have hmin : min (2 * min b d) 1 = 2 * min (min b d) (1 / 2) := by
    rcases le_total (min b d) (1 / 2) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by linarith)]
    · rw [min_eq_right h1, min_eq_right (by linarith)]; ring
  rw [hmax, hmin]
  rcases le_total (max (max a c) 0) (min (min b d) (1 / 2)) with h2 | h2
  · rw [max_eq_right (sub_nonneg.mpr h2), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (sub_nonpos.mpr h2), max_eq_left (by linarith), mul_zero]

private lemma indep_piece_real_rect {a b c d : ℝ} :
    (ProbabilityTheory.Permuton.indep.toMeasure.map
          (fun p : ℝ × ℝ ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2))).real
        (Set.Icc a b ×ˢ Set.Icc c d) =
      4 * max 0 (min b 1 - max a (1 / 2)) * max 0 (min d 1 - max c (1 / 2)) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2)) := by fun_prop
  rw [map_measureReal_apply hm (measurableSet_Icc.prod measurableSet_Icc)]
  have hpre : (fun p : ℝ × ℝ ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2)) ⁻¹'
      (Set.Icc a b ×ˢ Set.Icc c d) =
      Set.Icc (2 * (a - 1 / 2)) (2 * (b - 1 / 2)) ×ˢ
        Set.Icc (2 * (c - 1 / 2)) (2 * (d - 1 / 2)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
    constructor <;> rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hpre, ProbabilityTheory.Permuton.indep_def, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    unitUniformMeasure_real_Icc, unitUniformMeasure_real_Icc]
  have h1d (u v : ℝ) :
      max 0 (min (2 * (v - 1 / 2)) 1 - max (2 * (u - 1 / 2)) 0) =
        2 * max 0 (min v 1 - max u (1 / 2)) := by
    have hmax : max (2 * (u - 1 / 2)) 0 = 2 * (max u (1 / 2) - 1 / 2) := by
      rcases le_total u (1 / 2) with hu | hu
      · rw [max_eq_right hu, max_eq_right (by linarith)]; ring
      · rw [max_eq_left hu, max_eq_left (by linarith)]
    have hmin : min (2 * (v - 1 / 2)) 1 = 2 * (min v 1 - 1 / 2) := by
      rcases le_total v 1 with hv | hv
      · rw [min_eq_left hv, min_eq_left (by linarith)]
      · rw [min_eq_right hv, min_eq_right (by linarith)]; ring
    rw [hmax, hmin]
    rcases le_total (max u (1 / 2)) (min v 1) with huv | huv
    · rw [max_eq_right (by linarith), max_eq_right (sub_nonneg.mpr huv)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (sub_nonpos.mpr huv), mul_zero]
  rw [h1d a b, h1d c d]
  ring

/-- Exact closed-form evaluation of `fig1Permuton.toMeasure.real ([a, b] × [c, d])` for `a ≤ b`
and `c ≤ d`. -/
theorem fig1Permuton_real_rect {a b c d : ℝ} (_hab : a ≤ b) (_hcd : c ≤ d) :
    fig1Permuton.toMeasure.real (Set.Icc a b ×ˢ Set.Icc c d) =
      max 0 (min (min b d) (1 / 2) - max (max a c) 0) +
        2 * max 0 (min b 1 - max a (1 / 2)) * max 0 (min d 1 - max c (1 / 2)) := by
  rw [toMeasure_fig1Permuton, fig1Measure_def, measureReal_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ← measureReal_def, ← measureReal_def, diag_piece_real_rect, indep_piece_real_rect]
  ring

private lemma empiricalPermuton_real_rect {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    {a b c d : ℝ} (_hab : a ≤ b) (_hcd : c ≤ d) :
    (ProbabilityTheory.empiricalPermuton π).toMeasure.real (Set.Icc a b ×ˢ Set.Icc c d) =
      (n : ℝ) * ∑ i : Fin n,
        max 0 (min b (((i : ℝ) + 1) / (n : ℝ)) - max a ((i : ℝ) / (n : ℝ))) *
          max 0 (min d ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) - max c (((π i : ℕ) : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [ProbabilityTheory.toMeasure_empiricalPermuton,
    ProbabilityTheory.empiricalPermutonMeasure_def, measureReal_def, finset_sum_measure_apply_ex]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (ENNReal.ofReal (n : ℝ) •
        volume.restrict (ProbabilityTheory.empiricalCell n i (π i)))
        (Set.Icc a b ×ˢ Set.Icc c d) ≠ ⊤ := fun i _ ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((measure_mono Set.inter_subset_right).trans_lt (by
        rw [ProbabilityTheory.volume_empiricalCell]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  rw [ENNReal.toReal_sum hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn_pos.le,
    Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
    ProbabilityTheory.empiricalCell_def, Set.prod_inter_prod, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have h1d (u v p q : ℝ) :
      volume.real (Set.Icc u v ∩ Set.Icc p q) = max 0 (min v q - max u p) := by
    have hinter : Set.Icc u v ∩ Set.Icc p q = Set.Icc (max u p) (min v q) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]; tauto
    rw [hinter, measureReal_def, Real.volume_Icc]
    rcases le_total (max u p) (min v q) with h | h
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr h)]
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h), ENNReal.toReal_zero,
        max_eq_left (sub_nonpos.mpr h)]
  rw [h1d a b _ _, h1d c d _ _]

/-- Concrete permutation `π = 12348765` (0-indexed `![0, 1, 2, 3, 7, 6, 5, 4]`). -/
@[expose] def fig2Pi : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 2, 3, 7, 6, 5, 4]
  invFun := ![0, 1, 2, 3, 7, 6, 5, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Evaluation of `fig2Pi` on `Fin 8`. -/
@[simp, grind =]
theorem fig2Pi_apply (i : Fin 8) : fig2Pi i = ![0, 1, 2, 3, 7, 6, 5, 4] i := rfl

/-- Exact discrepancy `1/8` between `fig1Permuton` and `empiricalPermuton fig2Pi` on the
TikZ green rectangle `[1/2, 3/4]^2` (`1/8 - 0 = 1/8`). -/
theorem fig2_tikzGreenRect_discrepancy_eq :
    |fig1Permuton.toMeasure.real (Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 4)) -
      (ProbabilityTheory.empiricalPermuton fig2Pi).toMeasure.real
        (Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 4))| =
      1 / 8 := by
  have hfig :
      fig1Permuton.toMeasure.real
          (Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 4)) = 1 / 8 := by
    rw [fig1Permuton_real_rect (by norm_num) (by norm_num)]
    norm_num
  have hemp :
      (ProbabilityTheory.empiricalPermuton fig2Pi).toMeasure.real
          (Set.Icc (1 / 2 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 4)) = 0 := by
    rw [empiricalPermuton_real_rect fig2Pi (by norm_num) (by norm_num), Fin.sum_univ_eight]
    simp
    norm_num
  rw [hfig, hemp]
  norm_num

/-- Exact discrepancy `5/32` between `fig1Permuton` and `empiricalPermuton fig2Pi` on the
extended test rectangle `[1/16, 3/4]^2` (`9/16 - 13/32 = 5/32`). -/
theorem fig2_greenRect_discrepancy_eq :
    |fig1Permuton.toMeasure.real (Set.Icc (1 / 16 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 16 : ℝ) (3 / 4)) -
      (ProbabilityTheory.empiricalPermuton fig2Pi).toMeasure.real
        (Set.Icc (1 / 16 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 16 : ℝ) (3 / 4))| =
      5 / 32 := by
  have hfig :
      fig1Permuton.toMeasure.real (Set.Icc (1 / 16 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 16 : ℝ) (3 / 4)) =
        9 / 16 := by
    rw [fig1Permuton_real_rect (by norm_num) (by norm_num)]
    norm_num
  have hemp :
      (ProbabilityTheory.empiricalPermuton fig2Pi).toMeasure.real
          (Set.Icc (1 / 16 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 16 : ℝ) (3 / 4)) = 13 / 32 := by
    rw [empiricalPermuton_real_rect fig2Pi (by norm_num) (by norm_num), Fin.sum_univ_eight]
    simp
    norm_num
  rw [hfig, hemp]
  norm_num

/-- Strict lower bound `d_□(fig1Permuton, empiricalPermuton fig2Pi) > 1 / 8`. -/
theorem fig2_pi_rectDist_gt :
    (1 / 8 : ℝ) <
      rectDist fig1Permuton.toMeasure (ProbabilityTheory.empiricalPermuton fig2Pi).toMeasure := by
  have hle := abs_measureReal_rect_sub_le_rectDist fig1Permuton.toMeasure
    (ProbabilityTheory.empiricalPermuton fig2Pi).toMeasure
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (1 / 16 : ℝ) ≤ 3 / 4) (by norm_num : (1 / 16 : ℝ) ≤ 3 / 4)
  change |fig1Permuton.toMeasure.real
      (Set.Icc (1 / 16 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 16 : ℝ) (3 / 4)) -
    (ProbabilityTheory.empiricalPermuton fig2Pi).toMeasure.real
      (Set.Icc (1 / 16 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 16 : ℝ) (3 / 4))| ≤ _ at hle
  rw [fig2_greenRect_discrepancy_eq] at hle
  linarith

/-- Lower bound `1 / 8 ≤ d_□(fig1Permuton, empiricalPermuton fig2PiPrime)` witnessed on
`[5/8, 7/8] × [5/8, 7/8]`. -/
theorem fig2_piPrime_rectDist_ge :
    (1 / 8 : ℝ) ≤
      rectDist fig1Permuton.toMeasure
        (ProbabilityTheory.empiricalPermuton fig2PiPrime).toMeasure := by
  have hfig :
      fig1Permuton.toMeasure.real (Set.Icc (5 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc (5 / 8 : ℝ) (7 / 8)) =
        1 / 8 := by
    rw [fig1Permuton_real_rect (by norm_num) (by norm_num)]
    norm_num
  have hemp :
      (ProbabilityTheory.empiricalPermuton fig2PiPrime).toMeasure.real
          (Set.Icc (5 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc (5 / 8 : ℝ) (7 / 8)) = 1 / 4 := by
    rw [empiricalPermuton_real_rect fig2PiPrime (by norm_num) (by norm_num), Fin.sum_univ_eight]
    simp
    norm_num
  have hle := abs_measureReal_rect_sub_le_rectDist fig1Permuton.toMeasure
    (ProbabilityTheory.empiricalPermuton fig2PiPrime).toMeasure
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (5 / 8 : ℝ) ≤ 7 / 8) (by norm_num : (5 / 8 : ℝ) ≤ 7 / 8)
  change |fig1Permuton.toMeasure.real (Set.Icc (5 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc (5 / 8 : ℝ) (7 / 8)) -
    (ProbabilityTheory.empiricalPermuton fig2PiPrime).toMeasure.real
      (Set.Icc (5 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc (5 / 8 : ℝ) (7 / 8))| ≤ _ at hle
  rw [hfig, hemp] at hle
  have hval : |(1 / 8 : ℝ) - 1 / 4| = 1 / 8 := by norm_num
  rwa [hval] at hle

/-- Every permutation `σ : Equiv.Perm (Fin 8)` satisfies
`1 / 8 ≤ d_□(fig1Permuton, empiricalPermuton σ)`. -/
private lemma fig1Permuton_rectDist_ge_one_eighth (σ : Equiv.Perm (Fin 8)) :
    (1 / 8 : ℝ) ≤
      rectDist fig1Permuton.toMeasure (ProbabilityTheory.empiricalPermuton σ).toMeasure := by
  by_cases hblock : ∀ i : Fin 8, 4 ≤ (i : ℕ) → 4 ≤ (σ i : ℕ)
  · have hpair : ∃ a ∈ ({4, 5, 6} : Finset ℕ), ∃ b ∈ ({4, 5, 6} : Finset ℕ),
        (Finset.univ.filter fun i : Fin 8 ↦
          (i : ℕ) ∈ Set.Icc a (a + 1) ∧ (σ i : ℕ) ∈ Set.Icc b (b + 1)).card ≠ 1 := by
      let S : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 ↦ 4 ≤ (i : ℕ)
      have hS_inj : Function.Injective (fun i : S ↦ (⟨(σ i.1 : ℕ) - 4, by
          have := hblock i.1 (Finset.mem_filter.mp i.2).2
          have := (σ i.1).isLt
          omega⟩ : Fin 4)) := by
        rintro ⟨i₁, hi₁_mem⟩ ⟨i₂, hi₂_mem⟩ h
        have hi₁ := hblock i₁ (Finset.mem_filter.mp hi₁_mem).2
        have hi₂ := hblock i₂ (Finset.mem_filter.mp hi₂_mem).2
        have hv : (σ i₁ : ℕ) - 4 = (σ i₂ : ℕ) - 4 := congrArg Fin.val h
        have hσ : σ i₁ = σ i₂ := Fin.ext (by omega)
        exact Subtype.ext (σ.injective hσ)
      let e4 : S ≃ Fin 4 :=
        { toFun := fun i ↦ ⟨(i.1 : ℕ) - 4, by
            have := (Finset.mem_filter.mp i.2).2; have := i.1.isLt; omega⟩
          invFun := fun k ↦
            ⟨⟨k.1 + 4, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            have hi4 := (Finset.mem_filter.mp hi).2
            exact Subtype.ext (Fin.ext (by simp; omega))
          right_inv := fun ⟨k, hk⟩ ↦ Fin.ext (by simp) }
      let f4 : Fin 4 → Fin 4 := fun k ↦ ⟨(σ (e4.symm k).1 : ℕ) - 4, by
        have := hblock (e4.symm k).1 (Finset.mem_filter.mp (e4.symm k).2).2
        have := (σ (e4.symm k).1).isLt
        omega⟩
      have hf4_inj : Function.Injective f4 := fun k₁ k₂ h ↦ e4.symm.injective (hS_inj h)
      let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective f4
        ((Finite.injective_iff_bijective).mp hf4_inj)
      have hsmall : ∀ ρ : Equiv.Perm (Fin 4), ∃ a ∈ ({0, 1, 2} : Finset ℕ),
          ∃ b ∈ ({0, 1, 2} : Finset ℕ),
            (Finset.univ.filter fun k : Fin 4 ↦
              ((k : ℕ) = a ∨ (k : ℕ) = a + 1) ∧
              ((ρ k : ℕ) = b ∨ (ρ k : ℕ) = b + 1)).card ≠ 1 := by
        decide
      obtain ⟨a₀, ha₀, b₀, hb₀, hcnt⟩ := hsmall τ
      refine ⟨a₀ + 4, ?_, b₀ + 4, ?_, ?_⟩
      · fin_cases ha₀ <;> simp
      · fin_cases hb₀ <;> simp
      · intro h1
        apply hcnt
        suffices hbij :
            (Finset.univ.filter fun k : Fin 4 ↦
              ((k : ℕ) = a₀ ∨ (k : ℕ) = a₀ + 1) ∧
              ((τ k : ℕ) = b₀ ∨ (τ k : ℕ) = b₀ + 1)).card =
            (Finset.univ.filter fun i : Fin 8 ↦
              (i : ℕ) ∈ Set.Icc (a₀ + 4) (a₀ + 4 + 1) ∧
              (σ i : ℕ) ∈ Set.Icc (b₀ + 4) (b₀ + 4 + 1)).card by
          omega
        refine Finset.card_bij (fun k _ ↦ ⟨k.1 + 4, by omega⟩) (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun i hi ↦ ?_)
        · rw [Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · change k.1 + 4 ∈ Set.Icc (a₀ + 4) (a₀ + 4 + 1)
            rcases hk.2.1 with h | h <;> constructor <;> omega
          · have hτk : (τ k : ℕ) = (σ ⟨k.1 + 4, by omega⟩ : ℕ) - 4 := rfl
            have h4 : 4 ≤ (σ ⟨k.1 + 4, by omega⟩ : ℕ) :=
              hblock ⟨k.1 + 4, by omega⟩ (by dsimp; omega)
            change (σ ⟨k.1 + 4, by omega⟩ : ℕ) ∈ Set.Icc (b₀ + 4) (b₀ + 4 + 1)
            rcases hk.2.2 with h | h <;> constructor <;> omega
        · rw [Finset.mem_filter] at hi
          have ha4 : a₀ + 4 ≤ (i : ℕ) := hi.2.1.1
          have ha4' : (i : ℕ) ≤ a₀ + 4 + 1 := hi.2.1.2
          have hi4 : 4 ≤ (i : ℕ) := by omega
          have hi_lt4 : (i : ℕ) - 4 < 4 := by have := i.isLt; omega
          have hτk : (τ ⟨(i : ℕ) - 4, hi_lt4⟩ : ℕ) = (σ i : ℕ) - 4 := by
            have he : (e4.symm ⟨(i : ℕ) - 4, hi_lt4⟩).1 = i := Fin.ext (by dsimp [e4]; omega)
            change (σ (e4.symm ⟨(i : ℕ) - 4, hi_lt4⟩).1 : ℕ) - 4 = (σ i : ℕ) - 4
            rw [he]
          have h4 : 4 ≤ (σ i : ℕ) := hblock i hi4
          have hbi1 : b₀ + 4 ≤ (σ i : ℕ) := hi.2.2.1
          have hbi2 : (σ i : ℕ) ≤ b₀ + 4 + 1 := hi.2.2.2
          refine ⟨⟨(i : ℕ) - 4, hi_lt4⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          · dsimp; omega
          · omega
    obtain ⟨a, ha, b, hb, hcnt_ne⟩ := hpair
    have ha_bounds : a ∈ Set.Icc 4 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    have hb_bounds : b ∈ Set.Icc 4 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    let x₁ : ℝ := (a : ℝ) / 8
    let x₂ : ℝ := ((a : ℝ) + 2) / 8
    let y₁ : ℝ := (b : ℝ) / 8
    let y₂ : ℝ := ((b : ℝ) + 2) / 8
    have ha6 : (a : ℝ) ≤ 6 := by exact_mod_cast ha_bounds.2
    have hb6 : (b : ℝ) ≤ 6 := by exact_mod_cast hb_bounds.2
    have ha4_r : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_bounds.1
    have hb4_r : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_bounds.1
    have hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by dsimp [x₁]; linarith⟩
    have hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by dsimp [x₂]; linarith⟩
    have hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by dsimp [y₁]; linarith⟩
    have hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by dsimp [y₂]; linarith⟩
    have hx₁₂ : x₁ ≤ x₂ := by dsimp [x₁, x₂]; linarith
    have hy₁₂ : y₁ ≤ y₂ := by dsimp [y₁, y₂]; linarith
    have hfig_mass : fig1Permuton.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) = 1 / 8 := by
      rw [fig1Permuton_real_rect hx₁₂ hy₁₂]
      have ha4 : (1 / 2 : ℝ) ≤ x₁ := by dsimp [x₁]; linarith
      have hb4 : (1 / 2 : ℝ) ≤ y₁ := by dsimp [y₁]; linarith
      have hdiag0 : min (min x₂ y₂) (1 / 2) - max (max x₁ y₁) 0 ≤ 0 := by
        have : (1 / 2 : ℝ) ≤ max (max x₁ y₁) 0 := le_max_of_le_left (le_max_of_le_left ha4)
        exact sub_nonpos.mpr ((min_le_right _ _).trans this)
      rw [max_eq_left hdiag0, zero_add, min_eq_left hx₂.2, max_eq_left ha4,
        min_eq_left hy₂.2, max_eq_left hb4]
      have hdx : x₂ - x₁ = 1 / 4 := by dsimp [x₁, x₂]; ring
      have hdy : y₂ - y₁ = 1 / 4 := by dsimp [y₁, y₂]; ring
      rw [max_eq_right (by linarith), max_eq_right (by linarith), hdx, hdy]
      norm_num
    let C := Finset.univ.filter fun i : Fin 8 ↦
      (i : ℕ) ∈ Set.Icc a (a + 1) ∧ (σ i : ℕ) ∈ Set.Icc b (b + 1)
    have hemp_mass :
        (ProbabilityTheory.empiricalPermuton σ).toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =
          (C.card : ℝ) / 8 := by
      rw [empiricalPermuton_real_rect σ hx₁₂ hy₁₂]
      have hterm : ∀ i : Fin 8,
          max 0 (min x₂ (((i : ℝ) + 1) / (8 : ℕ)) - max x₁ ((i : ℝ) / (8 : ℕ))) *
            max 0 (min y₂ ((((σ i : ℕ) : ℝ) + 1) / (8 : ℕ)) -
              max y₁ (((σ i : ℕ) : ℝ) / (8 : ℕ))) =
            if i ∈ C then (1 / 64 : ℝ) else 0 := fun i ↦ by
        have h1d (k m : ℕ) :
            max 0 (min (((m : ℝ) + 2) / 8) (((k : ℝ) + 1) / (8 : ℕ)) -
              max ((m : ℝ) / 8) ((k : ℝ) / (8 : ℕ))) =
              if k ∈ Set.Icc m (m + 1) then (1 / 8 : ℝ) else 0 := by
          norm_num
          split_ifs with hk
          · have hk1 : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have hk2 : (k : ℝ) + 1 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hk.2 1
            have hmin_eq : min (((m : ℝ) + 2) / 8) (((k : ℝ) + 1) / 8) = ((k : ℝ) + 1) / 8 :=
              min_eq_right (div_le_div_of_nonneg_right hk2 (by norm_num))
            have hmax_eq : max ((m : ℝ) / 8) ((k : ℝ) / 8) = (k : ℝ) / 8 :=
              max_eq_right (div_le_div_of_nonneg_right hk1 (by norm_num))
            change max 0 (min (((m : ℝ) + 2) / 8) (((k : ℝ) + 1) / 8) -
              max ((m : ℝ) / 8) ((k : ℝ) / 8)) = 1 / 8
            rw [hmin_eq, hmax_eq]
            have hdiff : ((k : ℝ) + 1) / 8 - (k : ℝ) / 8 = 1 / 8 := by ring
            rw [hdiff, max_eq_right (by norm_num)]
          · simp only [not_and_or, not_le] at hk
            change max 0 (min (((m : ℝ) + 2) / 8) (((k : ℝ) + 1) / 8) -
              max ((m : ℝ) / 8) ((k : ℝ) / 8)) = 0
            rcases hk with hlt | hgt
            · have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              have hk2 : ((k : ℝ) + 1) / 8 ≤ (m : ℝ) / 8 :=
                div_le_div_of_nonneg_right hk1 (by norm_num)
              exact max_eq_left (sub_nonpos.mpr
                ((min_le_right _ _).trans (hk2.trans (le_max_left _ _))))
            · have hk1 : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              have hk2 : ((m : ℝ) + 2) / 8 ≤ (k : ℝ) / 8 :=
                div_le_div_of_nonneg_right hk1 (by norm_num)
              exact max_eq_left (sub_nonpos.mpr
                ((min_le_left _ _).trans (hk2.trans (le_max_right _ _))))
        rw [h1d i a, h1d (σ i) b]
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2 h2 <;> simp_all; norm_num
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      norm_num; ring
    have hle := abs_measureReal_rect_sub_le_rectDist fig1Permuton.toMeasure
      (ProbabilityTheory.empiricalPermuton σ).toMeasure hx₁ hx₂ hy₁ hy₂ hx₁₂ hy₁₂
    change |fig1Permuton.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) -
      (ProbabilityTheory.empiricalPermuton σ).toMeasure.real
        (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)| ≤ _ at hle
    rw [hfig_mass, hemp_mass] at hle
    have hdiff : (1 / 8 : ℝ) ≤ |1 / 8 - (C.card : ℝ) / 8| := by
      rw [show (1 / 8 : ℝ) - (C.card : ℝ) / 8 = ((1 - (C.card : ℝ)) / 8) by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_div_iff_of_pos_right (by norm_num)]
      have hnat : (C.card : ℤ) ≠ 1 := by exact_mod_cast hcnt_ne
      rcases lt_or_gt_of_ne hnat with hlt | hgt
      · have h0 : (C.card : ℝ) ≤ 0 := by exact_mod_cast (by omega : C.card ≤ 0)
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h2 : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ C.card)
        rw [abs_of_nonpos (by linarith)]; linarith
    exact hdiff.trans hle
  · push Not at hblock
    obtain ⟨i, hi4, hσ_lt⟩ := hblock
    let x₁ : ℝ := (i : ℝ) / 8
    let x₂ : ℝ := ((i : ℝ) + 1) / 8
    let y₁ : ℝ := ((σ i : ℕ) : ℝ) / 8
    let y₂ : ℝ := (((σ i : ℕ) : ℝ) + 1) / 8
    have hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp [x₁]; rw [div_le_one (by norm_num)]; exact_mod_cast i.isLt.le⟩
    have hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp [x₂]; rw [div_le_one (by norm_num)]; exact_mod_cast Nat.succ_le_of_lt i.isLt⟩
    have hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp [y₁]; rw [div_le_one (by norm_num)]; exact_mod_cast (σ i).isLt.le⟩
    have hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
      dsimp [y₂]; rw [div_le_one (by norm_num)]; exact_mod_cast Nat.succ_le_of_lt (σ i).isLt⟩
    have hx₁₂ : x₁ ≤ x₂ := by dsimp [x₁, x₂]; linarith
    have hy₁₂ : y₁ ≤ y₂ := by dsimp [y₁, y₂]; linarith
    have hfig_zero : fig1Permuton.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) = 0 := by
      rw [fig1Permuton_real_rect hx₁₂ hy₁₂]
      have h4i : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi4
      have h4si : ((σ i : ℕ) : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt hσ_lt
      have hx_half : (1 / 2 : ℝ) ≤ x₁ := by dsimp [x₁]; linarith
      have hy_half : y₂ ≤ (1 / 2 : ℝ) := by dsimp [y₂]; linarith
      have h1 : min (min x₂ y₂) (1 / 2) - max (max x₁ y₁) 0 ≤ 0 := by
        have hle_y : min (min x₂ y₂) (1 / 2) ≤ y₂ := (min_le_left _ _).trans (min_le_right _ _)
        have hx_le : x₁ ≤ max (max x₁ y₁) 0 := le_max_of_le_left (le_max_left _ _)
        linarith
      have h3 : min y₂ 1 - max y₁ (1 / 2) ≤ 0 := by
        have : (1 / 2 : ℝ) ≤ max y₁ (1 / 2) := le_max_right _ _
        linarith [(min_le_left y₂ 1).trans hy_half]
      rw [max_eq_left h1, max_eq_left h3, mul_zero, add_zero]
    have hemp_cell :
        (ProbabilityTheory.empiricalPermuton σ).toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =
          1 / 8 := by
      have hcell : (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =
          ProbabilityTheory.empiricalCell 8 i (σ i) := by
        rw [ProbabilityTheory.empiricalCell_def]
        rfl
      rw [hcell, ProbabilityTheory.empiricalPermuton_measureReal_cell]
      norm_num
    have hle := abs_measureReal_rect_sub_le_rectDist fig1Permuton.toMeasure
      (ProbabilityTheory.empiricalPermuton σ).toMeasure hx₁ hx₂ hy₁ hy₂ hx₁₂ hy₁₂
    change |fig1Permuton.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) -
      (ProbabilityTheory.empiricalPermuton σ).toMeasure.real
        (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)| ≤ _ at hle
    rw [hfig_zero, hemp_cell] at hle
    have hval : |(0 : ℝ) - 1 / 8| = 1 / 8 := by norm_num
    rwa [hval] at hle

/-- Exact evaluation `rectDist fig1Permuton.toMeasure (empiricalPermuton fig2PiPrime).toMeasure =
1/8`. -/
theorem fig2_piPrime_rectDist_eq :
    rectDist fig1Permuton.toMeasure (ProbabilityTheory.empiricalPermuton fig2PiPrime).toMeasure =
      1 / 8 := by
  refine le_antisymm ?_ fig2_piPrime_rectDist_ge
  rw [rectDist_def]
  refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one,
    0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one, le_rfl, le_rfl, rfl⟩ ?_
  rintro _ ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, rfl⟩
  let μ := fig1Permuton.toMeasure
  let ν := (ProbabilityTheory.empiricalPermuton fig2PiPrime).toMeasure
  change |μ.real (Set.Icc a b ×ˢ Set.Icc c d) - ν.real (Set.Icc a b ×ˢ Set.Icc c d)| ≤ 1 / 8
  have hdiag_split (u₁ v₁ u₂ v₂ : ℝ) (hu₁ : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1 / 2)
      (hu₂ : 0 ≤ u₂) (huv₂ : u₂ ≤ v₂) (hv₂ : v₂ ≤ 1 / 2) :
      μ.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) - ν.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) ∈
          Set.Icc (-1 / 16 : ℝ) (1 / 16) ∧
        (v₁ = 1 / 2 → v₂ = 1 / 2 →
          μ.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) - ν.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) ∈
            Set.Icc (0 : ℝ) (1 / 32)) := by
    have hμ : μ.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) = max 0 (min v₁ v₂ - max u₁ u₂) := by
      change fig1Permuton.toMeasure.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) = _
      rw [fig1Permuton_real_rect huv₁ huv₂]
      have hup0 : min v₁ 1 - max u₁ (1 / 2) ≤ 0 :=
        sub_nonpos.mpr ((min_le_left _ _).trans (hv₁.trans (le_max_right _ _)))
      rw [min_eq_left ((min_le_left _ _).trans hv₁), max_eq_left (le_max_of_le_left hu₁),
        max_eq_left hup0]
      ring
    have hν : ν.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) =
        8 * ∑ i : Fin 4,
          max 0 (min v₁ (((i : ℝ) + 1) / 8) - max u₁ ((i : ℝ) / 8)) *
            max 0 (min v₂ (((i : ℝ) + 1) / 8) - max u₂ ((i : ℝ) / 8)) := by
      dsimp [ν]; rw [empiricalPermuton_real_rect fig2PiPrime huv₁ huv₂, Fin.sum_univ_eight]
      have hzero : ∀ i : Fin 8, 4 ≤ (i : ℕ) →
          max 0 (min v₁ (((i : ℝ) + 1) / (8 : ℕ)) - max u₁ ((i : ℝ) / (8 : ℕ))) = 0 := by
        intro i hi; apply max_eq_left
        have h4 : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        have hhalf : (1 / 2 : ℝ) ≤ (i : ℝ) / (8 : ℕ) := by norm_num; linarith
        exact sub_nonpos.mpr ((min_le_left _ _).trans (hv₁.trans (hhalf.trans (le_max_right _ _))))
      rw [hzero 4 (by decide), hzero 5 (by decide), hzero 6 (by decide), hzero 7 (by decide),
        Fin.sum_univ_four]
      have hp0 : (fig2PiPrime 0 : ℕ) = 0 := rfl
      have hp1 : (fig2PiPrime 1 : ℕ) = 1 := rfl
      have hp2 : (fig2PiPrime 2 : ℕ) = 2 := rfl
      have hp3 : (fig2PiPrime 3 : ℕ) = 3 := rfl
      rw [hp0, hp1, hp2, hp3]
      norm_num
    rw [hμ, hν, fig1_diag_mass_eq_sum hu₁ huv₁ hv₁ hu₂ huv₂ hv₂, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact fig1_diag_diff_bounds hu₁ huv₁ hv₁ hu₂ huv₂ hv₂
  have hup_split (u₁ v₁ u₂ v₂ : ℝ) (hu₁ : 1 / 2 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1)
      (hu₂ : 1 / 2 ≤ u₂) (huv₂ : u₂ ≤ v₂) (hv₂ : v₂ ≤ 1) :
      μ.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) - ν.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) ∈
          Set.Icc (-1 / 8 : ℝ) (1 / 8) ∧
        (u₁ = 1 / 2 → u₂ = 1 / 2 →
          μ.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) - ν.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) ∈
            Set.Icc (-3 / 32 : ℝ) 0) := by
    have hμ : μ.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) = 2 * (v₁ - u₁) * (v₂ - u₂) := by
      change fig1Permuton.toMeasure.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) = _
      rw [fig1Permuton_real_rect huv₁ huv₂]
      have hdiag0 : min (min v₁ v₂) (1 / 2) - max (max u₁ u₂) 0 ≤ 0 :=
        sub_nonpos.mpr ((min_le_right _ _).trans (le_max_of_le_left (le_max_of_le_left hu₁)))
      rw [max_eq_left hdiag0, zero_add, min_eq_left hv₁, max_eq_left hu₁,
        min_eq_left hv₂, max_eq_left hu₂,
        max_eq_right (sub_nonneg.mpr huv₁), max_eq_right (sub_nonneg.mpr huv₂)]
    have hν : ν.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) =
        8 * ∑ i : Fin 4,
          max 0 (min v₁ (((i : ℝ) + 5) / 8) - max u₁ (((i : ℝ) + 4) / 8)) *
            max 0 (min v₂ ((((fig2PiPrime ⟨i.1 + 4, by omega⟩ : ℕ) : ℝ) + 1) / 8) -
              max u₂ (((fig2PiPrime ⟨i.1 + 4, by omega⟩ : ℕ) : ℝ) / 8)) := by
      dsimp [ν]; rw [empiricalPermuton_real_rect fig2PiPrime huv₁ huv₂, Fin.sum_univ_eight]
      have hzero : ∀ i : Fin 8, (i : ℕ) < 4 →
          max 0 (min v₁ (((i : ℝ) + 1) / (8 : ℕ)) - max u₁ ((i : ℝ) / (8 : ℕ))) = 0 := by
        intro i hi; apply max_eq_left
        have h4 : (i : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt hi
        have hhalf : ((i : ℝ) + 1) / (8 : ℕ) ≤ 1 / 2 := by norm_num; linarith
        exact sub_nonpos.mpr ((min_le_right _ _).trans (hhalf.trans (hu₁.trans (le_max_left _ _))))
      rw [hzero 0 (by decide), hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide),
        Fin.sum_univ_four]
      simp [fig2PiPrime_apply]
      norm_num
    rw [hμ, hν]
    exact fig1_up_piPrime_bounds hu₁ huv₁ hv₁ hu₂ huv₂ hv₂
  have hdeg0 {u₁ v₁ u₂ v₂ : ℝ} (huv₁ : u₁ ≤ v₁) (huv₂ : u₂ ≤ v₂) (hdeg : u₁ = v₁ ∨ u₂ = v₂) :
      μ.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) - ν.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) = 0 := by
    have hμ0 : μ.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) = 0 := by
      change fig1Permuton.toMeasure.real _ = 0; rw [fig1Permuton_real_rect huv₁ huv₂]
      rcases hdeg with rfl | rfl
      · have h1 : min (min u₁ v₂) (1 / 2) - max (max u₁ u₂) 0 ≤ 0 :=
          sub_nonpos.mpr ((min_le_of_left_le (min_le_left _ _)).trans
            (le_max_of_le_left (le_max_left _ _)))
        have h2 : min u₁ 1 - max u₁ (1 / 2) ≤ 0 :=
          sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))
        rw [max_eq_left h1, max_eq_left h2]; ring
      · have h1 : min (min v₁ u₂) (1 / 2) - max (max u₁ u₂) 0 ≤ 0 :=
          sub_nonpos.mpr ((min_le_of_left_le (min_le_right _ _)).trans
            (le_max_of_le_left (le_max_right _ _)))
        have h2 : min u₂ 1 - max u₂ (1 / 2) ≤ 0 :=
          sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))
        rw [max_eq_left h1, max_eq_left h2]; ring
    have hν0 : ν.real (Set.Icc u₁ v₁ ×ˢ Set.Icc u₂ v₂) = 0 := by
      dsimp [ν]; rw [empiricalPermuton_real_rect fig2PiPrime huv₁ huv₂]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rcases hdeg with rfl | rfl
      · rw [max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))), zero_mul]
      · rw [max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (le_max_left _ _))), mul_zero]
    rw [hμ0, hν0, sub_zero]
  have h1d_lo {u v p q : ℝ} (hq : q ≤ 1 / 2) :
      max 0 (min (min v (1 / 2)) q - max (min u (1 / 2)) p) = max 0 (min v q - max u p) := by
    rw [min_assoc, min_eq_right hq]
    rcases le_or_gt u (1 / 2) with hu | hu
    · rw [min_eq_left hu]
    · rw [min_eq_right hu.le,
        max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (hq.trans (le_max_left _ _)))),
        max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (hq.trans (hu.le.trans
          (le_max_left _ _)))))]
  have h1d_hi {u v p q : ℝ} (hp : 1 / 2 ≤ p) :
      max 0 (min (max v (1 / 2)) q - max (max u (1 / 2)) p) = max 0 (min v q - max u p) := by
    rw [max_assoc, max_eq_right hp]
    rcases le_or_gt (1 / 2) v with hv | hv
    · rw [max_eq_left hv]
    · rw [max_eq_right hv.le,
        max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (hp.trans (le_max_right _ _)))),
        max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (hv.le.trans
          (hp.trans (le_max_right _ _)))))]
  let a₁ := min a (1 / 2); let b₁ := min b (1 / 2)
  let c₁ := min c (1 / 2); let d₁ := min d (1 / 2)
  let a₂ := max a (1 / 2); let b₂ := max b (1 / 2)
  let c₂ := max c (1 / 2); let d₂ := max d (1 / 2)
  have hab₁ : a₁ ≤ b₁ := min_le_min_right (1 / 2) hab
  have hcd₁ : c₁ ≤ d₁ := min_le_min_right (1 / 2) hcd
  have hab₂ : a₂ ≤ b₂ := max_le_max_right (1 / 2) hab
  have hcd₂ : c₂ ≤ d₂ := max_le_max_right (1 / 2) hcd
  have hμ_sum : μ.real (Set.Icc a b ×ˢ Set.Icc c d) =
      μ.real (Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁) + μ.real (Set.Icc a₂ b₂ ×ˢ Set.Icc c₂ d₂) := by
    change fig1Permuton.toMeasure.real _ =
      fig1Permuton.toMeasure.real _ + fig1Permuton.toMeasure.real _
    rw [fig1Permuton_real_rect hab hcd, fig1Permuton_real_rect hab₁ hcd₁,
      fig1Permuton_real_rect hab₂ hcd₂]
    have hlo_up : max 0 (min b₁ 1 - max a₁ (1 / 2)) = 0 :=
      max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans ((min_le_right _ _).trans
        (le_max_right _ _))))
    have hhi_lo : max 0 (min (min b₂ d₂) (1 / 2) - max (max a₂ c₂) 0) = 0 :=
      max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (le_max_of_le_left
        (le_max_of_le_left (le_max_right _ _)))))
    have hmin_bd : min (min b₁ d₁) (1 / 2) = min (min b d) (1 / 2) := by
      simp only [b₁, d₁]; exact le_antisymm
        (le_min (le_min
          ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          (min_le_right _ _))
        (le_min (le_min (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))
          (le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)))
          (min_le_right _ _))
    have hdiag_eq : max 0 (min (min b₁ d₁) (1 / 2) - max (max a₁ c₁) 0) =
        max 0 (min (min b d) (1 / 2) - max (max a c) 0) := by
      have hm2 : max (max a₁ c₁) 0 = max (min (max a c) (1 / 2)) 0 := by
        congr 1; simp only [a₁, c₁]
        rcases le_total a c with hac | hca
        · rw [max_eq_right (min_le_min_right _ hac), max_eq_right hac]
        · rw [max_eq_left (min_le_min_right _ hca), max_eq_left hca]
      have hstep := h1d_lo (u := max a c) (v := min b d) (p := 0) (q := min (min b d) (1 / 2))
        (min_le_right _ _)
      rw [min_self, min_eq_right (min_le_left _ _)] at hstep
      rw [hmin_bd, hm2, hstep]
    rw [hlo_up, hhi_lo, hdiag_eq, h1d_hi (u := a) (v := b) le_rfl, h1d_hi (u := c) (v := d) le_rfl]
    ring
  have hν_sum : ν.real (Set.Icc a b ×ˢ Set.Icc c d) =
      ν.real (Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁) + ν.real (Set.Icc a₂ b₂ ×ˢ Set.Icc c₂ d₂) := by
    dsimp [ν]
    rw [empiricalPermuton_real_rect fig2PiPrime hab hcd,
      empiricalPermuton_real_rect fig2PiPrime hab₁ hcd₁,
      empiricalPermuton_real_rect fig2PiPrime hab₂ hcd₂, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_or_ge (i : ℕ) 4 with hi | hi
    · have hpi : (fig2PiPrime i : ℕ) < 4 := by
        fin_cases i <;> first | decide | exact absurd hi (by decide)
      have hqi : ((i : ℝ) + 1) / (8 : ℕ) ≤ 1 / 2 := by
        have : (i : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt hi
        norm_num; linarith
      have hqpi : (((fig2PiPrime i : ℕ) : ℝ) + 1) / (8 : ℕ) ≤ 1 / 2 := by
        have : ((fig2PiPrime i : ℕ) : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt hpi
        rw [Nat.cast_ofNat]; linarith
      have hx0 : max 0 (min b₂ (((i : ℝ) + 1) / (8 : ℕ)) - max a₂ ((i : ℝ) / (8 : ℕ))) = 0 :=
        max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (hqi.trans
          ((le_max_right a (1 / 2)).trans (le_max_left _ _)))))
      rw [hx0, zero_mul, add_zero, h1d_lo hqi, h1d_lo hqpi]
    · have hpi : 4 ≤ (fig2PiPrime i : ℕ) := by
        fin_cases i <;> first | decide | exact absurd hi (by decide)
      have hpi_r : 1 / 2 ≤ (i : ℝ) / (8 : ℕ) := by
        have : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
        norm_num; linarith
      have hppi_r : 1 / 2 ≤ ((fig2PiPrime i : ℕ) : ℝ) / (8 : ℕ) := by
        have : (4 : ℝ) ≤ ((fig2PiPrime i : ℕ) : ℝ) := by exact_mod_cast hpi
        rw [Nat.cast_ofNat]; linarith
      have hx0 : max 0 (min b₁ (((i : ℝ) + 1) / (8 : ℕ)) - max a₁ ((i : ℝ) / (8 : ℕ))) = 0 :=
        max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans ((min_le_right b (1 / 2)).trans
          (hpi_r.trans (le_max_right _ _)))))
      rw [hx0, zero_mul, zero_add, h1d_hi hpi_r, h1d_hi hppi_r]
  have hdiff_sum : μ.real (Set.Icc a b ×ˢ Set.Icc c d) - ν.real (Set.Icc a b ×ˢ Set.Icc c d) =
      (μ.real (Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁) - ν.real (Set.Icc a₁ b₁ ×ˢ Set.Icc c₁ d₁)) +
      (μ.real (Set.Icc a₂ b₂ ×ˢ Set.Icc c₂ d₂) - ν.real (Set.Icc a₂ b₂ ×ˢ Set.Icc c₂ d₂)) := by
    rw [hμ_sum, hν_sum]; ring
  rw [hdiff_sum]
  have hd_all := hdiag_split a₁ b₁ c₁ d₁ (le_min ha.1 (by norm_num)) hab₁ (min_le_right _ _)
    (le_min hc.1 (by norm_num)) hcd₁ (min_le_right _ _)
  have hu_all := hup_split a₂ b₂ c₂ d₂ (le_max_right _ _) hab₂ (max_le hb.2 (by norm_num))
    (le_max_right _ _) hcd₂ (max_le hd.2 (by norm_num))
  rcases le_or_gt b (1 / 2) with hb_h | hb_h
  · rw [hdeg0 hab₂ hcd₂ (Or.inl ((max_eq_right (hab.trans hb_h)).trans (max_eq_right hb_h).symm)),
      add_zero]
    exact abs_le.mpr ⟨by linarith [hd_all.1.1], by linarith [hd_all.1.2]⟩
  · rcases le_or_gt d (1 / 2) with hd_h | hd_h
    · rw [hdeg0 hab₂ hcd₂ (Or.inr ((max_eq_right (hcd.trans hd_h)).trans
        (max_eq_right hd_h).symm)), add_zero]
      exact abs_le.mpr ⟨by linarith [hd_all.1.1], by linarith [hd_all.1.2]⟩
    · rcases le_or_gt (1 / 2) a with ha_h | ha_h
      · rw [hdeg0 hab₁ hcd₁ (Or.inl ((min_eq_right ha_h).trans
          (min_eq_right (ha_h.trans hab)).symm)), zero_add]
        exact abs_le.mpr ⟨by linarith [hu_all.1.1], by linarith [hu_all.1.2]⟩
      · rcases le_or_gt (1 / 2) c with hc_h | hc_h
        · rw [hdeg0 hab₁ hcd₁ (Or.inr ((min_eq_right hc_h).trans
            (min_eq_right (hc_h.trans hcd)).symm)), zero_add]
          exact abs_le.mpr ⟨by linarith [hu_all.1.1], by linarith [hu_all.1.2]⟩
        · have hd_c := hd_all.2 (min_eq_right hb_h.le) (min_eq_right hd_h.le)
          have hu_c := hu_all.2 (max_eq_right ha_h.le) (max_eq_right hc_h.le)
          exact abs_le.mpr ⟨by linarith [hd_c.1, hu_c.1], by linarith [hd_c.2, hu_c.2]⟩

/-- Exact evaluation `D_8(fig1Permuton) = 1 / 8`. -/
theorem permApproxError_eight_fig1Permuton_eq :
    permApproxError 8 fig1Permuton = 1 / 8 := by
  refine le_antisymm ?_ ?_
  · rw [← fig2_piPrime_rectDist_eq]
    exact permApproxError_le fig1Permuton fig2PiPrime
  · rw [permApproxError_def]
    refine Finset.le_min' _ _ _ ?_
    rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨σ, _, rfl⟩
    exact fig1Permuton_rectDist_ge_one_eighth σ

/-- Inequality `permApproxError 8 fig1Permuton ≠ 3 / 32`. -/
theorem permApproxError_eight_fig1Permuton_ne :
    permApproxError 8 fig1Permuton ≠ 3 / 32 := by
  rw [permApproxError_eight_fig1Permuton_eq]
  norm_num

/-! ### Introduction Pattern-Density Examples (`t(132, 15342) = 5/10` and `t(132, μ) = 5/24`) -/

/-- The length-`3` pattern permutation `132` (`![0, 2, 1]`). -/
@[expose] def pat132 : PatternPerm :=
  PatternPerm.ofList [1, 3, 2] (by decide) (by decide) (by decide)

/-- Definitional unfolding of `pat132`. -/
theorem pat132_def :
    pat132 = PatternPerm.ofList [1, 3, 2] (by decide) (by decide) (by decide) := rfl

/-- The length-`5` permutation `15342` (`![0, 4, 2, 3, 1]`). -/
@[expose] def pat15342 : PatternPerm :=
  PatternPerm.ofList [1, 5, 3, 4, 2] (by decide) (by decide) (by decide)

/-- Definitional unfolding of `pat15342`. -/
theorem pat15342_def :
    pat15342 = PatternPerm.ofList [1, 5, 3, 4, 2] (by decide) (by decide) (by decide) := rfl

/-- Introduction pattern-density evaluation: in `15342 ∈ Sym(5)`, five of the ten increasing
`3`-tuples (`153`, `154`, `152`, `132`, `142`) are order-isomorphic to `132`, so
`t(132, 15342) = 5 / 10` (`= 1 / 2`). -/
theorem patternDensity_132_15342 :
    PatternPerm.patternDensity pat132 pat15342 = 5 / 10 := by
  rw [PatternPerm.patternDensity_def]
  have hsz1 : pat132.size = 3 := by decide
  have hsz2 : pat15342.size = 5 := by decide
  have hemb : PatternPerm.embeddingCount pat132 pat15342 = 5 := by decide
  have hch : Nat.choose 5 3 = 10 := by decide
  rw [hsz1, hsz2, hemb, ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 3 ≤ 5) h, hch]
  norm_num

private lemma measurableSet_isDistinctCoords_ex (k : ℕ) :
    MeasurableSet {z : Fin k → ℝ × ℝ | ProbabilityTheory.IsDistinctCoords z} := by
  have heq : {z : Fin k → ℝ × ℝ | ProbabilityTheory.IsDistinctCoords z} =
      ⋂ i : Fin k, ⋂ j : Fin k,
        if i = j then Set.univ
        else ({z | (z i).1 = (z j).1}ᶜ ∩ {z | (z i).2 = (z j).2}ᶜ) := by
    ext z
    simp only [Set.mem_ofPred_eq, ProbabilityTheory.isDistinctCoords_def, Function.Injective,
      Set.mem_iInter]
    refine ⟨fun ⟨h1, h2⟩ i j ↦ ?_, fun h ↦ ⟨fun i j hij ↦ by_contra fun hne ↦ ?_,
      fun i j hij ↦ by_contra fun hne ↦ ?_⟩⟩
    · split_ifs with hij
      · trivial
      · exact ⟨fun h ↦ hij (h1 h), fun h ↦ hij (h2 h)⟩
    · have := h i j; simp only [hne, ↓reduceIte, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq] at this; exact this.1 hij
    · have := h i j; simp only [hne, ↓reduceIte, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq] at this; exact this.2 hij
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact ((measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i))
        (measurable_fst.comp (measurable_pi_apply j))).compl).inter
      ((measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply i))
        (measurable_snd.comp (measurable_pi_apply j))).compl)

private lemma sampledPermLaw_indep_three_real (π : PatternPerm) (hsz : π.size = 3) :
    (ProbabilityTheory.Permuton.indep.sampledPermLaw 3 (by decide)).real {π} = 1 / 6 := by
  have hk : 0 < 3 := by decide
  let u := ProbabilityTheory.unitUniformMeasure
  let M := Measure.pi (fun _ : Fin 3 ↦ ProbabilityTheory.Permuton.indep.toMeasure)
  have hmp_perm (σ : Equiv.Perm (Fin 3)) :
      MeasurePreserving (fun y : Fin 3 → ℝ ↦ fun i ↦ y (σ i))
        (Measure.pi fun _ : Fin 3 ↦ u) (Measure.pi fun _ : Fin 3 ↦ u) := by
    refine ⟨by fun_prop, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hpre : (fun y : Fin 3 → ℝ ↦ fun i ↦ y (σ i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j ↦ s (σ.symm j)) := by
      ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h i ↦ by simpa using h (σ i)⟩
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp σ.symm (fun i ↦ u (s i))
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 3)
  have hmp_e : MeasurePreserving e M
      ((Measure.pi fun _ : Fin 3 ↦ u).prod (Measure.pi fun _ : Fin 3 ↦ u)) := by
    dsimp [M]; rw [ProbabilityTheory.Permuton.indep_def]
    exact MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 3)
      (fun _ ↦ u) (fun _ ↦ u)
  let g (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → ℝ × ℝ) : Fin 3 → ℝ × ℝ :=
    fun i ↦ ((z i).1, (z (σ i)).2)
  have hmp_g (σ : Equiv.Perm (Fin 3)) : MeasurePreserving (g σ) M M := by
    have hcomp : g σ = ⇑e.symm ∘ Prod.map _root_.id (fun y : Fin 3 → ℝ ↦ fun i ↦ y (σ i)) ∘ ⇑e := by
      ext z i <;> rfl
    rw [hcomp]
    exact hmp_e.symm.comp (((MeasurePreserving.id _).prod (hmp_perm σ)).comp hmp_e)
  have heq_inc (ρ : PatternPerm) (hρ : ρ.size = 3) :
      (ProbabilityTheory.Permuton.indep.sampledPermLaw 3 hk).real {ρ} =
        (ProbabilityTheory.Permuton.indep.sampledPermLaw 3 hk).real
          {PatternPerm.increasingPerm 3 hk} := by
    rcases ρ with ⟨sz, hpos, p⟩
    dsimp at hρ; subst hρ
    rw [ProbabilityTheory.Permuton.sampledPermLaw_def,
      map_measureReal_apply (ProbabilityTheory.measurable_inducedPatternPerm hk)
        (MeasurableSet.singleton _),
      map_measureReal_apply (ProbabilityTheory.measurable_inducedPatternPerm hk)
        (MeasurableSet.singleton _)]
    let D := {z : Fin 3 → ℝ × ℝ | ProbabilityTheory.IsDistinctCoords z}
    let S (τ : Equiv.Perm (Fin 3)) :=
      {z : Fin 3 → ℝ × ℝ | ProbabilityTheory.IsDistinctCoords z ∧
        StrictMono (fun i ↦ (z (τ i)).1)}
    have hS_meas (τ : Equiv.Perm (Fin 3)) : MeasurableSet (S τ) := by
      have hsm_eq : {z : Fin 3 → ℝ × ℝ | StrictMono (fun i ↦ (z (τ i)).1)} =
          ⋂ i : Fin 3, ⋂ j : Fin 3,
            if i < j then {z | (z (τ i)).1 < (z (τ j)).1} else Set.univ := by
        ext z; simp only [Set.mem_ofPred_eq, StrictMono, Set.mem_iInter]
        exact ⟨fun h i j ↦ by split_ifs with hij; exacts [h hij, trivial],
          fun h i j hij ↦ by simpa [hij] using h i j⟩
      change MeasurableSet (D ∩ {z | StrictMono (fun i ↦ (z (τ i)).1)})
      rw [hsm_eq]
      refine (measurableSet_isDistinctCoords_ex 3).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
      split_ifs
      · exact measurableSet_lt (measurable_fst.comp (measurable_pi_apply (τ i)))
          (measurable_fst.comp (measurable_pi_apply (τ j)))
      · exact MeasurableSet.univ
    have hS_disj : Pairwise fun τ₁ τ₂ : Equiv.Perm (Fin 3) ↦ Disjoint (S τ₁) (S τ₂) := by
      intro τ₁ τ₂ hne
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
      have hsm : StrictMono (fun i : Fin 3 ↦ τ₂.symm (τ₁ i)) := fun i j hij ↦ by
        change τ₂.symm (τ₁ i) < τ₂.symm (τ₁ j)
        rw [← hz₂.2.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hz₁.2 hij
      refine Equiv.ext fun i ↦ ?_
      have hi := congrFun hsm.eq_id i; dsimp at hi
      exact (τ₂.apply_symm_apply (τ₁ i)).symm.trans (congrArg τ₂ hi)
    have hS_union : (⋃ τ : Equiv.Perm (Fin 3), S τ) = D := by
      ext z; simp only [Set.mem_iUnion]
      refine ⟨fun ⟨_, hz⟩ ↦ hz.1, fun hz ↦ ⟨Tuple.sort (fun i ↦ (z i).1), hz,
        (Tuple.monotone_sort _).strictMono_of_injective
          (hz.fst.comp (Tuple.sort _).injective)⟩⟩
    have hdecomp (q : PatternPerm) :
        M.real (ProbabilityTheory.inducedPatternPerm hk ⁻¹' {q}) =
          ∑ τ : Equiv.Perm (Fin 3),
            M.real (S τ ∩ ProbabilityTheory.inducedPatternPerm hk ⁻¹' {q}) := by
      have hae : (ProbabilityTheory.inducedPatternPerm hk ⁻¹' {q} : Set (Fin 3 → ℝ × ℝ)) =ᵐ[M]
          D ∩ ProbabilityTheory.inducedPatternPerm hk ⁻¹' {q} := by
        filter_upwards [ProbabilityTheory.ae_isDistinctCoords
          ProbabilityTheory.Permuton.indep 3] with z hz
        exact ⟨fun h ↦ ⟨hz, h⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [measureReal_congr hae, ← hS_union, Set.iUnion_inter,
        measureReal_iUnion_fintype
          (fun τ₁ τ₂ hne ↦ (hS_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun τ ↦ (hS_meas τ).inter
            ((ProbabilityTheory.measurable_inducedPatternPerm hk) (MeasurableSet.singleton q)))]
    rw [hdecomp, hdecomp]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let σ : Equiv.Perm (Fin 3) := τ * p * τ.symm
    have hpre_eq : g σ ⁻¹' (S τ ∩
        ProbabilityTheory.inducedPatternPerm hk ⁻¹' {PatternPerm.mk 3 hpos p}) =
        S τ ∩ ProbabilityTheory.inducedPatternPerm hk ⁻¹'
          {PatternPerm.increasingPerm 3 hk} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hdist_iff : ProbabilityTheory.IsDistinctCoords (g σ z) ↔
          ProbabilityTheory.IsDistinctCoords z := by
        simp only [ProbabilityTheory.isDistinctCoords_def, g]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun a b hab ↦ ?_⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2.comp σ.injective⟩⟩
        have hab' : (z (σ (σ.symm a))).2 = (z (σ (σ.symm b))).2 := by
          simpa [σ.apply_symm_apply] using hab
        exact σ.symm.injective (h2 hab')
      have hfst_eq : (fun i ↦ ((g σ z) (τ i)).1) = fun i ↦ (z (τ i)).1 := rfl
      rw [hdist_iff, hfst_eq]
      refine and_congr_right fun ⟨hzD, hzM⟩ ↦ ?_
      have hgD : ProbabilityTheory.IsDistinctCoords (g σ z) := hdist_iff.mpr hzD
      rw [ProbabilityTheory.inducedPatternPerm_eq_iff_of_isDistinctCoords hk hgD rfl,
        ProbabilityTheory.inducedPatternPerm_eq_iff_of_isDistinctCoords hk hzD
          (PatternPerm.size_increasingPerm 3 hk)]
      have huniq (τ' : Equiv.Perm (Fin 3)) (hτ' : StrictMono (fun i ↦ (z (τ' i)).1)) :
          τ' = τ := by
        have hsm : StrictMono (fun i : Fin 3 ↦ τ.symm (τ' i)) := fun i j hij ↦ by
          change τ.symm (τ' i) < τ.symm (τ' j)
          rw [← hzM.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hτ' hij
        refine Equiv.ext fun i ↦ ?_
        have hi := congrFun hsm.eq_id i; dsimp at hi
        exact (τ.apply_symm_apply (τ' i)).symm.trans (congrArg τ hi)
      constructor
      · rintro ⟨τ', hτ', hiso⟩
        obtain rfl := (huniq τ' hτ').symm
        refine ⟨τ, hzM, fun a b ↦ ?_⟩
        have h1 := hiso (p.symm a) (p.symm b)
        dsimp at h1
        simp only [g, σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply, Fin.lt_def] at h1
        change (PatternPerm.increasingPerm 3 hk).perm (Fin.cast _ a) <
          (PatternPerm.increasingPerm 3 hk).perm (Fin.cast _ b) ↔ (z (τ a)).2 < (z (τ b)).2
        simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.coe_one, id_eq, Fin.lt_def,
          Fin.val_cast]
        exact h1
      · rintro ⟨τ', hτ', hiso⟩
        obtain rfl := (huniq τ' hτ').symm
        refine ⟨τ, hzM, fun i j ↦ ?_⟩
        have h1 := hiso (p i) (p j)
        change (PatternPerm.increasingPerm 3 hk).perm (Fin.cast _ (p i)) <
          (PatternPerm.increasingPerm 3 hk).perm (Fin.cast _ (p j)) ↔
          (z (τ (p i))).2 < (z (τ (p j))).2 at h1
        simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.coe_one, id_eq, Fin.lt_def,
          Fin.val_cast] at h1
        rw [← Fin.lt_def] at h1
        dsimp
        simpa [g, σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.symm_apply_apply] using h1
    have hmeas_rhs : MeasurableSet (S τ ∩
        ProbabilityTheory.inducedPatternPerm hk ⁻¹' {PatternPerm.mk 3 hpos p}) :=
      (hS_meas τ).inter
        ((ProbabilityTheory.measurable_inducedPatternPerm hk) (MeasurableSet.singleton _))
    have hmap_eq_M : M.map (g σ) = M := (hmp_g σ).map_eq
    calc M.real (S τ ∩ ProbabilityTheory.inducedPatternPerm hk ⁻¹' {PatternPerm.mk 3 hpos p})
        = (M.map (g σ)).real (S τ ∩
            ProbabilityTheory.inducedPatternPerm hk ⁻¹' {PatternPerm.mk 3 hpos p}) := by
            rw [hmap_eq_M]
      _ = M.real (S τ ∩ ProbabilityTheory.inducedPatternPerm hk ⁻¹'
            {PatternPerm.increasingPerm 3 hk}) := by
            rw [map_measureReal_apply (hmp_g σ).measurable hmeas_rhs, hpre_eq]
  have hae_univ : (Set.univ : Set PatternPerm) =ᵐ[
      ProbabilityTheory.Permuton.indep.sampledPermLaw 3 hk]
      (PatternPerm.permsOfSize 3 : Set PatternPerm) := by
    filter_upwards [ae_iff.mpr
      (ProbabilityTheory.Permuton.sampledPermLaw_mem_permsOfSize _ 3 hk)] with a ha
    exact ⟨fun _ ↦ ha, fun _ ↦ trivial⟩
  have hbu : (PatternPerm.permsOfSize 3 : Set PatternPerm) =
      ⋃ ρ ∈ PatternPerm.permsOfSize 3, ({ρ} : Set PatternPerm) := by ext a; simp
  have h1 : (1 : ℝ) = 6 * (ProbabilityTheory.Permuton.indep.sampledPermLaw 3 hk).real
      {PatternPerm.increasingPerm 3 hk} := by
    rw [← probReal_univ (μ := ProbabilityTheory.Permuton.indep.sampledPermLaw 3 hk),
      measureReal_congr hae_univ, hbu,
      measureReal_biUnion_finset (fun a _ b _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ MeasurableSet.singleton _),
      Finset.sum_congr rfl (fun ρ hρ ↦ heq_inc ρ (PatternPerm.mem_permsOfSize.mp hρ)),
      Finset.sum_const, PatternPerm.card_permsOfSize,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h, nsmul_eq_mul]
    norm_num
  rw [heq_inc π hsz]; linarith

/-- Figure 1 pattern-density evaluation: for a `3`-sample from `fig1Permuton`, the probability of
inducing `132` equals `3 / 16 + 1 / 48 = 5 / 24`. -/
theorem sampledPermLaw_fig1Permuton_132 :
    (fig1Permuton.sampledPermLaw 3 (by decide)).real {pat132} = 5 / 24 := by
  have h3 : 0 < 3 := by decide
  have _ : IsProbabilityMeasure fig1Measure := isPermuton_fig1Measure.isProbabilityMeasure
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1 / 2 + p.1 / 2, 1 / 2 + p.2 / 2)
  let μ₁ : Measure (ℝ × ℝ) :=
    ProbabilityTheory.unitUniformMeasure.map (fun u : ℝ ↦ (u / 2, u / 2))
  let μ₂ : Measure (ℝ × ℝ) := ProbabilityTheory.Permuton.indep.toMeasure.map φ
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have _ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let ν (t : Finset (Fin 3)) (i : Fin 3) : Measure (ℝ × ℝ) := if i ∈ t then μ₂ else μ₁
  have _ (t : Finset (Fin 3)) (i : Fin 3) : IsProbabilityMeasure (ν t i) := by
    dsimp [ν]; split_ifs <;> infer_instance
  let A : Set (Fin 3 → ℝ × ℝ) := ProbabilityTheory.inducedPatternPerm h3 ⁻¹' {pat132}
  let A₁₂₃ : Set (Fin 3 → ℝ × ℝ) :=
    ProbabilityTheory.inducedPatternPerm h3 ⁻¹' {PatternPerm.increasingPerm 3 h3}
  have hA_meas : MeasurableSet A :=
    (ProbabilityTheory.measurable_inducedPatternPerm h3) (MeasurableSet.singleton pat132)
  have hpi_eq : Measure.pi (fun _ : Fin 3 ↦ fig1Measure) =
      ENNReal.ofReal (1 / 8 : ℝ) • ∑ t : Finset (Fin 3), Measure.pi (ν t) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, finset_sum_measure_apply_ex, Finset.mul_sum]
    have hlhs : (∏ i : Fin 3, fig1Measure (s i)) =
        ∏ i : Fin 3, (ENNReal.ofReal (1 / 2 : ℝ) * μ₂ (s i) +
          ENNReal.ofReal (1 / 2 : ℝ) * μ₁ (s i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [fig1Measure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_comm]
    rw [hlhs, Fintype.prod_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Measure.pi_pi]
    have hprod : (∏ i ∈ t, ENNReal.ofReal (1 / 2 : ℝ) * μ₂ (s i)) *
          (∏ i ∈ tᶜ, ENNReal.ofReal (1 / 2 : ℝ) * μ₁ (s i)) =
        ∏ i : Fin 3, (ENNReal.ofReal (1 / 2 : ℝ) * ν t i (s i)) := by
      rw [mul_comm, ← Finset.prod_compl_mul_prod t
        (fun i ↦ ENNReal.ofReal (1 / 2 : ℝ) * ν t i (s i))]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [ν, Finset.mem_compl.mp hi]
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [ν, hi]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hae_dist (t : Finset (Fin 3)) :
      ∀ᵐ z ∂Measure.pi (ν t), ProbabilityTheory.IsDistinctCoords z := by
    rw [ae_iff]
    have h0 : (Measure.pi fun _ : Fin 3 ↦ fig1Measure)
        {z | ¬ProbabilityTheory.IsDistinctCoords z} = 0 := by
      rw [← toMeasure_fig1Permuton]
      exact ProbabilityTheory.ae_isDistinctCoords fig1Permuton 3
    rw [hpi_eq, smul_apply, smul_eq_mul, finset_sum_measure_apply_ex] at h0
    have hmul0 := (mul_eq_zero.mp h0).resolve_left (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact (Finset.sum_eq_zero_iff.mp hmul0) t (Finset.mem_univ t)
  have hae_μ₁ : ∀ᵐ q ∂μ₁, q.1 = q.2 ∧ q.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    dsimp [μ₁]
    have hm : Measurable (fun u : ℝ ↦ (u / 2, u / 2)) := by fun_prop
    have hms : MeasurableSet {q : ℝ × ℝ | q.1 = q.2 ∧ q.1 ∈ Set.Ioo (0 : ℝ) (1 / 2)} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).inter
        (measurableSet_Ioo.preimage measurable_fst)
    rw [ae_map_iff hm.aemeasurable hms]
    have hid := ProbabilityTheory.Permuton.id.ae_mem_Ioo
    rw [ProbabilityTheory.Permuton.id_def,
      ae_map_iff (by fun_prop) (measurableSet_Ioo.prod measurableSet_Ioo)] at hid
    filter_upwards [hid] with u hu
    exact ⟨rfl, by linarith [hu.1.1], by linarith [hu.1.2]⟩
  have hae_μ₂ : ∀ᵐ q ∂μ₂, q.1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ q.2 ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    dsimp [μ₂]; have hm : Measurable φ := by fun_prop
    rw [ae_map_iff hm.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)]
    filter_upwards [ProbabilityTheory.Permuton.indep.ae_mem_Ioo] with p hp
    exact ⟨⟨by dsimp [φ]; linarith [hp.1.1], by dsimp [φ]; linarith [hp.1.2]⟩,
      ⟨by dsimp [φ]; linarith [hp.2.1], by dsimp [φ]; linarith [hp.2.2]⟩⟩
  have hae_box (t : Finset (Fin 3)) :
      ∀ᵐ z ∂Measure.pi (ν t), ∀ i : Fin 3,
        if i ∈ t then (z i).1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ (z i).2 ∈ Set.Ioo (1 / 2 : ℝ) 1
        else (z i).1 = (z i).2 ∧ (z i).1 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    rw [ae_all_iff]; intro i
    have hpt : ∀ᵐ q ∂(ν t i),
        if i ∈ t then q.1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ q.2 ∈ Set.Ioo (1 / 2 : ℝ) 1
        else q.1 = q.2 ∧ q.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      dsimp [ν]; split_ifs <;> assumption
    exact (QuasiMeasurePreserving.tendsto_ae
      (Measure.quasiMeasurePreserving_eval (ν t) i)).eventually hpt
  have hcard_le1 (t : Finset (Fin 3)) (ht : t.card ≤ 1) : (Measure.pi (ν t)).real A = 0 := by
    have hnull : (Measure.pi (ν t)) A = 0 := by
      refine measure_mono_null (t := {z | ¬(ProbabilityTheory.IsDistinctCoords z ∧
          ∀ i : Fin 3, if i ∈ t then (z i).1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
            (z i).2 ∈ Set.Ioo (1 / 2 : ℝ) 1
          else (z i).1 = (z i).2 ∧ (z i).1 ∈ Set.Ioo (0 : ℝ) (1 / 2))}) (fun z hzA ⟨hzD, hzb⟩ ↦ ?_)
        (ae_iff.mp ((hae_dist t).and (hae_box t)))
      obtain ⟨τ, hτ_mono, hiso⟩ :=
        (ProbabilityTheory.inducedPatternPerm_eq_iff_of_isDistinctCoords h3 hzD
          (by decide : pat132.size = 3)).mp hzA
      have hy_gt : (z (τ 2)).2 < (z (τ 1)).2 := (hiso 2 1).mp (by decide)
      have hn1 : τ 1 ∉ t := fun h1t ↦ by
        have hb1 := hzb (τ 1); simp only [h1t, ↓reduceIte] at hb1
        have hx2 : (1 / 2 : ℝ) < (z (τ 2)).1 := hb1.1.1.trans (hτ_mono (by decide))
        have h2t : τ 2 ∈ t := by
          by_contra hn2; have hb2 := hzb (τ 2); simp only [hn2, ↓reduceIte] at hb2
          linarith [hb2.2.2]
        have hsub : ({τ 1, τ 2} : Finset (Fin 3)) ⊆ t := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : ({τ 1, τ 2} : Finset (Fin 3)).card = 2 :=
          Finset.card_pair fun h ↦ by have := τ.injective h; omega
        have := Finset.card_le_card hsub; omega
      have hb1 := hzb (τ 1); simp only [hn1, ↓reduceIte] at hb1
      by_cases h2t : τ 2 ∈ t
      · have hb2 := hzb (τ 2); simp only [h2t, ↓reduceIte] at hb2
        linarith [hb1.1, hb1.2.2, hb2.2.1]
      · have hb2 := hzb (τ 2); simp only [h2t, ↓reduceIte] at hb2
        have hx12 := hτ_mono (by decide : (1 : Fin 3) < 2)
        linarith [hb1.1, hb2.1]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hcard3 (t : Finset (Fin 3)) (ht : t.card = 3) : (Measure.pi (ν t)).real A = 1 / 6 := by
    have ht_univ : t = Finset.univ := Finset.eq_univ_of_card t (by simpa using ht)
    subst ht_univ
    have hmap_pi : (Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.Permuton.indep.toMeasure).map
        (fun z i ↦ φ (z i)) = Measure.pi (ν Finset.univ) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
      have hpre : (fun z : Fin 3 → ℝ × ℝ ↦ fun i ↦ φ (z i)) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun i ↦ φ ⁻¹' s i) := by ext z; simp
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [ν, μ₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h,
        Measure.map_apply (by fun_prop) (hs i)]
    rw [← hmap_pi, map_measureReal_apply (by fun_prop) hA_meas]
    have hae_eq : ((fun z : Fin 3 → ℝ × ℝ ↦ fun i ↦ φ (z i)) ⁻¹' A) =ᵐ[
        Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.Permuton.indep.toMeasure] A := by
      filter_upwards [ProbabilityTheory.ae_isDistinctCoords
        ProbabilityTheory.Permuton.indep 3] with z hz
      have hφD : ProbabilityTheory.IsDistinctCoords (fun i ↦ φ (z i)) := by
        rw [ProbabilityTheory.isDistinctCoords_def]
        exact ⟨fun a b h ↦ hz.fst (by dsimp [φ] at h; linarith),
          fun a b h ↦ hz.snd (by dsimp [φ] at h; linarith)⟩
      simp only [Set.mem_preimage, A, Set.mem_singleton_iff,
        ProbabilityTheory.inducedPatternPerm_eq_iff_of_isDistinctCoords h3 hφD
          (by decide : pat132.size = 3),
        ProbabilityTheory.inducedPatternPerm_eq_iff_of_isDistinctCoords h3 hz
          (by decide : pat132.size = 3)]
      exact exists_congr fun τ ↦ ⟨fun ⟨hm, hi⟩ ↦
        ⟨fun a b hab ↦ by have := hm hab; dsimp [φ] at this; linarith,
         fun a b ↦ (hi a b).trans ⟨fun h ↦ by dsimp [φ] at h; linarith,
           fun h ↦ by dsimp [φ]; linarith⟩⟩,
        fun ⟨hm, hi⟩ ↦
        ⟨fun a b hab ↦ by have := hm hab; dsimp [φ]; linarith,
         fun a b ↦ (hi a b).trans ⟨fun h ↦ by dsimp [φ]; linarith,
           fun h ↦ by dsimp [φ] at h; linarith⟩⟩⟩
    rw [measureReal_congr hae_eq]
    have hlaw := sampledPermLaw_indep_three_real pat132 (by decide)
    rw [ProbabilityTheory.Permuton.sampledPermLaw_def,
      map_measureReal_apply (ProbabilityTheory.measurable_inducedPatternPerm h3)
        (MeasurableSet.singleton _)] at hlaw
    exact hlaw
  have hcard2 (t : Finset (Fin 3)) (ht : t.card = 2) : (Measure.pi (ν t)).real A = 1 / 2 := by
    let flipY : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, 3 / 2 - q.2)
    have hμ₂_flip : μ₂.map flipY = μ₂ := by
      dsimp [μ₂]
      have hcomp : flipY ∘ φ = φ ∘ (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) := by
        funext p; exact Prod.ext rfl (by dsimp [flipY, φ]; ring)
      rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp,
        ← Measure.map_map (by fun_prop) (by fun_prop),
        ← ProbabilityTheory.Permuton.toMeasure_reflectSnd,
        ProbabilityTheory.Permuton.reflectSnd_indep]
    let Ft : (Fin 3 → ℝ × ℝ) → (Fin 3 → ℝ × ℝ) :=
      fun z i ↦ if i ∈ t then flipY (z i) else z i
    have hmFt : Measurable Ft := by
      rw [measurable_pi_iff]; intro i; dsimp [Ft, flipY]
      split_ifs <;> fun_prop
    have hmapFt : (Measure.pi (ν t)).map Ft = Measure.pi (ν t) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hmFt (MeasurableSet.univ_pi hs)]
      have hpre : Ft ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun i ↦ if i ∈ t then flipY ⁻¹' s i else s i) := by
        ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Ft]
        exact ⟨fun h i ↦ by have := h i; split_ifs at this ⊢ <;> exact this,
          fun h i ↦ by have := h i; split_ifs at this ⊢ <;> exact this⟩
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [ν]; split_ifs
      · rw [← Measure.map_apply (by fun_prop) (hs i), hμ₂_flip]
      · rfl
    have hclassify : ∀ z : Fin 3 → ℝ × ℝ, ProbabilityTheory.IsDistinctCoords z →
        (∀ i : Fin 3, if i ∈ t then (z i).1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
          (z i).2 ∈ Set.Ioo (1 / 2 : ℝ) 1
          else (z i).1 = (z i).2 ∧ (z i).1 ∈ Set.Ioo (0 : ℝ) (1 / 2)) →
        (z ∈ A₁₂₃ ∪ A) ∧ (Ft z ∈ A ↔ z ∈ A₁₂₃) := by
      intro z hzD hzb
      let τ := Tuple.sort (fun i ↦ (z i).1)
      have hτ_m : StrictMono (fun i ↦ (z (τ i)).1) :=
        (Tuple.monotone_sort _).strictMono_of_injective (hzD.fst.comp τ.injective)
      have hn0 : τ 0 ∉ t := fun h0t ↦ by
        have hb0 := hzb (τ 0); simp only [h0t, ↓reduceIte] at hb0
        have h1t : τ 1 ∈ t := by
          by_contra hn1; have hb1 := hzb (τ 1); simp only [hn1, ↓reduceIte] at hb1
          linarith [hb0.1.1, hb1.2.2, hτ_m (by decide : (0 : Fin 3) < 1)]
        have h2t : τ 2 ∈ t := by
          by_contra hn2; have hb2 := hzb (τ 2); simp only [hn2, ↓reduceIte] at hb2
          linarith [hb0.1.1, hb2.2.2, hτ_m (by decide : (0 : Fin 3) < 2)]
        have huniv : t = Finset.univ := by
          ext x
          obtain ⟨k, rfl⟩ := τ.surjective x
          fin_cases k <;> simp [h0t, h1t, h2t]
        rw [huniv] at ht; exact absurd ht (by decide)
      have htc_sub : tᶜ = {τ 0} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hn0))
          (by rw [Finset.card_compl, Fintype.card_fin, ht, Finset.card_singleton])).symm
      have h1t : τ 1 ∈ t := by
        by_contra hn1
        have : τ 1 = τ 0 := Finset.mem_singleton.mp (htc_sub ▸ Finset.mem_compl.mpr hn1)
        exact absurd (τ.injective this) (by decide)
      have h2t : τ 2 ∈ t := by
        by_contra hn2
        have : τ 2 = τ 0 := Finset.mem_singleton.mp (htc_sub ▸ Finset.mem_compl.mpr hn2)
        exact absurd (τ.injective this) (by decide)
      have hb0 := hzb (τ 0); simp only [hn0, ↓reduceIte] at hb0
      have hb1 := hzb (τ 1); simp only [h1t, ↓reduceIte] at hb1
      have hb2 := hzb (τ 2); simp only [h2t, ↓reduceIte] at hb2
      have hFtD : ProbabilityTheory.IsDistinctCoords (Ft z) := by
        rw [ProbabilityTheory.isDistinctCoords_def]
        refine ⟨fun a b hab ↦ hzD.fst ?_, fun a b hab ↦ ?_⟩
        · dsimp [Ft, flipY] at hab
          have ha : (if a ∈ t then ((z a).1, 3 / 2 - (z a).2) else z a).1 = (z a).1 := by
            split_ifs <;> rfl
          have hb : (if b ∈ t then ((z b).1, 3 / 2 - (z b).2) else z b).1 = (z b).1 := by
            split_ifs <;> rfl
          rwa [ha, hb] at hab
        · have hba := hzb a; have hbb := hzb b
          dsimp [Ft, flipY] at hab
          split_ifs at hab hba hbb with hat hbt
          · exact hzD.snd (by linarith : (z a).2 = (z b).2)
          · exfalso; linarith [hba.2.2, hbb.1, hbb.2.2]
          · exfalso; linarith [hbb.2.2, hba.1, hba.2.2]
          · exact hzD.snd hab
      have hFt_fst (i : Fin 3) : (Ft z i).1 = (z i).1 := by dsimp [Ft, flipY]; split_ifs <;> rfl
      have hFt_m : StrictMono (fun i ↦ (Ft z (τ i)).1) := by simpa [hFt_fst] using hτ_m
      have hne_y12 : (z (τ 1)).2 ≠ (z (τ 2)).2 :=
        fun h ↦ absurd (τ.injective (hzD.snd h)) (by decide)
      have hsz123 : (PatternPerm.increasingPerm 3 h3).size = 3 :=
        PatternPerm.size_increasingPerm 3 h3
      have hsz132 : pat132.size = 3 := rfl
      have h_mk123 (w : Fin 3 → ℝ × ℝ) (hwD : ProbabilityTheory.IsDistinctCoords w)
          (hwM : StrictMono (fun i ↦ (w (τ i)).1))
          (h01 : (w (τ 0)).2 < (w (τ 1)).2) (h12 : (w (τ 1)).2 < (w (τ 2)).2) :
          w ∈ A₁₂₃ := by
        rw [Set.mem_preimage, Set.mem_singleton_iff,
          ProbabilityTheory.inducedPatternPerm_eq_iff_of_isDistinctCoords h3 hwD hsz123]
        refine ⟨τ, hwM, fun a b ↦ ?_⟩
        change (PatternPerm.increasingPerm 3 h3).perm (a.cast hsz123.symm) <
          (PatternPerm.increasingPerm 3 h3).perm (b.cast hsz123.symm) ↔ (w (τ a)).2 < (w (τ b)).2
        simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.coe_one, id_eq, Fin.lt_def,
          Fin.val_cast]
        rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
        all_goals constructor <;> intro h
        all_goals first | decide | exact absurd h (by decide) | linarith [h01, h12]
      have h_mk132 (w : Fin 3 → ℝ × ℝ) (hwD : ProbabilityTheory.IsDistinctCoords w)
          (hwM : StrictMono (fun i ↦ (w (τ i)).1))
          (h02 : (w (τ 0)).2 < (w (τ 2)).2) (h21 : (w (τ 2)).2 < (w (τ 1)).2) :
          w ∈ A := by
        rw [Set.mem_preimage, Set.mem_singleton_iff,
          ProbabilityTheory.inducedPatternPerm_eq_iff_of_isDistinctCoords h3 hwD hsz132]
        refine ⟨τ, hwM, fun a b ↦ ?_⟩
        change pat132.perm a < pat132.perm b ↔ (w (τ a)).2 < (w (τ b)).2
        rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
        all_goals constructor <;> intro h
        all_goals first | decide | exact absurd h (by decide) | linarith [h02, h21]
      have hFt0 : (Ft z (τ 0)).2 = (z (τ 0)).2 := by simp [Ft, hn0]
      have hFt1 : (Ft z (τ 1)).2 = 3 / 2 - (z (τ 1)).2 := by simp [Ft, flipY, h1t]
      have hFt2 : (Ft z (τ 2)).2 = 3 / 2 - (z (τ 2)).2 := by simp [Ft, flipY, h2t]
      have hdisj_pt : ∀ w, ¬(w ∈ A₁₂₃ ∧ w ∈ A) := fun w ⟨h1, h2⟩ ↦ by
        have hp := congrArg (fun q : PatternPerm ↦
          (q.perm ⟨1 % q.size, Nat.mod_lt 1 q.size_pos⟩ : ℕ)) (h1.symm.trans h2)
        simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.coe_one, id_eq] at hp
        rw [PatternPerm.size_increasingPerm] at hp
        exact absurd hp (by decide)
      rcases lt_or_gt_of_ne hne_y12 with hy | hy
      · have hz123 : z ∈ A₁₂₃ := h_mk123 z hzD hτ_m (by linarith [hb0.1, hb0.2.2, hb1.2.1]) hy
        have hFz132 : Ft z ∈ A := h_mk132 (Ft z) hFtD hFt_m
          (by rw [hFt0, hFt2]; linarith [hb0.1, hb0.2.2, hb2.2.2])
          (by rw [hFt1, hFt2]; linarith)
        exact ⟨Or.inl hz123, ⟨fun _ ↦ hz123, fun _ ↦ hFz132⟩⟩
      · have hz132 : z ∈ A := h_mk132 z hzD hτ_m (by linarith [hb0.1, hb0.2.2, hb2.2.1]) hy
        have hFz123 : Ft z ∈ A₁₂₃ := h_mk123 (Ft z) hFtD hFt_m
          (by rw [hFt0, hFt1]; linarith [hb0.1, hb0.2.2, hb1.2.2])
          (by rw [hFt1, hFt2]; linarith)
        exact ⟨Or.inr hz132,
          ⟨fun hFA ↦ absurd ⟨hFz123, hFA⟩ (hdisj_pt _),
           fun hzA123 ↦ absurd ⟨hzA123, hz132⟩ (hdisj_pt _)⟩⟩
    have hae_union : (Set.univ : Set (Fin 3 → ℝ × ℝ)) =ᵐ[Measure.pi (ν t)] (A₁₂₃ ∪ A) := by
      filter_upwards [hae_dist t, hae_box t] with z hzD hzb
      exact ⟨fun _ ↦ (hclassify z hzD hzb).1, fun _ ↦ trivial⟩
    have hae_flip : (Ft ⁻¹' A) =ᵐ[Measure.pi (ν t)] A₁₂₃ := by
      filter_upwards [hae_dist t, hae_box t] with z hzD hzb
      exact (hclassify z hzD hzb).2
    have hdisj_A : Disjoint A₁₂₃ A := Set.disjoint_left.mpr fun z h1 h2 ↦ by
      have hp := congrArg (fun q : PatternPerm ↦
        (q.perm ⟨1 % q.size, Nat.mod_lt 1 q.size_pos⟩ : ℕ)) (h1.symm.trans h2)
      simp only [PatternPerm.perm_increasingPerm, Equiv.Perm.coe_one, id_eq] at hp
      rw [PatternPerm.size_increasingPerm] at hp
      exact absurd hp (by decide)
    have hsum1 : (1 : ℝ) = (Measure.pi (ν t)).real A₁₂₃ + (Measure.pi (ν t)).real A := by
      rw [← probReal_univ (μ := Measure.pi (ν t)), measureReal_congr hae_union,
        measureReal_union hdisj_A hA_meas]
    have heq_flip : (Measure.pi (ν t)).real A = (Measure.pi (ν t)).real A₁₂₃ := by
      calc (Measure.pi (ν t)).real A = ((Measure.pi (ν t)).map Ft).real A := by rw [hmapFt]
        _ = (Measure.pi (ν t)).real (Ft ⁻¹' A) := map_measureReal_apply hmFt hA_meas
        _ = (Measure.pi (ν t)).real A₁₂₃ := measureReal_congr hae_flip
    linarith
  rw [ProbabilityTheory.Permuton.sampledPermLaw_def, toMeasure_fig1Permuton,
    map_measureReal_apply (ProbabilityTheory.measurable_inducedPatternPerm h3)
      (MeasurableSet.singleton _)]
  change (Measure.pi fun _ : Fin 3 ↦ fig1Measure).real A = 5 / 24
  rw [hpi_eq, measureReal_def, smul_apply, smul_eq_mul, finset_sum_measure_apply_ex,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_sum (fun t _ ↦ measure_ne_top _ _)]
  have hval (t : Finset (Fin 3)) : ((Measure.pi (ν t)) A).toReal =
      if t.card = 3 then 1 / 6 else if t.card = 2 then 1 / 2 else 0 := by
    rw [← measureReal_def]
    have hle3 : t.card ≤ 3 := (Finset.card_le_univ t).trans_eq (Fintype.card_fin 3)
    split_ifs with h3c h2c
    · exact hcard3 t h3c
    · exact hcard2 t h2c
    · exact hcard_le1 t (by omega)
  simp_rw [hval]
  have hsets : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [hsets]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, (rfl : (∅ : Finset (Fin 3)).card = 0),
    (rfl : ({0} : Finset (Fin 3)).card = 1), (rfl : ({1} : Finset (Fin 3)).card = 1),
    (rfl : ({2} : Finset (Fin 3)).card = 1), (by decide : ({0, 1} : Finset (Fin 3)).card = 2),
    (by decide : ({0, 2} : Finset (Fin 3)).card = 2),
    (by decide : ({1, 2} : Finset (Fin 3)).card = 2),
    (by decide : ({0, 1, 2} : Finset (Fin 3)).card = 3)]
  norm_num

end Papers.arxiv_2605_02298
