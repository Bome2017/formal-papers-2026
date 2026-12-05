module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31969.ContactExamples
public import Papers.arxiv_2606_31969.ThermalFreeEnergy

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Effective Temperature, Qubit and Qutrit Examples, and Sharpness

Formalization of the effective inverse temperature $\beta^*(\rho)$, its
relative-entropy minimization property, Section 3.2 Examples (1) ($d = 2$) and (2) ($d = 3$,
`\label{Est1}`–`\label{Est2}`), and the qutrit non-differentiability / non-analyticity sharpness
witness across $\bar Q_{\mathrm{A}}(0) = 0$ from Joye and Merkli (`arXiv:2606.31969v1`).

## Main declarations

- `expectedSystemEnergy`, `effectiveTemperature`, `strictAnti_expectedSystemEnergy_systemGibbs`,
  `tendsto_expectedSystemEnergy_systemGibbs_atTop`,
  `tendsto_expectedSystemEnergy_systemGibbs_atBot`,
  `existsUnique_effectiveTemperature`, `expectedSystemEnergy_systemGibbs_effectiveTemperature`,
  `relativeEntropy_effectiveTemperature_le`, `relativeEntropy_effectiveTemperature_eq_iff`.
- Qubit ($d = 2$): `upperHeatFlow_fin_two`, `lowerHeatFlow_fin_two`,
  `extendedHeatFlow_fin_two_zero`, `deriv_upperHeatFlow_fin_two_zero`,
  `deriv_lowerHeatFlow_fin_two_zero`, `not_differentiableAt_extendedHeatFlow_fin_two_zero`,
  `contactTemperature_fin_two`, `extendedHeatFlow_eq_zero_iff_population_systemGibbs_fin_two`,
  `qubitCoherentState`, `isDensityMatrix_qubitCoherentState`,
  `stateContactTemperature_qubitCoherentState`, `qubitCoherentState_ne_systemGibbs`,
  `effectiveTemperature_eq_stateContactTemperature_fin_two`.
- Qutrit ($d = 3$): `upperHeatFlow_fin_three`, `lowerHeatFlow_fin_three`,
  `effectiveTemperature_fin_three_iff`, `qutritMidEnergyState`,
  `isDensityMatrix_qutritMidEnergyState`, `effectiveTemperature_qutritMidEnergyState`,
  `tendsto_qutritMidEnergy_upperHeatFlow_atEffectiveTemperature`,
  `eventually_effectiveTemperature_lt_stateContactTemperature`,
  `eventually_stateContactTemperature_lt_effectiveTemperature`,
  `exists_qutrit_effective_contact_separation`.
- Sharpness across $\bar Q_{\mathrm{A}}(0) = 0$: `hasDerivWithinAt_contactTemperature_sharp_Ici`,
  `hasDerivWithinAt_contactTemperature_sharp_Iic`,
  `not_differentiableAt_contactTemperature_sharp`, `not_analyticAt_contactTemperature_sharp`.

## Source correspondence

Section 3 (`\label{thmQbar}`(1) sharpness), Section 3.2, Example (1), and Example (2).

## Formalization Notes

In `arXiv:2606.31969v1`, Section 3.2 Example (1), $\bar Q_{\mathrm{A}}(\beta)
= 0$ determines the diagonal populations of $\rho$ to match $\gamma_\beta$, not the full density
matrix when coherences are present (`qubitCoherentState_ne_systemGibbs`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_31969

/-! ### 1. Effective Inverse Temperature and Relative-Entropy Characterization -/

section EffectiveTemperatureTheory

/-- Expected system energy `\mathrm{Re}\,\mathrm{Tr}(\rho H_{\mathrm{A}})` of a matrix `\rho`. -/
def expectedSystemEnergy {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  RCLike.re (ρ * systemHamiltonianMatrix ε).trace

theorem expectedSystemEnergy_def {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    expectedSystemEnergy ε ρ = RCLike.re (ρ * systemHamiltonianMatrix ε).trace := by rfl

/-- Expansion of `expectedSystemEnergy` as `\sum_j \varepsilon_j p_j(\rho)`. -/
theorem expectedSystemEnergy_eq_sum {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    expectedSystemEnergy ε ρ = ∑ j : Fin d, ε j * population ρ j := by
  rw [expectedSystemEnergy_def]
  change ((ρ * systemHamiltonianMatrix ε).trace).re = _
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, systemHamiltonianMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, population_apply]
  ring

/-- Effective inverse temperature `\beta^*(\rho)`, solving
`\mathrm{Re}\,\mathrm{Tr}(\gamma_\beta H_{\mathrm{A}}) = \mathrm{Re}\,\mathrm{Tr}(\rho
H_{\mathrm{A}})`. -/
def effectiveTemperature {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Function.invFun
    (fun β ↦ expectedSystemEnergy ε ρ - expectedSystemEnergy ε (systemGibbs ε β)) 0

theorem effectiveTemperature_def {d : ℕ} (ε : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    effectiveTemperature ε ρ =
      Function.invFun
        (fun β ↦ expectedSystemEnergy ε ρ - expectedSystemEnergy ε (systemGibbs ε β)) 0 := by
  rfl

private lemma expectedSystemEnergy_systemGibbs_eq_div {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    expectedSystemEnergy ε (systemGibbs ε β) =
      (∑ j : Fin d, ε j * Real.exp (-β * ε j)) / ∑ j : Fin d, Real.exp (-β * ε j) := by
  rw [expectedSystemEnergy_eq_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [population_systemGibbs, mul_div_assoc']

private lemma hasDerivAt_exp_neg_mul' (a β : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-x * a)) (-a * Real.exp (-β * a)) β := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x * a) (-a) β := by
    simpa using (hasDerivAt_id' β).neg.mul_const a
  convert h1.exp using 1; ring

private lemma tendsto_finset_sum_nhds {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasDerivAt_expectedSystemEnergy_systemGibbs {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (β : ℝ) :
    HasDerivAt (fun x ↦ expectedSystemEnergy ε (systemGibbs ε x))
      (-∑ j : Fin d, (ε j - expectedSystemEnergy ε (systemGibbs ε β)) ^ 2 *
        population (systemGibbs ε β) j) β := by
  let N : ℝ → ℝ := fun x ↦ ∑ j : Fin d, ε j * Real.exp (-x * ε j)
  let Z : ℝ → ℝ := fun x ↦ ∑ j : Fin d, Real.exp (-x * ε j)
  set S2 := ∑ j : Fin d, ε j ^ 2 * Real.exp (-β * ε j)
  have hZ_pos : 0 < Z β := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hN : HasDerivAt N (-S2) β := by
    dsimp only [S2]; rw [← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun j _ ↦ by
      convert (hasDerivAt_exp_neg_mul' (ε j) β).const_mul (ε j) using 1; ring
  have hZ : HasDerivAt Z (-N β) β := by
    dsimp only [N]; rw [← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun j _ ↦ by
      convert hasDerivAt_exp_neg_mul' (ε j) β using 1; ring
  have hdiv : HasDerivAt (fun x ↦ expectedSystemEnergy ε (systemGibbs ε x))
      (((-S2) * Z β - N β * -N β) / Z β ^ 2) β :=
    (hN.fun_div hZ hZ_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ expectedSystemEnergy_systemGibbs_eq_div ε x)
  refine hdiv.congr_deriv ?_
  set E := expectedSystemEnergy ε (systemGibbs ε β)
  have hE : N β / Z β = E := (expectedSystemEnergy_systemGibbs_eq_div ε β).symm
  have hsum_p := sum_population_eq_one (isDensityMatrix_systemGibbs ε β)
  have hsum_ep := (expectedSystemEnergy_eq_sum ε (systemGibbs ε β)).symm
  have hsq_sum : ∑ j : Fin d, ε j ^ 2 * population (systemGibbs ε β) j = S2 / Z β := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [population_systemGibbs, mul_div_assoc']
  have hvar : ∑ j : Fin d, (ε j - E) ^ 2 * population (systemGibbs ε β) j = S2 / Z β - E ^ 2 := by
    have h1 : ∀ j, (ε j - E) ^ 2 * population (systemGibbs ε β) j =
        ε j ^ 2 * population (systemGibbs ε β) j - 2 * E * (ε j * population (systemGibbs ε β) j) +
          E ^ 2 * population (systemGibbs ε β) j := fun j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p, hsum_ep,
      hsq_sum]
    ring
  rw [hvar, ← hE]; field_simp [hZ_pos.ne']; ring

/-- Strict decrease of `\beta \mapsto \mathrm{Re}\,\mathrm{Tr}(\gamma_\beta H_{\mathrm{A}})` when
`2 ≤ d` and `StrictMono ε`. -/
theorem strictAnti_expectedSystemEnergy_systemGibbs {d : ℕ} (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    StrictAnti (fun β ↦ expectedSystemEnergy ε (systemGibbs ε β)) := by
  have : NeZero d := ⟨by omega⟩
  rw [← strictAntiOn_univ]
  refine strictAntiOn_of_deriv_neg convex_univ (fun β _ ↦
    (hasDerivAt_expectedSystemEnergy_systemGibbs ε β).continuousAt.continuousWithinAt) fun β _ ↦ ?_
  rw [(hasDerivAt_expectedSystemEnergy_systemGibbs ε β).deriv, neg_lt_zero]
  have hp_pos : ∀ j : Fin d, 0 < population (systemGibbs ε β) j := fun j ↦ by
    rw [population_systemGibbs]
    exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  let j₁ : Fin d := ⟨1, by omega⟩
  have hne : ε 0 ≠ ε j₁ := (hε (Fin.lt_def.mpr Nat.zero_lt_one)).ne
  by_cases h0 : ε 0 = expectedSystemEnergy ε (systemGibbs ε β)
  · exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (sq_nonneg _) (hp_pos j).le)
      ⟨j₁, Finset.mem_univ j₁, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr
        fun h ↦ hne (h0.trans h.symm))) (hp_pos j₁)⟩
  · exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (sq_nonneg _) (hp_pos j).le)
      ⟨0, Finset.mem_univ 0, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h0)) (hp_pos 0)⟩

private lemma tendsto_gibbs_limit {d : ℕ} (ε : Fin d → ℝ) (i₀ : Fin d)
    (l : Filter ℝ) (hl : ∀ j ≠ i₀, Tendsto (fun β : ℝ ↦ Real.exp (-β * (ε j - ε i₀))) l (𝓝 0)) :
    Tendsto (fun β ↦ expectedSystemEnergy ε (systemGibbs ε β)) l (𝓝 (ε i₀)) := by
  have hpop : ∀ β : ℝ, ∀ j : Fin d,
      population (systemGibbs ε β) j =
        Real.exp (-β * (ε j - ε i₀)) / ∑ k : Fin d, Real.exp (-β * (ε k - ε i₀)) := fun β j ↦ by
    rw [population_systemGibbs, ← mul_div_mul_left _ _ (Real.exp_pos (β * ε i₀)).ne',
      Finset.mul_sum, ← Real.exp_add]
    congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← Real.exp_add]; congr 1; ring
  have hlim_exp : ∀ j : Fin d,
      Tendsto (fun β : ℝ ↦ Real.exp (-β * (ε j - ε i₀))) l
        (𝓝 (if j = i₀ then (1 : ℝ) else 0)) := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := l))
    · rw [ite_eq_right hj]; exact hl j hj
  have hdenom : Tendsto (fun β : ℝ ↦ ∑ k : Fin d, Real.exp (-β * (ε k - ε i₀))) l (𝓝 1) := by
    simpa using tendsto_finset_sum_nhds Finset.univ fun k _ ↦ hlim_exp k
  have hterm : ∀ j : Fin d,
      Tendsto (fun β : ℝ ↦ ε j * population (systemGibbs ε β) j) l
        (𝓝 (if j = i₀ then ε i₀ else 0)) := fun j ↦ by
    have h1 := (((hlim_exp j).div hdenom one_ne_zero).const_mul (ε j)).congr
      fun β ↦ by simp only [Pi.div_apply]; rw [← hpop β j]
    by_cases hj : j = i₀
    · subst hj; rw [show ε j * ((if j = j then (1 : ℝ) else 0) / 1) = ε j by simp] at h1
      rwa [show (if j = j then ε j else 0) = ε j by simp]
    · rw [show ε j * ((if j = i₀ then (1 : ℝ) else 0) / 1) = 0 by simp [hj]] at h1
      rwa [show (if j = i₀ then ε i₀ else 0) = 0 by simp [hj]]
  simpa using (tendsto_finset_sum_nhds Finset.univ fun j _ ↦ hterm j).congr
    fun β ↦ (expectedSystemEnergy_eq_sum ε (systemGibbs ε β)).symm

/-- Low-temperature limit `\lim_{\beta \to +\infty} \mathrm{Re}\,\mathrm{Tr}(\gamma_\beta
H_{\mathrm{A}}) = \varepsilon_0`. -/
theorem tendsto_expectedSystemEnergy_systemGibbs_atTop {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    Tendsto (fun β ↦ expectedSystemEnergy ε (systemGibbs ε β)) atTop (𝓝 (ε 0)) :=
  tendsto_gibbs_limit ε 0 atTop fun j hj ↦ Real.tendsto_exp_atBot.comp
    ((Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (sub_pos.mpr
      (hε (Fin.pos_iff_ne_zero.mpr hj)))) tendsto_id).congr fun β ↦ by dsimp; ring)

/-- High-temperature negative-`\beta` limit `\lim_{\beta \to -\infty}
\mathrm{Re}\,\mathrm{Tr}(\gamma_\beta H_{\mathrm{A}}) = \varepsilon_{d-1}`. -/
theorem tendsto_expectedSystemEnergy_systemGibbs_atBot {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    Tendsto (fun β ↦ expectedSystemEnergy ε (systemGibbs ε β)) atBot (𝓝 (ε (lastIdx d))) :=
  tendsto_gibbs_limit ε (lastIdx d) atBot fun j hj ↦ by
    have hjlt : j < lastIdx d := Fin.lt_def.mpr (by
      have := j.isLt; have hne := Fin.val_ne_of_ne hj; rw [val_lastIdx] at hne ⊢; omega)
    exact Real.tendsto_exp_atBot.comp
      ((Tendsto.atBot_mul_const (sub_pos.mpr (hε hjlt)) tendsto_id).congr fun β ↦ by dsimp; ring)

/-- Any density matrix other than the ground state has expected system energy strictly above
`\varepsilon_0`. -/
theorem expectedSystemEnergy_gt_of_ne_eigenstateDensity {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (h0 : ρ ≠ eigenstateDensity 0) :
    ε 0 < expectedSystemEnergy ε ρ := by
  have hp0 := population_nonneg hρ.posSemidef
  have hsum := sum_population_eq_one hρ
  have hp0_lt : population ρ 0 < 1 :=
    lt_of_le_of_ne (Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ (0 : Fin d)) |>.trans
      hsum.le) fun h1 ↦ h0 ((eq_eigenstateDensity_iff_population_eq_one hρ 0).mpr h1)
  have hex : ∃ j : Fin d, 0 < j.1 ∧ 0 < population ρ j := by
    by_contra! hzero
    have h1 : ∑ j ∈ Finset.univ.erase 0, population ρ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ le_antisymm
        (hzero j (Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))) (hp0 j)
    linarith [Finset.add_sum_erase Finset.univ (population ρ) (Finset.mem_univ (0 : Fin d))]
  obtain ⟨j₁, hj₁, hpj₁⟩ := hex
  rw [expectedSystemEnergy_eq_sum, ← sub_pos,
    show ∑ j : Fin d, ε j * population ρ j - ε 0 = ∑ j : Fin d, (ε j - ε 0) * population ρ j by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hε.monotone (Fin.zero_le j)))
    (hp0 j)) ⟨j₁, Finset.mem_univ j₁, mul_pos (sub_pos.mpr (hε (Fin.lt_def.mpr hj₁))) hpj₁⟩

/-- Any density matrix other than the highest eigenstate has expected system energy strictly below
`\varepsilon_{d-1}`. -/
theorem expectedSystemEnergy_lt_of_ne_eigenstateDensity {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hd : ρ ≠ eigenstateDensity (lastIdx d)) :
    expectedSystemEnergy ε ρ < ε (lastIdx d) := by
  have hp0 := population_nonneg hρ.posSemidef
  have hsum := sum_population_eq_one hρ
  have hplast_lt : population ρ (lastIdx d) < 1 :=
    lt_of_le_of_ne (Finset.single_le_sum (fun j _ ↦ hp0 j)
      (Finset.mem_univ (lastIdx d)) |>.trans hsum.le) fun h1 ↦
      hd ((eq_eigenstateDensity_iff_population_eq_one hρ (lastIdx d)).mpr h1)
  have hex : ∃ j : Fin d, j.1 + 1 < d ∧ 0 < population ρ j := by
    by_contra! hzero
    have h1 : ∑ j ∈ Finset.univ.erase (lastIdx d), population ρ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ le_antisymm (hzero j (by
        have hjne : j.1 ≠ d - 1 := fun h ↦
          (Finset.mem_erase.mp hj).1 (Fin.ext (h.trans (val_lastIdx d).symm))
        have := j.isLt; omega)) (hp0 j)
    linarith [Finset.add_sum_erase Finset.univ (population ρ) (Finset.mem_univ (lastIdx d))]
  obtain ⟨j₀, hj₀, hpj₀⟩ := hex
  rw [expectedSystemEnergy_eq_sum, ← sub_pos,
    show ε (lastIdx d) - ∑ j : Fin d, ε j * population ρ j =
        ∑ j : Fin d, (ε (lastIdx d) - ε j) * population ρ j by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]]
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hε.monotone (Fin.le_iff_val_le_val.mpr (by
      rw [val_lastIdx]; exact Nat.le_pred_of_lt j.isLt)))) (hp0 j))
    ⟨j₀, Finset.mem_univ j₀,
      mul_pos (sub_pos.mpr (hε (Fin.lt_def.mpr (by rw [val_lastIdx]; omega)))) hpj₀⟩

/-- Existence and uniqueness of `\beta^*(\rho) \in \mathbb{R}` matching `expectedSystemEnergy ε ρ`
whenever `\varepsilon_0 < \mathrm{Re}\,\mathrm{Tr}(\rho H_{\mathrm{A}}) < \varepsilon_{d-1}`. -/
theorem existsUnique_effectiveTemperature {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hlo : ε 0 < expectedSystemEnergy ε ρ)
    (hhi : expectedSystemEnergy ε ρ < ε (lastIdx d)) :
    ∃! β : ℝ, expectedSystemEnergy ε ρ - expectedSystemEnergy ε (systemGibbs ε β) = 0 := by
  have hanti := strictAnti_expectedSystemEnergy_systemGibbs hd hε
  obtain ⟨b, hb⟩ := ((tendsto_order.mp
    (tendsto_expectedSystemEnergy_systemGibbs_atTop hε)).2 _ hlo).exists
  obtain ⟨a, ha⟩ := ((tendsto_order.mp
    (tendsto_expectedSystemEnergy_systemGibbs_atBot hε)).1 _ hhi).exists
  have hcont : Continuous (fun β ↦ expectedSystemEnergy ε ρ -
      expectedSystemEnergy ε (systemGibbs ε β)) :=
    continuous_const.sub (continuous_iff_continuousAt.mpr fun β ↦
      (hasDerivAt_expectedSystemEnergy_systemGibbs ε β).continuousAt)
  have hab : a ≤ b := (hanti.lt_iff_gt.mp (hb.trans ha)).le
  obtain ⟨β₀, _, hβ₀⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨β₀, hβ₀, fun β hβ ↦ hanti.injective (by linarith)⟩

/-- Evaluation identity `\mathrm{Re}\,\mathrm{Tr}(\gamma_{\beta^*(\rho)} H_{\mathrm{A}}) =
\mathrm{Re}\,\mathrm{Tr}(\rho H_{\mathrm{A}})`. -/
theorem expectedSystemEnergy_systemGibbs_effectiveTemperature {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hlo : ε 0 < expectedSystemEnergy ε ρ)
    (hhi : expectedSystemEnergy ε ρ < ε (lastIdx d)) :
    expectedSystemEnergy ε (systemGibbs ε (effectiveTemperature ε ρ)) =
      expectedSystemEnergy ε ρ := by
  obtain ⟨β, hβ, _⟩ := existsUnique_effectiveTemperature hd hε hlo hhi
  have hinv : expectedSystemEnergy ε ρ -
      expectedSystemEnergy ε (systemGibbs ε (effectiveTemperature ε ρ)) = 0 := by
    have hex : ∃ x, expectedSystemEnergy ε ρ -
        expectedSystemEnergy ε (systemGibbs ε x) = 0 := ⟨β, hβ⟩
    rw [effectiveTemperature_def]
    exact Function.invFun_eq hex
  linarith

/-- Characterization `\mathrm{Re}\,\mathrm{Tr}(\gamma_\beta H_{\mathrm{A}}) =
\mathrm{Re}\,\mathrm{Tr}(\rho H_{\mathrm{A}}) \iff \beta = \beta^*(\rho)`. -/
theorem expectedSystemEnergy_systemGibbs_eq_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hlo : ε 0 < expectedSystemEnergy ε ρ)
    (hhi : expectedSystemEnergy ε ρ < ε (lastIdx d)) (β : ℝ) :
    expectedSystemEnergy ε (systemGibbs ε β) = expectedSystemEnergy ε ρ ↔
      β = effectiveTemperature ε ρ := by
  have heff := expectedSystemEnergy_systemGibbs_effectiveTemperature hd hε hlo hhi
  exact ⟨fun h ↦ (strictAnti_expectedSystemEnergy_systemGibbs hd hε).injective (h.trans heff.symm),
    fun h ↦ h ▸ heff⟩

private lemma relativeEntropy_systemGibbs_pythagorean {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hlo : ε 0 < expectedSystemEnergy ε ρ)
    (hhi : expectedSystemEnergy ε ρ < ε (lastIdx d)) (β : ℝ) :
    Matrix.relativeEntropy ρ (systemGibbs ε β) =
      Matrix.relativeEntropy ρ (systemGibbs ε (effectiveTemperature ε ρ)) +
        Matrix.relativeEntropy (systemGibbs ε (effectiveTemperature ε ρ)) (systemGibbs ε β) := by
  set βs := effectiveTemperature ε ρ
  have hγs := isDensityMatrix_systemGibbs ε βs
  have h0_s := (klein_inequality_eq_zero_iff hγs hγs).mpr rfl
  rw [relativeEntropy_systemGibbs ε βs hγs, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0_s
  have hE := expectedSystemEnergy_systemGibbs_effectiveTemperature hd hε hlo hhi
  rw [relativeEntropy_systemGibbs ε β hρ, relativeEntropy_systemGibbs ε βs hρ,
    relativeEntropy_systemGibbs ε β hγs, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp only [freeEnergy_def, ← expectedSystemEnergy_def] at h0_s ⊢
  rw [hE] at h0_s ⊢; linarith

/-- Relative-entropy minimization: `S(\rho \mid \gamma_{\beta^*(\rho)}) \le S(\rho \mid
\gamma_\beta)` for all `\beta \in \mathbb{R}`. -/
theorem relativeEntropy_effectiveTemperature_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hlo : ε 0 < expectedSystemEnergy ε ρ)
    (hhi : expectedSystemEnergy ε ρ < ε (lastIdx d)) (β : ℝ) :
    Matrix.relativeEntropy ρ (systemGibbs ε (effectiveTemperature ε ρ)) ≤
      Matrix.relativeEntropy ρ (systemGibbs ε β) := by
  set βs := effectiveTemperature ε ρ
  have hγs := isDensityMatrix_systemGibbs ε βs
  have hnn := klein_inequality_nonneg hγs (isDensityMatrix_systemGibbs ε β)
  rw [relativeEntropy_systemGibbs_pythagorean hd hε hρ hlo hhi β,
    relativeEntropy_systemGibbs ε βs hρ, relativeEntropy_systemGibbs ε β hγs,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [relativeEntropy_systemGibbs ε β hγs, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
  linarith

/-- Strict uniqueness of the relative-entropy minimizer:
`S(\rho \mid \gamma_{\beta^*(\rho)}) = S(\rho \mid \gamma_\beta) \iff \beta = \beta^*(\rho)`.
-/
theorem relativeEntropy_effectiveTemperature_eq_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (hlo : ε 0 < expectedSystemEnergy ε ρ)
    (hhi : expectedSystemEnergy ε ρ < ε (lastIdx d)) (β : ℝ) :
    Matrix.relativeEntropy ρ (systemGibbs ε (effectiveTemperature ε ρ)) =
        Matrix.relativeEntropy ρ (systemGibbs ε β) ↔
      β = effectiveTemperature ε ρ := by
  set βs := effectiveTemperature ε ρ
  have hγs := isDensityMatrix_systemGibbs ε βs
  have hγ := isDensityMatrix_systemGibbs ε β
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [relativeEntropy_systemGibbs_pythagorean hd hε hρ hlo hhi β,
    relativeEntropy_systemGibbs ε βs hρ, relativeEntropy_systemGibbs ε β hγs,
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  have h0 : Matrix.relativeEntropy (systemGibbs ε βs) (systemGibbs ε β) = 0 := by
    rw [relativeEntropy_systemGibbs ε β hγs, ← EReal.coe_zero, EReal.coe_eq_coe_iff]; linarith
  have hct := congrArg (stateContactTemperature ε) ((klein_inequality_eq_zero_iff hγs hγ).mp h0)
  rwa [stateContactTemperature_systemGibbs hd hε βs, stateContactTemperature_systemGibbs hd hε β,
    eq_comm] at hct

end EffectiveTemperatureTheory

/-! ### 2. Example (1): Qubit (`d = 2`) -/

section QubitExample

/-- Exact closed-form upper heat flow `Q_{\mathrm{A}}^+(\beta)` for `d = 2`. -/
theorem upperHeatFlow_fin_two (ε p : Fin 2 → ℝ) (β : ℝ) :
    upperHeatFlow ε p β =
      (ε 1 - ε 0) / 2 * (Real.exp (-β * (ε 1 - ε 0)) * p 0 - p 1) := by
  simp [Fin.sum_univ_two]; ring

/-- Exact closed-form lower heat flow `Q_{\mathrm{A}}^-(\beta)` for `d = 2`. -/
theorem lowerHeatFlow_fin_two (ε p : Fin 2 → ℝ) (β : ℝ) :
    lowerHeatFlow ε p β =
      (ε 0 - ε 1) / 2 * (Real.exp (-β * (ε 0 - ε 1)) * p 1 - p 0) := by
  simp [Fin.sum_univ_two]; ring

/-- Value of the two-level extended heat flow at `\beta = 0`. -/
theorem extendedHeatFlow_fin_two_zero (ε p : Fin 2 → ℝ) :
    extendedHeatFlow ε p 0 = (ε 1 - ε 0) / 2 * (p 0 - p 1) := by
  rw [extendedHeatFlow_of_nonpos _ _ le_rfl, lowerHeatFlow_fin_two]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]; ring

/-- Right derivative `\partial_\beta Q_{\mathrm{A}}^+(0)` for `d = 2`. -/
theorem deriv_upperHeatFlow_fin_two_zero (ε p : Fin 2 → ℝ) :
    deriv (upperHeatFlow ε p) 0 = -((ε 1 - ε 0) ^ 2 / 2) * p 0 := by
  rw [show upperHeatFlow ε p = fun β ↦
      (ε 1 - ε 0) / 2 * (Real.exp (-β * (ε 1 - ε 0)) * p 0 - p 1) from
    funext (upperHeatFlow_fin_two ε p)]
  have hd := (((hasDerivAt_exp_neg_mul' (ε 1 - ε 0) 0).mul_const (p 0)).sub_const
    (p 1)).const_mul ((ε 1 - ε 0) / 2)
  rw [hd.deriv]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]; ring

/-- Left derivative `\partial_\beta Q_{\mathrm{A}}^-(0)` for `d = 2`. -/
theorem deriv_lowerHeatFlow_fin_two_zero (ε p : Fin 2 → ℝ) :
    deriv (lowerHeatFlow ε p) 0 = -((ε 1 - ε 0) ^ 2 / 2) * p 1 := by
  rw [show lowerHeatFlow ε p = fun β ↦
      (ε 0 - ε 1) / 2 * (Real.exp (-β * (ε 0 - ε 1)) * p 1 - p 0) from
    funext (lowerHeatFlow_fin_two ε p)]
  have hd := (((hasDerivAt_exp_neg_mul' (ε 0 - ε 1) 0).mul_const (p 1)).sub_const
    (p 0)).const_mul ((ε 0 - ε 1) / 2)
  rw [hd.deriv]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]; ring

/-- Slope kink at `\beta = 0`: for `d = 2` with `\varepsilon_0 \neq \varepsilon_1` and `p_0 \neq
p_1`, `\bar Q_{\mathrm{A}}` is not differentiable at `0`. -/
theorem not_differentiableAt_extendedHeatFlow_fin_two_zero {ε p : Fin 2 → ℝ}
    (hε : ε 0 ≠ ε 1) (hp : p 0 ≠ p 1) :
    ¬ DifferentiableAt ℝ (extendedHeatFlow ε p) 0 := by
  intro hdiff
  have hup_eq : extendedHeatFlow ε p =ᶠ[𝓝[Set.Ici 0] 0] upperHeatFlow ε p :=
    eventually_nhdsWithin_of_forall fun β hβ ↦ by
      rcases lt_or_eq_of_le (Set.mem_Ici.mp hβ) with hpos | rfl
      · exact extendedHeatFlow_of_pos ε p hpos
      · rw [extendedHeatFlow_of_nonpos ε p le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero]
  have hlo_eq : extendedHeatFlow ε p =ᶠ[𝓝[Set.Iic 0] 0] lowerHeatFlow ε p :=
    eventually_nhdsWithin_of_forall fun β hβ ↦ extendedHeatFlow_of_nonpos ε p (Set.mem_Iic.mp hβ)
  have hLup := hdiff.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hup_eq.symm
    (by rw [extendedHeatFlow_of_nonpos ε p le_rfl, upperHeatFlow_zero_eq_lowerHeatFlow_zero])
  have hLlo := hdiff.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hlo_eq.symm
    (extendedHeatFlow_of_nonpos ε p le_rfl).symm
  have hdu : DifferentiableAt ℝ (upperHeatFlow ε p) 0 := by
    rw [show upperHeatFlow ε p = fun β ↦
        (ε 1 - ε 0) / 2 * (Real.exp (-β * (ε 1 - ε 0)) * p 0 - p 1) from
      funext (upperHeatFlow_fin_two ε p)]
    fun_prop
  have hdl : DifferentiableAt ℝ (lowerHeatFlow ε p) 0 := by
    rw [show lowerHeatFlow ε p = fun β ↦
        (ε 0 - ε 1) / 2 * (Real.exp (-β * (ε 0 - ε 1)) * p 1 - p 0) from
      funext (lowerHeatFlow_fin_two ε p)]
    fun_prop
  have heq1 := (hLup.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hdu.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))
  have heq2 := (hLlo.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (hdl.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0))
  rw [deriv_upperHeatFlow_fin_two_zero] at heq1
  rw [deriv_lowerHeatFlow_fin_two_zero] at heq2
  have hsq : -((ε 1 - ε 0) ^ 2 / 2) ≠ 0 :=
    neg_ne_zero.mpr (by have : ε 1 - ε 0 ≠ 0 := sub_ne_zero.mpr hε.symm; positivity)
  exact hp (mul_left_cancel₀ hsq (heq1.symm.trans heq2))

/-- Exact qubit contact temperature:
`\beta_{\mathrm{c}}(p) = (\ln p_0 - \ln p_1) / (\varepsilon_1 - \varepsilon_0)`. -/
theorem contactTemperature_fin_two {ε p : Fin 2 → ℝ} (hε : StrictMono ε)
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    contactTemperature ε p = (Real.log (p 0) - Real.log (p 1)) / (ε 1 - ε 0) := by
  set β := (Real.log (p 0) - Real.log (p 1)) / (ε 1 - ε 0)
  have hmul : β * (ε 1 - ε 0) = Real.log (p 0) - Real.log (p 1) :=
    div_mul_cancel₀ _ (sub_pos.mpr (hε (by decide : (0 : Fin 2) < 1))).ne'
  have hroot : extendedHeatFlow ε p β = 0 := by
    by_cases hβ : 0 < β
    · rw [extendedHeatFlow_of_pos ε p hβ, upperHeatFlow_fin_two,
        show -β * (ε 1 - ε 0) = -(β * (ε 1 - ε 0)) by ring, hmul, neg_sub,
        ← Real.log_div hp1.ne' hp0.ne', Real.exp_log (div_pos hp1 hp0), div_mul_cancel₀ _ hp0.ne',
        sub_self, mul_zero]
    · rw [extendedHeatFlow_of_nonpos ε p (not_lt.mp hβ), lowerHeatFlow_fin_two,
        show -β * (ε 0 - ε 1) = β * (ε 1 - ε 0) by ring, hmul,
        ← Real.log_div hp0.ne' hp1.ne', Real.exp_log (div_pos hp0 hp1), div_mul_cancel₀ _ hp1.ne',
        sub_self, mul_zero]
  have hp_nn : ∀ j : Fin 2, 0 ≤ p j := fun j ↦ by
    fin_cases j
    · exact hp0.le
    · exact hp1.le
  exact ((extendedHeatFlow_eq_zero_iff_eq_contactTemperature hε hp_nn
    ⟨0, by decide, hp0⟩ ⟨1, by decide, hp1⟩).mp hroot).symm

/-- Repaired `\label{gibbstemp}` for `d = 2`: `\bar Q_{\mathrm{A}}(\rho, \beta) = 0` iff the
diagonal populations of `\rho` coincide with those of `\gamma_\beta`. -/
theorem extendedHeatFlow_eq_zero_iff_population_systemGibbs_fin_two
    {ε : Fin 2 → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (β : ℝ) :
    extendedHeatFlow ε (population ρ) β = 0 ↔
      ∀ j : Fin 2, population ρ j = population (systemGibbs ε β) j := by
  have hgap : ε 1 - ε 0 ≠ 0 := (sub_pos.mpr (hε (by decide : (0 : Fin 2) < 1))).ne'
  have hgap' : ε 0 - ε 1 ≠ 0 := (sub_neg.mpr (hε (by decide : (0 : Fin 2) < 1))).ne
  have hgibbs_eq : Real.exp (-β * (ε 1 - ε 0)) * population (systemGibbs ε β) 0 =
      population (systemGibbs ε β) 1 := by
    simp only [population_systemGibbs, mul_div_assoc', ← Real.exp_add]; congr 2; ring
  have hsum_p : population ρ 0 + population ρ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_population_eq_one hρ
  have hsum_g : population (systemGibbs ε β) 0 + population (systemGibbs ε β) 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_population_eq_one (isDensityMatrix_systemGibbs ε β)
  have hflow_iff : extendedHeatFlow ε (population ρ) β = 0 ↔
      Real.exp (-β * (ε 1 - ε 0)) * population ρ 0 = population ρ 1 := by
    by_cases hβ : 0 < β
    · rw [extendedHeatFlow_of_pos _ _ hβ, upperHeatFlow_fin_two, mul_eq_zero,
        or_iff_right (div_ne_zero hgap two_ne_zero), sub_eq_zero]
    · rw [extendedHeatFlow_of_nonpos _ _ (not_lt.mp hβ), lowerHeatFlow_fin_two, mul_eq_zero,
        or_iff_right (div_ne_zero hgap' two_ne_zero), sub_eq_zero]
      have hid : Real.exp (-β * (ε 1 - ε 0)) * Real.exp (-β * (ε 0 - ε 1)) = 1 := by
        rw [← Real.exp_add, show -β * (ε 1 - ε 0) + -β * (ε 0 - ε 1) = 0 by ring, Real.exp_zero]
      exact ⟨fun h ↦ by calc Real.exp (-β * (ε 1 - ε 0)) * population ρ 0
          _ = (Real.exp (-β * (ε 1 - ε 0)) * Real.exp (-β * (ε 0 - ε 1))) * population ρ 1 := by
              rw [← h]; ring
          _ = population ρ 1 := by rw [hid, one_mul],
        fun h ↦ by calc Real.exp (-β * (ε 0 - ε 1)) * population ρ 1
          _ = (Real.exp (-β * (ε 1 - ε 0)) * Real.exp (-β * (ε 0 - ε 1))) * population ρ 0 := by
              rw [← h]; ring
          _ = population ρ 0 := by rw [hid, one_mul]⟩
  rw [hflow_iff]
  refine ⟨fun hp j ↦ ?_, fun hj ↦ by rw [hj 0, hj 1, hgibbs_eq]⟩
  have hcoeff : 1 + Real.exp (-β * (ε 1 - ε 0)) ≠ 0 := by positivity
  have hp0_eq : population ρ 0 = population (systemGibbs ε β) 0 :=
    mul_left_cancel₀ hcoeff (by linarith)
  fin_cases j
  · exact hp0_eq
  · change population ρ 1 = population (systemGibbs ε β) 1; linarith

/-- Coherent `2 × 2` Hermitian matrix with populations `p` and off-diagonal coherence `z`. -/
def qubitCoherentState (p : Fin 2 → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (p 0 : ℂ) else z)
    else (if j = 0 then star z else (p 1 : ℂ))

theorem qubitCoherentState_def (p : Fin 2 → ℝ) (z : ℂ) :
    qubitCoherentState p z = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (p 0 : ℂ) else z)
      else (if j = 0 then star z else (p 1 : ℂ)) := by rfl

@[simp, grind =]
theorem qubitCoherentState_apply (p : Fin 2 → ℝ) (z : ℂ) (i j : Fin 2) :
    qubitCoherentState p z i j =
      if i = 0 then (if j = 0 then (p 0 : ℂ) else z)
      else (if j = 0 then star z else (p 1 : ℂ)) := by rfl

/-- `qubitCoherentState p z` is a density matrix whenever `p 0 > 0`, `p 0 + p 1 = 1`, and
`‖z‖ ^ 2 ≤ p 0 * p 1`. -/
theorem isDensityMatrix_qubitCoherentState {p : Fin 2 → ℝ} (hp0 : 0 < p 0)
    (hsum : p 0 + p 1 = 1) {z : ℂ} (hz : ‖z‖ ^ 2 ≤ p 0 * p 1) :
    (qubitCoherentState p z).IsDensityMatrix := by
  have hherm : (qubitCoherentState p z).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have htr : (qubitCoherentState p z).trace = 1 := by
    simp [Matrix.trace, Fin.sum_univ_two, ← Complex.ofReal_add, hsum]
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, ?_⟩,
    htr⟩
  intro v
  have h00 : star (v 0) * ((p 0 : ℂ) * v 0) = ((p 0 * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, ← Complex.mul_conj,
      mul_comm (v 0)]; rfl
  have h11 : star (v 1) * ((p 1 : ℂ) * v 1) = ((p 1 * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, ← Complex.mul_conj,
      mul_comm (v 1)]; rfl
  have hc : star (star (v 0) * z * v 1) = star (v 1) * (star z * v 0) := by
    simp [star_mul']; ring
  have hcross : star (v 0) * (z * v 1) + star (v 1) * (star z * v 0) =
      ((2 * (star (v 0) * z * v 1).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa [mul_assoc] using (show (star (v 0) * z * v 1 + star (v 1) * (star z * v 0)).re =
        2 * (star (v 0) * z * v 1).re by
        rw [← hc, Complex.add_re, RCLike.star_def, Complex.conj_re]; ring)
    · simpa [mul_assoc] using (show (star (v 0) * z * v 1 + star (v 1) * (star z * v 0)).im = 0 by
        rw [← hc, Complex.add_im, RCLike.star_def, Complex.conj_im]; ring)
  have hmul0 : (qubitCoherentState p z).mulVec v 0 = (p 0 : ℂ) * v 0 + z * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmul1 : (qubitCoherentState p z).mulVec v 1 = star z * v 0 + (p 1 : ℂ) * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hquad : star v ⬝ᵥ (qubitCoherentState p z).mulVec v =
      ((p 0 * ‖v 0‖ ^ 2 + p 1 * ‖v 1‖ ^ 2 + 2 * (star (v 0) * z * v 1).re : ℝ) : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_two, hmul0, hmul1, mul_add]
    calc star (v 0) * ((p 0 : ℂ) * v 0) + star (v 0) * (z * v 1) +
          (star (v 1) * (star z * v 0) + star (v 1) * ((p 1 : ℂ) * v 1))
      _ = star (v 0) * ((p 0 : ℂ) * v 0) + star (v 1) * ((p 1 : ℂ) * v 1) +
            (star (v 0) * (z * v 1) + star (v 1) * (star z * v 0)) := by ring
      _ = _ := by rw [h00, h11, hcross]; push_cast; ring
  rw [hquad, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hlow : -(‖v 0‖ * ‖z‖ * ‖v 1‖) ≤ (star (v 0) * z * v 1).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, norm_star]))).1
  have h1 : 0 ≤ (p 0 * ‖v 0‖ - ‖z‖ * ‖v 1‖) ^ 2 + (p 0 * p 1 - ‖z‖ ^ 2) * ‖v 1‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right (by nlinarith) hp0

@[simp]
theorem population_qubitCoherentState (p : Fin 2 → ℝ) (z : ℂ) :
    population (qubitCoherentState p z) = p := by
  ext j; fin_cases j <;> simp [population_apply]

/-- Contact temperature of `qubitCoherentState p z` depends only on `p`. -/
theorem stateContactTemperature_qubitCoherentState {ε p : Fin 2 → ℝ} (hε : StrictMono ε)
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (z : ℂ) :
    stateContactTemperature ε (qubitCoherentState p z) =
      (Real.log (p 0) - Real.log (p 1)) / (ε 1 - ε 0) := by
  rw [stateContactTemperature_def, population_qubitCoherentState]
  exact contactTemperature_fin_two hε hp0 hp1

/-- Non-uniqueness: any `qubitCoherentState p z` with `z ≠ 0` differs from every `systemGibbs ε β`.
-/
theorem qubitCoherentState_ne_systemGibbs (ε p : Fin 2 → ℝ) {z : ℂ} (hz : z ≠ 0) (β : ℝ) :
    qubitCoherentState p z ≠ systemGibbs ε β := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  rw [qubitCoherentState_apply, systemGibbs_apply] at h01
  simp only [Fin.isValue, ↓reduceIte, Fin.zero_ne_one] at h01
  exact hz h01

/-- Coincidence `\beta^*(\rho) = \beta_{\mathrm{c}}(\rho)` for every interior qubit density
matrix (`d = 2`). -/
theorem effectiveTemperature_eq_stateContactTemperature_fin_two
    {ε : Fin 2 → ℝ} (hε : StrictMono ε) {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hp0 : 0 < population ρ 0) (hp1 : 0 < population ρ 1) :
    effectiveTemperature ε ρ = stateContactTemperature ε ρ := by
  have hsum : population ρ 0 + population ρ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_population_eq_one hρ
  have hne0 : ρ ≠ eigenstateDensity 0 := fun h ↦ by
    have h1 := (eq_eigenstateDensity_iff_population_eq_one hρ 0).mp h; linarith
  have hne1 : ρ ≠ eigenstateDensity (lastIdx 2) := fun h ↦ by
    have h1 := (eq_eigenstateDensity_iff_population_eq_one hρ (lastIdx 2)).mp h
    rw [show lastIdx 2 = 1 from Fin.ext (val_lastIdx 2)] at h1; linarith
  have hlo := expectedSystemEnergy_gt_of_ne_eigenstateDensity hε hρ hne0
  have hhi := expectedSystemEnergy_lt_of_ne_eigenstateDensity hε hρ hne1
  set βc := stateContactTemperature ε ρ
  have hpop_eq := (extendedHeatFlow_eq_zero_iff_population_systemGibbs_fin_two hε hρ βc).mp
    (extendedHeatFlow_stateContactTemperature hε hρ hne0 hne1)
  have hE : expectedSystemEnergy ε (systemGibbs ε βc) = expectedSystemEnergy ε ρ := by
    rw [expectedSystemEnergy_eq_sum, expectedSystemEnergy_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hpop_eq j]
  exact ((expectedSystemEnergy_systemGibbs_eq_iff (by norm_num : 2 ≤ 2) hε hlo hhi βc).mp hE).symm

end QubitExample

/-! ### 3. Example (2): Qutrit (`d = 3`) and Separation Asymptotics -/

section QutritExample

/-- Exact closed-form upper heat flow `Q_{\mathrm{A}}^+(\beta)` for `d = 3`. -/
theorem upperHeatFlow_fin_three (ε p : Fin 3 → ℝ) (β : ℝ) :
    upperHeatFlow ε p β =
      ((Real.exp (-β * (ε 1 - ε 0)) * p 0 - p 1) * (ε 1 - ε 0)) / 2 +
      ((Real.exp (-β * (ε 2 - ε 0)) * p 0 + Real.exp (-β * (ε 2 - ε 1)) * p 1 - 2 * p 2) *
        (2 * ε 2 - ε 0 - ε 1)) / 6 := by
  simp [Fin.sum_univ_three]; ring

/-- Exact closed-form lower heat flow `Q_{\mathrm{A}}^-(\beta)` for `d = 3`. -/
theorem lowerHeatFlow_fin_three (ε p : Fin 3 → ℝ) (β : ℝ) :
    lowerHeatFlow ε p β =
      ((Real.exp (-β * (ε 0 - ε 1)) * p 1 + Real.exp (-β * (ε 0 - ε 2)) * p 2 - 2 * p 0) *
        (2 * ε 0 - ε 1 - ε 2)) / 6 +
      ((Real.exp (-β * (ε 1 - ε 2)) * p 2 - p 1) * (ε 1 - ε 2)) / 2 := by
  simp [Fin.sum_univ_three]; ring

/-- Characterization of the qutrit effective temperature `\beta^*`. -/
theorem effectiveTemperature_fin_three_iff {ε : Fin 3 → ℝ} (hε : StrictMono ε)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hlo : ε 0 < expectedSystemEnergy ε ρ)
    (hhi : expectedSystemEnergy ε ρ < ε 2) (β : ℝ) :
    β = effectiveTemperature ε ρ ↔
      (ε 0 - expectedSystemEnergy ε ρ) * Real.exp (-β * ε 0) +
      (ε 1 - expectedSystemEnergy ε ρ) * Real.exp (-β * ε 1) +
      (ε 2 - expectedSystemEnergy ε ρ) * Real.exp (-β * ε 2) = 0 := by
  have hhi' : expectedSystemEnergy ε ρ < ε (lastIdx 3) := by simpa [lastIdx_def] using hhi
  rw [← expectedSystemEnergy_systemGibbs_eq_iff (by norm_num : 2 ≤ 3) hε hlo hhi' β,
    expectedSystemEnergy_systemGibbs_eq_div, Fin.sum_univ_three, Fin.sum_univ_three]
  have hZ : 0 < Real.exp (-β * ε 0) + Real.exp (-β * ε 1) + Real.exp (-β * ε 2) := by positivity
  rw [div_eq_iff hZ.ne']
  set E := expectedSystemEnergy ε ρ
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- One-parameter family of diagonal qutrit states with
middle population `p₂` and expected energy `\varepsilon_1`. -/
def qutritMidEnergyState (ε : Fin 3 → ℝ) (p₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal
    ![(((1 - p₂) * (ε 2 - ε 1) / (ε 2 - ε 0) : ℝ) : ℂ),
      (p₂ : ℂ),
      (((1 - p₂) * (ε 1 - ε 0) / (ε 2 - ε 0) : ℝ) : ℂ)]

theorem qutritMidEnergyState_def (ε : Fin 3 → ℝ) (p₂ : ℝ) :
    qutritMidEnergyState ε p₂ =
      Matrix.diagonal
        ![(((1 - p₂) * (ε 2 - ε 1) / (ε 2 - ε 0) : ℝ) : ℂ),
          (p₂ : ℂ),
          (((1 - p₂) * (ε 1 - ε 0) / (ε 2 - ε 0) : ℝ) : ℂ)] := by rfl

@[simp, grind =]
theorem qutritMidEnergyState_apply (ε : Fin 3 → ℝ) (p₂ : ℝ) (i j : Fin 3) :
    qutritMidEnergyState ε p₂ i j =
      if i = j then
        ![(((1 - p₂) * (ε 2 - ε 1) / (ε 2 - ε 0) : ℝ) : ℂ),
          (p₂ : ℂ),
          (((1 - p₂) * (ε 1 - ε 0) / (ε 2 - ε 0) : ℝ) : ℂ)] i
      else 0 := by
  by_cases hij : i = j
  · subst hij; simp [qutritMidEnergyState_def]
  · simp [qutritMidEnergyState_def, hij]

theorem population_qutritMidEnergyState_zero (ε : Fin 3 → ℝ) (p₂ : ℝ) :
    population (qutritMidEnergyState ε p₂) 0 = (1 - p₂) * (ε 2 - ε 1) / (ε 2 - ε 0) := by
  simp only [population_apply, qutritMidEnergyState_apply, ↓reduceIte, Matrix.cons_val_zero,
    Complex.ofReal_re]

theorem population_qutritMidEnergyState_one (ε : Fin 3 → ℝ) (p₂ : ℝ) :
    population (qutritMidEnergyState ε p₂) 1 = p₂ := by
  rw [population_apply, qutritMidEnergyState_apply, ite_eq_left rfl]
  exact Complex.ofReal_re _

theorem population_qutritMidEnergyState_two (ε : Fin 3 → ℝ) (p₂ : ℝ) :
    population (qutritMidEnergyState ε p₂) 2 = (1 - p₂) * (ε 1 - ε 0) / (ε 2 - ε 0) := by
  rw [population_apply, qutritMidEnergyState_apply, ite_eq_left rfl]
  exact Complex.ofReal_re _

/-- For strictly ordered energies and `p₂ ∈ [0, 1]`, `qutritMidEnergyState ε p₂` is a density
matrix. -/
theorem isDensityMatrix_qutritMidEnergyState {ε : Fin 3 → ℝ} (hε : StrictMono ε)
    {p₂ : ℝ} (hp₂ : p₂ ∈ Set.Icc 0 1) :
    (qutritMidEnergyState ε p₂).IsDensityMatrix := by
  have h01 : 0 < ε 1 - ε 0 := sub_pos.mpr (hε (by decide : (0 : Fin 3) < 1))
  have h12 : 0 < ε 2 - ε 1 := sub_pos.mpr (hε (by decide : (1 : Fin 3) < 2))
  have h02 : 0 < ε 2 - ε 0 := sub_pos.mpr (hε (by decide : (0 : Fin 3) < 2))
  have h1p : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂.2
  have hpsd : (qutritMidEnergyState ε p₂).PosSemidef := by
    rw [qutritMidEnergyState_def]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    rw [Pi.zero_apply]
    match i with
    | 0 =>
      change 0 ≤ (((1 - p₂) * (ε 2 - ε 1) / (ε 2 - ε 0) : ℝ) : ℂ)
      rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by positivity, rfl⟩
    | 1 =>
      change 0 ≤ (p₂ : ℂ)
      rw [Complex.nonneg_iff]; exact ⟨hp₂.1, rfl⟩
    | 2 =>
      change 0 ≤ (((1 - p₂) * (ε 1 - ε 0) / (ε 2 - ε 0) : ℝ) : ℂ)
      rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by positivity, rfl⟩
  have htr : (qutritMidEnergyState ε p₂).trace = 1 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, qutritMidEnergyState_apply, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Complex.ofReal_add, ← Complex.ofReal_add,
      show (1 - p₂) * (ε 2 - ε 1) / (ε 2 - ε 0) + p₂ +
        (1 - p₂) * (ε 1 - ε 0) / (ε 2 - ε 0) = 1 by field_simp [h02.ne']; ring,
      Complex.ofReal_one]
  exact Matrix.isDensityMatrix_iff.mpr ⟨hpsd, htr⟩

/-- Constant expected energy `\mathrm{Re}\,\mathrm{Tr}(\rho H_{\mathrm{A}}) = \varepsilon_1` along
`qutritMidEnergyState ε p₂`. -/
theorem expectedSystemEnergy_qutritMidEnergyState {ε : Fin 3 → ℝ} (hε : StrictMono ε) (p₂ : ℝ) :
    expectedSystemEnergy ε (qutritMidEnergyState ε p₂) = ε 1 := by
  have h02 : ε 2 - ε 0 ≠ 0 := (sub_pos.mpr (hε (by decide : (0 : Fin 3) < 2))).ne'
  rw [expectedSystemEnergy_eq_sum, Fin.sum_univ_three, population_qutritMidEnergyState_zero,
    population_qutritMidEnergyState_one, population_qutritMidEnergyState_two]
  field_simp [h02]; ring

/-- Zero-temperature extended heat flow `\bar Q_{\mathrm{A}}(0) = (\varepsilon_0 + \varepsilon_2
- 2\varepsilon_1)/3` along `qutritMidEnergyState ε p₂`. -/
theorem extendedHeatFlow_qutritMidEnergyState_zero {ε : Fin 3 → ℝ} (hε : StrictMono ε)
    (p₂ : ℝ) :
    extendedHeatFlow ε (population (qutritMidEnergyState ε p₂)) 0 =
      (ε 0 + ε 2 - 2 * ε 1) / 3 := by
  have h02 : ε 2 - ε 0 ≠ 0 := (sub_pos.mpr (hε (by decide : (0 : Fin 3) < 2))).ne'
  rw [extendedHeatFlow_of_nonpos _ _ le_rfl, lowerHeatFlow_fin_three,
    population_qutritMidEnergyState_zero, population_qutritMidEnergyState_one,
    population_qutritMidEnergyState_two]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  field_simp [h02]; ring

/-- Strict positivity `0 < \beta_{\mathrm{c}}` for `qutritMidEnergyState ε p₂` whenever `p₂ ∈ [0,
1]` and `0 < \varepsilon_0 + \varepsilon_2 - 2\varepsilon_1`. -/
theorem stateContactTemperature_qutritMidEnergyState_pos {ε : Fin 3 → ℝ} (hε : StrictMono ε)
    {p₂ : ℝ} (hp₂ : p₂ ∈ Set.Icc 0 1) (hgap : 0 < ε 0 + ε 2 - 2 * ε 1) :
    0 < stateContactTemperature ε (qutritMidEnergyState ε p₂) := by
  have hp0 := population_nonneg (isDensityMatrix_qutritMidEnergyState hε hp₂).posSemidef
  have h02 : 0 < ε 2 - ε 0 := sub_pos.mpr (hε (by decide : (0 : Fin 3) < 2))
  have h01 : 0 < ε 1 - ε 0 := sub_pos.mpr (hε (by decide : (0 : Fin 3) < 1))
  have h12 : 0 < ε 2 - ε 1 := sub_pos.mpr (hε (by decide : (1 : Fin 3) < 2))
  have hlt : ∃ j : Fin 3, j.1 + 1 < 3 ∧ 0 < population (qutritMidEnergyState ε p₂) j := by
    rcases eq_or_lt_of_le hp₂.2 with rfl | hp₂_lt
    · exact ⟨1, by decide, by rw [population_qutritMidEnergyState_one]; norm_num⟩
    · refine ⟨0, by decide, ?_⟩
      rw [population_qutritMidEnergyState_zero]
      exact div_pos (mul_pos (sub_pos.mpr hp₂_lt) h12) h02
  have hgt : ∃ j : Fin 3, 0 < j.1 ∧ 0 < population (qutritMidEnergyState ε p₂) j := by
    rcases eq_or_lt_of_le hp₂.2 with rfl | hp₂_lt
    · exact ⟨1, by decide, by rw [population_qutritMidEnergyState_one]; norm_num⟩
    · refine ⟨2, by decide, ?_⟩
      rw [population_qutritMidEnergyState_two]
      exact div_pos (mul_pos (sub_pos.mpr hp₂_lt) h01) h02
  rw [stateContactTemperature_def, contactTemperature_pos_iff hε hp0 hlt hgt,
    extendedHeatFlow_qutritMidEnergyState_zero hε p₂]
  linarith

/-- Explicit effective temperature `\beta^* = \frac{1}{\varepsilon_2 - \varepsilon_0}
\ln \frac{\varepsilon_2 - \varepsilon_1}{\varepsilon_1 - \varepsilon_0}`.
-/
theorem effectiveTemperature_qutritMidEnergyState {ε : Fin 3 → ℝ} (hε : StrictMono ε) (p₂ : ℝ) :
    effectiveTemperature ε (qutritMidEnergyState ε p₂) =
      Real.log ((ε 2 - ε 1) / (ε 1 - ε 0)) / (ε 2 - ε 0) := by
  have h01 : 0 < ε 1 - ε 0 := sub_pos.mpr (hε (by decide : (0 : Fin 3) < 1))
  have h12 : 0 < ε 2 - ε 1 := sub_pos.mpr (hε (by decide : (1 : Fin 3) < 2))
  have h02 : 0 < ε 2 - ε 0 := sub_pos.mpr (hε (by decide : (0 : Fin 3) < 2))
  have hE := expectedSystemEnergy_qutritMidEnergyState hε p₂
  symm
  rw [effectiveTemperature_fin_three_iff hε (by linarith) (by linarith), hE, sub_self, zero_mul,
    add_zero]
  set β := Real.log ((ε 2 - ε 1) / (ε 1 - ε 0)) / (ε 2 - ε 0)
  have hexp : Real.exp (-β * ε 2) = ((ε 1 - ε 0) / (ε 2 - ε 1)) * Real.exp (-β * ε 0) := by
    calc Real.exp (-β * ε 2)
      _ = Real.exp (-(β * (ε 2 - ε 0))) * Real.exp (-β * ε 0) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = ((ε 1 - ε 0) / (ε 2 - ε 1)) * Real.exp (-β * ε 0) := by
          rw [div_mul_cancel₀ _ h02.ne', ← Real.log_inv, inv_div, Real.exp_log (div_pos h01 h12)]
  rw [hexp, show (ε 2 - ε 1) * (((ε 1 - ε 0) / (ε 2 - ε 1)) * Real.exp (-β * ε 0)) =
      (ε 1 - ε 0) * Real.exp (-β * ε 0) by field_simp [h12.ne']]
  ring

private lemma tendsto_const_div_sub_atTop (c a : ℝ) :
    Tendsto (fun E : ℝ ↦ c / (E - a)) atTop (𝓝 0) :=
  ((tendsto_const_nhds (x := c)).div_atTop
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))).congr fun E ↦ by
    simp only [id_eq, sub_eq_add_neg]

private lemma tendsto_aff_div_sub_atTop (k c a : ℝ) :
    Tendsto (fun E : ℝ ↦ k + c / (E - a)) atTop (𝓝 k) := by
  simpa using tendsto_const_nhds.add (tendsto_const_div_sub_atTop c a)

private lemma tendsto_log_sub_div_sub_atTop (a b : ℝ) :
    Tendsto (fun E : ℝ ↦ Real.log (E - a) / (E - b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun E : ℝ ↦ Real.log (E - a) / (E - a)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.congr fun x ↦ rfl).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
  have h2 : Tendsto (fun E : ℝ ↦ (E - a) / (E - b)) atTop (𝓝 1) :=
    (tendsto_aff_div_sub_atTop 1 (b - a) b).congr' ((eventually_gt_atTop b).mono fun E hE ↦ by
      have hne : E - b ≠ 0 := sub_ne_zero.mpr hE.ne'
      dsimp only; field_simp [hne]; ring)
  simpa [zero_mul] using (h1.mul h2).congr' ((eventually_gt_atTop (max a b)).mono fun E hE ↦ by
    have ha : E - a ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt (le_max_left a b) hE)).ne'
    field_simp [ha])

/-- High-energy asymptotic limit (`\label{Est1}`–`\label{Est2}`):
`\lim_{E \to +\infty} Q_{\mathrm{A}}^+(\beta^*(E)) =
\frac{(\varepsilon_1 - \varepsilon_0)(1 - 2p_2)}{6}`. -/
theorem tendsto_qutritMidEnergy_upperHeatFlow_atEffectiveTemperature
    {ε₀ ε₁ p₂ : ℝ} (hε : ε₀ < ε₁) :
    Tendsto (fun E ↦ upperHeatFlow ![ε₀, ε₁, E]
      (population (qutritMidEnergyState ![ε₀, ε₁, E] p₂))
      (effectiveTemperature ![ε₀, ε₁, E] (qutritMidEnergyState ![ε₀, ε₁, E] p₂)))
      atTop (𝓝 ((ε₁ - ε₀) * (1 - 2 * p₂) / 6)) := by
  have hgap : 0 < ε₁ - ε₀ := sub_pos.mpr hε
  have hβ_lim : Tendsto (fun E : ℝ ↦
      Real.log ((E - ε₁) / (ε₁ - ε₀)) / (E - ε₀)) atTop (𝓝 0) := by
    have hdiff := (tendsto_log_sub_div_sub_atTop ε₁ ε₀).sub
      (tendsto_const_div_sub_atTop (Real.log (ε₁ - ε₀)) ε₀)
    rw [sub_zero] at hdiff
    refine hdiff.congr' ((eventually_gt_atTop ε₁).mono fun E hE ↦ ?_)
    dsimp only; rw [Real.log_div (sub_pos.mpr hE).ne' hgap.ne', sub_div]
  have hE1_lim : Tendsto (fun E : ℝ ↦ (E - ε₁) / (E - ε₀)) atTop (𝓝 1) :=
    (tendsto_aff_div_sub_atTop 1 (ε₀ - ε₁) ε₀).congr' ((eventually_gt_atTop ε₀).mono fun E hE ↦ by
      dsimp only; field_simp [(sub_pos.mpr hE).ne']; ring)
  have hr0 : Tendsto (fun E : ℝ ↦ (2 * E - ε₀ - ε₁) / (E - ε₀)) atTop (𝓝 2) :=
    (tendsto_aff_div_sub_atTop 2 (ε₀ - ε₁) ε₀).congr' ((eventually_gt_atTop ε₀).mono fun E hE ↦ by
      dsimp only; field_simp [(sub_pos.mpr hE).ne']; ring)
  have hr1 : Tendsto (fun E : ℝ ↦ (2 * E - ε₀ - ε₁) / (E - ε₁)) atTop (𝓝 2) :=
    (tendsto_aff_div_sub_atTop 2 (ε₁ - ε₀) ε₁).congr' ((eventually_gt_atTop ε₁).mono fun E hE ↦ by
      dsimp only; field_simp [(sub_pos.mpr hE).ne']; ring)
  have hev_eq : ∀ᶠ E : ℝ in atTop,
      upperHeatFlow ![ε₀, ε₁, E]
        (population (qutritMidEnergyState ![ε₀, ε₁, E] p₂))
        (effectiveTemperature ![ε₀, ε₁, E] (qutritMidEnergyState ![ε₀, ε₁, E] p₂)) =
      ((Real.exp (-(Real.log ((E - ε₁) / (ε₁ - ε₀)) / (E - ε₀) * (ε₁ - ε₀))) *
          ((1 - p₂) * ((E - ε₁) / (E - ε₀))) - p₂) * (ε₁ - ε₀)) / 2 +
        (p₂ * (ε₁ - ε₀) *
          Real.exp ((Real.log ((E - ε₁) / (ε₁ - ε₀)) / (E - ε₀)) * (ε₁ - ε₀)) *
            ((2 * E - ε₀ - ε₁) / (E - ε₁)) -
          (1 - p₂) * (ε₁ - ε₀) * ((2 * E - ε₀ - ε₁) / (E - ε₀))) / 6 := by
    refine (eventually_gt_atTop ε₁).mono fun E hE ↦ ?_
    have hmono : StrictMono ![ε₀, ε₁, E] := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i <;> [exact hε; exact hE]
    rw [effectiveTemperature_qutritMidEnergyState hmono p₂, upperHeatFlow_fin_three,
      population_qutritMidEnergyState_zero, population_qutritMidEnergyState_one,
      population_qutritMidEnergyState_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set β := Real.log ((E - ε₁) / (ε₁ - ε₀)) / (E - ε₀)
    have hE0 : 0 < E - ε₀ := sub_pos.mpr (hε.trans hE)
    have hE1 : 0 < E - ε₁ := sub_pos.mpr hE
    have hexp0 : Real.exp (-β * (E - ε₀)) = (ε₁ - ε₀) / (E - ε₁) := by
      rw [show -β * (E - ε₀) = -(β * (E - ε₀)) by ring, div_mul_cancel₀ _ hE0.ne',
        ← Real.log_inv, inv_div, Real.exp_log (div_pos hgap hE1)]
    have hexp1 : Real.exp (-β * (E - ε₁)) =
        ((ε₁ - ε₀) / (E - ε₁)) * Real.exp (β * (ε₁ - ε₀)) := by
      rw [← hexp0, ← Real.exp_add]; congr 1; ring
    rw [hexp0, hexp1, show -β * (ε₁ - ε₀) = -(β * (ε₁ - ε₀)) by ring]
    field_simp [hE0.ne', hE1.ne']; ring
  refine Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
  have hβ0 : Tendsto (fun E : ℝ ↦
      Real.log ((E - ε₁) / (ε₁ - ε₀)) / (E - ε₀) * (ε₁ - ε₀)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hβ_lim.mul_const (ε₁ - ε₀)
  have h1 : Tendsto (fun E : ℝ ↦
      Real.exp (-(Real.log ((E - ε₁) / (ε₁ - ε₀)) / (E - ε₀) * (ε₁ - ε₀)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto (-0)).comp hβ0.neg
  have h2 : Tendsto (fun E : ℝ ↦
      Real.exp ((Real.log ((E - ε₁) / (ε₁ - ε₀)) / (E - ε₀)) * (ε₁ - ε₀))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hβ0
  have hT1 := (((h1.mul (hE1_lim.const_mul (1 - p₂))).sub_const p₂).mul_const (ε₁ - ε₀)).div_const 2
  have hT2 := ((((h2.const_mul (p₂ * (ε₁ - ε₀))).mul hr1).sub
    (hr0.const_mul ((1 - p₂) * (ε₁ - ε₀))))).div_const 6
  convert hT1.add hT2 using 2; ring

private lemma qutritMidEnergy_largeE_root {ε₀ ε₁ p₂ : ℝ} (hε : ε₀ < ε₁)
    (hp₂ : p₂ ∈ Set.Icc 0 1) {E : ℝ} (hE : 2 * ε₁ - ε₀ < E) :
    StrictAnti (upperHeatFlow ![ε₀, ε₁, E]
      (population (qutritMidEnergyState ![ε₀, ε₁, E] p₂))) ∧
    upperHeatFlow ![ε₀, ε₁, E] (population (qutritMidEnergyState ![ε₀, ε₁, E] p₂))
      (stateContactTemperature ![ε₀, ε₁, E] (qutritMidEnergyState ![ε₀, ε₁, E] p₂)) = 0 := by
  have hE1 : ε₁ < E := by linarith
  have hmono : StrictMono ![ε₀, ε₁, E] := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> [exact hε; exact hE1]
  have hp0 := population_nonneg (isDensityMatrix_qutritMidEnergyState hmono hp₂).posSemidef
  have h01 : 0 < ε₁ - ε₀ := sub_pos.mpr hε
  have h12 : 0 < E - ε₁ := sub_pos.mpr hE1
  have h02 : 0 < E - ε₀ := sub_pos.mpr (hε.trans hE1)
  have hlt : ∃ j : Fin 3, j.1 + 1 < 3 ∧
      0 < population (qutritMidEnergyState ![ε₀, ε₁, E] p₂) j := by
    rcases eq_or_lt_of_le hp₂.2 with rfl | hp₂_lt
    · exact ⟨1, by decide, by rw [population_qutritMidEnergyState_one]; norm_num⟩
    · refine ⟨0, by decide, ?_⟩
      rw [population_qutritMidEnergyState_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact div_pos (mul_pos (sub_pos.mpr hp₂_lt) h12) h02
  have hgt : ∃ j : Fin 3, 0 < j.1 ∧ 0 < population (qutritMidEnergyState ![ε₀, ε₁, E] p₂) j := by
    rcases eq_or_lt_of_le hp₂.2 with rfl | hp₂_lt
    · exact ⟨1, by decide, by rw [population_qutritMidEnergyState_one]; norm_num⟩
    · refine ⟨2, by decide, ?_⟩
      rw [population_qutritMidEnergyState_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact div_pos (mul_pos (sub_pos.mpr hp₂_lt) h01) h02
  have hQ0 : 0 < upperHeatFlow ![ε₀, ε₁, E]
      (population (qutritMidEnergyState ![ε₀, ε₁, E] p₂)) 0 := by
    rw [upperHeatFlow_zero_eq_lowerHeatFlow_zero, ← extendedHeatFlow_of_nonpos _ _ le_rfl,
      extendedHeatFlow_qutritMidEnergyState_zero hmono p₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  refine ⟨strictAnti_upperHeatFlow hmono hp0 hlt, ?_⟩
  rw [stateContactTemperature_def,
    (existsUnique_pos_upperHeatFlow_eq_zero hmono hp0 hlt hgt hQ0).2.1]
  exact upperHeatFlow_upperRoot hmono hp0 hlt hgt

/-- Separation: for `p₂ < 1 / 2`, eventually `\beta^*(E) < \beta_{\mathrm{c}}(E)`.
-/
theorem eventually_effectiveTemperature_lt_stateContactTemperature
    {ε₀ ε₁ p₂ : ℝ} (hε : ε₀ < ε₁) (hp₂ : p₂ ∈ Set.Icc 0 1) (hp₂_lt : p₂ < 1 / 2) :
    ∀ᶠ E in atTop,
      effectiveTemperature ![ε₀, ε₁, E] (qutritMidEnergyState ![ε₀, ε₁, E] p₂) <
        stateContactTemperature ![ε₀, ε₁, E] (qutritMidEnergyState ![ε₀, ε₁, E] p₂) := by
  have hlim_pos : 0 < (ε₁ - ε₀) * (1 - 2 * p₂) / 6 :=
    div_pos (mul_pos (sub_pos.mpr hε) (by linarith)) (by norm_num)
  filter_upwards [eventually_gt_atTop (2 * ε₁ - ε₀), (tendsto_order.mp
    (tendsto_qutritMidEnergy_upperHeatFlow_atEffectiveTemperature (p₂ := p₂) hε)).1 0
      hlim_pos] with E hE hQpos
  obtain ⟨hanti, hroot⟩ := qutritMidEnergy_largeE_root hε hp₂ hE
  exact hanti.lt_iff_gt.mp (hroot.symm ▸ hQpos)

/-- Separation: for `1 / 2 < p₂`, eventually `\beta_{\mathrm{c}}(E) < \beta^*(E)`.
-/
theorem eventually_stateContactTemperature_lt_effectiveTemperature
    {ε₀ ε₁ p₂ : ℝ} (hε : ε₀ < ε₁) (hp₂ : p₂ ∈ Set.Icc 0 1) (hp₂_gt : 1 / 2 < p₂) :
    ∀ᶠ E in atTop,
      stateContactTemperature ![ε₀, ε₁, E] (qutritMidEnergyState ![ε₀, ε₁, E] p₂) <
        effectiveTemperature ![ε₀, ε₁, E] (qutritMidEnergyState ![ε₀, ε₁, E] p₂) := by
  have hlim_neg : (ε₁ - ε₀) * (1 - 2 * p₂) / 6 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hε) (by linarith)) (by norm_num)
  filter_upwards [eventually_gt_atTop (2 * ε₁ - ε₀), (tendsto_order.mp
    (tendsto_qutritMidEnergy_upperHeatFlow_atEffectiveTemperature (p₂ := p₂) hε)).2 0
      hlim_neg] with E hE hQneg
  obtain ⟨hanti, hroot⟩ := qutritMidEnergy_largeE_root hε hp₂ hE
  exact hanti.lt_iff_gt.mp (hroot.symm ▸ hQneg)

/-- Concrete witness showing both `\beta^* < \beta_{\mathrm{c}}` and `\beta_{\mathrm{c}} <
\beta^*` on `\varepsilon = (0, 1, 10)` at `p₂ = 0` and `p₂ = 3 / 4`. -/
theorem exists_qutrit_effective_contact_separation :
    ∃ ε : Fin 3 → ℝ, StrictMono ε ∧
      ∃ ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℂ,
        ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧
        effectiveTemperature ε ρ₁ < stateContactTemperature ε ρ₁ ∧
        stateContactTemperature ε ρ₂ < effectiveTemperature ε ρ₂ := by
  let ε : Fin 3 → ℝ := ![0, 1, 10]
  let ρ₁ := qutritMidEnergyState ε 0
  let ρ₂ := qutritMidEnergyState ε (3 / 4)
  have hmono : StrictMono ε := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [ε]
  have hβ_eq : ∀ p₂ : ℝ, effectiveTemperature ε (qutritMidEnergyState ε p₂) = Real.log 9 / 10 :=
    fun p₂ ↦ by
      rw [effectiveTemperature_qutritMidEnergyState hmono p₂]
      simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hexp_1 : (19 : ℝ) / 27 < Real.exp (-Real.log 9 / 10) := by
    have h1 := Real.log_lt_log (by norm_num : (0 : ℝ) < 9)
      (by norm_num : (9 : ℝ) < (27 / 19 : ℝ) ^ 10)
    rw [Real.log_pow] at h1
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 19 / 27), Real.exp_lt_exp,
      show (19 : ℝ) / 27 = ((27 / 19 : ℝ))⁻¹ by norm_num, Real.log_inv]
    push_cast at h1; linarith
  have hexp_9 : Real.exp (-9 * Real.log 9 / 10) < 1 / 7 := by
    have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < (7 : ℝ) ^ 10)
      (by norm_num : (7 : ℝ) ^ 10 < (9 : ℝ) ^ 9)
    rw [Real.log_pow, Real.log_pow] at h1
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 7), Real.exp_lt_exp,
      show (1 : ℝ) / 7 = (7 : ℝ)⁻¹ by norm_num, Real.log_inv]
    push_cast at h1; linarith
  have h9 : Real.exp (-(Real.log 9 / 10) * (10 - 0)) = 1 / 9 := by
    rw [show -(Real.log 9 / 10) * (10 - 0) = -Real.log 9 by ring, Real.exp_neg,
      Real.exp_log (by norm_num), one_div]
  have hQ₁_pos : 0 < upperHeatFlow ε (population ρ₁) (effectiveTemperature ε ρ₁) := by
    rw [hβ_eq 0, upperHeatFlow_fin_three, population_qutritMidEnergyState_zero,
      population_qutritMidEnergyState_one, population_qutritMidEnergyState_two]
    simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show -(Real.log 9 / 10) * (1 - 0) = -Real.log 9 / 10 by ring, h9]; nlinarith
  have hQ₂_neg : upperHeatFlow ε (population ρ₂) (effectiveTemperature ε ρ₂) < 0 := by
    rw [hβ_eq (3 / 4), upperHeatFlow_fin_three, population_qutritMidEnergyState_zero,
      population_qutritMidEnergyState_one, population_qutritMidEnergyState_two]
    simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hexp_1_lt : Real.exp (-Real.log 9 / 10) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 9)])
    rw [show -(Real.log 9 / 10) * (1 - 0) = -Real.log 9 / 10 by ring,
      show -(Real.log 9 / 10) * (10 - 1) = -9 * Real.log 9 / 10 by ring, h9]; linarith
  obtain ⟨hanti1, hroot1⟩ := qutritMidEnergy_largeE_root (ε₀ := 0) (ε₁ := 1) (p₂ := 0)
    (by norm_num) (by norm_num) (E := 10) (by norm_num)
  obtain ⟨hanti2, hroot2⟩ := qutritMidEnergy_largeE_root (ε₀ := 0) (ε₁ := 1) (p₂ := 3 / 4)
    (by norm_num) (by norm_num) (E := 10) (by norm_num)
  exact ⟨ε, hmono, ρ₁, ρ₂, isDensityMatrix_qutritMidEnergyState hmono (by norm_num),
    isDensityMatrix_qutritMidEnergyState hmono (by norm_num),
    hanti1.lt_iff_gt.mp (hroot1.symm ▸ hQ₁_pos), hanti2.lt_iff_gt.mp (hroot2.symm ▸ hQ₂_neg)⟩

end QutritExample

/-! ### 4. Qutrit Sharpness Across `\bar Q_{\mathrm{A}}(0) = 0` (`\label{thmQbar}`(1)) -/

section QutritSharpness

/-- Qutrit energy spectrum `(0, 1, 4)` for the `\bar Q_{\mathrm{A}}(0) = 0` sharpness witness. -/
def sharpEnergies : Fin 3 → ℝ := ![0, 1, 4]
theorem sharpEnergies_def : sharpEnergies = ![0, 1, 4] := by rfl

/-- Interior population vector `(1/12, 2/3, 1/4)` satisfying `\bar Q_{\mathrm{A}}(0) = 0`. -/
def sharpPopulations : Fin 3 → ℝ := ![1 / 12, 2 / 3, 1 / 4]
theorem sharpPopulations_def : sharpPopulations = ![1 / 12, 2 / 3, 1 / 4] := by rfl

/-- Tangent direction `(1, 0, -1)` along the probability simplex at `sharpPopulations`. -/
def sharpDirection : Fin 3 → ℝ := ![1, 0, -1]
theorem sharpDirection_def : sharpDirection = ![1, 0, -1] := by rfl

/-- Simplex coordinates `(1/12, 2/3)` corresponding to `sharpPopulations`. -/
def sharpCoords : Fin 2 → ℝ := ![1 / 12, 2 / 3]
theorem sharpCoords_def : sharpCoords = ![1 / 12, 2 / 3] := by rfl

/-- Coordinate direction `(1, 0)` corresponding to `sharpDirection` under `simplexChart`. -/
def sharpCoordDir : Fin 2 → ℝ := ![1, 0]
theorem sharpCoordDir_def : sharpCoordDir = ![1, 0] := by rfl

private lemma strictMono_sharpEnergies : StrictMono sharpEnergies :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [sharpEnergies_def]

/-- `simplexChart` maps `sharpCoords` to `sharpPopulations`. -/
theorem simplexChart_sharpCoords : simplexChart sharpCoords = sharpPopulations := by
  ext j; fin_cases j <;> simp [simplexChart_apply, sharpCoords_def, sharpPopulations_def,
    Fin.sum_univ_two]; norm_num

private lemma simplexChart_sharpRay (t : ℝ) :
    simplexChart (sharpCoords + t • sharpCoordDir) = sharpPopulations + t • sharpDirection := by
  ext j; fin_cases j <;> simp [simplexChart_apply, sharpCoords_def, sharpCoordDir_def,
    sharpPopulations_def, sharpDirection_def, Fin.sum_univ_two]; ring

/-- `sharpPopulations` lies in the open probability simplex `openSimplex 3`. -/
theorem sharpPopulations_mem_openSimplex : sharpPopulations ∈ openSimplex 3 := by
  rw [mem_openSimplex_iff]
  exact ⟨fun j ↦ by fin_cases j <;> norm_num [sharpPopulations_def],
    by simp [Fin.sum_univ_three, sharpPopulations_def]; norm_num⟩

/-- `sharpPopulations` lies on `\bar Q_{\mathrm{A}}(0) = 0`. -/
theorem extendedHeatFlow_sharp_zero :
    extendedHeatFlow sharpEnergies sharpPopulations 0 = 0 := by
  rw [extendedHeatFlow_of_nonpos _ _ le_rfl, lowerHeatFlow_fin_three]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, sharpEnergies_def, sharpPopulations_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- At `sharpPopulations`, `\beta_{\mathrm{c}} = 0`. -/
theorem contactTemperature_sharp :
    contactTemperature sharpEnergies sharpPopulations = 0 := by
  have hp := mem_openSimplex_iff.mp sharpPopulations_mem_openSimplex
  exact (contactTemperature_eq_zero_iff strictMono_sharpEnergies (fun j ↦ (hp.1 j).le)
    ⟨0, by decide, hp.1 0⟩ ⟨1, by decide, hp.1 1⟩).mpr extendedHeatFlow_sharp_zero

/-- Exact right slope `\partial_\beta Q_{\mathrm{A}}^+(0) = -199 / 72` at `sharpPopulations`. -/
theorem deriv_upperHeatFlow_sharp_zero :
    deriv (upperHeatFlow sharpEnergies sharpPopulations) 0 = -199 / 72 := by
  rw [show upperHeatFlow sharpEnergies sharpPopulations = fun β ↦
      ((Real.exp (-β) * (1 / 12) - 2 / 3) * 1) / 2 +
      ((Real.exp (-4 * β) * (1 / 12) + Real.exp (-3 * β) * (2 / 3) - 2 * (1 / 4)) * 7) / 6 from
    funext fun β ↦ by
      rw [upperHeatFlow_fin_three]; simp only [sharpEnergies_def, sharpPopulations_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show -β * (1 - 0) = -β by ring, show -β * (4 - 0) = -4 * β by ring,
        show -β * (4 - 1) = -3 * β by ring]; ring]
  have hd1 : HasDerivAt (fun β : ℝ ↦ Real.exp (-β)) (-1 * Real.exp (-0 * 1)) 0 := by
    simpa using hasDerivAt_exp_neg_mul' 1 0
  have hd4 : HasDerivAt (fun β : ℝ ↦ Real.exp (-4 * β)) (-4 * Real.exp (-0 * 4)) 0 := by
    simpa [mul_comm] using hasDerivAt_exp_neg_mul' 4 0
  have hd3 : HasDerivAt (fun β : ℝ ↦ Real.exp (-3 * β)) (-3 * Real.exp (-0 * 3)) 0 := by
    simpa [mul_comm] using hasDerivAt_exp_neg_mul' 3 0
  have htot := (((((hd1.mul_const (1 / 12 : ℝ)).sub_const (2 / 3)).mul_const 1).div_const 2).fun_add
    ((((((hd4.mul_const (1 / 12 : ℝ)).fun_add (hd3.mul_const (2 / 3))).sub_const
      (2 * (1 / 4 : ℝ))).mul_const 7).div_const 6)))
  exact htot.deriv.trans (by norm_num)

/-- Exact left slope `\partial_\beta Q_{\mathrm{A}}^-(0) = -181 / 72` at `sharpPopulations`. -/
theorem deriv_lowerHeatFlow_sharp_zero :
    deriv (lowerHeatFlow sharpEnergies sharpPopulations) 0 = -181 / 72 := by
  rw [show lowerHeatFlow sharpEnergies sharpPopulations = fun β ↦
      ((Real.exp β * (2 / 3) + Real.exp (4 * β) * (1 / 4) - 2 * (1 / 12)) * (-5)) / 6 +
      ((Real.exp (3 * β) * (1 / 4) - 2 / 3) * (-3)) / 2 from
    funext fun β ↦ by
      rw [lowerHeatFlow_fin_three]; simp only [sharpEnergies_def, sharpPopulations_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show -β * (0 - 1) = β by ring, show -β * (0 - 4) = 4 * β by ring,
        show -β * (1 - 4) = 3 * β by ring]; ring]
  have hd1 := Real.hasDerivAt_exp 0
  have hd4 : HasDerivAt (fun β : ℝ ↦ Real.exp (4 * β)) (4 * Real.exp (4 * 0)) 0 := by
    simpa [mul_comm] using hasDerivAt_exp_neg_mul' (-4) 0
  have hd3 : HasDerivAt (fun β : ℝ ↦ Real.exp (3 * β)) (3 * Real.exp (3 * 0)) 0 := by
    simpa [mul_comm] using hasDerivAt_exp_neg_mul' (-3) 0
  have htot := ((((((hd1.mul_const (2 / 3 : ℝ)).fun_add (hd4.mul_const (1 / 4))).sub_const
      (2 * (1 / 12 : ℝ))).mul_const (-5)).div_const 6).fun_add
    ((((hd3.mul_const (1 / 4 : ℝ)).sub_const (2 / 3)).mul_const (-3)).div_const 2))
  exact htot.deriv.trans (by norm_num)

/-- Directional zero-temperature heat-flow derivative `Q_{\mathrm{A}}^+(v, 0) = 4`. -/
theorem upperHeatFlow_sharpDirection_zero :
    upperHeatFlow sharpEnergies sharpDirection 0 = 4 := by
  rw [upperHeatFlow_fin_three]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, sharpEnergies_def, sharpDirection_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma sharpRay_pos (t : ℝ) (ht : |t| < 1 / 12) (j : Fin 3) :
    0 < (sharpPopulations + t • sharpDirection) j := by
  rw [abs_lt] at ht
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sharpPopulations_def, sharpDirection_def]
  match j with
  | 0 => change 0 < (1 / 12 : ℝ) + t * 1; linarith
  | 1 => change 0 < (2 / 3 : ℝ) + t * 0; linarith
  | 2 => change 0 < (1 / 4 : ℝ) + t * (-1); linarith

private lemma upperHeatFlow_sharpRay_zero (t : ℝ) :
    upperHeatFlow sharpEnergies (sharpPopulations + t • sharpDirection) 0 = 4 * t := by
  rw [upperHeatFlow_zero_eq_lowerHeatFlow_zero, ← extendedHeatFlow_of_nonpos _ _ le_rfl,
    ← flowLinearMap_apply, map_add, map_smul, flowLinearMap_apply, flowLinearMap_apply,
    extendedHeatFlow_sharp_zero, extendedHeatFlow_of_nonpos _ _ le_rfl,
    ← upperHeatFlow_zero_eq_lowerHeatFlow_zero, upperHeatFlow_sharpDirection_zero, smul_eq_mul]
  ring

private lemma lowerHeatFlow_sharpRay_zero (t : ℝ) :
    lowerHeatFlow sharpEnergies (sharpPopulations + t • sharpDirection) 0 = 4 * t := by
  rw [← upperHeatFlow_zero_eq_lowerHeatFlow_zero, upperHeatFlow_sharpRay_zero]

private lemma lowerHeatFlow_lowerRoot_sharp (t : ℝ) (ht : |t| < 1 / 12) :
    lowerHeatFlow sharpEnergies (sharpPopulations + t • sharpDirection)
      (lowerRoot sharpEnergies (sharpPopulations + t • sharpDirection)) = 0 := by
  have hp := sharpRay_pos t ht
  have hp0 : ∀ j : Fin 3, 0 ≤ (sharpPopulations + t • sharpDirection) j := fun j ↦ (hp j).le
  rw [lowerRoot_eq_neg_upperRoot_revNeg strictMono_sharpEnergies hp0 ⟨0, by decide, hp 0⟩
    ⟨1, by decide, hp 1⟩, lowerHeatFlow_eq_neg_upperHeatFlow_revNeg, neg_neg]
  have hp_rev : ∀ j : Fin 3, 0 ≤ revVec (sharpPopulations + t • sharpDirection) j := fun j ↦ by
    simpa [revVec_apply] using hp0 (Fin.rev j)
  rw [upperHeatFlow_upperRoot (strictMono_revNeg strictMono_sharpEnergies) hp_rev
    ⟨Fin.rev 1, by decide, by simpa [revVec_apply] using hp 1⟩
    ⟨Fin.rev 0, by decide, by simpa [revVec_apply] using hp 0⟩, neg_zero]

private lemma contactTemperature_sharp_ray_deriv (s : Set ℝ) (f : ℝ × ℝ → ℝ) (h : ℝ → ℝ)
    (d_β : ℝ) (hf_an : AnalyticAt ℝ f (0, 0)) (hf0 : f (0, 0) = 0)
    (hdx : deriv (fun t ↦ f (t, 0)) 0 = 4) (hdy : deriv (fun β ↦ f (0, β)) 0 = d_β)
    (hdy_ne : d_β ≠ 0) (hh0 : h 0 = 0) (hh_an : AnalyticAt ℝ h 0)
    (hfh : ∀ᶠ t in 𝓝 (0 : ℝ), f (t, h t) = 0)
    (hev : (fun t : ℝ ↦ contactTemperature sharpEnergies
      (simplexChart (sharpCoords + t • sharpCoordDir))) =ᶠ[𝓝[s] 0] h) :
    HasDerivWithinAt (fun t : ℝ ↦
      contactTemperature sharpEnergies (simplexChart (sharpCoords + t • sharpCoordDir)))
      (-4 / d_β) s 0 := by
  have hderiv := hf_an.deriv_eq_of_implicit_scalar hf0 (hdy ▸ hdy_ne) hh0 hh_an.continuousAt hfh
  rw [hdx, hdy] at hderiv
  refine (hderiv ▸ hh_an.differentiableAt.hasDerivAt.hasDerivWithinAt).congr_of_eventuallyEq hev ?_
  rw [zero_smul, add_zero, simplexChart_sharpCoords, contactTemperature_sharp, hh0]

/-- Right directional derivative of `\beta_{\mathrm{c}} \circ \mathrm{simplexChart}` along
`sharpCoordDir` at `sharpCoords` equals `288 / 199`. -/
theorem hasDerivWithinAt_contactTemperature_sharp_Ici :
    HasDerivWithinAt
      (fun t : ℝ ↦
        contactTemperature sharpEnergies (simplexChart (sharpCoords + t • sharpCoordDir)))
      (288 / 199) (Set.Ici 0) 0 := by
  let f : ℝ × ℝ → ℝ := fun q ↦
    upperHeatFlow sharpEnergies (sharpPopulations + q.1 • sharpDirection) q.2
  let h : ℝ → ℝ := fun t ↦ upperRoot sharpEnergies (sharpPopulations + t • sharpDirection)
  have hf_eq : f = fun q ↦
      ((Real.exp (-q.2) * (1 / 12 + q.1) - 2 / 3) * 1) / 2 +
      ((Real.exp (-4 * q.2) * (1 / 12 + q.1) + Real.exp (-3 * q.2) * (2 / 3) -
        2 * (1 / 4 - q.1)) * 7) / 6 := by
    ext ⟨t, β⟩; dsimp only [f]; rw [upperHeatFlow_fin_three]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sharpEnergies_def, sharpPopulations_def,
      sharpDirection_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show -β * (1 - 0) = -β by ring, show -β * (4 - 0) = -4 * β by ring,
      show -β * (4 - 1) = -3 * β by ring]; ring
  have hf_an : AnalyticAt ℝ f (0, 0) := by
    rw [hf_eq]
    have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (-q.2)) (0, 0) := analyticAt_snd.neg.rexp'
    have h4 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (-4 * q.2)) (0, 0) :=
      (analyticAt_const.mul analyticAt_snd).rexp'
    have h3 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (-3 * q.2)) (0, 0) :=
      (analyticAt_const.mul analyticAt_snd).rexp'
    have hp0_an : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (1 / 12 : ℝ) + q.1) (0, 0) :=
      analyticAt_const.add analyticAt_fst
    have hp2_an : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (1 / 4 : ℝ) - q.1) (0, 0) :=
      analyticAt_const.sub analyticAt_fst
    exact (((((h1.mul hp0_an).sub analyticAt_const).mul analyticAt_const).mul
        analyticAt_const).add
      ((((((h4.mul hp0_an).add (h3.mul analyticAt_const)).sub
        (analyticAt_const.mul hp2_an)).mul analyticAt_const).mul analyticAt_const)))
  have h0_eq : sharpPopulations + (0 : ℝ) • sharpDirection = sharpPopulations := by
    rw [zero_smul, add_zero]
  have hh0 : h 0 = 0 := by
    change upperRoot sharpEnergies (sharpPopulations + (0 : ℝ) • sharpDirection) = 0
    rw [h0_eq]
    have hp := (mem_openSimplex_iff.mp sharpPopulations_mem_openSimplex).1
    refine (strictAnti_upperHeatFlow strictMono_sharpEnergies (fun j ↦ (hp j).le)
      ⟨0, by decide, hp 0⟩).injective ?_
    rw [upperHeatFlow_upperRoot strictMono_sharpEnergies (fun j ↦ (hp j).le)
      ⟨0, by decide, hp 0⟩ ⟨1, by decide, hp 1⟩,
      upperHeatFlow_zero_eq_lowerHeatFlow_zero, ← extendedHeatFlow_of_nonpos _ _ le_rfl,
      extendedHeatFlow_sharp_zero]
  have hh_an : AnalyticAt ℝ h 0 := AnalyticAt.comp (g := upperRoot sharpEnergies)
    (analyticOnNhd_upperRoot_posOrthant (by norm_num : 2 ≤ 3) strictMono_sharpEnergies
      _ (sharpRay_pos 0 (by norm_num)))
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hfh : ∀ᶠ t in 𝓝 (0 : ℝ), f (t, h t) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 12)] with t ht
    have hp := sharpRay_pos t (by simpa [Real.dist_eq, sub_zero] using ht)
    exact upperHeatFlow_upperRoot strictMono_sharpEnergies (fun j ↦ (hp j).le)
      ⟨0, by decide, hp 0⟩ ⟨1, by decide, hp 1⟩
  have hev : (fun t : ℝ ↦ contactTemperature sharpEnergies
      (simplexChart (sharpCoords + t • sharpCoordDir))) =ᶠ[𝓝[Set.Ici 0] 0] h := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 12)), self_mem_nhdsWithin] with t ht_lt ht_ge
    rw [simplexChart_sharpRay t]
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht_ge) with rfl | ht_pos
    · rw [h0_eq, contactTemperature_sharp]; exact hh0.symm
    · have hp := sharpRay_pos t (abs_lt.mpr ⟨by linarith, ht_lt⟩)
      exact (existsUnique_pos_upperHeatFlow_eq_zero strictMono_sharpEnergies (fun j ↦ (hp j).le)
        ⟨0, by decide, hp 0⟩ ⟨1, by decide, hp 1⟩
        (by rw [upperHeatFlow_sharpRay_zero]; linarith)).2.1
  convert contactTemperature_sharp_ray_deriv (Set.Ici 0) f h (-199 / 72) hf_an
    (by change upperHeatFlow sharpEnergies _ 0 = 0; rw [upperHeatFlow_sharpRay_zero, mul_zero])
    (by rw [show (fun t ↦ f (t, 0)) = fun t ↦ 4 * t from funext upperHeatFlow_sharpRay_zero]
        exact ((hasDerivAt_id' (0 : ℝ)).const_mul 4).deriv.trans (by ring))
    (by change deriv (upperHeatFlow sharpEnergies
          (sharpPopulations + (0 : ℝ) • sharpDirection)) 0 = -199 / 72
        rw [h0_eq, deriv_upperHeatFlow_sharp_zero])
    (by norm_num) hh0 hh_an hfh hev using 1
  norm_num

/-- Left directional derivative of `\beta_{\mathrm{c}} \circ \mathrm{simplexChart}` along
`sharpCoordDir` at `sharpCoords` equals `288 / 181`. -/
theorem hasDerivWithinAt_contactTemperature_sharp_Iic :
    HasDerivWithinAt
      (fun t : ℝ ↦
        contactTemperature sharpEnergies (simplexChart (sharpCoords + t • sharpCoordDir)))
      (288 / 181) (Set.Iic 0) 0 := by
  let f : ℝ × ℝ → ℝ := fun q ↦
    lowerHeatFlow sharpEnergies (sharpPopulations + q.1 • sharpDirection) q.2
  let h : ℝ → ℝ := fun t ↦ lowerRoot sharpEnergies (sharpPopulations + t • sharpDirection)
  have hf_eq : f = fun q ↦
      ((Real.exp q.2 * (2 / 3) + Real.exp (4 * q.2) * (1 / 4 - q.1) - 2 * (1 / 12 + q.1)) *
        (-5)) / 6 +
      ((Real.exp (3 * q.2) * (1 / 4 - q.1) - 2 / 3) * (-3)) / 2 := by
    ext ⟨t, β⟩; dsimp only [f]; rw [lowerHeatFlow_fin_three]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sharpEnergies_def, sharpPopulations_def,
      sharpDirection_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show -β * (0 - 1) = β by ring, show -β * (0 - 4) = 4 * β by ring,
      show -β * (1 - 4) = 3 * β by ring]; ring
  have hf_an : AnalyticAt ℝ f (0, 0) := by
    rw [hf_eq]
    have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.exp q.2) (0, 0) := analyticAt_snd.rexp'
    have h4 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (4 * q.2)) (0, 0) :=
      (analyticAt_const.mul analyticAt_snd).rexp'
    have h3 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (3 * q.2)) (0, 0) :=
      (analyticAt_const.mul analyticAt_snd).rexp'
    have hp0_an : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (1 / 12 : ℝ) + q.1) (0, 0) :=
      analyticAt_const.add analyticAt_fst
    have hp2_an : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (1 / 4 : ℝ) - q.1) (0, 0) :=
      analyticAt_const.sub analyticAt_fst
    exact ((((((h1.mul analyticAt_const).add (h4.mul hp2_an)).sub
        (analyticAt_const.mul hp0_an)).mul analyticAt_const).mul analyticAt_const).add
      ((((h3.mul hp2_an).sub analyticAt_const).mul analyticAt_const).mul analyticAt_const))
  have h0_eq : sharpPopulations + (0 : ℝ) • sharpDirection = sharpPopulations := by
    rw [zero_smul, add_zero]
  have hh0 : h 0 = 0 := by
    change lowerRoot sharpEnergies (sharpPopulations + (0 : ℝ) • sharpDirection) = 0
    have hp := (mem_openSimplex_iff.mp sharpPopulations_mem_openSimplex).1
    have hroot := lowerHeatFlow_lowerRoot_sharp 0 (by norm_num)
    rw [h0_eq] at hroot ⊢
    refine (strictAnti_lowerHeatFlow strictMono_sharpEnergies (fun j ↦ (hp j).le)
      ⟨1, by decide, hp 1⟩).injective ?_
    rw [hroot, ← extendedHeatFlow_of_nonpos _ _ le_rfl, extendedHeatFlow_sharp_zero]
  have hh_an : AnalyticAt ℝ h 0 := AnalyticAt.comp (g := lowerRoot sharpEnergies)
    (analyticOnNhd_lowerRoot_posOrthant (by norm_num : 2 ≤ 3) strictMono_sharpEnergies
      _ (sharpRay_pos 0 (by norm_num)))
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hfh : ∀ᶠ t in 𝓝 (0 : ℝ), f (t, h t) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 12)] with t ht
    exact lowerHeatFlow_lowerRoot_sharp t (by simpa [Real.dist_eq, sub_zero] using ht)
  have hev : (fun t : ℝ ↦ contactTemperature sharpEnergies
      (simplexChart (sharpCoords + t • sharpCoordDir))) =ᶠ[𝓝[Set.Iic 0] 0] h := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds
      (by norm_num : (-1 / 12 : ℝ) < 0)), self_mem_nhdsWithin] with t ht_gt ht_le
    rw [simplexChart_sharpRay t]
    rcases eq_or_lt_of_le (Set.mem_Iic.mp ht_le) with rfl | ht_neg
    · rw [h0_eq, contactTemperature_sharp]; exact hh0.symm
    · have ht_abs : |t| < 1 / 12 := abs_lt.mpr ⟨by linarith [Set.mem_Ioi.mp ht_gt], by linarith⟩
      have hp := sharpRay_pos t ht_abs
      have hp0 : ∀ j : Fin 3, 0 ≤ (sharpPopulations + t • sharpDirection) j := fun j ↦ (hp j).le
      have hct_neg := (contactTemperature_neg_iff strictMono_sharpEnergies hp0
        ⟨0, by decide, hp 0⟩ ⟨1, by decide, hp 1⟩).mpr (by
          rw [extendedHeatFlow_of_nonpos _ _ le_rfl, lowerHeatFlow_sharpRay_zero]; linarith)
      have hroot_ct : lowerHeatFlow sharpEnergies (sharpPopulations + t • sharpDirection)
          (contactTemperature sharpEnergies (sharpPopulations + t • sharpDirection)) = 0 := by
        have hext := extendedHeatFlow_contactTemperature strictMono_sharpEnergies hp0
          ⟨0, by decide, hp 0⟩ ⟨1, by decide, hp 1⟩
        rwa [extendedHeatFlow_of_nonpos _ _ hct_neg.le] at hext
      exact (strictAnti_lowerHeatFlow strictMono_sharpEnergies hp0 ⟨1, by decide, hp 1⟩).injective
        (hroot_ct.trans (lowerHeatFlow_lowerRoot_sharp t ht_abs).symm)
  convert contactTemperature_sharp_ray_deriv (Set.Iic 0) f h (-181 / 72) hf_an
    (by change lowerHeatFlow sharpEnergies _ 0 = 0; rw [lowerHeatFlow_sharpRay_zero, mul_zero])
    (by rw [show (fun t ↦ f (t, 0)) = fun t ↦ 4 * t from funext lowerHeatFlow_sharpRay_zero]
        exact ((hasDerivAt_id' (0 : ℝ)).const_mul 4).deriv.trans (by ring))
    (by change deriv (lowerHeatFlow sharpEnergies
          (sharpPopulations + (0 : ℝ) • sharpDirection)) 0 = -181 / 72
        rw [h0_eq, deriv_lowerHeatFlow_sharp_zero])
    (by norm_num) hh0 hh_an hfh hev using 1
  norm_num

/-- Non-differentiability sharpness (`\label{thmQbar}`(1)): `\beta_{\mathrm{c}} \circ
\mathrm{simplexChart}` is not differentiable at `sharpCoords`. -/
theorem not_differentiableAt_contactTemperature_sharp :
    ¬ DifferentiableAt ℝ (contactTemperature sharpEnergies ∘ simplexChart) sharpCoords := by
  intro hdiff
  have hray : HasDerivAt (fun t : ℝ ↦ sharpCoords + t • sharpCoordDir) sharpCoordDir 0 := by
    convert (hasDerivAt_const (0 : ℝ) sharpCoords).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const sharpCoordDir) using 1
    simp
  have hcomp : DifferentiableAt ℝ
      (fun t : ℝ ↦
        contactTemperature sharpEnergies (simplexChart (sharpCoords + t • sharpCoordDir))) 0 := by
    have hdiff' : DifferentiableAt ℝ (contactTemperature sharpEnergies ∘ simplexChart)
        (sharpCoords + (0 : ℝ) • sharpCoordDir) := by simpa using hdiff
    exact DifferentiableAt.comp (g := contactTemperature sharpEnergies ∘ simplexChart) 0 hdiff'
      hray.differentiableAt
  have heq1 := (hasDerivWithinAt_contactTemperature_sharp_Ici.derivWithin
    (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hcomp.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))
  have heq2 := (hasDerivWithinAt_contactTemperature_sharp_Iic.derivWithin
    (uniqueDiffWithinAt_Iic 0)).symm.trans
    (hcomp.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

/-- Non-analyticity sharpness (`\label{thmQbar}`(1)): `\beta_{\mathrm{c}} \circ
\mathrm{simplexChart}` is not real-analytic at `sharpCoords`. -/
theorem not_analyticAt_contactTemperature_sharp :
    ¬ AnalyticAt ℝ (contactTemperature sharpEnergies ∘ simplexChart) sharpCoords :=
  fun han ↦ not_differentiableAt_contactTemperature_sharp han.differentiableAt

end QutritSharpness

end Papers.arxiv_2606_31969

end
