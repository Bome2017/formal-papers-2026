module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "On a Quadratic Relation
   Between Stanley-Wilf Limits and Füredi-Hajnal Limits", arXiv:2602.17401 (v2),
   https://arxiv.org/abs/2602.17401v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Block-Contraction Constant and Asymptotic Estimates

For `c > 0`, the block-contraction constant introduced by Omar (`arXiv:2602.17401v2`) is defined as
$$
  F(c) = \inf_{t \in \mathbb{N}_{\ge 1}} \frac{(t!)^{1/t} \cdot 15^{c/t}}{c}.
$$
This constant governs the quadratic bound `s_P ≤ F(c_P) c_P^2` relating the Stanley–Wilf limit
`s_P` of a permutation matrix `P` to its Füredi–Hajnal limit `c_P`, interpolating between
Cibulka's constant `2.88` and the asymptotic constant `\log 15 \approx 2.70805`.

All results in this module are proved unconditionally under standard Lean axioms. The `c ≥ 17`
uniform bound `F(c) < 2.88` and Section 3 auxiliary bounds (`H(c)`, `q(u)`, `R(u)`) live in
`Papers.arxiv_2602_17401.ContractionFactorBounds`, and the Table 1 exact minimizers and
4-decimal rounding bounds live in `Papers.arxiv_2602_17401.ContractionFactorTable`.

## Main declarations

* `Papers.arxiv_2602_17401.contractionFactor`: the block-contraction constant `F(c)`.
* `Papers.arxiv_2602_17401.contractionFactor_le_of_one_le`,
  `Papers.arxiv_2602_17401.le_contractionFactor_iff`,
  `Papers.arxiv_2602_17401.contractionFactor_mul_sq_eq_sInf`,
  `Papers.arxiv_2602_17401.contractionFactor_mul_sq_eq_sInf_of_nonneg`: infimum API and
  quadratic scaling identity for `F(c)`.
* `Papers.arxiv_2602_17401.log_fifteen_le_contractionFactor`,
  `Papers.arxiv_2602_17401.contractionFactor_pos`,
  `Papers.arxiv_2602_17401.contractionFactor_nonneg`: uniform lower bound `\log 15 ≤ F(c)`,
  positivity, and nonnegativity for all `c > 0`.
* `Papers.arxiv_2602_17401.log_stirlingSeq_le`,
  `Papers.arxiv_2602_17401.log_factorial_div_le`,
  `Papers.arxiv_2602_17401.factorial_rpow_inv_le`,
  `Papers.arxiv_2602_17401.log_stirlingSeq_ge`,
  `Papers.arxiv_2602_17401.le_factorial_rpow_inv`: Robbins' upper and lower bounds for the
  Stirling sequence and the resulting `t`-th root factorial estimates
  `(t / e) (2 \pi t)^{1/(2t)} \exp(1 / (t (12 t + 1))) ≤ (t!)^{1/t}` and
  `(t!)^{1/t} ≤ (t / e) (2 \pi t)^{1/(2t)} \exp(1 / (12 t^2))`.
* `Papers.arxiv_2602_17401.tendsto_contractionFactor_atTop`,
  `Papers.arxiv_2602_17401.contractionFactor_sub_log_isLittleO`: asymptotic convergence
  `F(c) = \log 15 + o(1)` as `c → ∞`.

## Source correspondence

* Definition of `F(c)` (`main__8_.tex`, lines 29 and 69): `contractionFactor`,
  `contractionFactor_def`.
* Quadratic scaling `F(c) c^2 = \inf_{t \ge 1} (t!)^{1/t} 15^{c/t} c` (`main__8_.tex`, line 165):
  `contractionFactor_mul_sq_eq_sInf`, `contractionFactor_mul_sq_eq_sInf_of_nonneg`,
  `le_contractionFactor_mul_sq_iff`.
* Robbins' Stirling bounds (`main__8_.tex`, lines 179–181): `log_stirlingSeq_le`,
  `log_factorial_div_le`, `factorial_rpow_inv_le`, `log_stirlingSeq_ge`, `le_factorial_rpow_inv`.
* Asymptotic limit `F(c) = \log 15 + o(1)` in `\label{thm:main}` (`main__8_.tex`, lines 75 and
  168–173): `log_fifteen_le_contractionFactor`, `tendsto_contractionFactor_atTop`,
  `contractionFactor_sub_log_isLittleO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17401

open scoped Topology Asymptotics

/-! ### Definition and infimum API for `F(c)` -/

/-- The block-contraction constant
`F(c) = \inf_{t \in \mathbb{N}_{\ge 1}} ((t!)^{1/t} \cdot 15^{c/t}) / c` for `c > 0`. -/
noncomputable def contractionFactor (c : ℝ) : ℝ :=
  sInf ((fun t : ℕ ↦
    (((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ)))) / c) '' Set.Ici 1)

/-- Explicit formula for `contractionFactor`. -/
theorem contractionFactor_def (c : ℝ) :
    contractionFactor c =
      sInf ((fun t : ℕ ↦
        (((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ)))) / c) '' Set.Ici 1) := by
  rfl

/-- Individual `t`-contraction ratio `((t!)^{1/t} \cdot 15^{c/t}) / c`. -/
private noncomputable def contractionTerm (c : ℝ) (t : ℕ) : ℝ :=
  (((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ)))) / c

private theorem contractionFactor_eq_sInf_term (c : ℝ) :
    contractionFactor c = sInf (contractionTerm c '' Set.Ici 1) := by
  rfl

private theorem bddBelow_contractionTerm_image {c : ℝ} (hc : 0 ≤ c) :
    BddBelow (contractionTerm c '' Set.Ici 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  unfold contractionTerm
  positivity

private theorem nonempty_contractionTerm_image (c : ℝ) :
    (contractionTerm c '' Set.Ici 1).Nonempty :=
  Set.nonempty_Ici.image (contractionTerm c)

private theorem contractionFactor_zero : contractionFactor 0 = 0 := by
  rw [contractionFactor_def]
  have hset :
      ((fun t : ℕ ↦
        (((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ ((0 : ℝ) / (t : ℝ)))) / 0) ''
          Set.Ici 1) = {(0 : ℝ)} := by
    simp [div_zero]
  rw [hset, csInf_singleton]

/-- Upper bound on `contractionFactor c` from any block size `t ≥ 1`. -/
theorem contractionFactor_le_of_one_le {c : ℝ} (hc : 0 < c) {t : ℕ} (ht : 1 ≤ t) :
    contractionFactor c ≤
      (((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ)))) / c :=
  csInf_le (bddBelow_contractionTerm_image hc.le) ⟨t, ht, rfl⟩

/-- Universal property of `contractionFactor c` as the greatest lower bound over `t ≥ 1`. -/
theorem le_contractionFactor_iff {c b : ℝ} (hc : 0 < c) :
    b ≤ contractionFactor c ↔
      ∀ t : ℕ, 1 ≤ t →
        b ≤ (((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ)))) / c := by
  rw [contractionFactor_eq_sInf_term,
    le_csInf_iff (bddBelow_contractionTerm_image hc.le) (nonempty_contractionTerm_image c),
    Set.forall_mem_image]
  rfl

/-- Multiplying `contractionFactor c` by `c^2` moves `c` inside the infimum over `t ≥ 1`. -/
theorem contractionFactor_mul_sq_eq_sInf {c : ℝ} (hc : 0 < c) :
    contractionFactor c * c ^ 2 =
      sInf ((fun t : ℕ ↦
        ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ))) * c) '' Set.Ici 1) := by
  let g : ℕ → ℝ := fun t ↦
    ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ))) * c
  have hne : (g '' Set.Ici 1).Nonempty := Set.nonempty_Ici.image g
  have hbdd : BddBelow (g '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only [g]
    positivity
  have hrel : ∀ t : ℕ, g t = contractionTerm c t * c ^ 2 := by
    intro t
    dsimp only [g, contractionTerm]
    field_simp [hc.ne']
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro _ ⟨t, ht, rfl⟩
    change contractionFactor c * c ^ 2 ≤ g t
    rw [hrel t]
    exact mul_le_mul_of_nonneg_right (contractionFactor_le_of_one_le hc ht) (sq_nonneg c)
  · rw [← div_le_iff₀ (sq_pos_of_pos hc), le_contractionFactor_iff hc]
    intro t ht
    rw [div_le_iff₀ (sq_pos_of_pos hc)]
    change sInf (g '' Set.Ici 1) ≤ contractionTerm c t * c ^ 2
    rw [← hrel t]
    exact csInf_le hbdd ⟨t, ht, rfl⟩

/-- Multiplying `contractionFactor c` by `c^2` moves `c` inside the infimum over `t ≥ 1`,
for all `c ≥ 0`. -/
theorem contractionFactor_mul_sq_eq_sInf_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    contractionFactor c * c ^ 2 =
      sInf ((fun t : ℕ ↦
        ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ))) * c) '' Set.Ici 1) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hset :
        ((fun t : ℕ ↦
          ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ ((0 : ℝ) / (t : ℝ))) * 0) ''
            Set.Ici 1) = {(0 : ℝ)} := by
      simp
    rw [contractionFactor_zero, zero_mul, hset, csInf_singleton]
  · exact contractionFactor_mul_sq_eq_sInf hc_pos

/-- Greatest-lower-bound characterization of `contractionFactor c * c^2`, valid for all `c ≥ 0`. -/
theorem le_contractionFactor_mul_sq_iff {c b : ℝ} (hc : 0 ≤ c) :
    b ≤ contractionFactor c * c ^ 2 ↔
      ∀ t : ℕ, 1 ≤ t →
        b ≤ ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ))) * c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [contractionFactor_zero, zero_mul, mul_zero]
    exact ⟨fun hb _ _ ↦ hb, fun h ↦ h 1 le_rfl⟩
  · rw [contractionFactor_mul_sq_eq_sInf hc_pos]
    have hbdd : BddBelow ((fun t : ℕ ↦
        ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ))) * c) '' Set.Ici 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      positivity
    rw [le_csInf_iff hbdd (Set.nonempty_Ici.image _), Set.forall_mem_image]
    rfl

/-! ### Uniform lower bound `\log 15 ≤ F(c)` -/

/-- Elementary lower bound `(t : ℝ) / e ≤ (t!)^{1/t}` for `t ≥ 1` from `t^t / t! ≤ e^t`. -/
private theorem div_exp_one_le_factorial_rpow_inv {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) / Real.exp 1 ≤ (t.factorial : ℝ) ^ (1 / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hpow : ((t : ℝ) / Real.exp 1) ^ t ≤ (t.factorial : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp (t : ℝ) ht_pos.le t
    rw [div_le_iff₀ (by positivity)] at hexp
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos (t : ℝ))]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel ht_pos.ne',
    Real.rpow_one] at hrpow

/-- Elementary lower bound `e \cdot u ≤ \exp(u)` applied to `u = c \log 15 / t`. -/
private theorem exp_one_mul_le_fifteen_rpow {c : ℝ} {t : ℕ} :
    Real.exp 1 * (c * Real.log 15 / (t : ℝ)) ≤ (15 : ℝ) ^ (c / (t : ℝ)) := by
  let u : ℝ := c * Real.log 15 / (t : ℝ)
  have hu : u ≤ Real.exp (u - 1) := by
    have h := Real.add_one_le_exp (u - 1)
    linarith
  have hexp : Real.exp 1 * u ≤ Real.exp u := by
    calc
      Real.exp 1 * u ≤ Real.exp 1 * Real.exp (u - 1) :=
        mul_le_mul_of_nonneg_left hu (Real.exp_pos 1).le
      _ = Real.exp (1 + (u - 1)) := (Real.exp_add 1 (u - 1)).symm
      _ = Real.exp u := by ring_nf
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 15)]
  have heq : Real.log 15 * (c / (t : ℝ)) = u := by
    dsimp only [u]
    ring
  rwa [heq]

/-- Uniform lower bound `\log 15 ≤ F(c)` for every `c > 0`. -/
theorem log_fifteen_le_contractionFactor {c : ℝ} (hc : 0 < c) :
    Real.log 15 ≤ contractionFactor c := by
  rw [le_contractionFactor_iff hc]
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hc]
  have h1 := div_exp_one_le_factorial_rpow_inv ht
  have h2 := exp_one_mul_le_fifteen_rpow (c := c) (t := t)
  have hprod :
      ((t : ℝ) / Real.exp 1) * (Real.exp 1 * (c * Real.log 15 / (t : ℝ))) ≤
        ((t.factorial : ℝ) ^ (1 / (t : ℝ))) * ((15 : ℝ) ^ (c / (t : ℝ))) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hcancel :
      ((t : ℝ) / Real.exp 1) * (Real.exp 1 * (c * Real.log 15 / (t : ℝ))) =
        Real.log 15 * c := by
    field_simp [(Real.exp_pos 1).ne', ht_pos.ne']
  rwa [hcancel] at hprod

/-- Strict positivity of `contractionFactor c` for every `c > 0`. -/
theorem contractionFactor_pos {c : ℝ} (hc : 0 < c) : 0 < contractionFactor c :=
  (Real.log_pos (by norm_num)).trans_le (log_fifteen_le_contractionFactor hc)

/-- Nonnegativity of `contractionFactor c` for every `c > 0`. -/
theorem contractionFactor_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ contractionFactor c :=
  (contractionFactor_pos hc).le

/-! ### Robbins' Stirling upper bound -/

/-- Robbins' global upper bound on the logarithm of the Stirling sequence:
`\log(\mathrm{stirlingSeq}(t)) ≤ \log(\sqrt{\pi}) + 1 / (12 t)` for all `t ≥ 1`. -/
theorem log_stirlingSeq_le {t : ℕ} (ht : 1 ≤ t) :
    Real.log (Stirling.stirlingSeq t) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (t : ℝ)) := by
  have hstep : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq t) ≤
        Real.log (Stirling.stirlingSeq (m + t)) + 1 / (12 * (t : ℝ)) := by
    intro m
    let f : ℕ → ℝ := fun i ↦ Real.log (Stirling.stirlingSeq (i + t))
    let g : ℕ → ℝ := fun i ↦ 1 / (12 * ((i + t : ℕ) : ℝ))
    have hdiff : ∀ i ∈ Finset.range m, f i - f (i + 1) ≤ g i - g (i + 1) := by
      intro i _
      have hi_pos : (0 : ℝ) < ((i + t : ℕ) : ℝ) := by positivity
      have hi1_pos : (0 : ℝ) < ((i + t : ℕ) : ℝ) + 1 := by positivity
      have hs := Stirling.log_stirlingSeq_sdiff_le (i + t)
      have htele :
          (1 : ℝ) / (12 * ((i + t : ℕ) : ℝ) * (((i + t : ℕ) : ℝ) + 1)) = g i - g (i + 1) := by
        dsimp only [g]
        rw [show ((i + 1 + t : ℕ) : ℝ) = ((i + t : ℕ) : ℝ) + 1 by push_cast; ring]
        field_simp
        ring
      have hsucc : i + t + 1 = i + 1 + t := by omega
      dsimp only [f]
      rw [← hsucc, ← htele]
      exact hs
    have hsum := Finset.sum_le_sum hdiff
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    have hgm : 0 ≤ g m := by
      dsimp only [g]
      positivity
    dsimp only [f, g] at hsum
    simp only [zero_add] at hsum
    linarith
  have htend :
      Filter.Tendsto
        (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (m + t)) + 1 / (12 * (t : ℝ)))
        Filter.atTop (nhds (Real.log (Real.sqrt Real.pi) + 1 / (12 * (t : ℝ)))) := by
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    exact ((Real.continuousAt_log hsqrt_ne).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat t))).add_const _
  exact ge_of_tendsto' htend hstep

/-- Logarithmic form of Robbins' upper bound for `(t!)^{1/t}` when `t ≥ 1`. -/
theorem log_factorial_div_le {t : ℕ} (ht : 1 ≤ t) :
    Real.log (t.factorial : ℝ) / (t : ℝ) ≤
      (Real.log (t : ℝ) - 1) + Real.log (2 * Real.pi * (t : ℝ)) / (2 * (t : ℝ)) +
        1 / (12 * (t : ℝ) ^ 2) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hst := log_stirlingSeq_le ht
  rw [Stirling.log_stirlingSeq_formula t, Real.log_sqrt Real.pi_pos.le,
    Real.log_div ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hst
  have hlog2pi :
      Real.log Real.pi / 2 + 1 / 2 * Real.log (2 * (t : ℝ)) =
        Real.log (2 * Real.pi * (t : ℝ)) / 2 := by
    have hmul :
        Real.log Real.pi + Real.log (2 * (t : ℝ)) = Real.log (2 * Real.pi * (t : ℝ)) := by
      rw [← Real.log_mul Real.pi_pos.ne' (by positivity)]
      ring_nf
    linarith
  have hlog_le :
      Real.log (t.factorial : ℝ) ≤
        (t : ℝ) * (Real.log (t : ℝ) - 1) + Real.log (2 * Real.pi * (t : ℝ)) / 2 +
          1 / (12 * (t : ℝ)) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hlog_le ht_pos.le
  refine hdiv.trans_eq ?_
  field_simp [ht_pos.ne']

/-- Robbins' `t`-th root factorial upper bound:
`(t!)^{1/t} ≤ (t / e) (2 \pi t)^{1 / (2 t)} \exp(1 / (12 t^2))` for every `t ≥ 1`. -/
theorem factorial_rpow_inv_le {t : ℕ} (ht : 1 ≤ t) :
    (t.factorial : ℝ) ^ (1 / (t : ℝ)) ≤
      ((t : ℝ) / Real.exp 1) * ((2 * Real.pi * (t : ℝ)) ^ (1 / (2 * (t : ℝ)))) *
        Real.exp (1 / (12 * (t : ℝ) ^ 2)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by positivity
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi * (t : ℝ) := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  have hlhs :
      Real.log ((t.factorial : ℝ) ^ (1 / (t : ℝ))) = Real.log (t.factorial : ℝ) / (t : ℝ) := by
    rw [Real.log_rpow hfac_pos]
    ring
  have hrhs :
      Real.log (((t : ℝ) / Real.exp 1) * ((2 * Real.pi * (t : ℝ)) ^ (1 / (2 * (t : ℝ)))) *
          Real.exp (1 / (12 * (t : ℝ) ^ 2))) =
        (Real.log (t : ℝ) - 1) + Real.log (2 * Real.pi * (t : ℝ)) / (2 * (t : ℝ)) +
          1 / (12 * (t : ℝ) ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_rpow h2pi_pos, Real.log_exp]
    ring
  rw [hlhs, hrhs]
  exact log_factorial_div_le ht

/-! ### Robbins' Stirling lower bound -/

/-- Robbins' global lower bound on the logarithm of the Stirling sequence:
`\log(\sqrt{\pi}) + 1 / (12 t + 1) ≤ \log(\mathrm{stirlingSeq}(t))` for all `t ≥ 1`. -/
theorem log_stirlingSeq_ge {t : ℕ} (ht : 1 ≤ t) :
    Real.log (Real.sqrt Real.pi) + 1 / (12 * (t : ℝ) + 1) ≤
      Real.log (Stirling.stirlingSeq t) := by
  have hstep : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq (m + t)) + 1 / (12 * (t : ℝ) + 1) -
          1 / (12 * ((m + t : ℕ) : ℝ) + 1) ≤
        Real.log (Stirling.stirlingSeq t) := by
    intro m
    let f : ℕ → ℝ := fun i ↦ Real.log (Stirling.stirlingSeq (i + t))
    let g : ℕ → ℝ := fun i ↦ 1 / (12 * ((i + t : ℕ) : ℝ) + 1)
    have hdiff : ∀ i ∈ Finset.range m, g i - g (i + 1) ≤ f i - f (i + 1) := by
      intro i _
      have hi1 : 1 ≤ i + t := by omega
      have hr : (1 : ℝ) ≤ ((i + t : ℕ) : ℝ) := by exact_mod_cast hi1
      have h0 := le_hasSum (Stirling.log_stirlingSeq_sdiff_hasSum (i + t - 1)) 0
        (fun j _ ↦ by positivity)
      rw [show i + t - 1 + 1 = i + t by omega, show i + t - 1 + 2 = i + 1 + t by omega] at h0
      norm_num at h0
      have h0' :
          1 / (3 * (2 * ((i + t : ℕ) : ℝ) + 1) ^ 2) ≤ f i - f (i + 1) := by
        dsimp only [f]
        refine le_trans (le_of_eq ?_) h0
        push_cast
        field_simp
      have htele :
          g i - g (i + 1) =
            12 / ((12 * ((i + t : ℕ) : ℝ) + 1) * (12 * ((i + t : ℕ) : ℝ) + 13)) := by
        dsimp only [g]
        rw [show ((i + 1 + t : ℕ) : ℝ) = ((i + t : ℕ) : ℝ) + 1 by push_cast; ring]
        field_simp; ring
      have hcmp :
          12 / ((12 * ((i + t : ℕ) : ℝ) + 1) * (12 * ((i + t : ℕ) : ℝ) + 13)) ≤
            1 / (3 * (2 * ((i + t : ℕ) : ℝ) + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly :
            1 * ((12 * ((i + t : ℕ) : ℝ) + 1) * (12 * ((i + t : ℕ) : ℝ) + 13)) -
                12 * (3 * (2 * ((i + t : ℕ) : ℝ) + 1) ^ 2) =
              24 * ((i + t : ℕ) : ℝ) - 23 := by ring
        linarith only [hpoly, hr]
      linarith only [h0', htele, hcmp]
    have hsum := Finset.sum_le_sum hdiff
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    dsimp only [f, g] at hsum
    simp only [zero_add] at hsum
    linarith
  have htend_log :
      Filter.Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (m + t)))
        Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
    ((Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat t)))
  have htend_err :
      Filter.Tendsto (fun m : ℕ ↦ 1 / (12 * ((m + t : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa only [one_div, Pi.inv_def] using (Filter.tendsto_atTop_mono
      (fun m : ℕ ↦ show (m : ℝ) ≤ 12 * ((m + t : ℕ) : ℝ) + 1 by push_cast; linarith)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have htend :
      Filter.Tendsto (fun m : ℕ ↦
        Real.log (Stirling.stirlingSeq (m + t)) + 1 / (12 * (t : ℝ) + 1) -
          1 / (12 * ((m + t : ℕ) : ℝ) + 1))
        Filter.atTop (nhds (Real.log (Real.sqrt Real.pi) + 1 / (12 * (t : ℝ) + 1))) := by
    simpa only [sub_zero] using (htend_log.add_const _).sub htend_err
  exact le_of_tendsto' htend hstep

/-- Logarithmic form of Robbins' lower bound for `(t!)^{1/t}` when `t ≥ 1`. -/
private theorem le_log_factorial_div {t : ℕ} (ht : 1 ≤ t) :
    (Real.log (t : ℝ) - 1) + Real.log (2 * Real.pi * (t : ℝ)) / (2 * (t : ℝ)) +
        1 / ((t : ℝ) * (12 * (t : ℝ) + 1)) ≤
      Real.log (t.factorial : ℝ) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hst := log_stirlingSeq_ge ht
  rw [Stirling.log_stirlingSeq_formula t, Real.log_sqrt Real.pi_pos.le,
    Real.log_div ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hst
  have hmul :
      Real.log Real.pi + Real.log (2 * (t : ℝ)) = Real.log (2 * Real.pi * (t : ℝ)) := by
    rw [← Real.log_mul Real.pi_pos.ne' (by positivity)]; ring_nf
  have hlog_ge :
      (t : ℝ) * (Real.log (t : ℝ) - 1) + Real.log (2 * Real.pi * (t : ℝ)) / 2 +
          1 / (12 * (t : ℝ) + 1) ≤ Real.log (t.factorial : ℝ) := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hlog_ge ht_pos.le)
  field_simp [ht_pos.ne']
  exact le_rfl

/-- Robbins' `t`-th root factorial lower bound:
`(t / e) (2 \pi t)^{1 / (2 t)} \exp(1 / (t (12 t + 1))) ≤ (t!)^{1/t}` for every `t ≥ 1`. -/
theorem le_factorial_rpow_inv {t : ℕ} (ht : 1 ≤ t) :
    ((t : ℝ) / Real.exp 1) * ((2 * Real.pi * (t : ℝ)) ^ (1 / (2 * (t : ℝ)))) *
        Real.exp (1 / ((t : ℝ) * (12 * (t : ℝ) + 1))) ≤
      (t.factorial : ℝ) ^ (1 / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div ht_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow (by positivity), Real.log_exp, Real.log_rpow (by positivity)]
  calc
    (Real.log (t : ℝ) - 1) + (1 / (2 * (t : ℝ))) * Real.log (2 * Real.pi * (t : ℝ)) +
        1 / ((t : ℝ) * (12 * (t : ℝ) + 1)) =
      (Real.log (t : ℝ) - 1) + Real.log (2 * Real.pi * (t : ℝ)) / (2 * (t : ℝ)) +
        1 / ((t : ℝ) * (12 * (t : ℝ) + 1)) := by ring
    _ ≤ Real.log (t.factorial : ℝ) / (t : ℝ) := le_log_factorial_div ht
    _ = (1 / (t : ℝ)) * Real.log (t.factorial : ℝ) := by ring

/-! ### Asymptotic limit `F(c) = \log 15 + o(1)` as `c → ∞` -/

/-- Near-optimal block size `t(c) = \lceil c \log 15 \rceil` for the asymptotic upper bound. -/
private noncomputable def asympBlockSize (c : ℝ) : ℕ :=
  Nat.ceil (c * Real.log 15)

private theorem tendsto_asympBlockSize_cast_atTop :
    Filter.Tendsto (fun c : ℝ ↦ (asympBlockSize c : ℝ)) Filter.atTop Filter.atTop := by
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  refine Filter.tendsto_atTop_mono (fun c ↦ Nat.le_ceil (c * Real.log 15)) ?_
  exact Filter.Tendsto.atTop_mul_const hlog15 Filter.tendsto_id

private theorem tendsto_asympBlockSize_div_atTop :
    Filter.Tendsto (fun c : ℝ ↦ (asympBlockSize c : ℝ) / c)
      Filter.atTop (nhds (Real.log 15)) := by
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  have hupper :
      Filter.Tendsto (fun c : ℝ ↦ Real.log 15 + c⁻¹) Filter.atTop (nhds (Real.log 15)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    rw [le_div_iff₀ hc, mul_comm]
    exact Nat.le_ceil (c * Real.log 15)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    have hlt : (asympBlockSize c : ℝ) ≤ c * Real.log 15 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    calc
      (asympBlockSize c : ℝ) / c ≤ (c * Real.log 15 + 1) / c :=
        div_le_div_of_nonneg_right hlt hc.le
      _ = Real.log 15 + c⁻¹ := by field_simp [hc.ne']

private theorem tendsto_two_pi_mul_rpow_inv :
    Filter.Tendsto (fun x : ℝ ↦ (2 * Real.pi * x) ^ (1 / (2 * x)))
      Filter.atTop (nhds 1) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlin : Filter.Tendsto (fun x : ℝ ↦ 2 * Real.pi * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop h2pi Filter.tendsto_id
  have hrpow := (tendsto_rpow_div_mul_add Real.pi 1 0 zero_ne_one).comp hlin
  refine hrpow.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, one_mul, add_zero]
  congr 1
  field_simp [Real.pi_pos.ne', hx.ne']

private theorem tendsto_exp_stirling_err :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (1 / (12 * x ^ 2))) Filter.atTop (nhds 1) := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop := by
    simpa only [sq, id_eq] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
  have hpow : Filter.Tendsto (fun x : ℝ ↦ 12 * x ^ 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hsq
  have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / (12 * x ^ 2)) Filter.atTop (nhds 0) := by
    simpa only [one_div, Pi.inv_def] using hpow.inv_tendsto_atTop
  simpa only [Real.exp_zero, Function.comp_def] using
    Real.continuous_exp.continuousAt.tendsto.comp hinv

/-- Asymptotic convergence `F(c) → \log 15` as `c → ∞`. -/
theorem tendsto_contractionFactor_atTop :
    Filter.Tendsto contractionFactor Filter.atTop (nhds (Real.log 15)) := by
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  let ub : ℝ → ℝ := fun c ↦
    ((asympBlockSize c : ℝ) / c) * (1 / Real.exp 1) *
      ((2 * Real.pi * (asympBlockSize c : ℝ)) ^ (1 / (2 * (asympBlockSize c : ℝ)))) *
      Real.exp (1 / (12 * (asympBlockSize c : ℝ) ^ 2)) *
      ((15 : ℝ) ^ (c / (asympBlockSize c : ℝ)))
  have hub_tendsto : Filter.Tendsto ub Filter.atTop (nhds (Real.log 15)) := by
    have hdiv_inv :
        Filter.Tendsto (fun c : ℝ ↦ c / (asympBlockSize c : ℝ))
          Filter.atTop (nhds (Real.log 15)⁻¹) := by
      simpa only [inv_div] using tendsto_asympBlockSize_div_atTop.inv₀ hlog15.ne'
    have h15 :
        Filter.Tendsto (fun c : ℝ ↦ (15 : ℝ) ^ (c / (asympBlockSize c : ℝ)))
          Filter.atTop (nhds (Real.exp 1)) := by
      have hmul :
          Filter.Tendsto (fun c : ℝ ↦ Real.log 15 * (c / (asympBlockSize c : ℝ)))
            Filter.atTop (nhds 1) := by
        simpa only [mul_inv_cancel₀ hlog15.ne'] using
          (tendsto_const_nhds (x := Real.log 15)).mul hdiv_inv
      have hexp :
          Filter.Tendsto (fun c : ℝ ↦ Real.exp (Real.log 15 * (c / (asympBlockSize c : ℝ))))
            Filter.atTop (nhds (Real.exp 1)) := by
        simpa only [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hmul
      refine hexp.congr fun c ↦ ?_
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 15)]
    have h2pi := tendsto_two_pi_mul_rpow_inv.comp tendsto_asympBlockSize_cast_atTop
    have hexp := tendsto_exp_stirling_err.comp tendsto_asympBlockSize_cast_atTop
    have hlim :
        Real.log 15 * (1 / Real.exp 1) * 1 * 1 * Real.exp 1 = Real.log 15 := by
      field_simp [(Real.exp_pos 1).ne']
    rw [← hlim]
    exact (((tendsto_asympBlockSize_div_atTop.mul tendsto_const_nhds).mul h2pi).mul hexp).mul h15
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    exact log_fifteen_le_contractionFactor hc
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with c hc
    have hc_pos : 0 < c := zero_lt_one.trans_le hc
    have ht_ge_one : 1 ≤ asympBlockSize c := by
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    calc
      contractionFactor c ≤
          ((((asympBlockSize c).factorial : ℝ) ^ (1 / (asympBlockSize c : ℝ))) *
            ((15 : ℝ) ^ (c / (asympBlockSize c : ℝ)))) / c :=
        contractionFactor_le_of_one_le hc_pos ht_ge_one
      _ ≤ ((((asympBlockSize c : ℝ) / Real.exp 1) *
              ((2 * Real.pi * (asympBlockSize c : ℝ)) ^ (1 / (2 * (asympBlockSize c : ℝ)))) *
              Real.exp (1 / (12 * (asympBlockSize c : ℝ) ^ 2))) *
            ((15 : ℝ) ^ (c / (asympBlockSize c : ℝ)))) / c := by
        gcongr
        exact factorial_rpow_inv_le ht_ge_one
      _ = ub c := by
        dsimp only [ub]
        ring

/-- Landau little-`o` formulation `F(c) - \log 15 = o(1)` as `c → ∞`. -/
theorem contractionFactor_sub_log_isLittleO :
    (fun c : ℝ ↦ contractionFactor c - Real.log 15) =o[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff, tendsto_sub_nhds_zero_iff]
  exact tendsto_contractionFactor_atTop

end Papers.arxiv_2602_17401
