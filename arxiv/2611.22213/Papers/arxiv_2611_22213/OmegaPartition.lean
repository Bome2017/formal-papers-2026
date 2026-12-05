module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jürgen Leiterer, "On continuous unitriangular matrices on R^2", arXiv:2611.22213 (v1),
https://arxiv.org/abs/2611.22213v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic

/-!
# Minimum Modulus Function $\varepsilon$, Continuity Moduli $\Omega$, and the $\Omega$-Partition

Lean 4 formalization of Section 8 of Jürgen Leiterer,
*On continuous unitriangular matrices on $\mathbb{R}^2$*
(`Sept2026.tex`, `arXiv:2611.22213v1`).

Given continuous functions $a, b : \mathbb{C} \to \mathbb{C}$ with no common zeros, we define the
minimum modulus $\varepsilon(R)$ on the closed disk $\overline{\mathbb{D}}(R)$, the set
$\Omega(R) \subseteq (0, \infty)$ of $\varepsilon(R)/16$-uniform continuity radii on
$\overline{\mathbb{D}}(R)$, its extended real supremum $\sup \Omega(R) \in [0, \infty]$
(in `ENNReal` so that unbounded $\Omega(R) = (0, \infty)$ evaluates to $\top$ rather than a
default $0$), the damped step size $\min\{1, \frac{1}{2} \sup \Omega(R)\}$, and the resulting
$\Omega$-partition $\{t_j\}_{j \in \mathbb{N}}$ of $[0, \infty)$ diverging to $+\infty$.

## Main declarations

- `Complex.setOf_eq_inter_setOf_eq_zero_iff`: equivalence between
  $\{a = b\} \cap \{b = 0\} = \emptyset$ and $\{a = 0\} \cap \{b = 0\} = \emptyset$.
- `Complex.omegaEps`: minimum of $|a(z)| + |b(z)|$ on `Metric.closedBall 0 R`, with positivity
  (`omegaEps_pos`), attainment (`exists_eq_omegaEps`), lower-bound (`omegaEps_le`), base value
  (`omegaEps_zero`), and antitonicity (`omegaEps_antitone`).
- `Complex.omegaSet`: set of radii $\omega > 0$ witnessing $(\varepsilon(R)/16)$-oscillation of $a$
  and $b$ on `Metric.closedBall 0 R`, with nonemptiness (`omegaSet_nonempty`), antitonicity
  (`omegaSet_antitone`), and downward closure (`mem_omegaSet_of_le`).
- `Complex.supOmega` and `Complex.omegaStep`: $\sup \Omega(R)$ in `ENNReal` and the step
  $\min\{1, \frac{1}{2}\sup\Omega(R)\}$ in $\mathbb{R}$, with positivity, upper bound `1`,
  antitonicity, and membership `omegaStep_mem_omegaSet`.
- `Complex.omegaEps_sub_le`: radial increment bound $\varepsilon(r) - \varepsilon(R) \le
  \varepsilon(R)/8$ when $R - r \le \min\{1, \frac{1}{2}\sup\Omega(R)\}$.
- `Complex.omegaPart`: the $\Omega$-partition $t_0 = 0$, $t_{j+1} = t_j +
  \omega_{\mathrm{step}}(t_j + 1)$, with strict monotonicity (`strictMono_omegaPart`) and
  divergence (`tendsto_omegaPart_atTop`).

## Source correspondence

- `\eqref{4.9.2614}`: `Complex.setOf_eq_inter_setOf_eq_zero_iff`
- `defn:4.9.2614'`, `\eqref{4.9.2614'''}`, `\eqref{4.9.2614''}`: `Complex.omegaEps`,
  `Complex.omegaEps_pos`, `Complex.omegaEps_antitone`
- `defn:3.11.2611`, `\eqref{4.9.2617}`, `\eqref{1.11.26''}`: `Complex.omegaSet`,
  `Complex.omegaSet_nonempty`, `Complex.supOmega`, `Complex.supOmega_pos`,
  `Complex.supOmega_antitone`, `Complex.mem_omegaSet_of_le`
- `lem:5.9.269-n`: `Complex.omegaEps_sub_le`
- `defn:5.9.26`, `lem:1.11.26-`: `Complex.omegaPart`, `Complex.omegaPart_zero`,
  `Complex.omegaPart_succ`, `Complex.omegaPart_one_pos`, `Complex.omegaPart_one_le_one`,
  `Complex.omegaPart_pos_of_pos`, `Complex.omegaPart_lt_succ`, `Complex.omegaPart_succ_le_add_one`,
  `Complex.strictMono_omegaPart`, `Complex.tendsto_omegaPart_atTop`

## Formalization Notes

None.
-/

public section

namespace Complex

section Disjointness

/-- Equivalence between `{z | a z = b z} ∩ {z | b z = 0} = ∅` and
`{z | a z = 0} ∩ {z | b z = 0} = ∅`. -/
theorem setOf_eq_inter_setOf_eq_zero_iff (a b : ℂ → ℂ) :
    {z : ℂ | a z = b z} ∩ {z : ℂ | b z = 0} = ∅ ↔
      {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅ := by
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  constructor <;> intro h z hz hb
  · exact h z (hz.trans hb.symm) hb
  · exact h z (hz.trans hb) hb

end Disjointness

section OmegaEps

/-- Minimum of `‖a z‖ + ‖b z‖` over the closed disk `Metric.closedBall (0 : ℂ) R`. -/
noncomputable def omegaEps (a b : ℂ → ℂ) (R : ℝ) : ℝ :=
  sInf ((fun z ↦ ‖a z‖ + ‖b z‖) '' Metric.closedBall 0 R)

/-- Unfolding lemma for `omegaEps`. -/
theorem omegaEps_def (a b : ℂ → ℂ) (R : ℝ) :
    omegaEps a b R = sInf ((fun z ↦ ‖a z‖ + ‖b z‖) '' Metric.closedBall 0 R) := by
  rfl

private lemma omegaEps_bddBelow (a b : ℂ → ℂ) (R : ℝ) :
    BddBelow ((fun z ↦ ‖a z‖ + ‖b z‖) '' Metric.closedBall 0 R) :=
  ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩

/-- `omegaEps a b R` is always nonnegative. -/
theorem omegaEps_nonneg (a b : ℂ → ℂ) (R : ℝ) : 0 ≤ omegaEps a b R :=
  Real.sInf_nonneg <| by rintro _ ⟨z, _, rfl⟩; positivity

/-- At `R = 0`, `omegaEps a b 0` equals `‖a 0‖ + ‖b 0‖`. -/
theorem omegaEps_zero (a b : ℂ → ℂ) : omegaEps a b 0 = ‖a 0‖ + ‖b 0‖ := by
  simp [omegaEps_def, Metric.closedBall_zero]

/-- `omegaEps a b R` is a lower bound for `‖a z‖ + ‖b z‖` on `Metric.closedBall 0 R`. -/
theorem omegaEps_le (a b : ℂ → ℂ) {R : ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    omegaEps a b R ≤ ‖a z‖ + ‖b z‖ :=
  csInf_le (omegaEps_bddBelow a b R) ⟨z, hz, rfl⟩

/-- If `a` and `b` are continuous and `0 ≤ R`, then `omegaEps a b R` is attained on
`Metric.closedBall (0 : ℂ) R`. -/
theorem exists_eq_omegaEps {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) R, ‖a z‖ + ‖b z‖ = omegaEps a b R := by
  have hne : (Metric.closedBall (0 : ℂ) R).Nonempty := Metric.nonempty_closedBall.mpr hR
  have hcont : ContinuousOn (fun z ↦ ‖a z‖ + ‖b z‖) (Metric.closedBall (0 : ℂ) R) :=
    (ha.norm.add hb.norm).continuousOn
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn hne hcont
  refine ⟨z, hz, le_antisymm ?_ (omegaEps_le a b hz)⟩
  exact le_csInf (hne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hmin hw)

/-- If `a` and `b` are continuous with no common zeros and `0 ≤ R`, then `0 < omegaEps a b R`. -/
theorem omegaEps_pos {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) {R : ℝ} (hR : 0 ≤ R) :
    0 < omegaEps a b R := by
  obtain ⟨z, _, hz⟩ := exists_eq_omegaEps ha hb hR
  rw [← hz]
  by_contra! hle
  have h0 : ‖a z‖ + ‖b z‖ = 0 := le_antisymm hle (by positivity)
  have ha0 : a z = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (a z), norm_nonneg (b z)])
  have hb0 : b z = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (a z), norm_nonneg (b z)])
  have hmem : z ∈ {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} := ⟨ha0, hb0⟩
  rw [hab] at hmem
  exact hmem

/-- `omegaEps a b` is antitone on `[0, ∞)`. -/
theorem omegaEps_antitone (a b : ℂ → ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    omegaEps a b R ≤ omegaEps a b r := by
  apply csInf_le_csInf (omegaEps_bddBelow a b R) ((Metric.nonempty_closedBall.mpr hr).image _)
  exact Set.image_mono (Metric.closedBall_subset_closedBall hrR)

end OmegaEps

section OmegaSet

/-- The set `Ω(R)` of radii `ω > 0` such that `‖z - w‖ ≤ ω` on `Metric.closedBall (0 : ℂ) R`
implies `‖a z - a w‖ ≤ omegaEps a b R / 16` and `‖b z - b w‖ ≤ omegaEps a b R / 16`. -/
def omegaSet (a b : ℂ → ℂ) (R : ℝ) : Set ℝ :=
  {ω : ℝ | 0 < ω ∧
    ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      ‖z - w‖ ≤ ω → ‖a z - a w‖ ≤ omegaEps a b R / 16 ∧ ‖b z - b w‖ ≤ omegaEps a b R / 16}

/-- Unfolding lemma for `omegaSet`. -/
theorem omegaSet_def (a b : ℂ → ℂ) (R : ℝ) :
    omegaSet a b R = {ω : ℝ | 0 < ω ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ w ∈ Metric.closedBall (0 : ℂ) R,
        ‖z - w‖ ≤ ω → ‖a z - a w‖ ≤ omegaEps a b R / 16 ∧ ‖b z - b w‖ ≤ omegaEps a b R / 16} := by
  rfl

@[simp, grind =]
theorem mem_omegaSet_iff {a b : ℂ → ℂ} {R ω : ℝ} :
    ω ∈ omegaSet a b R ↔ 0 < ω ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ w ∈ Metric.closedBall (0 : ℂ) R,
        ‖z - w‖ ≤ ω → ‖a z - a w‖ ≤ omegaEps a b R / 16 ∧ ‖b z - b w‖ ≤ omegaEps a b R / 16 := by
  rfl

/-- If `a` and `b` are continuous with no common zeros and `0 ≤ R`, then `omegaSet a b R` is
nonempty. -/
theorem omegaSet_nonempty {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) {R : ℝ} (hR : 0 ≤ R) :
    (omegaSet a b R).Nonempty := by
  have heps : 0 < omegaEps a b R / 16 := div_pos (omegaEps_pos ha hb hab hR) (by norm_num)
  have huc_a : UniformContinuousOn a (Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous ha.continuousOn
  have huc_b : UniformContinuousOn b (Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous hb.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_a huc_b
  obtain ⟨δa, hδa, ha_bound⟩ := huc_a (omegaEps a b R / 16) heps
  obtain ⟨δb, hδb, hb_bound⟩ := huc_b (omegaEps a b R / 16) heps
  refine ⟨min δa δb / 2, div_pos (lt_min hδa hδb) two_pos, fun z hz w hw hzw ↦ ?_⟩
  have hdist_a : dist z w < δa := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hzw (lt_of_lt_of_le (half_lt_self (lt_min hδa hδb)) (min_le_left δa δb))
  have hdist_b : dist z w < δb := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hzw (lt_of_lt_of_le (half_lt_self (lt_min hδa hδb)) (min_le_right δa δb))
  exact ⟨(dist_eq_norm (a z) (a w) ▸ ha_bound z hz w hw hdist_a).le,
    (dist_eq_norm (b z) (b w) ▸ hb_bound z hz w hw hdist_b).le⟩

/-- `omegaSet a b` is antitone on `[0, ∞)`. -/
theorem omegaSet_antitone (a b : ℂ → ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    omegaSet a b R ⊆ omegaSet a b r := by
  intro ω hω
  rw [mem_omegaSet_iff] at hω ⊢
  refine ⟨hω.1, fun z hz w hw hzw ↦ ?_⟩
  have hsub := hω.2 z (Metric.closedBall_subset_closedBall hrR hz) w
    (Metric.closedBall_subset_closedBall hrR hw) hzw
  have heps : omegaEps a b R / 16 ≤ omegaEps a b r / 16 :=
    div_le_div_of_nonneg_right (omegaEps_antitone a b hr hrR) (by norm_num)
  exact ⟨hsub.1.trans heps, hsub.2.trans heps⟩

/-- If `ω ∈ omegaSet a b R` and `0 < ω' ≤ ω`, then `ω' ∈ omegaSet a b R`. -/
theorem mem_omegaSet_of_le {a b : ℂ → ℂ} {R ω ω' : ℝ} (hω : ω ∈ omegaSet a b R)
    (hω'_pos : 0 < ω') (hω'_le : ω' ≤ ω) :
    ω' ∈ omegaSet a b R := by
  rw [mem_omegaSet_iff] at hω ⊢
  exact ⟨hω'_pos, fun z hz w hw hzw ↦ hω.2 z hz w hw (hzw.trans hω'_le)⟩

end OmegaSet

section SupOmegaStep

/-- Extended-real supremum of `omegaSet a b R` in `ENNReal`, avoiding the `0` default of
`Real.sSup` when `omegaSet a b R = (0, ∞)`. -/
noncomputable def supOmega (a b : ℂ → ℂ) (R : ℝ) : ENNReal :=
  sSup (ENNReal.ofReal '' omegaSet a b R)

/-- Unfolding lemma for `supOmega`. -/
theorem supOmega_def (a b : ℂ → ℂ) (R : ℝ) :
    supOmega a b R = sSup (ENNReal.ofReal '' omegaSet a b R) := by
  rfl

/-- Step size `min 1 ((1/2) * supOmega a b R)` in `ℝ`. -/
noncomputable def omegaStep (a b : ℂ → ℂ) (R : ℝ) : ℝ :=
  (min (1 : ENNReal) (2⁻¹ * supOmega a b R)).toReal

/-- Unfolding lemma for `omegaStep`. -/
theorem omegaStep_def (a b : ℂ → ℂ) (R : ℝ) :
    omegaStep a b R = (min (1 : ENNReal) (2⁻¹ * supOmega a b R)).toReal := by
  rfl

/-- If `a` and `b` are continuous with no common zeros and `0 ≤ R`, then `0 < supOmega a b R`. -/
theorem supOmega_pos {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) {R : ℝ} (hR : 0 ≤ R) :
    0 < supOmega a b R := by
  obtain ⟨ω, hω⟩ := omegaSet_nonempty ha hb hab hR
  have hω_pos : 0 < ω := (mem_omegaSet_iff.mp hω).1
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hω_pos) (le_sSup ⟨ω, hω, rfl⟩)

/-- `supOmega a b` is antitone on `[0, ∞)`. -/
theorem supOmega_antitone (a b : ℂ → ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    supOmega a b R ≤ supOmega a b r :=
  sSup_le_sSup (Set.image_mono (omegaSet_antitone a b hr hrR))

/-- `omegaStep a b R` is always nonnegative. -/
theorem omegaStep_nonneg (a b : ℂ → ℂ) (R : ℝ) : 0 ≤ omegaStep a b R :=
  ENNReal.toReal_nonneg

private lemma ofReal_omegaStep (a b : ℂ → ℂ) (R : ℝ) :
    ENNReal.ofReal (omegaStep a b R) = min (1 : ENNReal) (2⁻¹ * supOmega a b R) := by
  rw [omegaStep_def]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))

/-- If `a` and `b` are continuous with no common zeros and `0 ≤ R`, then `0 < omegaStep a b R`. -/
theorem omegaStep_pos {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) {R : ℝ} (hR : 0 ≤ R) :
    0 < omegaStep a b R := by
  rw [omegaStep_def]
  refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
  have hsup : 0 < supOmega a b R := supOmega_pos ha hb hab hR
  exact (lt_min zero_lt_one (ENNReal.mul_pos (by simp) hsup.ne')).ne'

/-- `omegaStep a b R ≤ 1` for all `R`. -/
theorem omegaStep_le_one (a b : ℂ → ℂ) (R : ℝ) : omegaStep a b R ≤ 1 := by
  rw [omegaStep_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left _ _)

/-- `omegaStep a b` is antitone on `[0, ∞)`. -/
theorem omegaStep_antitone (a b : ℂ → ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    omegaStep a b R ≤ omegaStep a b r := by
  rw [omegaStep_def, omegaStep_def]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)) ?_
  exact min_le_min le_rfl (mul_le_mul_right (supOmega_antitone a b hr hrR) _)

/-- Every positive `ω` with `ENNReal.ofReal ω < supOmega a b R` belongs to `omegaSet a b R`. -/
theorem ofReal_mem_omegaSet_of_lt_supOmega {a b : ℂ → ℂ} {R ω : ℝ}
    (hω_pos : 0 < ω) (hω_lt : ENNReal.ofReal ω < supOmega a b R) :
    ω ∈ omegaSet a b R := by
  obtain ⟨x, ⟨ω', hω', rfl⟩, hx⟩ := lt_sSup_iff.mp hω_lt
  have hle : ω ≤ ω' := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hω_pos.le).mp hx).le
  exact mem_omegaSet_of_le hω' hω_pos hle

private lemma ofReal_omegaStep_lt_supOmega {a b : ℂ → ℂ} {R : ℝ} (hsup : 0 < supOmega a b R) :
    ENNReal.ofReal (omegaStep a b R) < supOmega a b R := by
  rw [ofReal_omegaStep]
  by_cases htop : supOmega a b R = ⊤
  · rw [htop]
    exact lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top
  · refine lt_of_le_of_lt (min_le_right _ _) ?_
    have hinv : (2⁻¹ : ENNReal) < 1 := by norm_num
    rw [mul_comm]
    simpa only [mul_one] using ENNReal.mul_lt_mul_right hsup.ne' htop hinv

/-- `omegaStep a b R` belongs to `omegaSet a b R` whenever `a, b` are continuous with no common
zeros and `0 ≤ R`. -/
theorem omegaStep_mem_omegaSet {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) {R : ℝ} (hR : 0 ≤ R) :
    omegaStep a b R ∈ omegaSet a b R :=
  ofReal_mem_omegaSet_of_lt_supOmega (omegaStep_pos ha hb hab hR)
    (ofReal_omegaStep_lt_supOmega (supOmega_pos ha hb hab hR))

/-- Sanity check on constant pairs: `omegaSet` is `(0, ∞)`, `supOmega = ⊤`, and `omegaStep = 1`. -/
theorem omegaStep_const (c d : ℂ) (R : ℝ) :
    omegaStep (fun _ ↦ c) (fun _ ↦ d) R = 1 := by
  have hset : omegaSet (fun _ ↦ c) (fun _ ↦ d) R = Set.Ioi 0 := by
    ext ω
    simp only [mem_omegaSet_iff, Set.mem_Ioi, sub_self, norm_zero]
    refine ⟨fun h ↦ h.1, fun hω ↦ ⟨hω, fun _ _ _ _ _ ↦ ?_⟩⟩
    have hnonneg : 0 ≤ omegaEps (fun _ ↦ c) (fun _ ↦ d) R / 16 :=
      div_nonneg (omegaEps_nonneg _ _ R) (by norm_num)
    exact ⟨hnonneg, hnonneg⟩
  have hsup : supOmega (fun _ ↦ c) (fun _ ↦ d) R = ⊤ := by
    rw [supOmega_def, hset, sSup_eq_top]
    intro b hb
    obtain ⟨r, _, hbr, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    refine ⟨ENNReal.ofReal (max r 1), ⟨max r 1, lt_max_of_lt_right zero_lt_one, rfl⟩, ?_⟩
    exact lt_of_lt_of_le hbr (ENNReal.ofReal_le_ofReal (le_max_left r 1))
  simp [omegaStep_def, hsup]

end SupOmegaStep

section IncrementBound

/-- If `0 ≤ r < R` and `R - r ≤ omegaStep a b R`, then
`omegaEps a b r - omegaEps a b R ≤ omegaEps a b R / 8`. -/
theorem omegaEps_sub_le {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hle : R - r ≤ omegaStep a b R) :
    omegaEps a b r - omegaEps a b R ≤ omegaEps a b R / 8 := by
  have hR : 0 ≤ R := hr.trans hrR.le
  obtain ⟨z, hzR, hz_eq⟩ := exists_eq_omegaEps ha hb hR
  by_cases hzr : z ∈ Metric.closedBall (0 : ℂ) r
  · have hr_le : omegaEps a b r ≤ omegaEps a b R := by
      rw [← hz_eq]
      exact omegaEps_le a b hzr
    have heps_nonneg : 0 ≤ omegaEps a b R := omegaEps_nonneg a b R
    linarith
  · have hstep_pos : 0 < omegaStep a b R := lt_of_lt_of_le (sub_pos.mpr hrR) hle
    have hsup_pos : 0 < supOmega a b R := by
      by_contra! h0
      have hsup0 : supOmega a b R = 0 := le_antisymm h0 bot_le
      simp [omegaStep_def, hsup0] at hstep_pos
    have hstep_mem : omegaStep a b R ∈ omegaSet a b R :=
      ofReal_mem_omegaSet_of_lt_supOmega hstep_pos (ofReal_omegaStep_lt_supOmega hsup_pos)
    have hnorm_gt : r < ‖z‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzr
    have hnorm_le : ‖z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzR
    have hnorm_pos : 0 < ‖z‖ := lt_of_le_of_lt hr hnorm_gt
    let w : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
    have hw_norm : ‖w‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']
    have hwr : w ∈ Metric.closedBall (0 : ℂ) r := by
      simp [Metric.mem_closedBall, dist_zero_right, hw_norm]
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R :=
      Metric.closedBall_subset_closedBall hrR.le hwr
    have hzw_norm : ‖z - w‖ = ‖z‖ - r := by
      have hfactor : z - w = ((1 - r / ‖z‖ : ℝ) : ℂ) * z := by
        simp [w, sub_mul]
      have hcoeff : 0 ≤ 1 - r / ‖z‖ := sub_nonneg.mpr ((div_le_one hnorm_pos).mpr hnorm_gt.le)
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoeff, sub_mul,
        one_mul, div_mul_cancel₀ _ hnorm_pos.ne']
    have hzw_le : ‖z - w‖ ≤ omegaStep a b R := by
      rw [hzw_norm]
      exact (sub_le_sub_right hnorm_le r).trans hle
    have hbound := (mem_omegaSet_iff.mp hstep_mem).2 z hzR w hwR hzw_le
    have ha_diff : ‖a w‖ - ‖a z‖ ≤ omegaEps a b R / 16 :=
      (norm_sub_norm_le (a w) (a z)).trans (by rw [norm_sub_rev]; exact hbound.1)
    have hb_diff : ‖b w‖ - ‖b z‖ ≤ omegaEps a b R / 16 :=
      (norm_sub_norm_le (b w) (b z)).trans (by rw [norm_sub_rev]; exact hbound.2)
    have hr_le_w : omegaEps a b r ≤ ‖a w‖ + ‖b w‖ := omegaEps_le a b hwr
    linarith

end IncrementBound

section OmegaPartition

/-- The `Ω`-partition `{t_j}_{j ∈ ℕ}` of `[0, ∞)` associated to `(a, b)`, defined recursively by
`t 0 = 0` and `t (j + 1) = t j + omegaStep a b (t j + 1)`. -/
noncomputable def omegaPart (a b : ℂ → ℂ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => omegaPart a b j + omegaStep a b (omegaPart a b j + 1)

@[simp, grind =]
theorem omegaPart_zero (a b : ℂ → ℂ) : omegaPart a b 0 = 0 := by
  rfl

@[simp, grind =]
theorem omegaPart_succ (a b : ℂ → ℂ) (j : ℕ) :
    omegaPart a b (j + 1) = omegaPart a b j + omegaStep a b (omegaPart a b j + 1) := by
  rfl

/-- Every term of `omegaPart a b` is nonnegative. -/
theorem omegaPart_nonneg (a b : ℂ → ℂ) (j : ℕ) : 0 ≤ omegaPart a b j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [omegaPart_succ]
    exact add_nonneg ih (omegaStep_nonneg a b _)

/-- If `a` and `b` are continuous with no common zeros, then `0 < omegaPart a b 1`. -/
theorem omegaPart_one_pos {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    0 < omegaPart a b 1 := by
  simp only [omegaPart_succ, omegaPart_zero, zero_add]
  exact omegaStep_pos ha hb hab zero_le_one

/-- `omegaPart a b 1 ≤ 1` for all `a, b`. -/
theorem omegaPart_one_le_one (a b : ℂ → ℂ) : omegaPart a b 1 ≤ 1 := by
  simp only [omegaPart_succ, omegaPart_zero, zero_add]
  exact omegaStep_le_one a b 1

/-- If `a` and `b` are continuous with no common zeros and `0 < j`, then `0 < omegaPart a b j`. -/
theorem omegaPart_pos_of_pos {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) {j : ℕ} (hj : 0 < j) :
    0 < omegaPart a b j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [omegaPart_succ]
  have hk : 0 ≤ omegaPart a b k := omegaPart_nonneg a b k
  exact add_pos_of_nonneg_of_pos hk (omegaStep_pos ha hb hab (by linarith))

/-- `omegaPart a b j < omegaPart a b (j + 1)` when `a, b` are continuous with no common zeros. -/
theorem omegaPart_lt_succ {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) (j : ℕ) :
    omegaPart a b j < omegaPart a b (j + 1) := by
  rw [omegaPart_succ]
  have hj : 0 ≤ omegaPart a b j := omegaPart_nonneg a b j
  exact lt_add_of_pos_right _ (omegaStep_pos ha hb hab (by linarith))

/-- `omegaPart a b (j + 1) ≤ omegaPart a b j + 1` for all `a, b, j`. -/
theorem omegaPart_succ_le_add_one (a b : ℂ → ℂ) (j : ℕ) :
    omegaPart a b (j + 1) ≤ omegaPart a b j + 1 := by
  rw [omegaPart_succ]
  exact add_le_add_right (omegaStep_le_one a b _) _

/-- `omegaPart a b` is strictly increasing when `a, b` are continuous with no common zeros. -/
theorem strictMono_omegaPart {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    StrictMono (omegaPart a b) :=
  strictMono_nat_of_lt_succ (omegaPart_lt_succ ha hb hab)

/-- The `Ω`-partition `omegaPart a b` diverges to `+∞`. -/
theorem tendsto_omegaPart_atTop {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    Filter.Tendsto (omegaPart a b) Filter.atTop Filter.atTop := by
  have hmono : Monotone (omegaPart a b) := (strictMono_omegaPart ha hb hab).monotone
  have hunbdd : ¬ BddAbove (Set.range (omegaPart a b)) := by
    intro hbdd
    set M : ℝ := sSup (Set.range (omegaPart a b))
    have hM_pos : 0 < M := lt_of_lt_of_le (omegaPart_one_pos ha hb hab) (le_csSup hbdd ⟨1, rfl⟩)
    have hδ_pos : 0 < omegaStep a b (M + 1) := omegaStep_pos ha hb hab (by linarith)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
      lt_csSup_iff hbdd ⟨omegaPart a b 0, ⟨0, rfl⟩⟩ |>.mp (sub_lt_self M hδ_pos)
    have hj_le : omegaPart a b j ≤ M := le_csSup hbdd ⟨j, rfl⟩
    have hstep_le : omegaStep a b (M + 1) ≤ omegaStep a b (omegaPart a b j + 1) :=
      omegaStep_antitone a b (by linarith [omegaPart_nonneg a b j]) (by linarith)
    have hsucc_le : omegaPart a b (j + 1) ≤ M := le_csSup hbdd ⟨j + 1, rfl⟩
    rw [omegaPart_succ] at hsucc_le
    linarith
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := not_bddAbove_iff.mp hunbdd B
  obtain ⟨k, rfl⟩ := hN.1
  exact ⟨k, fun n hn ↦ hN.2.le.trans (hmono hn)⟩

end OmegaPartition

end Complex

end
