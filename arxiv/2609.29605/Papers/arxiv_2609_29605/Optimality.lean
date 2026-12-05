module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29605.RuleAndMaster

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Regularity Dichotomy, Irremovable Defect, and Ball Rigidity (`arXiv:2609.29605v1`)

Formalization of Subsection 9.4 and the Gevrey-1 ball rigidity and single-axis homogeneous-part
foundations of Subsection 9.5 of Puyu Zeng, *"A summation rule for the four-coupling beta function
of four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient
bounds, and a domain on which the summed beta function is well defined"* (`arXiv:2609.29605v1`),
under standard Lean axioms:

- **Regularity vs. well-definedness dichotomy (Subsection 9.4)**:
  - Linear weight summation rule `weightedRule` ($\mathcal{S}_w B(\mathbf{c}) =
    \sum_{p \ge 2} w_p b_p(\mathbf{c})$).
  - Factorial weight decay `dichotomy_wellDefined`, weight rigidity `dichotomy_regular`, mutual
    exclusivity `dichotomy_mutually_exclusive`, and combined `regularity_dichotomy`.
  - Minimal threshold degree `defectThreshold` ($p_*$) and quantitative irremovable defect on
    convergent admissible series (`defect_on_convergent_series_of_summable`,
    `defect_on_convergent_series`).
- **Gevrey-1 ball rigidity and single-axis homogeneous parts (Subsection 9.5)**:
  - Punctured-ball difference bounds `rigidity_on_ball_of_seq` and `rigidity_on_ball`.
  - Coordinate ray norm `norm_smul_single_zero` and homogeneous part
    `homogPartReal_singleAxisPoleBeta`.
-/

public section

open Filter Finset Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_29605

/-! ### Subsection 9.4: Regularity Is Incompatible with Well-Definedness on the Class -/

section DichotomyAndDefect

/-- Linear weight summation rule
$\mathcal{S}_w B(\mathbf{c}) := \sum_{p \ge 2} w_p \, b_p(\mathbf{c})$. -/
noncomputable def weightedRule (w : ℕ → ℝ) (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) : ℝ :=
  ∑' p : {p : ℕ // 2 ≤ p}, w p.1 * homogPartReal β p.1 c

/-- Definitional unfolding of `weightedRule`. -/
theorem weightedRule_def (w : ℕ → ℝ) (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    weightedRule w β c = ∑' p : {p : ℕ // 2 ≤ p}, w p.1 * homogPartReal β p.1 c := by
  unfold weightedRule; rfl

/-- Evaluation of `weightedRule` at the origin $0 \in \mathbb{R}^4$. -/
@[simp, grind =]
theorem weightedRule_zero (w : ℕ → ℝ) (β : MultiIndex 4 → ℝ) : weightedRule w β 0 = 0 := by
  rw [weightedRule_def]
  have hz : (fun p : {p : ℕ // 2 ≤ p} ↦ w p.1 * homogPartReal β p.1 0) = fun _ ↦ 0 :=
    funext fun p ↦ by rw [homogPartReal_zero_of_pos β (by omega), mul_zero]
  rw [hz, tsum_zero]

/-- Evaluation of `weightedRule` on the zero coefficient family. -/
@[simp, grind =]
theorem weightedRule_zero_coeff (w : ℕ → ℝ) (c : Fin 4 → ℝ) : weightedRule w 0 c = 0 := by
  simp [weightedRule_def]

/-- Evaluation of `weightedRule` for the zero weight sequence. -/
@[simp, grind =]
theorem weightedRule_zero_weight (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    weightedRule 0 β c = 0 := by
  simp [weightedRule_def]

/-- Evaluation of `weightedRule` for unit weights $w_p \equiv 1$. -/
@[simp, grind =]
theorem weightedRule_ones (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    weightedRule (fun _ ↦ 1) β c = ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c := by
  simp [weightedRule_def]

private lemma exists_coord_abs_eq_norm (c : Fin 4 → ℝ) : ∃ i₀ : Fin 4, |c i₀| = ‖c‖ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 4 ↦ ‖c i‖₊)
  refine ⟨i₀, ?_⟩
  rw [Pi.norm_def, congrArg NNReal.toReal hi₀, coe_nnNorm, Real.norm_eq_abs]

private def axisScaledBeta (C : ℝ) (i₀ : Fin 4) (s : ℕ → ℝ) (m : MultiIndex 4) : ℝ :=
  if 2 ≤ m.degree ∧ m = Pi.single i₀ m.degree then
    s m.degree * (((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1))
  else 0

private lemma isAdmissibleCoeff_axisScaledBeta {C : ℝ} (hC : 0 ≤ C) (i₀ : Fin 4)
    {s : ℕ → ℝ} (hs : ∀ p : ℕ, 2 ≤ p → |s p| ≤ 1) :
    IsAdmissibleCoeff C (axisScaledBeta C i₀ s) := by
  intro m hm
  rw [axisScaledBeta]
  have hfac_nn : 0 ≤ ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC _)
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg hfac_nn]
    exact mul_le_of_le_one_left hfac_nn (hs m.degree hm)
  · simp only [abs_zero]; exact hfac_nn

private lemma homogPartReal_axisScaledBeta (C : ℝ) (i₀ : Fin 4) (s : ℕ → ℝ)
    {p : ℕ} (hp : 2 ≤ p) (c : Fin 4 → ℝ) :
    homogPartReal (axisScaledBeta C i₀ s) p c =
      s p * (((p - 1).factorial : ℝ) * C ^ (p - 1) * (c i₀) ^ p) := by
  rw [homogPartReal_def, Finset.sum_eq_single (Pi.single i₀ p)]
  · have hdeg : MultiIndex.degree (Pi.single i₀ p : MultiIndex 4) = p :=
      MultiIndex.degree_single i₀ p
    simp only [axisScaledBeta, hdeg, hp, true_and, ↓reduceIte, MultiIndex.monomial_single]
    ring
  · intro m hm hne
    have hm_deg : MultiIndex.degree m = p := mem_multiIndexDegFinset_iff.mp hm
    have hnot : ¬ (2 ≤ MultiIndex.degree m ∧ m = Pi.single i₀ (MultiIndex.degree m)) := by
      rintro ⟨_, heq⟩
      exact hne (by simpa [hm_deg] using heq)
    rw [axisScaledBeta, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
  · intro hmem
    exact absurd (mem_multiIndexDegFinset_iff.mpr (MultiIndex.degree_single i₀ p)) hmem

private lemma tendsto_inv_adm_factor_zero {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    (M : ℝ) :
    Tendsto
      (fun p : ℕ ↦ M / (((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p))
      atTop (𝓝 0) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let a : ℝ := (C * ‖c‖)⁻¹
  have hsum : Summable (fun n : ℕ ↦ a ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial a
  have htend0 : Tendsto (fun n : ℕ ↦ a ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hsub : Tendsto (fun p : ℕ ↦ p - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun p hp ↦ by omega⟩
  have hmul : Tendsto (fun p : ℕ ↦ (M / ‖c‖) * (a ^ (p - 1) / ((p - 1).factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (htend0.comp hsub).const_mul (M / ‖c‖)
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hpow : ‖c‖ ^ p = ‖c‖ * ‖c‖ ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  dsimp [a]
  rw [inv_pow, mul_pow, hpow]
  have hfac_ne : ((p - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hC_ne : C ^ (p - 1) ≠ 0 := pow_ne_zero _ hC.ne'
  have hc_pow_ne : ‖c‖ ^ (p - 1) ≠ 0 := pow_ne_zero _ hc_pos.ne'
  field_simp [hc_pos.ne', hfac_ne, hC_ne, hc_pow_ne]

/-- Well-definedness part of the regularity dichotomy: if $\sum_{p \ge 2} w_p b_p(\mathbf{c})$
converges absolutely for every $\beta \in \mathcal{A}_C$ at $\mathbf{c} \neq 0$, then
$M := \sum_{p \ge 2} |w_p| (p - 1)! C^{p - 1} \|\mathbf{c}\|_\infty^p < \infty$,
$|w_p| \le \frac{M}{(p - 1)! C^{p - 1} \|\mathbf{c}\|_\infty^p}$ for all $p \ge 2$, and
$w_p \to 0$ as $p \to \infty$. -/
theorem dichotomy_wellDefined {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    {w : ℕ → ℝ}
    (hw : ∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
      Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |w p.1 * homogPartReal β p.1 c|)) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦
        |w p.1| * ((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) * ‖c‖ ^ p.1) ∧
      (∀ p : ℕ, 2 ≤ p →
        |w p| ≤
          (∑' q : {q : ℕ // 2 ≤ q},
            |w q.1| * ((q.1 - 1).factorial : ℝ) * C ^ (q.1 - 1) * ‖c‖ ^ q.1) /
            (((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p)) ∧
      Tendsto
        (fun p : ℕ ↦
          (∑' q : {q : ℕ // 2 ≤ q},
            |w q.1| * ((q.1 - 1).factorial : ℝ) * C ^ (q.1 - 1) * ‖c‖ ^ q.1) /
            (((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p))
        atTop (𝓝 0) ∧
      Tendsto w atTop (𝓝 0) := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_abs_eq_norm c
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let β₀ : MultiIndex 4 → ℝ := axisScaledBeta C i₀ (fun _ ↦ 1)
  have hβ₀ : IsAdmissibleCoeff C β₀ :=
    isAdmissibleCoeff_axisScaledBeta hC.le i₀ (fun _ _ ↦ by norm_num)
  have hsum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      |w p.1| * ((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) * ‖c‖ ^ p.1) := by
    refine (hw β₀ hβ₀).congr fun p ↦ ?_
    have hfac_nn : 0 ≤ ((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC.le _)
    rw [homogPartReal_axisScaledBeta C i₀ (fun _ ↦ 1) p.2 c, one_mul, abs_mul, abs_mul,
      abs_of_nonneg hfac_nn, abs_pow, hi₀]
    ring
  set M : ℝ := ∑' q : {q : ℕ // 2 ≤ q},
    |w q.1| * ((q.1 - 1).factorial : ℝ) * C ^ (q.1 - 1) * ‖c‖ ^ q.1
  have hbound : ∀ p : ℕ, 2 ≤ p →
      |w p| ≤ M / (((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p) := by
    intro p hp
    have hden_pos : 0 < ((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p := by positivity
    rw [le_div_iff₀ hden_pos]
    have hle := hsum.le_tsum (⟨p, hp⟩ : {q : ℕ // 2 ≤ q}) fun q _ ↦ by positivity
    simpa [M, mul_assoc] using hle
  have htend_rhs := tendsto_inv_adm_factor_zero hC hc M
  have htend_w : Tendsto w atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htend_rhs
    filter_upwards [eventually_ge_atTop 2] with p hp
    rw [Real.norm_eq_abs]
    exact hbound p hp
  exact ⟨hsum, hbound, htend_rhs, htend_w⟩

/-- Regularity part of the regularity dichotomy: if $\mathcal{S}_w B(\mathbf{c}) = B(\mathbf{c})$
for every $\beta \in \mathcal{A}_C$ whose series converges absolutely at $\mathbf{c} \neq 0$, then
$w_p = 1$ for all $p \ge 2$. -/
theorem dichotomy_regular {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    {w : ℕ → ℝ}
    (hreg : ∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
      Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) →
      weightedRule w β c = ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c) :
    ∀ p : ℕ, 2 ≤ p → w p = 1 := by
  intro q hq
  obtain ⟨i₀, hi₀⟩ := exists_coord_abs_eq_norm c
  have hci₀_ne : c i₀ ≠ 0 := by
    intro h0
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← hi₀, h0, abs_zero] at hc_pos
    exact lt_irrefl 0 hc_pos
  let s : ℕ → ℝ := fun p ↦ if p = q then 1 else 0
  let βq : MultiIndex 4 → ℝ := axisScaledBeta C i₀ s
  have hβq : IsAdmissibleCoeff C βq :=
    isAdmissibleCoeff_axisScaledBeta hC.le i₀ fun p _ ↦ by
      dsimp [s]; split_ifs <;> norm_num
  have hterm (p : {p : ℕ // 2 ≤ p}) :
      homogPartReal βq p.1 c =
        if p = ⟨q, hq⟩ then ((q - 1).factorial : ℝ) * C ^ (q - 1) * (c i₀) ^ q else 0 := by
    rw [homogPartReal_axisScaledBeta C i₀ s p.2 c]
    by_cases hpq : p.1 = q
    · have hsub : p = ⟨q, hq⟩ := Subtype.ext hpq
      subst hsub
      simp [s]
    · have hsub : p ≠ ⟨q, hq⟩ := fun h ↦ hpq (congrArg Subtype.val h)
      simp [s, hpq, hsub]
  have hsum_abs : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal βq p.1 c|) := by
    refine summable_of_ne_finset_zero (s := {⟨q, hq⟩}) fun p hp ↦ ?_
    rw [Finset.mem_singleton] at hp
    simp [hterm p, hp]
  have heq := hreg βq hβq hsum_abs
  rw [weightedRule_def] at heq
  have hlhs : (∑' p : {p : ℕ // 2 ≤ p}, w p.1 * homogPartReal βq p.1 c) =
      w q * (((q - 1).factorial : ℝ) * C ^ (q - 1) * (c i₀) ^ q) := by
    rw [tsum_eq_single ⟨q, hq⟩]
    · simp [hterm ⟨q, hq⟩]
    · intro p hp; simp [hterm p, hp]
  have hrhs : (∑' p : {p : ℕ // 2 ≤ p}, homogPartReal βq p.1 c) =
      ((q - 1).factorial : ℝ) * C ^ (q - 1) * (c i₀) ^ q := by
    rw [tsum_eq_single ⟨q, hq⟩]
    · simp [hterm ⟨q, hq⟩]
    · intro p hp; simp [hterm p, hp]
  rw [hlhs, hrhs] at heq
  have hfac_ne : ((q - 1).factorial : ℝ) * C ^ (q - 1) * (c i₀) ^ q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ hC.ne')) (pow_ne_zero _ hci₀_ne)
  exact mul_right_cancel₀ hfac_ne (heq.trans (one_mul _).symm)

/-- Mutual exclusivity part of the regularity dichotomy: no linear weight rule is simultaneously
well-defined (absolutely convergent on all $\beta \in \mathcal{A}_C$) and regular at any
$\mathbf{c} \neq 0$. -/
theorem dichotomy_mutually_exclusive {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    (w : ℕ → ℝ) :
    ¬ ((∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
          Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |w p.1 * homogPartReal β p.1 c|)) ∧
        (∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
          Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) →
          weightedRule w β c = ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c)) := by
  rintro ⟨hw, hreg⟩
  have hw0 : Tendsto w atTop (𝓝 0) := (dichotomy_wellDefined hC hc hw).2.2.2
  have hw1_all : ∀ p : ℕ, 2 ≤ p → w p = 1 := dichotomy_regular hC hc hreg
  have hw1 : Tendsto w atTop (𝓝 1) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 2] with p hp; exact (hw1_all p hp).symm)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hw0 hw1
  norm_num at h01

/-- Combined regularity dichotomy theorem: factorial weight decay from well-definedness, unit
weights from regularity, and mutual exclusivity of the two properties at every
$\mathbf{c} \in \mathbb{R}^4 \setminus \{0\}$. -/
theorem regularity_dichotomy {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0) (w : ℕ → ℝ) :
    ((∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
        Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |w p.1 * homogPartReal β p.1 c|)) →
      Summable (fun p : {p : ℕ // 2 ≤ p} ↦
          |w p.1| * ((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) * ‖c‖ ^ p.1) ∧
        (∀ p : ℕ, 2 ≤ p →
          |w p| ≤
            (∑' q : {q : ℕ // 2 ≤ q},
              |w q.1| * ((q.1 - 1).factorial : ℝ) * C ^ (q.1 - 1) * ‖c‖ ^ q.1) /
              (((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p)) ∧
        Tendsto w atTop (𝓝 0)) ∧
    ((∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
        Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) →
        weightedRule w β c = ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c) →
      ∀ p : ℕ, 2 ≤ p → w p = 1) ∧
    ¬ ((∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
          Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |w p.1 * homogPartReal β p.1 c|)) ∧
        (∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
          Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) →
          weightedRule w β c = ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c)) :=
  ⟨fun hw ↦ by
      obtain ⟨h1, h2, _, h4⟩ := dichotomy_wellDefined hC hc hw
      exact ⟨h1, h2, h4⟩,
    dichotomy_regular hC hc,
    dichotomy_mutually_exclusive hC hc w⟩

private lemma defect_stirling_threshold {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    {M : ℝ} (hM : ‖c‖ ≤ 2 * M) :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧
      (p₀ : ℝ) ≤ 2 + Real.exp 1 ^ 2 / (C * ‖c‖) + Real.log (2 * M / ‖c‖) ∧
      ∀ p : ℕ, p₀ ≤ p → 2 * M ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hCc_pos : 0 < C * ‖c‖ := mul_pos hC hc_pos
  set A : ℝ := Real.exp 1 ^ 2 / (C * ‖c‖)
  set B : ℝ := Real.log (2 * M / ‖c‖)
  have hA_pos : 0 < A := by positivity
  have hdiv_ge1 : 1 ≤ 2 * M / ‖c‖ := (one_le_div hc_pos).mpr hM
  have hB_nn : 0 ≤ B := Real.log_nonneg hdiv_ge1
  set p₀ : ℕ := Nat.floor (A + B) + 2
  refine ⟨p₀, by omega, ?_, ?_⟩
  · have hfl : (Nat.floor (A + B) : ℝ) ≤ A + B := Nat.floor_le (by positivity)
    push_cast [p₀]
    linarith
  · intro p hp
    have hp2 : 2 ≤ p := le_trans (by omega : 2 ≤ p₀) hp
    have hq1 : 1 ≤ p - 1 := by omega
    have hlt_floor : A + B < (Nat.floor (A + B) : ℝ) + 1 := Nat.lt_floor_add_one (A + B)
    have hq_ge : (Nat.floor (A + B) : ℝ) + 1 ≤ ((p - 1 : ℕ) : ℝ) := by
      have hnat : Nat.floor (A + B) + 1 ≤ p - 1 := by omega
      exact_mod_cast hnat
    have hAB_le : A + B ≤ ((p - 1 : ℕ) : ℝ) := (hlt_floor.trans_le hq_ge).le
    have hA_le : A ≤ ((p - 1 : ℕ) : ℝ) := by linarith
    have hB_le : B ≤ ((p - 1 : ℕ) : ℝ) := by linarith
    have hbase : Real.exp 1 ≤ ((p - 1 : ℕ) : ℝ) * (C * ‖c‖) / Real.exp 1 := by
      have hmul : Real.exp 1 ^ 2 ≤ ((p - 1 : ℕ) : ℝ) * (C * ‖c‖) :=
        (div_le_iff₀ hCc_pos).mp hA_le
      rw [le_div_iff₀ (Real.exp_pos 1)]
      linarith [sq (Real.exp 1)]
    have hexp_pow : Real.exp ((p - 1 : ℕ) : ℝ) ≤
        (((p - 1 : ℕ) : ℝ) * (C * ‖c‖) / Real.exp 1) ^ (p - 1) := by
      calc
        Real.exp ((p - 1 : ℕ) : ℝ)
            = Real.exp 1 ^ (p - 1) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (((p - 1 : ℕ) : ℝ) * (C * ‖c‖) / Real.exp 1) ^ (p - 1) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le hbase (p - 1)
    have h2M_le : 2 * M ≤ ‖c‖ * Real.exp ((p - 1 : ℕ) : ℝ) := by
      have hexpB : 2 * M / ‖c‖ ≤ Real.exp ((p - 1 : ℕ) : ℝ) := by
        rw [← Real.exp_log (zero_lt_one.trans_le hdiv_ge1)]
        exact Real.exp_le_exp.mpr hB_le
      linarith [(div_le_iff₀ hc_pos).mp hexpB]
    have hpow_c : ‖c‖ ^ p = ‖c‖ * ‖c‖ ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    calc
      2 * M ≤ ‖c‖ * Real.exp ((p - 1 : ℕ) : ℝ) := h2M_le
      _ ≤ ‖c‖ * (((p - 1 : ℕ) : ℝ) * (C * ‖c‖) / Real.exp 1) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left hexp_pow hc_pos.le
      _ = ‖c‖ * ((((p - 1 : ℕ) : ℝ) / Real.exp 1) ^ (p - 1) * (C * ‖c‖) ^ (p - 1)) := by
          rw [mul_div_right_comm, mul_pow]
      _ ≤ ‖c‖ * (((p - 1).factorial : ℝ) * (C * ‖c‖) ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (stirling_lower hq1) (by positivity)) hc_pos.le
      _ = ((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p := by
          rw [mul_pow, hpow_c]; ring

/-- Existence of a threshold degree $p_0 \ge 2$ above which
$(p - 1)! \, C^{p - 1} \|\mathbf{c}\|_\infty^p \ge 2 M$. -/
theorem exists_defectThreshold_bound {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    (M : ℝ) :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧
      ∀ p : ℕ, p₀ ≤ p → 2 * M ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p := by
  let M' : ℝ := max M (‖c‖ / 2)
  have hM' : ‖c‖ ≤ 2 * M' := by
    have hle : ‖c‖ / 2 ≤ M' := le_max_right _ _
    linarith
  obtain ⟨p₀, hp₀2, _, hp₀⟩ := defect_stirling_threshold hC hc hM'
  exact ⟨p₀, hp₀2, fun p hp ↦
    (by linarith [le_max_left M (‖c‖ / 2)] : 2 * M ≤ 2 * M').trans (hp₀ p hp)⟩

/-- Least integer $p_* \ge 2$ such that $(p - 1)! \, C^{p - 1} \|\mathbf{c}\|_\infty^p \ge 2 M$
for all $p \ge p_*$ (totalized to $2$ when $C \le 0$ or $\mathbf{c} = 0$). -/
noncomputable def defectThreshold (C : ℝ) (c : Fin 4 → ℝ) (M : ℝ) : ℕ :=
  if h : 0 < C ∧ c ≠ 0 then
    @Nat.find _ (Classical.decPred _) (exists_defectThreshold_bound h.1 h.2 M)
  else 2

/-- Definitional unfolding of `defectThreshold`. -/
theorem defectThreshold_def (C : ℝ) (c : Fin 4 → ℝ) (M : ℝ) :
    defectThreshold C c M =
      if h : 0 < C ∧ c ≠ 0 then
        @Nat.find _ (Classical.decPred _) (exists_defectThreshold_bound h.1 h.2 M)
      else 2 := by
  unfold defectThreshold; rfl

/-- Lower bound $2 \le p_*$ for `defectThreshold`. -/
theorem two_le_defectThreshold (C : ℝ) (c : Fin 4 → ℝ) (M : ℝ) :
    2 ≤ defectThreshold C c M := by
  rw [defectThreshold_def]
  split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) (exists_defectThreshold_bound h.1 h.2 M)).1
  · exact le_rfl

/-- Defining threshold property of `defectThreshold`: for $C > 0$, $\mathbf{c} \neq 0$, and
$p \ge p_*$, $(p - 1)! \, C^{p - 1} \|\mathbf{c}\|_\infty^p \ge 2 M$. -/
theorem defectThreshold_spec {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0) (M : ℝ)
    {p : ℕ} (hp : defectThreshold C c M ≤ p) :
    2 * M ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p := by
  rw [defectThreshold_def] at hp
  split_ifs at hp with h
  · exact (@Nat.find_spec _ (Classical.decPred _) (exists_defectThreshold_bound h.1 h.2 M)).2 p hp
  · exact absurd ⟨hC, hc⟩ h

/-- Minimality of `defectThreshold`: if $q \ge 2$ satisfies
$(p - 1)! \, C^{p - 1} \|\mathbf{c}\|_\infty^p \ge 2 M$ for all $p \ge q$, then $p_* \le q$. -/
theorem defectThreshold_min {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0) (M : ℝ)
    {q : ℕ} (hq2 : 2 ≤ q)
    (hq : ∀ p : ℕ, q ≤ p → 2 * M ≤ ((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p) :
    defectThreshold C c M ≤ q := by
  rw [defectThreshold_def]
  split_ifs with h
  · exact @Nat.find_min' _ (Classical.decPred _) (exists_defectThreshold_bound h.1 h.2 M) q
      ⟨hq2, hq⟩
  · exact absurd ⟨hC, hc⟩ h

/-- Quantitative Stirling upper bound on `defectThreshold` when $2 M \ge \|\mathbf{c}\|_\infty$:
$p_* \le 2 + \frac{e^2}{C \|\mathbf{c}\|_\infty} + \log\frac{2 M}{\|\mathbf{c}\|_\infty}$. -/
theorem defectThreshold_le {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    {M : ℝ} (hM : ‖c‖ ≤ 2 * M) :
    (defectThreshold C c M : ℝ) ≤
      2 + Real.exp 1 ^ 2 / (C * ‖c‖) + Real.log (2 * M / ‖c‖) := by
  obtain ⟨p₀, hp₀2, hp₀_le, hp₀_spec⟩ := defect_stirling_threshold hC hc hM
  exact (Nat.cast_le.mpr (defectThreshold_min hC hc M hp₀2 hp₀_spec)).trans hp₀_le

/-- Irremovable defect on convergent series from factorial weight summability: for
$\mathbf{c} \neq 0$ and $(w_p)$ with
$M := \sum_{p \ge 2} |w_p| (p - 1)! C^{p - 1} \|\mathbf{c}\|_\infty^p < \infty$, if
$\sigma := \frac{1}{2} \|\mathbf{c}\|_\infty \min\{1, C\} < 1$ and
$p_* = \text{defectThreshold}(C, \mathbf{c}, M)$, there exists $\beta \in \mathcal{A}_C$ whose
ordinary and weighted series both converge absolutely at $\mathbf{c}$ and satisfy
$|\mathcal{S}_w B(\mathbf{c}) - B(\mathbf{c})| \ge \frac{\sigma^{p_*}}{2 (1 - \sigma)} > 0$. -/
theorem defect_on_convergent_series_of_summable {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    {w : ℕ → ℝ}
    (hM_sum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      |w p.1| * ((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) * ‖c‖ ^ p.1))
    (hσ : (1 / 2 : ℝ) * ‖c‖ * min 1 C < 1) :
    let M : ℝ := ∑' p : {p : ℕ // 2 ≤ p},
      |w p.1| * ((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) * ‖c‖ ^ p.1
    let σ : ℝ := (1 / 2 : ℝ) * ‖c‖ * min 1 C
    let pStar : ℕ := defectThreshold C c M
    0 < σ ^ pStar / (2 * (1 - σ)) ∧
      (‖c‖ ≤ 2 * M →
        (pStar : ℝ) ≤ 2 + Real.exp 1 ^ 2 / (C * ‖c‖) + Real.log (2 * M / ‖c‖)) ∧
      ∃ β : MultiIndex 4 → ℝ,
        IsAdmissibleCoeff C β ∧
        Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) ∧
        Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |w p.1 * homogPartReal β p.1 c|) ∧
        σ ^ pStar / (2 * (1 - σ)) ≤
          |weightedRule w β c - ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c| := by
  intro M σ pStar
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hmin_pos : 0 < min (1 : ℝ) C := lt_min zero_lt_one hC
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hσ
  have hpStar2 : 2 ≤ pStar := two_le_defectThreshold C c M
  refine ⟨by positivity, fun hM ↦ defectThreshold_le hC hc hM, ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_coord_abs_eq_norm c
  have hci₀_ne : c i₀ ≠ 0 := by
    intro h0; rw [← hi₀, h0, abs_zero] at hc_pos; exact lt_irrefl 0 hc_pos
  let β : MultiIndex 4 → ℝ := fun m ↦
    if pStar ≤ m.degree ∧ m = Pi.single i₀ m.degree then (σ / c i₀) ^ m.degree else 0
  have hβ : IsAdmissibleCoeff C β := by
    intro m hm
    dsimp [β]
    split_ifs with h
    · set p : ℕ := m.degree
      have hratio : |σ / c i₀| = (1 / 2 : ℝ) * min 1 C := by
        rw [abs_div, hi₀, abs_of_pos hσ_pos]
        dsimp [σ]
        field_simp [hc_pos.ne']
      rw [abs_pow, hratio]
      have hpow_le : ((1 / 2 : ℝ) * min 1 C) ^ p ≤ C ^ (p - 1) := by
        rcases le_or_gt 1 C with hC1 | hC1
        · rw [min_eq_left hC1]
          have h1 : ((1 / 2 : ℝ) * 1) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact h1.trans (one_le_pow₀ hC1)
        · rw [min_eq_right hC1.le, mul_pow]
          have hpowC : C ^ p = C * C ^ (p - 1) := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
          rw [hpowC]
          have hhalf : (1 / 2 : ℝ) ^ p * C ≤ 1 := by
            have hh : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith
          calc
            (1 / 2 : ℝ) ^ p * (C * C ^ (p - 1))
                = ((1 / 2 : ℝ) ^ p * C) * C ^ (p - 1) := by ring
            _ ≤ C ^ (p - 1) := mul_le_of_le_one_left (pow_nonneg hC.le _) hhalf
      have hfac1 : (1 : ℝ) ≤ ((p - 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (p - 1)
      exact hpow_le.trans (le_mul_of_one_le_left (pow_nonneg hC.le _) hfac1)
    · simp only [abs_zero]; positivity
  have hhomog (p : {p : ℕ // 2 ≤ p}) :
      homogPartReal β p.1 c = if pStar ≤ p.1 then σ ^ p.1 else 0 := by
    rw [homogPartReal_def]
    split_ifs with hp
    · rw [Finset.sum_eq_single (Pi.single i₀ p.1)]
      · have hdeg : MultiIndex.degree (Pi.single i₀ p.1 : MultiIndex 4) = p.1 :=
          MultiIndex.degree_single i₀ p.1
        simp only [β, hdeg, hp, true_and, ↓reduceIte, MultiIndex.monomial_single]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hci₀_ne)]
      · intro m hm hne
        have hm_deg : MultiIndex.degree m = p.1 := mem_multiIndexDegFinset_iff.mp hm
        have hnot : ¬ (pStar ≤ MultiIndex.degree m ∧ m = Pi.single i₀ (MultiIndex.degree m)) := by
          rintro ⟨_, heq⟩; exact hne (by simpa [hm_deg] using heq)
        dsimp [β]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
      · intro hmem
        exact absurd (mem_multiIndexDegFinset_iff.mpr (MultiIndex.degree_single i₀ p.1)) hmem
    · refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_deg : MultiIndex.degree m = p.1 := mem_multiIndexDegFinset_iff.mp hm
      have hnot : ¬ (pStar ≤ MultiIndex.degree m ∧ m = Pi.single i₀ (MultiIndex.degree m)) := by
        rintro ⟨hle, _⟩; exact hp (hm_deg ▸ hle)
      dsimp [β]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
  let e2 : ℕ ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun k ↦ ⟨k + 2, by omega⟩, invFun := fun p ↦ p.1 - 2
      left_inv := fun k ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  have hgeom : HasSum (fun k : ℕ ↦ σ ^ (k + pStar)) (σ ^ pStar / (1 - σ)) := by
    simpa [pow_add, mul_comm, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hσ_pos.le hσ).mul_left (σ ^ pStar)
  have htail_hasSum : HasSum (fun p : {p : ℕ // 2 ≤ p} ↦ if pStar ≤ p.1 then σ ^ p.1 else 0)
      (σ ^ pStar / (1 - σ)) := by
    rw [← e2.hasSum_iff]
    let d : ℕ := pStar - 2
    have hshift : HasSum (fun k : ℕ ↦
        if pStar ≤ (e2 (k + d)).1 then σ ^ (e2 (k + d)).1 else 0) (σ ^ pStar / (1 - σ)) := by
      refine hgeom.congr_fun fun k ↦ ?_
      have heq : (e2 (k + d)).1 = k + pStar := by dsimp [e2, d]; omega
      rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : pStar ≤ k + pStar) h]
    have hfin0 : ∑ j ∈ Finset.range d,
        (if pStar ≤ (e2 j).1 then σ ^ (e2 j).1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hlt : ¬ (pStar ≤ j + 2) := by have := Finset.mem_range.mp hj; omega
        simp [e2, hlt]
    have hfull := (hasSum_nat_add_iff d (f := fun j : ℕ ↦
      if pStar ≤ (e2 j).1 then σ ^ (e2 j).1 else 0)).mp hshift
    rw [hfin0, add_zero] at hfull
    exact hfull
  have hB_hasSum : HasSum (fun p : {p : ℕ // 2 ≤ p} ↦ homogPartReal β p.1 c)
      (σ ^ pStar / (1 - σ)) :=
    htail_hasSum.congr_fun fun p ↦ hhomog p
  have hB_abs_sum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) := by
    refine htail_hasSum.summable.congr fun p ↦ ?_
    rw [hhomog p]
    split_ifs
    · exact (abs_of_pos (pow_pos hσ_pos _)).symm
    · simp
  have hw_le_half : ∀ p : ℕ, pStar ≤ p → |w p| ≤ 1 / 2 := by
    intro p hp
    have hp2 : 2 ≤ p := le_trans hpStar2 hp
    have hden_pos : 0 < ((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p := by positivity
    have hle_M : |w p| * (((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p) ≤ M := by
      have hle := hM_sum.le_tsum (⟨p, hp2⟩ : {q : ℕ // 2 ≤ q}) fun q _ ↦ by positivity
      simpa [M, mul_assoc] using hle
    have hspec := defectThreshold_spec hC hc M hp
    linarith [(le_div_iff₀ hden_pos).mpr hle_M, (div_le_iff₀ hden_pos).mpr (by linarith :
      M ≤ (1 / 2 : ℝ) * (((p - 1).factorial : ℝ) * C ^ (p - 1) * ‖c‖ ^ p))]
  have hwB_abs_sum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |w p.1 * homogPartReal β p.1 c|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) htail_hasSum.summable
    rw [abs_mul, hhomog p]
    split_ifs with hp
    · rw [abs_of_pos (pow_pos hσ_pos _)]
      have hw_le1 : |w p.1| ≤ 1 := (hw_le_half p.1 hp).trans (by norm_num)
      exact mul_le_of_le_one_left (pow_pos hσ_pos _).le hw_le1
    · simp
  have hwB_sum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ w p.1 * homogPartReal β p.1 c) :=
    hwB_abs_sum.of_norm
  have hdiff_sum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      (1 - w p.1) * homogPartReal β p.1 c) := by
    refine (hB_hasSum.summable.sub hwB_sum).congr fun p ↦ ?_
    ring
  have hdiff_eq : ∑' p : {p : ℕ // 2 ≤ p}, (1 - w p.1) * homogPartReal β p.1 c =
      (∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c) - weightedRule w β c := by
    rw [weightedRule_def, ← hB_hasSum.summable.tsum_sub hwB_sum]
    exact tsum_congr fun p ↦ by ring
  have hterm_ge : ∀ p : {p : ℕ // 2 ≤ p},
      (1 / 2 : ℝ) * (if pStar ≤ p.1 then σ ^ p.1 else 0) ≤
        (1 - w p.1) * homogPartReal β p.1 c := by
    intro p
    rw [hhomog p]
    split_ifs with hp
    · have hw_p : w p.1 ≤ 1 / 2 := (le_abs_self (w p.1)).trans (hw_le_half p.1 hp)
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_pos hσ_pos _).le
    · simp
  have hterm_nn : ∀ p : {p : ℕ // 2 ≤ p},
      0 ≤ (1 - w p.1) * homogPartReal β p.1 c := fun p ↦
    (mul_nonneg (by norm_num) (by split_ifs <;> positivity)).trans (hterm_ge p)
  have htsum_ge : σ ^ pStar / (2 * (1 - σ)) ≤
      ∑' p : {p : ℕ // 2 ≤ p}, (1 - w p.1) * homogPartReal β p.1 c := by
    have hlhs_hasSum := htail_hasSum.mul_left (1 / 2 : ℝ)
    have hlhs_eq : (1 / 2 : ℝ) * (σ ^ pStar / (1 - σ)) = σ ^ pStar / (2 * (1 - σ)) := by
      field_simp [h1σ_pos.ne']
    rw [← hlhs_eq, ← hlhs_hasSum.tsum_eq]
    exact hlhs_hasSum.summable.tsum_le_tsum hterm_ge hdiff_sum
  refine ⟨β, hβ, hB_abs_sum, hwB_abs_sum, ?_⟩
  rw [abs_sub_comm, ← hdiff_eq, abs_of_nonneg (tsum_nonneg hterm_nn)]
  exact htsum_ge

/-- The defect on convergent series cannot be removed: for every $\mathbf{c} \neq 0$ and every
weight sequence $(w_p)$ whose weighted rule converges absolutely across $\mathcal{A}_C$ (with
factorial series sum $M$), if $\sigma := \frac{1}{2} \|\mathbf{c}\|_\infty \min\{1, C\} < 1$ and
$p_* = \text{defectThreshold}(C, \mathbf{c}, M)$, there exists an admissible family
$\beta \in \mathcal{A}_C$ whose ordinary series converges absolutely at $\mathbf{c}$ and satisfies
$|\mathcal{S}_w B(\mathbf{c}) - B(\mathbf{c})| \ge \frac{\sigma^{p_*}}{2 (1 - \sigma)} > 0$. -/
theorem defect_on_convergent_series {C : ℝ} (hC : 0 < C) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    {w : ℕ → ℝ}
    (hw : ∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
      Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |w p.1 * homogPartReal β p.1 c|))
    (hσ : (1 / 2 : ℝ) * ‖c‖ * min 1 C < 1) :
    let M : ℝ := ∑' p : {p : ℕ // 2 ≤ p},
      |w p.1| * ((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) * ‖c‖ ^ p.1
    let σ : ℝ := (1 / 2 : ℝ) * ‖c‖ * min 1 C
    let pStar : ℕ := defectThreshold C c M
    0 < σ ^ pStar / (2 * (1 - σ)) ∧
      (‖c‖ ≤ 2 * M →
        (pStar : ℝ) ≤ 2 + Real.exp 1 ^ 2 / (C * ‖c‖) + Real.log (2 * M / ‖c‖)) ∧
      ∃ β : MultiIndex 4 → ℝ,
        IsAdmissibleCoeff C β ∧
        Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) ∧
        σ ^ pStar / (2 * (1 - σ)) ≤
          |weightedRule w β c - ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c| := by
  obtain ⟨hpos, hle, β, hβ, hB, _, hdef⟩ :=
    defect_on_convergent_series_of_summable hC hc (dichotomy_wellDefined hC hc hw).1 hσ
  exact ⟨hpos, hle, β, hβ, hB, hdef⟩

end DichotomyAndDefect

/-! ### Subsection 9.5 (Part 1): Gevrey-1 Ball Rigidity and Single-Axis Homogeneous Parts -/

section RigidityBase

/-- Rigidity on a punctured ball (general sequence form): if $f$ and $g$ share the same Gevrey-1
partial sums $\sum_{p=2}^N b_p(\mathbf{c})$ with remainder
$A \, N! \, (M \|\mathbf{c}\|_\infty)^{N+1}$ for all $N \ge 1$ on
$\{0 < \|\mathbf{c}\|_\infty < r\}$, then for $y = M \|\mathbf{c}\|_\infty \le 1$,
$|f(\mathbf{c}) - g(\mathbf{c})| \le 2 A \inf_{N \ge 1} N! y^{N+1} \le
2 A e^2 y^{1/2} e^{-1/y}$. -/
theorem rigidity_on_ball_of_seq {r A M : ℝ} (hA : 0 < A) (hM : 0 < M)
    (b : ℕ → (Fin 4 → ℝ) → ℝ) {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ∀ c : Fin 4 → ℝ, 0 < ‖c‖ → ‖c‖ < r → ∀ N : ℕ, 1 ≤ N →
      |f c - ∑ p ∈ Finset.Icc 2 N, b p c| ≤ A * (N.factorial : ℝ) * (M * ‖c‖) ^ (N + 1))
    (hg : ∀ c : Fin 4 → ℝ, 0 < ‖c‖ → ‖c‖ < r → ∀ N : ℕ, 1 ≤ N →
      |g c - ∑ p ∈ Finset.Icc 2 N, b p c| ≤ A * (N.factorial : ℝ) * (M * ‖c‖) ^ (N + 1))
    {c : Fin 4 → ℝ} (hc₀ : 0 < ‖c‖) (hcr : ‖c‖ < r) (hy₁ : M * ‖c‖ ≤ 1) :
    |f c - g c| ≤
        2 * A * (⨅ N : {N : ℕ // 1 ≤ N}, (N.1.factorial : ℝ) * (M * ‖c‖) ^ (N.1 + 1)) ∧
      2 * A * (⨅ N : {N : ℕ // 1 ≤ N}, (N.1.factorial : ℝ) * (M * ‖c‖) ^ (N.1 + 1)) ≤
        2 * A * Real.exp 1 ^ 2 * (M * ‖c‖) ^ ((1 : ℝ) / 2) * Real.exp (-1 / (M * ‖c‖)) := by
  set y : ℝ := M * ‖c‖
  have hy₀ : 0 < y := mul_pos hM hc₀
  have h2A_pos : 0 < 2 * A := by positivity
  have hpt : ∀ N : {N : ℕ // 1 ≤ N},
      |f c - g c| / (2 * A) ≤ (N.1.factorial : ℝ) * y ^ (N.1 + 1) := by
    intro N
    rw [div_le_iff₀ h2A_pos]
    have h1 := hf c hc₀ hcr N.1 N.2
    have h2 := hg c hc₀ hcr N.1 N.2
    have htri : |f c - g c| ≤
        |f c - ∑ p ∈ Finset.Icc 2 N.1, b p c| + |g c - ∑ p ∈ Finset.Icc 2 N.1, b p c| := by
      have heq : f c - g c =
          (f c - ∑ p ∈ Finset.Icc 2 N.1, b p c) - (g c - ∑ p ∈ Finset.Icc 2 N.1, b p c) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith
  have hinf1 : |f c - g c| ≤
      2 * A * (⨅ N : {N : ℕ // 1 ≤ N}, (N.1.factorial : ℝ) * y ^ (N.1 + 1)) := by
    rw [mul_comm (2 * A), ← div_le_iff₀ h2A_pos]
    exact le_ciInf hpt
  obtain ⟨N₀, hN₀, hle₀⟩ := leastTerm_upper_exists hy₀ hy₁
  have hbdd :
      BddBelow (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ (N.1.factorial : ℝ) * y ^ (N.1 + 1)) :=
    ⟨0, fun _ ⟨N, hN⟩ ↦ hN ▸ by positivity⟩
  have hrpow_half : y * y ^ (-(1 / 2 : ℝ)) = y ^ ((1 : ℝ) / 2) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy₀]
    norm_num
  have hinf2 : (⨅ N : {N : ℕ // 1 ≤ N}, (N.1.factorial : ℝ) * y ^ (N.1 + 1)) ≤
      Real.exp 1 ^ 2 * y ^ ((1 : ℝ) / 2) * Real.exp (-1 / y) := by
    refine (ciInf_le hbdd ⟨N₀, hN₀⟩).trans ?_
    calc
      (N₀.factorial : ℝ) * y ^ (N₀ + 1)
          = y * ((N₀.factorial : ℝ) * y ^ N₀) := by rw [pow_succ]; ring
      _ ≤ y * (Real.exp 1 ^ 2 * y ^ (-(1 / 2 : ℝ)) * Real.exp (-1 / y)) :=
          mul_le_mul_of_nonneg_left hle₀ hy₀.le
      _ = Real.exp 1 ^ 2 * (y * y ^ (-(1 / 2 : ℝ))) * Real.exp (-1 / y) := by ring
      _ = Real.exp 1 ^ 2 * y ^ ((1 : ℝ) / 2) * Real.exp (-1 / y) := by rw [hrpow_half]
  refine ⟨hinf1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hinf2 h2A_pos.le
  linarith

/-- Rigidity on a punctured ball for formal beta-function partial sums: if $f$ and $g$ obey
$\left|f(\mathbf{c}) - \sum_{p=2}^N b_p(\mathbf{c})\right| \le
A N! (M \|\mathbf{c}\|_\infty)^{N+1}$ and
$\left|g(\mathbf{c}) - \sum_{p=2}^N b_p(\mathbf{c})\right| \le
A N! (M \|\mathbf{c}\|_\infty)^{N+1}$ on $\{0 < \|\mathbf{c}\|_\infty < r\}$ for all $N \ge 1$,
then for $y = M \|\mathbf{c}\|_\infty \le 1$,
$|f(\mathbf{c}) - g(\mathbf{c})| \le 2 A \inf_{N \ge 1} N! y^{N+1} \le
2 A e^2 y^{1/2} e^{-1/y}$. -/
theorem rigidity_on_ball {r A M : ℝ} (hA : 0 < A) (hM : 0 < M)
    (β : MultiIndex 4 → ℝ) {f g : (Fin 4 → ℝ) → ℝ}
    (hf : ∀ c : Fin 4 → ℝ, 0 < ‖c‖ → ‖c‖ < r → ∀ N : ℕ, 1 ≤ N →
      |f c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
        A * (N.factorial : ℝ) * (M * ‖c‖) ^ (N + 1))
    (hg : ∀ c : Fin 4 → ℝ, 0 < ‖c‖ → ‖c‖ < r → ∀ N : ℕ, 1 ≤ N →
      |g c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
        A * (N.factorial : ℝ) * (M * ‖c‖) ^ (N + 1))
    {c : Fin 4 → ℝ} (hc₀ : 0 < ‖c‖) (hcr : ‖c‖ < r) (hy₁ : M * ‖c‖ ≤ 1) :
    |f c - g c| ≤
        2 * A * (⨅ N : {N : ℕ // 1 ≤ N}, (N.1.factorial : ℝ) * (M * ‖c‖) ^ (N.1 + 1)) ∧
      2 * A * (⨅ N : {N : ℕ // 1 ≤ N}, (N.1.factorial : ℝ) * (M * ‖c‖) ^ (N.1 + 1)) ≤
        2 * A * Real.exp 1 ^ 2 * (M * ‖c‖) ^ ((1 : ℝ) / 2) * Real.exp (-1 / (M * ‖c‖)) :=
  rigidity_on_ball_of_seq hA hM (homogPartReal β) hf hg hc₀ hcr hy₁

/-- Sup norm of the coordinate vector $c_1 e_0 \in \mathbb{R}^4$. -/
theorem norm_smul_single_zero (c₁ : ℝ) :
    ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖ = |c₁| := by
  rw [norm_smul, Real.norm_eq_abs]
  have hunit : ‖(Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖ = 1 :=
    le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by by_cases hi : i = 0 <;> simp [hi])
      (by simpa using norm_le_pi_norm (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) 0)
  rw [hunit, mul_one]

/-- Degree-$p$ homogeneous part of `singleAxisPoleBeta C` at $\mathbf{c} \in \mathbb{R}^4$:
$b_p(\mathbf{c}) = (p - 1)! \, C^{p - 1} c_0^p$ for $p \ge 2$, and $0$ for $p < 2$. -/
@[simp, grind =]
theorem homogPartReal_singleAxisPoleBeta (C : ℝ) (p : ℕ) (c : Fin 4 → ℝ) :
    homogPartReal (singleAxisPoleBeta C) p c =
      if 2 ≤ p then ((p - 1).factorial : ℝ) * C ^ (p - 1) * (c 0) ^ p else 0 := by
  rw [homogPartReal_def]
  split_ifs with hp
  · rw [Finset.sum_eq_single (Pi.single 0 p)]
    · rw [singleAxisPoleBeta_single C hp, MultiIndex.monomial_single]
    · intro m hm hne
      have hm_deg : MultiIndex.degree m = p := mem_multiIndexDegFinset_iff.mp hm
      have hnot : ¬ (2 ≤ MultiIndex.degree m ∧ m = Pi.single 0 (MultiIndex.degree m)) := by
        rintro ⟨_, heq⟩
        exact hne (by simpa [hm_deg] using heq)
      rw [singleAxisPoleBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
    · intro hmem
      exact absurd (mem_multiIndexDegFinset_iff.mpr (MultiIndex.degree_single 0 p)) hmem
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_deg : MultiIndex.degree m = p := mem_multiIndexDegFinset_iff.mp hm
    have hnot : ¬ (2 ≤ MultiIndex.degree m ∧ m = Pi.single 0 (MultiIndex.degree m)) := by
      rintro ⟨hle, _⟩; exact hp (hm_deg ▸ hle)
    rw [singleAxisPoleBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]

end RigidityBase

end Papers.arxiv_2609_29605
