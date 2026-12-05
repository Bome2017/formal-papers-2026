module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_07671.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lemniscate Acceleration Parameters, Scalar Path Problem, and Asymptotics

Scalar theory underlying the optimality and uniqueness of Lemniscate acceleration for
distance-to-gradient guarantees (`arXiv:2609.07671`):

1. **Step ratio `lemniPsi` and lower-envelope operator `lemniPsiEnv`**: rational step objective
   `Ψ(a, b) = (a - b)² / (a (1 - b²))` with the `0 / 0 = 0` endpoint convention, strict
   monotonicity in both arguments, Möbius reversal invariance, explicit quadratic lower-envelope
   step `lemniPsiEnv`, and iterated envelope sequence `lemniEnv`.
2. **Lemniscate parameters (`lemniOmega`, `lemniRho`, `lemniPhi`), `lemniRate`, and
   `lemniMatrix`**: existence and uniqueness of `(Ω_N, ρ)` solving the Lemniscate recursion,
   Möbius reversal symmetry `ρ_j = (1 - ρ_{N+1-j}) / (1 + ρ_{N+1-j})`, strictly increasing
   parameters `φ_i = (1 + ρ_i²) / (2 ρ_i)`, optimal rate `r_Lemni = 1 / Ω_N²`, and the unit lower
   triangular Lemniscate method matrix `W_Lemni`.
3. **Scalar Lemniscate path problem and sequential stability**: compactness of the monotone chain
   polytope `lemniChainSet N`, exact minimum `1 / Ω_N` and unique attainment by `lemniRho N`, and
   convergence `ρ^(k) → ρ` for any asymptotically optimal chain sequence.
4. **Asymptotics**: explicit quadratic bounds `Ω_N = Θ(N²)` and quartic rate bounds
   `r_Lemni = Θ(1 / N⁴)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.lemniPsi`, `Papers.arxiv_2609_07671.lemniPsiEnv`,
  `Papers.arxiv_2609_07671.lemniEnv`.
* `Papers.arxiv_2609_07671.lemniOmega`, `Papers.arxiv_2609_07671.lemniRho`,
  `Papers.arxiv_2609_07671.lemniPhi`, `Papers.arxiv_2609_07671.lemniRate`,
  `Papers.arxiv_2609_07671.lemniMatrix`.
* `Papers.arxiv_2609_07671.lemniChainSet`, `Papers.arxiv_2609_07671.lemniChainObj`,
  `Papers.arxiv_2609_07671.sInf_image_lemniChainObj`,
  `Papers.arxiv_2609_07671.lemniChainObj_le_inv_lemniOmega_iff`,
  `Papers.arxiv_2609_07671.tendsto_lemniRho_of_tendsto_lemniChainObj`.
* `Papers.arxiv_2609_07671.lemniOmega_isTheta`, `Papers.arxiv_2609_07671.lemniRate_isTheta`.

## Source correspondence

Formalizes scalar results from `arXiv:2609.07671`:
* `contents/lemniscate.tex`: `lemniOmega`, `lemniRho`, `lemniPhi`, `lemniRate`,
  `lemniMatrix`, `lemniChainSet`, `lemniChainObj`, `sInf_image_lemniChainObj`, and
  `lemniChainObj_le_inv_lemniOmega_iff`.
* `appendix/optimal_method_discovery.tex`: Möbius reversal
  symmetry `lemniRho_mobius_rev` and incremental step identity `lemniMatrix_succ_sub_castSucc`.
* `appendix/limiting_factors.tex` (Section D.3): sequential stability
  `tendsto_lemniRho_of_tendsto_lemniChainObj`.
* `contents/introduction.tex`: asymptotic scaling `lemniRate_isTheta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Filter Matrix Set Topology

/-! ### 1. Step ratio `lemniPsi`, lower-envelope step `lemniPsiEnv`, and envelope `lemniEnv` -/

section StepEnvelope

/-- Scalar Lemniscate step ratio `Ψ(a, b) = (a - b) ^ 2 / (a * (1 - b ^ 2))`, satisfying
`lemniPsi 0 0 = 0` and `lemniPsi 1 1 = 0` via division by zero in `ℝ`. -/
noncomputable def lemniPsi (a b : ℝ) : ℝ := (a - b) ^ 2 / (a * (1 - b ^ 2))

theorem lemniPsi_def (a b : ℝ) : lemniPsi a b = (a - b) ^ 2 / (a * (1 - b ^ 2)) := by rfl

@[simp] theorem lemniPsi_self (a : ℝ) : lemniPsi a a = 0 := by simp [lemniPsi]
@[simp] theorem lemniPsi_zero_left (b : ℝ) : lemniPsi 0 b = 0 := by simp [lemniPsi]
@[simp] theorem lemniPsi_one_right (a : ℝ) : lemniPsi a 1 = 0 := by simp [lemniPsi]

@[simp]
theorem lemniPsi_zero_right (a : ℝ) : lemniPsi a 0 = a := by
  by_cases ha : a = 0
  · subst ha; simp [lemniPsi]
  · simp [lemniPsi, sq, mul_div_cancel_left₀ _ ha]

/-- `lemniPsi a b` is nonnegative for `0 ≤ a` and `0 ≤ b ≤ 1`. -/
theorem lemniPsi_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ lemniPsi a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg ha (by nlinarith))

/-- `lemniPsi a b` is strictly positive whenever `0 ≤ b < a ≤ 1`. -/
theorem lemniPsi_pos {a b : ℝ} (hb0 : 0 ≤ b) (hba : b < a) (ha1 : a ≤ 1) :
    0 < lemniPsi a b := by
  have ha0 : 0 < a := lt_of_le_of_lt hb0 hba
  have hb1 : b < 1 := lt_of_lt_of_le hba ha1
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hba)) (mul_pos ha0 (by nlinarith))

/-- On `0 ≤ b ≤ a ≤ 1`, `lemniPsi a b = 0` if and only if `a = b`. -/
theorem lemniPsi_eq_zero_iff {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    lemniPsi a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lemniPsi_self a⟩
  rcases eq_or_lt_of_le hba with rfl | hlt
  · rfl
  · exact absurd h (ne_of_gt (lemniPsi_pos hb0 hlt ha1))

/-- Division-free characterization of `lemniPsi a b ≤ m` on `0 ≤ b ≤ a ≤ 1` for `0 ≤ m`. -/
theorem lemniPsi_le_iff {a b m : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) (hm : 0 ≤ m) :
    lemniPsi a b ≤ m ↔ (a - b) ^ 2 ≤ m * a * (1 - b ^ 2) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp only [lemniPsi_self, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      hm, true_iff]
    have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
    positivity
  · have ha0 : 0 < a := lt_of_le_of_lt hb0 hlt
    have hb1 : b < 1 := lt_of_lt_of_le hlt ha1
    rw [lemniPsi_def, div_le_iff₀ (mul_pos ha0 (by nlinarith)), mul_assoc]

/-- Division-free characterization of `lemniPsi a b = m` on `0 ≤ b < a ≤ 1`. -/
theorem lemniPsi_eq_iff {a b m : ℝ} (hb0 : 0 ≤ b) (hba : b < a) (ha1 : a ≤ 1) :
    lemniPsi a b = m ↔ (a - b) ^ 2 = m * a * (1 - b ^ 2) := by
  have ha0 : 0 < a := lt_of_le_of_lt hb0 hba
  have hb1 : b < 1 := lt_of_lt_of_le hba ha1
  rw [lemniPsi_def, div_eq_iff (ne_of_gt (mul_pos ha0 (by nlinarith))), mul_assoc]

/-- For fixed `a ∈ (0, 1]`, `lemniPsi a b` is strictly decreasing in `b ∈ [0, a]`. -/
theorem lemniPsi_strictAnti_right {a b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂)
    (hb₂ : b₂ ≤ a) (ha1 : a ≤ 1) : lemniPsi a b₂ < lemniPsi a b₁ := by
  rcases eq_or_lt_of_le hb₂ with rfl | hb₂a
  · rw [lemniPsi_self]; exact lemniPsi_pos hb₁ hb ha1
  · have ha0 : 0 < a := lt_of_le_of_lt hb₁ (lt_trans hb hb₂a)
    have hb₁1 : b₁ < 1 := lt_of_lt_of_le (lt_trans hb hb₂a) ha1
    have hb₂1 : b₂ < 1 := lt_of_lt_of_le hb₂a ha1
    rw [lemniPsi_def, lemniPsi_def,
      div_lt_div_iff₀ (mul_pos ha0 (by nlinarith)) (mul_pos ha0 (by nlinarith))]
    have hid : (a - b₁) ^ 2 * (a * (1 - b₂ ^ 2)) - (a - b₂) ^ 2 * (a * (1 - b₁ ^ 2)) =
        a * (b₂ - b₁) * ((a - b₁) * (1 - a * b₂) + (a - b₂) * (1 - a * b₁)) := by ring
    have hpos : 0 < a * (b₂ - b₁) * ((a - b₁) * (1 - a * b₂) + (a - b₂) * (1 - a * b₁)) :=
      mul_pos (mul_pos ha0 (sub_pos.mpr hb))
        (add_pos (mul_pos (sub_pos.mpr (lt_trans hb hb₂a)) (by nlinarith))
          (mul_pos (sub_pos.mpr hb₂a) (by nlinarith)))
    linarith

/-- For fixed `b ≥ 0`, `lemniPsi a b` is strictly increasing in `a ∈ (b, 1]`. -/
theorem lemniPsi_strictMono_left {b a₁ a₂ : ℝ} (hb : 0 ≤ b) (ha₁ : b < a₁)
    (ha : a₁ < a₂) (ha₂ : a₂ ≤ 1) : lemniPsi a₁ b < lemniPsi a₂ b := by
  have ha₁0 : 0 < a₁ := lt_of_le_of_lt hb ha₁
  have ha₂0 : 0 < a₂ := lt_trans ha₁0 ha
  have hb1 : b < 1 := lt_of_lt_of_le (lt_trans ha₁ ha) ha₂
  have h1b : 0 < 1 - b ^ 2 := by nlinarith
  rw [lemniPsi_def, lemniPsi_def, div_lt_div_iff₀ (mul_pos ha₁0 h1b) (mul_pos ha₂0 h1b)]
  have hid : (a₂ - b) ^ 2 * (a₁ * (1 - b ^ 2)) - (a₁ - b) ^ 2 * (a₂ * (1 - b ^ 2)) =
      (1 - b ^ 2) * (a₂ - a₁) * (a₁ * a₂ - b ^ 2) := by ring
  have hpos : 0 < (1 - b ^ 2) * (a₂ - a₁) * (a₁ * a₂ - b ^ 2) :=
    mul_pos (mul_pos h1b (sub_pos.mpr ha)) (by nlinarith)
  linarith

/-- Möbius invariance of `lemniPsi` on `0 ≤ v ≤ u ≤ 1`. -/
theorem lemniPsi_mobius {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1) :
    lemniPsi ((1 - v) / (1 + v)) ((1 - u) / (1 + u)) = lemniPsi u v := by
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · simp
  · have hu0 : 0 < u := lt_of_le_of_lt hv hlt
    have hv1 : v < 1 := lt_of_lt_of_le hlt hu
    have h1v : 0 < 1 + v := by linarith
    have h1u : 0 < 1 + u := by linarith
    have h1mv : 0 < 1 - v := by linarith
    have h1v2 : 0 < 1 - v ^ 2 := by nlinarith
    have hb2 : 1 - ((1 - u) / (1 + u)) ^ 2 = 4 * u / (1 + u) ^ 2 := by field_simp; ring
    rw [lemniPsi_def, lemniPsi_def, hb2]
    field_simp
    ring

/-- Lower-envelope step operator `ψ_m(a)` solving `Ψ(a, b) ≤ m` minimally on `[0, a]`. -/
noncomputable def lemniPsiEnv (m a : ℝ) : ℝ :=
  if a ≤ m then 0 else (a - Real.sqrt (m * a * (1 - a ^ 2 + m * a))) / (1 + m * a)

theorem lemniPsiEnv_def (m a : ℝ) :
    lemniPsiEnv m a =
      if a ≤ m then 0 else (a - Real.sqrt (m * a * (1 - a ^ 2 + m * a))) / (1 + m * a) := by
  rfl

theorem lemniPsiEnv_eq_zero_of_le {m a : ℝ} (h : a ≤ m) : lemniPsiEnv m a = 0 := by
  simp [lemniPsiEnv, h]

theorem lemniPsiEnv_of_lt {m a : ℝ} (h : m < a) :
    lemniPsiEnv m a = (a - Real.sqrt (m * a * (1 - a ^ 2 + m * a))) / (1 + m * a) := by
  rw [lemniPsiEnv_def, ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt_of_ge hle)]

theorem lemniPsiEnv_zero_left {a : ℝ} (ha : 0 ≤ a) : lemniPsiEnv 0 a = a := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp [lemniPsiEnv]
  · rw [lemniPsiEnv_of_lt hpos]; simp

@[simp]
theorem lemniPsiEnv_zero_right {m : ℝ} (hm : 0 ≤ m) : lemniPsiEnv m 0 = 0 :=
  lemniPsiEnv_eq_zero_of_le hm

private theorem lemniPsiEnv_radicand_nonneg {m a : ℝ} (hm : 0 ≤ m) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ m * a * (1 - a ^ 2 + m * a) := by
  have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
  positivity

/-- Branch-free `max` representation of `lemniPsiEnv` on `0 ≤ m` and `0 ≤ a`. -/
theorem lemniPsiEnv_eq_max {m a : ℝ} (hm : 0 ≤ m) (ha0 : 0 ≤ a) :
    lemniPsiEnv m a =
      max 0 ((a - Real.sqrt (m * a * (1 - a ^ 2 + m * a))) / (1 + m * a)) := by
  have hden : 0 < 1 + m * a := by positivity
  have hfac : m * a * (1 - a ^ 2 + m * a) - a ^ 2 = a * (m - a) * (1 + m * a) := by ring
  by_cases hle : a ≤ m
  · rw [lemniPsiEnv_eq_zero_of_le hle, eq_comm, max_eq_left_iff, div_le_iff₀ hden, zero_mul,
      sub_nonpos]
    have hnonneg : 0 ≤ a * (m - a) * (1 + m * a) :=
      mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr hle)) hden.le
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have hlt : m < a := lt_of_not_ge hle
    have ha_pos : 0 < a := lt_of_le_of_lt hm hlt
    rw [lemniPsiEnv_of_lt hlt, eq_comm, max_eq_right_iff]
    have hneg : a * (m - a) * (1 + m * a) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos (sub_neg.mpr hlt)) hden
    exact (div_pos (sub_pos.mpr ((Real.sqrt_lt' ha_pos).mpr (by linarith))) hden).le

/-- `lemniPsiEnv` is jointly continuous on `{p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ∈ Set.Icc 0 1}`. -/
theorem continuousOn_lemniPsiEnv :
    ContinuousOn (fun p : ℝ × ℝ ↦ lemniPsiEnv p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ∈ Icc 0 1} := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        max 0 ((p.2 - Real.sqrt (p.1 * p.2 * (1 - p.2 ^ 2 + p.1 * p.2))) / (1 + p.1 * p.2)))
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ∈ Icc 0 1} := by
    refine continuousOn_const.sup (ContinuousOn.div ?_ (by fun_prop) ?_)
    · exact continuousOn_snd.sub (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    · rintro ⟨m, a⟩ ⟨hm, ha0, _⟩; positivity
  exact hcont.congr fun ⟨m, a⟩ ⟨hm, ha0, _⟩ ↦ lemniPsiEnv_eq_max hm ha0

/-- `lemniPsiEnv m a` is nonnegative for `0 ≤ m` and `0 ≤ a`. -/
theorem lemniPsiEnv_nonneg {m a : ℝ} (hm : 0 ≤ m) (ha0 : 0 ≤ a) :
    0 ≤ lemniPsiEnv m a := by
  rw [lemniPsiEnv_eq_max hm ha0]; exact le_max_left _ _

/-- `lemniPsiEnv m a ≤ a` for `0 ≤ m` and `0 ≤ a`. -/
theorem lemniPsiEnv_le_self {m a : ℝ} (hm : 0 ≤ m) (ha0 : 0 ≤ a) : lemniPsiEnv m a ≤ a := by
  by_cases hle : a ≤ m
  · rw [lemniPsiEnv_eq_zero_of_le hle]; exact ha0
  · rw [lemniPsiEnv_of_lt (lt_of_not_ge hle), div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (m * a * (1 - a ^ 2 + m * a))]

theorem lemniPsiEnv_mem_Icc {m a : ℝ} (hm : 0 ≤ m) (ha : a ∈ Icc 0 1) :
    lemniPsiEnv m a ∈ Icc 0 1 :=
  ⟨lemniPsiEnv_nonneg hm ha.1, (lemniPsiEnv_le_self hm ha.1).trans ha.2⟩

/-- For `0 ≤ m`, `0 < lemniPsiEnv m a ↔ m < a`. -/
theorem lemniPsiEnv_pos_iff {m a : ℝ} (hm : 0 ≤ m) : 0 < lemniPsiEnv m a ↔ m < a := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge
    rw [lemniPsiEnv_eq_zero_of_le (le_of_not_gt hge)] at hpos
    exact lt_irrefl 0 hpos
  · rw [lemniPsiEnv_of_lt hlt]
    have ha_pos : 0 < a := lt_of_le_of_lt hm hlt
    have hden : 0 < 1 + m * a := by positivity
    have hfac : m * a * (1 - a ^ 2 + m * a) - a ^ 2 = a * (m - a) * (1 + m * a) := by ring
    have hneg : a * (m - a) * (1 + m * a) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos (sub_neg.mpr hlt)) hden
    exact div_pos (sub_pos.mpr ((Real.sqrt_lt' ha_pos).mpr (by linarith))) hden

theorem lemniPsiEnv_eq_zero_iff {m a : ℝ} (hm : 0 ≤ m) : lemniPsiEnv m a = 0 ↔ a ≤ m :=
  ⟨fun h0 ↦ not_lt.mp fun hlt ↦ (ne_of_gt ((lemniPsiEnv_pos_iff hm).mpr hlt)) h0,
    lemniPsiEnv_eq_zero_of_le⟩

/-- Whenever `0 < m` and `0 < a`, `lemniPsiEnv m a < a`. -/
theorem lemniPsiEnv_lt_self {m a : ℝ} (hm : 0 < m) (ha0 : 0 < a) : lemniPsiEnv m a < a := by
  by_cases hle : a ≤ m
  · rw [lemniPsiEnv_eq_zero_of_le hle]; exact ha0
  · rw [lemniPsiEnv_of_lt (lt_of_not_ge hle), div_lt_iff₀ (by positivity)]
    have hma : 0 < m * a ^ 2 := by positivity
    linarith [Real.sqrt_nonneg (m * a * (1 - a ^ 2 + m * a))]

/-- When `0 ≤ m < a ≤ 1`, `b = lemniPsiEnv m a` satisfies `Ψ(a, b) = m`. -/
theorem lemniPsi_lemniPsiEnv_eq {m a : ℝ} (hm : 0 ≤ m) (hlt : m < a) (ha1 : a ≤ 1) :
    lemniPsi a (lemniPsiEnv m a) = m := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · rw [lemniPsiEnv_zero_left hlt.le, lemniPsi_self]
  · set b := lemniPsiEnv m a
    have ha0 : 0 ≤ a := (lt_trans hm_pos hlt).le
    have hden : 0 < 1 + m * a := by positivity
    rw [lemniPsi_eq_iff (lemniPsiEnv_nonneg hm ha0)
      (lemniPsiEnv_lt_self hm_pos (lt_trans hm_pos hlt)) ha1]
    have hb_eq : (1 + m * a) * b - a = -Real.sqrt (m * a * (1 - a ^ 2 + m * a)) := by
      have hb_def : b = (a - Real.sqrt (m * a * (1 - a ^ 2 + m * a))) / (1 + m * a) :=
        lemniPsiEnv_of_lt hlt
      rw [hb_def, mul_div_cancel₀ _ hden.ne']; ring
    have hsq : ((1 + m * a) * b - a) ^ 2 = m * a * (1 - a ^ 2 + m * a) := by
      rw [hb_eq, neg_sq, Real.sq_sqrt (lemniPsiEnv_radicand_nonneg hm ha0 ha1)]
    have hid : (1 + m * a) * ((a - b) ^ 2 - m * a * (1 - b ^ 2)) =
        ((1 + m * a) * b - a) ^ 2 - m * a * (1 - a ^ 2 + m * a) := by ring
    rcases mul_eq_zero.mp (by linarith : (1 + m * a) * ((a - b) ^ 2 - m * a * (1 - b ^ 2)) = 0)
      with h0 | h0 <;> linarith

/-- For `0 ≤ m` and `a ≤ 1`, `lemniPsi a (lemniPsiEnv m a) ≤ m`. -/
theorem lemniPsi_lemniPsiEnv_le {m a : ℝ} (hm : 0 ≤ m) (ha1 : a ≤ 1) :
    lemniPsi a (lemniPsiEnv m a) ≤ m := by
  by_cases hlt : m < a
  · exact (lemniPsi_lemniPsiEnv_eq hm hlt ha1).le
  · rw [lemniPsiEnv_eq_zero_of_le (le_of_not_gt hlt), lemniPsi_zero_right]
    exact le_of_not_gt hlt

/-- Lower-envelope characterization: for `0 < m` and `0 ≤ b ≤ a ≤ 1`,
`lemniPsi a b ≤ m ↔ lemniPsiEnv m a ≤ b`. -/
theorem lemniPsi_le_iff_lemniPsiEnv_le {m a b : ℝ} (hm : 0 < m) (hb0 : 0 ≤ b)
    (hba : b ≤ a) (ha1 : a ≤ 1) : lemniPsi a b ≤ m ↔ lemniPsiEnv m a ≤ b := by
  have ha0 : 0 ≤ a := hb0.trans hba
  by_cases hle : a ≤ m
  · rw [lemniPsiEnv_eq_zero_of_le hle]
    refine ⟨fun _ ↦ hb0, fun _ ↦ ?_⟩
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · simpa using hle
    · exact (lemniPsi_strictAnti_right le_rfl hb_pos hba ha1).le.trans (by simpa using hle)
  · have hlt : m < a := lt_of_not_ge hle
    have h_eq : lemniPsi a (lemniPsiEnv m a) = m := lemniPsi_lemniPsiEnv_eq hm.le hlt ha1
    have henv0 : 0 ≤ lemniPsiEnv m a := lemniPsiEnv_nonneg hm.le ha0
    have henva : lemniPsiEnv m a ≤ a := lemniPsiEnv_le_self hm.le ha0
    refine ⟨fun hpsi ↦ ?_, fun hgeb ↦ ?_⟩
    · by_contra hlt_b
      linarith [lemniPsi_strictAnti_right hb0 (lt_of_not_ge hlt_b) henva ha1]
    · rcases eq_or_lt_of_le hgeb with h_eq_b | hlt_b
      · rw [← h_eq_b, h_eq]
      · exact (lemniPsi_strictAnti_right henv0 hlt_b hba ha1).le.trans h_eq.le

/-- For `0 ≤ m`, `lemniPsiEnv m` is nondecreasing on `[0, 1]`. -/
theorem lemniPsiEnv_mono_right {m a₁ a₂ : ℝ} (hm : 0 ≤ m) (ha₁ : 0 ≤ a₁)
    (ha : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1) : lemniPsiEnv m a₁ ≤ lemniPsiEnv m a₂ := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · rw [lemniPsiEnv_zero_left ha₁, lemniPsiEnv_zero_left (ha₁.trans ha)]; exact ha
  · rcases eq_or_lt_of_le ha with rfl | hlt
    · exact le_rfl
    · set b₂ := lemniPsiEnv m a₂
      have hb₂0 : 0 ≤ b₂ := lemniPsiEnv_nonneg hm (ha₁.trans ha)
      by_cases hb₂a₁ : a₁ ≤ b₂
      · exact (lemniPsiEnv_le_self hm ha₁).trans hb₂a₁
      · have hlt₁ : b₂ < a₁ := lt_of_not_ge hb₂a₁
        have hpsi : lemniPsi a₁ b₂ ≤ m :=
          (lemniPsi_strictMono_left hb₂0 hlt₁ hlt ha₂).le.trans (lemniPsi_lemniPsiEnv_le hm ha₂)
        exact (lemniPsi_le_iff_lemniPsiEnv_le hm_pos hb₂0 hlt₁.le (ha.trans ha₂)).mp hpsi

/-- Strict monotonicity of `lemniPsiEnv m` in `a`: whenever `0 < m`, `a₁ < a₂ ≤ 1`, and
`0 < lemniPsiEnv m a₂`, we have `lemniPsiEnv m a₁ < lemniPsiEnv m a₂`. -/
theorem lemniPsiEnv_strictMono_right {m a₁ a₂ : ℝ} (hm : 0 < m) (ha : a₁ < a₂)
    (ha₂ : a₂ ≤ 1) (hpos : 0 < lemniPsiEnv m a₂) : lemniPsiEnv m a₁ < lemniPsiEnv m a₂ := by
  by_cases hle₁ : a₁ ≤ m
  · rw [lemniPsiEnv_eq_zero_of_le hle₁]; exact hpos
  · have hlt₁ : m < a₁ := lt_of_not_ge hle₁
    set b₁ := lemniPsiEnv m a₁
    set b₂ := lemniPsiEnv m a₂
    have hb₁a₁ : b₁ < a₁ := lemniPsiEnv_lt_self hm (lt_trans hm hlt₁)
    have hpsi₁ : lemniPsi a₁ b₁ = m := lemniPsi_lemniPsiEnv_eq hm.le hlt₁ (ha.le.trans ha₂)
    have hpsi₂ : lemniPsi a₂ b₂ = m := lemniPsi_lemniPsiEnv_eq hm.le (lt_trans hlt₁ ha) ha₂
    by_contra hge
    have hb₂b₁ : b₂ ≤ b₁ := le_of_not_gt hge
    have hle_psi : lemniPsi a₁ b₁ ≤ lemniPsi a₁ b₂ := by
      rcases eq_or_lt_of_le hb₂b₁ with h_eq | hlt_b
      · rw [h_eq]
      · exact (lemniPsi_strictAnti_right hpos.le hlt_b hb₁a₁.le (ha.le.trans ha₂)).le
    linarith [lemniPsi_strictMono_left hpos.le (lt_of_le_of_lt hb₂b₁ hb₁a₁) ha ha₂]

/-- Strict antitonicity of `lemniPsiEnv` in `m`: whenever `0 ≤ m₁ < m₂`, `a ∈ [0, 1]`, and
`0 < lemniPsiEnv m₁ a`, we have `lemniPsiEnv m₂ a < lemniPsiEnv m₁ a`. -/
theorem lemniPsiEnv_strictAnti_left {m₁ m₂ a : ℝ} (hm₁ : 0 ≤ m₁) (hm : m₁ < m₂)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hpos : 0 < lemniPsiEnv m₁ a) :
    lemniPsiEnv m₂ a < lemniPsiEnv m₁ a := by
  have hm₂ : 0 < m₂ := lt_of_le_of_lt hm₁ hm
  have hlt₁ : m₁ < a := (lemniPsiEnv_pos_iff hm₁).mp hpos
  rcases eq_or_lt_of_le hm₁ with rfl | hm₁_pos
  · rw [lemniPsiEnv_zero_left ha0]; exact lemniPsiEnv_lt_self hm₂ hlt₁
  · by_cases hle₂ : a ≤ m₂
    · rw [lemniPsiEnv_eq_zero_of_le hle₂]; exact hpos
    · have hlt₂ : m₂ < a := lt_of_not_ge hle₂
      have hpsi₁ : lemniPsi a (lemniPsiEnv m₁ a) = m₁ := lemniPsi_lemniPsiEnv_eq hm₁ hlt₁ ha1
      have hpsi₂ : lemniPsi a (lemniPsiEnv m₂ a) = m₂ := lemniPsi_lemniPsiEnv_eq hm₂.le hlt₂ ha1
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with h_eq | hlt_b
      · rw [h_eq] at hpsi₁; linarith
      · linarith [lemniPsi_strictAnti_right hpos.le hlt_b (lemniPsiEnv_le_self hm₂.le ha0) ha1]

/-- For fixed `a ∈ [0, 1]`, `m ↦ lemniPsiEnv m a` is nonincreasing on `[0, ∞)`. -/
theorem lemniPsiEnv_antitone_left {m₁ m₂ a : ℝ} (hm₁ : 0 ≤ m₁) (hm : m₁ ≤ m₂)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : lemniPsiEnv m₂ a ≤ lemniPsiEnv m₁ a := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le (lemniPsiEnv_nonneg hm₁ ha0) with h0 | hpos
    · rw [← h0, lemniPsiEnv_eq_zero_of_le (((lemniPsiEnv_eq_zero_iff hm₁).mp h0.symm).trans hm)]
    · exact (lemniPsiEnv_strictAnti_left hm₁ hlt ha0 ha1 hpos).le

/-- Iterated lower-envelope sequence `lemniEnv m 0 = 1`,
`lemniEnv m (k + 1) = lemniPsiEnv m (lemniEnv m k)`. -/
noncomputable def lemniEnv (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => lemniPsiEnv m (lemniEnv m k)

theorem lemniEnv_def (m : ℝ) (k : ℕ) :
    lemniEnv m k = match k with | 0 => 1 | k + 1 => lemniPsiEnv m (lemniEnv m k) := by
  cases k <;> rfl

@[simp] theorem lemniEnv_zero (m : ℝ) : lemniEnv m 0 = 1 := by rfl
@[simp] theorem lemniEnv_succ (m : ℝ) (k : ℕ) :
    lemniEnv m (k + 1) = lemniPsiEnv m (lemniEnv m k) := by rfl

theorem lemniEnv_mem_Icc {m : ℝ} (hm : 0 ≤ m) (k : ℕ) : lemniEnv m k ∈ Icc 0 1 := by
  induction k with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ k ih => exact lemniPsiEnv_mem_Icc hm ih

@[simp]
theorem lemniEnv_zero_param (k : ℕ) : lemniEnv 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lemniEnv_succ, ih, lemniPsiEnv_zero_left zero_le_one]

theorem lemniEnv_one_param_succ (k : ℕ) : lemniEnv 1 (k + 1) = 0 := by
  induction k with
  | zero => simp [lemniPsiEnv_eq_zero_of_le]
  | succ k ih => rw [lemniEnv_succ, ih, lemniPsiEnv_zero_right zero_le_one]

/-- For `0 ≤ m`, the sequence `k ↦ lemniEnv m k` is nonincreasing. -/
theorem lemniEnv_antitone_step {m : ℝ} (hm : 0 ≤ m) : Antitone (lemniEnv m) :=
  antitone_nat_of_succ_le fun k ↦ lemniPsiEnv_le_self hm (lemniEnv_mem_Icc hm k).1

/-- Whenever `0 < m` and `0 < lemniEnv m k`, the next envelope value strictly decreases. -/
theorem lemniEnv_strict_step {m : ℝ} (hm : 0 < m) {k : ℕ} (hpos : 0 < lemniEnv m k) :
    lemniEnv m (k + 1) < lemniEnv m k :=
  lemniPsiEnv_lt_self hm hpos

/-- For every `k : ℕ`, `m ↦ lemniEnv m k` is continuous on `[0, ∞)`. -/
theorem continuousOn_lemniEnv (k : ℕ) : ContinuousOn (fun m ↦ lemniEnv m k) (Ici 0) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    exact continuousOn_lemniPsiEnv.comp (continuousOn_id.prodMk ih)
      fun m hm ↦ ⟨hm, lemniEnv_mem_Icc hm k⟩

/-- For every `k : ℕ`, `m ↦ lemniEnv m k` is nonincreasing on `[0, ∞)`. -/
theorem lemniEnv_antitone_param (k : ℕ) : AntitoneOn (fun m ↦ lemniEnv m k) (Ici 0) := by
  induction k with
  | zero => intro _ _ _ _ _; exact le_rfl
  | succ k ih =>
    intro m₁ hm₁ m₂ hm₂ hm
    have h₁ := lemniEnv_mem_Icc hm₁ k
    have h₂ := lemniEnv_mem_Icc hm₂ k
    exact (lemniPsiEnv_mono_right hm₂ h₂.1 (ih hm₁ hm₂ hm) h₁.2).trans
      (lemniPsiEnv_antitone_left hm₁ hm h₁.1 h₁.2)

/-- Strict monotonicity of `lemniEnv m k` in `m`: if `0 ≤ m₁ < m₂` and `0 < lemniEnv m₁ k`
with `1 ≤ k`, then `lemniEnv m₂ k < lemniEnv m₁ k`. -/
theorem lemniEnv_strictAnti_param {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm : m₁ < m₂) :
    ∀ {k : ℕ}, 1 ≤ k → 0 < lemniEnv m₁ k → lemniEnv m₂ k < lemniEnv m₁ k
  | 0, hk, _ => absurd hk (Nat.not_succ_le_zero 0)
  | k + 1, _, hpos => by
    have hm₂ : 0 ≤ m₂ := (hm₁.trans_lt hm).le
    have h₁ := lemniEnv_mem_Icc hm₁ k
    have h₂ := lemniEnv_mem_Icc hm₂ k
    exact (lemniPsiEnv_mono_right hm₂ h₂.1 (lemniEnv_antitone_param k hm₁ hm₂ hm.le) h₁.2).trans_lt
      (lemniPsiEnv_strictAnti_left hm₁ hm h₁.1 h₁.2 hpos)

end StepEnvelope

/-! ### 2. Lemniscate parameters (`lemniOmega`, `lemniRho`, `lemniPhi`) and `lemniMatrix` -/

section LemniscateParameters

/-- For every `N : ℕ`, there exists a unique `m > 0` satisfying `lemniEnv m N = m`. -/
theorem existsUnique_lemniEnv_fixedPoint (N : ℕ) : ∃! m : ℝ, 0 < m ∧ lemniEnv m N = m := by
  let g : ℝ → ℝ := fun m ↦ lemniEnv m N - m
  have hg_anti : StrictAntiOn g (Ici 0) := fun m₁ hm₁ m₂ hm₂ hlt ↦ by
    linarith [lemniEnv_antitone_param N hm₁ hm₂ hlt.le]
  have hex : ∃ m : ℝ, 0 < m ∧ lemniEnv m N = m := by
    cases N with
    | zero => exact ⟨1, zero_lt_one, rfl⟩
    | succ k =>
      have hg_cont : ContinuousOn g (Icc 0 1) :=
        ((continuousOn_lemniEnv (k + 1)).mono Icc_subset_Ici_self).sub continuousOn_id
      have hg0 : g 0 = 1 := by change lemniEnv 0 (k + 1) - 0 = 1; rw [lemniEnv_zero_param]; ring
      have hg1 : g 1 = -1 := by
        change lemniEnv 1 (k + 1) - 1 = -1; rw [lemniEnv_one_param_succ]; ring
      have h0mem : (0 : ℝ) ∈ Icc (g 1) (g 0) := by rw [hg1, hg0]; norm_num
      obtain ⟨m, ⟨hm0, _⟩, hgm⟩ := intermediate_value_Icc' zero_le_one hg_cont h0mem
      have hm_ne0 : m ≠ 0 := by intro h; subst h; rw [hg0] at hgm; norm_num at hgm
      exact ⟨m, lt_of_le_of_ne hm0 hm_ne0.symm, sub_eq_zero.mp hgm⟩
  obtain ⟨m, hm_pos, hfix⟩ := hex
  refine ⟨m, ⟨hm_pos, hfix⟩, fun m' ⟨hm'_pos, hfix'⟩ ↦ ?_⟩
  exact hg_anti.injOn hm'_pos.le hm_pos.le (by simp [g, hfix, hfix'])

private noncomputable def lemniInvOmega (N : ℕ) : ℝ :=
  (existsUnique_lemniEnv_fixedPoint N).choose

private theorem lemniInvOmega_pos (N : ℕ) : 0 < lemniInvOmega N :=
  (existsUnique_lemniEnv_fixedPoint N).choose_spec.1.1

private theorem lemniEnv_lemniInvOmega (N : ℕ) :
    lemniEnv (lemniInvOmega N) N = lemniInvOmega N :=
  (existsUnique_lemniEnv_fixedPoint N).choose_spec.1.2

private theorem lemniInvOmega_le_one (N : ℕ) : lemniInvOmega N ≤ 1 := by
  rw [← lemniEnv_lemniInvOmega N]
  exact (lemniEnv_mem_Icc (lemniInvOmega_pos N).le N).2

private theorem lemniEnv_succ_eq_zero_iff {N : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    lemniEnv m (N + 1) = 0 ↔ lemniInvOmega N ≤ m := by
  rw [lemniEnv_succ, lemniPsiEnv_eq_zero_iff hm]
  let g : ℝ → ℝ := fun x ↦ lemniEnv x N - x
  have hg_anti : StrictAntiOn g (Ici 0) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    linarith [lemniEnv_antitone_param N hx₁ hx₂ hlt.le]
  have hg0 : g (lemniInvOmega N) = 0 := sub_eq_zero.mpr (lemniEnv_lemniInvOmega N)
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    linarith [hg_anti hm (lemniInvOmega_pos N).le (lt_of_not_ge hlt)]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact (lemniEnv_lemniInvOmega N).le
    · linarith [hg_anti (lemniInvOmega_pos N).le hm hlt]

/-- Lemniscate parameter `Ω_N > 0` solving the scalar Lemniscate recursion (`Ω_0 = 1`). -/
noncomputable def lemniOmega (N : ℕ) : ℝ := 1 / (existsUnique_lemniEnv_fixedPoint N).choose

theorem lemniOmega_def (N : ℕ) :
    lemniOmega N = 1 / (existsUnique_lemniEnv_fixedPoint N).choose := by rfl

theorem lemniOmega_pos (N : ℕ) : 0 < lemniOmega N := one_div_pos.mpr (lemniInvOmega_pos N)

theorem inv_lemniOmega_eq_lemniEnv (N : ℕ) :
    lemniEnv (1 / lemniOmega N) N = 1 / lemniOmega N := by
  have h : 1 / lemniOmega N = lemniInvOmega N := one_div_one_div _
  rw [h, lemniEnv_lemniInvOmega]

theorem one_le_lemniOmega (N : ℕ) : 1 ≤ lemniOmega N :=
  one_le_one_div (lemniInvOmega_pos N) (lemniInvOmega_le_one N)

@[simp]
theorem lemniOmega_zero : lemniOmega 0 = 1 := by
  have h1 : lemniInvOmega 0 = 1 :=
    ((existsUnique_lemniEnv_fixedPoint 0).choose_spec.2 1 ⟨zero_lt_one, rfl⟩).symm
  change 1 / lemniInvOmega 0 = 1
  rw [h1, div_one]

/-- Lemniscate scalar sequence `1 = ρ_0 > ρ_1 > ⋯ > ρ_N > ρ_{N+1} = 0` on `Fin (N + 2)`. -/
noncomputable def lemniRho (N : ℕ) (i : Fin (N + 2)) : ℝ := lemniEnv (1 / lemniOmega N) i.1

theorem lemniRho_def (N : ℕ) (i : Fin (N + 2)) :
    lemniRho N i = lemniEnv (1 / lemniOmega N) i.1 := by rfl

@[simp] theorem lemniRho_zero (N : ℕ) : lemniRho N 0 = 1 := by rfl

@[simp]
theorem lemniRho_last (N : ℕ) : lemniRho N (Fin.last (N + 1)) = 0 := by
  change lemniEnv (1 / lemniOmega N) (N + 1) = 0
  have h : 1 / lemniOmega N = lemniInvOmega N := one_div_one_div _
  rw [h]
  exact (lemniEnv_succ_eq_zero_iff (lemniInvOmega_pos N).le).mpr le_rfl

theorem lemniRho_castSucc_last (N : ℕ) :
    lemniRho N (Fin.last N).castSucc = 1 / lemniOmega N :=
  inv_lemniOmega_eq_lemniEnv N

theorem lemniRho_mem_Icc (N : ℕ) (i : Fin (N + 2)) : lemniRho N i ∈ Icc 0 1 :=
  lemniEnv_mem_Icc (one_div_nonneg.mpr (lemniOmega_pos N).le) i.1

theorem lemniRho_antitone (N : ℕ) : Antitone (lemniRho N) :=
  fun _ _ hij ↦ lemniEnv_antitone_step (one_div_nonneg.mpr (lemniOmega_pos N).le) hij

theorem lemniRho_castSucc_pos (N : ℕ) (i : Fin (N + 1)) : 0 < lemniRho N i.castSucc :=
  lt_of_lt_of_le (one_div_pos.mpr (lemniOmega_pos N))
    (lemniRho_castSucc_last N ▸ lemniRho_antitone N (Fin.castSucc_le_castSucc_iff.mpr i.le_last))

/-- `lemniRho N` is strictly decreasing: `1 = ρ_0 > ρ_1 > ⋯ > ρ_N > ρ_{N+1} = 0`. -/
theorem lemniRho_strictAnti (N : ℕ) : StrictAnti (lemniRho N) :=
  Fin.strictAnti_iff_succ_lt.mpr fun i ↦
    lemniEnv_strict_step (one_div_pos.mpr (lemniOmega_pos N)) (lemniRho_castSucc_pos N i)

theorem lemniRho_succ_lt_one (N : ℕ) (i : Fin (N + 1)) : lemniRho N i.succ < 1 :=
  lemniRho_zero N ▸ lemniRho_strictAnti N (Fin.succ_pos i)

/-- Every local step of `lemniRho N` has step ratio equal to `1 / lemniOmega N`. -/
theorem lemniPsi_lemniRho (N : ℕ) (i : Fin (N + 1)) :
    lemniPsi (lemniRho N i.castSucc) (lemniRho N i.succ) = 1 / lemniOmega N := by
  by_cases hi : i = Fin.last N
  · subst hi
    change lemniPsi (lemniRho N (Fin.last N).castSucc) (lemniRho N (Fin.last (N + 1))) =
      1 / lemniOmega N
    rw [lemniRho_last, lemniPsi_zero_right, lemniRho_castSucc_last]
  · have hilt : i.succ ≤ (Fin.last N).castSucc := lt_of_le_of_ne (Fin.le_last i) hi
    have hsucc_pos : 0 < lemniRho N i.succ :=
      lt_of_lt_of_le (one_div_pos.mpr (lemniOmega_pos N))
        (lemniRho_castSucc_last N ▸ lemniRho_antitone N hilt)
    have hm : 0 ≤ 1 / lemniOmega N := (one_div_pos.mpr (lemniOmega_pos N)).le
    have ha := lemniRho_mem_Icc N i.castSucc
    have hsucc_eq : lemniRho N i.succ = lemniPsiEnv (1 / lemniOmega N) (lemniRho N i.castSucc) :=
      rfl
    rw [hsucc_eq]
    exact lemniPsi_lemniPsiEnv_eq hm ((lemniPsiEnv_pos_iff hm).mp (hsucc_eq ▸ hsucc_pos)) ha.2

/-- Exact Lemniscate rate recursion (`eq:lemni-rate-recursion`):
`Ω_N * (ρ_i - ρ_{i+1}) ^ 2 = ρ_i * (1 - ρ_{i+1} ^ 2)` for all `i : Fin (N + 1)`. -/
theorem lemniRho_rate_recursion (N : ℕ) (i : Fin (N + 1)) :
    lemniOmega N * (lemniRho N i.castSucc - lemniRho N i.succ) ^ 2 =
      lemniRho N i.castSucc * (1 - lemniRho N i.succ ^ 2) := by
  have hpsi := (lemniPsi_eq_iff (lemniRho_mem_Icc N i.succ).1
    (lemniRho_strictAnti N i.castSucc_lt_succ) (lemniRho_mem_Icc N i.castSucc).2).mp
    (lemniPsi_lemniRho N i)
  have hΩ : lemniOmega N ≠ 0 := (lemniOmega_pos N).ne'
  calc
    lemniOmega N * (lemniRho N i.castSucc - lemniRho N i.succ) ^ 2 =
        lemniOmega N * (1 / lemniOmega N * lemniRho N i.castSucc *
          (1 - lemniRho N i.succ ^ 2)) := by rw [hpsi]
    _ = lemniRho N i.castSucc * (1 - lemniRho N i.succ ^ 2) := by field_simp

/-- Uniqueness of `(Ω, ρ)` solving the Lemniscate recursion (`eq:lemni-rate-recursion`) with
`0 < Ω`, `ρ 0 = 1`, `ρ (Fin.last (N + 1)) = 0`, and `StrictAnti ρ`. -/
theorem eq_lemniOmega_and_lemniRho_of_recursion {N : ℕ} {Ω : ℝ} {ρ : Fin (N + 2) → ℝ}
    (hΩ : 0 < Ω) (h0 : ρ 0 = 1) (hlast : ρ (Fin.last (N + 1)) = 0) (hanti : StrictAnti ρ)
    (hrec : ∀ i : Fin (N + 1),
      Ω * (ρ i.castSucc - ρ i.succ) ^ 2 = ρ i.castSucc * (1 - ρ i.succ ^ 2)) :
    Ω = lemniOmega N ∧ ρ = lemniRho N := by
  set m := 1 / Ω
  have hm : 0 < m := one_div_pos.mpr hΩ
  have hIcc : ∀ j : Fin (N + 2), ρ j ∈ Icc 0 1 := fun j ↦
    ⟨hlast ▸ hanti.antitone (Fin.le_last j), h0 ▸ hanti.antitone (Fin.zero_le j)⟩
  have hpsi : ∀ i : Fin (N + 1), lemniPsi (ρ i.castSucc) (ρ i.succ) = m := fun i ↦ by
    rw [lemniPsi_eq_iff (hIcc i.succ).1 (hanti i.castSucc_lt_succ) (hIcc i.castSucc).2]
    have hΩne : Ω ≠ 0 := hΩ.ne'
    calc
      (ρ i.castSucc - ρ i.succ) ^ 2 = (1 / Ω) * (Ω * (ρ i.castSucc - ρ i.succ) ^ 2) := by
        field_simp
      _ = m * ρ i.castSucc * (1 - ρ i.succ ^ 2) := by rw [hrec i]; ring
  have henv : ∀ k : ℕ, (hk : k ≤ N) →
      ρ ⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩ = lemniEnv m k := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      let idx : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
      have hprev : ρ idx.castSucc = lemniEnv m k := ih hk_le
      have hsucc_pos : 0 < ρ idx.succ :=
        hlast ▸ hanti (by simp [Fin.lt_def, idx]; omega : idx.succ < Fin.last (N + 1))
      have hpsi_k : lemniPsi (ρ idx.castSucc) (ρ idx.succ) = m := hpsi idx
      have hle_env : lemniPsiEnv m (ρ idx.castSucc) ≤ ρ idx.succ :=
        (lemniPsi_le_iff_lemniPsiEnv_le hm (hIcc idx.succ).1
          (hanti idx.castSucc_lt_succ).le (hIcc idx.castSucc).2).mp hpsi_k.le
      have hlt_m : m < ρ idx.castSucc := by
        by_contra hge
        have hzero := lemniPsi_strictAnti_right le_rfl hsucc_pos
          (hanti idx.castSucc_lt_succ).le (hIcc idx.castSucc).2
        rw [lemniPsi_zero_right] at hzero
        linarith [le_of_not_gt hge]
      have hpsi_env := lemniPsi_lemniPsiEnv_eq hm.le hlt_m (hIcc idx.castSucc).2
      have heq_succ : ρ idx.succ = lemniPsiEnv m (ρ idx.castSucc) := by
        rcases eq_or_lt_of_le hle_env with h_eq | h_lt
        · exact h_eq.symm
        · linarith [lemniPsi_strictAnti_right
            (lemniPsiEnv_nonneg hm.le (hIcc idx.castSucc).1)
            h_lt (hanti idx.castSucc_lt_succ).le (hIcc idx.castSucc).2]
      change ρ idx.succ = lemniPsiEnv m (lemniEnv m k)
      rw [← hprev, heq_succ]
  have hN_eq : ρ (Fin.last N).castSucc = lemniEnv m N := henv N le_rfl
  have hlast_step : lemniPsi (ρ (Fin.last N).castSucc) 0 = m := by
    have hsucc : (Fin.last N).succ = Fin.last (N + 1) := rfl
    simpa [hsucc, hlast] using hpsi (Fin.last N)
  rw [lemniPsi_zero_right] at hlast_step
  have hm_eq : m = lemniInvOmega N :=
    (existsUnique_lemniEnv_fixedPoint N).choose_spec.2 m ⟨hm, hN_eq.symm.trans hlast_step⟩
  have hinv_eq : 1 / Ω = 1 / lemniOmega N := hm_eq.trans (one_div_one_div _).symm
  have hΩ_eq : Ω = lemniOmega N := by
    rw [one_div, one_div] at hinv_eq
    exact inv_inj.mp hinv_eq
  refine ⟨hΩ_eq, funext fun j ↦ ?_⟩
  rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hjlt
  · rw [hlast, lemniRho_last]
  · calc
      ρ j = lemniEnv m j.1 := henv j.1 (Nat.le_of_lt_succ (Fin.lt_def.mp hjlt))
      _ = lemniRho N j := by change lemniEnv (1 / Ω) j.1 = _; rw [lemniRho_def, hΩ_eq]

/-- Möbius reversal symmetry: `ρ_j = (1 - ρ_{N + 1 - j}) / (1 + ρ_{N + 1 - j})` for every
`j : Fin (N + 2)`. -/
theorem lemniRho_mobius_rev (N : ℕ) (j : Fin (N + 2)) :
    lemniRho N j = (1 - lemniRho N j.rev) / (1 + lemniRho N j.rev) := by
  let τ : Fin (N + 2) → ℝ := fun k ↦ (1 - lemniRho N k.rev) / (1 + lemniRho N k.rev)
  have hτ0 : τ 0 = 1 := by simp [τ]
  have hτlast : τ (Fin.last (N + 1)) = 0 := by simp [τ]
  have hτanti : StrictAnti τ := fun a b hab ↦ by
    have hρ : lemniRho N a.rev < lemniRho N b.rev := lemniRho_strictAnti N (Fin.rev_lt_rev.mpr hab)
    have ha0 : 0 ≤ lemniRho N a.rev := (lemniRho_mem_Icc N a.rev).1
    have hb0 : 0 ≤ lemniRho N b.rev := (lemniRho_mem_Icc N b.rev).1
    change (1 - lemniRho N b.rev) / (1 + lemniRho N b.rev) <
      (1 - lemniRho N a.rev) / (1 + lemniRho N a.rev)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hτrec : ∀ i : Fin (N + 1),
      lemniOmega N * (τ i.castSucc - τ i.succ) ^ 2 = τ i.castSucc * (1 - τ i.succ ^ 2) := by
    intro i
    let k : Fin (N + 1) := i.rev
    have hcs : i.castSucc.rev = k.succ := by ext; simp [k, Fin.val_rev]; omega
    have hsu : i.succ.rev = k.castSucc := by ext; simp [k, Fin.val_rev]
    have hpsi : lemniPsi (τ i.castSucc) (τ i.succ) = 1 / lemniOmega N := by
      change lemniPsi ((1 - lemniRho N i.castSucc.rev) / (1 + lemniRho N i.castSucc.rev))
          ((1 - lemniRho N i.succ.rev) / (1 + lemniRho N i.succ.rev)) = 1 / lemniOmega N
      rw [hcs, hsu, lemniPsi_mobius (lemniRho_mem_Icc N k.succ).1
        (lemniRho_strictAnti N k.castSucc_lt_succ).le (lemniRho_mem_Icc N k.castSucc).2,
        lemniPsi_lemniRho]
    have heq := (lemniPsi_eq_iff (hτlast ▸ hτanti.antitone (Fin.le_last i.succ))
      (hτanti i.castSucc_lt_succ) (hτ0 ▸ hτanti.antitone (Fin.zero_le i.castSucc))).mp hpsi
    have hΩ : lemniOmega N ≠ 0 := (lemniOmega_pos N).ne'
    calc
      lemniOmega N * (τ i.castSucc - τ i.succ) ^ 2 =
          lemniOmega N * (1 / lemniOmega N * τ i.castSucc * (1 - τ i.succ ^ 2)) := by rw [heq]
      _ = τ i.castSucc * (1 - τ i.succ ^ 2) := by field_simp
  exact (congrFun (eq_lemniOmega_and_lemniRho_of_recursion
    (lemniOmega_pos N) hτ0 hτlast hτanti hτrec).2 j).symm

/-- Lemniscate auxiliary sequence `φ_i = (1 + ρ_i ^ 2) / (2 * ρ_i)` for `i : Fin (N + 1)`. -/
noncomputable def lemniPhi (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (1 + lemniRho N i.castSucc ^ 2) / (2 * lemniRho N i.castSucc)

theorem lemniPhi_def (N : ℕ) (i : Fin (N + 1)) :
    lemniPhi N i = (1 + lemniRho N i.castSucc ^ 2) / (2 * lemniRho N i.castSucc) := by rfl

@[simp] theorem lemniPhi_zero (N : ℕ) : lemniPhi N 0 = 1 := by simp [lemniPhi]

theorem one_le_lemniPhi (N : ℕ) (i : Fin (N + 1)) : 1 ≤ lemniPhi N i := by
  rw [lemniPhi_def, le_div_iff₀ (mul_pos two_pos (lemniRho_castSucc_pos N i))]
  nlinarith [sq_nonneg (1 - lemniRho N i.castSucc)]

theorem lemniPhi_pos (N : ℕ) (i : Fin (N + 1)) : 0 < lemniPhi N i :=
  lt_of_lt_of_le zero_lt_one (one_le_lemniPhi N i)

/-- `lemniPhi N` is strictly increasing on `Fin (N + 1)`. -/
theorem lemniPhi_strictMono (N : ℕ) : StrictMono (lemniPhi N) := fun i j hij ↦ by
  rw [lemniPhi_def, lemniPhi_def]
  set r₁ := lemniRho N i.castSucc
  set r₂ := lemniRho N j.castSucc
  have hr₂_pos : 0 < r₂ := lemniRho_castSucc_pos N j
  have hr₁_pos : 0 < r₁ := lemniRho_castSucc_pos N i
  have hr₂_lt_r₁ : r₂ < r₁ := lemniRho_strictAnti N (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have hr₁_le_one : r₁ ≤ 1 := (lemniRho_mem_Icc N i.castSucc).2
  rw [div_lt_div_iff₀ (mul_pos two_pos hr₁_pos) (mul_pos two_pos hr₂_pos)]
  have hid : (1 + r₂ ^ 2) * (2 * r₁) - (1 + r₁ ^ 2) * (2 * r₂) =
      2 * (r₁ - r₂) * (1 - r₁ * r₂) := by ring
  have hpos : 0 < 2 * (r₁ - r₂) * (1 - r₁ * r₂) :=
    mul_pos (mul_pos two_pos (sub_pos.mpr hr₂_lt_r₁)) (by nlinarith)
  linarith

theorem lemniPhi_mono (N : ℕ) : Monotone (lemniPhi N) := (lemniPhi_strictMono N).monotone

/-- Reversed-index identity `φ_{N - i} = (1 + ρ_{i+1} ^ 2) / (1 - ρ_{i+1} ^ 2)` via Möbius
symmetry. -/
theorem lemniPhi_rev_eq (N : ℕ) (i : Fin (N + 1)) :
    lemniPhi N i.rev = (1 + lemniRho N i.succ ^ 2) / (1 - lemniRho N i.succ ^ 2) := by
  rw [lemniPhi_def]
  have hrev : i.rev.castSucc = i.succ.rev := by ext; simp [Fin.val_rev]
  have hmob := lemniRho_mobius_rev N i.succ.rev
  rw [Fin.rev_rev] at hmob
  rw [hrev, hmob]
  set r := lemniRho N i.succ
  have hr0 : 0 ≤ r := (lemniRho_mem_Icc N i.succ).1
  have hr1 : r < 1 := lemniRho_succ_lt_one N i
  have h1pr : 1 + r ≠ 0 := by linarith
  have h1mr : 1 - r ≠ 0 := by linarith
  have h1mr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Lemniscate worst-case convergence rate `r_Lemni = 1 / Ω_N ^ 2`. -/
noncomputable def lemniRate (N : ℕ) : ℝ := 1 / lemniOmega N ^ 2

theorem lemniRate_def (N : ℕ) : lemniRate N = 1 / lemniOmega N ^ 2 := by rfl

theorem lemniRate_pos (N : ℕ) : 0 < lemniRate N :=
  one_div_pos.mpr (sq_pos_of_pos (lemniOmega_pos N))

@[simp] theorem lemniRate_zero : lemniRate 0 = 1 := by simp [lemniRate]

/-- Unit lower triangular Lemniscate acceleration step matrix `W_Lemni` (`eq:lemni-W`). -/
noncomputable def lemniMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun n i ↦
    if h : i < n then
      1 + lemniOmega N *
        (lemniPhi N ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.2⟩ - lemniPhi N i) *
        (lemniPhi N i.rev - lemniPhi N n.rev)
    else if n = i then 1
    else 0

theorem lemniMatrix_def (N : ℕ) :
    lemniMatrix N = Matrix.of fun n i ↦
      if h : i < n then
        1 + lemniOmega N *
          (lemniPhi N ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.2⟩ - lemniPhi N i) *
          (lemniPhi N i.rev - lemniPhi N n.rev)
      else if n = i then 1
      else 0 := by rfl

@[simp]
theorem lemniMatrix_diag (N : ℕ) (n : Fin (N + 1)) : lemniMatrix N n n = 1 := by
  simp [lemniMatrix]

theorem lemniMatrix_apply_of_lt {N : ℕ} {i n : Fin (N + 1)} (h : i < n) :
    lemniMatrix N n i =
      1 + lemniOmega N *
        (lemniPhi N ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.2⟩ - lemniPhi N i) *
        (lemniPhi N i.rev - lemniPhi N n.rev) := by
  simp [lemniMatrix, h]

@[simp]
theorem lemniMatrix_apply_of_gt {N : ℕ} {n i : Fin (N + 1)} (h : n < i) :
    lemniMatrix N n i = 0 := by
  simp [lemniMatrix, not_lt_of_gt h, ne_of_lt h]

/-- Consecutive-row difference identity for `lemniMatrix` (`subsec:discovering-lemni`). -/
theorem lemniMatrix_succ_sub_castSucc {N : ℕ} (k : Fin N) {i : Fin (N + 1)}
    (hi : i ≤ k.castSucc) :
    lemniMatrix N k.succ i - lemniMatrix N k.castSucc i =
      lemniOmega N *
        (lemniPhi N ⟨i.1 + 1, Nat.succ_lt_succ (lt_of_le_of_lt hi k.2)⟩ - lemniPhi N i) *
        (lemniPhi N k.castSucc.rev - lemniPhi N k.succ.rev) := by
  have hlt_succ : i < k.succ := lt_of_le_of_lt hi k.castSucc_lt_succ
  rcases eq_or_lt_of_le hi with rfl | hlt_cast
  · rw [lemniMatrix_apply_of_lt hlt_succ, lemniMatrix_diag]; ring
  · rw [lemniMatrix_apply_of_lt hlt_succ, lemniMatrix_apply_of_lt hlt_cast]; ring

theorem lemniMatrix_isLowerTriangular (N : ℕ) : (lemniMatrix N).IsLowerTriangular :=
  fun _ _ h ↦ lemniMatrix_apply_of_gt h

theorem lemniMatrix_isUnitLowerTriangular (N : ℕ) : (lemniMatrix N).IsUnitLowerTriangular :=
  ⟨lemniMatrix_isLowerTriangular N, lemniMatrix_diag N⟩

theorem lemniMatrix_mem_fixedStepMethods (N : ℕ) : lemniMatrix N ∈ fixedStepMethods N :=
  mem_fixedStepMethods_iff.mpr (lemniMatrix_isUnitLowerTriangular N)

end LemniscateParameters

/-! ### 3. Scalar Lemniscate path problem (`lem:lemni-scalar-prob`) and sequential stability -/

section ScalarPathProblem

/-- Feasible chain set `{ρ : Fin (N + 2) → ℝ | 1 = ρ_0 ≥ ρ_1 ≥ ⋯ ≥ ρ_{N+1} = 0}` of the scalar
Lemniscate problem (`eq:lemni-scalar-prob`). -/
def lemniChainSet (N : ℕ) : Set (Fin (N + 2) → ℝ) :=
  {ρ | ρ 0 = 1 ∧ ρ (Fin.last (N + 1)) = 0 ∧ Antitone ρ}

theorem lemniChainSet_def (N : ℕ) :
    lemniChainSet N = {ρ | ρ 0 = 1 ∧ ρ (Fin.last (N + 1)) = 0 ∧ Antitone ρ} := by rfl

@[simp]
theorem mem_lemniChainSet_iff {N : ℕ} {ρ : Fin (N + 2) → ℝ} :
    ρ ∈ lemniChainSet N ↔ ρ 0 = 1 ∧ ρ (Fin.last (N + 1)) = 0 ∧ Antitone ρ := by rfl

theorem mem_Icc_of_mem_lemniChainSet {N : ℕ} {ρ : Fin (N + 2) → ℝ}
    (hρ : ρ ∈ lemniChainSet N) (i : Fin (N + 2)) : ρ i ∈ Icc 0 1 :=
  ⟨hρ.2.1 ▸ hρ.2.2 (Fin.le_last i), hρ.1 ▸ hρ.2.2 (Fin.zero_le i)⟩

theorem isClosed_lemniChainSet (N : ℕ) : IsClosed (lemniChainSet N) := by
  have heq : lemniChainSet N =
      {ρ : Fin (N + 2) → ℝ | ρ 0 = 1} ∩
      {ρ : Fin (N + 2) → ℝ | ρ (Fin.last (N + 1)) = 0} ∩
      ⋂ (i : Fin (N + 2)) (j : Fin (N + 2)) (_ : i ≤ j), {ρ | ρ j ≤ ρ i} := by
    ext ρ
    simp only [mem_lemniChainSet_iff, mem_inter_iff, mem_ofPred, mem_iInter, Antitone]
    tauto
  rw [heq]
  refine ((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply _) continuous_const)).inter ?_
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply j) (continuous_apply i)

/-- `lemniChainSet N` is compact in `Fin (N + 2) → ℝ`. -/
theorem isCompact_lemniChainSet (N : ℕ) : IsCompact (lemniChainSet N) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_lemniChainSet N) fun _ hρ i _ ↦ mem_Icc_of_mem_lemniChainSet hρ i

/-- Minimax path objective `max_{0 ≤ i ≤ N} Ψ(ρ_i, ρ_{i+1})` of the scalar Lemniscate problem. -/
noncomputable def lemniChainObj {N : ℕ} (ρ : Fin (N + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ lemniPsi (ρ i.castSucc) (ρ i.succ)

theorem lemniChainObj_def {N : ℕ} (ρ : Fin (N + 2) → ℝ) :
    lemniChainObj ρ =
      Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin (N + 1) ↦ lemniPsi (ρ i.castSucc) (ρ i.succ) := by rfl

theorem le_lemniChainObj {N : ℕ} (ρ : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    lemniPsi (ρ i.castSucc) (ρ i.succ) ≤ lemniChainObj ρ :=
  Finset.le_sup' (fun j : Fin (N + 1) ↦ lemniPsi (ρ j.castSucc) (ρ j.succ)) (Finset.mem_univ i)

theorem lemniChainObj_le_iff {N : ℕ} {ρ : Fin (N + 2) → ℝ} {m : ℝ} :
    lemniChainObj ρ ≤ m ↔ ∀ i : Fin (N + 1), lemniPsi (ρ i.castSucc) (ρ i.succ) ≤ m := by
  rw [lemniChainObj_def, Finset.sup'_le_iff]; simp

theorem lemniChainObj_nonneg {N : ℕ} {ρ : Fin (N + 2) → ℝ} (hρ : ρ ∈ lemniChainSet N) :
    0 ≤ lemniChainObj ρ := by
  have h0 := mem_Icc_of_mem_lemniChainSet hρ (0 : Fin (N + 1)).castSucc
  have h1 := mem_Icc_of_mem_lemniChainSet hρ (0 : Fin (N + 1)).succ
  exact (lemniPsi_nonneg h0.1 h1.1 h1.2).trans (le_lemniChainObj ρ 0)

theorem lemniRho_mem_lemniChainSet (N : ℕ) : lemniRho N ∈ lemniChainSet N :=
  ⟨lemniRho_zero N, lemniRho_last N, lemniRho_antitone N⟩

@[simp]
theorem lemniChainObj_lemniRho (N : ℕ) : lemniChainObj (lemniRho N) = 1 / lemniOmega N := by
  rw [lemniChainObj_def]; simp [lemniPsi_lemniRho]

private theorem lemniEnv_le_of_lemniChainObj_le {N : ℕ} {ρ : Fin (N + 2) → ℝ}
    (hρ : ρ ∈ lemniChainSet N) {m : ℝ} (hm : 0 ≤ m) (hobj : lemniChainObj ρ ≤ m) :
    ∀ k : Fin (N + 2), lemniEnv m k.1 ≤ ρ k := by
  intro ⟨k, hk⟩
  induction k with
  | zero => change 1 ≤ ρ 0; rw [hρ.1]
  | succ k ih =>
    let idx : Fin (N + 1) := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hprev : lemniEnv m k ≤ ρ idx.castSucc := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
    have hstep : lemniPsi (ρ idx.castSucc) (ρ idx.succ) ≤ m :=
      (le_lemniChainObj ρ idx).trans hobj
    have ha := mem_Icc_of_mem_lemniChainSet hρ idx.castSucc
    have hb := mem_Icc_of_mem_lemniChainSet hρ idx.succ
    have hba : ρ idx.succ ≤ ρ idx.castSucc := hρ.2.2 idx.castSucc_lt_succ.le
    rcases eq_or_lt_of_le hm with rfl | hm_pos
    · have h0 : lemniPsi (ρ idx.castSucc) (ρ idx.succ) = 0 :=
        le_antisymm hstep (lemniPsi_nonneg ha.1 hb.1 hb.2)
      have heq := (lemniPsi_eq_zero_iff hb.1 hba ha.2).mp h0
      rw [lemniEnv_zero_param] at hprev ⊢
      exact hprev.trans heq.le
    · exact (lemniPsiEnv_mono_right hm (lemniEnv_mem_Icc hm k).1 hprev ha.2).trans
        ((lemniPsi_le_iff_lemniPsiEnv_le hm_pos hb.1 hba ha.2).mp hstep)

/-- Every feasible chain in `lemniChainSet N` has objective at least `1 / lemniOmega N`
(`lem:lemni-scalar-prob`). -/
theorem inv_lemniOmega_le_lemniChainObj {N : ℕ} {ρ : Fin (N + 2) → ℝ}
    (hρ : ρ ∈ lemniChainSet N) : 1 / lemniOmega N ≤ lemniChainObj ρ := by
  set m := lemniChainObj ρ
  have hm : 0 ≤ m := lemniChainObj_nonneg hρ
  have hlast_le : lemniEnv m (N + 1) ≤ ρ (Fin.last (N + 1)) :=
    lemniEnv_le_of_lemniChainObj_le hρ hm le_rfl (Fin.last (N + 1))
  rw [hρ.2.1] at hlast_le
  have hinv : lemniInvOmega N ≤ m := (lemniEnv_succ_eq_zero_iff hm).mp
    (le_antisymm hlast_le (lemniEnv_mem_Icc hm (N + 1)).1)
  change 1 / (1 / lemniInvOmega N) ≤ m
  rwa [one_div_one_div]

/-- Exact infimum of the scalar Lemniscate problem (`lem:lemni-scalar-prob`). -/
theorem sInf_image_lemniChainObj (N : ℕ) :
    sInf (lemniChainObj '' lemniChainSet N) = 1 / lemniOmega N := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨lemniRho N, lemniRho_mem_lemniChainSet N, lemniChainObj_lemniRho N⟩
    rintro _ ⟨ρ, hρ, rfl⟩; exact lemniChainObj_nonneg hρ
  · refine le_csInf ⟨1 / lemniOmega N, lemniRho N, lemniRho_mem_lemniChainSet N,
      lemniChainObj_lemniRho N⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩; exact inv_lemniOmega_le_lemniChainObj hρ

/-- Uniqueness of the optimizer in the scalar Lemniscate problem (`lem:lemni-scalar-prob`):
for `ρ ∈ lemniChainSet N`, `lemniChainObj ρ ≤ 1 / lemniOmega N ↔ ρ = lemniRho N`. -/
theorem lemniChainObj_le_inv_lemniOmega_iff {N : ℕ} {ρ : Fin (N + 2) → ℝ}
    (hρ : ρ ∈ lemniChainSet N) :
    lemniChainObj ρ ≤ 1 / lemniOmega N ↔ ρ = lemniRho N := by
  refine ⟨fun hle ↦ ?_, fun h ↦ by rw [h, lemniChainObj_lemniRho]⟩
  set m := 1 / lemniOmega N
  have hm : 0 < m := one_div_pos.mpr (lemniOmega_pos N)
  have hge : ∀ k : Fin (N + 2), lemniRho N k ≤ ρ k :=
    lemniEnv_le_of_lemniChainObj_le hρ hm.le hle
  by_contra hne
  have hex : ∃ k : Fin (N + 2), lemniRho N k < ρ k := by
    by_contra hall; push Not at hall
    exact hne (funext fun k ↦ le_antisymm (hall k) (hge k))
  obtain ⟨k₀, hk₀⟩ := hex
  have hk₀_ne_last : k₀ ≠ Fin.last (N + 1) := by
    intro h; subst h; rw [lemniRho_last, hρ.2.1] at hk₀; exact lt_irrefl 0 hk₀
  have hk₀_le : k₀.1 ≤ N :=
    Nat.le_of_lt_succ (Fin.lt_def.mp (lt_of_le_of_ne (Fin.le_last k₀) hk₀_ne_last))
  have hprop : ∀ d : ℕ, (hd : k₀.1 + d ≤ N) →
      lemniRho N ⟨k₀.1 + d, Nat.lt_succ_of_le (Nat.le_succ_of_le hd)⟩ <
        ρ ⟨k₀.1 + d, Nat.lt_succ_of_le (Nat.le_succ_of_le hd)⟩ := by
    intro d hd
    induction d with
    | zero => simpa using hk₀
    | succ d ih =>
      have hd_le : k₀.1 + d ≤ N := Nat.le_of_succ_le hd
      let idx : Fin (N + 1) := ⟨k₀.1 + d, Nat.lt_succ_of_le hd_le⟩
      have hlt_prev : lemniRho N idx.castSucc < ρ idx.castSucc := ih hd_le
      have ha := mem_Icc_of_mem_lemniChainSet hρ idx.castSucc
      have hb := mem_Icc_of_mem_lemniChainSet hρ idx.succ
      have hstep : lemniPsiEnv m (ρ idx.castSucc) ≤ ρ idx.succ :=
        (lemniPsi_le_iff_lemniPsiEnv_le hm hb.1 (hρ.2.2 idx.castSucc_lt_succ.le) ha.2).mp
          ((le_lemniChainObj ρ idx).trans hle)
      have hm_le : m ≤ lemniRho N idx.castSucc := by
        change 1 / lemniOmega N ≤ lemniRho N idx.castSucc
        rw [← lemniRho_castSucc_last N]
        exact lemniRho_antitone N (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last idx))
      have hpos_env : 0 < lemniPsiEnv m (ρ idx.castSucc) :=
        (lemniPsiEnv_pos_iff hm.le).mpr (lt_of_le_of_lt hm_le hlt_prev)
      exact lt_of_lt_of_le (lemniPsiEnv_strictMono_right hm hlt_prev ha.2 hpos_env) hstep
  have hN_lt : lemniRho N (Fin.last N).castSucc < ρ (Fin.last N).castSucc := by
    have h := hprop (N - k₀.1) (by omega)
    have hidx : (⟨k₀.1 + (N - k₀.1), by omega⟩ : Fin (N + 2)) = (Fin.last N).castSucc := by
      ext; simp; omega
    simpa [hidx] using h
  have hlt_m : m < ρ (Fin.last N).castSucc := by
    change 1 / lemniOmega N < ρ (Fin.last N).castSucc
    rwa [← lemniRho_castSucc_last N]
  have haN := mem_Icc_of_mem_lemniChainSet hρ (Fin.last N).castSucc
  have hbN := mem_Icc_of_mem_lemniChainSet hρ (Fin.last N).succ
  have hpos_last : 0 < lemniPsiEnv m (ρ (Fin.last N).castSucc) :=
    (lemniPsiEnv_pos_iff hm.le).mpr hlt_m
  have hle_last : lemniPsiEnv m (ρ (Fin.last N).castSucc) ≤ ρ (Fin.last N).succ :=
    (lemniPsi_le_iff_lemniPsiEnv_le hm hbN.1
      (hρ.2.2 (Fin.last N).castSucc_lt_succ.le) haN.2).mp
      ((le_lemniChainObj ρ (Fin.last N)).trans hle)
  have hsucc_last : (Fin.last N).succ = Fin.last (N + 1) := rfl
  rw [hsucc_last, hρ.2.1] at hle_last
  linarith

/-- Equality-case characterization of the optimizer in the scalar Lemniscate problem. -/
theorem lemniChainObj_eq_inv_lemniOmega_iff {N : ℕ} {ρ : Fin (N + 2) → ℝ}
    (hρ : ρ ∈ lemniChainSet N) :
    lemniChainObj ρ = 1 / lemniOmega N ↔ ρ = lemniRho N :=
  ⟨fun h ↦ (lemniChainObj_le_inv_lemniOmega_iff hρ).mp h.le,
    fun h ↦ h ▸ lemniChainObj_lemniRho N⟩

/-- Sequential stability of the scalar Lemniscate problem (`appendix/limiting_factors.tex`
Section D.3): any sequence of feasible chains whose objective converges to `1 / lemniOmega N`
converges coordinatewise to `lemniRho N`. -/
theorem tendsto_lemniRho_of_tendsto_lemniChainObj {N : ℕ} {ρSeq : ℕ → Fin (N + 2) → ℝ}
    (hmem : ∀ k, ρSeq k ∈ lemniChainSet N)
    (hobj : Tendsto (fun k ↦ lemniChainObj (ρSeq k)) atTop (𝓝 (1 / lemniOmega N))) :
    Tendsto ρSeq atTop (𝓝 (lemniRho N)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ρLim, hρLim_mem, ms, hms_mono, hlim⟩ :=
    (isCompact_lemniChainSet N).tendsto_subseq fun n ↦ hmem (ns n)
  have hobj_sub : Tendsto (fun n ↦ lemniChainObj (ρSeq (ns (ms n)))) atTop
      (𝓝 (1 / lemniOmega N)) := hobj.comp (hns.comp hms_mono.tendsto_atTop)
  have hpsi_le : ∀ i : Fin (N + 1),
      lemniPsi (ρLim i.castSucc) (ρLim i.succ) ≤ 1 / lemniOmega N := fun i ↦ by
    have hpoly_seq : ∀ n,
        (ρSeq (ns (ms n)) i.castSucc - ρSeq (ns (ms n)) i.succ) ^ 2 ≤
          lemniChainObj (ρSeq (ns (ms n))) * ρSeq (ns (ms n)) i.castSucc *
            (1 - ρSeq (ns (ms n)) i.succ ^ 2) := fun n ↦ by
      set k := ns (ms n)
      have hk := hmem k
      exact (lemniPsi_le_iff (mem_Icc_of_mem_lemniChainSet hk i.succ).1
        (hk.2.2 i.castSucc_lt_succ.le) (mem_Icc_of_mem_lemniChainSet hk i.castSucc).2
        (lemniChainObj_nonneg hk)).mp (le_lemniChainObj (ρSeq k) i)
    have h_a := (continuous_apply i.castSucc).continuousAt.tendsto.comp hlim
    have h_b := (continuous_apply i.succ).continuousAt.tendsto.comp hlim
    have hpoly_lim := le_of_tendsto_of_tendsto ((h_a.sub h_b).pow 2)
      ((hobj_sub.mul h_a).mul (tendsto_const_nhds.sub (h_b.pow 2)))
      (Eventually.of_forall hpoly_seq)
    exact (lemniPsi_le_iff (mem_Icc_of_mem_lemniChainSet hρLim_mem i.succ).1
      (hρLim_mem.2.2 i.castSucc_lt_succ.le)
      (mem_Icc_of_mem_lemniChainSet hρLim_mem i.castSucc).2
      (one_div_pos.mpr (lemniOmega_pos N)).le).mpr hpoly_lim
  have heq : ρLim = lemniRho N :=
    (lemniChainObj_le_inv_lemniOmega_iff hρLim_mem).mp (lemniChainObj_le_iff.mpr hpsi_le)
  exact ⟨ms, heq ▸ hlim⟩

end ScalarPathProblem

/-! ### 4. Quadratic scaling of `lemniOmega` and `Θ(1 / N ^ 4)` asymptotics of `lemniRate` -/

section Asymptotics

/-- Quadratic upper bound `lemniOmega N ≤ 2 * (N + 1) ^ 2` for all `N : ℕ`. -/
theorem lemniOmega_le_two_mul_succ_sq (N : ℕ) :
    lemniOmega N ≤ 2 * (N + 1 : ℝ) ^ 2 := by
  let c : Fin (N + 2) → ℝ := fun j ↦ (1 - lemniRho N j ^ 2) / (1 + lemniRho N j ^ 2)
  let s : Fin (N + 2) → ℝ := fun j ↦ 2 * lemniRho N j / (1 + lemniRho N j ^ 2)
  have hstep : ∀ i : Fin (N + 1), lemniOmega N * (c i.succ - c i.castSucc) ^ 2 ≤ 2 := fun i ↦ by
    set x := lemniRho N i.castSucc
    set y := lemniRho N i.succ
    have hx0 : 0 ≤ x := (lemniRho_mem_Icc N i.castSucc).1
    have hy0 : 0 ≤ y := (lemniRho_mem_Icc N i.succ).1
    have hy1 : y ≤ 1 := (lemniRho_mem_Icc N i.succ).2
    have hx_den : 0 < 1 + x ^ 2 := by positivity
    have hy_den : 0 < 1 + y ^ 2 := by positivity
    have hid1 : (c i.succ - c i.castSucc) ^ 2 + (s i.castSucc - s i.succ) ^ 2 =
        4 * (x - y) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2)) := by
      change ((1 - y ^ 2) / (1 + y ^ 2) - (1 - x ^ 2) / (1 + x ^ 2)) ^ 2 +
          (2 * x / (1 + x ^ 2) - 2 * y / (1 + y ^ 2)) ^ 2 =
        4 * (x - y) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2))
      field_simp; ring
    have hid2 : lemniOmega N * ((c i.succ - c i.castSucc) ^ 2 +
          (s i.castSucc - s i.succ) ^ 2) = 2 * c i.succ * s i.castSucc := by
      rw [hid1]
      change lemniOmega N * (4 * (x - y) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2))) =
        2 * ((1 - y ^ 2) / (1 + y ^ 2)) * (2 * x / (1 + x ^ 2))
      have hmul : lemniOmega N * (4 * (x - y) ^ 2) = 4 * (x * (1 - y ^ 2)) := by
        linarith [lemniRho_rate_recursion N i]
      field_simp; linarith
    have hc_le : c i.succ ≤ 1 := (div_le_one hy_den).mpr (by nlinarith)
    have hc_nonneg : 0 ≤ c i.succ := div_nonneg (by nlinarith) hy_den.le
    have hs_le : s i.castSucc ≤ 1 := (div_le_one hx_den).mpr (by nlinarith [sq_nonneg (1 - x)])
    have hs_nonneg : 0 ≤ s i.castSucc := div_nonneg (by linarith) hx_den.le
    have hΩ : 0 ≤ lemniOmega N := (lemniOmega_pos N).le
    have hnonneg_s : 0 ≤ lemniOmega N * (s i.castSucc - s i.succ) ^ 2 := by positivity
    nlinarith
  have htele : ∑ i : Fin (N + 1), (c i.succ - c i.castSucc) = 1 := by
    have hsum : ∀ m : ℕ, ∀ f : Fin (m + 1) → ℝ,
        ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
      intro m; induction m with
      | zero => intro f; simp
      | succ m ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (fun j ↦ f j.castSucc)
        change (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
          f (Fin.last m).castSucc - f 0 at hprev
        rw [hprev]
        change (f (Fin.last m).castSucc - f 0) + (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) =
          f (Fin.last (m + 1)) - f 0
        ring
    rw [hsum (N + 1) c]; simp [c]
  have hcs : (∑ i ∈ (Finset.univ : Finset (Fin (N + 1))), (c i.succ - c i.castSucc)) ^ 2 ≤
      (Finset.univ : Finset (Fin (N + 1))).card *
        ∑ i ∈ (Finset.univ : Finset (Fin (N + 1))), (c i.succ - c i.castSucc) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [htele, one_pow, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hcs
  calc
    lemniOmega N = lemniOmega N * 1 := (mul_one _).symm
    _ ≤ lemniOmega N * ((N + 1 : ℝ) * ∑ i : Fin (N + 1), (c i.succ - c i.castSucc) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (lemniOmega_pos N).le
    _ = (N + 1 : ℝ) * ∑ i : Fin (N + 1), lemniOmega N * (c i.succ - c i.castSucc) ^ 2 := by
      rw [← mul_left_comm, Finset.mul_sum]
    _ ≤ (N + 1 : ℝ) * ∑ _ : Fin (N + 1), (2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hstep i) (by positivity)
    _ = 2 * (N + 1 : ℝ) ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]; ring

/-- For `1 ≤ N`, `lemniOmega N ≤ 8 * N ^ 2`. -/
theorem lemniOmega_upper_bound {N : ℕ} (hN : 1 ≤ N) : lemniOmega N ≤ 8 * (N : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  nlinarith [lemniOmega_le_two_mul_succ_sq N]

/-- Quadratic lower bound `(1 / 12) * N ^ 2 ≤ lemniOmega N` for all `1 ≤ N`, proved by evaluating
the scalar Lemniscate objective on a Möbius-symmetric quadratic test chain. -/
theorem lemniOmega_lower_bound {N : ℕ} (hN : 1 ≤ N) :
    (1 / 12 : ℝ) * (N : ℝ) ^ 2 ≤ lemniOmega N := by
  let K : ℕ := (N + 1) / 2
  have hK1 : 1 ≤ K := by omega
  have h2K : N ≤ 2 * K := by omega
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  set α : ℝ := Real.sqrt 2 - 1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα_pos : 0 < α := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hα_lt_half : α < 1 / 2 := by
    have : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hα_mob : (1 - α) / (1 + α) = α := by
    rw [div_eq_iff (by linarith : 1 + α ≠ 0)]; nlinarith [hsq2]
  let t : ℕ → ℝ := fun k ↦ α * ((k : ℝ) / (K : ℝ)) ^ 2
  have ht0 : t 0 = 0 := by simp [t]
  have htK : t K = α := by simp [t, hK_pos.ne']
  have ht_nonneg : ∀ k, 0 ≤ t k := fun _ ↦ by positivity
  have ht_mono : ∀ {a b : ℕ}, a ≤ b → t a ≤ t b := fun {a b} hab ↦
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg a) hK_pos.le)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hK_pos.le) 2) hα_pos.le
  have ht_step : ∀ {k : ℕ}, k < K → lemniPsi (t (k + 1)) (t k) ≤ 3 / (K : ℝ) ^ 2 := fun {k} hk ↦ by
    have htk_le_α : t k ≤ α := htK ▸ ht_mono (Nat.le_of_lt hk)
    have htk_sq : 3 / 4 ≤ 1 - t k ^ 2 := by nlinarith [ht_nonneg k]
    have htk1_pos : 0 < t (k + 1) := by dsimp [t]; positivity
    have hdiff : t (k + 1) - t k ≤ 2 * α * (k + 1 : ℝ) / (K : ℝ) ^ 2 := by
      have heq : t (k + 1) - t k = α * (2 * (k : ℝ) + 1) / (K : ℝ) ^ 2 := by
        dsimp [t]; push_cast; field_simp; ring
      rw [heq, div_le_div_iff_of_pos_right (sq_pos_of_pos hK_pos)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiff_nonneg : 0 ≤ t (k + 1) - t k := sub_nonneg.mpr (ht_mono (Nat.le_succ k))
    have hnum : (t (k + 1) - t k) ^ 2 ≤ 4 * α ^ 2 * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 4 :=
      (pow_le_pow_left₀ hdiff_nonneg hdiff 2).trans_eq (by ring)
    have hden_ge : (3 / 4) * α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 2 ≤ t (k + 1) * (1 - t k ^ 2) := by
      have ht_eq : t (k + 1) = α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 2 := by dsimp [t]; push_cast; ring
      rw [ht_eq]
      calc
        (3 / 4) * α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 2 =
            (α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 2) * (3 / 4) := by ring
        _ ≤ (α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 2) * (1 - t k ^ 2) :=
          mul_le_mul_of_nonneg_left htk_sq (by positivity)
    rw [lemniPsi_def, div_le_iff₀ (mul_pos htk1_pos (by linarith))]
    have hgoal : 4 * α ^ 2 * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 4 ≤
        (3 / (K : ℝ) ^ 2) * ((3 / 4) * α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 2) := by
      have hfac1 : 4 * α ^ 2 * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 4 =
          (4 * α) * (α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 4) := by ring
      have hfac2 : (3 / (K : ℝ) ^ 2) * ((3 / 4) * α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 2) =
          (9 / 4) * (α * (k + 1 : ℝ) ^ 2 / (K : ℝ) ^ 4) := by ring
      rw [hfac1, hfac2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hnum.trans (hgoal.trans (mul_le_mul_of_nonneg_left hden_ge (by positivity)))
  let τ : Fin (N + 2) → ℝ := fun i ↦
    if i.1 ≤ K then (1 - t i.1) / (1 + t i.1) else t (N + 1 - i.1)
  have hτ0 : τ 0 = 1 := by simp [τ, ht0]
  have hτlast : τ (Fin.last (N + 1)) = 0 := by simp [τ, show ¬ (N + 1 ≤ K) by omega, ht0]
  have hτ_step : ∀ i : Fin (N + 1),
      τ i.succ ≤ τ i.castSucc ∧ lemniPsi (τ i.castSucc) (τ i.succ) ≤ 3 / (K : ℝ) ^ 2 := fun i ↦ by
    by_cases h1 : i.1 + 1 ≤ K
    · have h0 : i.1 ≤ K := Nat.le_of_succ_le h1
      have hcs : τ i.castSucc = (1 - t i.1) / (1 + t i.1) := by simp [τ, h0]
      have hsu : τ i.succ = (1 - t (i.1 + 1)) / (1 + t (i.1 + 1)) := by simp [τ, h1]
      rw [hcs, hsu]
      have htab : t i.1 ≤ t (i.1 + 1) := ht_mono (Nat.le_succ i.1)
      have hmob_le : (1 - t (i.1 + 1)) / (1 + t (i.1 + 1)) ≤ (1 - t i.1) / (1 + t i.1) := by
        rw [div_le_div_iff₀ (by linarith [ht_nonneg (i.1 + 1)]) (by linarith [ht_nonneg i.1])]
        nlinarith
      exact ⟨hmob_le, (lemniPsi_mobius (ht_nonneg i.1) htab
        ((htK ▸ ht_mono h1).trans (by linarith))).trans_le (ht_step h1)⟩
    · by_cases h0 : i.1 ≤ K
      · have hiK : i.1 = K := by omega
        have hcs : τ i.castSucc = α := by simp [τ, hiK, htK, hα_mob]
        have hsu : τ i.succ = t (N - K) := by
          simp [τ, h1, show N + 1 - (i.1 + 1) = N - K by omega]
        rw [hcs, hsu]
        have hNK_le : N - K ≤ K := by omega
        rcases eq_or_lt_of_le hNK_le with hNK_eq | hNK_lt
        · rw [hNK_eq, htK]; exact ⟨le_rfl, by rw [lemniPsi_self]; positivity⟩
        · have hα_eq : α = t (N - K + 1) := by rw [show N - K + 1 = K by omega, htK]
          refine ⟨htK ▸ ht_mono hNK_le, ?_⟩
          rw [hα_eq]; exact ht_step hNK_lt
      · let k := N - i.1
        have hk_lt : k < K := by omega
        have hcs : τ i.castSucc = t (k + 1) := by simp [τ, h0, show N + 1 - i.1 = k + 1 by omega]
        have hsu : τ i.succ = t k := by simp [τ, h1, show N + 1 - (i.1 + 1) = k by omega]
        rw [hcs, hsu]; exact ⟨ht_mono (Nat.le_succ k), ht_step hk_lt⟩
  have hτ_mem : τ ∈ lemniChainSet N :=
    ⟨hτ0, hτlast, Fin.antitone_iff_succ_le.mpr fun i ↦ (hτ_step i).1⟩
  have hinv_le : 1 / lemniOmega N ≤ 3 / (K : ℝ) ^ 2 :=
    (inv_lemniOmega_le_lemniChainObj hτ_mem).trans
      (lemniChainObj_le_iff.mpr fun i ↦ (hτ_step i).2)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK_ge_N : (N : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by
    have hcast : (N : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast h2K
    nlinarith
  have hbound : 3 / (K : ℝ) ^ 2 ≤ 12 / (N : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hK_pos) (sq_pos_of_pos hN_pos)]; linarith
  have hinv_N := hinv_le.trans hbound
  rw [div_le_div_iff₀ (lemniOmega_pos N) (sq_pos_of_pos hN_pos)] at hinv_N
  linarith

/-- Quartic lower bound `(1 / 64) / N ^ 4 ≤ lemniRate N` for all `1 ≤ N`. -/
theorem lemniRate_lower_bound {N : ℕ} (hN : 1 ≤ N) :
    (1 / 64 : ℝ) / (N : ℝ) ^ 4 ≤ lemniRate N := by
  rw [lemniRate_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΩ_sq : lemniOmega N ^ 2 ≤ 64 * (N : ℝ) ^ 4 :=
    (pow_le_pow_left₀ (lemniOmega_pos N).le (lemniOmega_upper_bound hN) 2).trans_eq (by ring)
  rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos (lemniOmega_pos N))]
  linarith

/-- Quartic upper bound `lemniRate N ≤ 144 / N ^ 4` for all `1 ≤ N`. -/
theorem lemniRate_upper_bound {N : ℕ} (hN : 1 ≤ N) :
    lemniRate N ≤ 144 / (N : ℝ) ^ 4 := by
  rw [lemniRate_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΩ_sq : (1 / 144 : ℝ) * (N : ℝ) ^ 4 ≤ lemniOmega N ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) (lemniOmega_lower_bound hN) 2
    linarith [show ((1 / 12 : ℝ) * (N : ℝ) ^ 2) ^ 2 = (1 / 144 : ℝ) * (N : ℝ) ^ 4 by ring]
  rw [div_le_div_iff₀ (sq_pos_of_pos (lemniOmega_pos N)) (by positivity)]
  linarith

/-- `lemniOmega N = Θ(N ^ 2)` as `N → ∞`. -/
theorem lemniOmega_isTheta :
    Asymptotics.IsTheta atTop lemniOmega (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 8 ?_, Asymptotics.IsBigO.of_bound 12 ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (lemniOmega_pos N).le, Real.norm_of_nonneg (sq_nonneg _)]
    exact lemniOmega_upper_bound hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (lemniOmega_pos N).le]
    linarith [lemniOmega_lower_bound hN]

/-- `lemniRate N = Θ(1 / N ^ 4)` as `N → ∞` (`thm:disttograd`). -/
theorem lemniRate_isTheta :
    Asymptotics.IsTheta atTop lemniRate (fun N : ℕ ↦ 1 / (N : ℝ) ^ 4) := by
  refine ⟨Asymptotics.IsBigO.of_bound 144 ?_, Asymptotics.IsBigO.of_bound 64 ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (lemniRate_pos N).le, Real.norm_of_nonneg (by positivity),
      ← div_eq_mul_one_div]
    exact lemniRate_upper_bound hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (lemniRate_pos N).le]
    have h := lemniRate_lower_bound hN
    rw [div_eq_mul_one_div] at h
    linarith

end Asymptotics

end Papers.arxiv_2609_07671
