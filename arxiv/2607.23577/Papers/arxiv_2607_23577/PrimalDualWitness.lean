module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity
public import Papers.arxiv_2607_23577.StrictConvexity
public import Papers.arxiv_2607_23577.NeumannGlasso
public import Papers.arxiv_2607_23577.LocalMinimizer

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Topology.Instances.Matrix

/-!
# Repaired Lemma 0.4 and Deterministic Mglasso Primal-Dual Witness

Heterogeneity-gradient perturbation bounds and the Brouwer fixed-point proof of repaired
`Lemma 0.4` `(75)-(81)`, and the deterministic multi-population primal-dual witness (PDW) theorem
`(50)-(66)` for `arXiv:2607.23577v1`, proved under standard Lean axioms.

## Main declarations

- **Heterogeneity gradient & repaired `Lemma 0.4` `(75)-(81)`**: `abs_hetPenaltyGrad_add_le`,
  `abs_hetPenaltyGrad_le_one_of_quad_bound`, `quad_bound_of_repaired_rpow`, `lemma_0_4`,
  `lemma_0_4_minimizer`, `lemma_0_4_minimizer_repaired_rpow`.
- **Deterministic Mglasso PDW `(50)-(66)`**: `pdwDualZ`, `pdwDualZ_def`, `pdwDualZ_apply`,
  `mglasso_pdw_deterministic`, `mglasso_pdw_deterministic_repaired_rpow`.

## Source correspondence (`main2.tex`)

- `\label{(50)}`–`\label{(66)}`: `pdwDualZ`, `mglasso_pdw_deterministic`,
  `mglasso_pdw_deterministic_repaired_rpow`.
- `\label{Lemma 0.4}`, `\label{(75)}`–`\label{(81)}`: `abs_hetPenaltyGrad_add_le`,
  `abs_hetPenaltyGrad_le_one_of_quad_bound`, `quad_bound_of_repaired_rpow`, `lemma_0_4`,
  `lemma_0_4_minimizer`, `lemma_0_4_minimizer_repaired_rpow`.

## Formalization notes

In the proof of `\label{Lemma 0.4}` (`main2.tex:1359-1367`),
`(1 - r / |\overline{\Omega}_{ij}^0|)^{-1} \le 1` reverses the true inequality for `r > 0`,
so `u_0 = (m_1 m_0 + 2 r) / (m_0 - r)` exceeds `\theta_{ij}` by
`(m_1 + 2) r / (m_0 - r) \le (m_1 + 2) r^{3/4}` under `(76)`.
`abs_hetPenaltyGrad_le_one_of_quad_bound` uses the exact finite-sample condition
`2 u_0 (1 + u_0) \le m_0 - r`, and `quad_bound_of_repaired_rpow` derives it from the repaired
bound `m_1 + (m_1 + 2) r^{3/4} \le (-1 + \sqrt{1 + 2 r^{1/4}}) / 2`.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_23577

/-! ### 1. Heterogeneity Gradient Bounds and Repaired `Lemma 0.4` `(75)-(81)` -/

section RepairedLemma04

/-- Pointwise heterogeneity-gradient perturbation bound (`main2.tex:1341-1354`):
for `0 ≤ r < |meanMat Ω₀ i j|` and `∀ k, |Δ k i j| ≤ r`,
`|hetPenaltyGrad (Ω₀ + Δ) l i j| ≤ 2 * u * (1 + u) / (mbar0 - r)` where
`u = (θ * mbar0 + 2 * r) / (mbar0 - r)`. -/
theorem abs_hetPenaltyGrad_add_le {V ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω₀ Δ : ι → Matrix V V ℝ} {i j : V} {r : ℝ}
    (hr_nn : 0 ≤ r) (hr_lt : r < |meanMat Ω₀ i j|) (hΔ : ∀ k : ι, |Δ k i j| ≤ r) (l : ι) :
    let mbar0 := |meanMat Ω₀ i j|
    let θ := (Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦
      |Ω₀ k i j - meanMat Ω₀ i j|) / mbar0
    let u := (θ * mbar0 + 2 * r) / (mbar0 - r)
    |hetPenaltyGrad (fun k ↦ Ω₀ k + Δ k) l i j| ≤ 2 * u * (1 + u) / (mbar0 - r) := by
  intro mbar0 θ u
  have hmbar0_pos : 0 < mbar0 := hr_nn.trans_lt hr_lt
  have hden_pos : 0 < mbar0 - r := sub_pos.mpr hr_lt
  have hL_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let S_dev := Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦ |Ω₀ k i j - meanMat Ω₀ i j|
  have hθm : θ * mbar0 = S_dev := div_mul_cancel₀ S_dev hmbar0_pos.ne'
  have hS_nn : 0 ≤ S_dev :=
    (abs_nonneg _).trans (Finset.le_sup' (fun k : ι ↦ |Ω₀ k i j - meanMat Ω₀ i j|)
      (Finset.mem_univ l))
  have hmeanΔ : |meanMat Δ i j| ≤ r := by
    rw [meanMat_apply, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    calc (Fintype.card ι : ℝ)⁻¹ * |∑ k : ι, Δ k i j|
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, |Δ k i j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hL_pos).le
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _k : ι, r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hΔ k) (inv_pos.mpr hL_pos).le
      _ = r := by simp [Finset.sum_const, nsmul_eq_mul, hL_pos.ne']
  let Ω := fun k ↦ Ω₀ k + Δ k
  have hmeanΩ : meanMat Ω i j = meanMat Ω₀ i j + meanMat Δ i j := by
    rw [meanMat_add, Matrix.add_apply]
  have hmean_lb : mbar0 - r ≤ |meanMat Ω i j| := by
    rw [hmeanΩ]
    have htri := abs_sub_abs_le_abs_sub (meanMat Ω₀ i j) (-meanMat Δ i j)
    rw [sub_neg_eq_add, abs_neg] at htri; linarith
  have hmean_pos : 0 < |meanMat Ω i j| := hden_pos.trans_le hmean_lb
  have hdev : ∀ k : ι, |Ω k i j - meanMat Ω i j| ≤ S_dev + 2 * r := fun k ↦ by
    have heq : Ω k i j - meanMat Ω i j =
        (Ω₀ k i j - meanMat Ω₀ i j) + (Δ k i j - meanMat Δ i j) := by
      rw [hmeanΩ]; dsimp only [Ω]; rw [Matrix.add_apply]; ring
    rw [heq]
    have h1 := abs_add_le (Ω₀ k i j - meanMat Ω₀ i j) (Δ k i j - meanMat Δ i j)
    have h2 := abs_sub (Δ k i j) (meanMat Δ i j)
    have h3 : |Ω₀ k i j - meanMat Ω₀ i j| ≤ S_dev :=
      Finset.le_sup' (fun k' : ι ↦ |Ω₀ k' i j - meanMat Ω₀ i j|) (Finset.mem_univ k)
    linarith [hΔ k]
  have hterm1 : |2 * (Ω l i j - meanMat Ω i j) / (meanMat Ω i j) ^ 2| ≤
      2 * (S_dev + 2 * r) / (mbar0 - r) ^ 2 := by
    rw [abs_div, abs_mul, abs_pow, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hdev l) (by norm_num))
      (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hmean_lb 2)
  have hsum_sq : ∑ k : ι, (Ω k i j - meanMat Ω i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (S_dev + 2 * r) ^ 2 := by
    calc ∑ k : ι, (Ω k i j - meanMat Ω i j) ^ 2
        = ∑ k : ι, |Ω k i j - meanMat Ω i j| ^ 2 := Finset.sum_congr rfl fun k _ ↦ (sq_abs _).symm
      _ ≤ ∑ _k : ι, (S_dev + 2 * r) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hdev k) 2
      _ = (Fintype.card ι : ℝ) * (S_dev + 2 * r) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hterm2 : |2 / (Fintype.card ι : ℝ) * (∑ k : ι, (Ω k i j - meanMat Ω i j) ^ 2) /
      (meanMat Ω i j) ^ 3| ≤ 2 * (S_dev + 2 * r) ^ 2 / (mbar0 - r) ^ 3 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (div_pos (by norm_num) hL_pos),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hnum : 2 / (Fintype.card ι : ℝ) * (∑ k : ι, (Ω k i j - meanMat Ω i j) ^ 2) ≤
        2 * (S_dev + 2 * r) ^ 2 := by
      calc 2 / (Fintype.card ι : ℝ) * (∑ k : ι, (Ω k i j - meanMat Ω i j) ^ 2)
          ≤ 2 / (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (S_dev + 2 * r) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = 2 * (S_dev + 2 * r) ^ 2 := by field_simp [hL_pos.ne']
    exact div_le_div₀ (by positivity) hnum (pow_pos hden_pos 3)
      (pow_le_pow_left₀ hden_pos.le hmean_lb 3)
  have halg : 2 * (S_dev + 2 * r) / (mbar0 - r) ^ 2 +
      2 * (S_dev + 2 * r) ^ 2 / (mbar0 - r) ^ 3 = 2 * u * (1 + u) / (mbar0 - r) := by
    dsimp only [u]; rw [hθm]; field_simp [hden_pos.ne']
  rw [hetPenaltyGrad_apply]
  exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq halg)

/-- Exact finite-sample quadratic condition ensuring `|hetPenaltyGrad (Ω₀ + Δ) l p| ≤ 1` uniformly
over `l` and `p ∈ E`. -/
theorem abs_hetPenaltyGrad_le_one_of_quad_bound {V ι : Type*}
    [Finite V] [Fintype ι] [Nonempty ι]
    {Ω₀ Δ : ι → Matrix V V ℝ} {E : Finset (V × V)} (hE : E.Nonempty) {r : ℝ}
    (hr_nn : 0 ≤ r)
    (hr_lt : r < E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|)
    (hquad :
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u₀ := (m₁ * m₀ + 2 * r) / (m₀ - r)
      2 * u₀ * (1 + u₀) ≤ m₀ - r)
    (hΔ : ∀ l : ι, Matrix.entryMaxNorm (Δ l) ≤ r) :
    ∀ l : ι, ∀ p ∈ E, |hetPenaltyGrad (fun k ↦ Ω₀ k + Δ k) l p.1 p.2| ≤ 1 := by
  let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
  let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
    E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
  let u₀ := (m₁ * m₀ + 2 * r) / (m₀ - r)
  have hm₀_sub_pos : 0 < m₀ - r := sub_pos.mpr hr_lt
  intro l p hp
  let mbar0 := |meanMat Ω₀ p.1 p.2|
  have hm₀_le : m₀ ≤ mbar0 := Finset.inf'_le (fun q : V × V ↦ |meanMat Ω₀ q.1 q.2|) hp
  have hr_lt_p : r < mbar0 := hr_lt.trans_le hm₀_le
  have hmbar0_pos : 0 < mbar0 := hr_nn.trans_lt hr_lt_p
  have hden_le : m₀ - r ≤ mbar0 - r := by linarith
  have hden_pos : 0 < mbar0 - r := hm₀_sub_pos.trans_le hden_le
  let θ := (Finset.univ.sup' Finset.univ_nonempty fun k : ι ↦
    |Ω₀ k p.1 p.2 - meanMat Ω₀ p.1 p.2|) / mbar0
  let u := (θ * mbar0 + 2 * r) / (mbar0 - r)
  have hθ_nn : 0 ≤ θ := div_nonneg ((abs_nonneg _).trans
    (Finset.le_sup' (fun k : ι ↦ |Ω₀ k p.1 p.2 - meanMat Ω₀ p.1 p.2|) (Finset.mem_univ l)))
    hmbar0_pos.le
  have hθ_le : θ ≤ m₁ := by
    rw [div_le_iff₀ hmbar0_pos]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hk : |Ω₀ k p.1 p.2 - meanMat Ω₀ p.1 p.2| / mbar0 ≤ m₁ :=
      (Finset.le_sup' (fun q : V × V ↦
        |Ω₀ k q.1 q.2 - meanMat Ω₀ q.1 q.2| / |meanMat Ω₀ q.1 q.2|) hp).trans
        (Finset.le_sup' (fun k' : ι ↦ E.sup' hE fun q ↦
          |Ω₀ k' q.1 q.2 - meanMat Ω₀ q.1 q.2| / |meanMat Ω₀ q.1 q.2|) (Finset.mem_univ k))
    exact (div_le_iff₀ hmbar0_pos).mp hk
  have hm₁_nn : 0 ≤ m₁ := hθ_nn.trans hθ_le
  have hu_nn : 0 ≤ u := by
    have : 0 ≤ θ * mbar0 + 2 * r := by positivity
    exact div_nonneg this hden_pos.le
  have hu_le : u ≤ u₀ := by
    have hu_eq : u = θ + (θ + 2) * r / (mbar0 - r) := by
      dsimp only [u]; field_simp [hden_pos.ne']; ring
    have hu₀_eq : u₀ = m₁ + (m₁ + 2) * r / (m₀ - r) := by
      dsimp only [u₀]; field_simp [hm₀_sub_pos.ne']; ring
    rw [hu_eq, hu₀_eq]
    have hnum_nn : 0 ≤ (m₁ + 2) * r := mul_nonneg (by linarith) hr_nn
    have hfrac : (θ + 2) * r / (mbar0 - r) ≤ (m₁ + 2) * r / (m₀ - r) :=
      div_le_div₀ hnum_nn (mul_le_mul_of_nonneg_right (by linarith) hr_nn)
        hm₀_sub_pos hden_le
    linarith
  have hu₀_nn : 0 ≤ u₀ := hu_nn.trans hu_le
  have hpt := abs_hetPenaltyGrad_add_le hr_nn hr_lt_p
    (fun k ↦ (Matrix.abs_entry_le_entryMaxNorm (Δ k) p.1 p.2).trans (hΔ k)) l
  have hquad_u : 2 * u * (1 + u) ≤ 2 * u₀ * (1 + u₀) := by nlinarith
  have h2u_nn : 0 ≤ 2 * u₀ * (1 + u₀) := by positivity
  calc |hetPenaltyGrad (fun k ↦ Ω₀ k + Δ k) l p.1 p.2|
      ≤ 2 * u * (1 + u) / (mbar0 - r) := hpt
    _ ≤ 2 * u₀ * (1 + u₀) / (m₀ - r) :=
        div_le_div₀ h2u_nn hquad_u hm₀_sub_pos hden_le
    _ ≤ (m₀ - r) / (m₀ - r) := div_le_div_of_nonneg_right hquad hm₀_sub_pos.le
    _ = 1 := div_self hm₀_sub_pos.ne'

/-- Repaired `r^(1/4)` criterion implying the exact quadratic heterogeneity condition
`2 * u₀ * (1 + u₀) ≤ m₀ - r`. -/
theorem quad_bound_of_repaired_rpow {r m₀ m₁ : ℝ}
    (hr_pos : 0 < r) (hm₁_nn : 0 ≤ m₁) (hr_sig : r + r ^ ((1 : ℝ) / 4) < m₀)
    (hrep : m₁ + (m₁ + 2) * r ^ ((3 : ℝ) / 4) ≤
      (-1 + Real.sqrt (1 + 2 * r ^ ((1 : ℝ) / 4))) / 2) :
    let u₀ := (m₁ * m₀ + 2 * r) / (m₀ - r)
    2 * u₀ * (1 + u₀) ≤ m₀ - r := by
  intro u₀
  have hr14_pos : 0 < r ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hr_pos _
  have hm₀_sub : r ^ ((1 : ℝ) / 4) < m₀ - r := by linarith
  have hden_pos : 0 < m₀ - r := hr14_pos.trans hm₀_sub
  have hm₀_pos : 0 < m₀ := by linarith
  have hr_split : r / r ^ ((1 : ℝ) / 4) = r ^ ((3 : ℝ) / 4) := by
    rw [div_eq_iff hr14_pos.ne', ← Real.rpow_add hr_pos]
    norm_num
  have hfrac : r / (m₀ - r) ≤ r ^ ((3 : ℝ) / 4) :=
    (div_le_div_of_nonneg_left hr_pos.le hr14_pos hm₀_sub.le).trans_eq hr_split
  have hu₀_eq : u₀ = m₁ + (m₁ + 2) * (r / (m₀ - r)) := by
    dsimp only [u₀]; field_simp [hden_pos.ne']; ring
  let q := (-1 + Real.sqrt (1 + 2 * r ^ ((1 : ℝ) / 4))) / 2
  have hm₁2_nn : 0 ≤ m₁ + 2 := by linarith
  have hu₀_le : u₀ ≤ q := by
    rw [hu₀_eq]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrac hm₁2_nn)).trans hrep
  have hu₀_nn : 0 ≤ u₀ := div_nonneg (by positivity) hden_pos.le
  have hq_quad : 2 * q * (1 + q) = r ^ ((1 : ℝ) / 4) := by
    have hsq : (Real.sqrt (1 + 2 * r ^ ((1 : ℝ) / 4))) ^ 2 = 1 + 2 * r ^ ((1 : ℝ) / 4) :=
      Real.sq_sqrt (by positivity)
    dsimp only [q]; linarith
  have h2u : 2 * u₀ * (1 + u₀) ≤ 2 * q * (1 + q) := by nlinarith
  linarith

section BrouwerLemma04

open scoped Matrix.Norms.Elementwise

/-- **Repaired `Lemma 0.4`** (`\label{Lemma 0.4}`, `main2.tex:1157-1185`): Brouwer fixed-point
construction of a symmetric, support-restricted perturbation `Δtilde` with
`‖Δtilde l‖_∞ ≤ r_fun l`, `(Ω₀ l + Δtilde l).PosDef`, `|hetPenaltyGrad (Ω₀ + Δtilde) l p| ≤ 1`
on `E`, and KKT stationarity `(50)` on `E`. -/
theorem lemma_0_4 {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {lam mu : ℝ}
    (hS : ∀ l, (S l).IsHermitian) (hsupp : HasCommonSupport Ω₀ E) (hpd : ArePosDef Ω₀)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hr_le :
      let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
        (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
      Finset.univ.sup' Finset.univ_nonempty r_fun ≤
        constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))
    (hr_lt :
      let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
        (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
      Finset.univ.sup' Finset.univ_nonempty r_fun <
        E.inf' (nonempty_of_hasCommonSupport_arePosDef hsupp hpd)
          fun p ↦ |meanMat Ω₀ p.1 p.2|)
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
      let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
        (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
      let r := Finset.univ.sup' Finset.univ_nonempty r_fun
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u₀ := (m₁ * m₀ + 2 * r) / (m₀ - r)
      2 * u₀ * (1 + u₀) ≤ m₀ - r) :
    let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
      (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
    ∃ Δtilde : ι → Matrix V V ℝ,
      (∀ l : ι, (Δtilde l).IsHermitian ∧ HasSupportIn (Δtilde l) E ∧
        Matrix.entryMaxNorm (Δtilde l) ≤ r_fun l ∧ (Ω₀ l + Δtilde l).PosDef ∧
        ∀ p ∈ E, |hetPenaltyGrad (fun k ↦ Ω₀ k + Δtilde k) l p.1 p.2| ≤ 1) ∧
      ∀ l : ι, ∀ p ∈ E,
        (-(Ω₀ l + Δtilde l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) *
            meanSignSubgrad (fun k ↦ Ω₀ k + Δtilde k) p.1 p.2 +
          mu * hetPenaltyGrad (fun k ↦ Ω₀ k + Δtilde k) l p.1 p.2 = 0 := by
  intro r_fun
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hE_sym : IsSymmSupport E :=
    isSymmSupport_of_hasCommonSupport hsupp fun l ↦ ((arePosDef_iff Ω₀).mp hpd l).isHermitian
  have hd_pos : (0 : ℝ) < maxRowCard E :=
    Nat.cast_pos.mpr (maxRowCard_pos_of_commonSupport hsupp hpd)
  have hL_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let r : ℝ := Finset.univ.sup' Finset.univ_nonempty r_fun
  have hr_fun_nn : ∀ l : ι, 0 ≤ r_fun l := fun l ↦ by
    have := kappaEta_nonneg (Ω₀ l)⁻¹ E; have := Matrix.entryMaxNorm_nonneg (S l - (Ω₀ l)⁻¹)
    positivity
  have ⟨l₀⟩ := ‹Nonempty ι›
  have hr_nn : 0 ≤ r := (hr_fun_nn l₀).trans (Finset.le_sup' r_fun (Finset.mem_univ l₀))
  let K : Set (ι → Matrix V V ℝ) :=
    {Δ | ∀ l : ι, (Δ l).IsHermitian ∧ HasSupportIn (Δ l) E ∧
      Matrix.entryMaxNorm (Δ l) ≤ r_fun l}
  have hK_le_r : ∀ Δ ∈ K, ∀ l : ι, Matrix.entryMaxNorm (Δ l) ≤ r := fun Δ hΔ l ↦
    (hΔ l).2.2.trans (Finset.le_sup' r_fun (Finset.mem_univ l))
  have hK_norm3 : ∀ Δ ∈ K, ∀ l : ι,
      Matrix.entryMaxNorm (Δ l) ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma (Ω₀ l)⁻¹) :=
    fun Δ hΔ l ↦ (hK_le_r Δ hΔ l).trans (hr_le.trans ((div_le_div_of_nonneg_right
      ((constC1_le (fun k ↦ (Ω₀ k)⁻¹) E l).trans (min_le_left _ _)) hd_pos.le).trans_eq (by ring)))
  have hK_pd : ∀ Δ ∈ K, ∀ l : ι, (Ω₀ l + Δ l).PosDef := fun Δ hΔ l ↦
    posDef_add_of_lInfOpNorm_le ((arePosDef_iff Ω₀).mp hpd l) (hΔ l).1 (hΔ l).2.1
      (hK_norm3 Δ hΔ l)
  have hK_het : ∀ Δ ∈ K, ∀ l : ι, ∀ p ∈ E,
      |hetPenaltyGrad (fun k ↦ Ω₀ k + Δ k) l p.1 p.2| ≤ 1 := fun Δ hΔ ↦
    abs_hetPenaltyGrad_le_one_of_quad_bound hE hr_nn hr_lt hquad (hK_le_r Δ hΔ)
  have hK_sign : ∀ Δ ∈ K, ∀ p ∈ E,
      meanMat (fun k ↦ Ω₀ k + Δ k) p.1 p.2 ≠ 0 ∧
        meanSignSubgrad (fun k ↦ Ω₀ k + Δ k) p.1 p.2 = meanSignSubgrad Ω₀ p.1 p.2 :=
    fun Δ hΔ p hp ↦ meanSignSubgrad_eq_on_ball
      (fun q hq ↦ hr_lt.trans_le (Finset.inf'_le (fun u : V × V ↦ |meanMat Ω₀ u.1 u.2|) hq))
      ((mem_supNormBall_iff).mpr fun l ↦ by rw [add_sub_cancel_left]; exact hK_le_r Δ hΔ l) hp
  have hZ₀_sym : (meanSignSubgrad Ω₀).IsHermitian := by
    have hm_sym : (meanMat Ω₀).IsHermitian :=
      isHermitian_meanMat fun l ↦ ((arePosDef_iff Ω₀).mp hpd l).isHermitian
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    rw [Matrix.transpose_apply, meanSignSubgrad_apply, meanSignSubgrad_apply]
    have hij : meanMat Ω₀ j i = meanMat Ω₀ i j := by simpa using hm_sym.apply i j
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hij]
  let G : (ι → Matrix V V ℝ) → ι → Matrix V V ℝ := fun Δ l ↦
    -(Ω₀ l + Δ l)⁻¹ + S l + (lam / (Fintype.card ι : ℝ)) • meanSignSubgrad Ω₀ +
      mu • Matrix.of fun i j ↦ hetPenaltyGrad (fun k ↦ Ω₀ k + Δ k) l i j
  let F : (ι → Matrix V V ℝ) → (ι → Matrix V V ℝ) := fun Δ l ↦
    Δ l - extendSupport E ((edgeHessianBlock (Ω₀ l)⁻¹ E E)⁻¹ *ᵥ
      fun p : E ↦ G Δ l p.1.1 p.1.2)
  have hK_comp : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun l : ι ↦
        {M : Matrix V V ℝ | ∀ i j : V, M i j ∈ Set.Icc (-(r_fun l)) (r_fun l)}) :=
      isCompact_univ_pi fun l ↦ (isCompact_Icc (a := -(r_fun l)) (b := r_fun l)).matrix
    have hcl : IsClosed K := by
      have heq : K = (⋂ l : ι, {Δ : ι → Matrix V V ℝ | (Δ l)ᴴ = Δ l}) ∩
          ((⋂ (l : ι) (p : {p : V × V // p ∉ E}), {Δ : ι → Matrix V V ℝ | Δ l p.1.1 p.1.2 = 0}) ∩
            ⋂ l : ι, {Δ : ι → Matrix V V ℝ | Matrix.entryMaxNorm (Δ l) ≤ r_fun l}) := by
        ext Δ; simp [K, Matrix.IsHermitian, hasSupportIn_iff, Prod.forall, forall_and]
      rw [heq]
      refine (isClosed_iInter fun l : ι ↦ isClosed_eq (continuous_apply l).matrix_conjTranspose
        (continuous_apply l)).inter ((isClosed_iInter fun l : ι ↦
          isClosed_iInter fun p : {p : V × V // p ∉ E} ↦
            isClosed_eq ((continuous_apply l).matrix_elem p.1.1 p.1.2) continuous_const).inter
        (isClosed_iInter fun l : ι ↦ isClosed_le
          (Matrix.continuous_entryMaxNorm.comp (continuous_apply l)) continuous_const))
    exact hbox.of_isClosed_subset hcl fun Δ hΔ l _ i j ↦
      abs_le.mp ((Matrix.abs_entry_le_entryMaxNorm (Δ l) i j).trans (hΔ l).2.2)
  have hK_conv : Convex ℝ K := fun Δ₁ h₁ Δ₂ h₂ a b ha hb hab l ↦
    ⟨((h₁ l).1.smul (star_trivial a)).add ((h₂ l).1.smul (star_trivial b)),
      (hasSupportIn_iff _ E).mpr fun i j hij ↦ by
        simp [(hasSupportIn_iff _ E).mp (h₁ l).2.1 i j hij,
          (hasSupportIn_iff _ E).mp (h₂ l).2.1 i j hij],
      (Matrix.entryMaxNorm_add_le _ _).trans (by
        simp only [Pi.smul_apply, Matrix.entryMaxNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
        calc a * Matrix.entryMaxNorm (Δ₁ l) + b * Matrix.entryMaxNorm (Δ₂ l)
            ≤ a * r_fun l + b * r_fun l :=
              add_le_add (mul_le_mul_of_nonneg_left (h₁ l).2.2 ha)
                (mul_le_mul_of_nonneg_left (h₂ l).2.2 hb)
          _ = r_fun l := by rw [← add_mul, hab, one_mul])⟩
  have hK_ne : K.Nonempty := ⟨0, fun l ↦ ⟨Matrix.isHermitian_zero,
    (hasSupportIn_iff _ E).mpr fun _ _ _ ↦ rfl, by simp [hr_fun_nn l]⟩⟩
  have hF_cont : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨Δ, hΔ⟩ ↦ ?_
    refine continuousAt_pi.mpr fun l ↦ ?_
    have hinv_at : ContinuousAt (fun X : ι → Matrix V V ℝ ↦ (Ω₀ l + X l)⁻¹) Δ :=
      ContinuousAt.matrix_inv (continuous_const.add (continuous_apply l)).continuousAt
        (hK_pd Δ hΔ l).det_pos.ne'
    have hmean_cont : ∀ i j : V,
        Continuous (fun X : ι → Matrix V V ℝ ↦ meanMat (fun k ↦ Ω₀ k + X k) i j) :=
      fun i j ↦ by
        simp only [meanMat_apply, Matrix.add_apply]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.add ((continuous_apply k).matrix_elem i j))
    have hG_at : ∀ p : E, ContinuousAt (fun X : ι → Matrix V V ℝ ↦ G X l p.1.1 p.1.2) Δ :=
      fun p ↦ by
        have hm_ne : meanMat (fun k ↦ Ω₀ k + Δ k) p.1.1 p.1.2 ≠ 0 := (hK_sign Δ hΔ p.1 p.2).1
        have hhet_at : ContinuousAt (fun X : ι → Matrix V V ℝ ↦
            hetPenaltyGrad (fun k ↦ Ω₀ k + X k) l p.1.1 p.1.2) Δ := by
          simp only [hetPenaltyGrad_apply, Matrix.add_apply]
          have h1 : ContinuousAt (fun X : ι → Matrix V V ℝ ↦
              2 * (Ω₀ l p.1.1 p.1.2 + X l p.1.1 p.1.2 - meanMat (fun k ↦ Ω₀ k + X k) p.1.1 p.1.2) /
                meanMat (fun k ↦ Ω₀ k + X k) p.1.1 p.1.2 ^ 2) Δ :=
            ((continuous_const.mul ((continuous_const.add ((continuous_apply l).matrix_elem
              p.1.1 p.1.2)).sub (hmean_cont p.1.1 p.1.2))).continuousAt).div
              ((hmean_cont p.1.1 p.1.2).pow 2).continuousAt (pow_ne_zero 2 hm_ne)
          have h2 : ContinuousAt (fun X : ι → Matrix V V ℝ ↦
              2 / (Fintype.card ι : ℝ) *
                (∑ k : ι, (Ω₀ k p.1.1 p.1.2 + X k p.1.1 p.1.2 -
                  meanMat (fun k' ↦ Ω₀ k' + X k') p.1.1 p.1.2) ^ 2) /
                meanMat (fun k ↦ Ω₀ k + X k) p.1.1 p.1.2 ^ 3) Δ :=
            ((continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
              ((continuous_const.add ((continuous_apply k).matrix_elem p.1.1 p.1.2)).sub
                (hmean_cont p.1.1 p.1.2)).pow 2)).continuousAt).div
              ((hmean_cont p.1.1 p.1.2).pow 3).continuousAt (pow_ne_zero 3 hm_ne)
          exact h1.sub h2
        have hinv_p : ContinuousAt (fun X : ι → Matrix V V ℝ ↦ (Ω₀ l + X l)⁻¹ p.1.1 p.1.2) Δ :=
          (continuous_id.matrix_elem p.1.1 p.1.2).continuousAt.comp hinv_at
        exact ((hinv_p.neg.add continuousAt_const).add continuousAt_const).add
          (hhet_at.const_mul mu)
    have hvec_at : ContinuousAt (fun X : ι → Matrix V V ℝ ↦
        (edgeHessianBlock (Ω₀ l)⁻¹ E E)⁻¹ *ᵥ fun p : E ↦ G X l p.1.1 p.1.2) Δ :=
      (continuous_const.matrix_mulVec continuous_id).continuousAt.comp (continuousAt_pi.mpr hG_at)
    have hFl_at : ContinuousAt (fun X : ι → Matrix V V ℝ ↦ F X l) Δ :=
      ((continuous_apply l).continuousAt (x := Δ)).sub
        ((continuous_extendSupport E).continuousAt.comp hvec_at)
    exact hFl_at.comp (continuous_subtype_val.continuousAt (x := ⟨Δ, hΔ⟩))
  have hF_map : Set.MapsTo F K K := fun Δ hΔ l ↦ by
    have hΩ₀l : (Ω₀ l).PosDef := (arePosDef_iff Ω₀).mp hpd l
    have hM_sym : (Matrix.of fun i j ↦ hetPenaltyGrad (fun k ↦ Ω₀ k + Δ k) l i j).IsHermitian := by
      have hm_sym : (meanMat (fun k ↦ Ω₀ k + Δ k)).IsHermitian :=
        isHermitian_meanMat fun k ↦ (((arePosDef_iff Ω₀).mp hpd k).isHermitian).add (hΔ k).1
      rw [Matrix.isHermitian_iff_isSymm]; ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, hetPenaltyGrad_apply]
      have hms : meanMat (fun k ↦ Ω₀ k + Δ k) j i = meanMat (fun k ↦ Ω₀ k + Δ k) i j := by
        simpa using hm_sym.apply i j
      have hks : ∀ k : ι, (Ω₀ k + Δ k) j i = (Ω₀ k + Δ k) i j := fun k ↦ by
        simpa using ((((arePosDef_iff Ω₀).mp hpd k).isHermitian).add (hΔ k).1).apply i j
      rw [hms, hks l, Finset.sum_congr rfl fun k _ ↦ by rw [hks k]]
    have hG_sym : (G Δ l).IsHermitian :=
      (((hK_pd Δ hΔ l).inv.isHermitian.neg.add (hS l)).add
        (hZ₀_sym.smul (star_trivial _))).add (hM_sym.smul (star_trivial mu))
    have hF_supp : HasSupportIn (F Δ l) E := (hasSupportIn_iff _ E).mpr fun i j hij ↦ by
      dsimp only [F]; rw [Matrix.sub_apply, (hasSupportIn_iff _ E).mp (hΔ l).2.1 i j hij,
        extendSupport_apply_notMem _ hij, sub_zero]
    refine ⟨(hΔ l).1.sub (isHermitian_inv_edgeHessianBlock_mulVec hΩ₀l.inv hE_sym hG_sym),
      hF_supp, ?_⟩
    let Ck : Matrix V V ℝ := (lam / (Fintype.card ι : ℝ)) • meanSignSubgrad Ω₀ +
      mu • Matrix.of fun i j ↦ hetPenaltyGrad (fun k ↦ Ω₀ k + Δ k) l i j
    let Rk : Matrix V V ℝ := invRemainder (Ω₀ l) (Δ l)
    have hstep := pdw_newton_step_eq (Sigma₀ := (Ω₀ l)⁻¹) (Δ := Δ l) (W := S l - (Ω₀ l)⁻¹)
      (R := Rk) (C := Ck) hΩ₀l.inv (hΔ l).2.1
    have hres := invRemainder_pdw_residual (Ω₀ l) (Δ l) (S l) Ck
    have hκη_pos := kappaEta_pos hΩ₀l.inv hE
    have hkSig_pos := kappaSigma_pos hΩ₀l.inv
    have hR_le : Matrix.entryMaxNorm Rk ≤ r_fun l / (2 * kappaEta (Ω₀ l)⁻¹ E) := by
      have hrem := entryMaxNorm_invRemainder_le hΩ₀l (hΔ l).1 (hΔ l).2.1 (hK_norm3 Δ hΔ l)
      have hC₁_r : r_fun l ≤ 1 / (3 * (maxRowCard E : ℝ) *
          (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E) :=
        ((Finset.le_sup' r_fun (Finset.mem_univ l)).trans hr_le).trans
          ((div_le_div_of_nonneg_right ((constC1_le (fun k ↦ (Ω₀ k)⁻¹) E l).trans
            (min_le_right _ _)) hd_pos.le).trans_eq (by ring))
      have hsq : (Matrix.entryMaxNorm (Δ l)) ^ 2 ≤ r_fun l *
          (1 / (3 * (maxRowCard E : ℝ) * (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E)) := by
        rw [sq]
        exact mul_le_mul (hΔ l).2.2 ((hΔ l).2.2.trans hC₁_r)
          (Matrix.entryMaxNorm_nonneg _) (hr_fun_nn l)
      calc Matrix.entryMaxNorm Rk
          ≤ (3 / 2) * (maxRowCard E : ℝ) * (Matrix.entryMaxNorm (Δ l)) ^ 2 *
              (kappaSigma (Ω₀ l)⁻¹) ^ 3 := hrem
        _ ≤ (3 / 2) * (maxRowCard E : ℝ) * (r_fun l *
              (1 / (3 * (maxRowCard E : ℝ) * (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E))) *
              (kappaSigma (Ω₀ l)⁻¹) ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        _ = r_fun l / (2 * kappaEta (Ω₀ l)⁻¹ E) := by
            field_simp [hd_pos.ne', hkSig_pos.ne', hκη_pos.ne']
    rw [Matrix.entryMaxNorm_le_iff]; refine ⟨hr_fun_nn l, fun i j ↦ ?_⟩
    by_cases hij : (i, j) ∈ E
    · have hF_mem : F Δ l i j = ((edgeHessianBlock (Ω₀ l)⁻¹ E E)⁻¹ *ᵥ
          fun p : E ↦ Rk p.1.1 p.1.2 - (S l - (Ω₀ l)⁻¹) p.1.1 p.1.2 - Ck p.1.1 p.1.2)
          ⟨(i, j), hij⟩ := by
        dsimp only [F]; rw [Matrix.sub_apply, extendSupport_apply_mem _ hij]
        have hG_eq : (fun p : E ↦ G Δ l p.1.1 p.1.2) =
            fun p : E ↦ (-Rk + (Ω₀ l)⁻¹ * Δ l * (Ω₀ l)⁻¹ + (S l - (Ω₀ l)⁻¹) + Ck) p.1.1 p.1.2 :=
          funext fun p ↦ by
            have hgp : G Δ l = -(Ω₀ l + Δ l)⁻¹ + S l + Ck := by
              dsimp only [G, Ck]; rw [add_assoc]
            rw [hgp, hres]
        rw [hG_eq, ← congrFun hstep ⟨(i, j), hij⟩]
        simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply]; ring
      let M := r_fun l / (2 * kappaEta (Ω₀ l)⁻¹ E) + Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) +
        (lam / (Fintype.card ι : ℝ) + mu)
      have hM_nn : 0 ≤ M := add_nonneg (add_nonneg (div_nonneg (hr_fun_nn l) (by positivity))
        (Matrix.entryMaxNorm_nonneg _)) (by positivity)
      have hCk_le : ∀ q : E, |Ck q.1.1 q.1.2| ≤ lam / (Fintype.card ι : ℝ) + mu := fun q ↦ by
        dsimp only [Ck]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        have hZ1 : |meanSignSubgrad Ω₀ q.1.1 q.1.2| ≤ 1 := by
          rw [meanSignSubgrad_apply]; split_ifs <;> norm_num
        have hM1 : |hetPenaltyGrad (fun k ↦ Ω₀ k + Δ k) l q.1.1 q.1.2| ≤ 1 := hK_het Δ hΔ l q.1 q.2
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) hZ1
        · rw [abs_mul, abs_of_nonneg hmu]
          exact mul_le_of_le_one_right hmu hM1
      have hbd : ∀ q : E,
          |Rk q.1.1 q.1.2 - (S l - (Ω₀ l)⁻¹) q.1.1 q.1.2 - Ck q.1.1 q.1.2| ≤ M := fun q ↦
        (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (add_le_add (add_le_add
          ((Matrix.abs_entry_le_entryMaxNorm _ _ _).trans hR_le)
          (Matrix.abs_entry_le_entryMaxNorm _ _ _)) (hCk_le q)))
      have hmul := abs_mulVec_le_lInfOpNorm_mul (edgeHessianBlock (Ω₀ l)⁻¹ E E)⁻¹ _ hM_nn hbd
        ⟨(i, j), hij⟩
      rw [hF_mem]; rw [← kappaEta_def] at hmul
      exact hmul.trans_eq (by dsimp only [M, r_fun]; field_simp [hκη_pos.ne']; ring)
    · rw [(hasSupportIn_iff _ E).mp hF_supp i j hij, abs_zero]; exact hr_fun_nn l
  obtain ⟨Δtilde, hΔ_mem, hΔ_fix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn hK_comp hK_conv hK_ne hF_cont hF_map
  refine ⟨Δtilde, fun l ↦ ⟨(hΔ_mem l).1, (hΔ_mem l).2.1, (hΔ_mem l).2.2, hK_pd Δtilde hΔ_mem l,
    hK_het Δtilde hΔ_mem l⟩, fun l p hp ↦ ?_⟩
  have hfix_l : F Δtilde l = Δtilde l := congrFun hΔ_fix l
  have hzero_ext : extendSupport E ((edgeHessianBlock (Ω₀ l)⁻¹ E E)⁻¹ *ᵥ
      fun q : E ↦ G Δtilde l q.1.1 q.1.2) = 0 := by
    have h := hfix_l
    dsimp only [F] at h
    exact sub_eq_self.mp h
  have hv_zero : (edgeHessianBlock (Ω₀ l)⁻¹ E E)⁻¹ *ᵥ
      (fun q : E ↦ G Δtilde l q.1.1 q.1.2) = 0 := funext fun q ↦ by
    have hq := congrFun (congrFun hzero_ext q.1.1) q.1.2
    simpa [extendSupport_apply_mem _ q.2] using hq
  let B := edgeHessianBlock (Ω₀ l)⁻¹ E E
  have hBdet := (Matrix.isUnit_iff_isUnit_det B).mp
    (isUnit_edgeHessianBlock ((arePosDef_iff Ω₀).mp hpd l).inv E)
  have hG_zero : (fun q : E ↦ G Δtilde l q.1.1 q.1.2) = 0 := by
    have := congrArg (B *ᵥ ·) hv_zero
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hBdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  have hGp := congrFun hG_zero ⟨p, hp⟩
  have hsign := (hK_sign Δtilde hΔ_mem p hp).2
  dsimp only [G] at hGp
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hGp ⊢
  rw [hsign]
  exact hGp

end BrouwerLemma04

/-- Uniqueness-and-minimizer upgrade of `lemma_0_4`: when `HasEigenvalueBounds Ω₀ L₁`,
`∀ p ∈ E, C₁ / d < |meanMat Ω₀ p.1 p.2|`, and `mu < localStrictConvexConst Ω₀ E L₁ (C₁ / d)`,
the Brouwer fixed point `Ωtilde = Ω₀ + Δtilde` is the unique minimizer of `mglassoObj S lam mu`
on `supNormSupportPosDefBall Ω₀ E (C₁ / d)`. -/
theorem lemma_0_4_minimizer {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ lam mu : ℝ}
    (hS : ∀ l, (S l).IsHermitian) (hsupp : HasCommonSupport Ω₀ E)
    (heig : HasEigenvalueBounds Ω₀ L₁)
    (hmin : ∀ p ∈ E, constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ) < |meanMat Ω₀ p.1 p.2|)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁
      (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)))
    (hr_le :
      let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
        (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
      Finset.univ.sup' Finset.univ_nonempty r_fun ≤
        constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp (arePosDef_of_hasEigenvalueBounds heig)
      let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
        (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
      let r := Finset.univ.sup' Finset.univ_nonempty r_fun
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u₀ := (m₁ * m₀ + 2 * r) / (m₀ - r)
      2 * u₀ * (1 + u₀) ≤ m₀ - r) :
    let ε := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
    let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
      (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
    ∃ Ωtilde : ι → Matrix V V ℝ,
      Ωtilde ∈ supNormSupportPosDefBall Ω₀ E ε ∧
      IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωtilde ∧
      (∀ Ω', Ω' ∈ supNormSupportPosDefBall Ω₀ E ε →
        IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ω' → Ω' = Ωtilde) ∧
      (∀ l, Matrix.entryMaxNorm (Ωtilde l - Ω₀ l) ≤ r_fun l) ∧
      (∀ l, ∀ p ∈ E, |hetPenaltyGrad Ωtilde l p.1 p.2| ≤ 1) ∧
      (∀ l, ∀ p ∈ E,
        (-(Ωtilde l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) * meanSignSubgrad Ωtilde p.1 p.2 +
          mu * hetPenaltyGrad Ωtilde l p.1 p.2 = 0) := by
  intro ε r_fun
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hr_lt : Finset.univ.sup' Finset.univ_nonempty r_fun <
      E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2| :=
    hr_le.trans_lt ((Finset.lt_inf'_iff hE).mpr hmin)
  obtain ⟨Δtilde, hΔ, hKKT⟩ := lemma_0_4 hS hsupp hpd hlam hmu hr_le hr_lt hquad
  let Ωtilde : ι → Matrix V V ℝ := fun l ↦ Ω₀ l + Δtilde l
  have hΩtilde_mem : Ωtilde ∈ supNormSupportPosDefBall Ω₀ E ε := by
    rw [mem_supNormSupportPosDefBall_iff]
    refine ⟨(arePosDef_iff _).mpr fun l ↦ (hΔ l).2.2.2.1, fun l ↦
      (hasSupportIn_iff _ E).mpr fun i j hij ↦ by
        have h0 := not_not.mp (((hasCommonSupport_iff Ω₀ E).mp hsupp l i j).not.mp hij)
        have hd := (hasSupportIn_iff _ E).mp (hΔ l).2.1 i j hij
        simp [Ωtilde, h0, hd],
      (mem_supNormBall_iff).mpr fun l ↦ by
        simpa [Ωtilde] using (hΔ l).2.2.1.trans
          ((Finset.le_sup' r_fun (Finset.mem_univ l)).trans hr_le)⟩
  have hmin_t := isMinOn_mglassoObj_of_kkt_on_support S hsupp heig hmin hlam hmu hmu_lt
    hΩtilde_mem hKKT
  exact ⟨Ωtilde, hΩtilde_mem, hmin_t, fun Ω' hΩ' hmin' ↦
    eq_of_isMinOn_mglassoObj_supNormSupportPosDefBall S hsupp heig hmin hlam hmu hmu_lt
      hΩ' hΩtilde_mem hmin' hmin_t,
    fun l ↦ by simpa [Ωtilde] using (hΔ l).2.2.1, fun l ↦ (hΔ l).2.2.2.2, hKKT⟩

/-- Corollary of `lemma_0_4_minimizer` under Assumption 6.1 (`HasMinSignalStrength`) and the
repaired `r^(1/4)` heterogeneity condition
`m₁ + (m₁ + 2) * r^(3/4) ≤ (-1 + √(1 + 2 r^(1/4))) / 2`. -/
theorem lemma_0_4_minimizer_repaired_rpow {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ lam mu : ℝ}
    (hS : ∀ l, (S l).IsHermitian) (hsupp : HasCommonSupport Ω₀ E)
    (heig : HasEigenvalueBounds Ω₀ L₁) (hsig : HasMinSignalStrength Ω₀ E)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁
      (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)))
    (hr_pos :
      let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
        (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
      0 < Finset.univ.sup' Finset.univ_nonempty r_fun)
    (hr_le :
      let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
        (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
      Finset.univ.sup' Finset.univ_nonempty r_fun ≤
        constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))
    (hrep :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp (arePosDef_of_hasEigenvalueBounds heig)
      let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
        (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
      let r := Finset.univ.sup' Finset.univ_nonempty r_fun
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      m₁ + (m₁ + 2) * r ^ ((3 : ℝ) / 4) ≤ (-1 + Real.sqrt (1 + 2 * r ^ ((1 : ℝ) / 4))) / 2) :
    let ε := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
    let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
      (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
    ∃ Ωtilde : ι → Matrix V V ℝ,
      Ωtilde ∈ supNormSupportPosDefBall Ω₀ E ε ∧
      IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωtilde ∧
      (∀ Ω', Ω' ∈ supNormSupportPosDefBall Ω₀ E ε →
        IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ω' → Ω' = Ωtilde) ∧
      (∀ l, Matrix.entryMaxNorm (Ωtilde l - Ω₀ l) ≤ r_fun l) ∧
      (∀ l, ∀ p ∈ E, |hetPenaltyGrad Ωtilde l p.1 p.2| ≤ 1) ∧
      (∀ l, ∀ p ∈ E,
        (-(Ωtilde l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) * meanSignSubgrad Ωtilde p.1 p.2 +
          mu * hetPenaltyGrad Ωtilde l p.1 p.2 = 0) := by
  intro ε r_fun
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hε_pos : 0 < ε := hr_pos.trans_le hr_le
  have hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2| := fun p hp ↦ by
    linarith [((hasMinSignalStrength_iff Ω₀ E).mp hsig).2 p hp, Real.rpow_pos_of_pos hε_pos (1 / 4)]
  have hr_sig : Finset.univ.sup' Finset.univ_nonempty r_fun +
      (Finset.univ.sup' Finset.univ_nonempty r_fun) ^ ((1 : ℝ) / 4) <
        E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2| := by
    have hrpow : (Finset.univ.sup' Finset.univ_nonempty r_fun) ^ ((1 : ℝ) / 4) ≤
        ε ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hr_pos.le hr_le (by norm_num)
    exact (add_le_add hr_le hrpow).trans_lt
      ((Finset.lt_inf'_iff hE).mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).2)
  have ⟨l₀⟩ := ‹Nonempty ι›; have ⟨p₀, hp₀⟩ := hE
  have hm₁_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| :=
    (div_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      ((Finset.le_sup' (fun p : V × V ↦
        |Ω₀ l₀ p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) hp₀).trans
        (Finset.le_sup' (fun l : ι ↦ E.sup' hE fun p ↦
          |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) (Finset.mem_univ l₀)))
  exact lemma_0_4_minimizer hS hsupp heig hmin hlam hmu hmu_lt hr_le
    (quad_bound_of_repaired_rpow hr_pos hm₁_nn hr_sig hrep)

end RepairedLemma04

/-! ### 2. Deterministic Mglasso PDW and Strict Dual Feasibility `(50)-(66)` -/

section DeterministicPDW

/-- Primal-dual witness dual matrix `Ztilde_l` (`main2.tex:1062-1063`): equal to
`meanSignSubgrad Ω` on `E` and `(L / lam) * ((Ω l)⁻¹ - S l)` on `Eᶜ`. -/
def pdwDualZ {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (S Ω : ι → Matrix V V ℝ) (E : Finset (V × V)) (lam : ℝ) (l : ι) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if (i, j) ∈ E then meanSignSubgrad Ω i j
    else ((Fintype.card ι : ℝ) / lam) * ((Ω l)⁻¹ i j - S l i j)

/-- Definitional expansion of `pdwDualZ`. -/
lemma pdwDualZ_def {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (S Ω : ι → Matrix V V ℝ) (E : Finset (V × V)) (lam : ℝ) (l : ι) :
    pdwDualZ S Ω E lam l = Matrix.of fun i j ↦
      if (i, j) ∈ E then meanSignSubgrad Ω i j
      else ((Fintype.card ι : ℝ) / lam) * ((Ω l)⁻¹ i j - S l i j) := by rfl

/-- Entrywise evaluation of `pdwDualZ`. -/
@[simp, grind =]
lemma pdwDualZ_apply {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (S Ω : ι → Matrix V V ℝ) (E : Finset (V × V)) (lam : ℝ) (l : ι) (i j : V) :
    pdwDualZ S Ω E lam l i j =
      if (i, j) ∈ E then meanSignSubgrad Ω i j
      else ((Fintype.card ι : ℝ) / lam) * ((Ω l)⁻¹ i j - S l i j) := by rfl

/-- **Deterministic Mglasso Primal-Dual Witness Theorem** (`(50)-(66)`, `main2.tex:1031-1208`):
under the deterministic covariance deviation event `‖S l - (Ω₀ l)⁻¹‖_∞ ≤ delta`, irrepresentability,
bounded eigenvalues, Assumption 6.1, admissible penalties `(49)` with
`mu + lam / L = (8 / α) delta`,
and the quadratic heterogeneity bound at `r_max`, every local minimizer `Ωhat` of `mglassoObj` on
`supNormSupportPosDefBall Ω₀ E (C₁ / d)` is unique and satisfies:
1. Full KKT equations `(50)` on `E` and `(51)` on `Eᶜ` with `pdwDualZ` and `hetPenaltyGrad`,
2. Heterogeneity gradient bound `(63)` `|hetPenaltyGrad Ωhat l p| ≤ 1` on `E`,
3. Neumann remainder bound `(65)` `‖invRemainder (Ω₀ l) (Ωhat l - Ω₀ l)‖_∞ ≤ delta`,
4. Strict dual feasibility `|pdwDualZ S Ωhat E lam l p| < 1` on `Eᶜ`,
5. Elementwise sup-norm error bound `‖Ωhat l - Ω₀ l‖_∞ ≤ 2 κ_{η_l^0} (1 + 8 / α) delta`,
6. Edge retention for every entry with `|Ω₀ l i j| > 2 κ_{η_l^0} (1 + 8 / α) delta`. -/
theorem mglasso_pdw_deterministic {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α delta lam mu : ℝ}
    (hS : ∀ l, (S l).IsHermitian) (hsupp : HasCommonSupport Ω₀ E)
    (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α)
    (hsig : HasMinSignalStrength Ω₀ E)
    (hdelta_pos : 0 < delta)
    (hdelta_le : delta ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E /
      (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
        Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E))
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu)
    (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq : mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hW : ∀ l, Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) ≤ delta)
    (hquad :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp (arePosDef_of_hasEigenvalueBounds heig)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u_max := (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)
      2 * u_max * (1 + u_max) ≤ m₀ - r_max) :
    let ε := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
    (∃! Ωhat : ι → Matrix V V ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E ε ∧
        IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωhat) ∧
    ∀ Ωhat : ι → Matrix V V ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E ε →
      IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωhat →
      (∀ l : ι, ∀ p ∈ E,
        (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 +
          mu * hetPenaltyGrad Ωhat l p.1 p.2 = 0) ∧
      (∀ l : ι, ∀ p ∈ Eᶜ,
        (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 = 0) ∧
      (∀ l : ι, ∀ p ∈ E, |hetPenaltyGrad Ωhat l p.1 p.2| ≤ 1) ∧
      (∀ l : ι, Matrix.entryMaxNorm (invRemainder (Ω₀ l) (Ωhat l - Ω₀ l)) ≤ delta) ∧
      (∀ l : ι, ∀ p ∈ Eᶜ, |pdwDualZ S Ωhat E lam l p.1 p.2| < 1) ∧
      (∀ l : ι, Matrix.entryMaxNorm (Ωhat l - Ω₀ l) ≤
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta) ∧
      (∀ l : ι, ∀ i j : V,
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l i j| → Ωhat l i j ≠ 0) := by
  intro ε
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  obtain ⟨hα_pos, hα_le, hIrrep_l⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  have hd_pos : (0 : ℝ) < maxRowCard E :=
    Nat.cast_pos.mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).1
  have hL_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hC₁_pos : 0 < constC1 (fun l ↦ (Ω₀ l)⁻¹) E :=
    constC1_pos ((arePosDef_iff _).mpr fun l ↦ ((arePosDef_iff Ω₀).mp hpd l).inv) hE
  have hε_pos : 0 < ε := div_pos hC₁_pos hd_pos
  have hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2| := fun p hp ↦ by
    linarith [((hasMinSignalStrength_iff Ω₀ E).mp hsig).2 p hp, Real.rpow_pos_of_pos hε_pos (1 / 4)]
  have hmu_sc : mu < localStrictConvexConst Ω₀ E L₁ ε :=
    hmu_lt.trans (mglassoMuBound_lt_localStrictConvexConst α lam hsupp heig hsig)
  have h18_pos : 0 < 1 + 8 / α := by positivity
  have h18_ge : 1 ≤ 1 + 8 / α := le_add_of_nonneg_right (by positivity)
  let κsup := Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E
  have ⟨l₀⟩ := ‹Nonempty ι›
  have hκsup_pos : 0 < κsup := (kappaEta_pos ((arePosDef_iff Ω₀).mp hpd l₀).inv hE).trans_le
    (Finset.le_sup' (fun l ↦ kappaEta (Ω₀ l)⁻¹ E) (Finset.mem_univ l₀))
  let r_fun : ι → ℝ := fun l ↦ 2 * kappaEta (Ω₀ l)⁻¹ E *
    (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu))
  let r : ℝ := Finset.univ.sup' Finset.univ_nonempty r_fun
  let r_max : ℝ := 2 * κsup * (1 + 8 / α) * delta
  have hr_fun_le : ∀ l : ι, r_fun l ≤ 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta := fun l ↦ by
    have hκη := kappaEta_nonneg (Ω₀ l)⁻¹ E
    have hsum : Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) + (lam / (Fintype.card ι : ℝ) + mu) ≤
        (1 + 8 / α) * delta := by linarith [hW l, hpen_eq]
    dsimp only [r_fun]; nlinarith
  have hr_le_rmax : r ≤ r_max := Finset.sup'_le _ _ fun l _ ↦
    (hr_fun_le l).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ kappaEta (Ω₀ k)⁻¹ E) (Finset.mem_univ l))
        (by norm_num)) h18_pos.le) hdelta_pos.le)
  have hrmax_scaled : (1 + 8 / α) * r_max ≤ ε := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
      κsup)).mp hdelta_le
    rw [le_div_iff₀ hd_pos]; dsimp only [r_max]; nlinarith
  have hrmax_le_ε : r_max ≤ ε :=
    (le_mul_of_one_le_left (by positivity) h18_ge).trans hrmax_scaled
  have hr_le_ε : r ≤ ε := hr_le_rmax.trans hrmax_le_ε
  have hquad_r :
      let m₀ := E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2|
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      let u₀ := (m₁ * m₀ + 2 * r) / (m₀ - r)
      2 * u₀ * (1 + u₀) ≤ m₀ - r := by
    intro m₀ m₁ u₀
    have hm₀_gt : ε < m₀ := (Finset.lt_inf'_iff hE).mpr hmin
    have hden_max : 0 < m₀ - r_max := by linarith
    have hden_r : m₀ - r_max ≤ m₀ - r := by linarith
    have ⟨p₀, hp₀⟩ := hE
    have hm₁_nn : 0 ≤ m₁ := (div_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      ((Finset.le_sup' (fun p : V × V ↦
        |Ω₀ l₀ p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) hp₀).trans
        (Finset.le_sup' (fun l : ι ↦ E.sup' hE fun p ↦
          |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) (Finset.mem_univ l₀)))
    have hr_nn : 0 ≤ r :=
      (by have := kappaEta_nonneg (Ω₀ l₀)⁻¹ E; have := Matrix.entryMaxNorm_nonneg (S l₀ - (Ω₀ l₀)⁻¹)
          positivity : 0 ≤ r_fun l₀).trans (Finset.le_sup' r_fun (Finset.mem_univ l₀))
    have hm₀_pos : 0 < m₀ := hε_pos.trans hm₀_gt
    have hu₀_nn : 0 ≤ u₀ := div_nonneg (by positivity) (hden_max.trans_le hden_r).le
    have hu₀_le : u₀ ≤ (m₁ * m₀ + 2 * r_max) / (m₀ - r_max) :=
      div_le_div₀ (by positivity) (by linarith) hden_max hden_r
    have hstep : 2 * u₀ * (1 + u₀) ≤
        2 * ((m₁ * m₀ + 2 * r_max) / (m₀ - r_max)) *
          (1 + (m₁ * m₀ + 2 * r_max) / (m₀ - r_max)) := by nlinarith
    exact hstep.trans (hquad.trans hden_r)
  obtain ⟨Ωtilde, hΩt_mem, hΩt_min, hΩt_uniq, hΩt_err, hΩt_het, hΩt_kkt⟩ :=
    lemma_0_4_minimizer hS hsupp heig hmin hlam_pos.le hmu_pos.le hmu_sc hr_le_ε hquad_r
  refine ⟨⟨Ωtilde, ⟨hΩt_mem, hΩt_min⟩, fun Ω' ⟨h1, h2⟩ ↦ hΩt_uniq Ω' h1 h2⟩,
    fun Ωhat hΩhat_mem hΩhat_min ↦ ?_⟩
  have hEq : Ωhat = Ωtilde := hΩt_uniq Ωhat hΩhat_mem hΩhat_min
  subst hEq
  have hKKT_E : ∀ l : ι, ∀ p ∈ E, (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
      (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 +
      mu * hetPenaltyGrad Ωhat l p.1 p.2 = 0 := fun l p hp ↦ by
    rw [pdwDualZ_apply, ite_eq_left hp]; exact hΩt_kkt l p hp
  have hKKT_Ec : ∀ l : ι, ∀ p ∈ Eᶜ, (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
      (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 = 0 := fun l p hp ↦ by
    have hnot : p ∉ E := Finset.mem_compl.mp hp
    rw [pdwDualZ_apply, ite_eq_right hnot]
    simp only [Matrix.add_apply, Matrix.neg_apply]
    field_simp [hlam_pos.ne', hL_pos.ne']; ring
  have herr_l : ∀ l : ι,
      Matrix.entryMaxNorm (Ωhat l - Ω₀ l) ≤ 2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta :=
    fun l ↦ (hΩt_err l).trans (hr_fun_le l)
  have hR_le : ∀ l : ι, Matrix.entryMaxNorm (invRemainder (Ω₀ l) (Ωhat l - Ω₀ l)) ≤ delta := by
    intro l
    have hΩ₀l := (arePosDef_iff Ω₀).mp hpd l
    have hΔ_sym : (Ωhat l - Ω₀ l).IsHermitian :=
      (((arePosDef_iff Ωhat).mp ((mem_supNormSupportPosDefBall_iff).mp hΩhat_mem).1 l).isHermitian
        ).sub hΩ₀l.isHermitian
    have hΔ_supp : HasSupportIn (Ωhat l - Ω₀ l) E := by
      rw [hasSupportIn_iff]; intro i j hij
      have h1 := (hasSupportIn_iff (Ωhat l) E).mp
        (((mem_supNormSupportPosDefBall_iff).mp hΩhat_mem).2.1 l) i j hij
      have h2 := not_not.mp (((hasCommonSupport_iff Ω₀ E).mp hsupp l i j).not.mp hij)
      simp [h1, h2]
    have hΔ_norm3 : Matrix.entryMaxNorm (Ωhat l - Ω₀ l) ≤
        1 / (3 * (maxRowCard E : ℝ) * kappaSigma (Ω₀ l)⁻¹) :=
      (((mem_supNormBall_iff).mp ((mem_supNormSupportPosDefBall_iff).mp hΩhat_mem).2.2 l).trans
        ((div_le_div_of_nonneg_right ((constC1_le (fun k ↦ (Ω₀ k)⁻¹) E l).trans
          (min_le_left _ _)) hd_pos.le).trans_eq (by ring)))
    have hrem := entryMaxNorm_invRemainder_le hΩ₀l hΔ_sym hΔ_supp hΔ_norm3
    have hκη_pos := kappaEta_pos hΩ₀l.inv hE
    have hkSig_pos := kappaSigma_pos hΩ₀l.inv
    have hκη_le : kappaEta (Ω₀ l)⁻¹ E ≤ κsup :=
      Finset.le_sup' (fun k ↦ kappaEta (Ω₀ k)⁻¹ E) (Finset.mem_univ l)
    have hC₁_r : constC1 (fun k ↦ (Ω₀ k)⁻¹) E ≤
        1 / (3 * (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E) :=
      (constC1_le (fun k ↦ (Ω₀ k)⁻¹) E l).trans (min_le_right _ _)
    have hΔ_second : Matrix.entryMaxNorm (Ωhat l - Ω₀ l) ≤
        1 / (3 * (maxRowCard E : ℝ) * (1 + 8 / α) * (kappaSigma (Ω₀ l)⁻¹) ^ 3 *
          kappaEta (Ω₀ l)⁻¹ E) := by
      have h1 : (1 + 8 / α) * (2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta) ≤
          constC1 (fun k ↦ (Ω₀ k)⁻¹) E / (maxRowCard E : ℝ) := by
        calc (1 + 8 / α) * (2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta)
            ≤ (1 + 8 / α) * r_max :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hκη_le (by norm_num)) h18_pos.le) hdelta_pos.le)
                h18_pos.le
          _ ≤ ε := hrmax_scaled
      have heq_div : 1 / (3 * (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E) /
          (maxRowCard E : ℝ) = (1 + 8 / α) * (1 / (3 * (maxRowCard E : ℝ) * (1 + 8 / α) *
            (kappaSigma (Ω₀ l)⁻¹) ^ 3 * kappaEta (Ω₀ l)⁻¹ E)) := by
        field_simp [hd_pos.ne', h18_pos.ne', hkSig_pos.ne', hκη_pos.ne']
      have h2 := le_of_mul_le_mul_left
        (h1.trans ((div_le_div_of_nonneg_right hC₁_r hd_pos.le).trans_eq heq_div)) h18_pos
      exact (herr_l l).trans h2
    have hsq : (Matrix.entryMaxNorm (Ωhat l - Ω₀ l)) ^ 2 ≤
        (2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta) *
          (1 / (3 * (maxRowCard E : ℝ) * (1 + 8 / α) * (kappaSigma (Ω₀ l)⁻¹) ^ 3 *
            kappaEta (Ω₀ l)⁻¹ E)) := by
      rw [sq]
      exact mul_le_mul (herr_l l) hΔ_second (Matrix.entryMaxNorm_nonneg _) (by positivity)
    calc Matrix.entryMaxNorm (invRemainder (Ω₀ l) (Ωhat l - Ω₀ l))
        ≤ (3 / 2) * (maxRowCard E : ℝ) * (Matrix.entryMaxNorm (Ωhat l - Ω₀ l)) ^ 2 *
            (kappaSigma (Ω₀ l)⁻¹) ^ 3 := hrem
      _ ≤ (3 / 2) * (maxRowCard E : ℝ) *
            ((2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta) *
              (1 / (3 * (maxRowCard E : ℝ) * (1 + 8 / α) * (kappaSigma (Ω₀ l)⁻¹) ^ 3 *
                kappaEta (Ω₀ l)⁻¹ E))) * (kappaSigma (Ω₀ l)⁻¹) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      _ = delta := by field_simp [hd_pos.ne', h18_pos.ne', hkSig_pos.ne', hκη_pos.ne']
  have hdual : ∀ l : ι, ∀ p ∈ Eᶜ, |pdwDualZ S Ωhat E lam l p.1 p.2| < 1 := by
    intro l p hp
    let Cl : Matrix V V ℝ := (lam / (Fintype.card ι : ℝ)) • pdwDualZ S Ωhat E lam l +
      mu • restrictMat E (Matrix.of fun i j ↦ hetPenaltyGrad Ωhat l i j)
    have hΔ_supp : HasSupportIn (Ωhat l - Ω₀ l) E := by
      rw [hasSupportIn_iff]; intro i j hij
      have h1 := (hasSupportIn_iff (Ωhat l) E).mp
        (((mem_supNormSupportPosDefBall_iff).mp hΩhat_mem).2.1 l) i j hij
      have h2 := not_not.mp (((hasCommonSupport_iff Ω₀ E).mp hsupp l i j).not.mp hij)
      simp [h1, h2]
    have hKKT_all : -(Ω₀ l + (Ωhat l - Ω₀ l))⁻¹ + S l + Cl = 0 := by
      ext i j
      rw [add_sub_cancel]
      simp only [Cl, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, restrictMat_apply, Matrix.of_apply]
      by_cases hij : (i, j) ∈ E
      · rw [ite_eq_left hij]
        simpa [Matrix.add_apply, Matrix.neg_apply, add_assoc] using hKKT_E l (i, j) hij
      · rw [ite_eq_right hij, mul_zero, add_zero]
        simpa [Matrix.add_apply, Matrix.neg_apply] using hKKT_Ec l (i, j) (Finset.mem_compl.mpr hij)
    have hC_bound := abs_entry_compl_le_of_edgeHessian_pdw ((arePosDef_iff Ω₀).mp hpd l).inv
      hΔ_supp (invRemainder_pdw_residual (Ω₀ l) (Ωhat l - Ω₀ l) (S l) Cl ▸ hKKT_all)
      (hIrrep_l l) hp
    have hCE_le : Matrix.entryMaxNorm (restrictMat E Cl) ≤ lam / (Fintype.card ι : ℝ) + mu := by
      rw [Matrix.entryMaxNorm_le_iff]; refine ⟨by positivity, fun i j ↦ ?_⟩
      rw [restrictMat_apply]
      by_cases hij : (i, j) ∈ E
      · rw [ite_eq_left hij]
        dsimp only [Cl]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, restrictMat_apply,
          Matrix.of_apply, ite_eq_left hij, pdwDualZ_apply]
        have hZ1 : |meanSignSubgrad Ωhat i j| ≤ 1 := by
          rw [meanSignSubgrad_apply]; split_ifs <;> norm_num
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) hZ1
        · rw [abs_mul, abs_of_pos hmu_pos]
          exact mul_le_of_le_one_right hmu_pos.le (hΩt_het l (i, j) hij)
      · rw [ite_eq_right hij, abs_zero]; positivity
    have hC_p : Cl p.1 p.2 = (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 := by
      dsimp only [Cl]
      simp [restrictMat_apply, Finset.mem_compl.mp hp]
    rw [hC_p, abs_mul, abs_of_pos (div_pos hlam_pos hL_pos)] at hC_bound
    have hsum_le : (1 - α) * (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) +
          Matrix.entryMaxNorm (invRemainder (Ω₀ l) (Ωhat l - Ω₀ l)) +
          Matrix.entryMaxNorm (restrictMat E Cl)) +
          Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) +
          Matrix.entryMaxNorm (invRemainder (Ω₀ l) (Ωhat l - Ω₀ l)) ≤
        (1 - α) * (delta + delta + (lam / (Fintype.card ι : ℝ) + mu)) + delta + delta :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hW l) (hR_le l))
        hCE_le) (sub_nonneg.mpr hα_le)) (hW l)) (hR_le l)
    have hmu_b1 : mu < α * lam / ((2 - α) * (Fintype.card ι : ℝ)) := by
      rw [mglassoMuBound_def] at hmu_lt; exact hmu_lt.trans_le (min_le_left _ _)
    have h2α : 0 < 2 - α := by linarith only [hα_le]
    have hmu_mul : (2 - α) * mu < α * (lam / (Fintype.card ι : ℝ)) := by
      have h := (lt_div_iff₀ (mul_pos h2α hL_pos)).mp hmu_b1
      rw [mul_div_assoc', lt_div_iff₀ hL_pos]; linarith only [h]
    have hdelta_eq : delta = (α / 8) * (lam / (Fintype.card ι : ℝ) + mu) := by
      field_simp [hα_pos.ne'] at hpen_eq ⊢; linarith only [hpen_eq]
    have hcomb_eq : (1 - α) * (delta + delta + (lam / (Fintype.card ι : ℝ) + mu)) +
          delta + delta =
        (1 - α / 2 - α ^ 2 / 4) * (lam / (Fintype.card ι : ℝ) + mu) := by
      rw [hdelta_eq]; ring
    have hcoef_pos : 0 < 1 - α / 2 - α ^ 2 / 4 := by nlinarith only [hα_pos, hα_le]
    have hsum_lt : (2 - α) * (lam / (Fintype.card ι : ℝ) + mu) <
        2 * (lam / (Fintype.card ι : ℝ)) := by linarith only [hmu_mul]
    have hstrict : (1 - α / 2 - α ^ 2 / 4) * (lam / (Fintype.card ι : ℝ) + mu) <
        lam / (Fintype.card ι : ℝ) := by
      have hstep1 : (1 - α / 2 - α ^ 2 / 4) * ((2 - α) * (lam / (Fintype.card ι : ℝ) + mu)) <
          (1 - α / 2 - α ^ 2 / 4) * (2 * (lam / (Fintype.card ι : ℝ))) :=
        mul_lt_mul_of_pos_left hsum_lt hcoef_pos
      have hstep2 : (1 - α / 2 - α ^ 2 / 4) * 2 < 2 - α := by nlinarith only [hα_pos]
      have hstep3 : (1 - α / 2 - α ^ 2 / 4) * (2 * (lam / (Fintype.card ι : ℝ))) <
          (2 - α) * (lam / (Fintype.card ι : ℝ)) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hstep2 (div_pos hlam_pos hL_pos)
      have hprod : (2 - α) * ((1 - α / 2 - α ^ 2 / 4) * (lam / (Fintype.card ι : ℝ) + mu)) <
          (2 - α) * (lam / (Fintype.card ι : ℝ)) := by
        calc (2 - α) * ((1 - α / 2 - α ^ 2 / 4) * (lam / (Fintype.card ι : ℝ) + mu))
            = (1 - α / 2 - α ^ 2 / 4) * ((2 - α) * (lam / (Fintype.card ι : ℝ) + mu)) := by ring
          _ < (1 - α / 2 - α ^ 2 / 4) * (2 * (lam / (Fintype.card ι : ℝ))) := hstep1
          _ < (2 - α) * (lam / (Fintype.card ι : ℝ)) := hstep3
      exact lt_of_mul_lt_mul_left hprod h2α.le
    have hlt_lam : lam / (Fintype.card ι : ℝ) * |pdwDualZ S Ωhat E lam l p.1 p.2| <
        lam / (Fintype.card ι : ℝ) * 1 := by
      calc lam / (Fintype.card ι : ℝ) * |pdwDualZ S Ωhat E lam l p.1 p.2|
          ≤ (1 - α) * (Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) +
              Matrix.entryMaxNorm (invRemainder (Ω₀ l) (Ωhat l - Ω₀ l)) +
              Matrix.entryMaxNorm (restrictMat E Cl)) +
              Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) +
              Matrix.entryMaxNorm (invRemainder (Ω₀ l) (Ωhat l - Ω₀ l)) := hC_bound
        _ ≤ (1 - α) * (delta + delta + (lam / (Fintype.card ι : ℝ) + mu)) + delta + delta :=
            hsum_le
        _ = (1 - α / 2 - α ^ 2 / 4) * (lam / (Fintype.card ι : ℝ) + mu) := hcomb_eq
        _ < lam / (Fintype.card ι : ℝ) * 1 := by rw [mul_one]; exact hstrict
    exact lt_of_mul_lt_mul_left hlt_lam (div_pos hlam_pos hL_pos).le
  refine ⟨hKKT_E, hKKT_Ec, hΩt_het, hR_le, hdual, herr_l, fun l i j hsig_ij h0 ↦ ?_⟩
  have hdiff := (Matrix.abs_entry_le_entryMaxNorm (Ωhat l - Ω₀ l) i j).trans (herr_l l)
  rw [Matrix.sub_apply, h0, zero_sub, abs_neg] at hdiff
  exact hsig_ij.not_ge hdiff

/-- Repaired `r_max^(1/4)` corollary of `mglasso_pdw_deterministic`. -/
theorem mglasso_pdw_deterministic_repaired_rpow {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α delta lam mu : ℝ}
    (hS : ∀ l, (S l).IsHermitian) (hsupp : HasCommonSupport Ω₀ E)
    (heig : HasEigenvalueBounds Ω₀ L₁)
    (hIrrep : IsIrrepresentable (fun l ↦ (Ω₀ l)⁻¹) E α)
    (hsig : HasMinSignalStrength Ω₀ E)
    (hdelta_pos : 0 < delta)
    (hdelta_le : delta ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E /
      (2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
        Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E))
    (hlam_pos : 0 < lam) (hmu_pos : 0 < mu)
    (hmu_lt : mu < mglassoMuBound Ω₀ E L₁ α lam)
    (hpen_eq : mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta)
    (hW : ∀ l, Matrix.entryMaxNorm (S l - (Ω₀ l)⁻¹) ≤ delta)
    (hrep :
      let hE := nonempty_of_hasCommonSupport_arePosDef hsupp (arePosDef_of_hasEigenvalueBounds heig)
      let r_max := 2 * (Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E) *
        (1 + 8 / α) * delta
      let m₁ := Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
        E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|
      m₁ + (m₁ + 2) * r_max ^ ((3 : ℝ) / 4) ≤
        (-1 + Real.sqrt (1 + 2 * r_max ^ ((1 : ℝ) / 4))) / 2) :
    let ε := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
    (∃! Ωhat : ι → Matrix V V ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E ε ∧
        IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωhat) ∧
    ∀ Ωhat : ι → Matrix V V ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E ε →
      IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωhat →
      (∀ l : ι, ∀ p ∈ E,
        (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 +
          mu * hetPenaltyGrad Ωhat l p.1 p.2 = 0) ∧
      (∀ l : ι, ∀ p ∈ Eᶜ,
        (-(Ωhat l)⁻¹ + S l) p.1 p.2 +
          (lam / (Fintype.card ι : ℝ)) * pdwDualZ S Ωhat E lam l p.1 p.2 = 0) ∧
      (∀ l : ι, ∀ p ∈ E, |hetPenaltyGrad Ωhat l p.1 p.2| ≤ 1) ∧
      (∀ l : ι, Matrix.entryMaxNorm (invRemainder (Ω₀ l) (Ωhat l - Ω₀ l)) ≤ delta) ∧
      (∀ l : ι, ∀ p ∈ Eᶜ, |pdwDualZ S Ωhat E lam l p.1 p.2| < 1) ∧
      (∀ l : ι, Matrix.entryMaxNorm (Ωhat l - Ω₀ l) ≤
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta) ∧
      (∀ l : ι, ∀ i j : V,
        2 * kappaEta (Ω₀ l)⁻¹ E * (1 + 8 / α) * delta < |Ω₀ l i j| → Ωhat l i j ≠ 0) := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  obtain ⟨hα_pos, _, _⟩ := (isIrrepresentable_iff _ _ _).mp hIrrep
  have hd_pos : (0 : ℝ) < maxRowCard E :=
    Nat.cast_pos.mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).1
  have ⟨l₀⟩ := ‹Nonempty ι›; have ⟨p₀, hp₀⟩ := hE
  let κsup := Finset.univ.sup' Finset.univ_nonempty fun l ↦ kappaEta (Ω₀ l)⁻¹ E
  have hκsup_pos : 0 < κsup := (kappaEta_pos ((arePosDef_iff Ω₀).mp hpd l₀).inv hE).trans_le
    (Finset.le_sup' (fun l ↦ kappaEta (Ω₀ l)⁻¹ E) (Finset.mem_univ l₀))
  let r_max := 2 * κsup * (1 + 8 / α) * delta
  have hr_pos : 0 < r_max := by positivity
  have hrmax_le_ε : r_max ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ) := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (maxRowCard E : ℝ) * (1 + 8 / α) ^ 2 *
      κsup)).mp hdelta_le
    have h18_ge : 1 ≤ 1 + 8 / α := le_add_of_nonneg_right (by positivity)
    have hsc : (1 + 8 / α) * r_max ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ) := by
      rw [le_div_iff₀ hd_pos]; dsimp only [r_max]; nlinarith
    exact (le_mul_of_one_le_left hr_pos.le h18_ge).trans hsc
  have hr_sig : r_max + r_max ^ ((1 : ℝ) / 4) < E.inf' hE fun p ↦ |meanMat Ω₀ p.1 p.2| :=
    (add_le_add hrmax_le_ε (Real.rpow_le_rpow hr_pos.le hrmax_le_ε (by norm_num))).trans_lt
      ((Finset.lt_inf'_iff hE).mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).2)
  have hm₁_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun l : ι ↦
      E.sup' hE fun p ↦ |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| :=
    (div_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      ((Finset.le_sup' (fun p : V × V ↦
        |Ω₀ l₀ p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) hp₀).trans
        (Finset.le_sup' (fun l : ι ↦ E.sup' hE fun p ↦
          |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2|) (Finset.mem_univ l₀)))
  exact mglasso_pdw_deterministic hS hsupp heig hIrrep hsig hdelta_pos hdelta_le hlam_pos hmu_pos
    hmu_lt hpen_eq hW (quad_bound_of_repaired_rpow hr_pos hm₁_nn hr_sig hrep)

end DeterministicPDW

end Papers.arxiv_2607_23577
