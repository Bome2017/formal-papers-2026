module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Mayr, Amira Meddah, Irene Tubikanec,
   "Stochastic compliance/evasion dynamics in tax models: a piecewise deterministic Markov
   process approach", arXiv:2605.23919 (v1), https://arxiv.org/abs/2605.23919. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23919.DeterministicModel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Basic
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Global Flow and Conservation Laws of the Deterministic Tax Evasion ODE

This module formalizes the analytical properties of the $n \times m$-dimensional kinetic tax
evasion ODE (`\eqref{population_eq}`) stated in Section 2 of Mayr, Meddah,
and Tubikanec (`arXiv:2605.23919v1`):

- `positiveMassSet`, `isOpen_positiveMassSet`, `isCompact_taxSimplex`: open domain
  $\{x \in \mathbb{R}^{n \times m} \mid \sum_{j,\alpha} x_j^\alpha > 0\}$ where the vector field
  is $C^1$, and compactness of the simplex $\mathcal{X}$.
- `contDiffOn_taxVectorField`: $C^1$-regularity of `taxVectorField` on `positiveMassSet`.
- `existsUnique_taxFlow`, `taxFlow`, `taxFlow_mem_taxSimplex`, `totalPopulation_taxFlow`:
  Property 1 and Property 2, establishing global forward
  existence, uniqueness, non-negativity invariance, and total population conservation on
  $[0, \infty)$.
- `globalIncome_taxFlow`, `sectorPopulation_taxFlow`: Property 3 and
  Section 4 (`main.tex:468`), proving conservation of global population income
  $\mu(x(t)) = \mu(x_0)$ and evasion-sector shares $\sum_j x_j^\alpha(t) = \sum_j x_{0j}^\alpha$
  for all $t \ge 0$.
- `continuousOn_taxFlow_time`, `continuousOn_taxFlow_uncurry`: time continuity and joint
  continuity of $(t, x_0) \mapsto \phi(t, x_0)$ on $[0, \infty) \times \mathcal{X}$.
- `SameSectorRatioAndIncome`, `taxFlow_stationary_of_tendsto`, `EmpiricalODEStationarity`:
  Property 4, proving that any limit point of `taxFlow` as $t \to +\infty$ is a
  stationary equilibrium in $\mathcal{X}$ preserving global income and sector shares, and
  formalizing convergence to a common stationary state $x^* \in \mathcal{X}$ from initial states
  sharing evasion-sector ratios across income classes and initial average income.

## Source correspondence

* `main.tex` (`arXiv:2605.23919v1`):
  * Section 2:
    * Property 1: `existsUnique_taxFlow`, `taxFlow`, `taxFlow_zero`,
      `taxFlow_hasDerivAt`, `taxFlow_add`, `continuousOn_taxFlow_time`,
      `continuousOn_taxFlow_uncurry`.
    * Property 2: `taxFlow_mem_taxSimplex`, `totalPopulation_taxFlow`.
    * Property 3: `globalIncome_taxFlow`.
    * Property 4: `SameSectorRatioAndIncome`, `taxFlow_stationary_of_tendsto`,
      `EmpiricalODEStationarity`.
  * Section 4 (`\label{PDMP_form}`, `main.tex:468`): `sectorPopulation_taxFlow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23919

open Finset Filter Set Topology

/-- Open positive-mass region
$\{x \in \mathbb{R}^{n \times m} \mid \sum_{j,\alpha} x_j^\alpha > 0\}$ on which the
redistribution denominator $\sum_{i,\nu} x_i^\nu$ does not vanish. -/
def positiveMassSet (n m : ℕ) : Set (TaxState n m) :=
  {x : TaxState n m | 0 < totalPopulation x}

/-- Continuity of the total population linear functional on `TaxState n m`. -/
theorem continuous_totalPopulation {n m : ℕ} :
    Continuous (totalPopulation : TaxState n m → ℝ) := by
  let totLin : TaxState n m →L[ℝ] ℝ :=
    ∑ j : Fin n, ∑ α : Fin m,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) (j, α)
  have heq : (totalPopulation : TaxState n m → ℝ) = totLin := by
    ext x
    dsimp only [totLin]
    rw [totalPopulation_def]
    simp
  rw [heq]
  exact totLin.continuous

/-- The positive-mass region `positiveMassSet n m` is open in `TaxState n m`. -/
theorem isOpen_positiveMassSet {n m : ℕ} : IsOpen (positiveMassSet n m) :=
  isOpen_lt continuous_const continuous_totalPopulation

/-- Every simplex state lies in the open positive-mass region `positiveMassSet n m`. -/
theorem taxSimplex_subset_positiveMassSet {n m : ℕ} :
    taxSimplex n m ⊆ positiveMassSet n m := by
  intro x hx
  change 0 < totalPopulation x
  rw [totalPopulation_eq_one_of_mem hx]
  exact zero_lt_one

/-- Compactness of the simplex state space `taxSimplex n m`. -/
theorem isCompact_taxSimplex {n m : ℕ} : IsCompact (taxSimplex n m) := by
  rw [taxSimplex_def]
  have hcont : Continuous
      (fun t : Convexity.StdSimplex ℝ (Fin n × Fin m) ↦ (t.weights : TaxState n m)) :=
    continuous_pi fun i ↦ Convexity.StdSimplex.continuous_weights_apply (R := ℝ) i
  exact isCompact_range hcont

/-- The ODE right-hand side `taxVectorField params` is $C^1$ on `positiveMassSet n m`. -/
theorem contDiffOn_taxVectorField {n m : ℕ} (params : TaxEconomy n m) :
    ContDiffOn ℝ 1 (taxVectorField params) (positiveMassSet n m) := by
  have hcoord : ∀ q : Fin n × Fin m, ContDiffOn ℝ 1 (fun x : TaxState n m ↦ x q)
      (positiveMassSet n m) := fun q ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) q).contDiff.contDiffOn
  have htot_eq : (totalPopulation : TaxState n m → ℝ) =
      fun x ↦ ∑ j : Fin n, ∑ α : Fin m, x (j, α) := by
    ext x
    exact totalPopulation_def x
  have htot : ContDiffOn ℝ 1 (totalPopulation : TaxState n m → ℝ) (positiveMassSet n m) := by
    rw [htot_eq]
    exact ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun α _ ↦ hcoord (j, α)
  have htot_ne : ∀ x ∈ positiveMassSet n m, totalPopulation x ≠ 0 :=
    fun x hx ↦ ne_of_gt hx
  refine contDiffOn_pi.mpr fun p ↦ ?_
  have hv_eq : (fun x : TaxState n m ↦ taxVectorField params x p) =
      fun x ↦ (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        (exchangeCoeff params p.1 p.2 h β l ϑ + redistributionTerm params p.1 p.2 h β l ϑ x) *
          x (h, β) * x (l, ϑ)) -
        x p * totalPopulation x := by
    ext x
    exact taxVectorField_def params x p
  rw [hv_eq]
  refine (ContDiffOn.sum fun h _ ↦ ContDiffOn.sum fun β _ ↦
    ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun ϑ _ ↦ ?_).sub
    ((hcoord p).mul htot)
  refine ((ContDiffOn.add contDiffOn_const ?_).mul (hcoord (h, β))).mul (hcoord (l, ϑ))
  have hred_eq : redistributionTerm params p.1 p.2 h β l ϑ =
      fun x ↦
        (params.p h l * params.S * effectiveTaxRate params l ϑ / totalPopulation x) *
          ((if hj : 0 < p.1.val then
              x (⟨p.1.val - 1, by omega⟩, p.2) / (params.r p.1 - params.r ⟨p.1.val - 1, by omega⟩)
            else 0) -
           (if hj : p.1.val + 1 < n then
              x (p.1, p.2) / (params.r ⟨p.1.val + 1, hj⟩ - params.r p.1)
            else 0)) +
        params.p h l * params.S * effectiveTaxRate params l ϑ *
          ((∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) /
            totalPopulation x) *
          ((if hh : h.val = p.1.val + 1 ∧ p.2 = β then 1 / (params.r h - params.r p.1) else 0) -
           (if hh : h = p.1 ∧ p.2 = β ∧ 0 < p.1.val then
              1 / (params.r h - params.r ⟨p.1.val - 1, by omega⟩) else 0)) := by
    ext x
    exact redistributionTerm_def params p.1 p.2 h β l ϑ x
  rw [hred_eq]
  have hunif : ContDiffOn ℝ 1 (fun x : TaxState n m ↦
      (if hj : 0 < p.1.val then
        x (⟨p.1.val - 1, by omega⟩, p.2) / (params.r p.1 - params.r ⟨p.1.val - 1, by omega⟩)
      else 0) -
      (if hj : p.1.val + 1 < n then
        x (p.1, p.2) / (params.r ⟨p.1.val + 1, hj⟩ - params.r p.1)
      else 0)) (positiveMassSet n m) := by
    refine ContDiffOn.sub ?_ ?_
    · by_cases hj : 0 < p.1.val
      · simp only [hj, ↓reduceDIte]
        exact (hcoord _).div_const _
      · simp only [hj, ↓reduceDIte]
        exact contDiffOn_const
    · by_cases hj : p.1.val + 1 < n
      · simp only [hj, ↓reduceDIte]
        exact (hcoord _).div_const _
      · simp only [hj, ↓reduceDIte]
        exact contDiffOn_const
  have hnonRich : ContDiffOn ℝ 1 (fun x : TaxState n m ↦
      ∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0)
      (positiveMassSet n m) := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    by_cases hi : i.val + 1 < n
    · simp only [hi, ↓reduceIte]
      exact ContDiffOn.sum fun ν _ ↦ hcoord (i, ν)
    · simp only [hi, ↓reduceIte]
      exact contDiffOn_const
  exact ((contDiffOn_const.div htot htot_ne).mul hunif).add
    ((contDiffOn_const.mul (hnonRich.div htot htot_ne)).mul contDiffOn_const)

private lemma hasDerivAt_negSq (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * min u 0) u := by
      have h1 := hasDerivAt_pow 2 u
      have hmin : min u 0 = u := min_eq_left hu.le
      simpa [hmin] using h1
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with x (hx : x < 0)
    simp [min_eq_left hx.le]
  · simp only [min_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (tendsto_norm_zero.mono_left nhdsWithin_le_nhds)
    simp only [zero_add, sub_zero, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, smul_eq_mul]
    rcases le_total t 0 with ht | ht
    · by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [min_eq_left ht, sq, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
    · rw [min_eq_right ht]
      simp
  · have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * min u 0) u := by
      have hmin : min u 0 = 0 := min_eq_right hu.le
      simpa [hmin] using hasDerivAt_const u (0 : ℝ)
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x)
    simp [min_eq_right hx.le]

private lemma min_zero_mul_self (u : ℝ) : min u 0 * u = (min u 0) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · rw [min_eq_left hu, sq]
  · rw [min_eq_right hu, zero_mul, sq, zero_mul]

private lemma neg_mul_nonneg_mul_pair {z c a b B : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hB : 0 ≤ B) :
    z * (c * (a * b)) ≤ c * B * (z ^ 2 + (min a 0) ^ 2 + (min b 0) ^ 2) := by
  have ha_decomp : a = max a 0 + min a 0 := by linarith [max_add_min a 0]
  have hb_decomp : b = max b 0 + min b 0 := by linarith [max_add_min b 0]
  have ha_pos_nonneg : 0 ≤ max a 0 := le_max_right a 0
  have hb_pos_nonneg : 0 ≤ max b 0 := le_max_right b 0
  have ha_pos_le : max a 0 ≤ B := max_le ((le_abs_self a).trans ha) hB
  have hb_pos_le : max b 0 ≤ B := max_le ((le_abs_self b).trans hb) hB
  have ha_neg_nonpos : min a 0 ≤ 0 := min_le_right a 0
  have hb_neg_nonpos : min b 0 ≤ 0 := min_le_right b 0
  have h1 : z * (c * (max a 0 * max b 0)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hz
      (mul_nonneg hc (mul_nonneg ha_pos_nonneg hb_pos_nonneg))
  have h2 : z * (c * (min a 0 * min b 0)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hz
      (mul_nonneg hc (mul_nonneg_of_nonpos_of_nonpos ha_neg_nonpos hb_neg_nonpos))
  have h3 : z * (c * (max a 0 * min b 0)) ≤ c * B * ((z ^ 2 + (min b 0) ^ 2) / 2) := by
    have hzb : z * min b 0 ≤ (z ^ 2 + (min b 0) ^ 2) / 2 := by
      nlinarith [sq_nonneg (z - min b 0)]
    have hcoeff : 0 ≤ c * max a 0 := mul_nonneg hc ha_pos_nonneg
    calc
      z * (c * (max a 0 * min b 0)) = (c * max a 0) * (z * min b 0) := by ring
      _ ≤ (c * max a 0) * ((z ^ 2 + (min b 0) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hzb hcoeff
      _ ≤ (c * B) * ((z ^ 2 + (min b 0) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_pos_le hc)
          (by positivity)
  have h4 : z * (c * (min a 0 * max b 0)) ≤ c * B * ((z ^ 2 + (min a 0) ^ 2) / 2) := by
    have hza : z * min a 0 ≤ (z ^ 2 + (min a 0) ^ 2) / 2 := by
      nlinarith [sq_nonneg (z - min a 0)]
    have hcoeff : 0 ≤ c * max b 0 := mul_nonneg hc hb_pos_nonneg
    calc
      z * (c * (min a 0 * max b 0)) = (c * max b 0) * (z * min a 0) := by ring
      _ ≤ (c * max b 0) * ((z ^ 2 + (min a 0) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hza hcoeff
      _ ≤ (c * B) * ((z ^ 2 + (min a 0) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_pos_le hc)
          (by positivity)
  have hexp : z * (c * (a * b)) =
      z * (c * (max a 0 * max b 0)) + z * (c * (min a 0 * min b 0)) +
      z * (c * (max a 0 * min b 0)) + z * (c * (min a 0 * max b 0)) := by
    conv_lhs => rw [ha_decomp, hb_decomp]
    ring
  have hnonneg_cB : 0 ≤ c * B := mul_nonneg hc hB
  have ha_nn : 0 ≤ c * B * ((min a 0) ^ 2 / 2) := mul_nonneg hnonneg_cB (by positivity)
  have hb_nn : 0 ≤ c * B * ((min b 0) ^ 2 / 2) := mul_nonneg hnonneg_cB (by positivity)
  linarith [show c * B * (z ^ 2 + (min a 0) ^ 2 + (min b 0) ^ 2) =
    c * B * ((z ^ 2 + (min b 0) ^ 2) / 2) + c * B * ((z ^ 2 + (min a 0) ^ 2) / 2) +
    c * B * ((min a 0) ^ 2 / 2) + c * B * ((min b 0) ^ 2 / 2) by ring]

private lemma neg_mul_nonneg_mul_triple {z c a b d B : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hd : |d| ≤ B) (hB : 0 ≤ B) :
    z * (c * (a * b * d)) ≤
      3 * c * B ^ 2 * (z ^ 2 + (min a 0) ^ 2 + (min b 0) ^ 2 + (min d 0) ^ 2) := by
  have hd_decomp : d = max d 0 + min d 0 := by linarith [max_add_min d 0]
  have hd_pos_nonneg : 0 ≤ max d 0 := le_max_right d 0
  have hd_pos_le : max d 0 ≤ B := max_le ((le_abs_self d).trans hd) hB
  have hpart1 : z * (c * (a * b * max d 0)) ≤
      (c * max d 0) * B * (z ^ 2 + (min a 0) ^ 2 + (min b 0) ^ 2) := by
    have heq : z * (c * (a * b * max d 0)) = z * ((c * max d 0) * (a * b)) := by ring
    rw [heq]
    exact neg_mul_nonneg_mul_pair hz (mul_nonneg hc hd_pos_nonneg) ha hb hB
  have hpart1' : (c * max d 0) * B * (z ^ 2 + (min a 0) ^ 2 + (min b 0) ^ 2) ≤
      c * B ^ 2 * (z ^ 2 + (min a 0) ^ 2 + (min b 0) ^ 2) := by
    have h1 : (c * max d 0) * B ≤ c * B ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_pos_le hc) hB
      linarith [show c * B * B = c * B ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h1
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  have hab_abs : |a * b| ≤ B ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ha hb (abs_nonneg b) hB
  have hpart2 : z * (c * (a * b * min d 0)) ≤ c * B ^ 2 * (z ^ 2 + (min d 0) ^ 2) := by
    have hzd : z * min d 0 ≤ z ^ 2 + (min d 0) ^ 2 := by
      nlinarith [sq_nonneg (z - min d 0)]
    have hzd_nonneg : 0 ≤ z * min d 0 := mul_nonneg_of_nonpos_of_nonpos hz (min_le_right d 0)
    calc
      z * (c * (a * b * min d 0)) = c * (a * b) * (z * min d 0) := by ring
      _ ≤ c * B ^ 2 * (z * min d 0) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((le_abs_self (a * b)).trans hab_abs) hc) hzd_nonneg
      _ ≤ c * B ^ 2 * (z ^ 2 + (min d 0) ^ 2) :=
        mul_le_mul_of_nonneg_left hzd (mul_nonneg hc (sq_nonneg B))
  have hexp : z * (c * (a * b * d)) =
      z * (c * (a * b * max d 0)) + z * (c * (a * b * min d 0)) := by
    conv_lhs => rw [hd_decomp]
    ring
  have hcB2 : 0 ≤ c * B ^ 2 := mul_nonneg hc (sq_nonneg B)
  have hnn_a : 0 ≤ c * B ^ 2 * (min a 0) ^ 2 := mul_nonneg hcB2 (sq_nonneg _)
  have hnn_b : 0 ≤ c * B ^ 2 * (min b 0) ^ 2 := mul_nonneg hcB2 (sq_nonneg _)
  have hnn_d : 0 ≤ c * B ^ 2 * (min d 0) ^ 2 := mul_nonneg hcB2 (sq_nonneg _)
  have hnn_z : 0 ≤ c * B ^ 2 * z ^ 2 := mul_nonneg hcB2 (sq_nonneg _)
  linarith [show 3 * c * B ^ 2 * (z ^ 2 + (min a 0) ^ 2 + (min b 0) ^ 2 + (min d 0) ^ 2) =
    c * B ^ 2 * (z ^ 2 + (min a 0) ^ 2 + (min b 0) ^ 2) +
    c * B ^ 2 * (z ^ 2 + (min d 0) ^ 2) +
    c * B ^ 2 * z ^ 2 + 2 * c * B ^ 2 * (min a 0) ^ 2 +
    2 * c * B ^ 2 * (min b 0) ^ 2 + 2 * c * B ^ 2 * (min d 0) ^ 2 by ring]

private lemma exchangeCoeff_nonneg_of_ne {n m : ℕ} (params : TaxEconomy n m)
    {j h : Fin n} {α β : Fin m} {l : Fin n} {ϑ : Fin m} (hne : (h, β) ≠ (j, α)) :
    0 ≤ exchangeCoeff params j α h β l ϑ := by
  rw [exchangeCoeff_def]
  by_cases hαβ : α = β
  · subst hαβ
    have hjh : j ≠ h := fun h' ↦ hne (Prod.ext h'.symm rfl)
    simp only [↓reduceIte, hjh]
    have h1 : 0 ≤ if j.val + 1 = h.val then downwardRate params h l ϑ else 0 := by
      split_ifs
      · exact downwardRate_nonneg params h l ϑ
      · exact le_rfl
    have h2 : 0 ≤ if j.val = h.val + 1 then upwardRate params h α l else 0 := by
      split_ifs
      · exact upwardRate_nonneg params h α l
      · exact le_rfl
    linarith
  · simp [hαβ]

private lemma bdryCorr_nonneg_of_ne {n m : ℕ} (params : TaxEconomy n m)
    {j h : Fin n} {α β : Fin m} (hne : (h, β) ≠ (j, α)) :
    0 ≤ (if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) -
      (if hh : h = j ∧ α = β ∧ 0 < j.val then
        1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) := by
  have h2 : (if hh : h = j ∧ α = β ∧ 0 < j.val then
      1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) = 0 := by
    by_cases hh : h = j ∧ α = β ∧ 0 < j.val
    · exfalso; exact hne (Prod.ext hh.1 hh.2.1.symm)
    · simp [hh]
  rw [h2, sub_zero]
  by_cases hh : h.val = j.val + 1 ∧ α = β
  · simp only [hh, and_self, ↓reduceDIte]
    have hden : 0 < params.r h - params.r j :=
      sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))
    exact div_nonneg zero_le_one hden.le
  · simp [hh]

private lemma exists_negPart_drift_bound {n m : ℕ} (params : TaxEconomy n m) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : TaxState n m, totalPopulation x = 1 →
      (∀ i ν, |x (i, ν)| ≤ B) →
      ∑ j : Fin n, ∑ α : Fin m, 2 * min (x (j, α)) 0 * taxVectorField params x (j, α) ≤
        K * ∑ j : Fin n, ∑ α : Fin m, (min (x (j, α)) 0) ^ 2 := by
  have hnm_nn : (0 : ℝ) ≤ (n * m : ℕ) := Nat.cast_nonneg _
  have h_pt : ∀ (j : Fin n) (α : Fin m),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : TaxState n m, totalPopulation x = 1 →
        (∀ i ν, |x (i, ν)| ≤ B) →
        2 * min (x (j, α)) 0 * taxVectorField params x (j, α) ≤
          C * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
    intro j α
    have h_term : ∀ (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ x : TaxState n m, totalPopulation x = 1 →
          (∀ i ν, |x (i, ν)| ≤ B) →
          2 * min (x (j, α)) 0 *
            ((exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
              x (h, β) * x (l, ϑ)) ≤
            c * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
      intro h β l ϑ
      by_cases heq : (h, β) = (j, α)
      · rcases Prod.mk.inj heq with ⟨hj_eq, hβ_eq⟩
        subst hj_eq hβ_eq
        let M_ex : ℝ := |exchangeCoeff params h β h β l ϑ|
        let taxRev : ℝ := params.p h l * params.S * effectiveTaxRate params l ϑ
        let gapPrev : ℝ := if hj : 0 < h.val then
          1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0
        let gapNext : ℝ := if hj : h.val + 1 < n then
          1 / (params.r ⟨h.val + 1, hj⟩ - params.r h) else 0
        let M_red : ℝ := taxRev * (B * gapPrev + B * gapNext +
          (n * m : ℕ) * B * gapPrev)
        have htax_nonneg : 0 ≤ taxRev :=
          mul_nonneg (mul_nonneg (params.p_nonneg h l) params.S_pos.le)
            (effectiveTaxRate_nonneg params l ϑ)
        have hgapPrev_nn : 0 ≤ gapPrev := by
          dsimp only [gapPrev]
          split_ifs
          · exact div_nonneg zero_le_one
              (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
          · exact le_rfl
        have hgapNext_nn : 0 ≤ gapNext := by
          dsimp only [gapNext]
          split_ifs
          · exact div_nonneg zero_le_one
              (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
          · exact le_rfl
        have hM_red_nn : 0 ≤ M_red := by dsimp only [M_red]; positivity
        refine ⟨2 * (M_ex + M_red) * B, by positivity, fun x htot hxB ↦ ?_⟩
        have hmul_self : 2 * min (x (h, β)) 0 *
            ((exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
              x (h, β) * x (l, ϑ)) =
            2 * ((exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
              x (l, ϑ)) * (min (x (h, β)) 0) ^ 2 := by
          have hs := min_zero_mul_self (x (h, β))
          calc
            2 * min (x (h, β)) 0 *
                ((exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
                  x (h, β) * x (l, ϑ))
              = 2 * ((exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
                  x (l, ϑ)) * (min (x (h, β)) 0 * x (h, β)) := by ring
            _ = 2 * ((exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
                  x (l, ϑ)) * (min (x (h, β)) 0) ^ 2 := by rw [hs]
        rw [hmul_self]
        have hred_abs : |redistributionTerm params h β h β l ϑ x| ≤ M_red := by
          rw [redistributionTerm_def]
          dsimp only
          rw [htot, div_one, div_one]
          have h1 : |(if hj : 0 < h.val then
              x (⟨h.val - 1, by omega⟩, β) / (params.r h - params.r ⟨h.val - 1, by omega⟩)
            else 0)| ≤ B * gapPrev := by
            by_cases hj : 0 < h.val
            · simp only [hj, ↓reduceDIte, gapPrev, one_div, abs_div]
              have hden : 0 < params.r h - params.r ⟨h.val - 1, by omega⟩ :=
                sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))
              rw [abs_of_pos hden, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (hxB _ _) (inv_nonneg.mpr hden.le)
            · simp [hj, gapPrev]
          have h2 : |(if hj : h.val + 1 < n then
              x (h, β) / (params.r ⟨h.val + 1, hj⟩ - params.r h) else 0)| ≤ B * gapNext := by
            by_cases hj : h.val + 1 < n
            · simp only [hj, ↓reduceDIte, gapNext, one_div, abs_div]
              have hden : 0 < params.r ⟨h.val + 1, hj⟩ - params.r h :=
                sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))
              rw [abs_of_pos hden, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (hxB _ _) (inv_nonneg.mpr hden.le)
            · simp [hj, gapNext]
          have h3 : |∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0| ≤
              (n * m : ℕ) * B := by
            calc
              |∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0|
                ≤ ∑ i : Fin n, |if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0| :=
                  abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : Fin n, (m : ℝ) * B := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  split_ifs
                  · calc
                      |∑ ν : Fin m, x (i, ν)| ≤ ∑ ν : Fin m, |x (i, ν)| :=
                        abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _ν : Fin m, B := Finset.sum_le_sum fun ν _ ↦ hxB i ν
                      _ = (m : ℝ) * B := by simp
                  · simp only [abs_zero]
                    positivity
              _ = (n * m : ℕ) * B := by simp [Nat.cast_mul, mul_assoc]
          have h4 : |(if hh : h.val = h.val + 1 ∧ β = β then
              1 / (params.r h - params.r h) else 0) -
              (if hh : h = h ∧ β = β ∧ 0 < h.val then
                1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0)| ≤ gapPrev := by
            by_cases hj : 0 < h.val
            · have hden : 0 < params.r h - params.r ⟨h.val - 1, by omega⟩ :=
                sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))
              have h1' : (if hh : h.val = h.val + 1 ∧ β = β then
                  1 / (params.r h - params.r h) else 0) = 0 := dite_eq_right (by omega)
              have h2' : (if hh : h = h ∧ β = β ∧ 0 < h.val then
                  1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0) =
                  1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) := dite_eq_left ⟨rfl, rfl, hj⟩
              rw [h1', h2']
              simp only [hj, gapPrev, ↓reduceDIte, zero_sub, abs_neg, one_div, abs_inv,
                abs_of_pos hden, le_rfl]
            · simp [hj, gapPrev]
          have h5 : |taxRev *
              ((if hj : 0 < h.val then
                  x (⟨h.val - 1, by omega⟩, β) / (params.r h - params.r ⟨h.val - 1, by omega⟩)
                else 0) -
               (if hj : h.val + 1 < n then
                  x (h, β) / (params.r ⟨h.val + 1, hj⟩ - params.r h)
                else 0))| ≤ taxRev * (B * gapPrev + B * gapNext) := by
            rw [abs_mul, abs_of_nonneg htax_nonneg]
            exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) htax_nonneg
          have h6 : |taxRev *
              (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) *
              ((if hh : h.val = h.val + 1 ∧ β = β then
                  1 / (params.r h - params.r h) else 0) -
               (if hh : h = h ∧ β = β ∧ 0 < h.val then
                  1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0))| ≤
              taxRev * ((n * m : ℕ) * B) * gapPrev := by
            rw [abs_mul, abs_mul, abs_of_nonneg htax_nonneg]
            exact mul_le_mul (mul_le_mul_of_nonneg_left h3 htax_nonneg) h4 (abs_nonneg _)
              (mul_nonneg htax_nonneg (by positivity))
          calc
            |taxRev * _ + taxRev * _ * _|
              ≤ |taxRev * _| + |taxRev * _ * _| := abs_add_le _ _
            _ ≤ taxRev * (B * gapPrev + B * gapNext) + taxRev * ((n * m : ℕ) * B) * gapPrev :=
                add_le_add h5 h6
            _ = M_red := by dsimp only [M_red]; ring
        have hcoeff_le :
            2 * ((exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
              x (l, ϑ)) ≤ 2 * (M_ex + M_red) * B := by
          have habs :
              |(exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
                x (l, ϑ)| ≤ (M_ex + M_red) * B := by
            rw [abs_mul]
            exact mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl hred_abs))
              (hxB l ϑ) (abs_nonneg _) (add_nonneg (abs_nonneg _) hM_red_nn)
          linarith [le_abs_self
            ((exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
              x (l, ϑ))]
        have hsq_le : (min (x (h, β)) 0) ^ 2 ≤
            ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
          have h1 : (min (x (h, β)) 0) ^ 2 ≤ ∑ ν : Fin m, (min (x (h, ν)) 0) ^ 2 :=
            Finset.single_le_sum (f := fun ν ↦ (min (x (h, ν)) 0) ^ 2)
              (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ β)
          have h2 : (∑ ν : Fin m, (min (x (h, ν)) 0) ^ 2) ≤
              ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 :=
            Finset.single_le_sum (f := fun i ↦ ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2)
              (fun i _ ↦ Finset.sum_nonneg fun ν _ ↦ sq_nonneg _) (Finset.mem_univ h)
          exact h1.trans h2
        calc
          2 * ((exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
              x (l, ϑ)) * (min (x (h, β)) 0) ^ 2
            ≤ (2 * (M_ex + M_red) * B) * (min (x (h, β)) 0) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
          _ ≤ (2 * (M_ex + M_red) * B) *
                ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
      · let c_ex : ℝ := exchangeCoeff params j α h β l ϑ
        let taxRev : ℝ := params.p h l * params.S * effectiveTaxRate params l ϑ
        let c_prev : ℝ := taxRev * (if hj : 0 < j.val then
          1 / (params.r j - params.r ⟨j.val - 1, by omega⟩) else 0)
        let c_self : ℝ := taxRev * (if hj : j.val + 1 < n then
          1 / (params.r ⟨j.val + 1, hj⟩ - params.r j) else 0)
        let bdry : ℝ :=
          (if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) -
          (if hh : h = j ∧ α = β ∧ 0 < j.val then
            1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0)
        let c_bdry : ℝ := taxRev * bdry
        have hc_ex : 0 ≤ c_ex := exchangeCoeff_nonneg_of_ne params heq
        have htax : 0 ≤ taxRev :=
          mul_nonneg (mul_nonneg (params.p_nonneg h l) params.S_pos.le)
            (effectiveTaxRate_nonneg params l ϑ)
        have hc_prev : 0 ≤ c_prev := by
          refine mul_nonneg htax ?_
          split_ifs with hj
          · exact div_nonneg zero_le_one
              (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
          · exact le_rfl
        have hc_self : 0 ≤ c_self := by
          refine mul_nonneg htax ?_
          split_ifs with hj
          · exact div_nonneg zero_le_one
              (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
          · exact le_rfl
        have hc_bdry : 0 ≤ c_bdry := mul_nonneg htax (bdryCorr_nonneg_of_ne params heq)
        refine ⟨2 * (3 * c_ex * B + 12 * c_prev * B ^ 2 + c_self * B ^ 2 +
            (n * m : ℕ) * (12 * c_bdry * B ^ 2)), by positivity, fun x htot hxB ↦ ?_⟩
        have hsq_mem : ∀ (i : Fin n) (ν : Fin m),
            (min (x (i, ν)) 0) ^ 2 ≤ ∑ i' : Fin n, ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2 := by
          intro i ν
          have h1 : (min (x (i, ν)) 0) ^ 2 ≤ ∑ ν' : Fin m, (min (x (i, ν')) 0) ^ 2 :=
            Finset.single_le_sum (f := fun ν' ↦ (min (x (i, ν')) 0) ^ 2)
              (fun ν' _ ↦ sq_nonneg _) (Finset.mem_univ ν)
          have h2 : (∑ ν' : Fin m, (min (x (i, ν')) 0) ^ 2) ≤
              ∑ i' : Fin n, ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2 :=
            Finset.single_le_sum (f := fun i' ↦ ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2)
              (fun i' _ ↦ Finset.sum_nonneg fun ν' _ ↦ sq_nonneg _) (Finset.mem_univ i)
          exact h1.trans h2
        have hz : min (x (j, α)) 0 ≤ 0 := min_le_right _ 0
        have hp_ex : min (x (j, α)) 0 * (c_ex * (x (h, β) * x (l, ϑ))) ≤
            3 * c_ex * B * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
          calc
            min (x (j, α)) 0 * (c_ex * (x (h, β) * x (l, ϑ)))
              ≤ c_ex * B * ((min (x (j, α)) 0) ^ 2 + (min (x (h, β)) 0) ^ 2 +
                  (min (x (l, ϑ)) 0) ^ 2) :=
                neg_mul_nonneg_mul_pair hz hc_ex (hxB h β) (hxB l ϑ) hB
            _ ≤ c_ex * B * (3 * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (by linarith [hsq_mem j α, hsq_mem h β, hsq_mem l ϑ])
                  (mul_nonneg hc_ex hB)
            _ = 3 * c_ex * B * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by ring
        let prevX : ℝ := if hj : 0 < j.val then x (⟨j.val - 1, by omega⟩, α) else 0
        have hprevX_abs : |prevX| ≤ B := by
          dsimp only [prevX]
          split_ifs
          · exact hxB _ _
          · simpa using hB
        have hprevX_sq : (min prevX 0) ^ 2 ≤
            ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
          dsimp only [prevX]
          split_ifs
          · exact hsq_mem _ _
          · simp only [min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun ν _ ↦ sq_nonneg _
        have hp_prev : min (x (j, α)) 0 * (c_prev * (prevX * x (h, β) * x (l, ϑ))) ≤
            12 * c_prev * B ^ 2 * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
          calc
            min (x (j, α)) 0 * (c_prev * (prevX * x (h, β) * x (l, ϑ)))
              ≤ 3 * c_prev * B ^ 2 * ((min (x (j, α)) 0) ^ 2 + (min prevX 0) ^ 2 +
                  (min (x (h, β)) 0) ^ 2 + (min (x (l, ϑ)) 0) ^ 2) :=
                neg_mul_nonneg_mul_triple hz hc_prev hprevX_abs (hxB h β) (hxB l ϑ) hB
            _ ≤ 3 * c_prev * B ^ 2 *
                  (4 * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (by linarith [hsq_mem j α, hprevX_sq, hsq_mem h β, hsq_mem l ϑ])
                  (mul_nonneg (mul_nonneg (by norm_num) hc_prev) (sq_nonneg B))
            _ = 12 * c_prev * B ^ 2 * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by ring
        have hp_self : min (x (j, α)) 0 * (-(c_self * (x (j, α) * x (h, β) * x (l, ϑ)))) ≤
            c_self * B ^ 2 * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
          have hs := min_zero_mul_self (x (j, α))
          have hrew : min (x (j, α)) 0 * (-(c_self * (x (j, α) * x (h, β) * x (l, ϑ)))) =
              (-c_self * (x (h, β) * x (l, ϑ))) * (min (x (j, α)) 0) ^ 2 := by
            calc
              min (x (j, α)) 0 * (-(c_self * (x (j, α) * x (h, β) * x (l, ϑ))))
                = (-c_self * (x (h, β) * x (l, ϑ))) * (min (x (j, α)) 0 * x (j, α)) := by ring
              _ = (-c_self * (x (h, β) * x (l, ϑ))) * (min (x (j, α)) 0) ^ 2 := by rw [hs]
          rw [hrew]
          have habs : |-c_self * (x (h, β) * x (l, ϑ))| ≤ c_self * B ^ 2 := by
            rw [abs_mul, abs_neg, abs_of_nonneg hc_self, abs_mul]
            calc
              c_self * (|x (h, β)| * |x (l, ϑ)|) ≤ c_self * (B * B) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hxB h β) (hxB l ϑ) (abs_nonneg _) hB) hc_self
              _ = c_self * B ^ 2 := by ring
          have hle : -c_self * (x (h, β) * x (l, ϑ)) ≤ c_self * B ^ 2 :=
            (le_abs_self _).trans habs
          calc
            (-c_self * (x (h, β) * x (l, ϑ))) * (min (x (j, α)) 0) ^ 2
              ≤ (c_self * B ^ 2) * (min (x (j, α)) 0) ^ 2 :=
                mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            _ ≤ (c_self * B ^ 2) * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 :=
                mul_le_mul_of_nonneg_left (hsq_mem j α) (mul_nonneg hc_self (sq_nonneg B))
        have hp_bdry : min (x (j, α)) 0 *
            (c_bdry * (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) *
              x (h, β) * x (l, ϑ)) ≤
            (n * m : ℕ) * (12 * c_bdry * B ^ 2) *
              ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
          have hexp : min (x (j, α)) 0 *
              (c_bdry * (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) *
                x (h, β) * x (l, ϑ)) =
              ∑ i : Fin n, if i.val + 1 < n then
                ∑ ν : Fin m, min (x (j, α)) 0 * (c_bdry * (x (i, ν) * x (h, β) * x (l, ϑ)))
              else 0 := by
            have h1 : min (x (j, α)) 0 *
                (c_bdry * (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) *
                  x (h, β) * x (l, ϑ)) =
                (min (x (j, α)) 0 * c_bdry * x (h, β) * x (l, ϑ)) *
                  (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) := by ring
            rw [h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.val + 1 < n
            · simp only [hi, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ ↦ by ring
            · simp only [hi, ↓reduceIte, mul_zero]
          rw [hexp]
          calc
            (∑ i : Fin n, if i.val + 1 < n then
                ∑ ν : Fin m, min (x (j, α)) 0 * (c_bdry * (x (i, ν) * x (h, β) * x (l, ϑ)))
              else 0)
              ≤ ∑ i : Fin n, (m : ℝ) * (12 * c_bdry * B ^ 2 *
                  ∑ i' : Fin n, ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                split_ifs
                · calc
                    (∑ ν : Fin m,
                        min (x (j, α)) 0 * (c_bdry * (x (i, ν) * x (h, β) * x (l, ϑ))))
                      ≤ ∑ _ν : Fin m, (12 * c_bdry * B ^ 2 *
                          ∑ i' : Fin n, ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2) := by
                        refine Finset.sum_le_sum fun ν _ ↦ ?_
                        calc
                          min (x (j, α)) 0 * (c_bdry * (x (i, ν) * x (h, β) * x (l, ϑ)))
                            ≤ 3 * c_bdry * B ^ 2 * ((min (x (j, α)) 0) ^ 2 +
                                (min (x (i, ν)) 0) ^ 2 + (min (x (h, β)) 0) ^ 2 +
                                (min (x (l, ϑ)) 0) ^ 2) :=
                              neg_mul_nonneg_mul_triple hz hc_bdry (hxB i ν) (hxB h β) (hxB l ϑ) hB
                          _ ≤ 3 * c_bdry * B ^ 2 *
                                (4 * ∑ i' : Fin n, ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2) :=
                              mul_le_mul_of_nonneg_left
                                (by linarith [hsq_mem j α, hsq_mem i ν, hsq_mem h β, hsq_mem l ϑ])
                                (mul_nonneg (mul_nonneg (by norm_num) hc_bdry) (sq_nonneg B))
                          _ = 12 * c_bdry * B ^ 2 *
                                ∑ i' : Fin n, ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2 := by ring
                    _ = (m : ℝ) * (12 * c_bdry * B ^ 2 *
                          ∑ i' : Fin n, ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2) := by simp
                · positivity
            _ = (n * m : ℕ) * (12 * c_bdry * B ^ 2) *
                  ∑ i' : Fin n, ∑ ν' : Fin m, (min (x (i', ν')) 0) ^ 2 := by
                simp [Nat.cast_mul, mul_assoc]
        have hdecomp : 2 * min (x (j, α)) 0 *
            ((exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
              x (h, β) * x (l, ϑ)) =
            2 * (min (x (j, α)) 0 * (c_ex * (x (h, β) * x (l, ϑ))) +
              min (x (j, α)) 0 * (c_prev * (prevX * x (h, β) * x (l, ϑ))) +
              min (x (j, α)) 0 * (-(c_self * (x (j, α) * x (h, β) * x (l, ϑ)))) +
              min (x (j, α)) 0 *
                (c_bdry * (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) *
                  x (h, β) * x (l, ϑ))) := by
          rw [redistributionTerm_def]
          dsimp only [c_ex, c_prev, c_self, c_bdry, bdry, prevX, taxRev]
          rw [htot, div_one, div_one]
          by_cases hj1 : 0 < j.val <;> by_cases hj2 : j.val + 1 < n <;>
            simp only [hj1, hj2, ↓reduceDIte] <;> ring
        rw [hdecomp]
        linarith
    choose c hc_nonneg hc_bound using h_term
    have hsum_nn : 0 ≤ ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m, c h β l ϑ :=
      Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun β _ ↦
        Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun ϑ _ ↦ hc_nonneg h β l ϑ
    refine ⟨(∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m, c h β l ϑ) + 2,
      by linarith, fun x htot hxB ↦ ?_⟩
    rw [taxVectorField_def]
    dsimp only
    rw [mul_sub, Finset.mul_sum]
    have h1 : (∑ h : Fin n,
        2 * min (x (j, α)) 0 *
          ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
            (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
              x (h, β) * x (l, ϑ)) ≤
        (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m, c h β l ϑ) *
          ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
      have hlhs : (∑ h : Fin n,
          2 * min (x (j, α)) 0 *
            ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
              (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
                x (h, β) * x (l, ϑ)) =
          ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
            2 * min (x (j, α)) 0 *
              ((exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
                x (h, β) * x (l, ϑ)) := by
        simp only [Finset.mul_sum]
      have hrhs : (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m, c h β l ϑ) *
          (∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2) =
          ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
            c h β l ϑ * ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
        simp only [Finset.sum_mul]
      rw [hlhs, hrhs]
      exact Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun β _ ↦
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun ϑ _ ↦ hc_bound h β l ϑ x htot hxB
    have h2 : 2 * min (x (j, α)) 0 * (x (j, α) * totalPopulation x) =
        2 * (min (x (j, α)) 0) ^ 2 := by
      rw [htot, mul_one, mul_assoc, min_zero_mul_self]
    have hsq_le : (min (x (j, α)) 0) ^ 2 ≤
        ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 := by
      have ha : (min (x (j, α)) 0) ^ 2 ≤ ∑ ν : Fin m, (min (x (j, ν)) 0) ^ 2 :=
        Finset.single_le_sum (f := fun ν ↦ (min (x (j, ν)) 0) ^ 2)
          (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ α)
      have hb : (∑ ν : Fin m, (min (x (j, ν)) 0) ^ 2) ≤
          ∑ i : Fin n, ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ ∑ ν : Fin m, (min (x (i, ν)) 0) ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun ν _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact ha.trans hb
    linarith [sq_nonneg (min (x (j, α)) 0)]
  choose C hC_nonneg hC_bound using h_pt
  refine ⟨∑ j : Fin n, ∑ α : Fin m, C j α,
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦ hC_nonneg j α,
    fun x htot hxB ↦ ?_⟩
  simp_rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun α _ ↦ hC_bound j α x htot hxB

private lemma continuousOn_sum_fin {n : ℕ} {s : Set ℝ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun t ↦ ∑ i : Fin n, f i t) s := by
  induction n with
  | zero => simp [continuousOn_const]
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun i ↦ hf i.succ)

private lemma taxSimplex_trapping_Ico {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) {T : ℝ} (hT : 0 < T)
    {γ : ℝ → TaxState n m} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ positiveMassSet n m ∧
      HasDerivWithinAt γ (taxVectorField params (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, γ t ∈ taxSimplex n m := by
  have htot_const : ∀ t ∈ Ico 0 T, totalPopulation (γ t) = 1 := by
    let totLin : TaxState n m →L[ℝ] ℝ :=
      ∑ j : Fin n, ∑ α : Fin m,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) (j, α)
    have htot_eq : ∀ x : TaxState n m, totLin x = totalPopulation x := by
      intro x
      dsimp only [totLin]
      rw [totalPopulation_def]
      simp
    have hderiv0 : ∀ t ∈ Ico 0 T,
        HasDerivWithinAt (fun s ↦ totLin (γ s)) 0 (Ico 0 T) t := by
      intro t ht
      have hd : HasDerivWithinAt (fun s ↦ totLin (γ s)) (totLin (taxVectorField params (γ t)))
          (Ico 0 T) t :=
        (totLin.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).2).mono Ico_subset_Ici_self
      have hzero : totLin (taxVectorField params (γ t)) = 0 := by
        rw [htot_eq, totalPopulation_def]
        exact sum_taxVectorField_eq_zero params (γ t)
      rwa [hzero] at hd
    intro t ht
    have h0mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    have heq := IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Ico hderiv0 ht h0mem
    rw [← htot_eq, heq, htot_eq, hγ0, totalPopulation_eq_one_of_mem hx₀]
  intro t₁ ht₁
  rw [mem_taxSimplex_iff]
  refine ⟨fun j α ↦ ?_, ?_⟩
  · let b : ℝ := (t₁ + T) / 2
    have ht₁b : t₁ < b := by dsimp only [b]; linarith [ht₁.2]
    have hbT : b < T := by dsimp only [b]; linarith [ht₁.2]
    have hIcc_sub : Icc 0 b ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hbT⟩
    have hcont_γ : ContinuousOn γ (Icc 0 b) := fun s hs ↦
      ((hγ s (hIcc_sub hs)).2.continuousWithinAt).mono (fun r hr ↦ hr.1)
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_γ
    let B : ℝ := max B₀ 0
    have hB : 0 ≤ B := le_max_right B₀ 0
    have hxB : ∀ s ∈ Icc 0 b, ∀ i ν, |γ s (i, ν)| ≤ B := by
      intro s hs i ν
      have h1 : |γ s (i, ν)| ≤ ‖γ s‖ := norm_le_pi_norm (γ s) (i, ν)
      exact h1.trans ((hB₀ s hs).trans (le_max_left B₀ 0))
    obtain ⟨K, hK, hdrift⟩ := exists_negPart_drift_bound params hB
    let W : ℝ → ℝ := fun s ↦ ∑ i : Fin n, ∑ ν : Fin m, (min (γ s (i, ν)) 0) ^ 2
    let W' : ℝ → ℝ := fun s ↦
      ∑ i : Fin n, ∑ ν : Fin m, 2 * min (γ s (i, ν)) 0 * taxVectorField params (γ s) (i, ν)
    have hW_cont : ContinuousOn W (Icc 0 b) :=
      continuousOn_sum_fin fun i ↦ continuousOn_sum_fin fun ν ↦
        ContinuousOn.pow ((continuous_id.min continuous_const).comp_continuousOn
          ((continuous_apply (i, ν)).comp_continuousOn hcont_γ)) 2
    have hW_deriv : ∀ s ∈ Ico 0 b, HasDerivWithinAt W (W' s) (Ici s) s := by
      intro s hs
      have hs_Ico : s ∈ Ico 0 T := hIcc_sub ⟨hs.1, hs.2.le⟩
      have h_inner : ∀ (i : Fin n) (ν : Fin m),
          HasDerivWithinAt (fun r ↦ (min (γ r (i, ν)) 0) ^ 2)
            (2 * min (γ s (i, ν)) 0 * taxVectorField params (γ s) (i, ν)) (Ici s) s := by
        intro i ν
        have hcoord : HasDerivWithinAt (fun r ↦ γ r (i, ν)) (taxVectorField params (γ s) (i, ν))
            (Ici s) s := by
          have hp := (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin n × Fin m ↦ ℝ) (i, ν)).hasFDerivAt.comp_hasDerivWithinAt s
            ((hγ s hs_Ico).2.mono (Ici_subset_Ici.mpr hs.1))
          simpa [Function.comp_def] using hp
        exact (hasDerivAt_negSq (γ s (i, ν))).comp_hasDerivWithinAt s hcoord
      have hsum := HasDerivWithinAt.sum fun i (_ : i ∈ Finset.univ) ↦
        HasDerivWithinAt.sum fun ν (_ : ν ∈ Finset.univ) ↦ h_inner i ν
      have hfun_eq : (∑ i : Fin n, ∑ ν : Fin m, fun r ↦ (min (γ r (i, ν)) 0) ^ 2) = W := by
        ext r
        simp only [W, Finset.sum_apply]
      rw [hfun_eq] at hsum
      exact hsum
    have hW0 : W 0 ≤ 0 := by
      dsimp only [W]
      rw [hγ0]
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun ν _ ↦ ?_
      have h0 : 0 ≤ x₀ (i, ν) := nonneg_of_mem_taxSimplex hx₀ i ν
      simp [min_eq_right h0]
    have hbound : ∀ s ∈ Ico 0 b, W' s ≤ K * W s + 0 := by
      intro s hs
      have hs_Icc : s ∈ Icc 0 b := ⟨hs.1, hs.2.le⟩
      rw [add_zero]
      exact hdrift (γ s) (htot_const s (hIcc_sub hs_Icc)) (hxB s hs_Icc)
    have hgron := le_gronwallBound_of_liminf_deriv_right_le hW_cont
      (fun s hs _r hr ↦ (hW_deriv s hs).liminf_right_slope_le hr) hW0 hbound t₁ ⟨ht₁.1, ht₁b.le⟩
    rw [gronwallBound_ε0_δ0] at hgron
    have hW_nonneg : 0 ≤ W t₁ :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun ν _ ↦ sq_nonneg _
    have hW_eq0 : W t₁ = 0 := le_antisymm hgron hW_nonneg
    have hsq0 : (min (γ t₁ (j, α)) 0) ^ 2 = 0 := by
      have ha : (min (γ t₁ (j, α)) 0) ^ 2 ≤ ∑ ν : Fin m, (min (γ t₁ (j, ν)) 0) ^ 2 :=
        Finset.single_le_sum (f := fun ν ↦ (min (γ t₁ (j, ν)) 0) ^ 2)
          (fun ν _ ↦ sq_nonneg _) (Finset.mem_univ α)
      have hb : (∑ ν : Fin m, (min (γ t₁ (j, ν)) 0) ^ 2) ≤ W t₁ :=
        Finset.single_le_sum (f := fun i ↦ ∑ ν : Fin m, (min (γ t₁ (i, ν)) 0) ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun ν _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact le_antisymm (hW_eq0 ▸ ha.trans hb) (sq_nonneg _)
    have hmin0 : min (γ t₁ (j, α)) 0 = 0 := sq_eq_zero_iff.mp hsq0
    by_contra hneg
    push Not at hneg
    rw [min_eq_left hneg.le] at hmin0
    linarith
  · rw [← totalPopulation_def]
    exact htot_const t₁ ht₁

/-- For every initial state $x_0 \in \mathcal{X}$, there exists a unique global forward solution
$x : [0, \infty) \to \mathcal{X}$ of the kinetic tax evasion ODE with $x(0) = x_0$, preserving
non-negativity $x_j^\alpha(t) \ge 0$ and total population $\sum_{j,\alpha} x_j^\alpha(t) = 1$ for
all $t \ge 0$, and unique among all forward ODE solutions $\delta : \mathbb{R} \to
\mathbb{R}^{n \times m}$ on $[0, \infty)$ starting at $x_0$. -/
theorem existsUnique_taxFlow {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) :
    ∃ γ : ℝ → TaxState n m,
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ∈ taxSimplex n m ∧ HasDerivAt γ (taxVectorField params (γ t)) t) ∧
      ∀ δ : ℝ → TaxState n m, δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (taxVectorField params (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  obtain ⟨γ, hγ0, hγ_sol, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_positiveMassSet (contDiffOn_taxVectorField params)
    (taxSimplex_subset_positiveMassSet hx₀) isCompact_taxSimplex
    taxSimplex_subset_positiveMassSet
    (fun _ _ hT hγ0 hγ ↦ taxSimplex_trapping_Ico params hx₀ hT hγ0 hγ)
  refine ⟨γ, hγ0, fun t ht ↦ ⟨(hγ_sol t ht).2.1, (hγ_sol t ht).2.2⟩, fun δ hδ0 hδ ↦ ?_⟩
  have hδ_pos : ∀ t ∈ Ici (0 : ℝ), δ t ∈ positiveMassSet n m := by
    let totLin : TaxState n m →L[ℝ] ℝ :=
      ∑ j : Fin n, ∑ α : Fin m,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) (j, α)
    have htot_eq : ∀ x : TaxState n m, totLin x = totalPopulation x := by
      intro x
      dsimp only [totLin]
      rw [totalPopulation_def]
      simp
    have hderiv0 : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ totLin (δ r)) 0 (Ici 0) s := by
      intro s hs
      have hd : HasDerivWithinAt (fun r ↦ totLin (δ r))
          (totLin (taxVectorField params (δ s))) (Ici 0) s :=
        totLin.hasFDerivAt.comp_hasDerivWithinAt s (hδ s hs)
      have hzero : totLin (taxVectorField params (δ s)) = 0 := by
        rw [htot_eq, totalPopulation_def]
        exact sum_taxVectorField_eq_zero params (δ s)
      rwa [hzero] at hd
    intro t ht
    have heq := IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Ici hderiv0 ht le_rfl
    change 0 < totalPopulation (δ t)
    rw [← htot_eq, heq, htot_eq, hδ0, totalPopulation_eq_one_of_mem hx₀]
    exact zero_lt_one
  exact huniq δ hδ0 fun t ht ↦ ⟨hδ_pos t ht, hδ t ht⟩

/-- Global forward flow $\phi(t, x_0)$ of the deterministic kinetic tax evasion ODE for $t \ge 0$
and $x_0 \in \mathcal{X}$ (defaulting to $x_0$ outside $\mathcal{X}$). -/
noncomputable def taxFlow {n m : ℕ} (params : TaxEconomy n m) (t : ℝ)
    (x₀ : TaxState n m) : TaxState n m := by
  classical
  exact if hx₀ : x₀ ∈ taxSimplex n m then
    Classical.choose (existsUnique_taxFlow params hx₀) t
  else x₀

private lemma taxFlow_eq_choose {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) :
    (fun t ↦ taxFlow params t x₀) = Classical.choose (existsUnique_taxFlow params hx₀) := by
  classical
  ext t p
  simp only [taxFlow, hx₀, ↓reduceDIte]

/-- Evaluation of `taxFlow` at initial time $t = 0$: $\phi(0, x_0) = x_0$. -/
theorem taxFlow_zero {n m : ℕ} (params : TaxEconomy n m) (x₀ : TaxState n m) :
    taxFlow params 0 x₀ = x₀ := by
  classical
  by_cases hx₀ : x₀ ∈ taxSimplex n m
  · have h0 := congrFun (taxFlow_eq_choose params hx₀) 0
    rw [h0]
    exact (Classical.choose_spec (existsUnique_taxFlow params hx₀)).1
  · simp [taxFlow, hx₀]

/-- Forward simplex invariance: for every $x_0 \in \mathcal{X}$ and $t \ge 0$,
$\phi(t, x_0) \in \mathcal{X}$, so $\phi(t, x_0)_j^\alpha \ge 0$ and
$\sum_{j,\alpha} \phi(t, x_0)_j^\alpha = 1$. -/
theorem taxFlow_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) {t : ℝ} (ht : 0 ≤ t) :
    taxFlow params t x₀ ∈ taxSimplex n m := by
  rw [congrFun (taxFlow_eq_choose params hx₀) t]
  exact ((Classical.choose_spec (existsUnique_taxFlow params hx₀)).2.1 t ht).1

/-- Conservation of total population mass $\sum_{j,\alpha} \phi(t, x_0)_j^\alpha = 1$ along
`taxFlow` for all $t \ge 0$ and $x_0 \in \mathcal{X}$. -/
theorem totalPopulation_taxFlow {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) {t : ℝ} (ht : 0 ≤ t) :
    totalPopulation (taxFlow params t x₀) = 1 :=
  totalPopulation_eq_one_of_mem (taxFlow_mem_taxSimplex params hx₀ ht)

/-- Time derivative of `taxFlow`: for every $x_0 \in \mathcal{X}$ and $t \ge 0$,
$\frac{d}{dt}\phi(t, x_0) = v(\phi(t, x_0))$. -/
theorem taxFlow_hasDerivAt {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ taxFlow params s x₀) (taxVectorField params (taxFlow params t x₀)) t := by
  rw [taxFlow_eq_choose params hx₀]
  have h0 := ((Classical.choose_spec (existsUnique_taxFlow params hx₀)).2.1 t ht).2
  rwa [← congrFun (taxFlow_eq_choose params hx₀) t] at h0

/-- Continuity of $t \mapsto \phi(t, x_0)$ on $[0, \infty)$ for every $x_0 \in \mathcal{X}$. -/
theorem continuousOn_taxFlow_time {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) :
    ContinuousOn (fun t ↦ taxFlow params t x₀) (Ici 0) :=
  fun _ ht ↦ (taxFlow_hasDerivAt params hx₀ ht).continuousAt.continuousWithinAt

/-- Autonomous forward semigroup property $\phi(s + t, x_0) = \phi(t, \phi(s, x_0))$ for all
$x_0 \in \mathcal{X}$ and $s, t \ge 0$. -/
theorem taxFlow_add {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    taxFlow params (s + t) x₀ = taxFlow params t (taxFlow params s x₀) := by
  have hxs : taxFlow params s x₀ ∈ taxSimplex n m := taxFlow_mem_taxSimplex params hx₀ hs
  have huniq := (Classical.choose_spec (existsUnique_taxFlow params hxs)).2.2
  have heq : EqOn (fun r ↦ taxFlow params (s + r) x₀)
      (Classical.choose (existsUnique_taxFlow params hxs)) (Ici 0) := by
    refine huniq (fun r ↦ taxFlow params (s + r) x₀) (by simp [add_zero])
      fun r (hr : 0 ≤ r) ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ s + u) 1 r := by
      simpa using (hasDerivAt_id r).const_add s
    have hcomp : HasDerivAt (fun u ↦ taxFlow params (s + u) x₀)
        (taxVectorField params (taxFlow params (s + r) x₀)) r := by
      have h1 := (taxFlow_hasDerivAt params hx₀ (add_nonneg hs hr)).scomp r hlin
      simpa [Function.comp_def] using h1
    exact hcomp.hasDerivWithinAt
  have h1 := heq ht
  rw [← congrFun (taxFlow_eq_choose params hxs) t] at h1
  exact h1

/-- Along the deterministic kinetic ODE flow $\phi(t, x_0)$ starting from any $x_0 \in \mathcal{X}$,
global population income $\mu(\phi(t, x_0))$ remains constant for all $t \ge 0$. -/
theorem globalIncome_taxFlow {n m : ℕ} (params : TaxEconomy n m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) {t : ℝ} (ht : 0 ≤ t) :
    globalIncome params.r (taxFlow params t x₀) = globalIncome params.r x₀ := by
  let incLin : TaxState n m →L[ℝ] ℝ :=
    ∑ j : Fin n, params.r j •
      ∑ α : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) (j, α)
  have hinc_eq : ∀ x : TaxState n m, incLin x = globalIncome params.r x := by
    intro x
    dsimp only [incLin]
    rw [globalIncome_def]
    simp [smul_eq_mul]
  have hderiv0 : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ incLin (taxFlow params r x₀)) 0 (Ici 0) s := by
    intro s (hs : 0 ≤ s)
    have hd : HasDerivWithinAt (fun r ↦ incLin (taxFlow params r x₀))
        (incLin (taxVectorField params (taxFlow params s x₀))) (Ici 0) s :=
      incLin.hasFDerivAt.comp_hasDerivWithinAt s
        (taxFlow_hasDerivAt params hx₀ hs).hasDerivWithinAt
    have hzero : incLin (taxVectorField params (taxFlow params s x₀)) = 0 := by
      rw [hinc_eq, globalIncome_def]
      exact globalIncome_taxVectorField_eq_zero params (taxFlow params s x₀)
    rwa [hzero] at hd
  have heq := IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Ici hderiv0 ht le_rfl
  rw [← hinc_eq, heq, hinc_eq, taxFlow_zero]

/-- Along the deterministic kinetic ODE flow $\phi(t, x_0)$ starting from any $x_0 \in \mathcal{X}$,
the population share $\sum_{j=1}^n \phi(t, x_0)_j^\alpha$ in each evasion sector $\alpha$ remains
constant for all $t \ge 0$. -/
theorem sectorPopulation_taxFlow {n m : ℕ} (params : TaxEconomy n m) (α : Fin m)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) {t : ℝ} (ht : 0 ≤ t) :
    sectorPopulation α (taxFlow params t x₀) = sectorPopulation α x₀ := by
  let secLin : TaxState n m →L[ℝ] ℝ :=
    ∑ j : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) (j, α)
  have hsec_eq : ∀ x : TaxState n m, secLin x = sectorPopulation α x := by
    intro x
    dsimp only [secLin]
    rw [sectorPopulation_def]
    simp
  have hderiv0 : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ secLin (taxFlow params r x₀)) 0 (Ici 0) s := by
    intro s (hs : 0 ≤ s)
    have hd : HasDerivWithinAt (fun r ↦ secLin (taxFlow params r x₀))
        (secLin (taxVectorField params (taxFlow params s x₀))) (Ici 0) s :=
      secLin.hasFDerivAt.comp_hasDerivWithinAt s
        (taxFlow_hasDerivAt params hx₀ hs).hasDerivWithinAt
    have hzero : secLin (taxVectorField params (taxFlow params s x₀)) = 0 := by
      rw [hsec_eq, sectorPopulation_def]
      exact sectorPopulation_taxVectorField_eq_zero params α (taxFlow params s x₀)
    rwa [hzero] at hd
  have heq := IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Ici hderiv0 ht le_rfl
  rw [← hsec_eq, heq, hsec_eq, taxFlow_zero]

private lemma exists_lipschitzOnWith_taxVectorField {n m : ℕ} (params : TaxEconomy n m) :
    ∃ K : NNReal, LipschitzOnWith K (taxVectorField params) (taxSimplex n m) := by
  have hc1 := contDiffOn_taxVectorField params
  have hdiff_open : ∀ x ∈ positiveMassSet n m, DifferentiableAt ℝ (taxVectorField params) x :=
    fun x hx ↦ (hc1.differentiableOn one_ne_zero x hx).differentiableAt
      (isOpen_positiveMassSet.mem_nhds hx)
  have hcont_fderiv : ContinuousOn (fderiv ℝ (taxVectorField params)) (taxSimplex n m) := by
    have h1 := hc1.continuousOn_fderiv_of_isOpen isOpen_positiveMassSet le_rfl
    exact h1.mono taxSimplex_subset_positiveMassSet
  obtain ⟨C, hC⟩ := isCompact_taxSimplex.exists_bound_of_continuousOn hcont_fderiv
  let K : NNReal := ⟨max C 0, le_max_right C 0⟩
  refine ⟨K, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ hdiff_open x (taxSimplex_subset_positiveMassSet hx))
    (fun x hx ↦ ?_) convex_taxSimplex⟩
  exact NNReal.coe_le_coe.mp ((hC x hx).trans (le_max_left C 0))

/-- Joint continuity of $(t, x_0) \mapsto \phi(t, x_0)$ on $[0, \infty) \times \mathcal{X}$. -/
theorem continuousOn_taxFlow_uncurry {n m : ℕ} (params : TaxEconomy n m) :
    ContinuousOn (fun q : ℝ × TaxState n m ↦ taxFlow params q.1 q.2)
      (Ici (0 : ℝ) ×ˢ taxSimplex n m) := by
  obtain ⟨K, hLip⟩ := exists_lipschitzOnWith_taxVectorField params
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨(ht₀ : 0 ≤ t₀), hx₀⟩ ε hε
  have htime_cont : ContinuousWithinAt (fun t ↦ taxFlow params t x₀) (Ici 0) t₀ :=
    continuousOn_taxFlow_time params hx₀ t₀ ht₀
  rw [Metric.continuousWithinAt_iff] at htime_cont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htime_cont (ε / 2) (half_pos hε)
  let B : ℝ := t₀ + 1
  have hB_pos : 0 ≤ B := by linarith
  let expFactor : ℝ := Real.exp ((K : ℝ) * B)
  have hexp_pos : 0 < expFactor := Real.exp_pos _
  let δ₂ : ℝ := (ε / 2) / expFactor
  have hδ₂_pos : 0 < δ₂ := div_pos (half_pos hε) hexp_pos
  refine ⟨min (min δ₁ 1) δ₂, lt_min (lt_min hδ₁_pos zero_lt_one) hδ₂_pos, ?_⟩
  rintro ⟨t, y⟩ ⟨(ht : 0 ≤ t), hy⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hdist_t : dist t t₀ < min δ₁ 1 :=
    (le_max_left _ _).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdist_x : dist y x₀ < δ₂ :=
    (le_max_right _ _).trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
  have ht_le_B : t ≤ B := by
    have habs : |t - t₀| < 1 := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hdist_t (min_le_right _ _)
    linarith [(abs_lt.mp habs).2]
  have hd_yx : dist (taxFlow params t y) (taxFlow params t x₀) ≤
      dist y x₀ * Real.exp ((K : ℝ) * t) := by
    have hgron := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ ↦ taxVectorField params) (s := fun _ ↦ taxSimplex n m) (K := K)
      (a := 0) (b := t) (δ := dist y x₀)
      (fun _ _ ↦ hLip)
      ((continuousOn_taxFlow_time params hy).mono Icc_subset_Ici_self)
      (fun s hs ↦ (taxFlow_hasDerivAt params hy hs.1).hasDerivWithinAt)
      (fun s hs ↦ taxFlow_mem_taxSimplex params hy hs.1)
      ((continuousOn_taxFlow_time params hx₀).mono Icc_subset_Ici_self)
      (fun s hs ↦ (taxFlow_hasDerivAt params hx₀ hs.1).hasDerivWithinAt)
      (fun s hs ↦ taxFlow_mem_taxSimplex params hx₀ hs.1)
      (by simp [taxFlow_zero])
      t ⟨ht, le_rfl⟩
    simpa [sub_zero] using hgron
  have hexp_le : Real.exp ((K : ℝ) * t) ≤ expFactor :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le_B K.coe_nonneg)
  have hd1 : dist (taxFlow params t y) (taxFlow params t x₀) < ε / 2 := by
    calc
      dist (taxFlow params t y) (taxFlow params t x₀)
        ≤ dist y x₀ * Real.exp ((K : ℝ) * t) := hd_yx
      _ ≤ dist y x₀ * expFactor := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < δ₂ * expFactor := mul_lt_mul_of_pos_right hdist_x hexp_pos
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) (ne_of_gt hexp_pos)
  have hd2 : dist (taxFlow params t x₀) (taxFlow params t₀ x₀) < ε / 2 :=
    hδ₁ ht (lt_of_lt_of_le hdist_t (min_le_left _ _))
  exact (dist_triangle _ (taxFlow params t x₀) _).trans_lt
    ((add_lt_add hd1 hd2).trans_eq (add_halves ε))

/-- Every asymptotic limit $x^* = \lim_{t \to +\infty} \phi(t, x_0)$ of `taxFlow` from an initial
state $x_0 \in \mathcal{X}$ lies in $\mathcal{X}$, is fixed by $\phi(s, \cdot)$ for all $s \ge 0$,
is an equilibrium of `taxVectorField` ($v(x^*) = 0$), and preserves global income and every
sector's population share. -/
theorem taxFlow_stationary_of_tendsto {n m : ℕ} (params : TaxEconomy n m)
    {x₀ x_star : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m)
    (htend : Tendsto (fun t ↦ taxFlow params t x₀) atTop (𝓝 x_star)) :
    x_star ∈ taxSimplex n m ∧
    (∀ s : ℝ, 0 ≤ s → taxFlow params s x_star = x_star) ∧
    taxVectorField params x_star = 0 ∧
    globalIncome params.r x_star = globalIncome params.r x₀ ∧
    ∀ α : Fin m, sectorPopulation α x_star = sectorPopulation α x₀ := by
  have hx_star : x_star ∈ taxSimplex n m :=
    isCompact_taxSimplex.isClosed.mem_of_tendsto htend
      (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦
        taxFlow_mem_taxSimplex params hx₀ ht)
  have hfix : ∀ s : ℝ, 0 ≤ s → taxFlow params s x_star = x_star := by
    intro s hs
    have hcont_at : ContinuousWithinAt
        (fun q : ℝ × TaxState n m ↦ taxFlow params q.1 q.2)
        (Ici (0 : ℝ) ×ˢ taxSimplex n m) (s, x_star) :=
      continuousOn_taxFlow_uncurry params (s, x_star) ⟨hs, hx_star⟩
    have hmap_tend : Tendsto (fun t : ℝ ↦ (s, taxFlow params t x₀)) atTop
        (𝓝[Ici (0 : ℝ) ×ˢ taxSimplex n m] (s, x_star)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds htend)
        (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦
          ⟨hs, taxFlow_mem_taxSimplex params hx₀ ht⟩)
    have hlhs : Tendsto (fun t : ℝ ↦ taxFlow params s (taxFlow params t x₀)) atTop
        (𝓝 (taxFlow params s x_star)) :=
      hcont_at.tendsto.comp hmap_tend
    have hrhs : Tendsto (fun t : ℝ ↦ taxFlow params s (taxFlow params t x₀)) atTop (𝓝 x_star) := by
      refine (htend.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact taxFlow_add params hx₀ ht hs
    exact tendsto_nhds_unique hlhs hrhs
  have hv0 : taxVectorField params x_star = 0 := by
    have hd1 : HasDerivAt (fun s ↦ taxFlow params s x_star)
        (taxVectorField params x_star) 1 := by
      have h := taxFlow_hasDerivAt params hx_star zero_le_one
      rwa [hfix 1 zero_le_one] at h
    have hd2 : HasDerivAt (fun s ↦ taxFlow params s x_star) 0 1 :=
      (hasDerivAt_const (1 : ℝ) x_star).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds zero_lt_one) fun s (hs : 0 < s) ↦ hfix s hs.le)
    exact hd1.unique hd2
  have hcont_inc : Continuous (globalIncome params.r : TaxState n m → ℝ) := by
    let incLin : TaxState n m →L[ℝ] ℝ :=
      ∑ j : Fin n, params.r j • ∑ α : Fin m,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) (j, α)
    have heq : (globalIncome params.r : TaxState n m → ℝ) = incLin := by
      ext x; dsimp only [incLin]; rw [globalIncome_def]; simp
    rw [heq]
    exact incLin.continuous
  have hinc : globalIncome params.r x_star = globalIncome params.r x₀ := by
    have h1 : Tendsto (fun t ↦ globalIncome params.r (taxFlow params t x₀)) atTop
        (𝓝 (globalIncome params.r x_star)) := hcont_inc.continuousAt.tendsto.comp htend
    have h2 : Tendsto (fun t ↦ globalIncome params.r (taxFlow params t x₀)) atTop
        (𝓝 (globalIncome params.r x₀)) :=
      tendsto_const_nhds.congr'
        (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦
          (globalIncome_taxFlow params hx₀ ht).symm)
    exact tendsto_nhds_unique h1 h2
  have hsec : ∀ α : Fin m, sectorPopulation α x_star = sectorPopulation α x₀ := by
    intro α
    have hcont_sec : Continuous (sectorPopulation α : TaxState n m → ℝ) := by
      let secLin : TaxState n m →L[ℝ] ℝ :=
        ∑ j : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) (j, α)
      have heq : (sectorPopulation α : TaxState n m → ℝ) = secLin := by
        ext x; dsimp only [secLin]; rw [sectorPopulation_def]; simp
      rw [heq]
      exact secLin.continuous
    have h1 : Tendsto (fun t ↦ sectorPopulation α (taxFlow params t x₀)) atTop
        (𝓝 (sectorPopulation α x_star)) := hcont_sec.continuousAt.tendsto.comp htend
    have h2 : Tendsto (fun t ↦ sectorPopulation α (taxFlow params t x₀)) atTop
        (𝓝 (sectorPopulation α x₀)) :=
      tendsto_const_nhds.congr'
        (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦
          (sectorPopulation_taxFlow params α hx₀ ht).symm)
    exact tendsto_nhds_unique h1 h2
  exact ⟨hx_star, hfix, hv0, hinc, hsec⟩

/-- Two initial states $x_0, y_0 \in \mathcal{X}$ share the same class-independent initial
evasion-sector ratio profile across all income classes ($x_{0j}^\alpha = \sigma_\alpha \sum_\beta
x_{0j}^\beta$ and $y_{0j}^\alpha = \sigma_\alpha \sum_\beta y_{0j}^\beta$, hence identical sector
populations $\sigma_\alpha = \sum_i x_{0i}^\alpha = \sum_i y_{0i}^\alpha$) and the same initial
global income $\mu(x_0) = \mu(y_0)$. -/
def SameSectorRatioAndIncome {n m : ℕ} (r : Fin n → ℝ) (x₀ y₀ : TaxState n m) : Prop :=
  x₀ ∈ taxSimplex n m ∧ y₀ ∈ taxSimplex n m ∧
    (∀ α : Fin m, sectorPopulation α x₀ = sectorPopulation α y₀) ∧
    (∀ (j : Fin n) (α : Fin m),
      x₀ (j, α) = sectorPopulation α x₀ * ∑ β : Fin m, x₀ (j, β)) ∧
    (∀ (j : Fin n) (α : Fin m),
      y₀ (j, α) = sectorPopulation α y₀ * ∑ β : Fin m, y₀ (j, β)) ∧
    globalIncome r x₀ = globalIncome r y₀

@[simp, grind =]
theorem sameSectorRatioAndIncome_iff {n m : ℕ} (r : Fin n → ℝ) (x₀ y₀ : TaxState n m) :
    SameSectorRatioAndIncome r x₀ y₀ ↔
      x₀ ∈ taxSimplex n m ∧ y₀ ∈ taxSimplex n m ∧
        (∀ α : Fin m, sectorPopulation α x₀ = sectorPopulation α y₀) ∧
        (∀ (j : Fin n) (α : Fin m),
          x₀ (j, α) = sectorPopulation α x₀ * ∑ β : Fin m, x₀ (j, β)) ∧
        (∀ (j : Fin n) (α : Fin m),
          y₀ (j, α) = sectorPopulation α y₀ * ∑ β : Fin m, y₀ (j, β)) ∧
        globalIncome r x₀ = globalIncome r y₀ := by
  unfold SameSectorRatioAndIncome; rfl

/-- Empirical long-time ODE stationarity predicate: for every initial state $x_0 \in \mathcal{X}$,
$\phi(t, x_0)$ converges as $t \to +\infty$ to a stationary equilibrium $x^* \in \mathcal{X}$, and
trajectories starting from initial states $x_0, y_0 \in \mathcal{X}$ sharing a common initial
evasion-sector ratio across all income classes and initial average income $\mu$ converge to the
same stationary state $x^* \in \mathcal{X}$. -/
def EmpiricalODEStationarity {n m : ℕ} (params : TaxEconomy n m) : Prop :=
  (∀ x₀ ∈ taxSimplex n m, ∃ x_star ∈ taxSimplex n m,
    taxVectorField params x_star = 0 ∧
    Tendsto (fun t ↦ taxFlow params t x₀) atTop (𝓝 x_star)) ∧
  (∀ x₀ y₀ : TaxState n m, SameSectorRatioAndIncome params.r x₀ y₀ →
    ∃ x_star ∈ taxSimplex n m,
      taxVectorField params x_star = 0 ∧
      Tendsto (fun t ↦ taxFlow params t x₀) atTop (𝓝 x_star) ∧
      Tendsto (fun t ↦ taxFlow params t y₀) atTop (𝓝 x_star))

@[simp, grind =]
theorem empiricalODEStationarity_iff {n m : ℕ} (params : TaxEconomy n m) :
    EmpiricalODEStationarity params ↔
      (∀ x₀ ∈ taxSimplex n m, ∃ x_star ∈ taxSimplex n m,
        taxVectorField params x_star = 0 ∧
        Tendsto (fun t ↦ taxFlow params t x₀) atTop (𝓝 x_star)) ∧
      (∀ x₀ y₀ : TaxState n m, SameSectorRatioAndIncome params.r x₀ y₀ →
        ∃ x_star ∈ taxSimplex n m,
          taxVectorField params x_star = 0 ∧
          Tendsto (fun t ↦ taxFlow params t x₀) atTop (𝓝 x_star) ∧
          Tendsto (fun t ↦ taxFlow params t y₀) atTop (𝓝 x_star)) :=
  Iff.rfl

end Papers.arxiv_2605_23919

end
