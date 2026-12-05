module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2608_29143.RandomizationClass

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Variational Characterization and First-Order Euler Orthogonality

Formalization under standard Lean axioms of the variational reduction and first-order
optimality theory for the polynomial-square repeated-pole randomization problem from
Battagliola and Peralta, *Least Variability in a Polynomial-Square Class of Rational Kernels*
(`arXiv:2608.29143`).

## Main declarations

* `Papers.arxiv_2608_29143.rhoObj`, `Papers.arxiv_2608_29143.rhoObj_C_mul`,
  `Papers.arxiv_2608_29143.rhoObj_eq_scvObj_div`,
  `Papers.arxiv_2608_29143.scvObj_eq_rhoObj_div`,
  `Papers.arxiv_2608_29143.rhoObj_le_iff_scvObj_le`: relative variance objective
  `ρ(a) = 1 - Q_1(a)^2 / (Q_0(a) Q_2(a)) = V(a) / (1 + V(a))` and its order equivalence with `V`.
* `Papers.arxiv_2608_29143.closedOptRho`, `Papers.arxiv_2608_29143.exists_closedOptimizer`,
  `Papers.arxiv_2608_29143.closedOptRho_attained`,
  `Papers.arxiv_2608_29143.closedOptVar_attained`: existence of global minimizers over
  `P_m \ {0}` via projective scale invariance and compactness of the unit sphere.
* `Papers.arxiv_2608_29143.integral_sub_const_sq_div_sq`,
  `Papers.arxiv_2608_29143.variance_div_integral_sq_le`,
  `Papers.arxiv_2608_29143.variance_div_integral_sq_eq_iff`,
  `Papers.arxiv_2608_29143.sInf_relativeLoss_eq`: relative quadratic loss characterization
  `min_{μ > 0} E[(T - μ)^2] / μ^2 = Var(T) / E[T^2]` with unique minimizer `E[T^2] / E[T]`.
* `Papers.arxiv_2608_29143.jointQuotient`, `Papers.arxiv_2608_29143.rayleighQuotient`,
  `Papers.arxiv_2608_29143.polyCoeffVec`, `Papers.arxiv_2608_29143.hankelMomentMatrix`,
  `Papers.arxiv_2608_29143.momentFunctional_eq_hankelMomentMatrix`,
  `Papers.arxiv_2608_29143.rayleighQuotient_eq_hankelMomentMatrix`,
  `Papers.arxiv_2608_29143.hankelMomentMatrix_zero_posDef`,
  `Papers.arxiv_2608_29143.optCenter`, `Papers.arxiv_2608_29143.optEta`,
  `Papers.arxiv_2608_29143.lossPoly`, `Papers.arxiv_2608_29143.joint_min_of_closedOptimizer`:
  joint functional `J(a, μ)`, fixed-center Rayleigh quotient `Λ_μ(a)`, Hankel moment matrices
  `H_k` and positive definiteness of `H_0`, optimal center `μ(a) = Q_2(a) / Q_1(a)`, and quadratic
  loss polynomial `R_a(t) = (t - μ(a))^2 - η(a)`.
* `Papers.arxiv_2608_29143.shifted_form_nonneg`,
  `Papers.arxiv_2608_29143.first_variation_euler_integral`,
  `Papers.arxiv_2608_29143.shifted_form_nonneg_of_optimizer`,
  `Papers.arxiv_2608_29143.first_variation_of_optimizer`,
  `Papers.arxiv_2608_29143.natDegree_lossPoly_mul_le`,
  `Papers.arxiv_2608_29143.laguerreOrthogonalSubspace`,
  `Papers.arxiv_2608_29143.finrank_laguerreOrthogonalSubspace`: shifted quadratic form
  nonnegativity, first-variation Euler orthogonality `∫_0^∞ R_*(t) a_*(t) b(t) e^{-t} dt = 0`,
  and containment in the two-dimensional space `P_{m+2} ∩ P_m^⊥`.

## Source correspondence

Corresponds to Section 3 (`sec:variational`) of
`main-square-class_CME.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Nat Topology Interval

namespace Papers.arxiv_2608_29143

/-! ### Relative variance functional and attainment on `P_m \ {0}` -/

/-- Relative variance functional `ρ(a) = 1 - Q_1(a)^2 / (Q_0(a) Q_2(a)) = Var(T_a) / E[T_a^2]`. -/
def rhoObj (a : ℝ[X]) : ℝ :=
  1 - (momentFunctional 1 a) ^ 2 / (momentFunctional 0 a * momentFunctional 2 a)

theorem rhoObj_def (a : ℝ[X]) :
    rhoObj a = 1 - (momentFunctional 1 a) ^ 2 / (momentFunctional 0 a * momentFunctional 2 a) :=
  rfl

/-- Projective scale invariance `ρ(ca) = ρ(a)` for `c ≠ 0`. -/
theorem rhoObj_C_mul {c : ℝ} (hc : c ≠ 0) (a : ℝ[X]) :
    rhoObj (Polynomial.C c * a) = rhoObj a := by
  rw [rhoObj_def, rhoObj_def, momentFunctional_C_mul c 0 a, momentFunctional_C_mul c 1 a,
    momentFunctional_C_mul c 2 a]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hnum : (c ^ 2 * momentFunctional 1 a) ^ 2 = c ^ 4 * (momentFunctional 1 a) ^ 2 := by ring
  have hden : (c ^ 2 * momentFunctional 0 a) * (c ^ 2 * momentFunctional 2 a) =
      c ^ 4 * (momentFunctional 0 a * momentFunctional 2 a) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc4]

/-- Relation `ρ(a) = V(a) / (1 + V(a))` for `a ≠ 0`. -/
theorem rhoObj_eq_scvObj_div {a : ℝ[X]} (ha : a ≠ 0) :
    rhoObj a = scvObj a / (1 + scvObj a) := by
  rw [rhoObj_def, scvObj_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h1 : momentFunctional 1 a ≠ 0 := (momentFunctional_pos ha 1).ne'
  have h2 : momentFunctional 2 a ≠ 0 := (momentFunctional_pos ha 2).ne'
  have hden : 1 + (momentFunctional 0 a * momentFunctional 2 a / (momentFunctional 1 a) ^ 2 - 1) =
      momentFunctional 0 a * momentFunctional 2 a / (momentFunctional 1 a) ^ 2 := by ring
  rw [hden]
  field_simp

/-- Inverse relation `V(a) = ρ(a) / (1 - ρ(a))` for `a ≠ 0`. -/
theorem scvObj_eq_rhoObj_div {a : ℝ[X]} (ha : a ≠ 0) :
    scvObj a = rhoObj a / (1 - rhoObj a) := by
  rw [rhoObj_def, scvObj_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h1 : momentFunctional 1 a ≠ 0 := (momentFunctional_pos ha 1).ne'
  have h2 : momentFunctional 2 a ≠ 0 := (momentFunctional_pos ha 2).ne'
  have hden :
      1 - (1 - (momentFunctional 1 a) ^ 2 / (momentFunctional 0 a * momentFunctional 2 a)) =
        (momentFunctional 1 a) ^ 2 / (momentFunctional 0 a * momentFunctional 2 a) := by ring
  rw [hden]
  field_simp

/-- Strict positivity `0 < ρ(a)` for every nonzero `a : ℝ[X]`. -/
theorem rhoObj_pos {a : ℝ[X]} (ha : a ≠ 0) : 0 < rhoObj a := by
  rw [rhoObj_def, sub_pos,
    div_lt_one (mul_pos (momentFunctional_pos ha 0) (momentFunctional_pos ha 2))]
  exact momentFunctional_one_sq_lt ha

/-- Strict upper bound `ρ(a) < 1` for every nonzero `a : ℝ[X]`. -/
theorem rhoObj_lt_one {a : ℝ[X]} (ha : a ≠ 0) : rhoObj a < 1 := by
  rw [rhoObj_def, sub_lt_self_iff]
  exact div_pos (sq_pos_of_pos (momentFunctional_pos ha 1))
    (mul_pos (momentFunctional_pos ha 0) (momentFunctional_pos ha 2))

/-- Order equivalence `ρ(a) ≤ ρ(b) ↔ V(a) ≤ V(b)` for nonzero `a, b : ℝ[X]`. -/
theorem rhoObj_le_iff_scvObj_le {a b : ℝ[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    rhoObj a ≤ rhoObj b ↔ scvObj a ≤ scvObj b := by
  rw [rhoObj_eq_scvObj_div ha, rhoObj_eq_scvObj_div hb]
  have ha1 : 0 < 1 + scvObj a := by linarith [scvObj_pos ha]
  have hb1 : 0 < 1 + scvObj b := by linarith [scvObj_pos hb]
  rw [div_le_div_iff₀ ha1 hb1]
  have h1 : scvObj a * (1 + scvObj b) = scvObj a + scvObj a * scvObj b := by ring
  have h2 : scvObj b * (1 + scvObj a) = scvObj b + scvObj a * scvObj b := by ring
  rw [h1, h2, add_le_add_iff_right]

/-- Relaxed optimal relative variance `inf_{0 ≠ a, deg a ≤ m} ρ(a)` over `P_m \ {0}`. -/
def closedOptRho (m : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree ≤ m ∧ r = rhoObj a }

theorem closedOptRho_def (m : ℕ) :
    closedOptRho m = sInf { r : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree ≤ m ∧ r = rhoObj a } :=
  rfl

/-- Lower bound `closedOptRho m ≤ ρ(a)` for every nonzero `a : ℝ[X]` with `deg a ≤ m`. -/
theorem closedOptRho_le {m : ℕ} {a : ℝ[X]} (ha : a ≠ 0) (hadeg : a.natDegree ≤ m) :
    closedOptRho m ≤ rhoObj a := by
  rw [closedOptRho_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, ha, hadeg, rfl⟩
  rintro r ⟨b, hb, _, rfl⟩
  exact (rhoObj_pos hb).le

/-- Lower bound `closedOptVar m ≤ V(a)` for every nonzero `a : ℝ[X]` with `deg a ≤ m`. -/
theorem closedOptVar_le {m : ℕ} {a : ℝ[X]} (ha : a ≠ 0) (hadeg : a.natDegree ≤ m) :
    closedOptVar m ≤ scvObj a := by
  rw [closedOptVar_def]
  refine csInf_le ⟨0, ?_⟩ ⟨a, ha, hadeg, rfl⟩
  rintro v ⟨b, hb, _, rfl⟩
  exact (scvObj_pos hb).le

private def polyOfVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) : ℝ[X] :=
  ∑ i : Fin (m + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma coeff_polyOfVec (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin (m + 1)) :
    (polyOfVec m v).coeff (i : ℕ) = v i := by
  rw [polyOfVec, coeff_finset_sum]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]

private lemma polyOfVec_ne_zero {m : ℕ} {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0) :
    polyOfVec m v ≠ 0 := by
  by_contra h0
  apply hv
  ext i
  have hc := congr_arg (fun p : ℝ[X] ↦ p.coeff (i : ℕ)) h0
  simpa [coeff_polyOfVec] using hc

private lemma natDegree_polyOfVec_le (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (polyOfVec m v).natDegree ≤ m := by
  rw [polyOfVec]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  calc
    (Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).natDegree
      ≤ (Polynomial.X ^ (i : ℕ)).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ (i : ℕ) := Polynomial.natDegree_X_pow_le _
    _ ≤ m := Nat.lt_succ_iff.mp i.isLt

private lemma polyOfVec_smul (m : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    polyOfVec m (c • v) = Polynomial.C c * polyOfVec m v := by
  rw [polyOfVec, polyOfVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, map_mul, mul_assoc]

private lemma exists_sphere_rep {m : ℕ} {a : ℝ[X]} (ha : a ≠ 0) (hadeg : a.natDegree ≤ m) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ∃ c : ℝ, c ≠ 0 ∧ a = Polynomial.C c * polyOfVec m v := by
  let w : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun i : Fin (m + 1) ↦ a.coeff i)
  have ha_eq : polyOfVec m w = a := by
    ext n
    by_cases hn : n ≤ m
    · exact coeff_polyOfVec m w ⟨n, Nat.lt_succ_of_le hn⟩
    · have hlt : m < n := lt_of_not_ge hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_polyOfVec_le m w) hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hadeg hlt)]
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply ha
    rw [← ha_eq, hw0, polyOfVec]
    simp
  have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, ‖w‖, hnorm_ne, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hnorm_ne]
  · rw [polyOfVec_smul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hnorm_ne, map_one, one_mul,
      ha_eq]

private lemma momentFunctional_eq_sum_of_natDegree_le (k m : ℕ) {a : ℝ[X]}
    (hadeg : a.natDegree ≤ m) :
    momentFunctional k a =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (((i : ℕ) + (j : ℕ) + k)! : ℝ) * a.coeff i * a.coeff j := by
  rw [momentFunctional_eq_sum]
  have hsub : Finset.range (a.natDegree + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.succ_le_succ hadeg)
  have h1 :
      ∑ i ∈ Finset.range (a.natDegree + 1), ∑ j ∈ Finset.range (a.natDegree + 1),
        ((i + j + k)! : ℝ) * a.coeff i * a.coeff j =
      ∑ i ∈ Finset.range (a.natDegree + 1), ∑ j ∈ Finset.range (m + 1),
        ((i + j + k)! : ℝ) * a.coeff i * a.coeff j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset hsub fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]
  have h2 :
      ∑ i ∈ Finset.range (a.natDegree + 1), ∑ j ∈ Finset.range (m + 1),
        ((i + j + k)! : ℝ) * a.coeff i * a.coeff j =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((i + j + k)! : ℝ) * a.coeff i * a.coeff j := by
    refine Finset.sum_subset hsub fun i _ hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
  rw [h1, h2]
  simp_rw [← Fin.sum_univ_eq_sum_range]

private lemma momentFunctional_polyOfVec (k m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    momentFunctional k (polyOfVec m v) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (((i : ℕ) + (j : ℕ) + k)! : ℝ) * v i * v j := by
  rw [momentFunctional_eq_sum_of_natDegree_le k m (natDegree_polyOfVec_le m v)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_polyOfVec, coeff_polyOfVec]

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_momentFunctional_polyOfVec (k m : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦
      momentFunctional k (polyOfVec m v)) := by
  simp_rw [momentFunctional_polyOfVec]
  refine continuous_finset_sum_real _ fun i _ ↦ continuous_finset_sum_real _ fun j _ ↦ ?_
  exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i)).mul
    (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) j)

/-- Existence of a global minimizer `a_star` of `ρ` (and hence of `V`) on `P_m \ {0}` for
every degree bound `m : ℕ`. -/
theorem exists_closedOptimizer (m : ℕ) :
    ∃ a_star : ℝ[X], a_star ≠ 0 ∧ a_star.natDegree ≤ m ∧
      ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun i : Fin (m + 1) ↦ if i = 0 then (1 : ℝ) else 0)
  have he₀ : e₀ ∈ S := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (m + 1), ‖e₀ i‖ ^ 2 = 1 := by
      have hterm : (fun i : Fin (m + 1) ↦ ‖e₀ i‖ ^ 2) =
          fun i : Fin (m + 1) ↦ if i = 0 then (1 : ℝ) else 0 := by
        ext i
        dsimp only [e₀]
        split_ifs <;> simp
      rw [hterm, Finset.sum_ite_eq' Finset.univ (0 : Fin (m + 1)) (fun _ ↦ (1 : ℝ))]
      simp
    rw [hsum, Real.sqrt_one]
  have hcont_den : Continuous (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦
      momentFunctional 0 (polyOfVec m v) * momentFunctional 2 (polyOfVec m v)) :=
    (continuous_momentFunctional_polyOfVec 0 m).mul (continuous_momentFunctional_polyOfVec 2 m)
  have hcont_rho : ContinuousOn (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦
      rhoObj (polyOfVec m v)) S := by
    simp_rw [rhoObj_def]
    refine continuousOn_const.sub
      (((continuous_momentFunctional_polyOfVec 1 m).pow 2).continuousOn.div
        hcont_den.continuousOn fun v hv ↦ ?_)
    have hv_ne : v ≠ 0 := by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hv
      exact zero_ne_one hv
    have hp_ne : polyOfVec m v ≠ 0 := polyOfVec_ne_zero hv_ne
    exact mul_ne_zero (momentFunctional_pos hp_ne 0).ne' (momentFunctional_pos hp_ne 2).ne'
  obtain ⟨v_star, hv_star_mem, hv_min⟩ := hS_compact.exists_isMinOn ⟨e₀, he₀⟩ hcont_rho
  have hv_star_ne : v_star ≠ 0 := by
    rintro rfl
    rw [mem_sphere_zero_iff_norm, norm_zero] at hv_star_mem
    exact zero_ne_one hv_star_mem
  refine ⟨polyOfVec m v_star, polyOfVec_ne_zero hv_star_ne, natDegree_polyOfVec_le m v_star, ?_⟩
  intro a ha hadeg
  obtain ⟨v, hv_mem, c, hc, rfl⟩ := exists_sphere_rep ha hadeg
  rw [rhoObj_C_mul hc]
  exact hv_min hv_mem

/-- Any minimizer `a_star` of `ρ` on `P_m \ {0}` attains `closedOptRho m`. -/
theorem closedOptRho_eq_of_isMin {m : ℕ} {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    rhoObj a_star = closedOptRho m := by
  refine le_antisymm ?_ (closedOptRho_le ha hadeg)
  rw [closedOptRho_def]
  refine le_csInf ⟨rhoObj a_star, ⟨a_star, ha, hadeg, rfl⟩⟩ ?_
  rintro r ⟨a, ha', hadeg', rfl⟩
  exact hmin a ha' hadeg'

/-- Any minimizer `a_star` of `ρ` on `P_m \ {0}` also attains `closedOptVar m`. -/
theorem closedOptVar_eq_of_isMin {m : ℕ} {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    scvObj a_star = closedOptVar m := by
  refine le_antisymm ?_ (closedOptVar_le ha hadeg)
  rw [closedOptVar_def]
  refine le_csInf ⟨scvObj a_star, ⟨a_star, ha, hadeg, rfl⟩⟩ ?_
  rintro v ⟨a, ha', hadeg', rfl⟩
  exact (rhoObj_le_iff_scvObj_le ha ha').mp (hmin a ha' hadeg')

/-- Attainment of `closedOptRho m` by a nonzero polynomial `a_star` of degree at most `m`. -/
theorem closedOptRho_attained (m : ℕ) :
    ∃ a_star : ℝ[X], a_star ≠ 0 ∧ a_star.natDegree ≤ m ∧ rhoObj a_star = closedOptRho m := by
  obtain ⟨a_star, ha, hadeg, hmin⟩ := exists_closedOptimizer m
  exact ⟨a_star, ha, hadeg, closedOptRho_eq_of_isMin ha hadeg hmin⟩

/-- Attainment of `closedOptVar m` by a nonzero polynomial `a_star` of degree at most `m`. -/
theorem closedOptVar_attained (m : ℕ) :
    ∃ a_star : ℝ[X], a_star ≠ 0 ∧ a_star.natDegree ≤ m ∧ scvObj a_star = closedOptVar m := by
  obtain ⟨a_star, ha, hadeg, hmin⟩ := exists_closedOptimizer m
  exact ⟨a_star, ha, hadeg, closedOptVar_eq_of_isMin ha hadeg hmin⟩

/-! ### Relative quadratic loss characterization -/

private lemma integral_sq_pos_of_integral_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : Ω → ℝ) (hT_pos : 0 < ∫ ω, T ω ∂P) (hT1 : Integrable T P)
    (hT2 : Integrable (fun ω ↦ T ω ^ 2) P) :
    0 < ∫ ω, T ω ^ 2 ∂P := by
  have hmem : MemLp T 2 P :=
    (memLp_two_iff_integrable_sq hT1.aestronglyMeasurable).mpr hT2
  have hvar : ProbabilityTheory.variance T P = (∫ ω, T ω ^ 2 ∂P) - (∫ ω, T ω ∂P) ^ 2 := by
    rw [variance_eq_sub hmem]
    rfl
  have hvar_nn : 0 ≤ ProbabilityTheory.variance T P := variance_nonneg T P
  have hsq_pos : 0 < (∫ ω, T ω ∂P) ^ 2 := sq_pos_of_pos hT_pos
  linarith

/-- Quadratic decomposition of the relative quadratic loss `E[(T - μ)^2] / μ^2` around the
optimal center `E[T^2] / E[T]`. -/
theorem integral_sub_const_sq_div_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : Ω → ℝ) (hT_pos : 0 < ∫ ω, T ω ∂P) (hT1 : Integrable T P)
    (hT2 : Integrable (fun ω ↦ T ω ^ 2) P) {μ : ℝ} (hμ : 0 < μ) :
    (∫ ω, (T ω - μ) ^ 2 ∂P) / μ ^ 2 =
      ProbabilityTheory.variance T P / (∫ ω, T ω ^ 2 ∂P) +
        (∫ ω, T ω ^ 2 ∂P) * (1 / μ - (∫ ω, T ω ∂P) / ∫ ω, T ω ^ 2 ∂P) ^ 2 := by
  have hmem : MemLp T 2 P :=
    (memLp_two_iff_integrable_sq hT1.aestronglyMeasurable).mpr hT2
  have hvar : ProbabilityTheory.variance T P = (∫ ω, T ω ^ 2 ∂P) - (∫ ω, T ω ∂P) ^ 2 := by
    rw [variance_eq_sub hmem]
    rfl
  have hT2_pos : 0 < ∫ ω, T ω ^ 2 ∂P := integral_sq_pos_of_integral_pos T hT_pos hT1 hT2
  have hsub_int : Integrable (fun ω ↦ T ω ^ 2 - 2 * μ * T ω) P :=
    hT2.sub (hT1.const_mul (2 * μ))
  have hexp : ∫ ω, (T ω - μ) ^ 2 ∂P =
      (∫ ω, T ω ^ 2 ∂P) - 2 * μ * (∫ ω, T ω ∂P) + μ ^ 2 := by
    have heq : (fun ω ↦ (T ω - μ) ^ 2) = fun ω ↦ T ω ^ 2 - 2 * μ * T ω + μ ^ 2 := by
      ext ω; ring
    rw [heq, integral_add hsub_int (integrable_const (μ ^ 2)),
      integral_sub hT2 (hT1.const_mul (2 * μ)), integral_const_mul, integral_const]
    simp [measureReal_def]
  rw [hexp, hvar]
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hT2_ne : (∫ ω, T ω ^ 2 ∂P) ≠ 0 := hT2_pos.ne'
  field_simp
  ring

/-- Global lower bound `Var(T) / E[T^2] ≤ E[(T - μ)^2] / μ^2` for all `μ > 0`. -/
theorem variance_div_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : Ω → ℝ) (hT_pos : 0 < ∫ ω, T ω ∂P) (hT1 : Integrable T P)
    (hT2 : Integrable (fun ω ↦ T ω ^ 2) P) {μ : ℝ} (hμ : 0 < μ) :
    ProbabilityTheory.variance T P / (∫ ω, T ω ^ 2 ∂P) ≤ (∫ ω, (T ω - μ) ^ 2 ∂P) / μ ^ 2 := by
  rw [integral_sub_const_sq_div_sq T hT_pos hT1 hT2 hμ]
  have hT2_pos : 0 < ∫ ω, T ω ^ 2 ∂P := integral_sq_pos_of_integral_pos T hT_pos hT1 hT2
  exact le_add_of_nonneg_right (mul_nonneg hT2_pos.le (sq_nonneg _))

/-- Uniqueness of the minimizer `μ = E[T^2] / E[T]` for the relative quadratic loss. -/
theorem variance_div_integral_sq_eq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : Ω → ℝ) (hT_pos : 0 < ∫ ω, T ω ∂P) (hT1 : Integrable T P)
    (hT2 : Integrable (fun ω ↦ T ω ^ 2) P) {μ : ℝ} (hμ : 0 < μ) :
    (∫ ω, (T ω - μ) ^ 2 ∂P) / μ ^ 2 = ProbabilityTheory.variance T P / (∫ ω, T ω ^ 2 ∂P) ↔
      μ = (∫ ω, T ω ^ 2 ∂P) / (∫ ω, T ω ∂P) := by
  have hT2_pos : 0 < ∫ ω, T ω ^ 2 ∂P := integral_sq_pos_of_integral_pos T hT_pos hT1 hT2
  rw [integral_sub_const_sq_div_sq T hT_pos hT1 hT2 hμ, add_eq_left,
    mul_eq_zero_iff_left hT2_pos.ne', sq_eq_zero_iff, sub_eq_zero, one_div, inv_eq_iff_eq_inv,
    inv_div]

/-- Exact infimum `inf_{μ > 0} E[(T - μ)^2] / μ^2 = Var(T) / E[T^2]`. -/
theorem sInf_relativeLoss_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : Ω → ℝ) (hT_pos : 0 < ∫ ω, T ω ∂P) (hT1 : Integrable T P)
    (hT2 : Integrable (fun ω ↦ T ω ^ 2) P) :
    sInf { v : ℝ | ∃ μ > 0, v = (∫ ω, (T ω - μ) ^ 2 ∂P) / μ ^ 2 } =
      ProbabilityTheory.variance T P / (∫ ω, T ω ^ 2 ∂P) := by
  have hT2_pos : 0 < ∫ ω, T ω ^ 2 ∂P := integral_sq_pos_of_integral_pos T hT_pos hT1 hT2
  set μ₀ : ℝ := (∫ ω, T ω ^ 2 ∂P) / (∫ ω, T ω ∂P)
  have hμ₀ : 0 < μ₀ := div_pos hT2_pos hT_pos
  have hmem : ProbabilityTheory.variance T P / (∫ ω, T ω ^ 2 ∂P) ∈
      { v : ℝ | ∃ μ > 0, v = (∫ ω, (T ω - μ) ^ 2 ∂P) / μ ^ 2 } :=
    ⟨μ₀, hμ₀, ((variance_div_integral_sq_eq_iff T hT_pos hT1 hT2 hμ₀).mpr rfl).symm⟩
  have hlb : ProbabilityTheory.variance T P / (∫ ω, T ω ^ 2 ∂P) ∈
      lowerBounds { v : ℝ | ∃ μ > 0, v = (∫ ω, (T ω - μ) ^ 2 ∂P) / μ ^ 2 } := by
    rintro v ⟨μ, hμ, rfl⟩
    exact variance_div_integral_sq_le T hT_pos hT1 hT2 hμ
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-! ### Joint functional, Rayleigh quotient, optimal center, and loss polynomial -/

/-- Joint variational functional
`J(a, μ) = (∫_0^∞ (t - μ)^2 a(t)^2 e^{-t} dt) / (μ^2 ∫_0^∞ a(t)^2 e^{-t} dt)`. -/
def jointQuotient (a : ℝ[X]) (mu : ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-t)) /
    (mu ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-t))

theorem jointQuotient_def (a : ℝ[X]) (mu : ℝ) :
    jointQuotient a mu =
      (∫ t in Set.Ioi (0 : ℝ), (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-t)) /
        (mu ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-t)) :=
  rfl

/-- Fixed-center Rayleigh quotient
`Λ_μ(a) = (∫_0^∞ (t - μ)^2 a(t)^2 e^{-t} dt) / (∫_0^∞ a(t)^2 e^{-t} dt)`. -/
def rayleighQuotient (mu : ℝ) (a : ℝ[X]) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-t)) /
    ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-t)

theorem rayleighQuotient_def (mu : ℝ) (a : ℝ[X]) :
    rayleighQuotient mu a =
      (∫ t in Set.Ioi (0 : ℝ), (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-t)) /
        ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-t) :=
  rfl

/-- Relation `J(a, μ) = Λ_μ(a) / μ^2`. -/
theorem jointQuotient_eq_rayleighQuotient_div (a : ℝ[X]) (mu : ℝ) :
    jointQuotient a mu = rayleighQuotient mu a / mu ^ 2 := by
  rw [jointQuotient_def, rayleighQuotient_def, div_div, mul_comm]

/-- Optimal center `μ(a) = Q_2(a) / Q_1(a)` minimizing `μ ↦ J(a, μ)` for fixed `a ≠ 0`. -/
def optCenter (a : ℝ[X]) : ℝ :=
  momentFunctional 2 a / momentFunctional 1 a

theorem optCenter_def (a : ℝ[X]) :
    optCenter a = momentFunctional 2 a / momentFunctional 1 a :=
  rfl

/-- Strict positivity `μ(a) > 0` for every nonzero polynomial `a : ℝ[X]`. -/
theorem optCenter_pos {a : ℝ[X]} (ha : a ≠ 0) : 0 < optCenter a :=
  div_pos (momentFunctional_pos ha 2) (momentFunctional_pos ha 1)

/-- Optimal Rayleigh value `η(a) = ρ(a) * μ(a)^2` associated with a polynomial `a`. -/
def optEta (a : ℝ[X]) : ℝ :=
  rhoObj a * (optCenter a) ^ 2

theorem optEta_def (a : ℝ[X]) :
    optEta a = rhoObj a * (optCenter a) ^ 2 :=
  rfl

/-- Strict positivity `η(a) > 0` for every nonzero polynomial `a : ℝ[X]`. -/
theorem optEta_pos {a : ℝ[X]} (ha : a ≠ 0) : 0 < optEta a :=
  mul_pos (rhoObj_pos ha) (sq_pos_of_pos (optCenter_pos ha))

private lemma natDegree_X_sub_C_sq_sub_C (c d : ℝ) :
    ((Polynomial.X - Polynomial.C c) ^ 2 - Polynomial.C d).natDegree = 2 := by
  have h1 : ((Polynomial.X - Polynomial.C c) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hlt : (Polynomial.C d).natDegree < ((Polynomial.X - Polynomial.C c) ^ 2).natDegree := by
    rw [h1, Polynomial.natDegree_C]
    exact Nat.zero_lt_two
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h1]

private lemma monic_X_sub_C_sq_sub_C (c d : ℝ) :
    ((Polynomial.X - Polynomial.C c) ^ 2 - Polynomial.C d).Monic := by
  have hm : ((Polynomial.X - Polynomial.C c) ^ 2).Monic := (Polynomial.monic_X_sub_C c).pow 2
  have hlt : (Polynomial.C d).degree < ((Polynomial.X - Polynomial.C c) ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one]
    exact (Polynomial.degree_C_le).trans_lt (by decide)
  exact hm.sub_of_left hlt

/-- Quadratic loss polynomial `R_a(t) = (t - μ(a))^2 - η(a)`. -/
def lossPoly (a : ℝ[X]) : ℝ[X] :=
  (Polynomial.X - Polynomial.C (optCenter a)) ^ 2 - Polynomial.C (optEta a)

theorem lossPoly_def (a : ℝ[X]) :
    lossPoly a = (Polynomial.X - Polynomial.C (optCenter a)) ^ 2 - Polynomial.C (optEta a) :=
  rfl

/-- `lossPoly a` is monic for every `a : ℝ[X]`. -/
theorem lossPoly_monic (a : ℝ[X]) : (lossPoly a).Monic := by
  rw [lossPoly_def]
  exact monic_X_sub_C_sq_sub_C (optCenter a) (optEta a)

/-- `lossPoly a` has exact degree `2` for every `a : ℝ[X]`. -/
theorem natDegree_lossPoly (a : ℝ[X]) : (lossPoly a).natDegree = 2 := by
  rw [lossPoly_def]
  exact natDegree_X_sub_C_sq_sub_C (optCenter a) (optEta a)

private lemma integral_sq_mul_exp_neg_eq (a : ℝ[X]) :
    ∫ t in Set.Ioi (0 : ℝ), (a.eval t) ^ 2 * Real.exp (-t) = momentFunctional 0 a := by
  rw [momentFunctional_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [pow_zero, one_mul, mul_comm]

private lemma integral_sub_sq_mul_exp_neg_eq (a : ℝ[X]) (mu : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-t) =
      momentFunctional 2 a - 2 * mu * momentFunctional 1 a + mu ^ 2 * momentFunctional 0 a := by
  have hint0 := integrableOn_pow_mul_exp_neg_mul_sq 0 a
  have hint1 := integrableOn_pow_mul_exp_neg_mul_sq 1 a
  have hint2 := integrableOn_pow_mul_exp_neg_mul_sq 2 a
  have heq : (fun t : ℝ ↦ (t - mu) ^ 2 * (a.eval t) ^ 2 * Real.exp (-t)) =
      fun t : ℝ ↦ (t ^ 2 * Real.exp (-t) * (a.eval t) ^ 2 -
        (2 * mu) * (t ^ 1 * Real.exp (-t) * (a.eval t) ^ 2)) +
        mu ^ 2 * (t ^ 0 * Real.exp (-t) * (a.eval t) ^ 2) := by
    ext t
    ring
  rw [heq]
  have hsub_int : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t) * (a.eval t) ^ 2 -
      (2 * mu) * (t ^ 1 * Real.exp (-t) * (a.eval t) ^ 2)) (Set.Ioi 0) :=
    hint2.sub (hint1.const_mul (2 * mu))
  rw [integral_add hsub_int (hint0.const_mul (mu ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * mu)), integral_const_mul, integral_const_mul,
    ← momentFunctional_def, ← momentFunctional_def, ← momentFunctional_def]

/-- Moment expansion of the joint functional:
`J(a, μ) = (Q_2(a) - 2 μ Q_1(a) + μ^2 Q_0(a)) / (μ^2 Q_0(a))`. -/
theorem jointQuotient_eq_moments (a : ℝ[X]) (mu : ℝ) :
    jointQuotient a mu =
      (momentFunctional 2 a - 2 * mu * momentFunctional 1 a + mu ^ 2 * momentFunctional 0 a) /
        (mu ^ 2 * momentFunctional 0 a) := by
  rw [jointQuotient_def, integral_sub_sq_mul_exp_neg_eq, integral_sq_mul_exp_neg_eq]

/-- Moment expansion of the Rayleigh quotient:
`Λ_μ(a) = (Q_2(a) - 2 μ Q_1(a) + μ^2 Q_0(a)) / Q_0(a)`. -/
theorem rayleighQuotient_eq_moments (mu : ℝ) (a : ℝ[X]) :
    rayleighQuotient mu a =
      (momentFunctional 2 a - 2 * mu * momentFunctional 1 a + mu ^ 2 * momentFunctional 0 a) /
        momentFunctional 0 a := by
  rw [rayleighQuotient_def, integral_sub_sq_mul_exp_neg_eq, integral_sq_mul_exp_neg_eq]

/-- Coefficient vector `(a_0, ..., a_m)` of a polynomial `a : ℝ[X]` in the monomial basis of
`P_m`. -/
def polyCoeffVec (m : ℕ) (a : ℝ[X]) : Fin (m + 1) → ℝ :=
  fun i ↦ a.coeff i

/-- Definitional expansion of `polyCoeffVec`. -/
theorem polyCoeffVec_def (m : ℕ) (a : ℝ[X]) :
    polyCoeffVec m a = fun i : Fin (m + 1) ↦ a.coeff i :=
  rfl

@[simp]
theorem polyCoeffVec_apply (m : ℕ) (a : ℝ[X]) (i : Fin (m + 1)) :
    polyCoeffVec m a i = a.coeff i :=
  rfl

/-- `(m + 1) × (m + 1)` Hankel moment matrix `H_k = ((i + j + k)!)_{i,j=0}^m`. -/
def hankelMomentMatrix (m k : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ (((i : ℕ) + (j : ℕ) + k)! : ℝ)

/-- Definitional expansion of `hankelMomentMatrix`. -/
theorem hankelMomentMatrix_def (m k : ℕ) :
    hankelMomentMatrix m k = Matrix.of fun i j : Fin (m + 1) ↦ (((i : ℕ) + (j : ℕ) + k)! : ℝ) :=
  rfl

@[simp]
theorem hankelMomentMatrix_apply (m k : ℕ) (i j : Fin (m + 1)) :
    hankelMomentMatrix m k i j = (((i : ℕ) + (j : ℕ) + k)! : ℝ) :=
  rfl

/-- Quadratic-form representation `Q_k(a) = aᵀ H_k a` for any `a ∈ P_m`. -/
theorem momentFunctional_eq_hankelMomentMatrix {m : ℕ} (k : ℕ) {a : ℝ[X]}
    (hadeg : a.natDegree ≤ m) :
    momentFunctional k a =
      dotProduct (polyCoeffVec m a) ((hankelMomentMatrix m k).mulVec (polyCoeffVec m a)) := by
  rw [momentFunctional_eq_sum_of_natDegree_le k m hadeg, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [polyCoeffVec_apply, hankelMomentMatrix_apply]
  ring

/-- Coefficient-space matrix representation of the Rayleigh quotient:
`Λ_μ(a) = aᵀ (H_2 - 2 μ H_1 + μ^2 H_0) a / (aᵀ H_0 a)` for any `a ∈ P_m`. -/
theorem rayleighQuotient_eq_hankelMomentMatrix {m : ℕ} (mu : ℝ) {a : ℝ[X]}
    (hadeg : a.natDegree ≤ m) :
    rayleighQuotient mu a =
      dotProduct (polyCoeffVec m a)
        ((hankelMomentMatrix m 2 - (2 * mu) • hankelMomentMatrix m 1 +
          mu ^ 2 • hankelMomentMatrix m 0).mulVec (polyCoeffVec m a)) /
        dotProduct (polyCoeffVec m a)
          ((hankelMomentMatrix m 0).mulVec (polyCoeffVec m a)) := by
  rw [rayleighQuotient_eq_moments, momentFunctional_eq_hankelMomentMatrix 2 hadeg,
    momentFunctional_eq_hankelMomentMatrix 1 hadeg, momentFunctional_eq_hankelMomentMatrix 0 hadeg]
  congr 1
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- Every Hankel moment matrix `H_k` is symmetric (`IsHermitian`). -/
theorem hankelMomentMatrix_isHermitian (m k : ℕ) : (hankelMomentMatrix m k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hankelMomentMatrix_apply]
  rw [Nat.add_comm (j : ℕ) (i : ℕ)]

/-- Every Hankel moment matrix `H_k` (`k : ℕ`) is strictly positive definite. -/
theorem hankelMomentMatrix_posDef (m k : ℕ) : (hankelMomentMatrix m k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hankelMomentMatrix_isHermitian m k, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  have hv : v ≠ 0 := by
    intro hv0
    apply hx
    ext i
    exact congr_arg (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ w i) hv0
  have ha_ne : polyOfVec m v ≠ 0 := polyOfVec_ne_zero hv
  have hadeg : (polyOfVec m v).natDegree ≤ m := natDegree_polyOfVec_le m v
  have hvec : polyCoeffVec m (polyOfVec m v) = x := by
    ext i
    exact coeff_polyOfVec m v i
  have hstar : star x = x := rfl
  rw [hstar, ← hvec, ← momentFunctional_eq_hankelMomentMatrix k hadeg]
  exact momentFunctional_pos ha_ne k

/-- Positive definiteness of the base Hankel moment matrix `H_0 = ((i + j)!)_{i,j=0}^m`. -/
theorem hankelMomentMatrix_zero_posDef (m : ℕ) : (hankelMomentMatrix m 0).PosDef :=
  hankelMomentMatrix_posDef m 0

/-- Exact excess formula
`J(a, μ) - ρ(a) = (Q_2(a) - μ Q_1(a))^2 / (μ^2 Q_0(a) Q_2(a))` for `a ≠ 0` and `μ ≠ 0`. -/
theorem jointQuotient_sub_rhoObj {a : ℝ[X]} (ha : a ≠ 0) {mu : ℝ} (hmu : mu ≠ 0) :
    jointQuotient a mu - rhoObj a =
      (momentFunctional 2 a - mu * momentFunctional 1 a) ^ 2 /
        (mu ^ 2 * momentFunctional 0 a * momentFunctional 2 a) := by
  rw [jointQuotient_eq_moments, rhoObj_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h2 : momentFunctional 2 a ≠ 0 := (momentFunctional_pos ha 2).ne'
  field_simp
  ring

/-- Lower bound `ρ(a) ≤ J(a, μ)` for all `a ≠ 0` and `μ > 0`. -/
theorem rhoObj_le_jointQuotient {a : ℝ[X]} (ha : a ≠ 0) {mu : ℝ} (hmu : 0 < mu) :
    rhoObj a ≤ jointQuotient a mu := by
  rw [← sub_nonneg, jointQuotient_sub_rhoObj ha hmu.ne']
  have h0 : 0 < momentFunctional 0 a := momentFunctional_pos ha 0
  have h2 : 0 < momentFunctional 2 a := momentFunctional_pos ha 2
  positivity

/-- Attainment `J(a, μ(a)) = ρ(a)` at the optimal center `μ(a) = Q_2(a) / Q_1(a)`. -/
theorem jointQuotient_optCenter_eq {a : ℝ[X]} (ha : a ≠ 0) :
    jointQuotient a (optCenter a) = rhoObj a := by
  rw [← sub_eq_zero, jointQuotient_sub_rhoObj ha (optCenter_pos ha).ne', optCenter_def]
  have h1 : momentFunctional 1 a ≠ 0 := (momentFunctional_pos ha 1).ne'
  have hzero : momentFunctional 2 a -
      momentFunctional 2 a / momentFunctional 1 a * momentFunctional 1 a = 0 := by
    rw [div_mul_cancel₀ _ h1, sub_self]
  rw [hzero, sq, zero_mul, zero_div]

/-- Value `Λ_{μ(a)}(a) = η(a)` of the Rayleigh quotient at the optimal center `μ(a)`. -/
theorem rayleighQuotient_optCenter_eq {a : ℝ[X]} (ha : a ≠ 0) :
    rayleighQuotient (optCenter a) a = optEta a := by
  have h := congr_arg (· * (optCenter a) ^ 2) (jointQuotient_optCenter_eq ha)
  rw [jointQuotient_eq_rayleighQuotient_div,
    div_mul_cancel₀ _ (sq_pos_of_pos (optCenter_pos ha)).ne', ← optEta_def] at h
  exact h

/-- Joint optimality of `(a_star, optCenter a_star)` for `J(a, μ)` over `P_m \ {0} × (0, ∞)`
whenever `a_star` minimizes `ρ` on `P_m \ {0}`. -/
theorem joint_min_of_closedOptimizer {m : ℕ} {a_star : ℝ[X]} (ha_star : a_star ≠ 0)
    (hadeg_star : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → ∀ mu > 0,
      jointQuotient a_star (optCenter a_star) ≤ jointQuotient a mu := by
  intro a ha hadeg mu hmu
  rw [jointQuotient_optCenter_eq ha_star, closedOptRho_eq_of_isMin ha_star hadeg_star hmin]
  exact (closedOptRho_le ha hadeg).trans (rhoObj_le_jointQuotient ha hmu)

/-- Probabilistic identification of `ρ(a)` as `Var(T_a) / E[T_a^2]` for the unit-rate
randomizer `T_a` distributed as `kernelMeasure 1 a`. -/
theorem variance_div_integral_sq_kernelMeasure {a : ℝ[X]} (ha : a ≠ 0) :
    ProbabilityTheory.variance id (kernelMeasure 1 a) /
      (∫ u, u ^ 2 ∂(kernelMeasure 1 a)) = rhoObj a := by
  rw [variance_kernelMeasure one_pos ha, integral_sq_kernelMeasure one_pos ha, rhoObj_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h2 : momentFunctional 2 a ≠ 0 := (momentFunctional_pos ha 2).ne'
  field_simp

/-- Probabilistic identification of `optCenter a` as `E[T_a^2] / E[T_a]` for `kernelMeasure 1 a`. -/
theorem optCenter_eq_kernelMeasure {a : ℝ[X]} (ha : a ≠ 0) :
    (∫ u, u ^ 2 ∂(kernelMeasure 1 a)) / (∫ u, u ∂(kernelMeasure 1 a)) = optCenter a := by
  rw [integral_sq_kernelMeasure one_pos ha, integral_id_kernelMeasure one_pos ha, optCenter_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  field_simp

/-! ### Shifted quadratic form, first-variation Euler equation, and orthogonality space -/

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (Set.Ioi 0) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine (integrableOn_pow_mul_exp_neg_mul_sq 0 (Polynomial.X ^ k)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Polynomial.eval_pow, Polynomial.eval_X, pow_zero, one_mul]
    ring
  · refine (integrableOn_pow_mul_exp_neg_mul_sq 1 (Polynomial.X ^ k)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Polynomial.eval_pow, Polynomial.eval_X, pow_one]
    ring

private lemma integrableOn_poly_mul_exp_neg (p q : ℝ[X]) :
    IntegrableOn (fun t : ℝ ↦ p.eval t * q.eval t * Real.exp (-t)) (Set.Ioi 0) := by
  have heq : (fun t : ℝ ↦ p.eval t * q.eval t * Real.exp (-t)) =
      fun t : ℝ ↦ ∑ r ∈ Finset.range ((p * q).natDegree + 1),
        (p * q).coeff r * (t ^ r * Real.exp (-t)) := by
    ext t
    rw [← Polynomial.eval_mul, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [heq]
  exact integrable_finsetSum (Finset.range ((p * q).natDegree + 1)) fun r _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi r).const_mul ((p * q).coeff r)

private lemma integral_quad_sub_const_mul_sq (mu_star eta_star : ℝ) (b : ℝ[X]) :
    ∫ t in Set.Ioi (0 : ℝ),
      (((Polynomial.X - Polynomial.C mu_star) ^ 2 - Polynomial.C eta_star).eval t) *
        (b.eval t) ^ 2 * Real.exp (-t) =
      (∫ t in Set.Ioi (0 : ℝ), (t - mu_star) ^ 2 * (b.eval t) ^ 2 * Real.exp (-t)) -
        eta_star * momentFunctional 0 b := by
  let f₁ : ℝ → ℝ := fun t ↦ (t - mu_star) ^ 2 * (b.eval t) ^ 2 * Real.exp (-t)
  let f₂ : ℝ → ℝ := fun t ↦ (b.eval t) ^ 2 * Real.exp (-t)
  have hf₁ : IntegrableOn f₁ (Set.Ioi 0) := by
    have heq : f₁ = fun t : ℝ ↦
        ((Polynomial.X - Polynomial.C mu_star) ^ 2).eval t * (b ^ 2).eval t * Real.exp (-t) := by
      ext t
      simp only [f₁, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [heq]
    exact integrableOn_poly_mul_exp_neg _ _
  have hf₂ : IntegrableOn f₂ (Set.Ioi 0) := by
    have heq : f₂ = fun t : ℝ ↦ (1 : ℝ[X]).eval t * (b ^ 2).eval t * Real.exp (-t) := by
      ext t
      simp only [f₂, Polynomial.eval_one, Polynomial.eval_pow, one_mul]
    rw [heq]
    exact integrableOn_poly_mul_exp_neg _ _
  have hsub : (fun t : ℝ ↦
      (((Polynomial.X - Polynomial.C mu_star) ^ 2 - Polynomial.C eta_star).eval t) *
        (b.eval t) ^ 2 * Real.exp (-t)) = fun t : ℝ ↦ f₁ t - eta_star * f₂ t := by
    ext t
    simp only [f₁, f₂, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  rw [hsub, integral_sub hf₁ (hf₂.const_mul eta_star), integral_const_mul,
    integral_sq_mul_exp_neg_eq]

/-- Minimum characterization `η_* = inf_{0 ≠ a, deg a ≤ m} Λ_{μ_*}(a)` for a minimizer
`(a_*, μ_*)` of `a ↦ J(a, μ_*)`. -/
theorem rayleighQuotient_min_eq {m : ℕ} {a_star : ℝ[X]} {mu_star : ℝ}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m) (hmu : 0 < mu_star)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m →
      jointQuotient a_star mu_star ≤ jointQuotient a mu_star) :
    jointQuotient a_star mu_star * mu_star ^ 2 =
      sInf { r : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree ≤ m ∧ r = rayleighQuotient mu_star a } := by
  have heq : jointQuotient a_star mu_star * mu_star ^ 2 = rayleighQuotient mu_star a_star := by
    rw [jointQuotient_eq_rayleighQuotient_div, div_mul_cancel₀ _ (sq_pos_of_pos hmu).ne']
  rw [heq]
  refine le_antisymm ?_ (csInf_le ⟨0, ?_⟩ ⟨a_star, ha, hadeg, rfl⟩)
  · refine le_csInf ⟨rayleighQuotient mu_star a_star, ⟨a_star, ha, hadeg, rfl⟩⟩ ?_
    rintro r ⟨a, ha', hadeg', rfl⟩
    have hJ := hmin a ha' hadeg'
    rw [jointQuotient_eq_rayleighQuotient_div, jointQuotient_eq_rayleighQuotient_div] at hJ
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hmu)).mp hJ
  · rintro r ⟨a, _, _, rfl⟩
    rw [rayleighQuotient_def]
    refine div_nonneg (integral_nonneg_of_ae ?_) (integral_nonneg_of_ae ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      positivity

/-- Nonnegativity of the shifted quadratic form `∫_0^∞ R_*(t) b(t)^2 e^{-t} dt ≥ 0` for all
`b ∈ P_m` at any polynomial-direction minimizer `(a_*, μ_*)`. -/
theorem shifted_form_nonneg {m : ℕ} {a_star : ℝ[X]} {mu_star : ℝ}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m) (hmu : 0 < mu_star)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m →
      jointQuotient a_star mu_star ≤ jointQuotient a mu_star) :
    let eta_star := jointQuotient a_star mu_star * mu_star ^ 2
    let R_star := (Polynomial.X - Polynomial.C mu_star) ^ 2 - Polynomial.C eta_star
    ∀ b : ℝ[X], b.natDegree ≤ m →
      0 ≤ ∫ t in Set.Ioi (0 : ℝ), R_star.eval t * (b.eval t) ^ 2 * Real.exp (-t) := by
  intro eta_star R_star b hbdeg
  rw [integral_quad_sub_const_mul_sq, sub_nonneg]
  rcases eq_or_ne b 0 with rfl | hb
  · have hQ0 : momentFunctional 0 (0 : ℝ[X]) = 0 := by
      rw [momentFunctional_def]
      simp
    simp [hQ0]
  · have heta_eq := rayleighQuotient_min_eq ha hadeg hmu hmin
    have hle : eta_star ≤ rayleighQuotient mu_star b := by
      dsimp only [eta_star]
      rw [heta_eq]
      refine csInf_le ⟨0, ?_⟩ ⟨b, hb, hbdeg, rfl⟩
      rintro r ⟨a, _, _, rfl⟩
      rw [rayleighQuotient_def]
      refine div_nonneg (integral_nonneg_of_ae ?_) (integral_nonneg_of_ae ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        positivity
    rw [rayleighQuotient_def, integral_sq_mul_exp_neg_eq] at hle
    exact (le_div_iff₀ (momentFunctional_pos hb 0)).mp hle

/-- Exact vanishing `∫_0^∞ R_*(t) a_*(t)^2 e^{-t} dt = 0` at `b = a_*`. -/
theorem shifted_form_self_eq_zero {a_star : ℝ[X]} {mu_star : ℝ}
    (ha : a_star ≠ 0) (hmu : 0 < mu_star) :
    let eta_star := jointQuotient a_star mu_star * mu_star ^ 2
    let R_star := (Polynomial.X - Polynomial.C mu_star) ^ 2 - Polynomial.C eta_star
    ∫ t in Set.Ioi (0 : ℝ), R_star.eval t * (a_star.eval t) ^ 2 * Real.exp (-t) = 0 := by
  intro eta_star R_star
  rw [integral_quad_sub_const_mul_sq, sub_eq_zero]
  have hQ0 : momentFunctional 0 a_star ≠ 0 := (momentFunctional_pos ha 0).ne'
  have hden : mu_star ^ 2 * momentFunctional 0 a_star ≠ 0 :=
    mul_ne_zero (sq_pos_of_pos hmu).ne' hQ0
  dsimp only [eta_star]
  rw [jointQuotient_def, integral_sq_mul_exp_neg_eq]
  field_simp

/-- First-variation Euler orthogonality: for any minimizer `(a_*, μ_*)` of `a ↦ J(a, μ_*)`
over `P_m \ {0}`, `∫_0^∞ R_*(t) a_*(t) b(t) e^{-t} dt = 0` for all `b ∈ P_m`. -/
theorem first_variation_euler_integral {m : ℕ} {a_star : ℝ[X]} {mu_star : ℝ}
    (ha : a_star ≠ 0) (hadeg : a_star.natDegree ≤ m) (hmu : 0 < mu_star)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m →
      jointQuotient a_star mu_star ≤ jointQuotient a mu_star) :
    let eta_star := jointQuotient a_star mu_star * mu_star ^ 2
    let R_star := (Polynomial.X - Polynomial.C mu_star) ^ 2 - Polynomial.C eta_star
    ∀ b : ℝ[X], b.natDegree ≤ m →
      ∫ t in Set.Ioi (0 : ℝ), R_star.eval t * a_star.eval t * b.eval t * Real.exp (-t) = 0 := by
  intro eta_star R_star b hbdeg
  set A : ℝ := ∫ t in Set.Ioi (0 : ℝ), R_star.eval t * (a_star.eval t) ^ 2 * Real.exp (-t)
  set B : ℝ := ∫ t in Set.Ioi (0 : ℝ), R_star.eval t * a_star.eval t * b.eval t * Real.exp (-t)
  set C : ℝ := ∫ t in Set.Ioi (0 : ℝ), R_star.eval t * (b.eval t) ^ 2 * Real.exp (-t)
  have hA : A = 0 := shifted_form_self_eq_zero ha hmu
  have hC : 0 ≤ C := shifted_form_nonneg ha hadeg hmu hmin b hbdeg
  have hintA : IntegrableOn
      (fun t : ℝ ↦ R_star.eval t * (a_star.eval t) ^ 2 * Real.exp (-t)) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ R_star.eval t * (a_star.eval t) ^ 2 * Real.exp (-t)) =
        fun t : ℝ ↦ R_star.eval t * (a_star ^ 2).eval t * Real.exp (-t) := by
      ext t; simp only [Polynomial.eval_pow]
    rw [heq]
    exact integrableOn_poly_mul_exp_neg R_star (a_star ^ 2)
  have hintB : IntegrableOn
      (fun t : ℝ ↦ R_star.eval t * a_star.eval t * b.eval t * Real.exp (-t)) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ R_star.eval t * a_star.eval t * b.eval t * Real.exp (-t)) =
        fun t : ℝ ↦ (R_star * a_star).eval t * b.eval t * Real.exp (-t) := by
      ext t; simp only [Polynomial.eval_mul]
    rw [heq]
    exact integrableOn_poly_mul_exp_neg (R_star * a_star) b
  have hintC : IntegrableOn
      (fun t : ℝ ↦ R_star.eval t * (b.eval t) ^ 2 * Real.exp (-t)) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ R_star.eval t * (b.eval t) ^ 2 * Real.exp (-t)) =
        fun t : ℝ ↦ R_star.eval t * (b ^ 2).eval t * Real.exp (-t) := by
      ext t; simp only [Polynomial.eval_pow]
    rw [heq]
    exact integrableOn_poly_mul_exp_neg R_star (b ^ 2)
  have hquad_all : ∀ ε : ℝ, 0 ≤ 2 * ε * B + ε ^ 2 * C := by
    intro ε
    let p : ℝ[X] := a_star + Polynomial.C ε * b
    have hpdeg : p.natDegree ≤ m :=
      (Polynomial.natDegree_add_le_of_le hadeg
        ((Polynomial.natDegree_C_mul_le ε b).trans hbdeg)).trans_eq (max_self m)
    have hnonneg := shifted_form_nonneg ha hadeg hmu hmin p hpdeg
    have hintAB : IntegrableOn
        (fun t : ℝ ↦ R_star.eval t * (a_star.eval t) ^ 2 * Real.exp (-t) +
          (2 * ε) * (R_star.eval t * a_star.eval t * b.eval t * Real.exp (-t))) (Set.Ioi 0) :=
      hintA.add (hintB.const_mul (2 * ε))
    have hsplit :
        ∫ t in Set.Ioi (0 : ℝ), R_star.eval t * (p.eval t) ^ 2 * Real.exp (-t) =
          (∫ t in Set.Ioi (0 : ℝ), R_star.eval t * (a_star.eval t) ^ 2 * Real.exp (-t)) +
            (2 * ε) *
              (∫ t in Set.Ioi (0 : ℝ),
                R_star.eval t * a_star.eval t * b.eval t * Real.exp (-t)) +
            ε ^ 2 *
              (∫ t in Set.Ioi (0 : ℝ), R_star.eval t * (b.eval t) ^ 2 * Real.exp (-t)) := by
      calc
        ∫ t in Set.Ioi (0 : ℝ), R_star.eval t * (p.eval t) ^ 2 * Real.exp (-t)
          = ∫ t in Set.Ioi (0 : ℝ),
              ((R_star.eval t * (a_star.eval t) ^ 2 * Real.exp (-t) +
                (2 * ε) * (R_star.eval t * a_star.eval t * b.eval t * Real.exp (-t))) +
              ε ^ 2 * (R_star.eval t * (b.eval t) ^ 2 * Real.exp (-t))) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
            ring
        _ = (∫ t in Set.Ioi (0 : ℝ),
              (R_star.eval t * (a_star.eval t) ^ 2 * Real.exp (-t) +
                (2 * ε) * (R_star.eval t * a_star.eval t * b.eval t * Real.exp (-t)))) +
              ∫ t in Set.Ioi (0 : ℝ),
                ε ^ 2 * (R_star.eval t * (b.eval t) ^ 2 * Real.exp (-t)) :=
            integral_add hintAB (hintC.const_mul (ε ^ 2))
        _ = _ := by
            rw [integral_add hintA (hintB.const_mul (2 * ε)), integral_const_mul,
              integral_const_mul]
    rw [hsplit] at hnonneg
    change 0 ≤ A + 2 * ε * B + ε ^ 2 * C at hnonneg
    linarith
  have hC1 : 0 < C + 1 := by linarith
  have htest := hquad_all (-B / (C + 1))
  have hident : 2 * (-B / (C + 1)) * B + (-B / (C + 1)) ^ 2 * C =
      -(B ^ 2 * (C + 2)) / (C + 1) ^ 2 := by
    have hC1_ne : C + 1 ≠ 0 := hC1.ne'
    field_simp
    ring
  rw [hident] at htest
  have hmul := mul_nonneg htest (sq_nonneg (C + 1))
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hC1).ne'] at hmul
  have hprod : B ^ 2 * (C + 2) ≤ 0 := by linarith
  have hC2 : 0 < C + 2 := by linarith
  have hB2_le : B ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hprod hC2
  exact sq_eq_zero_iff.mp (le_antisymm hB2_le (sq_nonneg B))

private lemma quad_sub_const_optCenter_eq_lossPoly {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    (Polynomial.X - Polynomial.C (optCenter a_star)) ^ 2 -
      Polynomial.C (jointQuotient a_star (optCenter a_star) * (optCenter a_star) ^ 2) =
      lossPoly a_star := by
  rw [jointQuotient_optCenter_eq ha, ← optEta_def, lossPoly_def]

/-- Specialization of shifted-form nonnegativity to a global optimizer `a_star` of `ρ` on
`P_m \ {0}` with optimal center `optCenter a_star`. -/
theorem shifted_form_nonneg_of_optimizer {m : ℕ} {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    ∀ b : ℝ[X], b.natDegree ≤ m →
      0 ≤ ∫ t in Set.Ioi (0 : ℝ), (lossPoly a_star).eval t * (b.eval t) ^ 2 * Real.exp (-t) := by
  have h := shifted_form_nonneg ha hadeg (optCenter_pos ha)
    (fun a ha' hadeg' ↦
      joint_min_of_closedOptimizer ha hadeg hmin a ha' hadeg' _ (optCenter_pos ha))
  dsimp only at h
  rwa [quad_sub_const_optCenter_eq_lossPoly ha] at h

/-- Specialization of shifted-form vanishing at `b = a_star` for any `a_star ≠ 0`. -/
theorem shifted_form_self_eq_zero_of_optimizer {a_star : ℝ[X]} (ha : a_star ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ),
      (lossPoly a_star).eval t * (a_star.eval t) ^ 2 * Real.exp (-t) = 0 := by
  have h := shifted_form_self_eq_zero ha (optCenter_pos ha)
  dsimp only at h
  rwa [quad_sub_const_optCenter_eq_lossPoly ha] at h

/-- Specialization of first-variation Euler orthogonality to a global optimizer `a_star` of `ρ`
on `P_m \ {0}`: `∫_0^∞ R_{a_*}(t) a_*(t) b(t) e^{-t} dt = 0` for all `b ∈ P_m`. -/
theorem first_variation_of_optimizer {m : ℕ} {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    ∀ b : ℝ[X], b.natDegree ≤ m →
      ∫ t in Set.Ioi (0 : ℝ),
        (lossPoly a_star).eval t * a_star.eval t * b.eval t * Real.exp (-t) = 0 := by
  have h := first_variation_euler_integral ha hadeg (optCenter_pos ha)
    (fun a ha' hadeg' ↦
      joint_min_of_closedOptimizer ha hadeg hmin a ha' hadeg' _ (optCenter_pos ha))
  dsimp only at h
  rwa [quad_sub_const_optCenter_eq_lossPoly ha] at h

/-- Degree containment `q_* = R_{a_*} a_* ∈ P_{m+2}` whenever `deg(a_*) ≤ m`. -/
theorem natDegree_lossPoly_mul_le {m : ℕ} {a_star : ℝ[X]} (hadeg : a_star.natDegree ≤ m) :
    (lossPoly a_star * a_star).natDegree ≤ m + 2 := by
  calc
    (lossPoly a_star * a_star).natDegree
      ≤ (lossPoly a_star).natDegree + a_star.natDegree := Polynomial.natDegree_mul_le
    _ = 2 + a_star.natDegree := by rw [natDegree_lossPoly]
    _ ≤ m + 2 := by omega

/-- Weighted orthogonality `q_* = R_{a_*} a_* ⊥ P_m` for any global optimizer `a_star` of `ρ`
on `P_m \ {0}`. -/
theorem lossPoly_mul_orthogonal_of_optimizer {m : ℕ} {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    ∀ b : ℝ[X], b.natDegree ≤ m →
      ∫ t in Set.Ioi (0 : ℝ), (lossPoly a_star * a_star).eval t * b.eval t * Real.exp (-t) = 0 := by
  intro b hb
  have h := first_variation_of_optimizer ha hadeg hmin b hb
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans h
  rw [Polynomial.eval_mul]

/-- The two-dimensional subspace `P_{m+2} ∩ P_m^⊥` of real polynomials of degree at most `m + 2`
orthogonal to `P_m` with respect to the exponential weight `e^{-t}` on `(0, ∞)`. -/
def laguerreOrthogonalSubspace (m : ℕ) : Submodule ℝ ℝ[X] where
  carrier := { q : ℝ[X] | q.natDegree ≤ m + 2 ∧
    ∀ b : ℝ[X], b.natDegree ≤ m →
      ∫ t in Set.Ioi (0 : ℝ), q.eval t * b.eval t * Real.exp (-t) = 0 }
  zero_mem' := ⟨by simp, fun b _ ↦ by simp⟩
  add_mem' := by
    rintro p q ⟨hpdeg, hporth⟩ ⟨hqdeg, hqorth⟩
    refine ⟨(Polynomial.natDegree_add_le_of_le hpdeg hqdeg).trans_eq (max_self (m + 2)),
      fun b hb ↦ ?_⟩
    have hintp := integrableOn_poly_mul_exp_neg p b
    have hintq := integrableOn_poly_mul_exp_neg q b
    have heq : (fun t : ℝ ↦ (p + q).eval t * b.eval t * Real.exp (-t)) =
        fun t : ℝ ↦ p.eval t * b.eval t * Real.exp (-t) +
          q.eval t * b.eval t * Real.exp (-t) := by
      ext t; simp only [Polynomial.eval_add]; ring
    rw [heq, integral_add hintp hintq, hporth b hb, hqorth b hb, add_zero]
  smul_mem' := by
    rintro c p ⟨hpdeg, hporth⟩
    refine ⟨(Polynomial.natDegree_smul_le c p).trans hpdeg, fun b hb ↦ ?_⟩
    have heq : (fun t : ℝ ↦ (c • p).eval t * b.eval t * Real.exp (-t)) =
        fun t : ℝ ↦ c * (p.eval t * b.eval t * Real.exp (-t)) := by
      ext t; simp only [Polynomial.eval_smul, smul_eq_mul]; ring
    rw [heq, integral_const_mul, hporth b hb, mul_zero]

/-- Membership characterization for `laguerreOrthogonalSubspace m`. -/
theorem mem_laguerreOrthogonalSubspace_iff (m : ℕ) (q : ℝ[X]) :
    q ∈ laguerreOrthogonalSubspace m ↔
      q.natDegree ≤ m + 2 ∧
        ∀ b : ℝ[X], b.natDegree ≤ m →
          ∫ t in Set.Ioi (0 : ℝ), q.eval t * b.eval t * Real.exp (-t) = 0 :=
  Iff.rfl

/-- For any global optimizer `a_star` of `ρ` on `P_m \ {0}`, the product `q_* = R_{a_*} a_*`
belongs to `P_{m+2} ∩ P_m^⊥`. -/
theorem lossPoly_mul_mem_laguerreOrthogonalSubspace {m : ℕ} {a_star : ℝ[X]} (ha : a_star ≠ 0)
    (hadeg : a_star.natDegree ≤ m)
    (hmin : ∀ a : ℝ[X], a ≠ 0 → a.natDegree ≤ m → rhoObj a_star ≤ rhoObj a) :
    lossPoly a_star * a_star ∈ laguerreOrthogonalSubspace m :=
  ⟨natDegree_lossPoly_mul_le hadeg, lossPoly_mul_orthogonal_of_optimizer ha hadeg hmin⟩

private lemma genLaguerre_mem_laguerreOrthogonalSubspace {m n : ℕ} (hm : m < n) (hn : n ≤ m + 2) :
    Polynomial.genLaguerre ℝ 0 n ∈ laguerreOrthogonalSubspace m := by
  refine ⟨(Polynomial.natDegree_genLaguerre ℝ 0 n).le.trans hn, fun b hb ↦ ?_⟩
  have hb_lt : b.natDegree < n := lt_of_le_of_lt hb hm
  have h := Polynomial.integral_poly_mul_genLaguerre_eq_zero (by norm_num : (-1 : ℝ) < 0) hb_lt
  refine (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans h
  rw [Real.rpow_zero, one_mul]
  ring

private lemma natDegree_sub_leading_le {p q : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n + 1)
    (hq_deg : q.natDegree = n + 1) (hq_ne : q ≠ 0) :
    (p - Polynomial.C (p.coeff (n + 1) / q.leadingCoeff) * q).natDegree ≤ n := by
  set r := p - Polynomial.C (p.coeff (n + 1) / q.leadingCoeff) * q
  rcases eq_or_ne r 0 with hr0 | hrne
  · simp [hr0]
  have hle : r.natDegree ≤ n + 1 :=
    (Polynomial.natDegree_sub_le_of_le hp
      ((Polynomial.natDegree_C_mul_le _ q).trans hq_deg.le)).trans_eq (max_self (n + 1))
  have hcoeff : r.coeff (n + 1) = 0 := by
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hqlc : q.coeff (n + 1) = q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hq_deg]
    rw [hqlc, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hq_ne), sub_self]
  refine Nat.le_of_lt_succ (lt_of_le_of_ne hle fun heq ↦ ?_)
  exact Polynomial.leadingCoeff_ne_zero.mpr hrne
    (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff)

/-- Dimension identity `dim(P_{m+2} ∩ P_m^⊥) = 2` for every `m : ℕ`. -/
theorem finrank_laguerreOrthogonalSubspace (m : ℕ) :
    Module.finrank ℝ (laguerreOrthogonalSubspace m) = 2 := by
  let L₁ : ℝ[X] := Polynomial.genLaguerre ℝ 0 (m + 1)
  let L₂ : ℝ[X] := Polynomial.genLaguerre ℝ 0 (m + 2)
  have hL₁_mem : L₁ ∈ laguerreOrthogonalSubspace m :=
    genLaguerre_mem_laguerreOrthogonalSubspace (Nat.lt_succ_self m) (Nat.le_succ (m + 1))
  have hL₂_mem : L₂ ∈ laguerreOrthogonalSubspace m :=
    genLaguerre_mem_laguerreOrthogonalSubspace (by omega) le_rfl
  have hL₁_deg : L₁.natDegree = m + 1 := Polynomial.natDegree_genLaguerre ℝ 0 (m + 1)
  have hL₂_deg : L₂.natDegree = m + 2 := Polynomial.natDegree_genLaguerre ℝ 0 (m + 2)
  have hL₁_ne : L₁ ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ 0 (m + 1)
  have hL₂_ne : L₂ ≠ 0 := Polynomial.genLaguerre_ne_zero ℝ 0 (m + 2)
  have hL₁_lc : L₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hL₁_ne
  have hL₂_lc : L₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hL₂_ne
  have hL₁_coeff2 : L₁.coeff (m + 2) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : L₁.natDegree < m + 2)
  have hL₁_coeff1 : L₁.coeff (m + 1) = L₁.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hL₁_deg]
  have hL₂_coeff2 : L₂.coeff (m + 2) = L₂.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hL₂_deg]
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] laguerreOrthogonalSubspace m :=
    { toFun := fun c ↦ c 0 • ⟨L₁, hL₁_mem⟩ + c 1 • ⟨L₂, hL₂_mem⟩
      map_add' := fun c d ↦ Subtype.ext (by simp [add_smul]; module)
      map_smul' := fun r c ↦ Subtype.ext (by simp [smul_add, smul_smul])
      invFun := fun q ↦
        ![((q : ℝ[X]) - Polynomial.C ((q : ℝ[X]).coeff (m + 2) / L₂.leadingCoeff) * L₂).coeff
            (m + 1) / L₁.leadingCoeff,
          (q : ℝ[X]).coeff (m + 2) / L₂.leadingCoeff]
      left_inv := fun c ↦ by
        ext i
        have hq2 : (c 0 • L₁ + c 1 • L₂).coeff (m + 2) / L₂.leadingCoeff = c 1 := by
          simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            hL₁_coeff2, mul_zero, zero_add, hL₂_coeff2, mul_div_cancel_right₀ _ hL₂_lc]
        fin_cases i
        · simp only [Submodule.coe_add, Submodule.coe_smul, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero]
          rw [hq2, ← Polynomial.smul_eq_C_mul, add_sub_cancel_right,
            AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hL₁_coeff1,
            mul_div_cancel_right₀ _ hL₁_lc]
        · simp only [Submodule.coe_add, Submodule.coe_smul, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          exact hq2
      right_inv := fun q ↦ by
        apply Subtype.ext
        set c₂ : ℝ := (q : ℝ[X]).coeff (m + 2) / L₂.leadingCoeff
        set q₁ : ℝ[X] := (q : ℝ[X]) - Polynomial.C c₂ * L₂
        set c₁ : ℝ := q₁.coeff (m + 1) / L₁.leadingCoeff
        set r : ℝ[X] := q₁ - Polynomial.C c₁ * L₁
        have hq_mem := q.2
        rw [mem_laguerreOrthogonalSubspace_iff] at hq_mem
        have hq₁_deg : q₁.natDegree ≤ m + 1 :=
          natDegree_sub_leading_le hq_mem.1 hL₂_deg hL₂_ne
        have hr_deg : r.natDegree ≤ m :=
          natDegree_sub_leading_le hq₁_deg hL₁_deg hL₁_ne
        have hr_mem : r ∈ laguerreOrthogonalSubspace m := by
          have hr_eq : r = (q : ℝ[X]) - c₂ • L₂ - c₁ • L₁ := by
            simp only [r, q₁, Polynomial.smul_eq_C_mul]
          rw [hr_eq]
          exact (laguerreOrthogonalSubspace m).sub_mem
            ((laguerreOrthogonalSubspace m).sub_mem q.2
              ((laguerreOrthogonalSubspace m).smul_mem c₂ hL₂_mem))
            ((laguerreOrthogonalSubspace m).smul_mem c₁ hL₁_mem)
        have hr_orth : ∫ t in Set.Ioi (0 : ℝ), r.eval t * r.eval t * Real.exp (-t) = 0 :=
          (mem_laguerreOrthogonalSubspace_iff m r).mp hr_mem |>.2 r hr_deg
        have hQ0 : momentFunctional 0 r = 0 := by
          rw [← integral_sq_mul_exp_neg_eq]
          refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hr_orth
          ring
        have hr_zero : r = 0 := by
          by_contra hr_ne
          exact (momentFunctional_pos hr_ne 0).ne' hQ0
        have hq_eq : (q : ℝ[X]) = c₁ • L₁ + c₂ • L₂ := by
          have hsub : (q : ℝ[X]) - (c₁ • L₁ + c₂ • L₂) = 0 := by
            simpa [r, q₁, Polynomial.smul_eq_C_mul, sub_sub, add_comm] using hr_zero
          exact sub_eq_zero.mp hsub
        simpa [c₁, c₂, q₁] using hq_eq.symm }
  exact e.symm.finrank_eq.trans (Module.finrank_fin_fun ℝ (n := 2))

end Papers.arxiv_2608_29143
