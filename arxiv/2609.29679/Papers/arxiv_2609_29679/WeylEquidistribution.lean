module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loris Arnold, "Uniform Kreiss boundedness
   does not imply strong Cesàro boundedness", arXiv:2609.29679v1,
   https://arxiv.org/abs/2609.29679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2609_29679.PhaseSelection

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Weyl Equidistribution on $\mathbb{T}^d$ for Continuous and Riemann-Integrable Functions

This module formalizes Kronecker orbits on the multiplicative torus
$\mathbb{T}^d = \mathrm{Fin}\, d \to \mathrm{Circle}$ and Weyl's equidistribution theorem under
$\mathbb{Q}$-linear independence of $(1, \theta_0/(2\pi), \dots, \theta_{d-1}/(2\pi))$, proved
in Lean with standard Lean axioms.

## Main declarations

- **Kronecker orbits and nonresonance**: `kroneckerOrbit`, `kroneckerOrbit_def`,
  `kroneckerOrbit_apply`, `kroneckerOrbit_zero`, `kroneckerOrbit_succ`, `kroneckerOrbit_add`,
  `kroneckerOrbit_eq_pow`, `prod_circleExp_zpow_ne_one`.
- **Trigonometric monomials and continuous Weyl equidistribution**: `torusMonomial`,
  `torusMonomial_def`, `torusMonomial_apply`, `torusMonomial_zero`, `torusMonomial_add`,
  `torusMonomial_neg`, `torusMonomial_single`, `torusMonomial_kroneckerOrbit`,
  `integral_torusMonomial`, `torusTrigSubalgebra`, `torusTrigSubalgebra_def`,
  `torusTrigSubalgebra_toSubmodule`, `torusTrigSubalgebra_separatesPoints`,
  `span_torusMonomial_topologicalClosure_eq_top`, `tendsto_cesaro_kroneckerOrbit_torusMonomial`,
  `tendsto_cesaro_kroneckerOrbit_continuous`.
- **Weak convergence of empirical measures**: `kroneckerEmpiricalMeasure`,
  `kroneckerEmpiricalMeasure_def`, `kroneckerEmpiricalMeasure_apply_real`,
  `integral_kroneckerEmpiricalMeasure`, `tendsto_kroneckerEmpiricalMeasure`.
- **Null frontiers of grid box images**: `isOpenMap_fourierChar`, `surjective_fourierChar`,
  `isOpenMap_torusParam`, `injOn_fourierChar_Icc_of_sub_lt_one`, `injOn_torusParam_boxIcc`,
  `torusHaar_coord_eq_zero`, `torusHaar_frontier_box_image_eq_zero`, `torusHaar_real_image_box`,
  `tendsto_cesaro_kroneckerOrbit_box_indicator`.
- **Riemann-integrable Weyl equidistribution and simultaneous phase approximation**:
  `tendsto_cesaro_kroneckerOrbit_of_isTorusRiemannIntegrable`,
  `exists_cesaro_kroneckerOrbit_approx`, `exists_cesaro_kroneckerOrbit_phase_approx_of_pos`,
  `exists_cesaro_kroneckerOrbit_phase_approx`.

## Source correspondence

Corresponds to `strong_Kreiss_does_not_imply_uniformly_Kreiss.tex`:
- Proof of `\label{thm:main}`, `\label{eq:rational-independence}`, and
  `\label{eq:sign-approximation}`:
  `kroneckerOrbit`, `prod_circleExp_zpow_ne_one`, `tendsto_cesaro_kroneckerOrbit_continuous`,
  `tendsto_cesaro_kroneckerOrbit_of_isTorusRiemannIntegrable`,
  `exists_cesaro_kroneckerOrbit_phase_approx`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2609_29679

/-! ### Kronecker orbits and rational-independence nonresonance on $\mathbb{T}^d$ -/

/-- The Kronecker orbit $k \mapsto (e^{i k \theta_j})_{j < d}$ in $\mathbb{T}^d$. -/
noncomputable def kroneckerOrbit {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) : Fin d → Circle :=
  fun j ↦ Circle.exp ((k : ℝ) * θ j)

/-- Definitional formula for `kroneckerOrbit`. -/
theorem kroneckerOrbit_def {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) :
    kroneckerOrbit θ k = fun j ↦ Circle.exp ((k : ℝ) * θ j) := by rfl

/-- Coordinate evaluation of `kroneckerOrbit`. -/
@[simp, grind =]
theorem kroneckerOrbit_apply {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) (j : Fin d) :
    kroneckerOrbit θ k j = Circle.exp ((k : ℝ) * θ j) := by rfl

/-- At time `k = 0`, `kroneckerOrbit θ 0 = 1`. -/
@[simp, grind =]
theorem kroneckerOrbit_zero {d : ℕ} (θ : Fin d → ℝ) : kroneckerOrbit θ 0 = 1 := by
  ext j; simp

/-- Step-addition identity for `kroneckerOrbit`. -/
theorem kroneckerOrbit_add {d : ℕ} (θ : Fin d → ℝ) (k₁ k₂ : ℕ) :
    kroneckerOrbit θ (k₁ + k₂) = kroneckerOrbit θ k₁ * kroneckerOrbit θ k₂ := by
  ext j
  simp only [kroneckerOrbit_apply, Nat.cast_add, add_mul, Circle.exp_add, Pi.mul_apply]

/-- Successor identity for `kroneckerOrbit`. -/
theorem kroneckerOrbit_succ {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) :
    kroneckerOrbit θ (k + 1) = fun j ↦ kroneckerOrbit θ k j * Circle.exp (θ j) := by
  ext j
  simp only [kroneckerOrbit_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Circle.exp_add]

/-- Power representation `kroneckerOrbit θ k j = Circle.exp (θ j) ^ k`. -/
theorem kroneckerOrbit_eq_pow {d : ℕ} (θ : Fin d → ℝ) (k : ℕ) (j : Fin d) :
    kroneckerOrbit θ k j = Circle.exp (θ j) ^ k := by
  rw [kroneckerOrbit_apply, Circle.exp_natCast_mul]

private lemma circleExp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ j ∈ s, f j) = ∏ j ∈ s, Circle.exp (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

/-- **Nonresonance under rational independence**: if
$(1, \theta_0/(2\pi), \dots, \theta_{d-1}/(2\pi))$ is $\mathbb{Q}$-linearly independent, then
$\prod_{j < d} e^{i m_j \theta_j} \neq 1$ for every nonzero
$m : \mathrm{Fin}\, d \to \mathbb{Z}$. -/
theorem prod_circleExp_zpow_ne_one {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    {m : Fin d → ℤ} (hm : m ≠ 0) :
    ∏ j : Fin d, Circle.exp (θ j) ^ (m j) ≠ 1 := by
  have hprod : (∏ j : Fin d, Circle.exp (θ j) ^ (m j)) =
      Circle.exp (∑ j : Fin d, (m j : ℝ) * θ j) := by
    rw [circleExp_finset_sum]
    exact Finset.prod_congr rfl fun j _ ↦ (Circle.exp_intCast_mul (θ j) (m j)).symm
  rw [hprod]
  intro h_one
  have hcx : Complex.exp ((∑ j : Fin d, (m j : ℝ) * θ j : ℝ) * Complex.I) = 1 := by
    simpa [Circle.coe_exp] using congrArg (fun z : Circle ↦ (z : ℂ)) h_one
  obtain ⟨k₀, hk₀⟩ := Complex.exp_eq_one_iff.mp hcx
  have hk₀' : ((∑ j : Fin d, (m j : ℝ) * θ j : ℝ) : ℂ) * Complex.I =
      (((k₀ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    simpa [mul_assoc] using hk₀
  have hreal : (∑ j : Fin d, (m j : ℝ) * θ j) = (k₀ : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hk₀')
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  let c : Fin (d + 1) → ℚ := Fin.cons (-k₀ : ℚ) (fun j ↦ (m j : ℚ))
  let v : Fin (d + 1) → ℝ := Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))
  have hsum_zero : (∑ i : Fin (d + 1), c i • v i) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, v, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, Rat.cast_neg, Rat.cast_intCast,
      mul_one]
    have hdiv : (∑ j : Fin d, (m j : ℝ) * (θ j / (2 * Real.pi))) = (k₀ : ℝ) := by
      calc (∑ j : Fin d, (m j : ℝ) * (θ j / (2 * Real.pi)))
          = (∑ j : Fin d, (m j : ℝ) * θ j) / (2 * Real.pi) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ ↦ mul_div_assoc' _ _ _
        _ = ((k₀ : ℝ) * (2 * Real.pi)) / (2 * Real.pi) := by rw [hreal]
        _ = (k₀ : ℝ) := mul_div_cancel_right₀ _ h2pi_ne
    linarith
  have hc_zero := Fintype.linearIndependent_iff.mp hθ c hsum_zero
  apply hm
  ext j
  have hj := hc_zero j.succ
  dsimp only [c, Fin.cons_succ] at hj
  exact Int.cast_eq_zero.mp hj

/-! ### Trigonometric monomials and continuous Weyl equidistribution on $\mathbb{T}^d$ -/

private lemma continuous_circle_coe_zpow (m : ℤ) : Continuous (fun z : Circle ↦ (z : ℂ) ^ m) := by
  have heq : (fun z : Circle ↦ (z : ℂ) ^ m) = fun z : Circle ↦ ((z ^ m : Circle) : ℂ) :=
    funext fun z ↦ (Circle.coe_zpow z m).symm
  rw [heq]
  exact continuous_subtype_val.comp (continuous_zpow m)

/-- Trigonometric monomial $w \mapsto \prod_{j < d} w_j^{m_j}$ in $C(\mathbb{T}^d, \mathbb{C})$. -/
noncomputable def torusMonomial {d : ℕ} (m : Fin d → ℤ) : C(Fin d → Circle, ℂ) where
  toFun w := ∏ j : Fin d, (w j : ℂ) ^ (m j)
  continuous_toFun :=
    continuous_finsetProd _ fun j _ ↦
      (continuous_circle_coe_zpow (m j)).comp (continuous_apply j)

/-- Definitional formula for the underlying function of `torusMonomial`. -/
theorem torusMonomial_def {d : ℕ} (m : Fin d → ℤ) :
    (torusMonomial m : (Fin d → Circle) → ℂ) = fun w ↦ ∏ j : Fin d, (w j : ℂ) ^ (m j) := by
  rfl

/-- Evaluation of `torusMonomial m` at `w : Fin d → Circle`. -/
@[simp, grind =]
theorem torusMonomial_apply {d : ℕ} (m : Fin d → ℤ) (w : Fin d → Circle) :
    torusMonomial m w = ∏ j : Fin d, (w j : ℂ) ^ (m j) := by rfl

/-- The zero-frequency monomial `torusMonomial 0` equals `1`. -/
@[simp, grind =]
theorem torusMonomial_zero {d : ℕ} : torusMonomial (0 : Fin d → ℤ) = 1 := by
  ext w; simp

/-- Multiplication of trigonometric monomials corresponds to addition of exponent tuples. -/
theorem torusMonomial_add {d : ℕ} (m₁ m₂ : Fin d → ℤ) :
    torusMonomial (m₁ + m₂) = torusMonomial m₁ * torusMonomial m₂ := by
  ext w
  simp only [torusMonomial_apply, Pi.add_apply, ContinuousMap.mul_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ zpow_add₀ (Circle.coe_ne_zero (w j)) _ _

/-- Negating the exponent tuple conjugates the trigonometric monomial. -/
theorem torusMonomial_neg {d : ℕ} (m : Fin d → ℤ) :
    torusMonomial (-m) = star (torusMonomial m) := by
  ext w
  simp only [torusMonomial_apply, Pi.neg_apply, ContinuousMap.star_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Circle.coe_zpow, zpow_neg, Circle.coe_inv_eq_conj, Circle.coe_zpow, starRingEnd_apply]

/-- Evaluating `torusMonomial (Pi.single j 1)` recovers the `j`-th coordinate `(w j : ℂ)`. -/
theorem torusMonomial_single {d : ℕ} (j : Fin d) (w : Fin d → Circle) :
    torusMonomial (Pi.single j 1) w = (w j : ℂ) := by
  rw [torusMonomial_apply, Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Evaluation of `torusMonomial m` along `kroneckerOrbit θ k` is a `k`-th power. -/
theorem torusMonomial_kroneckerOrbit {d : ℕ} (m : Fin d → ℤ) (θ : Fin d → ℝ) (k : ℕ) :
    torusMonomial m (kroneckerOrbit θ k) =
      ((∏ j : Fin d, Circle.exp (θ j) ^ (m j) : Circle) : ℂ) ^ k := by
  rw [torusMonomial_apply]
  have hterm (j : Fin d) :
      ((kroneckerOrbit θ k j : Circle) : ℂ) ^ (m j) =
        (((Circle.exp (θ j) ^ (m j)) ^ k : Circle) : ℂ) := by
    rw [← Circle.coe_zpow, kroneckerOrbit_eq_pow, ← zpow_natCast, ← zpow_mul, mul_comm (k : ℤ),
      zpow_mul, zpow_natCast]
  have hprod : (∏ j : Fin d, (((Circle.exp (θ j) ^ (m j)) ^ k : Circle) : ℂ)) =
      (((∏ j : Fin d, (Circle.exp (θ j) ^ (m j)) ^ k : Circle) : Circle) : ℂ) := by
    change (∏ j : Fin d, Circle.coeHom ((Circle.exp (θ j) ^ (m j)) ^ k)) =
      Circle.coeHom (∏ j : Fin d, (Circle.exp (θ j) ^ (m j)) ^ k)
    exact (map_prod Circle.coeHom _ _).symm
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j, hprod, Finset.prod_pow, Circle.coe_pow]

/-- Orthogonality of trigonometric monomials with respect to `torusHaar d`:
$\int_{\mathbb{T}^d} w^m \, dm_d(w) = 1$ if $m = 0$ and $0$ otherwise. -/
theorem integral_torusMonomial {d : ℕ} (m : Fin d → ℤ) :
    ∫ w, torusMonomial m w ∂torusHaar d = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
    let ξ : Circle := Circle.exp (Real.pi / (m j : ℝ))
    let u : Fin d → Circle := Function.update 1 j ξ
    have hξ_pow : ((ξ ^ (m j) : Circle) : ℂ) = -1 := by
      rw [← Circle.exp_intCast_mul (Real.pi / (m j : ℝ)) (m j),
        mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hj), Circle.coe_exp, Complex.exp_pi_mul_I]
    have hneg : ∀ w : Fin d → Circle, torusMonomial m (u * w) = -torusMonomial m w := by
      intro w
      rw [torusMonomial_apply,
        ← Finset.mul_prod_erase Finset.univ
          (fun k ↦ ((u * w) k : ℂ) ^ (m k)) (Finset.mem_univ j)]
      have hfac_j : ((u * w) j : ℂ) ^ (m j) = -((w j : ℂ) ^ (m j)) := by
        have huj : (u * w) j = ξ * w j := by simp [u]
        rw [huj, ← Circle.coe_zpow, mul_zpow, Circle.coe_mul, hξ_pow, Circle.coe_zpow, neg_one_mul]
      have hrest : (∏ k ∈ Finset.univ.erase j, (((u * w) k : Circle) : ℂ) ^ (m k)) =
          ∏ k ∈ Finset.univ.erase j, (w k : ℂ) ^ (m k) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hne : k ≠ j := (Finset.mem_erase.mp hk).1
        have huk : (u * w) k = w k := by simp [u, hne]
        rw [huk]
      rw [hfac_j, hrest, neg_mul,
        Finset.mul_prod_erase Finset.univ (fun k ↦ (w k : ℂ) ^ (m k)) (Finset.mem_univ j),
        ← torusMonomial_apply]
    exact MeasureTheory.integral_eq_zero_of_mul_left_eq_neg hneg

/-- The `StarSubalgebra` of trigonometric polynomials on $\mathbb{T}^d$, generated by
`torusMonomial m` for `m : Fin d → ℤ`. -/
noncomputable def torusTrigSubalgebra (d : ℕ) : StarSubalgebra ℂ C(Fin d → Circle, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (torusMonomial (d := d)))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range (torusMonomial (d := d))) ≤
      star (Algebra.adjoin ℂ (Set.range (torusMonomial (d := d))))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨m, rfl⟩
    exact Algebra.subset_adjoin ⟨-m, torusMonomial_neg m⟩

/-- Definitional formula for `torusTrigSubalgebra`. -/
theorem torusTrigSubalgebra_def (d : ℕ) :
    (torusTrigSubalgebra d).toSubalgebra = Algebra.adjoin ℂ (Set.range (torusMonomial (d := d))) :=
  by rfl

/-- As a `ℂ`-submodule, `torusTrigSubalgebra d` equals the `ℂ`-linear span of `torusMonomial`. -/
theorem torusTrigSubalgebra_toSubmodule (d : ℕ) :
    (torusTrigSubalgebra d).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (torusMonomial (d := d))) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro f hf
  refine Submonoid.closure_induction (fun _ h ↦ h) ⟨0, torusMonomial_zero⟩ ?_ hf
  rintro _ _ _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
  exact ⟨m₁ + m₂, torusMonomial_add m₁ m₂⟩

/-- `torusTrigSubalgebra d` separates points of $\mathbb{T}^d$. -/
theorem torusTrigSubalgebra_separatesPoints (d : ℕ) :
    (torusTrigSubalgebra d).SeparatesPoints := by
  intro w₁ w₂ hw
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  refine ⟨_, ⟨torusMonomial (Pi.single j 1), Algebra.subset_adjoin ⟨Pi.single j 1, rfl⟩, rfl⟩, ?_⟩
  dsimp only
  rw [torusMonomial_single, torusMonomial_single]
  exact mt Circle.coe_injective.eq_iff.mp hj

/-- Trigonometric polynomials are uniformly dense in $C(\mathbb{T}^d, \mathbb{C})$. -/
theorem span_torusMonomial_topologicalClosure_eq_top (d : ℕ) :
    (Submodule.span ℂ (Set.range (torusMonomial (d := d)))).topologicalClosure = ⊤ := by
  rw [← torusTrigSubalgebra_toSubmodule d]
  exact congrArg (fun S : StarSubalgebra ℂ C(Fin d → Circle, ℂ) ↦ S.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (torusTrigSubalgebra d) (torusTrigSubalgebra_separatesPoints d))

/-- Cesàro averages along `kroneckerOrbit θ` converge for every `torusMonomial m`. -/
theorem tendsto_cesaro_kroneckerOrbit_torusMonomial {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    (m : Fin d → ℤ) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, torusMonomial m (kroneckerOrbit θ k))
      Filter.atTop
      (nhds (∫ w, torusMonomial m w ∂torusHaar d)) := by
  rw [integral_torusMonomial m]
  split_ifs with hm
  · subst hm
    have hev : ∀ᶠ M : ℕ in Filter.atTop,
        (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, torusMonomial (0 : Fin d → ℤ) (kroneckerOrbit θ k) =
          1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [inv_mul_cancel₀ hM_ne]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · let z : ℂ := ((∏ j : Fin d, Circle.exp (θ j) ^ (m j) : Circle) : ℂ)
    have hz_ne : z ≠ 1 := by
      dsimp only [z]
      rw [ne_eq, Circle.coe_eq_one]
      exact prod_circleExp_zpow_ne_one hθ hm
    have hz_norm : ‖z‖ = 1 := Circle.norm_coe _
    have hdenom_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    have hbound : ∀ M : ℕ,
        ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, torusMonomial m (kroneckerOrbit θ k)‖ ≤
          (M : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
      intro M
      simp_rw [torusMonomial_kroneckerOrbit]
      change ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, z ^ k‖ ≤ _
      rw [geom_sum_eq hz_ne M, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
      refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
      calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ M + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hz_norm, one_pow]; norm_num
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * (2 / ‖z - 1‖)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (2 / ‖z - 1‖)
    exact squeeze_zero (fun M ↦ norm_nonneg _) hbound hlim

private lemma tendsto_cesaro_kroneckerOrbit_span {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    {p : C(Fin d → Circle, ℂ)}
    (hp : p ∈ Submodule.span ℂ (Set.range (torusMonomial (d := d)))) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, p (kroneckerOrbit θ k))
      Filter.atTop
      (nhds (∫ w, p w ∂torusHaar d)) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, rfl⟩ := hf
    exact tendsto_cesaro_kroneckerOrbit_torusMonomial hθ m
  | zero =>
    simp
  | add f g _ _ ihf ihg =>
    have hf_int : Integrable (fun w ↦ f w) (torusHaar d) :=
      f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hg_int : Integrable (fun w ↦ g w) (torusHaar d) :=
      g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have heq : (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, (f + g) (kroneckerOrbit θ k)) =
        fun M : ℕ ↦
          ((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f (kroneckerOrbit θ k)) +
            ((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, g (kroneckerOrbit θ k)) := by
      ext M
      simp [Finset.sum_add_distrib, mul_add]
    rw [heq]
    simpa [integral_add hf_int hg_int] using ihf.add ihg
  | smul c f _ ihf =>
    have heq : (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, (c • f) (kroneckerOrbit θ k)) =
        fun M : ℕ ↦ c * ((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f (kroneckerOrbit θ k)) := by
      ext M
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [heq]
    simpa [integral_const_mul] using tendsto_const_nhds.mul ihf

/-- **Weyl equidistribution for continuous functions on $\mathbb{T}^d$**: under rational
independence of $(1, \theta_0/(2\pi), \dots, \theta_{d-1}/(2\pi))$, the Cesàro averages along
`kroneckerOrbit θ` converge to $\int_{\mathbb{T}^d} g(w) \, dm_d(w)$ for every
$g \in C(\mathbb{T}^d, \mathbb{C})$. -/
theorem tendsto_cesaro_kroneckerOrbit_continuous {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    (g : C(Fin d → Circle, ℂ)) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, g (kroneckerOrbit θ k))
      Filter.atTop
      (nhds (∫ w, g w ∂torusHaar d)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let S : Submodule ℂ C(Fin d → Circle, ℂ) :=
    Submodule.span ℂ (Set.range (torusMonomial (d := d)))
  have hg_clos : g ∈ closure (S : Set C(Fin d → Circle, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_torusMonomial_topologicalClosure_eq_top d]
    trivial
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp hg_clos (ε / 3) (by positivity)
  have hp_lim := (Metric.tendsto_atTop.mp (tendsto_cesaro_kroneckerOrbit_span hθ hp_mem))
    (ε / 3) (by positivity)
  obtain ⟨M₀, hM₀⟩ := hp_lim
  refine ⟨max 1 M₀, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left 1 M₀).trans hM
  have hMM₀ : M₀ ≤ M := (le_max_right 1 M₀).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hgp_norm : ‖g - p‖ < ε / 3 := by
    rw [dist_eq_norm] at hp_dist
    exact hp_dist
  have h_cesaro_diff :
      ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, g (kroneckerOrbit θ k) -
          (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, p (kroneckerOrbit θ k)‖ < ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖∑ k ∈ Finset.range M, (g (kroneckerOrbit θ k) - p (kroneckerOrbit θ k))‖
        ≤ (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, ‖(g - p) (kroneckerOrbit θ k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ _k ∈ Finset.range M, ‖g - p‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ (g - p).norm_coe_le_norm (kroneckerOrbit θ k))
            (inv_nonneg.mpr hM_pos.le)
      _ = ‖g - p‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hM_pos.ne']
      _ < ε / 3 := hgp_norm
  have h_int_diff :
      ‖(∫ w, p w ∂torusHaar d) - ∫ w, g w ∂torusHaar d‖ < ε / 3 := by
    have hp_int : Integrable (fun w ↦ p w) (torusHaar d) :=
      p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hg_int : Integrable (fun w ↦ g w) (torusHaar d) :=
      g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_sub hp_int hg_int]
    calc ‖∫ w, (p w - g w) ∂torusHaar d‖
        ≤ ∫ w, ‖p w - g w‖ ∂torusHaar d := norm_integral_le_integral_norm _
      _ ≤ ∫ _w, ‖g - p‖ ∂torusHaar d := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun w ↦ ?_)
          simpa [norm_sub_rev] using (g - p).norm_coe_le_norm w
      _ = ‖g - p‖ := by simp
      _ < ε / 3 := hgp_norm
  have hp_M := hM₀ M hMM₀
  rw [dist_eq_norm] at hp_M ⊢
  calc ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, g (kroneckerOrbit θ k) - ∫ w, g w ∂torusHaar d‖
      = ‖((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, g (kroneckerOrbit θ k) -
            (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, p (kroneckerOrbit θ k)) +
          (((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, p (kroneckerOrbit θ k) -
            ∫ w, p w ∂torusHaar d) +
          (∫ w, p w ∂torusHaar d - ∫ w, g w ∂torusHaar d))‖ := by ring_nf
    _ ≤ ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, g (kroneckerOrbit θ k) -
            (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, p (kroneckerOrbit θ k)‖ +
          (‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, p (kroneckerOrbit θ k) -
            ∫ w, p w ∂torusHaar d‖ +
          ‖∫ w, p w ∂torusHaar d - ∫ w, g w ∂torusHaar d‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-! ### Empirical probability measures and weak convergence -/

/-- Empirical probability measure $\mu_M := \frac{1}{M + 1} \sum_{k=0}^M \delta_{\text{orbit}(k)}$
on $\mathbb{T}^d$. -/
noncomputable def kroneckerEmpiricalMeasure {d : ℕ} (θ : Fin d → ℝ) (M : ℕ) :
    MeasureTheory.ProbabilityMeasure (Fin d → Circle) :=
  ⟨ENNReal.ofReal ((M + 1 : ℝ)⁻¹) •
      ∑ k ∈ Finset.range (M + 1), Measure.dirac (kroneckerOrbit θ k),
    ⟨by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
      simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      have hne : (M : ℝ) + 1 ≠ 0 := by positivity
      simp [inv_mul_cancel₀ hne]⟩⟩

/-- Definitional formula for the underlying `Measure` of `kroneckerEmpiricalMeasure`. -/
theorem kroneckerEmpiricalMeasure_def {d : ℕ} (θ : Fin d → ℝ) (M : ℕ) :
    (kroneckerEmpiricalMeasure θ M : Measure (Fin d → Circle)) =
      ENNReal.ofReal ((M + 1 : ℝ)⁻¹) •
        ∑ k ∈ Finset.range (M + 1), Measure.dirac (kroneckerOrbit θ k) := by rfl

/-- Real-valued measure of a set `E` under `kroneckerEmpiricalMeasure θ M`. -/
theorem kroneckerEmpiricalMeasure_apply_real {d : ℕ} (θ : Fin d → ℝ) (M : ℕ)
    (E : Set (Fin d → Circle)) :
    (kroneckerEmpiricalMeasure θ M : Measure (Fin d → Circle)).real E =
      (M + 1 : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (M + 1), E.indicator (fun _ ↦ (1 : ℝ)) (kroneckerOrbit θ k) := by
  rw [Measure.real, kroneckerEmpiricalMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply]
  simp_rw [Measure.dirac_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : kroneckerOrbit θ k ∈ E <;> simp [hk]
  · intro k _
    by_cases hk : kroneckerOrbit θ k ∈ E <;> simp [hk]

/-- Integral of a bounded continuous function against `kroneckerEmpiricalMeasure θ M`. -/
theorem integral_kroneckerEmpiricalMeasure {d : ℕ} (θ : Fin d → ℝ) (M : ℕ)
    (g : BoundedContinuousFunction (Fin d → Circle) ℂ) :
    (∫ w, g w ∂(kroneckerEmpiricalMeasure θ M : Measure (Fin d → Circle))) =
      ((M + 1 : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (M + 1), g (kroneckerOrbit θ k) := by
  rw [kroneckerEmpiricalMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun k _ ↦ integrable_dirac (by simp))]
  simp_rw [integral_dirac]
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast
  rfl

/-- **Weak convergence of empirical measures**: under rational independence of
$(1, \theta_0/(2\pi), \dots, \theta_{d-1}/(2\pi))$, the empirical probability measures
`kroneckerEmpiricalMeasure θ M` converge weakly to `torusHaar d`. -/
theorem tendsto_kroneckerEmpiricalMeasure {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi)))) :
    Filter.Tendsto (kroneckerEmpiricalMeasure θ) Filter.atTop
      (nhds (torusHaar d).toProbabilityMeasure) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro g
  have heq : (fun M : ℕ ↦
        ∫ w, g w ∂(kroneckerEmpiricalMeasure θ M : Measure (Fin d → Circle))) =
      (fun M : ℕ ↦ ((M + 1 : ℕ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.range (M + 1), g.toContinuousMap (kroneckerOrbit θ k)) :=
    funext fun M ↦ integral_kroneckerEmpiricalMeasure θ M g
  rw [heq]
  exact (tendsto_cesaro_kroneckerOrbit_continuous hθ g.toContinuousMap).comp
    (tendsto_add_atTop_nat 1)

/-! ### Null frontier of grid box images and empirical box frequencies -/

/-- `Real.fourierChar` is an open map from `ℝ` onto `Circle`. -/
theorem isOpenMap_fourierChar : IsOpenMap Real.fourierChar := by
  have hcomp : Real.fourierChar =
      Circle.exp ∘ (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne') := by
    ext t
    simp [Real.fourierChar_apply']
  rw [hcomp]
  exact isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isOpenMap

/-- `Real.fourierChar` is surjective onto `Circle`. -/
theorem surjective_fourierChar : Function.Surjective Real.fourierChar := by
  intro ζ
  obtain ⟨x, _, hx⟩ := (bijOn_torusParam_torusUnitBox 1).surjOn (Set.mem_univ (fun _ : Fin 1 ↦ ζ))
  exact ⟨x 0, by simpa only [torusParam_apply] using congr_fun hx 0⟩

/-- `torusParam d : (Fin d → ℝ) → (Fin d → Circle)` is an open map. -/
theorem isOpenMap_torusParam (d : ℕ) : IsOpenMap (torusParam d) := by
  have hpi : torusParam d = Pi.map fun _ : Fin d ↦ Real.fourierChar :=
    funext fun x ↦ funext fun j ↦ torusParam_apply d x j
  rw [hpi]
  exact IsOpenMap.piMap (fun _ ↦ isOpenMap_fourierChar)
    (Filter.Eventually.of_forall fun _ ↦ surjective_fourierChar)

/-- `Real.fourierChar` is injective on any closed interval `[a, b]` of length `b - a < 1`. -/
theorem injOn_fourierChar_Icc_of_sub_lt_one {a b : ℝ} (hab : b - a < 1) :
    Set.InjOn Real.fourierChar (Set.Icc a b) := by
  intro t₁ ht₁ t₂ ht₂ h_eq
  have hexp : Circle.exp (2 * Real.pi * (t₁ - t₂)) = 1 := by
    rw [mul_sub, Circle.exp_sub, div_eq_one]
    simpa [Real.fourierChar_apply'] using h_eq
  have hcx : Complex.exp ((2 * Real.pi * (t₁ - t₂) : ℝ) * Complex.I) = 1 := by
    simpa [Circle.coe_exp] using congrArg (fun z : Circle ↦ (z : ℂ)) hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hcx
  have hk' : ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ) * Complex.I =
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    simpa [mul_assoc] using hk
  have hreal : 2 * Real.pi * (t₁ - t₂) = (k : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hk')
  have hdiff : t₁ - t₂ = (k : ℝ) :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h_abs : |t₁ - t₂| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hk_abs : |(k : ℝ)| < 1 := hdiff ▸ h_abs
  have hk_zero : k = 0 := by
    have hk_bounds : -1 < k ∧ k < 1 := by exact_mod_cast abs_lt.mp hk_abs
    omega
  rw [hk_zero, Int.cast_zero, sub_eq_zero] at hdiff
  exact hdiff

/-- For every `n ≥ 2` and every subbox `J` in `unitPartition.prepartition n (torusUnitBox d)`,
`torusParam d` is injective on the closed box `BoxIntegral.Box.Icc J`. -/
theorem injOn_torusParam_boxIcc {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {J : BoxIntegral.Box (Fin d)}
    (hJ : J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes) :
    Set.InjOn (torusParam d) (BoxIntegral.Box.Icc J) := by
  obtain ⟨ν, _, rfl⟩ := BoxIntegral.unitPartition.mem_prepartition_boxes_iff.mp hJ
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlen (i : Fin d) :
      (BoxIntegral.unitPartition.box n ν).upper i -
        (BoxIntegral.unitPartition.box n ν).lower i < 1 := by
    simp only [BoxIntegral.unitPartition.box_upper, BoxIntegral.unitPartition.box_lower,
      add_div, add_sub_cancel_left]
    rw [one_div, inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  intro x hx y hy hxy
  ext i
  exact injOn_fourierChar_Icc_of_sub_lt_one (hlen i)
    ((BoxIntegral.Box.Icc_eq_pi ▸ hx) i (Set.mem_univ i))
    ((BoxIntegral.Box.Icc_eq_pi ▸ hy) i (Set.mem_univ i))
    (by simpa only [torusParam_apply] using congr_fun hxy i)

private lemma measurableSet_image_torusParam_box {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {J : BoxIntegral.Box (Fin d)}
    (hJ : J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes) :
    MeasurableSet (torusParam d '' (J : Set (Fin d → ℝ))) := by
  obtain ⟨ν, _, rfl⟩ := BoxIntegral.unitPartition.mem_prepartition_boxes_iff.mp hJ
  let B := BoxIntegral.unitPartition.box n ν
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlen (i : Fin d) : B.upper i - B.lower i < 1 := by
    simp only [B, BoxIntegral.unitPartition.box_upper, BoxIntegral.unitPartition.box_lower,
      add_div, add_sub_cancel_left]
    rw [one_div, inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  have himg_eq : torusParam d '' (B : Set (Fin d → ℝ)) =
      Set.pi Set.univ fun i : Fin d ↦ Real.fourierChar '' Set.Ioc (B.lower i) (B.upper i) := by
    ext w
    simp only [Set.mem_image, BoxIntegral.Box.coe_eq_pi, Set.mem_univ_pi, funext_iff,
      torusParam_apply]
    constructor
    · rintro ⟨x, hx, hxw⟩ i
      exact ⟨x i, hx i, hxw i⟩
    · intro hw
      choose x hx_mem hx_eq using hw
      exact ⟨x, hx_mem, hx_eq⟩
  rw [himg_eq]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  have h_inj : Set.InjOn Real.fourierChar (Set.Icc (B.lower i) (B.upper i)) :=
    injOn_fourierChar_Icc_of_sub_lt_one (hlen i)
  have h_ioc : Set.Ioc (B.lower i) (B.upper i) =
      Set.Icc (B.lower i) (B.upper i) \ {B.lower i} := by
    ext t
    simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨⟨h1.le, h2⟩, h1.ne'⟩
    · intro ⟨⟨h1, h2⟩, hne⟩
      exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
  have h_inter : Set.Icc (B.lower i) (B.upper i) ∩ {B.lower i} = {B.lower i} :=
    Set.inter_eq_right.mpr
      (Set.singleton_subset_iff.mpr ⟨le_rfl, (B.lower_lt_upper i).le⟩)
  have h_diff : Real.fourierChar '' Set.Ioc (B.lower i) (B.upper i) =
      (Real.fourierChar '' Set.Icc (B.lower i) (B.upper i)) \
        {Real.fourierChar (B.lower i)} := by
    rw [h_ioc, h_inj.image_sdiff, h_inter, Set.image_singleton]
  rw [h_diff]
  have h_closed : IsClosed (Real.fourierChar '' Set.Icc (B.lower i) (B.upper i)) :=
    (isCompact_Icc.image Real.continuous_fourierChar).isClosed
  exact h_closed.measurableSet.diff (measurableSet_singleton _)

/-- Every coordinate hyperplane `{w : Fin d → Circle | w i = ζ}` has `torusHaar d` measure `0`. -/
theorem torusHaar_coord_eq_zero {d : ℕ} (i : Fin d) (ζ : Circle) :
    torusHaar d {w : Fin d → Circle | w i = ζ} = 0 := by
  let S : Set (Fin d → Circle) := {w | w i = ζ}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet
  obtain ⟨x₀, hx₀, hx₀_eq⟩ :=
    (bijOn_torusParam_torusUnitBox 1).surjOn (Set.mem_univ (fun _ : Fin 1 ↦ ζ))
  let t₀ : ℝ := x₀ 0
  have ht₀_mem : t₀ ∈ Set.Ioc (0 : ℝ) 1 := (mem_torusUnitBox_iff.mp hx₀) 0
  have ht₀_eq : Real.fourierChar t₀ = ζ := by
    simpa only [torusParam_apply] using congr_fun hx₀_eq 0
  have hinj : Set.InjOn Real.fourierChar (Set.Ioc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have hs1 : (fun _ : Fin 1 ↦ s) ∈ (torusUnitBox 1 : Set (Fin 1 → ℝ)) :=
      mem_torusUnitBox_iff.mpr fun _ ↦ hs
    have ht1 : (fun _ : Fin 1 ↦ t) ∈ (torusUnitBox 1 : Set (Fin 1 → ℝ)) :=
      mem_torusUnitBox_iff.mpr fun _ ↦ ht
    have hpar : torusParam 1 (fun _ : Fin 1 ↦ s) = torusParam 1 (fun _ : Fin 1 ↦ t) :=
      funext fun _ ↦ by simpa only [torusParam_apply] using hst
    exact congr_fun ((bijOn_torusParam_torusUnitBox 1).injOn hs1 ht1 hpar) 0
  rw [← map_torusParam_restrict_torusUnitBox d,
    Measure.map_apply (measurable_torusParam d) hS_meas,
    Measure.restrict_apply ((measurable_torusParam d) hS_meas)]
  let T : Set (Fin d → ℝ) :=
    Set.pi Set.univ (Function.update (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) i {t₀})
  have hsub : (torusParam d ⁻¹' S) ∩ (torusUnitBox d : Set (Fin d → ℝ)) ⊆ T := by
    intro x ⟨hxS, hxBox⟩ j _
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Set.mem_singleton_iff]
      have hxi_mem : x j ∈ Set.Ioc (0 : ℝ) 1 := (mem_torusUnitBox_iff.mp hxBox) j
      have hxi_eq : Real.fourierChar (x j) = Real.fourierChar t₀ := by
        simpa [S, torusParam_apply, ht₀_eq] using hxS
      exact hinj hxi_mem ht₀_mem hxi_eq
    · simp only [Function.update_of_ne hj]
      exact (mem_torusUnitBox_iff.mp hxBox) j
  refine measure_mono_null hsub ?_
  rw [volume_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Every box image `E_J = torusParam d '' (J : Set (Fin d → ℝ))` has `torusHaar d`-null
topological frontier. -/
theorem torusHaar_frontier_box_image_eq_zero {d : ℕ} (J : BoxIntegral.Box (Fin d)) :
    torusHaar d (frontier (torusParam d '' (J : Set (Fin d → ℝ)))) = 0 := by
  let E : Set (Fin d → Circle) := torusParam d '' (J : Set (Fin d → ℝ))
  let O : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (J.lower i) (J.upper i)
  have hO_open : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hO_sub : O ⊆ (J : Set (Fin d → ℝ)) := by
    intro x hx
    rw [BoxIntegral.Box.coe_eq_pi]
    intro i hi
    exact Ioo_subset_Ioc_self (hx i hi)
  have hO_int : torusParam d '' O ⊆ interior E :=
    ((isOpenMap_torusParam d) O hO_open).subset_interior_iff.mpr (Set.image_mono hO_sub)
  have h_clos : closure E ⊆ torusParam d '' BoxIntegral.Box.Icc J := by
    have hcomp : IsCompact (torusParam d '' BoxIntegral.Box.Icc J) :=
      (BoxIntegral.Box.isCompact_Icc J).image (continuous_torusParam d)
    exact closure_minimal (Set.image_mono BoxIntegral.Box.coe_subset_Icc) hcomp.isClosed
  have h_front_sub : frontier E ⊆
      ⋃ i : Fin d,
        ({w : Fin d → Circle | w i = Real.fourierChar (J.lower i)} ∪
         {w : Fin d → Circle | w i = Real.fourierChar (J.upper i)}) := by
    intro w hw
    obtain ⟨hw_clos, hw_nint⟩ := hw
    obtain ⟨x, hx_Icc, rfl⟩ := h_clos hw_clos
    have hx_not_O : x ∉ O := fun hxO ↦ hw_nint (hO_int ⟨x, hxO, rfl⟩)
    simp only [O, Set.mem_univ_pi, not_forall] at hx_not_O
    obtain ⟨i, hi_not⟩ := hx_not_O
    have hi_le : J.lower i ≤ x i ∧ x i ≤ J.upper i :=
      (BoxIntegral.Box.Icc_eq_pi ▸ hx_Icc) i (Set.mem_univ i)
    have h_bd : x i = J.lower i ∨ x i = J.upper i := by
      rcases lt_or_eq_of_le hi_le.1 with hlt | heq
      · right
        rcases lt_or_eq_of_le hi_le.2 with hlt2 | heq2
        · exact absurd ⟨hlt, hlt2⟩ hi_not
        · exact heq2
      · exact Or.inl heq.symm
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rcases h_bd with hlow | hup
    · left; simp [torusParam_apply, hlow]
    · right; simp [torusParam_apply, hup]
  refine measure_mono_null h_front_sub (measure_iUnion_null fun i ↦ ?_)
  exact measure_union_null (torusHaar_coord_eq_zero i _) (torusHaar_coord_eq_zero i _)

/-- Real-valued Haar measure of `torusParam d '' (J : Set (Fin d → ℝ))` equals the Lebesgue
volume of `J`. -/
theorem torusHaar_real_image_box {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {J : BoxIntegral.Box (Fin d)}
    (hJ : J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes) :
    (torusHaar d).real (torusParam d '' (J : Set (Fin d → ℝ))) =
      volume.real (J : Set (Fin d → ℝ)) := by
  let P := BoxIntegral.unitPartition.prepartition n (torusUnitBox d)
  let E : Set (Fin d → Circle) := torusParam d '' (J : Set (Fin d → ℝ))
  have hE_meas : MeasurableSet E := measurableSet_image_torusParam_box hn hJ
  have hJ_sub : (J : Set (Fin d → ℝ)) ⊆ (torusUnitBox d : Set (Fin d → ℝ)) :=
    P.le_of_mem' J hJ
  have h_pre : (torusParam d ⁻¹' E) ∩ (torusUnitBox d : Set (Fin d → ℝ)) =
      (J : Set (Fin d → ℝ)) := by
    ext x
    constructor
    · rintro ⟨⟨y, hyJ, hyx⟩, hxU⟩
      have heq := (bijOn_torusParam_torusUnitBox d).injOn (hJ_sub hyJ) hxU hyx
      exact heq ▸ hyJ
    · intro hxJ
      exact ⟨⟨x, hxJ, rfl⟩, hJ_sub hxJ⟩
  have hmeas_eq : torusHaar d E = volume (J : Set (Fin d → ℝ)) := by
    rw [← map_torusParam_restrict_torusUnitBox d,
      Measure.map_apply (measurable_torusParam d) hE_meas,
      Measure.restrict_apply ((measurable_torusParam d) hE_meas), h_pre]
  rw [Measure.real, Measure.real]
  change (torusHaar d E).toReal = (volume (J : Set (Fin d → ℝ))).toReal
  rw [hmeas_eq]

/-- Convergence of empirical box frequencies along `kroneckerOrbit θ` to the box volume. -/
theorem tendsto_cesaro_kroneckerOrbit_box_indicator {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    {J : BoxIntegral.Box (Fin d)}
    (hJ : J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes) :
    let E : Set (Fin d → Circle) := torusParam d '' (J : Set (Fin d → ℝ))
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, E.indicator (fun _ ↦ (1 : ℝ))
        (kroneckerOrbit θ k))
      Filter.atTop
      (nhds (volume.real (J : Set (Fin d → ℝ)))) := by
  intro E
  have h_port : Filter.Tendsto
      (fun M : ℕ ↦ (kroneckerEmpiricalMeasure θ M : Measure (Fin d → Circle)) E)
      Filter.atTop
      (nhds (torusHaar d E)) :=
    MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_kroneckerEmpiricalMeasure hθ) (torusHaar_frontier_box_image_eq_zero J)
  have h_real : Filter.Tendsto
      (fun M : ℕ ↦ (kroneckerEmpiricalMeasure θ M : Measure (Fin d → Circle)).real E)
      Filter.atTop
      (nhds ((torusHaar d).real E)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (torusHaar d) E)).comp h_port
  rw [torusHaar_real_image_box hn hJ] at h_real
  have heq : (fun M : ℕ ↦ (kroneckerEmpiricalMeasure θ M : Measure (Fin d → Circle)).real E) =
      fun M : ℕ ↦
        ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (M + 1),
          E.indicator (fun _ ↦ (1 : ℝ)) (kroneckerOrbit θ k) := by
    ext M
    simpa [Nat.cast_add, Nat.cast_one] using kroneckerEmpiricalMeasure_apply_real θ M E
  rw [heq] at h_real
  exact (tendsto_add_atTop_iff_nat 1).mp h_real

/-! ### Weyl equidistribution for Riemann-integrable functions and finite approximation -/

private lemma mem_box_image_clm_bounds {d n : ℕ} [NeZero n]
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) (L : ℂ →L[ℝ] ℝ)
    (w : Fin d → Circle) :
    let P := BoxIntegral.unitPartition.prepartition n (torusUnitBox d)
    let u : (Fin d → ℝ) → ℝ := fun x ↦ L (f (torusParam d x))
    (∑ J ∈ P.boxes,
      sInf (u '' BoxIntegral.Box.Icc J) *
        (torusParam d '' (J : Set (Fin d → ℝ))).indicator (fun _ ↦ (1 : ℝ)) w) ≤ L (f w) ∧
    L (f w) ≤
      ∑ J ∈ P.boxes,
        sSup (u '' BoxIntegral.Box.Icc J) *
          (torusParam d '' (J : Set (Fin d → ℝ))).indicator (fun _ ↦ (1 : ℝ)) w := by
  classical
  intro P u
  have hpart : P.IsPartition :=
    BoxIntegral.unitPartition.prepartition_isPartition n (torusUnitBox_hasIntegralVertices d)
  obtain ⟨x, hxU, rfl⟩ := (bijOn_torusParam_torusUnitBox d).surjOn (Set.mem_univ w)
  obtain ⟨J₀, hJ₀, hxJ₀⟩ := hpart x hxU
  have hmem_J₀ : torusParam d x ∈ torusParam d '' (J₀ : Set (Fin d → ℝ)) := ⟨x, hxJ₀, rfl⟩
  have hnot_mem {J : BoxIntegral.Box (Fin d)} (hJ : J ∈ P.boxes) (hne : J ≠ J₀) :
      torusParam d x ∉ torusParam d '' (J : Set (Fin d → ℝ)) := by
    rintro ⟨y, hyJ, hyx⟩
    have hyU : y ∈ (torusUnitBox d : Set (Fin d → ℝ)) := P.le_of_mem' J hJ hyJ
    have hy_eq : y = x := (bijOn_torusParam_torusUnitBox d).injOn hyU hxU hyx
    exact (P.pairwiseDisjoint hJ hJ₀ hne).notMem_of_mem_left (hy_eq ▸ hyJ) hxJ₀
  have hsum_val (c : BoxIntegral.Box (Fin d) → ℝ) :
      (∑ J ∈ P.boxes,
        c J * (torusParam d '' (J : Set (Fin d → ℝ))).indicator (fun _ ↦ (1 : ℝ))
          (torusParam d x)) = c J₀ := by
    rw [Finset.sum_eq_single J₀]
    · simp [indicator_of_mem hmem_J₀]
    · intro J hJ hne
      simp [indicator_of_notMem (hnot_mem hJ hne)]
    · intro hnot
      exact absurd hJ₀ hnot
  rw [hsum_val, hsum_val]
  exact hf.mem_Icc_sInf_sSup_comp_clm L (P.le_of_mem' J₀ hJ₀)
    (BoxIntegral.Box.coe_subset_Icc hxJ₀)

private lemma tendsto_cesaro_kroneckerOrbit_clm {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) (L : ℂ →L[ℝ] ℝ)
    (hosc : ∀ {ε : ℝ}, 0 < ε →
      let u : (Fin d → ℝ) → ℝ := fun x ↦ L (f (torusParam d x))
      ∃ (n : ℕ) (_ : NeZero n), 2 ≤ n ∧
        (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (torusUnitBox d)).boxes,
          volume.real (J : Set (Fin d → ℝ)) *
            (sSup (u '' BoxIntegral.Box.Icc J) - sInf (u '' BoxIntegral.Box.Icc J))) ≤ ε) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, L (f (kroneckerOrbit θ k)))
      Filter.atTop
      (nhds (L (∫ w, f w ∂torusHaar d))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hne, hn2, hosc_le⟩ := hosc (show 0 < ε / 3 by positivity)
  let P := BoxIntegral.unitPartition.prepartition n (torusUnitBox d)
  let u : (Fin d → ℝ) → ℝ := fun x ↦ L (f (torusParam d x))
  let m : BoxIntegral.Box (Fin d) → ℝ := fun J ↦ sInf (u '' BoxIntegral.Box.Icc J)
  let M_sup : BoxIntegral.Box (Fin d) → ℝ := fun J ↦ sSup (u '' BoxIntegral.Box.Icc J)
  let E : BoxIntegral.Box (Fin d) → Set (Fin d → Circle) :=
    fun J ↦ torusParam d '' (J : Set (Fin d → ℝ))
  let B : ℝ := (∑ J ∈ P.boxes, (|m J| + |M_sup J|)) + 1
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ J ∈ P.boxes, (|m J| + |M_sup J|) :=
      Finset.sum_nonneg fun J _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have h_each : ∀ J ∈ P.boxes, ∀ᶠ M : ℕ in Filter.atTop,
      |(M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, (E J).indicator (fun _ ↦ (1 : ℝ)) (kroneckerOrbit θ k) -
        volume.real (J : Set (Fin d → ℝ))| ≤ ε / (3 * B) := by
    intro J hJ
    have hlim := (tendsto_cesaro_kroneckerOrbit_box_indicator hn2 hθ hJ).eventually
      (Metric.ball_mem_nhds _ (show 0 < ε / (3 * B) by positivity))
    filter_upwards [hlim] with M hM
    exact (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hM).le
  have h_all : ∀ᶠ M : ℕ in Filter.atTop,
      1 ≤ M ∧ ∀ J ∈ P.boxes,
        |(M : ℝ)⁻¹ * ∑ k ∈ Finset.range M,
            (E J).indicator (fun _ ↦ (1 : ℝ)) (kroneckerOrbit θ k) -
          volume.real (J : Set (Fin d → ℝ))| ≤ ε / (3 * B) :=
    (Filter.eventually_ge_atTop 1).and ((Filter.eventually_all_finset P.boxes).mpr h_each)
  obtain ⟨M₀, hM₀⟩ := h_all.exists_forall_of_atTop
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨_, hμ_close⟩ := hM₀ M hM
  let μ_emp : BoxIntegral.Box (Fin d) → ℝ := fun J ↦
    (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, (E J).indicator (fun _ ↦ (1 : ℝ)) (kroneckerOrbit θ k)
  let a : ℝ := (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, L (f (kroneckerOrbit θ k))
  let b : ℝ := L (∫ w, f w ∂torusHaar d)
  let l_emp : ℝ := ∑ J ∈ P.boxes, m J * μ_emp J
  let u_emp : ℝ := ∑ J ∈ P.boxes, M_sup J * μ_emp J
  let l_vol : ℝ := ∑ J ∈ P.boxes, volume.real (J : Set (Fin d → ℝ)) * m J
  let u_vol : ℝ := ∑ J ∈ P.boxes, volume.real (J : Set (Fin d → ℝ)) * M_sup J
  have hsum_emp (c : BoxIntegral.Box (Fin d) → ℝ) :
      (∑ J ∈ P.boxes, c J * μ_emp J) =
        (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M, ∑ J ∈ P.boxes,
          c J * (E J).indicator (fun _ ↦ (1 : ℝ)) (kroneckerOrbit θ k) := by
    have hterm (J : BoxIntegral.Box (Fin d)) :
        c J * μ_emp J = (M : ℝ)⁻¹ * ∑ k ∈ Finset.range M,
          c J * (E J).indicator (fun _ ↦ (1 : ℝ)) (kroneckerOrbit θ k) := by
      dsimp only [μ_emp]
      rw [mul_left_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun J _ ↦ hterm J, ← Finset.mul_sum, Finset.sum_comm]
  have ha_bounds : l_emp ≤ a ∧ a ≤ u_emp := by
    have hpt (k : ℕ) := mem_box_image_clm_bounds (n := n) hf L (kroneckerOrbit θ k)
    have hinv_nn : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
    dsimp only [l_emp, u_emp]
    rw [hsum_emp m, hsum_emp M_sup]
    exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (hpt k).1) hinv_nn,
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (hpt k).2) hinv_nn⟩
  have hb_bounds : l_vol ≤ b ∧ b ≤ u_vol :=
    ⟨hf.darboux_lower_le_integral_comp_clm L n, hf.integral_comp_clm_le_darboux_upper L n⟩
  have h_emp_vol_diff (c : BoxIntegral.Box (Fin d) → ℝ) (hc_lt : ∑ J ∈ P.boxes, |c J| < B) :
      |(∑ J ∈ P.boxes, c J * μ_emp J) -
        ∑ J ∈ P.boxes, volume.real (J : Set (Fin d → ℝ)) * c J| < ε / 3 := by
    have h1 : |(∑ J ∈ P.boxes, c J * μ_emp J) -
        ∑ J ∈ P.boxes, volume.real (J : Set (Fin d → ℝ)) * c J| ≤
        ∑ J ∈ P.boxes, |c J| * |μ_emp J - volume.real (J : Set (Fin d → ℝ))| := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
      rw [mul_comm (volume.real (J : Set (Fin d → ℝ))), ← mul_sub, abs_mul]
    have h2 : ∑ J ∈ P.boxes, |c J| * |μ_emp J - volume.real (J : Set (Fin d → ℝ))| ≤
        (∑ J ∈ P.boxes, |c J|) * (ε / (3 * B)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left (hμ_close J hJ) (abs_nonneg _)
    have h3 : (∑ J ∈ P.boxes, |c J|) * (ε / (3 * B)) < B * (ε / (3 * B)) :=
      mul_lt_mul_of_pos_right hc_lt (by positivity)
    have h4 : B * (ε / (3 * B)) = ε / 3 := by
      field_simp [hB_pos.ne']
    linarith
  have hl_diff : |l_emp - l_vol| < ε / 3 := h_emp_vol_diff m (by
    have hle : ∑ J ∈ P.boxes, |m J| ≤ ∑ J ∈ P.boxes, (|m J| + |M_sup J|) :=
      Finset.sum_le_sum fun J _ ↦ le_add_of_nonneg_right (abs_nonneg _)
    dsimp only [B]
    linarith)
  have hu_diff : |u_emp - u_vol| < ε / 3 := h_emp_vol_diff M_sup (by
    have hle : ∑ J ∈ P.boxes, |M_sup J| ≤ ∑ J ∈ P.boxes, (|m J| + |M_sup J|) :=
      Finset.sum_le_sum fun J _ ↦ le_add_of_nonneg_left (abs_nonneg _)
    dsimp only [B]
    linarith)
  have hosc_vol : u_vol - l_vol ≤ ε / 3 := by
    dsimp only [u_vol, l_vol]
    rw [← Finset.sum_sub_distrib]
    simpa [← mul_sub] using hosc_le
  have hl_abs := abs_lt.mp hl_diff
  have hu_abs := abs_lt.mp hu_diff
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ha_bounds.1, ha_bounds.2, hb_bounds.1, hb_bounds.2]

/-- **Weyl equidistribution theorem for Riemann-integrable functions on $\mathbb{T}^d$**: under
rational independence of $(1, \theta_0/(2\pi), \dots, \theta_{d-1}/(2\pi))$, the Cesàro averages
along `kroneckerOrbit θ` converge to $\int_{\mathbb{T}^d} f(w) \, dm_d(w)$ for every
`IsTorusRiemannIntegrable` function `f`. -/
theorem tendsto_cesaro_kroneckerOrbit_of_isTorusRiemannIntegrable {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    {f : (Fin d → Circle) → ℂ} (hf : IsTorusRiemannIntegrable f) :
    Filter.Tendsto
      (fun M : ℕ ↦ (M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f (kroneckerOrbit θ k))
      Filter.atTop
      (nhds (∫ w, f w ∂torusHaar d)) := by
  have hre_lim := tendsto_cesaro_kroneckerOrbit_clm hθ hf Complex.reCLM fun {ε} hε ↦ by
    obtain ⟨n, hne, hn2, hre, _⟩ :=
      exists_darboux_oscillation_le_of_isTorusRiemannIntegrable hf hε
    exact ⟨n, hne, hn2, hre⟩
  have him_lim := tendsto_cesaro_kroneckerOrbit_clm hθ hf Complex.imCLM fun {ε} hε ↦ by
    obtain ⟨n, hne, hn2, _, him⟩ :=
      exists_darboux_oscillation_le_of_isTorusRiemannIntegrable hf hε
    exact ⟨n, hne, hn2, him⟩
  have hre_eq : (fun M : ℕ ↦
      (((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f (kroneckerOrbit θ k)).re : ℂ)) =
      fun M : ℕ ↦ (((M : ℝ)⁻¹ * ∑ k ∈ Finset.range M,
        Complex.reCLM (f (kroneckerOrbit θ k)) : ℝ) : ℂ) := by
    ext M
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum]
  have him_eq : (fun M : ℕ ↦
      (((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f (kroneckerOrbit θ k)).im : ℂ) * Complex.I) =
      fun M : ℕ ↦ (((M : ℝ)⁻¹ * ∑ k ∈ Finset.range M,
        Complex.imCLM (f (kroneckerOrbit θ k)) : ℝ) : ℂ) * Complex.I := by
    ext M
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.im_sum]
  have hre_c : Filter.Tendsto
      (fun M : ℕ ↦ (((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f (kroneckerOrbit θ k)).re : ℂ))
      Filter.atTop (nhds ((∫ w, f w ∂torusHaar d).re : ℂ)) := by
    rw [hre_eq]
    exact (Complex.continuous_ofReal.tendsto _).comp hre_lim
  have him_c : Filter.Tendsto
      (fun M : ℕ ↦ (((M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f (kroneckerOrbit θ k)).im : ℂ) *
        Complex.I)
      Filter.atTop (nhds (((∫ w, f w ∂torusHaar d).im : ℂ) * Complex.I)) := by
    rw [him_eq]
    exact ((Complex.continuous_ofReal.tendsto _).comp him_lim).mul_const Complex.I
  have hsum := hre_c.add him_c
  simpa only [Complex.re_add_im] using hsum

/-- Simultaneous finite-time Cesàro approximation along `kroneckerOrbit θ` for any finite family
of Riemann-integrable functions on $\mathbb{T}^d$. -/
theorem exists_cesaro_kroneckerOrbit_approx {d : ℕ} {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    {ι : Type*} [Finite ι] (f : ι → (Fin d → Circle) → ℂ)
    (hf : ∀ i, IsTorusRiemannIntegrable (f i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ i : ι,
      ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f i (kroneckerOrbit θ k) -
        ∫ w, f i w ∂torusHaar d‖ ≤ δ := by
  have h_each : ∀ i : ι, ∀ᶠ M : ℕ in Filter.atTop,
      ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f i (kroneckerOrbit θ k) -
        ∫ w, f i w ∂torusHaar d‖ ≤ δ := by
    intro i
    have hlim := (tendsto_cesaro_kroneckerOrbit_of_isTorusRiemannIntegrable hθ (hf i)).eventually
      (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hlim] with M hM
    rw [dist_eq_norm] at hM
    exact hM.le
  have h_all : ∀ᶠ M : ℕ in Filter.atTop,
      1 ≤ M ∧ ∀ i : ι,
        ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M, f i (kroneckerOrbit θ k) -
          ∫ w, f i w ∂torusHaar d‖ ≤ δ :=
    (Filter.eventually_ge_atTop 1).and (Filter.eventually_all.mpr h_each)
  exact h_all.exists

/-- Simultaneous finite-time Cesàro approximation for `phaseSelectionMap` to any positive tolerance
$\delta > 0$. -/
theorem exists_cesaro_kroneckerOrbit_phase_approx_of_pos {d : ℕ} (hd : 1 ≤ d) {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    {ε : Fin d → ℝ} (hε : ∀ j : Fin d, ε j = -1 ∨ ε j = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ j : Fin d,
      ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M,
          (phaseSelectionMap ε (kroneckerOrbit θ k) : ℂ) * (kroneckerOrbit θ k j : ℂ) -
        (phaseSelectionConstant d : ℂ) * (ε j : ℂ)‖ ≤ δ := by
  have h := exists_cesaro_kroneckerOrbit_approx hθ
    (fun (j : Fin d) (w : Fin d → Circle) ↦ (phaseSelectionMap ε w : ℂ) * (w j : ℂ))
    (isTorusRiemannIntegrable_phaseSelectionMap_mul_coord hd hε) hδ
  simpa only [integral_phaseSelectionMap_mul_coord hd hε] using h

/-- **Simultaneous sign approximation via Kronecker orbits**: for $d \ge 1$,
$\varepsilon_j \in \{-1, 1\}$, and rationally independent angles $\theta$, there exists $M \ge 1$
such that the Cesàro average of $\Gamma(\text{orbit}(k)) e^{i k \theta_j}$ approximates
$c_d \varepsilon_j$ within $c_d / 16$ uniformly for all $j < d$. -/
theorem exists_cesaro_kroneckerOrbit_phase_approx {d : ℕ} (hd : 1 ≤ d) {θ : Fin d → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun j : Fin d ↦ θ j / (2 * Real.pi))))
    {ε : Fin d → ℝ} (hε : ∀ j : Fin d, ε j = -1 ∨ ε j = 1) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ j : Fin d,
      ‖(M : ℂ)⁻¹ * ∑ k ∈ Finset.range M,
          (phaseSelectionMap ε (kroneckerOrbit θ k) : ℂ) * (kroneckerOrbit θ k j : ℂ) -
        (phaseSelectionConstant d : ℂ) * (ε j : ℂ)‖ ≤
        phaseSelectionConstant d / 16 :=
  exists_cesaro_kroneckerOrbit_phase_approx_of_pos hd hθ hε
    (div_pos (phaseSelectionConstant_pos hd) (by norm_num))

end Papers.arxiv_2609_29679
