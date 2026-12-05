module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Independence Testing under $H_0$: Degeneracy, Spectral Decomposition, and Plug-In Discrepancy

Formalization of the structural results of Section 5 of Suresh, Kattumannil, and Ghosh
(`arXiv:2610.34932v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `cmKernelOracle_eq_mul`: product factorization $h((x_0, y_0), (x_1, y_1)) =
  h_X(x_0, x_1)\, h_Y(y_0, y_1)$ (`main.tex`, line 541).
- `uStatProj1_cmKernelOracle_eq_zero_of_indepFun`: order-1 degeneracy of the oracle kernel under
  $H_0 : X \perp Y$, showing $h_1(x_0, y_0) = 0$ everywhere and $\sigma_1^2 = \mathrm{Var}(h_1) = 0$
  (`main.tex`, line 538).
- `helmertEigenvalue`, `helmertBasis`, `catWeight_spectral_decomposition`: explicit
  finite-dimensional Hilbert–Schmidt spectral decomposition
  $D_p(y_1, y_2) = \sum_{k=1}^R \eta_k \psi_k(y_1) \psi_k(y_2)$ with $\eta_0 = 0$, $\eta_j = -1$
  ($j \ne 0$), and $p$-orthonormal weighted Helmert basis functions $\psi_k$ (`main.tex`, line 545).
- `cmTestStat_sub_cmTestStatOracle_eq`: exact algebraic decomposition of the $n$-scaled plug-in
  discrepancy $n \widehat{\mathrm{CM}} - n \widehat{\mathrm{CM}}^*$ in terms of
  $\sqrt{n}(\widehat{U}_k - p_k^2 U)$ and $\sqrt{n}(\widehat{p}_k - p_k)$ (`main.tex`, line 558).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2610_34932

/-! ### 1. Product Factorization under $H_0$ -/

/-- **Product factorization of the oracle kernel (`main.tex`, Section 5, line 541)**:
$h((x_0, y_0), (x_1, y_1)) = h_X(x_0, x_1)\, h_Y(y_0, y_1)$. -/
theorem cmKernelOracle_eq_mul {R : ℕ} (p : Fin R → ℝ) (z : Fin 2 → ℝ × Fin R) :
    cmKernelOracle p z = absDiffKernel (z 0).1 (z 1).1 * catWeight p (z 0).2 (z 1).2 := rfl

/-! ### 2. Order-1 Degeneracy under $H_0$ -/

/-- Single-indicator formula for `catWeight p y₀ y`. -/
theorem catWeight_eq_one_sub_ite {R : ℕ} (p : Fin R → ℝ) (y₀ y : Fin R) :
    catWeight p y₀ y = 1 - if y = y₀ then (p y₀)⁻¹ else 0 := by
  rw [catWeight_def]
  congr 1
  have hterm :
      (fun k : Fin R ↦ if y₀ = k ∧ y = k then (p k)⁻¹ else 0) =
      fun k : Fin R ↦ if k = y₀ then (if y = y₀ then (p y₀)⁻¹ else 0) else 0 := by
    ext k
    by_cases hk : k = y₀
    · subst hk; simp
    · have hnot : ¬ (y₀ = k ∧ y = k) := fun h ↦ hk h.1.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  rw [hterm, Finset.sum_ite_eq']
  simp

/-- Marginal zero-mean property $\int D_p(y_0, Y)\,\mathrm{d}\mu = 0$ when
$p = \mathrm{catProb}\,\mu$ and $p_{y_0} > 0$. -/
theorem integral_catWeight_catProb_eq_zero {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] {y₀ : Fin R} (hy₀ : 0 < catProb μ y₀) :
    ∫ w : ℝ × Fin R, catWeight (catProb μ) y₀ w.2 ∂μ = 0 := by
  let S : Set (ℝ × Fin R) := {w : ℝ × Fin R | w.2 = y₀}
  have hS : MeasurableSet S := measurable_snd (measurableSet_singleton y₀)
  have hind :
      (fun w : ℝ × Fin R ↦ if w.2 = y₀ then (catProb μ y₀)⁻¹ else 0) =
      S.indicator (fun _ ↦ (catProb μ y₀)⁻¹) := by
    ext w
    by_cases hw : w.2 = y₀ <;> simp [S, hw]
  have hint_ind :
      ∫ w : ℝ × Fin R, S.indicator (fun _ ↦ (catProb μ y₀)⁻¹) w ∂μ = 1 := by
    rw [integral_indicator_const _ hS, smul_eq_mul]
    have hS_eq : μ.real S = catProb μ y₀ := (catProb_def μ y₀).symm
    rw [hS_eq]
    exact mul_inv_cancel₀ hy₀.ne'
  simp_rw [catWeight_eq_one_sub_ite]
  have hind2 :
      (fun w : ℝ × Fin R ↦ 1 - if w.2 = y₀ then (catProb μ y₀)⁻¹ else 0) =
      fun w : ℝ × Fin R ↦ 1 - S.indicator (fun _ ↦ (catProb μ y₀)⁻¹) w :=
    funext fun w ↦ by rw [congrFun hind w]
  rw [hind2, integral_sub (integrable_const (1 : ℝ)) ((integrable_const _).indicator hS),
    integral_const, probReal_univ, one_smul, hint_ind, sub_self]

/-- Conditional expectation $\mathbb{E}[h(z_0, Z_1)] = 0$ for every $z_0 \in \mathbb{R} \times
\mathrm{Fin}\,R$ when $X$ and $Y$ are independent under $\mu$. -/
theorem integral_cmKernelOracle_pair_eq_zero_of_indepFun {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hindep : IndepFun Prod.fst Prod.snd μ)
    (hX_int : Integrable (fun w : ℝ × Fin R ↦ w.1) μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) (z₀ : ℝ × Fin R) :
    ∫ w : ℝ × Fin R, cmKernelOracle (catProb μ) ![z₀, w] ∂μ = 0 := by
  have hsplit :
      (fun w : ℝ × Fin R ↦ cmKernelOracle (catProb μ) ![z₀, w]) =
      fun w : ℝ × Fin R ↦ absDiffKernel z₀.1 w.1 * catWeight (catProb μ) z₀.2 w.2 := by
    ext w; simp [cmKernelOracle_def, absDiffKernel_def]
  rw [hsplit]
  have hφ_meas : Measurable (fun x : ℝ ↦ absDiffKernel z₀.1 x) := by
    simp only [absDiffKernel_def]; fun_prop
  have hψ_meas : Measurable (fun y : Fin R ↦ catWeight (catProb μ) z₀.2 y) :=
    Measurable.of_discrete
  have hind_prod :
      IndepFun (fun w : ℝ × Fin R ↦ absDiffKernel z₀.1 w.1)
        (fun w : ℝ × Fin R ↦ catWeight (catProb μ) z₀.2 w.2) μ :=
    hindep.comp hφ_meas hψ_meas
  have hφ_int : Integrable (fun w : ℝ × Fin R ↦ absDiffKernel z₀.1 w.1) μ := by
    have hsub : Integrable (fun w : ℝ × Fin R ↦ z₀.1 - w.1) μ :=
      (integrable_const z₀.1).sub hX_int
    simpa only [absDiffKernel_def] using hsub.abs
  have hψ_int : Integrable (fun w : ℝ × Fin R ↦ catWeight (catProb μ) z₀.2 w.2) μ := by
    let S : Set (ℝ × Fin R) := {w : ℝ × Fin R | w.2 = z₀.2}
    have hS : MeasurableSet S := measurable_snd (measurableSet_singleton z₀.2)
    have hind :
        (fun w : ℝ × Fin R ↦ catWeight (catProb μ) z₀.2 w.2) =
        fun w : ℝ × Fin R ↦ 1 - S.indicator (fun _ ↦ (catProb μ z₀.2)⁻¹) w := by
      ext w
      by_cases hw : w.2 = z₀.2 <;> simp [catWeight_eq_one_sub_ite, S, hw]
    rw [hind]
    exact (integrable_const (1 : ℝ)).sub ((integrable_const _).indicator hS)
  rw [hind_prod.integral_fun_mul_eq_mul_integral
      hφ_int.aestronglyMeasurable hψ_int.aestronglyMeasurable,
    integral_catWeight_catProb_eq_zero μ (hp z₀.2), mul_zero]

private lemma measurable_cmKernelOracle_local {R : ℕ} (p : Fin R → ℝ) :
    Measurable (cmKernelOracle p) := by
  have h1 : Measurable (fun z : Fin 2 → ℝ × Fin R ↦ |(z 0).1 - (z 1).1|) := by fun_prop
  have h2 : Measurable (fun z : Fin 2 → ℝ × Fin R ↦ catWeight p (z 0).2 (z 1).2) := by
    have hpair : Measurable (fun z : Fin 2 → ℝ × Fin R ↦ ((z 0).2, (z 1).2)) := by fun_prop
    exact (Measurable.of_discrete (f := fun q : Fin R × Fin R ↦ catWeight p q.1 q.2)).comp hpair
  have heq : cmKernelOracle p =
      (fun z : Fin 2 → ℝ × Fin R ↦ |(z 0).1 - (z 1).1|) *
        (fun z : Fin 2 → ℝ × Fin R ↦ catWeight p (z 0).2 (z 1).2) :=
    funext fun z ↦ cmKernelOracle_def p z
  rw [heq]
  exact h1.mul h2

/-- **Order-1 degeneracy of the oracle kernel under $H_0$ (`main.tex`, Section 5, line 538)**:
when $X$ and $Y$ are independent under $\mu$, $X \in L^1(\mu)$, and $p_k > 0$ for all $k$,
the first-order Hoeffding projection $h_1(x_0, y_0)$ vanishes identically and
$\sigma_1^2 = \mathrm{Var}(h_1(X_1, Y_1)) = 0$. -/
theorem uStatProj1_cmKernelOracle_eq_zero_of_indepFun {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hindep : IndepFun Prod.fst Prod.snd μ)
    (hX_int : Integrable (fun w : ℝ × Fin R ↦ w.1) μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) :
    (∀ z₀ : ℝ × Fin R, uStatProj1 μ (cmKernelOracle (catProb μ)) z₀ = 0) ∧
      Var[uStatProj1 μ (cmKernelOracle (catProb μ)); μ] = 0 := by
  let h : (Fin 2 → ℝ × Fin R) → ℝ := cmKernelOracle (catProb μ)
  have hh_meas : Measurable h := measurable_cmKernelOracle_local (catProb μ)
  have hcond (z₀ : ℝ × Fin R) :
      ∫ u : Fin 1 → ℝ × Fin R, h (Fin.cons z₀ u) ∂(Measure.pi fun _ : Fin 1 ↦ μ) = 0 := by
    have hmp : MeasurePreserving (fun w : ℝ × Fin R ↦ (fun _ : Fin 1 ↦ w))
        μ (Measure.pi fun _ : Fin 1 ↦ μ) :=
      (measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)).symm
    have hmeas : Measurable (fun u : Fin 1 → ℝ × Fin R ↦ h (Fin.cons z₀ u)) := by
      refine hh_meas.comp (measurable_pi_iff.mpr fun j ↦ ?_)
      fin_cases j
      · exact measurable_const
      · exact measurable_pi_apply 0
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
    have hcons_arg (w : ℝ × Fin R) : Fin.cons z₀ (fun _ : Fin 1 ↦ w) = ![z₀, w] :=
      funext fun j ↦ by fin_cases j <;> rfl
    have hcons :
        (fun w : ℝ × Fin R ↦ h (Fin.cons z₀ (fun _ : Fin 1 ↦ w))) =
        fun w : ℝ × Fin R ↦ h ![z₀, w] :=
      funext fun w ↦ congrArg h (hcons_arg w)
    rw [hcons]
    exact integral_cmKernelOracle_pair_eq_zero_of_indepFun μ hindep hX_int hp z₀
  have hmean : uStatMean μ h = 0 := by
    rw [uStatMean_def]
    have hmp0 := measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ) 0
    have hprod_eq :
        (∫ y : Fin 2 → ℝ × Fin R, h y ∂(Measure.pi fun _ : Fin 2 ↦ μ)) =
        ∫ q : (ℝ × Fin R) × (Fin 1 → ℝ × Fin R), h (Fin.cons q.1 q.2)
          ∂(μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) := by
      have hsymm := hmp0.symm
      rw [← hsymm.map_eq, integral_map hsymm.measurable.aemeasurable hh_meas.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      congr 1
    rw [hprod_eq]
    have hint_prod :
        Integrable (fun q : (ℝ × Fin R) × (Fin 1 → ℝ × Fin R) ↦ h (Fin.cons q.1 q.2))
          (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) := by
      let C : ℝ := ∑ y₁ : Fin R, ∑ y₂ : Fin R, |catWeight (catProb μ) y₁ y₂|
      have hC_nn : 0 ≤ C :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hw_le (y₁ y₂ : Fin R) : |catWeight (catProb μ) y₁ y₂| ≤ C :=
        (Finset.single_le_sum (f := fun b ↦ |catWeight (catProb μ) y₁ b|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y₂)).trans
          (Finset.single_le_sum (f := fun a ↦ ∑ b, |catWeight (catProb μ) a b|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y₁))
      have hX_norm : Integrable (fun w : ℝ × Fin R ↦ ‖w.1‖) μ := hX_int.norm
      have h1_int :=
        (measurePreserving_fst (μ := μ)
          (ν := Measure.pi fun _ : Fin 1 ↦ μ)).integrable_comp_of_integrable hX_norm
      have h2_int :=
        ((measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).comp
          (measurePreserving_snd (μ := μ)
            (ν := Measure.pi fun _ : Fin 1 ↦ μ))).integrable_comp_of_integrable hX_norm
      have hint_dom :
          Integrable (fun q : (ℝ × Fin R) × (Fin 1 → ℝ × Fin R) ↦
            C * (|q.1.1| + |(q.2 0).1|)) (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) := by
        simpa only [Function.comp_apply, Pi.add_apply, Function.eval, Real.norm_eq_abs] using
          (h1_int.add h2_int).const_mul C
      have hmeas_q :
          Measurable (fun q : (ℝ × Fin R) × (Fin 1 → ℝ × Fin R) ↦ h (Fin.cons q.1 q.2)) := by
        refine hh_meas.comp (measurable_pi_iff.mpr fun j ↦ ?_)
        fin_cases j
        · exact measurable_fst
        · exact (measurable_pi_apply 0).comp measurable_snd
      refine hint_dom.mono' hmeas_q.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      simp only [h, cmKernelOracle_def, Fin.cons_zero, Fin.cons_one, abs_mul, abs_abs, mul_comm C]
      exact mul_le_mul (abs_sub _ _) (hw_le _ _) (abs_nonneg _) (by positivity)
    rw [integral_prod _ hint_prod]
    simp_rw [hcond, integral_zero]
  have hproj : ∀ z₀ : ℝ × Fin R, uStatProj1 μ h z₀ = 0 := fun z₀ ↦ by
    rw [uStatProj1_eq_integral_finCons, hcond z₀, hmean, sub_self]
  exact ⟨hproj, (variance_congr (Filter.Eventually.of_forall hproj)).trans (variance_zero μ)⟩

/-! ### 3. Finite-Dimensional Hilbert–Schmidt Spectral Decomposition of $h_Y$ -/

/-- Eigenvalues of the categorical dissimilarity kernel $D_p(y_1, y_2)$ with respect to the
probability measure $p$: $\eta_0 = 0$ and $\eta_k = -1$ for $k \ne 0$ (`main.tex`, line 545). -/
@[expose] noncomputable def helmertEigenvalue {R : ℕ} (k : Fin R) : ℝ :=
  if k.val = 0 then 0 else -1

/-- Defining formula for `helmertEigenvalue`. -/
lemma helmertEigenvalue_def {R : ℕ} (k : Fin R) :
    helmertEigenvalue k = if k.val = 0 then 0 else -1 := rfl

@[simp]
lemma helmertEigenvalue_zero {R : ℕ} [NeZero R] :
    helmertEigenvalue (0 : Fin R) = 0 := by
  simp [helmertEigenvalue_def]

@[simp]
lemma helmertEigenvalue_of_ne_zero {R : ℕ} [NeZero R] {k : Fin R} (hk : k ≠ 0) :
    helmertEigenvalue k = -1 := by
  have hk_val : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
  simp [helmertEigenvalue_def, hk_val]

/-- Cumulative category probability $P_m = \sum_{y \le m} p_y$. -/
noncomputable def cumCatProb {R : ℕ} (p : Fin R → ℝ) (m : ℕ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m), p y

/-- $p$-orthonormal weighted Helmert basis functions $\psi_k : \mathrm{Fin}\,R \to \mathbb{R}$
(`main.tex`, line 545): $\psi_0(y) = 1$, and for $k = m + 1 \ge 1$,
$\psi_{m+1}(y) = \sqrt{p_{m+1}/(P_m P_{m+1})}$ for $y \le m$,
$-\sqrt{P_m/(p_{m+1} P_{m+1})}$ for $y = m + 1$, and $0$ for $y > m + 1$. -/
noncomputable def helmertBasis {R : ℕ} (p : Fin R → ℝ) (k y : Fin R) : ℝ :=
  if k.val = 0 then 1
  else
    let m := k.val - 1
    if y.val ≤ m then
      √(p k / (cumCatProb p m * cumCatProb p (m + 1)))
    else if y.val = m + 1 then
      -√(cumCatProb p m / (p k * cumCatProb p (m + 1)))
    else 0

private lemma cumCatProb_pos {R : ℕ} {p : Fin R → ℝ} (hp : ∀ j : Fin R, 0 < p j)
    (hR : 0 < R) (m : ℕ) : 0 < cumCatProb p m := by
  unfold cumCatProb
  refine Finset.sum_pos (fun y _ ↦ hp y) ?_
  refine ⟨⟨0, hR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le m⟩⟩

private lemma cumCatProb_succ_eq_add {R : ℕ} (p : Fin R → ℝ) {k : Fin R} (hk : k.val ≠ 0) :
    cumCatProb p ((k.val - 1) + 1) = cumCatProb p (k.val - 1) + p k := by
  let m := k.val - 1
  have hm1 : m + 1 = k.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
  unfold cumCatProb
  have hpart :
      Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m + 1) =
        insert k (Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hk_notMem : k ∉ Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hpart, Finset.sum_insert hk_notMem, add_comm]

private lemma sum_mul_helmertBasis_zero_of_ne_zero {R : ℕ} [NeZero R] {p : Fin R → ℝ}
    (hp : ∀ j : Fin R, 0 < p j) {k : Fin R} (hk : k ≠ 0) :
    ∑ y : Fin R, p y * helmertBasis p 0 y * helmertBasis p k y = 0 := by
  have hk_val : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
  have hR : 0 < R := NeZero.pos R
  let m := k.val - 1
  have hm1 : m + 1 = k.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_val)
  let P0 := cumCatProb p m
  let P1 := cumCatProb p (m + 1)
  have hP0_pos : 0 < P0 := cumCatProb_pos hp hR m
  have hP1_pos : 0 < P1 := cumCatProb_pos hp hR (m + 1)
  have hpk_pos : 0 < p k := hp k
  have h0_eval (y : Fin R) : helmertBasis p 0 y = 1 := by simp [helmertBasis]
  simp_rw [h0_eval, mul_one]
  have hsplit :
      ∑ y : Fin R, p y * helmertBasis p k y =
        (∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m), p y * helmertBasis p k y) +
          p k * helmertBasis p k k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin R ↦ y.val ≤ m)]
    congr 1
    have hrest :
        ∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ ¬ y.val ≤ m), p y * helmertBasis p k y =
          ∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ ¬ y.val ≤ m),
            if y = k then p k * helmertBasis p k k else 0 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy
      by_cases hyk : y = k
      · subst hyk; simp
      · have hy_ne : y.val ≠ m + 1 := fun h ↦ hyk (Fin.ext (h.trans hm1))
        simp [helmertBasis, hk_val, m, hy.2, hy_ne, hyk]
    rw [hrest, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ k.val ≤ m) h
  rw [hsplit]
  have hsum1 :
      ∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m), p y * helmertBasis p k y =
        P0 * √(p k / (P0 * P1)) := by
    have heq :
        ∀ y ∈ Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m),
          p y * helmertBasis p k y = p y * √(p k / (P0 * P1)) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      simp [helmertBasis, hk_val, m, hy.2, P0, P1]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul]
    rfl
  have hkk : helmertBasis p k k = -√(P0 / (p k * P1)) := by
    have hnot_le : ¬ k.val ≤ m := by omega
    simp [helmertBasis, hk_val, m, hnot_le, hm1, P0, P1]
  rw [hsum1, hkk]
  have hident : P0 * √(p k / (P0 * P1)) = p k * √(P0 / (p k * P1)) := by
    have h1 : P0 * √(p k / (P0 * P1)) = √(P0 * p k / P1) := by
      nth_rw 1 [← Real.sqrt_sq hP0_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg P0)]
      congr 1
      field_simp [hP0_pos.ne', hP1_pos.ne']
    have h2 : p k * √(P0 / (p k * P1)) = √(P0 * p k / P1) := by
      nth_rw 1 [← Real.sqrt_sq hpk_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg (p k))]
      congr 1
      field_simp [hpk_pos.ne', hP1_pos.ne']
    rw [h1, h2]
  linarith

private lemma sum_mul_helmertBasis_self_of_ne_zero {R : ℕ} [NeZero R] {p : Fin R → ℝ}
    (hp : ∀ j : Fin R, 0 < p j) {k : Fin R} (hk : k ≠ 0) :
    ∑ y : Fin R, p y * helmertBasis p k y * helmertBasis p k y = 1 := by
  have hk_val : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
  have hR : 0 < R := NeZero.pos R
  let m := k.val - 1
  have hm1 : m + 1 = k.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_val)
  let P0 := cumCatProb p m
  let P1 := cumCatProb p (m + 1)
  have hP0_pos : 0 < P0 := cumCatProb_pos hp hR m
  have hP1_pos : 0 < P1 := cumCatProb_pos hp hR (m + 1)
  have hpk_pos : 0 < p k := hp k
  have hP1_eq : P1 = P0 + p k := cumCatProb_succ_eq_add p hk_val
  have hsplit :
      ∑ y : Fin R, p y * helmertBasis p k y * helmertBasis p k y =
        (∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m),
          p y * helmertBasis p k y * helmertBasis p k y) +
          p k * helmertBasis p k k * helmertBasis p k k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin R ↦ y.val ≤ m)]
    congr 1
    have hrest :
        ∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ ¬ y.val ≤ m),
            p y * helmertBasis p k y * helmertBasis p k y =
          ∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ ¬ y.val ≤ m),
            if y = k then p k * helmertBasis p k k * helmertBasis p k k else 0 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy
      by_cases hyk : y = k
      · subst hyk; simp
      · have hy_ne : y.val ≠ m + 1 := fun h ↦ hyk (Fin.ext (h.trans hm1))
        simp [helmertBasis, hk_val, m, hy.2, hy_ne, hyk]
    rw [hrest, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ k.val ≤ m) h
  rw [hsplit]
  have hsum1 :
      ∑ y ∈ Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m),
          p y * helmertBasis p k y * helmertBasis p k y =
        P0 * (p k / (P0 * P1)) := by
    have heq :
        ∀ y ∈ Finset.univ.filter (fun y : Fin R ↦ y.val ≤ m),
          p y * helmertBasis p k y * helmertBasis p k y = p y * (p k / (P0 * P1)) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hval : helmertBasis p k y = √(p k / (P0 * P1)) := by
        simp [helmertBasis, hk_val, m, hy.2, P0, P1]
      rw [hval, mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul]
    rfl
  have hkk :
      p k * helmertBasis p k k * helmertBasis p k k = p k * (P0 / (p k * P1)) := by
    have hnot_le : ¬ k.val ≤ m := by omega
    have hval : helmertBasis p k k = -√(P0 / (p k * P1)) := by
      simp [helmertBasis, hk_val, m, hnot_le, hm1, P0, P1]
    rw [hval, mul_assoc, neg_mul_neg, Real.mul_self_sqrt (by positivity)]
  rw [hsum1, hkk]
  have hsimpl1 : P0 * (p k / (P0 * P1)) = p k / P1 := by field_simp [hP0_pos.ne', hP1_pos.ne']
  have hsimpl2 : p k * (P0 / (p k * P1)) = P0 / P1 := by field_simp [hpk_pos.ne', hP1_pos.ne']
  rw [hsimpl1, hsimpl2, ← add_div, add_comm, ← hP1_eq, div_self hP1_pos.ne']

private lemma sum_mul_helmertBasis_of_lt {R : ℕ} [NeZero R] {p : Fin R → ℝ}
    (hp : ∀ j : Fin R, 0 < p j) {k₁ k₂ : Fin R} (hk₁ : k₁ ≠ 0) (hlt : k₁ < k₂) :
    ∑ y : Fin R, p y * helmertBasis p k₁ y * helmertBasis p k₂ y = 0 := by
  have hk₁_val : k₁.val ≠ 0 := fun h ↦ hk₁ (Fin.ext h)
  have hk₂_val : k₂.val ≠ 0 := by omega
  let m₁ := k₁.val - 1
  let m₂ := k₂.val - 1
  let c₂ := √(p k₂ / (cumCatProb p m₂ * cumCatProb p (m₂ + 1)))
  have hpt :
      ∀ y : Fin R,
        p y * helmertBasis p k₁ y * helmertBasis p k₂ y =
          c₂ * (p y * helmertBasis p 0 y * helmertBasis p k₁ y) := by
    intro y
    have h0 : helmertBasis p 0 y = 1 := by simp [helmertBasis]
    rw [h0, mul_one]
    by_cases hy : y.val ≤ m₁ + 1
    · have hy2 : y.val ≤ m₂ := by omega
      have hk₂_eval : helmertBasis p k₂ y = c₂ := by
        simp [helmertBasis, hk₂_val, m₂, hy2, c₂]
      rw [hk₂_eval]
      ring
    · have hnot1 : ¬ y.val ≤ m₁ := by omega
      have hne1 : y.val ≠ m₁ + 1 := by omega
      have hk₁_eval : helmertBasis p k₁ y = 0 := by
        simp [helmertBasis, hk₁_val, m₁, hnot1, hne1]
      rw [hk₁_eval]
      ring
  simp_rw [hpt, ← Finset.mul_sum, sum_mul_helmertBasis_zero_of_ne_zero hp hk₁, mul_zero]

/-- **Orthonormality of the weighted Helmert basis with respect to $p$ (`main.tex`, line 545)**:
$\sum_{y=1}^R p_y \psi_k(y) \psi_l(y) = \delta_{k, l}$. -/
theorem sum_mul_helmertBasis_eq_ite {R : ℕ} [NeZero R] {p : Fin R → ℝ}
    (hp : ∀ j : Fin R, 0 < p j) (hsum : ∑ j : Fin R, p j = 1) (k l : Fin R) :
    ∑ y : Fin R, p y * helmertBasis p k y * helmertBasis p l y = if k = l then 1 else 0 := by
  rcases eq_or_ne k l with rfl | hkl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 (y : Fin R) : helmertBasis p 0 y = 1 := by simp [helmertBasis]
      simp_rw [h0, mul_one, hsum]
    · exact sum_mul_helmertBasis_self_of_ne_zero hp hk0
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkl)]
    rcases eq_or_ne k 0 with rfl | hk0
    · exact sum_mul_helmertBasis_zero_of_ne_zero hp (Ne.symm hkl)
    · rcases eq_or_ne l 0 with rfl | hl0
      · have hcomm :
            (∑ y : Fin R, p y * helmertBasis p k y * helmertBasis p 0 y) =
            ∑ y : Fin R, p y * helmertBasis p 0 y * helmertBasis p k y :=
          Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hcomm]
        exact sum_mul_helmertBasis_zero_of_ne_zero hp hk0
      · rcases lt_trichotomy k l with hlt | heq | hgt
        · exact sum_mul_helmertBasis_of_lt hp hk0 hlt
        · exact absurd heq hkl
        · have hcomm :
              (∑ y : Fin R, p y * helmertBasis p k y * helmertBasis p l y) =
              ∑ y : Fin R, p y * helmertBasis p l y * helmertBasis p k y :=
            Finset.sum_congr rfl fun y _ ↦ by ring
          rw [hcomm]
          exact sum_mul_helmertBasis_of_lt hp hl0 hgt

/-- **Finite-dimensional Hilbert–Schmidt spectral decomposition of $h_Y = D_p$ (`main.tex`,
Section 5, line 545)**: for any strictly positive probability vector $p : \mathrm{Fin}\,R \to
\mathbb{R}$, there exist eigenvalues $\eta : \mathrm{Fin}\,R \to \mathbb{R}$ ($\eta_0 = 0$,
$\eta_j = -1$ for $j \ne 0$) and $p$-orthonormal eigenfunctions $\psi : \mathrm{Fin}\,R \to
\mathrm{Fin}\,R \to \mathbb{R}$ such that
$D_p(y_1, y_2) = \sum_{k : \mathrm{Fin}\,R} \eta_k \psi_k(y_1) \psi_k(y_2)$ for all $y_1, y_2$. -/
theorem catWeight_spectral_decomposition {R : ℕ} {p : Fin R → ℝ}
    (hp : ∀ j : Fin R, 0 < p j) (hsum : ∑ j : Fin R, p j = 1) :
    ∃ (η : Fin R → ℝ) (ψ : Fin R → Fin R → ℝ),
      (∀ k : Fin R, (k.val = 0 → η k = 0) ∧ (k.val ≠ 0 → η k = -1)) ∧
      (∀ k l : Fin R, ∑ y : Fin R, p y * ψ k y * ψ l y = if k = l then 1 else 0) ∧
      (∀ y₁ y₂ : Fin R, catWeight p y₁ y₂ = ∑ k : Fin R, η k * ψ k y₁ * ψ k y₂) := by
  have hR : 0 < R := by
    by_contra! h0
    have hR0 : R = 0 := Nat.eq_zero_of_le_zero h0
    subst hR0
    simp at hsum
  have : NeZero R := ⟨hR.ne'⟩
  refine ⟨helmertEigenvalue, helmertBasis p, ?_, sum_mul_helmertBasis_eq_ite hp hsum, ?_⟩
  · intro k
    exact ⟨fun hk ↦ by simp [helmertEigenvalue_def, hk],
      fun hk ↦ by simp [helmertEigenvalue_def, hk]⟩
  · let U : Matrix (Fin R) (Fin R) ℝ := Matrix.of fun k y ↦ √(p y) * helmertBasis p k y
    have hU_mul : U * Uᵀ = 1 := by
      ext k l
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      have hterm (y : Fin R) :
          √(p y) * helmertBasis p k y * (√(p y) * helmertBasis p l y) =
            p y * helmertBasis p k y * helmertBasis p l y := by
        calc
          √(p y) * helmertBasis p k y * (√(p y) * helmertBasis p l y)
              = (√(p y) * √(p y)) * helmertBasis p k y * helmertBasis p l y := by ring
          _ = p y * helmertBasis p k y * helmertBasis p l y := by
              rw [Real.mul_self_sqrt (hp y).le]
      simp_rw [hterm]
      exact sum_mul_helmertBasis_eq_ite hp hsum k l
    have hUt_mul : Uᵀ * U = 1 := mul_eq_one_comm.mp hU_mul
    intro y₁ y₂
    have hentry := congrFun (congrFun hUt_mul y₁) y₂
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      at hentry
    have hfac :
        (∑ k : Fin R, √(p y₁) * helmertBasis p k y₁ * (√(p y₂) * helmertBasis p k y₂)) =
          (√(p y₁) * √(p y₂)) * ∑ k : Fin R, helmertBasis p k y₁ * helmertBasis p k y₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac] at hentry
    have hs1 : 0 < √(p y₁) := Real.sqrt_pos.mpr (hp y₁)
    have hs2 : 0 < √(p y₂) := Real.sqrt_pos.mpr (hp y₂)
    have hs12 : √(p y₁) * √(p y₂) ≠ 0 := (mul_pos hs1 hs2).ne'
    have hcomp :
        ∑ k : Fin R, helmertBasis p k y₁ * helmertBasis p k y₂ =
          if y₁ = y₂ then (p y₁)⁻¹ else 0 := by
      by_cases hy : y₁ = y₂
      · subst hy
        simp only [ite_true] at hentry ⊢
        rw [Real.mul_self_sqrt (hp y₁).le] at hentry
        exact eq_inv_of_mul_eq_one_right hentry
      · simp only [hy, ite_false] at hentry ⊢
        exact (mul_eq_zero.mp hentry).resolve_left hs12
    have hsplit_eig :
        ∑ k : Fin R, helmertEigenvalue k * helmertBasis p k y₁ * helmertBasis p k y₂ =
          (∑ k : Fin R,
            (if k = 0 then (1 : ℝ) else 0) * helmertBasis p k y₁ * helmertBasis p k y₂) -
            ∑ k : Fin R, helmertBasis p k y₁ * helmertBasis p k y₂ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = 0
      · simp [hk, helmertEigenvalue_zero]
      · simp [hk]
    have h0_term :
        ∑ k : Fin R, (if k = 0 then (1 : ℝ) else 0) * helmertBasis p k y₁ * helmertBasis p k y₂ =
          1 := by
      have h0_eval (y : Fin R) : helmertBasis p 0 y = 1 := by simp [helmertBasis]
      have hite :
          ∀ k : Fin R,
            (if k = 0 then (1 : ℝ) else 0) * helmertBasis p k y₁ * helmertBasis p k y₂ =
              if k = 0 then helmertBasis p 0 y₁ * helmertBasis p 0 y₂ else 0 := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h0_eval, mul_one]
    rw [hsplit_eig, h0_term, hcomp, catWeight_eq_one_sub_ite]
    by_cases hy : y₁ = y₂
    · subst hy; simp
    · simp [hy, Ne.symm hy]

/-! ### 4. Exact $n$-Scaled Plug-In Discrepancy Identity under $H_0$ -/

/-- **Exact $n$-scaled plug-in discrepancy identity under $H_0$ (`main.tex`, Section 5, line 558)**:
for any probability vectors $p, \widehat{p}(z)$ with nonzero coordinates summing to $1$ and any
$U \in \mathbb{R}$ (such as $U = \mathbb{E}|X_1 - X_2|$), the linear term in $\widehat{p}_k - p_k$
cancels identically, leaving the quadratic representation
$$n \widehat{\mathrm{CM}} - n \widehat{\mathrm{CM}}^* =
  \sum_{k=1}^R \frac{\sqrt{n}(\widehat{U}_k - p_k^2 U)\,
  \sqrt{n}(\widehat{p}_k - p_k)}{p_k \widehat{p}_k}
  - U \sum_{k=1}^R \frac{\bigl(\sqrt{n}(\widehat{p}_k - p_k)\bigr)^2}{\widehat{p}_k}.$$ -/
theorem cmTestStat_sub_cmTestStatOracle_eq {n R : ℕ} (p : Fin R → ℝ)
    (z : Fin n → ℝ × Fin R) (U : ℝ)
    (hp_ne : ∀ k : Fin R, p k ≠ 0) (hpHat_ne : ∀ k : Fin R, pHat k z ≠ 0)
    (hp_sum : ∑ k : Fin R, p k = 1) (hpHat_sum : ∑ k : Fin R, pHat k z = 1) :
    cmTestStat z - cmTestStatOracle p z =
      ∑ k : Fin R,
        ((√(n : ℝ) * (uSubHat k z - p k ^ 2 * U)) *
          (√(n : ℝ) * (pHat k z - p k))) / (p k * pHat k z) -
      U * ∑ k : Fin R, (√(n : ℝ) * (pHat k z - p k)) ^ 2 / pHat k z := by
  have hn_sq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hterm (k : Fin R) :
      ((√(n : ℝ) * (uSubHat k z - p k ^ 2 * U)) *
        (√(n : ℝ) * (pHat k z - p k))) / (p k * pHat k z) -
      U * ((√(n : ℝ) * (pHat k z - p k)) ^ 2 / pHat k z) =
        (n : ℝ) * (uSubHat k z / p k - uSubHat k z / pHat k z - U * (pHat k z - p k)) := by
    have hpk := hp_ne k
    have hphk := hpHat_ne k
    have hnum1 :
        (√(n : ℝ) * (uSubHat k z - p k ^ 2 * U)) * (√(n : ℝ) * (pHat k z - p k)) =
          (n : ℝ) * ((uSubHat k z - p k ^ 2 * U) * (pHat k z - p k)) := by
      calc
        (√(n : ℝ) * (uSubHat k z - p k ^ 2 * U)) * (√(n : ℝ) * (pHat k z - p k))
            = (√(n : ℝ) ^ 2) * ((uSubHat k z - p k ^ 2 * U) * (pHat k z - p k)) := by ring
        _ = (n : ℝ) * ((uSubHat k z - p k ^ 2 * U) * (pHat k z - p k)) := by rw [hn_sq]
    have hnum2 :
        (√(n : ℝ) * (pHat k z - p k)) ^ 2 = (n : ℝ) * (pHat k z - p k) ^ 2 := by
      rw [mul_pow, hn_sq]
    rw [hnum1, hnum2]
    field_simp [hpk, hphk]
    ring
  have hsum_zero : ∑ k : Fin R, (pHat k z - p k) = 0 := by
    rw [Finset.sum_sub_distrib, hpHat_sum, hp_sum, sub_self]
  rw [cmTestStat_def, cmTestStatOracle_def, cmHat_def, cmHatOracle_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero]
  ring

end Papers.arxiv_2610_34932
