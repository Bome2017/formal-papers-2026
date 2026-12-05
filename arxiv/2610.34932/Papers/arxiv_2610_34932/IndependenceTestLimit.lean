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

public import Papers.arxiv_2610_34932.Consistency
public import Papers.arxiv_2610_34932.IndependenceTest
public import PaperLib.Statistics.Asymptotic.DegenerateUStatistic

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Oracle Null Limit Distributions for Univariate and Multivariate Independence Testing

Formalizes Theorem 3 and the Section 5 multivariate oracle test extension of Suresh, Kattumannil,
and Ghosh (`arXiv:2610.34932v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `tendstoInDistribution_mul_orderedUStatistic_catWeight_prod`: general product-kernel degenerate
  $U$-statistic limit theorem for $n U_n(h_X \otimes D_p)$ under $H_0 : X \perp Y$.
- `tendstoInDistribution_cmTestStatOracle`: **Theorem 3 (`main.tex`, lines 548–550)**: under
  $H_0 : X \perp Y$, $X \in L^2(\mu)$, and $p_k > 0$,
  $n \widehat{\mathrm{CM}}^* \xrightarrow{d}
  \sum_{m=0}^\infty \sum_{k=0}^{R-1} \lambda_m \eta_k (Z_{mk}^2 - 1)$.
- `l1DistKernel`, `cmMultivariateKernelOracle`, `uMultivariateHat`, `uMultivariateSubHat`,
  `pMultivariateHat`, `cmMultivariateHatOracle`, `cmMultivariateHat`,
  `cmMultivariateTestStatOracle`, `cmMultivariateTestStat`: multivariate independence test
  statistics (`main.tex`, lines 563–565).
- `uStatProj1_cmMultivariateKernelOracle_eq_zero_of_indepFun` and
  `tendstoInDistribution_cmMultivariateTestStatOracle`: order-1 degeneracy and weighted chi-square
  limit theorem for the multivariate oracle test statistic
  $n \widehat{\mathrm{CM}}_{\mathrm{mv}}^*$.
- `exists_nullSingleton_cmTestStatOracle_tendstoInDistribution` and
  `exists_nullSingleton_cmMultivariateTestStatOracle_tendstoInDistribution`: atomless continuous
  non-vacuity witnesses (`NullSingletonClass`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_34932

/-! ### 1. General Product-Kernel Degenerate CLT for `catWeight` -/

section ProductCatWeightCLT

private lemma sum_catProb_eq_one_gen {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ] :
    ∑ k : Fin R, catProb μ k = 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin R)))
      (fun k : Fin R ↦ {w : α × Fin R | w.2 = k}) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    exact hne (hw₁.symm.trans hw₂)
  have hunion :
      (⋃ k ∈ (Finset.univ : Finset (Fin R)), {w : α × Fin R | w.2 = k}) = Set.univ := by
    ext w; simp
  simp only [catProb_def]
  rw [← measureReal_biUnion_finset hdisj (fun k _ ↦ measurable_snd (measurableSet_singleton k)),
    hunion, probReal_univ]

private lemma sum_catProb_mul_catWeight_eq_zero {R : ℕ} {p : Fin R → ℝ}
    (hp : ∀ k : Fin R, 0 < p k) (hsum : ∑ k : Fin R, p k = 1) (y₂ : Fin R) :
    ∑ y₁ : Fin R, p y₁ * catWeight p y₁ y₂ = 0 := by
  have hterm (y₁ : Fin R) :
      p y₁ * catWeight p y₁ y₂ = p y₁ - (if y₁ = y₂ then 1 else 0) := by
    by_cases hy : y₁ = y₂
    · subst hy; rw [catWeight_eq_one_sub_inv, mul_sub, mul_one, mul_inv_cancel₀ (hp y₁).ne']
      simp
    · rw [catWeight_eq_one_of_ne p hy, mul_one, ite_eq_right_iff.mpr fun h ↦ absurd h hy,
        sub_zero]
  simp_rw [hterm, Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sub_self]

private lemma sum_catProb_mul_eigenfunction_eq_zero {R : ℕ} {p η : Fin R → ℝ}
    {ψ : Fin R → Fin R → ℝ}
    (hp : ∀ k : Fin R, 0 < p k) (hsum : ∑ k : Fin R, p k = 1)
    (horth : ∀ k l : Fin R, ∑ y : Fin R, p y * ψ k y * ψ l y = if k = l then 1 else 0)
    (hexp : ∀ y₁ y₂ : Fin R, catWeight p y₁ y₂ = ∑ k : Fin R, η k * ψ k y₁ * ψ k y₂)
    {l : Fin R} (hl : η l ≠ 0) :
    ∑ y : Fin R, p y * ψ l y = 0 := by
  have hzero : ∑ y₂ : Fin R, p y₂ * ψ l y₂ * (∑ y₁ : Fin R, p y₁ * catWeight p y₁ y₂) = 0 := by
    refine Finset.sum_eq_zero fun y₂ _ ↦ ?_
    rw [sum_catProb_mul_catWeight_eq_zero hp hsum y₂, mul_zero]
  have hLHS :
      ∑ y₂ : Fin R, p y₂ * ψ l y₂ * (∑ y₁ : Fin R, p y₁ * catWeight p y₁ y₂) =
        η l * ∑ y₁ : Fin R, p y₁ * ψ l y₁ := by
    calc
      ∑ y₂ : Fin R, p y₂ * ψ l y₂ * (∑ y₁ : Fin R, p y₁ * catWeight p y₁ y₂)
          = ∑ y₂ : Fin R, ∑ y₁ : Fin R, ∑ k : Fin R,
              η k * (p y₁ * ψ k y₁) * (p y₂ * ψ k y₂ * ψ l y₂) := by
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [hexp y₁ y₂, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ y₂ : Fin R, ∑ k : Fin R, ∑ y₁ : Fin R,
              η k * (p y₁ * ψ k y₁) * (p y₂ * ψ k y₂ * ψ l y₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin R, ∑ y₂ : Fin R, ∑ y₁ : Fin R,
              η k * (p y₁ * ψ k y₁) * (p y₂ * ψ k y₂ * ψ l y₂) := Finset.sum_comm
      _ = ∑ k : Fin R, η k * (∑ y₁ : Fin R, p y₁ * ψ k y₁) *
            (∑ y₂ : Fin R, p y₂ * ψ k y₂ * ψ l y₂) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k : Fin R, if k = l then η l * (∑ y₁ : Fin R, p y₁ * ψ l y₁) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [horth k l]
        split_ifs with hkl
        · subst hkl; ring
        · rw [mul_zero]
      _ = η l * ∑ y₁ : Fin R, p y₁ * ψ l y₁ := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hLHS] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hl

/-- **General degenerate product-kernel limit theorem for `catWeight`**: for any measurable space
`α`, probability measure `μ` on `α × Fin R` with independent marginals `X ⊥ Y` and strictly
positive category probabilities `p_k > 0`, and any symmetric $L^2(\mu_X^{\otimes 2})$ kernel `hX`,
the scaled $U$-statistic $n U_n(h_X \otimes D_p)$ converges in distribution to
`gaussianWeightedChiSqSum (fun q : ℕ × Fin R ↦ lam q.1 * helmertEigenvalue q.2)`. -/
theorem tendstoInDistribution_mul_orderedUStatistic_catWeight_prod
    {α : Type*} [MeasurableSpace α] {R : ℕ}
    (μ : Measure (α × Fin R)) [IsProbabilityMeasure μ]
    (hind : IndepFun Prod.fst Prod.snd μ) (hp : ∀ k : Fin R, 0 < catProb μ k)
    {hX : (Fin 2 → α) → ℝ} (hhX_sym : IsSymmetricKernel hX)
    (hhX2 : MemLp hX 2 (Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst)) :
    ∃ (lam : ℕ → ℝ),
      Summable (fun m ↦ lam m ^ 2) ∧
      (∑' m, lam m ^ 2 =
        ∫ x : Fin 2 → α, hX x ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → α × Fin R) ↦
          (n : ℝ) * orderedUStatistic (fun w : Fin 2 → α × Fin R ↦
            hX (Prod.fst ∘ w) * catWeight (catProb μ) (w 0).2 (w 1).2) z)
        atTop (gaussianWeightedChiSqSum fun q : ℕ × Fin R ↦ lam q.1 * helmertEigenvalue q.2)
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (Measure.infinitePi fun _ : ℕ × Fin R ↦ gaussianReal (0 : ℝ) 1) := by
  let μX : Measure α := μ.map Prod.fst
  let μY : Measure (Fin R) := μ.map Prod.snd
  have hμ_prod : μ = μX.prod μY := by
    have hm := (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mp hind
    simpa only [show (fun w : α × Fin R ↦ (w.1, w.2)) = id from rfl, Measure.map_id] using hm
  let hY : (Fin 2 → Fin R) → ℝ := fun y ↦ catWeight (catProb μ) (y 0) (y 1)
  have hhY_sym : IsSymmetricKernel hY := fun e y ↦ by
    have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    have hcases : (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
      rcases h2 (e 0) with ha | ha <;> rcases h2 (e 1) with hb | hb <;> simp_all
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [hY, Function.comp_apply, h0, h1]
    · simp only [hY, Function.comp_apply, h0, h1, catWeight_def, and_comm]
  have hhY2 : MemLp hY 2 (Measure.pi fun _ : Fin 2 ↦ μY) := by
    let C : ℝ := 1 + ∑ k : Fin R, (catProb μ k)⁻¹
    refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable C (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [hY, catWeight_def]
    have hbd := abs_sub (1 : ℝ)
      (∑ k : Fin R, if y 0 = k ∧ y 1 = k then (catProb μ k)⁻¹ else 0)
    refine hbd.trans ?_
    rw [abs_one]; dsimp only [C]
    refine add_le_add (le_refl (1 : ℝ))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    split_ifs
    · exact le_of_eq (abs_of_pos (inv_pos.mpr (hp k)))
    · rw [abs_zero]; exact inv_nonneg.mpr (hp k).le
  have hsum_p : ∑ k : Fin R, catProb μ k = 1 := sum_catProb_eq_one_gen μ
  obtain ⟨η, ψ, hη_spec, hψ_orth_sum, hexp⟩ := catWeight_spectral_decomposition hp hsum_p
  have hη_eq : η = helmertEigenvalue := funext fun k ↦ by
    rw [helmertEigenvalue_def]
    split_ifs with hk
    · exact (hη_spec k).1 hk
    · exact (hη_spec k).2 hk
  subst hη_eq
  have hμY_real (y : Fin R) : μY.real {y} = catProb μ y := by
    rw [catProb_def, Measure.real, Measure.real,
      Measure.map_apply measurable_snd (measurableSet_singleton y)]
    rfl
  have hint_μY (f : Fin R → ℝ) : ∫ y : Fin R, f y ∂μY = ∑ y : Fin R, catProb μ y * f y := by
    rw [integral_fintype]
    · exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul, hμY_real]
    · exact Integrable.of_finite
  have hψ_meas (k : Fin R) : Measurable (ψ k) := Measurable.of_discrete
  have hψ_mem (k : Fin R) : MemLp (ψ k) 2 μY := by
    refine MemLp.of_bound (hψ_meas k).aestronglyMeasurable (∑ y : Fin R, |ψ k y|)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun b : Fin R ↦ |ψ k b|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
  have hψ_mean (k : Fin R) (hk : helmertEigenvalue k ≠ 0) : ∫ y, ψ k y ∂μY = 0 := by
    rw [hint_μY]
    exact sum_catProb_mul_eigenfunction_eq_zero hp hsum_p hψ_orth_sum hexp hk
  have hψ_norm (k : Fin R) (_ : helmertEigenvalue k ≠ 0) : ∫ y, ψ k y ^ 2 ∂μY = 1 := by
    rw [hint_μY]
    have h0 := hψ_orth_sum k k
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
    simpa only [sq, mul_assoc] using h0
  have hψ_orth : Pairwise fun k₁ k₂ ↦ ∫ y, ψ k₁ y * ψ k₂ y ∂μY = 0 := by
    intro k₁ k₂ hne
    rw [hint_μY]
    have h0 := hψ_orth_sum k₁ k₂
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h0
    simpa only [mul_assoc] using h0
  have hη_sum : Summable fun k : Fin R ↦ helmertEigenvalue k ^ 2 := (hasSum_fintype _).summable
  have hY_exp : Tendsto (fun T : Finset (Fin R) ↦
      ∫ y : Fin 2 → Fin R, (hY y - ∑ k ∈ T, helmertEigenvalue k * ψ k (y 0) * ψ k (y 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μY)) atTop (𝓝 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.univ) fun T hT ↦ ?_
    rw [Finset.eq_univ_of_forall fun k ↦ hT (Finset.mem_univ k)]
    simp only [hY, hexp, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
  obtain ⟨lam, hlam_sum, hlam_tsum, htend⟩ :=
    tendstoInDistribution_mul_orderedUStatistic_prod_degenerate μX μY hhX_sym hhX2 hhY_sym hhY2
      helmertEigenvalue ψ hψ_meas hψ_mem hψ_mean hψ_norm hψ_orth hη_sum hY_exp
  refine ⟨lam, hlam_sum, hlam_tsum, ?_⟩
  simpa only [← hμ_prod, hY, Function.comp_apply] using htend

end ProductCatWeightCLT

/-! ### 2. Univariate Theorem 3 (`main.tex`, lines 548–550) -/

section UnivariateTheorem3

/-- **Theorem 3 (`main.tex`, Section 5, lines 548–550)**: under $H_0 : X \perp Y$ with
$X \in L^2(\mu)$ and strictly positive category probabilities $p_k > 0$, the oracle independence
test statistic $n \widehat{\mathrm{CM}}^*$ converges in distribution to the doubly-indexed
weighted centered chi-square series
$\sum_{m=0}^\infty \sum_{k=0}^{R-1} \lambda_m \eta_k (Z_{mk}^2 - 1)$
where $\lambda_m$ are the Hilbert–Schmidt eigenvalues of $|x_0 - x_1|$ under $\mu_X$ and
$\eta_k$ are the Helmert eigenvalues (`helmertEigenvalue`) of $D_p$. -/
theorem tendstoInDistribution_cmTestStatOracle {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hind : IndepFun Prod.fst Prod.snd μ)
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (hp : ∀ k : Fin R, 0 < catProb μ k) :
    ∃ (lam : ℕ → ℝ),
      Summable (fun m ↦ lam m ^ 2) ∧
      (∑' m, lam m ^ 2 =
        ∫ x : Fin 2 → ℝ, |x 0 - x 1| ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ cmTestStatOracle (catProb μ) z)
        atTop (gaussianWeightedChiSqSum fun q : ℕ × Fin R ↦ lam q.1 * helmertEigenvalue q.2)
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (Measure.infinitePi fun _ : ℕ × Fin R ↦ gaussianReal (0 : ℝ) 1) := by
  let hX : (Fin 2 → ℝ) → ℝ := fun x ↦ |x 0 - x 1|
  have hhX_sym : IsSymmetricKernel hX := fun e x ↦ by
    have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;>
      simp_all [hX, Function.comp_apply, abs_sub_comm]
  have hμX_id : MemLp (id : ℝ → ℝ) 2 (μ.map Prod.fst) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hX2
  have hhX2 : MemLp hX 2 (Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst) := by
    have h0 : MemLp (fun x : Fin 2 → ℝ ↦ x 0) 2 (Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst) :=
      hμX_id.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ.map Prod.fst) 0)
    have h1 : MemLp (fun x : Fin 2 → ℝ ↦ x 1) 2 (Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst) :=
      hμX_id.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ.map Prod.fst) 1)
    exact ((h0.sub h1).norm).ae_eq (ae_of_all _ fun x ↦ by simp [hX, Real.norm_eq_abs])
  obtain ⟨lam, hlam_sum, hlam_tsum, htend⟩ :=
    tendstoInDistribution_mul_orderedUStatistic_catWeight_prod μ hind hp hhX_sym hhX2
  refine ⟨lam, hlam_sum, hlam_tsum, ?_⟩
  have heq :
      (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦
        (n : ℝ) * orderedUStatistic (fun w : Fin 2 → ℝ × Fin R ↦
          hX (Prod.fst ∘ w) * catWeight (catProb μ) (w 0).2 (w 1).2) z) =
      fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ cmTestStatOracle (catProb μ) z := by
    ext n z
    rw [cmTestStatOracle_def, cmHatOracle_eq_orderedUStatistic]
    rfl
  rwa [← heq]

end UnivariateTheorem3

/-! ### 3. Multivariate Independence Test Extension (`main.tex`, lines 563–565) -/

section MultivariateSection5

/-- Symmetric $L_1$-distance kernel $h_{\mathbf{X}}(\mathbf{x}_0, \mathbf{x}_1) =
\|\mathbf{x}_0 - \mathbf{x}_1\|_1$ on $\mathrm{Fin}\,p \to \mathbb{R}$. -/
@[expose] noncomputable def l1DistKernel {p : ℕ} (x : Fin 2 → Fin p → ℝ) : ℝ :=
  l1Dist (x 0) (x 1)

/-- Defining formula for `l1DistKernel`. -/
lemma l1DistKernel_def {p : ℕ} (x : Fin 2 → Fin p → ℝ) :
    l1DistKernel x = l1Dist (x 0) (x 1) := rfl

/-- Multivariate oracle product kernel
$h_{\mathrm{mv}}((\mathbf{x}_0, y_0), (\mathbf{x}_1, y_1)) =
\|\mathbf{x}_0 - \mathbf{x}_1\|_1 D_{p_{\mathrm{cat}}}(y_0, y_1)$. -/
@[expose] noncomputable def cmMultivariateKernelOracle {p R : ℕ} (p_cat : Fin R → ℝ)
    (z : Fin 2 → (Fin p → ℝ) × Fin R) : ℝ :=
  l1Dist (z 0).1 (z 1).1 * catWeight p_cat (z 0).2 (z 1).2

/-- Defining formula for `cmMultivariateKernelOracle`. -/
lemma cmMultivariateKernelOracle_def {p R : ℕ} (p_cat : Fin R → ℝ)
    (z : Fin 2 → (Fin p → ℝ) × Fin R) :
    cmMultivariateKernelOracle p_cat z =
      l1Dist (z 0).1 (z 1).1 * catWeight p_cat (z 0).2 (z 1).2 := rfl

/-- Multivariate $L_1$ Gini mean difference estimator $\widehat{U}_{\mathrm{mv}}$. -/
@[expose] noncomputable def uMultivariateHat {n p R : ℕ} (z : Fin n → (Fin p → ℝ) × Fin R) : ℝ :=
  orderedUStatistic (fun w : Fin 2 → (Fin p → ℝ) × Fin R ↦ l1Dist (w 0).1 (w 1).1) z

/-- Defining formula for `uMultivariateHat`. -/
lemma uMultivariateHat_def {n p R : ℕ} (z : Fin n → (Fin p → ℝ) × Fin R) :
    uMultivariateHat z =
      orderedUStatistic (fun w : Fin 2 → (Fin p → ℝ) × Fin R ↦ l1Dist (w 0).1 (w 1).1) z := rfl

/-- Multivariate category-restricted $L_1$ estimator $\widehat{U}_{\mathrm{mv}, k}$. -/
@[expose] noncomputable def uMultivariateSubHat {n p R : ℕ} (k : Fin R)
    (z : Fin n → (Fin p → ℝ) × Fin R) : ℝ :=
  orderedUStatistic (fun w : Fin 2 → (Fin p → ℝ) × Fin R ↦
    l1Dist (w 0).1 (w 1).1 * if (w 0).2 = k ∧ (w 1).2 = k then 1 else 0) z

/-- Defining formula for `uMultivariateSubHat`. -/
lemma uMultivariateSubHat_def {n p R : ℕ} (k : Fin R)
    (z : Fin n → (Fin p → ℝ) × Fin R) :
    uMultivariateSubHat k z = orderedUStatistic (fun w : Fin 2 → (Fin p → ℝ) × Fin R ↦
      l1Dist (w 0).1 (w 1).1 * if (w 0).2 = k ∧ (w 1).2 = k then 1 else 0) z := rfl

/-- Multivariate empirical category probability $\widehat{p}_k$. -/
@[expose] noncomputable def pMultivariateHat {n p R : ℕ} (k : Fin R)
    (z : Fin n → (Fin p → ℝ) × Fin R) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if (z i).2 = k then (1 : ℝ) else 0

/-- Defining formula for `pMultivariateHat`. -/
lemma pMultivariateHat_def {n p R : ℕ} (k : Fin R)
    (z : Fin n → (Fin p → ℝ) × Fin R) :
    pMultivariateHat k z =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if (z i).2 = k then (1 : ℝ) else 0 := rfl

/-- Multivariate oracle $U$-statistic estimator $\widehat{\mathrm{CM}}_{\mathrm{mv}}^*$. -/
@[expose] noncomputable def cmMultivariateHatOracle {n p R : ℕ} (p_cat : Fin R → ℝ)
    (z : Fin n → (Fin p → ℝ) × Fin R) : ℝ :=
  uMultivariateHat z - ∑ k : Fin R, uMultivariateSubHat k z / p_cat k

/-- Defining formula for `cmMultivariateHatOracle`. -/
lemma cmMultivariateHatOracle_def {n p R : ℕ} (p_cat : Fin R → ℝ)
    (z : Fin n → (Fin p → ℝ) × Fin R) :
    cmMultivariateHatOracle p_cat z =
      uMultivariateHat z - ∑ k : Fin R, uMultivariateSubHat k z / p_cat k := rfl

/-- Multivariate plug-in $U$-statistic estimator $\widehat{\mathrm{CM}}_{\mathrm{mv}}$
(`main.tex`, Section 5, line 564). -/
@[expose] noncomputable def cmMultivariateHat {n p R : ℕ}
    (z : Fin n → (Fin p → ℝ) × Fin R) : ℝ :=
  uMultivariateHat z - ∑ k : Fin R, uMultivariateSubHat k z / pMultivariateHat k z

/-- Defining formula for `cmMultivariateHat`. -/
lemma cmMultivariateHat_def {n p R : ℕ} (z : Fin n → (Fin p → ℝ) × Fin R) :
    cmMultivariateHat z =
      uMultivariateHat z - ∑ k : Fin R, uMultivariateSubHat k z / pMultivariateHat k z := rfl

/-- Exact representation of `cmMultivariateHatOracle p_cat` as a single ordered $U$-statistic
with kernel `cmMultivariateKernelOracle p_cat`. -/
theorem cmMultivariateHatOracle_eq_orderedUStatistic {n p R : ℕ} (p_cat : Fin R → ℝ)
    (z : Fin n → (Fin p → ℝ) × Fin R) :
    cmMultivariateHatOracle p_cat z =
      orderedUStatistic (cmMultivariateKernelOracle p_cat) z := by
  classical
  rw [cmMultivariateHatOracle_def, uMultivariateHat_def, orderedUStatistic_def, smul_eq_mul]
  simp_rw [uMultivariateSubHat_def, orderedUStatistic_def, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  rw [← Finset.mul_sum, ← mul_sub]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [cmMultivariateKernelOracle_def, catWeight_def, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Multivariate plug-in estimator equals the oracle estimator evaluated at
`fun k ↦ pMultivariateHat k z` (`main.tex`, line 564). -/
theorem cmMultivariateHat_eq_orderedUStatistic {n p R : ℕ}
    (z : Fin n → (Fin p → ℝ) × Fin R) :
    cmMultivariateHat z =
      orderedUStatistic (cmMultivariateKernelOracle (fun k ↦ pMultivariateHat k z)) z := by
  rw [← cmMultivariateHatOracle_eq_orderedUStatistic, cmMultivariateHatOracle_def,
    cmMultivariateHat_def]

/-- Multivariate oracle independence test statistic $n \widehat{\mathrm{CM}}_{\mathrm{mv}}^*$. -/
@[expose] noncomputable def cmMultivariateTestStatOracle {n p R : ℕ} (p_cat : Fin R → ℝ)
    (z : Fin n → (Fin p → ℝ) × Fin R) : ℝ :=
  (n : ℝ) * cmMultivariateHatOracle p_cat z

/-- Defining formula for `cmMultivariateTestStatOracle`. -/
lemma cmMultivariateTestStatOracle_def {n p R : ℕ} (p_cat : Fin R → ℝ)
    (z : Fin n → (Fin p → ℝ) × Fin R) :
    cmMultivariateTestStatOracle p_cat z = (n : ℝ) * cmMultivariateHatOracle p_cat z := rfl

/-- Multivariate plug-in independence test statistic $n \widehat{\mathrm{CM}}_{\mathrm{mv}}$
(`main.tex`, Section 5, line 564). -/
@[expose] noncomputable def cmMultivariateTestStat {n p R : ℕ}
    (z : Fin n → (Fin p → ℝ) × Fin R) : ℝ :=
  (n : ℝ) * cmMultivariateHat z

/-- Defining formula for `cmMultivariateTestStat`. -/
lemma cmMultivariateTestStat_def {n p R : ℕ} (z : Fin n → (Fin p → ℝ) × Fin R) :
    cmMultivariateTestStat z = (n : ℝ) * cmMultivariateHat z := rfl

private lemma measurable_l1DistKernel {p : ℕ} : Measurable (@l1DistKernel p) := by
  change Measurable fun x : Fin 2 → Fin p → ℝ ↦ ∑ j : Fin p, |x 0 j - x 1 j|
  exact Finset.measurable_fun_sum Finset.univ fun j _ ↦ by fun_prop

private lemma measurable_cmMultivariateKernelOracle {p R : ℕ} (p_cat : Fin R → ℝ) :
    Measurable (@cmMultivariateKernelOracle p R p_cat) := by
  have heq : (@cmMultivariateKernelOracle p R p_cat) =
      (fun z ↦ l1Dist (z 0).1 (z 1).1) *
        (fun z ↦ catWeight p_cat (z 0).2 (z 1).2) :=
    funext fun z ↦ cmMultivariateKernelOracle_def p_cat z
  rw [heq]
  have h1 : Measurable (fun z : Fin 2 → (Fin p → ℝ) × Fin R ↦ l1Dist (z 0).1 (z 1).1) :=
    measurable_l1DistKernel.comp (measurable_pi_iff.mpr fun j ↦
      measurable_fst.comp (measurable_pi_apply j))
  have h2 : Measurable (fun z : Fin 2 → (Fin p → ℝ) × Fin R ↦
      catWeight p_cat (z 0).2 (z 1).2) :=
    (Measurable.of_discrete (f := fun q : Fin R × Fin R ↦ catWeight p_cat q.1 q.2)).comp
      ((measurable_snd.comp (measurable_pi_apply 0)).prodMk
        (measurable_snd.comp (measurable_pi_apply 1)))
  exact h1.mul h2

/-- **Order-1 degeneracy of the multivariate oracle kernel under $H_0$ (`main.tex`, lines
563–565)**: when $\mathbf{X} \perp Y$ with $\mathbf{X} \in L^1(\mu)$ and $p_k > 0$,
`uStatProj1 μ (cmMultivariateKernelOracle (catProb μ))` vanishes everywhere. -/
theorem uStatProj1_cmMultivariateKernelOracle_eq_zero_of_indepFun {p R : ℕ}
    (μ : Measure ((Fin p → ℝ) × Fin R)) [IsProbabilityMeasure μ]
    (hind : IndepFun Prod.fst Prod.snd μ)
    (hX_int : ∀ j : Fin p, Integrable (fun w : (Fin p → ℝ) × Fin R ↦ w.1 j) μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) :
    (∀ z₀ : (Fin p → ℝ) × Fin R,
      uStatProj1 μ (cmMultivariateKernelOracle (catProb μ)) z₀ = 0) ∧
      Var[uStatProj1 μ (cmMultivariateKernelOracle (catProb μ)); μ] = 0 := by
  let h : (Fin 2 → (Fin p → ℝ) × Fin R) → ℝ := cmMultivariateKernelOracle (catProb μ)
  have hh_meas : Measurable h := measurable_cmMultivariateKernelOracle (catProb μ)
  have hl1_int (x₀ : Fin p → ℝ) :
      Integrable (fun w : (Fin p → ℝ) × Fin R ↦ l1Dist x₀ w.1) μ := by
    simp_rw [l1Dist_def]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (((integrable_const (x₀ j)).sub (hX_int j)).norm).congr
        (ae_of_all _ fun w ↦ by simp [Real.norm_eq_abs])
  have hpair_zero (z₀ : (Fin p → ℝ) × Fin R) : ∫ w, h ![z₀, w] ∂μ = 0 := by
    have hsplit : (fun w : (Fin p → ℝ) × Fin R ↦ h ![z₀, w]) =
        fun w ↦ l1Dist z₀.1 w.1 * catWeight (catProb μ) z₀.2 w.2 := by
      ext w; simp [h, cmMultivariateKernelOracle_def]
    rw [hsplit]
    have hφ_meas : Measurable (fun x : Fin p → ℝ ↦ l1Dist z₀.1 x) :=
      Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (measurable_const.sub (measurable_pi_apply j)).norm
    have hψ_disc : Measurable (fun y : Fin R ↦ catWeight (catProb μ) z₀.2 y) :=
      Measurable.of_discrete
    have hind_prod := hind.comp hφ_meas hψ_disc
    have hψ_meas : Measurable (fun w : (Fin p → ℝ) × Fin R ↦ catWeight (catProb μ) z₀.2 w.2) :=
      hψ_disc.comp measurable_snd
    have hψ_int : Integrable (fun w : (Fin p → ℝ) × Fin R ↦
        catWeight (catProb μ) z₀.2 w.2) μ := by
      let C : ℝ := 1 + ∑ k : Fin R, (catProb μ k)⁻¹
      refine Integrable.of_bound hψ_meas.aestronglyMeasurable C (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, catWeight_def]
      have hbd := abs_sub (1 : ℝ)
        (∑ k : Fin R, if z₀.2 = k ∧ w.2 = k then (catProb μ k)⁻¹ else 0)
      refine hbd.trans ?_
      rw [abs_one]; dsimp only [C]
      refine add_le_add (le_refl (1 : ℝ))
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      split_ifs
      · exact le_of_eq (abs_of_pos (inv_pos.mpr (hp k)))
      · rw [abs_zero]; exact inv_nonneg.mpr (hp k).le
    have hcat_zero : ∫ w : (Fin p → ℝ) × Fin R, catWeight (catProb μ) z₀.2 w.2 ∂μ = 0 := by
      have hμ_prod : μ = (μ.map Prod.fst).prod (μ.map Prod.snd) := by
        have h' := (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable).mp hind
        simpa only [show (fun w : (Fin p → ℝ) × Fin R ↦ (w.1, w.2)) = id from rfl,
          Measure.map_id] using h'
      have hint_snd : ∫ w : (Fin p → ℝ) × Fin R, catWeight (catProb μ) z₀.2 w.2 ∂μ =
          ∫ y : Fin R, catWeight (catProb μ) z₀.2 y ∂(μ.map Prod.snd) := by
        nth_rw 1 [hμ_prod]
        exact (integral_fun_snd (f := fun y ↦ catWeight (catProb μ) z₀.2 y)).trans (by
          simp [probReal_univ])
      rw [hint_snd, integral_fintype]
      · have hreal (y : Fin R) : (μ.map Prod.snd).real {y} = catProb μ y := by
          rw [catProb_def, Measure.real, Measure.real,
            Measure.map_apply measurable_snd (measurableSet_singleton y)]
          rfl
        simp_rw [smul_eq_mul, hreal]
        have hsym : ∀ y₁ y₂ : Fin R, catWeight (catProb μ) y₁ y₂ = catWeight (catProb μ) y₂ y₁ :=
          fun y₁ y₂ ↦ by simp only [catWeight_def, and_comm]
        simp_rw [hsym z₀.2]
        exact sum_catProb_mul_catWeight_eq_zero hp (sum_catProb_eq_one_gen μ) z₀.2
      · exact Integrable.of_finite
    change ∫ w : (Fin p → ℝ) × Fin R,
        ((fun x : Fin p → ℝ ↦ l1Dist z₀.1 x) ∘ Prod.fst) w *
          ((fun y : Fin R ↦ catWeight (catProb μ) z₀.2 y) ∘ Prod.snd) w ∂μ = 0
    have hcat_zero' :
        ∫ w : (Fin p → ℝ) × Fin R,
          ((fun y : Fin R ↦ catWeight (catProb μ) z₀.2 y) ∘ Prod.snd) w ∂μ = 0 := hcat_zero
    rw [hind_prod.integral_fun_mul_eq_mul_integral
      (hl1_int z₀.1).aestronglyMeasurable hψ_int.aestronglyMeasurable, hcat_zero', mul_zero]
  have hcond (z₀ : (Fin p → ℝ) × Fin R) :
      ∫ u : Fin 1 → (Fin p → ℝ) × Fin R, h (Fin.cons z₀ u) ∂(Measure.pi fun _ : Fin 1 ↦ μ) = 0 := by
    have hmp := (measurePreserving_piUnique (fun _ : Fin 1 ↦ μ)).symm
    have hmeas : Measurable (fun u : Fin 1 → (Fin p → ℝ) × Fin R ↦ h (Fin.cons z₀ u)) :=
      hh_meas.comp (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j <;> [exact measurable_const; exact measurable_pi_apply 0])
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
    have hcons :
        (fun w : (Fin p → ℝ) × Fin R ↦
          h (Fin.cons z₀ ((MeasurableEquiv.piUnique fun _ ↦ (Fin p → ℝ) × Fin R).symm w))) =
        fun w ↦ h ![z₀, w] := funext fun w ↦ congrArg h (funext fun j ↦ by fin_cases j <;> rfl)
    rw [hcons]
    exact hpair_zero z₀
  have hmean : uStatMean μ h = 0 := by
    rw [uStatMean_def]
    have hmp0 := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ) 0).symm
    have hprod_eq : (∫ y : Fin 2 → (Fin p → ℝ) × Fin R, h y ∂(Measure.pi fun _ : Fin 2 ↦ μ)) =
        ∫ q : ((Fin p → ℝ) × Fin R) × (Fin 1 → (Fin p → ℝ) × Fin R), h (Fin.cons q.1 q.2)
          ∂(μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) := by
      rw [← hmp0.map_eq, integral_map hmp0.measurable.aemeasurable hh_meas.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); congr 1
    rw [hprod_eq]
    have hint_prod : Integrable (fun q : ((Fin p → ℝ) × Fin R) × (Fin 1 → (Fin p → ℝ) × Fin R) ↦
        h (Fin.cons q.1 q.2)) (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) := by
      let C : ℝ := ∑ y₁ : Fin R, ∑ y₂ : Fin R, |catWeight (catProb μ) y₁ y₂|
      have hw_le (y₁ y₂ : Fin R) : |catWeight (catProb μ) y₁ y₂| ≤ C :=
        (Finset.single_le_sum (f := fun b : Fin R ↦ |catWeight (catProb μ) y₁ b|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y₂)).trans
          (Finset.single_le_sum (f := fun a : Fin R ↦ ∑ b : Fin R, |catWeight (catProb μ) a b|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y₁))
      have hint_norm (j : Fin p) :
          Integrable (fun w : (Fin p → ℝ) × Fin R ↦ |w.1 j|) μ := (hX_int j).norm
      have hdom : Integrable (fun q : ((Fin p → ℝ) × Fin R) × (Fin 1 → (Fin p → ℝ) × Fin R) ↦
          C * ∑ j : Fin p, (|q.1.1 j| + |(q.2 0).1 j|))
          (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) := by
        refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul C
        exact (measurePreserving_fst.integrable_comp_of_integrable (hint_norm j)).add
          (((measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).comp
            measurePreserving_snd).integrable_comp_of_integrable (hint_norm j))
      refine hdom.mono' (hh_meas.comp (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j <;> [exact measurable_fst; exact (measurable_pi_apply 0).comp measurable_snd])
        |>.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      simp only [h, cmMultivariateKernelOracle_def, Fin.cons_zero, Fin.cons_one, abs_mul,
        mul_comm C]
      refine mul_le_mul ?_ (hw_le _ _) (abs_nonneg _) (by positivity)
      rw [l1Dist_def, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact Finset.sum_le_sum fun j _ ↦ abs_sub _ _
    rw [integral_prod _ hint_prod]
    simp_rw [hcond, integral_zero]
  have hproj : ∀ z₀, uStatProj1 μ h z₀ = 0 := fun z₀ ↦ by
    rw [uStatProj1_eq_integral_finCons, hcond z₀, hmean, sub_self]
  exact ⟨hproj, (variance_congr (ae_of_all _ hproj)).trans (variance_zero μ)⟩

/-- **Multivariate Section 5 Theorem 3 (`main.tex`, lines 563–565)**: under $H_0 : \mathbf{X}
\perp Y$ with $\mathbf{X}_j \in L^2(\mu)$ for all $j \in \mathrm{Fin}\,p$ and $p_k > 0$ for all
$k \in \mathrm{Fin}\,R$, the multivariate oracle test statistic
$n \widehat{\mathrm{CM}}_{\mathrm{mv}}^*$ converges in distribution to a weighted centered
chi-square series `gaussianWeightedChiSqSum (fun q ↦ lam q.1 * helmertEigenvalue q.2)`. -/
theorem tendstoInDistribution_cmMultivariateTestStatOracle {p R : ℕ}
    (μ : Measure ((Fin p → ℝ) × Fin R)) [IsProbabilityMeasure μ]
    (hind : IndepFun Prod.fst Prod.snd μ)
    (hX2 : ∀ j : Fin p, MemLp (fun w : (Fin p → ℝ) × Fin R ↦ w.1 j) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) :
    ∃ (lam : ℕ → ℝ),
      Summable (fun m ↦ lam m ^ 2) ∧
      (∑' m, lam m ^ 2 =
        ∫ x : Fin 2 → Fin p → ℝ, (l1Dist (x 0) (x 1)) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → (Fin p → ℝ) × Fin R) ↦
          cmMultivariateTestStatOracle (catProb μ) z)
        atTop (gaussianWeightedChiSqSum fun q : ℕ × Fin R ↦ lam q.1 * helmertEigenvalue q.2)
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (Measure.infinitePi fun _ : ℕ × Fin R ↦ gaussianReal (0 : ℝ) 1) := by
  have hhX_sym : IsSymmetricKernel (@l1DistKernel p) := fun e x ↦ by
    have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · simp [l1DistKernel_def, Function.comp_apply, h0, h1]
    · simp [l1DistKernel_def, Function.comp_apply, h0, h1, l1Dist_def, abs_sub_comm]
    · exact absurd (h0.trans h1.symm) hne
  have hμX_coord (j : Fin p) : MemLp (fun x : Fin p → ℝ ↦ x j) 2 (μ.map Prod.fst) :=
    (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable
      measurable_fst.aemeasurable).mpr (hX2 j)
  have hhX2 : MemLp (@l1DistKernel p) 2 (Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst) := by
    change MemLp (fun x : Fin 2 → Fin p → ℝ ↦ ∑ j : Fin p, |x 0 j - x 1 j|) 2 _
    refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
    have h0 := (hμX_coord j).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ.map Prod.fst) 0)
    have h1 := (hμX_coord j).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ.map Prod.fst) 1)
    exact ((h0.sub h1).norm).ae_eq (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
  obtain ⟨lam, hlam_sum, hlam_tsum, htend⟩ :=
    tendstoInDistribution_mul_orderedUStatistic_catWeight_prod μ hind hp hhX_sym hhX2
  refine ⟨lam, hlam_sum, hlam_tsum, ?_⟩
  have heq :
      (fun (n : ℕ) (z : Fin n → (Fin p → ℝ) × Fin R) ↦
        (n : ℝ) * orderedUStatistic (fun w : Fin 2 → (Fin p → ℝ) × Fin R ↦
          l1DistKernel (Prod.fst ∘ w) * catWeight (catProb μ) (w 0).2 (w 1).2) z) =
      fun (n : ℕ) (z : Fin n → (Fin p → ℝ) × Fin R) ↦
        cmMultivariateTestStatOracle (catProb μ) z := by
    ext n z
    rw [cmMultivariateTestStatOracle_def, cmMultivariateHatOracle_eq_orderedUStatistic]
    rfl
  rwa [← heq]

end MultivariateSection5

/-! ### 4. Atomless Continuous Non-Vacuity Witnesses -/

section NonVacuity

private lemma integral_finTwo_sub_sq_uniformMeasure_zero_one :
    ∫ x : Fin 2 → ℝ, (x 0 - x 1) ^ 2
      ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1) = 1 / 6 := by
  let u0 : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hu0 : IsProbabilityMeasure u0 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hu0_mem : MemLp (id : ℝ → ℝ) 2 u0 := MemLp.of_bound aestronglyMeasurable_id 1 (by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)]
      with x hx
    rw [id, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩)
  have hmp2 := (measurePreserving_finTwoArrow u0).symm
  rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable (by fun_prop)]
  change ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(u0.prod u0) = 1 / 6
  have hcongr : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) =ᵐ[u0.prod u0]
      fun p ↦ p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2 := ae_of_all _ fun p ↦ by ring
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (u0.prod u0) :=
    measurePreserving_fst.integrable_comp_of_integrable
      ((hu0_mem.integrable_sq).congr (ae_of_all _ fun _ ↦ rfl))
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (u0.prod u0) :=
    measurePreserving_snd.integrable_comp_of_integrable
      ((hu0_mem.integrable_sq).congr (ae_of_all _ fun _ ↦ rfl))
  have h12 : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (u0.prod u0) :=
    ((hu0_mem.integrable one_le_two).mul_prod (hu0_mem.integrable one_le_two)).const_mul 2
  have hsub : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2)) (u0.prod u0) :=
    h1.sub h12
  have hsq_u : ∫ x : ℝ, x ^ 2 ∂u0 = 1 / 3 := by
    have hv := variance_eq_sub hu0_mem
    rw [TauCeti.Probability.variance_id_uniformMeasure zero_lt_one,
      show (∫ x, (id : ℝ → ℝ) x ∂u0) = 1 / 2 by
        simpa using TauCeti.Probability.integral_id_uniformMeasure (a := (0 : ℝ)) (b := 1)
          zero_lt_one] at hv
    simp only [id, Pi.pow_apply] at hv
    linarith
  rw [integral_congr_ae hcongr, integral_add hsub h2, integral_sub h1 h12,
    integral_const_mul, integral_fun_fst (f := fun x : ℝ ↦ x ^ 2),
    integral_fun_snd (f := fun x : ℝ ↦ x ^ 2),
    integral_prod_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x), probReal_univ, one_smul,
    TauCeti.Probability.integral_id_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one, hsq_u]
  norm_num

/-- **Non-vacuity of Theorem 3 (`main.tex`, lines 548–550)**: on the atomless continuous product
law `uniformMeasure 0 1 × ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 1)`, `X` has continuous
marginal (`NullSingletonClass`), $X \perp Y$, $X \in L^2(\mu)$, $p_k = 1/2 > 0$, and Theorem 3
holds with $\sum_m \lambda_m^2 = 1/6 > 0$. -/
theorem exists_nullSingleton_cmTestStatOracle_tendstoInDistribution :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      IndepFun Prod.fst Prod.snd μ ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      ∀ [IsProbabilityMeasure μ],
        ∃ (lam : ℕ → ℝ),
          Summable (fun m ↦ lam m ^ 2) ∧
          0 < ∑' m, lam m ^ 2 ∧
          TendstoInDistribution
            (fun (n : ℕ) (z : Fin n → ℝ × Fin 2) ↦ cmTestStatOracle (catProb μ) z)
            atTop
            (gaussianWeightedChiSqSum fun q : ℕ × Fin 2 ↦ lam q.1 * helmertEigenvalue q.2)
            (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
            (Measure.infinitePi fun _ : ℕ × Fin 2 ↦ gaussianReal (0 : ℝ) 1) := by
  let μX : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let μY : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1
  have hμX : IsProbabilityMeasure μX :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hμY : IsProbabilityMeasure μY := ⟨by simp [μY, ENNReal.inv_two_add_inv_two]⟩
  let μ : Measure (ℝ × Fin 2) := μX.prod μY
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hmap_fst : μ.map Prod.fst = μX := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_snd : μ.map Prod.snd = μY := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hnull : NullSingletonClass (μ.map Prod.fst) := by
    rw [hmap_fst]
    exact ⟨fun x ↦ by
      rw [TauCeti.Probability.uniformMeasure_apply,
        measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]⟩
  have hind : IndepFun Prod.fst Prod.snd μ := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    rw [hmap_fst, hmap_snd]
    exact Measure.map_id
  have hX2_base : MemLp (id : ℝ → ℝ) 2 μX := MemLp.of_bound aestronglyMeasurable_id 1 (by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)]
      with x hx
    rw [id, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩)
  have hX2 : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ :=
    hX2_base.comp_measurePreserving (measurePreserving_fst (μ := μX) (ν := μY))
  have hp (k : Fin 2) : 0 < catProb μ k := by
    rw [catProb_def, Measure.real,
      show {w : ℝ × Fin 2 | w.2 = k} = univ ×ˢ {k} by ext w; simp, Measure.prod_prod,
      measure_univ, one_mul]
    fin_cases k <;> simp [μY]
  refine ⟨μ, hμ, hnull, hind, hX2, hp, fun {hinst} ↦ ?_⟩
  obtain ⟨lam, hlam_sum, hlam_tsum, htend⟩ :=
    tendstoInDistribution_cmTestStatOracle μ hind hX2 hp
  have hpos : 0 < ∑' m, lam m ^ 2 := by
    rw [hlam_tsum, hmap_fst]
    simp_rw [sq_abs]
    rw [integral_finTwo_sub_sq_uniformMeasure_zero_one]
    norm_num
  exact ⟨lam, hlam_sum, hpos, htend⟩

/-- **Non-vacuity of the multivariate Section 5 Theorem 3 (`main.tex`, lines 563–565)**: on
`(uniformMeasure 0 1)^{⊗ 2} × uniformFin2`, every coordinate marginal has `NullSingletonClass`,
$\mathbf{X} \perp Y$, $\mathbf{X}_j \in L^2(\mu)$, $p_k > 0$, and the multivariate oracle limit
theorem holds with $\sum_m \lambda_m^2 > 0$. -/
theorem exists_nullSingleton_cmMultivariateTestStatOracle_tendstoInDistribution :
    ∃ (μ : Measure ((Fin 2 → ℝ) × Fin 2)),
      IsProbabilityMeasure μ ∧
      (∀ j : Fin 2, NullSingletonClass ((μ.map Prod.fst).map fun x ↦ x j)) ∧
      IndepFun Prod.fst Prod.snd μ ∧
      (∀ j : Fin 2, MemLp (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) 2 μ) ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      ∀ [IsProbabilityMeasure μ],
        ∃ (lam : ℕ → ℝ),
          Summable (fun m ↦ lam m ^ 2) ∧
          0 < ∑' m, lam m ^ 2 ∧
          TendstoInDistribution
            (fun (n : ℕ) (z : Fin n → (Fin 2 → ℝ) × Fin 2) ↦
              cmMultivariateTestStatOracle (catProb μ) z)
            atTop
            (gaussianWeightedChiSqSum fun q : ℕ × Fin 2 ↦ lam q.1 * helmertEigenvalue q.2)
            (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
            (Measure.infinitePi fun _ : ℕ × Fin 2 ↦ gaussianReal (0 : ℝ) 1) := by
  let u0 : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hu0 : IsProbabilityMeasure u0 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let μX : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ u0
  let μY : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1
  have hμY : IsProbabilityMeasure μY := ⟨by simp [μY, ENNReal.inv_two_add_inv_two]⟩
  let μ : Measure ((Fin 2 → ℝ) × Fin 2) := μX.prod μY
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hmap_fst : μ.map Prod.fst = μX := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_snd : μ.map Prod.snd = μY := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hnull (j : Fin 2) : NullSingletonClass ((μ.map Prod.fst).map fun x ↦ x j) := by
    have hev : (μ.map Prod.fst).map (fun x : Fin 2 → ℝ ↦ x j) = u0 := by
      rw [hmap_fst]
      exact (measurePreserving_eval (fun _ : Fin 2 ↦ u0) j).map_eq
    rw [hev]
    exact ⟨fun x ↦ by
      rw [TauCeti.Probability.uniformMeasure_apply,
        measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]⟩
  have hind : IndepFun Prod.fst Prod.snd μ := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    rw [hmap_fst, hmap_snd]
    exact Measure.map_id
  have hu0_mem : MemLp (id : ℝ → ℝ) 2 u0 := MemLp.of_bound aestronglyMeasurable_id 1 (by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)]
      with x hx
    rw [id, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩)
  have hX2 (j : Fin 2) : MemLp (fun w : (Fin 2 → ℝ) × Fin 2 ↦ w.1 j) 2 μ :=
    hu0_mem.comp_measurePreserving
      ((measurePreserving_eval (fun _ : Fin 2 ↦ u0) j).comp measurePreserving_fst)
  have hp (k : Fin 2) : 0 < catProb μ k := by
    rw [catProb_def, Measure.real,
      show {w : (Fin 2 → ℝ) × Fin 2 | w.2 = k} = univ ×ˢ {k} by ext w; simp, Measure.prod_prod,
      measure_univ, one_mul]
    fin_cases k <;> simp [μY]
  refine ⟨μ, hμ, hnull, hind, hX2, hp, fun {hinst} ↦ ?_⟩
  obtain ⟨lam, hlam_sum, hlam_tsum, htend⟩ :=
    tendstoInDistribution_cmMultivariateTestStatOracle μ hind hX2 hp
  have hpos : 0 < ∑' m, lam m ^ 2 := by
    rw [hlam_tsum, hmap_fst]
    have h0_mem : MemLp (fun x : Fin 2 → (Fin 2 → ℝ) ↦ |x 0 0 - x 1 0|) 2
        (Measure.pi fun _ : Fin 2 ↦ μX) := by
      have ha :=
        (hu0_mem.comp_measurePreserving (measurePreserving_eval _ 0)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin 2 ↦ μX) 0)
      have hb :=
        (hu0_mem.comp_measurePreserving (measurePreserving_eval _ 0)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin 2 ↦ μX) 1)
      exact ((ha.sub hb).norm).ae_eq (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
    have h1_mem : MemLp (fun x : Fin 2 → (Fin 2 → ℝ) ↦ l1Dist (x 0) (x 1)) 2
        (Measure.pi fun _ : Fin 2 ↦ μX) := by
      simp_rw [l1Dist_def]
      exact memLp_finsetSum Finset.univ fun j _ ↦ by
        have ha :=
          (hu0_mem.comp_measurePreserving (measurePreserving_eval _ j)).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin 2 ↦ μX) 0)
        have hb :=
          (hu0_mem.comp_measurePreserving (measurePreserving_eval _ j)).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin 2 ↦ μX) 1)
        exact ((ha.sub hb).norm).ae_eq (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])
    have h0_int_sq : Integrable (fun x : Fin 2 → (Fin 2 → ℝ) ↦ (x 0 0 - x 1 0) ^ 2)
        (Measure.pi fun _ : Fin 2 ↦ μX) :=
      (h0_mem.integrable_sq).congr (ae_of_all _ fun x ↦ by simp [sq_abs])
    have hle : ∫ x : Fin 2 → (Fin 2 → ℝ), (x 0 0 - x 1 0) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μX) ≤
        ∫ x : Fin 2 → (Fin 2 → ℝ), (l1Dist (x 0) (x 1)) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ μX) := by
      refine integral_mono h0_int_sq h1_mem.integrable_sq fun x ↦ ?_
      rw [← sq_abs (x 0 0 - x 1 0)]
      gcongr
      rw [l1Dist_def, Fin.sum_univ_two]
      linarith [abs_nonneg (x 0 1 - x 1 1)]
    have hev0 : ∫ x : Fin 2 → (Fin 2 → ℝ), (x 0 0 - x 1 0) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μX) = 1 / 6 := by
      let φ : (Fin 2 → Fin 2 → ℝ) → Fin 2 → ℝ := fun x i ↦ x i 0
      have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply 0).comp (measurable_pi_apply i)
      have hφ_mp : MeasurePreserving φ
          (Measure.pi fun _ : Fin 2 ↦ μX) (Measure.pi fun _ : Fin 2 ↦ u0) := by
        refine ⟨hφ_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
        rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hs),
          show φ ⁻¹' (Set.univ.pi s) =
            Set.univ.pi (fun i : Fin 2 ↦ {v : Fin 2 → ℝ | v 0 ∈ s i}) by
              ext x; simp [φ],
          Measure.pi_pi]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hpre : μX {v : Fin 2 → ℝ | v 0 ∈ s i} = u0 (s i) := by
          rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ u0) 0).map_eq,
            Measure.map_apply (measurable_pi_apply 0) (hs i)]
          rfl
        exact hpre
      have h_eq :
          (∫ x : Fin 2 → Fin 2 → ℝ, (x 0 0 - x 1 0) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μX)) =
            ∫ y : Fin 2 → ℝ, (y 0 - y 1) ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ u0) := by
        rw [← hφ_mp.map_eq, integral_map hφ_meas.aemeasurable (by fun_prop)]
      rw [h_eq]
      exact integral_finTwo_sub_sq_uniformMeasure_zero_one
    linarith
  exact ⟨lam, hlam_sum, hpos, htend⟩

end NonVacuity

end Papers.arxiv_2610_34932
