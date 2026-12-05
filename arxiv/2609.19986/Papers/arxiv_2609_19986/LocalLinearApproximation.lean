module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makito Oku, "Revisiting the Brunner-Munzel
   test from the viewpoint of local linear approximation", arXiv:2609.19986 (2026),
   https://arxiv.org/abs/2609.19986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.Jackknife

/-!
# One-Sample and Two-Sample Local Linear Approximation of Variance

Formalizes Section 4 ("Local linear approximation") of Makito Oku, *Revisiting the Brunner-Munzel
test from the viewpoint of local linear approximation* (`arXiv:2609.19986`), establishing the
one-sample and two-sample local linear approximation (LLA) variance functionals, exact global
variance recovery for additive statistics under independent product laws, sample-mean and
two-sample mean-difference specializations, comparison with the Efron–Stein inequality together
with a concrete non-additive Rademacher product witness separating point-evaluated LLA from both
the true variance and its Efron–Stein expectation, and unbiasedness of Bessel's sample variance and
Welch's two-sample difference-in-means variance estimator.

## Main declarations

- `Papers.arxiv_2609_19986.localLinearVar₁`, `Papers.arxiv_2609_19986.localLinearVar₁_def`,
  `Papers.arxiv_2609_19986.localLinearVar₁_nonneg`: one-sample LLA variance functional
  $\sum_i \mathrm{Var}_{Y \sim \mu_i}(T(x[i \mapsto Y]))$ and basic properties.
- `Papers.arxiv_2609_19986.variance_update_eq_of_additive`,
  `Papers.arxiv_2609_19986.variance_pi_eq_sum_of_additive`,
  `Papers.arxiv_2609_19986.variance_pi_eq_localLinearVar₁_of_additive`: exactness of one-sample
  LLA at every observation $x$ for additive statistics $T(z) = c + \sum_i g_i(z_i)$ under
  `Measure.pi μ`.
- `Papers.arxiv_2609_19986.variance_update_sampleMean_eq`,
  `Papers.arxiv_2609_19986.localLinearVar₁_sampleMean_eq`,
  `Papers.arxiv_2609_19986.localLinearVar₁_sampleMean_iid_eq`,
  `Papers.arxiv_2609_19986.variance_pi_sampleMean_iid_eq`: sample-mean coordinate variance
  $\mathrm{Var}(X_i) / n^2$ and i.i.d. global variance $\sigma^2 / n$.
- `Papers.arxiv_2609_19986.integrable_localLinearVar₁`,
  `Papers.arxiv_2609_19986.variance_pi_le_integral_localLinearVar₁`,
  `Papers.arxiv_2609_19986.localLinearVar₁_rademacherPairProd`,
  `Papers.arxiv_2609_19986.localLinearVar₁_rademacherPairProd_zero_lt_variance`: Efron–Stein upper
  bound $\mathrm{Var}(T) \le \mathbb{E}[\mathrm{localLinearVar}_1(\mu, T, X)]$ and concrete
  Rademacher pair-product witness showing that observation-evaluated LLA is neither an upper bound
  nor equal to the true variance or Efron–Stein expectation on non-additive statistics.
- `Papers.arxiv_2609_19986.localLinearVar₂`, `Papers.arxiv_2609_19986.localLinearVar₂_def`,
  `Papers.arxiv_2609_19986.localLinearVar₂_nonneg`,
  `Papers.arxiv_2609_19986.localLinearVar₂_eq_add_localLinearVar₁`: two-sample LLA variance
  functional.
- `Papers.arxiv_2609_19986.variance_prod_eq_sum_of_additive`,
  `Papers.arxiv_2609_19986.variance_prod_eq_localLinearVar₂_of_additive`,
  `Papers.arxiv_2609_19986.integrable_localLinearVar₂`,
  `Papers.arxiv_2609_19986.variance_prod_le_integral_localLinearVar₂`: two-sample additive
  exactness and two-sample Efron–Stein inequality on `(Measure.pi μ₁).prod (Measure.pi μ₂)` via
  measurable product-pi equivalence over `ι₁ ⊕ ι₂`.
- `Papers.arxiv_2609_19986.localLinearVar₂_meanDiff_iid_eq`,
  `Papers.arxiv_2609_19986.variance_prod_meanDiff_iid_eq`,
  `Papers.arxiv_2609_19986.besselSampleVar`, `Papers.arxiv_2609_19986.welchDiffVar`,
  `Papers.arxiv_2609_19986.integral_besselSampleVar_eq_variance`,
  `Papers.arxiv_2609_19986.integral_welchDiffVar_eq`: exact LLA and true variance
  $\sigma_x^2 / n + \sigma_y^2 / m$ for $\bar Y - \bar X$, Bessel sample variance, Welch's
  variance estimator, and their finite-sample unbiasedness.

## Source correspondence

- `arXiv:2609.19986`, Section 4 ("Local linear approximation"):
  - One-sample additive model and :
    `localLinearVar₁`, `variance_update_eq_of_additive`, `variance_pi_eq_sum_of_additive`,
    `localLinearVar₁_eq_sum_of_additive`, `variance_pi_eq_localLinearVar₁_of_additive`.
  - Sample-mean specialization $\bar X = n^{-1} \sum_{i=1}^n X_i$:
    `variance_update_sampleMean_eq`, `localLinearVar₁_sampleMean_eq`,
    `localLinearVar₁_sampleMean_iid_eq`, `variance_pi_sampleMean_iid_eq`.
  - Comparison with the Efron–Stein inequality and non-additive witness:
    `integrable_localLinearVar₁`, `variance_pi_le_integral_localLinearVar₁`,
    `localLinearVar₁_rademacherPairProd`, `localLinearVar₁_rademacherPairProd_zero`,
    `integral_localLinearVar₁_rademacherPairProd`,
    `localLinearVar₁_rademacherPairProd_zero_lt_variance`.
  - Two-sample additive model and :
    `localLinearVar₂`, `localLinearVar₂_eq_add_localLinearVar₁`,
    `variance_prod_eq_sum_of_additive`, `variance_prod_eq_localLinearVar₂_of_additive`,
    `integrable_localLinearVar₂`, `variance_prod_le_integral_localLinearVar₂`.
  - Two-sample difference in means $\bar Y - \bar X$ and Welch's $t$-test variance estimator:
    `localLinearVar₂_meanDiff_iid_eq`, `variance_prod_meanDiff_iid_eq`, `besselSampleVar`,
    `jackknifeBiasCorrected_plugInVariance_eq_besselSampleVar`, `integrable_besselSampleVar`,
    `integral_besselSampleVar_eq_variance`, `welchDiffVar`, `integrable_welchDiffVar`,
    `integral_welchDiffVar_eq`, `integral_welchDiffVar_eq_variance_meanDiff`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2609_19986

universe u

/-! ### One-sample local linear approximation -/

section OneSampleDefs
variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- One-sample local linear approximation variance functional
$\sum_{i} \mathrm{Var}_{Y \sim \mu_i}(T(x[i \mapsto Y]))$, obtained by varying each coordinate one
by one under its law $\mu_i$ while holding all other coordinates fixed at the observation $x$. -/
noncomputable def localLinearVar₁ (μ : ∀ i, Measure (α i)) (T : (∀ i, α i) → ℝ)
    (x : ∀ i, α i) : ℝ := by
  classical
  exact ∑ i : ι, Var[fun y ↦ T (Function.update x i y); μ i]

/-- Definitional expansion of `localLinearVar₁` as the coordinatewise conditional variance sum. -/
theorem localLinearVar₁_def [DecidableEq ι] (μ : ∀ i, Measure (α i)) (T : (∀ i, α i) → ℝ)
    (x : ∀ i, α i) :
    localLinearVar₁ μ T x = ∑ i : ι, Var[fun y ↦ T (Function.update x i y); μ i] := by
  unfold localLinearVar₁
  refine sum_congr rfl fun i _ ↦ ?_
  congr 1; ext y; congr 1; ext k
  dsimp only [Function.update]; split_ifs <;> rfl

/-- The one-sample local linear approximation variance functional is always nonnegative. -/
@[simp]
theorem localLinearVar₁_nonneg (μ : ∀ i, Measure (α i)) (T : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    0 ≤ localLinearVar₁ μ T x := by
  classical
  rw [localLinearVar₁_def]
  exact sum_nonneg fun _ _ ↦ variance_nonneg _ _

/-- On an empty index type, `localLinearVar₁` vanishes. -/
@[simp, grind =] theorem localLinearVar₁_of_isEmpty [IsEmpty ι] (μ : ∀ i, Measure (α i))
    (T : (∀ i, α i) → ℝ) (x : ∀ i, α i) : localLinearVar₁ μ T x = 0 := by
  classical simp [localLinearVar₁_def]

/-- Under probability coordinate laws, `localLinearVar₁` of a constant statistic vanishes. -/
@[simp] theorem localLinearVar₁_const (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (c : ℝ) (x : ∀ i, α i) : localLinearVar₁ μ (fun _ ↦ c) x = 0 := by
  classical
  rw [localLinearVar₁_def]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [show (fun _ : α i ↦ c) = fun y ↦ (0 : α i → ℝ) y + c by ext; simp,
    variance_add_const aestronglyMeasurable_zero c, variance_zero]

/-- Scaling a statistic by `c` scales `localLinearVar₁` by `c ^ 2`. -/
@[simp] theorem localLinearVar₁_const_mul (μ : ∀ i, Measure (α i)) (c : ℝ) (T : (∀ i, α i) → ℝ)
    (x : ∀ i, α i) : localLinearVar₁ μ (fun z ↦ c * T z) x = c ^ 2 * localLinearVar₁ μ T x := by
  classical simp only [localLinearVar₁_def, variance_const_mul, ← mul_sum]

/-- Negating a statistic leaves `localLinearVar₁` invariant. -/
@[simp] theorem localLinearVar₁_neg (μ : ∀ i, Measure (α i)) (T : (∀ i, α i) → ℝ)
    (x : ∀ i, α i) : localLinearVar₁ μ (fun z ↦ -T z) x = localLinearVar₁ μ T x := by
  classical simp only [localLinearVar₁_def, variance_fun_neg]

end OneSampleDefs

section OneSampleAdditive
variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- For an additive statistic $T(z) = c + \sum_k g_k(z_k)$, freezing all coordinates except $i$ at
any observation $x$ and varying coordinate $i$ under a probability measure $\mu_i$ with
$g_i \in L^2(\mu_i)$ yields conditional variance $\mathrm{Var}_{\mu_i}(g_i)$. -/
theorem variance_update_eq_of_additive [DecidableEq ι] (μ : ∀ k, Measure (α k))
    {T : (∀ k, α k) → ℝ} {c : ℝ} {g : ∀ k, α k → ℝ}
    (hT : ∀ z, T z = c + ∑ k, g k (z k)) (i : ι) [IsProbabilityMeasure (μ i)]
    (hgi : MemLp (g i) 2 (μ i)) (x : ∀ k, α k) :
    Var[fun y ↦ T (Function.update x i y); μ i] = Var[g i; μ i] := by
  have hdecomp : (fun y ↦ T (Function.update x i y)) =
      fun y ↦ g i y + (c + ∑ k ∈ univ.erase i, g k (x k)) := by
    ext y
    rw [hT, ← add_sum_erase univ _ (mem_univ i), Function.update_self]
    have hrest : ∑ k ∈ univ.erase i, g k (Function.update x i y k) =
        ∑ k ∈ univ.erase i, g k (x k) :=
      sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [hrest]; ring
  rw [hdecomp, variance_add_const hgi.aestronglyMeasurable]

/-- For an additive statistic $T(z) = c + \sum_i g_i(z_i)$ with $g_i \in L^2(\mu_i)$ under
independent probability coordinate laws `Measure.pi μ`, the variance of $T$ equals the sum of the
coordinate variances $\sum_i \mathrm{Var}_{\mu_i}(g_i)$. -/
theorem variance_pi_eq_sum_of_additive (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {T : (∀ i, α i) → ℝ} {c : ℝ} {g : ∀ i, α i → ℝ}
    (hT : ∀ z, T z = c + ∑ i, g i (z i)) (hg : ∀ i, MemLp (g i) 2 (μ i)) :
    Var[T; Measure.pi μ] = ∑ i, Var[g i; μ i] := by
  have hsum_Lp : MemLp (∑ i : ι, fun z : ∀ k, α k ↦ g i (z i)) 2 (Measure.pi μ) :=
    memLp_finsetSum' univ fun i _ ↦ (hg i).comp_measurePreserving (measurePreserving_eval μ i)
  have hfun : T = fun z ↦ c + (∑ i : ι, fun w : ∀ k, α k ↦ g i (w i)) z := by
    ext z; rw [hT, Finset.sum_apply z univ fun i (w : ∀ k, α k) ↦ g i (w i)]
  rw [hfun, variance_const_add hsum_Lp.aestronglyMeasurable, variance_sum_pi hg]

/-- For an additive statistic $T(z) = c + \sum_i g_i(z_i)$ with $g_i \in L^2(\mu_i)$ under
`Measure.pi μ`, `localLinearVar₁ μ T x` evaluates identically to $\sum_i \mathrm{Var}_{\mu_i}(g_i)$
at every observation $x$. -/
theorem localLinearVar₁_eq_sum_of_additive (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {T : (∀ i, α i) → ℝ} {c : ℝ} {g : ∀ i, α i → ℝ}
    (hT : ∀ z, T z = c + ∑ i, g i (z i)) (hg : ∀ i, MemLp (g i) 2 (μ i)) (x : ∀ i, α i) :
    localLinearVar₁ μ T x = ∑ i, Var[g i; μ i] := by
  classical
  rw [localLinearVar₁_def]
  exact sum_congr rfl fun i _ ↦ variance_update_eq_of_additive μ hT i (hg i) x

/-- Exactness of one-sample local linear approximation for additive statistics: when
$T(z) = c + \sum_i g_i(z_i)$ with $g_i \in L^2(\mu_i)$ under independent coordinate laws
`Measure.pi μ`, the global variance `Var[T; Measure.pi μ]` coincides with `localLinearVar₁ μ T x`
for every observation $x$. -/
theorem variance_pi_eq_localLinearVar₁_of_additive (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {T : (∀ i, α i) → ℝ} {c : ℝ} {g : ∀ i, α i → ℝ}
    (hT : ∀ z, T z = c + ∑ i, g i (z i)) (hg : ∀ i, MemLp (g i) 2 (μ i)) (x : ∀ i, α i) :
    Var[T; Measure.pi μ] = localLinearVar₁ μ T x := by
  rw [variance_pi_eq_sum_of_additive μ hT hg, localLinearVar₁_eq_sum_of_additive μ hT hg x]

end OneSampleAdditive

/-! ### Sample mean specialization -/

section SampleMeanSpecialization

/-- Varying coordinate $i$ of the sample mean $\bar X(z) = n^{-1} \sum_{k=1}^n z_k$ while keeping
all other coordinates fixed at $x$ yields conditional variance $\mathrm{Var}_{\mu_i}(\mathrm{id}) /
n^2$. -/
theorem variance_update_sampleMean_eq {n : ℕ} (μ : Fin n → Measure ℝ) (i : Fin n)
    [IsProbabilityMeasure (μ i)] (hL : MemLp id 2 (μ i)) (x : Fin n → ℝ) :
    Var[fun y ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, Function.update x i y k; μ i] =
      Var[id; μ i] / (n : ℝ) ^ 2 := by
  have hadd : ∀ z : Fin n → ℝ,
      (n : ℝ)⁻¹ * ∑ k : Fin n, z k = 0 + ∑ k : Fin n, (n : ℝ)⁻¹ * z k := fun z ↦ by
    rw [zero_add, mul_sum]
  rw [variance_update_eq_of_additive μ hadd i (hL.const_mul (n : ℝ)⁻¹) x]
  change Var[fun u : ℝ ↦ (n : ℝ)⁻¹ * id u; μ i] = Var[id; μ i] / (n : ℝ) ^ 2
  rw [variance_const_mul, inv_pow, inv_mul_eq_div]

/-- For $n \ge 1$ independent real coordinates with square-integrable laws $\mu_i$, the
one-sample local linear approximation of the sample mean equals
$(\sum_i \mathrm{Var}_{\mu_i}(\mathrm{id})) / n^2$ and coincides with the exact product-measure
variance at every observation $x$. -/
theorem localLinearVar₁_sampleMean_eq {n : ℕ} (hn : 1 ≤ n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hL : ∀ i, MemLp id 2 (μ i)) (x : Fin n → ℝ) :
    localLinearVar₁ μ (fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, z i) x =
      (∑ i : Fin n, Var[id; μ i]) / (n : ℝ) ^ 2 ∧
    Var[fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, z i; Measure.pi μ] =
      localLinearVar₁ μ (fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, z i) x := by
  have hadd : ∀ z : Fin n → ℝ,
      (n : ℝ)⁻¹ * ∑ k : Fin n, z k = 0 + ∑ k : Fin n, (n : ℝ)⁻¹ * z k := fun z ↦ by
    rw [zero_add, mul_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, variance_pi_eq_localLinearVar₁_of_additive μ hadd
    (fun i ↦ (hL i).const_mul (n : ℝ)⁻¹) x⟩
  rw [localLinearVar₁_def, sum_congr rfl fun i _ ↦ variance_update_sampleMean_eq μ i (hL i) x,
    eq_div_iff (pow_ne_zero 2 hn0), sum_mul]
  exact sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (pow_ne_zero 2 hn0)

/-- Under $n \ge 1$ i.i.d. draws from a square-integrable probability law $Q$, the one-sample local
linear approximation of the sample mean at any observation $x$ equals $\mathrm{Var}_Q(\mathrm{id})
/ n$. -/
theorem localLinearVar₁_sampleMean_iid_eq {n : ℕ} (hn : 1 ≤ n) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) (x : Fin n → ℝ) :
    localLinearVar₁ (fun _ : Fin n ↦ Q) (fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, z i) x =
      Var[id; Q] / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(localLinearVar₁_sampleMean_eq hn (fun _ : Fin n ↦ Q) (fun _ ↦ hQ) x).1, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Under $n \ge 1$ i.i.d. draws from a square-integrable probability law $Q$, both the global
variance of the sample mean and its local linear approximation at any observation $x$ equal
$\mathrm{Var}_Q(\mathrm{id}) / n$. -/
theorem variance_pi_sampleMean_iid_eq {n : ℕ} (hn : 1 ≤ n) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) (x : Fin n → ℝ) :
    Var[fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, z i; Measure.pi (fun _ : Fin n ↦ Q)] =
      Var[id; Q] / (n : ℝ) ∧
    localLinearVar₁ (fun _ : Fin n ↦ Q) (fun z : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, z i) x =
      Var[id; Q] / (n : ℝ) := by
  have hlla := localLinearVar₁_sampleMean_iid_eq hn Q hQ x
  exact ⟨(localLinearVar₁_sampleMean_eq hn (fun _ : Fin n ↦ Q) (fun _ ↦ hQ) x).2.trans hlla, hlla⟩

end SampleMeanSpecialization

/-! ### Efron–Stein comparison and concrete non-additive Rademacher witness -/

section EfronSteinAndWitness

section GeneralBound
variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- For any square-integrable statistic $T \in L^2(\mathrm{Measure.pi}\,\mu)$, the one-sample local
linear approximation functional `x ↦ localLinearVar₁ μ T x` is Bochner-integrable on
`Measure.pi μ`. -/
theorem integrable_localLinearVar₁ {T : (∀ i, α i) → ℝ} (hL : MemLp T 2 (Measure.pi μ)) :
    Integrable (localLinearVar₁ μ T) (Measure.pi μ) := by
  classical
  rw [show localLinearVar₁ μ T =
    fun x ↦ ∑ i : ι, Var[fun y ↦ T (Function.update x i y); μ i] from
    funext (localLinearVar₁_def μ T)]
  exact integrable_finsetSum univ fun i _ ↦ integrable_variance_update μ hL i

/-- **Efron–Stein upper bound in local linear approximation form**: for any measurable
$T \in L^2(\mathrm{Measure.pi}\,\mu)$, the true variance of $T$ is bounded above by the expectation
of `localLinearVar₁ μ T` over random observations $X \sim \mathrm{Measure.pi}\,\mu$. -/
theorem variance_pi_le_integral_localLinearVar₁ {T : (∀ i, α i) → ℝ} (hT : Measurable T)
    (hL : MemLp T 2 (Measure.pi μ)) :
    Var[T; Measure.pi μ] ≤ ∫ x, localLinearVar₁ μ T x ∂Measure.pi μ := by
  classical
  simp_rw [localLinearVar₁_def]
  rw [integral_finsetSum univ fun i _ ↦ integrable_variance_update μ hL i]
  exact variance_pi_le_sum_integral_variance_update μ hT hL

end GeneralBound

section RademacherNonAdditive
open TauCeti.Probability

private lemma measurable_rademacherPairProd' : Measurable rademacherPairProd :=
  (measurable_pi_apply 0).mul (measurable_pi_apply 1)

private lemma memLp_rademacherPairProd' :
    MemLp rademacherPairProd 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) := by
  have hprod : MemLp (fun p : ℝ × ℝ ↦ p.1 * p.2) 2
      (rademacherMeasure.prod rademacherMeasure) := by
    have heq : (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2) = fun p ↦ p.1 ^ 2 * p.2 ^ 2 := by ext p; ring
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr (heq ▸
      (integrable_rademacherMeasure fun u : ℝ ↦ u ^ 2).mul_prod
        (integrable_rademacherMeasure fun u : ℝ ↦ u ^ 2))
  exact hprod.comp_measurePreserving (measurePreserving_piFinTwo fun _ : Fin 2 ↦ rademacherMeasure)

/-- Pointwise formula for the one-sample local linear approximation of the non-additive product
statistic `rademacherPairProd` (`w ↦ w 0 * w 1`) under the Rademacher product law:
`localLinearVar₁ (fun _ ↦ rademacherMeasure) rademacherPairProd w = w 0 ^ 2 + w 1 ^ 2`. -/
theorem localLinearVar₁_rademacherPairProd (w : Fin 2 → ℝ) :
    localLinearVar₁ (fun _ : Fin 2 ↦ rademacherMeasure) rademacherPairProd w =
      w 0 ^ 2 + w 1 ^ 2 := by
  rw [localLinearVar₁_def, Fin.sum_univ_two]
  have h0 : Var[fun y ↦ rademacherPairProd (Function.update w 0 y); rademacherMeasure] =
      w 1 ^ 2 := by
    rw [show (fun y ↦ rademacherPairProd (Function.update w 0 y)) = fun y ↦ w 1 * id y from
      funext fun _ ↦ by simp [mul_comm], variance_const_mul, variance_id_rademacherMeasure,
      mul_one]
  have h1 : Var[fun y ↦ rademacherPairProd (Function.update w 1 y); rademacherMeasure] =
      w 0 ^ 2 := by
    rw [show (fun y ↦ rademacherPairProd (Function.update w 1 y)) = fun y ↦ w 0 * id y from
      funext fun _ ↦ by simp, variance_const_mul, variance_id_rademacherMeasure, mul_one]
  rw [h0, h1, add_comm]

/-- Evaluated at the observation `w = 0`, the local linear approximation variance of
`rademacherPairProd` under `rademacherMeasure` vanishes. -/
@[simp, grind =]
theorem localLinearVar₁_rademacherPairProd_zero :
    localLinearVar₁ (fun _ : Fin 2 ↦ rademacherMeasure) rademacherPairProd 0 = 0 := by
  rw [localLinearVar₁_rademacherPairProd]; simp

private lemma integral_eval_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {f : α i → ℝ} (hf : AEStronglyMeasurable f (μ i)) :
    ∫ x : ∀ k, α k, f (x i) ∂Measure.pi μ = ∫ u, f u ∂μ i := by
  have mp := measurePreserving_eval μ i
  have hmap := integral_map mp.aemeasurable (f := f) (mp.map_eq.symm ▸ hf)
  rw [mp.map_eq] at hmap
  exact hmap.symm

/-- The Efron–Stein expected local linear approximation variance of `rademacherPairProd` under
two independent Rademacher draws equals `2`. -/
theorem integral_localLinearVar₁_rademacherPairProd :
    ∫ w, localLinearVar₁ (fun _ : Fin 2 ↦ rademacherMeasure) rademacherPairProd w
        ∂Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure) = 2 := by
  simp_rw [localLinearVar₁_rademacherPairProd]
  have hmem : MemLp id 2 rademacherMeasure :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_pow_rademacherMeasure 2)
  have hcoord : ∀ j : Fin 2,
      Integrable (fun w : Fin 2 → ℝ ↦ w j ^ 2)
        (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) ∧
      ∫ w : Fin 2 → ℝ, w j ^ 2 ∂Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure) = 1 := fun j ↦ by
    have mp := measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) j
    have hint : Integrable (fun u : ℝ ↦ u ^ 2) rademacherMeasure :=
      integrable_pow_rademacherMeasure 2
    refine ⟨(hmem.comp_measurePreserving mp).integrable_sq, ?_⟩
    rw [integral_eval_pi (fun _ : Fin 2 ↦ rademacherMeasure) j (f := fun u : ℝ ↦ u ^ 2)
      hint.aestronglyMeasurable]
    simp
  rw [integral_add (hcoord 0).1 (hcoord 1).1, (hcoord 0).2, (hcoord 1).2]
  norm_num

/-- Concrete non-additive witness separating observation-evaluated local linear approximation from
both the true variance and the Efron–Stein expectation: for `rademacherPairProd` on `Fin 2 → ℝ`
under `rademacherMeasure`, `localLinearVar₁` at `0` is `0`, strictly below the true variance `1`,
which in turn is strictly below the Efron–Stein expectation `2` (attained at `fun _ ↦ 1`). -/
theorem localLinearVar₁_rademacherPairProd_zero_lt_variance :
    Measurable rademacherPairProd ∧
      MemLp rademacherPairProd 2 (Measure.pi fun _ : Fin 2 ↦ rademacherMeasure) ∧
      localLinearVar₁ (fun _ : Fin 2 ↦ rademacherMeasure) rademacherPairProd 0 = 0 ∧
      Var[rademacherPairProd; Measure.pi fun _ : Fin 2 ↦ rademacherMeasure] = 1 ∧
      ∫ w, localLinearVar₁ (fun _ : Fin 2 ↦ rademacherMeasure) rademacherPairProd w
        ∂Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure) = 2 ∧
      localLinearVar₁ (fun _ : Fin 2 ↦ rademacherMeasure) rademacherPairProd 0 <
        Var[rademacherPairProd; Measure.pi fun _ : Fin 2 ↦ rademacherMeasure] ∧
      Var[rademacherPairProd; Measure.pi fun _ : Fin 2 ↦ rademacherMeasure] <
        localLinearVar₁ (fun _ : Fin 2 ↦ rademacherMeasure) rademacherPairProd (fun _ ↦ 1) := by
  refine ⟨measurable_rademacherPairProd', memLp_rademacherPairProd',
    localLinearVar₁_rademacherPairProd_zero, variance_rademacherPairProd,
    integral_localLinearVar₁_rademacherPairProd, ?_, ?_⟩
  · rw [localLinearVar₁_rademacherPairProd_zero, variance_rademacherPairProd]; norm_num
  · rw [variance_rademacherPairProd, localLinearVar₁_rademacherPairProd]; norm_num

end RademacherNonAdditive
end EfronSteinAndWitness

/-! ### Two-sample local linear approximation -/

section TwoSampleDefs
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {α : ι₁ → Type*} {β : ι₂ → Type*}
  [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)]

/-- Two-sample local linear approximation variance functional
$\sum_{i} \mathrm{Var}_{X' \sim \mu_{1,i}}(T(x[i \mapsto X'], y)) +
\sum_{j} \mathrm{Var}_{Y' \sim \mu_{2,j}}(T(x, y[j \mapsto Y']))$, obtained by varying each
coordinate of the first sample and each coordinate of the second sample one by one while keeping
all remaining coordinates fixed at $(x, y)$. -/
noncomputable def localLinearVar₂ (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    (T : (∀ i, α i) → (∀ j, β j) → ℝ) (x : ∀ i, α i) (y : ∀ j, β j) : ℝ := by
  classical
  exact (∑ i : ι₁, Var[fun x' ↦ T (Function.update x i x') y; μ₁ i]) +
    ∑ j : ι₂, Var[fun y' ↦ T x (Function.update y j y'); μ₂ j]

/-- Definitional expansion of `localLinearVar₂` as the sum of first-sample and second-sample
coordinatewise conditional variances. -/
theorem localLinearVar₂_def [DecidableEq ι₁] [DecidableEq ι₂]
    (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    (T : (∀ i, α i) → (∀ j, β j) → ℝ) (x : ∀ i, α i) (y : ∀ j, β j) :
    localLinearVar₂ μ₁ μ₂ T x y =
      (∑ i : ι₁, Var[fun x' ↦ T (Function.update x i x') y; μ₁ i]) +
        ∑ j : ι₂, Var[fun y' ↦ T x (Function.update y j y'); μ₂ j] := by
  unfold localLinearVar₂
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    congr 1; ext x'; congr 1; ext k
    dsimp only [Function.update]; split_ifs <;> rfl
  · refine sum_congr rfl fun j _ ↦ ?_
    congr 1; ext y'; congr 1; ext k
    dsimp only [Function.update]; split_ifs <;> rfl

/-- Decomposition of `localLinearVar₂` into the sum of slicewise `localLinearVar₁` functionals. -/
theorem localLinearVar₂_eq_add_localLinearVar₁ (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    (T : (∀ i, α i) → (∀ j, β j) → ℝ) (x : ∀ i, α i) (y : ∀ j, β j) :
    localLinearVar₂ μ₁ μ₂ T x y =
      localLinearVar₁ μ₁ (fun x' ↦ T x' y) x + localLinearVar₁ μ₂ (fun y' ↦ T x y') y := by
  classical
  rw [localLinearVar₂_def, localLinearVar₁_def, localLinearVar₁_def]

/-- The two-sample local linear approximation variance functional is always nonnegative. -/
@[simp]
theorem localLinearVar₂_nonneg (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    (T : (∀ i, α i) → (∀ j, β j) → ℝ) (x : ∀ i, α i) (y : ∀ j, β j) :
    0 ≤ localLinearVar₂ μ₁ μ₂ T x y := by
  rw [localLinearVar₂_eq_add_localLinearVar₁]
  exact add_nonneg (localLinearVar₁_nonneg _ _ _) (localLinearVar₁_nonneg _ _ _)

/-- Under probability coordinate laws, `localLinearVar₂` of a constant statistic vanishes. -/
@[simp] theorem localLinearVar₂_const (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ j, IsProbabilityMeasure (μ₂ j)] (c : ℝ)
    (x : ∀ i, α i) (y : ∀ j, β j) : localLinearVar₂ μ₁ μ₂ (fun _ _ ↦ c) x y = 0 := by
  rw [localLinearVar₂_eq_add_localLinearVar₁]; simp

/-- Scaling a two-sample statistic by `c` scales `localLinearVar₂` by `c ^ 2`. -/
@[simp] theorem localLinearVar₂_const_mul (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    (c : ℝ) (T : (∀ i, α i) → (∀ j, β j) → ℝ) (x : ∀ i, α i) (y : ∀ j, β j) :
    localLinearVar₂ μ₁ μ₂ (fun x' y' ↦ c * T x' y') x y =
      c ^ 2 * localLinearVar₂ μ₁ μ₂ T x y := by
  rw [localLinearVar₂_eq_add_localLinearVar₁, localLinearVar₁_const_mul, localLinearVar₁_const_mul,
    ← mul_add, ← localLinearVar₂_eq_add_localLinearVar₁]

/-- Negating a two-sample statistic leaves `localLinearVar₂` invariant. -/
@[simp] theorem localLinearVar₂_neg (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    (T : (∀ i, α i) → (∀ j, β j) → ℝ) (x : ∀ i, α i) (y : ∀ j, β j) :
    localLinearVar₂ μ₁ μ₂ (fun x' y' ↦ -T x' y') x y = localLinearVar₂ μ₁ μ₂ T x y := by
  rw [localLinearVar₂_eq_add_localLinearVar₁, localLinearVar₁_neg, localLinearVar₁_neg,
    ← localLinearVar₂_eq_add_localLinearVar₁]

end TwoSampleDefs

/-! ### Two-sample additive exactness and Efron–Stein inequality via `Sum.elim` transport -/

section TwoSampleTransport
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {α : ι₁ → Type u} {β : ι₂ → Type u}
  [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)]

private abbrev sumSpace (α : ι₁ → Type u) (β : ι₂ → Type u) : ι₁ ⊕ ι₂ → Type u :=
  Sum.rec α β

private instance instMeasurableSpaceSumElim : ∀ k : ι₁ ⊕ ι₂, MeasurableSpace (sumSpace α β k) :=
  Sum.rec (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

private noncomputable abbrev sumElimMeasure (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j)) :
    ∀ k : ι₁ ⊕ ι₂, Measure (sumSpace α β k) :=
  Sum.rec μ₁ μ₂

private instance instIsProbabilityMeasureSumElim (μ₁ : ∀ i, Measure (α i))
    (μ₂ : ∀ j, Measure (β j)) [∀ i, IsProbabilityMeasure (μ₁ i)]
    [∀ j, IsProbabilityMeasure (μ₂ j)] :
    ∀ k : ι₁ ⊕ ι₂, IsProbabilityMeasure (sumElimMeasure μ₁ μ₂ k) :=
  Sum.rec (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

private instance instSigmaFiniteSumElim (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    [∀ i, SigmaFinite (μ₁ i)] [∀ j, SigmaFinite (μ₂ j)] :
    ∀ k : ι₁ ⊕ ι₂, SigmaFinite (sumElimMeasure μ₁ μ₂ k) :=
  Sum.rec (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

private abbrev prodPiMeasurableEquivSumPi :
    ((∀ i, α i) × (∀ j, β j)) ≃ᵐ ∀ k : ι₁ ⊕ ι₂, sumSpace α β k :=
  (MeasurableEquiv.sumPiEquivProdPi (sumSpace α β)).symm

private theorem measurePreserving_prodPiMeasurableEquivSumPi (μ₁ : ∀ i, Measure (α i))
    (μ₂ : ∀ j, Measure (β j)) [∀ i, SigmaFinite (μ₁ i)] [∀ j, SigmaFinite (μ₂ j)] :
    MeasurePreserving (prodPiMeasurableEquivSumPi (α := α) (β := β))
      ((Measure.pi μ₁).prod (Measure.pi μ₂)) (Measure.pi (sumElimMeasure μ₁ μ₂)) :=
  measurePreserving_sumPiEquivProdPi_symm (sumElimMeasure μ₁ μ₂)

private theorem localLinearVar₁_sumElimMeasure_eq (μ₁ : ∀ i, Measure (α i))
    (μ₂ : ∀ j, Measure (β j)) (T : (∀ i, α i) → (∀ j, β j) → ℝ)
    (w : ∀ k : ι₁ ⊕ ι₂, sumSpace α β k) :
    localLinearVar₁ (sumElimMeasure μ₁ μ₂)
        (fun z ↦ T ((prodPiMeasurableEquivSumPi (α := α) (β := β)).symm z).1
          ((prodPiMeasurableEquivSumPi (α := α) (β := β)).symm z).2) w =
      localLinearVar₂ μ₁ μ₂ T (fun i ↦ w (.inl i)) (fun j ↦ w (.inr j)) := by
  classical
  rw [localLinearVar₁_def, localLinearVar₂_def, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [sumElimMeasure]
    congr 1; ext x'
    have h1 : (fun i' ↦ Function.update w (.inl i) x' (.inl i')) =
        Function.update (fun i' ↦ w (.inl i')) i x' := by
      ext i'
      rcases eq_or_ne i' i with rfl | hne
      · simp
      · have hne' : (Sum.inl i' : ι₁ ⊕ ι₂) ≠ .inl i := fun h ↦ hne (Sum.inl.inj h)
        rw [Function.update_of_ne hne', Function.update_of_ne hne]
    have h2 : (fun j ↦ Function.update w (.inl i) x' (.inr j)) = fun j ↦ w (.inr j) := by
      ext j
      exact Function.update_of_ne (Sum.inr_ne_inl : (Sum.inr j : ι₁ ⊕ ι₂) ≠ .inl i) x' w
    change T (fun i' ↦ Function.update w (.inl i) x' (.inl i'))
        (fun j ↦ Function.update w (.inl i) x' (.inr j)) = _
    rw [h1, h2]
  · refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [sumElimMeasure]
    congr 1; ext y'
    have h1 : (fun i ↦ Function.update w (.inr j) y' (.inl i)) = fun i ↦ w (.inl i) := by
      ext i
      exact Function.update_of_ne (Sum.inl_ne_inr : (Sum.inl i : ι₁ ⊕ ι₂) ≠ .inr j) y' w
    have h2 : (fun j' ↦ Function.update w (.inr j) y' (.inr j')) =
        Function.update (fun j' ↦ w (.inr j')) j y' := by
      ext j'
      rcases eq_or_ne j' j with rfl | hne
      · simp
      · have hne' : (Sum.inr j' : ι₁ ⊕ ι₂) ≠ .inr j := fun h ↦ hne (Sum.inr.inj h)
        rw [Function.update_of_ne hne', Function.update_of_ne hne]
    change T (fun i ↦ Function.update w (.inr j) y' (.inl i))
        (fun j' ↦ Function.update w (.inr j) y' (.inr j')) = _
    rw [h1, h2]

/-- For a two-sample additive statistic $T(x, y) = c + \sum_i g_i(x_i) + \sum_j h_j(y_j)$ with
square-integrable coordinate functions under independent probability product laws, the variance of
$T$ on `(Measure.pi μ₁).prod (Measure.pi μ₂)` equals
$\sum_i \mathrm{Var}_{\mu_{1,i}}(g_i) + \sum_j \mathrm{Var}_{\mu_{2,j}}(h_j)$. -/
theorem variance_prod_eq_sum_of_additive (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ j, IsProbabilityMeasure (μ₂ j)]
    {T : (∀ i, α i) → (∀ j, β j) → ℝ} {c : ℝ} {g : ∀ i, α i → ℝ} {h : ∀ j, β j → ℝ}
    (hT : ∀ x y, T x y = c + (∑ i, g i (x i)) + ∑ j, h j (y j))
    (hg : ∀ i, MemLp (g i) 2 (μ₁ i)) (hh : ∀ j, MemLp (h j) 2 (μ₂ j)) :
    Var[fun p ↦ T p.1 p.2; (Measure.pi μ₁).prod (Measure.pi μ₂)] =
      (∑ i, Var[g i; μ₁ i]) + ∑ j, Var[h j; μ₂ j] := by
  let e := prodPiMeasurableEquivSumPi (α := α) (β := β)
  have mp := measurePreserving_prodPiMeasurableEquivSumPi μ₁ μ₂
  let gh : ∀ k : ι₁ ⊕ ι₂, sumSpace α β k → ℝ := Sum.rec g h
  have hgh : ∀ k, MemLp (gh k) 2 (sumElimMeasure μ₁ μ₂ k) := Sum.rec hg hh
  let T' : (∀ k : ι₁ ⊕ ι₂, sumSpace α β k) → ℝ := fun w ↦ T (e.symm w).1 (e.symm w).2
  have hT'_add : ∀ w, T' w = c + ∑ k : ι₁ ⊕ ι₂, gh k (w k) := fun w ↦ by
    change T (fun i ↦ w (.inl i)) (fun j ↦ w (.inr j)) = _
    rw [hT, Fintype.sum_sum_type, add_assoc]
  have hT'_Lp : MemLp T' 2 (Measure.pi (sumElimMeasure μ₁ μ₂)) := by
    have hsum : MemLp (∑ k : ι₁ ⊕ ι₂, fun w : ∀ r, sumSpace α β r ↦ gh k (w k)) 2
        (Measure.pi (sumElimMeasure μ₁ μ₂)) :=
      memLp_finsetSum' univ fun k _ ↦
        (hgh k).comp_measurePreserving (measurePreserving_eval (sumElimMeasure μ₁ μ₂) k)
    have heq : T' = fun w ↦ c + (∑ k : ι₁ ⊕ ι₂, fun z : ∀ r, sumSpace α β r ↦ gh k (z k)) w := by
      ext w
      rw [hT'_add, Finset.sum_apply w univ fun k (z : ∀ r, sumSpace α β r) ↦ gh k (z k)]
    exact heq ▸ (memLp_const c).add hsum
  have hcomp : (fun p : (∀ i, α i) × (∀ j, β j) ↦ T p.1 p.2) = fun p ↦ T' (e p) := by
    ext ⟨x, y⟩; rfl
  rw [hcomp, mp.variance_fun_comp hT'_Lp.aemeasurable,
    variance_pi_eq_sum_of_additive (sumElimMeasure μ₁ μ₂) hT'_add hgh, Fintype.sum_sum_type]

/-- Exactness of two-sample local linear approximation for additive statistics: when
$T(x, y) = c + \sum_i g_i(x_i) + \sum_j h_j(y_j)$ with $g_i \in L^2(\mu_{1,i})$ and
$h_j \in L^2(\mu_{2,j})$, the variance on `(Measure.pi μ₁).prod (Measure.pi μ₂)` coincides with
`localLinearVar₂ μ₁ μ₂ T x y` for every observation pair $(x, y)$. -/
theorem variance_prod_eq_localLinearVar₂_of_additive (μ₁ : ∀ i, Measure (α i))
    (μ₂ : ∀ j, Measure (β j)) [∀ i, IsProbabilityMeasure (μ₁ i)]
    [∀ j, IsProbabilityMeasure (μ₂ j)] {T : (∀ i, α i) → (∀ j, β j) → ℝ} {c : ℝ}
    {g : ∀ i, α i → ℝ} {h : ∀ j, β j → ℝ}
    (hT : ∀ x y, T x y = c + (∑ i, g i (x i)) + ∑ j, h j (y j))
    (hg : ∀ i, MemLp (g i) 2 (μ₁ i)) (hh : ∀ j, MemLp (h j) 2 (μ₂ j))
    (x : ∀ i, α i) (y : ∀ j, β j) :
    Var[fun p ↦ T p.1 p.2; (Measure.pi μ₁).prod (Measure.pi μ₂)] =
      localLinearVar₂ μ₁ μ₂ T x y := by
  have hx : ∀ x', T x' y = (c + ∑ j, h j (y j)) + ∑ i, g i (x' i) := fun x' ↦ by rw [hT]; ring
  have hy : ∀ y', T x y' = (c + ∑ i, g i (x i)) + ∑ j, h j (y' j) := fun y' ↦ by rw [hT]
  rw [variance_prod_eq_sum_of_additive μ₁ μ₂ hT hg hh, localLinearVar₂_eq_add_localLinearVar₁,
    localLinearVar₁_eq_sum_of_additive μ₁ hx hg x,
    localLinearVar₁_eq_sum_of_additive μ₂ hy hh y]

/-- Bochner integrability of `(x, y) ↦ localLinearVar₂ μ₁ μ₂ T x y` on
`(Measure.pi μ₁).prod (Measure.pi μ₂)` for square-integrable two-sample statistics. -/
theorem integrable_localLinearVar₂ (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ j, Measure (β j))
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ j, IsProbabilityMeasure (μ₂ j)]
    {T : (∀ i, α i) → (∀ j, β j) → ℝ}
    (hL : MemLp (fun p : (∀ i, α i) × (∀ j, β j) ↦ T p.1 p.2) 2
      ((Measure.pi μ₁).prod (Measure.pi μ₂))) :
    Integrable (fun p : (∀ i, α i) × (∀ j, β j) ↦ localLinearVar₂ μ₁ μ₂ T p.1 p.2)
      ((Measure.pi μ₁).prod (Measure.pi μ₂)) := by
  let e := prodPiMeasurableEquivSumPi (α := α) (β := β)
  have mp := measurePreserving_prodPiMeasurableEquivSumPi μ₁ μ₂
  have mps : MeasurePreserving e.symm (Measure.pi (sumElimMeasure μ₁ μ₂))
      ((Measure.pi μ₁).prod (Measure.pi μ₂)) := mp.symm e
  let T' : (∀ k : ι₁ ⊕ ι₂, sumSpace α β k) → ℝ := fun w ↦ T (e.symm w).1 (e.symm w).2
  have hT'_Lp : MemLp T' 2 (Measure.pi (sumElimMeasure μ₁ μ₂)) := hL.comp_measurePreserving mps
  have hint₁ := integrable_localLinearVar₁ (sumElimMeasure μ₁ μ₂) hT'_Lp
  have heq : localLinearVar₁ (sumElimMeasure μ₁ μ₂) T' =
      (fun p : (∀ i, α i) × (∀ j, β j) ↦ localLinearVar₂ μ₁ μ₂ T p.1 p.2) ∘ e.symm :=
    funext fun w ↦ localLinearVar₁_sumElimMeasure_eq μ₁ μ₂ T w
  rw [heq] at hint₁
  exact (mps.integrable_comp_emb e.symm.measurableEmbedding).mp hint₁

/-- **Two-sample Efron–Stein inequality**: for any measurable square-integrable two-sample
statistic $T$ on `(Measure.pi μ₁).prod (Measure.pi μ₂)`, the variance of $T$ is bounded above by
the expected two-sample local linear approximation variance `localLinearVar₂ μ₁ μ₂ T`. -/
theorem variance_prod_le_integral_localLinearVar₂ (μ₁ : ∀ i, Measure (α i))
    (μ₂ : ∀ j, Measure (β j)) [∀ i, IsProbabilityMeasure (μ₁ i)]
    [∀ j, IsProbabilityMeasure (μ₂ j)] {T : (∀ i, α i) → (∀ j, β j) → ℝ}
    (hT : Measurable fun p : (∀ i, α i) × (∀ j, β j) ↦ T p.1 p.2)
    (hL : MemLp (fun p : (∀ i, α i) × (∀ j, β j) ↦ T p.1 p.2) 2
      ((Measure.pi μ₁).prod (Measure.pi μ₂))) :
    Var[fun p ↦ T p.1 p.2; (Measure.pi μ₁).prod (Measure.pi μ₂)] ≤
      ∫ p, localLinearVar₂ μ₁ μ₂ T p.1 p.2 ∂((Measure.pi μ₁).prod (Measure.pi μ₂)) := by
  let e := prodPiMeasurableEquivSumPi (α := α) (β := β)
  have mp := measurePreserving_prodPiMeasurableEquivSumPi μ₁ μ₂
  have mps : MeasurePreserving e.symm (Measure.pi (sumElimMeasure μ₁ μ₂))
      ((Measure.pi μ₁).prod (Measure.pi μ₂)) := mp.symm e
  let T' : (∀ k : ι₁ ⊕ ι₂, sumSpace α β k) → ℝ := fun w ↦ T (e.symm w).1 (e.symm w).2
  have hT'_meas : Measurable T' := hT.comp e.symm.measurable
  have hT'_Lp : MemLp T' 2 (Measure.pi (sumElimMeasure μ₁ μ₂)) := hL.comp_measurePreserving mps
  have hvar : Var[fun p ↦ T p.1 p.2; (Measure.pi μ₁).prod (Measure.pi μ₂)] =
      Var[T'; Measure.pi (sumElimMeasure μ₁ μ₂)] := by
    have hcomp : (fun p : (∀ i, α i) × (∀ j, β j) ↦ T p.1 p.2) = fun p ↦ T' (e p) := by
      ext ⟨x, y⟩; rfl
    rw [hcomp, mp.variance_fun_comp hT'_Lp.aemeasurable]
  have hint_eq : ∫ w, localLinearVar₁ (sumElimMeasure μ₁ μ₂) T' w
        ∂Measure.pi (sumElimMeasure μ₁ μ₂) =
      ∫ p, localLinearVar₂ μ₁ μ₂ T p.1 p.2 ∂((Measure.pi μ₁).prod (Measure.pi μ₂)) := by
    have heq : (fun w ↦ localLinearVar₁ (sumElimMeasure μ₁ μ₂) T' w) =
        fun w ↦ (fun p : (∀ i, α i) × (∀ j, β j) ↦ localLinearVar₂ μ₁ μ₂ T p.1 p.2) (e.symm w) :=
      funext fun w ↦ localLinearVar₁_sumElimMeasure_eq μ₁ μ₂ T w
    rw [heq]
    exact mps.integral_comp e.symm.measurableEmbedding
      (fun p : (∀ i, α i) × (∀ j, β j) ↦ localLinearVar₂ μ₁ μ₂ T p.1 p.2)
  rw [hvar, ← hint_eq]
  exact variance_pi_le_integral_localLinearVar₁ (sumElimMeasure μ₁ μ₂) hT'_meas hT'_Lp

end TwoSampleTransport

/-! ### Two-sample difference in means, Bessel sample variance, and Welch's $t$-test variance -/

section WelchMeanDifference

/-- For two independent i.i.d. samples of sizes $n \ge 1$ and $m \ge 1$ from square-integrable
probability laws $F_x$ and $F_y$, the two-sample local linear approximation of the difference in
sample means $T(x, y) = m^{-1} \sum_j y_j - n^{-1} \sum_i x_i$ equals
$\mathrm{Var}_{F_x}(\mathrm{id}) / n + \mathrm{Var}_{F_y}(\mathrm{id}) / m$ at every observation
pair $(x, y)$. -/
theorem localLinearVar₂_meanDiff_iid_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Fx Fy : Measure ℝ) [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy]
    (hFx : MemLp id 2 Fx) (hFy : MemLp id 2 Fy) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    localLinearVar₂ (fun _ : Fin n ↦ Fx) (fun _ : Fin m ↦ Fy)
        (fun (x' : Fin n → ℝ) (y' : Fin m → ℝ) ↦
          (m : ℝ)⁻¹ * (∑ j, y' j) - (n : ℝ)⁻¹ * ∑ i, x' i) x y =
      Var[id; Fx] / (n : ℝ) + Var[id; Fy] / (m : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd : ∀ (x' : Fin n → ℝ) (y' : Fin m → ℝ),
      (m : ℝ)⁻¹ * (∑ j, y' j) - (n : ℝ)⁻¹ * (∑ i, x' i) =
        0 + (∑ i : Fin n, -((n : ℝ)⁻¹ * x' i)) + ∑ j : Fin m, (m : ℝ)⁻¹ * y' j := fun x' y' ↦ by
    rw [zero_add, sum_neg_distrib, ← mul_sum, ← mul_sum]; ring
  have hgx : ∀ i : Fin n, MemLp (fun u : ℝ ↦ -((n : ℝ)⁻¹ * u)) 2 Fx :=
    fun _ ↦ (hFx.const_mul (n : ℝ)⁻¹).neg
  have hhy : ∀ j : Fin m, MemLp (fun v : ℝ ↦ (m : ℝ)⁻¹ * v) 2 Fy :=
    fun _ ↦ hFy.const_mul (m : ℝ)⁻¹
  rw [← variance_prod_eq_localLinearVar₂_of_additive (fun _ : Fin n ↦ Fx) (fun _ : Fin m ↦ Fy)
      hadd hgx hhy x y,
    variance_prod_eq_sum_of_additive (fun _ : Fin n ↦ Fx) (fun _ : Fin m ↦ Fy) hadd hgx hhy]
  have hvx : Var[fun u : ℝ ↦ -((n : ℝ)⁻¹ * u); Fx] = Var[id; Fx] / (n : ℝ) ^ 2 := by
    rw [variance_fun_neg]
    change Var[fun u : ℝ ↦ (n : ℝ)⁻¹ * id u; Fx] = Var[id; Fx] / (n : ℝ) ^ 2
    rw [variance_const_mul, inv_pow, inv_mul_eq_div]
  have hvy : Var[fun v : ℝ ↦ (m : ℝ)⁻¹ * v; Fy] = Var[id; Fy] / (m : ℝ) ^ 2 := by
    change Var[fun v : ℝ ↦ (m : ℝ)⁻¹ * id v; Fy] = Var[id; Fy] / (m : ℝ) ^ 2
    rw [variance_const_mul, inv_pow, inv_mul_eq_div]
  simp only [hvx, hvy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Under independent i.i.d. samples of sizes $n \ge 1$ and $m \ge 1$ from square-integrable
probability laws $F_x$ and $F_y$, both `localLinearVar₂` at any $(x, y)$ and the exact joint
variance of $T(x, y) = \bar y - \bar x$ equal
$\mathrm{Var}_{F_x}(\mathrm{id}) / n + \mathrm{Var}_{F_y}(\mathrm{id}) / m$. -/
theorem variance_prod_meanDiff_iid_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Fx Fy : Measure ℝ) [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy]
    (hFx : MemLp id 2 Fx) (hFy : MemLp id 2 Fy) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    localLinearVar₂ (fun _ : Fin n ↦ Fx) (fun _ : Fin m ↦ Fy)
        (fun (x' : Fin n → ℝ) (y' : Fin m → ℝ) ↦
          (m : ℝ)⁻¹ * (∑ j, y' j) - (n : ℝ)⁻¹ * ∑ i, x' i) x y =
      Var[id; Fx] / (n : ℝ) + Var[id; Fy] / (m : ℝ) ∧
    Var[fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        (m : ℝ)⁻¹ * (∑ j, p.2 j) - (n : ℝ)⁻¹ * ∑ i, p.1 i;
        (Measure.pi fun _ : Fin n ↦ Fx).prod (Measure.pi fun _ : Fin m ↦ Fy)] =
      Var[id; Fx] / (n : ℝ) + Var[id; Fy] / (m : ℝ) := by
  have hlla := localLinearVar₂_meanDiff_iid_eq hn hm Fx Fy hFx hFy x y
  have hadd : ∀ (x' : Fin n → ℝ) (y' : Fin m → ℝ),
      (m : ℝ)⁻¹ * (∑ j, y' j) - (n : ℝ)⁻¹ * (∑ i, x' i) =
        0 + (∑ i : Fin n, -((n : ℝ)⁻¹ * x' i)) + ∑ j : Fin m, (m : ℝ)⁻¹ * y' j := fun x' y' ↦ by
    rw [zero_add, sum_neg_distrib, ← mul_sum, ← mul_sum]; ring
  refine ⟨hlla, ?_⟩
  rw [variance_prod_eq_localLinearVar₂_of_additive (fun _ : Fin n ↦ Fx) (fun _ : Fin m ↦ Fy) hadd
    (fun _ ↦ (hFx.const_mul (n : ℝ)⁻¹).neg) (fun _ ↦ hFy.const_mul (m : ℝ)⁻¹) x y, hlla]

/-- Bessel-corrected sample variance
$(|\iota| - 1)^{-1} \sum_i (x_i - |\iota|^{-1} \sum_k x_k)^2$ on a finite index type $\iota$ for
$|\iota| \ge 2$. -/
noncomputable def besselSampleVar {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ i : ι, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) ^ 2

/-- Definitional expansion of `besselSampleVar`. -/
theorem besselSampleVar_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    besselSampleVar x =
      ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ i : ι, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) ^ 2 :=
  rfl

/-- `besselSampleVar x` is always nonnegative. -/
@[simp] theorem besselSampleVar_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ besselSampleVar x := by
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with hlt | hge
  · rcases isEmpty_or_nonempty ι with hι | hι
    · simp [besselSampleVar_def]
    · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hcard : Fintype.card ι = 1 := Fintype.card_eq_one_iff.mpr
        ⟨Classical.choice hι, fun y ↦ Subsingleton.elim _ _⟩
      simp [besselSampleVar_def, hcard]
  · have hden : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hge
      linarith
    exact mul_nonneg (inv_nonneg.mpr hden) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `besselSampleVar` of any constant vector vanishes. -/
@[simp] theorem besselSampleVar_const {ι : Type*} [Fintype ι] (c : ℝ) :
    besselSampleVar (fun _ : ι ↦ c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [besselSampleVar_def]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [besselSampleVar_def]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul,
      sub_self]
    simp

/-- Constant-shift invariance of `besselSampleVar`. -/
@[simp] theorem besselSampleVar_add_const {ι : Type*} [Fintype ι] (x : ι → ℝ) (c : ℝ) :
    besselSampleVar (fun i ↦ x i + c) = besselSampleVar x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [besselSampleVar_def]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [besselSampleVar_def, besselSampleVar_def]
    congr 1; refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hcard, one_mul]; ring

/-- Quadratic scaling equivariance of `besselSampleVar`. -/
@[simp] theorem besselSampleVar_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    besselSampleVar (fun i ↦ c * x i) = c ^ 2 * besselSampleVar x := by
  rw [besselSampleVar_def, besselSampleVar_def]
  have hsq : ∀ i : ι, (c * x i - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, c * x k) ^ 2 =
      c ^ 2 * (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) ^ 2 := fun i ↦ by
    rw [← mul_sum]; ring
  simp_rw [hsq, ← mul_sum]; ring

/-- Quenouille's bias-corrected jackknife of the empirical plug-in variance recovers
`besselSampleVar` on `Fin (n + 1) → ℝ` (`0 < n`). -/
theorem jackknifeBiasCorrected_plugInVariance_eq_besselSampleVar {n : ℕ} (hn : 0 < n)
    (x : Fin (n + 1) → ℝ) :
    jackknifeBiasCorrected plugInVariance plugInVariance x = besselSampleVar x := by
  rw [jackknifeBiasCorrected_plugInVariance hn x, besselSampleVar_def, Fintype.card_fin]
  simp

private lemma sum_sq_sub_mean_eq {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (m : ℝ) :
    ∑ i : ι, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) ^ 2 =
      (∑ i : ι, (x i - m) ^ 2) -
        (Fintype.card ι : ℝ) * (((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) - m) ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set xbar : ℝ := N⁻¹ * ∑ k : ι, x k
  have hsum : ∑ i : ι, (x i - m) = N * (xbar - m) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have hxbar : N * xbar = ∑ k : ι, x k := by
      dsimp [xbar]; rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    linarith
  have hterm : ∀ i : ι, (x i - xbar) ^ 2 =
      (x i - m) ^ 2 - 2 * (xbar - m) * (x i - m) + (xbar - m) ^ 2 := fun _ ↦ by ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const, card_univ,
    nsmul_eq_mul]
  dsimp [N]; ring

/-- Bochner integrability of `besselSampleVar` under i.i.d. draws from a square-integrable
probability law $Q$. -/
theorem integrable_besselSampleVar {ι : Type*} [Fintype ι] (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    Integrable (besselSampleVar : (ι → ℝ) → ℝ) (Measure.pi fun _ : ι ↦ Q) := by
  set P := Measure.pi (fun _ : ι ↦ Q)
  have hcoord : ∀ i : ι, MemLp (fun x : ι → ℝ ↦ x i) 2 P :=
    fun i ↦ hQ.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ Q) i)
  have hmean : MemLp (fun x : ι → ℝ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) 2 P := by
    have hsum : MemLp (∑ k : ι, fun x : ι → ℝ ↦ x k) 2 P :=
      memLp_finsetSum' univ fun k _ ↦ hcoord k
    have heq : (fun x : ι → ℝ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) =
        fun x ↦ (Fintype.card ι : ℝ)⁻¹ * (∑ k : ι, fun y : ι → ℝ ↦ y k) x := by
      ext x; rw [Finset.sum_apply x univ fun k (y : ι → ℝ) ↦ y k]
    exact heq ▸ hsum.const_mul _
  rw [show (besselSampleVar : (ι → ℝ) → ℝ) = fun x ↦
    ((Fintype.card ι : ℝ) - 1)⁻¹ * ∑ i : ι, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, x k) ^ 2 from
    funext besselSampleVar_def]
  exact (integrable_finsetSum univ fun i _ ↦ ((hcoord i).sub hmean).integrable_sq).const_mul _

/-- **Unbiasedness of Bessel sample variance**: for $|\iota| \ge 2$ i.i.d. draws from any
square-integrable probability law $Q$, the expectation of `besselSampleVar` equals
$\mathrm{Var}_Q(\mathrm{id})$. -/
theorem integral_besselSampleVar_eq_variance {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    ∫ x : ι → ℝ, besselSampleVar x ∂Measure.pi (fun _ : ι ↦ Q) = Var[id; Q] := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : N - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hcard
    linarith
  set μQ : ℝ := ∫ u, u ∂Q
  have hQ_int : Integrable id Q := hQ.integrable one_le_two
  have hdevQ : Integrable (fun u : ℝ ↦ (u - μQ) ^ 2) Q :=
    (hQ.sub (memLp_const μQ)).integrable_sq
  have hdev_i : ∀ i : ι,
      Integrable (fun x : ι → ℝ ↦ (x i - μQ) ^ 2) (Measure.pi fun _ : ι ↦ Q) ∧
      ∫ x : ι → ℝ, (x i - μQ) ^ 2 ∂Measure.pi (fun _ : ι ↦ Q) = Var[id; Q] := fun i ↦ by
    have mp := measurePreserving_eval (fun _ : ι ↦ Q) i
    refine ⟨((hQ.comp_measurePreserving mp).sub (memLp_const μQ)).integrable_sq, ?_⟩
    have hmap := integral_map mp.aemeasurable (f := fun u : ℝ ↦ (u - μQ) ^ 2)
      (mp.map_eq.symm ▸ hdevQ.aestronglyMeasurable)
    rw [mp.map_eq] at hmap
    rw [variance_eq_integral hQ.aemeasurable]
    exact hmap.symm
  set xbarFn : (ι → ℝ) → ℝ := fun x ↦ N⁻¹ * ∑ k : ι, x k
  have hxbar_Lp : MemLp xbarFn 2 (Measure.pi fun _ : ι ↦ Q) := by
    have hsum : MemLp (∑ k : ι, fun x : ι → ℝ ↦ x k) 2 (Measure.pi fun _ : ι ↦ Q) :=
      memLp_finsetSum' univ fun k _ ↦
        hQ.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ Q) k)
    have heq : xbarFn = fun x ↦ N⁻¹ * (∑ k : ι, fun y : ι → ℝ ↦ y k) x := by
      ext x; dsimp [xbarFn]; rw [Finset.sum_apply x univ fun k (y : ι → ℝ) ↦ y k]
    exact heq ▸ hsum.const_mul _
  have hxbar_mean : ∫ x, xbarFn x ∂Measure.pi (fun _ : ι ↦ Q) = μQ := by
    dsimp [xbarFn]
    have hk_int : ∀ k : ι, Integrable (fun x : ι → ℝ ↦ x k) (Measure.pi fun _ : ι ↦ Q) := fun k ↦
      (hQ.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ Q) k)).integrable one_le_two
    rw [integral_const_mul, integral_finsetSum univ fun k _ ↦ hk_int k]
    have hk : ∀ k : ι, ∫ x : ι → ℝ, x k ∂Measure.pi (fun _ : ι ↦ Q) = μQ := fun k ↦ by
      have mp := measurePreserving_eval (fun _ : ι ↦ Q) k
      have hmap := integral_map mp.aemeasurable (f := id)
        (mp.map_eq.symm ▸ hQ_int.aestronglyMeasurable)
      rw [mp.map_eq] at hmap
      exact hmap.symm
    simp_rw [hk, sum_const, card_univ, nsmul_eq_mul]
    dsimp [N]; rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  have hxbar_sq_int : Integrable (fun x ↦ (xbarFn x - μQ) ^ 2) (Measure.pi fun _ : ι ↦ Q) :=
    (hxbar_Lp.sub (memLp_const μQ)).integrable_sq
  have hxbar_var : ∫ x, (xbarFn x - μQ) ^ 2 ∂Measure.pi (fun _ : ι ↦ Q) = Var[id; Q] / N := by
    have hv : Var[xbarFn; Measure.pi fun _ : ι ↦ Q] =
        ∫ x, (xbarFn x - μQ) ^ 2 ∂Measure.pi (fun _ : ι ↦ Q) := by
      rw [variance_eq_integral hxbar_Lp.aemeasurable, hxbar_mean]
    have hadd : ∀ x : ι → ℝ, xbarFn x = 0 + ∑ k : ι, N⁻¹ * x k := fun x ↦ by
      dsimp [xbarFn]; rw [zero_add, mul_sum]
    rw [← hv, variance_pi_eq_sum_of_additive (fun _ : ι ↦ Q) hadd (fun _ ↦ hQ.const_mul N⁻¹)]
    have hvk : Var[fun u : ℝ ↦ N⁻¹ * u; Q] = Var[id; Q] / N ^ 2 := by
      change Var[fun u : ℝ ↦ N⁻¹ * id u; Q] = Var[id; Q] / N ^ 2
      rw [variance_const_mul, inv_pow, inv_mul_eq_div]
    simp only [hvk, sum_const, card_univ, nsmul_eq_mul]
    dsimp [N] at hN0 ⊢; field_simp
  simp_rw [besselSampleVar_def, sum_sq_sub_mean_eq _ μQ]
  rw [integral_const_mul, integral_sub (integrable_finsetSum univ fun i _ ↦ (hdev_i i).1)
      (hxbar_sq_int.const_mul N),
    integral_finsetSum univ fun i _ ↦ (hdev_i i).1, integral_const_mul]
  simp_rw [(hdev_i _).2, hxbar_var, sum_const, card_univ, nsmul_eq_mul]
  dsimp [N] at hN0 hN1 ⊢; field_simp

/-- Welch's two-sample difference-in-means variance estimator
`besselSampleVar x / n + besselSampleVar y / m` on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
noncomputable def welchDiffVar {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  besselSampleVar x / (n : ℝ) + besselSampleVar y / (m : ℝ)

/-- Definitional expansion of `welchDiffVar`. -/
theorem welchDiffVar_def {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    welchDiffVar x y = besselSampleVar x / (n : ℝ) + besselSampleVar y / (m : ℝ) := rfl

/-- Welch's two-sample variance estimator `welchDiffVar x y` is always nonnegative. -/
@[simp]
theorem welchDiffVar_nonneg {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    0 ≤ welchDiffVar x y :=
  add_nonneg (div_nonneg (besselSampleVar_nonneg x) (Nat.cast_nonneg n))
    (div_nonneg (besselSampleVar_nonneg y) (Nat.cast_nonneg m))

/-- Bochner integrability of `p ↦ welchDiffVar p.1 p.2` under independent i.i.d. draws from
square-integrable probability laws $F_x$ and $F_y$. -/
theorem integrable_welchDiffVar {n m : ℕ} (Fx Fy : Measure ℝ)
    [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy]
    (hFx : MemLp id 2 Fx) (hFy : MemLp id 2 Fy) :
    Integrable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ welchDiffVar p.1 p.2)
      ((Measure.pi fun _ : Fin n ↦ Fx).prod (Measure.pi fun _ : Fin m ↦ Fy)) := by
  simp_rw [welchDiffVar_def]
  exact (((integrable_besselSampleVar Fx hFx).div_const (n : ℝ)).comp_fst _).add
    (((integrable_besselSampleVar Fy hFy).div_const (m : ℝ)).comp_snd _)

/-- **Unbiasedness of Welch's variance estimator**: for independent i.i.d. samples of sizes
$n \ge 2$ and $m \ge 2$ from square-integrable probability laws $F_x$ and $F_y$, the expectation
of `welchDiffVar` equals $\mathrm{Var}_{F_x}(\mathrm{id}) / n + \mathrm{Var}_{F_y}(\mathrm{id}) /
m$. -/
theorem integral_welchDiffVar_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (Fx Fy : Measure ℝ) [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy]
    (hFx : MemLp id 2 Fx) (hFy : MemLp id 2 Fy) :
    ∫ p, welchDiffVar p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ Fx).prod (Measure.pi fun _ : Fin m ↦ Fy)) =
      Var[id; Fx] / (n : ℝ) + Var[id; Fy] / (m : ℝ) := by
  set Px := Measure.pi (fun _ : Fin n ↦ Fx)
  set Py := Measure.pi (fun _ : Fin m ↦ Fy)
  have hx_int : Integrable (fun x : Fin n → ℝ ↦ besselSampleVar x / (n : ℝ)) Px :=
    (integrable_besselSampleVar Fx hFx).div_const (n : ℝ)
  have hy_int : Integrable (fun y : Fin m → ℝ ↦ besselSampleVar y / (m : ℝ)) Py :=
    (integrable_besselSampleVar Fy hFy).div_const (m : ℝ)
  simp_rw [welchDiffVar_def]
  rw [integral_add (hx_int.comp_fst Py) (hy_int.comp_snd Px),
    integral_fun_fst (fun x : Fin n → ℝ ↦ besselSampleVar x / (n : ℝ)),
    integral_fun_snd (fun y : Fin m → ℝ ↦ besselSampleVar y / (m : ℝ)),
    integral_div, integral_div,
    integral_besselSampleVar_eq_variance (by simpa using hn) Fx hFx,
    integral_besselSampleVar_eq_variance (by simpa using hm) Fy hFy]
  simp only [probReal_univ, one_smul]

/-- Under independent i.i.d. samples of sizes $n \ge 2$ and $m \ge 2$ from square-integrable
probability laws $F_x$ and $F_y$, Welch's variance estimator `welchDiffVar` is an unbiased
estimator of both the true variance and the local linear approximation variance of the two-sample
mean difference $\bar Y - \bar X$. -/
theorem integral_welchDiffVar_eq_variance_meanDiff {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (Fx Fy : Measure ℝ) [IsProbabilityMeasure Fx] [IsProbabilityMeasure Fy]
    (hFx : MemLp id 2 Fx) (hFy : MemLp id 2 Fy) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    ∫ p, welchDiffVar p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ Fx).prod (Measure.pi fun _ : Fin m ↦ Fy)) =
      Var[fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        (m : ℝ)⁻¹ * (∑ j, p.2 j) - (n : ℝ)⁻¹ * ∑ i, p.1 i;
        (Measure.pi fun _ : Fin n ↦ Fx).prod (Measure.pi fun _ : Fin m ↦ Fy)] ∧
    ∫ p, welchDiffVar p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ Fx).prod (Measure.pi fun _ : Fin m ↦ Fy)) =
      localLinearVar₂ (fun _ : Fin n ↦ Fx) (fun _ : Fin m ↦ Fy)
        (fun (x' : Fin n → ℝ) (y' : Fin m → ℝ) ↦
          (m : ℝ)⁻¹ * (∑ j, y' j) - (n : ℝ)⁻¹ * ∑ i, x' i) x y := by
  have hwelch := integral_welchDiffVar_eq hn hm Fx Fy hFx hFy
  have hvar := variance_prod_meanDiff_iid_eq (by omega) (by omega) Fx Fy hFx hFy x y
  exact ⟨hwelch.trans hvar.2.symm, hwelch.trans hvar.1.symm⟩

end WelchMeanDifference

end Papers.arxiv_2609_19986
