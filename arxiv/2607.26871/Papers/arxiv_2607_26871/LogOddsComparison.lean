module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_26871.Sections

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Concentration.EfronStein

/-!
# Generalized Margulis–Russo, Efron–Stein Influence Bound, and Log-Odds Comparison

Generalized Margulis–Russo differentiation formula along coordinate curves, the conditional-variance
Efron–Stein inequality, the biased total-influence variance bound for increasing set families, the
log-odds comparison inequality between $\mu_{\mathbf{p}}(\mathcal{A})$ and
$\mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})$, and the range bounds relating the maximum coordinate
product $d_1 = p_{i_1} q_{i_1}$ to the minimum odds ratio $K$ in `arXiv:2607.26871`
(`arXiv:2607.26871v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.hasDerivAt_biasedMeasure_of_isUpperSet`,
  `Papers.arxiv_2607_26871.deriv_biasedMeasure_of_isUpperSet`: generalized Margulis–Russo
  differentiation formula along smooth weight curves $\mathbf{r}(t)$.
- `Papers.arxiv_2607_26871.sigmaAlgebraWithout`,
  `Papers.arxiv_2607_26871.variance_le_sum_integral_condVar`: leave-one-out coordinate
  sub-$\sigma$-algebra and conditional-variance Efron–Stein inequality.
- `Papers.arxiv_2607_26871.biasedMeasure_mul_one_sub_le_sum_coordInf`: biased variance-influence
  bound $\mu_{\mathbf{p}}(\mathcal{A})(1 - \mu_{\mathbf{p}}(\mathcal{A})) \le
  \sum_i p_i (1 - p_i) I_i^{\mathbf{p}}(\mathcal{A})$ for increasing families.
- `Papers.arxiv_2607_26871.coordOddsRatio`, `Papers.arxiv_2607_26871.minOddsRatio`:
  coordinate odds ratio $K_i = \frac{(1 - p_i)(1 - q_i)}{p_i q_i}$ and minimum $K = \min_i K_i$.
- `Papers.arxiv_2607_26871.odds_ge_mul_minOddsRatio_of_add_lt_one`,
  `Papers.arxiv_2607_26871.one_sub_complVec_le_bellmanUpper_of_add_lt_one`,
  `Papers.arxiv_2607_26871.odds_ge_mul_minOddsRatio`,
  `Papers.arxiv_2607_26871.one_sub_complVec_le_bellmanUpper`: log-odds and rational-envelope
  comparison inequalities under $p_i + q_i < 1$ and on $(0, 1/2)^\iota$.
- `Papers.arxiv_2607_26871.max_coordProd_mem_range`,
  `Papers.arxiv_2607_26871.max_coordProd_mem_closedRange`: open and $J = \emptyset$ boundary
  range bounds for $d_1 = \max_i p_i q_i$ in terms of $K$.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 2.2  (lines 506–568).
  - Section 2.2  (lines 575–597).
  - Section 2.2  (lines 603–779).
  - Section 2.2 odds-ratio parameters $K_i$, $K$ and  (lines 784–994).
  - Section 2.2  (lines 998–1092).
  - Section 2.5 $J = \emptyset$ extensions and  (lines 2439–2476).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Generalized Margulis–Russo Formula -/

private lemma hasDerivAt_finset_prod_aux {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {u : ι → ℝ → ℝ} {u' : ι → ℝ} {t : ℝ}
    (hu : ∀ i ∈ S, HasDerivAt (u i) (u' i) t) :
    HasDerivAt (fun s ↦ ∏ i ∈ S, u i s)
      (∑ i ∈ S, u' i * ∏ j ∈ S.erase i, u j t) t := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a S ha ih =>
    have hfun : (fun s ↦ ∏ i ∈ insert a S, u i s) = fun s ↦ u a s * ∏ i ∈ S, u i s := by
      ext s; exact Finset.prod_insert ha
    rw [hfun, Finset.sum_insert ha, Finset.erase_insert ha]
    have hmul := (hu a (Finset.mem_insert_self a S)).mul
      (ih fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))
    convert hmul using 1
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
    have her : (insert a S).erase b = insert a (S.erase b) := by
      ext x
      rcases eq_or_ne x b with rfl | hx
      · simp [hba]
      · simp [hx]
    have ha' : a ∉ S.erase b := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [her, Finset.prod_insert ha']
    ring

private lemma hasDerivAt_biasedWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ → ι → ℝ} {r' : ι → ℝ} {t : ℝ}
    (hr : ∀ i, HasDerivAt (fun s ↦ r s i) (r' i) t) (A : Finset ι) :
    HasDerivAt (fun s ↦ biasedWeight (r s) A)
      (∑ i : ι, (if i ∈ A then r' i else -r' i) *
        ∏ j ∈ Finset.univ.erase i, if j ∈ A then r t j else 1 - r t j) t := by
  have hfun : (fun s ↦ biasedWeight (r s) A) =
      fun s ↦ ∏ i : ι, if i ∈ A then r s i else 1 - r s i := by
    ext s
    exact biasedWeight_eq_prod_ite (r s) A
  rw [hfun]
  have hcoord : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s ↦ if i ∈ A then r s i else 1 - r s i)
        (if i ∈ A then r' i else -r' i) t := by
    intro i _
    by_cases hi : i ∈ A
    · simpa [hi] using hr i
    · simpa [hi] using (hr i).const_sub 1
  exact hasDerivAt_finset_prod_aux Finset.univ hcoord

private lemma sum_partial_biasedWeight_eq_coordInf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {𝒜 : Set (Finset ι)} [DecidablePred (· ∈ 𝒜)]
    (h𝒜 : IsUpperSet 𝒜) (i : ι) :
    (∑ A : Finset ι,
      if A ∈ 𝒜 then
        (if i ∈ A then (1 : ℝ) else -1) *
          ∏ j ∈ Finset.univ.erase i, (if j ∈ A then x j else 1 - x j)
      else 0) = coordInf x 𝒜 i := by
  have hderiv1 : HasDerivAt (fun u ↦ biasedMeasure (Function.update x i u) 𝒜)
      (coordInf x 𝒜 i) (x i) := by
    have hfun : (fun u ↦ biasedMeasure (Function.update x i u) 𝒜) =
        fun u ↦ (1 - u) * biasedMeasure (deleteCoord x i) (sectionAbsent 𝒜 i) +
          u * biasedMeasure (deleteCoord x i) (sectionPresent 𝒜 i) := by
      ext u
      have hdel : deleteCoord (Function.update x i u) i = deleteCoord x i := by
        ext ⟨j, hj⟩
        simp [hj]
      rw [biasedMeasure_eq_add_sections (Function.update x i u) 𝒜 i, hdel, Function.update_self]
    rw [hfun, coordInf_eq_section_sub x h𝒜 i]
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) *
        biasedMeasure (deleteCoord x i) (sectionAbsent 𝒜 i))
        ((-1) * biasedMeasure (deleteCoord x i) (sectionAbsent 𝒜 i)) (x i) :=
      ((hasDerivAt_id' (x i)).const_sub 1).mul_const _
    have h2 : HasDerivAt (fun u : ℝ ↦ u *
        biasedMeasure (deleteCoord x i) (sectionPresent 𝒜 i))
        (1 * biasedMeasure (deleteCoord x i) (sectionPresent 𝒜 i)) (x i) :=
      (hasDerivAt_id' (x i)).mul_const _
    convert h1.add h2 using 1
    ring
  have hcoord : ∀ j : ι,
      HasDerivAt (fun u ↦ Function.update x i u j) (if j = i then (1 : ℝ) else 0) (x i) := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa using hasDerivAt_id' (x j)
    · simpa [Function.update_of_ne hj, hj] using hasDerivAt_const (x i) (x j)
  have hderiv2 : HasDerivAt (fun u ↦ biasedMeasure (Function.update x i u) 𝒜)
      (∑ A : Finset ι,
        if A ∈ 𝒜 then
          (if i ∈ A then (1 : ℝ) else -1) *
            ∏ j ∈ Finset.univ.erase i, (if j ∈ A then x j else 1 - x j)
        else 0) (x i) := by
    have hfun : (fun u ↦ biasedMeasure (Function.update x i u) 𝒜) =
        fun u ↦ ∑ A : Finset ι, if A ∈ 𝒜 then biasedWeight (Function.update x i u) A else 0 := by
      ext u
      exact biasedMeasure_def (Function.update x i u) 𝒜
    rw [hfun]
    refine HasDerivAt.fun_sum fun A _ ↦ ?_
    by_cases hA : A ∈ 𝒜
    · simp only [hA, ↓reduceIte]
      convert hasDerivAt_biasedWeight hcoord A using 1
      rw [Function.update_eq_self, Finset.sum_eq_single i]
      · by_cases hi : i ∈ A <;> simp [hi]
      · intro k _ hki
        by_cases hk : k ∈ A <;> simp [hk, hki]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · simpa [hA] using hasDerivAt_const (x i) (0 : ℝ)
  exact hderiv2.unique hderiv1

/-- Generalized Margulis–Russo formula in `HasDerivAt` form: for an increasing family
$\mathcal{A} \subseteq 2^\iota$ and a coordinatewise differentiable curve $\mathbf{r} : \mathbb{R}
\to \iota \to \mathbb{R}$ with derivative $\mathbf{r}'$ at $t$, the function
$s \mapsto \mu_{\mathbf{r}(s)}(\mathcal{A})$ has derivative
$\sum_{i \in \iota} r'_i \, I_i^{\mathbf{r}(t)}(\mathcal{A})$ at $t$. -/
theorem hasDerivAt_biasedMeasure_of_isUpperSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) {r : ℝ → ι → ℝ} {r' : ι → ℝ} {t : ℝ}
    (hr : ∀ i, HasDerivAt (fun s ↦ r s i) (r' i) t) :
    HasDerivAt (fun s ↦ biasedMeasure (r s) 𝒜)
      (∑ i : ι, r' i * coordInf (r t) 𝒜 i) t := by
  classical
  have hfun : (fun s ↦ biasedMeasure (r s) 𝒜) =
      fun s ↦ ∑ A : Finset ι, if A ∈ 𝒜 then biasedWeight (r s) A else 0 := by
    ext s
    exact biasedMeasure_def (r s) 𝒜
  rw [hfun]
  have hsum : HasDerivAt (fun s ↦ ∑ A : Finset ι, if A ∈ 𝒜 then biasedWeight (r s) A else 0)
      (∑ A : Finset ι,
        if A ∈ 𝒜 then
          ∑ i : ι, (if i ∈ A then r' i else -r' i) *
            ∏ j ∈ Finset.univ.erase i, (if j ∈ A then r t j else 1 - r t j)
        else 0) t := by
    refine HasDerivAt.fun_sum fun A _ ↦ ?_
    by_cases hA : A ∈ 𝒜
    · simpa [hA] using hasDerivAt_biasedWeight hr A
    · simpa [hA] using hasDerivAt_const t (0 : ℝ)
  convert hsum using 1
  have hswap : (∑ A : Finset ι,
        if A ∈ 𝒜 then
          ∑ i : ι, (if i ∈ A then r' i else -r' i) *
            ∏ j ∈ Finset.univ.erase i, (if j ∈ A then r t j else 1 - r t j)
        else 0) =
      ∑ i : ι, r' i * ∑ A : Finset ι,
        if A ∈ 𝒜 then
          (if i ∈ A then (1 : ℝ) else -1) *
            ∏ j ∈ Finset.univ.erase i, (if j ∈ A then r t j else 1 - r t j)
        else 0 := by
    trans (∑ A : Finset ι, ∑ i : ι,
      if A ∈ 𝒜 then
        (if i ∈ A then r' i else -r' i) *
          ∏ j ∈ Finset.univ.erase i, (if j ∈ A then r t j else 1 - r t j)
      else 0)
    · refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hA : A ∈ 𝒜 <;> simp [hA]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hA : A ∈ 𝒜
      · by_cases hi : i ∈ A <;> simp [hA, hi]
      · simp [hA]
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_partial_biasedWeight_eq_coordInf (r t) h𝒜 i]

/-- Generalized Margulis–Russo formula in `deriv` form along a coordinatewise differentiable curve
$\mathbf{r} : \mathbb{R} \to \iota \to \mathbb{R}$. -/
theorem deriv_biasedMeasure_of_isUpperSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) {r : ℝ → ι → ℝ} {t : ℝ}
    (hr : ∀ i, DifferentiableAt ℝ (fun s ↦ r s i) t) :
    deriv (fun s ↦ biasedMeasure (r s) 𝒜) t =
      ∑ i : ι, deriv (fun s ↦ r s i) t * coordInf (r t) 𝒜 i :=
  (hasDerivAt_biasedMeasure_of_isUpperSet h𝒜 fun i ↦ (hr i).hasDerivAt).deriv

/-! ### Conditional-Variance Efron–Stein Inequality -/

/-- Leave-one-out coordinate sub-$\sigma$-algebra on $\Omega$ generated by the random vector
$\mathbf{X}_{-i} = (X_j)_{j \neq i}$. -/
@[instance_reducible]
def sigmaAlgebraWithout {Ω ι : Type*} {α : ι → Type*} [∀ j, MeasurableSpace (α j)]
    (X : ∀ j, Ω → α j) (i : ι) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (j : {j : ι // j ≠ i}) ↦ X j.1 ω) inferInstance

/-- Definitional expansion of `sigmaAlgebraWithout` as a pullback $\sigma$-algebra. -/
theorem sigmaAlgebraWithout_def {Ω ι : Type*} {α : ι → Type*} [∀ j, MeasurableSpace (α j)]
    (X : ∀ j, Ω → α j) (i : ι) :
    sigmaAlgebraWithout X i =
      MeasurableSpace.comap (fun ω (j : {j : ι // j ≠ i}) ↦ X j.1 ω) inferInstance := by rfl

private lemma sigmaAlgebraWithout_le {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {α : ι → Type*}
    [∀ j, MeasurableSpace (α j)] {X : ∀ j, Ω → α j} (hX : ∀ j, Measurable (X j)) (i : ι) :
    sigmaAlgebraWithout X i ≤ mΩ := by
  rw [sigmaAlgebraWithout_def]
  exact (measurable_pi_iff.2 fun j ↦ hX j.1).comap_le

private lemma measurePreserving_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, MeasurableSpace (α j)] (μ : ∀ j, Measure (α j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ι) :
    MeasurePreserving (fun p : (∀ j, α j) × α i ↦ Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hmeas : Measurable (fun p : (∀ j, α j) × α i ↦ Function.update p.1 i p.2) := by
    refine measurable_pi_iff.2 fun k ↦ ?_
    rcases eq_or_ne k i with rfl | hk
    · simpa using measurable_snd
    · convert (measurable_pi_apply k).comp (measurable_fst (α := ∀ j, α j) (β := α i)) using 1
      ext p
      simp [Function.update_of_ne hk]
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  have hpre : (fun p : (∀ j, α j) × α i ↦ Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    refine ⟨fun h ↦ ⟨fun k ↦ ?_, by simpa using h i⟩, fun ⟨hx, hy⟩ k ↦ ?_⟩
    · rcases eq_or_ne k i with rfl | hk
      · simp
      · simpa [Function.update_of_ne hk] using h k
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hy
      · simpa [Function.update_of_ne hk] using hx k
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]

private lemma condExp_sigmaAlgebraWithout_ae_eq {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [Finite ι] [DecidableEq ι] {α : ι → Type*} [∀ j, MeasurableSpace (α j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ j, Ω → α j}
    (hX : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    {g : (∀ j, α j) → ℝ} (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (fun j ↦ X j ω)) P) (i : ι) :
    P[fun ω ↦ g (fun j ↦ X j ω) | sigmaAlgebraWithout X i] =ᵐ[P]
      fun ω ↦ ∫ y, g (Function.update (fun j ↦ X j ω) i y) ∂(P.map (X i)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let μ : ∀ j, Measure (α j) := fun j ↦ P.map (X j)
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
  let Φ : Ω → ∀ j, α j := fun ω j ↦ X j ω
  have hΦ : Measurable Φ := measurable_pi_iff.2 hX
  have hmap : P.map Φ = Measure.pi μ := hindep.map_fun_eq_pi_map fun j ↦ (hX j).aemeasurable
  have hg_pi : Integrable g (Measure.pi μ) := by
    rw [← hmap]
    exact (integrable_map_measure hg.aestronglyMeasurable hΦ.aemeasurable).2 hg_int
  have hmp := measurePreserving_update_pi μ i
  let G : (∀ j, α j) → ℝ := fun x ↦ ∫ y, g (Function.update x i y) ∂(μ i)
  have hG_sm : StronglyMeasurable G :=
    (hg.comp hmp.measurable).stronglyMeasurable.integral_prod_right'
  have hg_prod : Integrable (fun p : (∀ k, α k) × α i ↦ g (Function.update p.1 i p.2))
      ((Measure.pi μ).prod (μ i)) :=
    (integrable_map_measure hg.aestronglyMeasurable hmp.measurable.aemeasurable).1
      (hmp.map_eq.symm ▸ hg_pi)
  have hG_pi : Integrable G (Measure.pi μ) := hg_prod.integral_prod_left
  have hG_P : Integrable (fun ω ↦ G (Φ ω)) P := by
    have h1 : Integrable G (P.map Φ) := hmap.symm ▸ hG_pi
    exact (integrable_map_measure hG_sm.aestronglyMeasurable hΦ.aemeasurable).1 h1
  have hne : Nonempty Ω := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hu : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.2 hemp
    have h1 : P Set.univ = 1 := measure_univ
    rw [hu, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  let W : Ω → ∀ j : {j : ι // j ≠ i}, α j.1 := fun ω j ↦ X j.1 ω
  let liftW : (∀ j : {j : ι // j ≠ i}, α j.1) → ∀ k, α k :=
    fun w k ↦ if hk : k = i then hk ▸ X i ω₀ else w ⟨k, hk⟩
  have hlift_meas : Measurable liftW := by
    refine measurable_pi_iff.2 fun k ↦ ?_
    rcases eq_or_ne k i with rfl | hk
    · simp [liftW]
    · simpa [liftW, hk] using measurable_pi_apply (⟨k, hk⟩ : {j : ι // j ≠ i})
  have hGW_eq : (fun ω ↦ G (Φ ω)) = (G ∘ liftW) ∘ W := by
    ext ω
    dsimp [G, Φ, W, Function.comp]
    congr 1
    ext y
    congr 1
    ext k
    rcases eq_or_ne k i with rfl | hk
    · simp [liftW]
    · simp [liftW, hk]
  have hGW_sm : StronglyMeasurable[sigmaAlgebraWithout X i] (fun ω ↦ G (Φ ω)) := by
    rw [hGW_eq, sigmaAlgebraWithout_def]
    exact (hG_sm.comp_measurable hlift_meas).comp_measurable (comap_measurable W)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (sigmaAlgebraWithout_le hX i) hg_int
    (fun s _ _ ↦ hG_P.integrableOn) (fun s hs _ ↦ ?_) hGW_sm.aestronglyMeasurable
  rw [sigmaAlgebraWithout_def] at hs
  obtain ⟨E, hE, rfl⟩ := hs
  let πW : (∀ k, α k) → ∀ j : {j : ι // j ≠ i}, α j.1 := fun x j ↦ x j.1
  have hπW : Measurable πW := measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1
  let B : Set (∀ k, α k) := πW ⁻¹' E
  have hB : MeasurableSet B := hE.preimage hπW
  have hpreB : W ⁻¹' E = Φ ⁻¹' B := rfl
  rw [hpreB, ← integral_indicator (hB.preimage hΦ), ← integral_indicator (hB.preimage hΦ)]
  have hindG : (Φ ⁻¹' B).indicator (fun ω ↦ G (Φ ω)) = fun ω ↦ B.indicator G (Φ ω) := by
    ext ω; by_cases hω : Φ ω ∈ B <;> simp [hω]
  have hindg : (Φ ⁻¹' B).indicator (fun ω ↦ g (Φ ω)) = fun ω ↦ B.indicator g (Φ ω) := by
    ext ω; by_cases hω : Φ ω ∈ B <;> simp [hω]
  rw [hindG, hindg,
    ← integral_map hΦ.aemeasurable (hG_sm.measurable.indicator hB).aestronglyMeasurable,
    ← integral_map hΦ.aemeasurable (hg.indicator hB).aestronglyMeasurable, hmap]
  have hgB : Integrable (B.indicator g) (Measure.pi μ) := hg_pi.indicator hB
  have hgBU : Integrable (fun p : (∀ k, α k) × α i ↦ B.indicator g (Function.update p.1 i p.2))
      ((Measure.pi μ).prod (μ i)) :=
    (integrable_map_measure (hg.indicator hB).aestronglyMeasurable hmp.measurable.aemeasurable).1
      (hmp.map_eq.symm ▸ hgB)
  have hmap_int : ∫ x, B.indicator g x ∂Measure.pi μ =
      ∫ p, B.indicator g (Function.update p.1 i p.2) ∂((Measure.pi μ).prod (μ i)) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (hg.indicator hB).aestronglyMeasurable
  rw [hmap_int, integral_prod _ hgBU]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hmemB : ∀ y : α i, Function.update x i y ∈ B ↔ x ∈ B := fun y ↦ by
    have hπeq : πW (Function.update x i y) = πW x := by
      ext ⟨j, hj⟩
      simp [πW, Function.update_of_ne hj]
    simp [B, hπeq]
  by_cases hx : x ∈ B
  · simp [hx, hmemB, G]
  · simp [hx, hmemB]

/-- Conditional-variance Efron–Stein inequality: for independent random variables $(X_j)_{j \in
\iota}$ on a probability space $(\Omega, P)$ and a measurable function $f$ with
$Z = f(\mathbf{X}) \in L^2(P)$, the variance of $Z$ is at most
$\sum_{i \in \iota} \mathbb{E}[\mathrm{Var}(Z \mid \mathbf{X}_{-i})]$. -/
theorem variance_le_sum_integral_condVar {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ j, Ω → α j} (hX : ∀ j, Measurable (X j)) (hindep : iIndepFun X P)
    {f : (∀ j, α j) → ℝ} (hf : Measurable f)
    (hL : MemLp (fun ω ↦ f (fun j ↦ X j ω)) 2 P) :
    Var[fun ω ↦ f (fun j ↦ X j ω); P] ≤
      ∑ i : ι, ∫ ω, Var[fun ω' ↦ f (fun j ↦ X j ω'); P | sigmaAlgebraWithout X i] ω ∂P := by
  classical
  let μ : ∀ j, Measure (α j) := fun j ↦ P.map (X j)
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
  let Φ : Ω → ∀ j, α j := fun ω j ↦ X j ω
  have hΦ : Measurable Φ := measurable_pi_iff.2 hX
  have hmap : P.map Φ = Measure.pi μ := hindep.map_fun_eq_pi_map fun j ↦ (hX j).aemeasurable
  have hL_pi : MemLp f 2 (Measure.pi μ) := by
    rw [← hmap]
    exact (memLp_map_measure_iff hf.aestronglyMeasurable hΦ.aemeasurable).2 hL
  have hvar_eq : Var[fun ω ↦ f (Φ ω); P] = Var[f; Measure.pi μ] := by
    rw [← hmap]
    exact (variance_map hf.aemeasurable hΦ.aemeasurable).symm
  let Z : Ω → ℝ := fun ω ↦ f (Φ ω)
  have hterm : ∀ i : ι,
      ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ =
        ENNReal.ofReal (∫ ω, Var[Z; P | sigmaAlgebraWithout X i] ω ∂P) := by
    intro i
    have hm : sigmaAlgebraWithout X i ≤ mΩ := sigmaAlgebraWithout_le hX i
    have hmp := measurePreserving_update_pi μ i
    let G : (∀ j, α j) → ℝ := fun x ↦ ∫ y, f (Function.update x i y) ∂(μ i)
    have hG_meas : Measurable G :=
      (hf.comp hmp.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hG_idem : ∀ (x : ∀ j, α j) (y : α i), G (Function.update x i y) = G x := by
      intro x y
      simp [G]
    have hce := condExp_sigmaAlgebraWithout_ae_eq hX hindep hf (hL.integrable one_le_two) i
    have hZsub_L2 : MemLp (Z - P[Z | sigmaAlgebraWithout X i]) 2 P :=
      hL.sub (MemLp.condExp (m := sigmaAlgebraWithout X i) one_le_two hL)
    have hZsub_int : Integrable ((Z - P[Z | sigmaAlgebraWithout X i]) ^ 2) P :=
      hZsub_L2.integrable_sq
    have hcondVar_int : ∫ ω, Var[Z; P | sigmaAlgebraWithout X i] ω ∂P =
        ∫ ω, (Z ω - G (Φ ω)) ^ 2 ∂P := by
      have huniv := setIntegral_condVar (hm := hm) hZsub_int MeasurableSet.univ
      simp only [Measure.restrict_univ] at huniv
      rw [huniv]
      refine integral_congr_ae ?_
      filter_upwards [hce] with ω hω
      simp [Z, Φ, G, μ, hω]
    have hFG_int : Integrable (fun ω ↦ (Z ω - G (Φ ω)) ^ 2) P := by
      refine hZsub_int.congr ?_
      filter_upwards [hce] with ω hω
      simp [Z, Φ, G, μ, hω]
    have hφ_meas : Measurable (fun x : ∀ j, α j ↦ ENNReal.ofReal ((f x - G x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hf.sub hG_meas).pow_const 2)
    have hnorm_sq : ∀ a : ℝ, ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := fun a ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]
    calc ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ
        = ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (Function.update x i y) - G x) ^ 2) ∂(μ i)
            ∂Measure.pi μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [evariance]
          exact lintegral_congr fun y ↦ hnorm_sq _
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal
            ((f (Function.update x i y) - G (Function.update x i y)) ^ 2) ∂(μ i)
            ∂Measure.pi μ := by
          simp_rw [hG_idem]
      _ = ∫⁻ p, ENNReal.ofReal
            ((f (Function.update p.1 i p.2) - G (Function.update p.1 i p.2)) ^ 2)
            ∂((Measure.pi μ).prod (μ i)) :=
          (lintegral_prod _ (hφ_meas.comp hmp.measurable).aemeasurable).symm
      _ = ∫⁻ x, ENNReal.ofReal ((f x - G x) ^ 2) ∂Measure.pi μ := by
          conv_rhs => rw [← hmp.map_eq]
          exact (lintegral_map hφ_meas hmp.measurable).symm
      _ = ∫⁻ ω, ENNReal.ofReal ((Z ω - G (Φ ω)) ^ 2) ∂P := by
          rw [← hmap, lintegral_map hφ_meas hΦ]
      _ = ENNReal.ofReal (∫ ω, (Z ω - G (Φ ω)) ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hFG_int (.of_forall fun _ ↦ sq_nonneg _)).symm
      _ = ENNReal.ofReal (∫ ω, Var[Z; P | sigmaAlgebraWithout X i] ω ∂P) := by
          rw [hcondVar_int]
  have hnonneg : ∀ i : ι, 0 ≤ ∫ ω, Var[Z; P | sigmaAlgebraWithout X i] ω ∂P := by
    intro i
    have hm : sigmaAlgebraWithout X i ≤ mΩ := sigmaAlgebraWithout_le hX i
    have hZsub_int : Integrable ((Z - P[Z | sigmaAlgebraWithout X i]) ^ 2) P :=
      (hL.sub (MemLp.condExp (m := sigmaAlgebraWithout X i) one_le_two hL)).integrable_sq
    have huniv := setIntegral_condVar (hm := hm) hZsub_int MeasurableSet.univ
    simp only [Measure.restrict_univ] at huniv
    rw [huniv]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hev : evariance f (Measure.pi μ) ≤
      ENNReal.ofReal (∑ i : ι, ∫ ω, Var[Z; P | sigmaAlgebraWithout X i] ω ∂P) :=
    (TauCeti.Probability.efronStein μ hf hL_pi).trans_eq
      ((Finset.sum_congr rfl fun i _ ↦ hterm i).trans
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg i).symm)
  rw [hvar_eq]
  exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun i _ ↦ hnonneg i) hev

/-! ### Biased Total-Influence Variance Bound -/

private lemma integral_bernoulliMeasure_bool (q : unitInterval) (h : Bool → ℝ) :
    ∫ b, h b ∂bernoulliMeasure true false q =
      (1 - (q : ℝ)) * h false + (q : ℝ) * h true := by
  rw [integral_countable Integrable.of_finite, tsum_fintype, Fintype.sum_bool]
  have ht : (bernoulliMeasure true false q).real {true} = (q : ℝ) := by
    rw [measureReal_def,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
    simp
  have hf : (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) := by
    rw [measureReal_def,
      bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl]
    simp
  rw [ht, hf, smul_eq_mul, smul_eq_mul, add_comm]

/-- Biased variance-influence inequality: for $\mathbf{p} \in (0, 1)^\iota$ and an increasing
family $\mathcal{A} \subseteq 2^\iota$,
$\mu_{\mathbf{p}}(\mathcal{A}) (1 - \mu_{\mathbf{p}}(\mathcal{A})) \le
\sum_{i \in \iota} p_i (1 - p_i) I_i^{\mathbf{p}}(\mathcal{A})$. -/
theorem biasedMeasure_mul_one_sub_le_sum_coordInf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    biasedMeasure p 𝒜 * (1 - biasedMeasure p 𝒜) ≤
      ∑ i : ι, p i * (1 - p i) * coordInf p 𝒜 i := by
  classical
  let pI : ι → unitInterval := fun i ↦ ⟨p i, (hp i).1.le, (hp i).2.le⟩
  let P : Measure (ι → Bool) := bernoulliProdMeasure pI
  let X : ι → (ι → Bool) → Bool := fun j ω ↦ ω j
  let f : (ι → Bool) → ℝ := fun ω ↦ if boolToFinset ω ∈ 𝒜 then 1 else 0
  have hX : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun X P := iIndepFun_eval_bernoulliProdMeasure pI
  have hf : Measurable f := by
    intro s _
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  have hL : MemLp f 2 P :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      dsimp [f]; split_ifs <;> norm_num)
  have hf_sq : f ^ 2 = f := by
    ext ω; dsimp [f]; split_ifs <;> norm_num
  have hf_int : ∫ ω, f ω ∂P = biasedMeasure p 𝒜 := by
    have h1 := integral_bernoulliProdMeasure_boolToFinset pI
      (fun A : Finset ι ↦ if A ∈ 𝒜 then (1 : ℝ) else 0)
    change ∫ ω, f ω ∂P = ∑ A : Finset ι, biasedWeight p A * (if A ∈ 𝒜 then 1 else 0) at h1
    rw [h1, biasedMeasure_def]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : A ∈ 𝒜 <;> simp [hA]
  have hvar : Var[f; P] = biasedMeasure p 𝒜 * (1 - biasedMeasure p 𝒜) := by
    rw [variance_eq_sub hL, hf_sq]
    change (∫ ω, f ω ∂P) - (∫ ω, f ω ∂P) ^ 2 = _
    rw [hf_int]
    ring
  have hes := variance_le_sum_integral_condVar hX hindep hf hL
  change Var[f; P] ≤ ∑ i : ι, ∫ ω, Var[f; P | sigmaAlgebraWithout X i] ω ∂P at hes
  rw [hvar] at hes
  refine hes.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hm : sigmaAlgebraWithout X i ≤ MeasurableSpace.pi := sigmaAlgebraWithout_le hX i
  have hce := condExp_sigmaAlgebraWithout_ae_eq hX hindep hf (hL.integrable one_le_two) i
  change P[f | sigmaAlgebraWithout X i] =ᵐ[P]
    fun ω ↦ ∫ y, f (Function.update ω i y) ∂(P.map (X i)) at hce
  have hcv := condVar_ae_eq_condExp_sq_sub_sq_condExp hm hL
  rw [hf_sq] at hcv
  have hcv_eq : Var[f; P | sigmaAlgebraWithout X i] =ᵐ[P]
      fun ω ↦ p i * (1 - p i) *
        if eraseCoord i (boolToFinset ω) ∈ sectionPresent 𝒜 i \ sectionAbsent 𝒜 i
        then (1 : ℝ) else 0 := by
    filter_upwards [hcv, hce] with ω hωv hωe
    dsimp [Pi.sub_apply, Pi.pow_apply] at hωv
    rw [hωv, hωe]
    have hmap_i : P.map (X i) = bernoulliMeasure true false (pI i) :=
      map_eval_bernoulliProdMeasure pI i
    rw [hmap_i, integral_bernoulliMeasure_bool]
    change ((1 - p i) * f (Function.update ω i false) + p i * f (Function.update ω i true)) -
      ((1 - p i) * f (Function.update ω i false) + p i * f (Function.update ω i true)) ^ 2 = _
    let S := eraseCoord i (boolToFinset ω)
    have hbf_false : boolToFinset (Function.update ω i false) = embedWithout i S := by
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp
      · simp [S, hk]
    have hbf_true : boolToFinset (Function.update ω i true) = insert i (embedWithout i S) := by
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp
      · simp [S, hk]
    have hf0 : f (Function.update ω i false) = if S ∈ sectionAbsent 𝒜 i then 1 else 0 := by
      simp [f, hbf_false]
    have hf1 : f (Function.update ω i true) = if S ∈ sectionPresent 𝒜 i then 1 else 0 := by
      simp [f, hbf_true]
    change _ = p i * (1 - p i) *
      if S ∈ sectionPresent 𝒜 i \ sectionAbsent 𝒜 i then (1 : ℝ) else 0
    rw [hf0, hf1]
    by_cases hpres : S ∈ sectionPresent 𝒜 i
    · by_cases habs : S ∈ sectionAbsent 𝒜 i
      · simp only [Set.mem_sdiff, hpres, habs, not_true_eq_false, and_false, ↓reduceIte]
        ring
      · simp only [Set.mem_sdiff, hpres, habs, not_false_eq_true, and_self, ↓reduceIte]
        ring
    · have habs : S ∉ sectionAbsent 𝒜 i :=
        fun h ↦ hpres (sectionAbsent_subset_sectionPresent h𝒜 i h)
      simp only [Set.mem_sdiff, hpres, habs, false_and, ↓reduceIte]
      ring
  rw [integral_congr_ae hcv_eq]
  let gA : Finset ι → ℝ := fun A ↦
    p i * (1 - p i) *
      if eraseCoord i A ∈ sectionPresent 𝒜 i \ sectionAbsent 𝒜 i then (1 : ℝ) else 0
  have hint_eq := integral_bernoulliProdMeasure_boolToFinset pI gA
  change (∫ ω, p i * (1 - p i) *
      (if eraseCoord i (boolToFinset ω) ∈ sectionPresent 𝒜 i \ sectionAbsent 𝒜 i
        then (1 : ℝ) else 0) ∂P) =
    ∑ A : Finset ι, biasedWeight p A * gA A at hint_eq
  rw [hint_eq]
  let D : Set (Finset ι) := {A | eraseCoord i A ∈ sectionPresent 𝒜 i \ sectionAbsent 𝒜 i}
  have hsumD : (∑ A : Finset ι, biasedWeight p A * gA A) =
      p i * (1 - p i) * biasedMeasure p D := by
    rw [biasedMeasure_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hD : eraseCoord i A ∈ sectionPresent 𝒜 i \ sectionAbsent 𝒜 i
    · simp only [D, gA, Set.mem_ofPred_eq, hD, ↓reduceIte, mul_one]
      ring
    · simp only [D, gA, Set.mem_ofPred_eq, hD, ↓reduceIte, mul_zero]
  have hsecAbs : sectionAbsent D i = sectionPresent 𝒜 i \ sectionAbsent 𝒜 i := by
    ext S
    simp [D]
  have hsecPres : sectionPresent D i = sectionPresent 𝒜 i \ sectionAbsent 𝒜 i := by
    ext S
    simp [D]
  rw [hsumD, biasedMeasure_eq_add_sections p D i, hsecAbs, hsecPres,
    coordInf_eq_section_diff p h𝒜 i]
  ring

/-! ### Coordinate Odds Ratios and Minimum Odds Ratio -/

/-- Coordinate odds-ratio parameter $K_i = \frac{(1 - p_i)(1 - q_i)}{p_i q_i}$. -/
def coordOddsRatio {ι : Type*} (p q : ι → ℝ) (i : ι) : ℝ :=
  (1 - p i) * (1 - q i) / (p i * q i)

/-- Definitional expansion of `coordOddsRatio` as a function of the coordinate index. -/
theorem coordOddsRatio_def {ι : Type*} (p q : ι → ℝ) :
    coordOddsRatio p q = fun i ↦ (1 - p i) * (1 - q i) / (p i * q i) := by rfl

/-- Evaluation of `coordOddsRatio p q` at coordinate $i$. -/
@[simp, grind =] theorem coordOddsRatio_apply {ι : Type*} (p q : ι → ℝ) (i : ι) :
    coordOddsRatio p q i = (1 - p i) * (1 - q i) / (p i * q i) := by rfl

/-- Minimum coordinate odds ratio $K = \min_{i \in \iota} K_i$ over a nonempty finite index
type. -/
def minOddsRatio {ι : Type*} [Fintype ι] [Nonempty ι] (p q : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (coordOddsRatio p q)

/-- Definitional expansion of `minOddsRatio` as `Finset.univ.inf'`. -/
theorem minOddsRatio_def {ι : Type*} [Fintype ι] [Nonempty ι] (p q : ι → ℝ) :
    minOddsRatio p q = Finset.univ.inf' Finset.univ_nonempty (coordOddsRatio p q) := by rfl

/-- `minOddsRatio p q` is bounded above by every coordinate odds ratio `coordOddsRatio p q i`. -/
theorem minOddsRatio_le {ι : Type*} [Fintype ι] [Nonempty ι] (p q : ι → ℝ) (i : ι) :
    minOddsRatio p q ≤ coordOddsRatio p q i :=
  Finset.inf'_le (coordOddsRatio p q) (Finset.mem_univ i)

/-- Attainment of `minOddsRatio p q` at some coordinate $j \in \iota$. -/
theorem exists_coordOddsRatio_eq_minOddsRatio {ι : Type*} [Fintype ι] [Nonempty ι]
    (p q : ι → ℝ) :
    ∃ j : ι, coordOddsRatio p q j = minOddsRatio p q := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (coordOddsRatio p q)
  exact ⟨j, hj.symm⟩

/-- Strict lower bound $1 < K_i$ whenever $p_i, q_i \in (0, 1)$ satisfy $p_i + q_i < 1$. -/
theorem one_lt_coordOddsRatio {ι : Type*} {p q : ι → ℝ} {i : ι}
    (hp : p i ∈ Set.Ioo 0 1) (hq : q i ∈ Set.Ioo 0 1) (hpq : p i + q i < 1) :
    1 < coordOddsRatio p q i := by
  rw [coordOddsRatio_apply, one_lt_div (mul_pos hp.1 hq.1)]
  nlinarith

/-- Strict lower bound $1 < K$ whenever $p_i, q_i \in (0, 1)$ satisfy $p_i + q_i < 1$ for every
coordinate $i$. -/
theorem one_lt_minOddsRatio {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (hq : ∀ i, q i ∈ Set.Ioo 0 1) (hpq : ∀ i, p i + q i < 1) :
    1 < minOddsRatio p q := by
  rw [minOddsRatio_def, Finset.lt_inf'_iff]
  intro i _
  exact one_lt_coordOddsRatio (hp i) (hq i) (hpq i)

/-! ### Log-Odds Comparison Inequality -/

/-- Log-odds odds-ratio inequality under $p_i + q_i < 1$: for $\mathbf{p}, \mathbf{q} \in
(0, 1)^\iota$ with $p_i + q_i < 1$ and an increasing family $\mathcal{A} \subseteq 2^\iota$
satisfying $0 < \mu_{\mathbf{p}}(\mathcal{A}) < 1$,
$K \frac{\mu_{\mathbf{p}}(\mathcal{A})}{1 - \mu_{\mathbf{p}}(\mathcal{A})} \le
\frac{\mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})}{1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})}$. -/
theorem odds_ge_mul_minOddsRatio_of_add_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (hpq : ∀ i, p i + q i < 1) {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜)
    (hα0 : 0 < biasedMeasure p 𝒜) (hα1 : biasedMeasure p 𝒜 < 1) :
    minOddsRatio p q * (biasedMeasure p 𝒜 / (1 - biasedMeasure p 𝒜)) ≤
      biasedMeasure (complVec q) 𝒜 / (1 - biasedMeasure (complVec q) 𝒜) := by
  classical
  have h𝒜_ne_emp : 𝒜 ≠ ∅ := fun h ↦ by simp [h] at hα0
  have h𝒜_ne_univ : 𝒜 ≠ Set.univ := fun h ↦ by simp [h] at hα1
  let K := minOddsRatio p q
  have hK1 : 1 < K := one_lt_minOddsRatio hp hq hpq
  have hK_pos : 0 < K := by linarith
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK1
  have hKi1 : ∀ i, 1 < coordOddsRatio p q i :=
    fun i ↦ one_lt_coordOddsRatio (hp i) (hq i) (hpq i)
  have hKi_pos : ∀ i, 0 < coordOddsRatio p q i := fun i ↦ by linarith [hKi1 i]
  let R : ℝ → ι → ℝ := fun t i ↦ (p i / (1 - p i)) * (coordOddsRatio p q i) ^ t
  let s : ℝ → ι → ℝ := fun t i ↦ R t i / (1 + R t i)
  have hR_pos : ∀ t i, 0 < R t i := fun t i ↦
    mul_pos (div_pos (hp i).1 (sub_pos.mpr (hp i).2)) (Real.rpow_pos_of_pos (hKi_pos i) t)
  have hs_mem : ∀ t i, s t i ∈ Set.Ioo 0 1 := fun t i ↦ by
    have hR := hR_pos t i
    exact ⟨div_pos hR (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hs0 : s 0 = p := by
    ext i
    have hp1 : 1 - p i ≠ 0 := sub_ne_zero.mpr (hp i).2.ne'
    dsimp [s, R]
    rw [Real.rpow_zero, mul_one]
    field_simp [hp1]
    ring
  have hs1 : s 1 = complVec q := by
    ext i
    have hp0 : p i ≠ 0 := (hp i).1.ne'
    have hp1 : 1 - p i ≠ 0 := sub_ne_zero.mpr (hp i).2.ne'
    have hq0 : q i ≠ 0 := (hq i).1.ne'
    dsimp [s, R]
    rw [Real.rpow_one, coordOddsRatio_apply, complVec_apply]
    field_simp [hp0, hp1, hq0]
    ring
  have hs_deriv : ∀ t i, HasDerivAt (fun u ↦ s u i)
      (Real.log (coordOddsRatio p q i) * s t i * (1 - s t i)) t := by
    intro t i
    have hR_deriv : HasDerivAt (fun u ↦ R u i)
        (R t i * Real.log (coordOddsRatio p q i)) t := by
      have hpow : HasDerivAt (fun u : ℝ ↦ (coordOddsRatio p q i) ^ u)
          ((coordOddsRatio p q i) ^ t * Real.log (coordOddsRatio p q i)) t := by
        convert (hasDerivAt_id' t).const_rpow (hKi_pos i) using 1
        ring
      convert hpow.const_mul (p i / (1 - p i)) using 1
      dsimp [R]
      ring
    have hden_ne : 1 + R t i ≠ 0 := by linarith [hR_pos t i]
    have hdiv := hR_deriv.div ((hasDerivAt_const t (1 : ℝ)).add hR_deriv) hden_ne
    convert hdiv using 1
    dsimp [s]
    field_simp [hden_ne]
    ring
  let g : ℝ → ℝ := fun t ↦ biasedMeasure (s t) 𝒜
  let g' : ℝ → ℝ := fun t ↦
    ∑ i : ι, (Real.log (coordOddsRatio p q i) * s t i * (1 - s t i)) * coordInf (s t) 𝒜 i
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t :=
    fun t ↦ hasDerivAt_biasedMeasure_of_isUpperSet h𝒜 (hs_deriv t)
  have hg_mem : ∀ t, g t ∈ Set.Ioo 0 1 := by
    intro t
    have hIcc : ∀ i, s t i ∈ Set.Icc 0 1 :=
      fun i ↦ ⟨(hs_mem t i).1.le, (hs_mem t i).2.le⟩
    have h0 : 0 < g t := lt_of_le_of_ne (biasedMeasure_nonneg hIcc 𝒜) fun heq ↦
      h𝒜_ne_emp ((biasedMeasure_eq_zero_iff (hs_mem t)).mp heq.symm)
    have h1 : g t < 1 := lt_of_le_of_ne (biasedMeasure_le_one hIcc 𝒜) fun heq ↦
      h𝒜_ne_univ ((biasedMeasure_eq_one_iff (hs_mem t)).mp heq)
    exact ⟨h0, h1⟩
  have hg'_bound : ∀ t, Real.log K * (g t * (1 - g t)) ≤ g' t := by
    intro t
    have hIcc : ∀ i, s t i ∈ Set.Icc 0 1 :=
      fun i ↦ ⟨(hs_mem t i).1.le, (hs_mem t i).2.le⟩
    have hes := biasedMeasure_mul_one_sub_le_sum_coordInf (hs_mem t) h𝒜
    calc Real.log K * (g t * (1 - g t))
        ≤ Real.log K * ∑ i : ι, s t i * (1 - s t i) * coordInf (s t) 𝒜 i :=
          mul_le_mul_of_nonneg_left hes hlogK_pos.le
      _ = ∑ i : ι, Real.log K * (s t i * (1 - s t i) * coordInf (s t) 𝒜 i) :=
          Finset.mul_sum _ _ _
      _ ≤ g' t := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlog_le : Real.log K ≤ Real.log (coordOddsRatio p q i) :=
            Real.log_le_log hK_pos (minOddsRatio_le p q i)
          have hnonneg : 0 ≤ s t i * (1 - s t i) * coordInf (s t) 𝒜 i :=
            mul_nonneg (mul_nonneg (hs_mem t i).1.le (sub_nonneg.mpr (hs_mem t i).2.le))
              (coordInf_nonneg hIcc 𝒜 i)
          calc Real.log K * (s t i * (1 - s t i) * coordInf (s t) 𝒜 i)
              ≤ Real.log (coordOddsRatio p q i) *
                  (s t i * (1 - s t i) * coordInf (s t) 𝒜 i) :=
                mul_le_mul_of_nonneg_right hlog_le hnonneg
            _ = (Real.log (coordOddsRatio p q i) * s t i * (1 - s t i)) *
                  coordInf (s t) 𝒜 i := by ring
  let L : ℝ → ℝ := fun t ↦ Real.log (g t / (1 - g t))
  let L' : ℝ → ℝ := fun t ↦ g' t / (g t * (1 - g t))
  have hL_deriv : ∀ t, HasDerivAt L (L' t) t := by
    intro t
    have hgt0 : 0 < g t := (hg_mem t).1
    have hgt1 : 0 < 1 - g t := sub_pos.mpr (hg_mem t).2
    have h1ne : 1 - g t ≠ 0 := hgt1.ne'
    have hgne : g t ≠ 0 := hgt0.ne'
    have hodds_ne : g t / (1 - g t) ≠ 0 := (div_pos hgt0 hgt1).ne'
    have hdiv := (hg_deriv t).div ((hg_deriv t).const_sub 1) h1ne
    have hlog := hdiv.log hodds_ne
    convert hlog using 1
    dsimp [L']
    field_simp [hgne, h1ne]
    ring
  have hL_cont : ContinuousOn L (Set.Icc 0 1) :=
    fun t _ ↦ (hL_deriv t).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope L L' zero_lt_one hL_cont
    (fun t _ ↦ hL_deriv t)
  have hL'c : Real.log K ≤ L' c := by
    have hden_pos : 0 < g c * (1 - g c) :=
      mul_pos (hg_mem c).1 (sub_pos.mpr (hg_mem c).2)
    exact (le_div_iff₀ hden_pos).mpr (hg'_bound c)
  have hdiff : Real.log K ≤ L 1 - L 0 := by
    have hc1 : L' c = L 1 - L 0 := by simpa using hc
    linarith
  have hodds0_pos : 0 < g 0 / (1 - g 0) :=
    div_pos (hg_mem 0).1 (sub_pos.mpr (hg_mem 0).2)
  have hodds1_pos : 0 < g 1 / (1 - g 1) :=
    div_pos (hg_mem 1).1 (sub_pos.mpr (hg_mem 1).2)
  have hlog_le : Real.log (K * (g 0 / (1 - g 0))) ≤ Real.log (g 1 / (1 - g 1)) := by
    rw [Real.log_mul hK_pos.ne' hodds0_pos.ne']
    dsimp [L] at hdiff
    linarith
  have hodds_le : K * (g 0 / (1 - g 0)) ≤ g 1 / (1 - g 1) :=
    (Real.log_le_log_iff (mul_pos hK_pos hodds0_pos) hodds1_pos).mp hlog_le
  simpa [g, hs0, hs1, K] using hodds_le

/-- Rational-envelope comparison inequality $1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A}) \le
h_K(\mu_{\mathbf{p}}(\mathcal{A}))$ for every increasing family $\mathcal{A} \subseteq 2^\iota$
(including $\mu_{\mathbf{p}}(\mathcal{A}) \in \{0, 1\}$) whenever $\mathbf{p}, \mathbf{q} \in
(0, 1)^\iota$ satisfy $p_i + q_i < 1$. -/
theorem one_sub_complVec_le_bellmanUpper_of_add_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 1) (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (hpq : ∀ i, p i + q i < 1) {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    1 - biasedMeasure (complVec q) 𝒜 ≤ bellmanUpper (minOddsRatio p q) (biasedMeasure p 𝒜) := by
  let α := biasedMeasure p 𝒜
  let β := biasedMeasure (complVec q) 𝒜
  let K := minOddsRatio p q
  have hp_icc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hcq_ioo : ∀ i, complVec q i ∈ Set.Ioo 0 1 := fun i ↦ by
    simp only [Set.mem_Ioo, complVec_apply]
    exact ⟨sub_pos.mpr (hq i).2, by linarith [(hq i).1]⟩
  have hcq_icc : ∀ i, complVec q i ∈ Set.Icc 0 1 :=
    fun i ↦ ⟨(hcq_ioo i).1.le, (hcq_ioo i).2.le⟩
  rcases eq_or_lt_of_le (biasedMeasure_nonneg hp_icc 𝒜) with hα0 | hα0
  · have hemp : 𝒜 = ∅ := (biasedMeasure_eq_zero_iff hp).mp hα0.symm
    simp [hemp]
  · rcases eq_or_lt_of_le (biasedMeasure_le_one hp_icc 𝒜) with hα1 | hα1
    · have huniv : 𝒜 = Set.univ := (biasedMeasure_eq_one_iff hp).mp hα1
      simp [huniv]
    · have hK1 : 1 < K := one_lt_minOddsRatio hp hq hpq
      have h𝒜_ne_univ : 𝒜 ≠ Set.univ := fun hu ↦ by simp [hu] at hα1
      have hβ1 : β < 1 := lt_of_le_of_ne (biasedMeasure_le_one hcq_icc 𝒜) fun heq ↦
        h𝒜_ne_univ ((biasedMeasure_eq_one_iff hcq_ioo).mp heq)
      have hodds := odds_ge_mul_minOddsRatio_of_add_lt_one hp hq hpq h𝒜 hα0 hα1
      change K * (α / (1 - α)) ≤ β / (1 - β) at hodds
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      have h1β : 0 < 1 - β := sub_pos.mpr hβ1
      have hcross : K * α * (1 - β) ≤ β * (1 - α) := by
        rw [← mul_div_assoc, div_le_div_iff₀ h1α h1β] at hodds
        exact hodds
      have hden_pos : 0 < 1 + (K - 1) * α := by nlinarith
      rw [bellmanUpper_def, le_div_iff₀ hden_pos]
      have hid : (1 - β) * (1 + (K - 1) * α) =
          (1 - α) + (K * α * (1 - β) - β * (1 - α)) := by ring
      linarith

/-- Log-odds odds-ratio inequality on $(0, 1/2)^\iota$: for $\mathbf{p}, \mathbf{q} \in
(0, 1/2)^\iota$ and an increasing family $\mathcal{A} \subseteq 2^\iota$ satisfying
$0 < \mu_{\mathbf{p}}(\mathcal{A}) < 1$,
$K \frac{\mu_{\mathbf{p}}(\mathcal{A})}{1 - \mu_{\mathbf{p}}(\mathcal{A})} \le
\frac{\mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})}{1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})}$. -/
theorem odds_ge_mul_minOddsRatio {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioo 0 (1 / 2))
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜)
    (hα0 : 0 < biasedMeasure p 𝒜) (hα1 : biasedMeasure p 𝒜 < 1) :
    minOddsRatio p q * (biasedMeasure p 𝒜 / (1 - biasedMeasure p 𝒜)) ≤
      biasedMeasure (complVec q) 𝒜 / (1 - biasedMeasure (complVec q) 𝒜) :=
  odds_ge_mul_minOddsRatio_of_add_lt_one
    (fun i ↦ ⟨(hp i).1, by linarith [(hp i).2]⟩)
    (fun i ↦ ⟨(hq i).1, by linarith [(hq i).2]⟩)
    (fun i ↦ by linarith [(hp i).2, (hq i).2]) h𝒜 hα0 hα1

/-- Rational-envelope comparison inequality $1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A}) \le
h_K(\mu_{\mathbf{p}}(\mathcal{A}))$ for every increasing family $\mathcal{A} \subseteq 2^\iota$
and weight vectors $\mathbf{p}, \mathbf{q} \in (0, 1/2)^\iota$. -/
theorem one_sub_complVec_le_bellmanUpper {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioo 0 (1 / 2))
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    1 - biasedMeasure (complVec q) 𝒜 ≤ bellmanUpper (minOddsRatio p q) (biasedMeasure p 𝒜) :=
  one_sub_complVec_le_bellmanUpper_of_add_lt_one
    (fun i ↦ ⟨(hp i).1, by linarith [(hp i).2]⟩)
    (fun i ↦ ⟨(hq i).1, by linarith [(hq i).2]⟩)
    (fun i ↦ by linarith [(hp i).2, (hq i).2]) h𝒜

/-! ### Range Bounds Relating $d_1 = \max_i p_i q_i$ and $K = \min_i K_i$ -/

private lemma coordSum_eq_one_sub {ι : Type*} {p q : ι → ℝ} {i : ι}
    (hp0 : 0 < p i) (hq0 : 0 < q i) :
    p i + q i = 1 - (coordOddsRatio p q i - 1) * (p i * q i) := by
  have hd : p i * q i ≠ 0 := (mul_pos hp0 hq0).ne'
  have hmul : coordOddsRatio p q i * (p i * q i) = (1 - p i) * (1 - q i) := by
    rw [coordOddsRatio_apply, div_mul_cancel₀ _ hd]
  linarith

private lemma coordProd_le_one_div_one_add_sqrt_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q : ι → ℝ} (i₁ : ι) (hp : p i₁ ∈ Set.Ioo 0 1) (hq : q i₁ ∈ Set.Ioo 0 1)
    (hpq : p i₁ + q i₁ < 1) (hK_pos : 0 < minOddsRatio p q) :
    p i₁ * q i₁ ≤ 1 / (1 + Real.sqrt (minOddsRatio p q)) ^ 2 := by
  have hsum := coordSum_eq_one_sub hp.1 hq.1
  let d₁ := p i₁ * q i₁
  have hd₁_pos : 0 < d₁ := mul_pos hp.1 hq.1
  let x := Real.sqrt d₁
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hd₁_pos
  have hx_sq : x ^ 2 = d₁ := Real.sq_sqrt hd₁_pos.le
  have hamgm : 2 * x ≤ p i₁ + q i₁ := by
    have hsq : 0 ≤ (Real.sqrt (p i₁) - Real.sqrt (q i₁)) ^ 2 := sq_nonneg _
    have hmul_sqrt : Real.sqrt (p i₁) * Real.sqrt (q i₁) = x :=
      (Real.sqrt_mul hp.1.le (q i₁)).symm
    have hp_sq : Real.sqrt (p i₁) ^ 2 = p i₁ := Real.sq_sqrt hp.1.le
    have hq_sq : Real.sqrt (q i₁) ^ 2 = q i₁ := Real.sq_sqrt hq.1.le
    nlinarith
  let K₁ := coordOddsRatio p q i₁
  have hK₁_gt : 1 < K₁ := one_lt_coordOddsRatio hp hq hpq
  have hquad : 0 ≤ 1 - 2 * x - (K₁ - 1) * x ^ 2 := by
    rw [hx_sq]
    change p i₁ + q i₁ = 1 - (K₁ - 1) * d₁ at hsum
    linarith
  let s₁ := Real.sqrt K₁
  have hs₁_nonneg : 0 ≤ s₁ := Real.sqrt_nonneg K₁
  have hs₁_sq : s₁ ^ 2 = K₁ := Real.sq_sqrt (by linarith)
  have hs₁_gt : 1 < s₁ := by nlinarith
  have hfac : (1 - (1 + s₁) * x) * (1 + (s₁ - 1) * x) = 1 - 2 * x - (K₁ - 1) * x ^ 2 := by
    rw [← hs₁_sq]
    ring
  have hpos_fac : 0 < 1 + (s₁ - 1) * x := by nlinarith
  have hlin : (1 + s₁) * x ≤ 1 := by nlinarith
  have hx_le : x ≤ 1 / (1 + s₁) := by
    have h1s₁ : 0 < 1 + s₁ := by linarith
    rw [le_div_iff₀ h1s₁, mul_comm]
    exact hlin
  have hd₁_le_K₁ : d₁ ≤ 1 / (1 + s₁) ^ 2 := by
    have hsq_le : x ^ 2 ≤ (1 / (1 + s₁)) ^ 2 :=
      pow_le_pow_left₀ hx_pos.le hx_le 2
    simpa [hx_sq, div_pow] using hsq_le
  have hsK_le : Real.sqrt (minOddsRatio p q) ≤ s₁ :=
    Real.sqrt_le_sqrt (minOddsRatio_le p q i₁)
  have hposK : 0 < 1 + Real.sqrt (minOddsRatio p q) := by
    have := Real.sqrt_pos.mpr hK_pos
    linarith
  refine hd₁_le_K₁.trans ?_
  exact one_div_le_one_div_of_le (pow_pos hposK 2) (pow_le_pow_left₀ hposK.le (by linarith) 2)

/-- Strict lower and non-strict upper range bounds
$\frac{1}{2(K + 1)} < p_{i_1} q_{i_1} \le \frac{1}{(1 + \sqrt{K})^2}$ when
$\mathbf{p}, \mathbf{q} \in (0, 1/2)^\iota$ and $i_1$ maximizes $p_i q_i$. -/
theorem max_coordProd_mem_range {ι : Type*} [Fintype ι] [Nonempty ι] {i₁ : ι}
    {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioo 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioo 0 (1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁) :
    1 / (2 * (minOddsRatio p q + 1)) < p i₁ * q i₁ ∧
      p i₁ * q i₁ ≤ 1 / (1 + Real.sqrt (minOddsRatio p q)) ^ 2 := by
  have hp_ioo : ∀ i, p i ∈ Set.Ioo 0 1 := fun i ↦ ⟨(hp i).1, by linarith [(hp i).2]⟩
  have hq_ioo : ∀ i, q i ∈ Set.Ioo 0 1 := fun i ↦ ⟨(hq i).1, by linarith [(hq i).2]⟩
  have hpq : ∀ i, p i + q i < 1 := fun i ↦ by linarith [(hp i).2, (hq i).2]
  have hK1 : 1 < minOddsRatio p q := one_lt_minOddsRatio hp_ioo hq_ioo hpq
  refine ⟨?_, coordProd_le_one_div_one_add_sqrt_sq i₁ (hp_ioo i₁) (hq_ioo i₁) (hpq i₁)
    (by linarith)⟩
  obtain ⟨j, hj⟩ := exists_coordOddsRatio_eq_minOddsRatio p q
  have hsumj := coordSum_eq_one_sub (hp j).1 (hq j).1
  rw [hj] at hsumj
  have hprod_pos : 0 < (1 - 2 * p j) * (1 - 2 * q j) :=
    mul_pos (by linarith [(hp j).2]) (by linarith [(hq j).2])
  have hid : (1 - 2 * p j) * (1 - 2 * q j) =
      -1 + 2 * (minOddsRatio p q + 1) * (p j * q j) := by linarith
  have hden : 0 < 2 * (minOddsRatio p q + 1) := by linarith
  have hlt_j : 1 / (2 * (minOddsRatio p q + 1)) < p j * q j := by
    rw [div_lt_iff₀ hden, mul_comm]
    linarith
  exact hlt_j.trans_le (hd₁ j)

/-- Strict inequality $1 < K$ in the $J = \emptyset$ boundary regime where
$p_i, q_i \in (0, 1/2]$ and no coordinate satisfies $p_i = q_i = 1/2$. -/
theorem one_lt_minOddsRatio_of_mem_Ioc {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hnot : ∀ i, ¬ (p i = 1 / 2 ∧ q i = 1 / 2)) :
    1 < minOddsRatio p q := by
  refine one_lt_minOddsRatio (fun i ↦ ⟨(hp i).1, by linarith [(hp i).2]⟩)
    (fun i ↦ ⟨(hq i).1, by linarith [(hq i).2]⟩) fun i ↦ ?_
  have hle : p i + q i ≤ 1 := by linarith [(hp i).2, (hq i).2]
  refine lt_of_le_of_ne hle fun heq ↦ hnot i ?_
  exact ⟨by linarith [(hp i).2, (hq i).2], by linarith [(hp i).2, (hq i).2]⟩

/-- Closed lower and upper range bounds
$\frac{1}{2(K + 1)} \le p_{i_1} q_{i_1} \le \frac{1}{(1 + \sqrt{K})^2}$ in the $J = \emptyset$
boundary regime where $p_i, q_i \in (0, 1/2]$, no coordinate has $p_i = q_i = 1/2$, and $i_1$
maximizes $p_i q_i$. -/
theorem max_coordProd_mem_closedRange {ι : Type*} [Fintype ι] [Nonempty ι] {i₁ : ι}
    {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hnot : ∀ i, ¬ (p i = 1 / 2 ∧ q i = 1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁) :
    1 / (2 * (minOddsRatio p q + 1)) ≤ p i₁ * q i₁ ∧
      p i₁ * q i₁ ≤ 1 / (1 + Real.sqrt (minOddsRatio p q)) ^ 2 := by
  have hp_ioo : ∀ i, p i ∈ Set.Ioo 0 1 := fun i ↦ ⟨(hp i).1, by linarith [(hp i).2]⟩
  have hq_ioo : ∀ i, q i ∈ Set.Ioo 0 1 := fun i ↦ ⟨(hq i).1, by linarith [(hq i).2]⟩
  have hpq : ∀ i, p i + q i < 1 := fun i ↦ by
    have hle : p i + q i ≤ 1 := by linarith [(hp i).2, (hq i).2]
    exact lt_of_le_of_ne hle fun heq ↦ hnot i
      ⟨by linarith [(hp i).2, (hq i).2], by linarith [(hp i).2, (hq i).2]⟩
  have hK1 : 1 < minOddsRatio p q := one_lt_minOddsRatio hp_ioo hq_ioo hpq
  refine ⟨?_, coordProd_le_one_div_one_add_sqrt_sq i₁ (hp_ioo i₁) (hq_ioo i₁) (hpq i₁)
    (by linarith)⟩
  obtain ⟨j, hj⟩ := exists_coordOddsRatio_eq_minOddsRatio p q
  have hsumj := coordSum_eq_one_sub (hp j).1 (hq j).1
  rw [hj] at hsumj
  have hprod_nonneg : 0 ≤ (1 - 2 * p j) * (1 - 2 * q j) :=
    mul_nonneg (by linarith [(hp j).2]) (by linarith [(hq j).2])
  have hid : (1 - 2 * p j) * (1 - 2 * q j) =
      -1 + 2 * (minOddsRatio p q + 1) * (p j * q j) := by linarith
  have hden : 0 < 2 * (minOddsRatio p q + 1) := by linarith
  have hle_j : 1 / (2 * (minOddsRatio p q + 1)) ≤ p j * q j := by
    rw [div_le_iff₀ hden, mul_comm]
    linarith
  exact hle_j.trans (hd₁ j)

end Papers.arxiv_2607_26871
