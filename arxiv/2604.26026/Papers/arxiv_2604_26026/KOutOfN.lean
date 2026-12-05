module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic Ordering of Dependent Systems under Transformation Models and
   Archimedean Copulas", arXiv:2604.26026, https://arxiv.org/abs/2604.26026. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurOstrowski
public import PaperLib.NumericalAnalysis.FiniteDifference.IteratedForwardDiff
public import PaperLib.Probability.Copula.Archimedean.Multivariate
public import PaperLib.Probability.Copula.Multivariate.OrderStatistics
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2604_26026.TransformModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stochastic Dominance Between `(n - k)`-out-of-`n` Systems

Formalization of Section 3.3 (`general.tex:301-582`) of Arab, Hadjikyriakou, and Oliveira
(`arXiv:2604.26026`): iterated forward-difference identities (`dif_gen`), the `(n - k)`-out-of-`n`
system law and Archimedean CDF (`prop:heterogeneous-n-k`), coordinate partial derivatives and
forward-difference re-indexing (`heterogeneous-derivative`, `heterogeneous-difference`), weak and
strict sign characterizations (`heterogeneous-sign`), coordinatewise stochastic dominance via the
hybrid vector telescope (`thm:heterogeneous-coordinatewise-comparison`), and the 2-out-of-3
exponential-Clayton counterexample to Schur-convexity and Schur-concavity (`fig:f1`).

Note on Corollary `heterogeneous-sign` (`general.tex:470-482`): `d`-monotonicity (`d ≥ k + 3`)
gives only `(-1)^{k+1} ψ^{(k+1)} ≥ 0` on `(0, ∞)`, not strict positivity; unconditional weak sign
agreement holds for all `(k + 3)`-monotone generators (and suffices for
`thm:heterogeneous-coordinatewise-comparison`), while strict `Real.sign` equality holds under
`∀ y > 0, 0 < (-1)^{k+1} ψ^{(k+1)}(y)`.
-/

public section

namespace Papers.arxiv_2604_26026

open Filter Majorization MeasureTheory ProbabilityTheory Set TauCeti
open scoped Topology

/-! ### 1. Lemma `dif_gen`: Iterated Forward-Difference Identities -/

/-- **Lemma (`dif_gen`, `eq:FD-expansion`, `general.tex:306-314`)**: alternating subset-sum
expansion of the `m`-fold iterated forward difference `Δ_{h_0, ..., h_{m-1}} g(a)`. -/
theorem iterForwardDiff_expansion_eq {m : ℕ} (h : Fin m → ℝ) (g : ℝ → ℝ) (a : ℝ) :
    FiniteDifference.iterForwardDiff h g a =
      ∑ L : Finset (Fin m), (-1 : ℝ) ^ (m - L.card) * g (a + ∑ r ∈ L, h r) :=
  FiniteDifference.iterForwardDiff_eq_sum_powerset_real h g a

/-- **Lemma (`dif_gen`, `eq:FD-integral`, `general.tex:306-318`)**: iterated box-integral
representation of `Δ_{h_0, ..., h_{m-1}} g(a)` for a `C^m` function `g` on an open set `s`
containing `[a, a + ∑ i, h i]`. -/
theorem iterForwardDiff_integral_eq {m : ℕ} {h : Fin m → ℝ} {g : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsub : Set.Icc a (a + ∑ i, h i) ⊆ s) (hh : ∀ i, 0 ≤ h i)
    (hg : ContDiffOn ℝ m g s) :
    FiniteDifference.iterForwardDiff h g a =
      ∫ u in Set.pi Set.univ (fun i : Fin m ↦ Set.Ioc (0 : ℝ) (h i)),
        iteratedDeriv m g (a + ∑ i, u i) :=
  FiniteDifference.iterForwardDiff_eq_setIntegral_pi_Ioc hs hsub hh hg

/-! ### 2. `(n - k)`-out-of-`n` System Lifetime Law and Archimedean CDF -/

/-- The lifetime probability law of an `(n - k)`-out-of-`n` system `X_{n-k:n}` (`1 ≤ k ≤ n - 1`)
with component marginals `μ` coupled by the Archimedean copula `ψ` (`prop:heterogeneous-n-k`). -/
noncomputable def kOutOfNSystemLaw {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) : Measure ℝ :=
  have : NeZero n := ⟨by omega⟩
  ((MultivariateCopula.ofArchimedean n ψ hψ).jointLaw μ).map
    (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩)

/-- Definitional unfolding of `kOutOfNSystemLaw`. -/
theorem kOutOfNSystemLaw_def {n : ℕ} [NeZero n] (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (ψ : ℝ → ℝ) (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) :
    kOutOfNSystemLaw k hk1 hkn ψ hψ μ =
      ((MultivariateCopula.ofArchimedean n ψ hψ).jointLaw μ).map
        (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩) := (rfl)

/-- `kOutOfNSystemLaw k hk1 hkn ψ hψ μ` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureKOutOfNSystemLaw {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (ψ : ℝ → ℝ) (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) :
    IsProbabilityMeasure (kOutOfNSystemLaw k hk1 hkn ψ hψ μ) := by
  have : NeZero n := ⟨by omega⟩; rw [kOutOfNSystemLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance

/-- General inclusion–exclusion copula formula for the CDF of `kOutOfNSystemLaw`
(`general.tex:371-376`). -/
theorem cdf_kOutOfNSystemLaw_eq_sum {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf (kOutOfNSystemLaw k hk1 hkn ψ hψ μ) x =
      ∑ j ∈ Finset.Icc (n - k) n, (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          (MultivariateCopula.ofArchimedean n ψ hψ) (fun i ↦ if i ∈ I then
            ⟨ProbabilityTheory.cdf (μ i) x, cdf_nonneg (μ i) x, cdf_le_one (μ i) x⟩ else 1) := by
  have : NeZero n := ⟨by omega⟩; rw [kOutOfNSystemLaw_def]
  exact (MultivariateCopula.ofArchimedean n ψ hψ).cdf_map_orderStatistic_sub_one_jointLaw μ
    (m := n - k) (by omega) (by omega) x

/-- **Proposition (`prop:heterogeneous-n-k`, `cdf_gen`, `general.tex:356-369`)**: when every
marginal CDF satisfies `F_{X_i}(x) = T(α_i, F)(x) ∈ (0, 1)`, the CDF of the `(n - k)`-out-of-`n`
system equals the alternating binomial sum of `ψ(∑_{i ∈ I} ψ⁻¹(T(α_i, F)(x)))`. -/
theorem cdf_kOutOfNSystemLaw_of_mem_Ioo {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (ψ : ℝ → ℝ) (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ)
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {α : Fin n → ℝ} {x : ℝ}
    (hμ : ∀ i, ProbabilityTheory.cdf (μ i) x = T (α i) F x)
    (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.cdf (kOutOfNSystemLaw k hk1 hkn ψ hψ μ) x =
      ∑ j ∈ Finset.Icc (n - k) n, (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x)) := by
  rw [cdf_kOutOfNSystemLaw_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun I _ ↦ ?_)
  have hpos : ∀ i ∈ I, 0 < (⟨ProbabilityTheory.cdf (μ i) x, cdf_nonneg (μ i) x,
      cdf_le_one (μ i) x⟩ : unitInterval).val := fun i _ ↦ by
    dsimp only; rw [hμ i]; exact (hT i).1
  rw [MultivariateCopula.ofArchimedean_subset_apply_of_pos hψ hpos]
  exact congrArg ψ (Finset.sum_congr rfl fun i _ ↦ by dsimp only; rw [hμ i])

/-- Explicit parameter-space Archimedean CDF `α ↦ F_{n-k:n}^{(α)}(x)` (`cdf_gen`). -/
noncomputable def kOutOfNArchimedeanCdf (n k : ℕ) (ψ : ℝ → ℝ)
    (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x : ℝ) (α : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (n - k) n, (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ) *
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x))

/-- Definitional unfolding of `kOutOfNArchimedeanCdf`. -/
theorem kOutOfNArchimedeanCdf_def (n k : ℕ) (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ)
    (x : ℝ) (α : Fin n → ℝ) :
    kOutOfNArchimedeanCdf n k ψ T F x α =
      ∑ j ∈ Finset.Icc (n - k) n, (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x)) := (rfl)

/-- Pointwise evaluation of `kOutOfNArchimedeanCdf`. -/
@[simp]
theorem kOutOfNArchimedeanCdf_apply (n k : ℕ) (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ)
    (x : ℝ) (α : Fin n → ℝ) :
    kOutOfNArchimedeanCdf n k ψ T F x α =
      ∑ j ∈ Finset.Icc (n - k) n, (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x)) := (rfl)

/-- Bridge identifying `cdf (kOutOfNSystemLaw ... μ) x` with `kOutOfNArchimedeanCdf n k ψ T F x α`
when `T(α_i, F)(x) ∈ (0, 1)`. -/
theorem cdf_kOutOfNSystemLaw_eq_kOutOfNArchimedeanCdf {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (ψ : ℝ → ℝ) (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ)
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {α : Fin n → ℝ} {x : ℝ}
    (hμ : ∀ i, ProbabilityTheory.cdf (μ i) x = T (α i) F x)
    (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.cdf (kOutOfNSystemLaw k hk1 hkn ψ hψ μ) x =
      kOutOfNArchimedeanCdf n k ψ T F x α :=
  cdf_kOutOfNSystemLaw_of_mem_Ioo k hk1 hkn ψ hψ μ hμ hT

/-! ### 3. Propositions `heterogeneous-derivative` and `heterogeneous-difference` -/

/-- **Proposition (`heterogeneous-derivative`, `derivative_gen`, `general.tex:391-399`)**: exact
univariate derivative of `a ↦ kOutOfNArchimedeanCdf n k ψ T F x (Function.update α ℓ a)` at
`α ℓ`. -/
theorem hasDerivAt_kOutOfNArchimedeanCdf_update {n k d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ} (ℓ : Fin n)
    (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun a ↦ T a F x) (α ℓ)) :
    HasDerivAt (fun a ↦ kOutOfNArchimedeanCdf n k ψ T F x (Function.update α ℓ a))
      (deriv (archimedeanInv ψ) (T (α ℓ) F x) * deriv (fun a ↦ T a F x) (α ℓ) *
        ∑ j ∈ Finset.Icc (n - k) n, (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1)) *
          ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (ℓ ∈ ·),
            deriv ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x))) (α ℓ) := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  have ht_deriv := (hasDerivAt_archimedeanInv hψ_gen_d hd (hT ℓ)).differentiableAt.hasDerivAt.comp
    (α ℓ) hdiff.hasDerivAt
  have hterm : ∀ I : Finset (Fin n),
      HasDerivAt (fun a ↦ ψ (∑ i ∈ I, archimedeanInv ψ (T (Function.update α ℓ a i) F x)))
        (if ℓ ∈ I then deriv ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x)) *
          (deriv (archimedeanInv ψ) (T (α ℓ) F x) * deriv (fun a ↦ T a F x) (α ℓ)) else 0)
        (α ℓ) := fun I ↦ by
    by_cases hℓI : ℓ ∈ I
    · rw [ite_eq_left hℓI]
      have hsum_eq : (fun a ↦ ∑ i ∈ I, archimedeanInv ψ (T (Function.update α ℓ a i) F x)) =
          fun a ↦ archimedeanInv ψ (T a F x) + ∑ i ∈ I.erase ℓ, archimedeanInv ψ (T (α i) F x) := by
        ext a; rw [← Finset.add_sum_erase I _ hℓI, Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      have hs_pos : 0 < ∑ i ∈ I, archimedeanInv ψ (T (α i) F x) :=
        Finset.sum_pos (fun i _ ↦ archimedeanInv_pos hψ_gen_d (hT i)) ⟨ℓ, hℓI⟩
      have hψ_at : HasDerivAt ψ (deriv ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x)))
          (∑ i ∈ I, archimedeanInv ψ (T (Function.update α ℓ (α ℓ) i) F x)) := by
        simpa [Function.update_eq_self] using
          (((hψ_d.differentiableOn_iteratedDeriv (i := 0) (by omega)) _ hs_pos).differentiableAt
            (isOpen_Ioi.mem_nhds hs_pos)).hasDerivAt
      exact hψ_at.comp (α ℓ) (by rw [hsum_eq]; exact ht_deriv.add_const _)
    · rw [ite_eq_right hℓI]
      have hconst : (fun a ↦ ψ (∑ i ∈ I, archimedeanInv ψ (T (Function.update α ℓ a i) F x))) =
          fun _ ↦ ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x)) := by
        ext a; congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (fun h ↦ hℓI (by rwa [← h]))]
      rw [hconst]; exact hasDerivAt_const (α ℓ) _
  refine (HasDerivAt.fun_sum (u := Finset.Icc (n - k) n) fun j _ ↦
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)).powersetCard j) fun I _ ↦
      hterm I).const_mul ((-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ))
    ).congr_deriv ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul]; ring

/-- **Proposition (`heterogeneous-derivative`, `derivative_gen`, `general.tex:391-399`)**:
coordinate partial derivative `coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ α`. -/
theorem coordDeriv_kOutOfNArchimedeanCdf {n k d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ} (ℓ : Fin n)
    (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun a ↦ T a F x) (α ℓ)) :
    Majorization.coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ α =
      deriv (archimedeanInv ψ) (T (α ℓ) F x) * deriv (fun a ↦ T a F x) (α ℓ) *
        ∑ j ∈ Finset.Icc (n - k) n, (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1)) *
          ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (ℓ ∈ ·),
            deriv ψ (∑ i ∈ I, archimedeanInv ψ (T (α i) F x)) :=
  (hasDerivAt_kOutOfNArchimedeanCdf_update hψ hd hψ_d ℓ hT hdiff).coordDeriv_eq

/-- **Proposition (`heterogeneous-difference`, `hetdif`, `general.tex:423-428`)**:
inclusion–exclusion subset re-indexing expressing the alternating binomial sum of `ψ'`
evaluations as `(-1)^k` times a sum of `Finset`-indexed iterated forward differences of `ψ'`. -/
theorem kOutOfN_derivSum_eq_finsetForwardDiff {n k : ℕ} (ℓ : Fin n) (hkn : k ≤ n - 1)
    (ψ : ℝ → ℝ) (t : Fin n → ℝ) :
    ∑ j ∈ Finset.Icc (n - k) n, (-1 : ℝ) ^ (j - (n - k)) * (Nat.choose (j - 1) (n - k - 1) : ℝ) *
        ∑ I ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (ℓ ∈ ·),
          deriv ψ (∑ i ∈ I, t i) =
      (-1 : ℝ) ^ k * ∑ J ∈ ((Finset.univ : Finset (Fin n)).erase ℓ).powersetCard (n - k - 1),
        FiniteDifference.finsetForwardDiff (((Finset.univ : Finset (Fin n)).erase ℓ) \ J) t
          (deriv ψ) (t ℓ + ∑ j ∈ J, t j) :=
  FiniteDifference.sum_Icc_powersetCard_mem_eq_finsetForwardDiff_fin ℓ hkn t (deriv ψ)

/-- **Proposition (`heterogeneous-difference`, `hetder`, `general.tex:430-437`)**:
forward-difference representation of `∂/∂α_ℓ F_{n-k:n}^{(α)}(x)`. -/
theorem coordDeriv_kOutOfNArchimedeanCdf_eq_finsetForwardDiff {n k d : ℕ} (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ} (ℓ : Fin n)
    (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun a ↦ T a F x) (α ℓ)) :
    Majorization.coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ α =
      (-1 : ℝ) ^ k * deriv (archimedeanInv ψ) (T (α ℓ) F x) * deriv (fun a ↦ T a F x) (α ℓ) *
        ∑ J ∈ ((Finset.univ : Finset (Fin n)).erase ℓ).powersetCard (n - k - 1),
          FiniteDifference.finsetForwardDiff (((Finset.univ : Finset (Fin n)).erase ℓ) \ J)
            (fun i ↦ archimedeanInv ψ (T (α i) F x)) (deriv ψ)
            (archimedeanInv ψ (T (α ℓ) F x) + ∑ j ∈ J, archimedeanInv ψ (T (α j) F x)) := by
  rw [coordDeriv_kOutOfNArchimedeanCdf hψ hd hψ_d ℓ hT hdiff,
    kOutOfN_derivSum_eq_finsetForwardDiff ℓ hkn ψ (fun i ↦ archimedeanInv ψ (T (α i) F x))]; ring

/-! ### 4. Corollary `heterogeneous-sign`: Weak and Strict Sign Characterizations -/

private noncomputable def kOutOfNDiffSum {n : ℕ} (k : ℕ) (ψ : ℝ → ℝ) (t : Fin n → ℝ) (ℓ : Fin n) :
    ℝ :=
  ∑ J ∈ ((Finset.univ : Finset (Fin n)).erase ℓ).powersetCard (n - k - 1),
    FiniteDifference.finsetForwardDiff (((Finset.univ : Finset (Fin n)).erase ℓ) \ J) t
      (deriv ψ) (t ℓ + ∑ j ∈ J, t j)

private lemma kOutOfN_prefactor_nonneg {n k d : ℕ} (hkn : k ≤ n - 1) {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ} (ℓ : Fin n)
    (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (-1 : ℝ) ^ k * deriv (archimedeanInv ψ) (T (α ℓ) F x) *
      kOutOfNDiffSum k ψ (fun i ↦ archimedeanInv ψ (T (α i) F x)) ℓ := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  have hφ_neg := deriv_archimedeanInv_lt_zero hψ_gen_d (by omega) (hT ℓ)
  have hN_card : ((Finset.univ : Finset (Fin n)).erase ℓ).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_fin]
  have hsum : 0 ≤ (-1 : ℝ) ^ (k + 1) *
      kOutOfNDiffSum k ψ (fun i ↦ archimedeanInv ψ (T (α i) F x)) ℓ := by
    rw [kOutOfNDiffSum, Finset.mul_sum]; refine Finset.sum_nonneg fun J hJ ↦ ?_
    obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
    have hScard : (((Finset.univ : Finset (Fin n)).erase ℓ) \ J).card = k := by
      rw [Finset.card_sdiff_of_subset hJsub, hN_card, hJcard]; have := Fin.pos ℓ; omega
    simpa only [hScard] using hψ_d.neg_one_pow_mul_finsetForwardDiff_deriv_nonneg
      (S := ((Finset.univ : Finset (Fin n)).erase ℓ) \ J) (by omega)
      (add_pos_of_pos_of_nonneg (archimedeanInv_pos hψ_gen_d (hT ℓ))
        (Finset.sum_nonneg fun j _ ↦ (archimedeanInv_pos hψ_gen_d (hT j)).le))
      (fun i _ ↦ (archimedeanInv_pos hψ_gen_d (hT i)).le)
  have hbr : (-1 : ℝ) ^ k * kOutOfNDiffSum k ψ (fun i ↦ archimedeanInv ψ (T (α i) F x)) ℓ ≤ 0 := by
    rw [pow_succ] at hsum; linarith
  linarith [mul_nonneg_of_nonpos_of_nonpos hφ_neg.le hbr]

private lemma coordDeriv_eq_prefactor_mul {n k d : ℕ} (hkn : k ≤ n - 1) {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ} (ℓ : Fin n)
    (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun a ↦ T a F x) (α ℓ)) :
    Majorization.coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ α =
      ((-1 : ℝ) ^ k * deriv (archimedeanInv ψ) (T (α ℓ) F x) *
        kOutOfNDiffSum k ψ (fun i ↦ archimedeanInv ψ (T (α i) F x)) ℓ) *
        deriv (fun a ↦ T a F x) (α ℓ) := by
  rw [coordDeriv_kOutOfNArchimedeanCdf_eq_finsetForwardDiff hkn hψ hd hψ_d ℓ hT hdiff,
    kOutOfNDiffSum]; ring

/-- **Corollary (`heterogeneous-sign`, weak nonnegative form, `general.tex:470-482`)**: for every
`(k + 3)`-monotone generator `ψ`, `0 ≤ ∂T/∂α` implies `0 ≤ ∂F_{n-k:n}/∂α_ℓ`. -/
theorem coordDeriv_kOutOfNArchimedeanCdf_nonneg_of_deriv_nonneg {n k d : ℕ} (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ) {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ}
    {α : Fin n → ℝ} (ℓ : Fin n) (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun a ↦ T a F x) (α ℓ))
    (hderiv : 0 ≤ deriv (fun a ↦ T a F x) (α ℓ)) :
    0 ≤ Majorization.coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ α := by
  rw [coordDeriv_eq_prefactor_mul hkn hψ (by omega) hψ_d ℓ hT hdiff]
  exact mul_nonneg (kOutOfN_prefactor_nonneg hkn hψ hd hψ_d ℓ hT) hderiv

/-- **Corollary (`heterogeneous-sign`, weak nonpositive form, `general.tex:470-482`)**: for every
`(k + 3)`-monotone generator `ψ`, `∂T/∂α ≤ 0` implies `∂F_{n-k:n}/∂α_ℓ ≤ 0`. -/
theorem coordDeriv_kOutOfNArchimedeanCdf_nonpos_of_deriv_nonpos {n k d : ℕ} (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ) {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ}
    {α : Fin n → ℝ} (ℓ : Fin n) (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun a ↦ T a F x) (α ℓ))
    (hderiv : deriv (fun a ↦ T a F x) (α ℓ) ≤ 0) :
    Majorization.coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ α ≤ 0 := by
  rw [coordDeriv_eq_prefactor_mul hkn hψ (by omega) hψ_d ℓ hT hdiff]
  exact mul_nonpos_of_nonneg_of_nonpos (kOutOfN_prefactor_nonneg hkn hψ hd hψ_d ℓ hT) hderiv

/-- **Corollary (`heterogeneous-sign`, product form, `general.tex:470-482`)**: for every
`(k + 3)`-monotone generator `ψ`, `(∂T/∂α) * (∂F_{n-k:n}/∂α_ℓ) ≥ 0`. -/
theorem mul_coordDeriv_kOutOfNArchimedeanCdf_nonneg {n k d : ℕ} (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ) {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ}
    {α : Fin n → ℝ} (ℓ : Fin n) (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun a ↦ T a F x) (α ℓ)) :
    0 ≤ deriv (fun a ↦ T a F x) (α ℓ) *
      Majorization.coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ α := by
  rw [coordDeriv_eq_prefactor_mul hkn hψ (by omega) hψ_d ℓ hT hdiff]
  nlinarith [kOutOfN_prefactor_nonneg hkn hψ hd hψ_d ℓ hT,
    sq_nonneg (deriv (fun a ↦ T a F x) (α ℓ))]

/-- **Repaired Corollary (`heterogeneous-sign`, `sign`, `general.tex:470-482`)**: under strict
positivity `0 < (-1)^{k+1} ψ^{(k+1)}(y)` on `(0, ∞)`, `∂F_{n-k:n}/∂α_ℓ` and `∂T/∂α` have the
exact same sign. -/
theorem sign_coordDeriv_kOutOfNArchimedeanCdf_eq_sign_deriv {n k d : ℕ} (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    (hstrict : ∀ y > 0, 0 < (-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) ψ y)
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ} (ℓ : Fin n)
    (hT : ∀ i, T (α i) F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun a ↦ T a F x) (α ℓ)) :
    Real.sign (Majorization.coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ α) =
      Real.sign (deriv (fun a ↦ T a F x) (α ℓ)) := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  have hφ_neg := deriv_archimedeanInv_lt_zero hψ_gen_d (by omega) (hT ℓ)
  have hN_card : ((Finset.univ : Finset (Fin n)).erase ℓ).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_fin]
  have hsum_pos : 0 < (-1 : ℝ) ^ (k + 1) *
      kOutOfNDiffSum k ψ (fun i ↦ archimedeanInv ψ (T (α i) F x)) ℓ := by
    rw [kOutOfNDiffSum, Finset.mul_sum]
    refine Finset.sum_pos (fun J hJ ↦ ?_)
      (Finset.powersetCard_nonempty.mpr (by rw [hN_card]; omega))
    obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
    have hScard : (((Finset.univ : Finset (Fin n)).erase ℓ) \ J).card = k := by
      rw [Finset.card_sdiff_of_subset hJsub, hN_card, hJcard]; have := Fin.pos ℓ; omega
    have ha_pos : 0 < archimedeanInv ψ (T (α ℓ) F x) + ∑ j ∈ J, archimedeanInv ψ (T (α j) F x) :=
      add_pos_of_pos_of_nonneg (archimedeanInv_pos hψ_gen_d (hT ℓ))
        (Finset.sum_nonneg fun j _ ↦ (archimedeanInv_pos hψ_gen_d (hT j)).le)
    simpa only [hScard] using hψ_d.neg_one_pow_mul_finsetForwardDiff_deriv_pos
      (S := ((Finset.univ : Finset (Fin n)).erase ℓ) \ J) (by omega) ha_pos
      (fun i _ ↦ archimedeanInv_pos hψ_gen_d (hT i))
      (fun y hy ↦ by rw [hScard]; exact hstrict y (ha_pos.trans_le hy.1))
  have hbr : (-1 : ℝ) ^ k * kOutOfNDiffSum k ψ (fun i ↦ archimedeanInv ψ (T (α i) F x)) ℓ < 0 := by
    rw [pow_succ] at hsum_pos; linarith
  have hP_pos : 0 < (-1 : ℝ) ^ k * deriv (archimedeanInv ψ) (T (α ℓ) F x) *
      kOutOfNDiffSum k ψ (fun i ↦ archimedeanInv ψ (T (α i) F x)) ℓ := by
    linarith [mul_pos_of_neg_of_neg hφ_neg hbr]
  rw [coordDeriv_eq_prefactor_mul hkn hψ (by omega) hψ_d ℓ hT hdiff]
  rcases lt_trichotomy (deriv (fun a ↦ T a F x) (α ℓ)) 0 with hlt | heq0 | hgt
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hP_pos hlt), Real.sign_of_neg hlt]
  · rw [heq0, mul_zero]
  · rw [Real.sign_of_pos (mul_pos hP_pos hgt), Real.sign_of_pos hgt]

/-! ### 5. Theorem `thm:heterogeneous-coordinatewise-comparison` -/

private lemma deriv_nonneg_of_monotoneOn_of_mem_interior {J : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hf : MonotoneOn f J) (ha : a ∈ interior J) (hdiff : DifferentiableAt ℝ f a) :
    0 ≤ deriv f a :=
  ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
    (nhdsWithin_mono a fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx)))
    (((eventually_nhdsWithin_of_eventually_nhds (mem_interior_iff_mem_nhds.mp ha)).and
      self_mem_nhdsWithin).mono fun b ⟨hbJ, hab⟩ ↦ by
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hf (interior_subset ha) hbJ hab.le))
          (sub_nonneg.mpr hab.le))

private lemma mem_Ioo_update {n : ℕ} {J : Set ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ}
    {α : Fin n → ℝ} (hα : ∀ i, α i ∈ J) (ℓ : Fin n)
    (hmem : ∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) {a : ℝ} (ha : a ∈ J) (i : Fin n) :
    T (Function.update α ℓ a i) F x ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_ne i ℓ with rfl | hi
  · simpa using hmem a ha
  · simpa [hi] using hmem (α i) (hα i)

private lemma hasDerivAt_kOutOfNArchimedeanCdf_update_mem {n k d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {J : Set ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (ℓ : Fin n) (hmem : ∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : ∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) (a : ℝ) (ha : a ∈ J) :
    HasDerivAt (fun b ↦ kOutOfNArchimedeanCdf n k ψ T F x (Function.update α ℓ b))
      (Majorization.coordDeriv (kOutOfNArchimedeanCdf n k ψ T F x) ℓ
        (Function.update α ℓ a)) a := by
  have hT_upd := mem_Ioo_update hα ℓ hmem ha
  have hdiff_upd : DifferentiableAt ℝ (fun b ↦ T b F x) (Function.update α ℓ a ℓ) := by
    simpa using hdiff a ha
  have hd1 := hasDerivAt_kOutOfNArchimedeanCdf_update (k := k) hψ hd hψ_d ℓ hT_upd hdiff_upd
  rw [← coordDeriv_kOutOfNArchimedeanCdf (k := k) hψ hd hψ_d ℓ hT_upd hdiff_upd] at hd1
  simpa [Function.update_idem] using hd1

/-- **Theorem (`thm:heterogeneous-coordinatewise-comparison`, part 1, `general.tex:509-514`)**:
when `T(·, F)(x)` is differentiable and nondecreasing on a convex set `J` with values in `(0, 1)`,
the map `a ↦ F_{n-k:n}^{(update α ℓ a)}(x)` is nondecreasing on `J`. -/
theorem kOutOfNArchimedeanCdf_mono_update {n k d : ℕ} (hkn : k ≤ n - 1) {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {J : Set ℝ} (hJ : Convex ℝ J) {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (ℓ : Fin n) (hmem : ∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : ∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a)
    (hT_mono : MonotoneOn (fun b ↦ T b F x) J) :
    MonotoneOn (fun a ↦ kOutOfNArchimedeanCdf n k ψ T F x (Function.update α ℓ a)) J := by
  have hg := hasDerivAt_kOutOfNArchimedeanCdf_update_mem (k := k) hψ (by omega) hψ_d hα ℓ hmem hdiff
  refine monotoneOn_of_deriv_nonneg hJ
    (fun a ha ↦ (hg a ha).differentiableAt.continuousAt.continuousWithinAt)
    (fun a ha ↦ (hg a (interior_subset ha)).differentiableAt.differentiableWithinAt) fun a ha ↦ ?_
  rw [(hg a (interior_subset ha)).deriv]
  refine coordDeriv_kOutOfNArchimedeanCdf_nonneg_of_deriv_nonneg hkn hψ hd hψ_d ℓ
    (mem_Ioo_update hα ℓ hmem (interior_subset ha)) (by simpa using hdiff a (interior_subset ha)) ?_
  simpa using deriv_nonneg_of_monotoneOn_of_mem_interior hT_mono ha (hdiff a (interior_subset ha))

/-- **Theorem (`thm:heterogeneous-coordinatewise-comparison`, part 2, `general.tex:515-517`)**:
when `T(·, F)(x)` is differentiable and nonincreasing on a convex set `J` with values in `(0, 1)`,
the map `a ↦ F_{n-k:n}^{(update α ℓ a)}(x)` is nonincreasing on `J`. -/
theorem kOutOfNArchimedeanCdf_anti_update {n k d : ℕ} (hkn : k ≤ n - 1) {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {J : Set ℝ} (hJ : Convex ℝ J) {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {F : ℝ → ℝ} {x : ℝ} {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (ℓ : Fin n) (hmem : ∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1)
    (hdiff : ∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a)
    (hT_anti : AntitoneOn (fun b ↦ T b F x) J) :
    AntitoneOn (fun a ↦ kOutOfNArchimedeanCdf n k ψ T F x (Function.update α ℓ a)) J := by
  have hg := hasDerivAt_kOutOfNArchimedeanCdf_update_mem (k := k) hψ (by omega) hψ_d hα ℓ hmem hdiff
  refine antitoneOn_of_deriv_nonpos hJ
    (fun a ha ↦ (hg a ha).differentiableAt.continuousAt.continuousWithinAt)
    (fun a ha ↦ (hg a (interior_subset ha)).differentiableAt.differentiableWithinAt) fun a ha ↦ ?_
  rw [(hg a (interior_subset ha)).deriv]
  refine coordDeriv_kOutOfNArchimedeanCdf_nonpos_of_deriv_nonpos hkn hψ hd hψ_d ℓ
    (mem_Ioo_update hα ℓ hmem (interior_subset ha)) (by simpa using hdiff a (interior_subset ha)) ?_
  have hneg : 0 ≤ deriv (-(fun b ↦ T b F x)) a :=
    deriv_nonneg_of_monotoneOn_of_mem_interior (fun _ hx _ hy hxy ↦ neg_le_neg (hT_anti hx hy hxy))
      ha (hdiff a (interior_subset ha)).neg
  rw [deriv.neg] at hneg; simpa using (by linarith : deriv (fun b ↦ T b F x) a ≤ 0)

/-- Hybrid vector telescope `γ^{(m)} = (β_0, ..., β_{m-1}, α_m, ..., α_{n-1})`
(`general.tex:529-538`). -/
private lemma telescope_of_update_le {n : ℕ} {J : Set ℝ} {g : (Fin n → ℝ) → ℝ}
    {α β : Fin n → ℝ} (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J)
    (hstep : ∀ (v : Fin n → ℝ) (ℓ : Fin n), (∀ i, v i ∈ J) →
      g (Function.update v ℓ (α ℓ)) ≤ g (Function.update v ℓ (β ℓ))) :
    g α ≤ g β := by
  let γ : ℕ → Fin n → ℝ := fun m i ↦ if (i : ℕ) < m then β i else α i
  have hchain : ∀ m ≤ n, g (γ 0) ≤ g (γ m) := by
    intro m hm; induction m with
    | zero => exact le_rfl
    | succ m ih =>
      let ℓ : Fin n := ⟨m, by omega⟩
      have hself : Function.update (γ m) ℓ (α ℓ) = γ m := by
        ext i; rcases eq_or_ne i ℓ with rfl | hi <;> simp [γ, ℓ, Function.update_of_ne, *]
      have hnext : Function.update (γ m) ℓ (β ℓ) = γ (m + 1) := by
        ext i; rcases eq_or_ne i ℓ with rfl | hi
        · simp [γ, ℓ]
        · have hne : (i : ℕ) ≠ m := fun h ↦ hi (Fin.ext h)
          simp [Function.update_of_ne hi, γ, show (i : ℕ) < m + 1 ↔ (i : ℕ) < m by omega]
      have hle := hstep (γ m) ℓ fun i ↦ by dsimp only [γ]; split_ifs <;> [exact hβ i; exact hα i]
      rw [hself, hnext] at hle; exact (ih (by omega)).trans hle
  simpa [show γ 0 = α by ext i; simp [γ], show γ n = β by ext i; simp [γ, i.isLt]]
    using hchain n le_rfl

private lemma kOutOfN_stochDom_aux {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) {μA μB : Fin n → Measure ℝ}
    {J : Set ℝ} {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J)
    (hμA : ∀ i x, ProbabilityTheory.cdf (μA i) x = T (α i) F x)
    (hμB : ∀ i x, ProbabilityTheory.cdf (μB i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, T a F x = 0) ∨ (∀ a ∈ J, T a F x = 1) ∨
      ((∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a)))
    (hint : ∀ x : ℝ, (∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) →
      (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) →
      kOutOfNArchimedeanCdf n k ψ T F x α ≤ kOutOfNArchimedeanCdf n k ψ T F x β) :
    ProbabilityTheory.IsStochasticallyDominated
      (kOutOfNSystemLaw k hk1 hkn ψ hψ μB) (kOutOfNSystemLaw k hk1 hkn ψ hψ μA) := by
  rw [isStochasticallyDominated_iff_cdf_ge]; intro x
  have heq_of : (∀ i, ProbabilityTheory.cdf (μA i) x = ProbabilityTheory.cdf (μB i) x) →
      ProbabilityTheory.cdf (kOutOfNSystemLaw k hk1 hkn ψ hψ μA) x ≤
        ProbabilityTheory.cdf (kOutOfNSystemLaw k hk1 hkn ψ hψ μB) x := fun heq ↦ by
    rw [cdf_kOutOfNSystemLaw_eq_sum, cdf_kOutOfNSystemLaw_eq_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun I _ ↦
      congrArg _ (funext fun i ↦ by by_cases hi : i ∈ I <;> simp [hi, heq i])))
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff⟩
  · exact heq_of fun i ↦ by rw [hμA i x, hμB i x, h0 (α i) (hα i), h0 (β i) (hβ i)]
  · exact heq_of fun i ↦ by rw [hμA i x, hμB i x, h1 (α i) (hα i), h1 (β i) (hβ i)]
  · rw [cdf_kOutOfNSystemLaw_eq_kOutOfNArchimedeanCdf k hk1 hkn ψ hψ μA (fun i ↦ hμA i x)
        (fun i ↦ hmem (α i) (hα i)),
      cdf_kOutOfNSystemLaw_eq_kOutOfNArchimedeanCdf k hk1 hkn ψ hψ μB (fun i ↦ hμB i x)
        (fun i ↦ hmem (β i) (hβ i))]
    exact hint x hmem hdiff

/-- **Theorem (`thm:heterogeneous-coordinatewise-comparison`, increasing `T`,
`general.tex:518-539`)**: if `α i ≤ β i` for every `i`, `ψ` is `(k + 3)`-monotone, and `T` is
nondecreasing in its first argument on a convex set `J`, then `X_{n-k:n}(β) ≤_{st} X_{n-k:n}(α)`. -/
theorem kOutOfN_stochDom_of_le_of_monotone {n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ) {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ} (hα : ∀ i, α i ∈ J)
    (hβ : ∀ i, β i ∈ J) (hαβ : ∀ i, α i ≤ β i)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hT : ∀ x, MonotoneOn (fun a ↦ T a F x) J)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, T a F x = 0) ∨ (∀ a ∈ J, T a F x = 1) ∨
      ((∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a))) :
    ProbabilityTheory.IsStochasticallyDominated
      (kOutOfNSystemLaw k hk1 hkn ψ hψ μY) (kOutOfNSystemLaw k hk1 hkn ψ hψ μX) :=
  kOutOfN_stochDom_aux hk1 hkn hψ hα hβ hμX hμY hreg fun x hmem hdiff ↦
    telescope_of_update_le hα hβ fun _ ℓ hv ↦
      kOutOfNArchimedeanCdf_mono_update hkn hψ hd hψ_d hJ hv ℓ hmem hdiff (hT x)
        (hα ℓ) (hβ ℓ) (hαβ ℓ)

/-- **Theorem (`thm:heterogeneous-coordinatewise-comparison`, decreasing `T`,
`general.tex:518-539`)**: if `α i ≤ β i` for every `i`, `ψ` is `(k + 3)`-monotone, and `T` is
nonincreasing in its first argument on a convex set `J`, then `X_{n-k:n}(α) ≤_{st} X_{n-k:n}(β)`. -/
theorem kOutOfN_stochDom_of_le_of_antitone {n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ) {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ} (hα : ∀ i, α i ∈ J)
    (hβ : ∀ i, β i ∈ J) (hαβ : ∀ i, α i ≤ β i)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hT : ∀ x, AntitoneOn (fun a ↦ T a F x) J)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, T a F x = 0) ∨ (∀ a ∈ J, T a F x = 1) ∨
      ((∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a))) :
    ProbabilityTheory.IsStochasticallyDominated
      (kOutOfNSystemLaw k hk1 hkn ψ hψ μX) (kOutOfNSystemLaw k hk1 hkn ψ hψ μY) :=
  kOutOfN_stochDom_aux hk1 hkn hψ hβ hα hμY hμX hreg fun x hmem hdiff ↦ by
    have hneg := telescope_of_update_le (g := fun v ↦ -kOutOfNArchimedeanCdf n k ψ T F x v)
      hα hβ fun _ ℓ hv ↦
        neg_le_neg (kOutOfNArchimedeanCdf_anti_update hkn hψ hd hψ_d hJ hv ℓ hmem hdiff (hT x)
          (hα ℓ) (hβ ℓ) (hαβ ℓ))
    linarith

/-! ### 6. Example (`fig:f1`): 2-out-of-3 Exponential-Clayton Counterexample to Schur-Convexity -/

private lemma claytonGen_one_apply (s : ℝ) : claytonGen 1 s = (1 + s)⁻¹ := by
  rw [claytonGen_apply, one_mul, neg_div, div_one, Real.rpow_neg_one]

private lemma deriv_claytonGen_one {s : ℝ} (hs : 0 < s) :
    deriv (claytonGen 1) s = -((1 + s) ^ 2)⁻¹ := by
  rw [show claytonGen 1 = fun t : ℝ ↦ (1 + t)⁻¹ from funext claytonGen_one_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  exact (h1.fun_inv (by linarith : 1 + s ≠ 0)).deriv.trans (by ring)

private lemma cdf_expMeasure_one_mem_Ioo {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x ∈ Ioo (0 : ℝ) 1 := by
  rw [cdf_expMeasure_one, ite_eq_left hx.le]
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), sub_lt_self 1 (Real.exp_pos _)⟩

private lemma archimedeanInv_claytonOne_phr_exp {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    archimedeanInv (claytonGen 1)
        (phrTransform a (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x) =
      (Real.exp (a * x) - 1)⁻¹ := by
  have hT_mem := phrTransform_mem_Ioo ha (cdf_expMeasure_one_mem_Ioo hx)
  rw [archimedeanInv_eq_strictLaplaceInv,
    strictLaplaceInv_claytonGen one_pos ⟨hT_mem.1, hT_mem.2.le⟩, div_one, Real.rpow_neg_one,
    show phrTransform a (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x =
      1 - Real.exp (-(a * x)) by rw [← cdf_phrLaw a ha, cdf_phrLaw_expMeasure_one a ha x hx.le],
    Real.exp_neg]
  have hexp_gt : 1 < Real.exp (a * x) := Real.one_lt_exp_iff.mpr (mul_pos ha hx)
  field_simp [(Real.exp_pos _).ne', sub_ne_zero.mpr hexp_gt.ne',
    sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hexp_gt).ne']; ring

/-- **Example (`fig:f1`, `general.tex:547-552`)**: closed-form CDF of the 2-out-of-3 system with
heterogeneous exponential lifetimes `X_i ~ Exp(α_i)` coupled by the Clayton copula
`ψ(t) = (1 + t)⁻¹`. -/
theorem cdf_twoOutOfThree_claytonOne_exp {α : Fin 3 → ℝ} {x : ℝ}
    (hα : ∀ i, 0 < α i) (hx : 0 < x) :
    ProbabilityTheory.cdf
        (kOutOfNSystemLaw 1 (by omega) (by omega) (claytonGen 1)
          (isArchimedeanGenerator_claytonGen (d := 3) (by omega) one_pos)
          (fun i ↦ ProbabilityTheory.expMeasure (α i))) x =
      let t : Fin 3 → ℝ := fun i ↦ (Real.exp (α i * x) - 1)⁻¹
      (1 + (t 0 + t 1))⁻¹ + (1 + (t 0 + t 2))⁻¹ + (1 + (t 1 + t 2))⁻¹ -
        2 * (1 + (t 0 + t 1 + t 2))⁻¹ := by
  dsimp only
  rw [cdf_kOutOfNSystemLaw_eq_kOutOfNArchimedeanCdf 1 (by omega) (by omega) (claytonGen 1)
      (isArchimedeanGenerator_claytonGen (d := 3) (by omega) one_pos)
      (fun i ↦ ProbabilityTheory.expMeasure (α i)) (T := phrTransform)
      (F := ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) (α := α)
      (fun i ↦ by rw [← phrLaw_expMeasure_one (α i) (hα i), cdf_phrLaw])
      (fun i ↦ phrTransform_mem_Ioo (hα i) (cdf_expMeasure_one_mem_Ioo hx)),
    kOutOfNArchimedeanCdf_def]
  simp_rw [archimedeanInv_claytonOne_phr_exp (hα _) hx, claytonGen_one_apply]
  rw [show Finset.Icc (3 - 1) 3 = ({2, 3} : Finset ℕ) by decide,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    show (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) by decide,
    show (Finset.univ : Finset (Fin 3)).powersetCard 3 =
      ({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) by decide,
    Finset.sum_insert (by decide : ({0, 1} : Finset (Fin 3)) ∉
      ({({0, 2} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3)))),
    Finset.sum_pair (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2}), Finset.sum_singleton]
  simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  norm_num; ring

/-- **Example (`fig:f1`, `general.tex:552-558`)**: exact coordinate partial derivative of
`α ↦ F_{2:3}^{(α)}(x)` for the 2-out-of-3 Clayton-1 exponential system. -/
theorem coordDeriv_twoOutOfThree_claytonOne_exp {α : Fin 3 → ℝ} {x : ℝ}
    (hα : ∀ i, 0 < α i) (hx : 0 < x) (ℓ : Fin 3) :
    let t : Fin 3 → ℝ := fun i ↦ (Real.exp (α i * x) - 1)⁻¹
    Majorization.coordDeriv
        (kOutOfNArchimedeanCdf 3 1 (claytonGen 1) phrTransform
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x) ℓ α =
      (-x * Real.exp (α ℓ * x) / (Real.exp (α ℓ * x) - 1) ^ 2) *
        ((∑ j ∈ (Finset.univ : Finset (Fin 3)).erase ℓ, deriv (claytonGen 1) (t ℓ + t j)) -
          2 * deriv (claytonGen 1) (t 0 + t 1 + t 2)) := by
  dsimp only
  have hgen3 := isArchimedeanGenerator_claytonGen (d := 3) (by omega) one_pos
  have hF_mem := cdf_expMeasure_one_mem_Ioo hx
  have hT_mem : ∀ i, phrTransform (α i)
      (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x ∈ Ioo (0 : ℝ) 1 :=
    fun i ↦ phrTransform_mem_Ioo (hα i) hF_mem
  rw [coordDeriv_kOutOfNArchimedeanCdf hgen3 le_rfl hgen3.isDMonotoneOn ℓ hT_mem
    (hasDerivAt_phrTransform hF_mem (α ℓ)).differentiableAt]
  have hpre : deriv (archimedeanInv (claytonGen 1))
        (phrTransform (α ℓ) (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x) *
      deriv (fun a ↦ phrTransform a (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x)
        (α ℓ) = -x * Real.exp (α ℓ * x) / (Real.exp (α ℓ * x) - 1) ^ 2 := by
    have ht_pos : 0 < (Real.exp (α ℓ * x) - 1)⁻¹ :=
      inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (hα ℓ) hx)))
    rw [deriv_archimedeanInv hgen3 le_rfl (hT_mem ℓ),
      archimedeanInv_claytonOne_phr_exp (hα ℓ) hx, deriv_claytonGen_one ht_pos,
      (hasDerivAt_phrTransform hF_mem (α ℓ)).deriv,
      show 1 - ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x = Real.exp (-x) by
        rw [cdf_expMeasure_one, ite_eq_left hx.le, sub_sub_cancel],
      ← Real.exp_mul, Real.log_exp, show -x * α ℓ = -(α ℓ * x) by ring, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne',
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (hα ℓ) hx))).ne']; ring
  rw [hpre]; congr 1
  simp_rw [archimedeanInv_claytonOne_phr_exp (hα _) hx]
  rw [show Finset.Icc (3 - 1) 3 = ({2, 3} : Finset ℕ) by decide,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  have hf2 : (((Finset.univ : Finset (Fin 3)).powersetCard 2).filter (ℓ ∈ ·)) =
      ((Finset.univ : Finset (Fin 3)).erase ℓ).image (fun j ↦ ({ℓ, j} : Finset (Fin 3))) := by
    fin_cases ℓ <;> decide
  have hf3 : (((Finset.univ : Finset (Fin 3)).powersetCard 3).filter (ℓ ∈ ·)) =
      ({Finset.univ} : Finset (Finset (Fin 3))) := by
    fin_cases ℓ <;> decide
  rw [hf2, hf3, Finset.sum_singleton, Fin.sum_univ_three, Finset.sum_image (by
    intro j₁ hj₁ j₂ _ heq; dsimp only at heq
    rcases Finset.mem_insert.mp (show j₁ ∈ ({ℓ, j₂} : Finset (Fin 3)) by rw [← heq]; simp) with
      rfl | h2
    · exact ((Finset.mem_erase.mp hj₁).1 rfl).elim
    · exact Finset.mem_singleton.mp h2)]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [Finset.sum_pair (Finset.ne_of_mem_erase hj).symm]]
  norm_num; ring

private lemma majorizedBy_three {x y : Fin 3 → ℝ} (hx01 : x 0 ≤ x 1) (hx12 : x 1 ≤ x 2)
    (hy01 : y 0 ≤ y 1) (hy12 : y 1 ≤ y 2) (h0 : y 0 ≤ x 0) (h1 : y 0 + y 1 ≤ x 0 + x 1)
    (hsum : x 0 + x 1 + x 2 = y 0 + y 1 + y 2) : TauCeti.MajorizedBy x y := by
  have mono : ∀ {v : Fin 3 → ℝ}, v 0 ≤ v 1 → v 1 ≤ v 2 → Monotone v := fun h01 h12 i j hij ↦ by
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact le_rfl
    | 0, 1 => exact h01
    | 1, 2 => exact h12
    | 0, 2 => exact h01.trans h12
    | 1, 0 | 2, 0 | 2, 1 => exact absurd hij (by decide)
  rw [majorizedBy_def, weaklySupermajorizedBy_iff_forall_fin,
    incSort_eq_self_of_monotone (mono hx01 hx12), incSort_eq_self_of_monotone (mono hy01 hy12)]
  refine ⟨fun k ↦ ?_, by simpa [Fin.sum_univ_three] using hsum⟩
  match k with
  | 0 => simpa [show Finset.Iic (0 : Fin 3) = {0} by decide] using h0
  | 1 => simpa [show Finset.Iic (1 : Fin 3) = {0, 1} by decide] using h1
  | 2 =>
    simpa [show Finset.Iic (2 : Fin 3) = Finset.univ by decide, Fin.sum_univ_three] using hsum.ge

private lemma exp_mul_log_eq_pow {c r : ℝ} {m : ℕ} (hr : 0 < r) (hc : c = (m : ℝ)) :
    Real.exp (c * Real.log r) = r ^ m := by rw [hc, Real.exp_nat_mul, Real.exp_log hr]

/-- **Example (`fig:f1`, `general.tex:546-581`)**: at `x = Real.log 2 > 0`, the 2-out-of-3
Clayton-1 exponential system CDF `α ↦ F_{2:3}^{(α)}(log 2)` is neither Schur-convex nor
Schur-concave on `(0, ∞)^3` (witnessed by `(3, 3, 3) ≺ (1, 3, 5)` with `F(1, 3, 5) < F(3, 3, 3)`
and `(2, 2, 5) ≺ (1, 3, 5)` with `F(2, 2, 5) < F(1, 3, 5)`). -/
theorem twoOutOfThree_claytonOne_exp_not_schurConvex_and_not_schurConcave :
    let h : (Fin 3 → ℝ) → ℝ := fun α ↦
      ProbabilityTheory.cdf
        (kOutOfNSystemLaw 1 (by omega) (by omega) (claytonGen 1)
          (isArchimedeanGenerator_claytonGen (d := 3) (by omega) one_pos)
          (fun i ↦ ProbabilityTheory.expMeasure (α i))) (Real.log 2)
    ¬ Majorization.IsSchurConvexOn (Set.pi Set.univ fun _ : Fin 3 ↦ Ioi (0 : ℝ)) h ∧
      ¬ Majorization.IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin 3 ↦ Ioi (0 : ℝ)) h := by
  intro h; have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  let a333 : Fin 3 → ℝ := ![3, 3, 3]; let a135 : Fin 3 → ℝ := ![1, 3, 5]
  let a225 : Fin 3 → ℝ := ![2, 2, 5]
  have ha333 : ∀ i, 0 < a333 i := fun i ↦ by fin_cases i <;> norm_num [a333]
  have ha135 : ∀ i, 0 < a135 i := fun i ↦ by fin_cases i <;> norm_num [a135]
  have ha225 : ∀ i, 0 < a225 i := fun i ↦ by fin_cases i <;> norm_num [a225]
  have hmaj1 : TauCeti.MajorizedBy a333 a135 := majorizedBy_three (by norm_num [a333])
    (by norm_num [a333]) (by norm_num [a135]) (by norm_num [a135]) (by norm_num [a333, a135])
    (by norm_num [a333, a135]) (by norm_num [a333, a135])
  have hmaj2 : TauCeti.MajorizedBy a225 a135 := majorizedBy_three (by norm_num [a225])
    (by norm_num [a225]) (by norm_num [a135]) (by norm_num [a135]) (by norm_num [a225, a135])
    (by norm_num [a225, a135]) (by norm_num [a225, a135])
  have hv333 : h a333 = 14 / 15 := by
    dsimp only [h]; rw [cdf_twoOutOfThree_claytonOne_exp ha333 hlog2]; dsimp only
    rw [show a333 0 = 3 from rfl, show a333 1 = 3 from rfl, show a333 2 = 3 from rfl,
      exp_mul_log_eq_pow two_pos (m := 3) (by norm_num)]; norm_num
  have hv135 : h a135 = 1125041 / 1263780 := by
    dsimp only [h]; rw [cdf_twoOutOfThree_claytonOne_exp ha135 hlog2]; dsimp only
    rw [show a135 0 = 1 from rfl, show a135 1 = 3 from rfl, show a135 2 = 5 from rfl,
      exp_mul_log_eq_pow two_pos (m := 1) (by norm_num),
      exp_mul_log_eq_pow two_pos (m := 3) (by norm_num),
      exp_mul_log_eq_pow two_pos (m := 5) (by norm_num)]; norm_num
  have hv225 : h a225 = 44514 / 50165 := by
    dsimp only [h]; rw [cdf_twoOutOfThree_claytonOne_exp ha225 hlog2]; dsimp only
    rw [show a225 0 = 2 from rfl, show a225 1 = 2 from rfl, show a225 2 = 5 from rfl,
      exp_mul_log_eq_pow two_pos (m := 2) (by norm_num),
      exp_mul_log_eq_pow two_pos (m := 5) (by norm_num)]; norm_num
  refine ⟨fun hsc ↦ ?_, fun hsc ↦ ?_⟩
  · have hle := (isSchurConvexOn_def _ _).mp hsc (fun i _ ↦ ha333 i) (fun i _ ↦ ha135 i) hmaj1
    rw [hv333, hv135] at hle; norm_num at hle
  · have hle := isSchurConcaveOn_def.mp hsc (fun i _ ↦ ha225 i) (fun i _ ↦ ha135 i) hmaj2
    rw [hv225, hv135] at hle; norm_num at hle

/-- **Figure 1 sign-change witness (`fig:f1`, `general.tex:573-580`)**: for `α = (1, 5/2, 4)`, the
Schur–Ostrowski expression `(α_0 - α_1)(∂_0 F_{2:3}^{(α)}(x) - ∂_1 F_{2:3}^{(α)}(x))` is strictly
negative at `x₁ = 2 log(11/10) > 0` and strictly positive at `x₂ = log 4 > 0`. -/
theorem twoOutOfThree_claytonOne_exp_schurOstrowski_sign_change :
    let α : Fin 3 → ℝ := ![1, 5 / 2, 4]
    let dF : ℝ → Fin 3 → ℝ := fun x ℓ ↦
      Majorization.coordDeriv
        (kOutOfNArchimedeanCdf 3 1 (claytonGen 1) phrTransform
          (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x) ℓ α
    (α 0 - α 1) * (dF (2 * Real.log (11 / 10)) 0 - dF (2 * Real.log (11 / 10)) 1) < 0 ∧
      0 < (α 0 - α 1) * (dF (Real.log 4) 0 - dF (Real.log 4) 1) := by
  intro α dF; have hα_pos : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hα0 : α 0 = 1 := rfl; have hα1 : α 1 = 5 / 2 := rfl; have hα2 : α 2 = 4 := rfl
  let soF : ℝ → ℝ → ℝ → ℝ := fun e0 e1 e2 ↦
    let t0 := (e0 - 1)⁻¹; let t1 := (e1 - 1)⁻¹; let t2 := (e2 - 1)⁻¹
    (1 - 5 / 2) * ((-e0 / (e0 - 1) ^ 2) * (-((1 + (t0 + t1)) ^ 2)⁻¹ + -((1 + (t0 + t2)) ^ 2)⁻¹ -
      2 * -((1 + (t0 + t1 + t2)) ^ 2)⁻¹) - (-e1 / (e1 - 1) ^ 2) * (-((1 + (t1 + t0)) ^ 2)⁻¹ +
      -((1 + (t1 + t2)) ^ 2)⁻¹ - 2 * -((1 + (t0 + t1 + t2)) ^ 2)⁻¹))
  have hformula : ∀ {x : ℝ}, 0 < x → (α 0 - α 1) * (dF x 0 - dF x 1) =
      x * soF (Real.exp (α 0 * x)) (Real.exp (α 1 * x)) (Real.exp (α 2 * x)) := by
    intro x hx
    have ht_pos : ∀ i, 0 < (Real.exp (α i * x) - 1)⁻¹ := fun i ↦
      inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (hα_pos i) hx)))
    dsimp only [dF, soF]
    rw [coordDeriv_twoOutOfThree_claytonOne_exp hα_pos hx 0,
      coordDeriv_twoOutOfThree_claytonOne_exp hα_pos hx 1]; dsimp only
    rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      deriv_claytonGen_one (add_pos (ht_pos 0) (ht_pos 1)),
      deriv_claytonGen_one (add_pos (ht_pos 0) (ht_pos 2)),
      deriv_claytonGen_one (add_pos (ht_pos 1) (ht_pos 0)),
      deriv_claytonGen_one (add_pos (ht_pos 1) (ht_pos 2)),
      deriv_claytonGen_one (add_pos (add_pos (ht_pos 0) (ht_pos 1)) (ht_pos 2)), hα0, hα1]; ring
  have hpt : ∀ {r : ℝ}, 0 < r →
      soF (Real.exp (α 0 * (2 * Real.log r))) (Real.exp (α 1 * (2 * Real.log r)))
        (Real.exp (α 2 * (2 * Real.log r))) = soF (r ^ 2) (r ^ 5) (r ^ 8) := fun hr ↦ by
    rw [hα0, hα1, hα2, show (1 : ℝ) * (2 * Real.log _) = 2 * Real.log _ by ring,
      show (5 / 2 : ℝ) * (2 * Real.log _) = 5 * Real.log _ by ring,
      show (4 : ℝ) * (2 * Real.log _) = 8 * Real.log _ by ring,
      exp_mul_log_eq_pow hr (m := 2) (by norm_num), exp_mul_log_eq_pow hr (m := 5) (by norm_num),
      exp_mul_log_eq_pow hr (m := 8) (by norm_num)]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hx1 : 0 < 2 * Real.log (11 / 10 : ℝ) := mul_pos two_pos (Real.log_pos (by norm_num))
  have hx2 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hformula hx1, hpt (by norm_num)]
    exact mul_neg_of_pos_of_neg hx1 (by dsimp only [soF]; norm_num)
  · rw [hformula hx2, hlog4, hpt two_pos]
    exact mul_pos (hlog4 ▸ hx2) (by dsimp only [soF]; norm_num)

end Papers.arxiv_2604_26026
