module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Marie Antonio Miñoza, "UltraLIF: Fully
   Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra",
   arXiv:2602.11206 (v1), https://arxiv.org/abs/2602.11206v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2602_11206.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Max-Plus Semiring, Log-Sum-Exp Convergence, and Tropical Ultradiscretization

Formalizes the algebraic foundations of the max-plus semiring, the temperature-scaled
log-sum-exp (`LSE_ε`) convergence bounds and derivatives, the exponential error decay under a
unique maximum, the temporal UltraLIF and spatial UltraDLIF ultradiscretization derivations,
the tropical limit theorem, and the softplus-to-ReLU connection.

## Main declarations

- `Papers.arxiv_2602_11206.maxTropical_withBot_semiring_laws`, `maxPlusAdd_comm`,
  `maxPlusAdd_assoc`, `maxPlusMul_add_distrib`: max-plus semiring properties on
  `MaxTropical (WithBot ℝ)` and `ℝ`.
- `Papers.arxiv_2602_11206.sup'_le_lseTemp`, `lseTemp_le_sup'_add_mul_log_card`,
  `tendsto_lseTemp_nhdsGT`, `hasDerivAt_lseTemp_update`, `hasFDerivAt_lseFin`,
  `softmaxTemp_pos`, `softmaxTemp_le_one`, `softmaxTemp_lt_one`, `softmaxTemp_singleton_self`:
  LSE bounds, tropical limit, gradients, and softmax range bounds.
- `Papers.arxiv_2602_11206.lseTemp_sub_max_bounds`, `isBigO_lseTemp_sub_max`: exponential
  decay of `LSE_ε(x) - M` when the maximum is unique with gap `δ > 0`.
- `Papers.arxiv_2602_11206.ultradiscretizeMap_mul`, `ultradiscretizeMap_add`,
  `lifDiscreteStep_ultradiscretize_eq`, `tendsto_ultralifPreVoltage`,
  `diffusionDiscreteStep_one_third`, `tendsto_lseFin_three`: ultradiscretization derivations.
- `Papers.arxiv_2602_11206.softMaxPlus_comm`, `softMaxPlus_assoc`, `add_softMaxPlus_distrib`,
  `ultradiscretizeEquiv`, `tendsto_softMaxPlus_nhdsGT`, `tendsto_ultralifPreVoltage_singleStep`:
  the tropical limit theorem.
- `Papers.arxiv_2602_11206.softplusTemp_eq`, `tendsto_softplusTemp_nhdsGT`: softplus formula and
  convergence to ReLU as `ε → 0⁺`.

## Source correspondence

Compiled source: `main_arxiv.tex` (`arXiv:2602.11206v1`):
- Section 3.1: `maxTropical_withBot_semiring_laws` and
  `maxPlusAdd`/`maxPlusMul` laws.
- Section 3.2 (`\label{lem:lse_convergence}`, lines 166–168): `sup'_le_lseTemp`,
  `lseTemp_le_sup'_add_mul_log_card`, `tendsto_lseTemp_nhdsGT`, `hasDerivAt_lseTemp_update`,
  `hasFDerivAt_lseFin`, `softmaxTemp_pos`, `softmaxTemp_lt_one`, `lseTemp_sub_max_bounds`,
  `isBigO_lseTemp_sub_max`.
- Section 4.1:
  `ultradiscretizeMap_mul`, `ultradiscretizeMap_add`, `lifDiscreteStep_ultradiscretize_eq`,
  `tendsto_ultralifPreVoltage`, `diffusionDiscreteStep_one_third`, `tendsto_lseFin_three`.
- Section 5.4: `softMaxPlus_comm`, `softMaxPlus_assoc`,
  `add_softMaxPlus_distrib`, `ultradiscretizeEquiv`, `tendsto_softMaxPlus_nhdsGT`,
  `tendsto_ultralifPreVoltage_singleStep`.
- Appendix B: `softplusTemp_eq`, `tendsto_softplusTemp_nhdsGT`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2602_11206

open Filter Topology

/-! ### Section 3.1: The Max-Plus Semiring -/

/-- Commutative semiring laws and tropical operation definitions on `MaxTropical (WithBot ℝ)`:
`0` represents `⊥` (`-∞`), `1` represents `0`, addition is `max`, multiplication is `+`, and the
`CommSemiring` axioms hold (`add_comm`, `add_assoc`, `zero_add`, `mul_comm`, `mul_assoc`,
`one_mul`, `zero_mul`, `left_distrib`). -/
theorem maxTropical_withBot_semiring_laws (a b c : MaxTropical (WithBot ℝ)) :
    MaxTropical.untrop (0 : MaxTropical (WithBot ℝ)) = ⊥ ∧
    MaxTropical.untrop (1 : MaxTropical (WithBot ℝ)) = (0 : WithBot ℝ) ∧
    MaxTropical.untrop (a + b) = max (MaxTropical.untrop a) (MaxTropical.untrop b) ∧
    MaxTropical.untrop (a * b) = MaxTropical.untrop a + MaxTropical.untrop b ∧
    a + b = b + a ∧
    (a + b) + c = a + (b + c) ∧
    0 + a = a ∧
    a * b = b * a ∧
    (a * b) * c = a * (b * c) ∧
    1 * a = a ∧
    0 * a = 0 ∧
    a * (b + c) = a * b + a * c :=
  ⟨rfl, rfl, rfl, rfl, add_comm a b, add_assoc a b c, zero_add a, mul_comm a b,
   mul_assoc a b c, one_mul a, zero_mul a, left_distrib a b c⟩

/-- Embedding finite reals into `MaxTropical (WithBot ℝ)` sends `maxPlusAdd` to `+`. -/
theorem maxTropical_trop_coe_add (a b : ℝ) :
    MaxTropical.trop (a : WithBot ℝ) + MaxTropical.trop (b : WithBot ℝ) =
      MaxTropical.trop ((maxPlusAdd a b : ℝ) : WithBot ℝ) := by
  rw [maxPlusAdd_def]
  apply MaxTropical.untrop_injective
  simp

/-- Embedding finite reals into `MaxTropical (WithBot ℝ)` sends `maxPlusMul` to `*`. -/
theorem maxTropical_trop_coe_mul (a b : ℝ) :
    MaxTropical.trop (a : WithBot ℝ) * MaxTropical.trop (b : WithBot ℝ) =
      MaxTropical.trop ((maxPlusMul a b : ℝ) : WithBot ℝ) := by
  rw [maxPlusMul_def]
  apply MaxTropical.untrop_injective
  simp

/-- Commutativity of tropical addition `a ⊕ b = max a b` on `ℝ`. -/
theorem maxPlusAdd_comm (a b : ℝ) : maxPlusAdd a b = maxPlusAdd b a := by
  simp [maxPlusAdd_def, max_comm]

/-- Associativity of tropical addition `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)` on `ℝ`. -/
theorem maxPlusAdd_assoc (a b c : ℝ) :
    maxPlusAdd (maxPlusAdd a b) c = maxPlusAdd a (maxPlusAdd b c) := by
  simp [maxPlusAdd_def, max_assoc]

/-- Idempotence of tropical addition `a ⊕ a = a` on `ℝ`. -/
theorem maxPlusAdd_idem (a : ℝ) : maxPlusAdd a a = a := by
  simp [maxPlusAdd_def]

/-- Commutativity of tropical multiplication `a ⊙ b = a + b` on `ℝ`. -/
theorem maxPlusMul_comm (a b : ℝ) : maxPlusMul a b = maxPlusMul b a := by
  simp [maxPlusMul_def, add_comm]

/-- Associativity of tropical multiplication `(a ⊙ b) ⊙ c = a ⊙ (b ⊙ c)` on `ℝ`. -/
theorem maxPlusMul_assoc (a b c : ℝ) :
    maxPlusMul (maxPlusMul a b) c = maxPlusMul a (maxPlusMul b c) := by
  simp [maxPlusMul_def, add_assoc]

/-- Right multiplicative identity `a ⊙ 0 = a` on `ℝ`. -/
theorem maxPlusMul_zero (a : ℝ) : maxPlusMul a 0 = a := by
  simp [maxPlusMul_def]

/-- Left multiplicative identity `0 ⊙ a = a` on `ℝ`. -/
theorem zero_maxPlusMul (a : ℝ) : maxPlusMul 0 a = a := by
  simp [maxPlusMul_def]

/-- Left distributivity `c ⊙ (a ⊕ b) = (c ⊙ a) ⊕ (c ⊙ b)` on `ℝ`. -/
theorem maxPlusMul_add_distrib (c a b : ℝ) :
    maxPlusMul c (maxPlusAdd a b) = maxPlusAdd (maxPlusMul c a) (maxPlusMul c b) := by
  simp [maxPlusMul_def, maxPlusAdd_def, add_max]

/-- Right distributivity `(a ⊕ b) ⊙ c = (a ⊙ c) ⊕ (b ⊙ c)` on `ℝ`. -/
theorem add_maxPlusMul_distrib (a b c : ℝ) :
    maxPlusMul (maxPlusAdd a b) c = maxPlusAdd (maxPlusMul a c) (maxPlusMul b c) := by
  simp [maxPlusMul_def, maxPlusAdd_def, max_add]

/-! ### Section 3.2: Log-Sum-Exp Bounds, Limit, Gradients, and Unique-Maximum Decay -/

private lemma sup'_div_eq_div_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    s.sup' hs (fun i ↦ x i / ε) = s.sup' hs x / ε := by
  apply le_antisymm
  · refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact div_le_div_of_nonneg_right (Finset.le_sup' x hi) hε.le
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs x
    rw [hmax]
    exact Finset.le_sup' (fun i ↦ x i / ε) hi₀

private lemma sup'_fin2 (a b : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (![a, b] : Fin 2 → ℝ) = max a b := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left a b
    · exact le_max_right a b
  · exact max_le
      (Finset.le_sup' (![a, b] : Fin 2 → ℝ) (Finset.mem_univ 0))
      (Finset.le_sup' (![a, b] : Fin 2 → ℝ) (Finset.mem_univ 1))

private lemma sup'_fin3 (a b c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (![a, b, c] : Fin 3 → ℝ) = max a (max b c) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left a (max b c)
    · exact le_max_of_le_right (le_max_left b c)
    · exact le_max_of_le_right (le_max_right b c)
  · refine max_le (Finset.le_sup' (![a, b, c] : Fin 3 → ℝ) (Finset.mem_univ 0)) ?_
    exact max_le
      (Finset.le_sup' (![a, b, c] : Fin 3 → ℝ) (Finset.mem_univ 1))
      (Finset.le_sup' (![a, b, c] : Fin 3 → ℝ) (Finset.mem_univ 2))

/-- Lower bound `max_{i ∈ s} x_i ≤ LSE_ε(x)` for `ε > 0` (Lemma `lem:lse_convergence`). -/
theorem sup'_le_lseTemp {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    s.sup' hs x ≤ lseTemp s ε x := by
  rw [lseTemp_def]
  have h1 := Finset.sup'_le_logSumExp hs (fun i ↦ x i / ε)
  rw [sup'_div_eq_div_sup' hs hε x] at h1
  calc s.sup' hs x = ε * (s.sup' hs x / ε) := (mul_div_cancel₀ _ hε.ne').symm
    _ ≤ ε * s.logSumExp (fun i ↦ x i / ε) := mul_le_mul_of_nonneg_left h1 hε.le

/-- Upper bound `LSE_ε(x) ≤ max_{i ∈ s} x_i + ε * log |s|` for `ε > 0`
(Lemma `lem:lse_convergence`). -/
theorem lseTemp_le_sup'_add_mul_log_card {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    lseTemp s ε x ≤ s.sup' hs x + ε * Real.log s.card := by
  rw [lseTemp_def]
  have h1 := Finset.logSumExp_le_sup'_add_log_card hs (fun i ↦ x i / ε)
  rw [sup'_div_eq_div_sup' hs hε x] at h1
  calc ε * s.logSumExp (fun i ↦ x i / ε)
      ≤ ε * (s.sup' hs x / ε + Real.log s.card) := mul_le_mul_of_nonneg_left h1 hε.le
    _ = s.sup' hs x + ε * Real.log s.card := by
        rw [mul_add, mul_div_cancel₀ _ hε.ne']

/-- Symmetric error bound `|LSE_ε(x) - max_{i ∈ s} x_i| ≤ ε * log |s|` for `ε > 0`. -/
theorem abs_lseTemp_sub_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    |lseTemp s ε x - s.sup' hs x| ≤ ε * Real.log s.card := by
  rw [abs_le]
  constructor
  · have h := sup'_le_lseTemp hs hε x
    have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have hlog : 0 ≤ ε * Real.log s.card := mul_nonneg hε.le (Real.log_nonneg hcard)
    linarith
  · linarith [lseTemp_le_sup'_add_mul_log_card hs hε x]

/-- Error bound `|LSE_ε(x) - max_i x_i| ≤ ε * log n` on `Fin n` for `n > 0` and `ε > 0`. -/
theorem abs_lseFin_sub_sup'_le {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) (x : Fin n → ℝ) :
    |lseFin ε x - Finset.univ.sup' Finset.univ_nonempty x| ≤ ε * Real.log n := by
  rw [lseFin_def]
  simpa using abs_lseTemp_sub_sup'_le (Finset.univ_nonempty (α := Fin n)) hε x

/-- Tropical limit `lim_{ε → 0⁺} LSE_ε(x) = max_{i ∈ s} x_i` (Lemma `lem:lse_convergence`). -/
theorem tendsto_lseTemp_nhdsGT {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Tendsto (fun ε ↦ lseTemp s ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (s.sup' hs x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ ↦ s.sup' hs x) (h := fun ε ↦ s.sup' hs x + ε * Real.log s.card)
    tendsto_const_nhds ?_ ?_ ?_
  · have h0 : Tendsto (fun ε : ℝ ↦ s.sup' hs x + ε * Real.log s.card)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (s.sup' hs x + 0 * Real.log s.card)) :=
      tendsto_const_nhds.add ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds |>.mul
        tendsto_const_nhds)
    simpa using h0
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact sup'_le_lseTemp hs hε x
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact lseTemp_le_sup'_add_mul_log_card hs hε x

/-- Tropical limit `lim_{ε → 0⁺} LSE_ε(x) = max_i x_i` on `Fin n` for `n > 0`. -/
theorem tendsto_lseFin_nhdsGT {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    Tendsto (fun ε ↦ lseFin ε x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Finset.univ.sup' Finset.univ_nonempty x)) := by
  simpa [lseFin_def] using tendsto_lseTemp_nhdsGT (Finset.univ_nonempty (α := Fin n)) x

/-- Partial derivative `∂ LSE_ε(x) / ∂ x_j = softmax(x / ε)_j` for `j ∈ s` and `ε ≠ 0`
(Lemma `lem:lse_convergence`). -/
theorem hasDerivAt_lseTemp_update {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {ε : ℝ} (hε : ε ≠ 0) (x : ι → ℝ) {j : ι} (hj : j ∈ s) :
    HasDerivAt (fun t ↦ lseTemp s ε (Function.update x j t)) (softmaxTemp s ε x j) (x j) := by
  have hterm : ∀ i ∈ s, HasDerivAt (fun t ↦ Real.exp (Function.update x j t i / ε))
      (if i = j then Real.exp (x j / ε) * (1 / ε) else 0) (x j) := by
    intro i _
    by_cases hij : i = j
    · subst hij
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / ε) (1 / ε) (x i) :=
        (hasDerivAt_id (x i)).div_const ε
      simpa using hdiv.exp
    · have hconst : (fun t ↦ Real.exp (Function.update x j t i / ε)) =
          fun _ ↦ Real.exp (x i / ε) := by
        ext t
        simp [Function.update_of_ne hij]
      rw [hconst, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact hasDerivAt_const (x j) (Real.exp (x i / ε))
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ i ∈ s, Real.exp (Function.update x j t i / ε))
      (Real.exp (x j / ε) * (1 / ε)) (x j) := by
    have hsum0 := HasDerivAt.sum hterm
    have hsum_eq : (∑ i ∈ s, fun t ↦ Real.exp (Function.update x j t i / ε)) =
        fun t ↦ ∑ i ∈ s, Real.exp (Function.update x j t i / ε) := by
      ext t
      exact Finset.sum_apply t s _
    rw [hsum_eq, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hj h] at hsum0
    exact hsum0
  have hpos : ∑ i ∈ s, Real.exp (Function.update x j (x j) i / ε) ≠ 0 := by
    simp only [Function.update_eq_self]
    exact (Finset.sum_exp_pos ⟨j, hj⟩ (fun i ↦ x i / ε)).ne'
  have hlog : HasDerivAt (fun t ↦ Real.log (∑ i ∈ s, Real.exp (Function.update x j t i / ε)))
      ((Real.exp (x j / ε) * (1 / ε)) / ∑ i ∈ s, Real.exp (x i / ε)) (x j) := by
    simpa only [Function.update_eq_self] using hsum_deriv.log hpos
  have hmul : HasDerivAt (fun t ↦ ε * Real.log (∑ i ∈ s, Real.exp (Function.update x j t i / ε)))
      (ε * ((Real.exp (x j / ε) * (1 / ε)) / ∑ i ∈ s, Real.exp (x i / ε))) (x j) :=
    hlog.const_mul ε
  have heq : (fun t ↦ lseTemp s ε (Function.update x j t)) =
      fun t ↦ ε * Real.log (∑ i ∈ s, Real.exp (Function.update x j t i / ε)) := by
    ext t
    rw [lseTemp_def, Finset.logSumExp_def]
  rw [heq]
  convert hmul using 1
  rw [softmaxTemp_def, Finset.softmax_apply]
  field_simp

/-- Fréchet derivative `∇ LSE_ε(x) = ∑ j, softmax(x / ε)_j • proj_j` on `Fin n`
(Lemma `lem:lse_convergence`). -/
theorem hasFDerivAt_lseFin {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (x : Fin n → ℝ) :
    HasFDerivAt (lseFin ε)
      (∑ j : Fin n, softmaxFin ε x j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  by_cases hn : n = 0
  · subst hn
    have hconst : lseFin (n := 0) ε = fun _ ↦ 0 := by
      ext y
      rw [lseFin_def, lseTemp_def, Finset.univ_eq_empty, Finset.logSumExp_empty, mul_zero]
    rw [hconst, Finset.univ_eq_empty, Finset.sum_empty]
    exact hasFDerivAt_const 0 x
  · have : NeZero n := ⟨hn⟩
    let projJ (j : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun y : Fin n → ℝ ↦ Real.exp (y j / ε))
          ((Real.exp (x j / ε) * ε⁻¹) • projJ j) x := by
      intro j _
      have hproj : HasFDerivAt (fun y : Fin n → ℝ ↦ y j) (projJ j) x :=
        (projJ j).hasFDerivAt
      have hdiv : HasFDerivAt (fun y : Fin n → ℝ ↦ y j / ε) (ε⁻¹ • projJ j) x := by
        simpa only [div_eq_inv_mul] using hproj.const_mul ε⁻¹
      simpa only [smul_smul, mul_comm (Real.exp (x j / ε))] using hdiv.exp
    have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ j : Fin n, Real.exp (y j / ε))
        (∑ j : Fin n, (Real.exp (x j / ε) * ε⁻¹) • projJ j) x := by
      have hsum0 := HasFDerivAt.sum hterm
      have hsum_eq : (∑ j : Fin n, fun y : Fin n → ℝ ↦ Real.exp (y j / ε)) =
          fun y : Fin n → ℝ ↦ ∑ j : Fin n, Real.exp (y j / ε) := by
        ext y
        exact Finset.sum_apply y Finset.univ _
      rw [hsum_eq] at hsum0
      exact hsum0
    have hpos : ∑ j : Fin n, Real.exp (x j / ε) ≠ 0 :=
      (Finset.sum_exp_pos Finset.univ_nonempty (fun j ↦ x j / ε)).ne'
    have hlog : HasFDerivAt (fun y : Fin n → ℝ ↦ Real.log (∑ j : Fin n, Real.exp (y j / ε)))
        ((∑ j : Fin n, Real.exp (x j / ε))⁻¹ •
          ∑ j : Fin n, (Real.exp (x j / ε) * ε⁻¹) • projJ j) x :=
      hsum.log hpos
    have hmul : HasFDerivAt (fun y : Fin n → ℝ ↦ ε * Real.log (∑ j : Fin n, Real.exp (y j / ε)))
        (ε • ((∑ j : Fin n, Real.exp (x j / ε))⁻¹ •
          ∑ j : Fin n, (Real.exp (x j / ε) * ε⁻¹) • projJ j)) x :=
      hlog.const_mul ε
    have heq : lseFin ε =
        fun y : Fin n → ℝ ↦ ε * Real.log (∑ j : Fin n, Real.exp (y j / ε)) := by
      ext y
      rw [lseFin_def, lseTemp_def, Finset.logSumExp_def]
    rw [heq]
    convert hmul using 1
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, softmaxFin_def, softmaxTemp_def, Finset.softmax_apply]
    congr 1
    field_simp

/-- Fréchet derivative of `lseFin ε` written via `LinearMap.toContinuousLinearMap` on
`LinearMap.proj (R := ℝ) j`. -/
theorem hasFDerivAt_lseFin_linearMap {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (x : Fin n → ℝ) :
    HasFDerivAt (lseFin ε)
      ((∑ j : Fin n, softmaxFin ε x j •
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).toContinuousLinearMap) x := by
  have hlin : (∑ j : Fin n, softmaxFin ε x j •
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).toContinuousLinearMap =
      ∑ j : Fin n, softmaxFin ε x j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    rfl
  rw [hlin]
  exact hasFDerivAt_lseFin hε x

/-- Strict positivity `0 < softmax(x / ε)_j` for nonempty `s` (Lemma `lem:lse_convergence`). -/
theorem softmaxTemp_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ε : ℝ) (x : ι → ℝ) (j : ι) :
    0 < softmaxTemp s ε x j := by
  rw [softmaxTemp_def]
  exact Finset.softmax_pos hs (fun i ↦ x i / ε) j

/-- Upper bound `softmax(x / ε)_j ≤ 1` for `j ∈ s` (Lemma `lem:lse_convergence`). -/
theorem softmaxTemp_le_one {ι : Type*} (s : Finset ι) (ε : ℝ) (x : ι → ℝ)
    {j : ι} (hj : j ∈ s) :
    softmaxTemp s ε x j ≤ 1 := by
  rw [softmaxTemp_def]
  exact Finset.softmax_le_one (fun i ↦ x i / ε) hj

/-- Strict upper bound `softmax(x / ε)_j < 1` whenever `2 ≤ s.card` and `j ∈ s`
(Lemma `lem:lse_convergence`). -/
theorem softmaxTemp_lt_one {ι : Type*} {s : Finset ι} (hcard : 2 ≤ s.card)
    (ε : ℝ) (x : ι → ℝ) {j : ι} (hj : j ∈ s) :
    softmaxTemp s ε x j < 1 := by
  classical
  have hs : s.Nonempty := ⟨j, hj⟩
  obtain ⟨k, hk, hkj⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hcard) j
  have hsum : ∑ i ∈ s, softmaxTemp s ε x i = 1 := by
    simp only [softmaxTemp_def]
    exact Finset.sum_softmax hs (fun i ↦ x i / ε)
  have hk_pos : 0 < softmaxTemp s ε x k := softmaxTemp_pos hs ε x k
  have hsub : ({j, k} : Finset ι) ⊆ s := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hj
    · rcases Finset.mem_singleton.mp hi' with rfl
      exact hk
  have hle : softmaxTemp s ε x j + softmaxTemp s ε x k ≤ ∑ i ∈ s, softmaxTemp s ε x i := by
    have hpair : ∑ i ∈ ({j, k} : Finset ι), softmaxTemp s ε x i =
        softmaxTemp s ε x j + softmaxTemp s ε x k :=
      Finset.sum_pair hkj.symm
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
      (softmaxTemp_pos hs ε x i).le
  linarith

/-- Boundary equality `softmax(x / ε)_j = 1` when `s = {j}`. -/
theorem softmaxTemp_singleton_self {ι : Type*} (j : ι) (ε : ℝ) (x : ι → ℝ) :
    softmaxTemp {j} ε x j = 1 := by
  rw [softmaxTemp_def]
  exact Finset.softmax_singleton_self j (fun i ↦ x i / ε)

/-- Strict positivity `0 < softmaxFin ε x j` on `Fin n` for `n > 0`. -/
theorem softmaxFin_pos {n : ℕ} [NeZero n] (ε : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    0 < softmaxFin ε x j := by
  rw [softmaxFin_def]
  exact softmaxTemp_pos Finset.univ_nonempty ε x j

/-- Upper bound `softmaxFin ε x j ≤ 1` on `Fin n`. -/
theorem softmaxFin_le_one {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    softmaxFin ε x j ≤ 1 := by
  rw [softmaxFin_def]
  exact softmaxTemp_le_one Finset.univ ε x (Finset.mem_univ j)

/-- Strict upper bound `softmaxFin ε x j < 1` on `Fin n` whenever `2 ≤ n`. -/
theorem softmaxFin_lt_one {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    softmaxFin ε x j < 1 := by
  rw [softmaxFin_def]
  exact softmaxTemp_lt_one (by simpa using hn) ε x (Finset.mem_univ j)

/-- Simplex normalization `∑ j : Fin n, softmaxFin ε x j = 1` for `n > 0`. -/
theorem sum_softmaxFin {n : ℕ} [NeZero n] (ε : ℝ) (x : Fin n → ℝ) :
    ∑ j : Fin n, softmaxFin ε x j = 1 := by
  simp only [softmaxFin_def, softmaxTemp_def]
  exact Finset.sum_softmax Finset.univ_nonempty (fun i ↦ x i / ε)

/-- Quantitative exponential error bound `0 ≤ LSE_ε(x) - M ≤ (|s| - 1) * ε * exp(-δ / ε)` when
`iStar ∈ s` attains `x iStar = M` and all other elements satisfy `x i ≤ M - δ`
(Remark in Section 3.2, `main_arxiv.tex:166-168`). -/
theorem lseTemp_sub_max_bounds {ι : Type*} {s : Finset ι}
    {iStar : ι} (hiStar : iStar ∈ s) {x : ι → ℝ} {M δ ε : ℝ}
    (hxStar : x iStar = M) (hgap : ∀ i ∈ s, i ≠ iStar → x i ≤ M - δ)
    (hε : 0 < ε) :
    0 ≤ lseTemp s ε x - M ∧
      lseTemp s ε x - M ≤ ((s.card - 1 : ℕ) : ℝ) * ε * Real.exp (-δ / ε) := by
  classical
  have hs : s.Nonempty := ⟨iStar, hiStar⟩
  refine ⟨?_, ?_⟩
  · have hle : M ≤ s.sup' hs x := hxStar ▸ Finset.le_sup' x hiStar
    linarith [sup'_le_lseTemp hs hε x]
  · have hsum_pos : 0 < ∑ i ∈ s, Real.exp (x i / ε) :=
      Finset.sum_exp_pos hs (fun i ↦ x i / ε)
    have hsplit : ∑ i ∈ s, Real.exp (x i / ε) =
        Real.exp (M / ε) + ∑ i ∈ s.erase iStar, Real.exp (x i / ε) := by
      rw [← hxStar, ← Finset.add_sum_erase s (fun i ↦ Real.exp (x i / ε)) hiStar]
    have herase_le : ∑ i ∈ s.erase iStar, Real.exp (x i / ε) ≤
        ((s.card - 1 : ℕ) : ℝ) * (Real.exp (M / ε) * Real.exp (-δ / ε)) := by
      have hterm : ∀ i ∈ s.erase iStar,
          Real.exp (x i / ε) ≤ Real.exp (M / ε) * Real.exp (-δ / ε) := by
        intro i hi
        obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
        have hxi : x i / ε ≤ M / ε + (-δ / ε) := by
          have := div_le_div_of_nonneg_right (hgap i his hne) hε.le
          linarith [sub_div M δ ε, neg_div ε δ]
        calc Real.exp (x i / ε) ≤ Real.exp (M / ε + (-δ / ε)) := Real.exp_le_exp.mpr hxi
          _ = Real.exp (M / ε) * Real.exp (-δ / ε) := Real.exp_add _ _
      calc ∑ i ∈ s.erase iStar, Real.exp (x i / ε)
          ≤ ∑ _ ∈ s.erase iStar, (Real.exp (M / ε) * Real.exp (-δ / ε)) :=
            Finset.sum_le_sum hterm
        _ = ((s.erase iStar).card : ℝ) * (Real.exp (M / ε) * Real.exp (-δ / ε)) := by
            simp
        _ = ((s.card - 1 : ℕ) : ℝ) * (Real.exp (M / ε) * Real.exp (-δ / ε)) := by
            rw [Finset.card_erase_of_mem hiStar]
    have hsum_le : ∑ i ∈ s, Real.exp (x i / ε) ≤
        Real.exp (M / ε) * (1 + ((s.card - 1 : ℕ) : ℝ) * Real.exp (-δ / ε)) := by
      linarith
    have hfactor_pos : 0 < 1 + ((s.card - 1 : ℕ) : ℝ) * Real.exp (-δ / ε) := by
      positivity
    have hlog_le : s.logSumExp (fun i ↦ x i / ε) ≤
        M / ε + ((s.card - 1 : ℕ) : ℝ) * Real.exp (-δ / ε) := by
      rw [Finset.logSumExp_def]
      calc Real.log (∑ i ∈ s, Real.exp (x i / ε))
          ≤ Real.log (Real.exp (M / ε) * (1 + ((s.card - 1 : ℕ) : ℝ) * Real.exp (-δ / ε))) :=
            Real.log_le_log hsum_pos hsum_le
        _ = M / ε + Real.log (1 + ((s.card - 1 : ℕ) : ℝ) * Real.exp (-δ / ε)) := by
            rw [Real.log_mul (Real.exp_pos _).ne' hfactor_pos.ne', Real.log_exp]
        _ ≤ M / ε + ((s.card - 1 : ℕ) : ℝ) * Real.exp (-δ / ε) := by
            have := Real.log_le_sub_one_of_pos hfactor_pos
            linarith
    rw [lseTemp_def]
    calc ε * s.logSumExp (fun i ↦ x i / ε) - M
        ≤ ε * (M / ε + ((s.card - 1 : ℕ) : ℝ) * Real.exp (-δ / ε)) - M := by
          linarith [mul_le_mul_of_nonneg_left hlog_le hε.le]
      _ = ((s.card - 1 : ℕ) : ℝ) * ε * Real.exp (-δ / ε) := by
          rw [mul_add, mul_div_cancel₀ _ hε.ne']
          ring

/-- Asymptotic exponential decay `LSE_ε(x) - M = O(ε * exp(-δ / ε))` as `ε → 0⁺` under a
unique maximum with gap `δ > 0` (Remark in Section 3.2, `main_arxiv.tex:166-168`). -/
theorem isBigO_lseTemp_sub_max {ι : Type*} {s : Finset ι}
    {iStar : ι} (hiStar : iStar ∈ s) {x : ι → ℝ} {M δ : ℝ}
    (hxStar : x iStar = M) (hgap : ∀ i ∈ s, i ≠ iStar → x i ≤ M - δ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ lseTemp s ε x - M) (fun ε ↦ ε * Real.exp (-δ / ε)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((s.card - 1 : ℕ) : ℝ), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨hlow, hhigh⟩ := lseTemp_sub_max_bounds hiStar hxStar hgap hε
  have hrhs_nonneg : 0 ≤ ε * Real.exp (-δ / ε) := by positivity
  rw [Real.norm_of_nonneg hlow, Real.norm_of_nonneg hrhs_nonneg]
  calc lseTemp s ε x - M ≤ ((s.card - 1 : ℕ) : ℝ) * ε * Real.exp (-δ / ε) := hhigh
    _ = ((s.card - 1 : ℕ) : ℝ) * (ε * Real.exp (-δ / ε)) := by ring

/-! ### Section 4.1: Ultradiscretization Derivations for UltraLIF and UltraDLIF -/

/-- Ultradiscretization maps multiplication to addition:
`D_ε(x * y) = D_ε(x) + D_ε(y)` for `x, y > 0`. -/
theorem ultradiscretizeMap_mul (ε : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ultradiscretizeMap ε (x * y) = ultradiscretizeMap ε x + ultradiscretizeMap ε y := by
  simp only [ultradiscretizeMap_def]
  rw [Real.log_mul hx.ne' hy.ne', mul_add]

/-- Inverse ultradiscretization maps addition to multiplication:
`exp(X / ε) * exp(Y / ε) = exp((X + Y) / ε)`. -/
theorem invUltradiscretizeMap_add (ε X Y : ℝ) :
    invUltradiscretizeMap ε X * invUltradiscretizeMap ε Y =
      invUltradiscretizeMap ε (X + Y) := by
  simp only [invUltradiscretizeMap_def, ← Real.exp_add, add_div]

/-- Ultradiscretization maps addition to smoothed tropical addition:
`D_ε(x + y) = D_ε(x) ⊕_ε D_ε(y)` for `x, y > 0` and `ε ≠ 0`. -/
theorem ultradiscretizeMap_add {ε : ℝ} (hε : ε ≠ 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ultradiscretizeMap ε (x + y) =
      softMaxPlus ε (ultradiscretizeMap ε x) (ultradiscretizeMap ε y) := by
  simp only [ultradiscretizeMap_def, softMaxPlus_def]
  rw [mul_div_cancel_left₀ _ hε, mul_div_cancel_left₀ _ hε,
    Real.exp_log hx, Real.exp_log hy]

/-- Inverse ultradiscretization intertwines addition and `softMaxPlus`. -/
theorem invUltradiscretizeMap_softMaxPlus {ε : ℝ} (hε : ε ≠ 0) (X Y : ℝ) :
    invUltradiscretizeMap ε X + invUltradiscretizeMap ε Y =
      invUltradiscretizeMap ε (softMaxPlus ε X Y) := by
  have hpos : 0 < Real.exp (X / ε) + Real.exp (Y / ε) := by positivity
  simp only [invUltradiscretizeMap_def, softMaxPlus_def]
  rw [mul_div_cancel_left₀ _ hε, Real.exp_log hpos]

/-- Under exponential substitution `v = exp(V / ε)`, `I = exp(J / ε)`, `τ = exp(T / ε)`,
the forward-Euler LIF step `\label{eq:lif_discrete}` becomes `exp(softMaxPlus ε (V + T) J / ε)`. -/
theorem lifDiscreteStep_ultradiscretize_eq {ε : ℝ} (hε : ε ≠ 0) (T V J : ℝ) :
    lifDiscreteStep (invUltradiscretizeMap ε T) (invUltradiscretizeMap ε V)
        (invUltradiscretizeMap ε J) =
      invUltradiscretizeMap ε (softMaxPlus ε (V + T) J) := by
  rw [lifDiscreteStep_def, mul_comm (invUltradiscretizeMap ε T),
    invUltradiscretizeMap_add, invUltradiscretizeMap_softMaxPlus hε]

/-- Applying `D_ε` to the ultradiscretized LIF step yields `softMaxPlus ε (V + T) J`. -/
theorem ultradiscretizeMap_lifDiscreteStep {ε : ℝ} (hε : ε ≠ 0) (T V J : ℝ) :
    ultradiscretizeMap ε
        (lifDiscreteStep (invUltradiscretizeMap ε T) (invUltradiscretizeMap ε V)
          (invUltradiscretizeMap ε J)) =
      softMaxPlus ε (V + T) J := by
  have hpos : 0 < lifDiscreteStep (invUltradiscretizeMap ε T) (invUltradiscretizeMap ε V)
      (invUltradiscretizeMap ε J) := by
    rw [lifDiscreteStep_def]
    simp only [invUltradiscretizeMap_def]
    positivity
  rw [lifDiscreteStep_ultradiscretize_eq hε, ultradiscretizeMap_def, invUltradiscretizeMap_def,
    Real.log_exp, mul_div_cancel₀ _ hε]

/-- Balanced diffusion parameter `α = 1 / 3` eliminates subtraction in the explicit
finite-difference spatial diffusion stencil. -/
theorem diffusionDiscreteStep_one_third (vL vC vR : ℝ) :
    diffusionDiscreteStep (1 / 3) vL vC vR = (vL + vC + vR) / 3 := by
  rw [diffusionDiscreteStep_def]
  ring

/-- Three-point spatial `LSE_ε(v_{i-1}, v_i, v_{i+1})` converges as `ε → 0⁺` to morphological
dilation `max(v_{i-1}, v_i, v_{i+1})`. -/
theorem tendsto_lseFin_three (vL vC vR : ℝ) :
    Tendsto (fun ε ↦ lseFin ε ![vL, vC, vR]) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (spatialMaxStep vL vC vR)) := by
  rw [spatialMaxStep_def, ← sup'_fin3]
  exact tendsto_lseFin_nhdsGT ![vL, vC, vR]

/-- Ultradiscretization of the uniform 3-point spatial average converges as `ε → 0⁺` to
`spatialMaxStep vL vC vR`. -/
theorem tendsto_ultradiscretize_diffusion_one_third (vL vC vR : ℝ) :
    Tendsto (fun ε ↦ ultradiscretizeMap ε
        (diffusionDiscreteStep (1 / 3) (invUltradiscretizeMap ε vL)
          (invUltradiscretizeMap ε vC) (invUltradiscretizeMap ε vR)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (spatialMaxStep vL vC vR)) := by
  have heq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ultradiscretizeMap ε
        (diffusionDiscreteStep (1 / 3) (invUltradiscretizeMap ε vL)
          (invUltradiscretizeMap ε vC) (invUltradiscretizeMap ε vR)) =
      lseFin ε ![vL, vC, vR] - ε * Real.log 3 := by
    filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
    rw [diffusionDiscreteStep_one_third, ultradiscretizeMap_def]
    simp only [invUltradiscretizeMap_def]
    have hsum_pos : 0 < Real.exp (vL / ε) + Real.exp (vC / ε) + Real.exp (vR / ε) := by
      positivity
    rw [Real.log_div hsum_pos.ne' (by norm_num : (3 : ℝ) ≠ 0), mul_sub]
    congr 1
    rw [lseFin_def, lseTemp_def, Finset.logSumExp_def, Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, add_assoc]
  have hlim : Tendsto (fun ε : ℝ ↦ lseFin ε ![vL, vC, vR] - ε * Real.log 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (spatialMaxStep vL vC vR - 0 * Real.log 3)) :=
    (tendsto_lseFin_three vL vC vR).sub
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds |>.mul tendsto_const_nhds)
  rw [zero_mul, sub_zero] at hlim
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-! ### Section 5.4: The Tropical Limit Theorem -/

/-- Commutativity of temperature-smoothed tropical addition `a ⊕_ε b = b ⊕_ε a`
(Theorem `thm:tropical`). -/
theorem softMaxPlus_comm (ε a b : ℝ) : softMaxPlus ε a b = softMaxPlus ε b a := by
  simp only [softMaxPlus_def, add_comm]

/-- Associativity of temperature-smoothed tropical addition `(a ⊕_ε b) ⊕_ε c = a ⊕_ε (b ⊕_ε c)`
for `ε ≠ 0` (Theorem `thm:tropical`). -/
theorem softMaxPlus_assoc {ε : ℝ} (hε : ε ≠ 0) (a b c : ℝ) :
    softMaxPlus ε (softMaxPlus ε a b) c = softMaxPlus ε a (softMaxPlus ε b c) := by
  have hab : 0 < Real.exp (a / ε) + Real.exp (b / ε) := by positivity
  have hbc : 0 < Real.exp (b / ε) + Real.exp (c / ε) := by positivity
  simp only [softMaxPlus_def]
  rw [mul_div_cancel_left₀ _ hε, mul_div_cancel_left₀ _ hε,
    Real.exp_log hab, Real.exp_log hbc, add_assoc]

/-- Left distributivity `c + (a ⊕_ε b) = (c + a) ⊕_ε (c + b)` for `ε ≠ 0`
(Theorem `thm:tropical`). -/
theorem add_softMaxPlus_distrib {ε : ℝ} (hε : ε ≠ 0) (c a b : ℝ) :
    c + softMaxPlus ε a b = softMaxPlus ε (c + a) (c + b) := by
  have hab : 0 < Real.exp (a / ε) + Real.exp (b / ε) := by positivity
  simp only [softMaxPlus_def]
  have hfactor : Real.exp ((c + a) / ε) + Real.exp ((c + b) / ε) =
      Real.exp (c / ε) * (Real.exp (a / ε) + Real.exp (b / ε)) := by
    rw [add_div, add_div, Real.exp_add, Real.exp_add, mul_add]
  rw [hfactor, Real.log_mul (Real.exp_pos _).ne' hab.ne', Real.log_exp, mul_add,
    mul_div_cancel₀ _ hε]

/-- Right distributivity `(a ⊕_ε b) + c = (a + c) ⊕_ε (b + c)` for `ε ≠ 0`
(Theorem `thm:tropical`). -/
theorem softMaxPlus_add_distrib {ε : ℝ} (hε : ε ≠ 0) (a b c : ℝ) :
    softMaxPlus ε a b + c = softMaxPlus ε (a + c) (b + c) := by
  rw [add_comm, add_softMaxPlus_distrib hε, add_comm c a, add_comm c b]

/-- `invUltradiscretizeMap ε` takes values strictly in `(0, ∞)`. -/
theorem invUltradiscretizeMap_pos (ε X : ℝ) : 0 < invUltradiscretizeMap ε X := by
  rw [invUltradiscretizeMap_def]
  exact Real.exp_pos _

/-- Left inverse `D_ε(exp(X / ε)) = X` for `ε ≠ 0` (Theorem `thm:tropical`). -/
theorem ultradiscretizeMap_invUltradiscretizeMap {ε : ℝ} (hε : ε ≠ 0) (X : ℝ) :
    ultradiscretizeMap ε (invUltradiscretizeMap ε X) = X := by
  rw [ultradiscretizeMap_def, invUltradiscretizeMap_def, Real.log_exp, mul_div_cancel₀ _ hε]

/-- Right inverse `exp(D_ε(x) / ε) = x` for `x > 0` and `ε ≠ 0` (Theorem `thm:tropical`). -/
theorem invUltradiscretizeMap_ultradiscretizeMap {ε : ℝ} (hε : ε ≠ 0) {x : ℝ} (hx : 0 < x) :
    invUltradiscretizeMap ε (ultradiscretizeMap ε x) = x := by
  rw [invUltradiscretizeMap_def, ultradiscretizeMap_def, mul_div_cancel_left₀ _ hε,
    Real.exp_log hx]

/-- Mutual bijection `D_ε : (0, ∞) ≃ ℝ` for `ε ≠ 0` (Theorem `thm:tropical`). -/
@[expose]
noncomputable def ultradiscretizeEquiv {ε : ℝ} (hε : ε ≠ 0) : Set.Ioi (0 : ℝ) ≃ ℝ where
  toFun x := ultradiscretizeMap ε x.1
  invFun X := ⟨invUltradiscretizeMap ε X, invUltradiscretizeMap_pos ε X⟩
  left_inv x := Subtype.ext (invUltradiscretizeMap_ultradiscretizeMap hε x.2)
  right_inv X := ultradiscretizeMap_invUltradiscretizeMap hε X

@[simp]
theorem ultradiscretizeEquiv_apply {ε : ℝ} (hε : ε ≠ 0) (x : Set.Ioi (0 : ℝ)) :
    ultradiscretizeEquiv hε x = ultradiscretizeMap ε x.1 := rfl

@[simp]
theorem ultradiscretizeEquiv_symm_apply {ε : ℝ} (hε : ε ≠ 0) (X : ℝ) :
    ((ultradiscretizeEquiv hε).symm X : ℝ) = invUltradiscretizeMap ε X := rfl

/-- `softMaxPlus ε a b` equals the 2-variable `lseFin ε ![a, b]`. -/
theorem softMaxPlus_eq_lseFin (ε a b : ℝ) : softMaxPlus ε a b = lseFin ε ![a, b] := by
  rw [softMaxPlus_def, lseFin_def, lseTemp_def, Finset.logSumExp_def, Fin.sum_univ_two]
  simp

/-- Smoothed tropical addition `a ⊕_ε b` converges to `max a b` as `ε → 0⁺`
(Theorem `thm:tropical`). -/
theorem tendsto_softMaxPlus_nhdsGT (a b : ℝ) :
    Tendsto (fun ε ↦ softMaxPlus ε a b) (nhdsWithin 0 (Set.Ioi 0)) (nhds (max a b)) := by
  have heq : (fun ε ↦ softMaxPlus ε a b) = fun ε ↦ lseFin ε ![a, b] :=
    funext fun ε ↦ softMaxPlus_eq_lseFin ε a b
  rw [heq, ← sup'_fin2]
  exact tendsto_lseFin_nhdsGT ![a, b]

/-- Single-step UltraLIF pre-reset voltage from `V(0) = 0` with synaptic input `∑ j, w_j * x_j`
converges as `ε → 0⁺` to the max-plus linear function `max(log τ₀, ∑ j, w_j * x_j)`
(Theorem `thm:tropical` and Eq. `eq:app-tropical-neuron`). -/
theorem tendsto_ultralifPreVoltage_singleStep {n : ℕ} (τ₀ : ℝ) (w x : Fin n → ℝ) :
    Tendsto (fun ε ↦ ultralifPreVoltage ε τ₀ 0 (∑ j, w j * x j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (max (Real.log τ₀) (∑ j, w j * x j))) := by
  have heq : (fun ε ↦ ultralifPreVoltage ε τ₀ 0 (∑ j, w j * x j)) =
      fun ε ↦ softMaxPlus ε (Real.log τ₀) (∑ j, w j * x j) := by
    ext ε
    rw [ultralifPreVoltage_def, zero_add, ← softMaxPlus_eq_lseFin]
  rw [heq]
  exact tendsto_softMaxPlus_nhdsGT (Real.log τ₀) (∑ j, w j * x j)

/-- Temporal UltraLIF pre-reset voltage converges to classical max-plus LIF pre-reset voltage
as `ε → 0⁺`. -/
theorem tendsto_ultralifPreVoltage (τ₀ vPrev input : ℝ) :
    Tendsto (fun ε ↦ ultralifPreVoltage ε τ₀ vPrev input)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lifPreVoltage τ₀ vPrev input)) := by
  have heq : (fun ε ↦ ultralifPreVoltage ε τ₀ vPrev input) =
      fun ε ↦ softMaxPlus ε (vPrev + Real.log τ₀) input := by
    ext ε
    rw [ultralifPreVoltage_def, ← softMaxPlus_eq_lseFin]
  rw [heq, lifPreVoltage_def]
  exact tendsto_softMaxPlus_nhdsGT (vPrev + Real.log τ₀) input

/-! ### Appendix B: Softplus Formula and Convergence to ReLU -/

/-- Temperature-scaled softplus equals `ε * log(1 + exp(x / ε))`. -/
theorem softplusTemp_eq (ε x : ℝ) :
    softplusTemp ε x = ε * Real.log (1 + Real.exp (x / ε)) := by
  rw [softplusTemp_def, ← softMaxPlus_eq_lseFin, softMaxPlus_def, zero_div, Real.exp_zero]

/-- Temperature-scaled softplus `LSE_ε(0, x)` converges to `ReLU(x) = max(0, x)` as `ε → 0⁺`. -/
theorem tendsto_softplusTemp_nhdsGT (x : ℝ) :
    Tendsto (fun ε ↦ softplusTemp ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (relu x)) := by
  have heq : (fun ε ↦ softplusTemp ε x) = fun ε ↦ softMaxPlus ε 0 x := by
    ext ε
    rw [softplusTemp_def, ← softMaxPlus_eq_lseFin]
  rw [heq, relu_def]
  exact tendsto_softMaxPlus_nhdsGT 0 x

end Papers.arxiv_2602_11206
