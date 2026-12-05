module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Topology.Basic
public import Papers.arxiv_2609_40291.ConvolutionLogarithm
public import Papers.arxiv_2609_40291.FriedrichsCriterion
public import Papers.arxiv_2609_40291.WordAlgebra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iterated Proper-Time Dyson Series, Coproduct ODE Uniqueness, and Magnus Expansion

This module formalizes the passage from the word-valued Dyson series to the primitive Magnus
series on `FreeAlgebra ℝ A` (for an arbitrary alphabet `A` with finite active letter support
`S : Finset A`) from Appendix `sec:Dyson-Magnus-Eulerian` (Subsection *Dyson to Magnus*) of
`arXiv:2609.40291v1`, under standard Lean axioms:

- Primitive word-valued interaction insertion `interactionInsertion` with zero counit, Lie-span
  membership, and primitivity `Δ ℋ(t) = ℋ(t) ⊗ 1 + 1 ⊗ ℋ(t)`.
- Iterated proper-time simplex integrals `dysonWordScalar`, homogeneous degree-`n` Dyson terms
  `dysonHomog`, degree-`N` truncated Dyson series `dysonTrunc`, initial condition
  `dysonTrunc_self`, and componentwise Fundamental Theorem of Calculus differential equations
  `hasWordDerivAt_dysonHomog_succ` and `hasDerivAt_wordCoeff_dysonTrunc`.
- Coproduct differential equation for both `Δ(𝒮(t))` and `𝒮(t) ⊗ 𝒮(t)`, and the inductive
  ordinary differential equation uniqueness proof `isGroupLikeUpTo_dysonTrunc` showing that the
  truncated Dyson series is group-like up to word degree `N`.
- Word-valued Magnus series `magnusTrunc` and `magnusHomog` via `convLogId`, truncation-order
  independence, primitivity and Lie-span membership, ordinary power-series logarithm formula
  `wordHomog_magnusTrunc_eq_log`, explicit first-order integral `magnusHomog_one` and
  second-order nested commutator formula `magnusHomog_two`, coupling rescaling homogeneity, and
  a concrete non-commuting two-letter witness on `FreeAlgebra ℝ (Fin 2)`.

## Main declarations

- `Papers.«arxiv-2609.40291».interactionInsertion`,
  `Papers.«arxiv-2609.40291».interactionInsertion_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».isPrimitive_interactionInsertion`.
- `Papers.«arxiv-2609.40291».dysonWordScalar`, `Papers.«arxiv-2609.40291».dysonHomog`,
  `Papers.«arxiv-2609.40291».dysonTrunc`, `Papers.«arxiv-2609.40291».HasWordDerivAt`,
  `Papers.«arxiv-2609.40291».HasTensorWordDerivAt`,
  `Papers.«arxiv-2609.40291».hasWordDerivAt_dysonHomog_succ`,
  `Papers.«arxiv-2609.40291».hasDerivAt_wordCoeff_dysonTrunc`.
- `Papers.«arxiv-2609.40291».hasTensorWordDerivAt_wordHomog_shuffleCoprod_dysonTrunc`,
  `Papers.«arxiv-2609.40291».hasTensorWordDerivAt_wordHomog_tmul_dysonTrunc`,
  `Papers.«arxiv-2609.40291».isGroupLikeUpTo_dysonTrunc`.
- `Papers.«arxiv-2609.40291».magnusTrunc`, `Papers.«arxiv-2609.40291».magnusHomog`,
  `Papers.«arxiv-2609.40291».magnusHomog_eq_wordHomog_magnusTrunc`,
  `Papers.«arxiv-2609.40291».magnusTrunc_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».magnusHomog_mem_lieSpan`,
  `Papers.«arxiv-2609.40291».wordHomog_magnusTrunc_eq_log`,
  `Papers.«arxiv-2609.40291».magnusHomog_one`, `Papers.«arxiv-2609.40291».magnusHomog_two`,
  `Papers.«arxiv-2609.40291».dysonHomog_const_mul`,
  `Papers.«arxiv-2609.40291».magnusHomog_const_mul`,
  `Papers.«arxiv-2609.40291».magnusHomog_two_fin2`.

## Source correspondence

- `arXiv:2609.40291v1`, Appendix `sec:Dyson-Magnus-Eulerian`, Subsection *Dyson to Magnus*.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open TensorProduct
open scoped TensorProduct BigOperators Papers.arxiv_2609_40291

/-! ### Primitive word-valued interaction insertion -/

/-- Word-valued interaction insertion `ℋ(t) = ∑_{a ∈ S} h_a(t) a` in `FreeAlgebra ℝ A` over
finite letter support `S : Finset A` and time-dependent scalar couplings `h : A → ℝ → ℝ`. -/
noncomputable def interactionInsertion {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t : ℝ) :
    FreeAlgebra ℝ A :=
  ∑ a ∈ S, h a t • FreeAlgebra.ι ℝ a

/-- Unapplied definition of `interactionInsertion`. -/
lemma interactionInsertion_def {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) :
    interactionInsertion S h = fun t ↦ ∑ a ∈ S, h a t • FreeAlgebra.ι ℝ a := by
  rfl

/-- Evaluation of `interactionInsertion` as a finite sum over `S`. -/
lemma interactionInsertion_apply {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t : ℝ) :
    interactionInsertion S h t = ∑ a ∈ S, h a t • FreeAlgebra.ι ℝ a := by
  rfl

/-- The interaction insertion has vanishing constant term (counit). -/
@[simp] lemma wordEpsilon_interactionInsertion {A : Type*} (S : Finset A) (h : A → ℝ → ℝ)
    (t : ℝ) :
    wordEpsilon ℝ A (interactionInsertion S h t) = 0 := by
  rw [interactionInsertion_apply, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_smul, wordEpsilon_ι, smul_zero]

/-- The interaction insertion lies in the free Lie algebra `lieSpan ℝ A`. -/
theorem interactionInsertion_mem_lieSpan {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t : ℝ) :
    interactionInsertion S h t ∈ lieSpan ℝ A := by
  rw [interactionInsertion_apply]
  refine (lieSpan ℝ A).sum_mem fun a _ ↦ (lieSpan ℝ A).smul_mem _ ?_
  rw [lieSpan_def]
  exact LieSubalgebra.subset_lieSpan (Set.mem_range_self a)

/-- The interaction insertion is primitive: `Δ ℋ(t) = ℋ(t) ⊗ 1 + 1 ⊗ ℋ(t)`. -/
theorem isPrimitive_interactionInsertion {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t : ℝ) :
    IsPrimitive (interactionInsertion S h t) :=
  isPrimitive_of_mem_lieSpan (interactionInsertion_mem_lieSpan S h t)

/-- Explicit coproduct formula `Δ ℋ(t) = ℋ(t) ⊗ 1 + 1 ⊗ ℋ(t)` for `interactionInsertion`. -/
lemma shuffleCoprod_interactionInsertion {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t : ℝ) :
    shuffleCoprod ℝ A (interactionInsertion S h t) =
      interactionInsertion S h t ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h t :=
  (isPrimitive_iff _).mp (isPrimitive_interactionInsertion S h t)

/-- Homogeneous word projection of `interactionInsertion`, supported purely in word degree `1`. -/
@[simp] lemma wordHomog_interactionInsertion {A : Type*} (S : Finset A) (h : A → ℝ → ℝ)
    (n : ℕ) (t : ℝ) :
    wordHomog ℝ n (interactionInsertion S h t) =
      if n = 1 then interactionInsertion S h t else 0 := by
  rw [interactionInsertion_apply, map_sum]
  by_cases hn : n = 1
  · subst hn
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, ← wordBasis_of ℝ a, wordHomog_wordBasis]
    simp
  · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hn]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_smul, ← wordBasis_of ℝ a, wordHomog_wordBasis]
    simp [Ne.symm hn]

private lemma wordCoeff_interactionInsertion_mul {A : Type*} [DecidableEq A] (S : Finset A)
    (h : A → ℝ → ℝ) (t : ℝ) (P : FreeAlgebra ℝ A) (w : FreeMonoid A) :
    wordCoeff ℝ w (interactionInsertion S h t * P) =
      match w.toList with
      | [] => 0
      | b :: w' => if b ∈ S then h b t * wordCoeff ℝ (FreeMonoid.ofList w') P else 0 := by
  rw [← wordPairing_wordBasis_left, interactionInsertion_apply, Finset.sum_mul]
  simp_rw [smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  rcases hw : w.toList with _ | ⟨b, w'⟩
  · have hw1 : w = 1 := FreeMonoid.ext hw
    subst hw1
    simp only [wordBasis_one]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [wordPairing_one_ι_mul, mul_zero]
  · have hw_eq : w = FreeMonoid.of b * FreeMonoid.ofList w' :=
      FreeMonoid.ext (by simp [hw])
    rw [hw_eq, wordBasis_mul, wordBasis_of]
    simp_rw [wordPairing_ι_mul_left, wordPairing_wordBasis_left]
    by_cases hbS : b ∈ S
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hbS hnot, Finset.sum_eq_single_of_mem b hbS]
      · simp
      · intro a _ hab
        rw [ite_eq_right_iff.mpr fun hba ↦ absurd hba.symm hab, mul_zero]
    · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hbS]
      refine Finset.sum_eq_zero fun a haS ↦ ?_
      have hab : b ≠ a := fun hba ↦ hbS (hba ▸ haS)
      rw [ite_eq_right_iff.mpr fun hba ↦ absurd hba hab, mul_zero]

/-! ### Iterated proper-time Dyson integrals and differential equation -/

/-- Iterated proper-time simplex integral associated to a word list `w : List A` and scalar
couplings `h : A → ℝ → ℝ` from initial proper time `t₀` to `t`. -/
noncomputable def dysonWordScalar {A : Type*} (h : A → ℝ → ℝ) : List A → ℝ → ℝ → ℝ
  | [], _, _ => 1
  | a :: w, t₀, t => ∫ s in t₀..t, h a s * dysonWordScalar h w t₀ s

/-- Empty-word normalization of `dysonWordScalar`. -/
@[simp] lemma dysonWordScalar_nil {A : Type*} (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    dysonWordScalar h [] t₀ t = 1 := by
  rfl

/-- Recursive step of `dysonWordScalar` for a non-empty word `a :: w`. -/
@[simp] lemma dysonWordScalar_cons {A : Type*} (h : A → ℝ → ℝ) (a : A) (w : List A)
    (t₀ t : ℝ) :
    dysonWordScalar h (a :: w) t₀ t = ∫ s in t₀..t, h a s * dysonWordScalar h w t₀ s := by
  rfl

/-- Every non-empty iterated Dyson integral vanishes at equal endpoints `t = t₀`. -/
lemma dysonWordScalar_cons_self {A : Type*} (h : A → ℝ → ℝ) (a : A) (w : List A) (t₀ : ℝ) :
    dysonWordScalar h (a :: w) t₀ t₀ = 0 := by
  simp

private lemma continuous_and_hasDerivAt_dysonWordScalar_on {A : Type*} {h : A → ℝ → ℝ}
    (S : Set A) (hh : ∀ a ∈ S, Continuous (h a)) (t₀ : ℝ) :
    ∀ w : List A, (∀ a ∈ w, a ∈ S) →
      Continuous (dysonWordScalar h w t₀) ∧
        ∀ a ∈ S, ∀ t : ℝ,
          HasDerivAt (dysonWordScalar h (a :: w) t₀) (h a t * dysonWordScalar h w t₀ t) t
  | [], _ => by
    have hcont0 : Continuous (dysonWordScalar h [] t₀) := continuous_const
    refine ⟨hcont0, fun a ha t ↦ ?_⟩
    have hf : Continuous fun s ↦ h a s * dysonWordScalar h [] t₀ s := (hh a ha).mul hcont0
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t₀ t)
      (hf.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hf.continuousAt
  | b :: w', hbw => by
    have hbS : b ∈ S := hbw b (by simp)
    have hw'S : ∀ a ∈ w', a ∈ S := fun a ha ↦ hbw a (by simp [ha])
    obtain ⟨_, hderiv_prev⟩ := continuous_and_hasDerivAt_dysonWordScalar_on S hh t₀ w' hw'S
    have hcont : Continuous (dysonWordScalar h (b :: w') t₀) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hderiv_prev b hbS t).continuousAt
    refine ⟨hcont, fun a ha t ↦ ?_⟩
    have hf : Continuous fun s ↦ h a s * dysonWordScalar h (b :: w') t₀ s := (hh a ha).mul hcont
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t₀ t)
      (hf.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hf.continuousAt

private lemma hasDerivAt_dysonWordScalar_cons_mem {A : Type*} {S : Finset A} {h : A → ℝ → ℝ}
    (hh : ∀ a ∈ S, Continuous (h a)) {a : A} (ha : a ∈ S) {w : List A}
    (hw : ∀ b ∈ w, b ∈ S) (t₀ t : ℝ) :
    HasDerivAt (dysonWordScalar h (a :: w) t₀) (h a t * dysonWordScalar h w t₀ t) t :=
  (continuous_and_hasDerivAt_dysonWordScalar_on (S : Set A) hh t₀ w hw).2 a ha t

/-- Continuity of `t ↦ dysonWordScalar h w t₀ t` for continuous scalar couplings `h`. -/
theorem continuous_dysonWordScalar {A : Type*} {h : A → ℝ → ℝ} (hh : ∀ a, Continuous (h a))
    (w : List A) (t₀ : ℝ) :
    Continuous (dysonWordScalar h w t₀) :=
  (continuous_and_hasDerivAt_dysonWordScalar_on Set.univ (fun a _ ↦ hh a) t₀ w
    (fun _ _ ↦ trivial)).1

/-- Fundamental Theorem of Calculus step for `dysonWordScalar`: differentiating the `(a :: w)`
iterated integral with respect to the upper endpoint `t` multiplies the `w` integral by `h a t`. -/
theorem hasDerivAt_dysonWordScalar_cons {A : Type*} {h : A → ℝ → ℝ}
    (hh : ∀ a, Continuous (h a)) (a : A) (w : List A) (t₀ t : ℝ) :
    HasDerivAt (dysonWordScalar h (a :: w) t₀) (h a t * dysonWordScalar h w t₀ t) t :=
  (continuous_and_hasDerivAt_dysonWordScalar_on Set.univ (fun a _ ↦ hh a) t₀ w
    (fun _ _ ↦ trivial)).2 a trivial t

/-- Homogeneous degree-`n` term of the word-valued Dyson series on `FreeAlgebra ℝ A` over
finite letter support `S : Finset A`. -/
noncomputable def dysonHomog {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (n : ℕ) (t₀ t : ℝ) :
    FreeAlgebra ℝ A :=
  ∑ u ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
    dysonWordScalar h (List.ofFn u) t₀ t • wordBasis ℝ (FreeMonoid.ofList (List.ofFn u))

/-- Unapplied definition of `dysonHomog`. -/
lemma dysonHomog_def {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (n : ℕ) :
    dysonHomog S h n = fun t₀ t ↦ ∑ u ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      dysonWordScalar h (List.ofFn u) t₀ t • wordBasis ℝ (FreeMonoid.ofList (List.ofFn u)) := by
  rfl

/-- Evaluation of `dysonHomog` as a sum over length-`n` words supported in `S`. -/
lemma dysonHomog_apply {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (n : ℕ) (t₀ t : ℝ) :
    dysonHomog S h n t₀ t = ∑ u ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      dysonWordScalar h (List.ofFn u) t₀ t • wordBasis ℝ (FreeMonoid.ofList (List.ofFn u)) := by
  rfl

/-- Truncated word-valued Dyson series up to word degree `N`. -/
noncomputable def dysonTrunc {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    FreeAlgebra ℝ A :=
  ∑ n ∈ Finset.range (N + 1), dysonHomog S h n t₀ t

/-- Unapplied definition of `dysonTrunc`. -/
lemma dysonTrunc_def {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) :
    dysonTrunc S N h = fun t₀ t ↦ ∑ n ∈ Finset.range (N + 1), dysonHomog S h n t₀ t := by
  rfl

/-- Evaluation of `dysonTrunc` as the sum of `dysonHomog` up to degree `N`. -/
lemma dysonTrunc_apply {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    dysonTrunc S N h t₀ t = ∑ n ∈ Finset.range (N + 1), dysonHomog S h n t₀ t := by
  rfl

/-- Coefficient of a word `w` supported in `S` in `dysonHomog S h n t₀ t`. -/
lemma wordCoeff_dysonHomog_of_mem {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (n : ℕ) (t₀ t : ℝ)
    {w : FreeMonoid A} (hwS : ∀ a ∈ w.toList, a ∈ S) :
    wordCoeff ℝ w (dysonHomog S h n t₀ t) =
      if w.toList.length = n then dysonWordScalar h w.toList t₀ t else 0 := by
  classical
  rw [dysonHomog_apply, map_sum]
  simp_rw [map_smul, wordCoeff_wordBasis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hw : w.toList.length = n
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hw hne]
    let u₀ : Fin n → A := fun i ↦ w.toList[i.1]'(by omega)
    have hu₀_mem : u₀ ∈ Fintype.piFinset (fun _ : Fin n ↦ S) :=
      Fintype.mem_piFinset.mpr fun i ↦ hwS _ (List.getElem_mem _)
    have hu₀_list : List.ofFn u₀ = w.toList :=
      List.ext_getElem (by simp [hw]) fun i h1 h2 ↦ by simp [u₀]
    have hu₀_word : FreeMonoid.ofList (List.ofFn u₀) = w := by
      rw [hu₀_list, FreeMonoid.ofList_toList]
    rw [Finset.sum_eq_single_of_mem u₀ hu₀_mem]
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hu₀_word hne, hu₀_list]
    · intro u _ hu
      refine ite_eq_right_iff.mpr fun huw ↦ absurd ?_ hu
      have hl : List.ofFn u = List.ofFn u₀ := by
        have h1 := congr_arg FreeMonoid.toList huw
        simpa [hu₀_list] using h1
      ext i
      have hi := congr_arg (fun l : List A ↦ l[i.1]?) hl
      simpa using hi
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hw]
    refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun huw ↦ ?_
    have hl := congr_arg (List.length ∘ FreeMonoid.toList) huw
    simp only [Function.comp_apply, List.length_ofFn] at hl
    exact absurd hl.symm hw

/-- Coefficient of a word `w` with a letter outside `S` vanishes in `dysonHomog S h n t₀ t`. -/
lemma wordCoeff_dysonHomog_of_notMem {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (n : ℕ)
    (t₀ t : ℝ) {w : FreeMonoid A} (hwS : ∃ a ∈ w.toList, a ∉ S) :
    wordCoeff ℝ w (dysonHomog S h n t₀ t) = 0 := by
  classical
  rw [dysonHomog_apply, map_sum]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [map_smul, wordCoeff_wordBasis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine ite_eq_right_iff.mpr fun huw ↦ ?_
  rcases hwS with ⟨a, ha_w, ha_notS⟩
  have hl : List.ofFn u = w.toList := by
    simpa [FreeMonoid.toList_ofList] using congr_arg FreeMonoid.toList huw
  have ha_ofFn : a ∈ List.ofFn u := hl ▸ ha_w
  rcases List.mem_ofFn.mp ha_ofFn with ⟨i, rfl⟩
  exact absurd (Fintype.mem_piFinset.mp hu i) ha_notS

/-- Coefficient of a word `w` supported in `S` in the truncated Dyson series
`dysonTrunc S N h t₀ t`. -/
lemma wordCoeff_dysonTrunc_of_mem {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) (t₀ t : ℝ)
    {w : FreeMonoid A} (hwS : ∀ a ∈ w.toList, a ∈ S) :
    wordCoeff ℝ w (dysonTrunc S N h t₀ t) =
      if w.toList.length ≤ N then dysonWordScalar h w.toList t₀ t else 0 := by
  rw [dysonTrunc_apply, map_sum]
  simp_rw [wordCoeff_dysonHomog_of_mem S h _ t₀ t hwS]
  by_cases hw : w.toList.length ≤ N
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hw hnot]
    have hmem : w.toList.length ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem w.toList.length hmem]
    · simp
    · intro n _ hne
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hw]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : w.toList.length ≤ N) hw

/-- Coefficient of a word `w` with a letter outside `S` vanishes in `dysonTrunc S N h t₀ t`. -/
lemma wordCoeff_dysonTrunc_of_notMem {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ)
    (t₀ t : ℝ) {w : FreeMonoid A} (hwS : ∃ a ∈ w.toList, a ∉ S) :
    wordCoeff ℝ w (dysonTrunc S N h t₀ t) = 0 := by
  rw [dysonTrunc_apply, map_sum]
  exact Finset.sum_eq_zero fun n _ ↦ wordCoeff_dysonHomog_of_notMem S h n t₀ t hwS

/-- At degree `0`, `dysonHomog S h 0 t₀ t = 1`. -/
@[simp] lemma dysonHomog_zero {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    dysonHomog S h 0 t₀ t = 1 := by
  refine wordCoeff_inj ℝ fun w ↦ ?_
  classical
  rw [← wordBasis_one ℝ, wordCoeff_wordBasis]
  rcases hw : w.toList with _ | ⟨a, w'⟩
  · have hw1 : w = 1 := FreeMonoid.ext hw
    subst hw1
    rw [wordCoeff_dysonHomog_of_mem S h 0 t₀ t (fun _ hmem ↦ by simp at hmem)]
    simp
  · have hw_ne : (1 : FreeMonoid A) ≠ w := fun h1 ↦ by subst h1; simp at hw
    rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hw_ne]
    by_cases hwS : ∀ b ∈ w.toList, b ∈ S
    · rw [wordCoeff_dysonHomog_of_mem S h 0 t₀ t hwS, hw]
      simp
    · push Not at hwS
      exact wordCoeff_dysonHomog_of_notMem S h 0 t₀ t hwS

/-- For every positive word degree `n ≥ 1`, `dysonHomog S h n t₀ t₀ = 0`. -/
lemma dysonHomog_self {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (t₀ : ℝ) :
    dysonHomog S h n t₀ t₀ = 0 := by
  rw [dysonHomog_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rcases n with _ | m
  · omega
  · rw [List.ofFn_succ, dysonWordScalar_cons_self, zero_smul]

/-- Initial condition `𝒮(t₀, t₀) = 1` for the truncated Dyson series. -/
@[simp] lemma dysonTrunc_self {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) (t₀ : ℝ) :
    dysonTrunc S N h t₀ t₀ = 1 := by
  rw [dysonTrunc_apply, Finset.sum_range_succ', dysonHomog_zero]
  have hrest : ∑ k ∈ Finset.range N, dysonHomog S h (k + 1) t₀ t₀ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ dysonHomog_self S h (Nat.succ_pos k) t₀
  rw [hrest, zero_add]

/-- Homogeneous projection of `dysonHomog`. -/
@[simp] lemma wordHomog_dysonHomog {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (m n : ℕ)
    (t₀ t : ℝ) :
    wordHomog ℝ m (dysonHomog S h n t₀ t) = if m = n then dysonHomog S h n t₀ t else 0 := by
  rw [dysonHomog_apply, map_sum]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [wordHomog_wordBasis]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hmn]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [map_smul, wordHomog_wordBasis, FreeMonoid.toList_ofList, List.length_ofFn,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hmn, smul_zero]

/-- Homogeneous degree-`n` projection of `dysonTrunc S N h t₀ t` recovers `dysonHomog S h n t₀ t`
for all `n ≤ N`. -/
theorem wordHomog_dysonTrunc {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) (t₀ t : ℝ)
    {n : ℕ} (hn : n ≤ N) :
    wordHomog ℝ n (dysonTrunc S N h t₀ t) = dysonHomog S h n t₀ t := by
  rw [dysonTrunc_apply, map_sum]
  simp_rw [wordHomog_dysonHomog]
  have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem n hmem]
  · simp
  · intro m _ hmn
    exact ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hmn

/-- The counit (constant term) of `dysonTrunc S N h t₀ t` is `1`. -/
@[simp] lemma wordEpsilon_dysonTrunc {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ)
    (t₀ t : ℝ) :
    wordEpsilon ℝ A (dysonTrunc S N h t₀ t) = 1 := by
  rw [wordEpsilon_eq_wordPairing_one, wordPairing_one_left,
    wordCoeff_dysonTrunc_of_mem S N h t₀ t (fun _ hmem ↦ by simp at hmem)]
  simp

/-- Componentwise proper-time derivative predicate on `FreeAlgebra ℝ A`: every word coefficient
of `F` has derivative equal to the corresponding word coefficient of `F'` at `t`. -/
def HasWordDerivAt {A : Type*} (F : ℝ → FreeAlgebra ℝ A) (F' : FreeAlgebra ℝ A) (t : ℝ) :
    Prop :=
  ∀ w : FreeMonoid A, HasDerivAt (fun s ↦ wordCoeff ℝ w (F s)) (wordCoeff ℝ w F') t

/-- Unapplied definition of `HasWordDerivAt`. -/
lemma hasWordDerivAt_def {A : Type*} :
    HasWordDerivAt (A := A) = fun F F' t ↦
      ∀ w : FreeMonoid A, HasDerivAt (fun s ↦ wordCoeff ℝ w (F s)) (wordCoeff ℝ w F') t := by
  rfl

/-- Characterization of `HasWordDerivAt`. -/
@[simp] lemma hasWordDerivAt_iff {A : Type*} (F : ℝ → FreeAlgebra ℝ A)
    (F' : FreeAlgebra ℝ A) (t : ℝ) :
    HasWordDerivAt F F' t ↔
      ∀ w : FreeMonoid A, HasDerivAt (fun s ↦ wordCoeff ℝ w (F s)) (wordCoeff ℝ w F') t := by
  rfl

/-- Componentwise proper-time derivative predicate on `FreeAlgebra ℝ A ⊗[ℝ] FreeAlgebra ℝ A` with
respect to all tensor-word basis elements `wordBasis ℝ u ⊗ₜ wordBasis ℝ v`. -/
def HasTensorWordDerivAt {A : Type*}
    (G : ℝ → FreeAlgebra ℝ A ⊗[ℝ] FreeAlgebra ℝ A)
    (G' : FreeAlgebra ℝ A ⊗[ℝ] FreeAlgebra ℝ A) (t : ℝ) : Prop :=
  ∀ u v : FreeMonoid A,
    HasDerivAt
      (fun s ↦ tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v) (G s))
      (tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v) G') t

/-- Unapplied definition of `HasTensorWordDerivAt`. -/
lemma hasTensorWordDerivAt_def {A : Type*} :
    HasTensorWordDerivAt (A := A) = fun G G' t ↦
      ∀ u v : FreeMonoid A,
        HasDerivAt
          (fun s ↦ tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v) (G s))
          (tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v) G') t := by
  rfl

/-- Characterization of `HasTensorWordDerivAt`. -/
@[simp] lemma hasTensorWordDerivAt_iff {A : Type*}
    (G : ℝ → FreeAlgebra ℝ A ⊗[ℝ] FreeAlgebra ℝ A)
    (G' : FreeAlgebra ℝ A ⊗[ℝ] FreeAlgebra ℝ A) (t : ℝ) :
    HasTensorWordDerivAt G G' t ↔
      ∀ u v : FreeMonoid A,
        HasDerivAt
          (fun s ↦ tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v) (G s))
          (tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v) G') t := by
  rfl

/-- Homogeneous Dyson differential equation: `(d/dt) 𝒮_{n+1}(t, t₀) = ℋ(t) 𝒮_n(t, t₀)`. -/
theorem hasWordDerivAt_dysonHomog_succ {A : Type*} (S : Finset A) {h : A → ℝ → ℝ}
    (hh : ∀ a ∈ S, Continuous (h a)) (n : ℕ) (t₀ t : ℝ) :
    HasWordDerivAt (dysonHomog S h (n + 1) t₀)
      (interactionInsertion S h t * dysonHomog S h n t₀ t) t := by
  classical
  rw [hasWordDerivAt_iff]
  intro w
  by_cases hwS : ∀ b ∈ w.toList, b ∈ S
  · simp_rw [wordCoeff_dysonHomog_of_mem S h (n + 1) t₀ _ hwS,
      wordCoeff_interactionInsertion_mul]
    rcases hw : w.toList with _ | ⟨a, w'⟩
    · simp only [List.length_nil, Nat.zero_ne_add_one, ↓reduceIte]
      exact hasDerivAt_const t 0
    · have haS : a ∈ S := hwS a (by simp [hw])
      have hw'S : ∀ b ∈ w', b ∈ S := fun b hb ↦ hwS b (by simp [hw, hb])
      have hw'S_fm : ∀ b ∈ (FreeMonoid.ofList w').toList, b ∈ S := by
        simpa [FreeMonoid.toList_ofList] using hw'S
      simp only [List.length_cons, Nat.add_right_cancel_iff, haS, ↓reduceIte]
      rw [wordCoeff_dysonHomog_of_mem S h n t₀ t hw'S_fm, FreeMonoid.toList_ofList]
      by_cases hlen : w'.length = n
      · simp only [hlen, ↓reduceIte]
        exact hasDerivAt_dysonWordScalar_cons_mem hh haS hw'S t₀ t
      · simp only [hlen, ↓reduceIte, mul_zero]
        exact hasDerivAt_const t 0
  · push Not at hwS
    simp_rw [wordCoeff_dysonHomog_of_notMem S h (n + 1) t₀ _ hwS,
      wordCoeff_interactionInsertion_mul]
    rcases hw : w.toList with _ | ⟨a, w'⟩
    · exact hasDerivAt_const t 0
    · dsimp only
      split_ifs with haS
      · have hw'S : ∃ b ∈ (FreeMonoid.ofList w').toList, b ∉ S := by
          rcases hwS with ⟨b, hb_w, hb_not⟩
          rw [hw, List.mem_cons] at hb_w
          rcases hb_w with rfl | hb_w'
          · exact absurd haS hb_not
          · exact ⟨b, by simpa [FreeMonoid.toList_ofList] using hb_w', hb_not⟩
        rw [wordCoeff_dysonHomog_of_notMem S h n t₀ t hw'S, mul_zero]
        exact hasDerivAt_const t 0
      · exact hasDerivAt_const t 0

/-- Truncated Dyson differential equation: for every word `w` of length `≤ N`, the `w`-coefficient
of `dysonTrunc S N h t₀` has derivative equal to the `w`-coefficient of
`interactionInsertion S h t * dysonTrunc S N h t₀ t`. -/
theorem hasDerivAt_wordCoeff_dysonTrunc {A : Type*} (S : Finset A) {h : A → ℝ → ℝ}
    (hh : ∀ a ∈ S, Continuous (h a)) (N : ℕ) (t₀ t : ℝ) {w : FreeMonoid A}
    (hw : w.toList.length ≤ N) :
    HasDerivAt (fun s ↦ wordCoeff ℝ w (dysonTrunc S N h t₀ s))
      (wordCoeff ℝ w (interactionInsertion S h t * dysonTrunc S N h t₀ t)) t := by
  classical
  by_cases hwS : ∀ b ∈ w.toList, b ∈ S
  · simp_rw [wordCoeff_dysonTrunc_of_mem S N h t₀ _ hwS,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hw hnot, wordCoeff_interactionInsertion_mul]
    rcases hwl : w.toList with _ | ⟨a, w'⟩
    · simp only [dysonWordScalar_nil]
      exact hasDerivAt_const t (1 : ℝ)
    · have haS : a ∈ S := hwS a (by simp [hwl])
      have hw'S : ∀ b ∈ w', b ∈ S := fun b hb ↦ hwS b (by simp [hwl, hb])
      have hw'S_fm : ∀ b ∈ (FreeMonoid.ofList w').toList, b ∈ S := by
        simpa [FreeMonoid.toList_ofList] using hw'S
      have hl_len : w'.length ≤ N := by
        rw [hwl, List.length_cons] at hw; omega
      simp only [haS, ↓reduceIte]
      rw [wordCoeff_dysonTrunc_of_mem S N h t₀ t hw'S_fm, FreeMonoid.toList_ofList,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hl_len hnot]
      exact hasDerivAt_dysonWordScalar_cons_mem hh haS hw'S t₀ t
  · push Not at hwS
    simp_rw [wordCoeff_dysonTrunc_of_notMem S N h t₀ _ hwS, wordCoeff_interactionInsertion_mul]
    rcases hwl : w.toList with _ | ⟨a, w'⟩
    · exact hasDerivAt_const t 0
    · dsimp only
      split_ifs with haS
      · have hw'S : ∃ b ∈ (FreeMonoid.ofList w').toList, b ∉ S := by
          rcases hwS with ⟨b, hb_w, hb_not⟩
          rw [hwl, List.mem_cons] at hb_w
          rcases hb_w with rfl | hb_w'
          · exact absurd haS hb_not
          · exact ⟨b, by simpa [FreeMonoid.toList_ofList] using hb_w', hb_not⟩
        rw [wordCoeff_dysonTrunc_of_notMem S N h t₀ t hw'S, mul_zero]
        exact hasDerivAt_const t 0
      · exact hasDerivAt_const t 0

/-! ### Coproduct differential equation and group-like ODE uniqueness -/

private lemma tensorWordPairing_symm {R A : Type*} [CommRing R]
    (X Y : FreeAlgebra R A ⊗[R] FreeAlgebra R A) :
    tensorWordPairing X Y = tensorWordPairing Y X := by
  induction X using TensorProduct.inductionOn with
  | tmul P₁ P₂ =>
    induction Y using TensorProduct.inductionOn with
    | tmul Q₁ Q₂ =>
      simp only [tensorWordPairing_tmul]
      rw [wordPairing_symm P₁ Q₁, wordPairing_symm P₂ Q₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

private lemma tensorWordPairing_eq_of_wordBasis {R A : Type*} [CommRing R]
    {X Y : FreeAlgebra R A ⊗[R] FreeAlgebra R A}
    (h : ∀ u v : FreeMonoid A,
      tensorWordPairing (wordBasis R u ⊗ₜ[R] wordBasis R v) X =
        tensorWordPairing (wordBasis R u ⊗ₜ[R] wordBasis R v) Y) :
    X = Y := by
  classical
  have hexp : ∀ T : FreeAlgebra R A ⊗[R] FreeAlgebra R A,
      ∃ su sv : Finset (FreeMonoid A), ∀ su' : Finset (FreeMonoid A), su ⊆ su' →
        ∀ sv' : Finset (FreeMonoid A), sv ⊆ sv' →
          T = ∑ u ∈ su', ∑ v ∈ sv',
            tensorWordPairing (wordBasis R u ⊗ₜ[R] wordBasis R v) T •
              (wordBasis R u ⊗ₜ[R] wordBasis R v) := by
    intro T
    induction T using TensorProduct.inductionOn with
    | tmul P Q =>
      refine ⟨(freeAlgebraFinsupp R P).support, (freeAlgebraFinsupp R Q).support,
        fun su' hsu sv' hsv ↦ ?_⟩
      have hP : P = ∑ u ∈ su', wordCoeff R u P • wordBasis R u := by
        conv_lhs => rw [eq_sum_wordBasis R P]
        refine Finset.sum_subset hsu fun u _ hu ↦ ?_
        rw [wordCoeff_apply, Finsupp.notMem_support_iff.mp hu, zero_smul]
      have hQ : Q = ∑ v ∈ sv', wordCoeff R v Q • wordBasis R v := by
        conv_lhs => rw [eq_sum_wordBasis R Q]
        refine Finset.sum_subset hsv fun v _ hv ↦ ?_
        rw [wordCoeff_apply, Finsupp.notMem_support_iff.mp hv, zero_smul]
      conv_lhs => rw [hP, hQ]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [TensorProduct.smul_tmul, smul_smul, ← TensorProduct.tmul_smul, tensorWordPairing_tmul,
        wordPairing_wordBasis_left, wordPairing_wordBasis_left]
    | add T₁ T₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨su₁, sv₁, hT₁⟩
      rcases ih₂ with ⟨su₂, sv₂, hT₂⟩
      refine ⟨su₁ ∪ su₂, sv₁ ∪ sv₂, fun su' hsu sv' hsv ↦ ?_⟩
      conv_lhs =>
        rw [hT₁ su' (Finset.union_subset_iff.mp hsu).1 sv' (Finset.union_subset_iff.mp hsv).1,
          hT₂ su' (Finset.union_subset_iff.mp hsu).2 sv' (Finset.union_subset_iff.mp hsv).2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_add, add_smul]
  rcases hexp (X - Y) with ⟨su, sv, hXY⟩
  have h0 : X - Y = 0 := by
    rw [hXY su (Finset.Subset.refl _) sv (Finset.Subset.refl _)]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [map_sub, h u v, sub_self, zero_smul]
  exact sub_eq_zero.mp h0

private lemma wordPairing_wordBasis_wordHomog {R A : Type*} [CommRing R] (p : ℕ)
    (u : FreeMonoid A) (P : FreeAlgebra R A) :
    wordPairing (wordBasis R u) (wordHomog R p P) =
      if u.toList.length = p then wordPairing (wordBasis R u) P else 0 := by
  classical
  rw [eq_sum_wordBasis R P, map_sum, map_sum]
  by_cases hu : u.toList.length = p
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hu hne, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, map_smul, map_smul, wordHomog_wordBasis]
    by_cases hlen : w.toList.length = p
    · simp [hlen]
    · have huw : u ≠ w := fun h ↦ hlen (h ▸ hu)
      simp [hlen, wordCoeff_wordBasis, huw]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hu]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [map_smul, map_smul, wordHomog_wordBasis]
    by_cases hlen : w.toList.length = p
    · have huw : u ≠ w := fun h ↦ hu (h ▸ hlen)
      simp [hlen, wordCoeff_wordBasis, huw]
    · simp [hlen]

private lemma tensorWordPairing_map_wordHomog {R A : Type*} [CommRing R] (p q : ℕ)
    (u v : FreeMonoid A) (T : FreeAlgebra R A ⊗[R] FreeAlgebra R A) :
    tensorWordPairing (wordBasis R u ⊗ₜ[R] wordBasis R v)
        ((AlgebraTensorModule.map (wordHomog R p) (wordHomog R q)) T) =
      if u.toList.length = p ∧ v.toList.length = q then
        tensorWordPairing (wordBasis R u ⊗ₜ[R] wordBasis R v) T
      else 0 := by
  induction T using TensorProduct.inductionOn with
  | tmul P Q =>
    simp only [AlgebraTensorModule.map_tmul, tensorWordPairing_tmul,
      wordPairing_wordBasis_wordHomog]
    by_cases hp : u.toList.length = p <;> by_cases hq : v.toList.length = q <;> simp [hp, hq]
  | add T₁ T₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
    by_cases hpq : u.toList.length = p ∧ v.toList.length = q <;> simp [hpq]

private lemma hasDerivAt_shuffleCoprod_dysonTrunc_uv {A : Type*} (S : Finset A) {h : A → ℝ → ℝ}
    (hh : ∀ a ∈ S, Continuous (h a)) {N : ℕ} (t₀ t : ℝ) {u v : FreeMonoid A}
    (huv : u.toList.length + v.toList.length ≤ N) :
    HasDerivAt
      (fun s ↦ tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
        (shuffleCoprod ℝ A (dysonTrunc S N h t₀ s)))
      (tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
        ((interactionInsertion S h t ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h t) *
          shuffleCoprod ℝ A (dysonTrunc S N h t₀ t)))
      t := by
  let Q : FreeAlgebra ℝ A := shuffleProduct (wordBasis ℝ u) (wordBasis ℝ v)
  have hQ_len : ∀ w ∈ (freeAlgebraFinsupp ℝ Q).support, w.toList.length ≤ N := by
    intro w hw
    classical
    have hne : wordCoeff ℝ w Q ≠ 0 := by rwa [wordCoeff_apply, ← Finsupp.mem_support_iff]
    rw [← wordPairing_wordBasis_left, show Q = wordShuffleList ℝ u.toList v.toList from
      shuffleProduct_wordBasis u v, wordShuffleList_def, map_list_sum] at hne
    have hex : ∃ z ∈ listShuffle u.toList v.toList,
        wordPairing (wordBasis ℝ w) (wordBasis ℝ (FreeMonoid.ofList z)) ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hne
      refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact h_all z hz
    rcases hex with ⟨z, hz, hzne⟩
    rw [wordPairing_wordBasis_left, wordCoeff_wordBasis] at hzne
    have hzw : FreeMonoid.ofList z = w := by
      by_contra hzw; simp [hzw] at hzne
    have hlen := length_mem_listShuffle hz
    rw [← hzw, FreeMonoid.toList_ofList]
    omega
  have hpair_eq : ∀ P : FreeAlgebra ℝ A,
      tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v) (shuffleCoprod ℝ A P) =
        ∑ w ∈ (freeAlgebraFinsupp ℝ Q).support, wordCoeff ℝ w Q * wordCoeff ℝ w P := by
    intro P
    rw [tensorWordPairing_symm, ← wordPairing_shuffleProduct_eq]
    change wordPairing P Q = _
    conv_lhs => rw [eq_sum_wordBasis ℝ Q]
    simp only [map_sum, map_smul, smul_eq_mul, wordPairing_wordBasis_right]
  have hfun : (fun s ↦ tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
      (shuffleCoprod ℝ A (dysonTrunc S N h t₀ s))) =
      ∑ w ∈ (freeAlgebraFinsupp ℝ Q).support,
        fun s ↦ wordCoeff ℝ w Q * wordCoeff ℝ w (dysonTrunc S N h t₀ s) := by
    ext s
    rw [hpair_eq (dysonTrunc S N h t₀ s), Finset.sum_apply]
  have hval : tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
      ((interactionInsertion S h t ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h t) *
        shuffleCoprod ℝ A (dysonTrunc S N h t₀ t)) =
      ∑ w ∈ (freeAlgebraFinsupp ℝ Q).support,
        wordCoeff ℝ w Q * wordCoeff ℝ w (interactionInsertion S h t * dysonTrunc S N h t₀ t) := by
    rw [← shuffleCoprod_interactionInsertion, ← map_mul, hpair_eq]
  rw [hfun, hval]
  exact HasDerivAt.sum fun w hw ↦
    (hasDerivAt_wordCoeff_dysonTrunc S hh N t₀ t (hQ_len w hw)).const_mul (wordCoeff ℝ w Q)

private lemma hasDerivAt_tmul_dysonTrunc_uv {A : Type*} (S : Finset A) {h : A → ℝ → ℝ}
    (hh : ∀ a ∈ S, Continuous (h a)) {N : ℕ} (t₀ t : ℝ) {u v : FreeMonoid A}
    (hu : u.toList.length ≤ N) (hv : v.toList.length ≤ N) :
    HasDerivAt
      (fun s ↦ tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
        (dysonTrunc S N h t₀ s ⊗ₜ[ℝ] dysonTrunc S N h t₀ s))
      (tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
        ((interactionInsertion S h t ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h t) *
          (dysonTrunc S N h t₀ t ⊗ₜ[ℝ] dysonTrunc S N h t₀ t)))
      t := by
  simp only [tensorWordPairing_tmul, wordPairing_wordBasis_left, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add]
  exact (hasDerivAt_wordCoeff_dysonTrunc S hh N t₀ t hu).mul
    (hasDerivAt_wordCoeff_dysonTrunc S hh N t₀ t hv)

/-- Coproduct differential equation for homogeneous projections `(p, q)` (`p + q ≤ N`) of
`shuffleCoprod ℝ A (dysonTrunc S N h t₀ s)`. -/
theorem hasTensorWordDerivAt_wordHomog_shuffleCoprod_dysonTrunc {A : Type*} (S : Finset A)
    {h : A → ℝ → ℝ} (hh : ∀ a ∈ S, Continuous (h a)) {N p q : ℕ} (hpq : p + q ≤ N)
    (t₀ t : ℝ) :
    HasTensorWordDerivAt
      (fun s ↦ (AlgebraTensorModule.map (wordHomog ℝ p) (wordHomog ℝ q))
        (shuffleCoprod ℝ A (dysonTrunc S N h t₀ s)))
      ((AlgebraTensorModule.map (wordHomog ℝ p) (wordHomog ℝ q))
        ((interactionInsertion S h t ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h t) *
          shuffleCoprod ℝ A (dysonTrunc S N h t₀ t)))
      t := by
  rw [hasTensorWordDerivAt_iff]
  intro u v
  simp_rw [tensorWordPairing_map_wordHomog]
  by_cases huv : u.toList.length = p ∧ v.toList.length = q
  · simp only [huv, and_self, ↓reduceIte]
    exact hasDerivAt_shuffleCoprod_dysonTrunc_uv S hh t₀ t (by omega)
  · simp only [huv, ↓reduceIte]
    exact hasDerivAt_const t 0

/-- Product differential equation for homogeneous projections `wordHomog ℝ p 𝒮(s) ⊗
wordHomog ℝ q 𝒮(s)` (`p + q ≤ N`), matching the coproduct differential equation. -/
theorem hasTensorWordDerivAt_wordHomog_tmul_dysonTrunc {A : Type*} (S : Finset A)
    {h : A → ℝ → ℝ} (hh : ∀ a ∈ S, Continuous (h a)) {N p q : ℕ} (hpq : p + q ≤ N)
    (t₀ t : ℝ) :
    HasTensorWordDerivAt
      (fun s ↦
        wordHomog ℝ p (dysonTrunc S N h t₀ s) ⊗ₜ[ℝ] wordHomog ℝ q (dysonTrunc S N h t₀ s))
      ((AlgebraTensorModule.map (wordHomog ℝ p) (wordHomog ℝ q))
        ((interactionInsertion S h t ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h t) *
          (dysonTrunc S N h t₀ t ⊗ₜ[ℝ] dysonTrunc S N h t₀ t)))
      t := by
  rw [hasTensorWordDerivAt_iff]
  intro u v
  simp_rw [← AlgebraTensorModule.map_tmul (wordHomog ℝ p) (wordHomog ℝ q),
    tensorWordPairing_map_wordHomog]
  by_cases huv : u.toList.length = p ∧ v.toList.length = q
  · simp only [huv, and_self, ↓reduceIte]
    exact hasDerivAt_tmul_dysonTrunc_uv S hh t₀ t (by omega) (by omega)
  · simp only [huv, ↓reduceIte]
    exact hasDerivAt_const t 0

private lemma tensorWordPairing_insertion_mul {A : Type*} [DecidableEq A] (S : Finset A)
    (h : A → ℝ → ℝ) (s : ℝ) (u v : FreeMonoid A)
    (T : FreeAlgebra ℝ A ⊗[ℝ] FreeAlgebra ℝ A) :
    tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
        ((interactionInsertion S h s ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h s) * T) =
      (match u.toList with
        | [] => 0
        | a :: u' => if a ∈ S then h a s *
            tensorWordPairing (wordBasis ℝ (FreeMonoid.ofList u') ⊗ₜ[ℝ] wordBasis ℝ v) T
          else 0) +
      (match v.toList with
        | [] => 0
        | b :: v' => if b ∈ S then h b s *
            tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ (FreeMonoid.ofList v')) T
          else 0) := by
  induction T using TensorProduct.inductionOn with
  | tmul P Q =>
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
      tensorWordPairing_tmul, wordPairing_wordBasis_left, wordCoeff_interactionInsertion_mul]
    rcases u.toList with _ | ⟨a, u'⟩ <;> rcases v.toList with _ | ⟨b, v'⟩ <;>
      · dsimp only; (try split_ifs) <;> ring
  | add T₁ T₂ ih₁ ih₂ =>
    simp only [mul_add, map_add, ih₁, ih₂]
    rcases u.toList with _ | ⟨a, u'⟩ <;> rcases v.toList with _ | ⟨b, v'⟩ <;>
      · dsimp only; (try split_ifs) <;> ring

private lemma eq_zero_of_hasDerivAt_zero {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f 0 s) (hf0 : f t₀ = 0) (t : ℝ) : f t = 0 := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := fun _ ↦ 0)
    (a := t₀) (b := t) (fun s _ ↦ hf s) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hf0, sub_zero] at hint
  exact hint.symm

/-- The degree-`N` truncated Dyson series `dysonTrunc S N h t₀ t` is group-like up to word
degree `N`, proved by inductive ODE uniqueness from `Δ 𝒮(t₀) = 1 ⊗ 1 = 𝒮(t₀) ⊗ 𝒮(t₀)`. -/
theorem isGroupLikeUpTo_dysonTrunc {A : Type*} (S : Finset A) {h : A → ℝ → ℝ}
    (hh : ∀ a ∈ S, Continuous (h a)) (N : ℕ) (t₀ t : ℝ) :
    IsGroupLikeUpTo N (dysonTrunc S N h t₀ t) := by
  classical
  rw [isGroupLikeUpTo_iff]
  refine ⟨wordEpsilon_dysonTrunc S N h t₀ t, ?_⟩
  let δ : FreeMonoid A → FreeMonoid A → ℝ → ℝ := fun u v s ↦
    tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
      (shuffleCoprod ℝ A (dysonTrunc S N h t₀ s) -
        dysonTrunc S N h t₀ s ⊗ₜ[ℝ] dysonTrunc S N h t₀ s)
  have huv_eq : ∀ (m : ℕ), m ≤ N → ∀ (u v : FreeMonoid A),
      u.toList.length + v.toList.length = m → ∀ s : ℝ, δ u v s = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm u v huv s
      refine eq_zero_of_hasDerivAt_zero (f := δ u v) (t₀ := t₀) (fun τ ↦ ?_) ?_ s
      · have hd := (hasDerivAt_shuffleCoprod_dysonTrunc_uv S (N := N) (u := u) (v := v) hh t₀ τ
            (by omega)).sub
          (hasDerivAt_tmul_dysonTrunc_uv S (N := N) (u := u) (v := v) hh t₀ τ (by omega)
            (by omega))
        have hzero_rhs : tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
            ((interactionInsertion S h τ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h τ) *
              shuffleCoprod ℝ A (dysonTrunc S N h t₀ τ)) -
            tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
              ((interactionInsertion S h τ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] interactionInsertion S h τ) *
                (dysonTrunc S N h t₀ τ ⊗ₜ[ℝ] dysonTrunc S N h t₀ τ)) = 0 := by
          rw [← map_sub, ← mul_sub, tensorWordPairing_insertion_mul]
          have hterm1 : (match u.toList with
              | [] => (0 : ℝ)
              | a :: u' =>
                if a ∈ S then h a τ * δ (FreeMonoid.ofList u') v τ else 0) = 0 := by
            rcases hul : u.toList with _ | ⟨a, u'⟩
            · rfl
            · dsimp only
              have hlt : u'.length + v.toList.length < m := by
                rw [hul, List.length_cons] at huv; omega
              split_ifs
              · rw [ih _ hlt (by omega) (FreeMonoid.ofList u') v
                  (by rw [FreeMonoid.toList_ofList]) τ, mul_zero]
              · rfl
          have hterm2 : (match v.toList with
              | [] => (0 : ℝ)
              | b :: v' =>
                if b ∈ S then h b τ * δ u (FreeMonoid.ofList v') τ else 0) = 0 := by
            rcases hvl : v.toList with _ | ⟨b, v'⟩
            · rfl
            · dsimp only
              have hlt : u.toList.length + v'.length < m := by
                rw [hvl, List.length_cons] at huv; omega
              split_ifs
              · rw [ih _ hlt (by omega) u (FreeMonoid.ofList v')
                  (by rw [FreeMonoid.toList_ofList]) τ, mul_zero]
              · rfl
          rw [hterm1, hterm2, add_zero]
        have hδ_fun : ((fun s ↦ tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
            (shuffleCoprod ℝ A (dysonTrunc S N h t₀ s))) -
          fun s ↦ tensorWordPairing (wordBasis ℝ u ⊗ₜ[ℝ] wordBasis ℝ v)
            (dysonTrunc S N h t₀ s ⊗ₜ[ℝ] dysonTrunc S N h t₀ s)) = δ u v := by
          ext ξ
          exact (map_sub _ _ _).symm
        rwa [hδ_fun, hzero_rhs] at hd
      · dsimp only [δ]
        rw [dysonTrunc_self, map_one, Algebra.TensorProduct.one_def, sub_self, map_zero]
  intro p q hpq
  refine tensorWordPairing_eq_of_wordBasis fun u v ↦ ?_
  rw [← AlgebraTensorModule.map_tmul (wordHomog ℝ p) (wordHomog ℝ q),
    tensorWordPairing_map_wordHomog, tensorWordPairing_map_wordHomog]
  by_cases huv : u.toList.length = p ∧ v.toList.length = q
  · simp only [huv, and_self, ↓reduceIte]
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact huv_eq (p + q) hpq u v (by omega) t)
  · simp [huv]

/-! ### Word-valued Magnus series, commutator formulas, rescaling, and non-commuting witness -/

/-- Truncated word-valued Magnus series `𝒩^{≤ N}(t, t₀) = π₁(𝒮^{≤ N}(t, t₀))` defined via the
convolution logarithm `convLogId`. -/
noncomputable def magnusTrunc {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    FreeAlgebra ℝ A :=
  convLogId (dysonTrunc S N h t₀ t)

/-- Unapplied definition of `magnusTrunc`. -/
lemma magnusTrunc_def {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) :
    magnusTrunc S N h = fun t₀ t ↦ convLogId (dysonTrunc S N h t₀ t) := by
  rfl

/-- Evaluation of `magnusTrunc`. -/
lemma magnusTrunc_apply {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    magnusTrunc S N h t₀ t = convLogId (dysonTrunc S N h t₀ t) := by
  rfl

/-- Homogeneous degree-`n` Magnus term `𝒩_n(t, t₀)`. -/
noncomputable def magnusHomog {A : Type*} (S : Finset A) (n : ℕ) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    FreeAlgebra ℝ A :=
  wordHomog ℝ n (magnusTrunc S n h t₀ t)

/-- Unapplied definition of `magnusHomog`. -/
lemma magnusHomog_def {A : Type*} (S : Finset A) (n : ℕ) (h : A → ℝ → ℝ) :
    magnusHomog S n h = fun t₀ t ↦ wordHomog ℝ n (magnusTrunc S n h t₀ t) := by
  rfl

/-- Evaluation of `magnusHomog`. -/
lemma magnusHomog_apply {A : Type*} (S : Finset A) (n : ℕ) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    magnusHomog S n h t₀ t = wordHomog ℝ n (magnusTrunc S n h t₀ t) := by
  rfl

/-- At equal endpoints `t = t₀`, the truncated Magnus series vanishes (`log 1 = 0`). -/
@[simp] lemma magnusTrunc_self {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ) (t₀ : ℝ) :
    magnusTrunc S N h t₀ t₀ = 0 := by
  have hle : maxWordLen (1 : FreeAlgebra ℝ A) ≤ 0 := by
    classical
    rw [← wordBasis_one ℝ, maxWordLen_le_iff]
    intro w hw
    rw [freeAlgebraFinsupp_wordBasis, Finsupp.mem_support_iff, Finsupp.single_apply] at hw
    have hw1 : w = 1 := by
      by_contra hne
      exact hw (ite_eq_right_iff.mpr fun h1 ↦ absurd h1.symm hne)
    subst hw1
    simp
  rw [magnusTrunc_apply, dysonTrunc_self, convLogId_eq_sum_of_le _ hle]
  simp

/-- At equal endpoints `t = t₀`, every homogeneous Magnus term vanishes. -/
@[simp] lemma magnusHomog_self {A : Type*} (S : Finset A) (n : ℕ) (h : A → ℝ → ℝ) (t₀ : ℝ) :
    magnusHomog S n h t₀ t₀ = 0 := by
  rw [magnusHomog_apply, magnusTrunc_self, map_zero]

/-- In degree `0`, the homogeneous Magnus term vanishes. -/
@[simp] lemma magnusHomog_zero {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    magnusHomog S 0 h t₀ t = 0 := by
  rw [magnusHomog_apply, wordHomog_zero_eq_convUnit, convUnit_apply, magnusTrunc_apply,
    wordEpsilon_convLogId, map_zero]

/-- Direct expression for `magnusHomog S n h t₀ t` as `convLogId (dysonHomog S h n t₀ t)`. -/
lemma magnusHomog_eq_convLogId_dysonHomog {A : Type*} (S : Finset A) (n : ℕ) (h : A → ℝ → ℝ)
    (t₀ t : ℝ) :
    magnusHomog S n h t₀ t = convLogId (dysonHomog S h n t₀ t) := by
  rw [magnusHomog_apply, magnusTrunc_apply, wordHomog_convLogId, wordHomog_dysonTrunc S n h t₀ t
    (le_refl n)]

/-- Truncation-order independence of `magnusHomog`: for every `n ≤ N`, the degree-`n` component
of `magnusTrunc S N h t₀ t` equals `magnusHomog S n h t₀ t`. -/
theorem magnusHomog_eq_wordHomog_magnusTrunc {A : Type*} (S : Finset A) {n N : ℕ} (hn : n ≤ N)
    (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    wordHomog ℝ n (magnusTrunc S N h t₀ t) = magnusHomog S n h t₀ t := by
  rw [magnusTrunc_apply, wordHomog_convLogId, wordHomog_dysonTrunc S N h t₀ t hn,
    ← magnusHomog_eq_convLogId_dysonHomog]

/-- Every truncated Magnus series `magnusTrunc S N h t₀ t` is primitive. -/
theorem isPrimitive_magnusTrunc {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ)
    (t₀ t : ℝ) :
    IsPrimitive (magnusTrunc S N h t₀ t) :=
  isPrimitive_convLogId (dysonTrunc S N h t₀ t)

/-- Every truncated Magnus series `magnusTrunc S N h t₀ t` lies in the free Lie algebra
`lieSpan ℝ A`. -/
theorem magnusTrunc_mem_lieSpan {A : Type*} (S : Finset A) (N : ℕ) (h : A → ℝ → ℝ)
    (t₀ t : ℝ) :
    magnusTrunc S N h t₀ t ∈ lieSpan ℝ A :=
  convLogId_mem_lieSpan (dysonTrunc S N h t₀ t)

/-- Every positive-degree homogeneous Magnus term `magnusHomog S n h t₀ t` (`n ≥ 1`) is
primitive. -/
theorem isPrimitive_magnusHomog {A : Type*} (S : Finset A) {n : ℕ} (hn : 1 ≤ n) (h : A → ℝ → ℝ)
    (t₀ t : ℝ) :
    IsPrimitive (magnusHomog S n h t₀ t) :=
  isPrimitive_wordHomog (isPrimitive_magnusTrunc S n h t₀ t) hn

/-- Every positive-degree homogeneous Magnus term `magnusHomog S n h t₀ t` (`n ≥ 1`) lies in the
free Lie algebra `lieSpan ℝ A`. -/
theorem magnusHomog_mem_lieSpan {A : Type*} (S : Finset A) {n : ℕ} (hn : 1 ≤ n) (h : A → ℝ → ℝ)
    (t₀ t : ℝ) :
    magnusHomog S n h t₀ t ∈ lieSpan ℝ A := by
  refine mem_lieSpan_of_isPrimitive (isPrimitive_magnusHomog S hn h t₀ t) ?_
  rw [magnusHomog_eq_convLogId_dysonHomog, wordEpsilon_convLogId]

/-- Because `dysonTrunc S N h t₀ t` is group-like up to word degree `N`, `magnusTrunc S N h t₀ t`
coincides in every homogeneous degree `n ≤ N` with the ordinary power-series logarithm
`∑_{r=1}^N ((-1)^{r-1} / r) (𝒮^{≤ N}(t, t₀) - 1)^r`. -/
theorem wordHomog_magnusTrunc_eq_log {A : Type*} (S : Finset A) {h : A → ℝ → ℝ}
    (hh : ∀ a ∈ S, Continuous (h a)) {n N : ℕ} (hn : n ≤ N) (t₀ t : ℝ) :
    wordHomog ℝ n (magnusTrunc S N h t₀ t) =
      wordHomog ℝ n (∑ r ∈ Finset.Icc 1 N,
        (((-1 : ℝ) ^ (r - 1)) / (r : ℝ)) • (dysonTrunc S N h t₀ t - 1) ^ r) :=
  convLogId_groupLikeUpTo (isGroupLikeUpTo_dysonTrunc S hh N t₀ t) n hn

/-- Degree-`1` Dyson term expressed directly over the finite support `S`. -/
lemma dysonHomog_one {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    dysonHomog S h 1 t₀ t = ∑ a ∈ S, (∫ t₁ in t₀..t, h a t₁) • FreeAlgebra.ι ℝ a := by
  rw [dysonHomog_apply]
  refine Finset.sum_bij (fun u _ ↦ u 0) ?_ ?_ ?_ ?_
  · intro u hu
    exact Fintype.mem_piFinset.mp hu 0
  · intro u₁ _ u₂ _ h0
    ext i
    fin_cases i
    exact h0
  · intro a ha
    exact ⟨fun _ ↦ a, Fintype.mem_piFinset.mpr fun _ ↦ ha, rfl⟩
  · intro u _
    have hl : List.ofFn u = [u 0] := by simp
    rw [hl, dysonWordScalar_cons]; simp_rw [dysonWordScalar_nil, mul_one]
    have hw : FreeMonoid.ofList [u 0] = FreeMonoid.of (u 0) := rfl
    rw [hw, wordBasis_of]

/-- First-order Magnus formula: `𝒩_1(t, t₀) = ∫_{t₀}^t dt₁ ℋ(t₁) = ∑_{a ∈ S} (∫_{t₀}^t h_a) a`.
-/
theorem magnusHomog_one {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    magnusHomog S 1 h t₀ t = ∑ a ∈ S, (∫ t₁ in t₀..t, h a t₁) • FreeAlgebra.ι ℝ a := by
  have hlie : (∑ a ∈ S, (∫ t₁ in t₀..t, h a t₁) • FreeAlgebra.ι ℝ a) ∈ lieSpan ℝ A := by
    refine (lieSpan ℝ A).sum_mem fun a _ ↦ (lieSpan ℝ A).smul_mem _ ?_
    rw [lieSpan_def]
    exact LieSubalgebra.subset_lieSpan (Set.mem_range_self a)
  rw [magnusHomog_eq_convLogId_dysonHomog, dysonHomog_one, convLogId_of_mem_lieSpan hlie]

private lemma mul_intervalIntegral_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (t₀ t : ℝ) :
    (∫ s in t₀..t, f s) * (∫ s in t₀..t, g s) =
      (∫ t₁ in t₀..t, f t₁ * ∫ t₂ in t₀..t₁, g t₂) +
        (∫ t₁ in t₀..t, g t₁ * ∫ t₂ in t₀..t₁, f t₂) := by
  let F : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, f u
  let G : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, g u
  have hF' : ∀ s : ℝ, HasDerivAt F (f s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t₀ s)
      (hf.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf.continuousAt
  have hG' : ∀ s : ℝ, HasDerivAt G (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t₀ s)
      (hg.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hg.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun s ↦ (hF' s).continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG' s).continuousAt
  have hFG' : ∀ s ∈ Set.uIcc t₀ t,
      HasDerivAt (fun τ ↦ F τ * G τ) (f s * G s + g s * F s) s := by
    intro s _
    have hm := (hF' s).mul (hG' s)
    rw [mul_comm (F s) (g s)] at hm
    exact hm
  have hfG_int : IntervalIntegrable (fun s ↦ f s * G s) MeasureTheory.volume t₀ t :=
    (hf.mul hG_cont).intervalIntegrable t₀ t
  have hgF_int : IntervalIntegrable (fun s ↦ g s * F s) MeasureTheory.volume t₀ t :=
    (hg.mul hF_cont).intervalIntegrable t₀ t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFG' (hfG_int.add hgF_int)
  have hF0 : F t₀ = 0 := intervalIntegral.integral_same
  rw [hF0, zero_mul, sub_zero, intervalIntegral.integral_add hfG_int hgF_int] at hftc
  exact hftc.symm

/-- Degree-`2` Dyson term expressed as a double sum over pairs of letters `(a, b) ∈ S × S`. -/
lemma dysonHomog_two {A : Type*} (S : Finset A) (h : A → ℝ → ℝ) (t₀ t : ℝ) :
    dysonHomog S h 2 t₀ t = ∑ a ∈ S, ∑ b ∈ S,
      (∫ t₁ in t₀..t, h a t₁ * ∫ t₂ in t₀..t₁, h b t₂) •
        (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b) := by
  rw [dysonHomog_apply, ← Finset.sum_product']
  refine Finset.sum_bij (fun u _ ↦ (u 0, u 1)) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Fintype.mem_piFinset] at hu
    exact Finset.mem_product.mpr ⟨hu 0, hu 1⟩
  · intro u₁ _ u₂ _ h12
    ext i
    fin_cases i
    · exact (Prod.ext_iff.mp h12).1
    · exact (Prod.ext_iff.mp h12).2
  · intro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    refine ⟨fun i ↦ Fin.cases a (fun _ ↦ b) i, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i <;> first | exact hab.1 | exact hab.2
  · intro u _
    have hl : List.ofFn u = [u 0, u 1] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    have hw : FreeMonoid.ofList [u 0, u 1] = FreeMonoid.of (u 0) * FreeMonoid.of (u 1) := rfl
    rw [hl, hw, wordBasis_mul, wordBasis_of, wordBasis_of]
    simp [dysonWordScalar_cons, dysonWordScalar_nil]

/-- Second-order Magnus commutator formula:
`𝒩_2(t, t₀) = (1/2) ∑_{a, b ∈ S} (∫_{t₀}^t dt₁ h_a(t₁) ∫_{t₀}^{t₁} dt₂ h_b(t₂)) [a, b]`. -/
theorem magnusHomog_two {A : Type*} (S : Finset A) {h : A → ℝ → ℝ}
    (hh : ∀ a ∈ S, Continuous (h a)) (t₀ t : ℝ) :
    magnusHomog S 2 h t₀ t = (1 / 2 : ℝ) • ∑ a ∈ S, ∑ b ∈ S,
      (∫ t₁ in t₀..t, h a t₁ * ∫ t₂ in t₀..t₁, h b t₂) •
        ⁅FreeAlgebra.ι ℝ a, FreeAlgebra.ι ℝ b⁆ := by
  rw [← magnusHomog_eq_wordHomog_magnusTrunc S (le_refl 2),
    wordHomog_magnusTrunc_eq_log S hh (le_refl 2)]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  set S₁ := dysonHomog S h 1 t₀ t
  set S₂ := dysonHomog S h 2 t₀ t
  have hsub : dysonTrunc S 2 h t₀ t - 1 = S₁ + S₂ := by
    rw [dysonTrunc_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      dysonHomog_zero, add_assoc, add_sub_cancel_left]
  have hc1 : (((-1 : ℝ) ^ (1 - 1)) / ((1 : ℕ) : ℝ)) = 1 := by norm_num
  have hc2 : (((-1 : ℝ) ^ (2 - 1)) / ((2 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by norm_num
  rw [hsub, hc1, hc2, pow_one, one_smul, neg_smul, ← sub_eq_add_neg, map_sub, map_smul]
  have hlin : wordHomog ℝ 2 (S₁ + S₂) = S₂ := by
    simp [S₁, S₂, wordHomog_dysonHomog]
  have hsq : wordHomog ℝ 2 ((S₁ + S₂) ^ 2) = S₁ * S₁ := by
    rw [sq, wordHomog_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [map_add]
    simp [S₁, S₂, wordHomog_dysonHomog]
  rw [hlin, hsq]
  let I : A → A → ℝ := fun a b ↦ ∫ t₁ in t₀..t, h a t₁ * ∫ t₂ in t₀..t₁, h b t₂
  have hS₂ : S₂ = ∑ a ∈ S, ∑ b ∈ S, I a b • (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b) :=
    dysonHomog_two S h t₀ t
  have hS₁_sq : S₁ * S₁ =
      (∑ a ∈ S, ∑ b ∈ S, I a b • (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b)) +
        ∑ a ∈ S, ∑ b ∈ S, I a b • (FreeAlgebra.ι ℝ b * FreeAlgebra.ι ℝ a) := by
    have h1 : S₁ * S₁ = ∑ a ∈ S, ∑ b ∈ S,
        ((∫ s in t₀..t, h a s) * (∫ s in t₀..t, h b s)) •
          (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b) := by
      dsimp only [S₁]
      rw [dysonHomog_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hsplit : (∑ a ∈ S, ∑ b ∈ S,
        ((∫ s in t₀..t, h a s) * (∫ s in t₀..t, h b s)) •
          (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b)) =
        ∑ a ∈ S, ∑ b ∈ S,
          (I a b • (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b) +
            I b a • (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b)) := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [mul_intervalIntegral_eq (hh a ha) (hh b hb) t₀ t, add_smul]
    rw [h1, hsplit]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  rw [hS₂, hS₁_sq, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change I a b • (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b) -
      ((1 / 2 : ℝ) • (I a b • (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b)) +
        (1 / 2 : ℝ) • (I a b • (FreeAlgebra.ι ℝ b * FreeAlgebra.ι ℝ a))) =
    (1 / 2 : ℝ) • (I a b •
      (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b - FreeAlgebra.ι ℝ b * FreeAlgebra.ι ℝ a))
  rw [smul_sub, ← sub_sub]
  nth_rw 1 [← one_smul ℝ (I a b • (FreeAlgebra.ι ℝ a * FreeAlgebra.ι ℝ b))]
  rw [← sub_smul (1 : ℝ) (1 / 2 : ℝ), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_sub]

/-- Rescaling all scalar couplings by `c` scales `interactionInsertion S h t` by `c`. -/
theorem interactionInsertion_const_mul {A : Type*} (S : Finset A) (c : ℝ) (h : A → ℝ → ℝ)
    (t : ℝ) :
    interactionInsertion S (fun a s ↦ c * h a s) t = c • interactionInsertion S h t := by
  rw [interactionInsertion_apply, interactionInsertion_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by rw [mul_smul]

/-- Rescaling all scalar couplings by `c` scales `dysonWordScalar h w` by `c ^ w.length`. -/
lemma dysonWordScalar_const_mul {A : Type*} (c : ℝ) (h : A → ℝ → ℝ) :
    ∀ (w : List A) (t₀ t : ℝ),
      dysonWordScalar (fun a s ↦ c * h a s) w t₀ t = c ^ w.length * dysonWordScalar h w t₀ t
  | [], _, _ => by simp
  | a :: w, t₀, t => by
    simp only [dysonWordScalar_cons, List.length_cons]
    have hcongr : (fun s ↦ c * h a s * dysonWordScalar (fun b u ↦ c * h b u) w t₀ s) =
        fun s ↦ c ^ (w.length + 1) * (h a s * dysonWordScalar h w t₀ s) := by
      ext s
      rw [dysonWordScalar_const_mul c h w t₀ s, pow_succ']
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]

/-- Coupling rescaling homogeneity of `dysonHomog`: scaling `h ↦ c • h` scales the degree-`n`
Dyson term by `c ^ n`. -/
theorem dysonHomog_const_mul {A : Type*} (S : Finset A) (c : ℝ) (h : A → ℝ → ℝ) (n : ℕ)
    (t₀ t : ℝ) :
    dysonHomog S (fun a s ↦ c * h a s) n t₀ t = c ^ n • dysonHomog S h n t₀ t := by
  rw [dysonHomog_apply, dysonHomog_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [dysonWordScalar_const_mul, List.length_ofFn, mul_smul]

/-- Coupling rescaling homogeneity of `magnusHomog`: scaling `h ↦ c • h` scales the degree-`n`
Magnus term by `c ^ n`. -/
theorem magnusHomog_const_mul {A : Type*} (S : Finset A) (c : ℝ) (h : A → ℝ → ℝ) (n : ℕ)
    (t₀ t : ℝ) :
    magnusHomog S n (fun a s ↦ c * h a s) t₀ t = c ^ n • magnusHomog S n h t₀ t := by
  rw [magnusHomog_eq_convLogId_dysonHomog, dysonHomog_const_mul, map_smul,
    ← magnusHomog_eq_convLogId_dysonHomog]

/-- Concrete non-commuting two-letter witness on `FreeAlgebra ℝ (Fin 2)`: for `h_0(s) = 1` and
`h_1(s) = s` on `[0, 1]`, the second-order Magnus term equals `(-1 / 12) [ι 0, ι 1]` and is
strictly non-zero. -/
theorem magnusHomog_two_fin2 :
    let S : Finset (Fin 2) := Finset.univ
    let h : Fin 2 → ℝ → ℝ := fun a ↦ Fin.cases (fun _ ↦ 1) (fun _ s ↦ s) a
    magnusHomog S 2 h 0 1 =
      (-1 / 12 : ℝ) • ⁅FreeAlgebra.ι ℝ (0 : Fin 2), FreeAlgebra.ι ℝ (1 : Fin 2)⁆ ∧
    magnusHomog S 2 h 0 1 ≠ 0 := by
  intro S h
  have hh : ∀ a : Fin 2, Continuous (h a) := fun a ↦
    Fin.cases continuous_const (fun _ ↦ continuous_id) a
  have hint_id : ∀ t₁ : ℝ, ∫ t₂ in (0 : ℝ)..t₁, t₂ = t₁ ^ 2 / 2 := fun t₁ ↦ by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t₁, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := fun x _ ↦ by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 t₁)]
    ring
  have hint_sq_half : (∫ t₁ in (0 : ℝ)..1, t₁ ^ 2 / 2) = 1 / 6 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (x ^ 2 / 2) x := fun x _ ↦ by
      convert (hasDerivAt_pow 3 x).div_const 6 using 1
      ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 / 2) MeasureTheory.volume 0 1 :=
      ((continuous_pow 2).div_const 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num
  have hint_sq : (∫ t₁ in (0 : ℝ)..1, t₁ * t₁) = 1 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (x * x) x := fun x _ ↦ by
      convert (hasDerivAt_pow 3 x).div_const 3 using 1
      ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ x * x) MeasureTheory.volume 0 1 :=
      (continuous_id.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num
  have heq : magnusHomog S 2 h 0 1 =
      (-1 / 12 : ℝ) • ⁅FreeAlgebra.ι ℝ (0 : Fin 2), FreeAlgebra.ι ℝ (1 : Fin 2)⁆ := by
    rw [magnusHomog_two S (fun a _ ↦ hh a) 0 1]
    dsimp only [S]
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, lie_self, smul_zero, zero_add, add_zero]
    have h0 : ∀ s : ℝ, h 0 s = 1 := fun _ ↦ rfl
    have h1 : ∀ s : ℝ, h 1 s = s := fun _ ↦ rfl
    simp_rw [h0, h1, one_mul, hint_id, hint_sq_half, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, hint_sq]
    rw [← lie_skew (FreeAlgebra.ι ℝ (1 : Fin 2)) (FreeAlgebra.ι ℝ (0 : Fin 2)), smul_neg,
      ← sub_eq_add_neg, ← sub_smul, smul_smul]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hzero
  have hc := congr_arg (wordCoeff ℝ (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) hzero
  have hcomm : ⁅FreeAlgebra.ι ℝ (0 : Fin 2), FreeAlgebra.ι ℝ (1 : Fin 2)⁆ =
      wordBasis ℝ (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) -
        wordBasis ℝ (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0) := by
    change FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1 - FreeAlgebra.ι ℝ 1 * FreeAlgebra.ι ℝ 0 = _
    rw [wordBasis_mul, wordBasis_mul, wordBasis_of, wordBasis_of]
  have hne : FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0 ≠
      FreeMonoid.of 0 * FreeMonoid.of 1 := by
    intro hm
    have hl := congr_arg FreeMonoid.toList hm
    simp at hl
  rw [hcomm, map_smul, map_sub, map_zero, wordCoeff_wordBasis, wordCoeff_wordBasis,
    smul_eq_mul] at hc
  simp only [↓reduceIte, hne, sub_zero, mul_one] at hc
  norm_num at hc

end Papers.arxiv_2609_40291
