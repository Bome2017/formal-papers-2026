module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Derivation.Basic
public import Papers.arxiv_2609_05872.FiltrationAndExp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Partial Derivatives, Coefficientwise Derivations, and Laurent Power Series

Formalizes the formal differential calculus on $R = A[[h, X^1, \dots, X^{n+m}]][h^{-1}]
\otimes_A \bigwedge^* A\{c^1, \dots, c^m, \bar{c}_1, \dots, \bar{c}_m\}$ from Section 3
(Propositions 3.5--3.6 and Definition 3.7) of Jiuhe Liu, "An Algebraic Proof of Gauge-Fixing
Independence" (`arXiv:2609.05872v1`):

* well-definedness of formal partial derivatives $\partial_k = \frac{\partial}{\partial X^k}$ on
  `FormalBRSTSeries A n m` (`partialX`, Proposition 3.5);
* the Leibniz rule $\partial_i(\alpha \beta) = (\partial_i \alpha)\beta + \alpha (\partial_i \beta)$
  and exponential chain rule $\partial_i \exp(\theta) = \exp(\theta) \partial_i \theta$ for
  $\theta \in F_1$ commuting with $\partial_i \theta$ (in particular for even $\theta \in F_1$,
  with counterexample `not_forall_partialX_expSeries_of_mem_filtrationSubmodule_one` for odd-graded
  $\theta \in F_1$; Proposition 3.6);
* coefficientwise lifting `seriesDeriv` of an $R$-derivation $D : A \to A$ (used for $\partial_t$
  along smooth parameter families);
* the target commutative ring `LaurentPowerSeries A := FormalBRSTSeries A 0 0` ($A[[h]][h^{-1}]$),
  its truncated submodules $h^{\lfloor k/2 \rfloor} A[h^{-1}]$ (`laurentUpperSubmodule`), and
  invertibility of formal series $c_0 + O(h)$ with unit leading term $c_0 \in A^\times$.

## Main declarations

* `partialX`, `partialX_mul`, `partialX_expSeries`, `partialX_expSeries_of_even`,
  `not_forall_partialX_expSeries_of_mem_filtrationSubmodule_one`: formal partial derivatives,
  Leibniz rule, exponential chain rule, and odd-parity counterexample.
* `ghostDeriv`, `seriesDeriv`, `seriesDeriv_mul`, `seriesDeriv_expSeries`: coefficientwise
  derivation lifts and Leibniz/exponential rules.
* `LaurentPowerSeries`, `laurentCoeff`, `laurentUpperSubmodule`,
  `isUnit_laurent_of_mem_filtrationSubmodule_zero`: commutative ring structure, degree-bounded
  Laurent submodules, and unit criterion in $A[[h]] \subseteq A[[h]][h^{-1}]$.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Propositions 3.5--3.6 (lines 227--237), Definition 3.7 target space (lines 254, 317--318), and
  Theorem 5.11 power-series invertibility step (lines 1096--1104) of `arXiv:2609.05872v1`.

## Formalization Notes

In Proposition 3.6 (`Algebraic_Proof_of_Gauge_Fixing_Independence.tex`, lines 231--237),
$\partial_i \exp(\theta) = \exp(\theta)\partial_i \theta$ is stated for arbitrary $\theta \in F_1$
without restricting $\theta$ to the even part $R_0$ (or requiring $\theta$ and $\partial_i \theta$
to commute). Over $A = \mathbb{C}$, $n = 1$, $m = 2$, the odd element
$\theta = X^1 c^1 + X^2 c^2 \in F_1$ satisfies $\theta^2 = 0$, $\partial_1 \exp(\theta) = c^1$, and
$\exp(\theta)\partial_1 \theta = c^1 + X^2 c^2 c^1 \ne c^1$
(`not_forall_partialX_expSeries_of_mem_filtrationSubmodule_one`). Every exponential argument in the
paper (namely $\frac{i}{h}S_{\mathrm{int}}$) is even, where `partialX_expSeries_of_even` holds.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

private theorem bosonDeg_mk_zero {n m : ℕ} : bosonDeg ((0, 0) : BosonIndex n m) = 0 :=
  bosonDeg_zero

private theorem mul_coeff_eq_sum_superset {A : Type*} [CommRing A] {n m : ℕ}
    (f g : FormalBRSTSeries A n m) (idx : BosonIndex n m)
    {Sf Sg : Finset (BosonIndex n m)}
    (hSf : ∀ x, f.coeff x ≠ 0 → bosonDeg x ≤ bosonDeg idx - minDeg g → x ∈ Sf)
    (hSg : ∀ y, g.coeff y ≠ 0 → bosonDeg y ≤ bosonDeg idx - minDeg f → y ∈ Sg) :
    (f * g).coeff idx =
      ∑ p ∈ Sf ×ˢ Sg with p.1 + p.2 = idx, f.coeff p.1 * g.coeff p.2 := by
  rw [mul_coeff]
  refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨hSf p.1 hp.1.1.1 hp.1.1.2, hSg p.2 hp.1.2.1 hp.1.2.2⟩, hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hp hnot
    by_cases hf0 : f.coeff p.1 = 0
    · simp [hf0]
    · by_cases hg0 : g.coeff p.2 = 0
      · simp [hg0]
      · exfalso
        apply hnot
        have h1 := minDeg_le hf0
        have h2 := minDeg_le hg0
        have hsum : bosonDeg p.1 + bosonDeg p.2 = bosonDeg idx := by
          rw [← bosonDeg_add, hp.2]
        exact ⟨⟨(f.finite_deg _).mem_toFinset.mpr ⟨hf0, by omega⟩,
          (g.finite_deg _).mem_toFinset.mpr ⟨hg0, by omega⟩⟩, hp.2⟩

section PartialX

variable {A : Type*} [CommRing A] {n m : ℕ}

/-- The formal partial derivative $\partial_k = \frac{\partial}{\partial X^k}$ acting $A$-linearly
on `FormalBRSTSeries A n m`. -/
noncomputable def partialX (k : Fin (n + m)) :
    FormalBRSTSeries A n m →ₗ[A] FormalBRSTSeries A n m where
  toFun f :=
    { coeff := fun idx ↦ ((idx.2 k + 1 : ℕ) : A) • f.coeff (idx.1, idx.2 + Finsupp.single k 1)
      finite_deg := fun d ↦ by
        let shift : BosonIndex n m → BosonIndex n m :=
          fun idx' ↦ (idx'.1, idx'.2 - Finsupp.single k 1)
        refine ((f.finite_deg (d + 1)).image shift).subset fun idx hidx ↦ ?_
        rcases hidx with ⟨hne, hdd⟩
        have hf0 : f.coeff (idx.1, idx.2 + Finsupp.single k 1) ≠ 0 := by
          intro h0
          apply hne
          simp [h0]
        have hdeg1 : bosonDeg (idx.1, idx.2 + Finsupp.single k 1) ≤ d + 1 := by
          rw [bosonDeg_add_single_X]
          omega
        refine ⟨(idx.1, idx.2 + Finsupp.single k 1), ⟨hf0, hdeg1⟩, ?_⟩
        ext <;> simp [shift] }
  map_add' f g := by
    ext idx
    change ((idx.2 k + 1 : ℕ) : A) • (f + g).coeff (idx.1, idx.2 + Finsupp.single k 1) =
      ((idx.2 k + 1 : ℕ) : A) • f.coeff (idx.1, idx.2 + Finsupp.single k 1) +
        ((idx.2 k + 1 : ℕ) : A) • g.coeff (idx.1, idx.2 + Finsupp.single k 1)
    simp [smul_add]
  map_smul' a f := by
    ext idx
    change ((idx.2 k + 1 : ℕ) : A) • (a • f).coeff (idx.1, idx.2 + Finsupp.single k 1) =
      a • (((idx.2 k + 1 : ℕ) : A) • f.coeff (idx.1, idx.2 + Finsupp.single k 1))
    rw [smul_coeff, smul_comm]

@[simp]
theorem partialX_coeff (k : Fin (n + m)) (f : FormalBRSTSeries A n m) (idx : BosonIndex n m) :
    (partialX k f).coeff idx =
      ((idx.2 k + 1 : ℕ) : A) • f.coeff (idx.1, idx.2 + Finsupp.single k 1) := by rfl

@[simp]
theorem partialX_ofCoeff (k : Fin (n + m)) (a : A) :
    partialX k (ofCoeff a : FormalBRSTSeries A n m) = 0 := by
  ext idx
  have hne : (idx.1, idx.2 + Finsupp.single k 1) ≠ (0, 0) := by
    intro h
    have h2 := congrArg (fun p : BosonIndex n m ↦ p.2 k) h
    simp at h2
  simp [ofCoeff_def, monomial_coeff_of_ne hne]

@[simp]
theorem partialX_ofGhost (k : Fin (n + m)) (u : GhostAlgebra A m) :
    partialX k (ofGhost u : FormalBRSTSeries A n m) = 0 := by
  ext idx
  have hne : (idx.1, idx.2 + Finsupp.single k 1) ≠ (0, 0) := by
    intro h
    have h2 := congrArg (fun p : BosonIndex n m ↦ p.2 k) h
    simp at h2
  simp [ofGhost_def, monomial_coeff_of_ne hne]

@[simp]
theorem partialX_varH (k : Fin (n + m)) :
    partialX k (varH : FormalBRSTSeries A n m) = 0 := by
  ext idx
  have hne : (idx.1, idx.2 + Finsupp.single k 1) ≠ (1, 0) := by
    intro h
    have h2 := congrArg (fun p : BosonIndex n m ↦ p.2 k) h
    simp at h2
  simp [varH_def, monomial_coeff_of_ne hne]

@[simp]
theorem partialX_varHInv (k : Fin (n + m)) :
    partialX k (varHInv : FormalBRSTSeries A n m) = 0 := by
  ext idx
  have hne : (idx.1, idx.2 + Finsupp.single k 1) ≠ (-1, 0) := by
    intro h
    have h2 := congrArg (fun p : BosonIndex n m ↦ p.2 k) h
    simp at h2
  simp [varHInv_def, monomial_coeff_of_ne hne]

@[simp]
theorem partialX_varC (k : Fin (n + m)) (a : Fin m) :
    partialX k (varC a : FormalBRSTSeries A n m) = 0 := by
  rw [varC_def]
  exact partialX_ofGhost k (ghostC a)

@[simp]
theorem partialX_varCBar (k : Fin (n + m)) (a : Fin m) :
    partialX k (varCBar a : FormalBRSTSeries A n m) = 0 := by
  rw [varCBar_def]
  exact partialX_ofGhost k (ghostCBar a)

@[simp]
theorem partialX_varX (k j : Fin (n + m)) :
    partialX k (varX j : FormalBRSTSeries A n m) = if j = k then 1 else 0 := by
  ext idx
  simp only [partialX_coeff, varX_def]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, one_coeff]
    by_cases h0 : idx = (0, 0)
    · subst h0
      simp
    · have hne : (idx.1, idx.2 + Finsupp.single j 1) ≠ (0, Finsupp.single j 1) := by
        intro heq
        apply h0
        have h1 : idx.1 = 0 := congrArg Prod.fst heq
        have h2 : idx.2 + Finsupp.single j 1 = Finsupp.single j 1 := congrArg Prod.snd heq
        have h20 : idx.2 = 0 := by
          ext x
          simpa using congrArg (fun v ↦ v x) h2
        exact Prod.ext h1 h20
      simp [monomial_coeff_of_ne hne, h0]
  · simp only [hjk, ↓reduceIte, zero_coeff]
    have hne : (idx.1, idx.2 + Finsupp.single k 1) ≠ (0, Finsupp.single j 1) := by
      intro heq
      have h2 := congrArg (fun p : BosonIndex n m ↦ p.2 k) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hjk] at h2
      omega
    simp [monomial_coeff_of_ne hne]

theorem partialX_comm (j k : Fin (n + m)) (f : FormalBRSTSeries A n m) :
    partialX j (partialX k f) = partialX k (partialX j f) := by
  ext idx
  simp only [partialX_coeff]
  have h1 : (idx.1, idx.2 + Finsupp.single k 1 + Finsupp.single j 1) =
      (idx.1, idx.2 + Finsupp.single j 1 + Finsupp.single k 1) := by
    ext <;> simp [add_right_comm]
  rw [h1, smul_smul, smul_smul]
  congr 1
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_apply, hjk, Ne.symm hjk, ↓reduceIte, add_zero]
    ring

theorem partialX_mem_filtrationSubmodule (k : Fin (n + m)) {l : ℤ} {f : FormalBRSTSeries A n m}
    (hf : f ∈ filtrationSubmodule l) :
    partialX k f ∈ filtrationSubmodule (l - 1) := by
  rw [mem_filtrationSubmodule_iff]
  intro idx hne
  simp only [partialX_coeff] at hne
  have hf0 : f.coeff (idx.1, idx.2 + Finsupp.single k 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hdeg := mem_filtrationSubmodule_iff.mp hf (idx.1, idx.2 + Finsupp.single k 1) hf0
  rw [bosonDeg_add_single_X] at hdeg
  omega

theorem partialX_mem_paritySubmodule (k : Fin (n + m)) {p : ZMod 2} {f : FormalBRSTSeries A n m}
    (hf : f ∈ paritySubmodule p) :
    partialX k f ∈ paritySubmodule p := by
  rw [mem_paritySubmodule_iff]
  intro idx
  simp only [partialX_coeff]
  exact (ghostParity p).smul_mem _
    (mem_paritySubmodule_iff.mp hf (idx.1, idx.2 + Finsupp.single k 1))

private theorem min_minDeg_sub_one_le_minDeg_partialX (k : Fin (n + m))
    (f : FormalBRSTSeries A n m) :
    min (minDeg f - 1) 0 ≤ minDeg (partialX k f) := by
  apply minDeg_ge_of_forall (min_le_right _ 0)
  intro idx hi
  simp only [partialX_coeff] at hi
  have hne : f.coeff (idx.1, idx.2 + Finsupp.single k 1) ≠ 0 := fun h0 ↦ hi (by simp [h0])
  have hle := minDeg_le hne
  rw [bosonDeg_add_single_X] at hle
  omega

/-- Leibniz rule $\partial_k(f g) = (\partial_k f) g + f (\partial_k g)$ on
`FormalBRSTSeries A n m`. -/
theorem partialX_mul (k : Fin (n + m)) (f g : FormalBRSTSeries A n m) :
    partialX k (f * g) = partialX k f * g + f * partialX k g := by
  classical
  ext idx
  let idx' : BosonIndex n m := (idx.1, idx.2 + Finsupp.single k 1)
  have hmin_df := min_minDeg_sub_one_le_minDeg_partialX k f
  have hmin_dg := min_minDeg_sub_one_le_minDeg_partialX k g
  let df := bosonDeg idx' - min (minDeg g) (minDeg (partialX k g))
  let dg := bosonDeg idx' - min (minDeg f) (minDeg (partialX k f))
  have hd_idx : bosonDeg idx' = bosonDeg idx + 1 := bosonDeg_add_single_X idx k
  have hfg : ((f * g).coeff idx') =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx',
        f.coeff p.1 * g.coeff p.2 :=
    mul_coeff_eq_sum_of_bounds f g idx' (by omega) (by omega)
  have hdfg : ((partialX k f * g).coeff idx) =
      ∑ p ∈ ((partialX k f).finite_deg (df - 1)).toFinset ×ˢ (g.finite_deg dg).toFinset
        with p.1 + p.2 = idx, (partialX k f).coeff p.1 * g.coeff p.2 :=
    mul_coeff_eq_sum_of_bounds (partialX k f) g idx (by omega) (by omega)
  have hfdg : ((f * partialX k g).coeff idx) =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ ((partialX k g).finite_deg (dg - 1)).toFinset
        with p.1 + p.2 = idx, f.coeff p.1 * (partialX k g).coeff p.2 :=
    mul_coeff_eq_sum_of_bounds f (partialX k g) idx (by omega) (by omega)
  rw [partialX_coeff, add_coeff]
  change ((idx.2 k + 1 : ℕ) : A) • (f * g).coeff idx' =
    (partialX k f * g).coeff idx + (f * partialX k g).coeff idx
  rw [hfg, hdfg, hfdg, Finset.smul_sum]
  let Sf := (f.finite_deg df).toFinset
  let Sg := (g.finite_deg dg).toFinset
  have h1_sum : (∑ p ∈ ((partialX k f).finite_deg (df - 1)).toFinset ×ˢ Sg with p.1 + p.2 = idx,
      (partialX k f).coeff p.1 * g.coeff p.2) =
      ∑ p ∈ Sf ×ˢ Sg with p.1 + p.2 = idx',
        (((p.1.2 k : ℕ) : A) • f.coeff p.1) * g.coeff p.2 := by
    let T1 := (Sf ×ˢ Sg).filter fun p ↦ p.1 + p.2 = idx'
    let T1' := T1.filter fun p ↦
      1 ≤ p.1.2 k ∧ (partialX k f).coeff (p.1.1, p.1.2 - Finsupp.single k 1) ≠ 0
    have hsub1 : (∑ p ∈ T1', (((p.1.2 k : ℕ) : A) • f.coeff p.1) * g.coeff p.2) =
        ∑ p ∈ T1, (((p.1.2 k : ℕ) : A) • f.coeff p.1) * g.coeff p.2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      dsimp only [T1, T1'] at hp hnot
      simp only [Finset.mem_filter, not_and, not_not] at hp hnot
      by_cases hpos : 1 ≤ p.1.2 k
      · have h0 := hnot hp hpos
        have hsub_add : p.1.2 - Finsupp.single k 1 + Finsupp.single k 1 = p.1.2 :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
        have hsubk : (p.1.2 - Finsupp.single k 1 : Fin (n + m) →₀ ℕ) k + 1 = p.1.2 k := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        rw [partialX_coeff, hsub_add, hsubk] at h0
        rw [h0, zero_mul]
      · have hk0 : p.1.2 k = 0 := by omega
        simp [hk0]
    rw [← hsub1]
    refine Finset.sum_nbij (fun p ↦ ((p.1.1, p.1.2 + Finsupp.single k 1), p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      dsimp only [T1', T1, Sf, Sg] at hp ⊢
      simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp ⊢
      have hf0 : f.coeff (p.1.1, p.1.2 + Finsupp.single k 1) ≠ 0 := by
        intro h0; apply hp.1.1.1; simp [h0]
      have hd1 : bosonDeg (p.1.1, p.1.2 + Finsupp.single k 1) ≤ df := by
        rw [bosonDeg_add_single_X]; omega
      have hsum : (p.1.1, p.1.2 + Finsupp.single k 1) + p.2 = idx' := by
        ext <;> simp [← hp.2, idx', add_right_comm]
      have hsub_back : (p.1.1, p.1.2 + Finsupp.single k 1 - Finsupp.single k 1) = p.1 := by
        ext <;> simp
      refine ⟨⟨⟨⟨hf0, hd1⟩, hp.1.2⟩, hsum⟩, ?_, ?_⟩
      · simp
      · rw [hsub_back]
        exact hp.1.1.1
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1.1 = p₂.1.1 := congrArg (fun q ↦ q.1.1) heq
      have h2 : p₁.1.2 + Finsupp.single k 1 = p₂.1.2 + Finsupp.single k 1 :=
        congrArg (fun q ↦ q.1.2) heq
      have h3 : p₁.2 = p₂.2 := congrArg (fun q ↦ q.2) heq
      refine Prod.ext (Prod.ext h1 (Finsupp.ext fun j ↦ ?_)) h3
      have h2j := congrArg (fun v ↦ v j) h2
      simp only [Finsupp.add_apply] at h2j
      exact add_right_cancel h2j
    · intro q hq
      simp only [T1', T1, Sf, Sg, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq ⊢
      have hpos : 1 ≤ q.1.2 k := hq.2.1
      have hsub_add : q.1.2 - Finsupp.single k 1 + Finsupp.single k 1 = q.1.2 :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
      refine ⟨((q.1.1, q.1.2 - Finsupp.single k 1), q.2), ?_, ?_⟩
      · have hd1 : bosonDeg (q.1.1, q.1.2 - Finsupp.single k 1) ≤ df - 1 := by
          have hdeg_add := bosonDeg_add_single_X (q.1.1, q.1.2 - Finsupp.single k 1) k
          have hq1_le : bosonDeg q.1 ≤ df := hq.1.1.1.2
          have hq1_eq : (q.1.1, q.1.2) = q.1 := Prod.mk.eta
          rw [hsub_add, hq1_eq] at hdeg_add
          omega
        refine ⟨⟨⟨hq.2.2, hd1⟩, hq.1.1.2⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · have h1 := congrArg Prod.fst hq.1.2
          simpa [idx'] using h1
        · apply add_right_cancel (b := Finsupp.single k 1)
          have h2 : q.1.2 + q.2.2 = idx.2 + Finsupp.single k 1 := congrArg Prod.snd hq.1.2
          calc q.1.2 - Finsupp.single k 1 + q.2.2 + Finsupp.single k 1
              = q.1.2 - Finsupp.single k 1 + Finsupp.single k 1 + q.2.2 :=
                add_right_comm _ _ _
            _ = q.1.2 + q.2.2 := by rw [hsub_add]
            _ = idx.2 + Finsupp.single k 1 := h2
      · exact Prod.ext (Prod.ext rfl hsub_add) rfl
    · intro p _
      simp [partialX_coeff]
  have h2_sum : (∑ p ∈ Sf ×ˢ ((partialX k g).finite_deg (dg - 1)).toFinset with p.1 + p.2 = idx,
      f.coeff p.1 * (partialX k g).coeff p.2) =
      ∑ p ∈ Sf ×ˢ Sg with p.1 + p.2 = idx',
        f.coeff p.1 * (((p.2.2 k : ℕ) : A) • g.coeff p.2) := by
    let T2 := (Sf ×ˢ Sg).filter fun p ↦ p.1 + p.2 = idx'
    let T2' := T2.filter fun p ↦
      1 ≤ p.2.2 k ∧ (partialX k g).coeff (p.2.1, p.2.2 - Finsupp.single k 1) ≠ 0
    have hsub2 : (∑ p ∈ T2', f.coeff p.1 * (((p.2.2 k : ℕ) : A) • g.coeff p.2)) =
        ∑ p ∈ T2, f.coeff p.1 * (((p.2.2 k : ℕ) : A) • g.coeff p.2) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      dsimp only [T2, T2'] at hp hnot
      simp only [Finset.mem_filter, not_and, not_not] at hp hnot
      by_cases hpos : 1 ≤ p.2.2 k
      · have h0 := hnot hp hpos
        have hsub_add : p.2.2 - Finsupp.single k 1 + Finsupp.single k 1 = p.2.2 :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
        have hsubk : (p.2.2 - Finsupp.single k 1 : Fin (n + m) →₀ ℕ) k + 1 = p.2.2 k := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        rw [partialX_coeff, hsub_add, hsubk] at h0
        rw [h0, mul_zero]
      · have hk0 : p.2.2 k = 0 := by omega
        simp [hk0]
    rw [← hsub2]
    refine Finset.sum_nbij (fun p ↦ (p.1, (p.2.1, p.2.2 + Finsupp.single k 1)))
      ?_ ?_ ?_ ?_
    · intro p hp
      dsimp only [T2', T2, Sf, Sg] at hp ⊢
      simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp ⊢
      have hg0 : g.coeff (p.2.1, p.2.2 + Finsupp.single k 1) ≠ 0 := by
        intro h0; apply hp.1.2.1; simp [h0]
      have hd2 : bosonDeg (p.2.1, p.2.2 + Finsupp.single k 1) ≤ dg := by
        rw [bosonDeg_add_single_X]; omega
      have hsum : p.1 + (p.2.1, p.2.2 + Finsupp.single k 1) = idx' := by
        ext <;> simp [← hp.2, idx', add_assoc]
      have hsub_back : (p.2.1, p.2.2 + Finsupp.single k 1 - Finsupp.single k 1) = p.2 := by
        ext <;> simp
      refine ⟨⟨⟨hp.1.1, ⟨hg0, hd2⟩⟩, hsum⟩, ?_, ?_⟩
      · simp
      · rw [hsub_back]
        exact hp.1.2.1
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := congrArg (fun q ↦ q.1) heq
      have h2 : p₁.2.1 = p₂.2.1 := congrArg (fun q ↦ q.2.1) heq
      have h3 : p₁.2.2 + Finsupp.single k 1 = p₂.2.2 + Finsupp.single k 1 :=
        congrArg (fun q ↦ q.2.2) heq
      refine Prod.ext h1 (Prod.ext h2 (Finsupp.ext fun j ↦ ?_))
      have h3j := congrArg (fun v ↦ v j) h3
      simp only [Finsupp.add_apply] at h3j
      exact add_right_cancel h3j
    · intro q hq
      simp only [T2', T2, Sf, Sg, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq ⊢
      have hpos : 1 ≤ q.2.2 k := hq.2.1
      have hsub_add : q.2.2 - Finsupp.single k 1 + Finsupp.single k 1 = q.2.2 :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
      refine ⟨(q.1, (q.2.1, q.2.2 - Finsupp.single k 1)), ?_, ?_⟩
      · have hd2 : bosonDeg (q.2.1, q.2.2 - Finsupp.single k 1) ≤ dg - 1 := by
          have hdeg_add := bosonDeg_add_single_X (q.2.1, q.2.2 - Finsupp.single k 1) k
          have hq2_le : bosonDeg q.2 ≤ dg := hq.1.1.2.2
          have hq2_eq : (q.2.1, q.2.2) = q.2 := Prod.mk.eta
          rw [hsub_add, hq2_eq] at hdeg_add
          omega
        refine ⟨⟨hq.1.1.1, ⟨hq.2.2, hd2⟩⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · have h1 := congrArg Prod.fst hq.1.2
          simpa [idx'] using h1
        · apply add_right_cancel (b := Finsupp.single k 1)
          have h2 : q.1.2 + q.2.2 = idx.2 + Finsupp.single k 1 := congrArg Prod.snd hq.1.2
          calc q.1.2 + (q.2.2 - Finsupp.single k 1) + Finsupp.single k 1
              = q.1.2 + (q.2.2 - Finsupp.single k 1 + Finsupp.single k 1) :=
                add_assoc _ _ _
            _ = q.1.2 + q.2.2 := by rw [hsub_add]
            _ = idx.2 + Finsupp.single k 1 := h2
      · exact Prod.ext rfl (Prod.ext rfl hsub_add)
    · intro p _
      simp [partialX_coeff]
  rw [h1_sum, h2_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Finset.mem_filter] at hp
  have hk : p.1.2 k + p.2.2 k = idx.2 k + 1 := by
    have := congrArg (fun r : BosonIndex n m ↦ r.2 k) hp.2
    simpa [idx'] using this
  have hcast : ((idx.2 k + 1 : ℕ) : A) = ((p.1.2 k : ℕ) : A) + ((p.2.2 k : ℕ) : A) := by
    rw [← hk, Nat.cast_add]
  rw [hcast, add_smul, smul_mul_assoc, mul_smul_comm]

theorem partialX_pow (k : Fin (n + m)) (N : ℕ) {θ : FormalBRSTSeries A n m}
    (hcomm : Commute θ (partialX k θ)) :
    partialX k (θ ^ N) = N • (θ ^ (N - 1) * partialX k θ) := by
  induction N with
  | zero =>
    rw [pow_zero, one_eq_ofCoeff_one]
    simp
  | succ N ih =>
    rw [pow_succ, partialX_mul, ih, Nat.succ_sub_one]
    cases N with
    | zero =>
      simp
    | succ N =>
      rw [Nat.succ_sub_one]
      have hmul_assoc_smul :
          ((N + 1) • (θ ^ N * partialX k θ)) * θ = (N + 1) • (θ ^ N * (partialX k θ * θ)) := by
        rw [← Nat.cast_smul_eq_nsmul A, smul_mul_assoc, Nat.cast_smul_eq_nsmul, mul_assoc]
      calc (N + 1) • (θ ^ N * partialX k θ) * θ + θ ^ (N + 1) * partialX k θ
          = (N + 1) • (θ ^ N * (partialX k θ * θ)) + θ ^ (N + 1) * partialX k θ :=
            congrArg (· + θ ^ (N + 1) * partialX k θ) hmul_assoc_smul
        _ = (N + 1) • (θ ^ N * (θ * partialX k θ)) + θ ^ (N + 1) * partialX k θ := by
            rw [hcomm.eq]
        _ = (N + 1) • (θ ^ (N + 1) * partialX k θ) + 1 • (θ ^ (N + 1) * partialX k θ) := by
            rw [← mul_assoc, ← pow_succ, one_nsmul]
        _ = (N + 1 + 1) • (θ ^ (N + 1) * partialX k θ) := by
            rw [← add_nsmul]

/-- Chain rule $\partial_k \exp(\theta) = \exp(\theta) \partial_k \theta$ for $\theta \in F_1$
commuting with $\partial_k \theta$. -/
theorem partialX_expSeries [Algebra ℚ A] (k : Fin (n + m)) {θ : FormalBRSTSeries A n m}
    (hθ : θ ∈ filtrationSubmodule 1) (hcomm : Commute θ (partialX k θ)) :
    partialX k (expSeries θ) = expSeries θ * partialX k θ := by
  ext idx
  let idx' : BosonIndex n m := (idx.1, idx.2 + Finsupp.single k 1)
  have hd_idx : bosonDeg idx' = bosonDeg idx + 1 := bosonDeg_add_single_X idx k
  let K := (max 0 (bosonDeg idx') + 2).toNat
  have hK' : bosonDeg idx' < (K : ℤ) := by omega
  have hK : bosonDeg idx < (K : ℤ) := by omega
  have hmin_exp : 0 ≤ minDeg (expSeries θ) :=
    minDeg_ge_of_forall le_rfl
      (mem_filtrationSubmodule_iff.mp (expSeries_mem_filtrationSubmodule_zero hθ))
  have hmin_dθ : 0 ≤ minDeg (partialX k θ) := by
    apply minDeg_ge_of_forall le_rfl
    have hmem0 : partialX k θ ∈ filtrationSubmodule (1 - 1) :=
      partialX_mem_filtrationSubmodule k hθ
    simpa using mem_filtrationSubmodule_iff.mp hmem0
  let df := max 0 (bosonDeg idx)
  let dg := max 0 (bosonDeg idx)
  rw [partialX_coeff,
    expSeries_coeff_of_mem_filtrationSubmodule_one (A := A) hθ idx' (K := K) hK' (by omega),
    Finset.smul_sum]
  have hsum_eq : (∑ N ∈ Finset.range K,
      ((idx.2 k + 1 : ℕ) : A) • (((N.factorial : ℚ)⁻¹) • (θ ^ N).coeff idx')) =
      (∑ N ∈ Finset.range K, ((N.factorial : ℚ)⁻¹) • partialX k (θ ^ N)).coeff idx := by
    rw [sum_coeff]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [smul_coeff, partialX_coeff, smul_comm]
  rw [hsum_eq]
  have hderiv_sum : (∑ N ∈ Finset.range K, ((N.factorial : ℚ)⁻¹) • partialX k (θ ^ N)) =
      (∑ i ∈ Finset.range (K - 1), ((i.factorial : ℚ)⁻¹) • (θ ^ i)) * partialX k θ := by
    have hK_pos : 0 < K := by omega
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hK_pos)
    rw [hM, Nat.succ_sub_one, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    have hd1 : partialX k (1 : FormalBRSTSeries A n m) = 0 := by
      rw [one_eq_ofCoeff_one]; simp
    rw [hd1, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialX_pow k (i + 1) hcomm, Nat.succ_sub_one, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, smul_mul_assoc]
    congr 1
    have hfac_eq : ((i + 1).factorial : ℚ) = ((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ i
    have hne1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hne2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [hfac_eq]
    field_simp
  rw [hderiv_sum]
  let P := ∑ i ∈ Finset.range (K - 1), ((i.factorial : ℚ)⁻¹) • (θ ^ i)
  have hP_mem : P ∈ filtrationSubmodule (A := A) (n := n) (m := m) 0 :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_of_tower_mem _ ((i.factorial : ℚ)⁻¹)
        (filtrationSubmodule_antitone (by omega) (pow_mem_filtrationSubmodule (N := i) hθ))
  have hmin_P : 0 ≤ minDeg P :=
    minDeg_ge_of_forall le_rfl (mem_filtrationSubmodule_iff.mp hP_mem)
  have hP_coeff : ∀ j : BosonIndex n m, bosonDeg j ≤ df →
      P.coeff j = (expSeries θ).coeff j := by
    intro j hj
    have hjK : bosonDeg j < ((K - 1 : ℕ) : ℤ) := by omega
    rw [expSeries_coeff_of_mem_filtrationSubmodule_one (A := A) hθ j (K := K - 1) hjK (by omega)]
    simp [P, sum_coeff, smul_coeff]
  have hmul1 : (P * partialX k θ).coeff idx =
      ∑ p ∈ (P.finite_deg df).toFinset ×ˢ ((partialX k θ).finite_deg dg).toFinset
        with p.1 + p.2 = idx, P.coeff p.1 * (partialX k θ).coeff p.2 :=
    mul_coeff_eq_sum_of_bounds P (partialX k θ) idx (by omega) (by omega)
  have hmul2 : (expSeries θ * partialX k θ).coeff idx =
      ∑ p ∈ ((expSeries θ).finite_deg df).toFinset ×ˢ
        ((partialX k θ).finite_deg dg).toFinset with p.1 + p.2 = idx,
        (expSeries θ).coeff p.1 * (partialX k θ).coeff p.2 :=
    mul_coeff_eq_sum_of_bounds (expSeries θ) (partialX k θ) idx (by omega) (by omega)
  rw [hmul1, hmul2]
  refine Finset.sum_nbij' (fun p ↦ p) (fun p ↦ p) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp ⊢
    rw [hP_coeff p.1 hp.1.1.2] at hp
    exact hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp ⊢
    rw [← hP_coeff p.1 hp.1.1.2] at hp
    exact hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp
    rw [hP_coeff p.1 hp.1.1.2]

/-- Chain rule $\partial_k \exp(\theta) = \exp(\theta) \partial_k \theta$ for even
$\theta \in F_1 \cap R_0$. -/
theorem partialX_expSeries_of_even [Algebra ℚ A] (k : Fin (n + m)) {θ : FormalBRSTSeries A n m}
    (hθ : θ ∈ filtrationSubmodule 1) (heven : θ ∈ paritySubmodule 0) :
    partialX k (expSeries θ) = expSeries θ * partialX k θ :=
  partialX_expSeries k hθ (commute_of_mem_paritySubmodule_zero heven _)

/-- Over $A = \mathbb{C}$, $n = 1$, $m = 2$, the odd element
$\theta = X^0 c^0 + X^1 c^1 \in F_1$ violates
$\partial_0 \exp(\theta) = \exp(\theta)\partial_0 \theta$,
showing that evenness (or commutativity with $\partial_k \theta$) is required. -/
theorem not_forall_partialX_expSeries_of_mem_filtrationSubmodule_one :
    ∃ θ : FormalBRSTSeries ℂ 1 2, θ ∈ filtrationSubmodule 1 ∧
      partialX 0 (expSeries θ) ≠ expSeries θ * partialX 0 θ := by
  let θ : FormalBRSTSeries ℂ 1 2 := varX 0 * varC 0 + varX 1 * varC 1
  have hmemX : ∀ j : Fin 3, (varX j : FormalBRSTSeries ℂ 1 2) ∈ filtrationSubmodule 1 := by
    intro j
    rw [mem_filtrationSubmodule_iff]
    intro idx hne
    by_cases h : idx = (0, Finsupp.single j 1)
    · subst h
      rw [bosonDeg_single_X]
    · rw [varX_def, monomial_coeff_of_ne h] at hne
      exact False.elim (hne rfl)
  have hmemC : ∀ a : Fin 2, (varC a : FormalBRSTSeries ℂ 1 2) ∈ filtrationSubmodule 0 := by
    intro a
    rw [mem_filtrationSubmodule_iff]
    intro idx hne
    by_cases h : idx = (0, 0)
    · subst h
      rw [show ((0, 0) : BosonIndex 1 2) = 0 from rfl, bosonDeg_zero]
    · rw [varC_def, ofGhost_def, monomial_coeff_of_ne h] at hne
      exact False.elim (hne rfl)
  have hθ : θ ∈ filtrationSubmodule 1 := by
    refine (filtrationSubmodule 1).add_mem ?_ ?_
    · simpa using mul_mem_filtrationSubmodule (hmemX 0) (hmemC 0)
    · simpa using mul_mem_filtrationSubmodule (hmemX 1) (hmemC 1)
  have hθ_odd : θ ∈ paritySubmodule 1 := by
    refine (paritySubmodule 1).add_mem ?_ ?_
    · simpa using mul_mem_paritySubmodule
        (varX_mem_paritySubmodule_zero (A := ℂ) (n := 1) (m := 2) 0)
        (varC_mem_paritySubmodule_one (A := ℂ) (n := 1) (m := 2) 0)
    · simpa using mul_mem_paritySubmodule
        (varX_mem_paritySubmodule_zero (A := ℂ) (n := 1) (m := 2) 1)
        (varC_mem_paritySubmodule_one (A := ℂ) (n := 1) (m := 2) 1)
  have hθ_sq : θ ^ 2 = 0 :=
    Superalgebra.sq_eq_zero_of_mem_one (𝒜 := paritySubmodule (A := ℂ) (n := 1) (m := 2)) hθ_odd
  have hexp : expSeries θ = 1 + θ := by
    ext idx
    let K := (max 0 (bosonDeg idx) + 2).toNat
    rw [expSeries_coeff_of_mem_filtrationSubmodule_one hθ idx (K := K) (by omega) (by omega)]
    have hK2 : 2 ≤ K := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK2
    rw [hd, show 2 + d = d + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    have hhigh :
        ∑ x ∈ Finset.range d, (((x + 2).factorial : ℚ)⁻¹) • (θ ^ (x + 2)).coeff idx = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [pow_add, hθ_sq, mul_zero, zero_coeff, smul_zero]
    rw [hhigh, zero_add]
    simp [add_comm]
  have hdθ : partialX 0 θ = varC 0 := by
    simp [θ, map_add, partialX_mul]
  refine ⟨θ, hθ, fun heq ↦ ?_⟩
  rw [hexp, map_add, show partialX 0 (1 : FormalBRSTSeries ℂ 1 2) = 0 by
    rw [one_eq_ofCoeff_one]; simp, zero_add, hdθ, add_mul, one_mul] at heq
  have hzero : (θ * varC 0).coeff (0, Finsupp.single 1 1) = 0 := by
    have := congrArg (fun s ↦ s.coeff (0, Finsupp.single 1 1)) heq
    simpa using this.symm
  have hmul : θ * varC 0 = varX 1 * (varC 1 * varC 0) := by
    simp [θ, add_mul, mul_assoc]
  rw [hmul, varC_def, varC_def, ofGhost_mul, varX_def, ofGhost_def,
    monomial_mul_monomial] at hzero
  simp only [Prod.mk_add_mk, add_zero, monomial_coeff_self] at hzero
  let s : Finset (Fin 4) := {0, 1}
  have hc10 : ghostC (A := ℂ) (m := 2) 1 * ghostC 0 = -(ghostGenBasis ℂ 2).ExteriorAlgebra s := by
    rw [ghostC_anticomm, ghostC_eq_iota_basis, ghostC_eq_iota_basis]
    congr 1
    exact
      (TauCeti.ExteriorAlgebra.basis_pair (ghostGenBasis ℂ 2) (by decide : (0 : Fin 4) < 1)).symm
  rw [hc10] at hzero
  have hrepr := congrArg (fun u ↦ ((ghostGenBasis ℂ 2).ExteriorAlgebra.repr u) s) hzero
  simp at hrepr

end PartialX

section SeriesDeriv

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n m : ℕ}

/-- Lift an $R$-derivation $D : A \to A$ to an $R$-linear derivation on `GhostAlgebra A m`
annihilating all ghost and antighost generators $c^a, \bar{c}_a$, defined coefficientwise in the
standard Grassmann monomial basis `(ghostGenBasis A m).ExteriorAlgebra`. -/
noncomputable def ghostDeriv (D : Derivation R A A) :
    GhostAlgebra A m →ₗ[R] GhostAlgebra A m where
  toFun u :=
    ∑ s : Finset (Fin (m + m)),
      D (((ghostGenBasis A m).ExteriorAlgebra.repr u) s) • (ghostGenBasis A m).ExteriorAlgebra s
  map_add' u v := by
    simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsmul : ((ghostGenBasis A m).ExteriorAlgebra.repr (r • u)) s =
        r • (((ghostGenBasis A m).ExteriorAlgebra.repr u) s) := by
      rw [← IsScalarTower.algebraMap_smul A, LinearEquiv.map_smul, Finsupp.smul_apply,
        IsScalarTower.algebraMap_smul]
    rw [hsmul, D.map_smul, IsScalarTower.smul_assoc]

private theorem ghostBasis_empty_eq_one :
    (ghostGenBasis A m).ExteriorAlgebra (∅ : Finset (Fin (m + m))) = 1 := by
  rw [(ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort]
  simp

private theorem ghostDeriv_smul_basis (D : Derivation R A A) (a : A)
    (s : Finset (Fin (m + m))) :
    ghostDeriv D (a • (ghostGenBasis A m).ExteriorAlgebra s) =
      D a • (ghostGenBasis A m).ExteriorAlgebra s := by
  dsimp [ghostDeriv]
  rw [LinearEquiv.map_smul, Module.Basis.repr_self]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_of_ne hts, map_zero, zero_smul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ s))

private theorem ghostDeriv_smul_eq (D : Derivation R A A) (a : A) (u : GhostAlgebra A m) :
    ghostDeriv D (a • u) = D a • u + a • ghostDeriv D u := by
  have hu := ((ghostGenBasis A m).ExteriorAlgebra.sum_repr u).symm
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul, ghostDeriv_smul_basis, ghostDeriv_smul_basis, Derivation.leibniz,
    add_smul, smul_eq_mul, smul_eq_mul, mul_comm _ (D a), mul_smul, mul_smul, add_comm]

private theorem exists_zsmul_iota_mul_basis :
    ∀ (l : List (Fin (m + m))) (t : Finset (Fin (m + m))),
      ∃ (z : ℤ) (w : Finset (Fin (m + m))),
        ((l.map (ghostGenBasis A m)).map (ExteriorAlgebra.ι A)).prod *
          (ghostGenBasis A m).ExteriorAlgebra t =
          z • (ghostGenBasis A m).ExteriorAlgebra w
  | [], t => ⟨1, t, by simp⟩
  | i :: l, t => by
    obtain ⟨z, w, ih⟩ := exists_zsmul_iota_mul_basis l t
    simp only [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm]
    rw [TauCeti.ExteriorAlgebra.ι_mul_basis]
    split_ifs with hiw
    · exact ⟨0, w, by simp⟩
    · exact ⟨z * (TauCeti.ExteriorAlgebra.basisEraseSign i (insert i w) : ℤ),
        insert i w, by rw [Units.smul_def, smul_smul]⟩

private theorem ghostDeriv_basis_mul_basis (D : Derivation R A A)
    (s t : Finset (Fin (m + m))) :
    ghostDeriv D ((ghostGenBasis A m).ExteriorAlgebra s *
      (ghostGenBasis A m).ExteriorAlgebra t) = 0 := by
  rw [(ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort s]
  obtain ⟨z, w, hzw⟩ := exists_zsmul_iota_mul_basis (m := m) (A := A) (s.sort (· ≤ ·)) t
  rw [hzw, map_zsmul]
  have hw0 : ghostDeriv D ((ghostGenBasis A m).ExteriorAlgebra w) = 0 := by
    simpa using ghostDeriv_smul_basis D 1 w
  rw [hw0, zsmul_zero]

theorem ghostDeriv_mul (D : Derivation R A A) (u v : GhostAlgebra A m) :
    ghostDeriv D (u * v) = ghostDeriv D u * v + u * ghostDeriv D v := by
  have hu := ((ghostGenBasis A m).ExteriorAlgebra.sum_repr u).symm
  have hv := ((ghostGenBasis A m).ExteriorAlgebra.sum_repr v).symm
  conv_lhs => rw [hu, hv]
  conv_rhs => rw [hu, hv]
  rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set a := ((ghostGenBasis A m).ExteriorAlgebra.repr u) s
  set b := ((ghostGenBasis A m).ExteriorAlgebra.repr v) t
  set es := (ghostGenBasis A m).ExteriorAlgebra s
  set et := (ghostGenBasis A m).ExteriorAlgebra t
  rw [smul_mul_smul_comm, ghostDeriv_smul_eq, ghostDeriv_basis_mul_basis, smul_zero, add_zero,
    ghostDeriv_smul_basis, ghostDeriv_smul_basis, Derivation.leibniz,
    add_smul, smul_eq_mul, smul_eq_mul,
    smul_mul_smul_comm, smul_mul_smul_comm]
  dsimp only [es, et]
  rw [mul_comm b (D a), add_comm]

@[simp]
theorem ghostDeriv_one (D : Derivation R A A) :
    ghostDeriv D (1 : GhostAlgebra A m) = 0 := by
  rw [← ghostBasis_empty_eq_one]
  simpa using ghostDeriv_smul_basis D 1 ∅

@[simp]
theorem ghostDeriv_algebraMap (D : Derivation R A A) (a : A) :
    ghostDeriv D (algebraMap A (GhostAlgebra A m) a) =
      algebraMap A (GhostAlgebra A m) (D a) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← ghostBasis_empty_eq_one]
  exact ghostDeriv_smul_basis D a ∅

@[simp]
theorem ghostDeriv_ghostC (D : Derivation R A A) (a : Fin m) :
    ghostDeriv D (ghostC a : GhostAlgebra A m) = 0 := by
  rw [ghostC_eq_iota_basis]
  have h1 : ExteriorAlgebra.ι A (ghostGenBasis A m (Fin.castAdd m a)) =
      (1 : A) • (ghostGenBasis A m).ExteriorAlgebra {Fin.castAdd m a} := by
    rw [one_smul, (ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort]
    simp
  rw [h1, ghostDeriv_smul_basis, Derivation.map_one_eq_zero, zero_smul]

@[simp]
theorem ghostDeriv_ghostCBar (D : Derivation R A A) (a : Fin m) :
    ghostDeriv D (ghostCBar a : GhostAlgebra A m) = 0 := by
  rw [ghostCBar_eq_iota_basis]
  have h1 : ExteriorAlgebra.ι A (ghostGenBasis A m (Fin.natAdd m a)) =
      (1 : A) • (ghostGenBasis A m).ExteriorAlgebra {Fin.natAdd m a} := by
    rw [one_smul, (ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort]
    simp
  rw [h1, ghostDeriv_smul_basis, Derivation.map_one_eq_zero, zero_smul]

/-- Coefficientwise lift of an $R$-derivation $D : A \to A$ to an $R$-linear derivation on
`FormalBRSTSeries A n m` annihilating $h, h^{-1}, X^k, c^a, \bar{c}_a$. -/
noncomputable def seriesDeriv (D : Derivation R A A) :
    FormalBRSTSeries A n m →ₗ[R] FormalBRSTSeries A n m where
  toFun f :=
    { coeff := fun idx ↦ ghostDeriv D (f.coeff idx)
      finite_deg := fun k ↦ (f.finite_deg k).subset fun idx hidx ↦
        ⟨fun hf0 ↦ hidx.1 (by simp [hf0]), hidx.2⟩ }
  map_add' f g := by ext idx; simp [map_add]
  map_smul' r f := by ext idx; simp [map_smul]

@[simp]
theorem seriesDeriv_coeff (D : Derivation R A A) (f : FormalBRSTSeries A n m)
    (idx : BosonIndex n m) :
    (seriesDeriv D f).coeff idx = ghostDeriv D (f.coeff idx) := by rfl

private theorem min_minDeg_le_minDeg_seriesDeriv (D : Derivation R A A)
    (f : FormalBRSTSeries A n m) :
    min (minDeg f) 0 ≤ minDeg (seriesDeriv D f) := by
  apply minDeg_ge_of_forall (min_le_right _ 0)
  intro i hi
  simp only [seriesDeriv_coeff] at hi
  have hne : f.coeff i ≠ 0 := fun h0 ↦ hi (by simp [h0])
  exact (min_le_left _ 0).trans (minDeg_le hne)

/-- Leibniz rule for the coefficientwise derivation lift `seriesDeriv D`. -/
theorem seriesDeriv_mul (D : Derivation R A A) (f g : FormalBRSTSeries A n m) :
    seriesDeriv D (f * g) = seriesDeriv D f * g + f * seriesDeriv D g := by
  ext idx
  rw [seriesDeriv_coeff, add_coeff]
  have hmin_df := min_minDeg_le_minDeg_seriesDeriv D f
  have hmin_dg := min_minDeg_le_minDeg_seriesDeriv D g
  let df := bosonDeg idx - min (minDeg g) (minDeg (seriesDeriv D g))
  let dg := bosonDeg idx - min (minDeg f) (minDeg (seriesDeriv D f))
  have hfg : ((f * g).coeff idx) =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        f.coeff p.1 * g.coeff p.2 :=
    mul_coeff_eq_sum_of_bounds f g idx (by omega) (by omega)
  have hdfg : ((seriesDeriv D f * g).coeff idx) =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        ghostDeriv D (f.coeff p.1) * g.coeff p.2 :=
    mul_coeff_eq_sum_superset (seriesDeriv D f) g idx
      (fun x hx hdx ↦ (f.finite_deg df).mem_toFinset.mpr
        ⟨fun h0 ↦ hx (by simp [h0]), by omega⟩)
      (fun y hy hdy ↦ (g.finite_deg dg).mem_toFinset.mpr ⟨hy, by omega⟩)
  have hfdg : ((f * seriesDeriv D g).coeff idx) =
      ∑ p ∈ (f.finite_deg df).toFinset ×ˢ (g.finite_deg dg).toFinset with p.1 + p.2 = idx,
        f.coeff p.1 * ghostDeriv D (g.coeff p.2) :=
    mul_coeff_eq_sum_superset f (seriesDeriv D g) idx
      (fun x hx hdx ↦ (f.finite_deg df).mem_toFinset.mpr ⟨hx, by omega⟩)
      (fun y hy hdy ↦ (g.finite_deg dg).mem_toFinset.mpr
        ⟨fun h0 ↦ hy (by simp [h0]), by omega⟩)
  rw [hfg, hdfg, hfdg, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact ghostDeriv_mul D _ _

@[simp]
theorem seriesDeriv_one (D : Derivation R A A) :
    seriesDeriv D (1 : FormalBRSTSeries A n m) = 0 := by
  ext idx
  by_cases h : idx = (0, 0)
  · subst h; simp [one_coeff]
  · simp [one_coeff, h]

@[simp]
theorem seriesDeriv_ofCoeff (D : Derivation R A A) (a : A) :
    seriesDeriv D (ofCoeff a : FormalBRSTSeries A n m) = ofCoeff (D a) := by
  ext idx
  by_cases h : idx = (0, 0)
  · subst h; simp [ofCoeff_def]
  · simp [ofCoeff_def, monomial_coeff_of_ne h]

@[simp]
theorem seriesDeriv_varH (D : Derivation R A A) :
    seriesDeriv D (varH : FormalBRSTSeries A n m) = 0 := by
  ext idx
  by_cases h : idx = (1, 0)
  · subst h; simp [varH_def]
  · simp [varH_def, monomial_coeff_of_ne h]

@[simp]
theorem seriesDeriv_varHInv (D : Derivation R A A) :
    seriesDeriv D (varHInv : FormalBRSTSeries A n m) = 0 := by
  ext idx
  by_cases h : idx = (-1, 0)
  · subst h; simp [varHInv_def]
  · simp [varHInv_def, monomial_coeff_of_ne h]

@[simp]
theorem seriesDeriv_varX (D : Derivation R A A) (j : Fin (n + m)) :
    seriesDeriv D (varX j : FormalBRSTSeries A n m) = 0 := by
  ext idx
  by_cases h : idx = (0, Finsupp.single j 1)
  · subst h; simp [varX_def]
  · simp [varX_def, monomial_coeff_of_ne h]

@[simp]
theorem seriesDeriv_varC (D : Derivation R A A) (a : Fin m) :
    seriesDeriv D (varC a : FormalBRSTSeries A n m) = 0 := by
  ext idx
  by_cases h : idx = (0, 0)
  · subst h; simp [varC_def, ofGhost_def]
  · simp [varC_def, ofGhost_def, monomial_coeff_of_ne h]

@[simp]
theorem seriesDeriv_varCBar (D : Derivation R A A) (a : Fin m) :
    seriesDeriv D (varCBar a : FormalBRSTSeries A n m) = 0 := by
  ext idx
  by_cases h : idx = (0, 0)
  · subst h; simp [varCBar_def, ofGhost_def]
  · simp [varCBar_def, ofGhost_def, monomial_coeff_of_ne h]

theorem seriesDeriv_mem_filtrationSubmodule (D : Derivation R A A) {l : ℤ}
    {f : FormalBRSTSeries A n m} (hf : f ∈ filtrationSubmodule l) :
    seriesDeriv D f ∈ filtrationSubmodule l := by
  rw [mem_filtrationSubmodule_iff]
  intro idx hne
  apply mem_filtrationSubmodule_iff.mp hf idx
  intro h0
  apply hne
  simp [h0]

theorem seriesDeriv_partialX_comm (D : Derivation R A A) (k : Fin (n + m))
    (f : FormalBRSTSeries A n m) :
    seriesDeriv D (partialX k f) = partialX k (seriesDeriv D f) := by
  ext idx
  simp only [seriesDeriv_coeff, partialX_coeff]
  have h1 : (((idx.2 k + 1 : ℕ) : A) • f.coeff (idx.1, idx.2 + Finsupp.single k 1)) =
      ((idx.2 k + 1 : ℕ) : R) • f.coeff (idx.1, idx.2 + Finsupp.single k 1) := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have h2 : (((idx.2 k + 1 : ℕ) : A) • ghostDeriv D (f.coeff (idx.1, idx.2 + Finsupp.single k 1))) =
      ((idx.2 k + 1 : ℕ) : R) • ghostDeriv D (f.coeff (idx.1, idx.2 + Finsupp.single k 1)) := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rw [h1, h2, map_smul]

theorem seriesDeriv_pow (D : Derivation R A A) (N : ℕ) {θ : FormalBRSTSeries A n m}
    (hcomm : Commute θ (seriesDeriv D θ)) :
    seriesDeriv D (θ ^ N) = N • (θ ^ (N - 1) * seriesDeriv D θ) := by
  induction N with
  | zero =>
    rw [pow_zero]
    simp
  | succ N ih =>
    rw [pow_succ, seriesDeriv_mul, ih, Nat.succ_sub_one]
    cases N with
    | zero => simp
    | succ N =>
      rw [Nat.succ_sub_one]
      have hmul_assoc_smul :
          ((N + 1) • (θ ^ N * seriesDeriv D θ)) * θ =
            (N + 1) • (θ ^ N * (seriesDeriv D θ * θ)) := by
        rw [← Nat.cast_smul_eq_nsmul A, smul_mul_assoc, Nat.cast_smul_eq_nsmul, mul_assoc]
      calc (N + 1) • (θ ^ N * seriesDeriv D θ) * θ + θ ^ (N + 1) * seriesDeriv D θ
          = (N + 1) • (θ ^ N * (seriesDeriv D θ * θ)) + θ ^ (N + 1) * seriesDeriv D θ :=
            congrArg (· + θ ^ (N + 1) * seriesDeriv D θ) hmul_assoc_smul
        _ = (N + 1) • (θ ^ N * (θ * seriesDeriv D θ)) + θ ^ (N + 1) * seriesDeriv D θ := by
            rw [hcomm.eq]
        _ = (N + 1) • (θ ^ (N + 1) * seriesDeriv D θ) + 1 • (θ ^ (N + 1) * seriesDeriv D θ) := by
            rw [← mul_assoc, ← pow_succ, one_nsmul]
        _ = (N + 1 + 1) • (θ ^ (N + 1) * seriesDeriv D θ) := by
            rw [← add_nsmul]

theorem seriesDeriv_expSeries [Algebra ℚ A] (D : Derivation R A A)
    {θ : FormalBRSTSeries A n m} (hθ : θ ∈ filtrationSubmodule 1)
    (hcomm : Commute θ (seriesDeriv D θ)) :
    seriesDeriv D (expSeries θ) = expSeries θ * seriesDeriv D θ := by
  ext idx
  let df := max 0 (bosonDeg idx)
  let dg := max 0 (bosonDeg idx)
  let K := (df + 2).toNat
  have hK : bosonDeg idx < (K : ℤ) := by omega
  have hmin_exp : 0 ≤ minDeg (expSeries θ) :=
    minDeg_ge_of_forall le_rfl
      (mem_filtrationSubmodule_iff.mp (expSeries_mem_filtrationSubmodule_zero hθ))
  have hmin_dθ : 0 ≤ minDeg (seriesDeriv D θ) := by
    apply minDeg_ge_of_forall le_rfl
    have hmem1 := mem_filtrationSubmodule_iff.mp (seriesDeriv_mem_filtrationSubmodule D hθ)
    exact fun j hj ↦ (by omega : (0 : ℤ) ≤ 1).trans (hmem1 j hj)
  rw [seriesDeriv_coeff,
    expSeries_coeff_of_mem_filtrationSubmodule_one (A := A) hθ idx (K := K) hK (by omega),
    map_sum]
  have hsum_eq : (∑ N ∈ Finset.range K,
      ghostDeriv D (((N.factorial : ℚ)⁻¹) • (θ ^ N).coeff idx)) =
      (∑ N ∈ Finset.range K, ((N.factorial : ℚ)⁻¹) • seriesDeriv D (θ ^ N)).coeff idx := by
    rw [sum_coeff]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [smul_coeff, seriesDeriv_coeff]
    have hq1 : ((N.factorial : ℚ)⁻¹) • (θ ^ N).coeff idx =
        algebraMap ℚ A (N.factorial : ℚ)⁻¹ • (θ ^ N).coeff idx := by
      rw [algebraMap_smul]
    have hq2 : ((N.factorial : ℚ)⁻¹) • ghostDeriv D ((θ ^ N).coeff idx) =
        algebraMap ℚ A (N.factorial : ℚ)⁻¹ • ghostDeriv D ((θ ^ N).coeff idx) := by
      rw [algebraMap_smul]
    rw [hq1, hq2, Algebra.smul_def, Algebra.smul_def, ghostDeriv_mul]
    have hDq : ghostDeriv D
        (algebraMap A (GhostAlgebra A m) (algebraMap ℚ A (N.factorial : ℚ)⁻¹)) = 0 := by
      rw [ghostDeriv_algebraMap]
      have hrat : D (algebraMap ℚ A (N.factorial : ℚ)⁻¹) = 0 := by
        let q : A := algebraMap ℚ A (N.factorial : ℚ)
        let qInv : A := algebraMap ℚ A (N.factorial : ℚ)⁻¹
        have hq_inv : qInv * q = 1 := by
          dsimp [q, qInv]
          rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), map_one]
        have hq_inv' : q * qInv = 1 := by rw [mul_comm, hq_inv]
        have hnat : D q = 0 := by
          have hq_nat : q = (N.factorial : ℕ) • (1 : A) := by
            simp [q]
          rw [hq_nat, map_nsmul, Derivation.map_one_eq_zero, smul_zero]
        have h2 : q * D qInv = 0 := by
          have := congrArg D hq_inv'
          rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnat, smul_zero, add_zero,
            smul_eq_mul] at this
          exact this
        calc D qInv = 1 * D qInv := (one_mul _).symm
          _ = (qInv * q) * D qInv := by rw [hq_inv]
          _ = qInv * (q * D qInv) := mul_assoc _ _ _
          _ = 0 := by rw [h2, mul_zero]
      rw [hrat, map_zero]
    rw [hDq, zero_mul, zero_add]
  rw [hsum_eq]
  have hderiv_sum : (∑ N ∈ Finset.range K, ((N.factorial : ℚ)⁻¹) • seriesDeriv D (θ ^ N)) =
      (∑ i ∈ Finset.range (K - 1), ((i.factorial : ℚ)⁻¹) • (θ ^ i)) * seriesDeriv D θ := by
    have hK_pos : 0 < K := by omega
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hK_pos)
    rw [hM, Nat.succ_sub_one, Finset.sum_range_succ']
    simp only [pow_zero, seriesDeriv_one, smul_zero, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [seriesDeriv_pow D (i + 1) hcomm, Nat.succ_sub_one, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, smul_mul_assoc]
    congr 1
    have hfac_eq : ((i + 1).factorial : ℚ) = ((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ i
    have hne1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hne2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [hfac_eq]
    field_simp
  rw [hderiv_sum]
  let P := ∑ i ∈ Finset.range (K - 1), ((i.factorial : ℚ)⁻¹) • (θ ^ i)
  have hP_mem : P ∈ filtrationSubmodule (A := A) (n := n) (m := m) 0 :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_of_tower_mem _ ((i.factorial : ℚ)⁻¹)
        (filtrationSubmodule_antitone (by omega) (pow_mem_filtrationSubmodule (N := i) hθ))
  have hmin_P : 0 ≤ minDeg P :=
    minDeg_ge_of_forall le_rfl (mem_filtrationSubmodule_iff.mp hP_mem)
  have hP_coeff : ∀ j : BosonIndex n m, bosonDeg j ≤ df →
      P.coeff j = (expSeries θ).coeff j := by
    intro j hj
    have hjK : bosonDeg j < ((K - 1 : ℕ) : ℤ) := by omega
    rw [expSeries_coeff_of_mem_filtrationSubmodule_one (A := A) hθ j (K := K - 1) hjK (by omega)]
    simp [P, sum_coeff, smul_coeff]
  have hmul1 : (P * seriesDeriv D θ).coeff idx =
      ∑ p ∈ (P.finite_deg df).toFinset ×ˢ ((seriesDeriv D θ).finite_deg dg).toFinset
        with p.1 + p.2 = idx, P.coeff p.1 * (seriesDeriv D θ).coeff p.2 :=
    mul_coeff_eq_sum_of_bounds P (seriesDeriv D θ) idx (by omega) (by omega)
  have hmul2 : (expSeries θ * seriesDeriv D θ).coeff idx =
      ∑ p ∈ ((expSeries θ).finite_deg df).toFinset ×ˢ
        ((seriesDeriv D θ).finite_deg dg).toFinset with p.1 + p.2 = idx,
        (expSeries θ).coeff p.1 * (seriesDeriv D θ).coeff p.2 :=
    mul_coeff_eq_sum_of_bounds (expSeries θ) (seriesDeriv D θ) idx (by omega) (by omega)
  rw [hmul1, hmul2]
  refine Finset.sum_nbij' (fun p ↦ p) (fun p ↦ p) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp ⊢
    rw [hP_coeff p.1 hp.1.1.2] at hp
    exact hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp ⊢
    rw [← hP_coeff p.1 hp.1.1.2] at hp
    exact hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hp
    rw [hP_coeff p.1 hp.1.1.2]

end SeriesDeriv

section LaurentPowerSeriesDefs

/-- The target ring $A[[h]][h^{-1}]$ of formal Laurent power series in $h$, realized as
`FormalBRSTSeries A 0 0`. -/
abbrev LaurentPowerSeries (A : Type*) [CommRing A] :=
  FormalBRSTSeries A 0 0

/-- Canonical $A$-algebra isomorphism $\bigwedge^*_A (A^0) \to A$. -/
noncomputable def ghostZeroToCoeff {A : Type*} [CommRing A] : GhostAlgebra A 0 →ₐ[A] A :=
  ExteriorAlgebra.lift A ⟨0, fun _ ↦ by simp⟩

theorem ghostZeroToCoeff_algebraMap {A : Type*} [CommRing A] (a : A) :
    ghostZeroToCoeff (algebraMap A (GhostAlgebra A 0) a) = a :=
  AlgHom.commutes ghostZeroToCoeff a

@[simp]
theorem algebraMap_ghostZeroToCoeff {A : Type*} [CommRing A] (u : GhostAlgebra A 0) :
    algebraMap A (GhostAlgebra A 0) (ghostZeroToCoeff u) = u := by
  induction u using ExteriorAlgebra.induction with
  | algebraMap a => simp
  | ι v =>
    have hv : v = 0 := funext fun i ↦ Fin.elim0 i
    simp [hv]
  | mul u v ihu ihv =>
    simp only [map_mul, ihu, ihv]
  | add u v ihu ihv =>
    simp only [map_add, ihu, ihv]

/-- Coefficient of $h^\alpha$ in $f \in A[[h]][h^{-1}]$. -/
noncomputable def laurentCoeff {A : Type*} [CommRing A] (f : LaurentPowerSeries A) (α : ℤ) : A :=
  ghostZeroToCoeff (f.coeff (α, 0))

theorem laurentCoeff_def {A : Type*} [CommRing A] (f : LaurentPowerSeries A) (α : ℤ) :
    laurentCoeff f α = ghostZeroToCoeff (f.coeff (α, 0)) := by rfl

@[simp]
theorem laurentCoeff_zero {A : Type*} [CommRing A] (α : ℤ) :
    laurentCoeff (0 : LaurentPowerSeries A) α = 0 := by
  simp [laurentCoeff]

@[simp]
theorem laurentCoeff_add {A : Type*} [CommRing A] (f g : LaurentPowerSeries A) (α : ℤ) :
    laurentCoeff (f + g) α = laurentCoeff f α + laurentCoeff g α := by
  simp [laurentCoeff, map_add]

@[simp]
theorem laurentCoeff_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (r : R) (f : LaurentPowerSeries A) (α : ℤ) :
    laurentCoeff (r • f) α = r • laurentCoeff f α := by
  rw [laurentCoeff, smul_coeff, ← IsScalarTower.algebraMap_smul A,
    AlgHom.map_smul_of_tower, IsScalarTower.algebraMap_smul, laurentCoeff]

@[simp]
theorem laurentCoeff_ofCoeff {A : Type*} [CommRing A] (a : A) (α : ℤ) :
    laurentCoeff (ofCoeff a : LaurentPowerSeries A) α = if α = 0 then a else 0 := by
  by_cases hα : α = 0
  · subst hα
    simp [laurentCoeff, ofCoeff_def]
  · have hne : ((α, 0) : BosonIndex 0 0) ≠ (0, 0) := fun h ↦ hα (congrArg Prod.fst h)
    simp [laurentCoeff, ofCoeff_coeff_of_ne hne, hα]

/-- Extensionality for `LaurentPowerSeries A` by $h^\alpha$-coefficients. -/
@[ext]
theorem laurent_ext {A : Type*} [CommRing A] {f g : LaurentPowerSeries A}
    (h : ∀ α : ℤ, laurentCoeff f α = laurentCoeff g α) : f = g := by
  ext idx
  rcases idx with ⟨α, β⟩
  have hβ : β = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
  subst hβ
  have hα := congrArg (algebraMap A (GhostAlgebra A 0)) (h α)
  simpa [laurentCoeff] using hα

/-- Every element of `LaurentPowerSeries A` is even (`m = 0`), so multiplication is commutative. -/
theorem laurent_mem_paritySubmodule_zero {A : Type*} [CommRing A] (f : LaurentPowerSeries A) :
    f ∈ paritySubmodule 0 := by
  rw [mem_paritySubmodule_iff]
  intro idx
  rw [← algebraMap_ghostZeroToCoeff (f.coeff idx)]
  exact algebraMap_mem_ghostParity_zero _

/-- Commutative ring structure on `LaurentPowerSeries A` ($A[[h]][h^{-1}]$). -/
noncomputable instance instCommRingLaurentPowerSeries {A : Type*} [CommRing A] :
    CommRing (LaurentPowerSeries A) where
  mul_comm f g := (commute_of_mem_paritySubmodule_zero (laurent_mem_paritySubmodule_zero f) g).eq

/-- The truncated submodule $h^{\lfloor k/2 \rfloor} A[h^{-1}] \subseteq A[[h]][h^{-1}]$ consisting
of Laurent polynomials in $h^{-1}$ supported on powers $h^\alpha$ with
$\alpha \le \lfloor k/2 \rfloor$. -/
def laurentUpperSubmodule (A : Type*) [CommRing A] (k : ℤ) :
    Submodule A (LaurentPowerSeries A) where
  carrier := { f | ∀ α : ℤ, laurentCoeff f α ≠ 0 → α ≤ k / 2 }
  add_mem' {a b} ha hb α hne := by
    by_cases ha0 : laurentCoeff a α = 0
    · exact hb α fun hb0 ↦ hne (by rw [laurentCoeff_add, ha0, hb0, add_zero])
    · exact ha α ha0
  zero_mem' _ h := False.elim (h (laurentCoeff_zero _))
  smul_mem' r {f} hf α hne :=
    hf α fun hf0 ↦ hne (by rw [laurentCoeff_smul, hf0, smul_zero])

theorem mem_laurentUpperSubmodule_iff {A : Type*} [CommRing A] {k : ℤ}
    {f : LaurentPowerSeries A} :
    f ∈ laurentUpperSubmodule A k ↔ ∀ α : ℤ, laurentCoeff f α ≠ 0 → α ≤ k / 2 := by rfl

/-- Geometric inverse series $\sum_{N=0}^\infty (-u)^N \in A[[h]][h^{-1}]$ for $u \in F_1$. -/
noncomputable def geomOneAddInv {A : Type*} [CommRing A] (u : LaurentPowerSeries A) :
    LaurentPowerSeries A where
  coeff idx :=
    ∑ N ∈ Finset.range (max 0 (bosonDeg idx) + 1).toNat, ((-u) ^ N).coeff idx
  finite_deg k := by
    by_cases hk : k < 0
    · have hemp : { idx : BosonIndex 0 0 |
          (∑ N ∈ Finset.range (max 0 (bosonDeg idx) + 1).toNat,
            ((-u) ^ N).coeff idx) ≠ 0 ∧ bosonDeg idx ≤ k } = ∅ := by
        ext idx
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        intro hne
        by_contra hle
        have hrange : (max 0 (bosonDeg idx) + 1).toNat = 1 := by omega
        rw [hrange, Finset.sum_range_one] at hne
        simp only [pow_zero, one_coeff, ne_eq, ite_eq_right_iff, not_forall] at hne
        rcases hne with ⟨rfl, _⟩
        rw [bosonDeg_mk_zero] at hle
        omega
      rw [hemp]
      exact Set.finite_empty
    · push Not at hk
      let M := (k + 1).toNat
      have hfin : (⋃ N ∈ Finset.range M,
          { idx : BosonIndex 0 0 | ((-u) ^ N).coeff idx ≠ 0 ∧ bosonDeg idx ≤ k }).Finite :=
        (Finset.range M).finite_toSet.biUnion fun N _ ↦ ((-u) ^ N).finite_deg k
      refine hfin.subset fun idx hidx ↦ ?_
      rcases hidx with ⟨hne, hdk⟩
      obtain ⟨N, hN, hN0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      simp only [Finset.mem_range] at hN
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
      exact ⟨N, by omega, hN0, hdk⟩

private theorem geomOneAddInv_coeff_of_mem {A : Type*} [CommRing A]
    {u : LaurentPowerSeries A} (hu : u ∈ filtrationSubmodule 1)
    (idx : BosonIndex 0 0) {K : ℕ} (hK : bosonDeg idx < (K : ℤ)) (hK0 : 0 < K) :
    (geomOneAddInv u).coeff idx = ∑ N ∈ Finset.range K, ((-u) ^ N).coeff idx := by
  change (∑ N ∈ Finset.range (max 0 (bosonDeg idx) + 1).toNat, ((-u) ^ N).coeff idx) =
    ∑ N ∈ Finset.range K, ((-u) ^ N).coeff idx
  have hle : (max 0 (bosonDeg idx) + 1).toNat ≤ K := Int.toNat_le.mpr (by omega)
  refine Finset.sum_subset (Finset.range_mono hle) fun N _ hnot ↦ ?_
  simp only [Finset.mem_range, not_lt] at hnot
  have hpow := mem_filtrationSubmodule_iff.mp
    (pow_mem_filtrationSubmodule (N := N) ((filtrationSubmodule 1).neg_mem hu)) idx
  by_contra hne
  have := hpow hne
  omega

/-- Any element $1 + u$ with $u \in F_1$ in `LaurentPowerSeries A` has inverse `geomOneAddInv u`. -/
theorem mul_geomOneAddInv {A : Type*} [CommRing A] {u : LaurentPowerSeries A}
    (hu : u ∈ filtrationSubmodule 1) :
    (1 + u) * geomOneAddInv u = 1 := by
  apply laurent_ext
  intro α
  let idx : BosonIndex 0 0 := (α, 0)
  let K := (max 0 (bosonDeg idx) + 2).toNat
  have hK : bosonDeg idx < (K : ℤ) := by omega
  let P := ∑ N ∈ Finset.range K, (-u) ^ N
  have h1u_mem : 1 + u ∈ filtrationSubmodule (A := A) (n := 0) (m := 0) 0 := by
    refine (filtrationSubmodule 0).add_mem ?_ (filtrationSubmodule_antitone (by omega) hu)
    rw [mem_filtrationSubmodule_iff]
    intro j hj
    simp only [one_coeff, ne_eq, ite_eq_right_iff, not_forall] at hj
    rcases hj with ⟨rfl, _⟩
    rw [show ((0, 0) : BosonIndex 0 0) = 0 from rfl, bosonDeg_zero]
  have hP_mem : P ∈ filtrationSubmodule (A := A) (n := 0) (m := 0) 0 :=
    Submodule.sum_mem _ fun N _ ↦
      filtrationSubmodule_antitone (by omega)
        (pow_mem_filtrationSubmodule ((filtrationSubmodule 1).neg_mem hu))
  have hg_mem : geomOneAddInv u ∈ filtrationSubmodule (A := A) (n := 0) (m := 0) 0 := by
    rw [mem_filtrationSubmodule_iff]
    intro j hj
    by_contra hlt
    push Not at hlt
    rw [geomOneAddInv_coeff_of_mem hu j (K := 1) (by omega) (by omega),
      Finset.sum_range_one] at hj
    simp only [pow_zero, one_coeff, ne_eq, ite_eq_right_iff, not_forall] at hj
    rcases hj with ⟨rfl, _⟩
    rw [bosonDeg_mk_zero] at hlt
    omega
  have hmin1u : 0 ≤ minDeg (1 + u) :=
    minDeg_ge_of_forall le_rfl (mem_filtrationSubmodule_iff.mp h1u_mem)
  have hminP : 0 ≤ minDeg P :=
    minDeg_ge_of_forall le_rfl (mem_filtrationSubmodule_iff.mp hP_mem)
  have hming : 0 ≤ minDeg (geomOneAddInv u) :=
    minDeg_ge_of_forall le_rfl (mem_filtrationSubmodule_iff.mp hg_mem)
  let d := max 0 (bosonDeg idx)
  have hcoeff_eq : ∀ j : BosonIndex 0 0, bosonDeg j ≤ d →
      (geomOneAddInv u).coeff j = P.coeff j := by
    intro j hj
    rw [geomOneAddInv_coeff_of_mem hu j (K := K) (by omega) (by omega), sum_coeff]
  have hm1 := mul_coeff_eq_sum_of_bounds (1 + u) (geomOneAddInv u) idx
    (df := d) (dg := d) (by omega) (by omega)
  have hm2 := mul_coeff_eq_sum_of_bounds (1 + u) P idx
    (df := d) (dg := d) (by omega) (by omega)
  have heq_prod : ((1 + u) * geomOneAddInv u).coeff idx = ((1 + u) * P).coeff idx := by
    rw [hm1, hm2]
    refine Finset.sum_nbij' (fun p ↦ p) (fun p ↦ p) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp ⊢
      rw [hcoeff_eq p.2 hp.1.2.2] at hp
      exact hp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp ⊢
      rw [← hcoeff_eq p.2 hp.1.2.2] at hp
      exact hp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp
      rw [hcoeff_eq p.2 hp.1.2.2]
  have htel : (1 + u) * P = 1 - (-u) ^ K := by
    have hgeom := geom_sum_mul_neg (-u) K
    have h1 : 1 - (-u) = 1 + u := sub_neg_eq_add 1 u
    rw [h1, mul_comm] at hgeom
    exact hgeom
  have hpow0 : ((-u) ^ K).coeff idx = 0 := by
    have hmem := mem_filtrationSubmodule_iff.mp
      (pow_mem_filtrationSubmodule (N := K) ((filtrationSubmodule 1).neg_mem hu)) idx
    by_contra hne
    have := hmem hne
    omega
  simp only [laurentCoeff]
  change ghostZeroToCoeff (((1 + u) * geomOneAddInv u).coeff idx) =
    ghostZeroToCoeff ((1 : LaurentPowerSeries A).coeff idx)
  rw [heq_prod, htel, sub_coeff, hpow0, sub_zero]

/-- Any formal power series $f = c_0 + O(h) \in F_0 \subseteq A[[h]][h^{-1}]$ whose
$h^0$-coefficient $c_0 \in A$ is a unit is invertible in `LaurentPowerSeries A`. -/
theorem isUnit_laurent_of_mem_filtrationSubmodule_zero {A : Type*} [CommRing A]
    {f : LaurentPowerSeries A} (hf : f ∈ filtrationSubmodule 0)
    (hc₀ : IsUnit (laurentCoeff f 0)) : IsUnit f := by
  obtain ⟨u₀, hu₀⟩ := hc₀
  let cInv : LaurentPowerSeries A := ofCoeff (↑u₀⁻¹ : A)
  let cVal : LaurentPowerSeries A := ofCoeff (↑u₀ : A)
  have hc_mul : cVal * cInv = 1 := by
    dsimp only [cVal, cInv]
    rw [← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul, Units.mul_inv, map_one]
  let r : LaurentPowerSeries A := cInv * f - 1
  have hr : r ∈ filtrationSubmodule 1 := by
    rw [mem_filtrationSubmodule_iff]
    intro idx hne
    rcases idx with ⟨α, β⟩
    have hβ : β = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
    subst hβ
    have hcInv_eq : cInv = (↑u₀⁻¹ : A) • (1 : LaurentPowerSeries A) := by
      rw [Algebra.smul_def, mul_one, algebraMap_eq_ofCoeff]
    have hcf_eq : cInv * f = (↑u₀⁻¹ : A) • f := by
      rw [hcInv_eq, smul_mul_assoc, one_mul]
    by_cases hα0 : α = 0
    · subst hα0
      exfalso
      apply hne
      have hlaur : laurentCoeff (cInv * f - 1) 0 = 0 := by
        rw [sub_eq_add_neg, laurentCoeff_add, hcf_eq, laurentCoeff_smul, smul_eq_mul,
          ← hu₀, Units.inv_mul]
        simp [laurentCoeff, one_coeff]
      have h00 := congrArg (algebraMap A (GhostAlgebra A 0)) hlaur
      simpa [laurentCoeff, r] using h00
    · have h10 : (1 : LaurentPowerSeries A).coeff (α, 0) = 0 := by
        have hne0 : ((α, 0) : BosonIndex 0 0) ≠ (0, 0) := fun h ↦ hα0 (congrArg Prod.fst h)
        simp [one_coeff, hne0]
      rw [sub_coeff, h10, sub_zero, hcf_eq, smul_coeff] at hne
      have hf_ne : f.coeff (α, 0) ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hdeg := mem_filtrationSubmodule_iff.mp hf (α, 0) hf_ne
      simp only [bosonDeg_single_h] at hdeg ⊢
      omega
  have h1r : IsUnit (1 + r) := IsUnit.of_mul_eq_one (geomOneAddInv r) (mul_geomOneAddInv hr)
  have hcVal : IsUnit cVal := IsUnit.of_mul_eq_one cInv hc_mul
  have hf_eq : f = cVal * (1 + r) := by
    have : 1 + r = cInv * f := by simp [r]
    rw [this, ← mul_assoc, hc_mul, one_mul]
  rw [hf_eq]
  exact hcVal.mul h1r

end LaurentPowerSeriesDefs

end Papers.arxiv_2609_05872
