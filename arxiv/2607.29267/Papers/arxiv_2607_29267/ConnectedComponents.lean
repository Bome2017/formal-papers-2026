/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lotz, Abhiram Natarajan,
   "Khovanskii's Bezout-type Theorem for Pfaffian Functions: A Self-Contained Proof, and
   Applications", arXiv:2607.29267, https://arxiv.org/abs/2607.29267. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Clopen
public import Papers.arxiv_2607_29267.Defs
public import Papers.arxiv_2607_29267.KhovanskiiTheorem

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Papers.arxiv_2607_29267.ComponentReduction
import Papers.arxiv_2607_29267.PfaffianAlgebra
import TauCeti.Topology.ConnectedComponents

/-!
# Connected Components of Pfaffian Zero Sets (Theorem 1.2)

This module formalizes Theorem 1.2 (`thm:pfaffian-connected-components`, Equation 1.1 / `eq:jones`)
and completes Section 5 of `arXiv:2607.29267`:

* `zeroSet`: the common zero set `𝒵(f₁, …, fₘ) = {x ∈ ℝⁿ | ∀ r, fᵣ(x) = 0}`.
* `connectedComponentsBound`: the explicit bound (Equation 1.1), written in `ℕ` without underflow,
  together with `connectedComponentsBound_int_eq` certifying exact equality in `ℤ` with
  `2^(s(s-1)/2 + 1) * (α + 2β - 1)^(n - 1) * β * (n(α + 2β - 2) + α(min k s - 1) + 2)^s`.
* `theorem_pfaffian_connected_components` and `theorem_pfaffian_connected_components_dependsOnVars`:
  Theorem 1.2 under the sharp repaired condition `1 ≤ n` and `1 ≤ β`.
* `theorem_pfaffian_connected_components_counterexample_beta_zero`: genuine-carrier counterexample
  showing why `1 ≤ β` is necessary (`β = 0` yields bound `0` on `𝒵(0) = ℝ` with `1` component).
* `nonvacuity_theorem_khovanskii` and `nonvacuity_theorem_pfaffian_connected_components`:
  non-degenerate `s = 1` (`e^x - 1 = 0`) witnesses for Theorems 1.1 and 1.2.

All results are proved under standard Lean axioms.
-/

public section

open Set Function

namespace Papers.arxiv_2607_29267

/-! ### Common Zero Set and Connected-Components Bound (Equation 1.1) -/

/-- The common zero set `𝒵(f₁, …, fₘ) = {x ∈ ℝⁿ | ∀ r, fᵣ(x) = 0}` of a family of functions. -/
def zeroSet {n m : ℕ} (F : Fin m → (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ r : Fin m, F r x = 0}

@[simp]
theorem mem_zeroSet {n m : ℕ} (F : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    x ∈ zeroSet F ↔ ∀ r : Fin m, F r x = 0 := by
  rfl

/-- The explicit bound of Theorem 1.2 (`eq:jones`):
`2^(s(s-1)/2 + 1) * (α + 2β - 1)^(n - 1) * β * (n(α + 2β - 2) + min k s * α + 2 - α)^s`.
Writing `n * (α + 2 * β - 2) + min k s * α + 2 - α` avoids `ℕ`-subtraction truncation in
`min k s - 1` when `min k s = 0` (see `connectedComponentsBound_int_eq`). -/
def connectedComponentsBound (n α β s k : ℕ) : ℕ :=
  2 ^ (s * (s - 1) / 2 + 1) * (α + 2 * β - 1) ^ (n - 1) * β *
    (n * (α + 2 * β - 2) + min k s * α + 2 - α) ^ s

/-- Under `1 ≤ n`, `1 ≤ α`, and `1 ≤ β`, the natural-number formula `connectedComponentsBound`
casts to `ℤ` as the exact paper expression (Equation 1.1) with `α * (min k s - 1)`. -/
theorem connectedComponentsBound_int_eq {n α β s k : ℕ}
    (hn : 1 ≤ n) (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    ((connectedComponentsBound n α β s k : ℕ) : ℤ) =
      (2 : ℤ) ^ (s * (s - 1) / 2 + 1) * ((α : ℤ) + 2 * (β : ℤ) - 1) ^ (n - 1) * (β : ℤ) *
        ((n : ℤ) * ((α : ℤ) + 2 * (β : ℤ) - 2) +
          (α : ℤ) * ((min k s : ℤ) - 1) + 2) ^ s := by
  unfold connectedComponentsBound
  have h1 : 1 ≤ α + 2 * β := by omega
  have h2 : 2 ≤ α + 2 * β := by omega
  have hα_le : α ≤ n * (α + 2 * β - 2) + min k s * α + 2 := by
    have hmul : α ≤ n * (α + 2 * β - 2) := by
      calc α = 1 * α := (one_mul α).symm
        _ ≤ n * (α + 2 * β - 2) := Nat.mul_le_mul hn (by omega)
    omega
  push_cast [h1, h2, hα_le]
  ring

/-! ### Arithmetic Matching with Theorem 1.1 -/

private lemma khovanskiiBound_critSystem_eq {n α β s k : ℕ}
    (hn : 1 ≤ n) (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    khovanskiiBound α s k (fun j : Fin n ↦ if j.1 = 0 then 2 * β else α + 2 * β - 1) =
      connectedComponentsBound n α β s k := by
  let βc : Fin n → ℕ := fun j ↦ if j.1 = 0 then 2 * β else α + 2 * β - 1
  let j₀ : Fin n := ⟨0, hn⟩
  have hprod : (∏ j : Fin n, βc j) = 2 * β * (α + 2 * β - 1) ^ (n - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ βc (Finset.mem_univ j₀)]
    have h0 : βc j₀ = 2 * β := by simp [βc, j₀]
    have hrest : ∀ j ∈ Finset.univ.erase j₀, βc j = α + 2 * β - 1 := by
      intro j hj
      have hne : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [βc, hne]
    rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ j : Fin n, (βc j - 1)) = (2 * β - 1) + (n - 1) * (α + 2 * β - 2) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ βc j - 1) (Finset.mem_univ j₀)]
    have h0 : βc j₀ - 1 = 2 * β - 1 := by simp [βc, j₀]
    have hrest : ∀ j ∈ Finset.univ.erase j₀, βc j - 1 = α + 2 * β - 2 := by
      intro j hj
      have hne : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp only [βc, hne, ↓reduceIte]
      omega
    rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  have hbase : (∑ j : Fin n, (βc j - 1)) + min k s * α + 1 =
      n * (α + 2 * β - 2) + min k s * α + 2 - α := by
    rw [hsum]
    have hn_eq : n * (α + 2 * β - 2) = (n - 1) * (α + 2 * β - 2) + (α + 2 * β - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [Nat.add_mul, one_mul]
    rw [hn_eq]
    omega
  rw [khovanskiiBound_def]
  change 2 ^ (s * (s - 1) / 2) * (∏ j : Fin n, βc j) *
      ((∑ j : Fin n, (βc j - 1)) + min k s * α + 1) ^ s =
    connectedComponentsBound n α β s k
  rw [hprod, hbase]
  unfold connectedComponentsBound
  rw [pow_succ]
  ring

private lemma finite_and_natCard_le_of_finset_card_le' {ι : Type*} {B : ℕ}
    (h : ∀ T : Finset ι, T.card ≤ B) :
    Finite ι ∧ Nat.card ι ≤ B := by
  classical
  have hfin : Finite ι := by
    by_contra hinf
    have _ : Infinite ι := not_finite_iff_infinite.mp hinf
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq ι (B + 1)
    have hle := h T
    omega
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact h Finset.univ

/-! ### Theorem 1.2: Connected Components of Pfaffian Zero Sets -/

/-- **Theorem 1.2** (`thm:pfaffian-connected-components`, coordinate-subset form):
Let `f₁, …, fₘ : ℝⁿ → ℝ` (`n ≥ 1`) be global Pfaffian functions sharing a Pfaffian chain `c` of
chain-degree `α` and order `s`, each of degree at most `β ≥ 1`, such that the chain depends only
on a subset `S ⊆ Fin n` of at most `k` coordinates. Then the zero set
`𝒵(f₁, …, fₘ) = {x ∈ ℝⁿ | ∀ r, fᵣ(x) = 0}` has finitely many connected components, and their
number is at most `connectedComponentsBound n α β s k`. -/
theorem theorem_pfaffian_connected_components_dependsOnVars {n m α β s k : ℕ}
    (hn : 1 ≤ n) (hβ : 1 ≤ β)
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s)
    (S : Finset (Fin n)) (hS : S.card ≤ k) (hdep : c.DependsOnVars S)
    (F : Fin m → (Fin n → ℝ) → ℝ)
    (hF : ∀ r : Fin m, IsPfaffianWithChain c β (F r)) :
    Finite (ConnectedComponents (zeroSet F)) ∧
      Nat.card (ConnectedComponents (zeroSet F)) ≤ connectedComponentsBound n α β s k := by
  classical
  let f : (Fin n → ℝ) → ℝ := fun x ↦ ∑ r : Fin m, F r x ^ 2
  have hf_pfaff : IsPfaffianWithChain c (2 * β) f := IsPfaffianWithChain.sum_sq hF
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := hf_pfaff.contDiff_univ
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg (F r x)
  have hzero_eq : {x | f x = 0} = zeroSet F := by
    ext x
    simp only [mem_ofPred_eq, mem_zeroSet, f]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg (F r x)]
    simp
  refine finite_and_natCard_le_of_finset_card_le' fun T ↦ ?_
  let N : ℕ := T.card
  let e : Fin N ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hrep : ∀ i : Fin N, ∃ x : zeroSet F, (x : ConnectedComponents (zeroSet F)) = (e i).1 :=
    fun i ↦ Quotient.exists_rep (e i).1
  choose q hq using hrep
  let p : Fin N → Fin n → ℝ := fun i ↦ (q i).1
  have hpZ : ∀ i : Fin N, f (p i) = 0 := fun i ↦ by
    have hx : p i ∈ zeroSet F := (q i).2
    rw [← hzero_eq] at hx
    exact hx
  have hp_dist : ∀ i j : Fin N, i ≠ j →
      connectedComponentIn {x | f x = 0} (p i) ≠ connectedComponentIn {x | f x = 0} (p j) := by
    intro i j hij hEq
    rw [hzero_eq] at hEq
    have hcc : ((q i : zeroSet F) : ConnectedComponents (zeroSet F)) =
        (q j : ConnectedComponents (zeroSet F)) :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (q i).2 (q j).2).mpr hEq
    rw [hq i, hq j] at hcc
    exact hij (e.injective (Subtype.ext hcc))
  obtain ⟨R, ε, cVec, solSet, _, _, hsol_card, hsol_sub⟩ :=
    exists_critSystem_regularSolutions_ge hn hf_cd hf_nonneg p hpZ hp_dist
  let βc : Fin n → ℕ := fun j ↦ if j.1 = 0 then 2 * β else α + 2 * β - 1
  have hFε_pfaff : IsPfaffianWithChain c (2 * β) (perturbedSumSq f R ε) := by
    have h1 : IsPfaffianWithChain c (max (2 * β) 2)
        (fun x ↦ f x + ε * ((∑ j : Fin n, x j ^ 2) - R ^ 2)) :=
      hf_pfaff.add_normSq_sub ε R
    have hmax : max (2 * β) 2 = 2 * β := max_eq_left (by omega)
    rw [hmax] at h1
    have hFε_eq : perturbedSumSq f R ε = fun x ↦ f x + ε * ((∑ j : Fin n, x j ^ 2) - R ^ 2) :=
      funext fun x ↦ by simp [perturbedSumSq_apply, euclidSq_apply]
    rwa [← hFε_eq] at h1
  have hcrit_pfaff : ∀ j : Fin n,
      IsPfaffianWithChain c (βc j) (fun x ↦ critSystem hn f R ε cVec x j) := by
    intro j
    by_cases hj : j.1 = 0
    · have hfn : (fun x ↦ critSystem hn f R ε cVec x j) = perturbedSumSq f R ε :=
        funext fun x ↦ by
          have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
          rw [hj0, critSystem_zero]
      rw [hfn]
      simpa [βc, hj] using hFε_pfaff
    · have hfn : (fun x ↦ critSystem hn f R ε cVec x j) =
          fun x ↦ partialDeriv (perturbedSumSq f R ε) j x -
            cVec j * partialDeriv (perturbedSumSq f R ε) ⟨0, hn⟩ x :=
        funext fun x ↦ critSystem_of_pos hn f R ε cVec x (Nat.pos_of_ne_zero hj)
      rw [hfn]
      have h1 := hFε_pfaff.partialDeriv j
      have h2 := (hFε_pfaff.partialDeriv ⟨0, hn⟩).smul (cVec j)
      simpa [βc, hj, max_self] using h1.sub h2
  obtain ⟨hreg_fin, hreg_card⟩ :=
    theorem_khovanskii_dependsOnVars c S hS hdep βc (critSystem hn f R ε cVec) hcrit_pfaff
  have hN_le : N ≤ Nat.card (regularSolutions (critSystem hn f R ε cVec) 0) := by
    have _ : Finite (regularSolutions (critSystem hn f R ε cVec) 0) := hreg_fin.to_subtype
    let inc : solSet → regularSolutions (critSystem hn f R ε cVec) 0 :=
      fun x ↦ ⟨x.1, hsol_sub x.2⟩
    have hinc_inj : Function.Injective inc := fun x y hxy ↦
      Subtype.ext (congrArg (Subtype.val : regularSolutions (critSystem hn f R ε cVec) 0 → _) hxy)
    calc N = solSet.card := hsol_card.symm
      _ = Nat.card solSet := by simp
      _ ≤ Nat.card (regularSolutions (critSystem hn f R ε cVec) 0) :=
        Nat.card_le_card_of_injective inc hinc_inj
  calc T.card = N := rfl
    _ ≤ Nat.card (regularSolutions (critSystem hn f R ε cVec) 0) := hN_le
    _ ≤ khovanskiiBound α s k βc := hreg_card
    _ = connectedComponentsBound n α β s k := khovanskiiBound_critSystem_eq hn c.alpha_pos hβ

/-- **Theorem 1.2** (`thm:pfaffian-connected-components`, first-`k`-variables form):
Let `f₁, …, fₘ : ℝⁿ → ℝ` (`n ≥ 1`) be global Pfaffian functions sharing a Pfaffian chain `c` of
chain-degree `α` and order `s`, each of degree at most `β ≥ 1`, such that the chain depends only
on the first `k ≤ n` variables `x₁, …, xₖ`. Then `𝒵(f₁, …, fₘ)` has finitely many connected
components, and their number is at most `connectedComponentsBound n α β s k`. -/
theorem theorem_pfaffian_connected_components {n m α β s k : ℕ}
    (hn : 1 ≤ n) (hk_le : k ≤ n) (hβ : 1 ≤ β)
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s)
    (hk : c.DependsOnFirst k)
    (F : Fin m → (Fin n → ℝ) → ℝ)
    (hF : ∀ r : Fin m, IsPfaffianWithChain c β (F r)) :
    Finite (ConnectedComponents (zeroSet F)) ∧
      Nat.card (ConnectedComponents (zeroSet F)) ≤ connectedComponentsBound n α β s k := by
  let S : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < k
  let e : Fin k ≃ {r : Fin n // r ∈ S} :=
    { toFun := fun i ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      invFun := fun r ↦ ⟨r.1.1, (Finset.mem_filter.mp r.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hS_card : S.card ≤ k := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hdep : c.DependsOnVars S := by
    rw [PfaffianChain.dependsOnVars_iff]
    rw [PfaffianChain.dependsOnFirst_iff] at hk
    intro i x y hxy
    exact hk i x y fun r hr ↦ hxy r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  exact theorem_pfaffian_connected_components_dependsOnVars hn hβ c S hS_card hdep F hF

/-! ### Sharpness Counterexample for `β = 0` in Theorem 1.2 -/

/-- Counterexample showing that the hypothesis `1 ≤ β` is necessary in Theorem 1.2:
for `n = 1, m = 1, α = 1, β = 0, s = 0, k = 0` and the constant-zero Pfaffian function `F 0 ≡ 0`,
the zero set `𝒵(F) = ℝ` has `1` connected component, whereas `connectedComponentsBound 1 1 0 0 0`
evaluates to `0`. -/
theorem theorem_pfaffian_connected_components_counterexample_beta_zero :
    ∃ (c : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 1 0)
      (F : Fin 1 → (Fin 1 → ℝ) → ℝ),
      c.DependsOnFirst 0 ∧
      (∀ r : Fin 1, IsPfaffianWithChain c 0 (F r)) ∧
      connectedComponentsBound 1 1 0 0 0 < Nat.card (ConnectedComponents (zeroSet F)) := by
  let c : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 1 0 :=
    PfaffianChain.empty isOpen_univ Nat.one_pos
  let F : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
  have hk : c.DependsOnFirst 0 := by
    rw [PfaffianChain.dependsOnFirst_iff]
    intro i
    exact i.elim0
  have hF : ∀ r : Fin 1, IsPfaffianWithChain c 0 (F r) := fun _ ↦ IsPfaffianWithChain.const c 0
  have hZ : zeroSet F = Set.univ := by
    ext x
    simp [F]
  have hconn : ConnectedSpace (zeroSet F) := by
    rw [hZ]
    have hpre : IsPreconnected (Set.univ : Set (Fin 1 → ℝ)) := isPreconnected_univ
    exact Subtype.connectedSpace ⟨⟨0, trivial⟩, hpre⟩
  have _ : Subsingleton (ConnectedComponents (zeroSet F)) := inferInstance
  let x₀ : ConnectedComponents (zeroSet F) := ConnectedComponents.mk ⟨0, by simp [hZ]⟩
  have hcard : Nat.card (ConnectedComponents (zeroSet F)) = 1 := by
    let _ : Unique (ConnectedComponents (zeroSet F)) :=
      { default := x₀
        uniq := fun a ↦ Subsingleton.elim a x₀ }
    exact Nat.card_unique
  refine ⟨c, F, hk, hF, ?_⟩
  rw [hcard]
  norm_num [connectedComponentsBound]

/-! ### Non-Vacuity Witnesses for Theorems 1.1 and 1.2 -/

private noncomputable def expOneChain : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 1 1 where
  isOpen := isOpen_univ
  alpha_pos := Nat.one_pos
  q := fun _ x ↦ Real.exp (x 0)
  analytic := fun _ ↦ by
    let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hfun : (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) = Real.exp ∘ p0 := rfl
    rw [hfun]
    intro x _
    exact (analyticAt_rexp (x := p0 x)).comp (p0.analyticAt x)
  chainPoly := fun i _ ↦ MvPolynomial.X (Sum.inr (⟨0, by omega⟩ : Fin (i.1 + 1)))
  chainPoly_deg := fun _ _ ↦ by simp [MvPolynomial.totalDegree_X]
  pderiv_eq := fun i j x _ ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hfun : (fun w : Fin 1 → ℝ ↦ Real.exp (w 0)) = Real.exp ∘ p0 := rfl
    have hcomp := (Real.hasDerivAt_exp (x 0)).hasFDerivAt.comp x p0.hasFDerivAt
    rw [partialDeriv_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    simp [evalPrefixChain_apply, p0]

private lemma expOneChain_dependsOnFirst : expOneChain.DependsOnFirst 1 := by
  rw [PfaffianChain.dependsOnFirst_iff]
  intro i x y hxy
  have h0 := hxy 0 (by omega)
  simp [expOneChain, h0]

private lemma expSubOne_isPfaffian :
    IsPfaffianWithChain expOneChain 1 (fun x : Fin 1 → ℝ ↦ Real.exp (x 0) - 1) := by
  rw [isPfaffianWithChain_iff]
  refine ⟨MvPolynomial.X (Sum.inr 0) - MvPolynomial.C 1, ?_, fun x _ ↦ by
    simp [expOneChain, evalWithChain_apply]⟩
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X])

/-- Non-degenerate `s = 1` witness for Theorem 1.1: for the order-`1` Pfaffian chain
`q₀(x) = e^{x₀}` on `ℝ¹` and the system `F(x) = (e^{x₀} - 1)`, `0` is a regular solution, so
`1 ≤ Nat.card`, while Theorem 1.1 bounds `Nat.card (regularSolutions F 0)` by
`khovanskiiBound 1 1 1 (fun _ ↦ 1) = 2`. -/
theorem nonvacuity_theorem_khovanskii :
    ∃ (c : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 1 1)
      (F : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      c.DependsOnFirst 1 ∧
      (∀ i : Fin 1, IsPfaffianWithChain c 1 (fun x ↦ F x i)) ∧
      (regularSolutions F 0).Finite ∧
      1 ≤ Nat.card (regularSolutions F 0) ∧
      Nat.card (regularSolutions F 0) ≤ khovanskiiBound 1 1 1 (fun _ : Fin 1 ↦ 1) := by
  let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ Real.exp (x 0) - 1
  have hF : ∀ i : Fin 1, IsPfaffianWithChain expOneChain 1 (fun x ↦ F x i) :=
    fun _ ↦ expSubOne_isPfaffian
  obtain ⟨hfin, hcard⟩ :=
    theorem_khovanskii (le_rfl : 1 ≤ 1) expOneChain expOneChain_dependsOnFirst (fun _ ↦ 1) F hF
  have h0_mem : (0 : Fin 1 → ℝ) ∈ regularSolutions F 0 := by
    rw [mem_regularSolutions, isRegularSolution_iff]
    refine ⟨by ext i; simp [F], ?_⟩
    have hd_pi : HasFDerivAt F
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) 0 := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      have hexp : HasFDerivAt (fun w : Fin 1 → ℝ ↦ Real.exp (w 0) - 1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) 0 := by
        simpa using ((Real.hasDerivAt_exp (0 : ℝ)).comp_hasFDerivAt (0 : Fin 1 → ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt).sub_const 1
      simpa [F] using hexp
    have hpi_eq : (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) =
        ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
      ext v i
      fin_cases i
      simp
    rw [hd_pi.fderiv, hpi_eq]
    exact Function.surjective_id
  have h1_le : 1 ≤ Nat.card (regularSolutions F 0) := by
    have hne : Nonempty (regularSolutions F 0) := ⟨⟨0, h0_mem⟩⟩
    exact Nat.pos_of_ne_zero (Nat.card_pos_iff.mpr ⟨hne, hfin.to_subtype⟩).ne'
  exact ⟨expOneChain, F, expOneChain_dependsOnFirst, hF, hfin, h1_le, hcard⟩

/-- Non-degenerate `s = 1` witness for Theorem 1.2: for `n = 1, m = 1, α = 1, β = 1, s = 1, k = 1`
and `F 0 x = e^{x₀} - 1`, `𝒵(F) = {0}` has `1` connected component, satisfying all hypotheses of
Theorem 1.2 with `1 ≤ Nat.card (ConnectedComponents (zeroSet F)) ≤ connectedComponentsBound ...`. -/
theorem nonvacuity_theorem_pfaffian_connected_components :
    ∃ (c : PfaffianChain (Set.univ : Set (Fin 1 → ℝ)) 1 1)
      (F : Fin 1 → (Fin 1 → ℝ) → ℝ),
      c.DependsOnFirst 1 ∧
      (∀ r : Fin 1, IsPfaffianWithChain c 1 (F r)) ∧
      Finite (ConnectedComponents (zeroSet F)) ∧
      1 ≤ Nat.card (ConnectedComponents (zeroSet F)) ∧
      Nat.card (ConnectedComponents (zeroSet F)) ≤ connectedComponentsBound 1 1 1 1 1 := by
  let F : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ Real.exp (x 0) - 1
  have hF : ∀ r : Fin 1, IsPfaffianWithChain expOneChain 1 (F r) := fun _ ↦ expSubOne_isPfaffian
  obtain ⟨hfin, hcard⟩ :=
    theorem_pfaffian_connected_components le_rfl le_rfl le_rfl expOneChain
      expOneChain_dependsOnFirst F hF
  have h0_mem : (0 : Fin 1 → ℝ) ∈ zeroSet F := by
    rw [mem_zeroSet]
    intro r
    simp [F]
  have hne : Nonempty (ConnectedComponents (zeroSet F)) :=
    ⟨ConnectedComponents.mk ⟨0, h0_mem⟩⟩
  have h1_le : 1 ≤ Nat.card (ConnectedComponents (zeroSet F)) :=
    Nat.pos_of_ne_zero (Nat.card_pos_iff.mpr ⟨hne, hfin⟩).ne'
  exact ⟨expOneChain, F, expOneChain_dependsOnFirst, hF, hfin, h1_le, hcard⟩

end Papers.arxiv_2607_29267
