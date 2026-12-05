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
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2607_29267.Defs
public import Papers.arxiv_2607_29267.RolleDeterminant

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2607_29267.KhovanskiiRolle
import Papers.arxiv_2607_29267.RealBezout
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Khovanskii's Bézout-Type Theorem for Pfaffian Systems

This module formalizes Section 4 and Theorem 1.1 of `arXiv:2607.29267`:

* `khovanskiiBound` and `khovanskiiProperBound`: the refined Khovanskii Bézout-type bound of
  Theorem 1.1 and the sharper proper-lift bound (Equation 4.10).
* `claim_regular_solutions`: Claim 4.1, showing that `x` is a regular solution of `F(x) = y` if
  and only if `(x, qₛ(x))` is a regular solution of the lifted system `(G, g) = (y, 0)`.
* `khovanskii_proper_step`: Steps 1–4 of the induction under the assumption that the lifted map
  `G` is proper, establishing Equation 4.10.
* `claim_remove_properness`: Claim 4.2, removing the properness assumption by augmenting the
  system with a quadratic sphere equation involving `qₛ(x)²`.
* `theorem_khovanskii` and `theorem_khovanskii_dependsOnVars`: Theorem 1.1 for Pfaffian chains
  depending on the first `k` coordinates or on any subset `S` of at most `k` coordinates.

All results are proved under standard Lean axioms.
-/

public section

open Filter Function Metric MvPolynomial Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2607_29267

/-! ### Khovanskii Bound Formulas and Arithmetic Lemmas -/

/-- The refined Khovanskii Bézout-type bound of Theorem 1.1:
`2^(s(s-1)/2) * (∏ i, β i) * (∑ i, (β i - 1) + min k s * α + 1)^s`.
When `∀ i, 1 ≤ β i`, `∑ i, (β i - 1) = (∑ i, β i) - n`; when some `β i = 0`,
`∏ i, β i = 0`, so the bound is `0`. -/
def khovanskiiBound {n : ℕ} (α s k : ℕ) (β : Fin n → ℕ) : ℕ :=
  2 ^ (s * (s - 1) / 2) * (∏ i : Fin n, β i) *
    ((∑ i : Fin n, (β i - 1)) + min k s * α + 1) ^ s

theorem khovanskiiBound_def {n : ℕ} (α s k : ℕ) (β : Fin n → ℕ) :
    khovanskiiBound α s k β =
      2 ^ (s * (s - 1) / 2) * (∏ i : Fin n, β i) *
        ((∑ i : Fin n, (β i - 1)) + min k s * α + 1) ^ s := by
  rfl

/-- The sharper proper-lift bound (Equation 4.10):
`2^(s(s-1)/2) * (∏ i, β i) * (∑ i, (β i - 1) + min k s * α)^s`. -/
def khovanskiiProperBound {n : ℕ} (α s k : ℕ) (β : Fin n → ℕ) : ℕ :=
  2 ^ (s * (s - 1) / 2) * (∏ i : Fin n, β i) *
    ((∑ i : Fin n, (β i - 1)) + min k s * α) ^ s

theorem khovanskiiProperBound_def {n : ℕ} (α s k : ℕ) (β : Fin n → ℕ) :
    khovanskiiProperBound α s k β =
      2 ^ (s * (s - 1) / 2) * (∏ i : Fin n, β i) *
        ((∑ i : Fin n, (β i - 1)) + min k s * α) ^ s := by
  rfl

@[simp]
theorem khovanskiiBound_zero {n : ℕ} (α k : ℕ) (β : Fin n → ℕ) :
    khovanskiiBound α 0 k β = ∏ i : Fin n, β i := by
  simp [khovanskiiBound_def]

@[simp]
theorem khovanskiiProperBound_zero {n : ℕ} (α k : ℕ) (β : Fin n → ℕ) :
    khovanskiiProperBound α 0 k β = ∏ i : Fin n, β i := by
  simp [khovanskiiProperBound_def]

theorem khovanskiiBound_mono_k {n α s k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (β : Fin n → ℕ) :
    khovanskiiBound α s k₁ β ≤ khovanskiiBound α s k₂ β := by
  simp only [khovanskiiBound_def]
  gcongr

private lemma sum_sub_one_eq_sub_dim {n : ℕ} {β : Fin n → ℕ} (hβ : ∀ i : Fin n, 1 ≤ β i) :
    (∑ i : Fin n, (β i - 1)) = (∑ i : Fin n, β i) - n := by
  have hadd : (∑ i : Fin n, (β i - 1)) + n = ∑ i : Fin n, β i := by
    calc (∑ i : Fin n, (β i - 1)) + n
        = (∑ i : Fin n, (β i - 1)) + ∑ _i : Fin n, 1 := by simp
      _ = ∑ i : Fin n, (β i - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin n, β i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hβ i)
  omega

/-- When `∀ i, 1 ≤ β i`, `khovanskiiBound` matches the explicit subtraction formula
`2^(s(s-1)/2) * (∏ i, β i) * ((∑ i, β i) - n + min k s * α + 1)^s`. -/
theorem khovanskiiBound_eq_sub {n : ℕ} (α s k : ℕ) {β : Fin n → ℕ}
    (hβ : ∀ i : Fin n, 1 ≤ β i) :
    khovanskiiBound α s k β =
      2 ^ (s * (s - 1) / 2) * (∏ i : Fin n, β i) *
        ((∑ i : Fin n, β i) - n + min k s * α + 1) ^ s := by
  rw [khovanskiiBound_def, sum_sub_one_eq_sub_dim hβ]

/-- When `∀ i, 1 ≤ β i`, `khovanskiiProperBound` matches the explicit subtraction formula
`2^(s(s-1)/2) * (∏ i, β i) * ((∑ i, β i) - n + min k s * α)^s`. -/
theorem khovanskiiProperBound_eq_sub {n : ℕ} (α s k : ℕ) {β : Fin n → ℕ}
    (hβ : ∀ i : Fin n, 1 ≤ β i) :
    khovanskiiProperBound α s k β =
      2 ^ (s * (s - 1) / 2) * (∏ i : Fin n, β i) *
        ((∑ i : Fin n, β i) - n + min k s * α) ^ s := by
  rw [khovanskiiProperBound_def, sum_sub_one_eq_sub_dim hβ]

private lemma choose_two_step (s : ℕ) : s * (s - 1) / 2 + s = (s + 1) * s / 2 := by
  cases s with
  | zero => simp
  | succ m =>
    have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- Step 4 inductive arithmetic: plugging the Rolle determinant degree
`B = ∑ i, (β i - 1) + min k (s + 1) * α` into the order-`s` Khovanskii bound on `n + 1` equations
yields at most `khovanskiiProperBound α (s + 1) k β`. -/
private lemma khovanskiiBound_step_le_proper {n α s k : ℕ} (β : Fin n → ℕ) :
    khovanskiiBound α s k
      (Fin.snoc (α := fun _ ↦ ℕ) β ((∑ i : Fin n, (β i - 1)) + min k (s + 1) * α)) ≤
    khovanskiiProperBound α (s + 1) k β := by
  set B : ℕ := (∑ i : Fin n, (β i - 1)) + min k (s + 1) * α
  simp only [khovanskiiBound_def, khovanskiiProperBound_def, Fin.prod_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rcases Nat.eq_zero_or_pos B with hB | hB
  · simp [hB]
  · have hbase :
        (∑ i : Fin n, (β i - 1)) + (B - 1) + min k s * α + 1 ≤ 2 * B := by
      have hmin : min k s ≤ min k (s + 1) := min_le_min_left k (Nat.le_succ s)
      have hmul : min k s * α ≤ min k (s + 1) * α := Nat.mul_le_mul_right α hmin
      omega
    have hpow :
        ((∑ i : Fin n, (β i - 1)) + (B - 1) + min k s * α + 1) ^ s ≤ (2 * B) ^ s :=
      Nat.pow_le_pow_left hbase s
    calc 2 ^ (s * (s - 1) / 2) * ((∏ i : Fin n, β i) * B) *
            ((∑ i : Fin n, (β i - 1)) + (B - 1) + min k s * α + 1) ^ s
        ≤ 2 ^ (s * (s - 1) / 2) * ((∏ i : Fin n, β i) * B) * (2 * B) ^ s :=
          Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (s * (s - 1) / 2 + s) * (∏ i : Fin n, β i) * B ^ (s + 1) := by
          rw [mul_pow, pow_add, pow_succ]
          ring
      _ = 2 ^ ((s + 1) * (s + 1 - 1) / 2) * (∏ i : Fin n, β i) * B ^ (s + 1) := by
          rw [Nat.add_sub_cancel, choose_two_step]

/-- Claim 4.2 arithmetic: appending a quadratic equation (`β₀ = 2`) turns the proper-lift bound
into `2 * khovanskiiBound`. -/
private lemma khovanskiiProperBound_snoc_two {n α s k : ℕ} (β : Fin n → ℕ) :
    khovanskiiProperBound α s k (Fin.snoc (α := fun _ ↦ ℕ) β 2) =
      2 * khovanskiiBound α s k β := by
  simp only [khovanskiiProperBound_def, khovanskiiBound_def, Fin.prod_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have h1 : (∑ i : Fin n, (β i - 1)) + (2 - 1) + min k s * α =
      (∑ i : Fin n, (β i - 1)) + min k s * α + 1 := by omega
  rw [h1]
  ring

/-! ### General Helpers -/

/-- If every finite subset of `S` has cardinality at most `N`, then `S` is finite and
`Nat.card S ≤ N`. -/
private lemma finite_and_natCard_le_of_finset_card_le {α : Type*} {S : Set α} {N : ℕ}
    (h : ∀ T : Finset α, (T : Set α) ⊆ S → T.card ≤ N) :
    S.Finite ∧ Nat.card S ≤ N := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hTS, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have hle := h T hTS
    omega
  refine ⟨hfin, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hfin]
  exact h hfin.toFinset (by simp)

/-- Subtracting a constant preserves `IsPfaffianWithChain` without increasing degree. -/
private lemma IsPfaffianWithChain.sub_const {n α s β : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) (a : ℝ) :
    IsPfaffianWithChain c β (fun x ↦ g x - a) := by
  obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff c β g).mp hg
  rw [isPfaffianWithChain_iff]
  refine ⟨P - C a, ?_, fun x hx ↦ by simp [hPeq x hx]⟩
  exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [hPdeg])

/-- If `f : (Fin n → ℝ) → (Fin n → ℝ)` has a constant coordinate, it has no regular solutions. -/
private lemma regularSolutions_eq_empty_of_const_coord {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (i : Fin n) (a : ℝ) (hconst : ∀ x, F x i = a) :
    regularSolutions F y = ∅ := by
  ext x
  simp only [mem_regularSolutions, isRegularSolution_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hsurj
  obtain ⟨v, hv⟩ := hsurj (Pi.single i (1 : ℝ))
  have hdiff : DifferentiableAt ℝ F x := by
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at hv
    have h01 := congrFun hv i
    simp at h01
  have hcomp :
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (fderiv ℝ F x)) = fderiv ℝ (fun z ↦ F z i) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp
      x hdiff.hasFDerivAt).fderiv.symm
  have hzero : fderiv ℝ F x v i = 0 := by
    have h1 : fderiv ℝ F x v i =
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
          (fderiv ℝ F x)) v := rfl
    rw [h1, hcomp, show (fun z ↦ F z i) = fun _ ↦ a from funext hconst]
    simp
  have h1 := congrFun hv i
  simp [hzero] at h1

private lemma contDiff_evalWithChain {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s)
    (P : MvPolynomial (Fin n ⊕ Fin s) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalWithChain c.q P) :=
  contDiffOn_univ.mp ((analyticOnNhd_evalWithChain c P).contDiffOn uniqueDiffOn_univ)

private lemma contDiff_chain_fun {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) (i : Fin s) :
    ContDiff ℝ (⊤ : ℕ∞) (c.q i) :=
  contDiffOn_univ.mp ((c.analytic i).contDiffOn uniqueDiffOn_univ)

/-! ### Claim 4.1: Regular Solutions of the Lifted System -/

/-- **Claim 4.1** (`claim:regular-solutions`): a point `x ∈ ℝⁿ` is a regular solution of
`F(x) = y` if and only if `(x, qₛ(x)) ∈ ℝⁿ⁺¹` is a regular solution of the lifted system
`(G, g)(x, xₙ₊₁) = (y, 0)`. -/
theorem claim_regular_solutions {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ)
    (y x : Fin n → ℝ) :
    IsRegularSolution (fun w i ↦ evalWithChain c.q (Q i) w) y x ↔
      IsRegularSolution
        (fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ liftedFun c Q i z)
          (c.q (Fin.last s) (fun r ↦ z r.castSucc) - z (Fin.last n)))
        (Fin.snoc (α := fun _ ↦ ℝ) y 0)
        (Fin.snoc (α := fun _ ↦ ℝ) x (c.q (Fin.last s) x)) := by
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun w i ↦ evalWithChain c.q (Q i) w
  let G : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun z i ↦ liftedFun c Q i z
  let g : (Fin (n + 1) → ℝ) → ℝ :=
    fun z ↦ c.q (Fin.last s) (fun r ↦ z r.castSucc) - z (Fin.last n)
  let Gg : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (G z) (g z)
  let ι : (Fin n → ℝ) → (Fin (n + 1) → ℝ) :=
    fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) w (c.q (Fin.last s) w)
  let z₀ : Fin (n + 1) → ℝ := ι x
  let π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun r ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc
  let projLast : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have hz₀_π : π z₀ = x := by
    ext r
    simp [π, z₀, ι]
  have hGι : ∀ w : Fin n → ℝ, G (ι w) = F w := fun w ↦ by
    ext i
    have hlast : (ι w) (Fin.last n) = c.q (Fin.last s) (fun r ↦ (ι w) r.castSucc) := by
      simp [ι]
    simpa [G, F, ι] using liftedFun_eq_of_last_eq c Q i hlast
  have hgz₀ : g z₀ = 0 := by
    simp [g, z₀, ι]
  have hval : F x = y ↔ Gg z₀ = Fin.snoc (α := fun _ ↦ ℝ) y 0 := by
    constructor
    · intro hFx
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [Gg, hgz₀]
      · simp [Gg, z₀, hGι x, hFx]
    · intro hGg
      ext i
      have hi := congrFun hGg i.castSucc
      simpa [Gg, z₀, hGι x] using hi
  have hG_diff : DifferentiableAt ℝ G z₀ :=
    differentiableAt_pi.mpr fun i ↦
      ((liftedFun_isPfaffianWithChain c Q i le_rfl).contDiff_univ.differentiable (by simp)) z₀
  have hq_diff : DifferentiableAt ℝ (c.q (Fin.last s)) x := c.differentiableAt (Fin.last s) trivial
  have hg_fderiv : HasFDerivAt g ((fderiv ℝ (c.q (Fin.last s)) x).comp π - projLast) z₀ := by
    have hq' : HasFDerivAt (c.q (Fin.last s)) (fderiv ℝ (c.q (Fin.last s)) x) (π z₀) := by
      rw [hz₀_π]
      exact hq_diff.hasFDerivAt
    have h1 : HasFDerivAt (c.q (Fin.last s) ∘ π)
        ((fderiv ℝ (c.q (Fin.last s)) x).comp π) z₀ :=
      hq'.comp z₀ π.hasFDerivAt
    exact h1.sub projLast.hasFDerivAt
  have hGg_diff : DifferentiableAt ℝ Gg z₀ :=
    differentiableAt_pi.mpr fun j ↦
      Fin.lastCases (by simpa [Gg] using hg_fderiv.differentiableAt)
        (fun i ↦ by simpa [Gg] using (differentiableAt_pi.mp hG_diff) i) j
  have hGg_apply : ∀ v : Fin (n + 1) → ℝ,
      fderiv ℝ Gg z₀ v = Fin.snoc (α := fun _ ↦ ℝ) (fderiv ℝ G z₀ v) (fderiv ℝ g z₀ v) := by
    intro v
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
        (Fin.last n)).hasFDerivAt.comp z₀ hGg_diff.hasFDerivAt).fderiv
      have hfun : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
          (Fin.last n)) ∘ Gg) = g := funext fun w ↦ by simp [Gg]
      change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
        (Fin.last n)).comp (fderiv ℝ Gg z₀)) v = _
      rw [← hp, Fin.snoc_last, hfun]
    · have hp1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
        i.castSucc).hasFDerivAt.comp z₀ hGg_diff.hasFDerivAt).fderiv
      have hp2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        i).hasFDerivAt.comp z₀ hG_diff.hasFDerivAt).fderiv
      have hfun : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
          i.castSucc) ∘ Gg) =
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) ∘ G) :=
        funext fun w ↦ by simp [Gg]
      change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
        i.castSucc).comp (fderiv ℝ Gg z₀)) v = _
      rw [← hp1, Fin.snoc_castSucc, hfun]
      change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) ∘ G) z₀ v =
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
          (fderiv ℝ G z₀)) v
      rw [hp2]
  let Lι : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      Fin.lastCases (fderiv ℝ (c.q (Fin.last s)) x)
        (fun r ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r) j
  have hι_fderiv : HasFDerivAt ι Lι x := by
    refine hasFDerivAt_pi.mpr fun j ↦ Fin.lastCases ?_ (fun r ↦ ?_) j
    · simpa [ι, Lι] using hq_diff.hasFDerivAt
    · have hproj : HasFDerivAt (fun w : Fin n → ℝ ↦ w r)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r) x :=
        hasFDerivAt_apply r x
      simpa only [ι, Lι, Fin.snoc_castSucc, Fin.lastCases_castSucc,
        ContinuousLinearMap.pi_apply] using hproj
  have hF_fderiv : fderiv ℝ F x = (fderiv ℝ G z₀).comp Lι := by
    have hcomp : HasFDerivAt (G ∘ ι) ((fderiv ℝ G z₀).comp Lι) x :=
      hG_diff.hasFDerivAt.comp x hι_fderiv
    have hfun : G ∘ ι = F := funext hGι
    rw [hfun] at hcomp
    exact hcomp.fderiv
  have hπLι : ∀ u : Fin n → ℝ, π (Lι u) = u := fun u ↦ by
    ext r
    simp [π, Lι]
  have hg_zero_iff : ∀ v : Fin (n + 1) → ℝ, fderiv ℝ g z₀ v = 0 ↔ v = Lι (π v) := fun v ↦ by
    rw [hg_fderiv.fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, projLast,
      ContinuousLinearMap.proj_apply, sub_eq_zero]
    constructor
    · intro h
      ext j
      refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · simpa [Lι] using h.symm
      · simp [Lι, π]
    · intro h
      have hlast := congrFun h (Fin.last n)
      simpa [Lι] using hlast.symm
  change IsRegularSolution F y x ↔ IsRegularSolution Gg (Fin.snoc y 0) z₀
  rw [isRegularSolution_iff, isRegularSolution_iff, hval]
  refine and_congr_right fun _ ↦ ?_
  change Function.Surjective (fderiv ℝ F x).toLinearMap ↔
    Function.Surjective (fderiv ℝ Gg z₀).toLinearMap
  rw [← LinearMap.injective_iff_surjective, ← LinearMap.injective_iff_surjective,
    ← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot,
    Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro hF_ker v hv
    have hv' : fderiv ℝ Gg z₀ v = 0 := hv
    rw [hGg_apply] at hv'
    have hGv : fderiv ℝ G z₀ v = 0 := by
      ext i
      have hi := congrFun hv' i.castSucc
      simpa using hi
    have hgv : fderiv ℝ g z₀ v = 0 := by
      have hl := congrFun hv' (Fin.last n)
      simpa using hl
    have hv_eq : v = Lι (π v) := (hg_zero_iff v).mp hgv
    have hFπ : fderiv ℝ F x (π v) = 0 := by
      rw [hF_fderiv, ContinuousLinearMap.comp_apply, ← hv_eq, hGv]
    have hπ0 : π v = 0 := hF_ker (π v) hFπ
    rw [hv_eq, hπ0, map_zero]
  · intro hGg_ker u hu
    let v := Lι u
    have hgv : fderiv ℝ g z₀ v = 0 := (hg_zero_iff v).mpr (by rw [hπLι])
    have hGv : fderiv ℝ G z₀ v = 0 := by
      have hu' : fderiv ℝ F x u = 0 := hu
      rwa [hF_fderiv, ContinuousLinearMap.comp_apply] at hu'
    have hGgv : fderiv ℝ Gg z₀ v = 0 := by
      rw [hGg_apply, hGv, hgv]
      ext j
      refine Fin.lastCases (by simp) (fun i ↦ by simp) j
    have hv0 : v = 0 := hGg_ker v hGgv
    calc u = π v := (hπLι u).symm
      _ = π 0 := by rw [hv0]
      _ = 0 := map_zero π

/-! ### Inverse Function Theorem and Sard Helpers for Step 2 -/

/-- Given a finite set `T'` of regular zeros of a smooth map `Gg : ℝᵐ → ℝᵐ`, there exist pairwise
disjoint open neighborhoods `U z` of `z ∈ T'` and a common radius `ε > 0` such that every
`w ∈ Metric.ball 0 ε` has a preimage under `Gg` in each `U z`. -/
private lemma exists_disjoint_preimages_of_regular_zeros {m : ℕ}
    {Gg : (Fin m → ℝ) → (Fin m → ℝ)} (hGg : ContDiff ℝ (⊤ : ℕ∞) Gg)
    (T' : Finset (Fin m → ℝ)) (hT' : ∀ z ∈ T', IsRegularSolution Gg 0 z) :
    ∃ (ε : ℝ) (U : (Fin m → ℝ) → Set (Fin m → ℝ)),
      0 < ε ∧
      (∀ z ∈ T', ∀ z' ∈ T', z ≠ z' → Disjoint (U z) (U z')) ∧
      (∀ z ∈ T', ∀ w ∈ Metric.ball (0 : Fin m → ℝ) ε, ∃ u ∈ U z, Gg u = w) := by
  classical
  by_cases hne : T'.Nonempty
  · have hrad : ∀ z ∈ T', ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ T', z' ≠ z → 2 * r ≤ dist z z' := by
      intro z _
      by_cases herase : (T'.erase z).Nonempty
      · refine ⟨((T'.erase z).inf' herase fun z' ↦ dist z z') / 2, ?_, fun z' hz' hne' ↦ ?_⟩
        · apply half_pos
          rw [Finset.lt_inf'_iff]
          intro z' hz'
          exact dist_pos.mpr (Finset.ne_of_mem_erase hz').symm
        · have hle := Finset.inf'_le (fun w ↦ dist z w) (Finset.mem_erase.mpr ⟨hne', hz'⟩)
          linarith
      · refine ⟨1, zero_lt_one, fun z' hz' hne' ↦ ?_⟩
        exact absurd ⟨z', Finset.mem_erase.mpr ⟨hne', hz'⟩⟩ herase
    choose r hr_pos hr_sep using fun z : T' ↦ hrad z.1 z.2
    have hlocal : ∀ z : T', ∃ εz : ℝ, 0 < εz ∧
        ∀ w ∈ Metric.ball (0 : Fin m → ℝ) εz,
          ∃ u ∈ Metric.ball z.1 (r z), Gg u = w := by
      intro z
      obtain ⟨hGg_z, hsurj⟩ := (isRegularSolution_iff Gg 0 z.1).mp (hT' z.1 z.2)
      have hbij : Function.Bijective (fderiv ℝ Gg z.1).toLinearMap :=
        ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      let e : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
        (LinearEquiv.ofBijective (fderiv ℝ Gg z.1).toLinearMap hbij).toContinuousLinearEquiv
      have he_eq : (e : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) = fderiv ℝ Gg z.1 := by
        ext v i
        rfl
      have hstrict : HasStrictFDerivAt Gg (e : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) z.1 := by
        rw [he_eq]
        exact hGg.contDiffAt.hasStrictFDerivAt
          (hGg.differentiable (by simp) z.1).hasFDerivAt (by simp)
      let φ := hstrict.toOpenPartialHomeomorph Gg
      have hz_src : z.1 ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
      have hφz : φ z.1 = 0 := by
        simpa [φ, hstrict.toOpenPartialHomeomorph_coe] using hGg_z
      have h0_tgt : (0 : Fin m → ℝ) ∈ φ.target := hφz ▸ φ.map_source hz_src
      have hsymm0 : φ.symm 0 = z.1 := by
        rw [← hφz]
        exact φ.left_inv hz_src
      have hcont : ContinuousAt φ.symm 0 :=
        φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds h0_tgt)
      have hev1 : ∀ᶠ w in 𝓝 (0 : Fin m → ℝ), w ∈ φ.target := φ.open_target.mem_nhds h0_tgt
      have hev2 : ∀ᶠ w in 𝓝 (0 : Fin m → ℝ), φ.symm w ∈ Metric.ball z.1 (r z) :=
        hcont.eventually (hsymm0 ▸ Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr_pos z)))
      obtain ⟨εz, hεz_pos, hεz⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
      refine ⟨εz, hεz_pos, fun w hw ↦ ?_⟩
      obtain ⟨hw_tgt, hw_ball⟩ := hεz hw
      refine ⟨φ.symm w, hw_ball, ?_⟩
      have hsrc : φ.symm w ∈ φ.source := φ.map_target hw_tgt
      have hright : φ (φ.symm w) = w := φ.right_inv hw_tgt
      simpa [φ, hstrict.toOpenPartialHomeomorph_coe] using hright
    choose εz hεz_pos hεz_prop using hlocal
    have hattach_ne : T'.attach.Nonempty := by
      obtain ⟨z, hz⟩ := hne
      exact ⟨⟨z, hz⟩, Finset.mem_attach _ _⟩
    let ε : ℝ := T'.attach.inf' hattach_ne εz
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro z _
      exact hεz_pos z
    let U : (Fin m → ℝ) → Set (Fin m → ℝ) :=
      fun z ↦ if hz : z ∈ T' then Metric.ball z (r ⟨z, hz⟩) else ∅
    refine ⟨ε, U, hε_pos, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ hne12
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      simp only [U, hz₁, hz₂, ↓reduceDIte, Metric.mem_ball] at hu₁ hu₂
      have hsep1 := hr_sep ⟨z₁, hz₁⟩ z₂ hz₂ hne12.symm
      have hsep2 := hr_sep ⟨z₂, hz₂⟩ z₁ hz₁ hne12
      have htri : dist z₁ z₂ ≤ dist z₁ u + dist u z₂ := dist_triangle z₁ u z₂
      rw [dist_comm u z₁] at hu₁
      rw [dist_comm z₂ z₁] at hsep2
      linarith
    · intro z hz w hw
      have hle : ε ≤ εz ⟨z, hz⟩ := Finset.inf'_le εz (Finset.mem_attach _ ⟨z, hz⟩)
      have hw' : w ∈ Metric.ball (0 : Fin m → ℝ) (εz ⟨z, hz⟩) :=
        Metric.ball_subset_ball hle hw
      obtain ⟨u, hu_ball, hu_eq⟩ := hεz_prop ⟨z, hz⟩ w hw'
      exact ⟨u, by simpa [U, hz] using hu_ball, hu_eq⟩
  · refine ⟨1, fun _ ↦ ∅, zero_lt_one, ?_, ?_⟩
    · intro z hz
      exact absurd ⟨z, hz⟩ hne
    · intro z hz
      exact absurd ⟨z, hz⟩ hne

/-- By Sard's theorem, every open ball `Metric.ball 0 ε` in `ℝⁿ` contains a common regular value
of any two smooth maps `G : ℝⁿ⁺¹ → ℝⁿ` and `F : ℝⁿ → ℝⁿ`. -/
private lemma exists_common_regular_value_in_ball {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Metric.ball (0 : Fin n → ℝ) ε,
      (∀ z, G z = y → Function.Surjective (fderiv ℝ G z)) ∧
      (∀ x, F x = y → Function.Surjective (fderiv ℝ F x)) := by
  have hG_md : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) (∞ : ℕ∞ω) G := by
    rw [contMDiff_iff_contDiff]
    exact hG.of_le (by simp)
  have hF_md : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (∞ : ℕ∞ω) F := by
    rw [contMDiff_iff_contDiff]
    exact hF.of_le (by simp)
  have hG_null : TauCeti.IsNullSet 𝓘(ℝ, Fin n → ℝ)
      (G '' {z | ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) G z}) :=
    hG_md.isNullSet_image_criticalPoints (by simp)
  have hF_null : TauCeti.IsNullSet 𝓘(ℝ, Fin n → ℝ)
      (F '' {x | ¬ TauCeti.IsRegularPoint 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) F x}) :=
    hF_md.isNullSet_image_criticalPoints (by simp)
  obtain ⟨y, hy_ball, hy_not⟩ :=
    (hG_null.union hF_null).dense_compl.inter_open_nonempty
      (Metric.ball (0 : Fin n → ℝ) ε) Metric.isOpen_ball (Metric.nonempty_ball.mpr hε)
  refine ⟨y, hy_ball, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← TauCeti.isRegularPoint_iff_surjective_fderiv]
    by_contra hnot
    exact hy_not (Or.inl ⟨z, hnot, hz⟩)
  · rw [← TauCeti.isRegularPoint_iff_surjective_fderiv]
    by_contra hnot
    exact hy_not (Or.inr ⟨x, hnot, hx⟩)

/-! ### Steps 1–4: Proper-Lift Inductive Step (Equation 4.10) -/

/-- **Steps 1–4 (Equation 4.10)**: assuming Theorem 1.1 holds at chain order `s`, if the lifted
map `G(z) = (Qᵢ(x, q₁(x), …, qₛ(x), xₙ₊₁))ᵢ` of an order-`s + 1` Pfaffian system is proper, then
the regular zeros of `F(x) = 0` are finite and bounded in cardinality by the sharper bound
`khovanskiiProperBound α (s + 1) k β`. -/
theorem khovanskii_proper_step {n α s k : ℕ} (hk_le : k ≤ n)
    (ih : ∀ (n' k' : ℕ), k' ≤ n' →
      ∀ (c' : PfaffianChain (Set.univ : Set (Fin n' → ℝ)) α s),
        c'.DependsOnFirst k' →
        ∀ (β' : Fin n' → ℕ) (F' : (Fin n' → ℝ) → (Fin n' → ℝ)),
          (∀ i : Fin n', IsPfaffianWithChain c' (β' i) (fun x ↦ F' x i)) →
          (regularSolutions F' 0).Finite ∧
            Nat.card (regularSolutions F' 0) ≤ khovanskiiBound α s k' β')
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (hk : c.DependsOnFirst k)
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ)
    (β : Fin n → ℕ)
    (hQ : ∀ i : Fin n, (Q i).totalDegree ≤ β i)
    (hG_prop : IsProperMap (fun z i ↦ liftedFun c Q i z)) :
    let F : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ evalWithChain c.q (Q i) x
    (regularSolutions F 0).Finite ∧
      Nat.card (regularSolutions F 0) ≤ khovanskiiProperBound α (s + 1) k β := by
  classical
  intro F
  by_cases hzero : ∃ i : Fin n, β i = 0
  · obtain ⟨i, hi0⟩ := hzero
    have hdeg0 : (Q i).totalDegree = 0 := Nat.eq_zero_of_le_zero (hi0 ▸ hQ i)
    have hconst : ∀ x, F x i = (Q i).coeff 0 := fun x ↦ by
      change evalWithChain c.q (Q i) x = _
      conv_lhs => rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0]
      rw [evalWithChain_apply, eval_C]
    have hempty : regularSolutions F 0 = ∅ :=
      regularSolutions_eq_empty_of_const_coord i ((Q i).coeff 0) hconst
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  · refine finite_and_natCard_le_of_finset_card_le fun T hT ↦ ?_
    let G : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun z i ↦ liftedFun c Q i z
    let g : (Fin (n + 1) → ℝ) → ℝ :=
      fun z ↦ c.q (Fin.last s) (fun r ↦ z r.castSucc) - z (Fin.last n)
    let Gg : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (G z) (g z)
    let ι : (Fin n → ℝ) → (Fin (n + 1) → ℝ) :=
      fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) x (c.q (Fin.last s) x)
    have hι_inj : Function.Injective ι := fun x₁ x₂ hEq ↦ by
      ext r
      have hr := congrFun hEq r.castSucc
      simpa [ι] using hr
    let T' : Finset (Fin (n + 1) → ℝ) := T.image ι
    have hT'_card : T'.card = T.card := Finset.card_image_of_injective T hι_inj
    have hT'_reg : ∀ z ∈ T', IsRegularSolution Gg 0 z := by
      intro z hz
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hz
      have hreg :=
        (claim_regular_solutions c Q 0 x).mp ((mem_regularSolutions F 0 x).mp (hT hxT))
      have hsnoc0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin n → ℝ) (0 : ℝ) = 0 := by
        ext j
        refine Fin.lastCases (by simp) (fun i ↦ by simp) j
      simpa [Gg, G, g, ι, hsnoc0] using hreg
    have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
      contDiff_pi.mpr fun i ↦ (liftedFun_isPfaffianWithChain c Q i (hQ i)).contDiff_univ
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F :=
      contDiff_pi.mpr fun i ↦ contDiff_evalWithChain c (Q i)
    let π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun r ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      ((contDiff_chain_fun c (Fin.last s)).comp π.contDiff).sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).contDiff
    have hGg_smooth : ContDiff ℝ (⊤ : ℕ∞) Gg :=
      contDiff_pi.mpr fun j ↦
        Fin.lastCases (by simpa [Gg] using hg_smooth)
          (fun i ↦ by
            simpa only [Gg, G, Fin.snoc_castSucc] using
              (liftedFun_isPfaffianWithChain c Q i (hQ i)).contDiff_univ) j
    obtain ⟨ε, U, hε_pos, hU_disj, hU_pre⟩ :=
      exists_disjoint_preimages_of_regular_zeros hGg_smooth T' hT'_reg
    obtain ⟨y, hy_ball, hy_G, hy_F⟩ :=
      exists_common_regular_value_in_ball hG_smooth hF_smooth hε_pos
    have hy_snoc_ball :
        Fin.snoc (α := fun _ ↦ ℝ) y (0 : ℝ) ∈ Metric.ball (0 : Fin (n + 1) → ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε_pos]
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using hε_pos
      · rw [Fin.snoc_castSucc]
        have hy_norm : ‖y‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
        exact (norm_le_pi_norm y i).trans_lt hy_norm
    have hC : IsCompact {z | G z = y} := hG_prop.isCompact_preimage isCompact_singleton
    have hnd : AllRootsNondegenerateOn G y g := by
      rw [allRootsNondegenerateOn_iff]
      intro z hzG hgz
      have hlast : z (Fin.last n) = c.q (Fin.last s) (fun r ↦ z r.castSucc) := by
        have : c.q (Fin.last s) (fun r ↦ z r.castSucc) - z (Fin.last n) = 0 := hgz
        linarith
      let x : Fin n → ℝ := fun r ↦ z r.castSucc
      have hz_eq : z = ι x := by
        ext j
        refine Fin.lastCases (by simpa [ι, x] using hlast) (fun r ↦ by simp [ι, x]) j
      have hFx : F x = y := by
        ext i
        have hi := congrFun hzG i
        simpa [G, F, x] using (liftedFun_eq_of_last_eq c Q i hlast).symm.trans hi
      have hreg_x : IsRegularSolution F y x := (isRegularSolution_iff F y x).mpr ⟨hFx, hy_F x hFx⟩
      have hreg_z : IsRegularSolution Gg (Fin.snoc y 0) z := by
        rw [hz_eq]
        exact (claim_regular_solutions c Q y x).mp hreg_x
      have hdet_ne : rolleDet G g z ≠ 0 :=
        (rolleDet_ne_zero_iff_regular_snoc (hG_smooth.differentiable (by simp) z)
          (hg_smooth.differentiable (by simp) z)).mpr ((isRegularSolution_iff _ _ _).mp hreg_z).2
      exact (rolleDet_ne_zero_iff_nondegenerate_on_ker (hy_G z hzG)).mp hdet_ne
    let ψ : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ (rolleMatrix c hk Q z).det
    let B : ℕ := (∑ i : Fin n, (β i - 1)) + min k (s + 1) * α
    have hψ_pfaff : IsPfaffianWithChain c.initLift B ψ := lemma_rolle_det_degree c hk Q β hQ
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hψ_pfaff.contDiff_univ
    have hagree : ∀ z, g z = 0 → ψ z = rolleDet G g z := by
      intro z hgz
      have hlast : z (Fin.last n) = c.q (Fin.last s) (fun r ↦ z r.castSucc) := by
        have : c.q (Fin.last s) (fun r ↦ z r.castSucc) - z (Fin.last n) = 0 := hgz
        linarith
      dsimp only [ψ]
      rw [rolleDet_def]
      congr 1
      ext r col
      rw [rolleMatrix_apply, Matrix.of_apply]
      refine Fin.lastCases ?_ (fun i ↦ by simp only [G, Fin.lastCases_castSucc]) col
      have heta := congrFun (etaVec_eq_gradientVec_of_last_eq c hk hlast) r
      simpa [gradientVec_apply, g] using heta
    obtain ⟨δ, _, hδ_reg, hZ_fin, _, hcard_le⟩ :=
      khovanskii_rolle_corollary hG_smooth hy_G hC hg_smooth hnd hψ_smooth hagree
    have hT'_le_Z : T'.card ≤ Nat.card {z | G z = y ∧ g z = 0} := by
      choose u huU huGg using fun z : T' ↦ hU_pre z.1 z.2 (Fin.snoc y 0) hy_snoc_ball
      have hu_mem : ∀ z : T', u z ∈ {w | G w = y ∧ g w = 0} := fun z ↦ by
        have hEq := huGg z
        refine ⟨?_, ?_⟩
        · ext i
          simpa [Gg] using congrFun hEq i.castSucc
        · simpa [Gg] using congrFun hEq (Fin.last n)
      let fInj : T' → {w | G w = y ∧ g w = 0} := fun z ↦ ⟨u z, hu_mem z⟩
      have hfInj : Function.Injective fInj := by
        intro z₁ z₂ hEq
        by_contra hne
        have hne_val : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
        have huEq : u z₁ = u z₂ := congrArg Subtype.val hEq
        exact Set.disjoint_left.mp (hU_disj z₁.1 z₁.2 z₂.1 z₂.2 hne_val)
          (huU z₁) (huEq ▸ huU z₂)
      have _ : Finite {w | G w = y ∧ g w = 0} := hZ_fin.to_subtype
      simpa using Nat.card_le_card_of_injective fInj hfInj
    let F' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ G z i - y i) (ψ z - δ)
    let β' : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) β B
    have hF'_pfaff : ∀ j : Fin (n + 1), IsPfaffianWithChain c.initLift (β' j) (fun z ↦ F' z j) :=
      fun j ↦ Fin.lastCases
        (by simpa [F', β'] using hψ_pfaff.sub_const δ)
        (fun i ↦ by
          simpa [F', β', G] using (liftedFun_isPfaffianWithChain c Q i (hQ i)).sub_const (y i)) j
    have hsub_reg : {z | G z = y ∧ ψ z = δ} ⊆ regularSolutions F' 0 := by
      rintro z ⟨hzG, hzψ⟩
      rw [mem_regularSolutions, isRegularSolution_iff]
      refine ⟨?_, ?_⟩
      · ext j
        refine Fin.lastCases (by simp [F', hzψ]) (fun i ↦ by simp [F', hzG]) j
      · have hF'_eq : F' = fun w ↦
            Fin.snoc (α := fun _ ↦ ℝ) (G w) (ψ w) - Fin.snoc (α := fun _ ↦ ℝ) y δ := by
          ext w j
          refine Fin.lastCases (by simp [F']) (fun i ↦ by simp [F']) j
        have hsnoc_diff : DifferentiableAt ℝ (fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) (G w) (ψ w)) z :=
          differentiableAt_pi.mpr fun j ↦
            Fin.lastCases (by simpa using hψ_smooth.differentiable (by simp) z)
              (fun i ↦ by simpa using (differentiableAt_pi.mp
                (hG_smooth.differentiable (by simp) z)) i) j
        have hfderiv_eq : fderiv ℝ F' z =
            fderiv ℝ (fun w ↦ Fin.snoc (α := fun _ ↦ ℝ) (G w) (ψ w)) z := by
          rw [hF'_eq]
          exact (hsnoc_diff.hasFDerivAt.sub_const _).fderiv
        rw [hfderiv_eq, ← rolleDet_ne_zero_iff_regular_snoc
          (hG_smooth.differentiable (by simp) z) (hψ_smooth.differentiable (by simp) z),
          rolleDet_ne_zero_iff_nondegenerate_on_ker (hy_G z hzG)]
        exact hδ_reg z hzG hzψ
    obtain ⟨hF'_fin, hF'_card⟩ :=
      ih (n + 1) k (Nat.le_succ_of_le hk_le) c.initLift (c.initLift_dependsOnFirst hk) β' F'
        hF'_pfaff
    have hψ_le_F' : Nat.card {z | G z = y ∧ ψ z = δ} ≤ Nat.card (regularSolutions F' 0) := by
      have _ : Finite (regularSolutions F' 0) := hF'_fin.to_subtype
      exact Nat.card_le_card_of_injective (Set.inclusion hsub_reg)
        (Set.inclusion_injective hsub_reg)
    calc T.card = T'.card := hT'_card.symm
      _ ≤ Nat.card {z | G z = y ∧ g z = 0} := hT'_le_Z
      _ ≤ Nat.card {z | G z = y ∧ ψ z = δ} := hcard_le
      _ ≤ Nat.card (regularSolutions F' 0) := hψ_le_F'
      _ ≤ khovanskiiBound α s k β' := hF'_card
      _ ≤ khovanskiiProperBound α (s + 1) k β := khovanskiiBound_step_le_proper β

/-! ### Claim 4.2: Removing the Properness Assumption -/

/-- **Claim 4.2** (`claim:G-proper`): given the proper-lift bound at order `s + 1` in dimension
`n + 1`, the full Khovanskii bound `khovanskiiBound α (s + 1) k β` holds for any global Pfaffian
system of order `s + 1` in dimension `n` without assuming properness of the lifted map. -/
theorem claim_remove_properness {n α s k : ℕ}
    (hproper :
      ∀ (c' : PfaffianChain (Set.univ : Set (Fin (n + 1) → ℝ)) α (s + 1)),
        c'.DependsOnFirst k →
        ∀ (Q' : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin (s + 1)) ℝ)
          (β' : Fin (n + 1) → ℕ),
          (∀ i : Fin (n + 1), (Q' i).totalDegree ≤ β' i) →
          IsProperMap (fun z i ↦ liftedFun c' Q' i z) →
          let F' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
            fun w i ↦ evalWithChain c'.q (Q' i) w
          (regularSolutions F' 0).Finite ∧
            Nat.card (regularSolutions F' 0) ≤ khovanskiiProperBound α (s + 1) k β')
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (hk : c.DependsOnFirst k)
    (Q : Fin n → MvPolynomial (Fin n ⊕ Fin (s + 1)) ℝ)
    (β : Fin n → ℕ)
    (hQ : ∀ i : Fin n, (Q i).totalDegree ≤ β i) :
    let F : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ evalWithChain c.q (Q i) x
    (regularSolutions F 0).Finite ∧
      Nat.card (regularSolutions F 0) ≤ khovanskiiBound α (s + 1) k β := by
  classical
  intro F
  refine finite_and_natCard_le_of_finset_card_le fun T hT ↦ ?_
  by_cases hTne : T.Nonempty
  · let ρ : ℝ := 1 + T.sup' hTne fun x ↦ ‖x‖
    have hρ_pos : 0 < ρ := by
      have ⟨x₀, hx₀⟩ := hTne
      have h0 : 0 ≤ T.sup' hTne fun x ↦ ‖x‖ :=
        le_trans (norm_nonneg x₀) (Finset.le_sup' (fun x ↦ ‖x‖) hx₀)
      linarith
    have hT_lt_ρ : ∀ x ∈ T, ‖x‖ < ρ := fun x hx ↦ by
      have hle : ‖x‖ ≤ T.sup' hTne fun w ↦ ‖w‖ := Finset.le_sup' (fun w ↦ ‖w‖) hx
      linarith
    obtain ⟨Tρ, hTρ⟩ := (isCompact_closedBall (0 : Fin n → ℝ) ρ).exists_bound_of_continuousOn
      (contDiff_chain_fun c (Fin.last s)).continuous.continuousOn
    let R : ℝ := Real.sqrt ((n : ℝ) * ρ ^ 2 + Tρ ^ 2 + 2)
    have hRsq : R ^ 2 = (n : ℝ) * ρ ^ 2 + Tρ ^ 2 + 2 :=
      Real.sq_sqrt (by positivity)
    let Q₀ : MvPolynomial (Fin (n + 1) ⊕ Fin (s + 1)) ℝ :=
      (∑ r : Fin (n + 1), (X (Sum.inl r)) ^ 2) + (X (Sum.inr (Fin.last s))) ^ 2 - C (R ^ 2)
    have hQ₀_deg : Q₀.totalDegree ≤ 2 := by
      have hsum_deg : (∑ r : Fin (n + 1),
          (X (Sum.inl r) : MvPolynomial (Fin (n + 1) ⊕ Fin (s + 1)) ℝ) ^ 2).totalDegree ≤ 2 :=
        (totalDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦
          (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X]))
      have hlast_deg : ((X (Sum.inr (Fin.last s)) :
          MvPolynomial (Fin (n + 1) ⊕ Fin (s + 1)) ℝ) ^ 2).totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
      change ((∑ r : Fin (n + 1), (X (Sum.inl r)) ^ 2) + (X (Sum.inr (Fin.last s))) ^ 2 -
        C (R ^ 2)).totalDegree ≤ 2
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_add _ _).trans (max_le hsum_deg hlast_deg)
      · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
        exact Nat.zero_le 2
    let Q' : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Fin (s + 1)) ℝ :=
      Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (n + 1) ⊕ Fin (s + 1)) ℝ)
        (fun i ↦ rename (Sum.map Fin.castSucc id) (Q i)) Q₀
    let β' : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) β 2
    have hQ'_deg : ∀ i : Fin (n + 1), (Q' i).totalDegree ≤ β' i := fun i ↦
      Fin.lastCases (by simpa [Q', β'] using hQ₀_deg)
        (fun r ↦ by
          simpa [Q', β'] using (MvPolynomial.totalDegree_rename_le _ (Q r)).trans (hQ r)) i
    let F' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun w i ↦ evalWithChain c.liftDim.q (Q' i) w
    let G' : (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) :=
      fun z i ↦ liftedFun c.liftDim Q' i z
    have hG'_last : ∀ z : Fin (n + 2) → ℝ,
        G' z (Fin.last n) = (∑ j : Fin (n + 2), (z j) ^ 2) - R ^ 2 := by
      intro z
      simp only [G', liftedFun_apply, Q', Fin.snoc_last, Q₀, liftedPoly_def,
        map_sub, map_add, map_sum, map_pow, rename_X, rename_C,
        evalWithChain_apply, eval_C, eval_X, liftedVarMap_inl, liftedVarMap_inr_last,
        Sum.elim_inl]
      simp [Fin.sum_univ_castSucc]
    have hG'_cont : Continuous G' :=
      (contDiff_pi.mpr fun i ↦
        (liftedFun_isPfaffianWithChain c.liftDim Q' i (hQ'_deg i)).contDiff_univ).continuous
    have hG'_prop : IsProperMap G' := by
      rw [isProperMap_iff_isCompact_preimage]
      refine ⟨hG'_cont, fun K hK ↦ ?_⟩
      refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hG'_cont) ?_
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 2) → ℝ)]
      obtain ⟨M, hM⟩ :=
        (Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℝ)).mp hK.isBounded
      refine ⟨Real.sqrt (max (M + R ^ 2) 0), fun z hz ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      have hG'_norm : ‖G' z‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM hz
      have hnorm_le : G' z (Fin.last n) ≤ M :=
        le_trans (le_trans (le_abs_self _) (norm_le_pi_norm (G' z) (Fin.last n))) hG'_norm
      have hsum_le : ∑ l : Fin (n + 2), (z l) ^ 2 ≤ M + R ^ 2 := by
        rw [hG'_last z] at hnorm_le
        linarith
      have hsq_le : (z j) ^ 2 ≤ max (M + R ^ 2) 0 :=
        le_trans (Finset.single_le_sum (fun l _ ↦ sq_nonneg (z l)) (Finset.mem_univ j))
          (hsum_le.trans (le_max_left _ _))
      have habs := Real.sqrt_le_sqrt hsq_le
      simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using habs
    obtain ⟨hF'_fin, hF'_card⟩ :=
      hproper c.liftDim (c.liftDim_dependsOnFirst hk) Q' β' hQ'_deg hG'_prop
    have hF'_castSucc : ∀ (w : Fin (n + 1) → ℝ) (i : Fin n),
        F' w i.castSucc = F (fun r ↦ w r.castSucc) i := fun w i ↦ by
      simp only [F', Q', Fin.snoc_castSucc, evalWithChain_apply, MvPolynomial.eval_rename, F]
      congr 2
      funext v
      cases v with
      | inl r => rfl
      | inr l => simp [PfaffianChain.liftDim_q]
    have hF'_last : ∀ w : Fin (n + 1) → ℝ,
        F' w (Fin.last n) =
          (∑ r : Fin n, (w r.castSucc) ^ 2) + (w (Fin.last n)) ^ 2 +
            (c.q (Fin.last s) (fun r ↦ w r.castSucc)) ^ 2 - R ^ 2 := fun w ↦ by
      simp only [F', Q', Fin.snoc_last, Q₀, evalWithChain_apply, map_sub, map_add, map_sum,
        map_pow, eval_X, eval_C, Sum.elim_inl, Sum.elim_inr, PfaffianChain.liftDim_q]
      rw [Fin.sum_univ_castSucc]
    have hrad_pos : ∀ x ∈ T,
        0 < R ^ 2 - (∑ r : Fin n, (x r) ^ 2) - (c.q (Fin.last s) x) ^ 2 := by
      intro x hx
      have hxρ : ‖x‖ < ρ := hT_lt_ρ x hx
      have hx_ball : x ∈ Metric.closedBall (0 : Fin n → ℝ) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hxρ.le
      have hsum_le : ∑ r : Fin n, (x r) ^ 2 ≤ (n : ℝ) * ρ ^ 2 := by
        calc ∑ r : Fin n, (x r) ^ 2
            ≤ ∑ _r : Fin n, ρ ^ 2 := Finset.sum_le_sum fun r _ ↦ by
              have hr : |x r| ≤ ρ :=
                le_trans (norm_le_pi_norm x r) hxρ.le
              nlinarith [sq_abs (x r), abs_nonneg (x r), hρ_pos]
          _ = (n : ℝ) * ρ ^ 2 := by simp
      have hq_le : (c.q (Fin.last s) x) ^ 2 ≤ Tρ ^ 2 := by
        have h1 : |c.q (Fin.last s) x| ≤ Tρ := by
          simpa [Real.norm_eq_abs] using hTρ x hx_ball
        nlinarith [sq_abs (c.q (Fin.last s) x), abs_nonneg (c.q (Fin.last s) x)]
      linarith [hRsq]
    let tVal : (Fin n → ℝ) → ℝ := fun x ↦
      Real.sqrt (R ^ 2 - (∑ r : Fin n, (x r) ^ 2) - (c.q (Fin.last s) x) ^ 2)
    let liftPt : T × Bool → (Fin (n + 1) → ℝ) := fun p ↦
      Fin.snoc (α := fun _ ↦ ℝ) p.1.1 (if p.2 then tVal p.1.1 else -tVal p.1.1)
    have hlift_mem : ∀ p : T × Bool, liftPt p ∈ regularSolutions F' 0 := by
      rintro ⟨⟨x, hxT⟩, b⟩
      let t₀ : ℝ := if b then tVal x else -tVal x
      let w : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x t₀
      change w ∈ regularSolutions F' 0
      obtain ⟨hFx, hFsurj⟩ :=
        (isRegularSolution_iff F 0 x).mp ((mem_regularSolutions F 0 x).mp (hT hxT))
      have ht_pos : 0 < tVal x := Real.sqrt_pos.mpr (hrad_pos x hxT)
      have ht₀_ne : t₀ ≠ 0 := by
        cases b <;> simp [t₀, ht_pos.ne']
      have ht₀_sq : t₀ ^ 2 = R ^ 2 - (∑ r : Fin n, (x r) ^ 2) - (c.q (Fin.last s) x) ^ 2 := by
        cases b <;> simp [t₀, tVal, Real.sq_sqrt (hrad_pos x hxT).le]
      rw [mem_regularSolutions, isRegularSolution_iff]
      refine ⟨?_, ?_⟩
      · ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [hF'_last]
          have hcast : ∀ r : Fin n, w r.castSucc = x r := fun r ↦ by simp [w]
          have hlast : w (Fin.last n) = t₀ := by simp [w]
          simp_rw [hcast, hlast, ht₀_sq]
          change _ = (0 : ℝ)
          ring
        · rw [hF'_castSucc]
          have hcast : (fun r : Fin n ↦ w r.castSucc) = x := funext fun r ↦ by simp [w]
          rw [hcast, hFx]
          rfl
      · change Function.Surjective (fderiv ℝ F' w).toLinearMap
        rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot,
          Submodule.eq_bot_iff]
        intro v hv
        have hv' : fderiv ℝ F' w v = 0 := hv
        let π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
          ContinuousLinearMap.pi fun r ↦
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc
        let projLast : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
        have hπw : π w = x := funext fun r ↦ by simp [π, w]
        have hF_diff : DifferentiableAt ℝ F x :=
          differentiableAt_pi.mpr fun i ↦
            ((contDiff_evalWithChain c (Q i)).differentiable (by simp)) x
        have hF'_diff : DifferentiableAt ℝ F' w :=
          differentiableAt_pi.mpr fun j ↦
            ((contDiff_evalWithChain c.liftDim (Q' j)).differentiable (by simp)) w
        have hF_πv : fderiv ℝ F x (π v) = 0 := by
          ext i
          have hproj_comp :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
              i.castSucc).hasFDerivAt.comp w hF'_diff.hasFDerivAt).fderiv
          have hfun_eq : (fun z ↦ F' z i.castSucc) = (fun z ↦ F (π z) i) :=
            funext fun z ↦ hF'_castSucc z i
          have hF_i_diff : DifferentiableAt ℝ (fun z ↦ F z i) (π w) :=
            hπw ▸ (differentiableAt_pi.mp hF_diff) i
          have hcomp2 := (hF_i_diff.hasFDerivAt.comp w π.hasFDerivAt).fderiv
          have hproj_F :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              i).hasFDerivAt.comp x hF_diff.hasFDerivAt).fderiv
          have h0 : fderiv ℝ (fun z ↦ F' z i.castSucc) w v = 0 := by
            change fderiv ℝ
              (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i.castSucc) ∘ F')
              w v = 0
            rw [hproj_comp, ContinuousLinearMap.comp_apply, hv']
            simp
          rw [hfun_eq] at h0
          change fderiv ℝ ((fun z ↦ F z i) ∘ π) w v = 0 at h0
          rw [hcomp2, ContinuousLinearMap.comp_apply, hπw] at h0
          change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
            (fderiv ℝ F x)) (π v) = 0
          rw [← hproj_F]
          exact h0
        have hFinj : Function.Injective (fderiv ℝ F x).toLinearMap :=
          LinearMap.injective_iff_surjective.mpr hFsurj
        have hπv0 : π v = 0 := hFinj (by simpa using hF_πv)
        have hlast_zero : fderiv ℝ (fun z ↦ F' z (Fin.last n)) w v = 0 := by
          have hproj :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
              (Fin.last n)).hasFDerivAt.comp w hF'_diff.hasFDerivAt).fderiv
          change fderiv ℝ
            (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)) ∘ F')
            w v = 0
          rw [hproj, ContinuousLinearMap.comp_apply, hv']
          simp
        let h_base : (Fin n → ℝ) → ℝ :=
          fun u ↦ (∑ r : Fin n, (u r) ^ 2) + (c.q (Fin.last s) u) ^ 2 - R ^ 2
        have h_base_diff : DifferentiableAt ℝ h_base x := by
          refine ((DifferentiableAt.fun_sum fun r _ ↦ ?_).add ?_).sub (differentiableAt_const _)
          · simp_rw [sq]
            have hr :=
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).differentiableAt
                (x := x)
            exact hr.mul hr
          · simp_rw [sq]
            have hq := c.differentiableAt (Fin.last s) (x := x) trivial
            exact hq.mul hq
        have h_split : (fun z ↦ F' z (Fin.last n)) =
            fun z ↦ h_base (π z) + (projLast z) ^ 2 := by
          funext z
          rw [hF'_last]
          simp [h_base, π, projLast]
          ring
        have hd_base : HasFDerivAt (fun z ↦ h_base (π z))
            ((fderiv ℝ h_base x).comp π) w := by
          have h1 : DifferentiableAt ℝ h_base (π w) := hπw ▸ h_base_diff
          have h2 : HasFDerivAt (h_base ∘ π) ((fderiv ℝ h_base (π w)).comp π) w :=
            h1.hasFDerivAt.comp w π.hasFDerivAt
          rw [hπw] at h2
          exact h2
        have hd_last : HasFDerivAt (fun z ↦ (projLast z) ^ 2)
            (((2 : ℝ) * w (Fin.last n)) • projLast) w := by
          have hmul : HasFDerivAt (fun z ↦ projLast z * projLast z)
              (projLast w • projLast + projLast w • projLast) w :=
            projLast.hasFDerivAt.mul projLast.hasFDerivAt
          have hfn : (fun z ↦ projLast z * projLast z) = fun z ↦ (projLast z) ^ 2 :=
            funext fun z ↦ (sq (projLast z)).symm
          have hsmul : projLast w • projLast + projLast w • projLast =
              ((2 : ℝ) * w (Fin.last n)) • projLast := by
            ext u
            simp [projLast]
            ring
          rwa [hfn, hsmul] at hmul
        have hd_all := hd_base.fun_add hd_last
        rw [h_split, hd_all.fderiv] at hlast_zero
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          smul_apply, hπv0, map_zero, zero_add, smul_eq_mul, projLast,
          ContinuousLinearMap.proj_apply] at hlast_zero
        have hw_last : w (Fin.last n) = t₀ := by simp [w]
        rw [hw_last] at hlast_zero
        have hv_last : v (Fin.last n) = 0 := by
          have h2t : (2 : ℝ) * t₀ ≠ 0 := mul_ne_zero two_ne_zero ht₀_ne
          exact (mul_eq_zero.mp hlast_zero).resolve_left h2t
        ext j
        refine Fin.lastCases hv_last (fun r ↦ ?_) j
        have hr := congrFun hπv0 r
        simpa [π] using hr
    let φ : T × Bool → regularSolutions F' 0 := fun p ↦ ⟨liftPt p, hlift_mem p⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨x₁, hx₁⟩, b₁⟩ ⟨⟨x₂, hx₂⟩, b₂⟩ hEq
      have hval : liftPt (⟨x₁, hx₁⟩, b₁) = liftPt (⟨x₂, hx₂⟩, b₂) := congrArg Subtype.val hEq
      have hx_eq : x₁ = x₂ := by
        ext r
        have hr := congrFun hval r.castSucc
        simpa [liftPt] using hr
      subst hx_eq
      have hlast := congrFun hval (Fin.last n)
      simp only [liftPt, Fin.snoc_last] at hlast
      have ht_pos : 0 < tVal x₁ := Real.sqrt_pos.mpr (hrad_pos x₁ hx₁)
      have hb_eq : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · simp at hlast; linarith
        · simp at hlast; linarith
        · rfl
      subst hb_eq
      rfl
    have _ : Finite (regularSolutions F' 0) := hF'_fin.to_subtype
    have hcard_le : Nat.card (T × Bool) ≤ Nat.card (regularSolutions F' 0) :=
      Nat.card_le_card_of_injective φ hφ_inj
    have hcard_prod : Nat.card (T × Bool) = 2 * T.card := by
      rw [Nat.card_prod]
      simp [mul_comm]
    have h2 : 2 * T.card ≤ 2 * khovanskiiBound α (s + 1) k β := by
      calc 2 * T.card = Nat.card (T × Bool) := hcard_prod.symm
        _ ≤ Nat.card (regularSolutions F' 0) := hcard_le
        _ ≤ khovanskiiProperBound α (s + 1) k β' := hF'_card
        _ = 2 * khovanskiiBound α (s + 1) k β := khovanskiiProperBound_snoc_two β
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hTne]

/-! ### Theorem 1.1: Khovanskii's Bézout-Type Theorem -/

/-- Base case `s = 0` of Theorem 1.1, reduced to `real_bezout_inequality`. -/
private lemma theorem_khovanskii_zero {n α k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α 0)
    (β : Fin n → ℕ)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ∀ i : Fin n, IsPfaffianWithChain c (β i) (fun x ↦ F x i)) :
    (regularSolutions F 0).Finite ∧
      Nat.card (regularSolutions F 0) ≤ khovanskiiBound α 0 k β := by
  classical
  choose P hPdeg hPeq using fun i ↦ (isPfaffianWithChain_iff c (β i) (fun x ↦ F x i)).mp (hF i)
  let P₀ : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ rename (Sum.elim id Fin.elim0) (P i)
  have hP₀_deg : ∀ i : Fin n, (P₀ i).totalDegree ≤ β i := fun i ↦
    (MvPolynomial.totalDegree_rename_le _ (P i)).trans (hPdeg i)
  have hF_eq : F = fun x i ↦ MvPolynomial.eval x (P₀ i) := by
    funext x i
    rw [hPeq i x trivial, evalWithChain_apply]
    simp only [P₀, MvPolynomial.eval_rename]
    congr 2
    funext v
    cases v with
    | inl r => rfl
    | inr j => exact j.elim0
  rw [hF_eq, khovanskiiBound_zero]
  exact real_bezout_inequality P₀ β hP₀_deg

/-- **Theorem 1.1** (`thm:khovanskii`, Khovanskii's Bézout-type Theorem):
Let `f₁, …, fₙ : ℝⁿ → ℝ` be Pfaffian functions with a common global chain `c = (q₁, …, qₛ)` of
chain-degree `α` and order `s`, component-wise degrees `β₁, …, βₙ`, such that every function in
the chain depends only on the first `k ≤ n` variables `x₁, …, xₖ`. Then the set of regular
(non-degenerate) real solutions of `f₁(x) = … = fₙ(x) = 0` is finite and has cardinality at most
`2^(s(s-1)/2) * (∏ i, β i) * (∑ i, (β i - 1) + min k s * α + 1)^s`. -/
theorem theorem_khovanskii {n α s k : ℕ} (hk_le : k ≤ n)
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s)
    (hk : c.DependsOnFirst k)
    (β : Fin n → ℕ)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ∀ i : Fin n, IsPfaffianWithChain c (β i) (fun x ↦ F x i)) :
    (regularSolutions F 0).Finite ∧
      Nat.card (regularSolutions F 0) ≤ khovanskiiBound α s k β := by
  induction s generalizing n k with
  | zero =>
    exact theorem_khovanskii_zero c β F hF
  | succ s ih =>
    choose Q hQdeg hQeq using fun i ↦ (isPfaffianWithChain_iff c (β i) (fun x ↦ F x i)).mp (hF i)
    have hF_eq : F = fun x i ↦ evalWithChain c.q (Q i) x :=
      funext fun x ↦ funext fun i ↦ hQeq i x trivial
    rw [hF_eq]
    refine claim_remove_properness
      (fun c' hk' Q' β' hQ' hG' ↦
        khovanskii_proper_step (Nat.le_succ_of_le hk_le)
          (fun n' k' hk'_le c'' hk'' β'' F'' hF'' ↦ ih hk'_le c'' hk'' β'' F'' hF'')
          c' hk' Q' β' hQ' hG')
      c hk Q β hQdeg

/-- Coordinate-permutation corollary of Theorem 1.1: if the global Pfaffian chain `c` depends only
on a subset `S ⊆ Fin n` of at most `k` variables (`S.card ≤ k`), then the set of regular solutions
of `F(x) = 0` is finite and has cardinality at most `khovanskiiBound α s k β`. -/
theorem theorem_khovanskii_dependsOnVars {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s)
    (S : Finset (Fin n)) (hS : S.card ≤ k) (hdep : c.DependsOnVars S)
    (β : Fin n → ℕ)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ∀ i : Fin n, IsPfaffianWithChain c (β i) (fun x ↦ F x i)) :
    (regularSolutions F 0).Finite ∧
      Nat.card (regularSolutions F 0) ≤ khovanskiiBound α s k β := by
  classical
  let m : ℕ := S.card
  have hm_le : m ≤ n := by
    simpa [m] using Finset.card_le_univ S
  have hcard_S : Fintype.card {j : Fin n // j ∈ S} = m := Fintype.card_coe S
  have hcard_Sc : Fintype.card {j : Fin n // j ∉ S} = n - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_S]
  let eS : {j : Fin n // j ∈ S} ≃ Fin m := Fintype.equivFinOfCardEq hcard_S
  let eSc : {j : Fin n // j ∉ S} ≃ Fin (n - m) := Fintype.equivFinOfCardEq hcard_Sc
  let e : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr eS eSc).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm_le))))
  have he_S : ∀ r ∈ S, (e r).1 < m := by
    intro r hr
    have hsymm : (Equiv.sumCompl (· ∈ S)).symm r = Sum.inl ⟨r, hr⟩ := by
      apply (Equiv.sumCompl (· ∈ S)).injective
      simp
    simp only [e, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    exact (eS ⟨r, hr⟩).2
  have hdep' : (c.permuteCoords e).DependsOnFirst m := by
    rw [PfaffianChain.dependsOnFirst_iff]
    rw [PfaffianChain.dependsOnVars_iff] at hdep
    intro i x y hxy
    simp only [PfaffianChain.permuteCoords_q]
    exact hdep i (x ∘ e) (y ∘ e) fun r hr ↦ hxy (e r) (he_S r hr)
  let F' : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ F (x ∘ e)
  have hF' : ∀ i : Fin n, IsPfaffianWithChain (c.permuteCoords e) (β i) (fun x ↦ F' x i) := by
    intro i
    obtain ⟨P, hPdeg, hPeq⟩ := (isPfaffianWithChain_iff c (β i) (fun x ↦ F x i)).mp (hF i)
    rw [isPfaffianWithChain_iff]
    refine ⟨rename (Sum.map e id) P, (MvPolynomial.totalDegree_rename_le _ P).trans hPdeg,
      fun x _ ↦ ?_⟩
    simp only [F', hPeq (x ∘ e) trivial, evalWithChain_apply, MvPolynomial.eval_rename]
    congr 2
    funext v
    cases v with
    | inl r => rfl
    | inr l => simp [PfaffianChain.permuteCoords_q]
  obtain ⟨hF'_fin, hF'_card⟩ :=
    theorem_khovanskii hm_le (c.permuteCoords e) hdep' β F' hF'
  let L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv
  have hL_apply : ∀ x : Fin n → ℝ, L x = x ∘ e := fun _ ↦ rfl
  have hF_diff : ∀ x : Fin n → ℝ, DifferentiableAt ℝ F x := fun x ↦
    differentiableAt_pi.mpr fun i ↦ ((hF i).contDiff_univ.differentiable (by simp)) x
  have hF'_fderiv : ∀ x : Fin n → ℝ,
      fderiv ℝ F' x = (fderiv ℝ F (L x)).comp L.toContinuousLinearMap := fun x ↦ by
    have hcomp : HasFDerivAt (F ∘ L) ((fderiv ℝ F (L x)).comp L.toContinuousLinearMap) x :=
      (hF_diff (L x)).hasFDerivAt.comp x L.hasFDerivAt
    exact hcomp.fderiv
  have himg : L '' regularSolutions F' 0 = regularSolutions F 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_regularSolutions, isRegularSolution_iff] at hx ⊢
      refine ⟨hx.1, ?_⟩
      intro w
      obtain ⟨v, hv⟩ := hx.2 w
      refine ⟨L v, ?_⟩
      rw [hF'_fderiv x, ContinuousLinearMap.comp_apply] at hv
      exact hv
    · intro hy
      refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
      rw [mem_regularSolutions, isRegularSolution_iff] at hy ⊢
      have hL_symm : L.symm y ∘ e = y := L.apply_symm_apply y
      refine ⟨by simpa [F', hL_symm] using hy.1, ?_⟩
      intro w
      obtain ⟨v, hv⟩ := hy.2 w
      refine ⟨L.symm v, ?_⟩
      rw [hF'_fderiv (L.symm y), ContinuousLinearMap.comp_apply, L.apply_symm_apply]
      simpa using hv
  have hF_fin : (regularSolutions F 0).Finite := by
    rw [← himg]
    exact hF'_fin.image L
  have hF_card : Nat.card (regularSolutions F 0) ≤ Nat.card (regularSolutions F' 0) := by
    let ψ : regularSolutions F 0 → regularSolutions F' 0 := fun y ↦
      ⟨L.symm y.1, by
        have hy : y.1 ∈ L '' regularSolutions F' 0 := himg.symm ▸ y.2
        obtain ⟨x, hx, hLx⟩ := hy
        simpa [← hLx] using hx⟩
    have hψ_inj : Function.Injective ψ := fun y₁ y₂ hEq ↦
      Subtype.ext (L.symm.injective (congrArg Subtype.val hEq))
    have _ : Finite (regularSolutions F' 0) := hF'_fin.to_subtype
    exact Nat.card_le_card_of_injective ψ hψ_inj
  exact ⟨hF_fin, (hF_card.trans hF'_card).trans (khovanskiiBound_mono_k hS β)⟩

end Papers.arxiv_2607_29267
