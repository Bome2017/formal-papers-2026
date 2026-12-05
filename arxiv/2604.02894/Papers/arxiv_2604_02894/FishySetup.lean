module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Fishy Functions, Prototype Configurations, and Grid Covering Lemmas

This module formalizes the foundational setup for classifying fishy functions on $\mathbb{F}_5^2$
under standard Lean axioms, following Reiher and Zotova, *Large sum-free sets in finite vector
spaces II* (`arXiv:2604.02894`).

## Main declarations

- `IsFishy`, `isFishy_iff`, `IsFishy.nonneg`, `IsFishy.sum_univ_ge`, `IsFishy.le_five`,
  `IsFishy.not_sum_eq_half_odd`, `IsFishy.add_ceil_le`, `IsFishy.sub_ceil_le`,
  `IsFishy.add_le_of_pos`, `IsFishy.sub_le_of_pos`, `IsFishy.comp_linearEquiv`,
  `IsFishy.comp_neg`: fishy functions on $\mathbb{F}_5^2$ and their basic invariance and
  three-term arithmetic progression inequalities.
- `FishyType`, `fAlpha`, `fBeta`, `fGamma`, `fTau`, `fAlpha_isFishy`, `fBeta_isFishy`,
  `fGamma_isFishy`, `fTau_isFishy`: the three prototype fishy functions and verification of their
  defining properties.
- `CoveredByThreeParallelLines`, `coveredByThreeParallelLines_def`,
  `coveredByThreeParallelLines_iff_exists_linearMap`, `CoveredByThreeParallelLines.mono`,
  `CoveredByThreeParallelLines.linearEquiv`, `CoveredByThreeParallelLines.vadd`,
  `not_coveredByThreeParallelLines_fAlpha`, `not_coveredByThreeParallelLines_fBeta`,
  `not_coveredByThreeParallelLines_fGamma`: covering subsets of $\mathbb{F}_5^2$ by three
  parallel lines, linear-functional characterization, and non-covering of the prototype supports.
- `lem_Spiel`: grid-covering lemma showing that any $9$-element subset $I \subseteq \mathbb{F}_5^2$
  whose difference set omits two linearly independent vectors is covered by three parallel lines.
- `lem_pedantic`: line-of-four bound showing that if $f$ is fishy and $f(P), f(2P) > 0$, then
  $f(-2P) + f(-P) + f(P) + f(2P) \le 8$, with equality forcing all four values to equal $2$.

## Source correspondence

- `VL-configurations.tex`:
  - `\label{dfn:fish}`: `IsFishy`
  - `\label{fig:prop-fishy}`: `FishyType`, `fAlpha`, `fBeta`, `fGamma`, `fTau`
  - `\label{lem:Spiel}`: `lem_Spiel`
  - `\label{lem:pedantic}`: `lem_pedantic`
-/

@[expose] public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

/-! ### Fishy Functions -/

/-- A function $f \colon \mathbb{F}_5^2 \to \mathbb{R}$ is fishy if it is nonnegative, has total
sum at least $28$ and maximum value at most $5$, has no subset sum equal to half an odd integer,
and satisfies $f(P) + f(Q) + \lceil f(P + \varepsilon Q) \rceil \le 6$ whenever $\varepsilon \in
\{-1, 1\}$ and $f(P), f(Q), f(P + \varepsilon Q) > 0$. -/
def IsFishy (f : (Fin 2 → ZMod 5) → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧
  (28 ≤ ∑ P : Fin 2 → ZMod 5, f P) ∧
  (∀ P, f P ≤ 5) ∧
  (¬ ∃ X : Finset (Fin 2 → ZMod 5), ∃ k : ℤ, Odd k ∧ ∑ P ∈ X, f P = (k : ℝ) / 2) ∧
  (∀ P Q : Fin 2 → ZMod 5, ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    0 < f P → 0 < f Q → 0 < f (P + ε • Q) →
    f P + f Q + (Int.ceil (f (P + ε • Q)) : ℝ) ≤ 6)

/-- Unfolding equivalence for `IsFishy`. -/
theorem isFishy_iff (f : (Fin 2 → ZMod 5) → ℝ) :
    IsFishy f ↔
      (∀ P, 0 ≤ f P) ∧
      (28 ≤ ∑ P : Fin 2 → ZMod 5, f P) ∧
      (∀ P, f P ≤ 5) ∧
      (¬ ∃ X : Finset (Fin 2 → ZMod 5), ∃ k : ℤ, Odd k ∧ ∑ P ∈ X, f P = (k : ℝ) / 2) ∧
      (∀ P Q : Fin 2 → ZMod 5, ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
        0 < f P → 0 < f Q → 0 < f (P + ε • Q) →
        f P + f Q + (Int.ceil (f (P + ε • Q)) : ℝ) ≤ 6) :=
  Iff.rfl

/-- Every value of a fishy function is nonnegative. -/
theorem IsFishy.nonneg {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f) (P : Fin 2 → ZMod 5) :
    0 ≤ f P :=
  hf.1 P

/-- The total sum of a fishy function over $\mathbb{F}_5^2$ is at least $28$. -/
theorem IsFishy.sum_univ_ge {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f) :
    28 ≤ ∑ P : Fin 2 → ZMod 5, f P :=
  hf.2.1

/-- Every value of a fishy function is at most $5$. -/
theorem IsFishy.le_five {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f) (P : Fin 2 → ZMod 5) :
    f P ≤ 5 :=
  hf.2.2.1 P

/-- No subset sum of a fishy function equals half of an odd integer. -/
theorem IsFishy.not_sum_eq_half_odd {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f) :
    ¬ ∃ X : Finset (Fin 2 → ZMod 5), ∃ k : ℤ, Odd k ∧ ∑ P ∈ X, f P = (k : ℝ) / 2 :=
  hf.2.2.2.1

/-- Additive ceiling inequality $f(P) + f(Q) + \lceil f(P + Q) \rceil \le 6$ on the support of a
fishy function. -/
theorem IsFishy.add_ceil_le {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (hPQ : 0 < f (P + Q)) :
    f P + f Q + (Int.ceil (f (P + Q)) : ℝ) ≤ 6 := by
  have h := hf.2.2.2.2 P Q 1 (Or.inl rfl) hP hQ (by simpa using hPQ)
  simpa using h

/-- Subtractive ceiling inequality $f(P) + f(Q) + \lceil f(P - Q) \rceil \le 6$ on the support of
a fishy function. -/
theorem IsFishy.sub_ceil_le {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (hPQ : 0 < f (P - Q)) :
    f P + f Q + (Int.ceil (f (P - Q)) : ℝ) ≤ 6 := by
  have h := hf.2.2.2.2 P Q (-1) (Or.inr rfl) hP hQ (by
    rw [neg_one_smul, ← sub_eq_add_neg]
    exact hPQ)
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

/-- Additive inequality $f(P) + f(Q) + f(P + Q) \le 6$ on the support of a fishy function. -/
theorem IsFishy.add_le_of_pos {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (hPQ : 0 < f (P + Q)) :
    f P + f Q + f (P + Q) ≤ 6 := by
  have hceil := hf.add_ceil_le hP hQ hPQ
  have hle : f (P + Q) ≤ (Int.ceil (f (P + Q)) : ℝ) := Int.le_ceil (f (P + Q))
  linarith

/-- Subtractive inequality $f(P) + f(Q) + f(P - Q) \le 6$ on the support of a fishy function. -/
theorem IsFishy.sub_le_of_pos {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (hPQ : 0 < f (P - Q)) :
    f P + f Q + f (P - Q) ≤ 6 := by
  have hceil := hf.sub_ceil_le hP hQ hPQ
  have hle : f (P - Q) ≤ (Int.ceil (f (P - Q)) : ℝ) := Int.le_ceil (f (P - Q))
  linarith

/-- Precomposing a fishy function with a linear automorphism of $\mathbb{F}_5^2$ yields a fishy
function. -/
theorem IsFishy.comp_linearEquiv {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    IsFishy (f ∘ e) := by
  refine ⟨fun P ↦ hf.nonneg (e P), ?_, fun P ↦ hf.le_five (e P), ?_, ?_⟩
  · have hsum : ∑ P : Fin 2 → ZMod 5, (f ∘ e) P = ∑ P : Fin 2 → ZMod 5, f P :=
      Fintype.sum_equiv e.toEquiv (fun P ↦ f (e P)) f (fun _ ↦ rfl)
    rw [hsum]
    exact hf.sum_univ_ge
  · rintro ⟨X, k, hk, hsum⟩
    apply hf.not_sum_eq_half_odd
    refine ⟨X.map e.toEmbedding, k, hk, ?_⟩
    rw [Finset.sum_map]
    exact hsum
  · intro P Q ε hε hP hQ hPQ
    have hmap : e (P + ε • Q) = e P + ε • e Q := by
      rw [map_add, map_zsmul]
    change f (e P) + f (e Q) + (Int.ceil (f (e (P + ε • Q))) : ℝ) ≤ 6
    rw [hmap]
    exact hf.2.2.2.2 (e P) (e Q) ε hε hP hQ (by rw [← hmap]; exact hPQ)

/-- Precomposing a fishy function with negation $P \mapsto -P$ yields a fishy function. -/
theorem IsFishy.comp_neg {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f) :
    IsFishy (fun P ↦ f (-P)) :=
  hf.comp_linearEquiv
    { toFun := fun P ↦ -P
      invFun := fun P ↦ -P
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun a P ↦ by simp }

/-! ### Prototype Fishy Functions -/

/-- The three prototype families of fishy functions on $\mathbb{F}_5^2$. -/
inductive FishyType : Type
  | alpha
  | beta
  | gamma
  deriving DecidableEq, Repr

/-- First prototype fishy function $f_\alpha$ on $\mathbb{F}_5^2$, taking value $5$ at
$(\pm 1, 0), (0, \pm 1)$, value $2$ at $(-1, 2), (2, 1), (1, -2), (-2, -1)$, and $0$ elsewhere. -/
def fAlpha (P : Fin 2 → ZMod 5) : ℝ :=
  if P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] then 5
  else if P = ![-1, 2] ∨ P = ![2, 1] ∨ P = ![1, -2] ∨ P = ![-2, -1] then 2
  else 0

/-- Second prototype fishy function $f_\beta$ on $\mathbb{F}_5^2$, taking value $4$ at
$(\pm 1, 0)$, value $1$ where the second coordinate is nonzero, and $0$ elsewhere. -/
def fBeta (P : Fin 2 → ZMod 5) : ℝ :=
  if P = ![-1, 0] ∨ P = ![1, 0] then 4
  else if P 1 ≠ 0 then 1
  else 0

/-- Third prototype fishy function $f_\gamma$ on $\mathbb{F}_5^2$, taking value $4$ at
$(\pm 1, 0), (0, \pm 1)$, value $1$ on $(\{\pm 2, \pm 1\} \times \{\pm 2\}) \cup
(\{\pm 2\} \times \{\pm 1\})$, and $0$ elsewhere. -/
def fGamma (P : Fin 2 → ZMod 5) : ℝ :=
  if P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] then 4
  else if (P 0 ∈ ({-2, -1, 1, 2} : Finset (ZMod 5)) ∧
      P 1 ∈ ({-2, 2} : Finset (ZMod 5))) ∨
      (P 0 ∈ ({-2, 2} : Finset (ZMod 5)) ∧ P 1 ∈ ({-1, 1} : Finset (ZMod 5))) then 1
  else 0

/-- Prototype fishy function indexed by `FishyType`. -/
def fTau : FishyType → (Fin 2 → ZMod 5) → ℝ
  | .alpha => fAlpha
  | .beta => fBeta
  | .gamma => fGamma

private def wAlpha (P : Fin 2 → ZMod 5) : ℕ :=
  if P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] then 5
  else if P = ![-1, 2] ∨ P = ![2, 1] ∨ P = ![1, -2] ∨ P = ![-2, -1] then 2
  else 0

private def wBeta (P : Fin 2 → ZMod 5) : ℕ :=
  if P = ![-1, 0] ∨ P = ![1, 0] then 4
  else if P 1 ≠ 0 then 1
  else 0

private def wGamma (P : Fin 2 → ZMod 5) : ℕ :=
  if P = ![1, 0] ∨ P = ![-1, 0] ∨ P = ![0, 1] ∨ P = ![0, -1] then 4
  else if (P 0 ∈ ({-2, -1, 1, 2} : Finset (ZMod 5)) ∧
      P 1 ∈ ({-2, 2} : Finset (ZMod 5))) ∨
      (P 0 ∈ ({-2, 2} : Finset (ZMod 5)) ∧ P 1 ∈ ({-1, 1} : Finset (ZMod 5))) then 1
  else 0

private lemma fAlpha_eq_nat (P : Fin 2 → ZMod 5) : fAlpha P = (wAlpha P : ℝ) := by
  unfold fAlpha wAlpha
  split_ifs <;> norm_num

private lemma fBeta_eq_nat (P : Fin 2 → ZMod 5) : fBeta P = (wBeta P : ℝ) := by
  unfold fBeta wBeta
  split_ifs <;> norm_num

private lemma fGamma_eq_nat (P : Fin 2 → ZMod 5) : fGamma P = (wGamma P : ℝ) := by
  unfold fGamma wGamma
  split_ifs <;> norm_num

private lemma isFishy_of_natWeight {f : (Fin 2 → ZMod 5) → ℝ} (w : (Fin 2 → ZMod 5) → ℕ)
    (hf : ∀ P, f P = (w P : ℝ))
    (hsum : 28 ≤ ∑ P : Fin 2 → ZMod 5, w P)
    (hle : ∀ P, w P ≤ 5)
    (hadd : ∀ P Q : Fin 2 → ZMod 5,
      0 < w P → 0 < w Q → 0 < w (P + Q) → w P + w Q + w (P + Q) ≤ 6) :
    IsFishy f := by
  refine ⟨fun P ↦ ?_, ?_, fun P ↦ ?_, ?_, ?_⟩
  · rw [hf]
    exact Nat.cast_nonneg (w P)
  · have hcast : ∑ P : Fin 2 → ZMod 5, f P = ((∑ P : Fin 2 → ZMod 5, w P : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun P _ ↦ hf P)
    rw [hcast]
    exact_mod_cast hsum
  · rw [hf]
    exact_mod_cast hle P
  · rintro ⟨X, k, hk, hX⟩
    have hcast : ∑ P ∈ X, f P = ((∑ P ∈ X, w P : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun P _ ↦ hf P)
    rw [hcast] at hX
    have hmul : ((2 * ∑ P ∈ X, w P : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hX]
      ring
    have hint : (2 * ∑ P ∈ X, w P : ℤ) = k := by
      exact_mod_cast hmul
    rcases hk with ⟨m, rfl⟩
    omega
  · intro P Q ε hε hP hQ hPQ
    rw [hf P] at hP ⊢
    rw [hf Q] at hQ ⊢
    rw [hf (P + ε • Q)] at hPQ ⊢
    have hP' : 0 < w P := Nat.cast_pos.mp hP
    have hQ' : 0 < w Q := Nat.cast_pos.mp hQ
    have hPQ' : 0 < w (P + ε • Q) := Nat.cast_pos.mp hPQ
    rw [Int.ceil_natCast]
    rcases hε with rfl | rfl
    · simp only [one_smul] at hPQ' ⊢
      exact_mod_cast hadd P Q hP' hQ' hPQ'
    · have hsub : P + (-1 : ℤ) • Q = P - Q := by
        rw [neg_one_smul, ← sub_eq_add_neg]
      rw [hsub] at hPQ' ⊢
      have hPQadd : (P - Q) + Q = P := sub_add_cancel P Q
      have hle' := hadd (P - Q) Q hPQ' hQ' (by simpa [hPQadd] using hP')
      rw [hPQadd] at hle'
      exact_mod_cast (show w P + w Q + w (P - Q) ≤ 6 by omega)

private lemma vec_eq_iff_pair (P : Fin 2 → ZMod 5) (a b : ZMod 5) :
    P = ![a, b] ↔ (P 0, P 1) = (a, b) := by
  constructor
  · intro h
    exact Prod.ext (congr_fun h 0) (congr_fun h 1)
  · intro h
    ext i
    match i with
    | 0 => exact congrArg Prod.fst h
    | 1 => exact congrArg Prod.snd h

private def wAlphaPair (x y : ZMod 5) : ℕ :=
  if (x, y) = (1, 0) ∨ (x, y) = (-1, 0) ∨ (x, y) = (0, 1) ∨ (x, y) = (0, -1) then 5
  else if (x, y) = (-1, 2) ∨ (x, y) = (2, 1) ∨ (x, y) = (1, -2) ∨ (x, y) = (-2, -1) then 2
  else 0

private lemma wAlpha_eq_pair (P : Fin 2 → ZMod 5) : wAlpha P = wAlphaPair (P 0) (P 1) := by
  simp only [wAlpha, wAlphaPair, vec_eq_iff_pair]

private def axesPairs : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1)]

private def suppAlphaPairs : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, 2), (2, 1), (1, -2), (-2, -1)]

private lemma alpha_mem_check :
    ∀ p : ZMod 5 × ZMod 5, 0 < wAlphaPair p.1 p.2 → p ∈ suppAlphaPairs := by
  decide

private lemma alpha_axes_check :
    (axesPairs.all fun p ↦ suppAlphaPairs.all fun q ↦
      wAlphaPair (p.1 + q.1) (p.2 + q.2) == 0) = true := by
  decide

private lemma alpha_neg_check :
    (suppAlphaPairs.all fun p ↦ suppAlphaPairs.contains (-p.1, -p.2)) = true := by
  decide

private lemma alpha_non_axes_check :
    (suppAlphaPairs.all fun p ↦
      axesPairs.contains p || (wAlphaPair p.1 p.2 == 2)) = true := by
  decide

/-- The first prototype function $f_\alpha$ is fishy. -/
theorem fAlpha_isFishy : IsFishy fAlpha := by
  refine isFishy_of_natWeight wAlpha fAlpha_eq_nat (by decide) (by decide) ?_
  have hmem : ∀ P : Fin 2 → ZMod 5, 0 < wAlpha P → (P 0, P 1) ∈ suppAlphaPairs := by
    intro P hP
    rw [wAlpha_eq_pair] at hP
    exact alpha_mem_check (P 0, P 1) hP
  have haxes : ∀ P Q : Fin 2 → ZMod 5,
      (P 0, P 1) ∈ axesPairs → (Q 0, Q 1) ∈ suppAlphaPairs → wAlpha (P + Q) = 0 := by
    intro P Q hP hQ
    rw [wAlpha_eq_pair]
    have hchk := alpha_axes_check
    rw [List.all_eq_true] at hchk
    have h1 := hchk (P 0, P 1) hP
    rw [List.all_eq_true] at h1
    simpa using h1 (Q 0, Q 1) hQ
  have hneg : ∀ P : Fin 2 → ZMod 5,
      (P 0, P 1) ∈ suppAlphaPairs → (-P 0, -P 1) ∈ suppAlphaPairs := by
    intro P hP
    have hchk := alpha_neg_check
    rw [List.all_eq_true] at hchk
    simpa [List.contains_eq_mem] using hchk (P 0, P 1) hP
  have hnaxes : ∀ P : Fin 2 → ZMod 5,
      (P 0, P 1) ∈ suppAlphaPairs → (P 0, P 1) ∉ axesPairs → wAlpha P = 2 := by
    intro P hPs hPa
    rw [wAlpha_eq_pair]
    have hchk := alpha_non_axes_check
    rw [List.all_eq_true] at hchk
    have h1 := hchk (P 0, P 1) hPs
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h1
    exact h1.resolve_left hPa
  intro P Q hP hQ hPQ
  have hPs := hmem P hP
  have hQs := hmem Q hQ
  have hPQs := hmem (P + Q) hPQ
  have hPa : (P 0, P 1) ∉ axesPairs := by
    intro hmemP
    have := haxes P Q hmemP hQs
    omega
  have hQa : (Q 0, Q 1) ∉ axesPairs := by
    intro hmemQ
    have := haxes Q P hmemQ hPs
    rw [add_comm] at this
    omega
  have hPQa : ((P + Q) 0, (P + Q) 1) ∉ axesPairs := by
    intro hmemPQ
    have := haxes (P + Q) (-Q) hmemPQ (hneg Q hQs)
    have hcancel : P + Q + -Q = P := add_neg_cancel_right P Q
    rw [hcancel] at this
    omega
  rw [hnaxes P hPs hPa, hnaxes Q hQs hQa, hnaxes (P + Q) hPQs hPQa]

/-- The second prototype function $f_\beta$ is fishy. -/
theorem fBeta_isFishy : IsFishy fBeta := by
  refine isFishy_of_natWeight wBeta fBeta_eq_nat (by decide) (by decide) ?_
  have hrow0 : ∀ x y : ZMod 5,
      0 < wBeta ![x, 0] → 0 < wBeta ![y, 0] → 0 < wBeta ![x + y, 0] → False := by decide
  have hne : ∀ P : Fin 2 → ZMod 5, P 1 ≠ 0 → wBeta P = 1 := by
    intro P hP1
    unfold wBeta
    have hnot : ¬ (P = ![-1, 0] ∨ P = ![1, 0]) := by
      rintro (rfl | rfl) <;> exact hP1 rfl
    simp [hnot, hP1]
  have heq0 : ∀ P : Fin 2 → ZMod 5, P 1 = 0 → 0 < wBeta P → wBeta P = 4 := by
    intro P hP1 hpos
    unfold wBeta at hpos ⊢
    split_ifs at hpos ⊢ with h hne1
    · rfl
    · exact False.elim (hne1 hP1)
    · omega
  intro P Q hP hQ hPQ
  by_cases hP1 : P 1 = 0 <;> by_cases hQ1 : Q 1 = 0
  · have hPQ1 : (P + Q) 1 = 0 := by simp [hP1, hQ1]
    have hPvec : P = ![P 0, 0] := by ext i; match i with | 0 => rfl | 1 => exact hP1
    have hQvec : Q = ![Q 0, 0] := by ext i; match i with | 0 => rfl | 1 => exact hQ1
    have hPQvec : P + Q = ![P 0 + Q 0, 0] := by
      ext i; match i with | 0 => rfl | 1 => exact hPQ1
    rw [hPvec] at hP
    rw [hQvec] at hQ
    rw [hPQvec] at hPQ
    exact False.elim (hrow0 (P 0) (Q 0) hP hQ hPQ)
  · have hPQ1 : (P + Q) 1 ≠ 0 := by simp [hP1, hQ1]
    rw [heq0 P hP1 hP, hne Q hQ1, hne (P + Q) hPQ1]
  · have hPQ1 : (P + Q) 1 ≠ 0 := by simp [hP1, hQ1]
    rw [hne P hP1, heq0 Q hQ1 hQ, hne (P + Q) hPQ1]
  · have hle4 : ∀ R : Fin 2 → ZMod 5, wBeta R ≤ 4 := by decide
    rw [hne P hP1, hne Q hQ1]
    have := hle4 (P + Q)
    omega

private def wGammaPair (x y : ZMod 5) : ℕ :=
  if (x, y) = (1, 0) ∨ (x, y) = (-1, 0) ∨ (x, y) = (0, 1) ∨ (x, y) = (0, -1) then 4
  else if (x ∈ ({-2, -1, 1, 2} : Finset (ZMod 5)) ∧
      y ∈ ({-2, 2} : Finset (ZMod 5))) ∨
      (x ∈ ({-2, 2} : Finset (ZMod 5)) ∧ y ∈ ({-1, 1} : Finset (ZMod 5))) then 1
  else 0

private lemma wGamma_eq_pair (P : Fin 2 → ZMod 5) : wGamma P = wGammaPair (P 0) (P 1) := by
  simp only [wGamma, wGammaPair, vec_eq_iff_pair]

private lemma gamma_axes_check :
    (axesPairs.all fun p ↦ axesPairs.all fun q ↦
      wGammaPair (p.1 + q.1) (p.2 + q.2) == 0) = true := by
  decide

private lemma gamma_neg_axes_check :
    (axesPairs.all fun p ↦ axesPairs.contains (-p.1, -p.2)) = true := by
  decide

private lemma gamma_non_axes_check :
    ∀ p : ZMod 5 × ZMod 5, 0 < wGammaPair p.1 p.2 → p ∉ axesPairs → wGammaPair p.1 p.2 = 1 := by
  decide

private lemma gamma_axes_val_check :
    ∀ p : ZMod 5 × ZMod 5, p ∈ axesPairs → wGammaPair p.1 p.2 = 4 := by
  decide

/-- The third prototype function $f_\gamma$ is fishy. -/
theorem fGamma_isFishy : IsFishy fGamma := by
  refine isFishy_of_natWeight wGamma fGamma_eq_nat (by decide) (by decide) ?_
  have haxes : ∀ P Q : Fin 2 → ZMod 5,
      (P 0, P 1) ∈ axesPairs → (Q 0, Q 1) ∈ axesPairs → wGamma (P + Q) = 0 := by
    intro P Q hP hQ
    rw [wGamma_eq_pair]
    have hchk := gamma_axes_check
    rw [List.all_eq_true] at hchk
    have h1 := hchk (P 0, P 1) hP
    rw [List.all_eq_true] at h1
    simpa using h1 (Q 0, Q 1) hQ
  have hneg : ∀ P : Fin 2 → ZMod 5, (P 0, P 1) ∈ axesPairs → (-P 0, -P 1) ∈ axesPairs := by
    intro P hP
    have hchk := gamma_neg_axes_check
    rw [List.all_eq_true] at hchk
    simpa [List.contains_eq_mem] using hchk (P 0, P 1) hP
  have hnot4 : ∀ P : Fin 2 → ZMod 5,
      0 < wGamma P → (P 0, P 1) ∉ axesPairs → wGamma P = 1 := by
    intro P hP hPa
    rw [wGamma_eq_pair] at hP ⊢
    exact gamma_non_axes_check (P 0, P 1) hP hPa
  have h4 : ∀ P : Fin 2 → ZMod 5, (P 0, P 1) ∈ axesPairs → wGamma P = 4 := by
    intro P hPa
    rw [wGamma_eq_pair]
    exact gamma_axes_val_check (P 0, P 1) hPa
  intro P Q hP hQ hPQ
  by_cases hPa : (P 0, P 1) ∈ axesPairs
  · have hQa : (Q 0, Q 1) ∉ axesPairs := by
      intro hmemQ
      have := haxes P Q hPa hmemQ
      omega
    have hPQa : ((P + Q) 0, (P + Q) 1) ∉ axesPairs := by
      intro hmemPQ
      have := haxes (P + Q) (-P) hmemPQ (hneg P hPa)
      have hcancel : P + Q + -P = Q := add_neg_cancel_comm P Q
      rw [hcancel] at this
      omega
    rw [h4 P hPa, hnot4 Q hQ hQa, hnot4 (P + Q) hPQ hPQa]
  · by_cases hQa : (Q 0, Q 1) ∈ axesPairs
    · have hPQa : ((P + Q) 0, (P + Q) 1) ∉ axesPairs := by
        intro hmemPQ
        have := haxes (P + Q) (-Q) hmemPQ (hneg Q hQa)
        have hcancel : P + Q + -Q = P := add_neg_cancel_right P Q
        rw [hcancel] at this
        omega
      rw [hnot4 P hP hPa, h4 Q hQa, hnot4 (P + Q) hPQ hPQa]
    · by_cases hPQa : ((P + Q) 0, (P + Q) 1) ∈ axesPairs
      · rw [hnot4 P hP hPa, hnot4 Q hQ hQa, h4 (P + Q) hPQa]
      · rw [hnot4 P hP hPa, hnot4 Q hQ hQa, hnot4 (P + Q) hPQ hPQa]
        omega

/-- Every prototype function `fTau τ` is fishy. -/
theorem fTau_isFishy (τ : FishyType) : IsFishy (fTau τ) := by
  cases τ
  · exact fAlpha_isFishy
  · exact fBeta_isFishy
  · exact fGamma_isFishy

/-! ### Three Parallel Lines Covering in $\mathbb{F}_5^2$ -/

/-- A subset $I \subseteq \mathbb{F}_5^2$ is covered by three parallel lines if there is a
$1$-dimensional subspace $L \le \mathbb{F}_5^2$ and three translates $v_1 + L, v_2 + L, v_3 + L$
whose union contains $I$. -/
def CoveredByThreeParallelLines (I : Set (Fin 2 → ZMod 5)) : Prop :=
  ∃ L : Submodule (ZMod 5) (Fin 2 → ZMod 5),
    Module.finrank (ZMod 5) L = 1 ∧
    ∃ v₁ v₂ v₃ : Fin 2 → ZMod 5,
      I ⊆ (v₁ +ᵥ (L : Set _)) ∪ (v₂ +ᵥ (L : Set _)) ∪ (v₃ +ᵥ (L : Set _))

/-- Unfolding equivalence for `CoveredByThreeParallelLines`. -/
theorem coveredByThreeParallelLines_def (I : Set (Fin 2 → ZMod 5)) :
    CoveredByThreeParallelLines I ↔
      ∃ L : Submodule (ZMod 5) (Fin 2 → ZMod 5),
        Module.finrank (ZMod 5) L = 1 ∧
        ∃ v₁ v₂ v₃ : Fin 2 → ZMod 5,
          I ⊆ (v₁ +ᵥ (L : Set _)) ∪ (v₂ +ᵥ (L : Set _)) ∪ (v₃ +ᵥ (L : Set _)) :=
  Iff.rfl

/-- Characterization of `CoveredByThreeParallelLines` via a surjective linear functional taking
at most three values on $I$. -/
theorem coveredByThreeParallelLines_iff_exists_linearMap (I : Set (Fin 2 → ZMod 5)) :
    CoveredByThreeParallelLines I ↔
      ∃ φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5,
        Function.Surjective φ ∧ ∃ c₁ c₂ c₃ : ZMod 5,
          ∀ P ∈ I, φ P = c₁ ∨ φ P = c₂ ∨ φ P = c₃ := by
  have hprime : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · rintro ⟨L, hL, v₁, v₂, v₃, hsub⟩
    have hne_bot : L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hL
      omega
    obtain ⟨w, hwL, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hspan_le : Submodule.span (ZMod 5) {w} ≤ L :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL)
    have hspan_rk : Module.finrank (ZMod 5) (Submodule.span (ZMod 5) {w}) = 1 :=
      finrank_span_singleton hw0
    have hspan_eq : Submodule.span (ZMod 5) {w} = L :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_rk.trans hL.symm)
    let φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      { toFun := fun P ↦ w 1 * P 0 - w 0 * P 1
        map_add' := fun P Q ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun a P ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hφ_surj : Function.Surjective φ := by
      intro c
      by_cases hw1 : w 1 ≠ 0
      · refine ⟨![c * (w 1)⁻¹, 0], ?_⟩
        simp [φ, mul_comm (w 1), mul_assoc, inv_mul_cancel₀ hw1]
      · have hw0' : w 0 ≠ 0 := by
          intro h0
          apply hw0
          ext i
          fin_cases i
          · exact h0
          · exact not_not.mp hw1
        refine ⟨![0, -c * (w 0)⁻¹], ?_⟩
        simp [φ, mul_comm (w 0), mul_assoc, inv_mul_cancel₀ hw0']
    have hφ_ker : ∀ x ∈ L, φ x = 0 := by
      intro x hx
      rw [← hspan_eq, Submodule.mem_span_singleton] at hx
      rcases hx with ⟨a, rfl⟩
      simp only [φ]
      change w 1 * (a * w 0) - w 0 * (a * w 1) = 0
      ring
    refine ⟨φ, hφ_surj, φ v₁, φ v₂, φ v₃, fun P hP ↦ ?_⟩
    have hPmem := hsub hP
    rcases hPmem with (h1 | h2) | h3
    · rcases h1 with ⟨x, hx, rfl⟩
      left
      simp [vadd_eq_add, hφ_ker x hx]
    · rcases h2 with ⟨x, hx, rfl⟩
      right; left
      simp [vadd_eq_add, hφ_ker x hx]
    · rcases h3 with ⟨x, hx, rfl⟩
      right; right
      simp [vadd_eq_add, hφ_ker x hx]
  · rintro ⟨φ, hsurj, c₁, c₂, c₃, hc⟩
    refine ⟨LinearMap.ker φ, ?_, ?_⟩
    · have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
      omega
    · obtain ⟨v₁, rfl⟩ := hsurj c₁
      obtain ⟨v₂, rfl⟩ := hsurj c₂
      obtain ⟨v₃, rfl⟩ := hsurj c₃
      refine ⟨v₁, v₂, v₃, fun P hP ↦ ?_⟩
      rcases hc P hP with h1 | h2 | h3
      · left; left
        refine ⟨P - v₁, ?_, by simp [vadd_eq_add]⟩
        simp [LinearMap.mem_ker, h1]
      · left; right
        refine ⟨P - v₂, ?_, by simp [vadd_eq_add]⟩
        simp [LinearMap.mem_ker, h2]
      · right
        refine ⟨P - v₃, ?_, by simp [vadd_eq_add]⟩
        simp [LinearMap.mem_ker, h3]

/-- Monotonicity of `CoveredByThreeParallelLines` under subset inclusion. -/
theorem CoveredByThreeParallelLines.mono {I J : Set (Fin 2 → ZMod 5)}
    (hIJ : I ⊆ J) (hJ : CoveredByThreeParallelLines J) :
    CoveredByThreeParallelLines I := by
  rcases hJ with ⟨L, hL, v₁, v₂, v₃, hsub⟩
  exact ⟨L, hL, v₁, v₂, v₃, hIJ.trans hsub⟩

/-- Invariance of `CoveredByThreeParallelLines` under linear automorphisms of $\mathbb{F}_5^2$. -/
theorem CoveredByThreeParallelLines.linearEquiv {I : Set (Fin 2 → ZMod 5)}
    (hI : CoveredByThreeParallelLines I)
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    CoveredByThreeParallelLines (e '' I) := by
  rw [coveredByThreeParallelLines_iff_exists_linearMap] at hI ⊢
  rcases hI with ⟨φ, hsurj, c₁, c₂, c₃, hc⟩
  refine ⟨φ.comp e.symm.toLinearMap, hsurj.comp e.symm.surjective, c₁, c₂, c₃, ?_⟩
  rintro Q ⟨P, hP, rfl⟩
  simpa using hc P hP

/-- Invariance of `CoveredByThreeParallelLines` under translation. -/
theorem CoveredByThreeParallelLines.vadd {I : Set (Fin 2 → ZMod 5)}
    (hI : CoveredByThreeParallelLines I) (w : Fin 2 → ZMod 5) :
    CoveredByThreeParallelLines (w +ᵥ I) := by
  rcases hI with ⟨L, hL, v₁, v₂, v₃, hsub⟩
  refine ⟨L, hL, w + v₁, w + v₂, w + v₃, ?_⟩
  rintro Q ⟨P, hP, rfl⟩
  rcases hsub hP with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · left; left
    exact ⟨x, hx, by simp [vadd_eq_add, add_assoc]⟩
  · left; right
    exact ⟨x, hx, by simp [vadd_eq_add, add_assoc]⟩
  · right
    exact ⟨x, hx, by simp [vadd_eq_add, add_assoc]⟩

private lemma not_coveredByThreeParallelLines_of_list
    {I : Set (Fin 2 → ZMod 5)} (pts : List (ZMod 5 × ZMod 5))
    (hpts : ∀ p ∈ pts, ![p.1, p.2] ∈ I)
    (hcard : ∀ ab : ZMod 5 × ZMod 5, ab.1 ≠ 0 ∨ ab.2 ≠ 0 →
      4 ≤ (pts.map (fun p ↦ ab.1 * p.1 + ab.2 * p.2)).toFinset.card) :
    ¬ CoveredByThreeParallelLines I := by
  intro hI
  rw [coveredByThreeParallelLines_iff_exists_linearMap] at hI
  rcases hI with ⟨φ, hsurj, c₁, c₂, c₃, hc⟩
  let a : ZMod 5 := φ ![1, 0]
  let b : ZMod 5 := φ ![0, 1]
  have hφ_eq : ∀ P : Fin 2 → ZMod 5, φ P = a * P 0 + b * P 1 := by
    intro P
    have hdecomp : P = P 0 • ![1, 0] + P 1 • ![0, 1] := by
      ext i
      match i with
      | 0 => simp
      | 1 => simp
    conv_lhs => rw [hdecomp, map_add, map_smul, map_smul]
    simp [a, b, smul_eq_mul, mul_comm]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hzero
    push Not at hzero
    obtain ⟨P, hP1⟩ := hsurj 1
    rw [hφ_eq P, hzero.1, hzero.2] at hP1
    simp only [zero_mul, add_zero] at hP1
    exact absurd hP1 (by decide)
  let S := (pts.map (fun p ↦ a * p.1 + b * p.2)).toFinset
  have hSsub : S ⊆ {c₁, c₂, c₃} := by
    intro y hy
    rw [List.mem_toFinset, List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩
    have hmemI := hpts p hp
    have hφp : φ ![p.1, p.2] = a * p.1 + b * p.2 := by
      simpa using hφ_eq ![p.1, p.2]
    rw [← hφp]
    rcases hc ![p.1, p.2] hmemI with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  have hScard : S.card ≤ 3 :=
    le_trans (card_le_card hSsub)
      (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
  have hge4 : 4 ≤ S.card := hcard (a, b) hab
  omega

/-- The support of $f_\alpha$ cannot be covered by three parallel lines. -/
theorem not_coveredByThreeParallelLines_fAlpha :
    ¬ CoveredByThreeParallelLines (Function.support fAlpha) := by
  refine not_coveredByThreeParallelLines_of_list suppAlphaPairs ?_ (by decide)
  intro p hp
  rw [Function.mem_support, fAlpha_eq_nat, Nat.cast_ne_zero, wAlpha_eq_pair]
  exact (by decide : ∀ q ∈ suppAlphaPairs, wAlphaPair q.1 q.2 ≠ 0) p hp

private def suppBetaPairs : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (-1, 0), (0, 1), (1, 1), (2, 1), (-2, 1), (-1, 1), (0, 2), (0, -2), (0, -1)]

/-- The support of $f_\beta$ cannot be covered by three parallel lines. -/
theorem not_coveredByThreeParallelLines_fBeta :
    ¬ CoveredByThreeParallelLines (Function.support fBeta) := by
  refine not_coveredByThreeParallelLines_of_list suppBetaPairs ?_ (by decide)
  intro p hp
  rw [Function.mem_support, fBeta_eq_nat, Nat.cast_ne_zero]
  exact (by decide : ∀ q ∈ suppBetaPairs, wBeta ![q.1, q.2] ≠ 0) p hp

private def suppGammaPairs : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (2, 1), (-2, -1), (2, -1), (-2, 1),
   (1, 2), (-1, -2), (1, -2), (-1, 2)]

/-- The support of $f_\gamma$ cannot be covered by three parallel lines. -/
theorem not_coveredByThreeParallelLines_fGamma :
    ¬ CoveredByThreeParallelLines (Function.support fGamma) := by
  refine not_coveredByThreeParallelLines_of_list suppGammaPairs ?_ (by decide)
  intro p hp
  rw [Function.mem_support, fGamma_eq_nat, Nat.cast_ne_zero, wGamma_eq_pair]
  exact (by decide : ∀ q ∈ suppGammaPairs, wGammaPair q.1 q.2 ≠ 0) p hp

/-! ### Grid Covering and Line-of-Four Lemmas -/

private lemma linearIndependent_pair_zero_left {u v : Fin 2 → ZMod 5}
    (huv : LinearIndependent (ZMod 5) ![u, v]) (a b : ZMod 5)
    (h0 : a * u 0 + b * v 0 = 0) (h1 : a * u 1 + b * v 1 = 0) : a = 0 := by
  have hpair := Fintype.linearIndependent_iff.mp huv
  have hcomb : ∑ i : Fin 2, (![a, b] i) • ![u, v] i = 0 := by
    ext j
    match j with
    | 0 =>
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact h0
    | 1 =>
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact h1
  simpa using hpair ![a, b] hcomb 0

private lemma det_ne_zero_of_linearIndependent {u v : Fin 2 → ZMod 5}
    (huv : LinearIndependent (ZMod 5) ![u, v]) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro hdet
  by_cases hv1 : v 1 ≠ 0
  · exact hv1 (linearIndependent_pair_zero_left huv (v 1) (-u 1)
      (by linear_combination hdet) (by ring))
  · have hv0 : v 0 ≠ 0 := by
      intro h0
      have hpair := Fintype.linearIndependent_iff.mp huv
      have hvzero : v = 0 := by
        ext i; match i with | 0 => exact h0 | 1 => exact not_not.mp hv1
      have h1 := hpair ![0, 1] (by simp [hvzero]) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      exact absurd h1 (by decide)
    exact hv0 (linearIndependent_pair_zero_left huv (v 0) (-u 0)
      (by ring) (by linear_combination -hdet))

private noncomputable def basisEquivStd {u v : Fin 2 → ZMod 5}
    (huv : LinearIndependent (ZMod 5) ![u, v]) :
    (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) :=
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := det_ne_zero_of_linearIndependent huv
  have hprime : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d := (u 0 * v 1 - u 1 * v 0)⁻¹
  { toFun := fun P ↦ ![d * (v 1 * P 0 - v 0 * P 1), d * (-u 1 * P 0 + u 0 * P 1)]
    invFun := fun Q ↦ ![Q 0 * u 0 + Q 1 * v 0, Q 0 * u 1 + Q 1 * v 1]
    left_inv := fun P ↦ by
      ext i
      match i with
      | 0 =>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h1 : d * (v 1 * P 0 - v 0 * P 1) * u 0 + d * (-u 1 * P 0 + u 0 * P 1) * v 0 =
            (d * (u 0 * v 1 - u 1 * v 0)) * P 0 := by ring
        rw [h1, inv_mul_cancel₀ hdet, one_mul]
      | 1 =>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h1 : d * (v 1 * P 0 - v 0 * P 1) * u 1 + d * (-u 1 * P 0 + u 0 * P 1) * v 1 =
            (d * (u 0 * v 1 - u 1 * v 0)) * P 1 := by ring
        rw [h1, inv_mul_cancel₀ hdet, one_mul]
    right_inv := fun Q ↦ by
      ext i
      match i with
      | 0 =>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h1 : d * (v 1 * (Q 0 * u 0 + Q 1 * v 0) - v 0 * (Q 0 * u 1 + Q 1 * v 1)) =
            (d * (u 0 * v 1 - u 1 * v 0)) * Q 0 := by ring
        rw [h1, inv_mul_cancel₀ hdet, one_mul]
      | 1 =>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h1 : d * (-u 1 * (Q 0 * u 0 + Q 1 * v 0) + u 0 * (Q 0 * u 1 + Q 1 * v 1)) =
            (d * (u 0 * v 1 - u 1 * v 0)) * Q 1 := by ring
        rw [h1, inv_mul_cancel₀ hdet, one_mul]
    map_add' := fun P Q ↦ by
      ext i; match i with | 0 => simp; ring | 1 => simp; ring
    map_smul' := fun a P ↦ by
      ext i; match i with | 0 => simp; ring | 1 => simp; ring }

private lemma basisEquivStd_apply_fst {u v : Fin 2 → ZMod 5}
    (huv : LinearIndependent (ZMod 5) ![u, v]) :
    basisEquivStd huv u = ![1, 0] := by
  have h : (basisEquivStd huv).symm ![1, 0] = u := by
    ext i; match i with | 0 => simp [basisEquivStd] | 1 => simp [basisEquivStd]
  conv_lhs => arg 2; rw [← h]
  exact LinearEquiv.apply_symm_apply (basisEquivStd huv) ![1, 0]

private lemma basisEquivStd_apply_snd {u v : Fin 2 → ZMod 5}
    (huv : LinearIndependent (ZMod 5) ![u, v]) :
    basisEquivStd huv v = ![0, 1] := by
  have h : (basisEquivStd huv).symm ![0, 1] = v := by
    ext i; match i with | 0 => simp [basisEquivStd] | 1 => simp [basisEquivStd]
  conv_lhs => arg 2; rw [← h]
  exact LinearEquiv.apply_symm_apply (basisEquivStd huv) ![0, 1]

private def gridRow (K : Finset (Fin 2 → ZMod 5)) (y : ZMod 5) : Finset (ZMod 5) :=
  univ.filter (fun x ↦ ![x, y] ∈ K)

private lemma mem_gridRow {K : Finset (Fin 2 → ZMod 5)} {x y : ZMod 5} :
    x ∈ gridRow K y ↔ ![x, y] ∈ K := by
  simp [gridRow]

private lemma card_eq_sum_gridRow (K : Finset (Fin 2 → ZMod 5)) :
    K.card = ∑ y : ZMod 5, (gridRow K y).card := by
  have hbi : K = univ.biUnion (fun y : ZMod 5 ↦
      (gridRow K y).map ⟨fun x ↦ ![x, y], fun x₁ x₂ h ↦ by simpa using congr_fun h 0⟩) := by
    ext P
    simp only [mem_biUnion, mem_univ, mem_map, mem_gridRow, true_and]
    constructor
    · intro hP
      have hPvec : ![P 0, P 1] = P := by
        ext i
        fin_cases i <;> rfl
      refine ⟨P 1, P 0, ?_, hPvec⟩
      rwa [hPvec]
    · rintro ⟨y, x, hx, rfl⟩
      exact hx
  conv_lhs => rw [hbi]
  rw [card_biUnion]
  · simp [card_map]
  · intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    rintro P h1 h2
    rw [mem_map] at h1 h2
    rcases h1 with ⟨x₁, _, rfl⟩
    rcases h2 with ⟨x₂, _, heq⟩
    exact hne (congr_fun heq.symm 1)

private lemma card_le_two_of_no_adj :
    ∀ S ∈ (univ : Finset (ZMod 5)).powerset, (∀ x ∈ S, x + 1 ∉ S) → S.card ≤ 2 := by
  decide

private lemma exists_eq_add_neg_one_one :
    ∀ S ∈ (univ : Finset (ZMod 5)).powerset,
      S.card = 2 → (∀ x ∈ S, x + 1 ∉ S) → ∃ t : ZMod 5, S = {-1 + t, 1 + t} := by
  decide

private lemma row_one_cases :
    ∀ S ∈ (univ : Finset (ZMod 5)).powerset,
      S.card = 2 → (∀ x ∈ S, x + 1 ∉ S) → -1 ∉ S → 1 ∉ S →
      S = {0, 2} ∨ S = {0, -2} := by
  decide

private lemma exists_unique_lt_two (c : ZMod 5 → ℕ)
    (hle : ∀ y, c y ≤ 2) (hsum : 9 ≤ ∑ y : ZMod 5, c y) :
    ∃ y₀ : ZMod 5, 1 ≤ c y₀ ∧ ∀ y ≠ y₀, c y = 2 := by
  have huniv : (univ : Finset (ZMod 5)) =
      insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by
    decide
  have hsum5 : ∑ y : ZMod 5, c y = c 0 + c 1 + c 2 + c 3 + c 4 := by
    rw [huniv, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    ring
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  have h3 := hle 3
  have h4 := hle 4
  have hall : ∀ y : ZMod 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  by_cases hc0 : c 0 ≤ 1
  · refine ⟨0, by omega, fun y hy ↦ ?_⟩
    rcases hall y with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hy | omega
  · by_cases hc1 : c 1 ≤ 1
    · refine ⟨1, by omega, fun y hy ↦ ?_⟩
      rcases hall y with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hy | omega
    · by_cases hc2 : c 2 ≤ 1
      · refine ⟨2, by omega, fun y hy ↦ ?_⟩
        rcases hall y with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hy | omega
      · by_cases hc3 : c 3 ≤ 1
        · refine ⟨3, by omega, fun y hy ↦ ?_⟩
          rcases hall y with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hy | omega
        · refine ⟨4, by omega, fun y hy ↦ ?_⟩
          rcases hall y with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hy | omega

private def rowM1Pairs : List (Finset (ZMod 5) × List (ZMod 5)) :=
  [({0, 2}, [0, 2]), ({0, -2}, [0, -2])]

private def row2Pairs : List (Finset (ZMod 5) × List (ZMod 5)) :=
  [({-1, 1}, [-1, 1]), ({1, -2}, [1, -2])]

private def rowM2Pairs : List (Finset (ZMod 5) × List (ZMod 5)) :=
  [({0}, [0]), ({1}, [1]), ({2}, [2]), ({-2}, [-2]), ({-1}, [-1]),
   ({-1, 1}, [-1, 1]), ({0, 2}, [0, 2]), ({1, -2}, [1, -2]),
   ({2, -1}, [2, -1]), ({-2, 0}, [-2, 0])]

private def rowM1Lists : List (List (ZMod 5)) := rowM1Pairs.map Prod.snd

private def row2Lists : List (List (ZMod 5)) := row2Pairs.map Prod.snd

private def rowM2Lists : List (List (ZMod 5)) := rowM2Pairs.map Prod.snd

private lemma rowM1Pairs_eq : ∀ p ∈ rowM1Pairs, p.1 = p.2.toFinset := by decide
private lemma row2Pairs_eq : ∀ p ∈ row2Pairs, p.1 = p.2.toFinset := by decide
private lemma rowM2Pairs_eq : ∀ p ∈ rowM2Pairs, p.1 = p.2.toFinset := by decide

private lemma validRowM1_cases :
    ∀ S ∈ (univ : Finset (ZMod 5)).powerset,
      S.card = 2 → (∀ x ∈ S, x + 1 ∉ S) → -1 ∉ S → 1 ∉ S →
      S = {0, 2} ∨ S = {0, -2} := by
  decide

private lemma validRow2_cases :
    ∀ S ∈ (univ : Finset (ZMod 5)).powerset,
      S.card = 2 → (∀ x ∈ S, x + 1 ∉ S) → 0 ∉ S → 2 ∉ S →
      S = {-1, 1} ∨ S = {1, -2} := by
  decide

private lemma validRowM2_mem_pairs :
    ∀ S ∈ (univ : Finset (ZMod 5)).powerset,
      (S.card = 1 ∨ S.card = 2) → (∀ x ∈ S, x + 1 ∉ S) →
      S ∈ rowM2Pairs.map Prod.fst := by
  decide

private def mkGrid (rM1 r2 rM2 : Finset (ZMod 5)) : Finset (Fin 2 → ZMod 5) :=
  ({![-1, 0], ![1, 0], ![0, 1], ![2, 1]} : Finset (Fin 2 → ZMod 5)) ∪
    (rM1.image (fun x ↦ ![x, -1])) ∪
    (r2.image (fun x ↦ ![x, 2])) ∪
    (rM2.image (fun x ↦ ![x, -2]))

private lemma mem_mkGrid (rM1 r2 rM2 : Finset (ZMod 5)) (P : Fin 2 → ZMod 5) :
    P ∈ mkGrid rM1 r2 rM2 ↔
      P = ![-1, 0] ∨ P = ![1, 0] ∨ P = ![0, 1] ∨ P = ![2, 1] ∨
      (P 0 ∈ rM1 ∧ P 1 = -1) ∨ (P 0 ∈ r2 ∧ P 1 = 2) ∨ (P 0 ∈ rM2 ∧ P 1 = -2) := by
  simp only [mkGrid, mem_union, mem_insert, mem_singleton, mem_image]
  constructor
  · rintro ((((rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, rfl⟩)))))
  · rintro (rfl | rfl | rfl | rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inl (Or.inl (Or.inr ⟨P 0, hx, by ext i; fin_cases i <;> simp [hy]⟩))
    · exact Or.inl (Or.inr ⟨P 0, hx, by ext i; fin_cases i <;> simp [hy]⟩)
    · exact Or.inr ⟨P 0, hx, by ext i; fin_cases i <;> simp [hy]⟩

private def mkGridList (rM1 r2 rM2 : List (ZMod 5)) : List (ZMod 5 × ZMod 5) :=
  [(-1, 0), (1, 0), (0, 1), (2, 1)] ++
    rM1.map (fun x ↦ (x, -1)) ++ r2.map (fun x ↦ (x, 2)) ++ rM2.map (fun x ↦ (x, -2))

private lemma gridList_cover_check :
    (rowM1Lists.all fun rM1 ↦ row2Lists.all fun r2 ↦ rowM2Lists.all fun rM2 ↦
      let pts := mkGridList rM1 r2 rM2
      !(pts.all fun p ↦ !pts.contains (p.1, p.2 + 1)) ||
        (pts.map fun p ↦ p.1 + p.2).eraseDups.length ≤ 3 ||
        (pts.map fun p ↦ p.1 - p.2).eraseDups.length ≤ 3) = true := by
  decide

private lemma mem_mkGridList_iff (lM1 l2 lM2 : List (ZMod 5)) (p : ZMod 5 × ZMod 5) :
    p ∈ mkGridList lM1 l2 lM2 ↔
      ![p.1, p.2] ∈ mkGrid lM1.toFinset l2.toFinset lM2.toFinset := by
  rw [mem_mkGrid]
  simp only [mkGridList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_toFinset]
  constructor
  · rintro (((h0 | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · rcases h0 with rfl | rfl | rfl | rfl <;> simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, rfl⟩)))))
  · rintro (h | h | h | h | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · left; left; left; left; ext <;> [exact congr_fun h 0; exact congr_fun h 1]
    · left; left; left; right; left; ext <;> [exact congr_fun h 0; exact congr_fun h 1]
    · left; left; left; right; right; left; ext <;> [exact congr_fun h 0; exact congr_fun h 1]
    · left; left; left; right; right; right; ext <;> [exact congr_fun h 0; exact congr_fun h 1]
    · left; left; right; exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩
    · left; right; exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩
    · right; exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩

private lemma subset_three_of_card_le_three :
    ∀ S ∈ (univ : Finset (ZMod 5)).powerset,
      S.card ≤ 3 → ∃ c₁ c₂ c₃ : ZMod 5, ∀ x ∈ S, x = c₁ ∨ x = c₂ ∨ x = c₃ := by
  decide

private lemma coveredByThreeParallelLines_of_linear
    {K : Finset (Fin 2 → ZMod 5)} (s : ZMod 5)
    (h : (K.image (fun P ↦ P 0 + s * P 1)).card ≤ 3) :
    CoveredByThreeParallelLines (K : Set (Fin 2 → ZMod 5)) := by
  rw [coveredByThreeParallelLines_iff_exists_linearMap]
  obtain ⟨c₁, c₂, c₃, hc⟩ :=
    subset_three_of_card_le_three _ (mem_powerset.mpr (subset_univ _)) h
  let φ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
    { toFun := fun P ↦ P 0 + s * P 1
      map_add' := fun P Q ↦ by simp; ring
      map_smul' := fun a P ↦ by simp; ring }
  refine ⟨φ, fun c ↦ ⟨![c, 0], by simp [φ]⟩, c₁, c₂, c₃, fun P hP ↦ ?_⟩
  exact hc (P 0 + s * P 1) (mem_image_of_mem _ hP)

private lemma coveredByThreeParallelLines_of_sum_or_sub_le_three
    {K : Finset (Fin 2 → ZMod 5)}
    (h : (K.image (fun P ↦ P 0 + P 1)).card ≤ 3 ∨
         (K.image (fun P ↦ P 0 - P 1)).card ≤ 3) :
    CoveredByThreeParallelLines (K : Set (Fin 2 → ZMod 5)) := by
  rcases h with hadd | hsub
  · exact coveredByThreeParallelLines_of_linear 1 (by simpa using hadd)
  · exact coveredByThreeParallelLines_of_linear (-1) (by simpa [sub_eq_add_neg] using hsub)

private lemma card_image_le_eraseDups {K : Finset (Fin 2 → ZMod 5)}
    {pts : List (ZMod 5 × ZMod 5)}
    (hpts : ∀ P ∈ K, (P 0, P 1) ∈ pts)
    (g : ZMod 5 × ZMod 5 → ZMod 5) :
    (K.image (fun P ↦ g (P 0, P 1))).card ≤ (pts.map g).eraseDups.length := by
  have hsub : K.image (fun P ↦ g (P 0, P 1)) ⊆ (pts.map g).eraseDups.toFinset := by
    intro y hy
    rw [mem_image] at hy
    rcases hy with ⟨P, hP, rfl⟩
    rw [List.mem_toFinset, List.mem_eraseDups, List.mem_map]
    exact ⟨(P 0, P 1), hpts P hP, rfl⟩
  exact le_trans (card_le_card hsub) (List.toFinset_card_le _)

private lemma mkGrid_cover (lM1 l2 lM2 : List (ZMod 5))
    (hlM1 : lM1 ∈ rowM1Lists) (hl2 : l2 ∈ row2Lists) (hlM2 : lM2 ∈ rowM2Lists)
    (hvert : ∀ P ∈ mkGrid lM1.toFinset l2.toFinset lM2.toFinset,
      P + ![0, 1] ∉ mkGrid lM1.toFinset l2.toFinset lM2.toFinset) :
    CoveredByThreeParallelLines
      ((mkGrid lM1.toFinset l2.toFinset lM2.toFinset : Finset _) : Set (Fin 2 → ZMod 5)) := by
  have hchk := gridList_cover_check
  rw [List.all_eq_true] at hchk
  have h1 := hchk lM1 hlM1
  rw [List.all_eq_true] at h1
  have h2 := h1 l2 hl2
  rw [List.all_eq_true] at h2
  have h3 := h2 lM2 hlM2
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
  have hall : (mkGridList lM1 l2 lM2).all
      (fun p ↦ !(mkGridList lM1 l2 lM2).contains (p.1, p.2 + 1)) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_eq_mem, decide_eq_true_eq]
    intro hp1
    have hP := (mem_mkGridList_iff lM1 l2 lM2 p).mp hp
    have hP1 := (mem_mkGridList_iff lM1 l2 lM2 (p.1, p.2 + 1)).mp hp1
    have hadd : ![p.1, p.2] + ![0, 1] = ![p.1, p.2 + 1] := by ext i; fin_cases i <;> simp
    exact hvert ![p.1, p.2] hP (hadd ▸ hP1)
  have hpts : ∀ P ∈ mkGrid lM1.toFinset l2.toFinset lM2.toFinset,
      (P 0, P 1) ∈ mkGridList lM1 l2 lM2 := by
    intro P hP
    rw [mem_mkGridList_iff]
    have hPvec : ![P 0, P 1] = P := by ext i; fin_cases i <;> rfl
    rwa [hPvec]
  rcases h3 with (hfalse | hadd) | hsub
  · rw [hall] at hfalse
    exact absurd hfalse (by decide)
  · exact coveredByThreeParallelLines_of_sum_or_sub_le_three
      (Or.inl (le_trans (card_image_le_eraseDups hpts (fun p ↦ p.1 + p.2)) hadd))
  · exact coveredByThreeParallelLines_of_sum_or_sub_le_three
      (Or.inr (le_trans (card_image_le_eraseDups hpts (fun p ↦ p.1 - p.2)) hsub))

private lemma no_adj_translate {K : Finset (Fin 2 → ZMod 5)} (w d : Fin 2 → ZMod 5)
    (hK : ∀ P ∈ K, P + d ∉ K) :
    ∀ P ∈ K.map ⟨(· + w), add_left_injective w⟩,
      P + d ∉ K.map ⟨(· + w), add_left_injective w⟩ := by
  intro P hP hPd
  rw [mem_map] at hP hPd
  rcases hP with ⟨P₀, hP₀, rfl⟩
  rcases hPd with ⟨Q₀, hQ₀, hPQ⟩
  have hQeq : Q₀ = P₀ + d := by
    have : Q₀ + w = (P₀ + d) + w := by
      simpa [add_assoc, add_comm, add_left_comm] using hPQ
    exact add_right_cancel this
  rw [hQeq] at hQ₀
  exact hK P₀ hP₀ hQ₀

private lemma gridRow_translate (K : Finset (Fin 2 → ZMod 5)) (w : Fin 2 → ZMod 5)
    (y : ZMod 5) :
    gridRow (K.map ⟨(· + w), add_left_injective w⟩) y =
      (gridRow K (y - w 1)).image (· + w 0) := by
  ext x
  simp only [mem_gridRow, mem_map, mem_image, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨P, hP, hPw⟩
    refine ⟨P 0, ?_, ?_⟩
    · have hPeq : ![P 0, y - w 1] = P := by
        ext i
        match i with
        | 0 => rfl
        | 1 =>
          have h1 := congr_fun hPw 1
          simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 ⊢
          linear_combination -h1
      rwa [hPeq]
    · have h0 := congr_fun hPw 0
      simpa using h0
  · rintro ⟨x₀, hx₀, rfl⟩
    refine ⟨![x₀, y - w 1], hx₀, ?_⟩
    ext i
    match i with
    | 0 => simp
    | 1 => simp

private def reflX : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) where
  toFun P := ![-P 0, P 1]
  invFun P := ![-P 0, P 1]
  left_inv P := by ext i; fin_cases i <;> simp
  right_inv P := by ext i; fin_cases i <;> simp
  map_add' P Q := by ext i; match i with | 0 => simp [add_comm] | 1 => simp
  map_smul' a P := by ext i; match i with | 0 => simp | 1 => simp

private lemma gridRow_map_reflX (K : Finset (Fin 2 → ZMod 5)) (y : ZMod 5) :
    gridRow (K.map reflX.toEmbedding) y = (gridRow K y).image (-·) := by
  ext x
  simp only [mem_gridRow, mem_map, mem_image]
  constructor
  · rintro ⟨P, hP, hPw⟩
    refine ⟨P 0, ?_, congr_fun hPw 0⟩
    have hPeq : ![P 0, y] = P := by
      ext i
      fin_cases i
      · rfl
      · exact (congr_fun hPw 1).symm
    rwa [hPeq]
  · rintro ⟨x₀, hx₀, rfl⟩
    refine ⟨![x₀, y], hx₀, ?_⟩
    ext i
    fin_cases i <;> simp [reflX]

private lemma eq_mkGrid_of_rows (K : Finset (Fin 2 → ZMod 5)) (lM1 l2 lM2 : List (ZMod 5))
    (h0 : gridRow K 0 = {-1, 1}) (h1 : gridRow K 1 = {0, 2})
    (hm1 : gridRow K (-1) = lM1.toFinset) (h2 : gridRow K 2 = l2.toFinset)
    (hm2 : gridRow K (-2) = lM2.toFinset) :
    K = mkGrid lM1.toFinset l2.toFinset lM2.toFinset := by
  ext P
  have hPvec : ![P 0, P 1] = P := by ext i; match i with | 0 => rfl | 1 => rfl
  have hmem : P ∈ K ↔ P 0 ∈ gridRow K (P 1) := by rw [mem_gridRow, hPvec]
  rw [hmem, mem_mkGrid]
  simp only [vec_eq_iff_pair, Prod.mk.injEq]
  have hP1 : P 1 = 0 ∨ P 1 = 1 ∨ P 1 = -1 ∨ P 1 = 2 ∨ P 1 = -2 := by
    have : ∀ y : ZMod 5, y = 0 ∨ y = 1 ∨ y = -1 ∨ y = 2 ∨ y = -2 := by decide
    exact this (P 1)
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have h0m1 : (0 : ZMod 5) ≠ -1 := by decide
  have h02 : (0 : ZMod 5) ≠ 2 := by decide
  have h0m2 : (0 : ZMod 5) ≠ -2 := by decide
  have h1m1 : (1 : ZMod 5) ≠ -1 := by decide
  have h12 : (1 : ZMod 5) ≠ 2 := by decide
  have h1m2 : (1 : ZMod 5) ≠ -2 := by decide
  have hm12 : (-1 : ZMod 5) ≠ 2 := by decide
  have hm1m2 : (-1 : ZMod 5) ≠ -2 := by decide
  have h2m2 : (2 : ZMod 5) ≠ -2 := by decide
  rcases hP1 with hy | hy | hy | hy | hy <;> rw [hy]
  · rw [h0]
    simp only [mem_insert, mem_singleton, h01, h0m1, h02, h0m2,
      and_true, and_false, or_false]
  · rw [h1]
    simp only [mem_insert, mem_singleton, h01.symm, h1m1, h12, h1m2,
      and_true, and_false, false_or, or_false]
  · rw [hm1]
    simp only [h0m1.symm, h1m1.symm, hm12, hm1m2,
      and_true, and_false, false_or, or_false]
  · rw [h2]
    simp only [h02.symm, h12.symm, hm12.symm, h2m2,
      and_true, and_false, false_or, or_false]
  · rw [hm2]
    simp only [h0m2.symm, h1m2.symm, hm1m2.symm, h2m2.symm,
      and_true, and_false, false_or]

private lemma gridRow_no_adj {K : Finset (Fin 2 → ZMod 5)}
    (hK : ∀ P ∈ K, P + ![1, 0] ∉ K) (y : ZMod 5) :
    ∀ x ∈ gridRow K y, x + 1 ∉ gridRow K y := by
  intro x hx hx1
  rw [mem_gridRow] at hx hx1
  have hadd : ![x, y] + ![1, 0] = ![x + 1, y] := by
    ext i; match i with | 0 => simp | 1 => simp
  exact hK ![x, y] hx (hadd ▸ hx1)

private lemma no_adj_linearEquiv {K : Finset (Fin 2 → ZMod 5)}
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5))
    (d₀ d₁ : Fin 2 → ZMod 5) (hd : e d₀ = d₁)
    (hK : ∀ P ∈ K, P + d₀ ∉ K) :
    ∀ P ∈ K.map e.toEmbedding, P + d₁ ∉ K.map e.toEmbedding := by
  intro P hP hPd
  rw [mem_map] at hP hPd
  rcases hP with ⟨P₀, hP₀, rfl⟩
  rcases hPd with ⟨Q₀, hQ₀, hPQ⟩
  have hQeq : Q₀ = P₀ + d₀ := by
    apply e.injective
    rw [map_add, hd]
    exact hPQ
  exact hK P₀ hP₀ (hQeq ▸ hQ₀)

private lemma coe_map_add_eq_vadd (K : Finset (Fin 2 → ZMod 5)) (w : Fin 2 → ZMod 5) :
    (K : Set (Fin 2 → ZMod 5)) =
      (-w) +ᵥ ((K.map ⟨(· + w), add_left_injective w⟩ : Finset _) : Set (Fin 2 → ZMod 5)) := by
  ext P
  simp only [coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe,
    Set.mem_vadd_set, vadd_eq_add]
  constructor
  · intro hP
    exact ⟨P + w, ⟨P, hP, rfl⟩, by ring⟩
  · rintro ⟨Q, ⟨P₀, hP₀, rfl⟩, rfl⟩
    have hEq : -w + (P₀ + w) = P₀ := by ring
    rwa [hEq]

private lemma image_neg_pair (a b : ZMod 5) :
    ({a, b} : Finset (ZMod 5)).image (-·) = {-a, -b} := by
  ext x
  simp only [mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨z, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩

/-- If $I \subseteq \mathbb{F}_5^2$ has size at least $9$ and $I - I$ omits two linearly
independent vectors, then $I$ is covered by three parallel lines. -/
theorem lem_Spiel (I : Finset (Fin 2 → ZMod 5)) (hcard : 9 ≤ I.card)
    (huv : ∃ u v : Fin 2 → ZMod 5,
      LinearIndependent (ZMod 5) ![u, v] ∧ u ∉ I - I ∧ v ∉ I - I) :
    CoveredByThreeParallelLines (I : Set (Fin 2 → ZMod 5)) := by
  rcases huv with ⟨u, v, huv, hu, hv⟩
  let e := basisEquivStd huv
  let I₁ : Finset (Fin 2 → ZMod 5) := I.map e.toEmbedding
  have hI₁_card : 9 ≤ I₁.card := by simpa [I₁] using hcard
  have hI₁_horiz : ∀ P ∈ I₁, P + ![1, 0] ∉ I₁ :=
    no_adj_linearEquiv e u ![1, 0] (basisEquivStd_apply_fst huv)
      (fun P hP hPu ↦ hu (Finset.mem_sub.mpr ⟨P + u, hPu, P, hP, add_sub_cancel_left P u⟩))
  have hI₁_vert : ∀ P ∈ I₁, P + ![0, 1] ∉ I₁ :=
    no_adj_linearEquiv e v ![0, 1] (basisEquivStd_apply_snd huv)
      (fun P hP hPv ↦ hv (Finset.mem_sub.mpr ⟨P + v, hPv, P, hP, add_sub_cancel_left P v⟩))
  have hrow_le : ∀ y : ZMod 5, (gridRow I₁ y).card ≤ 2 :=
    fun y ↦ card_le_two_of_no_adj _ (mem_powerset.mpr (subset_univ _)) (gridRow_no_adj hI₁_horiz y)
  obtain ⟨y₀, hy₀_pos, hy₀_eq⟩ := exists_unique_lt_two (fun y ↦ (gridRow I₁ y).card)
    hrow_le (by rwa [← card_eq_sum_gridRow])
  let wVert : Fin 2 → ZMod 5 := ![0, -(y₀ + 2)]
  let I₂ : Finset (Fin 2 → ZMod 5) := I₁.map ⟨(· + wVert), add_left_injective wVert⟩
  have hI₂_horiz : ∀ P ∈ I₂, P + ![1, 0] ∉ I₂ := no_adj_translate wVert ![1, 0] hI₁_horiz
  have hI₂_vert : ∀ P ∈ I₂, P + ![0, 1] ∉ I₂ := no_adj_translate wVert ![0, 1] hI₁_vert
  have hI₂_row : ∀ y : ZMod 5, gridRow I₂ y = gridRow I₁ (y + y₀ + 2) := by
    intro y
    rw [gridRow_translate]
    have hw0 : wVert 0 = 0 := rfl
    have hw1 : y - wVert 1 = y + y₀ + 2 := by
      simp only [wVert, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hw0, hw1]
    simp
  have hI₂_r0_card : (gridRow I₂ 0).card = 2 := by
    rw [hI₂_row 0]
    refine hy₀_eq (0 + y₀ + 2) ?_
    intro h
    have h2 : (2 : ZMod 5) = 0 := by linear_combination h
    exact (by decide : (2 : ZMod 5) ≠ 0) h2
  obtain ⟨t, ht⟩ := exists_eq_add_neg_one_one _ (mem_powerset.mpr (subset_univ _))
    hI₂_r0_card (gridRow_no_adj hI₂_horiz 0)
  let wHoriz : Fin 2 → ZMod 5 := ![-t, 0]
  let I₃ : Finset (Fin 2 → ZMod 5) := I₂.map ⟨(· + wHoriz), add_left_injective wHoriz⟩
  have hI₃_horiz : ∀ P ∈ I₃, P + ![1, 0] ∉ I₃ := no_adj_translate wHoriz ![1, 0] hI₂_horiz
  have hI₃_vert : ∀ P ∈ I₃, P + ![0, 1] ∉ I₃ := no_adj_translate wHoriz ![0, 1] hI₂_vert
  have hI₃_row : ∀ y : ZMod 5, gridRow I₃ y = (gridRow I₂ y).image (· - t) := by
    intro y
    rw [gridRow_translate]
    have hw0 : (fun x : ZMod 5 ↦ x + wHoriz 0) = (· - t) := by
      funext x
      simp [wHoriz, sub_eq_add_neg]
    have hw1 : y - wHoriz 1 = y := by simp [wHoriz]
    rw [hw0, hw1]
  have hI₃_r0 : gridRow I₃ 0 = {-1, 1} := by
    rw [hI₃_row 0, ht]
    ext x
    simp only [mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨z, rfl | rfl, rfl⟩
      · left; ring
      · right; ring
    · rintro (rfl | rfl)
      · exact ⟨-1 + t, Or.inl rfl, by ring⟩
      · exact ⟨1 + t, Or.inr rfl, by ring⟩
  have hI₃_row_card : ∀ y : ZMod 5, (gridRow I₃ y).card = (gridRow I₂ y).card := by
    intro y
    rw [hI₃_row y]
    exact card_image_of_injective _ (fun x₁ x₂ h ↦ by linear_combination h)
  have hI₃_r1_card : (gridRow I₃ 1).card = 2 := by
    rw [hI₃_row_card 1, hI₂_row 1]
    refine hy₀_eq (1 + y₀ + 2) ?_
    intro h
    have h3 : (3 : ZMod 5) = 0 := by linear_combination h
    exact (by decide : (3 : ZMod 5) ≠ 0) h3
  have hI₃_r1_disj : -1 ∉ gridRow I₃ 1 ∧ 1 ∉ gridRow I₃ 1 := by
    constructor <;> intro hmem <;> rw [mem_gridRow] at hmem
    · have h0 : ![-1, 0] ∈ I₃ := by rw [← mem_gridRow, hI₃_r0]; simp
      exact hI₃_vert ![-1, 0] h0
        (by rw [show (![-1, 0] + ![0, 1] : Fin 2 → ZMod 5) = ![-1, 1] by decide]; exact hmem)
    · have h0 : ![1, 0] ∈ I₃ := by rw [← mem_gridRow, hI₃_r0]; simp
      exact hI₃_vert ![1, 0] h0
        (by rw [show (![1, 0] + ![0, 1] : Fin 2 → ZMod 5) = ![1, 1] by decide]; exact hmem)
  have hI₃_r1_cases := row_one_cases _ (mem_powerset.mpr (subset_univ _))
    hI₃_r1_card (gridRow_no_adj hI₃_horiz 1) hI₃_r1_disj.1 hI₃_r1_disj.2
  have hI₄_exists : ∃ I₄ : Finset (Fin 2 → ZMod 5),
      CoveredByThreeParallelLines (I₄ : Set (Fin 2 → ZMod 5)) ∧
      (I₄ = I₃ ∨ I₄ = I₃.map reflX.toEmbedding) := by
    suffices h : ∃ I₄ : Finset (Fin 2 → ZMod 5),
        (I₄ = I₃ ∨ I₄ = I₃.map reflX.toEmbedding) ∧
        (∀ P ∈ I₄, P + ![1, 0] ∉ I₄) ∧
        (∀ P ∈ I₄, P + ![0, 1] ∉ I₄) ∧
        gridRow I₄ 0 = {-1, 1} ∧
        gridRow I₄ 1 = {0, 2} ∧
        (gridRow I₄ (-1)).card = 2 ∧
        (gridRow I₄ 2).card = 2 ∧
        ((gridRow I₄ (-2)).card = 1 ∨ (gridRow I₄ (-2)).card = 2) by
      rcases h with ⟨I₄, hI₄_eq, hI₄_horiz, hI₄_vert, h0, h1, hm1_c, h2_c, hm2_c⟩
      have hm1_cases : gridRow I₄ (-1) = {0, 2} ∨ gridRow I₄ (-1) = {0, -2} := by
        refine validRowM1_cases _ (mem_powerset.mpr (subset_univ _)) hm1_c
          (gridRow_no_adj hI₄_horiz (-1)) ?_ ?_
        · intro hx
          rw [mem_gridRow] at hx
          have h0m : ![-1, 0] ∈ I₄ := by rw [← mem_gridRow, h0]; simp
          exact hI₄_vert ![-1, -1] hx
            (by rw [show (![-1, -1] + ![0, 1] : Fin 2 → ZMod 5) = ![-1, 0] by decide]; exact h0m)
        · intro hx
          rw [mem_gridRow] at hx
          have h0m : ![1, 0] ∈ I₄ := by rw [← mem_gridRow, h0]; simp
          exact hI₄_vert ![1, -1] hx
            (by rw [show (![1, -1] + ![0, 1] : Fin 2 → ZMod 5) = ![1, 0] by decide]; exact h0m)
      have h2_cases : gridRow I₄ 2 = {-1, 1} ∨ gridRow I₄ 2 = {1, -2} := by
        refine validRow2_cases _ (mem_powerset.mpr (subset_univ _)) h2_c
          (gridRow_no_adj hI₄_horiz 2) ?_ ?_
        · intro hx
          rw [mem_gridRow] at hx
          have h1m : ![0, 1] ∈ I₄ := by rw [← mem_gridRow, h1]; simp
          exact hI₄_vert ![0, 1] h1m
            (by rw [show (![0, 1] + ![0, 1] : Fin 2 → ZMod 5) = ![0, 2] by decide]; exact hx)
        · intro hx
          rw [mem_gridRow] at hx
          have h1m : ![2, 1] ∈ I₄ := by rw [← mem_gridRow, h1]; simp
          exact hI₄_vert ![2, 1] h1m
            (by rw [show (![2, 1] + ![0, 1] : Fin 2 → ZMod 5) = ![2, 2] by decide]; exact hx)
      have hm1_mem : gridRow I₄ (-1) ∈ rowM1Pairs.map Prod.fst := by
        rcases hm1_cases with hEq | hEq <;> rw [hEq] <;> decide
      have h2_mem : gridRow I₄ 2 ∈ row2Pairs.map Prod.fst := by
        rcases h2_cases with hEq | hEq <;> rw [hEq] <;> decide
      have hm2_mem : gridRow I₄ (-2) ∈ rowM2Pairs.map Prod.fst :=
        validRowM2_mem_pairs _ (mem_powerset.mpr (subset_univ _)) hm2_c
          (gridRow_no_adj hI₄_horiz (-2))
      rw [List.mem_map] at hm1_mem h2_mem hm2_mem
      rcases hm1_mem with ⟨⟨S1, lM1⟩, hp1, hm1_eq⟩
      rcases h2_mem with ⟨⟨S2, l2⟩, hp2, h2_eq⟩
      rcases hm2_mem with ⟨⟨SM2, lM2⟩, hpM2, hm2_eq⟩
      have hlM1 : lM1 ∈ rowM1Lists := List.mem_map.mpr ⟨⟨S1, lM1⟩, hp1, rfl⟩
      have hl2 : l2 ∈ row2Lists := List.mem_map.mpr ⟨⟨S2, l2⟩, hp2, rfl⟩
      have hlM2 : lM2 ∈ rowM2Lists := List.mem_map.mpr ⟨⟨SM2, lM2⟩, hpM2, rfl⟩
      have hI₄_mk : I₄ = mkGrid lM1.toFinset l2.toFinset lM2.toFinset :=
        eq_mkGrid_of_rows I₄ lM1 l2 lM2 h0 h1
          (hm1_eq ▸ rowM1Pairs_eq ⟨S1, lM1⟩ hp1)
          (h2_eq ▸ row2Pairs_eq ⟨S2, l2⟩ hp2)
          (hm2_eq ▸ rowM2Pairs_eq ⟨SM2, lM2⟩ hpM2)
      have hcov := mkGrid_cover lM1 l2 lM2 hlM1 hl2 hlM2 (hI₄_mk ▸ hI₄_vert)
      rw [← hI₄_mk] at hcov
      exact ⟨I₄, hcov, hI₄_eq⟩
    have hm1_c3 : (gridRow I₃ (-1)).card = 2 := by
      rw [hI₃_row_card (-1), hI₂_row (-1)]
      refine hy₀_eq (-1 + y₀ + 2) ?_
      intro h
      have h1 : (1 : ZMod 5) = 0 := by linear_combination h
      exact (by decide : (1 : ZMod 5) ≠ 0) h1
    have h2_c3 : (gridRow I₃ 2).card = 2 := by
      rw [hI₃_row_card 2, hI₂_row 2]
      refine hy₀_eq (2 + y₀ + 2) ?_
      intro h
      have h4 : (4 : ZMod 5) = 0 := by linear_combination h
      exact (by decide : (4 : ZMod 5) ≠ 0) h4
    have hm2_c3 : (gridRow I₃ (-2)).card = 1 ∨ (gridRow I₃ (-2)).card = 2 := by
      rw [hI₃_row_card (-2), hI₂_row (-2)]
      have h1 : 1 ≤ (gridRow I₁ (-2 + y₀ + 2)).card := by
        simpa using hy₀_pos
      have h2 := hrow_le (-2 + y₀ + 2)
      omega
    rcases hI₃_r1_cases with hr1 | hr1
    · exact ⟨I₃, Or.inl rfl, hI₃_horiz, hI₃_vert, hI₃_r0, hr1, hm1_c3, h2_c3, hm2_c3⟩
    · refine ⟨I₃.map reflX.toEmbedding, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine no_adj_linearEquiv reflX ![-1, 0] ![1, 0] (by decide) ?_
        intro P hP hPm1
        have hadd : (P + ![-1, 0]) + ![1, 0] = P := by
          ext i; match i with | 0 => dsimp; ring | 1 => dsimp; ring
        rw [← hadd] at hP
        exact hI₃_horiz (P + ![-1, 0]) hPm1 hP
      · exact no_adj_linearEquiv reflX ![0, 1] ![0, 1] (by decide) hI₃_vert
      · rw [gridRow_map_reflX, hI₃_r0, image_neg_pair]
        decide
      · rw [gridRow_map_reflX, hr1, image_neg_pair]
        decide
      · rw [gridRow_map_reflX, card_image_of_injective _ neg_injective]
        exact hm1_c3
      · rw [gridRow_map_reflX, card_image_of_injective _ neg_injective]
        exact h2_c3
      · rw [gridRow_map_reflX, card_image_of_injective _ neg_injective]
        exact hm2_c3
  rcases hI₄_exists with ⟨I₄, hcov₄, hI₄_eq⟩
  have hcov₃ : CoveredByThreeParallelLines (I₃ : Set (Fin 2 → ZMod 5)) := by
    rcases hI₄_eq with hI₄_eq' | hI₄_refl
    · rwa [← hI₄_eq']
    · have himg : (I₃ : Set (Fin 2 → ZMod 5)) =
          reflX.symm '' ((I₃.map reflX.toEmbedding : Finset _) : Set (Fin 2 → ZMod 5)) := by
        ext P
        simp
      rw [himg]
      exact (hI₄_refl ▸ hcov₄).linearEquiv reflX.symm
  have hcov₂ : CoveredByThreeParallelLines (I₂ : Set (Fin 2 → ZMod 5)) := by
    rw [coe_map_add_eq_vadd I₂ wHoriz]
    exact hcov₃.vadd (-wHoriz)
  have hcov₁ : CoveredByThreeParallelLines (I₁ : Set (Fin 2 → ZMod 5)) := by
    rw [coe_map_add_eq_vadd I₁ wVert]
    exact hcov₂.vadd (-wVert)
  have hcov : (I : Set (Fin 2 → ZMod 5)) = e.symm '' (I₁ : Set (Fin 2 → ZMod 5)) := by
    ext P
    simp [I₁]
  rw [hcov]
  exact hcov₁.linearEquiv e.symm

private lemma smul5_eq (P : Fin 2 → ZMod 5) :
    (P + 2 • P = -2 • P) ∧ (-P + 2 • P = P) ∧ (P + -2 • P = -P) ∧
      (-P + -2 • P = 2 • P) ∧ (P + P = 2 • P) := by
  revert P; decide

/-- For any fishy function $f$ and point $P \in \mathbb{F}_5^2$ with $f(P), f(2P) > 0$, we have
$f(-2P) + f(-P) + f(P) + f(2P) \le 8$, with equality only when all four values equal $2$. -/
theorem lem_pedantic {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P : Fin 2 → ZMod 5} (hP : 0 < f P) (h2P : 0 < f (2 • P)) :
    f (-2 • P) + f (-P) + f P + f (2 • P) ≤ 8 ∧
      (f (-2 • P) + f (-P) + f P + f (2 • P) = 8 →
        f (-2 • P) = 2 ∧ f (-P) = 2 ∧ f P = 2 ∧ f (2 • P) = 2) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := smul5_eq P
  by_cases hnP : 0 < f (-P) <;> by_cases hn2P : 0 < f (-2 • P)
  · have h1 := hf.add_le_of_pos hP h2P (e1 ▸ hn2P); rw [e1] at h1
    have h2 := hf.add_le_of_pos hnP h2P (by rw [e2]; exact hP); rw [e2] at h2
    have h3 := hf.add_le_of_pos hP hn2P (e3 ▸ hnP); rw [e3] at h3
    have h4 := hf.add_le_of_pos hnP hn2P (e4 ▸ h2P); rw [e4] at h4
    refine ⟨by linarith, fun heq ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  · have hn2P0 : f (-2 • P) = 0 := le_antisymm (not_lt.mp hn2P) (hf.nonneg (-2 • P))
    have h2 := hf.add_le_of_pos hnP h2P (by rw [e2]; exact hP); rw [e2] at h2
    refine ⟨by linarith, fun heq ↦ False.elim (by linarith)⟩
  · have hnP0 : f (-P) = 0 := le_antisymm (not_lt.mp hnP) (hf.nonneg (-P))
    have h1 := hf.add_le_of_pos hP h2P (e1 ▸ hn2P); rw [e1] at h1
    refine ⟨by linarith, fun heq ↦ False.elim (by linarith)⟩
  · have hnP0 : f (-P) = 0 := le_antisymm (not_lt.mp hnP) (hf.nonneg (-P))
    have hn2P0 : f (-2 • P) = 0 := le_antisymm (not_lt.mp hn2P) (hf.nonneg (-2 • P))
    have h5 := hf.add_le_of_pos hP hP (e5 ▸ h2P); rw [e5] at h5
    refine ⟨by linarith, fun heq ↦ False.elim (by linarith)⟩

end Papers.arxiv_2604_02894
