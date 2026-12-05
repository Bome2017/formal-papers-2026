module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh S. Kadu, Vishnu Tanpure, "Zero
   divisors of Gorenstein Rings", arXiv:2609.36021, https://arxiv.org/abs/2609.36021v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2609_36021.CompressedGraphs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2609_36021.ArtinianProduct
import Papers.arxiv_2609_36021.CoreStructure
import TauCeti.Algebra.DualNumber.Basic

/-!
# Singleton Zero-Divisor Annihilator Classification and Unit-Class Witnesses

This module formalizes the classification of commutative Artinian rings whose nonzero zero-divisor
annihilator classes are singletons (answering the algebraic half of the Anderson–LaGrange question
completely under standard Lean axioms), the Boolean-ring characterization of finite products of
$\mathbb{Z}_2$, and the exact global-versus-zero-divisor annihilator-class distinction on
$\mathbb{Z}_4$ and $\mathbb{Z}_2[X] / (X^2)$:

1. **Boolean rings and annihilator-class transfer**: the idempotence predicate `IsBooleanRing R`,
   compatibility with Mathlib's `BooleanRing` typeclass and ring isomorphisms, proof that every
   annihilator class in a commutative Boolean ring is a singleton, and ring-isomorphism invariance
   of singleton annihilator classes and natural compression isomorphisms.
2. **Target classification family (`IsAndersonLaGrangeArtinianRing`)**: structural properties of
   `Fin n → ZMod 2` ($n \ge 2$), `ZMod 4`, and `DualRingF2` ($\mathbb{Z}_2[X] / (X^2)$, equipped
   with its explicit `ZMod 2`-algebra equivalence `dualRingF2AlgEquiv` to `DualNumber (ZMod 2)`),
   establishing `Nontrivial`, `IsArtinianRing`, `¬ IsField`, singleton annihilator classes on
   `Ring.nonZeroZeroDivisors`, and `IsGraphIso` for `toCompressedVertex`.
3. **Unconditional Artinian singleton classification**: proof under standard Lean axioms that a
   nontrivial non-field commutative Artinian ring $R$ has singleton annihilator classes on
   `Ring.nonZeroZeroDivisors R` (equivalently, `toCompressedVertex R` is a graph isomorphism from
   $\Gamma(R)$ to $\Gamma_E(R)$) if and only if `IsAndersonLaGrangeArtinianRing R` holds, proving
   the cited Anderson–LaGrange classification without external hypotheses.
4. **Boolean-ring formulation for Artinian and finite rings**: equivalence between `IsBooleanRing R`
   and $\exists n \ge 2,\; R \simeq_{+\ast} (\mathrm{Fin}\,n \to \mathbb{Z}_2)$ for finite (and
   general Artinian) nontrivial non-field commutative rings, yielding the Boolean-ring formulation
   of the classification.
5. **Unit-class witnesses and global annihilator-class classification**: verification that
   $\mathrm{ann}\text{-class}(1) = R^\times$ has cardinality $2$ in both `ZMod 4` ($\{1, 3\}$) and
   `DualRingF2` ($\{1, 1 + \bar{X}\}$), while `toCompressedVertex` is a graph isomorphism for both
   rings, together with the sharp theorem that all annihilator classes on $R$ are singletons if and
   only if $R \simeq_{+\ast} (\mathrm{Fin}\,n \to \mathbb{Z}_2)$ for some $n \ge 2$.

## Main declarations

* `Papers.arxiv_2609_36021.IsBooleanRing`,
  `Papers.arxiv_2609_36021.IsBooleanRing.annihilatorClass_subsingleton`,
  `Papers.arxiv_2609_36021.isBooleanRing_iff_exists_ringEquiv_pi_zmod_two`,
  `Papers.arxiv_2609_36021.isBooleanRing_iff_exists_ringEquiv_pi_zmod_two_of_isArtinianRing`.
* `Papers.arxiv_2609_36021.DualRingF2`, `Papers.arxiv_2609_36021.dualRingF2X`,
  `Papers.arxiv_2609_36021.dualRingF2AlgEquiv`,
  `Papers.arxiv_2609_36021.nonZeroZeroDivisors_zmod_four`,
  `Papers.arxiv_2609_36021.nonZeroZeroDivisors_dualRingF2`,
  `Papers.arxiv_2609_36021.IsAndersonLaGrangeArtinianRing`,
  `Papers.arxiv_2609_36021.RingEquiv.isAndersonLaGrangeArtinianRing_iff`,
  `Papers.arxiv_2609_36021.IsAndersonLaGrangeArtinianRing.isGraphIso_toCompressedVertex`.
* `Papers.arxiv_2609_36021.local_singleton_zds_annihilatorClass_classification`,
  `Papers.arxiv_2609_36021.singleton_zds_annihilatorClass_iff_isAndersonLaGrange`,
  `Papers.arxiv_2609_36021.singleton_zds_annihilatorClass_ncard_iff_isAndersonLaGrange`,
  `Papers.arxiv_2609_36021.isGraphIso_toCompressedVertex_iff_isAndersonLaGrange`,
  `Papers.arxiv_2609_36021.singleton_zds_annihilatorClass_tfae`,
  `Papers.arxiv_2609_36021.singleton_zds_annihilatorClass_iff_of_finite`.
* `Papers.arxiv_2609_36021.annihilatorClass_zmod_four_one`,
  `Papers.arxiv_2609_36021.ncard_annihilatorClass_zmod_four_one`,
  `Papers.arxiv_2609_36021.not_forall_annihilatorClass_subsingleton_zmod_four`,
  `Papers.arxiv_2609_36021.annihilatorClass_dualRingF2_one`,
  `Papers.arxiv_2609_36021.ncard_annihilatorClass_dualRingF2_one`,
  `Papers.arxiv_2609_36021.not_forall_annihilatorClass_subsingleton_dualRingF2`,
  `Papers.arxiv_2609_36021.forall_annihilatorClass_subsingleton_iff_exists_ringEquiv_pi_zmod_two`,
  `Papers.arxiv_2609_36021.forall_annihilatorClass_ncard_eq_one_iff_exists_ringEquiv_pi_zmod_two`.

## Source correspondence

* Section 6, Lemma 6.1 and Theorem 6.2 (`\label{thm:mainB}`, implications
  $(4) \Rightarrow (3) \Leftrightarrow (2)$, plus the complete Artinian singleton zero-divisor
  annihilator classification $(3) \Leftrightarrow (4)$ proving the cited Anderson–LaGrange result
  `[ALB, Theorem 2.9 / Corollary 2.10]` under standard Lean axioms):
  `IsAndersonLaGrangeArtinianRing`, `singleton_zds_annihilatorClass_iff_isAndersonLaGrange`,
  `singleton_zds_annihilatorClass_ncard_iff_isAndersonLaGrange`,
  `isGraphIso_toCompressedVertex_iff_isAndersonLaGrange`,
  `singleton_zds_annihilatorClass_tfae`, `singleton_zds_annihilatorClass_iff_of_finite`.
* Section 6, line 748 (Boolean-ring characterization among finite non-field commutative rings):
  `IsBooleanRing`, `isBooleanRing_iff_exists_ringEquiv_pi_zmod_two`,
  `isAndersonLaGrangeArtinianRing_iff_isBooleanRing_or_zmod_four_or_dualRingF2`.

## Formalization Notes

* Section 2, Preliminaries 2.2 defines the annihilator equivalence relation $\approx$ on all of $R$,
  with classes $[a]_E = \{x \in R \mid \mathrm{ann}(x) = \mathrm{ann}(a)\}$
  (`annihilatorClass R a`). In Section 6, Theorem 6.2(3) writes "every
  annihilator class of $R$ is a singleton", whereas the proof invokes Lemma 6.1 (`|[a]_E| = 1` for
  every $a \in Z^*(R)$) and intends singleton annihilator classes on $Z^*(R)$
  (`Ring.nonZeroZeroDivisors R`). On all of $R$, the unit class $[1]_E = R^\times$ has cardinality
  $2$ in both $\mathbb{Z}_4$ (`{1, 3}`) and $\mathbb{Z}_2[x] / (x^2)$ (`{1, 1 + \bar{x}}`), while
  $\eta : \Gamma(R) \to \Gamma_E(R)$ is a graph isomorphism for both rings
  (`annihilatorClass_zmod_four_one`, `ncard_annihilatorClass_zmod_four_one`,
  `ncard_annihilatorClass_dualRingF2_one`, `isGraphIso_toCompressedVertex_zmod_four`,
  `isGraphIso_toCompressedVertex_dualRingF2`). Requiring $|[a]_E| = 1$ for every $a \in R$
  characterizes the Boolean-product subfamily $R \cong \mathbb{Z}_2^n$ ($n \ge 2$) alone
  (`forall_annihilatorClass_subsingleton_iff_exists_ringEquiv_pi_zmod_two`).
-/

public section

namespace Papers.arxiv_2609_36021

universe u v

/-! ### 1. Boolean Rings and Annihilator-Class Transfer Helpers -/

section BooleanRingsAndTransfer

/-- Predicate asserting that every element of a ring `R` is idempotent (`∀ a : R, a * a = a`). -/
@[expose]
def IsBooleanRing (R : Type*) [Ring R] : Prop :=
  ∀ a : R, a * a = a

/-- Definitional unfolding of `IsBooleanRing`. -/
theorem isBooleanRing_def (R : Type*) [Ring R] :
    IsBooleanRing R = ∀ a : R, a * a = a := rfl

/-- Unfolding characterization of `IsBooleanRing`. -/
@[simp, grind =]
theorem isBooleanRing_iff {R : Type*} [Ring R] :
    IsBooleanRing R ↔ ∀ a : R, a * a = a := Iff.rfl

/-- `IsBooleanRing R` holds if and only if every element of `R` satisfies `IsIdempotentElem`. -/
theorem isBooleanRing_iff_isIdempotentElem {R : Type*} [Ring R] :
    IsBooleanRing R ↔ ∀ a : R, IsIdempotentElem a :=
  forall_congr' fun _ ↦ isIdempotentElem_iff.symm

/-- Every Mathlib `BooleanRing` satisfies `IsBooleanRing`. -/
theorem isBooleanRing_of_booleanRing (R : Type*) [BooleanRing R] : IsBooleanRing R :=
  BooleanRing.mul_self

/-- Upgrades `IsBooleanRing R` on a `Ring R` to a bundled `BooleanRing R` structure. -/
@[instance_reducible]
def IsBooleanRing.toBooleanRing {R : Type*} [Ring R] (h : IsBooleanRing R) : BooleanRing R :=
  { ‹Ring R› with isIdempotentElem := by intro a; exact isIdempotentElem_iff.mpr (h a) }

/-- Ring isomorphisms preserve `IsBooleanRing`. -/
theorem RingEquiv.isBooleanRing_iff {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S) :
    IsBooleanRing R ↔ IsBooleanRing S := by
  refine ⟨fun hR s ↦ ?_, fun hS r ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := e.surjective s
    rw [← map_mul, hR r]
  · apply e.injective
    rw [map_mul, hS (e r)]

/-- Unqualified alias of `RingEquiv.isBooleanRing_iff`. -/
theorem isBooleanRing_iff_of_ringEquiv {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S) :
    IsBooleanRing R ↔ IsBooleanRing S :=
  RingEquiv.isBooleanRing_iff e

/-- Every Boolean ring is reduced. -/
theorem IsBooleanRing.isReduced {R : Type*} [Ring R] (hB : IsBooleanRing R) : IsReduced R := by
  refine ⟨fun a ⟨n, hn⟩ ↦ ?_⟩
  have hpow : ∀ m : ℕ, 1 ≤ m → a ^ m = a := fun m hm ↦ by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [pow_succ, ih hk, hB a]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [pow_zero] at hn
    rw [← mul_one a, hn, mul_zero]
  · rw [← hpow n hn_pos, hn]

/-- In any commutative Boolean ring `R`, every annihilator class on `R` is a subsingleton. -/
theorem IsBooleanRing.annihilatorClass_subsingleton {R : Type*} [CommRing R] (hB : IsBooleanRing R)
    (a : R) : (annihilatorClass R a).Subsingleton := by
  intro x hx y hy
  rw [mem_annihilatorClass_iff] at hx hy
  have hxy : elemAnnihilator R x = elemAnnihilator R y := hx.trans hy.symm
  have hx_one_sub : 1 - x ∈ elemAnnihilator R x := by
    rw [mem_elemAnnihilator_iff, mul_sub, mul_one, hB x, sub_self]
  have hy_one_sub : 1 - y ∈ elemAnnihilator R y := by
    rw [mem_elemAnnihilator_iff, mul_sub, mul_one, hB y, sub_self]
  have hyx : y * (1 - x) = 0 := mem_elemAnnihilator_iff.mp (hxy ▸ hx_one_sub)
  have hxy' : x * (1 - y) = 0 := mem_elemAnnihilator_iff.mp (hxy.symm ▸ hy_one_sub)
  have hy_eq : y = y * x := sub_eq_zero.mp (by rwa [mul_sub, mul_one] at hyx)
  have hx_eq : x = x * y := sub_eq_zero.mp (by rwa [mul_sub, mul_one] at hxy')
  rw [hx_eq, mul_comm, ← hy_eq]

/-- In any commutative Boolean ring `R`, every annihilator class of a nonzero zero divisor is a
subsingleton. -/
theorem IsBooleanRing.zds_annihilatorClass_subsingleton {R : Type*} [CommRing R]
    (hB : IsBooleanRing R) (a : Ring.nonZeroZeroDivisors R) :
    (annihilatorClass R a.1).Subsingleton :=
  hB.annihilatorClass_subsingleton a.1

/-- In any commutative Boolean ring `R`, the natural compression map `toCompressedVertex R` is a
graph isomorphism from `SimpleGraph.zeroDivisorGraph R` to `compressedZeroDivisorGraph R`. -/
theorem IsBooleanRing.isGraphIso_toCompressedVertex {R : Type*} [CommRing R]
    (hB : IsBooleanRing R) :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
      (toCompressedVertex R) :=
  isGraphIso_toCompressedVertex_iff_subsingleton.mpr hB.zds_annihilatorClass_subsingleton

/-- Ring equivalences preserve global subsingleton annihilator classes. -/
theorem forall_annihilatorClass_subsingleton_iff_of_ringEquiv {R : Type u} {S : Type v}
    [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    (∀ a : R, (annihilatorClass R a).Subsingleton) ↔
      (∀ b : S, (annihilatorClass S b).Subsingleton) := by
  refine ⟨fun hR b x hx y hy ↦ ?_, fun hS a x hx y hy ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    rw [mem_annihilatorClass_iff, elemAnnihilator_map_eq_iff e] at hx hy
    exact congrArg e (hR a hx hy)
  · apply e.injective
    have hx' : e x ∈ annihilatorClass S (e a) := by
      rwa [mem_annihilatorClass_iff, elemAnnihilator_map_eq_iff e]
    have hy' : e y ∈ annihilatorClass S (e a) := by
      rwa [mem_annihilatorClass_iff, elemAnnihilator_map_eq_iff e]
    exact hS (e a) hx' hy'

/-- Ring equivalences preserve subsingleton annihilator classes on `Ring.nonZeroZeroDivisors`. -/
theorem forall_zds_annihilatorClass_subsingleton_iff_of_ringEquiv {R : Type u} {S : Type v}
    [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    (∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton) ↔
      (∀ b : Ring.nonZeroZeroDivisors S, (annihilatorClass S b.1).Subsingleton) := by
  refine ⟨fun hR b x hx y hy ↦ ?_, fun hS a x hx y hy ↦ ?_⟩
  · obtain ⟨a, ha⟩ := e.zeroDivisorGraphIso.surjective b
    subst ha
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    rw [RingEquiv.zeroDivisorGraphIso_apply, mem_annihilatorClass_iff,
      elemAnnihilator_map_eq_iff e] at hx hy
    exact congrArg e (hR a hx hy)
  · apply e.injective
    have hx' : e x ∈ annihilatorClass S (e.zeroDivisorGraphIso a).1 := by
      rwa [mem_annihilatorClass_iff, RingEquiv.zeroDivisorGraphIso_apply,
        elemAnnihilator_map_eq_iff e]
    have hy' : e y ∈ annihilatorClass S (e.zeroDivisorGraphIso a).1 := by
      rwa [mem_annihilatorClass_iff, RingEquiv.zeroDivisorGraphIso_apply,
        elemAnnihilator_map_eq_iff e]
    exact hS (e.zeroDivisorGraphIso a) hx' hy'

/-- Ring equivalences preserve whether `toCompressedVertex` is a graph isomorphism. -/
theorem isGraphIso_toCompressedVertex_iff_of_ringEquiv {R : Type u} {S : Type v}
    [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
        (toCompressedVertex R) ↔
      IsGraphIso (SimpleGraph.zeroDivisorGraph S) (compressedZeroDivisorGraph S)
        (toCompressedVertex S) := by
  rw [isGraphIso_toCompressedVertex_iff_subsingleton,
    isGraphIso_toCompressedVertex_iff_subsingleton,
    forall_zds_annihilatorClass_subsingleton_iff_of_ringEquiv e]

end BooleanRingsAndTransfer

/-! ### 2. Target Ring Family and Forward Properties -/

section TargetRingFamily

/-! #### 2A. Finite Boolean Products `Fin n → ZMod 2` -/

private lemma zmod_two_dichotomy (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every finite product `Fin n → ZMod 2` is a Boolean ring. -/
theorem isBooleanRing_pi_zmod_two (n : ℕ) : IsBooleanRing (Fin n → ZMod 2) := by
  intro a
  ext i
  rcases zmod_two_dichotomy (a i) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every annihilator class in `Fin n → ZMod 2` (including `0` and `1`) is a subsingleton. -/
theorem annihilatorClass_subsingleton_pi_zmod_two (n : ℕ) (a : Fin n → ZMod 2) :
    (annihilatorClass (Fin n → ZMod 2) a).Subsingleton :=
  (isBooleanRing_pi_zmod_two n).annihilatorClass_subsingleton a

/-- Every annihilator class in `Fin n → ZMod 2` has `Set.ncard = 1`. -/
theorem annihilatorClass_ncard_eq_one_pi_zmod_two (n : ℕ) (a : Fin n → ZMod 2) :
    (annihilatorClass (Fin n → ZMod 2) a).ncard = 1 :=
  annihilatorClass_ncard_eq_one_iff.mpr (annihilatorClass_subsingleton_pi_zmod_two n a)

/-- Every zero-divisor annihilator class in `Fin n → ZMod 2` is a subsingleton. -/
theorem zds_annihilatorClass_subsingleton_pi_zmod_two (n : ℕ)
    (a : Ring.nonZeroZeroDivisors (Fin n → ZMod 2)) :
    (annihilatorClass (Fin n → ZMod 2) a.1).Subsingleton :=
  annihilatorClass_subsingleton_pi_zmod_two n a.1

/-- `toCompressedVertex (Fin n → ZMod 2)` is a graph isomorphism for every `n : ℕ`. -/
theorem isGraphIso_toCompressedVertex_pi_zmod_two (n : ℕ) :
    IsGraphIso (SimpleGraph.zeroDivisorGraph (Fin n → ZMod 2))
      (compressedZeroDivisorGraph (Fin n → ZMod 2))
      (toCompressedVertex (Fin n → ZMod 2)) :=
  (isBooleanRing_pi_zmod_two n).isGraphIso_toCompressedVertex

/-- For `2 ≤ n`, `Fin n → ZMod 2` is nontrivial. -/
theorem nontrivial_pi_zmod_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (Fin n → ZMod 2) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun h ⟨0, by omega⟩)⟩⟩

/-- Every `Fin n → ZMod 2` is an Artinian ring. -/
theorem isArtinianRing_pi_zmod_two (n : ℕ) : IsArtinianRing (Fin n → ZMod 2) :=
  isArtinianRing_iff.mpr isArtinian_of_finite

/-- For `2 ≤ n`, `Fin n → ZMod 2` is not a field. -/
theorem not_isField_pi_zmod_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : ¬ IsField (Fin n → ZMod 2) := by
  intro hF
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have he₀ : (Pi.single i₀ (1 : ZMod 2) : Fin n → ZMod 2) ≠ 0 := fun h ↦ by
    have h01 : (1 : ZMod 2) = 0 := by simpa using congrFun h i₀
    exact absurd h01 (by decide)
  have he₁ : (Pi.single i₁ (1 : ZMod 2) : Fin n → ZMod 2) ≠ 0 := fun h ↦ by
    have h01 : (1 : ZMod 2) = 0 := by simpa using congrFun h i₁
    exact absurd h01 (by decide)
  have hprod : (Pi.single i₁ (1 : ZMod 2) : Fin n → ZMod 2) * Pi.single i₀ 1 = 0 := by
    ext k
    by_cases hk : k = i₁
    · subst hk; simp [Pi.single_eq_of_ne hne.symm]
    · simp [Pi.single_eq_of_ne hk]
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel he₀
  have h0 : (Pi.single i₁ (1 : ZMod 2) : Fin n → ZMod 2) * (Pi.single i₀ 1 * u) =
      Pi.single i₁ 1 * 1 := congrArg (Pi.single i₁ (1 : ZMod 2) * ·) hu
  rw [← mul_assoc, hprod, zero_mul, mul_one] at h0
  exact he₁ h0.symm

/-! #### 2B. The Ring `ZMod 4` -/

private lemma zmod_four_dichotomy (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have h : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  exact h x

/-- `ZMod 4` is nontrivial. -/
theorem nontrivial_zmod_four : Nontrivial (ZMod 4) := inferInstance

/-- `ZMod 4` is a local ring. -/
theorem isLocalRing_zmod_four : IsLocalRing (ZMod 4) := by
  have hsq : ∀ a : ZMod 4, a * a = 1 ∨ (1 - a) * (1 - a) = 1 := by decide
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
    (hsq a).imp (IsUnit.of_mul_eq_one a) (IsUnit.of_mul_eq_one (1 - a))

/-- `ZMod 4` is an Artinian ring. -/
theorem isArtinianRing_zmod_four : IsArtinianRing (ZMod 4) :=
  IsArtinianRing.of_finite (ZMod 4) (ZMod 4)

/-- `ZMod 4` is not a field. -/
theorem not_isField_zmod_four : ¬ IsField (ZMod 4) := by
  intro hF
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel (by decide : (2 : ZMod 4) ≠ 0)
  have h0 : (2 : ZMod 4) * (2 * u) = 2 * 1 := congrArg ((2 : ZMod 4) * ·) hu
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  rw [← mul_assoc, h22, zero_mul, mul_one] at h0
  exact absurd h0 (by decide)

/-- `ZMod 4` is not a Boolean ring. -/
theorem not_isBooleanRing_zmod_four : ¬ IsBooleanRing (ZMod 4) := by
  intro hB
  exact absurd (hB 2) (by decide)

/-- The set of nonzero zero divisors of `ZMod 4` is the singleton `{2}`. -/
theorem nonZeroZeroDivisors_zmod_four :
    Ring.nonZeroZeroDivisors (ZMod 4) = {2} := by
  ext x
  rw [Ring.mem_nonZeroZeroDivisors_iff, Set.mem_singleton_iff]
  rcases zmod_four_dichotomy x with rfl | rfl | rfl | rfl
  · exact ⟨fun ⟨h0, _⟩ ↦ False.elim (h0 rfl), fun h ↦ absurd h (by decide)⟩
  · refine ⟨fun ⟨_, y, hy0, hmul⟩ ↦ False.elim (hy0 ?_), fun h ↦ absurd h (by decide)⟩
    rwa [one_mul] at hmul
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, 2, by decide, by decide⟩⟩
  · refine ⟨fun ⟨_, y, hy0, hmul⟩ ↦ False.elim (hy0 ?_), fun h ↦ absurd h (by decide)⟩
    have h1 := congrArg ((3 : ZMod 4) * ·) hmul
    have h33 : (3 : ZMod 4) * 3 = 1 := by decide
    rwa [← mul_assoc, h33, one_mul, mul_zero] at h1

/-- Every zero-divisor annihilator class in `ZMod 4` is a subsingleton. -/
theorem zds_annihilatorClass_subsingleton_zmod_four (a : Ring.nonZeroZeroDivisors (ZMod 4)) :
    (annihilatorClass (ZMod 4) a.1).Subsingleton := by
  intro x hx y hy
  have hx2 : x ∈ Ring.nonZeroZeroDivisors (ZMod 4) :=
    annihilatorClass_subset_nonZeroZeroDivisors a.2 hx
  have hy2 : y ∈ Ring.nonZeroZeroDivisors (ZMod 4) :=
    annihilatorClass_subset_nonZeroZeroDivisors a.2 hy
  rw [nonZeroZeroDivisors_zmod_four, Set.mem_singleton_iff] at hx2 hy2
  exact hx2.trans hy2.symm

/-- Every zero-divisor annihilator class in `ZMod 4` has `Set.ncard = 1`. -/
theorem zds_annihilatorClass_ncard_eq_one_zmod_four (a : Ring.nonZeroZeroDivisors (ZMod 4)) :
    (annihilatorClass (ZMod 4) a.1).ncard = 1 :=
  annihilatorClass_ncard_eq_one_iff.mpr (zds_annihilatorClass_subsingleton_zmod_four a)

/-- `toCompressedVertex (ZMod 4)` is a graph isomorphism from
`SimpleGraph.zeroDivisorGraph (ZMod 4)` to `compressedZeroDivisorGraph (ZMod 4)`. -/
theorem isGraphIso_toCompressedVertex_zmod_four :
    IsGraphIso (SimpleGraph.zeroDivisorGraph (ZMod 4)) (compressedZeroDivisorGraph (ZMod 4))
      (toCompressedVertex (ZMod 4)) :=
  isGraphIso_toCompressedVertex_iff_subsingleton.mpr zds_annihilatorClass_subsingleton_zmod_four

/-! #### 2C. The Quotient Ring `DualRingF2` ($\mathbb{Z}_2[X] / (X^2)$) -/

/-- The dual-number quotient ring $\mathbb{Z}_2[X] / (X^2)$. -/
abbrev DualRingF2 : Type :=
  Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}

/-- Definitional unfolding of `DualRingF2`. -/
theorem dualRingF2_def :
    DualRingF2 =
      (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) := rfl

/-- The nilpotent generator $\bar{X}$ in `DualRingF2`. -/
@[expose]
noncomputable def dualRingF2X : DualRingF2 :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) Polynomial.X

/-- Definitional unfolding of `dualRingF2X`. -/
theorem dualRingF2X_def :
    dualRingF2X =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) Polynomial.X := rfl

/-- In `DualRingF2`, `dualRingF2X ^ 2 = 0`. -/
theorem dualRingF2X_sq : dualRingF2X ^ 2 = 0 := by
  rw [dualRingF2X_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- In `DualRingF2`, `dualRingF2X * dualRingF2X = 0`. -/
theorem dualRingF2X_mul_self : dualRingF2X * dualRingF2X = 0 := by
  simpa [sq] using dualRingF2X_sq

private noncomputable def dualRingF2ToDualNumberHom :
    DualRingF2 →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})
    (Polynomial.aeval (DualNumber.eps : DualNumber (ZMod 2)))
    (by
      have hle : Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2} ≤
          RingHom.ker (Polynomial.aeval (DualNumber.eps : DualNumber (ZMod 2))).toRingHom := by
        rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        change Polynomial.aeval (DualNumber.eps : DualNumber (ZMod 2)) (Polynomial.X ^ 2) = 0
        rw [map_pow, Polynomial.aeval_X, DualNumber.eps_pow_two]
      exact fun _ hp ↦ RingHom.mem_ker.mp (hle hp))

private noncomputable def dualNumberToDualRingF2Hom :
    DualNumber (ZMod 2) →ₐ[ZMod 2] DualRingF2 :=
  DualNumber.lift ⟨(Algebra.ofId (ZMod 2) DualRingF2, dualRingF2X),
    dualRingF2X_mul_self, fun _ ↦ Commute.all _ _⟩

/-- Canonical `ZMod 2`-algebra isomorphism identifying `DualRingF2` with `DualNumber (ZMod 2)`. -/
noncomputable def dualRingF2AlgEquiv : DualRingF2 ≃ₐ[ZMod 2] DualNumber (ZMod 2) :=
  AlgEquiv.ofAlgHom dualRingF2ToDualNumberHom dualNumberToDualRingF2Hom
    (by
      apply DualNumber.algHom_ext
      change dualRingF2ToDualNumberHom (dualNumberToDualRingF2Hom DualNumber.eps) = DualNumber.eps
      have heps : dualNumberToDualRingF2Hom DualNumber.eps = dualRingF2X :=
        DualNumber.lift_apply_eps _
      rw [heps, dualRingF2ToDualNumberHom, dualRingF2X_def, Ideal.Quotient.liftₐ_apply]
      exact Polynomial.aeval_X (DualNumber.eps : DualNumber (ZMod 2)))
    (by
      ext q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      let mkA : Polynomial (ZMod 2) →ₐ[ZMod 2] DualRingF2 :=
        Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})
      have hcomp :
          (dualNumberToDualRingF2Hom.comp dualRingF2ToDualNumberHom).comp mkA = mkA := by
        apply Polynomial.algHom_ext
        change dualNumberToDualRingF2Hom (dualRingF2ToDualNumberHom dualRingF2X) = dualRingF2X
        have hX : dualRingF2ToDualNumberHom dualRingF2X = DualNumber.eps := by
          rw [dualRingF2ToDualNumberHom, dualRingF2X_def, Ideal.Quotient.liftₐ_apply]
          exact Polynomial.aeval_X (DualNumber.eps : DualNumber (ZMod 2))
        rw [hX]
        exact DualNumber.lift_apply_eps _
      exact congrArg (fun f : Polynomial (ZMod 2) →ₐ[ZMod 2] DualRingF2 ↦ f p) hcomp)

/-- Evaluation of `dualRingF2AlgEquiv` at `dualRingF2X` is `DualNumber.eps`. -/
theorem dualRingF2AlgEquiv_X :
    dualRingF2AlgEquiv dualRingF2X = DualNumber.eps := by
  change dualRingF2ToDualNumberHom dualRingF2X = DualNumber.eps
  rw [dualRingF2ToDualNumberHom, dualRingF2X_def, Ideal.Quotient.liftₐ_apply]
  exact Polynomial.aeval_X (DualNumber.eps : DualNumber (ZMod 2))

/-- Inverse evaluation of `dualRingF2AlgEquiv` at `DualNumber.eps` is `dualRingF2X`. -/
theorem dualRingF2AlgEquiv_symm_eps :
    dualRingF2AlgEquiv.symm DualNumber.eps = dualRingF2X := by
  apply dualRingF2AlgEquiv.injective
  rw [dualRingF2AlgEquiv.apply_symm_apply, dualRingF2AlgEquiv_X]

/-- In `DualRingF2`, `dualRingF2X ≠ 0`. -/
theorem dualRingF2X_ne_zero : dualRingF2X ≠ 0 := by
  intro h0
  have heps := congrArg dualRingF2AlgEquiv h0
  rw [dualRingF2AlgEquiv_X, map_zero] at heps
  exact DualNumber.eps_ne_zero heps

private noncomputable def dualRingF2EquivFun : DualRingF2 ≃ (Fin 2 → ZMod 2) :=
  (dualRingF2AlgEquiv.toLinearEquiv.trans (TauCeti.dualNumberBasis (ZMod 2)).equivFun).toEquiv

/-- `DualRingF2` is a finite type. -/
theorem finite_dualRingF2 : Finite DualRingF2 :=
  Finite.of_equiv (Fin 2 → ZMod 2) dualRingF2EquivFun.symm

/-- `DualRingF2` has cardinality `4`. -/
theorem natCard_dualRingF2 : Nat.card DualRingF2 = 4 := by
  rw [Nat.card_congr dualRingF2EquivFun, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  rfl

/-- `DualRingF2` is nontrivial. -/
theorem nontrivial_dualRingF2 : Nontrivial DualRingF2 :=
  ⟨⟨0, dualRingF2X, dualRingF2X_ne_zero.symm⟩⟩

/-- `DualRingF2` is a local ring. -/
theorem isLocalRing_dualRingF2 : IsLocalRing DualRingF2 :=
  dualRingF2AlgEquiv.toRingEquiv.symm.isLocalRing

/-- `DualRingF2` is an Artinian ring. -/
theorem isArtinianRing_dualRingF2 : IsArtinianRing DualRingF2 :=
  dualRingF2AlgEquiv.symm.toRingEquiv.isArtinianRing

/-- `DualRingF2` is not reduced. -/
theorem not_isReduced_dualRingF2 : ¬ IsReduced DualRingF2 :=
  fun hR ↦ dualRingF2X_ne_zero (hR.eq_zero dualRingF2X ⟨2, dualRingF2X_sq⟩)

/-- `DualRingF2` is not a field. -/
theorem not_isField_dualRingF2 : ¬ IsField DualRingF2 :=
  fun hF ↦ DualNumber.not_isField (dualRingF2AlgEquiv.symm.toRingEquiv.toMulEquiv.isField hF)

/-- `DualRingF2` is not a Boolean ring. -/
theorem not_isBooleanRing_dualRingF2 : ¬ IsBooleanRing DualRingF2 :=
  fun hB ↦ not_isReduced_dualRingF2 hB.isReduced

private lemma dualRingF2_four_elements (q : DualRingF2) :
    q = 0 ∨ q = 1 ∨ q = dualRingF2X ∨ q = 1 + dualRingF2X := by
  let z := dualRingF2AlgEquiv q
  have hq : q = algebraMap (ZMod 2) DualRingF2 z.fst +
      algebraMap (ZMod 2) DualRingF2 z.snd * dualRingF2X := by
    calc q = dualRingF2AlgEquiv.symm.toAlgHom z := (dualRingF2AlgEquiv.symm_apply_apply q).symm
      _ = dualRingF2AlgEquiv.symm.toAlgHom (TrivSqZeroExt.inl z.fst) +
            dualRingF2AlgEquiv.symm.toAlgHom (TrivSqZeroExt.inl z.snd) *
              dualRingF2AlgEquiv.symm.toAlgHom DualNumber.eps :=
          AlgHom.apply_dualNumber dualRingF2AlgEquiv.symm.toAlgHom z
      _ = algebraMap (ZMod 2) DualRingF2 z.fst +
            algebraMap (ZMod 2) DualRingF2 z.snd * dualRingF2X := by
          have hc1 : dualRingF2AlgEquiv.symm.toAlgHom (TrivSqZeroExt.inl z.fst) =
              algebraMap (ZMod 2) DualRingF2 z.fst :=
            dualRingF2AlgEquiv.symm.toAlgHom.commutes z.fst
          have hc2 : dualRingF2AlgEquiv.symm.toAlgHom (TrivSqZeroExt.inl z.snd) =
              algebraMap (ZMod 2) DualRingF2 z.snd :=
            dualRingF2AlgEquiv.symm.toAlgHom.commutes z.snd
          rw [hc1, hc2]
          congr 2
          exact dualRingF2AlgEquiv_symm_eps
  rcases zmod_two_dichotomy z.fst with hf0 | hf1 <;>
    rcases zmod_two_dichotomy z.snd with hs0 | hs1
  · left; rw [hq, hf0, hs0]; simp
  · right; right; left; rw [hq, hf0, hs1]; simp
  · right; left; rw [hq, hf1, hs0]; simp
  · right; right; right; rw [hq, hf1, hs1]; simp

private lemma dualRingF2_one_add_X_mul_self :
    (1 + dualRingF2X) * (1 + dualRingF2X) = 1 := by
  have h2 : (1 : DualRingF2) + 1 = 0 := by
    rw [← map_one (algebraMap (ZMod 2) DualRingF2), ← map_add,
      show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  calc (1 + dualRingF2X) * (1 + dualRingF2X)
      = 1 + (1 + 1) * dualRingF2X + dualRingF2X * dualRingF2X := by ring
    _ = 1 := by rw [h2, zero_mul, add_zero, dualRingF2X_mul_self, add_zero]

/-- The set of nonzero zero divisors of `DualRingF2` is `{dualRingF2X}`. -/
theorem nonZeroZeroDivisors_dualRingF2 :
    Ring.nonZeroZeroDivisors DualRingF2 = {dualRingF2X} := by
  have _ : Nontrivial DualRingF2 := nontrivial_dualRingF2
  ext q
  rw [Ring.mem_nonZeroZeroDivisors_iff, Set.mem_singleton_iff]
  rcases dualRingF2_four_elements q with rfl | rfl | rfl | rfl
  · exact ⟨fun ⟨h0, _⟩ ↦ False.elim (h0 rfl), fun h ↦ False.elim (dualRingF2X_ne_zero h.symm)⟩
  · refine ⟨fun ⟨_, y, hy0, hmul⟩ ↦ False.elim (hy0 (by rwa [one_mul] at hmul)), fun h1X ↦ ?_⟩
    have hf := congrArg (fun z ↦ (dualRingF2AlgEquiv z).fst) h1X
    rw [map_one, dualRingF2AlgEquiv_X] at hf
    exact absurd hf (by decide)
  · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨dualRingF2X_ne_zero, dualRingF2X, dualRingF2X_ne_zero,
      dualRingF2X_mul_self⟩⟩
  · refine ⟨fun ⟨_, y, hy0, hmul⟩ ↦ False.elim (hy0 ?_), fun hsum ↦ ?_⟩
    · have hu : IsUnit (1 + dualRingF2X) :=
        IsUnit.of_mul_eq_one (1 + dualRingF2X) dualRingF2_one_add_X_mul_self
      exact hu.mul_right_eq_zero.mp hmul
    · exact False.elim (one_ne_zero (add_eq_right.mp hsum))

/-- Every zero-divisor annihilator class in `DualRingF2` is a subsingleton. -/
theorem zds_annihilatorClass_subsingleton_dualRingF2 (a : Ring.nonZeroZeroDivisors DualRingF2) :
    (annihilatorClass DualRingF2 a.1).Subsingleton := by
  intro x hx y hy
  have hxX : x ∈ Ring.nonZeroZeroDivisors DualRingF2 :=
    annihilatorClass_subset_nonZeroZeroDivisors a.2 hx
  have hyX : y ∈ Ring.nonZeroZeroDivisors DualRingF2 :=
    annihilatorClass_subset_nonZeroZeroDivisors a.2 hy
  rw [nonZeroZeroDivisors_dualRingF2, Set.mem_singleton_iff] at hxX hyX
  exact hxX.trans hyX.symm

/-- Every zero-divisor annihilator class in `DualRingF2` has `Set.ncard = 1`. -/
theorem zds_annihilatorClass_ncard_eq_one_dualRingF2 (a : Ring.nonZeroZeroDivisors DualRingF2) :
    (annihilatorClass DualRingF2 a.1).ncard = 1 :=
  annihilatorClass_ncard_eq_one_iff.mpr (zds_annihilatorClass_subsingleton_dualRingF2 a)

/-- `toCompressedVertex DualRingF2` is a graph isomorphism from
`SimpleGraph.zeroDivisorGraph DualRingF2` to `compressedZeroDivisorGraph DualRingF2`. -/
theorem isGraphIso_toCompressedVertex_dualRingF2 :
    IsGraphIso (SimpleGraph.zeroDivisorGraph DualRingF2) (compressedZeroDivisorGraph DualRingF2)
      (toCompressedVertex DualRingF2) :=
  isGraphIso_toCompressedVertex_iff_subsingleton.mpr zds_annihilatorClass_subsingleton_dualRingF2

/-! #### 2D. The Anderson–LaGrange Artinian Classification Family -/

/-- Predicate asserting that a commutative ring `R` belongs to the three-family classification:
`R ≃+* (Fin n → ZMod 2)` for some `n ≥ 2`, `R ≃+* ZMod 4`, or
`R ≃+* (ZMod 2)[X] / (X^2)`. -/
@[expose]
def IsAndersonLaGrangeArtinianRing (R : Type u) [CommRing R] : Prop :=
  (∃ n : ℕ, 2 ≤ n ∧ Nonempty (R ≃+* (Fin n → ZMod 2))) ∨
    Nonempty (R ≃+* ZMod 4) ∨
    Nonempty
      (R ≃+* (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}))

/-- Definitional unfolding of `IsAndersonLaGrangeArtinianRing`. -/
theorem isAndersonLaGrangeArtinianRing_def (R : Type u) [CommRing R] :
    IsAndersonLaGrangeArtinianRing R =
      ((∃ n : ℕ, 2 ≤ n ∧ Nonempty (R ≃+* (Fin n → ZMod 2))) ∨
        Nonempty (R ≃+* ZMod 4) ∨
        Nonempty
          (R ≃+* (Polynomial (ZMod 2) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}))) := rfl

/-- Unfolding characterization of `IsAndersonLaGrangeArtinianRing`. -/
@[simp, grind =]
theorem isAndersonLaGrangeArtinianRing_iff {R : Type u} [CommRing R] :
    IsAndersonLaGrangeArtinianRing R ↔
      (∃ n : ℕ, 2 ≤ n ∧ Nonempty (R ≃+* (Fin n → ZMod 2))) ∨
        Nonempty (R ≃+* ZMod 4) ∨
        Nonempty
          (R ≃+* (Polynomial (ZMod 2) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})) := Iff.rfl

/-- Ring equivalences preserve `IsAndersonLaGrangeArtinianRing`. -/
theorem RingEquiv.isAndersonLaGrangeArtinianRing_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsAndersonLaGrangeArtinianRing R ↔ IsAndersonLaGrangeArtinianRing S := by
  rw [Papers.arxiv_2609_36021.isAndersonLaGrangeArtinianRing_iff,
    Papers.arxiv_2609_36021.isAndersonLaGrangeArtinianRing_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨n, hn, ⟨f⟩⟩ | h4 | hD)
    · exact Or.inl ⟨n, hn, ⟨e.symm.trans f⟩⟩
    · obtain ⟨f⟩ := h4
      exact Or.inr (Or.inl ⟨e.symm.trans f⟩)
    · obtain ⟨f⟩ := hD
      exact Or.inr (Or.inr ⟨e.symm.trans f⟩)
  · rintro (⟨n, hn, ⟨f⟩⟩ | h4 | hD)
    · exact Or.inl ⟨n, hn, ⟨e.trans f⟩⟩
    · obtain ⟨f⟩ := h4
      exact Or.inr (Or.inl ⟨e.trans f⟩)
    · obtain ⟨f⟩ := hD
      exact Or.inr (Or.inr ⟨e.trans f⟩)

/-- Unqualified alias of `RingEquiv.isAndersonLaGrangeArtinianRing_iff`. -/
theorem isAndersonLaGrangeArtinianRing_iff_of_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsAndersonLaGrangeArtinianRing R ↔ IsAndersonLaGrangeArtinianRing S :=
  RingEquiv.isAndersonLaGrangeArtinianRing_iff e

/-- Every ring satisfying `IsAndersonLaGrangeArtinianRing` is nontrivial. -/
theorem IsAndersonLaGrangeArtinianRing.nontrivial {R : Type u} [CommRing R]
    (h : IsAndersonLaGrangeArtinianRing R) : Nontrivial R := by
  rcases isAndersonLaGrangeArtinianRing_iff.mp h with ⟨n, hn, ⟨e⟩⟩ | h4 | hD
  · have _ : Nontrivial (Fin n → ZMod 2) := nontrivial_pi_zmod_two_of_two_le hn
    exact e.toEquiv.nontrivial
  · obtain ⟨e⟩ := h4
    exact e.toEquiv.nontrivial
  · obtain ⟨e⟩ := hD
    have _ : Nontrivial DualRingF2 := nontrivial_dualRingF2
    exact e.toEquiv.nontrivial

/-- Every ring satisfying `IsAndersonLaGrangeArtinianRing` is finite. -/
theorem IsAndersonLaGrangeArtinianRing.finite {R : Type u} [CommRing R]
    (h : IsAndersonLaGrangeArtinianRing R) : Finite R := by
  rcases isAndersonLaGrangeArtinianRing_iff.mp h with ⟨_, _, ⟨e⟩⟩ | h4 | hD
  · exact Finite.of_equiv _ e.symm.toEquiv
  · obtain ⟨e⟩ := h4
    exact Finite.of_equiv _ e.symm.toEquiv
  · obtain ⟨e⟩ := hD
    have _ : Finite DualRingF2 := finite_dualRingF2
    exact Finite.of_equiv _ e.symm.toEquiv

/-- Every ring satisfying `IsAndersonLaGrangeArtinianRing` is Artinian. -/
theorem IsAndersonLaGrangeArtinianRing.isArtinianRing {R : Type u} [CommRing R]
    (h : IsAndersonLaGrangeArtinianRing R) : IsArtinianRing R := by
  have _ : Finite R := h.finite
  exact isArtinianRing_iff.mpr isArtinian_of_finite

/-- No ring satisfying `IsAndersonLaGrangeArtinianRing` is a field. -/
theorem IsAndersonLaGrangeArtinianRing.not_isField {R : Type u} [CommRing R]
    (h : IsAndersonLaGrangeArtinianRing R) : ¬ IsField R := by
  rcases isAndersonLaGrangeArtinianRing_iff.mp h with ⟨n, hn, ⟨e⟩⟩ | h4 | hD
  · exact fun hF ↦ not_isField_pi_zmod_two_of_two_le hn (e.symm.toMulEquiv.isField hF)
  · obtain ⟨e⟩ := h4
    exact fun hF ↦ not_isField_zmod_four (e.symm.toMulEquiv.isField hF)
  · obtain ⟨e⟩ := hD
    exact fun hF ↦ not_isField_dualRingF2 (e.symm.toMulEquiv.isField hF)

/-- Every ring satisfying `IsAndersonLaGrangeArtinianRing` has subsingleton annihilator classes on
`Ring.nonZeroZeroDivisors R`. -/
theorem IsAndersonLaGrangeArtinianRing.zds_annihilatorClass_subsingleton {R : Type u}
    [CommRing R] (h : IsAndersonLaGrangeArtinianRing R) :
    ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton := by
  rcases isAndersonLaGrangeArtinianRing_iff.mp h with ⟨n, _, ⟨e⟩⟩ | h4 | hD
  · exact (forall_zds_annihilatorClass_subsingleton_iff_of_ringEquiv e).mpr
      (zds_annihilatorClass_subsingleton_pi_zmod_two n)
  · obtain ⟨e⟩ := h4
    exact (forall_zds_annihilatorClass_subsingleton_iff_of_ringEquiv e).mpr
      zds_annihilatorClass_subsingleton_zmod_four
  · obtain ⟨e⟩ := hD
    exact (forall_zds_annihilatorClass_subsingleton_iff_of_ringEquiv e).mpr
      zds_annihilatorClass_subsingleton_dualRingF2

/-- Every ring satisfying `IsAndersonLaGrangeArtinianRing` has singleton (`Set.ncard = 1`)
annihilator classes on `Ring.nonZeroZeroDivisors R`. -/
theorem IsAndersonLaGrangeArtinianRing.zds_annihilatorClass_ncard_eq_one {R : Type u}
    [CommRing R] (h : IsAndersonLaGrangeArtinianRing R)
    (a : Ring.nonZeroZeroDivisors R) : (annihilatorClass R a.1).ncard = 1 :=
  annihilatorClass_ncard_eq_one_iff.mpr (h.zds_annihilatorClass_subsingleton a)

/-- For every ring satisfying `IsAndersonLaGrangeArtinianRing`, `toCompressedVertex R` is a graph
isomorphism from `SimpleGraph.zeroDivisorGraph R` to `compressedZeroDivisorGraph R`. -/
theorem IsAndersonLaGrangeArtinianRing.isGraphIso_toCompressedVertex {R : Type u} [CommRing R]
    (h : IsAndersonLaGrangeArtinianRing R) :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
      (toCompressedVertex R) :=
  isGraphIso_toCompressedVertex_iff_subsingleton.mpr h.zds_annihilatorClass_subsingleton

/-- Combined forward package for `IsAndersonLaGrangeArtinianRing R`. -/
theorem
    IsAndersonLaGrangeArtinianRing.nontrivial_and_isArtinianRing_and_not_isField_and_subsingleton
    {R : Type u} [CommRing R] (h : IsAndersonLaGrangeArtinianRing R) :
    Nontrivial R ∧ IsArtinianRing R ∧ ¬ IsField R ∧
      ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton :=
  ⟨h.nontrivial, h.isArtinianRing, h.not_isField, h.zds_annihilatorClass_subsingleton⟩

end TargetRingFamily

/-! ### 3. Unconditional Anderson–LaGrange Singleton Annihilator Classification -/

section SingletonClassificationProof

private lemma local_isUnit_one_add_of_mem_maximalIdeal {S : Type u} [CommRing S] [IsLocalRing S]
    {m : S} (hm : m ∈ IsLocalRing.maximalIdeal S) : IsUnit (1 + m) := by
  by_contra hnu
  have hmem : 1 + m ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalRing.mem_maximalIdeal (1 + m)).mpr (mem_nonunits_iff.mpr hnu)
  have h1 : (1 : S) ∈ IsLocalRing.maximalIdeal S := by
    simpa using Ideal.sub_mem _ hmem hm
  exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private lemma charP_four_of_two_ne_three_ne_four_eq_zero {S : Type u} [CommRing S] [Nontrivial S]
    (h2 : ((2 : ℕ) : S) ≠ 0) (h3 : ((3 : ℕ) : S) ≠ 0) (h4 : ((4 : ℕ) : S) = 0) : CharP S 4 := by
  refine ⟨fun x ↦ ?_⟩
  have hx : (x : S) = ((x % 4 : ℕ) : S) := by
    conv_lhs => rw [← Nat.div_add_mod x 4]
    rw [Nat.cast_add, Nat.cast_mul, h4, zero_mul, zero_add]
  rw [hx]
  have hlt : x % 4 < 4 := Nat.mod_lt x (by omega)
  interval_cases hmod : x % 4
  · exact ⟨fun _ ↦ Nat.dvd_of_mod_eq_zero hmod, fun _ ↦ Nat.cast_zero⟩
  · exact ⟨fun h ↦ False.elim (one_ne_zero (by rwa [Nat.cast_one] at h)), fun hdvd ↦ by omega⟩
  · exact ⟨fun h ↦ False.elim (h2 h), fun hdvd ↦ by omega⟩
  · exact ⟨fun h ↦ False.elim (h3 h), fun hdvd ↦ by omega⟩

private lemma charP_two_of_two_eq_zero {S : Type u} [CommRing S] [Nontrivial S]
    (h2 : ((2 : ℕ) : S) = 0) : CharP S 2 := by
  refine ⟨fun x ↦ ?_⟩
  have hx : (x : S) = ((x % 2 : ℕ) : S) := by
    conv_lhs => rw [← Nat.div_add_mod x 2]
    rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
  rw [hx]
  have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
  interval_cases hmod : x % 2
  · exact ⟨fun _ ↦ Nat.dvd_of_mod_eq_zero hmod, fun _ ↦ Nat.cast_zero⟩
  · exact ⟨fun h ↦ False.elim (one_ne_zero (by rwa [Nat.cast_one] at h)), fun hdvd ↦ by omega⟩

/-- **Local singleton zero-divisor annihilator classification**: a non-reduced commutative Artinian
local ring `S` whose nonzero zero-divisor annihilator classes are subsingletons is ring-isomorphic
to `ZMod 4` or `DualRingF2` ($\mathbb{Z}_2[X] / (X^2)$). -/
theorem local_singleton_zds_annihilatorClass_classification
    (S : Type u) [CommRing S] [IsLocalRing S] [IsArtinianRing S] (hNR : ¬ IsReduced S)
    (hSing : ∀ a : Ring.nonZeroZeroDivisors S, (annihilatorClass S a.1).Subsingleton) :
    Nonempty (S ≃+* ZMod 4) ∨
      Nonempty
        (S ≃+* (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})) := by
  obtain ⟨s, hs_soc, hs_ne⟩ := exists_mem_localSocle_ne_zero (R := S)
  have hs_max : s ∈ IsLocalRing.maximalIdeal S := localSocle_le_maximalIdeal hNR hs_soc
  have hs_sq : s * s = 0 := mem_localSocle_iff.mp hs_soc s hs_max
  have hs_zd : s ∈ Ring.nonZeroZeroDivisors S := by
    rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]; exact ⟨hs_max, hs_ne⟩
  have hsoc_dich : ∀ t ∈ localSocle S, t = 0 ∨ t = s := fun t ht ↦ by
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · right
      have ht_ann : elemAnnihilator S t = IsLocalRing.maximalIdeal S := by
        rw [elemAnnihilator_def]
        exact annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨ht, ht0⟩
      have hs_ann : elemAnnihilator S s = IsLocalRing.maximalIdeal S := by
        rw [elemAnnihilator_def]
        exact annihilator_span_singleton_eq_maximalIdeal_iff.mpr ⟨hs_soc, hs_ne⟩
      exact hSing ⟨s, hs_zd⟩ (mem_annihilatorClass_iff.mpr (ht_ann.trans hs_ann.symm))
        (self_mem_annihilatorClass S s)
  have hunit_mul : ∀ {u a : S}, IsUnit u → a ∈ IsLocalRing.maximalIdeal S → a ≠ 0 → u * a = a :=
    fun {u a} hu ha_max ha_ne ↦ by
      have ha_zd : a ∈ Ring.nonZeroZeroDivisors S := by
        rw [nonZeroZeroDivisors_eq_maximalIdeal_diff_zero]; exact ⟨ha_max, ha_ne⟩
      exact hSing ⟨a, ha_zd⟩
        (mem_annihilatorClass_iff.mpr (elemAnnihilator_mul_of_isUnit hu a))
        (self_mem_annihilatorClass S a)
  have hmax_dich : ∀ a ∈ IsLocalRing.maximalIdeal S, a = 0 ∨ a = s := fun a ha_max ↦ by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · refine hsoc_dich a (mem_localSocle_iff.mpr fun b hb_max ↦ ?_)
      have hu : IsUnit (1 + b) := local_isUnit_one_add_of_mem_maximalIdeal hb_max
      have heq : (1 + b) * a = a := hunit_mul hu ha_max ha0
      rw [add_mul, one_mul] at heq
      exact add_eq_left.mp heq
  have hcarrier : ∀ x : S, x = 0 ∨ x = 1 ∨ x = s ∨ x = 1 + s := fun x ↦ by
    by_cases hx_max : x ∈ IsLocalRing.maximalIdeal S
    · rcases hmax_dich x hx_max with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl hxs))
    · have hxu : IsUnit x :=
        Classical.not_not.mp (mt mem_nonunits_iff.mpr (mt (IsLocalRing.mem_maximalIdeal x).mpr
          hx_max))
      have hxs : x * s = s := hunit_mul hxu hs_max hs_ne
      have hsub_mul : (x - 1) * s = 0 := by rw [sub_mul, one_mul, hxs, sub_self]
      have hsub_nu : ¬ IsUnit (x - 1) := fun hu ↦ hs_ne (hu.mul_right_eq_zero.mp hsub_mul)
      have hsub_max : x - 1 ∈ IsLocalRing.maximalIdeal S :=
        (IsLocalRing.mem_maximalIdeal (x - 1)).mpr (mem_nonunits_iff.mpr hsub_nu)
      rcases hmax_dich (x - 1) hsub_max with h0 | hs'
      · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
      · refine Or.inr (Or.inr (Or.inr ?_))
        calc x = 1 + (x - 1) := by ring
          _ = 1 + s := by rw [hs']
  have htwo_nu : ¬ IsUnit ((1 : S) + 1) := fun hu ↦ by
    have h2s : ((1 : S) + 1) * s = s := hunit_mul hu hs_max hs_ne
    rw [add_mul, one_mul] at h2s
    exact hs_ne (add_eq_left.mp h2s)
  have htwo_max : (1 : S) + 1 ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalRing.mem_maximalIdeal (1 + 1)).mpr (mem_nonunits_iff.mpr htwo_nu)
  rcases hmax_dich (1 + 1) htwo_max with htwo0 | htwos
  · right
    have h2_zero : ((2 : ℕ) : S) = 0 := by
      rw [Nat.cast_two, ← one_add_one_eq_two]
      exact htwo0
    have _ : CharP S 2 := charP_two_of_two_eq_zero h2_zero
    let f0 : ZMod 2 →+* S := ZMod.castHom (dvd_refl 2) S
    let ψ : DualNumber (ZMod 2) →+* S :=
      { toFun := fun z ↦ f0 z.fst + f0 z.snd * s
        map_zero' := by simp
        map_one' := by simp
        map_add' := fun x y ↦ by
          change f0 (x.fst + y.fst) + f0 (x.snd + y.snd) * s = _
          rw [map_add, map_add]
          ring
        map_mul' := fun x y ↦ by
          change f0 (x.fst * y.fst) + f0 (x.fst * y.snd + x.snd * y.fst) * s = _
          rw [map_mul, map_add, map_mul, map_mul]
          calc f0 x.fst * f0 y.fst + (f0 x.fst * f0 y.snd + f0 x.snd * f0 y.fst) * s
              = f0 x.fst * f0 y.fst + (f0 x.fst * f0 y.snd + f0 x.snd * f0 y.fst) * s +
                  f0 x.snd * f0 y.snd * (s * s) := by rw [hs_sq, mul_zero, add_zero]
            _ = (f0 x.fst + f0 x.snd * s) * (f0 y.fst + f0 y.snd * s) := by ring }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hzf : z.fst = 0 := by
        rcases zmod_two_dichotomy z.fst with hf0 | hf1
        · exact hf0
        · exfalso
          change f0 z.fst + f0 z.snd * s = 0 at hz
          rw [hf1, map_one] at hz
          have h1m : (1 : S) ∈ IsLocalRing.maximalIdeal S := by
            have hsm : f0 z.snd * s ∈ IsLocalRing.maximalIdeal S :=
              Ideal.mul_mem_left _ (f0 z.snd) hs_max
            have hneg : (1 : S) = -(f0 z.snd * s) := eq_neg_of_add_eq_zero_left hz
            rw [hneg]
            exact Submodule.neg_mem _ hsm
          exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr h1m)
      have hzs : z.snd = 0 := by
        rcases zmod_two_dichotomy z.snd with hs0 | hs1
        · exact hs0
        · exfalso
          change f0 z.fst + f0 z.snd * s = 0 at hz
          rw [hzf, hs1, map_zero, zero_add, map_one, one_mul] at hz
          exact hs_ne hz
      exact TrivSqZeroExt.ext hzf hzs
    have hψ_surj : Function.Surjective ψ := fun x ↦ by
      rcases hcarrier x with rfl | rfl | hxs | hx1s
      · exact ⟨0, map_zero ψ⟩
      · exact ⟨1, map_one ψ⟩
      · refine ⟨DualNumber.eps, ?_⟩
        rw [hxs]
        change f0 0 + f0 1 * s = s
        simp
      · refine ⟨1 + DualNumber.eps, ?_⟩
        rw [hx1s, map_add, map_one]
        change 1 + (f0 0 + f0 1 * s) = 1 + s
        simp
    exact ⟨(RingEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm.trans
      dualRingF2AlgEquiv.symm.toRingEquiv⟩
  · left
    have h2 : ((2 : ℕ) : S) = s := by
      calc ((2 : ℕ) : S) = 1 + 1 := by norm_num
        _ = s := htwos
    have h3 : ((3 : ℕ) : S) = 1 + s := by
      calc ((3 : ℕ) : S) = 1 + (1 + 1) := by ring
        _ = 1 + s := by rw [htwos]
    have h4 : ((4 : ℕ) : S) = 0 := by
      calc ((4 : ℕ) : S) = (1 + 1) * (1 + 1) := by ring
        _ = s * s := by rw [htwos]
        _ = 0 := hs_sq
    have h3_ne0 : ((3 : ℕ) : S) ≠ 0 := by
      rw [h3]
      exact (local_isUnit_one_add_of_mem_maximalIdeal hs_max).ne_zero
    have _ : CharP S 4 := charP_four_of_two_ne_three_ne_four_eq_zero (h2 ▸ hs_ne) h3_ne0 h4
    let φ : ZMod 4 →+* S := ZMod.castHom (dvd_refl 4) S
    have hφ_surj : Function.Surjective φ := fun x ↦ by
      rcases hcarrier x with rfl | rfl | hxs | hx1s
      · exact ⟨0, map_zero φ⟩
      · exact ⟨1, map_one φ⟩
      · exact ⟨2, by rw [hxs, ← h2]; exact map_natCast φ 2⟩
      · exact ⟨3, by rw [hx1s, ← h3]; exact map_natCast φ 3⟩
    exact ⟨(RingEquiv.ofBijective φ ⟨ZMod.castHom_injective S, hφ_surj⟩).symm⟩

private lemma splitArtinianProd_k_eq_zero_classification {k m : ℕ}
    {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]
    (hk : k = 0) (hm2 : 2 ≤ m)
    (hSing : ∀ a : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
      (annihilatorClass (SplitArtinianProd Rloc Kfld) a.1).Subsingleton) :
    Nonempty (SplitArtinianProd Rloc Kfld ≃+* (Fin m → ZMod 2)) := by
  have hFld : ∀ j : Fin m, Nonempty (Kfld j ≃+* ZMod 2) := fun j ↦ by
    rw [← enatCard_field_eq_two_iff_ringEquiv_zmod_two (Kfld j)]
    have h01 : ∀ x : Kfld j, x = 0 ∨ x = 1 := fun x ↦ by
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        let e_j : SplitArtinianProd Rloc Kfld := fldIdem j
        let y_j : SplitArtinianProd Rloc Kfld := fldSingle j x
        have he_zd : e_j ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
          fldIdem_mem_nonZeroZeroDivisors (Or.inr hm2) j
        have hann : elemAnnihilator (SplitArtinianProd Rloc Kfld) y_j =
            elemAnnihilator (SplitArtinianProd Rloc Kfld) e_j := by
          ext z
          rw [mem_elemAnnihilator_iff, mem_elemAnnihilator_iff]
          change fldSingle j x * z = 0 ↔ fldIdem j * z = 0
          rw [fldSingle_mul, fldIdem_mul, fldSingle_eq_zero_iff, fldSingle_eq_zero_iff]
          exact ⟨fun hmul ↦ (mul_eq_zero.mp hmul).resolve_left hx0,
            fun hz0 ↦ by rw [hz0, mul_zero]⟩
        have hy_eq : y_j = e_j :=
          hSing ⟨e_j, he_zd⟩ (mem_annihilatorClass_iff.mpr hann) (self_mem_annihilatorClass _ e_j)
        exact fldSingle_injective j hy_eq
    have hbij : Function.Bijective (![0, 1] : Fin 2 → Kfld j) := by
      refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
      · fin_cases a <;> fin_cases b
        · rfl
        · exact False.elim (zero_ne_one hab)
        · exact False.elim (zero_ne_one hab.symm)
        · rfl
      · rcases h01 x with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    simpa using ENat.card_congr (Equiv.ofBijective (![0, 1] : Fin 2 → Kfld j) hbij).symm
  let eF : ∀ j : Fin m, Kfld j ≃+* ZMod 2 := fun j ↦ Classical.choice (hFld j)
  have _ : Subsingleton (∀ i : Fin k, Rloc i) :=
    ⟨fun a b ↦ funext fun i ↦ Fin.elim0 (hk ▸ i)⟩
  let e1 : SplitArtinianProd Rloc Kfld ≃+* (∀ j : Fin m, Kfld j) :=
    (RingEquiv.zeroRingProd (∀ j : Fin m, Kfld j) (∀ i : Fin k, Rloc i)).symm
  exact ⟨e1.trans (RingEquiv.piCongrRight eF)⟩

private lemma splitArtinianProd_k_eq_one_and_m_eq_zero {k m : ℕ}
    {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)]
    [∀ j, Field (Kfld j)]
    (hNR : ∀ i, ¬ IsReduced (Rloc i)) (hk1 : 1 ≤ k)
    (hSing : ∀ a : Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld),
      (annihilatorClass (SplitArtinianProd Rloc Kfld) a.1).Subsingleton) :
    k = 1 ∧ m = 0 := by
  let i₀ : Fin k := ⟨0, hk1⟩
  obtain ⟨s₀, hs₀_soc, hs₀_ne⟩ := exists_mem_localSocle_ne_zero (R := Rloc i₀)
  have hs₀_max : s₀ ∈ IsLocalRing.maximalIdeal (Rloc i₀) :=
    localSocle_le_maximalIdeal (hNR i₀) hs₀_soc
  have hu : IsUnit (1 + s₀) := local_isUnit_one_add_of_mem_maximalIdeal hs₀_max
  by_contra hbad
  have h2or1 : 2 ≤ k ∨ 1 ≤ m := by omega
  let a : SplitArtinianProd Rloc Kfld := locSingle i₀ 1
  let b : SplitArtinianProd Rloc Kfld := locSingle i₀ (1 + s₀)
  have ha_zd : a ∈ Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) := by
    rw [Ring.mem_nonZeroZeroDivisors_iff]
    refine ⟨mt locSingle_eq_zero_iff.mp one_ne_zero, ?_⟩
    rcases h2or1 with hk2 | hm1
    · let i₁ : Fin k := ⟨1, hk2⟩
      have hne : i₀ ≠ i₁ := fun h ↦ by
        have hv : (0 : ℕ) = 1 := congrArg Fin.val h
        omega
      exact ⟨locSingle i₁ 1, mt locSingle_eq_zero_iff.mp one_ne_zero,
        locSingle_mul_locSingle_of_ne hne 1 1⟩
    · let j₀ : Fin m := ⟨0, hm1⟩
      exact ⟨fldIdem j₀, fldIdem_ne_zero j₀, by rw [fldIdem_def, locSingle_mul_fldSingle]⟩
  have hann : elemAnnihilator (SplitArtinianProd Rloc Kfld) b =
      elemAnnihilator (SplitArtinianProd Rloc Kfld) a := by
    ext x
    rw [mem_elemAnnihilator_iff, mem_elemAnnihilator_iff]
    change locSingle i₀ (1 + s₀) * x = 0 ↔ locSingle i₀ 1 * x = 0
    rw [locSingle_mul, locSingle_mul, one_mul, locSingle_eq_zero_iff, locSingle_eq_zero_iff,
      hu.mul_right_eq_zero]
  have hba : b = a :=
    hSing ⟨a, ha_zd⟩ (mem_annihilatorClass_iff.mpr hann) (self_mem_annihilatorClass _ a)
  exact hs₀_ne (add_eq_left.mp (locSingle_injective i₀ hba))

/-- **Anderson–LaGrange singleton zero-divisor annihilator classification for Artinian rings**:
a nontrivial commutative Artinian ring `R` that is not a field has subsingleton annihilator classes
on `Ring.nonZeroZeroDivisors R` if and only if `IsAndersonLaGrangeArtinianRing R` holds. -/
theorem singleton_zds_annihilatorClass_iff_isAndersonLaGrange
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    (∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton) ↔
      IsAndersonLaGrangeArtinianRing R := by
  refine ⟨fun hSing ↦ ?_, IsAndersonLaGrangeArtinianRing.zds_annihilatorClass_subsingleton⟩
  obtain ⟨k, m, Rloc, Kfld, instCR, instLoc, instArt, instFld, hNR, ⟨e⟩⟩ :=
    exists_splitArtinianProd_ringEquiv R
  let P := SplitArtinianProd Rloc Kfld
  have hNtP : Nontrivial P := e.symm.toEquiv.nontrivial
  have hNFP : ¬ IsField P := fun hFP ↦ hNF (e.toMulEquiv.isField hFP)
  have hkm : 1 ≤ k ∨ 2 ≤ m :=
    (nontrivial_and_not_isField_splitArtinianProd_iff hNR).mp ⟨hNtP, hNFP⟩
  have hSingP : ∀ a : Ring.nonZeroZeroDivisors P, (annihilatorClass P a.1).Subsingleton :=
    (forall_zds_annihilatorClass_subsingleton_iff_of_ringEquiv e).mp hSing
  rw [RingEquiv.isAndersonLaGrangeArtinianRing_iff e]
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have hm2 : 2 ≤ m := hkm.resolve_left (by omega)
    exact isAndersonLaGrangeArtinianRing_iff.mpr
      (Or.inl ⟨m, hm2, splitArtinianProd_k_eq_zero_classification hk0 hm2 hSingP⟩)
  · obtain ⟨hk_eq, hm_eq⟩ := splitArtinianProd_k_eq_one_and_m_eq_zero hNR hk1 hSingP
    let i₀ : Fin k := ⟨0, hk1⟩
    let _ : Unique (Fin k) :=
      ⟨⟨i₀⟩, fun i ↦ Fin.ext (by have hi := i.2; change i.1 = 0; omega)⟩
    have _ : Subsingleton (∀ j : Fin m, Kfld j) :=
      ⟨fun a b ↦ funext fun j ↦ Fin.elim0 (hm_eq ▸ j)⟩
    let eProd : P ≃+* (∀ i : Fin k, Rloc i) :=
      (RingEquiv.prodComm (R := ∀ i : Fin k, Rloc i) (S := ∀ j : Fin m, Kfld j)).trans
        (RingEquiv.zeroRingProd (∀ i : Fin k, Rloc i) (∀ j : Fin m, Kfld j)).symm
    let eS : P ≃+* Rloc i₀ := eProd.trans (RingEquiv.piUnique Rloc)
    have hSingS : ∀ a : Ring.nonZeroZeroDivisors (Rloc i₀),
        (annihilatorClass (Rloc i₀) a.1).Subsingleton :=
      (forall_zds_annihilatorClass_subsingleton_iff_of_ringEquiv eS).mp hSingP
    rw [RingEquiv.isAndersonLaGrangeArtinianRing_iff eS]
    exact isAndersonLaGrangeArtinianRing_iff.mpr
      (Or.inr (local_singleton_zds_annihilatorClass_classification (Rloc i₀) (hNR i₀) hSingS))

/-- `Set.ncard = 1` formulation of `singleton_zds_annihilatorClass_iff_isAndersonLaGrange`. -/
theorem singleton_zds_annihilatorClass_ncard_iff_isAndersonLaGrange
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    (∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).ncard = 1) ↔
      IsAndersonLaGrangeArtinianRing R := by
  rw [← singleton_zds_annihilatorClass_iff_isAndersonLaGrange R hNF]
  exact forall_congr' fun _ ↦ annihilatorClass_ncard_eq_one_iff

/-- Natural compression isomorphism formulation of
`singleton_zds_annihilatorClass_iff_isAndersonLaGrange`. -/
theorem isGraphIso_toCompressedVertex_iff_isAndersonLaGrange
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
        (toCompressedVertex R) ↔
      IsAndersonLaGrangeArtinianRing R :=
  isGraphIso_toCompressedVertex_iff_subsingleton.trans
    (singleton_zds_annihilatorClass_iff_isAndersonLaGrange R hNF)

/-- Four-way equivalence (`List.TFAE`) for a nontrivial non-field commutative Artinian ring `R`
between `IsGraphIso` of `toCompressedVertex R`, subsingleton zero-divisor annihilator classes,
`Set.ncard = 1` zero-divisor annihilator classes, and `IsAndersonLaGrangeArtinianRing R`. -/
theorem singleton_zds_annihilatorClass_tfae
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    List.TFAE
      [ IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
          (toCompressedVertex R),
        ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton,
        ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).ncard = 1,
        IsAndersonLaGrangeArtinianRing R ] := by
  tfae_have 1 ↔ 2 := isGraphIso_toCompressedVertex_iff_subsingleton
  tfae_have 2 ↔ 3 := forall_congr' fun _ ↦ annihilatorClass_ncard_eq_one_iff.symm
  tfae_have 2 ↔ 4 := singleton_zds_annihilatorClass_iff_isAndersonLaGrange R hNF
  tfae_finish

end SingletonClassificationProof

/-! ### 4. Boolean-Ring Formulation for Artinian and Finite Rings -/

section BooleanRingFormulation

/-- Over a nontrivial commutative Artinian ring `R` that is not a field, `IsBooleanRing R` holds if
and only if `R ≃+* (Fin n → ZMod 2)` for some `n ≥ 2`. -/
theorem isBooleanRing_iff_exists_ringEquiv_pi_zmod_two_of_isArtinianRing
    (R : Type u) [CommRing R] [IsArtinianRing R] [Nontrivial R] (hNF : ¬ IsField R) :
    IsBooleanRing R ↔ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (R ≃+* (Fin n → ZMod 2)) := by
  refine ⟨fun hB ↦ ?_,
    fun ⟨n, _, ⟨e⟩⟩ ↦ (RingEquiv.isBooleanRing_iff e).mpr (isBooleanRing_pi_zmod_two n)⟩
  have hALG : IsAndersonLaGrangeArtinianRing R :=
    (singleton_zds_annihilatorClass_iff_isAndersonLaGrange R hNF).mp
      hB.zds_annihilatorClass_subsingleton
  rcases isAndersonLaGrangeArtinianRing_iff.mp hALG with hPi | h4 | hD
  · exact hPi
  · obtain ⟨e⟩ := h4
    exact False.elim (not_isBooleanRing_zmod_four ((RingEquiv.isBooleanRing_iff e).mp hB))
  · obtain ⟨e⟩ := hD
    exact False.elim (not_isBooleanRing_dualRingF2 ((RingEquiv.isBooleanRing_iff e).mp hB))

/-- Over a finite nontrivial commutative ring `R` that is not a field, `IsBooleanRing R` holds if
and only if `R ≃+* (Fin n → ZMod 2)` for some `n ≥ 2`. -/
theorem isBooleanRing_iff_exists_ringEquiv_pi_zmod_two
    (R : Type u) [CommRing R] [Finite R] [Nontrivial R] (hNF : ¬ IsField R) :
    IsBooleanRing R ↔ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (R ≃+* (Fin n → ZMod 2)) := by
  have _ : IsArtinianRing R := isArtinianRing_iff.mpr isArtinian_of_finite
  exact isBooleanRing_iff_exists_ringEquiv_pi_zmod_two_of_isArtinianRing R hNF

/-- Over a nontrivial commutative Artinian ring `R` that is not a field,
`IsAndersonLaGrangeArtinianRing R` is equivalent to `R` being Boolean, `R ≃+* ZMod 4`, or
`R ≃+* (ZMod 2)[X] / (X^2)`. -/
theorem isAndersonLaGrangeArtinianRing_iff_isBooleanRing_or_zmod_four_or_dualRingF2
    (R : Type u) [CommRing R] [IsArtinianRing R] [Nontrivial R] (hNF : ¬ IsField R) :
    IsAndersonLaGrangeArtinianRing R ↔
      IsBooleanRing R ∨
        Nonempty (R ≃+* ZMod 4) ∨
        Nonempty
          (R ≃+* (Polynomial (ZMod 2) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})) := by
  rw [isAndersonLaGrangeArtinianRing_iff,
    isBooleanRing_iff_exists_ringEquiv_pi_zmod_two_of_isArtinianRing R hNF]

/-- Finite-ring Anderson–LaGrange classification: for a finite nontrivial commutative ring `R` that
is not a field, every nonzero zero-divisor annihilator class is a subsingleton if and only if `R`
is a Boolean ring, `R ≃+* ZMod 4`, or `R ≃+* (ZMod 2)[X] / (X^2)`. -/
theorem singleton_zds_annihilatorClass_iff_of_finite
    (R : Type u) [CommRing R] [Finite R] [Nontrivial R] (hNF : ¬ IsField R) :
    (∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton) ↔
      IsBooleanRing R ∨
        Nonempty (R ≃+* ZMod 4) ∨
        Nonempty
          (R ≃+* (Polynomial (ZMod 2) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})) := by
  have _ : IsArtinianRing R := isArtinianRing_iff.mpr isArtinian_of_finite
  rw [singleton_zds_annihilatorClass_iff_isAndersonLaGrange R hNF,
    isAndersonLaGrangeArtinianRing_iff_isBooleanRing_or_zmod_four_or_dualRingF2 R hNF]

end BooleanRingFormulation

/-! ### 5. Unit-Class Witnesses (`ZMod 4`, `DualRingF2`) and Global Annihilator Classification -/

section UnitClassWitnessesAndGlobalClassification

/-! #### 5A. Unit Annihilator Class in `ZMod 4` -/

/-- In `ZMod 4`, the annihilator class of `1` is `{1, 3}`. -/
theorem annihilatorClass_zmod_four_one :
    annihilatorClass (ZMod 4) 1 = {1, 3} := by
  have _ : IsArtinianRing (ZMod 4) := isArtinianRing_zmod_four
  rw [annihilatorClass_one_of_isArtinianRing (ZMod 4)]
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases zmod_four_dichotomy x with rfl | rfl | rfl | rfl
  · exact ⟨fun h ↦ False.elim (not_isUnit_zero h),
      fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isUnit_one⟩
  · refine ⟨fun h ↦ False.elim ?_,
      fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
    exact (by decide : (2 : ZMod 4) ≠ 0)
      (h.mul_right_eq_zero.mp (by decide : (2 : ZMod 4) * 2 = 0))
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ IsUnit.of_mul_eq_one 3 (by decide)⟩

/-- In `ZMod 4`, `annihilatorClass (ZMod 4) 1` has cardinality `2`. -/
theorem ncard_annihilatorClass_zmod_four_one :
    (annihilatorClass (ZMod 4) 1).ncard = 2 := by
  rw [annihilatorClass_zmod_four_one]
  exact Set.ncard_pair (by decide)

/-- Not every annihilator class of `ZMod 4` (over all elements of `ZMod 4`) is a subsingleton. -/
theorem not_forall_annihilatorClass_subsingleton_zmod_four :
    ¬ ∀ a : ZMod 4, (annihilatorClass (ZMod 4) a).Subsingleton := by
  intro h
  have h1 : (1 : ZMod 4) ∈ annihilatorClass (ZMod 4) 1 := by
    rw [annihilatorClass_zmod_four_one]; exact Or.inl rfl
  have h3 : (3 : ZMod 4) ∈ annihilatorClass (ZMod 4) 1 := by
    rw [annihilatorClass_zmod_four_one]; exact Or.inr rfl
  exact absurd (h 1 h1 h3) (by decide)

/-- Not every annihilator class of `ZMod 4` has `Set.ncard = 1`. -/
theorem not_forall_annihilatorClass_ncard_eq_one_zmod_four :
    ¬ ∀ a : ZMod 4, (annihilatorClass (ZMod 4) a).ncard = 1 := by
  intro h
  have h2 := ncard_annihilatorClass_zmod_four_one
  rw [h 1] at h2
  exact absurd h2 (by decide)

/-- Combined standing-assumption-compliant witness on `ZMod 4`: `ZMod 4` is a nontrivial Artinian
non-field ring whose natural compression map `toCompressedVertex (ZMod 4)` is a graph isomorphism,
yet `annihilatorClass (ZMod 4) 1` has cardinality `2` and is not a subsingleton. -/
theorem zmod_four_compressed_iso_and_unit_class_witness :
    Nontrivial (ZMod 4) ∧ IsArtinianRing (ZMod 4) ∧ ¬ IsField (ZMod 4) ∧
      IsGraphIso (SimpleGraph.zeroDivisorGraph (ZMod 4)) (compressedZeroDivisorGraph (ZMod 4))
        (toCompressedVertex (ZMod 4)) ∧
      (annihilatorClass (ZMod 4) 1).ncard = 2 ∧
      ¬ ∀ a : ZMod 4, (annihilatorClass (ZMod 4) a).Subsingleton :=
  ⟨nontrivial_zmod_four, isArtinianRing_zmod_four, not_isField_zmod_four,
    isGraphIso_toCompressedVertex_zmod_four, ncard_annihilatorClass_zmod_four_one,
    not_forall_annihilatorClass_subsingleton_zmod_four⟩

/-! #### 5B. Unit Annihilator Class in `DualRingF2` ($\mathbb{Z}_2[X] / (X^2)$) -/

/-- In `DualRingF2`, the annihilator class of `1` is `{1, 1 + dualRingF2X}`. -/
theorem annihilatorClass_dualRingF2_one :
    annihilatorClass DualRingF2 1 = {1, 1 + dualRingF2X} := by
  have _ : Nontrivial DualRingF2 := nontrivial_dualRingF2
  have _ : IsArtinianRing DualRingF2 := isArtinianRing_dualRingF2
  rw [annihilatorClass_one_of_isArtinianRing DualRingF2]
  ext q
  rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases dualRingF2_four_elements q with rfl | rfl | rfl | rfl
  · refine ⟨fun h ↦ False.elim (not_isUnit_zero h), fun h ↦ False.elim ?_⟩
    rcases h with h01 | h0sum
    · exact zero_ne_one h01
    · exact (IsUnit.of_mul_eq_one (1 + dualRingF2X) dualRingF2_one_add_X_mul_self).ne_zero
        h0sum.symm
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ isUnit_one⟩
  · refine ⟨fun h ↦ False.elim (dualRingF2X_ne_zero (h.mul_right_eq_zero.mp dualRingF2X_mul_self)),
      fun h ↦ False.elim ?_⟩
    rcases h with hX1 | hXsum
    · have hf := congrArg (fun z ↦ (dualRingF2AlgEquiv z).fst) hX1
      rw [dualRingF2AlgEquiv_X, map_one] at hf
      exact absurd hf (by decide)
    · exact one_ne_zero (add_eq_right.mp hXsum.symm)
  · exact ⟨fun _ ↦ Or.inr rfl,
      fun _ ↦ IsUnit.of_mul_eq_one (1 + dualRingF2X) dualRingF2_one_add_X_mul_self⟩

/-- In `(ZMod 2)[X] / (X^2)`, the annihilator class of `1` has cardinality `2`. -/
theorem ncard_annihilatorClass_dualRingF2_one :
    (annihilatorClass
      (Polynomial (ZMod 2) ⧸
        Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) 1).ncard = 2 := by
  change (annihilatorClass DualRingF2 1).ncard = 2
  rw [annihilatorClass_dualRingF2_one]
  exact Set.ncard_pair (fun h ↦ dualRingF2X_ne_zero (add_eq_left.mp h.symm))

/-- Not every annihilator class of `(ZMod 2)[X] / (X^2)` (over all ring elements) is a
subsingleton. -/
theorem not_forall_annihilatorClass_subsingleton_dualRingF2 :
    ¬ ∀ a : Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2},
      (annihilatorClass
        (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})
        a).Subsingleton := by
  intro h
  have h1 : (1 : DualRingF2) ∈ annihilatorClass DualRingF2 1 := by
    rw [annihilatorClass_dualRingF2_one]; exact Or.inl rfl
  have hsum : 1 + dualRingF2X ∈ annihilatorClass DualRingF2 1 := by
    rw [annihilatorClass_dualRingF2_one]; exact Or.inr rfl
  exact dualRingF2X_ne_zero (add_eq_left.mp (h 1 hsum h1))

/-- Not every annihilator class of `(ZMod 2)[X] / (X^2)` has `Set.ncard = 1`. -/
theorem not_forall_annihilatorClass_ncard_eq_one_dualRingF2 :
    ¬ ∀ a : Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2},
      (annihilatorClass
        (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})
        a).ncard = 1 := by
  intro h
  have h2 := ncard_annihilatorClass_dualRingF2_one
  rw [h 1] at h2
  exact absurd h2 (by decide)

/-- Combined standing-assumption-compliant witness on `(ZMod 2)[X] / (X^2)`: it is a nontrivial
Artinian non-field ring whose natural compression map `toCompressedVertex` is a graph isomorphism,
yet the unit annihilator class `[1]_E` has cardinality `2` and is not a subsingleton. -/
theorem dualRingF2_compressed_iso_and_unit_class_witness :
    Nontrivial (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) ∧
      IsArtinianRing
        (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) ∧
      ¬ IsField (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) ∧
      IsGraphIso
        (SimpleGraph.zeroDivisorGraph
          (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}))
        (compressedZeroDivisorGraph
          (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}))
        (toCompressedVertex
          (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})) ∧
      (annihilatorClass
        (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2}) 1).ncard =
          2 ∧
      ¬ ∀ a : Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2},
        (annihilatorClass
          (Polynomial (ZMod 2) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})
          a).Subsingleton :=
  ⟨nontrivial_dualRingF2, isArtinianRing_dualRingF2, not_isField_dualRingF2,
    isGraphIso_toCompressedVertex_dualRingF2, ncard_annihilatorClass_dualRingF2_one,
    not_forall_annihilatorClass_subsingleton_dualRingF2⟩

/-! #### 5C. Sharp Global Annihilator-Class Classification -/

/-- **Sharp global annihilator-class classification**: for a nontrivial commutative Artinian ring
`R` that is not a field, *every* annihilator class on `R` (including `annihilatorClass R 1 = Rˣ`)
is a subsingleton if and only if `R ≃+* (Fin n → ZMod 2)` for some `n ≥ 2`. -/
theorem forall_annihilatorClass_subsingleton_iff_exists_ringEquiv_pi_zmod_two
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    (∀ a : R, (annihilatorClass R a).Subsingleton) ↔
      ∃ n : ℕ, 2 ≤ n ∧ Nonempty (R ≃+* (Fin n → ZMod 2)) := by
  refine ⟨fun hAll ↦ ?_, fun ⟨n, _, ⟨e⟩⟩ ↦
    (forall_annihilatorClass_subsingleton_iff_of_ringEquiv e).mpr
      (annihilatorClass_subsingleton_pi_zmod_two n)⟩
  have hALG : IsAndersonLaGrangeArtinianRing R :=
    (singleton_zds_annihilatorClass_iff_isAndersonLaGrange R hNF).mp fun a ↦ hAll a.1
  rcases isAndersonLaGrangeArtinianRing_iff.mp hALG with hPi | h4 | hD
  · exact hPi
  · obtain ⟨e⟩ := h4
    exact False.elim (not_forall_annihilatorClass_subsingleton_zmod_four
      ((forall_annihilatorClass_subsingleton_iff_of_ringEquiv e).mp hAll))
  · obtain ⟨e⟩ := hD
    exact False.elim (not_forall_annihilatorClass_subsingleton_dualRingF2
      ((forall_annihilatorClass_subsingleton_iff_of_ringEquiv e).mp hAll))

/-- `Set.ncard = 1` formulation of
`forall_annihilatorClass_subsingleton_iff_exists_ringEquiv_pi_zmod_two`. -/
theorem forall_annihilatorClass_ncard_eq_one_iff_exists_ringEquiv_pi_zmod_two
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    (∀ a : R, (annihilatorClass R a).ncard = 1) ↔
      ∃ n : ℕ, 2 ≤ n ∧ Nonempty (R ≃+* (Fin n → ZMod 2)) := by
  rw [← forall_annihilatorClass_subsingleton_iff_exists_ringEquiv_pi_zmod_two R hNF]
  exact forall_congr' fun _ ↦ annihilatorClass_ncard_eq_one_iff

end UnitClassWitnessesAndGlobalClassification

end Papers.arxiv_2609_36021
