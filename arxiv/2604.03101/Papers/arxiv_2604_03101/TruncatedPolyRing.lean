module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather, "Spectral Properties of
   Zero-Divisor Graphs of Truncated Polynomial Rings", arXiv:2604.03101,
   https://arxiv.org/abs/2604.03101v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather,
"Spectral Properties of Zero-Divisor Graphs of Truncated Polynomial Rings",
arXiv:2604.03101 (v1), https://arxiv.org/abs/2604.03101v1.
Original paper copyright (c) 2026 Bilal Ahmad Rather, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2604_03101/README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Truncated Polynomial Rings over Prime Fields and Their Zero-Divisor Graphs

This module develops the unified commutative-algebraic and zero-divisor-graph foundation for the
truncated polynomial ring $R = \mathbb{Z}_p[X] / \langle X^c \rangle$ (`TruncatedPoly p c`),
establishing its coordinate linear equivalence with `Fin c → ZMod p`, finite and local Artinian
structure, unit and zero-divisor characterizations, minimal-degree stratification of nonzero zero
divisors, Cauchy-convolution product-zero and adjacency criteria, exact vertex neighborhoods and
degrees, universal vertices, connectedness, diameter, and domination number.

## Main declarations

* **Carrier and coordinate linear equivalence** (`namespace Papers.arxiv_2604_03101`):
  `TruncatedPoly`, `truncatedPolyEquivPi`, `truncatedPolyEquivPi_mk`,
  `truncatedPolyEquivPi_symm_apply`, `truncatedPolyEquivPi_one`,
  `truncatedPolyEquivPi_zero`, `truncatedPolyEquivPi_X_pow`,
  `truncatedPolyEquivPi_mul`, `instDecidableEqTruncatedPoly`,
  `instFintypeTruncatedPoly`, `instDecidablePredMemNonZeroZeroDivisorsTruncatedPoly`.
* **Local Artinian ring, units, and zero divisors** (`namespace Papers.arxiv_2604_03101`):
  `card_truncatedPoly`, `isEmpty_nonZeroZeroDivisors_truncatedPoly_of_le_one`,
  `nontrivial_truncatedPoly`, `isUnit_truncatedPoly_iff`,
  `isLocalRing_truncatedPoly`, `isArtinianRing_truncatedPoly`,
  `isPrincipalIdealRing_truncatedPoly`,
  `maximalIdeal_truncatedPoly_eq_span_X`, `maximalIdeal_truncatedPoly_pow_eq_bot`,
  `truncatedPolyResidueFieldEquiv`, `not_isReduced_truncatedPoly`,
  `mem_zeroDivisors_truncatedPoly_iff`, `mem_nonZeroZeroDivisors_truncatedPoly_iff`,
  `card_nonZeroZeroDivisors_truncatedPoly`.
* **Minimal degree, strata partition, and graph invariants**
  (`namespace Papers.arxiv_2604_03101.TruncatedPoly` and `namespace Papers.arxiv_2604_03101`):
  `TruncatedPoly.minDeg`, `TruncatedPoly.minDeg_def`,
  `TruncatedPoly.one_le_minDeg`, `TruncatedPoly.minDeg_lt`,
  `TruncatedPoly.coeff_minDeg_ne_zero`, `TruncatedPoly.coeff_eq_zero_of_lt_minDeg`,
  `TruncatedPoly.minDeg_eq_iff`, `TruncatedPoly.mul_eq_zero_iff_le_add_minDeg`,
  `TruncatedPoly.zeroDivisorGraph_adj_iff_minDeg`, `TruncatedPoly.minDegStratum`,
  `TruncatedPoly.minDegStratum_def`, `TruncatedPoly.mem_minDegStratum_iff`,
  `TruncatedPoly.disjoint_minDegStratum_of_ne`,
  `TruncatedPoly.biUnion_minDegStratum_eq_univ`, `TruncatedPoly.minDegStratumEquiv`,
  `TruncatedPoly.card_minDegStratum`, `TruncatedPoly.stratumSigmaEquiv`,
  `TruncatedPoly.minDeg_stratumSigmaEquiv_symm`,
  `TruncatedPoly.fst_stratumSigmaEquiv_val`,
  `TruncatedPoly.sum_card_minDegStratum_Icc`,
  `TruncatedPoly.neighborFinset_eq_of_mem_minDegStratum`,
  `TruncatedPoly.degree_of_mem_minDegStratum`, `TruncatedPoly.degree_eq_ite_minDeg`,
  `TruncatedPoly.isIndepSet_minDegStratum_of_two_mul_lt`,
  `TruncatedPoly.isClique_minDegStratum_of_le_two_mul`,
  `TruncatedPoly.minDegStratum_sub_one_nonempty`,
  `TruncatedPoly.adj_iff_ne_of_mem_minDegStratum_sub_one`,
  `zeroDivisorGraph_truncatedPoly_connected`,
  `zeroDivisorGraph_truncatedPoly_diam_le_two`,
  `zeroDivisorGraph_truncatedPoly_diam_eq_two`,
  `zeroDivisorGraph_truncatedPoly_dominationNumber`.

## Source correspondence

`Adjacency_spectra_of_zero_div_graphs_genral_case.tex`
(`arXiv:2604.03101v1`):
* `\label{section 2}` (opening paragraph) and `\label{even case}`: local Artinian ring structure of
  $\mathbb{Z}_p[x]/\langle x^c \rangle$, unit and zero-divisor characterizations, minimal-degree
  strata $V_i$, adjacency criterion $i + j \ge c$, vertex degrees, cliques and independent sets,
  universal vertices, connectedness, and diameter for even exponents $c = 2b$.
* `\label{section 3}` and `\label{odd case}`: minimal-degree strata $V_i$, adjacency criterion,
  induced cliques and independent sets, domination number $1$, connectedness, and diameter $2$ for
  odd exponents $c = 2b + 1$.

## Formalization Notes

* In `\label{even case}` (item 4), the theorem statement writes diameter $2$ for all $b \ge 1$,
  whereas the proof in the paper explicitly notes that when $b = 1$ ($c = 2$),
  $\Gamma(R) \cong K_{p - 1}$ has diameter $0$ for $p = 2$ and diameter $1$ for $p \ge 3$ (and
  diameter $2$ holds for all $b \ge 2$). Accordingly, `zeroDivisorGraph_truncatedPoly_diam_le_two`
  is proved for all $c \ge 2$ and `zeroDivisorGraph_truncatedPoly_diam_eq_two` for all $c \ge 3$.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_03101

/-! ### 1. Canonical Carrier and Coefficient Linear Equivalence -/

/-- The truncated polynomial ring $(\mathbb{Z}/p\mathbb{Z})[X] / \langle X^c \rangle$. -/
abbrev TruncatedPoly (p c : ℕ) : Type :=
  (ZMod p)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}

private lemma mem_span_X_pow_iff {p c : ℕ} {g : (ZMod p)[X]} :
    g ∈ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c} ↔ ∀ d < c, g.coeff d = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

private lemma coeff_sum_fin_C_mul_X_pow (p c : ℕ) (a : Fin c → ZMod p) (d : ℕ) :
    (∑ k : Fin c, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)).coeff d =
      if hd : d < c then a ⟨d, hd⟩ else 0 := by
  have hsum :
      (∑ k : Fin c, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)).coeff d =
        ∑ k : Fin c, (Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)).coeff d :=
    map_sum (Polynomial.lcoeff (ZMod p) d) _ _
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hb
      simp [show d ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun b _ ↦ by simp [show d ≠ (b : ℕ) by omega]

/-- Explicit `(ZMod p)`-linear equivalence between `TruncatedPoly p c` and `Fin c → ZMod p`
sending a residue class $\overline{f}$ to its degree-$< c$ coefficient tuple `k ↦ f.coeff k` and
reconstructing $\sum_{k < c} a_k \overline{X}^k$. -/
noncomputable def truncatedPolyEquivPi (p c : ℕ) :
    TruncatedPoly p c ≃ₗ[ZMod p] (Fin c → ZMod p) where
  toFun x :=
    Quotient.liftOn' x (fun f (k : Fin c) ↦ f.coeff k) fun f g hfg ↦ by
      ext k
      have hk := mem_span_X_pow_iff.mp ((Submodule.quotientRel_def _).mp hfg) k k.2
      rwa [Polynomial.coeff_sub, sub_eq_zero] at hk
  map_add' x y := Quotient.inductionOn₂' x y fun f g ↦ funext fun k ↦ Polynomial.coeff_add f g k
  map_smul' r x :=
    Quotient.inductionOn' x fun f ↦ funext fun k ↦ AddMonoidAlgebra.coeff_smul_apply r f k
  invFun a :=
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c})
      (∑ k : Fin c, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ))
  left_inv x := Quotient.inductionOn' x fun f ↦ by
    change Ideal.Quotient.mk _ (∑ k : Fin c, Polynomial.C (f.coeff k) * Polynomial.X ^ (k : ℕ)) =
      Ideal.Quotient.mk _ f
    apply Ideal.Quotient.eq.mpr
    rw [mem_span_X_pow_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_sum_fin_C_mul_X_pow]
    simp [hd]
  right_inv a := by
    ext k
    change (∑ j : Fin c, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)).coeff k = a k
    rw [coeff_sum_fin_C_mul_X_pow]
    simp [k.2]

/-- Evaluation of `truncatedPolyEquivPi` on a quotient residue class. -/
@[simp, grind =]
theorem truncatedPolyEquivPi_mk (p c : ℕ) (f : (ZMod p)[X]) (k : Fin c) :
    truncatedPolyEquivPi p c
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) f) k = f.coeff k := by rfl

/-- Evaluation of `(truncatedPolyEquivPi p c).symm` on a coefficient tuple. -/
@[simp, grind =]
theorem truncatedPolyEquivPi_symm_apply (p c : ℕ) (a : Fin c → ZMod p) :
    (truncatedPolyEquivPi p c).symm a =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c})
        (∑ k : Fin c, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)) := by rfl

/-- Coordinates of `1` under `truncatedPolyEquivPi`. -/
@[simp, grind =]
theorem truncatedPolyEquivPi_one (p c : ℕ) (k : Fin c) :
    truncatedPolyEquivPi p c 1 k = if (k : ℕ) = 0 then 1 else 0 := by
  rw [show (1 : TruncatedPoly p c) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) 1 from (map_one _).symm,
    truncatedPolyEquivPi_mk, Polynomial.coeff_one]

/-- Coordinates of `0` under `truncatedPolyEquivPi`. -/
@[grind =]
theorem truncatedPolyEquivPi_zero (p c : ℕ) (k : Fin c) :
    truncatedPolyEquivPi p c 0 k = 0 := by simp

/-- Coordinates of $\overline{X}^m$ under `truncatedPolyEquivPi`. -/
@[simp, grind =]
theorem truncatedPolyEquivPi_X_pow (p c m : ℕ) (k : Fin c) :
    truncatedPolyEquivPi p c
      ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) Polynomial.X) ^ m) k =
        if (k : ℕ) = m then 1 else 0 := by
  rw [← map_pow, truncatedPolyEquivPi_mk, Polynomial.coeff_X_pow]

/-- Cauchy convolution formula for coordinates of a product in `TruncatedPoly p c`. -/
theorem truncatedPolyEquivPi_mul (p c : ℕ) (x y : TruncatedPoly p c) (k : Fin c) :
    truncatedPolyEquivPi p c (x * y) k =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin c × Fin c ↦ (ij.1 : ℕ) + (ij.2 : ℕ) = (k : ℕ)),
        truncatedPolyEquivPi p c x ij.1 * truncatedPolyEquivPi p c y ij.2 := by
  refine Quotient.inductionOn₂' x y fun f g ↦ ?_
  change truncatedPolyEquivPi p c
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) f *
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) g) k = _
  rw [← map_mul, truncatedPolyEquivPi_mk, Polynomial.coeff_mul]
  refine Finset.sum_bij
    (fun ab hab ↦
      have h := Finset.mem_antidiagonal.mp hab
      (⟨ab.1, by omega⟩, ⟨ab.2, by omega⟩))
    (fun ab hab ↦ by simp [Finset.mem_antidiagonal.mp hab])
    (fun ab₁ _ ab₂ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.mk.inj h1) (Fin.mk.inj h2))
    (fun ij hij ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact ⟨(ij.1.1, ij.2.1), Finset.mem_antidiagonal.mpr hij, by ext <;> rfl⟩)
    (fun _ _ ↦ rfl)

noncomputable section

/-- Decidable equality on `TruncatedPoly p c` transported across `truncatedPolyEquivPi`. -/
scoped instance instDecidableEqTruncatedPoly (p c : ℕ) :
    DecidableEq (TruncatedPoly p c) :=
  (truncatedPolyEquivPi p c).toEquiv.decidableEq

/-- `Fintype` structure on `TruncatedPoly p c` when `p ≠ 0`. -/
scoped instance instFintypeTruncatedPoly (p c : ℕ) [NeZero p] :
    Fintype (TruncatedPoly p c) :=
  Fintype.ofEquiv (Fin c → ZMod p) (truncatedPolyEquivPi p c).symm.toEquiv

/-- Decidable membership in `Ring.nonZeroZeroDivisors (TruncatedPoly p c)` when `p ≠ 0`. -/
scoped instance instDecidablePredMemNonZeroZeroDivisorsTruncatedPoly
    (p c : ℕ) [NeZero p] :
    DecidablePred (· ∈ Ring.nonZeroZeroDivisors (TruncatedPoly p c)) := fun x ↦
  decidable_of_iff (x ≠ 0 ∧ ∃ s : TruncatedPoly p c, s ≠ 0 ∧ x * s = 0)
    Ring.mem_nonZeroZeroDivisors_iff.symm

end

/-! ### 2. Local Artinian Ring Structure, Units, and Zero Divisors -/

/-- The cardinality of `TruncatedPoly p c` is $p^c$. -/
theorem card_truncatedPoly (p c : ℕ) [NeZero p] :
    Fintype.card (TruncatedPoly p c) = p ^ c := by
  rw [Fintype.card_congr (truncatedPolyEquivPi p c).toEquiv, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]

/-- Every finite truncated polynomial ring `TruncatedPoly p c` (`p ≠ 0`) is Artinian. -/
scoped instance instIsArtinianRingTruncatedPoly (p c : ℕ) [NeZero p] :
    IsArtinianRing (TruncatedPoly p c) := by
  have : Module.Finite (ZMod p) (TruncatedPoly p c) :=
    Module.Finite.equiv (truncatedPolyEquivPi p c).symm
  exact IsArtinianRing.of_finite (ZMod p) (TruncatedPoly p c)

private noncomputable def constantCoeffHom (p c : ℕ) (hc : 1 ≤ c) :
    TruncatedPoly p c →+* ZMod p where
  toFun x := truncatedPolyEquivPi p c x ⟨0, hc⟩
  map_one' := by simp
  map_mul' x y := by
    rw [truncatedPolyEquivPi_mul]
    have hflt :
        Finset.univ.filter (fun ij : Fin c × Fin c ↦ (ij.1 : ℕ) + (ij.2 : ℕ) = 0) =
          {(⟨0, hc⟩, ⟨0, hc⟩)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, Fin.ext_iff]
      omega
    rw [hflt, Finset.sum_singleton]
  map_zero' := by simp
  map_add' x y := by simp

@[simp]
private lemma constantCoeffHom_apply {p c : ℕ} (hc : 1 ≤ c) (x : TruncatedPoly p c) :
    constantCoeffHom p c hc x = truncatedPolyEquivPi p c x ⟨0, hc⟩ := rfl

private lemma mem_span_X_iff_coeff_zero {p c : ℕ} (hc : 1 ≤ c) (x : TruncatedPoly p c) :
    x ∈ Ideal.span
        {Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) Polynomial.X} ↔
      truncatedPolyEquivPi p c x ⟨0, hc⟩ = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx0 ↦ ?_⟩
  · subst hy
    rw [← constantCoeffHom_apply hc, map_mul, constantCoeffHom_apply, truncatedPolyEquivPi_mk,
      Polynomial.coeff_X_zero, zero_mul]
  · refine ⟨Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c})
      (∑ k : Fin c, if (k : ℕ) = 0 then 0 else
        Polynomial.C (truncatedPolyEquivPi p c x k) * Polynomial.X ^ ((k : ℕ) - 1)), ?_⟩
    rw [← map_mul]
    nth_rw 1 [← (truncatedPolyEquivPi p c).symm_apply_apply x]
    rw [truncatedPolyEquivPi_symm_apply]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : (k : ℕ) = 0
    · have hkeq : k = ⟨0, hc⟩ := Fin.ext hk0
      simp only [↓reduceIte, mul_zero, hkeq, hx0, map_zero, zero_mul]
    · simp only [hk0, ↓reduceIte]
      calc Polynomial.C (truncatedPolyEquivPi p c x k) * Polynomial.X ^ (k : ℕ)
          = Polynomial.C (truncatedPolyEquivPi p c x k) *
              (Polynomial.X * Polynomial.X ^ ((k : ℕ) - 1)) := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
        _ = Polynomial.X *
              (Polynomial.C (truncatedPolyEquivPi p c x k) * Polynomial.X ^ ((k : ℕ) - 1)) := by
            ring

private lemma X_bar_pow_eq_zero (p c : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) Polynomial.X) ^ c = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- For `c ≤ 1` and `p` prime, `TruncatedPoly p c` has no nonzero zero divisors. -/
theorem isEmpty_nonZeroZeroDivisors_truncatedPoly_of_le_one {p c : ℕ} [Fact p.Prime] (hc : c ≤ 1) :
    IsEmpty (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · have : Subsingleton (TruncatedPoly p 0) :=
      (truncatedPolyEquivPi p 0).toEquiv.subsingleton
    exact Ring.isEmpty_nonZeroZeroDivisors_iff_noZeroDivisors.mpr inferInstance
  · have hinj : Function.Injective (constantCoeffHom p 1 (le_refl 1)) := fun x y hxy ↦
      (truncatedPolyEquivPi p 1).injective (funext fun k ↦ by fin_cases k; exact hxy)
    have : NoZeroDivisors (TruncatedPoly p 1) :=
      hinj.noZeroDivisors (constantCoeffHom p 1 (le_refl 1)) (map_zero _) (map_mul _)
    exact Ring.isEmpty_nonZeroZeroDivisors_iff_noZeroDivisors.mpr this

/-- For `1 ≤ c` and `p` prime, `TruncatedPoly p c` is nontrivial. -/
theorem nontrivial_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c) :
    Nontrivial (TruncatedPoly p c) :=
  (constantCoeffHom p c hc).domain_nontrivial

/-- Nontriviality instance on `TruncatedPoly p c` for `p` prime and `c ≠ 0`. -/
scoped instance instNontrivialTruncatedPoly (p c : ℕ) [Fact p.Prime] [NeZero c] :
    Nontrivial (TruncatedPoly p c) :=
  nontrivial_truncatedPoly (Nat.one_le_iff_ne_zero.mpr (NeZero.ne c))

/-- An element of `TruncatedPoly p c` (`1 ≤ c`, `p` prime) is a unit if and only if its
constant coefficient is nonzero. -/
theorem isUnit_truncatedPoly_iff {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c)
    (x : TruncatedPoly p c) :
    IsUnit x ↔ truncatedPolyEquivPi p c x ⟨0, hc⟩ ≠ 0 := by
  refine ⟨fun hx ↦ (hx.map (constantCoeffHom p c hc)).ne_zero, fun hx0 ↦ ?_⟩
  let a₀ : ZMod p := truncatedPolyEquivPi p c x ⟨0, hc⟩
  let c₀ : TruncatedPoly p c :=
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) (Polynomial.C a₀)
  have hc₀_unit : IsUnit c₀ :=
    (Ne.isUnit hx0).map
      ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c})).comp Polynomial.C)
  have hnil : IsNilpotent (x - c₀) := by
    have hmem : x - c₀ ∈ Ideal.span
        {Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) Polynomial.X} := by
      rw [mem_span_X_iff_coeff_zero hc, map_sub, Pi.sub_apply, truncatedPolyEquivPi_mk,
        Polynomial.coeff_C_zero, sub_self]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨c, by rw [hy, mul_pow, X_bar_pow_eq_zero, zero_mul]⟩
  exact add_sub_cancel c₀ x ▸ hnil.isUnit_add_left_of_commute hc₀_unit (Commute.all (x - c₀) c₀)

/-- For `1 ≤ c` and `p` prime, `TruncatedPoly p c` is a local commutative ring. -/
theorem isLocalRing_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c) :
    IsLocalRing (TruncatedPoly p c) := by
  have : Nontrivial (TruncatedPoly p c) := nontrivial_truncatedPoly hc
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  rw [mem_nonunits_iff, isUnit_truncatedPoly_iff hc, not_not] at ha hb ⊢
  rw [map_add, Pi.add_apply, ha, hb, add_zero]

/-- `IsLocalRing` instance on `TruncatedPoly p c` for `p` prime and `c ≠ 0`. -/
scoped instance instIsLocalRingTruncatedPoly (p c : ℕ) [Fact p.Prime] [NeZero c] :
    IsLocalRing (TruncatedPoly p c) :=
  isLocalRing_truncatedPoly (Nat.one_le_iff_ne_zero.mpr (NeZero.ne c))

/-- For `p` prime, `TruncatedPoly p c` is an Artinian ring. -/
theorem isArtinianRing_truncatedPoly (p c : ℕ) [Fact p.Prime] :
    IsArtinianRing (TruncatedPoly p c) := inferInstance

/-- For `p` prime, `TruncatedPoly p c` is a principal ideal ring. -/
theorem isPrincipalIdealRing_truncatedPoly (p c : ℕ) [Fact p.Prime] :
    IsPrincipalIdealRing (TruncatedPoly p c) :=
  IsPrincipalIdealRing.of_surjective
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}))
    Ideal.Quotient.mk_surjective

/-- The maximal ideal of `TruncatedPoly p c` (`p` prime, `c ≠ 0`) is generated by
$\overline{X}$. -/
theorem maximalIdeal_truncatedPoly_eq_span_X (p c : ℕ) [Fact p.Prime] [NeZero c] :
    IsLocalRing.maximalIdeal (TruncatedPoly p c) =
      Ideal.span
        {Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) Polynomial.X} := by
  have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (NeZero.ne c)
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_truncatedPoly_iff hc, not_not,
    mem_span_X_iff_coeff_zero hc]

/-- The $c$-th power of the maximal ideal of `TruncatedPoly p c` (`p` prime, `c ≠ 0`) is
trivial: $\mathfrak{m}^c = \bot$. -/
theorem maximalIdeal_truncatedPoly_pow_eq_bot (p c : ℕ) [Fact p.Prime] [NeZero c] :
    IsLocalRing.maximalIdeal (TruncatedPoly p c) ^ c = ⊥ := by
  rw [maximalIdeal_truncatedPoly_eq_span_X, Ideal.span_singleton_pow, X_bar_pow_eq_zero,
    Ideal.span_singleton_eq_bot]

/-- Explicit ring isomorphism between the residue field of `TruncatedPoly p c` (`p` prime,
`c ≠ 0`) and `ZMod p`. -/
noncomputable def truncatedPolyResidueFieldEquiv (p c : ℕ) [Fact p.Prime] [NeZero c] :
    (TruncatedPoly p c ⧸ IsLocalRing.maximalIdeal (TruncatedPoly p c)) ≃+* ZMod p :=
  let hc : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (NeZero.ne c)
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal (TruncatedPoly p c))
      (constantCoeffHom p c hc) fun x hx ↦ by
        rw [constantCoeffHom_apply]
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_truncatedPoly_iff hc,
          not_not] at hx)
    ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal (TruncatedPoly p c))).comp
      ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c})).comp Polynomial.C))
    (by ext a; simp [Ideal.Quotient.lift_mk, constantCoeffHom_apply, Polynomial.coeff_C_zero])
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.id_apply]
      apply Ideal.Quotient.eq.mpr
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_truncatedPoly_iff hc, not_not,
        map_sub, Pi.sub_apply, constantCoeffHom_apply, truncatedPolyEquivPi_mk,
        Polynomial.coeff_C_zero, sub_self])

/-- Evaluation of `truncatedPolyResidueFieldEquiv` on a residue class modulo the maximal
ideal. -/
@[simp]
theorem truncatedPolyResidueFieldEquiv_mk (p c : ℕ) [Fact p.Prime] [NeZero c]
    (x : TruncatedPoly p c) :
    truncatedPolyResidueFieldEquiv p c (Ideal.Quotient.mk _ x) =
      truncatedPolyEquivPi p c x ⟨0, Nat.one_le_iff_ne_zero.mpr (NeZero.ne c)⟩ := by rfl

/-- Inverse evaluation of `truncatedPolyResidueFieldEquiv` on `a : ZMod p`. -/
@[simp]
theorem truncatedPolyResidueFieldEquiv_symm_apply (p c : ℕ) [Fact p.Prime] [NeZero c]
    (a : ZMod p) :
    (truncatedPolyResidueFieldEquiv p c).symm a =
      Ideal.Quotient.mk _
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) (Polynomial.C a)) := by
  rfl

/-- For `2 ≤ c` and `p` prime, `TruncatedPoly p c` is not reduced. -/
theorem not_isReduced_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc2 : 2 ≤ c) :
    ¬ IsReduced (TruncatedPoly p c) := by
  intro _
  let xBar : TruncatedPoly p c :=
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) Polynomial.X
  have hx0 : xBar = 0 := IsNilpotent.eq_zero ⟨c, X_bar_pow_eq_zero p c⟩
  have h1 : truncatedPolyEquivPi p c xBar ⟨1, hc2⟩ = 1 := by
    rw [truncatedPolyEquivPi_mk, Polynomial.coeff_X_one]
  rw [hx0, map_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1

/-- Characterization of zero divisors in `TruncatedPoly p c` (`1 ≤ c`, `p` prime) by
vanishing constant coefficient. -/
theorem mem_zeroDivisors_truncatedPoly_iff {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c)
    (x : TruncatedPoly p c) :
    x ∈ Ring.zeroDivisors (TruncatedPoly p c) ↔
      truncatedPolyEquivPi p c x ⟨0, hc⟩ = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
  · have hnu := Ring.not_isUnit_of_mem_zeroDivisors hx
    rwa [isUnit_truncatedPoly_iff hc, not_not] at hnu
  · rw [Ring.mem_zeroDivisors_iff]
    let s : TruncatedPoly p c :=
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ c}) Polynomial.X) ^ (c - 1)
    have hs_ne : s ≠ 0 := fun hs0 ↦ by
      have hk : truncatedPolyEquivPi p c s ⟨c - 1, by omega⟩ = 1 := by simp [s]
      rw [hs0, map_zero, Pi.zero_apply] at hk
      exact zero_ne_one hk
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ((mem_span_X_iff_coeff_zero hc x).mpr hx0)
    refine ⟨s, hs_ne, ?_⟩
    rw [hy]
    calc (Ideal.Quotient.mk _ Polynomial.X * y) * s
        = y * ((Ideal.Quotient.mk _ Polynomial.X) ^ 1 *
            (Ideal.Quotient.mk _ Polynomial.X) ^ (c - 1)) := by simp [s]; ring
      _ = y * (Ideal.Quotient.mk _ Polynomial.X) ^ c := by rw [← pow_add, Nat.add_sub_cancel' hc]
      _ = 0 := by rw [X_bar_pow_eq_zero, mul_zero]

/-- Characterization of nonzero zero divisors in `TruncatedPoly p c` (`1 ≤ c`, `p` prime). -/
theorem mem_nonZeroZeroDivisors_truncatedPoly_iff {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c)
    (x : TruncatedPoly p c) :
    x ∈ Ring.nonZeroZeroDivisors (TruncatedPoly p c) ↔
      x ≠ 0 ∧ truncatedPolyEquivPi p c x ⟨0, hc⟩ = 0 := by
  rw [Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors, mem_zeroDivisors_truncatedPoly_iff hc]

private lemma card_subtype_ne_zero {α : Type*} [Fintype α] [DecidableEq α] [Zero α] :
    Fintype.card {a : α // a ≠ 0} = Fintype.card α - 1 := by
  have hbij : Fintype.card {a : α // a ≠ 0} = (Finset.univ.erase (0 : α)).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_of_bijective
      (f := fun a ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ a.1⟩⟩)
      ⟨fun a b h ↦ Subtype.ext (Subtype.mk.inj h),
       fun b ↦ ⟨⟨b.1, (Finset.mem_erase.mp b.2).1⟩, rfl⟩⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-! ### 3. Minimal Degree, Strata Partition, and Zero-Divisor Graph Structure -/

namespace TruncatedPoly

private lemma exists_coeff_ne_zero {p c : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    ({k : ℕ | ∃ hk : k < c, truncatedPolyEquivPi p c x.1 ⟨k, hk⟩ ≠ 0}).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  refine x.2.1 ((truncatedPolyEquivPi p c).injective <| funext fun k ↦ ?_)
  rw [map_zero, Pi.zero_apply]
  by_contra hk
  have hmem : (k : ℕ) ∈ {d : ℕ | ∃ hd : d < c, truncatedPolyEquivPi p c x.1 ⟨d, hd⟩ ≠ 0} :=
    ⟨k.2, hk⟩
  rw [h] at hmem
  exact hmem

/-- The minimal degree $\mathrm{mindeg}(x) \in \{1, \dots, c - 1\}$ of a nonzero zero divisor `x`
in `TruncatedPoly p c`, defined as the least index `k < c` with nonzero coordinate. -/
noncomputable def minDeg {p c : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) : ℕ :=
  sInf {k : ℕ | ∃ hk : k < c, truncatedPolyEquivPi p c x.1 ⟨k, hk⟩ ≠ 0}

/-- Definitional unfolding of `TruncatedPoly.minDeg`. -/
theorem minDeg_def {p c : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    minDeg x = sInf {k : ℕ | ∃ hk : k < c, truncatedPolyEquivPi p c x.1 ⟨k, hk⟩ ≠ 0} := by rfl

/-- Every nonzero zero divisor in `TruncatedPoly p c` has `minDeg x < c`. -/
theorem minDeg_lt {p c : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) : minDeg x < c :=
  (Set.mem_ofPred.mp (Nat.sInf_mem (exists_coeff_ne_zero x))).1

/-- The coordinate at `minDeg x` of a nonzero zero divisor `x` is nonzero. -/
theorem coeff_minDeg_ne_zero {p c : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    truncatedPolyEquivPi p c x.1 ⟨minDeg x, minDeg_lt x⟩ ≠ 0 :=
  (Set.mem_ofPred.mp (Nat.sInf_mem (exists_coeff_ne_zero x))).2

/-- Every coordinate strictly below `minDeg x` vanishes. -/
theorem coeff_eq_zero_of_lt_minDeg {p c : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) {k : Fin c}
    (hk : (k : ℕ) < minDeg x) : truncatedPolyEquivPi p c x.1 k = 0 := by
  by_contra hne; exact not_lt_of_ge (Nat.sInf_le (Set.mem_ofPred.mpr ⟨k.2, hne⟩)) hk

/-- Every nonzero zero divisor in `TruncatedPoly p c` has `1 ≤ minDeg x`. -/
theorem one_le_minDeg {p c : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    1 ≤ minDeg x := by
  have hlt := minDeg_lt x
  have hc : 1 ≤ c := by omega
  obtain ⟨_, hx0⟩ := (mem_nonZeroZeroDivisors_truncatedPoly_iff hc x.1).mp x.2
  by_contra! hm0
  have hfin : (⟨minDeg x, hlt⟩ : Fin c) = ⟨0, hc⟩ := Fin.ext (by dsimp; omega)
  exact coeff_minDeg_ne_zero x (hfin ▸ hx0)

/-- Uniqueness characterization of `TruncatedPoly.minDeg`. -/
theorem minDeg_eq_iff {p c : ℕ} [Fact p.Prime]
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)} {i : ℕ} :
    minDeg x = i ↔
      ∃ hi : i < c, truncatedPolyEquivPi p c x.1 ⟨i, hi⟩ ≠ 0 ∧
        ∀ k : Fin c, (k : ℕ) < i → truncatedPolyEquivPi p c x.1 k = 0 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨minDeg_lt x, coeff_minDeg_ne_zero x, fun k hk ↦ coeff_eq_zero_of_lt_minDeg x hk⟩
  · rintro ⟨hi, hne, hzero⟩
    have hle : minDeg x ≤ i := Nat.sInf_le (Set.mem_ofPred.mpr ⟨hi, hne⟩)
    by_contra hne_i
    exact coeff_minDeg_ne_zero x (hzero ⟨minDeg x, minDeg_lt x⟩ (lt_of_le_of_ne hle hne_i))

/-- Two nonzero zero divisors in `TruncatedPoly p c` multiply to zero if and only if the sum
of their minimal degrees is at least `c`. -/
theorem mul_eq_zero_iff_le_add_minDeg {p c : ℕ} [Fact p.Prime]
    (x y : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    (x : TruncatedPoly p c) * (y : TruncatedPoly p c) = 0 ↔
      c ≤ minDeg x + minDeg y := by
  refine ⟨fun hmul ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hlt
    have hk := congrFun (congrArg (truncatedPolyEquivPi p c) hmul) ⟨minDeg x + minDeg y, hlt⟩
    rw [map_zero, Pi.zero_apply, truncatedPolyEquivPi_mul] at hk
    let idx : Fin c × Fin c := (⟨minDeg x, minDeg_lt x⟩, ⟨minDeg y, minDeg_lt y⟩)
    have hsingle :
        (∑ ij ∈ Finset.univ.filter
            (fun ij : Fin c × Fin c ↦ (ij.1 : ℕ) + (ij.2 : ℕ) = minDeg x + minDeg y),
          truncatedPolyEquivPi p c x.1 ij.1 * truncatedPolyEquivPi p c y.1 ij.2) =
        truncatedPolyEquivPi p c x.1 ⟨minDeg x, minDeg_lt x⟩ *
          truncatedPolyEquivPi p c y.1 ⟨minDeg y, minDeg_lt y⟩ := by
      refine Finset.sum_eq_single idx (fun ij hij hne ↦ ?_) (fun hmem ↦ by simp [idx] at hmem)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hpair : (ij.1 : ℕ) ≠ minDeg x ∨ (ij.2 : ℕ) ≠ minDeg y := by
        by_contra! heq
        exact hne (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
      rcases (by omega : (ij.1 : ℕ) < minDeg x ∨ (ij.2 : ℕ) < minDeg y) with h1 | h2
      · rw [coeff_eq_zero_of_lt_minDeg x h1, zero_mul]
      · rw [coeff_eq_zero_of_lt_minDeg y h2, mul_zero]
    rw [hsingle] at hk
    exact mul_ne_zero (coeff_minDeg_ne_zero x) (coeff_minDeg_ne_zero y) hk
  · apply (truncatedPolyEquivPi p c).injective
    rw [map_zero]
    ext k
    rw [Pi.zero_apply, truncatedPolyEquivPi_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hklt : (k : ℕ) < minDeg x + minDeg y := k.2.trans_le hle
    rcases (by omega : (ij.1 : ℕ) < minDeg x ∨ (ij.2 : ℕ) < minDeg y) with h1 | h2
    · rw [coeff_eq_zero_of_lt_minDeg x h1, zero_mul]
    · rw [coeff_eq_zero_of_lt_minDeg y h2, mul_zero]

/-- Adjacency in `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` in terms of minimal
degrees. -/
theorem zeroDivisorGraph_adj_iff_minDeg {p c : ℕ} [Fact p.Prime]
    (x y : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).Adj x y ↔
      x ≠ y ∧ c ≤ minDeg x + minDeg y := by
  rw [SimpleGraph.zeroDivisorGraph_adj, mul_eq_zero_iff_le_add_minDeg]

/-- The minimal-degree stratum $V_i = \{x \in Z^*(R) \mid \mathrm{mindeg}(x) = i\}$. -/
noncomputable def minDegStratum (p c : ℕ) [Fact p.Prime] (i : ℕ) :
    Finset (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :=
  Finset.univ.filter fun x ↦ minDeg x = i

/-- Definitional unfolding of `TruncatedPoly.minDegStratum`. -/
theorem minDegStratum_def (p c : ℕ) [Fact p.Prime] (i : ℕ) :
    minDegStratum p c i = Finset.univ.filter fun x ↦ minDeg x = i := by rfl

/-- Membership characterization for `TruncatedPoly.minDegStratum`. -/
@[simp, grind =]
theorem mem_minDegStratum_iff {p c : ℕ} [Fact p.Prime] {i : ℕ}
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)} :
    x ∈ minDegStratum p c i ↔ minDeg x = i := by simp [minDegStratum]

/-- Distinct minimal-degree strata are disjoint. -/
theorem disjoint_minDegStratum_of_ne {p c : ℕ} [Fact p.Prime] {i j : ℕ} (hij : i ≠ j) :
    Disjoint (minDegStratum p c i) (minDegStratum p c j) :=
  Finset.disjoint_left.mpr fun _ hxi hxj ↦
    hij ((mem_minDegStratum_iff.mp hxi).symm.trans (mem_minDegStratum_iff.mp hxj))

/-- The strata $V_1, \dots, V_{c - 1}$ partition `Ring.nonZeroZeroDivisors (TruncatedPoly p c)`
for `1 ≤ c`. -/
theorem biUnion_minDegStratum_eq_univ {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c) :
    (Finset.Icc 1 (c - 1)).biUnion (minDegStratum p c) = Finset.univ := by
  rcases eq_or_lt_of_le hc with rfl | hc2
  · have : IsEmpty (Ring.nonZeroZeroDivisors (TruncatedPoly p 1)) :=
      isEmpty_nonZeroZeroDivisors_truncatedPoly_of_le_one (le_refl 1)
    exact Subsingleton.elim _ _
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_minDegStratum_iff, Finset.mem_univ,
      iff_true]
    exact ⟨minDeg x, ⟨one_le_minDeg x, Nat.le_sub_one_of_lt (minDeg_lt x)⟩, rfl⟩

/-- Explicit equivalence between the `i`-th minimal-degree stratum (`1 ≤ i < c`) and pairs
consisting of a nonzero leading coefficient in `ZMod p` and `c - 1 - i` free higher coordinates. -/
noncomputable def minDegStratumEquiv {p c : ℕ} [Fact p.Prime] {i : ℕ} (hi1 : 1 ≤ i) (hic : i < c) :
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c) // x ∈ minDegStratum p c i} ≃
      {u : ZMod p // u ≠ 0} × (Fin (c - 1 - i) → ZMod p) :=
  let buildCoord (u : ZMod p) (tail : Fin (c - 1 - i) → ZMod p) (k : Fin c) : ZMod p :=
    if hk_lt : (k : ℕ) < i then 0
    else if hk_eq : (k : ℕ) = i then u
    else tail ⟨(k : ℕ) - (i + 1), by omega⟩
  { toFun := fun x ↦
      ⟨⟨truncatedPolyEquivPi p c x.1.1 ⟨i, hic⟩, by
          have hxi : minDeg x.1 = i := mem_minDegStratum_iff.mp x.2
          have hfin : (⟨minDeg x.1, minDeg_lt x.1⟩ : Fin c) = ⟨i, hic⟩ := Fin.ext hxi
          exact hfin ▸ coeff_minDeg_ne_zero x.1⟩,
       fun j ↦ truncatedPolyEquivPi p c x.1.1 ⟨i + 1 + j.1, by omega⟩⟩
    invFun := fun ut ↦
      have hc : 1 ≤ c := by omega
      have hmem : (truncatedPolyEquivPi p c).symm (buildCoord ut.1.1 ut.2) ∈
          Ring.nonZeroZeroDivisors (TruncatedPoly p c) := by
        rw [mem_nonZeroZeroDivisors_truncatedPoly_iff hc, LinearEquiv.apply_symm_apply]
        refine ⟨fun h0 ↦ ut.1.2 ?_, by simp [buildCoord, show (0 : ℕ) < i from hi1]⟩
        have ha0 : buildCoord ut.1.1 ut.2 = 0 :=
          (LinearEquiv.map_eq_zero_iff (truncatedPolyEquivPi p c).symm).mp h0
        simpa [buildCoord] using congrFun ha0 ⟨i, hic⟩
      ⟨⟨(truncatedPolyEquivPi p c).symm (buildCoord ut.1.1 ut.2), hmem⟩, by
        rw [mem_minDegStratum_iff, minDeg_eq_iff]
        refine ⟨hic, ?_, fun k hk ↦ ?_⟩
        · rw [LinearEquiv.apply_symm_apply]; simpa [buildCoord] using ut.1.2
        · rw [LinearEquiv.apply_symm_apply]; simp [buildCoord, hk]⟩
    left_inv := fun x ↦ by
      have hxi : minDeg x.1 = i := mem_minDegStratum_iff.mp x.2
      ext1; ext1
      apply (truncatedPolyEquivPi p c).injective
      rw [LinearEquiv.apply_symm_apply]
      ext k
      by_cases hk_lt : (k : ℕ) < i
      · have hk_min : (k : ℕ) < minDeg x.1 := by omega
        simpa [buildCoord, hk_lt] using (coeff_eq_zero_of_lt_minDeg x.1 hk_min).symm
      · by_cases hk_eq : (k : ℕ) = i
        · have hfin : (⟨i, hic⟩ : Fin c) = k := Fin.ext hk_eq.symm
          simp [buildCoord, hk_eq, hfin]
        · have hfin : (⟨i + 1 + ((k : ℕ) - (i + 1)), by have := k.2; omega⟩ : Fin c) = k :=
            Fin.ext (by dsimp; omega)
          simp [buildCoord, hk_lt, hk_eq, hfin]
    right_inv := fun ⟨u, tail⟩ ↦ by
      ext
      · change truncatedPolyEquivPi p c
          ((truncatedPolyEquivPi p c).symm (buildCoord u.1 tail)) ⟨i, hic⟩ = u.1
        rw [LinearEquiv.apply_symm_apply]
        simp [buildCoord]
      · next j =>
        change truncatedPolyEquivPi p c
          ((truncatedPolyEquivPi p c).symm (buildCoord u.1 tail)) ⟨i + 1 + j.1, _⟩ = tail j
        rw [LinearEquiv.apply_symm_apply]
        have h1 : ¬ (i + 1 + j.1 < i) := by omega
        have h2 : ¬ (i + 1 + j.1 = i) := by omega
        simp [buildCoord, h1, h2] }

/-- Exact cardinality of the `i`-th minimal-degree stratum (`1 ≤ i < c`):
$|V_i| = (p - 1) p^{c - 1 - i}$. -/
theorem card_minDegStratum {p c : ℕ} [Fact p.Prime] {i : ℕ} (hi1 : 1 ≤ i) (hic : i < c) :
    (minDegStratum p c i).card = (p - 1) * p ^ (c - 1 - i) := by
  rw [← Fintype.card_coe, Fintype.card_congr (minDegStratumEquiv hi1 hic), Fintype.card_prod,
    card_subtype_ne_zero, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma sigma_subtype_ext {ι α : Type*} {P : ι → α → Prop}
    {u v : Σ i, {x : α // P i x}} (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) : u = v := by
  rcases u with ⟨i, x, hx⟩; rcases v with ⟨j, y, hy⟩; dsimp at h1 h2; subst h1 h2; rfl

private noncomputable def stratumDecompEquiv (p c : ℕ) [Fact p.Prime] :
    Ring.nonZeroZeroDivisors (TruncatedPoly p c) ≃
      Σ i : Fin (c - 1), ↥(minDegStratum p c (i.1 + 1)) where
  toFun x :=
    ⟨⟨minDeg x - 1, by have := one_le_minDeg x; have := minDeg_lt x; omega⟩,
     ⟨x, by rw [mem_minDegStratum_iff]; dsimp; have := one_le_minDeg x; omega⟩⟩
  invFun u := u.2.1
  left_inv _ := rfl
  right_inv u := by
    have hxi : minDeg u.2.1 = u.1.1 + 1 := mem_minDegStratum_iff.mp u.2.2
    exact sigma_subtype_ext (Fin.ext (by dsimp; omega)) rfl

private lemma card_subtype_minDegStratum_succ {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    (i : Fin (c - 1)) :
    Fintype.card ↥(minDegStratum p c (i.1 + 1)) = (p - 1) * p ^ (c - 2 - i.1) := by
  have hi_lt : i.1 + 1 < c :=
    (Nat.add_lt_add_right i.2 1).trans_eq (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hc))
  rw [Fintype.card_coe, card_minDegStratum (Nat.le_add_left 1 i.1) hi_lt,
    show c - 1 - (i.1 + 1) = c - 2 - i.1 by omega]

/-- Total equivalence decomposing `Ring.nonZeroZeroDivisors (TruncatedPoly p c)` (`2 ≤ c`)
across the `c - 1` minimal-degree strata indexed by `i : Fin (c - 1)` (representing minimal degree
`i.1 + 1`), each of cardinality `(p - 1) * p ^ (c - 2 - i.1)`. -/
noncomputable def stratumSigmaEquiv (p c : ℕ) [Fact p.Prime] (hc : 2 ≤ c) :
    Ring.nonZeroZeroDivisors (TruncatedPoly p c) ≃
      Σ i : Fin (c - 1), Fin ((p - 1) * p ^ (c - 2 - i.1)) :=
  (stratumDecompEquiv p c).trans <|
    Equiv.sigmaCongrRight fun i ↦ Fintype.equivFinOfCardEq (card_subtype_minDegStratum_succ hc i)

/-- Minimal degree of `(stratumSigmaEquiv p c hc).symm u` is `u.1.1 + 1`. -/
@[simp, grind =]
theorem minDeg_stratumSigmaEquiv_symm {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    (u : Σ i : Fin (c - 1), Fin ((p - 1) * p ^ (c - 2 - i.1))) :
    minDeg ((stratumSigmaEquiv p c hc).symm u) = u.1.1 + 1 := by
  rcases u with ⟨i, k⟩
  let y : ↥(minDegStratum p c (i.1 + 1)) :=
    (Fintype.equivFinOfCardEq (card_subtype_minDegStratum_succ hc i)).symm k
  exact mem_minDegStratum_iff.mp y.2

/-- Stratum index of `stratumSigmaEquiv p c hc x` equals `minDeg x - 1`. -/
@[simp, grind =]
theorem fst_stratumSigmaEquiv_val {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    ((stratumSigmaEquiv p c hc x).1 : ℕ) = minDeg x - 1 := by rfl

private lemma sum_pred_mul_pow_range {p : ℕ} (hp : 1 ≤ p) (K : ℕ) :
    ∑ t ∈ Finset.range K, (p - 1) * p ^ t = p ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 1 ≤ p ^ K := Nat.one_le_pow K p hp
    have hmul : p ^ K + (p - 1) * p ^ K = p ^ (K + 1) := by
      rw [show p ^ K + (p - 1) * p ^ K = (1 + (p - 1)) * p ^ K by ring,
        Nat.add_sub_of_le hp, pow_succ']
    omega

/-- Geometric tail-sum formula for minimal-degree strata cardinalities (`2 ≤ c`,
`1 ≤ m ≤ c - 1`): $\sum_{j = m}^{c - 1} |V_j| = p^{c - m} - 1$. -/
theorem sum_card_minDegStratum_Icc {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) {m : ℕ}
    (hm1 : 1 ≤ m) (hmc : m ≤ c - 1) :
    ∑ j ∈ Finset.Icc m (c - 1), (minDegStratum p c j).card = p ^ (c - m) - 1 := by
  have hc1 : 1 ≤ c := le_trans (by decide : 1 ≤ 2) hc
  have hcongr :
      ∑ j ∈ Finset.Icc m (c - 1), (minDegStratum p c j).card =
        ∑ j ∈ Finset.Icc m (c - 1), (p - 1) * p ^ (c - 1 - j) :=
    Finset.sum_congr rfl fun j hj ↦
      card_minDegStratum (hm1.trans (Finset.mem_Icc.mp hj).1)
        ((Nat.lt_add_one_iff.mpr (Finset.mem_Icc.mp hj).2).trans_eq (Nat.sub_add_cancel hc1))
  rw [hcongr]
  have hbij :
      (∑ j ∈ Finset.Icc m (c - 1), (p - 1) * p ^ (c - 1 - j)) =
        ∑ t ∈ Finset.range (c - m), (p - 1) * p ^ t :=
    Finset.sum_nbij' (fun j ↦ c - 1 - j) (fun t ↦ c - 1 - t)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun t ht ↦ by rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
      (fun t ht ↦ by rw [Finset.mem_range] at ht; omega)
      (fun _ _ ↦ rfl)
  rw [hbij, sum_pred_mul_pow_range (Fact.out : p.Prime).one_lt.le]

/-- Exact open neighborhood of a vertex `x ∈ minDegStratum p c i` in
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)`. -/
theorem neighborFinset_eq_of_mem_minDegStratum {p c : ℕ} [Fact p.Prime] {i : ℕ}
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)} (hx : x ∈ minDegStratum p c i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).neighborFinset x =
      ((Finset.Icc (c - i) (c - 1)).biUnion (minDegStratum p c)).erase x := by
  have hxi : minDeg x = i := mem_minDegStratum_iff.mp hx
  have hic : i < c := hxi ▸ minDeg_lt x
  ext y
  simp only [SimpleGraph.mem_neighborFinset, zeroDivisorGraph_adj_iff_minDeg, Finset.mem_erase,
    Finset.mem_biUnion, Finset.mem_Icc, mem_minDegStratum_iff]
  have hyc : minDeg y < c := minDeg_lt y
  refine ⟨fun ⟨hne, hle⟩ ↦ ⟨hne.symm, minDeg y, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
  rintro ⟨hne, j, ⟨hjl, _⟩, rfl⟩
  exact ⟨hne.symm, by omega⟩

/-- Exact vertex degree of `x ∈ minDegStratum p c i` in
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)`. -/
theorem degree_of_mem_minDegStratum {p c : ℕ} [Fact p.Prime] {i : ℕ}
    {x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)} (hx : x ∈ minDegStratum p c i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).degree x =
      if 2 * i < c then p ^ i - 1 else p ^ i - 2 := by
  have hxi : minDeg x = i := mem_minDegStratum_iff.mp hx
  have hi1 : 1 ≤ i := hxi ▸ one_le_minDeg x
  have hic : i < c := hxi ▸ minDeg_lt x
  have hc2 : 2 ≤ c := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_of_mem_minDegStratum hx]
  set U := (Finset.Icc (c - i) (c - 1)).biUnion (minDegStratum p c)
  have hU_card : U.card = p ^ i - 1 := by
    rw [Finset.card_biUnion (fun _ _ _ _ hab ↦ disjoint_minDegStratum_of_ne hab),
      sum_card_minDegStratum_Icc hc2 (by omega) (by omega), show c - (c - i) = i by omega]
  have hxU : x ∈ U ↔ ¬ 2 * i < c := by
    simp only [U, Finset.mem_biUnion, Finset.mem_Icc, mem_minDegStratum_iff, hxi]
    exact ⟨fun ⟨j, ⟨hjl, _⟩, hji⟩ ↦ by omega, fun _ ↦ ⟨i, ⟨by omega, by omega⟩, rfl⟩⟩
  split_ifs with hlt
  · rw [Finset.erase_eq_of_notMem (fun hm ↦ hxU.mp hm hlt), hU_card]
  · rw [Finset.card_erase_of_mem (hxU.mpr hlt), hU_card]; omega

/-- Vertex degree in `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` directly in terms of
`minDeg x`. -/
theorem degree_eq_ite_minDeg {p c : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).degree x =
      if 2 * minDeg x < c then p ^ minDeg x - 1 else p ^ minDeg x - 2 :=
  degree_of_mem_minDegStratum (mem_minDegStratum_iff.mpr rfl)

/-- When `2 * i < c`, `minDegStratum p c i` is an independent set in the zero-divisor graph. -/
theorem isIndepSet_minDegStratum_of_two_mul_lt {p c : ℕ} [Fact p.Prime] {i : ℕ} (h : 2 * i < c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).IsIndepSet
      (minDegStratum p c i : Set (Ring.nonZeroZeroDivisors (TruncatedPoly p c))) := by
  intro x hx y hy _ hadj
  rw [Finset.mem_coe, mem_minDegStratum_iff] at hx hy
  rw [zeroDivisorGraph_adj_iff_minDeg, hx, hy] at hadj
  omega

/-- When `c ≤ 2 * i`, `minDegStratum p c i` is a clique in the zero-divisor graph. -/
theorem isClique_minDegStratum_of_le_two_mul {p c : ℕ} [Fact p.Prime] {i : ℕ} (h : c ≤ 2 * i) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).IsClique
      (minDegStratum p c i : Set (Ring.nonZeroZeroDivisors (TruncatedPoly p c))) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_minDegStratum_iff] at hx hy
  rw [zeroDivisorGraph_adj_iff_minDeg, hx, hy]
  exact ⟨hxy, by omega⟩

/-- For `2 ≤ c`, the top stratum `minDegStratum p c (c - 1)` is nonempty (of size `p - 1`). -/
theorem minDegStratum_sub_one_nonempty {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (minDegStratum p c (c - 1)).Nonempty := by
  rw [← Finset.card_pos, card_minDegStratum (by omega) (by omega)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  simp only [Nat.sub_self, pow_zero, mul_one]
  omega

/-- Every vertex in the top stratum `minDegStratum p c (c - 1)` (`2 ≤ c`) is universal: it is
adjacent to every other vertex of `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)`. -/
theorem adj_iff_ne_of_mem_minDegStratum_sub_one {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c)
    {u : Ring.nonZeroZeroDivisors (TruncatedPoly p c)}
    (hu : u ∈ minDegStratum p c (c - 1))
    (v : Ring.nonZeroZeroDivisors (TruncatedPoly p c)) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).Adj u v ↔ u ≠ v := by
  have hui : minDeg u = c - 1 := mem_minDegStratum_iff.mp hu
  have hv1 : 1 ≤ minDeg v := one_le_minDeg v
  rw [zeroDivisorGraph_adj_iff_minDeg, hui]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, by omega⟩⟩

end TruncatedPoly

/-! ### 4. Total Nonzero Zero-Divisor Count, Connectedness, Diameter, and Domination -/

/-- Cardinality of `Ring.nonZeroZeroDivisors (TruncatedPoly p c)` for `1 ≤ c` and `p`
prime: $|Z^*(R)| = p^{c - 1} - 1$. -/
theorem card_nonZeroZeroDivisors_truncatedPoly {p c : ℕ} [Fact p.Prime] (hc : 1 ≤ c) :
    Fintype.card (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) = p ^ (c - 1) - 1 := by
  rcases eq_or_lt_of_le hc with rfl | hc2
  · have : IsEmpty (Ring.nonZeroZeroDivisors (TruncatedPoly p 1)) :=
      isEmpty_nonZeroZeroDivisors_truncatedPoly_of_le_one (le_refl 1)
    simp
  · rw [← Finset.card_univ, ← TruncatedPoly.biUnion_minDegStratum_eq_univ hc,
      Finset.card_biUnion (fun _ _ _ _ hab ↦ TruncatedPoly.disjoint_minDegStratum_of_ne hab),
      TruncatedPoly.sum_card_minDegStratum_Icc hc2 (le_refl 1) (by omega)]

/-- For `2 ≤ c` and `p` prime, `SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` is
connected. -/
theorem zeroDivisorGraph_truncatedPoly_connected {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).Connected := by
  obtain ⟨w, hw⟩ := TruncatedPoly.minDegStratum_sub_one_nonempty (p := p) hc
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨w, fun v ↦ ?_⟩
  by_cases h : w = v
  · subst h; exact SimpleGraph.Reachable.refl w
  · exact ((TruncatedPoly.adj_iff_ne_of_mem_minDegStratum_sub_one hc hw v).mpr h).reachable

/-- For `2 ≤ c` and `p` prime, the diameter of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` is at most `2`. -/
theorem zeroDivisorGraph_truncatedPoly_diam_le_two {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).diam ≤ 2 := by
  set G := SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)
  obtain ⟨w, hw⟩ := TruncatedPoly.minDegStratum_sub_one_nonempty (p := p) hc
  have hediam : G.ediam ≤ 2 := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    have huw : G.edist u w ≤ 1 := by
      by_cases h : u = w
      · subst h; simp
      · exact ((TruncatedPoly.adj_iff_ne_of_mem_minDegStratum_sub_one hc hw u).mpr
          (Ne.symm h)).symm.toWalk.edist_le
    have hwv : G.edist w v ≤ 1 := by
      by_cases h : w = v
      · subst h; simp
      · exact ((TruncatedPoly.adj_iff_ne_of_mem_minDegStratum_sub_one hc hw v).mpr
          h).toWalk.edist_le
    calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
      _ ≤ 1 + 1 := add_le_add huw hwv
      _ = 2 := by norm_num
  exact ENat.toNat_le_toNat hediam (by decide)

/-- For `3 ≤ c` and `p` prime, the diameter of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` equals `2`. -/
theorem zeroDivisorGraph_truncatedPoly_diam_eq_two {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).diam = 2 := by
  apply le_antisymm (zeroDivisorGraph_truncatedPoly_diam_le_two (by omega))
  set G := SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)
  have hcard1 : 1 < (TruncatedPoly.minDegStratum p c 1).card := by
    rw [TruncatedPoly.card_minDegStratum (le_refl 1) (by omega)]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpow : 2 ≤ p ^ (c - 1 - 1) :=
      le_trans hp2 (Nat.le_self_pow (by omega : c - 1 - 1 ≠ 0) p)
    calc 1 < 1 * 2 := by decide
      _ ≤ (p - 1) * p ^ (c - 1 - 1) := Nat.mul_le_mul (by omega) hpow
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard1
  have hnadj : ¬ G.Adj u v :=
    TruncatedPoly.isIndepSet_minDegStratum_of_two_mul_lt (by omega : 2 * 1 < c) hu hv huv
  have hconn := zeroDivisorGraph_truncatedPoly_connected (p := p) (by omega : 2 ≤ c)
  have hediam_ne : G.ediam ≠ ⊤ := by
    have : Nonempty (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) := ⟨u⟩
    exact G.connected_iff_ediam_ne_top.mp hconn
  have hdist_le : G.dist u v ≤ G.diam := G.dist_le_diam hediam_ne
  have hdist_pos : 0 < G.dist u v := hconn.pos_dist_of_ne huv
  have hdist_ne_one : G.dist u v ≠ 1 := fun h1 ↦ hnadj (G.dist_eq_one_iff_adj.mp h1)
  change 2 ≤ G.diam
  omega

/-- For `2 ≤ c` and `p` prime, the domination number of
`SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)` equals `1`. -/
theorem zeroDivisorGraph_truncatedPoly_dominationNumber {p c : ℕ} [Fact p.Prime] (hc : 2 ≤ c) :
    (SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)).dominationNumber = 1 := by
  set G := SimpleGraph.zeroDivisorGraph (TruncatedPoly p c)
  obtain ⟨w, hw⟩ := TruncatedPoly.minDegStratum_sub_one_nonempty (p := p) hc
  have : Nonempty (Ring.nonZeroZeroDivisors (TruncatedPoly p c)) := ⟨w⟩
  refine le_antisymm ?_ G.one_le_dominationNumber_of_nonempty
  have hdom : G.IsDominatingSet (({w} : Finset _) : Set _) := by
    rw [G.isDominatingSet_iff]
    intro u hu
    have huw : u ≠ w := by simpa using hu
    exact ⟨w, by simp,
      ((TruncatedPoly.adj_iff_ne_of_mem_minDegStratum_sub_one hc hw u).mpr huw.symm).symm⟩
  exact (G.dominationNumber_le_of_isDominatingSet hdom).trans_eq (Finset.card_singleton w)

end Papers.arxiv_2604_03101
