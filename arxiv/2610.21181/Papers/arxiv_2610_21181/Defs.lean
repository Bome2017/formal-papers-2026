module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Core Definitions for Polynomials with Exponents in Convex Cones and Hulls

This module defines the algebraic and complex-analytic objects studied in Sections 1--2 of
Duong Thi Thuy Van and Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`):

* exponent cones $\Gamma \subset \mathbb{R}_+^n$, generated cones $\Gamma_S = \mathbb{R}_+ S$,
  and exponent monoids $M_\Gamma = \Gamma \cap \mathbb{N}^n$;
* sparse polynomial spaces $\mathcal{P}^S_m$, cone polynomial algebras $\mathcal{P}^\Gamma$, and
  set-restricted polynomial algebras $\mathcal{P}^S$;
* polynomial hulls $\widehat{K}^{\mathcal{B}}$, rational hulls $\mathcal{R}_{\mathcal{B}}(K)$,
  $\mathcal{B}$-convexity, and rational convexity;
* monomial algebras, good exponents $G(\mathcal{B})$ and $G_\Gamma$, and good coordinate loci
  $U_{\mathcal{B}}$ and $U_\Gamma$;
* sparse polyhedra, uniform closures $A_{\mathcal{B}}(K) \subseteq C(K, \mathbb{C})$, the
  Oka--Weil approximation property, and the explicit `Prop` hypothesis for Sigurðardóttir's
  torus Oka--Weil theorem (`arXiv:2409.12132v3`, Theorem 1.1).

## Main declarations

* `Papers.arxiv_2610_21181.toRealVec`, `Papers.arxiv_2610_21181.IsExponentCone`,
  `Papers.arxiv_2610_21181.coneOfSet`, `Papers.arxiv_2610_21181.coneMonoid`: exponent
  cones and lattice exponent monoids.
* `Papers.arxiv_2610_21181.polyConeDegree`, `Papers.arxiv_2610_21181.polyCone`,
  `Papers.arxiv_2610_21181.polySet`, `Papers.arxiv_2610_21181.polySet_eq_polyCone`:
  polynomial spaces and algebras with exponents restricted to $m S$, $\Gamma$, and $S$.
* `Papers.arxiv_2610_21181.algHull`, `Papers.arxiv_2610_21181.algRationalHull`,
  `Papers.arxiv_2610_21181.rationalHull`, `Papers.arxiv_2610_21181.IsAlgConvex`,
  `Papers.arxiv_2610_21181.IsRationallyConvex`: polynomial and rational hulls with respect to
  unital subalgebras $\mathcal{B} \subseteq \mathbb{C}[z_1, \dots, z_n]$.
* `Papers.arxiv_2610_21181.IsMonomialAlgebra`, `Papers.arxiv_2610_21181.goodExponents`,
  `Papers.arxiv_2610_21181.goodLocus`, `Papers.arxiv_2610_21181.goodExponentsCone`,
  `Papers.arxiv_2610_21181.goodLocusCone`: good exponents and good coordinate charts.
* `Papers.arxiv_2610_21181.IsSparsePolyhedronAround`,
  `Papers.arxiv_2610_21181.uniformClosureAlg`, `Papers.arxiv_2610_21181.HasOkaWeilProperty`,
  `Papers.arxiv_2610_21181.SigurdardottirTorusOkaWeilProp`: sparse polyhedra, uniform closures
  on compact sets, the Oka--Weil property, and the named torus Oka--Weil hypothesis.

## Source correspondence

* Section 1 (`\label{eq:polyhedron}`, `\label{thmA}`--`\label{thmD}`) and Section 2:
  `coneOfSet`, `coneMonoid`, `polyConeDegree`, `polyCone`, `polySet`,
  `polySet_eq_polyCone`, `algHull`, `algRationalHull`, `rationalHull`, `IsMonomialAlgebra`,
  `goodExponents`, `goodLocus`, `goodExponentsCone`, `goodLocusCone`,
  `IsSparsePolyhedronAround`, `uniformClosureAlg`, `HasOkaWeilProperty`,
  `SigurdardottirTorusOkaWeilProp`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric MvPolynomial Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_21181

/-! ### Exponent Cones and Lattice Monoids -/

section Exponents

variable {n : ℕ}

/-- Embed a finitely supported multi-index `α : Fin n →₀ ℕ` into `Fin n → ℝ`. -/
noncomputable def toRealVec (α : Fin n →₀ ℕ) : Fin n → ℝ :=
  fun i ↦ (α i : ℝ)

@[simp]
theorem toRealVec_apply (α : Fin n →₀ ℕ) (i : Fin n) : toRealVec α i = (α i : ℝ) :=
  rfl

@[simp]
theorem toRealVec_zero : toRealVec (0 : Fin n →₀ ℕ) = 0 := by
  ext i; simp

@[simp]
theorem toRealVec_add (α β : Fin n →₀ ℕ) :
    toRealVec (α + β) = toRealVec α + toRealVec β := by
  ext i; simp [Nat.cast_add]

@[simp]
theorem toRealVec_nsmul (k : ℕ) (α : Fin n →₀ ℕ) :
    toRealVec (k • α) = (k : ℝ) • toRealVec α := by
  ext i; simp

/-- Embedding `Fin n →₀ ℕ` into `Fin n → ℝ` via `toRealVec` is injective. -/
theorem toRealVec_injective : Function.Injective (toRealVec (n := n)) := by
  intro α β h
  ext i
  exact Nat.cast_injective (congr_fun h i)

/-- The positive orthant `ℝ₊ⁿ = {x : Fin n → ℝ | ∀ i, 0 ≤ x i}`. -/
def positiveOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

@[simp]
theorem mem_positiveOrthant_iff {x : Fin n → ℝ} :
    x ∈ positiveOrthant n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Every natural multi-index `α` maps into the positive orthant `ℝ₊ⁿ`. -/
theorem toRealVec_mem_positiveOrthant (α : Fin n →₀ ℕ) :
    toRealVec α ∈ positiveOrthant n :=
  fun _ ↦ Nat.cast_nonneg _

/-- A convex cone `Γ : ConvexCone ℝ (Fin n → ℝ)` is an *exponent cone* in `ℝ₊ⁿ` if
`0 ∈ Γ` and `Γ ⊆ ℝ₊ⁿ`. -/
structure IsExponentCone (Γ : ConvexCone ℝ (Fin n → ℝ)) : Prop where
  zero_mem : (0 : Fin n → ℝ) ∈ Γ
  subset_positiveOrthant : (Γ : Set (Fin n → ℝ)) ⊆ positiveOrthant n

/-- The convex cone `Γ_S = ℝ₊ S` generated by a subset `S ⊆ ℝⁿ`. -/
def coneOfSet (S : Set (Fin n → ℝ)) : ConvexCone ℝ (Fin n → ℝ) :=
  ConvexCone.hull ℝ S

/-- Membership in `coneOfSet S` when `S` is convex and `0 ∈ S`: `x ∈ ℝ₊ S` iff `x = t • s`
for some `t ≥ 0` and `s ∈ S`. -/
theorem mem_coneOfSet_of_convex {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) (h0 : (0 : Fin n → ℝ) ∈ S)
    {x : Fin n → ℝ} :
    x ∈ coneOfSet S ↔ ∃ (t : ℝ) (s : Fin n → ℝ), 0 ≤ t ∧ s ∈ S ∧ x = t • s := by
  constructor
  · intro hx
    let C : ConvexCone ℝ (Fin n → ℝ) :=
      { carrier := {y | ∃ (t : ℝ) (s : Fin n → ℝ), 0 ≤ t ∧ s ∈ S ∧ y = t • s}
        smul_mem' := by
          rintro c hc _ ⟨t, s, ht, hs, rfl⟩
          exact ⟨c * t, s, mul_nonneg hc.le ht, hs, by rw [smul_smul]⟩
        add_mem' := by
          rintro _ ⟨t₁, s₁, ht₁, hs₁, rfl⟩ _ ⟨t₂, s₂, ht₂, hs₂, rfl⟩
          rcases (add_nonneg ht₁ ht₂).eq_or_lt with hsum0 | hsumpos
          · have ht10 : t₁ = 0 := by linarith
            have ht20 : t₂ = 0 := by linarith
            exact ⟨0, 0, le_rfl, h0, by simp [ht10, ht20]⟩
          · refine ⟨t₁ + t₂, (t₁ / (t₁ + t₂)) • s₁ + (t₂ / (t₁ + t₂)) • s₂, hsumpos.le,
              hS hs₁ hs₂ (div_nonneg ht₁ hsumpos.le) (div_nonneg ht₂ hsumpos.le) ?_, ?_⟩
            · rw [← add_div, div_self hsumpos.ne']
            · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsumpos.ne',
                mul_div_cancel₀ _ hsumpos.ne'] }
    have hSC : S ⊆ C := fun s hs ↦ ⟨1, s, zero_le_one, hs, by simp⟩
    exact (ConvexCone.hull_min hSC) hx
  · rintro ⟨t, s, ht, hs, rfl⟩
    rcases ht.eq_or_lt with rfl | htpos
    · rw [zero_smul]
      exact ConvexCone.subset_hull h0
    · exact (coneOfSet S).smul_mem htpos (ConvexCone.subset_hull hs)

/-- If `0 ∈ S` and `S ⊆ ℝ₊ⁿ`, then `coneOfSet S` is an exponent cone. -/
theorem isExponentCone_coneOfSet {S : Set (Fin n → ℝ)} (hS0 : (0 : Fin n → ℝ) ∈ S)
    (hSpos : S ⊆ positiveOrthant n) : IsExponentCone (coneOfSet S) where
  zero_mem := ConvexCone.subset_hull hS0
  subset_positiveOrthant := by
    let P : ConvexCone ℝ (Fin n → ℝ) :=
      { carrier := positiveOrthant n
        smul_mem' := fun c hc x hx i ↦ mul_nonneg hc.le (hx i)
        add_mem' := fun x hx y hy i ↦ add_nonneg (hx i) (hy i) }
    exact ConvexCone.hull_min (C := P) hSpos

/-- The additive submonoid `M_Γ = Γ ∩ ℕⁿ` of lattice points in an exponent cone `Γ`. -/
def coneMonoid (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    AddSubmonoid (Fin n →₀ ℕ) where
  carrier := {α | toRealVec α ∈ Γ}
  zero_mem' := by simpa using h0
  add_mem' {α β} hα hβ := by
    change toRealVec (α + β) ∈ Γ
    rw [toRealVec_add]
    exact Γ.add_mem hα hβ

@[simp]
theorem mem_coneMonoid_iff {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {α : Fin n →₀ ℕ} :
    α ∈ coneMonoid Γ h0 ↔ toRealVec α ∈ Γ :=
  Iff.rfl

/-! ### Restricted Polynomial Spaces and Algebras -/

/-- The `ℂ`-submodule `𝒫^S_m` of polynomials whose exponents lie in `m S ∩ ℕⁿ`. -/
noncomputable def polyConeDegree (S : Set (Fin n → ℝ)) (m : ℕ) :
    Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  Submodule.span ℂ {p | ∃ α : Fin n →₀ ℕ, toRealVec α ∈ (m : ℝ) • S ∧ p = monomial α 1}

/-- Membership characterization of `polyConeDegree S m` by exponent support. -/
theorem mem_polyConeDegree_iff {S : Set (Fin n → ℝ)} {m : ℕ} {p : MvPolynomial (Fin n) ℂ} :
    p ∈ polyConeDegree S m ↔ ∀ α ∈ p.support, toRealVec α ∈ (m : ℝ) • S := by
  constructor
  · intro hp
    change p ∈ Submodule.span ℂ _ at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      intro β hβ
      rw [support_monomial] at hβ
      split_ifs at hβ with h1
      · simp at hβ
      · simp only [Finset.mem_singleton] at hβ
        rwa [hβ]
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro α hα
      rcases Finset.mem_union.1 (support_add hα) with h | h
      · exact ihx α h
      · exact ihy α h
    | smul c x _ ihx =>
      intro α hα
      exact ihx α (support_smul hα)
  · intro hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have h1 : p.coeff α • monomial α (1 : ℂ) = monomial α (p.coeff α) := by
      simp [smul_monomial]
    rw [← h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hp α hα, rfl⟩)

/-- The unital `ℂ`-subalgebra `𝒫^Γ = ℂ[M_Γ]` of polynomials with exponents in `M_Γ`. -/
noncomputable def polyCone (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) :=
  Algebra.adjoin ℂ ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : ℂ)) '' (coneMonoid Γ h0 : Set _))

/-- A monomial `c * z^α` belongs to `polyCone Γ h0` whenever `α ∈ Γ`. -/
theorem monomial_mem_polyCone {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {α : Fin n →₀ ℕ} (hα : toRealVec α ∈ Γ) (c : ℂ) :
    monomial α c ∈ polyCone Γ h0 := by
  have h1 : monomial α (1 : ℂ) ∈ polyCone Γ h0 :=
    Algebra.subset_adjoin ⟨α, hα, rfl⟩
  have h2 : c • monomial α (1 : ℂ) = monomial α c := by simp [smul_monomial]
  rw [← h2]
  exact Subalgebra.smul_mem _ h1 c

/-- Membership characterization of `polyCone Γ h0` by exponent support. -/
theorem mem_polyCone_iff {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {p : MvPolynomial (Fin n) ℂ} :
    p ∈ polyCone Γ h0 ↔ ∀ α ∈ p.support, toRealVec α ∈ Γ := by
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      intro β hβ
      rw [support_monomial] at hβ
      split_ifs at hβ with h1
      · simp at hβ
      · simp only [Finset.mem_singleton] at hβ
        rwa [hβ]
    | algebraMap r =>
      intro β hβ
      rw [algebraMap_eq, support_C] at hβ
      split_ifs at hβ with h1
      · simp at hβ
      · simp only [Finset.mem_singleton] at hβ
        subst hβ
        simpa using h0
    | add x y _ _ ihx ihy =>
      intro α hα
      rcases Finset.mem_union.1 (support_add hα) with h | h
      · exact ihx α h
      · exact ihy α h
    | mul x y _ _ ihx ihy =>
      intro γ hγ
      obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.1 (support_mul x y hγ)
      rw [toRealVec_add]
      exact Γ.add_mem (ihx α hα) (ihy β hβ)
  · intro hp
    rw [p.as_sum]
    exact Subalgebra.sum_mem _ fun α hα ↦ monomial_mem_polyCone (hp α hα) (p.coeff α)

/-- The set `𝒫^S = ⋃_{m ≥ 0} 𝒫^S_m` of polynomials whose exponents lie in some dilate `m S`. -/
noncomputable def polySet (S : Set (Fin n → ℝ)) : Set (MvPolynomial (Fin n) ℂ) :=
  ⋃ m : ℕ, (polyConeDegree S m : Set (MvPolynomial (Fin n) ℂ))

/-- For a convex set `S ⊆ ℝⁿ` with `0 ∈ S`, `𝒫^S = 𝒫^{Γ_S}` (`Section 2`). -/
theorem polySet_eq_polyCone {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) (h0 : (0 : Fin n → ℝ) ∈ S) :
    polySet S =
      (polyCone (coneOfSet S) (ConvexCone.subset_hull h0 : (0 : Fin n → ℝ) ∈ coneOfSet S) :
        Set (MvPolynomial (Fin n) ℂ)) := by
  have h0' : (0 : Fin n → ℝ) ∈ coneOfSet S := ConvexCone.subset_hull h0
  ext p
  simp only [polySet, mem_iUnion]
  constructor
  · rintro ⟨m, hm⟩
    rw [SetLike.mem_coe, mem_polyCone_iff (h0 := h0')]
    rw [SetLike.mem_coe, mem_polyConeDegree_iff] at hm
    intro α hα
    obtain ⟨s, hs, hsm⟩ := hm α hα
    exact (mem_coneOfSet_of_convex hS h0).2 ⟨m, s, Nat.cast_nonneg m, hs, hsm.symm⟩
  · intro hp
    rw [SetLike.mem_coe, mem_polyCone_iff (h0 := h0')] at hp
    choose t s ht hs hts using fun α (hα : α ∈ p.support) ↦
      (mem_coneOfSet_of_convex hS h0).1 (hp α hα)
    let M : ℕ := p.support.sup fun α ↦ if hα : α ∈ p.support then Nat.ceil (t α hα) else 0
    refine ⟨M, ?_⟩
    rw [SetLike.mem_coe, mem_polyConeDegree_iff]
    intro α hα
    have htM : t α hα ≤ (M : ℝ) := by
      have hle :=
        Finset.le_sup (f := fun β ↦ if hβ : β ∈ p.support then Nat.ceil (t β hβ) else 0) hα
      have hfα : (if hβ : α ∈ p.support then Nat.ceil (t α hβ) else 0) = Nat.ceil (t α hα) :=
        dite_eq_left hα
      rw [hfα] at hle
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 hle)
    rcases eq_or_lt_of_le (Nat.cast_nonneg M : (0 : ℝ) ≤ M) with hM0 | hMpos
    · have ht0 : t α hα = 0 := le_antisymm (htM.trans hM0.symm.le) (ht α hα)
      refine ⟨0, h0, ?_⟩
      dsimp only
      rw [hts α hα, ht0, zero_smul, smul_zero]
    · have hratio0 : 0 ≤ t α hα / M := div_nonneg (ht α hα) hMpos.le
      have hratio1 : t α hα / M ≤ 1 := (div_le_one hMpos).2 htM
      have hmem : (t α hα / M) • s α hα ∈ S := by
        have hcomb := hS.starConvex h0 (hs α hα) (sub_nonneg.2 hratio1) hratio0
          (sub_add_cancel 1 _)
        simpa using hcomb
      refine ⟨(t α hα / M) • s α hα, hmem, ?_⟩
      dsimp only
      rw [smul_smul, mul_div_cancel₀ _ hMpos.ne', ← hts α hα]

/-! ### Polynomial and Rational Hulls with Respect to Subalgebras -/

/-- The `ℬ`-polynomial hull `K̂^ℬ = {z ∈ ℂⁿ : ∀ b ∈ ℬ, |b(z)| ≤ ‖b‖_K}` of `K ⊆ ℂⁿ`,
expressed via uniform upper bounds `∀ b ∈ ℬ, ∀ c : ℝ, (∀ w ∈ K, ‖b(w)‖ ≤ c) → ‖b(z)‖ ≤ c`
so that `∅̂^ℬ = ∅` automatically. -/
def algHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)) :
    Set (Fin n → ℂ) :=
  {z | ∀ b ∈ B, ∀ c : ℝ, (∀ w ∈ K, ‖eval w b‖ ≤ c) → ‖eval z b‖ ≤ c}

/-- The `ℬ`-rational hull `ℛ_ℬ(K) = {z ∈ ℂⁿ : ∀ b ∈ ℬ, b(z) ∈ b(K)}` of `K ⊆ ℂⁿ`. -/
def algRationalHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)) :
    Set (Fin n → ℂ) :=
  {z | ∀ b ∈ B, eval z b ∈ (fun w ↦ eval w b) '' K}

/-- The classical rational hull `ℛ(K) = {z ∈ ℂⁿ : ∀ p ∈ ℂ[z₁,…,zₙ], p(z) ∈ p(K)}`. -/
noncomputable def rationalHull (K : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  algRationalHull ⊤ K

/-- A set `K ⊆ ℂⁿ` is `ℬ`-convex if `K̂^ℬ = K`. -/
def IsAlgConvex (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)) : Prop :=
  algHull B K = K

/-- A set `K ⊆ ℂⁿ` is rationally convex if `ℛ(K) = K`. -/
def IsRationallyConvex (K : Set (Fin n → ℂ)) : Prop :=
  rationalHull K = K

@[simp]
theorem mem_algHull_iff {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {K : Set (Fin n → ℂ)}
    {z : Fin n → ℂ} :
    z ∈ algHull B K ↔ ∀ b ∈ B, ∀ c : ℝ, (∀ w ∈ K, ‖eval w b‖ ≤ c) → ‖eval z b‖ ≤ c :=
  Iff.rfl

@[simp]
theorem mem_algRationalHull_iff {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {K : Set (Fin n → ℂ)}
    {z : Fin n → ℂ} :
    z ∈ algRationalHull B K ↔ ∀ b ∈ B, eval z b ∈ (fun w ↦ eval w b) '' K :=
  Iff.rfl

/-- Every set is contained in its `ℬ`-polynomial hull. -/
theorem subset_algHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)) :
    K ⊆ algHull B K :=
  fun _ hz _ _ _ hc ↦ hc _ hz

/-- Every set is contained in its `ℬ`-rational hull. -/
theorem subset_algRationalHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)) :
    K ⊆ algRationalHull B K :=
  fun z hz _ _ ↦ ⟨z, hz, rfl⟩

/-- The `ℬ`-rational hull is always contained in the `ℬ`-polynomial hull. -/
theorem algRationalHull_subset_algHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (K : Set (Fin n → ℂ)) :
    algRationalHull B K ⊆ algHull B K := by
  intro z hz b hb c hc
  obtain ⟨w, hw, hbw⟩ := hz b hb
  rw [← hbw]
  exact hc w hw

/-- The `ℬ`-polynomial hull is antitone in the subalgebra `ℬ`. -/
theorem algHull_anti {B₁ B₂ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB : B₁ ≤ B₂)
    (K : Set (Fin n → ℂ)) :
    algHull B₂ K ⊆ algHull B₁ K :=
  fun _ hz b hb c hc ↦ hz b (hB hb) c hc

/-- The `ℬ`-rational hull is antitone in the subalgebra `ℬ`. -/
theorem algRationalHull_anti {B₁ B₂ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB : B₁ ≤ B₂)
    (K : Set (Fin n → ℂ)) :
    algRationalHull B₂ K ⊆ algRationalHull B₁ K :=
  fun _ hz b hb ↦ hz b (hB hb)

/-- The `ℬ`-polynomial hull is monotone in the set `K`. -/
theorem algHull_mono {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {K L : Set (Fin n → ℂ)}
    (hKL : K ⊆ L) :
    algHull B K ⊆ algHull B L :=
  fun _ hz b hb c hc ↦ hz b hb c fun w hw ↦ hc w (hKL hw)

/-- The `ℬ`-rational hull is monotone in the set `K`. -/
theorem algRationalHull_mono {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {K L : Set (Fin n → ℂ)}
    (hKL : K ⊆ L) :
    algRationalHull B K ⊆ algRationalHull B L :=
  fun _ hz b hb ↦ image_mono hKL (hz b hb)

@[simp]
theorem algHull_algHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)) :
    algHull B (algHull B K) = algHull B K :=
  (subset_algHull B _).antisymm' fun _ hz b hb c hc ↦ hz b hb c fun _ hw ↦ hw b hb c hc

@[simp]
theorem algRationalHull_algRationalHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (K : Set (Fin n → ℂ)) :
    algRationalHull B (algRationalHull B K) = algRationalHull B K := by
  refine (subset_algRationalHull B _).antisymm' fun z hz b hb ↦ ?_
  obtain ⟨w, hw, hbw⟩ := hz b hb
  obtain ⟨u, hu, hbu⟩ := hw b hb
  exact ⟨u, hu, hbu.trans hbw⟩

/-- The `⊤`-polynomial hull coincides with the classical polynomial hull. -/
theorem algHull_top_eq_polynomialHull (K : Set (Fin n → ℂ)) :
    algHull ⊤ K = TauCeti.polynomialHull K := by
  ext z
  simp [TauCeti.mem_polynomialHull_iff]

/-- The classical polynomial hull is contained in every `ℬ`-polynomial hull. -/
theorem polynomialHull_subset_algHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (K : Set (Fin n → ℂ)) :
    TauCeti.polynomialHull K ⊆ algHull B K := by
  rw [← algHull_top_eq_polynomialHull]
  exact algHull_anti le_top K

/-- The classical rational hull is contained in every `ℬ`-rational hull. -/
theorem rationalHull_subset_algRationalHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (K : Set (Fin n → ℂ)) :
    rationalHull K ⊆ algRationalHull B K :=
  algRationalHull_anti le_top K

/-- The `ℬ`-polynomial hull of any set is closed in `ℂⁿ`. -/
theorem isClosed_algHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)) :
    IsClosed (algHull B K) := by
  have heq : algHull B K = ⋂ (b : B) (c : ℝ) (_ : ∀ w ∈ K, ‖eval w b.1‖ ≤ c),
      {z | ‖eval z b.1‖ ≤ c} := by
    ext z
    simp
  rw [heq]
  exact isClosed_iInter fun b ↦ isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_eval b.1).norm continuous_const

/-- The `ℬ`-rational hull of a compact set is closed in `ℂⁿ`. -/
theorem isClosed_algRationalHull (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    IsClosed (algRationalHull B K) := by
  have heq : algRationalHull B K =
      ⋂ (b : B), (fun z ↦ eval z b.1) ⁻¹' ((fun w ↦ eval w b.1) '' K) := by
    ext z
    simp
  rw [heq]
  exact isClosed_iInter fun b ↦
    (hK.image (continuous_eval b.1)).isClosed.preimage (continuous_eval b.1)

/-- `z ∉ ℛ_ℬ(K)` iff there exists `b ∈ ℬ` vanishing at `z` and nonvanishing on `K` (`Section 2`). -/
theorem notMem_algRationalHull_iff {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {K : Set (Fin n → ℂ)} {z : Fin n → ℂ} :
    z ∉ algRationalHull B K ↔ ∃ b ∈ B, eval z b = 0 ∧ ∀ w ∈ K, eval w b ≠ 0 := by
  simp only [mem_algRationalHull_iff, not_forall, mem_image, not_exists, not_and]
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨b - C (eval z b), B.sub_mem hb (B.algebraMap_mem _), by simp, fun w hw h0 ↦ ?_⟩
    apply h w hw
    simpa [sub_eq_zero] using h0
  · rintro ⟨b, hb, hbz, hbw⟩
    refine ⟨b, hb, fun w hw eq ↦ hbw w hw (eq.trans hbz)⟩

/-! ### Monomial Algebras, Good Exponents, and Good Loci -/

/-- A unital subalgebra `ℬ ⊆ ℂ[z₁,…,zₙ]` is a *monomial algebra* if it is generated as a
`ℂ`-subalgebra by monomials (equivalently, spanned by the monomials it contains). -/
def IsMonomialAlgebra (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∃ M : AddSubmonoid (Fin n →₀ ℕ),
    B = Algebra.adjoin ℂ ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : ℂ)) '' (M : Set _))

/-- Every cone polynomial algebra `polyCone Γ h0` is a monomial algebra. -/
theorem isMonomialAlgebra_polyCone (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    IsMonomialAlgebra (polyCone Γ h0) :=
  ⟨coneMonoid Γ h0, rfl⟩

/-- The set `G(ℬ)` of *good exponents* of `ℬ`: exponents `β ∈ ℕⁿ` such that `z^β ∈ ℬ` and
`z^{β + e_j} ∈ ℬ` for all `j = 1, …, n`. -/
def goodExponents (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) : Set (Fin n →₀ ℕ) :=
  {β | monomial β (1 : ℂ) ∈ B ∧ ∀ j : Fin n, monomial (β + Finsupp.single j 1) (1 : ℂ) ∈ B}

@[simp]
theorem mem_goodExponents_iff {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {β : Fin n →₀ ℕ} :
    β ∈ goodExponents B ↔
      monomial β (1 : ℂ) ∈ B ∧ ∀ j : Fin n, monomial (β + Finsupp.single j 1) (1 : ℂ) ∈ B :=
  Iff.rfl

/-- The *good locus* `U_ℬ = ⋃_{β ∈ G(ℬ)} {z ∈ ℂⁿ : z^β ≠ 0}` of `ℬ`. -/
def goodLocus (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  ⋃ β ∈ goodExponents B, {z | eval z (monomial β (1 : ℂ)) ≠ 0}

@[simp]
theorem mem_goodLocus_iff {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {z : Fin n → ℂ} :
    z ∈ goodLocus B ↔ ∃ β ∈ goodExponents B, eval z (monomial β (1 : ℂ)) ≠ 0 := by
  simp [goodLocus]

/-- Good exponents `G_Γ = G(𝒫^Γ)` for an exponent cone `Γ`. -/
noncomputable def goodExponentsCone (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    Set (Fin n →₀ ℕ) :=
  goodExponents (polyCone Γ h0)

/-- Good coordinate locus `U_Γ = U_{𝒫^Γ}` for an exponent cone `Γ`. -/
noncomputable def goodLocusCone (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    Set (Fin n → ℂ) :=
  goodLocus (polyCone Γ h0)

/-- Definitional unfolding of `goodLocusCone`. -/
theorem goodLocusCone_def (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ) :
    goodLocusCone Γ h0 = goodLocus (polyCone Γ h0) :=
  rfl

@[simp]
theorem mem_goodLocusCone_iff {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {z : Fin n → ℂ} :
    z ∈ goodLocusCone Γ h0 ↔ ∃ β ∈ goodExponentsCone Γ h0, eval z (monomial β (1 : ℂ)) ≠ 0 :=
  mem_goodLocus_iff

/-- Membership characterization of `goodExponentsCone Γ h0` by cone containment of `β` and
`β + e_j`. -/
theorem mem_goodExponentsCone_iff {Γ : ConvexCone ℝ (Fin n → ℝ)} {h0 : (0 : Fin n → ℝ) ∈ Γ}
    {β : Fin n →₀ ℕ} :
    β ∈ goodExponentsCone Γ h0 ↔
      toRealVec β ∈ Γ ∧ ∀ j : Fin n, toRealVec (β + Finsupp.single j 1) ∈ Γ := by
  simp only [goodExponentsCone, mem_goodExponents_iff, mem_polyCone_iff]
  constructor
  · rintro ⟨hβ, hβj⟩
    refine ⟨hβ β (by simp), fun j ↦ hβj j (β + Finsupp.single j 1) (by simp)⟩
  · rintro ⟨hβ, hβj⟩
    refine ⟨fun α hα ↦ ?_, fun j α hα ↦ ?_⟩
    · rw [support_monomial] at hα; split_ifs at hα <;> simp_all
    · rw [support_monomial] at hα; split_ifs at hα <;> simp_all

/-! ### Sparse Polyhedra, Uniform Closures, and Oka--Weil Approximation -/

/-- A *sparse polyhedron* around `K` associated to `Γ` (`\eqref{eq:polyhedron}`):
`D = {z ∈ ℂⁿ : ∀ j < N, |p_j(z)| < c_j}` with `p_j ∈ 𝒫^Γ` and `c_j > |p_j(w)|` on `K`. -/
def IsSparsePolyhedronAround (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ)
    (K D : Set (Fin n → ℂ)) : Prop :=
  ∃ (N : ℕ) (p : Fin N → MvPolynomial (Fin n) ℂ) (c : Fin N → ℝ),
    (∀ j, p j ∈ polyCone Γ h0) ∧
    (∀ j, 0 < c j) ∧
    (∀ j, ∀ w ∈ K, ‖eval w (p j)‖ < c j) ∧
    D = {z | ∀ j, ‖eval z (p j)‖ < c j}

/-- Restriction of a polynomial `p : MvPolynomial (Fin n) ℂ` to a compact set `K` as an element of
`C(K, ℂ)`. -/
noncomputable def restrictPoly (K : Set (Fin n → ℂ)) (p : MvPolynomial (Fin n) ℂ) : C(K, ℂ) where
  toFun z := eval z.1 p
  continuous_toFun := (continuous_eval p).comp continuous_subtype_val

@[simp]
theorem restrictPoly_apply {K : Set (Fin n → ℂ)} (p : MvPolynomial (Fin n) ℂ) (z : K) :
    restrictPoly K p z = eval z.1 p :=
  rfl

/-- Restriction `MvPolynomial (Fin n) ℂ →ₐ[ℂ] C(K, ℂ)` onto a subset `K ⊆ ℂⁿ`. -/
noncomputable def restrictPolyAlgHom (K : Set (Fin n → ℂ)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] C(K, ℂ) where
  toFun := restrictPoly K
  map_one' := by ext; simp
  map_mul' p q := by ext; simp
  map_zero' := by ext; simp
  map_add' p q := by ext; simp
  commutes' c := by ext; simp

/-- The uniform closure `A_ℬ(K)` of `ℬ|_K` in `C(K, ℂ)` for a compact set `K` (`Section 3`). -/
noncomputable def uniformClosureAlg (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) : Subalgebra ℂ C(K, ℂ) :=
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  (B.map (restrictPolyAlgHom K)).topologicalClosure

/-- The unital subalgebra of `C(K, ℂ)` consisting of quotients `b / c` on `K` with `b, c ∈ ℬ`
and `c` nonvanishing on `K` (`Section 3`). -/
noncomputable def ratQuotientSubalgebra (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (K : Set (Fin n → ℂ)) : Subalgebra ℂ C(K, ℂ) where
  carrier := {f : C(K, ℂ) | ∃ b ∈ B, ∃ c ∈ B, (∀ w ∈ K, eval w c ≠ 0) ∧
    ∀ z : K, f z = eval z.1 b / eval z.1 c}
  mul_mem' := by
    rintro _ _ ⟨b₁, hb₁, c₁, hc₁, hne₁, hf₁⟩ ⟨b₂, hb₂, c₂, hc₂, hne₂, hf₂⟩
    refine ⟨b₁ * b₂, B.mul_mem hb₁ hb₂, c₁ * c₂, B.mul_mem hc₁ hc₂,
      fun w hw ↦ by simp [hne₁ w hw, hne₂ w hw], fun z ↦ ?_⟩
    simp only [ContinuousMap.mul_apply, hf₁ z, hf₂ z, map_mul]
    ring
  one_mem' := ⟨1, B.one_mem, 1, B.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨b₁, hb₁, c₁, hc₁, hne₁, hf₁⟩ ⟨b₂, hb₂, c₂, hc₂, hne₂, hf₂⟩
    refine ⟨b₁ * c₂ + b₂ * c₁, B.add_mem (B.mul_mem hb₁ hc₂) (B.mul_mem hb₂ hc₁),
      c₁ * c₂, B.mul_mem hc₁ hc₂, fun w hw ↦ by simp [hne₁ w hw, hne₂ w hw], fun z ↦ ?_⟩
    simp only [ContinuousMap.add_apply, hf₁ z, hf₂ z, map_add, map_mul]
    have hc1z : eval z.1 c₁ ≠ 0 := hne₁ z.1 z.2
    have hc2z : eval z.1 c₂ ≠ 0 := hne₂ z.1 z.2
    field_simp [hc1z, hc2z]
  zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  algebraMap_mem' r := ⟨C r, B.algebraMap_mem r, 1, B.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- The uniform closure `A^{\mathrm{rat}}_ℬ(K)` of quotients `b / c` (`b, c ∈ ℬ`, `c ≠ 0` on `K`)
in `C(K, ℂ)` for a compact set `K` (`Section 3`). -/
noncomputable def uniformClosureRatAlg (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) : Subalgebra ℂ C(K, ℂ) :=
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  (ratQuotientSubalgebra B K).topologicalClosure

/-- A compact set `K ⊆ ℂⁿ` has the *Oka--Weil property* for `Γ` (`Section 2`) if every function
holomorphic on an open neighbourhood `Ω ⊇ K` can be approximated uniformly on `K` by elements of
`𝒫^Γ`. -/
def HasOkaWeilProperty (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ)
    (K : Set (Fin n → ℂ)) : Prop :=
  ∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
    IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
      ∀ ε : ℝ, 0 < ε → ∃ p ∈ polyCone Γ h0, ∀ z ∈ K, ‖eval z p - f z‖ < ε

/-- A compact set `K ⊆ ℂⁿ` has the *rational Oka--Weil property* for `Γ` (`Section 3` and
`Section 6`) if every function holomorphic on an open neighbourhood `Ω ⊇ K` can be approximated
uniformly on `K` by quotients `p / q` with `p, q ∈ 𝒫^Γ` and `q` nonvanishing on `K`. -/
def HasRationalOkaWeilProperty (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ)
    (K : Set (Fin n → ℂ)) : Prop :=
  ∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
    IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
      ∀ ε : ℝ, 0 < ε → ∃ p ∈ polyCone Γ h0, ∃ q ∈ polyCone Γ h0,
        (∀ w ∈ K, eval w q ≠ 0) ∧ ∀ z ∈ K, ‖eval z p / eval z q - f z‖ < ε

/-- A family `(p_t)_{t ≥ 0}` of polynomials on `ℂⁿ` is *continuous* (`Section 6`) if
`(t, w) ↦ p_t(w)` is continuous on `[0, ∞) × ℂⁿ`. -/
def IsContinuousPolyFamily (p : ℝ → MvPolynomial (Fin n) ℂ) : Prop :=
  ContinuousOn (fun x : ℝ × (Fin n → ℂ) ↦ eval x.2 (p x.1)) (Ici (0 : ℝ) ×ˢ univ)

/-- The hypersurfaces `{p_t = 0}` *escape* (`Section 6`) if for every compact `B ⊆ ℂⁿ`,
`{p_t = 0} ∩ B = ∅` for all sufficiently large `t`. -/
def IsEscapingHypersurfaceFamily (p : ℝ → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ B : Set (Fin n → ℂ), IsCompact B → ∀ᶠ t in atTop, ∀ w ∈ B, eval w (p t) ≠ 0

/-- **Sigurðardóttir's Torus Oka--Weil Theorem** (Á. E. Sigurðardóttir, *Holomorphic approximation
by polynomials with exponents restricted to a convex cone*, `arXiv:2409.12132v3` (2025),
Theorem 1.1): for every compact convex set `S ⊆ ℝ₊ⁿ` with `0 ∈ S` and every compact
`S`-convex subset `K ⊆ (ℂ*)ⁿ`, the Oka--Weil property for `𝒫^S` holds on `K`. -/
def SigurdardottirTorusOkaWeilProp : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
    IsCompact S → Convex ℝ S → (hS0 : (0 : Fin n → ℝ) ∈ S) → S ⊆ positiveOrthant n →
    ∀ K : Set (Fin n → ℂ),
      IsCompact K → (∀ z ∈ K, ∀ i : Fin n, z i ≠ 0) →
      IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K →
      HasOkaWeilProperty (coneOfSet S) (ConvexCone.subset_hull hS0) K

end Exponents

end Papers.arxiv_2610_21181
