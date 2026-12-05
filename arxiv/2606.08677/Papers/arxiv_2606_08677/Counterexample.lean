module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chitayat, Daniel Daigle, Andriy
   Regeta, "Locally finite sets of derivations", arXiv:2606.08677,
   https://arxiv.org/abs/2606.08677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.PolynomialLift
public import Mathlib.Algebra.Lie.Nilpotent
public import Papers.arxiv_2606_08677.Examples

import PaperLib.RingTheory.GradedAlgebra.GolodShafarevich.KuroshCounterexample

/-!
# Counterexample to Weak Local Finiteness Without Derivation-Finiteness

This file formalizes Section 4 of Chitayat, Daigle, and Regeta's theory of locally finite sets of
derivations, showing that without derivation-finiteness on $B$, a finitely generated Lie subalgebra
of $\mathrm{Der}_k(B)$ can consist entirely of locally nilpotent (hence locally finite) derivations
while failing to be weakly locally finite, together with intended-domain non-vacuity benchmarks:

- **Locally nilpotent derivations and derivation sets**: $\mathrm{lnd}_k(B) \subseteq
  \mathrm{LFD}_k(B)$, `IsLocallyNilpotentDerSet`, `IsUniformlyLocallyNilpotentDerSet`, local
  finiteness of finitely generated locally nilpotent Lie subalgebras, and the subalgebra criterion
  $\mathrm{locfin}(\Delta, B) = \top$.
- **Polynomial derivation lift**: coordinate-free embedding $\mathrm{End}_k(V) \hookrightarrow
  \mathrm{Der}_k(B)$ for any commutative polynomial ring $B$ over $k$ with
  $\mathrm{trdeg}_k(B) = \mathrm{rank}_k(V)$, preserving and reflecting (uniform) local nilpotency
  and (weak) local finiteness.
- **Golod–Daigle counterexample on $k[X_n : n \in \mathbb{N}]$**: for every field $k$ and integer
  $m \ge 2$, construction of an $m$-generated Lie subalgebra
  $\mathcal{L}_m \le \mathrm{Der}_k(k[X_n : n \in \mathbb{N}])$ in $\mathrm{lnd}_k(B)$ that is not
  weakly locally finite, while every $(m - 1)$-generated Lie subalgebra is nilpotent, locally
  nilpotent, and locally finite; plus non-derivation-finiteness of $k[X_n : n \in \mathbb{N}]$.
- **Intended-domain benchmarks**: non-abelian solvable Lie subalgebra
  $\mathrm{Span}_{\mathbb{Q}}\{X_0 \partial_{X_0}, \partial_{X_0}\}$ on $\mathbb{Q}[X_0, X_1]$ and
  $\Gamma(\mathbb{A}^2_{\mathbb{Q}}, \top)$, and the $m = 2$ sharpness witness.

## Main declarations

- `LocallyFiniteDerivation.lnd`, `LocallyFiniteDerivation.lnd_subset_lfd`,
  `LocallyFiniteDerivation.IsLocallyNilpotentDerSet`,
  `LocallyFiniteDerivation.IsUniformlyLocallyNilpotentDerSet`.
- `LocallyFiniteDerivation.isLocallyFiniteDerSet_of_fg_of_isLocallyNilpotentDerSet`,
  `LocallyFiniteDerivation.locfinNonUnitalSubalgebra_eq_top_iff_isLocallyFiniteDerSet`,
  `LocallyFiniteDerivation.locfinSubalgebra_eq_top_iff_isLocallyFiniteDerSet`.
- `LocallyFiniteDerivation.exists_mvPolynomial_derivation_lift`,
  `LocallyFiniteDerivation.exists_polynomial_derivation_lift_of_algEquiv`.
- `LocallyFiniteDerivation.exists_counterexample_lieSubalgebra`,
  `LocallyFiniteDerivation.not_isDerivationFinite_mvPolynomial_nat`.
- `LocallyFiniteDerivation.bivariateEulerDerivation`,
  `LocallyFiniteDerivation.bivariatePartialDerivation`,
  `LocallyFiniteDerivation.bivariateSolvableLieSubalgebra`,
  `LocallyFiniteDerivation.nonvacuous_bivariate_solvable_benchmark`,
  `LocallyFiniteDerivation.nonvacuous_affinePlane_quasiAffine_benchmark`,
  `LocallyFiniteDerivation.nonvacuous_counterexample_two_benchmark`.

## Source correspondence

- `LocallyFiniteV3.tex`:
  - `\label{07BB2397-08C6-4943-A81A-2FC5730BAD29}` (Proposition 4.1):
    `lnd`, `lnd_subset_lfd`, `IsLocallyNilpotentDerSet`, `IsUniformlyLocallyNilpotentDerSet`,
    `exists_counterexample_lieSubalgebra`, `not_isDerivationFinite_mvPolynomial_nat`.
  - `\label{3142A156-11E1-4BE7-BB0C-BA4E9224347D}` (Remark 4.2):
    `isLocallyFiniteDerSet_of_fg_of_isLocallyNilpotentDerSet`.
  - `\label{8707A8D6-41F8-4B7E-9EEC-460E290C67C5}` (Remark 4.3):
    `locfinNonUnitalSubalgebra_eq_top_iff_isLocallyFiniteDerSet`,
    `locfinSubalgebra_eq_top_iff_isLocallyFiniteDerSet`.
  - `\label{pcv0b9i349r09f}` (Lemma 4.4):
    `exists_mvPolynomial_derivation_lift`, `exists_polynomial_derivation_lift_of_algEquiv`.

## Formalization Notes

None.
-/

public section

namespace LocallyFiniteDerivation

/-! ### 1. Locally nilpotent derivations, locally nilpotent sets, and subalgebra criteria -/

private lemma prefixWord_const_prod {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (F : Module.End R V) : ∀ n : ℕ, (Module.End.prefixWord (fun _ ↦ F) n).prod = F ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Module.End.prefixWord_succ, List.prod_cons, prefixWord_const_prod F n, pow_succ']

section LocallyNilpotentDerivations

variable {k B : Type*} [CommRing k] [NonUnitalNonAssocRing B] [Module k B]
  [SMulCommClass k B B] [IsScalarTower k B B]

variable (k B) in
/-- The set $\mathrm{lnd}_k(B)$ of locally nilpotent $k$-derivations of $B$: those derivations
$D \in \mathrm{Der}_k(B)$ such that every element of $B$ is annihilated by some iterate $D^n$. -/
def lnd : Set (TauCeti.derivationLieAlgebra k B) :=
  {D | ∀ x : B, ∃ n : ℕ, ((D : Module.End k B) ^ n) x = 0}

theorem lnd_def :
    lnd k B = {D : TauCeti.derivationLieAlgebra k B |
      ∀ x : B, ∃ n : ℕ, ((D : Module.End k B) ^ n) x = 0} :=
  (rfl)

@[simp, grind =]
theorem mem_lnd_iff {D : TauCeti.derivationLieAlgebra k B} :
    D ∈ lnd k B ↔ ∀ x : B, ∃ n : ℕ, ((D : Module.End k B) ^ n) x = 0 :=
  (Iff.rfl)

/-- A subset $\Delta \subseteq \mathrm{Der}_k(B)$ is *locally nilpotent*
(`IsLocallyNilpotentDerSet Δ`) if its image in $\mathrm{End}_k(B)$ is a locally nilpotent set of
linear endomorphisms. -/
def IsLocallyNilpotentDerSet (Δ : Set (TauCeti.derivationLieAlgebra k B)) : Prop :=
  Module.End.IsLocallyNilpotentSet (Subtype.val '' Δ)

theorem isLocallyNilpotentDerSet_def (Δ : Set (TauCeti.derivationLieAlgebra k B)) :
    IsLocallyNilpotentDerSet Δ ↔ Module.End.IsLocallyNilpotentSet (Subtype.val '' Δ) :=
  Iff.rfl

@[grind =]
theorem isLocallyNilpotentDerSet_iff {Δ : Set (TauCeti.derivationLieAlgebra k B)} :
    IsLocallyNilpotentDerSet Δ ↔
      ∀ (x : B) (D : ℕ → TauCeti.derivationLieAlgebra k B), (∀ i, D i ∈ Δ) →
        ∃ n > 0, (Module.End.prefixWord (fun i ↦ (D i : Module.End k B)) n).prod x = 0 := by
  rw [isLocallyNilpotentDerSet_def, Module.End.isLocallyNilpotentSet_iff]
  refine ⟨fun h x D hD ↦
      h x (fun i ↦ (D i : Module.End k B)) fun i ↦ Set.mem_image_of_mem Subtype.val (hD i),
    fun h x F hF ↦ ?_⟩
  choose D hDΔ hDF using hF
  obtain ⟨n, hn, h0⟩ := h x D hDΔ
  exact ⟨n, hn, (funext hDF : (fun i ↦ (D i : Module.End k B)) = F) ▸ h0⟩

/-- A subset $\Delta \subseteq \mathrm{Der}_k(B)$ is *uniformly locally nilpotent*
(`IsUniformlyLocallyNilpotentDerSet Δ`) if its image in $\mathrm{End}_k(B)$ is a uniformly locally
nilpotent set of linear endomorphisms. -/
def IsUniformlyLocallyNilpotentDerSet (Δ : Set (TauCeti.derivationLieAlgebra k B)) : Prop :=
  Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' Δ)

/-- Explicit definitional unfolding of `IsUniformlyLocallyNilpotentDerSet`. -/
theorem isUniformlyLocallyNilpotentDerSet_def (Δ : Set (TauCeti.derivationLieAlgebra k B)) :
    IsUniformlyLocallyNilpotentDerSet Δ ↔
      Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' Δ) :=
  Iff.rfl

private lemma exists_derivation_list_of_mem_image {Δ : Set (TauCeti.derivationLieAlgebra k B)} :
    ∀ {w : List (Module.End k B)}, (∀ F ∈ w, F ∈ Subtype.val '' Δ) →
      ∃ wd : List (TauCeti.derivationLieAlgebra k B),
        (∀ D ∈ wd, D ∈ Δ) ∧ wd.map Subtype.val = w
  | [], _ => ⟨[], by simp, rfl⟩
  | F :: w, hw => by
    obtain ⟨D, hDΔ, rfl⟩ := hw F List.mem_cons_self
    obtain ⟨wd, hwd, rfl⟩ :=
      exists_derivation_list_of_mem_image fun G hG ↦ hw G (List.mem_cons_of_mem _ hG)
    exact ⟨D :: wd, fun E hE ↦ (List.mem_cons.mp hE).elim (fun h ↦ h ▸ hDΔ) (hwd E), rfl⟩

/-- Characterization of `IsUniformlyLocallyNilpotentDerSet` via uniform word lengths in $\Delta$. -/
@[grind =]
theorem isUniformlyLocallyNilpotentDerSet_iff {Δ : Set (TauCeti.derivationLieAlgebra k B)} :
    IsUniformlyLocallyNilpotentDerSet Δ ↔
      ∀ x : B, ∃ n > 0, ∀ w : List (TauCeti.derivationLieAlgebra k B),
        (∀ D ∈ w, D ∈ Δ) → w.length = n → (w.map Subtype.val).prod x = 0 := by
  rw [isUniformlyLocallyNilpotentDerSet_def, Module.End.isUniformlyLocallyNilpotentSet_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨n, hn, hw⟩ := h x
    refine ⟨n, hn, fun wd hwd hlen ↦ hw (wd.map Subtype.val) ?_ (by simpa using hlen)⟩
    intro F hF; obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hF
    exact Set.mem_image_of_mem Subtype.val (hwd D hD)
  · obtain ⟨n, hn, hw⟩ := h x
    refine ⟨n, hn, fun w hwΔ hlen ↦ ?_⟩
    obtain ⟨wd, hwdΔ, rfl⟩ := exists_derivation_list_of_mem_image hwΔ
    exact hw wd hwdΔ (by simpa using hlen)

@[simp]
theorem isLocallyNilpotentDerSet_empty :
    IsLocallyNilpotentDerSet (∅ : Set (TauCeti.derivationLieAlgebra k B)) := by
  rw [isLocallyNilpotentDerSet_def, Set.image_empty]; exact Module.End.isLocallyNilpotentSet_empty

@[simp]
theorem isUniformlyLocallyNilpotentDerSet_empty :
    IsUniformlyLocallyNilpotentDerSet (∅ : Set (TauCeti.derivationLieAlgebra k B)) := by
  rw [isUniformlyLocallyNilpotentDerSet_def, Set.image_empty]
  exact Module.End.isUniformlyLocallyNilpotentSet_empty

/-- Every subset of a locally nilpotent set of derivations is locally nilpotent. -/
theorem IsLocallyNilpotentDerSet.mono {Δ₁ Δ₂ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsLocallyNilpotentDerSet Δ₂) (hsub : Δ₁ ⊆ Δ₂) : IsLocallyNilpotentDerSet Δ₁ :=
  Module.End.IsLocallyNilpotentSet.mono h (Set.image_mono hsub)

/-- Every subset of a uniformly locally nilpotent set of derivations is uniformly locally
nilpotent. -/
theorem IsUniformlyLocallyNilpotentDerSet.mono {Δ₁ Δ₂ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsUniformlyLocallyNilpotentDerSet Δ₂) (hsub : Δ₁ ⊆ Δ₂) :
    IsUniformlyLocallyNilpotentDerSet Δ₁ :=
  Module.End.IsUniformlyLocallyNilpotentSet.mono h (Set.image_mono hsub)

/-- Every uniformly locally nilpotent set of derivations is locally nilpotent. -/
theorem IsUniformlyLocallyNilpotentDerSet.isLocallyNilpotentDerSet
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (h : IsUniformlyLocallyNilpotentDerSet Δ) :
    IsLocallyNilpotentDerSet Δ :=
  Module.End.IsUniformlyLocallyNilpotentSet.isLocallyNilpotentSet h

/-- Every locally nilpotent set of derivations is weakly locally finite. -/
theorem IsLocallyNilpotentDerSet.isWeaklyLocallyFiniteDerSet
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (h : IsLocallyNilpotentDerSet Δ) :
    IsWeaklyLocallyFiniteDerSet Δ := by
  rw [isWeaklyLocallyFiniteDerSet_def]
  exact Module.End.IsLocallyNilpotentSet.isWeaklyLocallyFiniteSet h

/-- Every finite locally nilpotent set of derivations is uniformly locally nilpotent. -/
theorem IsLocallyNilpotentDerSet.isUniformlyLocallyNilpotentDerSet_of_finite
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (hfin : Δ.Finite)
    (h : IsLocallyNilpotentDerSet Δ) : IsUniformlyLocallyNilpotentDerSet Δ :=
  Module.End.IsLocallyNilpotentSet.isUniformlyLocallyNilpotentSet_of_finite
    (hfin.image Subtype.val) h

/-- Every finite locally nilpotent set of derivations is locally finite. -/
theorem IsLocallyNilpotentDerSet.isLocallyFiniteDerSet_of_finite
    {Δ : Set (TauCeti.derivationLieAlgebra k B)} (hfin : Δ.Finite)
    (h : IsLocallyNilpotentDerSet Δ) : IsLocallyFiniteDerSet Δ := by
  rw [isLocallyFiniteDerSet_def]
  exact Module.End.IsLocallyNilpotentSet.isLocallyFiniteSet_of_finite (hfin.image Subtype.val) h

@[simp]
theorem isLocallyNilpotentDerSet_singleton_iff {D : TauCeti.derivationLieAlgebra k B} :
    IsLocallyNilpotentDerSet ({D} : Set (TauCeti.derivationLieAlgebra k B)) ↔ D ∈ lnd k B := by
  rw [isLocallyNilpotentDerSet_iff, mem_lnd_iff]
  refine ⟨fun h x ↦ ?_, fun h x E hE ↦ ?_⟩
  · obtain ⟨n, _, h0⟩ := h x (fun _ ↦ D) fun _ ↦ rfl
    rw [prefixWord_const_prod] at h0; exact ⟨n, h0⟩
  · obtain ⟨n, hn⟩ := h x
    have hEq : (fun i ↦ (E i : Module.End k B)) = fun _ ↦ (D : Module.End k B) :=
      funext fun i ↦ congrArg Subtype.val (Set.mem_singleton_iff.mp (hE i))
    exact ⟨n + 1, Nat.succ_pos n,
      by rw [hEq, prefixWord_const_prod, pow_succ', mul_apply_eq_comp, hn, map_zero]⟩

@[simp]
theorem isUniformlyLocallyNilpotentDerSet_singleton_iff {D : TauCeti.derivationLieAlgebra k B} :
    IsUniformlyLocallyNilpotentDerSet ({D} : Set (TauCeti.derivationLieAlgebra k B)) ↔
      D ∈ lnd k B :=
  ⟨fun h ↦ isLocallyNilpotentDerSet_singleton_iff.mp h.isLocallyNilpotentDerSet, fun h ↦
    (isLocallyNilpotentDerSet_singleton_iff.mpr h).isUniformlyLocallyNilpotentDerSet_of_finite
      (Set.finite_singleton D)⟩

/-- Every locally nilpotent set of derivations is contained in $\mathrm{lnd}_k(B)$. -/
theorem IsLocallyNilpotentDerSet.subset_lnd {Δ : Set (TauCeti.derivationLieAlgebra k B)}
    (h : IsLocallyNilpotentDerSet Δ) : Δ ⊆ lnd k B :=
  fun _ hD ↦ isLocallyNilpotentDerSet_singleton_iff.mp (h.mono (Set.singleton_subset_iff.mpr hD))

/-- Every locally nilpotent $k$-derivation of $B$ is a locally finite $k$-derivation:
$\mathrm{lnd}_k(B) \subseteq \mathrm{LFD}_k(B)$. -/
theorem lnd_subset_lfd : lnd k B ⊆ lfd k B := fun D hD ↦
  ((isLocallyNilpotentDerSet_singleton_iff.mpr hD).isLocallyFiniteDerSet_of_finite
    (Set.finite_singleton D)).isWeaklyLocallyFiniteDerSet.subset_lfd rfl

/-- If $L \le \mathrm{Der}_k(B)$ is a finitely generated Lie subalgebra and a locally nilpotent
subset of $\mathrm{Der}_k(B)$, then $L$ is a locally finite subset of $\mathrm{Der}_k(B)$. -/
theorem isLocallyFiniteDerSet_of_fg_of_isLocallyNilpotentDerSet
    (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k B))
    (hfg : ∃ G : Set (TauCeti.derivationLieAlgebra k B),
      G.Finite ∧ LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) G = L)
    (hL : IsLocallyNilpotentDerSet (L : Set (TauCeti.derivationLieAlgebra k B))) :
    IsLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k B)) := by
  obtain ⟨G, hGfin, rfl⟩ := hfg
  exact ((hL.mono LieSubalgebra.subset_lieSpan).isLocallyFiniteDerSet_of_finite hGfin).lieSpan

/-- For any non-unital, non-associative $k$-algebra $B$, a subset
$\Delta \subseteq \mathrm{Der}_k(B)$ is locally finite if and only if its non-unital locally finite
subalgebra equals $\top$. -/
theorem locfinNonUnitalSubalgebra_eq_top_iff_isLocallyFiniteDerSet
    (Δ : Set (TauCeti.derivationLieAlgebra k B)) :
    TauCeti.derivationLieAlgebra.locfinNonUnitalSubalgebra Δ = ⊤ ↔ IsLocallyFiniteDerSet Δ := by
  rw [TauCeti.derivationLieAlgebra.locfinNonUnitalSubalgebra_eq_top_iff, isLocallyFiniteDerSet_def]

end LocallyNilpotentDerivations

section AssociativeUnitalLocfin

/-- For any unital associative $k$-algebra $B$, a subset $\Delta \subseteq \mathrm{Der}_k(B)$ is
locally finite if and only if its locally finite subalgebra equals $\top$. -/
theorem locfinSubalgebra_eq_top_iff_isLocallyFiniteDerSet {k B : Type*} [CommRing k] [Ring B]
    [Algebra k B] (Δ : Set (TauCeti.derivationLieAlgebra k B)) :
    TauCeti.derivationLieAlgebra.locfinSubalgebra Δ = ⊤ ↔ IsLocallyFiniteDerSet Δ := by
  rw [TauCeti.derivationLieAlgebra.locfinSubalgebra_eq_top_iff, isLocallyFiniteDerSet_def]

end AssociativeUnitalLocfin

/-! ### 2. Daigle's polynomial derivation lift -/

section PolynomialDerivationLift

attribute [local instance 100] LieRing.ofAssociativeRing

universe u w

/-- **Polynomial derivation lift** on a commutative polynomial $k$-algebra $B \cong k[X_i : i \in
\iota]$: if $V$ is a vector space over a field $k$ and $\mathrm{trdeg}_k(B) = \mathrm{rank}_k(V)$,
there exist an injective $k$-linear map $\nu : V \to B$ with $k[\mathrm{im}\,\nu] = B$ and an
injective Lie algebra homomorphism $\psi : \mathrm{End}_k(V) \to \mathrm{Der}_k(B)$ intertwining
$F$ with $\psi(F)$ along $\nu$, such that $\psi$ preserves and reflects local nilpotency, uniform
local nilpotency, local finiteness, and weak local finiteness for every subset
$\Delta \subseteq \mathrm{End}_k(V)$. -/
theorem exists_polynomial_derivation_lift_of_algEquiv {k V B : Type u} {ι : Type w} [Field k]
    [AddCommGroup V] [Module k V] [CommRing B] [Algebra k B]
    (e : MvPolynomial ι k ≃ₐ[k] B) (htrdeg : Algebra.trdeg k B = Module.rank k V) :
    ∃ (ν : V →ₗ[k] B)
      (ψ : Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k B),
      Function.Injective ν ∧ Function.Injective ψ ∧
      Algebra.adjoin k (Set.range ν) = ⊤ ∧
      (∀ (F : Module.End k V) (v : V), (ψ F : Module.End k B) (ν v) = ν (F v)) ∧
      (∀ Δ : Set (Module.End k V),
        ((Module.End.IsLocallyNilpotentSet Δ ↔ IsLocallyNilpotentDerSet (ψ '' Δ)) ∧
          (Module.End.IsUniformlyLocallyNilpotentSet Δ ↔
            IsUniformlyLocallyNilpotentDerSet (ψ '' Δ))) ∧
        ((Module.End.IsLocallyFiniteSet Δ ↔ IsLocallyFiniteDerSet (ψ '' Δ)) ∧
          (Module.End.IsWeaklyLocallyFiniteSet Δ ↔ IsWeaklyLocallyFiniteDerSet (ψ '' Δ)))) := by
  obtain ⟨ν, ψ, hν, hψ, hadj, hcomm, hiff⟩ :=
    MvPolynomial.exists_endToDerivationLieAlgebra_of_algEquiv' e htrdeg
  refine ⟨ν, ψ, hν, hψ, hadj, hcomm, fun Δ ↦ ?_⟩
  obtain ⟨hln, huln, hlf, hwlf⟩ := hiff Δ
  rw [← isLocallyNilpotentDerSet_def, ← isUniformlyLocallyNilpotentDerSet_def,
    ← isLocallyFiniteDerSet_def, ← isWeaklyLocallyFiniteDerSet_def] at *
  exact ⟨⟨hln, huln⟩, ⟨hlf, hwlf⟩⟩

/-- Specialization of `exists_polynomial_derivation_lift_of_algEquiv` directly to
$B = k[X_i : i \in \iota]$ when $\mathrm{trdeg}_k(k[X_i : i \in \iota]) = \mathrm{rank}_k(V)$. -/
theorem exists_mvPolynomial_derivation_lift {k V : Type u} {ι : Type w} [Field k]
    [AddCommGroup V] [Module k V]
    (htrdeg : Cardinal.lift.{u} (Algebra.trdeg k (MvPolynomial ι k)) =
      Cardinal.lift.{max u w} (Module.rank k V)) :
    ∃ (ν : V →ₗ[k] MvPolynomial ι k)
      (ψ : Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k (MvPolynomial ι k)),
      Function.Injective ν ∧ Function.Injective ψ ∧
      Algebra.adjoin k (Set.range ν) = ⊤ ∧
      (∀ (F : Module.End k V) (v : V),
        (ψ F : Module.End k (MvPolynomial ι k)) (ν v) = ν (F v)) ∧
      (∀ Δ : Set (Module.End k V),
        ((Module.End.IsLocallyNilpotentSet Δ ↔ IsLocallyNilpotentDerSet (ψ '' Δ)) ∧
          (Module.End.IsUniformlyLocallyNilpotentSet Δ ↔
            IsUniformlyLocallyNilpotentDerSet (ψ '' Δ))) ∧
        ((Module.End.IsLocallyFiniteSet Δ ↔ IsLocallyFiniteDerSet (ψ '' Δ)) ∧
          (Module.End.IsWeaklyLocallyFiniteSet Δ ↔ IsWeaklyLocallyFiniteDerSet (ψ '' Δ)))) := by
  obtain ⟨ν, ψ, hν, hψ, hadj, hcomm, hiff⟩ :=
    MvPolynomial.exists_endToDerivationLieAlgebra_of_trdeg_eq_rank htrdeg
  refine ⟨ν, ψ, hν, hψ, hadj, hcomm, fun Δ ↦ ?_⟩
  obtain ⟨hln, huln, hlf, hwlf⟩ := hiff Δ
  rw [← isLocallyNilpotentDerSet_def, ← isUniformlyLocallyNilpotentDerSet_def,
    ← isLocallyFiniteDerSet_def, ← isWeaklyLocallyFiniteDerSet_def] at *
  exact ⟨⟨hln, huln⟩, ⟨hlf, hwlf⟩⟩

end PolynomialDerivationLift

/-! ### 3. The Golod–Daigle counterexample on `MvPolynomial ℕ k` -/

section Counterexample

attribute [local instance 100] LieRing.ofAssociativeRing

open PaperLib (nonUnitalWordProd nonUnitalWordProd_zero nonUnitalWordProd_succ IsNilpotentSet
  isNilpotentSet_iff GolodAlgebra)

universe u

private def mulLeftLinearMap (k A : Type*) [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [SMulCommClass k A A] [IsScalarTower k A A] : A →ₗ[k] Module.End k A where
  toFun := LinearMap.mulLeft k
  map_add' a b := by ext x; simp [add_mul]
  map_smul' c a := by ext x; simp [smul_mul_assoc]

private def mulLeftNonUnitalAlgHom (k A : Type*) [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [SMulCommClass k A A] [IsScalarTower k A A] : A →ₙₐ[k] Module.End k A where
  toFun := LinearMap.mulLeft k
  map_smul' c a := by ext x; simp [smul_mul_assoc]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp [add_mul]
  map_mul' a b := by ext x; simp

private lemma list_ofFn_mulLeft_prod {k A : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [SMulCommClass k A A] [IsScalarTower k A A] :
    ∀ (n : ℕ) (f : Fin (n + 1) → A),
      (List.ofFn fun i : Fin (n + 1) ↦ mulLeftNonUnitalAlgHom k A (f i)).prod =
        mulLeftNonUnitalAlgHom k A (nonUnitalWordProd n f)
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ', List.prod_concat,
      list_ofFn_mulLeft_prod n (fun i ↦ f i.castSucc), ← map_mul, nonUnitalWordProd_succ]

private lemma mul_nonUnitalWordProd_cons {A : Type*} [Semigroup A] (c : A) :
    ∀ (r : ℕ) (f : Fin (r + 1) → A),
      c * nonUnitalWordProd r f = nonUnitalWordProd (r + 1) (Fin.cons c f)
  | 0, _ => by simp
  | r + 1, f => by
    rw [nonUnitalWordProd_succ, ← mul_assoc,
      mul_nonUnitalWordProd_cons c r (fun i ↦ f i.castSucc)]
    have hcast : (fun i : Fin (r + 2) ↦ (Fin.cons c f : Fin (r + 3) → A) i.castSucc) =
        Fin.cons c (fun i : Fin (r + 1) ↦ f i.castSucc) := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    (conv_rhs => rw [nonUnitalWordProd_succ, hcast]); rfl

private def mulLeftLieSubalgebra {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] (C : NonUnitalSubalgebra k A) :
    LieSubalgebra k (Module.End k A) where
  toSubmodule := C.toSubmodule.map (mulLeftLinearMap k A)
  lie_mem' := by
    intro F G hF hG
    rcases Submodule.mem_map.mp hF with ⟨c₁, hc₁, rfl⟩
    rcases Submodule.mem_map.mp hG with ⟨c₂, hc₂, rfl⟩
    refine Submodule.mem_map.mpr
      ⟨c₁ * c₂ - c₂ * c₁, C.sub_mem (C.mul_mem hc₁ hc₂) (C.mul_mem hc₂ hc₁), ?_⟩
    ext x; simp [mulLeftLinearMap, Ring.lie_def, sub_mul, mul_assoc]

private lemma mem_mulLeftLieSubalgebra {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] {C : NonUnitalSubalgebra k A}
    {F : Module.End k A} :
    F ∈ mulLeftLieSubalgebra C ↔ F ∈ mulLeftNonUnitalAlgHom k A '' (C : Set A) :=
  Submodule.mem_map

private lemma nilpotent_and_uniformlyLocallyNilpotent_lieSpan_of_subset_mulLeft
    {k A : Type*} [CommRing k] [NonUnitalRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] (C : NonUnitalSubalgebra k A)
    (hCnil : IsNilpotentSet (C : Set A)) {S : Set (Module.End k A)}
    (hS : S ⊆ mulLeftNonUnitalAlgHom k A '' (C : Set A)) :
    let K := LieSubalgebra.lieSpan k (Module.End k A) S
    LieRing.IsNilpotent K ∧
      Module.End.IsUniformlyLocallyNilpotentSet (K : Set (Module.End k A)) := by
  let φ := mulLeftNonUnitalAlgHom k A
  let K := LieSubalgebra.lieSpan k (Module.End k A) S
  have hKC : (K : Set (Module.End k A)) ⊆ φ '' (C : Set A) := by
    have hle : K ≤ mulLeftLieSubalgebra C :=
      LieSubalgebra.lieSpan_le.mpr fun F hF ↦ mem_mulLeftLieSubalgebra.mpr (hS hF)
    exact fun F hF ↦ mem_mulLeftLieSubalgebra.mp (hle hF)
  obtain ⟨N, hN⟩ := (isNilpotentSet_iff (C : Set A)).mp hCnil
  refine ⟨?_, ?_⟩
  · let P : ℕ → Submodule k A := fun r ↦
      Submodule.span k {x : A | ∃ f : Fin (r + 1) → A, (∀ i, f i ∈ C) ∧ x = nonUnitalWordProd r f}
    have hCP0 : (C : Set A) ⊆ (P 0 : Set A) := fun c hc ↦
      Submodule.subset_span ⟨fun _ ↦ c, fun _ ↦ hc, (nonUnitalWordProd_zero fun _ ↦ c).symm⟩
    have hP_comm : ∀ (r : ℕ) {c : A}, c ∈ C → ∀ {u : A}, u ∈ P r →
        c * u - u * c ∈ P (r + 1) := by
      intro r c hc u hu
      refine (P (r + 1)).sub_mem ?_ ?_
      · induction hu using Submodule.span_induction with
        | mem _ hu =>
          obtain ⟨f, hfC, rfl⟩ := hu
          exact Submodule.subset_span
            ⟨Fin.cons c f, fun i ↦ Fin.cases hc (fun j ↦ hfC j) i, mul_nonUnitalWordProd_cons c r f⟩
        | zero => rw [mul_zero]; exact (P (r + 1)).zero_mem
        | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact (P (r + 1)).add_mem ih₁ ih₂
        | smul s _ _ ih => rw [mul_smul_comm]; exact (P (r + 1)).smul_mem s ih
      · induction hu using Submodule.span_induction with
        | mem _ hu =>
          obtain ⟨f, hfC, rfl⟩ := hu
          refine Submodule.subset_span
            ⟨Fin.snoc f c, fun i ↦ Fin.lastCases (by simp [hc]) (fun j ↦ by simp [hfC j]) i, ?_⟩
          rw [nonUnitalWordProd_succ, Fin.snoc_last]; simp
        | zero => rw [zero_mul]; exact (P (r + 1)).zero_mem
        | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact (P (r + 1)).add_mem ih₁ ih₂
        | smul s _ _ ih => rw [smul_mul_assoc]; exact (P (r + 1)).smul_mem s ih
    have hPN_bot : P N = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hy => obtain ⟨f, hfC, rfl⟩ := hy; exact hN f hfC
      | zero => rfl
      | add _ _ _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
      | smul s _ _ ih => rw [ih, smul_zero]
    have hlcs_sub : ∀ r : ℕ, ∀ z ∈ LieModule.lowerCentralSeries k K K r,
        (z : Module.End k A) ∈ φ '' (P r : Set A) := by
      intro r; induction r with
      | zero => intro z _; obtain ⟨c, hc, hcz⟩ := hKC z.2; exact ⟨c, hCP0 hc, hcz⟩
      | succ r ih =>
        let Q : Submodule k K :=
          ((P (r + 1)).map (mulLeftLinearMap k A)).comap K.toSubmodule.subtype
        intro z hz
        rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
        have hzQ : z ∈ Q := by
          refine (Submodule.span_le.mpr ?_) hz
          rintro _ ⟨x, -, y, hy, rfl⟩
          obtain ⟨c, hc, hcx⟩ := hKC x.2
          obtain ⟨u, hu, huy⟩ := ih y hy
          change ⁅x.1, y.1⁆ ∈ (P (r + 1)).map (mulLeftLinearMap k A)
          rw [← hcx, ← huy, Ring.lie_def]
          refine Submodule.mem_map.mpr ⟨c * u - u * c, hP_comm r hc hu, ?_⟩
          ext w; simp [φ, mulLeftLinearMap, mulLeftNonUnitalAlgHom, sub_mul, mul_assoc]
        obtain ⟨u, hu, huz⟩ := Submodule.mem_map.mp hzQ
        exact ⟨u, hu, huz⟩
    refine (LieModule.isNilpotent_iff k K K).mpr ⟨N, ?_⟩
    rw [LieSubmodule.eq_bot_iff]; intro z hz
    obtain ⟨u, hu, huz⟩ := hlcs_sub N z hz
    rw [SetLike.mem_coe, hPN_bot, Submodule.mem_bot] at hu
    exact Subtype.ext (by rw [← huz, hu, map_zero, ZeroMemClass.coe_zero])
  · rw [Module.End.isUniformlyLocallyNilpotentSet_iff]; intro x
    refine ⟨N + 1, Nat.succ_pos N, fun w hw hlen ↦ ?_⟩
    choose f hfC hfeq using fun i : Fin (N + 1) ↦ hKC (hw (w[i.1]'(by omega)) (List.getElem_mem _))
    have hw_eq : w = List.ofFn (fun i : Fin (N + 1) ↦ φ (f i)) :=
      List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by
        simp only [List.getElem_ofFn]; exact (hfeq ⟨i, by omega⟩).symm
    rw [hw_eq, list_ofFn_mulLeft_prod, hN f hfC, map_zero, LinearMap.zero_apply]

private lemma not_isWeaklyLocallyFiniteSet_lieSpan_mulLeft_of_not_finiteDimensional
    {k A : Type*} [Field k] [NonUnitalRing A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] {m : ℕ}
    {g : Fin m → A} (hgen : NonUnitalAlgebra.adjoin k (Set.range g) = ⊤)
    (hinf : ¬ FiniteDimensional k A) :
    ¬ Module.End.IsWeaklyLocallyFiniteSet
      (LieSubalgebra.lieSpan k (Module.End k A)
        (Set.range fun i : Fin m ↦ mulLeftNonUnitalAlgHom k A (g i)) : Set (Module.End k A)) := by
  let φ := mulLeftNonUnitalAlgHom k A
  let Δ₀ : Set (Module.End k A) := Set.range fun i : Fin m ↦ φ (g i)
  intro hwlf
  have hadj_lf : Module.End.IsLocallyFiniteSet
      (NonUnitalAlgebra.adjoin k Δ₀ : Set (Module.End k A)) :=
    ((Module.End.isWeaklyLocallyFiniteSet_def _).mp hwlf Δ₀ (Set.finite_range _)
      LieSubalgebra.subset_lieSpan).nonUnitalAdjoin
  have hrange_sub : Set.range φ ⊆ (NonUnitalAlgebra.adjoin k Δ₀ : Set (Module.End k A)) := by
    rintro _ ⟨a, rfl⟩
    induction (hgen ▸ trivial : a ∈ NonUnitalAlgebra.adjoin k (Set.range g)) using
      NonUnitalAlgebra.adjoin_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact NonUnitalAlgebra.subset_adjoin k ⟨i, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact mul_mem ih₁ ih₂
    | smul c _ _ ih => rw [map_smul]; exact SMulMemClass.smul_mem c ih
  have hφ_lf := Module.End.isLocallyFiniteSet_iff.mp (hadj_lf.mono hrange_sub)
  choose U hUFG hgU hUinv using fun i : Fin m ↦ hφ_lf (g i)
  let W : Submodule k A := (Finset.univ : Finset (Fin m)).sup U
  have hWFG : W.FG :=
    Finset.sup_induction Submodule.fg_bot (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun i _ ↦ hUFG i
  let M : Submodule k A :=
    Submodule.span k (Set.range g) ⊔ ⨆ i : Fin m, LinearMap.range (LinearMap.mulRight k (g i))
  have hM_left : ∀ (x : A), ∀ y ∈ M, x * y ∈ M := by
    intro x; change M ≤ M.comap (LinearMap.mulLeft k x)
    refine sup_le (Submodule.span_le.mpr ?_) (iSup_le fun i ↦ ?_)
    · rintro _ ⟨i, rfl⟩; exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)
    · rintro _ ⟨a, rfl⟩; change x * (a * g i) ∈ M; rw [← mul_assoc]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨x * a, rfl⟩)
  let MAlg : NonUnitalSubalgebra k A := { M with mul_mem' := fun {x y} _ hy ↦ hM_left x y hy }
  have hM_top : M = ⊤ := by
    have hle : (⊤ : NonUnitalSubalgebra k A) ≤ MAlg :=
      hgen ▸ NonUnitalAlgebra.adjoin_le fun _ hx ↦ Submodule.mem_sup_left (Submodule.subset_span hx)
    exact top_unique fun _ _ ↦ hle trivial
  have hMW : M ≤ W := sup_le
    (Submodule.span_le.mpr fun _ ⟨i, hEq⟩ ↦
      hEq ▸ Finset.le_sup (f := U) (Finset.mem_univ i) (hgU i))
    (iSup_le fun i _ ⟨a, hEq⟩ ↦
      hEq ▸ Finset.le_sup (f := U) (Finset.mem_univ i) (hUinv i (φ a) ⟨a, rfl⟩ (g i) (hgU i)))
  exact hinf ⟨eq_top_iff.mpr (hM_top ▸ hMW) ▸ hWFG⟩

/-- Let $B = k[X_n : n \in \mathbb{N}]$ be the commutative polynomial ring in countably infinitely
many variables over a field $k$. For every integer $m \ge 2$, there exists a Lie subalgebra
$\mathcal{L}_m \le \mathrm{Der}_k(B)$ such that:
1. $\mathcal{L}_m$ is $m$-generated as a Lie algebra;
2. $\mathcal{L}_m \subseteq \mathrm{lnd}_k(B) \subseteq \mathrm{LFD}_k(B)$ and $\mathcal{L}_m$ is
   not a weakly locally finite subset of $\mathrm{Der}_k(B)$;
3. every $(m - 1)$-generated Lie subalgebra $K \le \mathcal{L}_m$ is a nilpotent Lie algebra, a
   locally nilpotent subset of $\mathrm{Der}_k(B)$, and a locally finite subset of
   $\mathrm{Der}_k(B)$. -/
theorem exists_counterexample_lieSubalgebra (k : Type u) [Field k] {m : ℕ} (hm : 2 ≤ m) :
    ∃ Lm : LieSubalgebra k (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k)),
      (∃ G : Fin m → TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k),
        LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k))
          (Set.range G) = Lm) ∧
      (Lm : Set (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k))) ⊆ lnd k (MvPolynomial ℕ k) ∧
      lnd k (MvPolynomial ℕ k) ⊆ lfd k (MvPolynomial ℕ k) ∧
      ¬ IsWeaklyLocallyFiniteDerSet
          (Lm : Set (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k))) ∧
      ∀ K : LieSubalgebra k (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k)),
        K ≤ Lm →
        (∃ S : Set (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k)),
          S.Finite ∧ S.ncard ≤ m - 1 ∧
          LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k)) S = K) →
        LieRing.IsNilpotent K ∧
          IsLocallyNilpotentDerSet (K : Set (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k))) ∧
          IsLocallyFiniteDerSet (K : Set (TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k))) := by
  classical
  let A := GolodAlgebra k m
  let B := MvPolynomial ℕ k
  let φ := mulLeftNonUnitalAlgHom k A
  let g : Fin m → A := GolodAlgebra.gen
  let Δ₀ : Set (Module.End k A) := Set.range fun i : Fin m ↦ φ (g i)
  let L : LieSubalgebra k (Module.End k A) := LieSubalgebra.lieSpan k (Module.End k A) Δ₀
  have hL_range : (L : Set (Module.End k A)) ⊆ Set.range φ := by
    have hle : L ≤ mulLeftLieSubalgebra (⊤ : NonUnitalSubalgebra k A) :=
      LieSubalgebra.lieSpan_le.mpr fun _ ⟨i, hEq⟩ ↦ mem_mulLeftLieSubalgebra.mpr ⟨g i, trivial, hEq⟩
    intro F hF; obtain ⟨a, -, rfl⟩ := mem_mulLeftLieSubalgebra.mp (hle hF); exact ⟨a, rfl⟩
  have htrdeg : Algebra.trdeg k B = Module.rank k A := by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_nat, Cardinal.lift_aleph0,
      GolodAlgebra.rank_eq_aleph0 hm]
  obtain ⟨_, ψ, -, hψ_inj, -, -, hψ_iff⟩ :=
    exists_polynomial_derivation_lift_of_algEquiv (AlgEquiv.refl : MvPolynomial ℕ k ≃ₐ[k] B) htrdeg
  let Lm : LieSubalgebra k (TauCeti.derivationLieAlgebra k B) := L.map ψ
  have hLm_coe :
      (Lm : Set (TauCeti.derivationLieAlgebra k B)) = ψ '' (L : Set (Module.End k A)) := by
    ext D; simp [Lm]
  have hsub_prop : ∀ K : LieSubalgebra k (TauCeti.derivationLieAlgebra k B), K ≤ Lm →
      (∃ S : Set (TauCeti.derivationLieAlgebra k B), S.Finite ∧ S.ncard ≤ m - 1 ∧
        LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) S = K) →
      LieRing.IsNilpotent K ∧
        IsLocallyNilpotentDerSet (K : Set (TauCeti.derivationLieAlgebra k B)) ∧
        IsLocallyFiniteDerSet (K : Set (TauCeti.derivationLieAlgebra k B)) := by
    intro K hKLm ⟨S, hSfin, hScard, hSspan⟩
    have hSLm : S ⊆ (Lm : Set (TauCeti.derivationLieAlgebra k B)) :=
      LieSubalgebra.subset_lieSpan.trans (hSspan ▸ hKLm)
    let S₀ : Set (Module.End k A) := ψ ⁻¹' S
    have hS₀fin : S₀.Finite := hSfin.preimage hψ_inj.injOn
    have hψS₀ : ψ '' S₀ = S := by
      ext D; simp only [Set.mem_image, Set.mem_preimage, S₀]
      refine ⟨by rintro ⟨_, hF, rfl⟩; exact hF, fun hDS ↦ ?_⟩
      obtain ⟨F, _, rfl⟩ := hSLm hDS; exact ⟨F, hDS, rfl⟩
    have hS₀card : S₀.ncard ≤ m - 1 := by
      have heq := Set.ncard_image_of_injective S₀ hψ_inj
      exact (hψS₀ ▸ heq).symm.trans_le hScard
    have hS₀L : S₀ ⊆ (L : Set (Module.End k A)) := fun F hF ↦ by
      obtain ⟨F', hF'L, hEq⟩ := hSLm hF; exact hψ_inj hEq ▸ hF'L
    let liftA : Module.End k A → A := fun F ↦
      if h : F ∈ Set.range φ then Classical.choose h else 0
    let H_A : Set A := liftA '' S₀
    have hHA_nil : IsNilpotentSet H_A :=
      GolodAlgebra.isNilpotentSet_of_ncard_le hm (hS₀fin.image liftA)
        ((Set.ncard_image_le hS₀fin).trans hS₀card)
    let C : NonUnitalSubalgebra k A := NonUnitalAlgebra.adjoin k H_A
    have hS₀C : S₀ ⊆ φ '' (C : Set A) := fun F hF ↦ by
      have hFrange : F ∈ Set.range φ := hL_range (hS₀L hF)
      refine ⟨liftA F, NonUnitalAlgebra.subset_adjoin k ⟨F, hF, rfl⟩, ?_⟩
      dsimp only [liftA]; rw [dite_eq_left hFrange]; exact Classical.choose_spec hFrange
    let K₀ := LieSubalgebra.lieSpan k (Module.End k A) S₀
    obtain ⟨hK₀_nil, hK₀_uln⟩ :=
      nilpotent_and_uniformlyLocallyNilpotent_lieSpan_of_subset_mulLeft C hHA_nil.adjoin hS₀C
    have hK_map : K₀.map ψ = K := by rw [LieSubalgebra.map_lieSpan, hψS₀, hSspan]
    have hK_coe : (K : Set (TauCeti.derivationLieAlgebra k B)) =
        ψ '' (K₀ : Set (Module.End k A)) := by rw [← hK_map]; ext D; simp
    have hK_nil : LieRing.IsNilpotent K := by
      rw [← hK_map]
      let eK : K₀ ≃ₗ⁅k⁆ K₀.map ψ := LieSubalgebra.equivMapOfInjective (f := ψ) K₀ hψ_inj
      exact (Equiv.lieModule_isNilpotent_iff eK eK.toLinearEquiv
        (fun x y ↦ (eK.map_lie x y).symm)).mp hK₀_nil
    have hK_ln : IsLocallyNilpotentDerSet (K : Set (TauCeti.derivationLieAlgebra k B)) := by
      rw [hK_coe]; exact ((hψ_iff (K₀ : Set (Module.End k A))).1.1).mp hK₀_uln.isLocallyNilpotentSet
    exact ⟨hK_nil, hK_ln,
      isLocallyFiniteDerSet_of_fg_of_isLocallyNilpotentDerSet K ⟨S, hSfin, hSspan⟩ hK_ln⟩
  refine ⟨Lm, ⟨fun i ↦ ψ (φ (g i)), ?_⟩, fun D hD ↦ ?_, lnd_subset_lfd, fun hLm_wlf ↦ ?_, hsub_prop⟩
  · have himg : ψ '' Δ₀ = Set.range (fun i : Fin m ↦ ψ (φ (g i))) := by ext D; simp [Δ₀]
    rw [← himg, ← LieSubalgebra.map_lieSpan]
  · let K₁ := LieSubalgebra.lieSpan k (TauCeti.derivationLieAlgebra k B) {D}
    have hK₁Lm : K₁ ≤ Lm := LieSubalgebra.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hD)
    have hcard1 : ({D} : Set (TauCeti.derivationLieAlgebra k B)).ncard ≤ m - 1 := by
      rw [Set.ncard_singleton]; omega
    exact (hsub_prop K₁ hK₁Lm ⟨{D}, Set.finite_singleton D, hcard1, rfl⟩).2.1.subset_lnd
      (LieSubalgebra.subset_lieSpan rfl)
  · rw [hLm_coe] at hLm_wlf
    exact not_isWeaklyLocallyFiniteSet_lieSpan_mulLeft_of_not_finiteDimensional
      GolodAlgebra.adjoin_range_gen (GolodAlgebra.not_finiteDimensional hm)
      (((hψ_iff (L : Set (Module.End k A))).2.2).mpr hLm_wlf)

/-- For any field $k$, the polynomial algebra $k[X_n : n \in \mathbb{N}]$ in countably infinitely
many variables is not derivation-finite over $k$. -/
theorem not_isDerivationFinite_mvPolynomial_nat (k : Type u) [Field k] :
    ¬ IsDerivationFinite k (MvPolynomial ℕ k) := by
  classical
  rintro ⟨⟨S, hS⟩⟩
  let N : ℕ := (S.biUnion MvPolynomial.vars).sup id + 1
  let D : TauCeti.derivationLieAlgebra k (MvPolynomial ℕ k) :=
    TauCeti.derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv N)
  have hDN_zero : D = 0 := by
    refine hS D fun p hp ↦ ?_
    rw [TauCeti.derivationEquivDerivationLieAlgebra_apply]
    refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem_vars ↦ ?_
    have hmem : N ∈ S.biUnion MvPolynomial.vars := Finset.mem_biUnion.mpr ⟨p, hp, hmem_vars⟩
    have hle : N ≤ (S.biUnion MvPolynomial.vars).sup id := Finset.le_sup (f := id) hmem
    omega
  have hX : (D : Module.End k (MvPolynomial ℕ k)) (MvPolynomial.X N) = 1 := by
    rw [TauCeti.derivationEquivDerivationLieAlgebra_apply, MvPolynomial.pderiv_X_self]
  rw [hDN_zero, ZeroMemClass.coe_zero, LinearMap.zero_apply] at hX
  exact one_ne_zero hX.symm

end Counterexample

/-! ### 4. Intended-domain joint non-vacuity and sharpness benchmarks -/

section NonVacuityBenchmarks

open AlgebraicGeometry CategoryTheory

/-- The partial Euler derivation $D_1 = X_0 \frac{\partial}{\partial X_0}$ on
$\mathbb{Q}[X_0, X_1]$, bundled in `TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ)`. -/
noncomputable def bivariateEulerDerivation :
    TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ) :=
  TauCeti.derivationEquivDerivationLieAlgebra
    (MvPolynomial.mkDerivation ℚ fun i : Fin 2 ↦ if i = 0 then MvPolynomial.X 0 else 0)

theorem bivariateEulerDerivation_def :
    bivariateEulerDerivation =
      TauCeti.derivationEquivDerivationLieAlgebra
        (MvPolynomial.mkDerivation ℚ fun i : Fin 2 ↦ if i = 0 then MvPolynomial.X 0 else 0) :=
  (rfl)

/-- The partial derivative $D_2 = \frac{\partial}{\partial X_0}$ on $\mathbb{Q}[X_0, X_1]$, bundled
in `TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ)`. -/
noncomputable def bivariatePartialDerivation :
    TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ) :=
  TauCeti.derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv (0 : Fin 2))

theorem bivariatePartialDerivation_def :
    bivariatePartialDerivation =
      TauCeti.derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv (0 : Fin 2)) :=
  (rfl)

/-- The 2-dimensional non-abelian solvable Lie subalgebra
$\mathrm{Span}_{\mathbb{Q}}\{X_0 \partial_{X_0}, \partial_{X_0}\} \le
\mathrm{Der}_{\mathbb{Q}}(\mathbb{Q}[X_0, X_1])$. -/
noncomputable def bivariateSolvableLieSubalgebra :
    LieSubalgebra ℚ (TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ)) :=
  LieSubalgebra.lieSpan ℚ (TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ))
    {bivariateEulerDerivation, bivariatePartialDerivation}

theorem bivariateSolvableLieSubalgebra_def :
    bivariateSolvableLieSubalgebra =
      LieSubalgebra.lieSpan ℚ (TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ))
        {bivariateEulerDerivation, bivariatePartialDerivation} :=
  (rfl)

private lemma bracket_bivariatePartial_bivariateEuler :
    ⁅bivariatePartialDerivation, bivariateEulerDerivation⁆ = bivariatePartialDerivation := by
  rw [bivariatePartialDerivation_def, bivariateEulerDerivation_def, ← LieEquiv.map_lie]
  congr 1; apply MvPolynomial.derivation_ext; intro i
  rw [Derivation.commutator_apply, MvPolynomial.mkDerivation_X]
  fin_cases i <;> simp

private lemma bivariatePartialDerivation_ne_zero : bivariatePartialDerivation ≠ 0 := fun h0 ↦ by
  have hX : (bivariatePartialDerivation : Module.End ℚ (MvPolynomial (Fin 2) ℚ))
      (MvPolynomial.X 0) = 1 := by
    rw [bivariatePartialDerivation_def, TauCeti.derivationEquivDerivationLieAlgebra_apply]; simp
  rw [h0, ZeroMemClass.coe_zero, LinearMap.zero_apply] at hX
  exact one_ne_zero hX.symm

private lemma bivariateEulerDerivation_notMem_lnd :
    bivariateEulerDerivation ∉ lnd ℚ (MvPolynomial (Fin 2) ℚ) := by
  rw [mem_lnd_iff]; intro h; obtain ⟨n, hn⟩ := h (MvPolynomial.X 0)
  have hpow : ∀ m : ℕ, ((bivariateEulerDerivation : Module.End ℚ (MvPolynomial (Fin 2) ℚ)) ^ m)
      (MvPolynomial.X 0) = MvPolynomial.X 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, bivariateEulerDerivation_def,
        TauCeti.derivationEquivDerivationLieAlgebra_apply, MvPolynomial.mkDerivation_X]; simp
  exact (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) (hpow n ▸ hn)

private lemma bivariateSolvableLieSubalgebra_toSubmodule :
    bivariateSolvableLieSubalgebra.toSubmodule =
      Submodule.span ℚ {bivariateEulerDerivation, bivariatePartialDerivation} := by
  let M : Submodule ℚ (TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ)) :=
    Submodule.span ℚ {bivariateEulerDerivation, bivariatePartialDerivation}
  have hlie_M : ∀ {x y}, x ∈ M → y ∈ M → ⁅x, y⁆ ∈ M := by
    intro x y hx hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem u v hu hv =>
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rw [lie_self]; exact M.zero_mem
      · rw [← lie_skew, bracket_bivariatePartial_bivariateEuler]
        exact M.neg_mem (Submodule.subset_span (Or.inr rfl))
      · rw [bracket_bivariatePartial_bivariateEuler]; exact Submodule.subset_span (Or.inr rfl)
      · rw [lie_self]; exact M.zero_mem
    | zero_left _ _ => rw [zero_lie]; exact M.zero_mem
    | zero_right _ _ => rw [lie_zero]; exact M.zero_mem
    | add_left _ _ _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact M.add_mem ih₁ ih₂
    | add_right _ _ _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact M.add_mem ih₁ ih₂
    | smul_left c _ _ _ _ ih => rw [smul_lie]; exact M.smul_mem c ih
    | smul_right c _ _ _ _ ih => rw [lie_smul]; exact M.smul_mem c ih
  let K : LieSubalgebra ℚ (TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ)) :=
    { toSubmodule := M, lie_mem' := hlie_M }
  rw [bivariateSolvableLieSubalgebra_def]
  exact le_antisymm ((LieSubalgebra.lieSpan_le (K := K)).mpr Submodule.subset_span)
    LieSubalgebra.submodule_span_le_lieSpan

/-- `bivariateSolvableLieSubalgebra` is a solvable Lie algebra (derived length $2$). -/
instance instIsSolvableBivariateSolvableLieSubalgebra :
    LieAlgebra.IsSolvable bivariateSolvableLieSubalgebra := by
  let L := bivariateSolvableLieSubalgebra
  let e₂ : L := ⟨bivariatePartialDerivation, by
    dsimp only [L]; rw [bivariateSolvableLieSubalgebra_def]
    exact LieSubalgebra.subset_lieSpan (Or.inr rfl)⟩
  have hD1 : (LieAlgebra.derivedSeries ℚ L 1 : Submodule ℚ L) ≤ Submodule.span ℚ {e₂} := by
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    have hx : x.1 ∈ Submodule.span ℚ {bivariateEulerDerivation, bivariatePartialDerivation} := by
      rw [← bivariateSolvableLieSubalgebra_toSubmodule]; exact x.2
    have hy : y.1 ∈ Submodule.span ℚ {bivariateEulerDerivation, bivariatePartialDerivation} := by
      rw [← bivariateSolvableLieSubalgebra_toSubmodule]; exact y.2
    obtain ⟨a₁, b₁, hxEq⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨a₂, b₂, hyEq⟩ := Submodule.mem_span_pair.mp hy
    refine Submodule.mem_span_singleton.mpr ⟨b₁ * a₂ - a₁ * b₂, Subtype.ext ?_⟩
    change (b₁ * a₂ - a₁ * b₂) • bivariatePartialDerivation = ⁅x.1, y.1⁆
    rw [← hxEq, ← hyEq, add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
      lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self,
      bracket_bivariatePartial_bivariateEuler,
      ← lie_skew bivariateEulerDerivation bivariatePartialDerivation,
      bracket_bivariatePartial_bivariateEuler]
    simp only [smul_zero, add_zero, zero_add, smul_neg, smul_smul]
    rw [sub_smul, sub_eq_add_neg, add_comm]
  refine LieAlgebra.IsSolvable.mk (R := ℚ) (k := 2) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.eq_bot_iff]
  intro z hz
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
  refine Submodule.span_induction (p := fun w _ ↦ w = 0) ?_ rfl
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [ih₁, ih₂, add_zero]) (fun c _ _ ih ↦ by rw [ih, smul_zero]) hz
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp (hD1 hu)
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp (hD1 hv)
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

private lemma isLocallyFiniteDerSet_bivariateSolvableLieSubalgebra :
    IsLocallyFiniteDerSet
      (bivariateSolvableLieSubalgebra :
        Set (TauCeti.derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ))) := by
  let B := MvPolynomial (Fin 2) ℚ
  let Δ : Set (TauCeti.derivationLieAlgebra ℚ B) :=
    {bivariateEulerDerivation, bivariatePartialDerivation}
  suffices hΔ : IsLocallyFiniteDerSet Δ by rw [bivariateSolvableLieSubalgebra_def]; exact hΔ.lieSpan
  rw [isLocallyFiniteDerSet_def,
    TauCeti.derivationLieAlgebra.isLocallyFiniteSet_iff_of_adjoin_eq_top Δ
      MvPolynomial.adjoin_range_X]
  rintro _ ⟨i, rfl⟩
  rw [TauCeti.derivationLieAlgebra.mem_locfinSubalgebra_iff, Module.End.mem_locfinSubmodule_iff]
  let U : Submodule ℚ B := Submodule.span ℚ {(1 : B), MvPolynomial.X 0, MvPolynomial.X 1}
  have hxU : MvPolynomial.X i ∈ U := by
    fin_cases i
    · exact Submodule.subset_span (Or.inr (Or.inl rfl))
    · exact Submodule.subset_span (Or.inr (Or.inr rfl))
  refine ⟨U, Submodule.fg_span (((Set.finite_singleton _).insert _).insert _), hxU, ?_⟩
  rintro _ ⟨D, hD, rfl⟩ u hu
  induction hu using Submodule.span_induction with
  | mem y hy =>
    rcases hD with rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rw [TauCeti.derivationLieAlgebra.apply_one_eq_zero]; exact U.zero_mem
    · rw [bivariateEulerDerivation_def, TauCeti.derivationEquivDerivationLieAlgebra_apply,
        MvPolynomial.mkDerivation_X]; simp only [↓reduceIte]
      exact Submodule.subset_span (Or.inr (Or.inl rfl))
    · rw [bivariateEulerDerivation_def, TauCeti.derivationEquivDerivationLieAlgebra_apply,
        MvPolynomial.mkDerivation_X, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; exact U.zero_mem
    · rw [TauCeti.derivationLieAlgebra.apply_one_eq_zero]; exact U.zero_mem
    · rw [bivariatePartialDerivation_def, TauCeti.derivationEquivDerivationLieAlgebra_apply,
        MvPolynomial.pderiv_X_self]; exact Submodule.subset_span (Or.inl rfl)
    · rw [bivariatePartialDerivation_def, TauCeti.derivationEquivDerivationLieAlgebra_apply,
        MvPolynomial.pderiv_X_of_ne (by decide)]; exact U.zero_mem
  | zero => rw [map_zero]; exact U.zero_mem
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact U.add_mem ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact U.smul_mem c ih

/-- **Intended-domain joint non-vacuity benchmark on $\mathbb{Q}[X_0, X_1]$**: on the
infinite-dimensional derivation-finite polynomial domain $B = \mathbb{Q}[X_0, X_1]$, the
2-dimensional Lie subalgebra $L = \mathrm{Span}_{\mathbb{Q}}\{X_0 \partial_{X_0}, \partial_{X_0}\}$
is non-abelian (`¬ IsLieAbelian L`), solvable (`LieAlgebra.IsSolvable L`), contains a non-nilpotent
derivation ($X_0 \partial_{X_0} \notin \mathrm{lnd}_{\mathbb{Q}}(B)$), consists of locally finite
derivations ($L \subseteq \mathrm{LFD}_{\mathbb{Q}}(B)$), and jointly satisfies the hypotheses and
conclusions of `main_theorem`, `corollary_derivedSeries`, and `corollary_solvable`. -/
theorem nonvacuous_bivariate_solvable_benchmark :
    let B := MvPolynomial (Fin 2) ℚ
    let L := bivariateSolvableLieSubalgebra
    ¬ FiniteDimensional ℚ B ∧
      IsDerivationFinite ℚ B ∧
      ¬ IsLieAbelian L ∧
      LieAlgebra.IsSolvable L ∧
      bivariateEulerDerivation ∈ L ∧
      bivariateEulerDerivation ∉ lnd ℚ B ∧
      (L : Set (TauCeti.derivationLieAlgebra ℚ B)) ⊆ lfd ℚ B ∧
      IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra ℚ B)) ∧
      FiniteDimensional ℚ L := by
  let B := MvPolynomial (Fin 2) ℚ
  let L := bivariateSolvableLieSubalgebra
  have hB_inf : ¬ FiniteDimensional ℚ B := fun _ ↦ by
    have : Finite (Fin 2 →₀ ℕ) :=
      Module.Finite.finite_basis (MvPolynomial.basisMonomials (Fin 2) ℚ)
    have : Infinite (Fin 2 →₀ ℕ) :=
      Infinite.of_injective (fun n : ℕ ↦ Finsupp.single (0 : Fin 2) n) fun m n h ↦ by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    exact not_finite (Fin 2 →₀ ℕ)
  have hnot_ab : ¬ IsLieAbelian L := fun _ ↦ by
    let e₁ : L := ⟨bivariateEulerDerivation, by
      dsimp only [L]; rw [bivariateSolvableLieSubalgebra_def]
      exact LieSubalgebra.subset_lieSpan (Or.inl rfl)⟩
    let e₂ : L := ⟨bivariatePartialDerivation, by
      dsimp only [L]; rw [bivariateSolvableLieSubalgebra_def]
      exact LieSubalgebra.subset_lieSpan (Or.inr rfl)⟩
    have hval := congrArg Subtype.val (trivial_lie_zero L L e₂ e₁)
    rw [LieSubalgebra.coe_bracket, bracket_bivariatePartial_bivariateEuler,
      ZeroMemClass.coe_zero] at hval
    exact bivariatePartialDerivation_ne_zero hval
  have hL_lf := isLocallyFiniteDerSet_bivariateSolvableLieSubalgebra
  have hL_lfd := hL_lf.isWeaklyLocallyFiniteDerSet.subset_lfd
  refine ⟨hB_inf, inferInstance, hnot_ab, inferInstance, ?_, bivariateEulerDerivation_notMem_lnd,
    hL_lfd, corollary_solvable L hL_lfd, finiteDimensional_of_isLocallyFiniteDerSet L hL_lf⟩
  rw [bivariateSolvableLieSubalgebra_def]; exact LieSubalgebra.subset_lieSpan (Or.inl rfl)

private lemma exists_spec_solvable_witness_of_finiteType {k B : Type} [Field k] [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] (hB_inf : ¬ FiniteDimensional k B)
    (L₀ : LieSubalgebra k (TauCeti.derivationLieAlgebra k B)) [LieAlgebra.IsSolvable L₀]
    (hL₀_not_ab : ¬ IsLieAbelian L₀)
    (hL₀_lf : IsLocallyFiniteDerSet (L₀ : Set (TauCeti.derivationLieAlgebra k B))) :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of k))) (_ : X.IsQuasiAffine)
      (_ : LocallyOfFiniteType (X ↘ Spec (.of k)))
      (L : LieSubalgebra k (TauCeti.derivationLieAlgebra k Γ(X, ⊤)))
      (_ : LieAlgebra.IsSolvable L),
      ¬ FiniteDimensional k Γ(X, ⊤) ∧ ¬ IsLieAbelian L ∧
      (L : Set (TauCeti.derivationLieAlgebra k Γ(X, ⊤))) ⊆ lfd k Γ(X, ⊤) ∧
      IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra k Γ(X, ⊤))) ∧
      ∃ Lseq : ℕ → LieSubalgebra k (TauCeti.derivationLieAlgebra k Γ(X, ⊤)),
        Monotone Lseq ∧
          (∀ n, IsLocallyFiniteDerSet
            (Lseq n : Set (TauCeti.derivationLieAlgebra k Γ(X, ⊤)))) ∧
          (⨆ n, Lseq n) = L := by
  let fSpec : Spec (.of B) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k B))
  have hft : LocallyOfFiniteType fSpec :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k B))).mpr
      (RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType k B›)
  let ov : (Spec (.of B)).Over (Spec (.of k)) := ⟨fSpec⟩
  have : LocallyOfFiniteType (Spec (.of B) ↘ Spec (.of k)) := hft
  let eRing : B ≃+* Γ(Spec (.of B), ⊤) := (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv
  have he_smul : ∀ (c : k) (p : B), eRing (c • p) = c • eRing p := fun c p ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]; congr 1
    have hc : algebraMap k Γ(Spec (.of B), ⊤) c =
        fSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c) :=
      algebraMap_globalSections_apply k (Spec (.of B)) c
    have hnat : fSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c) =
        (Scheme.ΓSpecIso (.of B)).inv (algebraMap k B c) :=
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k B))) c).symm
    rw [hc, hnat]; rfl
  let eLin : B ≃ₗ[k] Γ(Spec (.of B), ⊤) := { eRing with map_smul' := he_smul }
  let cLie : TauCeti.derivationLieAlgebra k B ≃ₗ⁅k⁆
      TauCeti.derivationLieAlgebra k Γ(Spec (.of B), ⊤) :=
    TauCeti.derivationLieAlgebraCongr eLin eRing.map_mul
  let L : LieSubalgebra k (TauCeti.derivationLieAlgebra k Γ(Spec (.of B), ⊤)) :=
    L₀.map cLie.toLieHom
  let eL : L₀ ≃ₗ⁅k⁆ L := LieSubalgebra.equivMapOfInjective (f := cLie.toLieHom) L₀ cLie.injective
  have : LieAlgebra.IsSolvable L := eL.surjective.lieAlgebra_isSolvable
  have hΓ_inf : ¬ FiniteDimensional k Γ(Spec (.of B), ⊤) := fun _ ↦
    hB_inf (FiniteDimensional.of_injective eLin.toLinearMap eLin.injective)
  have hL_not_ab : ¬ IsLieAbelian L := fun hab ↦
    hL₀_not_ab ((lie_abelian_iff_equiv_lie_abelian eL).mpr hab)
  have hL_lf : IsLocallyFiniteDerSet
      (L : Set (TauCeti.derivationLieAlgebra k Γ(Spec (.of B), ⊤))) := by
    rw [isLocallyFiniteDerSet_def]
    have himg : Subtype.val '' (L : Set (TauCeti.derivationLieAlgebra k Γ(Spec (.of B), ⊤))) =
        eLin.conj '' (Subtype.val '' (L₀ : Set (TauCeti.derivationLieAlgebra k B))) := by
      ext G; simp only [L, SetLike.mem_coe, LieSubalgebra.mem_map, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨D, hDL₀, rfl⟩, rfl⟩
        exact ⟨(D : Module.End k B), ⟨D, hDL₀, rfl⟩, LinearMap.ext fun x ↦
          (TauCeti.derivationLieAlgebraCongr_apply eLin eRing.map_mul D x).symm⟩
      · rintro ⟨_, ⟨D, hDL₀, rfl⟩, rfl⟩
        exact ⟨cLie D, ⟨D, hDL₀, rfl⟩, LinearMap.ext fun x ↦
          TauCeti.derivationLieAlgebraCongr_apply eLin eRing.map_mul D x⟩
    rwa [himg, eLin.isLocallyFiniteSet_conj_iff, ← isLocallyFiniteDerSet_def]
  have hL_lfd := hL_lf.isWeaklyLocallyFiniteDerSet.subset_lfd
  obtain ⟨hwlf, Lseq, hmono, hseq_lf, hsup, -⟩ :=
    corollary_quasiAffine_solvable k (Spec (.of B)) L hL_lfd
  exact ⟨Spec (.of B), ov, inferInstance, hft, L, inferInstance, hΓ_inf, hL_not_ab, hL_lfd, hwlf,
    Lseq, hmono, hseq_lf, hsup⟩

/-- **Intended-domain geometric non-vacuity benchmark on $\mathbb{A}^2_{\mathbb{Q}}$**: on the
quasi-affine scheme $X = \mathrm{Spec}(\mathbb{Q}[X_0, X_1])$ locally of finite type over
$\mathrm{Spec}(\mathbb{Q})$, there exists a non-abelian solvable Lie subalgebra
$L_{\Gamma} \le \mathrm{Der}_{\mathbb{Q}}(\Gamma(X, \top))$ consisting of locally finite derivations
that jointly satisfies all hypotheses of `corollary_quasiAffine_solvable` and admits a countable
increasing filtration by locally finite Lie subalgebras. -/
theorem nonvacuous_affinePlane_quasiAffine_benchmark :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))) (_ : X.IsQuasiAffine)
      (_ : LocallyOfFiniteType (X ↘ Spec (.of ℚ)))
      (L : LieSubalgebra ℚ (TauCeti.derivationLieAlgebra ℚ Γ(X, ⊤))) (_ : LieAlgebra.IsSolvable L),
      ¬ FiniteDimensional ℚ Γ(X, ⊤) ∧ ¬ IsLieAbelian L ∧
      (L : Set (TauCeti.derivationLieAlgebra ℚ Γ(X, ⊤))) ⊆ lfd ℚ Γ(X, ⊤) ∧
      IsWeaklyLocallyFiniteDerSet (L : Set (TauCeti.derivationLieAlgebra ℚ Γ(X, ⊤))) ∧
      ∃ Lseq : ℕ → LieSubalgebra ℚ (TauCeti.derivationLieAlgebra ℚ Γ(X, ⊤)),
        Monotone Lseq ∧
          (∀ n, IsLocallyFiniteDerSet (Lseq n : Set (TauCeti.derivationLieAlgebra ℚ Γ(X, ⊤)))) ∧
          (⨆ n, Lseq n) = L :=
  have hB := nonvacuous_bivariate_solvable_benchmark
  exists_spec_solvable_witness_of_finiteType hB.1 bivariateSolvableLieSubalgebra hB.2.2.1
    isLocallyFiniteDerSet_bivariateSolvableLieSubalgebra

/-- **Sharpness benchmark at $m = 2$ on $\mathbb{Q}[X_n : n \in \mathbb{N}]$**: without
`IsDerivationFinite`, there exists a 2-generated Lie subalgebra
$\mathcal{L}_2 \le \mathrm{Der}_{\mathbb{Q}}(\mathbb{Q}[X_n : n \in \mathbb{N}])$ consisting of
locally nilpotent (hence locally finite) derivations that fails to be weakly locally finite (and in
particular fails to be locally finite). -/
theorem nonvacuous_counterexample_two_benchmark :
    ¬ IsDerivationFinite ℚ (MvPolynomial ℕ ℚ) ∧
      ∃ L₂ : LieSubalgebra ℚ (TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ)),
        (∃ D₁ D₂ : TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ),
          LieSubalgebra.lieSpan ℚ (TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ))
            {D₁, D₂} = L₂) ∧
        (L₂ : Set (TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ))) ⊆ lnd ℚ (MvPolynomial ℕ ℚ) ∧
        (L₂ : Set (TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ))) ⊆ lfd ℚ (MvPolynomial ℕ ℚ) ∧
        ¬ IsWeaklyLocallyFiniteDerSet
          (L₂ : Set (TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ))) ∧
        ¬ IsLocallyFiniteDerSet (L₂ : Set (TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ))) := by
  refine ⟨not_isDerivationFinite_mvPolynomial_nat ℚ, ?_⟩
  obtain ⟨L₂, ⟨G, hG⟩, hlnd, hlnd_lfd, hnwlf, -⟩ :=
    exists_counterexample_lieSubalgebra ℚ (m := 2) (by decide)
  have hrange : Set.range G = {G 0, G 1} := by
    ext D; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  exact ⟨L₂, ⟨G 0, G 1, hrange ▸ hG⟩, hlnd, hlnd.trans hlnd_lfd, hnwlf,
    fun hlf ↦ hnwlf hlf.isWeaklyLocallyFiniteDerSet⟩

end NonVacuityBenchmarks

end LocallyFiniteDerivation
