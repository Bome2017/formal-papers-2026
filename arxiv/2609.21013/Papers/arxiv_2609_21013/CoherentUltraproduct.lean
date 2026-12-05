module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, Thieu N. Vo,
   and Tan M. Nguyen, "A one-dimensional coherent domain with non-Prüfer integral
   closure", arXiv:2609.21013 (v1), https://arxiv.org/abs/2609.21013v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import TauCeti.RingTheory.Coherent.Basic

/-!
# Domain Ultraproducts, Uniform Relation Bounds, and Divisible-Ideal Quotient Coherence

This module establishes the ring-theoretic ultraproduct and coherence lifting principles
underlying the construction of a one-dimensional coherent local domain with non-Prüfer integral
closure (all declarations live inside `Papers.arxiv_2609_21013`):

1. **Ultraproducts of integral domains (`Filter.Product`)**:
   nontriviality of reduced filter products along proper filters (`product_nontrivial`, scoped
   `instProductNontrivial`), zero-vanishing quotient coercion characterizations
   (`product_coe_eq_zero`, `product_coe_ne_zero`), absence of zero divisors along ultrafilters
   (`product_noZeroDivisors`, scoped `instProductNoZeroDivisors`), and preservation of `IsDomain`
   under ultraproducts (`product_isDomain`, scoped `instProductIsDomain`).
2. **Coherence of filter products under uniform relation generator bounds (`Filter.Product`)**:
   if for every finite row length `r : ℕ` there exists a uniform bound `m : ℕ` such that
   `l`-eventually the kernel of every linear form `(Fin r → R i) →ₗ[R i] R i` is spanned by `m`
   vectors, then `l.Product R` is coherent (`isCoherentRing_product_of_uniform_ker_fg`), with
   the `m = r` specialization (`isCoherentRing_product_of_forall_ker_span_fin`) and the
   field-fiber corollary (`isCoherentRing_product_of_field`).
3. **Coherence of quotients and prime localizations modulo divisible ideals**:
   elementwise characterization of `Ideal.span {a} * P = P`
   (`span_singleton_mul_eq_self_iff`), lifting of finite relations from `A ⧸ P` to `A` when
   every `a ∉ P` satisfies `a P = P` (`isCoherentRing_quotient_of_forall_notMem_exists_mul_eq`,
   `isCoherentRing_quotient_of_forall_notMem_span_singleton_mul_eq`), and coherence of the prime
   localization `(A ⧸ P)_{Q / P}`
   (`isCoherentRing_localization_atPrime_quotient_of_forall_notMem_span_singleton_mul_eq`),
   together with concrete intended-domain non-vacuity checks.

## Main declarations
All inside `namespace Papers.arxiv_2609_21013`:
- `instProductNontrivial`, `product_nontrivial`, `product_coe_eq_zero`, `product_coe_ne_zero`,
  `instProductNoZeroDivisors`, `product_noZeroDivisors`, `instProductIsDomain`,
  `product_isDomain`
- `isCoherentRing_product_of_uniform_ker_fg`,
  `isCoherentRing_product_of_forall_ker_span_fin`,
  `isCoherentRing_product_of_field`,
  `isDomain_and_isCoherentRing_hyperfilter_rat`
- `span_singleton_mul_eq_self_iff`
- `isCoherentRing_quotient_of_forall_notMem_exists_mul_eq`,
  `isCoherentRing_quotient_of_forall_notMem_span_singleton_mul_eq`,
  `isCoherentRing_localization_atPrime_quotient_of_forall_notMem_span_singleton_mul_eq`,
  `isCoherentRing_and_isDomain_localization_atPrime_span_X_rat`

## Source correspondence
- `core.tex`, `\label{sec:construction}` (line 11):
  `instProductNontrivial`, `product_nontrivial`, `instProductNoZeroDivisors`,
  `product_noZeroDivisors`, `instProductIsDomain`, `product_isDomain`.
- `core.tex`, `\label{lem:uniform}`
  (second assertion, lines 85–93):
  `isCoherentRing_product_of_uniform_ker_fg`,
  `isCoherentRing_product_of_forall_ker_span_fin`.
- `core.tex`, `\label{prop:ring}` and `\eqref{eq:divisible}`
  (coherence lifting step, lines 113–136):
  `span_singleton_mul_eq_self_iff`,
  `isCoherentRing_quotient_of_forall_notMem_exists_mul_eq`,
  `isCoherentRing_quotient_of_forall_notMem_span_singleton_mul_eq`,
  `isCoherentRing_localization_atPrime_quotient_of_forall_notMem_span_singleton_mul_eq`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_21013

open Filter Polynomial

private lemma linearMap_pi_apply_eq_sum {S : Type*} [Semiring S] {r : ℕ}
    (F : (Fin r → S) →ₗ[S] S) (B : Fin r → S) :
    F B = ∑ k : Fin r, B k * F (Pi.single k 1) := by
  classical
  have hB : B = ∑ k : Fin r, B k • Pi.single k (1 : S) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hB]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]

/-! ### Ultraproducts of Integral Domains -/

section Domain

variable {α : Type*} {R : α → Type*}

/-- Along any proper filter `l` (`[l.NeBot]`), a filter reduced product of nontrivial types is
nontrivial. -/
theorem product_nontrivial {l : Filter α} [l.NeBot] [∀ i, Nontrivial (R i)] :
    Nontrivial (l.Product R) := by
  classical
  choose a b hab using fun i : α ↦ exists_pair_ne (R i)
  refine ⟨(a : l.Product R), (b : l.Product R), fun h ↦ ?_⟩
  exact Filter.NeBot.ne inferInstance <|
    eventually_false_iff_eq_bot.mp <| (Product.coe_eq.mp h).mono fun i hi ↦ hab i hi

/-- Scoped `Nontrivial` instance for a reduced filter product of nontrivial types along a proper
filter `l`. -/
scoped instance instProductNontrivial {l : Filter α} [l.NeBot] [∀ i, Nontrivial (R i)] :
    Nontrivial (l.Product R) :=
  product_nontrivial

/-- A coerced section `(f : l.Product R)` equals `0` if and only if `f i = 0` holds
`l`-eventually. -/
theorem product_coe_eq_zero {l : Filter α} [∀ i, Zero (R i)] {f : (i : α) → R i} :
    (f : l.Product R) = 0 ↔ ∀ᶠ i in l, f i = 0 := by
  rw [← Product.coe_zero, Product.coe_eq]
  rfl

/-- Along an ultrafilter `φ`, a coerced section `(f : (φ : Filter α).Product R)` is nonzero if and
only if `f i ≠ 0` holds `φ`-eventually. -/
theorem product_coe_ne_zero {φ : Ultrafilter α} [∀ i, Zero (R i)] {f : (i : α) → R i} :
    (f : (φ : Filter α).Product R) ≠ 0 ↔ ∀ᶠ i in (φ : Filter α), f i ≠ 0 := by
  rw [ne_eq, product_coe_eq_zero, ← Ultrafilter.eventually_not]

/-- An ultraproduct `(φ : Filter α).Product R` of types without zero divisors has no zero
divisors. -/
theorem product_noZeroDivisors {φ : Ultrafilter α} [∀ i, Mul (R i)] [∀ i, Zero (R i)]
    [∀ i, NoZeroDivisors (R i)] : NoZeroDivisors ((φ : Filter α).Product R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} :=
    Product.inductionOn₂ x y fun f g hfg ↦ by
      rw [← Product.coe_mul, product_coe_eq_zero] at hfg
      simp only [product_coe_eq_zero]
      exact Ultrafilter.eventually_or.mp <| hfg.mono fun _ ↦ eq_zero_or_eq_zero_of_mul_eq_zero

/-- Scoped `NoZeroDivisors` instance for an ultraproduct `(φ : Filter α).Product R` of types
without zero divisors. -/
scoped instance instProductNoZeroDivisors {φ : Ultrafilter α} [∀ i, Mul (R i)]
    [∀ i, Zero (R i)] [∀ i, NoZeroDivisors (R i)] :
    NoZeroDivisors ((φ : Filter α).Product R) :=
  product_noZeroDivisors

/-- An ultraproduct `(φ : Filter α).Product R` of commutative integral domains along an
ultrafilter `φ` is an integral domain. -/
theorem product_isDomain {φ : Ultrafilter α} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] :
    IsDomain ((φ : Filter α).Product R) := by
  have : Nontrivial ((φ : Filter α).Product R) := product_nontrivial
  have : NoZeroDivisors ((φ : Filter α).Product R) := product_noZeroDivisors
  exact NoZeroDivisors.to_isDomain _

/-- Scoped `IsDomain` instance for an ultraproduct `(φ : Filter α).Product R` of commutative
integral domains along an ultrafilter `φ`. -/
scoped instance instProductIsDomain {φ : Ultrafilter α} [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] : IsDomain ((φ : Filter α).Product R) :=
  product_isDomain

end Domain

/-! ### Coherence of Filter Products under Uniform Relation Generator Bounds -/

section Coherent

/-- If for each finite row length `r : ℕ` there exists `m : ℕ` such that `l`-eventually every
`(R i)`-linear form `(Fin r → R i) →ₗ[R i] R i` has kernel spanned by `m` vectors, then the filter
product `l.Product R` is a coherent ring. -/
theorem isCoherentRing_product_of_uniform_ker_fg {α : Type*} (l : Filter α) (R : α → Type*)
    [∀ i, CommRing (R i)]
    (h : ∀ r : ℕ, ∃ m : ℕ, ∀ᶠ i in l, ∀ f : (Fin r → R i) →ₗ[R i] R i,
      ∃ g : Fin m → (Fin r → R i), Submodule.span (R i) (Set.range g) = LinearMap.ker f) :
    TauCeti.IsCoherentRing (l.Product R) := by
  classical
  rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun r F ↦ ?_⟩
  have hrep : ∀ k : Fin r, ∃ a : (i : α) → R i, (a : l.Product R) = F (Pi.single k 1) :=
    fun k ↦ Product.inductionOn (F (Pi.single k 1)) fun a ↦ ⟨a, rfl⟩
  choose a ha using hrep
  let f (i : α) : (Fin r → R i) →ₗ[R i] R i :=
    { toFun := fun x ↦ ∑ k : Fin r, x k * a k i
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have hF_coe : ∀ b : Fin r → (i : α) → R i,
      F (fun k ↦ (b k : l.Product R)) =
        ((fun i ↦ f i (fun k ↦ b k i) : (i : α) → R i) : l.Product R) := by
    intro b
    rw [linearMap_pi_apply_eq_sum]
    have hterm : ∀ k : Fin r,
        (b k : l.Product R) * F (Pi.single k 1) =
          ((fun i ↦ b k i * a k i : (i : α) → R i) : l.Product R) := by
      intro k
      rw [← ha k, ← Product.coe_mul]
      rfl
    simp_rw [hterm, ← Product.coe_sum]
    congr 1
    ext i
    simp [f, Finset.sum_apply]
  obtain ⟨m, hm⟩ := h r
  have hm' : ∀ᶠ i in l, ∃ g : Fin m → (Fin r → R i),
      Submodule.span (R i) (Set.range g) = LinearMap.ker (f i) :=
    hm.mono fun i hi ↦ hi (f i)
  let g (i : α) : Fin m → Fin r → R i :=
    if hi : ∃ g' : Fin m → (Fin r → R i),
        Submodule.span (R i) (Set.range g') = LinearMap.ker (f i) then
      hi.choose
    else
      0
  let G (j : Fin m) (k : Fin r) : l.Product R := ((fun i ↦ g i j k) : l.Product R)
  refine ⟨Finset.univ.image G, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro j
    rw [SetLike.mem_coe, LinearMap.mem_ker, hF_coe (fun k i ↦ g i j k), product_coe_eq_zero]
    filter_upwards [hm'] with i hi
    have hspan : Submodule.span (R i) (Set.range (g i)) = LinearMap.ker (f i) := by
      simp only [g, dite_eq_left hi]
      exact hi.choose_spec
    exact LinearMap.mem_ker.mp (hspan ▸ Submodule.subset_span ⟨j, rfl⟩)
  · intro B hB
    have hBrep : ∀ k : Fin r, ∃ b : (i : α) → R i, (b : l.Product R) = B k :=
      fun k ↦ Product.inductionOn (B k) fun b ↦ ⟨b, rfl⟩
    choose b hb using hBrep
    have hBeq : B = fun k ↦ (b k : l.Product R) := funext fun k ↦ (hb k).symm
    have hB0 : ∀ᶠ i in l, f i (fun k ↦ b k i) = 0 := by
      have hFB : F (fun k ↦ (b k : l.Product R)) = 0 := hBeq ▸ LinearMap.mem_ker.mp hB
      rwa [hF_coe b, product_coe_eq_zero] at hFB
    have hmem : ∀ᶠ i in l, ∃ c : Fin m → R i, ∑ j : Fin m, c j • g i j = fun k ↦ b k i := by
      filter_upwards [hm', hB0] with i hi hi0
      have hspan : Submodule.span (R i) (Set.range (g i)) = LinearMap.ker (f i) := by
        simp only [g, dite_eq_left hi]
        exact hi.choose_spec
      exact (Submodule.mem_span_range_iff_exists_fun (R i)).mp
        (hspan.symm ▸ LinearMap.mem_ker.mpr hi0)
    let c (i : α) : Fin m → R i :=
      if hc : ∃ c' : Fin m → R i, ∑ j : Fin m, c' j • g i j = (fun k ↦ b k i) then
        hc.choose
      else
        0
    let C (j : Fin m) : l.Product R := ((fun i ↦ c i j) : l.Product R)
    refine (Submodule.mem_span_range_iff_exists_fun (l.Product R)).mpr ⟨C, ?_⟩
    rw [hBeq]
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin m,
        C j * G j k = ((fun i ↦ c i j * g i j k : (i : α) → R i) : l.Product R) := by
      intro j
      rw [← Product.coe_mul]
      rfl
    simp_rw [hterm, ← Product.coe_sum]
    have hsum_eq : (∑ j : Fin m, fun i ↦ c i j * g i j k : (i : α) → R i) =
        fun i ↦ ∑ j : Fin m, c i j * g i j k := by
      ext i
      simp [Finset.sum_apply]
    rw [hsum_eq, Product.coe_eq]
    filter_upwards [hmem] with i hi
    have hci : ∑ j : Fin m, c i j • g i j = fun k' ↦ b k' i := by
      simp only [c, dite_eq_left hi]
      exact hi.choose_spec
    simpa [Finset.sum_apply, smul_eq_mul] using congrFun hci k

/-- If in every coordinate ring `R i` and for every finite row length `r : ℕ`, the kernel of any
`(R i)`-linear form `(Fin r → R i) →ₗ[R i] R i` is spanned by `r` vectors, then the filter product
`l.Product R` is a coherent ring. -/
theorem isCoherentRing_product_of_forall_ker_span_fin {α : Type*} (l : Filter α) (R : α → Type*)
    [∀ i, CommRing (R i)]
    (h : ∀ (i : α) (r : ℕ) (f : (Fin r → R i) →ₗ[R i] R i),
      ∃ g : Fin r → (Fin r → R i), Submodule.span (R i) (Set.range g) = LinearMap.ker f) :
    TauCeti.IsCoherentRing (l.Product R) :=
  isCoherentRing_product_of_uniform_ker_fg l R fun r ↦ ⟨r, Eventually.of_forall fun i f ↦ h i r f⟩

/-- Any filter product `l.Product K` of fields `K : α → Type*` along an arbitrary filter `l` is a
coherent ring. -/
theorem isCoherentRing_product_of_field {α : Type*} (l : Filter α) (K : α → Type*)
    [∀ i, Field (K i)] :
    TauCeti.IsCoherentRing (l.Product K) := by
  refine isCoherentRing_product_of_forall_ker_span_fin l K fun i r f ↦ ?_
  classical
  set W : Submodule (K i) (Fin r → K i) := LinearMap.ker f
  have hdim : Module.finrank (K i) W ≤ r :=
    (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun (K i))
  let b : Module.Basis (Fin (Module.finrank (K i) W)) (K i) W := Module.finBasis (K i) W
  let g : Fin r → (Fin r → K i) :=
    fun j ↦ if hj : (j : ℕ) < Module.finrank (K i) W then (b ⟨j, hj⟩ : Fin r → K i) else 0
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro j
    by_cases hj : (j : ℕ) < Module.finrank (K i) W
    · simp only [g, dite_eq_left hj, SetLike.mem_coe, SetLike.coe_mem]
    · simp only [g, dite_eq_right hj, SetLike.mem_coe, zero_mem]
  · intro x hx
    have hxb : (⟨x, hx⟩ : W) ∈ Submodule.span (K i) (Set.range b) := by
      rw [b.span_eq]
      trivial
    have hxmap : x ∈ (Submodule.span (K i) (Set.range b)).map W.subtype :=
      Submodule.mem_map_of_mem hxb
    rw [Submodule.map_span, ← Set.range_comp] at hxmap
    refine Submodule.span_mono ?_ hxmap
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨k.1, k.2.trans_le hdim⟩, ?_⟩
    simp [g, k.2]

/-- Intended-domain non-vacuity witness: the nonprincipal rational ultrapower
`(Filter.hyperfilter ℕ : Filter ℕ).Product (fun _ : ℕ ↦ ℚ)` is both an integral domain and a
coherent ring. -/
theorem isDomain_and_isCoherentRing_hyperfilter_rat :
    IsDomain ((Filter.hyperfilter ℕ : Filter ℕ).Product fun _ : ℕ ↦ ℚ) ∧
      TauCeti.IsCoherentRing ((Filter.hyperfilter ℕ : Filter ℕ).Product fun _ : ℕ ↦ ℚ) :=
  ⟨product_isDomain,
    isCoherentRing_product_of_field (Filter.hyperfilter ℕ : Filter ℕ) (fun _ : ℕ ↦ ℚ)⟩

end Coherent

/-! ### Divisible-Ideal Quotient Coherence and Prime Localization -/

/-- For an ideal `P` of a commutative ring `A` and `a : A`, the principal-ideal product identity
`Ideal.span {a} * P = P` holds if and only if every `p ∈ P` is of the form `a * c` for some
`c ∈ P`. -/
theorem span_singleton_mul_eq_self_iff {A : Type*} [CommRing A] (P : Ideal A) (a : A) :
    Ideal.span {a} * P = P ↔ ∀ p ∈ P, ∃ c ∈ P, a * c = p := by
  rw [← Ideal.le_span_singleton_mul_iff]
  exact ⟨fun h ↦ h.symm.le, le_antisymm Ideal.mul_le_right⟩

section DivisibleQuotient

variable {A : Type*} [CommRing A] [TauCeti.IsCoherentRing A] {P Q : Ideal A}

/-- If `A` is a coherent commutative ring and `P` is an ideal of `A` such that for every `a ∉ P`
and `p ∈ P` there exists `c ∈ P` with `a * c = p`, then the quotient ring `A ⧸ P` is coherent. -/
theorem isCoherentRing_quotient_of_forall_notMem_exists_mul_eq
    (hdiv : ∀ a ∉ P, ∀ p ∈ P, ∃ c ∈ P, a * c = p) :
    TauCeti.IsCoherentRing (A ⧸ P) := by
  classical
  rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun r F ↦ ?_⟩
  by_cases hF0 : F = 0
  · rw [hF0, LinearMap.ker_zero]
    exact Module.Finite.fg_top
  · have hex : ∃ j : Fin r, F (Pi.single j 1) ≠ 0 := by
      by_contra! hall
      exact hF0 <| LinearMap.ext fun B ↦ by
        rw [linearMap_pi_apply_eq_sum]
        simp [hall]
    obtain ⟨j, hj⟩ := hex
    choose a ha using fun k : Fin r ↦ Ideal.Quotient.mk_surjective (F (Pi.single k 1))
    have haj : a j ∉ P := by
      intro hm
      exact hj ((ha j).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
    let f : (Fin r → A) →ₗ[A] A :=
      { toFun := fun b ↦ ∑ k : Fin r, b k * a k
        map_add' := fun u v ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
    have : RingHomSurjective (Ideal.Quotient.mk P) := ⟨Ideal.Quotient.mk_surjective⟩
    let π : (Fin r → A) →ₛₗ[Ideal.Quotient.mk P] (Fin r → A ⧸ P) :=
      { toFun := fun b k ↦ Ideal.Quotient.mk P (b k)
        map_add' := fun u v ↦ funext fun k ↦ map_add _ (u k) (v k)
        map_smul' := fun c u ↦ funext fun k ↦ map_mul _ c (u k) }
    have hF_π : ∀ b : Fin r → A, F (π b) = Ideal.Quotient.mk P (f b) := by
      intro b
      rw [linearMap_pi_apply_eq_sum]
      simp only [π, f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, ha]
    have hkerA : (LinearMap.ker f).FG :=
      (Module.isCoherent_iff_forall_fg_ker.mp (TauCeti.isCoherentRing_iff.mp ‹_›)).2 r f
    have hmap_eq : (LinearMap.ker f).map π = LinearMap.ker F := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨b, hb, rfl⟩
        rw [LinearMap.mem_ker, hF_π b, LinearMap.mem_ker.mp hb, map_zero]
      · intro B hB
        choose b hb using fun k : Fin r ↦ Ideal.Quotient.mk_surjective (B k)
        have hπb : π b = B := funext hb
        have hfb_mem : f b ∈ P := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, ← hF_π b, hπb]
          exact LinearMap.mem_ker.mp hB
        obtain ⟨c, hcP, hac⟩ := hdiv (a j) haj (f b) hfb_mem
        refine ⟨b - Pi.single j c, ?_, ?_⟩
        · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
          have hsingle : f (Pi.single j c) = f b := by
            simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            exact (mul_comm c (a j)).trans hac
          rw [hsingle, sub_self]
        · rw [map_sub, hπb]
          have hπc : π (Pi.single j c) = 0 := by
            ext k
            simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Pi.zero_apply]
            split_ifs
            · exact Ideal.Quotient.eq_zero_iff_mem.mpr hcP
            · exact map_zero _
          rw [hπc, sub_zero]
    exact hmap_eq ▸ hkerA.map π

/-- If `A` is a coherent commutative ring and `P` is an ideal of `A` satisfying
`Ideal.span {a} * P = P` for every `a ∉ P`, then the quotient ring `A ⧸ P` is coherent. -/
theorem isCoherentRing_quotient_of_forall_notMem_span_singleton_mul_eq
    (hdiv : ∀ a ∉ P, Ideal.span {a} * P = P) :
    TauCeti.IsCoherentRing (A ⧸ P) :=
  isCoherentRing_quotient_of_forall_notMem_exists_mul_eq fun a ha ↦
    (span_singleton_mul_eq_self_iff P a).mp (hdiv a ha)

/-- If `A` is a coherent commutative ring, `P` is an ideal of `A` satisfying
`Ideal.span {a} * P = P` for every `a ∉ P`, and `Q` is an ideal of `A` whose image
`Q.map (Ideal.Quotient.mk P)` in `A ⧸ P` is prime, then the localized quotient ring
`Localization.AtPrime (Q.map (Ideal.Quotient.mk P))` is coherent. -/
theorem isCoherentRing_localization_atPrime_quotient_of_forall_notMem_span_singleton_mul_eq
    [(Q.map (Ideal.Quotient.mk P)).IsPrime] (hdiv : ∀ a ∉ P, Ideal.span {a} * P = P) :
    TauCeti.IsCoherentRing (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))) := by
  have : TauCeti.IsCoherentRing (A ⧸ P) :=
    isCoherentRing_quotient_of_forall_notMem_span_singleton_mul_eq hdiv
  exact TauCeti.IsCoherentRing.localization (Q.map (Ideal.Quotient.mk P)).primeCompl

end DivisibleQuotient

/-- Intended-domain non-vacuity check on `ℚ[X]` with `P = ⊥` and `Q = Ideal.span {X}`:
`P` satisfies `Ideal.span {a} * P = P` for all `a ∉ P`, `Q.map (Ideal.Quotient.mk P)` is prime,
and the localized quotient `Localization.AtPrime (Q.map (Ideal.Quotient.mk P))` is both a
coherent ring and an integral domain. -/
theorem isCoherentRing_and_isDomain_localization_atPrime_span_X_rat :
    ∃ (P Q : Ideal ℚ[X]) (_ : (Q.map (Ideal.Quotient.mk P)).IsPrime),
      P < Q ∧ Q < ⊤ ∧
      (∀ a ∉ P, Ideal.span {a} * P = P) ∧
      TauCeti.IsCoherentRing (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))) ∧
      IsDomain (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))) := by
  let P : Ideal ℚ[X] := ⊥
  let Q : Ideal ℚ[X] := Ideal.span {Polynomial.X}
  have hQprime : Q.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hQPprime : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime bot_le
  have hdiv : ∀ a ∉ P, Ideal.span {a} * P = P := fun a _ ↦ Ideal.mul_bot (Ideal.span {a})
  have hPQ : P < Q := by
    refine lt_of_le_of_ne bot_le fun hEq ↦ (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0) ?_
    have hX : (Polynomial.X : ℚ[X]) ∈ Q := Ideal.subset_span (Set.mem_singleton Polynomial.X)
    rwa [← hEq, Ideal.mem_bot] at hX
  exact ⟨P, Q, hQPprime, hPQ, lt_top_iff_ne_top.mpr hQprime.ne_top, hdiv,
    isCoherentRing_localization_atPrime_quotient_of_forall_notMem_span_singleton_mul_eq hdiv,
    IsLocalization.isDomain_of_local_atPrime hQPprime⟩

end Papers.arxiv_2609_21013

end
