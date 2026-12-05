module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Goncharov, Dirk Hofmann, Pedro Nora,
   Lutz Schröder, Paul Wild, "The Only Distributive Law Over the Powerset Monad Is the One You
   Know", arXiv:2602.13144, https://arxiv.org/abs/2602.13144. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13144.BarrUniqueness
public import Papers.arxiv_2602_13144.PowersetExtensions

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Examples from Sections 2, 3, and 4 (with Counterexamples and Sharp Repairs)

This module verifies all concrete functor and monad examples from Sections 2, 3, and 4 of
Goncharov–Hofmann–Nora–Schröder–Wild (`arXiv:2602.13144`):

* **Example 2.1 (`p:28`)**: Accessibility of polynomial functors, `𝒫_ω`, `𝒫_n`, `𝒟` (`PMF`),
  and `M^{(-)}`.
* **Example 2.2 (`p:55`)**: Non-accessibility of `𝒫`, `𝒩`, `ℳ`, `ℱ`, and `𝒰`.
* **Example 2.3 (`p:56`)**: Unit and multiplication formulas for the monads `𝐍`, `𝐌`, `𝐅`, `𝐔`.
* **Example 2.4 (`p:30`)**: Weak pullback preservation for polynomial functors, `𝒫`, `𝒫_ω`,
  `ℱ`, `𝒰`, `𝒟`, and `ℕ^{(-)}`.
* **Example 2.5 (`p:31`)**: Failure of weak pullback preservation for `(-)^3_2`, `𝒫_n` for
  `3 ≤ n`, `ℳ`, `ℳ_ω`, `𝒩`, `𝒩_ω`, and `ℤ^{(-)}`, together with the counterexample
  `restrictedPowerset_two_preservesWeakPullbacks` showing that `𝒫_2` preserves weak pullbacks
  (and admits a unique extension).
* **Example 2.6**: Explicit Barr extensions of `(-)^2`, `𝒫` (Egli–Milner), and `𝒟` (couplings).
* **Example 3.7 (`p:32`)**: Elementwise boundedness of constant functors, `(-)^S` (with the
  counterexample `expFunctor_not_elementwiseKBounded_option_of_infinite` for `(S + 1)`-boundedness
  when `S` is infinite and the sharp repairs for finite `S` and general `S`), `(-) + S`,
  `A × (-)`, and `𝒰`.
* **Example 3.9**: Non-elementwise-boundedness of `𝒫`, `ℳ`, `𝒩`, and `ℱ`.
* **Section 3–4 consequences**: Uniqueness / non-existence corollaries and distinctness of
  `filterBoxExtension` from the Barr extension of `ℱ`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits ConcreteCategory
open scoped SetRel ENNReal

namespace Papers.arxiv_2602_13144

/-! ### Example 2.1 (`p:28`): Accessible Functors -/

/-- Example 2.1(1): Every polynomial functor is accessible. -/
theorem polynomialFunctor_isAccessible (I : Type u) (A B : I → Type u) :
    Functor.IsAccessible.{u} (polynomialFunctor I A B) := by
  let μ : Cardinal.{u} := Cardinal.aleph0 ⊔ ⨆ i : I, Cardinal.mk (B i)
  let κ : Cardinal.{u} := Order.succ μ
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_sup_left
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ hμ_inf⟩
  have hacc : (polynomialFunctor I A B).IsCardinalAccessible κ := by
    rw [isCardinalAccessible_iff_memFunctorImage]
    intro X ⟨i, a, g⟩
    let S : Set X := Set.range g
    have hS_lt : HasCardinalLT S κ := by
      rw [hasCardinalLT_iff_cardinal_mk_lt]
      calc
        Cardinal.mk S ≤ Cardinal.mk (B i) := Cardinal.mk_range_le
        _ ≤ ⨆ j : I, Cardinal.mk (B j) := le_ciSup Cardinal.bddAbove_of_small i
        _ ≤ μ := le_sup_right
        _ < κ := Order.lt_succ μ
    refine ⟨S, hS_lt, ⟨i, a, fun b ↦ ⟨g b, ⟨b, rfl⟩⟩⟩, rfl⟩
  exact Functor.isAccessible_of_isCardinalAccessible _ κ

/-- Example 2.1(2a): The finite powerset functor `𝒫_ω` is finitary (`ℵ₀`-accessible). -/
theorem finPowersetFunctor_isCardinalAccessible_aleph0 :
    @Functor.IsCardinalAccessible _ _ _ _ finPowersetFunctor.{u} Cardinal.aleph0.{u}
      Cardinal.fact_isRegular_aleph0 := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  rw [isCardinalAccessible_iff_memFunctorImage]
  intro X (s : Finset X)
  let A : Set X := (s : Set X)
  have hA_fin : Finite A := s.finite_toSet.to_subtype
  have hA_lt : HasCardinalLT A Cardinal.aleph0.{u} :=
    hasCardinalLT_of_finite A Cardinal.aleph0.{u} le_rfl
  refine ⟨A, hA_lt, s.attach, ?_⟩
  apply Finset.ext
  intro x
  change x ∈ finsetImage Subtype.val s.attach ↔ x ∈ s
  simp only [mem_finsetImage, Finset.mem_attach, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Example 2.1(2a): `𝒫_ω` is accessible. -/
instance finPowersetFunctor_isAccessible :
    Functor.IsAccessible.{u} finPowersetFunctor.{u} := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have := finPowersetFunctor_isCardinalAccessible_aleph0.{u}
  exact Functor.isAccessible_of_isCardinalAccessible finPowersetFunctor.{u} Cardinal.aleph0.{u}

/-- Example 2.1(2b): Every restricted powerset functor `𝒫_n` is finitary (`ℵ₀`-accessible). -/
theorem restrictedPowersetFunctor_isCardinalAccessible_aleph0 (n : ℕ) :
    @Functor.IsCardinalAccessible _ _ _ _ (restrictedPowersetFunctor.{u} n) Cardinal.aleph0.{u}
      Cardinal.fact_isRegular_aleph0 := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  rw [isCardinalAccessible_iff_memFunctorImage]
  intro X (⟨s, hs⟩ : { s : Finset X // s.card ≤ n })
  let A : Set X := (s : Set X)
  have hA_fin : Finite A := s.finite_toSet.to_subtype
  have hA_lt : HasCardinalLT A Cardinal.aleph0.{u} :=
    hasCardinalLT_of_finite A Cardinal.aleph0.{u} le_rfl
  refine ⟨A, hA_lt, ⟨s.attach, by rw [Finset.card_attach]; exact hs⟩, ?_⟩
  apply Subtype.ext
  apply Finset.ext
  intro x
  change x ∈ finsetImage Subtype.val s.attach ↔ x ∈ s
  simp only [mem_finsetImage, Finset.mem_attach, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Example 2.1(2b): Every `𝒫_n` is accessible. -/
instance restrictedPowersetFunctor_isAccessible (n : ℕ) :
    Functor.IsAccessible.{u} (restrictedPowersetFunctor.{u} n) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have := restrictedPowersetFunctor_isCardinalAccessible_aleph0.{u} n
  exact Functor.isAccessible_of_isCardinalAccessible (restrictedPowersetFunctor.{u} n)
    Cardinal.aleph0.{u}

/-- Example 2.1(3): The discrete distribution functor `𝒟` (`PMF`) is accessible (in fact
`ℵ₁`-accessible). -/
theorem distFunctor_isAccessible :
    Functor.IsAccessible.{u} distFunctor.{u} := by
  let κ : Cardinal.{u} := Order.succ Cardinal.aleph0.{u}
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ le_rfl⟩
  have hacc : distFunctor.{u}.IsCardinalAccessible κ := by
    rw [isCardinalAccessible_iff_memFunctorImage]
    intro X (μ : PMF X)
    let A : Set X := μ.support
    have hA_ctbl : A.Countable := μ.support_countable
    have hA_lt : HasCardinalLT A κ := by
      rw [hasCardinalLT_iff_cardinal_mk_lt]
      exact lt_of_le_of_lt (Cardinal.mk_le_aleph0_iff.mpr hA_ctbl.to_subtype) (Order.lt_succ _)
    have hsum : HasSum (fun a : A ↦ μ a.1) 1 := by
      have h1 : HasSum (fun x : X ↦ μ x) 1 := μ.hasSum_coe_one
      rw [← hasSum_subtype_iff_of_support_subset (s := A) (fun x hx ↦ hx)] at h1
      exact h1
    let ν : PMF A := ⟨fun a ↦ μ a.1, hsum⟩
    refine ⟨A, hA_lt, ν, ?_⟩
    change PMF.map Subtype.val ν = μ
    ext x
    rw [PMF.map_apply]
    by_cases hx : x ∈ A
    · rw [tsum_eq_single (⟨x, hx⟩ : A)]
      · simp only [↓reduceIte]; rfl
      · intro a ha
        have hne : x ≠ a.1 := fun h ↦ ha (Subtype.ext h.symm)
        simp [hne]
    · have h0 : μ x = 0 := by simpa [A, PMF.mem_support_iff] using hx
      rw [h0, tsum_eq_zero_iff]
      intro a
      have hne : x ≠ a.1 := fun h ↦ hx (h ▸ a.2)
      simp [hne]
  exact Functor.isAccessible_of_isCardinalAccessible distFunctor.{u} κ

/-! ### Example 2.2 (`p:55`): Non-Accessible Functors -/

/-- Helper: For any regular cardinal `κ : Cardinal.{u}`, there exists an ultrafilter `u` on
`κ.out` containing no subset of cardinality `< κ`. -/
private lemma exists_ultrafilter_notMem_of_hasCardinalLT (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    ∃ u : Ultrafilter κ.out, ∀ A : Set κ.out, HasCardinalLT A κ → A ∉ u := by
  have hκ_inf : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  let F : Filter κ.out :=
    { sets := {B : Set κ.out | HasCardinalLT (Bᶜ : Set κ.out) κ}
      univ_sets := by
        change HasCardinalLT ((Set.univ : Set κ.out)ᶜ : Set κ.out) κ
        rw [Set.compl_univ]
        exact hasCardinalLT_of_finite _ κ hκ_inf
      sets_of_superset := fun {s t} hs hst ↦ by
        change HasCardinalLT (sᶜ : Set κ.out) κ at hs
        change HasCardinalLT (tᶜ : Set κ.out) κ
        rw [hasCardinalLT_iff_cardinal_mk_lt] at hs ⊢
        exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (Set.compl_subset_compl.mpr hst)) hs
      inter_sets := fun {s t} hs ht ↦ by
        change HasCardinalLT (sᶜ : Set κ.out) κ at hs
        change HasCardinalLT (tᶜ : Set κ.out) κ at ht
        change HasCardinalLT ((s ∩ t)ᶜ : Set κ.out) κ
        rw [Set.compl_inter]
        exact hasCardinalLT_union hκ_inf hs ht }
  have hF_neBot : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set κ.out) ∈ F := hbot.symm ▸ trivial
    change HasCardinalLT ((∅ : Set κ.out)ᶜ : Set κ.out) κ at hempty
    rw [Set.compl_empty, hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_univ,
      Cardinal.mk_out] at hempty
    exact lt_irrefl κ hempty
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le F
  refine ⟨u, fun A hA hAu ↦ ?_⟩
  have hAc : Aᶜ ∈ F := by
    change HasCardinalLT ((Aᶜ)ᶜ : Set κ.out) κ
    simpa using hA
  have hAc_u : Aᶜ ∈ u := hu hAc
  exact Ultrafilter.compl_notMem_iff.mpr hAu hAc_u

/-- Example 2.2(1): The full powerset functor `𝒫` is not accessible. -/
theorem powersetFunctor_not_isAccessible : ¬ Functor.IsAccessible.{u} powersetFunctor.{u} := by
  intro hacc
  obtain ⟨κ, hreg, hcard⟩ := Functor.IsAccessible.exists_cardinal (F := powersetFunctor.{u})
  have := hreg
  have := hcard
  obtain ⟨A, hA, (B : Set A), hB⟩ :=
    (isCardinalAccessible_iff_memFunctorImage powersetFunctor.{u} κ).mp
      inferInstance κ.out (Set.univ : Set κ.out)
  have hAuniv : A = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    have hx : x ∈ (Set.univ : Set κ.out) := trivial
    rw [← hB] at hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
    exact hy
  rw [hasCardinalLT_iff_cardinal_mk_lt, hAuniv, Cardinal.mk_univ, Cardinal.mk_out] at hA
  exact lt_irrefl κ hA

/-- Example 2.2(2): The neighbourhood functor `𝒩` is not accessible. -/
theorem neighbFunctor_not_isAccessible : ¬ Functor.IsAccessible.{u} neighbFunctor.{u} := by
  intro hacc
  obtain ⟨κ, hreg, hcard⟩ := Functor.IsAccessible.exists_cardinal (F := neighbFunctor.{u})
  have := hreg
  have := hcard
  obtain ⟨u, hu⟩ := exists_ultrafilter_notMem_of_hasCardinalLT κ
  obtain ⟨A, hA, (V : Set (Set A)), hV⟩ :=
    (isCardinalAccessible_iff_memFunctorImage neighbFunctor.{u} κ).mp
      inferInstance κ.out u.sets
  have h1 : (Set.univ : Set κ.out) ∈ u.sets := Filter.univ_mem
  rw [← hV] at h1
  have h2 : A ∈ u.sets := by
    rw [← hV]
    change (Subtype.val : A → κ.out) ⁻¹' A ∈ V
    have hpre : (Subtype.val : A → κ.out) ⁻¹' A = (Subtype.val : A → κ.out) ⁻¹' Set.univ := by
      ext x; simp
    rw [hpre]
    exact h1
  exact hu A hA h2

/-- Example 2.2(3): The monotone neighbourhood functor `ℳ` is not accessible. -/
theorem monotoneNeighbFunctor_not_isAccessible :
    ¬ Functor.IsAccessible.{u} monotoneNeighbFunctor.{u} := by
  intro hacc
  obtain ⟨κ, hreg, hcard⟩ := Functor.IsAccessible.exists_cardinal (F := monotoneNeighbFunctor.{u})
  have := hreg
  have := hcard
  obtain ⟨u, hu⟩ := exists_ultrafilter_notMem_of_hasCardinalLT κ
  let U : MonotoneNeighb κ.out := ⟨u.sets, fun _ _ hsub h ↦ Filter.mem_of_superset h hsub⟩
  obtain ⟨A, hA, (V : MonotoneNeighb A), hV⟩ :=
    (isCardinalAccessible_iff_memFunctorImage monotoneNeighbFunctor.{u} κ).mp
      inferInstance κ.out U
  have h1 : (Set.univ : Set κ.out) ∈ U.sets := Filter.univ_mem
  rw [← hV] at h1
  have h2 : A ∈ U.sets := by
    rw [← hV]
    change (Subtype.val : A → κ.out) ⁻¹' A ∈ V.sets
    have hpre : (Subtype.val : A → κ.out) ⁻¹' A = (Subtype.val : A → κ.out) ⁻¹' Set.univ := by
      ext x; simp
    rw [hpre]
    exact h1
  exact hu A hA h2

/-- Example 2.2(4): The filter functor `ℱ` is not accessible. -/
theorem filterFunctor_not_isAccessible : ¬ Functor.IsAccessible.{u} filterFunctor.{u} := by
  intro hacc
  obtain ⟨κ, hreg, hcard⟩ := Functor.IsAccessible.exists_cardinal (F := filterFunctor.{u})
  have := hreg
  have := hcard
  obtain ⟨u, hu⟩ := exists_ultrafilter_notMem_of_hasCardinalLT κ
  obtain ⟨A, hA, (V : Filter A), hV⟩ :=
    (isCardinalAccessible_iff_memFunctorImage filterFunctor.{u} κ).mp
      inferInstance κ.out (u : Filter κ.out)
  have h2 : A ∈ (u : Filter κ.out) := by
    rw [← hV]
    change (Subtype.val : A → κ.out) ⁻¹' A ∈ V
    have hpre : (Subtype.val : A → κ.out) ⁻¹' A = Set.univ := by ext x; simp
    rw [hpre]
    exact Filter.univ_mem
  exact hu A hA h2

/-- Example 2.2(5): The ultrafilter functor `𝒰` is not accessible. -/
theorem ultrafilterFunctor_not_isAccessible :
    ¬ Functor.IsAccessible.{u} ultrafilterFunctor.{u} := by
  intro hacc
  obtain ⟨κ, hreg, hcard⟩ := Functor.IsAccessible.exists_cardinal (F := ultrafilterFunctor.{u})
  have := hreg
  have := hcard
  obtain ⟨u, hu⟩ := exists_ultrafilter_notMem_of_hasCardinalLT κ
  obtain ⟨A, hA, (V : Ultrafilter A), hV⟩ :=
    (isCardinalAccessible_iff_memFunctorImage ultrafilterFunctor.{u} κ).mp
      inferInstance κ.out u
  have h2 : A ∈ u := by
    rw [← hV]
    change (Subtype.val : A → κ.out) ⁻¹' A ∈ V
    have hpre : (Subtype.val : A → κ.out) ⁻¹' A = Set.univ := by ext x; simp
    rw [hpre]
    exact Filter.univ_mem
  exact hu A hA h2

/-! ### Example 2.3 (`p:56`): Monad Unit and Multiplication Formulas -/

/-- Example 2.3 (`p:56`): The unit of the neighbourhood monad `𝐍` sends `x` to its principal
ultrafilter `{A ⊆ X | x ∈ A}`. -/
theorem neighbMonad_η_apply {X : Type u} (x : X) :
    neighbMonad.{u}.η.app X x = {A : Set X | x ∈ A} :=
  rfl

/-- Example 2.3 (`p:56`): The multiplication of `𝐍` satisfies
`m^𝐍(Φ) = {A ⊆ X | {U ∈ 𝒩 X | A ∈ U} ∈ Φ}`. -/
theorem neighbMonad_μ_apply {X : Type u} (Φ : Set (Set (Set (Set X)))) :
    neighbMonad.{u}.μ.app X Φ = {A : Set X | {U : Set (Set X) | A ∈ U} ∈ Φ} :=
  rfl

/-- Example 2.3 (`p:56`): The unit of the monotone neighbourhood monad `𝐌` sends `x` to its
principal ultrafilter `{A ⊆ X | x ∈ A}`. -/
theorem monotoneNeighbMonad_η_apply {X : Type u} (x : X) :
    (monotoneNeighbMonad.{u}.η.app X x).sets = {A : Set X | x ∈ A} :=
  rfl

/-- Example 2.3 (`p:56`): The multiplication of `𝐌` satisfies
`m^𝐌(Φ) = {A ⊆ X | {U ∈ ℳ X | A ∈ U} ∈ Φ}`. -/
theorem monotoneNeighbMonad_μ_apply {X : Type u} (Φ : MonotoneNeighb (MonotoneNeighb X)) :
    (monotoneNeighbMonad.{u}.μ.app X Φ).sets =
      {A : Set X | {U : MonotoneNeighb X | A ∈ U.sets} ∈ Φ.sets} :=
  rfl

/-- Example 2.3 (`p:56`): The unit of the filter monad `𝐅` sends `x` to `{A ⊆ X | x ∈ A}`. -/
theorem filterMonad_η_apply {X : Type u} (x : X) :
    Filter.sets (filterMonad.{u}.η.app X x) = {A : Set X | x ∈ A} :=
  rfl

/-- Example 2.3 (`p:56`): The multiplication of `𝐅` satisfies
`m^𝐅(Φ) = {A ⊆ X | {U ∈ ℱ X | A ∈ U} ∈ Φ}`. -/
theorem filterMonad_μ_apply {X : Type u} (Φ : Filter (Filter X)) :
    Filter.sets (filterMonad.{u}.μ.app X Φ) = {A : Set X | {U : Filter X | A ∈ U} ∈ Φ} :=
  rfl

/-- Example 2.3 (`p:56`): The unit of the ultrafilter monad `𝐔` sends `x` to `{A ⊆ X | x ∈ A}`. -/
theorem ultrafilterMonad_η_apply {X : Type u} (x : X) :
    Filter.sets (Ultrafilter.toFilter (ultrafilterMonad.{u}.η.app X x)) = {A : Set X | x ∈ A} :=
  rfl

/-- Example 2.3 (`p:56`): The multiplication of `𝐔` satisfies
`m^𝐔(Φ) = {A ⊆ X | {U ∈ 𝒰 X | A ∈ U} ∈ Φ}`. -/
theorem ultrafilterMonad_μ_apply {X : Type u} (Φ : Ultrafilter (Ultrafilter X)) :
    Filter.sets (Ultrafilter.toFilter (ultrafilterMonad.{u}.μ.app X Φ)) =
      {A : Set X | {U : Ultrafilter X | A ∈ U} ∈ Φ} :=
  rfl

/-! ### Example 2.4 (`p:30`): Functors Preserving Weak Pullbacks -/

/-- Example 2.4(1): Every polynomial functor preserves weak pullbacks. -/
theorem polynomialFunctor_preservesWeakPullbacks (I : Type u) (A B : I → Type u) :
    PreservesWeakPullbacks (polynomialFunctor I A B) := by
  rw [preservesWeakPullbacks_iff]
  intro X Y Z f g (⟨i, a, u⟩ : Σ k, A k × (B k → X)) (⟨j, b, v⟩ : Σ k, A k × (B k → Y)) huv
  change (⟨i, (a, f ∘ u)⟩ : Σ k, A k × (B k → Z)) = ⟨j, (b, g ∘ v)⟩ at huv
  have hij : i = j := congrArg Sigma.fst huv
  subst hij
  have hp : (a, f ∘ u) = (b, g ∘ v) := eq_of_heq (Sigma.mk.inj_iff.mp huv).2
  have ha : a = b := congrArg Prod.fst hp
  subst ha
  have hfg : f ∘ u = g ∘ v := congrArg Prod.snd hp
  refine ⟨⟨i, (a, fun t ↦ ⟨(u t, v t), congrFun hfg t⟩)⟩, rfl, rfl⟩

/-- Example 2.4(2): The powerset functor `𝒫` preserves weak pullbacks. -/
theorem powersetFunctor_preservesWeakPullbacks :
    PreservesWeakPullbacks powersetFunctor.{u} := by
  rw [← barrRel_comp_eq_iff_preservesWeakPullbacks]
  intro X Y Z r s
  rw [← powersetBarrExtension_eq_barrRel, ← powersetBarrExtension_eq_barrRel,
    ← powersetBarrExtension_eq_barrRel]
  exact powersetBarrExtension.mapRel_comp r s

/-- Example 2.4(3): The finite powerset functor `𝒫_ω` preserves weak pullbacks. -/
theorem finPowersetFunctor_preservesWeakPullbacks :
    PreservesWeakPullbacks finPowersetFunctor.{u} := by
  rw [preservesWeakPullbacks_iff]
  intro X Y Z f g (u : Finset X) (v : Finset Y) huv
  classical
  let P := Types.PullbackObj f g
  let w : Finset P := (u.product v).attach.filterMap
    (fun q ↦ if h : f q.1.1 = g q.1.2 then some ⟨q.1, h⟩ else none)
    (fun a b c ha hb ↦ by
      dsimp only at ha hb
      split_ifs at ha hb with h1 h2
      · have hEq : a.1 = b.1 :=
          congrArg (fun p : P ↦ p.1) ((Option.some.inj ha).trans (Option.some.inj hb).symm)
        exact Subtype.ext hEq
      · simp at hb
      · simp at ha
      · simp at ha)
  have huv' : finsetImage f u = finsetImage g v := huv
  refine ⟨w, ?_, ?_⟩
  · apply Finset.ext
    intro x
    change x ∈ finsetImage (fun p : P ↦ p.1.1) w ↔ x ∈ u
    simp only [mem_finsetImage, w, Finset.mem_filterMap, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨p, ⟨⟨⟨x', y'⟩, hxy'⟩, hopt⟩, rfl⟩
      split_ifs at hopt with h
      have hp := Option.some.inj hopt
      rw [← hp]
      exact (Finset.mem_product.mp hxy').1
    · intro hxu
      have hfx : f x ∈ finsetImage g v := by
        rw [← huv']
        exact (mem_finsetImage _ _ _).mpr ⟨x, hxu, rfl⟩
      obtain ⟨y, hyv, hgy⟩ := (mem_finsetImage _ _ _).mp hfx
      refine ⟨⟨(x, y), hgy.symm⟩, ⟨⟨(x, y), Finset.mem_product.mpr ⟨hxu, hyv⟩⟩, ?_⟩, rfl⟩
      simp [hgy.symm]
  · apply Finset.ext
    intro y
    change y ∈ finsetImage (fun p : P ↦ p.1.2) w ↔ y ∈ v
    simp only [mem_finsetImage, w, Finset.mem_filterMap, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨p, ⟨⟨⟨x', y'⟩, hxy'⟩, hopt⟩, rfl⟩
      split_ifs at hopt with h
      have hp := Option.some.inj hopt
      rw [← hp]
      exact (Finset.mem_product.mp hxy').2
    · intro hyv
      have hgy : g y ∈ finsetImage f u := by
        rw [huv']
        exact (mem_finsetImage _ _ _).mpr ⟨y, hyv, rfl⟩
      obtain ⟨x, hxu, hfx⟩ := (mem_finsetImage _ _ _).mp hgy
      refine ⟨⟨(x, y), hfx⟩, ⟨⟨(x, y), Finset.mem_product.mpr ⟨hxu, hyv⟩⟩, ?_⟩, rfl⟩
      simp [hfx]

/-- Example 2.4(4): The filter functor `ℱ` preserves weak pullbacks. -/
theorem filterFunctor_preservesWeakPullbacks :
    PreservesWeakPullbacks filterFunctor.{u} := by
  rw [preservesWeakPullbacks_iff]
  intro X Y Z f g (F : Filter X) (G : Filter Y) hFG
  have hFG' : Filter.map f F = Filter.map g G := hFG
  let p₁ : Types.PullbackObj f g → X := fun p ↦ p.1.1
  let p₂ : Types.PullbackObj f g → Y := fun p ↦ p.1.2
  let H : Filter (Types.PullbackObj f g) := Filter.comap p₁ F ⊓ Filter.comap p₂ G
  have h1 : Filter.map p₁ H = F := by
    apply le_antisymm
    · exact (Filter.map_mono inf_le_left).trans Filter.map_comap_le
    · intro S hS
      rw [Filter.mem_map, Filter.mem_inf_iff] at hS
      obtain ⟨U, ⟨A, hAF, hAU⟩, V, ⟨B, hBG, hBV⟩, hUV⟩ := hS
      have hgB : g '' B ∈ Filter.map g G := Filter.image_mem_map hBG
      rw [← hFG', Filter.mem_map] at hgB
      have hsub : A ∩ f ⁻¹' (g '' B) ⊆ S := by
        intro x ⟨hxA, y, hyB, hgy⟩
        have hp : (⟨(x, y), hgy.symm⟩ : Types.PullbackObj f g) ∈ U ∩ V :=
          ⟨hAU hxA, hBV hyB⟩
        rw [← hUV] at hp
        exact hp
      exact Filter.mem_of_superset (Filter.inter_mem hAF hgB) hsub
  have h2 : Filter.map p₂ H = G := by
    apply le_antisymm
    · exact (Filter.map_mono inf_le_right).trans Filter.map_comap_le
    · intro T hT
      rw [Filter.mem_map, Filter.mem_inf_iff] at hT
      obtain ⟨U, ⟨A, hAF, hAU⟩, V, ⟨B, hBG, hBV⟩, hUV⟩ := hT
      have hfA : f '' A ∈ Filter.map f F := Filter.image_mem_map hAF
      rw [hFG', Filter.mem_map] at hfA
      have hsub : B ∩ g ⁻¹' (f '' A) ⊆ T := by
        intro y ⟨hyB, x, hxA, hfx⟩
        have hp : (⟨(x, y), hfx⟩ : Types.PullbackObj f g) ∈ U ∩ V :=
          ⟨hAU hxA, hBV hyB⟩
        rw [← hUV] at hp
        exact hp
      exact Filter.mem_of_superset (Filter.inter_mem hBG hfA) hsub
  exact ⟨H, h1, h2⟩

/-- Example 2.4(5): The ultrafilter functor `𝒰` preserves weak pullbacks. -/
theorem ultrafilterFunctor_preservesWeakPullbacks :
    PreservesWeakPullbacks ultrafilterFunctor.{u} := by
  rw [preservesWeakPullbacks_iff]
  intro X Y Z f g (u : Ultrafilter X) (v : Ultrafilter Y) huv
  have hFG : filterFunctor.map f (u : Filter X) = filterFunctor.map g (v : Filter Y) :=
    congrArg Ultrafilter.toFilter huv
  obtain ⟨(H : Filter (Types.PullbackObj f g)), hH1, hH2⟩ :=
    (preservesWeakPullbacks_iff filterFunctor.{u}).mp
      filterFunctor_preservesWeakPullbacks f g (u : Filter X) (v : Filter Y) hFG
  have hH_neBot : H.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hmap : Filter.map (fun p : Types.PullbackObj f g ↦ p.1.1) H = ⊥ := by
      rw [hbot, Filter.map_bot]
    exact u.neBot.ne (hH1.symm.trans hmap)
  obtain ⟨w, hw⟩ := Ultrafilter.exists_le H
  refine ⟨w, ?_, ?_⟩
  · apply Ultrafilter.eq_of_le
    calc
      (Ultrafilter.map (fun p : Types.PullbackObj f g ↦ p.1.1) w : Filter X)
        ≤ Filter.map (fun p : Types.PullbackObj f g ↦ p.1.1) H := Filter.map_mono hw
      _ = (u : Filter X) := hH1
  · apply Ultrafilter.eq_of_le
    calc
      (Ultrafilter.map (fun p : Types.PullbackObj f g ↦ p.1.2) w : Filter Y)
        ≤ Filter.map (fun p : Types.PullbackObj f g ↦ p.1.2) H := Filter.map_mono hw
      _ = (v : Filter Y) := hH2

/-- Helper: Rewriting a `tsum` over an `if`-predicate to a `tsum` over the corresponding subtype. -/
private lemma tsum_ite_eq_tsum_subtype {α : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → ℝ≥0∞) :
    (∑' a : α, if p a then f a else 0) = ∑' a : {a : α // p a}, f a.1 := by
  have h : (∑' a : α, if p a then f a else 0) = ∑' a : ↑{a : α | p a}, f a.1 := by
    rw [tsum_subtype (s := {a : α | p a}) f]
    congr 1; ext a; simp [Set.indicator]
  exact h

/-- Example 2.4(6): The discrete distribution functor `𝒟` (`PMF`) preserves weak pullbacks
via the conditional product coupling `ρ(x, y) = μ(x) ν(y) / (f_* μ)(f x)`. -/
theorem distFunctor_preservesWeakPullbacks :
    PreservesWeakPullbacks distFunctor.{u} := by
  rw [preservesWeakPullbacks_iff]
  intro X Y Z f g (μ : PMF X) (ν : PMF Y) hμν
  classical
  have hμν' : PMF.map f μ = PMF.map g ν := hμν
  let P := Types.PullbackObj f g
  let w : Z → ℝ≥0∞ := fun z ↦ (PMF.map f μ) z
  have hw_eq : ∀ z : Z, w z = (PMF.map g ν) z := fun z ↦ congrArg (fun p : PMF Z ↦ p z) hμν'
  let ρFun : P → ℝ≥0∞ := fun p ↦ μ p.1.1 * ν p.1.2 / w (f p.1.1)
  have hmarg1 : ∀ x : X, ∑' p : P, (if x = p.1.1 then ρFun p else 0) = μ x := by
    intro x
    let e : {y : Y // f x = g y} ≃ {p : P // x = p.1.1} :=
      { toFun y := ⟨⟨(x, y.1), y.2⟩, rfl⟩
        invFun p := ⟨p.1.1.2, (congrArg f p.2).trans p.1.2⟩
        left_inv y := rfl
        right_inv p := by
          rcases p with ⟨⟨⟨x', y'⟩, hxy⟩, hx⟩
          dsimp only at hx
          subst hx
          rfl }
    rw [tsum_ite_eq_tsum_subtype (fun p : P ↦ x = p.1.1) ρFun, ← Equiv.tsum_eq e]
    dsimp [e, ρFun]
    simp_rw [ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm (w (f x))⁻¹ (μ x), mul_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have hsum_y : (∑' y : {y : Y // f x = g y}, ν y.1) = w (f x) := by
      rw [hw_eq (f x), PMF.map_apply]
      exact (tsum_ite_eq_tsum_subtype (fun y : Y ↦ f x = g y) (fun y ↦ ν y)).symm
    rw [hsum_y]
    by_cases hw0 : w (f x) = 0
    · have hμ0 : μ x = 0 := by
        have hle : μ x ≤ w (f x) := by
          dsimp [w]
          rw [PMF.map_apply]
          calc
            μ x = (if f x = f x then μ x else 0) := by simp
            _ ≤ ∑' a : X, if f x = f a then μ a else 0 :=
                le_tsum (fun a ↦ if f x = f a then μ a else 0) x
        exact le_zero_iff.mp (hle.trans hw0.le)
      simp [hμ0]
    · have hw_top : w (f x) ≠ ⊤ :=
        ((le_tsum (fun z ↦ (PMF.map f μ) z) (f x)).trans_eq
          (PMF.map f μ).tsum_coe).trans_lt ENNReal.one_lt_top |>.ne
      rw [ENNReal.inv_mul_cancel hw0 hw_top, mul_one]
  have hmarg2 : ∀ y : Y, ∑' p : P, (if y = p.1.2 then ρFun p else 0) = ν y := by
    intro y
    let e : {x : X // f x = g y} ≃ {p : P // y = p.1.2} :=
      { toFun x := ⟨⟨(x.1, y), x.2⟩, rfl⟩
        invFun p := ⟨p.1.1.1, p.1.2.trans (congrArg g p.2.symm)⟩
        left_inv x := rfl
        right_inv p := by
          rcases p with ⟨⟨⟨x', y'⟩, hxy⟩, hy⟩
          dsimp only at hy
          subst hy
          rfl }
    rw [tsum_ite_eq_tsum_subtype (fun p : P ↦ y = p.1.2) ρFun, ← Equiv.tsum_eq e]
    have hrew : (fun x : {x : X // f x = g y} ↦ ρFun (e x).1) =
        fun x : {x : X // f x = g y} ↦ ν y * ((w (g y))⁻¹ * μ x.1) := by
      ext ⟨x, hx⟩
      dsimp [e, ρFun]
      rw [hx, ENNReal.div_eq_inv_mul]
      ring
    rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have hsum_x' : (∑' x : {x : X // f x = g y}, μ x.1) = w (g y) := by
      dsimp [w]
      rw [PMF.map_apply, tsum_ite_eq_tsum_subtype (fun x : X ↦ g y = f x) (fun x ↦ μ x)]
      exact Equiv.tsum_eq (Equiv.subtypeEquivRight fun _ ↦ eq_comm)
        (fun x : {x : X // g y = f x} ↦ μ x.1)
    rw [hsum_x']
    by_cases hw0 : w (g y) = 0
    · have hν0 : ν y = 0 := by
        have hle : ν y ≤ w (g y) := by
          rw [hw_eq (g y), PMF.map_apply]
          calc
            ν y = (if g y = g y then ν y else 0) := by simp
            _ ≤ ∑' a : Y, if g y = g a then ν a else 0 :=
                le_tsum (fun a ↦ if g y = g a then ν a else 0) y
        exact le_zero_iff.mp (hle.trans hw0.le)
      simp [hν0]
    · have hw_top : w (g y) ≠ ⊤ :=
        ((le_tsum (fun z ↦ (PMF.map f μ) z) (g y)).trans_eq
          (PMF.map f μ).tsum_coe).trans_lt ENNReal.one_lt_top |>.ne
      rw [ENNReal.inv_mul_cancel hw0 hw_top, mul_one]
  have hsum_one : HasSum ρFun 1 := by
    rw [CompleteLattice.summable.hasSum_iff]
    calc
      ∑' p : P, ρFun p = ∑' x : X, ∑' p : P, (if x = p.1.1 then ρFun p else 0) := by
            rw [tsum_comm]
            congr 1; ext p
            rw [tsum_eq_single p.1.1]
            · simp
            · intro x hx; simp [hx]
      _ = ∑' x : X, μ x := by simp_rw [hmarg1]
      _ = 1 := μ.tsum_coe
  let ρ : PMF P := ⟨ρFun, hsum_one⟩
  refine ⟨ρ, ?_, ?_⟩
  · change PMF.map (fun p : P ↦ p.1.1) ρ = μ
    ext x; rw [PMF.map_apply]; exact hmarg1 x
  · change PMF.map (fun p : P ↦ p.1.2) ρ = ν
    ext y; rw [PMF.map_apply]; exact hmarg2 y

/-- Example 2.4(7): `ℕ` is positive and refinable, so `ℕ^{(-)}` preserves weak pullbacks. -/
theorem natValuedFunctor_preservesWeakPullbacks :
    PreservesWeakPullbacks (monoidValuedFunctor (ULift.{u} ℕ)) := by
  rw [monoidValuedFunctor_preservesWeakPullbacks_iff]
  refine ⟨fun ⟨a⟩ ⟨b⟩ h ↦ ?_, fun ⟨a₁⟩ ⟨a₂⟩ ⟨b₁⟩ ⟨b₂⟩ h ↦ ?_⟩
  · have h' : a + b = 0 := congrArg ULift.down h
    exact ⟨ULift.ext (by dsimp; omega), ULift.ext (by dsimp; omega)⟩
  · have h' : a₁ + a₂ = b₁ + b₂ := congrArg ULift.down h
    let c₁₁ := min a₁ b₁
    refine ⟨⟨c₁₁⟩, ⟨a₁ - c₁₁⟩, ⟨b₁ - c₁₁⟩, ⟨b₂ - (a₁ - c₁₁)⟩,
      ULift.ext (by dsimp; omega), ULift.ext (by dsimp; omega),
      ULift.ext (by dsimp; omega), ULift.ext (by dsimp; omega)⟩

/-! ### Example 2.5 (`p:31`): Functors Failing Weak Pullback Preservation -/

/-- Example 2.5(1): The functor `(-)^3_2` does not preserve weak pullbacks. -/
theorem tripleAtMostTwoFunctor_not_preservesWeakPullbacks :
    ¬ PreservesWeakPullbacks tripleAtMostTwoFunctor.{u} := by
  rw [preservesWeakPullbacks_iff]
  intro hwp
  let f : ULift.{u} Bool ⟶ PUnit.{u + 1} := ↾fun _ ↦ PUnit.unit
  let u : tripleAtMostTwoFunctor.obj (ULift.{u} Bool) :=
    ⟨(⟨false⟩, ⟨false⟩, ⟨true⟩), Or.inl rfl⟩
  let v : tripleAtMostTwoFunctor.obj (ULift.{u} Bool) :=
    ⟨(⟨false⟩, ⟨true⟩, ⟨true⟩), Or.inr (Or.inr rfl)⟩
  obtain ⟨⟨⟨p1, p2, p3⟩, hp⟩, h1, h2⟩ := hwp f f u v rfl
  have h1a : p1.1.1 = ⟨false⟩ := congrArg (fun t ↦ t.1.1) h1
  have h1b : p2.1.1 = ⟨false⟩ := congrArg (fun t ↦ t.1.2.1) h1
  have h1c : p3.1.1 = ⟨true⟩ := congrArg (fun t ↦ t.1.2.2) h1
  have h2a : p1.1.2 = ⟨false⟩ := congrArg (fun t ↦ t.1.1) h2
  have h2b : p2.1.2 = ⟨true⟩ := congrArg (fun t ↦ t.1.2.1) h2
  have h2c : p3.1.2 = ⟨true⟩ := congrArg (fun t ↦ t.1.2.2) h2
  rcases hp with h | h | h
  · have := congrArg (fun p : Types.PullbackObj f f ↦ p.1.2) h
    rw [h2a, h2b] at this; simp at this
  · have := congrArg (fun p : Types.PullbackObj f f ↦ p.1.1) h
    rw [h1a, h1c] at this; simp at this
  · have := congrArg (fun p : Types.PullbackObj f f ↦ p.1.1) h
    rw [h1b, h1c] at this; simp at this

/-- Counterexample to the `n = 2` case of Example 2.5(2) (`main.tex:476`): the restricted
powerset functor `𝒫_2` *does* preserve weak pullbacks (and therefore admits a unique extension). -/
theorem restrictedPowerset_two_preservesWeakPullbacks :
    PreservesWeakPullbacks (restrictedPowersetFunctor.{u} 2) := by
  rw [preservesWeakPullbacks_iff]
  intro X Y Z f g (⟨u, hu⟩ : { s : Finset X // s.card ≤ 2 })
    (⟨v, hv⟩ : { s : Finset Y // s.card ≤ 2 }) huv
  classical
  have huv_eq : finsetImage f u = finsetImage g v := congrArg Subtype.val huv
  let P := Types.PullbackObj f g
  by_cases hu0 : u.card = 0
  · have hu_emp : u = ∅ := Finset.card_eq_zero.mp hu0
    have hv_emp : v = ∅ := by
      have : finsetImage g v = ∅ := by rw [← huv_eq, hu_emp]; ext z; simp
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      have : g y ∈ (∅ : Finset Z) := this ▸ (mem_finsetImage _ _ _).mpr ⟨y, hy, rfl⟩
      simp at this
    refine ⟨⟨∅, by simp⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · change finsetImage (fun p : P ↦ p.1.1) ∅ = u
      rw [hu_emp]; ext x; simp
    · change finsetImage (fun p : P ↦ p.1.2) ∅ = v
      rw [hv_emp]; ext y; simp
  · by_cases hu1 : u.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hu1
      have hgv : ∀ y ∈ v, g y = f a := fun y hy ↦ by
        have : g y ∈ finsetImage f u := huv_eq ▸ (mem_finsetImage _ _ _).mpr ⟨y, hy, rfl⟩
        rw [ha] at this
        obtain ⟨x, hx, hfx⟩ := (mem_finsetImage _ _ _).mp this
        rw [Finset.mem_singleton.mp hx] at hfx
        exact hfx.symm
      have hvne : v.Nonempty := by
        have : f a ∈ finsetImage g v :=
          huv_eq ▸ (mem_finsetImage _ _ _).mpr ⟨a, ha ▸ Finset.mem_singleton_self a, rfl⟩
        obtain ⟨y, hy, _⟩ := (mem_finsetImage _ _ _).mp this
        exact ⟨y, hy⟩
      let w : Finset P := v.attach.image fun y ↦ ⟨(a, y.1), (hgv y.1 y.2).symm⟩
      have hwcard : w.card ≤ 2 := Finset.card_image_le.trans (by simpa using hv)
      refine ⟨⟨w, hwcard⟩, Subtype.ext ?_, Subtype.ext ?_⟩
      · change finsetImage (fun p : P ↦ p.1.1) w = u
        rw [ha]; ext x
        simp only [mem_finsetImage, Finset.mem_singleton, w, Finset.mem_image, Finset.mem_attach,
          true_and]
        constructor
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; rfl
        · rintro rfl; obtain ⟨y, hy⟩ := hvne; exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
      · change finsetImage (fun p : P ↦ p.1.2) w = v
        ext y
        simp only [mem_finsetImage, w, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨⟨y', hy'⟩, rfl⟩, rfl⟩; exact hy'
        · intro hy; exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    · by_cases hv1 : v.card = 1
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hv1
        have hfu : ∀ x ∈ u, f x = g b := fun x hx ↦ by
          have : f x ∈ finsetImage g v := huv_eq ▸ (mem_finsetImage _ _ _).mpr ⟨x, hx, rfl⟩
          rw [hb] at this
          obtain ⟨y, hy, hgy⟩ := (mem_finsetImage _ _ _).mp this
          rw [Finset.mem_singleton.mp hy] at hgy
          exact hgy.symm
        have hune : u.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hu0)
        let w : Finset P := u.attach.image fun x ↦ ⟨(x.1, b), hfu x.1 x.2⟩
        have hwcard : w.card ≤ 2 := Finset.card_image_le.trans (by simpa using hu)
        refine ⟨⟨w, hwcard⟩, Subtype.ext ?_, Subtype.ext ?_⟩
        · change finsetImage (fun p : P ↦ p.1.1) w = u
          ext x
          simp only [mem_finsetImage, w, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨⟨x', hx'⟩, rfl⟩, rfl⟩; exact hx'
          · intro hx; exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
        · change finsetImage (fun p : P ↦ p.1.2) w = v
          rw [hb]; ext y
          simp only [mem_finsetImage, Finset.mem_singleton, w, Finset.mem_image, Finset.mem_attach,
            true_and]
          constructor
          · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rfl
          · rintro rfl; obtain ⟨x, hx⟩ := hune; exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      · have hu2 : u.card = 2 := by omega
        have hv0 : v.card ≠ 0 := by
          intro h0
          have hv_emp : v = ∅ := Finset.card_eq_zero.mp h0
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
          have : f a ∈ finsetImage g ∅ :=
            hv_emp ▸ huv_eq ▸ (mem_finsetImage _ _ _).mpr ⟨a, ha, rfl⟩
          simp at this
        have hv2 : v.card = 2 := by omega
        obtain ⟨a₁, a₂, ha_ne, ha_eq⟩ := Finset.card_eq_two.mp hu2
        obtain ⟨b₁, b₂, hb_ne, hb_eq⟩ := Finset.card_eq_two.mp hv2
        have hfa1 : f a₁ = g b₁ ∨ f a₁ = g b₂ := by
          have : f a₁ ∈ finsetImage g v :=
            huv_eq ▸ (mem_finsetImage _ _ _).mpr ⟨a₁, ha_eq ▸ by simp, rfl⟩
          rw [hb_eq] at this
          obtain ⟨y, hy, hgy⟩ := (mem_finsetImage _ _ _).mp this
          rcases Finset.mem_insert.mp hy with rfl | hy2
          · exact Or.inl hgy.symm
          · rw [Finset.mem_singleton.mp hy2] at hgy; exact Or.inr hgy.symm
        have hfa2 : f a₂ = g b₁ ∨ f a₂ = g b₂ := by
          have : f a₂ ∈ finsetImage g v :=
            huv_eq ▸ (mem_finsetImage _ _ _).mpr ⟨a₂, ha_eq ▸ by simp, rfl⟩
          rw [hb_eq] at this
          obtain ⟨y, hy, hgy⟩ := (mem_finsetImage _ _ _).mp this
          rcases Finset.mem_insert.mp hy with rfl | hy2
          · exact Or.inl hgy.symm
          · rw [Finset.mem_singleton.mp hy2] at hgy; exact Or.inr hgy.symm
        have hgb1 : g b₁ = f a₁ ∨ g b₁ = f a₂ := by
          have : g b₁ ∈ finsetImage f u :=
            huv_eq ▸ (mem_finsetImage _ _ _).mpr ⟨b₁, hb_eq ▸ by simp, rfl⟩
          rw [ha_eq] at this
          obtain ⟨x, hx, hfx⟩ := (mem_finsetImage _ _ _).mp this
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Or.inl hfx.symm
          · rw [Finset.mem_singleton.mp hx2] at hfx; exact Or.inr hfx.symm
        have hgb2 : g b₂ = f a₁ ∨ g b₂ = f a₂ := by
          have : g b₂ ∈ finsetImage f u :=
            huv_eq ▸ (mem_finsetImage _ _ _).mpr ⟨b₂, hb_eq ▸ by simp, rfl⟩
          rw [ha_eq] at this
          obtain ⟨x, hx, hfx⟩ := (mem_finsetImage _ _ _).mp this
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Or.inl hfx.symm
          · rw [Finset.mem_singleton.mp hx2] at hfx; exact Or.inr hfx.symm
        have hpair : (f a₁ = g b₁ ∧ f a₂ = g b₂) ∨ (f a₁ = g b₂ ∧ f a₂ = g b₁) := by
          rcases hfa1 with h1 | h1
          · rcases hfa2 with h2 | h2
            · rcases hgb2 with h3 | h3
              · exact Or.inl ⟨h1, h2.trans (h1.symm.trans h3.symm)⟩
              · exact Or.inl ⟨h1, h3.symm⟩
            · exact Or.inl ⟨h1, h2⟩
          · rcases hgb1 with h2 | h2
            · exact Or.inl ⟨h2.symm, (by
                rcases hfa2 with h3 | h3
                · exact h3.trans (h2.trans h1)
                · exact h3)⟩
            · exact Or.inr ⟨h1, h2.symm⟩
        rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · let w : Finset P := {⟨(a₁, b₁), hp1⟩, ⟨(a₂, b₂), hp2⟩}
          have hwcard : w.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          refine ⟨⟨w, hwcard⟩, Subtype.ext ?_, Subtype.ext ?_⟩
          · change finsetImage (fun p : P ↦ p.1.1) w = u
            rw [ha_eq]; ext x; simp [w, mem_finsetImage, eq_comm]
          · change finsetImage (fun p : P ↦ p.1.2) w = v
            rw [hb_eq]; ext y; simp [w, mem_finsetImage, eq_comm]
        · let w : Finset P := {⟨(a₁, b₂), hp1⟩, ⟨(a₂, b₁), hp2⟩}
          have hwcard : w.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          refine ⟨⟨w, hwcard⟩, Subtype.ext ?_, Subtype.ext ?_⟩
          · change finsetImage (fun p : P ↦ p.1.1) w = u
            rw [ha_eq]; ext x; simp [w, mem_finsetImage, eq_comm]
          · change finsetImage (fun p : P ↦ p.1.2) w = v
            rw [hb_eq]; ext y; simp [w, mem_finsetImage, eq_comm, or_comm]

/-- Sharp repair of Example 2.5(2) (`main.tex:476`): `𝒫_n` fails to preserve weak pullbacks for
every `3 ≤ n` (rather than `1 < n`). -/
theorem restrictedPowerset_not_preservesWeakPullbacks {n : ℕ} (hn : 3 ≤ n) :
    ¬ PreservesWeakPullbacks (restrictedPowersetFunctor.{u} n) := by
  rw [preservesWeakPullbacks_iff]
  intro hwp
  classical
  let f : ULift.{u} (Fin n) ⟶ ULift.{u} Bool := ↾fun ⟨i⟩ ↦ ⟨decide (i.1 + 1 = n)⟩
  let g : ULift.{u} (Fin n) ⟶ ULift.{u} Bool := ↾fun ⟨j⟩ ↦ ⟨decide (j.1 ≠ 0)⟩
  let u : Finset (ULift.{u} (Fin n)) := Finset.univ
  have hu : u.card ≤ n := by simp [u]
  have huv : (restrictedPowersetFunctor n).map f ⟨u, hu⟩ =
      (restrictedPowersetFunctor n).map g ⟨u, hu⟩ := by
    apply Subtype.ext
    change finsetImage f u = finsetImage g u
    apply Finset.ext
    rintro ⟨b⟩
    simp only [mem_finsetImage, u, Finset.mem_univ, true_and]
    cases b
    · constructor
      · intro _; exact ⟨⟨⟨0, by omega⟩⟩, by simp [g]⟩
      · intro _; exact ⟨⟨⟨0, by omega⟩⟩, by simp [f]; omega⟩
    · constructor
      · intro _; exact ⟨⟨⟨1, by omega⟩⟩, by simp [g]⟩
      · intro _; exact ⟨⟨⟨n - 1, by omega⟩⟩, by simp [f]; omega⟩
  obtain ⟨(⟨w, hw⟩ : { s : Finset (Types.PullbackObj f g) // s.card ≤ n }), hw1, hw2⟩ :=
    hwp f g ⟨u, hu⟩ ⟨u, hu⟩ huv
  have h1 : finsetImage (fun p : Types.PullbackObj f g ↦ p.1.1) w = u := congrArg Subtype.val hw1
  have h2 : finsetImage (fun p : Types.PullbackObj f g ↦ p.1.2) w = u := congrArg Subtype.val hw2
  -- Over false: n - 1 distinct x's must pair with j = 0
  let sA : Finset (Types.PullbackObj f g) := w.filter fun p ↦ p.1.1.down.1 + 1 < n
  -- Over true: n - 1 distinct y's must pair with i = n - 1
  let sB : Finset (Types.PullbackObj f g) := w.filter fun p ↦ p.1.2.down.1 ≠ 0
  have hdisj : Disjoint sA sB := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hA := (Finset.mem_filter.mp hpA).2
    have hB := (Finset.mem_filter.mp hpB).2
    have hfg : f p.1.1 = g p.1.2 := p.2
    have hfl : f p.1.1 = ⟨false⟩ := by simp [f]; omega
    have hgr : g p.1.2 = ⟨true⟩ := by simp [g, hB]
    rw [hfl, hgr] at hfg
    simp at hfg
  have hsA_card : n - 1 ≤ sA.card := by
    let target : Finset (ULift.{u} (Fin n)) := u.filter fun i ↦ i.down.1 + 1 < n
    have hsub : target ⊆ finsetImage (fun p : Types.PullbackObj f g ↦ p.1.1) sA := by
      intro x hx
      have hx_lt := (Finset.mem_filter.mp hx).2
      have hxu : x ∈ finsetImage (fun p : Types.PullbackObj f g ↦ p.1.1) w :=
        h1.symm ▸ Finset.mem_univ x
      obtain ⟨p, hpw, rfl⟩ := (mem_finsetImage _ _ _).mp hxu
      exact (mem_finsetImage _ _ _).mpr ⟨p, Finset.mem_filter.mpr ⟨hpw, hx_lt⟩, rfl⟩
    have hcard_t : target.card = n - 1 := by
      have hcompl : target = u \ {⟨⟨n - 1, by omega⟩⟩} := by
        ext ⟨i⟩
        simp only [target, u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton, ULift.up.injEq, Fin.ext_iff]
        omega
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp
    exact hcard_t ▸ (Finset.card_le_card hsub).trans (card_finsetImage_le _ _)
  have hsB_card : n - 1 ≤ sB.card := by
    let target : Finset (ULift.{u} (Fin n)) := u.filter fun j ↦ j.down.1 ≠ 0
    have hsub : target ⊆ finsetImage (fun p : Types.PullbackObj f g ↦ p.1.2) sB := by
      intro y hy
      have hy_ne := (Finset.mem_filter.mp hy).2
      have hyv : y ∈ finsetImage (fun p : Types.PullbackObj f g ↦ p.1.2) w :=
        h2.symm ▸ Finset.mem_univ y
      obtain ⟨p, hpw, rfl⟩ := (mem_finsetImage _ _ _).mp hyv
      exact (mem_finsetImage _ _ _).mpr ⟨p, Finset.mem_filter.mpr ⟨hpw, hy_ne⟩, rfl⟩
    have hcard_t : target.card = n - 1 := by
      have hcompl : target = u \ {⟨⟨0, by omega⟩⟩} := by
        ext ⟨j⟩
        simp only [target, u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton, ULift.up.injEq, Fin.ext_iff]
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp
    exact hcard_t ▸ (Finset.card_le_card hsub).trans (card_finsetImage_le _ _)
  have hle : sA.card + sB.card ≤ w.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  omega

/-- Shared counterexample data showing `𝒩`, `𝒩_ω`, `ℳ`, and `ℳ_ω` fail to preserve weak
pullbacks (Example 2.5(3)–(4)). -/
private lemma neighb_weakPullback_obstruction :
    let X := ULift.{u} (Fin 3)
    let Y := PUnit.{u + 1}
    let Z := ULift.{u} Bool
    let f : X ⟶ Z := ↾fun ⟨i⟩ ↦ ⟨decide (i = 2)⟩
    let g : Y ⟶ Z := ↾fun _ ↦ ⟨false⟩
    let U : MonotoneNeighb X :=
      ⟨{A : Set X | ({⟨0⟩, ⟨1⟩} : Set X) ⊆ A ∨ ({⟨0⟩, ⟨2⟩} : Set X) ⊆ A},
        fun _ _ hsub h ↦ h.elim (fun h1 ↦ Or.inl (h1.trans hsub))
          (fun h2 ↦ Or.inr (h2.trans hsub))⟩
    let V : MonotoneNeighb Y := ⟨{Set.univ}, fun _ _ hsub h ↦ Set.eq_univ_of_subset hsub h⟩
    monotoneNeighbFunctor.map f U = monotoneNeighbFunctor.map g V ∧
    neighbFunctor.map f U.sets = neighbFunctor.map g V.sets ∧
    ∀ W : Set (Set (Types.PullbackObj f g)),
      neighbFunctor.map (↾fun p : Types.PullbackObj f g ↦ p.1.1) W ≠ U.sets := by
  intro X Y Z f g U V
  have hsets : neighbFunctor.map f U.sets = neighbFunctor.map g V.sets := by
    apply Set.ext
    intro C
    change (({⟨0⟩, ⟨1⟩} : Set X) ⊆ f ⁻¹' C ∨ ({⟨0⟩, ⟨2⟩} : Set X) ⊆ f ⁻¹' C) ↔ g ⁻¹' C = Set.univ
    constructor
    · rintro (h | h)
      · ext y; cases y
        have h0 : (⟨0⟩ : X) ∈ f ⁻¹' C := h (Or.inl rfl)
        exact ⟨fun _ ↦ trivial, fun _ ↦ h0⟩
      · ext y; cases y
        have h0 : (⟨0⟩ : X) ∈ f ⁻¹' C := h (Or.inl rfl)
        exact ⟨fun _ ↦ trivial, fun _ ↦ h0⟩
    · intro hC
      left
      have hfalse : (⟨false⟩ : Z) ∈ C := by
        have : PUnit.unit ∈ g ⁻¹' C := hC.symm ▸ trivial
        exact this
      rintro ⟨i⟩ (hi | hi)
      · rw [hi]; exact hfalse
      · rw [hi]; exact hfalse
  refine ⟨MonotoneNeighb.ext hsets, hsets, fun W hW ↦ ?_⟩
  have hpre : (fun p : Types.PullbackObj f g ↦ p.1.1) ⁻¹' ({⟨0⟩, ⟨2⟩} : Set X) =
      (fun p : Types.PullbackObj f g ↦ p.1.1) ⁻¹' ({⟨0⟩} : Set X) := by
    ext ⟨⟨⟨i⟩, _⟩, hfg⟩
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact h
      · have hi : i = 2 := ULift.up.inj h
        subst hi
        have htf : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ := hfg
        exact Bool.noConfusion (ULift.up.inj htf)
    · intro h; exact Or.inl h
  have h02_in : ({⟨0⟩, ⟨2⟩} : Set X) ∈ U.sets := Or.inr Set.Subset.rfl
  rw [← hW] at h02_in
  have h0_in : ({⟨0⟩} : Set X) ∈ U.sets := by
    rw [← hW]
    change (fun p : Types.PullbackObj f g ↦ p.1.1) ⁻¹' ({⟨0⟩} : Set X) ∈ W
    rw [← hpre]
    exact h02_in
  rcases h0_in with h1 | h2
  · have : (⟨1⟩ : X) ∈ ({⟨0⟩} : Set X) := h1 (Or.inr rfl)
    simp at this
  · have : (⟨2⟩ : X) ∈ ({⟨0⟩} : Set X) := h2 (Or.inr rfl)
    simp at this

/-- Helper: Every element of `F X` on a finite type `X` belongs to the finitary part `F_ω X`. -/
private lemma mem_finitaryPartFunctor_of_finite (F : Type u ⥤ Type u) {X : Type u} [Finite X]
    (a : F.obj X) :
    ∃ A : Set X, HasCardinalLT A Cardinal.aleph0.{u} ∧ memFunctorImage F A a := by
  refine ⟨Set.univ, hasCardinalLT_of_finite _ _ le_rfl, ?_⟩
  let e : X ⟶ (↑(Set.univ : Set X) : Type u) := ↾fun x ↦ ⟨x, trivial⟩
  refine ⟨F.map e a, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  have hid : e ≫ ↾(Subtype.val : ↑(Set.univ : Set X) → X) = 𝟙 X := typeHom_ext fun _ ↦ rfl
  rw [hid, F.map_id]; rfl

/-- Example 2.5(3a): The monotone neighbourhood functor `ℳ` does not preserve weak pullbacks. -/
theorem monotoneNeighbFunctor_not_preservesWeakPullbacks :
    ¬ PreservesWeakPullbacks monotoneNeighbFunctor.{u} := by
  rw [preservesWeakPullbacks_iff]
  intro hwp
  obtain ⟨hM, _, hno⟩ := neighb_weakPullback_obstruction.{u}
  obtain ⟨(W : MonotoneNeighb _), hW1, _⟩ := hwp _ _ _ _ hM
  exact hno W.sets (congrArg MonotoneNeighb.sets hW1)

/-- Example 2.5(3b): The finitary part `ℳ_ω` does not preserve weak pullbacks. -/
theorem finitaryMonotoneNeighb_not_preservesWeakPullbacks :
    ¬ PreservesWeakPullbacks (finitaryPartFunctor monotoneNeighbFunctor.{u}) := by
  rw [preservesWeakPullbacks_iff]
  intro hwp
  obtain ⟨hM, _, hno⟩ := neighb_weakPullback_obstruction.{u}
  obtain ⟨(W : { x : MonotoneNeighb _ // _ }), hW1, _⟩ :=
    hwp _ _ ⟨_, mem_finitaryPartFunctor_of_finite monotoneNeighbFunctor _⟩
      ⟨_, mem_finitaryPartFunctor_of_finite monotoneNeighbFunctor _⟩ (Subtype.ext hM)
  exact hno W.1.sets (congrArg (fun x ↦ x.1.sets) hW1)

/-- Example 2.5(4a): The neighbourhood functor `𝒩` does not preserve weak pullbacks. -/
theorem neighbFunctor_not_preservesWeakPullbacks :
    ¬ PreservesWeakPullbacks neighbFunctor.{u} := by
  rw [preservesWeakPullbacks_iff]
  intro hwp
  obtain ⟨_, hN, hno⟩ := neighb_weakPullback_obstruction.{u}
  obtain ⟨(W : Set (Set _)), hW1, _⟩ := hwp _ _ _ _ hN
  exact hno W hW1

/-- Example 2.5(4b): The finitary part `𝒩_ω` does not preserve weak pullbacks. -/
theorem finitaryNeighb_not_preservesWeakPullbacks :
    ¬ PreservesWeakPullbacks (finitaryPartFunctor neighbFunctor.{u}) := by
  rw [preservesWeakPullbacks_iff]
  intro hwp
  obtain ⟨_, hN, hno⟩ := neighb_weakPullback_obstruction.{u}
  obtain ⟨(W : { x : Set (Set _) // _ }), hW1, _⟩ :=
    hwp _ _ ⟨_, mem_finitaryPartFunctor_of_finite neighbFunctor _⟩
      ⟨_, mem_finitaryPartFunctor_of_finite neighbFunctor _⟩ (Subtype.ext hN)
  exact hno W.1 (congrArg Subtype.val hW1)

/-- Example 2.5(5): `ℤ` is not positive, so `ℤ^{(-)}` does not preserve weak pullbacks. -/
theorem intValuedFunctor_not_preservesWeakPullbacks :
    ¬ PreservesWeakPullbacks (monoidValuedFunctor (ULift.{u} ℤ)) := by
  rw [monoidValuedFunctor_preservesWeakPullbacks_iff]
  rintro ⟨hpos, _⟩
  have h := hpos ⟨1⟩ ⟨-1⟩ (ULift.ext (by change (1 : ℤ) + (-1) = 0; omega))
  have h1 : (1 : ℤ) = 0 := congrArg ULift.down h.1
  omega

/-! ### Example 2.6: Explicit Barr Extensions -/

/-- Example 2.6(1): The Barr extension of the squaring functor `(-)^2` acts coordinatewise. -/
theorem barrRel_squareFunctor_iff {X Y : Type u} (r : SetRel X Y) (p : X × X) (q : Y × Y) :
    (p : squareFunctor.obj X) ~[barrRel squareFunctor.{u} r] (q : squareFunctor.obj Y) ↔
      p.1 ~[r] q.1 ∧ p.2 ~[r] q.2 := by
  refine (@mem_barrRel squareFunctor.{u} X Y r p q).trans ?_
  constructor
  · rintro ⟨⟨a, b⟩, h1, h2⟩
    have hp1 : a.1.1 = p.1 := congrArg Prod.fst h1
    have hp2 : b.1.1 = p.2 := congrArg Prod.snd h1
    have hq1 : a.1.2 = q.1 := congrArg Prod.fst h2
    have hq2 : b.1.2 = q.2 := congrArg Prod.snd h2
    exact ⟨hp1 ▸ hq1 ▸ a.2, hp2 ▸ hq2 ▸ b.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(⟨(p.1, q.1), h1⟩, ⟨(p.2, q.2), h2⟩), rfl, rfl⟩

/-- Example 2.6(2): The Barr extension of the powerset functor `𝒫` is the Egli–Milner extension. -/
theorem barrRel_powersetFunctor_iff {X Y : Type u} (r : SetRel X Y) (A : Set X) (B : Set Y) :
    (A : powersetFunctor.obj X) ~[barrRel powersetFunctor.{u} r] (B : powersetFunctor.obj Y) ↔
      (∀ x ∈ A, ∃ y ∈ B, x ~[r] y) ∧ (∀ y ∈ B, ∃ x ∈ A, x ~[r] y) := by
  rw [← powersetBarrExtension_eq_barrRel]
  change (B ⊆ r.image A ∧ A ⊆ r.preimage B) ↔ _
  simp only [Set.subset_def, SetRel.mem_image, SetRel.mem_preimage]
  exact and_comm

/-- Example 2.6(3): The Barr extension of `𝒟` (`PMF`) relates `μ, ν` iff they admit a coupling
on `r`. -/
theorem barrRel_distFunctor_iff {X Y : Type u} (r : SetRel X Y) (μ : PMF X) (ν : PMF Y) :
    (μ : distFunctor.obj X) ~[barrRel distFunctor.{u} r] (ν : distFunctor.obj Y) ↔
      ∃ ρ : PMF r, PMF.map (fun p : r ↦ p.1.1) ρ = μ ∧ PMF.map (fun p : r ↦ p.1.2) ρ = ν :=
  @mem_barrRel distFunctor.{u} X Y r μ ν

/-! ### Example 3.7 (`p:32`): Elementwise Bounded Functors (and `(-)^S` Counterexample/Repair) -/

/-- Helper: Any type with two distinct elements has cardinality at least `2`. -/
private lemma two_le_cardinal_mk_of_ne {α : Type u} {a b : α} (hab : a ≠ b) :
    (2 : Cardinal.{u}) ≤ Cardinal.mk α := by
  have h := Cardinal.mk_le_of_injective (f := fun c : ULift.{u} Bool ↦ if c.down then a else b)
    (fun ⟨c₁⟩ ⟨c₂⟩ h ↦ by cases c₁ <;> cases c₂ <;> simp_all [hab.symm])
  simpa using h

/-- Example 3.7(1): Every constant functor `S` is elementwise `2`-bounded. -/
theorem constFunctor_isElementwiseKBounded_two (S : Type u) :
    IsElementwiseKBounded (constFunctor S) (fun _ ↦ ULift.{u} Bool) := by
  refine ⟨fun _ ↦ two_le_cardinal_mk_of_ne (a := (⟨false⟩ : ULift.{u} Bool)) (b := ⟨true⟩)
    (by simp), fun X a ↦ ?_⟩
  refine ⟨∅, ⟨a, rfl⟩, fun x hsub ↦ ?_⟩
  exact hsub (show (x, (⟨false⟩ : ULift.{u} Bool)) ∈ ({x} : Set X) ×ˢ Set.univ from ⟨rfl, trivial⟩)

/-- Counterexample to the unrestricted `(S + 1)`-boundedness claim in Example 3.7(2)
(`main.tex:799-802`): for the infinite nonempty set `S = ULift ℕ`, `(-)^S` is *not* elementwise
`(S ⊕ PUnit)`-bounded because `|S| = |S + 1|`. -/
theorem expFunctor_not_elementwiseKBounded_option_of_infinite :
    ¬ IsElementwiseKBounded (expFunctor (ULift.{u} ℕ))
        (fun _ ↦ ULift.{u} ℕ ⊕ PUnit.{u + 1}) := by
  rintro ⟨_, hbdd⟩
  let g : ULift.{u} ℕ → PUnit.{u + 1} × (ULift.{u} ℕ ⊕ PUnit.{u + 1}) := fun ⟨n⟩ ↦
    match n with
    | 0 => (PUnit.unit, Sum.inr PUnit.unit)
    | k + 1 => (PUnit.unit, Sum.inl ⟨k⟩)
  obtain ⟨A, ⟨(h : ULift.{u} ℕ → A), hh⟩, hnot⟩ := hbdd PUnit.{u + 1} g
  apply hnot PUnit.unit
  rintro ⟨u, k⟩ ⟨_, _⟩
  cases u
  rcases k with ⟨⟨k⟩⟩ | ⟨⟩
  · have hEq : Subtype.val (h ⟨k + 1⟩) = (PUnit.unit, Sum.inl ⟨k⟩) := congrFun hh ⟨k + 1⟩
    rw [← hEq]
    exact (h ⟨k + 1⟩).2
  · have hEq : Subtype.val (h ⟨0⟩) = (PUnit.unit, Sum.inr PUnit.unit) := congrFun hh ⟨0⟩
    rw [← hEq]
    exact (h ⟨0⟩).2

/-- Sharp repair 1 of Example 3.7(2): for every *finite* nonempty set `S`, the exponentiable
functor `(-)^S` is elementwise `(S ⊕ PUnit)`-bounded. -/
theorem expFunctor_isElementwiseKBounded_option_of_finite (S : Type u) [Finite S] [Nonempty S] :
    IsElementwiseKBounded (expFunctor S) (fun _ ↦ S ⊕ PUnit.{u + 1}) := by
  refine ⟨fun _ ↦ two_le_cardinal_mk_of_ne (a := (Sum.inl (Classical.arbitrary S) :
    S ⊕ PUnit.{u + 1})) (b := Sum.inr PUnit.unit) (by simp), fun X g ↦ ?_⟩
  refine ⟨Set.range g, ⟨fun s ↦ ⟨g s, ⟨s, rfl⟩⟩, rfl⟩, fun x hsub ↦ ?_⟩
  have hex : ∀ k : S ⊕ PUnit.{u + 1}, ∃ s : S, g s = (x, k) :=
    fun k ↦ hsub ⟨rfl, trivial⟩
  choose φ hφ using hex
  have hinj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have := (hφ k₁).symm.trans (h ▸ hφ k₂)
    exact (Prod.mk.inj this).2
  cases nonempty_fintype S
  have hcard : Fintype.card (S ⊕ PUnit.{u + 1}) ≤ Fintype.card S :=
    Fintype.card_le_of_injective φ hinj
  simp at hcard

/-- Sharp repair 2 of Example 3.7(2): for *every* set `S` (finite or infinite), `(-)^S` is
elementwise bounded (specifically, elementwise `(Set S ⊕ PUnit)`-bounded). -/
theorem expFunctor_isElementwiseBounded (S : Type u) :
    IsElementwiseBounded (expFunctor S) := by
  refine ⟨fun _ ↦ Set S ⊕ PUnit.{u + 1},
    fun _ ↦ two_le_cardinal_mk_of_ne (a := (Sum.inl ∅ : Set S ⊕ PUnit.{u + 1}))
      (b := Sum.inr PUnit.unit) (by simp),
    fun X g ↦ ?_⟩
  refine ⟨Set.range g, ⟨fun s ↦ ⟨g s, ⟨s, rfl⟩⟩, rfl⟩, fun x hsub ↦ ?_⟩
  have hex : ∀ T : Set S, ∃ s : S, g s = (x, Sum.inl T) := fun T ↦ hsub ⟨rfl, trivial⟩
  choose φ hφ using hex
  have hinj : Function.Injective φ := fun T₁ T₂ h ↦ by
    have := (hφ T₁).symm.trans (h ▸ hφ T₂)
    exact Sum.inl.inj (Prod.mk.inj this).2
  have hle : Cardinal.mk (Set S) ≤ Cardinal.mk S := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set] at hle
  exact not_lt_of_ge hle (Cardinal.cantor (Cardinal.mk S))

/-- Example 3.7(3): Every functor `(-) + S` is elementwise `2`-bounded. -/
theorem sumConstFunctor_isElementwiseKBounded_two (S : Type u) :
    IsElementwiseKBounded (sumConstFunctor S) (fun _ ↦ ULift.{u} Bool) := by
  refine ⟨fun _ ↦ two_le_cardinal_mk_of_ne (a := (⟨false⟩ : ULift.{u} Bool)) (b := ⟨true⟩)
    (by simp), fun X (a : (X × ULift.{u} Bool) ⊕ S) ↦ ?_⟩
  rcases a with ⟨x₀, b₀⟩ | s
  · refine ⟨{(x₀, b₀)}, ⟨Sum.inl ⟨(x₀, b₀), rfl⟩, rfl⟩, fun x hsub ↦ ?_⟩
    have h1 : (x, ⟨false⟩) = (x₀, b₀) := hsub ⟨rfl, trivial⟩
    have h2 : (x, ⟨true⟩) = (x₀, b₀) := hsub ⟨rfl, trivial⟩
    have := (Prod.mk.inj (h1.trans h2.symm)).2
    simp at this
  · refine ⟨∅, ⟨Sum.inr s, rfl⟩, fun x hsub ↦ ?_⟩
    exact hsub (show (x, (⟨false⟩ : ULift.{u} Bool)) ∈ ({x} : Set X) ×ˢ Set.univ from
      ⟨rfl, trivial⟩)

/-- Example 3.7(4a): Every functor `A × (-)` preserves binary coproducts. -/
instance prodConstFunctor_preservesBinaryCoproducts (A : Type u) :
    PreservesColimitsOfShape (Discrete WalkingPair) (prodConstFunctor A) := by
  refine ⟨fun {K} ↦ ?_⟩
  let X := K.obj ⟨WalkingPair.left⟩
  let Y := K.obj ⟨WalkingPair.right⟩
  have : PreservesColimit (pair X Y) (prodConstFunctor A) := by
    refine preservesColimit_of_preserves_colimit_cocone (Types.binaryCoproductColimit X Y) ?_
    change IsColimit ((prodConstFunctor A).mapCocone (BinaryCofan.mk (↾Sum.inl) (↾Sum.inr)))
    refine (isColimitMapCoconeBinaryCofanEquiv (prodConstFunctor A)
      (↾Sum.inl) (↾Sum.inr)).symm ?_
    refine BinaryCofan.IsColimit.mk _ (fun f g ↦ ↾fun p ↦ match p.2 with
        | Sum.inl x => f (p.1, x)
        | Sum.inr y => g (p.1, y)) (fun _ _ ↦ typeHom_ext fun _ ↦ rfl)
      (fun _ _ ↦ typeHom_ext fun _ ↦ rfl)
      (fun f g m hm1 hm2 ↦ typeHom_ext fun (⟨a, xy⟩ : A × (X ⊕ Y)) ↦ by
        cases xy with
        | inl x => exact congrArg (fun k : (prodConstFunctor A).obj X ⟶ _ ↦ k (a, x)) hm1
        | inr y => exact congrArg (fun k : (prodConstFunctor A).obj Y ⟶ _ ↦ k (a, y)) hm2)
  exact preservesColimit_of_iso_diagram _ (diagramIsoPair K).symm

/-- Example 3.7(4b): The ultrafilter functor `𝒰` preserves binary coproducts (and is therefore
elementwise `2`-bounded despite not being accessible). -/
instance ultrafilterFunctor_preservesBinaryCoproducts :
    PreservesColimitsOfShape (Discrete WalkingPair) ultrafilterFunctor.{u} := by
  refine ⟨fun {K} ↦ ?_⟩
  let X := K.obj ⟨WalkingPair.left⟩
  let Y := K.obj ⟨WalkingPair.right⟩
  have : PreservesColimit (pair X Y) ultrafilterFunctor.{u} := by
    refine preservesColimit_of_preserves_colimit_cocone (Types.binaryCoproductColimit X Y) ?_
    change IsColimit (ultrafilterFunctor.{u}.mapCocone (BinaryCofan.mk (↾Sum.inl) (↾Sum.inr)))
    refine (isColimitMapCoconeBinaryCofanEquiv ultrafilterFunctor.{u}
      (↾Sum.inl) (↾Sum.inr)).symm ?_
    classical
    have hpart : (Set.range (Sum.inl : X → X ⊕ Y)) ∪
        (Set.range (Sum.inr : Y → X ⊕ Y)) = Set.univ := by
      ext z; cases z <;> simp
    have hdisj : Disjoint (Set.range (Sum.inl : X → X ⊕ Y))
        (Set.range (Sum.inr : Y → X ⊕ Y)) := by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, h⟩; cases h
    refine BinaryCofan.IsColimit.mk _ (fun f g ↦ ↾fun w : Ultrafilter (X ⊕ Y) ↦
        if h : Set.range (Sum.inl : X → X ⊕ Y) ∈ w then
          f (w.comap Sum.inl_injective h)
        else
          g (w.comap Sum.inr_injective (by
            have huniv : (Set.range Sum.inl ∪ Set.range Sum.inr : Set (X ⊕ Y)) ∈ w :=
              hpart.symm ▸ Filter.univ_mem
            exact (Ultrafilter.union_mem_iff.mp huniv).resolve_left h)))
      (fun f g ↦ typeHom_ext fun (u : Ultrafilter X) ↦ by
        have hinl : Set.range (Sum.inl : X → X ⊕ Y) ∈ Ultrafilter.map Sum.inl u := by
          change Sum.inl ⁻¹' Set.range Sum.inl ∈ u
          have hpre : Sum.inl ⁻¹' Set.range (Sum.inl : X → X ⊕ Y) = Set.univ := by ext x; simp
          rw [hpre]; exact Filter.univ_mem
        have hcomap : (Ultrafilter.map Sum.inl u).comap Sum.inl_injective hinl = u := by
          apply Ultrafilter.ext
          intro s
          rw [Ultrafilter.mem_comap, Ultrafilter.mem_map, Set.preimage_image_eq _ Sum.inl_injective]
        change (if h : Set.range Sum.inl ∈ Ultrafilter.map Sum.inl u then
          f ((Ultrafilter.map Sum.inl u).comap Sum.inl_injective h) else _) = f u
        simp only [hinl, ↓reduceDIte, hcomap])
      (fun f g ↦ typeHom_ext fun (v : Ultrafilter Y) ↦ by
        have hinr : Set.range (Sum.inr : Y → X ⊕ Y) ∈ Ultrafilter.map Sum.inr v := by
          change Sum.inr ⁻¹' Set.range Sum.inr ∈ v
          have hpre : Sum.inr ⁻¹' Set.range (Sum.inr : Y → X ⊕ Y) = Set.univ := by ext y; simp
          rw [hpre]; exact Filter.univ_mem
        have hnotinl : Set.range (Sum.inl : X → X ⊕ Y) ∉ Ultrafilter.map Sum.inr v := fun hinl ↦ by
          have hemp : (∅ : Set (X ⊕ Y)) ∈ Ultrafilter.map Sum.inr v := by
            rw [← hdisj.inter_eq]
            exact Filter.inter_mem hinl hinr
          exact Ultrafilter.empty_notMem hemp
        have hcomap : (Ultrafilter.map Sum.inr v).comap Sum.inr_injective hinr = v := by
          apply Ultrafilter.ext
          intro s
          rw [Ultrafilter.mem_comap, Ultrafilter.mem_map, Set.preimage_image_eq _ Sum.inr_injective]
        change (if h : Set.range Sum.inl ∈ Ultrafilter.map Sum.inr v then _ else
          g ((Ultrafilter.map Sum.inr v).comap Sum.inr_injective _)) = g v
        simp only [hnotinl, ↓reduceDIte, hcomap])
      (fun f g m hm1 hm2 ↦ typeHom_ext fun (w : Ultrafilter (X ⊕ Y)) ↦ by
        symm
        change (if h : Set.range Sum.inl ∈ w then _ else _) = m w
        split_ifs with h
        · have hw : Ultrafilter.map Sum.inl (w.comap Sum.inl_injective h) = w := by
            apply Ultrafilter.ext; intro s
            rw [Ultrafilter.mem_map, Ultrafilter.mem_comap]
            constructor
            · intro hs
              exact Filter.mem_of_superset hs (Set.image_preimage_subset _ _)
            · intro hs
              have hinter : s ∩ Set.range Sum.inl ∈ w := Filter.inter_mem hs h
              have hsub : s ∩ Set.range Sum.inl ⊆ Sum.inl '' (Sum.inl ⁻¹' s) := by
                rintro _ ⟨hz, x, rfl⟩; exact ⟨x, hz, rfl⟩
              exact Filter.mem_of_superset hinter hsub
          calc
            f (w.comap Sum.inl_injective h)
              = m (Ultrafilter.map Sum.inl (w.comap Sum.inl_injective h)) :=
                  (congrArg (fun k : ultrafilterFunctor.obj X ⟶ _ ↦
                    k (w.comap Sum.inl_injective h)) hm1).symm
            _ = m w := by rw [hw]
        · have hinr : Set.range (Sum.inr : Y → X ⊕ Y) ∈ w := by
            have huniv : (Set.range Sum.inl ∪ Set.range Sum.inr : Set (X ⊕ Y)) ∈ w :=
              hpart.symm ▸ Filter.univ_mem
            exact (Ultrafilter.union_mem_iff.mp huniv).resolve_left h
          have hw : Ultrafilter.map Sum.inr (w.comap Sum.inr_injective hinr) = w := by
            apply Ultrafilter.ext; intro s
            rw [Ultrafilter.mem_map, Ultrafilter.mem_comap]
            constructor
            · intro hs
              exact Filter.mem_of_superset hs (Set.image_preimage_subset _ _)
            · intro hs
              have hinter : s ∩ Set.range Sum.inr ∈ w := Filter.inter_mem hs hinr
              have hsub : s ∩ Set.range Sum.inr ⊆ Sum.inr '' (Sum.inr ⁻¹' s) := by
                rintro _ ⟨hz, y, rfl⟩; exact ⟨y, hz, rfl⟩
              exact Filter.mem_of_superset hinter hsub
          calc
            g (w.comap Sum.inr_injective hinr)
              = m (Ultrafilter.map Sum.inr (w.comap Sum.inr_injective hinr)) :=
                  (congrArg (fun k : ultrafilterFunctor.obj Y ⟶ _ ↦
                    k (w.comap Sum.inr_injective hinr)) hm2).symm
            _ = m w := by rw [hw])
  exact preservesColimit_of_iso_diagram _ (diagramIsoPair K).symm

/-! ### Example 3.9: Functors Failing Elementwise Boundedness -/

/-- Example 3.9(1): The powerset functor `𝒫` is not elementwise bounded. -/
theorem powersetFunctor_not_isElementwiseBounded :
    ¬ IsElementwiseBounded powersetFunctor.{u} := by
  intro hb
  obtain ⟨κ, _, hprop⟩ := exists_proper_subset_of_isElementwiseBounded hb
  obtain ⟨A, hA_ne, (B : Set A), hB⟩ := hprop (Set.univ : Set κ)
  apply hA_ne
  apply Set.eq_univ_iff_forall.mpr
  intro k
  have hk : k ∈ (Set.univ : Set κ) := trivial
  rw [← hB] at hk
  obtain ⟨⟨k', hk'⟩, _, rfl⟩ := hk
  exact hk'

/-- Example 3.9(2): The monotone neighbourhood functor `ℳ` is not elementwise bounded. -/
theorem monotoneNeighbFunctor_not_isElementwiseBounded :
    ¬ IsElementwiseBounded monotoneNeighbFunctor.{u} := by
  intro hb
  obtain ⟨κ, _, hprop⟩ := exists_proper_subset_of_isElementwiseBounded hb
  let U : MonotoneNeighb κ := ⟨{Set.univ}, fun _ _ hsub h ↦ Set.eq_univ_of_subset hsub h⟩
  obtain ⟨A, hA_ne, (V : MonotoneNeighb A), hV⟩ := hprop U
  have h1 : (Set.univ : Set κ) ∈ U.sets := rfl
  rw [← hV] at h1
  have h2 : A ∈ U.sets := by
    rw [← hV]
    change (Subtype.val : A → κ) ⁻¹' A ∈ V.sets
    have hpre : (Subtype.val : A → κ) ⁻¹' A = (Subtype.val : A → κ) ⁻¹' Set.univ := by
      ext x; simp
    rw [hpre]
    exact h1
  exact hA_ne h2

/-- Example 3.9(3): The neighbourhood functor `𝒩` is not elementwise bounded. -/
theorem neighbFunctor_not_isElementwiseBounded :
    ¬ IsElementwiseBounded neighbFunctor.{u} := by
  intro hb
  obtain ⟨κ, _, hprop⟩ := exists_proper_subset_of_isElementwiseBounded hb
  obtain ⟨A, hA_ne, (V : Set (Set A)), hV⟩ := hprop ({Set.univ} : Set (Set κ))
  have h1 : (Set.univ : Set κ) ∈ ({Set.univ} : Set (Set κ)) := rfl
  rw [← hV] at h1
  have h2 : A ∈ ({Set.univ} : Set (Set κ)) := by
    rw [← hV]
    change (Subtype.val : A → κ) ⁻¹' A ∈ V
    have hpre : (Subtype.val : A → κ) ⁻¹' A = (Subtype.val : A → κ) ⁻¹' Set.univ := by
      ext x; simp
    rw [hpre]
    exact h1
  exact hA_ne h2

/-- The filter functor `ℱ` is also not elementwise bounded. -/
theorem filterFunctor_not_isElementwiseBounded :
    ¬ IsElementwiseBounded filterFunctor.{u} := by
  intro hb
  obtain ⟨κ, _, hprop⟩ := exists_proper_subset_of_isElementwiseBounded hb
  obtain ⟨A, hA_ne, (V : Filter A), hV⟩ := hprop (⊤ : Filter κ)
  have hA_mem : A ∈ (⊤ : Filter κ) := by
    rw [← hV]
    change (Subtype.val : A → κ) ⁻¹' A ∈ V
    have hpre : (Subtype.val : A → κ) ⁻¹' A = Set.univ := by ext x; simp
    rw [hpre]
    exact Filter.univ_mem
  exact hA_ne (Filter.mem_top.mp hA_mem)

/-! ### Uniqueness, Multiplicity, and Non-Existence Corollaries (Sections 3–4) -/

/-- The `Box` extension of `ℱ` (Example 4.2(3)) is distinct from the Barr extension of `ℱ`
(confirming `main.tex:1192-1193` that `ℱ` preserves weak pullbacks yet admits multiple
extensions, clarifying the informal remark at `main.tex:1048`). -/
theorem filterBoxExtension_ne_barrExtension :
    filterBoxExtension.{u} ≠
      barrExtension filterFunctor.{u} filterFunctor_preservesWeakPullbacks := by
  intro hEq
  let r : SetRel PUnit.{u + 1} (ULift.{u} Bool) := Set.univ
  let a : filterFunctor.obj PUnit.{u + 1} := (pure PUnit.unit : Filter PUnit.{u + 1})
  let b : filterFunctor.obj (ULift.{u} Bool) := (pure ⟨false⟩ : Filter (ULift.{u} Bool))
  have hbarr : a ~[(barrExtension filterFunctor.{u}
      filterFunctor_preservesWeakPullbacks).mapRel r] b := by
    rw [barrExtension_mapRel, mem_barrRel]
    refine ⟨(pure ⟨(PUnit.unit, ⟨false⟩), trivial⟩ : Filter r), ?_, ?_⟩ <;>
      (apply Filter.ext; intro s; rfl)
  rw [← hEq] at hbarr
  have hbox := (filterBoxExtension_mapRel r (pure PUnit.unit) (pure ⟨false⟩)).mp hbarr
  have hmem := (hbox {⟨false⟩}).mp (by simp)
  obtain ⟨A, hA, hsub⟩ := hmem
  have hu : PUnit.unit ∈ A := hA
  have htrue : (⟨true⟩ : ULift.{u} Bool) ∈ r.image A := ⟨PUnit.unit, hu, trivial⟩
  have hcontra : (⟨true⟩ : ULift.{u} Bool) ∈ ({⟨false⟩} : Set (ULift.{u} Bool)) := hsub htrue
  simp at hcontra

/-- `𝒫_2` admits a unique relational extension (its Barr extension), illustrating the repair of
Example 2.5(2) and `main.tex:1048`. -/
theorem restrictedPowerset_two_unique_relExtension
    (E : RelExtension (restrictedPowersetFunctor.{u} 2)) :
    E = barrExtension (restrictedPowersetFunctor.{u} 2)
      restrictedPowerset_two_preservesWeakPullbacks :=
  eq_barrExtension_of_isAccessible_or_preservesBinaryCoproducts _
    (Or.inl inferInstance) restrictedPowerset_two_preservesWeakPullbacks E

/-- For `3 ≤ n`, `𝒫_n` admits no relational extension. -/
theorem restrictedPowerset_no_relExtension {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (RelExtension (restrictedPowersetFunctor.{u} n)) := by
  rw [← not_nonempty_iff]
  intro hne
  exact restrictedPowerset_not_preservesWeakPullbacks hn
    ((exists_relExtension_iff_of_isAccessible_or_preservesBinaryCoproducts _
      (Or.inl inferInstance)).mp hne)

/-- The ultrafilter functor `𝒰` admits a unique relational extension (its Barr extension), even
though `𝒰` is not accessible. -/
theorem ultrafilterFunctor_unique_relExtension (E : RelExtension ultrafilterFunctor.{u}) :
    E = barrExtension ultrafilterFunctor.{u} ultrafilterFunctor_preservesWeakPullbacks :=
  eq_barrExtension_of_isAccessible_or_preservesBinaryCoproducts _
    (Or.inr inferInstance) ultrafilterFunctor_preservesWeakPullbacks E

/-- The discrete distribution functor `𝒟` (`PMF`) admits a unique relational extension (its Barr
extension). -/
theorem distFunctor_unique_relExtension (E : RelExtension distFunctor.{u}) :
    E = barrExtension distFunctor.{u} distFunctor_preservesWeakPullbacks :=
  eq_barrExtension_of_isAccessible_or_preservesBinaryCoproducts _
    (Or.inl distFunctor_isAccessible) distFunctor_preservesWeakPullbacks E

/-- The finite powerset functor `𝒫_ω` admits a unique relational extension (its Barr extension). -/
theorem finPowersetFunctor_unique_relExtension (E : RelExtension finPowersetFunctor.{u}) :
    E = barrExtension finPowersetFunctor.{u} finPowersetFunctor_preservesWeakPullbacks :=
  eq_barrExtension_of_isAccessible_or_preservesBinaryCoproducts _
    (Or.inl inferInstance) finPowersetFunctor_preservesWeakPullbacks E

/-- The multiset functor `ℕ^{(-)}` admits a unique relational extension (its Barr extension). -/
theorem natValuedFunctor_unique_relExtension
    (E : RelExtension (monoidValuedFunctor (ULift.{u} ℕ))) :
    E = barrExtension (monoidValuedFunctor (ULift.{u} ℕ)) natValuedFunctor_preservesWeakPullbacks :=
  eq_barrExtension_of_isAccessible_or_preservesBinaryCoproducts _
    (Or.inl inferInstance) natValuedFunctor_preservesWeakPullbacks E

/-- The free abelian group functor `ℤ^{(-)}` admits no relational extension. -/
theorem intValuedFunctor_no_relExtension :
    IsEmpty (RelExtension (monoidValuedFunctor (ULift.{u} ℤ))) := by
  rw [← not_nonempty_iff]
  intro hne
  exact intValuedFunctor_not_preservesWeakPullbacks
    ((exists_relExtension_iff_of_isAccessible_or_preservesBinaryCoproducts _
      (Or.inl inferInstance)).mp hne)

/-- Section 2 (eq. (1)): For any regular cardinal `κ`, the `κ`-accessible subfunctor `F_κ` is
`κ`-accessible. -/
theorem cardinalPartFunctor_isCardinalAccessible (F : Type u ⥤ Type u) (κ : Cardinal.{u})
    [Fact κ.IsRegular] :
    (cardinalPartFunctor F κ).IsCardinalAccessible κ := by
  rw [isCardinalAccessible_iff_memFunctorImage]
  intro X ⟨a, A, hA, u, hu⟩
  have hA_univ : HasCardinalLT (Set.univ : Set A) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt] at hA ⊢
    simpa [Cardinal.mk_univ] using hA
  let e : (A : Type u) ⟶ (↑(Set.univ : Set A) : Type u) := ↾fun x ↦ ⟨x, trivial⟩
  have hu_mem : ∃ B : Set A, HasCardinalLT B κ ∧ memFunctorImage F B u := by
    refine ⟨Set.univ, hA_univ, F.map e u, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← F.map_comp]
    have hid : e ≫ ↾(Subtype.val : ↑(Set.univ : Set A) → A) = 𝟙 (A : Type u) :=
      typeHom_ext fun _ ↦ rfl
    rw [hid, F.map_id]; rfl
  exact ⟨A, hA, ⟨u, hu_mem⟩, Subtype.ext hu⟩

/-- The finitary part `F_ω` of any set functor `F` is accessible. -/
instance finitaryPartFunctor_isAccessible (F : Type u ⥤ Type u) :
    Functor.IsAccessible.{u} (finitaryPartFunctor F) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have := cardinalPartFunctor_isCardinalAccessible F Cardinal.aleph0.{u}
  exact Functor.isAccessible_of_isCardinalAccessible (finitaryPartFunctor F) Cardinal.aleph0.{u}

/-- The functor `(-)^3_2` is accessible (in fact finitary). -/
instance tripleAtMostTwoFunctor_isAccessible :
    Functor.IsAccessible.{u} tripleAtMostTwoFunctor.{u} := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have hacc : tripleAtMostTwoFunctor.{u}.IsCardinalAccessible Cardinal.aleph0.{u} := by
    rw [isCardinalAccessible_iff_memFunctorImage]
    intro X ⟨⟨x, y, z⟩, h⟩
    let A : Set X := {x, y, z}
    have hA_fin : Finite A :=
      ((Set.finite_singleton z).insert y |>.insert x).to_subtype
    have hA_lt : HasCardinalLT A Cardinal.aleph0.{u} :=
      hasCardinalLT_of_finite A Cardinal.aleph0.{u} le_rfl
    let x' : A := ⟨x, Or.inl rfl⟩
    let y' : A := ⟨y, Or.inr (Or.inl rfl)⟩
    let z' : A := ⟨z, Or.inr (Or.inr rfl)⟩
    have h' : x' = y' ∨ x' = z' ∨ y' = z' := by
      rcases h with hxy | hxz | hyz
      · exact Or.inl (Subtype.ext hxy)
      · exact Or.inr (Or.inl (Subtype.ext hxz))
      · exact Or.inr (Or.inr (Subtype.ext hyz))
    exact ⟨A, hA_lt, ⟨(x', y', z'), h'⟩, rfl⟩
  exact Functor.isAccessible_of_isCardinalAccessible tripleAtMostTwoFunctor.{u} Cardinal.aleph0.{u}

/-- Every polynomial functor admits a unique relational extension (its Barr extension). -/
theorem polynomialFunctor_unique_relExtension (I : Type u) (A B : I → Type u)
    (E : RelExtension (polynomialFunctor I A B)) :
    E = barrExtension (polynomialFunctor I A B) (polynomialFunctor_preservesWeakPullbacks I A B) :=
  eq_barrExtension_of_isAccessible_or_preservesBinaryCoproducts _
    (Or.inl (polynomialFunctor_isAccessible I A B))
    (polynomialFunctor_preservesWeakPullbacks I A B) E

/-- The finitary functor `(-)^3_2` admits no relational extension. -/
theorem tripleAtMostTwoFunctor_no_relExtension :
    IsEmpty (RelExtension tripleAtMostTwoFunctor.{u}) := by
  rw [← not_nonempty_iff]
  intro hne
  exact tripleAtMostTwoFunctor_not_preservesWeakPullbacks
    ((exists_relExtension_iff_of_isAccessible_or_preservesBinaryCoproducts _
      (Or.inl inferInstance)).mp hne)

/-- The finitary monotone neighbourhood functor `ℳ_ω` admits no relational extension. -/
theorem finitaryMonotoneNeighb_no_relExtension :
    IsEmpty (RelExtension (finitaryPartFunctor monotoneNeighbFunctor.{u})) := by
  rw [← not_nonempty_iff]
  intro hne
  exact finitaryMonotoneNeighb_not_preservesWeakPullbacks
    ((exists_relExtension_iff_of_isAccessible_or_preservesBinaryCoproducts _
      (Or.inl inferInstance)).mp hne)

/-- The finitary neighbourhood functor `𝒩_ω` admits no relational extension. -/
theorem finitaryNeighb_no_relExtension :
    IsEmpty (RelExtension (finitaryPartFunctor neighbFunctor.{u})) := by
  rw [← not_nonempty_iff]
  intro hne
  exact finitaryNeighb_not_preservesWeakPullbacks
    ((exists_relExtension_iff_of_isAccessible_or_preservesBinaryCoproducts _
      (Or.inl inferInstance)).mp hne)

end Papers.arxiv_2602_13144
