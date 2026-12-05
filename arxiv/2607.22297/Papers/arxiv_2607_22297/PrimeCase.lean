module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.AffineDirectionLine
public import Mathlib.LinearAlgebra.Prod
public import Papers.arxiv_2607_22297.ScatteredLinearSets
public import Papers.arxiv_2607_22297.SmallParameters

import PaperLib.LinearAlgebra.LinearSet.Basic
import PaperLib.LinearAlgebra.LinearSet.BlockingSet
import PaperLib.LinearAlgebra.LinearSet.Evasive
import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The Prime Case and Higher-Rank Scattered Obstructions (Section 8)

This module formalizes Section 8 (`\label{sec:prime}`) of Alderson (`arXiv:2607.22297v1`) under
standard Lean axioms:

1. **Conjecture `conj:m2` and conditional consequence**: using the canonical conjecture
   `Projectivization.PrimeFourSpaceDirectionLineConjecture` from
   `PaperLib.LinearAlgebra.LinearSet.AffineDirectionLine`, prove `(i) => (ii)`
   (`PrimeFourSpaceDirectionLineConjecture.additiveExtendable_of_isExtendable`) without redundant
   nondegeneracy assumptions, together with the unconditional `p = 2, 3` instances from
   `AffineDirectionLine` and `SmallParameters`.
2. **Remark `rem:graphcase` (two cases for a putative counterexample)**:
   * *Case 1 (`B` contains a line $\ell$)*: after linear change of coordinates to
     `(Fin 2 → F) × (Fin 2 → F)` sending `ℓ` to `((⊥ : Submodule F _).prod ⊤).projectivization`,
     `T` becomes the graph of a function `f : (Fin 2 → F) → (Fin 2 → F)`, lines disjoint from `ℓ`
     are projectivized graphs `LinearMap.graph A` of linear maps `A`, and `graph A` lies in
     `affineDirectionSet F (graph f)` iff `f - A` is non-injective on some affine line in every
     direction `v ≠ 0`.
   * *Case 2 (`B` contains no line)*: `B` is a `2`-blocking set containing no projective line, so
     Bose–Burton equality is excluded (`Nat.card F ^ 2 + Nat.card F + 2 ≤ B.ncard`), and
     projecting `T` along any `[u] ∈ B` via `(F ∙ u).mkQ` is injective on `T` and determines every
     projective direction in `ℙ F ((Fin 4 → F) ⧸ (F ∙ u))`.
3. **Closing remark on $k \ge 3$ and scattered rank bounds**: an elementary proof via
   `U ⊓ (c • U) = ⊥` (`c ∈ E \ F`) shows that every `1`-scattered `F`-subspace `U` of an
   `E`-vector space `V` (`1 < [E : F]`) satisfies `2 * Module.finrank F U ≤ Module.finrank F V`.
   Combined with `Projectivization.IsHScattered.finrank_le_finrank`, any `1`-scattered
   `F`-subspace `U ≤ Fin (2 * k) → E` has `2 * k ≤ finrank F U ≤ k * [E : F]`, which is
   strictly less than `(2 * k - 2) * [E : F]` when `3 ≤ k`; thus neither `U` nor `linearSet E U`
   can have cardinality `|E|^(2 * k - 2)`.

## Main declarations

* `PrimeFourSpaceDirectionLineConjecture.additiveExtendable_of_isExtendable`,
  `PrimeFourSpaceDirectionLineConjecture.isExtendable_iff_isAdditivelyExtendable`,
  `hasDirectionLineProperty_zmod_two_or_three`,
  `hasDirectionLineProperty_of_card_eq_two_or_three`,
  `isExtendable_iff_isAdditivelyExtendable_prime_two_or_three`
* `mem_affineDirectionSet_graph_iff`, `graph_projectivization_subset_affineDirectionSet_iff`,
  `disjoint_verticalLine_iff_exists_graph`, `exists_line_subset_affineDirectionSet_graph_iff`,
  `exists_linearEquiv_graph_of_line_subset_sdiff_affineDirectionSet`
* `isBlockingSet_sdiff_affineDirectionSet_of_no_line`,
  `card_add_two_le_of_isBlockingSet_two_no_line`,
  `ncard_quotient_proj_and_affineDirectionSet_eq_univ_of_no_line`
* `two_mul_finrank_le_finrank_of_isHScattered_one`,
  `finrank_le_mul_finrank_of_isHScattered_one_even`,
  `finrank_bounds_of_isHScattered_one_fin_two_mul`,
  `finrank_lt_transversal_rank_of_isHScattered_one`,
  `natCard_lt_pow_sub_two_of_isHScattered_one`,
  `ncard_linearSet_lt_pow_sub_two_of_isHScattered_one`,
  `not_isHScattered_one_of_natCard_eq_pow_sub_two`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Section `\label{sec:prime}`, Conjecture `\label{conj:m2}` and `p = 2, 3` instances:
  `PrimeFourSpaceDirectionLineConjecture.additiveExtendable_of_isExtendable`,
  `PrimeFourSpaceDirectionLineConjecture.isExtendable_iff_isAdditivelyExtendable`,
  `hasDirectionLineProperty_zmod_two_or_three`,
  `hasDirectionLineProperty_of_card_eq_two_or_three`,
  `isExtendable_iff_isAdditivelyExtendable_prime_two_or_three`.
* Remark `\label{rem:graphcase}`, Case 1:
  `mem_affineDirectionSet_graph_iff`, `graph_projectivization_subset_affineDirectionSet_iff`,
  `disjoint_verticalLine_iff_exists_graph`, `exists_line_subset_affineDirectionSet_graph_iff`,
  `exists_linearEquiv_graph_of_line_subset_sdiff_affineDirectionSet`.
* Remark `\label{rem:graphcase}`, Case 2:
  `isBlockingSet_sdiff_affineDirectionSet_of_no_line`,
  `card_add_two_le_of_isBlockingSet_two_no_line`,
  `ncard_quotient_proj_and_affineDirectionSet_eq_univ_of_no_line`.
* Closing remark on `m = 2, k ≥ 3`:
  `two_mul_finrank_le_finrank_of_isHScattered_one`,
  `finrank_le_mul_finrank_of_isHScattered_one_even`,
  `finrank_bounds_of_isHScattered_one_fin_two_mul`,
  `finrank_lt_transversal_rank_of_isHScattered_one`,
  `natCard_lt_pow_sub_two_of_isHScattered_one`,
  `ncard_linearSet_lt_pow_sub_two_of_isHScattered_one`,
  `not_isHScattered_one_of_natCard_eq_pow_sub_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. Conjecture `conj:m2` and Small Prime Cases ($p = 2, 3$) -/

section PrimeConjecture

/-- **Conjecture `conj:m2`, `(i) => (ii)`**: assuming `PrimeFourSpaceDirectionLineConjecture`,
every extendable additive `(n, 2, d)_{p^2/p}`-code (`p` prime) admits an additive extension. -/
theorem PrimeFourSpaceDirectionLineConjecture.additiveExtendable_of_isExtendable
    (hconj : Projectivization.PrimeFourSpaceDirectionLineConjecture)
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hp : (Nat.card F).Prime) (hFE : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 2 d C) :
    IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)) →
      IsAdditivelyExtendable F E n 2 d C := by
  intro hex
  have _ : Finite F := hC.finite_left
  have _ : Finite E := hC.finite_right
  have hdim : Module.finrank F (Fin (2 * Module.finrank F E) → F) = 4 := by
    rw [Module.finrank_fin_fun, hFE]
  have hdir := hconj.hasDirectionLineProperty hp hdim
  let ε := hC.encodingEquiv
  obtain ⟨T, hTcard, hTtrans⟩ := hex.exists_transversal_ncard_eq hC ε
  have hTcard2 : T.ncard = Nat.card F ^ 2 := by
    rwa [show 2 * Module.finrank F E - Module.finrank F E = 2 by omega] at hTcard
  obtain ⟨L, hLdim, hLsub⟩ := (Projectivization.hasDirectionLineProperty_iff.mp hdir).2 T hTcard2
  have hLdisj : Disjoint (L : Set (ℙ F (Fin (2 * Module.finrank F E) → F)))
      (fatPoints (dualSystem ε) d) :=
    (isTransversal_iff.mp hTtrans).mono_left hLsub
  have hLdim' : Module.finrank F L.submodule = 2 * Module.finrank F E - Module.finrank F E := by
    omega
  exact (isAdditivelyExtendable_iff_exists_disjoint_flat hC ε).mpr ⟨L, hLdim', hLdisj⟩

/-- Equivalence form of `conj:m2`: under `PrimeFourSpaceDirectionLineConjecture`, an additive
`(n, 2, d)_{p^2/p}`-code (`p` prime) is extendable if and only if it is additively extendable. -/
theorem PrimeFourSpaceDirectionLineConjecture.isExtendable_iff_isAdditivelyExtendable
    (hconj : Projectivization.PrimeFourSpaceDirectionLineConjecture)
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hp : (Nat.card F).Prime) (hFE : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 2 d C) :
    IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)) ↔
      IsAdditivelyExtendable F E n 2 d C :=
  ⟨PrimeFourSpaceDirectionLineConjecture.additiveExtendable_of_isExtendable hconj hp hFE hC,
    fun hadd ↦ hadd.isExtendable⟩

/-- Unconditional instances of `conj:m2`(i) for `p = 2` and `p = 3` (recording
`Projectivization.hasDirectionLineProperty_zmod_two_fin_four` from `AffineDirectionLine` and
`hasDirectionLineProperty_zmod_three_fin_four` from `SmallParameters`). -/
theorem hasDirectionLineProperty_zmod_two_or_three {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) :
    Projectivization.HasDirectionLineProperty (ZMod p) (Fin 4 → ZMod p) := by
  rcases hp with rfl | rfl
  · convert Projectivization.hasDirectionLineProperty_zmod_two_fin_four
  · convert hasDirectionLineProperty_zmod_three_fin_four

/-- General-field direction-line property for `4`-dimensional spaces over fields of order `2` or
`3` (from `SmallParameters`). -/
theorem hasDirectionLineProperty_of_card_eq_two_or_three {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hcard : Nat.card F = 2 ∨ Nat.card F = 3) (hdim : Module.finrank F V = 4) :
    Projectivization.HasDirectionLineProperty F V := by
  rcases hcard with h2 | h3
  · exact hasDirectionLineProperty_of_card_eq_two h2 hdim
  · exact hasDirectionLineProperty_of_card_eq_three h3 hdim

/-- Unconditional instances of `conj:m2`(ii) for `p = 2` and `p = 3` (from `SmallParameters`). -/
theorem isExtendable_iff_isAdditivelyExtendable_prime_two_or_three
    {F E : Type*} [Field F] [Field E] [Fintype E] [Algebra F E] [DecidableEq E]
    (hF : Nat.card F = 2 ∨ Nat.card F = 3) (hFE : Module.finrank F E = 2) {n d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n 2 d C) :
    IsExtendable (Fintype.card E) n 2 d (C : Set (Fin n → E)) ↔
      IsAdditivelyExtendable F E n 2 d C := by
  rcases hF with h2 | h3
  · exact isExtendable_iff_isAdditivelyExtendable_four_two h2 hFE hC
  · exact isExtendable_iff_isAdditivelyExtendable_nine_three h3 hFE hC

end PrimeConjecture

/-! ### 2. Remark `rem:graphcase` — Case 1 (Graph Reduction) and Case 2 (Line-Free Blocking) -/

section RemarkGraphCase

private lemma qSum_three (q : ℕ) : Projectivization.qSum q 3 = q ^ 2 + q + 1 := by
  rw [Projectivization.qSum_succ, Projectivization.qSum_succ, Projectivization.qSum_one]
  ring

private lemma mem_prod_vertical_iff {F : Type*} [Field F] {p : (Fin 2 → F) × (Fin 2 → F)} :
    p ∈ (⊥ : Submodule F (Fin 2 → F)).prod (⊤ : Submodule F (Fin 2 → F)) ↔ p.1 = 0 := by
  simp [Submodule.mem_prod]

private lemma finrank_graph_eq_two {F : Type*} [Field F] (A : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    Module.finrank F (LinearMap.graph A) = 2 := by
  have hinj : Function.Injective ((LinearMap.id : (Fin 2 → F) →ₗ[F] (Fin 2 → F)).prod A) :=
    fun _ _ h ↦ congrArg Prod.fst h
  rw [LinearMap.graph_eq_range_prod, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- Pointwise direction characterization on a function graph (`rem:graphcase`, Case 1): for
`f : (Fin 2 → F) → (Fin 2 → F)` and a linear map `A : (Fin 2 → F) →ₗ[F] (Fin 2 → F)`, the point
`[(v, A v)]` lies in `affineDirectionSet F {(x, f x)}` if and only if `f - A` identifies two
distinct points of some affine line in direction `v`. -/
theorem mem_affineDirectionSet_graph_iff {F : Type*} [Field F]
    (f : (Fin 2 → F) → (Fin 2 → F)) (A : (Fin 2 → F) →ₗ[F] (Fin 2 → F))
    {v : Fin 2 → F} (hv : v ≠ 0)
    (hvA : (v, A v) ≠ 0 := fun h ↦ hv (congrArg Prod.fst h)) :
    Projectivization.mk F (v, A v) hvA ∈
        Projectivization.affineDirectionSet F ((fun x : Fin 2 → F ↦ (x, f x)) '' Set.univ) ↔
      ∃ x y : Fin 2 → F, x ≠ y ∧ y - x ∈ F ∙ v ∧ f x - A x = f y - A y := by
  rw [Projectivization.mem_affineDirectionSet_iff]
  constructor
  · rintro ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, hne, hmk⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ hne hvA).mp hmk
    have hc1 : c • v = x - y := by simpa [Units.smul_def] using congrArg Prod.fst hc
    have hc2 : c • A v = f x - f y := by simpa [Units.smul_def] using congrArg Prod.snd hc
    refine ⟨x, y, fun hxy ↦ hne (by simp [hxy]), ?_, ?_⟩
    · rw [Submodule.mem_span_singleton]
      refine ⟨-(c : F), ?_⟩
      rw [neg_smul, ← Units.smul_def, hc1, neg_sub]
    · have hA : f x - f y = A x - A y := by
        calc
          f x - f y = c • A v := hc2.symm
          _ = A ((c : F) • v) := (map_smul A (c : F) v).symm
          _ = A (x - y) := by rw [← Units.smul_def, hc1]
          _ = A x - A y := map_sub A x y
      exact sub_eq_sub_iff_sub_eq_sub.mp hA
  · rintro ⟨x, y, hxy, hyx, hfa⟩
    rw [Submodule.mem_span_singleton] at hyx
    obtain ⟨r, hr⟩ := hyx
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr
      exact hxy (sub_eq_zero.mp hr.symm).symm
    have hdiff : (y, f y) - (x, f x) ≠ 0 :=
      fun h ↦ hxy (sub_eq_zero.mp (congrArg Prod.fst h)).symm
    refine ⟨(y, f y), ⟨y, Set.mem_univ y, rfl⟩, (x, f x), ⟨x, Set.mem_univ x, rfl⟩, hdiff, ?_⟩
    refine (Projectivization.mk_eq_mk_iff' F _ _ hdiff hvA).mpr ⟨r, ?_⟩
    have hfy : f y - f x = r • A v := by
      calc
        f y - f x = A y - A x := sub_eq_sub_iff_sub_eq_sub.mpr hfa.symm
        _ = A (y - x) := (map_sub A y x).symm
        _ = A (r • v) := by rw [hr]
        _ = r • A v := map_smul A r v
    exact Prod.ext hr hfy.symm

/-- Line direction characterization on a function graph (`rem:graphcase`, Case 1): the projective
line `ℙ(graph A)` is contained in `affineDirectionSet F {(x, f x)}` if and only if `f - A` is
non-injective on some affine line in every direction `v ≠ 0`. -/
theorem graph_projectivization_subset_affineDirectionSet_iff {F : Type*} [Field F]
    (f : (Fin 2 → F) → (Fin 2 → F)) (A : (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    (((LinearMap.graph A).projectivization :
        Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F))) :
          Set (ℙ F ((Fin 2 → F) × (Fin 2 → F)))) ⊆
        Projectivization.affineDirectionSet F ((fun x : Fin 2 → F ↦ (x, f x)) '' Set.univ) ↔
      ∀ v : Fin 2 → F, v ≠ 0 →
        ∃ x y : Fin 2 → F, x ≠ y ∧ y - x ∈ F ∙ v ∧ f x - A x = f y - A y := by
  constructor
  · intro hsub v hv
    have hvA : (v, A v) ≠ 0 := fun h ↦ hv (congrArg Prod.fst h)
    have hmem : Projectivization.mk F (v, A v) hvA ∈ (LinearMap.graph A).projectivization :=
      (Submodule.mk_mem_projectivization_iff (LinearMap.graph A) hvA).mpr rfl
    exact (mem_affineDirectionSet_graph_iff f A hv hvA).mp (hsub hmem)
  · intro hall P hP
    induction P using Projectivization.ind with | h w hw =>
    have hwG : w.2 = A w.1 :=
      (LinearMap.mem_graph_iff A w).mp
        ((Submodule.mk_mem_projectivization_iff (LinearMap.graph A) hw).mp hP)
    have hw1 : w.1 ≠ 0 := fun h0 ↦ hw (Prod.ext h0 (by simp [hwG, h0]))
    have hw1A : (w.1, A w.1) ≠ 0 := fun h ↦ hw1 (congrArg Prod.fst h)
    have hmk : Projectivization.mk F w hw = Projectivization.mk F (w.1, A w.1) hw1A :=
      (Projectivization.mk_eq_mk_iff' F w (w.1, A w.1) hw hw1A).mpr
        ⟨1, by rw [one_smul]; exact Prod.ext rfl hwG.symm⟩
    rw [hmk, mem_affineDirectionSet_graph_iff f A hw1]
    exact hall w.1 hw1

/-- Characterization of projective lines in `ℙ F ((Fin 2 → F) × (Fin 2 → F))` disjoint from the
vertical line `ℙ({0} × F^2)` as projectivized graphs of linear maps (`rem:graphcase`, Case 1). -/
theorem disjoint_verticalLine_iff_exists_graph {F : Type*} [Field F]
    (L : Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F))) :
    (Module.finrank F L.submodule = 2 ∧
      Disjoint (L : Set (ℙ F ((Fin 2 → F) × (Fin 2 → F))))
        ((((⊥ : Submodule F (Fin 2 → F)).prod
          (⊤ : Submodule F (Fin 2 → F))).projectivization :
            Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F))) :
              Set (ℙ F ((Fin 2 → F) × (Fin 2 → F))))) ↔
      ∃ A : (Fin 2 → F) →ₗ[F] (Fin 2 → F), L = (LinearMap.graph A).projectivization := by
  let ℓ₀ : Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F)) :=
    ((⊥ : Submodule F (Fin 2 → F)).prod (⊤ : Submodule F (Fin 2 → F))).projectivization
  have hℓ₀_sub : ℓ₀.submodule =
      (⊥ : Submodule F (Fin 2 → F)).prod (⊤ : Submodule F (Fin 2 → F)) :=
    Projectivization.Subspace.submodule.apply_symm_apply _
  constructor
  · rintro ⟨hLdim, hdisj⟩
    have hdisj_sub : Disjoint L.submodule ℓ₀.submodule :=
      Projectivization.Subspace.inf_eq_bot_iff_disjoint_submodule.mp
        (Projectivization.Subspace.coe_inter_eq_empty_iff.mp
          (Set.disjoint_iff_inter_eq_empty.mp hdisj))
    let g : L.submodule →ₗ[F] (Fin 2 → F) :=
      (LinearMap.fst F (Fin 2 → F) (Fin 2 → F)).comp L.submodule.subtype
    have hker : LinearMap.ker g = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hx1 : (x : (Fin 2 → F) × (Fin 2 → F)).1 = 0 := LinearMap.mem_ker.mp hx
      have hxℓ : (x : (Fin 2 → F) × (Fin 2 → F)) ∈ ℓ₀.submodule := by
        rw [hℓ₀_sub, mem_prod_vertical_iff]; exact hx1
      exact Subtype.ext (hdisj_sub.le_bot ⟨x.2, hxℓ⟩)
    have hinj : Function.Injective g := LinearMap.ker_eq_bot.mp hker
    have _ : FiniteDimensional F L.submodule := Module.finite_of_finrank_eq_succ hLdim
    have hsurj : Function.Surjective g := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq
        (by rw [LinearMap.finrank_range_of_inj hinj, hLdim, Module.finrank_fin_fun])
    have hbij : Function.Bijective (Prod.fst ∘ L.submodule.subtype) := by
      change Function.Bijective g
      exact ⟨hinj, hsurj⟩
    obtain ⟨A, hA⟩ := Submodule.exists_eq_graph hbij
    refine ⟨A, ?_⟩
    apply Projectivization.Subspace.submodule.injective
    rw [hA, Projectivization.Subspace.submodule.apply_symm_apply]
  · rintro ⟨A, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact finrank_graph_eq_two A
    · rw [Set.disjoint_left]
      intro P hPA hPℓ
      induction P using Projectivization.ind with | h w hw =>
      have hwA : w.2 = A w.1 := (LinearMap.mem_graph_iff A w).mp
        ((Submodule.mk_mem_projectivization_iff (LinearMap.graph A) hw).mp hPA)
      have hw1 : w.1 = 0 := mem_prod_vertical_iff.mp
        ((Submodule.mk_mem_projectivization_iff _ hw).mp hPℓ)
      exact hw (Prod.ext hw1 (by simp [hwA, hw1]))

/-- Equivalence form of Case 1 of `rem:graphcase` for any function
`f : (Fin 2 → F) → (Fin 2 → F)`: `affineDirectionSet F {(x, f x)}` contains a projective line
if and only if there exists a linear map `A` such that `f - A` is non-injective on some affine
line in every direction `v ≠ 0`. -/
theorem exists_line_subset_affineDirectionSet_graph_iff {F : Type*} [Field F]
    (f : (Fin 2 → F) → (Fin 2 → F)) :
    (∃ L : Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F)),
        Module.finrank F L.submodule = 2 ∧
          (L : Set (ℙ F ((Fin 2 → F) × (Fin 2 → F)))) ⊆
            Projectivization.affineDirectionSet F ((fun x : Fin 2 → F ↦ (x, f x)) '' Set.univ)) ↔
      ∃ A : (Fin 2 → F) →ₗ[F] (Fin 2 → F),
        ∀ v : Fin 2 → F, v ≠ 0 →
          ∃ x y : Fin 2 → F, x ≠ y ∧ y - x ∈ F ∙ v ∧ f x - A x = f y - A y := by
  let ℓ₀ : Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F)) :=
    ((⊥ : Submodule F (Fin 2 → F)).prod (⊤ : Submodule F (Fin 2 → F))).projectivization
  constructor
  · rintro ⟨L, hLdim, hLsub⟩
    have hdisj : Disjoint (L : Set (ℙ F ((Fin 2 → F) × (Fin 2 → F)))) (ℓ₀ : Set _) := by
      rw [Set.disjoint_left]
      intro P hPL hPℓ
      have hPdir := hLsub hPL
      induction P using Projectivization.ind with | h w hw =>
      have hw1 : w.1 = 0 := mem_prod_vertical_iff.mp
        ((Submodule.mk_mem_projectivization_iff _ hw).mp hPℓ)
      rw [Projectivization.mem_affineDirectionSet_iff] at hPdir
      obtain ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, hne, hmk⟩ := hPdir
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ hne hw).mp hmk
      have hxy : x = y := sub_eq_zero.mp (by
        have h1 : (x, f x).1 - (y, f y).1 = (c : F) • w.1 := by
          simpa [Units.smul_def] using (congrArg Prod.fst hc).symm
        simpa [hw1] using h1)
      exact hne (by simp [hxy])
    obtain ⟨A, rfl⟩ := (disjoint_verticalLine_iff_exists_graph L).mp ⟨hLdim, hdisj⟩
    exact ⟨A, (graph_projectivization_subset_affineDirectionSet_iff f A).mp hLsub⟩
  · rintro ⟨A, hA⟩
    refine ⟨(LinearMap.graph A).projectivization, ?_,
      (graph_projectivization_subset_affineDirectionSet_iff f A).mpr hA⟩
    rw [Projectivization.Subspace.submodule.apply_symm_apply]
    exact finrank_graph_eq_two A

private lemma exists_linearEquiv_line_eq_vertical {F : Type*} [Field F]
    {ℓ : Projectivization.Subspace F (Fin 4 → F)} (hℓ : Module.finrank F ℓ.submodule = 2) :
    ∃ e : (Fin 4 → F) ≃ₗ[F] (Fin 2 → F) × (Fin 2 → F),
      Submodule.map e.toLinearMap ℓ.submodule =
        (⊥ : Submodule F (Fin 2 → F)).prod (⊤ : Submodule F (Fin 2 → F)) := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl ℓ.submodule
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U ℓ.submodule
  rw [hU.symm.sup_eq_top, hU.symm.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun,
    hℓ, add_zero] at hsum
  have hUdim : Module.finrank F U = 2 := by omega
  let e1 : U ≃ₗ[F] (Fin 2 → F) := ((Module.finBasis F U).reindex (finCongr hUdim)).equivFun
  let e2 : ℓ.submodule ≃ₗ[F] (Fin 2 → F) :=
    ((Module.finBasis F ℓ.submodule).reindex (finCongr hℓ)).equivFun
  let e : (Fin 4 → F) ≃ₗ[F] (Fin 2 → F) × (Fin 2 → F) :=
    (Submodule.prodEquivOfIsCompl U ℓ.submodule hU.symm).symm.trans (e1.prodCongr e2)
  refine ⟨e, ?_⟩
  ext p
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_prod_vertical_iff]
  constructor
  · rintro ⟨v, hvℓ, rfl⟩
    have hv1 :=
      (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero U ℓ.submodule hU.symm).mpr hvℓ
    change e1 ((Submodule.prodEquivOfIsCompl U ℓ.submodule hU.symm).symm v).1 = 0
    rw [hv1, map_zero]
  · intro hp1
    let v : Fin 4 → F := e.symm p
    refine ⟨v, ?_, e.apply_symm_apply p⟩
    rw [← Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero U ℓ.submodule hU.symm]
    have hp1' : e1 ((Submodule.prodEquivOfIsCompl U ℓ.submodule hU.symm).symm v).1 = 0 := by
      simpa [e, v] using hp1
    exact e1.injective (hp1'.trans (map_zero e1).symm)

private lemma exists_eq_graph_of_ncard_disjoint_verticalLine {F : Type*} [Field F] [Finite F]
    {S : Set ((Fin 2 → F) × (Fin 2 → F))} (hS : S.ncard = Nat.card F ^ 2)
    (hdisj : Disjoint
      ((((⊥ : Submodule F (Fin 2 → F)).prod
        (⊤ : Submodule F (Fin 2 → F))).projectivization :
          Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F))) :
            Set (ℙ F ((Fin 2 → F) × (Fin 2 → F))))
      (Projectivization.affineDirectionSet F S)) :
    ∃ f : (Fin 2 → F) → (Fin 2 → F), S = (fun x : Fin 2 → F ↦ (x, f x)) '' Set.univ := by
  classical
  have hinj : Set.InjOn Prod.fst S := by
    intro p hp q hq hpq
    by_contra hne
    have hdiff : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hmem_v : Projectivization.mk F (p - q) hdiff ∈
        ((⊥ : Submodule F (Fin 2 → F)).prod (⊤ : Submodule F (Fin 2 → F))).projectivization := by
      rw [Submodule.mk_mem_projectivization_iff, mem_prod_vertical_iff]
      exact sub_eq_zero.mpr hpq
    have hmem_d : Projectivization.mk F (p - q) hdiff ∈ Projectivization.affineDirectionSet F S :=
      ⟨p, hp, q, hq, hdiff, rfl⟩
    exact (Set.disjoint_left.mp hdisj) hmem_v hmem_d
  let _ : Fintype F := Fintype.ofFinite F
  have himg_card : (Prod.fst '' S).ncard = Nat.card (Fin 2 → F) := by
    rw [hinj.ncard_image, hS, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin]
  have himg : Prod.fst '' S = Set.univ := by
    rw [← Set.ncard_univ] at himg_card
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) himg_card.ge
  have hex : ∀ x : Fin 2 → F, ∃ y : Fin 2 → F, (x, y) ∈ S := by
    intro x
    have hx : x ∈ Prod.fst '' S := himg ▸ Set.mem_univ x
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p.2, hp⟩
  refine ⟨fun x ↦ Classical.choose (hex x), ?_⟩
  ext p
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · intro hp
    refine ⟨p.1, ?_⟩
    have hspec : (p.1, Classical.choose (hex p.1)) ∈ S := Classical.choose_spec (hex p.1)
    have heq := hinj hspec hp rfl
    exact Prod.ext rfl (congrArg Prod.snd heq)
  · rintro ⟨x, rfl⟩
    exact Classical.choose_spec (hex x)

/-- **Remark `rem:graphcase`, Case 1**: if `T ⊆ Fin 4 → F` has size `|F|^2` and its complement
`B = univ \ D(T)` contains a projective line `ℓ`, then after a linear equivalence `e` sending `ℓ`
to `ℙ({0} × F^2)`, `e '' T` is the graph of a function `f : F^2 → F^2`, and `D(T)` contains no
line iff for every linear map `A : F^2 →ₗ[F] F^2`, `f - A` is injective on every affine line of
some parallel class `v ≠ 0`. -/
theorem exists_linearEquiv_graph_of_line_subset_sdiff_affineDirectionSet
    {F : Type*} [Field F] [Finite F] {T : Set (Fin 4 → F)} (hT : T.ncard = Nat.card F ^ 2)
    {ℓ : Projectivization.Subspace F (Fin 4 → F)} (hℓ : Module.finrank F ℓ.submodule = 2)
    (hℓB : (ℓ : Set (ℙ F (Fin 4 → F))) ⊆ Set.univ \ Projectivization.affineDirectionSet F T) :
    ∃ (e : (Fin 4 → F) ≃ₗ[F] (Fin 2 → F) × (Fin 2 → F)) (f : (Fin 2 → F) → (Fin 2 → F)),
      Submodule.map e.toLinearMap ℓ.submodule =
          (⊥ : Submodule F (Fin 2 → F)).prod (⊤ : Submodule F (Fin 2 → F)) ∧
        e '' T = (fun x : Fin 2 → F ↦ (x, f x)) '' Set.univ ∧
        ((∀ L : Projectivization.Subspace F (Fin 4 → F), Module.finrank F L.submodule = 2 →
            ¬ (L : Set (ℙ F (Fin 4 → F))) ⊆ Projectivization.affineDirectionSet F T) ↔
          ∀ A : (Fin 2 → F) →ₗ[F] (Fin 2 → F), ∃ v : Fin 2 → F, v ≠ 0 ∧
            ∀ x y : Fin 2 → F, x ≠ y → y - x ∈ F ∙ v → f x - A x ≠ f y - A y) := by
  obtain ⟨e, heℓ⟩ := exists_linearEquiv_line_eq_vertical hℓ
  let ℓ₀ : Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F)) :=
    ((⊥ : Submodule F (Fin 2 → F)).prod (⊤ : Submodule F (Fin 2 → F))).projectivization
  have hℓmap : Projectivization.Subspace.map e.toLinearMap e.injective ℓ = ℓ₀ := by
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule_map, heℓ,
      Projectivization.Subspace.submodule.apply_symm_apply]
  have hdisj : Disjoint (ℓ₀ : Set (ℙ F ((Fin 2 → F) × (Fin 2 → F))))
      (Projectivization.affineDirectionSet F (e '' T)) := by
    rw [← hℓmap, Projectivization.Subspace.coe_map,
      Projectivization.affineDirectionSet_image_linearEquiv, Set.disjoint_left]
    rintro _ ⟨P, hPℓ, rfl⟩ ⟨Q, hQD, hPQ⟩
    have hPeqQ : P = Q := (Projectivization.mapEquiv e).injective hPQ.symm
    exact (hℓB hPℓ).2 (hPeqQ ▸ hQD)
  have heT_card : (e '' T).ncard = Nat.card F ^ 2 := by
    rw [Set.ncard_image_of_injective T e.injective, hT]
  obtain ⟨f, hf⟩ := exists_eq_graph_of_ncard_disjoint_verticalLine heT_card hdisj
  refine ⟨e, f, heℓ, hf, ?_⟩
  have hline_equiv : (∃ L : Projectivization.Subspace F (Fin 4 → F),
        Module.finrank F L.submodule = 2 ∧
          (L : Set (ℙ F (Fin 4 → F))) ⊆ Projectivization.affineDirectionSet F T) ↔
      ∃ L' : Projectivization.Subspace F ((Fin 2 → F) × (Fin 2 → F)),
        Module.finrank F L'.submodule = 2 ∧
          (L' : Set (ℙ F ((Fin 2 → F) × (Fin 2 → F)))) ⊆
            Projectivization.affineDirectionSet F (e '' T) := by
    constructor
    · rintro ⟨L, hLdim, hLsub⟩
      refine ⟨Projectivization.Subspace.map e.toLinearMap e.injective L, ?_, ?_⟩
      · rw [Projectivization.Subspace.submodule_map, LinearEquiv.finrank_map_eq, hLdim]
      · rw [Projectivization.Subspace.coe_map,
          Projectivization.affineDirectionSet_image_linearEquiv]
        exact Set.image_mono hLsub
    · rintro ⟨L', hL'dim, hL'sub⟩
      refine ⟨Projectivization.Subspace.map e.symm.toLinearMap e.symm.injective L', ?_, ?_⟩
      · rw [Projectivization.Subspace.submodule_map, LinearEquiv.finrank_map_eq, hL'dim]
      · rw [Projectivization.Subspace.coe_map]
        rintro _ ⟨P, hPL', rfl⟩
        have hP := hL'sub hPL'
        rw [Projectivization.affineDirectionSet_image_linearEquiv] at hP
        obtain ⟨Q, hQD, hQP⟩ := hP
        have hQ : Projectivization.map e.symm.toLinearMap e.symm.injective P = Q := by
          change Projectivization.mapEquiv e.symm P = Q
          rw [← hQP]
          exact (Projectivization.mapEquiv e).symm_apply_apply Q
        exact hQ ▸ hQD
  rw [hf] at hline_equiv
  have hnot : (∀ L : Projectivization.Subspace F (Fin 4 → F), Module.finrank F L.submodule = 2 →
      ¬ (L : Set (ℙ F (Fin 4 → F))) ⊆ Projectivization.affineDirectionSet F T) ↔
      ¬ ∃ L : Projectivization.Subspace F (Fin 4 → F), Module.finrank F L.submodule = 2 ∧
        (L : Set (ℙ F (Fin 4 → F))) ⊆ Projectivization.affineDirectionSet F T := by
    push Not
    rfl
  rw [hnot, hline_equiv, exists_line_subset_affineDirectionSet_graph_iff]
  push Not
  rfl

/-- If no projective line is contained in `affineDirectionSet F T`, then
`Set.univ \ affineDirectionSet F T` is a `2`-blocking set (`rem:graphcase`). -/
theorem isBlockingSet_sdiff_affineDirectionSet_of_no_line
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {T : Set V}
    (hno : ∀ L : Projectivization.Subspace F V, Module.finrank F L.submodule = 2 →
      ¬ (L : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F T) :
    Projectivization.IsBlockingSet 2 (Set.univ \ Projectivization.affineDirectionSet F T) := by
  intro L hL
  obtain ⟨P, hPL, hPD⟩ := Set.not_subset.mp (hno L hL)
  exact ⟨P, hPL, Set.mem_univ P, hPD⟩

/-- **Remark `rem:graphcase`, Case 2 (blocking-set lower bound)**: any `2`-blocking set `B` in a
`4`-dimensional projective space `ℙ F V` over a finite field `F` that contains no full projective
line satisfies `|F|^2 + |F| + 2 ≤ |B|`, excluding equality in the Bose–Burton theorem. -/
theorem card_add_two_le_of_isBlockingSet_two_no_line
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : Module.finrank F V = 4) {B : Set (ℙ F V)} (hB : Projectivization.IsBlockingSet 2 B)
    (hno : ∀ L : Projectivization.Subspace F V, Module.finrank F L.submodule = 2 →
      ¬ (L : Set (ℙ F V)) ⊆ B) :
    Nat.card F ^ 2 + Nat.card F + 2 ≤ B.ncard := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (ℙ F V) := inferInstance
  have _ : Finite (Projectivization.Subspace F V) :=
    Finite.of_injective (SetLike.coe : _ → Set (ℙ F V)) SetLike.coe_injective
  have hbb := Projectivization.bose_burton_card_le (K := F) (V := V) (k := 2)
    (by omega) (by omega) hB
  rw [hV, show 4 - 2 + 1 = 3 by omega, qSum_three] at hbb
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hnt : B.Nontrivial := (Set.one_lt_ncard_iff_nontrivial).mp (by nlinarith)
  obtain ⟨P₁, hP1B, P₂, hP2B, hP12⟩ := hnt
  let L : Projectivization.Subspace F V := Projectivization.joinLine P₁ P₂
  have hLdim : Module.finrank F L.submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hP12
  obtain ⟨X, hXL, hXB⟩ := Set.not_subset.mp (hno L hLdim)
  have hLX : L ∈ Projectivization.linePencil X := ⟨hXL, hLdim⟩
  let Pset : Finset (Projectivization.Subspace F V) :=
    (Set.toFinite (Projectivization.linePencil X)).toFinset
  let f : Projectivization.Subspace F V → Finset (ℙ F V) := fun M ↦
    (Set.toFinite (((M : Set (ℙ F V)) \ {X}) ∩ B)).toFinset
  have hPset_card : Pset.card = Nat.card F ^ 2 + Nat.card F + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Projectivization.ncard_linePencil, hV,
      show 4 - 1 = 3 by omega, qSum_three]
  have hdisj : (Pset : Set (Projectivization.Subspace F V)).PairwiseDisjoint f := by
    intro M₁ hM1 M₂ hM2 hne
    change Disjoint (f M₁) (f M₂)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hq1' := (Set.Finite.mem_toFinset _).mp hq1
    have hq2' := (Set.Finite.mem_toFinset _).mp hq2
    exact Set.disjoint_left.mp (Projectivization.linePencil_pairwiseDisjoint X
      ((Set.Finite.mem_toFinset _).mp hM1) ((Set.Finite.mem_toFinset _).mp hM2) hne)
      hq1'.1 hq2'.1
  have hsubB : Pset.biUnion f ⊆ (Set.toFinite B).toFinset := by
    intro q hq
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, f] at hq ⊢
    rcases hq with ⟨_, _, _, hqB⟩
    exact hqB
  have hM_ge : ∀ M ∈ Pset, 1 ≤ (f M).card := by
    intro M hM
    have hMX : M ∈ Projectivization.linePencil X := (Set.Finite.mem_toFinset _).mp hM
    obtain ⟨q, hqM, hqB⟩ := Projectivization.isBlockingSet_iff.mp hB M hMX.2
    have hqX : q ≠ X := fun h ↦ hXB (h ▸ hqB)
    exact Finset.card_pos.mpr ⟨q, (Set.Finite.mem_toFinset _).mpr ⟨⟨hqM, hqX⟩, hqB⟩⟩
  have hL_ge : 2 ≤ (f L).card := by
    have hP1X : P₁ ≠ X := fun h ↦ hXB (h ▸ hP1B)
    have hP2X : P₂ ≠ X := fun h ↦ hXB (h ▸ hP2B)
    have hpair : {P₁, P₂} ⊆ f L := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(Set.Finite.mem_toFinset _).mpr
          ⟨⟨Projectivization.mem_joinLine_left P₁ P₂, hP1X⟩, hP1B⟩,
        (Set.Finite.mem_toFinset _).mpr
          ⟨⟨Projectivization.mem_joinLine_right P₁ P₂, hP2X⟩, hP2B⟩⟩
    simpa [Finset.card_pair hP12] using Finset.card_le_card hpair
  have hLPset : L ∈ Pset := (Set.Finite.mem_toFinset _).mpr hLX
  have hsum_ge : Nat.card F ^ 2 + Nat.card F + 2 ≤ ∑ M ∈ Pset, (f M).card := by
    rw [← Finset.add_sum_erase Pset (fun M ↦ (f M).card) hLPset]
    have hrest : (Pset.erase L).card ≤ ∑ M ∈ Pset.erase L, (f M).card := by
      calc
        (Pset.erase L).card = ∑ _M ∈ Pset.erase L, 1 := by simp
        _ ≤ ∑ M ∈ Pset.erase L, (f M).card :=
          Finset.sum_le_sum fun M hM ↦ hM_ge M (Finset.mem_of_mem_erase hM)
    have herase : (Pset.erase L).card = Nat.card F ^ 2 + Nat.card F := by
      rw [Finset.card_erase_of_mem hLPset, hPset_card]
      omega
    omega
  have hleB : ∑ M ∈ Pset, (f M).card ≤ B.ncard := by
    rw [← Finset.card_biUnion hdisj, Set.ncard_eq_toFinset_card B (Set.toFinite B)]
    exact Finset.card_le_card hsubB
  omega

/-- **Remark `rem:graphcase`, Case 2 (projection along an undetermined direction)**: when
`B = Set.univ \ D(T)` contains no projective line and `[u] ∈ B`, the quotient projection
`W.mkQ : (Fin 4 → F) →ₗ[F] ((Fin 4 → F) ⧸ (F ∙ u))` maps `T` injectively onto a set of
`|F|^2` points in a `3`-dimensional space determining every projective direction. -/
theorem ncard_quotient_proj_and_affineDirectionSet_eq_univ_of_no_line
    {F : Type*} [Field F] [Finite F] {T : Set (Fin 4 → F)} (hT : T.ncard = Nat.card F ^ 2)
    (hnoB : ∀ L : Projectivization.Subspace F (Fin 4 → F), Module.finrank F L.submodule = 2 →
      ¬ (L : Set (ℙ F (Fin 4 → F))) ⊆ Set.univ \ Projectivization.affineDirectionSet F T)
    {u : Fin 4 → F} (hu : u ≠ 0)
    (huB : Projectivization.mk F u hu ∈ Set.univ \ Projectivization.affineDirectionSet F T) :
    let W : Submodule F (Fin 4 → F) := F ∙ u
    T.Finite ∧ (W.mkQ '' T).Finite ∧
      Module.finrank F ((Fin 4 → F) ⧸ W) = 3 ∧
      Set.InjOn W.mkQ T ∧
      (W.mkQ '' T).ncard = Nat.card F ^ 2 ∧
      Projectivization.affineDirectionSet F (W.mkQ '' T) = Set.univ := by
  intro W
  have hTfin : T.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hT]; exact pow_ne_zero 2 Finite.card_pos.ne')
  have hWfin : (W.mkQ '' T).Finite := hTfin.image W.mkQ
  have hdimQ : Module.finrank F ((Fin 4 → F) ⧸ W) = 3 := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, finrank_span_singleton hu] at hsum
    omega
  have hinj : Set.InjOn W.mkQ T := by
    intro x hx y hy hxy
    by_contra hne
    have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hmem : x - y ∈ W := by
      rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub, hxy, sub_self]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hmk : Projectivization.mk F (x - y) hdiff = Projectivization.mk F u hu :=
      (Projectivization.mk_eq_mk_iff' F (x - y) u hdiff hu).mpr ⟨c, hc⟩
    exact huB.2 ⟨x, hx, y, hy, hdiff, hmk⟩
  have hcard : (W.mkQ '' T).ncard = Nat.card F ^ 2 := by
    rw [hinj.ncard_image, hT]
  have hmkQ_u : W.mkQ u = 0 :=
    LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact Submodule.mem_span_singleton_self u)
  have hdir : Projectivization.affineDirectionSet F (W.mkQ '' T) = Set.univ := by
    ext Q
    simp only [Set.mem_univ, iff_true]
    induction Q using Projectivization.ind with | h q hq =>
    obtain ⟨v, hvq⟩ := Submodule.mkQ_surjective W q
    have hvW : v ∉ W := fun hvW ↦ hq <| by
      rw [← hvq]
      exact LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hvW)
    have hv0 : v ≠ 0 := fun h ↦ hvW (h ▸ W.zero_mem)
    have hpv_ne : Projectivization.mk F v hv0 ≠ Projectivization.mk F u hu := by
      intro heq
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F v u hv0 hu).mp heq
      exact hvW (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
    let L : Projectivization.Subspace F (Fin 4 → F) :=
      Projectivization.joinLine (Projectivization.mk F u hu) (Projectivization.mk F v hv0)
    have hLdim : Module.finrank F L.submodule = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpv_ne.symm
    obtain ⟨R, hRL, hRB⟩ := Set.not_subset.mp (hnoB L hLdim)
    have hRD : R ∈ Projectivization.affineDirectionSet F T := by
      by_contra hnotD
      exact hRB ⟨Set.mem_univ R, hnotD⟩
    have hRP0 : R ≠ Projectivization.mk F u hu := fun h ↦ huB.2 (h ▸ hRD)
    obtain ⟨x, hx, y, hy, hxy, hmkR⟩ := (Projectivization.mem_affineDirectionSet_iff).mp hRD
    have hxyL : x - y ∈ L.submodule :=
      (Projectivization.Subspace.mem_submodule_iff L hxy).mpr (hmkR ▸ hRL)
    rw [Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk, Submodule.mem_sup] at hxyL
    obtain ⟨u₁, hu₁, v₁, hv₁, hsum⟩ := hxyL
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hsum
      have hmk_eq : R = Projectivization.mk F u hu :=
        hmkR.symm.trans ((Projectivization.mk_eq_mk_iff' F _ _ hxy hu).mpr ⟨a, hsum⟩)
      exact hRP0 hmk_eq
    have hmk_diff_eq : W.mkQ x - W.mkQ y = b • q := by
      rw [← map_sub, ← hsum, map_add, map_smul, map_smul, hmkQ_u, smul_zero, zero_add, hvq]
    have hmk_diff : W.mkQ x - W.mkQ y ≠ 0 := by
      rw [hmk_diff_eq]
      exact smul_ne_zero hb0 hq
    refine ⟨W.mkQ x, ⟨x, hx, rfl⟩, W.mkQ y, ⟨y, hy, rfl⟩, hmk_diff, ?_⟩
    exact (Projectivization.mk_eq_mk_iff' F _ _ hmk_diff hq).mpr ⟨b, hmk_diff_eq.symm⟩
  exact ⟨hTfin, hWfin, hdimQ, hinj, hcard, hdir⟩

end RemarkGraphCase

/-! ### 3. Scattered Rank Bounds for $k \ge 3$ (Closing Remark of Section 8) -/

section ScatteredRankBound

private lemma exists_notMem_range_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hEF : 1 < Module.finrank F E) : ∃ c : E, c ∉ Set.range (algebraMap F E) := by
  by_contra hall
  push Not at hall
  have hdim := (LinearEquiv.ofBijective (Algebra.linearMap F E)
    ⟨(algebraMap F E).injective, hall⟩).finrank_eq
  rw [Module.finrank_self] at hdim
  omega

/-- Elementary rank bound for `1`-scattered `F`-subspaces (`MR1772204`, closing remark of
Section 8): if `1 < [E : F]` and `U ≤ V` is `1`-scattered over `E`, then choosing `c ∈ E \ F`
gives `U ⊓ (c • U) = ⊥`, whence `2 * Module.finrank F U ≤ Module.finrank F V`. -/
theorem two_mul_finrank_le_finrank_of_isHScattered_one
    {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [FiniteDimensional F E] [FiniteDimensional E V]
    (hEF : 1 < Module.finrank F E) {U : Submodule F V}
    (hU : Projectivization.IsHScattered E 1 U) :
    2 * Module.finrank F U ≤ Module.finrank F V := by
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  obtain ⟨c, hc⟩ := exists_notMem_range_algebraMap hEF
  have hc0 : c ≠ 0 := fun h0 ↦ hc ⟨0, by rw [map_zero, h0]⟩
  let φ : V ≃ₗ[F] V :=
    { toFun := fun v ↦ c • v
      invFun := fun v ↦ c⁻¹ • v
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun a v ↦ by
        simp only [RingHom.id_apply, ← algebraMap_smul E a, smul_smul,
          mul_comm c (algebraMap F E a)]
      left_inv := fun v ↦ by simp [smul_smul, hc0]
      right_inv := fun v ↦ by simp [smul_smul, hc0] }
  let U' : Submodule F V := U.map φ.toLinearMap
  have hinf : U ⊓ U' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    by_contra hw0
    obtain ⟨hwU, hwU'⟩ := hw
    obtain ⟨u, huU, hwu⟩ := Submodule.mem_map.mp hwU'
    have hcu : c • u = w := hwu
    have hu0 : u ≠ 0 := fun h0 ↦ hw0 (by rw [← hcu, h0, smul_zero])
    let L : Submodule E V := E ∙ u
    have hLdim : Module.finrank E L = 1 := finrank_span_singleton hu0
    let I : Submodule F V := (L.restrictScalars F) ⊓ U
    have _ : Module.Finite F I := hU.finite_inf hLdim
    have hI_le : Module.finrank F I ≤ 1 := hU.finrank_inf_le hLdim
    let uI : I := ⟨u, Submodule.mem_span_singleton_self u, huU⟩
    let wI : I := ⟨w, hcu ▸ Submodule.smul_mem L c (Submodule.mem_span_singleton_self u), hwU⟩
    have huI0 : uI ≠ 0 := fun h0 ↦ hu0 (congrArg Subtype.val h0)
    have hspan_top : F ∙ uI = ⊤ := Submodule.eq_top_of_finrank_eq <| le_antisymm
      (Submodule.finrank_le _) (hI_le.trans (finrank_span_singleton huI0).ge)
    obtain ⟨a, ha⟩ :=
      Submodule.mem_span_singleton.mp (hspan_top ▸ Submodule.mem_top : wI ∈ F ∙ uI)
    have hau : a • u = c • u := (congrArg Subtype.val ha).trans hcu.symm
    have hdiff0 : (c - algebraMap F E a) • u = 0 := by
      rw [sub_smul, algebraMap_smul E a u, hau, sub_self]
    have hc_eq : c = algebraMap F E a :=
      sub_eq_zero.mp ((smul_eq_zero.mp hdiff0).resolve_right hu0)
    exact hc ⟨a, hc_eq.symm⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have hU'dim : Module.finrank F U' = Module.finrank F U := LinearEquiv.finrank_map_eq φ U
  have hsup_le : Module.finrank F ↥(U ⊔ U') ≤ Module.finrank F V := Submodule.finrank_le _
  rw [hinf, finrank_bot, add_zero, hU'dim] at hgrass
  omega

/-- Maximum rank `k * [E : F]` for a `1`-scattered `F`-subspace of a `2k`-dimensional `E`-space
when `1 < [E : F]` (Blokhuis–Lavrauw rank bound for `1`-scattered subspaces). -/
theorem finrank_le_mul_finrank_of_isHScattered_one_even
    {F E V : Type*} [Field F] [Field E] [Algebra F E] [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] [FiniteDimensional F E] [FiniteDimensional E V]
    (hEF : 1 < Module.finrank F E) {k : ℕ} (hdim : Module.finrank E V = 2 * k)
    {U : Submodule F V} (hU : Projectivization.IsHScattered E 1 U) :
    Module.finrank F U ≤ k * Module.finrank F E := by
  have hle := two_mul_finrank_le_finrank_of_isHScattered_one hEF hU
  have hmul := Module.finrank_mul_finrank F E V
  rw [hdim, show Module.finrank F E * (2 * k) = 2 * (k * Module.finrank F E) by ring] at hmul
  omega

/-- Combined rank window for a `1`-scattered `F`-subspace `U ≤ Fin (2 * k) → E` when
`1 < [E : F]`: `2 * k ≤ Module.finrank F U ≤ k * Module.finrank F E` (via
`Projectivization.IsHScattered.finrank_le_finrank` and
`finrank_le_mul_finrank_of_isHScattered_one_even`). -/
theorem finrank_bounds_of_isHScattered_one_fin_two_mul
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hEF : 1 < Module.finrank F E) {k : ℕ} {U : Submodule F (Fin (2 * k) → E)}
    (hU : Projectivization.IsHScattered E 1 U) :
    2 * k ≤ Module.finrank F U ∧ Module.finrank F U ≤ k * Module.finrank F E := by
  have _ : FiniteDimensional F (Fin (2 * k) → E) := Module.Finite.trans E (Fin (2 * k) → E)
  have _ : Module.Finite F U := inferInstance
  have hlo : 2 * k ≤ Module.finrank F U := by
    simpa [Module.finrank_fin_fun] using hU.finrank_le_finrank
  have hhi : Module.finrank F U ≤ k * Module.finrank F E :=
    finrank_le_mul_finrank_of_isHScattered_one_even hEF (by rw [Module.finrank_fin_fun]) hU
  exact ⟨hlo, hhi⟩

/-- Rank gap for `k ≥ 3` (closing remark of Section 8): when `3 ≤ k` and `1 < [E : F]`, the
`F`-rank of any `1`-scattered `F`-subspace `U ≤ Fin (2 * k) → E` is strictly below the
transversal rank `(2 * k - 2) * [E : F]`. -/
theorem finrank_lt_transversal_rank_of_isHScattered_one
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hEF : 1 < Module.finrank F E) {k : ℕ} (hk : 3 ≤ k) {U : Submodule F (Fin (2 * k) → E)}
    (hU : Projectivization.IsHScattered E 1 U) :
    k * Module.finrank F E < (2 * k - 2) * Module.finrank F E ∧
      Module.finrank F U < (2 * k - 2) * Module.finrank F E := by
  have hk2 : k < 2 * k - 2 := by omega
  have hgap : k * Module.finrank F E < (2 * k - 2) * Module.finrank F E :=
    Nat.mul_lt_mul_of_pos_right hk2 (by omega)
  have hhi := (finrank_bounds_of_isHScattered_one_fin_two_mul hEF hU).2
  exact ⟨hgap, lt_of_le_of_lt hhi hgap⟩

/-- When `3 ≤ k` and `1 < [E : F]`, every `1`-scattered `F`-subspace `U ≤ Fin (2 * k) → E` has
strictly fewer than `|E|^(2 * k - 2)` vectors. -/
theorem natCard_lt_pow_sub_two_of_isHScattered_one
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]
    (hEF : 1 < Module.finrank F E) {k : ℕ} (hk : 3 ≤ k) {U : Submodule F (Fin (2 * k) → E)}
    (hU : Projectivization.IsHScattered E 1 U) :
    Nat.card U < Nat.card E ^ (2 * k - 2) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hlt := (finrank_lt_transversal_rank_of_isHScattered_one hEF hk hU).2
  rw [Module.natCard_eq_pow_finrank (K := F) (V := U),
    Module.natCard_eq_pow_finrank (K := F) (V := E), ← pow_mul, mul_comm (Module.finrank F E)]
  exact Nat.pow_lt_pow_right Finite.one_lt_card hlt

/-- When `3 ≤ k` and `1 < [E : F]`, the linear set `linearSet E U` of any `1`-scattered
`F`-subspace `U ≤ Fin (2 * k) → E` has strictly fewer than `|E|^(2 * k - 2)` projective points. -/
theorem ncard_linearSet_lt_pow_sub_two_of_isHScattered_one
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]
    (hEF : 1 < Module.finrank F E) {k : ℕ} (hk : 3 ≤ k) {U : Submodule F (Fin (2 * k) → E)}
    (hU : Projectivization.IsHScattered E 1 U) :
    (Projectivization.linearSet E U).ncard < Nat.card E ^ (2 * k - 2) := by
  have _ : Finite (Fin (2 * k) → E) := Module.finite_of_finite E
  have hmul := Projectivization.mul_ncard_linearSet_le (E := E) U
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h1 : 1 ≤ Nat.card F - 1 := by omega
  have hle : (Projectivization.linearSet E U).ncard ≤ Nat.card F ^ Module.finrank F U - 1 :=
    (Nat.le_mul_of_pos_left _ h1).trans hmul
  have hU_lt : Nat.card U < Nat.card E ^ (2 * k - 2) :=
    natCard_lt_pow_sub_two_of_isHScattered_one hEF hk hU
  rw [Module.natCard_eq_pow_finrank (K := F) (V := U)] at hU_lt
  have hpos : 0 < Nat.card F ^ Module.finrank F U := pow_pos Finite.card_pos _
  omega

/-- No `1`-scattered `F`-subspace `U ≤ Fin (2 * k) → E` can have cardinality `|E|^(2 * k - 2)`
when `k ≥ 3` and `1 < [E : F]`. -/
theorem not_isHScattered_one_of_natCard_eq_pow_sub_two
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]
    (hEF : 1 < Module.finrank F E) {k : ℕ} (hk : 3 ≤ k) {U : Submodule F (Fin (2 * k) → E)}
    (hcard : Nat.card U = Nat.card E ^ (2 * k - 2)) :
    ¬ Projectivization.IsHScattered E 1 U := by
  intro hU
  have hlt := natCard_lt_pow_sub_two_of_isHScattered_one hEF hk hU
  omega

end ScatteredRankBound

end Papers.arxiv_2607_22297
