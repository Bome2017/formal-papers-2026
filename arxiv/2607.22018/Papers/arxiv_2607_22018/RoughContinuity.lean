module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Mandal, Lakshmi Kanta Dey,
   Pratikshan Mondal, "Unlocking novel topological structures via rough families",
   arXiv:2607.22018, https://arxiv.org/abs/2607.22018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2607_22018.RoughClosure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Rough Continuity and Rough Homeomorphisms

This module formalizes Section 3 of Sourav Mandal, Lakshmi Kanta Dey, and Pratikshan Mondal,
*Unlocking Novel Topological Structures via Rough Families* (`arXiv:2607.22018`), in Lean with
standard axioms.

## Main declarations

- `IsRoughContinuous`, `isRoughContinuous_iff_isRoughClosed_preimage`: rough continuity with
  roughness $(\mathscr{F}, \mathscr{L})$ via preimages of $\mathscr{L}$-open and
  $\mathscr{L}$-closed sets.
- `ratIndicatorReal`, `example5CodomainRoughFamily`, `example5DomainRoughFamily`: concrete witnesses
  on Euclidean $\mathbb{R}$ separating $(\mathscr{F}, \mathscr{L})$-continuity from ordinary
  continuity in both directions.
- `IsRoughContinuous.continuous_of_right_bot`, `Continuous.isRoughContinuous_left_bot`,
  `isRoughContinuous_bot_bot_iff`, `IsRoughContinuous.mono`: comparison with singleton rough
  families $\mathscr{F}^\#, \mathscr{L}^\#$, homeomorphism criteria for open/closed bijections, and
  monotonicity in the rough families.
- `counterexample_thm3_3_i`, `counterexample_thm3_3_ii`,
  `IsRoughContinuous.eventually_apply_mem_of_isRoughSeqLim`,
  `IsRoughContinuous.isRoughSeqLim_comp_of_isOpen_of_trans`,
  `IsRoughContinuous.image_roughClosure_subset_of_isOpen_of_trans`,
  `Continuous.isRoughSeqLim_comp_of_image_subset`,
  `Continuous.image_roughClosure_subset_of_image_subset`: counterexamples and sharp repaired
  preservation theorems for rough sequential convergence and rough closures.
- `IsRoughHomeomorph`, `RoughHomeomorph`, `AreRoughHomeomorphic`, `symmIccRealRoughFamily`,
  `symmIccSorgenfreyRoughFamily`, `example6RoughHomeomorph`: unbundled and bundled rough
  homeomorphisms, equivalence with ordinary homeomorphisms at $(\bot, \bot)$, and an explicit rough
  homeomorphism $x \mapsto -x$ between Euclidean $\mathbb{R}$ and `SorgenfreyLine`.

## Source correspondence

- Section 3, Def. 3.1: `IsRoughContinuous`, `isRoughContinuous_def`,
  `isRoughContinuous_iff`, `IsRoughContinuous.preimage_isRoughOpen`, `isRoughContinuous_id`,
  `IsRoughContinuous.comp`, `isRoughContinuous_const`,
  `isRoughContinuous_iff_isRoughClosed_preimage`, `IsRoughContinuous.preimage_isRoughClosed`.
- Section 3, Ex. 5(i)–(ii): `ratIndicatorReal`, `ratIndicatorReal_of_mem_rat`,
  `ratIndicatorReal_of_notMem_rat`, `example5CodomainRoughFamily`,
  `example5CodomainRoughFamily_def`, `example5CodomainRoughFamily_apply`,
  `preimage_ratIndicatorReal_Ioo`, `not_isOpen_range_rat_real`, `not_continuous_ratIndicatorReal`,
  `isRoughContinuous_ratIndicatorReal`, `example5_i_roughContinuous_not_continuous`,
  `example5DomainRoughFamily`, `example5DomainRoughFamily_def`, `example5DomainRoughFamily_apply`,
  `isRoughOpen_example5DomainRoughFamily_iff`, `isRoughOpen_bot_Ioo_two_three`,
  `not_isRoughOpen_example5DomainRoughFamily_Ioo_two_three`, `not_isRoughContinuous_example5_id`,
  `example5_ii_continuous_not_roughContinuous`.
- Section 3, Thm. 3.1, Cor. 2(i)–(ii), Thm. 3.2:
  `IsRoughContinuous.continuous_of_right_bot`, `Continuous.isRoughContinuous_left_bot`,
  `isRoughContinuous_bot_bot_iff`, `isRoughOpen_realIooRoughFamily_iff`,
  `counterexample_cor2_i_bool_top`, `counterexample_cor2_i_real_bool`,
  `forall_isRoughContinuous_right_bot_iff_eq_bot`, `forall_isRoughContinuous_left_bot_iff_eq_bot`,
  `IsRoughContinuous.isHomeomorph_of_isOpenMap_bijective`,
  `IsRoughContinuous.homeomorphOfIsOpenMapBijective`,
  `IsRoughContinuous.isHomeomorph_of_isClosedMap_bijective`,
  `IsRoughContinuous.homeomorphOfIsClosedMapBijective`, `IsRoughContinuous.mono`.
- Section 3, Thm. 3.3: `unitIccRoughFamily`, `unitIccRoughFamily_def`, `unitIccRoughFamily_apply`,
  `isRoughOpen_unitIccRoughFamily_iff`, `thm3_3CounterexampleMap`, `thm3_3CounterexampleMap_zero`,
  `thm3_3CounterexampleMap_of_ne`, `isRoughContinuous_thm3_3CounterexampleMap`,
  `thm3_3CounterexampleSeq`, `counterexample_thm3_3_i`, `counterexample_thm3_3_ii`,
  `IsRoughContinuous.idealLim_mem_preimage_of_isRoughOpen`,
  `IsRoughContinuous.eventually_apply_mem_of_isRoughSeqLim`,
  `IsRoughContinuous.nonempty_inter_image_of_mem_roughClosure`,
  `isRoughOpen_apply_of_isOpen_of_trans`,
  `IsRoughContinuous.isRoughSeqLim_comp_of_isOpen_of_trans`,
  `IsRoughContinuous.image_roughClosure_subset_of_isOpen_of_trans`,
  `sorgenfreyFloorIcoRoughFamily`, `sorgenfreyFloorIcoRoughFamily_apply`,
  `nonvacuous_thm3_3_trans_open_sorgenfrey`,
  `Continuous.isRoughContinuous_of_image_subset`,
  `Continuous.isRoughSeqLim_comp_of_image_subset`,
  `Continuous.image_roughClosure_subset_of_image_subset`.
- Section 3, Def. 3.2, Ex. 6: `IsRoughHomeomorph`, `isRoughHomeomorph_def`,
  `isRoughHomeomorph_iff`, `isRoughHomeomorph_iff_bijective_and_image_isRoughOpen`,
  `RoughHomeomorph`, `RoughHomeomorph.toEquiv_injective`, `RoughHomeomorph.instEquivLike`,
  `RoughHomeomorph.ext`, `RoughHomeomorph.refl`, `RoughHomeomorph.symm`, `RoughHomeomorph.trans`,
  `RoughHomeomorph.refl_apply`, `RoughHomeomorph.trans_apply`, `RoughHomeomorph.symm_symm`,
  `RoughHomeomorph.apply_symm_apply`, `RoughHomeomorph.symm_apply_apply`,
  `RoughHomeomorph.image_eq_preimage_symm`, `RoughHomeomorph.preimage_isRoughOpen_iff`,
  `RoughHomeomorph.image_isRoughOpen_iff`, `RoughHomeomorph.preimage_isRoughClosed_iff`,
  `RoughHomeomorph.image_isRoughClosed_iff`, `RoughHomeomorph.isRoughHomeomorph`,
  `IsRoughHomeomorph.roughHomeomorph`, `isRoughHomeomorph_bot_bot_iff`,
  `RoughHomeomorph.equivHomeomorphBot`, `counterexample_roughHomeomorph_iff_homeomorph_bool_top`,
  `AreRoughHomeomorphic`, `areRoughHomeomorphic_def`, `areRoughHomeomorphic_iff`,
  `AreRoughHomeomorphic.refl`, `AreRoughHomeomorphic.symm`, `AreRoughHomeomorphic.trans`,
  `areRoughHomeomorphic_bot_bot_iff`, `isEmpty_homeomorph_real_sorgenfreyLine`,
  `not_nonempty_homeomorph_real_sorgenfreyLine`, `symmIccRealRoughFamily`,
  `symmIccRealRoughFamily_def`, `symmIccRealRoughFamily_apply`, `symmIccRealRoughFamily_eq_ite`,
  `symmIccSorgenfreyRoughFamily`, `symmIccSorgenfreyRoughFamily_def`,
  `symmIccSorgenfreyRoughFamily_apply`, `isRoughOpen_symmIccSorgenfreyRoughFamily_iff`,
  `isRoughOpen_symmIccRealRoughFamily_iff`, `isRoughOpen_symmIccSorgenfrey_iff_preimage_ofReal`,
  `example6RoughHomeomorph`, `example6RoughHomeomorph_apply`,
  `example6RoughHomeomorph_symm_apply`, `areRoughHomeomorphic_real_sorgenfreyLine`,
  `example6_roughHomeomorphic_not_homeomorphic`.

## Formalization Notes

- **Corollary 2(i) (`⟹` direction)**: On fixed spaces $(X, Y)$, equivalence between
  $(\mathscr{F}, \mathscr{L})$-continuity and ordinary continuity for all maps $f : X \to Y$ does
  not force $\mathscr{F} = \mathscr{F}^\#$ and $\mathscr{L} = \mathscr{L}^\#$, even on $T_1$ metric
  spaces: see `counterexample_cor2_i_bool_top` (discrete `Bool → Bool` with $\mathscr{F} =
  \mathscr{L} = \top$) and `counterexample_cor2_i_real_bool` (connected Euclidean $\mathbb{R} \to
  \mathrm{Bool}$ with $F_x = (x - 1, x + 1) \neq \{x\}$ and $\mathscr{L} = \bot$). Quantifying
  universally over target or source spaces on $T_1$ carriers recovers $\mathscr{F} = \bot$ and
  $\mathscr{L} = \bot$ (`forall_isRoughContinuous_right_bot_iff_eq_bot`,
  `forall_isRoughContinuous_left_bot_iff_eq_bot`).
- **Theorem 3.3(i)–(ii)**: $(\mathscr{F}, \mathscr{L})$-continuity controls preimages of
  $\mathscr{L}$-open sets rather than arbitrary open neighborhoods containing $L_{f(x)}$. On
  Euclidean $\mathbb{R}$ with $F_x = (x - \frac{1}{10}, x + \frac{1}{10})$, $L_y = [y - 1, y + 1]$,
  and $f(0) = 0$, $f(x) = 10$ ($x \neq 0$), the map $f$ is $(\mathscr{F}, \mathscr{L})$-continuous
  yet both sequential rough-limit preservation and $f(\overline{A}^{\mathscr{F}}) \subseteq
  \overline{f(A)}^{\mathscr{L}}$ fail (`counterexample_thm3_3_i`, `counterexample_thm3_3_ii`).
  Sharp repaired forms hold for $\mathscr{L}$-open neighborhoods
  (`IsRoughContinuous.eventually_apply_mem_of_isRoughSeqLim`), for transitive open codomain rough
  families (`IsRoughContinuous.isRoughSeqLim_comp_of_isOpen_of_trans`,
  `IsRoughContinuous.image_roughClosure_subset_of_isOpen_of_trans`), and for continuous maps
  satisfying $f(F_x) \subseteq L_{f(x)}$ (`Continuous.isRoughSeqLim_comp_of_image_subset`,
  `Continuous.image_roughClosure_subset_of_image_subset`).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2607_22018

/-! ### Rough continuity and closed-set characterization -/

section RoughContinuity
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` is **rough continuous** with roughness `(ℱ, ℒ)` (or `(ℱ, ℒ)`-continuous) if
the preimage of every `ℒ`-open subset of `Y` is `ℱ`-open in `X`. -/
def IsRoughContinuous (ℱ : RoughFamily X) (ℒ : RoughFamily Y) (f : X → Y) : Prop :=
  ∀ V : Set Y, IsRoughOpen ℒ V → IsRoughOpen ℱ (f ⁻¹' V)

/-- Definitional equation for `IsRoughContinuous`. -/
lemma isRoughContinuous_def (ℱ : RoughFamily X) (ℒ : RoughFamily Y) (f : X → Y) :
    IsRoughContinuous ℱ ℒ f = (∀ V : Set Y, IsRoughOpen ℒ V → IsRoughOpen ℱ (f ⁻¹' V)) := rfl

/-- Unfolding characterization of `IsRoughContinuous` via `ℒ`-open preimages. -/
@[grind =] lemma isRoughContinuous_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {f : X → Y} :
    IsRoughContinuous ℱ ℒ f ↔ ∀ V : Set Y, IsRoughOpen ℒ V → IsRoughOpen ℱ (f ⁻¹' V) := Iff.rfl

/-- Preimage of an `ℒ`-open set under an `(ℱ, ℒ)`-continuous map is `ℱ`-open. -/
lemma IsRoughContinuous.preimage_isRoughOpen {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {f : X → Y}
    (hf : IsRoughContinuous ℱ ℒ f) {V : Set Y} (hV : IsRoughOpen ℒ V) :
    IsRoughOpen ℱ (f ⁻¹' V) := hf V hV

/-- The identity map on `X` is `(ℱ, ℱ)`-continuous for every rough family `ℱ`. -/
theorem isRoughContinuous_id (ℱ : RoughFamily X) : IsRoughContinuous ℱ ℱ (id : X → X) :=
  fun _ hV ↦ hV

/-- Composition of rough continuous maps is rough continuous. -/
theorem IsRoughContinuous.comp {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {ℳ : RoughFamily Z}
    {g : Y → Z} {f : X → Y} (hg : IsRoughContinuous ℒ ℳ g) (hf : IsRoughContinuous ℱ ℒ f) :
    IsRoughContinuous ℱ ℳ (g ∘ f) :=
  fun V hV ↦ hf (g ⁻¹' V) (hg V hV)

/-- Every constant map `x ↦ b` is `(ℱ, ℒ)`-continuous for arbitrary rough families `ℱ` and `ℒ`. -/
theorem isRoughContinuous_const (ℱ : RoughFamily X) (ℒ : RoughFamily Y) (b : Y) :
    IsRoughContinuous ℱ ℒ (fun _ : X ↦ b) := by
  intro V _
  by_cases hb : b ∈ V
  · have hpre : ((fun _ : X ↦ b) ⁻¹' V) = Set.univ := eq_univ_of_forall fun _ ↦ hb
    rw [hpre]; exact isRoughOpen_univ ℱ
  · have hpre : ((fun _ : X ↦ b) ⁻¹' V) = ∅ := eq_empty_of_forall_notMem fun _ ↦ hb
    rw [hpre]; exact isRoughOpen_empty ℱ

/-- A map `f : X → Y` is `(ℱ, ℒ)`-continuous if and only if the preimage of every `ℒ`-closed subset
of `Y` is `ℱ`-closed in `X`. -/
theorem isRoughContinuous_iff_isRoughClosed_preimage {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} :
    IsRoughContinuous ℱ ℒ f ↔ ∀ A : Set Y, IsRoughClosed ℒ A → IsRoughClosed ℱ (f ⁻¹' A) :=
  ⟨fun hf A hA ↦ isRoughClosed_iff_isRoughOpen_compl.mpr (hf Aᶜ hA.isRoughOpen_compl),
    fun h V hV ↦ isRoughOpen_iff_isRoughClosed_compl.mpr (h Vᶜ hV.isRoughClosed_compl)⟩

/-- Preimage of an `ℒ`-closed set under an `(ℱ, ℒ)`-continuous map is `ℱ`-closed. -/
lemma IsRoughContinuous.preimage_isRoughClosed {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {f : X → Y}
    (hf : IsRoughContinuous ℱ ℒ f) {A : Set Y} (hA : IsRoughClosed ℒ A) :
    IsRoughClosed ℱ (f ⁻¹' A) :=
  isRoughContinuous_iff_isRoughClosed_preimage.mp hf A hA

end RoughContinuity

/-! ### Incongruity between rough continuity and ordinary continuity -/

section Example5

/-- Indicator map on `ℝ` sending rational numbers to `0` and irrational numbers to `1`. -/
noncomputable def ratIndicatorReal (x : ℝ) : ℝ :=
  @ite ℝ (x ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) 0 1

/-- `ratIndicatorReal` evaluates to `0` at every rational real number. -/
@[simp] theorem ratIndicatorReal_of_mem_rat {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) :
    ratIndicatorReal x = 0 := by dsimp [ratIndicatorReal]; split_ifs; rfl

/-- `ratIndicatorReal` evaluates to `1` at every irrational real number. -/
@[simp] theorem ratIndicatorReal_of_notMem_rat {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) :
    ratIndicatorReal x = 1 := by dsimp [ratIndicatorReal]; split_ifs; rfl

/-- Codomain rough family `y ↦ {y, 0, 1}` on `ℝ`. -/
def example5CodomainRoughFamily : RoughFamily ℝ where
  toFun y := {y, 0, 1}
  mem_self y := by simp

/-- Definitional equation for `example5CodomainRoughFamily`. -/
lemma example5CodomainRoughFamily_def :
    (example5CodomainRoughFamily : ℝ → Set ℝ) = fun y ↦ {y, 0, 1} := rfl

/-- Pointwise evaluation of `example5CodomainRoughFamily`. -/
@[simp, grind =] lemma example5CodomainRoughFamily_apply (y : ℝ) :
    example5CodomainRoughFamily y = {y, 0, 1} := rfl

/-- The preimage of `(-1, 1)` under `ratIndicatorReal` is the embedded set of rationals in `ℝ`. -/
theorem preimage_ratIndicatorReal_Ioo :
    ratIndicatorReal ⁻¹' Set.Ioo (-1 : ℝ) 1 = Set.range ((↑) : ℚ → ℝ) := by
  ext x; by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ) <;> simp [hx]

/-- The embedded rational numbers do not form an open subset of Euclidean `ℝ`. -/
theorem not_isOpen_range_rat_real : ¬ IsOpen (Set.range ((↑) : ℚ → ℝ)) := by
  intro hop
  rcases Metric.isOpen_iff.mp hop 0 ⟨0, Rat.cast_zero⟩ with ⟨ε, hε, hball⟩
  rcases exists_rat_btwn hε with ⟨q, hq0, hqε⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by simpa using hq0
  have huniv : Set.range ((↑) : ℚ → ℝ) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases exists_rat_btwn (by linarith : x - q < x + q) with ⟨r, hxr₁, hxr₂⟩
    have hmem : x - (r : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rcases hball hmem with ⟨s, hs⟩
    exact ⟨r + s, by push_cast; linarith⟩
  have hcnt : (Set.univ : Set ℝ).Countable := huniv ▸ Set.countable_range ((↑) : ℚ → ℝ)
  exact not_countable_iff.mpr (inferInstance : Uncountable ℝ) (Set.countable_univ_iff.mp hcnt)

/-- `ratIndicatorReal` is discontinuous on Euclidean `ℝ`. -/
theorem not_continuous_ratIndicatorReal : ¬ Continuous ratIndicatorReal := by
  intro hcont
  have hop : IsOpen (ratIndicatorReal ⁻¹' Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo.preimage hcont
  rw [preimage_ratIndicatorReal_Ioo] at hop
  exact not_isOpen_range_rat_real hop

/-- `ratIndicatorReal` is `(⊥, example5CodomainRoughFamily)`-continuous on Euclidean `ℝ`. -/
theorem isRoughContinuous_ratIndicatorReal :
    IsRoughContinuous (⊥ : RoughFamily ℝ) example5CodomainRoughFamily ratIndicatorReal := by
  intro V hV
  rw [isRoughOpen_bot_iff]
  by_cases hne : V.Nonempty
  · rcases hne with ⟨y, hy⟩
    have hsub : ({y, 0, 1} : Set ℝ) ⊆ V := by
      simpa [example5CodomainRoughFamily_apply] using hV.subset_of_mem hy
    have h0 : (0 : ℝ) ∈ V := hsub (mem_insert_of_mem _ (mem_insert _ _))
    have h1 : (1 : ℝ) ∈ V := hsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    have hpre : ratIndicatorReal ⁻¹' V = Set.univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ) <;> simp [hx, h0, h1]
    rw [hpre]; exact isOpen_univ
  · rw [not_nonempty_iff_eq_empty.mp hne, preimage_empty]; exact isOpen_empty

/-- Combined witness that a discontinuous map on `ℝ` can be rough continuous. -/
theorem example5_i_roughContinuous_not_continuous :
    ¬ Continuous ratIndicatorReal ∧
      IsRoughContinuous (⊥ : RoughFamily ℝ) example5CodomainRoughFamily ratIndicatorReal :=
  ⟨not_continuous_ratIndicatorReal, isRoughContinuous_ratIndicatorReal⟩

/-- Domain rough family `x ↦ {x, 1}` on `ℝ`. -/
def example5DomainRoughFamily : RoughFamily ℝ where
  toFun x := {x, 1}
  mem_self x := by simp

/-- Definitional equation for `example5DomainRoughFamily`. -/
lemma example5DomainRoughFamily_def :
    (example5DomainRoughFamily : ℝ → Set ℝ) = fun x ↦ {x, 1} := rfl

/-- Pointwise evaluation of `example5DomainRoughFamily`. -/
@[simp, grind =] lemma example5DomainRoughFamily_apply (x : ℝ) :
    example5DomainRoughFamily x = {x, 1} := rfl

/-- Exact characterization of `example5DomainRoughFamily`-open subsets of `ℝ`: open sets that are
either empty or contain `1`. -/
theorem isRoughOpen_example5DomainRoughFamily_iff {U : Set ℝ} :
    IsRoughOpen example5DomainRoughFamily U ↔ IsOpen U ∧ (U = ∅ ∨ (1 : ℝ) ∈ U) := by
  rw [isRoughOpen_iff]
  refine ⟨fun ⟨hop, hsat⟩ ↦ ⟨hop, ?_⟩, fun ⟨hop, hmem⟩ ↦ ⟨hop, fun x hx ↦ ?_⟩⟩
  · by_cases hne : U.Nonempty
    · rcases hne with ⟨x, hx⟩; exact Or.inr ((hsat x hx) (by simp))
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  · rcases hmem with rfl | h1
    · exact False.elim hx
    · rw [example5DomainRoughFamily_apply, insert_subset_iff, singleton_subset_iff]; exact ⟨hx, h1⟩

/-- The open interval `(2, 3)` is `⊥`-open in Euclidean `ℝ`. -/
theorem isRoughOpen_bot_Ioo_two_three :
    IsRoughOpen (⊥ : RoughFamily ℝ) (Set.Ioo (2 : ℝ) 3) :=
  isRoughOpen_bot_iff.mpr isOpen_Ioo

/-- The open interval `(2, 3)` is not `example5DomainRoughFamily`-open in Euclidean `ℝ`. -/
theorem not_isRoughOpen_example5DomainRoughFamily_Ioo_two_three :
    ¬ IsRoughOpen example5DomainRoughFamily (Set.Ioo (2 : ℝ) 3) := by
  rw [isRoughOpen_example5DomainRoughFamily_iff]
  rintro ⟨_, hemp | h1⟩
  · have hmem : (5 / 2 : ℝ) ∈ Set.Ioo (2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
    rw [hemp] at hmem; exact hmem
  · linarith [h1.1]

/-- The identity map on Euclidean `ℝ` is not `(example5DomainRoughFamily, ⊥)`-continuous. -/
theorem not_isRoughContinuous_example5_id :
    ¬ IsRoughContinuous example5DomainRoughFamily (⊥ : RoughFamily ℝ) (id : ℝ → ℝ) :=
  fun hf ↦ not_isRoughOpen_example5DomainRoughFamily_Ioo_two_three
    (hf (Set.Ioo 2 3) isRoughOpen_bot_Ioo_two_three)

/-- Combined witness that a continuous map on `ℝ` can fail to be rough continuous. -/
theorem example5_ii_continuous_not_roughContinuous :
    Continuous (id : ℝ → ℝ) ∧ IsRoughOpen (⊥ : RoughFamily ℝ) (Set.Ioo (2 : ℝ) 3) ∧
      ¬ IsRoughOpen example5DomainRoughFamily (Set.Ioo (2 : ℝ) 3) ∧
      ¬ IsRoughContinuous example5DomainRoughFamily (⊥ : RoughFamily ℝ) (id : ℝ → ℝ) :=
  ⟨continuous_id, isRoughOpen_bot_Ioo_two_three,
    not_isRoughOpen_example5DomainRoughFamily_Ioo_two_three, not_isRoughContinuous_example5_id⟩

end Example5

/-! ### Singleton rough families, homeomorphism criteria, and rough-family monotonicity -/

section SingletonAndMonotonicity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every `(ℱ, ⊥)`-continuous map is continuous in the underlying topologies. -/
theorem IsRoughContinuous.continuous_of_right_bot {ℱ : RoughFamily X} {f : X → Y}
    (hf : IsRoughContinuous ℱ (⊥ : RoughFamily Y) f) : Continuous f :=
  continuous_def.mpr fun V hV ↦ (hf V (isRoughOpen_bot_iff.mpr hV)).isOpen

/-- Every continuous map is `(⊥, ℒ)`-continuous for any rough family `ℒ` on the codomain. -/
theorem Continuous.isRoughContinuous_left_bot {f : X → Y} (hf : Continuous f)
    (ℒ : RoughFamily Y) : IsRoughContinuous (⊥ : RoughFamily X) ℒ f :=
  fun _ hV ↦ isRoughOpen_bot_iff.mpr (hV.isOpen.preimage hf)

/-- At singleton rough families `(⊥, ⊥)`, rough continuity coincides with ordinary continuity. -/
@[simp] theorem isRoughContinuous_bot_bot_iff {f : X → Y} :
    IsRoughContinuous (⊥ : RoughFamily X) (⊥ : RoughFamily Y) f ↔ Continuous f :=
  ⟨fun hf ↦ hf.continuous_of_right_bot, fun hf ↦ Continuous.isRoughContinuous_left_bot hf ⊥⟩

/-- Every open-interval rough family `x ↦ (x - r, x + r)` (`r > 0`) on Euclidean `ℝ` has only `∅`
and `Set.univ` as rough open sets. -/
theorem isRoughOpen_realIooRoughFamily_iff {r : ℝ} (hr : 0 < r) {U : Set ℝ} :
    IsRoughOpen (realIooRoughFamily r hr) U ↔ U = ∅ ∨ U = Set.univ := by
  refine ⟨fun hU ↦ ?_, fun h ↦ h.elim (fun hU ↦ hU ▸ isRoughOpen_empty _)
    (fun hU ↦ hU ▸ isRoughOpen_univ _)⟩
  by_cases hne : U.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    refine Or.inr (eq_univ_of_forall fun x ↦ ?_)
    have hstep : ∀ n : ℕ, Set.Ioo (x₀ - ((n : ℝ) + 1) * r) (x₀ + ((n : ℝ) + 1) * r) ⊆ U := by
      intro n; induction n with
      | zero => simpa [realIooRoughFamily_apply] using hU.subset_of_mem hx₀
      | succ n ih =>
        let R : ℝ := ((n : ℝ) + 1) * r
        have hR : r ≤ R := by
          have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 n
          nlinarith
        intro z hz; push_cast at hz
        have hz₁ : x₀ - (R + r) < z := by dsimp [R]; linarith [hz.1]
        have hz₂ : z < x₀ + (R + r) := by dsimp [R]; linarith [hz.2]
        by_cases hmid₁ : z ≤ x₀ - R
        · let y : ℝ := (x₀ - R + (z + r)) / 2
          have hyU : y ∈ U := ih ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
          exact hU.subset_of_mem hyU (by
            rw [realIooRoughFamily_apply]; exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩)
        · by_cases hmid₂ : x₀ + R ≤ z
          · let y : ℝ := (x₀ + R + (z - r)) / 2
            have hyU : y ∈ U := ih ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
            exact hU.subset_of_mem hyU (by
              rw [realIooRoughFamily_apply]; exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩)
          · exact ih ⟨by linarith, by linarith⟩
    rcases exists_nat_gt (|x - x₀| / r) with ⟨n, hn⟩
    have hbound : |x - x₀| < ((n : ℝ) + 1) * r := by
      linarith [(div_lt_iff₀ hr).mp hn]
    rw [abs_sub_lt_iff] at hbound
    exact hstep n ⟨by linarith [hbound.2], by linarith [hbound.1]⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

/-- Counterexample on discrete `Bool`: for `ℱ = ⊤` and `ℒ = ⊤`, neither rough family equals `⊥`,
yet `(ℱ, ℒ)`-continuity is equivalent to continuity for every map `f : Bool → Bool`. -/
theorem counterexample_cor2_i_bool_top :
    (⊤ : RoughFamily Bool) ≠ ⊥ ∧
      (∀ f : Bool → Bool,
        IsRoughContinuous (⊤ : RoughFamily Bool) (⊤ : RoughFamily Bool) f ↔ Continuous f) := by
  refine ⟨RoughFamily.ne_bot_iff.mpr ⟨true, false, by simp, by decide⟩, fun f ↦ ?_⟩
  refine ⟨fun _ ↦ continuous_of_discreteTopology, fun _ V hV ↦ ?_⟩
  rcases isRoughOpen_top_iff.mp hV with rfl | rfl
  · exact isRoughOpen_empty _
  · exact isRoughOpen_univ _

/-- Counterexample on non-discrete connected Euclidean `ℝ` into discrete `Bool`: for
`ℱ = example2FactorRoughFamily` (`x ↦ (x - 1, x + 1)`, so `ℱ ≠ ⊥`) and `ℒ = ⊥`, `(ℱ, ℒ)`-continuity
is equivalent to ordinary continuity for every map `f : ℝ → Bool` (including both constant
continuous maps and nonconstant discontinuous maps). -/
theorem counterexample_cor2_i_real_bool :
    example2FactorRoughFamily ≠ ⊥ ∧
      (∀ f : ℝ → Bool,
        IsRoughContinuous example2FactorRoughFamily (⊥ : RoughFamily Bool) f ↔ Continuous f) := by
  refine ⟨example2_pointwise_ne_prod.1, fun f ↦ ⟨fun hf ↦ hf.continuous_of_right_bot, fun hf ↦ ?_⟩⟩
  intro V _
  have hclop : IsClopen (f ⁻¹' V) :=
    ⟨(isClosed_discrete V).preimage hf, (isOpen_discrete V).preimage hf⟩
  change IsRoughOpen (realIooRoughFamily 1 zero_lt_one) (f ⁻¹' V)
  exact (isRoughOpen_realIooRoughFamily_iff zero_lt_one).mpr (isClopen_iff.mp hclop)

/-- Sierpiński topology on `Bool` whose open sets are `∅`, `{true}`, and `Set.univ`. -/
@[instance_reducible]
private def sierpinskiBoolTopology : TopologicalSpace Bool where
  IsOpen S := S = ∅ ∨ true ∈ S
  isOpen_univ := Or.inr (mem_univ true)
  isOpen_inter S T hS hT := by
    rcases hS with rfl | htS
    · exact Or.inl (empty_inter T)
    · rcases hT with rfl | htT
      · exact Or.inl (inter_empty S)
      · exact Or.inr ⟨htS, htT⟩
  isOpen_sUnion 𝒮 h𝒮 := by
    by_cases hne : (⋃₀ 𝒮).Nonempty
    · rcases hne with ⟨b, S, hS𝒮, hbS⟩
      rcases h𝒮 S hS𝒮 with rfl | htS
      · exact False.elim hbS
      · exact Or.inr ⟨S, hS𝒮, htS⟩
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

/-- Repaired universal codomain converse on a `T₁` space `X`: `(ℱ, ⊥)`-continuity is equivalent to
ordinary continuity for all maps out of `X` if and only if `ℱ = ⊥`. -/
theorem forall_isRoughContinuous_right_bot_iff_eq_bot [T1Space X] {ℱ : RoughFamily X} :
    (∀ (Z : Type) [TopologicalSpace Z] (h : X → Z),
        IsRoughContinuous ℱ (⊥ : RoughFamily Z) h ↔ Continuous h) ↔
      ℱ = ⊥ := by
  refine ⟨fun hall ↦ RoughFamily.eq_bot_iff.mpr fun x ↦ ?_, fun hℱ Z _ h ↦ ?_⟩
  · refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr (ℱ.mem_self_apply x))
    by_contra hyx
    have hxU : x ∈ ({y}ᶜ : Set X) := fun hxy ↦ hyx (mem_singleton_iff.mp hxy).symm
    have hUopen : IsOpen ({y}ᶜ : Set X) := isClosed_singleton.isOpen_compl
    let h : X → Bool := fun w ↦ @ite Bool (w ∈ ({y}ᶜ : Set X)) (Classical.propDecidable _)
      true false
    have hpre_true : h ⁻¹' {true} = ({y}ᶜ : Set X) := by
      ext w; rw [mem_preimage, mem_singleton_iff]
      dsimp [h]
      split_ifs with hw <;> simp [hw]
    have hcont : @Continuous X Bool _ sierpinskiBoolTopology h := by
      rw [continuous_def]
      intro S hS
      rcases hS with rfl | htS
      · exact isOpen_empty
      · by_cases hfS : false ∈ S
        · have hpre : h ⁻¹' S = Set.univ := by
            refine eq_univ_of_forall fun w ↦ ?_
            rw [mem_preimage]
            dsimp [h]
            split_ifs <;> assumption
          rw [hpre]; exact isOpen_univ
        · have hS_eq : S = {true} := by
            ext b; cases b <;> simp [hfS, htS]
          rw [hS_eq, hpre_true]; exact hUopen
    have hrc : @IsRoughContinuous X Bool _ sierpinskiBoolTopology ℱ ⊥ h :=
      (@hall Bool sierpinskiBoolTopology h).mpr hcont
    have ht_open : @IsRoughOpen Bool sierpinskiBoolTopology ⊥ {true} :=
      (@isRoughOpen_bot_iff Bool sierpinskiBoolTopology {true}).mpr (Or.inr (mem_singleton true))
    have hUrough : IsRoughOpen ℱ ({y}ᶜ : Set X) := hpre_true ▸ hrc {true} ht_open
    exact hUrough.subset_of_mem hxU hy (mem_singleton y)
  · rw [hℱ]; exact isRoughContinuous_bot_bot_iff

end SingletonAndMonotonicity

@[instance_reducible]
private def roughTopAux {Y : Type*} [TopologicalSpace Y] (ℒ : RoughFamily Y) :
    TopologicalSpace Y where
  IsOpen := IsRoughOpen ℒ
  isOpen_univ := isRoughOpen_univ ℒ
  isOpen_inter _ _ h₁ h₂ := h₁.inter h₂
  isOpen_sUnion _ h𝒮 := IsRoughOpen.sUnion h𝒮

/-- Repaired universal domain converse on a `T₁` space `Y`: `(⊥, ℒ)`-continuity is equivalent to
ordinary continuity for all maps into `Y` if and only if `ℒ = ⊥`. -/
theorem forall_isRoughContinuous_left_bot_iff_eq_bot.{u} {Y : Type u} [TopologicalSpace Y]
    [T1Space Y] {ℒ : RoughFamily Y} :
    (∀ (W : Type u) [TopologicalSpace W] (g : W → Y),
        IsRoughContinuous (⊥ : RoughFamily W) ℒ g ↔ Continuous g) ↔
      ℒ = ⊥ := by
  refine ⟨fun hall ↦ RoughFamily.eq_bot_iff.mpr fun y ↦ ?_, fun hℒ W _ g ↦ ?_⟩
  · refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr (ℒ.mem_self_apply y))
    by_contra hzy
    have hrc : @IsRoughContinuous Y Y (roughTopAux ℒ) _ (⊥ : RoughFamily Y) ℒ id :=
      fun V hV ↦ (@isRoughOpen_bot_iff Y (roughTopAux ℒ) V).mpr hV
    have hcont : @Continuous Y Y (roughTopAux ℒ) _ id := (@hall Y (roughTopAux ℒ) id).mp hrc
    have hUrough : IsRoughOpen ℒ ({z}ᶜ : Set Y) :=
      (@continuous_def Y Y (roughTopAux ℒ) _ id).mp hcont ({z}ᶜ) isClosed_singleton.isOpen_compl
    have hyU : y ∈ ({z}ᶜ : Set Y) := fun hyz ↦ hzy (mem_singleton_iff.mp hyz).symm
    exact hUrough.subset_of_mem hyU hz (mem_singleton z)
  · rw [hℒ]; exact isRoughContinuous_bot_bot_iff

section SingletonAndMonotonicity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Any `(ℱ, ⊥)`-continuous open bijection is a homeomorphism. -/
theorem IsRoughContinuous.isHomeomorph_of_isOpenMap_bijective {ℱ : RoughFamily X} {f : X → Y}
    (hf : IsRoughContinuous ℱ (⊥ : RoughFamily Y) f) (hop : IsOpenMap f)
    (hbij : Function.Bijective f) : IsHomeomorph f :=
  ⟨hf.continuous_of_right_bot, hop, hbij⟩

/-- Bundled `Homeomorph` constructed from an `(ℱ, ⊥)`-continuous open bijection. -/
noncomputable def IsRoughContinuous.homeomorphOfIsOpenMapBijective {ℱ : RoughFamily X} {f : X → Y}
    (hf : IsRoughContinuous ℱ (⊥ : RoughFamily Y) f) (hop : IsOpenMap f)
    (hbij : Function.Bijective f) : X ≃ₜ Y :=
  (hf.isHomeomorph_of_isOpenMap_bijective hop hbij).homeomorph

/-- Any `(ℱ, ⊥)`-continuous closed bijection is a homeomorphism. -/
theorem IsRoughContinuous.isHomeomorph_of_isClosedMap_bijective {ℱ : RoughFamily X} {f : X → Y}
    (hf : IsRoughContinuous ℱ (⊥ : RoughFamily Y) f) (hcl : IsClosedMap f)
    (hbij : Function.Bijective f) : IsHomeomorph f := by
  refine ⟨hf.continuous_of_right_bot, fun U hU ↦ ?_, hbij⟩
  rw [← isClosed_compl_iff, ← Set.image_compl_eq hbij]
  exact hcl Uᶜ hU.isClosed_compl

/-- Bundled `Homeomorph` constructed from an `(ℱ, ⊥)`-continuous closed bijection. -/
noncomputable def IsRoughContinuous.homeomorphOfIsClosedMapBijective {ℱ : RoughFamily X}
    {f : X → Y} (hf : IsRoughContinuous ℱ (⊥ : RoughFamily Y) f) (hcl : IsClosedMap f)
    (hbij : Function.Bijective f) : X ≃ₜ Y :=
  (hf.isHomeomorph_of_isClosedMap_bijective hcl hbij).homeomorph

/-- Monotonicity of rough continuity: if `f` is `(ℱ₂, ℒ₁)`-continuous with `ℱ₁ ≤ ℱ₂` and
`ℒ₁ ≤ ℒ₂`, then `f` is `(ℱ₁, ℒ₂)`-continuous. -/
theorem IsRoughContinuous.mono {ℱ₁ ℱ₂ : RoughFamily X} {ℒ₁ ℒ₂ : RoughFamily Y}
    (hℱ : ℱ₁ ≤ ℱ₂) (hℒ : ℒ₁ ≤ ℒ₂) {f : X → Y} (hf : IsRoughContinuous ℱ₂ ℒ₁ f) :
    IsRoughContinuous ℱ₁ ℒ₂ f :=
  fun V hV ↦ (hf V (hV.antitone_roughFamily hℒ)).antitone_roughFamily hℱ

end SingletonAndMonotonicity

/-! ### Rough sequential convergence and rough closure under rough continuous maps -/

section ConvergenceAndClosure

/-- Closed-interval rough family `y ↦ [y - 1, y + 1]` on Euclidean `ℝ`. -/
def unitIccRoughFamily : RoughFamily ℝ where
  toFun y := Set.Icc (y - 1) (y + 1)
  mem_self y := by exact ⟨by linarith, by linarith⟩

/-- Definitional equation for `unitIccRoughFamily`. -/
lemma unitIccRoughFamily_def :
    (unitIccRoughFamily : ℝ → Set ℝ) = fun y ↦ Set.Icc (y - 1) (y + 1) := rfl

/-- Pointwise evaluation of `unitIccRoughFamily`. -/
@[simp, grind =] lemma unitIccRoughFamily_apply (y : ℝ) :
    unitIccRoughFamily y = Set.Icc (y - 1) (y + 1) := rfl

/-- Every `unitIccRoughFamily`-open subset of Euclidean `ℝ` is either `∅` or `Set.univ`. -/
theorem isRoughOpen_unitIccRoughFamily_iff {V : Set ℝ} :
    IsRoughOpen unitIccRoughFamily V ↔ V = ∅ ∨ V = Set.univ := by
  have hle : realIooRoughFamily 1 zero_lt_one ≤ unitIccRoughFamily :=
    RoughFamily.le_def.mpr fun y ↦ Set.Ioo_subset_Icc_self
  refine ⟨fun hV ↦ (isRoughOpen_realIooRoughFamily_iff zero_lt_one).mp
      (hV.antitone_roughFamily hle),
    fun h ↦ h.elim (fun hV ↦ hV ▸ isRoughOpen_empty _) (fun hV ↦ hV ▸ isRoughOpen_univ _)⟩

/-- Jump map on `ℝ` sending `0` to `0` and every nonzero real number to `10`. -/
noncomputable def thm3_3CounterexampleMap (x : ℝ) : ℝ :=
  @ite ℝ (x = 0) (Classical.propDecidable _) 0 10

/-- `thm3_3CounterexampleMap` evaluates to `0` at `0`. -/
@[simp] theorem thm3_3CounterexampleMap_zero : thm3_3CounterexampleMap 0 = 0 := by
  classical
  change (if (0 : ℝ) = 0 then (0 : ℝ) else 10) = 0
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- `thm3_3CounterexampleMap` evaluates to `10` at every `x ≠ 0`. -/
@[simp] theorem thm3_3CounterexampleMap_of_ne {x : ℝ} (hx : x ≠ 0) :
    thm3_3CounterexampleMap x = 10 := by
  classical
  change (if x = 0 then (0 : ℝ) else 10) = 10
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- `thm3_3CounterexampleMap` is `(example1RoughFamily, unitIccRoughFamily)`-continuous on `ℝ`. -/
theorem isRoughContinuous_thm3_3CounterexampleMap :
    IsRoughContinuous example1RoughFamily unitIccRoughFamily thm3_3CounterexampleMap := by
  intro V hV
  rcases isRoughOpen_unitIccRoughFamily_iff.mp hV with rfl | rfl
  · exact isRoughOpen_empty _
  · exact isRoughOpen_univ _

/-- Sequence `n ↦ 1 / (n + 20)` on `ℝ` converging to `0`. -/
noncomputable def thm3_3CounterexampleSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 20)

/-- Counterexample on Euclidean `ℝ` refuting preservation of rough sequential convergence under
general `(ℱ, ℒ)`-continuous maps. -/
theorem counterexample_thm3_3_i :
    example1RoughFamily ≠ ⊥ ∧ unitIccRoughFamily ≠ ⊥ ∧
      IsRoughContinuous example1RoughFamily unitIccRoughFamily thm3_3CounterexampleMap ∧
      IsRoughSeqLim example1RoughFamily thm3_3CounterexampleSeq 0 ∧
      ¬ IsRoughSeqLim unitIccRoughFamily (thm3_3CounterexampleMap ∘ thm3_3CounterexampleSeq)
          (thm3_3CounterexampleMap 0) := by
  have hℱne : example1RoughFamily ≠ ⊥ :=
    RoughFamily.ne_bot_iff.mpr ⟨0, 1 / 20, by simp; norm_num, by norm_num⟩
  have hℒne : unitIccRoughFamily ≠ ⊥ :=
    RoughFamily.ne_bot_iff.mpr ⟨0, 1, by simp, one_ne_zero⟩
  have hseq : IsRoughSeqLim example1RoughFamily thm3_3CounterexampleSeq 0 := by
    rw [isRoughSeqLim_iff_eventually]
    intro U _ hℱU
    refine Filter.Eventually.of_forall fun n ↦ hℱU ?_
    rw [example1RoughFamily_apply, Set.mem_Ioo, thm3_3CounterexampleSeq]
    have hden : (20 : ℝ) ≤ (n : ℝ) + 20 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 20) := by positivity
    have hle : 1 / ((n : ℝ) + 20) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hden
    exact ⟨by linarith, by linarith⟩
  refine ⟨hℱne, hℒne, isRoughContinuous_thm3_3CounterexampleMap, hseq, fun hlim ↦ ?_⟩
  rw [thm3_3CounterexampleMap_zero, isRoughSeqLim_iff_eventually] at hlim
  have hsub : unitIccRoughFamily 0 ⊆ Set.Ioo (-2 : ℝ) 2 := by
    intro y hy; rw [unitIccRoughFamily_apply] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rcases Filter.eventually_atTop.mp (hlim (Set.Ioo (-2) 2) isOpen_Ioo hsub) with ⟨N, hN⟩
  have hne : thm3_3CounterexampleSeq N ≠ 0 := by
    rw [thm3_3CounterexampleSeq]; exact one_div_ne_zero (by positivity)
  have hmem := hN N le_rfl
  simp only [Function.comp_apply, thm3_3CounterexampleMap_of_ne hne, Set.mem_Ioo] at hmem
  linarith [hmem.2]

/-- Counterexample on Euclidean `ℝ` refuting `f '' roughClosure ℱ A ⊆ roughClosure ℒ (f '' A)` for
general `(ℱ, ℒ)`-continuous maps. -/
theorem counterexample_thm3_3_ii :
    let A : Set ℝ := Set.Ioo 0 1
    IsRoughContinuous example1RoughFamily unitIccRoughFamily thm3_3CounterexampleMap ∧
      thm3_3CounterexampleMap 0 ∈ thm3_3CounterexampleMap '' roughClosure example1RoughFamily A ∧
      thm3_3CounterexampleMap 0 ∉
        roughClosure unitIccRoughFamily (thm3_3CounterexampleMap '' A) ∧
      ¬ thm3_3CounterexampleMap '' roughClosure example1RoughFamily A ⊆
          roughClosure unitIccRoughFamily (thm3_3CounterexampleMap '' A) := by
  intro A
  have h0cl : (0 : ℝ) ∈ roughClosure example1RoughFamily A := by
    rw [mem_roughClosure_iff_inter_closure_nonempty]
    exact ⟨1 / 20, by rw [example1RoughFamily_apply]; norm_num,
      subset_closure ⟨by norm_num, by norm_num⟩⟩
  have himg_mem : thm3_3CounterexampleMap 0 ∈
      thm3_3CounterexampleMap '' roughClosure example1RoughFamily A := ⟨0, h0cl, rfl⟩
  have himgA : thm3_3CounterexampleMap '' A = {(10 : ℝ)} := by
    ext y
    refine ⟨by rintro ⟨a, ha, rfl⟩; simp [ne_of_gt ha.1], fun hy ↦ ?_⟩
    rw [mem_singleton_iff.mp hy]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, thm3_3CounterexampleMap_of_ne (by norm_num)⟩
  have hnmem : thm3_3CounterexampleMap 0 ∉
      roughClosure unitIccRoughFamily (thm3_3CounterexampleMap '' A) := by
    rw [thm3_3CounterexampleMap_zero, himgA, mem_roughClosure_iff_inter_closure_nonempty,
      isClosed_singleton.closure_eq, unitIccRoughFamily_apply]
    rintro ⟨z, hzIcc, hz10⟩
    rw [mem_singleton_iff.mp hz10] at hzIcc
    linarith [hzIcc.2]
  exact ⟨isRoughContinuous_thm3_3CounterexampleMap, himg_mem, hnmem,
    fun hsub ↦ hnmem (hsub himg_mem)⟩

section RepairedPreservation
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Sharp `ℒ`-open neighborhood preservation for rough ideal convergence under an
`(ℱ, ℒ)`-continuous map. -/
theorem IsRoughContinuous.idealLim_mem_preimage_of_isRoughOpen {ℐ : Order.Ideal (Set ℕ)}
    {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f)
    {x : ℕ → X} {a : X} (hx : IsRoughIdealLim ℐ ℱ x a) {V : Set Y} (hV : IsRoughOpen ℒ V)
    (hfa : f a ∈ V) : {n : ℕ | f (x n) ∉ V} ∈ ℐ :=
  isRoughIdealLim_iff.mp hx (f ⁻¹' V) (hf V hV).isOpen ((hf V hV).subset_of_mem hfa)

/-- Sharp `ℒ`-open neighborhood preservation for rough sequential convergence: if `f` is
`(ℱ, ℒ)`-continuous and `x` converges `ℱ`-roughly to `a`, then `f (x n)` eventually lies in every
`ℒ`-open neighborhood `V` of `f a`. -/
theorem IsRoughContinuous.eventually_apply_mem_of_isRoughSeqLim {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f) {x : ℕ → X} {a : X}
    (hx : IsRoughSeqLim ℱ x a) {V : Set Y} (hV : IsRoughOpen ℒ V) (hfa : f a ∈ V) :
    ∀ᶠ n in atTop, f (x n) ∈ V :=
  isRoughSeqLim_iff_eventually.mp hx (f ⁻¹' V) (hf V hV).isOpen ((hf V hV).subset_of_mem hfa)

/-- Sharp `ℒ`-open neighborhood incidence for rough closures: if `f` is `(ℱ, ℒ)`-continuous and
`a ∈ roughClosure ℱ A`, then every `ℒ`-open neighborhood `V` of `f a` meets `f '' A`. -/
theorem IsRoughContinuous.nonempty_inter_image_of_mem_roughClosure {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f) {A : Set X} {a : X}
    (ha : a ∈ roughClosure ℱ A) {V : Set Y} (hV : IsRoughOpen ℒ V) (hfa : f a ∈ V) :
    (V ∩ f '' A).Nonempty := by
  rcases mem_roughClosure_iff.mp ha (f ⁻¹' V) (hf V hV).isOpen ((hf V hV).subset_of_mem hfa) with
    ⟨w, hwV, hwA⟩
  exact ⟨f w, hwV, w, hwA, rfl⟩

/-- When every fiber `ℒ y` is open and transitive (`z ∈ ℒ y → ℒ z ⊆ ℒ y`), each fiber `ℒ y` is
itself `ℒ`-open. -/
theorem isRoughOpen_apply_of_isOpen_of_trans {ℒ : RoughFamily Y} (hopen : ∀ y : Y, IsOpen (ℒ y))
    (htrans : ∀ y z : Y, z ∈ ℒ y → ℒ z ⊆ ℒ y) (y : Y) : IsRoughOpen ℒ (ℒ y) :=
  isRoughOpen_iff.mpr ⟨hopen y, htrans y⟩

/-- Repaired sequential rough-limit preservation under transitive open codomain roughness: if every
`ℒ y` is open and `z ∈ ℒ y → ℒ z ⊆ ℒ y`, any `(ℱ, ℒ)`-continuous map preserves rough sequential
limits. -/
theorem IsRoughContinuous.isRoughSeqLim_comp_of_isOpen_of_trans {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} (hopen : ∀ y : Y, IsOpen (ℒ y))
    (htrans : ∀ y z : Y, z ∈ ℒ y → ℒ z ⊆ ℒ y) {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f)
    {x : ℕ → X} {a : X} (hx : IsRoughSeqLim ℱ x a) :
    IsRoughSeqLim ℒ (f ∘ x) (f a) := by
  rw [isRoughSeqLim_iff_eventually]
  intro V _ hℒV
  exact (hf.eventually_apply_mem_of_isRoughSeqLim hx
    (isRoughOpen_apply_of_isOpen_of_trans hopen htrans (f a)) (ℒ.mem_self_apply (f a))).mono
    fun _ hn ↦ hℒV hn

/-- Repaired rough-closure image inclusion under transitive open codomain roughness: if every
`ℒ y` is open and `z ∈ ℒ y → ℒ z ⊆ ℒ y`, any `(ℱ, ℒ)`-continuous map satisfies
`f '' roughClosure ℱ A ⊆ roughClosure ℒ (f '' A)`. -/
theorem IsRoughContinuous.image_roughClosure_subset_of_isOpen_of_trans {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} (hopen : ∀ y : Y, IsOpen (ℒ y))
    (htrans : ∀ y z : Y, z ∈ ℒ y → ℒ z ⊆ ℒ y) {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f)
    (A : Set X) :
    f '' roughClosure ℱ A ⊆ roughClosure ℒ (f '' A) := by
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_roughClosure_iff]
  intro V _ hℒV
  exact (hf.nonempty_inter_image_of_mem_roughClosure ha
    (isRoughOpen_apply_of_isOpen_of_trans hopen htrans (f a)) (ℒ.mem_self_apply (f a))).mono
    (inter_subset_inter_left _ hℒV)

/-- Every continuous map `f : X → Y` satisfying `f '' (ℱ x) ⊆ ℒ (f x)` is `(ℱ, ℒ)`-continuous. -/
theorem Continuous.isRoughContinuous_of_image_subset {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} (hcont : Continuous f) (hmap : ∀ x : X, f '' (ℱ x) ⊆ ℒ (f x)) :
    IsRoughContinuous ℱ ℒ f := by
  intro V hV
  exact isRoughOpen_iff.mpr ⟨hV.isOpen.preimage hcont,
    fun x hx ↦ image_subset_iff.mp ((hmap x).trans (hV.subset_of_mem hx))⟩

/-- Repaired sequential rough-limit preservation for continuous rough-equivariant maps
(`Continuous f` and `∀ x, f '' (ℱ x) ⊆ ℒ (f x)`). -/
theorem Continuous.isRoughSeqLim_comp_of_image_subset {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} (hcont : Continuous f) (hmap : ∀ x : X, f '' (ℱ x) ⊆ ℒ (f x)) {x : ℕ → X}
    {a : X} (hx : IsRoughSeqLim ℱ x a) :
    IsRoughSeqLim ℒ (f ∘ x) (f a) := by
  rw [isRoughSeqLim_iff_eventually]
  intro V hV hℒV
  exact isRoughSeqLim_iff_eventually.mp hx (f ⁻¹' V) (hV.preimage hcont)
    (image_subset_iff.mp ((hmap a).trans hℒV))

/-- Repaired rough-closure image inclusion for continuous rough-equivariant maps (`Continuous f`
and `∀ x, f '' (ℱ x) ⊆ ℒ (f x)`). -/
theorem Continuous.image_roughClosure_subset_of_image_subset {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} {f : X → Y} (hcont : Continuous f)
    (hmap : ∀ x : X, f '' (ℱ x) ⊆ ℒ (f x)) (A : Set X) :
    f '' roughClosure ℱ A ⊆ roughClosure ℒ (f '' A) := by
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_roughClosure_iff]
  intro V hV hℒV
  rcases mem_roughClosure_iff.mp ha (f ⁻¹' V) (hV.preimage hcont)
    (image_subset_iff.mp ((hmap a).trans hℒV)) with ⟨w, hwV, hwA⟩
  exact ⟨f w, hwV, w, hwA, rfl⟩

end RepairedPreservation

/-- Unit half-open integer-cell rough family `y ↦ [⌊y⌋, ⌊y⌋ + 1)` on `SorgenfreyLine`. -/
noncomputable def sorgenfreyFloorIcoRoughFamily : RoughFamily SorgenfreyLine where
  toFun y := Set.Ico (SorgenfreyLine.ofReal (⌊y.toReal⌋ : ℝ))
    (SorgenfreyLine.ofReal ((⌊y.toReal⌋ : ℝ) + 1))
  mem_self y := by
    rw [Set.mem_Ico, ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
      SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal]
    exact ⟨Int.floor_le y.toReal, Int.lt_floor_add_one y.toReal⟩

/-- Pointwise evaluation of `sorgenfreyFloorIcoRoughFamily`. -/
@[simp, grind =] lemma sorgenfreyFloorIcoRoughFamily_apply (y : SorgenfreyLine) :
    sorgenfreyFloorIcoRoughFamily y =
      Set.Ico (SorgenfreyLine.ofReal (⌊y.toReal⌋ : ℝ))
        (SorgenfreyLine.ofReal ((⌊y.toReal⌋ : ℝ) + 1)) := rfl

/-- Non-vacuity benchmark on `SorgenfreyLine`: `sorgenfreyFloorIcoRoughFamily` is neither `⊥` nor
`⊤`, has open transitive fibers, and the unit translation `y ↦ y + 1` is rough continuous and
satisfies both conclusions of the repaired convergence/closure theorem. -/
theorem nonvacuous_thm3_3_trans_open_sorgenfrey :
    let ℒ := sorgenfreyFloorIcoRoughFamily
    let f : SorgenfreyLine → SorgenfreyLine := fun y ↦ y + SorgenfreyLine.ofReal 1
    ℒ ≠ ⊥ ∧ ℒ ≠ ⊤ ∧ (∀ y : SorgenfreyLine, IsOpen (ℒ y)) ∧
      (∀ y z : SorgenfreyLine, z ∈ ℒ y → ℒ z ⊆ ℒ y) ∧
      IsRoughContinuous ℒ ℒ f ∧
      (∀ (x : ℕ → SorgenfreyLine) (a : SorgenfreyLine),
        IsRoughSeqLim ℒ x a → IsRoughSeqLim ℒ (f ∘ x) (f a)) ∧
      (∀ A : Set SorgenfreyLine, f '' roughClosure ℒ A ⊆ roughClosure ℒ (f '' A)) := by
  intro ℒ f
  have hne_bot : ℒ ≠ ⊥ := by
    refine RoughFamily.ne_bot_iff.mpr ⟨SorgenfreyLine.ofReal 0, SorgenfreyLine.ofReal (1 / 2),
      ?_, fun h ↦ ?_⟩
    · simp only [ℒ, sorgenfreyFloorIcoRoughFamily_apply, Set.mem_Ico,
        ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
        SorgenfreyLine.toReal_ofReal, Int.floor_zero, Int.cast_zero]; norm_num
    · have hr := SorgenfreyLine.ofReal_inj.mp h; norm_num at hr
  have hne_top : ℒ ≠ ⊤ := by
    intro htop
    have hmem : SorgenfreyLine.ofReal 1 ∈ ℒ (SorgenfreyLine.ofReal 0) := by simp [htop]
    simp only [ℒ, sorgenfreyFloorIcoRoughFamily_apply, Set.mem_Ico,
      ← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal, Int.floor_zero,
      Int.cast_zero, zero_add] at hmem
    exact lt_irrefl _ hmem.2
  have hopen : ∀ y : SorgenfreyLine, IsOpen (ℒ y) := fun _ ↦ SorgenfreyLine.isOpen_Ico _ _
  have htrans : ∀ y z : SorgenfreyLine, z ∈ ℒ y → ℒ z ⊆ ℒ y := by
    intro y z hz
    simp only [ℒ, sorgenfreyFloorIcoRoughFamily_apply, Set.mem_Ico,
      ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
      SorgenfreyLine.toReal_ofReal] at hz
    have hfl : ⌊z.toReal⌋ = ⌊y.toReal⌋ := Int.floor_eq_iff.mpr hz
    simp only [ℒ, sorgenfreyFloorIcoRoughFamily_apply, hfl, Subset.rfl]
  have hf_cont : Continuous f := continuous_id.add continuous_const
  have hf_map : ∀ y : SorgenfreyLine, f '' (ℒ y) ⊆ ℒ (f y) := by
    rintro y _ ⟨z, hz, rfl⟩
    simp only [ℒ, f, sorgenfreyFloorIcoRoughFamily_apply, Set.mem_Ico,
      ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
      SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_add, Int.floor_add_one,
      Int.cast_add, Int.cast_one] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hf_rc : IsRoughContinuous ℒ ℒ f :=
    Continuous.isRoughContinuous_of_image_subset hf_cont hf_map
  exact ⟨hne_bot, hne_top, hopen, htrans, hf_rc,
    fun _ _ hx ↦ hf_rc.isRoughSeqLim_comp_of_isOpen_of_trans hopen htrans hx,
    fun A ↦ hf_rc.image_roughClosure_subset_of_isOpen_of_trans hopen htrans A⟩

end ConvergenceAndClosure

/-! ### Rough homeomorphisms and rough homeomorphic spaces -/

section RoughHomeomorph
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` is a **rough homeomorphism** with roughness `(ℱ, ℒ)` if it has a two-sided
inverse `g : Y → X` such that `f` is `(ℱ, ℒ)`-continuous and `g` is `(ℒ, ℱ)`-continuous. -/
def IsRoughHomeomorph (ℱ : RoughFamily X) (ℒ : RoughFamily Y) (f : X → Y) : Prop :=
  ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    IsRoughContinuous ℱ ℒ f ∧ IsRoughContinuous ℒ ℱ g

/-- Definitional equation for `IsRoughHomeomorph`. -/
lemma isRoughHomeomorph_def (ℱ : RoughFamily X) (ℒ : RoughFamily Y) (f : X → Y) :
    IsRoughHomeomorph ℱ ℒ f =
      (∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        IsRoughContinuous ℱ ℒ f ∧ IsRoughContinuous ℒ ℱ g) := rfl

/-- Unfolding characterization of `IsRoughHomeomorph`. -/
@[grind =] lemma isRoughHomeomorph_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {f : X → Y} :
    IsRoughHomeomorph ℱ ℒ f ↔
      ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        IsRoughContinuous ℱ ℒ f ∧ IsRoughContinuous ℒ ℱ g := Iff.rfl

/-- `f` is an `(ℱ, ℒ)`-homeomorphism if and only if `f` is bijective, `(ℱ, ℒ)`-continuous, and maps
every `ℱ`-open set to an `ℒ`-open set. -/
theorem isRoughHomeomorph_iff_bijective_and_image_isRoughOpen {ℱ : RoughFamily X}
    {ℒ : RoughFamily Y} {f : X → Y} :
    IsRoughHomeomorph ℱ ℒ f ↔
      Function.Bijective f ∧ IsRoughContinuous ℱ ℒ f ∧
        ∀ U : Set X, IsRoughOpen ℱ U → IsRoughOpen ℒ (f '' U) := by
  constructor
  · rintro ⟨g, hleft, hright, hf, hg⟩
    refine ⟨⟨hleft.injective, hright.surjective⟩, hf, fun U hU ↦ ?_⟩
    have himg : f '' U = g ⁻¹' U := by
      ext y
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [hleft x] using hx, fun hy ↦ ⟨g y, hy, hright y⟩⟩
    rw [himg]; exact hg U hU
  · rintro ⟨hbij, hf, himg⟩
    let e : X ≃ Y := Equiv.ofBijective f hbij
    refine ⟨e.symm, e.left_inv, e.right_inv, hf, fun U hU ↦ ?_⟩
    rw [← e.image_eq_preimage_symm U]; exact himg U hU

/-- Bundled **rough homeomorphism** between `(X, ℱ)` and `(Y, ℒ)`: an equivalence `X ≃ Y` whose
forward map is `(ℱ, ℒ)`-continuous and whose inverse map is `(ℒ, ℱ)`-continuous. -/
structure RoughHomeomorph (ℱ : RoughFamily X) (ℒ : RoughFamily Y) extends X ≃ Y where
  /-- Forward rough continuity with roughness `(ℱ, ℒ)`. -/
  roughContinuous_toFun : IsRoughContinuous ℱ ℒ toFun
  /-- Inverse rough continuity with roughness `(ℒ, ℱ)`. -/
  roughContinuous_invFun : IsRoughContinuous ℒ ℱ invFun

namespace RoughHomeomorph

/-- The underlying `Equiv` determines a `RoughHomeomorph`. -/
theorem toEquiv_injective {ℱ : RoughFamily X} {ℒ : RoughFamily Y} :
    Function.Injective (toEquiv : RoughHomeomorph ℱ ℒ → X ≃ Y)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `EquivLike` instance on `RoughHomeomorph ℱ ℒ`. -/
instance instEquivLike {ℱ : RoughFamily X} {ℒ : RoughFamily Y} :
    EquivLike (RoughHomeomorph ℱ ℒ) X Y where
  coe h := h.toEquiv
  inv h := h.toEquiv.symm
  left_inv h := h.left_inv
  right_inv h := h.right_inv
  coe_injective' _ _ H _ := toEquiv_injective <| DFunLike.ext' H

/-- Pointwise extensionality for `RoughHomeomorph`. -/
@[ext] theorem ext {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {e₁ e₂ : RoughHomeomorph ℱ ℒ}
    (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Identity rough homeomorphism on `(X, ℱ)`. -/
def refl (ℱ : RoughFamily X) : RoughHomeomorph ℱ ℱ where
  toEquiv := Equiv.refl X
  roughContinuous_toFun := by exact isRoughContinuous_id ℱ
  roughContinuous_invFun := by exact isRoughContinuous_id ℱ

/-- Inverse rough homeomorphism from `(Y, ℒ)` to `(X, ℱ)`. -/
@[symm] def symm {ℱ : RoughFamily X} {ℒ : RoughFamily Y} (e : RoughHomeomorph ℱ ℒ) :
    RoughHomeomorph ℒ ℱ where
  toEquiv := e.toEquiv.symm
  roughContinuous_toFun := by exact e.roughContinuous_invFun
  roughContinuous_invFun := by exact e.roughContinuous_toFun

/-- Composition of rough homeomorphisms. -/
@[trans] def trans {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {ℳ : RoughFamily Z}
    (e₁ : RoughHomeomorph ℱ ℒ) (e₂ : RoughHomeomorph ℒ ℳ) : RoughHomeomorph ℱ ℳ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  roughContinuous_toFun := by exact e₂.roughContinuous_toFun.comp e₁.roughContinuous_toFun
  roughContinuous_invFun := by exact e₁.roughContinuous_invFun.comp e₂.roughContinuous_invFun

/-- Evaluation of `RoughHomeomorph.refl`. -/
@[simp] lemma refl_apply (ℱ : RoughFamily X) (x : X) : RoughHomeomorph.refl ℱ x = x := rfl

/-- Evaluation of `RoughHomeomorph.trans`. -/
@[simp] lemma trans_apply {ℱ : RoughFamily X} {ℒ : RoughFamily Y} {ℳ : RoughFamily Z}
    (e₁ : RoughHomeomorph ℱ ℒ) (e₂ : RoughHomeomorph ℒ ℳ) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Double inverse of a `RoughHomeomorph` is the original map. -/
@[simp] lemma symm_symm {ℱ : RoughFamily X} {ℒ : RoughFamily Y} (e : RoughHomeomorph ℱ ℒ) :
    e.symm.symm = e := rfl

/-- Applying `e` after `e.symm` is the identity. -/
@[simp] lemma apply_symm_apply {ℱ : RoughFamily X} {ℒ : RoughFamily Y} (e : RoughHomeomorph ℱ ℒ)
    (y : Y) : e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Applying `e.symm` after `e` is the identity. -/
@[simp] lemma symm_apply_apply {ℱ : RoughFamily X} {ℒ : RoughFamily Y} (e : RoughHomeomorph ℱ ℒ)
    (x : X) : e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Image under `e` equals preimage under `e.symm`. -/
lemma image_eq_preimage_symm {ℱ : RoughFamily X} {ℒ : RoughFamily Y} (e : RoughHomeomorph ℱ ℒ)
    (U : Set X) : e '' U = e.symm ⁻¹' U := e.toEquiv.image_eq_preimage_symm U

/-- Preimage under a `RoughHomeomorph` preserves and reflects rough openness. -/
@[simp] theorem preimage_isRoughOpen_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (e : RoughHomeomorph ℱ ℒ) {V : Set Y} :
    IsRoughOpen ℱ (e ⁻¹' V) ↔ IsRoughOpen ℒ V := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.roughContinuous_toFun V h⟩
  have hpre : e.symm ⁻¹' (e ⁻¹' V) = V := by ext y; simp
  exact hpre ▸ e.roughContinuous_invFun (e ⁻¹' V) h

/-- Image under a `RoughHomeomorph` preserves and reflects rough openness. -/
@[simp] theorem image_isRoughOpen_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (e : RoughHomeomorph ℱ ℒ) {U : Set X} :
    IsRoughOpen ℒ (e '' U) ↔ IsRoughOpen ℱ U := by
  rw [e.image_eq_preimage_symm]; exact e.symm.preimage_isRoughOpen_iff

/-- Preimage under a `RoughHomeomorph` preserves and reflects rough closedness. -/
@[simp] theorem preimage_isRoughClosed_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (e : RoughHomeomorph ℱ ℒ) {A : Set Y} :
    IsRoughClosed ℱ (e ⁻¹' A) ↔ IsRoughClosed ℒ A := by
  rw [isRoughClosed_iff_isRoughOpen_compl, isRoughClosed_iff_isRoughOpen_compl, ← preimage_compl]
  exact e.preimage_isRoughOpen_iff

/-- Image under a `RoughHomeomorph` preserves and reflects rough closedness. -/
@[simp] theorem image_isRoughClosed_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (e : RoughHomeomorph ℱ ℒ) {A : Set X} :
    IsRoughClosed ℒ (e '' A) ↔ IsRoughClosed ℱ A := by
  rw [e.image_eq_preimage_symm]; exact e.symm.preimage_isRoughClosed_iff

/-- Every bundled `RoughHomeomorph` satisfies `IsRoughHomeomorph`. -/
theorem isRoughHomeomorph {ℱ : RoughFamily X} {ℒ : RoughFamily Y} (e : RoughHomeomorph ℱ ℒ) :
    IsRoughHomeomorph ℱ ℒ e :=
  ⟨e.symm, e.left_inv, e.right_inv, e.roughContinuous_toFun, e.roughContinuous_invFun⟩

/-- Equivalence between `RoughHomeomorph ⊥ ⊥` and ordinary homeomorphisms `X ≃ₜ Y`. -/
def equivHomeomorphBot :
    RoughHomeomorph (⊥ : RoughFamily X) (⊥ : RoughFamily Y) ≃ (X ≃ₜ Y) where
  toFun e :=
    { toEquiv := e.toEquiv
      continuous_toFun := by exact e.roughContinuous_toFun.continuous_of_right_bot
      continuous_invFun := by exact e.roughContinuous_invFun.continuous_of_right_bot }
  invFun h :=
    { toEquiv := h.toEquiv
      roughContinuous_toFun := by exact isRoughContinuous_bot_bot_iff.mpr h.continuous_toFun
      roughContinuous_invFun := by exact isRoughContinuous_bot_bot_iff.mpr h.continuous_invFun }
  left_inv e := by ext x; rfl
  right_inv h := by ext x; rfl

end RoughHomeomorph

/-- Bundled `RoughHomeomorph` promoted from `IsRoughHomeomorph`. -/
noncomputable def IsRoughHomeomorph.roughHomeomorph {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} (hf : IsRoughHomeomorph ℱ ℒ f) : RoughHomeomorph ℱ ℒ := by
  have h := isRoughHomeomorph_iff_bijective_and_image_isRoughOpen.mp hf
  refine
    { toEquiv := Equiv.ofBijective f h.1
      roughContinuous_toFun := h.2.1
      roughContinuous_invFun := fun U hU ↦ ?_ }
  change IsRoughOpen ℒ ((Equiv.ofBijective f h.1).symm ⁻¹' U)
  rw [← (Equiv.ofBijective f h.1).image_eq_preimage_symm U]
  exact h.2.2 U hU

/-- At singleton rough families `(⊥, ⊥)`, `IsRoughHomeomorph` coincides with `IsHomeomorph`. -/
@[simp] theorem isRoughHomeomorph_bot_bot_iff {f : X → Y} :
    IsRoughHomeomorph (⊥ : RoughFamily X) (⊥ : RoughFamily Y) f ↔ IsHomeomorph f := by
  constructor
  · rintro ⟨g, hleft, hright, hf, hg⟩
    let h : X ≃ₜ Y :=
      { toFun := f, invFun := g, left_inv := hleft, right_inv := hright
        continuous_toFun := hf.continuous_of_right_bot
        continuous_invFun := hg.continuous_of_right_bot }
    exact h.isHomeomorph
  · intro hf
    exact ⟨hf.homeomorph.symm, hf.homeomorph.left_inv, hf.homeomorph.right_inv,
      isRoughContinuous_bot_bot_iff.mpr hf.continuous,
      isRoughContinuous_bot_bot_iff.mpr hf.homeomorph.symm.continuous⟩

/-- On discrete `Bool`, `(⊤, ⊤)`-homeomorphisms coincide with ordinary homeomorphisms despite
`(⊤ : RoughFamily Bool) ≠ ⊥`. -/
theorem counterexample_roughHomeomorph_iff_homeomorph_bool_top :
    (⊤ : RoughFamily Bool) ≠ ⊥ ∧
      (∀ f : Bool → Bool,
        IsRoughHomeomorph (⊤ : RoughFamily Bool) (⊤ : RoughFamily Bool) f ↔ IsHomeomorph f) := by
  refine ⟨counterexample_cor2_i_bool_top.1, fun f ↦ ?_⟩
  have hrc := counterexample_cor2_i_bool_top.2
  refine ⟨fun ⟨g, hleft, hright, _, _⟩ ↦
      ⟨continuous_of_discreteTopology, fun _ _ ↦ isOpen_discrete _,
        ⟨hleft.injective, hright.surjective⟩⟩,
    fun hf ↦ ⟨hf.homeomorph.symm, hf.homeomorph.left_inv, hf.homeomorph.right_inv,
      (hrc f).mpr hf.continuous, (hrc hf.homeomorph.symm).mpr hf.homeomorph.symm.continuous⟩⟩

/-- Two spaces equipped with rough families `(X, ℱ)` and `(Y, ℒ)` are **rough homeomorphic** if
there exists a rough homeomorphism between them. -/
def AreRoughHomeomorphic (ℱ : RoughFamily X) (ℒ : RoughFamily Y) : Prop :=
  Nonempty (RoughHomeomorph ℱ ℒ)

/-- Definitional equation for `AreRoughHomeomorphic`. -/
lemma areRoughHomeomorphic_def (ℱ : RoughFamily X) (ℒ : RoughFamily Y) :
    AreRoughHomeomorphic ℱ ℒ = Nonempty (RoughHomeomorph ℱ ℒ) := rfl

/-- Unfolding characterization of `AreRoughHomeomorphic`. -/
@[grind =] lemma areRoughHomeomorphic_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y} :
    AreRoughHomeomorphic ℱ ℒ ↔ Nonempty (RoughHomeomorph ℱ ℒ) := Iff.rfl

/-- Reflexivity of `AreRoughHomeomorphic`. -/
theorem AreRoughHomeomorphic.refl (ℱ : RoughFamily X) : AreRoughHomeomorphic ℱ ℱ :=
  ⟨RoughHomeomorph.refl ℱ⟩

/-- Symmetry of `AreRoughHomeomorphic`. -/
@[symm] theorem AreRoughHomeomorphic.symm {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (h : AreRoughHomeomorphic ℱ ℒ) : AreRoughHomeomorphic ℒ ℱ :=
  h.map RoughHomeomorph.symm

/-- Transitivity of `AreRoughHomeomorphic`. -/
@[trans] theorem AreRoughHomeomorphic.trans {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {ℳ : RoughFamily Z} (h₁ : AreRoughHomeomorphic ℱ ℒ) (h₂ : AreRoughHomeomorphic ℒ ℳ) :
    AreRoughHomeomorphic ℱ ℳ := by
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩; exact ⟨e₁.trans e₂⟩

/-- At `(⊥, ⊥)`, `AreRoughHomeomorphic` is equivalent to `Nonempty (X ≃ₜ Y)`. -/
@[simp] theorem areRoughHomeomorphic_bot_bot_iff :
    AreRoughHomeomorphic (⊥ : RoughFamily X) (⊥ : RoughFamily Y) ↔ Nonempty (X ≃ₜ Y) :=
  RoughHomeomorph.equivHomeomorphBot.nonempty_congr

end RoughHomeomorph

/-! ### Euclidean `ℝ` and `SorgenfreyLine` are rough homeomorphic without being homeomorphic -/

section Example6

open TopologicalSpace.SorgenfreyLine

/-- Euclidean `ℝ` and `SorgenfreyLine` admit no homeomorphism, because `ℝ` is second-countable
whereas `SorgenfreyLine` is not. -/
theorem isEmpty_homeomorph_real_sorgenfreyLine : IsEmpty (ℝ ≃ₜ SorgenfreyLine) :=
  ⟨fun h ↦ SorgenfreyLine.not_secondCountableTopology h.symm.secondCountableTopology⟩

/-- Euclidean `ℝ` and `SorgenfreyLine` are not homeomorphic. -/
theorem not_nonempty_homeomorph_real_sorgenfreyLine : ¬ Nonempty (ℝ ≃ₜ SorgenfreyLine) :=
  not_nonempty_iff.mpr isEmpty_homeomorph_real_sorgenfreyLine

/-- Symmetric closed-interval rough family `x ↦ [-|x|, |x|]` on Euclidean `ℝ`. -/
def symmIccRealRoughFamily : RoughFamily ℝ where
  toFun x := Set.Icc (-|x|) |x|
  mem_self x := by exact ⟨neg_abs_le x, le_abs_self x⟩

/-- Definitional equation for `symmIccRealRoughFamily`. -/
lemma symmIccRealRoughFamily_def :
    (symmIccRealRoughFamily : ℝ → Set ℝ) = fun x ↦ Set.Icc (-|x|) |x| := rfl

/-- Pointwise evaluation of `symmIccRealRoughFamily`. -/
@[simp, grind =] lemma symmIccRealRoughFamily_apply (x : ℝ) :
    symmIccRealRoughFamily x = Set.Icc (-|x|) |x| := rfl

/-- Piecewise sign description of `symmIccRealRoughFamily`: `[-x, x]` for `x ≥ 0` and `[x, -x]` for
`x < 0`. -/
theorem symmIccRealRoughFamily_eq_ite (x : ℝ) :
    symmIccRealRoughFamily x = if 0 ≤ x then Set.Icc (-x) x else Set.Icc x (-x) := by
  rw [symmIccRealRoughFamily_apply]
  split_ifs with hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx), neg_neg]

/-- Symmetric closed-interval rough family `y ↦ [-|y|, |y|]` on `SorgenfreyLine`. -/
noncomputable def symmIccSorgenfreyRoughFamily : RoughFamily SorgenfreyLine where
  toFun y := Set.Icc (ofReal (-|y.toReal|)) (ofReal |y.toReal|)
  mem_self y := by
    rw [Set.mem_Icc, ← toReal_le_toReal, ← toReal_le_toReal, toReal_ofReal, toReal_ofReal]
    exact ⟨neg_abs_le y.toReal, le_abs_self y.toReal⟩

/-- Definitional equation for `symmIccSorgenfreyRoughFamily`. -/
lemma symmIccSorgenfreyRoughFamily_def :
    (symmIccSorgenfreyRoughFamily : SorgenfreyLine → Set SorgenfreyLine) =
      fun y ↦ Set.Icc (ofReal (-|y.toReal|)) (ofReal |y.toReal|) := rfl

/-- Pointwise evaluation of `symmIccSorgenfreyRoughFamily`. -/
@[simp, grind =] lemma symmIccSorgenfreyRoughFamily_apply (y : SorgenfreyLine) :
    symmIccSorgenfreyRoughFamily y = Set.Icc (ofReal (-|y.toReal|)) (ofReal |y.toReal|) := rfl

private lemma mem_symmIccSorgenfrey_iff {y z : SorgenfreyLine} :
    z ∈ symmIccSorgenfreyRoughFamily y ↔ -|y.toReal| ≤ z.toReal ∧ z.toReal ≤ |y.toReal| := by
  rw [symmIccSorgenfreyRoughFamily_apply, Set.mem_Icc, ← toReal_le_toReal, ← toReal_le_toReal,
    toReal_ofReal, toReal_ofReal]

private lemma isRoughOpen_sorgenfrey_Ioo_symm (r : ℝ) :
    IsRoughOpen symmIccSorgenfreyRoughFamily (Set.Ioo (ofReal (-r)) (ofReal r)) := by
  rw [isRoughOpen_iff]
  have hpre : Set.Ioo (ofReal (-r)) (ofReal r) = SorgenfreyLine.toReal ⁻¹' Set.Ioo (-r) r := by
    ext z
    rw [Set.mem_Ioo, mem_preimage, Set.mem_Ioo, ← toReal_lt_toReal, ← toReal_lt_toReal,
      toReal_ofReal, toReal_ofReal]
  refine ⟨hpre ▸ isOpen_Ioo.preimage SorgenfreyLine.continuous_toReal, fun y hy z hz ↦ ?_⟩
  rw [hpre, mem_preimage, Set.mem_Ioo] at hy ⊢
  rw [mem_symmIccSorgenfrey_iff] at hz
  have hy_abs : |y.toReal| < r := abs_lt.mpr hy
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma isRoughOpen_real_Ioo_symm (r : ℝ) :
    IsRoughOpen symmIccRealRoughFamily (Set.Ioo (-r) r) := by
  rw [isRoughOpen_iff]
  refine ⟨isOpen_Ioo, fun x hx z hz ↦ ?_⟩
  rw [Set.mem_Ioo] at hx ⊢
  rw [symmIccRealRoughFamily_apply, Set.mem_Icc] at hz
  have hx_abs : |x| < r := abs_lt.mpr hx
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private lemma eq_univ_or_exists_Ioo_of_isRoughOpen_sorgenfrey {V : Set SorgenfreyLine}
    (hV : IsRoughOpen symmIccSorgenfreyRoughFamily V) :
    V = Set.univ ∨ ∃ r : ℝ, 0 ≤ r ∧ V = Set.Ioo (ofReal (-r)) (ofReal r) := by
  by_cases hVne : V.Nonempty
  · let S : Set ℝ := (fun y : SorgenfreyLine ↦ |y.toReal|) '' V
    have hSne : S.Nonempty := hVne.image _
    by_cases hBdd : BddAbove S
    · let r : ℝ := sSup S
      rcases hVne with ⟨y₀, hy₀⟩
      have hr0 : 0 ≤ r := le_trans (abs_nonneg y₀.toReal) (le_csSup hBdd ⟨y₀, hy₀, rfl⟩)
      refine Or.inr ⟨r, hr0, Subset.antisymm (fun y hy ↦ ?_) (fun x hx ↦ ?_)⟩
      · have hle : |y.toReal| ≤ r := le_csSup hBdd ⟨y, hy, rfl⟩
        have hne_r : |y.toReal| ≠ r := by
          intro heq
          have hr_in : ofReal r ∈ symmIccSorgenfreyRoughFamily y := by
            rw [mem_symmIccSorgenfrey_iff, toReal_ofReal, heq]; exact ⟨by linarith, le_rfl⟩
          have hrV : ofReal r ∈ V := hV.subset_of_mem hy hr_in
          rcases SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hV.isOpen (ofReal r) hrV with
            ⟨b, hrb, hbV⟩
          have hrb' : r < b.toReal := by rwa [← toReal_lt_toReal, toReal_ofReal] at hrb
          let m : SorgenfreyLine := ofReal ((r + b.toReal) / 2)
          have hmIco : m ∈ Set.Ico (ofReal r) b := by
            rw [Set.mem_Ico, ← toReal_le_toReal, ← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]
            exact ⟨by linarith, by linarith⟩
          have hmS : |m.toReal| ≤ r := le_csSup hBdd ⟨m, hbV hmIco, rfl⟩
          have hm_gt : r < |m.toReal| :=
            lt_of_lt_of_le (by rw [toReal_ofReal]; linarith) (le_abs_self m.toReal)
          linarith
        rw [Set.mem_Ioo, ← toReal_lt_toReal, ← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]
        exact abs_lt.mp (lt_of_le_of_ne hle hne_r)
      · rw [Set.mem_Ioo, ← toReal_lt_toReal, ← toReal_lt_toReal, toReal_ofReal, toReal_ofReal] at hx
        rcases (lt_csSup_iff hBdd hSne).mp (abs_lt.mpr hx) with ⟨_, ⟨y, hyV, rfl⟩, hxy⟩
        exact hV.subset_of_mem hyV (mem_symmIccSorgenfrey_iff.mpr (abs_le.mp hxy.le))
    · refine Or.inl (eq_univ_of_forall fun x ↦ ?_)
      rcases not_bddAbove_iff.mp hBdd |x.toReal| with ⟨_, ⟨y, hyV, rfl⟩, hxy⟩
      exact hV.subset_of_mem hyV (mem_symmIccSorgenfrey_iff.mpr (abs_le.mp hxy.le))
  · refine Or.inr ⟨0, le_rfl, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hVne, neg_zero, Set.Ioo_self]

/-- Exact classification of `symmIccSorgenfreyRoughFamily`-open subsets of `SorgenfreyLine`:
either `Set.univ` or a symmetric open interval `(min (-a) a, max (-a) a)`. -/
theorem isRoughOpen_symmIccSorgenfreyRoughFamily_iff {V : Set SorgenfreyLine} :
    IsRoughOpen symmIccSorgenfreyRoughFamily V ↔
      V = Set.univ ∨ ∃ a : SorgenfreyLine, V = Set.Ioo (min (-a) a) (max (-a) a) := by
  constructor
  · intro hV
    rcases eq_univ_or_exists_Ioo_of_isRoughOpen_sorgenfrey hV with rfl | ⟨r, hr0, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨ofReal r, ?_⟩
      rw [← ofReal_neg, min_eq_left (ofReal_le_ofReal.mpr (by linarith)),
        max_eq_right (ofReal_le_ofReal.mpr (by linarith))]
  · rintro (rfl | ⟨a, rfl⟩)
    · exact isRoughOpen_univ _
    · have hmin : min (-a) a = ofReal (-|a.toReal|) := by
        apply SorgenfreyLine.ext
        rcases le_total 0 a.toReal with ha | ha
        · rw [min_eq_left (by rw [← toReal_le_toReal, toReal_neg]; linarith), toReal_neg,
            toReal_ofReal, abs_of_nonneg ha]
        · rw [min_eq_right (by rw [← toReal_le_toReal, toReal_neg]; linarith), toReal_ofReal,
            abs_of_nonpos ha, neg_neg]
      have hmax : max (-a) a = ofReal |a.toReal| := by
        apply SorgenfreyLine.ext
        rcases le_total 0 a.toReal with ha | ha
        · rw [max_eq_right (by rw [← toReal_le_toReal, toReal_neg]; linarith), toReal_ofReal,
            abs_of_nonneg ha]
        · rw [max_eq_left (by rw [← toReal_le_toReal, toReal_neg]; linarith), toReal_neg,
            toReal_ofReal, abs_of_nonpos ha]
      rw [hmin, hmax]; exact isRoughOpen_sorgenfrey_Ioo_symm |a.toReal|

/-- A subset `V` of `SorgenfreyLine` is `symmIccSorgenfreyRoughFamily`-open if and only if
`ofReal ⁻¹' V` is `symmIccRealRoughFamily`-open in Euclidean `ℝ`. -/
theorem isRoughOpen_symmIccSorgenfrey_iff_preimage_ofReal {V : Set SorgenfreyLine} :
    IsRoughOpen symmIccSorgenfreyRoughFamily V ↔
      IsRoughOpen symmIccRealRoughFamily (ofReal ⁻¹' V) := by
  constructor
  · intro hV
    rcases eq_univ_or_exists_Ioo_of_isRoughOpen_sorgenfrey hV with rfl | ⟨r, _, rfl⟩
    · exact isRoughOpen_univ _
    · have hpre : ofReal ⁻¹' Set.Ioo (ofReal (-r)) (ofReal r) = Set.Ioo (-r) r := by
        ext x; rw [mem_preimage, Set.mem_Ioo, Set.mem_Ioo, ofReal_lt_ofReal, ofReal_lt_ofReal]
      rw [hpre]; exact isRoughOpen_real_Ioo_symm r
  · intro hU
    have hV : IsRoughOpen symmIccSorgenfreyRoughFamily
        (SorgenfreyLine.toReal ⁻¹' (ofReal ⁻¹' V)) := by
      rw [isRoughOpen_iff]
      refine ⟨hU.isOpen.preimage SorgenfreyLine.continuous_toReal, fun y hy z hz ↦ ?_⟩
      have hyU : y.toReal ∈ ofReal ⁻¹' V := by simpa using hy
      have hzIcc : z.toReal ∈ symmIccRealRoughFamily y.toReal := by
        rw [symmIccRealRoughFamily_apply]; exact mem_symmIccSorgenfrey_iff.mp hz
      simpa using hU.subset_of_mem hyU hzIcc
    have heq : SorgenfreyLine.toReal ⁻¹' (ofReal ⁻¹' V) = V := by ext y; simp
    rwa [heq] at hV

/-- Exact classification of `symmIccRealRoughFamily`-open subsets of Euclidean `ℝ`: either
`Set.univ` or a symmetric open interval `(min (-a) a, max (-a) a)`. -/
theorem isRoughOpen_symmIccRealRoughFamily_iff {U : Set ℝ} :
    IsRoughOpen symmIccRealRoughFamily U ↔
      U = Set.univ ∨ ∃ a : ℝ, U = Set.Ioo (min (-a) a) (max (-a) a) := by
  have hiff : IsRoughOpen symmIccRealRoughFamily U ↔
      IsRoughOpen symmIccSorgenfreyRoughFamily (SorgenfreyLine.toReal ⁻¹' U) := by
    rw [isRoughOpen_symmIccSorgenfrey_iff_preimage_ofReal]; rfl
  rw [hiff]
  constructor
  · intro hV
    rcases eq_univ_or_exists_Ioo_of_isRoughOpen_sorgenfrey hV with heq | ⟨r, hr0, heq⟩
    · refine Or.inl (eq_univ_of_forall fun x ↦ ?_)
      have hx : ofReal x ∈ SorgenfreyLine.toReal ⁻¹' U := by simp [heq]
      simpa using hx
    · refine Or.inr ⟨r, ?_⟩
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      ext x
      have hx : ofReal x ∈ SorgenfreyLine.toReal ⁻¹' U ↔
          ofReal x ∈ Set.Ioo (ofReal (-r)) (ofReal r) := by rw [heq]
      rwa [mem_preimage, toReal_ofReal, Set.mem_Ioo, ofReal_lt_ofReal, ofReal_lt_ofReal,
        ← Set.mem_Ioo] at hx
  · rintro (rfl | ⟨a, rfl⟩)
    · exact isRoughOpen_univ _
    · rw [isRoughOpen_symmIccSorgenfrey_iff_preimage_ofReal]
      have hmin : min (-a) a = -|a| := by
        rcases le_total 0 a with ha | ha
        · rw [min_eq_left (by linarith), abs_of_nonneg ha]
        · rw [min_eq_right (by linarith), abs_of_nonpos ha, neg_neg]
      have hmax : max (-a) a = |a| := by
        rcases le_total 0 a with ha | ha
        · rw [max_eq_right (by linarith), abs_of_nonneg ha]
        · rw [max_eq_left (by linarith), abs_of_nonpos ha]
      change IsRoughOpen symmIccRealRoughFamily (Set.Ioo (min (-a) a) (max (-a) a))
      rw [hmin, hmax]; exact isRoughOpen_real_Ioo_symm |a|

/-- Explicit rough homeomorphism `x ↦ ofReal (-x)` between `(ℝ, symmIccRealRoughFamily)` and
`(SorgenfreyLine, symmIccSorgenfreyRoughFamily)`. -/
noncomputable def example6RoughHomeomorph :
    RoughHomeomorph symmIccRealRoughFamily symmIccSorgenfreyRoughFamily where
  toFun x := ofReal (-x)
  invFun y := -y.toReal
  left_inv x := by simp
  right_inv y := by simp
  roughContinuous_toFun := by
    intro V hV
    have hU : IsRoughOpen symmIccRealRoughFamily (ofReal ⁻¹' V) :=
      isRoughOpen_symmIccSorgenfrey_iff_preimage_ofReal.mp hV
    have hsym : (fun x : ℝ ↦ ofReal (-x)) ⁻¹' V = ofReal ⁻¹' V := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hneg : -(-x) ∈ symmIccRealRoughFamily (-x) := by
          rw [symmIccRealRoughFamily_apply, abs_neg, neg_neg]
          exact ⟨neg_abs_le x, le_abs_self x⟩
        simpa using hU.subset_of_mem hx hneg
      · have hneg : -x ∈ symmIccRealRoughFamily x := by
          rw [symmIccRealRoughFamily_apply]
          exact ⟨by linarith [le_abs_self x], by linarith [neg_abs_le x]⟩
        exact hU.subset_of_mem hx hneg
    rw [hsym]; exact hU
  roughContinuous_invFun := by
    intro U hU
    rw [isRoughOpen_symmIccSorgenfrey_iff_preimage_ofReal]
    have hsym : ofReal ⁻¹' ((fun y : SorgenfreyLine ↦ -y.toReal) ⁻¹' U) = U := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hx' : -x ∈ U := by simpa using hx
        have hneg : -(-x) ∈ symmIccRealRoughFamily (-x) := by
          rw [symmIccRealRoughFamily_apply, abs_neg, neg_neg]
          exact ⟨neg_abs_le x, le_abs_self x⟩
        simpa using hU.subset_of_mem hx' hneg
      · have hneg : -x ∈ symmIccRealRoughFamily x := by
          rw [symmIccRealRoughFamily_apply]
          exact ⟨by linarith [le_abs_self x], by linarith [neg_abs_le x]⟩
        simpa using hU.subset_of_mem hx hneg
    rw [hsym]; exact hU

/-- Forward evaluation of `example6RoughHomeomorph`. -/
@[simp] theorem example6RoughHomeomorph_apply (x : ℝ) :
    example6RoughHomeomorph x = ofReal (-x) := rfl

/-- Inverse evaluation of `example6RoughHomeomorph`. -/
@[simp] theorem example6RoughHomeomorph_symm_apply (y : SorgenfreyLine) :
    example6RoughHomeomorph.symm y = -y.toReal := rfl

/-- Euclidean `ℝ` and `SorgenfreyLine` are rough homeomorphic under the symmetric closed-interval
rough family `x ↦ [-|x|, |x|]`. -/
theorem areRoughHomeomorphic_real_sorgenfreyLine :
    AreRoughHomeomorphic symmIccRealRoughFamily symmIccSorgenfreyRoughFamily :=
  ⟨example6RoughHomeomorph⟩

/-- Combined headline witness: Euclidean `ℝ` and `SorgenfreyLine` are rough homeomorphic under
`x ↦ [-|x|, |x|]` despite not being homeomorphic in the usual sense. -/
theorem example6_roughHomeomorphic_not_homeomorphic :
    AreRoughHomeomorphic symmIccRealRoughFamily symmIccSorgenfreyRoughFamily ∧
      ¬ Nonempty (ℝ ≃ₜ SorgenfreyLine) :=
  ⟨areRoughHomeomorphic_real_sorgenfreyLine, not_nonempty_homeomorph_real_sorgenfreyLine⟩

end Example6

end Papers.arxiv_2607_22018
