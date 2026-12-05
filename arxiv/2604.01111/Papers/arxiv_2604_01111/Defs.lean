module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Further results on modularity in evolution algebras", arXiv:2604.01111,
   https://arxiv.org/abs/2604.01111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Ideal
public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import PaperLib.FieldTheory.OrderedField.EuclideanField.Basic
public import PaperLib.Order.Lattice.ForbiddenSublattice
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.ModularLattice
import PaperLib.Algebra.EvolutionAlgebra.Support
import PaperLib.Algebra.NonAssoc.Series
import Mathlib.Algebra.Group.InjSurj
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Lattice Invariance for Modular Evolution Algebras

Foundational definitions and structural lemmas for studying modularity of the subalgebra lattice
of evolution algebras: quasi-ideals, complete flags of subalgebras, supersolvability,
quotient non-associative algebras by two-sided ideals (`NonAssocAlgebra.Ideal`), preservation
of subalgebra-lattice modularity under isomorphism, subalgebras, and quotients, and the
three-dimensional supersolvable regular evolution algebra model.

## Main declarations

- **Quasi-ideals and flags**: `IsQuasiIdeal`, `isQuasiIdeal_of_isTwoSidedIdealSubmodule`,
  `isQuasiIdeal_of_finrank_eq_pred`, `isModularLattice_of_forall_isQuasiIdeal`,
  `HasCompleteSubalgebraFlag`, `hasCompleteSubalgebraFlag_of_isSolvable`, `IsSupersolvable`,
  `IsSupersolvable.hasCompleteSubalgebraFlag`
- **Lattice invariance and quotients**: `isModularLattice_subalgebra_congr`,
  `isModularLattice_subalgebra_of_subalgebra`, `isModularLattice_subalgebra_map_surjective`,
  `isModularLattice_subalgebra_of_finrank_le_two`
- **Basic ideals and annihilators**: `annihilator_eq_span_mul_self_eq_zero`,
  `basicIdealQuotientBasis`, `isNaturalBasis_basicIdealQuotientBasis`
- **3D supersolvable regular evolution algebras**: `regSupersolvableMatrix`,
  `RegSupersolvableAlg`, `regSupersolvableAlg_mul_apply`, `regSupersolvableAlg_mul_zero`,
  `regSupersolvableAlg_mul_one`, `regSupersolvableAlg_mul_two`

## Source correspondence

- `modularity_evolution.tex` (`arXiv:2604.01111`):
  - `\eqref{eq:mod}`: `IsModularLattice (NonUnitalSubalgebra K E)`.
  - Section 2 (`\label{sec:2}`, lines 162–226): `annihilator_eq_span_mul_self_eq_zero`,
    `basicIdealQuotientBasis`, `isNaturalBasis_basicIdealQuotientBasis`, `IsQuasiIdeal`,
    `HasCompleteSubalgebraFlag`, `hasCompleteSubalgebraFlag_of_isSolvable`.
  - Section 4 (`\label{sec:4}`, lines 382–414): `IsSupersolvable`,
    `IsSupersolvable.hasCompleteSubalgebraFlag` (`\label{rem:qi_super}`),
    `regSupersolvableMatrix`, `RegSupersolvableAlg`.
-/

namespace Papers.arxiv_2604_01111

open EvolutionAlgebra NonAssocAlgebra

public section

/-- A field `K` is *quadratically closed* if every element of `K` is a square. -/
class IsQuadraticallyClosed (K : Type*) [Field K] : Prop where
  isSquare : ∀ a : K, IsSquare a

instance (priority := 100) isQuadraticallyClosed_of_isAlgClosed (K : Type*) [Field K]
    [IsAlgClosed K] : IsQuadraticallyClosed K where
  isSquare := IsAlgClosed.isSquare

/-! ### 1. Quasi-ideals, complete flags, and supersolvability -/

section QuasiIdealAndFlag

variable (K E : Type*) [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E]

/-- A subalgebra `U` of `E` is a *quasi-ideal* if `⟨U, V⟩ = U + V` as submodules for every
subalgebra `V` of `E`. -/
def IsQuasiIdeal (U : NonUnitalSubalgebra K E) : Prop :=
  ∀ V : NonUnitalSubalgebra K E, (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule

theorem isQuasiIdeal_def (U : NonUnitalSubalgebra K E) :
    IsQuasiIdeal K E U =
      (∀ V : NonUnitalSubalgebra K E, (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule) := by
  rfl

@[simp, grind =] theorem isQuasiIdeal_iff (U : NonUnitalSubalgebra K E) :
    IsQuasiIdeal K E U ↔
      ∀ V : NonUnitalSubalgebra K E, (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
  exact Iff.rfl

variable {K E} in
/-- Every two-sided ideal subalgebra is a quasi-ideal. -/
theorem isQuasiIdeal_of_isTwoSidedIdealSubmodule {U : NonUnitalSubalgebra K E}
    (hU : IsTwoSidedIdealSubmodule K U.toSubmodule) : IsQuasiIdeal K E U := by
  intro V
  apply le_antisymm
  · have hmul : ∀ x y : E, x ∈ U.toSubmodule ⊔ V.toSubmodule →
        y ∈ U.toSubmodule ⊔ V.toSubmodule → x * y ∈ U.toSubmodule ⊔ V.toSubmodule := by
      intro x y hx hy
      rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
      have h1 : u₁ * u₂ ∈ U.toSubmodule := hU.1 u₁ u₂ hu₂
      have h2 : u₁ * v₂ ∈ U.toSubmodule := hU.2 u₁ hu₁ v₂
      have h3 : v₁ * u₂ ∈ U.toSubmodule := hU.1 v₁ u₂ hu₂
      have h4 : v₁ * v₂ ∈ V.toSubmodule := V.mul_mem hv₁ hv₂
      have hsum : (u₁ + v₁) * (u₂ + v₂) =
          (u₁ * u₂ + u₁ * v₂ + v₁ * u₂) + v₁ * v₂ := by
        rw [add_mul, mul_add, mul_add]; abel
      rw [hsum]
      exact Submodule.add_mem_sup (U.toSubmodule.add_mem (U.toSubmodule.add_mem h1 h2) h3) h4
    let W : NonUnitalSubalgebra K E :=
      Submodule.toNonUnitalSubalgebra (U.toSubmodule ⊔ V.toSubmodule) hmul
    have hUW : U ≤ W := fun x hx ↦ Submodule.mem_sup_left hx
    have hVW : V ≤ W := fun x hx ↦ Submodule.mem_sup_right hx
    exact sup_le hUW hVW
  · exact sup_le (fun x hx ↦ (le_sup_left : U ≤ U ⊔ V) hx)
      (fun x hx ↦ (le_sup_right : V ≤ U ⊔ V) hx)

variable {K E} in
/-- In a finite-dimensional algebra, every subalgebra of codimension `1` is a quasi-ideal. -/
theorem isQuasiIdeal_of_finrank_eq_pred [FiniteDimensional K E] {U : NonUnitalSubalgebra K E}
    (hcodim : Module.finrank K U.toSubmodule + 1 = Module.finrank K E) : IsQuasiIdeal K E U := by
  intro V
  by_cases hVU : V ≤ U
  · have h1 : U ⊔ V = U := sup_of_le_left hVU
    have h2 : U.toSubmodule ⊔ V.toSubmodule = U.toSubmodule := sup_of_le_left hVU
    rw [h1, h2]
  · have hlt : U.toSubmodule < U.toSubmodule ⊔ V.toSubmodule := by
      refine lt_of_le_of_ne le_sup_left fun heq ↦ hVU fun x hx ↦ ?_
      change x ∈ U.toSubmodule; rw [heq]; exact Submodule.mem_sup_right hx
    have hfin1 : Module.finrank K U.toSubmodule <
        Module.finrank K ((U.toSubmodule ⊔ V.toSubmodule : Submodule K E)) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hfin2 : Module.finrank K ((U.toSubmodule ⊔ V.toSubmodule : Submodule K E)) ≤
        Module.finrank K E :=
      Submodule.finrank_le _
    have heqTop : U.toSubmodule ⊔ V.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    have hleTop : U.toSubmodule ⊔ V.toSubmodule ≤ (U ⊔ V).toSubmodule :=
      sup_le (fun x hx ↦ (le_sup_left : U ≤ U ⊔ V) hx)
        (fun x hx ↦ (le_sup_right : V ≤ U ⊔ V) hx)
    have htop1 : (U ⊔ V).toSubmodule = ⊤ := top_unique (heqTop ▸ hleTop)
    rw [heqTop, htop1]

variable {K E} in
/-- If every subalgebra of `E` is a quasi-ideal, then the subalgebra lattice of `E` is modular. -/
theorem isModularLattice_of_forall_isQuasiIdeal
    (hqi : ∀ U : NonUnitalSubalgebra K E, IsQuasiIdeal K E U) :
    IsModularLattice (NonUnitalSubalgebra K E) where
  sup_inf_le_assoc_of_le {U V W} hUW := by
    intro x hx
    change x ∈ ((U ⊔ V) ⊓ W).toSubmodule at hx
    have h1 : ((U ⊔ V) ⊓ W).toSubmodule = (U ⊔ (V ⊓ W)).toSubmodule := by
      have hinf₁ : ((U ⊔ V) ⊓ W).toSubmodule = (U ⊔ V).toSubmodule ⊓ W.toSubmodule := rfl
      have hinf₂ : (V ⊓ W).toSubmodule = V.toSubmodule ⊓ W.toSubmodule := rfl
      rw [hinf₁, hqi U V, hqi U (V ⊓ W), hinf₂]
      exact sup_inf_assoc_of_le V.toSubmodule hUW
    change x ∈ (U ⊔ (V ⊓ W)).toSubmodule
    rwa [← h1]

/-- A finite-dimensional algebra `E` admits a *complete flag of subalgebras* if there exists a
strictly increasing chain `0 = U₀ < U₁ < ⋯ < Uₙ = E` of subalgebras with `dim Uᵢ = i`. -/
def HasCompleteSubalgebraFlag : Prop :=
  Module.Finite K E ∧
    ∃ f : Fin (Module.finrank K E + 1) → NonUnitalSubalgebra K E,
      StrictMono f ∧
        ∀ i : Fin (Module.finrank K E + 1), Module.finrank K (f i).toSubmodule = i.val

omit [IsScalarTower K E E] [SMulCommClass K E E] in
theorem hasCompleteSubalgebraFlag_def :
    HasCompleteSubalgebraFlag K E =
      (Module.Finite K E ∧
        ∃ f : Fin (Module.finrank K E + 1) → NonUnitalSubalgebra K E,
          StrictMono f ∧
            ∀ i : Fin (Module.finrank K E + 1), Module.finrank K (f i).toSubmodule = i.val) := by
  rfl

omit [IsScalarTower K E E] [SMulCommClass K E E] in
@[simp, grind =] theorem hasCompleteSubalgebraFlag_iff :
    HasCompleteSubalgebraFlag K E ↔
      Module.Finite K E ∧
        ∃ f : Fin (Module.finrank K E + 1) → NonUnitalSubalgebra K E,
          StrictMono f ∧
            ∀ i : Fin (Module.finrank K E + 1), Module.finrank K (f i).toSubmodule = i.val := by
  exact Iff.rfl

/-- A finite-dimensional algebra `E` is *supersolvable* if it admits a complete flag of two-sided
ideals `0 = I₀ < I₁ < ⋯ < Iₙ = E` with `dim Iᵢ = i`. -/
def IsSupersolvable : Prop :=
  Module.Finite K E ∧
    ∃ f : Fin (Module.finrank K E + 1) → NonUnitalSubalgebra K E,
      StrictMono f ∧
        (∀ i : Fin (Module.finrank K E + 1), Module.finrank K (f i).toSubmodule = i.val) ∧
        ∀ i : Fin (Module.finrank K E + 1), IsTwoSidedIdealSubmodule K (f i).toSubmodule

omit [IsScalarTower K E E] [SMulCommClass K E E] in
theorem isSupersolvable_def :
    IsSupersolvable K E =
      (Module.Finite K E ∧
        ∃ f : Fin (Module.finrank K E + 1) → NonUnitalSubalgebra K E,
          StrictMono f ∧
            (∀ i : Fin (Module.finrank K E + 1), Module.finrank K (f i).toSubmodule = i.val) ∧
            ∀ i : Fin (Module.finrank K E + 1), IsTwoSidedIdealSubmodule K (f i).toSubmodule) := by
  rfl

omit [IsScalarTower K E E] [SMulCommClass K E E] in
@[simp, grind =] theorem isSupersolvable_iff :
    IsSupersolvable K E ↔
      Module.Finite K E ∧
        ∃ f : Fin (Module.finrank K E + 1) → NonUnitalSubalgebra K E,
          StrictMono f ∧
            (∀ i : Fin (Module.finrank K E + 1), Module.finrank K (f i).toSubmodule = i.val) ∧
            ∀ i : Fin (Module.finrank K E + 1), IsTwoSidedIdealSubmodule K (f i).toSubmodule := by
  exact Iff.rfl

variable {K E} in
omit [IsScalarTower K E E] [SMulCommClass K E E] in
/-- Every finite-dimensional supersolvable algebra admits a complete flag of subalgebras. -/
theorem IsSupersolvable.hasCompleteSubalgebraFlag (h : IsSupersolvable K E) :
    HasCompleteSubalgebraFlag K E := by
  obtain ⟨hfin, f, hmono, hdim, _⟩ := h
  exact ⟨hfin, f, hmono, hdim⟩

end QuasiIdealAndFlag

/-- Infinite-dimensional algebras such as `Polynomial K` do not admit complete subalgebra
flags. -/
theorem not_hasCompleteSubalgebraFlag_polynomial (K : Type*) [Field K] :
    ¬ HasCompleteSubalgebraFlag K (Polynomial K) := by
  rintro ⟨hfin, -⟩
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N := s.sup Polynomial.natDegree
  let L : Submodule K (Polynomial K) :=
    { carrier := {p | p.natDegree ≤ N}
      zero_mem' := by simp
      add_mem' := fun hp hq ↦ (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)
      smul_mem' := fun c _ hp ↦ (Polynomial.natDegree_smul_le c _).trans hp }
  have htop : (⊤ : Submodule K (Polynomial K)) ≤ L :=
    hs ▸ Submodule.span_le.mpr fun _ hp ↦ Finset.le_sup (f := Polynomial.natDegree) hp
  have hX : ((Polynomial.X : Polynomial K) ^ (N + 1)).natDegree ≤ N := htop Submodule.mem_top
  rw [Polynomial.natDegree_X_pow] at hX
  omega

/-- Infinite-dimensional algebras such as `Polynomial K` are not supersolvable. -/
theorem not_isSupersolvable_polynomial (K : Type*) [Field K] :
    ¬ IsSupersolvable K (Polynomial K) := fun h ↦
  not_hasCompleteSubalgebraFlag_polynomial K h.hasCompleteSubalgebraFlag

section SolvableFlag

variable {K E : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E]

omit [IsScalarTower K E E] [SMulCommClass K E E] in
private theorem exists_submodule_flag_above [FiniteDimensional K E] (W₀ : Submodule K E) :
    ∃ g : Fin (Module.finrank K E - Module.finrank K W₀ + 1) → Submodule K E,
      StrictMono g ∧ g 0 = W₀ ∧
      ∀ i : Fin (Module.finrank K E - Module.finrank K W₀ + 1),
        Module.finrank K (g i) = Module.finrank K W₀ + i.val := by
  generalize hk : Module.finrank K E - Module.finrank K W₀ = k
  induction k generalizing W₀ with
  | zero =>
    refine ⟨fun _ ↦ W₀, fun i j hij ↦ absurd (by ext; omega : i = j) (ne_of_lt hij), rfl, ?_⟩
    intro i
    have hi0 : i.val = 0 := by omega
    rw [hi0]; simp
  | succ k ih =>
    have hlt : Module.finrank K W₀ < Module.finrank K E := by omega
    have hneTop : W₀ ≠ ⊤ := fun h ↦ by subst h; simp at hlt
    obtain ⟨v, hv⟩ : ∃ v : E, v ∉ W₀ := by
      by_contra hall; push Not at hall; exact hneTop (eq_top_iff.mpr fun x _ ↦ hall x)
    let W₁ : Submodule K E := W₀ ⊔ Submodule.span K {v}
    have hW₀W₁ : W₀ < W₁ := by
      refine lt_of_le_of_ne le_sup_left fun heq ↦ hv ?_
      rw [heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have hdimW₁ : Module.finrank K W₁ = Module.finrank K W₀ + 1 := by
      have hdisj : Disjoint W₀ (Submodule.span K {v}) := by
        rw [Submodule.disjoint_span_singleton]
        exact fun hvW ↦ (hv hvW).elim
      have hspan1 : Module.finrank K (Submodule.span K {v}) = 1 :=
        finrank_span_singleton fun h0 ↦ hv (h0 ▸ W₀.zero_mem)
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₀ (Submodule.span K {v})
      rw [hdisj.eq_bot, finrank_bot, add_zero, hspan1] at hgrass
      exact hgrass
    obtain ⟨g', hmono', hg0', hdim'⟩ := ih W₁ (by omega)
    let g : Fin (k + 1 + 1) → Submodule K E := Fin.cases W₀ g'
    refine ⟨g, ?_, rfl, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' =>
          simp only [g, Fin.cases_zero, Fin.cases_succ]
          exact lt_of_lt_of_le hW₀W₁ (hg0' ▸ hmono'.monotone (Fin.zero_le j'))
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (not_lt.mpr (Fin.zero_le _))
        | succ j' =>
          simp only [g, Fin.cases_succ]
          exact hmono' (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i' =>
        change Module.finrank K (g' i') = Module.finrank K W₀ + (i'.val + 1)
        exact (hdim' i').trans (by omega)

/-- Every finite-dimensional solvable algebra admits a complete flag of subalgebras. -/
theorem hasCompleteSubalgebraFlag_of_isSolvable [FiniteDimensional K E]
    (hsolv : IsSolvable K E) : HasCompleteSubalgebraFlag K E := by
  classical
  obtain ⟨m, hm⟩ := hsolv
  induction m generalizing E with
  | zero =>
    have hbot : (⊤ : Submodule K E) = ⊥ := hm
    have hdim0 : Module.finrank K E = 0 := by
      have htop := finrank_top K E
      rw [hbot, finrank_bot] at htop
      exact htop.symm
    refine ⟨‹FiniteDimensional K E›, fun _ ↦ ⊥,
      fun i j hij ↦ absurd (by ext; omega : i = j) (ne_of_lt hij), ?_⟩
    intro i
    have hi0 : i.val = 0 := by omega
    rw [hi0]
    have hbot0 : (⊥ : NonUnitalSubalgebra K E).toSubmodule = (⊥ : Submodule K E) := by
      ext x; exact NonUnitalAlgebra.mem_bot
    rw [hbot0, finrank_bot]
  | succ m ih =>
    let S : NonUnitalSubalgebra K E :=
      Submodule.toNonUnitalSubalgebra (squareSubmodule K E)
        fun x y _ _ ↦ mul_mem_squareSubmodule x y
    have hS_fin : FiniteDimensional K S :=
      Submodule.finiteDimensional_of_le (le_top : S.toSubmodule ≤ ⊤)
    have hS_der : derivedSeries K S m = ⊥ := by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_bot]
      have hmap : (derivedSeries K S m).map S.toSubmodule.subtype =
          subDerivedSeries K (derivedSeries K E 1) m :=
        derivedSeries_map_subtype (R := K) S m
      have hshift : ∀ k : ℕ, subDerivedSeries K (derivedSeries K E 1) k =
          derivedSeries K E (k + 1) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          change mulSubmodule K (subDerivedSeries K (derivedSeries K E 1) k)
              (subDerivedSeries K (derivedSeries K E 1) k) =
            mulSubmodule K (derivedSeries K E (k + 1)) (derivedSeries K E (k + 1))
          rw [ihk]
      rw [hshift m, hm] at hmap
      constructor
      · intro hmem
        have hmem_map : x ∈ (derivedSeries K S m).map S.toSubmodule.subtype :=
          Submodule.mem_map.mpr ⟨⟨x, hx⟩, hmem, rfl⟩
        rw [hmap, Submodule.mem_bot] at hmem_map
        exact Subtype.ext hmem_map
      · intro h0
        have hx0 : x = 0 := congrArg Subtype.val h0
        subst hx0
        exact (derivedSeries K S m).zero_mem
    have hS_ih : HasCompleteSubalgebraFlag K S := ih (E := ↥S) hS_der
    rcases hS_ih with ⟨_, fS, hmonoS, hdimS⟩
    obtain ⟨g, hmonog, hg0, hdimg⟩ := exists_submodule_flag_above S.toSubmodule
    let d := Module.finrank K S.toSubmodule
    let n := Module.finrank K E
    have hd_sub : d = Module.finrank K S := rfl
    have hdn : d ≤ n := Submodule.finrank_le S.toSubmodule
    let embedS : NonUnitalSubalgebra K S → NonUnitalSubalgebra K E := fun U ↦
      Submodule.toNonUnitalSubalgebra (U.toSubmodule.map S.toSubmodule.subtype)
        fun x y hx hy ↦ by
          rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
          rcases Submodule.mem_map.mp hy with ⟨y', hy', rfl⟩
          have hxS : (x' : E) ∈ S := x'.2
          have hyS : (y' : E) ∈ S := y'.2
          let xS : S := ⟨x', hxS⟩
          let yS : S := ⟨y', hyS⟩
          have hxU : xS ∈ U := hx'
          have hyU : yS ∈ U := hy'
          exact Submodule.mem_map.mpr ⟨(xS * yS : S), U.mul_mem hxU hyU, rfl⟩
    have hembed_mono : StrictMono embedS := by
      intro U V hUV
      refine lt_of_le_of_ne ?_ fun heq ↦ ne_of_lt hUV ?_
      · intro x hx
        rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
        exact Submodule.mem_map.mpr ⟨x', hUV.le hx', rfl⟩
      · ext x
        have hx_iff : x ∈ U ↔ (x : E) ∈ embedS U := by
          change x ∈ U.toSubmodule ↔ (x : E) ∈ U.toSubmodule.map S.toSubmodule.subtype
          simp
        have hy_iff : x ∈ V ↔ (x : E) ∈ embedS V := by
          change x ∈ V.toSubmodule ↔ (x : E) ∈ V.toSubmodule.map S.toSubmodule.subtype
          simp
        rw [hx_iff, hy_iff, heq]
    have hembed_dim : ∀ U : NonUnitalSubalgebra K S,
        Module.finrank K (embedS U).toSubmodule = Module.finrank K U.toSubmodule := by
      intro U
      change Module.finrank K (U.toSubmodule.map S.toSubmodule.subtype) =
        Module.finrank K U.toSubmodule
      exact Submodule.finrank_map_subtype_eq S.toSubmodule U.toSubmodule
    let liftW : Submodule K E → NonUnitalSubalgebra K E := fun W ↦
      if hSW : S.toSubmodule ≤ W then
        Submodule.toNonUnitalSubalgebra W fun x y _ _ ↦ hSW (mul_mem_squareSubmodule x y)
      else ⊥
    have hlift_eq : ∀ i : Fin (n - d + 1), (liftW (g i)).toSubmodule = g i := by
      intro i
      have hle : S.toSubmodule ≤ g i := hg0 ▸ hmonog.monotone (Fin.zero_le i)
      simp only [liftW, dite_true, hle]
      rfl
    let f : Fin (n + 1) → NonUnitalSubalgebra K E := fun i ↦
      if hi : i.val ≤ d then
        embedS (fS ⟨i.val, by rw [← hd_sub]; exact Nat.lt_succ_of_le hi⟩)
      else
        liftW (g ⟨i.val - d, by change i.val - d < n - d + 1; omega⟩)
    refine ⟨‹FiniteDimensional K E›, f, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val ≤ d <;> by_cases hj : j.val ≤ d
      · have hfi : f i = embedS (fS ⟨i.val, by rw [← hd_sub]; exact Nat.lt_succ_of_le hi⟩) :=
          dite_eq_left hi
        have hfj : f j = embedS (fS ⟨j.val, by rw [← hd_sub]; exact Nat.lt_succ_of_le hj⟩) :=
          dite_eq_left hj
        rw [hfi, hfj]
        exact hembed_mono (hmonoS (Fin.mk_lt_mk.mpr hij))
      · have hfi : f i = embedS (fS ⟨i.val, by rw [← hd_sub]; exact Nat.lt_succ_of_le hi⟩) :=
          dite_eq_left hi
        have hfj : f j = liftW (g ⟨j.val - d, by change j.val - d < n - d + 1; omega⟩) :=
          dite_eq_right hj
        rw [hfi, hfj]
        have h1 : embedS (fS ⟨i.val, by rw [← hd_sub]; exact Nat.lt_succ_of_le hi⟩) ≤ S := by
          intro x hx
          rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩
          exact y.2
        let jIdx : Fin (n - d + 1) := ⟨j.val - d, by omega⟩
        have h2 : S < liftW (g jIdx) := by
          refine lt_of_le_of_ne ?_ ?_
          · intro x hx
            change x ∈ (liftW (g jIdx)).toSubmodule
            rw [hlift_eq]
            exact (hg0 ▸ hmonog.monotone (Fin.zero_le jIdx)) hx
          · intro heq
            have hdim_eq : Module.finrank K S.toSubmodule =
                Module.finrank K (liftW (g jIdx)).toSubmodule := congrArg (fun A ↦
              Module.finrank K A.toSubmodule) heq
            rw [hlift_eq, hdimg] at hdim_eq
            change d = d + (j.val - d) at hdim_eq
            omega
        exact lt_of_le_of_lt h1 h2
      · omega
      · have hfi : f i = liftW (g ⟨i.val - d, by change i.val - d < n - d + 1; omega⟩) :=
          dite_eq_right hi
        have hfj : f j = liftW (g ⟨j.val - d, by change j.val - d < n - d + 1; omega⟩) :=
          dite_eq_right hj
        rw [hfi, hfj]
        have hlt_sub : g ⟨i.val - d, by change i.val - d < n - d + 1; omega⟩ <
            g ⟨j.val - d, by change j.val - d < n - d + 1; omega⟩ :=
          hmonog (Fin.mk_lt_mk.mpr (by omega))
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          change x ∈ (liftW (g ⟨j.val - d, by change j.val - d < n - d + 1; omega⟩)).toSubmodule
          rw [hlift_eq]
          exact hlt_sub.le ((hlift_eq ⟨i.val - d, by omega⟩) ▸ hx)
        · intro heq
          apply ne_of_lt hlt_sub
          rw [← hlift_eq ⟨i.val - d, by omega⟩,
            ← hlift_eq ⟨j.val - d, by omega⟩, heq]
    · intro i
      by_cases hi : i.val ≤ d
      · have hfi : f i = embedS (fS ⟨i.val, by rw [← hd_sub]; exact Nat.lt_succ_of_le hi⟩) :=
          dite_eq_left hi
        rw [hfi, hembed_dim, hdimS]
      · have hfi : f i = liftW (g ⟨i.val - d, by omega⟩) :=
          dite_eq_right hi
        rw [hfi, hlift_eq, hdimg]
        change d + (i.val - d) = i.val
        omega

end SolvableFlag

/-! ### 2. Lattice modularity invariance under isomorphisms, subalgebras, and quotients -/

section LatticeInvariance

variable {K E F : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E]
  [NonUnitalNonAssocRing F] [Module K F] [IsScalarTower K F F] [SMulCommClass K F F]

/-- Subalgebra-lattice modularity is invariant under non-unital algebra isomorphism. -/
theorem isModularLattice_subalgebra_congr (e : E ≃ₙₐ[K] F) :
    IsModularLattice (NonUnitalSubalgebra K E) ↔ IsModularLattice (NonUnitalSubalgebra K F) := by
  let ordIso : NonUnitalSubalgebra K E ≃o NonUnitalSubalgebra K F :=
    { toFun := NonUnitalSubalgebra.map e.toNonUnitalAlgHom
      invFun := NonUnitalSubalgebra.map e.symm.toNonUnitalAlgHom
      left_inv := fun U ↦ by
        ext x
        simp only [NonUnitalSubalgebra.mem_map, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom,
          exists_exists_and_eq_and, NonUnitalAlgEquiv.symm_apply_apply, exists_eq_right]
      right_inv := fun V ↦ by
        ext y
        simp only [NonUnitalSubalgebra.mem_map, NonUnitalAlgEquiv.coe_toNonUnitalAlgHom,
          exists_exists_and_eq_and, NonUnitalAlgEquiv.apply_symm_apply, exists_eq_right]
      map_rel_iff' := @fun U V ↦ by
        refine ⟨fun h x hx ↦ ?_, fun h ↦ NonUnitalSubalgebra.map_mono h⟩
        have hmem : e x ∈ NonUnitalSubalgebra.map e.toNonUnitalAlgHom V :=
          h ⟨x, hx, rfl⟩
        rcases hmem with ⟨y, hy, hyx⟩
        exact e.injective hyx ▸ hy }
  exact ⟨fun _ ↦ OrderIso.isModularLattice ordIso, fun _ ↦ OrderIso.isModularLattice ordIso.symm⟩

/-- Subalgebra-lattice modularity passes to every subalgebra `S` of `E`. -/
theorem isModularLattice_subalgebra_of_subalgebra
    (hmod : IsModularLattice (NonUnitalSubalgebra K E)) (S : NonUnitalSubalgebra K E) :
    IsModularLattice (NonUnitalSubalgebra K S) where
  sup_inf_le_assoc_of_le {U V W} hUW := by
    let liftS : NonUnitalSubalgebra K S → NonUnitalSubalgebra K E := fun A ↦
      { carrier := Subtype.val '' (A : Set S)
        mul_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x * y, A.mul_mem hx hy, rfl⟩
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, A.add_mem hx hy, rfl⟩
        zero_mem' := ⟨0, A.zero_mem, rfl⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          exact ⟨c • x, A.smul_mem c hx, rfl⟩ }
    have hmem_lift : ∀ (A : NonUnitalSubalgebra K S) (x : S), (x : E) ∈ liftS A ↔ x ∈ A := by
      intro A x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hlift_mono : ∀ {A B : NonUnitalSubalgebra K S}, A ≤ B → liftS A ≤ liftS B := by
      rintro A B hAB _ ⟨x, hx, rfl⟩
      exact ⟨x, hAB hx, rfl⟩
    have hlift_sup : ∀ A B : NonUnitalSubalgebra K S, liftS (A ⊔ B) = liftS A ⊔ liftS B := by
      intro A B
      refine le_antisymm ?_ (sup_le (hlift_mono le_sup_left) (hlift_mono le_sup_right))
      let M : NonUnitalSubalgebra K S :=
        { carrier := {x : S | (x : E) ∈ liftS A ⊔ liftS B}
          mul_mem' := fun hx hy ↦ (liftS A ⊔ liftS B).mul_mem hx hy
          add_mem' := fun hx hy ↦ (liftS A ⊔ liftS B).add_mem hx hy
          zero_mem' := (liftS A ⊔ liftS B).zero_mem
          smul_mem' := fun c {x} hx ↦ (liftS A ⊔ liftS B).smul_mem c hx }
      have hAM : A ≤ M := fun x hx ↦
        (le_sup_left : liftS A ≤ liftS A ⊔ liftS B) ((hmem_lift A x).mpr hx)
      have hBM : B ≤ M := fun x hx ↦
        (le_sup_right : liftS B ≤ liftS A ⊔ liftS B) ((hmem_lift B x).mpr hx)
      have hABM : A ⊔ B ≤ M := sup_le hAM hBM
      rintro _ ⟨x, hx, rfl⟩
      exact hABM hx
    have hlift_inf : ∀ A B : NonUnitalSubalgebra K S, liftS (A ⊓ B) = liftS A ⊓ liftS B := by
      intro A B
      ext x
      constructor
      · rintro ⟨x', ⟨hx'A, hx'B⟩, rfl⟩
        exact ⟨(hmem_lift A x').mpr hx'A, (hmem_lift B x').mpr hx'B⟩
      · rintro ⟨hxA, hxB⟩
        rcases hxA with ⟨x', hx'A, rfl⟩
        exact ⟨x', ⟨hx'A, (hmem_lift B x').mp hxB⟩, rfl⟩
    have hmod_lift := sup_inf_le_assoc_of_le (y := liftS V) (hlift_mono hUW)
    rw [← hlift_sup, ← hlift_inf, ← hlift_inf, ← hlift_sup] at hmod_lift
    intro x hx
    exact (hmem_lift (U ⊔ (V ⊓ W)) x).mp (hmod_lift ((hmem_lift ((U ⊔ V) ⊓ W) x).mpr hx))

/-- Subalgebra-lattice modularity is preserved under surjective non-unital algebra
homomorphisms. -/
theorem isModularLattice_subalgebra_map_surjective {f : E →ₙₐ[K] F}
    (hf : Function.Surjective f) (hmod : IsModularLattice (NonUnitalSubalgebra K E)) :
    IsModularLattice (NonUnitalSubalgebra K F) where
  sup_inf_le_assoc_of_le {U V W} hUW := by
    have hcomap_mono : ∀ {A B : NonUnitalSubalgebra K F}, A ≤ B → A.comap f ≤ B.comap f :=
      fun hAB _ hx ↦ hAB hx
    have hcomap_inf : ∀ A B : NonUnitalSubalgebra K F,
        (A ⊓ B).comap f = A.comap f ⊓ B.comap f := fun _ _ ↦ rfl
    have hcomap_sup : ∀ A B : NonUnitalSubalgebra K F,
        (A ⊔ B).comap f = A.comap f ⊔ B.comap f := by
      intro A B
      refine le_antisymm ?_ (sup_le (hcomap_mono le_sup_left) (hcomap_mono le_sup_right))
      intro x hx
      obtain ⟨y, hy, hyf⟩ : f x ∈ (A.comap f ⊔ B.comap f).map f := by
        have hA : A ≤ (A.comap f ⊔ B.comap f).map f := by
          intro a ha
          obtain ⟨e, rfl⟩ := hf a
          exact ⟨e, (le_sup_left : A.comap f ≤ A.comap f ⊔ B.comap f) ha, rfl⟩
        have hB : B ≤ (A.comap f ⊔ B.comap f).map f := by
          intro b hb
          obtain ⟨e, rfl⟩ := hf b
          exact ⟨e, (le_sup_right : B.comap f ≤ A.comap f ⊔ B.comap f) hb, rfl⟩
        exact (sup_le hA hB) hx
      have hker : x - y ∈ A.comap f ⊔ B.comap f := by
        apply (le_sup_left : A.comap f ≤ A.comap f ⊔ B.comap f)
        change f (x - y) ∈ A
        have hfx : f x = f y := hyf.symm
        rw [map_sub, hfx, sub_self]
        exact A.zero_mem
      have hxy : x = (x - y) + y := (sub_add_cancel x y).symm
      rw [hxy]
      exact (A.comap f ⊔ B.comap f).add_mem hker hy
    have hmod_comap := sup_inf_le_assoc_of_le (y := V.comap f) (hcomap_mono hUW)
    rw [← hcomap_sup, ← hcomap_inf, ← hcomap_inf, ← hcomap_sup] at hmod_comap
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    exact hmod_comap hy

/-- Every algebra of dimension at most `2` has a modular subalgebra lattice. -/
theorem isModularLattice_subalgebra_of_finrank_le_two [FiniteDimensional K E]
    (hdim : Module.finrank K E ≤ 2) :
    IsModularLattice (NonUnitalSubalgebra K E) where
  sup_inf_le_assoc_of_le {U V W} hUW := by
    by_cases hUbot : U = ⊥
    · subst hUbot; simp
    by_cases hWtop : W = ⊤
    · subst hWtop; simp
    have hUpos : 1 ≤ Module.finrank K U.toSubmodule := by
      have h0 : 0 < Module.finrank K U.toSubmodule := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        have hbot0 : (⊥ : NonUnitalSubalgebra K E).toSubmodule = (⊥ : Submodule K E) := by
          ext x; exact NonUnitalAlgebra.mem_bot
        have hbot : U.toSubmodule = (⊥ : NonUnitalSubalgebra K E).toSubmodule :=
          (Submodule.finrank_eq_zero.mp h0).trans hbot0.symm
        exact hUbot (NonUnitalSubalgebra.toSubmodule_injective hbot)
      omega
    have hWlt : Module.finrank K W.toSubmodule < Module.finrank K E := by
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top fun h ↦
        hWtop (NonUnitalSubalgebra.toSubmodule_injective (h.trans
          NonUnitalAlgebra.top_toSubmodule.symm)))
      rwa [finrank_top] at hlt
    have hUWdim : Module.finrank K U.toSubmodule ≤ Module.finrank K W.toSubmodule :=
      Submodule.finrank_mono hUW
    have hUeqW : U = W := NonUnitalSubalgebra.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_eq hUW (by omega))
    subst hUeqW
    simp

end LatticeInvariance

/-! ### 3. Annihilators and basic-ideal quotients of evolution algebras -/

section BasicIdealQuotient

variable {ι K E : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E]

/-- In any evolution algebra with natural basis `b`, the annihilator is spanned by the basis
vectors `b i` with `b i * b i = 0`. -/
theorem annihilator_eq_span_mul_self_eq_zero [Finite ι] (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) :
    annihilator K E = Submodule.span K (b '' {i : ι | b i * b i = 0}) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  apply le_antisymm
  · intro x hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hbi : b i * b i = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hbi, rfl⟩)
    · have hxi : b.repr x i = 0 := by
        have hmul0 : x * b i = 0 := (hx (b i)).1
        rw [hb.mul_eq_sum_repr x (b i)] at hmul0
        have hsum : ∑ j ∈ (b.repr x).support, (b.repr x j * b.repr (b i) j) • (b j * b j) =
            b.repr x i • (b i * b i) := by
          by_cases hmem : i ∈ (b.repr x).support
          · rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Module.Basis.repr_self, hji]
            · intro hni; exact (hni hmem).elim
          · simp only [Finsupp.mem_support_iff, ne_eq, not_not] at hmem
            rw [hmem, zero_smul]
            exact Finset.sum_eq_zero fun j hj ↦ by
              have hji : i ≠ j := fun h ↦ by
                subst h
                exact (Finsupp.mem_support_iff.mp hj) hmem
              simp [Module.Basis.repr_self, hji]
        rw [hsum, smul_eq_zero] at hmul0
        exact hmul0.resolve_right hbi
      rw [hxi, zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, hbi, rfl⟩ y
    have h1 : b i * y = 0 := by
      rw [hb.mul_eq_sum_repr (b i) y]
      exact Finset.sum_eq_zero fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; rw [hbi, smul_zero]
        · simp [Module.Basis.repr_self, hji]
    exact ⟨h1, by rw [hb.comm, h1]⟩

/-- For a basic ideal `I = span {b i | i ∈ Λ}`, the images of `{b i | i ∉ Λ}` form a basis of
the quotient algebra `E ⧸ I`. -/
noncomputable def basicIdealQuotientBasis [Fintype ι]
    (b : Module.Basis ι K E) (Λ : Set ι)
    (I : NonAssocAlgebra.Ideal K E) (hI : I.toSubmodule = Submodule.span K (b '' Λ)) :
    Module.Basis {i : ι // i ∉ Λ} K (E ⧸ I) := by
  classical
  have hli : LinearIndependent K (fun j : {i : ι // i ∉ Λ} ↦ I.mkQ (b j.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmemI : (∑ j : {i : ι // i ∉ Λ}, g j • b j.1) ∈ Submodule.span K (b '' Λ) := by
      rw [← hI]
      change (∑ j : {i : ι // i ∉ Λ}, g j • b j.1) ∈ I
      rw [← NonAssocAlgebra.Ideal.mkQ_eq_zero_iff, map_sum]
      simpa only [map_smul] using hg
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmemI
    rcases hmemI with ⟨c, hc_supp, hc_eq⟩
    intro j
    have hsum_eq : b.repr (∑ k : {i : ι // i ∉ Λ}, g k • b k.1) j.1 =
        b.repr (Finsupp.linearCombination K b c) j.1 := by rw [hc_eq]
    rw [map_sum] at hsum_eq
    have hsum_apply : (∑ k : {i : ι // i ∉ Λ}, b.repr (g k • b k.1)) j.1 =
        ∑ k : {i : ι // i ∉ Λ}, (b.repr (g k • b k.1)) j.1 := by
      simp
    rw [hsum_apply, Finset.sum_eq_single j] at hsum_eq
    · simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, Module.Basis.repr_linearCombination] at hsum_eq
      have hcj0 : c j.1 = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ j.2 (hc_supp hmem)
      rw [hcj0] at hsum_eq
      exact hsum_eq
    · intro k _ hkj
      have hjk : j.1 ≠ k.1 := fun h ↦ hkj (Subtype.ext h.symm)
      simp [map_smul, Module.Basis.repr_self, hjk]
    · intro hnj; exact (hnj (Finset.mem_univ j)).elim
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun j : {i : ι // i ∉ Λ} ↦
      I.mkQ (b j.1)) := by
    intro q _
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    by_cases hi : i ∈ Λ
    · have h0 : I.mkQ (b i) = 0 :=
        NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr <| by
          rw [← NonAssocAlgebra.Ideal.mem_toSubmodule, hI]
          exact Submodule.subset_span ⟨i, hi, rfl⟩
      rw [h0, smul_zero]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  exact Module.Basis.mk hli hsp

omit [IsScalarTower K E E] [SMulCommClass K E E] in
@[simp, grind =] theorem basicIdealQuotientBasis_apply [Fintype ι]
    (b : Module.Basis ι K E) (Λ : Set ι)
    (I : NonAssocAlgebra.Ideal K E) (hI : I.toSubmodule = Submodule.span K (b '' Λ))
    (j : {i : ι // i ∉ Λ}) :
    basicIdealQuotientBasis b Λ I hI j = I.mkQ (b j.1) := by
  simp [basicIdealQuotientBasis]

omit [IsScalarTower K E E] [SMulCommClass K E E] in
/-- `basicIdealQuotientBasis` is a natural basis of the quotient evolution algebra `E ⧸ I`. -/
theorem isNaturalBasis_basicIdealQuotientBasis [Fintype ι]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (Λ : Set ι)
    (I : NonAssocAlgebra.Ideal K E) (hI : I.toSubmodule = Submodule.span K (b '' Λ)) :
    IsNaturalBasis (basicIdealQuotientBasis b Λ I hI) := by
  intro j₁ j₂ hne
  simp only [basicIdealQuotientBasis_apply, ← map_mul]
  have hne' : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
  rw [hb j₁.1 j₂.1 hne', map_zero]

end BasicIdealQuotient

/-! ### 4. 3D supersolvable regular evolution algebras -/

section SupersolvableRegularModel

/-- Structure matrix of the three-dimensional supersolvable regular evolution algebra
`ℰ_K^{\mathrm{reg}}(λ, μ, ρ)`. -/
def regSupersolvableMatrix (K : Type*) [Zero K] [One K] (lam mu rho : K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![1, 0, 0], ![lam, 1, 0], ![mu, rho, 1]]

theorem regSupersolvableMatrix_def (K : Type*) [Zero K] [One K] (lam mu rho : K) :
    regSupersolvableMatrix K lam mu rho =
      Matrix.of ![![1, 0, 0], ![lam, 1, 0], ![mu, rho, 1]] := by
  rfl

@[simp, grind =] theorem regSupersolvableMatrix_apply {K : Type*} [Zero K] [One K]
    (lam mu rho : K) (i j : Fin 3) :
    regSupersolvableMatrix K lam mu rho i j =
      (![![1, 0, 0], ![lam, 1, 0], ![mu, rho, 1]] : Fin 3 → Fin 3 → K) i j := by
  rfl

/-- The three-dimensional supersolvable regular evolution algebra `ℰ_K^{\mathrm{reg}}(λ, μ, ρ)`
over `K`. -/
abbrev RegSupersolvableAlg (K : Type*) [Zero K] [One K] (lam mu rho : K) : Type _ :=
  OfMatrix (regSupersolvableMatrix K lam mu rho)

@[simp, grind =] theorem regSupersolvableAlg_mul_apply {K : Type*} [CommRing K]
    (lam mu rho : K) (u v : RegSupersolvableAlg K lam mu rho) (j : Fin 3) :
    (u * v) j = ∑ i : Fin 3, regSupersolvableMatrix K lam mu rho i j * (u i * v i) := rfl

theorem regSupersolvableAlg_mul_zero {K : Type*} [CommRing K]
    (lam mu rho : K) (u v : RegSupersolvableAlg K lam mu rho) :
    (u * v) 0 = u 0 * v 0 + lam * (u 1 * v 1) + mu * (u 2 * v 2) := by
  simp [Fin.sum_univ_three, add_assoc]

theorem regSupersolvableAlg_mul_one {K : Type*} [CommRing K]
    (lam mu rho : K) (u v : RegSupersolvableAlg K lam mu rho) :
    (u * v) 1 = u 1 * v 1 + rho * (u 2 * v 2) := by
  simp [Fin.sum_univ_three]

theorem regSupersolvableAlg_mul_two {K : Type*} [CommRing K]
    (lam mu rho : K) (u v : RegSupersolvableAlg K lam mu rho) :
    (u * v) 2 = u 2 * v 2 := by
  simp [Fin.sum_univ_three]

end SupersolvableRegularModel

end

end Papers.arxiv_2604_01111
