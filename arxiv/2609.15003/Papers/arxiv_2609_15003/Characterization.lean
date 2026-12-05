module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Chen, Jie Zou, "The Borel
   Distinguishing Number of Schreier Graphs", arXiv:2609.15003,
   https://arxiv.org/abs/2609.15003. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15003.ShiftSpace
public import PaperLib.SetTheory.Descriptive.BorelDistinguishing
public import PaperLib.SetTheory.Descriptive.LusinNovikov
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Real.Cardinality

/-!
# Distinguishing Colorings for Schreier Graphs

Symbolic factor maps, equivalent characterizations of Borel distinguishing colorings on Schreier
graphs of free group actions, Borel equivariant embeddings, and comparison corollaries inside
`Papers.«arxiv-2609.15003»` for `arXiv:2609.15003v1`.

## Main declarations

* `Papers.«arxiv-2609.15003».symbolicFactorMap`: symbolic factor map `φ_f : X → ShiftSpace Γ Y`
  defined by `φ_f(x)(g) = f(g • x)` (`symbolicFactorMap_smul`, `measurable_symbolicFactorMap`,
  `symbolicFactorMap_comp_of_equivariant`, `schreierGraph_freePart_eq`).
* `Papers.«arxiv-2609.15003».proposition_equivalence`,
  `Papers.«arxiv-2609.15003».isBorelDistinguishingColoring_schreierGraph_iff`,
  `Papers.«arxiv-2609.15003».isBorelDistinguishingColoring_schreierGraph_iff_pairwise_disjoint`:
  equivalent characterizations of Borel distinguishing colorings of Schreier graphs of free group
  actions (with free-part specializations `isBorelDistinguishingColoring_freePartSchreierGraph_iff`
  and `isBorelDistinguishingColoring_freePartSchreierGraph_iff_pairwise_disjoint`).
* `Papers.«arxiv-2609.15003».isBorelDistinguishingColoring_eval_one_of_equivariant_inj` and
  `measurableEmbedding_symbolicFactorMap_of_isBorelDistinguishingColoring`:
  measurable embedding property of `symbolicFactorMap f` on standard Borel spaces and construction
  of Borel distinguishing colorings `x ↦ φ x 1` from `Γ`-equivariant measurable injections `φ`
  (`measurableEmbedding_symbolicFactorMap_of_freePartSchreierGraph`,
  `isBorelDistinguishingColoring_freePartSchreierGraph_eval_one`).
* `Papers.«arxiv-2609.15003».trivial_cayleyAutOrigin_distinguishing_le`: upper bound `D_B(G) ≤ n`
  for `ShiftSpace Γ (Fin n)` when `CayleyAutOrigin Γ S` is a subsingleton.
* `Papers.«arxiv-2609.15003».embedding_comparison`,
  `Papers.«arxiv-2609.15003».embedding_comparison_freePart`: monotonicity of
  `SimpleGraph.borelDistinguishingNumber` along `Γ`-equivariant measurable injections.

## Source correspondence

* Section 2.2 (`main.tex:148–152`) of `arXiv:2609.15003v1`: symbolic factor map
  $\varphi_f(x)(g) = f(g \cdot x)$ and right-shift $\Gamma$-equivariance (`symbolicFactorMap`,
  `symbolicFactorMap_def`, `symbolicFactorMap_apply`, `symbolicFactorMap_smul`,
  `measurable_symbolicFactorMap`, `schreierGraph_freePart_eq`).
* Section 3 (`main.tex:160–223`) of `arXiv:2609.15003v1`:
  * Proposition 3.1 (`\label{equivalence}`, `main.tex:164–199`):
    `forall_ne_cayleyAutOrigin_smul_iff_pairwise_disjoint`,
    `isBorelDistinguishingColoring_schreierGraph_iff`,
    `isBorelDistinguishingColoring_schreierGraph_iff_pairwise_disjoint`,
    `proposition_equivalence`, `isBorelDistinguishingColoring_freePartSchreierGraph_iff`,
    `isBorelDistinguishingColoring_freePartSchreierGraph_iff_pairwise_disjoint`.
  * Remark 3.2 (`\label{11}`, `main.tex:201–203`):
    `measurableEmbedding_symbolicFactorMap_of_isBorelDistinguishingColoring`,
    `measurableEmbedding_symbolicFactorMap_of_freePartSchreierGraph`,
    `symbolicFactorMap_eval_one_of_equivariant`,
    `isBorelDistinguishingColoring_eval_one_of_equivariant_inj`,
    `isBorelDistinguishingColoring_freePartSchreierGraph_eval_one`.
  * Corollary 3.3 (`main.tex:207–212`): `trivial_cayleyAutOrigin_distinguishing_le`.
  * Corollary 3.4 (`\label{embedding_comparison}`, `main.tex:214–222`):
    `symbolicFactorMap_comp_of_equivariant`,
    `isBorelDistinguishingColoring_comp_of_equivariant_inj`, `embedding_comparison`,
    `embedding_comparison_freePart`.
-/

@[expose] public section

open Cardinal Function MeasureTheory Set
open scoped MulAction

namespace Papers.arxiv_2609_15003

section SymbolicFactorMap

/-- Symbolic factor map `φ_f : X → ShiftSpace Γ Y` associated to `f : X → Y`, defined by
`φ_f(x)(g) = f(g • x)`. -/
def symbolicFactorMap {Γ X Y : Type*} [Group Γ] [MulAction Γ X] (f : X → Y) (x : X) :
    ShiftSpace Γ Y :=
  ShiftSpace.ofFn fun g ↦ f (g • x)

/-- Definitional unfolding of `symbolicFactorMap`. -/
lemma symbolicFactorMap_def {Γ X Y : Type*} [Group Γ] [MulAction Γ X] (f : X → Y) (x : X) :
    symbolicFactorMap (Γ := Γ) f x = ShiftSpace.ofFn fun g ↦ f (g • x) := rfl

/-- Pointwise evaluation `symbolicFactorMap f x g = f (g • x)`. -/
@[simp] lemma symbolicFactorMap_apply {Γ X Y : Type*} [Group Γ] [MulAction Γ X]
    (f : X → Y) (x : X) (g : Γ) : symbolicFactorMap (Γ := Γ) f x g = f (g • x) := rfl

/-- Right-shift `Γ`-equivariance of `symbolicFactorMap`:
`symbolicFactorMap f (s • x) = s • symbolicFactorMap f x`. -/
@[simp] theorem symbolicFactorMap_smul {Γ X Y : Type*} [Group Γ] [MulAction Γ X]
    (f : X → Y) (s : Γ) (x : X) :
    symbolicFactorMap (Γ := Γ) f (s • x) = s • symbolicFactorMap (Γ := Γ) f x := by
  ext g; simp [mul_smul]

/-- Pre-composing `c : Y → Z` with a `Γ`-equivariant map `f : X → Y` commutes with
`symbolicFactorMap`. -/
theorem symbolicFactorMap_comp_of_equivariant {Γ X Y Z : Type*} [Group Γ]
    [MulAction Γ X] [MulAction Γ Y] (c : Y → Z) {f : X → Y}
    (hf_equiv : ∀ (g : Γ) (x : X), f (g • x) = g • f x) :
    symbolicFactorMap (Γ := Γ) (c ∘ f) = symbolicFactorMap (Γ := Γ) c ∘ f := by
  ext x g; simp [hf_equiv]

/-- When `Γ` acts measurably by constant scalar multiplication on `X`, any measurable coloring
`f : X → Y` induces a measurable symbolic factor map `symbolicFactorMap f : X → ShiftSpace Γ Y`. -/
theorem measurable_symbolicFactorMap {Γ X Y : Type*} [Group Γ] [MulAction Γ X]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableConstSMul Γ X] {f : X → Y}
    (hf : Measurable f) : Measurable (symbolicFactorMap (Γ := Γ) f) :=
  ShiftSpace.measurable_ofFn_comp fun g ↦ hf.comp (measurable_const_smul g)

/-- The Schreier graph of the restricted action of `Γ` on `MulAction.freePart Γ Z` coincides with
`MulAction.freePartSchreierGraph Γ S Z`. -/
@[simp] theorem schreierGraph_freePart_eq (Γ : Type*) (S : Set Γ) (Z : Type*)
    [Group Γ] [MulAction Γ Z] :
    MulAction.schreierGraph Γ S (MulAction.freePart Γ Z) =
      MulAction.freePartSchreierGraph Γ S Z := by
  ext x y
  simp only [MulAction.schreierGraph_adj, MulAction.freePartSchreierGraph_adj, Subtype.ext_iff]
  rfl

end SymbolicFactorMap

section OrbitAutomorphismHelpers

private lemma smul_ne_self_freePart {Γ Z : Type*} [Group Γ] [MulAction Γ Z]
    (g : Γ) (x : MulAction.freePart Γ Z) (hg : g ≠ 1) : g • x ≠ x :=
  fun h ↦ x.2 g hg (congrArg Subtype.val h)

section GroupOrbitHelpers

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] {S : Set Γ}

private noncomputable def orbitCoord {x z : X} (hz : z ∈ MulAction.orbit Γ x) : Γ := hz.choose

private lemma orbitCoord_smul_eq {x z : X} (hz : z ∈ MulAction.orbit Γ x) :
    orbitCoord hz • x = z := hz.choose_spec

private lemma smul_left_injective_of_free (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) (x : X) :
    Injective (fun g : Γ ↦ g • x) := fun g₁ g₂ h ↦ by
  dsimp only at h
  by_contra hne
  apply hfree (g₂⁻¹ * g₁) x (fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm)
  rw [mul_smul, h, inv_smul_smul]

private lemma orbitCoord_eq_iff (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x)
    {x z : X} (hz : z ∈ MulAction.orbit Γ x) (g : Γ) :
    orbitCoord hz = g ↔ g • x = z :=
  ⟨fun h ↦ h ▸ orbitCoord_smul_eq hz,
    fun h ↦ smul_left_injective_of_free hfree x ((orbitCoord_smul_eq hz).trans h.symm)⟩

private lemma schreierGraph_adj_smul_iff (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x)
    (x : X) (g₁ g₂ : Γ) :
    (MulAction.schreierGraph Γ S X).Adj (g₁ • x) (g₂ • x) ↔
      (SimpleGraph.rightCayley S).Adj g₁ g₂ := by
  have hinj := smul_left_injective_of_free hfree x
  simp only [MulAction.schreierGraph_adj, SimpleGraph.rightCayley_adj, hinj.ne_iff, ← mul_smul,
    hinj.eq_iff]
  exact and_congr_right' (exists_congr fun _ ↦ and_congr_right' (or_congr eq_comm eq_comm))

private lemma mem_orbit_iff_of_schreierGraph_adj {u v w : X}
    (hadj : (MulAction.schreierGraph Γ S X).Adj u v) :
    u ∈ MulAction.orbit Γ w ↔ v ∈ MulAction.orbit Γ w := by
  have horb : MulAction.orbit Γ u = MulAction.orbit Γ v := by
    obtain ⟨_, s, _, rfl | rfl⟩ := MulAction.schreierGraph_adj.mp hadj
    · exact MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit_smul s u)
    · exact (MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit_smul s v)).symm
  rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, horb]

private lemma schreierGraph_reachable_iff_mem_orbit (hGen : Subgroup.closure S = ⊤) (x y : X) :
    (MulAction.schreierGraph Γ S X).Reachable x y ↔ y ∈ MulAction.orbit Γ x := by
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨p⟩
    induction p with
    | nil => exact MulAction.mem_orbit_self _
    | cons hadj _ ih =>
      exact MulAction.mem_orbit_symm.mp
        ((mem_orbit_iff_of_schreierGraph_adj hadj).mpr (MulAction.mem_orbit_symm.mp ih))
  · obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    suffices ∀ h : Γ, h ∈ Subgroup.closure S → ∀ z : X,
        (MulAction.schreierGraph Γ S X).Reachable z (h • z) from
      this g (hGen ▸ Subgroup.mem_top g) x
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem s hs =>
      intro z
      by_cases hzs : z = s • z
      · exact hzs ▸ SimpleGraph.Reachable.refl z
      · exact (MulAction.schreierGraph_adj.mpr ⟨hzs, s, hs, Or.inl rfl⟩).reachable
    | one => intro z; simp
    | mul g₁ g₂ _ _ ih₁ ih₂ => intro z; rw [mul_smul]; exact (ih₂ z).trans (ih₁ (g₂ • z))
    | inv g₁ _ ih => intro z; have hr := (ih (g₁⁻¹ • z)).symm; rwa [smul_inv_smul] at hr

private noncomputable def sameOrbitMap (x y : X)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) (z : X) : X := by
  classical exact if hz : z ∈ MulAction.orbit Γ x then e (orbitCoord hz) • y else z

private lemma sameOrbitMap_smul (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) (x y : X)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) (g : Γ) :
    sameOrbitMap x y e (g • x) = e g • y := by
  classical
  have hz : g • x ∈ MulAction.orbit Γ x := MulAction.mem_orbit x g
  simp only [sameOrbitMap, hz, ↓reduceDIte]
  rw [(orbitCoord_eq_iff hfree hz g).mpr rfl]

private lemma sameOrbitMap_of_notMem (x y : X)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) {z : X}
    (hz : z ∉ MulAction.orbit Γ x) : sameOrbitMap x y e z = z := by
  classical simp [sameOrbitMap, hz]

private lemma sameOrbitMap_left_inv (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {x y : X}
    (hxy : MulAction.orbit Γ x = MulAction.orbit Γ y)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) (z : X) :
    sameOrbitMap y x e.symm (sameOrbitMap x y e z) = z := by
  by_cases hz : z ∈ MulAction.orbit Γ x
  · rw [← orbitCoord_smul_eq hz, sameOrbitMap_smul hfree, sameOrbitMap_smul hfree,
      e.symm_apply_apply]
  · rw [sameOrbitMap_of_notMem x y e hz, sameOrbitMap_of_notMem y x e.symm (hxy ▸ hz)]

private lemma sameOrbitMap_adj (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) (x y : X)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) {a b : X}
    (hadj : (MulAction.schreierGraph Γ S X).Adj a b) :
    (MulAction.schreierGraph Γ S X).Adj (sameOrbitMap x y e a) (sameOrbitMap x y e b) := by
  by_cases ha : a ∈ MulAction.orbit Γ x
  · have hb : b ∈ MulAction.orbit Γ x := (mem_orbit_iff_of_schreierGraph_adj hadj).mp ha
    rw [← orbitCoord_smul_eq ha, ← orbitCoord_smul_eq hb] at hadj ⊢
    rwa [sameOrbitMap_smul hfree, sameOrbitMap_smul hfree, schreierGraph_adj_smul_iff hfree,
      e.map_rel_iff, ← schreierGraph_adj_smul_iff hfree x]
  · have hb : b ∉ MulAction.orbit Γ x := mt (mem_orbit_iff_of_schreierGraph_adj hadj).mpr ha
    rwa [sameOrbitMap_of_notMem x y e ha, sameOrbitMap_of_notMem x y e hb]

private noncomputable def sameOrbitAut (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {x y : X}
    (hxy : MulAction.orbit Γ x = MulAction.orbit Γ y)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) :
    MulAction.schreierGraph Γ S X ≃g MulAction.schreierGraph Γ S X where
  toFun := sameOrbitMap x y e
  invFun := sameOrbitMap y x e.symm
  left_inv := sameOrbitMap_left_inv hfree hxy e
  right_inv := sameOrbitMap_left_inv hfree hxy.symm e.symm
  map_rel_iff' {a b} := ⟨fun h ↦ by
    change (MulAction.schreierGraph Γ S X).Adj (sameOrbitMap x y e a) (sameOrbitMap x y e b) at h
    have hadj := sameOrbitMap_adj hfree y x e.symm h
    rwa [sameOrbitMap_left_inv hfree hxy e a, sameOrbitMap_left_inv hfree hxy e b] at hadj,
    sameOrbitMap_adj hfree x y e⟩

private lemma notMem_orbit_of_orbit_ne {x y z : X} (hne : MulAction.orbit Γ x ≠ MulAction.orbit Γ y)
    (hz : z ∈ MulAction.orbit Γ x) : z ∉ MulAction.orbit Γ y :=
  fun hzy ↦ hne (MulAction.orbit_eq_iff.mpr
    (MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp hz) hzy))

private noncomputable def swapOrbitMap (x y : X)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) (z : X) : X := by
  classical
  exact if hz₁ : z ∈ MulAction.orbit Γ x then e.symm (orbitCoord hz₁) • y
    else if hz₂ : z ∈ MulAction.orbit Γ y then e (orbitCoord hz₂) • x else z

private lemma swapOrbitMap_smul_left (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) (x y : X)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) (g : Γ) :
    swapOrbitMap x y e (g • x) = e.symm g • y := by
  classical
  have hz : g • x ∈ MulAction.orbit Γ x := MulAction.mem_orbit x g
  simp only [swapOrbitMap, hz, ↓reduceDIte]
  rw [(orbitCoord_eq_iff hfree hz g).mpr rfl]

private lemma swapOrbitMap_smul_right (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {x y : X}
    (hne : MulAction.orbit Γ x ≠ MulAction.orbit Γ y)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) (h : Γ) :
    swapOrbitMap x y e (h • y) = e h • x := by
  classical
  have hz₂ : h • y ∈ MulAction.orbit Γ y := MulAction.mem_orbit y h
  have hz₁ : h • y ∉ MulAction.orbit Γ x := notMem_orbit_of_orbit_ne hne.symm hz₂
  simp only [swapOrbitMap, hz₁, hz₂, ↓reduceDIte]
  rw [(orbitCoord_eq_iff hfree hz₂ h).mpr rfl]

private lemma swapOrbitMap_of_notMem (x y : X)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) {z : X}
    (hz₁ : z ∉ MulAction.orbit Γ x) (hz₂ : z ∉ MulAction.orbit Γ y) :
    swapOrbitMap x y e z = z := by
  classical simp [swapOrbitMap, hz₁, hz₂]

private lemma swapOrbitMap_involutive (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {x y : X}
    (hne : MulAction.orbit Γ x ≠ MulAction.orbit Γ y)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) :
    Involutive (swapOrbitMap x y e) := fun z ↦ by
  by_cases hz₁ : z ∈ MulAction.orbit Γ x
  · rw [← orbitCoord_smul_eq hz₁, swapOrbitMap_smul_left hfree,
      swapOrbitMap_smul_right hfree hne, e.apply_symm_apply]
  · by_cases hz₂ : z ∈ MulAction.orbit Γ y
    · rw [← orbitCoord_smul_eq hz₂, swapOrbitMap_smul_right hfree hne,
        swapOrbitMap_smul_left hfree, e.symm_apply_apply]
    · rw [swapOrbitMap_of_notMem x y e hz₁ hz₂, swapOrbitMap_of_notMem x y e hz₁ hz₂]

private lemma swapOrbitMap_adj (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {x y : X}
    (hne : MulAction.orbit Γ x ≠ MulAction.orbit Γ y)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) {a b : X}
    (hadj : (MulAction.schreierGraph Γ S X).Adj a b) :
    (MulAction.schreierGraph Γ S X).Adj (swapOrbitMap x y e a) (swapOrbitMap x y e b) := by
  by_cases ha₁ : a ∈ MulAction.orbit Γ x
  · have hb₁ : b ∈ MulAction.orbit Γ x := (mem_orbit_iff_of_schreierGraph_adj hadj).mp ha₁
    rw [← orbitCoord_smul_eq ha₁, ← orbitCoord_smul_eq hb₁] at hadj ⊢
    rwa [swapOrbitMap_smul_left hfree, swapOrbitMap_smul_left hfree,
      schreierGraph_adj_smul_iff hfree, e.symm.map_rel_iff, ← schreierGraph_adj_smul_iff hfree x]
  · by_cases ha₂ : a ∈ MulAction.orbit Γ y
    · have hb₂ : b ∈ MulAction.orbit Γ y := (mem_orbit_iff_of_schreierGraph_adj hadj).mp ha₂
      rw [← orbitCoord_smul_eq ha₂, ← orbitCoord_smul_eq hb₂] at hadj ⊢
      rwa [swapOrbitMap_smul_right hfree hne, swapOrbitMap_smul_right hfree hne,
        schreierGraph_adj_smul_iff hfree, e.map_rel_iff, ← schreierGraph_adj_smul_iff hfree y]
    · have hb₁ : b ∉ MulAction.orbit Γ x := mt (mem_orbit_iff_of_schreierGraph_adj hadj).mpr ha₁
      have hb₂ : b ∉ MulAction.orbit Γ y := mt (mem_orbit_iff_of_schreierGraph_adj hadj).mpr ha₂
      rwa [swapOrbitMap_of_notMem x y e ha₁ ha₂, swapOrbitMap_of_notMem x y e hb₁ hb₂]

private noncomputable def swapOrbitAut (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {x y : X}
    (hne : MulAction.orbit Γ x ≠ MulAction.orbit Γ y)
    (e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) :
    MulAction.schreierGraph Γ S X ≃g MulAction.schreierGraph Γ S X where
  toFun := swapOrbitMap x y e
  invFun := swapOrbitMap x y e
  left_inv := swapOrbitMap_involutive hfree hne e
  right_inv := swapOrbitMap_involutive hfree hne e
  map_rel_iff' {a b} := ⟨fun h ↦ by
    change (MulAction.schreierGraph Γ S X).Adj (swapOrbitMap x y e a) (swapOrbitMap x y e b) at h
    have hadj := swapOrbitMap_adj hfree hne e h
    rwa [swapOrbitMap_involutive hfree hne e a, swapOrbitMap_involutive hfree hne e b] at hadj,
    swapOrbitMap_adj hfree hne e⟩

private lemma not_distinguishing_of_factor_eq_smul {Y : Type*}
    (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {f : X → Y}
    (hc : ∀ φ : (MulAction.schreierGraph Γ S X) ≃g (MulAction.schreierGraph Γ S X),
      f ∘ φ = f → φ = 1)
    {x y : X} {γ : CayleyAutOrigin Γ S}
    (heq : symbolicFactorMap (Γ := Γ) f x = γ • symbolicFactorMap (Γ := Γ) f y) :
    x = y ∧ γ = 1 := by
  have hf_eq : ∀ g : Γ, f (g • x) = f (γ.1.symm g • y) := fun g ↦ by
    simpa [symbolicFactorMap_apply, CayleyAutOrigin.smul_apply] using
      congrArg (fun α : ShiftSpace Γ Y ↦ α g) heq
  by_cases horb : MulAction.orbit Γ x = MulAction.orbit Γ y
  · let σ := sameOrbitAut hfree horb γ.1.symm
    have hσf : f ∘ σ = f := funext fun z ↦ by
      by_cases hz : z ∈ MulAction.orbit Γ x
      · rw [Function.comp_apply, ← orbitCoord_smul_eq hz]
        change f (sameOrbitMap x y γ.1.symm (orbitCoord hz • x)) = f (orbitCoord hz • x)
        rw [sameOrbitMap_smul hfree, hf_eq]
      · rw [Function.comp_apply]
        change f (sameOrbitMap x y γ.1.symm z) = f z
        rw [sameOrbitMap_of_notMem x y γ.1.symm hz]
    have hσ1 : σ = 1 := hc σ hσf
    have hx_eq : x = y := by
      have h1 := DFunLike.congr_fun hσ1 ((1 : Γ) • x)
      change sameOrbitMap x y γ.1.symm ((1 : Γ) • x) = (1 : Γ) • x at h1
      rw [sameOrbitMap_smul hfree, CayleyAutOrigin.symm_apply_one, one_smul, one_smul] at h1
      exact h1.symm
    refine ⟨hx_eq, ?_⟩
    subst hx_eq
    ext g
    have hg := DFunLike.congr_fun hσ1 (γ.1 g • x)
    change sameOrbitMap x x γ.1.symm (γ.1 g • x) = γ.1 g • x at hg
    rw [sameOrbitMap_smul hfree, γ.1.symm_apply_apply] at hg
    exact (smul_left_injective_of_free hfree x hg).symm
  · let σ := swapOrbitAut hfree horb γ.1
    have hσf : f ∘ σ = f := funext fun z ↦ by
      by_cases hz₁ : z ∈ MulAction.orbit Γ x
      · rw [Function.comp_apply, ← orbitCoord_smul_eq hz₁]
        change f (swapOrbitMap x y γ.1 (orbitCoord hz₁ • x)) = f (orbitCoord hz₁ • x)
        rw [swapOrbitMap_smul_left hfree, hf_eq]
      · by_cases hz₂ : z ∈ MulAction.orbit Γ y
        · rw [Function.comp_apply, ← orbitCoord_smul_eq hz₂]
          change f (swapOrbitMap x y γ.1 (orbitCoord hz₂ • y)) = f (orbitCoord hz₂ • y)
          rw [swapOrbitMap_smul_right hfree horb, hf_eq (γ.1 (orbitCoord hz₂)),
            γ.1.symm_apply_apply]
        · rw [Function.comp_apply]
          change f (swapOrbitMap x y γ.1 z) = f z
          rw [swapOrbitMap_of_notMem x y γ.1 hz₁ hz₂]
    have hσ1 : σ = 1 := hc σ hσf
    have hxy : y = x := by
      have h1 := DFunLike.congr_fun hσ1 ((1 : Γ) • x)
      change swapOrbitMap x y γ.1 ((1 : Γ) • x) = (1 : Γ) • x at h1
      rwa [swapOrbitMap_smul_left hfree, CayleyAutOrigin.symm_apply_one, one_smul, one_smul] at h1
    exact (horb (hxy ▸ rfl)).elim

private lemma distinguishing_of_injective_and_forall_ne_smul {Y : Type*}
    (hGen : Subgroup.closure S = ⊤) (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {f : X → Y}
    (hinj : Injective (symbolicFactorMap (Γ := Γ) f))
    (hno : ∀ γ : CayleyAutOrigin Γ S, γ ≠ 1 → ∀ x y : X,
      symbolicFactorMap (Γ := Γ) f x ≠ γ • symbolicFactorMap (Γ := Γ) f y) :
    ∀ ψ : (MulAction.schreierGraph Γ S X) ≃g (MulAction.schreierGraph Γ S X),
      f ∘ ψ = f → ψ = 1 := by
  intro ψ hψ
  by_contra hψ_ne
  have hex : ∃ x : X, ψ x ≠ x := by by_contra! hall; exact hψ_ne (RelIso.ext hall)
  obtain ⟨x, hx⟩ := hex
  let y : X := ψ x
  have hmem_y : ∀ g : Γ, ψ (g • x) ∈ MulAction.orbit Γ y := fun g ↦ by
    obtain ⟨p⟩ := (schreierGraph_reachable_iff_mem_orbit hGen x (g • x)).mpr
      (MulAction.mem_orbit x g)
    exact (schreierGraph_reachable_iff_mem_orbit hGen y (ψ (g • x))).mp ⟨p.map ψ.toHom⟩
  have hmem_x : ∀ h : Γ, ψ.symm (h • y) ∈ MulAction.orbit Γ x := fun h ↦ by
    obtain ⟨q⟩ := (schreierGraph_reachable_iff_mem_orbit hGen y (h • y)).mpr
      (MulAction.mem_orbit y h)
    have hreach : (MulAction.schreierGraph Γ S X).Reachable (ψ.symm y) (ψ.symm (h • y)) :=
      ⟨q.map ψ.symm.toHom⟩
    rw [show ψ.symm y = x from ψ.symm_apply_apply x] at hreach
    exact (schreierGraph_reachable_iff_mem_orbit hGen x (ψ.symm (h • y))).mp hreach
  let γ_fn : Γ → Γ := fun g ↦ orbitCoord (hmem_y g)
  let δ_fn : Γ → Γ := fun h ↦ orbitCoord (hmem_x h)
  have hγ_spec : ∀ g : Γ, γ_fn g • y = ψ (g • x) := fun g ↦ orbitCoord_smul_eq (hmem_y g)
  have hδ_spec : ∀ h : Γ, δ_fn h • x = ψ.symm (h • y) := fun h ↦ orbitCoord_smul_eq (hmem_x h)
  let e : SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S :=
    { toFun := γ_fn
      invFun := δ_fn
      left_inv := fun g ↦ smul_left_injective_of_free hfree x
        (show δ_fn (γ_fn g) • x = g • x by rw [hδ_spec, hγ_spec, ψ.symm_apply_apply])
      right_inv := fun h ↦ smul_left_injective_of_free hfree y
        (show γ_fn (δ_fn h) • y = h • y by rw [hγ_spec, hδ_spec, ψ.apply_symm_apply])
      map_rel_iff' := fun {g₁ g₂} ↦ by
        change (SimpleGraph.rightCayley S).Adj (γ_fn g₁) (γ_fn g₂) ↔
          (SimpleGraph.rightCayley S).Adj g₁ g₂
        rw [← schreierGraph_adj_smul_iff hfree y, hγ_spec, hγ_spec, ψ.map_rel_iff,
          schreierGraph_adj_smul_iff hfree x] }
  have he1 : e 1 = 1 := smul_left_injective_of_free hfree y (by
    change γ_fn 1 • y = 1 • y; rw [hγ_spec, one_smul, one_smul])
  let γ : CayleyAutOrigin Γ S := ⟨e, he1⟩
  have hfac : symbolicFactorMap (Γ := Γ) f x = γ⁻¹ • symbolicFactorMap (Γ := Γ) f y := by
    ext g
    have hfψ : f (g • x) = f (ψ (g • x)) := (congrFun hψ (g • x)).symm
    change f (g • x) = f (γ_fn g • y)
    rw [hfψ, ← hγ_spec g]
  by_cases hγ1 : γ = 1
  · rw [hγ1, inv_one, one_smul] at hfac; exact hx (hinj hfac).symm
  · exact hno γ⁻¹ (inv_ne_one.mpr hγ1) x y hfac

end GroupOrbitHelpers

end OrbitAutomorphismHelpers

section Characterization

/-- For any map `φ : X → ShiftSpace Γ Y`, avoiding nontrivial `CayleyAutOrigin Γ S`-translates of
image points is equivalent to pairwise disjointness of the translated images
`(γ • ·) '' Set.range φ` over `γ : CayleyAutOrigin Γ S`. -/
theorem forall_ne_cayleyAutOrigin_smul_iff_pairwise_disjoint {Γ X Y : Type*} [Group Γ]
    {S : Set Γ} (φ : X → ShiftSpace Γ Y) :
    (∀ γ : CayleyAutOrigin Γ S, γ ≠ 1 → ∀ x y : X, φ x ≠ γ • φ y) ↔
      Pairwise (fun γ₁ γ₂ : CayleyAutOrigin Γ S ↦
        Disjoint ((γ₁ • ·) '' Set.range φ) ((γ₂ • ·) '' Set.range φ)) := by
  constructor
  · intro hno γ₁ γ₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hxy⟩
    dsimp only at hxy
    have hmul : φ x = (γ₁⁻¹ * γ₂) • φ y := by rw [mul_smul, hxy, inv_smul_smul]
    exact hno (γ₁⁻¹ * γ₂) (inv_mul_eq_one.not.mpr hne) x y hmul
  · intro hdisj γ hγ x y heq
    exact Set.disjoint_left.mp (hdisj hγ.symm)
      ⟨φ x, ⟨x, rfl⟩, one_smul _ _⟩ ⟨φ y, ⟨y, rfl⟩, heq.symm⟩

/-- For a free action `Γ ↷ X` and symmetric generating set `S`, a measurable map `f : X → Y` is a
Borel distinguishing coloring of `MulAction.schreierGraph Γ S X` if and only if
`symbolicFactorMap f` is injective and `symbolicFactorMap f x ≠ γ • symbolicFactorMap f y` for all
`γ ≠ 1` in `CayleyAutOrigin Γ S` and all `x, y : X`. -/
theorem isBorelDistinguishingColoring_schreierGraph_iff {Γ X Y : Type*} [Group Γ] [MulAction Γ X]
    [MeasurableSpace X] [MeasurableSpace Y] {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {f : X → Y} (hf : Measurable f) :
    (MulAction.schreierGraph Γ S X).IsBorelDistinguishingColoring f ↔
      Injective (symbolicFactorMap (Γ := Γ) f) ∧
        ∀ γ : CayleyAutOrigin Γ S, γ ≠ 1 → ∀ x y : X,
          symbolicFactorMap (Γ := Γ) f x ≠ γ • symbolicFactorMap (Γ := Γ) f y := by
  refine ⟨fun hc ↦ ⟨fun x y hxy ↦ ?_, fun γ hγ x y hxy ↦ ?_⟩, fun ⟨hinj, hno⟩ ↦ ?_⟩
  · exact (not_distinguishing_of_factor_eq_smul hfree hc.isDistinguishing
      (γ := (1 : CayleyAutOrigin Γ S)) (by simpa using hxy)).1
  · exact hγ (not_distinguishing_of_factor_eq_smul hfree hc.isDistinguishing hxy).2
  · exact ⟨hf, distinguishing_of_injective_and_forall_ne_smul hS.closure_eq_top hfree hinj hno⟩

/-- For a free action `Γ ↷ X` and symmetric generating set `S`, a measurable map `f : X → Y` is a
Borel distinguishing coloring of `MulAction.schreierGraph Γ S X` if and only if
`symbolicFactorMap f` is injective and the `CayleyAutOrigin Γ S`-translates of
`Set.range (symbolicFactorMap f)` are pairwise disjoint. -/
theorem isBorelDistinguishingColoring_schreierGraph_iff_pairwise_disjoint {Γ X Y : Type*}
    [Group Γ] [MulAction Γ X] [MeasurableSpace X] [MeasurableSpace Y] {S : Set Γ}
    (hS : Group.IsSymmetricGeneratingSet S) (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x)
    {f : X → Y} (hf : Measurable f) :
    (MulAction.schreierGraph Γ S X).IsBorelDistinguishingColoring f ↔
      Injective (symbolicFactorMap (Γ := Γ) f) ∧
        Pairwise (fun γ₁ γ₂ : CayleyAutOrigin Γ S ↦
          Disjoint ((γ₁ • ·) '' Set.range (symbolicFactorMap (Γ := Γ) f))
            ((γ₂ • ·) '' Set.range (symbolicFactorMap (Γ := Γ) f))) := by
  rw [isBorelDistinguishingColoring_schreierGraph_iff hS hfree hf,
    forall_ne_cayleyAutOrigin_smul_iff_pairwise_disjoint]

/-- Three-way equivalence characterizing when a measurable map `f : X → Y` is a Borel
distinguishing coloring of `MulAction.schreierGraph Γ S X` for a free action `Γ ↷ X` and symmetric
generating set `S`, in terms of injectivity and `CayleyAutOrigin Γ S`-translate disjointness of
`symbolicFactorMap f`. -/
theorem proposition_equivalence {Γ X Y : Type*} [Group Γ] [MulAction Γ X]
    [MeasurableSpace X] [MeasurableSpace Y] {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {f : X → Y} (hf : Measurable f) :
    List.TFAE
      [(MulAction.schreierGraph Γ S X).IsBorelDistinguishingColoring f,
       Injective (symbolicFactorMap (Γ := Γ) f) ∧
         ∀ γ : CayleyAutOrigin Γ S, γ ≠ 1 → ∀ x y : X,
           symbolicFactorMap (Γ := Γ) f x ≠ γ • symbolicFactorMap (Γ := Γ) f y,
       Injective (symbolicFactorMap (Γ := Γ) f) ∧
         Pairwise (fun γ₁ γ₂ : CayleyAutOrigin Γ S ↦
           Disjoint ((γ₁ • ·) '' Set.range (symbolicFactorMap (Γ := Γ) f))
             ((γ₂ • ·) '' Set.range (symbolicFactorMap (Γ := Γ) f)))] := by
  tfae_have 1 ↔ 2 := isBorelDistinguishingColoring_schreierGraph_iff hS hfree hf
  tfae_have 2 ↔ 3 := and_congr_right' (forall_ne_cayleyAutOrigin_smul_iff_pairwise_disjoint _)
  tfae_finish

/-- For any symmetric generating set `S` of `Γ`, a measurable map `f : MulAction.freePart Γ Z → Y`
is a Borel distinguishing coloring of `MulAction.freePartSchreierGraph Γ S Z` if and only if
`symbolicFactorMap f` is injective and avoids nontrivial `CayleyAutOrigin Γ S`-translates. -/
theorem isBorelDistinguishingColoring_freePartSchreierGraph_iff {Γ Z Y : Type*} [Group Γ]
    [MulAction Γ Z] [MeasurableSpace Z] [MeasurableSpace Y] {S : Set Γ}
    (hS : Group.IsSymmetricGeneratingSet S)
    {f : MulAction.freePart Γ Z → Y} (hf : Measurable f) :
    (MulAction.freePartSchreierGraph Γ S Z).IsBorelDistinguishingColoring f ↔
      Injective (symbolicFactorMap (Γ := Γ) f) ∧
        ∀ γ : CayleyAutOrigin Γ S, γ ≠ 1 → ∀ x y : MulAction.freePart Γ Z,
          symbolicFactorMap (Γ := Γ) f x ≠ γ • symbolicFactorMap (Γ := Γ) f y := by
  rw [← schreierGraph_freePart_eq]
  exact isBorelDistinguishingColoring_schreierGraph_iff hS smul_ne_self_freePart hf

/-- For any symmetric generating set `S` of `Γ`, a measurable map `f : MulAction.freePart Γ Z → Y`
is a Borel distinguishing coloring of `MulAction.freePartSchreierGraph Γ S Z` if and only if
`symbolicFactorMap f` is injective and the `CayleyAutOrigin Γ S`-translates of its range are
pairwise disjoint. -/
theorem isBorelDistinguishingColoring_freePartSchreierGraph_iff_pairwise_disjoint {Γ Z Y : Type*}
    [Group Γ] [MulAction Γ Z] [MeasurableSpace Z] [MeasurableSpace Y] {S : Set Γ}
    (hS : Group.IsSymmetricGeneratingSet S)
    {f : MulAction.freePart Γ Z → Y} (hf : Measurable f) :
    (MulAction.freePartSchreierGraph Γ S Z).IsBorelDistinguishingColoring f ↔
      Injective (symbolicFactorMap (Γ := Γ) f) ∧
        Pairwise (fun γ₁ γ₂ : CayleyAutOrigin Γ S ↦
          Disjoint ((γ₁ • ·) '' Set.range (symbolicFactorMap (Γ := Γ) f))
            ((γ₂ • ·) '' Set.range (symbolicFactorMap (Γ := Γ) f))) := by
  rw [← schreierGraph_freePart_eq]
  exact isBorelDistinguishingColoring_schreierGraph_iff_pairwise_disjoint hS smul_ne_self_freePart
    hf

end Characterization

section Remark11

/-- On standard Borel spaces over a countable group `Γ` acting freely and measurably on `X`, every
Borel distinguishing coloring `f : X → Y` of `MulAction.schreierGraph Γ S X` induces a measurable
embedding `symbolicFactorMap f : X → ShiftSpace Γ Y`. -/
theorem measurableEmbedding_symbolicFactorMap_of_isBorelDistinguishingColoring
    {Γ X Y : Type*} [Group Γ] [Countable Γ] [MulAction Γ X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul Γ X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {S : Set Γ}
    (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x) {f : X → Y}
    (hf : (MulAction.schreierGraph Γ S X).IsBorelDistinguishingColoring f) :
    MeasurableEmbedding (symbolicFactorMap (Γ := Γ) f) := by
  have hinj : Injective (symbolicFactorMap (Γ := Γ) f) := fun x y hxy ↦
    (not_distinguishing_of_factor_eq_smul hfree hf.isDistinguishing
      (γ := (1 : CayleyAutOrigin Γ S)) (by simpa using hxy)).1
  exact (measurable_symbolicFactorMap hf.measurable).measurableEmbedding hinj

/-- On standard Borel spaces `Z` and `Y` over a countable group `Γ` with measurable scalar
multiplication on `Z`, every Borel distinguishing coloring `f : MulAction.freePart Γ Z → Y` of
`MulAction.freePartSchreierGraph Γ S Z` induces a measurable embedding `symbolicFactorMap f`. -/
theorem measurableEmbedding_symbolicFactorMap_of_freePartSchreierGraph
    {Γ Z Y : Type*} [Group Γ] [Countable Γ] [MulAction Γ Z]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableConstSMul Γ Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] {S : Set Γ}
    {f : MulAction.freePart Γ Z → Y}
    (hf : (MulAction.freePartSchreierGraph Γ S Z).IsBorelDistinguishingColoring f) :
    MeasurableEmbedding (symbolicFactorMap (Γ := Γ) f) := by
  have : StandardBorelSpace (MulAction.freePart Γ Z) := MulAction.freePart_standardBorelSpace
  rw [← schreierGraph_freePart_eq] at hf
  exact measurableEmbedding_symbolicFactorMap_of_isBorelDistinguishingColoring
    smul_ne_self_freePart hf

/-- Any `Γ`-equivariant map `φ : X → ShiftSpace Γ Y` coincides with the symbolic factor map of its
evaluation `x ↦ φ x 1` at the identity element. -/
theorem symbolicFactorMap_eval_one_of_equivariant {Γ X Y : Type*} [Group Γ] [MulAction Γ X]
    {φ : X → ShiftSpace Γ Y} (hφ_equiv : ∀ (g : Γ) (x : X), φ (g • x) = g • φ x) :
    symbolicFactorMap (Γ := Γ) (fun x ↦ φ x 1) = φ := by
  ext x g; rw [symbolicFactorMap_apply, hφ_equiv, ShiftSpace.smul_apply, one_mul]

/-- For a free action `Γ ↷ X` and symmetric generating set `S`, if `φ : X → ShiftSpace Γ Y` is a
measurable `Γ`-equivariant injection such that `φ x ≠ γ • φ y` for all `γ ≠ 1` in
`CayleyAutOrigin Γ S` and all `x, y : X`, then `x ↦ φ x 1` is a Borel distinguishing coloring of
`MulAction.schreierGraph Γ S X`. -/
theorem isBorelDistinguishingColoring_eval_one_of_equivariant_inj {Γ X Y : Type*} [Group Γ]
    [MulAction Γ X] [MeasurableSpace X] [MeasurableSpace Y] {S : Set Γ}
    (hS : Group.IsSymmetricGeneratingSet S) (hfree : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x)
    {φ : X → ShiftSpace Γ Y} (hφ_meas : Measurable φ)
    (hφ_equiv : ∀ (g : Γ) (x : X), φ (g • x) = g • φ x) (hφ_inj : Injective φ)
    (hφ_aut : ∀ γ : CayleyAutOrigin Γ S, γ ≠ 1 → ∀ x y : X, φ x ≠ γ • φ y) :
    (MulAction.schreierGraph Γ S X).IsBorelDistinguishingColoring (fun x ↦ φ x 1) := by
  have hf_meas : Measurable (fun x : X ↦ φ x 1) := (ShiftSpace.measurable_eval 1).comp hφ_meas
  rw [isBorelDistinguishingColoring_schreierGraph_iff hS hfree hf_meas,
    symbolicFactorMap_eval_one_of_equivariant hφ_equiv]
  exact ⟨hφ_inj, hφ_aut⟩

/-- For any symmetric generating set `S` of `Γ`, if `φ : MulAction.freePart Γ Z → ShiftSpace Γ Y`
is a measurable `Γ`-equivariant injection avoiding nontrivial `CayleyAutOrigin Γ S`-translates,
then `x ↦ φ x 1` is a Borel distinguishing coloring of `MulAction.freePartSchreierGraph Γ S Z`. -/
theorem isBorelDistinguishingColoring_freePartSchreierGraph_eval_one {Γ Z Y : Type*} [Group Γ]
    [MulAction Γ Z] [MeasurableSpace Z] [MeasurableSpace Y] {S : Set Γ}
    (hS : Group.IsSymmetricGeneratingSet S)
    {φ : MulAction.freePart Γ Z → ShiftSpace Γ Y} (hφ_meas : Measurable φ)
    (hφ_equiv : ∀ (g : Γ) (x : MulAction.freePart Γ Z), φ (g • x) = g • φ x)
    (hφ_inj : Injective φ)
    (hφ_aut : ∀ γ : CayleyAutOrigin Γ S, γ ≠ 1 → ∀ x y : MulAction.freePart Γ Z,
      φ x ≠ γ • φ y) :
    (MulAction.freePartSchreierGraph Γ S Z).IsBorelDistinguishingColoring (fun x ↦ φ x 1) := by
  rw [← schreierGraph_freePart_eq]
  exact isBorelDistinguishingColoring_eval_one_of_equivariant_inj hS smul_ne_self_freePart hφ_meas
    hφ_equiv hφ_inj hφ_aut

end Remark11

section Applications

/-- If `CayleyAutOrigin Γ S` is a subsingleton for a symmetric generating set `S` of `Γ`, then the
Schreier graph induced by the free part of the right shift action `Γ ↷ ShiftSpace Γ (Fin n)` has
Borel distinguishing number at most `n`. -/
theorem trivial_cayleyAutOrigin_distinguishing_le {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsSymmetricGeneratingSet S) (htriv : Subsingleton (CayleyAutOrigin Γ S))
    (n : ℕ) :
    (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))).borelDistinguishingNumber ≤
      (n : Cardinal.{0}) := by
  refine SimpleGraph.borelDistinguishingNumber_le_natCast_iff.mpr ⟨fun x ↦ x.1 1, ?_⟩
  exact isBorelDistinguishingColoring_freePartSchreierGraph_eval_one hS measurable_subtype_coe
    (fun _ _ ↦ rfl) Subtype.coe_injective (fun γ hγ ↦ (hγ (htriv.elim γ 1)).elim)

/-- Pulling back a Borel distinguishing coloring along a measurable `Γ`-equivariant injection
`f : X → Y` between free `Γ`-spaces with symmetric generating set `S` yields a Borel distinguishing
coloring of `MulAction.schreierGraph Γ S X`. -/
theorem isBorelDistinguishingColoring_comp_of_equivariant_inj {Γ X Y K : Type*} [Group Γ]
    [MulAction Γ X] [MulAction Γ Y] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace K]
    {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    (hfreeX : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x)
    (hfreeY : ∀ (g : Γ) (y : Y), g ≠ 1 → g • y ≠ y)
    {f : X → Y} (hf_meas : Measurable f) (hf_inj : Injective f)
    (hf_equiv : ∀ (g : Γ) (x : X), f (g • x) = g • f x) {c : Y → K}
    (hc : (MulAction.schreierGraph Γ S Y).IsBorelDistinguishingColoring c) :
    (MulAction.schreierGraph Γ S X).IsBorelDistinguishingColoring (c ∘ f) := by
  obtain ⟨hc_inj, hc_disj⟩ :=
    (isBorelDistinguishingColoring_schreierGraph_iff_pairwise_disjoint hS hfreeY
      hc.measurable).mp hc
  rw [isBorelDistinguishingColoring_schreierGraph_iff_pairwise_disjoint hS hfreeX
      (hc.measurable.comp hf_meas), symbolicFactorMap_comp_of_equivariant c hf_equiv]
  refine ⟨hc_inj.comp hf_inj, fun γ₁ γ₂ hγ ↦ ?_⟩
  have hsub : Set.range (symbolicFactorMap (Γ := Γ) c ∘ f) ⊆
      Set.range (symbolicFactorMap (Γ := Γ) c) :=
    Set.range_comp_subset_range f (symbolicFactorMap (Γ := Γ) c)
  exact (hc_disj hγ).mono (Set.image_mono hsub) (Set.image_mono hsub)

/-- For any symmetric generating set `S` of `Γ`, a measurable `Γ`-equivariant injection `f : X → Y`
between free `Γ`-spaces implies that the Borel distinguishing number of
`MulAction.schreierGraph Γ S X` is at most that of `MulAction.schreierGraph Γ S Y`. -/
theorem embedding_comparison {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    (hfreeX : ∀ (g : Γ) (x : X), g ≠ 1 → g • x ≠ x)
    (hfreeY : ∀ (g : Γ) (y : Y), g ≠ 1 → g • y ≠ y)
    {f : X → Y} (hf_meas : Measurable f) (hf_inj : Injective f)
    (hf_equiv : ∀ (g : Γ) (x : X), f (g • x) = g • f x) :
    (MulAction.schreierGraph Γ S X).borelDistinguishingNumber ≤
      (MulAction.schreierGraph Γ S Y).borelDistinguishingNumber := by
  let GX := MulAction.schreierGraph Γ S X
  let GY := MulAction.schreierGraph Γ S Y
  by_cases hne : GY.borelDistinguishingSet.Nonempty
  · rw [SimpleGraph.borelDistinguishingNumber_eq_sInf hne]
    refine le_csInf hne ?_
    rintro κ ⟨K, _, _, c, rfl, hc⟩
    exact SimpleGraph.borelDistinguishingNumber_le_of_isBorelDistinguishingColoring
      (isBorelDistinguishingColoring_comp_of_equivariant_inj hS hfreeX hfreeY hf_meas hf_inj
        hf_equiv hc)
  · rw [SimpleGraph.borelDistinguishingNumber_eq_succ_continuum_of_not_nonempty hne]
    by_cases hneX : GX.borelDistinguishingSet.Nonempty
    · obtain ⟨κ, hκ⟩ := hneX
      have hκ_le : GX.borelDistinguishingNumber ≤ κ := by
        rw [SimpleGraph.borelDistinguishingNumber_eq_sInf ⟨κ, hκ⟩]
        exact csInf_le (OrderBot.bddBelow _) hκ
      obtain ⟨K, _, _, _, rfl, _⟩ := hκ
      obtain ⟨s, _, ⟨e⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv K
      have hκ_c : #K ≤ 𝔠 :=
        (Cardinal.mk_congr e.toEquiv).trans_le ((Cardinal.mk_set_le s).trans_eq Cardinal.mk_real)
      exact hκ_le.trans (hκ_c.trans (Order.le_succ 𝔠))
    · rw [SimpleGraph.borelDistinguishingNumber_eq_succ_continuum_of_not_nonempty hneX]

/-- For any symmetric generating set `S` of `Γ`, a measurable `Γ`-equivariant injection `f : X → Y`
between `Γ`-spaces restricts to their free parts and implies that the Borel distinguishing number
of `MulAction.freePartSchreierGraph Γ S X` is at most that of
`MulAction.freePartSchreierGraph Γ S Y`. -/
theorem embedding_comparison_freePart {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
    [MeasurableSpace X] [MeasurableSpace Y] {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    {f : X → Y} (hf_meas : Measurable f) (hf_inj : Injective f)
    (hf_equiv : ∀ (g : Γ) (x : X), f (g • x) = g • f x) :
    (MulAction.freePartSchreierGraph Γ S X).borelDistinguishingNumber ≤
      (MulAction.freePartSchreierGraph Γ S Y).borelDistinguishingNumber := by
  have hmem : ∀ x : MulAction.freePart Γ X, f x.1 ∈ MulAction.freePart Γ Y :=
    fun x g hg hfix ↦ x.2 g hg (hf_inj ((hf_equiv g x.1).trans hfix))
  let f' : MulAction.freePart Γ X → MulAction.freePart Γ Y := fun x ↦ ⟨f x.1, hmem x⟩
  have hf'_meas : Measurable f' := (hf_meas.comp measurable_subtype_coe).subtype_mk
  have hf'_inj : Injective f' := fun x₁ x₂ h ↦ Subtype.ext (hf_inj (congrArg Subtype.val h))
  have hf'_equiv : ∀ (g : Γ) (x : MulAction.freePart Γ X), f' (g • x) = g • f' x :=
    fun g x ↦ Subtype.ext (hf_equiv g x.1)
  rw [← schreierGraph_freePart_eq, ← schreierGraph_freePart_eq]
  exact embedding_comparison hS smul_ne_self_freePart smul_ne_self_freePart hf'_meas hf'_inj
    hf'_equiv

end Applications

end Papers.arxiv_2609_15003
