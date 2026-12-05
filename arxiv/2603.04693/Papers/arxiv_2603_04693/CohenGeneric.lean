module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.IntRect
public import PaperLib.SetTheory.Descriptive.BernoulliFreePart
public import Mathlib.Topology.Baire.BaireMeasurable

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Baire-Category Cohen Forcing on the Bernoulli Free Part

This module develops a Baire-category Cohen forcing API on the free part
$F(2^{\mathbb{Z}^n}) =$ `Descriptive.addFreePart Bool (Fin n → ℤ)` of the Boolean Bernoulli shift
over $\mathbb{Z}^n$, providing the generic-orbit and density arguments used to analyze Borel
regulated partitions of $F(2^{\mathbb{Z}^n})$.

## Main declarations

- Free-part cylinder nonemptiness, Baire space structure, and shift invariance of Baire category:
  `Papers.arxiv_2603_04693.exists_mem_addFreePart_agree_on`,
  `Papers.arxiv_2603_04693.nonempty_freeCylinder_bool`,
  `Papers.arxiv_2603_04693.baireSpace_addFreePart`,
  `Papers.arxiv_2603_04693.mem_residual_preimage_freeShift_iff`,
  `Papers.arxiv_2603_04693.isMeagre_preimage_freeShift_iff`,
  `Papers.arxiv_2603_04693.baireMeasurableSet_preimage_freeShift_iff`.
- Cohen conditions and cylinder / amalgamation / translation operations:
  `Papers.arxiv_2603_04693.CohenCond`, `Papers.arxiv_2603_04693.CohenCond.empty`,
  `Papers.arxiv_2603_04693.CohenCond.ofFun`, `Papers.arxiv_2603_04693.CohenCond.cyl`,
  `Papers.arxiv_2603_04693.isOpen_iff_exists_cohenCond`,
  `Papers.arxiv_2603_04693.instCountableCohenCond`,
  `Papers.arxiv_2603_04693.CohenCond.Extends`,
  `Papers.arxiv_2603_04693.CohenCond.extends_iff_cyl_subset`,
  `Papers.arxiv_2603_04693.CohenCond.extendDom`,
  `Papers.arxiv_2603_04693.CohenCond.exists_cube_extension`,
  `Papers.arxiv_2603_04693.CohenCond.exists_cube_extension_dvd`,
  `Papers.arxiv_2603_04693.CohenCond.translate`,
  `Papers.arxiv_2603_04693.CohenCond.union`,
  `Papers.arxiv_2603_04693.CohenCond.biUnion`,
  `Papers.arxiv_2603_04693.CohenCond.exists_disjoint_translate_of_infinite`,
  `Papers.arxiv_2603_04693.CohenCond.exists_disjoint_translates_of_infinite`.
- Baire-category forcing relation and density / localization / shift-genericity theorems:
  `Papers.arxiv_2603_04693.Forces`,
  `Papers.arxiv_2603_04693.forces_iff_isMeagre_diff`,
  `Papers.arxiv_2603_04693.forces_empty_iff_mem_residual`,
  `Papers.arxiv_2603_04693.forces_translate`,
  `Papers.arxiv_2603_04693.exists_mem_of_forces_and_mem_residual`,
  `Papers.arxiv_2603_04693.exists_forces_of_not_isMeagre`,
  `Papers.arxiv_2603_04693.exists_forces_of_measurableSet_and_not_isMeagre`,
  `Papers.arxiv_2603_04693.exists_forces_or_forces_compl`,
  `Papers.arxiv_2603_04693.exists_forces_of_forces_iUnion`,
  `Papers.arxiv_2603_04693.exists_forces_of_exists_mem_residual`,
  `Papers.arxiv_2603_04693.forces_of_forall_exists_forces`,
  `Papers.arxiv_2603_04693.mem_residual_exists_freeShift_of_forces_of_infinite`,
  `Papers.arxiv_2603_04693.not_forces_of_forces_compl_on_infinite_shift`,
  `Papers.arxiv_2603_04693.not_forces_eval_eq_of_notMem`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - `\label{sec:8}`, `\label{sec:7.2}`: Cohen forcing poset $\mathbb{P}$ of
    finite partial assignments $R \to \{0, 1\}$ adding a generic element of $F(2^{\mathbb{Z}^n})$,
    density of disjointly translated extensions along infinite sets, amalgamation of finitely many
    disjointly translated conditions into a cube condition $p_0$ on $[-s, s]^n \cap \mathbb{Z}^n$,
    and cube extensions with side parameter divisible by $D > 0$.
  - `\label{sec:7.3}`, `\label{sec:9}`: Higher-dimensional Cohen forcing reductions and generic
    realization of shift-existential Borel properties on $F(2^{\mathbb{Z}^n})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_04693

open Filter Set TopologicalSpace
open scoped Topology

local notation "FreeSpace " n:max => Descriptive.addFreePart Bool (Fin n → ℤ)

/-! ### 1. Cylinder Nonemptiness, Baire Space Structure, and Shift Invariance -/

section FreePartBaire

/-- Every finite partial Boolean assignment on $\mathbb{Z}^n$ extends to a configuration in the
free part `Descriptive.addFreePart Bool (Fin n → ℤ)`. -/
theorem exists_mem_addFreePart_agree_on {n : ℕ} (U : Finset (Fin n → ℤ))
    (f : (Fin n → ℤ) → Bool) :
    ∃ x : FreeSpace n, ∀ v ∈ U, x.1 v = f v := by
  cases n with
  | zero =>
    refine ⟨⟨f, ?_⟩, fun _ _ ↦ rfl⟩
    rw [Descriptive.mem_addFreePart_iff]
    exact fun g hg ↦ (hg (Subsingleton.elim g 0)).elim
  | succ m =>
    obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset U
    let x₀ : (Fin (m + 1) → ℤ) → Bool := fun v ↦ if v ∈ U then f v else decide (v = v₀)
    have hx₀ : x₀ ∈ FreeSpace (m + 1) := by
      rw [Descriptive.mem_addFreePart_iff]
      intro g hg hshift
      let S : Finset (Fin (m + 1) → ℤ) := U.filter (fun v ↦ f v = true) ∪ {v₀}
      have hmemS : ∀ v, v ∈ S ↔ x₀ v = true := fun v ↦ by
        by_cases hv : v ∈ U
        · simp [S, x₀, hv, show v ≠ v₀ from fun h ↦ hv₀ (h ▸ hv)]
        · simp [S, x₀, hv]
      have hmap_sub : S.map (Equiv.addRight g).toEmbedding ⊆ S := fun w hw ↦ by
        rcases Finset.mem_map.mp hw with ⟨v, hvS, rfl⟩
        rw [hmemS] at hvS ⊢
        simpa [SymbolicDynamics.FullShift.shift_apply, add_comm] using
          (congr_fun hshift v).trans hvS
      have hmap_eq : S.map (Equiv.addRight g).toEmbedding = S :=
        Finset.eq_of_subset_of_card_le hmap_sub (Finset.card_map _).ge
      have hsum := congr_arg (fun T : Finset (Fin (m + 1) → ℤ) ↦ ∑ w ∈ T, w) hmap_eq
      rw [Finset.sum_map] at hsum
      simp only [Equiv.toEmbedding_apply, Equiv.coe_addRight, Finset.sum_add_distrib,
        Finset.sum_const, add_eq_left] at hsum
      have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨v₀, by simp [S]⟩
      apply hg; ext i
      have hi := congr_fun hsum i
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hcard_pos.ne')
    exact ⟨⟨x₀, hx₀⟩, fun v hv ↦ ite_eq_left hv⟩

/-- Every clopen cylinder `Descriptive.freeCylinder U f` in `FreeSpace n` is nonempty. -/
theorem nonempty_freeCylinder_bool {n : ℕ} (U : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Bool) :
    (Descriptive.freeCylinder U f).Nonempty :=
  let ⟨x, hx⟩ := exists_mem_addFreePart_agree_on U f
  ⟨x, Descriptive.mem_freeCylinder_iff.mpr hx⟩

/-- `Descriptive.addFreePart Bool (Fin n → ℤ)` is nonempty for every $n \in \mathbb{N}$. -/
scoped instance instNonemptyAddFreePartBool (n : ℕ) : Nonempty (FreeSpace n) :=
  let ⟨x, _⟩ := nonempty_freeCylinder_bool (n := n) ∅ (fun _ ↦ false); ⟨x⟩

/-- Polish space instance on `Descriptive.addFreePart Bool (Fin n → ℤ)`. -/
scoped instance instPolishSpaceAddFreePartBool (n : ℕ) : PolishSpace (FreeSpace n) :=
  Descriptive.polishSpace_addFreePart

/-- Baire space instance on `Descriptive.addFreePart Bool (Fin n → ℤ)`. -/
scoped instance instBaireSpaceAddFreePartBool (n : ℕ) : BaireSpace (FreeSpace n) := inferInstance

/-- The free part `Descriptive.addFreePart Bool (Fin n → ℤ)` is a Baire space for every $n$. -/
theorem baireSpace_addFreePart (n : ℕ) : BaireSpace (FreeSpace n) := inferInstance

/-- Pushing forward the residual filter along `Descriptive.freeShift g` leaves it invariant. -/
theorem map_freeShift_residual {n : ℕ} (g : Fin n → ℤ) :
    Filter.map (Descriptive.freeShift g) (residual (FreeSpace n)) = residual (FreeSpace n) :=
  (Descriptive.homeomorphFreeShift g).residual_map_eq

/-- Membership in `residual` is invariant under preimage by `Descriptive.freeShift g`. -/
theorem mem_residual_preimage_freeShift_iff {n : ℕ} {g : Fin n → ℤ}
    {A : Set (FreeSpace n)} :
    Descriptive.freeShift g ⁻¹' A ∈ residual (FreeSpace n) ↔ A ∈ residual (FreeSpace n) := by
  conv_rhs => rw [← map_freeShift_residual g]
  rfl

/-- Meagreness is invariant under preimage by `Descriptive.freeShift g`. -/
theorem isMeagre_preimage_freeShift_iff {n : ℕ} {g : Fin n → ℤ}
    {A : Set (FreeSpace n)} :
    IsMeagre (Descriptive.freeShift g ⁻¹' A) ↔ IsMeagre A := by
  change (Descriptive.freeShift g ⁻¹' A)ᶜ ∈ residual _ ↔ Aᶜ ∈ residual _
  rw [← Set.preimage_compl, mem_residual_preimage_freeShift_iff]

/-- The Baire property is invariant under preimage by `Descriptive.freeShift g`. -/
theorem baireMeasurableSet_preimage_freeShift_iff {n : ℕ} {g : Fin n → ℤ}
    {A : Set (FreeSpace n)} :
    BaireMeasurableSet (Descriptive.freeShift g ⁻¹' A) ↔ BaireMeasurableSet A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage (Descriptive.continuous_freeShift g)
    (Descriptive.homeomorphFreeShift g).isOpenMap⟩
  have h' := h.preimage (Descriptive.continuous_freeShift (-g))
    (Descriptive.homeomorphFreeShift (-g)).isOpenMap
  have heq : Descriptive.freeShift (-g) ⁻¹' (Descriptive.freeShift g ⁻¹' A) = A := by ext x; simp
  rwa [heq] at h'

end FreePartBaire

/-! ### 2. Cohen Conditions `CohenCond n` -/

section CohenConditions

/-- A Cohen forcing condition for `Descriptive.addFreePart Bool (Fin n → ℤ)`: a finite domain
`dom` in $\mathbb{Z}^n$ together with a Boolean assignment `val` normalized to `false` off `dom`. -/
@[ext]
structure CohenCond (n : ℕ) where
  /-- Finite support domain of the condition in $\mathbb{Z}^n$. -/
  dom : Finset (Fin n → ℤ)
  /-- Boolean values prescribed by the condition, equal to `false` outside `dom`. -/
  val : (Fin n → ℤ) → Bool
  /-- Canonical normalization: `val` takes value `false` outside `dom`. -/
  val_eq_false : ∀ v, v ∉ dom → val v = false

namespace CohenCond

variable {n : ℕ}

lemma ext_iff_dom {p q : CohenCond n} :
    p = q ↔ p.dom = q.dom ∧ ∀ v ∈ p.dom, p.val v = q.val v := by
  refine ⟨fun h ↦ ⟨h ▸ rfl, fun _ _ ↦ h ▸ rfl⟩, fun ⟨hdom, hval⟩ ↦ ?_⟩
  ext1
  · exact hdom
  · ext v
    by_cases hv : v ∈ p.dom
    · exact hval v hv
    · rw [p.val_eq_false v hv, q.val_eq_false v (hdom ▸ hv)]

/-- Decidable equality on `CohenCond n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (CohenCond n) :=
  fun p q ↦ decidable_of_iff (p.dom = q.dom ∧ ∀ v ∈ p.dom, p.val v = q.val v) ext_iff_dom.symm

/-- The empty (trivial) Cohen condition with empty domain. -/
def empty : CohenCond n := ⟨∅, fun _ ↦ false, fun _ _ ↦ rfl⟩

lemma empty_def : (empty : CohenCond n) = ⟨∅, fun _ ↦ false, fun _ _ ↦ rfl⟩ := by rfl

@[simp, grind =] lemma empty_dom : (empty : CohenCond n).dom = ∅ := by rfl

@[simp, grind =] lemma empty_val (v : Fin n → ℤ) : (empty : CohenCond n).val v = false := by rfl

/-- `CohenCond n` is inhabited by `CohenCond.empty`. -/
instance instInhabited (n : ℕ) : Inhabited (CohenCond n) := ⟨empty⟩

/-- Constructs a `CohenCond n` with domain `U` by restricting `f` to `U` and setting values outside
`U` to `false`. -/
def ofFun (U : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Bool) : CohenCond n :=
  ⟨U, fun v ↦ if v ∈ U then f v else false, fun _ hv ↦ ite_eq_right hv⟩

lemma ofFun_def (U : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Bool) :
    ofFun U f = ⟨U, fun v ↦ if v ∈ U then f v else false, fun _ hv ↦ ite_eq_right hv⟩ := by rfl

@[simp, grind =] lemma ofFun_dom (U : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Bool) :
    (ofFun U f).dom = U := by rfl

lemma ofFun_val (U : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Bool) (v : Fin n → ℤ) :
    (ofFun U f).val v = if v ∈ U then f v else false := by rfl

lemma ofFun_val_of_mem {U : Finset (Fin n → ℤ)} (f : (Fin n → ℤ) → Bool) {v : Fin n → ℤ}
    (hv : v ∈ U) : (ofFun U f).val v = f v := by rw [ofFun_val, ite_eq_left hv]

lemma ofFun_val_of_notMem {U : Finset (Fin n → ℤ)} (f : (Fin n → ℤ) → Bool) {v : Fin n → ℤ}
    (hv : v ∉ U) : (ofFun U f).val v = false := by rw [ofFun_val, ite_eq_right hv]

/-- The clopen cylinder set in `Descriptive.addFreePart Bool (Fin n → ℤ)` determined by `p`. -/
def cyl (p : CohenCond n) : Set (FreeSpace n) := Descriptive.freeCylinder p.dom p.val

lemma cyl_def (p : CohenCond n) : p.cyl = Descriptive.freeCylinder p.dom p.val := by rfl

@[grind =] lemma mem_cyl_iff {p : CohenCond n} {x : FreeSpace n} :
    x ∈ p.cyl ↔ ∀ v ∈ p.dom, x.1 v = p.val v := by
  rw [cyl_def, Descriptive.mem_freeCylinder_iff]

@[simp, grind =] lemma cyl_ofFun (U : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Bool) :
    (ofFun U f).cyl = Descriptive.freeCylinder U f := by
  ext x
  simp only [mem_cyl_iff, ofFun_dom, Descriptive.mem_freeCylinder_iff]
  exact forall₂_congr fun v hv ↦ by rw [ofFun_val_of_mem f hv]

@[simp, grind =] lemma cyl_empty : (empty : CohenCond n).cyl = Set.univ := by
  ext x; simp [mem_cyl_iff]

/-- Every condition cylinder `p.cyl` is clopen. -/
theorem isClopen_cyl (p : CohenCond n) : IsClopen p.cyl :=
  Descriptive.isClopen_freeCylinder p.dom p.val

/-- Every condition cylinder `p.cyl` is open. -/
theorem isOpen_cyl (p : CohenCond n) : IsOpen p.cyl :=
  Descriptive.isOpen_freeCylinder p.dom p.val

/-- Every condition cylinder `p.cyl` is closed. -/
theorem isClosed_cyl (p : CohenCond n) : IsClosed p.cyl :=
  Descriptive.isClosed_freeCylinder p.dom p.val

/-- Every condition cylinder `p.cyl` is Borel measurable. -/
theorem measurableSet_cyl (p : CohenCond n) : MeasurableSet p.cyl := p.isOpen_cyl.measurableSet

/-- Every condition cylinder `p.cyl` has the Baire property. -/
theorem baireMeasurableSet_cyl (p : CohenCond n) : BaireMeasurableSet p.cyl :=
  p.isOpen_cyl.baireMeasurableSet

/-- Every condition cylinder `p.cyl` is nonempty. -/
theorem nonempty_cyl (p : CohenCond n) : p.cyl.Nonempty := nonempty_freeCylinder_bool p.dom p.val

/-- Every condition cylinder `p.cyl` is nonmeagre in `Descriptive.addFreePart Bool (Fin n → ℤ)`. -/
theorem not_isMeagre_cyl (p : CohenCond n) : ¬ IsMeagre p.cyl :=
  not_isMeagre_of_isOpen p.isOpen_cyl p.nonempty_cyl

/-- `q.Extends p` ($q \le_{\mathbb{P}} p$) means `p.dom ⊆ q.dom` and `q.val` agrees with `p.val`
on `p.dom`. -/
def Extends (q p : CohenCond n) : Prop :=
  p.dom ⊆ q.dom ∧ ∀ v ∈ p.dom, q.val v = p.val v

lemma extends_def (q p : CohenCond n) :
    q.Extends p = (p.dom ⊆ q.dom ∧ ∀ v ∈ p.dom, q.val v = p.val v) := by rfl

lemma extends_iff {q p : CohenCond n} :
    q.Extends p ↔ p.dom ⊆ q.dom ∧ ∀ v ∈ p.dom, q.val v = p.val v := by rfl

/-- Reflexivity of `CohenCond.Extends`. -/
@[refl] theorem Extends.refl (p : CohenCond n) : p.Extends p :=
  ⟨Finset.Subset.refl p.dom, fun _ _ ↦ rfl⟩

@[simp] lemma extends_refl (p : CohenCond n) : p.Extends p := Extends.refl p

/-- Transitivity of `CohenCond.Extends`. -/
theorem Extends.trans {r q p : CohenCond n} (hrq : r.Extends q) (hqp : q.Extends p) :
    r.Extends p :=
  ⟨hqp.1.trans hrq.1, fun v hv ↦ (hrq.2 v (hqp.1 hv)).trans (hqp.2 v hv)⟩

/-- Antisymmetry of `CohenCond.Extends`. -/
theorem Extends.antisymm {q p : CohenCond n} (hqp : q.Extends p) (hpq : p.Extends q) : q = p :=
  ext_iff_dom.mpr ⟨Finset.Subset.antisymm hpq.1 hqp.1, fun v hv ↦ hqp.2 v (hpq.1 hv)⟩

/-- Every condition extends `CohenCond.empty`. -/
@[simp] theorem Extends.empty (p : CohenCond n) : p.Extends CohenCond.empty :=
  ⟨Finset.empty_subset p.dom, fun _ hv ↦ (Finset.notMem_empty _ hv).elim⟩

/-- Stronger conditions determine smaller cylinder sets. -/
theorem Extends.cyl_subset {q p : CohenCond n} (h : q.Extends p) : q.cyl ⊆ p.cyl := fun _ hxq ↦
  mem_cyl_iff.mpr fun v hvp ↦ (mem_cyl_iff.mp hxq v (h.1 hvp)).trans (h.2 v hvp)

/-- On `Descriptive.addFreePart Bool (Fin n → ℤ)`, `q` extends `p` iff `q.cyl ⊆ p.cyl`. -/
theorem extends_iff_cyl_subset {q p : CohenCond n} : q.Extends p ↔ q.cyl ⊆ p.cyl := by
  refine ⟨Extends.cyl_subset, fun hsub ↦ ?_⟩
  have hdom : p.dom ⊆ q.dom := fun v hvp ↦ by
    by_contra hvq
    let f : (Fin n → ℤ) → Bool := fun w ↦ if w ∈ q.dom then q.val w else !(p.val v)
    obtain ⟨x, hx⟩ := exists_mem_addFreePart_agree_on (insert v q.dom) f
    have hxq : x ∈ q.cyl := mem_cyl_iff.mpr fun w hw ↦
      (hx w (Finset.mem_insert_of_mem hw)).trans (ite_eq_left hw)
    have hxp : x.1 v = p.val v := mem_cyl_iff.mp (hsub hxq) v hvp
    have hxv : x.1 v = !(p.val v) :=
      (hx v (Finset.mem_insert_self v q.dom)).trans (ite_eq_right hvq)
    exact (Bool.eq_not_self (p.val v)).mp (hxp.symm.trans hxv)
  refine ⟨hdom, fun v hvp ↦ ?_⟩
  obtain ⟨x, hxq⟩ := q.nonempty_cyl
  exact (mem_cyl_iff.mp hxq v (hdom hvp)).symm.trans (mem_cyl_iff.mp (hsub hxq) v hvp)

lemma extends_ofFun_of_mem_cyl {p : CohenCond n} {U : Finset (Fin n → ℤ)} (hU : p.dom ⊆ U)
    {x : FreeSpace n} (hx : x ∈ p.cyl) : (ofFun U x.1).Extends p :=
  ⟨hU, fun v hv ↦ (ofFun_val_of_mem x.1 (hU hv)).trans (mem_cyl_iff.mp hx v hv)⟩

/-- Extends `p` to a larger finite domain `U ⊇ p.dom` by setting `U \ p.dom` to `false`. -/
def extendDom (p : CohenCond n) (U : Finset (Fin n → ℤ)) (hU : p.dom ⊆ U) : CohenCond n :=
  ⟨U, p.val, fun v hv ↦ p.val_eq_false v (fun hp ↦ hv (hU hp))⟩

@[simp, grind =] lemma extendDom_dom (p : CohenCond n) (U : Finset (Fin n → ℤ))
    (hU : p.dom ⊆ U) : (p.extendDom U hU).dom = U := by rfl

@[simp, grind =] lemma extendDom_val (p : CohenCond n) (U : Finset (Fin n → ℤ)) (hU : p.dom ⊆ U)
    (v : Fin n → ℤ) : (p.extendDom U hU).val v = p.val v := by rfl

/-- `p.extendDom U hU` extends `p`. -/
theorem extends_extendDom (p : CohenCond n) (U : Finset (Fin n → ℤ)) (hU : p.dom ⊆ U) :
    (p.extendDom U hU).Extends p := ⟨hU, fun _ _ ↦ rfl⟩

/-- Every condition `p` extends to a centered $\ell^\infty$ cube $[-s, s]^n \cap \mathbb{Z}^n$ of
positive radius $s \ge B$ divisible by $D > 0$. -/
theorem exists_cube_extension_ge_and_dvd (p : CohenCond n) (B : ℕ) {D : ℕ} (hD : 0 < D) :
    ∃ s : ℕ, B ≤ s ∧ 0 < s ∧ D ∣ s ∧ ∃ q : CohenCond n,
      q.Extends p ∧ q.dom = (Combinatorics.Grid.GenIntRect.ofLInfBall 0 s).toFinset := by
  let m : ℕ := max B (p.dom.sup Combinatorics.Grid.intLInfNorm) + 1
  let s : ℕ := D * m
  have hle_ms : m ≤ s := (one_mul m).symm.le.trans (Nat.mul_le_mul_right m hD)
  have hBs : B ≤ s := ((le_max_left B _).trans (Nat.le_succ _)).trans hle_ms
  have hsub : p.dom ⊆ (Combinatorics.Grid.GenIntRect.ofLInfBall 0 s).toFinset := fun v hv ↦ by
    rw [Combinatorics.Grid.GenIntRect.toFinset_ofLInfBall, Combinatorics.Grid.mem_intLInfBall,
      Combinatorics.Grid.intLInfDist_zero_left]
    exact (((Finset.le_sup (f := Combinatorics.Grid.intLInfNorm) hv).trans
      (le_max_right B _)).trans (Nat.le_succ _)).trans hle_ms
  exact ⟨s, hBs, Nat.mul_pos hD (Nat.succ_pos _), dvd_mul_right D m,
    p.extendDom _ hsub, p.extends_extendDom _ hsub, rfl⟩

/-- Every condition `p` extends to a centered $\ell^\infty$ cube $[-s, s]^n \cap \mathbb{Z}^n$ of
positive radius $s$ divisible by $D > 0$. -/
theorem exists_cube_extension_dvd (p : CohenCond n) {D : ℕ} (hD : 0 < D) :
    ∃ s : ℕ, 0 < s ∧ D ∣ s ∧ ∃ q : CohenCond n,
      q.Extends p ∧ q.dom = (Combinatorics.Grid.GenIntRect.ofLInfBall 0 s).toFinset :=
  let ⟨s, _, hs_pos, hdvd, q, hqp, hdom⟩ := p.exists_cube_extension_ge_and_dvd 0 hD
  ⟨s, hs_pos, hdvd, q, hqp, hdom⟩

/-- Every condition `p` extends to a centered $\ell^\infty$ cube $[-s, s]^n \cap \mathbb{Z}^n$ of
some positive radius $s > 0$. -/
theorem exists_cube_extension (p : CohenCond n) :
    ∃ s : ℕ, 0 < s ∧ ∃ q : CohenCond n,
      q.Extends p ∧ q.dom = (Combinatorics.Grid.GenIntRect.ofLInfBall 0 s).toFinset :=
  let ⟨s, hs_pos, _, q, hqp, hdom⟩ := p.exists_cube_extension_dvd Nat.one_pos
  ⟨s, hs_pos, q, hqp, hdom⟩

/-- Translates a Cohen condition `p` by `g : Fin n → ℤ`: its domain is `p.dom.image (· + g)` and
its valuation at `w` is `p.val (w - g)`. -/
def translate (p : CohenCond n) (g : Fin n → ℤ) : CohenCond n :=
  ⟨p.dom.image (· + g), fun w ↦ if w ∈ p.dom.image (· + g) then p.val (w - g) else false,
    fun _ hw ↦ ite_eq_right hw⟩

lemma translate_def (p : CohenCond n) (g : Fin n → ℤ) :
    p.translate g = ⟨p.dom.image (· + g),
      fun w ↦ if w ∈ p.dom.image (· + g) then p.val (w - g) else false,
      fun _ hw ↦ ite_eq_right hw⟩ := by rfl

@[simp, grind =] lemma translate_dom (p : CohenCond n) (g : Fin n → ℤ) :
    (p.translate g).dom = p.dom.image (· + g) := by rfl

lemma mem_translate_dom_iff {p : CohenCond n} {g w : Fin n → ℤ} :
    w ∈ (p.translate g).dom ↔ w - g ∈ p.dom := by
  rw [translate_dom, Finset.mem_image]
  exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ (add_sub_cancel_right v g).symm ▸ hv,
    fun h ↦ ⟨w - g, h, sub_add_cancel w g⟩⟩

@[simp, grind =] lemma translate_val (p : CohenCond n) (g w : Fin n → ℤ) :
    (p.translate g).val w = p.val (w - g) := by
  change (if w ∈ p.dom.image (· + g) then p.val (w - g) else false) = p.val (w - g)
  by_cases hw : w ∈ p.dom.image (· + g)
  · exact ite_eq_left hw
  · rw [ite_eq_right hw]
    exact (p.val_eq_false (w - g) fun hmem ↦
      hw (Finset.mem_image.mpr ⟨w - g, hmem, sub_add_cancel w g⟩)).symm

/-- Pointwise membership characterization for `(p.translate g).cyl` via `Descriptive.freeShift`. -/
@[grind =] theorem mem_cyl_translate_iff {p : CohenCond n} {g : Fin n → ℤ} {x : FreeSpace n} :
    x ∈ (p.translate g).cyl ↔ Descriptive.freeShift g x ∈ p.cyl := by
  simp only [mem_cyl_iff, translate_dom, Finset.forall_mem_image, translate_val,
    add_sub_cancel_right, Descriptive.val_freeShift, SymbolicDynamics.FullShift.shift_apply]
  exact forall₂_congr fun v _ ↦ by rw [add_comm]

/-- The cylinder of `p.translate g` is `Descriptive.freeShift g ⁻¹' p.cyl`. -/
@[simp, grind =] theorem cyl_translate (p : CohenCond n) (g : Fin n → ℤ) :
    (p.translate g).cyl = Descriptive.freeShift g ⁻¹' p.cyl := by ext x; exact mem_cyl_translate_iff

/-- Translating by `0` acts as the identity on `CohenCond n`. -/
@[simp, grind =] theorem translate_zero (p : CohenCond n) : p.translate 0 = p := by
  ext1 <;> [simp; (ext w; simp)]

/-- Iterated translation adds translation vectors. -/
theorem translate_add (p : CohenCond n) (g₁ g₂ : Fin n → ℤ) :
    p.translate (g₁ + g₂) = (p.translate g₁).translate g₂ := by
  ext1
  · ext w; simp only [mem_translate_dom_iff, sub_sub]; rw [add_comm g₁ g₂]
  · ext w; simp only [translate_val, sub_sub]; rw [add_comm g₁ g₂]

@[simp, grind =] lemma translate_translate (p : CohenCond n) (g₁ g₂ : Fin n → ℤ) :
    (p.translate g₁).translate g₂ = p.translate (g₁ + g₂) := (p.translate_add g₁ g₂).symm

@[simp, grind =] lemma translate_empty (g : Fin n → ℤ) :
    (empty : CohenCond n).translate g = empty := by ext1 <;> [simp; (ext w; simp)]

/-- `CohenCond.translate` preserves `CohenCond.Extends`. -/
theorem Extends.translate {q p : CohenCond n} (h : q.Extends p) (g : Fin n → ℤ) :
    (q.translate g).Extends (p.translate g) := by
  rw [extends_iff] at h ⊢
  refine ⟨by simpa only [translate_dom] using Finset.image_subset_image h.1, fun w hw ↦ ?_⟩
  rw [translate_val, translate_val]; exact h.2 (w - g) (mem_translate_dom_iff.mp hw)

@[simp, grind =] lemma extends_translate_iff {q p : CohenCond n} {g : Fin n → ℤ} :
    (q.translate g).Extends (p.translate g) ↔ q.Extends p :=
  ⟨fun h ↦ by simpa using h.translate (-g), fun h ↦ h.translate g⟩

/-- Translating a condition with domain $[-s, s]^n \cap \mathbb{Z}^n$ shifts its domain to the
$\ell^\infty$ ball centered at `c`. -/
theorem translate_dom_eq_ofLInfBall {p : CohenCond n} {s : ℕ}
    (hp : p.dom = (Combinatorics.Grid.GenIntRect.ofLInfBall 0 s).toFinset) (c : Fin n → ℤ) :
    (p.translate c).dom = (Combinatorics.Grid.GenIntRect.ofLInfBall c s).toFinset := by
  ext w
  rw [mem_translate_dom_iff, hp, Combinatorics.Grid.GenIntRect.toFinset_ofLInfBall,
    Combinatorics.Grid.GenIntRect.toFinset_ofLInfBall, Combinatorics.Grid.mem_intLInfBall,
    Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_zero_left,
    Combinatorics.Grid.intLInfDist_def, ← Combinatorics.Grid.intLInfNorm_neg, neg_sub]

/-- Two translated conditions bounded by $\ell^\infty$ radii $r_1, r_2$ around centers $c_1, c_2$
with $\|c_1 - c_2\|_\infty > r_1 + r_2$ have disjoint domains. -/
theorem disjoint_translate_of_lt_intLInfDist {p q : CohenCond n} {r₁ r₂ : ℕ} {c₁ c₂ : Fin n → ℤ}
    (hp : p.dom ⊆ (Combinatorics.Grid.GenIntRect.ofLInfBall 0 r₁).toFinset)
    (hq : q.dom ⊆ (Combinatorics.Grid.GenIntRect.ofLInfBall 0 r₂).toFinset)
    (hdist : r₁ + r₂ < Combinatorics.Grid.intLInfDist c₁ c₂) :
    Disjoint (p.translate c₁).dom (q.translate c₂).dom := by
  rw [Finset.disjoint_left]; intro w hw₁ hw₂
  have h1 := hp (mem_translate_dom_iff.mp hw₁)
  have h2 := hq (mem_translate_dom_iff.mp hw₂)
  rw [Combinatorics.Grid.GenIntRect.toFinset_ofLInfBall, Combinatorics.Grid.mem_intLInfBall,
    Combinatorics.Grid.intLInfDist_zero_left] at h1 h2
  have hd₁ : Combinatorics.Grid.intLInfDist c₁ w ≤ r₁ := by
    rwa [Combinatorics.Grid.intLInfDist_def, ← Combinatorics.Grid.intLInfNorm_neg, neg_sub]
  have hd₂ : Combinatorics.Grid.intLInfDist w c₂ ≤ r₂ := by
    rwa [Combinatorics.Grid.intLInfDist_def]
  have htri := Combinatorics.Grid.intLInfDist_triangle c₁ w c₂
  omega

/-- Amalgamates two Cohen conditions with disjoint domains into their smallest common extension. -/
def union (p q : CohenCond n) (h : Disjoint p.dom q.dom) : CohenCond n where
  dom := p.dom.disjUnion q.dom h
  val := fun v ↦ p.val v || q.val v
  val_eq_false := fun v hv ↦ by
    rw [Finset.mem_disjUnion, not_or] at hv
    rw [p.val_eq_false v hv.1, q.val_eq_false v hv.2]; rfl

lemma union_def (p q : CohenCond n) (h : Disjoint p.dom q.dom) :
    p.union q h = ⟨p.dom.disjUnion q.dom h, fun v ↦ p.val v || q.val v, fun v hv ↦ by
      rw [Finset.mem_disjUnion, not_or] at hv
      rw [p.val_eq_false v hv.1, q.val_eq_false v hv.2]; rfl⟩ := by rfl

@[simp, grind =] lemma union_dom (p q : CohenCond n) (h : Disjoint p.dom q.dom) :
    (p.union q h).dom = p.dom ∪ q.dom := Finset.disjUnion_eq_union p.dom q.dom h

lemma union_val_left {p q : CohenCond n} (h : Disjoint p.dom q.dom) {v : Fin n → ℤ}
    (hv : v ∈ p.dom) : (p.union q h).val v = p.val v := by
  change (p.val v || q.val v) = p.val v
  rw [q.val_eq_false v (Finset.disjoint_left.mp h hv), Bool.or_false]

lemma union_val_right {p q : CohenCond n} (h : Disjoint p.dom q.dom) {v : Fin n → ℤ}
    (hv : v ∈ q.dom) : (p.union q h).val v = q.val v := by
  change (p.val v || q.val v) = q.val v
  rw [p.val_eq_false v (Finset.disjoint_right.mp h hv), Bool.false_or]

/-- Commutativity of `CohenCond.union`. -/
theorem union_comm (p q : CohenCond n) (h : Disjoint p.dom q.dom) :
    p.union q h = q.union p h.symm := by
  ext1 <;> [simp [Finset.union_comm]; (ext v; exact Bool.or_comm (p.val v) (q.val v))]

/-- `p.union q h` extends the left factor `p`. -/
theorem extends_left (p q : CohenCond n) (h : Disjoint p.dom q.dom) : (p.union q h).Extends p :=
  ⟨by simp, fun _ hv ↦ union_val_left h hv⟩

/-- `p.union q h` extends the right factor `q`. -/
theorem extends_right (p q : CohenCond n) (h : Disjoint p.dom q.dom) : (p.union q h).Extends q :=
  ⟨by simp, fun _ hv ↦ union_val_right h hv⟩

/-- The cylinder of `p.union q h` is the intersection `p.cyl ∩ q.cyl`. -/
@[simp, grind =] theorem cyl_union (p q : CohenCond n) (h : Disjoint p.dom q.dom) :
    (p.union q h).cyl = p.cyl ∩ q.cyl := by
  refine Set.Subset.antisymm
    (Set.subset_inter (extends_left p q h).cyl_subset (extends_right p q h).cyl_subset) ?_
  rintro x ⟨hxp, hxq⟩; rw [mem_cyl_iff] at hxp hxq ⊢; intro v hv
  rcases Finset.mem_union.mp (union_dom p q h ▸ hv) with hvp | hvq
  · rw [union_val_left h hvp]; exact hxp v hvp
  · rw [union_val_right h hvq]; exact hxq v hvq

/-- Amalgamates a finite pairwise-disjoint family of Cohen conditions into a single condition. -/
def biUnion {ι : Type*} (s : Finset ι) (f : ι → CohenCond n)
    (h : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).dom (f j).dom) : CohenCond n where
  dom := s.disjiUnion (fun i ↦ (f i).dom)
    (show (s : Set ι).PairwiseDisjoint fun i ↦ (f i).dom from h)
  val := fun v ↦ s.sup fun i ↦ (f i).val v
  val_eq_false := fun v hv ↦ by
    rw [Finset.mem_disjiUnion] at hv; push Not at hv
    exact eq_bot_iff.mpr <| Finset.sup_le fun i hi ↦ by rw [(f i).val_eq_false v (hv i hi)]; rfl

lemma mem_biUnion_dom {ι : Type*} {s : Finset ι} {f : ι → CohenCond n}
    {h : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).dom (f j).dom} {v : Fin n → ℤ} :
    v ∈ (biUnion s f h).dom ↔ ∃ i ∈ s, v ∈ (f i).dom := by
  change v ∈ s.disjiUnion (fun i ↦ (f i).dom)
    (show (s : Set ι).PairwiseDisjoint fun i ↦ (f i).dom from h) ↔ _
  exact Finset.mem_disjiUnion

@[simp, grind =] lemma biUnion_dom {ι : Type*} (s : Finset ι) (f : ι → CohenCond n)
    (h : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).dom (f j).dom) :
    (biUnion s f h).dom = s.biUnion fun i ↦ (f i).dom :=
  Finset.disjiUnion_eq_biUnion s (fun i ↦ (f i).dom)
    (show (s : Set ι).PairwiseDisjoint fun i ↦ (f i).dom from h)

lemma biUnion_val_of_mem {ι : Type*} {s : Finset ι} {f : ι → CohenCond n} {i : ι}
    {v : Fin n → ℤ} (h : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).dom (f j).dom)
    (hi : i ∈ s) (hv : v ∈ (f i).dom) : (biUnion s f h).val v = (f i).val v := by
  change (s.sup fun j ↦ (f j).val v) = (f i).val v
  refine le_antisymm (Finset.sup_le fun j hjs ↦ ?_) (Finset.le_sup (f := fun j ↦ (f j).val v) hi)
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · rw [(f j).val_eq_false v (Finset.disjoint_left.mp (h hi hjs (Ne.symm hji)) hv)]
    exact Bool.false_le _

/-- `CohenCond.biUnion s f h` extends `f i` for every `i ∈ s`. -/
theorem extends_biUnion {ι : Type*} {s : Finset ι} {f : ι → CohenCond n} {i : ι}
    (h : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).dom (f j).dom) (hi : i ∈ s) :
    (biUnion s f h).Extends (f i) :=
  ⟨fun _ hv ↦ mem_biUnion_dom.mpr ⟨i, hi, hv⟩, fun _ hv ↦ biUnion_val_of_mem h hi hv⟩

/-- The cylinder of `CohenCond.biUnion s f h` is the finite intersection `⋂ i ∈ s, (f i).cyl`. -/
@[simp, grind =] theorem cyl_biUnion {ι : Type*} (s : Finset ι) (f : ι → CohenCond n)
    (h : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i).dom (f j).dom) :
    (biUnion s f h).cyl = ⋂ i ∈ s, (f i).cyl := by
  refine Set.Subset.antisymm (Set.subset_iInter₂ fun i hi ↦ (extends_biUnion h hi).cyl_subset) ?_
  intro x hx; rw [mem_cyl_iff]; intro v hv
  rcases mem_biUnion_dom.mp hv with ⟨i, hi, hvi⟩
  rw [biUnion_val_of_mem h hi hvi]
  exact mem_cyl_iff.mp (Set.mem_iInter₂.mp hx i hi) v hvi

/-- For any infinite set $S \subseteq \mathbb{Z}^n$ and conditions `p, r`, there is $g \in S$ with
`(p.translate g).dom` disjoint from `r.dom`. -/
theorem exists_disjoint_translate_of_infinite {S : Set (Fin n → ℤ)} (hS : S.Infinite)
    (p r : CohenCond n) : ∃ g ∈ S, Disjoint r.dom (p.translate g).dom := by
  let bad : Finset (Fin n → ℤ) := (r.dom ×ˢ p.dom).image fun wv ↦ wv.1 - wv.2
  obtain ⟨g, hgS, hgbad⟩ := (hS.sdiff bad.finite_toSet).nonempty
  refine ⟨g, hgS, Finset.disjoint_left.mpr fun w hwr hwp ↦ hgbad ?_⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(w, w - g), Finset.mem_product.mpr ⟨hwr, mem_translate_dom_iff.mp hwp⟩, sub_sub_cancel w g⟩

/-- Given finitely many conditions `p : ι → CohenCond n`, infinite sets `S i ⊆ ℤ^n`, and `r`, there
exist `g i ∈ S i` (`i ∈ s`) whose translated domains are pairwise disjoint and disjoint from `r`. -/
theorem exists_disjoint_translates_of_infinite {ι : Type*} (s : Finset ι) (p : ι → CohenCond n)
    {S : ι → Set (Fin n → ℤ)} (hS : ∀ i ∈ s, (S i).Infinite) (r : CohenCond n) :
    ∃ g : ι → (Fin n → ℤ), (∀ i ∈ s, g i ∈ S i) ∧
      (∀ i ∈ s, Disjoint r.dom ((p i).translate (g i)).dom) ∧
      (s : Set ι).Pairwise fun i j ↦
        Disjoint ((p i).translate (g i)).dom ((p j).translate (g j)).dom := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g₀, hg₀S, hg₀r, hg₀pair⟩ := ih (fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))
    let D : Finset (Fin n → ℤ) := r.dom ∪ s.biUnion fun i ↦ ((p i).translate (g₀ i)).dom
    obtain ⟨ga, hgaS, hdisjD⟩ := exists_disjoint_translate_of_infinite
      (hS a (Finset.mem_insert_self a s)) (p a) (ofFun D fun _ ↦ false)
    rw [ofFun_dom] at hdisjD
    refine ⟨Function.update g₀ a ga, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · by_cases hia : i = a
      · subst hia; simpa using hgaS
      · simpa [Function.update_of_ne hia] using hg₀S i (Finset.mem_of_mem_insert_of_ne hi hia)
    · by_cases hia : i = a
      · subst hia; simpa using hdisjD.mono_left Finset.subset_union_left
      · simpa [Function.update_of_ne hia] using hg₀r i (Finset.mem_of_mem_insert_of_ne hi hia)
    · by_cases hia : i = a
      · subst hia
        have hjs : j ∈ s := Finset.mem_of_mem_insert_of_ne hj hij.symm
        simp only [Function.update_self, Function.update_of_ne hij.symm]
        exact (hdisjD.mono_left ((Finset.subset_biUnion_of_mem
          (fun k ↦ ((p k).translate (g₀ k)).dom) hjs).trans Finset.subset_union_right)).symm
      · have his : i ∈ s := Finset.mem_of_mem_insert_of_ne hi hia
        by_cases hja : j = a
        · subst hja
          simp only [Function.update_self, Function.update_of_ne hia]
          exact hdisjD.mono_left ((Finset.subset_biUnion_of_mem
            (fun k ↦ ((p k).translate (g₀ k)).dom) his).trans Finset.subset_union_right)
        · simpa [Function.update_of_ne hia, Function.update_of_ne hja] using
            hg₀pair his (Finset.mem_of_mem_insert_of_ne hj hja) hij

end CohenCond

/-- `CohenCond n` is countable, via the injective map sending `p` to its domain and true-support. -/
instance instCountableCohenCond (n : ℕ) : Countable (CohenCond n) := by
  refine Function.Injective.countable
    (f := fun p : CohenCond n ↦ (p.dom, p.dom.filter fun v ↦ p.val v = true)) fun p q h ↦ ?_
  have hdom : p.dom = q.dom := congr_arg Prod.fst h
  have hfil := Finset.ext_iff.mp (congr_arg Prod.snd h)
  refine CohenCond.ext_iff_dom.mpr ⟨hdom, fun v hv ↦ Bool.eq_iff_iff.mpr ?_⟩
  simpa [Finset.mem_filter, hv, show v ∈ q.dom from hdom ▸ hv] using hfil v

/-- Every open neighborhood of $x \in F(2^{\mathbb{Z}^n})$ contains a Cohen condition cylinder. -/
theorem exists_cohenCond_cyl_subset_of_isOpen {n : ℕ} {U : Set (FreeSpace n)} (hU : IsOpen U)
    {x : FreeSpace n} (hx : x ∈ U) :
    ∃ p : CohenCond n, x ∈ p.cyl ∧ p.cyl ⊆ U := by
  obtain ⟨F, hF⟩ := Descriptive.exists_freeCylinder_subset_of_isOpen hU hx
  exact ⟨CohenCond.ofFun F x.1, by rw [CohenCond.cyl_ofFun]; exact
    Descriptive.self_mem_freeCylinder F x, by rwa [CohenCond.cyl_ofFun]⟩

/-- A subset of `Descriptive.addFreePart Bool (Fin n → ℤ)` is open iff it is a union of cylinders
`p.cyl`. -/
theorem isOpen_iff_exists_cohenCond {n : ℕ} {U : Set (FreeSpace n)} :
    IsOpen U ↔ ∃ S : Set (CohenCond n), U = ⋃ p ∈ S, p.cyl := by
  refine ⟨fun hU ↦ ⟨{p : CohenCond n | p.cyl ⊆ U}, ?_⟩, fun ⟨S, hS⟩ ↦ ?_⟩
  · refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun p hp ↦ hp)
    obtain ⟨p, hxp, hpU⟩ := exists_cohenCond_cyl_subset_of_isOpen hU hx
    exact Set.mem_biUnion hpU hxp
  · rw [hS]; exact isOpen_biUnion fun p _ ↦ p.isOpen_cyl

end CohenConditions

/-! ### 3. Baire-Category Forcing Relation `Forces` -/

section Forcing

/-- Baire-category Cohen forcing on `Descriptive.addFreePart Bool (Fin n → ℤ)`: `Forces p A`
($p \Vdash \dot{x}_G \in A$) holds if $x \in A$ for comeagre-many $x$ in `p.cyl`. -/
def Forces {n : ℕ} (p : CohenCond n) (A : Set (FreeSpace n)) : Prop := ∀ᵇ x, x ∈ p.cyl → x ∈ A

section ForcesBasic

variable {n : ℕ}

lemma forces_def (p : CohenCond n) (A : Set (FreeSpace n)) :
    Forces p A = (∀ᵇ x, x ∈ p.cyl → x ∈ A) := by rfl

/-- `Forces p A` holds if and only if `p.cyl \ A` is meagre. -/
theorem forces_iff_isMeagre_diff {p : CohenCond n} {A : Set (FreeSpace n)} :
    Forces p A ↔ IsMeagre (p.cyl \ A) := by
  change {x | x ∈ p.cyl → x ∈ A} ∈ residual _ ↔ (p.cyl \ A)ᶜ ∈ residual _
  have heq : {x | x ∈ p.cyl → x ∈ A} = (p.cyl \ A)ᶜ := by ext x; simp [imp_iff_not_or]
  rw [heq]

/-- The empty condition forces `A` if and only if `A` is comeagre (`A ∈ residual _`). -/
@[simp, grind =] theorem forces_empty_iff_mem_residual {A : Set (FreeSpace n)} :
    Forces (CohenCond.empty (n := n)) A ↔ A ∈ residual (FreeSpace n) := by
  rw [forces_def, CohenCond.cyl_empty]; simp

/-- Monotonicity of `Forces` in the condition: stronger conditions force more sets. -/
theorem Forces.mono_cond {q p : CohenCond n} {A : Set (FreeSpace n)} (hqp : q.Extends p)
    (hp : Forces p A) : Forces q A :=
  hp.mono fun _ hx hxq ↦ hx (hqp.cyl_subset hxq)

/-- Monotonicity of `Forces` in the target set. -/
theorem Forces.mono_set {p : CohenCond n} {A B : Set (FreeSpace n)} (hp : Forces p A)
    (hAB : A ⊆ B) : Forces p B :=
  hp.mono fun _ hx hxp ↦ hAB (hx hxp)

/-- Residual-eventual implication transfer for `Forces`. -/
theorem Forces.mono_eventually {p : CohenCond n} {A B : Set (FreeSpace n)} (hp : Forces p A)
    (hAB : ∀ᵇ x, x ∈ p.cyl → x ∈ A → x ∈ B) : Forces p B :=
  (hp.and hAB).mono fun _ ⟨h1, h2⟩ hxp ↦ h2 hxp (h1 hxp)

/-- `Forces` respects residual set equivalence `=ᵇ`. -/
theorem forces_congr_residualEq {p : CohenCond n} {A B : Set (FreeSpace n)} (h : A =ᵇ B) :
    Forces p A ↔ Forces p B := by
  have hev := Filter.eventuallyEqSet_iff.mp h
  exact ⟨fun hp ↦ hp.mono_eventually (hev.mono fun _ hiff _ hxA ↦ hiff.mp hxA),
    fun hp ↦ hp.mono_eventually (hev.mono fun _ hiff _ hxB ↦ hiff.mpr hxB)⟩

/-- If `p.cyl ⊆ A`, then `p` forces `A`. -/
theorem forces_of_cyl_subset {p : CohenCond n} {A : Set (FreeSpace n)} (h : p.cyl ⊆ A) :
    Forces p A := Filter.Eventually.of_forall h

/-- Every condition forces its own cylinder. -/
theorem forces_cyl (p : CohenCond n) : Forces p p.cyl := forces_of_cyl_subset Set.Subset.rfl

/-- Every condition forces `Set.univ`. -/
@[simp] theorem forces_univ (p : CohenCond n) : Forces p (Set.univ : Set (FreeSpace n)) :=
  forces_of_cyl_subset (Set.subset_univ _)

/-- No condition forces the empty set. -/
@[simp] theorem not_forces_empty (p : CohenCond n) : ¬ Forces p (∅ : Set (FreeSpace n)) := by
  rw [forces_iff_isMeagre_diff, Set.sdiff_empty]; exact p.not_isMeagre_cyl

/-- Conjunction rule for `Forces`. -/
theorem Forces.inter {p : CohenCond n} {A B : Set (FreeSpace n)} (hA : Forces p A)
    (hB : Forces p B) : Forces p (A ∩ B) :=
  (hA.and hB).mono fun _ ⟨ha, hb⟩ hxp ↦ ⟨ha hxp, hb hxp⟩

/-- `p` forces `A ∩ B` if and only if `p` forces both `A` and `B`. -/
@[simp, grind =] theorem forces_inter {p : CohenCond n} {A B : Set (FreeSpace n)} :
    Forces p (A ∩ B) ↔ Forces p A ∧ Forces p B :=
  ⟨fun h ↦ ⟨h.mono_set Set.inter_subset_left, h.mono_set Set.inter_subset_right⟩,
    fun ⟨hA, hB⟩ ↦ hA.inter hB⟩

/-- Countable intersection rule for `Forces`. -/
theorem forces_iInter {ι : Sort*} [Countable ι] {p : CohenCond n}
    {A : ι → Set (FreeSpace n)} : Forces p (⋂ i, A i) ↔ ∀ i, Forces p (A i) := by
  refine ⟨fun h i ↦ h.mono_set (Set.iInter_subset A i), fun h ↦ ?_⟩
  rw [forces_iff_isMeagre_diff]
  refine (isMeagre_iUnion fun i ↦ forces_iff_isMeagre_diff.mp (h i)).mono fun x ⟨hxp, hxA⟩ ↦ ?_
  rw [Set.mem_iInter, not_forall] at hxA
  rcases hxA with ⟨i, hxi⟩; exact Set.mem_iUnion.mpr ⟨i, hxp, hxi⟩

/-- Countable bounded intersection rule for `Forces`. -/
theorem forces_biInter {ι : Type*} {S : Set ι} (hS : S.Countable) {p : CohenCond n}
    {A : ι → Set (FreeSpace n)} : Forces p (⋂ i ∈ S, A i) ↔ ∀ i ∈ S, Forces p (A i) := by
  have : Countable S := hS.to_subtype
  rw [Set.biInter_eq_iInter, forces_iInter, Subtype.forall]

/-- Finite bounded intersection rule for `Forces` over a `Finset`. -/
theorem forces_finset_biInter {ι : Type*} (s : Finset ι) {p : CohenCond n}
    {A : ι → Set (FreeSpace n)} : Forces p (⋂ i ∈ s, A i) ↔ ∀ i ∈ s, Forces p (A i) :=
  forces_biInter s.finite_toSet.countable

/-- Shift covariance of `Forces`: `p.translate g` forces `freeShift g ⁻¹' A` iff `p` forces `A`. -/
@[simp, grind =] theorem forces_translate {p : CohenCond n} {g : Fin n → ℤ}
    {A : Set (FreeSpace n)} :
    Forces (p.translate g) (Descriptive.freeShift g ⁻¹' A) ↔ Forces p A := by
  rw [forces_iff_isMeagre_diff, forces_iff_isMeagre_diff, CohenCond.cyl_translate,
    ← Set.preimage_sdiff, isMeagre_preimage_freeShift_iff]

/-- Forward shift covariance: `Forces p A` implies `Forces (p.translate g) (freeShift g ⁻¹' A)`. -/
theorem Forces.translate {p : CohenCond n} {A : Set (FreeSpace n)} (hp : Forces p A)
    (g : Fin n → ℤ) : Forces (p.translate g) (Descriptive.freeShift g ⁻¹' A) :=
  forces_translate.mpr hp

/-- If `p` forces `freeShift v x ∈ B`, then `p.translate g` forces `freeShift (v + g) x ∈ B`. -/
theorem Forces.translate_freeShift {p : CohenCond n} {v : Fin n → ℤ} {B : Set (FreeSpace n)}
    (hp : Forces p {x | Descriptive.freeShift v x ∈ B}) (g : Fin n → ℤ) :
    Forces (p.translate g) {x | Descriptive.freeShift (v + g) x ∈ B} := by
  refine (hp.translate g).mono_set fun x hx ↦ ?_
  change Descriptive.freeShift (v + g) x ∈ B; rwa [Descriptive.freeShift_add]

/-- Consistency of `Forces`: if `p` forces `A`, then `p` cannot force `Aᶜ`. -/
theorem Forces.not_forces_compl {p : CohenCond n} {A : Set (FreeSpace n)} (hp : Forces p A) :
    ¬ Forces p Aᶜ := fun hpc ↦ by
  have h := hp.inter hpc; rw [Set.inter_compl_self] at h; exact not_forces_empty p h

/-- Realization of forced and residual properties: if `Forces p A` and `R` is comeagre, there
exists `x ∈ p.cyl ∩ A ∩ R`. -/
theorem exists_mem_of_forces_and_mem_residual {p : CohenCond n} {A R : Set (FreeSpace n)}
    (hp : Forces p A) (hR : R ∈ residual (FreeSpace n)) : (p.cyl ∩ A ∩ R).Nonempty := by
  obtain ⟨x, hxp, hxA, hxR⟩ := (dense_of_mem_residual (Filter.inter_mem hp hR)).inter_open_nonempty
    p.cyl p.isOpen_cyl p.nonempty_cyl
  exact ⟨x, ⟨hxp, hxA hxp⟩, hxR⟩

/-- If `Forces p A`, then `p.cyl ∩ A` is nonempty. -/
theorem exists_mem_of_forces {p : CohenCond n} {A : Set (FreeSpace n)} (hp : Forces p A) :
    (p.cyl ∩ A).Nonempty :=
  let ⟨x, hx, _⟩ := exists_mem_of_forces_and_mem_residual hp Filter.univ_mem; ⟨x, hx⟩

/-- Localization of nonmeagre Baire-measurable sets: if `A` has the Baire property and
`p.cyl ∩ A` is nonmeagre, some extension `q` of `p` forces `A`. -/
theorem exists_forces_of_not_isMeagre {p : CohenCond n} {A : Set (FreeSpace n)}
    (hB : BaireMeasurableSet A) (hnm : ¬ IsMeagre (p.cyl ∩ A)) :
    ∃ q : CohenCond n, q.Extends p ∧ Forces q A := by
  obtain ⟨U, hUopen, hAU⟩ := hB.residualEq_isOpen
  have hAU_meagre : IsMeagre (A \ U) :=
    Filter.mem_of_superset (Filter.eventuallyEqSet_iff.mp hAU) fun _ hiff ⟨hxA, hxU⟩ ↦
      hxU (hiff.mp hxA)
  have hne : (p.cyl ∩ U).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp
    have hsub : p.cyl ∩ A ⊆ A \ U := fun x ⟨hxp, hxA⟩ ↦
      ⟨hxA, fun hxU ↦ Set.notMem_empty x (hemp ▸ ⟨hxp, hxU⟩)⟩
    exact hnm (hAU_meagre.mono hsub)
  obtain ⟨x, hxp, hxU⟩ := hne
  obtain ⟨F, hF⟩ :=
    Descriptive.exists_freeCylinder_subset_of_isOpen (p.isOpen_cyl.inter hUopen) ⟨hxp, hxU⟩
  refine ⟨CohenCond.ofFun (p.dom ∪ F) x.1,
    CohenCond.extends_ofFun_of_mem_cyl Finset.subset_union_left hxp, ?_⟩
  rw [forces_congr_residualEq hAU]; refine forces_of_cyl_subset ?_; rw [CohenCond.cyl_ofFun]
  exact ((Descriptive.freeCylinder_anti Finset.subset_union_right x.1).trans hF).trans
    Set.inter_subset_right

/-- Localization of nonmeagre Borel sets: if `A` is Borel measurable and `p.cyl ∩ A` is nonmeagre,
some extension `q` of `p` forces `A`. -/
theorem exists_forces_of_measurableSet_and_not_isMeagre {p : CohenCond n} {A : Set (FreeSpace n)}
    (hM : MeasurableSet A) (hnm : ¬ IsMeagre (p.cyl ∩ A)) :
    ∃ q : CohenCond n, q.Extends p ∧ Forces q A :=
  exists_forces_of_not_isMeagre hM.baireMeasurableSet hnm

/-- Dichotomy for Baire-measurable sets: every `p` has an extension `q` forcing `A` or `Aᶜ`. -/
theorem exists_forces_or_forces_compl {A : Set (FreeSpace n)} (hB : BaireMeasurableSet A)
    (p : CohenCond n) : ∃ q : CohenCond n, q.Extends p ∧ (Forces q A ∨ Forces q Aᶜ) := by
  by_cases h : IsMeagre (p.cyl ∩ A)
  · exact ⟨p, CohenCond.Extends.refl p, Or.inr (by rwa [forces_iff_isMeagre_diff, Set.sdiff_compl])⟩
  · obtain ⟨q, hqp, hqA⟩ := exists_forces_of_not_isMeagre hB h
    exact ⟨q, hqp, Or.inl hqA⟩

/-- Dichotomy for Borel sets: every condition `p` has an extension `q` forcing `A` or `Aᶜ`. -/
theorem exists_forces_or_forces_compl_of_measurableSet {A : Set (FreeSpace n)}
    (hM : MeasurableSet A) (p : CohenCond n) :
    ∃ q : CohenCond n, q.Extends p ∧ (Forces q A ∨ Forces q Aᶜ) :=
  exists_forces_or_forces_compl hM.baireMeasurableSet p

/-- Existential witness extraction under `Forces`: if `p` forces a countable union `⋃ i, A i` of
Baire-measurable sets, some extension `q` of `p` forces `A i` for a specific `i`. -/
theorem exists_forces_of_forces_iUnion {ι : Sort*} [Countable ι] {p : CohenCond n}
    {A : ι → Set (FreeSpace n)} (hB : ∀ i, BaireMeasurableSet (A i))
    (hp : Forces p (⋃ i, A i)) :
    ∃ (i : ι) (q : CohenCond n), q.Extends p ∧ Forces q (A i) := by
  have hdiff : IsMeagre (p.cyl \ ⋃ i, A i) := forces_iff_isMeagre_diff.mp hp
  have hnm : ¬ IsMeagre (⋃ i, (p.cyl ∩ A i)) := by
    rw [← Set.inter_iUnion]; intro hm; apply p.not_isMeagre_cyl
    rw [← Set.inter_union_sdiff p.cyl (⋃ i, A i)]; exact hm.union hdiff
  have hex : ∃ i : ι, ¬ IsMeagre (p.cyl ∩ A i) := by
    by_contra! hall; exact hnm (isMeagre_iUnion hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨q, hqp, hqA⟩ := exists_forces_of_not_isMeagre (hB i) hi
  exact ⟨i, q, hqp, hqA⟩

/-- Existential witness extraction for a comeagre countable union: if `⋃ i, A i` is comeagre and
each `A i` has the Baire property, every `p` has an extension `q` forcing some `A i`. -/
theorem exists_forces_of_exists_mem_residual {ι : Sort*} [Countable ι]
    {A : ι → Set (FreeSpace n)} (hB : ∀ i, BaireMeasurableSet (A i))
    (hcov : (⋃ i, A i) ∈ residual (FreeSpace n)) (p : CohenCond n) :
    ∃ (i : ι) (q : CohenCond n), q.Extends p ∧ Forces q (A i) :=
  exists_forces_of_forces_iUnion hB
    ((forces_empty_iff_mem_residual.mpr hcov).mono_cond (CohenCond.Extends.empty p))

/-- Pre-density characterization of `Forces`: if every extension `q` of `p` has a further extension
`r` forcing `A`, then `p` forces `A`. -/
theorem forces_of_forall_exists_forces (p : CohenCond n) (A : Set (FreeSpace n))
    (hdense : ∀ q : CohenCond n, q.Extends p → ∃ r : CohenCond n, r.Extends q ∧ Forces r A) :
    Forces p A := by
  let W : Set (FreeSpace n) :=
    (p.cyl)ᶜ ∪ ⋃ (r : CohenCond n) (_ : r.Extends p) (_ : Forces r A), r.cyl
  have hWopen : IsOpen W := p.isClosed_cyl.isOpen_compl.union <|
    isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ r.isOpen_cyl
  have hWdense : Dense W := dense_iff_inter_open.mpr fun U hUopen ⟨x, hxU⟩ ↦ by
    by_cases hxp : x ∈ p.cyl
    · obtain ⟨q, _, hqsub⟩ :=
        exists_cohenCond_cyl_subset_of_isOpen (hUopen.inter p.isOpen_cyl) ⟨hxU, hxp⟩
      have hqp : q.Extends p :=
        CohenCond.extends_iff_cyl_subset.mpr (hqsub.trans Set.inter_subset_right)
      obtain ⟨r, hrq, hrA⟩ := hdense q hqp
      obtain ⟨y, hyr⟩ := r.nonempty_cyl
      refine ⟨y, hqsub.trans Set.inter_subset_left (hrq.cyl_subset hyr), Or.inr ?_⟩
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hrq.trans hqp,
        Set.mem_iUnion.mpr ⟨hrA, hyr⟩⟩⟩
    · exact ⟨x, hxU, Or.inl hxp⟩
  have hWmeagre : IsMeagre Wᶜ := by
    change Wᶜᶜ ∈ residual _; rw [compl_compl]; exact residual_of_dense_open hWopen hWdense
  have hbad : IsMeagre (⋃ (r : CohenCond n) (_ : Forces r A), (r.cyl \ A)) :=
    isMeagre_iUnion fun r ↦ isMeagre_iUnion fun hr ↦ forces_iff_isMeagre_diff.mp hr
  rw [forces_iff_isMeagre_diff]
  refine (hWmeagre.union hbad).mono fun x ⟨hxp, hxnotA⟩ ↦ ?_
  by_cases hxW : x ∈ W
  · rcases hxW with hxnotp | hxr
    · exact (hxnotp hxp).elim
    · simp only [Set.mem_iUnion, exists_prop] at hxr
      rcases hxr with ⟨r, _, hrA, hxr_cyl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hrA, hxr_cyl, hxnotA⟩⟩)
  · exact Or.inl hxW

/-- If every condition `q` has an extension `r` forcing `A`, then `A` is comeagre. -/
theorem mem_residual_of_forall_exists_forces {A : Set (FreeSpace n)}
    (hdense : ∀ q : CohenCond n, ∃ r : CohenCond n, r.Extends q ∧ Forces r A) :
    A ∈ residual (FreeSpace n) :=
  forces_empty_iff_mem_residual.mp <|
    forces_of_forall_exists_forces CohenCond.empty A fun q _ ↦ hdense q

/-- Shift-genericity along infinite sets: if `Forces p A` and `S ⊆ ℤ^n` is infinite, then
`{x | ∃ g ∈ S, freeShift g x ∈ A}` is comeagre. -/
theorem mem_residual_exists_freeShift_of_forces_of_infinite {p : CohenCond n}
    {A : Set (FreeSpace n)} {S : Set (Fin n → ℤ)} (hp : Forces p A) (hS : S.Infinite) :
    {x | ∃ g ∈ S, Descriptive.freeShift g x ∈ A} ∈ residual (FreeSpace n) := by
  refine mem_residual_of_forall_exists_forces fun q ↦ ?_
  obtain ⟨g, hgS, hdisj⟩ := CohenCond.exists_disjoint_translate_of_infinite hS p q
  refine ⟨q.union (p.translate g) hdisj, CohenCond.extends_left q (p.translate g) hdisj, ?_⟩
  exact ((hp.translate g).mono_cond (CohenCond.extends_right q (p.translate g) hdisj)).mono_set
    fun _ hx ↦ ⟨g, hgS, hx⟩

/-- If comeagre-many orbits meet `B`, then `B` is nonmeagre. -/
theorem not_isMeagre_of_exists_freeShift_mem_residual {B : Set (FreeSpace n)}
    (h : {x | ∃ g : Fin n → ℤ, Descriptive.freeShift g x ∈ B} ∈ residual (FreeSpace n)) :
    ¬ IsMeagre B := fun hB ↦ by
  have hunion : IsMeagre (⋃ g : Fin n → ℤ, Descriptive.freeShift g ⁻¹' B) :=
    isMeagre_iUnion fun g ↦ isMeagre_preimage_freeShift_iff.mpr hB
  have heq : {x | ∃ g : Fin n → ℤ, Descriptive.freeShift g x ∈ B} =
      ⋃ g : Fin n → ℤ, Descriptive.freeShift g ⁻¹' B := by ext x; simp
  rw [← heq] at hunion; exact not_isMeagre_of_mem_residual h hunion

/-- If `B` has the Baire property and comeagre-many orbits meet `B`, some `q` forces `B`. -/
theorem exists_forces_of_exists_freeShift_mem_residual {B : Set (FreeSpace n)}
    (hB : BaireMeasurableSet B)
    (h : {x | ∃ g : Fin n → ℤ, Descriptive.freeShift g x ∈ B} ∈ residual (FreeSpace n)) :
    ∃ q : CohenCond n, Forces q B := by
  have hnm : ¬ IsMeagre ((CohenCond.empty (n := n)).cyl ∩ B) := by
    rw [CohenCond.cyl_empty, Set.univ_inter]; exact not_isMeagre_of_exists_freeShift_mem_residual h
  obtain ⟨q, _, hqB⟩ := exists_forces_of_not_isMeagre hB hnm; exact ⟨q, hqB⟩

/-- If `B` has the Baire property, comeagre-many `ℤ^n`-orbits meet `B`, and `S ⊆ ℤ^n` is infinite,
then `{x | ∃ g ∈ S, freeShift g x ∈ B}` is comeagre. -/
theorem mem_residual_exists_freeShift_of_exists_freeShift_mem_residual {B : Set (FreeSpace n)}
    {S : Set (Fin n → ℤ)} (hB : BaireMeasurableSet B)
    (h : {x | ∃ g : Fin n → ℤ, Descriptive.freeShift g x ∈ B} ∈ residual (FreeSpace n))
    (hS : S.Infinite) :
    {x | ∃ g ∈ S, Descriptive.freeShift g x ∈ B} ∈ residual (FreeSpace n) := by
  obtain ⟨_, hqB⟩ := exists_forces_of_exists_freeShift_mem_residual hB h
  exact mem_residual_exists_freeShift_of_forces_of_infinite hqB hS

/-- Incompatibility of forcing an infinite shift-avoidance property against a forced event: if
`Forces p A`, `Forces r B`, `S ⊆ ℤ^n` is infinite, and no `x ∈ A` has `freeShift g x ∈ B` for
`g ∈ S`, then `False`. -/
theorem not_forces_of_forces_compl_on_infinite_shift {p r : CohenCond n}
    {A B : Set (FreeSpace n)} {S : Set (Fin n → ℤ)} (hp : Forces p A) (hr : Forces r B)
    (hS : S.Infinite) (hdisj_AB : ∀ x ∈ A, ∀ g ∈ S, Descriptive.freeShift g x ∉ B) : False := by
  obtain ⟨g, hgS, hdom⟩ := CohenCond.exists_disjoint_translate_of_infinite hS r p
  let q : CohenCond n := p.union (r.translate g) hdom
  have hq := (hp.mono_cond (CohenCond.extends_left p (r.translate g) hdom)).inter
    ((hr.translate g).mono_cond (CohenCond.extends_right p (r.translate g) hdom))
  have hempty : A ∩ Descriptive.freeShift g ⁻¹' B = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
      not_and]; exact fun hxA ↦ hdisj_AB x hxA g hgS
  rw [hempty] at hq; exact not_forces_empty q hq

/-- Sharpness / non-tautology benchmark: a condition `p` never forces the value of a coordinate
`v ∉ p.dom`. -/
theorem not_forces_eval_eq_of_notMem {p : CohenCond n} {v : Fin n → ℤ} (hv : v ∉ p.dom)
    (b : Bool) : ¬ Forces p {x : FreeSpace n | x.1 v = b} := fun hp ↦ by
  let q : CohenCond n := CohenCond.ofFun (insert v p.dom) (Function.update p.val v (!b))
  have hqp : q.Extends p := ⟨Finset.subset_insert v p.dom, fun w hw ↦ by
    rw [CohenCond.ofFun_val_of_mem _ (Finset.mem_insert_of_mem hw)]
    exact Function.update_of_ne (fun h : w = v ↦ hv (h ▸ hw)) (!b) p.val⟩
  have hq_not : Forces q {x : FreeSpace n | x.1 v = b}ᶜ := forces_of_cyl_subset fun x hxq ↦ by
    change x.1 v ≠ b
    have hxv := CohenCond.mem_cyl_iff.mp hxq v (Finset.mem_insert_self v p.dom)
    rw [CohenCond.ofFun_val_of_mem _ (Finset.mem_insert_self v p.dom), Function.update_self] at hxv
    rw [hxv]; cases b <;> decide
  exact (hp.mono_cond hqp).not_forces_compl hq_not

end ForcesBasic

end Forcing

end Papers.arxiv_2603_04693
