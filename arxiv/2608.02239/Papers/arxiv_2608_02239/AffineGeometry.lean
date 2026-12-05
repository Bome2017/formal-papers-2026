module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Boyan Xu, and Xu Yang,
"Linear Lower Bounds for the Modular Chromatic Index", arXiv:2608.02239 (v1),
https://arxiv.org/abs/2608.02239. Original preprint dedicated to the public domain under CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
Section 4(b) of https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. -/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite Affine Hyperplanes and Plane Line-Union Cayley Graphs

This module develops the finite affine and projective-line incidence geometry underlying the
bipartite constructions for the modular chromatic index in Liu, Xu, and Yang (arXiv:2608.02239v1):

1. **Affine hyperplanes and complements over `Fin m → ZMod 3`**: general affine hyperplanes
   (`AffineSubspace.IsAffineHyperplane`, nonempty affine subspaces whose direction is a submodule
   coatom) and their specialization to $\mathbb{F}_3^m$, establishing point-set and complement
   cardinalities ($3^{m-1}$ and $2 \cdot 3^{m-1}$), injectivity of complementation, total counts
   ($3(3^m - 1)/2$), single-point avoidance counts ($3^m - 1$), and distinct-pair avoidance counts
   ($2 \cdot 3^{m-1} - 1$).
2. **Finite-plane line-union Cayley graphs**: the ceiling line-count parameter
   `SimpleGraph.thomasonLineCount` ($s_q = \lceil 2(q+1)/3 \rceil$), existence of families of $s$
   distinct $1$-dimensional subspaces (submodule atoms) in $F \times F$ for $s \le |F| + 1$, the
   punctured union $D = \bigcup_{U \in L} (U \setminus \{0\})$ of cardinality $s(|F| - 1)$, the
   Cayley graph $\Gamma = \mathrm{Cay}(F \times F, D)$, its $s(|F| - 1)$-regularity, and the exact
   common-neighbor formula for distinct vertices.

## Main declarations

* `AffineSubspace.IsAffineHyperplane`: predicate that an affine subspace is nonempty and its
  direction is a coatom in the submodule lattice.
* `AffineSubspace.f3AffineHyperplanes`: the `Finset` of all affine hyperplanes of
  `Fin m → ZMod 3`.
* `AffineSubspace.f3HyperplanePointSet`, `AffineSubspace.f3HyperplaneComplement`,
  `AffineSubspace.f3HyperplaneComplements`: point finsets and complements of affine hyperplanes in
  `Fin m → ZMod 3`.
* `AffineSubspace.card_f3HyperplanePointSet`, `AffineSubspace.card_f3HyperplaneComplement`,
  `AffineSubspace.card_of_mem_f3HyperplaneComplements`,
  `AffineSubspace.injOn_f3HyperplaneComplement`: point and complement cardinalities and injectivity.
* `AffineSubspace.card_f3AffineHyperplanes`, `AffineSubspace.card_f3HyperplaneComplements`,
  `AffineSubspace.two_mul_card_f3HyperplaneComplements`: total counts of affine hyperplanes and
  hyperplane complements in `Fin m → ZMod 3`.
* `AffineSubspace.card_filter_notMem_f3AffineHyperplanes`,
  `AffineSubspace.card_filter_mem_f3HyperplaneComplements`: single-point avoidance counts.
* `AffineSubspace.card_filter_pair_notMem_f3AffineHyperplanes`,
  `AffineSubspace.card_filter_pair_mem_f3HyperplaneComplements`: distinct-pair avoidance counts.
* `SimpleGraph.thomasonLineCount`: ceiling line count `(2 * q + 4) / 3` (`⌈2(q + 1) / 3⌉`).
* `SimpleGraph.exists_finset_isAtom_plane`, `SimpleGraph.exists_thomasonLineFamily`: existence of
  families of $1$-dimensional subspaces in $F \times F$.
* `SimpleGraph.puncturedLineUnion`, `SimpleGraph.card_puncturedLineUnion`: punctured union of a
  finite family of subspaces in $F \times F$ and its cardinality for atom families.
* `SimpleGraph.planeLineCayleyGraph`, `SimpleGraph.isRegularOfDegree_planeLineCayleyGraph`,
  `SimpleGraph.card_commonNeighbors_planeLineCayleyGraph`,
  `SimpleGraph.card_commonNeighbors_planeLineCayleyGraph_eq`,
  `SimpleGraph.card_commonNeighbors_thomason`: the plane line-union Cayley graph, its regularity,
  and its exact common-neighbor counts.

## Source correspondence

* `modk723.tex`, proof of `thm:affine-hyperplane` (lines 431–497) and proof of
  `thm:structured-random-affine` (lines 628–662): affine hyperplanes $\mathcal{H}$ and hyperplane
  complements $\mathcal{B} = \{P \setminus H : H \in \mathcal{H}\}$ in $P = \mathbb{F}_3^m$,
  cardinalities $|H| = 3^{m-1}$, $|B_H| = 2 \cdot 3^{m-1}$, $|\mathcal{B}| = 3(3^m - 1)/2$,
  $|\{B \in \mathcal{B} : u \in B\}| = 3^m - 1$, and
  $|\{B \in \mathcal{B} : u, v \in B\}| = 2 \cdot 3^{m-1} - 1$ for $u \ne v$.
* `modk723.tex`, Appendix A, deterministic finite-geometric construction (lines 971–1030) and
  the geometric common-neighbors equation: parameter $s_q = \lceil 2(q+1)/3 \rceil$,
  punctured line union $D = \bigcup_{i=1}^{s_q} (U_i \setminus \{0\})$ in $V = \mathbb{F}_q^2$,
  Cayley graph $\Gamma = \mathrm{Cay}(V, D)$, $n_q$-regularity, and common-neighbor formula
  $|N_\Gamma(a) \cap N_\Gamma(b)|$.
-/

@[expose] public section

namespace Papers.arxiv_2608_02239

open AffineSubspace

/-! ### Part 1: Affine Hyperplanes and Complements over `Fin m → ZMod 3` -/

section IsAffineHyperplane

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- An affine subspace `H` of an affine space `P` over a division ring `k` is an affine hyperplane
if `H` is nonempty and its direction `H.direction` is a coatom in the submodule lattice. -/
def IsAffineHyperplane (H : AffineSubspace k P) : Prop :=
  (H : Set P).Nonempty ∧ IsCoatom H.direction

/-- Unfolding equation for `Papers.arxiv_2608_02239.IsAffineHyperplane`. -/
theorem isAffineHyperplane_def (H : AffineSubspace k P) :
    IsAffineHyperplane H = ((H : Set P).Nonempty ∧ IsCoatom H.direction) :=
  rfl

@[simp, grind =]
theorem isAffineHyperplane_iff (H : AffineSubspace k P) :
    IsAffineHyperplane H ↔ (H : Set P).Nonempty ∧ IsCoatom H.direction :=
  Iff.rfl

/-- An affine hyperplane is nonempty as a set of points. -/
theorem IsAffineHyperplane.nonempty {H : AffineSubspace k P} (hH : IsAffineHyperplane H) :
    (H : Set P).Nonempty :=
  hH.1

/-- The direction of an affine hyperplane is a coatom in `Submodule k V`. -/
theorem IsAffineHyperplane.isCoatom_direction {H : AffineSubspace k P}
    (hH : IsAffineHyperplane H) : IsCoatom H.direction :=
  hH.2

/-- The affine subspace `mk' p U` is an affine hyperplane if and only if `U` is a coatom. -/
@[grind =]
theorem isAffineHyperplane_mk'_iff (p : P) (U : Submodule k V) :
    IsAffineHyperplane (mk' p U) ↔ IsCoatom U := by
  simp [IsAffineHyperplane, mk'_nonempty]

end IsAffineHyperplane

section LinearFunctionalHelpers

private lemma isCoatom_bot_self {k : Type*} [Field k] : IsCoatom (⊥ : Submodule k k) := by
  refine ⟨fun h ↦ ?_, fun I hI ↦ ?_⟩
  · have h1 : (1 : k) ∈ (⊥ : Submodule k k) := h ▸ Submodule.mem_top
    exact one_ne_zero ((Submodule.mem_bot k).mp h1)
  · obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI.ne'
    rw [Submodule.eq_top_iff']
    intro y
    have h1 : (1 : k) ∈ I := by
      simpa [inv_mul_cancel₀ hx0] using I.smul_mem x⁻¹ hxI
    simpa using I.smul_mem y h1

private lemma isCoatom_ker_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] k) : IsCoatom (LinearMap.ker φ) ↔ φ ≠ 0 := by
  refine ⟨fun h h0 ↦ h.1 (by simp [h0]), fun hφ ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hφ
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(c * (φ v₀)⁻¹) • v₀, by simp [mul_assoc, inv_mul_cancel₀ hv₀]⟩
  have hker : LinearMap.ker φ = Submodule.comap φ ⊥ := rfl
  rw [hker, Submodule.isCoatom_comap_iff hsurj]
  exact isCoatom_bot_self

private lemma exists_ker_eq_of_isCoatom {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {U : Submodule k V} (hU : IsCoatom U) :
    ∃ φ : V →ₗ[k] k, φ ≠ 0 ∧ LinearMap.ker φ = U := by
  have hex : ∃ x₀ : V, x₀ ∉ U := by
    by_contra! hall
    exact hU.1 (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hx₀ (h0 ▸ U.zero_mem)
  have hCompl : IsCompl (k ∙ x₀) U :=
    (Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hU hx₀).symm
  let p : V →ₗ[k] ↥(k ∙ x₀) := Submodule.projectionOnto (k ∙ x₀) U hCompl
  let e : k ≃ₗ[k] ↥(k ∙ x₀) := LinearEquiv.toSpanNonzeroSingleton k V x₀ hx₀_ne
  let φ : V →ₗ[k] k := e.symm.toLinearMap.comp p
  refine ⟨φ, ?_, ?_⟩
  · intro h0
    have hx_mem : x₀ ∈ k ∙ x₀ := Submodule.mem_span_singleton_self x₀
    have hp : p x₀ = ⟨x₀, hx_mem⟩ :=
      Submodule.projectionOnto_apply_left hCompl ⟨x₀, hx_mem⟩
    have hφx : φ x₀ = 1 := by
      change e.symm (p x₀) = 1
      rw [hp]
      have he1 : e 1 = ⟨x₀, hx_mem⟩ := by
        ext
        simp [e]
      rw [← he1, e.symm_apply_apply]
    have hφ0 : φ x₀ = 0 := by simp [h0]
    exact one_ne_zero (hφx.symm.trans hφ0)
  · ext v
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff]
    exact LinearMap.mem_ker.symm.trans
      (SetLike.ext_iff.mp (Submodule.ker_projectionOnto hCompl) v)

private lemma eq_smul_of_ker_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {φ ψ : V →ₗ[k] k} (hφ : φ ≠ 0) (hker : LinearMap.ker φ = LinearMap.ker ψ) :
    ∃ a : k, a ≠ 0 ∧ ψ = a • φ := by
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hφ
  have hψx₀ : ψ x₀ ≠ 0 := by
    intro h0
    have hmem : x₀ ∈ LinearMap.ker φ := hker.symm ▸ LinearMap.mem_ker.mpr h0
    exact hx₀ (LinearMap.mem_ker.mp hmem)
  refine ⟨ψ x₀ * (φ x₀)⁻¹, mul_ne_zero hψx₀ (inv_ne_zero hx₀), ?_⟩
  ext v
  have hw : v - (φ v * (φ x₀)⁻¹) • x₀ ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀,
      mul_one, sub_self]
  have hψw : ψ (v - (φ v * (φ x₀)⁻¹) • x₀) = 0 := LinearMap.mem_ker.mp (hker ▸ hw)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hψw
  rw [LinearMap.smul_apply, smul_eq_mul, hψw]
  ring

end LinearFunctionalHelpers

section F3Hyperplanes

private def f3LinearForm {m : ℕ} (w : Fin m → ZMod 3) : (Fin m → ZMod 3) →ₗ[ZMod 3] ZMod 3 where
  toFun x := ∑ i, w i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma f3LinearForm_apply {m : ℕ} (w x : Fin m → ZMod 3) :
    f3LinearForm w x = ∑ i, w i * x i :=
  rfl

private lemma f3LinearForm_single {m : ℕ} (w : Fin m → ZMod 3) (i : Fin m) (c : ZMod 3) :
    f3LinearForm w (Pi.single i c) = w i * c := by
  rw [f3LinearForm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma f3LinearForm_eq_zero_iff {m : ℕ} (w : Fin m → ZMod 3) :
    f3LinearForm w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by ext x; simp [h, f3LinearForm_apply]⟩
  have hi := DFunLike.congr_fun h (Pi.single i 1)
  simpa [f3LinearForm_single] using hi

private lemma eq_f3LinearForm {m : ℕ} (φ : (Fin m → ZMod 3) →ₗ[ZMod 3] ZMod 3) :
    φ = f3LinearForm (fun i ↦ φ (Pi.single i 1)) := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ i, x i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, f3LinearForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private def f3LevelSubspace {m : ℕ} (w : Fin m → ZMod 3) (c : ZMod 3) :
    AffineSubspace (ZMod 3) (Fin m → ZMod 3) where
  carrier := {x | f3LinearForm w x = c}
  smul_vsub_vadd_mem' r p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change f3LinearForm w (r • (p₁ - p₂) + p₃) = c
    rw [map_add, map_smul, map_sub, hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]

private lemma mem_f3LevelSubspace_iff {m : ℕ} {w : Fin m → ZMod 3} {c : ZMod 3}
    {x : Fin m → ZMod 3} :
    x ∈ f3LevelSubspace w c ↔ f3LinearForm w x = c :=
  Iff.rfl

private lemma f3LevelSubspace_eq_mk' {m : ℕ} {w : Fin m → ZMod 3} {c : ZMod 3}
    {p₀ : Fin m → ZMod 3} (hp₀ : f3LinearForm w p₀ = c) :
    f3LevelSubspace w c = mk' p₀ (LinearMap.ker (f3LinearForm w)) := by
  ext x
  rw [mem_f3LevelSubspace_iff, mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hp₀, sub_eq_zero]

private lemma exists_mem_f3LevelSubspace {m : ℕ} {w : Fin m → ZMod 3} (hw : w ≠ 0) (c : ZMod 3) :
    ∃ p₀ : Fin m → ZMod 3, f3LinearForm w p₀ = c := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hwi₀ : w i₀ ≠ 0 := by simpa using hi₀
  refine ⟨Pi.single i₀ ((w i₀)⁻¹ * c), ?_⟩
  rw [f3LinearForm_single, ← mul_assoc, mul_inv_cancel₀ hwi₀, one_mul]

private lemma isAffineHyperplane_f3LevelSubspace {m : ℕ} {w : Fin m → ZMod 3} (hw : w ≠ 0)
    (c : ZMod 3) : IsAffineHyperplane (f3LevelSubspace w c) := by
  obtain ⟨p₀, hp₀⟩ := exists_mem_f3LevelSubspace hw c
  rw [f3LevelSubspace_eq_mk' hp₀, isAffineHyperplane_mk'_iff, isCoatom_ker_iff]
  exact (f3LinearForm_eq_zero_iff w).not.mpr hw

private lemma exists_f3LevelSubspace_of_isAffineHyperplane {m : ℕ}
    {H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)} (hH : IsAffineHyperplane H) :
    ∃ (w : Fin m → ZMod 3) (c : ZMod 3), w ≠ 0 ∧ H = f3LevelSubspace w c := by
  obtain ⟨⟨p₀, hp₀⟩, hCoatom⟩ := hH
  obtain ⟨φ, hφ_ne, hker⟩ := exists_ker_eq_of_isCoatom hCoatom
  let w : Fin m → ZMod 3 := fun i ↦ φ (Pi.single i 1)
  have hφw : φ = f3LinearForm w := eq_f3LinearForm φ
  have hw : w ≠ 0 := fun hw0 ↦ hφ_ne (hφw.trans ((f3LinearForm_eq_zero_iff w).mpr hw0))
  refine ⟨w, f3LinearForm w p₀, hw, ?_⟩
  rw [f3LevelSubspace_eq_mk' rfl, ← hφw, hker, mk'_eq hp₀]

private lemma zmod3_eq_one_or_neg_one {a : ZMod 3} (ha : a ≠ 0) : a = 1 ∨ a = -1 := by
  fin_cases a
  · exact absurd rfl ha
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod3_ne_neg_self : ∀ x : ZMod 3, x ≠ 0 → x ≠ -x := by
  decide

private lemma zmod3_vec_ne_neg_self {m : ℕ} {w : Fin m → ZMod 3} (hw : w ≠ 0) : w ≠ -w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hwi : w i ≠ 0 := by simpa using hi
  intro hEq
  exact zmod3_ne_neg_self (w i) hwi (congrFun hEq i)

private lemma f3LevelSubspace_neg {m : ℕ} (w : Fin m → ZMod 3) (c : ZMod 3) :
    f3LevelSubspace (-w) (-c) = f3LevelSubspace w c := by
  ext x
  simp only [mem_f3LevelSubspace_iff, f3LinearForm_apply, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, neg_inj]

private lemma f3LevelSubspace_eq_iff {m : ℕ} {w₁ w₂ : Fin m → ZMod 3} (hw₁ : w₁ ≠ 0)
    (hw₂ : w₂ ≠ 0) (c₁ c₂ : ZMod 3) :
    f3LevelSubspace w₁ c₁ = f3LevelSubspace w₂ c₂ ↔
      (w₂ = w₁ ∧ c₂ = c₁) ∨ (w₂ = -w₁ ∧ c₂ = -c₁) := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · obtain ⟨p₀, hp₀⟩ := exists_mem_f3LevelSubspace hw₁ c₁
    have hp₀' : f3LinearForm w₂ p₀ = c₂ := by
      change p₀ ∈ f3LevelSubspace w₂ c₂
      rw [← hEq]
      exact hp₀
    have hdir : LinearMap.ker (f3LinearForm w₁) = LinearMap.ker (f3LinearForm w₂) := by
      have hd := congrArg AffineSubspace.direction hEq
      rwa [f3LevelSubspace_eq_mk' hp₀, f3LevelSubspace_eq_mk' hp₀', direction_mk',
        direction_mk'] at hd
    have hφ₁ : f3LinearForm w₁ ≠ 0 := (f3LinearForm_eq_zero_iff w₁).not.mpr hw₁
    obtain ⟨a, ha0, haEq⟩ := eq_smul_of_ker_eq (φ := f3LinearForm w₁) (ψ := f3LinearForm w₂)
      hφ₁ hdir
    have hwEq : w₂ = a • w₁ := by
      ext i
      have hi := DFunLike.congr_fun haEq (Pi.single i 1)
      simpa [f3LinearForm_single] using hi
    have hcEq : c₂ = a * c₁ := by
      have hp := DFunLike.congr_fun haEq p₀
      simpa [hp₀, hp₀'] using hp
    rcases zmod3_eq_one_or_neg_one ha0 with rfl | rfl
    · exact Or.inl ⟨by simpa using hwEq, by simpa using hcEq⟩
    · exact Or.inr ⟨by simpa using hwEq, by simpa using hcEq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (f3LevelSubspace_neg w₁ c₁).symm

/-- The `Finset` of all affine hyperplanes of `Fin m → ZMod 3` over `ZMod 3`. -/
noncomputable def f3AffineHyperplanes (m : ℕ) :
    Finset (AffineSubspace (ZMod 3) (Fin m → ZMod 3)) :=
  let _ : Finite (AffineSubspace (ZMod 3) (Fin m → ZMod 3)) :=
    Finite.of_injective _ AffineSubspace.coe_injective
  (Set.toFinite {H : AffineSubspace (ZMod 3) (Fin m → ZMod 3) | IsAffineHyperplane H}).toFinset

/-- Unfolding equation for `Papers.arxiv_2608_02239.f3AffineHyperplanes`. -/
theorem f3AffineHyperplanes_def (m : ℕ) :
    f3AffineHyperplanes m =
      (let _ : Finite (AffineSubspace (ZMod 3) (Fin m → ZMod 3)) :=
        Finite.of_injective _ AffineSubspace.coe_injective
      (Set.toFinite {H : AffineSubspace (ZMod 3) (Fin m → ZMod 3) |
        IsAffineHyperplane H}).toFinset) :=
  rfl

@[simp, grind =]
theorem mem_f3AffineHyperplanes_iff {m : ℕ}
    {H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)} :
    H ∈ f3AffineHyperplanes m ↔ IsAffineHyperplane H := by
  simp [f3AffineHyperplanes]

/-- The `Finset` of points of `Fin m → ZMod 3` belonging to an affine subspace `H`. -/
noncomputable def f3HyperplanePointSet {m : ℕ}
    (H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)) : Finset (Fin m → ZMod 3) :=
  (Set.toFinite (H : Set (Fin m → ZMod 3))).toFinset

/-- Unfolding equation for `AffineSubspace.f3HyperplanePointSet`. -/
theorem f3HyperplanePointSet_def {m : ℕ} (H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)) :
    f3HyperplanePointSet H = (Set.toFinite (H : Set (Fin m → ZMod 3))).toFinset :=
  rfl

@[simp, grind =]
theorem mem_f3HyperplanePointSet_iff {m : ℕ}
    (H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)) (u : Fin m → ZMod 3) :
    u ∈ f3HyperplanePointSet H ↔ u ∈ (H : Set (Fin m → ZMod 3)) := by
  simp [f3HyperplanePointSet]

/-- Membership in an affine subspace of `Fin m → ZMod 3` is decidable via
`f3HyperplanePointSet`. -/
noncomputable instance instDecidableMemAffineSubspaceF3 {m : ℕ}
    (H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)) (u : Fin m → ZMod 3) :
    Decidable (u ∈ H) :=
  decidable_of_iff (u ∈ f3HyperplanePointSet H) (mem_f3HyperplanePointSet_iff H u)

/-- Membership in the underlying point set `(H : Set (Fin m → ZMod 3))` is decidable via
`f3HyperplanePointSet`. -/
noncomputable instance instDecidableMemCoeAffineSubspaceF3 {m : ℕ}
    (H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)) (u : Fin m → ZMod 3) :
    Decidable (u ∈ (H : Set (Fin m → ZMod 3))) :=
  decidable_of_iff (u ∈ f3HyperplanePointSet H) (mem_f3HyperplanePointSet_iff H u)

/-- The complement `(Finset.univ \ f3HyperplanePointSet H)` of an affine subspace `H` in
`Fin m → ZMod 3`. -/
noncomputable def f3HyperplaneComplement {m : ℕ}
    (H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)) : Finset (Fin m → ZMod 3) :=
  Finset.univ \ f3HyperplanePointSet H

/-- Unfolding equation for `AffineSubspace.f3HyperplaneComplement`. -/
theorem f3HyperplaneComplement_def {m : ℕ} (H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)) :
    f3HyperplaneComplement H = Finset.univ \ f3HyperplanePointSet H :=
  rfl

@[simp, grind =]
theorem mem_f3HyperplaneComplement_iff {m : ℕ}
    (H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)) (u : Fin m → ZMod 3) :
    u ∈ f3HyperplaneComplement H ↔ u ∉ (H : Set (Fin m → ZMod 3)) := by
  simp [f3HyperplaneComplement]

/-- The `Finset` of complements of all affine hyperplanes in `Fin m → ZMod 3`. -/
noncomputable def f3HyperplaneComplements (m : ℕ) : Finset (Finset (Fin m → ZMod 3)) :=
  (f3AffineHyperplanes m).image f3HyperplaneComplement

/-- Unfolding equation for `AffineSubspace.f3HyperplaneComplements`. -/
theorem f3HyperplaneComplements_def (m : ℕ) :
    f3HyperplaneComplements m = (f3AffineHyperplanes m).image f3HyperplaneComplement :=
  rfl

@[simp, grind =]
theorem mem_f3HyperplaneComplements_iff {m : ℕ} {B : Finset (Fin m → ZMod 3)} :
    B ∈ f3HyperplaneComplements m ↔
      ∃ H ∈ f3AffineHyperplanes m, f3HyperplaneComplement H = B := by
  simp [f3HyperplaneComplements]

/-- Taking the complement in `Fin m → ZMod 3` is injective on all affine subspaces. -/
theorem f3HyperplaneComplement_injective (m : ℕ) :
    Function.Injective (f3HyperplaneComplement (m := m)) := by
  intro H₁ H₂ hEq
  ext u
  have hu := Finset.ext_iff.mp hEq u
  simp only [mem_f3HyperplaneComplement_iff, SetLike.mem_coe, not_iff_not] at hu
  exact hu

/-- Taking the complement in `Fin m → ZMod 3` is injective on `f3AffineHyperplanes m`. -/
theorem injOn_f3HyperplaneComplement (m : ℕ) :
    Set.InjOn f3HyperplaneComplement
      (f3AffineHyperplanes m : Set (AffineSubspace (ZMod 3) (Fin m → ZMod 3))) :=
  (f3HyperplaneComplement_injective m).injOn

private lemma card_f3LevelSet {m : ℕ} {w : Fin m → ZMod 3} (hw : w ≠ 0) (c : ZMod 3) :
    (Finset.univ.filter (fun x : Fin m → ZMod 3 ↦ f3LinearForm w x = c)).card = 3 ^ (m - 1) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hwi₀ : w i₀ ≠ 0 := by simpa using hi₀
  let restrictCoord : {x : Fin m → ZMod 3 // f3LinearForm w x = c} →
      ({j : Fin m // j ≠ i₀} → ZMod 3) :=
    fun x j ↦ x.1 j.1
  let baseVec : ({j : Fin m // j ≠ i₀} → ZMod 3) → Fin m → ZMod 3 :=
    fun g i ↦ if h : i = i₀ then 0 else g ⟨i, h⟩
  let extendCoord : ({j : Fin m // j ≠ i₀} → ZMod 3) → Fin m → ZMod 3 := fun g ↦
    Function.update (baseVec g) i₀
      ((w i₀)⁻¹ * (c - ∑ k ∈ Finset.univ.erase i₀, w k * baseVec g k))
  have hext_mem : ∀ g, f3LinearForm w (extendCoord g) = c := by
    intro g
    have hsum : ∑ k ∈ Finset.univ.erase i₀, w k * extendCoord g k =
        ∑ k ∈ Finset.univ.erase i₀, w k * baseVec g k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [extendCoord, Finset.ne_of_mem_erase hk]
    rw [f3LinearForm_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsum]
    have hi₀_val : extendCoord g i₀ =
        (w i₀)⁻¹ * (c - ∑ k ∈ Finset.univ.erase i₀, w k * baseVec g k) := by
      simp [extendCoord]
    rw [hi₀_val, ← mul_assoc, mul_inv_cancel₀ hwi₀, one_mul, sub_add_cancel]
  let e : {x : Fin m → ZMod 3 // f3LinearForm w x = c} ≃ ({j : Fin m // j ≠ i₀} → ZMod 3) :=
    { toFun := restrictCoord
      invFun := fun g ↦ ⟨extendCoord g, hext_mem g⟩
      left_inv := by
        rintro ⟨x, hx⟩
        ext i
        by_cases hi : i = i₀
        · subst hi
          have hx_split : w i * x i + ∑ k ∈ Finset.univ.erase i, w k * x k = c := by
            rw [Finset.add_sum_erase Finset.univ (fun k ↦ w k * x k) (Finset.mem_univ i)]
            exact hx
          have hsub : c - ∑ k ∈ Finset.univ.erase i, w k * x k = w i * x i := by
            rw [← hx_split, add_sub_cancel_right]
          have hg₀_sum : ∑ k ∈ Finset.univ.erase i,
              w k * baseVec (restrictCoord ⟨x, hx⟩) k =
              ∑ k ∈ Finset.univ.erase i, w k * x k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp [baseVec, restrictCoord, Finset.ne_of_mem_erase hk]
          change extendCoord (restrictCoord ⟨x, hx⟩) i = x i
          dsimp only [extendCoord]
          rw [Function.update_self, hg₀_sum, hsub, ← mul_assoc, inv_mul_cancel₀ hwi₀, one_mul]
        · change extendCoord (restrictCoord ⟨x, hx⟩) i = x i
          dsimp only [extendCoord]
          rw [Function.update_of_ne hi]
          simp [baseVec, restrictCoord, hi]
      right_inv := by
        intro g
        ext ⟨j, hj⟩
        change extendCoord g j = g ⟨j, hj⟩
        dsimp only [extendCoord]
        rw [Function.update_of_ne hj]
        simp [baseVec, hj] }
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card]
  have hcard_sub : Fintype.card {j : Fin m // j ≠ i₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard_sub]

/-- Every affine hyperplane of `Fin m → ZMod 3` contains exactly `3 ^ (m - 1)` points. -/
theorem card_f3HyperplanePointSet {m : ℕ} {H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)}
    (hH : H ∈ f3AffineHyperplanes m) :
    (f3HyperplanePointSet H).card = 3 ^ (m - 1) := by
  obtain ⟨w, c, hw, rfl⟩ :=
    exists_f3LevelSubspace_of_isAffineHyperplane ((mem_f3AffineHyperplanes_iff).mp hH)
  have hset : f3HyperplanePointSet (f3LevelSubspace w c) =
      Finset.univ.filter (fun x : Fin m → ZMod 3 ↦ f3LinearForm w x = c) := by
    ext x
    simp [mem_f3LevelSubspace_iff]
  rw [hset, card_f3LevelSet hw c]

/-- The complement of every affine hyperplane of `Fin m → ZMod 3` has cardinality
`2 * 3 ^ (m - 1)`. -/
theorem card_f3HyperplaneComplement {m : ℕ} {H : AffineSubspace (ZMod 3) (Fin m → ZMod 3)}
    (hH : H ∈ f3AffineHyperplanes m) :
    (f3HyperplaneComplement H).card = 2 * 3 ^ (m - 1) := by
  obtain ⟨w, _, hw, _⟩ :=
    exists_f3LevelSubspace_of_isAffineHyperplane ((mem_f3AffineHyperplanes_iff).mp hH)
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hw
  have hm : 1 ≤ m := Nat.zero_lt_of_lt i₀.isLt
  rw [f3HyperplaneComplement_def, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    card_f3HyperplanePointSet hH]
  have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  omega

/-- Every block `B ∈ f3HyperplaneComplements m` has cardinality `2 * 3 ^ (m - 1)`. -/
theorem card_of_mem_f3HyperplaneComplements {m : ℕ} {B : Finset (Fin m → ZMod 3)}
    (hB : B ∈ f3HyperplaneComplements m) :
    B.card = 2 * 3 ^ (m - 1) := by
  obtain ⟨H, hH, rfl⟩ := (mem_f3HyperplaneComplements_iff).mp hB
  exact card_f3HyperplaneComplement hH

private lemma two_mul_card_filter_f3AffineHyperplanes (m : ℕ)
    (P : AffineSubspace (ZMod 3) (Fin m → ZMod 3) → Prop) [DecidablePred P] :
    2 * ((f3AffineHyperplanes m).filter P).card =
      (((Finset.univ.erase (0 : Fin m → ZMod 3)) ×ˢ (Finset.univ : Finset (ZMod 3))).filter
        (fun p ↦ P (f3LevelSubspace p.1 p.2))).card := by
  classical
  let params : Finset ((Fin m → ZMod 3) × ZMod 3) :=
    (Finset.univ.erase 0) ×ˢ Finset.univ
  let S := params.filter (fun p ↦ P (f3LevelSubspace p.1 p.2))
  let T := (f3AffineHyperplanes m).filter P
  have himage : S.image (fun p ↦ f3LevelSubspace p.1 p.2) = T := by
    ext H
    simp only [S, T, params, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, mem_f3AffineHyperplanes_iff, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, c, ⟨hw, hP⟩, rfl⟩
      exact ⟨isAffineHyperplane_f3LevelSubspace hw c, hP⟩
    · rintro ⟨hH, hP⟩
      obtain ⟨w, c, hw, rfl⟩ := exists_f3LevelSubspace_of_isAffineHyperplane hH
      exact ⟨w, c, ⟨hw, hP⟩, rfl⟩
  rw [Finset.card_eq_sum_card_image (fun p ↦ f3LevelSubspace p.1 p.2) S, himage]
  have hfiber : ∀ H ∈ T,
      (S.filter (fun p ↦ f3LevelSubspace p.1 p.2 = H)).card = 2 := by
    intro H hHT
    obtain ⟨hH, hPH⟩ := Finset.mem_filter.mp hHT
    obtain ⟨w, c, hw, rfl⟩ :=
      exists_f3LevelSubspace_of_isAffineHyperplane ((mem_f3AffineHyperplanes_iff).mp hH)
    have hset : S.filter (fun p ↦ f3LevelSubspace p.1 p.2 = f3LevelSubspace w c) =
        {(w, c), (-w, -c)} := by
      ext ⟨w', c'⟩
      simp only [S, params, Finset.mem_filter, Finset.mem_product, Finset.mem_erase, ne_eq,
        Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hw', _⟩, hEq⟩
        rcases (f3LevelSubspace_eq_iff hw hw' c c').mp hEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hw, hPH⟩, rfl⟩
        · have hneg_ne : -w ≠ 0 := neg_ne_zero.mpr hw
          rw [f3LevelSubspace_neg]
          exact ⟨⟨hneg_ne, hPH⟩, rfl⟩
    rw [hset, Finset.card_pair]
    intro hpair
    exact zmod3_vec_ne_neg_self hw (Prod.mk.inj hpair).1
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma odd_three_pow (m : ℕ) : Odd (3 ^ m) :=
  Odd.pow (by decide)

/-- Twice the number of affine hyperplanes of `Fin m → ZMod 3` equals `3 * (3 ^ m - 1)`. -/
theorem two_mul_card_f3AffineHyperplanes (m : ℕ) :
    2 * (f3AffineHyperplanes m).card = 3 * (3 ^ m - 1) := by
  have h := two_mul_card_filter_f3AffineHyperplanes m (fun _ ↦ True)
  simp only [Finset.filter_true] at h
  rw [h, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.card_univ, ZMod.card, mul_comm]

/-- The total number of affine hyperplanes of `Fin m → ZMod 3` is `3 * ((3 ^ m - 1) / 2)`. -/
theorem card_f3AffineHyperplanes (m : ℕ) :
    (f3AffineHyperplanes m).card = 3 * ((3 ^ m - 1) / 2) := by
  obtain ⟨k, hk⟩ := odd_three_pow m
  have h2 := two_mul_card_f3AffineHyperplanes m
  omega

/-- The total number of affine-hyperplane complements in `Fin m → ZMod 3` is
`3 * ((3 ^ m - 1) / 2)`. -/
theorem card_f3HyperplaneComplements (m : ℕ) :
    (f3HyperplaneComplements m).card = 3 * ((3 ^ m - 1) / 2) := by
  rw [f3HyperplaneComplements_def, Finset.card_image_of_injOn (injOn_f3HyperplaneComplement m),
    card_f3AffineHyperplanes]

/-- Twice the number of affine-hyperplane complements in `Fin m → ZMod 3` equals
`3 * (3 ^ m - 1)`. -/
theorem two_mul_card_f3HyperplaneComplements (m : ℕ) :
    2 * (f3HyperplaneComplements m).card = 3 * (3 ^ m - 1) := by
  rw [f3HyperplaneComplements_def, Finset.card_image_of_injOn (injOn_f3HyperplaneComplement m),
    two_mul_card_f3AffineHyperplanes]

/-- Concrete benchmark: in dimension `1`, `Fin 1 → ZMod 3` has exactly `3` affine hyperplanes. -/
theorem card_f3AffineHyperplanes_one : (f3AffineHyperplanes 1).card = 3 := by
  rw [card_f3AffineHyperplanes]
  decide

private lemma card_filter_product {α β : Type*} (A : Finset α) (B : Finset β)
    (Q : α × β → Prop) [DecidablePred Q] :
    ((A ×ˢ B).filter Q).card = ∑ a ∈ A, (B.filter (fun b ↦ Q (a, b))).card := by
  simp only [Finset.card_filter, Finset.sum_product]

/-- Single-point avoidance count: for every `u : Fin m → ZMod 3`, exactly `3 ^ m - 1` affine
hyperplanes avoid `u`. -/
theorem card_filter_notMem_f3AffineHyperplanes {m : ℕ} (u : Fin m → ZMod 3) :
    ((f3AffineHyperplanes m).filter
      (fun H : AffineSubspace (ZMod 3) (Fin m → ZMod 3) ↦
        u ∉ (H : Set (Fin m → ZMod 3)))).card =
      3 ^ m - 1 := by
  have h := two_mul_card_filter_f3AffineHyperplanes m
    (fun H : AffineSubspace (ZMod 3) (Fin m → ZMod 3) ↦ u ∉ (H : Set (Fin m → ZMod 3)))
  rw [card_filter_product] at h
  have hinner : ∀ w ∈ Finset.univ.erase (0 : Fin m → ZMod 3),
      ((Finset.univ : Finset (ZMod 3)).filter
        (fun c ↦ u ∉ (f3LevelSubspace w c : Set (Fin m → ZMod 3)))).card = 2 := by
    intro w _
    have hset : (Finset.univ : Finset (ZMod 3)).filter
        (fun c ↦ u ∉ (f3LevelSubspace w c : Set (Fin m → ZMod 3))) =
        Finset.univ.erase (f3LinearForm w u) := by
      ext c
      simp [SetLike.mem_coe, mem_f3LevelSubspace_iff, eq_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at h
  omega

/-- Single-point membership count: for every `u : Fin m → ZMod 3`, exactly `3 ^ m - 1`
affine-hyperplane complements contain `u`. -/
theorem card_filter_mem_f3HyperplaneComplements {m : ℕ} (u : Fin m → ZMod 3) :
    ((f3HyperplaneComplements m).filter (fun B ↦ u ∈ B)).card = 3 ^ m - 1 := by
  have himg : (f3HyperplaneComplements m).filter (fun B ↦ u ∈ B) =
      ((f3AffineHyperplanes m).filter
        (fun H : AffineSubspace (ZMod 3) (Fin m → ZMod 3) ↦
          u ∉ (H : Set (Fin m → ZMod 3)))).image f3HyperplaneComplement := by
    ext B
    simp only [f3HyperplaneComplements_def, Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨H, hH, rfl⟩, hu⟩
      exact ⟨H, ⟨hH, (mem_f3HyperplaneComplement_iff H u).mp hu⟩, rfl⟩
    · rintro ⟨H, ⟨hH, hu⟩, rfl⟩
      exact ⟨⟨H, hH, rfl⟩, (mem_f3HyperplaneComplement_iff H u).mpr hu⟩
  rw [himg, Finset.card_image_of_injOn
    ((f3HyperplaneComplement_injective m).injOn), card_filter_notMem_f3AffineHyperplanes]

private lemma zmod3_card_avoid_two (a b : ZMod 3) :
    ((Finset.univ : Finset (ZMod 3)).filter (fun c ↦ c ≠ a ∧ c ≠ b)).card =
      if a = b then 2 else 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Distinct-pair avoidance count: for any `u v : Fin m → ZMod 3` with `u ≠ v`, exactly
`2 * 3 ^ (m - 1) - 1` affine hyperplanes avoid both `u` and `v`. -/
theorem card_filter_pair_notMem_f3AffineHyperplanes {m : ℕ} {u v : Fin m → ZMod 3}
    (huv : u ≠ v) :
    ((f3AffineHyperplanes m).filter
      (fun H : AffineSubspace (ZMod 3) (Fin m → ZMod 3) ↦
        u ∉ (H : Set (Fin m → ZMod 3)) ∧ v ∉ (H : Set (Fin m → ZMod 3)))).card =
      2 * 3 ^ (m - 1) - 1 := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp huv
  have hm : 1 ≤ m := Nat.zero_lt_of_lt i₀.isLt
  have h := two_mul_card_filter_f3AffineHyperplanes m
    (fun H : AffineSubspace (ZMod 3) (Fin m → ZMod 3) ↦
      u ∉ (H : Set (Fin m → ZMod 3)) ∧ v ∉ (H : Set (Fin m → ZMod 3)))
  let nonZeroVecs : Finset (Fin m → ZMod 3) := Finset.univ.erase 0
  rw [card_filter_product] at h
  have hsum_eq :
      (∑ w ∈ nonZeroVecs,
        ((Finset.univ : Finset (ZMod 3)).filter
          (fun c ↦ u ∉ (f3LevelSubspace w c : Set (Fin m → ZMod 3)) ∧
            v ∉ (f3LevelSubspace w c : Set (Fin m → ZMod 3)))).card) =
        ∑ w ∈ nonZeroVecs, if f3LinearForm w u = f3LinearForm w v then 2 else 1 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hfilt : (Finset.univ : Finset (ZMod 3)).filter
        (fun c ↦ u ∉ (f3LevelSubspace w c : Set (Fin m → ZMod 3)) ∧
          v ∉ (f3LevelSubspace w c : Set (Fin m → ZMod 3))) =
        (Finset.univ : Finset (ZMod 3)).filter
          (fun c ↦ c ≠ f3LinearForm w u ∧ c ≠ f3LinearForm w v) := by
      ext c
      simp [SetLike.mem_coe, mem_f3LevelSubspace_iff, eq_comm]
    rw [hfilt, zmod3_card_avoid_two]
  rw [hsum_eq] at h
  let sameSet := nonZeroVecs.filter (fun w ↦ f3LinearForm w u = f3LinearForm w v)
  let diffSet := nonZeroVecs.filter (fun w ↦ f3LinearForm w u ≠ f3LinearForm w v)
  have hsplit :
      (∑ w ∈ nonZeroVecs, if f3LinearForm w u = f3LinearForm w v then 2 else 1) =
        2 * sameSet.card + diffSet.card := by
    rw [← Finset.sum_filter_add_sum_filter_not nonZeroVecs
      (fun w ↦ f3LinearForm w u = f3LinearForm w v)]
    have hs₁ : (∑ w ∈ sameSet, if f3LinearForm w u = f3LinearForm w v then 2 else 1) =
        2 * sameSet.card := by
      have hc : ∀ w ∈ sameSet,
          (if f3LinearForm w u = f3LinearForm w v then 2 else 1) = 2 := by
        intro w hw
        have hEq := (Finset.mem_filter.mp hw).2
        simp [hEq]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hs₂ : (∑ w ∈ diffSet, if f3LinearForm w u = f3LinearForm w v then 2 else 1) =
        diffSet.card := by
      have hc : ∀ w ∈ diffSet,
          (if f3LinearForm w u = f3LinearForm w v then 2 else 1) = 1 := by
        intro w hw
        have hNe := (Finset.mem_filter.mp hw).2
        simp [hNe]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_one]
    exact congrArg₂ (· + ·) hs₁ hs₂
  have hsame_card : sameSet.card = 3 ^ (m - 1) - 1 := by
    have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hzero_set : sameSet =
        (Finset.univ.filter (fun w : Fin m → ZMod 3 ↦ f3LinearForm (u - v) w = 0)).erase 0 := by
      ext w
      have hsymm : f3LinearForm (u - v) w = f3LinearForm w u - f3LinearForm w v := by
        simp only [f3LinearForm_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      simp [sameSet, nonZeroVecs, hsymm, sub_eq_zero]
    have h0mem : (0 : Fin m → ZMod 3) ∈
        Finset.univ.filter (fun w : Fin m → ZMod 3 ↦ f3LinearForm (u - v) w = 0) := by
      simp [f3LinearForm_apply]
    rw [hzero_set, Finset.card_erase_of_mem h0mem, card_f3LevelSet hsub_ne 0]
  have htotal : sameSet.card + diffSet.card = 3 ^ m - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hpow_pos : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ 3 (by decide)
  rw [hsplit] at h
  omega

/-- Distinct-pair membership count: for any `u v : Fin m → ZMod 3` with `u ≠ v`, exactly
`2 * 3 ^ (m - 1) - 1` affine-hyperplane complements contain both `u` and `v`. -/
theorem card_filter_pair_mem_f3HyperplaneComplements {m : ℕ} {u v : Fin m → ZMod 3}
    (huv : u ≠ v) :
    ((f3HyperplaneComplements m).filter (fun B ↦ u ∈ B ∧ v ∈ B)).card =
      2 * 3 ^ (m - 1) - 1 := by
  have himg : (f3HyperplaneComplements m).filter (fun B ↦ u ∈ B ∧ v ∈ B) =
      ((f3AffineHyperplanes m).filter
        (fun H : AffineSubspace (ZMod 3) (Fin m → ZMod 3) ↦
          u ∉ (H : Set (Fin m → ZMod 3)) ∧
            v ∉ (H : Set (Fin m → ZMod 3)))).image f3HyperplaneComplement := by
    ext B
    simp only [f3HyperplaneComplements_def, Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨H, hH, rfl⟩, hu, hv⟩
      exact ⟨H, ⟨hH, (mem_f3HyperplaneComplement_iff H u).mp hu,
        (mem_f3HyperplaneComplement_iff H v).mp hv⟩, rfl⟩
    · rintro ⟨H, ⟨hH, hu, hv⟩, rfl⟩
      exact ⟨⟨H, hH, rfl⟩, (mem_f3HyperplaneComplement_iff H u).mpr hu,
        (mem_f3HyperplaneComplement_iff H v).mpr hv⟩
  rw [himg, Finset.card_image_of_injOn ((f3HyperplaneComplement_injective m).injOn),
    card_filter_pair_notMem_f3AffineHyperplanes huv]

end F3Hyperplanes

section

open SimpleGraph

/-! ### Part 2: Finite-Plane Line-Union Cayley Graph -/

section ThomasonArithmetic

/-- The ceiling line-count parameter `⌈2(q + 1) / 3⌉ = (2 * q + 4) / 3` from Thomason's finite
plane Cayley-graph construction. -/
def thomasonLineCount (q : ℕ) : ℕ :=
  (2 * q + 4) / 3

/-- Unfolding equation for `SimpleGraph.thomasonLineCount`. -/
theorem thomasonLineCount_def (q : ℕ) : thomasonLineCount q = (2 * q + 4) / 3 :=
  rfl

/-- Ceiling characterization of `thomasonLineCount`: `2 * (q + 1) ≤ 3 * m` holds if and only if
`thomasonLineCount q ≤ m`. -/
theorem two_mul_add_one_le_three_mul_iff (q m : ℕ) :
    2 * (q + 1) ≤ 3 * m ↔ thomasonLineCount q ≤ m := by
  rw [thomasonLineCount_def]
  omega

/-- Exact division-remainder identity for `3 * thomasonLineCount q`. -/
theorem three_mul_thomasonLineCount (q : ℕ) :
    3 * thomasonLineCount q = 2 * (q + 1) + (3 - (2 * (q + 1)) % 3) % 3 := by
  rw [thomasonLineCount_def]
  omega

/-- For every `q : ℕ`, `q < 2 * thomasonLineCount q`. -/
theorem lt_two_mul_thomasonLineCount (q : ℕ) : q < 2 * thomasonLineCount q := by
  rw [thomasonLineCount_def]
  omega

/-- For every `q : ℕ`, `2 * q + 2 ≤ 3 * thomasonLineCount q`. -/
theorem two_mul_add_two_le_three_mul_thomasonLineCount (q : ℕ) :
    2 * q + 2 ≤ 3 * thomasonLineCount q := by
  rw [thomasonLineCount_def]
  omega

/-- For every `q : ℕ`, `2 ≤ 3 * thomasonLineCount q - 2 * q`. -/
theorem two_le_three_mul_thomasonLineCount_sub (q : ℕ) :
    2 ≤ 3 * thomasonLineCount q - 2 * q := by
  rw [thomasonLineCount_def]
  omega

/-- For every `q : ℕ`, `3 * thomasonLineCount q - 2 * q ≤ 4`. -/
theorem three_mul_thomasonLineCount_sub_le_four (q : ℕ) :
    3 * thomasonLineCount q - 2 * q ≤ 4 := by
  rw [thomasonLineCount_def]
  omega

/-- For `5 ≤ q`, `thomasonLineCount q < q`. -/
theorem thomasonLineCount_lt {q : ℕ} (hq : 5 ≤ q) : thomasonLineCount q < q := by
  rw [thomasonLineCount_def]
  omega

/-- For `5 ≤ q`, `4 ≤ thomasonLineCount q`. -/
theorem four_le_thomasonLineCount {q : ℕ} (hq : 5 ≤ q) : 4 ≤ thomasonLineCount q := by
  rw [thomasonLineCount_def]
  omega

end ThomasonArithmetic

section PlaneAtomHelpers

variable {F : Type*} [Field F]

private def slopeLine (a : F) : Submodule F (F × F) :=
  Submodule.span F {(1, a)}

private def verticalLine : Submodule F (F × F) :=
  Submodule.span F {(0, 1)}

private lemma isAtom_slopeLine (a : F) : IsAtom (slopeLine a) :=
  nonzero_span_atom (1, a) (by simp)

private lemma isAtom_verticalLine : IsAtom (verticalLine (F := F)) :=
  nonzero_span_atom (0, 1) (by simp)

private lemma slopeLine_injective : Function.Injective (slopeLine (F := F)) := by
  intro a b hEq
  have hmem : ((1 : F), a) ∈ Submodule.span F {((1 : F), b)} := by
    change (1, a) ∈ slopeLine b
    rw [← hEq]
    exact Submodule.mem_span_singleton_self (1, a)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc1 : c = 1 := by simpa using (Prod.mk.inj hc).1
  simpa [hc1] using (Prod.mk.inj hc).2.symm

private lemma verticalLine_ne_slopeLine (a : F) : verticalLine (F := F) ≠ slopeLine a := by
  intro hEq
  have hmem : ((1 : F), a) ∈ Submodule.span F {((0 : F), (1 : F))} := by
    change (1, a) ∈ verticalLine
    rw [hEq]
    exact Submodule.mem_span_singleton_self (1, a)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h01 : (0 : F) = 1 := by simpa using (Prod.mk.inj hc).1
  exact zero_ne_one h01

private lemma isCompl_of_isAtom_plane {U W : Submodule F (F × F)} (hU : IsAtom U)
    (hW : IsAtom W) (hne : U ≠ W) : IsCompl U W := by
  refine ⟨hU.disjoint_of_ne hW hne, codisjoint_iff.mpr ?_⟩
  obtain ⟨⟨u₁, u₂⟩, hu_ne, rfl⟩ := (atom_iff_nonzero_span U).mp hU
  obtain ⟨⟨w₁, w₂⟩, hw_ne, rfl⟩ := (atom_iff_nonzero_span W).mp hW
  have hdet : u₁ * w₂ - u₂ * w₁ ≠ 0 := by
    intro h0
    have hmul : u₁ * w₂ = u₂ * w₁ := sub_eq_zero.mp h0
    apply hne
    have hw_in_u : (w₁, w₂) ∈ (F ∙ (u₁, u₂)) := by
      by_cases hu₁ : u₁ ≠ 0
      · rw [Submodule.mem_span_singleton]
        refine ⟨w₁ * u₁⁻¹, ?_⟩
        ext
        · simp [mul_assoc, inv_mul_cancel₀ hu₁]
        · simp only [Prod.smul_snd, smul_eq_mul]
          calc
            w₁ * u₁⁻¹ * u₂ = u₁⁻¹ * (u₂ * w₁) := by ring
            _ = u₁⁻¹ * (u₁ * w₂) := by rw [hmul]
            _ = w₂ := inv_mul_cancel_left₀ hu₁ w₂
      · push Not at hu₁
        have hu₂ : u₂ ≠ 0 := fun h2 ↦ hu_ne (Prod.ext hu₁ h2)
        rw [Submodule.mem_span_singleton]
        refine ⟨w₂ * u₂⁻¹, ?_⟩
        ext
        · simp only [Prod.smul_fst, smul_eq_mul, hu₁, mul_zero]
          have hw₁0 : u₂ * w₁ = 0 := by rw [← hmul, hu₁, zero_mul]
          exact ((mul_eq_zero.mp hw₁0).resolve_left hu₂).symm
        · simp [mul_assoc, inv_mul_cancel₀ hu₂]
    have hle : (F ∙ (w₁, w₂)) ≤ (F ∙ (u₁, u₂)) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hw_in_u
    exact ((hU.le_iff.mp hle).resolve_left hW.1).symm
  rw [Submodule.eq_top_iff']
  rintro ⟨x₁, x₂⟩
  let α : F := (x₁ * w₂ - x₂ * w₁) * (u₁ * w₂ - u₂ * w₁)⁻¹
  let β : F := (u₁ * x₂ - u₂ * x₁) * (u₁ * w₂ - u₂ * w₁)⁻¹
  refine Submodule.mem_sup.mpr ⟨α • (u₁, u₂), Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self _), β • (w₁, w₂),
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    calc
      α * u₁ + β * w₁ = x₁ * ((u₁ * w₂ - u₂ * w₁) * (u₁ * w₂ - u₂ * w₁)⁻¹) := by
        dsimp only [α, β]
        ring
      _ = x₁ * 1 := by rw [mul_inv_cancel₀ hdet]
      _ = x₁ := mul_one x₁
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc
      α * u₂ + β * w₂ = x₂ * ((u₁ * w₂ - u₂ * w₁) * (u₁ * w₂ - u₂ * w₁)⁻¹) := by
        dsimp only [α, β]
        ring
      _ = x₂ * 1 := by rw [mul_inv_cancel₀ hdet]
      _ = x₂ := mul_one x₂

end PlaneAtomHelpers

section PlaneLinesFinite

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F`, for every `s ≤ Fintype.card F + 1` there exists a `Finset` of `s`
distinct `1`-dimensional subspaces (submodule atoms) in `F × F`. -/
theorem exists_finset_isAtom_plane {s : ℕ} (hs : s ≤ Fintype.card F + 1) :
    ∃ L : Finset (Submodule F (F × F)), L.card = s ∧ ∀ U ∈ L, IsAtom U := by
  classical
  let allLines : Finset (Submodule F (F × F)) :=
    insert (verticalLine (F := F)) (Finset.univ.image (slopeLine (F := F)))
  have hnotMem : verticalLine (F := F) ∉ Finset.univ.image (slopeLine (F := F)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨a, ha⟩
    exact verticalLine_ne_slopeLine a ha.symm
  have hcard : allLines.card = Fintype.card F + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem,
      Finset.card_image_of_injective _ slopeLine_injective, Finset.card_univ, add_comm]
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hs)
  refine ⟨L, hLcard, fun U hU ↦ ?_⟩
  rcases Finset.mem_insert.mp (hLsub hU) with rfl | himg
  · exact isAtom_verticalLine
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp himg
    exact isAtom_slopeLine a

/-- Over a finite field `F` with `5 ≤ Fintype.card F`, there exists a family `L` of
`thomasonLineCount (Fintype.card F)` distinct `1`-dimensional subspaces of `F × F`. -/
theorem exists_thomasonLineFamily (hq : 5 ≤ Fintype.card F) :
    ∃ L : Finset (Submodule F (F × F)),
      L.card = thomasonLineCount (Fintype.card F) ∧ ∀ U ∈ L, IsAtom U := by
  have hlt := thomasonLineCount_lt hq
  exact exists_finset_isAtom_plane (by omega)

/-- The punctured union `⋃ U ∈ L, (U \ {0})` of a finite family `L` of subspaces of `F × F`, as a
`Finset (F × F)`. -/
noncomputable def puncturedLineUnion (L : Finset (Submodule F (F × F))) : Finset (F × F) :=
  (Set.toFinite {x : F × F | x ≠ 0 ∧ ∃ U ∈ L, x ∈ U}).toFinset

/-- Unfolding equation for `SimpleGraph.puncturedLineUnion`. -/
theorem puncturedLineUnion_def (L : Finset (Submodule F (F × F))) :
    puncturedLineUnion L = (Set.toFinite {x : F × F | x ≠ 0 ∧ ∃ U ∈ L, x ∈ U}).toFinset :=
  rfl

@[simp, grind =]
theorem mem_puncturedLineUnion_iff (L : Finset (Submodule F (F × F))) (x : F × F) :
    x ∈ puncturedLineUnion L ↔ x ≠ 0 ∧ ∃ U ∈ L, x ∈ U := by
  simp [puncturedLineUnion]

/-- The origin `0` never belongs to `puncturedLineUnion L`. -/
theorem zero_notMem_puncturedLineUnion (L : Finset (Submodule F (F × F))) :
    (0 : F × F) ∉ puncturedLineUnion L := by
  simp

/-- Symmetry of `puncturedLineUnion L` under negation. -/
theorem neg_mem_puncturedLineUnion_iff (L : Finset (Submodule F (F × F))) (x : F × F) :
    -x ∈ puncturedLineUnion L ↔ x ∈ puncturedLineUnion L := by
  simp only [mem_puncturedLineUnion_iff, neg_ne_zero]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;>
    rintro ⟨U, hUL, hxU⟩ <;>
    exact ⟨U, hUL, by simpa using U.neg_mem hxU⟩

private lemma card_punctured_atom {U : Submodule F (F × F)} (hU : IsAtom U) :
    (Set.toFinite {x : F × F | x ∈ U ∧ x ≠ 0}).toFinset.card = Fintype.card F - 1 := by
  classical
  obtain ⟨v, hv_ne, rfl⟩ := (atom_iff_nonzero_span U).mp hU
  have himg : (Set.toFinite {x : F × F | x ∈ (F ∙ v) ∧ x ≠ 0}).toFinset =
      (Finset.univ.erase (0 : F)).image (fun c : F ↦ c • v) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Submodule.mem_span_singleton,
      Finset.mem_image, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨c, rfl⟩, hx0⟩
      refine ⟨c, ?_, rfl⟩
      intro hc0
      exact hx0 (by simp [hc0])
    · rintro ⟨c, hc0, rfl⟩
      exact ⟨⟨c, rfl⟩, smul_ne_zero hc0 hv_ne⟩
  have hinj : Function.Injective (fun c : F ↦ c • v) := by
    intro c₁ c₂ hEq
    dsimp only at hEq
    have hsub : (c₁ - c₂) • v = 0 := by rw [sub_smul, hEq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
  rw [himg, Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma card_punctured_atom_avoid {U : Submodule F (F × F)} (hU : IsAtom U)
    {h : F × F} (hhU : h ∈ U) (hh0 : h ≠ 0) :
    (Set.toFinite {z : F × F | z ∈ U ∧ z ≠ 0 ∧ z - h ∈ U ∧ z - h ≠ 0}).toFinset.card =
      Fintype.card F - 2 := by
  classical
  have hset : (Set.toFinite {z : F × F | z ∈ U ∧ z ≠ 0 ∧ z - h ∈ U ∧ z - h ≠ 0}).toFinset =
      (Set.toFinite {z : F × F | z ∈ U ∧ z ≠ 0}).toFinset.erase h := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_erase, ne_eq, sub_ne_zero]
    refine ⟨fun ⟨hzU, hz0, _, hzh⟩ ↦ ⟨hzh, hzU, hz0⟩, fun ⟨hzh, hzU, hz0⟩ ↦ ?_⟩
    exact ⟨hzU, hz0, U.sub_mem hzU hhU, hzh⟩
  have hh_mem : h ∈ (Set.toFinite {z : F × F | z ∈ U ∧ z ≠ 0}).toFinset := by
    simp [hhU, hh0]
  rw [hset, Finset.card_erase_of_mem hh_mem, card_punctured_atom hU]
  omega

/-- For a finite family `L` of `1`-dimensional subspaces (atoms) of `F × F`, the punctured union
`puncturedLineUnion L` has cardinality `L.card * (Fintype.card F - 1)`. -/
theorem card_puncturedLineUnion {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) :
    (puncturedLineUnion L).card = L.card * (Fintype.card F - 1) := by
  classical
  let punct : Submodule F (F × F) → Finset (F × F) :=
    fun U ↦ (Set.toFinite {x : F × F | x ∈ U ∧ x ≠ 0}).toFinset
  have hunion : puncturedLineUnion L = L.biUnion punct := by
    ext x
    simp only [mem_puncturedLineUnion_iff, Finset.mem_biUnion, punct, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx0, U, hUL, hxU⟩ ↦ ⟨U, hUL, hxU, hx0⟩,
      fun ⟨U, hUL, hxU, hx0⟩ ↦ ⟨hx0, U, hUL, hxU⟩⟩
  have hdisj : (L : Set (Submodule F (F × F))).PairwiseDisjoint punct := by
    intro U₁ hU₁ U₂ hU₂ hne
    change Disjoint (punct U₁) (punct U₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hxU₁, hx0⟩ := (Set.Finite.mem_toFinset _).mp hx₁
    obtain ⟨hxU₂, _⟩ := (Set.Finite.mem_toFinset _).mp hx₂
    have hbot : x ∈ (⊥ : Submodule F (F × F)) :=
      ((hL U₁ hU₁).disjoint_of_ne (hL U₂ hU₂) hne).le_bot ⟨hxU₁, hxU₂⟩
    exact hx0 ((Submodule.mem_bot F).mp hbot)
  rw [hunion, Finset.card_biUnion hdisj]
  have hcards : ∀ U ∈ L, (punct U).card = Fintype.card F - 1 := fun U hU ↦
    card_punctured_atom (hL U hU)
  rw [Finset.sum_congr rfl hcards, Finset.sum_const, smul_eq_mul]

end PlaneLinesFinite

section PlaneCayleyGraph

variable {F : Type*} [Field F]

/-- The Cayley graph on `F × F` whose edges join distinct points `v₁ ≠ v₂` whose difference
`v₁ - v₂` lies in at least one subspace `U ∈ L`. -/
def planeLineCayleyGraph (L : Finset (Submodule F (F × F))) : SimpleGraph (F × F) where
  Adj v₁ v₂ := v₁ ≠ v₂ ∧ ∃ U ∈ L, v₁ - v₂ ∈ U
  symm := ⟨fun _ _ ⟨hne, U, hUL, hsub⟩ ↦ ⟨hne.symm, U, hUL, by simpa using U.neg_mem hsub⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding equation for `SimpleGraph.planeLineCayleyGraph`. -/
theorem planeLineCayleyGraph_def (L : Finset (Submodule F (F × F))) :
    planeLineCayleyGraph L =
      { Adj := fun v₁ v₂ ↦ v₁ ≠ v₂ ∧ ∃ U ∈ L, v₁ - v₂ ∈ U
        symm := ⟨fun _ _ ⟨hne, U, hUL, hsub⟩ ↦
          ⟨hne.symm, U, hUL, by simpa using U.neg_mem hsub⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

@[simp, grind =]
theorem planeLineCayleyGraph_adj (L : Finset (Submodule F (F × F))) (v₁ v₂ : F × F) :
    (planeLineCayleyGraph L).Adj v₁ v₂ ↔ v₁ ≠ v₂ ∧ ∃ U ∈ L, v₁ - v₂ ∈ U :=
  Iff.rfl

/-- Over a finite field `F`, two vertices `v₁` and `v₂` are adjacent in `planeLineCayleyGraph L`
if and only if `v₁ - v₂ ∈ puncturedLineUnion L`. -/
theorem planeLineCayleyGraph_adj_iff_sub_mem [Fintype F]
    (L : Finset (Submodule F (F × F))) (v₁ v₂ : F × F) :
    (planeLineCayleyGraph L).Adj v₁ v₂ ↔ v₁ - v₂ ∈ puncturedLineUnion L := by
  simp [sub_ne_zero]

/-- `planeLineCayleyGraph L` coincides with the additive Cayley graph `SimpleGraph.addCayley`
generated by `puncturedLineUnion L`. -/
theorem planeLineCayleyGraph_eq_addCayley [Fintype F] (L : Finset (Submodule F (F × F))) :
    planeLineCayleyGraph L = addCayley (puncturedLineUnion L : Set (F × F)) := by
  ext v₁ v₂
  rw [planeLineCayleyGraph_adj_iff_sub_mem, addCayley_adj]
  simp only [Finset.mem_coe]
  have hneg : -v₁ + v₂ = -(v₁ - v₂) := by abel
  have hneg' : -v₂ + v₁ = v₁ - v₂ := by abel
  rw [hneg, hneg', neg_mem_puncturedLineUnion_iff, or_self]
  refine ⟨fun hmem ↦ ⟨?_, hmem⟩, And.right⟩
  intro hEq
  subst hEq
  simp at hmem

/-- Computable decidability of adjacency in `planeLineCayleyGraph L` from `DecidableEq F`. -/
noncomputable instance instDecidableRelPlaneLineCayleyGraphAdj [Fintype F] [DecidableEq F]
    (L : Finset (Submodule F (F × F))) : DecidableRel (planeLineCayleyGraph L).Adj :=
  fun v₁ v₂ ↦ decidable_of_iff (v₁ - v₂ ∈ puncturedLineUnion L)
    (planeLineCayleyGraph_adj_iff_sub_mem L v₁ v₂).symm

end PlaneCayleyGraph

section OffDiagPairSolutions

private lemma card_pair_offDiag_solutions {F : Type*} [Field F] [Finite F]
    {U W : Submodule F (F × F)} (hU : IsAtom U) (hW : IsAtom W) (hne : U ≠ W) (h : F × F)
    [Decidable (h ∉ U ∧ h ∉ W)] :
    (Set.toFinite {z : F × F | z ∈ U ∧ z ≠ 0 ∧ z - h ∈ W ∧ z - h ≠ 0}).toFinset.card =
      if h ∉ U ∧ h ∉ W then 1 else 0 := by
  classical
  have hCompl := isCompl_of_isAtom_plane hU hW hne
  have htop : h ∈ U ⊔ W := hCompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
  obtain ⟨u₀, hu₀, w₀, hw₀, huv⟩ := Submodule.mem_sup.mp htop
  have huniq : ∀ z : F × F, z ∈ U ∧ z - h ∈ W ↔ z = u₀ := by
    intro z
    refine ⟨fun ⟨hzU, hzhW⟩ ↦ ?_, ?_⟩
    · have hdiffU : z - u₀ ∈ U := U.sub_mem hzU hu₀
      have hdiffW : z - u₀ ∈ W := by
        have heq : z - u₀ = w₀ + (z - h) := by
          rw [← huv]
          abel
        rw [heq]
        exact W.add_mem hw₀ hzhW
      have hbot : z - u₀ ∈ (⊥ : Submodule F (F × F)) := hCompl.disjoint.le_bot ⟨hdiffU, hdiffW⟩
      exact sub_eq_zero.mp ((Submodule.mem_bot F).mp hbot)
    · intro hzu₀
      rw [hzu₀]
      refine ⟨hu₀, ?_⟩
      have heq : u₀ - h = -w₀ := by
        rw [← huv]
        abel
      rw [heq]
      exact W.neg_mem hw₀
  split_ifs with hnotMem
  · obtain ⟨hhU, hhW⟩ := hnotMem
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      apply hhW
      rw [← huv, h0, zero_add]
      exact hw₀
    have hu₀_sub_ne : u₀ - h ≠ 0 := by
      intro h0
      apply hhU
      rw [← sub_eq_zero.mp h0]
      exact hu₀
    have hsingleton :
        (Set.toFinite {z : F × F | z ∈ U ∧ z ≠ 0 ∧ z - h ∈ W ∧ z - h ≠ 0}).toFinset = {u₀} := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      refine ⟨fun ⟨hzU, _, hzhW, _⟩ ↦ (huniq z).mp ⟨hzU, hzhW⟩, ?_⟩
      intro hzu₀
      rw [hzu₀]
      exact ⟨hu₀, hu₀_ne, ((huniq u₀).mpr rfl).2, hu₀_sub_ne⟩
    rw [hsingleton, Finset.card_singleton]
  · rw [Finset.card_eq_zero]
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    rintro ⟨hzU, hz0, hzhW, hzh0⟩
    have hzu₀ : z = u₀ := (huniq z).mp ⟨hzU, hzhW⟩
    subst z
    apply hnotMem
    refine ⟨fun hhU ↦ ?_, fun hhW ↦ ?_⟩
    · have hw₀U : w₀ ∈ U := by
        have heq : w₀ = h - u₀ := by rw [← huv]; abel
        rw [heq]
        exact U.sub_mem hhU hzU
      have hw₀0 : w₀ = 0 := (Submodule.mem_bot F).mp (hCompl.disjoint.le_bot ⟨hw₀U, hw₀⟩)
      apply hzh0
      rw [← huv, hw₀0, add_zero, sub_self]
    · have hzW : u₀ ∈ W := by
        have heq : u₀ = h - w₀ := by rw [← huv]; abel
        rw [heq]
        exact W.sub_mem hhW hw₀
      exact hz0 ((Submodule.mem_bot F).mp (hCompl.disjoint.le_bot ⟨hzU, hzW⟩))

end OffDiagPairSolutions

section CommonNeighbors

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Every vertex of `planeLineCayleyGraph L` has degree `L.card * (Fintype.card F - 1)` when `L`
consists of `1`-dimensional subspaces. -/
theorem degree_planeLineCayleyGraph {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) (v : F × F) :
    (planeLineCayleyGraph L).degree v = L.card * (Fintype.card F - 1) := by
  rw [← card_neighborFinset_eq_degree]
  have himg : (planeLineCayleyGraph L).neighborFinset v =
      (puncturedLineUnion L).image (fun z ↦ v - z) := by
    ext w
    simp only [mem_neighborFinset, planeLineCayleyGraph_adj_iff_sub_mem, Finset.mem_image]
    refine ⟨fun hw ↦ ⟨v - w, hw, sub_sub_self v w⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    simpa [sub_sub_cancel] using hz
  have hinj : Function.Injective (fun z : F × F ↦ v - z) := fun z₁ z₂ hEq ↦ by
    have h : -(z₁ : F × F) = -z₂ :=
      add_left_cancel (a := v) (by simpa [sub_eq_add_neg] using hEq)
    exact neg_inj.mp h
  rw [himg, Finset.card_image_of_injective _ hinj, card_puncturedLineUnion hL]

/-- For a family `L` of `1`-dimensional subspaces of `F × F`, `planeLineCayleyGraph L` is regular
of degree `L.card * (Fintype.card F - 1)`. -/
theorem isRegularOfDegree_planeLineCayleyGraph {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) :
    (planeLineCayleyGraph L).IsRegularOfDegree (L.card * (Fintype.card F - 1)) :=
  degree_planeLineCayleyGraph hL

/-- Common-neighbor count for `planeLineCayleyGraph L` over a family `L` of `1`-dimensional
subspaces in `F × F`: for distinct vertices `a ≠ b`, they share
`(L.card - 1) * (L.card - 2) + (Fintype.card F - 2)` neighbors if `a - b ∈ puncturedLineUnion L`,
and `L.card * (L.card - 1)` neighbors otherwise. -/
theorem card_commonNeighbors_planeLineCayleyGraph {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) {a b : F × F} (hab : a ≠ b) :
    ((planeLineCayleyGraph L).neighborFinset a ∩
        (planeLineCayleyGraph L).neighborFinset b).card =
      if a - b ∈ puncturedLineUnion L then
        (L.card - 1) * (L.card - 2) + (Fintype.card F - 2)
      else
        L.card * (L.card - 1) := by
  let h : F × F := a - b
  have hh0 : h ≠ 0 := sub_ne_zero.mpr hab
  let solSet : Finset (F × F) :=
    Finset.univ.filter (fun z : F × F ↦ z ∈ puncturedLineUnion L ∧ z - h ∈ puncturedLineUnion L)
  have hshift :
      ((planeLineCayleyGraph L).neighborFinset a ∩
        (planeLineCayleyGraph L).neighborFinset b).card = solSet.card := by
    have himg : ((planeLineCayleyGraph L).neighborFinset a ∩
        (planeLineCayleyGraph L).neighborFinset b) =
        solSet.image (fun z ↦ z + b) := by
      ext w
      simp only [Finset.mem_inter, mem_neighborFinset, planeLineCayleyGraph_adj_iff_sub_mem,
        Finset.mem_image, solSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨haw, hbw⟩ ↦ ?_, ?_⟩
      · refine ⟨w - b, ⟨?_, ?_⟩, sub_add_cancel w b⟩
        · rwa [← neg_mem_puncturedLineUnion_iff, neg_sub]
        · have heq : (w - b) - h = -(a - w) := by dsimp only [h]; abel
          rw [heq, neg_mem_puncturedLineUnion_iff]
          exact haw
      · rintro ⟨z, ⟨hz, hzh⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have heq : a - (z + b) = -(z - h) := by dsimp only [h]; abel
          rw [heq, neg_mem_puncturedLineUnion_iff]
          exact hzh
        · have heq : b - (z + b) = -z := by abel
          rw [heq, neg_mem_puncturedLineUnion_iff]
          exact hz
    rw [himg, Finset.card_image_of_injective _ (fun _ _ hEq ↦ add_right_cancel hEq)]
  rw [hshift]
  let pairSol : Submodule F (F × F) × Submodule F (F × F) → Finset (F × F) :=
    fun p ↦ (Set.toFinite {z : F × F | z ∈ p.1 ∧ z ≠ 0 ∧ z - h ∈ p.2 ∧ z - h ≠ 0}).toFinset
  have hcard_split :
      solSet.card = (∑ U ∈ L, (pairSol (U, U)).card) + ∑ p ∈ L.offDiag, (pairSol p).card := by
    classical
    have hbiUnion : solSet = (L ×ˢ L).biUnion pairSol := by
      ext z
      simp only [solSet, pairSol, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_puncturedLineUnion_iff, Finset.mem_biUnion, Finset.mem_product, Prod.exists,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hz0, U, hUL, hzU⟩, ⟨hzh0, W, hWL, hzhW⟩⟩
        exact ⟨U, W, ⟨hUL, hWL⟩, hzU, hz0, hzhW, hzh0⟩
      · rintro ⟨U, W, ⟨hUL, hWL⟩, hzU, hz0, hzhW, hzh0⟩
        exact ⟨⟨hz0, U, hUL, hzU⟩, ⟨hzh0, W, hWL, hzhW⟩⟩
    have hdisj : ((L ×ˢ L : Finset _) : Set _).PairwiseDisjoint pairSol := by
      rintro ⟨U₁, W₁⟩ hp₁ ⟨U₂, W₂⟩ hp₂ hne
      obtain ⟨hU₁, hW₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hU₂, hW₂⟩ := Finset.mem_product.mp hp₂
      change Disjoint (pairSol (U₁, W₁)) (pairSol (U₂, W₂))
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨hzU₁, hz0, hzhW₁, hzh0⟩ := (Set.Finite.mem_toFinset _).mp hz₁
      obtain ⟨hzU₂, _, hzhW₂, _⟩ := (Set.Finite.mem_toFinset _).mp hz₂
      apply hne
      have hUeq : U₁ = U₂ := by
        by_contra hUne
        have hbot := ((hL U₁ hU₁).disjoint_of_ne (hL U₂ hU₂) hUne).le_bot ⟨hzU₁, hzU₂⟩
        exact hz0 ((Submodule.mem_bot F).mp hbot)
      have hWeq : W₁ = W₂ := by
        by_contra hWne
        have hbot := ((hL W₁ hW₁).disjoint_of_ne (hL W₂ hW₂) hWne).le_bot ⟨hzhW₁, hzhW₂⟩
        exact hzh0 ((Submodule.mem_bot F).mp hbot)
      exact Prod.ext hUeq hWeq
    rw [hbiUnion, Finset.card_biUnion hdisj, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag L)]
    have hdiag_img : L.diag = L.image (fun U ↦ (U, U)) := by
      ext ⟨U, W⟩
      simp only [Finset.mem_diag, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hUL, hUW⟩ ↦ ⟨U, hUL, rfl, hUW⟩,
        fun ⟨V, hVL, hVU, hVW⟩ ↦ ⟨hVU ▸ hVL, hVU.symm.trans hVW⟩⟩
    rw [hdiag_img, Finset.sum_image (fun _ _ _ _ hEq ↦ (Prod.mk.inj hEq).1)]
  rw [hcard_split]
  split_ifs with hhD
  · classical
    obtain ⟨_, Ur, hUrL, hhUr⟩ := (mem_puncturedLineUnion_iff L h).mp hhD
    have huniqUr : ∀ U ∈ L, h ∈ U ↔ U = Ur := by
      intro U hUL
      refine ⟨fun hhU ↦ ?_, ?_⟩
      · by_contra hUne
        have hbot := ((hL U hUL).disjoint_of_ne (hL Ur hUrL) hUne).le_bot ⟨hhU, hhUr⟩
        exact hh0 ((Submodule.mem_bot F).mp hbot)
      · rintro rfl
        exact hhUr
    have hdiag : (∑ U ∈ L, (pairSol (U, U)).card) = Fintype.card F - 2 := by
      have hsingle : ∀ U ∈ L,
          (pairSol (U, U)).card = if U = Ur then Fintype.card F - 2 else 0 := by
        intro U hUL
        by_cases hUeq : U = Ur
        · subst hUeq
          simp only [↓reduceIte]
          exact card_punctured_atom_avoid (hL U hUL) hhUr hh0
        · have hhnotU : h ∉ U := fun hhU ↦ hUeq ((huniqUr U hUL).mp hhU)
          have hempty : pairSol (U, U) = ∅ := by
            ext z
            simp only [pairSol, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty,
              iff_false]
            rintro ⟨hzU, _, hzhU, _⟩
            have hhU : h ∈ U := by
              have heq : h = z - (z - h) := by abel
              rw [heq]
              exact U.sub_mem hzU hzhU
            exact hhnotU hhU
          simp [hUeq, hempty]
      rw [Finset.sum_congr rfl hsingle]
      simp [hUrL]
    have hoffDiag : (∑ p ∈ L.offDiag, (pairSol p).card) = (L.card - 1) * (L.card - 2) := by
      have hval : ∀ p ∈ L.offDiag,
          (pairSol p).card = if p ∈ (L.erase Ur).offDiag then 1 else 0 := by
        rintro ⟨U, W⟩ hp
        obtain ⟨hUL, hWL, hUW⟩ := Finset.mem_offDiag.mp hp
        rw [card_pair_offDiag_solutions (hL U hUL) (hL W hWL) hUW h]
        simp [Finset.mem_offDiag, Finset.mem_erase, hUL, hWL, hUW, huniqUr U hUL, huniqUr W hWL]
      have hsub : (L.erase Ur).offDiag ⊆ L.offDiag :=
        Finset.offDiag_mono (Finset.erase_subset Ur L)
      rw [Finset.sum_congr rfl hval, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
        Finset.card_erase_of_mem hUrL]
      have hc : L.card - 1 - 1 = L.card - 2 := rfl
      have hmul : (L.card - 1) * (L.card - 1) - (L.card - 1) = (L.card - 1) * (L.card - 2) := by
        calc
          (L.card - 1) * (L.card - 1) - (L.card - 1) =
              (L.card - 1) * (L.card - 1 - 1) := (Nat.mul_sub_one (L.card - 1) (L.card - 1)).symm
          _ = (L.card - 1) * (L.card - 2) := by rw [hc]
      exact hmul
    rw [hdiag, hoffDiag, add_comm]
  · classical
    have hhnot : ∀ U ∈ L, h ∉ U := fun U hUL hhU ↦
      hhD ((mem_puncturedLineUnion_iff L h).mpr ⟨hh0, U, hUL, hhU⟩)
    have hdiag : (∑ U ∈ L, (pairSol (U, U)).card) = 0 := by
      refine Finset.sum_eq_zero fun U hUL ↦ ?_
      rw [Finset.card_eq_zero]
      ext z
      simp only [pairSol, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty,
        iff_false]
      rintro ⟨hzU, _, hzhU, _⟩
      have hhU : h ∈ U := by
        have heq : h = z - (z - h) := by abel
        rw [heq]
        exact U.sub_mem hzU hzhU
      exact hhnot U hUL hhU
    have hoffDiag : (∑ p ∈ L.offDiag, (pairSol p).card) = L.card * (L.card - 1) := by
      have hval : ∀ p ∈ L.offDiag, (pairSol p).card = 1 := by
        rintro ⟨U, W⟩ hp
        obtain ⟨hUL, hWL, hUW⟩ := Finset.mem_offDiag.mp hp
        rw [card_pair_offDiag_solutions (hL U hUL) (hL W hWL) hUW h]
        have hcond : h ∉ U ∧ h ∉ W := ⟨hhnot U hUL, hhnot W hWL⟩
        simp [hcond]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card]
      exact (Nat.mul_sub_one L.card L.card).symm
    rw [hdiag, hoffDiag, zero_add]

/-- Equivalent `k_q + q - 2 * s_q` form of the common-neighbor count for `planeLineCayleyGraph L`:
for any family `L` of `1`-dimensional subspaces in `F × F` and distinct vertices `a ≠ b`, the
adjacent branch equals `L.card * (L.card - 1) + Fintype.card F - 2 * L.card`. -/
theorem card_commonNeighbors_planeLineCayleyGraph_eq {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) {a b : F × F} (hab : a ≠ b) :
    ((planeLineCayleyGraph L).neighborFinset a ∩
        (planeLineCayleyGraph L).neighborFinset b).card =
      if a - b ∈ puncturedLineUnion L then
        L.card * (L.card - 1) + Fintype.card F - 2 * L.card
      else
        L.card * (L.card - 1) := by
  rw [card_commonNeighbors_planeLineCayleyGraph hL hab]
  split_ifs with hhD
  · obtain ⟨_, U, hUL, _⟩ := (mem_puncturedLineUnion_iff L (a - b)).mp hhD
    have hs1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨U, hUL⟩
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rcases eq_or_lt_of_le hs1 with h1 | hs2
    · rw [← h1]
      omega
    · have halg : (L.card - 1) * (L.card - 2) + 2 * L.card = L.card * (L.card - 1) + 2 := by
        obtain ⟨t, ht⟩ : ∃ t, L.card = t + 2 := Nat.exists_eq_add_of_le' hs2
        rw [ht]
        simp only [Nat.add_sub_cancel]
        have hsub1 : t + 2 - 1 = t + 1 := by omega
        rw [hsub1]
        ring
      omega
  · rfl

/-- Specialization of the common-neighbor formula to a Thomason line family of size
`L.card = thomasonLineCount (Fintype.card F)` over a finite field `F`. -/
theorem card_commonNeighbors_thomason {L : Finset (Submodule F (F × F))}
    (hL : ∀ U ∈ L, IsAtom U) (hcard : L.card = thomasonLineCount (Fintype.card F))
    {a b : F × F} (hab : a ≠ b) :
    ((planeLineCayleyGraph L).neighborFinset a ∩
        (planeLineCayleyGraph L).neighborFinset b).card =
      if a - b ∈ puncturedLineUnion L then
        thomasonLineCount (Fintype.card F) * (thomasonLineCount (Fintype.card F) - 1) +
          Fintype.card F - 2 * thomasonLineCount (Fintype.card F)
      else
        thomasonLineCount (Fintype.card F) * (thomasonLineCount (Fintype.card F) - 1) := by
  rw [card_commonNeighbors_planeLineCayleyGraph_eq hL hab, hcard]

end CommonNeighbors

end

end Papers.arxiv_2608_02239
