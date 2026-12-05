module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Melodia, "Groupoid Homology and
   Classifying-Space Homology Are Not Isomorphic", arXiv:2602.13375 (v3),
   https://arxiv.org/abs/2602.13375v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Sets.Closeds
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.Topology.Compactness.NowhereLocallyConstant
import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Cantor Cylinder Basis, Clopen Partitions, and Cardinality Separation

This module formalizes the Cantor-space cylinder basis, cylinder dichotomy and clopen
partitions, resolution and level subgroups of `C(ℕ → Bool, ℤ)`, countability of `C(X, ℤ)`,
and the exact cardinality separation between `C(X, ℤ)` and `X →₀ ℤ` (using standard Lean
axioms) for the Cantor unit groupoid.

## Main declarations

- `isTopologicalBasis_wordCylinder`, `finCylinder`, `finCylinder_def`, `mem_finCylinder_iff`,
  `finCylinder_eq_wordCylinder`, `isClopen_finCylinder`, `finCylinder_nonempty`,
  `finCylinder_dichotomy`, `finCylinder_partition`: cylinder basis, prefix dichotomy, and
  level-`N` clopen partitions of `ℕ → Bool`.
- `isClopen_eq_biUnion_wordCylinder`, `isClopen_eq_biUnion_finCylinder`: finite cylinder
  decompositions of clopen subsets of `ℕ → Bool`.
- `lem_resolution`, `levelSubgroup`, `mem_levelSubgroup_iff`, `levelSubgroup_mono`,
  `iSup_levelSubgroup_eq_top`, `finCylinderIndicator`, `finCylinderIndicator_def`,
  `finCylinderIndicator_apply`, `levelSubgroupEvalEquiv`, `levelSubgroupEvalEquiv_apply`,
  `levelSubgroupEvalEquiv_apply_of_mem`, `levelSubgroupEvalEquiv_symm_coe`,
  `levelSubgroupEvalEquiv_symm_apply`, `countable_levelSubgroup`, `lem_countable`: uniform
  resolution, level subgroups `R_N`, indicator-sum inverse to `E_N`, and `#C(ℕ → Bool, ℤ) = ℵ₀`.
- `countable_clopens_nat_bool`, `countable_continuous_int_of_compact_secondCountable`,
  `countable_continuous_nat_bool_int`, `countable_continuous_cantorSet_int`,
  `mk_continuous_nat_bool_int`, `mk_continuous_cantorSet_int`, `mk_continuous_brouwerCantor_int`:
  countability and `ℵ₀` cardinality of `C(X, ℤ)`.
- `continuum_le_mk_finsupp_int_of_continuum_le_mk`, `continuum_le_mk_finsupp_int_nat_bool`,
  `mk_finsupp_int_of_mk_eq_continuum`, `mk_finsupp_int_nat_bool`, `mk_finsupp_int_cantorSet`,
  `mk_finsupp_int_brouwerCantor`, `isEmpty_equiv_continuous_finsupp_int`,
  `isEmpty_addEquiv_continuous_finsupp_int`, `isEmpty_addCommGrpIso_continuous_finsupp_int`,
  `isEmpty_addCommGrpIso_continuous_nat_bool_finsupp`,
  `isEmpty_addCommGrpIso_continuous_cantorSet_finsupp`,
  `isEmpty_addCommGrpIso_continuous_brouwerCantor_finsupp`: continuum cardinality of `X →₀ ℤ`
  and non-existence of bijections and isomorphisms with `C(X, ℤ)` (in `Papers.arxiv_2602_13375`).

## Source correspondence

- Source file: `melodia-groupoid-homology-arxiv.tex`
  (`arXiv:2602.13375v3`)
  - `\label{sec:moore}` (lines 554--560): `isTopologicalBasis_wordCylinder`, `finCylinder*`,
    `isClopen_finCylinder`, `isClopen_eq_biUnion_wordCylinder`, `isClopen_eq_biUnion_finCylinder`.
  - `\label{sec:cardinality}` (lines 919--996):
    - `\eqref{eq:cylinder-dichotomy}` (lines 927--936): `finCylinder_nonempty`,
      `finCylinder_dichotomy`, `finCylinder_partition`.
    - `\label{lem:resolution}` (lines 938--956): `lem_resolution`.
    - `\eqref{eq:RN}`--`\eqref{eq:RN-inverse}` (lines 963--977): `levelSubgroup`,
      `mem_levelSubgroup_iff`, `levelSubgroup_mono`, `iSup_levelSubgroup_eq_top`,
      `finCylinderIndicator*`, `levelSubgroupEvalEquiv*`, `countable_levelSubgroup`.
    - `\label{lem:countable}` (lines 958--983): `lem_countable`, `countable_*`,
      `mk_continuous_nat_bool_int`, `mk_continuous_cantorSet_int`,
      `mk_continuous_brouwerCantor_int`.
    - `\eqref{eq:card-lower}`, `\eqref{eq:noniso}`, `\label{prop:main}` (lines 153--166, 920--924,
      985--990): `continuum_le_mk_finsupp_int_*`, `mk_finsupp_int_*`, `isEmpty_*`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_13375

open Cardinal Set Topology

/-! ### Cantor cylinders and topological basis -/

/-- The family of word cylinders forms a topological basis of Cantor space `ℕ → Bool`. -/
theorem isTopologicalBasis_wordCylinder :
    TopologicalSpace.IsTopologicalBasis
      (Set.range (PiNat.wordCylinder : List Bool → Set (ℕ → Bool))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact PiNat.isOpen_wordCylinder w
  · intro x U hxU hUo
    obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hUo x hxU
    let N : ℕ := I.sup Nat.succ
    let w : List Bool := List.ofFn fun i : Fin N ↦ x i
    refine ⟨PiNat.wordCylinder w, ⟨w, rfl⟩, ?_, ?_⟩
    · rw [PiNat.mem_wordCylinder_iff]
      intro i hi
      simp [w]
    · intro y hy
      refine hIU fun i hiI ↦ ?_
      have hiN : i < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup hiI)
      have hlen : i < w.length := by simpa [w] using hiN
      have hyi : y i = w[i] := PiNat.mem_wordCylinder_iff.mp hy i hlen
      have hwi : w[i] = x i := by simp [w]
      rw [hyi, hwi]
      exact (hu i hiI).2

/-- The cylinder set in `ℕ → Bool` determined by a finite binary word `ε : Fin n → Bool`. -/
@[expose] def finCylinder (n : ℕ) (ε : Fin n → Bool) : Set (ℕ → Bool) :=
  {x | ∀ i : Fin n, x i = ε i}

/-- Definitional unfolding of `finCylinder`. -/
theorem finCylinder_def (n : ℕ) (ε : Fin n → Bool) :
    finCylinder n ε = {x | ∀ i : Fin n, x i = ε i} :=
  rfl

/-- Membership characterization for `finCylinder`. -/
@[simp, grind =]
theorem mem_finCylinder_iff {n : ℕ} {ε : Fin n → Bool} {x : ℕ → Bool} :
    x ∈ finCylinder n ε ↔ ∀ i : Fin n, x i = ε i :=
  Iff.rfl

/-- A finite-length cylinder agrees with the word cylinder of `List.ofFn ε`. -/
theorem finCylinder_eq_wordCylinder (n : ℕ) (ε : Fin n → Bool) :
    finCylinder n ε = PiNat.wordCylinder (List.ofFn ε) := by
  ext x
  simp only [mem_finCylinder_iff, PiNat.mem_wordCylinder_iff, List.length_ofFn, List.getElem_ofFn]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- Every finite-length cylinder in `ℕ → Bool` is clopen. -/
theorem isClopen_finCylinder (n : ℕ) (ε : Fin n → Bool) : IsClopen (finCylinder n ε) :=
  finCylinder_eq_wordCylinder n ε ▸ PiNat.isClopen_wordCylinder (List.ofFn ε)

/-- Every finite-length cylinder in `ℕ → Bool` is nonempty. -/
theorem finCylinder_nonempty (n : ℕ) (ε : Fin n → Bool) : (finCylinder n ε).Nonempty :=
  ⟨fun k ↦ if h : k < n then ε ⟨k, h⟩ else false,
    fun i ↦ by dsimp only; split_ifs with h <;> first | rfl | exact absurd i.isLt h⟩

/-- Cylinder prefix dichotomy (`\eqref{eq:cylinder-dichotomy}`): for `m ≤ n`, `finCylinder m ε`
meets `finCylinder n ε'` if and only if `ε` is a prefix of `ε'`, in which case
`finCylinder n ε' ⊆ finCylinder m ε`. -/
theorem finCylinder_dichotomy {m n : ℕ} (hmn : m ≤ n) (ε : Fin m → Bool)
    (ε' : Fin n → Bool) :
    ((finCylinder m ε ∩ finCylinder n ε').Nonempty ↔
        ∀ i : Fin m, ε i = ε' (Fin.castLE hmn i)) ∧
      ((∀ i : Fin m, ε i = ε' (Fin.castLE hmn i)) → finCylinder n ε' ⊆ finCylinder m ε) := by
  have hsub :
      (∀ i : Fin m, ε i = ε' (Fin.castLE hmn i)) → finCylinder n ε' ⊆ finCylinder m ε := by
    intro hpref x hx i
    have hxi : x (Fin.castLE hmn i) = ε' (Fin.castLE hmn i) := hx (Fin.castLE hmn i)
    simpa only [Fin.val_castLE, ← hpref i] using hxi
  refine ⟨⟨?_, ?_⟩, hsub⟩
  · rintro ⟨x, hxm, hxn⟩ i
    have h1 : x i = ε i := hxm i
    have h2 : x (Fin.castLE hmn i) = ε' (Fin.castLE hmn i) := hxn (Fin.castLE hmn i)
    simpa only [Fin.val_castLE, h1] using h2
  · intro hpref
    obtain ⟨x, hx⟩ := finCylinder_nonempty n ε'
    exact ⟨x, hsub hpref hx, hx⟩

/-- For every level `N : ℕ`, the level-`N` cylinders form a pairwise disjoint cover of `ℕ → Bool`.
-/
theorem finCylinder_partition (N : ℕ) :
    (⋃ ε : Fin N → Bool, finCylinder N ε) = Set.univ ∧
      Pairwise (Function.onFun Disjoint (finCylinder N)) := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨fun i ↦ x i, fun _ ↦ rfl⟩,
    fun ε ε' hne ↦ Set.disjoint_left.mpr fun x hx hx' ↦ hne ?_⟩
  funext i
  exact (hx i).symm.trans (hx' i)

/-! ### Clopen subsets as finite unions of cylinders -/

/-- Every clopen subset of `ℕ → Bool` is a finite union of word cylinders. -/
theorem isClopen_eq_biUnion_wordCylinder {U : Set (ℕ → Bool)} (hU : IsClopen U) :
    ∃ s : Finset (List Bool), U = ⋃ w ∈ s, PiNat.wordCylinder w := by
  classical
  have hcov : U ⊆ ⋃ w : {w : List Bool // PiNat.wordCylinder w ⊆ U}, PiNat.wordCylinder w.1 := by
    intro x hx
    obtain ⟨_, ⟨w, rfl⟩, hxw, hwU⟩ :=
      isTopologicalBasis_wordCylinder.exists_subset_of_mem_open hx hU.isOpen
    exact mem_iUnion.mpr ⟨⟨w, hwU⟩, hxw⟩
  obtain ⟨t, ht⟩ := hU.isClosed.isCompact.elim_finite_subcover
    (fun w : {w : List Bool // PiNat.wordCylinder w ⊆ U} ↦ PiNat.wordCylinder w.1)
    (fun w ↦ PiNat.isOpen_wordCylinder w.1) hcov
  refine ⟨t.image Subtype.val, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨w, hwt, hxw⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨w.1, Finset.mem_image_of_mem Subtype.val hwt, hxw⟩
  · refine iUnion₂_subset fun w hw ↦ ?_
    obtain ⟨⟨w', hw'⟩, _, rfl⟩ := Finset.mem_image.mp hw
    exact hw'

/-- Every clopen subset of `ℕ → Bool` is a finite union of finite-length cylinders. -/
theorem isClopen_eq_biUnion_finCylinder {U : Set (ℕ → Bool)} (hU : IsClopen U) :
    ∃ s : Finset (Σ n : ℕ, Fin n → Bool), U = ⋃ p ∈ s, finCylinder p.1 p.2 := by
  classical
  obtain ⟨s, rfl⟩ := isClopen_eq_biUnion_wordCylinder hU
  let toFin : List Bool → Σ n : ℕ, Fin n → Bool := fun w ↦ ⟨w.length, fun i ↦ w[i]⟩
  have hcyl (w : List Bool) : finCylinder (toFin w).1 (toFin w).2 = PiNat.wordCylinder w := by
    have hof : List.ofFn (fun i : Fin w.length ↦ w[i]) = w :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    change finCylinder w.length (fun i : Fin w.length ↦ w[i]) = PiNat.wordCylinder w
    rw [finCylinder_eq_wordCylinder, hof]
  refine ⟨s.image toFin, ?_⟩
  ext x
  simp only [mem_iUnion, exists_prop, Finset.mem_image]
  constructor
  · rintro ⟨w, hws, hxw⟩
    exact ⟨toFin w, ⟨w, hws, rfl⟩, (hcyl w).symm ▸ hxw⟩
  · rintro ⟨p, ⟨w, hws, rfl⟩, hxp⟩
    exact ⟨w, hws, hcyl w ▸ hxp⟩

/-! ### Resolution, level subgroups, and countability of `C(X, ℤ)` -/

/-- Uniform cylinder resolution: every continuous function
`f : C(ℕ → Bool, ℤ)` is constant on each level-`N` cylinder for some `N : ℕ`. -/
theorem lem_resolution (f : C(ℕ → Bool, ℤ)) :
    ∃ N : ℕ, ∀ ε : Fin N → Bool, ∀ x ∈ finCylinder N ε, ∀ y ∈ finCylinder N ε, f x = f y := by
  classical
  have hloc : ∀ x : ℕ → Bool, ∃ n : ℕ, ∃ ε : Fin n → Bool,
      x ∈ finCylinder n ε ∧ ∀ y ∈ finCylinder n ε, f y = f x := by
    intro x
    have hopen : IsOpen (f ⁻¹' {f x}) := (isOpen_discrete {f x}).preimage f.continuous
    obtain ⟨_, ⟨w, rfl⟩, hxw, hwsub⟩ :=
      isTopologicalBasis_wordCylinder.exists_subset_of_mem_open (Set.mem_preimage.mpr rfl) hopen
    refine ⟨w.length, fun i ↦ w[i], ?_, ?_⟩
    · intro i
      exact PiNat.mem_wordCylinder_iff.mp hxw i.1 i.2
    · intro y hy
      have hyw : y ∈ PiNat.wordCylinder w := by
        rw [PiNat.mem_wordCylinder_iff]
        intro i hi
        exact hy ⟨i, hi⟩
      exact Set.mem_singleton_iff.mp (hwsub hyw)
  choose n ε hxmem hconst using hloc
  have hcov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ x : ℕ → Bool, finCylinder (n x) (ε x) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxmem x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ finCylinder (n x) (ε x)) (fun x ↦ (isClopen_finCylinder (n x) (ε x)).isOpen) hcov
  refine ⟨s.sup n, fun ε' x hx y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := finCylinder_nonempty (s.sup n) ε'
  obtain ⟨x₀, hx₀, hzx₀⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  have hle : n x₀ ≤ s.sup n := Finset.le_sup hx₀
  have hpref : ∀ i : Fin (n x₀), ε x₀ i = ε' (Fin.castLE hle i) :=
    (finCylinder_dichotomy hle (ε x₀) ε').1.mp ⟨z, hzx₀, hz⟩
  have hsub : finCylinder (s.sup n) ε' ⊆ finCylinder (n x₀) (ε x₀) :=
    (finCylinder_dichotomy hle (ε x₀) ε').2 hpref
  exact (hconst x₀ x (hsub hx)).trans (hconst x₀ y (hsub hy)).symm

/-- The subgroup `R_N` (`\eqref{eq:RN}`) of continuous integer-valued functions on `ℕ → Bool`
that are constant on every level-`N` cylinder. -/
def levelSubgroup (N : ℕ) : AddSubgroup C(ℕ → Bool, ℤ) where
  carrier := {f | ∀ ε : Fin N → Bool, ∀ x ∈ finCylinder N ε, ∀ y ∈ finCylinder N ε, f x = f y}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' hf hg ε x hx y hy := by
    simp only [ContinuousMap.add_apply, hf ε x hx y hy, hg ε x hx y hy]
  neg_mem' hf ε x hx y hy := by
    simp only [ContinuousMap.neg_apply, hf ε x hx y hy]

/-- Membership characterization for `levelSubgroup`. -/
@[simp]
theorem mem_levelSubgroup_iff {N : ℕ} {f : C(ℕ → Bool, ℤ)} :
    f ∈ levelSubgroup N ↔
      ∀ ε : Fin N → Bool, ∀ x ∈ finCylinder N ε, ∀ y ∈ finCylinder N ε, f x = f y :=
  Iff.rfl

/-- Refinement inclusion `R_N ≤ R_{N + 1}` between consecutive level subgroups. -/
theorem levelSubgroup_mono (N : ℕ) : levelSubgroup N ≤ levelSubgroup (N + 1) := by
  intro f hf ε' x hx y hy
  let ε : Fin N → Bool := fun i ↦ ε' (Fin.castLE (Nat.le_succ N) i)
  have hsub : finCylinder (N + 1) ε' ⊆ finCylinder N ε :=
    (finCylinder_dichotomy (Nat.le_succ N) ε ε').2 fun _ ↦ rfl
  exact hf ε x (hsub hx) y (hsub hy)

/-- The level subgroups `R_N` exhaust `C(ℕ → Bool, ℤ)`. -/
theorem iSup_levelSubgroup_eq_top : ⨆ N : ℕ, levelSubgroup N = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨N, hN⟩ := lem_resolution f
  exact le_iSup levelSubgroup N hN

/-- The continuous indicator function `1_{[ε]}` of the clopen cylinder `finCylinder N ε`. -/
@[expose] def finCylinderIndicator (N : ℕ) (ε : Fin N → Bool) : C(ℕ → Bool, ℤ) where
  toFun x := if ∀ i : Fin N, x i = ε i then 1 else 0
  continuous_toFun := by
    refine Continuous.if (fun x hx ↦ ?_) continuous_const continuous_const
    have hfr : frontier {x : ℕ → Bool | ∀ i : Fin N, x i = ε i} = ∅ :=
      (isClopen_finCylinder N ε).frontier_eq
    rw [hfr] at hx
    exact False.elim hx

/-- Definitional unfolding of `finCylinderIndicator`. -/
theorem finCylinderIndicator_def (N : ℕ) (ε : Fin N → Bool) :
    (finCylinderIndicator N ε : (ℕ → Bool) → ℤ) =
      fun x ↦ if ∀ i : Fin N, x i = ε i then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `finCylinderIndicator`. -/
@[simp]
theorem finCylinderIndicator_apply (N : ℕ) (ε : Fin N → Bool) (x : ℕ → Bool) :
    finCylinderIndicator N ε x = if ∀ i : Fin N, x i = ε i then 1 else 0 :=
  rfl

private theorem pad_mem_finCylinder {N : ℕ} (ε : Fin N → Bool) :
    (fun k ↦ if h : k < N then ε ⟨k, h⟩ else false) ∈ finCylinder N ε :=
  fun i ↦ by dsimp only; split_ifs with h <;> first | rfl | exact absurd i.isLt h

private theorem eval_finCylinderIndicatorSum (N : ℕ) (g : (Fin N → Bool) → ℤ)
    (x : ℕ → Bool) :
    (∑ ε : Fin N → Bool, g ε • finCylinderIndicator N ε) x = g (fun i ↦ x i) := by
  let ε₀ : Fin N → Bool := fun i ↦ x i
  rw [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single ε₀]
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, finCylinderIndicator_apply]
    split_ifs with h
    · exact mul_one _
    · exact False.elim (h fun _ ↦ rfl)
  · intro ε' _ hne
    simp only [ContinuousMap.smul_apply, smul_eq_mul, finCylinderIndicator_apply]
    split_ifs with h
    · exact False.elim (hne (funext fun i ↦ (h i).symm))
    · exact mul_zero _
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ ε₀))

/-- Evaluation isomorphism `E_N : R_N ≃+ ((Fin N → Bool) → ℤ)` (`\eqref{eq:RN-inverse}`), whose
inverse sends `g` to `∑ ε, g ε • finCylinderIndicator N ε`. -/
def levelSubgroupEvalEquiv (N : ℕ) : levelSubgroup N ≃+ ((Fin N → Bool) → ℤ) where
  toFun f ε := f.1 (fun k ↦ if h : k < N then ε ⟨k, h⟩ else false)
  invFun g :=
    ⟨∑ ε : Fin N → Bool, g ε • finCylinderIndicator N ε, fun ε x hx y hy ↦ by
      rw [eval_finCylinderIndicatorSum, eval_finCylinderIndicatorSum]
      exact congrArg g (funext fun i ↦ (hx i).trans (hy i).symm)⟩
  left_inv f := by
    ext x
    let ε₀ : Fin N → Bool := fun i ↦ x i
    rw [eval_finCylinderIndicatorSum]
    exact f.2 ε₀ _ (pad_mem_finCylinder ε₀) x fun _ ↦ rfl
  right_inv g := by
    funext ε
    dsimp only
    rw [eval_finCylinderIndicatorSum]
    refine congrArg g (funext fun i ↦ ?_)
    split_ifs with h
    · rfl
    · exact absurd i.isLt h
  map_add' _ _ := rfl

/-- Evaluation of `levelSubgroupEvalEquiv` at `f` and `ε`. -/
@[simp]
theorem levelSubgroupEvalEquiv_apply (N : ℕ) (f : levelSubgroup N) (ε : Fin N → Bool) :
    levelSubgroupEvalEquiv N f ε = f.1 (fun k ↦ if h : k < N then ε ⟨k, h⟩ else false) := by
  rfl

/-- `levelSubgroupEvalEquiv N f ε` agrees with `f.1 x` for any `x ∈ finCylinder N ε`. -/
theorem levelSubgroupEvalEquiv_apply_of_mem {N : ℕ} (f : levelSubgroup N) {ε : Fin N → Bool}
    {x : ℕ → Bool} (hx : x ∈ finCylinder N ε) :
    levelSubgroupEvalEquiv N f ε = f.1 x :=
  (levelSubgroupEvalEquiv_apply N f ε).trans (f.2 ε _ (pad_mem_finCylinder ε) x hx)

/-- Explicit formula `\eqref{eq:RN-inverse}` for `(levelSubgroupEvalEquiv N).symm` as a finite sum
of cylinder indicators. -/
theorem levelSubgroupEvalEquiv_symm_coe (N : ℕ) (g : (Fin N → Bool) → ℤ) :
    ((levelSubgroupEvalEquiv N).symm g : C(ℕ → Bool, ℤ)) =
      ∑ ε : Fin N → Bool, g ε • finCylinderIndicator N ε := by
  rfl

/-- Pointwise evaluation of `(levelSubgroupEvalEquiv N).symm g`. -/
@[simp]
theorem levelSubgroupEvalEquiv_symm_apply (N : ℕ) (g : (Fin N → Bool) → ℤ) (x : ℕ → Bool) :
    ((levelSubgroupEvalEquiv N).symm g : C(ℕ → Bool, ℤ)) x = g (fun i ↦ x i) := by
  rw [levelSubgroupEvalEquiv_symm_coe, eval_finCylinderIndicatorSum]

/-- Each level subgroup `levelSubgroup N` is countable. -/
theorem countable_levelSubgroup (N : ℕ) : Countable (levelSubgroup N) :=
  (levelSubgroupEvalEquiv N).toEquiv.countable_iff.mpr inferInstance

/-- Countable infinity of `C(ℕ → Bool, ℤ)`, proved by exhausting
`C(ℕ → Bool, ℤ)` by the countable subgroups `levelSubgroup N` and embedding `ℤ` as constant
functions. -/
theorem lem_countable :
    Countable C(ℕ → Bool, ℤ) ∧ Infinite C(ℕ → Bool, ℤ) ∧ #C(ℕ → Bool, ℤ) = ℵ₀ := by
  have hdir : Directed (· ≤ ·) levelSubgroup :=
    (monotone_nat_of_le_succ levelSubgroup_mono).directed_le
  have huniv :
      (Set.univ : Set C(ℕ → Bool, ℤ)) = ⋃ N : ℕ, (levelSubgroup N : Set C(ℕ → Bool, ℤ)) := by
    rw [← AddSubgroup.coe_iSup_of_directed hdir, iSup_levelSubgroup_eq_top, AddSubgroup.coe_top]
  have hcount : Countable C(ℕ → Bool, ℤ) := by
    rw [← Set.countable_univ_iff, huniv]
    exact Set.countable_iUnion fun N ↦ Set.countable_coe_iff.mpr (countable_levelSubgroup N)
  have hinj : Function.Injective (ContinuousMap.const (ℕ → Bool) : ℤ → C(ℕ → Bool, ℤ)) :=
    fun a b h ↦ by simpa using DFunLike.congr_fun h (fun _ ↦ false)
  have hinf : Infinite C(ℕ → Bool, ℤ) := Infinite.of_injective _ hinj
  exact ⟨hcount, hinf, Cardinal.mk_eq_aleph0 C(ℕ → Bool, ℤ)⟩

/-- Cantor space `ℕ → Bool` has only countably many clopen subsets. -/
theorem countable_clopens_nat_bool : Countable (TopologicalSpace.Clopens (ℕ → Bool)) := by
  classical
  choose f hf using fun U : TopologicalSpace.Clopens (ℕ → Bool) ↦
    isClopen_eq_biUnion_wordCylinder U.isClopen
  have hinj : Function.Injective f := by
    intro U V hUV
    ext1
    rw [hf U, hf V, hUV]
  exact hinj.countable

/-- On any compact second-countable topological space `X`, the space `C(X, ℤ)` of continuous
integer-valued functions is countable. -/
theorem countable_continuous_int_of_compact_secondCountable (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] : Countable C(X, ℤ) := by
  classical
  have hclop : Countable (TopologicalSpace.Clopens X) :=
    TopologicalSpace.countable_clopens_of_compact_secondCountable X
  let pre (f : C(X, ℤ)) (c : ℤ) : TopologicalSpace.Clopens X :=
    ⟨f ⁻¹' {c}, ⟨isClosed_singleton.preimage f.continuous,
      (isOpen_discrete {c}).preimage f.continuous⟩⟩
  let Φ (f : C(X, ℤ)) : Finset (ℤ × TopologicalSpace.Clopens X) :=
    (isCompact_range f.continuous).finite_of_discrete.toFinset.image fun c ↦ (c, pre f c)
  have hΦ : Function.Injective Φ := by
    intro f g hfg
    ext x
    have hc : f x ∈ (isCompact_range f.continuous).finite_of_discrete.toFinset := by
      simp
    have hmemf : (f x, pre f (f x)) ∈ Φ f := Finset.mem_image_of_mem _ hc
    have hmemg : (f x, pre f (f x)) ∈ Φ g := hfg ▸ hmemf
    obtain ⟨c, _, hpair⟩ := Finset.mem_image.mp hmemg
    obtain ⟨hcx, hpre⟩ := Prod.mk.inj hpair
    have hxpre : x ∈ (pre g c : Set X) := by
      rw [hpre]
      exact rfl
    exact (hxpre.trans hcx).symm
  exact hΦ.countable

/-- The space `C(ℕ → Bool, ℤ)` of continuous integer-valued functions on `ℕ → Bool` is
countable. -/
theorem countable_continuous_nat_bool_int : Countable C(ℕ → Bool, ℤ) :=
  countable_continuous_int_of_compact_secondCountable (ℕ → Bool)

/-- The space `C(cantorSet, ℤ)` of continuous integer-valued functions on the ternary Cantor set
is countable. -/
theorem countable_continuous_cantorSet_int : Countable C(cantorSet, ℤ) := by
  have hcomp : CompactSpace cantorSet := cantorSetHomeomorphNatToBool.symm.compactSpace
  exact countable_continuous_int_of_compact_secondCountable cantorSet

/-- The cardinality of `C(ℕ → Bool, ℤ)` equals `ℵ₀`. -/
theorem mk_continuous_nat_bool_int : #C(ℕ → Bool, ℤ) = ℵ₀ :=
  lem_countable.2.2

/-- The cardinality of `C(cantorSet, ℤ)` equals `ℵ₀`. -/
theorem mk_continuous_cantorSet_int : #C(cantorSet, ℤ) = ℵ₀ := by
  let e : C(cantorSet, ℤ) ≃ C(ℕ → Bool, ℤ) :=
    { toFun := fun f ↦ ⟨f ∘ cantorSetHomeomorphNatToBool.symm,
        f.continuous.comp cantorSetHomeomorphNatToBool.symm.continuous⟩
      invFun := fun g ↦ ⟨g ∘ cantorSetHomeomorphNatToBool,
        g.continuous.comp cantorSetHomeomorphNatToBool.continuous⟩
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }
  rw [Cardinal.mk_congr e, mk_continuous_nat_bool_int]

/-- For any Brouwer-Cantor space `X`, the cardinality of `C(X, ℤ)` equals `ℵ₀`. -/
theorem mk_continuous_brouwerCantor_int (X : Type*) [TopologicalSpace X] [Nonempty X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) : #C(X, ℤ) = ℵ₀ := by
  obtain ⟨e⟩ := TopologicalSpace.nonempty_homeomorph_nat_bool_of_no_isolated X hiso
  let eC : C(X, ℤ) ≃ C(ℕ → Bool, ℤ) :=
    { toFun := fun f ↦ ⟨f ∘ e.symm, f.continuous.comp e.symm.continuous⟩
      invFun := fun g ↦ ⟨g ∘ e, g.continuous.comp e.continuous⟩
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }
  have h := Cardinal.mk_congr_lift eC
  rw [Cardinal.lift_uzero, mk_continuous_nat_bool_int, Cardinal.lift_aleph0] at h
  exact h

/-! ### Cardinality separation between `C(X, ℤ)` and `X →₀ ℤ` -/

/-- If `X` has cardinality at least the continuum, then so does the direct sum `X →₀ ℤ`. -/
theorem continuum_le_mk_finsupp_int_of_continuum_le_mk {X : Type*}
    (hX : Cardinal.continuum ≤ #X) : Cardinal.continuum ≤ #(X →₀ ℤ) :=
  hX.trans
    (Cardinal.mk_le_of_injective (Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)))

/-- The direct sum `(ℕ → Bool) →₀ ℤ` has cardinality at least the continuum. -/
theorem continuum_le_mk_finsupp_int_nat_bool :
    Cardinal.continuum ≤ #((ℕ → Bool) →₀ ℤ) := by
  have hnb : Cardinal.continuum ≤ #(ℕ → Bool) := by
    have h := TopologicalSpace.continuum_le_mk_nat_fun_bool
    rwa [Set.range_id, Cardinal.mk_univ] at h
  exact continuum_le_mk_finsupp_int_of_continuum_le_mk hnb

/-- If `X` has continuum cardinality, then the direct sum `X →₀ ℤ` has continuum cardinality. -/
theorem mk_finsupp_int_of_mk_eq_continuum {X : Type*} (hX : #X = Cardinal.continuum) :
    #(X →₀ ℤ) = Cardinal.continuum := by
  have : Nonempty X := Cardinal.mk_ne_zero_iff.mp (hX ▸ Cardinal.continuum_ne_zero)
  rw [Cardinal.mk_finsupp_lift_of_infinite', Cardinal.lift_uzero, hX, Cardinal.mk_int,
    Cardinal.lift_aleph0, max_eq_left Cardinal.aleph0_le_continuum]

/-- The direct sum `(ℕ → Bool) →₀ ℤ` has continuum cardinality. -/
theorem mk_finsupp_int_nat_bool : #((ℕ → Bool) →₀ ℤ) = Cardinal.continuum := by
  have hnb : #(ℕ → Bool) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  exact mk_finsupp_int_of_mk_eq_continuum hnb

/-- The direct sum `cantorSet →₀ ℤ` has continuum cardinality. -/
theorem mk_finsupp_int_cantorSet : #(cantorSet →₀ ℤ) = Cardinal.continuum := by
  have hcard : #cantorSet = Cardinal.continuum := by
    rw [Cardinal.mk_congr cantorSetHomeomorphNatToBool.toEquiv, ← Cardinal.power_def,
      Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  exact mk_finsupp_int_of_mk_eq_continuum hcard

/-- For any Brouwer-Cantor space `X`, the direct sum `X →₀ ℤ` has continuum cardinality. -/
theorem mk_finsupp_int_brouwerCantor (X : Type*) [TopologicalSpace X] [Nonempty X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) : #(X →₀ ℤ) = Cardinal.continuum := by
  obtain ⟨e⟩ := TopologicalSpace.nonempty_homeomorph_nat_bool_of_no_isolated X hiso
  have hcard : #X = Cardinal.continuum := by
    have h := Cardinal.mk_congr_lift e.toEquiv
    rw [Cardinal.lift_uzero, ← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0, Cardinal.lift_continuum] at h
    exact h
  exact mk_finsupp_int_of_mk_eq_continuum hcard

/-- If `X` is compact and second-countable with cardinality at least the continuum, there is no
bijection between `C(X, ℤ)` and `X →₀ ℤ`. -/
theorem isEmpty_equiv_continuous_finsupp_int {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] (hX : Cardinal.continuum ≤ #X) :
    IsEmpty (C(X, ℤ) ≃ (X →₀ ℤ)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcount : Countable C(X, ℤ) := countable_continuous_int_of_compact_secondCountable X
  have hle1 : #C(X, ℤ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hle2 : Cardinal.continuum ≤ #(X →₀ ℤ) :=
    continuum_le_mk_finsupp_int_of_continuum_le_mk hX
  rw [← Cardinal.mk_congr e] at hle2
  exact Cardinal.aleph0_lt_continuum.not_ge (hle2.trans hle1)

/-- If `X` is compact and second-countable with cardinality at least the continuum, there is no
additive group isomorphism between `C(X, ℤ)` and `X →₀ ℤ`. -/
theorem isEmpty_addEquiv_continuous_finsupp_int {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] (hX : Cardinal.continuum ≤ #X) :
    IsEmpty (C(X, ℤ) ≃+ (X →₀ ℤ)) :=
  ⟨fun e ↦ (isEmpty_equiv_continuous_finsupp_int hX).false e.toEquiv⟩

/-- If `X` is compact and second-countable with cardinality at least the continuum, there is no
isomorphism between `C(X, ℤ)` and `X →₀ ℤ` in `AddCommGrpCat`. -/
theorem isEmpty_addCommGrpIso_continuous_finsupp_int {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] (hX : Cardinal.continuum ≤ #X) :
    IsEmpty (AddCommGrpCat.of C(X, ℤ) ≅ AddCommGrpCat.of (X →₀ ℤ)) :=
  ⟨fun i ↦ (isEmpty_addEquiv_continuous_finsupp_int hX).false i.addCommGroupIsoToAddEquiv⟩

/-- There is no isomorphism in `AddCommGrpCat` between `C(ℕ → Bool, ℤ)` and
`(ℕ → Bool) →₀ ℤ`. -/
theorem isEmpty_addCommGrpIso_continuous_nat_bool_finsupp :
    IsEmpty (AddCommGrpCat.of C(ℕ → Bool, ℤ) ≅ AddCommGrpCat.of ((ℕ → Bool) →₀ ℤ)) := by
  have hnb : Cardinal.continuum ≤ #(ℕ → Bool) := by
    have h := TopologicalSpace.continuum_le_mk_nat_fun_bool
    rwa [Set.range_id, Cardinal.mk_univ] at h
  exact isEmpty_addCommGrpIso_continuous_finsupp_int hnb

/-- There is no isomorphism in `AddCommGrpCat` between `C(cantorSet, ℤ)` and
`cantorSet →₀ ℤ`. -/
theorem isEmpty_addCommGrpIso_continuous_cantorSet_finsupp :
    IsEmpty (AddCommGrpCat.of C(cantorSet, ℤ) ≅ AddCommGrpCat.of (cantorSet →₀ ℤ)) := by
  have hcomp : CompactSpace cantorSet := cantorSetHomeomorphNatToBool.symm.compactSpace
  have hcard : Cardinal.continuum ≤ #cantorSet := by
    have h := TopologicalSpace.continuum_le_mk_nat_fun_bool
    rw [Set.range_id, Cardinal.mk_univ,
      ← Cardinal.mk_congr cantorSetHomeomorphNatToBool.toEquiv] at h
    exact h
  exact isEmpty_addCommGrpIso_continuous_finsupp_int hcard

/-- For any nonempty compact Hausdorff second-countable totally disconnected space without
isolated points, there is no isomorphism in `AddCommGrpCat` between `C(X, ℤ)` and
`X →₀ ℤ`. -/
theorem isEmpty_addCommGrpIso_continuous_brouwerCantor_finsupp (X : Type*)
    [TopologicalSpace X] [Nonempty X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    IsEmpty (AddCommGrpCat.of C(X, ℤ) ≅ AddCommGrpCat.of (X →₀ ℤ)) := by
  obtain ⟨e⟩ := TopologicalSpace.nonempty_homeomorph_nat_bool_of_no_isolated X hiso
  have hcard : Cardinal.continuum ≤ #X := by
    have h := Cardinal.mk_congr_lift e.toEquiv
    rw [Cardinal.lift_uzero, ← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0, Cardinal.lift_continuum] at h
    exact h.ge
  exact isEmpty_addCommGrpIso_continuous_finsupp_int hcard

end Papers.arxiv_2602_13375
