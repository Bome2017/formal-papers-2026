module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen,
   "Towards the characterization of minimum weight codewords of Schubert codes",
   arXiv:2603.14247 (v2), https://arxiv.org/abs/2603.14247v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Grassmannian.Decomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertDecomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertSection
public import Papers.arxiv_2603_14247.StringDecomposition

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Hyperplane Restriction, Wedge Identification, and Decomposability Lifting

Formalizes the commutative diagram of Plücker Schubert subspaces, the exterior-power wedge
identification along strings, Remark `\label{remnotcontain}`, Proposition `\label{case1}`, and
decomposability lifting from Datta, Dutta, and Johnsen, *Towards the characterization of minimum
weight codewords of Schubert codes*, `arXiv:2603.14247v2`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_14247

open scoped Finset Grassmannian LinearAlgebra.Projectivization

/-! ### 1. Commutative Diagram, Wedge Identification, Proposition `\label{case1}`, and Lifting -/

section HyperplanesAndWedgeIdentification

/-- Mapping `pluckerSchubertSubspace (truncBasis b) α'` along `exteriorPower.map ℓ subtype`
recovers `pluckerSchubertSubspace b (liftToFullEmb α')`. -/
theorem map_pluckerSchubertSubspace_stepPred {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertStepPred α hnc)).map
        (exteriorPower.map ℓ (hyperplaneSubmodule b).subtype) =
      Grassmannian.pluckerSchubertSubspace b (liftToFullEmb (schubertStepPred α hnc)) := by
  rw [Grassmannian.pluckerSchubertSubspace_def, Grassmannian.pluckerSchubertSubspace_def,
    Submodule.map_span]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  constructor
  · rintro ⟨β', hβ', rfl⟩
    refine ⟨liftToFullEmb β', liftToFullEmb_le_iff.mpr hβ', ?_⟩
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    congr 1; ext i
    simp only [Function.comp_apply, Submodule.coe_subtype, coe_truncBasis_apply]
    congr 1
    exact Fin.ext (liftToFullEmb_apply β' i)
  · rintro ⟨β, hβ, rfl⟩
    have hβ_lt : ∀ i : Fin ℓ, (β i : ℕ) < m - 1 := fun i ↦ by
      have h1 := Fin.le_iff_val_le_val.mp (hβ i)
      rw [liftToFullEmb_apply] at h1
      exact lt_of_le_of_lt h1 (schubertStepPred α hnc i).isLt
    let β' : Fin ℓ ↪o Fin (m - 1) := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(β i : ℕ), hβ_lt i⟩)
      (fun _ _ hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (β.strictMono hij)))
    have hβ'_le : β' ≤ schubertStepPred α hnc := fun i ↦ Fin.le_iff_val_le_val.mpr (by
      have h1 := Fin.le_iff_val_le_val.mp (hβ i)
      rw [liftToFullEmb_apply] at h1
      exact h1)
    refine ⟨β', hβ'_le, ?_⟩
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    congr 1; ext i
    simp only [Function.comp_apply, Submodule.coe_subtype, coe_truncBasis_apply, β']
    exact congrArg b (Fin.ext rfl)

/-- Inclusion of Plücker Schubert subspaces `W_{α'} ≤ W_α`. -/
theorem pluckerSchubertSubspace_stepPred_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Grassmannian.pluckerSchubertSubspace b (liftToFullEmb (schubertStepPred α hnc)) ≤
      Grassmannian.pluckerSchubertSubspace b α := by
  rw [Grassmannian.pluckerSchubertSubspace_def, Grassmannian.pluckerSchubertSubspace_def]
  exact Submodule.span_mono
    (Set.image_mono fun β hβ ↦ le_trans hβ (liftToFullEmb_stepPred_le α hnc))

/-- Any `(m - ℓ)`-form `z'` coming from `V_{m-1}` wedge-annihilates every `ℓ`-plane inside
`V_{m-1}`. -/
theorem wedgeAnnihilates_map_hyperplaneSubmodule {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (hℓm : ℓ ≤ m) (hm : 0 < m) (b : Module.Basis (Fin m) K V)
    (z' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b))
    (L' : Grassmannian K ℓ (hyperplaneSubmodule b)) :
    Grassmannian.WedgeAnnihilates (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z')
      (Grassmannian.map (hyperplaneSubmodule b).subtype
        (hyperplaneSubmodule b).injective_subtype L') := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinH : Module.finrank K (hyperplaneSubmodule b) = m - 1 := by
    rw [Module.finrank_eq_card_basis (truncBasis b), Fintype.card_fin]
  let bL' := Module.finBasisOfFinrankEq K L'.submodule L'.finrank_submodule
  let eL : L'.submodule ≃ₗ[K] (Grassmannian.map (hyperplaneSubmodule b).subtype
      (hyperplaneSubmodule b).injective_subtype L').submodule :=
    (Submodule.equivMapOfInjective (hyperplaneSubmodule b).subtype
      (hyperplaneSubmodule b).injective_subtype L'.submodule).trans
      (LinearEquiv.ofEq _ _ (Grassmannian.map_submodule _ _ _).symm)
  rw [Grassmannian.wedgeAnnihilates_iff_of_basis (bL'.map eL)]
  have hcomp : ((Grassmannian.map (hyperplaneSubmodule b).subtype
      (hyperplaneSubmodule b).injective_subtype L').submodule.subtype ∘ (bL'.map eL)) =
      (hyperplaneSubmodule b).subtype ∘ (L'.submodule.subtype ∘ bL') := by
    ext i; rfl
  rw [hcomp, ← exteriorPower.map_apply_ιMulti, exteriorPower.wedge_map_apply]
  have hdeg : (m - ℓ) + ℓ = m := Nat.sub_add_cancel hℓm
  have hzero : exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) ℓ z'
      (exteriorPower.ιMulti K ℓ (L'.submodule.subtype ∘ bL')) = 0 :=
    exteriorPower.eq_zero_of_finrank_lt ((m - ℓ) + ℓ) (by omega) _
  rw [hzero, map_zero]

private lemma ιMulti_snoc_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : Fin (ℓ - 1) → V) (x : V) :
    (exteriorPower.ιMulti K ℓ
      (fun i : Fin ℓ ↦
        if hi : (i : ℕ) < ℓ - 1 then u ⟨i.1, hi⟩ else x) : ExteriorAlgebra K V) =
      (exteriorPower.ιMulti K (ℓ - 1) u : ExteriorAlgebra K V) * ExteriorAlgebra.ι K x := by
  let f : Fin ℓ → V := fun i ↦ if hi : (i : ℕ) < ℓ - 1 then u ⟨i.1, hi⟩ else x
  have hcomp : f ∘ Fin.cast (Nat.sub_add_cancel hℓ) = Fin.append u ![x] := by
    ext i
    simp only [Function.comp_apply, Fin.val_cast, f]
    induction i using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Fin.val_castAdd, j.isLt, ↓reduceDIte]
    | right j =>
      fin_cases j
      simp only [Fin.append_right, Fin.val_natAdd, add_zero, lt_self_iff_false, ↓reduceDIte]
      rfl
  change ExteriorAlgebra.ιMulti K ℓ f = _
  rw [← TauCeti.ExteriorAlgebra.ιMulti_comp_cast (Nat.sub_add_cancel hℓ) f, hcomp]
  have happ := TauCeti.ExteriorAlgebra.ιMulti_comp_append (LinearMap.id (R := K) (M := V)) u ![x]
  change (ExteriorAlgebra.ιMulti K (ℓ - 1 + 1)) (Fin.append u ![x]) =
    (ExteriorAlgebra.ιMulti K (ℓ - 1)) u * (ExteriorAlgebra.ιMulti K 1) ![x] at happ
  rw [happ]
  congr 1
  simp [ExteriorAlgebra.ιMulti_apply]

private lemma coe_wedge_map_snoc {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) K V)
    (z' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b))
    (w : Fin (ℓ - 1) → hyperplaneSubmodule b) (c : hyperplaneSubmodule b) :
    let lastM : Fin m := ⟨m - 1, by omega⟩
    let v : Fin ℓ → V := fun i ↦
      if hi : (i : ℕ) < ℓ - 1 then (w ⟨i.1, hi⟩ : V) else b lastM + (c : V)
    (exteriorPower.wedge K V (m - ℓ) ℓ
      (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z')
      (exteriorPower.ιMulti K ℓ v) : ExteriorAlgebra K V) =
    (truncBasis b).exteriorPowerTopEquiv
      (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (hyperplaneSubmodule b)) (by omega :
          (m - ℓ) + (ℓ - 1) = m - 1))
        (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z'
          (exteriorPower.ιMulti K (ℓ - 1) w))) •
      (exteriorPower.ιMulti K m b : ExteriorAlgebra K V) := by
  dsimp only
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinH : Module.finrank K (hyperplaneSubmodule b) = m - 1 := by
    rw [Module.finrank_eq_card_basis (truncBasis b), Fintype.card_fin]
  let lastM : Fin m := ⟨m - 1, by omega⟩
  let f := (hyperplaneSubmodule b).subtype
  let u₀ := exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z'
    (exteriorPower.ιMulti K (ℓ - 1) w)
  let u' : ⋀[K]^(m - 1) (hyperplaneSubmodule b) :=
    LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (hyperplaneSubmodule b)) (by omega :
      (m - ℓ) + (ℓ - 1) = m - 1)) u₀
  have hu'_coe : (u' : ExteriorAlgebra K (hyperplaneSubmodule b)) =
      (u₀ : ExteriorAlgebra K (hyperplaneSubmodule b)) := rfl
  have hmap_u : (exteriorPower.map (m - 1) f u' : ExteriorAlgebra K V) =
      (exteriorPower.map (m - ℓ) f z' : ExteriorAlgebra K V) *
        (exteriorPower.ιMulti K (ℓ - 1) (f ∘ w) : ExteriorAlgebra K V) := by
    have h1 := exteriorPower.wedge_map_apply f z' (exteriorPower.ιMulti K (ℓ - 1) w)
    rw [exteriorPower.map_apply_ιMulti] at h1
    have h2 : (exteriorPower.map ((m - ℓ) + (ℓ - 1)) f u₀ : ExteriorAlgebra K V) =
        (exteriorPower.map (m - 1) f u' : ExteriorAlgebra K V) := by
      rw [exteriorPower.coe_map, exteriorPower.coe_map, hu'_coe]
    rw [← h2, ← h1, exteriorPower.coe_wedge]
  have hsnoc := ιMulti_snoc_eq (K := K) hℓ (fun i ↦ (w i : V)) (b lastM + (c : V))
  dsimp only [lastM] at hsnoc
  rw [exteriorPower.coe_wedge, hsnoc, ← mul_assoc]
  change (exteriorPower.map (m - ℓ) f z' : ExteriorAlgebra K V) *
      (exteriorPower.ιMulti K (ℓ - 1) (f ∘ w) : ExteriorAlgebra K V) *
      ExteriorAlgebra.ι K (b lastM + (c : V)) = _
  rw [← hmap_u, map_add, mul_add]
  have hzero_c : (exteriorPower.map (m - 1) f u' : ExteriorAlgebra K V) *
      ExteriorAlgebra.ι K (c : V) = 0 := by
    have hc1 : ExteriorAlgebra.ι K (c : V) =
        (exteriorPower.map 1 f (exteriorPower.ιMulti K 1 ![c]) : ExteriorAlgebra K V) := by
      rw [exteriorPower.map_apply_ιMulti]
      change ExteriorAlgebra.ι K (c : V) = ExteriorAlgebra.ιMulti K 1 (f ∘ ![c])
      simp [ExteriorAlgebra.ιMulti_apply, f]
    rw [hc1, ← exteriorPower.coe_wedge, exteriorPower.wedge_map_apply]
    have hz : exteriorPower.wedge K (hyperplaneSubmodule b) (m - 1) 1 u'
        (exteriorPower.ιMulti K 1 ![c]) = 0 :=
      exteriorPower.eq_zero_of_finrank_lt ((m - 1) + 1) (by omega) _
    rw [hz, map_zero]; rfl
  rw [hzero_c, add_zero]
  obtain ⟨r, hr⟩ := (truncBasis b).exists_smul_ιMulti_eq u'
  have hr_eq : (truncBasis b).exteriorPowerTopEquiv u' = r := by
    rw [← hr, map_smul, (truncBasis b).exteriorPowerTopEquiv_apply_ιMulti,
      (truncBasis b).det_self, smul_eq_mul, mul_one]
  rw [hr_eq, ← hr, map_smul, exteriorPower.map_apply_ιMulti]
  change (r • (exteriorPower.ιMulti K (m - 1) (f ∘ truncBasis b) : ExteriorAlgebra K V)) *
    ExteriorAlgebra.ι K (b lastM) = _
  rw [smul_mul_assoc]
  congr 1
  rw [← ιMulti_snoc_eq (by omega : 1 ≤ m) (f ∘ truncBasis b) (b lastM)]
  congr 2; ext i
  split_ifs with hi
  · simp [f, coe_truncBasis_apply]
  · congr 1; ext; have := i.isLt; dsimp only [lastM]; omega

/-- Wedge-annihilation invariance along strings: for `z = map subtype z'` and any `L` with
`L.submodule = (Lc.submodule.map subtype) ⊔ K ∙ (b_{m-1} + c)` (`c ∈ V_{m-1}`),
`WedgeAnnihilates z L ↔ WedgeAnnihilates z' Lc`. -/
theorem wedgeAnnihilates_map_iff_trunc {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) K V)
    (z' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b))
    (Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) (c : hyperplaneSubmodule b)
    (L : Grassmannian K ℓ V)
    (hL : L.submodule = (Lc.submodule.map (hyperplaneSubmodule b).subtype) ⊔
      (K ∙ (b ⟨m - 1, by omega⟩ + (c : V)))) :
    Grassmannian.WedgeAnnihilates (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z')
      L ↔ Grassmannian.WedgeAnnihilates z' Lc := by
  let lastM : Fin m := ⟨m - 1, by omega⟩
  let bLc := Module.finBasisOfFinrankEq K Lc.submodule Lc.finrank_submodule
  let w : Fin (ℓ - 1) → hyperplaneSubmodule b := Lc.submodule.subtype ∘ bLc
  let v : Fin ℓ → V := fun i ↦
    if hi : (i : ℕ) < ℓ - 1 then (w ⟨i.1, hi⟩ : V) else b lastM + (c : V)
  have hspan_v : Submodule.span K (Set.range v) = L.submodule := by
    rw [hL]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only [v]
      split_ifs with hi
      · exact Submodule.mem_sup_left (Submodule.mem_map_of_mem (bLc ⟨i.1, hi⟩).2)
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · refine sup_le ?_ ?_
      · rw [Submodule.map_le_iff_le_comap]
        intro x hx
        have hmem_top : (⟨x, hx⟩ : Lc.submodule) ∈ (⊤ : Submodule K Lc.submodule) := trivial
        rw [← bLc.span_eq] at hmem_top
        have hspan_map : x ∈ Submodule.span K (Set.range w) := by
          have := Submodule.mem_map_of_mem (f := Lc.submodule.subtype) hmem_top
          rwa [Submodule.map_span, ← Set.range_comp] at this
        have hmem2 := Submodule.mem_map_of_mem (f := (hyperplaneSubmodule b).subtype) hspan_map
        rw [Submodule.map_span, ← Set.range_comp] at hmem2
        refine Submodule.span_mono (fun y hy ↦ ?_) hmem2
        rcases hy with ⟨j, rfl⟩
        exact ⟨⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le ℓ 1)⟩, by simp [v, j.isLt, w]⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨⟨ℓ - 1, by omega⟩, by simp [v, lastM]⟩
  have hli_v : LinearIndependent K v := by
    have : FiniteDimensional K V := Module.Finite.of_basis b
    refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
    rw [Set.finrank, hspan_v, L.finrank_submodule, Fintype.card_fin]
  let u : Fin ℓ → L.submodule := fun i ↦
    ⟨v i, hspan_v ▸ Submodule.subset_span (Set.mem_range_self i)⟩
  have hu_li : LinearIndependent K u := LinearIndependent.of_comp L.submodule.subtype hli_v
  have hu_top : ⊤ ≤ Submodule.span K (Set.range u) := by
    rintro ⟨x, hx⟩ -
    rw [← hspan_v] at hx
    have hmap : Submodule.span K (Set.range v) =
        (Submodule.span K (Set.range u)).map L.submodule.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rcases Submodule.mem_map.mp (hmap ▸ hx) with ⟨y, hy, hyx⟩
    exact (Subtype.ext (by simpa using hyx) : y = ⟨x, hspan_v ▸ hx⟩) ▸ hy
  let bL : Module.Basis (Fin ℓ) K L.submodule := Module.Basis.mk hu_li hu_top
  rw [Grassmannian.wedgeAnnihilates_iff_of_basis bL,
    Grassmannian.wedgeAnnihilates_iff_of_basis bLc]
  have hv_eq : L.submodule.subtype ∘ bL = v := by ext i; simp [bL, u]
  rw [hv_eq, ← Subtype.coe_inj]
  change (exteriorPower.wedge K V (m - ℓ) ℓ
      (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z')
      (exteriorPower.ιMulti K ℓ v) : ExteriorAlgebra K V) = 0 ↔ _
  rw [coe_wedge_map_snoc hℓ hℓm b z' w c]
  have htop_ne : (exteriorPower.ιMulti K m b : ExteriorAlgebra K V) ≠ 0 := fun h ↦
    ((exteriorPower.ιMulti_ne_zero_iff (K := K) (⇑b)).mpr b.linearIndependent) (Subtype.ext h)
  rw [smul_eq_zero, or_iff_left htop_ne, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

private lemma exists_volumeForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) :
    Nonempty (⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) := by
  have hfin : Module.finrank K V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact ⟨(LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d V) hfin)).trans b.exteriorPowerTopEquiv⟩

private lemma exists_z_in_hyperplane_of_dual {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (φ : Module.Dual K (⋀[K]^ℓ V))
    (hφ_zero : ∀ x ∈ Grassmannian.pluckerSchubertSubspace b
      (liftToFullEmb (schubertStepPred α hnc)), φ x = 0) :
    ∃ z' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b),
      (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ
        (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z'))).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace b α).projectivization =
      Grassmannian.dualAnnihilatorHyperplane φ ⊓
        (Grassmannian.pluckerSchubertSubspace b α).projectivization := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfin : Module.finrank K V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hpℓ : (m - ℓ) + ℓ = Module.finrank K V := by omega
  let vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K := (exists_volumeForm b).some
  -- Build ψ agreeing with φ on W_α and vanishing outside {β ≤ α | β_{ℓ-1} = m - 1}
  let ψ : Module.Dual K (⋀[K]^ℓ V) :=
    (b.exteriorPower ℓ).constr K fun s ↦
      if Set.powersetCard.ofFinEmbEquiv.symm s ≤ α then φ (b.exteriorPower ℓ s) else 0
  have hψ_eq : ∀ y ∈ Grassmannian.pluckerSchubertSubspace b α, ψ y = φ y := by
    intro y hy
    rw [Grassmannian.pluckerSchubertSubspace_def] at hy
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ _ ha ↦ by simp [ha]) hy
    rintro _ ⟨β, hβα, rfl⟩
    rw [Set.mem_ofPred_eq] at hβα
    simp only [ψ, Module.Basis.constr_basis, Equiv.symm_apply_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hβα h)]
  let lastM : Fin m := ⟨m - 1, by omega⟩
  have hψ_not_last : ∀ s : Set.powersetCard (Fin m) ℓ, lastM ∉ s.1 →
      ψ (b.exteriorPower ℓ s) = 0 := fun s hs ↦ by
    simp only [ψ, Module.Basis.constr_basis]
    split_ifs with hle
    · let β := Set.powersetCard.ofFinEmbEquiv.symm s
      have hβ_ne : (β ⟨ℓ - 1, by omega⟩ : ℕ) ≠ m - 1 := fun heq ↦ by
        have hmem : β ⟨ℓ - 1, by omega⟩ ∈ Set.range β := Set.mem_range_self _
        rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hmem
        exact hs ((Fin.ext heq : β ⟨ℓ - 1, by omega⟩ = lastM) ▸ hmem)
      have hβ_step : β ≤ liftToFullEmb (schubertStepPred α hnc) := by
        by_contra hnot
        have hmem : β ∈ {γ : Fin ℓ ↪o Fin m | γ ≤ α ∧
            ¬ (γ ≤ liftToFullEmb (schubertStepPred α hnc))} := ⟨hle, hnot⟩
        rw [diff_index_eq_last_eq α hnc hlast] at hmem
        exact hβ_ne hmem.2
      have hmem_W : b.exteriorPower ℓ s ∈
          Grassmannian.pluckerSchubertSubspace b (liftToFullEmb (schubertStepPred α hnc)) := by
        rw [Grassmannian.pluckerSchubertSubspace_def]
        refine Submodule.subset_span ⟨β, hβ_step, ?_⟩
        simp [β]
      exact hφ_zero _ hmem_W
    · rfl
  let z : ⋀[K]^(m - ℓ) V := (exteriorPower.wedgePairing vol hpℓ).toPerfPair.symm ψ
  have hzψ : (exteriorPower.wedgePairing vol hpℓ) z = ψ :=
    LinearMap.apply_symm_toPerfPair_self (p := exteriorPower.wedgePairing vol hpℓ) ψ
  have hz_zero_last : ∀ t : Set.powersetCard (Fin m) (m - ℓ), lastM ∈ t.1 →
      (b.exteriorPower (m - ℓ)).repr z t = 0 := fun t ht ↦ by
    have hcard : ℓ + (m - ℓ) = Fintype.card (Fin m) := by simp; omega
    let s : Set.powersetCard (Fin m) ℓ := Set.powersetCard.compl hcard t
    have hdisj : Disjoint t.1 s.1 := by
      have hcard' : (m - ℓ) + ℓ = Fintype.card (Fin m) := by simp; omega
      exact (Set.powersetCard.disjoint_iff_eq_compl hcard').mpr
        ((Set.powersetCard.compl hcard).symm_apply_apply t).symm
    have hs_not : lastM ∉ s.1 := Finset.disjoint_left.mp hdisj ht
    have h0 : exteriorPower.wedgePairing vol hpℓ z (b.exteriorPower ℓ s) = 0 := by
      rw [hzψ]; exact hψ_not_last s hs_not
    rw [← (b.exteriorPower (m - ℓ)).sum_repr z, map_sum, LinearMap.sum_apply] at h0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      exteriorPower.wedgePairing_exteriorPower_apply vol hpℓ b] at h0
    have hcard' : (m - ℓ) + ℓ = Fintype.card (Fin m) := by simp; omega
    rw [Finset.sum_eq_single t] at h0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h)] at h0
      have htop_ne : vol b.topVector ≠ 0 := fun hv ↦ by
        have hbt : b.topVector = 0 := vol.injective (hv.trans (map_zero vol).symm)
        rw [b.topVector_eq_ιMulti hfin] at hbt
        exact ((exteriorPower.ιMulti_ne_zero_iff (K := K) (b ∘ finCongr hfin)).mpr
          (b.linearIndependent.comp _ (finCongr hfin).injective)) hbt
      have hsign_ne : ((Set.powersetCard.sign t : ℤˣ) • (vol b.topVector • (1 : K))) ≠ 0 := by
        rw [smul_eq_mul, mul_one, Units.smul_def, zsmul_eq_mul]
        have hu : ((Set.powersetCard.sign t : ℤ) : K) ≠ 0 := by
          rcases Int.units_eq_one_or (Set.powersetCard.sign t) with h | h <;> simp [h]
        exact mul_ne_zero hu htop_ne
      exact (mul_eq_zero.mp h0).resolve_right hsign_ne
    · intro t' _ ht'
      have hnd : ¬ Disjoint t'.1 s.1 := fun hd ↦ by
        have heq1 := (Set.powersetCard.disjoint_iff_eq_compl hcard').mp hd
        have heq2 := (Set.powersetCard.disjoint_iff_eq_compl hcard').mp hdisj
        exact ht' (heq1.trans heq2.symm)
      simp [hnd]
    · intro ht_u; exact absurd (Finset.mem_univ t) ht_u
  let liftPC : Set.powersetCard (Fin (m - 1)) (m - ℓ) → Set.powersetCard (Fin m) (m - ℓ) :=
    fun t' ↦ ⟨t'.1.map ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, by
      rw [Set.powersetCard.mem_iff, Finset.card_map]
      exact Set.powersetCard.mem_iff.mp t'.2⟩
  let z' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b) :=
    ∑ t' : Set.powersetCard (Fin (m - 1)) (m - ℓ),
      (b.exteriorPower (m - ℓ)).repr z (liftPC t') • (truncBasis b).exteriorPower (m - ℓ) t'
  have hmap_z' : exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z' = z := by
    rw [map_sum]
    have hterm : ∀ t' : Set.powersetCard (Fin (m - 1)) (m - ℓ),
        exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype
          ((truncBasis b).exteriorPower (m - ℓ) t') = b.exteriorPower (m - ℓ) (liftPC t') := by
      intro t'
      rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
      have hemb : Set.powersetCard.ofFinEmbEquiv.symm (liftPC t') =
          (Set.powersetCard.ofFinEmbEquiv.symm t').trans
            (OrderEmbedding.ofStrictMono (Fin.castLE (Nat.sub_le m 1)) fun _ _ h ↦ h) := by
        refine OrderEmbedding.eq_of_range_eq ?_
        ext x
        rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
        change x ∈ Finset.map _ t'.1 ↔ x ∈ Set.range _
        rw [Finset.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have ha' : a ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm t') :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t' a).mpr ha
          rcases ha' with ⟨i, rfl⟩
          exact ⟨i, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨Set.powersetCard.ofFinEmbEquiv.symm t' i,
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t' _).mp
              (Set.mem_range_self i), Fin.ext rfl⟩
      rw [hemb]; congr 1; ext i; simp [coe_truncBasis_apply]; rfl
    simp_rw [map_smul, hterm]
    conv_rhs => rw [← (b.exteriorPower (m - ℓ)).sum_repr z]
    symm
    let shrink (t : Set.powersetCard (Fin m) (m - ℓ)) (hnot : lastM ∉ t.1) :
        Set.powersetCard (Fin (m - 1)) (m - ℓ) :=
      ⟨t.1.attach.map ⟨fun x ↦ ⟨x.1.1, by
          have hx_val : (x.1 : ℕ) ≠ m - 1 := fun h ↦ hnot ((Fin.ext h : x.1 = lastM) ▸ x.2)
          have := x.1.isLt; omega⟩,
        fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))⟩, by
        rw [Set.powersetCard.mem_iff, Finset.card_map, Finset.card_attach]
        exact Set.powersetCard.mem_iff.mp t.2⟩
    have hlift_shrink : ∀ t (hnot : lastM ∉ t.1), liftPC (shrink t hnot) = t := fun t hnot ↦ by
      apply Subtype.ext; ext x
      change x ∈ Finset.map _ (Finset.map _ t.1.attach) ↔ x ∈ t.1
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [Finset.mem_map] at ha
        rcases ha with ⟨⟨y, hy⟩, -, rfl⟩
        exact hy
      · intro hx
        have hx_val : (x : ℕ) ≠ m - 1 := fun h ↦ hnot ((Fin.ext h : x = lastM) ▸ hx)
        have hlt : (x : ℕ) < m - 1 := by have := x.isLt; omega
        refine ⟨⟨x.1, hlt⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_map]
        exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
    have hshrink_lift : ∀ t' (hnot : lastM ∉ (liftPC t').1), shrink (liftPC t') hnot = t' := by
      intro t' hnot
      apply Subtype.ext; ext a
      change a ∈ Finset.map _ (liftPC t').1.attach ↔ a ∈ t'.1
      rw [Finset.mem_map]
      constructor
      · rintro ⟨⟨y, hy⟩, -, rfl⟩
        change y ∈ Finset.map _ t'.1 at hy
        rw [Finset.mem_map] at hy
        rcases hy with ⟨b, hb, rfl⟩
        exact hb
      · intro ha
        have hmem : (⟨a.1, by omega⟩ : Fin m) ∈ (liftPC t').1 := by
          change _ ∈ Finset.map _ t'.1
          rw [Finset.mem_map]
          exact ⟨a, ha, Fin.ext rfl⟩
        exact ⟨⟨⟨a.1, by omega⟩, hmem⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
    refine Finset.sum_bij_ne_zero
      (fun t _ hne ↦ shrink t (fun hmem ↦ hne (by rw [hz_zero_last t hmem, zero_smul])))
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun t₁ _ hne₁ t₂ _ hne₂ h ↦ by
        rw [← hlift_shrink t₁ (fun hmem ↦ hne₁ (by rw [hz_zero_last t₁ hmem, zero_smul])),
          ← hlift_shrink t₂ (fun hmem ↦ hne₂ (by rw [hz_zero_last t₂ hmem, zero_smul])), h])
      (fun t' _ hne ↦ ⟨liftPC t', Finset.mem_univ _, hne,
        hshrink_lift t' (fun hmem ↦ hne (by rw [hz_zero_last (liftPC t') hmem, zero_smul]))⟩)
      (fun t _ hne ↦ by
        rw [hlift_shrink t (fun hmem ↦ hne (by rw [hz_zero_last t hmem, zero_smul]))])
  refine ⟨z', ?_⟩
  rw [hmap_z', ← Grassmannian.wedgeHyperplane_eq_ker_wedge vol hpℓ z,
    Grassmannian.wedgeHyperplane_def, hzψ]
  apply Projectivization.Subspace.submodule.injective
  simp only [Projectivization.Subspace.submodule_inf, Grassmannian.dualAnnihilatorHyperplane_def,
    Projectivization.Subspace.submodule.apply_symm_apply]
  ext y
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  exact and_congr_left fun hy ↦ by rw [hψ_eq y hy]

/-- Main wedge-identification theorem: if `P` is a Schubert hyperplane of `Ω_α(b)` containing
`Ω_{α'}(b')`, then there exists `z' : ⋀^(m - ℓ) V_{m-1}` whose image `z = map subtype z'`
defines `P` on `Ω_α(b)`, defines a Schubert hyperplane `Pc` of `Ω_{\widecheck{α}}(b')`
(Remark `\label{remnotcontain}`), and satisfies the `ν`-independent fiber identification
`plucker L ∈ P ↔ plucker (L ∩ V_{m-1}) ∈ Pc` for all `L ∈ F_α`. -/
theorem exists_trunc_wedge_of_contains_stepPred {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P)
    (hcont : ∀ L' ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc),
      Grassmannian.pluckerEmbedding
        (Grassmannian.map (hyperplaneSubmodule b).subtype
          (hyperplaneSubmodule b).injective_subtype L') ∈ P) :
    ∃ z' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b),
      let z : ⋀[K]^(m - ℓ) V := exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z'
      let Pc : Projectivization.Subspace K (⋀[K]^(ℓ - 1) (hyperplaneSubmodule b)) :=
        (LinearMap.ker
          (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z')).projectivization ⊓
          (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization
      P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
          (Grassmannian.pluckerSchubertSubspace b α).projectivization ∧
      Grassmannian.IsSchubertHyperplane (truncBasis b) (schubertTrunc α) Pc ∧
      (∀ L : schubertComplement b α hnc,
        Grassmannian.pluckerEmbedding L.1 ∈ P ↔
          Grassmannian.pluckerEmbedding (intersectHyperplane b α hnc hlast L).1 ∈ Pc) := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfin : Module.finrank K V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hfinH : Module.finrank K (hyperplaneSubmodule b) = m - 1 := by
    rw [Module.finrank_eq_card_basis (truncBasis b), Fintype.card_fin]
  have hpℓ : (m - ℓ) + ℓ = Module.finrank K V := by omega
  have hpℓ' : (m - ℓ) + (ℓ - 1) = Module.finrank K (hyperplaneSubmodule b) := by omega
  let vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K := (exists_volumeForm b).some
  let vol' : ⋀[K]^(Module.finrank K (hyperplaneSubmodule b)) (hyperplaneSubmodule b) ≃ₗ[K] K :=
    (exists_volumeForm (truncBasis b)).some
  rcases (Grassmannian.isSchubertHyperplane_iff_exists_dual_schubertSubvariety b α P).mp hP with
    ⟨φ, ⟨L₀, hL₀α, hφL₀⟩, hPφ⟩
  have hφ_zero : ∀ x ∈ Grassmannian.pluckerSchubertSubspace b
      (liftToFullEmb (schubertStepPred α hnc)), φ x = 0 := by
    refine fun x hx ↦
      Grassmannian.eq_zero_on_pluckerSchubertSubspace_of_schubertSubvariety b _ (fun L hL ↦ ?_) hx
    rw [← schubertSubvariety_subtype_eq_map] at hL
    rcases hL with ⟨L', hL', rfl⟩
    have hmem : Grassmannian.pluckerEmbedding (Grassmannian.map (hyperplaneSubmodule b).subtype
        (hyperplaneSubmodule b).injective_subtype L') ∈ Grassmannian.dualAnnihilatorHyperplane φ :=
      (hPφ ▸ hcont L' hL').1
    rw [Grassmannian.dualAnnihilatorHyperplane_def,
      Submodule.mem_projectivization_iff_submodule_le, Projectivization.submodule_eq,
      Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker] at hmem
    exact hmem
  rcases exists_z_in_hyperplane_of_dual b α hnc hlast φ hφ_zero with ⟨z', hz'⟩
  let z : ⋀[K]^(m - ℓ) V := exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z'
  let Pc : Projectivization.Subspace K (⋀[K]^(ℓ - 1) (hyperplaneSubmodule b)) :=
    (LinearMap.ker
      (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z')).projectivization ⊓
      (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization
  have hPz : P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
      (Grassmannian.pluckerSchubertSubspace b α).projectivization := hPφ.trans hz'.symm
  have hP_wedge : P = Grassmannian.wedgeHyperplane vol hpℓ z ⊓
      (Grassmannian.pluckerSchubertSubspace b α).projectivization := by
    rw [Grassmannian.wedgeHyperplane_eq_ker_wedge]; exact hPz
  have hPc_wedge : Pc = Grassmannian.wedgeHyperplane vol' hpℓ' z' ⊓
      (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization := by
    rw [Grassmannian.wedgeHyperplane_eq_ker_wedge]
  have hiff : ∀ L : schubertComplement b α hnc,
      Grassmannian.pluckerEmbedding L.1 ∈ P ↔
        Grassmannian.pluckerEmbedding (intersectHyperplane b α hnc hlast L).1 ∈ Pc := fun L ↦ by
    have hL_symm : L = (schubertComplementEquivProd b α hnc hlast).symm
        (stringProj b α hnc hlast L, intersectHyperplane b α hnc hlast L) := by
      rw [← schubertComplementEquivProd_fst b α hnc hlast L,
        ← schubertComplementEquivProd_snd b α hnc hlast L, Prod.mk.eta, Equiv.symm_apply_apply]
    have hL_sub : L.1.submodule =
        ((intersectHyperplane b α hnc hlast L).1.submodule.map (hyperplaneSubmodule b).subtype) ⊔
          (K ∙ (b ⟨m - 1, by omega⟩ +
            (stringVec (by omega) (by omega) b (intersectHyperplane b α hnc hlast L).1
              (stringProj b α hnc hlast L) : V))) := by
      conv_lhs => rw [hL_symm]
      exact submodule_schubertComplementEquivProd_symm b α hnc hlast _ _
    rw [hP_wedge, hPc_wedge]
    change (Grassmannian.pluckerEmbedding L.1 ∈ Grassmannian.wedgeHyperplane vol hpℓ z ∧
        Grassmannian.pluckerEmbedding L.1 ∈
          (Grassmannian.pluckerSchubertSubspace b α).projectivization) ↔
      (Grassmannian.pluckerEmbedding (intersectHyperplane b α hnc hlast L).1 ∈
          Grassmannian.wedgeHyperplane vol' hpℓ' z' ∧
        Grassmannian.pluckerEmbedding (intersectHyperplane b α hnc hlast L).1 ∈
          (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization)
    rw [Grassmannian.pluckerEmbedding_mem_wedgeHyperplane_iff,
      Grassmannian.pluckerEmbedding_mem_wedgeHyperplane_iff,
      ← Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding,
      ← Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding,
      and_iff_left (mem_schubertComplement_iff.mp L.2).1,
      and_iff_left (intersectHyperplane b α hnc hlast L).2]
    exact wedgeAnnihilates_map_iff_trunc (by omega) (by omega) b z' _ _ L.1 hL_sub
  have hPc_hyp : Grassmannian.IsSchubertHyperplane (truncBasis b) (schubertTrunc α) Pc := by
    rw [Grassmannian.isSchubertHyperplane_iff_exists_dual_schubertSubvariety]
    have hL₀_not_P : Grassmannian.pluckerEmbedding L₀ ∉ P := fun hmem ↦ by
      have h1 : Grassmannian.pluckerEmbedding L₀ ∈ Grassmannian.dualAnnihilatorHyperplane φ :=
        (hPφ ▸ hmem).1
      rw [Grassmannian.dualAnnihilatorHyperplane_def,
        Submodule.mem_projectivization_iff_submodule_le, Projectivization.submodule_eq,
        Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker] at h1
      exact hφL₀ h1
    have hL₀_comp : L₀ ∈ schubertComplement b α hnc :=
      mem_schubertComplement_iff.mpr ⟨hL₀α, fun ⟨L', hL', heq⟩ ↦
        hL₀_not_P (heq ▸ hcont L' hL')⟩
    refine ⟨exteriorPower.wedgePairing vol' hpℓ' z',
      ⟨(intersectHyperplane b α hnc hlast ⟨L₀, hL₀_comp⟩).1,
        (intersectHyperplane b α hnc hlast ⟨L₀, hL₀_comp⟩).2, fun h0 ↦ ?_⟩,
      by rw [hPc_wedge, Grassmannian.wedgeHyperplane_def]⟩
    have hmemPc : Grassmannian.pluckerEmbedding
        (intersectHyperplane b α hnc hlast ⟨L₀, hL₀_comp⟩).1 ∈ Pc := by
      rw [hPc_wedge, Grassmannian.wedgeHyperplane_def]
      refine ⟨?_, (Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding _ _ _).mp
        (intersectHyperplane b α hnc hlast ⟨L₀, hL₀_comp⟩).2⟩
      rw [Grassmannian.dualAnnihilatorHyperplane_def, SetLike.mem_coe,
        Submodule.mem_projectivization_iff_submodule_le, Projectivization.submodule_eq,
        Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact h0
    exact hL₀_not_P ((hiff ⟨L₀, hL₀_comp⟩).mpr hmemPc)
  exact ⟨z', hPz, hPc_hyp, hiff⟩

/-- Equation `\eqref{t2}`: if `P` is a Schubert hyperplane of `Ω_α(b)` containing `Ω_{α'}(b')` and
`Pc` satisfies the fiber equivalence, then
`|P ∩ Ω_α| = |Ω_{α'}| + q^{m - ℓ} * |Pc ∩ Ω_{\widecheck{α}}|`. -/
theorem card_schubertHyperplane_eq_of_contains_stepPred {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    {Pc : Projectivization.Subspace K (⋀[K]^(ℓ - 1) (hyperplaneSubmodule b))}
    (hcont : ∀ L' ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc),
      Grassmannian.pluckerEmbedding
        (Grassmannian.map (hyperplaneSubmodule b).subtype
          (hyperplaneSubmodule b).injective_subtype L') ∈ P)
    (hiff : ∀ L : schubertComplement b α hnc,
      Grassmannian.pluckerEmbedding L.1 ∈ P ↔
        Grassmannian.pluckerEmbedding (intersectHyperplane b α hnc hlast L).1 ∈ Pc) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
      Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) +
        Fintype.card K ^ (m - ℓ) *
          Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b) //
            Lc ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) ∧
              Grassmannian.pluckerEmbedding Lc ∈ Pc} := by
  classical
  have : Finite V := Finite.of_equiv (Fin m → K) b.equivFun.symm.toEquiv
  have : Finite (Submodule K V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Finite (Grassmannian K ℓ V) :=
    Finite.of_injective Grassmannian.submodule (fun _ _ h ↦ Grassmannian.ext h)
  let A := Grassmannian.map (hyperplaneSubmodule b).subtype
    (hyperplaneSubmodule b).injective_subtype ''
    Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)
  let B := schubertComplement b α hnc
  let S : Set (Grassmannian K ℓ V) :=
    {L | L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P}
  let SA : Set (Grassmannian K ℓ V) := A
  let SB : Set (Grassmannian K ℓ V) := {L | L ∈ B ∧ Grassmannian.pluckerEmbedding L ∈ P}
  have hS_eq : S = SA ∪ SB := by
    ext L
    simp only [S, SA, SB, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hLα, hLP⟩
      by_cases hA : L ∈ A
      · exact Or.inl hA
      · exact Or.inr ⟨mem_schubertComplement_iff.mpr ⟨hLα, hA⟩, hLP⟩
    · rintro (hA | ⟨hLB, hLP⟩)
      · refine ⟨schubertSubvariety_stepPred_subset b α hnc hA, ?_⟩
        rcases hA with ⟨L', hL', rfl⟩
        exact hcont L' hL'
      · exact ⟨(mem_schubertComplement_iff.mp hLB).1, hLP⟩
  have hdisj : Disjoint SA SB := by
    rw [Set.disjoint_left]; intro L h1 h2; exact (mem_schubertComplement_iff.mp h2.1).2 h1
  have heq_sum : SA ⊕ SB ≃ S := hS_eq.symm ▸ (Equiv.Set.union hdisj).symm
  change Nat.card S = _
  rw [← Nat.card_congr heq_sum, Nat.card_sum]
  have hcardA : Nat.card SA =
      Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) :=
    (Nat.card_congr (Equiv.Set.image _ _
      (Grassmannian.map_injective _ (hyperplaneSubmodule b).injective_subtype))).symm
  let eB : SB ≃ (Fin (m - ℓ) → K) ×
      {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b) //
        Lc ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) ∧
          Grassmannian.pluckerEmbedding Lc ∈ Pc} :=
    { toFun := fun L ↦
        (stringProj b α hnc hlast ⟨L.1, L.2.1⟩,
          ⟨(intersectHyperplane b α hnc hlast ⟨L.1, L.2.1⟩).1,
            (intersectHyperplane b α hnc hlast ⟨L.1, L.2.1⟩).2,
            (hiff ⟨L.1, L.2.1⟩).mp L.2.2⟩)
      invFun := fun p ↦
        let L := (schubertComplementEquivProd b α hnc hlast).symm (p.1, ⟨p.2.1, p.2.2.1⟩)
        ⟨L.1, L.2, (hiff L).mpr <| by
          have hsnd : intersectHyperplane b α hnc hlast L = ⟨p.2.1, p.2.2.1⟩ := by
            rw [← schubertComplementEquivProd_snd b α hnc hlast, Equiv.apply_symm_apply]
          rw [hsnd]; exact p.2.2.2⟩
      left_inv := fun L ↦ by
        apply Subtype.ext
        dsimp only
        have hpair : (stringProj b α hnc hlast ⟨L.1, L.2.1⟩,
            intersectHyperplane b α hnc hlast ⟨L.1, L.2.1⟩) =
            schubertComplementEquivProd b α hnc hlast ⟨L.1, L.2.1⟩ := by
          apply Prod.ext <;> simp
        have h1 : (schubertComplementEquivProd b α hnc hlast).symm
            (stringProj b α hnc hlast ⟨L.1, L.2.1⟩,
              intersectHyperplane b α hnc hlast ⟨L.1, L.2.1⟩) = ⟨L.1, L.2.1⟩ := by
          rw [hpair]
          exact (schubertComplementEquivProd b α hnc hlast).symm_apply_apply ⟨L.1, L.2.1⟩
        exact congr_arg Subtype.val h1
      right_inv := fun p ↦ by
        rcases p with ⟨ν, ⟨Lc, hLc, hLcP⟩⟩
        apply Prod.ext
        · dsimp only
          rw [← schubertComplementEquivProd_fst b α hnc hlast, Equiv.apply_symm_apply]
        · apply Subtype.ext
          dsimp only
          have h2 : intersectHyperplane b α hnc hlast
              ((schubertComplementEquivProd b α hnc hlast).symm (ν, ⟨Lc, hLc⟩)) = ⟨Lc, hLc⟩ := by
            rw [← schubertComplementEquivProd_snd b α hnc hlast, Equiv.apply_symm_apply]
          exact congr_arg Subtype.val h2 }
  have hcardB : Nat.card SB = Fintype.card K ^ (m - ℓ) *
      Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b) //
        Lc ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) ∧
          Grassmannian.pluckerEmbedding Lc ∈ Pc} := by
    rw [Nat.card_congr eB, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin]
  rw [hcardA, hcardB]

/-- Proposition `\label{case1}`: if a Schubert hyperplane `P` of `Ω_α(b)` contains `Ω_{α'}(b')`,
then there is a Schubert hyperplane `Pc` of `Ω_{\widecheck{α}}(b')` with
`|P ∩ Ω_α| = |Ω_{α'}| + q^{m - ℓ} * |Pc ∩ Ω_{\widecheck{α}}| ≤ |Ω_{α'}| + q^{m - ℓ} * e`. -/
theorem prop_case1 {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P)
    (hcont : ∀ L' ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc),
      Grassmannian.pluckerEmbedding
        (Grassmannian.map (hyperplaneSubmodule b).subtype
          (hyperplaneSubmodule b).injective_subtype L') ∈ P) :
    (∃ Pc : Projectivization.Subspace K (⋀[K]^(ℓ - 1) (hyperplaneSubmodule b)),
      Grassmannian.IsSchubertHyperplane (truncBasis b) (schubertTrunc α) Pc ∧
      Nat.card {L : Grassmannian K ℓ V //
          L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
        Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) +
          Fintype.card K ^ (m - ℓ) *
            Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b) //
              Lc ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) ∧
                Grassmannian.pluckerEmbedding Lc ∈ Pc}) ∧
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
      Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) +
        Fintype.card K ^ (m - ℓ) *
          Grassmannian.maxSchubertHyperplaneSection (truncBasis b) (schubertTrunc α) := by
  rcases exists_trunc_wedge_of_contains_stepPred b α hnc hlast hP hcont with
    ⟨z', _, hPc, hiff⟩
  let Pc :=
    (LinearMap.ker
      (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z')).projectivization ⊓
      (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization
  have heq := card_schubertHyperplane_eq_of_contains_stepPred b α hnc hlast hcont hiff
  refine ⟨⟨Pc, hPc, heq⟩, ?_⟩
  rw [heq, Grassmannian.maxSchubertHyperplaneSection_def]
  have hle_sup :
      Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b) //
          Lc ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) ∧
            Grassmannian.pluckerEmbedding Lc ∈ Pc} ≤
        sSup {n : ℕ |
          ∃ Q : Projectivization.Subspace K (⋀[K]^(ℓ - 1) (hyperplaneSubmodule b)),
            Grassmannian.IsSchubertHyperplane (truncBasis b) (schubertTrunc α) Q ∧
            n = Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b) //
              Lc ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) ∧
                Grassmannian.pluckerEmbedding Lc ∈ Q}} := by
    refine le_csSup ⟨Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
        (schubertTrunc α)), ?_⟩ ⟨Pc, hPc, rfl⟩
    have : Finite (hyperplaneSubmodule b) :=
      Finite.of_equiv (Fin (m - 1) → K) (truncBasis b).equivFun.symm.toEquiv
    have : Finite (Submodule K (hyperplaneSubmodule b)) :=
      Finite.of_injective SetLike.coe SetLike.coe_injective
    have : Finite (Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) :=
      Finite.of_injective Grassmannian.submodule (fun _ _ h ↦ Grassmannian.ext h)
    rintro _ ⟨Q, _, rfl⟩
    exact Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, x.2.1⟩)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hle_sup) _

private lemma exists_nonzero_scalar_of_ker_inf_eq {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] {W : Submodule K E} {φ₁ φ₂ : Module.Dual K E}
    (hnot : ¬ W ≤ LinearMap.ker φ₁)
    (hker : LinearMap.ker φ₁ ⊓ W = LinearMap.ker φ₂ ⊓ W) :
    ∃ a : K, a ≠ 0 ∧ ∀ y ∈ W, φ₁ y = a * φ₂ y := by
  have hex : ∃ w₀ ∈ W, φ₁ w₀ ≠ 0 := by
    by_contra h; push Not at h; exact hnot fun w hw ↦ LinearMap.mem_ker.mpr (h w hw)
  rcases hex with ⟨w₀, hw₀W, hφ₁⟩
  have hφ₂ : φ₂ w₀ ≠ 0 := fun h0 ↦ hφ₁ <| by
    have hmem : w₀ ∈ LinearMap.ker φ₂ ⊓ W := ⟨LinearMap.mem_ker.mpr h0, hw₀W⟩
    rw [← hker] at hmem
    exact LinearMap.mem_ker.mp hmem.1
  refine ⟨φ₁ w₀ / φ₂ w₀, div_ne_zero hφ₁ hφ₂, fun y hyW ↦ ?_⟩
  let u : E := φ₂ w₀ • y - φ₂ y • w₀
  have huW : u ∈ W := Submodule.sub_mem W (Submodule.smul_mem W _ hyW)
    (Submodule.smul_mem W _ hw₀W)
  have hu2 : φ₂ u = 0 := by simp [u, mul_comm]
  have hu1 : φ₁ u = 0 := by
    have hmem : u ∈ LinearMap.ker φ₂ ⊓ W := ⟨LinearMap.mem_ker.mpr hu2, huW⟩
    rw [← hker] at hmem
    exact LinearMap.mem_ker.mp hmem.1
  simp only [u, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hu1
  rw [div_mul_eq_mul_div, eq_div_iff hφ₂, mul_comm (φ₁ y), hu1, mul_comm]

/-- Wedge-lifting equality: if `z'₁, z'₂ : ⋀^(m - ℓ) V_{m-1}` define the same Schubert hyperplane
`Pc` on `Ω_{\widecheck{α}}(b')`, then their images `map subtype z'₁` and `map subtype z'₂` define
the same hyperplane on `Ω_α(b)`. -/
theorem wedgeHyperplane_map_eq_of_trunc_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {z'₁ z'₂ : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b)}
    (hPc : Grassmannian.IsSchubertHyperplane (truncBasis b) (schubertTrunc α)
      ((LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1)
          z'₁)).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization))
    (heq : (LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1)
          z'₁)).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization =
      (LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1)
          z'₂)).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization) :
    (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ
        (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z'₁))).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace b α).projectivization =
      (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ
        (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z'₂))).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace b α).projectivization := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinH : Module.finrank K (hyperplaneSubmodule b) = m - 1 := by
    rw [Module.finrank_eq_card_basis (truncBasis b), Fintype.card_fin]
  have hpℓ' : (m - ℓ) + (ℓ - 1) = Module.finrank K (hyperplaneSubmodule b) := by omega
  let vol' : ⋀[K]^(Module.finrank K (hyperplaneSubmodule b)) (hyperplaneSubmodule b) ≃ₗ[K] K :=
    (exists_volumeForm (truncBasis b)).some
  let φ₁' : Module.Dual K (⋀[K]^(ℓ - 1) (hyperplaneSubmodule b)) :=
    exteriorPower.wedgePairing vol' hpℓ' z'₁
  let φ₂' : Module.Dual K (⋀[K]^(ℓ - 1) (hyperplaneSubmodule b)) :=
    exteriorPower.wedgePairing vol' hpℓ' z'₂
  have hker₁ : LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z'₁) =
      LinearMap.ker φ₁' := by
    ext y; exact (exteriorPower.wedgePairing_eq_zero_iff vol' hpℓ' z'₁ y).symm
  have hker₂ : LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z'₂) =
      LinearMap.ker φ₂' := by
    ext y; exact (exteriorPower.wedgePairing_eq_zero_iff vol' hpℓ' z'₂ y).symm
  have hker_inf : LinearMap.ker φ₁' ⊓
      Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α) =
      LinearMap.ker φ₂' ⊓
      Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α) := by
    have hsub := congr_arg Projectivization.Subspace.submodule heq
    simp only [Projectivization.Subspace.submodule_inf,
      Projectivization.Subspace.submodule.apply_symm_apply, hker₁, hker₂] at hsub
    exact hsub
  have hnot_le : ¬ Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α) ≤
      LinearMap.ker φ₁' := fun hle ↦ by
    have hcov := (Grassmannian.isSchubertHyperplane_iff_covBy_submodule _ _ _).mp hPc
    simp only [Projectivization.Subspace.submodule_inf,
      Projectivization.Subspace.submodule.apply_symm_apply, hker₁,
      inf_eq_right.mpr hle] at hcov
    exact hcov.ne rfl
  rcases exists_nonzero_scalar_of_ker_inf_eq hnot_le hker_inf with ⟨a, ha0, ha⟩
  have hwedge_eq : ∀ y ∈ Grassmannian.pluckerSchubertSubspace b α,
      exteriorPower.wedge K V (m - ℓ) ℓ
        (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z'₁) y =
      a • exteriorPower.wedge K V (m - ℓ) ℓ
        (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z'₂) y := by
    intro y hy
    rw [Grassmannian.pluckerSchubertSubspace_def] at hy
    refine Submodule.span_induction ?_
      (by rw [map_zero, map_zero, smul_zero])
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2, smul_add])
      (fun r _ _ h1 ↦ by rw [map_smul, map_smul, h1, smul_comm]) hy
    rintro _ ⟨β, hβα, rfl⟩
    dsimp only
    by_cases hβlast : (β ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1
    · let βc := schubertTrunc β
      have hβc_le : βc ≤ schubertTrunc α := fun i ↦
        Fin.le_iff_val_le_val.mpr (by
          rw [val_schubertTrunc, val_schubertTrunc]
          exact Fin.le_iff_val_le_val.mp (hβα _))
      have hmem_W' : (truncBasis b).exteriorPower (ℓ - 1)
          (Set.powersetCard.ofFinEmbEquiv βc) ∈
          Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α) := by
        rw [Grassmannian.pluckerSchubertSubspace_def]
        exact Submodule.subset_span ⟨βc, hβc_le, rfl⟩
      have hφ_eq := ha _ hmem_W'
      -- Convert φ₁' y' = a * φ₂' y' to equality of wedges
      have hw_trunc : exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z'₁
          ((truncBasis b).exteriorPower (ℓ - 1) (Set.powersetCard.ofFinEmbEquiv βc)) =
        a • exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1) z'₂
          ((truncBasis b).exteriorPower (ℓ - 1) (Set.powersetCard.ofFinEmbEquiv βc)) := by
        have hsub0 : exteriorPower.wedgePairing vol' hpℓ' (z'₁ - a • z'₂)
            ((truncBasis b).exteriorPower (ℓ - 1) (Set.powersetCard.ofFinEmbEquiv βc)) = 0 := by
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          exact sub_eq_zero.mpr hφ_eq
        rw [exteriorPower.wedgePairing_eq_zero_iff] at hsub0
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at hsub0
        exact sub_eq_zero.mp hsub0
      -- Express `b.exteriorPower ℓ (ofFinEmbEquiv β)` as `ιMulti K ℓ v` with `c = 0`
      let w : Fin (ℓ - 1) → hyperplaneSubmodule b := fun i ↦ truncBasis b (βc i)
      have he_β : b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv β) =
          exteriorPower.ιMulti K ℓ (fun i : Fin ℓ ↦
            if hi : (i : ℕ) < ℓ - 1 then (w ⟨i.1, hi⟩ : V)
            else b ⟨m - 1, by omega⟩ + ((0 : hyperplaneSubmodule b) : V)) := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
        congr 1; ext i
        split_ifs with hi
        · simp [w, coe_truncBasis_apply, βc, val_schubertTrunc]
        · have heq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          rw [heq, ZeroMemClass.coe_zero, add_zero]
          exact congrArg b (Fin.ext hβlast)
      have he_βc : (truncBasis b).exteriorPower (ℓ - 1) (Set.powersetCard.ofFinEmbEquiv βc) =
          exteriorPower.ιMulti K (ℓ - 1) w := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply]; rfl
      apply Subtype.ext
      change (exteriorPower.wedge K V (m - ℓ) ℓ _ _ : ExteriorAlgebra K V) =
        a • (exteriorPower.wedge K V (m - ℓ) ℓ _ _ : ExteriorAlgebra K V)
      rw [he_β, coe_wedge_map_snoc (by omega) (by omega) b z'₁ w 0,
        coe_wedge_map_snoc (by omega) (by omega) b z'₂ w 0, ← he_βc, hw_trunc,
        map_smul, map_smul, smul_assoc]
    · -- Case `β_{ℓ-1} < m - 1`: both wedges vanish because `e_β` comes from `⋀^ℓ V_{m-1}`
      have hβ_lt : ∀ i : Fin ℓ, (β i : ℕ) < m - 1 := fun i ↦ by
        have h1 := Fin.le_iff_val_le_val.mp
          (β.monotone (Fin.le_iff_val_le_val.mpr (by change (i : ℕ) ≤ ℓ - 1; omega) :
            i ≤ ⟨ℓ - 1, by omega⟩))
        have h2 := (β ⟨ℓ - 1, by omega⟩).isLt
        omega
      let wβ : Fin ℓ → hyperplaneSubmodule b := fun i ↦ truncBasis b ⟨(β i : ℕ), hβ_lt i⟩
      have he_β : b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv β) =
          exteriorPower.map ℓ (hyperplaneSubmodule b).subtype (exteriorPower.ιMulti K ℓ wβ) := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply,
          exteriorPower.map_apply_ιMulti]
        congr 1; ext i; simp [wβ, coe_truncBasis_apply]
      have hzero₁ : exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) ℓ z'₁
          (exteriorPower.ιMulti K ℓ wβ) = 0 :=
        exteriorPower.eq_zero_of_finrank_lt ((m - ℓ) + ℓ) (by omega) _
      have hzero₂ : exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) ℓ z'₂
          (exteriorPower.ιMulti K ℓ wβ) = 0 :=
        exteriorPower.eq_zero_of_finrank_lt ((m - ℓ) + ℓ) (by omega) _
      rw [he_β, exteriorPower.wedge_map_apply, exteriorPower.wedge_map_apply,
        hzero₁, hzero₂, map_zero, smul_zero]
  apply Projectivization.Subspace.submodule.injective
  simp only [Projectivization.Subspace.submodule_inf,
    Projectivization.Subspace.submodule.apply_symm_apply]
  ext y
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  exact and_congr_left fun hy ↦ by rw [hwedge_eq y hy, smul_eq_zero, or_iff_right ha0]

/-- Decomposability lifting bridge: if a Schubert hyperplane `P` of `Ω_α(b)` contains
`Ω_{α'}(b')` and its induced hyperplane `Pc` on `Ω_{\widecheck{α}}(b')` is given by a
decomposable `(m - ℓ)`-form (in particular if `Pc` is Schubert decomposable), then `P` is given by
a decomposable `(m - ℓ)`-form `z₀ : ⋀^(m - ℓ) V`. -/
theorem exists_decomposable_of_contains_stepPred_and_trunc_decomposable
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    {z' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b)}
    (hPz : P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ
        (exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z'))).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace b α).projectivization)
    (hPc : Grassmannian.IsSchubertHyperplane (truncBasis b) (schubertTrunc α)
      ((LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1)
          z')).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization))
    (hdec : ∃ z₀' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule b),
      exteriorPower.IsDecomposable z₀' ∧
      (LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1)
          z')).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization =
      (LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1)
          z₀')).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization) :
    ∃ z₀ : ⋀[K]^(m - ℓ) V,
      exteriorPower.IsDecomposable z₀ ∧
      P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z₀)).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace b α).projectivization := by
  rcases hdec with ⟨z₀', hz₀', hEq⟩
  refine ⟨exteriorPower.map (m - ℓ) (hyperplaneSubmodule b).subtype z₀',
    hz₀'.map_injective (hyperplaneSubmodule b).subtype
      (hyperplaneSubmodule b).injective_subtype, ?_⟩
  rw [hPz]
  exact wedgeHyperplane_map_eq_of_trunc_eq b α hnc hlast hPc hEq

end HyperplanesAndWedgeIdentification

end Papers.arxiv_2603_14247
