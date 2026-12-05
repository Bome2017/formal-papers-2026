module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12093.DualLoops

import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Purely Axial Self-Stresses and Valence-4 No-Three-Coplanar Uniqueness

This module develops the axial-only specialization of rigid-jointed 3D frame self-stresses and the
valence-4 no-three-coplanar uniqueness theorem under standard Lean axioms, following Allan
McRobie, *A Complete Graphic Statics for Rigid-Jointed 3D Frames. Part 2: Homology of loops*
(`arXiv:2603.12093`, §3.2.1).

1. `axialForceOfDensity` and `AxialSelfStress` for scalar force densities on any 3D multigraph.
2. `axialSelfStress_eq_of_orientation` showing independence from bar orientations.
3. `axialToRigidSelfStress`, `axialToRigidSelfStress_injective`, and
   `exists_axialToRigidSelfStress_eq_of_totalMoment` connecting purely axial self-stresses to
   rigid-frame self-stresses and dual-loop bivectors.
4. `IsFourValentNoThreeCoplanar`, `isFourValentNoThreeCoplanar_of_equiv`, local and global zero
   propagation (`axialSelfStress_eq_zero_at_joint_of_apply_eq_zero`,
   `axialSelfStress_eq_zero_of_apply_eq_zero`), and `finrank_axialSelfStress_le_one_of_fourValent`.

## Main declarations

* `Papers.arxiv_2603_12093.axialForceOfDensity`, `Papers.arxiv_2603_12093.AxialSelfStress`
* `Papers.arxiv_2603_12093.axialSelfStress_eq_of_orientation`,
  `Papers.arxiv_2603_12093.axialToRigidSelfStress`
* `Papers.arxiv_2603_12093.IsFourValentNoThreeCoplanar`,
  `Papers.arxiv_2603_12093.isFourValentNoThreeCoplanar_of_equiv`,
  `Papers.arxiv_2603_12093.axialSelfStress_eq_zero_at_joint_of_apply_eq_zero`,
  `Papers.arxiv_2603_12093.axialSelfStress_eq_zero_of_apply_eq_zero`,
  `Papers.arxiv_2603_12093.finrank_axialSelfStress_le_one_of_fourValent`,
  `Papers.arxiv_2603_12093.finrank_axialSelfStress_eq_one_of_ne_zero`

## Source correspondence

Source file: `main.tex` (§3.2.1, line 283).

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Graph

namespace Papers.arxiv_2603_12093

section AxialSelfStressAndUniqueness

variable {V E : Type*}

/-- Force vector field induced by scalar force densities `ω : G.edgeSet →₀ ℝ`:
`e ↦ ω e • (pos (o.head e) - pos (o.tail e))`. -/
noncomputable def axialForceOfDensity {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) : (G.edgeSet →₀ ℝ) →ₗ[ℝ] (G.edgeSet →₀ (Fin 3 → ℝ)) :=
  Finsupp.lsum ℝ fun e ↦
    (Finsupp.lsingle e).comp ((LinearMap.id).smulRight (pos (o.head e) - pos (o.tail e)))

@[simp, grind =]
theorem axialForceOfDensity_apply {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (ω : G.edgeSet →₀ ℝ) (e : G.edgeSet) :
    axialForceOfDensity pos o ω e = ω e • (pos (o.head e) - pos (o.tail e)) := by
  classical
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add ω₁ ω₂ h₁ h₂ => simp [map_add, h₁, h₂, add_smul]
  | single f r =>
    rw [axialForceOfDensity, Finsupp.lsum_single, LinearMap.comp_apply]
    by_cases hfe : f = e
    · subst hfe; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hfe)]

/-- Submodule of purely axial force-density self-stresses `ω : G.edgeSet →₀ ℝ` satisfying nodal
force equilibrium `vecBoundary o (Fin 3 → ℝ) (axialForceOfDensity pos o ω) = 0`. -/
noncomputable def AxialSelfStress {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) : Submodule ℝ (G.edgeSet →₀ ℝ) :=
  LinearMap.ker ((vecBoundary o (Fin 3 → ℝ)).comp (axialForceOfDensity pos o))

@[simp, grind =]
theorem mem_axialSelfStress_iff {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (ω : G.edgeSet →₀ ℝ) :
    ω ∈ AxialSelfStress pos o ↔ vecBoundary o (Fin 3 → ℝ) (axialForceOfDensity pos o ω) = 0 :=
  Iff.rfl

/-- **Orientation invariance of `AxialSelfStress`**: reversing any subset of bar orientations flips
both `(pos (head e) - pos (tail e))` and the boundary incidence signs, leaving the nodal force
operator and hence `AxialSelfStress` invariant on the exact same density space `G.edgeSet →₀ ℝ`. -/
theorem vecBoundary_axialForceOfDensity_eq_of_orientation {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o₁ o₂ : G.Orientation) (ω : G.edgeSet →₀ ℝ) :
    vecBoundary o₁ (Fin 3 → ℝ) (axialForceOfDensity pos o₁ ω) =
      vecBoundary o₂ (Fin 3 → ℝ) (axialForceOfDensity pos o₂ ω) := by
  classical
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add ω₁ ω₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single e r =>
    have hs1 : axialForceOfDensity pos o₁ (Finsupp.single e r) =
        Finsupp.single e (r • (pos (o₁.head e) - pos (o₁.tail e))) := by
      ext f
      by_cases hfe : f = e
      · subst hfe; simp
      · simp [Finsupp.single_eq_of_ne hfe]
    have hs2 : axialForceOfDensity pos o₂ (Finsupp.single e r) =
        Finsupp.single e (r • (pos (o₂.head e) - pos (o₂.tail e))) := by
      ext f
      by_cases hfe : f = e
      · subst hfe; simp
      · simp [Finsupp.single_eq_of_ne hfe]
    rw [hs1, hs2, vecBoundary_single, vecBoundary_single]
    rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ e with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh]
    · rw [ht, hh]
      have hneg : r • (pos (o₂.tail e) - pos (o₂.head e)) =
          -(r • (pos (o₂.head e) - pos (o₂.tail e))) := by rw [← smul_neg, neg_sub]
      rw [hneg, Finsupp.single_neg, Finsupp.single_neg]
      abel

/-- `AxialSelfStress pos o` is completely independent of the bar orientation `o`. -/
theorem axialSelfStress_eq_of_orientation {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o₁ o₂ : G.Orientation) : AxialSelfStress pos o₁ = AxialSelfStress pos o₂ := by
  ext ω
  simp [mem_axialSelfStress_iff, vecBoundary_axialForceOfDensity_eq_of_orientation pos o₁ o₂ ω]

/-- Canonical linear embedding of purely axial self-stresses into `RigidFrameSelfStress pos o`
with zero local end-moments (`momentTail = 0`, `momentHead = 0`). -/
noncomputable def axialToRigidSelfStress {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) : AxialSelfStress pos o →ₗ[ℝ] RigidFrameSelfStress pos o where
  toFun ω := ⟨⟨axialForceOfDensity pos o ω.1, 0, 0⟩, by
    rw [mem_rigidFrameSelfStress_iff, isBarEquilibrated_def]
    refine ⟨fun e ↦ ?_, (mem_axialSelfStress_iff pos o ω.1).mp ω.2, ?_⟩
    · simp only [Finsupp.zero_apply, sub_self, zero_add, axialForceOfDensity_apply,
        LinearMap.map_smul, cross_self, smul_zero]
    · rw [nodalEndMomentSum_eq]
      simp⟩
  map_add' ω₁ ω₂ := by ext <;> simp [map_add]
  map_smul' r ω := by ext <;> simp [map_smul]

/-- `axialToRigidSelfStress pos o` is injective whenever no bar collapses to zero length
(`∀ e, pos (o.head e) ≠ pos (o.tail e)`). -/
theorem axialToRigidSelfStress_injective {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (hlen : ∀ e : G.edgeSet, pos (o.head e) ≠ pos (o.tail e)) :
    Function.Injective (axialToRigidSelfStress pos o) := by
  rw [injective_iff_map_eq_zero]
  intro ω hω
  ext e
  have hf := congrArg (fun s : RigidFrameSelfStress pos o ↦ s.1.force e) hω
  change axialForceOfDensity pos o ω.1 e = 0 at hf
  rw [axialForceOfDensity_apply, smul_eq_zero] at hf
  exact hf.resolve_right (sub_ne_zero.mpr (hlen e))

/-- **Dual-loop axiality constructor**: any rigid-frame self-stress `s : RigidFrameSelfStress pos o`
whose total moments match the origin lever-arm moments at both ends (equivalently zero end
moments) and whose bar forces are scalar multiples of the bar directions lies in the range of
`axialToRigidSelfStress pos o`. -/
theorem exists_axialToRigidSelfStress_eq_of_totalMoment {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation) (s : RigidFrameSelfStress pos o)
    (hmom : ∀ e : G.edgeSet,
      totalMomentTail pos o s.1 e = pos (o.tail e) ⨯₃ s.1.force e ∧
      totalMomentTail pos o s.1 e = pos (o.head e) ⨯₃ s.1.force e)
    (hax : ∀ e : G.edgeSet, ∃ ω_e : ℝ, s.1.force e = ω_e • (pos (o.head e) - pos (o.tail e))) :
    ∃ ω : AxialSelfStress pos o, axialToRigidSelfStress pos o ω = s := by
  classical
  have hmT : s.1.momentTail = 0 := by
    ext e i
    have h1 := congrFun (hmom e).1 i
    rw [totalMomentTail_apply] at h1
    change s.1.momentTail e i + (pos (o.tail e) ⨯₃ s.1.force e) i =
      (pos (o.tail e) ⨯₃ s.1.force e) i at h1
    rw [Finsupp.zero_apply, Pi.zero_apply]
    linarith
  have hmH : s.1.momentHead = 0 := by
    ext e i
    have hbar := ((mem_rigidFrameSelfStress_iff pos o s.1).mp s.2).1
    have h2 := congrFun (hmom e).2 i
    rw [totalMomentTail_eq_head hbar e] at h2
    change s.1.momentHead e i + (pos (o.head e) ⨯₃ s.1.force e) i =
      (pos (o.head e) ⨯₃ s.1.force e) i at h2
    rw [Finsupp.zero_apply, Pi.zero_apply]
    linarith
  let ωfun : G.edgeSet → ℝ := fun e ↦ if s.1.force e = 0 then 0 else (hax e).choose
  let ω0 : G.edgeSet →₀ ℝ := Finsupp.onFinset s.1.force.support ωfun (by
    intro e he
    rw [Finsupp.mem_support_iff]
    by_contra h0
    simp only [ωfun, h0, ↓reduceIte] at he
    exact he rfl)
  have hforce : axialForceOfDensity pos o ω0 = s.1.force := by
    ext e i
    rw [axialForceOfDensity_apply, Finsupp.onFinset_apply]
    by_cases h0 : s.1.force e = 0
    · simp [ωfun, h0]
    · simp only [ωfun, h0, ↓reduceIte]
      exact congrFun (hax e).choose_spec.symm i
  have hker : ω0 ∈ AxialSelfStress pos o := by
    rw [mem_axialSelfStress_iff, hforce]
    exact ((mem_rigidFrameSelfStress_iff pos o s.1).mp s.2).2.1
  refine ⟨⟨ω0, hker⟩, ?_⟩
  ext e
  · exact congrFun (congrArg (fun g : G.edgeSet →₀ (Fin 3 → ℝ) ↦ g e) hforce) _
  · change (0 : G.edgeSet →₀ (Fin 3 → ℝ)) e _ = s.1.momentTail e _
    rw [hmT]
  · change (0 : G.edgeSet →₀ (Fin 3 → ℝ)) e _ = s.1.momentHead e _
    rw [hmH]

/-- Every joint of `G` has valence 4 (with no self-loops) and no three incident bars at any joint
are coplanar (every 3 distinct bars incident to `v` have linearly independent direction vectors in
`ℝ³`). -/
def IsFourValentNoThreeCoplanar {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) : Prop :=
  (∀ e : G.edgeSet, o.tail e ≠ o.head e) ∧
  (∀ v : G.vertexSet,
    Nat.card {e : G.edgeSet // o.tail e = v ∨ o.head e = v} = 4 ∧
    ∀ (f : Fin 3 ↪ {e : G.edgeSet // o.tail e = v ∨ o.head e = v}),
      LinearIndependent ℝ (fun j : Fin 3 ↦
        pos (o.head (f j).1) - pos (o.tail (f j).1)))

/-- Unfolding characterization of `IsFourValentNoThreeCoplanar`. -/
@[simp, grind =]
theorem isFourValentNoThreeCoplanar_def {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) :
    IsFourValentNoThreeCoplanar pos o ↔
      (∀ e : G.edgeSet, o.tail e ≠ o.head e) ∧
      (∀ v : G.vertexSet,
        Nat.card {e : G.edgeSet // o.tail e = v ∨ o.head e = v} = 4 ∧
        ∀ (f : Fin 3 ↪ {e : G.edgeSet // o.tail e = v ∨ o.head e = v}),
          LinearIndependent ℝ (fun j : Fin 3 ↦
            pos (o.head (f j).1) - pos (o.tail (f j).1))) :=
  Iff.rfl

/-- Ergonomic constructor for `IsFourValentNoThreeCoplanar` from an explicit 4-element bar indexing
`incEquiv v : Fin 4 ≃ {e : G.edgeSet // o.tail e = v ∨ o.head e = v}` at every vertex `v` and
linear independence of the 3 remaining bar vectors upon omitting each `k : Fin 4`. -/
theorem isFourValentNoThreeCoplanar_of_equiv {G : Graph V E}
    {pos : G.vertexSet → (Fin 3 → ℝ)} {o : G.Orientation}
    (hloop : ∀ e : G.edgeSet, o.tail e ≠ o.head e)
    (incEquiv : ∀ v : G.vertexSet, Fin 4 ≃ {e : G.edgeSet // o.tail e = v ∨ o.head e = v})
    (hli : ∀ (v : G.vertexSet) (k : Fin 4),
      LinearIndependent ℝ (fun j : Fin 3 ↦
        let e := (incEquiv v (k.succAbove j)).1
        pos (o.head e) - pos (o.tail e))) :
    IsFourValentNoThreeCoplanar pos o := by
  classical
  refine ⟨hloop, fun v ↦ ⟨?_, fun f ↦ ?_⟩⟩
  · rw [← Nat.card_congr (incEquiv v), Nat.card_eq_fintype_card, Fintype.card_fin]
  · let g : Fin 3 → Fin 4 := fun j ↦ (incEquiv v).symm (f j)
    have hg : Function.Injective g := (incEquiv v).symm.injective.comp f.injective
    have hk_exists : ∃ k : Fin 4, ∀ j : Fin 3, g j ≠ k := by
      by_contra! hall
      have hsub : (Finset.univ : Finset (Fin 4)) ⊆ Finset.univ.image g := by
        intro k _
        obtain ⟨j, hj⟩ := hall k
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hg, Finset.card_fin, Finset.card_fin] at hle
      omega
    obtain ⟨k, hk⟩ := hk_exists
    let σ : Fin 3 → Fin 3 := fun j ↦ (Fin.exists_succAbove_eq (hk j)).choose
    have hσ : ∀ j : Fin 3, k.succAbove (σ j) = g j :=
      fun j ↦ (Fin.exists_succAbove_eq (hk j)).choose_spec
    have hσ_inj : Function.Injective σ := by
      intro j₁ j₂ h
      apply hg
      rw [← hσ j₁, ← hσ j₂, h]
    have hcomp := (hli v k).comp σ hσ_inj
    have hfun : (fun j : Fin 3 ↦
        pos (o.head (incEquiv v (k.succAbove (σ j))).1) -
          pos (o.tail (incEquiv v (k.succAbove (σ j))).1)) =
        (fun j : Fin 3 ↦ pos (o.head (f j).1) - pos (o.tail (f j).1)) := by
      ext j i
      have heq : incEquiv v (k.succAbove (σ j)) = f j := by
        rw [hσ j]
        exact (incEquiv v).apply_symm_apply (f j)
      rw [heq]
    simpa [Function.comp_def, hfun] using hcomp

private structure FourValentEquivData {G : Graph V E} (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) : Type _ where
  loopless : ∀ e : G.edgeSet, o.tail e ≠ o.head e
  incEquiv : ∀ v : G.vertexSet, Fin 4 ≃ {e : G.edgeSet // o.tail e = v ∨ o.head e = v}
  noThreeCoplanar : ∀ (v : G.vertexSet) (k : Fin 4),
    LinearIndependent ℝ (fun j : Fin 3 ↦
      let e := (incEquiv v (k.succAbove j)).1
      pos (o.head e) - pos (o.tail e))

private theorem IsFourValentNoThreeCoplanar.nonempty_data {G : Graph V E}
    {pos : G.vertexSet → (Fin 3 → ℝ)} {o : G.Orientation}
    (h4 : IsFourValentNoThreeCoplanar pos o) :
    Nonempty (FourValentEquivData pos o) := by
  classical
  have heq : ∀ v : G.vertexSet,
      Nonempty (Fin 4 ≃ {e : G.edgeSet // o.tail e = v ∨ o.head e = v}) := by
    intro v
    have hcard := (h4.2 v).1
    have : Finite {e : G.edgeSet // o.tail e = v ∨ o.head e = v} :=
      Nat.finite_of_card_ne_zero (by omega)
    exact ⟨(Finite.equivFinOfCardEq hcard).symm⟩
  let inc : ∀ v : G.vertexSet, Fin 4 ≃ {e : G.edgeSet // o.tail e = v ∨ o.head e = v} :=
    fun v ↦ Classical.choice (heq v)
  refine ⟨⟨h4.1, inc, fun v k ↦ ?_⟩⟩
  let f : Fin 3 ↪ {e : G.edgeSet // o.tail e = v ∨ o.head e = v} :=
    ⟨fun j ↦ inc v (k.succAbove j), (inc v).injective.comp Fin.succAbove_right_injective⟩
  exact (h4.2 v).2 f

private theorem axialSelfStress_eq_zero_at_joint_of_val_eq_zero {G : Graph V E}
    {pos : G.vertexSet → (Fin 3 → ℝ)} {o : G.Orientation}
    (d : FourValentEquivData pos o) {ω : AxialSelfStress pos o}
    (v : G.vertexSet) (k : Fin 4) (hk : ω.1 (d.incEquiv v k).1 = 0) :
    ∀ m : Fin 4, ω.1 (d.incEquiv v m).1 = 0 := by
  classical
  have hbd : vecBoundary o (Fin 3 → ℝ) (axialForceOfDensity pos o ω.1) v = 0 := by
    have hmem := (mem_axialSelfStress_iff pos o ω.1).mp ω.2
    rw [hmem, Finsupp.zero_apply]
  have hsum_v : vecBoundary o (Fin 3 → ℝ) (axialForceOfDensity pos o ω.1) v =
      ∑ m : Fin 4,
        (if o.head (d.incEquiv v m).1 = v then (1 : ℝ) else -1) •
          (ω.1 (d.incEquiv v m).1 •
            (pos (o.head (d.incEquiv v m).1) - pos (o.tail (d.incEquiv v m).1))) := by
    let g : G.edgeSet → (Fin 3 → ℝ) := fun e ↦
      (if o.head e = v then (1 : ℝ) else if o.tail e = v then -1 else 0) •
        (ω.1 e • (pos (o.head e) - pos (o.tail e)))
    have hbd_finsupp : vecBoundary o (Fin 3 → ℝ) (axialForceOfDensity pos o ω.1) v =
        ω.1.sum (fun e _ ↦ g e) := by
      have hterm : ∀ c : G.edgeSet →₀ ℝ,
          vecBoundary o (Fin 3 → ℝ) (axialForceOfDensity pos o c) v =
            c.sum (fun e r ↦
              (if o.head e = v then (1 : ℝ) else if o.tail e = v then -1 else 0) •
                (r • (pos (o.head e) - pos (o.tail e)))) := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c₁ c₂ h₁ h₂ =>
          rw [map_add, map_add, Finsupp.add_apply, h₁, h₂, ← Finsupp.sum_add_index']
          · intro e; simp
          · intro e r₁ r₂; simp [add_smul, smul_add]
        | single e r =>
          have hs : axialForceOfDensity pos o (Finsupp.single e r) =
              Finsupp.single e (r • (pos (o.head e) - pos (o.tail e))) := by
            ext f
            by_cases hfe : f = e
            · subst hfe; simp
            · simp [Finsupp.single_eq_of_ne hfe]
          rw [hs, vecBoundary_single, Finsupp.sum_single_index (by simp)]
          simp only [Finsupp.sub_apply]
          by_cases hh : o.head e = v
          · have ht : o.tail e ≠ v := fun htv ↦ d.loopless e (htv.trans hh.symm)
            simp [hh, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm ht)]
          · by_cases ht : o.tail e = v
            · simp [hh, ht, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hh)]
            · simp [hh, ht, Finsupp.single_eq_of_ne (Ne.symm hh),
                Finsupp.single_eq_of_ne (Ne.symm ht)]
      exact hterm ω.1
    rw [hbd_finsupp, Finsupp.sum]
    let incSet : Finset G.edgeSet :=
      Finset.univ.image (fun m : Fin 4 ↦ (d.incEquiv v m).1)
    have h1 : ∑ e ∈ ω.1.support, g e = ∑ e ∈ incSet ∪ ω.1.support, g e := by
      refine Finset.sum_subset Finset.subset_union_right fun e _ he ↦ ?_
      simp only [Finsupp.mem_support_iff, not_not] at he
      simp [g, he]
    have h2 : ∑ e ∈ incSet, g e = ∑ e ∈ incSet ∪ ω.1.support, g e := by
      refine Finset.sum_subset Finset.subset_union_left fun e _ he ↦ ?_
      have hnot_inc : ¬ (o.tail e = v ∨ o.head e = v) := by
        intro hinc
        apply he
        refine Finset.mem_image.mpr ⟨(d.incEquiv v).symm ⟨e, hinc⟩, Finset.mem_univ _, ?_⟩
        simp
      have hnt : o.tail e ≠ v := fun h ↦ hnot_inc (Or.inl h)
      have hnh : o.head e ≠ v := fun h ↦ hnot_inc (Or.inr h)
      simp [g, hnh, hnt]
    rw [h1, ← h2]
    have hinj : Function.Injective (fun m : Fin 4 ↦ (d.incEquiv v m).1) :=
      Subtype.val_injective.comp (d.incEquiv v).injective
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases (d.incEquiv v m).2 with htail | hhead
    · have hnh : o.head (d.incEquiv v m).1 ≠ v := fun hh ↦
        d.loopless _ (htail.trans hh.symm)
      simp [g, hnh, htail]
    · simp [g, hhead]
  rw [hsum_v, Fin.sum_univ_succAbove _ k] at hbd
  have hk_zero : (if o.head (d.incEquiv v k).1 = v then (1 : ℝ) else -1) •
      (ω.1 (d.incEquiv v k).1 •
        (pos (o.head (d.incEquiv v k).1) - pos (o.tail (d.incEquiv v k).1))) = 0 := by
    rw [hk, zero_smul, smul_zero]
  rw [hk_zero, zero_add] at hbd
  have hcomb : ∑ j : Fin 3,
      ((if o.head (d.incEquiv v (k.succAbove j)).1 = v then (1 : ℝ) else -1) *
        ω.1 (d.incEquiv v (k.succAbove j)).1) •
      (pos (o.head (d.incEquiv v (k.succAbove j)).1) -
        pos (o.tail (d.incEquiv v (k.succAbove j)).1)) = 0 := by
    rw [← hbd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul]
  have hli := (Fintype.linearIndependent_iff.mp (d.noThreeCoplanar v k)) _ hcomb
  intro m
  by_cases hmk : m = k
  · subst hmk; exact hk
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hmk
    subst hj
    have hj0 := hli j
    have hsgn : (if o.head (d.incEquiv v (k.succAbove j)).1 = v then (1 : ℝ) else -1) ≠ 0 := by
      split_ifs <;> norm_num
    exact (mul_eq_zero.mp hj0).resolve_left hsgn

/-- **Local zero propagation at a valence-4 no-three-coplanar joint**: if
`ω : AxialSelfStress pos o` vanishes on one bar `e` incident to `v`, then it vanishes on all bars
`e'` incident to `v`. -/
theorem axialSelfStress_eq_zero_at_joint_of_apply_eq_zero {G : Graph V E}
    {pos : G.vertexSet → (Fin 3 → ℝ)} {o : G.Orientation}
    (h4 : IsFourValentNoThreeCoplanar pos o) {ω : AxialSelfStress pos o}
    (v : G.vertexSet) {e : G.edgeSet} (he : o.tail e = v ∨ o.head e = v) (hωe : ω.1 e = 0)
    {e' : G.edgeSet} (he' : o.tail e' = v ∨ o.head e' = v) :
    ω.1 e' = 0 := by
  obtain ⟨d⟩ := h4.nonempty_data
  let k := (d.incEquiv v).symm ⟨e, he⟩
  have hk : ω.1 (d.incEquiv v k).1 = 0 := by simpa [k] using hωe
  have hall := axialSelfStress_eq_zero_at_joint_of_val_eq_zero d v k hk
  let m := (d.incEquiv v).symm ⟨e', he'⟩
  simpa [m] using hall m

/-- **Global zero propagation on connected valence-4 no-three-coplanar graphs**: if an axial
self-stress vanishes on a single bar `e₀`, it vanishes identically on the entire graph. -/
theorem axialSelfStress_eq_zero_of_apply_eq_zero {G : Graph V E} (hG : G.Connected)
    {pos : G.vertexSet → (Fin 3 → ℝ)} {o : G.Orientation}
    (h4 : IsFourValentNoThreeCoplanar pos o) {ω : AxialSelfStress pos o}
    {e₀ : G.edgeSet} (he₀ : ω.1 e₀ = 0) : ω = 0 := by
  obtain ⟨d⟩ := h4.nonempty_data
  have hvert : ∀ v : G.vertexSet, ∀ m : Fin 4, ω.1 (d.incEquiv v m).1 = 0 := by
    let u₀ : G.vertexSet := o.tail e₀
    have hu₀ : ∀ m : Fin 4, ω.1 (d.incEquiv u₀ m).1 = 0 := by
      let k₀ := (d.incEquiv u₀).symm ⟨e₀, Or.inl rfl⟩
      have hk₀ : ω.1 (d.incEquiv u₀ k₀).1 = 0 := by
        simpa [k₀] using he₀
      exact axialSelfStress_eq_zero_at_joint_of_val_eq_zero d u₀ k₀ hk₀
    have hreach : ∀ {x y : V}, G.Walk x y → ∀ (hx : x ∈ V(G)) (hy : y ∈ V(G)),
        (∀ m : Fin 4, ω.1 (d.incEquiv ⟨x, hx⟩ m).1 = 0) →
        (∀ m : Fin 4, ω.1 (d.incEquiv ⟨y, hy⟩ m).1 = 0) := by
      intro x y w
      induction w with
      | nil => intro hx hy h _; exact h _
      | @cons a b z e h p ih =>
        intro ha hz hA
        have hb : b ∈ V(G) := h.right_mem
        refine ih hb hz ?_
        let e' : G.edgeSet := ⟨e, h.edge_mem⟩
        have hincA : o.tail e' = ⟨a, ha⟩ ∨ o.head e' = ⟨a, ha⟩ := by
          rcases (o.isLink e').eq_and_eq_or_eq_and_eq h with ⟨ht, _⟩ | ⟨_, hh⟩
          · exact Or.inl (Subtype.ext ht)
          · exact Or.inr (Subtype.ext hh)
        have hincB : o.tail e' = ⟨b, hb⟩ ∨ o.head e' = ⟨b, hb⟩ := by
          rcases (o.isLink e').eq_and_eq_or_eq_and_eq h with ⟨_, hh⟩ | ⟨ht, _⟩
          · exact Or.inr (Subtype.ext hh)
          · exact Or.inl (Subtype.ext ht)
        let kA := (d.incEquiv ⟨a, ha⟩).symm ⟨e', hincA⟩
        have he'0 : ω.1 e' = 0 := by simpa [kA] using hA kA
        let kB := (d.incEquiv ⟨b, hb⟩).symm ⟨e', hincB⟩
        have hkB : ω.1 (d.incEquiv ⟨b, hb⟩ kB).1 = 0 := by simpa [kB] using he'0
        exact axialSelfStress_eq_zero_at_joint_of_val_eq_zero d ⟨b, hb⟩ kB hkB
    intro v
    obtain ⟨w, _⟩ := (hG.reachable u₀.2 v.2).exists_isPath
    exact hreach w u₀.2 v.2 hu₀
  ext e
  let k := (d.incEquiv (o.tail e)).symm ⟨e, Or.inl rfl⟩
  have hk := hvert (o.tail e) k
  simpa [k] using hk

/-- **Valence-4 No-Three-Coplanar Axial Uniqueness Theorem**: on any connected frame whose every
joint has valence 4 with no three coplanar incident bars, there is at most a 1-dimensional space
of purely axial states of self-stress (`Module.finrank ℝ (AxialSelfStress pos o) ≤ 1`). -/
theorem finrank_axialSelfStress_le_one_of_fourValent {G : Graph V E} (hG : G.Connected)
    {pos : G.vertexSet → (Fin 3 → ℝ)} {o : G.Orientation}
    (h4 : IsFourValentNoThreeCoplanar pos o) :
    Module.finrank ℝ (AxialSelfStress pos o) ≤ 1 := by
  by_cases hbot : AxialSelfStress pos o = ⊥
  · rw [hbot, finrank_bot]; exact Nat.zero_le 1
  · obtain ⟨ω, hωmem, hωne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hE_nonempty : Nonempty G.edgeSet := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      apply hωne
      ext e
      exact (hempty.false e).elim
    obtain ⟨e₀⟩ := hE_nonempty
    have hω0 : ω e₀ ≠ 0 := fun he ↦ hωne (Subtype.ext_iff.mp
      (axialSelfStress_eq_zero_of_apply_eq_zero hG h4 (ω := ⟨ω, hωmem⟩) he))
    refine finrank_le_one (⟨ω, hωmem⟩ : AxialSelfStress pos o) fun w ↦ ?_
    refine ⟨w.1 e₀ / ω e₀, ?_⟩
    rw [← sub_eq_zero]
    apply axialSelfStress_eq_zero_of_apply_eq_zero hG h4 (e₀ := e₀)
    simp [hω0]

/-- **Exact 1D criterion**: under valence-4 and no-three-coplanar, if a nonzero axial self-stress
`ω` exists, then `Module.finrank ℝ (AxialSelfStress pos o) = 1` and `ω` is nonzero on every bar. -/
theorem finrank_axialSelfStress_eq_one_of_ne_zero {G : Graph V E} (hG : G.Connected)
    {pos : G.vertexSet → (Fin 3 → ℝ)} {o : G.Orientation}
    (h4 : IsFourValentNoThreeCoplanar pos o) {ω : AxialSelfStress pos o} (hω : ω ≠ 0) :
    Module.finrank ℝ (AxialSelfStress pos o) = 1 ∧ ∀ e : G.edgeSet, ω.1 e ≠ 0 := by
  have hle := finrank_axialSelfStress_le_one_of_fourValent hG h4
  have hge : 1 ≤ Module.finrank ℝ (AxialSelfStress pos o) := by
    have h1 : Module.finrank ℝ (AxialSelfStress pos o) = 1 := by
      refine finrank_eq_one ω hω fun w ↦ ?_
      have hωne : ω.1 ≠ 0 := fun h ↦ hω (Subtype.ext h)
      have hE_nonempty : Nonempty G.edgeSet := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        apply hωne; ext e; exact (hempty.false e).elim
      obtain ⟨e₀⟩ := hE_nonempty
      have hω0 : ω.1 e₀ ≠ 0 := fun he ↦ hω (axialSelfStress_eq_zero_of_apply_eq_zero hG h4 he)
      refine ⟨w.1 e₀ / ω.1 e₀, ?_⟩
      rw [← sub_eq_zero]
      apply axialSelfStress_eq_zero_of_apply_eq_zero hG h4 (e₀ := e₀)
      simp [hω0]
    omega
  exact ⟨le_antisymm hle hge, fun e he ↦ hω (axialSelfStress_eq_zero_of_apply_eq_zero hG h4 he)⟩

end AxialSelfStressAndUniqueness

end Papers.arxiv_2603_12093
