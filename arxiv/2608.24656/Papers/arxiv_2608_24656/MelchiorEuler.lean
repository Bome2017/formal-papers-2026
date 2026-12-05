module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lenchner, Rik Sengupta, "In Search
   of Melchior's Ordinary Points", arXiv:2608.24656v1, https://arxiv.org/abs/2608.24656v1, DOI:
   https://doi.org/10.1080/00029890.2026.2686073. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24656.Defs
public import PaperLib.Geometry.HyperplaneArrangement.Melchior

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler's Relation in `ℝℙ²` and Melchior's Double-Counting Proof

Formalizes Section 3's projective Euler relation (`V - E + F = 1`, Equation (1)) and Section 4's
complete Melchior double-counting argument (Equations (2)–(8)) from *In Search of Melchior's
Ordinary Points* by Jonathan Lenchner and Rik Sengupta (`arXiv:2608.24656v1`):

* Projective cellular counts `projVertexCount` ($V$), `projEdgeCount` ($E$), and `projFaceCount`
  ($F$) of the antipodal quotient of a central essential 3D hyperplane arrangement, wall-chamber
  incidence `WallBoundsChamber`, face boundary degree `chamberDegree` ($\deg(f)$), projective
  face-side counts `projFaceSideCount` ($M_s$), and projective point multiplicity counts
  `projPointCount` ($N_k$) and total vertex count `projSingularVertexCount` ($V$) in
  `ℙ ℝ (Fin 3 → ℝ)`.
* Section 3 Equation (1) (`euler_formula_projective`): $V - E + F = 1$ in the real projective
  plane, derived from the 3D Euler–Zaslavsky characteristic formula by antipodal halving of
  $1$-dimensional, $2$-dimensional, and $3$-dimensional faces.
* Section 4 Equations (2)–(5):
  - Eq. (2): $\sum_{k=2}^n N_k = V$ (`sum_multiplicityCount_eq_projVertexCount`).
  - Eq. (3): $M_2 = 0$ (`projFaceSideCount_two_eq_zero`) and
    $\sum_{s=3}^n M_s = F$ (`sum_projFaceSideCount_eq_projFaceCount`).
  - Eq. (4): $2E = \sum_{k=2}^n 2k N_k$
    (`two_mul_projEdgeCount_eq_sum_two_mul_multiplicityCount`).
  - Eq. (5): every projective edge bounds exactly two faces
    (`card_chambers_bounded_by_wall_eq_two`), yielding $2E = \sum_{s=3}^n s M_s$
    (`two_mul_projEdgeCount_eq_sum_mul_projFaceSideCount`) and $3F \le 2E$.
* Section 4 Equations (6)–(8): Melchior's quantity
  $Y := \sum_{k=2}^n (3 - k) N_k + \sum_{s=3}^n (3 - s) M_s$ (`melchiorY`), its non-tautological
  evaluation $Y = 3(V - E + F) = 3$ (`melchiorY_eq_three_mul_euler`, `melchiorY_eq_three`),
  the exact Equation (8) expansion
  $3 = N_2 + \sum_{k=3}^n (3 - k) N_k + \sum_{s=3}^n (3 - s) M_s$
  (`three_eq_melchior_expansion`, `melchior_ordinary_points_exact`), and Melchior's lower bound
  $N_2 \ge 3$ on both central 3D hyperplane arrangements (`melchior_ordinary_points_central`) and
  non-pencil projective line arrangements in `ℝℙ²` (`melchior_ordinary_points_projective`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_24656

open Projectivization HyperplaneArrangement
open scoped LinearAlgebra.Projectivization Finset

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Part 1: Projective cellular counts (`V, E, F`), face degrees (`M_s`), and (`N_k`) -/

/-- The number $V$ of projective vertices induced by a finite central hyperplane arrangement `A`
in a 3D real vector space, defined as the cardinality of `intersectionLines A` (half of the $2V$
dimension-1 rays of `A`). -/
def projVertexCount [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : ℕ :=
  (HyperplaneArrangement.intersectionLines A).card

theorem projVertexCount_def [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    projVertexCount A = (HyperplaneArrangement.intersectionLines A).card := by rfl

/-- The number $E$ of projective edges induced by a finite central hyperplane arrangement `A`
in a 3D real vector space, defined as half the number of 2-dimensional wall faces
`FaceOfDim A 2`. -/
def projEdgeCount [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : ℕ :=
  Fintype.card (HyperplaneArrangement.FaceOfDim A 2) / 2

theorem projEdgeCount_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    projEdgeCount A = Fintype.card (HyperplaneArrangement.FaceOfDim A 2) / 2 := by rfl

/-- The number $F$ of projective 2D polygonal faces induced by a finite central hyperplane
arrangement `A` in a 3D real vector space, defined as half the number of 3-dimensional chambers
`FaceOfDim A 3`. -/
def projFaceCount [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : ℕ :=
  Fintype.card (HyperplaneArrangement.FaceOfDim A 3) / 2

theorem projFaceCount_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    projFaceCount A = Fintype.card (HyperplaneArrangement.FaceOfDim A 3) / 2 := by rfl

/-- Combinatorial wall-chamber incidence: a 2-dimensional face (wall) `W` bounds a 3-dimensional
chamber `C` if there is a hyperplane `i` on which `W` vanishes while agreeing with `C`'s sign on
all other hyperplanes. -/
def WallBoundsChamber (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (W : HyperplaneArrangement.FaceOfDim A 2)
    (C : HyperplaneArrangement.FaceOfDim A 3) : Prop :=
  ∃ i : ι, HyperplaneArrangement.signOfFace A W.1 i = 0 ∧
    ∀ j : ι, j ≠ i → HyperplaneArrangement.signOfFace A W.1 j =
      HyperplaneArrangement.signOfFace A C.1 j

theorem wallBoundsChamber_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (W : HyperplaneArrangement.FaceOfDim A 2) (C : HyperplaneArrangement.FaceOfDim A 3) :
    WallBoundsChamber A W C ↔
      ∃ i : ι, HyperplaneArrangement.signOfFace A W.1 i = 0 ∧
        ∀ j : ι, j ≠ i → HyperplaneArrangement.signOfFace A W.1 j =
          HyperplaneArrangement.signOfFace A C.1 j := Iff.rfl

/-- The boundary degree $\deg(f)$ of a 3-dimensional chamber `C` (corresponding to a projective
face $f = \{C, -C\}$), defined as the number of 2-dimensional walls bounding `C`. -/
def chamberDegree [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (C : HyperplaneArrangement.FaceOfDim A 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun W : HyperplaneArrangement.FaceOfDim A 2 ↦
    WallBoundsChamber A W C).card

theorem chamberDegree_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (C : HyperplaneArrangement.FaceOfDim A 3)
    [DecidablePred fun W : HyperplaneArrangement.FaceOfDim A 2 ↦ WallBoundsChamber A W C] :
    chamberDegree A C =
      (Finset.univ.filter fun W : HyperplaneArrangement.FaceOfDim A 2 ↦
        WallBoundsChamber A W C).card := by
  classical
  unfold chamberDegree
  congr 1
  ext W
  simp

/-- The number $M_s$ of projective faces bounded by exactly $s$ edges, defined as half the number
of 3-dimensional chambers of boundary degree $s$ (each projective face corresponds to an antipodal
pair $\{C, -C\}$ of equal degree). -/
def projFaceSideCount [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (s : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
    chamberDegree A C = s).card / 2

theorem projFaceSideCount_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (s : ℕ) :
    projFaceSideCount A s =
      (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
        chamberDegree A C = s).card / 2 := by
  classical
  rfl

/-- The number $N_k$ of vertices of a projective line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)` where
exactly $k$ lines of `𝒜` cross (`Projectivization.concurrencyCount 𝒜 k`). -/
def projPointCount (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) (k : ℕ) : ℕ :=
  Projectivization.concurrencyCount 𝒜 k

theorem projPointCount_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) (k : ℕ) :
    projPointCount 𝒜 k = Projectivization.concurrencyCount 𝒜 k := by rfl

@[simp] theorem projPointCount_two_eq_card_ordinaryPoints
    (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    projPointCount 𝒜 2 = (ordinaryPoints 𝒜).card := by
  rw [projPointCount_def, card_ordinaryPoints]

/-- The total number $V$ of intersection vertices (`singularPoints 𝒜`) of a projective line
arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)`. -/
def projSingularVertexCount (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) : ℕ :=
  (Projectivization.singularPoints 𝒜).card

theorem projSingularVertexCount_def (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    projSingularVertexCount 𝒜 = (Projectivization.singularPoints 𝒜).card := by rfl

/-! ### Part 2: Section 3 Equation (1) — Projective Euler relation `V - E + F = 1` -/

/-- Each projective vertex corresponds to an antipodal pair of 1-dimensional ray faces of `A`, so
`2 * V = |FaceOfDim A 1|`. -/
theorem two_mul_projVertexCount_eq_card_faceOfDim_one [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    2 * projVertexCount A = Fintype.card (HyperplaneArrangement.FaceOfDim A 1) := by
  rw [projVertexCount_def,
    HyperplaneArrangement.card_faceOfDim_one_dim_three hdim hsimple hess]

/-- Each projective edge corresponds to an antipodal pair of 2-dimensional sector faces of `A`, so
`2 * E = |FaceOfDim A 2|`. -/
theorem two_mul_projEdgeCount_eq_card_faceOfDim_two [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    2 * projEdgeCount A = Fintype.card (HyperplaneArrangement.FaceOfDim A 2) := by
  have := Fintype.ofFinite ι
  have h2 := HyperplaneArrangement.card_faceOfDim_two_dim_three hdim hsimple hess
  rw [projEdgeCount_def, h2]
  omega

/-- Each projective 2D face corresponds to an antipodal pair of 3-dimensional chambers of `A`, so
`2 * F = |FaceOfDim A 3|`. -/
theorem two_mul_projFaceCount_eq_card_faceOfDim_three [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    2 * projFaceCount A = Fintype.card (HyperplaneArrangement.FaceOfDim A 3) := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hcent : HyperplaneArrangement.IsCentral A :=
    ((HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple).1
  have heul := HyperplaneArrangement.euler_characteristic_faceOfDim A
  rw [hdim, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one,
    HyperplaneArrangement.card_faceOfDim_zero_of_isEssential hcent hess,
    ← two_mul_projVertexCount_eq_card_faceOfDim_one hdim hsimple hess,
    ← two_mul_projEdgeCount_eq_card_faceOfDim_two hdim hsimple hess] at heul
  norm_num at heul
  rw [projFaceCount_def]
  omega

/-- **Euler's Relation in the Real Projective Plane** (Section 3, Equation (1)):
For any finite simple essential central hyperplane arrangement `A` on a 3-dimensional real vector
space `V`, the projective vertex, edge, and face counts satisfy $V - E + F = 1$. -/
theorem euler_formula_projective [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    (projVertexCount A : ℤ) - (projEdgeCount A : ℤ) + (projFaceCount A : ℤ) = 1 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hcent : HyperplaneArrangement.IsCentral A :=
    ((HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple).1
  have heul := HyperplaneArrangement.euler_characteristic_faceOfDim A
  rw [hdim, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one,
    HyperplaneArrangement.card_faceOfDim_zero_of_isEssential hcent hess,
    ← two_mul_projVertexCount_eq_card_faceOfDim_one hdim hsimple hess,
    ← two_mul_projEdgeCount_eq_card_faceOfDim_two hdim hsimple hess,
    ← two_mul_projFaceCount_eq_card_faceOfDim_three hdim hsimple hess] at heul
  push_cast at heul
  linarith

/-! ### Part 3: Combinatorial wall-chamber geometry in 3D central essential arrangements -/

private lemma finrank_ker_eq_two [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) = 2 := by
  have hr : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by
      by_contra h; push Not at h; exact hf (LinearMap.ext h)
    exact ⟨(r / f v) • v, by simp [div_mul_cancel₀ _ hv]⟩
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, finrank_top, Module.finrank_self, hdim] at h
  omega

private lemma ker_eq_of_ker_le [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) {f g : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hle : LinearMap.ker f ≤ LinearMap.ker g) :
    LinearMap.ker f = LinearMap.ker g := by
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_ker_eq_two hdim hf, finrank_ker_eq_two hdim hg]

private lemma finrank_inf_ker_eq_pred [FiniteDimensional ℝ V]
    (S : Submodule ℝ V) {f : V →ₗ[ℝ] ℝ} {u : V} (huS : u ∈ S) (hfu : f u ≠ 0) :
    Module.finrank ℝ (S ⊓ LinearMap.ker f : Submodule ℝ V) + 1 = Module.finrank ℝ S := by
  let g : S →ₗ[ℝ] ℝ := f.comp S.subtype
  have hker : LinearMap.ker g = (S ⊓ LinearMap.ker f).comap S.subtype := by
    ext ⟨x, hx⟩; simp [g, LinearMap.mem_ker]
  have hker_fin : Module.finrank ℝ (LinearMap.ker g) =
      Module.finrank ℝ (S ⊓ LinearMap.ker f : Submodule ℝ V) := by
    rw [hker]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)
  have hr : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact ⟨(r / f u) • ⟨u, huS⟩, by simp [g, div_mul_cancel₀ _ hfu]⟩
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hr, finrank_top, Module.finrank_self, hker_fin] at h
  omega

private lemma finrank_le_finrank_iInf_ker_add_card [FiniteDimensional ℝ V]
    (g : ι → (V →ₗ[ℝ] ℝ)) (s : Finset ι) :
    Module.finrank ℝ V ≤ Module.finrank ℝ (⨅ i ∈ s, LinearMap.ker (g i) : Submodule ℝ V) +
      s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (g i) : Submodule ℝ V) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ (Submodule.mem_iInf _).mpr fun _ ↦
        (Submodule.mem_iInf _).mpr fun h ↦ (Finset.notMem_empty _ h).elim
    rw [htop, finrank_top, Finset.card_empty, add_zero]
  | @insert a s ha ih =>
    have hinf : (⨅ i ∈ insert a s, LinearMap.ker (g i) : Submodule ℝ V) =
        (⨅ i ∈ s, LinearMap.ker (g i)) ⊓ LinearMap.ker (g a) := by
      rw [Finset.iInf_insert, inf_comm]
    rw [hinf, Finset.card_insert_of_notMem ha]
    by_cases hle : (⨅ i ∈ s, LinearMap.ker (g i)) ≤ LinearMap.ker (g a)
    · rw [inf_eq_left.mpr hle]; omega
    · obtain ⟨u, huS, hua⟩ :
          ∃ u ∈ (⨅ i ∈ s, LinearMap.ker (g i) : Submodule ℝ V), g a u ≠ 0 := by
        by_contra h; push Not at h; exact hle fun u hu ↦ h u hu
      have := finrank_inf_ker_eq_pred (⨅ i ∈ s, LinearMap.ker (g i)) huS hua; omega

private lemma three_le_card_of_isEssential [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hess : HyperplaneArrangement.IsEssential A) :
    3 ≤ Fintype.card ι := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hle := finrank_le_finrank_iInf_ker_add_card (fun i ↦ (A i).1) Finset.univ
  have hbot : (⨅ i ∈ (Finset.univ : Finset ι), LinearMap.ker (A i).1 : Submodule ℝ V) = ⊥ := by
    have hess' : (⨅ i, LinearMap.ker (A i).1) = ⊥ :=
      (HyperplaneArrangement.isEssential_iff A).mp hess
    rw [← hess']
    exact le_antisymm
      (le_iInf fun i ↦ iInf_le_of_le i (iInf_le _ (Finset.mem_univ i)))
      (le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le _ i)
  rw [hdim, hbot, finrank_bot, zero_add, Finset.card_univ] at hle
  exact hle

private lemma chamber_sign_ne_zero [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (C : HyperplaneArrangement.FaceOfDim A 3) (i : ι) :
    HyperplaneArrangement.signOfFace A C.1 i ≠ 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  rcases (HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple with ⟨hcent, hnz, -⟩
  intro hi
  have hsub : HyperplaneArrangement.zeroSubspace A (HyperplaneArrangement.signOfFace A C.1) ≤
      LinearMap.ker (A i).1 := fun v hv ↦
    (HyperplaneArrangement.mem_zeroSubspace_iff ..).mp hv i hi
  have hfin := Submodule.finrank_mono hsub
  rw [← HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace hcent, C.2,
    finrank_ker_eq_two hdim ((HyperplaneArrangement.isNonzero_iff A).mp hnz i)] at hfin
  omega

private lemma existsUnique_zero_of_faceDim_two [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (W : HyperplaneArrangement.FaceOfDim A 2) :
    ∃! i : ι, HyperplaneArrangement.signOfFace A W.1 i = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  rcases (HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple with ⟨hcent, hnz, hinj⟩
  have hnz' := (HyperplaneArrangement.isNonzero_iff A).mp hnz
  have hex : ∃ i : ι, HyperplaneArrangement.signOfFace A W.1 i = 0 := by
    by_contra hall
    push Not at hall
    have htop : HyperplaneArrangement.zeroSubspace A (HyperplaneArrangement.signOfFace A W.1) =
        ⊤ := eq_top_iff.mpr fun v _ ↦
      (HyperplaneArrangement.mem_zeroSubspace_iff ..).mpr fun i hi ↦ (hall i hi).elim
    have hW := HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace hcent W.1
    rw [W.2, htop, finrank_top, hdim] at hW
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
  have hle_i₀ : HyperplaneArrangement.zeroSubspace A (HyperplaneArrangement.signOfFace A W.1) ≤
      LinearMap.ker (A i₀).1 := fun v hv ↦
    (HyperplaneArrangement.mem_zeroSubspace_iff ..).mp hv i₀ hi₀
  have hle_j : HyperplaneArrangement.zeroSubspace A (HyperplaneArrangement.signOfFace A W.1) ≤
      LinearMap.ker (A j).1 := fun v hv ↦
    (HyperplaneArrangement.mem_zeroSubspace_iff ..).mp hv j hj
  have hfin_W : Module.finrank ℝ
      (HyperplaneArrangement.zeroSubspace A (HyperplaneArrangement.signOfFace A W.1)) = 2 := by
    rw [← HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace hcent, W.2]
  have heq_i₀ := Submodule.eq_of_le_of_finrank_eq hle_i₀
    (by rw [hfin_W, finrank_ker_eq_two hdim (hnz' i₀)])
  have heq_j := Submodule.eq_of_le_of_finrank_eq hle_j
    (by rw [hfin_W, finrank_ker_eq_two hdim (hnz' j)])
  exact hinj (heq_j.symm.trans heq_i₀)

private lemma signVector_neg {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : HyperplaneArrangement.IsCentral A) (x : V) :
    HyperplaneArrangement.signVector A (-x) =
      fun i ↦ -(HyperplaneArrangement.signVector A x i) := by
  funext i
  rw [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
    HyperplaneArrangement.eval_eq_of_isCentral hcent,
    HyperplaneArrangement.eval_eq_of_isCentral hcent,
    map_neg, Left.sign_neg]

private lemma zeroSubspace_neg (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) :
    HyperplaneArrangement.zeroSubspace A (fun i ↦ -(σ i)) =
      HyperplaneArrangement.zeroSubspace A σ := by
  ext v
  simp only [HyperplaneArrangement.mem_zeroSubspace_iff]
  constructor
  · intro h i hi; exact h i (by simp [hi])
  · intro h i hi; exact h i (by cases hσ : σ i <;> simp [hσ] at hi ⊢)

private def antipodalFaceOfDim [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : HyperplaneArrangement.IsCentral A) {k : ℕ}
    (F : HyperplaneArrangement.FaceOfDim A k) : HyperplaneArrangement.FaceOfDim A k :=
  ⟨HyperplaneArrangement.faceAt A (-F.1.2.1.choose), by
    rw [HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace hcent,
      HyperplaneArrangement.signOfFace_faceAt, signVector_neg hcent,
      ← HyperplaneArrangement.signOfFace_eq_signVector F.1.2.1.choose_spec,
      zeroSubspace_neg, ← HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace hcent, F.2]⟩

private lemma signOfFace_antipodalFaceOfDim [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : HyperplaneArrangement.IsCentral A) {k : ℕ}
    (F : HyperplaneArrangement.FaceOfDim A k) :
    HyperplaneArrangement.signOfFace A (antipodalFaceOfDim hcent F).1 =
      fun i ↦ -(HyperplaneArrangement.signOfFace A F.1 i) := by
  simp only [antipodalFaceOfDim, HyperplaneArrangement.signOfFace_faceAt,
    signVector_neg hcent, ← HyperplaneArrangement.signOfFace_eq_signVector F.1.2.1.choose_spec]

private lemma antipodalFaceOfDim_involutive [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : HyperplaneArrangement.IsCentral A) {k : ℕ}
    (F : HyperplaneArrangement.FaceOfDim A k) :
    antipodalFaceOfDim hcent (antipodalFaceOfDim hcent F) = F := by
  apply HyperplaneArrangement.FaceOfDim.ext
  apply HyperplaneArrangement.signOfFace_injective A
  funext i
  simp only [signOfFace_antipodalFaceOfDim, neg_neg]

private lemma antipodalFaceOfDim_ne_self_of_dim_three [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) (C : HyperplaneArrangement.FaceOfDim A 3) :
    antipodalFaceOfDim ((HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple).1 C ≠ C := by
  have := Fintype.ofFinite ι
  have hcard : 3 ≤ Fintype.card ι := three_le_card_of_isEssential hdim hess
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hne
  intro hEq
  have hsign := congrFun (congrArg (fun F : HyperplaneArrangement.FaceOfDim A 3 ↦
    HyperplaneArrangement.signOfFace A F.1) hEq) i₀
  rw [signOfFace_antipodalFaceOfDim] at hsign
  have hnz := chamber_sign_ne_zero hdim hsimple C i₀
  cases hc : HyperplaneArrangement.signOfFace A C.1 i₀ <;> simp [hc] at hsign hnz

private lemma wallBoundsChamber_antipodal_iff [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : HyperplaneArrangement.IsCentral A)
    (W : HyperplaneArrangement.FaceOfDim A 2) (C : HyperplaneArrangement.FaceOfDim A 3) :
    WallBoundsChamber A (antipodalFaceOfDim hcent W) (antipodalFaceOfDim hcent C) ↔
      WallBoundsChamber A W C := by
  simp only [WallBoundsChamber, signOfFace_antipodalFaceOfDim]
  constructor
  · rintro ⟨i, hi, hj⟩
    refine ⟨i, by cases hw : HyperplaneArrangement.signOfFace A W.1 i <;> simp [hw] at hi ⊢,
      fun j hji ↦ neg_inj.mp (hj j hji)⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨i, by simp [hi], fun j hji ↦ congrArg Neg.neg (hj j hji)⟩

private lemma chamberDegree_antipodal [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : HyperplaneArrangement.IsCentral A) (C : HyperplaneArrangement.FaceOfDim A 3) :
    chamberDegree A (antipodalFaceOfDim hcent C) = chamberDegree A C := by
  classical
  rw [chamberDegree_def, chamberDegree_def]
  refine Finset.card_bij (fun W _ ↦ antipodalFaceOfDim hcent W) ?_ ?_ ?_
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
    have h1 := (wallBoundsChamber_antipodal_iff hcent (antipodalFaceOfDim hcent W) C).mpr
    rw [antipodalFaceOfDim_involutive] at h1
    exact (wallBoundsChamber_antipodal_iff hcent (antipodalFaceOfDim hcent W) C).mp
      (by rwa [antipodalFaceOfDim_involutive])
  · intro W₁ _ W₂ _ hEq
    have := congrArg (antipodalFaceOfDim hcent) hEq
    rwa [antipodalFaceOfDim_involutive, antipodalFaceOfDim_involutive] at this
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    refine ⟨antipodalFaceOfDim hcent W, ?_, antipodalFaceOfDim_involutive hcent W⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (wallBoundsChamber_antipodal_iff hcent W C).mpr hW

private lemma even_card_of_fixed_point_free_involution {α : Type*}
    (S : Finset α) (f : α → α) (hf_mem : ∀ x ∈ S, f x ∈ S)
    (hf_inv : ∀ x ∈ S, f (f x) = x) (hf_ne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · let S' := (S.erase a).erase (f a)
      have hfa : f a ∈ S := hf_mem a ha
      have hne : f a ≠ a := hf_ne a ha
      have hfa_er : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
      have hcard : S.card = S'.card + 2 := by
        have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hfa_er
        omega
      have hS'_mem : ∀ x ∈ S', f x ∈ S' := fun x hx ↦ by
        simp only [S', Finset.mem_erase] at hx ⊢
        refine ⟨fun h1 ↦ hx.2.1 ?_, fun h2 ↦ hx.1 ?_, hf_mem x hx.2.2⟩
        · have := congrArg f h1
          rwa [hf_inv x hx.2.2, hf_inv a ha] at this
        · have := congrArg f h2
          rwa [hf_inv x hx.2.2] at this
      have hS'_sub : S' ⊆ S := fun x hx ↦
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have heven' : Even S'.card :=
        ih S'.card (by omega) S' hS'_mem
          (fun x hx ↦ hf_inv x (hS'_sub hx))
          (fun x hx ↦ hf_ne x (hS'_sub hx)) rfl
      rw [hcard]
      exact heven'.add even_two

/-- Each projective face-side count $M_s$ is half the number of 3-dimensional chambers of boundary
degree $s$: $2 M_s = |\{C \in \mathrm{FaceOfDim}(A, 3) \mid \deg(C) = s\}|$. -/
theorem two_mul_projFaceSideCount_eq_card_chambers [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) (s : ℕ) :
    2 * projFaceSideCount A s =
      (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
        chamberDegree A C = s).card := by
  classical
  have hcent : HyperplaneArrangement.IsCentral A :=
    ((HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple).1
  let S := Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦ chamberDegree A C = s
  have heven : Even S.card := even_card_of_fixed_point_free_involution S
    (antipodalFaceOfDim hcent)
    (fun C hC ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      rw [chamberDegree_antipodal hcent C, hC])
    (fun C _ ↦ antipodalFaceOfDim_involutive hcent C)
    (fun C _ ↦ antipodalFaceOfDim_ne_self_of_dim_three hdim hsimple hess C)
  rcases heven with ⟨m, hm⟩
  rw [projFaceSideCount_def]
  change 2 * (S.card / 2) = S.card
  omega

/-- Every 2-dimensional wall `W` of a finite simple essential central arrangement `A` in `ℝ³`
bounds **exactly 2** 3-dimensional chambers (one on each side of the unique hyperplane containing
`W`). -/
theorem card_chambers_bounded_by_wall_eq_two [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (W : HyperplaneArrangement.FaceOfDim A 2)
    [DecidablePred fun C : HyperplaneArrangement.FaceOfDim A 3 ↦ WallBoundsChamber A W C] :
    (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
      WallBoundsChamber A W C).card = 2 := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  rcases (HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple with ⟨hcent, hnz, -⟩
  have hnz' := (HyperplaneArrangement.isNonzero_iff A).mp hnz
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := existsUnique_zero_of_faceDim_two hdim hsimple W
  have hW_nz : ∀ j : ι, j ≠ i₀ → HyperplaneArrangement.signOfFace A W.1 j ≠ 0 := fun j hji hj0 ↦
    hji (hi₀_uniq j hj0)
  -- Upper bound `≤ 2` via injectivity of `signOfFace`
  have hle2 :
      (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
        WallBoundsChamber A W C).card ≤ 2 := by
    have hinj : Set.InjOn (fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
        HyperplaneArrangement.signOfFace A C.1)
        (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
          WallBoundsChamber A W C) :=
      fun _ _ _ _ hEq ↦ HyperplaneArrangement.FaceOfDim.ext
        (HyperplaneArrangement.signOfFace_injective A hEq)
    rw [← Finset.card_image_of_injOn hinj]
    let τ₁ : ι → SignType := Function.update (HyperplaneArrangement.signOfFace A W.1) i₀ 1
    let τ₂ : ι → SignType := Function.update (HyperplaneArrangement.signOfFace A W.1) i₀ (-1)
    refine (Finset.card_le_card (t := ({τ₁, τ₂} : Finset (ι → SignType))) ?_).trans
      Finset.card_le_two
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨C, hC, rfl⟩
    rcases (Finset.mem_filter.mp hC).2 with ⟨i, hi, hj⟩
    have hii₀ : i = i₀ := hi₀_uniq i hi
    subst hii₀
    rw [Finset.mem_insert, Finset.mem_singleton]
    cases hci : HyperplaneArrangement.signOfFace A C.1 i with
    | zero => exact (chamber_sign_ne_zero hdim hsimple C i hci).elim
    | pos =>
      left; funext j; by_cases hji : j = i
      · subst hji; simp [τ₁, hci]
      · simp [τ₁, Function.update_of_ne hji, hj j hji]
    | neg =>
      right; funext j; by_cases hji : j = i
      · subst hji; simp [τ₂, hci]
      · simp [τ₂, Function.update_of_ne hji, hj j hji]
  -- Lower bound `≥ 2`: perturb a point `w ∈ W` slightly along `±u` with `(A i₀).1 u > 0`
  obtain ⟨w, hw⟩ := W.1.2.1
  have hw_sign : HyperplaneArrangement.signVector A w = HyperplaneArrangement.signOfFace A W.1 :=
    (HyperplaneArrangement.signOfFace_eq_signVector hw).symm
  have hwi₀ : (A i₀).1 w = 0 := by
    have h := congrFun hw_sign i₀
    rw [hi₀, HyperplaneArrangement.signVector_apply,
      HyperplaneArrangement.eval_eq_of_isCentral hcent] at h
    exact sign_eq_zero_iff.mp h
  have hwj_nz : ∀ j : ι, j ≠ i₀ → (A j).1 w ≠ 0 := fun j hji h0 ↦ by
    have h := congrFun hw_sign j
    rw [HyperplaneArrangement.signVector_apply,
      HyperplaneArrangement.eval_eq_of_isCentral hcent, h0, sign_zero] at h
    exact hW_nz j hji h.symm
  obtain ⟨u, hu_pos⟩ : ∃ u : V, 0 < (A i₀).1 u := by
    obtain ⟨v, hv⟩ : ∃ v : V, (A i₀).1 v ≠ 0 := by
      by_contra h; push Not at h; exact hnz' i₀ (LinearMap.ext h)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨-v, by rw [map_neg]; linarith⟩
    · exact ⟨v, hgt⟩
  let ratios : Finset ℝ :=
    insert 1 ((Finset.univ.erase i₀).image fun j ↦ |(A j).1 w| / (2 * (|(A j).1 u| + 1)))
  let ε : ℝ := ratios.min' (Finset.insert_nonempty 1 _)
  have hε_pos : 0 < ε := (Finset.lt_min'_iff ..).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr'
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      exact div_pos (abs_pos.mpr (hwj_nz j hne)) (by positivity)
  have hstep : ∀ sgn : ℝ, |sgn| = 1 → ∀ j : ι, j ≠ i₀ →
      HyperplaneArrangement.signVector A (w + (sgn * ε) • u) j =
        HyperplaneArrangement.signOfFace A W.1 j := fun sgn hsgn j hji ↦ by
    have hmem : |(A j).1 w| / (2 * (|(A j).1 u| + 1)) ∈ ratios :=
      Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
    have hbd : ε * (2 * (|(A j).1 u| + 1)) ≤ |(A j).1 w| :=
      (le_div_iff₀ (by positivity : 0 < 2 * (|(A j).1 u| + 1))).mp (Finset.min'_le ratios _ hmem)
    have habs : |sgn * ε * (A j).1 u| ≤ ε * |(A j).1 u| := by
      rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
    have hlt_abs : |sgn * ε * (A j).1 u| < |(A j).1 w| := by
      nlinarith [hε_pos, abs_nonneg ((A j).1 u)]
    rw [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.eval_eq_of_isCentral hcent,
      map_add, map_smul, smul_eq_mul, ← hw_sign, HyperplaneArrangement.signVector_apply,
      HyperplaneArrangement.eval_eq_of_isCentral hcent]
    rcases lt_or_gt_of_ne (hwj_nz j hji) with hneg | hpos
    · have h1 : (A j).1 w + sgn * ε * (A j).1 u < 0 := by
        rw [abs_of_neg hneg] at hlt_abs
        linarith [(abs_lt.mp hlt_abs).2]
      rw [sign_neg h1, sign_neg hneg]
    · have h1 : 0 < (A j).1 w + sgn * ε * (A j).1 u := by
        rw [abs_of_pos hpos] at hlt_abs
        linarith [(abs_lt.mp hlt_abs).1]
      rw [sign_pos h1, sign_pos hpos]
  have hmk : ∀ (sgn : ℝ), |sgn| = 1 →
      ∃ C : HyperplaneArrangement.FaceOfDim A 3,
        HyperplaneArrangement.signOfFace A C.1 i₀ = SignType.sign sgn ∧
        WallBoundsChamber A W C := fun sgn hsgn ↦ by
    let x : V := w + (sgn * ε) • u
    have hxi₀ : HyperplaneArrangement.signVector A x i₀ = SignType.sign sgn := by
      rw [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.eval_eq_of_isCentral hcent]
      simp only [x, map_add, map_smul, smul_eq_mul, hwi₀, zero_add]
      have hpos : 0 < ε * (A i₀).1 u := mul_pos hε_pos hu_pos
      rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
      · rw [one_mul, sign_pos hpos, sign_one]
      · rw [neg_mul, one_mul, neg_mul, sign_neg (by linarith : -(ε * (A i₀).1 u) < 0),
          Left.sign_neg, sign_one]
    have hx_nz : ∀ j : ι, HyperplaneArrangement.signVector A x j ≠ 0 := fun j ↦ by
      by_cases hji : j = i₀
      · subst hji; rw [hxi₀]
        rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> simp
      · rw [hstep sgn hsgn j hji]; exact hW_nz j hji
    have hdim3 : HyperplaneArrangement.faceDim (HyperplaneArrangement.faceAt A x).1 = 3 := by
      rw [HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace hcent,
        HyperplaneArrangement.signOfFace_faceAt]
      have htop : HyperplaneArrangement.zeroSubspace A (HyperplaneArrangement.signVector A x) =
          ⊤ := eq_top_iff.mpr fun v _ ↦
        (HyperplaneArrangement.mem_zeroSubspace_iff ..).mpr fun j hj ↦ (hx_nz j hj).elim
      rw [htop, finrank_top, hdim]
    refine ⟨⟨HyperplaneArrangement.faceAt A x, hdim3⟩, ?_, ?_⟩
    · rw [HyperplaneArrangement.signOfFace_faceAt, hxi₀]
    · exact ⟨i₀, hi₀, fun j hji ↦ by
        rw [HyperplaneArrangement.signOfFace_faceAt, hstep sgn hsgn j hji]⟩
  obtain ⟨C₁, hC₁s, hC₁b⟩ := hmk 1 (by norm_num)
  obtain ⟨C₂, hC₂s, hC₂b⟩ := hmk (-1) (by norm_num)
  have hne12 : C₁ ≠ C₂ := fun hEq ↦ by
    have h := congrArg (fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
      HyperplaneArrangement.signOfFace A C.1 i₀) hEq
    rw [hC₁s, hC₂s] at h
    norm_num at h
  have hge2 : 2 ≤
      (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
        WallBoundsChamber A W C).card := by
    have hsub : ({C₁, C₂} : Finset (HyperplaneArrangement.FaceOfDim A 3)) ⊆
        Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
          WallBoundsChamber A W C := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hC with rfl | rfl <;> assumption
    calc 2 = ({C₁, C₂} : Finset (HyperplaneArrangement.FaceOfDim A 3)).card :=
          (Finset.card_pair hne12).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

private lemma exists_wall_of_minimal_defining [Finite ι] [DecidableEq ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3)
    (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    {C : HyperplaneArrangement.FaceOfDim A 3} {x₀ : V} (hx₀ : x₀ ∈ C.1.1)
    {I : Finset ι} {i : ι} (hiI : i ∈ I) (g : ι → (V →ₗ[ℝ] ℝ))
    (hg_ker : ∀ j, LinearMap.ker (g j) = LinearMap.ker (A j).1)
    (hg_pos_iff : ∀ j x,
      0 < g j x ↔ HyperplaneArrangement.signVector A x j = HyperplaneArrangement.signOfFace A C.1 j)
    (hC_nz : ∀ j, HyperplaneArrangement.signOfFace A C.1 j ≠ 0)
    (hI_def : ∀ x : V, (∀ k ∈ I, 0 < g k x) → ∀ j : ι, 0 < g j x)
    (hnot_def : ¬ ∀ x : V, (∀ k ∈ I.erase i, 0 < g k x) → ∀ j : ι, 0 < g j x) :
    ∃ W : HyperplaneArrangement.FaceOfDim A 2,
      HyperplaneArrangement.signOfFace A W.1 =
        Function.update (HyperplaneArrangement.signOfFace A C.1) i 0 := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  rcases (HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple with ⟨hcent, hnz, hinj⟩
  have hnz' := (HyperplaneArrangement.isNonzero_iff A).mp hnz
  let σ := HyperplaneArrangement.signOfFace A C.1
  have hx₀_pos : ∀ j, 0 < g j x₀ := fun j ↦
    (hg_pos_iff j x₀).mpr (congrFun (HyperplaneArrangement.signOfFace_eq_signVector hx₀).symm j)
  push Not at hnot_def
  obtain ⟨y, hyI, j₀, hj₀⟩ := hnot_def
  have hiy : g i y ≤ 0 := by
    by_contra hpos; push Not at hpos
    linarith [hI_def y (fun k hk ↦
      if hki : k = i then hki ▸ hpos else hyI k (Finset.mem_erase.mpr ⟨hki, hk⟩)) j₀]
  let t₀ := g i x₀ / (g i x₀ - g i y)
  have hden : 0 < g i x₀ - g i y := by linarith [hx₀_pos i]
  have ht₀_pos : 0 < t₀ := div_pos (hx₀_pos i) hden
  have ht₀_le : t₀ ≤ 1 := (div_le_one hden).mpr (by linarith)
  let z : V := (1 - t₀) • x₀ + t₀ • y
  have hgz_i : g i z = 0 := by
    simp only [z, map_add, map_smul, smul_eq_mul, t₀]; field_simp; ring
  have hgz_I : ∀ k ∈ I.erase i, 0 < g k z := fun k hk ↦ by
    simp only [z, map_add, map_smul, smul_eq_mul]
    linarith [mul_nonneg (by linarith : 0 ≤ 1 - t₀) (hx₀_pos k).le, mul_pos ht₀_pos (hyI k hk)]
  have hnonneg : ∀ w : V, g i w = 0 → (∀ k ∈ I.erase i, 0 < g k w) → ∀ j : ι, 0 ≤ g j w := by
    intro w hwi hwI j; by_contra hneg; push Not at hneg
    let s := (-g j w) / (2 * g j x₀)
    have hs_pos : 0 < s := div_pos (neg_pos.mpr hneg) (by linarith [hx₀_pos j])
    have hpj := hI_def (w + s • x₀) (fun k hk ↦ by
      rw [map_add, map_smul, smul_eq_mul]; by_cases hki : k = i
      · subst hki; rw [hwi, zero_add]; exact mul_pos hs_pos (hx₀_pos k)
      · exact add_pos (hwI k (Finset.mem_erase.mpr ⟨hki, hk⟩)) (mul_pos hs_pos (hx₀_pos k))) j
    rw [map_add, map_smul, smul_eq_mul] at hpj
    have hcalc : g j w + s * g j x₀ = g j w / 2 := by
      simp only [s]; field_simp [(hx₀_pos j).ne']; ring
    linarith
  have hgz_pos : ∀ j : ι, j ≠ i → 0 < g j z := fun j hji ↦ by
    rcases eq_or_lt_of_le (hnonneg z hgz_i hgz_I j) with hzero | hpos
    · exfalso
      obtain ⟨u, hui, huj⟩ : ∃ u : V, g i u = 0 ∧ g j u ≠ 0 := by
        by_contra h; push Not at h
        exact hinj.ne hji.symm (ker_eq_of_ker_le hdim (hnz' i) (hnz' j)
          (by rw [← hg_ker, ← hg_ker]; exact fun u hu ↦ h u hu))
      let S : Finset ℝ := insert 1 ((I.erase i).image fun k ↦ g k z / (2 * (|g k u| + 1)))
      let δ := S.min' (Finset.insert_nonempty 1 _)
      have hδ_pos : 0 < δ := (Finset.lt_min'_iff ..).mpr fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact zero_lt_one
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr'
          exact div_pos (hgz_I k hk) (by positivity)
      have hδ_step : ∀ sgn : ℝ, |sgn| = 1 → ∀ k ∈ I.erase i, 0 < g k (z + (sgn * δ) • u) :=
        fun sgn hsgn k hk ↦ by
          rw [map_add, map_smul, smul_eq_mul]
          have hbd : δ * (2 * (|g k u| + 1)) ≤ g k z :=
            (le_div_iff₀ (by positivity : 0 < 2 * (|g k u| + 1))).mp
              (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)))
          have habs : |sgn * δ * g k u| ≤ δ * |g k u| := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
          nlinarith [hgz_I k hk, (abs_le.mp habs).1]
      have h1 := hnonneg (z + (1 * δ) • u) (by simp [hgz_i, hui]) (hδ_step 1 (by norm_num)) j
      have h2 := hnonneg (z + ((-1) * δ) • u) (by simp [hgz_i, hui])
        (hδ_step (-1) (by norm_num)) j
      simp only [map_add, map_smul, smul_eq_mul, ← hzero, zero_add, one_mul, neg_mul] at h1 h2
      exact huj (by nlinarith)
    · exact hpos
  have hsign_z : HyperplaneArrangement.signVector A z = Function.update σ i 0 := by
    funext j; by_cases hji : j = i
    · subst hji
      rw [Function.update_self, HyperplaneArrangement.signVector_apply,
        HyperplaneArrangement.eval_eq_of_isCentral hcent]
      simp [LinearMap.mem_ker.mp (hg_ker j ▸ LinearMap.mem_ker.mpr hgz_i)]
    · rw [Function.update_of_ne hji]; exact (hg_pos_iff j z).mp (hgz_pos j hji)
  refine ⟨⟨HyperplaneArrangement.faceAt A z, ?_⟩,
    by rw [HyperplaneArrangement.signOfFace_faceAt, hsign_z]⟩
  rw [HyperplaneArrangement.faceDim_eq_finrank_zeroSubspace hcent,
    HyperplaneArrangement.signOfFace_faceAt, hsign_z,
    show HyperplaneArrangement.zeroSubspace A (Function.update σ i 0) = LinearMap.ker (A i).1 from
      le_antisymm
        (fun v hv ↦ (HyperplaneArrangement.mem_zeroSubspace_iff ..).mp hv i
          (Function.update_self i 0 σ))
        (fun v hv ↦ (HyperplaneArrangement.mem_zeroSubspace_iff ..).mpr fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; exact hv
          · rw [Function.update_of_ne hji] at hj; exact (hC_nz j hj).elim),
    finrank_ker_eq_two hdim (hnz' i)]

/-- Every 3-dimensional chamber of a finite simple essential central arrangement in `ℝ³` has at
least 3 bounding 2-dimensional walls ($\deg(f) \ge 3$). -/
theorem three_le_chamberDegree [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) (C : HyperplaneArrangement.FaceOfDim A 3) :
    3 ≤ chamberDegree A C := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  rcases (HyperplaneArrangement.isSimpleCentral_iff A).mp hsimple with ⟨hcent, -, -⟩
  let σ := HyperplaneArrangement.signOfFace A C.1
  have hC_nz : ∀ i : ι, σ i ≠ 0 := chamber_sign_ne_zero hdim hsimple C
  obtain ⟨x₀, hx₀⟩ := C.1.2.1
  let g : ι → (V →ₗ[ℝ] ℝ) := fun i ↦ if σ i = 1 then (A i).1 else -(A i).1
  have hg_ker : ∀ i, LinearMap.ker (g i) = LinearMap.ker (A i).1 := fun i ↦ by
    dsimp only [g]; split_ifs <;> [rfl; (ext v; simp [LinearMap.mem_ker])]
  have hg_pos_iff : ∀ (i : ι) (x : V),
      0 < g i x ↔ HyperplaneArrangement.signVector A x i = σ i := fun i x ↦ by
    dsimp only [g]; cases hσi : σ i with
    | zero => exact (hC_nz i hσi).elim
    | pos =>
      simp [HyperplaneArrangement.signVector_apply,
        HyperplaneArrangement.eval_eq_of_isCentral hcent, sign_eq_one_iff]
    | neg =>
      simp [HyperplaneArrangement.signVector_apply,
        HyperplaneArrangement.eval_eq_of_isCentral hcent, sign_eq_neg_one_iff]
  have hx₀_pos : ∀ i, 0 < g i x₀ := fun i ↦
    (hg_pos_iff i x₀).mpr (congrFun (HyperplaneArrangement.signOfFace_eq_signVector hx₀).symm i)
  let defines : Finset ι → Prop := fun I ↦ ∀ x : V, (∀ i ∈ I, 0 < g i x) → ∀ j : ι, 0 < g j x
  obtain ⟨I, hI_mem, hI_min⟩ := (Finset.univ.filter defines).exists_min_image Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx j ↦ hx j (Finset.mem_univ j)⟩⟩
  have hI_def : defines I := (Finset.mem_filter.mp hI_mem).2
  have hI_ge3 : 3 ≤ I.card := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < Module.finrank ℝ (⨅ i ∈ I, LinearMap.ker (g i) : Submodule ℝ V) := by
      have := finrank_le_finrank_iInf_ker_add_card g I; omega
    obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (⨅ i ∈ I, LinearMap.ker (g i) : Submodule ℝ V)) fun hb ↦ by
        rw [hb, finrank_bot] at hpos; omega
    obtain ⟨j, hjv⟩ : ∃ j : ι, g j v ≠ 0 := by
      by_contra hall; push Not at hall
      have hess' : (⨅ i, LinearMap.ker (A i).1) = ⊥ :=
        (HyperplaneArrangement.isEssential_iff A).mp hess
      exact hv0 ((Submodule.mem_bot ℝ).mp <| hess' ▸ (Submodule.mem_iInf _).mpr fun j ↦
        hg_ker j ▸ hall j)
    have hxtj := hI_def (x₀ + (-(g j x₀) / g j v) • v) (fun i hi ↦ by
      have hvi : g i v = 0 := LinearMap.mem_ker.mp
        (((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hvI i)) hi)
      rw [map_add, map_smul, hvi, smul_zero, add_zero]; exact hx₀_pos i) j
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hjv] at hxtj; linarith
  have hwall_of_mem : ∀ i ∈ I,
      ∃ W : HyperplaneArrangement.FaceOfDim A 2,
        HyperplaneArrangement.signOfFace A W.1 = Function.update σ i 0 :=
    fun i hiI ↦ exists_wall_of_minimal_defining hdim hsimple hx₀ hiI g hg_ker hg_pos_iff hC_nz
      hI_def fun hdef ↦ by
        have hle := hI_min (I.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdef⟩)
        have hlt := Finset.card_erase_lt_of_mem hiI; omega
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  let wOf : ι → HyperplaneArrangement.FaceOfDim A 2 := fun i ↦
    if hi : i ∈ I then (hwall_of_mem i hi).choose
    else (hwall_of_mem hIne.choose hIne.choose_spec).choose
  have hwOf_sign : ∀ i ∈ I,
      HyperplaneArrangement.signOfFace A (wOf i).1 = Function.update σ i 0 := fun i hi ↦ by
    simp only [wOf, hi, ↓reduceDIte]; exact (hwall_of_mem i hi).choose_spec
  have hwOf_inj : Set.InjOn wOf I := fun i₁ hi₁ i₂ hi₂ hEq ↦ by
    by_contra hne
    have h0 : HyperplaneArrangement.signOfFace A (wOf i₁).1 i₁ = 0 := by
      rw [hwOf_sign i₁ hi₁, Function.update_self]
    rw [hEq, hwOf_sign i₂ hi₂, Function.update_of_ne hne] at h0; exact hC_nz i₁ h0
  rw [chamberDegree_def]
  calc 3 ≤ I.card := hI_ge3
    _ = (I.image wOf).card := (Finset.card_image_of_injOn hwOf_inj).symm
    _ ≤ _ := Finset.card_le_card fun W hW ↦ by
        rcases Finset.mem_image.mp hW with ⟨i, hi, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, ?_, ?_⟩⟩
        · rw [hwOf_sign i hi, Function.update_self]
        · intro j hji; rw [hwOf_sign i hi, Function.update_of_ne hji]

/-- Every 3-dimensional chamber has at most `Fintype.card ι` bounding walls (at most one per
hyperplane of `A`). -/
theorem chamberDegree_le_card [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (C : HyperplaneArrangement.FaceOfDim A 3) :
    chamberDegree A C ≤ Fintype.card ι := by
  classical
  rw [chamberDegree_def]
  let idxOf : HyperplaneArrangement.FaceOfDim A 2 → ι := fun W ↦
    (existsUnique_zero_of_faceDim_two hdim hsimple W).choose
  have hidx_zero : ∀ W, HyperplaneArrangement.signOfFace A W.1 (idxOf W) = 0 := fun W ↦
    (existsUnique_zero_of_faceDim_two hdim hsimple W).choose_spec.1
  have hinj : Set.InjOn idxOf
      (Finset.univ.filter fun W : HyperplaneArrangement.FaceOfDim A 2 ↦
        WallBoundsChamber A W C) := by
    intro W₁ hW₁ W₂ hW₂ hEq
    rcases (Finset.mem_filter.mp hW₁).2 with ⟨i₁, hi₁, hj₁⟩
    rcases (Finset.mem_filter.mp hW₂).2 with ⟨i₂, hi₂, hj₂⟩
    have h1 : i₁ = idxOf W₁ :=
      (existsUnique_zero_of_faceDim_two hdim hsimple W₁).choose_spec.2 i₁ hi₁
    have h2 : i₂ = idxOf W₂ :=
      (existsUnique_zero_of_faceDim_two hdim hsimple W₂).choose_spec.2 i₂ hi₂
    have hi_eq : i₁ = i₂ := by rw [h1, h2, hEq]
    subst hi_eq
    apply HyperplaneArrangement.FaceOfDim.ext
    apply HyperplaneArrangement.signOfFace_injective A
    funext j
    by_cases hji : j = i₁
    · subst hji; rw [hi₁, hi₂]
    · rw [hj₁ j hji, hj₂ j hji]
  calc (Finset.univ.filter fun W : HyperplaneArrangement.FaceOfDim A 2 ↦
          WallBoundsChamber A W C).card
      = ((Finset.univ.filter fun W : HyperplaneArrangement.FaceOfDim A 2 ↦
          WallBoundsChamber A W C).image idxOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card ι := Finset.card_univ

/-! ### Part 4: Section 4 Equations (2)–(5) — Vertex and face double-counting identities -/

/-- **Equation (2)** (`\label{r1}` on `HyperplaneArrangement`):
The sum of vertex counts $N_k$ over all multiplicities $2 \le k \le n$ equals the total number of
vertices $V$: $\sum_{k=2}^n N_k = V$. -/
theorem sum_multiplicityCount_eq_projVertexCount [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    ∑ k ∈ Finset.Icc 2 (Fintype.card ι), HyperplaneArrangement.multiplicityCount A k =
      projVertexCount A := by
  simpa [projVertexCount_def] using
    (HyperplaneArrangement.sum_intersectionLines_eq_sum_multiplicityCount A (fun _ ↦ (1 : ℕ))).symm

/-- **Equation (2)** (`\label{r1}` on `Projectivization`):
For any projective line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)`, the sum of concurrency counts
$\sum_{k=2}^{|\mathcal{A}|} N_k$ equals the number of singular intersection vertices
$|\text{singularPoints}(\mathcal{A})|$. -/
theorem sum_concurrencyCount_eq_card_singularPoints
    (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    ∑ k ∈ Finset.Icc 2 𝒜.card, Projectivization.concurrencyCount 𝒜 k =
      (Projectivization.singularPoints 𝒜).card := by
  simpa using
    (Projectivization.sum_singularPoints_eq_sum_concurrencyCount (𝒜 := 𝒜) (fun _ ↦ (1 : ℕ))).symm

/-- **Equation (2)** (`\label{r1}` in terms of `projPointCount` and `projSingularVertexCount`):
$\sum_{k=2}^{|\mathcal{A}|} N_k = V$. -/
theorem sum_projPointCount_eq_projSingularVertexCount
    (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    ∑ k ∈ Finset.Icc 2 𝒜.card, projPointCount 𝒜 k = projSingularVertexCount 𝒜 :=
  sum_concurrencyCount_eq_card_singularPoints 𝒜

/-- No projective face has fewer than 3 bounding edges ($M_s = 0$ for $s < 3$). -/
theorem projFaceSideCount_eq_zero_of_lt_three [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) {s : ℕ} (hs : s < 3) :
    projFaceSideCount A s = 0 := by
  classical
  rw [projFaceSideCount_def]
  have hempty :
      (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
        chamberDegree A C = s) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro C _ hdeg
    have hge3 := three_le_chamberDegree hdim hsimple hess C
    omega
  rw [hempty, Finset.card_empty]

/-- **No two-edged faces** (Section 4, `main.tex:215`): $M_2 = 0$. -/
theorem projFaceSideCount_two_eq_zero [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    projFaceSideCount A 2 = 0 :=
  projFaceSideCount_eq_zero_of_lt_three hdim hsimple hess (by omega)

/-- **Equation (3)**:
Since $M_2 = 0$ and every face has between $3$ and $n$ edges, $\sum_{s=3}^n M_s = F$. -/
theorem sum_projFaceSideCount_eq_projFaceCount [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    ∑ s ∈ Finset.Icc 3 (Fintype.card ι), projFaceSideCount A s = projFaceCount A := by
  classical
  have hfib :
      Fintype.card (HyperplaneArrangement.FaceOfDim A 3) =
        ∑ s ∈ Finset.Icc 3 (Fintype.card ι),
          (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
            chamberDegree A C = s).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := chamberDegree A)
      (t := Finset.Icc 3 (Fintype.card ι)) fun C _ ↦
        Finset.mem_Icc.mpr ⟨three_le_chamberDegree hdim hsimple hess C,
          chamberDegree_le_card hdim hsimple C⟩
  have h2 :
      2 * projFaceCount A =
        2 * ∑ s ∈ Finset.Icc 3 (Fintype.card ι), projFaceSideCount A s := by
    rw [two_mul_projFaceCount_eq_card_faceOfDim_three hdim hsimple hess, hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (two_mul_projFaceSideCount_eq_card_chambers hdim hsimple hess s).symm
  omega

/-- Fiberwise expansion of `projEdgeCount A` by intersection-line multiplicity:
$E = \sum_{k=2}^{|\iota|} k N_k$. -/
theorem projEdgeCount_eq_sum_mul_multiplicityCount [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    projEdgeCount A =
      ∑ k ∈ Finset.Icc 2 (Fintype.card ι), k * HyperplaneArrangement.multiplicityCount A k := by
  have h2 := two_mul_projEdgeCount_eq_card_faceOfDim_two hdim hsimple hess
  rw [HyperplaneArrangement.card_faceOfDim_two_dim_three hdim hsimple hess] at h2
  omega

/-- **Equation (4)** (`\label{r3}` on `HyperplaneArrangement`):
Double counting vertex-edge incidences gives $2E = \sum_{k=2}^n 2k N_k$. -/
theorem two_mul_projEdgeCount_eq_sum_two_mul_multiplicityCount [Fintype ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3)
    (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    2 * projEdgeCount A =
      ∑ k ∈ Finset.Icc 2 (Fintype.card ι), 2 * k * HyperplaneArrangement.multiplicityCount A k := by
  rw [projEdgeCount_eq_sum_mul_multiplicityCount hdim hsimple hess, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Equation (4)** (`\label{r3}` on `Projectivization`):
The sum of point multiplicities over all singular points of `𝒜` equals
$\sum_{k=2}^{|\mathcal{A}|} k N_k$. -/
theorem sum_pointMultiplicity_singularPoints_eq_sum_concurrencyCount
    (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    ∑ p ∈ Projectivization.singularPoints 𝒜, Projectivization.pointMultiplicity 𝒜 p =
      ∑ k ∈ Finset.Icc 2 𝒜.card, k * Projectivization.concurrencyCount 𝒜 k := by
  rw [Projectivization.sum_singularPoints_eq_sum_concurrencyCount (𝒜 := 𝒜) (fun k : ℕ ↦ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.mul_comm]

/-- **Equation (4)** (`\label{r3}` in degree form on `Projectivization`):
Since each line through a vertex $v$ contributes $2$ to $\deg(v)$, the sum of vertex degrees
$2 \sum_{p} \text{mult}(p)$ equals $\sum_{k=2}^{|\mathcal{A}|} 2k N_k$. -/
theorem two_mul_sum_pointMultiplicity_singularPoints_eq_sum_two_mul_projPointCount
    (𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))) :
    2 * ∑ p ∈ Projectivization.singularPoints 𝒜, Projectivization.pointMultiplicity 𝒜 p =
      ∑ k ∈ Finset.Icc 2 𝒜.card, 2 * k * projPointCount 𝒜 k := by
  rw [sum_pointMultiplicity_singularPoints_eq_sum_concurrencyCount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [projPointCount_def]
  ring

/-- Chamber-level form of Equation (5): summing $\deg(C)$ over all 3-dimensional chambers equals
twice the number of 2-dimensional walls, i.e., $4E = 2 \cdot (2E)$. -/
theorem sum_chamberDegree_eq_four_mul_projEdgeCount [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    ∑ C : HyperplaneArrangement.FaceOfDim A 3, chamberDegree A C = 2 * (2 * projEdgeCount A) := by
  classical
  have hswap :
      ∑ C : HyperplaneArrangement.FaceOfDim A 3, chamberDegree A C =
        ∑ W : HyperplaneArrangement.FaceOfDim A 2,
          (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
            WallBoundsChamber A W C).card := by
    simp_rw [chamberDegree_def, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have h2 :
      ∑ W : HyperplaneArrangement.FaceOfDim A 2,
          (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
            WallBoundsChamber A W C).card =
        2 * Fintype.card (HyperplaneArrangement.FaceOfDim A 2) := by
    calc ∑ W : HyperplaneArrangement.FaceOfDim A 2,
            (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
              WallBoundsChamber A W C).card
        = ∑ _W : HyperplaneArrangement.FaceOfDim A 2, 2 :=
            Finset.sum_congr rfl fun W _ ↦ card_chambers_bounded_by_wall_eq_two hdim hsimple W
      _ = 2 * Fintype.card (HyperplaneArrangement.FaceOfDim A 2) := by
            simp [mul_comm]
  rw [h2, two_mul_projEdgeCount_eq_card_faceOfDim_two hdim hsimple hess]

/-- **Equation (5)**:
Double counting face-edge incidences gives $2E = \sum_{s=3}^n s M_s$. -/
theorem two_mul_projEdgeCount_eq_sum_mul_projFaceSideCount [Fintype ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3)
    (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    2 * projEdgeCount A =
      ∑ s ∈ Finset.Icc 3 (Fintype.card ι), s * projFaceSideCount A s := by
  classical
  have hfib :
      ∑ C : HyperplaneArrangement.FaceOfDim A 3, chamberDegree A C =
        ∑ s ∈ Finset.Icc 3 (Fintype.card ι),
          s * (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
            chamberDegree A C = s).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := chamberDegree A)
      (t := Finset.Icc 3 (Fintype.card ι)) fun C _ ↦
        Finset.mem_Icc.mpr ⟨three_le_chamberDegree hdim hsimple hess C,
          chamberDegree_le_card hdim hsimple C⟩]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc ∑ C ∈ Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
            chamberDegree A C = s, chamberDegree A C
        = ∑ _C ∈ Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
            chamberDegree A C = s, s :=
            Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.mp hC).2
      _ = s * (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
            chamberDegree A C = s).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h4 := sum_chamberDegree_eq_four_mul_projEdgeCount hdim hsimple hess
  rw [hfib] at h4
  have h2sum :
      ∑ s ∈ Finset.Icc 3 (Fintype.card ι),
          s * (Finset.univ.filter fun C : HyperplaneArrangement.FaceOfDim A 3 ↦
            chamberDegree A C = s).card =
        2 * ∑ s ∈ Finset.Icc 3 (Fintype.card ι), s * projFaceSideCount A s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← two_mul_projFaceSideCount_eq_card_chambers hdim hsimple hess s]
    ring
  rw [h2sum] at h4
  omega

/-- Immediate consequence of Equations (3) and (5): $3F \le 2E$. -/
theorem three_mul_projFaceCount_le_two_mul_projEdgeCount [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    3 * projFaceCount A ≤ 2 * projEdgeCount A := by
  have := Fintype.ofFinite ι
  rw [← sum_projFaceSideCount_eq_projFaceCount hdim hsimple hess,
    two_mul_projEdgeCount_eq_sum_mul_projFaceSideCount hdim hsimple hess, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hs3 : 3 ≤ s := (Finset.mem_Icc.mp hs).1
  exact Nat.mul_le_mul_right _ hs3

/-! ### Part 5: Section 4 Equations (6)–(8) — Melchior's quantity `Y` and `N₂ ≥ 3` -/

/-- **Equation (6)**:
Melchior's quantity $Y := \sum_{k=2}^n (3 - k) N_k + \sum_{s=3}^n (3 - s) M_s$. -/
def melchiorY [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : ℤ :=
  (∑ k ∈ Finset.Icc 2 (Fintype.card ι),
    (3 - (k : ℤ)) * (HyperplaneArrangement.multiplicityCount A k : ℤ)) +
  (∑ s ∈ Finset.Icc 3 (Fintype.card ι),
    (3 - (s : ℤ)) * (projFaceSideCount A s : ℤ))

theorem melchiorY_def [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    melchiorY A =
      (∑ k ∈ Finset.Icc 2 (Fintype.card ι),
        (3 - (k : ℤ)) * (HyperplaneArrangement.multiplicityCount A k : ℤ)) +
      (∑ s ∈ Finset.Icc 3 (Fintype.card ι),
        (3 - (s : ℤ)) * (projFaceSideCount A s : ℤ)) := by rfl

/-- **Equation (7)** (`\label{p1}`, intermediate substitution):
Breaking $Y$ into four sums and substituting Equations (2)–(5) yields
$Y = 3V - E + 3F - 2E = 3(V - E + F)$. -/
theorem melchiorY_eq_three_mul_euler [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    melchiorY A =
      3 * ((projVertexCount A : ℤ) - (projEdgeCount A : ℤ) + (projFaceCount A : ℤ)) := by
  have hV : (projVertexCount A : ℤ) =
      ∑ k ∈ Finset.Icc 2 (Fintype.card ι),
        (HyperplaneArrangement.multiplicityCount A k : ℤ) := by
    exact_mod_cast (sum_multiplicityCount_eq_projVertexCount A).symm
  have hE₁ : (projEdgeCount A : ℤ) =
      ∑ k ∈ Finset.Icc 2 (Fintype.card ι),
        (k : ℤ) * (HyperplaneArrangement.multiplicityCount A k : ℤ) := by
    exact_mod_cast projEdgeCount_eq_sum_mul_multiplicityCount hdim hsimple hess
  have hF : (projFaceCount A : ℤ) =
      ∑ s ∈ Finset.Icc 3 (Fintype.card ι), (projFaceSideCount A s : ℤ) := by
    exact_mod_cast (sum_projFaceSideCount_eq_projFaceCount hdim hsimple hess).symm
  have hE₂ : (2 * projEdgeCount A : ℤ) =
      ∑ s ∈ Finset.Icc 3 (Fintype.card ι), (s : ℤ) * (projFaceSideCount A s : ℤ) := by
    exact_mod_cast two_mul_projEdgeCount_eq_sum_mul_projFaceSideCount hdim hsimple hess
  have hsumN :
      ∑ k ∈ Finset.Icc 2 (Fintype.card ι),
          (3 - (k : ℤ)) * (HyperplaneArrangement.multiplicityCount A k : ℤ) =
        3 * (projVertexCount A : ℤ) - (projEdgeCount A : ℤ) := by
    rw [hV, hE₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsumM :
      ∑ s ∈ Finset.Icc 3 (Fintype.card ι),
          (3 - (s : ℤ)) * (projFaceSideCount A s : ℤ) =
        3 * (projFaceCount A : ℤ) - 2 * (projEdgeCount A : ℤ) := by
    rw [hF, hE₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [melchiorY_def, hsumN, hsumM]
  ring

/-- **Equation (7)** (`\label{p1}`: $Y = 3$):
Combining $Y = 3(V - E + F)$ with Euler's projective relation $V - E + F = 1$ yields $Y = 3$. -/
theorem melchiorY_eq_three [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    melchiorY A = 3 := by
  rw [melchiorY_eq_three_mul_euler hdim hsimple hess,
    euler_formula_projective hdim hsimple hess, mul_one]

/-- **Equation (8)** (`\label{melch-y-new}`, exact identity):
Separating the $k = 2$ term $N_2$ from Melchior's equation $Y = 3$ gives
$3 = N_2 + \sum_{k=3}^n (3 - k) N_k + \sum_{s=3}^n (3 - s) M_s$. -/
theorem three_eq_melchior_expansion [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    (3 : ℤ) = (HyperplaneArrangement.multiplicityCount A 2 : ℤ) +
      (∑ k ∈ Finset.Icc 3 (Fintype.card ι),
        (3 - (k : ℤ)) * (HyperplaneArrangement.multiplicityCount A k : ℤ)) +
      (∑ s ∈ Finset.Icc 3 (Fintype.card ι),
        (3 - (s : ℤ)) * (projFaceSideCount A s : ℤ)) := by
  have hcard : 3 ≤ Fintype.card ι := three_le_card_of_isEssential hdim hess
  have hY := melchiorY_eq_three hdim hsimple hess
  rw [melchiorY_def] at hY
  have hIcc : Finset.Icc 2 (Fintype.card ι) = insert 2 (Finset.Icc 3 (Fintype.card ι)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)] at hY
  norm_num at hY
  linarith

/-- **Exact excess formula from Equation (8)** (also highlighted in Section 6, `main.tex:420`):
$N_2 = 3 + \sum_{k=4}^n (k - 3) N_k + \sum_{s=4}^n (s - 3) M_s$. -/
theorem melchior_ordinary_points_exact [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    3 + (∑ k ∈ Finset.Icc 4 (Fintype.card ι),
          (k - 3) * HyperplaneArrangement.multiplicityCount A k) +
        (∑ s ∈ Finset.Icc 4 (Fintype.card ι),
          (s - 3) * projFaceSideCount A s) =
      HyperplaneArrangement.multiplicityCount A 2 := by
  have hcard : 3 ≤ Fintype.card ι := three_le_card_of_isEssential hdim hess
  have hEq := three_eq_melchior_expansion hdim hsimple hess
  have hIcc3 : Finset.Icc 3 (Fintype.card ι) = insert 3 (Finset.Icc 4 (Fintype.card ι)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc3, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hEq
  have hsum4 : ∀ (c : ℕ → ℕ),
      ∑ k ∈ Finset.Icc 4 (Fintype.card ι), (3 - (k : ℤ)) * (c k : ℤ) =
        - ((∑ k ∈ Finset.Icc 4 (Fintype.card ι), (k - 3) * c k : ℕ) : ℤ) := fun c ↦ by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ k)]
    ring
  rw [hsum4 (HyperplaneArrangement.multiplicityCount A), hsum4 (projFaceSideCount A)] at hEq
  omega

/-- Vertex-sum inequality derived from Equation (8):
$3 \le \sum_{k=2}^n (3 - k) N_k$. -/
theorem three_le_sum_three_sub_mul_multiplicityCount [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    3 ≤ ∑ k ∈ Finset.Icc 2 (Fintype.card ι),
      (3 - (k : ℤ)) * (HyperplaneArrangement.multiplicityCount A k : ℤ) := by
  have hY := melchiorY_eq_three hdim hsimple hess
  rw [melchiorY_def] at hY
  have hM_nonpos :
      ∑ s ∈ Finset.Icc 3 (Fintype.card ι),
        (3 - (s : ℤ)) * (projFaceSideCount A s : ℤ) ≤ 0 := by
    refine Finset.sum_nonpos fun s hs ↦ ?_
    have hs3 : 3 ≤ s := (Finset.mem_Icc.mp hs).1
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
  linarith

private lemma three_add_sum_Icc_four_le_of_melchior_sum {n : ℕ} {c : ℕ → ℕ}
    (h : (3 : ℤ) ≤ ∑ k ∈ Finset.Icc 2 n, (3 - (k : ℤ)) * (c k : ℤ)) :
    3 + ∑ k ∈ Finset.Icc 4 n, (k - 3) * c k ≤ c 2 := by
  by_cases hn2 : n < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at h
    omega
  by_cases hn3 : n = 2
  · subst hn3
    rw [Finset.Icc_self, Finset.sum_singleton] at h
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    omega
  have h3n : 3 ≤ n := by omega
  have hIcc2 : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc3 : Finset.Icc 3 n = insert 3 (Finset.Icc 4 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc2, Finset.sum_insert (by simp), hIcc3, Finset.sum_insert (by simp)] at h
  have hsum4 :
      ∑ k ∈ Finset.Icc 4 n, (3 - (k : ℤ)) * (c k : ℤ) =
        - ((∑ k ∈ Finset.Icc 4 n, (k - 3) * c k : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ k)]
    ring
  rw [hsum4] at h
  omega

/-- **Melchior's Ordinary Point Inequality for Central 3D Hyperplane Arrangements**
(Section 4, consequence of Equation (8)):
In any finite simple essential central hyperplane arrangement `A` in a 3-dimensional real vector
space `V`, the number $N_2$ of double intersection lines satisfies
$3 + \sum_{k=4}^{|\iota|} (k - 3) N_k \le N_2$. -/
theorem melchior_ordinary_points_central [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    3 + ∑ k ∈ Finset.Icc 4 (Fintype.card ι),
        (k - 3) * HyperplaneArrangement.multiplicityCount A k ≤
      HyperplaneArrangement.multiplicityCount A 2 := by
  have h := melchior_ordinary_points_exact hdim hsimple hess
  omega

/-- **Melchior's Lower Bound $N_2 \ge 3$ for Central 3D Hyperplane Arrangements**:
Every finite simple essential central hyperplane arrangement `A` in 3D has at least 3 double
intersection lines. -/
theorem three_le_multiplicityCount_two_central [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : HyperplaneArrangement.IsSimpleCentral A)
    (hess : HyperplaneArrangement.IsEssential A) :
    3 ≤ HyperplaneArrangement.multiplicityCount A 2 := by
  have h := melchior_ordinary_points_central hdim hsimple hess
  omega

/-- **Melchior's Ordinary Point Inequality for Projective Line Arrangements in `ℝℙ²`**
(Section 4, Equation (8)):
For any finite non-pencil projective line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)`, the number of
ordinary points `|(ordinaryPoints 𝒜)| = N_2` satisfies
$3 + \sum_{k=4}^{|\mathcal{A}|} (k - 3) N_k \le |\text{ordinaryPoints}(\mathcal{A})|$. -/
theorem melchior_ordinary_points_projective
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜) :
    3 + ∑ k ∈ Finset.Icc 4 𝒜.card, (k - 3) * Projectivization.concurrencyCount 𝒜 k ≤
      (ordinaryPoints 𝒜).card := by
  rw [card_ordinaryPoints]
  exact three_add_sum_Icc_four_le_of_melchior_sum
    (Projectivization.melchior_inequality_lineArrangement h𝒜 ((isNonPencil_iff 𝒜).mp hnp))

/-- **Melchior's Theorem ($N_2 \ge 3$) for Projective Line Arrangements in `ℝℙ²`**
(Section 4 conclusion):
Every finite non-pencil projective line arrangement `𝒜` in `ℙ ℝ (Fin 3 → ℝ)` determines at least
3 ordinary points. -/
theorem three_le_card_ordinaryPoints_of_melchior
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜) :
    3 ≤ (ordinaryPoints 𝒜).card := by
  have h := melchior_ordinary_points_projective h𝒜 hnp
  omega

/-! ### Part 6: Concrete 3-line witness attaining $V = 3, E = 6, F = 4, M_3 = 4, Y = 3$ -/

/-- For the 3-coordinate-plane arrangement in `ℝ³` (representing three non-concurrent lines in
`ℝℙ²`, Figure 1), the projective counts are $V = 3$, $E = 6$, $F = 4$, $M_2 = 0$, $M_3 = 4$,
satisfying Euler's relation $3 - 6 + 4 = 1$ and Melchior's identity $Y = 3$ with equality
$N_2 = 3$. -/
theorem coordPlanesArrangement_projCounts :
    projVertexCount HyperplaneArrangement.coordPlanesArrangement = 3 ∧
      projEdgeCount HyperplaneArrangement.coordPlanesArrangement = 6 ∧
      projFaceCount HyperplaneArrangement.coordPlanesArrangement = 4 ∧
      projFaceSideCount HyperplaneArrangement.coordPlanesArrangement 2 = 0 ∧
      projFaceSideCount HyperplaneArrangement.coordPlanesArrangement 3 = 4 ∧
      melchiorY HyperplaneArrangement.coordPlanesArrangement = 3 := by
  obtain ⟨h2, h3, -⟩ := HyperplaneArrangement.coordPlanesArrangement_melchior_eq_three
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  have hsimple := HyperplaneArrangement.isSimpleCentral_coordPlanesArrangement
  have hess := HyperplaneArrangement.isEssential_coordPlanesArrangement
  have hV : projVertexCount HyperplaneArrangement.coordPlanesArrangement = 3 := by
    rw [← sum_multiplicityCount_eq_projVertexCount, Fintype.card_fin,
      (by decide : Finset.Icc 2 3 = {2, 3}), Finset.sum_pair (by decide), h2, h3]
  have hE : projEdgeCount HyperplaneArrangement.coordPlanesArrangement = 6 := by
    rw [projEdgeCount_eq_sum_mul_multiplicityCount hdim hsimple hess, Fintype.card_fin,
      (by decide : Finset.Icc 2 3 = {2, 3}), Finset.sum_pair (by decide), h2, h3]
  have heul := euler_formula_projective hdim hsimple hess
  have hF : projFaceCount HyperplaneArrangement.coordPlanesArrangement = 4 := by
    rw [hV, hE] at heul
    omega
  have hM2 : projFaceSideCount HyperplaneArrangement.coordPlanesArrangement 2 = 0 :=
    projFaceSideCount_two_eq_zero hdim hsimple hess
  have hM3 : projFaceSideCount HyperplaneArrangement.coordPlanesArrangement 3 = 4 := by
    have hsum := sum_projFaceSideCount_eq_projFaceCount hdim hsimple hess
    rw [Fintype.card_fin, Finset.Icc_self, Finset.sum_singleton, hF] at hsum
    exact hsum
  exact ⟨hV, hE, hF, hM2, hM3, melchiorY_eq_three hdim hsimple hess⟩

end Papers.arxiv_2608_24656
