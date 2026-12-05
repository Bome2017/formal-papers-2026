module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.HopfRails
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Tetrahedral Group $T^* = V_{24}$ and $4 \times 4$ Hexagonal Edge Rings

This module builds on `Papers.«arxiv-2602.06095».HopfRails` to formalize the 3D rotational
tetrahedral group $T \le \mathrm{SO}(3)$ and its binary lift $T^* = V_{24}$ (`v24`), the edge-to-
rotation correspondence on `v24` (with sharp repaired characterizations for Formalization Note
Item 2), and
the decomposition of the 96 edges of `v24` into four mutually orthogonal families of four 6-edge
great-circle hexagonal rings under standard Lean axioms. The binary octahedral group
$O^* = V_{48}$ and cyclic rotation groups $C_n$ are formalized in
`Papers.«arxiv-2602.06095».BinaryOctahedral`.

## Main declarations

* `Papers.«arxiv-2602.06095».tetrahedronVertices`,
  `Papers.«arxiv-2602.06095».tetrahedralGroup3D`,
  `Papers.«arxiv-2602.06095».mem_binaryLift_tetrahedralGroup3D_iff`: identification $T^* = V_{24}$
  with $|T| = 12$ and $|T^*| = 24$, and order classification of $V_8$ vs $V_{16}$.
* `Papers.«arxiv-2602.06095».edge24_quotient_threeFold`,
  `Papers.«arxiv-2602.06095».mem_edges24_iff_mul_inv_cube_eq_neg_one_and_ne`,
  `Papers.«arxiv-2602.06095».mem_edges24_iff_mul_inv_mem_v16_and_cube_eq_neg_one`,
  `Papers.«arxiv-2602.06095».threeFoldGen`, `Papers.«arxiv-2602.06095».axisEdges24`,
  `Papers.«arxiv-2602.06095».hexCycleSubgroup`: forward and sharp repaired equivalences between
  edges of `v24` and three-fold rotations, and decomposition of the 96 edges of `v24` into four
  mutually orthogonal groups of four 6-edge great-circle hexagonal rings.

## Source correspondence

* `4DLO_bridges.tex`, lines 100, 226–236, 247, Figures 2(d), 4, 5,
  6 in `arXiv:2602.06095v2`.
-/

public section

open scoped Quaternion InnerProductSpace

namespace Papers.arxiv_2602_06095

/-! ### Binary Tetrahedral Group $T^* = V_{24}$, Edge-Rotation Correspondence, and $4 \times 4$
Hexagonal Rings -/

/-- The four vertices $(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)$ of a regular
tetrahedron inscribed in the cube $[-1, 1]^3 \subset \mathbb{R}^3$. -/
noncomputable def tetrahedronVertices : Finset (EuclideanSpace ℝ (Fin 3)) :=
  by classical exact {!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]}

theorem mem_tetrahedronVertices_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ tetrahedronVertices ↔
      v = !₂[1, 1, 1] ∨ v = !₂[1, -1, -1] ∨ v = !₂[-1, 1, -1] ∨ v = !₂[-1, -1, 1] := by
  classical simp [tetrahedronVertices]

@[simp, grind =] theorem card_tetrahedronVertices : tetrahedronVertices.card = 4 := by
  classical
  have h12 : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[1, -1, -1] := by
    intro h; have h1 := congrFun (congrArg WithLp.ofLp h) 1; norm_num at h1
  have h13 : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[-1, 1, -1] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num at h0
  have h14 : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[-1, -1, 1] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num at h0
  have h23 : (!₂[1, -1, -1] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[-1, 1, -1] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num at h0
  have h24 : (!₂[1, -1, -1] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[-1, -1, 1] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num at h0
  have h34 : (!₂[-1, 1, -1] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[-1, -1, 1] := by
    intro h; have h1 := congrFun (congrArg WithLp.ofLp h) 1; norm_num at h1
  rw [tetrahedronVertices, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

/-- The chiral tetrahedral rotational symmetry group $T \le \mathrm{SO}(3)$ preserving
`tetrahedronVertices`. -/
noncomputable def tetrahedralGroup3D : Subgroup SO3 where
  carrier := {g : SO3 | ∀ v ∈ tetrahedronVertices, g.1 v ∈ tetrahedronVertices}
  one_mem' _ hv := hv
  mul_mem' {g₁ g₂} h₁ h₂ v hv := h₁ (g₂.1 v) (h₂ v hv)
  inv_mem' {g} h v hv := by
    classical
    have hinj : Function.Injective g.1 := g.1.injective
    have himg : tetrahedronVertices.image g.1 = tetrahedronVertices :=
      Finset.eq_of_subset_of_card_le
        (fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact h x hx)
        (by rw [Finset.card_image_of_injective _ hinj])
    have hv' : v ∈ tetrahedronVertices.image g.1 := himg.symm ▸ hv
    rcases Finset.mem_image.mp hv' with ⟨w, hw, hwg⟩
    have hw_eq : g.1.symm v = w := by rw [← hwg, g.1.symm_apply_apply]
    exact hw_eq ▸ hw

@[simp, grind =] theorem mem_tetrahedralGroup3D_iff {g : SO3} :
    g ∈ tetrahedralGroup3D ↔ ∀ v ∈ tetrahedronVertices, g.1 v ∈ tetrahedronVertices := by
  rfl

private def tetVertFun : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]

private lemma tetVertFun_inj : Function.Injective tetVertFun := by
  intro i j h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  fin_cases i <;> fin_cases j <;> dsimp [tetVertFun] at h0 h1 <;>
    solve | rfl | norm_num at h0 | norm_num at h1

private lemma mem_tetrahedronVertices_iff_exists_fin (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ tetrahedronVertices ↔ ∃ i : Fin 4, tetVertFun i = v := by
  rw [mem_tetrahedronVertices_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma span_tetVertFun (w : EuclideanSpace ℝ (Fin 3)) :
    w = ((w 0 + w 1 + w 2) / 4) • tetVertFun 0 + ((w 0 - w 1 - w 2) / 4) • tetVertFun 1 +
      ((-w 0 + w 1 - w 2) / 4) • tetVertFun 2 + ((-w 0 - w 1 + w 2) / 4) • tetVertFun 3 := by
  ext i; fin_cases i <;> simp [tetVertFun] <;> ring

private noncomputable def tetPermFun (g : tetrahedralGroup3D) (i : Fin 4) : Fin 4 :=
  Classical.choose ((mem_tetrahedronVertices_iff_exists_fin _).mp
    (g.2 (tetVertFun i) ((mem_tetrahedronVertices_iff_exists_fin _).mpr ⟨i, rfl⟩)))

private lemma tetVertFun_tetPermFun (g : tetrahedralGroup3D) (i : Fin 4) :
    tetVertFun (tetPermFun g i) = g.1.1 (tetVertFun i) :=
  Classical.choose_spec ((mem_tetrahedronVertices_iff_exists_fin _).mp
    (g.2 (tetVertFun i) ((mem_tetrahedronVertices_iff_exists_fin _).mpr ⟨i, rfl⟩)))

private noncomputable def tetPermHom : tetrahedralGroup3D →* Equiv.Perm (Fin 4) where
  toFun g :=
    Equiv.ofBijective (tetPermFun g)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
        have hi := tetVertFun_tetPermFun g i
        have hj := tetVertFun_tetPermFun g j
        rw [hij, hj] at hi
        exact tetVertFun_inj (g.1.1.injective hi.symm), rfl⟩)
  map_one' := by
    ext i
    change (tetPermFun 1 i).val = i.val
    congr 1
    apply tetVertFun_inj
    rw [tetVertFun_tetPermFun]
    rfl
  map_mul' g₁ g₂ := by
    ext i
    change (tetPermFun (g₁ * g₂) i).val = (tetPermFun g₁ (tetPermFun g₂ i)).val
    congr 1
    apply tetVertFun_inj
    rw [tetVertFun_tetPermFun, tetVertFun_tetPermFun, tetVertFun_tetPermFun]
    rfl

private lemma tetVertFun_tetPermHom (g : tetrahedralGroup3D) (i : Fin 4) :
    tetVertFun (tetPermHom g i) = g.1.1 (tetVertFun i) :=
  tetVertFun_tetPermFun g i

private lemma tetPermHom_injective : Function.Injective tetPermHom := by
  intro g₁ g₂ h
  apply Subtype.ext; apply Subtype.ext; apply LinearIsometryEquiv.ext; intro w
  rw [span_tetVertFun w]
  simp only [map_add, map_smul]
  have hv (i : Fin 4) : g₁.1.1 (tetVertFun i) = g₂.1.1 (tetVertFun i) := by
    rw [← tetVertFun_tetPermHom g₁ i, ← tetVertFun_tetPermHom g₂ i, h]
  rw [hv 0, hv 1, hv 2, hv 3]

private lemma tetPermHom_sign_eq_one (g : tetrahedralGroup3D) :
    Equiv.Perm.sign (tetPermHom g) = 1 := by
  let σ := tetPermHom g
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    if hi : i = 0 then 1 else tetVertFun j ⟨i.val - 1, by omega⟩
  let Aσ : Matrix (Fin 4) (Fin 4) ℝ := A.submatrix id σ
  have hdet_A : A.det = -16 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    dsimp [A, Fin.succAbove, tetVertFun]
    norm_num
  have hdet_Aσ : Aσ.det = ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-16) := by
    have hperm : Aσ.det = ((Equiv.Perm.sign σ : ℤ) : ℝ) * A.det := by
      have hT' : (A.transpose.submatrix σ id).det =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * A.transpose.det :=
        Matrix.det_permute σ A.transpose
      have hEq' : Aσ = (A.transpose.submatrix σ id).transpose := by ext i j; rfl
      rw [hEq', Matrix.det_transpose, hT', Matrix.det_transpose]
    rw [hperm, hdet_A]
  let gM := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis g.1.1.toLinearMap
  let G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    if hi : i = 0 then (if j = 0 then 1 else 0)
    else if hj : j = 0 then 0
    else gM ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
  have hGA : G * A = Aσ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i
    · simp [G, A, Aσ]
    · have hcol := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis g.1.1.toLinearMap (tetVertFun j)
      have h0 := congrFun hcol 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
      have hr0 (k : Fin 3) : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr (tetVertFun j)) k =
          (tetVertFun j) k := rfl
      have htet := congrFun (congrArg WithLp.ofLp (tetVertFun_tetPermHom g j)) 0
      dsimp [G, A, Aσ, gM]
      rw [show ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr
          (g.1.1.toLinearMap (tetVertFun j))) 0 = (g.1.1 (tetVertFun j)) 0 from rfl] at h0
      simp only [hr0] at h0
      linarith
    · have hcol := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis g.1.1.toLinearMap (tetVertFun j)
      have h1 := congrFun hcol 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
      have hr0 (k : Fin 3) : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr (tetVertFun j)) k =
          (tetVertFun j) k := rfl
      have htet := congrFun (congrArg WithLp.ofLp (tetVertFun_tetPermHom g j)) 1
      dsimp [G, A, Aσ, gM]
      rw [show ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr
          (g.1.1.toLinearMap (tetVertFun j))) 1 = (g.1.1 (tetVertFun j)) 1 from rfl] at h1
      simp only [hr0] at h1
      linarith
    · have hcol := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis g.1.1.toLinearMap (tetVertFun j)
      have h2 := congrFun hcol 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
      have hr0 (k : Fin 3) : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr (tetVertFun j)) k =
          (tetVertFun j) k := rfl
      have htet := congrFun (congrArg WithLp.ofLp (tetVertFun_tetPermHom g j)) 2
      dsimp [G, A, Aσ, gM]
      rw [show ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr
          (g.1.1.toLinearMap (tetVertFun j))) 2 = (g.1.1 (tetVertFun j)) 2 from rfl] at h2
      simp only [hr0] at h2
      linarith
  have hdet_G : G.det = gM.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h0 : G 0 0 = 1 := rfl
    have h1 : G 0 1 = 0 := rfl
    have h2 : G 0 2 = 0 := rfl
    have h3 : G 0 3 = 0 := rfl
    have hsub : G.submatrix Fin.succ (Fin.succAbove 0) = gM := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h0, h1, h2, h3, hsub]
    simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  have hdet_gM : gM.det = 1 := by
    rw [LinearMap.det_toMatrix]
    exact (mem_specialOrthogonalGroup_iff.mp g.1.2)
  have hprod := congrArg Matrix.det hGA
  rw [Matrix.det_mul, hdet_G, hdet_gM, one_mul, hdet_A, hdet_Aσ] at hprod
  have hsgn_real : ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by linarith
  have hsgn_int : (Equiv.Perm.sign σ : ℤ) = 1 := by exact_mod_cast hsgn_real
  exact Units.ext hsgn_int

private lemma card_tetrahedralGroup3D_le : Nat.card tetrahedralGroup3D ≤ 12 := by
  let altHom : tetrahedralGroup3D →* alternatingGroup (Fin 4) :=
    tetPermHom.codRestrict (alternatingGroup (Fin 4)) tetPermHom_sign_eq_one
  have hinj : Function.Injective altHom := fun g₁ g₂ h =>
    tetPermHom_injective (congrArg Subtype.val h)
  have hdvd : Nat.card tetrahedralGroup3D ∣ Nat.card (alternatingGroup (Fin 4)) :=
    Subgroup.card_dvd_of_injective altHom hinj
  have hcard_alt : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 4)
    rw [Nat.card_perm, Nat.card_fin] at h2
    change 2 * Nat.card (alternatingGroup (Fin 4)) = 24 at h2
    omega
  exact Nat.le_of_dvd (by omega) (hcard_alt ▸ hdvd)

private lemma quatToSO3_apply_eq_of_conj (r : unitary ℍ)
    (v w : EuclideanSpace ℝ (Fin 3))
    (h : (r : ℍ) * ⟨0, v 0, v 1, v 2⟩ * star (r : ℍ) = ⟨0, w 0, w 1, w 2⟩) :
    (quatToSO3 r).1 v = w := by
  apply imToEuclidean3.symm.injective; apply Subtype.ext
  rw [coe_quatToSO3, coe_imToEuclidean3_symm_quatConjIsom3D,
    coe_imToEuclidean3_symm_apply, coe_imToEuclidean3_symm_apply, h]

private lemma quatToSO3_v8_mem_tet (u : ℍ) (hu : u ∈ v8) :
    quatToSO3 ⟨u, (mem_unitary_quaternion_iff u).mpr (norm_eq_one_of_mem_v8 hu)⟩ ∈
      tetrahedralGroup3D := by
  rw [mem_tetrahedralGroup3D_iff]
  intro v hv
  rcases (mem_v8_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (mem_tetrahedronVertices_iff v).mp hv with rfl | rfl | rfl | rfl <;>
    rw [mem_tetrahedronVertices_iff]
  all_goals
    solve
    | (apply Or.inl; apply quatToSO3_apply_eq_of_conj; ext <;> simp)
    | (apply Or.inr; apply Or.inl; apply quatToSO3_apply_eq_of_conj; ext <;> simp)
    | (apply Or.inr; apply Or.inr; apply Or.inl; apply quatToSO3_apply_eq_of_conj; ext <;> simp)
    | (apply Or.inr; apply Or.inr; apply Or.inr; apply quatToSO3_apply_eq_of_conj; ext <;> simp)

private lemma quatToSO3_omegaQuat_mem_tet :
    quatToSO3 ⟨omegaQuat, (mem_unitary_quaternion_iff omegaQuat).mpr norm_omegaQuat⟩ ∈
      tetrahedralGroup3D := by
  rw [mem_tetrahedralGroup3D_iff]
  intro v hv
  rcases (mem_tetrahedronVertices_iff v).mp hv with rfl | rfl | rfl | rfl <;>
    rw [mem_tetrahedronVertices_iff]
  · exact Or.inl (quatToSO3_apply_eq_of_conj _ _ _ (by ext <;> simp <;> norm_num))
  · exact Or.inr (Or.inr (Or.inl (quatToSO3_apply_eq_of_conj _ _ _ (by ext <;> simp <;> norm_num))))
  · exact Or.inr (Or.inr (Or.inr (quatToSO3_apply_eq_of_conj _ _ _ (by ext <;> simp <;> norm_num))))
  · exact Or.inr (Or.inl (quatToSO3_apply_eq_of_conj _ _ _ (by ext <;> simp <;> norm_num)))

private noncomputable def v24ToBinaryLiftTet (q : v24) : binaryLift tetrahedralGroup3D :=
  ⟨⟨q.1, (mem_unitary_quaternion_iff q.1).mpr (norm_eq_one_of_mem_v24 q.2)⟩, by
    classical
    rw [mem_binaryLift_iff]
    have hq := q.2
    rw [mem_v24_iff, v16_def, Finset.mem_union] at hq
    rcases hq with (hxP | hxM) | hx8
    · rw [← image_omegaQuat_mul_v8, Finset.mem_image] at hxP
      rcases hxP with ⟨u, hu, hqu⟩
      let u' : unitary ℍ := ⟨u, (mem_unitary_quaternion_iff u).mpr (norm_eq_one_of_mem_v8 hu)⟩
      let om' : unitary ℍ := ⟨omegaQuat, (mem_unitary_quaternion_iff omegaQuat).mpr norm_omegaQuat⟩
      have hmul : (⟨q.1, (mem_unitary_quaternion_iff q.1).mpr
          (norm_eq_one_of_mem_v24 q.2)⟩ : unitary ℍ) = om' * u' := by
        apply Subtype.ext; exact hqu.symm
      rw [hmul, map_mul]
      exact tetrahedralGroup3D.mul_mem quatToSO3_omegaQuat_mem_tet (quatToSO3_v8_mem_tet u hu)
    · rw [← image_omegaQuat_sq_mul_v8, Finset.mem_image] at hxM
      rcases hxM with ⟨u, hu, hqu⟩
      let u' : unitary ℍ := ⟨u, (mem_unitary_quaternion_iff u).mpr (norm_eq_one_of_mem_v8 hu)⟩
      let om' : unitary ℍ := ⟨omegaQuat, (mem_unitary_quaternion_iff omegaQuat).mpr norm_omegaQuat⟩
      have hmul : (⟨q.1, (mem_unitary_quaternion_iff q.1).mpr
          (norm_eq_one_of_mem_v24 q.2)⟩ : unitary ℍ) = om' ^ 2 * u' := by
        apply Subtype.ext; exact hqu.symm
      rw [hmul, map_mul, map_pow]
      exact tetrahedralGroup3D.mul_mem
        (tetrahedralGroup3D.pow_mem quatToSO3_omegaQuat_mem_tet 2)
        (quatToSO3_v8_mem_tet u hu)
    · exact quatToSO3_v8_mem_tet q.1 hx8⟩

private lemma v24ToBinaryLiftTet_bijective : Function.Bijective v24ToBinaryLiftTet := by
  have hinj : Function.Injective v24ToBinaryLiftTet := fun x y h =>
    Subtype.ext (congrArg (fun z : binaryLift tetrahedralGroup3D => (z.1 : ℍ)) h)
  have hfinT : Finite tetrahedralGroup3D :=
    Finite.of_injective tetPermHom tetPermHom_injective
  have hfin : Finite (binaryLift tetrahedralGroup3D) := finite_binaryLift tetrahedralGroup3D
  let _ := Fintype.ofFinite (binaryLift tetrahedralGroup3D)
  have hcard_v24 : Nat.card v24 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_v24]
  have hle : 24 ≤ Nat.card (binaryLift tetrahedralGroup3D) := by
    rw [Nat.card_eq_fintype_card, ← card_v24, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective v24ToBinaryLiftTet hinj
  have hge : Nat.card (binaryLift tetrahedralGroup3D) ≤ 24 := by
    rw [card_binaryLift]; have := card_tetrahedralGroup3D_le; omega
  exact (Nat.bijective_iff_injective_and_card v24ToBinaryLiftTet).mpr ⟨hinj, by omega⟩

/-- The binary tetrahedral group $T^* = \mathrm{binaryLift}(\mathrm{tetrahedralGroup3D})$ coincides
as a set with `v24`, and $|T| = 12$, $|T^*| = 24$. -/
theorem mem_binaryLift_tetrahedralGroup3D_iff (r : unitary ℍ) :
    r ∈ binaryLift tetrahedralGroup3D ↔ (r : ℍ) ∈ v24 := by
  constructor
  · intro hr
    rcases v24ToBinaryLiftTet_bijective.2 ⟨r, hr⟩ with ⟨q, hq⟩
    have hval : (q : ℍ) = (r : ℍ) :=
      congrArg (fun z : binaryLift tetrahedralGroup3D => (z.1 : ℍ)) hq
    exact hval ▸ q.2
  · intro hr
    exact (v24ToBinaryLiftTet ⟨(r : ℍ), hr⟩).2

theorem card_tetrahedralGroup3D : Nat.card tetrahedralGroup3D = 12 := by
  have hcard24 : Nat.card (binaryLift tetrahedralGroup3D) = 24 := by
    rw [← Nat.card_congr (Equiv.ofBijective v24ToBinaryLiftTet v24ToBinaryLiftTet_bijective),
      Nat.card_eq_fintype_card, Fintype.card_coe, card_v24]
  have h2 := card_binaryLift tetrahedralGroup3D
  omega

theorem card_binaryLift_tetrahedralGroup3D :
    Nat.card (binaryLift tetrahedralGroup3D) = 24 := by
  rw [card_binaryLift, card_tetrahedralGroup3D]

/-- Classification of elements of $T^* = V_{24}$ by order in $T \le \mathrm{SO}(3)$: $V_8$ lifts
the identity and the three 2-fold rotations, while $V_{16}$ lifts the eight 3-fold rotations. -/
theorem mem_v8_iff_orderOf_le_two {r : unitary ℍ} (hr : (r : ℍ) ∈ v24) :
    (r : ℍ) ∈ v8 ↔ orderOf (quatConjRight r) ≤ 2 := by
  rw [orderOf_quatConjRight]
  have hsq_eq_one (q : ℍ) (hq : q ∈ v8) : (quatToSO3 ⟨q, (mem_unitary_quaternion_iff q).mpr
      (norm_eq_one_of_mem_v8 hq)⟩) ^ 2 = 1 := by
    rw [← map_pow]
    have hpow : (⟨q, (mem_unitary_quaternion_iff q).mpr (norm_eq_one_of_mem_v8 hq)⟩ :
        unitary ℍ) ^ 2 = 1 ∨
        (⟨q, (mem_unitary_quaternion_iff q).mpr (norm_eq_one_of_mem_v8 hq)⟩ :
          unitary ℍ) ^ 2 = -1 := by
      have hm1_val : ((-1 : unitary ℍ) : ℍ) = -1 := rfl
      rcases (mem_v8_iff q).mp hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; apply Subtype.ext; simp
      · left; apply Subtype.ext; simp
      · right; apply Subtype.ext; rw [hm1_val]; ext <;> simp
      · right; apply Subtype.ext; rw [hm1_val]; ext <;> simp
      · right; apply Subtype.ext; rw [hm1_val]; ext <;> simp
      · right; apply Subtype.ext; rw [hm1_val]; ext <;> simp
      · right; apply Subtype.ext; rw [hm1_val]; ext <;> simp
      · right; apply Subtype.ext; rw [hm1_val]; ext <;> simp
    rcases hpow with h1 | hm1
    · rw [h1, map_one]
    · rw [hm1]; exact (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)
  constructor
  · intro h8
    have hpow := hsq_eq_one (r : ℍ) h8
    have hsub : (⟨(r : ℍ), (mem_unitary_quaternion_iff (r : ℍ)).mpr
        (norm_eq_one_of_mem_v8 h8)⟩ : unitary ℍ) = r := Subtype.ext rfl
    rw [hsub] at hpow
    exact orderOf_le_of_pow_eq_one (by omega) hpow
  · intro hle
    by_contra hnot8
    have h16 : (r : ℍ) ∈ v16 := ((mem_v24_iff _).mp hr).resolve_right hnot8
    have hmemT : quatToSO3 r ∈ tetrahedralGroup3D :=
      mem_binaryLift_iff.mp ((mem_binaryLift_tetrahedralGroup3D_iff r).mpr hr)
    have hfinT : Finite tetrahedralGroup3D :=
      Finite.of_injective tetPermHom tetPermHom_injective
    have hfin_sub : IsOfFinOrder (⟨quatToSO3 r, hmemT⟩ : tetrahedralGroup3D) :=
      isOfFinOrder_of_finite _
    have hfin_ord : IsOfFinOrder (quatToSO3 r) := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin_sub ⊢
      rcases hfin_sub with ⟨n, hn, hper⟩
      exact ⟨n, hn, by simpa using congrArg Subtype.val hper⟩
    have hr2_eq : r ^ 2 = 1 ∨ r ^ 2 = -1 := by
      have hdvd : orderOf (quatToSO3 r) ∣ 2 := by
        have hpos : 0 < orderOf (quatToSO3 r) := orderOf_pos_iff.mpr hfin_ord
        interval_cases orderOf (quatToSO3 r) <;> decide
      have h1 : quatToSO3 (r ^ 2) = 1 := by rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      rcases (quatToSO3_eq_one_iff (r ^ 2)).mp h1 with hp | hm
      · left; exact Subtype.ext hp
      · right; exact Subtype.ext hm
    have hr2_re : ((r : ℍ) ^ 2).re = 1 ∨ ((r : ℍ) ^ 2).re = -1 := by
      rcases hr2_eq with h | h
      · left; exact congrArg (fun x : ℍ => x.re) (congrArg (Subtype.val : unitary ℍ → ℍ) h)
      · right; exact congrArg (fun x : ℍ => x.re) (congrArg (Subtype.val : unitary ℍ → ℍ) h)
    have hns : (r : ℍ).re ^ 2 + (r : ℍ).imI ^ 2 + (r : ℍ).imJ ^ 2 + (r : ℍ).imK ^ 2 = 1 := by
      simpa [Quaternion.normSq_def'] using normSq_coe_unitary r
    have hre_sq : ((r : ℍ) ^ 2).re = 2 * (r : ℍ).re ^ 2 - 1 := by
      have hsq' : ((r : ℍ) ^ 2).re = ((r : ℍ) * (r : ℍ)).re := by rw [sq]
      rw [hsq', Quaternion.re_mul]; linarith
    have hre2 : (r : ℍ).re ^ 2 = 1 / 4 := by
      rcases ((mem_v16_iff _).mp h16).1 with h | h <;> rw [h] <;> norm_num
    rw [hre2] at hre_sq
    rcases hr2_re with h | h <;> linarith

theorem mem_v16_iff_orderOf_eq_three {r : unitary ℍ} (hr : (r : ℍ) ∈ v24) :
    (r : ℍ) ∈ v16 ↔ orderOf (quatConjRight r) = 3 := by
  have h16_ord (q : ℍ) (hq : q ∈ v16) :
      orderOf (quatConjRight ⟨q, (mem_unitary_quaternion_iff q).mpr
        (norm_eq_one_of_mem_v16 hq)⟩) = 3 := by
    rw [orderOf_quatConjRight]
    have h3 : (⟨q, (mem_unitary_quaternion_iff q).mpr (norm_eq_one_of_mem_v16 hq)⟩ :
        unitary ℍ) ^ 3 = 1 ∨
        (⟨q, (mem_unitary_quaternion_iff q).mpr (norm_eq_one_of_mem_v16 hq)⟩ :
          unitary ℍ) ^ 3 = -1 := by
      have hv := (mem_v16_iff q).mp hq
      have hq_eq : q = ⟨q.re, q.imI, q.imJ, q.imK⟩ := by ext <;> rfl
      rcases hv.1 with h | h <;> rcases hv.2.1 with hi | hi <;>
        rcases hv.2.2.1 with hj | hj <;> rcases hv.2.2.2 with hk | hk
      · right; apply Subtype.ext; change q ^ 3 = -1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · right; apply Subtype.ext; change q ^ 3 = -1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · right; apply Subtype.ext; change q ^ 3 = -1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · right; apply Subtype.ext; change q ^ 3 = -1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · right; apply Subtype.ext; change q ^ 3 = -1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · right; apply Subtype.ext; change q ^ 3 = -1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · right; apply Subtype.ext; change q ^ 3 = -1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · right; apply Subtype.ext; change q ^ 3 = -1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · left; apply Subtype.ext; change q ^ 3 = 1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · left; apply Subtype.ext; change q ^ 3 = 1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · left; apply Subtype.ext; change q ^ 3 = 1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · left; apply Subtype.ext; change q ^ 3 = 1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · left; apply Subtype.ext; change q ^ 3 = 1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · left; apply Subtype.ext; change q ^ 3 = 1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · left; apply Subtype.ext; change q ^ 3 = 1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
      · left; apply Subtype.ext; change q ^ 3 = 1; rw [hq_eq, h, hi, hj, hk, pow_three]
        ext <;> simp <;> norm_num
    have hpow3 : (quatToSO3 ⟨q, (mem_unitary_quaternion_iff q).mpr
        (norm_eq_one_of_mem_v16 hq)⟩) ^ 3 = 1 := by
      rw [← map_pow]
      rcases h3 with h1 | hm1
      · rw [h1, map_one]
      · rw [hm1]; exact (quatToSO3_eq_one_iff (-1)).mpr (Or.inr rfl)
    have hdvd := orderOf_dvd_of_pow_eq_one hpow3
    have hne1 : quatToSO3 ⟨q, (mem_unitary_quaternion_iff q).mpr
        (norm_eq_one_of_mem_v16 hq)⟩ ≠ 1 := by
      intro h
      rw [quatToSO3_eq_one_iff] at h
      rcases h with h1 | hm1
      · have hre := congrArg (fun x : ℍ => x.re) h1
        simp at hre
        rcases ((mem_v16_iff q).mp hq).1 with hr1 | hr1 <;> linarith
      · have hre := congrArg (fun x : ℍ => x.re) hm1
        simp at hre
        rcases ((mem_v16_iff q).mp hq).1 with hr1 | hr1 <;> linarith
    have hprime : Nat.Prime 3 := by decide
    exact (Nat.dvd_prime hprime).mp hdvd |>.resolve_left (fun h => hne1 (orderOf_eq_one_iff.mp h))
  constructor
  · intro h16
    have heq : (⟨(r : ℍ), (mem_unitary_quaternion_iff _).mpr
        (norm_eq_one_of_mem_v16 h16)⟩ : unitary ℍ) = r := Subtype.ext rfl
    exact heq ▸ h16_ord (r : ℍ) h16
  · intro hord
    by_contra hnot16
    have h8 : (r : ℍ) ∈ v8 := ((mem_v24_iff _).mp hr).resolve_left hnot16
    have hle := (mem_v8_iff_orderOf_le_two hr).mp h8
    omega

private lemma quat_sq_eq_two_mul_re_sub_normSq (q : ℍ) :
    q ^ 2 = ((2 * q.re) • q) - ((Quaternion.normSq q : ℝ) : ℍ) := by
  rw [sq]
  ext
  · simp only [Quaternion.re_mul, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_smul,
      smul_eq_mul, Quaternion.re_coe]
    rw [Quaternion.normSq_def']; ring
  · simp; ring
  · simp; ring
  · simp; ring

/-- Forward edge-to-rotation correspondence on `v24`: for any edge $s(p, r) \in \mathrm{edges24}$,
the quotient $e = p r^{-1}$ lies in `v16`, satisfies $e^3 = -1$, and represents a 3-fold rotation
in `T`. -/
theorem edge24_quotient_threeFold {p r : ℍ} (he : s(p, r) ∈ edges24) :
    let e := p * r⁻¹
    e ∈ v16 ∧ e ^ 3 = -1 ∧
      ∃ hu : e ∈ unitary ℍ, orderOf (quatConjRight ⟨e, hu⟩) = 3 := by
  obtain ⟨hp, hr, hip⟩ := mem_edges24_iff.mp he
  have hinv : r⁻¹ = star r := inv_eq_star_of_mem_v24 hr
  have he_mem24 : p * r⁻¹ ∈ v24 := by rw [hinv]; exact mul_mem_v24 hp (star_mem_v24_iff.mpr hr)
  have he_v16 : p * r⁻¹ ∈ v16 := by
    rw [hinv]; exact (abs_inner_eq_half_iff hp hr).mp (by simp [hip])
  have he_re : (p * r⁻¹).re = 1 / 2 := by
    rw [hinv, ← Quaternion.inner_def, hip]
  have he_ns : Quaternion.normSq (p * r⁻¹) = 1 := normSq_eq_one_of_mem_v16 he_v16
  have he_sq_char : (p * r⁻¹) ^ 2 = p * r⁻¹ - 1 := by
    rw [quat_sq_eq_two_mul_re_sub_normSq, he_re, he_ns]
    norm_num
  have he_cube : (p * r⁻¹) ^ 3 = -1 := by
    calc
      (p * r⁻¹) ^ 3 = (p * r⁻¹) ^ 2 * (p * r⁻¹) := pow_succ _ 2
      _ = (p * r⁻¹ - 1) * (p * r⁻¹) := by rw [he_sq_char]
      _ = (p * r⁻¹) ^ 2 - p * r⁻¹ := by rw [sub_mul, one_mul, sq]
      _ = -1 := by rw [he_sq_char]; abel
  have hu : p * r⁻¹ ∈ unitary ℍ :=
    (mem_unitary_quaternion_iff _).mpr (norm_eq_one_of_mem_v16 he_v16)
  exact ⟨he_v16, he_cube, hu, (mem_v16_iff_orderOf_eq_three he_mem24).mp he_v16⟩

/-- Formalization Note Item 2 counterexample (algebraic condition): $(-1) \cdot 1^{-1} = -1$
satisfies $e^3 = -1$, yet $s(-1, 1) \notin \mathrm{edges24}$ and $-1$ projects to the identity
rotation. -/
theorem errata_v24_cube_eq_neg_one_not_edge :
    (-1 : ℍ) ∈ v24 ∧ (1 : ℍ) ∈ v24 ∧ ((-1 : ℍ) * (1 : ℍ)⁻¹) ^ 3 = -1 ∧
      s((-1 : ℍ), (1 : ℍ)) ∉ edges24 ∧ quatConjRight (-1) = 1 := by
  refine ⟨(mem_v24_iff _).mpr (Or.inr neg_one_mem_v8),
    (mem_v24_iff _).mpr (Or.inr one_mem_v8), by simp [pow_three], ?_,
    (quatConjRight_eq_one_iff (-1)).mpr (Or.inr rfl)⟩
  rw [mem_edges24_iff]
  rintro ⟨_, _, hip⟩
  simp at hip; norm_num at hip

/-- Formalization Note Item 2 counterexample (three-fold rotation condition):
$p = \frac{1}{2}(-1 + \mathbf{i} + \mathbf{j} + \mathbf{k}) \in V_{24}$ induces a 3-fold
rotation with $e^3 = 1$, yet $s(p, 1) \notin \mathrm{edges24}$. -/
theorem errata_v24_threeFold_not_edge :
    let p : ℍ := ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
    p ∈ v24 ∧ (1 : ℍ) ∈ v24 ∧
      ∃ hp : p ∈ unitary ℍ, orderOf (quatConjRight ⟨p, hp⟩) = 3 ∧
        (p * (1 : ℍ)⁻¹) ^ 3 = 1 ∧ s(p, (1 : ℍ)) ∉ edges24 := by
  intro p
  have hp16 : p ∈ v16 := by rw [mem_v16_iff]; norm_num [p]
  have hp24 : p ∈ v24 := (mem_v24_iff _).mpr (Or.inl hp16)
  have hp_unit : p ∈ unitary ℍ := (mem_unitary_quaternion_iff p).mpr (norm_eq_one_of_mem_v16 hp16)
  refine ⟨hp24, (mem_v24_iff _).mpr (Or.inr one_mem_v8), hp_unit,
    (mem_v16_iff_orderOf_eq_three hp24).mp hp16, ?_, ?_⟩
  · rw [inv_one, mul_one, pow_three]; ext <;> simp [p] <;> norm_num
  · rw [mem_edges24_iff]; rintro ⟨_, _, hip⟩; simp [Quaternion.inner_def, p] at hip; norm_num at hip

/-- Sharp repaired characterization of `edges24` in terms of `p * r⁻¹` (first form: $e^3 = -1$
with $e \neq -1$). -/
theorem mem_edges24_iff_mul_inv_cube_eq_neg_one_and_ne {p r : ℍ} (hp : p ∈ v24) (hr : r ∈ v24) :
    s(p, r) ∈ edges24 ↔ (p * r⁻¹) ^ 3 = -1 ∧ p * r⁻¹ ≠ -1 := by
  constructor
  · intro he
    obtain ⟨_, h3, _⟩ := edge24_quotient_threeFold he
    refine ⟨h3, fun heq => ?_⟩
    obtain ⟨_, _, hip⟩ := mem_edges24_iff.mp he
    rw [inv_eq_star_of_mem_v24 hr] at heq
    have hre := congrArg (fun q : ℍ => q.re) heq
    rw [← Quaternion.inner_def, hip] at hre
    norm_num at hre
  · rintro ⟨h3, hne⟩
    have hre_inner : (p * r⁻¹).re = ⟪p, r⟫_ℝ := by
      rw [inv_eq_star_of_mem_v24 hr, Quaternion.inner_def]
    have hfactor : (p * r⁻¹ + 1) * ((p * r⁻¹) ^ 2 - p * r⁻¹ + 1) = 0 := by
      calc
        (p * r⁻¹ + 1) * ((p * r⁻¹) ^ 2 - p * r⁻¹ + 1)
            = (p * r⁻¹) * (p * r⁻¹) ^ 2 - (p * r⁻¹) * (p * r⁻¹) + p * r⁻¹ +
                ((p * r⁻¹) ^ 2 - p * r⁻¹ + 1) := by noncomm_ring
        _ = (p * r⁻¹) ^ 3 + 1 := by rw [← pow_succ', ← sq]; abel
        _ = 0 := by rw [h3, neg_add_cancel]
    have hne0 : p * r⁻¹ + 1 ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
    have hquad : (p * r⁻¹) ^ 2 - p * r⁻¹ + 1 = 0 := by
      by_contra hq0
      have hprod0 : ‖(p * r⁻¹ + 1) * ((p * r⁻¹) ^ 2 - p * r⁻¹ + 1)‖ = 0 := by
        rw [hfactor, norm_zero]
      rw [norm_mul, mul_eq_zero] at hprod0
      exact hprod0.elim (fun h => hne0 (norm_eq_zero.mp h)) (fun h => hq0 (norm_eq_zero.mp h))
    have he24 : p * r⁻¹ ∈ v24 := by
      rw [inv_eq_star_of_mem_v24 hr]; exact mul_mem_v24 hp (star_mem_v24_iff.mpr hr)
    have hspec := inner_mem_spectrum_of_mem_v24 hp hr
    rw [← hre_inner] at hspec
    have h2 : (p * r⁻¹) ^ 2 = p * r⁻¹ - 1 := by
      calc
        (p * r⁻¹) ^ 2 = ((p * r⁻¹) ^ 2 - p * r⁻¹ + 1) + (p * r⁻¹ - 1) := by abel
        _ = p * r⁻¹ - 1 := by rw [hquad, zero_add]
    have hre_sq : ((p * r⁻¹) ^ 2).re = (p * r⁻¹).re - 1 := by
      simpa using congrArg (fun q : ℍ => q.re) h2
    have hns1 : Quaternion.normSq (p * r⁻¹) = 1 := normSq_eq_one_of_mem_v24 he24
    have hchar_re : ((p * r⁻¹) ^ 2).re = 2 * (p * r⁻¹).re ^ 2 - 1 := by
      have hchar := congrArg (fun q : ℍ => q.re) (quat_sq_eq_two_mul_re_sub_normSq (p * r⁻¹))
      rw [hns1] at hchar
      simp only [Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_coe, smul_eq_mul] at hchar
      linarith [hchar, show (p * r⁻¹).re ^ 2 = (p * r⁻¹).re * (p * r⁻¹).re from sq _]
    have he_re : (p * r⁻¹).re = 1 / 2 := by
      rcases hspec with h | h | h | h | h
      · exfalso; rw [h] at hre_sq hchar_re; linarith
      · exfalso; rw [h] at hre_sq hchar_re; linarith
      · exfalso
        have hsq0 : (p * r⁻¹) ^ 2 = -1 := by
          rw [Quaternion.sq_eq_neg_normSq.mpr h, hns1, Quaternion.coe_one]
        have he0 : p * r⁻¹ = 0 := by
          calc
            p * r⁻¹ = (p * r⁻¹ - 1) + 1 := by abel
            _ = (p * r⁻¹) ^ 2 + 1 := by rw [← h2]
            _ = 0 := by rw [hsq0, neg_add_cancel]
        rw [he0, map_zero] at hns1
        norm_num at hns1
      · exact h
      · exfalso; rw [h] at hre_sq hchar_re; linarith
    exact mem_edges24_iff.mpr ⟨hp, hr, hre_inner.symm.trans he_re⟩

/-- Sharp repaired characterization of `edges24` (second form: $p r^{-1} \in V_{16}$ and
$(p r^{-1})^3 = -1$). -/
theorem mem_edges24_iff_mul_inv_mem_v16_and_cube_eq_neg_one {p r : ℍ} (hp : p ∈ v24)
    (hr : r ∈ v24) :
    s(p, r) ∈ edges24 ↔ p * r⁻¹ ∈ v16 ∧ (p * r⁻¹) ^ 3 = -1 := by
  constructor
  · intro he
    obtain ⟨hv16, h3, _⟩ := edge24_quotient_threeFold he
    exact ⟨hv16, h3⟩
  · rintro ⟨hv16, h3⟩
    refine (mem_edges24_iff_mul_inv_cube_eq_neg_one_and_ne hp hr).mpr ⟨h3, fun heq => ?_⟩
    have hre := ((mem_v16_iff _).mp hv16).1
    rw [heq] at hre; simp at hre; norm_num at hre

/-- Sharp repaired characterization of `edges24` (real-part form: $\mathrm{re}(p r^{-1}) = 1/2$). -/
theorem mem_edges24_iff_mul_inv_re_eq_half {p r : ℍ} (hp : p ∈ v24) (hr : r ∈ v24) :
    s(p, r) ∈ edges24 ↔ (p * r⁻¹).re = 1 / 2 := by
  rw [mem_edges24_iff, inv_eq_star_of_mem_v24 hr, Quaternion.inner_def]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hp, hr, h⟩⟩

/-- The four mutually orthogonal three-fold generators in $V_{16}^+ \subset V_{24}$ having real
part $1/2$. -/
noncomputable def threeFoldGen : Fin 4 → ℍ :=
  ![⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2, -1 / 2, -1 / 2⟩,
    ⟨1 / 2, -1 / 2, 1 / 2, -1 / 2⟩, ⟨1 / 2, -1 / 2, -1 / 2, 1 / 2⟩]

theorem threeFoldGen_orthonormal : Orthonormal ℝ threeFoldGen := by
  rw [orthonormal_iff_ite]
  intro i j
  have hns (k : Fin 4) : Quaternion.normSq (threeFoldGen k) = 1 := by
    fin_cases k <;> simp [threeFoldGen, Quaternion.normSq_def'] <;> norm_num
  fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
  all_goals first
    | (rw [Quaternion.inner_self]; exact hns _)
    | (simp [threeFoldGen, Quaternion.inner_def]; norm_num)

theorem threeFoldGen_mem_v16Plus_and_re (k : Fin 4) :
    threeFoldGen k ∈ v16Plus ∧ (threeFoldGen k).re = 1 / 2 := by
  fin_cases k <;> simp only [threeFoldGen, mem_v16Plus_iff, mem_v16_iff] <;> norm_num

theorem threeFoldGen_mem_v24 (k : Fin 4) : threeFoldGen k ∈ v24 := by
  classical
  refine (mem_v24_iff _).mpr (Or.inl ?_)
  rw [v16_def]
  exact Finset.mem_union_left _ (threeFoldGen_mem_v16Plus_and_re k).1

@[simp, grind =] theorem threeFoldGen_cube (k : Fin 4) : threeFoldGen k ^ 3 = -1 := by
  fin_cases k <;> (simp only [threeFoldGen, pow_three]; ext <;> simp <;> norm_num)

private lemma mem_v16_re_eq_half_iff_threeFoldGen (q : ℍ) :
    q ∈ v16 ∧ q.re = 1 / 2 ↔ ∃ k : Fin 4, q = threeFoldGen k ∨ q = star (threeFoldGen k) := by
  constructor
  · rintro ⟨hq16, hre⟩
    rcases (mem_v16_iff q).mp hq16 with ⟨_, hi, hj, hk⟩
    have hq_eq : q = ⟨1 / 2, q.imI, q.imJ, q.imK⟩ := by ext <;> simp [hre]
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hk with hk | hk
    · exact ⟨0, Or.inl (by rw [hq_eq, hi, hj, hk]; rfl)⟩
    · exact ⟨3, Or.inr (by rw [hq_eq, hi, hj, hk]; ext <;> simp [threeFoldGen] <;> norm_num)⟩
    · exact ⟨2, Or.inr (by rw [hq_eq, hi, hj, hk]; ext <;> simp [threeFoldGen] <;> norm_num)⟩
    · exact ⟨1, Or.inl (by rw [hq_eq, hi, hj, hk]; rfl)⟩
    · exact ⟨1, Or.inr (by rw [hq_eq, hi, hj, hk]; ext <;> simp [threeFoldGen] <;> norm_num)⟩
    · exact ⟨2, Or.inl (by rw [hq_eq, hi, hj, hk]; rfl)⟩
    · exact ⟨3, Or.inl (by rw [hq_eq, hi, hj, hk]; rfl)⟩
    · exact ⟨0, Or.inr (by rw [hq_eq, hi, hj, hk]; ext <;> simp [threeFoldGen] <;> norm_num)⟩
  · rintro ⟨k, rfl | rfl⟩
    · have hk := threeFoldGen_mem_v16Plus_and_re k
      exact ⟨((mem_v16Plus_iff _).mp hk.1).1, hk.2⟩
    · have hk := threeFoldGen_mem_v16Plus_and_re k
      exact ⟨star_mem_v16_iff.mpr ((mem_v16Plus_iff _).mp hk.1).1, by simp [hk.2]⟩

private lemma threeFoldGen_pair_disjoint {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) :
    threeFoldGen k₁ ≠ threeFoldGen k₂ ∧ threeFoldGen k₁ ≠ star (threeFoldGen k₂) := by
  constructor
  · intro h; apply hne
    fin_cases k₁ <;> fin_cases k₂ <;>
      first | rfl | (simp [threeFoldGen, QuaternionAlgebra.ext_iff] at h; norm_num at h)
  · intro h
    have h1 := (threeFoldGen_mem_v16Plus_and_re k₁).1
    have h2 : star (threeFoldGen k₂) ∈ v16Minus :=
      star_mem_v16Minus_iff.mpr (threeFoldGen_mem_v16Plus_and_re k₂).1
    exact Finset.disjoint_left.mp disjoint_v16Plus_v16Minus h1 (h ▸ h2)

/-- The 24 edges of `v24` corresponding to three-fold rotations about axis `k : Fin 4`. -/
noncomputable def axisEdges24 (k : Fin 4) : Finset (Sym2 ℍ) :=
  by classical exact edges24.filter fun e =>
    ∃ p r : ℍ, e = s(p, r) ∧ (p * r⁻¹ = threeFoldGen k ∨ p * r⁻¹ = star (threeFoldGen k))

theorem mem_axisEdges24_iff {k : Fin 4} {p r : ℍ} :
    s(p, r) ∈ axisEdges24 k ↔
      s(p, r) ∈ edges24 ∧ (p * r⁻¹ = threeFoldGen k ∨ p * r⁻¹ = star (threeFoldGen k)) := by
  classical
  simp only [axisEdges24, Finset.mem_filter, Sym2.eq_iff]
  constructor
  · rintro ⟨he, a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h⟩
    · exact ⟨he, h⟩
    · obtain ⟨hp, hr, _⟩ := mem_edges24_iff.mp he
      have hstar : p * r⁻¹ = star (r * p⁻¹) := by
        rw [inv_eq_star_of_mem_v24 hp, inv_eq_star_of_mem_v24 hr, star_mul, star_star]
      rcases h with h | h
      · exact ⟨he, Or.inr (by rw [hstar, h])⟩
      · exact ⟨he, Or.inl (by rw [hstar, h, star_star])⟩
  · rintro ⟨he, h⟩
    exact ⟨he, p, r, Or.inl ⟨rfl, rfl⟩, h⟩

/-- The four 24-edge axis families `axisEdges24 k` are pairwise disjoint and partition the 96
edges of `edges24`. -/
theorem pairwiseDisjoint_axisEdges24 :
    ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint axisEdges24 := by
  intro k₁ _ k₂ _ hne
  change Disjoint (axisEdges24 k₁) (axisEdges24 k₂)
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with | _ p r =>
  obtain ⟨_, hk1⟩ := (mem_axisEdges24_iff (k := k₁)).mp h1
  obtain ⟨_, hk2⟩ := (mem_axisEdges24_iff (k := k₂)).mp h2
  obtain ⟨hdp, hdn⟩ := threeFoldGen_pair_disjoint hne
  rcases hk1 with hk1 | hk1 <;> rcases hk2 with hk2 | hk2
  · exact hdp (hk1.symm.trans hk2)
  · exact hdn (hk1.symm.trans hk2)
  · exact hdn.symm (by simpa [star_star] using (congrArg star (hk1.symm.trans hk2)).symm)
  · exact hdp (by simpa [star_star] using congrArg star (hk1.symm.trans hk2))

theorem biUnion_axisEdges24_eq_edges24 :
    (by classical exact Finset.univ.biUnion axisEdges24) = edges24 := by
  classical
  ext e; induction e using Sym2.ind with | _ p r =>
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_axisEdges24_iff]
  constructor
  · rintro ⟨_, he, _⟩; exact he
  · intro he
    obtain ⟨hp, hr, _⟩ := mem_edges24_iff.mp he
    have he16 := (mem_edges24_iff_mul_inv_mem_v16_and_cube_eq_neg_one hp hr).mp he |>.1
    have hre := (mem_edges24_iff_mul_inv_re_eq_half hp hr).mp he
    obtain ⟨k, hk⟩ := (mem_v16_re_eq_half_iff_threeFoldGen (p * r⁻¹)).mp ⟨he16, hre⟩
    exact ⟨k, he, hk⟩

@[simp, grind =] theorem card_axisEdges24 (k : Fin 4) : (axisEdges24 k).card = 24 := by
  classical
  let f : ℍ → Sym2 ℍ := fun r => s(threeFoldGen k * r, r)
  have hf_mem (r : ℍ) (hr : r ∈ v24) : f r ∈ axisEdges24 k := by
    have hk24 : threeFoldGen k ∈ v24 := threeFoldGen_mem_v24 k
    have hprod24 : threeFoldGen k * r ∈ v24 := mul_mem_v24 hk24 hr
    have hr0 : r ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v24 hr; simp [h0] at hn
    have hmul_inv : (threeFoldGen k * r) * r⁻¹ = threeFoldGen k := by
      rw [mul_assoc, mul_inv_cancel₀ hr0, mul_one]
    have he : s(threeFoldGen k * r, r) ∈ edges24 :=
      (mem_edges24_iff_mul_inv_re_eq_half hprod24 hr).mpr
        (by rw [hmul_inv]; exact (threeFoldGen_mem_v16Plus_and_re k).2)
    exact mem_axisEdges24_iff.mpr ⟨he, Or.inl hmul_inv⟩
  have heq : v24.image f = axisEdges24 k := by
    ext e; induction e using Sym2.ind with | _ p r =>
    simp only [Finset.mem_image, f, mem_axisEdges24_iff]
    constructor
    · rintro ⟨x, hx, hfx⟩
      have hx' := hf_mem x hx
      dsimp [f] at hx'
      rwa [hfx, mem_axisEdges24_iff] at hx'
    · rintro ⟨he, hk | hk⟩
      · obtain ⟨_, hr, _⟩ := mem_edges24_iff.mp he
        have hr0 : r ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v24 hr; simp [h0] at hn
        refine ⟨r, hr, ?_⟩
        have hpr : threeFoldGen k * r = p := by
          calc
            threeFoldGen k * r = (p * r⁻¹) * r := by rw [hk]
            _ = p := by rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
        rw [hpr]
      · obtain ⟨hp, hr, _⟩ := mem_edges24_iff.mp he
        have hp0 : p ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v24 hp; simp [h0] at hn
        refine ⟨p, hp, ?_⟩
        have hrp : r * p⁻¹ = threeFoldGen k := by
          rw [inv_eq_star_of_mem_v24 hp, ← star_star (r * star p), star_mul, star_star,
            ← inv_eq_star_of_mem_v24 hr, hk, star_star]
        have hr_eq : threeFoldGen k * p = r := by
          calc
            threeFoldGen k * p = (r * p⁻¹) * p := by rw [hrp]
            _ = r := by rw [mul_assoc, inv_mul_cancel₀ hp0, mul_one]
        rw [hr_eq, Sym2.eq_swap]
  have hinj : Function.Injective f := by
    intro r₁ r₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · by_cases hne0 : r₂ = 0
      · rw [hne0, mul_zero] at h2; exact h2.trans hne0.symm
      · exfalso
        have hsq : threeFoldGen k ^ 2 * r₂ = r₂ := by
          calc
            threeFoldGen k ^ 2 * r₂ = threeFoldGen k * (threeFoldGen k * r₂) := by
                rw [sq, mul_assoc]
            _ = threeFoldGen k * r₁ := by rw [h2]
            _ = r₂ := h1
        have hcube : threeFoldGen k ^ 3 * r₂ = threeFoldGen k * r₂ := by
          calc
            threeFoldGen k ^ 3 * r₂ = threeFoldGen k * (threeFoldGen k ^ 2 * r₂) := by
                rw [pow_succ', mul_assoc]
            _ = threeFoldGen k * r₂ := by rw [hsq]
        rw [threeFoldGen_cube, neg_one_mul] at hcube
        have hr1_eq : r₁ = -r₂ := h2.trans hcube.symm
        rw [hr1_eq, mul_neg] at h1
        have h1' : threeFoldGen k * r₂ = -r₂ := neg_eq_iff_eq_neg.mp h1
        have hk_neg1 : threeFoldGen k = -1 :=
          mul_right_cancel₀ hne0 (h1'.trans (neg_one_mul r₂).symm)
        have hre := (threeFoldGen_mem_v16Plus_and_re k).2
        rw [hk_neg1] at hre; simp at hre; norm_num at hre
  rw [← heq, Finset.card_image_of_injective _ hinj, card_v24]

/-- The 6-element cyclic subgroup of `v24` generated by `threeFoldGen k`, forming a regular
hexagon on the great circle $S^3 \cap \mathrm{span}\{1, \mathrm{threeFoldGen}\, k\}$. -/
noncomputable def hexCycleSubgroup (k : Fin 4) : Finset ℍ :=
  by classical exact (Finset.univ : Finset (Fin 6)).image fun m : Fin 6 => threeFoldGen k ^ m.val

@[simp, grind =] theorem card_hexCycleSubgroup (k : Fin 4) : (hexCycleSubgroup k).card = 6 := by
  classical
  have hinj : Function.Injective (fun m : Fin 6 => threeFoldGen k ^ m.val) := by
    have h6 : ∀ a b : Fin 6, threeFoldGen k ^ a.val = threeFoldGen k ^ b.val → a = b := by
      intro a b hab
      have hre (n : ℕ) (hn : n < 6) :
          (threeFoldGen k ^ n).re =
            if n = 0 then 1 else if n = 1 ∨ n = 5 then 1 / 2
            else if n = 2 ∨ n = 4 then -1 / 2 else -1 := by
        fin_cases k <;> interval_cases n <;>
          simp [threeFoldGen, pow_succ, pow_zero] <;> norm_num
      have himI (n : ℕ) (hn : n < 6) :
          (threeFoldGen k ^ n).imI =
            (if k = 0 ∨ k = 1 then 1 else -1) *
              (if n = 1 ∨ n = 2 then 1 / 2 else if n = 4 ∨ n = 5 then -1 / 2 else 0) := by
        fin_cases k <;> interval_cases n <;>
          simp [threeFoldGen, pow_succ, pow_zero] <;> norm_num
      have hre_eq := congrArg (fun q : ℍ => q.re) hab
      have him_eq := congrArg (fun q : ℍ => q.imI) hab
      rw [hre a.val a.isLt, hre b.val b.isLt] at hre_eq
      rw [himI a.val a.isLt, himI b.val b.isLt] at him_eq
      fin_cases a <;> fin_cases b <;> fin_cases k <;>
        solve | norm_num at hre_eq | norm_num at him_eq | rfl
    exact h6
  rw [hexCycleSubgroup, Finset.card_image_of_injective _ hinj, Finset.card_fin]

theorem hexCycleSubgroup_subset_v24_and_greatCircle (k : Fin 4) :
    hexCycleSubgroup k ⊆ v24 ∧
      ∀ x ∈ hexCycleSubgroup k,
        x ∈ Metric.sphere (0 : ℍ) 1 ∩ (Submodule.span ℝ ({1, threeFoldGen k} : Set ℍ) : Set ℍ) := by
  classical
  have hmem_v24 (n : ℕ) : threeFoldGen k ^ n ∈ v24 := by
    induction n with
    | zero => rw [pow_zero]; exact (mem_v24_iff _).mpr (Or.inr one_mem_v8)
    | succ m ih => rw [pow_succ]; exact mul_mem_v24 ih (threeFoldGen_mem_v24 k)
  have hsq : threeFoldGen k ^ 2 = threeFoldGen k - 1 := by
    have hns : Quaternion.normSq (threeFoldGen k) = 1 :=
      normSq_eq_one_of_mem_v24 (threeFoldGen_mem_v24 k)
    have hre := (threeFoldGen_mem_v16Plus_and_re k).2
    rw [quat_sq_eq_two_mul_re_sub_normSq, hre, hns]
    norm_num
  have hmem_span_pair (n : ℕ) :
      threeFoldGen k ^ n ∈ Submodule.span ℝ ({1, threeFoldGen k} : Set ℍ) ∧
        threeFoldGen k ^ (n + 1) ∈ Submodule.span ℝ ({1, threeFoldGen k} : Set ℍ) := by
    induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero]; exact Submodule.subset_span (Set.mem_insert _ _)
        · rw [pow_one]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have hstep : threeFoldGen k ^ (m + 2) = threeFoldGen k ^ (m + 1) - threeFoldGen k ^ m := by
          rw [pow_add _ m 2, hsq, mul_sub, mul_one, ← pow_succ]
        rw [hstep]
        exact Submodule.sub_mem _ ih.2 ih.1
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact hmem_v24 m.val
  · rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    exact ⟨mem_sphere_of_mem_v24 (hmem_v24 m.val), (hmem_span_pair m.val).1⟩

/-- For each axis `k : Fin 4`, the right cosets of `hexCycleSubgroup k` in `v24` form exactly 4
pairwise disjoint 6-element hexagonal rings whose cycle edges partition `axisEdges24 k` ($4 \times
6 = 24$). -/
theorem card_hexCycleCosets_eq_four (k : Fin 4) :
    (@Finset.card (Finset ℍ)
      (by classical exact v24.image fun r => (hexCycleSubgroup k).image (· * r))) = 4 := by
  classical
  let coset : ℍ → Finset ℍ := fun r => (hexCycleSubgroup k).image (· * r)
  have hcoset_card (r : ℍ) (hr : r ∈ v24) : (coset r).card = 6 := by
    have hr0 : r ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v24 hr; simp [h0] at hn
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ hr0), card_hexCycleSubgroup]
  have hcoset_sub (r : ℍ) (hr : r ∈ v24) : coset r ⊆ v24 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    exact mul_mem_v24 ((hexCycleSubgroup_subset_v24_and_greatCircle k).1 hg) hr
  have hcoset_disj_or_eq {r₁ r₂ : ℍ} :
      coset r₁ = coset r₂ ∨ Disjoint (coset r₁) (coset r₂) := by
    by_cases hne : Disjoint (coset r₁) (coset r₂)
    · exact Or.inr hne
    · left
      rw [Finset.not_disjoint_iff] at hne
      rcases hne with ⟨x, hx1, hx2⟩
      rcases Finset.mem_image.mp hx1 with ⟨g₁, hg₁, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨g₂, hg₂, hg_eq⟩
      rcases Finset.mem_image.mp hg₁ with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hg₂ with ⟨m₂, _, rfl⟩
      have hpow6 : threeFoldGen k ^ 6 = 1 := by
        rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, threeFoldGen_cube, neg_mul_neg, one_mul]
      have hpow_mem (n : ℕ) : threeFoldGen k ^ n ∈ hexCycleSubgroup k := by
        have hmod : threeFoldGen k ^ n = threeFoldGen k ^ (n % 6) := by
          conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, hpow6, one_pow, one_mul]
        rw [hmod]
        exact Finset.mem_image.mpr ⟨⟨n % 6, Nat.mod_lt n (by decide)⟩, Finset.mem_univ _, rfl⟩
      have hr2_eq : r₂ = threeFoldGen k ^ (m₁.val + (6 - m₂.val)) * r₁ := by
        have h2 : threeFoldGen k ^ (6 - m₂.val) * (threeFoldGen k ^ m₂.val * r₂) =
            threeFoldGen k ^ (6 - m₂.val) * (threeFoldGen k ^ m₁.val * r₁) := by rw [hg_eq]
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt m₂.isLt), hpow6, one_mul,
          ← mul_assoc, ← pow_add, add_comm (6 - m₂.val)] at h2
        exact h2
      have hsub12 (a b : ℍ) (hrel : ∃ n : ℕ, b = threeFoldGen k ^ n * a) :
          coset b ⊆ coset a := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
        rcases Finset.mem_image.mp hg with ⟨m, _, rfl⟩
        rcases hrel with ⟨n, rfl⟩
        rw [← mul_assoc, ← pow_add]
        exact Finset.mem_image.mpr ⟨_, hpow_mem _, rfl⟩
      have hr1_eq : r₁ = threeFoldGen k ^ (m₂.val + (6 - m₁.val)) * r₂ := by
        have h1 : threeFoldGen k ^ (6 - m₁.val) * (threeFoldGen k ^ m₁.val * r₁) =
            threeFoldGen k ^ (6 - m₁.val) * (threeFoldGen k ^ m₂.val * r₂) := by rw [hg_eq]
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt m₁.isLt), hpow6, one_mul,
          ← mul_assoc, ← pow_add, add_comm (6 - m₁.val)] at h1
        exact h1
      exact Finset.Subset.antisymm (hsub12 r₂ r₁ ⟨_, hr1_eq⟩) (hsub12 r₁ r₂ ⟨_, hr2_eq⟩)
  let C := v24.image coset
  have hU : C.biUnion id = v24 := by
    ext x
    simp only [Finset.mem_biUnion, C, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨S, ⟨r, hr, rfl⟩, hx⟩; exact hcoset_sub r hr hx
    · intro hx
      refine ⟨coset x, ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨1, ?_, one_mul x⟩⟩
      exact Finset.mem_image.mpr ⟨(0 : Fin 6), Finset.mem_univ _, pow_zero _⟩
  have hcard_sum : v24.card = ∑ S ∈ C, S.card := by
    rw [← hU, Finset.card_biUnion]
    · rfl
    · intro S₁ hS₁ S₂ hS₂ hne
      rcases Finset.mem_image.mp hS₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨r₂, _, rfl⟩
      exact hcoset_disj_or_eq.resolve_left hne
  have h6 : ∑ S ∈ C, S.card = C.card * 6 := by
    have hconst : ∀ S ∈ C, S.card = 6 := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨r, hr, rfl⟩
      exact hcoset_card r hr
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [h6, card_v24] at hcard_sum
  have hC4 : C.card = 4 := by omega
  convert hC4

theorem axisEdges24_eq_biUnion_hexCycles (k : Fin 4) :
    axisEdges24 k =
      (by
        classical
        exact (v24.image fun r => (hexCycleSubgroup k).image (· * r)).biUnion
          fun C => edges24.filter fun e => ∀ v ∈ e, v ∈ C) := by
  classical
  ext e; induction e using Sym2.ind with | _ p r =>
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Sym2.mem_iff,
    forall_eq_or_imp, forall_eq, mem_axisEdges24_iff]
  constructor
  · rintro ⟨he, hk | hk⟩
    · obtain ⟨_, hr, _⟩ := mem_edges24_iff.mp he
      have hr0 : r ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v24 hr; simp [h0] at hn
      have hp_eq : threeFoldGen k * r = p := by
        calc
          threeFoldGen k * r = (p * r⁻¹) * r := by rw [hk]
          _ = p := by rw [mul_assoc, inv_mul_cancel₀ hr0, mul_one]
      refine ⟨(hexCycleSubgroup k).image (· * r), ⟨r, hr, rfl⟩, he, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨threeFoldGen k,
          Finset.mem_image.mpr ⟨(1 : Fin 6), Finset.mem_univ _, pow_one _⟩, hp_eq⟩
      · exact Finset.mem_image.mpr ⟨1,
          Finset.mem_image.mpr ⟨(0 : Fin 6), Finset.mem_univ _, pow_zero _⟩, one_mul r⟩
    · obtain ⟨hp, hr, _⟩ := mem_edges24_iff.mp he
      have hp0 : p ≠ 0 := by intro h0; have hn := norm_eq_one_of_mem_v24 hp; simp [h0] at hn
      have hr_eq : threeFoldGen k * p = r := by
        have hst : r * p⁻¹ = threeFoldGen k := by
          rw [inv_eq_star_of_mem_v24 hp, ← star_star (r * star p), star_mul, star_star,
            ← inv_eq_star_of_mem_v24 hr, hk, star_star]
        calc
          threeFoldGen k * p = (r * p⁻¹) * p := by rw [hst]
          _ = r := by rw [mul_assoc, inv_mul_cancel₀ hp0, mul_one]
      refine ⟨(hexCycleSubgroup k).image (· * p), ⟨p, hp, rfl⟩, he, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨1,
          Finset.mem_image.mpr ⟨(0 : Fin 6), Finset.mem_univ _, pow_zero _⟩, one_mul p⟩
      · exact Finset.mem_image.mpr ⟨threeFoldGen k,
          Finset.mem_image.mpr ⟨(1 : Fin 6), Finset.mem_univ _, pow_one _⟩, hr_eq⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, he, hpC, hrC⟩
    rcases Finset.mem_image.mp hpC with ⟨gp, hgp, rfl⟩
    rcases Finset.mem_image.mp hrC with ⟨gr, hgr, rfl⟩
    rcases Finset.mem_image.mp hgp with ⟨mp, _, rfl⟩
    rcases Finset.mem_image.mp hgr with ⟨mr, _, rfl⟩
    obtain ⟨_, hr_mem, hip⟩ := mem_edges24_iff.mp he
    have hquot : (threeFoldGen k ^ mp.val * x) * (threeFoldGen k ^ mr.val * x)⁻¹ =
        threeFoldGen k ^ mp.val * star (threeFoldGen k ^ mr.val) := by
      rw [inv_eq_star_of_mem_v24 hr_mem, star_mul, mul_assoc,
        ← mul_assoc x (star x), Quaternion.self_mul_star,
        normSq_eq_one_of_mem_v24 hx, Quaternion.coe_one, one_mul]
    have hpow6 : threeFoldGen k ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, threeFoldGen_cube, neg_mul_neg, one_mul]
    have h_inv_gen : star (threeFoldGen k) = threeFoldGen k ^ 5 := by
      have h5 : threeFoldGen k ^ 5 * threeFoldGen k = 1 := by
        rw [← pow_succ, hpow6]
      have hns : threeFoldGen k * star (threeFoldGen k) = 1 := by
        rw [Quaternion.self_mul_star, normSq_eq_one_of_mem_v24 (threeFoldGen_mem_v24 k),
          Quaternion.coe_one]
      calc
        star (threeFoldGen k) = (threeFoldGen k ^ 5 * threeFoldGen k) * star (threeFoldGen k) := by
            rw [h5, one_mul]
        _ = threeFoldGen k ^ 5 * (threeFoldGen k * star (threeFoldGen k)) := mul_assoc _ _ _
        _ = threeFoldGen k ^ 5 := by rw [hns, mul_one]
    have hquot_pow : (threeFoldGen k ^ mp.val * x) * (threeFoldGen k ^ mr.val * x)⁻¹ =
        threeFoldGen k ^ ((mp.val + 5 * mr.val) % 6) := by
      rw [hquot, star_pow, h_inv_gen, ← pow_mul, ← pow_add]
      conv_lhs => rw [← Nat.div_add_mod (mp.val + 5 * mr.val) 6, pow_add, pow_mul, hpow6,
        one_pow, one_mul]
    have hre_half : (threeFoldGen k ^ ((mp.val + 5 * mr.val) % 6)).re = 1 / 2 := by
      rw [← hquot_pow, inv_eq_star_of_mem_v24 hr_mem, ← Quaternion.inner_def, hip]
    refine ⟨he, ?_⟩
    rw [hquot_pow]
    set m := (mp.val + 5 * mr.val) % 6
    have hm : m < 6 := Nat.mod_lt _ (by decide)
    interval_cases m
    · exfalso; norm_num at hre_half
    · left; rw [pow_one]
    · exfalso
      have h2 : (threeFoldGen k ^ 2).re = -1 / 2 := by
        fin_cases k <;> (simp [threeFoldGen, sq]; norm_num)
      linarith
    · exfalso
      rw [threeFoldGen_cube] at hre_half; simp at hre_half; norm_num at hre_half
    · exfalso
      have h4 : (threeFoldGen k ^ 4).re = -1 / 2 := by
        rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, threeFoldGen_cube, neg_one_mul, pow_one,
          Quaternion.re_neg, (threeFoldGen_mem_v16Plus_and_re k).2]; norm_num
      linarith
    · right; rw [← h_inv_gen]

end Papers.arxiv_2602_06095
