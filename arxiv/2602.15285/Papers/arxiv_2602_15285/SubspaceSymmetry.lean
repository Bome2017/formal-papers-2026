module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Papers.arxiv_2602_15285.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exterior Power Bridge, `GL(3, 2)` Symmetry, and Fano Seven-Set Geometry

Formalization of the skew-symmetric trivector correspondence, linear-dependence vanishing,
`GL(3, 2)` invariance, Fano-plane seven-set structure, shared-factor representative extraction,
and pairwise seven-set intersection reductions (`main.tex` §§3, 5, 6, and Appendix A) from
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`).

## Main definitions

* `Papers.arxiv_2602_15285.altTensorSubmodule`: the `𝔽₂`-submodule of alternating 3-tensors.
* `Papers.arxiv_2602_15285.altTensorSubmoduleEquivExterior`: canonical `𝔽₂`-linear
  isomorphism `altTensorSubmodule n ≃ₗ[ZMod 2] ⋀[ZMod 2]^3 (Fin n → ZMod 2)`.
* `Papers.arxiv_2602_15285.gl3Action`: action of `M ∈ Mat_{3 × 3}(𝔽₂)` on a rank-1 triple.

## Main results

* `Papers.arxiv_2602_15285.tripleWedge_eq_det`: `(u ∧ v ∧ w)_{ijk}` equals the `3 × 3`
  minor determinant over `𝔽₂`.
* `Papers.arxiv_2602_15285.tripleWedge_gl3_invariant`: `u ∧ v ∧ w` is invariant under
  every `M ∈ GL(3, 2)` (`main.tex` §3, App. A).
* `Papers.arxiv_2602_15285.tripleWedge_eq_zero_iff_not_linearIndependent`:
  `u ∧ v ∧ w = 0 ↔ ¬ LinearIndependent 𝔽₂ ![u, v, w]` (`main.tex` §3, App. A).
* `Papers.arxiv_2602_15285.tripleWedge_eq_iff_span_eq`,
  `Papers.arxiv_2602_15285.tripleWedge_eq_iff_sevenSet_eq`: linearly independent triples
  yield the same alternating tensor iff they span the same 3D subspace / seven-set.
* `Papers.arxiv_2602_15285.card_sevenSet_of_linearIndependent`,
  `Papers.arxiv_2602_15285.card_fano_triangles`: every independent seven-set has 7
  elements and 28 valid Fano-plane triangles (`main.tex` §5).
* `Papers.arxiv_2602_15285.exists_rep_with_third_of_mem_sevenSet`: any `z` in the
  seven-set of an independent triple can be chosen as its third factor (`main.tex` §5).
* `Papers.arxiv_2602_15285.card_inter_sevenSet_cases`,
  `Papers.arxiv_2602_15285.add_eq_zero_of_card_inter_sevenSet_eq_seven`,
  `Papers.arxiv_2602_15285.exists_tripleWedge_of_card_inter_sevenSet_eq_three`:
  pairwise intersection sizes lie in `{0, 1, 3, 7}`, with immediate rank reductions of 2
  and 1 for intersections of size 7 and 3 (`main.tex` §6).
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Matrix Module

/-! ### Determinant Formulas and Exterior Power Isomorphism (`main.tex` App. A) -/

/-- `(u ∧ v)_{ij}` equals the `2 × 2` minor determinant over `𝔽₂`. -/
theorem wedge2_eq_det {n : ℕ} (u v : Fin n → ZMod 2) (i j : Fin n) :
    wedge2 u v i j =
      (Matrix.of fun a b : Fin 2 ↦ ![u, v] a (![i, j] b)).det := by
  rw [Matrix.det_fin_two, wedge2_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (u j * v i) * h2

/-- `(u ∧ v ∧ w)_{ijk}` equals the `3 × 3` minor determinant over `𝔽₂`. -/
theorem tripleWedge_eq_det {n : ℕ} (u v w : Fin n → ZMod 2) (i j k : Fin n) :
    tripleWedge u v w i j k =
      (Matrix.of fun a b : Fin 3 ↦ ![u, v, w] a (![i, j, k] b)).det := by
  rw [Matrix.det_fin_three, tripleWedge_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination
    (u i * v k * w j + u j * v i * w k + u k * v j * w i) * h2

/-- The `𝔽₂`-submodule of alternating 3-tensors on `Fin n`. -/
def altTensorSubmodule (n : ℕ) :
    Submodule (ZMod 2) (Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) where
  carrier := { S | IsAltTensor S }
  add_mem' := fun h₁ h₂ ↦ h₁.add h₂
  zero_mem' := isAltTensor_zero n
  smul_mem' c S hS := by
    refine ⟨fun i j k ↦ ?_, fun i j k ↦ ?_, fun i j ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hS.swap12 i j k]
    · simp only [Pi.smul_apply, smul_eq_mul, hS.swap23 i j k]
    · simp only [Pi.smul_apply, smul_eq_mul, hS.diag12 i j, mul_zero]

theorem mem_altTensorSubmodule_iff {n : ℕ}
    (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    S ∈ altTensorSubmodule n ↔ IsAltTensor S := Iff.rfl

/-- Canonical basis `e_i ∧ e_j ∧ e_k` element of `altTensorSubmodule n` for an ordered
3-element subset `s`. -/
private noncomputable def exteriorBasis (n : ℕ) :
    Basis (Set.powersetCard (Fin n) 3) (ZMod 2) (⋀[ZMod 2]^3 (Fin n → ZMod 2)) :=
  (Pi.basisFun (ZMod 2) (Fin n)).exteriorPower 3

private noncomputable def altToExteriorLin (n : ℕ) :
    altTensorSubmodule n →ₗ[ZMod 2] ⋀[ZMod 2]^3 (Fin n → ZMod 2) where
  toFun S :=
    ∑ s : Set.powersetCard (Fin n) 3,
      S.1 (Set.powersetCard.ofFinEmbEquiv.symm s 0)
          (Set.powersetCard.ofFinEmbEquiv.symm s 1)
          (Set.powersetCard.ofFinEmbEquiv.symm s 2) • exteriorBasis n s
  map_add' S₁ S₂ := by
    simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c S := by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

private noncomputable def exteriorToAltTensor (n : ℕ) (ω : ⋀[ZMod 2]^3 (Fin n → ZMod 2)) :
    Tensor (ZMod 2) (Fin n) (Fin n) (Fin n) :=
  fun i j k ↦
    if h : ({i, j, k} : Finset (Fin n)).card = 3 then
      (exteriorBasis n).repr ω ⟨{i, j, k}, by simpa [Set.powersetCard] using h⟩
    else 0

private lemma exteriorToAltTensor_isAlt (n : ℕ) (ω : ⋀[ZMod 2]^3 (Fin n → ZMod 2)) :
    IsAltTensor (exteriorToAltTensor n ω) := by
  refine ⟨fun i j k ↦ ?_, fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · have hset : ({i, j, k} : Finset (Fin n)) = {j, i, k} := by
      ext x; simp [or_left_comm]
    simp only [exteriorToAltTensor, hset]
  · have hset : ({i, j, k} : Finset (Fin n)) = {i, k, j} := by
      ext x; simp [or_comm]
    simp only [exteriorToAltTensor, hset]
  · simp only [exteriorToAltTensor]
    have hcard : ({i, i, j} : Finset (Fin n)).card ≠ 3 := by
      have hsub : ({i, i, j} : Finset (Fin n)) = {i, j} := by
        ext x; simp
      rw [hsub]
      have hle : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    split_ifs with h
    · exact absurd h hcard
    · rfl

private noncomputable def exteriorToAltLin (n : ℕ) :
    ⋀[ZMod 2]^3 (Fin n → ZMod 2) →ₗ[ZMod 2] altTensorSubmodule n where
  toFun ω := ⟨exteriorToAltTensor n ω, exteriorToAltTensor_isAlt n ω⟩
  map_add' ω₁ ω₂ := by
    apply Subtype.ext
    funext i j k
    simp only [Submodule.coe_add, Pi.add_apply, exteriorToAltTensor, map_add, Finsupp.add_apply]
    split_ifs <;> simp
  map_smul' c ω := by
    apply Subtype.ext
    funext i j k
    simp only [SetLike.val_smul, Pi.smul_apply, exteriorToAltTensor, map_smul,
      Finsupp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private lemma powersetCard_three_eq_triple {n : ℕ} (s : Set.powersetCard (Fin n) 3) :
    ({Set.powersetCard.ofFinEmbEquiv.symm s 0,
      Set.powersetCard.ofFinEmbEquiv.symm s 1,
      Set.powersetCard.ofFinEmbEquiv.symm s 2} : Finset (Fin n)) = s.1 := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hiff : x ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm s) ↔ x ∈ s.1 :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x
  rw [← hiff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem altTensor_eq_of_triple_set_eq {n : ℕ}
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (hS : IsAltTensor S)
    {i j k a b c : Fin n} (hcard : ({i, j, k} : Finset (Fin n)).card = 3)
    (hset : ({i, j, k} : Finset (Fin n)) = {a, b, c}) :
    S i j k = S a b c := by
  have hij : i ≠ j := by
    rintro rfl
    have : ({i, i, k} : Finset (Fin n)).card ≤ 2 := by
      have : ({i, i, k} : Finset (Fin n)) = {i, k} := by ext x; simp
      rw [this]; exact Finset.card_le_two
    omega
  have hik : i ≠ k := by
    rintro rfl
    have : ({i, j, i} : Finset (Fin n)).card ≤ 2 := by
      have : ({i, j, i} : Finset (Fin n)) = {i, j} := by ext x; simp [or_comm]
      rw [this]; exact Finset.card_le_two
    omega
  have hjk : j ≠ k := by
    rintro rfl
    have : ({i, j, j} : Finset (Fin n)).card ≤ 2 := by
      have : ({i, j, j} : Finset (Fin n)) = {i, j} := by ext x; simp
      rw [this]; exact Finset.card_le_two
    omega
  have ha : a ∈ ({i, j, k} : Finset (Fin n)) := by rw [hset]; simp
  have hb : b ∈ ({i, j, k} : Finset (Fin n)) := by rw [hset]; simp
  have hc : c ∈ ({i, j, k} : Finset (Fin n)) := by rw [hset]; simp
  have hcard2 : ({a, b, c} : Finset (Fin n)).card = 3 := hset ▸ hcard
  have hab : a ≠ b := by
    rintro rfl
    have : ({a, a, c} : Finset (Fin n)).card ≤ 2 := by
      have : ({a, a, c} : Finset (Fin n)) = {a, c} := by ext x; simp
      rw [this]; exact Finset.card_le_two
    omega
  have hac : a ≠ c := by
    rintro rfl
    have : ({a, b, a} : Finset (Fin n)).card ≤ 2 := by
      have : ({a, b, a} : Finset (Fin n)) = {a, b} := by ext x; simp [or_comm]
      rw [this]; exact Finset.card_le_two
    omega
  have hbc : b ≠ c := by
    rintro rfl
    have : ({a, b, b} : Finset (Fin n)).card ≤ 2 := by
      have : ({a, b, b} : Finset (Fin n)) = {a, b} := by ext x; simp
      rw [this]; exact Finset.card_le_two
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
  all_goals try exact absurd rfl hab
  all_goals try exact absurd rfl hac
  all_goals try exact absurd rfl hbc
  · rfl
  · exact hS.swap23 _ _ _
  · exact hS.swap12 _ _ _
  · rw [hS.swap12, hS.swap23]
  · rw [hS.swap23, hS.swap12]
  · exact hS.swap13 _ _ _

private lemma finsupp_sum_apply {ι α : Type*} {M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

/-- Canonical `𝔽₂`-linear isomorphism between alternating 3-tensors and the third exterior power
`⋀³(𝔽₂ⁿ)` (`main.tex` App. A). -/
noncomputable def altTensorSubmoduleEquivExterior (n : ℕ) :
    altTensorSubmodule n ≃ₗ[ZMod 2] ⋀[ZMod 2]^3 (Fin n → ZMod 2) :=
  LinearEquiv.ofLinearMap (altToExteriorLin n) (exteriorToAltLin n)
    (by
      apply (exteriorBasis n).ext
      intro s
      simp only [LinearMap.comp_apply, LinearMap.id_apply, altToExteriorLin, exteriorToAltLin,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single s]
      · simp only [exteriorToAltTensor]
        have htri := powersetCard_three_eq_triple s
        have hcard : ({Set.powersetCard.ofFinEmbEquiv.symm s 0,
            Set.powersetCard.ofFinEmbEquiv.symm s 1,
            Set.powersetCard.ofFinEmbEquiv.symm s 2} : Finset (Fin n)).card = 3 := by
          rw [htri]; exact s.2
        split_ifs with h
        · have hsub : (⟨{Set.powersetCard.ofFinEmbEquiv.symm s 0,
              Set.powersetCard.ofFinEmbEquiv.symm s 1,
              Set.powersetCard.ofFinEmbEquiv.symm s 2}, by simp [Set.powersetCard]⟩ :
              Set.powersetCard (Fin n) 3) = s := Subtype.ext htri
          rw [hsub, Basis.repr_self, Finsupp.single_eq_same, one_smul]
        · exact absurd hcard h
      · intro t _ hts
        simp only [exteriorToAltTensor]
        have htri := powersetCard_three_eq_triple t
        have hcard : ({Set.powersetCard.ofFinEmbEquiv.symm t 0,
            Set.powersetCard.ofFinEmbEquiv.symm t 1,
            Set.powersetCard.ofFinEmbEquiv.symm t 2} : Finset (Fin n)).card = 3 := by
          rw [htri]; exact t.2
        split_ifs with h
        · have hsub : (⟨{Set.powersetCard.ofFinEmbEquiv.symm t 0,
              Set.powersetCard.ofFinEmbEquiv.symm t 1,
              Set.powersetCard.ofFinEmbEquiv.symm t 2}, by simp [Set.powersetCard]⟩ :
              Set.powersetCard (Fin n) 3) = t := Subtype.ext htri
          rw [hsub, Basis.repr_self, Finsupp.single_eq_of_ne hts, zero_smul]
        · exact absurd hcard h
      · intro hm; exact absurd (Finset.mem_univ s) hm)
    (by
      apply LinearMap.ext
      intro S
      apply Subtype.ext
      funext i j k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, exteriorToAltLin, altToExteriorLin,
        LinearMap.coe_mk, AddHom.coe_mk, exteriorToAltTensor]
      split_ifs with hcard
      · set s : Set.powersetCard (Fin n) 3 := ⟨{i, j, k}, by simp [Set.powersetCard, hcard]⟩
        change ((exteriorBasis n).repr.toLinearMap
          (∑ x : Set.powersetCard (Fin n) 3, _)) s = _
        rw [map_sum, finsupp_sum_apply]
        rw [Finset.sum_eq_single s]
        · change ((exteriorBasis n).repr (S.1 _ _ _ • exteriorBasis n s)) s = _
          rw [LinearEquiv.map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_same, mul_one]
          exact (altTensor_eq_of_triple_set_eq S.2 hcard (powersetCard_three_eq_triple s).symm).symm
        · intro t _ hts
          change ((exteriorBasis n).repr (S.1 _ _ _ • exteriorBasis n t)) s = 0
          rw [LinearEquiv.map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne hts.symm, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ s) hm
      · by_cases hij : i = j
        · subst hij; exact (S.2.diag12 i k).symm
        · by_cases hik : i = k
          · subst hik; exact (S.2.diag13 i j).symm
          · by_cases hjk : j = k
            · subst hjk; exact (S.2.diag23 i j).symm
            · exfalso
              apply hcard
              rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
                Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton])

/-- Under `altTensorSubmoduleEquivExterior`, `u ∧ v ∧ w` corresponds directly to the
decomposable trivector `ιMulti 𝔽₂ 3 ![u, v, w]` in `⋀³(𝔽₂ⁿ)` (`main.tex` App. A). -/
theorem altTensorSubmoduleEquivExterior_tripleWedge {n : ℕ} (u v w : Fin n → ZMod 2) :
    altTensorSubmoduleEquivExterior n
        ⟨tripleWedge u v w, (mem_altTensorSubmodule_iff _).mpr (tripleWedge_isAltTensor u v w)⟩ =
      exteriorPower.ιMulti (ZMod 2) 3 ![u, v, w] := by
  apply (exteriorBasis n).repr.injective
  ext s
  have hcoe : altTensorSubmoduleEquivExterior n
      ⟨tripleWedge u v w, (mem_altTensorSubmodule_iff _).mpr (tripleWedge_isAltTensor u v w)⟩ =
      altToExteriorLin n
        ⟨tripleWedge u v w, (mem_altTensorSubmodule_iff _).mpr (tripleWedge_isAltTensor u v w)⟩ :=
    congrFun (LinearEquiv.coe_ofLinearMap (altToExteriorLin n) (exteriorToAltLin n) _ _) _
  rw [hcoe]
  simp only [altToExteriorLin, LinearMap.coe_mk, AddHom.coe_mk]
  change ((exteriorBasis n).repr.toLinearMap (∑ x : Set.powersetCard (Fin n) 3, _)) s = _
  rw [map_sum, finsupp_sum_apply]
  rw [Finset.sum_eq_single s]
  · change ((exteriorBasis n).repr (tripleWedge u v w _ _ _ • exteriorBasis n s)) s = _
    rw [LinearEquiv.map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, mul_one]
    change tripleWedge u v w (Set.powersetCard.ofFinEmbEquiv.symm s 0)
        (Set.powersetCard.ofFinEmbEquiv.symm s 1) (Set.powersetCard.ofFinEmbEquiv.symm s 2) =
      ((Pi.basisFun (ZMod 2) (Fin n)).exteriorPower 3).repr
        (exteriorPower.ιMulti (ZMod 2) 3 ![u, v, w]) s
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, tripleWedge_eq_det]
    congr 1
    ext a b
    fin_cases b <;> simp [Pi.basisFun_repr]
  · intro t _ hts
    change ((exteriorBasis n).repr (tripleWedge u v w _ _ _ • exteriorBasis n t)) s = 0
    rw [LinearEquiv.map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne hts.symm, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ s) hm

/-! ### `GL(3, 2)` Action and Linear-Dependence Vanishing (`main.tex` §3, App. A) -/

/-- Action of a `3 × 3` matrix `M` over `𝔽₂` on a rank-1 triple `(u, v, w)`. -/
def gl3Action {n : ℕ} (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (u v w : Fin n → ZMod 2) : CPTerm n where
  u i := ∑ b : Fin 3, M 0 b * ![u, v, w] b i
  v i := ∑ b : Fin 3, M 1 b * ![u, v, w] b i
  w i := ∑ b : Fin 3, M 2 b * ![u, v, w] b i

theorem gl3Action_u {n : ℕ} (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (u v w : Fin n → ZMod 2) :
    (gl3Action M u v w).u = M 0 0 • u + M 0 1 • v + M 0 2 • w := by
  funext i
  simp [gl3Action, Fin.sum_univ_three, add_assoc]

theorem gl3Action_v {n : ℕ} (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (u v w : Fin n → ZMod 2) :
    (gl3Action M u v w).v = M 1 0 • u + M 1 1 • v + M 1 2 • w := by
  funext i
  simp [gl3Action, Fin.sum_univ_three, add_assoc]

theorem gl3Action_w {n : ℕ} (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (u v w : Fin n → ZMod 2) :
    (gl3Action M u v w).w = M 2 0 • u + M 2 1 • v + M 2 2 • w := by
  funext i
  simp [gl3Action, Fin.sum_univ_three, add_assoc]

/-- Applying `M ∈ Mat_{3×3}(𝔽₂)` to `(u, v, w)` scales `u ∧ v ∧ w` by `det M`. -/
theorem tripleWedge_gl3Action {n : ℕ} (M : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (u v w : Fin n → ZMod 2) :
    (gl3Action M u v w).toTripleWedge = M.det • tripleWedge u v w := by
  funext i j k
  rw [CPTerm.toTripleWedge_eq, tripleWedge_eq_det, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, tripleWedge_eq_det, ← Matrix.det_mul]
  congr 1
  ext a b
  rw [Matrix.of_apply, Matrix.mul_apply]
  fin_cases a <;> simp [gl3Action]

private lemma zmod2_det_eq_one_of_isUnit {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (h : IsUnit M.det) : M.det = 1 := by
  generalize hd : M.det = d at h ⊢
  fin_cases d
  · exact absurd rfl h.ne_zero
  · rfl

/-- `GL(3, 2)` invariance of a rank-1 cubic term (`main.tex` §3, App. A):
any invertible linear transformation of `(u, v, w)` preserves `u ∧ v ∧ w`. -/
theorem tripleWedge_gl3_invariant {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
    (u v w : Fin n → ZMod 2) :
    (gl3Action M.val u v w).toTripleWedge = tripleWedge u v w := by
  rw [tripleWedge_gl3Action,
    zmod2_det_eq_one_of_isUnit M.val (Matrix.isUnit_det_of_invertible M.val), one_smul]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_vec_eq_of_add_eq_zero {n : ℕ} {x y : Fin n → ZMod 2}
    (h : x + y = 0) : x = y := by
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at hi
  have := congrArg (· + y i) hi
  simpa [add_assoc, zmod2_add_self] using this

private lemma set_range_vec3 {α : Type*} (u v w : α) :
    Set.range ![u, v, w] = {u, v, w} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_succ]
  tauto

/-- A `2`-vector wedge `u ∧ v` vanishes if and only if `u, v` are linearly dependent over `𝔽₂`. -/
theorem wedge2_eq_zero_iff_not_linearIndependent {n : ℕ} (u v : Fin n → ZMod 2) :
    wedge2 u v = 0 ↔ ¬ LinearIndependent (ZMod 2) ![u, v] := by
  constructor
  · intro h0 hli
    have hext := exteriorPower.ιMulti_family_linearIndependent_field (n := 2) hli
    let s₀ : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, by simp⟩
    have hne : exteriorPower.ιMulti_family (ZMod 2) 2 ![u, v] s₀ ≠ 0 := hext.ne_zero s₀
    have hmap_ne : exteriorPower.ιMulti (ZMod 2) 2 ![u, v] ≠ 0 := by
      have heq : exteriorPower.ιMulti_family (ZMod 2) 2 ![u, v] s₀ =
          exteriorPower.ιMulti (ZMod 2) 2 ![u, v] := by
        rw [exteriorPower.ιMulti_family]
        congr 1
        funext a
        have hmono : Set.powersetCard.ofFinEmbEquiv.symm s₀ a = a := by
          have hlt := (Set.powersetCard.ofFinEmbEquiv.symm s₀).strictMono
          have h01 := hlt (by decide : (0 : Fin 2) < 1)
          fin_cases a
          · change Set.powersetCard.ofFinEmbEquiv.symm s₀ 0 = 0; omega
          · change Set.powersetCard.ofFinEmbEquiv.symm s₀ 1 = 1; omega
        rw [Function.comp_apply, hmono]
      rwa [← heq]
    apply hmap_ne
    apply ((Pi.basisFun (ZMod 2) (Fin n)).exteriorPower 2).repr.injective
    ext s
    rw [LinearEquiv.map_zero, Finsupp.zero_apply, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti]
    have hdet := wedge2_eq_det u v (Set.powersetCard.ofFinEmbEquiv.symm s 0)
      (Set.powersetCard.ofFinEmbEquiv.symm s 1)
    have hmat : (Matrix.of fun a b : Fin 2 ↦
        (Pi.basisFun (ZMod 2) (Fin n)).coord (Set.powersetCard.ofFinEmbEquiv.symm s b)
          (![u, v] a)) =
        Matrix.of fun a b : Fin 2 ↦
          ![u, v] a (![Set.powersetCard.ofFinEmbEquiv.symm s 0,
            Set.powersetCard.ofFinEmbEquiv.symm s 1] b) := by
      ext a b
      fin_cases b <;> simp [Pi.basisFun_repr]
    rw [hmat, ← hdet, h0, Matrix.zero_apply]
  · intro hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    rcases hdep with ⟨c, hsum, i₀, hi₀⟩
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
    · fin_cases i₀ <;> simp [hc0, hc1] at hi₀
    · simp only [hc0, hc1, zero_smul, one_smul, zero_add] at hsum
      subst hsum; ext i j; simp [wedge2_apply]
    · simp only [hc0, hc1, zero_smul, one_smul, add_zero] at hsum
      subst hsum; ext i j; simp [wedge2_apply]
    · simp only [hc0, hc1, one_smul] at hsum
      rw [zmod2_vec_eq_of_add_eq_zero hsum]
      exact wedge2_self v

/-- A triple wedge `u ∧ v ∧ w` vanishes if and only if `u, v, w` are linearly dependent over `𝔽₂`
(`main.tex` §3, App. A). -/
theorem tripleWedge_eq_zero_iff_not_linearIndependent {n : ℕ} (u v w : Fin n → ZMod 2) :
    tripleWedge u v w = 0 ↔ ¬ LinearIndependent (ZMod 2) ![u, v, w] := by
  constructor
  · intro h0 hli
    have hext := exteriorPower.ιMulti_family_linearIndependent_field (n := 3) hli
    let s₀ : Set.powersetCard (Fin 3) 3 := ⟨Finset.univ, by simp⟩
    have hne : exteriorPower.ιMulti_family (ZMod 2) 3 ![u, v, w] s₀ ≠ 0 := hext.ne_zero s₀
    have hmap_ne : exteriorPower.ιMulti (ZMod 2) 3 ![u, v, w] ≠ 0 := by
      have heq : exteriorPower.ιMulti_family (ZMod 2) 3 ![u, v, w] s₀ =
          exteriorPower.ιMulti (ZMod 2) 3 ![u, v, w] := by
        rw [exteriorPower.ιMulti_family]
        congr 1
        funext a
        have hmono : Set.powersetCard.ofFinEmbEquiv.symm s₀ a = a := by
          have hlt := (Set.powersetCard.ofFinEmbEquiv.symm s₀).strictMono
          have h01 := hlt (by decide : (0 : Fin 3) < 1)
          have h12 := hlt (by decide : (1 : Fin 3) < 2)
          fin_cases a
          · change Set.powersetCard.ofFinEmbEquiv.symm s₀ 0 = 0; omega
          · change Set.powersetCard.ofFinEmbEquiv.symm s₀ 1 = 1; omega
          · change Set.powersetCard.ofFinEmbEquiv.symm s₀ 2 = 2; omega
        rw [Function.comp_apply, hmono]
      rwa [← heq]
    have heq0 : exteriorPower.ιMulti (ZMod 2) 3 ![u, v, w] = 0 := by
      rw [← altTensorSubmoduleEquivExterior_tripleWedge u v w]
      have hsub : (⟨tripleWedge u v w,
          (mem_altTensorSubmodule_iff _).mpr (tripleWedge_isAltTensor u v w)⟩ :
          altTensorSubmodule n) = 0 := Subtype.ext h0
      rw [hsub, LinearEquiv.map_zero]
    exact hmap_ne heq0
  · intro hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    rcases hdep with ⟨c, hsum, i₀, hi₀⟩
    rw [Fin.sum_univ_three] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hsum
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1 <;>
      rcases zmod2_eq_zero_or_one (c 2) with hc2 | hc2
    · fin_cases i₀ <;> simp [hc0, hc1, hc2] at hi₀
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add] at hsum
      subst hsum; rw [tripleWedge_swap13, tripleWedge_zero_left]
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add, add_zero] at hsum
      subst hsum; rw [tripleWedge_swap12, tripleWedge_zero_left]
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, zero_add] at hsum
      rw [zmod2_vec_eq_of_add_eq_zero hsum]; exact tripleWedge_self_right u w
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hsum
      subst hsum; exact tripleWedge_zero_left v w
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hsum
      rw [zmod2_vec_eq_of_add_eq_zero hsum]; exact tripleWedge_self_outer w v
    · simp only [hc0, hc1, hc2, zero_smul, one_smul, add_zero] at hsum
      rw [zmod2_vec_eq_of_add_eq_zero hsum]; exact tripleWedge_self_left v w
    · simp only [hc0, hc1, hc2, one_smul] at hsum
      have hu : u = v + w := zmod2_vec_eq_of_add_eq_zero (by simpa [add_assoc] using hsum)
      rw [hu, tripleWedge_add_left, tripleWedge_self_left, tripleWedge_self_outer, add_zero]

/-! ### Subspace Uniqueness and Fano Seven-Set Structure (`main.tex` §§3, 5, 6, App. A) -/

/-- Contraction of a 3-tensor `S` along the first index with a covector `c ∈ 𝔽₂ⁿ`. -/
def contract1 {n : ℕ} (c : Fin n → ZMod 2) (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun j k ↦ ∑ i : Fin n, c i * S i j k

theorem contract1_apply {n : ℕ} (c : Fin n → ZMod 2)
    (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) (j k : Fin n) :
    contract1 c S j k = ∑ i : Fin n, c i * S i j k := by rfl

theorem contract1_zero {n : ℕ} (c : Fin n → ZMod 2) :
    contract1 c (0 : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) = 0 := by
  ext j k; simp [contract1_apply]

theorem contract1_add {n : ℕ} (c : Fin n → ZMod 2)
    (S₁ S₂ : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    contract1 c (S₁ + S₂) = contract1 c S₁ + contract1 c S₂ := by
  ext j k
  simp only [contract1_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem contract1_add_left {n : ℕ} (c₁ c₂ : Fin n → ZMod 2)
    (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    contract1 (c₁ + c₂) S = contract1 c₁ S + contract1 c₂ S := by
  ext j k
  simp only [contract1_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem contract1_sum {n : ℕ} {ι : Type*} (s : Finset ι) (c : Fin n → ZMod 2)
    (f : ι → Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    contract1 c (∑ x ∈ s, f x) = ∑ x ∈ s, contract1 c (f x) := by
  ext j k
  simp only [contract1_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem contract1_tripleWedge {n : ℕ} (c u v w : Fin n → ZMod 2) :
    contract1 c (tripleWedge u v w) =
      (c ⬝ᵥ u) • wedge2 v w + (c ⬝ᵥ v) • wedge2 w u + (c ⬝ᵥ w) • wedge2 u v := by
  ext j k
  simp only [contract1, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    wedge2_apply, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tripleWedge_apply]
  ring

private lemma linearIndependent_sheared {n : ℕ} {u v w : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w]) (a b : ZMod 2) :
    LinearIndependent (ZMod 2) ![v + a • u, w + b • u] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  have hsum : (g 0 * a + g 1 * b) • u + g 0 • v + g 1 • w = 0 := by
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul] at hg
    funext i
    have hi := congrFun hg i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have h3 := h ![g 0 * a + g 1 * b, g 0, g 1] (by
    rw [Fin.sum_univ_three]
    simpa using hsum)
  intro idx
  fin_cases idx
  · exact h3 1
  · exact h3 2

/-- Two linearly independent triples represent the same alternating 3-tensor if and only if
they span the same 3-dimensional subspace of `𝔽₂ⁿ` (`main.tex` §5, App. A). -/
theorem tripleWedge_eq_iff_span_eq {n : ℕ} {u v w u' v' w' : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w])
    (h' : LinearIndependent (ZMod 2) ![u', v', w']) :
    tripleWedge u v w = tripleWedge u' v' w' ↔
      Submodule.span (ZMod 2) {u, v, w} = Submodule.span (ZMod 2) {u', v', w'} := by
  constructor
  · intro heq
    have hsub : ∀ {x y z a b c : Fin n → ZMod 2},
        LinearIndependent (ZMod 2) ![x, y, z] →
        LinearIndependent (ZMod 2) ![a, b, c] →
        tripleWedge x y z = tripleWedge a b c →
        a ∈ Submodule.span (ZMod 2) {x, y, z} := by
      intro x y z a b c _ habc htw
      by_contra ha
      obtain ⟨φ, hφa, hφW⟩ := Submodule.exists_le_ker_of_notMem ha
      let cv : Fin n → ZMod 2 := fun i ↦ φ (Pi.single i 1)
      have hcv : ∀ p : Fin n → ZMod 2, cv ⬝ᵥ p = φ p := by
        intro p
        have hp : p = ∑ i : Fin n, p i • Pi.single i (1 : ZMod 2) := by
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hp]
        rw [map_sum]
        simp only [dotProduct, map_smul, smul_eq_mul, cv]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hφx : cv ⬝ᵥ x = 0 := by
        rw [hcv]; exact hφW (Submodule.subset_span (by simp))
      have hφy : cv ⬝ᵥ y = 0 := by
        rw [hcv]; exact hφW (Submodule.subset_span (by simp))
      have hφz : cv ⬝ᵥ z = 0 := by
        rw [hcv]; exact hφW (Submodule.subset_span (by simp))
      have hφa1 : cv ⬝ᵥ a = 1 := by
        rw [hcv]
        rcases zmod2_eq_zero_or_one (φ a) with h0 | h1
        · exact absurd h0 hφa
        · exact h1
      have hcon0 : contract1 cv (tripleWedge x y z) = 0 := by
        rw [contract1_tripleWedge, hφx, hφy, hφz]
        simp
      let b' : Fin n → ZMod 2 := b + (cv ⬝ᵥ b) • a
      let c' : Fin n → ZMod 2 := c + (cv ⬝ᵥ c) • a
      have htw' : tripleWedge a b' c' = tripleWedge a b c := by
        have h1 : tripleWedge a b' c = tripleWedge a b c := by
          simp only [b', tripleWedge_add_mid]
          have hkill : tripleWedge a ((cv ⬝ᵥ b) • a) c = 0 := by
            rcases zmod2_eq_zero_or_one (cv ⬝ᵥ b) with hd | hd <;> rw [hd]
            · rw [zero_smul, tripleWedge_swap12, tripleWedge_zero_left]
            · rw [one_smul, tripleWedge_self_left]
          rw [hkill, add_zero]
        have h2 : tripleWedge a b' c' = tripleWedge a b' c := by
          simp only [c', tripleWedge_add_right]
          have hkill : tripleWedge a b' ((cv ⬝ᵥ c) • a) = 0 := by
            rcases zmod2_eq_zero_or_one (cv ⬝ᵥ c) with hd | hd <;> rw [hd]
            · rw [zero_smul, tripleWedge_swap13, tripleWedge_zero_left]
            · rw [one_smul, tripleWedge_self_outer]
          rw [hkill, add_zero]
        rw [h2, h1]
      have hφb' : cv ⬝ᵥ b' = 0 := by
        simp only [b', dotProduct_add, dotProduct_smul, smul_eq_mul, hφa1, mul_one, zmod2_add_self]
      have hφc' : cv ⬝ᵥ c' = 0 := by
        simp only [c', dotProduct_add, dotProduct_smul, smul_eq_mul, hφa1, mul_one, zmod2_add_self]
      have hcon1 : contract1 cv (tripleWedge a b' c') = wedge2 b' c' := by
        rw [contract1_tripleWedge, hφa1, hφb', hφc']
        simp
      have hw0 : wedge2 b' c' = 0 := by
        rw [← hcon1, htw', ← htw, hcon0]
      exact (wedge2_eq_zero_iff_not_linearIndependent b' c').mp hw0
        (linearIndependent_sheared habc (cv ⬝ᵥ b) (cv ⬝ᵥ c))
    have hli_swap12 : ∀ {a b c : Fin n → ZMod 2},
        LinearIndependent (ZMod 2) ![a, b, c] → LinearIndependent (ZMod 2) ![b, a, c] := by
      intro a b c hli
      have hsw := hli.comp (Equiv.swap (0 : Fin 3) 1) (Equiv.swap _ _).injective
      have hfun : (![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1) = ![b, a, c] := by
        funext i; fin_cases i <;> rfl
      rwa [hfun] at hsw
    have hli_swap13 : ∀ {a b c : Fin n → ZMod 2},
        LinearIndependent (ZMod 2) ![a, b, c] → LinearIndependent (ZMod 2) ![c, b, a] := by
      intro a b c hli
      have hsw := hli.comp (Equiv.swap (0 : Fin 3) 2) (Equiv.swap _ _).injective
      have hfun : (![a, b, c] ∘ Equiv.swap (0 : Fin 3) 2) = ![c, b, a] := by
        funext i; fin_cases i <;> rfl
      rwa [hfun] at hsw
    have hle1 : Submodule.span (ZMod 2) {u', v', w'} ≤ Submodule.span (ZMod 2) {u, v, w} := by
      rw [Submodule.span_le]
      rintro x (hx | hx | hx)
      · rw [hx]; exact hsub h h' heq
      · rw [hx]; exact hsub h (hli_swap12 h') (by rw [heq, tripleWedge_swap12])
      · rw [hx]; exact hsub h (hli_swap13 h') (by rw [heq, tripleWedge_swap13])
    have hle2 : Submodule.span (ZMod 2) {u, v, w} ≤ Submodule.span (ZMod 2) {u', v', w'} := by
      rw [Submodule.span_le]
      rintro x (hx | hx | hx)
      · rw [hx]; exact hsub h' h heq.symm
      · rw [hx]; exact hsub h' (hli_swap12 h) (by rw [← heq, tripleWedge_swap12])
      · rw [hx]; exact hsub h' (hli_swap13 h) (by rw [← heq, tripleWedge_swap13])
    exact le_antisymm hle2 hle1
  · intro hspan
    have hrange : Set.range ![u, v, w] = {u, v, w} := set_range_vec3 u v w
    have hrange' : Set.range ![u', v', w'] = {u', v', w'} := set_range_vec3 u' v' w'
    let W := Submodule.span (ZMod 2) {u, v, w}
    let b : Basis (Fin 3) (ZMod 2) W :=
      Basis.span h |>.map (LinearEquiv.ofEq _ _ (by rw [hrange]))
    let b' : Basis (Fin 3) (ZMod 2) W :=
      Basis.span h' |>.map (LinearEquiv.ofEq _ _ (by rw [hrange', ← hspan]))
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun a c ↦ b.repr (b' a) c
    have hM_act : gl3Action M u v w = ⟨u', v', w'⟩ := by
      have hcoord : ∀ a : Fin 3,
          (b' a : Fin n → ZMod 2) = ∑ c : Fin 3, M a c • ![u, v, w] c := by
        intro a
        have hb'a := (b.sum_repr (b' a)).symm
        have hcoe := congrArg (fun z : W ↦ (z : Fin n → ZMod 2)) hb'a
        simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
        rw [hcoe]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [M, b, Basis.span_apply]
      have h0 : (b' 0 : Fin n → ZMod 2) = u' := by simp [b', Basis.span_apply]
      have h1 : (b' 1 : Fin n → ZMod 2) = v' := by simp [b', Basis.span_apply]
      have h2 : (b' 2 : Fin n → ZMod 2) = w' := by simp [b', Basis.span_apply]
      ext i
      · have := congrFun (h0.symm.trans (hcoord 0)) i
        simpa [gl3Action, Finset.sum_apply] using this.symm
      · have := congrFun (h1.symm.trans (hcoord 1)) i
        simpa [gl3Action, Finset.sum_apply] using this.symm
      · have := congrFun (h2.symm.trans (hcoord 2)) i
        simpa [gl3Action, Finset.sum_apply] using this.symm
    have hM_inv : IsUnit M.det := by
      have hM_eq : M = (b.toMatrix b')ᵀ := by
        ext a c; simp [M, Basis.toMatrix_apply]
      rw [hM_eq, Matrix.det_transpose]
      have hmul : (b.toMatrix b' * b'.toMatrix b).det = 1 := by
        rw [Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
      rw [Matrix.det_mul] at hmul
      exact isUnit_iff_exists_inv.mpr ⟨(b'.toMatrix b).det, hmul⟩
    have hdet1 : M.det = 1 := zmod2_det_eq_one_of_isUnit M hM_inv
    have hact := tripleWedge_gl3Action M u v w
    rw [hM_act, CPTerm.toTripleWedge_eq, hdet1, one_smul] at hact
    exact hact.symm

/-- For linearly independent `(u, v, w)`, `z ∈ sevenSet u v w` iff `z` is a nonzero element of
`span {u, v, w}` (`main.tex` Eq. `seven-set`). -/
theorem mem_sevenSet_iff_mem_span_ne_zero {n : ℕ} {u v w : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w]) (z : Fin n → ZMod 2) :
    z ∈ sevenSet u v w ↔ z ∈ Submodule.span (ZMod 2) {u, v, w} ∧ z ≠ 0 := by
  rw [← set_range_vec3 u v w, Submodule.mem_span_range_iff_exists_fun]
  rw [sevenSet_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨⟨![1, 0, 0], by rw [Fin.sum_univ_three]; simp⟩, h.ne_zero 0⟩
    · refine ⟨⟨![0, 1, 0], by rw [Fin.sum_univ_three]; simp⟩, h.ne_zero 1⟩
    · refine ⟨⟨![0, 0, 1], by rw [Fin.sum_univ_three]; simp⟩, h.ne_zero 2⟩
    · refine ⟨⟨![1, 1, 0], by rw [Fin.sum_univ_three]; simp⟩, ?_⟩
      intro h0
      have hc := (Fintype.linearIndependent_iff.mp h ![1, 1, 0]
        (by rw [Fin.sum_univ_three]; simpa using h0)) 0
      exact one_ne_zero hc
    · refine ⟨⟨![1, 0, 1], by rw [Fin.sum_univ_three]; simp⟩, ?_⟩
      intro h0
      have hc := (Fintype.linearIndependent_iff.mp h ![1, 0, 1]
        (by rw [Fin.sum_univ_three]; simpa using h0)) 0
      exact one_ne_zero hc
    · refine ⟨⟨![0, 1, 1], by rw [Fin.sum_univ_three]; simp⟩, ?_⟩
      intro h0
      have hc := (Fintype.linearIndependent_iff.mp h ![0, 1, 1]
        (by rw [Fin.sum_univ_three]; simpa using h0)) 1
      exact one_ne_zero hc
    · refine ⟨⟨![1, 1, 1], by rw [Fin.sum_univ_three]; simp [add_assoc]⟩, ?_⟩
      intro h0
      have hc := (Fintype.linearIndependent_iff.mp h ![1, 1, 1]
        (by rw [Fin.sum_univ_three]; simpa [add_assoc] using h0)) 0
      exact one_ne_zero hc
  · rintro ⟨⟨c, rfl⟩, hne⟩
    rw [Fin.sum_univ_three] at hne ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hne ⊢
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1 <;>
      rcases zmod2_eq_zero_or_one (c 2) with hc2 | hc2
    · simp [hc0, hc1, hc2] at hne
    · simp [hc0, hc1, hc2]
    · simp [hc0, hc1, hc2]
    · simp [hc0, hc1, hc2]
    · simp [hc0, hc1, hc2]
    · simp [hc0, hc1, hc2]
    · simp [hc0, hc1, hc2]
    · simp [hc0, hc1, hc2, add_assoc]

/-- The seven-set of a linearly independent triple has cardinality 7 (`main.tex` §5). -/
theorem card_sevenSet_of_linearIndependent {n : ℕ} {u v w : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w]) :
    (sevenSet u v w).card = 7 := by
  let f : (Fin 3 → ZMod 2) → (Fin n → ZMod 2) := fun c ↦ ∑ a : Fin 3, c a • ![u, v, w] a
  have hfinj : Function.Injective f := by
    intro c₁ c₂ heq
    have h0 : ∑ a : Fin 3, (c₁ a - c₂ a) • ![u, v, w] a = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    funext a
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h _ h0 a)
  have himg : sevenSet u v w = (Finset.univ.erase (0 : Fin 3 → ZMod 2)).image f := by
    ext z
    rw [mem_sevenSet_iff_mem_span_ne_zero h, Finset.mem_image, ← set_range_vec3 u v w,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨⟨c, rfl⟩, hne⟩
      refine ⟨c, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ c⟩, rfl⟩
      rintro rfl
      exact hne (by simp)
    · rintro ⟨c, hc, rfl⟩
      refine ⟨⟨c, rfl⟩, ?_⟩
      intro hf0
      exact (Finset.mem_erase.mp hc).1 (hfinj (hf0.trans (by simp [f])))
  rw [himg, Finset.card_image_of_injective _ hfinj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  decide

/-- Two linearly independent triples represent the same alternating tensor if and only if they
have the same seven-set (`main.tex` §5, App. A). -/
theorem tripleWedge_eq_iff_sevenSet_eq {n : ℕ} {u v w u' v' w' : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w])
    (h' : LinearIndependent (ZMod 2) ![u', v', w']) :
    tripleWedge u v w = tripleWedge u' v' w' ↔ sevenSet u v w = sevenSet u' v' w' := by
  rw [tripleWedge_eq_iff_span_eq h h']
  constructor
  · intro hspan
    ext z
    rw [mem_sevenSet_iff_mem_span_ne_zero h, mem_sevenSet_iff_mem_span_ne_zero h', hspan]
  · intro hsev
    ext z
    by_cases hz : z = 0
    · subst hz; simp
    · have h1 := (mem_sevenSet_iff_mem_span_ne_zero h z).symm
      have h2 := (mem_sevenSet_iff_mem_span_ne_zero h' z).symm
      have : z ∈ sevenSet u v w ↔ z ∈ sevenSet u' v' w' := by rw [hsev]
      tauto

/-- Any vector `z` in the seven-set of a linearly independent triple `(u, v, w)` can be chosen
as the third factor of an equivalent linearly independent representative `(u', v', z)`
(`main.tex` §5). -/
theorem exists_rep_with_third_of_mem_sevenSet {n : ℕ} {u v w z : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w]) (hz : z ∈ sevenSet u v w) :
    ∃ u' v' : Fin n → ZMod 2,
      LinearIndependent (ZMod 2) ![u', v', z] ∧ tripleWedge u' v' z = tripleWedge u v w := by
  have hmk : ∀ (u' v' : Fin n → ZMod 2),
      tripleWedge u' v' z = tripleWedge u v w →
      LinearIndependent (ZMod 2) ![u', v', z] ∧ tripleWedge u' v' z = tripleWedge u v w := by
    intro u' v' heq
    refine ⟨?_, heq⟩
    by_contra hdep
    have h0 := (tripleWedge_eq_zero_iff_not_linearIndependent u' v' z).mpr hdep
    rw [heq] at h0
    exact (tripleWedge_eq_zero_iff_not_linearIndependent u v w).mp h0 h
  rw [sevenSet_eq] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨v, w, hmk v w (by rw [tripleWedge_swap13, tripleWedge_swap23])⟩
  · exact ⟨u, w, hmk u w (tripleWedge_swap23 u w z)⟩
  · exact ⟨u, v, hmk u v rfl⟩
  · refine ⟨u, w, hmk u w ?_⟩
    rw [tripleWedge_add_right, tripleWedge_self_outer, zero_add, tripleWedge_swap23]
  · refine ⟨u, v, hmk u v ?_⟩
    rw [tripleWedge_add_right, tripleWedge_self_outer, zero_add]
  · refine ⟨u, v, hmk u v ?_⟩
    rw [tripleWedge_add_right, tripleWedge_self_right, zero_add]
  · refine ⟨u, v, hmk u v ?_⟩
    rw [tripleWedge_add_right, tripleWedge_add_right, tripleWedge_self_outer,
      tripleWedge_self_right, zero_add, zero_add]

private def vec3ToFin8 (c : Fin 3 → ZMod 2) : Fin 8 :=
  ⟨(c 0).val + 2 * (c 1).val + 4 * (c 2).val, by
    have h0 := ZMod.val_lt (c 0)
    have h1 := ZMod.val_lt (c 1)
    have h2 := ZMod.val_lt (c 2)
    omega⟩

private def fin8ToVec3 (k : Fin 8) : Fin 3 → ZMod 2 :=
  ![(k.val % 2 : ℕ), ((k.val / 2) % 2 : ℕ), ((k.val / 4) % 2 : ℕ)]

private def vec3EquivFin8 : (Fin 3 → ZMod 2) ≃ Fin 8 where
  toFun := vec3ToFin8
  invFun := fin8ToVec3
  left_inv c := by
    have h0 := zmod2_eq_zero_or_one (c 0)
    have h1 := zmod2_eq_zero_or_one (c 1)
    have h2 := zmod2_eq_zero_or_one (c 2)
    have hc : c = ![c 0, c 1, c 2] := by funext i; fin_cases i <;> rfl
    rw [hc]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      (rw [h0, h1, h2]; funext i; fin_cases i <;> decide)
  right_inv k := by
    fin_cases k <;> decide

private lemma vec3ToFin8_add (a b : Fin 3 → ZMod 2) :
    (vec3ToFin8 (a + b)).val = (vec3ToFin8 a).val ^^^ (vec3ToFin8 b).val := by
  rcases zmod2_eq_zero_or_one (a 0) with ha0 | ha0 <;>
    rcases zmod2_eq_zero_or_one (a 1) with ha1 | ha1 <;>
    rcases zmod2_eq_zero_or_one (a 2) with ha2 | ha2 <;>
    rcases zmod2_eq_zero_or_one (b 0) with hb0 | hb0 <;>
    rcases zmod2_eq_zero_or_one (b 1) with hb1 | hb1 <;>
    rcases zmod2_eq_zero_or_one (b 2) with hb2 | hb2 <;>
    (simp only [vec3ToFin8, Pi.add_apply, ha0, ha1, ha2, hb0, hb1, hb2]; decide)

private lemma card_fano_triangles_fin8 :
    (((Finset.univ.erase (0 : Fin 8)).powersetCard 3).filter fun t : Finset (Fin 8) ↦
      ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t,
        x ≠ y → y ≠ z → x ≠ z → (x.val ^^^ y.val ^^^ z.val) ≠ 0).card = 28 := by
  decide

/-- Every independent seven-set contains exactly 28 valid unordered triangles (3-element subsets
spanning the 3D subspace), matching the 28 triangles of the Fano plane (`main.tex` §5). -/
theorem card_fano_triangles {n : ℕ} {u v w : Fin n → ZMod 2}
    (h : LinearIndependent (ZMod 2) ![u, v, w]) :
    Nat.card { t : Finset (Fin n → ZMod 2) //
      t ⊆ sevenSet u v w ∧ t.card = 3 ∧
      Submodule.span (ZMod 2) (t : Set (Fin n → ZMod 2)) =
        Submodule.span (ZMod 2) {u, v, w} } = 28 := by
  classical
  let f : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun c := ∑ a : Fin 3, c a • ![u, v, w] a
      map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' r c := by simp [mul_smul, Finset.smul_sum] }
  have hfinj : Function.Injective f := by
    intro c₁ c₂ heq
    have h0 : ∑ a : Fin 3, (c₁ a - c₂ a) • ![u, v, w] a = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    funext a
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h _ h0 a)
  have hrange : LinearMap.range f = Submodule.span (ZMod 2) {u, v, w} := by
    ext z
    rw [LinearMap.mem_range, ← set_range_vec3 u v w, Submodule.mem_span_range_iff_exists_fun]
    rfl
  let S₀ : Finset (Fin 3 → ZMod 2) := Finset.univ.erase 0
  have himg_seven : S₀.image f = sevenSet u v w := by
    ext z
    rw [mem_sevenSet_iff_mem_span_ne_zero h, Finset.mem_image, ← hrange, LinearMap.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, fun hf0 ↦ (Finset.mem_erase.mp hc).1 (hfinj (hf0.trans (map_zero f).symm))⟩
    · rintro ⟨⟨c, rfl⟩, hne⟩
      exact ⟨c, Finset.mem_erase.mpr ⟨fun hc0 ↦ hne (hc0 ▸ map_zero f), Finset.mem_univ c⟩, rfl⟩
  let P₈ : Finset (Finset (Fin 8)) :=
    ((Finset.univ.erase (0 : Fin 8)).powersetCard 3).filter fun t : Finset (Fin 8) ↦
      ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t,
        x ≠ y → y ≠ z → x ≠ z → (x.val ^^^ y.val ^^^ z.val) ≠ 0
  let P₀ : Finset (Finset (Fin 3 → ZMod 2)) :=
    (S₀.powersetCard 3).filter fun t : Finset (Fin 3 → ZMod 2) ↦
      ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0
  have hP0_eq : P₀.card = P₈.card := by
    refine Finset.card_bij (fun t _ ↦ t.image vec3EquivFin8) ?_ ?_ ?_
    · intro t ht
      simp only [P₀, P₈, Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hc0 : c = 0 :=
          vec3EquivFin8.injective (h0.trans (by decide : (0 : Fin 8) = vec3EquivFin8 0))
        exact (Finset.mem_erase.mp (ht.1.1 hc)).1 hc0
      · rw [Finset.card_image_of_injective _ vec3EquivFin8.injective, ht.1.2]
      · intro x hx y hy z hz hxy hyz hxz hxor
        rcases Finset.mem_image.mp hx with ⟨cx, hcx, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨cy, hcy, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨cz, hcz, rfl⟩
        apply ht.2 cx hcx cy hcy cz hcz
          (fun h ↦ hxy (congrArg vec3EquivFin8 h))
          (fun h ↦ hyz (congrArg vec3EquivFin8 h))
          (fun h ↦ hxz (congrArg vec3EquivFin8 h))
        apply vec3EquivFin8.injective
        apply Fin.ext
        change (vec3ToFin8 (cx + cy + cz)).val = (vec3ToFin8 0).val
        rw [vec3ToFin8_add, vec3ToFin8_add]
        simpa [vec3EquivFin8, vec3ToFin8] using hxor
    · intro t₁ _ t₂ _ heq
      ext c
      have := congrArg (vec3EquivFin8 c ∈ ·) heq
      simpa [Finset.mem_image, vec3EquivFin8.injective.eq_iff] using this
    · intro u hu
      refine ⟨u.image vec3EquivFin8.symm, ?_, ?_⟩
      · simp only [P₀, P₈, Finset.mem_filter, Finset.mem_powersetCard] at hu ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro c hc
          rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro h0
          have hk0 : k = 0 :=
            vec3EquivFin8.symm.injective
              (h0.trans (by decide : (0 : Fin 3 → ZMod 2) = vec3EquivFin8.symm 0))
          exact (Finset.mem_erase.mp (hu.1.1 hk)).1 hk0
        · rw [Finset.card_image_of_injective _ vec3EquivFin8.symm.injective, hu.1.2]
        · intro x hx y hy z hz hxy hyz hxz hsum0
          rcases Finset.mem_image.mp hx with ⟨kx, hkx, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨ky, hky, rfl⟩
          rcases Finset.mem_image.mp hz with ⟨kz, hkz, rfl⟩
          apply hu.2 kx hkx ky hky kz hkz
            (fun h ↦ hxy (congrArg vec3EquivFin8.symm h))
            (fun h ↦ hyz (congrArg vec3EquivFin8.symm h))
            (fun h ↦ hxz (congrArg vec3EquivFin8.symm h))
          have hv := congrArg (fun p ↦ (vec3ToFin8 p).val) hsum0
          rw [vec3ToFin8_add, vec3ToFin8_add] at hv
          have hinv : ∀ k : Fin 8, (vec3ToFin8 (vec3EquivFin8.symm k)).val = k.val := fun k ↦
            congrArg Fin.val (vec3EquivFin8.apply_symm_apply k)
          rw [hinv, hinv, hinv] at hv
          simpa [vec3ToFin8] using hv
      · ext k
        simp [Finset.mem_image]
  have hcardP0 : P₀.card = 28 := hP0_eq.trans card_fano_triangles_fin8
  let g : Finset (Fin 3 → ZMod 2) → Finset (Fin n → ZMod 2) := Finset.image f
  have hginj : Function.Injective g := by
    intro t₁ t₂ heq
    ext x
    have hx : f x ∈ g t₁ ↔ f x ∈ g t₂ := by rw [heq]
    simpa [g, Finset.mem_image, hfinj.eq_iff] using hx
  let target : Finset (Finset (Fin n → ZMod 2)) :=
    ((sevenSet u v w).powersetCard 3).filter
      (fun t : Finset (Fin n → ZMod 2) ↦
        Submodule.span (ZMod 2) (t : Set (Fin n → ZMod 2)) =
          Submodule.span (ZMod 2) {u, v, w})
  have hbi : P₀.image g = target := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard, P₀, g, target]
    constructor
    · rintro ⟨s, ⟨⟨hsS, hs3⟩, hsind⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← himg_seven]; exact Finset.image_subset_image hsS
      · rw [Finset.card_image_of_injective _ hfinj, hs3]
      · rcases Finset.card_eq_three.mp hs3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
        have hli_abc : LinearIndependent (ZMod 2) ![a, b, c] := by
          rw [Fintype.linearIndependent_iff]
          intro r hr
          rw [Fin.sum_univ_three] at hr
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hr
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp (hsS (by simp))).1
          have hb0 : b ≠ 0 := (Finset.mem_erase.mp (hsS (by simp))).1
          have hc0 : c ≠ 0 := (Finset.mem_erase.mp (hsS (by simp))).1
          have hsum_ne : a + b + c ≠ 0 :=
            hsind a (by simp) b (by simp) c (by simp) hab hbc hac
          rcases zmod2_eq_zero_or_one (r 0) with h0 | h0 <;>
            rcases zmod2_eq_zero_or_one (r 1) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (r 2) with h2 | h2
          · intro i; fin_cases i <;> assumption
          · simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hr; exact absurd hr hc0
          · simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero] at hr
            exact absurd hr hb0
          · simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hr
            exact absurd (zmod2_vec_eq_of_add_eq_zero hr) hbc
          · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hr; exact absurd hr ha0
          · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hr
            exact absurd (zmod2_vec_eq_of_add_eq_zero hr) hac
          · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hr
            exact absurd (zmod2_vec_eq_of_add_eq_zero hr) hab
          · simp only [h0, h1, h2, one_smul] at hr
            exact absurd (by simpa [add_assoc] using hr) hsum_ne
        have htop : Submodule.span (ZMod 2) ({a, b, c} : Set (Fin 3 → ZMod 2)) = ⊤ := by
          rw [← set_range_vec3 a b c]
          exact hli_abc.span_eq_top_of_card_eq_finrank (by simp)
        rw [Finset.coe_image, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          ← Submodule.map_span, htop, Submodule.map_top, hrange]
    · rintro ⟨⟨htsev, ht3⟩, htspan⟩
      rw [← himg_seven] at htsev
      obtain ⟨s, hsS, rfl⟩ := Finset.subset_image_iff.mp htsev
      have hs3 : s.card = 3 := by
        rwa [Finset.card_image_of_injective _ hfinj] at ht3
      refine ⟨s, ⟨⟨hsS, hs3⟩, ?_⟩, rfl⟩
      intro x hx y hy z hz hxy hyz hxz hsum0
      have hsub_s : s = {x, y, z} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        · rw [hs3, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
      have hspan_le : Submodule.span (ZMod 2) (s : Set (Fin 3 → ZMod 2)) ≤
          Submodule.span (ZMod 2) {x, y} := by
        rw [hsub_s, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, Submodule.span_le]
        rintro q (rfl | rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · have hq_eq : q = x + y := (zmod2_vec_eq_of_add_eq_zero hsum0).symm
          rw [hq_eq]
          exact Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.subset_span (by simp))
      have hdim_le : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ((s.image f : Finset _) : Set (Fin n → ZMod 2))) ≤ 2 := by
        rw [Finset.coe_image, ← Submodule.map_span]
        calc
          Module.finrank (ZMod 2) ((Submodule.span (ZMod 2) (s : Set (Fin 3 → ZMod 2))).map f)
              ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (s : Set (Fin 3 → ZMod 2))) :=
            Submodule.finrank_map_le _ _
          _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({x, y} : Set (Fin 3 → ZMod 2))) :=
            Submodule.finrank_mono hspan_le
          _ ≤ 2 := by
            let g2 : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
              { toFun c := c 0 • x + c 1 • y
                map_add' c₁ c₂ := by simp [add_smul]; abel
                map_smul' r c := by simp [mul_smul, smul_add] }
            have hle_rg : Submodule.span (ZMod 2) ({x, y} : Set (Fin 3 → ZMod 2)) ≤
                LinearMap.range g2 := by
              rw [Submodule.span_le]
              rintro q (rfl | rfl)
              · exact ⟨![1, 0], by simp [g2]⟩
              · exact ⟨![0, 1], by simp [g2]⟩
            calc
              Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({x, y} : Set (Fin 3 → ZMod 2)))
                  ≤ Module.finrank (ZMod 2) (LinearMap.range g2) := Submodule.finrank_mono hle_rg
              _ ≤ Module.finrank (ZMod 2) (Fin 2 → ZMod 2) := LinearMap.finrank_range_le g2
              _ = 2 := by simp
      have hdim3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u, v, w}) = 3 := by
        rw [← set_range_vec3 u v w, finrank_span_eq_card h, Fintype.card_fin]
      rw [htspan, hdim3] at hdim_le
      omega
  have hcard_target : target.card = 28 := by
    rw [← hbi, Finset.card_image_of_injective _ hginj, hcardP0]
  have heq_sub : { t : Finset (Fin n → ZMod 2) //
      t ⊆ sevenSet u v w ∧ t.card = 3 ∧
      Submodule.span (ZMod 2) (t : Set (Fin n → ZMod 2)) =
        Submodule.span (ZMod 2) {u, v, w} } ≃ { t : Finset (Fin n → ZMod 2) // t ∈ target } :=
    Equiv.subtypeEquivRight fun t ↦ by
      simp [target, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]
  rw [Nat.card_congr heq_sub, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_target]

/-- The intersection of two independent seven-sets has cardinality `2^d - 1` where `d ∈ {0,1,2,3}`
is the dimension of the subspace intersection, hence lies in `{0, 1, 3, 7}` (`main.tex` §6). -/
theorem card_inter_sevenSet_cases {n : ℕ} {t₁ t₂ : CPTerm n}
    (h₁ : t₁.IsIndep) (h₂ : t₂.IsIndep) :
    (t₁.toSevenSet ∩ t₂.toSevenSet).card = 0 ∨
    (t₁.toSevenSet ∩ t₂.toSevenSet).card = 1 ∨
    (t₁.toSevenSet ∩ t₂.toSevenSet).card = 3 ∨
    (t₁.toSevenSet ∩ t₂.toSevenSet).card = 7 := by
  classical
  rw [CPTerm.isIndep_iff] at h₁ h₂
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := t₁.subspace ⊓ t₂.subspace
  have hmem : ∀ z, z ∈ t₁.toSevenSet ∩ t₂.toSevenSet ↔ z ∈ W ∧ z ≠ 0 := by
    intro z
    rw [Finset.mem_inter, CPTerm.toSevenSet_eq, CPTerm.toSevenSet_eq,
      mem_sevenSet_iff_mem_span_ne_zero h₁, mem_sevenSet_iff_mem_span_ne_zero h₂]
    simp only [W, Submodule.mem_inf, CPTerm.subspace_eq]
    tauto
  have hcardW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    let bW := Module.finBasis (ZMod 2) W
    rw [Fintype.card_congr bW.equivFun.toEquiv]
    simp [ZMod.card]
  have hcard_inter : (t₁.toSevenSet ∩ t₂.toSevenSet).card + 1 = Fintype.card W := by
    have hbi : (t₁.toSevenSet ∩ t₂.toSevenSet).card =
        (Finset.univ.erase (0 : W)).card := by
      refine Finset.card_bij (fun z hz ↦ ⟨z, (hmem z).mp hz |>.1⟩) ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_erase.mpr
          ⟨fun h0 ↦ ((hmem z).mp hz).2 (congrArg Subtype.val h0), Finset.mem_univ _⟩
      · intro z₁ _ z₂ _ heq
        exact congrArg Subtype.val heq
      · intro w hw
        refine ⟨w.1, (hmem w.1).mpr ⟨w.2, fun h0 ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h0)⟩,
          rfl⟩
    rw [hbi, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨0⟩
    omega
  have hdim_le : Module.finrank (ZMod 2) W ≤ 3 := by
    have hle : W ≤ t₁.subspace := inf_le_left
    have hdim1 : Module.finrank (ZMod 2) t₁.subspace = 3 := by
      rw [CPTerm.subspace_eq, ← set_range_vec3 t₁.u t₁.v t₁.w, finrank_span_eq_card h₁,
        Fintype.card_fin]
    exact (Submodule.finrank_mono hle).trans_eq hdim1
  have hpow : (t₁.toSevenSet ∩ t₂.toSevenSet).card + 1 = 2 ^ Module.finrank (ZMod 2) W := by
    rw [hcard_inter, hcardW]
  interval_cases hd : Module.finrank (ZMod 2) W
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

/-- If two independent rank-1 terms have seven-sets intersecting in 7 elements, they represent
the same trivector and cancel over `𝔽₂`, reducing rank by 2 (`main.tex` §6). -/
theorem add_eq_zero_of_card_inter_sevenSet_eq_seven {n : ℕ} {t₁ t₂ : CPTerm n}
    (h₁ : t₁.IsIndep) (h₂ : t₂.IsIndep)
    (hinter : (t₁.toSevenSet ∩ t₂.toSevenSet).card = 7) :
    t₁.toTripleWedge + t₂.toTripleWedge = 0 := by
  rw [CPTerm.isIndep_iff] at h₁ h₂
  have hc1 : t₁.toSevenSet.card = 7 := by
    rw [CPTerm.toSevenSet_eq]; exact card_sevenSet_of_linearIndependent h₁
  have hc2 : t₂.toSevenSet.card = 7 := by
    rw [CPTerm.toSevenSet_eq]; exact card_sevenSet_of_linearIndependent h₂
  have heq1 : t₁.toSevenSet ∩ t₂.toSevenSet = t₁.toSevenSet :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have heq2 : t₁.toSevenSet ∩ t₂.toSevenSet = t₂.toSevenSet :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hsev : sevenSet t₁.u t₁.v t₁.w = sevenSet t₂.u t₂.v t₂.w := by
    rw [← CPTerm.toSevenSet_eq, ← CPTerm.toSevenSet_eq, ← heq1, heq2]
  have htw : t₁.toTripleWedge = t₂.toTripleWedge := by
    rw [CPTerm.toTripleWedge_eq, CPTerm.toTripleWedge_eq]
    exact (tripleWedge_eq_iff_sevenSet_eq h₁ h₂).mpr hsev
  rw [htw]
  funext i j k
  simp [zmod2_add_self]

/-- If two independent rank-1 terms have seven-sets intersecting in 3 elements (a shared 2D
subspace), their sum collapses to a single rank-1 triple wedge, reducing rank by 1
(`main.tex` §6). -/
theorem exists_tripleWedge_of_card_inter_sevenSet_eq_three {n : ℕ} {t₁ t₂ : CPTerm n}
    (h₁ : t₁.IsIndep) (h₂ : t₂.IsIndep)
    (hinter : (t₁.toSevenSet ∩ t₂.toSevenSet).card = 3) :
    ∃ a b c : Fin n → ZMod 2, t₁.toTripleWedge + t₂.toTripleWedge = tripleWedge a b c := by
  classical
  rw [CPTerm.isIndep_iff] at h₁ h₂
  -- Pick two distinct elements `a, b` in `t₁.toSevenSet ∩ t₂.toSevenSet`.
  have hne : (t₁.toSevenSet ∩ t₂.toSevenSet).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have hne2 : ((t₁.toSevenSet ∩ t₂.toSevenSet).erase a).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, hinter]; omega)
  obtain ⟨b, hb⟩ := hne2
  have hab : b ≠ a := (Finset.mem_erase.mp hb).1
  have hb' : b ∈ t₁.toSevenSet ∩ t₂.toSevenSet := (Finset.mem_erase.mp hb).2
  have ha1 : a ∈ sevenSet t₁.u t₁.v t₁.w := by
    rw [← CPTerm.toSevenSet_eq]; exact (Finset.mem_inter.mp ha).1
  have hb1 : b ∈ sevenSet t₁.u t₁.v t₁.w := by
    rw [← CPTerm.toSevenSet_eq]; exact (Finset.mem_inter.mp hb').1
  have ha2 : a ∈ sevenSet t₂.u t₂.v t₂.w := by
    rw [← CPTerm.toSevenSet_eq]; exact (Finset.mem_inter.mp ha).2
  have hb2 : b ∈ sevenSet t₂.u t₂.v t₂.w := by
    rw [← CPTerm.toSevenSet_eq]; exact (Finset.mem_inter.mp hb').2
  have hli_ab : LinearIndependent (ZMod 2) ![a, b] := by
    have ha0 : a ≠ 0 := ((mem_sevenSet_iff_mem_span_ne_zero h₁ a).mp ha1).2
    have hb0 : b ≠ 0 := ((mem_sevenSet_iff_mem_span_ne_zero h₁ b).mp hb1).2
    rw [Fintype.linearIndependent_iff]
    intro r hr
    rw [Fin.sum_univ_two] at hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr
    rcases zmod2_eq_zero_or_one (r 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (r 1) with h1' | h1'
    · intro i; fin_cases i <;> assumption
    · simp only [h0, h1', zero_smul, one_smul, zero_add] at hr; exact absurd hr hb0
    · simp only [h0, h1', zero_smul, one_smul, add_zero] at hr; exact absurd hr ha0
    · simp only [h0, h1', one_smul] at hr
      exact absurd (zmod2_vec_eq_of_add_eq_zero hr).symm hab
  -- For each `t_k`, pick `c_k ∈ sevenSet t_k \ {a, b, a+b}` so `span {a, b, c_k} = span t_k`.
  have hpick : ∀ {u v w : Fin n → ZMod 2} (h : LinearIndependent (ZMod 2) ![u, v, w]),
      a ∈ sevenSet u v w → b ∈ sevenSet u v w →
      ∃ c : Fin n → ZMod 2, tripleWedge u v w = tripleWedge a b c := by
    intro u v w h hau hbu
    have hcard7 : (sevenSet u v w).card = 7 := card_sevenSet_of_linearIndependent h
    have hcard3 : ({a, b, a + b} : Finset (Fin n → ZMod 2)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hdiff : ((sevenSet u v w) \ {a, b, a + b}).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter (sevenSet u v w) {a, b, a + b}
      have hinter_le : (sevenSet u v w ∩ {a, b, a + b}).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hcard3
      omega
    obtain ⟨c, hc⟩ := hdiff
    have hc_sev : c ∈ sevenSet u v w := (Finset.mem_sdiff.mp hc).1
    have hc_not : c ∉ ({a, b, a + b} : Finset (Fin n → ZMod 2)) := (Finset.mem_sdiff.mp hc).2
    have hspan_a := ((mem_sevenSet_iff_mem_span_ne_zero h a).mp hau).1
    have hspan_b := ((mem_sevenSet_iff_mem_span_ne_zero h b).mp hbu).1
    have hspan_c := ((mem_sevenSet_iff_mem_span_ne_zero h c).mp hc_sev).1
    have hc0 : c ≠ 0 := ((mem_sevenSet_iff_mem_span_ne_zero h c).mp hc_sev).2
    have hli_abc : LinearIndependent (ZMod 2) ![a, b, c] := by
      rw [Fintype.linearIndependent_iff]
      intro r hr
      rw [Fin.sum_univ_three] at hr
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hr
      rcases zmod2_eq_zero_or_one (r 2) with h2' | h2'
      · simp only [h2', zero_smul, add_zero] at hr
        have hrab := Fintype.linearIndependent_iff.mp hli_ab ![r 0, r 1]
          (by rw [Fin.sum_univ_two]; simpa using hr)
        intro i
        fin_cases i
        · exact hrab 0
        · exact hrab 1
        · exact h2'
      · exfalso
        apply hc_not
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases zmod2_eq_zero_or_one (r 0) with h0 | h0 <;>
          rcases zmod2_eq_zero_or_one (r 1) with h1' | h1'
        · simp only [h0, h1', h2', zero_smul, one_smul, zero_add] at hr; exact absurd hr hc0
        · simp only [h0, h1', h2', zero_smul, one_smul, zero_add] at hr
          exact Or.inr (Or.inl (zmod2_vec_eq_of_add_eq_zero hr).symm)
        · simp only [h0, h1', h2', zero_smul, one_smul, add_zero] at hr
          exact Or.inl (zmod2_vec_eq_of_add_eq_zero hr).symm
        · simp only [h0, h1', h2', one_smul] at hr
          exact Or.inr (Or.inr (zmod2_vec_eq_of_add_eq_zero hr).symm)
    have hle : Submodule.span (ZMod 2) {a, b, c} ≤ Submodule.span (ZMod 2) {u, v, w} := by
      rw [Submodule.span_le]
      rintro q (rfl | rfl | rfl) <;> assumption
    have hdim1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a, b, c}) = 3 := by
      rw [← set_range_vec3 a b c, finrank_span_eq_card hli_abc, Fintype.card_fin]
    have hdim2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u, v, w}) = 3 := by
      rw [← set_range_vec3 u v w, finrank_span_eq_card h, Fintype.card_fin]
    have hspan_eq : Submodule.span (ZMod 2) {u, v, w} = Submodule.span (ZMod 2) {a, b, c} :=
      (Submodule.eq_of_le_of_finrank_eq (K := ZMod 2) hle (by rw [hdim1, hdim2])).symm
    exact ⟨c, (tripleWedge_eq_iff_span_eq h hli_abc).mpr hspan_eq⟩
  obtain ⟨c₁, hc₁⟩ := hpick h₁ ha1 hb1
  obtain ⟨c₂, hc₂⟩ := hpick h₂ ha2 hb2
  refine ⟨a, b, c₁ + c₂, ?_⟩
  rw [CPTerm.toTripleWedge_eq, CPTerm.toTripleWedge_eq, hc₁, hc₂, tripleWedge_add_right]

end Papers.arxiv_2602_15285
