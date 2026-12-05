module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.PauliWebs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symplectic Geometry of Clifford Pauli Webs

This module establishes the finite symplectic linear algebra underlying Pauli webs on Clifford
ZX-diagrams:

- Pauli-matrix Hermiticity (`ofLocalFactors_zero_toMatrix_conjTranspose`), signed commutation
  (`pauliOp_toMatrix_mul_comm_sign`), and irreducibility of single-qubit `Z_i, X_i`
  (`eq_smul_one_of_commute_pauliZX`);
- Symplectic orthogonality identities (`symplecticBilin_orthogonal_sup`,
  `symplecticBilin_orthogonal_inf`);
- `ZXDiagram.webSubspace` and `ZXDiagram.boundaryWebSubspace`;
- **Symplectic reduction (`ZXDiagram.boundaryWebSubspace_orthogonal_eq`,
  `ZXDiagram.finrank_boundaryWebSubspace`)**: for every Clifford ZX-diagram `D : ZXDiagram n m`,
  `D.boundaryWebSubspace` is a Lagrangian subspace of `(Fin n ⊕ Fin m) → ZMod 2 × ZMod 2` of
  `ZMod 2`-dimension `n + m`.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding
open scoped Matrix

universe u

/-! ### 1. Pauli-matrix and symplectic linear-algebra helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

/-- `ofLocalFactors 0 f` has Hermitian matrix representation. -/
theorem ofLocalFactors_zero_toMatrix_conjTranspose (f : ι → ZMod 2 × ZMod 2) :
    (PauliOp.ofLocalFactors 0 f).toMatrix.conjTranspose =
      (PauliOp.ofLocalFactors 0 f).toMatrix := by
  classical
  have h1 : (PauliOp.ofLocalFactors 0 f).toMatrix * (PauliOp.ofLocalFactors 0 f).toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, PauliOp.ofLocalFactors_zero_mul_self, PauliOp.toMatrix_one]
  have h2 := PauliOp.toMatrix_conjTranspose_mul_self (PauliOp.ofLocalFactors 0 f)
  calc
    (PauliOp.ofLocalFactors 0 f).toMatrix.conjTranspose
      = (PauliOp.ofLocalFactors 0 f).toMatrix.conjTranspose *
          ((PauliOp.ofLocalFactors 0 f).toMatrix * (PauliOp.ofLocalFactors 0 f).toMatrix) := by
          rw [h1, Matrix.mul_one]
    _ = ((PauliOp.ofLocalFactors 0 f).toMatrix.conjTranspose *
          (PauliOp.ofLocalFactors 0 f).toMatrix) * (PauliOp.ofLocalFactors 0 f).toMatrix := by
          rw [Matrix.mul_assoc]
    _ = (PauliOp.ofLocalFactors 0 f).toMatrix := by rw [h2, Matrix.one_mul]

/-- Signed commutation relation `P * Q = (-1)^(ω(P, Q)) • (Q * P)` for Pauli matrices. -/
theorem pauliOp_toMatrix_mul_comm_sign [DecidableEq ι] (P Q : PauliOp ι) :
    P.toMatrix * Q.toMatrix =
      ((-1 : ℂ) ^ (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec).val) •
        (Q.toMatrix * P.toMatrix) := by
  rw [← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul]
  ext u v
  simp only [PauliOp.toMatrix_apply, Matrix.smul_apply, smul_eq_mul, PauliOp.xVec_mul,
    PauliOp.zVec_mul, PauliOp.phase_mul, Pi.add_apply]
  have hxv : v + (P.xVec + Q.xVec) = v + (Q.xVec + P.xVec) := by rw [add_comm P.xVec Q.xVec]
  rw [hxv]
  by_cases huv : u = v + (Q.xVec + P.xVec)
  · simp only [huv, ↓reduceIte]
    have hph : Complex.I ^ (P.phase + Q.phase +
        (2 : ZMod 4) * ((∑ q : ι, P.zVec q * Q.xVec q).val : ZMod 4)).val =
        Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val *
          (-1 : ℂ) ^ (∑ q : ι, P.zVec q * Q.xVec q).val := by
      rw [I_pow_zmod4_add, I_pow_zmod4_add]
      congr 1
      rcases zmod2_cases (∑ q : ι, P.zVec q * Q.xVec q) with h | h <;> rw [h]
      · simp
      · have h24 : ((2 : ZMod 4)).val = 2 := rfl
        norm_num [ZMod.val_one, h24, Complex.I_sq]
    have hph2 : Complex.I ^ (Q.phase + P.phase +
        (2 : ZMod 4) * ((∑ q : ι, Q.zVec q * P.xVec q).val : ZMod 4)).val =
        Complex.I ^ Q.phase.val * Complex.I ^ P.phase.val *
          (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * P.xVec q).val := by
      rw [I_pow_zmod4_add, I_pow_zmod4_add]
      congr 1
      rcases zmod2_cases (∑ q : ι, Q.zVec q * P.xVec q) with h | h <;> rw [h]
      · simp
      · have h24 : ((2 : ZMod 4)).val = 2 := rfl
        norm_num [ZMod.val_one, h24, Complex.I_sq]
    have hprod : (∏ q : ι, (-1 : ℂ) ^ ((P.zVec q + Q.zVec q) * v q).val) =
        ∏ q : ι, (-1 : ℂ) ^ ((Q.zVec q + P.zVec q) * v q).val :=
      Finset.prod_congr rfl fun q _ ↦ by rw [add_comm (P.zVec q) (Q.zVec q)]
    have hsymp : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec =
        (∑ q : ι, P.zVec q * Q.xVec q) + (∑ q : ι, Q.zVec q * P.xVec q) := by
      rw [PauliOp.symplecticInner_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [PauliOp.symplecticVec_apply]
      ring
    have hsq : (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * P.xVec q).val *
        (-1 : ℂ) ^ (∑ q : ι, Q.zVec q * P.xVec q).val = 1 := by
      rw [← neg_one_pow_zmod2_add, zmod2_add_self, ZMod.val_zero, pow_zero]
    rw [hph, hph2, hprod, hsymp, neg_one_pow_zmod2_add]
    linear_combination -(Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val *
      (-1 : ℂ) ^ (∑ q : ι, P.zVec q * Q.xVec q).val *
      ∏ q : ι, (-1 : ℂ) ^ ((Q.zVec q + P.zVec q) * v q).val) * hsq
  · simp [huv]

/-- Any matrix commuting with every single-qubit `Z_i` and `X_i` is a scalar multiple of `1`. -/
theorem eq_smul_one_of_commute_pauliZX [DecidableEq ι] {M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hZ : ∀ i : ι, (PauliOp.pauliZ (Function.update 0 i 1)).toMatrix * M =
      M * (PauliOp.pauliZ (Function.update 0 i 1)).toMatrix)
    (hX : ∀ i : ι, (PauliOp.pauliX (Function.update 0 i 1)).toMatrix * M =
      M * (PauliOp.pauliX (Function.update 0 i 1)).toMatrix) :
    M = M 0 0 • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  have hdiag : ∀ u v : ι → ZMod 2, u ≠ v → M u v = 0 := by
    intro u v huv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    have h := congrFun (congrFun (hZ i) u) v
    have hL : ((PauliOp.pauliZ (Function.update 0 i 1)).toMatrix * M) u v =
        (-1 : ℂ) ^ (u i).val * M u v := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single u]
      · rw [PauliOp.toMatrix_apply, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ]
        simp only [add_zero, ↓reduceIte, ZMod.val_zero, pow_zero, one_mul]
        rw [Finset.prod_eq_single i]
        · simp
        · intro q _ hne; simp [hne]
        · intro hi'; exact (hi' (Finset.mem_univ i)).elim
      · intro w hne
        rw [PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, add_zero,
          ite_eq_right_iff.mpr (fun h' ↦ (hne h'.symm).elim), zero_mul]
    have hR : (M * (PauliOp.pauliZ (Function.update 0 i 1)).toMatrix) u v =
        M u v * (-1 : ℂ) ^ (v i).val := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single v]
      · rw [PauliOp.toMatrix_apply, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ]
        simp only [add_zero, ↓reduceIte, ZMod.val_zero, pow_zero, one_mul]
        rw [Finset.prod_eq_single i]
        · simp
        · intro q _ hne; simp [hne]
        · intro hi'; exact (hi' (Finset.mem_univ i)).elim
      · intro w hne
        rw [PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, add_zero,
          ite_eq_right_iff.mpr (fun h' ↦ (hne h').elim), mul_zero]
    rw [hL, hR] at h
    rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (v i) with hv | hv
    · exact (hi (hu.trans hv.symm)).elim
    · rw [hu, hv] at h; norm_num [ZMod.val_zero, ZMod.val_one] at h; linear_combination (1 / 2) * h
    · rw [hu, hv] at h; norm_num [ZMod.val_zero, ZMod.val_one] at h; linear_combination -(1 / 2) * h
    · exact (hi (hu.trans hv.symm)).elim
  have hshift : ∀ (u : ι → ZMod 2) (i : ι), M (u + Function.update (0 : ι → ZMod 2) i 1)
      (u + Function.update (0 : ι → ZMod 2) i 1) = M u u := by
    intro u i
    let e : ι → ZMod 2 := Function.update (0 : ι → ZMod 2) i 1
    have h := congrFun (congrFun (hX i) u) (u + e)
    have hee : u + e + e = u := by funext q; simp [add_assoc, zmod2_add_self]
    have hL : ((PauliOp.pauliX e).toMatrix * M) u (u + e) = M (u + e) (u + e) := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (u + e)]
      · rw [PauliOp.toMatrix_apply, PauliOp.phase_pauliX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX]
        simp [hee]
      · intro w hne
        rw [PauliOp.toMatrix_apply, PauliOp.xVec_pauliX]
        have huw : u ≠ w + e := by
          intro h'; apply hne
          rw [h', add_assoc, show e + e = 0 from funext fun _ ↦ zmod2_add_self _, add_zero]
        simp [huw]
    have hR : (M * (PauliOp.pauliX e).toMatrix) u (u + e) = M u u := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single u]
      · rw [PauliOp.toMatrix_apply, PauliOp.phase_pauliX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX]
        simp [hee]
      · intro w hne
        rw [PauliOp.toMatrix_apply, PauliOp.xVec_pauliX]
        have hwe : w ≠ u + e + e := by rw [hee]; exact hne
        simp [hwe]
    rw [hL, hR] at h
    exact h
  have heq0 : ∀ u : ι → ZMod 2, M u u = M 0 0 := by
    intro u
    have hrec : ∀ k : ℕ, ∀ v : ι → ZMod 2, (Finset.univ.filter fun q ↦ v q ≠ 0).card = k →
        M v v = M 0 0 := by
      intro k
      induction k with
      | zero =>
        intro v hv
        have hv0 : v = 0 := by
          funext q
          by_contra hq
          have hq' : v q ≠ 0 := hq
          have hmem : q ∈ Finset.univ.filter fun q ↦ v q ≠ 0 := by simp [hq']
          have hpos := Finset.card_pos.mpr ⟨q, hmem⟩
          omega
        rw [hv0]
      | succ k ih =>
        intro v hv
        have hne : (Finset.univ.filter fun q ↦ v q ≠ 0).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hne
        have hvi : v i = 1 := (zmod2_cases (v i)).resolve_left (Finset.mem_filter.mp hi).2
        let v' : ι → ZMod 2 := v + Function.update (0 : ι → ZMod 2) i 1
        have hv_eq : v = v' + Function.update (0 : ι → ZMod 2) i 1 := by
          funext q; simp [v', add_assoc, zmod2_add_self]
        have hfilt : (Finset.univ.filter fun q ↦ v' q ≠ 0) =
            (Finset.univ.filter fun q ↦ v q ≠ 0).erase i := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, v',
            Pi.add_apply]
          by_cases hqi : q = i
          · subst hqi; simp [hvi, zmod2_add_self]
          · simp [hqi]
        have hcard : (Finset.univ.filter fun q ↦ v' q ≠ 0).card = k := by
          rw [hfilt, Finset.card_erase_of_mem hi, hv]; omega
        rw [hv_eq, hshift v' i, ih v' hcard]
    exact hrec _ u rfl
  ext u v
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp [heq0 u]
  · simp [huv, hdiag u v huv]

/-- Orthogonal of a supremum equals the infimum of orthogonals. -/
theorem symplecticBilin_orthogonal_sup
    (U V : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :
    PauliOp.symplecticBilin.orthogonal (U ⊔ V) =
      PauliOp.symplecticBilin.orthogonal U ⊓ PauliOp.symplecticBilin.orthogonal V := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro hx
    exact ⟨fun u hu ↦ hx u (Submodule.mem_sup_left hu),
      fun v hv ↦ hx v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨hU, hV⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [map_add, LinearMap.add_apply, hU u hu, hV v hv, add_zero]

/-- Orthogonal of an infimum equals the supremum of orthogonals in finite symplectic space. -/
theorem symplecticBilin_orthogonal_inf
    (U V : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :
    PauliOp.symplecticBilin.orthogonal (U ⊓ V) =
      PauliOp.symplecticBilin.orthogonal U ⊔ PauliOp.symplecticBilin.orthogonal V := by
  have hle : PauliOp.symplecticBilin.orthogonal U ⊔ PauliOp.symplecticBilin.orthogonal V ≤
      PauliOp.symplecticBilin.orthogonal (U ⊓ V) := by
    refine sup_le ?_ ?_
    · intro x hx w hw; exact hx w hw.1
    · intro x hx w hw; exact hx w hw.2
  symm
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hnd := PauliOp.nondegenerate_symplecticBilin (ι := ι)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (PauliOp.symplecticBilin.orthogonal U) (PauliOp.symplecticBilin.orthogonal V)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [← symplecticBilin_orthogonal_sup] at h1
  have hoU := PauliOp.symplecticBilin.finrank_orthogonal hnd U
  have hoV := PauliOp.symplecticBilin.finrank_orthogonal hnd V
  have hoSup := PauliOp.symplecticBilin.finrank_orthogonal hnd (U ⊔ V)
  have hoInf := PauliOp.symplecticBilin.finrank_orthogonal hnd (U ⊓ V)
  have hleU : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
    Submodule.finrank_le U
  have hleV : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
    Submodule.finrank_le V
  have hleSup : Module.finrank (ZMod 2) ↥(U ⊔ V) ≤ Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
    Submodule.finrank_le (U ⊔ V)
  have hleInf : Module.finrank (ZMod 2) ↥(U ⊓ V) ≤ Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
    Submodule.finrank_le (U ⊓ V)
  omega

end Helpers

section ExplicitHelpers

/-- Dimension of the symplectic space `ι → ZMod 2 × ZMod 2` over `ZMod 2`. -/
theorem finrank_symplecticSpace (ι : Type*) [Fintype ι] :
    Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_prod, Module.finrank_self]; omega

/-- Local spider stabilizer subspace on an arbitrary finite leg set `ι`, parameterized by
`bit : ZMod 2` (`0` for `kπ` spiders, `1` for `(2k+1)π/2` spiders). -/
private def spiderLagrangian (ι : Type*) [Fintype ι] (bit : ZMod 2) :
    Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) where
  carrier := {u | (∀ e₁ e₂ : ι, (u e₁).1 = (u e₂).1) ∧
    (∀ e₀ : ι, (∑ e : ι, (u e).2) = bit * (u e₀).1)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    refine ⟨fun e₁ e₂ ↦ by simp [hu.1 e₁ e₂, hv.1 e₁ e₂], fun e₀ ↦ ?_⟩
    simp only [Pi.add_apply, Prod.snd_add, Prod.fst_add, Finset.sum_add_distrib, hu.2 e₀, hv.2 e₀,
      mul_add]
  smul_mem' c u hu := by
    refine ⟨fun e₁ e₂ ↦ by simp [hu.1 e₁ e₂], fun e₀ ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_snd, Prod.smul_fst, ← Finset.mul_sum, hu.2 e₀]
    ring

/-- Every `spiderLagrangian ι bit` is Lagrangian under `PauliOp.symplecticBilin`. -/
private lemma spiderLagrangian_orthogonal_eq (ι : Type*) [Fintype ι] (bit : ZMod 2) :
    PauliOp.symplecticBilin.orthogonal (spiderLagrangian ι bit) = spiderLagrangian ι bit := by
  classical
  have hiso : spiderLagrangian ι bit ≤
      PauliOp.symplecticBilin.orthogonal (spiderLagrangian ι bit) := by
    intro u hu v hv
    rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def]
    by_cases hne : Nonempty ι
    · obtain ⟨e₀⟩ := hne
      have hsum : (∑ q : ι, ((v q).1 * (u q).2 + (v q).2 * (u q).1)) =
          (v e₀).1 * (∑ q, (u q).2) + (∑ q, (v q).2) * (u e₀).1 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun q _ ↦ by rw [hv.1 q e₀]
        · exact Finset.sum_congr rfl fun q _ ↦ by rw [hu.1 q e₀]
      rw [hsum, hu.2 e₀, hv.2 e₀]
      have hcomm : bit * (v e₀).1 * (u e₀).1 = (v e₀).1 * (bit * (u e₀).1) := by ring
      rw [hcomm, zmod2_add_self]
    · exact Finset.sum_eq_zero fun q _ ↦ (hne ⟨q⟩).elim
  have hge : Fintype.card ι ≤ Module.finrank (ZMod 2) (spiderLagrangian ι bit) := by
    by_cases hne : Nonempty ι
    · obtain ⟨e₀⟩ := hne
      let φ : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2 × ZMod 2) :=
        { toFun := fun f e ↦
            (f e₀, if e = e₀ then (∑ q ∈ Finset.univ.erase e₀, f q) + bit * f e₀ else f e)
          map_add' := fun f g ↦ by
            ext e
            · rfl
            · simp only [Pi.add_apply, Prod.snd_add]
              split_ifs
              · rw [Finset.sum_add_distrib, mul_add]; ring
              · rfl
          map_smul' := fun c f ↦ by
            ext e
            · rfl
            · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]
              split_ifs
              · rw [← Finset.mul_sum]; ring
              · rfl }
      have hmem : ∀ f, φ f ∈ spiderLagrangian ι bit := fun f ↦ by
        refine ⟨fun _ _ ↦ rfl, fun _ ↦ ?_⟩
        change (∑ e : ι, if e = e₀ then
            (∑ q ∈ Finset.univ.erase e₀, f q) + bit * f e₀ else f e) = bit * f e₀
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
        have hrest : (∑ x ∈ Finset.univ.erase e₀,
            if x = e₀ then (∑ q ∈ Finset.univ.erase e₀, f q) + bit * f e₀ else f x) =
            ∑ q ∈ Finset.univ.erase e₀, f q :=
          Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_erase.mp hq).1]
        rw [ite_eq_left rfl, hrest]
        set S := ∑ q ∈ Finset.univ.erase e₀, f q
        rw [add_comm S, add_assoc, zmod2_add_self, add_zero]
      have hinj : Function.Injective φ := fun f g hfg ↦ by
        funext e
        have he := congrFun hfg e
        by_cases h0 : e = e₀
        · subst h0; exact congrArg Prod.fst he
        · have h2 := congrArg Prod.snd he; simpa [φ, h0] using h2
      have hdom : Module.finrank (ZMod 2) (ι → ZMod 2) = Fintype.card ι := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Module.finrank_self, mul_one]
      have hle_range : LinearMap.range φ ≤ spiderLagrangian ι bit := by
        rintro _ ⟨f, rfl⟩; exact hmem f
      calc
        Fintype.card ι = Module.finrank (ZMod 2) (ι → ZMod 2) := hdom.symm
        _ = Module.finrank (ZMod 2) (LinearMap.range φ) :=
            (LinearEquiv.ofInjective φ hinj).finrank_eq
        _ ≤ Module.finrank (ZMod 2) (spiderLagrangian ι bit) := Submodule.finrank_mono hle_range
    · have hc : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      omega
  symm
  refine Submodule.eq_of_le_of_finrank_eq hiso ?_
  have hle := Submodule.finrank_mono hiso
  rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin,
    finrank_symplecticSpace] at hle ⊢
  omega

/-- Coordinate-swap linear equivalence on `ι → ZMod 2 × ZMod 2` preserving `symplecticInner`. -/
private def swapSymplecticEquiv (ι : Type*) :
    (ι → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2 × ZMod 2) where
  toFun u e := (u e).swap
  invFun u e := (u e).swap
  left_inv u := by funext e; exact Prod.swap_swap _
  right_inv u := by funext e; exact Prod.swap_swap _
  map_add' _ _ := by funext e; rfl
  map_smul' _ _ := by funext e; rfl

private lemma swapSymplecticEquiv_preserves_inner (ι : Type*) [Fintype ι]
    (u v : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner (swapSymplecticEquiv ι u) (swapSymplecticEquiv ι v) =
      PauliOp.symplecticInner u v := by
  rw [PauliOp.symplecticInner_def, PauliOp.symplecticInner_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [swapSymplecticEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_swap, Prod.snd_swap]
  ring

end ExplicitHelpers

/-! ### 2. Symplectic reduction for Clifford ZX-diagrams -/

namespace ZXDiagram

variable {n m : ℕ}

/-- Whether a Pauli operator is a Pauli web depends only on its symplectic vector. -/
theorem isPauliWeb_iff_ofLocalFactors (D : ZXDiagram.{u} n m) (w : PauliOp D.Wire) :
    D.IsPauliWeb w ↔ D.IsPauliWeb (PauliOp.ofLocalFactors 0 w.symplecticVec) := by
  have hsame : ∀ ν e, D.hasSameSupport ν (PauliOp.ofLocalFactors 0 w.symplecticVec) e ↔
      D.hasSameSupport ν w e := fun ν e ↦ by
    cases h : D.nodeType ν with
    | Z => simp [D.hasSameSupport_Z h, hasZSupport_iff_ne_zero, PauliOp.symplecticVec_apply]
    | X => simp [D.hasSameSupport_X h, hasXSupport_iff_ne_zero, PauliOp.symplecticVec_apply]
    | H => simp [D.hasSameSupport_H h]
  have hopp : ∀ ν e, D.hasOppSupport ν (PauliOp.ofLocalFactors 0 w.symplecticVec) e ↔
      D.hasOppSupport ν w e := fun ν e ↦ by
    cases h : D.nodeType ν with
    | Z => simp [D.hasOppSupport_Z h, hasXSupport_iff_ne_zero, PauliOp.symplecticVec_apply]
    | X => simp [D.hasOppSupport_X h, hasZSupport_iff_ne_zero, PauliOp.symplecticVec_apply]
    | H => simp [D.hasOppSupport_H h]
  rw [D.isPauliWeb_iff_conds, D.isPauliWeb_iff_conds]
  have hH : D.CondH (PauliOp.ofLocalFactors 0 w.symplecticVec) ↔ D.CondH w := by
    simp [condH_iff, PauliOp.symplecticVec_apply]
  have hAON : D.CondAllOrNothing (PauliOp.ofLocalFactors 0 w.symplecticVec) ↔
      D.CondAllOrNothing w := by
    simp [condAllOrNothing_iff, hopp]
  have hPar : D.CondParity (PauliOp.ofLocalFactors 0 w.symplecticVec) ↔ D.CondParity w := by
    simp only [condParity_iff]
    refine forall_congr' fun ν ↦ imp_congr_right fun _ ↦ ?_
    have hfilt : (D.adjWires ν).filter
          (D.hasSameSupport ν (PauliOp.ofLocalFactors 0 w.symplecticVec)) =
        (D.adjWires ν).filter (D.hasSameSupport ν w) := by
      ext e; simp [hsame]
    simp [condParityAt_iff, hfilt, hopp]
  have hClif : D.CondClifford (PauliOp.ofLocalFactors 0 w.symplecticVec) ↔ D.CondClifford w := by
    simp [condClifford_iff, hopp]
  rw [hH, hAON, hPar, hClif]

/-- The `ZMod 2`-subspace of wire symplectic vectors defining Pauli webs on `D`. -/
def webSubspace (D : ZXDiagram.{u} n m) : Submodule (ZMod 2) (D.Wire → ZMod 2 × ZMod 2) where
  carrier := {v | D.IsPauliWeb (PauliOp.ofLocalFactors 0 v)}
  zero_mem' := by
    have h : PauliOp.ofLocalFactors 0 (0 : D.Wire → ZMod 2 × ZMod 2) = 1 := by
      ext e <;> simp
    rw [Set.mem_ofPred_eq, h]
    exact D.isPauliWeb_one
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    have hmul := hu.mul hv
    rw [D.isPauliWeb_iff_ofLocalFactors] at hmul
    have hs : (PauliOp.ofLocalFactors 0 u * PauliOp.ofLocalFactors 0 v).symplecticVec = u + v := by
      rw [PauliOp.symplecticVec_mul, PauliOp.symplecticVec_ofLocalFactors,
        PauliOp.symplecticVec_ofLocalFactors]
    rwa [hs] at hmul
  smul_mem' c v hv := by
    rcases zmod2_cases c with rfl | rfl
    · rw [zero_smul]
      have h : PauliOp.ofLocalFactors 0 (0 : D.Wire → ZMod 2 × ZMod 2) = 1 := by
        ext e <;> simp
      rw [Set.mem_ofPred_eq, h]; exact D.isPauliWeb_one
    · simpa using hv

/-- Membership in `D.webSubspace`. -/
theorem mem_webSubspace_iff (D : ZXDiagram.{u} n m) (v : D.Wire → ZMod 2 × ZMod 2) :
    v ∈ D.webSubspace ↔ D.IsPauliWeb (PauliOp.ofLocalFactors 0 v) :=
  Iff.rfl

/-- Linear map restricting a wire symplectic vector to the boundary `Fin n ⊕ Fin m`. -/
def boundarySymplecticLin (D : ZXDiagram.{u} n m) :
    (D.Wire → ZMod 2 × ZMod 2) →ₗ[ZMod 2] ((Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) where
  toFun v := Sum.elim (fun i ↦ v (D.inputs i)) (fun j ↦ v (D.outputs j))
  map_add' _ _ := by ext (i | j) <;> rfl
  map_smul' _ _ := by ext (i | j) <;> rfl

/-- Boundary symplectic subspace generated by all Pauli webs on `D`. -/
def boundaryWebSubspace (D : ZXDiagram.{u} n m) :
    Submodule (ZMod 2) ((Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) :=
  D.webSubspace.map D.boundarySymplecticLin

/-- Membership in `D.boundaryWebSubspace` is equivalent to realizing a boundary colouring by a
Pauli web on `D`. -/
theorem mem_boundaryWebSubspace_iff (D : ZXDiagram.{u} n m)
    (b : (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) :
    b ∈ D.boundaryWebSubspace ↔
      ∃ w : PauliOp D.Wire, D.IsPauliWeb w ∧ D.boundarySymplectic w = b := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨PauliOp.ofLocalFactors 0 v, hv, ?_⟩
    funext x; rcases x with i | j <;>
      simp [boundarySymplectic_inl, boundarySymplectic_inr, boundarySymplecticLin]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.symplecticVec, (D.isPauliWeb_iff_ofLocalFactors w).mp hw, ?_⟩
    funext x; rcases x with i | j <;>
      simp [boundarySymplectic_inl, boundarySymplectic_inr, boundarySymplecticLin]

/-- Local Clifford stabilizer subspace at a node `ν`. -/
private noncomputable def localCliffordSubspace (D : ZXDiagram.{u} n m) (ν : D.Node) :
    Submodule (ZMod 2) ({e : D.Wire // e ∈ D.adjWires ν} → ZMod 2 × ZMod 2) := by
  classical
  exact match D.nodeType ν with
    | .Z => spiderLagrangian _ (if IsOddHalfPiMultiple (D.phase ν) then 1 else 0)
    | .X => (spiderLagrangian _ (if IsOddHalfPiMultiple (D.phase ν) then 1 else 0)).map
        (swapSymplecticEquiv _).toLinearMap
    | .H =>
      { carrier := {u | ∀ e₁ e₂ : {e // e ∈ D.adjWires ν}, e₁ ≠ e₂ →
          (u e₁).1 = (u e₂).2 ∧ (u e₁).2 = (u e₂).1}
        zero_mem' := by simp
        add_mem' := fun hu hv e₁ e₂ hne ↦
          ⟨by simp [(hu e₁ e₂ hne).1, (hv e₁ e₂ hne).1],
           by simp [(hu e₁ e₂ hne).2, (hv e₁ e₂ hne).2]⟩
        smul_mem' := fun c u hu e₁ e₂ hne ↦
          ⟨by simp [(hu e₁ e₂ hne).1], by simp [(hu e₁ e₂ hne).2]⟩ }

/-- Every local Clifford node subspace is Lagrangian (`L_νᗮ = L_ν`). -/
private lemma localCliffordSubspace_orthogonal_eq (D : ZXDiagram.{u} n m) (ν : D.Node) :
    PauliOp.symplecticBilin.orthogonal (D.localCliffordSubspace ν) =
      D.localCliffordSubspace ν := by
  classical
  cases h : D.nodeType ν
  · have hL : D.localCliffordSubspace ν =
        spiderLagrangian {e : D.Wire // e ∈ D.adjWires ν}
          (if IsOddHalfPiMultiple (D.phase ν) then 1 else 0) := by
      simp [localCliffordSubspace, h]
    rw [hL]
    exact spiderLagrangian_orthogonal_eq _ _
  · let bit : ZMod 2 := if IsOddHalfPiMultiple (D.phase ν) then 1 else 0
    have hL : D.localCliffordSubspace ν =
        (spiderLagrangian {e : D.Wire // e ∈ D.adjWires ν} bit).map
          (swapSymplecticEquiv _).toLinearMap := by
      simp [localCliffordSubspace, h, bit]
    rw [hL]
    ext v
    have hmem : ∀ w, w ∈ (spiderLagrangian {e : D.Wire // e ∈ D.adjWires ν} bit).map
        (swapSymplecticEquiv _).toLinearMap ↔
        swapSymplecticEquiv _ w ∈
          spiderLagrangian {e : D.Wire // e ∈ D.adjWires ν} bit := fun w ↦ by
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [swapSymplecticEquiv] using hu
      · intro hw
        refine ⟨swapSymplecticEquiv _ w, hw, ?_⟩
        exact (swapSymplecticEquiv _).right_inv w
    have hinv : ∀ x : {e : D.Wire // e ∈ D.adjWires ν} → ZMod 2 × ZMod 2,
        swapSymplecticEquiv _ (swapSymplecticEquiv _ x) = x :=
      fun x ↦ funext fun e ↦ Prod.swap_swap (x e)
    have hLorth := spiderLagrangian_orthogonal_eq {e : D.Wire // e ∈ D.adjWires ν} bit
    rw [hmem]
    constructor
    · intro hv
      rw [← hLorth]
      intro u hu
      have hu' : swapSymplecticEquiv _ (swapSymplecticEquiv _ u) ∈
          spiderLagrangian {e : D.Wire // e ∈ D.adjWires ν} bit := by
        rw [hinv u]; exact hu
      have h' := hv (swapSymplecticEquiv _ u) ((hmem _).mpr hu')
      rw [PauliOp.symplecticBilin_apply] at h' ⊢
      rw [← swapSymplecticEquiv_preserves_inner _ (swapSymplecticEquiv _ u) v, hinv u] at h'
      exact h'
    · intro hv w hw
      rw [← hLorth] at hv
      rw [PauliOp.symplecticBilin_apply, ← swapSymplecticEquiv_preserves_inner _ w v,
        ← PauliOp.symplecticBilin_apply]
      exact hv (swapSymplecticEquiv _ w) ((hmem w).mp hw)
  · obtain ⟨w₁, w₂, hne, hpair⟩ := D.exists_pair_adj_H ((D.isHGate_iff ν).mpr h)
    let e₁ : {e // e ∈ D.adjWires ν} := ⟨w₁, by rw [hpair]; simp⟩
    let e₂ : {e // e ∈ D.adjWires ν} := ⟨w₂, by rw [hpair]; simp⟩
    have hene : e₁ ≠ e₂ := fun h' ↦ hne (congrArg Subtype.val h')
    have huniv : (Finset.univ : Finset {e // e ∈ D.adjWires ν}) = {e₁, e₂} := by
      ext ⟨e, he⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff, e₁, e₂]
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at he
      exact he
    have hiso : D.localCliffordSubspace ν ≤
        PauliOp.symplecticBilin.orthogonal (D.localCliffordSubspace ν) := by
      intro u hu v hv
      have hu' : ∀ a b : {e // e ∈ D.adjWires ν}, a ≠ b →
          (u a).1 = (u b).2 ∧ (u a).2 = (u b).1 := by simpa [localCliffordSubspace, h] using hu
      have hv' : ∀ a b : {e // e ∈ D.adjWires ν}, a ≠ b →
          (v a).1 = (v b).2 ∧ (v a).2 = (v b).1 := by simpa [localCliffordSubspace, h] using hv
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, huniv,
        Finset.sum_pair hene, (hv' e₁ e₂ hene).1, (hv' e₁ e₂ hene).2,
        (hu' e₁ e₂ hene).1, (hu' e₁ e₂ hene).2]
      have hcomm : (v e₂).2 * (u e₂).1 + (v e₂).1 * (u e₂).2 =
          (v e₂).1 * (u e₂).2 + (v e₂).2 * (u e₂).1 := add_comm _ _
      rw [hcomm, zmod2_add_self]
    let φ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ({e // e ∈ D.adjWires ν} → ZMod 2 × ZMod 2) :=
      { toFun := fun p e ↦ if e = e₁ then p else (p.2, p.1)
        map_add' := fun p q ↦ by
          ext e <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> split_ifs <;> rfl
        map_smul' := fun c p ↦ by
          ext e <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst,
            Prod.smul_snd] <;> split_ifs <;> rfl }
    have hmem : ∀ p, φ p ∈ D.localCliffordSubspace ν := fun p ↦ by
      simp only [localCliffordSubspace, h]
      intro a b hab
      have ha : a = e₁ ∨ a = e₂ := by
        have ha2 : a.1 ∈ ({w₁, w₂} : Finset D.Wire) := Finset.mem_of_subset hpair.subset a.2
        rw [Finset.mem_insert, Finset.mem_singleton] at ha2
        exact ha2.imp Subtype.ext Subtype.ext
      have hb : b = e₁ ∨ b = e₂ := by
        have hb2 : b.1 ∈ ({w₁, w₂} : Finset D.Wire) := Finset.mem_of_subset hpair.subset b.2
        rw [Finset.mem_insert, Finset.mem_singleton] at hb2
        exact hb2.imp Subtype.ext Subtype.ext
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · simp [φ, hene.symm]
      · simp [φ, hene.symm]
      · exact (hab rfl).elim
    have hinj : Function.Injective φ := fun p q hpq ↦ by
      have h1 := congrFun hpq e₁; simpa [φ] using h1
    have hcard : Fintype.card {e : D.Wire // e ∈ D.adjWires ν} = 2 := by
      rw [Fintype.card_coe, hpair, Finset.card_pair hne]
    have hge : Fintype.card {e : D.Wire // e ∈ D.adjWires ν} ≤
        Module.finrank (ZMod 2) (D.localCliffordSubspace ν) := by
      have hdom : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      have hle_range : LinearMap.range φ ≤ D.localCliffordSubspace ν := by
        rintro _ ⟨p, rfl⟩; exact hmem p
      calc
        Fintype.card {e // e ∈ D.adjWires ν} = 2 := hcard
        _ = Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := hdom.symm
        _ = Module.finrank (ZMod 2) (LinearMap.range φ) :=
            (LinearEquiv.ofInjective φ hinj).finrank_eq
        _ ≤ Module.finrank (ZMod 2) (D.localCliffordSubspace ν) := Submodule.finrank_mono hle_range
    symm
    refine Submodule.eq_of_le_of_finrank_eq hiso ?_
    have hle := Submodule.finrank_mono hiso
    rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin,
      finrank_symplecticSpace] at hle ⊢
    omega

/-- On a Clifford diagram, `v ∈ D.webSubspace` iff every node restriction of `v` lies in
`D.localCliffordSubspace ν`. -/
private lemma mem_webSubspace_iff_forall_localClifford (D : ZXDiagram.{u} n m) (hC : D.IsClifford)
    (v : D.Wire → ZMod 2 × ZMod 2) :
    v ∈ D.webSubspace ↔ ∀ ν : D.Node, (fun e : {e // e ∈ D.adjWires ν} ↦ v e.1) ∈
      D.localCliffordSubspace ν := by
  classical
  let w := PauliOp.ofLocalFactors 0 v
  have hx : ∀ e, w.xVec e = (v e).1 := fun e ↦ by simp [w]
  have hz : ∀ e, w.zVec e = (v e).2 := fun e ↦ by simp [w]
  have hmemX : ∀ (ν : D.Node) (hX : D.nodeType ν = .X)
      (u : {e // e ∈ D.adjWires ν} → ZMod 2 × ZMod 2),
      u ∈ D.localCliffordSubspace ν ↔
        (∀ e₁ e₂, (u e₁).2 = (u e₂).2) ∧
        (∀ e₀, (∑ e, (u e).1) = (if IsOddHalfPiMultiple (D.phase ν) then 1 else 0) * (u e₀).2) := by
    intro ν hX u
    have hL : D.localCliffordSubspace ν =
        (spiderLagrangian _ (if IsOddHalfPiMultiple (D.phase ν) then 1 else 0)).map
          (swapSymplecticEquiv _).toLinearMap := by simp [localCliffordSubspace, hX]
    rw [hL]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun e₁ e₂ ↦ ha.1 e₁ e₂, fun e₀ ↦ ha.2 e₀⟩
    · intro hu
      refine ⟨swapSymplecticEquiv _ u, ⟨fun e₁ e₂ ↦ hu.1 e₁ e₂, fun e₀ ↦ hu.2 e₀⟩,
        (swapSymplecticEquiv _).right_inv u⟩
  have hmemZ : ∀ (ν : D.Node) (hZ : D.nodeType ν = .Z)
      (u : {e // e ∈ D.adjWires ν} → ZMod 2 × ZMod 2),
      u ∈ D.localCliffordSubspace ν ↔
        (∀ e₁ e₂, (u e₁).1 = (u e₂).1) ∧
        (∀ e₀, (∑ e, (u e).2) = (if IsOddHalfPiMultiple (D.phase ν) then 1 else 0) * (u e₀).1) := by
    intro ν hZ u
    have hL : D.localCliffordSubspace ν =
        spiderLagrangian _ (if IsOddHalfPiMultiple (D.phase ν) then 1 else 0) := by
      simp [localCliffordSubspace, hZ]
    rw [hL]; rfl
  rw [mem_webSubspace_iff, D.isPauliWeb_iff_conds]
  constructor
  · rintro ⟨hH, hAON, hPar, _⟩ ν
    cases h : D.nodeType ν
    · have hsp : D.IsSpider ν := (D.isSpider_iff ν).mpr (.inl h)
      rw [hmemZ ν h]
      have hconst : ∀ e₁ e₂ : {e // e ∈ D.adjWires ν}, (v e₁.1).1 = (v e₂.1).1 := by
        intro e₁ e₂
        rcases (D.condAllOrNothing_iff w).mp hAON ν hsp with hno | hfull
        · have h1 := hno e₁.1 e₁.2; have h2 := hno e₂.1 e₂.2
          rw [D.hasOppSupport_Z h, hasXSupport_iff_ne_zero, hx] at h1 h2
          simp only [not_not] at h1 h2; rw [h1, h2]
        · have h1 := hfull e₁.1 e₁.2; have h2 := hfull e₂.1 e₂.2
          rw [D.hasOppSupport_Z h, hasXSupport_iff_eq_one, hx] at h1 h2
          rw [h1, h2]
      have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
          (∑ e : {e // e ∈ D.adjWires ν}, (v e.1).2) = 0 := by
        have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
            (D.adjWires ν).filter (fun e ↦ (v e).2 ≠ 0) := by
          ext e; simp [D.hasSameSupport_Z h, hasZSupport_iff_ne_zero, hz]
        rw [hf, card_filter_ne_zero_even_iff,
          ← Finset.sum_coe_sort (D.adjWires ν) (fun e ↦ (v e).2)]
      refine ⟨hconst, fun e₀ ↦ ?_⟩
      split_ifs with hodd
      · rw [one_mul]
        have hp := ((D.condParityAt_iff ν w).mp ((D.condParity_iff w).mp hPar ν hsp)).1 hodd
        rcases zmod2_cases (v e₀.1).1 with h0 | h1
        · have hno : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := fun e he ↦ by
            rw [D.hasOppSupport_Z h, hasXSupport_iff_ne_zero, hx, hconst ⟨e, he⟩ e₀, h0]; simp
          rw [h0]; exact heven.mp (hp.mpr hno)
        · have hnot : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := fun h' ↦ by
            have := h' e₀.1 e₀.2
            rw [D.hasOppSupport_Z h, hasXSupport_iff_ne_zero, hx, h1] at this
            exact this (by decide)
          rw [h1]; exact (zmod2_cases _).resolve_left fun hs ↦ hnot (hp.mp (heven.mpr hs))
      · rw [zero_mul]
        exact heven.mp (((D.condParityAt_iff ν w).mp ((D.condParity_iff w).mp hPar ν hsp)).2 hodd)
    · have hsp : D.IsSpider ν := (D.isSpider_iff ν).mpr (.inr h)
      rw [hmemX ν h]
      have hconst : ∀ e₁ e₂ : {e // e ∈ D.adjWires ν}, (v e₁.1).2 = (v e₂.1).2 := by
        intro e₁ e₂
        rcases (D.condAllOrNothing_iff w).mp hAON ν hsp with hno | hfull
        · have h1 := hno e₁.1 e₁.2; have h2 := hno e₂.1 e₂.2
          rw [D.hasOppSupport_X h, hasZSupport_iff_ne_zero, hz] at h1 h2
          simp only [not_not] at h1 h2; rw [h1, h2]
        · have h1 := hfull e₁.1 e₁.2; have h2 := hfull e₂.1 e₂.2
          rw [D.hasOppSupport_X h, hasZSupport_iff_eq_one, hz] at h1 h2
          rw [h1, h2]
      have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
          (∑ e : {e // e ∈ D.adjWires ν}, (v e.1).1) = 0 := by
        have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
            (D.adjWires ν).filter (fun e ↦ (v e).1 ≠ 0) := by
          ext e; simp [D.hasSameSupport_X h, hasXSupport_iff_ne_zero, hx]
        rw [hf, card_filter_ne_zero_even_iff,
          ← Finset.sum_coe_sort (D.adjWires ν) (fun e ↦ (v e).1)]
      refine ⟨hconst, fun e₀ ↦ ?_⟩
      split_ifs with hodd
      · rw [one_mul]
        have hp := ((D.condParityAt_iff ν w).mp ((D.condParity_iff w).mp hPar ν hsp)).1 hodd
        rcases zmod2_cases (v e₀.1).2 with h0 | h1
        · have hno : ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := fun e he ↦ by
            rw [D.hasOppSupport_X h, hasZSupport_iff_ne_zero, hz, hconst ⟨e, he⟩ e₀, h0]; simp
          rw [h0]; exact heven.mp (hp.mpr hno)
        · have hnot : ¬ ∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e := fun h' ↦ by
            have := h' e₀.1 e₀.2
            rw [D.hasOppSupport_X h, hasZSupport_iff_ne_zero, hz, h1] at this
            exact this (by decide)
          rw [h1]; exact (zmod2_cases _).resolve_left fun hs ↦ hnot (hp.mp (heven.mpr hs))
      · rw [zero_mul]
        exact heven.mp (((D.condParityAt_iff ν w).mp ((D.condParity_iff w).mp hPar ν hsp)).2 hodd)
    · have hh : D.IsHGate ν := (D.isHGate_iff ν).mpr h
      simp only [localCliffordSubspace, h]
      intro e₁ e₂ hne
      obtain ⟨w₁, w₂, _, hpair⟩ := D.exists_pair_adj_H hh
      have hpair' : D.adjWires ν = {e₁.1, e₂.1} := by
        have h1 : e₁.1 ∈ ({w₁, w₂} : Finset D.Wire) := Finset.mem_of_subset hpair.subset e₁.2
        have h2 : e₂.1 ∈ ({w₁, w₂} : Finset D.Wire) := Finset.mem_of_subset hpair.subset e₂.2
        rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hne12 : e₁.1 ≠ e₂.1 := fun heq ↦ hne (Subtype.ext heq)
        rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
        · exact (hne12 (h1'.trans h2'.symm)).elim
        · rw [h1', h2']; exact hpair
        · rw [h1', h2', Finset.pair_comm]; exact hpair
        · exact (hne12 (h1'.trans h2'.symm)).elim
      have hH' := (D.condH_iff w).mp hH ν e₁.1 e₂.1 hh (fun heq ↦ hne (Subtype.ext heq)) hpair'
      simpa [hx, hz] using hH'
  · intro hloc
    rw [D.condH_iff, D.condAllOrNothing_iff, D.condParity_iff, D.condClifford_iff]
    refine ⟨?_, ?_, ?_, fun ν hsp _ ↦ (D.isClifford_iff).mp hC ν hsp⟩
    · intro h w₁ w₂ hh hne hpair
      have hl := hloc h
      have hH : D.nodeType h = .H := (D.isHGate_iff h).mp hh
      have hl' : ∀ a b : {e // e ∈ D.adjWires h}, a ≠ b →
          (v a.1).1 = (v b.1).2 ∧ (v a.1).2 = (v b.1).1 := by
        simpa [localCliffordSubspace, hH] using hl
      let e₁ : {e // e ∈ D.adjWires h} := ⟨w₁, by rw [hpair]; simp⟩
      let e₂ : {e // e ∈ D.adjWires h} := ⟨w₂, by rw [hpair]; simp⟩
      have hene : e₁ ≠ e₂ := fun h' ↦ hne (congrArg Subtype.val h')
      simpa [hx, hz] using hl' e₁ e₂ hene
    · intro ν hsp
      rcases (D.isSpider_iff ν).mp hsp with hZ | hX
      · have hl := (hmemZ ν hZ _).mp (hloc ν)
        by_cases hne : (D.adjWires ν).Nonempty
        · obtain ⟨w₀, hw₀⟩ := hne
          rcases zmod2_cases (v w₀).1 with h0 | h1
          · left; intro e he
            rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, hx, hl.1 ⟨e, he⟩ ⟨w₀, hw₀⟩, h0]
            simp
          · right; intro e he
            rw [D.hasOppSupport_Z hZ, hasXSupport_iff_eq_one, hx, hl.1 ⟨e, he⟩ ⟨w₀, hw₀⟩, h1]
        · left; intro e he; exact (hne ⟨e, he⟩).elim
      · have hl := (hmemX ν hX _).mp (hloc ν)
        by_cases hne : (D.adjWires ν).Nonempty
        · obtain ⟨w₀, hw₀⟩ := hne
          rcases zmod2_cases (v w₀).2 with h0 | h1
          · left; intro e he
            rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, hz, hl.1 ⟨e, he⟩ ⟨w₀, hw₀⟩, h0]
            simp
          · right; intro e he
            rw [D.hasOppSupport_X hX, hasZSupport_iff_eq_one, hz, hl.1 ⟨e, he⟩ ⟨w₀, hw₀⟩, h1]
        · left; intro e he; exact (hne ⟨e, he⟩).elim
    · intro ν hsp
      rw [D.condParityAt_iff]
      rcases (D.isSpider_iff ν).mp hsp with hZ | hX
      · have hl := (hmemZ ν hZ _).mp (hloc ν)
        have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
            (∑ e : {e // e ∈ D.adjWires ν}, (v e.1).2) = 0 := by
          have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
              (D.adjWires ν).filter (fun e ↦ (v e).2 ≠ 0) := by
            ext e; simp [D.hasSameSupport_Z hZ, hasZSupport_iff_ne_zero, hz]
          rw [hf, card_filter_ne_zero_even_iff,
            ← Finset.sum_coe_sort (D.adjWires ν) (fun e ↦ (v e).2)]
        refine ⟨fun hodd ↦ ?_, fun hnotOdd ↦ ?_⟩
        · rw [heven]
          constructor
          · intro hs e he
            have h2 := hl.2 ⟨e, he⟩
            simp only [hodd, ↓reduceIte, one_mul] at h2
            rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, hx, ← h2, hs]; simp
          · intro hno
            by_cases hne : (D.adjWires ν).Nonempty
            · obtain ⟨w₀, hw₀⟩ := hne
              have h2 := hl.2 ⟨w₀, hw₀⟩
              simp only [hodd, ↓reduceIte, one_mul] at h2
              rw [h2]
              have h0 := hno w₀ hw₀
              rw [D.hasOppSupport_Z hZ, hasXSupport_iff_ne_zero, hx] at h0; simpa using h0
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              exact Finset.sum_eq_zero fun q _ ↦
                (Finset.notMem_empty q.1 (Finset.mem_of_subset hne.subset q.2)).elim
        · rw [heven]
          by_cases hne : (D.adjWires ν).Nonempty
          · obtain ⟨w₀, hw₀⟩ := hne
            have h2 := hl.2 ⟨w₀, hw₀⟩
            simpa [hnotOdd] using h2
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact Finset.sum_eq_zero fun q _ ↦
              (Finset.notMem_empty q.1 (Finset.mem_of_subset hne.subset q.2)).elim
      · have hl := (hmemX ν hX _).mp (hloc ν)
        have heven : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
            (∑ e : {e // e ∈ D.adjWires ν}, (v e.1).1) = 0 := by
          have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
              (D.adjWires ν).filter (fun e ↦ (v e).1 ≠ 0) := by
            ext e; simp [D.hasSameSupport_X hX, hasXSupport_iff_ne_zero, hx]
          rw [hf, card_filter_ne_zero_even_iff,
            ← Finset.sum_coe_sort (D.adjWires ν) (fun e ↦ (v e).1)]
        refine ⟨fun hodd ↦ ?_, fun hnotOdd ↦ ?_⟩
        · rw [heven]
          constructor
          · intro hs e he
            have h2 := hl.2 ⟨e, he⟩
            simp only [hodd, ↓reduceIte, one_mul] at h2
            rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, hz, ← h2, hs]; simp
          · intro hno
            by_cases hne : (D.adjWires ν).Nonempty
            · obtain ⟨w₀, hw₀⟩ := hne
              have h2 := hl.2 ⟨w₀, hw₀⟩
              simp only [hodd, ↓reduceIte, one_mul] at h2
              rw [h2]
              have h0 := hno w₀ hw₀
              rw [D.hasOppSupport_X hX, hasZSupport_iff_ne_zero, hz] at h0; simpa using h0
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              exact Finset.sum_eq_zero fun q _ ↦
                (Finset.notMem_empty q.1 (Finset.mem_of_subset hne.subset q.2)).elim
        · rw [heven]
          by_cases hne : (D.adjWires ν).Nonempty
          · obtain ⟨w₀, hw₀⟩ := hne
            have h2 := hl.2 ⟨w₀, hw₀⟩
            simpa [hnotOdd] using h2
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact Finset.sum_eq_zero fun q _ ↦
              (Finset.notMem_empty q.1 (Finset.mem_of_subset hne.subset q.2)).elim

/-- **Symplectic reduction for Clifford ZX-diagrams**: `D.boundaryWebSubspace` is Lagrangian
(`Bᗮ = B`) under `PauliOp.symplecticBilin`. -/
theorem boundaryWebSubspace_orthogonal_eq (D : ZXDiagram.{u} n m) (hC : D.IsClifford) :
    PauliOp.symplecticBilin.orthogonal D.boundaryWebSubspace = D.boundaryWebSubspace := by
  classical
  let IntPort := Σ ν : D.Node, {e : D.Wire // e ∈ D.adjWires ν}
  let BdyPort := Fin n ⊕ Fin m
  let Port := IntPort ⊕ BdyPort
  let wireOf : Port → D.Wire := Sum.elim (fun p ↦ p.2.1) (Sum.elim D.inputs D.outputs)
  let ι_wire : (D.Wire → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Port → ZMod 2 × ZMod 2) :=
    { toFun := fun v p ↦ v (wireOf p)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let M : Submodule (ZMod 2) (Port → ZMod 2 × ZMod 2) := LinearMap.range ι_wire
  let L_int : Submodule (ZMod 2) (IntPort → ZMod 2 × ZMod 2) :=
    { carrier := {u | ∀ ν : D.Node, (fun e ↦ u ⟨ν, e⟩) ∈ D.localCliffordSubspace ν}
      zero_mem' := fun ν ↦ (D.localCliffordSubspace ν).zero_mem
      add_mem' := fun hu hv ν ↦ (D.localCliffordSubspace ν).add_mem (hu ν) (hv ν)
      smul_mem' := fun c _ hu ν ↦ (D.localCliffordSubspace ν).smul_mem c (hu ν) }
  let projInt : (Port → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (IntPort → ZMod 2 × ZMod 2) :=
    { toFun := fun p q ↦ p (.inl q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let K : Submodule (ZMod 2) (Port → ZMod 2 × ZMod 2) := L_int.comap projInt
  have hfiber : ∀ e : D.Wire, (Finset.univ.filter fun p : Port ↦ wireOf p = e).card = 2 := by
    intro e
    have hsplit : (Finset.univ.filter fun p : Port ↦ wireOf p = e).card =
        (Finset.univ.filter fun p : IntPort ↦ p.2.1 = e).card +
          ((Finset.univ.filter fun i : Fin n ↦ D.inputs i = e).card +
            (Finset.univ.filter fun j : Fin m ↦ D.outputs j = e).card) := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
        ← Fintype.card_subtype]
      have heq1 : {p : Port // wireOf p = e} ≃
          {p : IntPort // p.2.1 = e} ⊕
            ({i : Fin n // D.inputs i = e} ⊕ {j : Fin m // D.outputs j = e}) :=
        { toFun := fun ⟨p, hp⟩ ↦ match p, hp with
            | .inl q, hq => .inl ⟨q, hq⟩
            | .inr (.inl i), hi => .inr (.inl ⟨i, hi⟩)
            | .inr (.inr j), hj => .inr (.inr ⟨j, hj⟩)
          invFun := fun s ↦ match s with
            | .inl ⟨q, hq⟩ => ⟨.inl q, hq⟩
            | .inr (.inl ⟨i, hi⟩) => ⟨.inr (.inl i), hi⟩
            | .inr (.inr ⟨j, hj⟩) => ⟨.inr (.inr j), hj⟩
          left_inv := fun ⟨p, _⟩ ↦ by rcases p with q | (i | j) <;> rfl
          right_inv := fun s ↦ by rcases s with q | (i | j) <;> rfl }
      rw [Fintype.card_congr heq1, Fintype.card_sum, Fintype.card_sum]
    have hInt : (Finset.univ.filter fun p : IntPort ↦ p.2.1 = e).card =
        (Finset.univ.filter fun ν : D.Node ↦ D.adj ν e).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨ν, ⟨w, hw⟩⟩, hwe⟩ ↦ ⟨ν, by
            dsimp only at hwe; subst hwe; exact (D.mem_adjWires_iff ν w).mp hw⟩
          invFun := fun ⟨ν, hν⟩ ↦ ⟨⟨ν, ⟨e, (D.mem_adjWires_iff ν e).mpr hν⟩⟩, rfl⟩
          left_inv := fun ⟨⟨ν, ⟨w, hw⟩⟩, hwe⟩ ↦ by subst hwe; rfl
          right_inv := fun ⟨ν, _⟩ ↦ rfl }
    have hIn : (Finset.univ.filter fun i : Fin n ↦ D.inputs i = e).card =
        if e ∈ Set.range D.inputs then 1 else 0 := by
      by_cases h : e ∈ Set.range D.inputs
      · obtain ⟨i₀, hi₀⟩ := h
        have hf : (Finset.univ.filter fun i : Fin n ↦ D.inputs i = e) = {i₀} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hi ↦ D.inputs.injective (hi.trans hi₀.symm), fun hi ↦ hi ▸ hi₀⟩
        rw [hf, Finset.card_singleton, ite_eq_left ⟨i₀, hi₀⟩]
      · have hf : (Finset.univ.filter fun i : Fin n ↦ D.inputs i = e) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; exact fun hi ↦ h ⟨i, hi⟩
        rw [hf, Finset.card_empty, ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
    have hOut : (Finset.univ.filter fun j : Fin m ↦ D.outputs j = e).card =
        if e ∈ Set.range D.outputs then 1 else 0 := by
      by_cases h : e ∈ Set.range D.outputs
      · obtain ⟨j₀, hj₀⟩ := h
        have hf : (Finset.univ.filter fun j : Fin m ↦ D.outputs j = e) = {j₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj ↦ D.outputs.injective (hj.trans hj₀.symm), fun hj ↦ hj ▸ hj₀⟩
        rw [hf, Finset.card_singleton, ite_eq_left ⟨j₀, hj₀⟩]
      · have hf : (Finset.univ.filter fun j : Fin m ↦ D.outputs j = e) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; exact fun hj ↦ h ⟨j, hj⟩
        rw [hf, Finset.card_empty, ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
    rw [hsplit, hInt, hIn, hOut, ← add_assoc]
    exact D.wire_endpoints e
  have hM_iso : M ≤ PauliOp.symplecticBilin.orthogonal M := by
    rintro _ ⟨v, rfl⟩ _ ⟨u, rfl⟩
    rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def]
    have hgroup : (∑ p : Port,
          ((ι_wire u p).1 * (ι_wire v p).2 + (ι_wire u p).2 * (ι_wire v p).1)) =
        ∑ e : D.Wire, ∑ _p ∈ Finset.univ.filter (fun p : Port ↦ wireOf p = e),
          ((u e).1 * (v e).2 + (u e).2 * (v e).1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := wireOf) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      have hpe : wireOf p = e := (Finset.mem_filter.mp hp).2
      simp [ι_wire, hpe]
    rw [hgroup]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Finset.sum_const, hfiber e, nsmul_eq_mul]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [Nat.cast_ofNat, h2, zero_mul]
  have hM_orth : PauliOp.symplecticBilin.orthogonal M = M := by
    have hinj : Function.Injective ι_wire := fun u v huv ↦ by
      funext e
      have hne : (Finset.univ.filter fun p : Port ↦ wireOf p = e).Nonempty :=
        Finset.card_pos.mp (by rw [hfiber e]; omega)
      obtain ⟨p, hp⟩ := hne
      have hpe : wireOf p = e := (Finset.mem_filter.mp hp).2
      have := congrFun huv p
      simpa [ι_wire, hpe] using this
    have hcardPort : Fintype.card Port = 2 * Fintype.card D.Wire := by
      calc
        Fintype.card Port = (Finset.univ : Finset Port).card := rfl
        _ = ∑ e : D.Wire, (Finset.univ.filter fun p : Port ↦ wireOf p = e).card := by
            rw [← Finset.card_eq_sum_card_fiberwise (f := wireOf) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
        _ = ∑ _e : D.Wire, 2 := Finset.sum_congr rfl fun e _ ↦ hfiber e
        _ = 2 * Fintype.card D.Wire := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    symm
    refine Submodule.eq_of_le_of_finrank_eq hM_iso ?_
    have hfrM : Module.finrank (ZMod 2) M = 2 * Fintype.card D.Wire := by
      rw [(LinearEquiv.ofInjective ι_wire hinj).finrank_eq.symm, finrank_symplecticSpace]
    rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin,
      finrank_symplecticSpace, hcardPort, hfrM]
    omega
  have hLint_orth : PauliOp.symplecticBilin.orthogonal L_int = L_int := by
    ext v
    constructor
    · intro hv ν
      rw [← D.localCliffordSubspace_orthogonal_eq ν]
      intro u hu
      let U : IntPort → ZMod 2 × ZMod 2 := fun p ↦ if h : p.1 = ν then u ⟨p.2.1, h ▸ p.2.2⟩ else 0
      have hU : U ∈ L_int := fun ν' ↦ by
        by_cases h' : ν' = ν
        · subst h'; simpa [U] using hu
        · have hz : (fun e : {e // e ∈ D.adjWires ν'} ↦ U ⟨ν', e⟩) = 0 := by
            funext e; simp [U, h']
          rw [hz]; exact (D.localCliffordSubspace ν').zero_mem
      have h0 := hv U hU
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Fintype.sum_sigma] at h0
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def]
      rw [Fintype.sum_eq_single ν] at h0
      · simpa [U] using h0
      · intro ν' hne; exact Finset.sum_eq_zero fun e _ ↦ by simp [U, hne]
    · intro hv u hu
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      have hν := D.localCliffordSubspace_orthogonal_eq ν
      have hv' : (fun e ↦ v ⟨ν, e⟩) ∈
          PauliOp.symplecticBilin.orthogonal (D.localCliffordSubspace ν) := by
        rw [hν]; exact hv ν
      have h0 := hv' (fun e ↦ u ⟨ν, e⟩) (hu ν)
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def] at h0
      exact h0
  have hK_orth : ∀ q : Port → ZMod 2 × ZMod 2,
      q ∈ PauliOp.symplecticBilin.orthogonal K ↔
        (fun r ↦ q (.inl r)) ∈ L_int ∧ (fun b ↦ q (.inr b)) = 0 := by
    intro q
    constructor
    · intro hq
      constructor
      · rw [← hLint_orth]
        intro u hu
        have h := hq (Sum.elim u 0) hu
        rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Fintype.sum_sum_type] at h
        have hzero : (∑ b : BdyPort, (((0 : BdyPort → ZMod 2 × ZMod 2) b).1 * (q (.inr b)).2 +
            ((0 : BdyPort → ZMod 2 × ZMod 2) b).2 * (q (.inr b)).1)) = 0 := by simp
        rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def]
        simpa [hzero] using h
      · funext x
        have htest : ∀ p : ZMod 2 × ZMod 2, (p.1 * (q (.inr x)).2 + p.2 * (q (.inr x)).1) = 0 := by
          intro p
          let b : BdyPort → ZMod 2 × ZMod 2 := fun y ↦ if y = x then p else 0
          have h := hq (Sum.elim 0 b) L_int.zero_mem
          rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Fintype.sum_sum_type] at h
          simp only [Sum.elim_inl, Sum.elim_inr] at h
          have hz0 : (∑ r : IntPort, (((0 : IntPort → ZMod 2 × ZMod 2) r).1 * (q (.inl r)).2 +
              ((0 : IntPort → ZMod 2 × ZMod 2) r).2 * (q (.inl r)).1)) = 0 := by simp
          rw [hz0, zero_add, Fintype.sum_eq_single x] at h
          · simpa [b] using h
          · intro y hy; simp [b, hy]
        have h1 := htest (0, 1)
        have h2 := htest (1, 0)
        ext
        · simpa using h1
        · simpa using h2
    · rintro ⟨hqI, hqB⟩ p hp
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Fintype.sum_sum_type]
      have h1 : (∑ r : IntPort, ((p (.inl r)).1 * (q (.inl r)).2 +
          (p (.inl r)).2 * (q (.inl r)).1)) = 0 := by
        have hqI' : (fun r ↦ q (.inl r)) ∈ PauliOp.symplecticBilin.orthogonal L_int := by
          rw [hLint_orth]; exact hqI
        have h0 := hqI' (fun r ↦ p (.inl r)) hp
        rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def] at h0
        exact h0
      have h2 : (∑ b : BdyPort, ((p (.inr b)).1 * (q (.inr b)).2 +
          (p (.inr b)).2 * (q (.inr b)).1)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          have hb : q (.inr b) = 0 := congrFun hqB b
          simp [hb]
      rw [h1, h2, add_zero]
  have hB_iff : ∀ b : BdyPort → ZMod 2 × ZMod 2,
      b ∈ D.boundaryWebSubspace ↔ ∃ p ∈ K ⊓ M, (fun x ↦ p (.inr x)) = b := by
    intro b
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨ι_wire v, ⟨?_, ⟨v, rfl⟩⟩, ?_⟩
      · exact (D.mem_webSubspace_iff_forall_localClifford hC v).mp hv
      · ext (i | j) <;> rfl
    · rintro ⟨p, ⟨hpK, ⟨v, rfl⟩⟩, rfl⟩
      refine ⟨v, (D.mem_webSubspace_iff_forall_localClifford hC v).mpr hpK, ?_⟩
      ext (i | j) <;> rfl
  ext b
  constructor
  · intro hb
    let q : Port → ZMod 2 × ZMod 2 := Sum.elim 0 b
    have hq : q ∈ PauliOp.symplecticBilin.orthogonal (K ⊓ M) := by
      intro p hp
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Fintype.sum_sum_type]
      have h1 : (∑ r : IntPort, ((p (.inl r)).1 * (q (.inl r)).2 +
          (p (.inl r)).2 * (q (.inl r)).1)) = 0 := by simp [q]
      have h2 : (∑ x : BdyPort, ((p (.inr x)).1 * (q (.inr x)).2 +
          (p (.inr x)).2 * (q (.inr x)).1)) = 0 := by
        have hpB : (fun x ↦ p (.inr x)) ∈ D.boundaryWebSubspace := (hB_iff _).mpr ⟨p, hp, rfl⟩
        have h0 := hb (fun x ↦ p (.inr x)) hpB
        rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def] at h0
        simp only [q, Sum.elim_inr]
        exact h0
      rw [h1, h2, add_zero]
    rw [symplecticBilin_orthogonal_inf, hM_orth] at hq
    rcases Submodule.mem_sup.mp hq with ⟨u, huK, p, hpM, hup⟩
    obtain ⟨huI, huB⟩ := (hK_orth u).mp huK
    have hpK : p ∈ K := by
      have hEq : (fun r ↦ p (.inl r)) = (fun r ↦ u (.inl r)) := by
        funext r
        have hr : u (.inl r) + p (.inl r) = 0 := congrFun hup (.inl r)
        ext
        · have h1 := congrArg Prod.fst hr
          simp only [Prod.fst_add, Prod.fst_zero] at h1
          calc
            (p (.inl r)).1 = (u (.inl r)).1 + ((u (.inl r)).1 + (p (.inl r)).1) := by
              rw [← add_assoc, zmod2_add_self, zero_add]
            _ = (u (.inl r)).1 := by rw [h1, add_zero]
        · have h2 := congrArg Prod.snd hr
          simp only [Prod.snd_add, Prod.snd_zero] at h2
          calc
            (p (.inl r)).2 = (u (.inl r)).2 + ((u (.inl r)).2 + (p (.inl r)).2) := by
              rw [← add_assoc, zmod2_add_self, zero_add]
            _ = (u (.inl r)).2 := by rw [h2, add_zero]
      change (fun r ↦ p (.inl r)) ∈ L_int
      rw [hEq]; exact huI
    have hpB : (fun x ↦ p (.inr x)) = b := by
      funext x
      have hx : u (.inr x) + p (.inr x) = b x := congrFun hup (.inr x)
      have hux : u (.inr x) = 0 := congrFun huB x
      simpa [hux] using hx
    exact (hB_iff b).mpr ⟨p, ⟨hpK, hpM⟩, hpB⟩
  · intro hb a ha
    obtain ⟨p, ⟨hpK, hpM⟩, rfl⟩ := (hB_iff a).mp ha
    obtain ⟨q, ⟨hqK, hqM⟩, rfl⟩ := (hB_iff b).mp hb
    have hM0 : PauliOp.symplecticInner p q = 0 := by
      have hqM' : q ∈ PauliOp.symplecticBilin.orthogonal M := by rw [hM_orth]; exact hqM
      have h0 := hqM' p hpM
      rwa [PauliOp.symplecticBilin_apply] at h0
    have hI0 : PauliOp.symplecticInner (fun r ↦ p (.inl r)) (fun r ↦ q (.inl r)) = 0 := by
      have hqI' : (fun r ↦ q (.inl r)) ∈ PauliOp.symplecticBilin.orthogonal L_int := by
        rw [hLint_orth]; exact hqK
      have h0 := hqI' (fun r ↦ p (.inl r)) hpK
      rwa [PauliOp.symplecticBilin_apply] at h0
    rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def]
    rw [PauliOp.symplecticInner_def, Fintype.sum_sum_type] at hM0
    rw [PauliOp.symplecticInner_def] at hI0
    rw [hI0, zero_add] at hM0
    exact hM0

/-- The boundary Pauli web subspace of any Clifford ZX-diagram has `ZMod 2`-dimension `n + m`. -/
theorem finrank_boundaryWebSubspace (D : ZXDiagram.{u} n m) (hC : D.IsClifford) :
    Module.finrank (ZMod 2) D.boundaryWebSubspace = n + m := by
  have h := congrArg (fun S : Submodule (ZMod 2) ((Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) ↦
    Module.finrank (ZMod 2) S) (D.boundaryWebSubspace_orthogonal_eq hC)
  rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin,
    finrank_symplecticSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

end ZXDiagram

end Papers.arxiv_2603_09580
