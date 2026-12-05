module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.StudyDeterminant
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2610_26613.SectorDecomposition

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Sector Commutant and $O(2)$-Invariance of Sector Determinants

Identification $W_{\mathbf{4}} \cong \hat{B}^{\oplus 7}$, the commutant theorem
$\mathrm{End}_K(W_{\mathbf{4}}) \cong M_7(\mathbb{H})$ with Study determinant identity,
sector restrictions $P_{\mathbf{a}}|_{W_{\mathbf{i}}}$ and sector determinants $D_{\mathbf{i}}$,
determinant factorization $\det P_{\mathbf{a}} = D_{\mathbf{1}} D_{\mathbf{3}} D_{\mathbf{4}}$,
and $O(2)$-invariance and polynomiality of sector determinants in $(a_0, x, y)$, proved under
standard Lean axioms.
Source: `sections/03-two-step-pencil.tex` (`arXiv:2610.26613v1`,
Subsection 3.2: `thm:sectors` (d), `prop:sector-invariants`). Source discrepancies: None.
-/

public section

open scoped InnerProductSpace Matrix Quaternion TensorProduct
open DivisionOctonionReal
open TauCeti
open TauCeti.DivisionOctonionReal hiding stabPair

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

private lemma inner_qBasis_inv (i j : Fin 4) :
    ⟪qBasis i, qBasis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [qBasis_def, qi_def, qj_def, qk_def]

private lemma inner_qImagBasis_inv (i j : Fin 3) :
    ⟪qImagBasis i, qImagBasis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [qImagBasis_def, qi_def, qj_def, qk_def]

private lemma inner_orth_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : Submodule ℝ E} (h : S ≤ Tᗮ) {x y : E} (hx : x ∈ S) (hy : y ∈ T) :
    ⟪x, y⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact (Submodule.mem_orthogonal T x).mp (h hx) y hy

private def qBasisUnitary_inv (c : Fin 4) : unitary ℍ[ℝ] :=
  ⟨qBasis c, by rw [Unitary.mem_iff]; fin_cases c <;>
    exact ⟨by ext <;> simp [qBasis_def, qi_def, qj_def, qk_def],
      by ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]⟩⟩

/-! ### Four-sector identification $W_{\mathbf{4}} \cong \hat{B}^{\oplus 7}$ and commutant
$\mathrm{End}_K(W_{\mathbf{4}}) \cong M_7(\mathbb{H})$ (`thm:sectors` (d)) -/

section FourSectorCommutant
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V

private noncomputable def hatBToV_inv (ι : V ≃ₗᵢ[ℝ] Im𝕆) (u v : 𝕆) : hatB u v →ₗ[ℝ] V where
  toFun ξ := ι.symm ⟨ξ.1, hatB_le_imaginary u v ξ.2⟩
  map_add' _ _ := by simp [← map_add]
  map_smul' _ _ := by simp [← map_smul]

private lemma g2ActV_hatBToV_inv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (k : stabPair u v) (ξ : hatB u v) :
    g2ActV ι k.1 (hatBToV_inv ι u v ξ) = hatBToV_inv ι u v (hatBAct k ξ) :=
  ι.injective (Subtype.ext (by simp [hatBToV_inv, DivisionOctonionReal.imaginaryIsometry_apply]))

/-- Each imaginary quaternion basis element embeds into $\hat{A} = \mathrm{span}\{u, v, uv\}$. -/
theorem quatEmbed_qImagBasis_mem_hatA {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (j : Fin 3) :
    quatEmbed huv (qImagBasis j) ∈ hatA u v := by
  rw [hatA_def]; fin_cases j
  · exact Submodule.subset_span (by simp [qImagBasis_def, qi_def, quatEmbed_apply])
  · exact Submodule.subset_span (by simp [qImagBasis_def, qj_def, quatEmbed_apply])
  · exact Submodule.subset_span (by simp [qImagBasis_def, qk_def, quatEmbed_apply])

private noncomputable def hatRhoA (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (j : Fin 3) : subA ι u v :=
  ⟨ι.symm ⟨quatEmbed huv (qImagBasis j),
    ((hatA_eq_quatH_inf_imaginary huv ▸ quatEmbed_qImagBasis_mem_hatA huv j).2)⟩, by
    rw [mem_subA_iff, LinearIsometryEquiv.apply_symm_apply]
    exact quatEmbed_qImagBasis_mem_hatA huv j⟩

private noncomputable def sectorW4FromFin7 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) : (Fin 7 → hatB u v) →ₗ[ℝ] sectorW4 ι u v where
  toFun f :=
    ⟨(∑ i : Fin 4, quatEmbed huv (qBasis i) ⊗ₜ[ℝ] hatBToV_inv ι u v (f (Fin.castAdd 3 i))) +
      (∑ j : Fin 3, (f (Fin.natAdd 4 j)).1 ⊗ₜ[ℝ] (hatRhoA ι huv j).1),
      (sectorW4_def ι u v).symm ▸ Submodule.add_mem_sup
        (Submodule.sum_mem _ fun i _ ↦ tmul_mem_subHB ι
          (quatEmbed_mem_quatH huv _) (by simp [hatBToV_inv, (f _).2]))
        (Submodule.sum_mem _ fun j _ ↦ tmul_mem_subBA ι
          (f (Fin.natAdd 4 j)).2 (hatRhoA ι huv j).2)⟩
  map_add' _ _ := Subtype.ext <| by
    simp only [Pi.add_apply, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul,
      Submodule.coe_add, Finset.sum_add_distrib]; abel
  map_smul' _ _ := Subtype.ext <| by
    simp only [Pi.smul_apply, map_smul, TensorProduct.tmul_smul, SetLike.val_smul,
      TensorProduct.smul_tmul', RingHom.id_apply, smul_add, Finset.smul_sum]

private lemma sectorW4FromFin7_injective (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) : Function.Injective (sectorW4FromFin7 ι huv) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  set sHB := ∑ i : Fin 4, quatEmbed huv (qBasis i) ⊗ₜ[ℝ] hatBToV_inv ι u v (f (Fin.castAdd 3 i))
  set sBA := ∑ j : Fin 3, (f (Fin.natAdd 4 j)).1 ⊗ₜ[ℝ] (hatRhoA ι huv j).1
  have hval : sHB + sBA = 0 := congrArg Subtype.val hf
  have h1 : sHB ∈ subHB ι u v := Submodule.sum_mem _ fun i _ ↦ tmul_mem_subHB ι
    (quatEmbed_mem_quatH huv _) (by simp [hatBToV_inv, (f _).2])
  have h2 : sBA ∈ subBA ι u v :=
    Submodule.sum_mem _ fun j _ ↦ tmul_mem_subBA ι (f _).2 (hatRhoA ι huv j).2
  have hHB0 : sHB = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
    have h := congrArg (⟪sHB, ·⟫_ℝ) hval
    simp only [inner_add_right, inner_orth_inv (subHB_le_orthogonal_subBA ι u v) h1 h2,
      add_zero, inner_zero_right] at h; exact h
  have hBA0 : sBA = 0 := by rw [hHB0, zero_add] at hval; exact hval
  funext k; apply Subtype.ext; by_cases hk : k.1 < 4
  · let i : Fin 4 := ⟨k.1, hk⟩; rw [show k = Fin.castAdd 3 i from Fin.ext rfl]
    have h := congrArg (⟪·, quatEmbed huv (qBasis i) ⊗ₜ[ℝ]
      hatBToV_inv ι u v (f (Fin.castAdd 3 i))⟫_ℝ) hHB0
    simp only [sHB, sum_inner, inner_zero_left, TensorProduct.inner_tmul, quatEmbed_inner,
      inner_qBasis_inv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h
    simpa [hatBToV_inv] using
      congrArg (fun x : V ↦ (ι x).1) ((inner_self_eq_zero (𝕜 := ℝ)).mp h)
  · let j : Fin 3 := ⟨k.1 - 4, by omega⟩
    rw [show k = Fin.natAdd 4 j from Fin.ext (by simp [j]; omega)]
    have h := congrArg (⟪·, (f (Fin.natAdd 4 j)).1 ⊗ₜ[ℝ] (hatRhoA ι huv j).1⟫_ℝ) hBA0
    have hA (a b : Fin 3) :
        ⟪(hatRhoA ι huv a).1, (hatRhoA ι huv b).1⟫_ℝ = if a = b then 1 else 0 := by
      rw [hatRhoA, hatRhoA, ι.symm.inner_map_map]
      change ⟪quatEmbed huv (qImagBasis a), quatEmbed huv (qImagBasis b)⟫_ℝ = _
      rw [quatEmbed_inner, inner_qImagBasis_inv]
    simp only [sBA, sum_inner, inner_zero_left, TensorProduct.inner_tmul, hA,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp h

/-- Canonical $K$-equivariant isomorphism $W_{\mathbf{4}} \simeq_{\mathbb{R}} \hat{B}^{\oplus 7}$
(`thm:sectors` (d)). -/
noncomputable def sectorW4Equiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    sectorW4 ι u v ≃ₗ[ℝ] (Fin 7 → hatB u v) := by
  have := finiteDimensional_of_iso ι
  exact (LinearEquiv.ofBijective (sectorW4FromFin7 ι huv) ⟨sectorW4FromFin7_injective ι huv,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_pi_fintype, finrank_sectorW4 ι huv]; simp [finrank_hatB huv])).mp
      (sectorW4FromFin7_injective ι huv)⟩).symm

/-- Inverse evaluation of `sectorW4Equiv`. -/
theorem sectorW4Equiv_symm_apply (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (f : Fin 7 → hatB u v) :
    ((sectorW4Equiv ι huv).symm f : W) =
      (∑ i : Fin 4, quatEmbed huv (qBasis i) ⊗ₜ[ℝ]
        ι.symm ⟨(f (Fin.castAdd 3 i)).1, hatB_le_imaginary u v (f _).2⟩) +
      (∑ j : Fin 3, (f (Fin.natAdd 4 j)).1 ⊗ₜ[ℝ]
        ι.symm ⟨quatEmbed huv (qImagBasis j),
          (by have h := quatEmbed_qImagBasis_mem_hatA huv j
              rw [hatA_eq_quatH_inf_imaginary huv] at h; exact h.2)⟩) := by rfl

/-- $K$-equivariance of `sectorW4Equiv`: $K$ acts diagonally via `hatBAct` on each of the $7$
slots of $\hat{B}^{\oplus 7}$. -/
theorem sectorW4Equiv_g2Act (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (k : stabPair u v) (w : sectorW4 ι u v) :
    sectorW4Equiv ι huv ⟨g2Act ι k.1 w.1,
      g2Act_mapsTo_sectorW4 ι huv (stabPair_le_planeStab k.2) w.1 w.2⟩ =
      fun i ↦ hatBAct k (sectorW4Equiv ι huv w i) := by
  apply (sectorW4Equiv ι huv).symm.injective; rw [LinearEquiv.symm_apply_apply]; apply Subtype.ext
  change g2Act ι k.1 w.1 = _; set f := sectorW4Equiv ι huv w
  have hw : w.1 = ((sectorW4Equiv ι huv).symm f : W) :=
    congrArg Subtype.val ((sectorW4Equiv ι huv).symm_apply_apply w).symm
  rw [hw, sectorW4Equiv_symm_apply, sectorW4Equiv_symm_apply, map_add, map_sum, map_sum]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfix : k.1 (quatEmbed huv (qBasis i)) = quatEmbed huv (qBasis i) :=
      stabPair_fix_quatH k.2 (quatEmbed_mem_quatH huv _)
    rw [g2Act_tmul, hfix]; exact congrArg _ (g2ActV_hatBToV_inv ι k (f (Fin.castAdd 3 i)))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [g2Act_tmul, hatBAct_apply_coe]; congr 1
    exact ι.injective <| Subtype.ext <| by
      rw [coe_apply_g2ActV, LinearIsometryEquiv.apply_symm_apply]; dsimp only
      exact stabPair_fix_quatH k.2 (quatEmbed_mem_quatH huv _)

/-- Quaternionic row-vector isomorphism $W_{\mathbf{4}} \simeq_{\mathbb{R}} \mathbb{H}^7$
associated to a Cayley--Dickson triple $(u, v, \ell)$. -/
noncomputable def sectorW4QuatEquiv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) : sectorW4 ι u v ≃ₗ[ℝ] (Fin 7 → ℍ[ℝ]) :=
  (sectorW4Equiv ι ht.isOrthonormalImagPair).trans
    (LinearEquiv.piCongrRight fun _ ↦ hatBEquivQuat ht)

private lemma sectorW4QuatEquiv_tripleSp1 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (q : unitary ℍ[ℝ]) (w : sectorW4 ι u v)
    (hw : g2Act ι (tripleSp1 ht q).1 w.1 ∈ sectorW4 ι u v) (i : Fin 7) :
    sectorW4QuatEquiv ι ht ⟨g2Act ι (tripleSp1 ht q).1 w.1, hw⟩ i =
      q.1 * sectorW4QuatEquiv ι ht w i := by
  simp only [sectorW4QuatEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  have h := congrFun (sectorW4Equiv_g2Act ι ht.isOrthonormalImagPair (tripleSp1 ht q) w) i
  rw [show (⟨g2Act ι (tripleSp1 ht q).1 w.1, hw⟩ : sectorW4 ι u v) =
    ⟨g2Act ι (tripleSp1 ht q).1 w.1, g2Act_mapsTo_sectorW4 ι ht.isOrthonormalImagPair
      (stabPair_le_planeStab (tripleSp1 ht q).2) w.1 w.2⟩ from rfl, h, hatBEquivQuat_tripleSp1]

/-- Commutant theorem $\mathrm{End}_K(W_{\mathbf{4}}) \cong M_7(\mathbb{H})$ (`thm:sectors` (d)):
an $\mathbb{R}$-linear endomorphism of $W_{\mathbf{4}}$ commutes with $K$ iff it acts on row
vectors in $\mathbb{H}^7$ from the right by a unique matrix $M \in M_7(\mathbb{H})$. -/
theorem commutant_sectorW4_iff (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (T : Module.End ℝ (sectorW4 ι u v)) :
    (∀ (k : stabPair u v) (w : sectorW4 ι u v),
      g2Act ι k.1 (T w).1 = (T ⟨g2Act ι k.1 w.1,
        g2Act_mapsTo_sectorW4 ι ht.isOrthonormalImagPair (stabPair_le_planeStab k.2)
          w.1 w.2⟩).1) ↔
    ∃! M : Matrix (Fin 7) (Fin 7) ℍ[ℝ],
      ∀ w : sectorW4 ι u v,
        sectorW4QuatEquiv ι ht (T w) =
          Matrix.quatRowRightMulLinearMap M (sectorW4QuatEquiv ι ht w) := by
  have huv := ht.isOrthonormalImagPair; let e := sectorW4QuatEquiv ι ht
  let T' : Module.End ℝ (Fin 7 → ℍ[ℝ]) := e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
  have hT'_eq (w : sectorW4 ι u v) : e (T w) = T' (e w) := by simp [T']
  have hmem (k : stabPair u v) (w : sectorW4 ι u v) : g2Act ι k.1 w.1 ∈ sectorW4 ι u v :=
    g2Act_mapsTo_sectorW4 ι huv (stabPair_le_planeStab k.2) w.1 w.2
  constructor
  · intro hcomm
    have hunit (q : unitary ℍ[ℝ]) (s : Fin 7 → ℍ[ℝ]) (j : Fin 7) :
        T' (fun i ↦ q.1 * s i) j = q.1 * T' s j := by
      let k := tripleSp1 ht q; set w := e.symm s
      have hs : (fun i ↦ q.1 * s i) = e ⟨g2Act ι k.1 w.1, hmem k w⟩ := funext fun i ↦ by
        rw [sectorW4QuatEquiv_tripleSp1 ι ht q w (hmem k w) i]; simp [w, e]
      rw [hs, show T' (e ⟨g2Act ι k.1 w.1, hmem k w⟩) = e (T ⟨g2Act ι k.1 w.1, hmem k w⟩) from
          (hT'_eq _).symm, show T' s = e (T w) by simp [T', w],
        show T ⟨g2Act ι k.1 w.1, hmem k w⟩ = ⟨g2Act ι k.1 (T w).1, hmem k (T w)⟩ from
          Subtype.ext (hcomm k w).symm, sectorW4QuatEquiv_tripleSp1 ι ht q (T w) (hmem k (T w)) j]
    have hleft (r : ℍ[ℝ]) (s : Fin 7 → ℍ[ℝ]) (j : Fin 7) :
        T' (fun i ↦ r * s i) j = r * T' s j := by
      have hr : r = r.re • qBasis 0 + r.imI • qBasis 1 + r.imJ • qBasis 2 + r.imK • qBasis 3 := by
        ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]
      have hfun : (fun i ↦ r * s i) =
          r.re • (fun i ↦ (qBasisUnitary_inv 0).1 * s i) +
          r.imI • (fun i ↦ (qBasisUnitary_inv 1).1 * s i) +
          r.imJ • (fun i ↦ (qBasisUnitary_inv 2).1 * s i) +
          r.imK • (fun i ↦ (qBasisUnitary_inv 3).1 * s i) := funext fun i ↦ by
        conv_lhs => rw [hr]
        simp [qBasisUnitary_inv, add_mul]
      rw [hfun, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, hunit (qBasisUnitary_inv 0) s j,
        hunit (qBasisUnitary_inv 1) s j, hunit (qBasisUnitary_inv 2) s j,
        hunit (qBasisUnitary_inv 3) s j]
      conv_rhs => rw [hr]
      simp [qBasisUnitary_inv, add_mul]
    let M : Matrix (Fin 7) (Fin 7) ℍ[ℝ] := Matrix.of fun i j ↦ T' (Pi.single i (1 : ℍ[ℝ])) j
    refine ⟨M, fun w ↦ funext fun j ↦ ?_, fun N hN ↦ Matrix.ext fun i j ↦ ?_⟩
    · rw [hT'_eq, Matrix.quatRowRightMulLinearMap_apply]; set s := e w
      have hdec : s = ∑ i : Fin 7, (fun k ↦ s i * (Pi.single i (1 : ℍ[ℝ]) : Fin 7 → ℍ[ℝ]) k) :=
        funext fun k ↦ by rw [Finset.sum_apply]; simp [Pi.single_apply]
      conv_lhs => rw [hdec]
      simp only [map_sum, Finset.sum_apply, hleft, M, Matrix.of_apply]
    · have h := congrFun (hN (e.symm (Pi.single i (1 : ℍ[ℝ])))) j
      rw [hT'_eq, e.apply_symm_apply, Matrix.quatRowRightMulLinearMap_apply] at h
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h
      exact h.symm
  · rintro ⟨M, hM, _⟩ k w
    obtain ⟨q, rfl⟩ := (tripleSp1 ht).surjective k
    exact congrArg Subtype.val <| e.injective <| funext fun j ↦ by
      change e ⟨g2Act ι (tripleSp1 ht q).1 (T w).1, hmem _ (T w)⟩ j =
        e (T ⟨g2Act ι (tripleSp1 ht q).1 w.1, hmem _ w⟩) j
      rw [sectorW4QuatEquiv_tripleSp1 ι ht q (T w) (hmem _ (T w)) j, hM, hM,
        Matrix.quatRowRightMulLinearMap_apply, Matrix.quatRowRightMulLinearMap_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [sectorW4QuatEquiv_tripleSp1 ι ht q w (hmem _ w) i, mul_assoc]

/-- Determinant of a $K$-equivariant endomorphism of $W_{\mathbf{4}}$ represented by
$M \in M_7(\mathbb{H})$ equals $(\det_{\mathrm{Study}} M)^2$. -/
theorem det_sectorW4_eq_sq_studyDet (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) (T : Module.End ℝ (sectorW4 ι u v))
    (M : Matrix (Fin 7) (Fin 7) ℍ[ℝ])
    (hM : ∀ w : sectorW4 ι u v,
      sectorW4QuatEquiv ι ht (T w) =
        Matrix.quatRowRightMulLinearMap M (sectorW4QuatEquiv ι ht w)) :
    LinearMap.det T = M.studyDet ^ 2 := by
  let e := sectorW4QuatEquiv ι ht
  have hconj : Matrix.quatRowRightMulLinearMap M = e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro s; simp [e, hM]
  rw [← Matrix.det_quatRowRightMulLinearMap M, hconj, LinearMap.det_conj]

end FourSectorCommutant

/-! ### Sector restrictions, $O(2)$-invariance, and polynomiality (`prop:sector-invariants`) -/

section SectorInvariants
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V
variable (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-- Restricted two-step pencil $P_{\mathbf{a}}|_{W_{\mathbf{1}}}$. -/
noncomputable def pencilW1 (u v : 𝕆) (a : Fin 4 → ℝ) : Module.End ℝ (sectorW1 ι u v) :=
  (twoStepPencil ι u v a).restrict (twoStepPencil_mapsTo_sectorW1 ι u v a)
/-- Coercion evaluation of `pencilW1`. -/
@[simp, grind =] theorem pencilW1_apply_coe (u v : 𝕆) (a : Fin 4 → ℝ) (w : sectorW1 ι u v) :
    (pencilW1 ι u v a w : W) = twoStepPencil ι u v a w.1 := (rfl)
/-- Restricted two-step pencil $P_{\mathbf{a}}|_{W_{\mathbf{3}}}$. -/
noncomputable def pencilW3 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    Module.End ℝ (sectorW3 ι u v) :=
  (twoStepPencil ι u v a).restrict (twoStepPencil_mapsTo_sectorW3 ι huv a)
/-- Coercion evaluation of `pencilW3`. -/
@[simp, grind =] theorem pencilW3_apply_coe {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) (w : sectorW3 ι u v) :
    (pencilW3 ι huv a w : W) = twoStepPencil ι u v a w.1 := (rfl)
/-- Restricted two-step pencil $P_{\mathbf{a}}|_{W_{\mathbf{4}}}$. -/
noncomputable def pencilW4 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    Module.End ℝ (sectorW4 ι u v) :=
  (twoStepPencil ι u v a).restrict (twoStepPencil_mapsTo_sectorW4 ι huv a)
/-- Coercion evaluation of `pencilW4`. -/
@[simp, grind =] theorem pencilW4_apply_coe {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) (w : sectorW4 ι u v) :
    (pencilW4 ι huv a w : W) = twoStepPencil ι u v a w.1 := (rfl)
/-- Sector determinant $D_{\mathbf{1}}(\mathbf{a}) = \det(P_{\mathbf{a}}|_{W_{\mathbf{1}}})$. -/
noncomputable def detW1 (u v : 𝕆) (a : Fin 4 → ℝ) : ℝ := LinearMap.det (pencilW1 ι u v a)
/-- Sector determinant $D_{\mathbf{3}}(\mathbf{a}) = \det(P_{\mathbf{a}}|_{W_{\mathbf{3}}})$. -/
noncomputable def detW3 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) : ℝ :=
  LinearMap.det (pencilW3 ι huv a)
/-- Sector determinant $D_{\mathbf{4}}(\mathbf{a}) = \det(P_{\mathbf{a}}|_{W_{\mathbf{4}}})$. -/
noncomputable def detW4 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) : ℝ :=
  LinearMap.det (pencilW4 ι huv a)
/-- Defining formula for `detW1`. -/
theorem detW1_def (u v : 𝕆) (a : Fin 4 → ℝ) :
    detW1 ι u v a = LinearMap.det (pencilW1 ι u v a) := by rfl
/-- Defining formula for `detW3`. -/
theorem detW3_def {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    detW3 ι huv a = LinearMap.det (pencilW3 ι huv a) := by rfl
/-- Defining formula for `detW4`. -/
theorem detW4_def {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    detW4 ι huv a = LinearMap.det (pencilW4 ι huv a) := by rfl
/-- Determinant factorization $\det P_{\mathbf{a}} = D_{\mathbf{1}} D_{\mathbf{3}} D_{\mathbf{4}}$.
-/
theorem det_twoStepPencil_eq_mul {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    LinearMap.det (twoStepPencil ι u v a) = detW1 ι u v a * detW3 ι huv a * detW4 ι huv a := by
  exact det_eq_mul_sectors ι huv (twoStepPencil ι u v a) (twoStepPencil_mapsTo_sectorW1 ι u v a)
    (twoStepPencil_mapsTo_sectorW3 ι huv a) (twoStepPencil_mapsTo_sectorW4 ι huv a)

private lemma det_restrict_o2Act {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {S : Submodule ℝ W}
    (hP : ∀ a : Fin 4 → ℝ, ∀ w ∈ S, twoStepPencil ι u v a w ∈ S)
    (hG : ∀ g ∈ planeStab u v, ∀ w ∈ S, g2Act ι g w ∈ S)
    (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (a : Fin 4 → ℝ) :
    LinearMap.det ((twoStepPencil ι u v (o2Act κ a)).restrict (hP (o2Act κ a))) =
      LinearMap.det ((twoStepPencil ι u v a).restrict (hP a)) := by
  obtain ⟨g, rfl⟩ := planeStabMat_surjective huv κ
  let eg : S ≃ₗ[ℝ] S :=
    { toFun := fun w ↦ ⟨g2Act ι g.1 w.1, hG g.1 g.2 w.1 w.2⟩
      invFun := fun w ↦ ⟨g2Act ι g.1⁻¹ w.1, hG g.1⁻¹ ((planeStab u v).inv_mem g.2) w.1 w.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun _ ↦ Subtype.ext (by simp [g2Act_inv])
      right_inv := fun _ ↦ Subtype.ext (by simp [g2Act_inv]) }
  have hconj : (twoStepPencil ι u v (o2Act (planeStabMat huv g) a)).restrict (hP _) =
      eg.toLinearMap ∘ₗ (twoStepPencil ι u v a).restrict (hP a) ∘ₗ eg.symm.toLinearMap := by
    ext w; exact (LinearMap.congr_fun (g2Act_conj_twoStepPencil ι huv g a) w.1).symm
  rw [hconj, LinearMap.det_conj]

/-- $O(2)$-invariance of $D_{\mathbf{1}}$ (`prop:sector-invariants`). -/
theorem detW1_o2Act {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (a : Fin 4 → ℝ) :
    detW1 ι u v (o2Act κ a) = detW1 ι u v a := by
  exact det_restrict_o2Act ι huv (twoStepPencil_mapsTo_sectorW1 ι u v)
    (fun _ hg ↦ g2Act_mapsTo_sectorW1 ι hg) κ a
/-- $O(2)$-invariance of $D_{\mathbf{3}}$ (`prop:sector-invariants`). -/
theorem detW3_o2Act {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (a : Fin 4 → ℝ) :
    detW3 ι huv (o2Act κ a) = detW3 ι huv a := by
  exact det_restrict_o2Act ι huv (twoStepPencil_mapsTo_sectorW3 ι huv)
    (fun _ hg ↦ g2Act_mapsTo_sectorW3 ι huv hg) κ a
/-- $O(2)$-invariance of $D_{\mathbf{4}}$ (`prop:sector-invariants`). -/
theorem detW4_o2Act {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (a : Fin 4 → ℝ) :
    detW4 ι huv (o2Act κ a) = detW4 ι huv a := by
  exact det_restrict_o2Act ι huv (twoStepPencil_mapsTo_sectorW4 ι huv)
    (fun _ hg ↦ g2Act_mapsTo_sectorW4 ι huv hg) κ a

private lemma exists_poly_of_det_restrict {u v : 𝕆} {S : Submodule ℝ W}
    (hP : ∀ a : Fin 4 → ℝ, ∀ w ∈ S, twoStepPencil ι u v a w ∈ S)
    (hH : ∀ w ∈ S, structureOp ι w ∈ S) (hU : ∀ w ∈ S, octRightMul V u w ∈ S)
    (hV : ∀ w ∈ S, octRightMul V v w ∈ S)
    (hO2 : ∀ (κ : Matrix.orthogonalGroup (Fin 2) ℝ) (a : Fin 4 → ℝ),
      LinearMap.det ((twoStepPencil ι u v (o2Act κ a)).restrict (hP (o2Act κ a))) =
        LinearMap.det ((twoStepPencil ι u v a).restrict (hP a))) :
    ∃ F : MvPolynomial (Fin 3) ℝ, ∀ a : Fin 4 → ℝ,
      LinearMap.det ((twoStepPencil ι u v a).restrict (hP a)) =
        MvPolynomial.eval ![a 0, invX a, invY a] F := by
  classical
  have := finiteDimensional_of_iso ι; let b := Module.finBasis ℝ S
  have hVU : ∀ w ∈ S, (octRightMul V v ∘ₗ octRightMul V u) w ∈ S := fun w hw ↦ hV _ (hU w hw)
  let M (T : Module.End ℝ S) := LinearMap.toMatrix b b T
  let Mpoly : Matrix (Fin (Module.finrank ℝ S)) (Fin (Module.finrank ℝ S))
      (MvPolynomial (Fin 4) ℝ) := Matrix.of fun i j ↦
    MvPolynomial.C (M ((structureOp ι).restrict hH) i j) -
      MvPolynomial.X 0 * MvPolynomial.C (M LinearMap.id i j) -
      MvPolynomial.X 1 * MvPolynomial.C (M ((octRightMul V u).restrict hU) i j) -
      MvPolynomial.X 2 * MvPolynomial.C (M ((octRightMul V v).restrict hV) i j) -
      MvPolynomial.X 3 *
        MvPolynomial.C (M ((octRightMul V v ∘ₗ octRightMul V u).restrict hVU) i j)
  have hP_eval (a : Fin 4 → ℝ) :
      MvPolynomial.eval a Mpoly.det =
        LinearMap.det ((twoStepPencil ι u v a).restrict (hP a)) := by
    rw [← LinearMap.det_toMatrix b, RingHom.map_det (MvPolynomial.eval a) Mpoly]; congr 1; ext i j
    have hres : (twoStepPencil ι u v a).restrict (hP a) =
        (structureOp ι).restrict hH - a 0 • (LinearMap.id : Module.End ℝ S) -
        a 1 • (octRightMul V u).restrict hU - a 2 • (octRightMul V v).restrict hV -
        a 3 • (octRightMul V v ∘ₗ octRightMul V u).restrict hVU := by
      ext w; simp [twoStepPencil_apply]
    rw [hres, map_sub, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
    simp [Mpoly, M]
  let f : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, MvPolynomial.X 2] Mpoly.det
  have hf_eval (a₀ τ υ : ℝ) : MvPolynomial.eval ![a₀, τ, υ] f =
      LinearMap.det ((twoStepPencil ι u v ![a₀, τ, 0, υ]).restrict (hP _)) := by
    rw [← hP_eval, show f = MvPolynomial.eval₂ MvPolynomial.C _ Mpoly.det from
      MvPolynomial.aeval_def .., MvPolynomial.eval_eval₂]
    congr 1; · exact RingHom.ext fun _ ↦ by simp
    · ext i; fin_cases i <;> simp
  let κNeg : Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff']; simp⟩
  let κRefl : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨Matrix.of ![![(-1 : ℝ), 0], ![0, 1]], by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hκNeg (a₀ τ υ : ℝ) : o2Act κNeg ![a₀, τ, 0, υ] = ![a₀, -τ, 0, υ] := by
    ext i; fin_cases i <;> simp [κNeg, Matrix.det_fin_two]
  have hκRefl (a₀ τ υ : ℝ) : o2Act κRefl ![a₀, τ, 0, υ] = ![a₀, -τ, 0, -υ] := by
    ext i; fin_cases i <;> simp [κRefl, Matrix.det_fin_two]
  have hflip (s : Fin 3 → ℝ) (hs : ∀ x : Fin 3 → ℝ,
      MvPolynomial.eval (fun i ↦ s i * x i) f = MvPolynomial.eval x f) :
      ∀ m ∈ f.support, ∏ i : Fin 3, s i ^ m i = 1 := fun m hm ↦ by
    have hinv : MvPolynomial.aeval (fun i ↦ MvPolynomial.C (s i) * MvPolynomial.X i) f = f := by
      apply MvPolynomial.funext; intro x
      rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂, ← hs x,
        show MvPolynomial.eval (fun i ↦ s i * x i) f =
          MvPolynomial.eval₂ (RingHom.id ℝ) (fun i ↦ s i * x i) f from rfl]
      congr 1; · exact RingHom.ext fun _ ↦ by simp
      · ext i; simp
    have hterm (n : Fin 3 →₀ ℕ) :
        MvPolynomial.aeval (fun i ↦ MvPolynomial.C (s i) * MvPolynomial.X i)
          (MvPolynomial.monomial n (f.coeff n)) =
          MvPolynomial.monomial n ((∏ i : Fin 3, s i ^ n i) * f.coeff n) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]; ring
    have h1 : (MvPolynomial.aeval (fun i ↦ MvPolynomial.C (s i) * MvPolynomial.X i) f).coeff m =
        (∏ i : Fin 3, s i ^ m i) * f.coeff m := by
      conv_lhs => rw [f.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      simp_rw [hterm, MvPolynomial.coeff_monomial]; simp [hm]
    rw [hinv] at h1
    exact mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hm) (h1.symm.trans (one_mul _).symm)
  have hev1 (m : Fin 3 →₀ ℕ) (hm : m ∈ f.support) : Even (m 1) := by
    have h := hflip ![1, -1, 1] (fun x ↦ by
      have hx : (fun i ↦ (![1, -1, 1] : Fin 3 → ℝ) i * x i) = ![x 0, -x 1, x 2] := by
        ext i; fin_cases i <;> simp
      have hx' : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
      rw [hx]; conv_rhs => rw [hx']
      rw [hf_eval, hf_eval, ← hκNeg, hO2 κNeg]) m hm
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_pow, one_mul, mul_one] at h
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h
  have hev2 (m : Fin 3 →₀ ℕ) (hm : m ∈ f.support) : Even (m 2) := by
    have h := hflip ![1, 1, -1] (fun x ↦ by
      have hx : (fun i ↦ (![1, 1, -1] : Fin 3 → ℝ) i * x i) = ![x 0, x 1, -x 2] := by
        ext i; fin_cases i <;> simp
      have hx' : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
      rw [hx]; conv_rhs => rw [hx']
      rw [hf_eval, hf_eval]
      have h1 := hO2 κRefl ![x 0, -x 1, 0, x 2]; have h2 := hO2 κNeg ![x 0, x 1, 0, x 2]
      rw [hκRefl, neg_neg] at h1; rw [hκNeg] at h2; exact h1.trans h2) m hm
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_pow, one_mul, mul_one] at h
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h
  let F : MvPolynomial (Fin 3) ℝ := ∑ m ∈ f.support, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm ![m 0, m 1 / 2, m 2 / 2]) (f.coeff m)
  refine ⟨F, fun a ↦ ?_⟩
  have hF_sq (a₀ τ υ : ℝ) :
      MvPolynomial.eval ![a₀, τ ^ 2, υ ^ 2] F = MvPolynomial.eval ![a₀, τ, υ] f := by
    conv_rhs => rw [f.as_sum]
    simp only [F, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.prod_univ_three, Finsupp.equivFunOnFinite_symm_apply_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← pow_mul,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (hev1 m hm)),
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (hev2 m hm))]
  set r := Real.sqrt (invX a)
  have hr2 : r ^ 2 = invX a := Real.sq_sqrt (by rw [invX_def]; positivity)
  by_cases hr0 : r = 0
  · have hX0 : invX a = 0 := by rw [← hr2, hr0]; ring
    have ha1 : a 1 = 0 :=
      sq_eq_zero_iff.mp (by rw [invX_def] at hX0; nlinarith [sq_nonneg (a 2)])
    have ha2 : a 2 = 0 :=
      sq_eq_zero_iff.mp (by rw [invX_def] at hX0; nlinarith [sq_nonneg (a 1)])
    have ha : a = ![a 0, 0, 0, a 3] := by ext i; fin_cases i <;> simp [ha1, ha2]
    rw [ha, ← hf_eval, ← hF_sq]; simp [invX_def, invY_def]
  · have hcs : (a 1 / r) ^ 2 + (a 2 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← invX_def, ← hr2, div_self (pow_ne_zero 2 hr0)]
    let κ : Matrix.orthogonalGroup (Fin 2) ℝ :=
      ⟨Matrix.of ![![a 1 / r, a 2 / r], ![-(a 2 / r), a 1 / r]], by
        rw [Matrix.mem_orthogonalGroup_iff']; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith⟩
    have hdet : κ.1.det = 1 := by
      simp only [κ, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith
    have ho2 : o2Act κ a = ![a 0, r, 0, a 3] := by
      ext i; fin_cases i
      · simp
      · change o2Act κ a 1 = r
        simp only [o2Act_one, κ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hr0]; rw [show a 1 ^ 2 + a 2 ^ 2 = invX a from (invX_def a).symm, ← hr2]
      · change o2Act κ a 2 = 0
        simp only [o2Act_two, κ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · simp [hdet]
    rw [← hO2 κ a, ho2, ← hf_eval, ← hF_sq, hr2, ← invY_def]

/-- Polynomiality of $D_{\mathbf{1}}$ in $(a_0, x, y)$ (`prop:sector-invariants`). -/
theorem exists_poly_detW1 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    ∃ F : MvPolynomial (Fin 3) ℝ, ∀ a : Fin 4 → ℝ,
      detW1 ι u v a = MvPolynomial.eval ![a 0, invX a, invY a] F := by
  exact exists_poly_of_det_restrict ι (twoStepPencil_mapsTo_sectorW1 ι u v)
    (structureOp_mapsTo_sectorW1 ι u v)
    (octRightMul_mapsTo_sectorW1 ι (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)))
    (octRightMul_mapsTo_sectorW1 ι (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)))
    (detW1_o2Act ι huv)
/-- Polynomiality of $D_{\mathbf{3}}$ in $(a_0, x, y)$ (`prop:sector-invariants`). -/
theorem exists_poly_detW3 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    ∃ F : MvPolynomial (Fin 3) ℝ, ∀ a : Fin 4 → ℝ,
      detW3 ι huv a = MvPolynomial.eval ![a 0, invX a, invY a] F := by
  exact exists_poly_of_det_restrict ι (twoStepPencil_mapsTo_sectorW3 ι huv)
    (structureOp_mapsTo_sectorW3 ι huv)
    (octRightMul_mapsTo_sectorW3 ι huv
      (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)))
    (octRightMul_mapsTo_sectorW3 ι huv
      (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)))
    (detW3_o2Act ι huv)
/-- Polynomiality of $D_{\mathbf{4}}$ in $(a_0, x, y)$ (`prop:sector-invariants`). -/
theorem exists_poly_detW4 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    ∃ F : MvPolynomial (Fin 3) ℝ, ∀ a : Fin 4 → ℝ,
      detW4 ι huv a = MvPolynomial.eval ![a 0, invX a, invY a] F := by
  exact exists_poly_of_det_restrict ι (twoStepPencil_mapsTo_sectorW4 ι huv)
    (structureOp_mapsTo_sectorW4 ι huv)
    (octRightMul_mapsTo_sectorW4 ι huv
      (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)))
    (octRightMul_mapsTo_sectorW4 ι huv
      (by rw [quatH_eq_span]; exact Submodule.subset_span (by simp)))
    (detW4_o2Act ι huv)

end SectorInvariants

end Papers.arxiv_2610_26613
