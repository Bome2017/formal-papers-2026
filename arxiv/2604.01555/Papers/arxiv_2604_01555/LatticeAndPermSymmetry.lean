module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01555.GroundStateSDP
public import Papers.arxiv_2604_01555.HeisenbergModels
public import Papers.arxiv_2604_01555.HeisenbergSymmetries
public import Papers.arxiv_2604_01555.MatrixReductions
public import Papers.arxiv_2604_01555.SignAndConjSymmetry
public import Papers.arxiv_2604_01555.LatticePermSymmetries
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Lattice Translation, Axis-Permutation, and Mirror/Dihedral Symmetries

Formalizes lattice translation symmetry and 1D/2D DFT block-diagonalization with conjugate
halving, `S_3` Pauli-axis permutation symmetry, 1D mirror and 2D dihedral symmetries, and the
full combined symmetry-reduced moment equivalence under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2604_01555
open Complex Matrix
open Equiv (Perm)
open StarAlgebra (IsSumOfHermitianSquares IsState)
open scoped ComplexOrder MatrixOrder

/-! ### Common Private Helpers -/
private lemma bdd_site {N d : ℕ} (π : Perm (Fin N)) {p : PauliString N}
    (hp : p ∈ boundedPauliFinset N d) : p ∘ π.symm ∈ boundedPauliFinset N d :=
  mem_boundedPauliFinset.mpr ((pauliStringDeg_comp_equiv π p).symm ▸ mem_boundedPauliFinset.mp hp)
private lemma bmm_eq {N : ℕ} (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    basisMomentMatrix B ℓ = momentMatrixOn B ℓ :=
  Matrix.ext fun _ _ ↦ by rw [basisMomentMatrix_apply, momentMatrixOn_apply]
private lemma isMomentFeasible_siteGroupAvg {N d : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (π : κ → Perm (Fin N)) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsMomentFeasible N d ℓ) :
    IsMomentFeasible N d (siteGroupAvg π ℓ) := by
  have hℓ' := isMomentFeasible_iff.mp hℓ
  refine isMomentFeasible_iff.mpr ⟨(posSemidef_pauliMomentMatrix_iff_basisMomentMatrix ..).mpr
    (bmm_eq .. ▸ posSemidef_momentMatrixOn_siteGroupAvg π (fun k _ ↦ bdd_site (π k)) (bmm_eq _ ℓ ▸
      (posSemidef_pauliMomentMatrix_iff_basisMomentMatrix N d ℓ).mp hℓ'.1)), fun u ↦ ?_,
    siteGroupAvg_one π hℓ'.2.2⟩
  rw [star_pauliMonomial, siteGroupAvg_apply, star_mul, mul_comm, star_inv₀, star_natCast,
    star_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [sitePermAut_pauliMonomial]
  simpa [star_pauliMonomial] using
    hℓ'.2.1 ⟨u.1 ∘ (π k).symm, (pauliStringDeg_comp_equiv (π k) u.1).symm ▸ u.2⟩
private lemma posSemidef_signSubbasis_iff_realBlock {N} (B : Finset (PauliString N)) (i : Fin 4)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (heta : ∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0)
    (him : ∀ p, (ℓ (pauliMonomial p)).im = 0) : (basisMomentMatrix (signSubbasis B i) ℓ).PosSemidef
    ↔ (Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re) ((signBlockD B i ℓ).map Complex.re)
      ((signBlockD B i ℓ).map Complex.re)ᴴ ((signBlockE B i ℓ).map Complex.re)).PosSemidef := by
  refine ⟨posSemidef_realBlock_of_signSubbasis B i, fun hblk ↦ ?_⟩
  have hham : hamSignSymmetrize ℓ = ℓ := (pauliBasis N).ext fun p ↦ by
    rw [pauliBasis_apply, hamSignSymmetrize_pauliMonomial]; split_ifs <;> simp_all
  have hsub := submatrix_basisMomentMatrix_hamSignSymmetrize_eq_fromBlocks B i fun _ _ ↦ him _
  have hC := (posSemidef_map_ofReal_iff _).mpr hblk
  have hM : (Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re) ((signBlockD B i ℓ).map
      Complex.re) ((signBlockD B i ℓ).map Complex.re)ᴴ ((signBlockE B i ℓ).map Complex.re)).map
      ((↑) : ℝ → ℂ) = Matrix.fromBlocks (signBlockA B i ℓ) (signBlockD B i ℓ) (signBlockD B i ℓ)ᴴ
      (signBlockE B i ℓ) := by
    ext x y; rcases x with v | v <;> rcases y with w | w <;> simp only [Matrix.map_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, signBlockA_apply, signBlockD_apply,
      signBlockE_apply] <;> split_ifs with h <;> refine Complex.ext rfl ?_ <;> simp only
      [Complex.ofReal_im, Complex.zero_im, Complex.conj_im, Complex.star_def, neg_zero]
    · rcases (by simpa using (lm0_same_parity v.2 w.2).1 h) with h0 | h0 <;> simp [h0, him]
    · rcases (by simpa using (lm0_diff_parity v.2 w.2).2 h) with h0 | h0 <;> simp [h0, him]
    · rcases (by simpa using (lm0_diff_parity w.2 v.2).2 h) with h0 | h0 <;> simp [h0, him]
    · rcases (by simpa using (lm0_same_parity v.2 w.2).1 h) with h0 | h0 <;> simp [h0, him]
  rw [hham] at hsub; rw [hM, ← posSemidef_fromBlocks_I_smul_iff, ← hsub] at hC
  exact (Matrix.posSemidef_submatrix_equiv (hamParitySubbasisEquiv B i)).mp hC

/-! ### 1. Lattice Translation Symmetry — Proposition 4.7 -/
section LatticeTranslationSymmetry
variable {L : ℕ} [NeZero L]
/-- 1D translation-symmetrizing functional `ℓ̃(u) = (1/L) ∑_{k : Fin L} ℓ(υ_k(u))`. -/
noncomputable def trans1DSymmetrize (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) : PauliAlgebra L →ₗ[ℂ] ℂ :=
  siteGroupAvg (trans1DPerm (L := L)) ℓ
theorem trans1DSymmetrize_def (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) :
    trans1DSymmetrize ℓ = siteGroupAvg (trans1DPerm (L := L)) ℓ := (rfl)
@[simp, grind =] theorem trans1DSymmetrize_apply (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) (u) :
    trans1DSymmetrize ℓ u = (L : ℂ)⁻¹ * ∑ k : Fin L, ℓ (trans1D k u) := by
  simp [trans1DSymmetrize_def, siteGroupAvg_apply, trans1D_def]
theorem trans1DSymmetrize_trans1D (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) (k : Fin L) (u) :
    trans1DSymmetrize ℓ (trans1D k u) = trans1DSymmetrize ℓ u := by
  simp only [trans1DSymmetrize_apply]; congr 1; simp_rw [← StarAlgEquiv.mul_apply, ← trans1D_add]
  exact Equiv.sum_comp (Equiv.addRight k) fun j ↦ ℓ (trans1D j u)
theorem trans1DSymmetrize_eq_of_fixed (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) {H : PauliAlgebra L}
    (hH : ∀ k : Fin L, trans1D k H = H) : trans1DSymmetrize ℓ H = ℓ H :=
  siteGroupAvg_eq_of_fixed _ ℓ fun k ↦ trans1D_def k ▸ hH k
theorem trans1DSymmetrize_heisenberg1D (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) :
    trans1DSymmetrize ℓ (heisenberg1D L) = ℓ (heisenberg1D L) :=
  trans1DSymmetrize_eq_of_fixed ℓ (trans1D_heisenberg1D L)
theorem trans1DSymmetrize_heisenbergJ1J2_1D (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) (J₂ : ℝ) :
    trans1DSymmetrize ℓ (heisenbergJ1J2_1D L J₂) = ℓ (heisenbergJ1J2_1D L J₂) :=
  trans1DSymmetrize_eq_of_fixed ℓ (trans1D_heisenbergJ1J2_1D L J₂)
/-- **1D Translation Moment Preservation:** `trans1DSymmetrize` preserves `IsMomentFeasible`. -/
theorem isMomentFeasible_trans1DSymmetrize {d : ℕ} {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible L d ℓ) : IsMomentFeasible L d (trans1DSymmetrize ℓ) :=
  isMomentFeasible_siteGroupAvg _ hℓ
theorem isBasisMomentFeasible_trans1DSymmetrize_sparseBasis1D {d r : ℕ}
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible (sparseBasis1D L d r) ℓ) :
    IsBasisMomentFeasible (sparseBasis1D L d r) (trans1DSymmetrize ℓ) :=
  let h := isBasisMomentFeasible_iff.mp hℓ; let hm := trans1D_moment_avg (bmm_eq _ ℓ ▸ h.1) h.2
  isBasisMomentFeasible_iff.mpr ⟨bmm_eq _ _ ▸ hm.1, hm.2.1⟩
/-- 2D translation-symmetrizing functional `ℓ̃(u) = (1/L²) ∑_{k₁, k₂} ℓ(trans2D k₁ k₂ u)`. -/
noncomputable def trans2DSymmetrize (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    PauliAlgebra (L * L) →ₗ[ℂ] ℂ := siteGroupAvg (fun p : Fin L × Fin L ↦ trans2DPerm p.1 p.2) ℓ
theorem trans2DSymmetrize_def (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) : trans2DSymmetrize ℓ =
    siteGroupAvg (fun p : Fin L × Fin L ↦ trans2DPerm p.1 p.2) ℓ := (rfl)
@[simp, grind =] theorem trans2DSymmetrize_apply (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) (u) :
    trans2DSymmetrize ℓ u = ((L * L : ℕ) : ℂ)⁻¹ *
      ∑ k₁ : Fin L, ∑ k₂ : Fin L, ℓ (trans2D k₁ k₂ u) := by
  simp [trans2DSymmetrize_def, siteGroupAvg_apply, Fintype.sum_prod_type, trans2D_def]
theorem trans2DSymmetrize_trans2D (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) (k₁ k₂ : Fin L) (u) :
    trans2DSymmetrize ℓ (trans2D k₁ k₂ u) = trans2DSymmetrize ℓ u := by
  simp only [trans2DSymmetrize_apply]; congr 1; simp_rw [← StarAlgEquiv.mul_apply, ← trans2D_add]
  exact Fintype.sum_equiv (Equiv.addRight k₁) _ _ fun _ ↦
    Fintype.sum_equiv (Equiv.addRight k₂) _ _ fun _ ↦ rfl
theorem trans2DSymmetrize_eq_of_fixed (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ)
    {H : PauliAlgebra (L * L)} (hH : ∀ k₁ k₂ : Fin L, trans2D k₁ k₂ H = H) :
    trans2DSymmetrize ℓ H = ℓ H :=
  siteGroupAvg_eq_of_fixed _ ℓ fun p ↦ trans2D_def p.1 p.2 ▸ hH p.1 p.2
theorem trans2DSymmetrize_heisenberg2D (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    trans2DSymmetrize ℓ (heisenberg2D L) = ℓ (heisenberg2D L) :=
  trans2DSymmetrize_eq_of_fixed ℓ (trans2D_heisenberg2D L)
theorem trans2DSymmetrize_heisenbergJ1J2_2D (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) (J₂ : ℝ) :
    trans2DSymmetrize ℓ (heisenbergJ1J2_2D L J₂) = ℓ (heisenbergJ1J2_2D L J₂) :=
  trans2DSymmetrize_eq_of_fixed ℓ (trans2D_heisenbergJ1J2_2D L J₂)
/-- **2D Translation Moment Preservation:** `trans2DSymmetrize` preserves `IsMomentFeasible`. -/
theorem isMomentFeasible_trans2DSymmetrize {d : ℕ} {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible (L * L) d ℓ) : IsMomentFeasible (L * L) d (trans2DSymmetrize ℓ) :=
  isMomentFeasible_siteGroupAvg _ hℓ
theorem isBasisMomentFeasible_trans2DSymmetrize_sparseBasis2D {d : ℕ}
    {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible (sparseBasis2D L d) ℓ) :
    IsBasisMomentFeasible (sparseBasis2D L d) (trans2DSymmetrize ℓ) :=
  let h := isBasisMomentFeasible_iff.mp hℓ; let hm := trans2D_moment_avg (bmm_eq _ ℓ ▸ h.1) h.2
  isBasisMomentFeasible_iff.mpr ⟨bmm_eq _ _ ▸ hm.1, hm.2.1⟩
end LatticeTranslationSymmetry

/-! ### 2. 1D and 2D DFT Block-Diagonalization and Conjugate Halving -/
section DFTBlockDiagonalization
/-- Diagonal parity-rescaling phase `1` on even-degree and `i` on odd-degree Pauli strings. -/
def parityUnit {N : ℕ} (p : PauliString N) : ℂ := if pauliStringDeg p % 2 = 0 then 1 else I
theorem parityUnit_def {N : ℕ} (p : PauliString N) :
    parityUnit p = if pauliStringDeg p % 2 = 0 then 1 else I := (rfl)
@[simp] theorem parityUnit_none (N : ℕ) :
    parityUnit (fun _ : Fin N ↦ (none : Option PauliAxis)) = 1 := by
  simp [parityUnit_def, pauliStringDeg_def, pauliStringSupport_def]
theorem parityUnit_comp_equiv {N : ℕ} (π : Perm (Fin N)) (p : PauliString N) :
    parityUnit (p ∘ π.symm) = parityUnit p := by simp [parityUnit_def, pauliStringDeg_comp_equiv]
/-- Parity-rescaled real moment `Re(star (parityUnit p) * ℓ (M_p^* M_q) * parityUnit q)`. -/
noncomputable def parityMoment {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (p q : PauliString N) : ℝ :=
  (star (parityUnit p) * ℓ (star (pauliMonomial p) * pauliMonomial q) * parityUnit q).re
@[simp, grind =] theorem parityMoment_def {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (p q) :
    parityMoment ℓ p q = (star (parityUnit p) * ℓ (star (pauliMonomial p) * pauliMonomial q) *
      parityUnit q).re := (rfl)
private lemma orbitDecomp_exists {N : ℕ} {κ : Type*} [AddCommGroup κ] (act : κ → Perm (Fin N))
    (h0 : act 0 = 1) (hadd : ∀ k₁ k₂, act (k₁ + k₂) = act k₁ * act k₂) {S : Finset (PauliString N)}
    (hS : ∀ k, ∀ p ∈ S, p ∘ (act k).symm ∈ S) (hfree : ∀ p ∈ S, ∀ k, p ∘ (act k).symm = p → k = 0) :
    ∃ (s : ℕ) (e : Fin s × κ ≃ S), ∀ j k, (e (j, k)).1 = (e (j, 0)).1 ∘ (act k).symm := by
  classical
  have hac k₁ k₂ (p : PauliString N) : (p ∘ (act k₂).symm) ∘ (act k₁).symm =
      p ∘ (act (k₁ + k₂)).symm := funext fun i ↦ congrArg p ((act (k₁ + k₂)).symm_apply_eq.mpr
    (by rw [hadd, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])).symm
  let rel : Setoid S := { r := fun p q ↦ ∃ k : κ, p.1 ∘ (act k).symm = q.1, iseqv :=
    ⟨fun _ ↦ ⟨0, by simp [h0, show (1 : Perm (Fin N)).symm = 1 from rfl]⟩, fun ⟨k, hk⟩ ↦
      ⟨-k, by rw [← hk, hac, neg_add_cancel, h0]; rfl⟩,
     fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₂ + k₁, by rw [← hk₂, ← hk₁, hac]⟩⟩ }
  let qeq := (Fintype.equivFin (Quotient rel)).symm; let rep := fun j ↦ Quotient.out (qeq j)
  refine ⟨_, Equiv.ofBijective (fun p ↦ ⟨(rep p.1).1 ∘ (act p.2).symm, hS p.2 _ (rep p.1).2⟩)
    ⟨fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ heq ↦ ?_, fun p ↦ ?_⟩, fun j k ↦ by
      change (rep j).1 ∘ (act k).symm = ((rep j).1 ∘ (act 0).symm) ∘ (act k).symm; rw [h0]; rfl⟩
  · have h1 := congrArg (fun x : S ↦ x.1 ∘ (act (-k₂)).symm) heq
    rw [hac, hac, neg_add_cancel, h0] at h1; change (rep j₁).1 ∘ (act (-k₂ + k₁)).symm =
      (rep j₂).1 at h1; obtain rfl := qeq.injective (Quotient.out_equiv_out.mp ⟨-k₂ + k₁, h1⟩)
    exact Prod.ext rfl (sub_eq_zero.mp (hfree _ (rep _).2 (k₁ - k₂) (by simpa [sub_eq_add_neg,
      add_comm] using h1)))
  · obtain ⟨k, hk⟩ := Quotient.exact ((Quotient.out_eq _).trans (qeq.apply_symm_apply ⟦p⟧))
    exact ⟨(qeq.symm ⟦p⟧, k), Subtype.ext hk⟩
private lemma posSemidef_diag_unit_iff {N : ℕ} (B : Finset (PauliString N)) (φ : PauliString N → ℂ)
    (hφ : ∀ p, star (φ p) * φ p = 1) (M : Matrix B B ℂ) :
    ((Matrix.diagonal fun v : B ↦ φ v.1)ᴴ * M * Matrix.diagonal fun v : B ↦ φ v.1).PosSemidef
      ↔ M.PosSemidef := by
  let D := Matrix.diagonal fun v : B ↦ φ v.1; have hs p : starRingEnd ℂ (φ p) * φ p = 1 := hφ p
  have h1 : Dᴴ * D = 1 := by ext i j; by_cases h : i = j <;> simp [D, h, Matrix.one_apply, hs]
  have h2 : D * Dᴴ = 1 := by
    ext i j; by_cases h : i = j <;> simp [D, h, Matrix.one_apply, mul_comm (φ _), hs]
  rw [← Matrix.star_eq_conjTranspose]
  exact IsUnit.posSemidef_star_left_conjugate_iff ⟨⟨D, Dᴴ, h2, h1⟩, rfl⟩
private lemma parityUnit_momentEntry_im_zero {N : ℕ} {B : Finset (PauliString N)} {c : Fin 4}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (heta : ∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0)
    (him : ∀ p, (ℓ (pauliMonomial p)).im = 0) (v w : signSubbasis B c) : (star (parityUnit v.1) *
      ℓ (star (pauliMonomial v.1) * pauliMonomial w.1) * parityUnit w.1).im = 0 := by
  have hc := (mem_signSubbasis.mp v.2).2.trans (mem_signSubbasis.mp w.2).2.symm
  rw [star_pauliMonomial, pauliMonomial_mul_pauliMonomial, map_smul, smul_eq_mul]
  by_cases he : Even (pauliStringDeg (stringProdMonomial v.1 w.1))
  · have hm (u : signSubbasis B c) (j : Fin 2) (h : pauliStringDeg u.1 % 2 = j.1) :=
      mem_hamParitySubbasis.mpr ⟨u.2, h⟩
    have hc0 : (star (parityUnit v.1) * parityUnit w.1 * stringProdCoeff v.1 w.1).im = 0 := by
      by_cases hv : pauliStringDeg v.1 % 2 = 0 <;> by_cases hw : pauliStringDeg w.1 % 2 = 0
      · rcases (by simpa using (lm0_same_parity (hm v 0 hv) (hm w 0 hw)).1 he) with h | h <;>
          simp [parityUnit_def, hv, hw, h]
      · rcases (by simpa using (lm0_diff_parity (hm v 0 hv) (hm w 1 (by omega))).2 he) with
          h | h <;> simp [parityUnit_def, hv, hw, h]
      · have hsw := (pauliMonomial_smul_eq_iff (stringProdCoeff_def w.1 v.1 ▸
          PauliPhase.toComplex_ne_zero _)).mp (by simpa [pauliMonomial_mul_pauliMonomial, star_smul,
            star_pauliMonomial] using (show pauliMonomial w.1 * pauliMonomial v.1 =
              star (pauliMonomial v.1 * pauliMonomial w.1) by simp [star_pauliMonomial]))
        rcases (by simpa using ((lm0_diff_parity (hm w 0 hw) (hm v 1 (by omega))).2 (hsw.2 ▸ he)))
          with h | h <;> rw [show stringProdCoeff v.1 w.1 = star (stringProdCoeff w.1 v.1) from
            ((congrArg star hsw.1).trans (star_star _)).symm, h] <;> simp [parityUnit_def, hv, hw]
      · rcases (by simpa using (lm0_same_parity (hm v 1 (by omega)) (hm w 1 (by omega))).1 he) with
          h | h <;> simp [parityUnit_def, hv, hw, h]
    rw [show star (parityUnit v.1) * (stringProdCoeff v.1 w.1 * ℓ (pauliMonomial
        (stringProdMonomial v.1 w.1))) * parityUnit w.1 = (star (parityUnit v.1) * parityUnit w.1
        * stringProdCoeff v.1 w.1) * ℓ (pauliMonomial (stringProdMonomial v.1 w.1)) by ring,
      Complex.mul_im, hc0, him]; simp
  · rw [heta _ (by rwa [ne_eq, (hamSignSig_stringProdMonomial_of_same_class hc).1])]; simp
private lemma moment_shift_entry {N : ℕ} {κ : Type*} [AddCommGroup κ] (act : κ → Perm (Fin N))
    (hadd : ∀ k₁ k₂, act (k₁ + k₂) = act k₁ * act k₂) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hinv : ∀ k : κ, ∀ u, ℓ (sitePermAut (act k) u) = ℓ u) (p₀ q₀ : PauliString N) (k₁ k₂ : κ) :
    ℓ (star (pauliMonomial (p₀ ∘ (act k₁).symm)) * pauliMonomial (q₀ ∘ (act k₂).symm)) =
      ℓ (star (pauliMonomial p₀) * pauliMonomial (q₀ ∘ (act (k₂ - k₁)).symm)) := by
  rw [← sitePermAut_pauliMonomial, ← sitePermAut_pauliMonomial, show sitePermAut (act k₂)
      (pauliMonomial q₀) = sitePermAut (act k₁) (pauliMonomial (q₀ ∘ (act (k₂ - k₁)).symm)) from
    by rw [← sitePermAut_pauliMonomial, ← StarAlgEquiv.mul_apply, ← sitePermAut_mul, ← hadd,
      add_sub_cancel], ← map_star (sitePermAut (act k₁)), ← map_mul _, hinv k₁]
private lemma moment_zero_cross {N : ℕ} {κ : Type*} (act : κ → Perm (Fin N))
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hinv : ∀ k : κ, ∀ u, ℓ (sitePermAut (act k) u) = ℓ u)
    (p₀ : PauliString N) (k : κ) : ℓ (star (pauliMonomial (fun _ : Fin N ↦ none)) *
      pauliMonomial (p₀ ∘ (act k).symm)) = ℓ (pauliMonomial p₀) ∧ ℓ (star (pauliMonomial
      (p₀ ∘ (act k).symm)) * pauliMonomial (fun _ : Fin N ↦ none)) = ℓ (pauliMonomial p₀) := by
  simp only [pauliMonomial_none, star_one, one_mul, mul_one, ← sitePermAut_pauliMonomial]
  rw [← map_star (sitePermAut (act k)), hinv k, hinv k, star_pauliMonomial]; exact ⟨rfl, rfl⟩
private lemma parityUnit_unit {N : ℕ} (p : PauliString N) :
    star (parityUnit p) * parityUnit p = 1 := by rw [parityUnit_def]; split_ifs <;> simp
private lemma bmm_diag_shift_eq {N s : ℕ} {κ : Type*} [AddCommGroup κ] (act : κ → Perm (Fin N))
    (hadd : ∀ k₁ k₂, act (k₁ + k₂) = act k₁ * act k₂) {B : Finset (PauliString N)}
    (e : Fin s × κ ≃ B) (he : ∀ j r, (e (j, r)).1 = (e (j, 0)).1 ∘ (act r).symm)
    (φ : PauliString N → ℂ) (hφ : ∀ k p, φ (p ∘ (act k).symm) = φ p)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hinv : ∀ k, ∀ u, ℓ (sitePermAut (act k) u) = ℓ u)
    (M : Matrix (Fin s × κ) (Fin s × κ) ℂ) (hM : ∀ j r l m, M (j, r) (l, m) =
      star (φ (e (j, 0)).1) * ℓ (star (pauliMonomial (e (j, 0)).1) *
        pauliMonomial (e (l, m - r)).1) * φ (e (l, m - r)).1) :
    ((Matrix.diagonal fun v : B ↦ φ v.1)ᴴ * basisMomentMatrix B ℓ *
      Matrix.diagonal fun v : B ↦ φ v.1).submatrix e e = M := Matrix.ext fun ⟨j, r⟩ ⟨l, m⟩ ↦ by
  simp only [Matrix.submatrix_apply, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply, basisMomentMatrix_apply, hM, he j r, he l m, he l (m - r),
    hφ, moment_shift_entry act hadd hinv]
private lemma bmm_diag_bordered_eq {N t : ℕ} {κ : Type*} [AddCommGroup κ] (act : κ → Perm (Fin N))
    (hadd : ∀ k₁ k₂, act (k₁ + k₂) = act k₁ * act k₂) {B : Finset (PauliString N)}
    (e : Unit ⊕ (Fin t × κ) ≃ B) (he0 : (e (.inl ())).1 = fun _ ↦ none)
    (he : ∀ j r, (e (.inr (j, r))).1 = (e (.inr (j, 0))).1 ∘ (act r).symm)
    (φ : PauliString N → ℂ) (hφ0 : φ (fun _ ↦ none) = 1) (hφ : ∀ k p, φ (p ∘ (act k).symm) = φ p)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (h1 : ℓ 1 = 1) (hinv : ∀ k, ∀ u, ℓ (sitePermAut (act k) u) = ℓ u)
    (b : Fin t → ℂ) (hb : ∀ j, b j = ℓ (pauliMonomial (e (.inr (j, 0))).1) * φ (e (.inr (j, 0))).1)
    (hb' : ∀ j, b j = star (φ (e (.inr (j, 0))).1) * ℓ (pauliMonomial (e (.inr (j, 0))).1))
    (M22 : Matrix (Fin t × κ) (Fin t × κ) ℂ) (h22 : ∀ j r l m, M22 (j, r) (l, m) =
      star (φ (e (.inr (j, 0))).1) * ℓ (star (pauliMonomial (e (.inr (j, 0))).1) *
        pauliMonomial (e (.inr (l, m - r))).1) * φ (e (.inr (l, m - r))).1) :
    ((Matrix.diagonal fun v : B ↦ φ v.1)ᴴ * basisMomentMatrix B ℓ * Matrix.diagonal fun v : B ↦
      φ v.1).submatrix e e = Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ x ↦ b x.1)
      (Matrix.of fun x _ ↦ b x.1) M22 := by
  ext x y; rcases x with ⟨⟩ | ⟨j, r⟩ <;> rcases y with ⟨⟩ | ⟨l, m⟩ <;> simp only [
    Matrix.submatrix_apply, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply, basisMomentMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply_eq]
  · simp [he0, hφ0, h1]
  · rw [he0, hφ0, star_one, one_mul, he l m, hφ, (moment_zero_cross act hinv _ m).1, hb l]
  · rw [he0, hφ0, mul_one, he j r, hφ, (moment_zero_cross act hinv _ r).2, hb' j]
  · rw [h22, he j r, he l m, he l (m - r), hφ, hφ, hφ, moment_shift_entry act hadd hinv]
private lemma posSemidef_signSubbasis_nonzero_orbit_eq {N s : ℕ} {κ : Type*} [AddCommGroup κ]
    (act : κ → Perm (Fin N)) (hadd : ∀ k₁ k₂, act (k₁ + k₂) = act k₁ * act k₂)
    {B : Finset (PauliString N)} {c : Fin 4} (e : Fin s × κ ≃ signSubbasis B c)
    (he : ∀ j r, (e (j, r)).1 = (e (j, 0)).1 ∘ (act r).symm) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (heta : ∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0)
    (him : ∀ p, (ℓ (pauliMonomial p)).im = 0) (hinv : ∀ k, ∀ u, ℓ (sitePermAut (act k) u) = ℓ u)
    (M : Matrix (Fin s × κ) (Fin s × κ) ℂ)
    (hM : ∀ j r l m, M (j, r) (l, m) = (parityMoment ℓ (e (j, 0)).1 (e (l, m - r)).1 : ℂ)) :
    (basisMomentMatrix (signSubbasis B c) ℓ).PosSemidef ↔ M.PosSemidef := by
  rw [← posSemidef_diag_unit_iff _ parityUnit parityUnit_unit,
    ← Matrix.posSemidef_submatrix_equiv e, bmm_diag_shift_eq act hadd e he parityUnit
      (fun _ _ ↦ parityUnit_comp_equiv ..) hinv M fun j r l m ↦ by
        rw [hM, parityMoment_def]
        exact Complex.ext rfl
          (parityUnit_momentEntry_im_zero heta him (e (j, 0)) (e (l, m - r))).symm]
private lemma posSemidef_signSubbasis_zero_orbit_eq {N t : ℕ} {κ : Type*} [AddCommGroup κ]
    (act : κ → Perm (Fin N)) (hadd : ∀ k₁ k₂, act (k₁ + k₂) = act k₁ * act k₂)
    {B : Finset (PauliString N)} (e : Unit ⊕ (Fin t × κ) ≃ signSubbasis B 0)
    (he0 : (e (.inl ())).1 = fun _ ↦ none)
    (he : ∀ j r, (e (.inr (j, r))).1 = (e (.inr (j, 0))).1 ∘ (act r).symm)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (heta : ∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0)
    (him : ∀ p, (ℓ (pauliMonomial p)).im = 0) (hinv : ∀ k, ∀ u, ℓ (sitePermAut (act k) u) = ℓ u)
    (h1 : ℓ 1 = 1) (b : Fin t → ℝ) (hb : ∀ j, b j = (ℓ (pauliMonomial (e (.inr (j, 0))).1)).re)
    (M22 : Matrix (Fin t × κ) (Fin t × κ) ℂ) (h22 : ∀ j r l m, M22 (j, r) (l, m) =
      (parityMoment ℓ (e (.inr (j, 0))).1 (e (.inr (l, m - r))).1 : ℂ)) :
    (basisMomentMatrix (signSubbasis B 0) ℓ).PosSemidef ↔ (Matrix.fromBlocks
      (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ x ↦ (b x.1 : ℂ))
      (Matrix.of fun x _ ↦ (b x.1 : ℂ)) M22).PosSemidef := by
  have hcross (j : Fin t) :
      ((b j : ℂ) = ℓ (pauliMonomial (e (.inr (j, 0))).1) * parityUnit (e (.inr (j, 0))).1 ∧
      (b j : ℂ) = star (parityUnit (e (.inr (j, 0))).1) * ℓ (pauliMonomial (e (.inr (j, 0))).1)) :=
    by rw [hb j]; by_cases hp : pauliStringDeg (e (.inr (j, 0))).1 % 2 = 0
       · have hre : ℓ (pauliMonomial (e (.inr (j, 0))).1) =
             (ℓ (pauliMonomial (e (.inr (j, 0))).1)).re := Complex.ext rfl (by simp [him])
         simp only [parityUnit_def, hp, ↓reduceIte, mul_one, star_one, one_mul]
         exact ⟨hre.symm, hre.symm⟩
       · have h' := parityUnit_momentEntry_im_zero heta him (e (.inl ())) (e (.inr (j, 0)))
         simp only [he0, pauliMonomial_none, star_one, one_mul, parityUnit_none] at h'
         have hz : ℓ (pauliMonomial (e (.inr (j, 0))).1) = 0 :=
           Complex.ext (by simpa [parityUnit_def, hp, Complex.mul_im] using h') (him _)
         simp [hz]
  rw [← posSemidef_diag_unit_iff _ parityUnit parityUnit_unit,
    ← Matrix.posSemidef_submatrix_equiv e, bmm_diag_bordered_eq act hadd e he0 he parityUnit
      (parityUnit_none N) (fun _ _ ↦ parityUnit_comp_equiv ..) h1 hinv (fun j ↦ (b j : ℂ))
      (fun j ↦ (hcross j).1) (fun j ↦ (hcross j).2) M22 fun j r l m ↦ by
        rw [h22, parityMoment_def]; exact Complex.ext rfl
          (parityUnit_momentEntry_im_zero heta him (e (.inr (j, 0))) (e (.inr (l, m - r)))).symm]

private abbrev t2Perm (L : ℕ) [NeZero L] : Fin L × Fin L → Perm (Fin (L * L)) :=
  fun p ↦ trans2DPerm p.1 p.2

section
variable {L : ℕ} [NeZero L]
open Sum (inl inr)
private lemma trans1DPerm_add (k₁ k₂ : Fin L) :
    trans1DPerm (k₁ + k₂) = trans1DPerm k₁ * trans1DPerm k₂ :=
  Equiv.ext fun _ ↦ by simp [trans1DPerm_apply, add_assoc, add_comm k₁ k₂]
private lemma trans2DPerm_add (p₁ p₂ : Fin L × Fin L) :
    trans2DPerm (p₁.1 + p₂.1) (p₁.2 + p₂.2) = trans2DPerm p₁.1 p₁.2 * trans2DPerm p₂.1 p₂.2 :=
  Equiv.ext fun s ↦ by obtain ⟨⟨_, _⟩, rfl⟩ := (site2DEquiv L).surjective s; simp
    [trans2DPerm_apply_site2DEquiv, add_assoc, add_comm p₁.1 p₂.1, add_comm p₁.2 p₂.2]
private lemma shiftFin_ne_self (i : Fin L) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k < L) :
    shiftFin i k ≠ i := fun h ↦ by
  have hv := congrArg (fun s ↦ (s - i).val) h
  rw [zsmul_one_fin_sub_val i hkL, sub_self] at hv; simp at hv; omega
/-- Non-identity Pauli strings in `sparseBasis1D L d r` have trivial `trans1D`-stabilizer. -/
theorem trans1D_free_on_sparseBasis1D {d r : ℕ} (hd : d < L) (hr : 2 * r < L) {p : PauliString L}
    (hp : p ∈ sparseBasis1D L d r) (hne : p ≠ fun _ ↦ none) {k : Fin L}
    (hk : p ∘ (trans1DPerm k).symm = p) : k = 0 := by
  have hsup s : (p (s - k)).isSome = (p s).isSome := by
    have hs : (trans1DPerm k).symm s = s - k :=
      (trans1DPerm k).symm_apply_eq.mpr (by rw [trans1DPerm_apply, sub_add_cancel])
    simpa [hs] using congrArg Option.isSome (congrFun hk s)
  rw [sparseBasis1D_def] at hp; rcases Finset.mem_union.mp hp with hp | hp
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, Finset.mem_image,
      true_and] at hp; rcases hp with ⟨j, hj, i, a, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0; · exact absurd (contigPauliString_zero i a) hne
    have h1v : (1 : Fin L).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < L)
    have hcond s : (s - k - i).val < j ↔ (s - i).val < j := by
      simpa [contigPauliString_def] using congrArg (· = true) (hsup s)
    by_contra hk0
    have hpos : (1 : Fin L).val ≤ (-k).val :=
      h1v ▸ Nat.pos_of_ne_zero fun hz ↦ hk0 (neg_eq_zero.mp (Fin.ext hz))
    have hlt : (-k).val < j := by
      simpa [show i - k - i = -k by abel] using (hcond i).mpr (by simp [hj0])
    have hge := (hcond (i - 1)).mp (by
      rw [show i - 1 - k - i = -k - 1 by abel, Fin.coe_sub_iff_le.mpr hpos, h1v]; omega)
    rw [show i - 1 - i = (-1 : Fin L) by abel, Fin.val_neg', h1v,
      Nat.mod_eq_of_lt (by omega)] at hge; omega
  · split_ifs at hp with hd2; swap; · simp at hp
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, Finset.mem_image,
      true_and] at hp; rcases hp with ⟨j, ⟨hj2, hjr⟩, i, a, b, rfl⟩
    have hne1 : i ≠ shiftFin i j := (shiftFin_ne_self i (by omega) (by omega)).symm
    have hmem s : (twoSitePauliString i (shiftFin i j) a b s).isSome = true ↔
        s = i ∨ s = shiftFin i j := by
      rw [twoSitePauliString_apply_of_ne hne1]; dsimp only; split_ifs <;> simp_all
    rcases (hmem (i - k)).mp ((hsup i).trans ((hmem i).mpr (.inl rfl))) with hi1 | hi1
    · exact sub_eq_self.mp hi1
    · have hkj : k = -((j : ℤ) • (1 : Fin L)) := neg_eq_iff_eq_neg.mp (add_left_cancel (by
        simpa [shiftFin_def, sub_eq_add_neg] using hi1 : i + (-k) = i + (j : ℤ) • (1 : Fin L)))
      rcases (hmem (shiftFin i j - k)).mp ((hsup (shiftFin i j)).trans ((hmem _).mpr (.inr rfl)))
        with hj1 | hj1
      · exact absurd (by simpa [shiftFin_def, hkj, sub_neg_eq_add, add_assoc, Nat.cast_mul,
          mul_zsmul, two_zsmul] using hj1) (shiftFin_ne_self i (k := 2 * j) (by omega) (by omega))
      · exact absurd (sub_eq_self.mp hj1) fun hk0 ↦ hne1 (by simpa [hk0] using hi1)
private lemma orbit_sparse1D {d r : ℕ} (hd : d < L) (hr : 2 * r < L) {c : Fin 4} (hc : c ≠ 0) :
    ∃ (s : ℕ) (e : Fin s × Fin L ≃ signSubbasis (sparseBasis1D L d r) c),
      ∀ j k, (e (j, k)).1 = (e (j, 0)).1 ∘ (trans1DPerm k).symm :=
  orbitDecomp_exists (trans1DPerm (L := L)) (Equiv.ext fun _ ↦ by simp [trans1DPerm_apply])
    trans1DPerm_add (fun k _ hp ↦ comp_equiv_mem_signSubbasis (trans1DPerm k)
      (fun _ ↦ comp_trans1D_mem_sparseBasis1D k) c hp)
    fun p hp _ hk ↦ trans1D_free_on_sparseBasis1D hd hr (mem_signSubbasis.mp hp).1
      (fun hn ↦ hc (by simpa [hn, modelSignClass_def, stringSign_def] using
        (mem_signSubbasis.mp hp).2.symm)) hk
private lemma borderedOrbit_sparse1D {d r : ℕ} (hd : d < L) (hr : 2 * r < L) :
    ∃ (t : ℕ) (e : Unit ⊕ (Fin t × Fin L) ≃ signSubbasis (sparseBasis1D L d r) 0),
      (e (inl ())).1 = (fun _ ↦ none) ∧
      ∀ j k, (e (inr (j, k))).1 = (e (inr (j, 0))).1 ∘ (trans1DPerm k).symm := by
  classical
  let p0 : PauliString L := fun _ ↦ none
  have h0B : p0 ∈ signSubbasis (sparseBasis1D L d r) 0 := mem_signSubbasis.mpr
    ⟨one_mem_sparseBasis1D L d r, by simp [p0, modelSignClass_def, stringSign_def]⟩
  obtain ⟨t, eS, heS⟩ := orbitDecomp_exists (trans1DPerm (L := L))
    (Equiv.ext fun _ ↦ by simp [trans1DPerm_apply]) trans1DPerm_add (fun k p hp ↦ by
      rw [Finset.mem_erase] at hp ⊢
      exact ⟨fun hn ↦ hp.1 (funext fun i ↦ by simpa [p0] using congrFun hn (trans1DPerm k i)),
        comp_equiv_mem_signSubbasis _ (fun _ ↦ comp_trans1D_mem_sparseBasis1D k) 0 hp.2⟩)
    fun p hp _ hk ↦ trans1D_free_on_sparseBasis1D hd hr
      (mem_signSubbasis.mp (Finset.mem_erase.mp hp).2).1 (Finset.mem_erase.mp hp).1 hk
  refine ⟨t, ⟨Sum.elim (fun _ ↦ ⟨p0, h0B⟩) fun p ↦ ⟨(eS p).1, (Finset.mem_erase.mp (eS p).2).2⟩,
    fun p ↦ if h : p.1 = p0 then inl () else inr (eS.symm ⟨p.1, Finset.mem_erase.mpr ⟨h, p.2⟩⟩),
    fun x ↦ ?_, fun p ↦ by dsimp only; split_ifs with h; exacts [Subtype.ext h.symm, by simp]⟩,
    rfl, heS⟩
  rcases x with ⟨⟩ | q <;> dsimp only; · simp
  · split_ifs with h; exacts [absurd h (Finset.mem_erase.mp (eS q).2).1, by simp]

/-- **Unbordered 1D DFT Reduction:** `basisMomentMatrix B ℓ` becomes `blockCirculant h`. -/
theorem basisMomentMatrix_submatrix_eq_blockCirculant {s : ℕ} {B : Finset (PauliString L)}
    (e : Fin s × Fin L ≃ B) (he : ∀ j r, (e (j, r)).1 = (e (j, 0)).1 ∘ (trans1DPerm r).symm)
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hinv : ∀ k : Fin L, ∀ u, ℓ (trans1D k u) = ℓ u) :
    let h : Fin s → Fin s → Fin L → ℂ :=
      fun j l d ↦ ℓ (star (pauliMonomial (e (j, 0)).1) * pauliMonomial (e (l, d)).1)
    (basisMomentMatrix B ℓ).submatrix e e = blockCirculant h ∧
      ((basisMomentMatrix B ℓ).PosSemidef ↔ ∀ k : Fin L, (dftFreqBlock h k).PosSemidef) := by
  intro h; have hsub : (basisMomentMatrix B ℓ).submatrix e e = blockCirculant h := by
    simpa [Matrix.diagonal_one] using bmm_diag_shift_eq (trans1DPerm (L := L)) trans1DPerm_add e he
      (fun _ ↦ 1) (fun _ _ ↦ rfl) (fun k u ↦ trans1D_def k ▸ hinv k u) (blockCirculant h)
      fun _ _ _ _ ↦ by
        simp [blockCirculant_apply, Matrix.transpose_apply, Matrix.circulant_apply, h]
  exact ⟨hsub, by rw [← Matrix.posSemidef_submatrix_equiv e, hsub, posSemidef_blockCirculant_iff]⟩
/-- **Bordered 1D DFT Reduction:** `basisMomentMatrix B ℓ` becomes `borderedBlockCirculant b g`. -/
theorem basisMomentMatrix_submatrix_eq_borderedBlockCirculant {t : ℕ} {B : Finset (PauliString L)}
    (e : Unit ⊕ (Fin t × Fin L) ≃ B) (he0 : (e (inl ())).1 = fun _ ↦ none)
    (he : ∀ j r, (e (inr (j, r))).1 = (e (inr (j, 0))).1 ∘ (trans1DPerm r).symm)
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (h1 : ℓ 1 = 1) (hinv : ∀ k : Fin L, ∀ u, ℓ (trans1D k u) = ℓ u) :
    let b : Fin t → ℂ := fun j ↦ ℓ (pauliMonomial (e (inr (j, 0))).1)
    let g : Fin t → Fin t → Fin L → ℂ :=
      fun j l d ↦ ℓ (star (pauliMonomial (e (inr (j, 0))).1) * pauliMonomial (e (inr (l, d))).1)
    (basisMomentMatrix B ℓ).submatrix e e = borderedBlockCirculant b g ∧
      ((basisMomentMatrix B ℓ).PosSemidef ↔ (borderedDftZeroBlock b g).PosSemidef ∧
        ∀ k : Fin L, k ≠ 0 → (dftFreqBlock g k).PosSemidef) := by
  intro b g; have hsub : (basisMomentMatrix B ℓ).submatrix e e = borderedBlockCirculant b g := by
    rw [borderedBlockCirculant_def]; simpa [Matrix.diagonal_one] using bmm_diag_bordered_eq
      (trans1DPerm (L := L)) trans1DPerm_add e he0 he (fun _ ↦ 1) rfl (fun _ _ ↦ rfl) h1
      (fun k u ↦ trans1D_def k ▸ hinv k u) b (fun _ ↦ by simp [b]) (fun _ ↦ by simp [b])
      (blockCirculant g) fun _ _ _ _ ↦ by
        simp [blockCirculant_apply, Matrix.transpose_apply, Matrix.circulant_apply, g]
  exact ⟨hsub, by
    rw [← Matrix.posSemidef_submatrix_equiv e, hsub, posSemidef_borderedBlockCirculant_iff]⟩
/-- **1D Conjugate-Symmetry Reality:** at `k = 0` or `-k = k`, real frequency blocks are real. -/
theorem dftFreqBlock_im_zero_of_neg_eq {s : ℕ} (g : Fin s → Fin s → Fin L → ℝ) {k : Fin L}
    (hk : -k = k) : (dftFreqBlock (fun j l d ↦ (g j l d : ℂ)) k).PosSemidef ↔
      ((dftFreqBlock (fun j l d ↦ (g j l d : ℂ)) k).map Complex.re).PosSemidef := by
  have him j l : (dftFreqBlock (fun j l d ↦ (g j l d : ℂ)) k j l).im = 0 := by
    have h1 := congrArg (fun M : Matrix (Fin s) (Fin s) ℂ ↦ M j l) (dftFreqBlock_neg_of_real g k)
    rw [hk, Matrix.map_apply, Complex.star_def] at h1; exact Complex.conj_eq_iff_im.mp h1.symm
  rw [← posSemidef_map_ofReal_iff, show ((dftFreqBlock (fun j l d ↦ (g j l d : ℂ)) k).map
      Complex.re).map ((↑) : ℝ → ℂ) = dftFreqBlock (fun j l d ↦ (g j l d : ℂ)) k from
    Matrix.ext fun j l ↦ Complex.ext rfl (him j l).symm]
/-- **1D Conjugate-Symmetry Reality (zero block):** real `borderedDftZeroBlock` is purely real. -/
theorem borderedDftZeroBlock_posSemidef_iff_re {t : ℕ} (b : Fin t → ℝ)
    (g : Fin t → Fin t → Fin L → ℝ) : (borderedDftZeroBlock (fun j ↦ (b j : ℂ))
      (fun j l d ↦ (g j l d : ℂ))).PosSemidef ↔ ((borderedDftZeroBlock (fun j ↦ (b j : ℂ))
        (fun j l d ↦ (g j l d : ℂ))).map Complex.re).PosSemidef := by
  rw [← posSemidef_map_ofReal_iff, show ((borderedDftZeroBlock (fun j ↦ (b j : ℂ))
      (fun j l d ↦ (g j l d : ℂ))).map Complex.re).map ((↑) : ℝ → ℂ) = borderedDftZeroBlock
      (fun j ↦ (b j : ℂ)) (fun j l d ↦ (g j l d : ℂ)) from by ext x y; rcases x with ⟨⟩ | j <;>
        rcases y with ⟨⟩ | l <;> simp [borderedDftZeroBlock_def, dftFreqBlock_apply,
          dftEigenvalue_zero]]
/-- **1D Real Halved DFT Reduction (nonzero orbit-decomposed sign block).** -/
theorem posSemidef_signSubbasis_nonzero_of_orbit1D {s : ℕ} {B : Finset (PauliString L)}
    {c : Fin 4} (e : Fin s × Fin L ≃ signSubbasis B c)
    (he : ∀ j r, (e (j, r)).1 = (e (j, 0)).1 ∘ (trans1DPerm r).symm) {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ}
    (heta : ∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0)
    (him : ∀ p, (ℓ (pauliMonomial p)).im = 0) (hinv : ∀ k : Fin L, ∀ u, ℓ (trans1D k u) = ℓ u) :
    let g : Fin s → Fin s → Fin L → ℝ := fun j l m ↦ parityMoment ℓ (e (j, 0)).1 (e (l, m)).1
    (basisMomentMatrix (signSubbasis B c) ℓ).PosSemidef ↔
      ∀ k : Fin L, 2 * k.1 ≤ L → (dftFreqBlock (fun j l m ↦ (g j l m : ℂ)) k).PosSemidef := by
  intro g; rw [posSemidef_signSubbasis_nonzero_orbit_eq (trans1DPerm (L := L)) trans1DPerm_add e he
    heta him (fun k u ↦ trans1D_def k ▸ hinv k u) (blockCirculant fun j l m ↦ (g j l m : ℂ))
    (fun _ _ _ _ ↦ by
      simp [blockCirculant_apply, Matrix.transpose_apply, Matrix.circulant_apply, g]),
    posSemidef_blockCirculant_ofReal_iff_half]
/-- **1D Real Halved DFT Reduction (zero bordered orbit-decomposed sign block).** -/
theorem posSemidef_signSubbasis_zero_of_orbit1D {t : ℕ} {B : Finset (PauliString L)}
    (e : Unit ⊕ (Fin t × Fin L) ≃ signSubbasis B 0) (he0 : (e (inl ())).1 = fun _ ↦ none)
    (he : ∀ j r, (e (inr (j, r))).1 = (e (inr (j, 0))).1 ∘ (trans1DPerm r).symm)
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (heta : ∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0)
    (him : ∀ p, (ℓ (pauliMonomial p)).im = 0) (hinv : ∀ k : Fin L, ∀ u, ℓ (trans1D k u) = ℓ u)
    (h1 : ℓ 1 = 1) : let b : Fin t → ℝ := fun j ↦ (ℓ (pauliMonomial (e (inr (j, 0))).1)).re
    let g : Fin t → Fin t → Fin L → ℝ :=
      fun j l m ↦ parityMoment ℓ (e (inr (j, 0))).1 (e (inr (l, m))).1
    (basisMomentMatrix (signSubbasis B 0) ℓ).PosSemidef ↔ (borderedDftZeroBlock (fun j ↦ (b j : ℂ))
      (fun j l m ↦ (g j l m : ℂ))).PosSemidef ∧ ∀ k : Fin L, k ≠ 0 → 2 * k.1 ≤ L →
      (dftFreqBlock (fun j l m ↦ (g j l m : ℂ)) k).PosSemidef := by
  intro b g; rw [posSemidef_signSubbasis_zero_orbit_eq (trans1DPerm (L := L)) trans1DPerm_add e
    he0 he heta him (fun k u ↦ trans1D_def k ▸ hinv k u) h1 b (fun _ ↦ rfl) (blockCirculant fun j
    l m ↦ (g j l m : ℂ)) (fun _ _ _ _ ↦ by
      simp [blockCirculant_apply, Matrix.transpose_apply, Matrix.circulant_apply, g]),
    ← borderedBlockCirculant_def (fun j ↦ (b j : ℂ)),
    posSemidef_borderedBlockCirculant_ofReal_iff_half]
/-- **1D Real Halved DFT Reduction on Nonzero Sparse Sign Blocks.** -/
theorem posSemidef_signSubbasis_nonzero_sparseBasis1D_iff_dft_half {d r : ℕ} (hd : d < L)
    (hr : 2 * r < L) {c : Fin 4} (hc : c ≠ 0) :
    ∃ (s : ℕ) (e : Fin s × Fin L ≃ signSubbasis (sparseBasis1D L d r) c),
      s = (signSubbasis (sparseBasis1D L d r) c).card / L ∧
      (∀ j m, (e (j, m)).1 = (e (j, 0)).1 ∘ (trans1DPerm m).symm) ∧
      ∀ {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ},
        (∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) →
        (∀ p, (ℓ (pauliMonomial p)).im = 0) →
        (∀ k : Fin L, ∀ u, ℓ (trans1D k u) = ℓ u) →
        let g : Fin s → Fin s → Fin L → ℝ :=
          fun j l m ↦ parityMoment ℓ (e (j, 0)).1 (e (l, m)).1
        (basisMomentMatrix (signSubbasis (sparseBasis1D L d r) c) ℓ).PosSemidef ↔
          ∀ k : Fin L, 2 * k.1 ≤ L →
            (dftFreqBlock (fun j l m ↦ (g j l m : ℂ)) k).PosSemidef := by
  obtain ⟨s, e, he⟩ := orbit_sparse1D hd hr hc
  have hs : s = (signSubbasis (sparseBasis1D L d r) c).card / L := by
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
    rw [← hcard, Nat.mul_div_left _ (NeZero.pos L)]
  exact ⟨s, e, hs, he, fun heta him hinv ↦
    posSemidef_signSubbasis_nonzero_of_orbit1D e he heta him hinv⟩
/-- **1D Real Halved DFT Reduction on Zero Bordered Sparse Sign Block.** -/
theorem posSemidef_signSubbasis_zero_sparseBasis1D_iff_dft_half {d r : ℕ} (hd : d < L)
    (hr : 2 * r < L) :
    ∃ (t : ℕ) (e : Unit ⊕ (Fin t × Fin L) ≃ signSubbasis (sparseBasis1D L d r) 0),
      t = ((signSubbasis (sparseBasis1D L d r) 0).card - 1) / L ∧
      (e (inl ())).1 = (fun _ ↦ none) ∧
      (∀ j m, (e (inr (j, m))).1 = (e (inr (j, 0))).1 ∘ (trans1DPerm m).symm) ∧
      ∀ {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ},
        (∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) →
        (∀ p, (ℓ (pauliMonomial p)).im = 0) →
        (∀ k : Fin L, ∀ u, ℓ (trans1D k u) = ℓ u) →
        ℓ 1 = 1 →
        let b : Fin t → ℝ := fun j ↦ (ℓ (pauliMonomial (e (inr (j, 0))).1)).re
        let g : Fin t → Fin t → Fin L → ℝ :=
          fun j l m ↦ parityMoment ℓ (e (inr (j, 0))).1 (e (inr (l, m))).1
        (basisMomentMatrix (signSubbasis (sparseBasis1D L d r) 0) ℓ).PosSemidef ↔
          (borderedDftZeroBlock (fun j ↦ (b j : ℂ)) (fun j l m ↦ (g j l m : ℂ))).PosSemidef ∧
            ∀ k : Fin L, k ≠ 0 → 2 * k.1 ≤ L →
              (dftFreqBlock (fun j l m ↦ (g j l m : ℂ)) k).PosSemidef := by
  obtain ⟨t, e, he0, he⟩ := borderedOrbit_sparse1D hd hr
  have ht : t = ((signSubbasis (sparseBasis1D L d r) 0).card - 1) / L := by
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe] at hcard
    rw [← hcard, Nat.add_sub_cancel_left, Nat.mul_div_left _ (NeZero.pos L)]
  exact ⟨t, e, ht, he0, he, fun heta him hinv h1 ↦
    posSemidef_signSubbasis_zero_of_orbit1D e he0 he heta him hinv h1⟩
/-- **2D Conjugate-Symmetry Halving (bordered):** real 2D BCCB PSDness halves to `2*k₁ ≤ L`. -/
theorem posSemidef_borderedBlockCirculant2D_ofReal_iff_half {t : ℕ} (b : Fin t → ℝ)
    (c : Fin t → Fin t → Fin L → Fin L → ℝ) :
    (borderedBlockCirculant2D (fun j ↦ (b j : ℂ))
        (fun a d r₁ r₂ ↦ (c a d r₁ r₂ : ℂ))).PosSemidef ↔
      (borderedDftZeroBlock2D (fun j ↦ (b j : ℂ)) (fun a d r₁ r₂ ↦ (c a d r₁ r₂ : ℂ))).PosSemidef
        ∧ ∀ k₁ k₂ : Fin L, (k₁, k₂) ≠ (0, 0) → 2 * k₁.1 ≤ L →
          (dftFreqBlock2D (fun a d r₁ r₂ ↦ (c a d r₁ r₂ : ℂ)) k₁ k₂).PosSemidef := by
  rw [posSemidef_borderedBlockCirculant2D_iff]
  refine ⟨fun ⟨h0, hnz⟩ ↦ ⟨h0, fun k₁ k₂ hne _ ↦ hnz k₁ k₂ hne⟩, fun ⟨h0, hnz⟩ ↦ ⟨h0, fun k₁ k₂
    hne ↦ ?_⟩⟩; by_cases hle : 2 * k₁.1 ≤ L; · exact hnz k₁ k₂ hne hle
  have hle' : 2 * (-k₁).1 ≤ L := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := k₁.2; omega)]; omega
  have hpsd := hnz (-k₁) (-k₂) (by simpa using hne) hle'
  rwa [show dftFreqBlock2D (fun a d r₁ r₂ ↦ (c a d r₁ r₂ : ℂ)) (-k₁) (-k₂) =
      (dftFreqBlock2D (fun a d r₁ r₂ ↦ (c a d r₁ r₂ : ℂ)) k₁ k₂).map star from
    Matrix.ext fun _ _ ↦ by simp [dftEigenvalue2D_neg_of_real], posSemidef_map_star_iff] at hpsd
/-- **Two-Round 2D BCCB DFT Reduction (unbordered).** -/
theorem basisMomentMatrix_submatrix_eq_blockCirculant2D {s : ℕ} {B : Finset (PauliString (L * L))}
    (e : Fin s × Fin L × Fin L ≃ B) (he : ∀ j r₁ r₂, (e (j, r₁, r₂)).1 = (e (j, 0, 0)).1 ∘
      (trans2DPerm r₁ r₂).symm) {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ}
    (hinv : ∀ k₁ k₂ : Fin L, ∀ u, ℓ (trans2D k₁ k₂ u) = ℓ u) :
    let c : Fin s → Fin s → Fin L → Fin L → ℂ := fun j l d₁ d₂ ↦
      ℓ (star (pauliMonomial (e (j, 0, 0)).1) * pauliMonomial (e (l, d₁, d₂)).1)
    (basisMomentMatrix B ℓ).submatrix e e = blockCirculant2D c ∧
      ((basisMomentMatrix B ℓ).PosSemidef ↔ ∀ k₁ k₂ : Fin L, (dftFreqBlock2D c k₁ k₂).PosSemidef) :=
  by intro c; have hsub : (basisMomentMatrix B ℓ).submatrix e e = blockCirculant2D c := by
       simpa [Matrix.diagonal_one] using bmm_diag_shift_eq (t2Perm L) trans2DPerm_add e
         (fun j r ↦ he j r.1 r.2) (fun _ ↦ 1) (fun _ _ ↦ rfl)
         (fun k u ↦ trans2D_def k.1 k.2 ▸ hinv k.1 k.2 u) (blockCirculant2D c)
         fun _ ⟨_, _⟩ _ ⟨_, _⟩ ↦ by simp [blockCirculant2D_apply, c, Prod.zero_eq_mk]
     exact ⟨hsub, by
       rw [← Matrix.posSemidef_submatrix_equiv e, hsub, posSemidef_blockCirculant2D_iff]⟩
/-- **Two-Round 2D BCCB DFT Reduction (bordered).** -/
theorem basisMomentMatrix_submatrix_eq_borderedBlockCirculant2D {t : ℕ}
    {B : Finset (PauliString (L * L))} (e : Unit ⊕ (Fin t × Fin L × Fin L) ≃ B)
    (he0 : (e (inl ())).1 = fun _ ↦ none) (he : ∀ j r₁ r₂, (e (inr (j, r₁, r₂))).1 =
      (e (inr (j, 0, 0))).1 ∘ (trans2DPerm r₁ r₂).symm) {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ}
    (h1 : ℓ 1 = 1) (hinv : ∀ k₁ k₂ : Fin L, ∀ u, ℓ (trans2D k₁ k₂ u) = ℓ u) :
    let b : Fin t → ℂ := fun j ↦ ℓ (pauliMonomial (e (inr (j, 0, 0))).1)
    let c : Fin t → Fin t → Fin L → Fin L → ℂ := fun j l d₁ d₂ ↦
      ℓ (star (pauliMonomial (e (inr (j, 0, 0))).1) * pauliMonomial (e (inr (l, d₁, d₂))).1)
    (basisMomentMatrix B ℓ).submatrix e e = borderedBlockCirculant2D b c ∧
      ((basisMomentMatrix B ℓ).PosSemidef ↔ (borderedDftZeroBlock2D b c).PosSemidef ∧
        ∀ k₁ k₂ : Fin L, (k₁, k₂) ≠ (0, 0) → (dftFreqBlock2D c k₁ k₂).PosSemidef) := by
  intro b c; have hsub : (basisMomentMatrix B ℓ).submatrix e e = borderedBlockCirculant2D b c := by
    rw [borderedBlockCirculant2D_def]; simpa [Matrix.diagonal_one] using bmm_diag_bordered_eq
      (t2Perm L) trans2DPerm_add e he0 (fun j r ↦ he j r.1 r.2) (fun _ ↦ 1) rfl (fun _ _ ↦ rfl) h1
      (fun k u ↦ trans2D_def k.1 k.2 ▸ hinv k.1 k.2 u) b
      (fun _ ↦ by simp [b, Prod.zero_eq_mk]) (fun _ ↦ by simp [b, Prod.zero_eq_mk])
      (blockCirculant2D c) fun _ ⟨_, _⟩ _ ⟨_, _⟩ ↦ by
        simp [blockCirculant2D_apply, c, Prod.zero_eq_mk]
  exact ⟨hsub, by
    rw [← Matrix.posSemidef_submatrix_equiv e, hsub, posSemidef_borderedBlockCirculant2D_iff]⟩
/-- **2D Real Halved DFT Reduction (nonzero 2D orbit-decomposed sign block).** -/
theorem posSemidef_signSubbasis_nonzero_of_orbit2D {s : ℕ} {B : Finset (PauliString (L * L))}
    {c : Fin 4} (e : Fin s × Fin L × Fin L ≃ signSubbasis B c) (he : ∀ j r₁ r₂, (e (j, r₁, r₂)).1
    = (e (j, 0, 0)).1 ∘ (trans2DPerm r₁ r₂).symm) {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ}
    (heta : ∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) (him : ∀ p,
    (ℓ (pauliMonomial p)).im = 0) (hinv : ∀ k₁ k₂ : Fin L, ∀ u, ℓ (trans2D k₁ k₂ u) = ℓ u) :
    let g : Fin s → Fin s → Fin L → Fin L → ℝ :=
      fun j l m₁ m₂ ↦ parityMoment ℓ (e (j, 0, 0)).1 (e (l, m₁, m₂)).1
    (basisMomentMatrix (signSubbasis B c) ℓ).PosSemidef ↔ ∀ k₁ k₂ : Fin L, 2 * k₁.1 ≤ L →
      (dftFreqBlock2D (fun j l m₁ m₂ ↦ (g j l m₁ m₂ : ℂ)) k₁ k₂).PosSemidef := by
  intro g; rw [posSemidef_signSubbasis_nonzero_orbit_eq (t2Perm L) trans2DPerm_add e (fun j r ↦
    he j r.1 r.2) heta him (fun k u ↦ trans2D_def k.1 k.2 ▸ hinv k.1 k.2 u) (blockCirculant2D fun j
    l m₁ m₂ ↦ (g j l m₁ m₂ : ℂ)) (fun _ ⟨_, _⟩ _ ⟨_, _⟩ ↦ by simp [blockCirculant2D_apply, g,
    Prod.zero_eq_mk]), posSemidef_blockCirculant2D_ofReal_iff_half]
/-- **2D Real Halved DFT Reduction (zero bordered 2D orbit-decomposed sign block).** -/
theorem posSemidef_signSubbasis_zero_of_orbit2D {t : ℕ} {B : Finset (PauliString (L * L))}
    (e : Unit ⊕ (Fin t × Fin L × Fin L) ≃ signSubbasis B 0) (he0 : (e (inl ())).1 = fun _ ↦ none)
    (he : ∀ j r₁ r₂, (e (inr (j, r₁, r₂))).1 = (e (inr (j, 0, 0))).1 ∘ (trans2DPerm r₁ r₂).symm)
    {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ} (heta : ∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p)
    = 0) (him : ∀ p, (ℓ (pauliMonomial p)).im = 0) (hinv : ∀ k₁ k₂ : Fin L, ∀ u, ℓ (trans2D k₁ k₂
    u) = ℓ u) (h1 : ℓ 1 = 1) : let b : Fin t → ℝ := fun j ↦
      (ℓ (pauliMonomial (e (inr (j, 0, 0))).1)).re
    let g : Fin t → Fin t → Fin L → Fin L → ℝ :=
      fun j l m₁ m₂ ↦ parityMoment ℓ (e (inr (j, 0, 0))).1 (e (inr (l, m₁, m₂))).1
    (basisMomentMatrix (signSubbasis B 0) ℓ).PosSemidef ↔ (borderedDftZeroBlock2D (fun j ↦ (b j :
      ℂ)) (fun j l m₁ m₂ ↦ (g j l m₁ m₂ : ℂ))).PosSemidef ∧ ∀ k₁ k₂ : Fin L, (k₁, k₂) ≠ (0, 0) →
      2 * k₁.1 ≤ L → (dftFreqBlock2D (fun j l m₁ m₂ ↦ (g j l m₁ m₂ : ℂ)) k₁ k₂).PosSemidef := by
  intro b g; rw [posSemidef_signSubbasis_zero_orbit_eq (t2Perm L) trans2DPerm_add e he0 (fun j r ↦
    he j r.1 r.2) heta him (fun k u ↦ trans2D_def k.1 k.2 ▸ hinv k.1 k.2 u) h1 b (fun _ ↦ rfl)
    (blockCirculant2D fun j l m₁ m₂ ↦ (g j l m₁ m₂ : ℂ)) (fun _ ⟨_, _⟩ _ ⟨_, _⟩ ↦ by simp
    [blockCirculant2D_apply, g, Prod.zero_eq_mk]), ← borderedBlockCirculant2D_def (fun j ↦ (b j :
    ℂ)), posSemidef_borderedBlockCirculant2D_ofReal_iff_half]
end
end DFTBlockDiagonalization

/-! ### 3. `S_3` Pauli-Axis Permutation Symmetry — Proposition 4.8 -/
section AxisPermSymmetry
/-- `S_3`-symmetrizing functional `ℓ̃(u) = (1/6) ∑_{τ ∈ S_3} ℓ(τ(u))`. -/
noncomputable def permSymmetrize {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : PauliAlgebra N →ₗ[ℂ] ℂ :=
  permAvgFunctional ℓ
theorem permSymmetrize_def {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    permSymmetrize ℓ = permAvgFunctional ℓ := (rfl)
@[simp, grind =] theorem permSymmetrize_apply {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (u) :
    permSymmetrize ℓ u = (1 / 6 : ℂ) * ∑ τ : Perm PauliAxis, ℓ (permLinEquiv τ u) :=
  permAvgFunctional_apply ℓ u
theorem permSymmetrize_permLinEquiv {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (τ : Perm PauliAxis)
    (u) : permSymmetrize ℓ (permLinEquiv τ u) = permSymmetrize ℓ u :=
  permAvgFunctional_comp_eq ℓ τ u
theorem permSymmetrize_eq_of_fixed {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {H : PauliAlgebra N}
    (hH : ∀ τ : Perm PauliAxis, permLinEquiv τ H = H) : permSymmetrize ℓ H = ℓ H :=
  permAvgFunctional_eq_of_fixed ℓ hH
theorem permSymmetrize_heisenberg1D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) :
    permSymmetrize ℓ (heisenberg1D L) = ℓ (heisenberg1D L) :=
  permSymmetrize_eq_of_fixed ℓ fun τ ↦ permLinEquiv_heisenberg1D τ L
theorem permSymmetrize_heisenbergJ1J2_1D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) (J₂ : ℝ) :
    permSymmetrize ℓ (heisenbergJ1J2_1D L J₂) = ℓ (heisenbergJ1J2_1D L J₂) :=
  permSymmetrize_eq_of_fixed ℓ fun τ ↦ permLinEquiv_heisenbergJ1J2_1D τ L J₂
theorem permSymmetrize_heisenberg2D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    permSymmetrize ℓ (heisenberg2D L) = ℓ (heisenberg2D L) :=
  permSymmetrize_eq_of_fixed ℓ fun τ ↦ permLinEquiv_heisenberg2D τ L
theorem permSymmetrize_heisenbergJ1J2_2D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ)
    (J₂ : ℝ) : permSymmetrize ℓ (heisenbergJ1J2_2D L J₂) = ℓ (heisenbergJ1J2_2D L J₂) :=
  permSymmetrize_eq_of_fixed ℓ fun τ ↦ permLinEquiv_heisenbergJ1J2_2D τ L J₂
/-- Cone `Σ_N^{S}` of `S_3`-invariant sums of Hermitian squares. -/
def permInvariantSOHS (N : ℕ) : Set (PauliAlgebra N) :=
  { f | IsSumOfHermitianSquares f ∧ ∀ τ : Perm PauliAxis, permLinEquiv τ f = f }
@[simp, grind =] theorem mem_permInvariantSOHS_iff {N : ℕ} {f : PauliAlgebra N} :
    f ∈ permInvariantSOHS N ↔
      IsSumOfHermitianSquares f ∧ ∀ τ : Perm PauliAxis, permLinEquiv τ f = f := Iff.rfl
theorem isState_permSymmetrize_of_invariant {N : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (h1 : ℓ 1 = 1)
    (hinv : ∀ g ∈ permInvariantSOHS N, 0 ≤ ℓ g) : IsState (permSymmetrize ℓ) :=
  isState_permAvgFunctional_of_invariant h1 fun _ hg hτ ↦ hinv _ ⟨hg, hτ⟩
theorem isState_permSymmetrize {N : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsState ℓ) :
    IsState (permSymmetrize ℓ) := isState_permAvgFunctional hℓ
/-- State-dual equivalence for the `S_3`-symmetrized cone `Σ_N^{S}`. -/
theorem stateLowerBound_eq_permInvariantSOHS {N : ℕ} {H : PauliAlgebra N}
    (hH : ∀ τ : Perm PauliAxis, permLinEquiv τ H = H) : stateLowerBound H = sInf { r : ℝ |
      ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, ℓ 1 = 1 ∧ (∀ g ∈ permInvariantSOHS N, 0 ≤ ℓ g) ∧
        (∀ u, ℓ (star u) = star (ℓ u)) ∧ (ℓ H).re = r } := by
  rw [stateLowerBound_def]; congr 1; ext r; refine ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ, rfl⟩; exact ⟨ℓ, hℓ.map_one, fun _ hg ↦
      hℓ.apply_nonneg_of_isSumOfHermitianSquares hg.1, fun u ↦ hℓ.map_star u, rfl⟩
  · rintro ⟨ℓ, h1, hinv, _, rfl⟩; exact ⟨permSymmetrize ℓ,
      isState_permSymmetrize_of_invariant h1 hinv, by rw [permSymmetrize_eq_of_fixed ℓ hH]⟩
/-- **Axis-Permutation Moment Preservation:** `permSymmetrize` preserves `IsMomentFeasible`. -/
theorem isMomentFeasible_permSymmetrize {N d : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible N d ℓ) : IsMomentFeasible N d (permSymmetrize ℓ) := by
  have hℓ' := isMomentFeasible_iff.mp hℓ
  refine isMomentFeasible_iff.mpr ⟨(posSemidef_pauliMomentMatrix_iff_basisMomentMatrix ..).mpr
    (bmm_eq .. ▸ posSemidef_momentMatrixOn_permAvgFunctional (fun τ _ hp ↦
      mem_boundedPauliFinset.mpr ((pauliStringDeg_permPauliString τ _).symm ▸
        mem_boundedPauliFinset.mp hp)) (bmm_eq _ ℓ ▸
      (posSemidef_pauliMomentMatrix_iff_basisMomentMatrix N d ℓ).mp hℓ'.1)), fun u ↦ ?_,
    permAvgFunctional_one hℓ'.2.2⟩
  rw [star_pauliMonomial, permSymmetrize_apply, star_mul, mul_comm, show star (1 / 6 : ℂ) = 1 / 6
    by norm_num, star_sum]; congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [permLinEquiv_pauliMonomial]; simpa [star_pauliMonomial] using
    hℓ'.2.1 ⟨permPauliString τ u.1, (pauliStringDeg_permPauliString τ u.1).symm ▸ u.2⟩
theorem isBasisMomentFeasible_permSymmetrize_sparseBasis1D {L d r : ℕ} [NeZero L]
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible (sparseBasis1D L d r) ℓ) :
    IsBasisMomentFeasible (sparseBasis1D L d r) (permSymmetrize ℓ) :=
  let h := isBasisMomentFeasible_iff.mp hℓ; isBasisMomentFeasible_iff.mpr ⟨bmm_eq _ _ ▸
    posSemidef_momentMatrixOn_permAvgFunctional (fun τ _ ↦ permPauliString_mem_sparseBasis1D τ)
      (bmm_eq _ ℓ ▸ h.1), permAvgFunctional_one h.2⟩
theorem isBasisMomentFeasible_permSymmetrize_sparseBasis2D {L d : ℕ} [NeZero L]
    {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible (sparseBasis2D L d) ℓ) :
    IsBasisMomentFeasible (sparseBasis2D L d) (permSymmetrize ℓ) :=
  let h := isBasisMomentFeasible_iff.mp hℓ; isBasisMomentFeasible_iff.mpr ⟨bmm_eq _ _ ▸
    posSemidef_momentMatrixOn_permAvgFunctional (fun τ _ ↦ permPauliString_mem_sparseBasis2D τ)
      (bmm_eq _ ℓ ▸ h.1), permAvgFunctional_one h.2⟩
/-- **Block Equivalence:** under `S_3`-invariance, sign blocks `1, 2, 3` have equivalent PSD. -/
theorem posSemidef_signSubbasis_one_iff_two_three_basis {N : ℕ} {B : Finset (PauliString N)}
    (hB : ∀ τ : Perm PauliAxis, ∀ p ∈ B, permPauliString τ p ∈ B) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hℓ : ∀ τ x, ℓ (permLinEquiv τ x) = ℓ x) : ((basisMomentMatrix (signSubbasis B 1)
    ℓ).PosSemidef ↔ (basisMomentMatrix (signSubbasis B 2) ℓ).PosSemidef) ∧ ((basisMomentMatrix
    (signSubbasis B 2) ℓ).PosSemidef ↔ (basisMomentMatrix (signSubbasis B 3) ℓ).PosSemidef) := by
  simp only [bmm_eq]; exact posSemidef_signSubbasis_one_iff_two_three hB hℓ
end AxisPermSymmetry

/-! ### 4. Mirror and Dihedral Lattice Symmetries -/
section MirrorAndDihedralSymmetry
/-- 1D mirror-symmetrizing functional `ℓ̃(u) = (1/2)(ℓ(u) + ℓ(ω(u)))`. -/
noncomputable def mirror1DSymmetrize {L : ℕ} (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) :
    PauliAlgebra L →ₗ[ℂ] ℂ :=
  siteGroupAvg (fun b : Bool ↦ if b then mirror1DPerm L else 1) ℓ
theorem mirror1DSymmetrize_def {L : ℕ} (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) : mirror1DSymmetrize ℓ =
    siteGroupAvg (fun b : Bool ↦ if b then mirror1DPerm L else 1) ℓ := (rfl)
@[simp, grind =] theorem mirror1DSymmetrize_apply {L : ℕ} (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) (u) :
    mirror1DSymmetrize ℓ u = (1 / 2 : ℂ) * (ℓ u + ℓ (mirror1D L u)) := by
  simp only [mirror1DSymmetrize_def, siteGroupAvg_apply, Fintype.card_bool, Fintype.sum_bool,
    ↓reduceIte, Bool.false_eq_true, sitePermAut_one, StarAlgEquiv.one_apply, mirror1D_def]
  rw [add_comm (ℓ (sitePermAut (mirror1DPerm L) u))]; norm_num
theorem mirror1DSymmetrize_mirror1D {L : ℕ} (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) (u : PauliAlgebra L) :
    mirror1DSymmetrize ℓ (mirror1D L u) = mirror1DSymmetrize ℓ u := by
  simp only [mirror1DSymmetrize_apply, mirror1D_involutive, add_comm]
theorem mirror1DSymmetrize_eq_of_fixed {L : ℕ} (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) {H : PauliAlgebra L}
    (hH : mirror1D L H = H) : mirror1DSymmetrize ℓ H = ℓ H := by
  simp only [mirror1DSymmetrize_apply, hH]; ring
theorem mirror1DSymmetrize_heisenberg1D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) :
    mirror1DSymmetrize ℓ (heisenberg1D L) = ℓ (heisenberg1D L) :=
  mirror1DSymmetrize_eq_of_fixed ℓ (mirror1D_heisenberg1D L)
theorem mirror1DSymmetrize_heisenbergJ1J2_1D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ)
    (J₂ : ℝ) : mirror1DSymmetrize ℓ (heisenbergJ1J2_1D L J₂) = ℓ (heisenbergJ1J2_1D L J₂) :=
  mirror1DSymmetrize_eq_of_fixed ℓ (mirror1D_heisenbergJ1J2_1D L J₂)
/-- **1D Mirror Moment Preservation:** `mirror1DSymmetrize` preserves `IsMomentFeasible`. -/
theorem isMomentFeasible_mirror1DSymmetrize {L d : ℕ} {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible L d ℓ) : IsMomentFeasible L d (mirror1DSymmetrize ℓ) :=
  isMomentFeasible_siteGroupAvg _ hℓ
theorem isBasisMomentFeasible_mirror1DSymmetrize_sparseBasis1D {L d r : ℕ} [NeZero L]
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible (sparseBasis1D L d r) ℓ) :
    IsBasisMomentFeasible (sparseBasis1D L d r) (mirror1DSymmetrize ℓ) :=
  let h := isBasisMomentFeasible_iff.mp hℓ; let hm := mirror1D_moment_avg (bmm_eq _ ℓ ▸ h.1) h.2
  isBasisMomentFeasible_iff.mpr ⟨bmm_eq _ _ ▸ hm.1, hm.2.1⟩
/-- 2D dihedral-symmetrizing functional `ℓ̃(u) = (1/8) ∑_{ω ∈ D_4} ℓ(ω(u))`. -/
noncomputable def dihedral2DSymmetrize {L : ℕ} (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    PauliAlgebra (L * L) →ₗ[ℂ] ℂ := siteGroupAvg (dihedralSitePerm L) ℓ
theorem dihedral2DSymmetrize_def {L : ℕ} (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    dihedral2DSymmetrize ℓ = siteGroupAvg (dihedralSitePerm L) ℓ := (rfl)
@[simp, grind =] theorem dihedral2DSymmetrize_apply {L : ℕ} (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ)
    (u) : dihedral2DSymmetrize ℓ u = (1 / 8 : ℂ) * ∑ ω : DihedralGroup 4, ℓ (dihedral2D L ω u) := by
  simp only [dihedral2DSymmetrize_def, siteGroupAvg_apply, DihedralGroup.card, dihedral2D_def]
  norm_num
theorem dihedral2DSymmetrize_dihedral2D {L : ℕ} (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ)
    (ω : DihedralGroup 4) (u) : dihedral2DSymmetrize ℓ (dihedral2D L ω u) = dihedral2DSymmetrize ℓ
    u := by rw [dihedral2DSymmetrize_def,
      dihedral2D_def]; exact siteGroupAvg_comp_eq_of_group _ ℓ ω u
theorem dihedral2DSymmetrize_eq_of_fixed {L : ℕ} (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ)
    {H : PauliAlgebra (L * L)} (hH : ∀ ω : DihedralGroup 4, dihedral2D L ω H = H) :
    dihedral2DSymmetrize ℓ H = ℓ H :=
  siteGroupAvg_eq_of_fixed _ ℓ fun ω ↦ dihedral2D_def L ω ▸ hH ω
theorem dihedral2DSymmetrize_heisenberg2D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    dihedral2DSymmetrize ℓ (heisenberg2D L) = ℓ (heisenberg2D L) :=
  dihedral2DSymmetrize_eq_of_fixed ℓ (dihedral2D_heisenberg2D L)
theorem dihedral2DSymmetrize_heisenbergJ1J2_2D {L : ℕ} [NeZero L] (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ)
    (J₂ : ℝ) : dihedral2DSymmetrize ℓ (heisenbergJ1J2_2D L J₂) = ℓ (heisenbergJ1J2_2D L J₂) :=
  dihedral2DSymmetrize_eq_of_fixed ℓ (dihedral2D_heisenbergJ1J2_2D L J₂)
/-- **2D Dihedral Moment Preservation:** `dihedral2DSymmetrize` preserves `IsMomentFeasible`. -/
theorem isMomentFeasible_dihedral2DSymmetrize {L d : ℕ} {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ}
    (hℓ : IsMomentFeasible (L * L) d ℓ) : IsMomentFeasible (L * L) d (dihedral2DSymmetrize ℓ) :=
  isMomentFeasible_siteGroupAvg _ hℓ
theorem isBasisMomentFeasible_dihedral2DSymmetrize_sparseBasis2D {L d : ℕ} [NeZero L]
    {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ} (hℓ : IsBasisMomentFeasible (sparseBasis2D L d) ℓ) :
    IsBasisMomentFeasible (sparseBasis2D L d) (dihedral2DSymmetrize ℓ) :=
  let h := isBasisMomentFeasible_iff.mp hℓ; let hm := dihedral2D_moment_avg (bmm_eq _ ℓ ▸ h.1) h.2
  isBasisMomentFeasible_iff.mpr ⟨bmm_eq _ _ ▸ hm.1, hm.2.1⟩
end MirrorAndDihedralSymmetry

/-! ### 5. Full Combined Symmetry-Reduced Equivalence -/
section FullCombinedSymmetry
private lemma hamSignSig_comp_equiv {N : ℕ} (π : Perm (Fin N)) (p : PauliString N) :
    hamSignSig (p ∘ π.symm) = hamSignSig p := by
  have hac a : axisCount a (p ∘ π.symm) = axisCount a p := by
    rw [axisCount_def, axisCount_def]
    exact Finset.card_bij (fun i _ ↦ π.symm i)
      (fun _ h ↦ by simpa using h) (fun _ _ _ _ h ↦ π.symm.injective h)
      fun j hj ↦ ⟨π j, by simpa using hj, by simp⟩
  simp [hamSignSig_def, hac]
private lemma hamSignSig_permPauliString_iff {N : ℕ} (τ : Perm PauliAxis) (p : PauliString N) :
    hamSignSig (permPauliString τ p) = (1, 1, 1) ↔ hamSignSig p = (1, 1, 1) := by
  have hac a : axisCount a (permPauliString τ p) = axisCount (τ.symm a) p := by
    simp only [axisCount_def, permPauliString_apply]; congr 1; ext i
    cases h : p i with | none => simp [h] | some b => simp [h, Equiv.eq_symm_apply]
  have h1 (q : PauliString N) : hamSignSig q = (1, 1, 1) ↔ ∀ a, (-1 : ℤˣ) ^ axisCount a q = 1 :=
    ⟨fun h a ↦ by simp only [hamSignSig_def, Prod.mk.injEq] at h; cases a <;> tauto,
      fun h ↦ by simp [hamSignSig_def, h .x, h .y, h .z]⟩
  simp only [h1, hac]; exact ⟨fun h a ↦ by simpa using h (τ a), fun h a ↦ h (τ.symm a)⟩
private lemma modelSignClass_permPauliString_zero_iff {N : ℕ} (τ : Perm PauliAxis)
    (p : PauliString N) : modelSignClass (permPauliString τ p) = 0 ↔ modelSignClass p = 0 := by
  have hstr s : stringSign s (permPauliString τ p) = stringSign (s ∘ τ) p := by
    rw [stringSign_def, stringSign_def]
    exact Finset.prod_congr rfl fun i _ ↦ by
      cases h : p i <;> simp [permPauliString_apply, h]
  have hax (q : PauliString N) : modelSignClass q = 0 ↔
      ∀ b : PauliAxis, stringSign (fun c ↦ if c = b then 1 else -1) q = 1 := by
    rw [modelSignClass_eq_zero_iff, modelSignSig_def,
      show sXY = fun c ↦ if c = .z then 1 else -1 from funext fun c ↦ by cases c <;> simp [sXY_def],
      show sYZ = fun c ↦ if c = .x then 1 else -1 from funext fun c ↦ by cases c <;> simp [sYZ_def],
      show sZX = fun c ↦ if c = .y then 1 else -1 from funext fun c ↦ by cases c <;> simp [sZX_def]]
    exact ⟨fun h b ↦ by cases b <;> simp_all, fun h ↦ by simp [h .z, h .x, h .y]⟩
  simp only [hax, hstr, show ∀ b, ((if · = b then (1 : ℤˣ) else -1) ∘ τ) = fun c ↦
    if c = τ.symm b then 1 else -1 from fun b ↦ funext fun c ↦ by simp [Equiv.eq_symm_apply]]
  exact ⟨fun h b ↦ by simpa using h (τ b), fun h b ↦ h (τ.symm b)⟩
private lemma permLinEquiv_sitePermAut {N : ℕ} (τ : Perm PauliAxis) (π : Perm (Fin N)) (u) :
    permLinEquiv τ (sitePermAut π u) = sitePermAut π (permLinEquiv τ u) := by
  rw [eq_sum_pauliCoeff u]; simp [sitePermAut_pauliMonomial, permLinEquiv_pauliMonomial,
    permPauliString_def]; rfl
private lemma mirror1D_trans1D {L : ℕ} [NeZero L] (k : Fin L) (u : PauliAlgebra L) :
    mirror1D L (trans1D k u) = trans1D (-k) (mirror1D L u) := DFunLike.congr_fun
  (pauliAlgebra_hom_ext (f := (mirror1D L).toStarAlgHom.comp (trans1D k).toStarAlgHom)
    (g := (trans1D (-k)).toStarAlgHom.comp (mirror1D L).toStarAlgHom)
    fun i _ ↦ by simp [add_comm (-i) (-k)]) u
private lemma dihedralCoordPerm_add {L : ℕ} [NeZero L] (ω : DihedralGroup 4)
    (p q : Fin L × Fin L) :
    dihedralCoordPerm L ω (p + q) = dihedralCoordPerm L ω p + dihedralCoordPerm L ω q := by
  have hrn (n : ℕ) : ∀ u v, dihedralCoordPerm L (.r n) (u + v) =
      dihedralCoordPerm L (.r n) u + dihedralCoordPerm L (.r n) v := by
    induction n with | zero => simp | succ n ih =>
      intro u v; rw [Nat.cast_succ, add_comm _ 1, ← DihedralGroup.r_mul_r, map_mul, Perm.mul_apply,
        Perm.mul_apply, Perm.mul_apply, ih]; rcases dihedralCoordPerm L (.r n) u with ⟨_, _⟩
      rcases dihedralCoordPerm L (.r n) v with ⟨_, _⟩; simp [dihedralCoordPerm_r_one, add_comm]
  rcases ω with k | k
  · rw [← ZMod.natCast_zmod_val k]; exact hrn k.val p q
  · rw [show DihedralGroup.sr k = .sr 0 * .r k from by simp, map_mul, Perm.mul_apply,
      Perm.mul_apply, Perm.mul_apply, ← ZMod.natCast_zmod_val k, hrn k.val]
    rcases dihedralCoordPerm L (.r k.val) p with ⟨_, _⟩
    rcases dihedralCoordPerm L (.r k.val) q with ⟨_, _⟩; simp [dihedralCoordPerm_sr_zero, add_comm]
private lemma dihedral2D_trans2D {L : ℕ} [NeZero L] (ω : DihedralGroup 4) (k₁ k₂ : Fin L)
    (u : PauliAlgebra (L * L)) : let m := dihedralCoordPerm L ω (k₁, k₂)
    dihedral2D L ω (trans2D k₁ k₂ u) = trans2D m.1 m.2 (dihedral2D L ω u) := by
  intro m; refine DFunLike.congr_fun (pauliAlgebra_hom_ext (f := (dihedral2D L ω).toStarAlgHom.comp
    (trans2D k₁ k₂).toStarAlgHom) (g := (trans2D m.1 m.2).toStarAlgHom.comp
    (dihedral2D L ω).toStarAlgHom) fun s _ ↦ ?_) u
  obtain ⟨⟨i, j⟩, rfl⟩ := (site2DEquiv L).surjective s
  simp only [StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply, dihedral2D_def, trans2D_def,
    sitePermAut_sigma, trans2DPerm_apply_site2DEquiv, dihedralSitePerm_apply_site2DEquiv]
  rw [← Prod.mk.eta (p := dihedralCoordPerm L ω (i, j)), trans2DPerm_apply_site2DEquiv,
    show (i + k₁, j + k₂) = (i, j) + (k₁, k₂) from rfl, dihedralCoordPerm_add]; rfl
private lemma siteGroupAvg_isSignConjReduced {N : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (π : κ → Perm (Fin N)) {B : Finset (PauliString N)} (hB : ∀ k, ∀ p ∈ B, p ∘ (π k).symm ∈ B)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hred : IsSignConjReduced B ℓ) :
    IsSignConjReduced B (siteGroupAvg π ℓ) := by
  obtain ⟨hxi, heta, him, hblk, h1⟩ := isSignConjReduced_iff.mp hred
  refine isSignConjReduced_iff.mpr ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p ↦ ?_, fun i ↦ ?_,
    siteGroupAvg_one π h1⟩
  · rw [siteGroupAvg_apply, Finset.sum_eq_zero, mul_zero]
    intro k _; rw [sitePermAut_pauliMonomial]; exact hxi _ (by rwa [modelSignClass_comp_equiv])
  · rw [siteGroupAvg_apply, Finset.sum_eq_zero, mul_zero]
    intro k _; rw [sitePermAut_pauliMonomial]; exact heta _ (by rwa [hamSignSig_comp_equiv])
  · rw [siteGroupAvg_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im,
      Complex.ofReal_im, zero_mul, add_zero]; simp [sitePermAut_pauliMonomial, him]
  · exact posSemidef_realBlock_of_signSubbasis B i (bmm_eq .. ▸
      posSemidef_momentMatrixOn_siteGroupAvg π (fun k _ hp ↦ comp_equiv_mem_signSubbasis (π k)
      (hB k) i hp) (bmm_eq .. ▸ (posSemidef_signSubbasis_iff_realBlock B i heta him).mpr (hblk i)))
private lemma permSymmetrize_isSignConjReduced {N : ℕ} {B : Finset (PauliString N)}
    (hB : ∀ τ : Perm PauliAxis, ∀ p ∈ B, permPauliString τ p ∈ B) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hred : IsSignConjReduced B ℓ) : IsSignConjReduced B (permSymmetrize ℓ) := by
  obtain ⟨hxi, heta, him, hblk, h1⟩ := isSignConjReduced_iff.mp hred
  have hM : (basisMomentMatrix B (permSymmetrize ℓ)).PosSemidef := bmm_eq B _ ▸
    posSemidef_momentMatrixOn_permAvgFunctional hB (bmm_eq B ℓ ▸
      ((posSemidef_basisMomentMatrix_iff_forall_signSubbasis B hxi).mpr fun i ↦
        (posSemidef_signSubbasis_iff_realBlock B i heta him).mpr (hblk i)))
  refine isSignConjReduced_iff.mpr ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p ↦ ?_, fun i ↦ ?_,
    permAvgFunctional_one h1⟩
  · rw [permSymmetrize_apply, Finset.sum_eq_zero, mul_zero]
    intro τ _; rw [permLinEquiv_pauliMonomial]
    exact hxi _ (mt (modelSignClass_permPauliString_zero_iff τ p).mp hp)
  · rw [permSymmetrize_apply, Finset.sum_eq_zero, mul_zero]
    intro τ _; rw [permLinEquiv_pauliMonomial]
    exact heta _ (mt (hamSignSig_permPauliString_iff τ p).mp hp)
  · rw [permSymmetrize_apply, show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num, Complex.mul_im,
      Complex.ofReal_im, zero_mul, add_zero]; simp [permLinEquiv_pauliMonomial, him]
  · let f : signSubbasis B i → B := fun v ↦ ⟨v.1, (mem_signSubbasis.mp v.2).1⟩
    exact posSemidef_realBlock_of_signSubbasis B i (by
      rw [show basisMomentMatrix (signSubbasis B i) (permSymmetrize ℓ) =
        (basisMomentMatrix B (permSymmetrize ℓ)).submatrix f f from Matrix.ext fun _ _ ↦ by
          simp [basisMomentMatrix_apply, f]]
      exact hM.submatrix f)

/-- Sign- and conjugate-reduced conditions on the two `S_3`-representative blocks `0, 1`. -/
def IsSignConjReducedTwoBlocks {N : ℕ} (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) :
    Prop :=
  (∀ p, modelSignClass p ≠ 0 → ℓ (pauliMonomial p) = 0) ∧
  (∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) ∧
  (∀ p, (ℓ (pauliMonomial p)).im = 0) ∧
  (∀ i : Fin 4, i = 0 ∨ i = 1 → (Matrix.fromBlocks ((signBlockA B i ℓ).map Complex.re)
    ((signBlockD B i ℓ).map Complex.re) ((signBlockD B i ℓ).map Complex.re)ᴴ
    ((signBlockE B i ℓ).map Complex.re)).PosSemidef) ∧ ℓ 1 = 1
@[simp, grind =] theorem isSignConjReducedTwoBlocks_iff {N : ℕ} (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : IsSignConjReducedTwoBlocks B ℓ ↔ (∀ p, modelSignClass p ≠ 0 →
      ℓ (pauliMonomial p) = 0) ∧ (∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) ∧
      (∀ p, (ℓ (pauliMonomial p)).im = 0) ∧ (∀ i : Fin 4, i = 0 ∨ i = 1 → (Matrix.fromBlocks
      ((signBlockA B i ℓ).map Complex.re) ((signBlockD B i ℓ).map Complex.re) ((signBlockD B i
      ℓ).map Complex.re)ᴴ ((signBlockE B i ℓ).map Complex.re)).PosSemidef) ∧ ℓ 1 = 1 := Iff.rfl
/-- Full 1D symmetry-reduced predicate (sign, conjugation, translation, `S_3`, mirror). -/
def IsFullSymmReduced1D (L : ℕ) [NeZero L] (B : Finset (PauliString L))
    (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) : Prop :=
  IsSignConjReducedTwoBlocks B ℓ ∧ (∀ k : Fin L, ∀ u, ℓ (trans1D k u) = ℓ u) ∧
  (∀ τ : Perm PauliAxis, ∀ u, ℓ (permLinEquiv τ u) = ℓ u) ∧ (∀ u, ℓ (mirror1D L u) = ℓ u)
@[simp, grind =] theorem isFullSymmReduced1D_iff (L : ℕ) [NeZero L] (B : Finset (PauliString L))
    (ℓ : PauliAlgebra L →ₗ[ℂ] ℂ) : IsFullSymmReduced1D L B ℓ ↔ IsSignConjReducedTwoBlocks B ℓ ∧
      (∀ k : Fin L, ∀ u, ℓ (trans1D k u) = ℓ u) ∧ (∀ τ : Perm PauliAxis, ∀ u,
      ℓ (permLinEquiv τ u) = ℓ u) ∧ (∀ u, ℓ (mirror1D L u) = ℓ u) := Iff.rfl
/-- Full 2D symmetry-reduced predicate (sign, conjugation, translation, `S_3`, dihedral). -/
def IsFullSymmReduced2D (L : ℕ) [NeZero L] (B : Finset (PauliString (L * L)))
    (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) : Prop :=
  IsSignConjReducedTwoBlocks B ℓ ∧ (∀ k₁ k₂ : Fin L, ∀ u, ℓ (trans2D k₁ k₂ u) = ℓ u) ∧
  (∀ τ : Perm PauliAxis, ∀ u, ℓ (permLinEquiv τ u) = ℓ u) ∧
  (∀ ω : DihedralGroup 4, ∀ u, ℓ (dihedral2D L ω u) = ℓ u)
@[simp, grind =] theorem isFullSymmReduced2D_iff (L : ℕ) [NeZero L]
    (B : Finset (PauliString (L * L))) (ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ) :
    IsFullSymmReduced2D L B ℓ ↔ IsSignConjReducedTwoBlocks B ℓ ∧
      (∀ k₁ k₂ : Fin L, ∀ u, ℓ (trans2D k₁ k₂ u) = ℓ u) ∧ (∀ τ : Perm PauliAxis, ∀ u,
      ℓ (permLinEquiv τ u) = ℓ u) ∧ (∀ ω : DihedralGroup 4, ∀ u, ℓ (dihedral2D L ω u) = ℓ u) :=
  Iff.rfl
private lemma isSignConjReduced_of_two_blocks {N : ℕ} {B : Finset (PauliString N)}
    (hB : ∀ τ : Perm PauliAxis, ∀ p ∈ B, permPauliString τ p ∈ B) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (htwo : IsSignConjReducedTwoBlocks B ℓ) (hperm : ∀ τ, ∀ u, ℓ (permLinEquiv τ u) = ℓ u) :
    IsSignConjReduced B ℓ := by
  obtain ⟨hxi, heta, him, hblk, h1⟩ := (isSignConjReducedTwoBlocks_iff B ℓ).mp htwo
  have hM1 := (posSemidef_signSubbasis_iff_realBlock B 1 heta him).mpr (hblk 1 (.inr rfl))
  have ⟨h12, h23⟩ := posSemidef_signSubbasis_one_iff_two_three_basis hB hperm
  refine isSignConjReduced_iff.mpr ⟨hxi, heta, him, fun i ↦ ?_, h1⟩; fin_cases i
  exacts [hblk 0 (.inl rfl), hblk 1 (.inr rfl), posSemidef_realBlock_of_signSubbasis B 2
    (h12.mp hM1), posSemidef_realBlock_of_signSubbasis B 3 (h23.mp (h12.mp hM1))]
theorem isSignConjReduced_of_isFullSymmReduced1D {L : ℕ} [NeZero L] {B : Finset (PauliString L)}
    (hB : ∀ τ, ∀ p ∈ B, permPauliString τ p ∈ B) {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ}
    (h : IsFullSymmReduced1D L B ℓ) : IsSignConjReduced B ℓ :=
  isSignConjReduced_of_two_blocks hB h.1 h.2.2.1
theorem isSignConjReduced_of_isFullSymmReduced2D {L : ℕ} [NeZero L]
    {B : Finset (PauliString (L * L))} (hB : ∀ τ, ∀ p ∈ B, permPauliString τ p ∈ B)
    {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ} (h : IsFullSymmReduced2D L B ℓ) : IsSignConjReduced B ℓ :=
  isSignConjReduced_of_two_blocks hB h.1 h.2.2.1
private lemma fullSymmetrize1D_reduced {L : ℕ} [NeZero L] {B : Finset (PauliString L)}
    (hBt : ∀ k : Fin L, ∀ p ∈ B, p ∘ (trans1DPerm k).symm ∈ B)
    (hBm : ∀ p ∈ B, p ∘ (mirror1DPerm L).symm ∈ B) (hBp : ∀ τ, ∀ p ∈ B, permPauliString τ p ∈ B)
    {ℓ : PauliAlgebra L →ₗ[ℂ] ℂ} (hred : IsSignConjReduced B ℓ) :
    IsFullSymmReduced1D L B (permSymmetrize (mirror1DSymmetrize (trans1DSymmetrize ℓ))) := by
  have h1 := trans1DSymmetrize_def ℓ ▸ siteGroupAvg_isSignConjReduced _ hBt hred
  have h2 := mirror1DSymmetrize_def (trans1DSymmetrize ℓ) ▸
    siteGroupAvg_isSignConjReduced _ (fun b _ hp ↦ by cases b; exacts [hp, hBm _ hp]) h1
  obtain ⟨h3xi, h3eta, h3im, h3blk, h3_1⟩ :=
    isSignConjReduced_iff.mp (permSymmetrize_isSignConjReduced hBp h2)
  refine ⟨⟨h3xi, h3eta, h3im, fun i _ ↦ h3blk i, h3_1⟩, fun k u ↦ ?_,
    fun τ u ↦ permSymmetrize_permLinEquiv _ τ u, fun u ↦ ?_⟩
  · simp only [permSymmetrize_apply]; congr 1; exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [trans1D_def, permLinEquiv_sitePermAut, ← trans1D_def, mirror1DSymmetrize_apply,
        mirror1D_trans1D, trans1DSymmetrize_trans1D, trans1DSymmetrize_trans1D,
        ← mirror1DSymmetrize_apply]
  · simp only [permSymmetrize_apply]; congr 1; exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [mirror1D_def, permLinEquiv_sitePermAut, ← mirror1D_def, mirror1DSymmetrize_mirror1D]
private lemma fullSymmetrize2D_reduced {L : ℕ} [NeZero L] {B : Finset (PauliString (L * L))}
    (hBt : ∀ k₁ k₂ : Fin L, ∀ p ∈ B, p ∘ (trans2DPerm k₁ k₂).symm ∈ B)
    (hBd : ∀ ω : DihedralGroup 4, ∀ p ∈ B, p ∘ (dihedralSitePerm L ω).symm ∈ B)
    (hBp : ∀ τ, ∀ p ∈ B, permPauliString τ p ∈ B) {ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ}
    (hred : IsSignConjReduced B ℓ) :
    IsFullSymmReduced2D L B (permSymmetrize (dihedral2DSymmetrize (trans2DSymmetrize ℓ))) := by
  have h1 := trans2DSymmetrize_def ℓ ▸
    siteGroupAvg_isSignConjReduced (t2Perm L) (fun p ↦ hBt p.1 p.2) hred
  have h2 := dihedral2DSymmetrize_def (trans2DSymmetrize ℓ) ▸
    siteGroupAvg_isSignConjReduced _ hBd h1
  obtain ⟨h3xi, h3eta, h3im, h3blk, h3_1⟩ :=
    isSignConjReduced_iff.mp (permSymmetrize_isSignConjReduced hBp h2)
  refine ⟨⟨h3xi, h3eta, h3im, fun i _ ↦ h3blk i, h3_1⟩, fun k₁ k₂ u ↦ ?_,
    fun τ u ↦ permSymmetrize_permLinEquiv _ τ u, fun ω u ↦ ?_⟩
  · simp only [permSymmetrize_apply, dihedral2DSymmetrize_apply]; congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_; congr 1; exact Finset.sum_congr rfl fun ω _ ↦ by
      rw [trans2D_def, permLinEquiv_sitePermAut, ← trans2D_def, dihedral2D_trans2D,
        trans2DSymmetrize_trans2D]
  · simp only [permSymmetrize_apply]; congr 1; exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [dihedral2D_def, permLinEquiv_sitePermAut, ← dihedral2D_def,
        dihedral2DSymmetrize_dihedral2D]
private lemma sInf_signConj_eq_full1D {L : ℕ} [NeZero L] (B : Finset (PauliString L))
    (hBt : ∀ k : Fin L, ∀ p ∈ B, p ∘ (trans1DPerm k).symm ∈ B)
    (hBm : ∀ p ∈ B, p ∘ (mirror1DPerm L).symm ∈ B) (hBp : ∀ τ, ∀ p ∈ B, permPauliString τ p ∈ B)
    {H : PauliAlgebra L} (hT : ∀ k, trans1D k H = H) (hM : mirror1D L H = H)
    (hP : ∀ τ, permLinEquiv τ H = H) : sInf { r : ℝ | ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ,
      IsSignConjReduced B ℓ ∧ (ℓ H).re = r } = sInf { r : ℝ | ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ,
      IsFullSymmReduced1D L B ℓ ∧ (ℓ H).re = r } := by
  congr 1; ext r; refine ⟨?_, fun ⟨ℓ, h, hr⟩ ↦ ⟨ℓ, isSignConjReduced_of_isFullSymmReduced1D hBp h,
    hr⟩⟩; rintro ⟨ℓ, hred, rfl⟩; exact ⟨_, fullSymmetrize1D_reduced hBt hBm hBp hred, by rw
    [permSymmetrize_eq_of_fixed _ hP, mirror1DSymmetrize_eq_of_fixed _ hM,
      trans1DSymmetrize_eq_of_fixed _ hT]⟩
private lemma sInf_signConj_eq_full2D {L : ℕ} [NeZero L] (B : Finset (PauliString (L * L)))
    (hBt : ∀ k₁ k₂ : Fin L, ∀ p ∈ B, p ∘ (trans2DPerm k₁ k₂).symm ∈ B)
    (hBd : ∀ ω : DihedralGroup 4, ∀ p ∈ B, p ∘ (dihedralSitePerm L ω).symm ∈ B)
    (hBp : ∀ τ, ∀ p ∈ B, permPauliString τ p ∈ B) {H : PauliAlgebra (L * L)}
    (hT : ∀ k₁ k₂, trans2D k₁ k₂ H = H) (hD : ∀ ω, dihedral2D L ω H = H)
    (hP : ∀ τ, permLinEquiv τ H = H) : sInf { r : ℝ | ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ,
      IsSignConjReduced B ℓ ∧ (ℓ H).re = r } = sInf { r : ℝ | ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ,
      IsFullSymmReduced2D L B ℓ ∧ (ℓ H).re = r } := by
  congr 1; ext r; refine ⟨?_, fun ⟨ℓ, h, hr⟩ ↦ ⟨ℓ, isSignConjReduced_of_isFullSymmReduced2D hBp h,
    hr⟩⟩; rintro ⟨ℓ, hred, rfl⟩; exact ⟨_, fullSymmetrize2D_reduced hBt hBd hBp hred, by rw
    [permSymmetrize_eq_of_fixed _ hP, dihedral2DSymmetrize_eq_of_fixed _ hD,
      trans2DSymmetrize_eq_of_fixed _ hT]⟩

/-- **Full Combined 1D Symmetry Reduction (`basisMomentLowerBound`).** -/
theorem basisMomentLowerBound_eq_fullSymmReduced1D {L : ℕ} [NeZero L] (B : Finset (PauliString L))
    (hBt : ∀ k : Fin L, ∀ p ∈ B, p ∘ (trans1DPerm k).symm ∈ B)
    (hBm : ∀ p ∈ B, p ∘ (mirror1DPerm L).symm ∈ B) (hBp : ∀ τ, ∀ p ∈ B, permPauliString τ p ∈ B)
    {H : PauliAlgebra L} (hH_sa : IsSelfAdjoint H) (hxy : signFlipXY L H = H)
    (hyz : signFlipYZ L H = H) (hzx : signFlipZX L H = H) (ht : ∀ a, hamSignFlip a H = H)
    (hT : ∀ k, trans1D k H = H) (hM : mirror1D L H = H) (hP : ∀ τ, permLinEquiv τ H = H) :
    basisMomentLowerBound H B = sInf { r : ℝ | ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ,
      IsFullSymmReduced1D L B ℓ ∧ (ℓ H).re = r } :=
  (basisMomentLowerBound_eq_signConjReduced B hH_sa hxy hyz hzx ht).trans
    (sInf_signConj_eq_full1D B hBt hBm hBp hT hM hP)
/-- **Full Combined 2D Symmetry Reduction (`basisMomentLowerBound`).** -/
theorem basisMomentLowerBound_eq_fullSymmReduced2D {L : ℕ} [NeZero L]
    (B : Finset (PauliString (L * L)))
    (hBt : ∀ k₁ k₂ : Fin L, ∀ p ∈ B, p ∘ (trans2DPerm k₁ k₂).symm ∈ B)
    (hBd : ∀ ω : DihedralGroup 4, ∀ p ∈ B, p ∘ (dihedralSitePerm L ω).symm ∈ B)
    (hBp : ∀ τ, ∀ p ∈ B, permPauliString τ p ∈ B) {H : PauliAlgebra (L * L)}
    (hH_sa : IsSelfAdjoint H) (hxy : signFlipXY (L * L) H = H) (hyz : signFlipYZ (L * L) H = H)
    (hzx : signFlipZX (L * L) H = H) (ht : ∀ a, hamSignFlip a H = H)
    (hT : ∀ k₁ k₂, trans2D k₁ k₂ H = H) (hD : ∀ ω, dihedral2D L ω H = H)
    (hP : ∀ τ, permLinEquiv τ H = H) : basisMomentLowerBound H B = sInf { r : ℝ |
      ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ, IsFullSymmReduced2D L B ℓ ∧ (ℓ H).re = r } :=
  (basisMomentLowerBound_eq_signConjReduced B hH_sa hxy hyz hzx ht).trans
    (sInf_signConj_eq_full2D B hBt hBd hBp hT hD hP)
theorem momentLowerBound_eq_fullSymmReduced1D {L : ℕ} [NeZero L] (d : ℕ) {H : PauliAlgebra L}
    (hsa : IsSelfAdjoint H) (hxy : signFlipXY L H = H) (hyz : signFlipYZ L H = H)
    (hzx : signFlipZX L H = H) (ht : ∀ a, hamSignFlip a H = H) (hT : ∀ k, trans1D k H = H)
    (hM : mirror1D L H = H) (hP : ∀ τ, permLinEquiv τ H = H) : momentLowerBound H d = sInf
      { r : ℝ | ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ,
        IsFullSymmReduced1D L (boundedPauliFinset L d) ℓ ∧ (ℓ H).re = r } :=
  (momentLowerBound_eq_signConjReduced d hsa hxy hyz hzx ht).trans (sInf_signConj_eq_full1D _
    (fun k _ hp ↦ bdd_site (trans1DPerm k) hp) (fun _ hp ↦ bdd_site (mirror1DPerm L) hp)
    (fun τ _ hp ↦ mem_boundedPauliFinset.mpr ((pauliStringDeg_permPauliString τ _).symm ▸
      mem_boundedPauliFinset.mp hp)) hT hM hP)
theorem momentLowerBound_eq_fullSymmReduced2D {L : ℕ} [NeZero L] (d : ℕ)
    {H : PauliAlgebra (L * L)} (hsa : IsSelfAdjoint H) (hxy : signFlipXY (L * L) H = H)
    (hyz : signFlipYZ (L * L) H = H) (hzx : signFlipZX (L * L) H = H)
    (ht : ∀ a, hamSignFlip a H = H) (hT : ∀ k₁ k₂, trans2D k₁ k₂ H = H)
    (hD : ∀ ω, dihedral2D L ω H = H) (hP : ∀ τ, permLinEquiv τ H = H) : momentLowerBound H d =
      sInf { r : ℝ | ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ,
        IsFullSymmReduced2D L (boundedPauliFinset (L * L) d) ℓ ∧ (ℓ H).re = r } :=
  (momentLowerBound_eq_signConjReduced d hsa hxy hyz hzx ht).trans (sInf_signConj_eq_full2D _
    (fun k₁ k₂ _ hp ↦ bdd_site (trans2DPerm k₁ k₂) hp)
    (fun ω _ hp ↦ bdd_site (dihedralSitePerm L ω) hp) (fun τ _ hp ↦ mem_boundedPauliFinset.mpr
      ((pauliStringDeg_permPauliString τ _).symm ▸ mem_boundedPauliFinset.mp hp)) hT hD hP)
theorem momentLowerBound_heisenberg1D_eq_fullSymmReduced (L d : ℕ) [NeZero L] :
    momentLowerBound (heisenberg1D L) d = sInf { r : ℝ | ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ,
      IsFullSymmReduced1D L (boundedPauliFinset L d) ℓ ∧ (ℓ (heisenberg1D L)).re = r } :=
  momentLowerBound_eq_fullSymmReduced1D d (isSelfAdjoint_heisenberg1D L) (signFlipXY_heisenberg1D L)
    (signFlipYZ_heisenberg1D L) (signFlipZX_heisenberg1D L) (fun a ↦ hamSignFlip_heisenberg1D a L)
    (trans1D_heisenberg1D L) (mirror1D_heisenberg1D L) (fun τ ↦ permLinEquiv_heisenberg1D τ L)
theorem momentLowerBound_heisenbergJ1J2_1D_eq_fullSymmReduced (L d : ℕ) [NeZero L] (J₂ : ℝ) :
    momentLowerBound (heisenbergJ1J2_1D L J₂) d = sInf { r : ℝ | ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ,
      IsFullSymmReduced1D L (boundedPauliFinset L d) ℓ ∧ (ℓ (heisenbergJ1J2_1D L J₂)).re = r } :=
  momentLowerBound_eq_fullSymmReduced1D d (isSelfAdjoint_heisenbergJ1J2_1D L J₂)
    (signFlipXY_heisenbergJ1J2_1D L J₂) (signFlipYZ_heisenbergJ1J2_1D L J₂)
    (signFlipZX_heisenbergJ1J2_1D L J₂) (fun a ↦ hamSignFlip_heisenbergJ1J2_1D a L J₂)
    (trans1D_heisenbergJ1J2_1D L J₂) (mirror1D_heisenbergJ1J2_1D L J₂)
    (fun τ ↦ permLinEquiv_heisenbergJ1J2_1D τ L J₂)
theorem momentLowerBound_heisenberg2D_eq_fullSymmReduced (L d : ℕ) [NeZero L] :
    momentLowerBound (heisenberg2D L) d = sInf { r : ℝ | ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ,
      IsFullSymmReduced2D L (boundedPauliFinset (L * L) d) ℓ ∧ (ℓ (heisenberg2D L)).re = r } :=
  momentLowerBound_eq_fullSymmReduced2D d (isSelfAdjoint_heisenberg2D L) (signFlipXY_heisenberg2D L)
    (signFlipYZ_heisenberg2D L) (signFlipZX_heisenberg2D L) (fun a ↦ hamSignFlip_heisenberg2D a L)
    (trans2D_heisenberg2D L) (dihedral2D_heisenberg2D L) (fun τ ↦ permLinEquiv_heisenberg2D τ L)
theorem momentLowerBound_heisenbergJ1J2_2D_eq_fullSymmReduced (L d : ℕ) [NeZero L] (J₂ : ℝ) :
    momentLowerBound (heisenbergJ1J2_2D L J₂) d = sInf { r : ℝ |
      ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ, IsFullSymmReduced2D L (boundedPauliFinset (L * L) d) ℓ ∧
        (ℓ (heisenbergJ1J2_2D L J₂)).re = r } :=
  momentLowerBound_eq_fullSymmReduced2D d (isSelfAdjoint_heisenbergJ1J2_2D L J₂)
    (signFlipXY_heisenbergJ1J2_2D L J₂) (signFlipYZ_heisenbergJ1J2_2D L J₂)
    (signFlipZX_heisenbergJ1J2_2D L J₂) (fun a ↦ hamSignFlip_heisenbergJ1J2_2D a L J₂)
    (trans2D_heisenbergJ1J2_2D L J₂) (dihedral2D_heisenbergJ1J2_2D L J₂)
    (fun τ ↦ permLinEquiv_heisenbergJ1J2_2D τ L J₂)
theorem sparseMomentLowerBound_1D_eq_fullSymmReduced (L d r : ℕ) [NeZero L] :
    basisMomentLowerBound (heisenberg1D L) (sparseBasis1D L d r) = sInf { v : ℝ |
      ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ, IsFullSymmReduced1D L (sparseBasis1D L d r) ℓ ∧
        (ℓ (heisenberg1D L)).re = v } :=
  basisMomentLowerBound_eq_fullSymmReduced1D _ (fun k _ ↦ comp_trans1D_mem_sparseBasis1D k)
    (fun _ ↦ comp_mirror1D_mem_sparseBasis1D) (fun τ _ ↦ permPauliString_mem_sparseBasis1D τ)
    (isSelfAdjoint_heisenberg1D L) (signFlipXY_heisenberg1D L) (signFlipYZ_heisenberg1D L)
    (signFlipZX_heisenberg1D L) (fun a ↦ hamSignFlip_heisenberg1D a L) (trans1D_heisenberg1D L)
    (mirror1D_heisenberg1D L) (fun τ ↦ permLinEquiv_heisenberg1D τ L)
theorem sparseMomentLowerBound_2D_eq_fullSymmReduced (L d : ℕ) [NeZero L] :
    basisMomentLowerBound (heisenberg2D L) (sparseBasis2D L d) = sInf { v : ℝ |
      ∃ ℓ : PauliAlgebra (L * L) →ₗ[ℂ] ℂ, IsFullSymmReduced2D L (sparseBasis2D L d) ℓ ∧
        (ℓ (heisenberg2D L)).re = v } :=
  basisMomentLowerBound_eq_fullSymmReduced2D _ (fun k₁ k₂ _ ↦ comp_trans2D_mem_sparseBasis2D k₁ k₂)
    (fun ω _ ↦ comp_dihedral2D_mem_sparseBasis2D ω) (fun τ _ ↦ permPauliString_mem_sparseBasis2D τ)
    (isSelfAdjoint_heisenberg2D L) (signFlipXY_heisenberg2D L) (signFlipYZ_heisenberg2D L)
    (signFlipZX_heisenberg2D L) (fun a ↦ hamSignFlip_heisenberg2D a L) (trans2D_heisenberg2D L)
    (dihedral2D_heisenberg2D L) (fun τ ↦ permLinEquiv_heisenberg2D τ L)

/-- Full 1D sparse + DFT-halved equivalence (`d < L`, `2 * r < L`). -/
theorem sparseMomentLowerBound_1D_eq_fullSymmReduced_dft {L d r : ℕ} [NeZero L]
    (hd : d < L) (hr : 2 * r < L) :
    ∃ (t s : ℕ) (e₀ : Unit ⊕ (Fin t × Fin L) ≃ signSubbasis (sparseBasis1D L d r) 0)
      (e₁ : Fin s × Fin L ≃ signSubbasis (sparseBasis1D L d r) 1),
      (e₀ (Sum.inl ())).1 = (fun _ ↦ none) ∧
      (∀ j k, (e₀ (Sum.inr (j, k))).1 = (e₀ (Sum.inr (j, 0))).1 ∘ (trans1DPerm k).symm) ∧
      (∀ j k, (e₁ (j, k)).1 = (e₁ (j, 0)).1 ∘ (trans1DPerm k).symm) ∧
      basisMomentLowerBound (heisenberg1D L) (sparseBasis1D L d r) = sInf { v : ℝ |
        ∃ ℓ : PauliAlgebra L →ₗ[ℂ] ℂ, (∀ p, modelSignClass p ≠ 0 → ℓ (pauliMonomial p) = 0) ∧
          (∀ p, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) ∧
          (∀ p, (ℓ (pauliMonomial p)).im = 0) ∧
          (let b : Fin t → ℝ := fun j ↦ (ℓ (pauliMonomial (e₀ (Sum.inr (j, 0))).1)).re
           let g₀ : Fin t → Fin t → Fin L → ℝ :=
             fun j l m ↦ parityMoment ℓ (e₀ (Sum.inr (j, 0))).1 (e₀ (Sum.inr (l, m))).1
           (borderedDftZeroBlock (fun j ↦ (b j : ℂ)) (fun j l m ↦ (g₀ j l m : ℂ))).PosSemidef ∧
             ∀ k : Fin L, k ≠ 0 → 2 * k.1 ≤ L →
               (dftFreqBlock (fun j l m ↦ (g₀ j l m : ℂ)) k).PosSemidef) ∧
          (let g₁ : Fin s → Fin s → Fin L → ℝ :=
             fun j l m ↦ parityMoment ℓ (e₁ (j, 0)).1 (e₁ (l, m)).1
           ∀ k : Fin L, 2 * k.1 ≤ L → (dftFreqBlock (fun j l m ↦ (g₁ j l m : ℂ)) k).PosSemidef) ∧
          (∀ k : Fin L, ∀ u : PauliAlgebra L, ℓ (trans1D k u) = ℓ u) ∧
          (∀ τ : Perm PauliAxis, ∀ u : PauliAlgebra L, ℓ (permLinEquiv τ u) = ℓ u) ∧
          (∀ u : PauliAlgebra L, ℓ (mirror1D L u) = ℓ u) ∧ ℓ 1 = 1 ∧
          (ℓ (heisenberg1D L)).re = v } := by
  obtain ⟨t, e₀, he₀0, he₀⟩ := borderedOrbit_sparse1D hd hr
  obtain ⟨s, e₁, he₁⟩ := orbit_sparse1D hd hr (c := 1) (by decide)
  refine ⟨t, s, e₀, e₁, he₀0, he₀, he₁, ?_⟩
  rw [sparseMomentLowerBound_1D_eq_fullSymmReduced]; congr 1; ext v
  refine ⟨fun ⟨ℓ, ⟨⟨hxi, heta, him, hblk, h1⟩, hT, hP, hM⟩, hv⟩ ↦ ⟨ℓ, hxi, heta, him,
    (posSemidef_signSubbasis_zero_of_orbit1D e₀ he₀0 he₀ heta him hT h1).mp
      ((posSemidef_signSubbasis_iff_realBlock _ 0 heta him).mpr (hblk 0 (.inl rfl))),
    (posSemidef_signSubbasis_nonzero_of_orbit1D e₁ he₁ heta him hT).mp
      ((posSemidef_signSubbasis_iff_realBlock _ 1 heta him).mpr (hblk 1 (.inr rfl))),
    hT, hP, hM, h1, hv⟩, fun ⟨ℓ, hxi, heta, him, hd0, hd1, hT, hP, hM, h1, hv⟩ ↦
    ⟨ℓ, ⟨⟨hxi, heta, him, fun i hi ↦ ?_, h1⟩, hT, hP, hM⟩, hv⟩⟩
  rcases hi with rfl | rfl
  · exact (posSemidef_signSubbasis_iff_realBlock _ 0 heta him).mp
      ((posSemidef_signSubbasis_zero_of_orbit1D e₀ he₀0 he₀ heta him hT h1).mpr hd0)
  · exact (posSemidef_signSubbasis_iff_realBlock _ 1 heta him).mp
      ((posSemidef_signSubbasis_nonzero_of_orbit1D e₁ he₁ heta him hT).mpr hd1)

/-- Non-vacuity witness: `pauliTraceState` satisfies `IsFullSymmReduced1D` and `2D`. -/
theorem isFullSymmReduced_pauliTraceState (L : ℕ) [NeZero L] (B₁ : Finset (PauliString L))
    (B₂ : Finset (PauliString (L * L))) : IsFullSymmReduced1D L B₁ (pauliTraceState L) ∧
      IsFullSymmReduced2D L B₂ (pauliTraceState (L * L)) := by
  have htr1 {N : ℕ} (π : Perm (Fin N)) (u : PauliAlgebra N) :
      pauliTraceState N (sitePermAut π u) = pauliTraceState N u := by
    have hps (p : PauliString N) : (p ∘ π.symm = fun _ ↦ none) ↔ p = fun _ ↦ none :=
      ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (π i), fun h ↦ by subst h; rfl⟩
    rw [eq_sum_pauliCoeff u]; simp [sitePermAut_pauliMonomial,
      pauliTraceState_eq_pauliCoeff_none, pauliCoeff_pauliMonomial, hps]
  have htr2 {N : ℕ} (τ : Perm PauliAxis) (u : PauliAlgebra N) :
      pauliTraceState N (permLinEquiv τ u) = pauliTraceState N u := by
    have hpm (p : PauliString N) : permPauliString τ p = (fun _ ↦ none) ↔ p = fun _ ↦ none :=
      ⟨fun h ↦ funext fun i ↦ by simpa [permPauliString_apply] using congrFun h i,
        fun h ↦ by subst h; simp⟩
    rw [eq_sum_pauliCoeff u]; simp [permLinEquiv_pauliMonomial,
      pauliTraceState_eq_pauliCoeff_none, pauliCoeff_pauliMonomial, hpm]
  have h1 := isSignConjReduced_iff.mp (isSignConjReduced_pauliTraceState B₁)
  have h2 := isSignConjReduced_iff.mp (isSignConjReduced_pauliTraceState B₂)
  exact ⟨⟨⟨h1.1, h1.2.1, h1.2.2.1, fun i _ ↦ h1.2.2.2.1 i, h1.2.2.2.2⟩,
      fun k u ↦ trans1D_def k ▸ htr1 _ u, htr2, fun u ↦ mirror1D_def L ▸ htr1 _ u⟩,
    ⟨⟨h2.1, h2.2.1, h2.2.2.1, fun i _ ↦ h2.2.2.2.1 i, h2.2.2.2.2⟩,
      fun k₁ k₂ u ↦ trans2D_def k₁ k₂ ▸ htr1 _ u, htr2, fun ω u ↦ dihedral2D_def L ω ▸ htr1 _ u⟩⟩
end FullCombinedSymmetry
end Papers.arxiv_2604_01555
