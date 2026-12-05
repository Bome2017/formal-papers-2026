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


public import Papers.arxiv_2604_01555.HeisenbergModels

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Spin-Flip, Hamiltonian-Sign, and Conjugate Symmetries of Heisenberg Models

Formalizes Sections 4.2.1–4.2.3 (Table 1 and Lemma 4.2 `lm0`) from
Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under standard Lean axioms:
1. Model sign-flip `*`-automorphisms `s_{xy}, s_{yz}, s_{zx}` and Table 1 subbases `B_4^{(i)}`.
2. Hamiltonian sign-flip linear involutions `t_x, t_y, t_z`, parity subbases `B^{(i,j)}`,
   and Lemma 4.2 (`lm0`).
3. Complex conjugation map `conjPauliMap` on `PauliAlgebra N`.
-/

public section

namespace Papers.arxiv_2604_01555

open Complex
open scoped ComplexOrder

/-! ### 3. Model Sign Symmetry and Table 1 (§4.2.1, Table 1) -/

section ModelSignSymmetry

private noncomputable def pauliAutOfHoms {N : ℕ} (f g : PauliAlgebra N →⋆ₐ[ℂ] PauliAlgebra N)
    (hgf : ∀ i a, g (f (sigma i a)) = sigma i a) (hfg : ∀ i a, f (g (sigma i a)) = sigma i a) :
    PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N where
  toFun := f; invFun := g
  left_inv x := DFunLike.congr_fun
    (pauliAlgebra_hom_ext (f := g.comp f) (g := StarAlgHom.id ℂ _) hgf) x
  right_inv x := DFunLike.congr_fun
    (pauliAlgebra_hom_ext (f := f.comp g) (g := StarAlgHom.id ℂ _) hfg) x
  map_mul' := map_mul f; map_add' := map_add f; map_smul' := map_smul f; map_star' := map_star f

/-- Sign assignment `s_{xy}` on Pauli axes. -/
def sXY : PauliAxis → ℤˣ | .x => -1 | .y => -1 | .z => 1
/-- Sign assignment `s_{yz}` on Pauli axes. -/
def sYZ : PauliAxis → ℤˣ | .x => 1 | .y => -1 | .z => -1
/-- Sign assignment `s_{zx}` on Pauli axes. -/
def sZX : PauliAxis → ℤˣ | .x => -1 | .y => 1 | .z => -1
theorem sXY_def (a : PauliAxis) : sXY a = match a with | .x => -1 | .y => -1 | .z => 1 := (rfl)
theorem sYZ_def (a : PauliAxis) : sYZ a = match a with | .x => 1 | .y => -1 | .z => -1 := (rfl)
theorem sZX_def (a : PauliAxis) : sZX a = match a with | .x => -1 | .y => 1 | .z => -1 := (rfl)

private lemma sign_yz_zx {s : PauliAxis → ℤˣ} (hxy : s .x * s .y = s .z) :
    s .y * s .z = s .x ∧ s .z * s .x = s .y := by
  rcases Int.units_eq_one_or (s .x) with hx | hx <;> rcases Int.units_eq_one_or (s .y) with
    hy | hy <;> rcases Int.units_eq_one_or (s .z) with hz | hz <;> simp_all

private noncomputable def signFlipHom {N : ℕ} (s : PauliAxis → ℤˣ)
    (hxy : s .x * s .y = s .z) : PauliAlgebra N →⋆ₐ[ℂ] PauliAlgebra N :=
  let c : PauliAxis → ℂ := fun a ↦ (s a : ℤ)
  have hcast : ∀ {u v w : ℤˣ}, u * v = w → ((u : ℤ) : ℂ) * ((v : ℤ) : ℂ) = ((w : ℤ) : ℂ) :=
    fun h ↦ by simpa [← Int.cast_mul] using congrArg (fun x : ℤˣ ↦ ((x : ℤ) : ℂ)) h
  pauliAlgebraLift (fun i a ↦ c a • sigma i a)
    (fun i a ↦ by rw [IsSelfAdjoint, star_smul, show star (c a) = c a by simp [c], star_sigma])
    (fun i a ↦ by
      have hsq : c a * c a = 1 := by rcases Int.units_eq_one_or (s a) with h | h <;> simp [c, h]
      rw [smul_mul_smul_comm, hsq, sigma_sq, one_smul])
    (fun i ↦ by rw [smul_mul_smul_comm, sigma_x_mul_y, hcast hxy, smul_comm])
    (fun i ↦ by rw [smul_mul_smul_comm, sigma_y_mul_z, hcast (sign_yz_zx hxy).1, smul_comm])
    (fun i ↦ by rw [smul_mul_smul_comm, sigma_z_mul_x, hcast (sign_yz_zx hxy).2, smul_comm])
    (fun i a b hab ↦ by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c b) (c a), ← smul_add,
        sigma_anticomm hab, smul_zero])
    (fun i j hij b _ ↦ by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c b), sigma_mul_comm_of_ne hij])

private noncomputable def signFlipAut {N : ℕ} (s : PauliAxis → ℤˣ)
    (hxy : s .x * s .y = s .z) : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N :=
  have hinv : ∀ i a, signFlipHom s hxy (signFlipHom s hxy (sigma i a)) = sigma i a := fun i a ↦ by
    simp only [signFlipHom, pauliAlgebraLift_sigma, map_smul, smul_smul]
    rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]
  pauliAutOfHoms (signFlipHom s hxy) (signFlipHom s hxy) hinv hinv

private lemma signFlipAut_sigma {N : ℕ} (s : PauliAxis → ℤˣ) (hxy : s .x * s .y = s .z)
    (i : Fin N) (a : PauliAxis) : signFlipAut s hxy (sigma i a) = ((s a : ℤ) : ℂ) • sigma i a := by
  simp [signFlipAut, pauliAutOfHoms, signFlipHom]

/-- Model sign-flip automorphism `s_{xy}` (eq. (4.6a)). -/
noncomputable def signFlipXY (N : ℕ) : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N := signFlipAut sXY rfl
/-- Model sign-flip automorphism `s_{yz}` (eq. (4.6b)). -/
noncomputable def signFlipYZ (N : ℕ) : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N := signFlipAut sYZ rfl
/-- Model sign-flip automorphism `s_{zx}` (eq. (4.6c)). -/
noncomputable def signFlipZX (N : ℕ) : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N := signFlipAut sZX rfl

@[simp] theorem signFlipXY_sigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    signFlipXY N (sigma i a) = ((sXY a : ℤ) : ℂ) • sigma i a := signFlipAut_sigma sXY rfl i a
@[simp] theorem signFlipYZ_sigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    signFlipYZ N (sigma i a) = ((sYZ a : ℤ) : ℂ) • sigma i a := signFlipAut_sigma sYZ rfl i a
@[simp] theorem signFlipZX_sigma {N : ℕ} (i : Fin N) (a : PauliAxis) :
    signFlipZX N (sigma i a) = ((sZX a : ℤ) : ℂ) • sigma i a := signFlipAut_sigma sZX rfl i a

theorem signFlipZX_eq_trans (N : ℕ) : signFlipZX N = (signFlipXY N).trans (signFlipYZ N) := by
  ext x; exact DFunLike.congr_fun (pauliAlgebra_hom_ext (f := (signFlipZX N).toStarAlgHom)
    (g := (signFlipYZ N).toStarAlgHom.comp (signFlipXY N).toStarAlgHom) fun i a ↦ by
      cases a <;> simp [sXY, sYZ, sZX]) x

private lemma signFlipAut_pair_sum {N : ℕ} (s : PauliAxis → ℤˣ) (hxy : s .x * s .y = s .z)
    (i j : Fin N) : signFlipAut s hxy (∑ a : PauliAxis, sigma i a * sigma j a) =
      ∑ a : PauliAxis, sigma i a * sigma j a := by
  rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, signFlipAut_sigma, signFlipAut_sigma, smul_mul_smul_comm]
  rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]

theorem signFlipXY_heisenberg1D (L : ℕ) [NeZero L] :
    signFlipXY L (heisenberg1D L) = heisenberg1D L :=
  map_heisenberg1D_of_sum _ (signFlipAut_pair_sum sXY rfl)
theorem signFlipYZ_heisenberg1D (L : ℕ) [NeZero L] :
    signFlipYZ L (heisenberg1D L) = heisenberg1D L :=
  map_heisenberg1D_of_sum _ (signFlipAut_pair_sum sYZ rfl)
theorem signFlipZX_heisenberg1D (L : ℕ) [NeZero L] :
    signFlipZX L (heisenberg1D L) = heisenberg1D L :=
  map_heisenberg1D_of_sum _ (signFlipAut_pair_sum sZX rfl)
theorem signFlipXY_heisenbergJ1J2_1D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    signFlipXY L (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ :=
  map_heisenbergJ1J2_1D_of_sum J₂ _ (signFlipAut_pair_sum sXY rfl)
theorem signFlipYZ_heisenbergJ1J2_1D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    signFlipYZ L (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ :=
  map_heisenbergJ1J2_1D_of_sum J₂ _ (signFlipAut_pair_sum sYZ rfl)
theorem signFlipZX_heisenbergJ1J2_1D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    signFlipZX L (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ :=
  map_heisenbergJ1J2_1D_of_sum J₂ _ (signFlipAut_pair_sum sZX rfl)
theorem signFlipXY_heisenberg2D (L : ℕ) [NeZero L] :
    signFlipXY (L * L) (heisenberg2D L) = heisenberg2D L :=
  map_heisenberg2D_of_sum _ (signFlipAut_pair_sum sXY rfl)
theorem signFlipYZ_heisenberg2D (L : ℕ) [NeZero L] :
    signFlipYZ (L * L) (heisenberg2D L) = heisenberg2D L :=
  map_heisenberg2D_of_sum _ (signFlipAut_pair_sum sYZ rfl)
theorem signFlipZX_heisenberg2D (L : ℕ) [NeZero L] :
    signFlipZX (L * L) (heisenberg2D L) = heisenberg2D L :=
  map_heisenberg2D_of_sum _ (signFlipAut_pair_sum sZX rfl)
theorem signFlipXY_heisenbergJ1J2_2D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    signFlipXY (L * L) (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ :=
  map_heisenbergJ1J2_2D_of_sum J₂ _ (signFlipAut_pair_sum sXY rfl)
theorem signFlipYZ_heisenbergJ1J2_2D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    signFlipYZ (L * L) (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ :=
  map_heisenbergJ1J2_2D_of_sum J₂ _ (signFlipAut_pair_sum sYZ rfl)
theorem signFlipZX_heisenbergJ1J2_2D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    signFlipZX (L * L) (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ :=
  map_heisenbergJ1J2_2D_of_sum J₂ _ (signFlipAut_pair_sum sZX rfl)

/-- Sign eigenvalue `∏_i ε(p_i) ∈ ℤˣ` of a Pauli string under axis-sign assignment `ε`. -/
def stringSign {N : ℕ} (s : PauliAxis → ℤˣ) (p : PauliString N) : ℤˣ :=
  ∏ i : Fin N, Option.elim (p i) (1 : ℤˣ) s
theorem stringSign_def {N : ℕ} (s : PauliAxis → ℤˣ) (p : PauliString N) :
    stringSign s p = ∏ i : Fin N, Option.elim (p i) (1 : ℤˣ) s := (rfl)

private lemma signFlipAut_pauliMonomial {N : ℕ} (s : PauliAxis → ℤˣ)
    (hxy : s .x * s .y = s .z) (p : PauliString N) :
    signFlipAut s hxy (pauliMonomial p) = ((stringSign s p : ℤ) : ℂ) • pauliMonomial p := by
  have hprod (L : List (Fin N)) : signFlipAut s hxy (L.map fun i ↦ sigmaOption i (p i)).prod =
      ((((L.map fun i ↦ Option.elim (p i) (1 : ℤˣ) s).prod : ℤˣ) : ℤ) : ℂ) •
        (L.map fun i ↦ sigmaOption i (p i)).prod := by
    induction L with | nil => simp | cons i t ih =>
      have hi : signFlipAut s hxy (sigmaOption i (p i)) =
          (((Option.elim (p i) (1 : ℤˣ) s : ℤˣ) : ℤ) : ℂ) • sigmaOption i (p i) := by
        cases p i with | none => simp | some a => simp [sigmaOption_some, signFlipAut_sigma]
      rw [List.map_cons, List.prod_cons, map_mul, ih, hi, smul_mul_smul_comm, List.map_cons,
        List.prod_cons, Units.val_mul, Int.cast_mul]
  rw [pauliMonomial_def, hprod, stringSign_def]; rfl

/-- Model sign signature `ξ(u) ∈ {±1}³` with respect to `(s_{xy}, s_{yz}, s_{zx})` (eq. (4.7)). -/
def modelSignSig {N : ℕ} (p : PauliString N) : ℤˣ × ℤˣ × ℤˣ :=
  (stringSign sXY p, stringSign sYZ p, stringSign sZX p)
theorem modelSignSig_def {N : ℕ} (p : PauliString N) :
    modelSignSig p = (stringSign sXY p, stringSign sYZ p, stringSign sZX p) := (rfl)

theorem signFlipXY_pauliMonomial {N : ℕ} (p : PauliString N) :
    signFlipXY N (pauliMonomial p) = (((modelSignSig p).1 : ℤ) : ℂ) • pauliMonomial p :=
  signFlipAut_pauliMonomial sXY rfl p
theorem signFlipYZ_pauliMonomial {N : ℕ} (p : PauliString N) :
    signFlipYZ N (pauliMonomial p) = (((modelSignSig p).2.1 : ℤ) : ℂ) • pauliMonomial p :=
  signFlipAut_pauliMonomial sYZ rfl p
theorem signFlipZX_pauliMonomial {N : ℕ} (p : PauliString N) :
    signFlipZX N (pauliMonomial p) = (((modelSignSig p).2.2 : ℤ) : ℂ) • pauliMonomial p :=
  signFlipAut_pauliMonomial sZX rfl p

/-- Four-class partition index `0..3` corresponding to `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`.
-/
def modelSignClass {N : ℕ} (p : PauliString N) : Fin 4 :=
  if stringSign sXY p = 1 then (if stringSign sYZ p = 1 then 0 else 1)
  else (if stringSign sYZ p = 1 then 2 else 3)
theorem modelSignClass_def {N : ℕ} (p : PauliString N) : modelSignClass p =
    if stringSign sXY p = 1 then (if stringSign sYZ p = 1 then 0 else 1)
    else (if stringSign sYZ p = 1 then 2 else 3) := (rfl)

private lemma stringSign_sZX_eq_mul {N : ℕ} (p : PauliString N) :
    stringSign sZX p = stringSign sXY p * stringSign sYZ p := by
  rw [stringSign_def, stringSign_def, stringSign_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    cases h : p i with | none => simp | some a => cases a <;> decide

private lemma modelSignClass_eq_iff_sig {N : ℕ} (p : PauliString N) (c : Fin 4)
    (v : ℤˣ × ℤˣ × ℤˣ)
    (hc : ∀ u1 u2 : ℤˣ, (u1 = 1 ∨ u1 = -1) → (u2 = 1 ∨ u2 = -1) →
      ((if u1 = 1 then (if u2 = 1 then (0 : Fin 4) else 1) else (if u2 = 1 then 2 else 3)) = c ↔
        (u1, u2, u1 * u2) = v)) :
    modelSignClass p = c ↔ modelSignSig p = v := by
  rw [modelSignClass_def, modelSignSig_def, stringSign_sZX_eq_mul]
  exact hc _ _ (Int.units_eq_one_or _) (Int.units_eq_one_or _)

theorem modelSignClass_eq_zero_iff {N : ℕ} (p : PauliString N) :
    modelSignClass p = 0 ↔ modelSignSig p = (1, 1, 1) :=
  modelSignClass_eq_iff_sig p 0 (1, 1, 1) fun u1 u2 h1 h2 ↦ by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
theorem modelSignClass_eq_one_iff {N : ℕ} (p : PauliString N) :
    modelSignClass p = 1 ↔ modelSignSig p = (1, -1, -1) :=
  modelSignClass_eq_iff_sig p 1 (1, -1, -1) fun u1 u2 h1 h2 ↦ by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
theorem modelSignClass_eq_two_iff {N : ℕ} (p : PauliString N) :
    modelSignClass p = 2 ↔ modelSignSig p = (-1, 1, -1) :=
  modelSignClass_eq_iff_sig p 2 (-1, 1, -1) fun u1 u2 h1 h2 ↦ by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
theorem modelSignClass_eq_three_iff {N : ℕ} (p : PauliString N) :
    modelSignClass p = 3 ↔ modelSignSig p = (-1, -1, 1) :=
  modelSignClass_eq_iff_sig p 3 (-1, -1, 1) fun u1 u2 h1 h2 ↦ by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp

/-- The `i`-th sign-symmetry subbasis `B^{(i)}` (`i ∈ Fin 4`). -/
def signSubbasis {N : ℕ} (B : Finset (PauliString N)) (i : Fin 4) : Finset (PauliString N) :=
  B.filter fun p ↦ modelSignClass p = i
theorem signSubbasis_def {N : ℕ} (B : Finset (PauliString N)) (i : Fin 4) :
    signSubbasis B i = B.filter fun p ↦ modelSignClass p = i := (rfl)
theorem mem_signSubbasis {N : ℕ} {B : Finset (PauliString N)} {i : Fin 4} {p : PauliString N} :
    p ∈ signSubbasis B i ↔ p ∈ B ∧ modelSignClass p = i := by simp [signSubbasis]

private lemma stringSign_stringProdMonomial {N : ℕ} (s : PauliAxis → ℤˣ)
    (hxy : s .x * s .y = s .z) (v w : PauliString N) :
    stringSign s (stringProdMonomial v w) = stringSign s v * stringSign s w := by
  have h := congrArg (signFlipAut s hxy) (pauliMonomial_mul_pauliMonomial v w)
  rw [map_mul, map_smul, signFlipAut_pauliMonomial, signFlipAut_pauliMonomial,
    signFlipAut_pauliMonomial, smul_mul_smul_comm, pauliMonomial_mul_pauliMonomial,
    smul_smul, smul_smul] at h
  have hc : stringProdCoeff v w ≠ 0 := by
    rw [stringProdCoeff_def]; exact PauliPhase.toComplex_ne_zero _
  have hunit : ∀ u : ℤˣ, ((u : ℤ) : ℂ) ≠ 0 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have heq := ((pauliMonomial_smul_eq_iff
    (mul_ne_zero (mul_ne_zero (hunit _) (hunit _)) hc)).mp h).1
  have hmul' : (((stringSign s v * stringSign s w : ℤˣ) : ℤ) : ℂ) * stringProdCoeff v w =
      (((stringSign s (stringProdMonomial v w) : ℤ) : ℂ) * stringProdCoeff v w) := by
    simpa [mul_comm (stringProdCoeff v w)] using heq
  exact (Units.ext (by exact_mod_cast mul_right_cancel₀ hc hmul')).symm

theorem modelSignClass_stringProdMonomial_eq_zero_iff {N : ℕ} (v w : PauliString N) :
    modelSignClass (stringProdMonomial v w) = 0 ↔ modelSignClass v = modelSignClass w := by
  rw [modelSignClass_eq_zero_iff, modelSignSig_def, stringSign_stringProdMonomial sXY rfl,
    stringSign_stringProdMonomial sYZ rfl, stringSign_stringProdMonomial sZX rfl]
  simp only [Prod.mk.injEq, modelSignClass_def]
  rcases Int.units_eq_one_or (stringSign sXY v) with h1 | h1 <;>
    rcases Int.units_eq_one_or (stringSign sYZ v) with h2 | h2 <;>
    rcases Int.units_eq_one_or (stringSign sXY w) with h3 | h3 <;>
    rcases Int.units_eq_one_or (stringSign sYZ w) with h4 | h4 <;>
    simp [h1, h2, h3, h4, stringSign_sZX_eq_mul]

/-- Contiguous 3-site Pauli string `σ_iᵃ σ_{i+1}ᵇ σ_{i+2}ᶜ`. -/
def contig3 {L : ℕ} (i : Fin L) (a b c : PauliAxis) : PauliString L :=
  contigPauliString i 3 ![a, b, c]
theorem contig3_def {L : ℕ} (i : Fin L) (a b c : PauliAxis) :
    contig3 i a b c = contigPauliString i 3 ![a, b, c] := (rfl)

/-- Contiguous 4-site Pauli string `σ_iᵃ σ_{i+1}ᵇ σ_{i+2}ᶜ σ_{i+3}ᵉ`. -/
def contig4 {L : ℕ} (i : Fin L) (a b c e : PauliAxis) : PauliString L :=
  contigPauliString i 4 ![a, b, c, e]
theorem contig4_def {L : ℕ} (i : Fin L) (a b c e : PauliAxis) :
    contig4 i a b c e = contigPauliString i 4 ![a, b, c, e] := (rfl)

private lemma shiftFin_ne_self_of_lt {L : ℕ} [NeZero L] (i : Fin L) {k : ℕ} (hk0 : 1 ≤ k)
    (hkL : k < L) : i ≠ shiftFin i k := by
  intro h; have hval := congrArg (fun s ↦ (s - i).val) h
  rw [sub_self, Fin.val_zero, zsmul_one_fin_sub_val i hkL] at hval; omega

private lemma contig2_eq_twoSite {L : ℕ} [NeZero L] (hL : 2 ≤ L) (i : Fin L) (a b : PauliAxis) :
    contigPauliString i 2 ![a, b] = twoSitePauliString i (shiftFin i 1) a b := by
  have hne : i ≠ shiftFin i (1 : ℤ) := by
    rw [shiftFin_one, ← shiftFin_nat_one]; exact shiftFin_ne_self_of_lt i le_rfl hL
  have hprod : pauliMonomial (contigPauliString i 2 ![a, b]) =
      pauliMonomial (twoSitePauliString i (shiftFin i 1) a b) := by
    rw [← pauliMonomial_contigPauliString i hL ![a, b], pauliMonomial_twoSitePauliString_of_ne hne]
    simp [List.finRange_succ]
  rw [← one_smul ℂ (pauliMonomial _)] at hprod
  simpa using ((pauliMonomial_smul_eq_iff one_ne_zero).mp (hprod.trans (one_smul _ _).symm)).2

theorem stringSign_contigPauliString {L : ℕ} [NeZero L] {j : ℕ} (hj : j ≤ L)
    (s : PauliAxis → ℤˣ) (i : Fin L) (a : Fin j → PauliAxis) :
    stringSign s (contigPauliString i j a) = ∏ k : Fin j, s (a k) := by
  rw [stringSign_def]
  let S : Finset (Fin L) := Finset.univ.image fun k : Fin j ↦ shiftFin i k.1
  have hinj : ∀ k₁ ∈ (Finset.univ : Finset (Fin j)), ∀ k₂ ∈ (Finset.univ : Finset (Fin j)),
      shiftFin i k₁.1 = shiftFin i k₂.1 → k₁ = k₂ := fun k₁ _ k₂ _ h ↦ Fin.ext
    ((zsmul_one_fin_sub_val i (lt_of_lt_of_le k₁.2 hj)).symm.trans
      ((congrArg (fun x ↦ (x - i).val) h).trans (zsmul_one_fin_sub_val i (lt_of_lt_of_le k₂.2 hj))))
  rw [← Finset.prod_subset (Finset.subset_univ S) fun x _ hx ↦ by
    have hnot : ¬ (x - i).val < j := fun hlt ↦ hx (Finset.mem_image.mpr
      ⟨⟨(x - i).val, hlt⟩, Finset.mem_univ _, by
        rw [shiftFin_def]; exact (congrArg (i + ·) (zsmul_one_fin_eq (x - i))).trans
          (add_sub_cancel _ _)⟩)
    change Option.elim (contigPauliString i j a x) (1 : ℤˣ) s = 1
    rw [contigPauliString_def]; dsimp only
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot]; rfl, Finset.prod_image hinj]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [contigPauliString_apply_shift i hj a k]; rfl

private lemma stringSign_contig3 {L : ℕ} [NeZero L] (hL : 3 ≤ L) (s : PauliAxis → ℤˣ)
    (i : Fin L) (a b c : PauliAxis) : stringSign s (contig3 i a b c) = s a * s b * s c := by
  simpa [contig3, Fin.prod_univ_three, mul_assoc] using
    stringSign_contigPauliString hL s i ![a, b, c]

private lemma stringSign_contig4 {L : ℕ} [NeZero L] (hL : 4 ≤ L) (s : PauliAxis → ℤˣ)
    (i : Fin L) (a b c e : PauliAxis) :
    stringSign s (contig4 i a b c e) = s a * s b * s c * s e := by
  simpa [contig4, Fin.prod_univ_four, mul_assoc] using
    stringSign_contigPauliString hL s i ![a, b, c, e]

private lemma stringSign_twoSite {N : ℕ} (s : PauliAxis → ℤˣ) {i j : Fin N} (hij : i ≠ j)
    (a b : PauliAxis) : stringSign s (twoSitePauliString i j a b) = s a * s b := by
  rw [stringSign_def, twoSitePauliString_apply_of_ne hij,
    ← Finset.prod_subset (Finset.subset_univ {i, j}) fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [hx.1, hx.2],
    Finset.prod_insert (by simp [hij]), Finset.prod_singleton]; simp [Ne.symm hij]

private lemma stringSign_single {N : ℕ} (s : PauliAxis → ℤˣ) (i : Fin N) (a : PauliAxis) :
    stringSign s (singlePauliString i a) = s a := by
  rw [stringSign_def, singlePauliString_def, ← Finset.prod_subset (Finset.subset_univ {i}) fun x _
    hx ↦ by simp only [Finset.mem_singleton] at hx; simp [hx]]; simp

private lemma mem_sparseBasis1D_four_iff {L r : ℕ} [NeZero L] (hL : 4 < L) (p : PauliString L) :
    p ∈ sparseBasis1D L 4 r ↔ p = (fun _ ↦ none) ∨
      (∃ i : Fin L, ∃ a : PauliAxis, p = singlePauliString i a) ∨
      (∃ i : Fin L, ∃ j ∈ Finset.Icc 1 (max r 1), ∃ a b : PauliAxis,
        p = twoSitePauliString i (shiftFin i j) a b) ∨
      (∃ i : Fin L, ∃ a b c : PauliAxis, p = contig3 i a b c) ∨
      (∃ i : Fin L, ∃ a b c e : PauliAxis, p = contig4 i a b c e) := by
  rw [sparseBasis1D_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 2 ≤ 4) h]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ,
    Finset.mem_image, true_and]; constructor
  · rintro (⟨j, hj, i, a, rfl⟩ | ⟨j, hj, i, a, b, rfl⟩)
    · have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (contigPauliString_zero i a)
      · exact Or.inr (Or.inl ⟨i, a 0, contigPauliString_one i a⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, 1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩,
          a 0, a 1, by rw [shiftFin_nat_one, ← shiftFin_one, ← contig2_eq_twoSite (by omega)]
                       congr 1; funext k; fin_cases k <;> rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, a 0, a 1, a 2, by
          rw [contig3]; congr 1; funext k; fin_cases k <;> rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, a 0, a 1, a 2, a 3, by
          rw [contig4]; congr 1; funext k; fin_cases k <;> rfl⟩)))
    · have hj' := Finset.mem_Icc.mp hj
      exact Or.inr (Or.inr (Or.inl ⟨i, j, Finset.mem_Icc.mpr ⟨by omega,
        hj'.2.trans (le_max_left _ _)⟩, a, b, rfl⟩))
  · rintro (rfl | ⟨i, a, rfl⟩ | ⟨i, j, hj, a, b, rfl⟩ | ⟨i, a, b, c, rfl⟩ | ⟨i, a, b, c, e, rfl⟩)
    · exact Or.inl ⟨0, by omega, 0, Fin.elim0, contigPauliString_zero 0 Fin.elim0⟩
    · exact Or.inl ⟨1, by omega, i, fun _ ↦ a, contigPauliString_one i _⟩
    · have hj' := Finset.mem_Icc.mp hj; by_cases hj1 : j = 1
      · subst hj1; exact Or.inl ⟨2, by omega, i, ![a, b], by
          rw [shiftFin_nat_one, ← shiftFin_one]; exact contig2_eq_twoSite (by omega) i a b⟩
      · exact Or.inr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, i, a, b, rfl⟩
    · exact Or.inl ⟨3, by omega, i, ![a, b, c], rfl⟩
    · exact Or.inl ⟨4, by omega, i, ![a, b, c, e], rfl⟩

private lemma table1_zero_3 : ∀ a b c : PauliAxis,
    (sXY a * sXY b * sXY c = 1 ∧ sYZ a * sYZ b * sYZ c = 1) ↔ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  decide

private lemma table1_zero_4 : ∀ a b c e : PauliAxis,
    (sXY a * sXY b * sXY c * sXY e = 1 ∧ sYZ a * sYZ b * sYZ c * sYZ e = 1) ↔
      (a = b ∧ b = c ∧ c = e) ∨ (a ≠ b ∧ a = c ∧ b = e) ∨
        (a ≠ c ∧ a = b ∧ c = e) ∨ (a ≠ b ∧ b = c ∧ a = e) := by decide

/-- **Table 1 (`tab:sign2`, row 1):** explicit characterization of `B_4^{(1)}`. -/
theorem mem_signSubbasis_zero_sparseBasis1D_four {L r : ℕ} [NeZero L]
    (hL : 4 < L) (hr : r < L) (p : PauliString L) :
    p ∈ signSubbasis (sparseBasis1D L 4 r) 0 ↔
      p = (fun _ ↦ none) ∨
      (∃ i : Fin L, ∃ j ∈ Finset.Icc 1 (max r 1), ∃ a : PauliAxis,
        p = twoSitePauliString i (shiftFin i j) a a) ∨
      (∃ i : Fin L, ∃ a b c : PauliAxis, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ p = contig3 i a b c) ∨
      (∃ i : Fin L, ∃ a : PauliAxis, p = contig4 i a a a a) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis, a ≠ b ∧
        (p = contig4 i a a b b ∨ p = contig4 i a b a b ∨ p = contig4 i a b b a)) := by
  rw [mem_signSubbasis, mem_sparseBasis1D_four_iff hL]; constructor
  · rintro ⟨hp, hc⟩
    rcases hp with rfl | ⟨i, a, rfl⟩ | ⟨i, j, hj, a, b, rfl⟩ | ⟨i, a, b, c, rfl⟩ |
        ⟨i, a, b, c, e, rfl⟩
    · exact Or.inl rfl
    · exfalso; rw [modelSignClass_def, stringSign_single, stringSign_single] at hc
      cases a <;> simp [sXY, sYZ] at hc
    · have hj' := Finset.mem_Icc.mp hj
      have hne := shiftFin_ne_self_of_lt i hj'.1 (by omega)
      rw [modelSignClass_def, stringSign_twoSite sXY hne, stringSign_twoSite sYZ hne] at hc
      obtain rfl : a = b := by cases a <;> cases b <;> simp_all [sXY, sYZ]
      exact Or.inr (Or.inl ⟨i, j, hj, a, rfl⟩)
    · rw [modelSignClass_def, stringSign_contig3 (by omega), stringSign_contig3 (by omega)] at hc
      have hne := (table1_zero_3 a b c).mp (by
        rcases Int.units_eq_one_or (sXY a * sXY b * sXY c) with h1 | h1 <;>
          rcases Int.units_eq_one_or (sYZ a * sYZ b * sYZ c) with h2 | h2 <;> simp_all)
      exact Or.inr (Or.inr (Or.inl ⟨i, a, b, c, hne.1, hne.2.1, hne.2.2, rfl⟩))
    · rw [modelSignClass_def, stringSign_contig4 (by omega), stringSign_contig4 (by omega)] at hc
      rcases (table1_zero_4 a b c e).mp (by
        rcases Int.units_eq_one_or (sXY a * sXY b * sXY c * sXY e) with h1 | h1 <;>
          rcases Int.units_eq_one_or (sYZ a * sYZ b * sYZ c * sYZ e) with h2 | h2 <;> simp_all)
      with ⟨rfl, rfl, rfl⟩ | ⟨hab, rfl, rfl⟩ | ⟨hac, rfl, rfl⟩ | ⟨hab, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, a, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, a, b, hab, Or.inr (Or.inl rfl)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, a, c, hac, Or.inl rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, a, b, hab, Or.inr (Or.inr rfl)⟩)))
  · rintro (rfl | ⟨i, j, hj, a, rfl⟩ | ⟨i, a, b, c, h1, h2, h3, rfl⟩ | ⟨i, a, rfl⟩ |
        ⟨i, a, b, hab, rfl | rfl | rfl⟩)
    · exact ⟨Or.inl rfl, by simp [modelSignClass_def, stringSign_def]⟩
    · have hj' := Finset.mem_Icc.mp hj
      have hne := shiftFin_ne_self_of_lt i hj'.1 (by omega)
      refine ⟨Or.inr (Or.inr (Or.inl ⟨i, j, hj, a, a, rfl⟩)), ?_⟩
      rw [modelSignClass_def, stringSign_twoSite sXY hne, stringSign_twoSite sYZ hne]
      cases a <;> simp [sXY, sYZ]
    · have ht := (table1_zero_3 a b c).mpr ⟨h1, h2, h3⟩
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨i, a, b, c, rfl⟩))), ?_⟩
      rw [modelSignClass_def, stringSign_contig3 (by omega), stringSign_contig3 (by omega),
        ht.1, ht.2]; simp
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨i, a, a, a, a, rfl⟩))), ?_⟩
      rw [modelSignClass_def, stringSign_contig4 (by omega), stringSign_contig4 (by omega)]
      cases a <;> simp [sXY, sYZ]
    all_goals
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨i, _, _, _, _, rfl⟩))), ?_⟩
      rw [modelSignClass_def, stringSign_contig4 (by omega), stringSign_contig4 (by omega)]
      cases a <;> cases b <;> simp_all [sXY, sYZ]

private lemma table1_nz_1 : ∀ z₀ a₀ b₀ a : PauliAxis, z₀ ≠ a₀ → z₀ ≠ b₀ → a₀ ≠ b₀ →
    ((sXY a = sXY z₀ ∧ sYZ a = sYZ z₀) ↔ a = z₀) := by decide
private lemma table1_nz_2 : ∀ z₀ a₀ b₀ a b : PauliAxis, z₀ ≠ a₀ → z₀ ≠ b₀ → a₀ ≠ b₀ →
    ((sXY a * sXY b = sXY z₀ ∧ sYZ a * sYZ b = sYZ z₀) ↔
      ((a = a₀ ∨ a = b₀) ∧ (b = a₀ ∨ b = b₀) ∧ a ≠ b)) := by decide
private lemma table1_nz_3 : ∀ z₀ a₀ b₀ a b c : PauliAxis, z₀ ≠ a₀ → z₀ ≠ b₀ → a₀ ≠ b₀ →
    ((sXY a * sXY b * sXY c = sXY z₀ ∧ sYZ a * sYZ b * sYZ c = sYZ z₀) ↔
      (a = z₀ ∧ b = z₀ ∧ c = z₀) ∨ ((a = z₀ ∧ b = c ∧ (b = a₀ ∨ b = b₀)) ∨
        (b = z₀ ∧ a = c ∧ (a = a₀ ∨ a = b₀)) ∨ (c = z₀ ∧ a = b ∧ (a = a₀ ∨ a = b₀)))) := by
  decide

private def isPair2 (a₀ b₀ u v : PauliAxis) : Bool :=
  decide (u = a₀ ∨ u = b₀) && decide (v = a₀ ∨ v = b₀) && decide (u ≠ v)
private def ok4 (z₀ a₀ b₀ a b c e : PauliAxis) : Bool :=
  (isPair2 a₀ b₀ c e && decide (a = z₀ ∧ b = z₀)) ||
  (isPair2 a₀ b₀ b e && decide (a = z₀ ∧ c = z₀)) ||
  (isPair2 a₀ b₀ b c && decide (a = z₀ ∧ e = z₀)) ||
  (isPair2 a₀ b₀ a e && decide (b = z₀ ∧ c = z₀)) ||
  (isPair2 a₀ b₀ a c && decide (b = z₀ ∧ e = z₀)) ||
  (isPair2 a₀ b₀ a b && decide (c = z₀ ∧ e = z₀)) ||
  (isPair2 a₀ b₀ a b && decide (b = c ∧ c = e)) ||
  (isPair2 a₀ b₀ b a && decide (a = c ∧ c = e)) ||
  (isPair2 a₀ b₀ c a && decide (a = b ∧ b = e)) ||
  (isPair2 a₀ b₀ e a && decide (a = b ∧ b = c))

private lemma table1_nz_4_bool (z₀ a₀ b₀ a b c e : PauliAxis)
    (hza : z₀ ≠ a₀) (hzb : z₀ ≠ b₀) (hab0 : a₀ ≠ b₀) :
    decide (sXY a * sXY b * sXY c * sXY e = sXY z₀ ∧
      sYZ a * sYZ b * sYZ c * sYZ e = sYZ z₀) = ok4 z₀ a₀ b₀ a b c e := by
  cases z₀ <;> cases a₀ <;> cases b₀ <;> first
    | exact absurd rfl hza | exact absurd rfl hzb | exact absurd rfl hab0 | (revert a b c e; decide)

private lemma table1_nz_4_decode {L : ℕ} (z₀ a₀ b₀ a b c e : PauliAxis) (i : Fin L)
    (hza : z₀ ≠ a₀) (hzb : z₀ ≠ b₀) (hab0 : a₀ ≠ b₀)
    (hc : sXY a * sXY b * sXY c * sXY e = sXY z₀ ∧ sYZ a * sYZ b * sYZ c * sYZ e = sYZ z₀) :
    (∃ u v : PauliAxis, u ∈ ({a₀, b₀} : Finset PauliAxis) ∧ v ∈ ({a₀, b₀} : Finset PauliAxis) ∧
      u ≠ v ∧ (contig4 i a b c e = contig4 i z₀ z₀ u v ∨ contig4 i a b c e = contig4 i z₀ u z₀ v ∨
        contig4 i a b c e = contig4 i z₀ u v z₀ ∨ contig4 i a b c e = contig4 i u z₀ z₀ v ∨
        contig4 i a b c e = contig4 i u z₀ v z₀ ∨ contig4 i a b c e = contig4 i u v z₀ z₀)) ∨
    (∃ u v : PauliAxis, u ∈ ({a₀, b₀} : Finset PauliAxis) ∧ v ∈ ({a₀, b₀} : Finset PauliAxis) ∧
      u ≠ v ∧ (contig4 i a b c e = contig4 i u v v v ∨ contig4 i a b c e = contig4 i v u v v ∨
        contig4 i a b c e = contig4 i v v u v ∨ contig4 i a b c e = contig4 i v v v u)) := by
  have hok := (table1_nz_4_bool z₀ a₀ b₀ a b c e hza hzb hab0).symm.trans (decide_eq_true hc)
  simp only [ok4, isPair2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with (((((((((⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩ | ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩) |
    ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩) | ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩) |
    ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩) | ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩) |
    ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩) | ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩) |
    ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩) | ⟨⟨⟨h1, h2⟩, hne⟩, rfl, rfl⟩)
  · exact Or.inl ⟨c, e, by simp [h1], by simp [h2], hne, Or.inl rfl⟩
  · exact Or.inl ⟨b, e, by simp [h1], by simp [h2], hne, Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨b, c, by simp [h1], by simp [h2], hne, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact Or.inl ⟨a, e, by simp [h1], by simp [h2], hne, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact Or.inl ⟨a, c, by simp [h1], by simp [h2], hne,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · exact Or.inl ⟨a, b, by simp [h1], by simp [h2], hne,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  · exact Or.inr ⟨a, b, by simp [h1], by simp [h2], hne, Or.inl rfl⟩
  · exact Or.inr ⟨b, a, by simp [h1], by simp [h2], hne, Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨c, a, by simp [h1], by simp [h2], hne, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact Or.inr ⟨e, a, by simp [h1], by simp [h2], hne, Or.inr (Or.inr (Or.inr rfl))⟩

private lemma modelSignClass_eq_iff_pair {N : ℕ} {p q : PauliString N}
    (hq : modelSignClass q ≠ 0) :
    modelSignClass p = modelSignClass q ↔
      stringSign sXY p = stringSign sXY q ∧ stringSign sYZ p = stringSign sYZ q := by
  simp only [modelSignClass_def] at hq ⊢
  rcases Int.units_eq_one_or (stringSign sXY p) with h1 | h1 <;> rcases Int.units_eq_one_or
    (stringSign sYZ p) with h2 | h2 <;> rcases Int.units_eq_one_or (stringSign sXY q) with
    h3 | h3 <;> rcases Int.units_eq_one_or (stringSign sYZ q) with h4 | h4 <;> simp_all

private lemma mem_signSubbasis_nonzero_sparseBasis1D_four {L r : ℕ} [NeZero L]
    (hL : 4 < L) (hr : r < L) (k : Fin 4) (z₀ a₀ b₀ : PauliAxis)
    (hza : z₀ ≠ a₀) (hzb : z₀ ≠ b₀) (hab0 : a₀ ≠ b₀)
    (hkz : modelSignClass (singlePauliString (0 : Fin L) z₀) = k)
    (hk_ne0 : k ≠ 0) (p : PauliString L) :
    p ∈ signSubbasis (sparseBasis1D L 4 r) k ↔
      (∃ i : Fin L, p = singlePauliString i z₀) ∨
      (∃ i : Fin L, ∃ j ∈ Finset.Icc 1 (max r 1), ∃ a b : PauliAxis,
        a ∈ ({a₀, b₀} : Finset PauliAxis) ∧ b ∈ ({a₀, b₀} : Finset PauliAxis) ∧ a ≠ b ∧
        p = twoSitePauliString i (shiftFin i j) a b) ∨
      (∃ i : Fin L, p = contig3 i z₀ z₀ z₀) ∨
      (∃ i : Fin L, ∃ a ∈ ({a₀, b₀} : Finset PauliAxis),
        p = contig3 i z₀ a a ∨ p = contig3 i a z₀ a ∨ p = contig3 i a a z₀) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis,
        a ∈ ({a₀, b₀} : Finset PauliAxis) ∧ b ∈ ({a₀, b₀} : Finset PauliAxis) ∧ a ≠ b ∧
        (p = contig4 i z₀ z₀ a b ∨ p = contig4 i z₀ a z₀ b ∨ p = contig4 i z₀ a b z₀ ∨
         p = contig4 i a z₀ z₀ b ∨ p = contig4 i a z₀ b z₀ ∨ p = contig4 i a b z₀ z₀)) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis,
        a ∈ ({a₀, b₀} : Finset PauliAxis) ∧ b ∈ ({a₀, b₀} : Finset PauliAxis) ∧ a ≠ b ∧
        (p = contig4 i a b b b ∨ p = contig4 i b a b b ∨
         p = contig4 i b b a b ∨ p = contig4 i b b b a)) := by
  have hcl (q : PauliString L) :
      modelSignClass q = k ↔ stringSign sXY q = sXY z₀ ∧ stringSign sYZ q = sYZ z₀ := by
    rw [← hkz, modelSignClass_eq_iff_pair (hkz.symm ▸ hk_ne0), stringSign_single, stringSign_single]
  have hz3 := stringSign_contig3 (L := L) (by omega)
  have hz4 := stringSign_contig4 (L := L) (by omega)
  rw [mem_signSubbasis, mem_sparseBasis1D_four_iff hL]; constructor
  · rintro ⟨hp, hc⟩; rw [hcl] at hc
    rcases hp with rfl | ⟨i, a, rfl⟩ | ⟨i, j, hj, a, b, rfl⟩ | ⟨i, a, b, c, rfl⟩ |
        ⟨i, a, b, c, e, rfl⟩
    · exact absurd ((show modelSignClass (fun _ : Fin L ↦ none) = 0 by
        simp [modelSignClass_def, stringSign_def]).symm.trans ((hcl _).mpr hc)) hk_ne0.symm
    · rw [stringSign_single, stringSign_single] at hc
      obtain rfl := (table1_nz_1 z₀ a₀ b₀ a hza hzb hab0).mp hc; exact Or.inl ⟨i, rfl⟩
    · have hj' := Finset.mem_Icc.mp hj
      have hne := shiftFin_ne_self_of_lt i hj'.1 (by omega)
      rw [stringSign_twoSite sXY hne, stringSign_twoSite sYZ hne] at hc
      obtain ⟨ha, hb, hab⟩ := (table1_nz_2 z₀ a₀ b₀ a b hza hzb hab0).mp hc
      exact Or.inr (Or.inl ⟨i, j, hj, a, b, by simp [ha], by simp [hb], hab, rfl⟩)
    · rw [hz3, hz3] at hc
      rcases (table1_nz_3 z₀ a₀ b₀ a b c hza hzb hab0).mp hc with
        ⟨rfl, rfl, rfl⟩ | ⟨⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩⟩
      · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, b, by simp [hx], Or.inl rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, a, by simp [hx], Or.inr (Or.inl rfl)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, a, by simp [hx], Or.inr (Or.inr rfl)⟩)))
    · rw [hz4, hz4] at hc
      rcases table1_nz_4_decode z₀ a₀ b₀ a b c e i hza hzb hab0 hc with h6 | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h6⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h4⟩))))
  · rintro (⟨i, rfl⟩ | ⟨i, j, hj, a, b, ha, hb, hab, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, a, ha, rfl | rfl | rfl⟩ |
        ⟨i, a, b, ha, hb, hab, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
        ⟨i, a, b, ha, hb, hab, rfl | rfl | rfl | rfl⟩)
    · exact ⟨Or.inr (Or.inl ⟨i, z₀, rfl⟩),
        (hcl _).mpr ⟨stringSign_single sXY i z₀, stringSign_single sYZ i z₀⟩⟩
    · have hj' := Finset.mem_Icc.mp hj
      have hne := shiftFin_ne_self_of_lt i hj'.1 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      have ht := (table1_nz_2 z₀ a₀ b₀ a b hza hzb hab0).mpr ⟨ha, hb, hab⟩
      exact ⟨Or.inr (Or.inr (Or.inl ⟨i, j, hj, a, b, rfl⟩)), (hcl _).mpr
        ⟨by rw [stringSign_twoSite sXY hne, ht.1], by rw [stringSign_twoSite sYZ hne, ht.2]⟩⟩
    · have ht := (table1_nz_3 z₀ a₀ b₀ z₀ z₀ z₀ hza hzb hab0).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨i, z₀, z₀, z₀, rfl⟩))),
        (hcl _).mpr ⟨by rw [hz3, ht.1], by rw [hz3, ht.2]⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have ht := (table1_nz_3 z₀ a₀ b₀ z₀ a a hza hzb hab0).mpr (Or.inr (Or.inl ⟨rfl, rfl, ha⟩))
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨i, z₀, a, a, rfl⟩))),
        (hcl _).mpr ⟨by rw [hz3, ht.1], by rw [hz3, ht.2]⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have ht := (table1_nz_3 z₀ a₀ b₀ a z₀ a hza hzb hab0).mpr
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha⟩)))
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨i, a, z₀, a, rfl⟩))),
        (hcl _).mpr ⟨by rw [hz3, ht.1], by rw [hz3, ht.2]⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have ht := (table1_nz_3 z₀ a₀ b₀ a a z₀ hza hzb hab0).mpr
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ha⟩)))
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨i, a, a, z₀, rfl⟩))),
        (hcl _).mpr ⟨by rw [hz3, ht.1], by rw [hz3, ht.2]⟩⟩
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨i, _, _, _, _, rfl⟩))), (hcl _).mpr ?_⟩
      rw [hz4, hz4]
      exact of_decide_eq_true ((table1_nz_4_bool z₀ a₀ b₀ _ _ _ _ hza hzb hab0).trans
        (by simp [ok4, isPair2, ha, hb, hab]))

/-- **Table 1 (`tab:sign2`, row 2):** explicit characterization of `B_4^{(2)}`. -/
theorem mem_signSubbasis_one_sparseBasis1D_four {L r : ℕ} [NeZero L]
    (hL : 4 < L) (hr : r < L) (p : PauliString L) :
    p ∈ signSubbasis (sparseBasis1D L 4 r) 1 ↔
      (∃ i : Fin L, p = singlePauliString i .z) ∨
      (∃ i : Fin L, ∃ j ∈ Finset.Icc 1 (max r 1), ∃ a b : PauliAxis,
        a ∈ ({.x, .y} : Finset PauliAxis) ∧ b ∈ ({.x, .y} : Finset PauliAxis) ∧ a ≠ b ∧
        p = twoSitePauliString i (shiftFin i j) a b) ∨
      (∃ i : Fin L, p = contig3 i .z .z .z) ∨
      (∃ i : Fin L, ∃ a ∈ ({.x, .y} : Finset PauliAxis),
        p = contig3 i .z a a ∨ p = contig3 i a .z a ∨ p = contig3 i a a .z) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis,
        a ∈ ({.x, .y} : Finset PauliAxis) ∧ b ∈ ({.x, .y} : Finset PauliAxis) ∧ a ≠ b ∧
        (p = contig4 i .z .z a b ∨ p = contig4 i .z a .z b ∨ p = contig4 i .z a b .z ∨
         p = contig4 i a .z .z b ∨ p = contig4 i a .z b .z ∨ p = contig4 i a b .z .z)) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis,
        a ∈ ({.x, .y} : Finset PauliAxis) ∧ b ∈ ({.x, .y} : Finset PauliAxis) ∧ a ≠ b ∧
        (p = contig4 i a b b b ∨ p = contig4 i b a b b ∨
         p = contig4 i b b a b ∨ p = contig4 i b b b a)) :=
  mem_signSubbasis_nonzero_sparseBasis1D_four hL hr 1 .z .x .y (by decide) (by decide) (by decide)
    (by simp [modelSignClass_def, stringSign_single, sXY, sYZ]) (by decide) p

/-- **Table 1 (`tab:sign2`, row 3):** explicit characterization of `B_4^{(3)}`. -/
theorem mem_signSubbasis_two_sparseBasis1D_four {L r : ℕ} [NeZero L]
    (hL : 4 < L) (hr : r < L) (p : PauliString L) :
    p ∈ signSubbasis (sparseBasis1D L 4 r) 2 ↔
      (∃ i : Fin L, p = singlePauliString i .x) ∨
      (∃ i : Fin L, ∃ j ∈ Finset.Icc 1 (max r 1), ∃ a b : PauliAxis,
        a ∈ ({.y, .z} : Finset PauliAxis) ∧ b ∈ ({.y, .z} : Finset PauliAxis) ∧ a ≠ b ∧
        p = twoSitePauliString i (shiftFin i j) a b) ∨
      (∃ i : Fin L, p = contig3 i .x .x .x) ∨
      (∃ i : Fin L, ∃ a ∈ ({.y, .z} : Finset PauliAxis),
        p = contig3 i .x a a ∨ p = contig3 i a .x a ∨ p = contig3 i a a .x) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis,
        a ∈ ({.y, .z} : Finset PauliAxis) ∧ b ∈ ({.y, .z} : Finset PauliAxis) ∧ a ≠ b ∧
        (p = contig4 i .x .x a b ∨ p = contig4 i .x a .x b ∨ p = contig4 i .x a b .x ∨
         p = contig4 i a .x .x b ∨ p = contig4 i a .x b .x ∨ p = contig4 i a b .x .x)) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis,
        a ∈ ({.y, .z} : Finset PauliAxis) ∧ b ∈ ({.y, .z} : Finset PauliAxis) ∧ a ≠ b ∧
        (p = contig4 i a b b b ∨ p = contig4 i b a b b ∨
         p = contig4 i b b a b ∨ p = contig4 i b b b a)) :=
  mem_signSubbasis_nonzero_sparseBasis1D_four hL hr 2 .x .y .z (by decide) (by decide) (by decide)
    (by simp [modelSignClass_def, stringSign_single, sXY, sYZ]) (by decide) p

/-- **Table 1 (`tab:sign2`, row 4):** explicit characterization of `B_4^{(4)}`. -/
theorem mem_signSubbasis_three_sparseBasis1D_four {L r : ℕ} [NeZero L]
    (hL : 4 < L) (hr : r < L) (p : PauliString L) :
    p ∈ signSubbasis (sparseBasis1D L 4 r) 3 ↔
      (∃ i : Fin L, p = singlePauliString i .y) ∨
      (∃ i : Fin L, ∃ j ∈ Finset.Icc 1 (max r 1), ∃ a b : PauliAxis,
        a ∈ ({.x, .z} : Finset PauliAxis) ∧ b ∈ ({.x, .z} : Finset PauliAxis) ∧ a ≠ b ∧
        p = twoSitePauliString i (shiftFin i j) a b) ∨
      (∃ i : Fin L, p = contig3 i .y .y .y) ∨
      (∃ i : Fin L, ∃ a ∈ ({.x, .z} : Finset PauliAxis),
        p = contig3 i .y a a ∨ p = contig3 i a .y a ∨ p = contig3 i a a .y) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis,
        a ∈ ({.x, .z} : Finset PauliAxis) ∧ b ∈ ({.x, .z} : Finset PauliAxis) ∧ a ≠ b ∧
        (p = contig4 i .y .y a b ∨ p = contig4 i .y a .y b ∨ p = contig4 i .y a b .y ∨
         p = contig4 i a .y .y b ∨ p = contig4 i a .y b .y ∨ p = contig4 i a b .y .y)) ∨
      (∃ i : Fin L, ∃ a b : PauliAxis,
        a ∈ ({.x, .z} : Finset PauliAxis) ∧ b ∈ ({.x, .z} : Finset PauliAxis) ∧ a ≠ b ∧
        (p = contig4 i a b b b ∨ p = contig4 i b a b b ∨
         p = contig4 i b b a b ∨ p = contig4 i b b b a)) :=
  mem_signSubbasis_nonzero_sparseBasis1D_four hL hr 3 .y .x .z (by decide) (by decide) (by decide)
    (by simp [modelSignClass_def, stringSign_single, sXY, sYZ]) (by decide) p

end ModelSignSymmetry

/-! ### 4. Hamiltonian Sign Symmetry, Lemma 4.2 (`lm0`), and Conjugation (§4.2.2–§4.2.3) -/

section HamSignAndConj

/-- Number of sites carrying Pauli axis `a` in a Pauli string `p`. -/
def axisCount {N : ℕ} (a : PauliAxis) (p : PauliString N) : ℕ :=
  (Finset.univ.filter fun i ↦ p i = some a).card
theorem axisCount_def {N : ℕ} (a : PauliAxis) (p : PauliString N) :
    axisCount a p = (Finset.univ.filter fun i ↦ p i = some a).card := (rfl)

private lemma axis_filter_disjoint {N : ℕ} (p : PauliString N) (a b : PauliAxis) (hab : a ≠ b) :
    Disjoint (Finset.univ.filter fun i ↦ p i = some a)
      (Finset.univ.filter fun i ↦ p i = some b) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hab (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

theorem pauliStringDeg_eq_sum_axisCount {N : ℕ} (p : PauliString N) :
    pauliStringDeg p = axisCount .x p + axisCount .y p + axisCount .z p := by
  rw [pauliStringDeg_def, axisCount_def, axisCount_def, axisCount_def]
  have hpart : pauliStringSupport p = (Finset.univ.filter fun i ↦ p i = some .x) ∪
      (Finset.univ.filter fun i ↦ p i = some .y) ∪ (Finset.univ.filter fun i ↦ p i = some .z) := by
    ext i; simp only [mem_pauliStringSupport, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases h : p i with | none => simp | some a => cases a <;> simp
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨axis_filter_disjoint p .x .z (by decide), axis_filter_disjoint p .y .z (by decide)⟩),
    Finset.card_union_of_disjoint (axis_filter_disjoint p .x .y (by decide))]

/-- Hamiltonian sign-flip linear involution `t_a` scaling `M_p` by `(-1)^{axisCount a p}`
(eq. (4.9)). -/
noncomputable def hamSignFlip {N : ℕ} (a : PauliAxis) : PauliAlgebra N →ₗ[ℂ] PauliAlgebra N :=
  (pauliBasis N).constr ℂ fun p ↦ ((-1 : ℂ) ^ axisCount a p) • pauliMonomial p

@[simp] theorem hamSignFlip_pauliMonomial {N : ℕ} (a : PauliAxis) (p : PauliString N) :
    hamSignFlip a (pauliMonomial p) = ((-1 : ℂ) ^ axisCount a p) • pauliMonomial p := by
  conv_lhs => rw [← pauliBasis_apply N p, hamSignFlip, Module.Basis.constr_basis]

theorem hamSignFlip_involutive {N : ℕ} (a : PauliAxis) (x : PauliAlgebra N) :
    hamSignFlip a (hamSignFlip a x) = x := by
  conv_lhs => rw [eq_sum_pauliCoeff x]
  conv_rhs => rw [eq_sum_pauliCoeff x]
  simp only [map_sum, map_smul, hamSignFlip_pauliMonomial, smul_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1) = 1 by norm_num, one_pow, mul_one]

private lemma hamSignFlip_pair_sum {N : ℕ} (a : PauliAxis) (i j : Fin N) :
    hamSignFlip a (∑ b : PauliAxis, sigma i b * sigma j b) =
      ∑ b : PauliAxis, sigma i b * sigma j b := by
  rw [map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [sigma_sq, ← pauliMonomial_none, hamSignFlip_pauliMonomial]; simp [axisCount_def]
  · rw [sigma_mul_sigma_of_ne hij, hamSignFlip_pauliMonomial]
    have hcnt : axisCount a (fun s ↦ if s = i then some b else if s = j then some b else none) =
        if b = a then 2 else 0 := by
      rw [axisCount_def]; by_cases hba : b = a
      · subst hba
        have hf : Finset.univ.filter (fun s ↦
            (if s = i then some b else if s = j then some b else none) = some b) = {i, j} := by
          ext s; by_cases hsi : s = i <;> by_cases hsj : s = j <;> simp [hsi, hsj]
        rw [hf, Finset.card_pair hij, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · have hf : Finset.univ.filter (fun s ↦
            (if s = i then some b else if s = j then some b else none) = some a) = ∅ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; split_ifs <;> simp [hba]
        rw [hf, Finset.card_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
    rw [hcnt]; split_ifs <;> simp

theorem hamSignFlip_heisenberg1D (a : PauliAxis) (L : ℕ) [NeZero L] :
    hamSignFlip a (heisenberg1D L) = heisenberg1D L :=
  map_heisenberg1D_of_sum _ (hamSignFlip_pair_sum a)
theorem hamSignFlip_heisenbergJ1J2_1D (a : PauliAxis) (L : ℕ) [NeZero L] (J₂ : ℝ) :
    hamSignFlip a (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ :=
  map_heisenbergJ1J2_1D_of_sum J₂ _ (hamSignFlip_pair_sum a)
theorem hamSignFlip_heisenberg2D (a : PauliAxis) (L : ℕ) [NeZero L] :
    hamSignFlip a (heisenberg2D L) = heisenberg2D L :=
  map_heisenberg2D_of_sum _ (hamSignFlip_pair_sum a)
theorem hamSignFlip_heisenbergJ1J2_2D (a : PauliAxis) (L : ℕ) [NeZero L] (J₂ : ℝ) :
    hamSignFlip a (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ :=
  map_heisenbergJ1J2_2D_of_sum J₂ _ (hamSignFlip_pair_sum a)

/-- When `1 ≤ N`, `hamSignFlip .x` does not preserve multiplication. -/
theorem hamSignFlip_x_not_mul {N : ℕ} (hN : 1 ≤ N) :
    ∃ x y : PauliAlgebra N, hamSignFlip .x (x * y) ≠ hamSignFlip .x x * hamSignFlip .x y := by
  let i0 : Fin N := ⟨0, hN⟩; refine ⟨sigma i0 .x, sigma i0 .y, ?_⟩
  have hcnt (b : PauliAxis) : axisCount .x (singlePauliString i0 b) = if b = .x then 1 else 0 := by
    rw [axisCount_def]; by_cases hb : b = .x
    · subst hb; simp [show Finset.univ.filter (fun s ↦ singlePauliString i0 .x s = some .x) =
        {i0} from by ext s; by_cases h : s = i0 <;> simp [h, singlePauliString_def]]
    · simp [hb, show Finset.univ.filter (fun s ↦ singlePauliString i0 b s = some .x) = ∅ from by
        ext s; rw [singlePauliString_def]; by_cases h : s = i0 <;> simp [h, hb]]
  have hx : hamSignFlip .x (sigma i0 .x) = (-1 : ℂ) • sigma i0 .x := by
    rw [← pauliMonomial_single, ← singlePauliString_def, hamSignFlip_pauliMonomial, hcnt .x]
    simp [singlePauliString_def, pauliMonomial_single]
  have hy : hamSignFlip .x (sigma i0 .y) = sigma i0 .y := by
    rw [← pauliMonomial_single, ← singlePauliString_def, hamSignFlip_pauliMonomial, hcnt .y]
    simp [singlePauliString_def, pauliMonomial_single]
  have hz : hamSignFlip .x (sigma i0 .z) = sigma i0 .z := by
    rw [← pauliMonomial_single, ← singlePauliString_def, hamSignFlip_pauliMonomial, hcnt .z]
    simp [singlePauliString_def, pauliMonomial_single]
  rw [sigma_x_mul_y, map_smul, hx, hy, hz, smul_mul_assoc, sigma_x_mul_y, smul_smul]
  intro heq
  rw [← pauliMonomial_single] at heq
  have him := congrArg Complex.im ((pauliMonomial_smul_eq_iff Complex.I_ne_zero).mp heq).1
  norm_num at him

/-- Hamiltonian sign signature `η(u) ∈ {±1}³` with respect to `(t_x, t_y, t_z)` (eq. (4.10)). -/
def hamSignSig {N : ℕ} (p : PauliString N) : ℤˣ × ℤˣ × ℤˣ :=
  ((-1 : ℤˣ) ^ axisCount .x p, (-1 : ℤˣ) ^ axisCount .y p, (-1 : ℤˣ) ^ axisCount .z p)
theorem hamSignSig_def {N : ℕ} (p : PauliString N) : hamSignSig p =
    ((-1 : ℤˣ) ^ axisCount .x p, (-1 : ℤˣ) ^ axisCount .y p, (-1 : ℤˣ) ^ axisCount .z p) := (rfl)

/-- Parity-refined subbasis `B^{(i, j)}` (`j = 0` even degree, `j = 1` odd degree, §4.2.2). -/
def hamParitySubbasis {N : ℕ} (B : Finset (PauliString N)) (i : Fin 4) (j : Fin 2) :
    Finset (PauliString N) :=
  (signSubbasis B i).filter fun p ↦ pauliStringDeg p % 2 = j.1
theorem hamParitySubbasis_def {N : ℕ} (B : Finset (PauliString N)) (i : Fin 4) (j : Fin 2) :
    hamParitySubbasis B i j = (signSubbasis B i).filter fun p ↦ pauliStringDeg p % 2 = j.1 := (rfl)
theorem mem_hamParitySubbasis {N : ℕ} {B : Finset (PauliString N)} {i : Fin 4} {j : Fin 2}
    {p : PauliString N} :
    p ∈ hamParitySubbasis B i j ↔ p ∈ signSubbasis B i ∧ pauliStringDeg p % 2 = j.1 := by
  simp [hamParitySubbasis]

private lemma stringSign_eq_neg_one_pow {N : ℕ} (s : PauliAxis → ℤˣ) (p : PauliString N) :
    stringSign s p =
      (s .x) ^ axisCount .x p * (s .y) ^ axisCount .y p * (s .z) ^ axisCount .z p := by
  let fx := Finset.univ.filter fun i : Fin N ↦ p i = some .x
  let fy := Finset.univ.filter fun i : Fin N ↦ p i = some .y
  let fz := Finset.univ.filter fun i : Fin N ↦ p i = some .z
  rw [stringSign_def, ← Finset.prod_subset (Finset.subset_univ (fx ∪ fy ∪ fz)) fun i _ hi ↦ by
    simp only [fx, fy, fz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hi
    cases h : p i with | none => rfl | some a => cases a <;> simp_all]
  rw [Finset.prod_union (Finset.disjoint_union_left.mpr
      ⟨axis_filter_disjoint p .x .z (by decide), axis_filter_disjoint p .y .z (by decide)⟩),
    Finset.prod_union (axis_filter_disjoint p .x .y (by decide))]
  have hp : ∀ a, ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ p i = some a),
      Option.elim (p i) (1 : ℤˣ) s = (s a) ^ axisCount a p := fun a ↦ by
    rw [axisCount_def, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; rfl
  rw [hp .x, hp .y, hp .z]

private lemma neg_one_units_pow_eq_iff {a b : ℕ} :
    ((-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b) ↔ a % 2 = b % 2 := by
  rcases Nat.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
    rcases Nat.even_or_odd b with ⟨n, hn⟩ | ⟨n, hn⟩ <;> simp [hm, hn, pow_add, pow_mul, ← two_mul]

private lemma neg_one_units_pow_eq_one {a : ℕ} : (-1 : ℤˣ) ^ a = 1 ↔ a % 2 = 0 := by
  simpa using neg_one_units_pow_eq_iff (a := a) (b := 0)
private lemma neg_one_units_pow_eq_neg_one {a : ℕ} : (-1 : ℤˣ) ^ a = -1 ↔ a % 2 = 1 := by
  simpa using neg_one_units_pow_eq_iff (a := a) (b := 1)

theorem hamSignSig_eq_on_hamParitySubbasis {N : ℕ} {B : Finset (PauliString N)}
    {i : Fin 4} {j : Fin 2} {v w : PauliString N}
    (hv : v ∈ hamParitySubbasis B i j) (hw : w ∈ hamParitySubbasis B i j) :
    hamSignSig v = hamSignSig w := by
  rw [mem_hamParitySubbasis, mem_signSubbasis] at hv hw
  have hcls : modelSignClass v = modelSignClass w := hv.1.2.trans hw.1.2.symm
  have hsig : stringSign sXY v = stringSign sXY w ∧ stringSign sYZ v = stringSign sYZ w := by
    simp only [modelSignClass_def] at hcls
    rcases Int.units_eq_one_or (stringSign sXY v) with h1 | h1 <;> rcases Int.units_eq_one_or
      (stringSign sYZ v) with h2 | h2 <;> rcases Int.units_eq_one_or (stringSign sXY w) with
      h3 | h3 <;> rcases Int.units_eq_one_or (stringSign sYZ w) with h4 | h4 <;> simp_all
  simp_rw [stringSign_eq_neg_one_pow] at hsig
  have hxy' : (axisCount .x v + axisCount .y v) % 2 = (axisCount .x w + axisCount .y w) % 2 := by
    simpa [sXY, ← pow_add, one_pow, mul_one, neg_one_units_pow_eq_iff] using hsig.1
  have hyz' : (axisCount .y v + axisCount .z v) % 2 = (axisCount .y w + axisCount .z w) % 2 := by
    simpa [sYZ, ← pow_add, one_pow, mul_one, neg_one_units_pow_eq_iff] using hsig.2
  have hdeg : (axisCount .x v + axisCount .y v + axisCount .z v) % 2 =
      (axisCount .x w + axisCount .y w + axisCount .z w) % 2 := by
    simpa [pauliStringDeg_eq_sum_axisCount] using hv.2.trans hw.2.symm
  rw [hamSignSig_def, hamSignSig_def]; simp only [Prod.mk.injEq, neg_one_units_pow_eq_iff]; omega

private lemma mulOptionPauli_eq {u v w : Option PauliAxis} {c : PauliPhase}
    (h : pauliOptionMatrix u * pauliOptionMatrix v = c.toComplex • pauliOptionMatrix w) :
    mulOptionPauli u v = (c, w) := by
  have htr := congrArg (fun M ↦ (M * pauliOptionMatrix w).trace)
    ((pauliOptionMatrix_mul u v).symm.trans h)
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliOptionMatrix_mul] at htr
  split_ifs at htr with hw
  · exact Prod.ext (PauliPhase.toComplex_injective
      (by simpa using mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) htr)) hw
  · simp only [mul_zero] at htr
    exact absurd htr.symm (mul_ne_zero c.toComplex_ne_zero (by norm_num))

private def hasPauliDiff (u v : Option PauliAxis) : Prop :=
  ∃ a b : PauliAxis, u = some a ∧ v = some b ∧ a ≠ b

private instance instDecidableHasPauliDiff (u v : Option PauliAxis) :
    Decidable (hasPauliDiff u v) :=
  inferInstanceAs (Decidable (∃ a b : PauliAxis, u = some a ∧ v = some b ∧ a ≠ b))

private lemma mulOptionPauli_sq (u v : Option PauliAxis) :
    (mulOptionPauli u v).1.toComplex ^ 2 = if hasPauliDiff u v then (-1 : ℂ) else 1 := by
  rcases u with _ | a <;> rcases v with _ | b
  · rw [mulOptionPauli_eq (c := .one) (w := none) (by simp)]; simp [hasPauliDiff]
  · rw [mulOptionPauli_eq (c := .one) (w := some b) (by simp)]; simp [hasPauliDiff]
  · rw [mulOptionPauli_eq (c := .one) (w := some a) (by simp)]; simp [hasPauliDiff]
  · by_cases hab : a = b
    · subst hab; rw [mulOptionPauli_self]; simp [hasPauliDiff]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨a, b, rfl, rfl, hab⟩ h]
      cases a <;> cases b
      · exact absurd rfl hab
      · rw [mulOptionPauli_eq (c := .i) (w := some .z) (by simp [pauliMatrix_x_mul_y])]; simp
      · rw [mulOptionPauli_eq (c := .negI) (w := some .y) (by simp [pauliMatrix_x_mul_z])]; simp
      · rw [mulOptionPauli_eq (c := .negI) (w := some .z) (by simp [pauliMatrix_y_mul_x])]; simp
      · exact absurd rfl hab
      · rw [mulOptionPauli_eq (c := .i) (w := some .x) (by simp [pauliMatrix_y_mul_z])]; simp
      · rw [mulOptionPauli_eq (c := .i) (w := some .y) (by simp [pauliMatrix_z_mul_x])]; simp
      · rw [mulOptionPauli_eq (c := .negI) (w := some .x) (by simp [pauliMatrix_z_mul_y])]; simp
      · exact absurd rfl hab

private def pauliDiffCount {N : ℕ} (v w : PauliString N) : ℕ :=
  (Finset.univ.filter fun k ↦ hasPauliDiff (v k) (w k)).card

private lemma isSome_mulOptionPauli_snd (u v : Option PauliAxis) :
    (mulOptionPauli u v).2.isSome = decide (u ≠ v) := by
  by_cases h : (mulOptionPauli u v).2 = none
  · simp [(mulOptionPauli_snd_eq_none_iff u v).mp h]
  · simp [Option.isSome_iff_ne_none.mpr h, mt (mulOptionPauli_snd_eq_none_iff u v).mpr h]

private lemma pauliStringDeg_mul_parity {N : ℕ} (v w : PauliString N) :
    (pauliStringDeg v + pauliStringDeg w) % 2 =
      (pauliStringDeg (stringProdMonomial v w) + pauliDiffCount v w) % 2 := by
  have hsum (p : PauliString N) :
      pauliStringDeg p = ∑ k : Fin N, if (p k).isSome then 1 else 0 := by
    rw [pauliStringDeg_def, pauliStringSupport_def, Finset.card_filter]
  have hsite (k : Fin N) :
      ((if (v k).isSome then 1 else 0) + (if (w k).isSome then 1 else 0)) % 2 =
        ((if ((stringProdMonomial v w) k).isSome then 1 else 0) +
          (if hasPauliDiff (v k) (w k) then 1 else 0)) % 2 := by
    rw [stringProdMonomial_def, mulPauliString_snd_apply, isSome_mulOptionPauli_snd]
    rcases v k with _ | a <;> rcases w k with _ | b <;>
      [simp [hasPauliDiff]; simp [hasPauliDiff]; simp [hasPauliDiff];
        by_cases hab : a = b <;> simp [hab, hasPauliDiff]]
  rw [hsum v, hsum w, hsum (stringProdMonomial v w), pauliDiffCount, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc (∑ k, ((if (v k).isSome then 1 else 0) + (if (w k).isSome then 1 else 0))) % 2
      = (∑ k, (((if (v k).isSome then 1 else 0) + (if (w k).isSome then 1 else 0)) % 2)) % 2 :=
        Finset.sum_nat_mod _ _ _
    _ = (∑ k, (((if (stringProdMonomial v w k).isSome then 1 else 0) +
          (if hasPauliDiff (v k) (w k) then 1 else 0)) % 2)) % 2 := by simp_rw [hsite]
    _ = (∑ k, ((if (stringProdMonomial v w k).isSome then 1 else 0) +
          (if hasPauliDiff (v k) (w k) then 1 else 0))) % 2 := (Finset.sum_nat_mod _ _ _).symm

private lemma stringProdCoeff_sq {N : ℕ} (v w : PauliString N) :
    stringProdCoeff v w ^ 2 = (-1 : ℂ) ^ pauliDiffCount v w := by
  have hfold (L : List (Fin N)) (acc : PauliPhase) :
      ((L.map fun i ↦ (mulOptionPauli (v i) (w i)).1).foldl PauliPhase.mul acc).toComplex ^ 2 =
        acc.toComplex ^ 2 * (-1 : ℂ) ^ (L.countP fun i ↦ decide (hasPauliDiff (v i) (w i))) := by
    induction L generalizing acc with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons, List.foldl_cons, List.countP_cons, ih, PauliPhase.toComplex_mul,
        mul_pow, mulOptionPauli_sq]
      by_cases hdiff : hasPauliDiff (v i) (w i) <;> simp [hdiff, pow_add]
  have hcnt : (List.finRange N).countP (fun i ↦ decide (hasPauliDiff (v i) (w i))) =
      pauliDiffCount v w := by
    rw [List.countP_eq_length_filter, pauliDiffCount,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
    congr 1; ext i; simp
  have h := hfold (List.finRange N) .one
  rw [hcnt, PauliPhase.toComplex_one, one_pow, one_mul] at h
  simpa [stringProdCoeff_def, mulPauliString_def] using h

private lemma stringProdCoeff_mem_real_iff {N : ℕ} (v w : PauliString N) :
    stringProdCoeff v w ∈ ({1, -1} : Set ℂ) ↔ Even (pauliDiffCount v w) := by
  have hsq : stringProdCoeff v w ∈ ({1, -1} : Set ℂ) ↔ stringProdCoeff v w ^ 2 = 1 := by
    have hmem : stringProdCoeff v w ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
      rw [stringProdCoeff_def]; exact PauliPhase.toComplex_mem _
    rcases hmem with h | h | h | h <;> rw [h] <;> simp [Complex.ext_iff] <;> norm_num
  rw [hsq, stringProdCoeff_sq]
  rcases Nat.even_or_odd (pauliDiffCount v w) with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk]
  · simp [← two_mul, pow_mul]
  · simp only [pow_add, pow_mul, pow_one, neg_sq, one_pow, one_mul]
    exact ⟨fun h ↦ False.elim (by norm_num [Complex.ext_iff] at h),
      fun h ↦ False.elim (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h)⟩

private lemma stringProdCoeff_mem_imag_iff {N : ℕ} (v w : PauliString N) :
    stringProdCoeff v w ∈ ({Complex.I, -Complex.I} : Set ℂ) ↔ Odd (pauliDiffCount v w) := by
  rw [← Nat.not_even_iff_odd, ← stringProdCoeff_mem_real_iff]
  have hmem : stringProdCoeff v w ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
    rw [stringProdCoeff_def]; exact PauliPhase.toComplex_mem _
  rcases hmem with h | h | h | h <;> rw [h] <;> simp [Complex.ext_iff]

/-- **Lemma 4.2 (`lm0`, part 1):** for `v, w ∈ B^{(i, j)}`, `sC(v* w) ∈ {±1}` iff
`2 ∣ deg(M(v* w))`. -/
theorem lm0_same_parity {N : ℕ} {B : Finset (PauliString N)} {i : Fin 4} {j : Fin 2}
    {v w : PauliString N} (hv : v ∈ hamParitySubbasis B i j) (hw : w ∈ hamParitySubbasis B i j) :
    (Even (pauliStringDeg (stringProdMonomial v w)) → stringProdCoeff v w ∈ ({1, -1} : Set ℂ)) ∧
    (¬ Even (pauliStringDeg (stringProdMonomial v w)) →
      stringProdCoeff v w ∈ ({Complex.I, -Complex.I} : Set ℂ)) := by
  rw [mem_hamParitySubbasis] at hv hw
  have hpar := pauliStringDeg_mul_parity v w
  have hev : (pauliStringDeg v + pauliStringDeg w) % 2 = 0 := by omega
  rw [hev] at hpar; constructor
  · intro hm; rw [stringProdCoeff_mem_real_iff]; rw [Nat.even_iff] at hm ⊢; omega
  · intro hm; rw [stringProdCoeff_mem_imag_iff]
    rw [Nat.not_even_iff_odd] at hm; rw [Nat.odd_iff] at hm ⊢; omega

/-- **Lemma 4.2 (`lm0`, part 2):** for `v ∈ B^{(i, 1)}, w ∈ B^{(i, 2)}`, `sC(v* w) ∈ {±1}` iff
`2 ∤ deg(M(v* w))`. -/
theorem lm0_diff_parity {N : ℕ} {B : Finset (PauliString N)} {i : Fin 4}
    {v w : PauliString N} (hv : v ∈ hamParitySubbasis B i 0) (hw : w ∈ hamParitySubbasis B i 1) :
    (¬ Even (pauliStringDeg (stringProdMonomial v w)) →
      stringProdCoeff v w ∈ ({1, -1} : Set ℂ)) ∧
    (Even (pauliStringDeg (stringProdMonomial v w)) →
      stringProdCoeff v w ∈ ({Complex.I, -Complex.I} : Set ℂ)) := by
  rw [mem_hamParitySubbasis] at hv hw
  have hpar := pauliStringDeg_mul_parity v w
  have hodd : (pauliStringDeg v + pauliStringDeg w) % 2 = 1 := by
    have hv0 := hv.2; have hw1 := hw.2; change _ = 0 at hv0; change _ = 1 at hw1; omega
  rw [hodd] at hpar; constructor
  · intro hm; rw [stringProdCoeff_mem_real_iff]
    rw [Nat.not_even_iff_odd, Nat.odd_iff] at hm; rw [Nat.even_iff]; omega
  · intro hm; rw [stringProdCoeff_mem_imag_iff]
    rw [Nat.even_iff] at hm; rw [Nat.odd_iff]; omega

theorem hamSignSig_stringProdMonomial_of_same_class {N : ℕ} {v w : PauliString N}
    (hvw : modelSignClass v = modelSignClass w) :
    (hamSignSig (stringProdMonomial v w) = (1, 1, 1) ↔
      Even (pauliStringDeg (stringProdMonomial v w))) ∧
    (hamSignSig (stringProdMonomial v w) = (-1, -1, -1) ↔
      Odd (pauliStringDeg (stringProdMonomial v w))) := by
  set r := stringProdMonomial v w
  have hr0 := (modelSignClass_stringProdMonomial_eq_zero_iff v w).mpr hvw
  rw [modelSignClass_eq_zero_iff, modelSignSig_def, stringSign_eq_neg_one_pow,
    stringSign_eq_neg_one_pow, stringSign_eq_neg_one_pow] at hr0
  simp only [sXY, sYZ, Prod.mk.injEq] at hr0
  have h1 : (axisCount .x r + axisCount .y r) % 2 = 0 := by
    simpa [← pow_add, one_pow, mul_one, neg_one_units_pow_eq_one] using hr0.1
  have h2 : (axisCount .y r + axisCount .z r) % 2 = 0 := by
    simpa [← pow_add, one_pow, mul_one, neg_one_units_pow_eq_one] using hr0.2.1
  rw [hamSignSig_def, pauliStringDeg_eq_sum_axisCount]
  simp only [Prod.mk.injEq, neg_one_units_pow_eq_one, neg_one_units_pow_eq_neg_one,
    Nat.even_iff, Nat.odd_iff]; omega

/-- Conjugate symmetry transformation `c • M_p ↦ star c • M_p` (`§4.2.3`). -/
noncomputable def conjPauliMap (N : ℕ) : PauliAlgebra N →ₛₗ[starRingEnd ℂ] PauliAlgebra N where
  toFun := star; map_add' := star_add; map_smul' c x := star_smul c x

theorem conjPauliMap_apply {N : ℕ} (x : PauliAlgebra N) : conjPauliMap N x = star x := (rfl)
theorem conjPauliMap_smul_pauliMonomial {N : ℕ} (c : ℂ) (p : PauliString N) :
    conjPauliMap N (c • pauliMonomial p) = star c • pauliMonomial p := by
  rw [conjPauliMap_apply, star_smul, star_pauliMonomial]

theorem conjPauliMap_heisenberg1D (L : ℕ) [NeZero L] :
    conjPauliMap L (heisenberg1D L) = heisenberg1D L := (isSelfAdjoint_heisenberg1D L).star_eq
theorem conjPauliMap_heisenbergJ1J2_1D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    conjPauliMap L (heisenbergJ1J2_1D L J₂) = heisenbergJ1J2_1D L J₂ :=
  (isSelfAdjoint_heisenbergJ1J2_1D L J₂).star_eq
theorem conjPauliMap_heisenberg2D (L : ℕ) [NeZero L] :
    conjPauliMap (L * L) (heisenberg2D L) = heisenberg2D L := (isSelfAdjoint_heisenberg2D L).star_eq
theorem conjPauliMap_heisenbergJ1J2_2D (L : ℕ) [NeZero L] (J₂ : ℝ) :
    conjPauliMap (L * L) (heisenbergJ1J2_2D L J₂) = heisenbergJ1J2_2D L J₂ :=
  (isSelfAdjoint_heisenbergJ1J2_2D L J₂).star_eq

end HamSignAndConj

end Papers.arxiv_2604_01555
