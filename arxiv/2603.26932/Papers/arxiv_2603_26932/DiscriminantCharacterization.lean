module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, Alexander Van Werde, "On the
   satisfaction frequency of spectral characterization conditions", arXiv:2603.26932v1,
   https://arxiv.org/abs/2603.26932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26932.SylvesterDiscriminant
public import Papers.arxiv_2603_26932.WalkCharacterization

import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Discriminant Spectral Characterization and Asymptotic Conjectures (`arXiv:2603.26932v1`)

This module formalizes rational-orthogonal cospectrality of integer matrices, the odd square-free
discriminant spectral characterization theorem of Wang and Yu, concrete `{0, 1}` symmetric graph
witnesses, and the asymptotic discriminant satisfaction-frequency conjecture from Section 1.1.2 of
Nikita Lvov and Alexander Van Werde, *On the satisfaction frequency of spectral characterization
conditions* (`arXiv:2603.26932v1`), under standard Lean axioms.

## Main declarations

- `AreCospectralThroughRational`, `charpoly_eq_of_areCospectralThroughRational`,
  `matrixDiscriminant_eq_of_areCospectralThroughRational`,
  `areCospectralThroughRational_of_bivariateCharPoly_eq`: rational-orthogonal cospectrality of
  integer matrices and its connection to `bivariateCharPoly`.
- `areCospectralThroughRational_iff_exists_signedPerm`: odd and square-free matrix discriminant
  implies rational-orthogonal cospectrality reduces to signed-permutation conjugacy.
- `discWitnessM₂`, `discWitnessM₃`, `areCospectralThroughRational_discWitnessM₂_iff`,
  `areCospectralThroughRational_discWitnessM₃_iff`: symmetric `{0, 1}` adjacency matrices in
  `BinarySymMatrix 2` and `BinarySymMatrix 3` with odd square-free discriminant `-5`.
- `binarySymDiscNotDvdProb`, `binarySymDiscNotSqDvdProb`, `binarySymDiscOddSquarefreeProb`,
  `discPrimeFactor1`, `discPrimeFactor2`, `multipliable_discPrimeFactor2`,
  `tprod_discPrimeFactor2_ne_zero`, `DiscriminantSquareFreeConjecture`: asymptotic
  prime-divisibility and odd-square-free satisfaction-frequency conjecture for symmetric `{0, 1}`
  matrices.

## Source correspondence

- Definition 1.5 (`\label{def: CospectralThroughRational}`, `main.tex` lines 170–178):
  `AreCospectralThroughRational`, `areCospectralThroughRational_of_bivariateCharPoly_eq`.
- Theorem 1.6 (`\label{thm: DiscriminantCondition}`, Wang and Yu, `main.tex` lines 189–192):
  `areCospectralThroughRational_iff_exists_signedPerm`.
- Conjecture 1.7 (`\label{conj: Discriminant}`, Eqs. `\label{eq: Discriminant}`,
  `\label{eq:BreezyGem}`, `\label{eq:AncientGym}`, `main.tex` lines 197–212) and two-factor identity
  (`main.tex` line 1358): `binarySymDiscNotDvdProb`, `binarySymDiscNotSqDvdProb`,
  `binarySymDiscOddSquarefreeProb`, `discPrimeFactor1`, `discPrimeFactor2`,
  `six_sevenths_mul_discPrimeFactor2_two`, `DiscriminantSquareFreeConjecture`.
-/

public section

namespace Papers.arxiv_2603_26932

open scoped Matrix
open Polynomial

private lemma ite_true_of {α : Sort*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_of {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ## 1. Cospectrality Through a Rational Matrix -/

/-- Two `n × n` integer matrices `M` and `N` are cospectral through a rational matrix if there
exists a rational orthogonal matrix `Q` (`Q * Qᵀ = 1`) such that `N = Q * M * Qᵀ` over `ℚ`. -/
def AreCospectralThroughRational {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) ℚ,
    Q * Qᵀ = 1 ∧ N.map (Int.castRingHom ℚ) = Q * M.map (Int.castRingHom ℚ) * Qᵀ

lemma areCospectralThroughRational_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    AreCospectralThroughRational M N ↔
      ∃ Q : Matrix (Fin n) (Fin n) ℚ,
        Q * Qᵀ = 1 ∧ N.map (Int.castRingHom ℚ) = Q * M.map (Int.castRingHom ℚ) * Qᵀ := by
  rfl

@[simp]
lemma areCospectralThroughRational_iff {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ} :
    AreCospectralThroughRational M N ↔
      ∃ Q : Matrix (Fin n) (Fin n) ℚ,
        Q * Qᵀ = 1 ∧ N.map (Int.castRingHom ℚ) = Q * M.map (Int.castRingHom ℚ) * Qᵀ := by
  rfl

@[refl]
lemma AreCospectralThroughRational.refl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    AreCospectralThroughRational M M :=
  ⟨1, by simp, by simp⟩

@[symm]
lemma AreCospectralThroughRational.symm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    (h : AreCospectralThroughRational M N) : AreCospectralThroughRational N M := by
  rcases h with ⟨Q, hQQt, hN⟩
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQt
  refine ⟨Qᵀ, by simpa using hQtQ, ?_⟩
  rw [hN, Matrix.transpose_transpose]
  calc M.map (Int.castRingHom ℚ)
      = (Qᵀ * Q) * M.map (Int.castRingHom ℚ) * (Qᵀ * Q) := by simp [hQtQ]
    _ = Qᵀ * (Q * M.map (Int.castRingHom ℚ) * Qᵀ) * Q := by simp [Matrix.mul_assoc]

lemma AreCospectralThroughRational.trans {n : ℕ} {M N P : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : AreCospectralThroughRational M N) (h₂ : AreCospectralThroughRational N P) :
    AreCospectralThroughRational M P := by
  rcases h₁ with ⟨Q₁, hQ₁, hN⟩; rcases h₂ with ⟨Q₂, hQ₂, hP⟩
  refine ⟨Q₂ * Q₁, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁, hQ₁, Matrix.one_mul, hQ₂]
  · rw [hP, hN, Matrix.transpose_mul]; simp [Matrix.mul_assoc]

/-- Conjugacy by a signed permutation matrix implies rational-orthogonal cospectrality. -/
lemma AreCospectralThroughRational.of_signedPerm {n : ℕ} {M N S : Matrix (Fin n) (Fin n) ℤ}
    (hS : IsSignedPermMatrix S) (hN : N = S * M * Sᵀ) :
    AreCospectralThroughRational M N := by
  refine ⟨S.map (Int.castRingHom ℚ), hS.map_ratCast_mul_transpose, ?_⟩
  subst hN; rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]

/-- Integer matrices that are cospectral through a rational matrix have equal characteristic
polynomials. -/
theorem charpoly_eq_of_areCospectralThroughRational {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ}
    (h : AreCospectralThroughRational M N) : M.charpoly = N.charpoly := by
  rcases h with ⟨Q, hQQt, hN⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hN, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, mul_eq_one_comm.mp hQQt, Matrix.one_mul]

/-- Integer matrices that are cospectral through a rational matrix have equal matrix
discriminants. -/
theorem matrixDiscriminant_eq_of_areCospectralThroughRational {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℤ} (h : AreCospectralThroughRational M N) :
    matrixDiscriminant M = matrixDiscriminant N :=
  matrixDiscriminant_eq_of_charpoly_eq (charpoly_eq_of_areCospectralThroughRational h)

/-- When `M` and `N` are symmetric and `walkMatrix M ζ` is nonsingular, equality of bivariate
characteristic polynomials `Φ_{M, ζ} = Φ_{N, η}` implies `AreCospectralThroughRational M N`. -/
theorem areCospectralThroughRational_of_bivariateCharPoly_eq {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℤ} {ζ η : Fin n → ℤ}
    (hM : M.IsSymm) (hN : N.IsSymm) (hW : (walkMatrix M ζ).det ≠ 0)
    (hPhi : bivariateCharPoly M ζ = bivariateCharPoly N η) :
    AreCospectralThroughRational M N := by
  obtain ⟨Q, hQQt, hN_conj, _⟩ :=
    (bivariateCharPoly_eq_iff_exists_rat_orthogonal hM hN hW).mp hPhi
  exact ⟨Q, hQQt, hN_conj⟩

/-! ## 2. Discriminant Spectral Characterization -/

/-- Partial-fraction identity for a nonempty product of distinct linear factors over a field: `1`
is a polynomial combination of the complementary products `∏ s ∈ R.erase r, (X - C s)`. -/
private lemma exists_sum_mul_prod_erase_eq_one {K : Type*} [Field K] [DecidableEq K]
    (R : Finset K) (hR : R.Nonempty) :
    ∃ c : K → Polynomial K,
      ∑ r ∈ R, c r * (∏ s ∈ R.erase r, (X - C s)) = 1 := by
  induction hR using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨1, by simp⟩
  | cons a S ha _ ih =>
    rcases ih with ⟨c₀, hc₀⟩
    have hcop : IsCoprime (X - C a) (∏ s ∈ S, (X - C s)) :=
      IsCoprime.prod_right fun s hs ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_eval
        (isUnit_iff_ne_zero.mpr (by
          rw [eval_sub, eval_X, eval_C]
          exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hs ha).symm))
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨fun r ↦ if r = a then v else u * c₀ r, ?_⟩
    rw [Finset.cons_eq_insert, Finset.sum_insert ha, Finset.erase_insert ha]
    dsimp only
    rw [ite_true_of rfl]
    have hsum : ∑ r ∈ S, (if r = a then v else u * c₀ r) *
          (∏ s ∈ (insert a S).erase r, (X - C s)) =
        u * (X - C a) * ∑ r ∈ S, c₀ r * (∏ s ∈ S.erase r, (X - C s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hra : r ≠ a := ne_of_mem_of_not_mem hr ha
      have ha_erase : a ∉ S.erase r := fun hm ↦ ha (Finset.mem_of_mem_erase hm)
      rw [ite_false_of hra, Finset.erase_insert_of_ne hra.symm, Finset.prod_insert ha_erase]
      ring
    rw [hsum, hc₀, mul_one]; linear_combination huv

private lemma dotProduct_mulVec_of_isSymm {R : Type*} [CommRing R] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) R} (hB : B.IsSymm) (x y : Fin n → R) :
    (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (B *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]

/-- If `f ∈ K[X]` is monic, separable, and splits over `K`, then `f = ∏ r ∈ f.roots.toFinset,
(X - C r)`. -/
private lemma eq_prod_toFinset_roots_of_splits_separable {K : Type*} [Field K] [DecidableEq K]
    {f : Polynomial K} (hmon : f.Monic) (hsep : f.Separable) (hsp : f.Splits) :
    f = ∏ r ∈ f.roots.toFinset, (X - C r) := by
  have hprod := hsp.eq_prod_roots_of_monic hmon
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hsep
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  exact hprod

/-- If `B` is symmetric over a field `K` and `aeval B (X ^ k * ∏ s ∈ R, (X - C s)) = 0`, where
`s ≠ 0` for all `s ∈ R` when `1 ≤ k`, then any eigenvector `w ≠ 0` of `B` for `r ∈ R` with
multiplicity at most `1` in `B.charpoly` satisfies `w ⬝ᵥ w ≠ 0`. -/
private lemma self_dotProduct_ne_zero_of_simple_eigenvalue {K : Type*} [Field K]
    {n : ℕ} {B : Matrix (Fin n) (Fin n) K} (hB : B.IsSymm)
    {k : ℕ} {R : Finset K} (hann : aeval B (X ^ k * ∏ s ∈ R, (X - C s)) = 0)
    (hR0 : 1 ≤ k → ∀ s ∈ R, s ≠ 0) {r : K} (hr : r ∈ R)
    (hmult : B.charpoly.rootMultiplicity r ≤ 1)
    {w : Fin n → K} (hw_ne : w ≠ 0) (hw_eig : B *ᵥ w = r • w) :
    w ⬝ᵥ w ≠ 0 := by
  classical
  intro hww0
  obtain ⟨c, hc⟩ := exists_sum_mul_prod_erase_eq_one R ⟨r, hr⟩
  have hcop_Xk : IsCoprime (X ^ k) (∏ s ∈ R, (X - C s)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [pow_zero]; exact isCoprime_one_left
    · exact (IsCoprime.prod_right fun s hs ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_eval
        (by simp [hR0 hk_pos s hs])).symm).pow_left
  rcases hcop_Xk with ⟨u₀, v₀, huv₀⟩
  let P_zero : Matrix (Fin n) (Fin n) K := aeval B (v₀ * ∏ s ∈ R, (X - C s))
  let P_eig (s : K) : Matrix (Fin n) (Fin n) K :=
    aeval B (u₀ * X ^ k * c s * ∏ t ∈ R.erase s, (X - C t))
  have hsum_id : P_zero + ∑ s ∈ R, P_eig s = 1 := by
    have hpoly : v₀ * (∏ s ∈ R, (X - C s)) +
        ∑ s ∈ R, u₀ * X ^ k * c s * (∏ t ∈ R.erase s, (X - C t)) = 1 := by
      have hfactor : (∑ s ∈ R, u₀ * X ^ k * c s * (∏ t ∈ R.erase s, (X - C t))) =
          u₀ * X ^ k * ∑ s ∈ R, c s * (∏ t ∈ R.erase s, (X - C t)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hfactor, hc, mul_one]; linear_combination huv₀
    simpa [P_zero, P_eig, map_add, map_sum] using congr_arg (aeval B) hpoly
  have hBk_w : ∀ m : ℕ, (B ^ m) *ᵥ w = (r ^ m) • w := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw_eig,
        smul_smul, ← pow_succ]
  have hBpow_symm (m : ℕ) : (B ^ m).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_pow, hB.eq]
  have hw_orth_zero (y : Fin n → K) : w ⬝ᵥ (P_zero *ᵥ y) = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hann0 : aeval B (∏ s ∈ R, (X - C s)) = 0 := by simpa using hann
      have hP0 : P_zero = 0 := by dsimp [P_zero]; rw [map_mul, hann0, mul_zero]
      simp [hP0]
    · have hkill : (B ^ k) *ᵥ (P_zero *ᵥ y) = 0 := by
        rw [Matrix.mulVec_mulVec]
        have heq : B ^ k * P_zero = aeval B (v₀ * (X ^ k * ∏ s ∈ R, (X - C s))) := by
          dsimp [P_zero]
          have hpoly : X ^ k * (v₀ * ∏ s ∈ R, (X - C s)) = v₀ * (X ^ k * ∏ s ∈ R, (X - C s)) := by
            ring
          have haev := congr_arg (aeval B) hpoly
          simpa only [map_mul, map_pow, aeval_X] using haev
        rw [heq, map_mul, hann, mul_zero, Matrix.zero_mulVec]
      have hdot : (r ^ k) * (w ⬝ᵥ (P_zero *ᵥ y)) = 0 := by
        calc (r ^ k) * (w ⬝ᵥ (P_zero *ᵥ y)) = ((r ^ k) • w) ⬝ᵥ (P_zero *ᵥ y) := by
              rw [smul_dotProduct, smul_eq_mul]
          _ = ((B ^ k) *ᵥ w) ⬝ᵥ (P_zero *ᵥ y) := by rw [hBk_w]
          _ = w ⬝ᵥ ((B ^ k) *ᵥ (P_zero *ᵥ y)) := dotProduct_mulVec_of_isSymm (hBpow_symm k) _ _
          _ = 0 := by rw [hkill, dotProduct_zero]
      exact (mul_eq_zero.mp hdot).resolve_left (pow_ne_zero k (hR0 hk_pos r hr))
  have hPeig_eig {s : K} (hs : s ∈ R) (y : Fin n → K) :
       B *ᵥ (P_eig s *ᵥ y) = s • (P_eig s *ᵥ y) := by
    suffices hsub : B * P_eig s - s • P_eig s = 0 by
      have hmv := congr_arg (· *ᵥ y) hsub
      rw [Matrix.sub_mulVec, Matrix.zero_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec,
        Matrix.smul_mulVec] at hmv
      exact hmv
    have hpoly : (X - C s) * (u₀ * X ^ k * c s * ∏ t ∈ R.erase s, (X - C t)) =
        (u₀ * c s) * (X ^ k * ∏ t ∈ R, (X - C t)) := by
      rw [← Finset.mul_prod_erase R (fun t ↦ X - C t) hs]; ring
    have haev := congr_arg (aeval B) hpoly
    rw [show aeval B ((u₀ * c s) * (X ^ k * ∏ t ∈ R, (X - C t))) =
      aeval B (u₀ * c s) * aeval B (X ^ k * ∏ t ∈ R, (X - C t)) from map_mul _ _ _,
      hann, mul_zero] at haev
    change B * P_eig s - s • P_eig s = 0
    have hlhs : aeval B ((X - C s) * (u₀ * X ^ k * c s * ∏ t ∈ R.erase s, (X - C t))) =
        B * P_eig s - s • P_eig s := by
      rw [map_mul]
      change (aeval B (X - C s)) * P_eig s = B * P_eig s - s • P_eig s
      rw [map_sub, aeval_X, aeval_C, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul]
    exact hlhs.symm.trans haev
  have hw_orth_ne {s : K} (hs : s ∈ R) (hsr : s ≠ r) (y : Fin n → K) :
      w ⬝ᵥ (P_eig s *ᵥ y) = 0 := by
    have hdot : (r - s) * (w ⬝ᵥ (P_eig s *ᵥ y)) = 0 := by
      calc (r - s) * (w ⬝ᵥ (P_eig s *ᵥ y))
          = (r • w) ⬝ᵥ (P_eig s *ᵥ y) - w ⬝ᵥ (s • (P_eig s *ᵥ y)) := by
              rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_mul]
        _ = (B *ᵥ w) ⬝ᵥ (P_eig s *ᵥ y) - w ⬝ᵥ (B *ᵥ (P_eig s *ᵥ y)) := by
              rw [hw_eig, hPeig_eig hs]
        _ = 0 := sub_eq_zero.mpr (dotProduct_mulVec_of_isSymm hB _ _)
    exact (mul_eq_zero.mp hdot).resolve_left (sub_ne_zero.mpr hsr.symm)
  have hw_orth_eq (y : Fin n → K) : w ⬝ᵥ (P_eig r *ᵥ y) = 0 := by
    let fB : Module.End K (Fin n → K) := B.mulVecLin
    have hfB_char : fB.charpoly = B.charpoly := Matrix.charpoly_mulVecLin B
    have hw_mem : w ∈ fB.eigenspace r := Module.End.mem_eigenspace_iff.mpr hw_eig
    have hy_mem : P_eig r *ᵥ y ∈ fB.eigenspace r :=
      Module.End.mem_eigenspace_iff.mpr (hPeig_eig hr y)
    have hdim_le : Module.finrank K (fB.eigenspace r) ≤ 1 :=
      (LinearMap.finrank_eigenspace_le fB r).trans (hfB_char.symm ▸ hmult)
    have hspan_top : Submodule.span K ({w} : Set (Fin n → K)) = fB.eigenspace r := by
      refine Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)) ?_
      rw [finrank_span_singleton hw_ne]; exact hdim_le
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hspan_top.symm ▸ hy_mem)
    rw [← hα, dotProduct_smul, hww0, smul_zero]
  obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hw_ne
  let y₀ : Fin n → K := Pi.single idx 1
  have h1 : w ⬝ᵥ y₀ = w idx := by simp [y₀]
  have h2 : w ⬝ᵥ y₀ = 0 := by
    calc w ⬝ᵥ y₀ = w ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) K) *ᵥ y₀) := by rw [Matrix.one_mulVec]
      _ = w ⬝ᵥ ((P_zero + ∑ s ∈ R, P_eig s) *ᵥ y₀) := by rw [hsum_id]
      _ = w ⬝ᵥ (P_zero *ᵥ y₀) + ∑ s ∈ R, w ⬝ᵥ (P_eig s *ᵥ y₀) := by
            rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
      _ = 0 := by
            rw [hw_orth_zero, zero_add]
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            by_cases hsr : s = r
            · subst hsr; exact hw_orth_eq y₀
            · exact hw_orth_ne hs hsr y₀
  exact hidx (h1.symm.trans h2)

private lemma aeval_comm_of_mul_eq {K : Type*} [CommRing K] {n : ℕ}
    {B B' Q : Matrix (Fin n) (Fin n) K} (hcomm : B * Q = Q * B') (g : Polynomial K) :
    Polynomial.aeval B g * Q = Q * Polynomial.aeval B' g := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, add_mul, mul_add, ihp, ihq]
  | monomial m c =>
    have hpow : B ^ m * Q = Q * B' ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc B, hcomm,
          Matrix.mul_assoc, ← pow_succ']
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hpow]

private lemma dotProduct_mulVec_eq_zero_of_transpose_mul {K : Type*} [CommRing K] {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) K} (hiso : Qᵀ * Q = 0) (a b : Fin n → K) :
    (Q *ᵥ a) ⬝ᵥ (Q *ᵥ b) = 0 := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hiso, Matrix.zero_mulVec, zero_dotProduct]

private lemma pow_mul_eq_zero_of_isotropic_comm {K : Type*} [Field K] {n : ℕ}
    {B B' Q : Matrix (Fin n) (Fin n) K} (hB : B.IsSymm)
    (hcomm : B * Q = Q * B') (hiso : Qᵀ * Q = 0)
    {k : ℕ} {R : Finset K} (hann : aeval B (X ^ k * ∏ s ∈ R, (X - C s)) = 0)
    (hR0 : 1 ≤ k → ∀ s ∈ R, s ≠ 0)
    (hmult : ∀ s ∈ R, B.charpoly.rootMultiplicity s ≤ 1) :
    B ^ k * Q = 0 := by
  classical
  by_cases hR : R.Nonempty
  · obtain ⟨c, hc⟩ := exists_sum_mul_prod_erase_eq_one R hR
    have hcop_Xk : IsCoprime (X ^ k) (∏ s ∈ R, (X - C s)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [pow_zero]; exact isCoprime_one_left
      · exact (IsCoprime.prod_right fun s hs ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_eval
          (by simp [hR0 hk_pos s hs])).symm).pow_left
    rcases hcop_Xk with ⟨u₀, v₀, huv₀⟩
    let g_zero : Polynomial K := v₀ * ∏ s ∈ R, (X - C s)
    let g_eig (s : K) : Polynomial K := u₀ * X ^ k * c s * ∏ t ∈ R.erase s, (X - C t)
    let P_zero : Matrix (Fin n) (Fin n) K := aeval B g_zero
    let P_eig (s : K) : Matrix (Fin n) (Fin n) K := aeval B (g_eig s)
    have hsum_id : P_zero + ∑ s ∈ R, P_eig s = 1 := by
      have hpoly : g_zero + ∑ s ∈ R, g_eig s = 1 := by
        have hfactor : (∑ s ∈ R, g_eig s) =
            u₀ * X ^ k * ∑ s ∈ R, c s * (∏ t ∈ R.erase s, (X - C t)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by dsimp [g_eig]; ring
        dsimp [g_zero]; rw [hfactor, hc, mul_one]; linear_combination huv₀
      simpa [P_zero, P_eig, map_add, map_sum] using congr_arg (aeval B) hpoly
    have hBk_Pzero : B ^ k * P_zero = 0 := by
      have hpoly : X ^ k * g_zero = v₀ * (X ^ k * ∏ s ∈ R, (X - C s)) := by dsimp [g_zero]; ring
      have haev := congr_arg (aeval B) hpoly
      rw [map_mul, map_pow, aeval_X] at haev
      change B ^ k * P_zero = _ at haev
      rw [haev, map_mul, hann, mul_zero]
    have hPeig_kill {s : K} (hs : s ∈ R) (y : Fin n → K) : P_eig s *ᵥ (Q *ᵥ y) = 0 := by
      let w : Fin n → K := P_eig s *ᵥ (Q *ᵥ y)
      by_contra hw_ne
      have hw_range : w = Q *ᵥ (aeval B' (g_eig s) *ᵥ y) := by
        dsimp [w, P_eig]
        rw [Matrix.mulVec_mulVec, aeval_comm_of_mul_eq hcomm, ← Matrix.mulVec_mulVec]
      have hww0 : w ⬝ᵥ w = 0 := by
        rw [hw_range]; exact dotProduct_mulVec_eq_zero_of_transpose_mul hiso _ _
      have hw_eig : B *ᵥ w = s • w := by
        have hpoly : (X - C s) * g_eig s =
            (u₀ * c s) * (X ^ k * ∏ t ∈ R, (X - C t)) := by
          dsimp [g_eig]; rw [← Finset.mul_prod_erase R (fun t ↦ X - C t) hs]; ring
        have haev : aeval B (X - C s) * P_eig s = 0 := by
          calc aeval B (X - C s) * P_eig s = aeval B ((X - C s) * g_eig s) := (map_mul _ _ _).symm
            _ = aeval B ((u₀ * c s) * (X ^ k * ∏ t ∈ R, (X - C t))) := congr_arg (aeval B) hpoly
            _ = aeval B (u₀ * c s) * aeval B (X ^ k * ∏ t ∈ R, (X - C t)) := map_mul _ _ _
            _ = 0 := by rw [hann, mul_zero]
        rw [map_sub, aeval_X, aeval_C, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at haev
        dsimp [w]
        rw [Matrix.mulVec_mulVec, haev, Matrix.smul_mulVec]
      exact self_dotProduct_ne_zero_of_simple_eigenvalue hB hann hR0 hs (hmult s hs)
        hw_ne hw_eig hww0
    have hcol (y : Fin n → K) : (B ^ k * Q) *ᵥ y = 0 := by
      have hQy : Q *ᵥ y = P_zero *ᵥ (Q *ᵥ y) := by
        calc Q *ᵥ y = (1 : Matrix (Fin n) (Fin n) K) *ᵥ (Q *ᵥ y) := (Matrix.one_mulVec _).symm
          _ = (P_zero + ∑ s ∈ R, P_eig s) *ᵥ (Q *ᵥ y) := by rw [hsum_id]
          _ = P_zero *ᵥ (Q *ᵥ y) + ∑ s ∈ R, P_eig s *ᵥ (Q *ᵥ y) := by
                rw [Matrix.add_mulVec, Matrix.sum_mulVec]
          _ = P_zero *ᵥ (Q *ᵥ y) := by
                rw [Finset.sum_eq_zero fun s hs ↦ hPeig_kill hs y, add_zero]
      rw [← Matrix.mulVec_mulVec, hQy, Matrix.mulVec_mulVec, hBk_Pzero, Matrix.zero_mulVec]
    ext i j; simpa using congr_fun (hcol (Pi.single j 1)) i
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.prod_empty, mul_one, map_pow,
      aeval_X] at hann
    rw [hann, zero_mul]

private lemma mul_eq_zero_of_isotropic_comm_quad {K : Type*} [Field K] {n : ℕ}
    {B B' Q : Matrix (Fin n) (Fin n) K} (hB : B.IsSymm)
    (hcomm : B * Q = Q * B') (hiso : Qᵀ * Q = 0)
    {R : Finset K} (hann : aeval B (X ^ 2 * ∏ s ∈ R, (X - C s)) = 0)
    (hR0 : ∀ s ∈ R, s ≠ 0)
    (hmult : ∀ s ∈ R, B.charpoly.rootMultiplicity s ≤ 1)
    (hmult0 : B.charpoly.rootMultiplicity 0 ≤ 2) :
    B * Q = 0 := by
  classical
  have hB2Q : B ^ 2 * Q = 0 :=
    pow_mul_eq_zero_of_isotropic_comm hB hcomm hiso hann (fun _ ↦ hR0) hmult
  by_contra hBQ_ne
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, (B * Q) i₁ ≠ 0 := Function.ne_iff.mp hBQ_ne
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin n, (B * Q) i₁ j₁ ≠ 0 := Function.ne_iff.mp hi₁
  let b : Fin n → K := Pi.single j₁ 1
  let x : Fin n → K := Q *ᵥ b
  let z : Fin n → K := B *ᵥ x
  have hzi₁ : z i₁ ≠ 0 := by
    have hz_eq : z = (B * Q) *ᵥ b := by dsimp [z, x]; rw [Matrix.mulVec_mulVec]
    simpa [hz_eq, b] using hj₁
  have hz_ne : z ≠ 0 := fun h0 ↦ hzi₁ (congr_fun h0 i₁)
  have hB2x : (B ^ 2) *ᵥ x = 0 := by
    dsimp [x]; rw [Matrix.mulVec_mulVec, hB2Q, Matrix.zero_mulVec]
  have hBz : B *ᵥ z = 0 := by
    dsimp [z]; rw [Matrix.mulVec_mulVec, ← sq, hB2x]
  have hB2z : (B ^ 2) *ᵥ z = 0 := by rw [sq, ← Matrix.mulVec_mulVec, hBz, Matrix.mulVec_zero]
  have hz_range : z = Q *ᵥ (B' *ᵥ b) := by
    dsimp [z, x]; rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
  have hzx0 : z ⬝ᵥ x = 0 := by
    dsimp [x]; rw [hz_range]; exact dotProduct_mulVec_eq_zero_of_transpose_mul hiso _ _
  have hzz0 : z ⬝ᵥ z = 0 := by
    rw [hz_range]; exact dotProduct_mulVec_eq_zero_of_transpose_mul hiso _ _
  let fB : Module.End K (Fin n → K) := B.mulVecLin
  let V₀ : Submodule K (Fin n → K) := fB.genEigenspace 0 (2 : ℕ)
  have hmem_V₀ (v : Fin n → K) : v ∈ V₀ ↔ (B ^ 2) *ᵥ v = 0 := by
    rw [Module.End.mem_genEigenspace_nat, zero_smul, sub_zero, LinearMap.mem_ker]
    change (fB ^ 2) v = 0 ↔ (B ^ 2) *ᵥ v = 0
    rw [sq, sq, mul_apply_eq_comp, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]
  have hx_V₀ : x ∈ V₀ := (hmem_V₀ x).mpr hB2x
  have hz_V₀ : z ∈ V₀ := (hmem_V₀ z).mpr hB2z
  have hV₀_dim : Module.finrank K V₀ ≤ 2 :=
    (LinearMap.finrank_genEigenspace_le fB 0 2).trans
      ((Matrix.charpoly_mulVecLin B).symm ▸ hmult0)
  have hli : LinearIndependent K ![x, z] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hc
    have hBc : B *ᵥ (c 0 • x + c 1 • z) = 0 := by rw [hc, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBz, smul_zero,
      add_zero] at hBc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hBc).resolve_right hz_ne
    rw [hc0, zero_smul, zero_add] at hc
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hz_ne
    intro i; fin_cases i <;> assumption
  let S : Submodule K (Fin n → K) := Submodule.span K (Set.range ![x, z])
  have hS_le : S ≤ V₀ := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [hx_V₀, hz_V₀])
  have hS_eq : S = V₀ := by
    refine Submodule.eq_of_le_of_finrank_le hS_le ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hV₀_dim
  have hz_orth_V₀ {u : Fin n → K} (hu : u ∈ V₀) : z ⬝ᵥ u = 0 := by
    rw [← hS_eq] at hu
    refine Submodule.span_induction ?_ (by simp)
      (fun v₁ v₂ _ _ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
      (fun α v _ hv ↦ by rw [dotProduct_smul, hv, smul_zero]) hu
    rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [hzx0, hzz0]
  have hz_orth_all (y : Fin n → K) : z ⬝ᵥ y = 0 := by
    by_cases hR : R.Nonempty
    · obtain ⟨c, hc⟩ := exists_sum_mul_prod_erase_eq_one R hR
      have hcop_X2 : IsCoprime (X ^ 2) (∏ s ∈ R, (X - C s)) :=
        (IsCoprime.prod_right fun s hs ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_eval
          (by simp [hR0 s hs])).symm).pow_left
      rcases hcop_X2 with ⟨u₀, v₀, huv₀⟩
      let P_zero : Matrix (Fin n) (Fin n) K := aeval B (v₀ * ∏ s ∈ R, (X - C s))
      let P_eig (s : K) : Matrix (Fin n) (Fin n) K :=
        aeval B (u₀ * X ^ 2 * c s * ∏ t ∈ R.erase s, (X - C t))
      have hsum_id : P_zero + ∑ s ∈ R, P_eig s = 1 := by
        have hpoly : v₀ * (∏ s ∈ R, (X - C s)) +
            ∑ s ∈ R, u₀ * X ^ 2 * c s * (∏ t ∈ R.erase s, (X - C t)) = 1 := by
          have hfactor : (∑ s ∈ R, u₀ * X ^ 2 * c s * (∏ t ∈ R.erase s, (X - C t))) =
              u₀ * X ^ 2 * ∑ s ∈ R, c s * (∏ t ∈ R.erase s, (X - C t)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
          rw [hfactor, hc, mul_one]; linear_combination huv₀
        simpa [P_zero, P_eig, map_add, map_sum] using congr_arg (aeval B) hpoly
      have hP0_V₀ : P_zero *ᵥ y ∈ V₀ := by
        rw [hmem_V₀, Matrix.mulVec_mulVec]
        have hpoly : X ^ 2 * (v₀ * ∏ s ∈ R, (X - C s)) = v₀ * (X ^ 2 * ∏ s ∈ R, (X - C s)) := by
          ring
        have haev := congr_arg (aeval B) hpoly
        rw [map_mul, map_pow, aeval_X] at haev
        change B ^ 2 * P_zero = _ at haev
        rw [haev, map_mul, hann, mul_zero, Matrix.zero_mulVec]
      have hz_Peig {s : K} (hs : s ∈ R) : z ⬝ᵥ (P_eig s *ᵥ y) = 0 := by
        have heig : B *ᵥ (P_eig s *ᵥ y) = s • (P_eig s *ᵥ y) := by
          have hpoly : (X - C s) * (u₀ * X ^ 2 * c s * ∏ t ∈ R.erase s, (X - C t)) =
              (u₀ * c s) * (X ^ 2 * ∏ t ∈ R, (X - C t)) := by
            rw [← Finset.mul_prod_erase R (fun t ↦ X - C t) hs]; ring
          have haev : aeval B (X - C s) * P_eig s = 0 := by
            calc aeval B (X - C s) * P_eig s
                = aeval B ((X - C s) * (u₀ * X ^ 2 * c s * ∏ t ∈ R.erase s, (X - C t))) :=
                  (map_mul _ _ _).symm
              _ = aeval B ((u₀ * c s) * (X ^ 2 * ∏ t ∈ R, (X - C t))) :=
                  congr_arg (aeval B) hpoly
              _ = aeval B (u₀ * c s) * aeval B (X ^ 2 * ∏ t ∈ R, (X - C t)) := map_mul _ _ _
              _ = 0 := by rw [hann, mul_zero]
          rw [map_sub, aeval_X, aeval_C, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
            Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at haev
          rw [Matrix.mulVec_mulVec, haev, Matrix.smul_mulVec]
        have hdot : s * (z ⬝ᵥ (P_eig s *ᵥ y)) = 0 := by
          calc s * (z ⬝ᵥ (P_eig s *ᵥ y)) = z ⬝ᵥ (s • (P_eig s *ᵥ y)) := by
                rw [dotProduct_smul, smul_eq_mul]
            _ = z ⬝ᵥ (B *ᵥ (P_eig s *ᵥ y)) := by rw [heig]
            _ = (B *ᵥ z) ⬝ᵥ (P_eig s *ᵥ y) := (dotProduct_mulVec_of_isSymm hB _ _).symm
            _ = 0 := by rw [hBz, zero_dotProduct]
        exact (mul_eq_zero.mp hdot).resolve_left (hR0 s hs)
      calc z ⬝ᵥ y = z ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) K) *ᵥ y) := by rw [Matrix.one_mulVec]
        _ = z ⬝ᵥ ((P_zero + ∑ s ∈ R, P_eig s) *ᵥ y) := by rw [hsum_id]
        _ = z ⬝ᵥ (P_zero *ᵥ y) + ∑ s ∈ R, z ⬝ᵥ (P_eig s *ᵥ y) := by
              rw [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
        _ = 0 := by
              rw [hz_orth_V₀ hP0_V₀, zero_add, Finset.sum_eq_zero fun s hs ↦ hz_Peig hs]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.prod_empty, mul_one, map_pow,
        aeval_X] at hann
      exact hz_orth_V₀ ((hmem_V₀ y).mpr (by rw [hann, Matrix.zero_mulVec]))
  exact hzi₁ ((by simp : z ⬝ᵥ Pi.single i₁ 1 = z i₁).symm.trans (hz_orth_all (Pi.single i₁ 1)))

private lemma charpoly_sub_smul_one {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (α : R) :
    (B - α • (1 : Matrix (Fin n) (Fin n) R)).charpoly = B.charpoly.comp (X + C α) := by
  let shiftHom : Polynomial R →+* Polynomial R := Polynomial.eval₂RingHom Polynomial.C (X + C α)
  have hcomp (p : Polynomial R) : p.comp (X + C α) = shiftHom p := rfl
  rw [hcomp, Matrix.charpoly, Matrix.charpoly, RingHom.map_det]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp [shiftHom, Matrix.charmatrix, sub_eq_add_neg, add_assoc, add_comm]
  · simp [shiftHom, Matrix.charmatrix, hij]

private lemma sq_prime_dvd_det_of_symm_quad_ker {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.IsSymm) {p : ℕ} (hp : p.Prime) {u : Fin n → ℤ} {j₀ : Fin n}
    (huj₀ : ¬ ((p : ℤ) ∣ u j₀)) (hp_Bu : ∀ i : Fin n, (p : ℤ) ∣ (B *ᵥ u) i)
    (hp2_uBu : (p : ℤ) ^ 2 ∣ u ⬝ᵥ (B *ᵥ u)) :
    (p : ℤ) ^ 2 ∣ B.det := by
  let B₁ := B.updateCol j₀ (fun i ↦ ∑ k : Fin n, u k • B i k)
  have hB₁_det : B₁.det = u j₀ * B.det := by
    simpa [B₁, smul_eq_mul] using Matrix.det_updateCol_sum B j₀ u
  have hB₁_col (i : Fin n) : B₁ i j₀ = (B *ᵥ u) i := by
    simp [B₁, Matrix.mulVec, dotProduct, mul_comm]
  let B₂ := B₁.updateRow j₀ (∑ i : Fin n, u i • B₁ i)
  have hB₂_det : B₂.det = u j₀ * (u j₀ * B.det) := by
    rw [← hB₁_det]; simpa [B₂, smul_eq_mul] using Matrix.det_updateRow_sum B₁ j₀ u
  have hB₂_diag : B₂ j₀ j₀ = u ⬝ᵥ (B *ᵥ u) := by
    simp [B₂, hB₁_col, dotProduct]
  have hB₂_row {j : Fin n} (hj : j ≠ j₀) : B₂ j₀ j = (B *ᵥ u) j := by
    simp only [B₂, Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      B₁, Matrix.updateCol_ne hj, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : B i j = B j i := congr_fun (congr_fun hB.eq.symm i) j
    rw [hsym, mul_comm]
  have hp2_B₂ : (p : ℤ) ^ 2 ∣ B₂.det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
    by_cases hσ : σ j₀ = j₀
    · have hd : (p : ℤ) ^ 2 ∣ B₂ (σ j₀) j₀ := by rwa [hσ, hB₂_diag]
      exact dvd_trans hd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₀))
    · let j₁ : Fin n := σ.symm j₀
      have hj₁_apply : σ j₁ = j₀ := σ.apply_symm_apply j₀
      have hj₁_ne : j₁ ≠ j₀ := fun h ↦ hσ (h ▸ hj₁_apply)
      have hd₀ : (p : ℤ) ∣ B₂ (σ j₀) j₀ := by
        simp only [B₂, Matrix.updateRow_ne hσ, hB₁_col]; exact hp_Bu (σ j₀)
      have hd₁ : (p : ℤ) ∣ B₂ (σ j₁) j₁ := by
        rw [hj₁_apply, hB₂_row hj₁_ne]; exact hp_Bu j₁
      have hsub := Finset.prod_dvd_prod_of_subset ({j₁, j₀} : Finset (Fin n)) Finset.univ
        (fun j ↦ B₂ (σ j) j) (Finset.subset_univ _)
      rw [Finset.prod_pair hj₁_ne] at hsub
      exact sq (p : ℤ) ▸ dvd_trans (mul_dvd_mul hd₁ hd₀) hsub
  rw [hB₂_det] at hp2_B₂
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact ((hp_int.coprime_iff_not_dvd.mpr huj₀).pow_left).dvd_of_dvd_mul_left
    (((hp_int.coprime_iff_not_dvd.mpr huj₀).pow_left).dvd_of_dvd_mul_left hp2_B₂)

private lemma no_prime_dvd_denom_of_odd_squarefree_disc {n : ℕ}
    {M N P : Matrix (Fin n) (Fin n) ℤ} (hM : M.IsSymm)
    (hodd : Odd (matrixDiscriminant M)) (hsqf : Squarefree (matrixDiscriminant M))
    {d : ℕ} (hPPt : P * Pᵀ = ((d : ℤ) ^ 2) • 1) (hMPt : M * Pᵀ = Pᵀ * N)
    (hPMPt : P * M * Pᵀ = ((d : ℤ) ^ 2) • N)
    {p : ℕ} (hp : p.Prime) (hpd : p ∣ d)
    {i₀ j₀ : Fin n} (hij₀ : ¬ ((p : ℤ) ∣ P i₀ j₀)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let φp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hpd_int : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  have hφd2 : φp ((d : ℤ) ^ 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_pow hpd_int (by decide : 2 ≠ 0))
  let Pbar := P.map φp
  have hPbar_ij : Pbar i₀ j₀ ≠ 0 := fun h0 ↦ hij₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hPbar_iso : (Pbarᵀ)ᵀ * Pbarᵀ = 0 := by
    rw [Matrix.transpose_transpose, ← Matrix.transpose_map, ← Matrix.map_mul, hPPt]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hφd2, zero_mul,
      Matrix.zero_apply]
  by_cases hp_disc : (p : ℤ) ∣ matrixDiscriminant M
  · have hp_ne2 : p ≠ 2 := by
      rintro rfl
      rcases hodd with ⟨k, hk⟩
      rcases hp_disc with ⟨q, hq⟩
      omega
    have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
    have hp2_not_disc : ¬ ((p : ℤ) ^ 2 ∣ matrixDiscriminant M) :=
      (int_squarefree_iff_forall_prime_not_sq_dvd _).mp hsqf p hp
    have hexact : ExactPrimeDvd p (polyDiscriminant M.charpoly) :=
      exactPrimeDvd_iff.mpr ⟨matrixDiscriminant_def M ▸ hp_disc,
        matrixDiscriminant_def M ▸ hp2_not_disc⟩
    obtain ⟨a, ξ, hξ_sqf, hξ_eval, hfac, hp2_eval⟩ :=
      (exactPrimeDvd_polyDiscriminant_iff hp hp_odd M.charpoly_monic).mp hexact
    let M' : Matrix (Fin n) (Fin n) ℤ := M - a • 1
    let N' : Matrix (Fin n) (Fin n) ℤ := N - a • 1
    have hM'_symm : M'.IsSymm := hM.sub (Matrix.isSymm_one.smul a)
    have hM'Pt : M' * Pᵀ = Pᵀ * N' := by
      dsimp [M', N']
      rw [Matrix.sub_mul, Matrix.mul_sub, hMPt, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one]
    have hPM'Pt : P * M' * Pᵀ = ((d : ℤ) ^ 2) • N' := by
      dsimp [M', N']
      rw [Matrix.mul_sub, Matrix.sub_mul, hPMPt, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hPPt, smul_sub, smul_comm]
    have hp2_not_det : ¬ ((p : ℤ) ^ 2 ∣ M'.det) := by
      intro hdvd
      apply hp2_eval
      have heval : M.charpoly.eval a = (-1 : ℤ) ^ n * M'.det := by
        have hneg : Matrix.scalar (Fin n) a - M = -M' := by
          ext i j; by_cases hij : i = j <;> simp [M', hij, sub_eq_add_neg]
        rw [Matrix.eval_charpoly, hneg, Matrix.det_neg, Fintype.card_fin]
      rw [heval]
      exact dvd_mul_of_dvd_right hdvd _
    let α : ZMod p := (a : ZMod p)
    have hξ_mon : ξ.Monic := ((monic_X_sub_C α).pow 2).of_mul_monic_left
      (hfac ▸ M.charpoly_monic.map φp)
    let ξ₀ : Polynomial (ZMod p) := ξ.comp (X + C α)
    have hξ₀_mon : ξ₀.Monic := hξ_mon.comp (monic_X_add_C α) (by simp)
    have hξ₀_eval0 : ξ₀.eval 0 ≠ 0 := by simpa [ξ₀, α] using hξ_eval
    have hξ₀_sep : ξ₀.Separable := by
      have hξ_sep : ξ.Separable := PerfectField.separable_iff_squarefree.mpr hξ_sqf
      rcases hξ_sep with ⟨u, v, huv⟩
      refine ⟨u.comp (X + C α), v.comp (X + C α), ?_⟩
      have hderiv : ξ₀.derivative = ξ.derivative.comp (X + C α) := by
        dsimp [ξ₀]; simp [Polynomial.derivative_comp]
      rw [hderiv, ← Polynomial.mul_comp, ← Polynomial.mul_comp, ← Polynomial.add_comp, huv,
        Polynomial.one_comp]
    have hM'bar_char : (M'.map φp).charpoly = X ^ 2 * ξ₀ := by
      have hmap_sub : M'.map φp = M.map φp - α • 1 := by
        ext i j
        dsimp only [M', α]
        rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply,
          Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_sub, map_mul]
        by_cases hij : i = j
        · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]; rfl
        · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]; rfl
      rw [hmap_sub, charpoly_sub_smul_one, Matrix.charpoly_map, hfac, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        add_sub_cancel_right]
    let K := Polynomial.SplittingField ξ₀
    let ιK : ZMod p →+* K := algebraMap (ZMod p) K
    let ξK : Polynomial K := ξ₀.map ιK
    have hξK_mon : ξK.Monic := hξ₀_mon.map ιK
    have hξK_sep : ξK.Separable := hξ₀_sep.map
    have hξK_sp : ξK.Splits := Polynomial.SplittingField.splits ξ₀
    have hξK_eval0 : ξK.eval 0 ≠ 0 := by
      have hev : ξK.eval 0 = ιK (ξ₀.eval 0) := by
        dsimp [ξK]; rw [← map_zero ιK, Polynomial.eval_map_apply]
      rw [hev]; exact (map_ne_zero ιK).mpr hξ₀_eval0
    let R : Finset K := (by classical exact ξK.roots.toFinset)
    have hξK_prod : ξK = ∏ s ∈ R, (X - C s) := by
      classical exact eq_prod_toFinset_roots_of_splits_separable hξK_mon hξK_sep hξK_sp
    have hR0 : ∀ s ∈ R, s ≠ 0 := fun s hs ↦ by
      classical
      have hroot : ξK.eval s = 0 := (Polynomial.mem_roots hξK_mon.ne_zero).mp
        (Multiset.mem_toFinset.mp hs)
      rintro rfl; exact hξK_eval0 hroot
    let M'K : Matrix (Fin n) (Fin n) K := (M'.map φp).map ιK
    let N'K : Matrix (Fin n) (Fin n) K := (N'.map φp).map ιK
    let QK : Matrix (Fin n) (Fin n) K := Pbarᵀ.map ιK
    have hM'K_symm : M'K.IsSymm := (hM'_symm.map φp).map ιK
    have hM'K_comm : M'K * QK = QK * N'K := by
      dsimp [M'K, N'K, QK, Pbar]
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.transpose_map, ← Matrix.map_mul,
        ← Matrix.map_mul, hM'Pt]
    have hQK_iso : QKᵀ * QK = 0 := by
      dsimp [QK]; rw [← Matrix.transpose_map, ← Matrix.map_mul, hPbar_iso]
      exact Matrix.map_zero ιK (map_zero ιK)
    have hM'K_char : M'K.charpoly = X ^ 2 * ξK := by
      dsimp [M'K, ξK]
      rw [Matrix.charpoly_map, hM'bar_char, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X]
    have hann : aeval M'K (X ^ 2 * ∏ s ∈ R, (X - C s)) = 0 := by
      rw [← hξK_prod, ← hM'K_char]; exact Matrix.aeval_self_charpoly M'K
    have hX2_ne : (X ^ 2 : Polynomial K) ≠ 0 := pow_ne_zero 2 X_ne_zero
    have hmult (s : K) (hs : s ∈ R) : M'K.charpoly.rootMultiplicity s ≤ 1 := by
      classical
      rw [hM'K_char, Polynomial.rootMultiplicity_mul (mul_ne_zero hX2_ne hξK_mon.ne_zero)]
      have hm1 : (X ^ 2 : Polynomial K).rootMultiplicity s = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [pow_ne_zero 2 (hR0 s hs)])
      have hm2 : ξK.rootMultiplicity s ≤ 1 := by
        rw [← Polynomial.count_roots]
        exact (Multiset.nodup_iff_count_le_one.mp (Polynomial.nodup_roots hξK_sep)) s
      omega
    have hmult0 : M'K.charpoly.rootMultiplicity 0 ≤ 2 := by
      rw [hM'K_char, Polynomial.rootMultiplicity_mul (mul_ne_zero hX2_ne hξK_mon.ne_zero)]
      have hm1 : (X ^ 2 : Polynomial K).rootMultiplicity 0 = 2 := by
        simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) 2
      have hm2 : ξK.rootMultiplicity 0 = 0 := Polynomial.rootMultiplicity_eq_zero hξK_eval0
      omega
    have hM'K_QK : M'K * QK = 0 :=
      mul_eq_zero_of_isotropic_comm_quad hM'K_symm hM'K_comm hQK_iso hann hR0 hmult hmult0
    have hM'bar_Pt : M'.map φp * Pbarᵀ = 0 := by
      ext i j; apply ιK.injective
      have hij := congr_fun (congr_fun hM'K_QK i) j
      rw [← Matrix.map_mul] at hij
      simpa [M'K, QK] using hij
    let ubar : Fin n → ZMod p := fun j ↦ Pbarᵀ j i₀
    have hubar_j0 : ubar j₀ ≠ 0 := hPbar_ij
    have hubar_ker : M'.map φp *ᵥ ubar = 0 := by
      ext i; simpa [ubar, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
        congr_fun (congr_fun hM'bar_Pt i) i₀
    let vbar : Fin n → ZMod p := fun i ↦ (ubar j₀)⁻¹ * Pbarᵀ j₀ i
    have hvbar_i0 : vbar i₀ = 1 := inv_mul_cancel₀ hubar_j0
    have hPbar_rank1 (i j : Fin n) : Pbar i j = vbar i * ubar j := by
      let wi : Fin n → ZMod p := fun k ↦ Pbarᵀ k i
      have hwi_ker : M'.map φp *ᵥ wi = 0 := by
        ext k; simpa [wi, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
          congr_fun (congr_fun hM'bar_Pt k) i
      let wi' : Fin n → ZMod p := wi - vbar i • ubar
      have hwi'_j0 : wi' j₀ = 0 := by
        change Pbarᵀ j₀ i - ((ubar j₀)⁻¹ * Pbarᵀ j₀ i) * ubar j₀ = 0
        rw [mul_right_comm, inv_mul_cancel₀ hubar_j0, one_mul, sub_self]
      have hwi'_zero : wi' = 0 := by
        by_contra hne
        have hwi'_ker : M'.map φp *ᵥ wi' = 0 := by
          dsimp [wi']; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hwi_ker, hubar_ker,
            smul_zero, sub_zero]
        refine hp2_not_det (sq_prime_dvd_det_of_two_ker_mod hp hubar_ker hwi'_ker fun c₀ c₁ hc ↦ ?_)
        have hc_j0 := congr_fun hc j₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwi'_j0, mul_zero, add_zero,
          Pi.zero_apply] at hc_j0
        have hc₀ : c₀ = 0 := (mul_eq_zero.mp hc_j0).resolve_right hubar_j0
        rw [hc₀, zero_smul, zero_add] at hc
        exact ⟨hc₀, (smul_eq_zero.mp hc).resolve_right hne⟩
      have hsub0 : Pbar i j - vbar i * ubar j = 0 := by
        simpa [wi', wi, mul_comm] using congr_fun hwi'_zero j
      exact sub_eq_zero.mp hsub0
    let u : Fin n → ℤ := fun j ↦ (ubar j).val
    let v : Fin n → ℤ := fun i ↦ (vbar i).val
    have hp_not_u : ¬ ((p : ℤ) ∣ u j₀) := fun hdvd ↦
      hubar_j0 (by simpa [u] using (ZMod.intCast_zmod_eq_zero_iff_dvd (u j₀) p).mpr hdvd)
    have hp_not_v : ¬ ((p : ℤ) ∣ v i₀) := fun hdvd ↦
      one_ne_zero (α := ZMod p) (hvbar_i0 ▸
        by simpa [v] using (ZMod.intCast_zmod_eq_zero_iff_dvd (v i₀) p).mpr hdvd)
    have hp_M'u (j : Fin n) : (p : ℤ) ∣ (M' *ᵥ u) j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        (by simpa [φp, u, Matrix.mulVec, dotProduct] using congr_fun hubar_ker j)
    have hPi0_dvd (j : Fin n) : (p : ℤ) ∣ P i₀ j - v i₀ * u j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
        simp only [Int.cast_sub, Int.cast_mul, u, v, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact sub_eq_zero.mpr (hPbar_rank1 i₀ j))
    choose r₀ hr₀ using hPi0_dvd
    have hPi0_eq : P i₀ = v i₀ • u + (p : ℤ) • r₀ := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hr₀ j]
    have hquad_entry : (P * M' * Pᵀ) i₀ i₀ = (P i₀) ⬝ᵥ (M' *ᵥ P i₀) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hp2_entry : (p : ℤ) ^ 2 ∣ (P * M' * Pᵀ) i₀ i₀ := by
      rw [hPM'Pt]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpd_int 2) (N' i₀ i₀)
    have hexpand : (P i₀) ⬝ᵥ (M' *ᵥ P i₀) =
        (v i₀) ^ 2 * (u ⬝ᵥ (M' *ᵥ u)) +
          (p : ℤ) * (2 * v i₀ * (r₀ ⬝ᵥ (M' *ᵥ u)) + (p : ℤ) * (r₀ ⬝ᵥ (M' *ᵥ r₀))) := by
      rw [hPi0_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, add_dotProduct]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsym : u ⬝ᵥ (M' *ᵥ r₀) = r₀ ⬝ᵥ (M' *ᵥ u) := by
        rw [← dotProduct_mulVec_of_isSymm hM'_symm u r₀, dotProduct_comm]
      rw [hsym]; ring
    have hp2_rem : (p : ℤ) ^ 2 ∣
        (p : ℤ) * (2 * v i₀ * (r₀ ⬝ᵥ (M' *ᵥ u)) + (p : ℤ) * (r₀ ⬝ᵥ (M' *ᵥ r₀))) := by
      have hp_rM'u : (p : ℤ) ∣ r₀ ⬝ᵥ (M' *ᵥ u) :=
        Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hp_M'u j) (r₀ j)
      have hp_inner : (p : ℤ) ∣ 2 * v i₀ * (r₀ ⬝ᵥ (M' *ᵥ u)) + (p : ℤ) * (r₀ ⬝ᵥ (M' *ᵥ r₀)) :=
        dvd_add (dvd_mul_of_dvd_right hp_rM'u _) (dvd_mul_right (p : ℤ) _)
      exact sq (p : ℤ) ▸ mul_dvd_mul_left (p : ℤ) hp_inner
    rw [hquad_entry, hexpand] at hp2_entry
    have hp2_vu : (p : ℤ) ^ 2 ∣ (v i₀) ^ 2 * (u ⬝ᵥ (M' *ᵥ u)) :=
      (dvd_add_left hp2_rem).mp hp2_entry
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp2_uM'u : (p : ℤ) ^ 2 ∣ u ⬝ᵥ (M' *ᵥ u) :=
      (((hp_int.coprime_iff_not_dvd.mpr hp_not_v).pow_right).pow_left).dvd_of_dvd_mul_left hp2_vu
    exact hp2_not_det (sq_prime_dvd_det_of_symm_quad_ker hM'_symm hp hp_not_u hp_M'u hp2_uM'u)
  · have hsqf_mod : Squarefree (M.charpoly.map φp) :=
      (not_dvd_polyDiscriminant_iff_squarefree_mod hp M.charpoly_monic).mp
        (matrixDiscriminant_def M ▸ hp_disc)
    let φbar : Polynomial (ZMod p) := M.charpoly.map φp
    have hφbar_mon : φbar.Monic := M.charpoly_monic.map φp
    have hφbar_sep : φbar.Separable := PerfectField.separable_iff_squarefree.mpr hsqf_mod
    let K := Polynomial.SplittingField φbar
    let ιK : ZMod p →+* K := algebraMap (ZMod p) K
    let φK : Polynomial K := φbar.map ιK
    have hφK_mon : φK.Monic := hφbar_mon.map ιK
    have hφK_sep : φK.Separable := hφbar_sep.map
    have hφK_sp : φK.Splits := Polynomial.SplittingField.splits φbar
    let R : Finset K := (by classical exact φK.roots.toFinset)
    have hφK_prod : φK = ∏ s ∈ R, (X - C s) := by
      classical exact eq_prod_toFinset_roots_of_splits_separable hφK_mon hφK_sep hφK_sp
    let MK : Matrix (Fin n) (Fin n) K := (M.map φp).map ιK
    let NK : Matrix (Fin n) (Fin n) K := (N.map φp).map ιK
    let QK : Matrix (Fin n) (Fin n) K := Pbarᵀ.map ιK
    have hMK_symm : MK.IsSymm := (hM.map φp).map ιK
    have hMK_comm : MK * QK = QK * NK := by
      dsimp [MK, NK, QK, Pbar]
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.transpose_map, ← Matrix.map_mul,
        ← Matrix.map_mul, hMPt]
    have hQK_iso : QKᵀ * QK = 0 := by
      dsimp [QK]; rw [← Matrix.transpose_map, ← Matrix.map_mul, hPbar_iso]
      exact Matrix.map_zero ιK (map_zero ιK)
    have hMK_char : MK.charpoly = φK := by
      dsimp [MK, φK, φbar]; rw [Matrix.charpoly_map, Matrix.charpoly_map]
    have hann : aeval MK (X ^ 0 * ∏ s ∈ R, (X - C s)) = 0 := by
      rw [pow_zero, one_mul, ← hφK_prod, ← hMK_char]; exact Matrix.aeval_self_charpoly MK
    have hmult (s : K) (_ : s ∈ R) : MK.charpoly.rootMultiplicity s ≤ 1 := by
      classical
      rw [hMK_char, ← Polynomial.count_roots]
      exact (Multiset.nodup_iff_count_le_one.mp (Polynomial.nodup_roots hφK_sep)) s
    have hQK_zero : MK ^ 0 * QK = 0 :=
      pow_mul_eq_zero_of_isotropic_comm hMK_symm hMK_comm hQK_iso hann
        (fun h10 ↦ absurd h10 (by omega)) hmult
    rw [pow_zero, Matrix.one_mul] at hQK_zero
    have h0 := congr_fun (congr_fun hQK_zero j₀) i₀
    exact hPbar_ij (ιK.injective (by simpa [QK] using h0))

/-- If a symmetric integer matrix `M` has odd and square-free discriminant `matrixDiscriminant M`,
then a symmetric integer matrix `N` is cospectral to `M` through a rational matrix if and only if
`N = S * M * Sᵀ` for some signed permutation matrix `S`. -/
theorem areCospectralThroughRational_iff_exists_signedPerm {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℤ} (hM : M.IsSymm) (hN : N.IsSymm)
    (hodd : Odd (matrixDiscriminant M)) (hsqf : Squarefree (matrixDiscriminant M)) :
    AreCospectralThroughRational M N ↔
      ∃ S : Matrix (Fin n) (Fin n) ℤ, IsSignedPermMatrix S ∧ N = S * M * Sᵀ := by
  refine ⟨fun ⟨Q, hQQt, hN_conj⟩ ↦ ?_, fun ⟨S, hS, hN_eq⟩ ↦
    AreCospectralThroughRational.of_signedPerm hS hN_eq⟩
  let ιℚ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQt
  have hQM : Q * M.map ιℚ = N.map ιℚ * Q := by
    change Q * M.map (Int.castRingHom ℚ) = N.map (Int.castRingHom ℚ) * Q
    rw [hN_conj, Matrix.mul_assoc, Matrix.mul_assoc Q, hQtQ, Matrix.mul_one]
  let d : ℕ := (Finset.univ : Finset (Fin n × Fin n)).lcm (fun ij ↦ (Q ij.1 ij.2).den)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun ij _ ↦ (Q ij.1 ij.2).den_nz)
  have hdvd_d (i j : Fin n) : (Q i j).den ∣ d := Finset.dvd_lcm (Finset.mem_univ (i, j))
  let P : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ ((d / (Q i j).den : ℕ) : ℤ) * (Q i j).num
  have hP_cast : P.map ιℚ = (d : ℚ) • Q := by
    ext i j
    simp only [P, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ιℚ,
      eq_intCast, Int.cast_mul, Int.cast_natCast]
    calc ((d / (Q i j).den : ℕ) : ℚ) * ((Q i j).num : ℚ)
        = ((d / (Q i j).den : ℕ) : ℚ) * ((Q i j).den : ℚ) * Q i j := by
            rw [mul_assoc, Rat.den_mul_eq_num]
      _ = (d : ℚ) * Q i j := by rw [← Nat.cast_mul, Nat.div_mul_cancel (hdvd_d i j)]
  have hMat_inj {X Y : Matrix (Fin n) (Fin n) ℤ} (hXY : X.map ιℚ = Y.map ιℚ) : X = Y := by
    ext i j; simpa [ιℚ] using congr_fun (congr_fun hXY i) j
  have hPPt : P * Pᵀ = ((d : ℤ) ^ 2) • 1 := hMat_inj (by
    rw [Matrix.map_mul, Matrix.transpose_map, hP_cast, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQQt]
    ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, ιℚ]
    split_ifs <;> simp [sq])
  have hPM : P * M = N * P := hMat_inj (by
    rw [Matrix.map_mul, Matrix.map_mul, hP_cast, Matrix.smul_mul, Matrix.mul_smul, hQM])
  have hMPt : M * Pᵀ = Pᵀ * N := by
    have ht := congr_arg Matrix.transpose hPM
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hM.eq, hN.eq] at ht
  have hPMPt : P * M * Pᵀ = ((d : ℤ) ^ 2) • N := hMat_inj (by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hP_cast, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    change ((d : ℚ) * (d : ℚ)) • (Q * M.map (Int.castRingHom ℚ) * Qᵀ) = _
    rw [← hN_conj]; ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ιℚ, eq_intCast, Int.cast_mul,
      Int.cast_natCast, sq])
  have hd_eq_one : d = 1 := by
    by_contra hd1
    let p : ℕ := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hP_not_dvd : ∃ i₀ j₀ : Fin n, ¬ ((p : ℤ) ∣ P i₀ j₀) := by
      by_contra hall; push Not at hall
      let d' : ℕ := d / p
      have hd'_mul : p * d' = d := Nat.mul_div_cancel' hpd
      have hd'_lt : d' < d := Nat.div_lt_self hd_pos hp.one_lt
      have hall_den : ∀ ij ∈ (Finset.univ : Finset (Fin n × Fin n)), (Q ij.1 ij.2).den ∣ d' := by
        rintro ⟨i, j⟩ _; rcases hall i j with ⟨b, hb⟩
        have hcast : (d : ℚ) * Q i j = (p : ℚ) * (b : ℚ) := by
          simpa [ιℚ, hb] using (congr_fun (congr_fun hP_cast i) j).symm
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hd'Q : (d' : ℚ) * Q i j = (b : ℚ) := mul_left_cancel₀ hp_ne (by
          calc (p : ℚ) * ((d' : ℚ) * Q i j) = ((p * d' : ℕ) : ℚ) * Q i j := by push_cast; ring
            _ = (p : ℚ) * (b : ℚ) := by rw [hd'_mul, hcast])
        have hnum_eq : (d' : ℤ) * (Q i j).num = b * ((Q i j).den : ℤ) := by
          have h1 := congr_arg (· * ((Q i j).den : ℚ)) hd'Q
          rw [mul_assoc, Rat.mul_den_eq_num] at h1; exact_mod_cast h1
        have hdvd_prod : (Q i j).den ∣ d' * (Q i j).num.natAbs := by
          have hnat := congr_arg Int.natAbs hnum_eq
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat; exact ⟨b.natAbs, by linarith⟩
        exact (Q i j).reduced.symm.dvd_of_dvd_mul_right hdvd_prod
      have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos hpd) hp.pos
      exact not_le_of_gt hd'_lt (Nat.le_of_dvd hd'_pos (Finset.lcm_dvd hall_den))
    rcases hP_not_dvd with ⟨i₀, j₀, hij₀⟩
    exact no_prime_dvd_denom_of_odd_squarefree_disc hM hodd hsqf hPPt hMPt hPMPt hp hpd hij₀
  have hPPt_one : P * Pᵀ = 1 := by simpa [hd_eq_one] using hPPt
  refine ⟨P, (isSignedPermMatrix_iff_mul_transpose_self P).mpr hPPt_one, ?_⟩
  calc N = N * (P * Pᵀ) := by rw [hPPt_one, Matrix.mul_one]
    _ = (N * P) * Pᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = P * M * Pᵀ := by rw [← hPM]

/-! ## 3. Intended-Domain `{0, 1}` Symmetric Graph Witnesses -/

/-- Explicit `2 × 2` connected symmetric `{0, 1}` adjacency matrix (an edge with one loop) whose
matrix discriminant is `-5` (odd and square-free). -/
def discWitnessM₂ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i ≠ j then 1 else 0

/-- Explicit `3 × 3` symmetric `{0, 1}` adjacency matrix whose matrix discriminant is `-5`
(odd and square-free). -/
def discWitnessM₃ : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

lemma discWitnessM₂_isSymm : discWitnessM₂.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma discWitnessM₃_isSymm : discWitnessM₃.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma discWitnessM₂_mem_binarySymMatrix : discWitnessM₂ ∈ BinarySymMatrix 2 := by
  rw [mem_binarySymMatrix_iff]
  refine ⟨discWitnessM₂_isSymm, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> decide

lemma discWitnessM₃_mem_binarySymMatrix : discWitnessM₃ ∈ BinarySymMatrix 3 := by
  rw [mem_binarySymMatrix_iff]
  refine ⟨discWitnessM₃_isSymm, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> decide

lemma matrixDiscriminant_discWitnessM₂ : matrixDiscriminant discWitnessM₂ = -5 := by
  rw [matrixDiscriminant_eq_det_aeval_charpoly_derivative]
  have hchar : discWitnessM₂.charpoly = X ^ 2 - X - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, discWitnessM₂, Matrix.of_apply]
    norm_num; ring
  have hderiv : discWitnessM₂.charpoly.derivative = 2 * X - 1 := by
    rw [hchar, derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_one,
      Nat.cast_ofNat, C_ofNat]
    ring
  rw [hderiv, map_sub, map_mul, map_ofNat, aeval_X, map_one, Matrix.det_fin_two]
  decide

lemma matrixDiscriminant_discWitnessM₃ : matrixDiscriminant discWitnessM₃ = -5 := by
  rw [matrixDiscriminant_eq_det_aeval_charpoly_derivative]
  have hchar : discWitnessM₃.charpoly = X ^ 3 - X ^ 2 - X := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, discWitnessM₃, Matrix.of_apply]
    norm_num; ring
  have hderiv : discWitnessM₃.charpoly.derivative = 3 * X ^ 2 - 2 * X - 1 := by
    rw [hchar, derivative_sub, derivative_sub, derivative_X_pow, derivative_X_pow, derivative_X,
      Nat.cast_ofNat, Nat.cast_ofNat, C_ofNat, C_ofNat]
    ring
  rw [hderiv, map_sub, map_sub, map_mul, map_mul, map_ofNat, map_ofNat, map_pow, aeval_X,
    map_one, Matrix.det_fin_three]
  decide

private lemma odd_and_squarefree_neg_five : Odd (-5 : ℤ) ∧ Squarefree (-5 : ℤ) := by
  refine ⟨⟨-3, by ring⟩, (int_squarefree_iff_forall_prime_not_sq_dvd (-5)).mpr fun p hp hdvd ↦ ?_⟩
  have hnat : p ^ 2 ∣ 5 := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_pow] using h
  have hle : p ^ 2 ≤ 5 := Nat.le_of_dvd (by decide) hnat
  have hp2 : 2 ≤ p := hp.two_le
  have hge : 4 ≤ p ^ 2 := by nlinarith
  have hp_eq2 : p = 2 := by nlinarith
  subst hp_eq2; norm_num at hnat

lemma odd_matrixDiscriminant_discWitnessM₂ : Odd (matrixDiscriminant discWitnessM₂) :=
  matrixDiscriminant_discWitnessM₂ ▸ odd_and_squarefree_neg_five.1

lemma squarefree_matrixDiscriminant_discWitnessM₂ :
    Squarefree (matrixDiscriminant discWitnessM₂) :=
  matrixDiscriminant_discWitnessM₂ ▸ odd_and_squarefree_neg_five.2

lemma odd_matrixDiscriminant_discWitnessM₃ : Odd (matrixDiscriminant discWitnessM₃) :=
  matrixDiscriminant_discWitnessM₃ ▸ odd_and_squarefree_neg_five.1

lemma squarefree_matrixDiscriminant_discWitnessM₃ :
    Squarefree (matrixDiscriminant discWitnessM₃) :=
  matrixDiscriminant_discWitnessM₃ ▸ odd_and_squarefree_neg_five.2

/-- Non-vacuous instantiation of `areCospectralThroughRational_iff_exists_signedPerm` on the
connected `{0, 1}` symmetric matrix `discWitnessM₂ ∈ BinarySymMatrix 2`. -/
theorem areCospectralThroughRational_discWitnessM₂_iff {N : Matrix (Fin 2) (Fin 2) ℤ}
    (hN : N.IsSymm) :
    AreCospectralThroughRational discWitnessM₂ N ↔
      ∃ S : Matrix (Fin 2) (Fin 2) ℤ, IsSignedPermMatrix S ∧ N = S * discWitnessM₂ * Sᵀ :=
  areCospectralThroughRational_iff_exists_signedPerm discWitnessM₂_isSymm hN
    odd_matrixDiscriminant_discWitnessM₂ squarefree_matrixDiscriminant_discWitnessM₂

/-- Non-vacuous instantiation of `areCospectralThroughRational_iff_exists_signedPerm` on the
`{0, 1}` symmetric matrix `discWitnessM₃ ∈ BinarySymMatrix 3`. -/
theorem areCospectralThroughRational_discWitnessM₃_iff {N : Matrix (Fin 3) (Fin 3) ℤ}
    (hN : N.IsSymm) :
    AreCospectralThroughRational discWitnessM₃ N ↔
      ∃ S : Matrix (Fin 3) (Fin 3) ℤ, IsSignedPermMatrix S ∧ N = S * discWitnessM₃ * Sᵀ :=
  areCospectralThroughRational_iff_exists_signedPerm discWitnessM₃_isSymm hN
    odd_matrixDiscriminant_discWitnessM₃ squarefree_matrixDiscriminant_discWitnessM₃

/-! ## 4. Asymptotic Satisfaction-Frequency Conjecture for the Discriminant -/

/-- Uniform probability over `M ∈ BinarySymMatrix n` that `p` does not divide
`matrixDiscriminant M`. -/
noncomputable def binarySymDiscNotDvdProb (n p : ℕ) : ℝ :=
  (((BinarySymMatrix n).filter
    (fun M ↦ ¬ ((p : ℤ) ∣ matrixDiscriminant M))).card : ℝ) /
      ((BinarySymMatrix n).card : ℝ)

lemma binarySymDiscNotDvdProb_def (n p : ℕ) :
    binarySymDiscNotDvdProb n p =
      (((BinarySymMatrix n).filter
        (fun M ↦ ¬ ((p : ℤ) ∣ matrixDiscriminant M))).card : ℝ) /
          ((BinarySymMatrix n).card : ℝ) := by rfl

/-- Uniform probability over `M ∈ BinarySymMatrix n` that `p ^ 2` does not divide
`matrixDiscriminant M`. -/
noncomputable def binarySymDiscNotSqDvdProb (n p : ℕ) : ℝ :=
  (((BinarySymMatrix n).filter
    (fun M ↦ ¬ ((p : ℤ) ^ 2 ∣ matrixDiscriminant M))).card : ℝ) /
      ((BinarySymMatrix n).card : ℝ)

lemma binarySymDiscNotSqDvdProb_def (n p : ℕ) :
    binarySymDiscNotSqDvdProb n p =
      (((BinarySymMatrix n).filter
        (fun M ↦ ¬ ((p : ℤ) ^ 2 ∣ matrixDiscriminant M))).card : ℝ) /
          ((BinarySymMatrix n).card : ℝ) := by rfl

/-- Uniform probability over `M ∈ BinarySymMatrix n` that `matrixDiscriminant M` is both odd and
square-free. -/
noncomputable def binarySymDiscOddSquarefreeProb (n : ℕ) : ℝ := by
  classical
  exact (((BinarySymMatrix n).filter
    (fun M ↦ Odd (matrixDiscriminant M) ∧ Squarefree (matrixDiscriminant M))).card : ℝ) /
      ((BinarySymMatrix n).card : ℝ)

lemma binarySymDiscOddSquarefreeProb_def (n : ℕ)
    [DecidablePred fun M : Matrix (Fin n) (Fin n) ℤ ↦
      Odd (matrixDiscriminant M) ∧ Squarefree (matrixDiscriminant M)] :
    binarySymDiscOddSquarefreeProb n =
      (((BinarySymMatrix n).filter
        (fun M ↦ Odd (matrixDiscriminant M) ∧ Squarefree (matrixDiscriminant M))).card : ℝ) /
          ((BinarySymMatrix n).card : ℝ) := by
  unfold binarySymDiscOddSquarefreeProb
  congr 3; ext M; simp only [Finset.mem_filter]

/-- Local prime density factor `(1 - 1 / p) ∏_{k ≥ 1} (1 - 1 / p^{2 k})` for the limiting
probability that `p ∤ matrixDiscriminant M`. -/
noncomputable def discPrimeFactor1 (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1)))

lemma discPrimeFactor1_def (p : ℕ) :
    discPrimeFactor1 p =
      (1 - 1 / (p : ℝ)) * ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1))) := by rfl

/-- Local prime density factor `(1 - p⁻² (3 p - 1) / (p + 1)) ∏_{k ≥ 1} (1 - 1 / p^{2 k})` for the
limiting probability that `p ^ 2 ∤ matrixDiscriminant M` at odd primes `p`. -/
noncomputable def discPrimeFactor2 (p : ℕ) : ℝ :=
  (1 - (1 / (p : ℝ) ^ 2) * ((3 * (p : ℝ) - 1) / ((p : ℝ) + 1))) *
    ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1)))

lemma discPrimeFactor2_def (p : ℕ) :
    discPrimeFactor2 p =
      (1 - (1 / (p : ℝ) ^ 2) * ((3 * (p : ℝ) - 1) / ((p : ℝ) + 1))) *
        ∏' k : ℕ, (1 - 1 / (p : ℝ) ^ (2 * (k + 1))) := by rfl

/-- At `p = 2`, `(6 / 7) * discPrimeFactor2 2 = discPrimeFactor1 2`, accounting for the prefactor
`6 / 7` when rewriting `(discPrimeFactor1 2) * ∏_{p odd prime} discPrimeFactor2 p` as a product over
all primes. -/
theorem six_sevenths_mul_discPrimeFactor2_two :
    (6 / 7 : ℝ) * discPrimeFactor2 2 = discPrimeFactor1 2 := by
  rw [discPrimeFactor2_def, discPrimeFactor1_def, ← mul_assoc]
  congr 1; norm_num

private lemma prod_range_one_sub_bounds_disc {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1) (N : ℕ) :
    (0 ≤ ∏ k ∈ Finset.range N, (1 - a k) ∧ ∏ k ∈ Finset.range N, (1 - a k) ≤ 1) ∧
      1 - ∏ k ∈ Finset.range N, (1 - a k) ≤ ∑ k ∈ Finset.range N, a k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases ih with ⟨⟨hP0, hP1⟩, hdiff⟩
    have haN0 := ha0 N; have haN1 := ha1 N
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- Uniform bounds `1 / 4 ≤ discPrimeFactor2 p ≤ 1` and `1 - discPrimeFactor2 p ≤ 5 / p^2`
for every integer `p ≥ 2`. -/
theorem discPrimeFactor2_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 / 4 ≤ discPrimeFactor2 p ∧ discPrimeFactor2 p ≤ 1 ∧
      1 - discPrimeFactor2 p ≤ 5 * (1 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  let A : ℝ := 1 - (1 / (p : ℝ) ^ 2) * ((3 * (p : ℝ) - 1) / ((p : ℝ) + 1))
  have hfrac_nonneg : 0 ≤ (3 * (p : ℝ) - 1) / ((p : ℝ) + 1) :=
    div_nonneg (by linarith) (by positivity)
  have hfrac_le3 : (3 * (p : ℝ) - 1) / ((p : ℝ) + 1) ≤ 3 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hA_le1 : A ≤ 1 := by
    dsimp [A]
    have hnonneg : 0 ≤ (1 / (p : ℝ) ^ 2) * ((3 * (p : ℝ) - 1) / ((p : ℝ) + 1)) :=
      mul_nonneg (by positivity) hfrac_nonneg
    linarith
  have h1A_le : 1 - A ≤ 3 * (1 / (p : ℝ) ^ 2) := by
    dsimp only [A]
    have hmul := mul_le_mul_of_nonneg_left hfrac_le3 (by positivity : 0 ≤ 1 / (p : ℝ) ^ 2)
    linarith
  have hA_ge : 1 / 2 ≤ A := by
    have hsub : (1 / (p : ℝ) ^ 2) * ((3 * (p : ℝ) - 1) / ((p : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_mul_div_comm, one_mul]
      refine (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    dsimp [A]; linarith
  let a : ℕ → ℝ := fun k ↦ 1 / (p : ℝ) ^ (2 * (k + 1))
  have ha0 (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have ha1 (k : ℕ) : a k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hp1) (by positivity)
  have hhalf (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
    have heq (m : ℕ) : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
    linarith [heq N]
  have hsum_le (N : ℕ) : ∑ k ∈ Finset.range N, a k ≤ 2 * (1 / (p : ℝ) ^ 2) := by
    have hterm : ∀ k ∈ Finset.range N, a k ≤ (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := fun k _ ↦ by
      have hak : a k = (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ) ^ 2) ^ k := by
        dsimp [a]; rw [one_div_pow, mul_add, mul_one, pow_add, pow_mul]; field_simp
      rw [hak]
      have hr_half : 1 / (p : ℝ) ^ 2 ≤ (1 / 2 : ℝ) :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr_half k) (by positivity)
    calc ∑ k ∈ Finset.range N, a k
        ≤ ∑ k ∈ Finset.range N, (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = (1 / (p : ℝ) ^ 2) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (p : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left (hhalf N) (by positivity)
      _ = 2 * (1 / (p : ℝ) ^ 2) := by ring
  let B : ℝ := ∏' k : ℕ, (1 - a k)
  have hmult : Multipliable (fun k : ℕ ↦ 1 - a k) := multipliable_walkSymInnerProd hp
  have hB_le1 : B ≤ 1 :=
    hmult.tprod_le_of_prod_range_le fun N ↦ (prod_range_one_sub_bounds_disc ha0 ha1 N).1.2
  have hB_ge_sub : 1 - 2 * (1 / (p : ℝ) ^ 2) ≤ B :=
    ge_of_tendsto' hmult.hasProd.tendsto_prod_nat fun N ↦ by
      linarith [(prod_range_one_sub_bounds_disc ha0 ha1 N).2, hsum_le N]
  have h2q2_half : 2 * (1 / (p : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [mul_one_div]; exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  change 1 / 4 ≤ A * B ∧ A * B ≤ 1 ∧ 1 - A * B ≤ 5 * (1 / (p : ℝ) ^ 2)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma summable_norm_one_sub_discPrimeFactor2 :
    Summable (fun p : Nat.Primes ↦ ‖1 - discPrimeFactor2 p.1‖) := by
  have hsum_primes : Summable (fun p : Nat.Primes ↦ 5 * (1 / (p.1 : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.Primes.coe_nat_injective).mul_left 5
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hsum_primes
  obtain ⟨_, hle1, hdiff⟩ := discPrimeFactor2_bounds p.2.two_le
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hle1)]

/-- The infinite product `∏_{p prime} discPrimeFactor2 p` over `Nat.Primes` is unconditionally
`Multipliable`. -/
theorem multipliable_discPrimeFactor2 :
    Multipliable (fun p : Nat.Primes ↦ discPrimeFactor2 p.1) := by
  simpa [sub_sub_cancel] using
    multipliable_one_sub_of_summable summable_norm_one_sub_discPrimeFactor2

/-- The infinite product `∏_{p prime} discPrimeFactor2 p` is strictly nonzero. -/
theorem tprod_discPrimeFactor2_ne_zero :
    (∏' p : Nat.Primes, discPrimeFactor2 p.1) ≠ 0 := by
  let f : Nat.Primes → ℝ := fun p ↦ -(1 - discPrimeFactor2 p.1)
  have hf_sum : Summable (fun p : Nat.Primes ↦ ‖f p‖) :=
    summable_norm_one_sub_discPrimeFactor2.congr fun p ↦
      (norm_neg (1 - discPrimeFactor2 p.1)).symm
  have hf_ne (p : Nat.Primes) : 1 + f p ≠ 0 := by
    obtain ⟨hge, _, _⟩ := discPrimeFactor2_bounds p.2.two_le
    change 1 + -(1 - discPrimeFactor2 p.1) ≠ 0; linarith
  have h1f : (fun p : Nat.Primes ↦ 1 + f p) = fun p : Nat.Primes ↦ discPrimeFactor2 p.1 := by
    ext p; change 1 + -(1 - discPrimeFactor2 p.1) = _; ring
  simpa [h1f] using tprod_one_add_ne_zero_of_summable hf_ne hf_sum

/-- Asymptotic satisfaction-frequency conjecture for the matrix discriminant of uniformly random
symmetric `{0, 1}` matrices: for every prime `p`, `binarySymDiscNotDvdProb n p → discPrimeFactor1 p`
as `n → ∞`; for every odd prime `p`, `binarySymDiscNotSqDvdProb n p → discPrimeFactor2 p` as
`n → ∞`; and `binarySymDiscOddSquarefreeProb n → (6 / 7) * ∏_{p prime} discPrimeFactor2 p` as
`n → ∞`. -/
def DiscriminantSquareFreeConjecture : Prop :=
  (∀ p : ℕ, p.Prime →
    Filter.Tendsto (fun n ↦ binarySymDiscNotDvdProb n p)
      Filter.atTop (nhds (discPrimeFactor1 p))) ∧
  (∀ p : ℕ, p.Prime → Odd p →
    Filter.Tendsto (fun n ↦ binarySymDiscNotSqDvdProb n p)
      Filter.atTop (nhds (discPrimeFactor2 p))) ∧
  Filter.Tendsto binarySymDiscOddSquarefreeProb
    Filter.atTop (nhds ((6 / 7 : ℝ) * ∏' p : Nat.Primes, discPrimeFactor2 p.1))

lemma discriminantSquareFreeConjecture_def :
    DiscriminantSquareFreeConjecture ↔
      (∀ p : ℕ, p.Prime →
        Filter.Tendsto (fun n ↦ binarySymDiscNotDvdProb n p)
          Filter.atTop (nhds (discPrimeFactor1 p))) ∧
      (∀ p : ℕ, p.Prime → Odd p →
        Filter.Tendsto (fun n ↦ binarySymDiscNotSqDvdProb n p)
          Filter.atTop (nhds (discPrimeFactor2 p))) ∧
      Filter.Tendsto binarySymDiscOddSquarefreeProb
        Filter.atTop (nhds ((6 / 7 : ℝ) * ∏' p : Nat.Primes, discPrimeFactor2 p.1)) := by
  rfl

@[simp]
lemma discriminantSquareFreeConjecture_iff :
    DiscriminantSquareFreeConjecture ↔
      (∀ p : ℕ, p.Prime →
        Filter.Tendsto (fun n ↦ binarySymDiscNotDvdProb n p)
          Filter.atTop (nhds (discPrimeFactor1 p))) ∧
      (∀ p : ℕ, p.Prime → Odd p →
        Filter.Tendsto (fun n ↦ binarySymDiscNotSqDvdProb n p)
          Filter.atTop (nhds (discPrimeFactor2 p))) ∧
      Filter.Tendsto binarySymDiscOddSquarefreeProb
        Filter.atTop (nhds ((6 / 7 : ℝ) * ∏' p : Nat.Primes, discPrimeFactor2 p.1)) := by
  rfl

end Papers.arxiv_2603_26932
