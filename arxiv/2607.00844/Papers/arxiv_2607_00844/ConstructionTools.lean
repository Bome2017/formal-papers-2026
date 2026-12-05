module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2607_00844.MatrixTools

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Non-PE Witness Construction Lemmas (`arXiv:2607.00844v1`)

This module formalizes the two trajectory-construction lemmas from Appendix Sections A and C
(`appendix.tex:40-52`, `appendix.tex:173-185`), together with spectral-shift perturbation
lemmas used to avoid polynomial roots on open matrix sets:

- **Spectral evaluation and open-ball controllable perturbations**:
  `isUnit_aeval_of_forall_charpoly_root`, `exists_shift_avoiding`, and
  `exists_controllable_shift_avoiding`.
- **Single-input non-PE witness (`lem:contruction_m=1`)**: `lem_construction_m1`.
- **Multi-input non-PE controllable witness (repaired `lem:contruction`)**: `lem_construction`
  (establishing `(A, B)` controllability and `rank dataMatrix u x < n + m` under the paper's
  outer-product construction; see `Errata.lean` / `README.md#formalization-notes` for the disproof
  of the literal
  `rank H_1(x) < n` claim in `appendix.tex:182`).

## Main declarations

- `Papers.«arxiv-2607.00844».isUnit_aeval_of_forall_charpoly_root`
- `Papers.«arxiv-2607.00844».not_isPE_exists_vecMul_hankelH_zero`
- `Papers.«arxiv-2607.00844».exists_shift_avoiding`
- `Papers.«arxiv-2607.00844».exists_controllable_shift_avoiding`
- `Papers.«arxiv-2607.00844».lem_construction_m1`
- `Papers.«arxiv-2607.00844».lem_construction`

## Source correspondence

- `appendix.tex` (`\label{lem:contruction_m=1}`, `\label{eq:eta_ker_m=1}`):
  `lem_construction_m1` (`appendix.tex:40-52`).
- `appendix.tex` (`\label{lem:contruction}`, `\label{eq:eta_ker}`):
  repaired `lem_construction` matching the `Proof of Theorem~\ref{th:PE_nec_ball}` usage at
  `appendix.tex:185` (`appendix.tex:173-185`).

## Formalization Notes

- Repaired `lem:contruction` (`appendix.tex:182`): replaced `rank H_1(x_{[0,T-1]}) < n` (false in
  general for `m ≥ 2`) with `rank dataMatrix u x < n + m` (disproved in `Errata.lean`).
- Corrected the `m = 1` index typo `\eta_1,\ldots,\eta_n` at `appendix.tex:42` to
  `Fin (n + 1)` matching `eq:eta_ker_m=1` at `appendix.tex:46`.
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2607_00844

section SpectralAndShiftHelpers

private lemma charpoly_map_isRoot_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {z : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
  rw [Polynomial.IsRoot, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  ext i
  have hi := congr_fun heig i
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
    Pi.zero_apply, sub_eq_zero]
  exact hi.symm

private lemma charpoly_map_isRoot_transpose_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (z : ℂ) :
    (Aᵀ.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔ (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
  simp only [Polynomial.IsRoot, Matrix.charpoly_transpose]

/-- If `p : ℝ[X]` vanishes at no complex eigenvalue of `A : Matrix n n ℝ`, then `p(A)` is a unit
in `Matrix n n ℝ`. -/
theorem isUnit_aeval_of_forall_charpoly_root {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (p : Polynomial ℝ)
    (hspec : ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    IsUnit (Polynomial.aeval A p) := by
  let q : Polynomial ℝ := A.charpoly
  let g : Polynomial ℝ := EuclideanDomain.gcd p q
  have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hq0 : q = 0 := zero_dvd_iff.mp (hg0 ▸ hg_dvd_q)
    exact A.charpoly_monic.ne_zero hq0
  have hg_deg : g.natDegree = 0 := by
    by_contra hne
    have hpos : 0 < g.natDegree := Nat.pos_of_ne_zero hne
    have hgC_deg : 0 < (g.map (algebraMap ℝ ℂ)).natDegree := by
      rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))]
    have hgC_deg' : 0 < (g.map (algebraMap ℝ ℂ)).degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp hgC_deg
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (g.map (algebraMap ℝ ℂ)) hgC_deg'.ne'
    have hzp : (p.map (algebraMap ℝ ℂ)).IsRoot z := by
      obtain ⟨c, hc⟩ := Polynomial.map_dvd (algebraMap ℝ ℂ) hg_dvd_p
      rw [Polynomial.IsRoot, hc, Polynomial.eval_mul,
        show (g.map (algebraMap ℝ ℂ)).eval z = 0 from hz, zero_mul]
    have hzq : (q.map (algebraMap ℝ ℂ)).IsRoot z := by
      obtain ⟨c, hc⟩ := Polynomial.map_dvd (algebraMap ℝ ℂ) hg_dvd_q
      rw [Polynomial.IsRoot, hc, Polynomial.eval_mul,
        show (g.map (algebraMap ℝ ℂ)).eval z = 0 from hz, zero_mul]
    exact hspec z hzq hzp
  have hg_eq : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
  have hc0 : g.coeff 0 ≠ 0 := by
    intro hc0
    apply hg_ne
    rw [hg_eq, hc0, map_zero]
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
  let r : Polynomial ℝ := Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA p q
  have hpoly : p * r = 1 - q * (Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB p q) := by
    calc p * r = Polynomial.C (g.coeff 0)⁻¹ * (p * EuclideanDomain.gcdA p q) := by
          dsimp [r]; ring
      _ = Polynomial.C (g.coeff 0)⁻¹ * (g - q * EuclideanDomain.gcdB p q) := by
          rw [eq_sub_of_add_eq hbez.symm]
      _ = Polynomial.C (g.coeff 0)⁻¹ * g -
            q * (Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB p q) := by ring
      _ = 1 - q * (Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB p q) := by
          congr 1
          conv_lhs => rhs; rw [hg_eq]
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1]
  have hmul : Polynomial.aeval A p * Polynomial.aeval A r = 1 := by
    rw [← map_mul, hpoly, map_sub, map_one, map_mul,
      show Polynomial.aeval A q = 0 from Matrix.aeval_self_charpoly A, zero_mul, sub_zero]
  have hmul' : Polynomial.aeval A r * Polynomial.aeval A p = 1 := by
    rw [← map_mul, mul_comm r p, map_mul, hmul]
  exact ⟨⟨Polynomial.aeval A p, Polynomial.aeval A r, hmul, hmul'⟩, rfl⟩

/-- If `u` is not persistently exciting of order `k`, then `hankelH u k` has a nonzero vector in
its left kernel (`appendix.tex:45, 178`). -/
theorem not_isPE_exists_vecMul_hankelH_zero {m : Type*} [Fintype m] [Nonempty m]
    {T k : ℕ} (hk : 0 < k) {u : Fin T → m → ℝ} (hnot : ¬IsPE u k) :
    ∃ η : Fin k → m → ℝ, η ≠ 0 ∧ (fun c : Fin k × m ↦ η c.1 c.2) ᵥ* hankelH u k = 0 := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty m›
  by_cases hle : k ≤ T + 1
  · rw [isPE_iff] at hnot
    have hlt : (hankelH u k).rank < Fintype.card (Fin k × m) := by
      have hrank_le : (hankelH u k).rank ≤ Fintype.card (Fin k × m) :=
        Matrix.rank_le_card_height (hankelH u k)
      have hne : (hankelH u k).rank ≠ Fintype.card m * k := fun h ↦ hnot ⟨hle, h⟩
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at hrank_le ⊢
      omega
    have hnot_inj : ¬Function.Injective (hankelH u k).vecMul := by
      rw [← Matrix.rank_eq_card_iff_vecMul_injective]
      exact hlt.ne
    have hker_ne : LinearMap.ker (hankelH u k)ᵀ.mulVecLin ≠ ⊥ := by
      rw [ne_eq, LinearMap.ker_eq_bot]
      intro hinj
      apply hnot_inj
      intro v₁ v₂ hv
      apply hinj
      change (hankelH u k)ᵀ *ᵥ v₁ = (hankelH u k)ᵀ *ᵥ v₂
      rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose]
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine ⟨fun i a ↦ v (i, a), ?_, ?_⟩
    · intro h0
      apply hv_ne
      ext ⟨i, a⟩
      exact congr_fun (congr_fun h0 i) a
    · rw [← Matrix.mulVec_transpose]
      exact hv_mem
  · have hT0 : T + 1 - k = 0 := by omega
    refine ⟨fun i a ↦ if (i : ℕ) = 0 ∧ a = a₀ then 1 else 0, ?_, ?_⟩
    · intro h0
      have h1 := congr_fun (congr_fun h0 ⟨0, hk⟩) a₀
      simp at h1
    · ext c
      exact absurd c.isLt (by omega)

/-- Any `A₀ : Matrix n n ℝ` admits an arbitrarily small diagonal shift `A₀ + s • 1` whose complex
eigenvalues avoid the roots of a given nonzero polynomial `p`. -/
theorem exists_shift_avoiding {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) {r : ℝ} (hr : 0 < r) {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ s : ℝ, Matrix.spectralNorm ((A₀ + s • (1 : Matrix n n ℝ)) - A₀) < r ∧
      ∀ z : ℂ, ((A₀ + s • (1 : Matrix n n ℝ)).charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  let S_eig : Finset ℂ := (A₀.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset
  let R_pol : Finset ℂ := (p.map (algebraMap ℝ ℂ)).roots.toFinset
  let S_bad : Finset ℝ := (R_pol ×ˢ S_eig).image fun q ↦ (q.1 - q.2).re
  have hinf : (Set.Ioo (-r) r \ (S_bad : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite (by linarith : -r < r)).sdiff S_bad.finite_toSet).nonempty
  obtain ⟨s, hs_Ioo, hs_not⟩ := hinf
  refine ⟨s, ?_, ?_⟩
  · have hsub : A₀ + s • (1 : Matrix n n ℝ) - A₀ = s • (1 : Matrix n n ℝ) := by abel
    rw [hsub, Matrix.spectralNorm_smul]
    have h1 : Matrix.spectralNorm (1 : Matrix n n ℝ) ≤ 1 := by
      rw [spectralNorm_le_iff_euclidNorm zero_le_one]
      intro v; simp
    have hs_abs : |s| < r := abs_lt.mpr hs_Ioo
    nlinarith [abs_nonneg s]
  · intro z hz hzp
    rw [Polynomial.IsRoot, ← Matrix.charpoly_map, Matrix.eval_charpoly] at hz
    obtain ⟨v, hv0, hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hAv : (A₀.map (algebraMap ℝ ℂ)) *ᵥ v = (z - (s : ℂ)) • v := by
      ext i
      have hi := congr_fun hzv i
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Pi.zero_apply, sub_eq_zero] at hi
      rw [show (A₀ + s • (1 : Matrix n n ℝ)).map (algebraMap ℝ ℂ) =
          A₀.map (algebraMap ℝ ℂ) + (s : ℂ) • (1 : Matrix n n ℂ) by
            ext a b; by_cases h : a = b <;> simp [h],
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hi
      rw [Pi.smul_apply, smul_eq_mul, sub_mul, hi]
      ring
    have hrootA₀ : (A₀.charpoly.map (algebraMap ℝ ℂ)).IsRoot (z - (s : ℂ)) :=
      charpoly_map_isRoot_of_eigenvector hv0 hAv
    have hA₀C_ne : A₀.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
      (A₀.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
    have hpC_ne : p.map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (f := algebraMap ℝ ℂ) hp
    have hz_mem : z ∈ R_pol := by
      simpa [R_pol] using (Polynomial.mem_roots hpC_ne).mpr hzp
    have hmu_mem : z - (s : ℂ) ∈ S_eig := by
      simpa [S_eig] using (Polynomial.mem_roots hA₀C_ne).mpr hrootA₀
    apply hs_not
    refine Finset.mem_image.mpr ⟨(z, z - (s : ℂ)), Finset.mem_product.mpr ⟨hz_mem, hmu_mem⟩, ?_⟩
    simp

/-- On nonempty `n`, any `A₀ : Matrix n n ℝ` admits an arbitrarily small perturbation
`A` with `spectralNorm (A - A₀) < r` together with a vector `ζ : n → ℝ` such that `(A, ζ)` is
controllable and no complex eigenvalue of `A` is a root of a given nonzero polynomial `p`. -/
theorem exists_controllable_shift_avoiding {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A₀ : Matrix n n ℝ) {r : ℝ} (hr : 0 < r) {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ A : Matrix n n ℝ, Matrix.spectralNorm (A - A₀) < r ∧ ∃ ζ : n → ℝ,
      Matrix.IsControllable A (Matrix.of fun i (_ : Fin 1) ↦ ζ i) ∧
      ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  classical
  let N := Fintype.card n
  let e : n ≃ Fin N := Fintype.equivFin n
  let N_shift : Matrix n n ℝ := Matrix.of fun i j ↦ if (e i : ℕ) = (e j : ℕ) + 1 then 1 else 0
  let ζ₀ : n → ℝ := fun i ↦ if (e i : ℕ) = 0 then 1 else 0
  let B₀ : Matrix n (Fin 1) ℝ := Matrix.of fun i _ ↦ ζ₀ i
  have hN_pow : ∀ (k : ℕ), k < N → ∀ i : n,
      (N_shift ^ k * B₀) i 0 = if (e i : ℕ) = k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
        intro hk i
        simp [B₀, ζ₀]
    | succ k ih =>
        intro hk i
        rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
        have hlt : k < N := by omega
        let j₀ : n := e.symm ⟨k, hlt⟩
        rw [Finset.sum_eq_single j₀]
        · have hj₀ : (e j₀ : ℕ) = k := by simp [j₀]
          rw [ih hlt j₀, hj₀]
          simp [N_shift, hj₀]
        · intro j _ hne
          have hne' : (e j : ℕ) ≠ k := by
            intro heq
            apply hne
            apply e.injective
            ext; simpa [j₀] using heq
          rw [ih hlt j]
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let eqIdx : n ≃ Fin N × Fin 1 :=
    { toFun := fun i ↦ (e i, 0)
      invFun := fun q ↦ e.symm q.1
      left_inv := fun i ↦ e.symm_apply_apply i
      right_inv := fun ⟨j, u⟩ ↦ Prod.ext (e.apply_symm_apply j) (Subsingleton.elim _ _) }
  have hsub_id :
      (Matrix.controllabilityMatrix N_shift B₀).submatrix id eqIdx = (1 : Matrix n n ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.controllabilityMatrix_apply, eqIdx,
      Equiv.coe_fn_mk, Matrix.one_apply]
    rw [hN_pow (e j : ℕ) (e j).isLt i]
    by_cases hij : i = j
    · subst hij; simp
    · have : (e i : ℕ) ≠ (e j : ℕ) := fun h ↦ hij (e.injective (Fin.ext h))
      simp [hij, this]
  let A_poly : Matrix n n (Polynomial ℝ) :=
    Matrix.of fun i j ↦
      (1 - Polynomial.X) * Polynomial.C (A₀ i j) + Polynomial.X * Polynomial.C (N_shift i j)
  let B_poly : Matrix n (Fin 1) (Polynomial ℝ) := B₀.map Polynomial.C
  let P : Polynomial ℝ :=
    ((Matrix.controllabilityMatrix A_poly B_poly).submatrix id eqIdx).det
  have hP_eval : ∀ t : ℝ, P.eval t =
      ((Matrix.controllabilityMatrix ((1 - t) • A₀ + t • N_shift) B₀).submatrix id eqIdx).det := by
    intro t
    have hevA : A_poly.map (Polynomial.evalRingHom t) = (1 - t) • A₀ + t • N_shift := by
      ext i j
      simp only [Matrix.map_apply, A_poly, Matrix.of_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hevB : B_poly.map (Polynomial.evalRingHom t) = B₀ := by
      ext i j
      simp [B_poly]
    change (Polynomial.evalRingHom t) P = _
    dsimp only [P]
    have hsub_map : ((Matrix.controllabilityMatrix A_poly B_poly).submatrix id eqIdx).map
          (Polynomial.evalRingHom t) =
        ((Matrix.controllabilityMatrix A_poly B_poly).map (Polynomial.evalRingHom t)).submatrix
          id eqIdx := rfl
    rw [RingHom.map_det (Polynomial.evalRingHom t), RingHom.mapMatrix_apply, hsub_map,
      ← Matrix.controllabilityMatrix_map, hevA, hevB]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := hP_eval 1
    rw [h0, Polynomial.eval_zero, sub_self, zero_smul, zero_add, one_smul, hsub_id,
      Matrix.det_one] at h1
    exact one_ne_zero h1.symm
  let δ : ℝ := min ((r / 2) / (Matrix.spectralNorm (N_shift - A₀) + 1)) 1
  have hδ : 0 < δ := by
    refine lt_min (div_pos (half_pos hr) ?_) one_pos
    linarith [Matrix.spectralNorm_nonneg (N_shift - A₀)]
  have hinf : (Set.Ioo 0 δ \ (P.roots.toFinset : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite hδ).sdiff P.roots.toFinset.finite_toSet).nonempty
  obtain ⟨t, ht_Ioo, ht_not⟩ := hinf
  have ht_pos : 0 < t := ht_Ioo.1
  have ht_lt_δ : t < δ := ht_Ioo.2
  have hP_t : P.eval t ≠ 0 := fun h0 ↦ ht_not (by simpa using (Polynomial.mem_roots hP_ne).mpr h0)
  let A₁ : Matrix n n ℝ := (1 - t) • A₀ + t • N_shift
  have hdet_ne : ((Matrix.controllabilityMatrix A₁ B₀).submatrix id eqIdx).det ≠ 0 := by
    rwa [← hP_eval t]
  have hctrl₁ : Matrix.IsControllable A₁ B₀ := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable, Matrix.controllabilityRank_eq_rank,
      Matrix.rank_eq_card_iff_vecMul_injective]
    have hunit : IsUnit ((Matrix.controllabilityMatrix A₁ B₀).submatrix id eqIdx) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)
    have hinj_sub :
        Function.Injective ((Matrix.controllabilityMatrix A₁ B₀).submatrix id eqIdx).vecMul :=
      Matrix.vecMul_injective_iff_isUnit.mpr hunit
    intro v₁ v₂ hv
    apply hinj_sub
    ext j
    have hj := congr_fun hv (eqIdx j)
    simpa [Matrix.vecMul, dotProduct] using hj
  have hA₁_dist : Matrix.spectralNorm (A₁ - A₀) < r / 2 := by
    have hdiff : A₁ - A₀ = t • (N_shift - A₀) := by
      ext i j; simp [A₁]; ring
    rw [hdiff, Matrix.spectralNorm_smul, abs_of_pos ht_pos]
    have ht_le : t < (r / 2) / (Matrix.spectralNorm (N_shift - A₀) + 1) :=
      lt_of_lt_of_le ht_lt_δ (min_le_left _ _)
    have hden_pos : 0 < Matrix.spectralNorm (N_shift - A₀) + 1 := by
      linarith [Matrix.spectralNorm_nonneg (N_shift - A₀)]
    calc t * Matrix.spectralNorm (N_shift - A₀)
        ≤ t * (Matrix.spectralNorm (N_shift - A₀) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      _ < ((r / 2) / (Matrix.spectralNorm (N_shift - A₀) + 1)) *
            (Matrix.spectralNorm (N_shift - A₀) + 1) :=
          mul_lt_mul_of_pos_right ht_le hden_pos
      _ = r / 2 := div_mul_cancel₀ _ hden_pos.ne'
  obtain ⟨s, hs_ball, hs_spec⟩ := exists_shift_avoiding A₁ (half_pos hr) hp
  refine ⟨A₁ + s • (1 : Matrix n n ℝ), ?_, ζ₀, ?_, hs_spec⟩
  · have htri : (A₁ + s • (1 : Matrix n n ℝ)) - A₀ =
        (A₁ + s • (1 : Matrix n n ℝ) - A₁) + (A₁ - A₀) := by abel
    rw [htri]
    exact (Matrix.spectralNorm_add_le _ _).trans_lt (by linarith)
  · rw [Matrix.isControllable_real_iff_pbh] at hctrl₁ ⊢
    intro lam v hv heig
    refine hctrl₁ (lam - (s : ℂ)) v hv ?_
    ext i
    have hi := congr_fun heig i
    rw [show (A₁ + s • (1 : Matrix n n ℝ))ᵀ.map (algebraMap ℝ ℂ) =
        A₁ᵀ.map (algebraMap ℝ ℂ) + (s : ℂ) • (1 : Matrix n n ℂ) by
          ext a b; by_cases h : a = b <;> simp [h],
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [sub_mul, ← hi]
    ring

end SpectralAndShiftHelpers

/-! ### 1. Single-Input Non-PE Witness (`lem:contruction_m=1`) -/

section SingleInputConstruction

/-- **Single-input non-PE witness (`lem:contruction_m=1`, `appendix.tex:40-52`)**:
for `m = 1`, if `η_0, …, η_n` (not all zero) lie in the left kernel of `H_{n+1}(u)` and
`∑_{i=0}^n λ^i η_i ≠ 0` for all `λ ∈ spec A`, then some noiseless trajectory `(u, x)` has
`rank [H_1(x); H_1(u)] < n + m`. -/
theorem lem_construction_m1 {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Nonempty m] (hm : Fintype.card m = 1)
    {T : ℕ} (u : Fin T → m → ℝ)
    {η : Fin (Fintype.card n + 1) → m → ℝ} (hη : η ≠ 0)
    (hker : (fun c : Fin (Fintype.card n + 1) × m ↦ η c.1 c.2) ᵥ*
      hankelH u (Fintype.card n + 1) = 0)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (hspec : ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      (fun a : m ↦ ∑ i : Fin (Fintype.card n + 1), z ^ (i : ℕ) * (η i a : ℂ)) ≠ 0) :
    ∃ x : Fin (T + 1) → n → ℝ,
      (u, x) ∈ restrictedBehavior A B 0 T ∧
      (dataMatrix u x).rank < Fintype.card n + Fintype.card m := by
  classical
  have : Subsingleton m := Fintype.card_le_one_iff_subsingleton.mp hm.le
  obtain ⟨a₀⟩ := ‹Nonempty m›
  let N : ℕ := Fintype.card n
  by_cases hTN : T ≤ N
  · let x : Fin (T + 1) → n → ℝ := fun t ↦ Matrix.controlTrajectory A B 0 (extendFin u) t
    refine ⟨x, ?_, ?_⟩
    · rw [mem_restrictedBehavior_iff le_rfl]
      refine ⟨0, fun _ ↦ by simp, fun t ↦ ?_⟩
      simp [x]
    · have hle : (dataMatrix u x).rank ≤ T := by
        rw [← Matrix.rank_transpose]
        exact (Matrix.rank_le_card_height (dataMatrix u x)ᵀ).trans_eq (Fintype.card_fin T)
      omega
  · have hNT : N + 1 ≤ T := by omega
    let ηs : Fin (N + 1) → ℝ := fun i ↦ η i a₀
    have hηs : ηs ≠ 0 := by
      intro h0
      apply hη
      ext i a
      rw [Subsingleton.elim a a₀]
      exact congr_fun h0 i
    let p : Polynomial ℝ :=
      ∑ i : Fin (N + 1), Polynomial.C (ηs i) * Polynomial.X ^ (i : ℕ)
    have hspec_p : ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
        (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      intro z hz
      have hne := hspec z hz
      have ha₀ : ∑ i : Fin (N + 1), z ^ (i : ℕ) * (η i a₀ : ℂ) ≠ 0 := by
        intro h0
        apply hne
        ext a
        rw [Subsingleton.elim a a₀]
        exact h0
      have hev : (p.map (algebraMap ℝ ℂ)).eval z =
          ∑ i : Fin (N + 1), z ^ (i : ℕ) * (η i a₀ : ℂ) := by
        change (Polynomial.evalRingHom z) (p.map (algebraMap ℝ ℂ)) = _
        dsimp only [p, ηs]
        rw [Polynomial.map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
        rw [mul_comm]
        rfl
      rwa [hev]
    have hunit := isUnit_aeval_of_forall_charpoly_root A p hspec_p
    obtain ⟨Pu, hPu⟩ := hunit
    let P : Matrix n n ℝ := Polynomial.aeval A p
    let Pinv : Matrix n n ℝ := (Pu⁻¹ : (Matrix n n ℝ)ˣ)
    have hPPinv : P * Pinv = 1 := by
      dsimp only [P, Pinv]
      rw [← hPu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hP_eq : P = ∑ i : Fin (N + 1), ηs i • A ^ (i : ℕ) := by
      simp only [P, p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    let v₀ : n → ℝ := ∑ i : Fin (N + 1), ηs i •
      ∑ s : Fin (i : ℕ), (A ^ ((i : ℕ) - 1 - (s : ℕ)) * B) *ᵥ u ⟨s, by omega⟩
    let x₀ : n → ℝ := -(Pinv *ᵥ v₀)
    let x : Fin (T + 1) → n → ℝ := fun t ↦ Matrix.controlTrajectory A B x₀ (extendFin u) t
    have hx_beh : (u, x) ∈ restrictedBehavior A B 0 T := by
      rw [mem_restrictedBehavior_iff le_rfl]
      refine ⟨0, fun _ ↦ by simp, fun t ↦ ?_⟩
      simp [x]
    have hx_step : ∀ (t : ℕ) (ht : t < T),
        x ⟨t + 1, by omega⟩ = A *ᵥ x ⟨t, by omega⟩ + B *ᵥ u ⟨t, by omega⟩ := by
      intro t ht
      change Matrix.controlTrajectory A B x₀ (extendFin u) (t + 1) =
        A *ᵥ Matrix.controlTrajectory A B x₀ (extendFin u) t + B *ᵥ u ⟨t, ht⟩
      rw [Matrix.controlTrajectory_succ, extendFin_of_lt u ht]
    have hu_ker : ∀ (t : ℕ) (ht : t + N < T),
        ∑ i : Fin (N + 1), ηs i • u ⟨t + (i : ℕ), by omega⟩ = 0 := by
      intro t ht
      ext a
      rw [Subsingleton.elim a a₀, Finset.sum_apply, Pi.zero_apply]
      have hkt := congr_fun hker ⟨t, by omega⟩
      rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type] at hkt
      simp only [Pi.zero_apply] at hkt
      have hkt' : ∑ i : Fin (N + 1), ηs i * u ⟨t + (i : ℕ), by omega⟩ a₀ = 0 := by
        rw [← hkt]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single a₀]
        · have hhk := hankelH_apply u (N + 1) (i, a₀) ⟨t, by omega⟩ hNT
          have heidx : (⟨(i : ℕ) + t, by omega⟩ : Fin T) = ⟨t + (i : ℕ), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hhk, heidx, mul_comm]
        · intro b _ hba; exact absurd (Subsingleton.elim b a₀) hba
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simpa [smul_eq_mul, mul_comm] using hkt'
    have hz0 : ∑ i : Fin (N + 1), ηs i • x ⟨(i : ℕ), by omega⟩ = 0 := by
      have hconv : ∀ i : Fin (N + 1), x ⟨(i : ℕ), by omega⟩ =
          A ^ (i : ℕ) *ᵥ x₀ +
            ∑ s : Fin (i : ℕ), (A ^ ((i : ℕ) - 1 - (s : ℕ)) * B) *ᵥ u ⟨s, by omega⟩ := by
        intro i
        change Matrix.controlTrajectory A B x₀ (extendFin u) i = _
        rw [Matrix.controlTrajectory_eq_pow_add_sum, ← Fin.sum_univ_eq_sum_range]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : (s : ℕ) < T := by omega
        rw [extendFin_of_lt u hs]
      simp_rw [hconv, smul_add, Finset.sum_add_distrib, ← Matrix.smul_mulVec, ← Matrix.sum_mulVec,
        ← hP_eq]
      change P *ᵥ (-(Pinv *ᵥ v₀)) + v₀ = 0
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec, neg_add_cancel]
    have hzx : ∀ t : ℕ, ∀ ht : t + N < T,
        ∑ i : Fin (N + 1), ηs i • x ⟨t + (i : ℕ), by omega⟩ = 0 := by
      intro t
      induction t with
      | zero => intro ht; simpa using hz0
      | succ t ih =>
          intro ht
          have hst : ∀ i : Fin (N + 1), x ⟨t + 1 + (i : ℕ), by omega⟩ =
              A *ᵥ x ⟨t + (i : ℕ), by omega⟩ + B *ᵥ u ⟨t + (i : ℕ), by omega⟩ := by
            intro i
            rw [show (⟨t + 1 + (i : ℕ), by omega⟩ : Fin (T + 1)) =
              ⟨t + (i : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hx_step (t + (i : ℕ)) (by omega)
          simp_rw [hst, smul_add, Finset.sum_add_distrib, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum,
            ih (by omega), hu_ker t (by omega), Matrix.mulVec_zero, add_zero]
    let S_nz : Finset (Fin (N + 1)) := Finset.univ.filter fun i : Fin (N + 1) ↦ ηs i ≠ 0
    have hS_nz : S_nz.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hηs
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let d₀ : Fin (N + 1) := S_nz.max' hS_nz
    have hd₀_ne : ηs d₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_nz)).2
    have hd₀_max : ∀ i : Fin (N + 1), d₀ < i → ηs i = 0 := by
      intro i hi
      by_contra hne
      have hle := Finset.le_max' S_nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact absurd hle (not_le_of_gt hi)
    let col : Fin T → n ⊕ m → ℝ := fun t ↦ Sum.elim (x t.castSucc) (u t)
    have hcol_rec : ∀ t : ℕ, ∀ ht : t + N < T,
        ∑ i : Fin (N + 1), ηs i • col ⟨t + (i : ℕ), by omega⟩ = 0 := by
      intro t ht
      ext (r | a)
      · have hxr := congr_fun (hzx t ht) r
        simpa [col, Finset.sum_apply, Sum.elim_inl] using hxr
      · have hur := congr_fun (hu_ker t ht) a
        simpa [col, Finset.sum_apply, Sum.elim_inr] using hur
    let S₀ : Finset (Fin T) :=
      Finset.univ.filter fun s : Fin T ↦ (s : ℕ) < (d₀ : ℕ) ∨ T - (N - (d₀ : ℕ)) ≤ (s : ℕ)
    have hS₀_card : S₀.card ≤ N := by
      let S₁ : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦ (s : ℕ) < (d₀ : ℕ)
      let S₂ : Finset (Fin T) :=
        Finset.univ.filter fun s : Fin T ↦ T - (N - (d₀ : ℕ)) ≤ (s : ℕ)
      have hsub : S₀ ⊆ S₁ ∪ S₂ := by
        intro s hs
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases (Finset.mem_filter.mp hs).2 with h1 | h2
        · left; exact ⟨Finset.mem_univ s, h1⟩
        · right; exact ⟨Finset.mem_univ s, h2⟩
      have h1_card : S₁.card ≤ (d₀ : ℕ) := by
        calc S₁.card ≤ (S₁.image Fin.val).card :=
              (Finset.card_image_of_injective S₁ Fin.val_injective).ge
          _ ≤ (Finset.range (d₀ : ℕ)).card := Finset.card_le_card fun k hk ↦ by
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
          _ = (d₀ : ℕ) := Finset.card_range _
      have h2_card : S₂.card ≤ N - (d₀ : ℕ) := by
        let f : Fin T → ℕ := fun s ↦ (s : ℕ) - (T - (N - (d₀ : ℕ)))
        have hf_inj : Set.InjOn f S₂ := by
          intro s₁ hs₁ s₂ hs₂ hfeq
          have h1 := (Finset.mem_filter.mp hs₁).2
          have h2 := (Finset.mem_filter.mp hs₂).2
          exact Fin.ext (by dsimp [f] at hfeq; omega)
        calc S₂.card ≤ (S₂.image f).card := (Finset.card_image_of_injOn hf_inj).ge
          _ ≤ (Finset.range (N - (d₀ : ℕ))).card := Finset.card_le_card fun k hk ↦ by
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
              have hs_ge := (Finset.mem_filter.mp hs).2
              have hs_lt := s.isLt
              exact Finset.mem_range.mpr (by dsimp [f]; omega)
          _ = N - (d₀ : ℕ) := Finset.card_range _
      calc S₀.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
        _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
        _ ≤ (d₀ : ℕ) + (N - (d₀ : ℕ)) := add_le_add h1_card h2_card
        _ = N := Nat.add_sub_cancel' (Nat.le_of_lt_succ d₀.isLt)
    let W : Submodule ℝ (n ⊕ m → ℝ) := Submodule.span ℝ (col '' (S₀ : Set (Fin T)))
    have hcol_mem : ∀ s : ℕ, ∀ hs : s < T, col ⟨s, hs⟩ ∈ W := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro hs
        by_cases hmem : s < (d₀ : ℕ) ∨ T - (N - (d₀ : ℕ)) ≤ s
        · exact Submodule.subset_span
            ⟨⟨s, hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
        · push Not at hmem
          have hsd : (d₀ : ℕ) ≤ s := hmem.1
          have hst : s < T - (N - (d₀ : ℕ)) := hmem.2
          have hd_le : (d₀ : ℕ) ≤ N := Nat.le_of_lt_succ d₀.isLt
          let t : ℕ := s - (d₀ : ℕ)
          have htN : t + N < T := by omega
          have hrec := hcol_rec t htN
          have hsum_d : (∑ i : Fin (N + 1), ηs i • col ⟨t + (i : ℕ), by omega⟩) =
              ηs d₀ • col ⟨s, hs⟩ + ∑ i ∈ Finset.univ.erase d₀,
                ηs i • col ⟨t + (i : ℕ), by omega⟩ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
            congr 2
            exact congrArg col (Fin.ext (by dsimp [t]; omega))
          rw [hsum_d] at hrec
          have heq : col ⟨s, hs⟩ = -(ηs d₀)⁻¹ •
              ∑ i ∈ Finset.univ.erase d₀, ηs i • col ⟨t + (i : ℕ), by omega⟩ := by
            have hneg : ηs d₀ • col ⟨s, hs⟩ =
                -∑ i ∈ Finset.univ.erase d₀, ηs i • col ⟨t + (i : ℕ), by omega⟩ :=
              eq_neg_of_add_eq_zero_left hrec
            calc col ⟨s, hs⟩ = (ηs d₀)⁻¹ • (ηs d₀ • col ⟨s, hs⟩) := by
                  rw [smul_smul, inv_mul_cancel₀ hd₀_ne, one_smul]
              _ = -(ηs d₀)⁻¹ • ∑ i ∈ Finset.univ.erase d₀,
                    ηs i • col ⟨t + (i : ℕ), by omega⟩ := by
                  rw [hneg, smul_neg, neg_smul]
          rw [heq]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi ↦ ?_)
          have hne : i ≠ d₀ := (Finset.mem_erase.mp hi).1
          by_cases hlt : i < d₀
          · have hlt' : t + (i : ℕ) < s := by dsimp [t]; exact (by omega : t + (i : ℕ) < s)
            exact Submodule.smul_mem _ _ (ih (t + (i : ℕ)) hlt' (by omega))
          · have hgt : d₀ < i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
            rw [hd₀_max i hgt, zero_smul]
            exact Submodule.zero_mem W
    have hrange_le : LinearMap.range (dataMatrix u x).mulVecLin ≤ W := by
      rintro y ⟨v, rfl⟩
      have hmul : (dataMatrix u x) *ᵥ v = ∑ t : Fin T, v t • col t := by
        ext (r | a) <;> simp [Matrix.mulVec, dotProduct, dataMatrix_def, col, Finset.sum_apply,
          mul_comm]
      rw [Matrix.mulVecLin_apply, hmul]
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (hcol_mem t.1 t.isLt)
    have hfin_W : Module.finrank ℝ W ≤ N := by
      calc Module.finrank ℝ W
          ≤ (col '' (S₀ : Set (Fin T))).toFinset.card :=
            (finrank_span_le_card (col '' (S₀ : Set (Fin T))))
        _ ≤ S₀.card := by
            rw [Set.toFinset_image]
            simpa using (Finset.card_image_le : (S₀.image col).card ≤ S₀.card)
        _ ≤ N := hS₀_card
    have hrank_lt : (dataMatrix u x).rank ≤ N :=
      (Submodule.finrank_mono hrange_le).trans hfin_W
    refine ⟨x, hx_beh, ?_⟩
    have hm1 : Fintype.card m = 1 := hm
    omega

end SingleInputConstruction

/-! ### 2. Multi-Input Non-PE Witness (Repaired `lem:contruction`) -/

section GeneralConstruction

/-- **Repaired multi-input non-PE witness (`lem:contruction`, `appendix.tex:173-185`)**:
given `η_0, …, η_n ∈ ℝ^m` (not all zero) in the left kernel of `H_{n+1}(u)`, controllable
`(A, ζ)` with `∑_{i=0}^n λ^i η_i^⊤ ≠ 0` for all `λ ∈ spec A`, and `B = ∑_{i=0}^n A^i ζ η_i^⊤`,
the pair `(A, B)` is controllable and there exists a noiseless trajectory `(u, x) ∈ B_T(A, B)`
with `rank dataMatrix u x < n + m` (matching `appendix.tex:185`). -/
theorem lem_construction {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [Nonempty m]
    {T : ℕ} (u : Fin T → m → ℝ)
    {η : Fin (Fintype.card n + 1) → m → ℝ} (_ : η ≠ 0)
    (hker : (fun c : Fin (Fintype.card n + 1) × m ↦ η c.1 c.2) ᵥ*
      hankelH u (Fintype.card n + 1) = 0)
    (A : Matrix n n ℝ) (ζ : n → ℝ)
    (hctrl : Matrix.IsControllable A (Matrix.of fun i (_ : Fin 1) ↦ ζ i))
    (hspec : ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      (fun a : m ↦ ∑ i : Fin (Fintype.card n + 1), z ^ (i : ℕ) * (η i a : ℂ)) ≠ 0) :
    let B : Matrix n m ℝ :=
      ∑ i : Fin (Fintype.card n + 1), Matrix.of fun r a ↦ (A ^ (i : ℕ) *ᵥ ζ) r * η i a
    Matrix.IsControllable A B ∧
      ∃ x : Fin (T + 1) → n → ℝ,
        (u, x) ∈ restrictedBehavior A B 0 T ∧
        (dataMatrix u x).rank < Fintype.card n + Fintype.card m := by
  classical
  intro B
  let N : ℕ := Fintype.card n
  have hB_mulVec : ∀ w : m → ℝ,
      B *ᵥ w = ∑ i : Fin (N + 1), (η i ⬝ᵥ w) • (A ^ (i : ℕ) *ᵥ ζ) := by
    intro w
    ext r
    simp only [B, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ a : m, (∑ i : Fin (N + 1), (∑ r' : n, (A ^ (i : ℕ)) r r' * ζ r') * η i a) * w a
        = ∑ a : m, ∑ i : Fin (N + 1),
            ((∑ r' : n, (A ^ (i : ℕ)) r r' * ζ r') * η i a) * w a :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i : Fin (N + 1), ∑ a : m,
            ((∑ r' : n, (A ^ (i : ℕ)) r r' * ζ r') * η i a) * w a := Finset.sum_comm
      _ = ∑ i : Fin (N + 1), (∑ a : m, η i a * w a) * ∑ r' : n, (A ^ (i : ℕ)) r r' * ζ r' := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
  have hctrl_B : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv heig
    have hrootT : (Aᵀ.charpoly.map (algebraMap ℝ ℂ)).IsRoot lam :=
      charpoly_map_isRoot_of_eigenvector hv heig
    have hroot : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot lam :=
      (charpoly_map_isRoot_transpose_iff A lam).mp hrootT
    have hζ_ne : ((Matrix.of fun i (_ : Fin 1) ↦ ζ i)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 :=
      (Matrix.isControllable_real_iff_pbh.mp hctrl) lam v hv heig
    have hvζ : (∑ r : n, (ζ r : ℂ) * v r) ≠ 0 := by
      intro h0
      apply hζ_ne
      ext a
      simpa [Matrix.mulVec, dotProduct] using h0
    have hpow_eig : ∀ i : ℕ, (Aᵀ.map (algebraMap ℝ ℂ)) ^ i *ᵥ v = (lam ^ i) • v := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
            mul_comm, pow_succ']
    have hApow_map : ∀ i : ℕ, (A ^ i).map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ)) ^ i := by
      intro i
      induction i with
      | zero => ext a b; by_cases h : a = b <;> simp [h]
      | succ i ih =>
          rw [pow_succ, pow_succ, ← ih]
          ext a b
          simp [Matrix.mul_apply]
    have hpow_dot : ∀ i : ℕ,
        (∑ r : n, ((A ^ i *ᵥ ζ) r : ℂ) * v r) = lam ^ i * ∑ r : n, (ζ r : ℂ) * v r := by
      intro i
      have hmap : (∑ r : n, ((A ^ i *ᵥ ζ) r : ℂ) * v r) =
          v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) ^ i *ᵥ fun r ↦ (ζ r : ℂ)) := by
        rw [← hApow_map i]
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm]
      rw [hmap, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show ((A.map (algebraMap ℝ ℂ)) ^ i)ᵀ = (Aᵀ.map (algebraMap ℝ ℂ)) ^ i by
          rw [Matrix.transpose_pow, Matrix.transpose_map],
        hpow_eig i, smul_dotProduct, smul_eq_mul]
      congr 1
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (hspec lam hroot)
    intro hB0
    have hBa := congr_fun hB0 a
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hBa
    have hval : (∑ r : n, (Bᵀ.map (algebraMap ℝ ℂ)) a r * v r) =
        (∑ r : n, (ζ r : ℂ) * v r) * ∑ i : Fin (N + 1), lam ^ (i : ℕ) * (η i a : ℂ) := by
      conv_lhs =>
        simp only [Matrix.map_apply, Matrix.transpose_apply, B, Matrix.sum_apply, Matrix.of_apply,
          map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ i : Fin (N + 1), ∑ r : n, ((A ^ (i : ℕ) *ᵥ ζ) r : ℂ) * (η i a : ℂ) * v r
          = ∑ i : Fin (N + 1), (η i a : ℂ) * ∑ r : n, ((A ^ (i : ℕ) *ᵥ ζ) r : ℂ) * v r := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ i : Fin (N + 1), (η i a : ℂ) * (lam ^ (i : ℕ) * ∑ r : n, (ζ r : ℂ) * v r) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hpow_dot (i : ℕ)]
        _ = (∑ r : n, (ζ r : ℂ) * v r) *
              ∑ i : Fin (N + 1), lam ^ (i : ℕ) * (η i a : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hval, mul_eq_zero] at hBa
    rcases hBa with h1 | h2
    · exact hvζ h1
    · exact ha h2
  refine ⟨hctrl_B, ?_⟩
  by_cases hTN : T < N + Fintype.card m
  · let x : Fin (T + 1) → n → ℝ := fun t ↦ Matrix.controlTrajectory A B 0 (extendFin u) t
    refine ⟨x, ?_, ?_⟩
    · rw [mem_restrictedBehavior_iff le_rfl]
      refine ⟨0, fun _ ↦ by simp, fun t ↦ ?_⟩
      simp [x]
    · have hle : (dataMatrix u x).rank ≤ T := by
        rw [← Matrix.rank_transpose]
        exact (Matrix.rank_le_card_height (dataMatrix u x)ᵀ).trans_eq (Fintype.card_fin T)
      exact lt_of_le_of_lt hle hTN
  · have hm_pos : 0 < Fintype.card m := Fintype.card_pos
    have hN_le_T : N ≤ T := by omega
    have hNT1 : N + 1 ≤ T := by omega
    have hN_pos : 0 < N := Fintype.card_pos
    let W₀ : Submodule ℝ (n → ℝ) :=
      Submodule.span ℝ (Set.range fun k : Fin (N - 1) ↦ A ^ (k : ℕ) *ᵥ ζ)
    have hW₀_lt : W₀ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have hfin : Module.finrank ℝ W₀ ≤ N - 1 := by
        calc Module.finrank ℝ W₀
            ≤ (Set.range fun k : Fin (N - 1) ↦ A ^ (k : ℕ) *ᵥ ζ).toFinset.card :=
              finrank_span_le_card _
          _ ≤ Fintype.card (Fin (N - 1)) := by
              rw [Set.toFinset_range]
              exact Finset.card_image_le
          _ = N - 1 := Fintype.card_fin _
      rw [htop, finrank_top, Module.finrank_pi] at hfin
      omega
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top W₀ hW₀_lt
    let ξ : n → ℝ := fun i ↦ φ (Pi.single i 1)
    have hξ0 : ξ ≠ 0 := by
      intro h0
      apply hφ0
      apply LinearMap.ext
      intro v
      have hv : v = ∑ i : n, v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp [show ∀ i : n, φ (Pi.single i 1) = 0 from fun i ↦ congr_fun h0 i]
    have hξ_orth : ∀ k : ℕ, k < N - 1 → ξ ⬝ᵥ (A ^ k *ᵥ ζ) = 0 := by
      intro k hk
      have hmem : A ^ k *ᵥ ζ ∈ W₀ :=
        Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      have hv : A ^ k *ᵥ ζ = ∑ i : n, (A ^ k *ᵥ ζ) i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hdot : ξ ⬝ᵥ (A ^ k *ᵥ ζ) = φ (A ^ k *ᵥ ζ) := by
        conv_rhs => rw [hv, map_sum]
        simp [dotProduct, ξ, mul_comm]
      rw [hdot]
      exact hφ hmem
    let x₀ : n → ℝ := -∑ i : Fin N, ∑ r : Fin ((i : ℕ) + 1),
      (η i.succ ⬝ᵥ u ⟨r, by omega⟩) • (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ)
    let x : Fin (T + 1) → n → ℝ := fun t ↦ Matrix.controlTrajectory A B x₀ (extendFin u) t
    have hx_beh : (u, x) ∈ restrictedBehavior A B 0 T := by
      rw [mem_restrictedBehavior_iff le_rfl]
      refine ⟨0, fun _ ↦ by simp, fun t ↦ ?_⟩
      simp [x]
    have hx_step : ∀ (t : ℕ) (ht : t < T),
        x ⟨t + 1, by omega⟩ = A *ᵥ x ⟨t, by omega⟩ + B *ᵥ u ⟨t, by omega⟩ := by
      intro t ht
      change Matrix.controlTrajectory A B x₀ (extendFin u) (t + 1) =
        A *ᵥ Matrix.controlTrajectory A B x₀ (extendFin u) t + B *ᵥ u ⟨t, ht⟩
      rw [Matrix.controlTrajectory_succ, extendFin_of_lt u ht]
    have hu_ker : ∀ (t : ℕ) (ht : t + N < T),
        ∑ j : Fin (N + 1), η j ⬝ᵥ u ⟨t + (j : ℕ), by omega⟩ = 0 := by
      intro t ht
      have hkt := congr_fun hker ⟨t, by omega⟩
      rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type] at hkt
      simp only [Pi.zero_apply] at hkt
      rw [← hkt]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hhk := hankelH_apply u (N + 1) (j, a) ⟨t, by omega⟩ hNT1
      have heidx : (⟨(j : ℕ) + t, by omega⟩ : Fin T) = ⟨t + (j : ℕ), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hhk, heidx]
    let y : (t : ℕ) → t + N ≤ T → n → ℝ := fun t ht ↦
      x ⟨t, by omega⟩ + ∑ i : Fin N, ∑ r : Fin ((i : ℕ) + 1),
        (η i.succ ⬝ᵥ u ⟨t + (r : ℕ), by omega⟩) • (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ)
    have hy0 : y 0 (by omega) = 0 := by
      simp [y, x, x₀]
    have hy_step : ∀ (t : ℕ) (ht : t + 1 + N ≤ T),
        y (t + 1) ht = A *ᵥ y t (by omega) := by
      intro t ht
      have hxt := hx_step t (by omega)
      have hsub :
          (∑ i : Fin N, ∑ r : Fin ((i : ℕ) + 1),
            (η i.succ ⬝ᵥ u ⟨t + 1 + (r : ℕ), by omega⟩) • (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ)) =
          (∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t + (i.succ : ℕ), by omega⟩) • ζ) +
            ∑ i : Fin N, ∑ r : Fin (i : ℕ),
              (η i.succ ⬝ᵥ u ⟨t + 1 + (r : ℕ), by omega⟩) • (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_castSucc, add_comm]
        congr 1
        simp only [Fin.val_last, Nat.sub_self, pow_zero, Matrix.one_mulVec]
        exact congrArg (fun idx ↦ (η i.succ ⬝ᵥ u idx) • ζ) (Fin.ext (by dsimp; omega))
      have hAy :
          A *ᵥ y t (by omega) =
          A *ᵥ x ⟨t, by omega⟩ +
            (∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t, by omega⟩) • (A ^ ((i : ℕ) + 1) *ᵥ ζ)) +
            ∑ i : Fin N, ∑ r : Fin (i : ℕ),
              (η i.succ ⬝ᵥ u ⟨t + 1 + (r : ℕ), by omega⟩) • (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ) := by
        dsimp only [y]
        rw [Matrix.mulVec_add, Matrix.mulVec_sum]
        have hAy_sum :
            (∑ i : Fin N, A *ᵥ ∑ r : Fin ((i : ℕ) + 1),
              (η i.succ ⬝ᵥ u ⟨t + (r : ℕ), by omega⟩) • (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ)) =
            (∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t, by omega⟩) • (A ^ ((i : ℕ) + 1) *ᵥ ζ)) +
            ∑ i : Fin N, ∑ r : Fin (i : ℕ),
              (η i.succ ⬝ᵥ u ⟨t + 1 + (r : ℕ), by omega⟩) • (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mulVec_sum, Fin.sum_univ_succ]
          congr 1
          · simp only [Fin.val_zero, Nat.sub_zero, Nat.add_zero, Matrix.mulVec_smul,
              Matrix.mulVec_mulVec, ← pow_succ']
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hr : (r : ℕ) < (i : ℕ) := r.isLt
            have hpow : (i : ℕ) - (r.succ : ℕ) + 1 = (i : ℕ) - (r : ℕ) := by
              change (i : ℕ) - ((r : ℕ) + 1) + 1 = (i : ℕ) - (r : ℕ)
              omega
            have heidx : (⟨t + (r.succ : ℕ), by omega⟩ : Fin T) =
                ⟨t + 1 + (r : ℕ), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', hpow, heidx]
        rw [hAy_sum, add_assoc]
      have hB_split :
          B *ᵥ u ⟨t, by omega⟩ =
          (η 0 ⬝ᵥ u ⟨t, by omega⟩) • ζ +
            ∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t, by omega⟩) • (A ^ ((i : ℕ) + 1) *ᵥ ζ) := by
        rw [hB_mulVec, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Matrix.one_mulVec, Fin.val_succ]
      have hzero_ζ :
          (η 0 ⬝ᵥ u ⟨t, by omega⟩) • ζ +
            (∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t + (i.succ : ℕ), by omega⟩) • ζ) = 0 := by
        rw [← Finset.sum_smul, ← add_smul]
        have hsum_ker : η 0 ⬝ᵥ u ⟨t, by omega⟩ +
            ∑ i : Fin N, η i.succ ⬝ᵥ u ⟨t + (i.succ : ℕ), by omega⟩ = 0 := by
          have hk := hu_ker t (by omega)
          rw [Fin.sum_univ_succ] at hk
          simpa using hk
        rw [hsum_ker, zero_smul]
      dsimp only [y]
      rw [show (⟨t + 1, by omega⟩ : Fin (T + 1)) = ⟨t + 1, by omega⟩ from rfl, hxt, hB_split,
        hsub, hAy]
      calc A *ᵥ x ⟨t, by omega⟩ +
            ((η 0 ⬝ᵥ u ⟨t, by omega⟩) • ζ +
              ∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t, by omega⟩) • (A ^ ((i : ℕ) + 1) *ᵥ ζ)) +
            ((∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t + (i.succ : ℕ), by omega⟩) • ζ) +
              ∑ i : Fin N, ∑ r : Fin (i : ℕ),
                (η i.succ ⬝ᵥ u ⟨t + 1 + (r : ℕ), by omega⟩) •
                  (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ))
          = (A *ᵥ x ⟨t, by omega⟩ +
              (∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t, by omega⟩) • (A ^ ((i : ℕ) + 1) *ᵥ ζ)) +
              ∑ i : Fin N, ∑ r : Fin (i : ℕ),
                (η i.succ ⬝ᵥ u ⟨t + 1 + (r : ℕ), by omega⟩) •
                  (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ)) +
            ((η 0 ⬝ᵥ u ⟨t, by omega⟩) • ζ +
              ∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t + (i.succ : ℕ), by omega⟩) • ζ) := by abel
        _ = (A *ᵥ x ⟨t, by omega⟩ +
              (∑ i : Fin N, (η i.succ ⬝ᵥ u ⟨t, by omega⟩) • (A ^ ((i : ℕ) + 1) *ᵥ ζ)) +
              ∑ i : Fin N, ∑ r : Fin (i : ℕ),
                (η i.succ ⬝ᵥ u ⟨t + 1 + (r : ℕ), by omega⟩) •
                  (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ)) + 0 := by rw [hzero_ζ]
        _ = _ := add_zero _
    have hy_zero : ∀ (t : ℕ) (ht : t + N ≤ T), y t ht = 0 := by
      intro t
      induction t with
      | zero => intro ht; simpa using hy0
      | succ t ih =>
          intro ht
          rw [hy_step t ht, ih (by omega), Matrix.mulVec_zero]
    let T0 : ℕ := T - N
    have hx_le_T0 : ∀ (t : ℕ) (ht : t + N ≤ T),
        x ⟨t, by omega⟩ = -∑ i : Fin N, ∑ r : Fin ((i : ℕ) + 1),
          (η i.succ ⬝ᵥ u ⟨t + (r : ℕ), by omega⟩) • (A ^ ((i : ℕ) - (r : ℕ)) *ᵥ ζ) := by
      intro t ht
      have hyt := hy_zero t ht
      dsimp only [y] at hyt
      exact eq_neg_of_add_eq_zero_left hyt
    let W_past : ℕ → Submodule ℝ (n → ℝ) := fun s ↦
      Submodule.span ℝ (Set.range fun k : Fin s ↦ A ^ (k : ℕ) *ᵥ ζ)
    have hA_W_past : ∀ s : ℕ, ∀ p ∈ W_past s, A *ᵥ p ∈ W_past (s + 1) := by
      intro s p hp
      change A.mulVecLin p ∈ W_past (s + 1)
      refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hp
      rw [← hk]
      change A *ᵥ (A ^ (k : ℕ) *ᵥ ζ) ∈ W_past (s + 1)
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      exact Submodule.subset_span ⟨k.succ, rfl⟩
    let tail : (s : ℕ) → s ≤ N → n → ℝ := fun s hs ↦
      ∑ i : Fin (N - s), ∑ r : Fin ((i : ℕ) + 1),
        (η ⟨s + (i : ℕ) + 1, by omega⟩ ⬝ᵥ u ⟨T0 + s + (r : ℕ), by omega⟩) •
          (A ^ (s + (i : ℕ) - (r : ℕ)) *ᵥ ζ)
    have hx_tail : ∀ (s : ℕ) (hs : s ≤ N),
        ∃ p ∈ W_past s, x ⟨T0 + s, by omega⟩ = p - tail s hs := by
      intro s
      induction s with
      | zero =>
          intro hs
          refine ⟨0, Submodule.zero_mem _, ?_⟩
          rw [zero_sub]
          have hT0 := hx_le_T0 T0 (by omega)
          rw [show (⟨T0 + 0, by omega⟩ : Fin (T + 1)) = ⟨T0, by omega⟩ from rfl, hT0]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show (⟨0 + (i : ℕ) + 1, by omega⟩ : Fin (N + 1)) = i.succ from
              Fin.ext (by dsimp; omega),
            show 0 + (i : ℕ) - (r : ℕ) = (i : ℕ) - (r : ℕ) from by omega]
          rfl
      | succ s ih =>
          intro hs
          obtain ⟨p, hp_mem, hp_eq⟩ := ih (by omega)
          have hstep := hx_step (T0 + s) (by omega)
          rw [show (⟨T0 + s + 1, by omega⟩ : Fin (T + 1)) = ⟨T0 + (s + 1), by omega⟩ from
            Fin.ext (by dsimp; omega)] at hstep
          rw [hp_eq, Matrix.mulVec_sub] at hstep
          let S_cancel : n → ℝ := ∑ i : Fin (N - s),
            (η ⟨s + (i : ℕ) + 1, by omega⟩ ⬝ᵥ u ⟨T0 + s, by omega⟩) •
              (A ^ (s + (i : ℕ) + 1) *ᵥ ζ)
          have hB_split :
              B *ᵥ u ⟨T0 + s, by omega⟩ =
              (η 0 ⬝ᵥ u ⟨T0 + s, by omega⟩) • ζ +
                (∑ k : Fin s, (η ⟨(k : ℕ) + 1, by omega⟩ ⬝ᵥ u ⟨T0 + s, by omega⟩) •
                  (A ^ ((k : ℕ) + 1) *ᵥ ζ)) +
                S_cancel := by
            rw [hB_mulVec, Fin.sum_univ_succ]
            simp only [Fin.val_zero, pow_zero, Matrix.one_mulVec]
            let eN : Fin (s + (N - s)) ≃ Fin N := finCongr (by omega)
            rw [← eN.sum_comp, Fin.sum_univ_add, ← add_assoc]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hk_eq : (eN (k.castAdd (N - s))).succ = ⟨(k : ℕ) + 1, by omega⟩ :=
                Fin.ext (by simp [eN])
              rw [hk_eq]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hi_eq : (eN (Fin.natAdd s i)).succ = ⟨s + (i : ℕ) + 1, by omega⟩ :=
                Fin.ext (by simp [eN])
              rw [hi_eq]
          have hA_tail : A *ᵥ tail s (by omega) = S_cancel + tail (s + 1) hs := by
            dsimp only [tail]
            rw [Matrix.mulVec_sum]
            have hsplit :
                (∑ i : Fin (N - s), A *ᵥ ∑ r : Fin ((i : ℕ) + 1),
                  (η ⟨s + (i : ℕ) + 1, by omega⟩ ⬝ᵥ u ⟨T0 + s + (r : ℕ), by omega⟩) •
                    (A ^ (s + (i : ℕ) - (r : ℕ)) *ᵥ ζ)) =
                S_cancel +
                ∑ i : Fin (N - s), ∑ r : Fin (i : ℕ),
                  (η ⟨s + (i : ℕ) + 1, by omega⟩ ⬝ᵥ u ⟨T0 + (s + 1) + (r : ℕ), by omega⟩) •
                    (A ^ (s + (i : ℕ) - (r : ℕ)) *ᵥ ζ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.mulVec_sum, Fin.sum_univ_succ]
              congr 1
              · simp only [Fin.val_zero, Nat.sub_zero, Nat.add_zero, Matrix.mulVec_smul,
                  Matrix.mulVec_mulVec, ← pow_succ']
              · refine Finset.sum_congr rfl fun r _ ↦ ?_
                have hr : (r : ℕ) < (i : ℕ) := r.isLt
                have hpow : s + (i : ℕ) - (r.succ : ℕ) + 1 = s + (i : ℕ) - (r : ℕ) := by
                  change s + (i : ℕ) - ((r : ℕ) + 1) + 1 = s + (i : ℕ) - (r : ℕ)
                  omega
                have heidx : (⟨T0 + s + (r.succ : ℕ), by omega⟩ : Fin T) =
                    ⟨T0 + (s + 1) + (r : ℕ), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', hpow, heidx]
            rw [hsplit]
            congr 1
            let eSub : Fin ((N - (s + 1)) + 1) ≃ Fin (N - s) := finCongr (by omega)
            refine (eSub.sum_comp (fun i : Fin (N - s) ↦ ∑ r : Fin (i : ℕ),
              (η ⟨s + (i : ℕ) + 1, by omega⟩ ⬝ᵥ u ⟨T0 + (s + 1) + (r : ℕ), by omega⟩) •
                (A ^ (s + (i : ℕ) - (r : ℕ)) *ᵥ ζ))).symm.trans ?_
            rw [Fin.sum_univ_succ]
            have h0_empty : (∑ r : Fin ((eSub 0 : ℕ)),
                (η ⟨s + ((eSub 0 : ℕ)) + 1, by omega⟩ ⬝ᵥ
                  u ⟨T0 + (s + 1) + (r : ℕ), by omega⟩) •
                  (A ^ (s + ((eSub 0 : ℕ)) - (r : ℕ)) *ᵥ ζ)) = 0 := by
              have hz : (eSub 0 : ℕ) = 0 := by simp [eSub]
              exact Finset.sum_eq_zero fun r _ ↦ absurd r.isLt (by omega)
            rw [h0_empty, zero_add]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have heSub_val : (eSub i.succ : ℕ) = (i : ℕ) + 1 := by simp [eSub]
            let eR : Fin ((i : ℕ) + 1) ≃ Fin ((eSub i.succ : ℕ)) := finCongr heSub_val.symm
            refine (eR.sum_comp _).symm.trans ?_
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have heR_val : (eR r : ℕ) = (r : ℕ) := by simp [eR]
            have h1 : (⟨s + (eSub i.succ : ℕ) + 1, by omega⟩ : Fin (N + 1)) =
                ⟨s + 1 + (i : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : s + (eSub i.succ : ℕ) - (eR r : ℕ) = s + 1 + (i : ℕ) - (r : ℕ) := by omega
            have h3 : (⟨T0 + (s + 1) + (eR r : ℕ), by omega⟩ : Fin T) =
                ⟨T0 + (s + 1) + (r : ℕ), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2, h3]
          let p' : n → ℝ := A *ᵥ p + (η 0 ⬝ᵥ u ⟨T0 + s, by omega⟩) • ζ +
            ∑ k : Fin s, (η ⟨(k : ℕ) + 1, by omega⟩ ⬝ᵥ u ⟨T0 + s, by omega⟩) •
              (A ^ ((k : ℕ) + 1) *ᵥ ζ)
          have hp'_mem : p' ∈ W_past (s + 1) := by
            refine Submodule.add_mem _ (Submodule.add_mem _ (hA_W_past s p hp_mem) ?_) ?_
            · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ?_⟩)
              simp
            · refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
              exact Submodule.subset_span ⟨k.succ, rfl⟩
          refine ⟨p', hp'_mem, ?_⟩
          rw [hstep, hB_split, hA_tail]
          dsimp only [p']
          abel
    let α : ℝ := ξ ⬝ᵥ (A ^ (N - 1) *ᵥ ζ)
    have hW_past_orth : ∀ s : ℕ, s ≤ N - 1 → ∀ p ∈ W_past s, ξ ⬝ᵥ p = 0 := by
      intro s hs p hp
      refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [dotProduct_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [dotProduct_smul, hx, smul_zero]) hp
      rw [← hk]
      exact hξ_orth k (lt_of_lt_of_le k.isLt hs)
    have hdot_all : ∀ t : Fin T, ξ ⬝ᵥ x t.castSucc + α * (η (Fin.last N) ⬝ᵥ u t) = 0 := by
      intro t
      by_cases ht : (t : ℕ) ≤ T0
      · have hxt := hx_le_T0 (t : ℕ) (by omega)
        have hdot : ξ ⬝ᵥ x t.castSucc = -(α * (η (Fin.last N) ⬝ᵥ u t)) := by
          rw [show t.castSucc = (⟨(t : ℕ), by omega⟩ : Fin (T + 1)) from rfl, hxt,
            dotProduct_neg, dotProduct_sum]
          congr 1
          let i₀ : Fin N := ⟨N - 1, by omega⟩
          rw [Finset.sum_eq_single i₀]
          · rw [dotProduct_sum, Finset.sum_eq_single (0 : Fin ((i₀ : ℕ) + 1))]
            · rw [dotProduct_smul, smul_eq_mul]
              have hi₀_val : (i₀ : ℕ) = N - 1 := rfl
              have hi₀_succ : i₀.succ = Fin.last N := Fin.ext (by dsimp [i₀]; omega)
              have hu_idx : (⟨(t : ℕ) + ((0 : Fin ((i₀ : ℕ) + 1)) : ℕ), by omega⟩ : Fin T) = t :=
                Fin.ext (by simp)
              rw [hi₀_succ, hu_idx, hi₀_val, Fin.val_zero, Nat.sub_zero, mul_comm]
            · intro r _ hr0
              rw [dotProduct_smul, smul_eq_mul]
              have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
              have hlt : (i₀ : ℕ) - (r : ℕ) < N - 1 := by dsimp [i₀]; omega
              rw [hξ_orth _ hlt, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro i _ hne
            rw [dotProduct_sum]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul]
            have hi_lt : (i : ℕ) < N - 1 := by
              have hle : (i : ℕ) ≤ N - 1 := Nat.le_pred_of_lt i.isLt
              exact lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
            have hlt : (i : ℕ) - (r : ℕ) < N - 1 := by omega
            rw [hξ_orth _ hlt, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        linarith
      · have ht_gt : T0 < (t : ℕ) := Nat.lt_of_not_ge ht
        let s : ℕ := (t : ℕ) - T0
        have hs_lt : s < N := by dsimp [s, T0]; omega
        obtain ⟨p, hp_mem, hp_eq⟩ := hx_tail s hs_lt.le
        have hxp : x t.castSucc = p - tail s hs_lt.le := by
          rw [show t.castSucc = (⟨T0 + s, by omega⟩ : Fin (T + 1)) from
            Fin.ext (by dsimp [s, T0]; omega)]
          exact hp_eq
        have hp_dot : ξ ⬝ᵥ p = 0 := hW_past_orth s (by omega) p hp_mem
        have htail_dot : ξ ⬝ᵥ tail s hs_lt.le = α * (η (Fin.last N) ⬝ᵥ u t) := by
          dsimp only [tail]
          rw [dotProduct_sum]
          let i₀ : Fin (N - s) := ⟨N - s - 1, by omega⟩
          rw [Finset.sum_eq_single i₀]
          · rw [dotProduct_sum, Finset.sum_eq_single (0 : Fin ((i₀ : ℕ) + 1))]
            · rw [dotProduct_smul, smul_eq_mul]
              have hi₀_val : (i₀ : ℕ) = N - s - 1 := rfl
              have hη_last : (⟨s + (i₀ : ℕ) + 1, by omega⟩ : Fin (N + 1)) = Fin.last N :=
                Fin.ext (by dsimp [i₀]; omega)
              have hu_idx : (⟨T0 + s + ((0 : Fin ((i₀ : ℕ) + 1)) : ℕ), by omega⟩ : Fin T) = t :=
                Fin.ext (by dsimp [s, T0]; omega)
              have hpow_eq : s + (i₀ : ℕ) - ((0 : Fin ((i₀ : ℕ) + 1)) : ℕ) = N - 1 := by
                dsimp [i₀]; omega
              rw [hη_last, hu_idx, hpow_eq, mul_comm]
            · intro r _ hr0
              rw [dotProduct_smul, smul_eq_mul]
              have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
              have hlt : s + (i₀ : ℕ) - (r : ℕ) < N - 1 := by dsimp [i₀]; omega
              rw [hξ_orth _ hlt, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro i _ hne
            rw [dotProduct_sum]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul]
            have hi_lt : (i : ℕ) < N - s - 1 := by
              have hle : (i : ℕ) ≤ N - s - 1 := by omega
              exact lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
            have hlt : s + (i : ℕ) - (r : ℕ) < N - 1 := by omega
            rw [hξ_orth _ hlt, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hxp, dotProduct_sub, hp_dot, htail_dot]
        ring
    let w : n ⊕ m → ℝ := Sum.elim ξ (α • η (Fin.last N))
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hξ0
      ext r
      simpa [w] using congr_fun h0 (Sum.inl r)
    have hw_mul : w ᵥ* dataMatrix u x = 0 := by
      ext t
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply]
      have h1 : (∑ r : n, w (Sum.inl r) * dataMatrix u x (Sum.inl r) t) = ξ ⬝ᵥ x t.castSucc := by
        simp [w, dataMatrix_def, dotProduct]
      have h2 : (∑ a : m, w (Sum.inr a) * dataMatrix u x (Sum.inr a) t) =
          α * (η (Fin.last N) ⬝ᵥ u t) := by
        simp [w, dataMatrix_def, dotProduct, mul_assoc, Finset.mul_sum]
      rw [h1, h2]
      exact hdot_all t
    have hnot_inj : ¬Function.Injective (dataMatrix u x).vecMul := by
      intro hinj
      exact hw_ne (hinj (by simpa using hw_mul))
    have hlt : (dataMatrix u x).rank < Fintype.card (n ⊕ m) := by
      have hle := Matrix.rank_le_card_height (dataMatrix u x)
      have hne : (dataMatrix u x).rank ≠ Fintype.card (n ⊕ m) := fun h ↦
        hnot_inj ((Matrix.rank_eq_card_iff_vecMul_injective (dataMatrix u x)).mp h)
      omega
    rw [Fintype.card_sum] at hlt
    exact ⟨x, hx_beh, hlt⟩

end GeneralConstruction

end Papers.arxiv_2607_00844
